"""NB20: the ill-conditioning test. Same training as NB19 (GD with Armijo steps in Lie coordinates, row-weighted coefficient loss, a run
stops once its own objective is below 1e-14), but the gates are saved every `save` steps, so that the Jacobian of the coefficients in the
loss can be evaluated along the path.

Measured at every saved point (real layout of pin.py: rows Re c_0..c_E, Im c_1..c_E, Parseval weights):
  d_top   private fraction of the top frequency of the loss (w = E - k) with respect to all other frequencies in the loss
  d_band  the smallest private fraction among the top 3 frequencies of the loss (each with respect to all others in the loss)
  loss    the weighted objective (frequencies in the loss only)
  stat    relative stationarity |J^T R| / (|R| sigma_max(J)) over the rows in the loss: 0 at a stationary point with R != 0
  p_rel   size of the top row's private part relative to the largest singular value of the Jacobian in the loss,
          |P J_top| / sigma_max = d_top |J_top| / sigma_max: how fast GD can move the top of the loss on its own (d_top ignores the row's
          size; added after the serial pilot of d_top, see intro)"""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
from pingd import make_wrunner
from coup19 import weights
from pin import real_layout, private, idx
jax.config.update('jax_enable_x64', True)

def make_srunner(c):
    run = make_wrunner(c, freeze_obj=True)
    def srun(U0, V, Yh, which, iters, log=500, save=1000):
        assert iters % save == 0 and save % log == 0
        U = jnp.asarray(U0); W = weights(c.E, which, U.shape[0]); eta = 1e-3; Us = [np.asarray(U)]; L = []
        for _ in range(iters // log):
            Lc, _, U, eta = run(U, V, Yh, W, log, log=log, eta0=eta); L.append(Lc[:, -1])
            if (len(L) * log) % save == 0: Us.append(np.asarray(U))
        return np.stack(Us, 1), np.stack(L, 1)
    return srun

def path_metrics(c, Us, Yh, V, k):
    """Us: (runs, T, ...) gates; returns dict of (runs, T) arrays"""
    E = c.E; top = E - k; coef, cj = coef_fns(c); vc, vj = jax.jit(jax.vmap(coef)), jax.jit(jax.vmap(cj))
    keep = idx(E, range(top + 1)); sw = np.r_[1., np.sqrt(2) * np.ones(E)]
    R_, T_ = Us.shape[0], Us.shape[1]; out = {n: np.zeros((R_, T_)) for n in ('d_top', 'd_band', 'loss', 'stat', 'p_rel')}
    for t in range(T_):
        U = jnp.asarray(Us[:, t]); C = np.asarray(vc(U)); J = np.asarray(vj(U))
        for r in range(R_):
            Jr = real_layout(J[r], E); res = (C[r] - Yh[r]) * sw; Rr = np.concatenate([res.real, res.imag[1:]])
            others = lambda w: [v for v in range(top + 1) if v != w]
            out['d_top'][r, t] = private(Jr, E, top, others(top))[0]
            out['d_band'][r, t] = min(private(Jr, E, w, others(w))[0] for w in range(max(0, top - 2), top + 1))
            Jk, Rk = Jr[keep], Rr[keep]; out['loss'][r, t] = float(Rk @ Rk / V[r]); smax = np.linalg.svd(Jk, compute_uv=False)[0]
            g = Jk.T @ Rk; out['stat'][r, t] = float(np.linalg.norm(g) / (np.linalg.norm(Rk) * smax + 1e-300))
            out['p_rel'][r, t] = float(np.linalg.norm(private(Jr, E, top, others(top))[1]) / (smax + 1e-300))
    return out
