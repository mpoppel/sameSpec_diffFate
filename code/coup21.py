"""NB21: confirmatory run on fresh seeds, and the two factors behind the slow fit of the top band.

Along each path (full loss, k = 0), at every saved point of a run that has not converged:
  loss     the objective
  d_top    private fraction of the top coefficient's rows w.r.t. all lower rows (the coupling factor: 1 = free, 0 = fully tied)
  scale    |J_top| / sigma_max: size of the top rows relative to the largest singular value of the Jacobian (the scale factor)
  p_rel    d_top * scale = |private part of the top rows| / sigma_max
  stat     |J^T R| / (|R| sigma_max): relative stationarity; linearised GD with step ~ 1/sigma_max^2 lowers the loss by ~ stat^2 per step
  slow     share of |R|^2 on left singular directions with sigma < 1e-2 sigma_max
  band     weight of those slow directions on the rows of w >= E-5 (the top band)
Notes: stat^2 as a rate is close to a restatement of linearised GD; it is reported as a consistency check. The informative quantities are
where the residual sits (slow, band) and the two factors (scale, d_top) that make those directions slow."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
from pin import real_layout, private, idx
jax.config.update('jax_enable_x64', True)

NAMES = ('loss', 'd_top', 'scale', 'p_rel', 'stat', 'slow', 'band')

def path_metrics21(c, Us, Yh, V, eps=1e-6):
    E = c.E; coef, cj = coef_fns(c); vc, vj = jax.jit(jax.vmap(coef)), jax.jit(jax.vmap(cj))
    sw = np.r_[1., np.sqrt(2) * np.ones(E)]; top = idx(E, [E])
    rb = np.array([r for r in range(2 * E + 1) if (r <= E and r >= E - 5) or (r > E and r - E >= E - 5)])
    R_, T_ = Us.shape[0], Us.shape[1]; out = {n: np.full((R_, T_), np.nan) for n in NAMES}
    for t in range(T_):
        U = jnp.asarray(Us[:, t]); C = np.asarray(vc(U)); J = np.asarray(vj(U))
        for r in range(R_):
            Jr = real_layout(J[r], E); res = (C[r] - Yh[r]) * sw; Rr = np.concatenate([res.real, res.imag[1:]])
            out['loss'][r, t] = float(Rr @ Rr / V[r])
            if out['loss'][r, t] <= eps: continue                      # converged: the remaining metrics are not defined
            Ul, s, _ = np.linalg.svd(Jr, full_matrices=False); a = Ul.T @ Rr; w = a ** 2 / (Rr @ Rr)
            d, P = private(Jr, E, E, list(range(E)))
            out['d_top'][r, t] = d; out['scale'][r, t] = np.linalg.norm(Jr[top]) / s[0]; out['p_rel'][r, t] = np.linalg.norm(P) / s[0]
            out['stat'][r, t] = np.linalg.norm(Jr.T @ Rr) / (np.linalg.norm(Rr) * s[0])
            m = s < 1e-2 * s[0]; out['slow'][r, t] = w[m].sum()
            out['band'][r, t] = float(np.sum((Ul[rb][:, m] ** 2).sum(0) * w[m]) / w[m].sum()) if m.any() and w[m].sum() > 0 else np.nan
    return out
