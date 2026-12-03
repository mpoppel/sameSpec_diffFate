"""GD on a row-weighted coefficient loss L_w = sum_rows w_i R_i^2 / V (NB12).

R = real Parseval-weighted residual (Re c_0..c_E, Im c_1..c_E of c - c*, weights 1 and sqrt 2), so w = 1 everywhere is the true loss
(identical to plain GD, as in precgd with K empty). Setting w = 0 on some frequencies removes their residual from the objective (their
coefficients are still computed and logged). step = 'armijo' (as phaselock_core.gd_armijo) or a fixed step size per run (eta array).
Logs every `log` steps: true loss, |residual| of every frequency (Parseval-weighted)."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
jax.config.update('jax_enable_x64', True)

def wmask(E, drop):
    """row weights (length 2E+1): 0 on the frequencies in `drop`, 1 elsewhere"""
    w = np.ones(2 * E + 1)
    for v in drop:
        w[v] = 0.
        if v > 0: w[E + v] = 0.
    return w

def make_wrunner(c, step='armijo', freeze=1e-14, armijo=1e-4, reg=None, freeze_obj=False):
    """reg: optional penalty reg(Us) -> scalar added to the objective GD descends (not to the logged true loss); NB12d.
    freeze_obj: stop a run once its weighted objective (not the true loss) is below `freeze` (NB19: with frequencies removed from the
    loss the true loss never gets there, and the Armijo search would backtrack to its floor at every remaining step)"""
    E = c.E; coef, _ = coef_fns(c); shp = (c.L + 1, c.tbl, c.nP)
    M0 = getattr(c, 'mask', None); M0 = jnp.ones(shp) if M0 is None else jnp.asarray(M0)
    sw = jnp.asarray(np.r_[1., np.sqrt(2) * np.ones(E)])
    def resid(Us, yh): R = (coef(Us) - yh) * sw; return jnp.concatenate([R.real, R.imag[1:]])
    def pert(Us, th): return Us + 1j * Us @ jnp.einsum('ltk,kab->ltab', th.reshape(shp) * M0, c.P)
    def lw(Us, w, yh, v): R = resid(Us, yh); return jnp.sum(w * R ** 2) / v
    def obj(Us, w, yh, v): return lw(Us, w, yh, v) + (reg(Us) if reg is not None else 0.)
    def gradw(Us, w, yh, v): return jax.grad(lambda th: obj(pert(Us, th), w, yh, v))(jnp.zeros(c.nparam)).reshape(shp) * M0
    def perw(Us, yh):
        R = jnp.abs((coef(Us) - yh) * sw); return R
    def one(state, _):
        Us, eta, w, yh, v, Lt = state
        Lc = obj(Us, w, yh, v); g = gradw(Us, w, yh, v); gn2 = jnp.sum(g ** 2); active = (Lc > freeze) if freeze_obj else (Lt > freeze)
        if step == 'armijo':
            def cond(s): e, Ln = s; return (Ln > Lc - armijo * e * gn2) & (e > 1e-30)
            def body(s): e, _ = s; e = e / 2; return e, obj(c.step(Us, -e * g), w, yh, v)
            e0 = 2.0 * eta; e, Ln = jax.lax.while_loop(cond, body, (e0, obj(c.step(Us, -e0 * g), w, yh, v)))
            ok = active & (e > 1e-30) & (Ln <= Lc - armijo * e * gn2); eta_n = jnp.where(ok, e, eta)
        else:
            e = eta; ok = active; eta_n = eta
        Us = jnp.where(ok, c.step(Us, -e * g), Us); Lt = lw(Us, jnp.ones_like(w), yh, v)
        return (Us, eta_n, w, yh, v, Lt), None
    from functools import partial
    @partial(jax.jit, static_argnums=5)                    # the chunk length is static: a new length compiles a new version
    def run_chunk(Us, eta, W, Yh, V, length):
        def per(Us, eta, w, yh, v):
            Lt = lw(Us, jnp.ones_like(w), yh, v)
            (Us, eta, _, _, _, Lt), _ = jax.lax.scan(one, (Us, eta, w, yh, v, Lt), None, length=length)
            return Us, eta, Lt, perw(Us, yh)
        return jax.vmap(per)(Us, eta, W, Yh, V)
    def run(U0, V, Yh, W, iters, log=500, eta0=1e-3):
        """W: (runs, 2E+1) row weights; eta0: scalar or per-run array (the fixed step for step='fixed').
        returns (L: runs x n_log+1 true loss, RW: runs x n_log+1 x (E+1) per-frequency |residual|, U_end, eta_end)"""
        assert iters % log == 0, 'iters must be a multiple of log'
        Yh = jnp.asarray(Yh); V = jnp.asarray(V); W = jnp.asarray(W)
        eta = jnp.broadcast_to(jnp.asarray(eta0, float), (U0.shape[0],))
        L0 = jax.vmap(lambda u, y, v: lw(u, jnp.ones(2 * E + 1), y, v))(U0, Yh, V); R0 = jax.vmap(perw)(U0, Yh)
        Ls, Rs, Us = [np.asarray(L0)], [np.asarray(R0)], U0
        for _ in range(iters // log):
            Us, eta, Lt, Rw = run_chunk(Us, eta, W, Yh, V, int(log)); Ls.append(np.asarray(Lt)); Rs.append(np.asarray(Rw))
        return np.stack(Ls, 1), np.stack(Rs, 1), Us, np.asarray(eta)
    return run
