"""NB26: Hessian at stalled points of the serial circuit, and one-off kicks along candidate escape directions.

Coordinates: right-trivialised Lie coordinates of every gate, U_l -> U_l exp(i theta_l . sigma) (the runner's convention); the Hessian
at theta = 0 uses the second-order expansion of the exponential, which is exact for first and second derivatives there.
Rows of the residual: Re c_0..c_E, Im c_1..c_E (Parseval weights 1, sqrt 2); loss = |R|^2 / V (the true loss).
private direction: the top rows (Re, Im c_E) projected off the span of all lower rows (first-order change of c_E only).
kick(U, dir): exact line search of the true loss along +-dir over a log grid of step lengths; returns the best point (or U itself if
no step lowers the loss)."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
jax.config.update('jax_enable_x64', True)

DELTAS = np.r_[-np.geomspace(1e-3, 1.0, 31)[::-1], np.geomspace(1e-3, 1.0, 31)]

def make_point_tools(c):
    E = c.E; coef, _ = coef_fns(c); shp = (E + 1, c.tbl, c.nP); p = int(np.prod(shp))
    PB = jnp.asarray(c.P); I2 = jnp.eye(2, dtype=complex); sw = jnp.asarray(np.r_[1., np.sqrt(2) * np.ones(E)])
    def step2(U, th): A = jnp.einsum('ltk,kab->ltab', th.reshape(shp), PB); return U @ (I2 + 1j * A - 0.5 * A @ A)
    def resid(U, th, yh): C = coef(step2(U, th)); r = (C - yh) * sw; return jnp.concatenate([r.real, r.imag[1:]])
    def lossf(th, U, yh, v): r = resid(U, th, yh); return r @ r / v
    H_f = jax.jit(jax.hessian(lossf)); J_f = jax.jit(jax.jacrev(resid, argnums=1)); G_f = jax.jit(jax.grad(lossf))
    def true_loss(U, yh, v): C = coef(U); r = (C - yh) * sw; return jnp.sum(jnp.abs(r) ** 2) / v
    tl = jax.jit(true_loss); tl_line = jax.jit(jax.vmap(lambda d, U, dirv, yh, v: true_loss(c.step(U, d * dirv.reshape(shp)), yh, v),
                                                         in_axes=(0, None, None, None, None)))
    top = [E, 2 * E]; low = [i for i in range(2 * E + 1) if i not in top]
    def analyse(U, yh, v):
        U = jnp.asarray(U); yh = jnp.asarray(yh); th0 = jnp.zeros(p)
        L = float(tl(U, yh, v)); H = np.asarray(H_f(th0, U, yh, v)); H = (H + H.T) / 2; w, Q = np.linalg.eigh(H)
        J = np.asarray(J_f(U, th0, yh)); Qa, _ = np.linalg.qr(J[low].T); T = J[top].T; P = T - Qa @ (Qa.T @ T)
        qp, _ = np.linalg.qr(P); g = np.asarray(G_f(th0, U, yh, v)); s = np.linalg.svd(J, compute_uv=False)
        priv = qp @ (qp.T @ g); priv = priv / np.linalg.norm(priv) if np.linalg.norm(priv) > 0 else qp[:, 0]   # private direction along the pull
        return dict(loss=L, lmin=w[0], lmax=w[-1], vmin=Q[:, 0], priv=priv, ov_priv=float(np.linalg.norm(qp.T @ Q[:, 0])),
                    d_top=float(np.linalg.norm(P) / np.linalg.norm(T)), scale=float(np.linalg.norm(T) / s[0]), qlow=Qa)
    def kick(U, yh, v, dirv):
        U = jnp.asarray(U); yh = jnp.asarray(yh); dirv = jnp.asarray(dirv / np.linalg.norm(dirv))
        Ls = np.asarray(tl_line(jnp.asarray(DELTAS), U, dirv, yh, v)); i = int(np.nanargmin(Ls)); L0 = float(tl(U, yh, v))
        if not Ls[i] < L0: return np.asarray(U), 0.0, L0, L0
        return np.asarray(c.step(U, DELTAS[i] * dirv.reshape(shp))), float(DELTAS[i]), L0, float(Ls[i])
    def sham(qlow, rng):
        """a random unit direction orthogonal to the lower rows (NB18's sham: a non-lower direction that is not the private one)"""
        x = rng.standard_normal(p); x = x - qlow @ (qlow.T @ x); return x / np.linalg.norm(x)
    return analyse, kick, sham
