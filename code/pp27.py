"""NB27: per-point measures along saved paths of the serial circuit (no Hessian).

At gates U with target coefficients yh and variance v:
  loss, |c_E|, phase gap arg(c_E) - arg(c_E*), private pull |q| = |(2/v) P r_top| (T10's quantity), d_top (private fraction of the
  top rows), |grad|, lower-band loss (the loss without the top coefficient).
Also helpers for the designed targets: variance from coefficients (Parseval), scaled top coefficient, perturbations."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
jax.config.update('jax_enable_x64', True)

def var_from_coefs(Yh): return 2 * (np.abs(Yh[:, 1:]) ** 2).sum(1)

def make_measures(c):
    E = c.E; coef, _ = coef_fns(c); shp = (E + 1, c.tbl, c.nP); p = int(np.prod(shp))
    PB = jnp.asarray(c.P); I2 = jnp.eye(2, dtype=complex); sw = jnp.asarray(np.r_[1., np.sqrt(2) * np.ones(E)])
    def step1(U, th): A = jnp.einsum('ltk,kab->ltab', th.reshape(shp), PB); return U @ (I2 + 1j * A)
    def resid(U, th, yh): C = coef(step1(U, th)); r = (C - yh) * sw; return jnp.concatenate([r.real, r.imag[1:]])
    J_f = jax.jit(jax.jacrev(resid, argnums=1)); R_f = jax.jit(resid); C_f = jax.jit(coef)
    top = [E, 2 * E]; low = [i for i in range(2 * E + 1) if i not in top]
    def measure(U, yh, v):
        U = jnp.asarray(U); yh = jnp.asarray(yh); th0 = jnp.zeros(p)
        J = np.asarray(J_f(U, th0, yh)); R = np.asarray(R_f(U, th0, yh)); C = np.asarray(C_f(U))
        g = 2 / v * J.T @ R; Q, _ = np.linalg.qr(J[low].T); T = J[top].T; P = T - Q @ (Q.T @ T); q = 2 / v * P @ R[top]
        return dict(loss=float(R @ R / v), low_loss=float(R[low] @ R[low] / v), cE=float(abs(C[E])),
                    phase_gap=float(np.angle(C[E] * np.conj(yh[E]))), pull=float(np.linalg.norm(q)), grad=float(np.linalg.norm(g)),
                    d_top=float(np.linalg.norm(P) / np.linalg.norm(T)))
    return measure

def perturb_start(c, U, eps, rng):
    """U exp(i eps theta . sigma) with theta a random unit vector over all gates"""
    th = rng.standard_normal((c.E + 1, c.tbl, c.nP)); th /= np.linalg.norm(th)
    return np.asarray(c.step(jnp.asarray(U), jnp.asarray(eps * th)))

def perturb_target(yh, eps, rng):
    """relative complex noise of size eps (in the coefficients' rms) on c_1..c_E; c_0 and realness of c_0 kept"""
    E = len(yh) - 1; s = np.sqrt(np.mean(np.abs(yh[1:]) ** 2))
    n = (rng.standard_normal(E) + 1j * rng.standard_normal(E)) / np.sqrt(2)
    out = yh.copy(); out[1:] = yh[1:] + eps * s * n; return out
