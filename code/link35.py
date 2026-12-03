"""NB35 helpers.

Part C (corners): a single qubit encodes d inputs with E encoding gates R_X(x_i) each, in a given order; gates W_0..W_{dE}.
  corner_coefs(W, order, d, E)      all Fourier coefficients on the (2E+1)^d grid -> function c(k)
  restricted_top(W, order, s, E)    top coefficient (frequency dE) of the 1D circuit with x_i = s_i x
  corner_pred(W, order, s)          1/2 Pi_s sin(alpha) sin(beta), with Pi_s the flip-toggled no-flip product: a middle gate between two
                                    encoding gates of equal sign contributes 1 - q_l, of opposite sign q_l (R_X(-x) = Z R_X(x) Z, and Z is
                                    a flip in the encoding eigenbasis)
  haar2, nearnf                     Haar gates; gates diagonal in the encoding eigenbasis up to a flip amplitude eps (random phase)

Part B (band): measures at serial gates U for target y (opt31.Serial m; coefficient layout Re c_0..Re c_E, Im c_1..Im c_E)
  band_stats(m, U, y, v, ks, Bs)    residual share per frequency, single-frequency private fractions, band privacy, smallest singular values
"""
import itertools
import numpy as np, jax, jax.numpy as jnp
jax.config.update('jax_enable_x64', True)

X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1., -1.]).astype(complex); H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)

def haar2(rng):
    q, r = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))); q = q @ np.diag(np.diag(r) / abs(np.diag(r)))
    return q / np.sqrt(np.linalg.det(q))

def nearnf(rng, eps):
    """diagonal in the X eigenbasis (a rotation about the encoding axis by a random angle), tilted off it with flip amplitude eps"""
    a = rng.uniform(0, 2 * np.pi); D = np.diag([np.exp(1j * a), np.exp(-1j * a)]); t = np.arcsin(eps)
    B = np.array([[np.cos(t), np.sin(t)], [-np.sin(t), np.cos(t)]], complex)
    return H @ D @ B @ H

def _states(W, order, xs):
    """xs (n, d) -> output states (n, 2)"""
    n = len(xs); s = np.broadcast_to(W[0][:, 0], (n, 2)).copy()
    for l, dd in enumerate(order):
        c, sn = np.cos(xs[:, dd] / 2), np.sin(xs[:, dd] / 2)
        s = np.stack([c * s[:, 0] - 1j * sn * s[:, 1], -1j * sn * s[:, 0] + c * s[:, 1]], 1)
        s = s @ W[l + 1].T
    return s

def _f(W, order, xs):
    s = _states(W, order, xs); return np.abs(s[:, 0]) ** 2 - np.abs(s[:, 1]) ** 2

def corner_coefs(W, order, d, E):
    n = 2 * E + 1; g = -np.pi + 2 * np.pi * np.arange(n) / n
    xs = np.array(list(itertools.product(g, repeat=d))); F = _f(W, order, xs).reshape((n,) * d)
    C = np.fft.fftn(F) / n ** d
    return lambda k: C[tuple(ki % n for ki in k)] * np.exp(1j * np.pi * sum(k))        # grid starts at -pi

def restricted_top(W, order, s, E):
    d = len(s); n = 2 * d * E + 1; g = -np.pi + 2 * np.pi * np.arange(n) / n
    xs = np.stack([s[i] * g for i in range(d)], 1); F = _f(W, order, xs)
    return (np.fft.fft(F) / n)[d * E] * np.exp(1j * np.pi * d * E)

def flip_prob(Wl): Wh = H @ Wl @ H; return float(abs(Wh[1, 0]) ** 2)

def corner_pred(W, order, s):
    sg = [s[dd] for dd in order]; Pi = 1.0
    for l in range(1, len(order)):
        q = flip_prob(W[l]); Pi *= (1 - q) if sg[l - 1] == sg[l] else q
    psi = W[0][:, 0]; bx = 2 * np.real(np.conj(psi[0]) * psi[1])                     # <X> of the input state
    rx = np.real(np.trace(W[-1].conj().T @ Z @ W[-1] @ X)) / 2                         # X-component of the readout axis
    return 0.5 * Pi * np.sqrt(max(0., 1 - bx ** 2)) * np.sqrt(max(0., 1 - rx ** 2)), Pi

def orders(d, E):
    return {'alternating': [i % d for i in range(d * E)], 'blocked': sum([[i] * E for i in range(d)], [])}

# ── Part B ──────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────
def make_band(m):
    E = m.E; N = 2 * E + 1; JF = jax.jit(m.jac_coef); RF = jax.jit(m.resid_coef)
    rows = lambda k: [0] if k == 0 else [k, E + k]
    def proj_frac(J, sel):
        oth = [i for i in range(N) if i not in sel]; T = J[sel].T; Q, _ = np.linalg.qr(J[oth].T); Pm = T - Q @ (Q.T @ T)
        return float(np.linalg.norm(Pm) / np.linalg.norm(T))
    def band_stats(U, y, ks, Bs):
        J = np.asarray(JF(jnp.asarray(U))); r = np.asarray(RF(jnp.asarray(U), jnp.asarray(y)))
        e = np.array([r[0] ** 2] + [r[k] ** 2 + r[E + k] ** 2 for k in range(1, E + 1)]); share = e / e.sum()
        rho_k = {k: proj_frac(J, rows(k)) for k in ks}
        band = {B: proj_frac(J, sum([rows(k) for k in range(E - B + 1, E + 1)], [])) for B in Bs}
        sv = np.linalg.svd(J, compute_uv=False)
        return dict(share=share, rho_k=rho_k, band=band, sv=sv / sv[0])
    return band_stats
