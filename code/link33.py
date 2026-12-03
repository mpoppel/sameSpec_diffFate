"""NB33 helpers: 50-digit no-flip identity, branch roots and the random-branch formula, branch-count tracking along GD paths,
the Lemma 4.1(ii) check, and a block-serial model (several SU(2) gates per block, data on an arbitrary x-grid) that plugs into
opt31.make_opt / make_runner (gd, lbfgs, qng) for the data cures.

Conventions as in opt31 / link32 / qsp28: psi(x) = U_E RX(x) ... RX(x) U_0 |0>, RX(x) = H D(z) H, D(z) = diag(z^-1, z), z = e^{ix/2};
(u, v) = psi, u = z^-E a(w), v = z^-E b(w), w = z^2 = e^{ix}; f = |a|^2 - |b|^2; c_E = a_E conj(a_0) - b_E conj(b_0);
middle no-flip product Pi = prod_{l=1}^{E-1} (1 - q_l), q_l = |(H U_l H)_{01}|^2."""
import numpy as np, jax, jax.numpy as jnp, mpmath as mp
from functools import partial
from opt31 import Serial, make_opt, PAULI
jax.config.update('jax_enable_x64', True)
H2 = np.array([[1, 1], [1, -1]]) / np.sqrt(2)


# ═════════════════════════════════════ T1: no-flip product at Haar starts ═══════════════════════════════════════════════════════
def pi_mid(U):
    """U (E+1, 2, 2) or (R, E+1, 2, 2) -> middle no-flip product(s)"""
    U = np.asarray(U); W = H2 @ U[..., 1:-1, :, :] @ H2; return np.prod(1 - np.abs(W[..., 0, 1]) ** 2, axis=-1)


# ═════════════════════════════════════ T2: the identity at 50 digits ═════════════════════════════════════════════════════════════
def _unitarise(u):
    """2x2 complex (float64) -> exactly unitary with det 1 at the working precision (polar factor, then det phase removed)"""
    M = mp.matrix([[mp.mpc(complex(u[i, j])) for j in range(2)] for i in range(2)])
    M = M * mp.inverse(mp.sqrtm(M.H * M)); return M / mp.sqrt(mp.det(M))

def branch_stats_mp(U, dps=50):
    """U (E+1, 2, 2). Gates are first made exactly unitary at `dps` digits; then a, b are expanded exactly (Laurent polynomial
    propagation, no sampling) and Pi, |c_E|, t_a, t_b and the identity's two forms are evaluated at `dps` digits.
    Returns floats: Pi, cE, ta, tb, err_id = |Pi - |c_E|/2 (t_a + 1/t_a + t_b + 1/t_b)| / Pi,
    err_sq = |Pi - (|a_0|^2 + |a_E|^2 + |b_0|^2 + |b_E|^2)| / Pi, err_coef = |a_E conj a_0 + b_E conj b_0| / |c_E|."""
    U = np.asarray(U); E = U.shape[0] - 1
    with mp.workdps(dps):
        W = [_unitarise(u) for u in U]; s2 = 1 / mp.sqrt(2); zero = mp.mpc(0)
        cur = {0: [W[0][0, 0], W[0][1, 0]]}                                   # U_0 |0>
        for l in range(1, E + 1):
            nxt = {}
            for p, (c0, c1) in cur.items():                                  # H, then D: first component z^-1, second z^+1
                h0, h1 = s2 * (c0 + c1), s2 * (c0 - c1)
                nxt.setdefault(p - 1, [zero, zero])[0] += h0; nxt.setdefault(p + 1, [zero, zero])[1] += h1
            cur = {}
            for p, (c0, c1) in nxt.items():                                  # H, then U_l
                h0, h1 = s2 * (c0 + c1), s2 * (c0 - c1); G = W[l]
                cur[p] = [G[0, 0] * h0 + G[0, 1] * h1, G[1, 0] * h0 + G[1, 1] * h1]
        a = [cur.get(2 * k - E, [zero, zero])[0] for k in range(E + 1)]; b = [cur.get(2 * k - E, [zero, zero])[1] for k in range(E + 1)]
        cE = a[E] * mp.conj(a[0]) - b[E] * mp.conj(b[0]); g = abs(cE) / 2
        Pi = mp.mpf(1)
        for l in range(1, E):
            Wh = mp.matrix([[s2, s2], [s2, -s2]]) * W[l] * mp.matrix([[s2, s2], [s2, -s2]]); Pi *= 1 - abs(Wh[0, 1]) ** 2
        ta, tb = abs(a[E]) / abs(a[0]), abs(b[E]) / abs(b[0])
        rhs = g * (ta + 1 / ta + tb + 1 / tb); sq = abs(a[0]) ** 2 + abs(a[E]) ** 2 + abs(b[0]) ** 2 + abs(b[E]) ** 2
        res = dict(Pi=Pi, cE=abs(cE), ta=ta, tb=tb, err_id=abs(Pi - rhs) / Pi, err_sq=abs(Pi - sq) / Pi,
                   err_coef=abs(a[E] * mp.conj(a[0]) + b[E] * mp.conj(b[0])) / abs(cE))
        return {k: float(v) for k, v in res.items()}


# ═════════════════════════════════════ T3: branch roots and the random-branch formula ═══════════════════════════════════════════
def fr_roots(g, dps=60):
    """g: coefficients k = -E..E of (1 +- f)/2. Returns lambda_j = log(1/|r_j|) of the E inner roots, in the order used by
    qsp28._fr_mp (roots of w^E g(w) polished in mpmath, sorted by modulus; the j-th random flip of the oracle acts on the j-th one)."""
    E = (len(g) - 1) // 2
    with mp.workdps(dps):
        coeffs = [mp.mpc(complex(x)) for x in g[::-1]]; roots = []
        for z in np.roots(g[::-1]):
            z = mp.mpc(complex(z))
            for _ in range(8):
                p = mp.polyval(coeffs, z, derivative=True); z = z - p[0] / p[1]
            roots.append(z)
        roots.sort(key=lambda z: abs(z))
        return np.array([float(-mp.log(abs(z))) for z in roots[:E]])

def oracle_flips(seed, E):
    """the sign pattern the oracle uses with rng = default_rng(seed): eps_j = +1 inner root kept, -1 flipped (a first, then b)"""
    r = np.random.default_rng(seed); fa = r.random(E) < 0.5; fb = r.random(E) < 0.5
    return np.where(fa, -1, 1), np.where(fb, -1, 1)

def fine_values(yh, n=4096):
    """f on a fine grid from complex coefficients c_0..c_E (f = c_0 + 2 Re sum c_k e^{ikx})"""
    E = len(yh) - 1; xs = np.linspace(-np.pi, np.pi, n, endpoint=False)
    return np.real(yh[0] + 2 * np.exp(1j * np.outer(xs, np.arange(1, E + 1))) @ yh[1:])

def extreme_formula(yh, n=8192):
    """Corollary (i)/(ii): Pi_max = G+ + G- + gamma^2 (1/G+ + 1/G-) and the two bounds on sum_l log 1/(1 - q_l)"""
    f = fine_values(yh, n); g = abs(yh[-1]) / 2
    Gp, Gm = np.exp(np.mean(np.log((1 + f) / 2))), np.exp(np.mean(np.log((1 - f) / 2)))
    return dict(Pi_max=Gp + Gm + g ** 2 * (1 / Gp + 1 / Gm), bound_int=0.5 * np.mean(np.log(1 / (1 - f ** 2))),
                bound_sup=np.mean(f ** 2) / (2 * (1 - np.max(np.abs(f)) ** 2)))

def coefs_of(m, U):
    """complex Fourier coefficients c_0..c_E of the function of serial gates U (E+1, 2, 2), from the 2E+1 grid"""
    E = m.E; f = np.asarray(m.f(jnp.asarray(U))); return np.exp(-1j * np.outer(np.arange(E + 1), m.x)) @ f / (2 * E + 1)


# ═════════════════════════════════════ T4: branch counts and |f| along GD paths ═════════════════════════════════════════════════
def ab_coefs(U):
    """U (R, E+1, 2, 2) -> a, b (R, E+1): exact coefficients (DFT on 4E+8 points; u z^E is a polynomial of degree E in w)"""
    U = np.asarray(U); R, E = U.shape[0], U.shape[1] - 1; n = 4 * E + 8; xs = 2 * np.pi * np.arange(n) / n
    c, s = np.cos(xs / 2), np.sin(xs / 2); RX = np.stack([np.stack([c + 0j, -1j * s], -1), np.stack([-1j * s, c + 0j], -1)], -2)
    psi = np.broadcast_to(U[:, 0, :, 0][:, None, :], (R, n, 2)).copy()
    for l in range(1, E + 1): psi = np.einsum('rab,rnb->rna', U[:, l], np.einsum('nab,rnb->rna', RX, psi))
    zE = np.exp(1j * xs * E / 2); F = np.exp(-1j * np.outer(xs, np.arange(E + 1))) / n
    return np.einsum('rn,nk->rk', psi[..., 0] * zE, F), np.einsum('rn,nk->rk', psi[..., 1] * zE, F)

def branch_counts(U):
    """U (R, E+1, 2, 2) -> k_a, k_b (R,): number of zeros of a, b in the open unit disc (zeros at infinity allowed)"""
    a, b = ab_coefs(U)
    cnt = lambda p: int((np.abs(np.roots(np.trim_zeros(p[::-1], 'f'))) < 1).sum()) if np.any(p) else 0
    return np.array([cnt(x) for x in a]), np.array([cnt(x) for x in b])

def make_tracked_gd(m, nfine):
    """GD exactly as opt31 'gd' (Armijo, first trial 2 eta), vectorised over runs. Every step also evaluates f on a fine grid of
    `nfine` points at four points of the step's path (U exp(-s e g.P), s = 1/4, 1/2, 3/4, 1; the path is the one-parameter subgroup,
    recovered per gate from U_old^dag U_new). chunk(S, n) returns the state after n steps and min / max of f over those n steps."""
    init, one = make_opt(m, 'gd'); E = m.E
    xs = np.linspace(-np.pi, np.pi, nfine, endpoint=False); c, s = np.cos(xs / 2), np.sin(xs / 2)
    RXF = jnp.asarray(np.stack([np.stack([c + 0j, -1j * s], -1), np.stack([-1j * s, c + 0j], -1)], -2))
    def f_fine(U):
        psi = jnp.broadcast_to(U[0][:, 0], (nfine, 2))
        def layer(p, Ul): return jnp.einsum('ab,nb->na', Ul, jnp.einsum('nab,nb->na', RXF, p)), None
        psi, _ = jax.lax.scan(layer, psi, U[1:]); return jnp.abs(psi[:, 0]) ** 2 - jnp.abs(psi[:, 1]) ** 2
    I2 = jnp.eye(2, dtype=complex)
    def interp(U0, U1, t):
        G = jnp.conj(jnp.swapaxes(U0, -1, -2)) @ U1; cs = jnp.clip(jnp.real(G[:, 0, 0] + G[:, 1, 1]) / 2, -1, 1); n = jnp.arccos(cs)
        K = (G - jnp.conj(jnp.swapaxes(G, -1, -2))) / 2; sn = jnp.sin(n); fac = jnp.where(sn > 1e-12, jnp.sin(t * n) / jnp.where(sn > 1e-12, sn, 1.), t)
        return U0 @ (jnp.cos(t * n)[:, None, None] * I2 + fac[:, None, None] * K)
    def step(st, _):
        s2 = one(st); fs = jnp.stack([f_fine(interp(st['U'], s2['U'], t)) for t in (0.25, 0.5, 0.75, 1.0)])
        return s2, (fs.min(), fs.max())
    @partial(jax.jit, static_argnums=1)
    def chunk(S, length):
        def per(st):
            st, (lo, hi) = jax.lax.scan(step, st, None, length=length); return st, lo.min(), hi.max()
        return jax.vmap(per)(S)
    return jax.jit(jax.vmap(init)), chunk, jax.jit(jax.vmap(f_fine))


# ═════════════════════════════════════ T5: Lemma 4.1(ii) ═════════════════════════════════════════════════════════════════════════
def lemma_quantities(m):
    """jitted (U, y, v) -> sigma_min(J), sigma_max(J), ||P_{K-perp} J_top^T||_2, rho, ||J_top||_F (coefficient Jacobian, N x P)"""
    def q(U, y, v):
        d, _, Pm, J, _ = m.private(U, y, v); s = jnp.linalg.svd(J, compute_uv=False); sp = jnp.linalg.svd(Pm, compute_uv=False)
        return s[-1], s[0], sp[0], d, jnp.linalg.norm(J[m.top])
    return jax.jit(jax.vmap(q))


# ═════════════════════════════════════ D1: block-serial model on data ═══════════════════════════════════════════════════════════
class BlockSerial:
    """Serial circuit with `tbl` SU(2) gates per block on an arbitrary x-grid (the data's training inputs). Same circuit as
    phaselock_core.Circuit('serial', E, tbl) (checked in the notebook). Gates U (E+1, tbl, 2, 2); right-trivialised Lie coordinates
    th (flat, P = 3 tbl (E+1)); loss = mean (f - y)^2 / v. Provides the interface opt31.make_opt uses (P, loss, grad, step, qfi)."""
    def __init__(self, E, tbl, X):
        self.E, self.tbl = E, tbl; X = np.asarray(X); self.N = len(X); self.P = 3 * tbl * (E + 1); self.real, self.cplx = jnp.float64, jnp.complex128
        c, s = np.cos(X / 2), np.sin(X / 2)
        self.RX = jnp.asarray(np.stack([np.stack([c + 0j, -1j * s], -1), np.stack([-1j * s, c + 0j], -1)], -2)); self.PB = jnp.asarray(PAULI)
    def states(self, U):
        psi = jnp.zeros((self.N, 2), complex).at[:, 0].set(1.)
        for t in range(self.tbl): psi = psi @ U[0, t].T
        def layer(p, Ul):
            p = jnp.einsum('nab,nb->na', self.RX, p)
            for t in range(self.tbl): p = p @ Ul[t].T
            return p, None
        psi, _ = jax.lax.scan(layer, psi, U[1:]); return psi
    def f(self, U): p = self.states(U); return jnp.abs(p[:, 0]) ** 2 - jnp.abs(p[:, 1]) ** 2
    def gen(self, th): return jnp.einsum('ltk,kab->ltab', th.reshape(self.E + 1, self.tbl, 3).astype(complex), self.PB)
    def pert(self, U, th): return U + 1j * U @ self.gen(th)
    def step(self, U, th):
        t = th.reshape(self.E + 1, self.tbl, 3); n = jnp.sqrt(jnp.sum(t ** 2, -1)); nn = jnp.where(n > 0, n, 1.)
        G = jnp.cos(n)[..., None, None] * jnp.eye(2, dtype=complex) + 1j * (jnp.sin(n) / nn)[..., None, None] * self.gen(th); return U @ G
    def loss(self, U, y, v): return jnp.mean((self.f(U) - y) ** 2) / v
    def grad(self, U, y, v): return jax.grad(lambda th: self.loss(self.pert(U, th), y, v))(jnp.zeros(self.P))
    def qfi(self, U):
        p = self.states(U); D = jax.jacfwd(lambda th: self.states(self.pert(U, th)).reshape(-1))(jnp.zeros(self.P)).reshape(self.N, 2, self.P)
        ov = jnp.einsum('na,nak->nk', p.conj(), D)
        return jnp.real(jnp.einsum('nak,naj->kj', D.conj(), D) - jnp.einsum('nk,nj->kj', ov.conj(), ov)) / self.N

def composite(U):
    """block gates (..., E+1, tbl, 2, 2) -> one gate per block (..., E+1, 2, 2): U_{l,tbl-1} ... U_{l,0} (U_{l,0} acts first)"""
    U = np.asarray(U); C = U[..., 0, :, :]
    for t in range(1, U.shape[-3]): C = U[..., t, :, :] @ C
    return C

def embed(W, tbl):
    """one gate per block (E+1, 2, 2) -> block gates (E+1, tbl, 2, 2): W in the first gate of each block, identity in the others"""
    W = np.asarray(W); out = np.broadcast_to(np.eye(2, dtype=complex), (W.shape[0], tbl, 2, 2)).copy(); out[:, 0] = W; return out
