"""NB32: the serial circuit's stall as a property of the QSP branch (rigidity theorem, theory_link note).

realise(m, U, kind, rng)   exact realisation of the function of gates U on a chosen QSP branch (60-digit oracle, qsp28)
sym_basis(c, U)            the symmetry generators of a block circuit at gates U (gauge in the commutant of the encoding, stabiliser of the
                           input state, commutant of the readout), in right-trivialised coordinates
fibre_walk(c, U, ...)      walk along the level set of the Fourier coefficients (random fibre direction, Gauss-Newton projection back),
                           and report the relative change of the tangent kernel K = J J^T and of the private fraction"""
import numpy as np, jax, jax.numpy as jnp
from qsp28 import qsp_solution_mp
from phaselock_core import paulis, rx_layer
jax.config.update('jax_enable_x64', True)

def realise(m, U, kind, rng=None, dps=60):
    """m: opt31.Serial; U (E+1, 2, 2). kind: 'min', 'max' or 'rand'. Returns (gates (E+1, 2, 2), max |f_new - f| on the grid)."""
    E = m.E; f = np.asarray(m.f(jnp.asarray(U))); F = np.exp(-1j * np.outer(np.arange(E + 1), m.x)) / (2 * E + 1); yh = F @ f
    ch = {'min': 'minphase', 'max': 'maxphase', 'rand': 'random'}[kind]
    W = np.asarray(qsp_solution_mp(yh, ch, ch, 0.0, rng, dps))[:, 0]
    return W, float(np.abs(np.asarray(m.f(jnp.asarray(W))) - f).max())

# ── generic block circuits (phaselock_blocks.SlotCircuit with one gate per block) ─────────────────────────────────────────────
def coef_tools(c):
    E = c.E; N = 2 * E + 1; X = jnp.asarray(np.linspace(-np.pi, np.pi, N, endpoint=False)); shp = (c.L + 1, c.tbl, c.nP)
    F = np.exp(-1j * np.outer(np.arange(E + 1), np.asarray(X))) / N; sw = np.r_[1, np.sqrt(2) * np.ones(E)]
    Q = jnp.asarray(np.concatenate([(F * sw[:, None]).real, (F * sw[:, None]).imag[1:]]))
    def gen(th): return jnp.einsum('ltk,kab->ltab', th.reshape(shp) * c.mask, c.P)
    def coefs(U): return Q @ c.f(U, X)
    def J(U): return Q @ jax.jacfwd(lambda s: c.f(U + 1j * U @ gen(s), X))(jnp.zeros(int(np.prod(shp))))
    def step(U, th): return c.step(U, th.reshape(shp))
    top = [E, 2 * E]; low = [i for i in range(N) if i not in top]
    def rho(Jm):
        Ql, _ = np.linalg.qr(Jm[low].T); T = Jm[top].T; Pm = T - Ql @ (Ql.T @ T); return np.linalg.norm(Pm) / np.linalg.norm(T)
    return dict(coefs=jax.jit(coefs), J=jax.jit(J), step=jax.jit(step), rho=rho, shp=shp, P=int(np.prod(shp)))

def sym_basis(c, U):
    """orthonormal basis (P x k) of the symmetry generators at gates U (one gate per block)"""
    Pl = np.asarray(paulis(c.nq)); d = c.d; Mz = np.diag(np.asarray(c.z)); Wb = np.asarray(U)[:, 0]; L = c.L; shp = (L + 1, c.tbl, c.nP)
    Rx = np.asarray(rx_layer(jnp.asarray([0.7]), c.enc))[0]
    coord = lambda A: np.array([np.real(np.trace(Pk @ A)) / d for Pk in Pl])
    comm_enc = [G for G in Pl if np.allclose(G @ Rx, Rx @ G)]
    e0 = np.zeros(d); e0[0] = 1
    A = np.array([np.concatenate([(Pk @ e0)[1:].real, (Pk @ e0)[1:].imag]) for Pk in Pl]).T
    _, sa, vta = np.linalg.svd(A); stab = vta[int((sa > 1e-12).sum()):]
    vec = []
    for k in range(1, L + 1):
        for G in comm_enc:
            v = np.zeros(shp); v[k - 1, 0] = coord(Wb[k - 1].conj().T @ G @ Wb[k - 1]); v[k, 0] = -coord(G); vec.append(v.ravel())
    for a in stab:
        v = np.zeros(shp); v[0, 0] = a; vec.append(v.ravel())
    for G in [G for G in Pl if np.allclose(G @ Mz, Mz @ G)]:
        v = np.zeros(shp); v[-1, 0] = coord(Wb[-1].conj().T @ G @ Wb[-1]); vec.append(v.ravel())
    S = np.column_stack(vec); u, s, _ = np.linalg.svd(S, full_matrices=False); return u[:, s > 1e-9 * s[0]]

def fibre_walk(c, T, U, rng, length=0.2, sub=4, tol=1e-13, newton=30, rank_tol=1e-9):
    """Walk a total distance `length` along the level set of the coefficients, in `sub` substeps, each along a fresh random unit
    direction in ker J that is orthogonal to the symmetry generators (if there is none, along a random symmetry-free... i.e. a random
    direction in ker J: then only symmetries are available and the walk is a symmetry motion). Returns a dict of diagnostics."""
    U = jnp.asarray(U); c0 = np.asarray(T['coefs'](U)); J0 = np.asarray(T['J'](U)); K0 = J0 @ J0.T; rho0 = T['rho'](J0)
    s0 = np.linalg.svd(J0, compute_uv=False); kap0 = s0[-1] / s0[0]; n_nonsym = None; res = 0.0
    for _ in range(sub):
        Jm = np.asarray(T['J'](U)); _, s, Vt = np.linalg.svd(Jm); rank = int((s > rank_tol * s[0]).sum()); kerJ = Vt[rank:].T
        S = sym_basis(c, U); SK = kerJ @ (kerJ.T @ S); uk, sk, _ = np.linalg.svd(SK, full_matrices=False); SK = uk[:, sk > 1e-6]
        free = kerJ - SK @ (SK.T @ kerJ); uf, sf, _ = np.linalg.svd(free, full_matrices=False); free = uf[:, sf > 1e-6]
        n_nonsym = free.shape[1]
        B = free if free.shape[1] else kerJ
        v = B @ rng.normal(size=B.shape[1]); v /= np.linalg.norm(v)
        U = T['step'](U, jnp.asarray(length / sub * v))
        for _ in range(newton):                                                    # Gauss-Newton back to the level set
            r = np.asarray(T['coefs'](U)) - c0
            if np.linalg.norm(r) < tol: break
            Jm = np.asarray(T['J'](U)); U = T['step'](U, jnp.asarray(-np.linalg.lstsq(Jm, r, rcond=1e-12)[0]))
        res = float(np.linalg.norm(np.asarray(T['coefs'](U)) - c0))
    J1 = np.asarray(T['J'](U)); K1 = J1 @ J1.T; s1 = np.linalg.svd(J1, compute_uv=False)
    return dict(dK=float(np.linalg.norm(K1 - K0) / np.linalg.norm(K0)), drho=float(abs(T['rho'](J1) - rho0) / max(rho0, 1e-300)),
                dkappa=float(abs(s1[-1] / s1[0] - kap0) / kap0), rho0=float(rho0), nonsym_dim=n_nonsym, level_residual=res)

# ── no-flip identity and branch indices (theory_link v2) ─────────────────────────────────────────────────────────────────────
def _rx(x): c, s = np.cos(x / 2), np.sin(x / 2); return np.array([[c, -1j * s], [-1j * s, c]])
_H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
def branch_stats(U):
    """U (E+1, 2, 2) computational-frame gates. Returns Pi_mid (middle no-flip product), |c_E|, t_a, t_b, the number of roots of the
    Fejer-Riesz factors a, b inside the unit disc, the relative error of the identity Pi = |c_E|/2 (t_a + 1/t_a + t_b + 1/t_b), and
    min/max of f on a fine grid."""
    U = np.asarray(U); E = U.shape[0] - 1; n = 4 * E + 8; xs = 2 * np.pi * np.arange(n) / n; uv = []
    for x in xs:
        s = U[0] @ np.array([1, 0])
        for l in range(1, E + 1): s = U[l] @ (_rx(x) @ s)
        uv.append(s)
    uv = np.array(uv); z = np.exp(1j * xs / 2); Wm = np.exp(1j * np.outer(xs, np.arange(E + 1)))
    a = np.linalg.lstsq(Wm, uv[:, 0] * z ** E, rcond=None)[0]; b = np.linalg.lstsq(Wm, uv[:, 1] * z ** E, rcond=None)[0]
    f = np.abs(uv[:, 0]) ** 2 - np.abs(uv[:, 1]) ** 2; cE = abs(np.mean(f * np.exp(-1j * E * xs)))
    We = _H @ U[1:E] @ _H; Pi = float(np.prod(1 - np.abs(We[:, 0, 1]) ** 2))
    ta, tb = abs(a[-1]) / abs(a[0]), abs(b[-1]) / abs(b[0]); rhs = cE / 2 * (ta + 1 / ta + tb + 1 / tb)
    ka = int((np.abs(np.roots(a[::-1])) < 1).sum()); kb = int((np.abs(np.roots(b[::-1])) < 1).sum())
    return dict(Pi=Pi, cE=cE, ta=ta, tb=tb, ka=ka, kb=kb, id_err=abs(Pi - rhs) / Pi, fmin=float(f.min()), fmax=float(f.max()))
