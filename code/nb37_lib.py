"""NB37: numerical checks of four running-text statements (24 Nov 2026).

C1  H = X, M = Z, |0> without loss of generality (one qubit; Lean: Wlog.wlog_frame)
C2  the hypotheses of Theorem 4.1 hold at Haar gates: full rank of J (float64 at E = 8; 50 digits at E = 24) and input state off the
    encoding axis (Lean: AxisGeneric.rigid_hyp_generic)
C3  two realisations on the same branch have the same J J^T; a different branch has a different one (Lean: BranchFacts.branch_gram)
C4  t gates per block: J_gates J_gates^T = t J_blocks J_blocks^T (Lean: MultiGate.gram_stack)

Circuit: psi(x) = W_E S(x) W_{E-1} ... S(x) W_0 |psi_in>, f(x) = <psi|M|psi>, S = R_X unless stated. J is the derivative of f on the
2E+1 equispaced points x_n = -pi + 2 pi n / (2E+1) in the Lie-algebra coordinates W_l -> W_l exp(i s P), P in {X, Y, Z}; the coefficient
layout of the paper differs by a fixed orthogonal matrix, which changes neither rank, nor singular values, nor equality of J J^T.
"""
import numpy as np
import mpmath as mp
from scipy.linalg import expm

I2 = np.eye(2, dtype=complex)
PX = np.array([[0, 1], [1, 0]], complex); PY = np.array([[0, -1j], [1j, 0]]); PZ = np.array([[1, 0], [0, -1]], complex)
PAULI = np.stack([PX, PY, PZ])
HD = np.array([[1, 1], [1, -1]], complex) / np.sqrt(2)


def grid(E): N = 2 * E + 1; return -np.pi + 2 * np.pi * np.arange(N) / N


def rx(x): c, s = np.cos(x / 2), np.sin(x / 2); return np.array([[c, -1j * s], [-1j * s, c]])


def haar(rng, n=2):
    z = (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z); d = np.diag(r); return q * (d / np.abs(d))


def haar_su2(rng): U = haar(rng); return U / np.sqrt(np.linalg.det(U))


# ── the model and its Jacobian (adjoint method) ───────────────────────────────────────────────────────────────────────────────────
def f_model(W, x, S=rx, M=PZ, psi=np.array([1, 0], complex)):
    s = psi.astype(complex)
    for l, Wl in enumerate(W):
        s = Wl @ s
        if l < len(W) - 1: s = S(x) @ s
    return float(np.real(np.conj(s) @ M @ s))


def jac(W, M=PZ):
    """J (N x 3(E+1)): column (l, p) = d f / d s along W_l -> W_l exp(i s P_p)."""
    E = len(W) - 1; xs = grid(E); J = np.zeros((len(xs), 3 * (E + 1)))
    for n, x in enumerate(xs):
        R = rx(x); u = []; s = np.array([1, 0], complex)
        for l in range(E + 1):
            u.append(s); s = W[l] @ s
            if l < E: s = R @ s
        v = M @ s                                                    # v_l = T_l^dag M psi, T_l = everything after gate l
        for l in range(E, -1, -1):
            b = W[l].conj().T @ v
            for p in range(3): J[n, 3 * l + p] = -2 * np.imag(np.conj(b) @ PAULI[p] @ u[l])
            v = R.conj().T @ b
    return J


def jac_blocks(G):
    """gate-level J for G (E+1, t, 2, 2); block l = G[l, t-1] ... G[l, 0] (later gates to the left)."""
    E, t = G.shape[0] - 1, G.shape[1]; xs = grid(E); J = np.zeros((len(xs), 3 * t * (E + 1)))
    blk = [np.linalg.multi_dot([G[l, g] for g in range(t - 1, -1, -1)]) if t > 1 else G[l, 0] for l in range(E + 1)]
    for n, x in enumerate(xs):
        R = rx(x); s = np.array([1, 0], complex); u = []
        for l in range(E + 1):
            ul = []; w = s
            for g in range(t): ul.append(w); w = G[l, g] @ w
            u.append(ul); s = w
            if l < E: s = R @ s
        v = PZ @ s
        for l in range(E, -1, -1):
            w = v
            for g in range(t - 1, -1, -1):
                b = G[l, g].conj().T @ w
                for p in range(3): J[n, 3 * (t * l + g) + p] = -2 * np.imag(np.conj(b) @ PAULI[p] @ u[l][g])
                w = b
            v = R.conj().T @ w
    return J, np.stack(blk)


def jac_mp(W, dps=50):
    """J in mpmath (gates rounded to double first, then exact arithmetic at dps digits)."""
    E = len(W) - 1
    with mp.workdps(dps):
        Wm = [[[mp.mpc(complex(W[l][i, j])) for j in range(2)] for i in range(2)] for l in range(E + 1)]
        Pm = [[[mp.mpc(complex(PAULI[p][i, j])) for j in range(2)] for i in range(2)] for p in range(3)]
        mv = lambda A, v: [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]]
        mhv = lambda A, v: [mp.conj(A[0][0]) * v[0] + mp.conj(A[1][0]) * v[1], mp.conj(A[0][1]) * v[0] + mp.conj(A[1][1]) * v[1]]
        N = 2 * E + 1; J = mp.matrix(N, 3 * (E + 1))
        for n in range(N):
            x = -mp.pi + 2 * mp.pi * n / N; c, s_ = mp.cos(x / 2), mp.sin(x / 2)
            R = [[mp.mpc(c), mp.mpc(0, -s_)], [mp.mpc(0, -s_), mp.mpc(c)]]
            s = [mp.mpc(1), mp.mpc(0)]; u = []
            for l in range(E + 1):
                u.append(s); s = mv(Wm[l], s)
                if l < E: s = mv(R, s)
            v = [s[0], -s[1]]
            for l in range(E, -1, -1):
                b = mhv(Wm[l], v)
                for p in range(3):
                    Pu = mv(Pm[p], u[l]); J[n, 3 * l + p] = -2 * mp.im(mp.conj(b[0]) * Pu[0] + mp.conj(b[1]) * Pu[1])
                v = mhv(R, b)
        return J


def sigma_min_mp(J, dps=50):
    with mp.workdps(dps):
        G = J * J.T; ev = mp.eigsy(G, eigvals_only=True); ev = sorted(ev[i] for i in range(G.rows))
        return mp.sqrt(ev[0]), mp.sqrt(ev[-1])


# ── C1 ────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────
def c1_instance(E, rng):
    UH, UM = haar(rng), haar(rng); H = UH @ PZ @ UH.conj().T; M = UM @ PZ @ UM.conj().T      # eigenvalues +-1
    psi = rng.standard_normal(2) + 1j * rng.standard_normal(2); psi /= np.linalg.norm(psi)
    W = [haar(rng) for _ in range(E + 1)]
    V = UH @ HD; VM = UM; V0 = np.array([[psi[0], -np.conj(psi[1])], [psi[1], np.conj(psi[0])]])   # H = V X V^dag, M = VM Z VM^dag
    Wr = [V.conj().T @ W[0] @ V0] + [V.conj().T @ Wl @ V for Wl in W[1:-1]] + [VM.conj().T @ W[-1] @ V]
    SH = lambda x: expm(-1j * x / 2 * H)
    xs = rng.uniform(-np.pi, np.pi, 16)
    d = max(abs(f_model(W, x, S=SH, M=M, psi=psi) - f_model(Wr, x)) for x in xs)
    dets = [abs(np.linalg.det(A)) for A in (V, VM, V0)]
    return d, max(abs(t - 1) for t in dets)


# ── C3: the QSP oracle of NB28 (double precision; Fejer-Riesz + layer stripping) ─────────────────────────────────────────────────
PLUS = np.array([1, 1]) / np.sqrt(2)


def fejer_riesz(g, picks_flip):
    E = (len(g) - 1) // 2; r = np.roots(g[::-1]); r = r[np.argsort(np.abs(r))]; inside = r[:E]
    picks = np.where(picks_flip, 1 / np.conj(inside), inside); a = np.poly(picks)[::-1]
    th = np.linspace(0, 2 * np.pi, 8 * E + 8, endpoint=False); w = np.exp(1j * th)
    gv = np.real(sum(g[k + E] * w ** k for k in range(-E, E + 1))); av = np.polyval(a[::-1], w)
    return a * np.sqrt(np.sum(gv) / np.sum(np.abs(av) ** 2))


def target_to_g(yh):
    E = len(yh) - 1; full = np.r_[np.conj(yh[1:][::-1]), yh]; one = np.zeros(2 * E + 1, complex); one[E] = 1
    return (one + full) / 2, (one - full) / 2


def strip(phi):
    E = max(phi); Ws = [None] * (E + 1); cur = dict(phi)
    for l in range(E, 0, -1):
        hi, lo = cur.get(l, np.zeros(2)), cur.get(-l, np.zeros(2))
        if np.linalg.norm(hi) > np.linalg.norm(lo):
            r2 = np.conj(hi) / np.linalg.norm(hi); r1 = np.array([-r2[1], r2[0]]).conj()
        else:
            r1 = np.conj(lo) / np.linalg.norm(lo); r2 = np.array([-r1[1], r1[0]]).conj()
        Wd = np.array([r1, r2]); nxt = {}
        for j, cv in cur.items():
            v = Wd @ cv
            nxt[j + 1] = nxt.get(j + 1, 0) + np.array([v[0], 0]); nxt[j - 1] = nxt.get(j - 1, 0) + np.array([0, v[1]])
        Ws[l] = Wd.conj().T; cur = {j: v for j, v in nxt.items() if abs(j) <= l - 1}
    p0 = cur[0] / np.linalg.norm(cur[0])
    B1 = np.array([PLUS, [PLUS[1], -PLUS[0]]]).T; B2 = np.array([p0, [-np.conj(p0[1]), np.conj(p0[0])]]).T
    Ws[0] = B2 @ B1.conj().T; return Ws


def realise(yh, flips_a, flips_b, chi):
    """gates (paper frame) realising f with the given root choices; chi = relative phase of b (free on a branch)."""
    E = len(yh) - 1; gp, gm = target_to_g(yh)
    a = fejer_riesz(gp, flips_a); b = fejer_riesz(gm, flips_b) * np.exp(1j * chi)
    phi = {2 * k - E: HD @ np.array([a[k], b[k]]) for k in range(E + 1)}
    return [HD @ Wl @ HD for Wl in strip(phi)]


def random_target(E, rng, amp=0.9):
    k = np.arange(1, E + 1); c0, a, b = rng.standard_normal(), rng.standard_normal(E), rng.standard_normal(E)
    xd = np.linspace(-np.pi, np.pi, 4096, endpoint=False)
    g = lambda x: c0 + (a[:, None] * np.cos(np.outer(k, x)) + b[:, None] * np.sin(np.outer(k, x))).sum(0)
    gd = g(xd); m = (gd.max() + gd.min()) / 2; s = amp / np.max(np.abs(gd - m))
    yh = np.zeros(E + 1, complex); yh[0] = s * (c0 - m); yh[1:] = s * (a - 1j * b) / 2         # f = c0 + 2 Re sum c_k e^{ikx}
    return yh


def f_of_coefs(yh, x): E = len(yh) - 1; return float(np.real(yh[0] + 2 * sum(yh[k] * np.exp(1j * k * x) for k in range(1, E + 1))))


def rel(A, B): return np.linalg.norm(A - B) / np.linalg.norm(B)


def gate_distance(W1, W2):
    """max over gates of min over a global phase of the entrywise distance (gates differ beyond a phase per gate)."""
    out = 0.0
    for A, B in zip(W1, W2):
        ph = np.vdot(B.ravel(), A.ravel()); ph = ph / abs(ph) if abs(ph) > 0 else 1
        out = max(out, np.abs(A - ph * B).max())
    return out


# ── C5 ────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────
def unitary_mp(U, dps=50):
    """Round a double gate to an exactly unitary gate at dps digits (Gram-Schmidt on the columns)."""
    with mp.workdps(dps):
        a = [mp.mpc(complex(U[0, 0])), mp.mpc(complex(U[1, 0]))]
        na = mp.sqrt(abs(a[0]) ** 2 + abs(a[1]) ** 2); a = [a[0] / na, a[1] / na]
        d = mp.mpc(complex(np.linalg.det(U))); d = d / abs(d)          # keep the determinant phase
        b = [-mp.conj(a[1]) * d, mp.conj(a[0]) * d]                      # second column orthonormal to the first, det = d
        return [[a[0], b[0]], [a[1], b[1]]]


def endgate_terms(W, dps=50):
    """|c_E| from the 2E+1 grid and (1/2) Pi sin(alpha) sin(beta), both at dps digits with exactly unitary gates.
    Encoding basis |+>, |->; input |0>; readout Z."""
    E = len(W) - 1
    with mp.workdps(dps):
        Wm = [unitary_mp(Wl, dps) for Wl in W]
        r2 = 1 / mp.sqrt(2); Hm = [[r2, r2], [r2, -r2]]
        mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        mv = lambda A, v: [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]]
        N = 2 * E + 1; cE = mp.mpc(0)
        for n in range(N):
            x = -mp.pi + 2 * mp.pi * n / N; c, s_ = mp.cos(x / 2), mp.sin(x / 2)
            R = [[mp.mpc(c), mp.mpc(0, -s_)], [mp.mpc(0, -s_), mp.mpc(c)]]
            s = [mp.mpc(1), mp.mpc(0)]
            for l in range(E + 1):
                s = mv(Wm[l], s)
                if l < E: s = mv(R, s)
            f = abs(s[0]) ** 2 - abs(s[1]) ** 2
            cE += f * mp.expj(-E * x)
        cE = abs(cE) / N
        Wt = [mm(Hm, mm(Wl, Hm)) for Wl in Wm]                          # gates in the encoding basis
        Pi = mp.mpf(1)
        for l in range(1, E): Pi *= abs(Wt[l][0][0]) ** 2
        psi = mv(Hm, mv(Wm[0], [mp.mpc(1), mp.mpc(0)]))                  # W_0|0> in the encoding basis
        sa = 2 * abs(psi[0]) * abs(psi[1])
        row = mm(Wm[E], Hm)[0]                                           # readout row <0| W_E, in the encoding basis
        sb = 2 * abs(row[0]) * abs(row[1])
        return cE, Pi * sa * sb / 2


def endgate_f64(W):
    E = len(W) - 1; xs = grid(E); N = len(xs)
    f = np.array([f_model(W, x) for x in xs]); cE = abs(np.sum(f * np.exp(-1j * E * xs))) / N
    Wt = [HD @ Wl @ HD for Wl in W]; Pi = np.prod([abs(Wt[l][0, 0]) ** 2 for l in range(1, E)])
    psi = HD @ W[0][:, 0]; row = (W[E] @ HD)[0]
    return cE, Pi * 2 * abs(psi[0]) * abs(psi[1]) * 2 * abs(row[0]) * abs(row[1]) / 2


# ── C6 ────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────
from scipy.optimize import minimize as _minimize


def coef_jac(W):
    """Coefficient Jacobian (2E+1) x 3(E+1), Parseval-weighted rows c_0, Re c_1..Re c_E, Im c_1..Im c_E."""
    E = len(W) - 1; N = 2 * E + 1; X = grid(E)
    F = np.exp(-1j * np.outer(np.arange(E + 1), X)) / N; sw = np.r_[1, np.sqrt(2) * np.ones(E)]
    Q = np.concatenate([(F * sw[:, None]).real, (F * sw[:, None]).imag[1:]])
    return Q @ jac(W)


def private_fraction(Jc):
    E = (Jc.shape[0] - 1) // 2; top = [E, 2 * E]; low = [i for i in range(2 * E + 1) if i not in top]
    Ql, _ = np.linalg.qr(Jc[low].T); T = Jc[top].T; Pm = T - Ql @ (Ql.T @ T)
    return np.linalg.norm(Pm) / np.linalg.norm(T)


def middle_gate(q, ph_keep, ph_flip):
    """Middle gate with flip probability q in the encoding basis, returned in the computational basis."""
    a = np.sqrt(1 - q) * np.exp(1j * ph_keep); b = np.sqrt(q) * np.exp(1j * ph_flip)
    return HD @ np.array([[a, -np.conj(b)], [b, np.conj(a)]]) @ HD


def no_flip_product(W): return float(np.prod([abs((HD @ Wl @ HD)[0, 0]) ** 2 for Wl in W[1:-1]]))


def end_sines(W):
    psi = HD @ W[0][:, 0]; row = (W[-1] @ HD)[0]
    return 2 * abs(psi[0]) * abs(psi[1]), 2 * abs(row[0]) * abs(row[1])


def _su2(v): return expm(1j * (v[0] * PX + v[1] * PY + v[2] * PZ))


def build_fixed_pi(par, E, Pi):
    """Gates with no-flip product exactly Pi: end gates free, flip shares and phases of the middle gates free."""
    k = 6; ph = par[k:k + 2 * (E - 1)].reshape(E - 1, 2); k += 2 * (E - 1)
    w = np.exp(par[k:k + E - 1]); w /= w.sum(); qs = 1 - np.exp(w * np.log(Pi))
    return [_su2(par[0:3])] + [middle_gate(qs[l], ph[l, 0], ph[l, 1]) for l in range(E - 1)] + [_su2(par[3:6])]


def adversarial_smin(E, Pi, s0, rng, restarts=3):
    """Minimise sigma_min(J) over gates with no-flip product Pi and sin(alpha), sin(beta) >= s0."""
    def obj(par):
        W = build_fixed_pi(par, E, Pi); sa, sb = end_sines(W)
        return np.log(np.linalg.svd(coef_jac(W), compute_uv=False)[-1]) + 50 * (max(0, s0 - sa) + max(0, s0 - sb))
    best = None
    for _ in range(restarts):
        x0 = rng.normal(size=6 + 3 * (E - 1)) * np.r_[np.ones(6), 3 * np.ones(2 * (E - 1)), 0.5 * np.ones(E - 1)]
        res = _minimize(obj, x0, method='Powell', options={'maxiter': 4000, 'xtol': 1e-4, 'ftol': 1e-6})
        if best is None or res.fun < best.fun: best = res
    return build_fixed_pi(best.x, E, Pi)
