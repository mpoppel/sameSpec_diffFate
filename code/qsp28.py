"""NB28: exact solutions of the serial circuit from quantum signal processing (QSP).

Circuit: psi(x) = U_E RX(x) U_{E-1} ... RX(x) U_0 |0>,  f(x) = <psi|Z|psi>,  RX(x) = H D(z) H with z = e^{ix/2}, D(z) = diag(z^-1, z).
In the encoding (X) eigenbasis, W_l = H U_l H and phi(z) = W_E D W_{E-1} ... D W_0 |+>, with f = <phi|X|phi>.
Rotating the measurement: (u, v) = H phi gives f = |u|^2 - |v|^2 and |u|^2 + |v|^2 = 1, with u, v Laurent polynomials in z of degree E
and parity E.

Construction (Fejer-Riesz + layer stripping, cf. Haah 2019; GQSP, Motlagh & Wiebe 2024):
 1. |u|^2 = (1 + f) / 2 and |v|^2 = (1 - f) / 2 are non-negative trigonometric polynomials of degree E in w = z^2 = e^{ix}.
    Fejer-Riesz: each is |a(w)|^2 for a polynomial a of degree E; the roots come in pairs (r, 1/conj r) and each pair contributes
    one root to a: 2^E choices for a and 2^E for b (the combinatorial set of solution branches; 'minphase' = all roots inside).
 2. u = z^-E a(z^2), v = z^-E b(z^2) e^{i chi} (any relative phase chi), phi = H (u, v).
 3. Layer stripping: phi = sum_j c_j z^j (j = -E, -E+2, ..., E); choose W_E with rows orthogonal to c_E (row 1) and c_-E (row 2), strip
    D, recurse; finally W_0 maps |+> to the remaining constant vector.
Gauge: W_l -> G_l W_l G_{l-1}^dagger with diagonal phases G leaves the output unchanged; the flip probabilities |(W_l)_{01}|^2 are
gauge-invariant and serve as the solution's 'flip profile'."""
import numpy as np

H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
PLUS = np.array([1, 1]) / np.sqrt(2)

def fejer_riesz(g, choice, rng=None):
    """g: coefficients g_k, k = -E..E (Hermitian: g_{-k} = conj g_k), g >= 0 on |w| = 1. Returns a (E+1 coefficients, ascending powers of w)
    with |a(w)|^2 = g(w). choice: 'minphase' (all roots inside), 'maxphase', or 'random' (one root of each pair at random)."""
    E = (len(g) - 1) // 2
    r = np.roots(g[::-1])                              # w^E g(w): polynomial of degree 2E, coefficients highest first
    inside = r[np.abs(r) < 1]; outside = r[np.abs(r) >= 1]
    inside = inside[np.argsort(np.abs(inside))][:E]
    if len(inside) < E:                                # roots on the circle (g touches 0): split them evenly
        on = r[np.isclose(np.abs(r), 1, atol=1e-6)]; inside = np.r_[inside, on[: E - len(inside)]]
    picks = inside.copy()
    if choice == 'maxphase': picks = 1 / np.conj(inside)
    elif choice == 'random':
        flip = (rng or np.random.default_rng()).random(E) < 0.5; picks = np.where(flip, 1 / np.conj(inside), inside)
    a = np.poly(picks)[::-1]                           # ascending coefficients, monic up to scale
    th = np.linspace(0, 2 * np.pi, 8 * E + 8, endpoint=False); w = np.exp(1j * th)
    gv = np.real(sum(g[k + E] * w ** k for k in range(-E, E + 1))); av = np.polyval(a[::-1], w)
    s = np.sqrt(np.sum(gv) / np.sum(np.abs(av) ** 2)); return a * s

def target_to_g(yh):
    """yh: complex Fourier coefficients c_0..c_E of f (f = c_0 + 2 Re sum c_k e^{ikx}). Returns the coefficient vectors (k = -E..E) of
    (1 + f)/2 and (1 - f)/2."""
    E = len(yh) - 1; full = np.r_[np.conj(yh[1:][::-1]), yh]            # k = -E..E
    one = np.zeros(2 * E + 1, complex); one[E] = 1
    return (one + full) / 2, (one - full) / 2

def strip(phi):
    """phi: dict power -> C^2 vector, powers -E..E step 2. Returns gates W_E..W_0 (list, W_0 first) in the encoding basis."""
    E = max(phi); Ws = [None] * (E + 1); cur = dict(phi)
    for l in range(E, 0, -1):
        hi, lo = cur.get(l, np.zeros(2)), cur.get(-l, np.zeros(2))
        if np.linalg.norm(hi) > np.linalg.norm(lo):   # row 1 orthogonal to c_l, row 2 orthogonal to c_-l (c_l is orthogonal to c_-l)
            r2 = np.conj(hi) / np.linalg.norm(hi); r1 = np.array([-r2[1], r2[0]]).conj()
        elif np.linalg.norm(lo) > 0:
            r1 = np.conj(lo) / np.linalg.norm(lo); r2 = np.array([-r1[1], r1[0]]).conj()
        else: r1, r2 = np.array([1, 0]), np.array([0, 1])
        Wd = np.array([r1, r2])                        # W_l^dagger (rows)
        nxt = {}
        for j, cvec in cur.items():
            v = Wd @ cvec                              # = D(z) psi':  first component carries z^-1, second z^+1
            nxt[j + 1] = nxt.get(j + 1, 0) + np.array([v[0], 0]); nxt[j - 1] = nxt.get(j - 1, 0) + np.array([0, v[1]])
        Ws[l] = Wd.conj().T; cur = {j: v for j, v in nxt.items() if abs(j) <= l - 1 and np.linalg.norm(v) > 0}
    p0 = cur.get(0, np.zeros(2)); p0 = p0 / np.linalg.norm(p0)
    B1 = np.array([PLUS, [PLUS[1], -PLUS[0]]]).T; B2 = np.array([p0, [-np.conj(p0[1]), np.conj(p0[0])]]).T
    Ws[0] = B2 @ B1.conj().T; return Ws

def qsp_solution(yh, choice_a='minphase', choice_b='minphase', chi=0.0, rng=None):
    """exact gates U_l (computational basis, shape (E+1, 1, 2, 2)) for target coefficients yh; |f| < 1 required."""
    E = len(yh) - 1; gp, gm = target_to_g(yh)
    a = fejer_riesz(gp, choice_a, rng); b = fejer_riesz(gm, choice_b, rng) * np.exp(1j * chi)
    phi = {}
    for k in range(E + 1):                             # u = z^-E a(z^2): power z^(2k - E)
        phi[2 * k - E] = H @ np.array([a[k], b[k]])
    Ws = strip(phi); return np.stack([H @ W @ H for W in Ws])[:, None]

def flip_profile(U):
    """flip probability |(H U_l H)_{01}|^2 of every gate (gauge-invariant)"""
    W = H @ np.asarray(U)[:, 0] @ H; return np.abs(W[:, 0, 1]) ** 2


# ── high-precision path (6 Nov): the Fejer-Riesz factors are accurate to 1e-14 in double precision, but layer stripping amplifies
#    rounding (Haah 2019) and about 1% of solutions missed 1e-10 (max 1.5e-5). Here the roots are polished and the factors expanded
#    and stripped in mpmath (default 60 digits); only the final gates are rounded to double. ──────────────────────────────────────
import mpmath as mp

def _fr_mp(g, choice, rng, dps):
    E = (len(g) - 1) // 2
    with mp.workdps(dps):
        coeffs = [mp.mpc(complex(x)) for x in g[::-1]]                   # highest power first
        r0 = np.roots(g[::-1])
        roots = []
        for z in r0:                                                       # Newton polish of every double-precision root
            z = mp.mpc(complex(z))
            for _ in range(8):
                p = mp.polyval(coeffs, z, derivative=True); z = z - p[0] / p[1]
            roots.append(z)
        roots.sort(key=lambda z: abs(z))
        inside = roots[:E]
        if choice == 'maxphase': picks = [1 / mp.conj(z) for z in inside]
        elif choice == 'random':
            flip = (rng or np.random.default_rng()).random(E) < 0.5
            picks = [1 / mp.conj(z) if f else z for z, f in zip(inside, flip)]
        else: picks = inside
        a = [mp.mpc(1)]                                                    # ascending coefficients of prod (w - r)
        for r in picks:
            a = [(a[k - 1] if k > 0 else 0) - r * (a[k] if k < len(a) else 0) for k in range(len(a) + 1)]
        # scale: compare |a|^2 with g at many points of the circle
        th = [2 * mp.pi * j / (4 * E + 4) for j in range(4 * E + 4)]
        num = mp.fsum(mp.re(mp.fsum(mp.mpc(complex(g[k + E])) * mp.expjpi(2 * k * t / (2 * mp.pi)) for k in range(-E, E + 1))) for t in th)
        den = mp.fsum(abs(mp.fsum(a[k] * mp.expjpi(2 * k * t / (2 * mp.pi)) for k in range(E + 1))) ** 2 for t in th)
        s = mp.sqrt(num / den); return [x * s for x in a]

def _strip_mp(phi, dps):
    E = max(phi); Ws = [None] * (E + 1); cur = dict(phi)
    with mp.workdps(dps):
        nrm = lambda v: mp.sqrt(abs(v[0]) ** 2 + abs(v[1]) ** 2)
        for l in range(E, 0, -1):
            hi = cur.get(l, [mp.mpc(0), mp.mpc(0)]); lo = cur.get(-l, [mp.mpc(0), mp.mpc(0)])
            if nrm(hi) > nrm(lo):
                n = nrm(hi); r2 = [mp.conj(hi[0]) / n, mp.conj(hi[1]) / n]; r1 = [mp.conj(-r2[1]), mp.conj(r2[0])]
            elif nrm(lo) > 0:
                n = nrm(lo); r1 = [mp.conj(lo[0]) / n, mp.conj(lo[1]) / n]; r2 = [mp.conj(-r1[1]), mp.conj(r1[0])]
            else: r1, r2 = [mp.mpc(1), mp.mpc(0)], [mp.mpc(0), mp.mpc(1)]
            nxt = {}
            for j, cv in cur.items():
                v0 = r1[0] * cv[0] + r1[1] * cv[1]; v1 = r2[0] * cv[0] + r2[1] * cv[1]
                a0 = nxt.get(j + 1, [mp.mpc(0), mp.mpc(0)]); a0[0] += v0; nxt[j + 1] = a0
                a1 = nxt.get(j - 1, [mp.mpc(0), mp.mpc(0)]); a1[1] += v1; nxt[j - 1] = a1
            Ws[l] = np.array([[complex(mp.conj(r1[0])), complex(mp.conj(r2[0]))], [complex(mp.conj(r1[1])), complex(mp.conj(r2[1]))]])
            cur = {j: v for j, v in nxt.items() if abs(j) <= l - 1}
        p0 = cur.get(0); n = nrm(p0); p0 = np.array([complex(p0[0] / n), complex(p0[1] / n)])
    B1 = np.array([PLUS, [PLUS[1], -PLUS[0]]]).T; B2 = np.array([p0, [-np.conj(p0[1]), np.conj(p0[0])]]).T
    Ws[0] = B2 @ B1.conj().T; return Ws

def qsp_solution_mp(yh, choice_a='minphase', choice_b='minphase', chi=0.0, rng=None, dps=60):
    """as qsp_solution, in extended precision (about 0.3 s per solution at E = 24)"""
    E = len(yh) - 1; gp, gm = target_to_g(yh)
    a = _fr_mp(gp, choice_a, rng, dps); b = _fr_mp(gm, choice_b, rng, dps)
    with mp.workdps(dps):
        ph = mp.expj(chi); s2 = 1 / mp.sqrt(2)
        phi = {2 * k - E: [s2 * (a[k] + b[k] * ph), s2 * (a[k] - b[k] * ph)] for k in range(E + 1)}
    Ws = _strip_mp(phi, dps); return np.stack([H @ W @ H for W in Ws])[:, None]
