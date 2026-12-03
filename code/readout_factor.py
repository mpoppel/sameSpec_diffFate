"""
readout_factor.py -- the readout factorisation of the coefficient Jacobian (Weakness 1).

Serial circuit (paper conventions): input |0>, gates W_0..W_E in SU(2), encoding
RX(x) = exp(-i x X/2) between them, readout Z. Gates are varied in right-trivialised
Lie-algebra coordinates W_l -> W_l exp(i theta P), P in {X, Y, Z}.
State in the readout basis: psi(x) = z^{-E} (a(w), b(w)),  z = e^{ix/2}, w = e^{ix},
so f = |a|^2 - |b|^2 = 2|a|^2 - 1 on the unit circle.

What the script computes
  J      coefficient Jacobian d c / d theta  (Parseval-weighted, as in Section 3)
  D      Jacobian of theta -> (Re a, Im a, Re b, Im b)      (the "gate control" part)
  R      readout map (da, db) -> coefficients of 4 Re(conj(a) da)
  Exact identity:  J = R D.
  rho_R  private fraction of R restricted to the allowed variations
         {Re(conj(a) da + conj(b) db) = 0} (dim 2E+3), in an orthonormal basis.
         It depends only on (a, b), i.e. on the function and its QSP branch.
  kappa  sigma_{2E+3}(D) / sigma_1(D).
  Sandwich (elementary):  kappa * rho_R  <=  rho(J)  <=  rho_R / kappa.

All derivatives are exact (each gate enters linearly), no finite differences.
float64 resolves private fractions down to roughly 1e-10; below that use extended precision.

Usage
  python readout_factor.py check   --E 8                 # verify J = R D and the sandwich
  python readout_factor.py haar    --E 16 --n 10         # own branch vs minimum-phase branch, same f
  python readout_factor.py supf    --E 16 --n 16         # minimum-phase rho_R against sup|f|
  python readout_factor.py noflip  --E 16                # near-no-flip starts, flip amplitude sweep

  In your own code:  from readout_factor import analyse;  analyse(gates)
  gates = list of E+1 complex 2x2 SU(2) matrices (with several gates per block, pass the
  block products: by Lemma A.4 rho(J) is the same in block and in gate coordinates).
"""
import argparse
import numpy as np

X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.array([[1, 0], [0, -1]], complex)
PAULIS = (X, Y, Z)
HAD = np.array([[1, 1], [1, -1]], complex) / np.sqrt(2)


# ---------------------------------------------------------------- gates and starts
def haar(rng):
    q, r = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))
    q = q @ np.diag(np.diag(r) / abs(np.diag(r)))
    return q / np.sqrt(np.linalg.det(q))


def expi(v):
    """exp(i v.sigma) for real 3-vector v."""
    t = np.linalg.norm(v)
    if t == 0:
        return np.eye(2, dtype=complex)
    n = sum(vi * p for vi, p in zip(v / t, PAULIS))
    return np.cos(t) * np.eye(2) + 1j * np.sin(t) * n


def near_noflip_gate(eps, rng):
    """Rotation about the encoding axis by a random angle, tilted off it by flip amplitude eps."""
    phi = rng.uniform(0, 2 * np.pi)
    t = rng.uniform(0, 2 * np.pi)
    return expi(np.array([phi / 2, 0, 0])) @ expi(np.arcsin(eps) * np.array([0, np.cos(t), np.sin(t)]))


def haar_circuit(E, rng):
    return [haar(rng) for _ in range(E + 1)]


def noflip_circuit(E, eps, rng):
    return [haar(rng)] + [near_noflip_gate(eps, rng) for _ in range(E - 1)] + [haar(rng)]


def no_flip_product(gates):
    return float(np.prod([abs((HAD @ W @ HAD)[0, 0]) ** 2 for W in gates[1:-1]]))


# ---------------------------------------------------------------- circuit, exact derivatives
def _rx(xs):
    c, s = np.cos(xs / 2), np.sin(xs / 2)
    m = np.zeros((len(xs), 2, 2), complex)
    m[:, 0, 0] = m[:, 1, 1] = c
    m[:, 0, 1] = m[:, 1, 0] = -1j * s
    return m


def states_and_derivatives(gates, xs):
    """psi(x) on the grid, shape (n,2), and dpsi/dtheta, shape (P,n,2), P = 3(E+1)."""
    E = len(gates) - 1
    rx = _rx(xs)
    n = len(xs)
    pre = [np.tile(np.array([1, 0], complex), (n, 1))]          # state entering gate l
    for l in range(E):
        s = np.einsum('ij,nj->ni', gates[l], pre[-1])
        pre.append(np.einsum('nij,nj->ni', rx, s))
    suf = [None] * (E + 1)                                       # operator applied after gate l
    suf[E] = np.tile(np.eye(2, dtype=complex), (n, 1, 1))
    for l in range(E - 1, -1, -1):
        suf[l] = np.einsum('nij,jk,nkl->nil', suf[l + 1], gates[l + 1], rx)
    psi = np.einsum('ij,nj->ni', gates[E], pre[E])
    dpsi = []
    for l in range(E + 1):
        for P in PAULIS:
            g = gates[l] @ (1j * P)
            dpsi.append(np.einsum('nij,jk,nk->ni', suf[l], g, pre[l]))
    return psi, np.array(dpsi)


def _weighted(cfull, E):
    """Fourier coefficients c_0..c_E (complex) -> Parseval-weighted real vector."""
    v = [cfull[0].real]
    for k in range(1, E + 1):
        v += [np.sqrt(2) * cfull[k].real, np.sqrt(2) * cfull[k].imag]
    return np.array(v)


def _coef_real_fn(g, E):
    """Samples of a real trig polynomial of degree <= E on the 2E+1 grid -> weighted coefficients."""
    n = 2 * E + 1
    return _weighted(np.fft.fft(g) / n, E)


def analyse_jacobians(gates):
    E = len(gates) - 1
    n = 2 * E + 1
    xs = 2 * np.pi * np.arange(n) / n
    psi, dpsi = states_and_derivatives(gates, xs)
    zE = np.exp(1j * E * xs / 2)
    # polynomial coefficients of a, b (powers w^0..w^E) -- exact on the 2E+1 grid
    a = (np.fft.fft(zE * psi[:, 0]) / n)[:E + 1]
    b = (np.fft.fft(zE * psi[:, 1]) / n)[:E + 1]
    J = np.array([_coef_real_fn(2 * np.real(np.conj(psi[:, 0]) * d[:, 0] - np.conj(psi[:, 1]) * d[:, 1]), E)
                  for d in dpsi]).T
    D = np.array([np.concatenate([(fa := (np.fft.fft(zE * d[:, 0]) / n)[:E + 1]).real, fa.imag,
                                  (fb := (np.fft.fft(zE * d[:, 1]) / n)[:E + 1]).real, fb.imag])
                  for d in dpsi]).T
    f = np.abs(psi[:, 0]) ** 2 - np.abs(psi[:, 1]) ** 2
    return dict(E=E, a=a, b=b, J=J, D=D, f_coef=_coef_real_fn(f, E))


# ---------------------------------------------------------------- readout map and private fractions
def private_fraction(M):
    """rho = ||P_{K perp} M_top^T||_F / ||M_top^T||_F, top = last two rows (Re c_E, Im c_E)."""
    top, low = M[-2:], M[:-2]
    Q, _ = np.linalg.qr(low.T)
    pt = top.T - Q @ (Q.T @ top.T)
    return np.linalg.norm(pt) / np.linalg.norm(top)


def readout_matrices(a, b):
    """R (readout) and C (constraint) as real matrices on (Re da, Im da, Re db, Im db)."""
    E = len(a) - 1
    n = 2 * E + 1
    w = np.exp(2j * np.pi * np.arange(n) / n)
    A, B = np.polyval(a[::-1], w), np.polyval(b[::-1], w)
    R, C = [], []
    for which in (0, 1):
        for u in (1, 1j):
            for k in range(E + 1):
                d = u * w ** k
                if which == 0:
                    R.append(_coef_real_fn(4 * np.real(np.conj(A) * d), E))
                    C.append(_coef_real_fn(np.real(np.conj(A) * d), E))
                else:
                    R.append(np.zeros(2 * E + 1))
                    C.append(_coef_real_fn(np.real(np.conj(B) * d), E))
    return np.array(R).T, np.array(C).T


def readout_privacy(a, b):
    """rho_R(a, b): depends only on the polynomials, i.e. on the function and its branch."""
    E = len(a) - 1
    R, C = readout_matrices(a, b)
    _, s, Vt = np.linalg.svd(C)
    Q = Vt[2 * E + 1:].T                 # allowed variations, dimension 2E+3
    return private_fraction(R @ Q)


def reflect_roots(p, inside=True):
    """Same modulus on |w| = 1, every root moved inside (inside=True) or outside the unit disc.
    Ill-conditioned when extreme coefficients are tiny (see Appendix D.9); prefer stored
    minimum-phase gates where you have them."""
    roots = np.roots(p[::-1])
    scale = p[-1]
    new = []
    for z in roots:
        if (abs(z) > 1) == inside:
            new.append(1 / np.conj(z))
            scale = scale * (-np.conj(z))
        else:
            new.append(z)
    return np.poly(new)[::-1] * scale


def branch_counts(a, b):
    return int((abs(np.roots(a[::-1])) < 1).sum()), int((abs(np.roots(b[::-1])) < 1).sum())


def reduced_columns(E):
    """Coordinates of Theorem A.19: X, Y, Z of W_0 and Y, Z of W_1..W_E (2E+3 columns)."""
    return [0, 1, 2] + [3 * l + p for l in range(1, E + 1) for p in (1, 2)]


def analyse(gates, with_min_phase=False):
    """All quantities for one serial circuit. Returns a dict."""
    r = analyse_jacobians(gates)
    E, a, b, J, D = r['E'], r['a'], r['b'], r['J'], r['D']
    R, _ = readout_matrices(a, b)
    s = np.linalg.svd(D, compute_uv=False)
    cE = np.linalg.norm(r['f_coef'][-2:]) / np.sqrt(2)
    out = dict(
        E=E,
        Pi=no_flip_product(gates),
        Pi_from_ab=abs(a[0]) ** 2 + abs(a[-1]) ** 2 + abs(b[0]) ** 2 + abs(b[-1]) ** 2,
        abs_cE=cE,
        counts=branch_counts(a, b),
        rho_J=private_fraction(J),
        rho_R=readout_privacy(a, b),
        kappa_D=s[2 * E + 2] / s[0],
        rank_gap_D=(s[2 * E + 3] / s[0]) if len(s) > 2 * E + 3 else 0.0,
        factorisation_residual=np.linalg.norm(J - R @ D) / np.linalg.norm(J),
    )
    out['lower_bound'] = out['kappa_D'] * out['rho_R']
    S = reduced_columns(E)                       # same quantities in the coordinates of Theorem A.19
    sS = np.linalg.svd(D[:, S], compute_uv=False)
    out['rho_J_S'] = private_fraction(J[:, S])
    out['kappa_D_S'] = sS[2 * E + 2] / sS[0]
    out['lower_bound_S'] = out['kappa_D_S'] * out['rho_R']
    if with_min_phase:
        am, bm = reflect_roots(a), reflect_roots(b)
        w = np.exp(1j * np.linspace(0, 2 * np.pi, 64, endpoint=False))
        out['rho_R_min_phase'] = readout_privacy(am, bm)
        out['min_phase_f_error'] = float(np.max(abs(np.abs(np.polyval(am[::-1], w)) ** 2
                                                    - np.abs(np.polyval(a[::-1], w)) ** 2)))
    return out


def sup_abs_f(a, m=4000):
    w = np.exp(1j * np.linspace(0, 2 * np.pi, m, endpoint=False))
    return float(np.max(abs(2 * np.abs(np.polyval(a[::-1], w)) ** 2 - 1)))


# ---------------------------------------------------------------- demos
def demo_check(E, n, rng):
    print(f"E={E}: exact factorisation J = R D and the sandwich kappa*rho_R <= rho(J) <= rho_R/kappa")
    print(f"{'start':>6} {'Pi':>8} {'rho(J)':>9} {'rho_R':>9} {'kappa(D)':>9} {'resid':>8} {'sandwich':>9}")
    for kind in ['haar'] * n + [0.05, 0.2, 0.4, 0.6]:
        g = haar_circuit(E, rng) if kind == 'haar' else noflip_circuit(E, kind, rng)
        r = analyse(g)
        ok = r['lower_bound'] <= r['rho_J'] * (1 + 1e-9) and r['rho_J'] <= r['rho_R'] / r['kappa_D'] * (1 + 1e-9)
        print(f"{str(kind):>6} {r['Pi']:8.1e} {r['rho_J']:9.2e} {r['rho_R']:9.2e} {r['kappa_D']:9.2e} "
              f"{r['factorisation_residual']:8.0e} {'holds' if ok else 'FAILS':>9}")


def demo_haar(E, n, rng):
    print(f"E={E}, Haar circuits: the same function on its own branch and on the minimum-phase branch")
    print(f"{'Pi/2|cE|':>8} {'(ka,kb)':>8} {'rho(J)':>9} {'kappa(D)':>9} {'rho_R own':>10} {'rho_R MP':>9} {'f err':>7}")
    for _ in range(n):
        r = analyse(haar_circuit(E, rng), with_min_phase=True)
        print(f"{r['Pi']/(2*r['abs_cE']):8.2f} {str(r['counts']):>8} {r['rho_J']:9.1e} {r['kappa_D']:9.1e} "
              f"{r['rho_R']:10.1e} {r['rho_R_min_phase']:9.2f} {r['min_phase_f_error']:7.0e}")


def demo_supf(E, n, rng):
    print(f"E={E}, Haar functions: minimum-phase rho_R against how close |f| comes to 1")
    rows = []
    for _ in range(n):
        r = analyse_jacobians(haar_circuit(E, rng))
        a, b = r['a'], r['b']
        rows.append((sup_abs_f(a), readout_privacy(reflect_roots(a), reflect_roots(b)), readout_privacy(a, b)))
    for m, rmp, rown in sorted(rows):
        print(f"1 - sup|f| = {1-m:8.1e}   rho_R(MP) = {rmp:5.2f}   rho_R(own) = {rown:8.1e}")


def demo_noflip(E, rng):
    print(f"E={E}, near-no-flip starts: does kappa(D)*rho_R give a useful lower bound?")
    print(f"{'eps':>5} {'Pi':>8} {'rho(J)':>8} {'rho_R':>8} {'kappa(D)':>9} {'bound':>8}")
    for eps in [0.01, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8]:
        r = analyse(noflip_circuit(E, eps, rng))
        print(f"{eps:5.2f} {r['Pi']:8.1e} {r['rho_J']:8.2f} {r['rho_R']:8.2f} {r['kappa_D']:9.2e} {r['lower_bound']:8.1e}")


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('demo', choices=['check', 'haar', 'supf', 'noflip'])
    ap.add_argument('--E', type=int, default=12)
    ap.add_argument('--n', type=int, default=8)
    ap.add_argument('--seed', type=int, default=0)
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    {'check': lambda: demo_check(args.E, args.n, rng),
     'haar': lambda: demo_haar(args.E, args.n, rng),
     'supf': lambda: demo_supf(args.E, args.n, rng),
     'noflip': lambda: demo_noflip(args.E, rng)}[args.demo]()
