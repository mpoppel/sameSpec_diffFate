"""NB13 helpers: QSP-style initialisation of the serial circuit, and the branch diagnostic (roots of the no-flip amplitude).

Serial circuit, diagonal frame: middle block l is W_l = H U_l H = [[a, -conj(b)], [b, conj(a)]]. 'No flip' (b = 0) means the block
keeps the encoding eigenstate; a circuit whose middle blocks do not flip puts all its weight on the top frequency, i.e. it starts at
the transmission-maximal configuration that QSP's standard initial guess corresponds to (Dong, Lin et al.)."""
import numpy as np

H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)

def _blk(rng, eps, flip=False):
    """diagonal-frame block with flip amplitude eps (flip=True: the complement, |a| = eps), random phases"""
    ph, ps = rng.uniform(0, 2 * np.pi, 2); s = eps if not flip else np.sqrt(1 - eps ** 2)
    a = np.sqrt(1 - s ** 2) * np.exp(1j * ph); b = s * np.exp(1j * ps); return np.array([[a, -np.conj(b)], [b, np.conj(a)]])

def qsp_init(c, seed, eps, ends='haar', delta=0.2):
    """middle blocks: no flip plus flip amplitude eps (random phases). End blocks:
       'haar' as NB1 (Haar); 'out' near no-flip (flip amplitude delta): the no-flip amplitude U00 is dominated by its lowest power,
       its roots lie outside the unit circle (the transmission-maximal branch); 'in' near full flip at both ends: U00 is dominated by
       its highest power, all its roots lie inside (the transmission-minimal branch).
       Gate convention: U_0 = H W_0, U_l = H W_l H (middle), U_E = W_E H, so that U(x) = W_E D W_{E-1} ... D W_0 in the diagonal frame."""
    U = np.array(c.init(seed)); rng = np.random.default_rng(seed + 991); E = U.shape[0] - 1
    for l in range(1, E): U[l, 0] = H @ _blk(rng, eps) @ H
    if ends != 'haar':
        U[0, 0] = H @ _blk(rng, delta, flip=(ends == 'in')); U[E, 0] = _blk(rng, delta, flip=(ends == 'in')) @ H
    return U

def amp_roots(U, E):
    """roots (in z = e^{ix}) of the circuit's amplitudes U00(x) and U10(x), each a Laurent polynomial in w = e^{ix/2} with exponents
    -E, -E+2, ..., E (sampled over 4 pi, the period of w). Returns (roots of U00, roots of U10)."""
    M = 8 * E; X = 4 * np.pi * np.arange(M) / M - 2 * np.pi
    c_, s_ = np.cos(X / 2), np.sin(X / 2); RX = np.stack([np.array([[c, -1j * s], [-1j * s, c]]) for c, s in zip(c_, s_)])
    W = U[:, 0]; S = np.broadcast_to(W[0], (M, 2, 2)).copy()
    for l in range(1, E + 1): S = np.einsum('ab,nbc->nac', W[l], np.einsum('nab,nbc->nac', RX, S))
    m = np.arange(-E, E + 1, 2); out = []
    for v in (S[:, 0, 0], S[:, 1, 0]):
        C = np.array([np.mean(v * np.exp(-1j * mm * X / 2)) for mm in m]); out.append(np.roots(C[::-1]))
    return out

def branch(U, E):
    """number of roots inside the unit circle, for U00 and U10 (of E each)"""
    ra, rb = amp_roots(U, E); return int((np.abs(ra) < 1).sum()), int((np.abs(rb) < 1).sum())

def ancilla_noflip_init(c, seed, eps):
    """ancilla analogue of the no-flip start: end blocks Haar SU(4) (as NB1); middle blocks, in the encoding qubit's diagonal frame,
    W = (|0><0| x V0 + |1><1| x V1) (R x I), with V0, V1 Haar SU(2) on the readout qubit (any operation that keeps the encoding
    eigenstate) and R = exp(-i eps (cos psi X + sin psi Y)) a small flip of the encoding qubit. Gate: U_l = (H x I) W (H x I);
    qubit 0 (first kron factor) is the encoding qubit."""
    from phaselock_core import haar
    U = np.array(c.init(seed)); rng = np.random.default_rng(seed + 991); E = U.shape[0] - 1; HI = np.kron(H, np.eye(2))
    P0, P1 = np.diag([1., 0.]), np.diag([0., 1.]); X, Y = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]])
    for l in range(1, E):
        V0, V1 = haar(2, rng), haar(2, rng); psi = rng.uniform(0, 2 * np.pi); G = np.cos(psi) * X + np.sin(psi) * Y
        R = np.cos(eps) * np.eye(2) - 1j * np.sin(eps) * G
        W = (np.kron(P0, V0) + np.kron(P1, V1)) @ np.kron(R, np.eye(2)); U[l, 0] = HI @ W @ HI
    return U
