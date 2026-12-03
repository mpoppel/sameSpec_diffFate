"""NB14 initial gates. All starts keep NB1's Haar end blocks unless stated; 'middle' = gate indices 1..E-1.

Diagonal frame of the encoding qubit (RX encoding): W_l = H U_l H for the serial circuit, (H x I) U_l (H x I) for the ancilla.
No-flip = W_l keeps the encoding eigenstates = U_l commutes with the encoding generator X (an RX rotation for the serial circuit)."""
import numpy as np
from qsp13 import H, _blk
from phaselock_core import haar

def serial_start(c, seed, kind, eps=0.1, swap_a2=1e-8, swap_at=None, sigma=0.1):
    """kind:
       'nf'        no-flip middle blocks with flip amplitude eps, random phases (NB13 'mid'; RX rotations of random, large angle)
       'nf_swap'   as 'nf', but ONE middle block (index swap_at, default the middle) nearly swaps the eigenstates: |alpha|^2 = swap_a2.
                   c_E drops by the factor swap_a2; the other 22 blocks stay no-flip (tests size vs near-commuting gates)
       'fixed'     every middle block = one fixed gate with |alpha|^2 = 1/2 (half flip), times a small random rotation (Lie
                   coordinates N(0, sigma^2)): a low-randomness start whose top coefficient is small (about 2^-(E-1))
       'gauss'     every gate (ends included) exp(i theta . sigma_vec), theta ~ N(0, sigma^2): the small-angle start of Zhang et al.
                   (near identity, hence near no-flip for RX encoding)"""
    U = np.array(c.init(seed)); rng = np.random.default_rng(seed + 991); E = U.shape[0] - 1
    P = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1.])]
    def expi(th):
        h = sum(t * p for t, p in zip(th, P)); w, v = np.linalg.eigh(h); return (v * np.exp(1j * w)) @ v.conj().T
    if kind in ('nf', 'nf_swap'):
        k0 = E // 2 if swap_at is None else swap_at
        for l in range(1, E):
            if kind == 'nf_swap' and l == k0:
                b = _blk(rng, np.sqrt(1 - swap_a2))                     # flip amplitude sqrt(1 - a2): |alpha|^2 = a2
            else: b = _blk(rng, eps)
            U[l, 0] = H @ b @ H
    elif kind == 'fixed':
        F = np.array([[1, -1], [1, 1]]) / np.sqrt(2)                   # |alpha|^2 = 1/2 in the diagonal frame
        for l in range(1, E): U[l, 0] = H @ (F @ expi(rng.normal(0, sigma, 3))) @ H
    elif kind == 'gauss':
        for l in range(E + 1): U[l, 0] = expi(rng.normal(0, sigma, 3))
    else: raise ValueError(kind)
    return U

def ancilla_start(c, seed, kind, eps=0.1, swap_a2=1e-8, swap_at=None):
    """'nf' as qsp13.ancilla_noflip_init; 'nf_swap': one middle block's encoding-qubit part nearly swaps the eigenstates
       (no-flip amplitude sqrt(swap_a2)): every top path is multiplied by sqrt(swap_a2), so c_E drops by swap_a2 — the same
       manipulation as the serial 'nf_swap'"""
    U = np.array(c.init(seed)); rng = np.random.default_rng(seed + 991); E = U.shape[0] - 1; HI = np.kron(H, np.eye(2))
    P0, P1 = np.diag([1., 0.]), np.diag([0., 1.]); X, Y = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]])
    k0 = E // 2 if swap_at is None else swap_at
    for l in range(1, E):
        V0, V1 = haar(2, rng), haar(2, rng); psi = rng.uniform(0, 2 * np.pi); G = np.cos(psi) * X + np.sin(psi) * Y
        e = np.arccos(np.sqrt(swap_a2)) if (kind == 'nf_swap' and l == k0) else eps
        R = np.cos(e) * np.eye(2) - 1j * np.sin(e) * G
        U[l, 0] = HI @ ((np.kron(P0, V0) + np.kron(P1, V1)) @ np.kron(R, np.eye(2))) @ HI
    return U
