"""NB23: why does the small-angle start lose to the no-flip start on decaying targets? Starts that separate the candidate causes.

All starts are for the serial circuit with RX encoding. sigma(kappa) = sqrt(kappa / E) on the qml.Rot angles.
  'small'          qml.Rot angles N(0, sigma^2) on every gate, kappa = 0.24 (= NB22 'small', same seeds -> the same starts)
  'small_phase'    as 'small', then every MIDDLE gate is multiplied by RX(psi), psi ~ U[0, 2 pi).  RX commutes with the encoding,
                   so every middle flip probability and |phi_l| is unchanged: the middle product is IDENTICAL to 'small'; only the
                   phases of the no-flip factors are randomised (the start is no longer near the coherent point RX(E x))
  'small_haarends' as 'small', but the two end gates are Haar (as in 'nf'); middle gates identical to 'small'
  'small_both'     random middle phases AND Haar ends: 'nf' with Gaussian instead of fixed flip amplitudes
  'nf'             no-flip middle blocks, flip amplitude 0.1, random phases, Haar ends (starts14 'nf' = NB22 'nf')
  'small_k06'      as 'small' with kappa = 0.06 (four times fewer flips: closer to no-flip AND closer to the coherent point)
"""
import numpy as np
from starts14 import serial_start
from starts15 import serial_rot_start

def rx(psi):
    c, s = np.cos(psi / 2), np.sin(psi / 2)
    return np.array([[c, -1j * s], [-1j * s, c]])

def sigma(E, kappa): return float(np.sqrt(kappa / E))

KINDS = ('small', 'small_phase', 'small_haarends', 'small_both', 'nf', 'small_k06')

def start23(c, kind, seed):
    E = c.E
    if kind == 'nf': return serial_start(c, seed, 'nf')
    U = np.array(serial_rot_start(c, seed, 'gauss', sigma(E, 0.06 if kind == 'small_k06' else 0.24)))
    if kind in ('small_phase', 'small_both'):
        rng = np.random.default_rng(seed + 2323)
        for l in range(1, E): U[l, 0] = rx(rng.uniform(0, 2 * np.pi)) @ U[l, 0]
    if kind in ('small_haarends', 'small_both'):
        H = np.asarray(c.init(seed)); U[0], U[E] = H[0], H[E]
    return U
