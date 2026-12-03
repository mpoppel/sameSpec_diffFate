"""NB24: does 'small middle angles, Haar ends' hold up as a recipe? Starts and power-law targets.

Starts (serial circuit, RX encoding; NB22/NB23 seeds):
  'small'     qml.Rot angles N(0, sigma^2) on every gate, sigma^2 E = 0.24      (NB22 'small')
  'smallmid'  as 'small', but the two end gates are Haar                       (NB23 'small_haarends')
  'nf'        no-flip middle blocks, flip amplitude 0.1, Haar ends              (NB22 'nf')
Targets: power_target(E, seed, amp, p): as phaselock_core.random_target with coefficient weights k^-p, scaled to sup |y| = amp.
  p = 0 reproduces random_target('flat') and p = 1 reproduces random_target('decay') exactly (same seed -> same target)."""
import numpy as np
from phaselock_core import XD
from fact23 import start23

def start24(c, kind, seed):
    return start23(c, {'small': 'small', 'smallmid': 'small_haarends', 'nf': 'nf'}[kind], seed)

def power_target(E, seed, amp, p):
    rng = np.random.default_rng(seed)
    k = np.arange(1, E + 1); w = k.astype(float) ** (-p)
    c0, a, b = rng.standard_normal(), w * rng.standard_normal(E), w * rng.standard_normal(E)
    g = lambda x: c0 + (a[:, None] * np.cos(np.outer(k, x)) + b[:, None] * np.sin(np.outer(k, x))).sum(0)
    gd = g(XD); m = (gd.max() + gd.min()) / 2; s = amp / np.max(np.abs(gd - m))
    return lambda x: s * (g(x) - m)
