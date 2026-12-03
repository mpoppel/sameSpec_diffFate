"""NB18 starts for the width sweep.
small-angle start: end blocks (0 and E) Haar on all n qubits; middle blocks exp(i theta . P) over all 4^n - 1 Paulis of the block
(n = 1: the three Paulis), theta ~ N(0, sigma^2). Random end blocks are needed: the readout sits on the last qubit, not the encoding
wire, so with near-identity end blocks the output does not depend on x at all (c_E = 0 at sigma = 0 for n >= 2).
sigma is calibrated per width so that the median starting log10|c_E| equals one target (equal starting size across widths)."""
import numpy as np, jax.numpy as jnp
from phaselock_core import paulis, haar
from phaselock_fourier import coef_fns

def small_angle_start(c, seed, sigma):
    rng = np.random.default_rng(seed + 515); P = np.asarray(paulis(c.nq)); d = 2 ** c.nq; out = []
    for l in range(c.L + 1):
        if l in (0, c.L): out.append(haar(d, rng)[None]); continue
        h = np.einsum('k,kab->ab', rng.normal(0, sigma, P.shape[0]), P); w, v = np.linalg.eigh(h); out.append(((v * np.exp(1j * w)) @ v.conj().T)[None])
    return np.stack(out)

def haar_start(c, seed):
    """Haar on every block with the right dimension (SlotCircuit.init draws 4x4 blocks for n >= 3)"""
    rng = np.random.default_rng(seed); d = 2 ** c.nq; return np.stack([haar(d, rng)[None] for _ in range(c.L + 1)])

def start_log_cE(c, seeds, sigma, cf=None):
    cf = cf or coef_fns(c)[0]
    return np.array([np.log10(abs(np.asarray(cf(jnp.asarray(small_angle_start(c, s, sigma))))[c.E]) + 1e-300) for s in seeds])

def calibrate(c, seeds, target=-1.0, lo=0.0, hi=1.0, it=25):
    """bisection on sigma so that the median start log10|c_E| = target (decreasing in sigma over this range)"""
    cf = coef_fns(c)[0]
    for _ in range(it):
        m = 0.5 * (lo + hi); v = np.median(start_log_cE(c, seeds, m, cf))
        lo, hi = (m, hi) if v > target else (lo, m)
    return 0.5 * (lo + hi)
