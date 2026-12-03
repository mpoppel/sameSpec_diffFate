"""Pinning diagnostics (NB12). Real layout of the Parseval-weighted residual and Jacobian: rows Re c_0..c_E, Im c_1..c_E, with
weights 1 (w = 0) and sqrt 2 (w >= 1), so that the loss is |R|^2 / V and the Gauss-Newton matrix is 2 J^T J / V."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
jax.config.update('jax_enable_x64', True)

def idx(E, ws):
    """rows of the frequencies ws in the real layout"""
    return [w for w in ws] + [E + w for w in ws if w > 0]

def real_layout(C, E):
    sw = np.r_[1., np.sqrt(2) * np.ones(E)]; C = np.asarray(C) * sw.reshape((-1,) + (1,) * (np.ndim(C) - 1))
    return np.concatenate([C.real, C.imag[1:]])

def private(Jr, E, w, others):
    """fraction of the rows of frequency w (Re, Im) outside the span of the rows of the frequencies `others`; also the projected rows"""
    T = Jr[idx(E, [w])].T
    if len(others) == 0: return 1.0, T
    A = Jr[idx(E, others)]; Q, _ = np.linalg.qr(A.T); P = T - Q @ (Q.T @ T); return float(np.linalg.norm(P) / np.linalg.norm(T)), P

def batch_fns(c, chunk=10):
    coef, cj = coef_fns(c); vc, vj = jax.jit(jax.vmap(coef)), jax.jit(jax.vmap(cj))
    def batch(U):
        CF = np.concatenate([np.asarray(vc(U[i:i + chunk])) for i in range(0, U.shape[0], chunk)])
        CJ = np.concatenate([np.asarray(vj(U[i:i + chunk])) for i in range(0, U.shape[0], chunk)]); return CF, CJ
    return batch

def diagnostics(CF, CJ, yh, E):
    """at one point: |c_E|, |residual| of c_E and of all lower frequencies, the pull of the c_E residual on the parameters (a) and of the
    lower residuals (b) — the GD direction is -(a + b) — their cosine, the private fraction dE of the c_E rows w.r.t. all lower rows,
    and the per-frequency |residual| (Parseval-weighted)"""
    Rr = real_layout(CF - yh, E); Jr = real_layout(CJ, E); tE, low = idx(E, [E]), idx(E, range(E))
    a = Jr[tE].T @ Rr[tE]; b = Jr[low].T @ Rr[low]; na, nb = np.linalg.norm(a), np.linalg.norm(b)
    dE, _ = private(Jr, E, E, list(range(E)))
    R = np.abs((CF - yh) * np.r_[1., np.sqrt(2) * np.ones(E)])
    return dict(cE=float(abs(CF[E])), rE=float(np.linalg.norm(Rr[tE])), rlow=float(np.linalg.norm(Rr[low])), pullE=float(na), pulllow=float(nb),
                cos=float(a @ b / (na * nb + 1e-300)), dE=dE, gE=float(np.linalg.norm(Jr[tE]))), R

def release_prediction(CF, CJ, yh, E, V, drop):
    """linear prediction of the decay rate of the c_E residual when the frequencies in `drop` are removed from the loss: the c_E residual
    can only move along the part of its rows outside the span of the rows still in the loss, kappa = (2/V) rho^T P P^T rho / |rho|^2"""
    Rr = real_layout(CF - yh, E); Jr = real_layout(CJ, E); rho = Rr[idx(E, [E])]; rh = rho / np.linalg.norm(rho)
    keep = [w for w in range(E) if w not in drop]; d, P = private(Jr, E, E, keep)
    return dict(d=d, kappa=float(2 / V * rh @ (P.T @ P) @ rh), smax=float(np.linalg.svd(Jr, compute_uv=False)[0]))
