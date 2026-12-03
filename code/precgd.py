"""Gradient descent with an output-space preconditioner that acts on a chosen block K of Fourier coefficients only (NB9, V2).

The loss is L = R^T R / V, with R the real, Parseval-weighted coefficient residual (Re and Im of c_w - c_w^*, weights 1 for w=0 and
sqrt 2 otherwise). Every `refresh` steps the metric M is recomputed from the coefficient Jacobian A (rows = the entries of R):
  M = identity on all rows outside K;   on the rows of K:
  'white': M_K = s (A_K A_K^T + mu I)^{-1}, s = largest eigenvalue of A_K A_K^T  (removes correlation AND magnitude differences)
  'diag' : M_K = s diag(A_K A_K^T + mu)^{-1}                                     (equalises magnitudes, keeps the correlation)
and GD with Armijo backtracking runs on L_M = R^T M R / V for `refresh` steps (M frozen, so Armijo acts on a fixed objective).
L_M has the same minimisers (R = 0) as L; convergence is judged on the true L. K empty = plain GD on L (M = I): identical to
phaselock_core.gd_armijo up to the coefficient form of the loss (Parseval, checked). The only thing a variant changes is how GD
weighs the residual of the rows in K; rows outside K are treated exactly as by plain GD."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
jax.config.update('jax_enable_x64', True)

def target_coefs(Y, E):
    N = 2 * E + 1; Y = np.asarray(Y); return np.fft.rfft(Y, axis=1) / N * ((-1.) ** np.arange(E + 1))[None, :]

def make_prec_runner(c, kmask, mode='white', refresh=50, mu_rel=1e-12, freeze=1e-14, armijo=1e-4, alpha=1.0, lam_ref=None, prof_ref=None, beta=1.0, equalize=False):
    """extra modes (NB10):
      'frac'      : M_K = s D^{-1/2} (C + mu)^{-alpha} D^{-1/2}, with D = diag(G), C = D^{-1/2} G D^{-1/2} the row correlation
                    matrix; alpha = 0 is 'diag', alpha = 1 is 'white' (graded removal of the correlation, magnitudes always equalised)
      'transplant': M_K = G^{-1/2} Gt G^{-1/2}, so that the effective Gram G M_K has the spectrum of the target Gt = Dt^{1/2} Q Lt Q^T Dt^{1/2},
                    where C = Q L Q^T; Lt = lam_ref (sorted ascending; None: own L) and Dt = max(D) * prof_ref^2 (row-norm profile
                    relative to the largest row; None: own D). Own L and own D give M_K = I (plain GD). The references are FIXED
                    (they do not follow training): use 'corrpow' for causal manipulations.
      'corrpow'   : the same construction with dynamic targets: Lt = L^beta (the circuit's own current correlation spectrum, raised to
                    beta) and Dt = own D, or max(D) on every row if equalize. beta = 1, own D: plain GD; beta = 0 + equalize: 'white';
                    beta = 1 + equalize: same effective spectrum as 'diag'; beta = 0, own D: decorrelate only, magnitudes kept;
                    beta > 1: makes the block MORE collinear than it is (injection), tracking its own evolution."""
    E = c.E; coef, _ = coef_fns(c); shp = (c.L + 1, c.tbl, c.nP)
    M0 = getattr(c, 'mask', None); M0 = jnp.ones(shp) if M0 is None else jnp.asarray(M0)
    sw = jnp.asarray(np.r_[1., np.sqrt(2) * np.ones(E)]); km = np.asarray(kmask, bool)
    kr = np.concatenate([km, km]); kr[E + 1] = False                     # rows: Re(0..E), Im(0..E); Im c_0 is identically 0
    kidx = np.flatnonzero(kr); use = len(kidx) > 0
    def resid(Us, yh):
        R = (coef(Us) - yh) * sw; return jnp.concatenate([R.real, R.imag])
    def pert(Us, th): return Us + 1j * Us @ jnp.einsum('ltk,kab->ltab', th.reshape(shp) * M0, c.P)
    def metric(Us, yh):
        if not use: return jnp.eye(2 * (E + 1))
        A = jax.jacrev(lambda th: resid(pert(Us, th), yh)[kidx])(jnp.zeros(c.nparam)); G = A @ A.T
        s = jnp.max(jnp.linalg.eigvalsh(G)); mu = mu_rel * s + 1e-300
        n = len(kidx); I = jnp.eye(n); dg = jnp.diag(G) + mu
        if mode == 'white': MK = s * jnp.linalg.inv(G + mu * I)
        elif mode == 'diag': MK = jnp.diag(s / dg)
        else:
            Dm = 1 / jnp.sqrt(dg); Cn = Dm[:, None] * G * Dm[None, :]; L, Qc = jnp.linalg.eigh(Cn); L = jnp.maximum(L, 0)
            if mode == 'frac':
                MK = s * Dm[:, None] * ((Qc * (L + mu_rel) ** (-alpha)) @ Qc.T) * Dm[None, :]
            else:                                                       # transplant (fixed references) or corrpow (dynamic)
                if mode == 'corrpow':
                    Lt = jnp.maximum(L, mu_rel) ** beta; Dt = jnp.full_like(dg, jnp.max(dg)) if equalize else dg
                else:
                    Lt = L if lam_ref is None else jnp.asarray(lam_ref)
                    Dt = dg if prof_ref is None else jnp.max(dg) * jnp.asarray(prof_ref) ** 2
                Gt = jnp.sqrt(Dt)[:, None] * ((Qc * Lt) @ Qc.T) * jnp.sqrt(Dt)[None, :]
                w_, V_ = jnp.linalg.eigh(G + mu * I); Gm = (V_ * w_ ** -0.5) @ V_.T
                MK = Gm @ Gt @ Gm
        return jnp.eye(2 * (E + 1)).at[jnp.ix_(kidx, kidx)].set(MK)
    def lossM(Us, Mm, yh, v): R = resid(Us, yh); return R @ Mm @ R / v
    def ltrue(Us, yh, v): R = resid(Us, yh); return R @ R / v
    def gradM(Us, Mm, yh, v): return jax.grad(lambda th: lossM(pert(Us, th), Mm, yh, v))(jnp.zeros(c.nparam)).reshape(shp) * M0
    def gd(state, _):
        Us, eta, Mm, yh, v, Lt = state
        Lc = lossM(Us, Mm, yh, v); g = gradM(Us, Mm, yh, v); gn2 = jnp.sum(g ** 2); active = Lt > freeze
        def cond(s): e, Ln = s; return (Ln > Lc - armijo * e * gn2) & (e > 1e-30)
        def body(s): e, _ = s; e = e / 2; return e, lossM(c.step(Us, -e * g), Mm, yh, v)
        e0 = 2.0 * eta; e, Ln = jax.lax.while_loop(cond, body, (e0, lossM(c.step(Us, -e0 * g), Mm, yh, v)))
        ok = active & (e > 1e-30) & (Ln <= Lc - armijo * e * gn2)
        Us = jnp.where(ok, c.step(Us, -e * g), Us); Lt = ltrue(Us, yh, v)
        return (Us, jnp.where(ok, e, eta), Mm, yh, v, Lt), Lt
    def block(state, _):
        Us, eta, yh, v, Lt = state; Mm = metric(Us, yh)
        (Us, eta, _, _, _, Lt), hs = jax.lax.scan(gd, (Us, eta, Mm, yh, v, Lt), None, length=refresh)
        return (Us, eta, yh, v, Lt), hs
    CH = [None]
    @jax.jit
    def run_chunk(Us, eta, Yh, V, Lt):
        def per(Us, eta, yh, v, Lt):
            s, h = jax.lax.scan(block, (Us, eta, yh, v, Lt), None, length=CH[0] // refresh); return (s[0], s[1], s[4]), h.reshape(-1)
        return jax.vmap(per)(Us, eta, Yh, V, Lt)
    def run(U0, V, Yh, iters, chunk=500, eta0=1e-3):
        CH[0] = chunk; Yh = jnp.asarray(Yh); V = jnp.asarray(V)
        Lt = jax.vmap(ltrue)(U0, Yh, V); Us, eta = U0, jnp.full(U0.shape[0], eta0); H = [np.asarray(Lt)[:, None]]
        for k in range(iters // chunk):
            (Us, eta, Lt), h = run_chunk(Us, eta, Yh, V, Lt); H.append(np.asarray(h))
            if bool(jnp.all(Lt <= freeze)): break
        H = np.concatenate(H, 1)
        if H.shape[1] < iters + 1: H = np.concatenate([H, np.repeat(H[:, -1:], iters + 1 - H.shape[1], 1)], 1)
        return H, Us
    def block_stats(Us, yh):
        """sorted correlation eigenvalues and row-norm profile (relative to the largest) of the K rows at Us"""
        A = jax.jacrev(lambda th: resid(pert(Us, th), yh)[kidx])(jnp.zeros(c.nparam)); G = A @ A.T; dg = jnp.diag(G)
        Dm = 1 / jnp.sqrt(dg); L = jnp.linalg.eigvalsh(Dm[:, None] * G * Dm[None, :]); return L, jnp.sqrt(dg / jnp.max(dg))
    run.block_stats = jax.jit(block_stats)
    return run, ltrue
