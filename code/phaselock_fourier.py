"""Fourier-domain Jacobian for the phaselock circuits, computed by propagating the state as a Laurent polynomial in e^{ix/2}.

Why: the grid Jacobian J (n = 2E+1 samples) has O(1) entries; its Fourier rows for the top frequencies are ~10^(-0.45 w) smaller
and are formed by cancellation in the FFT, so in float64 they carry an absolute error ~1e-16 * |J| and a RELATIVE error that grows
like 10^(0.45 w - 16). Propagating polynomial coefficients forms every coefficient as a sum over paths of products of gate entries:
the top coefficient (one path pair in the serial circuit) has full relative precision whatever its size.

Conventions (match the FFT rows used in NB5/NB6): for the grid x_n = -pi + 2 pi n / N, np.fft.rfft(J, axis=0)[w] = N (-1)^w dc_w,
where f(x) = sum_w c_w e^{i w x}. coef_jac returns dc_w (complex, w = 0..E); fft_equiv() rescales to the FFT rows.
"""
import numpy as np, jax, jax.numpy as jnp
jax.config.update('jax_enable_x64', True)

_H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)

def _mask(c):
    m = getattr(c, 'mask', None)
    return jnp.ones((c.L + 1, c.tbl, c.nP)) if m is None else jnp.asarray(m)

def coef_fns(c):
    """returns (coef, cjac): coef(Us) -> c_w, w = 0..E (complex); cjac(Us) -> d c_w / d theta (E+1, nparam), complex,
    derivative w.r.t. the same right-trivialised Lie coordinates as c.jac (all nparam columns; use c.active for masked circuits)."""
    E, L, tb, nP, d = c.E, c.L, c.tbl, c.nP, c.d
    nq = int(np.log2(d)); encq = [q for q, e in enumerate(c.enc) if e]   # encoding wires (first factor of the kron = qubit 0)
    Hq = np.array([[1.]])
    for q in range(nq): Hq = np.kron(Hq, _H if q in encq else np.eye(2))
    Hq = jnp.asarray(Hq)
    # D = diag(e^{-ix/2}, e^{+ix/2}) on every encoding wire: basis state b shifts the exponent m (units of x/2) by sh[b]
    sh = np.array([sum(2 * ((b >> (nq - 1 - q)) & 1) - 1 for q in encq) for b in range(d)])
    shifts = [(int(v), jnp.asarray(sh == v)) for v in sorted(set(sh))]
    z = jnp.asarray(c.z); M = _mask(c); P = c.P; K = 2 * E + 1; ii, ww = jnp.arange(K), jnp.arange(E + 1)   # m = -E..E, index m + E
    def blocks(Us):
        W = Us[:, 0]
        for t in range(1, tb): W = jnp.einsum('lab,lbc->lac', Us[:, t], W)
        return W
    def amps(Us):
        W = blocks(Us); A = jnp.zeros((K, d), complex).at[E].set(W[0][:, 0])
        def layer(A, Wl):
            A = A @ Hq.T
            A = sum(jnp.where(msk[None, :], jnp.roll(A, v, axis=0), 0) for v, msk in shifts)   # m -> m + sh[b] (no wrap: |m| <= E)
            return (A @ Hq.T) @ Wl.T, None
        A, _ = jax.lax.scan(layer, A, W[1:]); return A
    def coef(Us):
        A = amps(Us); B = A * z[None, :]
        # c_w = sum_m conj(A[m]) . B[m + 2w]: gather the 2w-th superdiagonal of G = conj(A) B^T
        G = jnp.conj(A) @ B.T; j = ii[None, :] + 2 * ww[:, None]
        return jnp.sum(jnp.where(j < K, G[ii[None, :], jnp.minimum(j, K - 1)], 0), axis=1)
    def pert(Us, th): return Us + 1j * Us @ jnp.einsum('ltk,kab->ltab', th * M, P)
    def cjac(Us): return jax.jacfwd(lambda th: coef(pert(Us, th.reshape(L + 1, tb, nP))))(jnp.zeros((L + 1) * tb * nP))
    return jax.jit(coef), jax.jit(cjac)

def fft_equiv(C, N):
    """rows of np.fft.rfft(J, axis=0) from the coefficient Jacobian C (E+1, P)"""
    w = np.arange(C.shape[0]); return N * ((-1.) ** w)[:, None] * np.asarray(C)

def real_rows(C):
    """real matrix with the same row space as the grid Jacobian: c_0 row (real) and Re/Im of c_w, w >= 1, scaled so that
    J_grid = Q @ real_rows(C) * sqrt(N) with Q orthogonal: singular values of J_grid = sqrt(N) * those of real_rows(C)."""
    C = np.asarray(C); return np.concatenate([C[:1].real, np.sqrt(2) * C[1:].real, np.sqrt(2) * C[1:].imag])

def collinearity(C, K, mode='nb6'):
    """log10 smallest singular value of the row-normalised top-K Fourier rows.
    mode 'nb6': as NB6 (FFT phase convention, Re and Im rows normalised separately; depends on the per-row phase convention);
    mode 'complex': each complex row normalised, then Re/Im stacked (invariant under a phase per frequency)."""
    E = C.shape[0] - 1; Ct = np.asarray(C)[E - K + 1:]
    if mode == 'nb6':
        Ct = fft_equiv(np.asarray(C), 1)[E - K + 1:]
        R = np.concatenate([Ct.real, Ct.imag]); R = R / np.linalg.norm(R, axis=1, keepdims=True)
    else:
        Ct = Ct / np.linalg.norm(Ct, axis=1, keepdims=True); R = np.concatenate([Ct.real, Ct.imag])
    return float(np.log10(np.linalg.svd(R, compute_uv=False)[-1]))

def coef_jac_mp(c, Us, dps=60):
    """End-to-end extended-precision reference for coef_fns(c)[1] (tbl = 1, all columns): propagates the polynomial coefficients
    and their first-order Lie derivatives with mpmath (gates taken exactly from their float64 values). Slow: for checks only."""
    import mpmath as mp
    mp.mp.dps = dps; E, L, d = c.E, c.L, c.d; assert c.tbl == 1 and L == E
    nq = int(np.log2(d)); enc_q = list(c.enc).index(1); K = 2 * E + 1
    Hq = np.array([[1.]])
    for q in range(nq): Hq = np.kron(Hq, np.array([[1, 1], [1, -1]]) if q == enc_q else np.eye(2))
    s2 = mp.sqrt(2); Hq = np.vectorize(lambda v: mp.mpf(int(v)) / s2 ** 1, otypes=[object])(Hq)
    bit = [(b >> (nq - 1 - enc_q)) & 1 for b in range(d)]
    cv = np.vectorize(lambda v: mp.mpc(complex(v).real, complex(v).imag), otypes=[object])
    Us = np.asarray(Us); W = [cv(Us[l, 0]) for l in range(L + 1)]; P = [cv(p) for p in np.asarray(c.P)]
    M = np.asarray(_mask(c)).reshape(L + 1, -1); nP = len(P); I = mp.mpc(0, 1)
    def shift(A):
        B = np.empty_like(A); B[...] = mp.mpc(0)
        for b in range(d):
            if bit[b] == 0: B[:-1, b] = A[1:, b]
            else: B[1:, b] = A[:-1, b]
        return B
    zero = np.empty((K, d), dtype=object); zero[...] = mp.mpc(0)
    A = zero.copy(); A[E] = W[0][:, 0]
    dA = []
    for k in range(nP):                                                   # derivatives w.r.t. block 0
        D = zero.copy(); D[E] = (I * W[0] @ P[k])[:, 0] * int(M[0, k]); dA.append(D)
    cols = [(0, k) for k in range(nP)]
    for l in range(1, L + 1):
        T = lambda X: shift(X @ Hq.T) @ Hq.T
        A_pre = T(A); dA = [T(D) @ W[l].T for D in dA]
        for k in range(nP):
            dA.append(A_pre @ (I * W[l] @ P[k]).T * int(M[l, k])); cols.append((l, k))
        A = A_pre @ W[l].T
    z = [mp.mpf(1) if b % 2 == 0 else mp.mpf(-1) for b in range(d)]
    def coefs(A, dA_):
        out = []
        for w in range(E + 1):
            s = mp.mpc(0)
            for m in range(K - 2 * w):
                for b in range(d):
                    s += mp.conj(dA_[m, b]) * z[b] * A[m + 2 * w, b] + mp.conj(A[m, b]) * z[b] * dA_[m + 2 * w, b]
            out.append(s)
        return out
    C = np.array([coefs(A, D) for D in dA], dtype=object).T              # (E+1, nparam)
    return C
