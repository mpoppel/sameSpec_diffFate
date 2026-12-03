"""NB31: optimisers, precision, boost controls, fresh seeds, step stability — self-contained serial-circuit tools.

The serial circuit (E encoding layers, RX(x) = exp(-i x X / 2), gates U_0..U_E in the computational frame, start |0>, readout Z):
    psi(x) = U_E RX(x) U_{E-1} ... RX(x) U_0 |0>,   f(x) = <psi|Z|psi>.
Gates are the variables. A step multiplies each gate on the right by exp(i th.P) (right-trivialised Lie coordinates th, P = (X, Y, Z)),
as in phaselock_blocks (checked against coef_fns in the notebook). The loss is the relative error on the 2E+1-point grid,
    L = mean_n (f(x_n) - y_n)^2 / Var(y),
which equals the coefficient loss of NB21 (Parseval). Every optimiser here is vectorised over runs and counts its own work:
    nf  forward evaluations of the loss (one circuit pass over the grid)
    ng  gradients (one forward + one backward pass)
    nj  Jacobians / metric tensors (forward-mode, 3(E+1) tangent passes)
Part B (precision) uses a numpy implementation of the same loss and gradient that runs in any dtype (complex64, complex128,
clongdouble) and, with dtype=object holding mpmath numbers, in arbitrary precision."""
import numpy as np, jax, jax.numpy as jnp
from functools import partial
jax.config.update('jax_enable_x64', True)

PX = np.array([[0, 1], [1, 0]], complex); PY = np.array([[0, -1j], [1j, 0]]); PZ = np.diag([1., -1.]).astype(complex)
PAULI = np.stack([PX, PY, PZ])

# ═════════════════════════════════════════ JAX model ═════════════════════════════════════════════════════════════════════════
class Serial:
    def __init__(self, E, real=jnp.float64):
        self.E = E; self.N = N = 2 * E + 1; self.P = 3 * (E + 1)
        cplx = jnp.complex128 if real == jnp.float64 else jnp.complex64; self.real, self.cplx = real, cplx
        x = np.linspace(-np.pi, np.pi, N, endpoint=False); self.x = x
        c, s = np.cos(x / 2), np.sin(x / 2)
        self.RX = jnp.asarray(np.stack([np.stack([c, -1j * s], -1), np.stack([-1j * s, c], -1)], -2), cplx)       # (N, 2, 2)
        self.PB = jnp.asarray(PAULI, cplx)
        k = np.arange(E + 1); F = np.exp(-1j * np.outer(k, x)) / N                                                  # c_k, k = 0..E
        sw = np.r_[1., np.sqrt(2) * np.ones(E)]
        Q = np.concatenate([(F * sw[:, None]).real, (F * sw[:, None]).imag[1:]]) * np.sqrt(N)                     # orthogonal (N x N)
        self.Qc = jnp.asarray(Q, real); self.top = np.array([E, 2 * E]); self.low = np.array([i for i in range(N) if i not in (E, 2 * E)])

    # forward
    def states(self, U):                       # U (E+1, 2, 2) -> psi (N, 2)
        psi = jnp.broadcast_to(U[0][:, 0], (self.N, 2))
        def layer(p, Ul): return jnp.einsum('ab,nb->na', Ul, jnp.einsum('nab,nb->na', self.RX, p)), None
        psi, _ = jax.lax.scan(layer, psi, U[1:]); return psi
    def f(self, U): p = self.states(U); return (jnp.abs(p[:, 0]) ** 2 - jnp.abs(p[:, 1]) ** 2).astype(self.real)
    def gen(self, th): return jnp.einsum('lk,kab->lab', th.reshape(self.E + 1, 3).astype(self.cplx), self.PB)
    def pert(self, U, th): return U + 1j * U @ self.gen(th)                                # first order: for derivatives
    def step(self, U, th):                                                                 # exact: U exp(i th.P), closed form
        t = th.reshape(self.E + 1, 3); n = jnp.sqrt(jnp.sum(t ** 2, 1)); nn = jnp.where(n > 0, n, 1.)
        G = jnp.cos(n)[:, None, None].astype(self.cplx) * jnp.eye(2, dtype=self.cplx) + \
            1j * (jnp.sin(n) / nn)[:, None, None].astype(self.cplx) * self.gen(th)
        return U @ G
    def loss(self, U, y, v): return jnp.mean((self.f(U) - y) ** 2) / v
    def grad(self, U, y, v): return jax.grad(lambda th: self.loss(self.pert(U, th), y, v))(jnp.zeros(self.P, self.real))
    def jac_f(self, U): return jax.jacfwd(lambda th: self.f(self.pert(U, th)))(jnp.zeros(self.P, self.real))   # (N, P)
    def jac_coef(self, U): return self.Qc @ self.jac_f(U) / np.sqrt(self.N)               # coefficient layout, orthogonal map
    def resid_coef(self, U, y): return self.Qc @ (self.f(U) - y) / np.sqrt(self.N)        # loss = |r|^2 / v
    def qfi(self, U):                                                                      # input-averaged Fubini-Study metric (P x P)
        p = self.states(U); D = jax.jacfwd(lambda th: self.states(self.pert(U, th)).reshape(-1), holomorphic=False)(jnp.zeros(self.P, self.real))
        D = D.reshape(self.N, 2, self.P); ov = jnp.einsum('na,nak->nk', p.conj(), D)
        G = jnp.real(jnp.einsum('nak,naj->kj', D.conj(), D) - jnp.einsum('nk,nj->kj', ov.conj(), ov)) / self.N
        return G
    def private(self, U, y, v):
        """d_top, private pull q (= the part of the gradient outside the lower rows' span), projector basis Pm (P x 2)"""
        J = self.jac_coef(U); r = self.resid_coef(U, y)
        Ql, _ = jnp.linalg.qr(J[self.low].T); T = J[self.top].T; Pm = T - Ql @ (Ql.T @ T)
        return jnp.linalg.norm(Pm) / jnp.linalg.norm(T), 2 / v * Pm @ r[self.top], Pm, J, r

# ── optimisers: each returns step(state) -> state for one iteration, and a state initialiser; state carries counters ────────────
def _armijo(m, U, y, v, d, g, e0, armijo=1e-4, floor=1e-30):  # floor: smallest trial step
    """backtracking along -d from trial e0 (halving); returns (e, L_new, n_evals, ok)"""
    Lc = m.loss(U, y, v); slope = jnp.sum(g * d)
    def cond(s): e, Ln, k = s; return (Ln > Lc - armijo * e * slope) & (e > floor)
    def body(s): e, _, k = s; e = e / 2; return e, m.loss(m.step(U, -e * d), y, v), k + 1
    e, Ln, k = jax.lax.while_loop(cond, body, (e0, m.loss(m.step(U, -e0 * d), y, v), 1))
    ok = (e > floor) & jnp.isfinite(Ln) & (Ln <= Lc - armijo * e * slope) & (slope > 0)
    return e, Ln, k + 1, ok                                                                # +1: the evaluation of Lc

def make_opt(m, kind, freeze=1e-14, **kw):
    """kind in gd, lm, gn, lbfgs, qng, adam. Returns (init(U, y, v) -> state, one(state) -> state). state['L'] is the loss."""
    P = m.P; mem = kw.get('mem', 10); lr = kw.get('lr', 3e-3); iters = kw.get('iters', 1)
    def base(U, y, v): return dict(U=U, y=y, v=v, L=m.loss(U, y, v), nf=jnp.array(1.), ng=jnp.array(0.), nj=jnp.array(0.), it=jnp.array(0.))
    def finish(s, Un, Ln, ok, df, dg, dj, **extra):
        act = s['L'] > freeze; ok = ok & act
        out = dict(s, U=jnp.where(ok, Un, s['U']), L=jnp.where(ok, Ln, s['L']), nf=s['nf'] + jnp.where(act, df, 0), ng=s['ng'] + jnp.where(act, dg, 0),
                   nj=s['nj'] + jnp.where(act, dj, 0), it=s['it'] + 1)
        out.update(extra); return out
    if kind == 'gd':
        def init(U, y, v): s = base(U, y, v); s['eta'] = jnp.array(1e-3); return s
        def one(s):
            g = m.grad(s['U'], s['y'], s['v']); e, Ln, k, ok = _armijo(m, s['U'], s['y'], s['v'], g, g, 2 * s['eta'])
            return finish(s, m.step(s['U'], -e * g), Ln, ok, k, 1, 0, eta=jnp.where(ok, e, s['eta']))
    elif kind == 'lm':                                    # preprint: SVD solve, lambda x0.3 on success, x5 on failure
        def init(U, y, v): s = base(U, y, v); s['lam'] = jnp.array(1e-3); return s
        def one(s):
            J = m.jac_coef(s['U']); r = m.resid_coef(s['U'], s['y']); Uj, sv, Vt = jnp.linalg.svd(J, full_matrices=False)
            th = Vt.T @ ((sv / (sv ** 2 + s['lam'] * sv[0] ** 2)) * (Uj.T @ r)); Un = m.step(s['U'], -th); Ln = m.loss(Un, s['y'], s['v'])
            ok = (Ln < s['L']) & jnp.isfinite(Ln)
            return finish(s, Un, Ln, ok, 1, 0, 1, lam=jnp.clip(jnp.where(ok, s['lam'] * 0.3, s['lam'] * 5.0), 1e-15, 1e8))
    elif kind == 'gn':                                    # damped Gauss-Newton: fixed Tikhonov damping mu sigma_1^2, Armijo from t = 1
        mu = kw.get('mu', 1e-6)
        def init(U, y, v): return base(U, y, v)
        def one(s):
            J = m.jac_coef(s['U']); r = m.resid_coef(s['U'], s['y']); g = 2 / s['v'] * J.T @ r
            Uj, sv, Vt = jnp.linalg.svd(J, full_matrices=False); d = Vt.T @ ((sv / (sv ** 2 + mu * sv[0] ** 2)) * (Uj.T @ r))
            e, Ln, k, ok = _armijo(m, s['U'], s['y'], s['v'], d, g, jnp.array(1.0), floor=1e-12)
            return finish(s, m.step(s['U'], -e * d), Ln, ok, k, 0, 1)
    elif kind == 'qng':                                   # natural gradient with the input-averaged Fubini-Study metric
        def init(U, y, v): s = base(U, y, v); s['eta'] = jnp.array(1e-3); return s
        def one(s):
            g = m.grad(s['U'], s['y'], s['v']); G = m.qfi(s['U']); w = jnp.linalg.eigvalsh(G)
            d = jnp.linalg.solve(G + (1e-8 * w[-1] + 1e-14) * jnp.eye(P), g)
            e, Ln, k, ok = _armijo(m, s['U'], s['y'], s['v'], d, g, 2 * s['eta'])
            return finish(s, m.step(s['U'], -e * d), Ln, ok, k, 1, 1, eta=jnp.where(ok, e, s['eta']))
    elif kind == 'lbfgs':                                 # two-loop recursion in right-trivialised coordinates (identity transport)
        def init(U, y, v):
            s = base(U, y, v); s.update(S=jnp.zeros((mem, P)), Yv=jnp.zeros((mem, P)), rho=jnp.zeros(mem), g=m.grad(U, y, v), ng=jnp.array(1.)); return s
        def one(s):
            g = s['g']; S, Yv, rho = s['S'], s['Yv'], s['rho']
            def loop1(q, i):
                a = rho[i] * jnp.sum(S[i] * q); return q - a * Yv[i], a
            q, al = jax.lax.scan(loop1, g, jnp.arange(mem))                               # newest first (index 0)
            ys = jnp.sum(S[0] * Yv[0]); yy = jnp.sum(Yv[0] ** 2); gam = jnp.where(yy > 0, ys / yy, 1e-3)
            q = gam * q
            def loop2(q, i):
                b = rho[i] * jnp.sum(Yv[i] * q); return q + S[i] * (al[i] - b), None
            d, _ = jax.lax.scan(loop2, q, jnp.arange(mem)[::-1])
            d = jnp.where(jnp.sum(d * g) > 0, d, g * 1e-3)                                # safeguard: fall back to a gradient step
            e, Ln, k, ok = _armijo(m, s['U'], s['y'], s['v'], d, g, jnp.array(1.0))
            Un = m.step(s['U'], -e * d); gn = m.grad(Un, s['y'], s['v']); sv = -e * d; yv = gn - g; sy = jnp.sum(sv * yv)
            upd = ok & (sy > 1e-12 * jnp.sqrt(jnp.sum(sv ** 2) * jnp.sum(yv ** 2)))
            S2 = jnp.where(upd, jnp.roll(S, 1, 0).at[0].set(sv), S); Y2 = jnp.where(upd, jnp.roll(Yv, 1, 0).at[0].set(yv), Yv)
            r2 = jnp.where(upd, jnp.roll(rho, 1).at[0].set(1 / jnp.where(sy != 0, sy, 1.)), rho)
            return finish(s, Un, Ln, ok, k, 1, 0, S=jnp.where(ok, S2, S * 0), Yv=jnp.where(ok, Y2, Yv * 0), rho=jnp.where(ok, r2, rho * 0),
                          g=jnp.where(ok, gn, g))
    elif kind == 'adam':                                  # NB14/NB22 implementation: cosine schedule lr -> lr/100, no line search
        b1, b2, eps = 0.9, 0.999, 1e-12
        def init(U, y, v): s = base(U, y, v); s.update(mo=jnp.zeros(P), v2=jnp.zeros(P)); return s
        def one(s):
            g = m.grad(s['U'], s['y'], s['v']); k = s['it']; mo = b1 * s['mo'] + (1 - b1) * g; v2 = b2 * s['v2'] + (1 - b2) * g ** 2
            lr_t = lr * (0.01 + 0.99 * 0.5 * (1 + jnp.cos(jnp.pi * k / iters)))
            Un = m.step(s['U'], -lr_t * (mo / (1 - b1 ** (k + 1))) / (jnp.sqrt(v2 / (1 - b2 ** (k + 1))) + eps)); Ln = m.loss(Un, s['y'], s['v'])
            act = s['L'] > freeze
            out = dict(s, U=jnp.where(act, Un, s['U']), L=jnp.where(act, Ln, s['L']), mo=mo, v2=v2, it=k + 1,
                       nf=s['nf'] + jnp.where(act, 1, 0), ng=s['ng'] + jnp.where(act, 1, 0)); return out
    else: raise ValueError(kind)
    return init, one

def make_runner(m, kind, **kw):
    """run(U0, Y, V, iters, log) -> dict of (runs, n_log+1) histories: L, nf, ng, nj; final gates U; snapshots (optional)."""
    init, one = make_opt(m, kind, iters=kw.pop('iters_total', 1), **kw)
    @partial(jax.jit, static_argnums=1)
    def chunk(S, length):
        def per(s):
            s, _ = jax.lax.scan(lambda s, _: (one(s), None), s, None, length=length); return s
        return jax.vmap(per)(S)
    vinit = jax.jit(jax.vmap(init))
    def run(U0, Y, V, iters, log=500, snaps=(), keep=()):
        S = vinit(jnp.asarray(U0), jnp.asarray(Y), jnp.asarray(V)); H = {k: [np.asarray(S[k])] for k in ('L', 'nf', 'ng', 'nj')}; SN = {}
        for i in range(iters // log):
            S = chunk(S, int(log))
            for k in H: H[k].append(np.asarray(S[k]))
            t = (i + 1) * log
            if t in snaps: SN[t] = {k: np.asarray(S[k]) for k in ('U',) + tuple(keep)}
        out = {k: np.stack(v, 1) for k, v in H.items()}; out['U'] = np.asarray(S['U']); out['snaps'] = SN; return out
    return run

# ── Part C: GD with an added direction (boost controls) ────────────────────────────────────────────────────────────────────────
def make_boost_runner(m, kind, beta=1.0, refresh=10, freeze=1e-14, seed=0):
    """GD (Armijo) on d = g + beta |g| b, b a unit vector with <g, b> >= 0, refreshed every `refresh` steps from the Jacobian:
         none     b = 0 (plain GD)
         private  b ~ q = the gradient's part outside the lower rows' span (the private pull; J_low q = 0)
         topgn    b ~ J_top^+ r_top (Gauss-Newton step for the two top rows alone; moves the lower rows too)
         random   b uniform on the sphere, sign chosen so that <g, b> >= 0 (a random descent direction)
         lower    b ~ the gradient's part inside the lower rows' span (sham: same norm, the wrong subspace)
       b is held fixed for `refresh` steps (the Jacobian costs about as much as 10 gradient steps)."""
    def direction(U, y, v, key):
        d, q, Pm, J, r = m.private(U, y, v); g = 2 / v * J.T @ r
        if kind == 'private': b = q
        elif kind == 'lower': b = g - q
        elif kind == 'topgn': b = jnp.linalg.pinv(J[m.top]) @ r[m.top]
        elif kind == 'random': b = jax.random.normal(key, (m.P,))
        else: b = jnp.zeros(m.P)
        nb = jnp.linalg.norm(b); b = jnp.where(nb > 0, b / jnp.where(nb > 0, nb, 1.), b); flip = jnp.sum(g * b) < 0
        return jnp.where(flip, -b, b), flip
    def gstep(s, _):
        U, eta, y, v, L, b, nf = s
        g = m.grad(U, y, v); d = g + beta * jnp.linalg.norm(g) * b
        e, Ln, ne, ok = _armijo(m, U, y, v, d, g, 2 * eta); ok = ok & (L > freeze)
        return (jnp.where(ok, m.step(U, -e * d), U), jnp.where(ok, e, eta), y, v, jnp.where(ok, Ln, L), b, nf + jnp.where(L > freeze, ne, 0)), None
    def block(s, _):                                      # one refresh: new direction, then `refresh` GD steps with it
        U, eta, y, v, L, key, nfl, nf = s
        key, sub = jax.random.split(key); b, fl = direction(U, y, v, sub)
        (U, eta, _, _, L, _, nf), _ = jax.lax.scan(gstep, (U, eta, y, v, L, b, nf), None, length=refresh)
        return (U, eta, y, v, L, key, nfl + fl, nf), None
    @partial(jax.jit, static_argnums=1)
    def chunk(S, nblocks):
        def per(*s): s, _ = jax.lax.scan(block, tuple(s), None, length=nblocks); return s
        return jax.vmap(per)(*S)
    def run(U0, Y, V, iters, log=500):
        assert log % refresh == 0 and iters % log == 0
        R = U0.shape[0]; keys = jax.random.split(jax.random.PRNGKey(seed), R)
        L0 = jax.vmap(m.loss)(jnp.asarray(U0), jnp.asarray(Y), jnp.asarray(V))
        S = (jnp.asarray(U0), jnp.full(R, 1e-3), jnp.asarray(Y), jnp.asarray(V), L0, keys, jnp.zeros(R, int), jnp.zeros(R))
        H = [np.asarray(L0)]
        for _ in range(iters // log): S = chunk(S, log // refresh); H.append(np.asarray(S[4]))
        return np.stack(H, 1), np.asarray(S[6]), np.asarray(S[7]), np.asarray(S[0])
    return run

# ═════════════════════════════════════════ numpy model, any dtype (Part B) ═══════════════════════════════════════════════════
class SerialNP:
    """Same circuit and loss in numpy, vectorised over runs, in dtype cdt (np.complex64, np.complex128, np.clongdouble, or object
    for mpmath). Gradient by the adjoint method: with a_l the input to gate l and b_l = U_l^dag RX^dag ... U_E^dag Z psi_E,
    d f / d th_{l,k} = -2 Im <b_l| P_k |a_l>."""
    def __init__(self, E, cdt=np.complex128, mp=None):
        self.E = E; self.N = N = 2 * E + 1; self.cdt = cdt; self.mp = mp
        if mp is None:
            rdt = np.empty(0, cdt).real.dtype; self.rdt = rdt
            x = (np.arange(N, dtype=rdt) * 2 - N) * np.pi / np.asarray(N, rdt) if rdt != np.longdouble else \
                (np.arange(N, dtype=np.longdouble) * 2 - N) * np.longdouble('3.14159265358979323846264338327950288') / N
            c, s = np.cos(x / 2), np.sin(x / 2)
            self.RX = np.stack([np.stack([c + 0j, -1j * s], -1), np.stack([-1j * s, c + 0j], -1)], -2).astype(cdt)
            self.P = PAULI.astype(cdt); self.Z = PZ.astype(cdt)
        else:
            self.rdt = object; x = [-mp.pi + 2 * mp.pi * n / N for n in range(N)]
            self.RX = np.array([[[mp.cos(t / 2), -1j * mp.sin(t / 2)], [-1j * mp.sin(t / 2), mp.cos(t / 2)]] for t in x], dtype=object)
            self.RX = np.vectorize(lambda z: mp.mpc(z))(self.RX)
            self.P = np.vectorize(lambda z: mp.mpc(complex(z)))(PAULI.astype(object)); self.Z = np.vectorize(lambda z: mp.mpc(complex(z)))(PZ.astype(object))
        self.x = x
    def _fwd(self, U):                                    # U (R, E+1, 2, 2) -> inputs a_l (R, E+1, N, 2), psi (R, N, 2)
        R = U.shape[0]; e0 = U[:, 0, :, 0]                # U_0 |0>
        a = [None] * (self.E + 1); psi = np.broadcast_to(e0[:, None, :], (R, self.N, 2)).copy()
        for l in range(1, self.E + 1):
            a[l] = np.einsum('nab,rnb->rna', self.RX, psi) if self.mp is None else np.matmul(self.RX[None], psi[..., None])[..., 0]
            psi = np.matmul(U[:, l][:, None], a[l][..., None])[..., 0]
        return a, psi
    def f(self, U):
        _, psi = self._fwd(U); return self._abs2(psi[..., 0]) - self._abs2(psi[..., 1])
    def _abs2(self, z): return (z * z.conj()).real if self.mp is None else np.vectorize(lambda w: (w * w.conjugate()).real)(z)
    def loss(self, U, Y, V): r = self.f(U) - Y; return (r * r).sum(1) / self.N / V
    def df(self, U):
        """per-input derivatives (R, N, P): d f(x_n) / d th"""
        a, psi = self._fwd(U); R = U.shape[0]; mm = lambda A, v: np.matmul(A, v[..., None])[..., 0]
        b = mm(self.Z[None, None], psi); out = []
        Ud = U.conj().swapaxes(-1, -2) if self.mp is None else np.vectorize(lambda z: z.conjugate())(U).swapaxes(-1, -2)
        RXd = self.RX.conj().swapaxes(-1, -2) if self.mp is None else np.vectorize(lambda z: z.conjugate())(self.RX).swapaxes(-1, -2)
        for l in range(self.E, -1, -1):
            b = mm(Ud[:, l][:, None], b)                                             # b_l
            al = a[l] if l > 0 else np.broadcast_to(np.array([1, 0], dtype=U.dtype)[None, None] if self.mp is None else
                                                    np.array([self.mp.mpc(1), self.mp.mpc(0)], dtype=object)[None, None], (R, self.N, 2))
            bc = b.conj() if self.mp is None else np.vectorize(lambda z: z.conjugate())(b)
            g = np.stack([(bc * mm(self.P[k][None, None], al)).sum(-1) for k in range(3)], -1)        # <b|P_k|a>
            out.append(-2 * (g.imag if self.mp is None else np.vectorize(lambda z: z.imag)(g)))
            if l > 0: b = mm(RXd[None], b)
        return np.concatenate(out[::-1], -1)                                         # gate 0 first
    def grad(self, U, Y, V):
        r = self.f(U) - Y; return 2 * np.einsum('rn,rnp->rp', r, self.df(U)) / self.N / V[:, None] if self.mp is None else \
            np.array([[2 * sum(r[i, n] * D[n, p] for n in range(self.N)) / self.N / V[i] for p in range(D.shape[1])] for i, D in enumerate(self.df(U))], dtype=object)
    def step(self, U, th):
        t = th.reshape(U.shape[0], self.E + 1, 3); n = np.sqrt((t ** 2).sum(-1)); nn = np.where(n > 0, n, 1)
        A = np.einsum('rlk,kab->rlab', t.astype(self.cdt), self.P)
        G = np.cos(n)[..., None, None].astype(self.cdt) * np.eye(2, dtype=self.cdt) + 1j * (np.sin(n) / nn)[..., None, None].astype(self.cdt) * A
        return np.matmul(U, G)

def gd_np(m, U0, Y, V, iters, log=500, armijo=1e-4, freeze=1e-14, max_halve=60, track=None, eta0=None):
    """GD with Armijo steps (first trial 2 eta, halving), vectorised over runs, in m's dtype. track: optional reference trajectory
    (dict step -> gates) to record the distance to; returns (L history (R, iters/log+1), eta, final gates, distances)."""
    rdt = m.rdt; U = U0.astype(m.cdt); Y = Y.astype(rdt); V = V.astype(rdt); R = U.shape[0]
    eta = np.full(R, 1e-3, rdt) if eta0 is None else np.asarray(eta0).astype(rdt); L = m.loss(U, Y, V); H = [L.astype(float)]; dist = {}
    for it in range(1, iters + 1):
        act = L > freeze
        if not act.any(): break                                   # all frozen: the history is padded below
        g = m.grad(U, Y, V); gn2 = (g * g).sum(1); e = 2 * eta; done = ~act.copy(); Ln = L.copy()
        for _ in range(max_halve):
            Lt = m.loss(m.step(U, -(e[:, None] * g)), Y, V)
            good = (Lt <= L - armijo * e * gn2) & np.isfinite(Lt) & ~done
            Ln = np.where(good, Lt, Ln); done |= good
            if done.all(): break
            e = np.where(done, e, e / 2)
        ok = done & act
        U = np.where(ok[:, None, None, None], m.step(U, -(np.where(ok, e, 0)[:, None] * g)), U); L = np.where(ok, Ln, L); eta = np.where(ok, e, eta)
        if it % log == 0:
            H.append(L.astype(float))
            if track is not None and it in track: dist[it] = np.abs(U.astype(np.complex128) - track[it]).max(axis=(1, 2, 3))
    H = np.stack(H[: iters // log + 1], 1)
    if H.shape[1] < iters // log + 1: H = np.concatenate([H, np.repeat(H[:, -1:], iters // log + 1 - H.shape[1], 1)], 1)
    return H, eta, U, dist

def private_mp(mp, E, U, y, v, dps=50):
    """d_top, |private pull| and |gradient| at gates U (E+1, 2, 2) in mpmath (dps digits): an accuracy audit of the float64 values"""
    with mp.workdps(dps):
        mm = SerialNP(E, cdt=object, mp=mp); N = mm.N; cv = lambda z: mp.mpc(complex(z))
        Um = np.vectorize(cv)(np.asarray(U)[None].astype(object)); ym = [mp.mpf(float(t)) for t in y]; vm = mp.mpf(float(v))
        D = mm.df(Um)[0]; f = mm.f(Um)[0]; r = [f[n] - ym[n] for n in range(N)]
        x = mm.x; sw = [1] + [mp.sqrt(2)] * E; Q = []
        for k in range(E + 1): Q.append([sw[k] * mp.cos(k * x[n]) / mp.sqrt(N) for n in range(N)])
        for k in range(1, E + 1): Q.append([-sw[k] * mp.sin(k * x[n]) / mp.sqrt(N) for n in range(N)])
        Qm = mp.matrix(Q); J = Qm * mp.matrix(D.tolist()) / mp.sqrt(N); rc = Qm * mp.matrix(r) / mp.sqrt(N)
        P = J.cols; top = [E, 2 * E]; low = [i for i in range(N) if i not in top]
        B = []                                                                   # orthonormal basis of the lower rows (MGS, twice)
        for i in low:
            w = [J[i, p] for p in range(P)]
            for _ in range(2):
                for bb in B:
                    a = mp.fsum(w[p] * bb[p] for p in range(P)); w = [w[p] - a * bb[p] for p in range(P)]
            nw = mp.sqrt(mp.fsum(t * t for t in w))
            if nw > mp.mpf(10) ** (-dps // 2): B.append([t / nw for t in w])
        Pm = []; Tn = mp.mpf(0)
        for i in top:
            w = [J[i, p] for p in range(P)]; Tn += mp.fsum(t * t for t in w)
            for _ in range(2):
                for bb in B:
                    a = mp.fsum(w[p] * bb[p] for p in range(P)); w = [w[p] - a * bb[p] for p in range(P)]
            Pm.append(w)
        q = [2 / vm * mp.fsum(Pm[j][p] * rc[top[j]] for j in range(2)) for p in range(P)]
        g = [2 / vm * mp.fsum(J[i, p] * rc[i] for i in range(N)) for p in range(P)]
        dtop = mp.sqrt(mp.fsum(t * t for w in Pm for t in w) / Tn)
        return float(dtop), np.array([float(t) for t in q]), np.array([float(t) for t in g])

# ── starts ─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────
def recipe_start(c, kappa, seed):
    """small middle angles (qml.Rot angles N(0, kappa/E)) with Haar ends — NB23 'small_haarends' at kappa = 0.24"""
    from starts15 import serial_rot_start
    E = c.E; U = np.array(serial_rot_start(c, seed, 'gauss', float(np.sqrt(kappa / E)))); H = np.asarray(c.init(seed)); U[0], U[E] = H[0], H[E]; return U
