"""NB30: designed end gates (T14) and the free model with unitary-like geometry.

Part A — ends with prescribed angles to the encoding axis. In the encoding (X) eigenbasis, the input state after the first gate is
psi = (cos a/2, e^{i phi1} sin a/2) (Bloch vector at polar angle a to the encoding axis) and the readout operator before the last gate is
A = W_E^dag X W_E = cos b Z + sin b (cos phi2 X + sin phi2 Y). T14: |c_E| = sin a sin b / 2 and the lower-band singular values at a
no-flip point are |sin(a + b)| and |sin(a - b)|. Azimuths phi1, phi2 are random per run (T14 does not depend on them).

Part B — the free (non-unitary) model trained in the unitary model's geometry: right-multiplicative steps W <- W exp(i (u + i v) . sigma)
with u, v real (sl(2, C): the unitary directions u plus 'boost' directions v; determinant 1 is kept). At v = 0 this is exactly the unitary
model's Lie step."""
import numpy as np, jax, jax.numpy as jnp
from functools import partial
from phaselock_core import rx_layer
jax.config.update('jax_enable_x64', True)

H = np.array([[1, 1], [1, -1]]) / np.sqrt(2); PLUS = np.array([1, 1]) / np.sqrt(2)
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]]); SZ = np.diag([1., -1.]).astype(complex)

def designed_ends(a, b, rng):
    """computational-frame gates (U_0, U_E) with input angle a and readout angle b (radians) to the encoding axis"""
    p1, p2 = rng.uniform(0, 2 * np.pi, 2)
    psi = np.array([np.cos(a / 2), np.exp(1j * p1) * np.sin(a / 2)])
    B1 = np.array([PLUS, [PLUS[1], -PLUS[0]]]).T; B2 = np.array([psi, [-np.conj(psi[1]), np.conj(psi[0])]]).T
    W0 = B2 @ B1.conj().T                                                     # W0 |+> = psi
    n = np.cos(b) * SZ + np.sin(b) * (np.cos(p2) * SX + np.sin(p2) * SY)
    _, Qx = np.linalg.eigh(SX); _, Qn = np.linalg.eigh(n)                     # both eigenvalue order (-1, +1)
    WE = Qx @ Qn.conj().T                                                     # WE^dag X WE = n
    return H @ W0 @ H, H @ WE @ H

def end_angles(U):
    """(a, b) of a circuit's end gates, computational-frame gates U (E+1, 1, 2, 2)"""
    W0 = H @ U[0, 0] @ H; WE = H @ U[-1, 0] @ H; psi = W0 @ PLUS; A = WE.conj().T @ SX @ WE
    return float(np.arccos(np.clip(abs(psi[0]) ** 2 - abs(psi[1]) ** 2, -1, 1))), float(np.arccos(np.clip(np.real(A[0, 0]), -1, 1)))

# ── Part B: the free model with sl(2, C) right-multiplicative steps ─────────────────────────────────────────────────────────
SIG = jnp.asarray(np.stack([SX, SY, SZ]))

def make_sl2_runner(E, enc=(1,), z=(1., -1.), armijo=1e-4, freeze=1e-14):
    N = 2 * E + 1; X = jnp.asarray(np.linspace(-np.pi, np.pi, N, endpoint=False)); RX = rx_layer(X, enc); zz = jnp.asarray(z)
    F = jnp.asarray(np.exp(-1j * np.outer(np.arange(E + 1), np.asarray(X))) / N)
    def f(W):
        psi = jnp.broadcast_to(W[0][:, 0], (N, 2))
        def layer(q, Wl): return jnp.einsum('ab,nb->na', Wl, jnp.einsum('nab,nb->na', RX, q)), None
        psi, _ = jax.lax.scan(layer, psi, W[1:]); return jnp.real(jnp.sum(jnp.abs(psi) ** 2 * zz, axis=1))
    def gen(th): return 1j * jnp.einsum('lk,kab->lab', th[..., 0] + 1j * th[..., 1], SIG)       # th (E+1, 3, 2): unitary, boost
    def pert(W, th): return W @ (jnp.eye(2) + gen(th))
    def step(W, th): return W @ jax.vmap(jax.scipy.linalg.expm)(gen(th))
    def loss(W, y, v): return jnp.mean((f(W) - y) ** 2) / v
    def grad(W, y, v): return jax.grad(lambda th: loss(pert(W, th), y, v))(jnp.zeros((E + 1, 3, 2)))
    def one(state, _):
        W, eta, y, v, Lt = state
        g = grad(W, y, v); gn2 = jnp.sum(g ** 2); active = Lt > freeze
        def cond(s): e, Ln = s; return (Ln > Lt - armijo * e * gn2) & (e > 1e-30)
        def body(s): e, _ = s; e = e / 2; return e, loss(step(W, -e * g), y, v)
        e0 = 2.0 * eta; e, Ln = jax.lax.while_loop(cond, body, (e0, loss(step(W, -e0 * g), y, v)))
        ok = active & (e > 1e-30) & jnp.isfinite(Ln) & (Ln <= Lt - armijo * e * gn2)
        W = jnp.where(ok, step(W, -e * g), W); eta = jnp.where(ok, e, eta); return (W, eta, y, v, loss(W, y, v)), None
    @partial(jax.jit, static_argnums=4)
    def chunk(W, eta, Y, V, length):
        def per(w, e, y, v):
            (w, e, _, _, Lt), _ = jax.lax.scan(one, (w, e, y, v, loss(w, y, v)), None, length=length); return w, e, Lt
        return jax.vmap(per)(W, eta, Y, V)
    cE = jax.jit(jax.vmap(lambda W: jnp.abs(F[E] @ f(W))))
    def run(W0, Y, V, iters, log=500, snaps=(0, 1000, 5000, 25000, 50000)):
        W = jnp.asarray(W0); Y = jnp.asarray(Y); V = jnp.asarray(V); eta = jnp.full(W.shape[0], 1e-3)
        L = [np.asarray(jax.vmap(loss)(W, Y, V))]; S = {0: np.asarray(cE(W))}; nrm = {0: np.asarray(jnp.abs(W).max(axis=(1, 2, 3)))}
        for i in range(iters // log):
            W, eta, Lt = chunk(W, eta, Y, V, int(log)); L.append(np.asarray(Lt)); t = (i + 1) * log
            if t in snaps: S[t] = np.asarray(cE(W)); nrm[t] = np.asarray(jnp.abs(W).max(axis=(1, 2, 3)))
        return np.stack(L, 1), S, nrm
    return run, X
