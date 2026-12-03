"""NB15 initialisations as practitioners write them, and Adam on PennyLane-style Euler angles.

Serial gates: qml.Rot(phi, theta, omega) = RZ(omega) RY(theta) RZ(phi), with RZ(a) = exp(-i a Z / 2), RY(a) = exp(-i a Y / 2), one Rot
per block (E + 1 blocks). Ancilla gates: general SU(4) blocks; the Gaussian analogue is exp(i theta . P) over the 15 two-qubit Paulis.

Leading order (small angles): in the encoding's diagonal frame a Rot block becomes RX(omega) RY(-theta) RX(phi), whose flip probability
is |beta|^2 ~ ((phi + omega)^2 + theta^2) / 4, i.e. 3 sigma^2 / 4 for i.i.d. N(0, sigma^2) angles; so ln|c_E| ~ -(3/4) sigma^2 (E - 1)
from the middle blocks (end blocks add an O(1) factor)."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_core import paulis
jax.config.update('jax_enable_x64', True)

def rot(phi, theta, omega, xp=np):
    """qml.Rot as a 2x2 matrix (xp = numpy or jax.numpy)"""
    c, s = xp.cos(theta / 2), xp.sin(theta / 2)
    return xp.array([[xp.exp(-0.5j * (phi + omega)) * c, -xp.exp(0.5j * (phi - omega)) * s],
                     [xp.exp(-0.5j * (phi - omega)) * s, xp.exp(0.5j * (phi + omega)) * c]])

def angles(kind, E, rng, sigma=None):
    """(E + 1, 3) Euler angles: 'uniform' U[0, 2 pi); 'gauss' N(0, sigma^2); 'zero'"""
    if kind == 'uniform': return rng.uniform(0, 2 * np.pi, (E + 1, 3))
    if kind == 'gauss': return rng.normal(0, sigma, (E + 1, 3))
    if kind == 'zero': return np.zeros((E + 1, 3))
    raise ValueError(kind)

def gates_from_angles(A):
    return np.stack([rot(*a)[None] for a in A])                              # (E + 1, 1, 2, 2)

def serial_rot_start(c, seed, kind, sigma=None):
    if kind == 'haar': return np.asarray(c.init(seed))
    return gates_from_angles(angles(kind, c.E, np.random.default_rng(seed + 515), sigma))

def ancilla_gauss_start(c, seed, sigma):
    """every SU(4) block exp(i theta . P), theta ~ N(0, sigma^2) over the 15 Paulis"""
    rng = np.random.default_rng(seed + 515); P = paulis(2); out = []
    for _ in range(c.L + 1):
        h = np.einsum('k,kab->ab', rng.normal(0, sigma, P.shape[0]), P); w, v = np.linalg.eigh(h); out.append(((v * np.exp(1j * w)) @ v.conj().T)[None])
    return np.stack(out)

def make_euler_adam(c, coef, transform=None):
    """Adam on the Euler angles (the practitioner's setting): loss = sum_w weight |c_w(angles) - c_w*|^2 / V (= the grid MSE / V),
    cosine schedule lr -> lr / 100 as phaselock_core.adam; scored at the end of the schedule."""
    E = c.E; sw2 = jnp.asarray(np.r_[1., 2 * np.ones(E)])
    def U_of(A):
        G = jax.vmap(lambda a: rot(a[0], a[1], a[2], jnp)[None])(A)
        return G if transform is None else transform(G)                 # e.g. map an a-encoded circuit to the RX model (NB16)
    def loss(A, yh, v): return jnp.sum(sw2 * jnp.abs(coef(U_of(A)) - yh) ** 2) / v
    g = jax.grad(loss)
    def run(A0, Yh, V, lr, iters, chunk=500, b1=0.9, b2=0.999, eps=1e-12):
        def one(state, k):
            A, m, s, yh, v = state; gr = g(A, yh, v); m = b1 * m + (1 - b1) * gr; s = b2 * s + (1 - b2) * gr ** 2; t = k + 1.0
            lr_t = lr * (0.01 + 0.99 * 0.5 * (1 + jnp.cos(jnp.pi * k / iters)))
            return (A - lr_t * (m / (1 - b1 ** t)) / (jnp.sqrt(s / (1 - b2 ** t)) + eps), m, s, yh, v), None
        @jax.jit
        def chunk_fn(A, m, s, Yh, V, k0):
            def per(A, m, s, yh, v):
                st, _ = jax.lax.scan(one, (A, m, s, yh, v), k0 + jnp.arange(chunk, dtype=float)); return st[0], st[1], st[2], loss(st[0], yh, v)
            return jax.vmap(per)(A, m, s, Yh, V)
        A = jnp.asarray(A0); m = jnp.zeros_like(A); s = jnp.zeros_like(A); Yh = jnp.asarray(Yh); V = jnp.asarray(V); L = None
        for k in range(iters // chunk): A, m, s, L = chunk_fn(A, m, s, Yh, V, float(k * chunk))
        return np.asarray(L), np.asarray(A)
    return run, loss
