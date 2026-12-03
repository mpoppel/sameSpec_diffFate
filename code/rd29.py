"""NB29: gradient descent with Armijo steps on a SAMPLE loss (n points per run), same Lie-coordinate scheme as pingd.make_wrunner.

loss(U) = mean_j (f(U, x_j) - y_j)^2 / V  over the run's own sample points; returns the training loss trace, the final gates and the
held-out loss on a dense grid (relative to the target's variance)."""
import numpy as np, jax, jax.numpy as jnp
from functools import partial
jax.config.update('jax_enable_x64', True)

def make_sample_runner(c, armijo=1e-4, freeze=1e-14):
    shp = (c.L + 1, c.tbl, c.nP)
    def pert(Us, th): return Us + 1j * Us @ jnp.einsum('ltk,kab->ltab', th.reshape(shp), c.P)
    def loss(Us, x, y, v): return c.loss(Us, x, y, v)
    def grad(Us, x, y, v): return jax.grad(lambda th: loss(pert(Us, th), x, y, v))(jnp.zeros(int(np.prod(shp)))).reshape(shp)
    def one(state, _):
        Us, eta, x, y, v, Lt = state
        g = grad(Us, x, y, v); gn2 = jnp.sum(g ** 2); active = Lt > freeze
        def cond(s): e, Ln = s; return (Ln > Lt - armijo * e * gn2) & (e > 1e-30)
        def body(s): e, _ = s; e = e / 2; return e, loss(c.step(Us, -e * g), x, y, v)
        e0 = 2.0 * eta; e, Ln = jax.lax.while_loop(cond, body, (e0, loss(c.step(Us, -e0 * g), x, y, v)))
        ok = active & (e > 1e-30) & (Ln <= Lt - armijo * e * gn2)
        Us = jnp.where(ok, c.step(Us, -e * g), Us); eta = jnp.where(ok, e, eta)
        return (Us, eta, x, y, v, loss(Us, x, y, v)), None
    @partial(jax.jit, static_argnums=6)
    def chunk(Us, eta, X, Y, V, dummy, length):
        def per(Us, eta, x, y, v):
            (Us, eta, _, _, _, Lt), _ = jax.lax.scan(one, (Us, eta, x, y, v, loss(Us, x, y, v)), None, length=length); return Us, eta, Lt
        return jax.vmap(per)(Us, eta, X, Y, V)
    held = jax.jit(jax.vmap(loss))
    def run(U0, X, Y, V, Xd, Yd, iters, log=500):
        Us = jnp.asarray(U0); X = jnp.asarray(X); Y = jnp.asarray(Y); V = jnp.asarray(V); eta = jnp.full(Us.shape[0], 1e-3)
        L = [np.asarray(held(Us, X, Y, V))]
        for _ in range(iters // log):
            Us, eta, Lt = chunk(Us, eta, X, Y, V, 0, int(log)); L.append(np.asarray(Lt))
        Hd = np.asarray(held(Us, jnp.asarray(Xd), jnp.asarray(Yd), V))
        return np.stack(L, 1), np.asarray(Us), Hd
    return run
