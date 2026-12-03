"""T6: Lemma 5.1(i) (private pull) checked numerically on the serial circuit of opt31.Serial.

Lemma 5.1(i): q = P_perp grad L, so ||q|| <= ||grad L||, and along gradient flow dL/dt = -||grad L||^2 <= -||q||^2,
with q = (2/V) P_perp J_top^T r_top (Definition 5.1; P_perp projects onto the complement of the span of the lower rows of J).

Three independent quantities per point (Lie coordinates th, right-trivialised, U -> U exp(i th.P), as in opt31):
  g_fd   gradient of L by five-point central differences (h = 1e-4) of the EXACT loss along each coordinate (no Jacobian, no autodiff);
  q      the private pull from the coefficient Jacobian and residuals (opt31.Serial.private: weighted rows, V = Var f*);
  P g_fd the projection of g_fd off the span of the lower rows, with the projector built by SVD at a rank tolerance.
  rate   d/ds L(U exp(-i s g.P)) at s = 0 by central differences along the unit direction (the gradient-flow rate).
Reported: e_grad = ||g_fd - (2/V) J^T r|| / ||g_fd||, e_q = ||q - P g_fd|| / ||g_fd||, the ratio ||q|| / ||g||, and
e_rate = |rate + ||g||^2| / ||g||^2 with the margin  (-rate - ||q||^2) / ||g||^2."""
import numpy as np, jax, jax.numpy as jnp
jax.config.update('jax_enable_x64', True)


def make_t6(m, h=1e-4, rank_tol=1e-10):
    P = m.P; I = jnp.eye(P)

    def one(U, y, v):
        L = lambda th: m.loss(m.step(U, th), y, v)                                           # exact loss along the exponential map
        D = lambda e: (8 * (L(h * e) - L(-h * e)) - (L(2 * h * e) - L(-2 * h * e))) / (12 * h)    # five-point stencil, error O(h^4)
        g_fd = jax.vmap(D)(I)                                                                # (P,)
        J = m.jac_coef(U); r = m.resid_coef(U, y)
        g_j = 2 / v * J.T @ r                                                                # (2/V) J^T r, weighted rows
        _, q, _, _, _ = m.private(U, y, v)                                                   # q = (2/V) P_perp J_top^T r_top
        Ul, s, _ = jnp.linalg.svd(J[m.low].T, full_matrices=False)                          # projector onto span of lower rows
        B = Ul * (s > rank_tol * s[0])[None, :]
        Pg = g_fd - B @ (B.T @ g_fd)
        ng = jnp.linalg.norm(g_fd); d = g_fd / ng
        rate_unit = -D(d)                                                                    # d/ds L(U exp(-i s d.P)), |d| = 1
        rate = rate_unit * ng                                                                # along -g: chain rule, scale |g|
        return dict(L=L(jnp.zeros(P)), g=ng, e_grad=jnp.linalg.norm(g_fd - g_j) / ng, e_q=jnp.linalg.norm(q - Pg) / ng,
                    ratio=jnp.linalg.norm(q) / ng, e_rate=jnp.abs(rate + ng ** 2) / ng ** 2,
                    margin=(-rate - jnp.sum(q ** 2)) / ng ** 2, q2=jnp.sum(q ** 2), g2=ng ** 2, rate=rate)

    return jax.jit(jax.vmap(one, in_axes=(0, 0, 0)))
