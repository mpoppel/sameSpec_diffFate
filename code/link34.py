"""NB34 helpers: path metrics (Pi, |c_E|, t_a, t_b, k_a, k_b, rho, kappa_J) for stacks of serial gates, and the realisation of a
function on the *same* QSP branch as given gates (for the uniqueness check: realisations with the same root choices should agree up to
the torus of gauge phases, so their middle-gate flip probabilities must coincide)."""
import numpy as np, jax, jax.numpy as jnp
from link33 import pi_mid, ab_coefs, fr_roots
from qsp28 import qsp_solution_mp, target_to_g
jax.config.update('jax_enable_x64', True)


def path_metrics(m, U, Y, V):
    """U (n, E+1, 2, 2) with targets Y (n, 2E+1), V (n,) -> dict of arrays (n,): L, Pi, cE, ta, tb, ka, kb, rho, kappa"""
    U = np.asarray(U); E = m.E
    q = jax.jit(jax.vmap(lambda u, y, v: (m.loss(u, y, v), m.private(u, y, v)[0], m.private(u, y, v)[3])))
    L, rho, J = map(np.asarray, q(jnp.asarray(U), jnp.asarray(Y), jnp.asarray(V)))
    sv = np.linalg.svd(J, compute_uv=False); a, b = ab_coefs(U)
    cE = np.abs(a[:, E] * np.conj(a[:, 0]) - b[:, E] * np.conj(b[:, 0]))
    with np.errstate(divide='ignore', invalid='ignore'):
        ta, tb = np.abs(a[:, E]) / np.abs(a[:, 0]), np.abs(b[:, E]) / np.abs(b[:, 0])
    cnt = lambda p: int((np.abs(np.roots(np.trim_zeros(p[::-1], 'f'))) < 1).sum()) if np.any(p) else 0
    return dict(L=L, Pi=pi_mid(U), cE=cE, ta=ta, tb=tb, ka=np.array([cnt(x) for x in a]), kb=np.array([cnt(x) for x in b]),
                rho=rho, kappa=sv[:, -1] / sv[:, 0])


class _FixedFlips:
    """stands in for the oracle's rng: returns the given flip patterns (a first, then b) as 'random' numbers"""
    def __init__(self, fa, fb): self.q = [np.where(fa, 0.0, 1.0), np.where(fb, 0.0, 1.0)]
    def random(self, n): return self.q.pop(0)


def branch_signs(m, U):
    """the root choice of serial gates U (E+1, 2, 2): for each root pair of (1 +- f)/2, in the oracle's order, whether a (b) uses the
    outer root (flip). Returns fa, fb (bool arrays), the smallest |lambda_j| (ambiguity of the match) and the coefficients yh."""
    E = m.E; f = np.asarray(m.f(jnp.asarray(U))); yh = np.exp(-1j * np.outer(np.arange(E + 1), m.x)) @ f / (2 * E + 1)
    gp, gm = target_to_g(yh); a, b = ab_coefs(np.asarray(U)[None]); out = []
    for g, p in ((gp, a[0]), (gm, b[0])):
        lam = fr_roots(g); r_all = np.roots(g[::-1]); r_all = r_all[np.argsort(np.abs(r_all))][:E]   # inner roots, oracle order
        rp = np.roots(np.trim_zeros(p[::-1], 'f'))                                                     # zeros of the realised factor
        flips = []
        for z in r_all:
            zo = 1 / np.conj(z)
            d_in = np.min(np.abs(rp - z)) if len(rp) else np.inf; d_out = np.min(np.abs(rp - zo)) if len(rp) else 0.0
            flips.append(d_out < d_in)
        out.append((np.array(flips), float(np.min(np.abs(lam)))))
    return out[0][0], out[1][0], min(out[0][1], out[1][1]), yh


def realise_same_branch(m, U, dps=60):
    """exact realisation of the function of U on U's own branch; returns (gates, max |f_new - f|, smallest |lambda|)"""
    fa, fb, lam_min, yh = branch_signs(m, U)
    W = np.asarray(qsp_solution_mp(yh, 'random', 'random', 0.0, _FixedFlips(fa, fb), dps))[:, 0]
    err = float(np.abs(np.asarray(m.f(jnp.asarray(W))) - np.asarray(m.f(jnp.asarray(U)))).max())
    return W, err, lam_min
