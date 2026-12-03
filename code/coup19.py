"""NB19: gradient descent with frequencies removed from the loss, logging every Fourier coefficient along the path.

The runner is pingd.make_wrunner (GD with Armijo steps in Lie coordinates on the row-weighted coefficient loss) called chunk by
chunk, so that the coefficient vector c_0..c_E of every run can be logged after every chunk. Row weights (wmask): 'full' = all
frequencies in the loss; 'lower' = c_E removed (only c_0..c_{E-1} are fitted); 'top' = only c_E is fitted; 'drop<k>' = the top k
frequencies removed (NB19 part D, the stall-shift test).
The step size carries over between chunks (eta of the previous chunk), so the result equals one uninterrupted run. A run stops once its
weighted objective is below 1e-14 (for the full loss this is the usual rule; with c_E removed it stops when the lower coefficients are fitted)."""
import numpy as np, jax, jax.numpy as jnp
from phaselock_fourier import coef_fns
from pingd import make_wrunner, wmask
jax.config.update('jax_enable_x64', True)

def weights(E, which, runs):
    """'full', 'lower' (= 'drop1'), 'top' (only c_E), or 'drop<k>': the top k frequencies E-k+1..E removed from the loss"""
    if which.startswith('drop'): drop = list(range(E - int(which[4:]) + 1, E + 1))
    else: drop = {'full': [], 'lower': [E], 'top': list(range(E))}[which]
    return np.tile(wmask(E, drop), (runs, 1))

def make_trunner(c, which_freeze=True):
    run = make_wrunner(c, freeze_obj=which_freeze); coef, _ = coef_fns(c); vc = jax.jit(jax.vmap(coef))
    def trun(U0, V, Yh, which, iters, log=500):
        """returns C (runs, iters//log + 1, E+1) complex coefficients, L (runs, iters//log + 1) true loss (all frequencies), U_end"""
        assert iters % log == 0
        U = jnp.asarray(U0); runs = U.shape[0]; W = weights(c.E, which, runs); eta = 1e-3
        C = [np.asarray(vc(U))]; L = [None]
        for _ in range(iters // log):
            Lc, _, U, eta = run(U, V, Yh, W, log, log=log, eta0=eta)
            if L[0] is None: L[0] = Lc[:, 0]
            C.append(np.asarray(vc(U))); L.append(Lc[:, -1])
        return np.stack(C, 1), np.stack(L, 1), np.asarray(U)
    return trun

SW = None
def lower_dist(C, Yh=None):
    """Parseval-weighted distance of c_0..c_{E-1} from their start values (Yh=None) or from the targets, per log point"""
    E = C.shape[-1] - 1; sw = np.r_[1., np.sqrt(2) * np.ones(E - 1)]
    ref = C[:, :1, :E] if Yh is None else Yh[:, None, :E]
    return np.linalg.norm((C[:, :, :E] - ref) * sw, axis=-1)

def kept_residual(C, Yh, V, kmax):
    """per run at the last log point: Parseval-weighted squared residual / V of every frequency 0..kmax (the ones in the loss)"""
    E = C.shape[-1] - 1; sw = np.r_[1., np.sqrt(2) * np.ones(E)]
    return (np.abs((C[:, -1, :] - Yh) * sw) ** 2 / V[:, None])[:, :kmax + 1]
