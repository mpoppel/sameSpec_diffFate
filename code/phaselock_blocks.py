"""Block circuits for NB7 (generalises NB5/NB6's BlockCircuit): every block is a product of slots, each slot a gate of a given kind
that moves only along an allowed set of Pauli generators.

Slot kinds:  'su2'  one-qubit gate (serial circuit)            init Haar SU(2)
             'loc0' V x I on the encoding qubit (ancilla)       init Haar SU(2) x I
             'su4'  two-qubit gate                              init Haar SU(4)
             'fix4' fixed two-qubit gate (never moves)          init Haar SU(4)
             'id'   unused slot                                 identity
Generators: a mask over paulis(nq) per slot (the update is U <- U exp(i th.P) with th masked, as in phaselock_core).
Block l = G_{l,tbl-1} ... G_{l,0}. With one 'su4' per block and full masks this is phaselock_core's ancilla circuit; with one
'su2' per block, the serial circuit; with 'loc0'/'su4' slots at chosen blocks, NB4-NB6's mixed circuits.
"""
import itertools
import numpy as np, jax, jax.numpy as jnp
from phaselock_core import ARMS, paulis, rx_layer, expi, haar
jax.config.update('jax_enable_x64', True)

WORDS2 = [w for w in itertools.product(range(4), repeat=2) if any(w)]          # order of paulis(2); w = (qubit 0, qubit 1)
GEN = {'full': [1.] * 15,
       'loc0': [1. if w[1] == 0 else 0. for w in WORDS2],                        # P x I: the encoding qubit only
       'locZZ': [1. if (w[0] == 0 or w[1] == 0 or w == (3, 3)) else 0. for w in WORDS2],
       'locXYZ': [1. if (w[0] == 0 or w[1] == 0 or w in ((1, 1), (2, 2), (3, 3))) else 0. for w in WORDS2],
       'locXY0': [1. if w in ((1, 0), (2, 0)) else 0. for w in WORDS2]}         # X x I, Y x I: two directions on the encoding qubit
def words_mask(words): return [1. if w in words else 0. for w in WORDS2]


class SlotCircuit:
    """slots: list over blocks l = 0..L of lists of (kind, mask) with mask a length-nP list (None = all generators)."""
    def __init__(self, arm, E, slots, name=''):
        a = ARMS[arm]; self.arm, self.E, self.name = arm, E, name
        self.nq, self.enc, self.L, self.d = a['nq'], a['enc'], E // a['div'], 2 ** a['nq']
        assert len(slots) == self.L + 1
        self.P = jnp.asarray(paulis(self.nq)); self.nP = self.P.shape[0]
        self.z = jnp.asarray([1. if b % 2 == 0 else -1. for b in range(self.d)])
        L, d = self.L, self.d; self.tbl = max(len(s) for s in slots)
        kind = [[s[t][0] if t < len(s) else 'id' for t in range(self.tbl)] for s in slots]
        mask = np.zeros((L + 1, self.tbl, self.nP))
        for l, s in enumerate(slots):
            for t, (k_, m_) in enumerate(s):
                if k_ in ('fix4', 'id'): continue
                mask[l, t] = np.ones(self.nP) if m_ is None else np.asarray(m_)
        self.kind, self.mask = kind, jnp.asarray(mask)
        self.nparam = mask.size; self.active = np.flatnonzero(mask.ravel() > 0)
        P, z, enc, M = self.P, self.z, self.enc, self.mask
        def blocks(Us):
            W = Us[:, 0]
            for t in range(1, self.tbl): W = jnp.einsum('lab,lbc->lac', Us[:, t], W)
            return W
        def state(Us, X):
            W = blocks(Us); RX = rx_layer(X, enc)
            psi = jnp.broadcast_to(W[0][:, 0], (X.shape[0], d))
            def layer(p, Wl): return jnp.einsum('ab,nb->na', Wl, jnp.einsum('nab,nb->na', RX, p)), None
            psi, _ = jax.lax.scan(layer, psi, W[1:]); return psi
        def f(Us, X): psi = state(Us, X); return jnp.real(jnp.sum(jnp.abs(psi) ** 2 * z, axis=1))
        def pert(Us, th): return Us + 1j * Us @ jnp.einsum('ltk,kab->ltab', th * M, P)
        def loss(Us, X, y, V): return jnp.mean((f(Us, X) - y) ** 2) / V
        def grad(Us, X, y, V): return jax.grad(lambda th: loss(pert(Us, th), X, y, V))(jnp.zeros((L + 1, self.tbl, self.nP))) * M
        def jac(Us, X, y): return jax.jacrev(lambda th: f(pert(Us, th.reshape(L + 1, self.tbl, self.nP)), X) - y)(jnp.zeros(self.nparam))
        loc = [(l, t) for l in range(L + 1) for t in range(self.tbl) if kind[l][t] in ('su2', 'loc0')]
        gen = [(l, t) for l in range(L + 1) for t in range(self.tbl) if kind[l][t] == 'su4']
        sig = jnp.asarray(paulis(1)); I2 = jnp.eye(2, dtype=complex)
        wl = [0, 1, 2] if self.nq == 1 else [WORDS2.index((p_, 0)) for p_ in (1, 2, 3)]
        li, lt = (jnp.asarray([a_[0] for a_ in loc], int), jnp.asarray([a_[1] for a_ in loc], int)) if loc else (None, None)
        gi, gt = (jnp.asarray([a_[0] for a_ in gen], int), jnp.asarray([a_[1] for a_ in gen], int)) if gen else (None, None)
        def expo(th):                                         # identity on 'fix4' and 'id' slots (their mask is zero)
            th = th * M; Ex = jnp.broadcast_to(jnp.eye(d, dtype=complex), (L + 1, self.tbl, d, d))
            if loc:
                cf = th[li, lt][:, wl]; n = jnp.sqrt(jnp.sum(cf ** 2, 1))
                e2 = jnp.cos(n)[:, None, None] * I2 + 1j * jnp.sinc(n / jnp.pi)[:, None, None] * jnp.einsum('mk,kab->mab', cf, sig)
                Ex = Ex.at[li, lt].set(e2 if self.nq == 1 else jax.vmap(lambda e: jnp.kron(e, I2))(e2))
            if gen: Ex = Ex.at[gi, gt].set(jax.vmap(expi)(jnp.einsum('mk,kab->mab', th[gi, gt], P)))
            return Ex
        def step(Us, th): return Us @ expo(th)
        def step_ref(Us, th): return Us @ jax.vmap(jax.vmap(expi))(jnp.einsum('ltk,kab->ltab', th * M, P))
        self.step_ref = jax.jit(step_ref)
        self.state, self.f, self.loss, self.grad, self.jac, self.step, self.pert = state, f, loss, grad, jac, step, pert
        self.jf, self.jloss, self.jgrad, self.jjac, self.jstep = map(jax.jit, (f, loss, grad, jac, step))

    def init(self, seed):
        """per block, draws in slot order from one stream"""
        rng = np.random.default_rng(seed); out = []
        for l in range(self.L + 1):
            row = []
            for t in range(self.tbl):
                kd = self.kind[l][t]
                row.append(haar(2, rng) if kd == 'su2' else haar(4, rng) if kd in ('su4', 'fix4')
                           else np.kron(haar(2, rng), np.eye(2)) if kd == 'loc0' else np.eye(self.d))
            out.append(row)
        return jnp.asarray(np.array(out, dtype=complex))


# ── builders ────────────────────────────────────────────────────────────────────────────────────────────────────────
def serial(E, gates=1): return SlotCircuit('serial', E, [[('su2', None)] * gates for _ in range(E + 1)], 'serial')
def ancilla(E): return SlotCircuit('ancilla', E, [[('su4', None)] for _ in range(E + 1)], 'ancilla')
def mixed(E, gen_blocks, gen_kind='full', name='mixed'):
    """NB4/NB5/NB6: general SU(4) blocks at gen_blocks (the last block is added), V x I elsewhere"""
    g = sorted(set(gen_blocks) | {E})
    return SlotCircuit('ancilla', E, [[('su4', GEN[gen_kind])] if l in g else [('loc0', GEN['loc0'])] for l in range(E + 1)], name)
def fixed_mix(E, trainable='locXY0', seed=None, name=None):
    """count-matched, structure-broken: every block = (fixed Haar SU(4)) x (trainable gate), i.e. the trainable gate acts first and
    the fixed gate mixes it onto both qubits (the other order would leave the last block's encoding-qubit gate invisible to the
    readout on qubit 1). trainable:
       'locXY0'  V on the encoding qubit along X x I, Y x I (2 directions per block: P = 2(E+1), the serial tangent count)
       'loc0'    V on the encoding qubit along X, Y, Z (3 per block: the serial parameter count)
       'rand2'   a general SU(4) gate along 2 Pauli words drawn per block (fixed by `seed`)"""
    if trainable == 'rand2':
        rng = np.random.default_rng(seed); slots = []
        for l in range(E + 1):
            ws = [WORDS2[i] for i in rng.choice(15, 2, replace=False)]; slots.append([('su4', words_mask(ws)), ('fix4', None)])
    else:
        slots = [[('loc0', GEN[trainable]), ('fix4', None)] for _ in range(E + 1)]
    return SlotCircuit('ancilla', E, slots, name or f'fixmix_{trainable}')

def general_blocks_nb4(L, k, where='even'):
    if k >= L + 1: return list(range(L + 1))
    if where == 'even': rest = list(np.round(np.linspace(0, L - 1, k - 1)).astype(int)) if k > 1 else []
    elif where == 'front': rest = list(range(k - 1))
    elif where == 'back': rest = list(range(L - k + 1, L))
    else: raise ValueError(where)
    return sorted(set(rest) | {L})

def stretches(g, E):
    """number of encodings in each stretch between general blocks (encoding m sits between blocks m-1 and m)"""
    return np.bincount(np.array([sum(b < m for b in g) for m in range(1, E + 1)]), minlength=len(g) + 1)
def eff_stretches(g, E): c = stretches(g, E) / E; return float(1 / np.sum(c ** 2))
def longest(g, E): return int(stretches(g, E).max())
