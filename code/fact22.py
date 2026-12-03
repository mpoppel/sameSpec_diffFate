"""NB22: starts for the factorial comparison of the two remedies (fix the start / add an entangled qubit).

serial:  'haar'   Haar SU(2) gates
         'uniform' qml.Rot angles uniform in [0, 2 pi)            (the practitioner's default)
         'small'  qml.Rot angles N(0, sigma_E^2) on every gate, sigma_E^2 = KAPPA / E   (the recipe; ends included, as NB15)
         'nf'     no-flip middle blocks, flip amplitude 0.1, Haar ends   (starts14 'nf')
ancilla: 'haar'   Haar SU(4) blocks
         'small'  middle blocks exp(i theta . P), theta ~ N(0, sigma_E^2) over the 15 two-qubit Paulis, Haar end blocks (start18; the end
                  blocks must not be near identity: the readout sits on the second qubit, NB18)
         'nf'     no-flip middle blocks on the encoding qubit's eigenbasis, flip amplitude 0.1   (starts14 'nf')
The ancilla has no Euler-angle convention, so it has no 'uniform' arm."""
import numpy as np
from starts14 import serial_start, ancilla_start
from starts15 import serial_rot_start
from start18 import small_angle_start

KAPPA = 0.24                       # sigma_E^2 E: sigma = 0.122, 0.100, 0.087 at E = 16, 24, 32 (0.1 at E = 24 as validated in NB15)

def sigma_E(E): return float(np.sqrt(KAPPA / E))

def start(c, circuit, init, seed):
    E = c.E
    if circuit == 'serial':
        if init == 'haar': return np.asarray(c.init(seed))
        if init == 'uniform': return serial_rot_start(c, seed, 'uniform')
        if init == 'small': return serial_rot_start(c, seed, 'gauss', sigma_E(E))
        if init == 'nf': return serial_start(c, seed, 'nf')
    if circuit == 'ancilla':
        if init == 'haar': return np.asarray(c.init(seed))
        if init == 'small': return small_angle_start(c, seed, sigma_E(E))
        if init == 'nf': return ancilla_start(c, seed, 'nf')
    raise ValueError((circuit, init))
