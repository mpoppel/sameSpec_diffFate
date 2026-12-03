import RigidCore
import RigidChart
import RigidSmooth
import RigidGauge
import RigidOrbit
import RigidA11
import RigidMain
import RigidCov
import RigidUniform
import RigidPrivate
import PrivatePull

/-!
Axioms behind the rigidity files (Theorem 4.1, Lemmas A.11 and A.12). Run with

    lake env lean AxiomsRigid.lean

after `lake build`. Each line should list only `propext`, `Classical.choice` and `Quot.sound`.
The `#print axioms` lines were moved here from the files themselves so that building a file that imports them stays quiet.
-/

#print axioms RigidCore.fibre_param
#print axioms RigidCore.fibre_param_mem
#print axioms RigidChart.pinv_chi
#print axioms RigidChart.chi_mem
#print axioms RigidChart.chi_pinv
#print axioms RigidSmooth.Phi_cd
#print axioms RigidSmooth.F_strict
#print axioms RigidSmooth.DF_apply
#print axioms RigidSmooth.DF_surj_iff
#print axioms RigidGauge.P_gauge
#print axioms RigidGauge.gauge_model
#print axioms RigidGauge.gauge_coeff
#print axioms RigidOrbit.gauge_mem
#print axioms RigidOrbit.Gam_zero
#print axioms RigidOrbit.Gam_cd
#print axioms RigidOrbit.Gam_fderiv
#print axioms RigidA11.orbit_inj
#print axioms RigidMain.rigid_fibre
#print axioms RigidCov.Rg_orth
#print axioms RigidCov.cov
#print axioms RigidCov.cov_gram
#print axioms RigidUniform.rigid_fibre_c
#print axioms RigidUniform.inv_uniform_c
#print axioms RigidUniform.rigid_uniform
#print axioms RigidUniform.rigid_uniform_charpoly
#print axioms RigidUniform.gram_fun_of_coeff
#print axioms RigidPrivate.pf_gauge
#print axioms RigidPrivate.pf_uniform
#print axioms PrivatePull.grad_formula
#print axioms PrivatePull.private_pull
#print axioms PrivatePull.descent
#print axioms PrivatePull.smin_le_private
#print axioms PrivatePull.coeff_flow
