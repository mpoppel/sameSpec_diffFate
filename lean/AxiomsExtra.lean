import InitProduct
import PathStructure
import PrivatePull
import BranchFacts

/-!
Axioms behind the README theorems not covered by `Axioms.lean` and `AxiomsRigid.lean`. Run with

    lake env lean AxiomsExtra.lean

after `lake build BranchFacts`. Each line should list only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms InitProduct.slln_log
#print axioms PathStructure.circRX_eq_circ
#print axioms PathStructure.serial_top_product
#print axioms PrivatePull.flow_loss
