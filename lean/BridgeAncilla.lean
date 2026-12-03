/-
BridgeAncilla.lean — Lemma A.1 (from J to data) for the ancilla circuit (24 Nov 2026; written by Claude).

  * `data_jac_ancilla`   J_data = BJ for the ancilla circuit: the derivative of the output at every input along every Lie coordinate is
                         the corresponding entry of B · J (`ancilla_model_eq_design`, `ancillaCoeffVec_hasDerivAt`).
  * `bridge_ancilla`     on the 2E+1 equispaced points, B D⁻¹/√n is orthogonal, B J = √n · Q (D J), and σ_min, σ_max of B J are √n times
                         those of D J, for the ancilla's J (`BridgeData.bridge_grid`, which holds for any J).
-/
import Mathlib
import PhaseLocking
import BridgeData

open Matrix

noncomputable section

namespace BridgeAncilla

/-- **`J_data = BJ` for the ancilla circuit.** -/
theorem data_jac_ancilla (L tbl : ℕ) (G : Gates L tbl (Fin 2 × Fin 2)) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : AIdx L tbl) :
    HasDerivAt (fun s => ancillaGateModel L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauliWord j.2.2) s)) (x i))
      ((designMatrix L x * ancillaJ L tbl G) i j) 0 :=
  dataJac_eq_design_mul L
    (fun (j : AIdx L tbl) s y => ancillaGateModel L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauliWord j.2.2) s)) y)
    (fun (j : AIdx L tbl) s => ancillaCoeffVec L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauliWord j.2.2) s)))
    (fun _ _ y => ancilla_model_eq_design L tbl _ y)
    (ancillaJ L tbl G) (fun j r => ancillaCoeffVec_hasDerivAt L tbl G j r) x i j

/-- **Lemma A.1 on the grid, ancilla circuit.** -/
theorem bridge_ancilla (L tbl : ℕ) (G : Gates L tbl (Fin 2 × Fin 2)) (x₀ : ℝ) :
    (BridgeData.Qm L x₀)ᵀ * BridgeData.Qm L x₀ = 1 ∧ BridgeData.Qm L x₀ * (BridgeData.Qm L x₀)ᵀ = 1 ∧
      designMatrix L (eqGrid L x₀) * ancillaJ L tbl G =
        Real.sqrt (2 * L + 1) • (BridgeData.Qm L x₀ * (Matrix.diagonal (PrivatePull.Dw L) * ancillaJ L tbl G)) ∧
      sigmaMin (designMatrix L (eqGrid L x₀) * ancillaJ L tbl G) =
        Real.sqrt (2 * L + 1) * sigmaMin (Matrix.diagonal (PrivatePull.Dw L) * ancillaJ L tbl G) ∧
      sigmaMax (designMatrix L (eqGrid L x₀) * ancillaJ L tbl G) =
        Real.sqrt (2 * L + 1) * sigmaMax (Matrix.diagonal (PrivatePull.Dw L) * ancillaJ L tbl G) :=
  BridgeData.bridge_grid L x₀ (ancillaJ L tbl G)

end BridgeAncilla

#print axioms BridgeAncilla.data_jac_ancilla
#print axioms BridgeAncilla.bridge_ancilla
