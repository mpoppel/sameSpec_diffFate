/-
Prop52.lean — Proposition 5.2 and its end-gate form under the paper's hypothesis c_E ≠ 0 (round 1, 23 Nov 2026; written by Claude).

`TopCoef.no_flip_identity_circuit`, `EndGateCircuit.end_gate_circuit` and `FrameLink.no_flip_identity_RX` assume that the four
extreme coefficients a_0, a_E, b_0, b_E are nonzero. The paper assumes c_E ≠ 0. Here:
  * `extremes_pos`         c_E ≠ 0 implies all four are nonzero: c_E = 2 a_E conj a_0 = −2 b_E conj b_0
                           (from `TopCoef.orth_extreme` and `TopCoef.top_coeff_ab`; needs only a unitary last gate);
  * `pi_eq_four_squares_ab`  the first equality, Π = |a_0|² + |a_E|² + |b_0|² + |b_E|², in the convention of `TopCoef`
                           (a_E = c_0(0), b_E = c_0(1), a_0 = c_E(0), b_0 = c_E(1)), for unitary gates, no further hypothesis;
  * `no_flip_identity_cE`, `end_gate_cE`, `no_flip_identity_RX_cE`, `pi_eq_four_squares_RX`: Proposition 5.2 and the end-gate form
    with c_E ≠ 0 in place of the four nonzero extremes, for the circuit in the encoding frame and for the paper's circuit (R_X).
-/
import Mathlib
import PathStructure
import PathExpansion
import TopCoef
import EndGateCircuit
import FrameLink

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace Prop52

variable (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 : Fin 2)

/-- `c_E ≠ 0` forces all four extreme coefficients to be nonzero. -/
theorem extremes_pos (hlast : W (Fin.last (L + 1)) ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    0 < ‖stateCoeff W s0 0 (L + 1)‖ ∧ 0 < ‖stateCoeff W s0 0 0‖ ∧
      0 < ‖stateCoeff W s0 1 (L + 1)‖ ∧ 0 < ‖stateCoeff W s0 1 0‖ := by
  have o := TopCoef.orth_extreme L W hlast s0
  have t := TopCoef.top_coeff_ab L W s0
  have ha : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) =
      2 * (stateCoeff W s0 0 0 * (starRingEnd ℂ) (stateCoeff W s0 0 (L + 1))) := by
    linear_combination t - o
  have hb : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) =
      -2 * (stateCoeff W s0 1 0 * (starRingEnd ℂ) (stateCoeff W s0 1 (L + 1))) := by
    linear_combination t + o
  refine ⟨norm_pos_iff.mpr ?_, norm_pos_iff.mpr ?_, norm_pos_iff.mpr ?_, norm_pos_iff.mpr ?_⟩
  · intro h; apply hc; rw [ha, h]; simp
  · intro h; apply hc; rw [ha, h]; simp
  · intro h; apply hc; rw [hb, h]; simp
  · intro h; apply hc; rw [hb, h]; simp

/-- **Proposition 5.2, first equality**, in the convention of `TopCoef`. -/
theorem pi_eq_four_squares_ab (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    noFlipProd L W = ‖stateCoeff W s0 0 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 0 0‖ ^ 2 +
      ‖stateCoeff W s0 1 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 1 0‖ ^ 2 := by
  have hE := extreme_norm_one L W hW s0
  have h0 := extreme_norm_zero L W hW s0
  have hs := col_norm_sq _ (hW 0) s0
  simp only [Fin.sum_univ_two] at hE h0 hs
  linear_combination -hE - h0 - noFlipProd L W * hs

/-- **Proposition 5.2, second equality**, for `c_E ≠ 0`. -/
theorem no_flip_identity_cE (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    noFlipProd L W =
      ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2 *
        ((‖stateCoeff W s0 0 0‖ / ‖stateCoeff W s0 0 (L + 1)‖ + (‖stateCoeff W s0 0 0‖ / ‖stateCoeff W s0 0 (L + 1)‖)⁻¹) +
         (‖stateCoeff W s0 1 0‖ / ‖stateCoeff W s0 1 (L + 1)‖ + (‖stateCoeff W s0 1 0‖ / ‖stateCoeff W s0 1 (L + 1)‖)⁻¹)) := by
  obtain ⟨h1, h2, h3, h4⟩ := extremes_pos L W s0 (hW _) hc
  exact TopCoef.no_flip_identity_circuit L W hW s0 h1 h2 h3 h4

/-- **End-gate form** (Section 5.2), for `c_E ≠ 0`: `|c_E| = ½ Π sin α sin β`. -/
theorem end_gate_cE (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ =
      noFlipProd L W * (2 * ‖W 0 0 s0‖ * ‖W 0 1 s0‖) *
        (2 * ‖W (Fin.last (L + 1)) 0 0‖ * ‖W (Fin.last (L + 1)) 0 1‖) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := extremes_pos L W s0 (hW _) hc
  exact EndGateCircuit.end_gate_circuit (L := L) (W := W) (s0 := s0) hW h1 h2 h3 h4

/-! ## The paper's circuit (R_X encodings, input |0⟩, readout Z) -/

variable (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)

/-- **Proposition 5.2, second equality, for the paper's circuit**, for `c_E ≠ 0`. -/
theorem no_flip_identity_RX_cE (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 =
      ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ)‖ / 2 *
        ((‖stateCoeff (reframe L V) 0 0 0‖ / ‖stateCoeff (reframe L V) 0 0 (L + 1)‖ +
            (‖stateCoeff (reframe L V) 0 0 0‖ / ‖stateCoeff (reframe L V) 0 0 (L + 1)‖)⁻¹) +
         (‖stateCoeff (reframe L V) 0 1 0‖ / ‖stateCoeff (reframe L V) 0 1 (L + 1)‖ +
            (‖stateCoeff (reframe L V) 0 1 0‖ / ‖stateCoeff (reframe L V) 0 1 (L + 1)‖)⁻¹)) := by
  obtain ⟨h1, h2, h3, h4⟩ := extremes_pos L (reframe L V) 0 (FrameLink.reframe_mem L V hV _) hc
  exact FrameLink.no_flip_identity_RX (L := L) (V := V) hV h1 h2 h3 h4

/-- **Proposition 5.2, first equality, for the paper's circuit.** -/
theorem pi_eq_four_squares_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 =
      ‖stateCoeff (reframe L V) 0 0 (L + 1)‖ ^ 2 + ‖stateCoeff (reframe L V) 0 0 0‖ ^ 2 +
        ‖stateCoeff (reframe L V) 0 1 (L + 1)‖ ^ 2 + ‖stateCoeff (reframe L V) 0 1 0‖ ^ 2 := by
  rw [← FrameLink.noFlipProd_reframe]
  exact pi_eq_four_squares_ab L (reframe L V) 0 (FrameLink.reframe_mem L V hV)

end Prop52

#print axioms Prop52.extremes_pos
#print axioms Prop52.pi_eq_four_squares_ab
#print axioms Prop52.no_flip_identity_cE
#print axioms Prop52.end_gate_cE
#print axioms Prop52.no_flip_identity_RX_cE
#print axioms Prop52.pi_eq_four_squares_RX
