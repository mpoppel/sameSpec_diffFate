/-
SinglePath.lean — Lemma A.14 (single path) for the paper's circuit, all parts (round 1, 23 Nov 2026; written by Claude).

Paper: c_E = φ_0 φ_E ∏_{l=1}^{E-1} conj(α_l)² up to a unit phase, with end factors |φ_0|, |φ_E| ≤ 1 determined by W_0 and W_E;
hence |c_E| ≤ Π.  Here, for the paper's circuit (`R_X` encodings, input |0⟩, readout Z, gates V written in the encoding frame
by `reframe`), with α_l = ⟨+|V_l|+⟩ the no-flip amplitude (`InitProduct.noFlip ketPlus`):

  * `top_split`         c_E = φ_0 · φ_E · ∏_{middle l} φ_l, with φ_0 a function of the first gate, φ_E of the last gate, φ_l of
                        gate l (`PathStructure.phiS`);
  * `su2_corner`        for M ∈ SU(2), M₁₁ = conj M₀₀;
  * `middle_factor_SU`  for V_l ∈ SU(2), the middle factor is exactly conj(α_l)² (so no phase is needed for SU(2) gates);
  * `middle_factor_norm` for unitary V_l, |φ_l| = |α_l|² (so for U(2) gates the product equals ∏ conj(α_l)² up to a unit phase);
  * `end_first_le`, `end_last_le`  |φ_0| ≤ 1 and |φ_E| ≤ 1 for unitary end gates;
  * `cE_le_pi`          |c_E| ≤ Π = ∏_l |α_l|², for unitary gates;
  * `single_path_RX`    **Lemma A.14**, all parts together, for SU(2) gates.
-/
import Mathlib
import PathStructure
import PathExpansion
import InitProduct
import InitBridge
import TopCoef
import FrameLink
import EndGateCircuit
import Prop52
import FrameLink2

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace SinglePath

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The product form -/

/-- `c_E = φ_0 · φ_E · ∏_{middle} φ_l` (rearrangement of `PathStructure.serial_top_product`). -/
theorem top_split (L : ℕ) (z : Fin 2 → ℂ) (W : Fin (L + 1 + 1) → M2) :
    coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ) =
      phiS (L + 1) z 0 (W 0) * phiS (L + 1) z (Fin.last (L + 1)) (W (Fin.last (L + 1))) *
        ∏ l ∈ InitBridge.middle L, phiS (L + 1) z l (W l) := by
  rw [serial_top_product]
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (L + 1 + 1)))]
  rw [← Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (L + 1 + 1))) _
    (Finset.mem_erase.mpr ⟨h0L.symm, Finset.mem_univ _⟩)]
  have hmid : (Finset.univ.erase (0 : Fin (L + 1 + 1))).erase (Fin.last (L + 1)) = InitBridge.middle L := by
    ext l; simp [InitBridge.middle, Finset.mem_erase]; tauto
  rw [hmid, ← mul_assoc]

/-! ## Middle factors -/

/-- For `M ∈ SU(2)`, `M₁₁ = conj M₀₀`. -/
lemma su2_corner (M : M2) (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    M 1 1 = starRingEnd ℂ (M 0 0) := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hM
  obtain ⟨hU, hdet⟩ := hM
  have e1 : (star M * M) 0 0 = 1 := by rw [Matrix.mem_unitaryGroup_iff'.mp hU]; simp
  have e2 : (star M * M) 0 1 = 0 := by rw [Matrix.mem_unitaryGroup_iff'.mp hU]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply] at e1 e2
  change (starRingEnd ℂ) (M 0 0) * M 0 0 + (starRingEnd ℂ) (M 1 0) * M 1 0 = 1 at e1
  change (starRingEnd ℂ) (M 0 0) * M 0 1 + (starRingEnd ℂ) (M 1 0) * M 1 1 = 0 at e2
  rw [Matrix.det_fin_two] at hdet
  linear_combination (starRingEnd ℂ (M 0 0)) * hdet + M 1 0 * e2 - M 1 1 * e1

lemma det_Hm_sq : Matrix.det PathStructure.Hm * Matrix.det PathStructure.Hm = 1 := by
  rw [← Matrix.det_mul, FrameLink2.Hm_sq, Matrix.det_one]

/-- `H V H ∈ SU(2)` for `V ∈ SU(2)`. -/
lemma frame_mem_SU (V : M2) (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    PathStructure.Hm * V * PathStructure.Hm ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hV ⊢
  refine ⟨mul_mem (mul_mem InitBridge.Hm_mem_unitary hV.1) InitBridge.Hm_mem_unitary, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, hV.2]
  linear_combination det_Hm_sq

/-- **Middle factor for SU(2) gates**: `φ_l = conj(α_l)²`, `α_l = ⟨+|V_l|+⟩`. -/
theorem middle_factor_SU (L : ℕ) (z : Fin 2 → ℂ) (V : Fin (L + 1 + 1) → M2) (l : Fin (L + 1 + 1))
    (hl : l ∈ InitBridge.middle L) (hV : V l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    phiS (L + 1) z l (reframe L V l) = (starRingEnd ℂ (InitProduct.noFlip InitProduct.ketPlus (V l))) ^ 2 := by
  have hl' : l ≠ 0 ∧ l ≠ Fin.last (L + 1) := by simpa [InitBridge.middle] using hl
  have hr : reframe L V l = PathStructure.Hm * V l * PathStructure.Hm := by
    simp [PathStructure.reframe, hl'.1, hl'.2]
  unfold phiS
  rw [if_neg hl'.2, if_neg hl'.1, hr, su2_corner _ (frame_mem_SU _ hV), InitBridge.frame_entry_eq_noFlip]
  ring

/-- **Middle factor for unitary gates**: `|φ_l| = |α_l|²`. -/
theorem middle_factor_norm (L : ℕ) (z : Fin 2 → ℂ) (V : Fin (L + 1 + 1) → M2) (l : Fin (L + 1 + 1))
    (hl : l ∈ InitBridge.middle L) (hV : V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖phiS (L + 1) z l (reframe L V l)‖ = ‖InitProduct.noFlip InitProduct.ketPlus (V l)‖ ^ 2 := by
  have hl' : l ≠ 0 ∧ l ≠ Fin.last (L + 1) := by simpa [InitBridge.middle] using hl
  have hr : reframe L V l = PathStructure.Hm * V l * PathStructure.Hm := by
    simp [PathStructure.reframe, hl'.1, hl'.2]
  rw [hr, InitBridge.phiS_middle_norm L z l hl (V l) hV, Complex.normSq_eq_norm_sq]

/-! ## End factors -/

/-- `|φ_0| ≤ 1`: the first factor is `conj(M₀₀) M₁₀` of the (reframed) first gate. -/
theorem end_first_le (L : ℕ) (z : Fin 2 → ℂ) (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖phiS (L + 1) z 0 M‖ ≤ 1 := by
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  unfold phiS
  rw [if_neg h0L, if_pos rfl, norm_mul]
  have hc : ‖(starRingEnd ℂ) (M 0 0)‖ = ‖M 0 0‖ := by simp
  rw [hc]
  have hcol := col_norm_sq M hM 0
  simp only [Fin.sum_univ_two] at hcol
  nlinarith [sq_nonneg (‖M 0 0‖ - ‖M 1 0‖), norm_nonneg (M 0 0), norm_nonneg (M 1 0)]

/-- `|φ_E| ≤ 1` for a readout with `|z_i| ≤ 1`: the last factor is `Σ_i z_i conj(M_{i0}) M_{i1}` of the (reframed) last gate. -/
theorem end_last_le (L : ℕ) (z : Fin 2 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖phiS (L + 1) z (Fin.last (L + 1)) M‖ ≤ 1 := by
  unfold phiS
  rw [if_pos rfl, Fin.sum_univ_two]
  have hc : ∀ i : Fin 2, ‖z i * (starRingEnd ℂ) (M i 0) * M i 1‖ ≤ ‖M i 0‖ * ‖M i 1‖ := by
    intro i
    rw [norm_mul, norm_mul]
    have : ‖(starRingEnd ℂ) (M i 0)‖ = ‖M i 0‖ := by simp
    rw [this]
    have h1 := hz i
    have h2 : 0 ≤ ‖M i 0‖ * ‖M i 1‖ := by positivity
    nlinarith [norm_nonneg (z i), norm_nonneg (M i 0), norm_nonneg (M i 1)]
  have r0 := EndGateCircuit.row_norm_sq M hM 0
  have r1 := EndGateCircuit.row_norm_sq M hM 1
  simp only [Fin.sum_univ_two] at r0 r1
  calc ‖z 0 * (starRingEnd ℂ) (M 0 0) * M 0 1 + z 1 * (starRingEnd ℂ) (M 1 0) * M 1 1‖
      ≤ ‖z 0 * (starRingEnd ℂ) (M 0 0) * M 0 1‖ + ‖z 1 * (starRingEnd ℂ) (M 1 0) * M 1 1‖ := norm_add_le _ _
    _ ≤ ‖M 0 0‖ * ‖M 0 1‖ + ‖M 1 0‖ * ‖M 1 1‖ := add_le_add (hc 0) (hc 1)
    _ ≤ 1 := by
        nlinarith [sq_nonneg (‖M 0 0‖ - ‖M 0 1‖), sq_nonneg (‖M 1 0‖ - ‖M 1 1‖)]

lemma readout_le (i : Fin 2) : ‖(![1, -1] : Fin 2 → ℂ) i‖ ≤ 1 := by
  fin_cases i <;> simp

/-! ## The bound |c_E| ≤ Π -/

/-- **`|c_E| ≤ Π`** for the paper's circuit with unitary gates. -/
theorem cE_le_pi (L : ℕ) (V : Fin (L + 1 + 1) → M2) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ)‖ ≤
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  have o := TopCoef.orth_extreme L (reframe L V) (FrameLink.reframe_mem L V hV _) 0
  have t := TopCoef.top_coeff_ab L (reframe L V) 0
  have ha : coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ) =
      2 * (stateCoeff (reframe L V) 0 0 0 * (starRingEnd ℂ) (stateCoeff (reframe L V) 0 0 (L + 1))) := by
    linear_combination t - o
  rw [Prop52.pi_eq_four_squares_RX L V hV, ha, norm_mul, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hc : ‖(starRingEnd ℂ) (stateCoeff (reframe L V) 0 0 (L + 1))‖ = ‖stateCoeff (reframe L V) 0 0 (L + 1)‖ := by simp
  rw [h2, hc]
  nlinarith [sq_nonneg (‖stateCoeff (reframe L V) 0 0 0‖ - ‖stateCoeff (reframe L V) 0 0 (L + 1)‖),
    sq_nonneg ‖stateCoeff (reframe L V) 0 1 (L + 1)‖, sq_nonneg ‖stateCoeff (reframe L V) 0 1 0‖]

/-! ## Lemma A.14 -/

/-- **Lemma A.14 (single path)** for the paper's circuit with gates in SU(2): `c_E = φ_0 φ_E ∏_{middle} conj(α_l)²`, where `φ_0`
depends only on `V_0` and `φ_E` only on `V_E`, `|φ_0|, |φ_E| ≤ 1`, and `|c_E| ≤ Π = ∏_l |α_l|²`. -/
theorem single_path_RX (L : ℕ) (V : Fin (L + 1 + 1) → M2) (hV : ∀ l, V l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ) =
        phiS (L + 1) ![1, -1] 0 (PathStructure.Hm * V 0) *
          phiS (L + 1) ![1, -1] (Fin.last (L + 1)) (V (Fin.last (L + 1)) * PathStructure.Hm) *
          ∏ l ∈ InitBridge.middle L, (starRingEnd ℂ (InitProduct.noFlip InitProduct.ketPlus (V l))) ^ 2 ∧
      ‖phiS (L + 1) ![1, -1] 0 (PathStructure.Hm * V 0)‖ ≤ 1 ∧
      ‖phiS (L + 1) ![1, -1] (Fin.last (L + 1)) (V (Fin.last (L + 1)) * PathStructure.Hm)‖ ≤ 1 ∧
      ‖coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ)‖ ≤
        ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  have hU : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV l)).1
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have r0 : PathStructure.reframe L V 0 = PathStructure.Hm * V 0 := by simp [PathStructure.reframe, h0L]
  have rE : PathStructure.reframe L V (Fin.last (L + 1)) = V (Fin.last (L + 1)) * PathStructure.Hm := by simp [PathStructure.reframe]
  refine ⟨?_, ?_, ?_, cE_le_pi L V hU⟩
  · rw [top_split, r0, rE]
    congr 1
    exact Finset.prod_congr rfl fun l hl => middle_factor_SU L _ V l hl (hV l)
  · exact end_first_le L _ _ (mul_mem InitBridge.Hm_mem_unitary (hU 0))
  · exact end_last_le L _ readout_le _ (mul_mem (hU _) InitBridge.Hm_mem_unitary)

end SinglePath

#print axioms SinglePath.top_split
#print axioms SinglePath.su2_corner
#print axioms SinglePath.middle_factor_SU
#print axioms SinglePath.middle_factor_norm
#print axioms SinglePath.end_first_le
#print axioms SinglePath.end_last_le
#print axioms SinglePath.cE_le_pi
#print axioms SinglePath.single_path_RX
