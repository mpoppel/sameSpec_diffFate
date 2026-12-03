/-
FrameLink2.lean — the remaining circuit-level results for the paper's circuit (R_X encodings, input |0⟩, readout Z), round 1
(20 Nov 2026; written by Claude). Continues `FrameLink`.

The paper's circuit with gates `V` equals, as a matrix, the encoding-frame circuit with gates `reframe L V` (`circRX_eq_circ`), and
`reframe` is an involution on unitary gates (`reframe_invol`), so every encoding-frame circuit is the reframe of a paper circuit.
The paper writes a, b, c_n and the roots in the encoding eigenbasis (Section 5.2); here they are those of `reframe L V`. f and Π are
the paper's (`FrameLink.fRX`, `∏ |⟨+|V_l|+⟩|²`).

  * `end_gate_RX`                       Proposition 5.2, end-gate form;
  * `Gp_RX`, `Gm_RX`, `pi_le_max_RX`, `pi_eq_max_iff_RX`     Corollary 5.3(i);
  * `extreme_pi_ge_any_RX`, `total_flip_any_RX`, `energy_le_moment_RX`   Corollary 5.3(ii), every extreme branch;
  * `branch_count_a_RX`, `branch_count_b_RX`                  Proposition 5.5;
  * `coeff_eq_zero_diag_RX`, `reframe_update`, `coeff_expand_RX`, `dcoeff_eq_zero_RX`   Proposition A.16, frequencies;
  * `Hm_sq`, `reframe_invol`, `branch_realised_RX`             every root choice is realised by a paper circuit with the same f.
-/
import Mathlib
import PhaseLocking
import PathStructure
import InitProduct
import InitBridge
import PathExpansion
import EndGateCircuit
import JensenCircuit
import JensenBranch
import ExtremeMax
import BranchCount
import NoFlipBook
import Realise
import FrameLink

open Finset Matrix

noncomputable section

namespace FrameLink2

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

open FrameLink

/-! ## The frame change is an involution -/

lemma Hm_star : star PathStructure.Hm = PathStructure.Hm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PathStructure.Hm, Matrix.star_apply]

lemma Hm_sq : PathStructure.Hm * PathStructure.Hm = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp InitBridge.Hm_mem_unitary
  rwa [Hm_star] at h

lemma reframe_invol (L : ℕ) (W : Fin (L + 1 + 1) → M2) : PathStructure.reframe L (PathStructure.reframe L W) = W := by
  funext l
  unfold PathStructure.reframe
  split_ifs
  · rw [Matrix.mul_assoc, Hm_sq, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Hm_sq, Matrix.one_mul]
  · simp only [← Matrix.mul_assoc]
    rw [Hm_sq, Matrix.one_mul, Matrix.mul_assoc, Hm_sq, Matrix.mul_one]

variable (L : ℕ) (V : Fin (L + 1 + 1) → M2)

/-! ## Proposition 5.2, end-gate form -/

theorem end_gate_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA0 : 0 < ‖PathExpansion.stateCoeff (PathStructure.reframe L V) 0 0 (L + 1)‖)
    (hAE : 0 < ‖PathExpansion.stateCoeff (PathStructure.reframe L V) 0 0 0‖)
    (hB0 : 0 < ‖PathExpansion.stateCoeff (PathStructure.reframe L V) 0 1 (L + 1)‖)
    (hBE : 0 < ‖PathExpansion.stateCoeff (PathStructure.reframe L V) 0 1 0‖) :
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ =
      (∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2) *
        (2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) *
        (2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) / 2 := by
  rw [← noFlipProd_reframe]
  exact EndGateCircuit.end_gate_circuit L (PathStructure.reframe L V) 0 (reframe_mem L V hV) hA0 hAE hB0 hBE

/-! ## Corollary 5.3 -/

/-- `G₊ = exp ⟨log (1 + f)/2⟩` of the paper's `f`. -/
def GpRX : ℝ := Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 + fRX L V x) / 2))

/-- `G₋ = exp ⟨log (1 − f)/2⟩` of the paper's `f`. -/
def GmRX : ℝ := Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 - fRX L V x) / 2))

lemma Gp_RX : GpRX L V = ExtremeMax.Gp L (PathStructure.reframe L V) 0 := by
  unfold GpRX ExtremeMax.Gp
  simp only [fRX_eq]

lemma Gm_RX : GmRX L V = ExtremeMax.Gm L (PathStructure.reframe L V) 0 := by
  unfold GmRX ExtremeMax.Gm
  simp only [fRX_eq]

/-- **Corollary 5.3(i), bound, for the paper's circuit.** -/
theorem pi_le_max_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 ≤
      GpRX L V + GmRX L V +
        (‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ / 2) ^ 2 *
          ((GpRX L V)⁻¹ + (GmRX L V)⁻¹) := by
  rw [← noFlipProd_reframe, Gp_RX, Gm_RX]
  exact ExtremeMax.pi_le_max L (PathStructure.reframe L V) 0 (reframe_mem L V hV) hc

/-- **Corollary 5.3(i), equality, for the paper's circuit.** -/
theorem pi_eq_max_iff_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 =
      GpRX L V + GmRX L V +
        (‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ / 2) ^ 2 *
          ((GpRX L V)⁻¹ + (GmRX L V)⁻¹) ↔
      ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, 1 ≤ ‖z‖)) := by
  rw [← noFlipProd_reframe, Gp_RX, Gm_RX]
  exact ExtremeMax.pi_eq_max_iff L (PathStructure.reframe L V) 0 (reframe_mem L V hV) hc

/-- **Corollary 5.3(ii), every extreme branch, for the paper's circuit.** -/
theorem extreme_pi_ge_any_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0)
    (hext : ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, 1 ≤ ‖z‖)))
    (hf : ∀ x : ℝ, |fRX L V x| < 1) :
    Real.exp ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fRX L V x ^ 2)) / 2) ≤
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  rw [← noFlipProd_reframe]
  simp only [fRX_eq] at hf ⊢
  exact ExtremeMax.extreme_pi_ge_any L (PathStructure.reframe L V) 0 (reframe_mem L V hV) hc hext hf

/-- **Corollary 5.3(ii), total flip, every extreme branch, for the paper's circuit** (`q_l = 1 − |⟨+|V_l|+⟩|²`). -/
theorem total_flip_any_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0)
    (hext : ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, ‖z‖ ≤ 1) ∨
        (∀ z ∈ (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots, 1 ≤ ‖z‖)))
    (hf : ∀ x : ℝ, |fRX L V x| < 1) :
    ∑ l : Fin L, Real.log (‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2)⁻¹ ≤
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fRX L V x ^ 2)) / 2) := by
  have h := ExtremeMax.total_flip_any L (PathStructure.reframe L V) 0 (reframe_mem L V hV) hc hext
    (fun x => by rw [← fRX_eq]; exact hf x)
  have e : ∀ l : Fin L, 1 - JensenBranch.flipProb L (PathStructure.reframe L V) l =
      ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
    intro l
    unfold JensenBranch.flipProb
    rw [sub_sub_cancel, reframe_middle L V _ (by simp) (by simp)]
  simp only [e] at h
  simp only [fRX_eq]
  exact h

/-- **Corollary 5.3(ii), last inequality, for the paper's circuit.** -/
theorem energy_le_moment_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (M : ℝ)
    (hM : ∀ x : ℝ, fRX L V x ^ 2 ≤ M) (hM1 : M < 1) :
    -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fRX L V x ^ 2)) / 2) ≤
      (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), fRX L V x ^ 2) / (1 - M) / 2 := by
  simp only [fRX_eq] at hM ⊢
  exact ExtremeMax.energy_le_moment L (PathStructure.reframe L V) 0 (reframe_mem L V hV) M hM hM1

/-! ## Proposition 5.5 -/

lemma cont_mul_right (A : ℝ → M2) (B : M2) (hA : ∀ i j, Continuous fun t => A t i j) (i j : Fin 2) :
    Continuous fun t => (A t * B) i j := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (hA i k).mul continuous_const

lemma cont_mul_left (A : ℝ → M2) (B : M2) (hA : ∀ i j, Continuous fun t => A t i j) (i j : Fin 2) :
    Continuous fun t => (B * A t) i j := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => continuous_const.mul (hA k j)

lemma reframe_cont (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j) :
    ∀ l i j, Continuous fun t => PathStructure.reframe L (γ t) l i j := by
  intro l i j
  unfold PathStructure.reframe
  split_ifs
  · exact cont_mul_right (fun t => γ t l) _ (hγ l) i j
  · exact cont_mul_left (fun t => γ t l) _ (hγ l) i j
  · exact cont_mul_right (fun t => PathStructure.Hm * γ t l) _ (cont_mul_left (fun t => γ t l) _ (hγ l)) i j

/-- **Proposition 5.5 for `a`, paper's circuit.** -/
theorem branch_count_a_RX (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (hU : ∀ t l, γ t l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∀ t (x : ℝ), -1 < fRX L (γ t) x) (t s : ℝ) :
    BranchCount.kIn (JensenCircuit.aPoly L (PathStructure.reframe L (γ t)) 0 0) =
      BranchCount.kIn (JensenCircuit.aPoly L (PathStructure.reframe L (γ s)) 0 0) :=
  BranchCount.branch_count_a L (fun t => PathStructure.reframe L (γ t)) (reframe_cont L γ hγ)
    (fun t => reframe_mem L (γ t) (hU t)) (fun t x => by rw [← fRX_eq]; exact hf t x) t s

/-- **Proposition 5.5 for `b`, paper's circuit.** -/
theorem branch_count_b_RX (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (hU : ∀ t l, γ t l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∀ t (x : ℝ), fRX L (γ t) x < 1) (t s : ℝ) :
    BranchCount.kIn (JensenCircuit.aPoly L (PathStructure.reframe L (γ t)) 0 1) =
      BranchCount.kIn (JensenCircuit.aPoly L (PathStructure.reframe L (γ s)) 0 1) :=
  BranchCount.branch_count_b L (fun t => PathStructure.reframe L (γ t)) (reframe_cont L γ hγ)
    (fun t => reframe_mem L (γ t) (hU t)) (fun t x => by rw [← fRX_eq]; exact hf t x) t s

/-! ## Proposition A.16, frequencies -/

lemma middle_ne (l : Fin (L + 1 + 1)) (h0 : 0 < l.val) (h1 : l.val < L + 1) : l ≠ 0 ∧ l ≠ Fin.last (L + 1) :=
  ⟨fun h => by rw [h] at h0; simp at h0, fun h => by rw [h] at h1; simp at h1⟩

/-- **Proposition A.16(i), frequencies, paper's circuit:** if every middle gate is diagonal in the encoding basis
(`H V_l H` diagonal), the paper's `f` has only the frequencies `0` and `±E` (its Fourier coefficients are these path sums,
`FrameLink.fRX_fourier`). -/
theorem coeff_eq_zero_diag_RX (hV : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 →
      NoFlipBook.IsDiag (PathStructure.Hm * V l * PathStructure.Hm)) (ω : ℤ)
    (hω : ω ≠ 0 ∧ ω ≠ ((L + 1 : ℕ) : ℤ) ∧ ω ≠ -((L + 1 : ℕ) : ℤ)) :
    PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ω = 0 := by
  apply NoFlipBook.coeff_eq_zero_diag
  · intro l h0 h1
    obtain ⟨hl0, hl1⟩ := middle_ne L l h0 h1
    simp only [PathStructure.reframe, if_neg hl1, if_neg hl0]
    exact hV l h0 h1
  · exact hω

/-- Perturbing a middle gate of the paper's circuit perturbs the same gate of the reframed circuit, conjugated by `H`. -/
lemma reframe_update (l : Fin (L + 1 + 1)) (hl0 : l ≠ 0) (hl1 : l ≠ Fin.last (L + 1)) (X : M2) :
    PathStructure.reframe L (Function.update V l X) =
      Function.update (PathStructure.reframe L V) l (PathStructure.Hm * X * PathStructure.Hm) := by
  funext m
  by_cases hm : m = l
  · subst hm
    simp only [PathStructure.reframe, if_neg hl1, if_neg hl0, Function.update_self]
  · simp only [PathStructure.reframe, Function.update_of_ne hm]

/-- **First order in a flip, paper's circuit:** perturbing middle gate `l` by `ε G'` changes the coefficients by
`ε·dcoeff + ε²·ddcoeff` of the reframed circuit with `G = H G' H`. -/
theorem coeff_expand_RX (l : Fin (L + 1 + 1)) (hl0 : l ≠ 0) (hl1 : l ≠ Fin.last (L + 1)) (G' : M2) (ω : ℤ) (ε : ℝ) :
    PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0
        (PathStructure.reframe L (Function.update V l (V l + (ε : ℂ) • G'))) ω =
      PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ω +
        (ε : ℂ) * NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) l (PathStructure.Hm * G' * PathStructure.Hm) ω +
        (ε : ℂ) ^ 2 * NoFlipBook.ddcoeff ![1, -1] 0 (PathStructure.reframe L V) l (PathStructure.Hm * G' * PathStructure.Hm) ω := by
  rw [reframe_update L V l hl0 hl1]
  have e : PathStructure.Hm * (V l + (ε : ℂ) • G') * PathStructure.Hm =
      PathStructure.reframe L V l + (ε : ℂ) • (PathStructure.Hm * G' * PathStructure.Hm) := by
    simp only [PathStructure.reframe, if_neg hl1, if_neg hl0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e]
  exact NoFlipBook.coeff_expand ![1, -1] 0 (PathStructure.reframe L V) l _ ω ε

/-- **Proposition A.16(ii), frequencies, paper's circuit:** at a no-flip point, a flip `G'` (off-diagonal in the encoding basis)
at middle gate `l` changes, to first order, only the frequencies `±l` and `±(E − l)`. -/
theorem dcoeff_eq_zero_RX (hV : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 →
      NoFlipBook.IsDiag (PathStructure.Hm * V l * PathStructure.Hm))
    (l : Fin (L + 1 + 1)) (h0 : 0 < l.val) (h1 : l.val < L + 1) (G' : M2)
    (hG : NoFlipBook.IsOff (PathStructure.Hm * G' * PathStructure.Hm)) (ω : ℤ)
    (hω : ω ≠ (l.val : ℤ) ∧ ω ≠ -(l.val : ℤ) ∧ ω ≠ ((L + 1 : ℕ) : ℤ) - l.val ∧ ω ≠ -(((L + 1 : ℕ) : ℤ) - l.val)) :
    NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) l (PathStructure.Hm * G' * PathStructure.Hm) ω = 0 := by
  apply NoFlipBook.dcoeff_eq_zero _ _ _ _ l h0 h1 _ hG ω hω
  intro m hm0 hm1
  obtain ⟨hl0, hl1⟩ := middle_ne L m hm0 hm1
  simp only [PathStructure.reframe, if_neg hl1, if_neg hl0]
  exact hV m hm0 hm1

/-! ## Every root choice is realised by a paper circuit -/

/-- **Realisation, paper's circuit:** any pair `(a', b')` of degree `≤ E` with the moduli of the paper circuit's `(a, b)` on the
unit circle is the pair of a unitary paper circuit with the same `f` (under the cited GQSP theorem). -/
theorem branch_realised_RX (hMW : GQSPHypMW) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a' b' : Polynomial ℂ)
    (ha' : a'.natDegree ≤ L + 1) (hb' : b'.natDegree ≤ L + 1)
    (hma : ∀ x : ℝ, ‖a'.eval (Complex.exp (x * Complex.I))‖ =
      ‖(JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).eval (Complex.exp (x * Complex.I))‖)
    (hmb : ∀ x : ℝ, ‖b'.eval (Complex.exp (x * Complex.I))‖ =
      ‖(JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).eval (Complex.exp (x * Complex.I))‖) :
    ∃ V' : Fin (L + 1 + 1) → M2, (∀ l, V' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      JensenCircuit.aPoly L (PathStructure.reframe L V') 0 0 = a' ∧
      JensenCircuit.aPoly L (PathStructure.reframe L V') 0 1 = b' ∧ ∀ x : ℝ, fRX L V' x = fRX L V x := by
  obtain ⟨W', hW', e0, e1, ef⟩ := Realise.branch_realised hMW L (PathStructure.reframe L V) (reframe_mem L V hV)
    a' b' ha' hb' hma hmb
  refine ⟨PathStructure.reframe L W', reframe_mem L W' hW', ?_, ?_, fun x => ?_⟩
  · rw [reframe_invol]; exact e0
  · rw [reframe_invol]; exact e1
  · rw [fRX_eq, fRX_eq, reframe_invol]; exact ef x

end FrameLink2

#print axioms FrameLink2.reframe_invol
#print axioms FrameLink2.end_gate_RX
#print axioms FrameLink2.pi_le_max_RX
#print axioms FrameLink2.pi_eq_max_iff_RX
#print axioms FrameLink2.extreme_pi_ge_any_RX
#print axioms FrameLink2.total_flip_any_RX
#print axioms FrameLink2.energy_le_moment_RX
#print axioms FrameLink2.branch_count_a_RX
#print axioms FrameLink2.branch_count_b_RX
#print axioms FrameLink2.coeff_eq_zero_diag_RX
#print axioms FrameLink2.coeff_expand_RX
#print axioms FrameLink2.dcoeff_eq_zero_RX
#print axioms FrameLink2.branch_realised_RX
