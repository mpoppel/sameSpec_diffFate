/-
NoFlipA16.lean — Proposition A.16 (no-flip point) for the paper's circuit, at the level of the rows of J (round 1, 23 Nov 2026;
written by Claude). Builds on `NoFlipJ.gateJ_eq_dcoeff` (column j = (l, P) of J is `realRep` of the first-order path sums).

Setting: the paper's circuit with unitary gates V_0..V_E (E = L + 1), every middle gate diagonal in the encoding basis
(`NoFlip`: H V_l H diagonal). Row r of J belongs to the frequency (r + 1)/2 (`freqR`; row 0 is c_0, rows 2k−1, 2k are Re c_k, Im c_k).

  (i)   `part_i`      f has only the frequencies 0 and ±E, and |c_E| = ½ sin α sin β, with sin α = 2|ψ_0||ψ_1| for the input column
                      ψ of the first gate and sin β = 2|M_00||M_01| for the readout row of the last gate (both in the encoding frame);
  (ii)  `J_flip`      a flip (Pauli Y or Z) at middle gate l moves only the rows of the frequencies l and E − l;
        `J_phase`     a phase change (Pauli X) at a middle gate moves only the rows of c_E (in particular not c_0);
        `J_end`       an end gate moves only the rows of c_0 and c_E;
        `top_orth`    hence each top row of J is orthogonal to every row of c_1, …, c_{E−1};
  (iii) `part_iii`    with cos α = |ψ_0|² − |ψ_1|², cos β = |M_00|² − |M_01|², c_lo = sin β |cos α| and c_hi = sin α |cos β|:
                      4|c_E|² + c_lo² = sin² β and 4|c_E|² + c_hi² = sin² α.
-/
import Mathlib
import PhaseLocking
import PathStructure
import PathExpansion
import InitBridge
import TopCoef
import EndGateCircuit
import NoFlipBook
import FrameLink
import FrameLink2
import SinglePath
import NoFlipJ

open Matrix Finset NoFlipBook

noncomputable section

namespace NoFlipA16

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Rows and frequencies -/

/-- The frequency of row `r` of `J` (`realRep` layout). -/
def freqR {L : ℕ} (r : Fin (2 * L + 1)) : ℕ := ((r : ℕ) + 1) / 2

lemma realRep_eq_zero (L : ℕ) (c : ℤ → ℂ) (r : Fin (2 * L + 1)) (h : c ((freqR r : ℕ) : ℤ) = 0) :
    realRep L c r = 0 := by
  unfold freqR at h
  unfold realRep
  split_ifs with h0 h1
  · have e : ((r : ℕ) + 1) / 2 = 0 := by omega
    rw [e, Nat.cast_zero] at h
    rw [h, Complex.zero_re]
  · rw [h, Complex.zero_re]
  · have e : ((r : ℕ) + 1) / 2 = (r : ℕ) / 2 := by omega
    rw [e] at h
    rw [h, Complex.zero_im]

/-! ## First-order path sums at a no-flip point -/

section paths

variable {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2)

/-- If the circuit and the perturbed circuit both have diagonal middle gates, the first-order part lives on `0, ±L`. -/
theorem dcoeff_two_diag (hD : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → NoFlipBook.IsDiag (W l)) (l0 : Fin (L + 1)) (G : M2)
    (hD' : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → NoFlipBook.IsDiag (Function.update W l0 G l)) (ω : ℤ)
    (hω : ω ≠ 0 ∧ ω ≠ (L : ℤ) ∧ ω ≠ -(L : ℤ)) :
    dcoeff z s0 W l0 G ω = 0 := by
  unfold dcoeff
  refine sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => ?_
  split_ifs with hA
  · have h3 := hA.2.2.2
    have t1 : starRingEnd ℂ (PathStructure.amp W τ) * PathStructure.amp (Function.update W l0 G) σ = 0 := by
      by_cases hτ : PathStructure.amp W τ = 0
      · simp [hτ]
      by_cases hσ : PathStructure.amp (Function.update W l0 G) σ = 0
      · simp [hσ]
      exfalso
      rcases zeros_of_amp_diag W hD τ hτ with a | a <;>
        rcases zeros_of_amp_diag _ hD' σ hσ with b | b <;>
        rw [a, b] at h3 <;> push_cast at h3 <;> omega
    have t2 : starRingEnd ℂ (PathStructure.amp (Function.update W l0 G) τ) * PathStructure.amp W σ = 0 := by
      by_cases hσ : PathStructure.amp W σ = 0
      · simp [hσ]
      by_cases hτ : PathStructure.amp (Function.update W l0 G) τ = 0
      · simp [hτ]
      exfalso
      rcases zeros_of_amp_diag _ hD' τ hτ with a | a <;>
        rcases zeros_of_amp_diag W hD σ hσ with b | b <;>
        rw [a, b] at h3 <;> push_cast at h3 <;> omega
    rw [t1, t2, add_zero, mul_zero]
  · rfl

/-- Multiplying gate `l0` by `diag(d)` on the right multiplies every path amplitude by `d` at the path's label before the gate. -/
lemma amp_update_diag (l0 : Fin (L + 1)) (d : Fin 2 → ℂ) (π : PathStructure.Path (Fin 2) L) :
    PathStructure.amp (Function.update W l0 (W l0 * diagonal d)) π = d (π l0.castSucc) * PathStructure.amp W π := by
  unfold PathStructure.amp
  have hr : ∏ l ∈ univ.erase l0, Function.update W l0 (W l0 * diagonal d) l (π l.succ) (π l.castSucc) =
      ∏ l ∈ univ.erase l0, W l (π l.succ) (π l.castSucc) :=
    Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  rw [← Finset.mul_prod_erase univ _ (mem_univ l0), ← Finset.mul_prod_erase univ _ (mem_univ l0), hr]
  simp only [Function.update_self, Matrix.mul_diagonal]
  ring

/-- The count of label-0 interior points of a path with one interior label. -/
lemma zeros_of_const (hL : 0 < L) (π : PathStructure.Path (Fin 2) L)
    (hc : ∀ k : Fin L, π (PathStructure.interior k) = π (PathStructure.interior ⟨0, hL⟩)) :
    (PathStructure.zeros (id : Fin 2 → Fin 2) π : ℤ) = if π (PathStructure.interior ⟨0, hL⟩) = 0 then (L : ℤ) else 0 := by
  split_ifs with hb
  · unfold PathStructure.zeros
    rw [Finset.filter_true_of_mem (fun k _ => by simp [hc k, hb])]
    simp
  · unfold PathStructure.zeros
    rw [Finset.filter_false_of_mem (fun k _ => by simp [hc k, hb])]
    simp

/-- **A phase change at a middle gate** (`W_{l0} → W_{l0} diag(d)` with `d + d̄ = 0`) moves no coefficient but `c_{±L}`;
in particular not `c_0`. -/
theorem dcoeff_phase (hD : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → NoFlipBook.IsDiag (W l)) (hL : 0 < L)
    (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L) (d : Fin 2 → ℂ) (hd : ∀ a, d a + starRingEnd ℂ (d a) = 0)
    (ω : ℤ) (hω : ω ≠ (L : ℤ) ∧ ω ≠ -(L : ℤ)) :
    dcoeff z s0 W l0 (W l0 * diagonal d) ω = 0 := by
  have hlab : ∀ π : PathStructure.Path (Fin 2) L, PathStructure.amp W π ≠ 0 →
      π l0.castSucc = π (PathStructure.interior ⟨0, hL⟩) := by
    intro π hπ
    have hc := interior_const W hD π hπ hL
    have e : (l0.castSucc : Fin (L + 2)) = PathStructure.interior ⟨l0.val - 1, by omega⟩ := by
      ext
      simp only [Fin.val_castSucc, PathStructure.interior_val]
      omega
    rw [e]
    exact hc _
  unfold dcoeff
  refine sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => ?_
  split_ifs with hA
  · rw [amp_update_diag, amp_update_diag]
    by_cases hτ : PathStructure.amp W τ = 0
    · simp [hτ]
    by_cases hσ : PathStructure.amp W σ = 0
    · simp [hσ]
    have h3 := hA.2.2.2
    rw [zeros_of_const hL τ (interior_const W hD τ hτ hL), zeros_of_const hL σ (interior_const W hD σ hσ hL)] at h3
    have hl : τ l0.castSucc = σ l0.castSucc := by
      rw [hlab τ hτ, hlab σ hσ]
      by_cases ha : τ (PathStructure.interior ⟨0, hL⟩) = 0 <;> by_cases hb : σ (PathStructure.interior ⟨0, hL⟩) = 0
      · rw [ha, hb]
      · rw [if_pos ha, if_neg hb] at h3
        exact absurd (by omega) hω.1
      · rw [if_neg ha, if_pos hb] at h3
        exact absurd (by omega) hω.2
      · apply Fin.ext
        have e1 := (τ (PathStructure.interior ⟨0, hL⟩)).isLt
        have e2 := (σ (PathStructure.interior ⟨0, hL⟩)).isLt
        have e3 : (τ (PathStructure.interior ⟨0, hL⟩)).val ≠ 0 := fun h => ha (Fin.ext h)
        have e4 : (σ (PathStructure.interior ⟨0, hL⟩)).val ≠ 0 := fun h => hb (Fin.ext h)
        omega
    rw [hl, map_mul]
    linear_combination (z (σ (Fin.last (L + 1))) * starRingEnd ℂ (PathStructure.amp W τ) * PathStructure.amp W σ) *
      hd (σ l0.castSucc)
  · rfl

end paths

/-! ## Pauli matrices in the encoding frame -/

lemma Hm_def : PathStructure.Hm = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1] := rfl

lemma HXH : PathStructure.Hm * pauli 0 * PathStructure.Hm = !![(1 : ℂ), 0; 0, -1] := by
  have hs := InitBridge.inv_sqrt_two_sq
  rw [Hm_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, pauli1] <;> ring

lemma HYH : PathStructure.Hm * pauli 1 * PathStructure.Hm = !![(0 : ℂ), Complex.I; -Complex.I, 0] := by
  have hs := InitBridge.inv_sqrt_two_sq
  rw [Hm_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, pauli1] <;> ring

lemma HZH' : PathStructure.Hm * pauli 2 * PathStructure.Hm = !![(0 : ℂ), 1; 1, 0] := by
  have hs := InitBridge.inv_sqrt_two_sq
  rw [Hm_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, pauli1] <;> ring

/-- `H (V iP) H = (H V H)(i H P H)`. -/
lemma frame_mid (V P : M2) :
    PathStructure.Hm * (V * (Complex.I • P)) * PathStructure.Hm =
      (PathStructure.Hm * V * PathStructure.Hm) * (Complex.I • (PathStructure.Hm * P * PathStructure.Hm)) := by
  calc PathStructure.Hm * (V * (Complex.I • P)) * PathStructure.Hm =
        Complex.I • (PathStructure.Hm * V * P * PathStructure.Hm) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = Complex.I • (PathStructure.Hm * V * (PathStructure.Hm * PathStructure.Hm) * P * PathStructure.Hm) := by
        rw [FrameLink2.Hm_sq, Matrix.mul_one]
    _ = (PathStructure.Hm * V * PathStructure.Hm) * (Complex.I • (PathStructure.Hm * P * PathStructure.Hm)) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]

lemma isOff_mul (D K : M2) (hD : NoFlipBook.IsDiag D) (hK : NoFlipBook.IsOff K) (c : ℂ) : NoFlipBook.IsOff (D * (c • K)) := by
  unfold NoFlipBook.IsDiag at hD
  unfold NoFlipBook.IsOff at hK ⊢
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hD.1, hD.2, hK.1, hK.2]

/-! ## The paper's circuit at a no-flip point -/

section circuit

variable (L : ℕ) (V : Fin (L + 1 + 1) → M2)

/-- Every middle gate is diagonal in the encoding basis. -/
def NoFlip : Prop := ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → NoFlipBook.IsDiag (PathStructure.Hm * V l * PathStructure.Hm)

lemma W_diag (hNF : NoFlip L V) :
    ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → NoFlipBook.IsDiag (PathStructure.reframe L V l) := by
  intro l h0 h1
  obtain ⟨hl0, hl1⟩ := FrameLink2.middle_ne L l h0 h1
  simp only [PathStructure.reframe, if_neg hl1, if_neg hl0]
  exact hNF l h0 h1

lemma fr_mid (l : Fin (L + 1 + 1)) (hl0 : l ≠ 0) (hl1 : l ≠ Fin.last (L + 1)) (X : M2) :
    NoFlipJ.fr L l X = PathStructure.Hm * X * PathStructure.Hm := by
  unfold NoFlipJ.fr; rw [if_neg hl1, if_neg hl0]

lemma reframe_mid (l : Fin (L + 1 + 1)) (hl0 : l ≠ 0) (hl1 : l ≠ Fin.last (L + 1)) :
    PathStructure.reframe L V l = PathStructure.Hm * V l * PathStructure.Hm := by
  simp only [PathStructure.reframe, if_neg hl1, if_neg hl0]

/-- **(ii) A flip at middle gate l** (Pauli Y or Z) moves only the rows of the frequencies `l` and `E − l`. -/
theorem J_flip (hNF : NoFlip L V) (j : SIdx (L + 1) 1) (hj0 : 0 < j.1.val) (hj1 : j.1.val < L + 1) (hp : j.2.2 ≠ 0)
    (r : Fin (2 * (L + 1) + 1)) (hr : freqR r ≠ j.1.val ∧ freqR r ≠ L + 1 - j.1.val) :
    gateJ (L + 1) 1 (fun i => V i.1) r j = 0 := by
  obtain ⟨hl0, hl1⟩ := FrameLink2.middle_ne L j.1 hj0 hj1
  rw [NoFlipJ.gateJ_eq_dcoeff]
  apply realRep_eq_zero
  rw [fr_mid L j.1 hl0 hl1, frame_mid, ← reframe_mid L V j.1 hl0 hl1]
  have hoff : NoFlipBook.IsOff (PathStructure.Hm * pauli j.2.2 * PathStructure.Hm) := by
    obtain ⟨l, t, p⟩ := j
    fin_cases p
    · exact absurd rfl hp
    · show NoFlipBook.IsOff (PathStructure.Hm * pauli 1 * PathStructure.Hm)
      rw [HYH]; unfold NoFlipBook.IsOff; simp
    · show NoFlipBook.IsOff (PathStructure.Hm * pauli 2 * PathStructure.Hm)
      rw [HZH']; unfold NoFlipBook.IsOff; simp
  apply dcoeff_eq_zero _ _ _ (W_diag L V hNF) j.1 hj0 hj1 _
    (isOff_mul _ _ (W_diag L V hNF j.1 hj0 hj1) hoff Complex.I)
  have := hr.1; have := hr.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

lemma diag_IX : Complex.I • !![(1 : ℂ), 0; 0, -1] = diagonal ![Complex.I, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **(ii) A phase change at a middle gate** (Pauli X) moves only the rows of `c_E`, not those of `c_0`. -/
theorem J_phase (hNF : NoFlip L V) (j : SIdx (L + 1) 1) (hj0 : 0 < j.1.val) (hj1 : j.1.val < L + 1) (hp : j.2.2 = 0)
    (r : Fin (2 * (L + 1) + 1)) (hr : freqR r ≠ L + 1) :
    gateJ (L + 1) 1 (fun i => V i.1) r j = 0 := by
  obtain ⟨hl0, hl1⟩ := FrameLink2.middle_ne L j.1 hj0 hj1
  rw [NoFlipJ.gateJ_eq_dcoeff]
  apply realRep_eq_zero
  rw [fr_mid L j.1 hl0 hl1, frame_mid, ← reframe_mid L V j.1 hl0 hl1, hp, HXH, diag_IX]
  apply dcoeff_phase _ _ _ (W_diag L V hNF) (by omega) j.1 hj0 hj1
  · intro a
    fin_cases a <;> simp [Complex.conj_I]
  · constructor <;> omega

/-- **(ii) An end gate** moves only the rows of `c_0` and `c_E`. -/
theorem J_end (hNF : NoFlip L V) (j : SIdx (L + 1) 1) (hj : j.1 = 0 ∨ j.1 = Fin.last (L + 1))
    (r : Fin (2 * (L + 1) + 1)) (hr1 : 1 ≤ freqR r) (hr2 : freqR r ≤ L) :
    gateJ (L + 1) 1 (fun i => V i.1) r j = 0 := by
  rw [NoFlipJ.gateJ_eq_dcoeff]
  apply realRep_eq_zero
  apply dcoeff_two_diag _ _ _ (W_diag L V hNF)
  · intro l h0 h1
    have hne : l ≠ j.1 := by
      rcases hj with h | h <;> rw [h] <;> intro e <;> rw [e] at h0 h1 <;> simp at h0 h1
    rw [Function.update_of_ne hne]
    exact W_diag L V hNF l h0 h1
  · refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **(ii) The top rows of J are orthogonal to the rows of `c_1, …, c_{E−1}`.** -/
theorem top_orth (hNF : NoFlip L V) (t r : Fin (2 * (L + 1) + 1)) (ht : freqR t = L + 1) (hr1 : 1 ≤ freqR r)
    (hr2 : freqR r ≤ L) :
    ∑ j, gateJ (L + 1) 1 (fun i => V i.1) t j * gateJ (L + 1) 1 (fun i => V i.1) r j = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hend : j.1 = 0 ∨ j.1 = Fin.last (L + 1)
  · rw [J_end L V hNF j hend r hr1 hr2, mul_zero]
  · push_neg at hend
    have hj0 : 0 < j.1.val := by
      rcases Nat.eq_zero_or_pos j.1.val with h | h
      · exact absurd (Fin.ext h) hend.1
      · exact h
    have hj1 : j.1.val < L + 1 := by
      have := j.1.isLt
      rcases Nat.lt_or_ge j.1.val (L + 1) with h | h
      · exact h
      · exact absurd (Fin.ext (by simp; omega)) hend.2
    by_cases hp : j.2.2 = 0
    · rw [J_phase L V hNF j hj0 hj1 hp r (by omega), mul_zero]
    · rw [J_flip L V hNF j hj0 hj1 hp t (by omega), zero_mul]

/-! ## (i) and (iii) -/

/-- **(i)** f has only the frequencies `0` and `±E`, and `|c_E| = ½ sin α sin β`, `sin α = 2|ψ_0||ψ_1|` (input column of the
first gate), `sin β = 2|M_00||M_01|` (readout row of the last gate), both in the encoding frame. -/
theorem part_i (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hNF : NoFlip L V) :
    (∀ ω : ℤ, ω ≠ 0 ∧ ω ≠ ((L + 1 : ℕ) : ℤ) ∧ ω ≠ -((L + 1 : ℕ) : ℤ) →
      PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ω = 0) ∧
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ =
      (2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) *
        (2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) / 2 := by
  have hWu := FrameLink.reframe_mem L V hV
  refine ⟨fun ω hω => FrameLink2.coeff_eq_zero_diag_RX L V hNF ω hω, ?_⟩
  rw [SinglePath.top_split, norm_mul, norm_mul, norm_prod]
  have hmid : ∀ l ∈ InitBridge.middle L,
      ‖PathStructure.phiS (L + 1) ![1, -1] l (PathStructure.reframe L V l)‖ = 1 := by
    intro l hl
    have hl' : l ≠ 0 ∧ l ≠ Fin.last (L + 1) := by simpa [InitBridge.middle] using hl
    have h0 : 0 < l.val := by
      rcases Nat.eq_zero_or_pos l.val with h | h
      · exact absurd (Fin.ext h) hl'.1
      · exact h
    have h1 : l.val < L + 1 := by
      have := l.isLt
      rcases Nat.lt_or_ge l.val (L + 1) with h | h
      · exact h
      · exact absurd (Fin.ext (by simp; omega)) hl'.2
    have hd := W_diag L V hNF l h0 h1
    unfold PathStructure.phiS
    rw [if_neg hl'.2, if_neg hl'.1, InitBridge.unitary_corner_norm _ (hWu l), Complex.normSq_eq_norm_sq]
    have hc := PathExpansion.col_norm_sq _ (hWu l) 0
    rw [Fin.sum_univ_two, hd.2, norm_zero] at hc
    have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  rw [Finset.prod_congr rfl hmid, Finset.prod_const_one, mul_one]
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  set M0 := PathStructure.reframe L V 0 with hM0
  set M := PathStructure.reframe L V (Fin.last (L + 1)) with hM
  have hc0 : ‖(starRingEnd ℂ) (M0 0 0)‖ = ‖M0 0 0‖ := by simp
  have hcM : ‖(starRingEnd ℂ) (M 0 0)‖ = ‖M 0 0‖ := by simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hφ0 : ‖PathStructure.phiS (L + 1) ![1, -1] 0 M0‖ = ‖M0 0 0‖ * ‖M0 1 0‖ := by
    unfold PathStructure.phiS
    rw [if_neg h0L, if_pos rfl, norm_mul, hc0]
  have horth : (starRingEnd ℂ) (M 0 0) * M 0 1 + (starRingEnd ℂ) (M 1 0) * M 1 1 = 0 := by
    have h : (star M * M) 0 1 = 0 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp (hWu (Fin.last (L + 1)))]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply] at h
    exact h
  have hφE : ‖PathStructure.phiS (L + 1) ![1, -1] (Fin.last (L + 1)) M‖ = 2 * ‖M 0 0‖ * ‖M 0 1‖ := by
    unfold PathStructure.phiS
    rw [if_pos rfl, Fin.sum_univ_two]
    have e : (![1, -1] : Fin 2 → ℂ) 0 * (starRingEnd ℂ) (M 0 0) * M 0 1 +
        (![1, -1] : Fin 2 → ℂ) 1 * (starRingEnd ℂ) (M 1 0) * M 1 1 = 2 * ((starRingEnd ℂ) (M 0 0) * M 0 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -horth
    rw [e, norm_mul, norm_mul, hcM, h2]
    ring
  rw [hφ0, hφE]
  ring

lemma tradeoff (x y u v cE : ℝ) (hc : x ^ 2 + y ^ 2 = 1) (hr : u ^ 2 + v ^ 2 = 1)
    (hcE : cE = (2 * x * y) * (2 * u * v) / 2) :
    4 * cE ^ 2 + ((2 * u * v) * |x ^ 2 - y ^ 2|) ^ 2 = (2 * u * v) ^ 2 ∧
      4 * cE ^ 2 + ((2 * x * y) * |u ^ 2 - v ^ 2|) ^ 2 = (2 * x * y) ^ 2 := by
  have bα := EndGateCircuit.bloch_sin_cos hc
  have bβ := EndGateCircuit.bloch_sin_cos hr
  have e1 := sq_abs (x ^ 2 - y ^ 2)
  have e2 := sq_abs (u ^ 2 - v ^ 2)
  subst hcE
  constructor
  · linear_combination (2 * u * v) ^ 2 * bα + (2 * u * v) ^ 2 * e1
  · linear_combination (2 * x * y) ^ 2 * bβ + (2 * x * y) ^ 2 * e2

/-- **(iii)** With `sin α = 2|ψ_0||ψ_1|`, `cos α = |ψ_0|² − |ψ_1|²` (input column of the first gate), `sin β = 2|M_00||M_01|`,
`cos β = |M_00|² − |M_01|²` (readout row of the last gate), `c_lo = sin β |cos α|` and `c_hi = sin α |cos β|`:
`4|c_E|² + c_lo² = sin² β` and `4|c_E|² + c_hi² = sin² α`. -/
theorem part_iii (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hNF : NoFlip L V) :
    4 * ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ ^ 2 +
        ((2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) *
          |‖PathStructure.reframe L V 0 0 0‖ ^ 2 - ‖PathStructure.reframe L V 0 1 0‖ ^ 2|) ^ 2 =
      (2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) ^ 2 ∧
    4 * ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ ^ 2 +
        ((2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) *
          |‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ ^ 2 - ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖ ^ 2|) ^ 2 =
      (2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) ^ 2 := by
  have hWu := FrameLink.reframe_mem L V hV
  have hcol := PathExpansion.col_norm_sq _ (hWu 0) 0
  have hrow := EndGateCircuit.row_norm_sq _ (hWu (Fin.last (L + 1))) 0
  simp only [Fin.sum_univ_two] at hcol hrow
  exact tradeoff _ _ _ _ _ hcol hrow (part_i L V hV hNF).2

end circuit

end NoFlipA16

#print axioms NoFlipA16.dcoeff_two_diag
#print axioms NoFlipA16.dcoeff_phase
#print axioms NoFlipA16.J_flip
#print axioms NoFlipA16.J_phase
#print axioms NoFlipA16.J_end
#print axioms NoFlipA16.top_orth
#print axioms NoFlipA16.part_i
#print axioms NoFlipA16.part_iii
