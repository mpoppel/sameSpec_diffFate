/-
RigidA11.lean — Lemma A.11 (the orbit has dimension E+2) for the paper's circuit (round 1, 20 Nov 2026; written by Claude).

Paper: "The differential of g ↦ g·W at the identity is injective unless both the input state W_0|0⟩ and the readout axis W_E†ZW_E lie
on the encoding axis." Here the differential is DΓ(0) of `RigidOrbit` (the orbit in chart coordinates), and
  * `InputOnAxis W`    W_0|0⟩ is an eigenvector of X;
  * `ReadoutOnAxis W`  W_E† Z W_E = ±X.
Proof as in the paper: per gate, p(W_l† T_l(v)) = 0 forces the Hermitian matrix H_l = v_{l+1} W_l†XW_l − v_l X (with Z at the ends) to
vanish; then the scalars are zero gate by gate, from gate 0 upwards when W_0†XW_0 ≠ ±Z, and from gate E downwards otherwise.
-/
import Mathlib
import PhaseLocking
import RigidChart
import RigidSmooth
import RigidGauge
import RigidOrbit

open Matrix RigidGauge RigidOrbit

noncomputable section

namespace RigidA11

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Algebra -/

lemma pauli0_sq : pauli 0 * pauli 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, pauli1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli2_sq : pauli 2 * pauli 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, pauli1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli0_tr : pauli 0 0 0 + pauli 0 1 1 = 0 := by simp [pauli, pauli1]
lemma pauli2_tr : pauli 2 0 0 + pauli 2 1 1 = 0 := by simp [pauli, pauli1]

lemma pauli0_ne : pauli 0 ≠ pauli 2 ∧ pauli 0 ≠ -pauli 2 := by
  constructor
  · intro h; have := congrFun (congrFun h 0) 0; simp [pauli, pauli1] at this
  · intro h; have := congrFun (congrFun h 0) 0; simp [pauli, pauli1] at this

/-- A Hermitian traceless matrix with `p(iH) = 0` is zero. -/
lemma pinv_I (H : M2) (hH : Hᴴ = H) (htr : H 0 0 + H 1 1 = 0) (h0 : RigidChart.pinv (Complex.I • H) = 0) : H = 0 := by
  have e00 := congrFun (congrFun hH 0) 0
  have e10 := congrFun (congrFun hH 1) 0
  simp only [Matrix.conjTranspose_apply] at e00 e10
  have i00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im e00; simp at this; linarith
  have r10 : (H 1 0).re = (H 0 1).re := by
    have := congrArg Complex.re e10; simp at this; linarith
  have i10 : (H 1 0).im = -(H 0 1).im := by
    have := congrArg Complex.im e10; simp at this; linarith
  have tr := congrArg Complex.re htr
  have ti := congrArg Complex.im htr
  simp at tr ti
  have k0 := congrFun h0 0
  have k1 := congrFun h0 1
  have k2 := congrFun h0 2
  simp [RigidChart.pinv, Matrix.smul_apply] at k0 k1 k2
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

lemma real_smul_zero {r : ℝ} {M : M2} (hM : M * M = 1) (h : (r : ℂ) • M = 0) : r = 0 := by
  rcases smul_eq_zero.mp h with h1 | h1
  · exact_mod_cast h1
  · exfalso; rw [h1, Matrix.zero_mul] at hM; exact zero_ne_one hM

/-- Two squares of the identity that are real multiples of each other are equal up to sign, or both scalars vanish. -/
lemma lin_dep {M P : M2} (hM : M * M = 1) (hP : P * P = 1) {a b : ℝ} (h : (a : ℂ) • M = (b : ℂ) • P)
    (hne : M ≠ P ∧ M ≠ -P) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨rfl, real_smul_zero hP ?_⟩
    rw [← h]; simp
  · exfalso
    have hM' : M = ((b / a : ℝ) : ℂ) • P := by
      have h2 := congrArg (fun N : M2 => ((a : ℂ)⁻¹) • N) h
      simp only [smul_smul] at h2
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha), one_smul] at h2
      rw [h2]; congr 1; push_cast; ring
    have hsq := hM
    rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP] at hsq
    have h00 := congrFun (congrFun hsq 0) 0
    simp at h00
    have hc : (b / a) * (b / a) = 1 := by exact_mod_cast h00
    rcases mul_self_eq_one_iff.mp hc with h1 | h1
    · exact hne.1 (by rw [hM', h1]; simp)
    · exact hne.2 (by rw [hM', h1]; simp)

lemma eq_of_add (r r' : ℝ) (M Q : M2) (h : (r : ℂ) • M + (r' : ℂ) • Q = 0) : (r : ℂ) • M = ((-r' : ℝ) : ℂ) • Q := by
  rw [Complex.ofReal_neg, neg_smul]; exact eq_neg_of_add_eq_zero_left h

/-! ## The per-gate equation -/

variable (L : ℕ)

lemma conj_herm (U P : M2) (hP : Pᴴ = P) : (star U * P * U)ᴴ = star U * P * U := by
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hP, Matrix.mul_assoc]

lemma conj_sq (U P : M2) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hP : P * P = 1) :
    (star U * P * U) * (star U * P * U) = 1 := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  calc (star U * P * U) * (star U * P * U) = star U * P * (U * star U) * P * U := by
        simp only [Matrix.mul_assoc]
    _ = star U * U := by rw [h1, Matrix.mul_one, Matrix.mul_assoc (star U) P P, hP, Matrix.mul_one]
    _ = 1 := h2

lemma conj_tr (U P : M2) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (htr : P 0 0 + P 1 1 = 0) :
    (star U * P * U) 0 0 + (star U * P * U) 1 1 = 0 := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have h := Matrix.trace_mul_cycle (star U) P U
  rw [h1, Matrix.one_mul] at h
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
  rw [h, htr]

lemma gate_eq (U P Q : M2) (r r' : ℝ) (hU : star U * U = 1) :
    star U * (((r : ℂ) • (Complex.I • P)) * U + U * ((r' : ℂ) • (Complex.I • Q))) =
      Complex.I • ((r : ℂ) • (star U * P * U) + (r' : ℂ) • Q) := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- **The per-gate equation.** If DΓ(0) v = 0 then `r W_l† P W_l + r' Q = 0` for the tangent of gate `l`. -/
lemma gate_H (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin (L + 2) → ℝ)
    (hv : fderiv ℝ (Gam L W) 0 v = 0) (i : Fin (L + 1) × Fin 1) (P Q : M2) (r r' : ℝ)
    (hB : BgD L v (i.1.val + 1) = (r : ℂ) • (Complex.I • P)) (hC : CgD L v i.1.val = (r' : ℂ) • (Complex.I • Q))
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPt : P 0 0 + P 1 1 = 0) (hQt : Q 0 0 + Q 1 1 = 0) :
    (r : ℂ) • (star (W i) * P * W i) + (r' : ℂ) • Q = 0 := by
  have hz : RigidChart.pinv (star (W i) * Tg L W v i) = 0 := by
    funext k
    have := congrFun hv (i.1, i.2, k)
    rw [Gam_fderiv] at this
    simpa using this
  have hU : star (W i) * W i = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hW i)).1
  unfold Tg at hz
  rw [hB, hC, gate_eq _ _ _ r r' hU] at hz
  refine pinv_I _ ?_ ?_ hz
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, conj_herm _ _ hP, hQ]
    simp
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := conj_tr (W i) P (hW i) hPt
    linear_combination (r : ℂ) * h1 + (r' : ℂ) * hQt

/-! ## Lemma A.11 -/

/-- Gate `min l E` as an index. -/
def gateN (l : ℕ) : Fin (L + 1) × Fin 1 := (⟨min l L, by omega⟩, 0)

lemma gateN_val (l : ℕ) (hl : l ≤ L) : (gateN L l).1.val = l := by simp [gateN, min_eq_left hl]

/-- `W_l† X W_l`. -/
def Aof (W : Gates L 1 (Fin 2)) (l : ℕ) : M2 := star (W (gateN L l)) * pauli 0 * W (gateN L l)

/-- `W_E† Z W_E`. -/
def ZLof (W : Gates L 1 (Fin 2)) : M2 := star (W (gateN L L)) * pauli 2 * W (gateN L L)

/-- `W_0|0⟩` lies on the encoding axis. -/
def InputOnAxis (W : Gates L 1 (Fin 2)) : Prop :=
  ∃ c : ℂ, pauli 0 *ᵥ (W (0, 0) *ᵥ ![1, 0]) = c • (W (0, 0) *ᵥ ![1, 0])

/-- The readout axis `W_E† Z W_E` lies on the encoding axis. -/
def ReadoutOnAxis (W : Gates L 1 (Fin 2)) : Prop :=
  star (W (Fin.last L, 0)) * pauli 2 * W (Fin.last L, 0) = pauli 0 ∨
    star (W (Fin.last L, 0)) * pauli 2 * W (Fin.last L, 0) = -pauli 0

lemma input_of (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h : star (W (0, 0)) * pauli 0 * W (0, 0) = pauli 2 ∨ star (W (0, 0)) * pauli 0 * W (0, 0) = -pauli 2) :
    InputOnAxis L W := by
  have h1 : W (0, 0) * star (W (0, 0)) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hW _)).1
  have hX : pauli 0 * W (0, 0) = W (0, 0) * (star (W (0, 0)) * pauli 0 * W (0, 0)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hZ : pauli 2 *ᵥ ![(1 : ℂ), 0] = ![1, 0] := by
    ext k; fin_cases k <;> simp [pauli, pauli1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases h with h | h
  · refine ⟨1, ?_⟩
    rw [Matrix.mulVec_mulVec, hX, h, ← Matrix.mulVec_mulVec, hZ, one_smul]
  · refine ⟨-1, ?_⟩
    rw [Matrix.mulVec_mulVec, hX, h, Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hZ, neg_one_smul]

/-- **Lemma A.11.** For `E ≥ 1` and gates in SU(2), DΓ(0) is injective unless both the input state and the readout axis lie on the
encoding axis. -/
theorem orbit_inj (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hL : 0 < L)
    (hax : ¬ (InputOnAxis L W ∧ ReadoutOnAxis L W)) : Function.Injective (fderiv ℝ (Gam L W) 0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun k => sN L v k := ⟨_, rfl⟩
  have hX : (pauli 0)ᴴ = pauli 0 := pauli_herm 0
  have hZ : (pauli 2)ᴴ = pauli 2 := pauli_herm 2
  have hA : ∀ l, Aof L W l * Aof L W l = 1 := fun l => conj_sq _ _ (hW _) pauli0_sq
  have hZL : ZLof L W * ZLof L W = 1 := conj_sq _ _ (hW _) pauli2_sq
  have hL1 : 1 ≤ L := hL
  -- gate 0
  have e0 : (w 1 : ℂ) • Aof L W 0 + (w 0 : ℂ) • pauli 2 = 0 := by
    refine gate_H L W hW v hv (gateN L 0) (pauli 0) (pauli 2) (w 1) (w 0) ?_ ?_ hX hZ pauli0_tr pauli2_tr
    · rw [gateN_val L 0 (by omega)]; simp [BgD, hL1, hw]
    · rw [gateN_val L 0 (by omega)]; simp [CgD, hw]
  -- middle gates
  have emid : ∀ l, 1 ≤ l → l < L → (w (l + 1) : ℂ) • Aof L W l + ((-w l : ℝ) : ℂ) • pauli 0 = 0 := by
    intro l h1 h2
    refine gate_H L W hW v hv (gateN L l) (pauli 0) (pauli 0) (w (l + 1)) (-w l) ?_ ?_ hX hX pauli0_tr pauli0_tr
    · rw [gateN_val L l (by omega)]; simp [BgD, show l + 1 ≤ L by omega, hw]
    · rw [gateN_val L l (by omega)]; simp [CgD, show l ≠ 0 by omega, hw]
  -- last gate
  have eL : (w (L + 1) : ℂ) • ZLof L W + ((-w L : ℝ) : ℂ) • pauli 0 = 0 := by
    refine gate_H L W hW v hv (gateN L L) (pauli 2) (pauli 0) (w (L + 1)) (-w L) ?_ ?_ hZ hX pauli2_tr pauli0_tr
    · rw [gateN_val L L le_rfl]; simp [BgD, hw]
    · rw [gateN_val L L le_rfl]; simp [CgD, show L ≠ 0 by omega, hw]
  have hall : ∀ k, k ≤ L + 1 → w k = 0 := by
    by_cases hA0 : Aof L W 0 ≠ pauli 2 ∧ Aof L W 0 ≠ -pauli 2
    · -- upwards from gate 0
      obtain ⟨h1, h0⟩ := lin_dep (hA 0) pauli2_sq (eq_of_add _ _ _ _ e0) hA0
      have h0' : w 0 = 0 := by linarith
      have up : ∀ l, 1 ≤ l → l ≤ L → w l = 0 := by
        intro l
        induction l with
        | zero => intro h; omega
        | succ m ih =>
          intro _ hl2
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm; exact h1
          · have hwm := ih hm (by omega)
            have e := emid m hm (by omega)
            rw [hwm, neg_zero, Complex.ofReal_zero, zero_smul, add_zero] at e
            exact real_smul_zero (hA m) e
      intro k hk
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · rw [hk0]; exact h0'
      · rcases Nat.lt_or_ge k (L + 1) with hk1 | hk1
        · exact up k hk0 (by omega)
        · rw [show k = L + 1 by omega]
          have e := eL
          rw [up L hL1 le_rfl, neg_zero, Complex.ofReal_zero, zero_smul, add_zero] at e
          exact real_smul_zero hZL e
    · -- downwards from gate E
      have hg0 : gateN L 0 = (0, 0) := Prod.ext (Fin.ext (by simp [gateN])) rfl
      have hgL : gateN L L = (Fin.last L, 0) := Prod.ext (Fin.ext (by simp [gateN])) rfl
      have hin : InputOnAxis L W := by
        apply input_of L W hW
        push_neg at hA0
        by_cases hc : Aof L W 0 = pauli 2
        · left; have h' := hc; simp only [Aof, hg0] at h'; exact h'
        · right; have h' := hA0 hc; simp only [Aof, hg0] at h'; exact h'
      have hro : ¬ ReadoutOnAxis L W := fun h => hax ⟨hin, h⟩
      have hZne : ZLof L W ≠ pauli 0 ∧ ZLof L W ≠ -pauli 0 := by
        unfold ReadoutOnAxis at hro
        push_neg at hro
        simp only [ZLof, hgL]
        exact hro
      obtain ⟨hLa, hLb⟩ := lin_dep hZL pauli0_sq (eq_of_add _ _ _ _ eL) hZne
      have hL0' : w L = 0 := by linarith
      have down : ∀ m, m < L → w (L - m) = 0 := by
        intro m
        induction m with
        | zero => intro _; simpa using hL0'
        | succ m ih =>
          intro hm
          have hw1 := ih (by omega)
          have e := emid (L - (m + 1)) (by omega) (by omega)
          rw [show L - (m + 1) + 1 = L - m by omega, hw1, Complex.ofReal_zero, zero_smul, zero_add] at e
          have := real_smul_zero pauli0_sq e
          linarith
      have hw1 : w 1 = 0 := by
        have := down (L - 1) (by omega)
        rwa [show L - (L - 1) = 1 by omega] at this
      have hw0 : w 0 = 0 := by
        have e := e0
        rw [hw1, Complex.ofReal_zero, zero_smul, zero_add] at e
        exact real_smul_zero pauli2_sq e
      intro k hk
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · rw [hk0]; exact hw0
      · rcases Nat.lt_or_ge k (L + 1) with hk1 | hk1
        · have := down (L - k) (by omega)
          rwa [show L - (L - k) = k by omega] at this
        · rw [show k = L + 1 by omega]; exact hLa
  funext j
  have := hall j.val (by omega)
  rw [hw] at this
  simp only [sN, dif_pos j.isLt] at this
  simpa using this

end RigidA11
