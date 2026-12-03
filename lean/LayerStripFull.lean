/-
LayerStripFull.lean — Lemma A.15 (realisations of a branch) as stated in the paper (round 1, 20 Nov 2026; written by Claude
without a compiler). Builds on `LayerStrip.strip` (compiled 20 Nov 2026).

  * `extreme_ne`, `nonDeg_of_keep`   if every middle gate keeps with non-zero amplitude (q_l < 1), every depth keeps an all-0 or an
                                     all-1 path, i.e. `LayerStrip.NonDeg` holds (the input column of W_0 is a unit vector);
  * `eq_unit_mul`                    two non-zero polynomials with the same roots and the same modulus on the unit circle differ by a
                                     unit factor (their Mahler measures agree, so their leading coefficients have the same modulus);
  * `realisations_of_branch`         **Lemma A.15.** Two unitary circuits with the same function f, the same root choices for a and b
                                     (same root multisets) and q_l < 1 for the middle gates of the first: after a readout rotation
                                     diag(ū_a, ū_b) of the second circuit's last gate, the two are related by the gauge torus
                                     (`LayerStrip.Related`).
-/
import Mathlib
import PathStructure
import PathExpansion
import JensenCircuit
import JensenBranch
import LayerStrip

open Finset Matrix PathStructure PathExpansion Polynomial JensenCircuit

noncomputable section

namespace LayerStripFull

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Non-degeneracy from q_l < 1 -/

/-- If the gates after the first keep with non-zero amplitude, an all-1 or an all-0 path survives. -/
lemma extreme_ne (s0 : Fin 2) (K : ℕ) (V : Fin (K + 1) → M2) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hk : ∀ l : Fin (K + 1), 0 < l.val → V l 0 0 ≠ 0) :
    stateCoeff V s0 1 0 ≠ 0 ∨ stateCoeff V s0 0 K ≠ 0 := by
  have hcol := col_norm_sq _ (hV 0) s0
  simp only [Fin.sum_univ_two] at hcol
  cases K with
  | zero =>
    rw [LayerStrip.stateCoeff_depth0, LayerStrip.stateCoeff_depth0]
    by_contra hc
    push_neg at hc
    rw [hc.1, hc.2] at hcol
    simp at hcol
  | succ K =>
    rw [stateCoeff_zero, stateCoeff_last, amp_constPath, amp_constPath]
    have hd : ∀ l : Fin (K + 1 + 1), 0 < l.val → V l 1 1 ≠ 0 := fun l hl h => hk l hl (by
      have := diag_norm_eq _ (hV l)
      rw [h, norm_zero] at this
      exact norm_eq_zero.mp this.symm)
    by_cases h1 : V 0 1 s0 = 0
    · right
      have h0 : V 0 0 s0 ≠ 0 := fun h => by rw [h, h1] at hcol; simp at hcol
      exact mul_ne_zero (mul_ne_zero h0 (Finset.prod_ne_zero_iff.mpr fun l _ => hk _ (by simp))) (hk _ (by simp))
    · left
      exact mul_ne_zero (mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr fun l _ => hd _ (by simp))) (hd _ (by simp))

/-- **`NonDeg` from q_l < 1** for the middle gates. -/
theorem nonDeg_of_keep (s0 : Fin 2) : ∀ (L : ℕ) (W : Fin (L + 1) → M2), (∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
    (∀ l : Fin (L + 1), 0 < l.val → l.val < L → W l 0 0 ≠ 0) → LayerStrip.NonDeg s0 L W
  | 0, _, _, _ => by simp only [LayerStrip.NonDeg]
  | L + 1, W, hW, hk => by
    simp only [LayerStrip.NonDeg]
    refine ⟨extreme_ne s0 L (LayerStrip.drop W) (fun l => hW _) (fun l hl => hk _ ?_ ?_),
      nonDeg_of_keep s0 L (LayerStrip.drop W) (fun l => hW _) (fun l h1 h2 => hk _ ?_ ?_)⟩
    · simpa using hl
    · have := l.isLt; simp only [Fin.val_castSucc]; omega
    · simpa using h1
    · simp only [Fin.val_castSucc]; omega

/-! ## Same roots and same modulus on the circle -/

/-- Two non-zero polynomials with the same roots and the same modulus on the unit circle differ by a unit factor. -/
lemma eq_unit_mul (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (hr : p.roots = q.roots)
    (hn : ∀ θ : ℝ, ‖p.eval (circleMap 0 1 θ)‖ = ‖q.eval (circleMap 0 1 θ)‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ q = C u * p := by
  have hcp : Multiset.card p.roots = p.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hcq : Multiset.card q.roots = q.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
  have ep := C_leadingCoeff_mul_prod_multiset_X_sub_C hcp
  have eq' := C_leadingCoeff_mul_prod_multiset_X_sub_C hcq
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  -- equal Mahler measures
  have hM : p.mahlerMeasure = q.mahlerMeasure := by
    simp [Polynomial.mahlerMeasure, Polynomial.logMahlerMeasure, Real.circleAverage, hp, hq, hn]
  -- equal moduli of the leading coefficients
  have hlc : ‖p.leadingCoeff‖ = ‖q.leadingCoeff‖ := by
    have h1 := Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots p
    have h2 := Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots q
    rw [hr] at h1
    have hpos : 0 < (q.roots.map (fun a => max 1 ‖a‖)).prod := by
      apply Multiset.prod_pos
      intro a ha
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    have := hM
    rw [h1, h2] at this
    exact mul_right_cancel₀ hpos.ne' this
  refine ⟨q.leadingCoeff / p.leadingCoeff, ?_, ?_⟩
  · rw [norm_div, hlc, div_self (norm_ne_zero_iff.mpr hlq)]
  · calc q = C q.leadingCoeff * (q.roots.map (fun a => X - C a)).prod := eq'.symm
      _ = C (q.leadingCoeff / p.leadingCoeff) * (C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod) := by
          rw [hr, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hlp]
      _ = C (q.leadingCoeff / p.leadingCoeff) * p := by rw [ep]

/-! ## Lemma A.15 -/

section circuit

variable (L : ℕ) (W W' : Fin (L + 1 + 1) → M2) (s0 : Fin 2)

/-- If `a'_s = u a_s` as polynomials, then `c'_n(s) = u c_n(s)` for every `n`. -/
lemma stateCoeff_of_poly (s : Fin 2) (u : ℂ) (hu : aPoly L W' s0 s = C u * aPoly L W s0 s) (n : ℕ) :
    stateCoeff W' s0 s n = u * stateCoeff W s0 s n := by
  by_cases hn : n ≤ L + 1
  · have e1 := coeff_aPoly L W' s0 s (L + 1 - n) (by omega)
    have e2 := coeff_aPoly L W s0 s (L + 1 - n) (by omega)
    rw [Nat.sub_sub_self hn] at e1 e2
    rw [← e1, ← e2, hu, Polynomial.coeff_C_mul]
  · push_neg at hn
    rw [LayerStrip.stateCoeff_eq_zero_of_lt _ _ _ _ hn, LayerStrip.stateCoeff_eq_zero_of_lt _ _ _ _ hn, mul_zero]

/-- **Lemma A.15 (realisations of a branch).** Two unitary circuits with the same function, the same root choices for `a` and
`b`, and `q_l < 1` for the middle gates of the first are related by the gauge torus, after the readout rotation
`diag(ū_a, ū_b)` of the second circuit's last gate. -/
theorem realisations_of_branch
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hW' : ∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hk : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → W l 0 0 ≠ 0)
    (hf : ∀ x : ℝ, JensenBranch.fOut L W s0 x = JensenBranch.fOut L W' s0 x)
    (ha : aPoly L W s0 0 ≠ 0) (ha' : aPoly L W' s0 0 ≠ 0) (hb : aPoly L W s0 1 ≠ 0) (hb' : aPoly L W' s0 1 ≠ 0)
    (hra : (aPoly L W s0 0).roots = (aPoly L W' s0 0).roots)
    (hrb : (aPoly L W s0 1).roots = (aPoly L W' s0 1).roots) :
    ∃ u : Fin 2 → ℂ, (∀ i, ‖u i‖ = 1) ∧
      LayerStrip.Related s0 (L + 1) W
        (Function.update W' (Fin.last (L + 1)) (diagonal (star u) * W' (Fin.last (L + 1)))) := by
  -- same modulus on the circle
  have hn0 : ∀ θ : ℝ, ‖(aPoly L W s0 0).eval (circleMap 0 1 θ)‖ = ‖(aPoly L W' s0 0).eval (circleMap 0 1 θ)‖ := by
    intro θ
    rw [circleMap_zero_one]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [a_sq_on_circle L W s0 hW, a_sq_on_circle L W' s0 hW']
    exact congrArg (fun t => (1 + t) / 2) (hf θ)
  have hn1 : ∀ θ : ℝ, ‖(aPoly L W s0 1).eval (circleMap 0 1 θ)‖ = ‖(aPoly L W' s0 1).eval (circleMap 0 1 θ)‖ := by
    intro θ
    rw [circleMap_zero_one]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [JensenBranch.b_sq_on_circle L W s0 hW, JensenBranch.b_sq_on_circle L W' s0 hW']
    exact congrArg (fun t => (1 - t) / 2) (hf θ)
  -- unit factors
  obtain ⟨u0, hu0, e0⟩ := eq_unit_mul _ _ ha ha' hra hn0
  obtain ⟨u1, hu1, e1⟩ := eq_unit_mul _ _ hb hb' hrb hn1
  have hsc : ∀ s n, stateCoeff W' s0 s n = (![u0, u1] : Fin 2 → ℂ) s * stateCoeff W s0 s n := by
    intro s n
    fin_cases s
    · exact stateCoeff_of_poly L W W' s0 0 u0 e0 n
    · exact stateCoeff_of_poly L W W' s0 1 u1 e1 n
  have hunit : ∀ i, ‖(![u0, u1] : Fin 2 → ℂ) i‖ = 1 := by
    intro i
    fin_cases i
    · exact hu0
    · exact hu1
  -- the readout rotation makes the state coefficients equal
  have hsame : ∀ s n, stateCoeff W s0 s n = stateCoeff
      (Function.update W' (Fin.last (L + 1)) (diagonal (star ![u0, u1]) * W' (Fin.last (L + 1)))) s0 s n := by
    intro s n
    rw [LayerStrip.stateCoeff_diag_last, hsc s n, ← mul_assoc, Pi.star_apply, LayerStrip.unit_star_mul _ (hunit s), one_mul]
  have hW'' : ∀ l, Function.update W' (Fin.last (L + 1)) (diagonal (star ![u0, u1]) * W' (Fin.last (L + 1))) l ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    intro l
    by_cases hl : l = Fin.last (L + 1)
    · subst hl
      rw [Function.update_self]
      exact mul_mem (LayerStrip.diag_mem _ (fun i => by rw [Pi.star_apply, norm_star]; exact hunit i)) (hW' _)
    · rw [Function.update_of_ne hl]
      exact hW' _
  exact ⟨![u0, u1], hunit,
    LayerStrip.strip s0 (L + 1) W _ hW hW'' (nonDeg_of_keep s0 (L + 1) W hW hk) hsame⟩

end circuit

end LayerStripFull

#print axioms LayerStripFull.extreme_ne
#print axioms LayerStripFull.nonDeg_of_keep
#print axioms LayerStripFull.eq_unit_mul
#print axioms LayerStripFull.stateCoeff_of_poly
#print axioms LayerStripFull.realisations_of_branch
