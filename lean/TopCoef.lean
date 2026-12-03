/-
TopCoef.lean — the w^E-coefficient relations behind the second equality of Proposition 5.2, and the no-flip identity for the
circuit (compiled 19 Nov 2026, first round; written by Claude).

`QSPBranch.top_coef` takes as hypotheses
    a_E conj a_0 + b_E conj b_0 = 0        (w^E-coefficient of |a|² + |b|² ≡ 1)
    c_E = a_E conj a_0 − b_E conj b_0      (w^E-coefficient of f = |a|² − |b|²).
Here both are proved for the serial circuit `PathStructure.circ id (L + 1) W` with unitary gates and readout z = (1, −1). In this
frame the output state is already the paper's (u, v) (the last block of `PathStructure.reframe` carries H), so
    a_E = c_0(0),  b_E = c_0(1),  a_0 = c_E(0),  b_0 = c_E(1)
with c_n(s) = `PathExpansion.stateCoeff` (c_0 multiplies z^E, c_E multiplies z^{-E}).

  * `bra_sum_const`, `ket_sum_const`   the path sums of `PathStructure.coeff_top_factor` are the no-flip amplitudes;
  * `top_coeff_state`     c_E(f) = Σ_s z_s conj(c_E(s)) c_0(s);
  * `orth_extreme`        a_E conj a_0 + b_E conj b_0 = 0 (columns 0 and 1 of the last gate are orthogonal);
  * `top_coeff_ab`        c_E(f) = a_E conj a_0 − b_E conj b_0 for z = (1, −1);
  * `no_flip_identity_circuit`   Π = (|c_E|/2)(t_a + 1/t_a + t_b + 1/t_b) for the circuit, from `QSPBranch.no_flip_identity`
                          with every hypothesis discharged (positivity of the four extreme coefficients assumed, as in QSPBranch).
-/
import Mathlib
import PathStructure
import PathExpansion
import QSPBranch

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace TopCoef

/-- The bra sum of `coeff_top_factor` (all interior labels 0) is the amplitude of the no-flip path on label 0. -/
lemma bra_sum_const (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 i : Fin 2)
    (inst : ∀ τ : Path (Fin 2) L, Decidable (τ 0 = s0 ∧ τ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (τ (PathStructure.interior k)) = 0)) :
    (∑ τ : Path (Fin 2) L, @ite _ (τ 0 = s0 ∧ τ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (τ (PathStructure.interior k)) = 0) (inst τ) (amp W τ) 0)
      = amp W (constPath L s0 i 0) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  rw [Fintype.sum_eq_single (constPath L s0 i 0)]
  · rw [if_pos]
    exact ⟨by simp [constPath, h0], by simp [constPath], fun k => by simp [constPath_interior]⟩
  · intro τ hτ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hτ (eq_constPath h1 h2 h3)

/-- The ket sum of `coeff_top_factor` (all interior labels 1) is the amplitude of the no-flip path on label 1. -/
lemma ket_sum_const (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 i : Fin 2)
    (inst : ∀ σ : Path (Fin 2) L, Decidable (σ 0 = s0 ∧ σ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (σ (PathStructure.interior k)) = 1)) :
    (∑ σ : Path (Fin 2) L, @ite _ (σ 0 = s0 ∧ σ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (σ (PathStructure.interior k)) = 1) (inst σ) (amp W σ) 0)
      = amp W (constPath L s0 i 1) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  rw [Fintype.sum_eq_single (constPath L s0 i 1)]
  · rw [if_pos]
    exact ⟨by simp [constPath, h0], by simp [constPath], fun k => by simp [constPath_interior]⟩
  · intro σ hσ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hσ (eq_constPath h1 h2 h3)

/-- **Top coefficient of f from the state:** `c_E(f) = Σ_s z_s conj(c_E(s)) c_0(s)`. -/
theorem top_coeff_state (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (s0 : Fin 2) :
    PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) z s0 W ((L + 1 : ℕ) : ℤ) =
      ∑ i, z i * (starRingEnd ℂ) (stateCoeff W s0 i (L + 1)) * stateCoeff W s0 i 0 := by
  rw [coeff_top_factor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stateCoeff_last, stateCoeff_zero]
  congr 1
  · congr 2
    exact bra_sum_const (L + 1) W s0 i _
  · exact ket_sum_const (L + 1) W s0 i _

/-- **Orthogonality of the extreme coefficients** (the w^E-coefficient of `|a|² + |b|² ≡ 1`): for a unitary last gate,
`a_E conj a_0 + b_E conj b_0 = 0`. -/
theorem orth_extreme (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hlast : W (Fin.last (L + 1)) ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 : Fin 2) :
    stateCoeff W s0 0 0 * (starRingEnd ℂ) (stateCoeff W s0 0 (L + 1)) +
      stateCoeff W s0 1 0 * (starRingEnd ℂ) (stateCoeff W s0 1 (L + 1)) = 0 := by
  have h : (star (W (Fin.last (L + 1))) * W (Fin.last (L + 1))) 0 1 = 0 := by
    rw [Matrix.mem_unitaryGroup_iff'.mp hlast]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply] at h
  change (starRingEnd ℂ) (W (Fin.last (L + 1)) 0 0) * W (Fin.last (L + 1)) 0 1 +
    (starRingEnd ℂ) (W (Fin.last (L + 1)) 1 0) * W (Fin.last (L + 1)) 1 1 = 0 at h
  simp only [stateCoeff_zero, stateCoeff_last, amp_constPath, map_mul]
  linear_combination (W 0 1 s0 * (∏ l : Fin L, W l.castSucc.succ 1 1) * (starRingEnd ℂ) (W 0 0 s0) *
    (starRingEnd ℂ) (∏ l : Fin L, W l.castSucc.succ 0 0)) * h

/-- **The top coefficient of f in QSP form** (readout `z = (1, −1)`): `c_E = a_E conj a_0 − b_E conj b_0`. -/
theorem top_coeff_ab (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 : Fin 2) :
    PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) =
      stateCoeff W s0 0 0 * (starRingEnd ℂ) (stateCoeff W s0 0 (L + 1)) -
        stateCoeff W s0 1 0 * (starRingEnd ℂ) (stateCoeff W s0 1 (L + 1)) := by
  rw [top_coeff_state, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The no-flip identity for the circuit** (Proposition 5.2): with `a_E = c_0(0)`, `b_E = c_0(1)`, `a_0 = c_E(0)`,
`b_0 = c_E(1)` all nonzero, `Π = (|c_E|/2) (t_a + 1/t_a + t_b + 1/t_b)` with `t_a = |a_E|/|a_0|`, `t_b = |b_E|/|b_0|` and `c_E`
the top Fourier coefficient of `f`. -/
theorem no_flip_identity_circuit (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 : Fin 2)
    (hA0 : 0 < ‖stateCoeff W s0 0 (L + 1)‖) (hAE : 0 < ‖stateCoeff W s0 0 0‖)
    (hB0 : 0 < ‖stateCoeff W s0 1 (L + 1)‖) (hBE : 0 < ‖stateCoeff W s0 1 0‖) :
    noFlipProd L W =
      ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2 *
        ((‖stateCoeff W s0 0 0‖ / ‖stateCoeff W s0 0 (L + 1)‖ + (‖stateCoeff W s0 0 0‖ / ‖stateCoeff W s0 0 (L + 1)‖)⁻¹) +
         (‖stateCoeff W s0 1 0‖ / ‖stateCoeff W s0 1 (L + 1)‖ + (‖stateCoeff W s0 1 0‖ / ‖stateCoeff W s0 1 (L + 1)‖)⁻¹)) := by
  obtain ⟨-, hγa, hγb⟩ := QSPBranch.top_coef _ _ _ _ _ (orth_extreme L W (hW _) s0) (top_coeff_ab L W s0)
  have hE := extreme_norm_one L W hW s0
  have h0 := extreme_norm_zero L W hW s0
  have hs := col_norm_sq _ (hW 0) s0
  simp only [Fin.sum_univ_two] at hE h0 hs
  exact QSPBranch.no_flip_identity _ (‖W 0 0 s0‖ ^ 2) (‖W 0 1 s0‖ ^ 2) _ _ _ _ _ hA0 hAE hB0 hBE
    hE h0 hs hγa hγb

end TopCoef

#print axioms TopCoef.bra_sum_const
#print axioms TopCoef.ket_sum_const
#print axioms TopCoef.top_coeff_state
#print axioms TopCoef.orth_extreme
#print axioms TopCoef.top_coeff_ab
#print axioms TopCoef.no_flip_identity_circuit
