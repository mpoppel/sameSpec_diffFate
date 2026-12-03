/-
Jensen.lean — Jensen's formula for the extreme branches (paper: Corollary 5.3; hypothesis `hG` of `QSPBranch.extreme_branch_value`),
compiled 19 Nov 2026 (written by Claude, using Mathlib's Mahler measure, found with Probe.lean).

At an extreme branch every root of `a` lies in the closed unit disc (minimum phase). Then the Mahler measure of `a` is the modulus of
its leading coefficient `a_E` (`Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots`), and the Mahler measure is the exponential
of the circle average of `log ‖a‖`. Hence
    ‖a_E‖ = exp (circleAverage (log ‖a‖) on |w| = 1),   i.e.   ‖a_E‖² = exp (circleAverage (log ‖a‖²)) = G₊,
which is the hypothesis `hG : nAE ^ 2 = G` of `QSPBranch.extreme_branch_value` (with G₊ = exp ⟨log |a|²⟩ = exp ⟨log (1 + f)/2⟩ on the
unit circle).
-/
import Mathlib

open Polynomial

noncomputable section

namespace Jensen

/-- `∏ max 1 ‖ζ‖ = 1` when every root lies in the closed unit disc. -/
theorem prod_max_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : (s.map (fun a => max 1 ‖a‖)).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, max_eq_left (h a (by simp)), one_mul]
    exact ih (fun z hz => h z (by simp [hz]))

/-- Minimum phase: the Mahler measure is the modulus of the leading coefficient. -/
theorem mahler_eq_lc (p : ℂ[X]) (h : ∀ z ∈ p.roots, ‖z‖ ≤ 1) : p.mahlerMeasure = ‖p.leadingCoeff‖ := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, prod_max_one _ h, mul_one]

/-- **Jensen's formula at an extreme branch:** `‖a_E‖ = exp ⟨log ‖a‖⟩` over the unit circle. -/
theorem lc_eq_exp_avg (p : ℂ[X]) (hp : p ≠ 0) (h : ∀ z ∈ p.roots, ‖z‖ ≤ 1) :
    ‖p.leadingCoeff‖ = Real.exp (Real.circleAverage (fun z => Real.log ‖p.eval z‖) 0 1) := by
  rw [← mahler_eq_lc p h]
  unfold Polynomial.mahlerMeasure Polynomial.logMahlerMeasure
  simp [hp]

/-- The squared form used by `QSPBranch`: `‖a_E‖² = exp (2 ⟨log ‖a‖⟩)`. -/
theorem lc_sq_eq_exp (p : ℂ[X]) (hp : p ≠ 0) (h : ∀ z ∈ p.roots, ‖z‖ ≤ 1) :
    ‖p.leadingCoeff‖ ^ 2 = Real.exp (2 * Real.circleAverage (fun z => Real.log ‖p.eval z‖) 0 1) := by
  rw [lc_eq_exp_avg p hp h, ← Real.exp_nat_mul]
  norm_num

end Jensen

#print axioms Jensen.prod_max_one
#print axioms Jensen.mahler_eq_lc
#print axioms Jensen.lc_eq_exp_avg
#print axioms Jensen.lc_sq_eq_exp
