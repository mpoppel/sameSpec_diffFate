/-
RootFactor.lean — the root factorisation used in Corollary 5.3 of the paper (extreme branches), round 2 (19 Nov 2026; round 1 compiled, round 2 removes the deprecated name and unused arguments).
Written by Claude without a compiler. Self-contained: imports only Mathlib.

`QSPBranch` takes `‖a_0‖ = ‖a_E‖ ∏_j ‖ζ_j‖` (ζ_j the roots of a) as a hypothesis. Here it is proved for every complex polynomial
(Vieta: a = a_E ∏ (X − ζ_j) over ℂ, evaluated at 0), together with the step from it to the sign form log t_a = Σ ε_j λ_j used in the
paper (t_a = ‖a_E‖ / ‖a_0‖; ζ_j = r_j or 1 / conj r_j, λ_j = log (1 / ‖r_j‖), ε_j = +1 for the inner root).

  * `norm_multiset_prod'`  ‖∏ s‖ = ∏ ‖·‖ over a multiset of complex numbers;
  * `coeff_zero_norm`      ‖p.coeff 0‖ = ‖leading coefficient‖ · ∏ over the roots of ‖ζ‖, for every p : ℂ[X];
  * `log_ratio_eq`         log(‖a_E‖ / ‖a_0‖) = − Σ_j log ‖ζ_j‖ when ‖a_0‖ = ‖a_E‖ ∏ ‖ζ_j‖ (finite index set, no zero root);
  * `sign_form`            ... = Σ_j ε_j λ_j when − log ‖ζ_j‖ = ε_j λ_j for every j.
-/
import Mathlib

open Polynomial

noncomputable section

namespace RootFactor

/-- The norm of a product over a multiset of complex numbers is the product of the norms. -/
theorem norm_multiset_prod' (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.prod_cons, ih]

/-- Vieta at 0: `‖p(0)‖ = ‖lc p‖ ∏_{ζ root} ‖ζ‖` (roots with multiplicity). -/
theorem coeff_zero_norm (p : ℂ[X]) :
    ‖p.coeff 0‖ = ‖p.leadingCoeff‖ * (p.roots.map (fun z => ‖z‖)).prod := by
  have hcard : Multiset.card p.roots = p.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hp : C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [coeff_zero_eq_eval_zero]
  conv_lhs => rw [← hp]
  rw [eval_mul, eval_C, eval_multiset_prod, norm_mul, norm_multiset_prod', Multiset.map_map, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro z _
  simp

/-- With `‖a_0‖ = ‖a_E‖ ∏ ‖ζ_j‖` and all factors positive: `log (‖a_E‖ / ‖a_0‖) = − Σ log ‖ζ_j‖`. -/
theorem log_ratio_eq {ι : Type*} (s : Finset ι) (nE n0 : ℝ) (nz : ι → ℝ) (hE : 0 < nE) (hz : ∀ j ∈ s, 0 < nz j)
    (h : n0 = nE * ∏ j ∈ s, nz j) :
    Real.log (nE / n0) = -∑ j ∈ s, Real.log (nz j) := by
  have hprod : 0 < ∏ j ∈ s, nz j := Finset.prod_pos hz
  rw [h, div_mul_eq_div_div, div_self hE.ne', one_div, Real.log_inv, Real.log_prod (fun j hj => (hz j hj).ne')]

/-- The sign form of the paper: if `− log ‖ζ_j‖ = ε_j λ_j` (ε_j = +1 for the inner root r_j, −1 for 1 / conj r_j, and
λ_j = log (1 / ‖r_j‖)), then `log t_a = Σ ε_j λ_j`. -/
theorem sign_form {ι : Type*} (s : Finset ι) (nE n0 : ℝ) (nz ε lam : ι → ℝ) (hE : 0 < nE) (hz : ∀ j ∈ s, 0 < nz j)
    (h : n0 = nE * ∏ j ∈ s, nz j) (hsign : ∀ j ∈ s, -Real.log (nz j) = ε j * lam j) :
    Real.log (nE / n0) = ∑ j ∈ s, ε j * lam j := by
  rw [log_ratio_eq s nE n0 nz hE hz h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hsign

/-- The two choices of root give the two signs: for `0 < ‖r‖ < 1`, `− log ‖r‖ = log (1/‖r‖)` and
`− log ‖1 / conj r‖ = − log (1/‖r‖)`. -/
theorem root_choice_signs (r : ℂ) :
    -Real.log ‖r‖ = Real.log (1 / ‖r‖) ∧ -Real.log ‖1 / (starRingEnd ℂ) r‖ = -Real.log (1 / ‖r‖) := by
  constructor
  · rw [one_div, Real.log_inv]
  · rw [norm_div, norm_one, Complex.norm_conj]

end RootFactor

#print axioms RootFactor.norm_multiset_prod'
#print axioms RootFactor.coeff_zero_norm
#print axioms RootFactor.log_ratio_eq
#print axioms RootFactor.sign_form
#print axioms RootFactor.root_choice_signs
