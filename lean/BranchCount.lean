/-
BranchCount.lean — Proposition 5.5 (the branch count is invariant), round 2 (20 Nov 2026; written by Claude).

No winding numbers: for a polynomial, p'/p = Σ_roots 1/(z − r), and ∮_{|z|=1} 1/(z − r) dz is 2πi inside the disc and 0 outside, so
    #{roots in the open disc} = (2πi)⁻¹ ∮ p'/p        whenever p has no zero on the circle (argument principle for polynomials).
Along a continuous path with no zero on the circle, the integral is continuous in the path parameter; a continuous ℕ-valued function on
ℝ is constant. For the circuit, |a|² = (1 + f)/2 on the circle, so f > −1 keeps a free of zeros there (and f < 1 does the same for b).

  * `deriv_split`, `logderiv`             p'(z)/p(z) = Σ_roots (z − r)⁻¹;
  * `circ_int_inv`, `msum_int`, `argument`  ∮ p'/p = 2πi · #{roots with |r| < 1};
  * `eval_cont`, `deriv_eval_cont`        (t, z) ↦ p_t(z), p_t'(z) are continuous when the coefficients are;
  * `kIn_const`                           the count is constant along such a path;
  * `stateCoeff_cont`, `branch_count_a`, `branch_count_b`   **Proposition 5.5 for the circuit.**
A path on [0, 1] extends to ℝ by clamping (`Set.projIcc`), with the same hypotheses; the theorem is stated on ℝ.
-/
import Mathlib
import PathStructure
import PathExpansion
import JensenCircuit
import JensenBranch

open Polynomial

noncomputable section

namespace BranchCount

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- The number of roots in the open unit disc. -/
def kIn (p : ℂ[X]) : ℕ := (p.roots.filter fun r => ‖r‖ < 1).card

/-! ## The logarithmic derivative of a polynomial -/

lemma deriv_split (s : Multiset ℂ) (z : ℂ) (hz : ∀ r ∈ s, z ≠ r) :
    (derivative (s.map fun r => X - C r).prod).eval z =
      (s.map fun r => (z - r)⁻¹).sum * ((s.map fun r => X - C r).prod).eval z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons.mpr (Or.inl rfl)))
    have ih' := ih (fun r hr => hz r (Multiset.mem_cons.mpr (Or.inr hr)))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rw [ih']
    field_simp

lemma logderiv (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) (hz : p.eval z ≠ 0) :
    (derivative p).eval z / p.eval z = (p.roots.map fun r => (z - r)⁻¹).sum := by
  have hcard : Multiset.card p.roots = p.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have ep := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hzr : ∀ r ∈ p.roots, z ≠ r := fun r hr h => hz (by rw [h]; exact (mem_roots hp).mp hr)
  have hd := deriv_split p.roots z hzr
  have e1 : p.eval z = p.leadingCoeff * ((p.roots.map fun r => X - C r).prod).eval z := by
    conv_lhs => rw [← ep]
    rw [eval_mul, eval_C]
  have e2 : (derivative p).eval z = p.leadingCoeff * (derivative (p.roots.map fun r => X - C r).prod).eval z := by
    conv_lhs => rw [← ep]
    rw [derivative_C_mul, eval_mul, eval_C]
  have hq : ((p.roots.map fun r => X - C r).prod).eval z ≠ 0 := by
    intro h; apply hz; rw [e1, h, mul_zero]
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [e1, e2, hd, mul_div_mul_left _ _ hlc, mul_div_assoc, div_self hq, mul_one]

/-! ## The argument principle for polynomials -/

lemma inv_sub_cont (r : ℂ) (hr : ‖r‖ ≠ 1) : ContinuousOn (fun z : ℂ => (z - r)⁻¹) (Metric.sphere 0 1) :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr (fun h => hr (by
    rw [← h]; simpa using hz)))

lemma circ_int_inv (r : ℂ) (hr : ‖r‖ ≠ 1) :
    circleIntegral (fun z => (z - r)⁻¹) 0 1 = if ‖r‖ < 1 then 2 * Real.pi * Complex.I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h)
  · have h' : 1 < ‖r‖ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hr)
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty
    · exact (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr (fun e => by
        have e' : z = r := e
        rw [e'] at hz; simp at hz; linarith))
    · intro z hz
      have hz1 : ‖z‖ < 1 := by simpa using hz.1
      exact (differentiableAt_id.sub_const r).inv (sub_ne_zero.mpr (fun e => by
        have e' : z = r := e
        rw [e'] at hz1; linarith))

lemma msum_int (s : Multiset ℂ) (hs : ∀ r ∈ s, ‖r‖ ≠ 1) :
    ContinuousOn (fun z => (s.map fun r => (z - r)⁻¹).sum) (Metric.sphere 0 1) ∧
      circleIntegral (fun z => (s.map fun r => (z - r)⁻¹).sum) 0 1 =
        2 * Real.pi * Complex.I * ((s.filter fun r => ‖r‖ < 1).card : ℂ) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simpa using continuousOn_const, ?_⟩
    simp [circleIntegral]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hc, hi⟩ := ih (fun r hr => hs r (Multiset.mem_cons.mpr (Or.inr hr)))
    have hca := inv_sub_cont a ha
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hca.add hc, ?_⟩
    rw [circleIntegral.integral_add (hca.circleIntegrable zero_le_one) (hc.circleIntegrable zero_le_one), hi,
      circ_int_inv a ha, Multiset.filter_cons]
    split_ifs <;> simp [Multiset.card_cons] <;> ring

/-- `∮ p'/p = 2πi · #{roots in the open disc}` when `p` has no zero on the unit circle. -/
theorem argument (p : ℂ[X]) (hp : p ≠ 0) (hcirc : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    circleIntegral (fun z => (derivative p).eval z / p.eval z) 0 1 = 2 * Real.pi * Complex.I * (kIn p : ℂ) := by
  have hr : ∀ r ∈ p.roots, ‖r‖ ≠ 1 := fun r hr h => hcirc r h ((mem_roots hp).mp hr)
  rw [circleIntegral.integral_congr zero_le_one (fun z hz => logderiv p hp z (hcirc z (by simpa using hz)))]
  exact (msum_int p.roots hr).2

/-! ## Continuity along a path -/

lemma eval_cont (P : ℝ → ℂ[X]) (N : ℕ) (hdeg : ∀ t, (P t).natDegree ≤ N)
    (hcoef : ∀ i, Continuous fun t => (P t).coeff i) : Continuous fun q : ℝ × ℂ => (P q.1).eval q.2 := by
  have e : (fun q : ℝ × ℂ => (P q.1).eval q.2) = fun q => ∑ i ∈ Finset.range (N + 1), (P q.1).coeff i * q.2 ^ i :=
    funext fun q => eval_eq_sum_range' (by have := hdeg q.1; omega) q.2
  rw [e]
  exact continuous_finset_sum _ fun i _ => ((hcoef i).comp continuous_fst).mul (continuous_snd.pow i)

lemma deriv_eval_cont (P : ℝ → ℂ[X]) (N : ℕ) (hdeg : ∀ t, (P t).natDegree ≤ N)
    (hcoef : ∀ i, Continuous fun t => (P t).coeff i) :
    Continuous fun q : ℝ × ℂ => (derivative (P q.1)).eval q.2 := by
  have e : (fun q : ℝ × ℂ => (derivative (P q.1)).eval q.2) =
      fun q => ∑ i ∈ Finset.range (N + 1), ((P q.1).coeff (i + 1) * ((i : ℂ) + 1)) * q.2 ^ i := by
    funext q
    rw [eval_eq_sum_range' (n := N + 1) (by have := natDegree_derivative_le (P q.1); have := hdeg q.1; omega)]
    simp only [coeff_derivative]
  rw [e]
  exact continuous_finset_sum _ fun i _ =>
    (((hcoef (i + 1)).comp continuous_fst).mul continuous_const).mul (continuous_snd.pow i)

lemma nat_eq_of_abs_lt (a b : ℕ) (h : |(a : ℝ) - b| < 1 / 2) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have h2 : a + 1 ≤ b := h1
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h2
    rw [abs_lt] at h; linarith
  · have h2 : b + 1 ≤ a := h1
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h2
    rw [abs_lt] at h; linarith

/-- The argument integral `∮ p'/p` over the unit circle. -/
def argInt (p : ℂ[X]) : ℂ := circleIntegral (fun z => (derivative p).eval z / p.eval z) 0 1

/-- **The count of roots in the disc is constant along a continuous family with no zero on the circle.** -/
theorem kIn_const (P : ℝ → ℂ[X]) (N : ℕ) (hdeg : ∀ t, (P t).natDegree ≤ N)
    (hcoef : ∀ i, Continuous fun t => (P t).coeff i) (hcirc : ∀ t (z : ℂ), ‖z‖ = 1 → (P t).eval z ≠ 0) (t s : ℝ) :
    kIn (P t) = kIn (P s) := by
  have hP0 : ∀ t, P t ≠ 0 := fun t h => hcirc t 1 (by simp) (by rw [h, eval_zero])
  have hF : ∀ t, argInt (P t) = 2 * Real.pi * Complex.I * (kIn (P t) : ℂ) := fun t => argument (P t) (hP0 t) (hcirc t)
  have hcm : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp [circleMap]
  have hFc : Continuous fun t => argInt (P t) := by
    unfold argInt circleIntegral
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hz : Continuous fun q : ℝ × ℝ => (q.1, circleMap 0 1 q.2) :=
      Continuous.prodMk continuous_fst ((continuous_circleMap 0 1).comp continuous_snd)
    have hnum := (deriv_eval_cont P N hdeg hcoef).comp hz
    have hden := (eval_cont P N hdeg hcoef).comp hz
    have hder : Continuous fun q : ℝ × ℝ => deriv (circleMap 0 1) q.2 := by
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 1).comp continuous_snd).mul continuous_const
    exact hder.smul (hnum.div hden (fun q => hcirc q.1 _ (hcm q.2)))
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hgk : ∀ t, (argInt (P t) / (2 * Real.pi * Complex.I)).re = (kIn (P t) : ℝ) := fun t => by
    rw [hF t, mul_div_cancel_left₀ _ hpi]; simp
  have hgc : Continuous fun t => (argInt (P t) / (2 * Real.pi * Complex.I)).re :=
    Complex.continuous_re.comp (hFc.div_const _)
  have hk : Continuous fun t => kIn (P t) := by
    rw [continuous_iff_continuousAt]
    intro t0
    rw [ContinuousAt, nhds_discrete ℕ, Filter.tendsto_pure]
    have hev := (hgc.tendsto t0).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev] with t ht
    rw [Real.dist_eq, hgk t, hgk t0] at ht
    exact nat_eq_of_abs_lt _ _ ht
  exact isPreconnected_univ.constant hk.continuousOn (Set.mem_univ t) (Set.mem_univ s)

/-! ## The circuit -/

lemma stateCoeff_cont {L : ℕ} (γ : ℝ → Fin (L + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (s0 s : Fin 2) (n : ℕ) : Continuous fun t => PathExpansion.stateCoeff (γ t) s0 s n := by
  unfold PathExpansion.stateCoeff
  refine continuous_finset_sum _ fun σ _ => continuous_if_const _ (fun _ => ?_) (fun _ => continuous_const)
  unfold PathStructure.amp
  exact continuous_finset_prod _ fun l _ => hγ l _ _

lemma coeff_cont (L : ℕ) (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (s : Fin 2) (i : ℕ) : Continuous fun t => (JensenCircuit.aPoly L (γ t) 0 s).coeff i := by
  by_cases hi : i ≤ L + 1
  · have e : (fun t => (JensenCircuit.aPoly L (γ t) 0 s).coeff i) =
        fun t => PathExpansion.stateCoeff (γ t) 0 s (L + 1 - i) :=
      funext fun t => JensenCircuit.coeff_aPoly L (γ t) 0 s i hi
    rw [e]
    exact stateCoeff_cont γ hγ 0 s _
  · have e : (fun t => (JensenCircuit.aPoly L (γ t) 0 s).coeff i) = fun _ => 0 :=
      funext fun t => coeff_eq_zero_of_natDegree_lt (by have := JensenCircuit.natDegree_aPoly_le L (γ t) 0 s; omega)
    rw [e]
    exact continuous_const

lemma unit_exp (z : ℂ) (hz : ‖z‖ = 1) : Complex.exp ((Complex.arg z : ℝ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

/-- **Proposition 5.5 for `a`:** along a continuous path of unitary gates on which `f > −1`, the number of zeros of `a` in the open
unit disc is constant. -/
theorem branch_count_a (L : ℕ) (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (hU : ∀ t l, γ t l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∀ t (x : ℝ), -1 < JensenBranch.fOut L (γ t) 0 x) (t s : ℝ) :
    kIn (JensenCircuit.aPoly L (γ t) 0 0) = kIn (JensenCircuit.aPoly L (γ s) 0 0) := by
  refine kIn_const (fun t => JensenCircuit.aPoly L (γ t) 0 0) (L + 1)
    (fun t => JensenCircuit.natDegree_aPoly_le L (γ t) 0 0) (coeff_cont L γ hγ 0) (fun t z hz h0 => ?_) t s
  have h1 := JensenCircuit.a_sq_on_circle L (γ t) 0 (hU t) (Complex.arg z)
  rw [unit_exp z hz, h0, norm_zero] at h1
  have h2 := hf t (Complex.arg z)
  unfold JensenBranch.fOut at h2
  linarith

/-- **Proposition 5.5 for `b`:** the same with `f < 1`. -/
theorem branch_count_b (L : ℕ) (γ : ℝ → Fin (L + 1 + 1) → M2) (hγ : ∀ l i j, Continuous fun t => γ t l i j)
    (hU : ∀ t l, γ t l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∀ t (x : ℝ), JensenBranch.fOut L (γ t) 0 x < 1) (t s : ℝ) :
    kIn (JensenCircuit.aPoly L (γ t) 0 1) = kIn (JensenCircuit.aPoly L (γ s) 0 1) := by
  refine kIn_const (fun t => JensenCircuit.aPoly L (γ t) 0 1) (L + 1)
    (fun t => JensenCircuit.natDegree_aPoly_le L (γ t) 0 1) (coeff_cont L γ hγ 1) (fun t z hz h0 => ?_) t s
  have h1 := JensenBranch.b_sq_on_circle L (γ t) 0 (hU t) (Complex.arg z)
  rw [unit_exp z hz, h0, norm_zero] at h1
  have h2 := hf t (Complex.arg z)
  linarith

end BranchCount

#print axioms BranchCount.logderiv
#print axioms BranchCount.argument
#print axioms BranchCount.kIn_const
#print axioms BranchCount.branch_count_a
#print axioms BranchCount.branch_count_b
