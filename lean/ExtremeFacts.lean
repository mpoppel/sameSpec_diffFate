/-
ExtremeFacts.lean — the scalar facts behind Theorem A.22 for a pair (a, b) with |a|² + |b|² = 1 on the circle
(assembly of Theorem A.22, part 2; round 1, 30 Nov 2026; written by Claude, names checked against the Mathlib source of the build).

Paper (Appendix A.11 and Corollary 5.3). f = |a|² − |b|² on |w| = 1, c_E its top Fourier coefficient, γ = |c_E|/2,
G_± = exp⟨log((1 ± f)/2)⟩, P_± = G_± + γ²/G_±. Then c_E = 2 a_E ā_0 and a_E ā_0 + b_E b̄_0 = 0 (top coefficients of |a|² ± |b|²), and on an
extreme branch Jensen's formula gives {|a_0|², |a_E|²} = {G_+, γ²/G_+}, {|b_0|², |b_E|²} = {G_−, γ²/G_−} (Step 5).
The private moves of Step 2 are for ψ_θ = ½ cos(Ex + θ), i.e. for the target T_θ = 2 w^E ψ_θ = ½(e^{iθ} w^{2E} + e^{−iθ}).

Here, with ⟨·⟩ = `Real.circleAverage · 0 1` and z = e^{ix}:
  * `avg_prod`, `avg_top`: ⟨p(z) conj q(z) z̄^E⟩ = p_E conj q_0;
  * `fz a b z = |a(z)|² − |b(z)|²`, `cE a b = ⟨f(z) z̄^E⟩` (the top Fourier coefficient of f), `cE_eq`: c_E = 2 a_E ā_0,
    `unit_rel`: a_E ā_0 + b_E b̄_0 = 0;
  * `jensen_sum`: on an extreme branch, |p_0|² + |p_E|² = G + (|p_E||p_0|)²/G with G = exp⟨log |p|²⟩ (Mahler measure, using
    `ExtremeMax.Pin`, `Pout` and `RootFactor.coeff_zero_norm`);
  * `T E θ`, `T_mem`, `psi_T`, `coeff_T`: the target, T_θ ∈ W, ψ = ½ Re(e^{iθ} z^E) = ½ cos(Ex + θ) on the circle, its coefficients.
-/
import Mathlib
import ExtremeOnto
import CircleTools
import PrivateMove
import ReadoutRows
import ExtremeMax
import RootFactor

open Polynomial Metric ExtremeOnto CircleTools Complex

noncomputable section

namespace ExtremeFacts

local notation "cj" => starRingEnd ℂ

variable {E : ℕ}

/-! ## Averages of products -/

lemma avg_prod (p q : Fin (E + 1) → ℂ) (m : ℕ) :
    Real.circleAverage (fun z => (P E p).eval z * cj ((P E q).eval z) * cj z ^ m) 0 1 =
      ∑ j ∈ Finset.range (E + 1), ∑ k ∈ Finset.range (E + 1),
        (P E p).coeff j * cj ((P E q).coeff k) * (if j = k + m then 1 else 0) := by
  have hp : (P E p).natDegree < E + 1 := Nat.lt_succ_of_le (natDegree_P p)
  have hq : (P E q).natDegree < E + 1 := Nat.lt_succ_of_le (natDegree_P q)
  have hf : (fun z => (P E p).eval z * cj ((P E q).eval z) * cj z ^ m) = fun z =>
      ∑ j ∈ Finset.range (E + 1), ∑ k ∈ Finset.range (E + 1),
        ((P E p).coeff j * cj ((P E q).coeff k)) • (z ^ j * cj z ^ (k + m)) := by
    funext z
    rw [eval_eq_sum_range' hp, eval_eq_sum_range' hq, map_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [map_mul, map_pow, smul_eq_mul, pow_add]
    ring
  have hint : ∀ j k, CircleIntegrable (fun z : ℂ => ((P E p).coeff j * cj ((P E q).coeff k)) • (z ^ j * cj z ^ (k + m)))
      0 1 := fun j k => (continuous_const.smul (cont_mono j (k + m))).continuousOn.circleIntegrable'
  have hint2 : ∀ j, CircleIntegrable (fun z : ℂ => ∑ k ∈ Finset.range (E + 1),
      ((P E p).coeff j * cj ((P E q).coeff k)) • (z ^ j * cj z ^ (k + m))) 0 1 := fun j =>
    (continuous_finset_sum _ (fun k _ => continuous_const.smul (cont_mono j (k + m)))).continuousOn.circleIntegrable'
  rw [hf, Real.circleAverage_fun_sum (fun j _ => hint2 j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Real.circleAverage_fun_sum (fun k _ => hint j k)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Real.circleAverage_fun_smul, avg_mono, smul_eq_mul]

/-- **`⟨p(z) conj q(z) z̄^E⟩ = p_E conj q_0`.** -/
lemma avg_top (hE : 0 < E) (p q : Fin (E + 1) → ℂ) :
    Real.circleAverage (fun z => (P E p).eval z * cj ((P E q).eval z) * cj z ^ E) 0 1 = p (Fin.last E) * cj (q 0) := by
  rw [avg_prod, Finset.sum_eq_single E, Finset.sum_eq_single 0]
  · rw [if_pos (by omega), mul_one, coeff_P_last, ReadoutRows.coeff_P_zero]
  · intro k _ hk
    rw [if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro j hj hjE
    have := Finset.mem_range.mp hj
    exact Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero])
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

lemma avg_conj_pow (hE : 0 < E) : Real.circleAverage (fun z : ℂ => cj z ^ E) 0 1 = 0 := by
  have h := avg_mono 0 E
  simp only [pow_zero, one_mul] at h
  rw [h, if_neg (by omega)]

lemma cont_prod (p q : Fin (E + 1) → ℂ) (m : ℕ) :
    Continuous (fun z => (P E p).eval z * cj ((P E q).eval z) * cj z ^ m) :=
  ((Polynomial.continuous _).mul (continuous_conj.comp (Polynomial.continuous _))).mul (continuous_conj.pow m)

/-! ## f, c_E, and the relations of the top coefficients -/

/-- `f = |a|² − |b|²` on the circle. -/
def fz (a b : Fin (E + 1) → ℂ) (z : ℂ) : ℝ := Complex.normSq ((P E a).eval z) - Complex.normSq ((P E b).eval z)

/-- The top Fourier coefficient `c_E = ⟨f(z) z̄^E⟩` of `f`. -/
def cE (a b : Fin (E + 1) → ℂ) : ℂ := Real.circleAverage (fun z => (fz a b z : ℂ) * cj z ^ E) 0 1

lemma normSq_eq_mul (w : ℂ) : (Complex.normSq w : ℂ) = w * cj w := (Complex.mul_conj w).symm

/-- **`c_E = 2 a_E ā_0`.** -/
theorem cE_eq (hE : 0 < E) (a b : Fin (E + 1) → ℂ)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1) :
    cE a b = 2 * (a (Fin.last E) * cj (a 0)) := by
  unfold cE
  have hc : Set.EqOn (fun z => (fz a b z : ℂ) * cj z ^ E)
      (fun z => (2 : ℂ) • ((P E a).eval z * cj ((P E a).eval z) * cj z ^ E) - cj z ^ E) (sphere 0 |(1 : ℝ)|) := by
    intro z hz
    have h := hunit z (norm_of_mem hz)
    have hb : Complex.normSq ((P E b).eval z) = 1 - Complex.normSq ((P E a).eval z) := by linarith
    simp only [fz, hb, smul_eq_mul]
    push_cast
    rw [normSq_eq_mul]
    ring
  rw [Real.circleAverage_congr_sphere hc,
    Real.circleAverage_fun_sub ((continuous_const.smul (cont_prod a a E)).continuousOn.circleIntegrable')
      ((continuous_conj.pow E).continuousOn.circleIntegrable'),
    Real.circleAverage_fun_smul, avg_top hE, avg_conj_pow hE, smul_eq_mul, sub_zero]

/-- **`a_E ā_0 + b_E b̄_0 = 0`.** -/
theorem unit_rel (hE : 0 < E) (a b : Fin (E + 1) → ℂ)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1) :
    a (Fin.last E) * cj (a 0) + b (Fin.last E) * cj (b 0) = 0 := by
  rw [← avg_top hE a a, ← avg_top hE b b, ← Real.circleAverage_fun_add (cont_prod a a E).continuousOn.circleIntegrable'
    (cont_prod b b E).continuousOn.circleIntegrable']
  refine (Real.circleAverage_congr_sphere (f₂ := fun z => cj z ^ E) ?_).trans (avg_conj_pow hE)
  intro z hz
  have h := hunit z (norm_of_mem hz)
  have h' : (Complex.normSq ((P E a).eval z) : ℂ) + (Complex.normSq ((P E b).eval z) : ℂ) = 1 := by exact_mod_cast h
  rw [normSq_eq_mul, normSq_eq_mul] at h'
  simp only
  rw [← add_mul, h', one_mul]

/-! ## Jensen's formula on an extreme branch -/

/-- **Step 5 (Jensen):** on an extreme branch, `|p_0|² + |p_E|² = G + (|p_E| |p_0|)²/G` with `G = exp⟨log |p|²⟩`. -/
theorem jensen_sum (p : Fin (E + 1) → ℂ) (hpE : p (Fin.last E) ≠ 0) (hp0 : p 0 ≠ 0)
    (hext : (∀ z, (P E p).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E p).eval z = 0 → 1 < ‖z‖)) :
    Complex.normSq (p 0) + Complex.normSq (p (Fin.last E)) =
      Real.exp (Real.circleAverage (fun z => Real.log (Complex.normSq ((P E p).eval z))) 0 1) +
        (‖p (Fin.last E)‖ * ‖p 0‖) ^ 2 /
          Real.exp (Real.circleAverage (fun z => Real.log (Complex.normSq ((P E p).eval z))) 0 1) := by
  have hA0 : (P E p) ≠ 0 := P_ne_zero p hpE
  have hlc : (P E p).leadingCoeff = p (Fin.last E) := by
    rw [Polynomial.leadingCoeff, natDegree_P_eq p hpE, coeff_P_last]
  have hM : (P E p).mahlerMeasure = Real.exp (Real.circleAverage (fun z => Real.log ‖(P E p).eval z‖) 0 1) := by
    unfold Polynomial.mahlerMeasure Polynomial.logMahlerMeasure
    simp [hA0]
  have hG : Real.exp (Real.circleAverage (fun z => Real.log (Complex.normSq ((P E p).eval z))) 0 1) = (P E p).mahlerMeasure ^ 2 := by
    have hc : Set.EqOn (fun z => Real.log (Complex.normSq ((P E p).eval z))) (fun z => (2 : ℝ) • Real.log ‖(P E p).eval z‖)
        (sphere 0 |(1 : ℝ)|) := by
      intro z _
      simp only [smul_eq_mul]
      rw [Complex.normSq_eq_norm_sq, Real.log_pow]
      norm_num
    rw [Real.circleAverage_congr_sphere hc, Real.circleAverage_fun_smul, hM, smul_eq_mul,
      show (2 : ℝ) * Real.circleAverage (fun z => Real.log ‖(P E p).eval z‖) 0 1 =
        Real.circleAverage (fun z => Real.log ‖(P E p).eval z‖) 0 1 + Real.circleAverage (fun z => Real.log ‖(P E p).eval z‖) 0 1
        by ring, Real.exp_add, sq]
  have hMlc : (P E p).mahlerMeasure = ‖p (Fin.last E)‖ * ExtremeMax.Pout (P E p) := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlc]
    rfl
  have h0n : ‖p 0‖ = ‖p (Fin.last E)‖ * (ExtremeMax.Pin (P E p) * ExtremeMax.Pout (P E p)) := by
    have e := RootFactor.coeff_zero_norm (P E p)
    rw [ExtremeMax.prod_max_min, hlc, ReadoutRows.coeff_P_zero] at e
    exact e
  have hroot : ∀ z ∈ (P E p).roots, (P E p).eval z = 0 := fun z hz => (Polynomial.mem_roots hA0).mp hz
  have nE : 0 < ‖p (Fin.last E)‖ := norm_pos_iff.mpr hpE
  have n0 : 0 < ‖p 0‖ := norm_pos_iff.mpr hp0
  rw [hG, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rcases hext with hin | hout
  · have hPout : ExtremeMax.Pout (P E p) = 1 :=
      (ExtremeMax.Pout_spec (P E p)).2.mpr (fun z hz => (hin z (hroot z hz)).le)
    rw [hMlc, hPout, mul_one]
    field_simp
    ring
  · have hPin : ExtremeMax.Pin (P E p) = 1 :=
      (ExtremeMax.Pin_spec (P E p)).2.2.mpr (fun z hz => (hout z (hroot z hz)).le)
    rw [hPin, one_mul] at h0n
    rw [hMlc, ← h0n]
    field_simp

/-! ## The target `T_θ = ½(e^{iθ} w^{2E} + e^{−iθ})` -/

/-- `T_θ = 2 w^E ψ_θ` for `ψ_θ = ½ cos(Ex + θ)`. -/
def T (E : ℕ) (θ : ℝ) : ℂ[X] := C (Complex.exp (θ * I) / 2) * X ^ (E + E) + C (Complex.exp (-(θ * I)) / 2)

lemma conj_e (θ : ℝ) : cj (Complex.exp (θ * I)) = Complex.exp (-(θ * I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma conj_e' (θ : ℝ) : cj (Complex.exp (-(θ * I))) = Complex.exp (θ * I) := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma coeff_T (θ : ℝ) (n : ℕ) : (T E θ).coeff n =
    (if n = E + E then Complex.exp (θ * I) / 2 else 0) + (if n = 0 then Complex.exp (-(θ * I)) / 2 else 0) := by
  simp only [T, coeff_add, coeff_C_mul_X_pow, coeff_C]

/-- **`T_θ ∈ W`.** -/
lemma T_mem (θ : ℝ) : T E θ ∈ W E := by
  show (T E θ).natDegree ≤ E + E ∧ sharp (E + E) (T E θ) = T E θ
  refine ⟨(natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) (by simp)), ?_⟩
  unfold T sharp
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
    reflect_add, reflect_C_mul_X_pow, reflect_C, revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one,
    map_div₀ (starRingEnd ℂ) (Complex.exp (θ * I)) 2, map_div₀ (starRingEnd ℂ) (Complex.exp (-(θ * I))) 2,
    conj_e, conj_e', map_ofNat]
  ring

/-- **`ψ = ½ Re(e^{iθ} z^E)`** on the circle, i.e. `½ cos(Ex + θ)` at `z = e^{ix}`. -/
lemma psi_T (θ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    PrivateMove.psi E (T E θ) z = (Complex.exp (θ * I) * z ^ E).re / 2 := by
  have hz0 : (2 : ℂ) * z ^ E ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (ne_zero_of_norm hz))
  have hinv : cj z ^ E * z ^ E = 1 := by rw [← mul_pow, mul_comm, mul_conj_one hz, one_pow]
  have key : (T E θ).eval z / (2 * z ^ E) =
      (Complex.exp (θ * I) * z ^ E + cj (Complex.exp (θ * I) * z ^ E)) / 4 := by
    rw [div_eq_iff hz0]
    simp only [T, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [map_mul, map_pow, conj_e]
    linear_combination (-(Complex.exp (-(θ * I)) / 2)) * hinv
  unfold PrivateMove.psi
  rw [key, Complex.add_conj]
  have e : ((2 * (Complex.exp (θ * I) * z ^ E).re : ℝ) : ℂ) / 4 = (((Complex.exp (θ * I) * z ^ E).re / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re]

lemma psi_neg (T' : ℂ[X]) (z : ℂ) : PrivateMove.psi E (-T') z = -PrivateMove.psi E T' z := by
  unfold PrivateMove.psi
  rw [eval_neg, neg_div, Complex.neg_re]

end ExtremeFacts

#print axioms ExtremeFacts.cE_eq
#print axioms ExtremeFacts.unit_rel
#print axioms ExtremeFacts.jensen_sum
#print axioms ExtremeFacts.T_mem
#print axioms ExtremeFacts.psi_T
