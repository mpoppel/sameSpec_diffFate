/-
CircleTools.lean — polynomials on the unit circle, for the proof of Theorem A.22 (round 1, 30 Nov 2026; written by Claude,
names checked against the Mathlib source of the build).

Paper (Appendix A.11). On |w| = 1: conj p = w^{−E} p^♯ (Step 0), so S_a δa = a^♯ δa + a δa^♯ = 2 w^E Re(ā δa) there; the norm of a move
is ‖δa‖² = ⟨|δa|²⟩ (Step 3, Parseval). Averages ⟨·⟩ are Mathlib's `Real.circleAverage · 0 1`, i.e. (2π)⁻¹ ∫₀^{2π} · (e^{ix}) dx.

  * `conj_eq_inv`: conj z = z⁻¹ on |z| = 1;
  * `eval_sharp_circle`: p^♯(z) = z^N conj p(z) on |z| = 1 (natDegree p ≤ N);
  * `Sa_circle`: (S_a δ)(z) = 2 z^E Re(conj a(z) · δ(z)) on |z| = 1, so `ExtremeOnto.allowed` is the paper's 𝒜(a, b)
    (`allowed_iff`: S_a δa + S_b δb = 0 iff Re(ā δa + b̄ δb) ≡ 0 on the circle);
  * `avg_mono`: ⟨z^j z̄^k⟩ = δ_{jk} (mean-value property for z^n);
  * `parseval`: ⟨|p|²⟩ = Σ_{j ≤ N} |p_j|², and `parseval_P`: ⟨|δ(z)|²⟩ = Σ_k |δ_k|² for a coefficient vector.
-/
import Mathlib
import ExtremeOnto

open Polynomial Metric ExtremeOnto

noncomputable section

namespace CircleTools

local notation "cj" => starRingEnd ℂ

lemma norm_of_mem {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |(1 : ℝ)|) : ‖z‖ = 1 := by
  simpa using hz

lemma mul_conj_one {z : ℂ} (hz : ‖z‖ = 1) : z * cj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : cj z = z⁻¹ := eq_inv_of_mul_eq_one_right (mul_conj_one hz)

lemma ne_zero_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

/-- **`p^♯(z) = z^N conj p(z)` on the unit circle.** -/
lemma eval_sharp_circle {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) {z : ℂ} (hz : ‖z‖ = 1) :
    (sharp N p).eval z = z ^ N * cj (p.eval z) := by
  have hz0 := ne_zero_of_norm hz
  have hcz0 : cj z ≠ 0 := by rw [conj_eq_inv hz]; exact inv_ne_zero hz0
  haveI : Invertible (cj z) := invertibleOfNonzero hcz0
  have key := eval₂_reflect_mul_pow (RingHom.id ℂ) (cj z) N (p.map cj) (natDegree_map_le.trans hp)
  have hR : eval₂ (RingHom.id ℂ) (cj z) (p.map cj) = cj (p.eval z) := by
    show (p.map cj).eval (cj z) = _
    rw [eval_map_conj, Complex.conj_conj]
  rw [hR, invOf_eq_inv, conj_eq_inv hz, inv_inv] at key
  have hS : (sharp N p).eval z = eval₂ (RingHom.id ℂ) z (reflect N (p.map cj)) := rfl
  have hcz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
  rw [hS, ← key]
  calc eval₂ (RingHom.id ℂ) z (reflect N (p.map cj))
        = eval₂ (RingHom.id ℂ) z (reflect N (p.map cj)) * (z⁻¹ * z) ^ N := by rw [hcz, one_pow, mul_one]
    _ = z ^ N * (eval₂ (RingHom.id ℂ) z (reflect N (p.map cj)) * z⁻¹ ^ N) := by ring

/-- **`(S_a δ)(z) = 2 z^E Re(conj a(z) δ(z))` on the unit circle.** -/
lemma Sa_circle {E : ℕ} (a δ : Fin (E + 1) → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (Sa a δ).eval z = 2 * z ^ E * ((cj ((P E a).eval z) * (P E δ).eval z).re : ℂ) := by
  rw [Sa_apply, eval_add, eval_mul, eval_mul, eval_sharp_circle (natDegree_P a) hz,
    eval_sharp_circle (natDegree_P δ) hz, Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
  ring

/-! ## Averages of monomials -/

lemma avg_pow (n : ℕ) (hn : 0 < n) : Real.circleAverage (fun z : ℂ => z ^ n) 0 1 = 0 := by
  rw [DiffContOnCl.circleAverage ((differentiable_pow n).diffContOnCl)]
  exact zero_pow hn.ne'

lemma cont_mono (j k : ℕ) : Continuous (fun z : ℂ => z ^ j * cj z ^ k) :=
  (continuous_pow j).mul (Complex.continuous_conj.pow k)

/-- **`⟨z^j z̄^k⟩ = δ_{jk}`** on the unit circle. -/
lemma avg_mono (j k : ℕ) : Real.circleAverage (fun z : ℂ => z ^ j * cj z ^ k) 0 1 = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with h | h | h
  · rw [if_neg h.ne]
    have hc : Set.EqOn (fun z : ℂ => z ^ j * cj z ^ k) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun z : ℂ => z ^ (k - j))
        (sphere 0 |(1 : ℝ)|) := by
      intro z hz
      have hzz := mul_conj_one (norm_of_mem hz)
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_pow]
      calc z ^ j * cj z ^ k = z ^ j * (cj z ^ (k - j) * cj z ^ j) := by
            rw [← pow_add, Nat.sub_add_cancel h.le]
        _ = cj z ^ (k - j) * (z * cj z) ^ j := by ring
        _ = cj z ^ (k - j) := by rw [hzz, one_pow, mul_one]
    rw [Real.circleAverage_congr_sphere hc,
      ContinuousLinearMap.circleAverage_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        ((continuous_pow _).continuousOn.circleIntegrable')]
    simp [avg_pow (k - j) (by omega)]
  · rw [if_pos h, h]
    have hc : Set.EqOn (fun z : ℂ => z ^ k * cj z ^ k) (fun _ => (1 : ℂ)) (sphere 0 |(1 : ℝ)|) := by
      intro z hz
      simp only
      rw [← mul_pow, mul_conj_one (norm_of_mem hz), one_pow]
    rw [Real.circleAverage_congr_sphere hc, Real.circleAverage_const]
  · rw [if_neg h.ne']
    have hc : Set.EqOn (fun z : ℂ => z ^ j * cj z ^ k) (fun z : ℂ => z ^ (j - k)) (sphere 0 |(1 : ℝ)|) := by
      intro z hz
      have hzz := mul_conj_one (norm_of_mem hz)
      simp only
      calc z ^ j * cj z ^ k = (z ^ (j - k) * z ^ k) * cj z ^ k := by rw [← pow_add, Nat.sub_add_cancel h.le]
        _ = z ^ (j - k) * (z * cj z) ^ k := by ring
        _ = z ^ (j - k) := by rw [hzz, one_pow, mul_one]
    rw [Real.circleAverage_congr_sphere hc, avg_pow (j - k) (by omega)]

/-! ## Parseval for polynomials -/

/-- **Parseval:** `⟨p · conj p⟩ = Σ_{j ≤ N} p_j conj p_j` for `natDegree p ≤ N`. -/
lemma parseval_C {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    Real.circleAverage (fun z => p.eval z * cj (p.eval z)) 0 1 =
      ∑ j ∈ Finset.range (N + 1), p.coeff j * cj (p.coeff j) := by
  have hlt : p.natDegree < N + 1 := Nat.lt_succ_of_le hp
  have hf : (fun z => p.eval z * cj (p.eval z)) = fun z => ∑ j ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.range (N + 1), (p.coeff j * cj (p.coeff k)) • (z ^ j * cj z ^ k) := by
    funext z
    rw [eval_eq_sum_range' hlt, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [map_mul, map_pow, smul_eq_mul]
    ring
  have hint : ∀ j k, CircleIntegrable (fun z : ℂ => (p.coeff j * cj (p.coeff k)) • (z ^ j * cj z ^ k)) 0 1 :=
    fun j k => (continuous_const.smul (cont_mono j k)).continuousOn.circleIntegrable'
  have hint2 : ∀ j, CircleIntegrable (fun z : ℂ => ∑ k ∈ Finset.range (N + 1),
      (p.coeff j * cj (p.coeff k)) • (z ^ j * cj z ^ k)) 0 1 := fun j =>
    (continuous_finset_sum _ (fun k _ => continuous_const.smul (cont_mono j k))).continuousOn.circleIntegrable'
  rw [hf, Real.circleAverage_fun_sum (fun j _ => hint2 j)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hterm : ∀ k, Real.circleAverage (fun z => (p.coeff j * cj (p.coeff k)) • (z ^ j * cj z ^ k)) 0 1 =
      if j = k then p.coeff j * cj (p.coeff k) else 0 := fun k => by
    rw [Real.circleAverage_fun_smul, avg_mono, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Real.circleAverage_fun_sum (fun k _ => hint j k)]
  simp only [hterm]
  rw [Finset.sum_ite_eq, if_pos hj]

/-- **Parseval**, real form: `⟨|p|²⟩ = Σ_{j ≤ N} |p_j|²`. -/
theorem parseval {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    Real.circleAverage (fun z => Complex.normSq (p.eval z)) 0 1 =
      ∑ j ∈ Finset.range (N + 1), Complex.normSq (p.coeff j) := by
  have hcont : Continuous (fun z => Complex.normSq (p.eval z)) :=
    Complex.continuous_normSq.comp (Polynomial.continuous p)
  have h := ContinuousLinearMap.circleAverage_comp_comm Complex.ofRealCLM hcont.continuousOn.circleIntegrable'
    (c := 0) (R := 1)
  have e : (Complex.ofRealCLM ∘ fun z => Complex.normSq (p.eval z)) = fun z => p.eval z * cj (p.eval z) := by
    funext z
    simp [Complex.mul_conj]
  rw [e, parseval_C hp] at h
  have h2 : ((∑ j ∈ Finset.range (N + 1), Complex.normSq (p.coeff j) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (N + 1), p.coeff j * cj (p.coeff j) := by
    push_cast
    exact Finset.sum_congr rfl (fun j _ => by rw [Complex.mul_conj])
  rw [← h2, Complex.ofRealCLM_apply] at h
  exact_mod_cast h.symm

/-- **Parseval** for a coefficient vector: `⟨|δ(z)|²⟩ = Σ_k |δ_k|²`. -/
theorem parseval_P {E : ℕ} (δ : Fin (E + 1) → ℂ) :
    Real.circleAverage (fun z => Complex.normSq ((P E δ).eval z)) 0 1 = ∑ k, Complex.normSq (δ k) := by
  rw [parseval (natDegree_P δ), Finset.sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [coeff_P])

/-! ## The allowed space on the circle -/

/-- The polynomial `S_a δa + S_b δb` vanishes iff `Re(ā δa + b̄ δb) ≡ 0` on the unit circle: `allowed` is the paper's 𝒜(a, b). -/
theorem allowed_iff {E : ℕ} (a b : Fin (E + 1) → ℂ) (v : (Fin (E + 1) → ℂ) × (Fin (E + 1) → ℂ)) :
    v ∈ allowed a b ↔ ∀ z : ℂ, ‖z‖ = 1 →
      (cj ((P E a).eval z) * (P E v.1).eval z + cj ((P E b).eval z) * (P E v.2).eval z).re = 0 := by
  have hT : ∀ z : ℂ, ‖z‖ = 1 → (Tab a b v).eval z =
      2 * z ^ E * ((cj ((P E a).eval z) * (P E v.1).eval z + cj ((P E b).eval z) * (P E v.2).eval z).re : ℂ) := by
    intro z hz
    simp only [Tab, LinearMap.coprod_apply, eval_add, Sa_circle a v.1 hz, Sa_circle b v.2 hz, Complex.add_re]
    push_cast
    ring
  constructor
  · intro hv z hz
    have h0 : Tab a b v = 0 := hv
    have := hT z hz
    rw [h0, eval_zero] at this
    have hz0 : (2 : ℂ) * z ^ E ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (ne_zero_of_norm hz))
    exact_mod_cast (mul_eq_zero.mp this.symm).resolve_left hz0
  · intro h
    show Tab a b v = 0
    have hW : Tab a b v ∈ W E := by
      simp only [Tab, LinearMap.coprod_apply]
      exact add_mem (range_le a (LinearMap.mem_range_self _ v.1)) (range_le b (LinearMap.mem_range_self _ v.2))
    have hdeg : (Tab a b v).natDegree ≤ E + E := hW.1
    have hpar := parseval hdeg
    have hzero : Real.circleAverage (fun z => Complex.normSq ((Tab a b v).eval z)) 0 1 = 0 := by
      have hc : Set.EqOn (fun z => Complex.normSq ((Tab a b v).eval z)) (fun _ => (0 : ℝ)) (sphere 0 |(1 : ℝ)|) := by
        intro z hz
        have hz1 := norm_of_mem hz
        simp only
        rw [hT z hz1, h z hz1]
        simp
      rw [Real.circleAverage_congr_sphere hc, Real.circleAverage_const]
    rw [hzero] at hpar
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hpar.symm
    ext n
    rw [coeff_zero]
    by_cases hn : n ≤ E + E
    · exact Complex.normSq_eq_zero.mp (hall n (Finset.mem_range.mpr (by omega)))
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

end CircleTools

#print axioms CircleTools.eval_sharp_circle
#print axioms CircleTools.allowed_iff
#print axioms CircleTools.avg_mono
#print axioms CircleTools.parseval_P
