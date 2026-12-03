/-
JensenBranch.lean — Corollary 5.3(ii) for the circuit, with every hypothesis of `QSPBranch.extreme_pi_ge` discharged
(round 2, 20 Nov 2026; round 1 compiled; written by Claude).

`QSPBranch.extreme_pi_ge` takes Jensen's formula (`|a_E|² = exp L₊`, `|b_E|² = exp L₋`), the relations `|a_E||a_0| = |b_E||b_0| = γ`,
`Π = |a_0|² + |a_E|² + |b_0|² + |b_E|²` and `L_f = log 4 + L₊ + L₋` as hypotheses. Here all four are proved for the circuit, with
    L_± = (2π)⁻¹ ∫₀^{2π} log ((1 ± f(x))/2) dx,     L_f = (2π)⁻¹ ∫₀^{2π} log (1 − f(x)²) dx:

  * `b_sq_on_circle`       |b(e^{ix})|² = (1 − f(x))/2 (the companion of `JensenCircuit.a_sq_on_circle`);
  * `two_avg_eq`           if |p(e^{ix})|² = g(x) on the circle, then 2 ⟨log |p|⟩_circle = (2π)⁻¹ ∫₀^{2π} log g (no integrability needed:
                           the integrands agree pointwise, and log 0 = 0 in Mathlib);
  * `intervalIntegrable_log`  log g is integrable over one period when g = |p(e^{ix})|² > 0 (continuity);
  * `jensen_state`, `jensen_integral`  |c_0(s)|² = exp ((2π)⁻¹ ∫ log g) when all roots of a_s lie in the closed unit disc;
  * `extreme_pi_ge_circuit`  **Corollary 5.3(ii) for the circuit**: if |f| < 1, c_E ≠ 0 and all roots of a and b lie in the closed unit
                           disc (the minimum-phase branch), then Π ≥ exp (L_f / 2);
  * `flipProb`, `total_flip_circuit`  the total flip Σ_l log 1/(1 − q_l) ≤ −L_f/2 on the same branch, independent of E.
Not covered here: the "all roots outside" extreme branch (it would use the reversed polynomials).
-/
import Mathlib
import PathStructure
import PathExpansion
import TopCoef
import QSPBranch
import Jensen
import JensenCircuit

open Finset Matrix PathStructure PathExpansion Polynomial Complex JensenCircuit

noncomputable section

namespace JensenBranch

/-- If `|p(e^{ix})|² = g(x)` on the circle, then `2 ⟨log ‖p‖⟩ = (2π)⁻¹ ∫₀^{2π} log g`. -/
lemma two_avg_eq (p : ℂ[X]) (g : ℝ → ℝ) (hg : ∀ x : ℝ, ‖p.eval (Complex.exp (x * I))‖ ^ 2 = g x) :
    2 * Real.circleAverage (fun z => Real.log ‖p.eval z‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (g x) := by
  have hpt : (fun x : ℝ => Real.log (g x)) = fun x => 2 * Real.log ‖p.eval (circleMap 0 1 x)‖ := by
    funext x
    rw [circleMap_zero_one, ← hg x, Real.log_pow]
    push_cast
    ring
  rw [hpt, intervalIntegral.integral_const_mul]
  unfold Real.circleAverage
  simp only [smul_eq_mul]
  ring

/-- `log g` is integrable over one period when `g = |p(e^{ix})|² > 0`. -/
lemma intervalIntegrable_log (p : ℂ[X]) (g : ℝ → ℝ) (hg : ∀ x : ℝ, ‖p.eval (Complex.exp (x * I))‖ ^ 2 = g x)
    (hpos : ∀ x, 0 < g x) :
    IntervalIntegrable (fun x => Real.log (g x)) MeasureTheory.volume 0 (2 * Real.pi) := by
  have hc : Continuous g := by
    have e : g = fun x : ℝ => ‖p.eval (Complex.exp (x * I))‖ ^ 2 := by funext x; exact (hg x).symm
    rw [e]
    exact ((p.continuous.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).norm).pow 2
  exact (hc.log (fun x => (hpos x).ne')).intervalIntegrable _ _

section circuit

variable (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 : Fin 2)

/-- The circuit's output `f(x)`, readout `z = (1, −1)`. -/
abbrev fOut (x : ℝ) : ℝ := (output (id : Fin 2 → Fin 2) ![1, -1] s0 (L + 1) W x).re

/-- **`|b(e^{ix})|² = (1 − f(x))/2`** for unitary gates. -/
theorem b_sq_on_circle (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : ℝ) :
    ‖(aPoly L W s0 1).eval (Complex.exp (x * I))‖ ^ 2 = (1 - fOut L W s0 x) / 2 := by
  have hph : ‖Complex.exp (-(((L + 1 : ℕ) : ℂ) * (I * x) / 2))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hψ : ‖circ (id : Fin 2 → Fin 2) (L + 1) W x 1 s0‖ = ‖(aPoly L W s0 1).eval (Complex.exp (x * I))‖ := by
    rw [circ_eq_eval, norm_mul, hph, one_mul]
  have hs := col_norm_sq _ (circ_mem (L + 1) W hW x) s0
  simp only [Fin.sum_univ_two] at hs
  rw [fOut, output_eq, Complex.ofReal_re, ← hψ]
  linarith

/-- Jensen at an extreme branch, for either component `a_s`. -/
theorem jensen_state (s : Fin 2) (h0 : stateCoeff W s0 s 0 ≠ 0) (hroots : ∀ z ∈ (aPoly L W s0 s).roots, ‖z‖ ≤ 1) :
    ‖stateCoeff W s0 s 0‖ ^ 2 =
      Real.exp (2 * Real.circleAverage (fun z => Real.log ‖(aPoly L W s0 s).eval z‖) 0 1) := by
  have hp : aPoly L W s0 s ≠ 0 := by
    intro hz
    apply h0
    rw [← leadingCoeff_aPoly L W s0 s h0, hz, leadingCoeff_zero]
  rw [← leadingCoeff_aPoly L W s0 s h0]
  exact Jensen.lc_sq_eq_exp _ hp hroots

/-- Jensen at an extreme branch, as the period average of `log g` with `g = |a_s|²` on the circle. -/
theorem jensen_integral (s : Fin 2) (g : ℝ → ℝ) (hg : ∀ x : ℝ, ‖(aPoly L W s0 s).eval (Complex.exp (x * I))‖ ^ 2 = g x)
    (h0 : stateCoeff W s0 s 0 ≠ 0) (hroots : ∀ z ∈ (aPoly L W s0 s).roots, ‖z‖ ≤ 1) :
    ‖stateCoeff W s0 s 0‖ ^ 2 = Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (g x)) := by
  rw [jensen_state L W s0 s h0 hroots, two_avg_eq _ g hg]

/-- **Corollary 5.3(ii) for the circuit.** On the minimum-phase branch (all roots of `a` and `b` in the closed unit disc), with
`|f| < 1` and `c_E ≠ 0`: `Π ≥ exp (L_f / 2)` with `L_f = (2π)⁻¹ ∫₀^{2π} log (1 − f²)`. -/
theorem extreme_pi_ge_circuit (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0)
    (ha : ∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) (hb : ∀ z ∈ (aPoly L W s0 1).roots, ‖z‖ ≤ 1)
    (hf : ∀ x : ℝ, |fOut L W s0 x| < 1) :
    Real.exp ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fOut L W s0 x ^ 2)) / 2) ≤ noFlipProd L W := by
  -- |a_E||a_0| = |b_E||b_0| = |c_E|/2
  obtain ⟨-, hγa, hγb⟩ :=
    QSPBranch.top_coef _ _ _ _ _ (TopCoef.orth_extreme L W (hW _) s0) (TopCoef.top_coeff_ab L W s0)
  have hcpos : 0 < ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2 :=
    half_pos (norm_pos_iff.mpr hc)
  have hAE : 0 < ‖stateCoeff W s0 0 0‖ := by
    rcases (norm_nonneg (stateCoeff W s0 0 0)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hγa; linarith
  have hBE : 0 < ‖stateCoeff W s0 1 0‖ := by
    rcases (norm_nonneg (stateCoeff W s0 1 0)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hγb; linarith
  -- |a|² = (1 + f)/2 and |b|² = (1 − f)/2 on the circle
  have hgp : ∀ x : ℝ, ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ ^ 2 = (1 + fOut L W s0 x) / 2 :=
    fun x => a_sq_on_circle L W s0 hW x
  have hgm : ∀ x : ℝ, ‖(aPoly L W s0 1).eval (Complex.exp (x * I))‖ ^ 2 = (1 - fOut L W s0 x) / 2 :=
    fun x => b_sq_on_circle L W s0 hW x
  -- Jensen
  have hGa := jensen_integral L W s0 0 _ hgp (norm_pos_iff.mp hAE) ha
  have hGb := jensen_integral L W s0 1 _ hgm (norm_pos_iff.mp hBE) hb
  -- Π = |a_0|² + |a_E|² + |b_0|² + |b_E|²
  have hPm : noFlipProd L W = ‖stateCoeff W s0 0 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 0 0‖ ^ 2 +
      ‖stateCoeff W s0 1 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 1 0‖ ^ 2 := by
    have hE := extreme_norm_one L W hW s0
    have h0 := extreme_norm_zero L W hW s0
    have hs := col_norm_sq _ (hW 0) s0
    simp only [Fin.sum_univ_two] at hE h0 hs
    linear_combination (-1 : ℝ) * hE - h0 - noFlipProd L W * hs
  -- L_f = log 4 + L₊ + L₋
  have hint_p := intervalIntegrable_log _ _ hgp (fun x => by have := abs_lt.mp (hf x); linarith)
  have hint_m := intervalIntegrable_log _ _ hgm (fun x => by have := abs_lt.mp (hf x); linarith)
  have hL := QSPBranch.avg_log_one_sub_sq (fOut L W s0) hf hint_p hint_m
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hLf : (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fOut L W s0 x ^ 2)) =
      Real.log 4 + (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 + fOut L W s0 x) / 2)) +
        (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 - fOut L W s0 x) / 2)) := by
    rw [hL]
    have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi
    linear_combination (Real.log 4) * h1
  exact QSPBranch.extreme_pi_ge hAE hBE hγa hγb hGa hGb hPm hLf

/-- The flip probability `q_l = 1 − ‖W_l[0,0]‖²` of middle gate `l`. -/
def flipProb (l : Fin L) : ℝ := 1 - ‖W l.castSucc.succ 0 0‖ ^ 2

/-- **Corollary 5.3(ii), total flip, for the circuit.** On the minimum-phase branch, with `|f| < 1` and `c_E ≠ 0`:
`Σ_l log 1/(1 − q_l) ≤ −L_f/2 = ½ (2π)⁻¹ ∫₀^{2π} log 1/(1 − f²)`, independent of `E`. -/
theorem total_flip_circuit (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0)
    (ha : ∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) (hb : ∀ z ∈ (aPoly L W s0 1).roots, ‖z‖ ≤ 1)
    (hf : ∀ x : ℝ, |fOut L W s0 x| < 1) :
    ∑ l, Real.log (1 - flipProb L W l)⁻¹ ≤
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fOut L W s0 x ^ 2)) / 2) := by
  have hPi := extreme_pi_ge_circuit L W s0 hW hc ha hb hf
  have hprod : ∏ l, (1 - flipProb L W l) = noFlipProd L W := by simp [flipProb, noFlipProd]
  have hpos : 0 < noFlipProd L W := lt_of_lt_of_le (Real.exp_pos _) hPi
  have h0 : ∀ l, 0 ≤ flipProb L W l := by
    intro l
    have hs := col_norm_sq _ (hW l.castSucc.succ) 0
    simp only [Fin.sum_univ_two] at hs
    unfold flipProb
    nlinarith [sq_nonneg ‖W l.castSucc.succ 1 0‖]
  have h1 : ∀ l, flipProb L W l < 1 := by
    intro l
    by_contra h
    push_neg at h
    have hx : ‖W l.castSucc.succ 0 0‖ ^ 2 = 0 := by
      unfold flipProb at h
      nlinarith [sq_nonneg ‖W l.castSucc.succ 0 0‖]
    have hz : noFlipProd L W = 0 := by
      unfold noFlipProd
      exact Finset.prod_eq_zero (Finset.mem_univ l) hx
    linarith
  exact QSPBranch.flip_energy_bound (flipProb L W) h0 h1 _ (by rw [hprod]; exact hPi)

end circuit

end JensenBranch

#print axioms JensenBranch.two_avg_eq
#print axioms JensenBranch.intervalIntegrable_log
#print axioms JensenBranch.b_sq_on_circle
#print axioms JensenBranch.jensen_state
#print axioms JensenBranch.jensen_integral
#print axioms JensenBranch.extreme_pi_ge_circuit
#print axioms JensenBranch.total_flip_circuit
