/-
PrivateMove.lean — Steps 1–3 of the proof of Theorem A.22: the private move and its cost (round 1, 30 Nov 2026; written by
Claude, names checked against the Mathlib source of the build).

Paper (Appendix A.11). For a real trigonometric polynomial ψ of degree ≤ E (here given by the polynomial T = 2 w^E ψ of `ExtremeOnto.W`)
there is δa of degree ≤ E with Re(ā δa) = ψ on |w| = 1 and
    ‖δa‖² ≤ ⟨ψ²/|a|²⟩ + max|a|² · Var(ψ/|a|²)                                                       (Steps 2–3),
when a has all its roots outside the closed disc; when all roots are inside the open disc, apply this to a^♯ (Step 1).
Step 2 writes δa = a S[u_a] with u_a = ψ/|a|², S[u] = u + iHu; Step 3 uses |S[u]|² = u² + (Hu)² and ⟨(Hu)²⟩ = Var u (Parseval).

Here no Fourier series are used: with δa from `ExtremeOnto.onto`, normalised so that h = δa/a has Im h(0) = 0, the mean-value
property (`DiffContOnCl.circleAverage`) for h and h·h gives ⟨Re h⟩ = h(0), ⟨Re(h²)⟩ = h(0)², hence ⟨(Im h)²⟩ = Var(Re h); and
Re h = ψ/|a|² on the circle (h = S[u_a]). With Parseval (`CircleTools.parseval_P`):
  * `psi E T z = Re(T(z)/(2 z^E))`, which is Re(ā δa) on the circle when S_a δa = T (`re_eq_psi`);
  * `move_out`: roots of a outside the closed disc;
  * `move_in`: roots of a inside the open disc (via a^♯, `P_rev`, `Sa_rev`), needs a_0 ≠ 0;
  * `private_move`: **Steps 1–3** on an extreme branch: ∃ δa with S_a δa = T and
        Σ_k |δa_k|² ≤ ⟨ψ²/|a|²⟩ + M (⟨(ψ/|a|²)²⟩ − ⟨ψ/|a|²⟩²)   for every M ≥ max_{|z|=1} |a(z)|².
-/
import Mathlib
import ExtremeOnto
import CircleTools

open Polynomial Metric ExtremeOnto CircleTools

noncomputable section

namespace PrivateMove

local notation "cj" => starRingEnd ℂ

variable {E : ℕ}

/-- `ψ(z) = Re(T(z)/(2 z^E))`: the real trigonometric polynomial of `T ∈ W` on the circle. -/
def psi (E : ℕ) (T : ℂ[X]) (z : ℂ) : ℝ := (T.eval z / (2 * z ^ E)).re

/-- `Re(conj a(z) δ(z)) = ψ(z)` on the circle when `S_a δ = T`. -/
lemma re_eq_psi (a δ : Fin (E + 1) → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (cj ((P E a).eval z) * (P E δ).eval z).re = psi E (Sa a δ) z := by
  have hz0 : (2 : ℂ) * z ^ E ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (ne_zero_of_norm hz))
  rw [psi, Sa_circle a δ hz, mul_div_cancel_left₀ _ hz0, Complex.ofReal_re]

lemma psi_formula (a δ : Fin (E + 1) → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    psi E (Sa a δ) z = ((P E a).eval z).re * ((P E δ).eval z).re + ((P E a).eval z).im * ((P E δ).eval z).im := by
  rw [← re_eq_psi a δ hz, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ## Roots outside the closed disc -/

/-- `h = δ/a`. -/
def hq (δ a : Fin (E + 1) → ℂ) (z : ℂ) : ℂ := (P E δ).eval z / (P E a).eval z

/-- **Steps 2–3** when `a` has no zero in the closed unit disc. -/
theorem move_out (a : Fin (E + 1) → ℂ) (haE : a (Fin.last E) ≠ 0)
    (hout : ∀ z : ℂ, ‖z‖ ≤ 1 → (P E a).eval z ≠ 0) (T : ℂ[X]) (hT : T ∈ W E) (M : ℝ)
    (hM : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) ≤ M) :
    ∃ δ, Sa a δ = T ∧ ∑ k, Complex.normSq (δ k) ≤
      Real.circleAverage (fun z => psi E T z ^ 2 / Complex.normSq ((P E a).eval z)) 0 1 +
        M * (Real.circleAverage (fun z => (psi E T z / Complex.normSq ((P E a).eval z)) ^ 2) 0 1 -
          (Real.circleAverage (fun z => psi E T z / Complex.normSq ((P E a).eval z)) 0 1) ^ 2) := by
  have hext : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖) :=
    Or.inr (fun z hz => by
      by_contra h
      exact hout z (not_lt.mp h) hz)
  obtain ⟨δp, hδp⟩ := onto a haE hext T hT
  set r : ℝ := ((P E δp).eval 0 / (P E a).eval 0).im with hr
  set δ := δp - r • (Complex.I • a) with hδdef
  have hk : Complex.I • a ∈ LinearMap.ker (Sa a) := by
    rw [ker_Sa a haE hext]
    exact Submodule.mem_span_singleton_self _
  have hSδ : Sa a δ = T := by
    rw [hδdef, map_sub, map_smul, LinearMap.mem_ker.mp hk, smul_zero, sub_zero, hδp]
  refine ⟨δ, hSδ, ?_⟩
  -- the polynomial of δ
  have hI : P E (Complex.I • a) = C Complex.I * P E a := by
    rw [← smul_eq_C_mul, P_apply, P_apply]
    exact map_smul (Polynomial.ofFn (E + 1)) Complex.I a
  have hev : ∀ z, (P E δ).eval z = (P E δp).eval z - (r : ℂ) * Complex.I * (P E a).eval z := by
    intro z
    rw [hδdef, map_sub, map_smul, eval_sub, eval_smul, hI, eval_mul, eval_C, Complex.real_smul]
    ring
  -- h = δ/a and the mean-value property
  set h : ℂ → ℂ := hq δ a with hhdef
  have hA0 : (P E a).eval 0 ≠ 0 := hout 0 (by simp)
  have hAz : ∀ z : ℂ, ‖z‖ = 1 → (P E a).eval z ≠ 0 := fun z hz => hout z hz.le
  have hh0 : (h 0).im = 0 := by
    show ((P E δ).eval 0 / (P E a).eval 0).im = 0
    rw [hev, sub_div, mul_div_assoc, div_self hA0, mul_one, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one, ← hr, sub_self]
  have hdiff : DifferentiableOn ℂ h (closedBall 0 1) := fun z hz =>
    (show DifferentiableAt ℂ (fun y => (P E δ).eval y / (P E a).eval y) z from
      ((P E δ).differentiableAt).div ((P E a).differentiableAt) (hout z (by simpa using hz))).differentiableWithinAt
  have hdiff2 : DifferentiableOn ℂ (fun z => h z * h z) (closedBall 0 1) := hdiff.mul hdiff
  have hcl : closure (ball (0 : ℂ) |(1 : ℝ)|) = closedBall 0 1 := by
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
  have hmv1 : Real.circleAverage h 0 1 = h 0 :=
    (DifferentiableOn.diffContOnCl (by rw [hcl]; exact hdiff)).circleAverage
  have hmv2 : Real.circleAverage (fun z => h z * h z) 0 1 = h 0 * h 0 :=
    (DifferentiableOn.diffContOnCl (by rw [hcl]; exact hdiff2)).circleAverage
  -- continuity on the circle
  have hcont : ContinuousOn h (sphere 0 1) := hdiff.continuousOn.mono sphere_subset_closedBall
  have hcont2 : ContinuousOn (fun z => h z * h z) (sphere 0 1) := hcont.mul hcont
  have cre : ContinuousOn (fun z => (h z).re) (sphere 0 1) := Complex.continuous_re.comp_continuousOn hcont
  have cim : ContinuousOn (fun z => (h z).im) (sphere 0 1) := Complex.continuous_im.comp_continuousOn hcont
  have cA : Continuous (fun z => Complex.normSq ((P E a).eval z)) :=
    Complex.continuous_normSq.comp (Polynomial.continuous _)
  -- real parts of the mean values
  have hre1 : Real.circleAverage (fun z => (h z).re) 0 1 = (h 0).re := by
    have e := ContinuousLinearMap.circleAverage_comp_comm Complex.reCLM (hcont.circleIntegrable zero_le_one)
    rw [hmv1, Complex.reCLM_apply] at e
    rw [← e]
    rfl
  have hre2 : Real.circleAverage (fun z => (h z * h z).re) 0 1 = (h 0).re ^ 2 := by
    have e := ContinuousLinearMap.circleAverage_comp_comm Complex.reCLM (hcont2.circleIntegrable zero_le_one)
    rw [hmv2, Complex.reCLM_apply, Complex.mul_re, hh0] at e
    rw [show (h 0).re ^ 2 = (h 0).re * (h 0).re - 0 * 0 by ring, ← e]
    rfl
  -- ⟨(Im h)²⟩ = ⟨(Re h)²⟩ − ⟨Re h⟩²
  have hvar : Real.circleAverage (fun z => (h z).im ^ 2) 0 1 =
      Real.circleAverage (fun z => (h z).re ^ 2) 0 1 - (Real.circleAverage (fun z => (h z).re) 0 1) ^ 2 := by
    have e : (fun z => (h z).im ^ 2) = fun z => (h z).re ^ 2 - (h z * h z).re := by
      funext z
      rw [Complex.mul_re]
      ring
    have c2 : ContinuousOn (fun z => (h z * h z).re) (sphere 0 1) := Complex.continuous_re.comp_continuousOn hcont2
    rw [e, Real.circleAverage_fun_sub ((cre.pow 2).circleIntegrable zero_le_one) (c2.circleIntegrable zero_le_one),
      hre2, hre1]
  -- Re h = ψ/|a|² on the circle
  have hreu : ∀ z : ℂ, ‖z‖ = 1 → (h z).re = psi E T z / Complex.normSq ((P E a).eval z) := by
    intro z hz
    show ((P E δ).eval z / (P E a).eval z).re = _
    rw [Complex.div_re, ← hSδ, psi_formula a δ hz]
    ring
  -- the cost
  have hsplit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E δ).eval z) =
      Complex.normSq ((P E a).eval z) * (h z).re ^ 2 + Complex.normSq ((P E a).eval z) * (h z).im ^ 2 := by
    intro z hz
    have hD : (P E δ).eval z = (P E a).eval z * h z := by
      show _ = _ * ((P E δ).eval z / (P E a).eval z)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hAz z hz)]
    rw [hD, Complex.normSq_mul, Complex.normSq_apply (h z)]
    ring
  have i1 : CircleIntegrable (fun z => Complex.normSq ((P E a).eval z) * (h z).re ^ 2) 0 1 :=
    (cA.continuousOn.mul (cre.pow 2)).circleIntegrable zero_le_one
  have i2 : CircleIntegrable (fun z => Complex.normSq ((P E a).eval z) * (h z).im ^ 2) 0 1 :=
    (cA.continuousOn.mul (cim.pow 2)).circleIntegrable zero_le_one
  have i3 : CircleIntegrable (fun z => M * (h z).im ^ 2) 0 1 :=
    ((continuous_const.continuousOn).mul (cim.pow 2)).circleIntegrable zero_le_one
  have hcost : Real.circleAverage (fun z => Complex.normSq ((P E δ).eval z)) 0 1 =
      Real.circleAverage (fun z => Complex.normSq ((P E a).eval z) * (h z).re ^ 2) 0 1 +
        Real.circleAverage (fun z => Complex.normSq ((P E a).eval z) * (h z).im ^ 2) 0 1 := by
    rw [← Real.circleAverage_fun_add i1 i2]
    exact Real.circleAverage_congr_sphere (fun z hz => hsplit z (norm_of_mem hz))
  have hterm1 : Real.circleAverage (fun z => Complex.normSq ((P E a).eval z) * (h z).re ^ 2) 0 1 =
      Real.circleAverage (fun z => psi E T z ^ 2 / Complex.normSq ((P E a).eval z)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz1 := norm_of_mem hz
    have hn : Complex.normSq ((P E a).eval z) ≠ 0 := (Complex.normSq_pos.mpr (hAz z hz1)).ne'
    simp only
    rw [hreu z hz1]
    field_simp
  have hterm2 : Real.circleAverage (fun z => Complex.normSq ((P E a).eval z) * (h z).im ^ 2) 0 1 ≤
      M * Real.circleAverage (fun z => (h z).im ^ 2) 0 1 := by
    have e : Real.circleAverage (fun z => M * (h z).im ^ 2) 0 1 = M * Real.circleAverage (fun z => (h z).im ^ 2) 0 1 :=
      Real.circleAverage_fun_smul (a := M) (f := fun z => (h z).im ^ 2)
    rw [← e]
    exact Real.circleAverage_mono i2 i3 (fun z hz =>
      mul_le_mul_of_nonneg_right (hM z (norm_of_mem hz)) (sq_nonneg _))
  have hu1 : Real.circleAverage (fun z => (h z).re) 0 1 =
      Real.circleAverage (fun z => psi E T z / Complex.normSq ((P E a).eval z)) 0 1 :=
    Real.circleAverage_congr_sphere (fun z hz => hreu z (norm_of_mem hz))
  have hu2 : Real.circleAverage (fun z => (h z).re ^ 2) 0 1 =
      Real.circleAverage (fun z => (psi E T z / Complex.normSq ((P E a).eval z)) ^ 2) 0 1 :=
    Real.circleAverage_congr_sphere (fun z hz => by rw [hreu z (norm_of_mem hz)])
  rw [← parseval_P δ, hcost, hterm1]
  have h2 := hterm2
  rw [hvar, hu1, hu2] at h2
  linarith

/-! ## Roots inside the open disc: reflect -/

/-- The coefficient vector of `a^♯`. -/
def rev (a : Fin (E + 1) → ℂ) : Fin (E + 1) → ℂ := fun k => cj (a (Fin.rev k))

lemma P_rev (a : Fin (E + 1) → ℂ) : P E (rev a) = sharp E (P E a) := by
  ext n
  rw [coeff_sharp]
  by_cases hn : n ≤ E
  · rw [revAt_le hn]
    have h1 : n < E + 1 := by omega
    have h2 : E - n < E + 1 := by omega
    rw [P_apply (rev a), ofFn_coeff_eq_val_of_lt _ h1, P_apply a, ofFn_coeff_eq_val_of_lt _ h2]
    simp only [rev]
    congr 2
    apply Fin.ext
    have := Fin.add_rev_cast (⟨n, h1⟩ : Fin (E + 1))
    simp only at this ⊢
    omega
  · rw [revAt_eq_self_of_lt (by omega), P_apply (rev a), P_apply a, ofFn_coeff_eq_zero_of_ge _ (by omega),
      ofFn_coeff_eq_zero_of_ge _ (by omega), map_zero]

lemma rev_rev (a : Fin (E + 1) → ℂ) : rev (rev a) = a := by
  funext k
  simp [rev]

/-- `S_{a^♯}(δ^♯) = S_a δ`. -/
lemma Sa_rev (a δ : Fin (E + 1) → ℂ) : Sa (rev a) (rev δ) = Sa a δ := by
  rw [Sa_apply, Sa_apply, P_rev, P_rev, sharp_sharp, sharp_sharp]
  ring

lemma norm_rev (δ : Fin (E + 1) → ℂ) : ∑ k, Complex.normSq (rev δ k) = ∑ k, Complex.normSq (δ k) := by
  simp only [rev, Complex.normSq_conj]
  exact Equiv.sum_comp Fin.revPerm (fun k => Complex.normSq (δ k))

lemma normSq_rev_circle (a : Fin (E + 1) → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq ((P E (rev a)).eval z) = Complex.normSq ((P E a).eval z) := by
  rw [P_rev, eval_sharp_circle (natDegree_P a) hz, Complex.normSq_mul, Complex.normSq_conj, map_pow,
    Complex.normSq_eq_norm_sq z, hz, one_pow, one_pow, one_mul]

/-- **Steps 1–3** when all roots of `a` lie in the open unit disc (and `a_0 ≠ 0`). -/
theorem move_in (a : Fin (E + 1) → ℂ) (haE : a (Fin.last E) ≠ 0) (ha0 : a 0 ≠ 0)
    (hin : ∀ z, (P E a).eval z = 0 → ‖z‖ < 1) (T : ℂ[X]) (hT : T ∈ W E) (M : ℝ)
    (hM : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) ≤ M) :
    ∃ δ, Sa a δ = T ∧ ∑ k, Complex.normSq (δ k) ≤
      Real.circleAverage (fun z => psi E T z ^ 2 / Complex.normSq ((P E a).eval z)) 0 1 +
        M * (Real.circleAverage (fun z => (psi E T z / Complex.normSq ((P E a).eval z)) ^ 2) 0 1 -
          (Real.circleAverage (fun z => psi E T z / Complex.normSq ((P E a).eval z)) 0 1) ^ 2) := by
  have hE' : rev a (Fin.last E) ≠ 0 := by
    simp only [rev, Fin.rev_last]
    simpa using ha0
  have hout' : ∀ z : ℂ, ‖z‖ ≤ 1 → (P E (rev a)).eval z ≠ 0 := by
    intro z hz hz0
    rw [P_rev] at hz0
    obtain ⟨hzne, hroot⟩ := sharp_root (P E a) (natDegree_P a) (by rw [coeff_P_last]; exact haE) hz0
    have h1 := hin _ hroot
    rw [norm_inv, Complex.norm_conj] at h1
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have h2 := (inv_lt_one₀ hpos).mp h1
    linarith
  have hM' : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E (rev a)).eval z) ≤ M := fun z hz => by
    rw [normSq_rev_circle a hz]
    exact hM z hz
  obtain ⟨δ', hS', hcost'⟩ := move_out (rev a) hE' hout' T hT M hM'
  refine ⟨rev δ', ?_, ?_⟩
  · rw [← Sa_rev, rev_rev]
    exact hS'
  · have hc : ∀ (g : ℝ → ℝ → ℝ), Real.circleAverage (fun z => g (psi E T z) (Complex.normSq ((P E (rev a)).eval z))) 0 1 =
        Real.circleAverage (fun z => g (psi E T z) (Complex.normSq ((P E a).eval z))) 0 1 := fun g =>
      Real.circleAverage_congr_sphere (fun z hz => by rw [normSq_rev_circle a (norm_of_mem hz)])
    rw [norm_rev]
    have e1 := hc (fun p n => p ^ 2 / n)
    have e2 := hc (fun p n => (p / n) ^ 2)
    have e3 := hc (fun p n => p / n)
    simp only at e1 e2 e3
    rw [e1, e2, e3] at hcost'
    exact hcost'

/-! ## Steps 1–3 on an extreme branch -/

/-- **Steps 1–3 of Theorem A.22.** On an extreme branch (all roots of `a` inside the open disc, or all outside the closed disc),
with `a_0, a_E ≠ 0`, every `T ∈ W` (i.e. every real trigonometric polynomial ψ of degree ≤ E) is `S_a δa` for a move δa with
`‖δa‖² ≤ ⟨ψ²/|a|²⟩ + M · Var(ψ/|a|²)` for every `M ≥ max |a|²` on the circle. -/
theorem private_move (a : Fin (E + 1) → ℂ) (haE : a (Fin.last E) ≠ 0) (ha0 : a 0 ≠ 0)
    (hext : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖))
    (T : ℂ[X]) (hT : T ∈ W E) (M : ℝ) (hM : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) ≤ M) :
    ∃ δ, Sa a δ = T ∧ ∑ k, Complex.normSq (δ k) ≤
      Real.circleAverage (fun z => psi E T z ^ 2 / Complex.normSq ((P E a).eval z)) 0 1 +
        M * (Real.circleAverage (fun z => (psi E T z / Complex.normSq ((P E a).eval z)) ^ 2) 0 1 -
          (Real.circleAverage (fun z => psi E T z / Complex.normSq ((P E a).eval z)) 0 1) ^ 2) := by
  rcases hext with hin | hout
  · exact move_in a haE ha0 hin T hT M hM
  · refine move_out a haE (fun z hz h0 => ?_) T hT M hM
    have := hout z h0
    linarith

end PrivateMove

#print axioms PrivateMove.move_out
#print axioms PrivateMove.move_in
#print axioms PrivateMove.private_move
