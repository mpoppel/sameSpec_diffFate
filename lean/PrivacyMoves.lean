/-
PrivacyMoves.lean — the quantities of Theorem A.22 and the two private moves (assembly of Theorem A.22, part 3; round 1,
30 Nov 2026; written by Claude, names checked against the Mathlib source of the build).

Paper (Appendix A.11). ⟨u⟩ = ∫ u dx/2π, Var u = ⟨u²⟩ − ⟨u⟩², f_max = max f, f_min = min f, F = ‖f‖_∞, and
  C(θ) = ⟨cos²(Ex+θ)/(1 − f²)⟩ + (1 + f_max)/2 · Var(cos(Ex+θ)/(1 + f)) + (1 − f_min)/2 · Var(cos(Ex+θ)/(1 − f)).
Step 2: v_θ = (δa_θ, δb_θ) ∈ 𝒜(a, b), with R v_θ the coefficient vector of 2 cos(Ex + θ) (no coefficient below E changes,
c_E changes by (cos θ, sin θ)); Step 3: ‖v_θ‖² ≤ C(θ).

Here, for a pair (a, b) with |a|² + |b|² = 1 on the circle (⟨·⟩ = `Real.circleAverage · 0 1`, z = e^{ix}, so that
cos(Ex + θ) = Re(e^{iθ} z^E) = `cosE E θ z`):
  * `fmax`, `fmin`, `Fn` are max f, min f, max |f| over the circle; `var`; `Cθ a b θ` is C(θ);
  * `move`: on an extreme branch with c_E ≠ 0 and F < 1, for every θ there is a coordinate vector u with (δa, δb) ∈ 𝒜(a, b),
    (R u) = 0 on the lower rows, (R u)_{Re c_E} = cos θ, (R u)_{Im c_E} = sin θ, and ‖u‖² ≤ C(θ).
-/
import Mathlib
import ExtremeOnto
import CircleTools
import PrivateMove
import ReadoutRows
import ExtremeFacts

open Polynomial Metric ExtremeOnto CircleTools ReadoutRows ExtremeFacts Complex Matrix

noncomputable section

namespace PrivacyMoves

local notation "cj" => starRingEnd ℂ

variable {E : ℕ}

/-- `cos(Ex + θ)` at `z = e^{ix}`. -/
def cosE (E : ℕ) (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (θ * I) * z ^ E).re

/-- `Var u = ⟨u²⟩ − ⟨u⟩²`. -/
def var (g : ℂ → ℝ) : ℝ := Real.circleAverage (fun z => g z ^ 2) 0 1 - (Real.circleAverage g 0 1) ^ 2

/-- `f_max`. -/
def fmax (a b : V E) : ℝ := sSup (fz a b '' sphere (0 : ℂ) 1)

/-- `f_min`. -/
def fmin (a b : V E) : ℝ := sInf (fz a b '' sphere (0 : ℂ) 1)

/-- `F = ‖f‖_∞`. -/
def Fn (a b : V E) : ℝ := sSup ((fun z => |fz a b z|) '' sphere (0 : ℂ) 1)

/-- **`C(θ)`** of Theorem A.22. -/
def Cθ (a b : V E) (θ : ℝ) : ℝ :=
  Real.circleAverage (fun z => cosE E θ z ^ 2 / (1 - fz a b z ^ 2)) 0 1 +
    (1 + fmax a b) / 2 * var (fun z => cosE E θ z / (1 + fz a b z)) +
    (1 - fmin a b) / 2 * var (fun z => cosE E θ z / (1 - fz a b z))

/-! ## Facts about f -/

section F

variable (a b : V E)
  (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)

lemma mem_sph {z : ℂ} (hz : ‖z‖ = 1) : z ∈ sphere (0 : ℂ) 1 := by simp [hz]

lemma one_mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp

include hunit in
lemma f_bounds {z : ℂ} (hz : ‖z‖ = 1) : -1 ≤ fz a b z ∧ fz a b z ≤ 1 := by
  have h := hunit z hz
  have h1 := Complex.normSq_nonneg ((P E a).eval z)
  have h2 := Complex.normSq_nonneg ((P E b).eval z)
  unfold fz
  constructor <;> linarith

include hunit in
lemma nA {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq ((P E a).eval z) = (1 + fz a b z) / 2 := by
  have h := hunit z hz
  unfold fz
  linarith

include hunit in
lemma nB {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq ((P E b).eval z) = (1 - fz a b z) / 2 := by
  have h := hunit z hz
  unfold fz
  linarith

include hunit in
lemma bddA : BddAbove (fz a b '' sphere (0 : ℂ) 1) :=
  ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (f_bounds a b hunit (by simpa using hz)).2⟩

include hunit in
lemma bddB : BddBelow (fz a b '' sphere (0 : ℂ) 1) :=
  ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact (f_bounds a b hunit (by simpa using hz)).1⟩

include hunit in
lemma bddAbs : BddAbove ((fun z => |fz a b z|) '' sphere (0 : ℂ) 1) :=
  ⟨1, by
    rintro _ ⟨z, hz, rfl⟩
    have h := f_bounds a b hunit (by simpa using hz)
    exact abs_le.mpr ⟨h.1, h.2⟩⟩

include hunit in
lemma le_fmax {z : ℂ} (hz : ‖z‖ = 1) : fz a b z ≤ fmax a b :=
  le_csSup (bddA a b hunit) (Set.mem_image_of_mem _ (mem_sph hz))

include hunit in
lemma fmin_le {z : ℂ} (hz : ‖z‖ = 1) : fmin a b ≤ fz a b z :=
  csInf_le (bddB a b hunit) (Set.mem_image_of_mem _ (mem_sph hz))

include hunit in
lemma abs_le_Fn {z : ℂ} (hz : ‖z‖ = 1) : |fz a b z| ≤ Fn a b :=
  le_csSup (bddAbs a b hunit) (Set.mem_image_of_mem (fun z => |fz a b z|) (mem_sph hz))

include hunit in
lemma fmax_le_Fn : fmax a b ≤ Fn a b :=
  csSup_le ⟨_, Set.mem_image_of_mem _ one_mem⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    exact (le_abs_self _).trans (abs_le_Fn a b hunit (by simpa using hz)))

include hunit in
lemma neg_Fn_le_fmin : -Fn a b ≤ fmin a b :=
  le_csInf ⟨_, Set.mem_image_of_mem _ one_mem⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (abs_le_Fn a b hunit (by simpa using hz))).1)

include hunit in
lemma Fn_nonneg : 0 ≤ Fn a b := (abs_nonneg _).trans (abs_le_Fn a b hunit (by simp : ‖(1 : ℂ)‖ = 1))

include hunit in
lemma fmin_le_one : fmin a b ≤ 1 := (fmin_le a b hunit (by simp : ‖(1 : ℂ)‖ = 1)).trans (f_bounds a b hunit (by simp)).2

include hunit in
lemma fmax_ge_neg_one : -1 ≤ fmax a b :=
  (f_bounds a b hunit (by simp : ‖(1 : ℂ)‖ = 1)).1.trans (le_fmax a b hunit (by simp))

lemma cont_f : Continuous (fz a b) :=
  ((Complex.continuous_normSq.comp (Polynomial.continuous _))).sub (Complex.continuous_normSq.comp (Polynomial.continuous _))

lemma cont_cos (θ : ℝ) : Continuous (cosE E θ) :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_pow E))

include hunit in
lemma one_add_pos (hF : Fn a b < 1) {z : ℂ} (hz : ‖z‖ = 1) : 0 < 1 + fz a b z := by
  have := (abs_le.mp ((abs_le_Fn a b hunit hz))).1
  linarith

include hunit in
lemma one_sub_pos (hF : Fn a b < 1) {z : ℂ} (hz : ‖z‖ = 1) : 0 < 1 - fz a b z := by
  have := (abs_le.mp ((abs_le_Fn a b hunit hz))).2
  linarith

end F

/-! ## The moves -/

lemma low_lt (l : ι E) (hl : l ∈ low E) : (l.1.1 : ℕ) < E := by
  have hne : l.1.1 ≠ Fin.last E := (Finset.mem_filter.mp hl).2
  have h1 := l.1.1.isLt
  have h2 : (l.1.1 : ℕ) ≠ E := fun h => hne (Fin.ext (by simp [h]))
  omega

/-- **Steps 2–3 of Theorem A.22: the private move `v_θ`.** -/
theorem move (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0) (hF : Fn a b < 1)
    (hextA : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖))
    (hextB : (∀ z, (P E b).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E b).eval z = 0 → 1 < ‖z‖)) (θ : ℝ) :
    ∃ u : κ E → ℝ, toPair E u ∈ allowed a b ∧
      (∀ l ∈ low E, (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ u) l = 0) ∧
      (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ u) (rRe E) = Real.cos θ ∧
      (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ u) (rIm hE) = Real.sin θ ∧
      ∑ x, u x ^ 2 ≤ Cθ a b θ := by
  -- the extreme coefficients are nonzero
  have hc := cE_eq hE a b hunit
  have hu := unit_rel hE a b hunit
  have haE : a (Fin.last E) ≠ 0 := fun h => hcE (by rw [hc, h, zero_mul, mul_zero])
  have ha0 : a 0 ≠ 0 := fun h => hcE (by rw [hc, h, map_zero, mul_zero, mul_zero])
  have hprod : a (Fin.last E) * cj (a 0) ≠ 0 := mul_ne_zero haE (by simpa using ha0)
  have hbE : b (Fin.last E) ≠ 0 := fun h => hprod (by rw [h, zero_mul, add_zero] at hu; exact hu)
  have hb0 : b 0 ≠ 0 := fun h => hprod (by rw [h, map_zero, mul_zero, add_zero] at hu; exact hu)
  -- the two moves
  have hMa : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) ≤ (1 + fmax a b) / 2 := fun z hz => by
    rw [nA a b hunit hz]; linarith [le_fmax a b hunit hz]
  have hMb : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E b).eval z) ≤ (1 - fmin a b) / 2 := fun z hz => by
    rw [nB a b hunit hz]; linarith [fmin_le a b hunit hz]
  obtain ⟨δa, hSa, hca⟩ := PrivateMove.private_move a haE ha0 hextA (T E θ) (T_mem θ) _ hMa
  obtain ⟨δb, hSb, hcb⟩ := PrivateMove.private_move b hbE hb0 hextB (-T E θ) (neg_mem (T_mem θ)) _ hMb
  refine ⟨coord (δa, δb), ?_, ?_, ?_, ?_, ?_⟩
  · rw [toPair_coord]
    show Tab a b (δa, δb) = 0
    simp only [Tab, LinearMap.coprod_apply, hSa, hSb, add_neg_cancel]
  · have hR : ∀ r : ι E, (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ coord (δa, δb)) r =
        if r.1.2 = 0 then 2 * ((T E θ).coeff (E + r.1.1)).re else 2 * ((T E θ).coeff (E + r.1.1)).im := by
      intro r
      rw [Rm_mulVec, toPair_coord]
      simp only [LinearMap.fst_apply, cval, hSa]
    intro l hl
    have hk := low_lt l hl
    rw [hR, coeff_T, if_neg (show ¬(E + (l.1.1 : ℕ) = E + E) by omega), if_neg (show ¬(E + (l.1.1 : ℕ) = 0) by omega)]
    split_ifs <;> simp
  · rw [Rm_mulVec, toPair_coord]
    simp only [LinearMap.fst_apply, cval, hSa]
    show 2 * ((T E θ).coeff (E + E)).re = Real.cos θ
    rw [coeff_T, if_pos rfl, if_neg (by omega), add_zero, Complex.div_ofNat_re, Complex.exp_ofReal_mul_I_re]
    ring
  · rw [Rm_mulVec, toPair_coord]
    simp only [LinearMap.fst_apply, cval, hSa]
    show 2 * ((T E θ).coeff (E + E)).im = Real.sin θ
    rw [coeff_T, if_pos rfl, if_neg (by omega), add_zero, Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_im]
    ring
  · rw [sum_sq_coord]
    refine (add_le_add hca hcb).trans (le_of_eq ?_)
    -- pointwise forms on the circle
    have hpa : ∀ z : ℂ, ‖z‖ = 1 → PrivateMove.psi E (T E θ) z = cosE E θ z / 2 := fun z hz => psi_T θ hz
    have hpb : ∀ z : ℂ, ‖z‖ = 1 → PrivateMove.psi E (-T E θ) z = -(cosE E θ z / 2) := fun z hz => by
      rw [psi_neg, psi_T θ hz]; rfl
    have hp1 : ∀ z : ℂ, ‖z‖ = 1 → 1 + fz a b z ≠ 0 := fun z hz => (one_add_pos a b hunit hF hz).ne'
    have hm1 : ∀ z : ℂ, ‖z‖ = 1 → 1 - fz a b z ≠ 0 := fun z hz => (one_sub_pos a b hunit hF hz).ne'
    have e1 : Real.circleAverage (fun z => PrivateMove.psi E (T E θ) z ^ 2 / Complex.normSq ((P E a).eval z)) 0 1 =
        Real.circleAverage (fun z => cosE E θ z ^ 2 / (2 * (1 + fz a b z))) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hp1 z hz1
      simp only
      rw [hpa z hz1, nA a b hunit hz1]
      field_simp
    have e2 : Real.circleAverage (fun z => PrivateMove.psi E (-T E θ) z ^ 2 / Complex.normSq ((P E b).eval z)) 0 1 =
        Real.circleAverage (fun z => cosE E θ z ^ 2 / (2 * (1 - fz a b z))) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hm1 z hz1
      simp only
      rw [hpb z hz1, nB a b hunit hz1]
      field_simp
    have i1 : CircleIntegrable (fun z => cosE E θ z ^ 2 / (2 * (1 + fz a b z))) 0 1 :=
      ContinuousOn.circleIntegrable' (((cont_cos θ).pow 2).continuousOn.div
        ((continuous_const.mul (continuous_const.add (cont_f a b))).continuousOn)
        (fun z hz => mul_ne_zero two_ne_zero (hp1 z (norm_of_mem hz))))
    have i2 : CircleIntegrable (fun z => cosE E θ z ^ 2 / (2 * (1 - fz a b z))) 0 1 :=
      ContinuousOn.circleIntegrable' (((cont_cos θ).pow 2).continuousOn.div
        ((continuous_const.mul (continuous_const.sub (cont_f a b))).continuousOn)
        (fun z hz => mul_ne_zero two_ne_zero (hm1 z (norm_of_mem hz))))
    have e3 : Real.circleAverage (fun z => cosE E θ z ^ 2 / (2 * (1 + fz a b z))) 0 1 +
        Real.circleAverage (fun z => cosE E θ z ^ 2 / (2 * (1 - fz a b z))) 0 1 =
        Real.circleAverage (fun z => cosE E θ z ^ 2 / (1 - fz a b z ^ 2)) 0 1 := by
      rw [← Real.circleAverage_fun_add i1 i2]
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hp1 z hz1
      have h2 := hm1 z hz1
      have h3 : 1 - fz a b z ^ 2 ≠ 0 := by
        have : 1 - fz a b z ^ 2 = (1 + fz a b z) * (1 - fz a b z) := by ring
        rw [this]; exact mul_ne_zero h1 h2
      simp only
      field_simp
      ring
    have e4 : Real.circleAverage (fun z => (PrivateMove.psi E (T E θ) z / Complex.normSq ((P E a).eval z)) ^ 2) 0 1 =
        Real.circleAverage (fun z => (cosE E θ z / (1 + fz a b z)) ^ 2) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hp1 z hz1
      simp only
      rw [hpa z hz1, nA a b hunit hz1]
      field_simp
    have e5 : Real.circleAverage (fun z => PrivateMove.psi E (T E θ) z / Complex.normSq ((P E a).eval z)) 0 1 =
        Real.circleAverage (fun z => cosE E θ z / (1 + fz a b z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hp1 z hz1
      simp only
      rw [hpa z hz1, nA a b hunit hz1]
      field_simp
    have e6 : Real.circleAverage (fun z => (PrivateMove.psi E (-T E θ) z / Complex.normSq ((P E b).eval z)) ^ 2) 0 1 =
        Real.circleAverage (fun z => (cosE E θ z / (1 - fz a b z)) ^ 2) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 := norm_of_mem hz
      have h1 := hm1 z hz1
      simp only
      rw [hpb z hz1, nB a b hunit hz1]
      field_simp
    have e7 : Real.circleAverage (fun z => PrivateMove.psi E (-T E θ) z / Complex.normSq ((P E b).eval z)) 0 1 =
        -Real.circleAverage (fun z => cosE E θ z / (1 - fz a b z)) 0 1 := by
      have hc7 : Real.circleAverage (fun z => PrivateMove.psi E (-T E θ) z / Complex.normSq ((P E b).eval z)) 0 1 =
          Real.circleAverage (fun z => (-1 : ℝ) • (cosE E θ z / (1 - fz a b z))) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 := norm_of_mem hz
        have h1 := hm1 z hz1
        simp only [smul_eq_mul]
        rw [hpb z hz1, nB a b hunit hz1]
        field_simp
      rw [hc7, Real.circleAverage_fun_smul, smul_eq_mul, neg_one_mul]
    unfold Cθ var
    rw [e1, e2, e4, e5, e6, e7, ← e3]
    ring

end PrivacyMoves

#print axioms PrivacyMoves.move
