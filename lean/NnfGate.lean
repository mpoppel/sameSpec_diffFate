/-
NnfGate.lean — Theorem A.19, step 1: one gate in charge coordinates (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Charge walk"). Ad(R_X(x)) has eigenvalues e^{−icx}, c ∈ {1, 0, −1} (the charge); c = 0 is the axis X,
c = ±1 span the plane of Y, Z. For a middle gate the matrix elements of A = Ad(W)⁻¹ have modulus ≤ 1 if the charge is kept, ≤ √2|β|
if it changes by one (a single) and |β|² if it changes by two (a double).

Here g ∈ ℝ³ are Pauli coordinates (`GramAverage.pvec`, g₀X + g₁Y + g₂Z) and `adInv U g = Ad(U)⁻¹ g` (`GramAverage.adInv`). In the
encoding frame (conjugation by `Hm`) g·σ becomes [[g₀, w], [w̄, −g₀]] with w = g₂ + i g₁ (`enc_pvec`). The charge coordinates are
    cv g = (w/√2, g₀, w̄/√2)        (charges +1, 0, −1),
an isometry onto its image (`cv_dot`, `cv_norm`). For U with Hm U Hm = [[α, −β̄], [β, ᾱ]] (every U ∈ SU(2), `SinglePath.frame_mem_SU`,
`GateControl.su_form`), cv(Ad(U)⁻¹ g) = T(α, β) cv g with the explicit 3 × 3 matrix `Tm` (`cv_adInv`); for R_X(x), T is diagonal with
entries e^{icx} (`cv_rx`). `Tm_le`: |T_{cc'}| ≤ 1, √2|β|, |β|² for |c − c'| = 0, 1, 2 when |α|² + |β|² = 1; `flip_sq`: |β|² is the flip
probability q = 1 − |⟨+|U|+⟩|².
-/
import Mathlib
import PathStructure
import InitProduct
import InitBridge
import PathExpansion
import StateGram
import GramAverage
import GateControl
import FrameLink2
import SinglePath

open Matrix

noncomputable section

namespace NnfGate

local notation "MM" => Matrix (Fin 2) (Fin 2) ℂ

/-- `r = 1/√2` (so `√2 = 2r`). -/
def r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `√2` as a complex number. -/
def c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma r2_sq : r2 * r2 = 1 / 2 := InitBridge.inv_sqrt_two_sq

lemma c2_ne : c2 ≠ 0 := by
  unfold c2; exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)

lemma c2_r2 : c2 * r2 = 1 := by
  unfold r2; exact mul_inv_cancel₀ c2_ne

lemma two_r2 : 2 * r2 = c2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : c2 * c2 = 2 := by unfold c2; exact_mod_cast h
  calc 2 * r2 = (c2 * c2) * r2 := by rw [hc]
    _ = c2 := by rw [mul_assoc, c2_r2, mul_one]

lemma norm_c2 : ‖c2‖ = Real.sqrt 2 := by
  unfold c2; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

lemma conj_r2 : starRingEnd ℂ r2 = r2 := by
  unfold r2; rw [map_inv₀, Complex.conj_ofReal]

/-- Charge of the coordinate `c` (index 0, 1, 2 ↦ charge +1, 0, −1). -/
def chg : Fin 3 → ℤ := ![1, 0, -1]

/-- Charge coordinates `(w/√2, g₀, w̄/√2)`, `w = g₂ + i g₁`. -/
def cv (g : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![r2 * ((g 2 : ℂ) + Complex.I * (g 1 : ℂ)), (g 0 : ℂ), r2 * ((g 2 : ℂ) - Complex.I * (g 1 : ℂ))]

/-- The action of `Ad(U)⁻¹` in charge coordinates, for `Hm U Hm = [[α, −β̄], [β, ᾱ]]`. -/
def Tm (α β : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![starRingEnd ℂ α ^ 2, -(c2 * starRingEnd ℂ α * starRingEnd ℂ β), -(starRingEnd ℂ β ^ 2);
     c2 * starRingEnd ℂ α * β, starRingEnd ℂ α * α - starRingEnd ℂ β * β, c2 * α * starRingEnd ℂ β;
     -(β ^ 2), -(c2 * α * β), α ^ 2]

/-- Bounds on the matrix elements: keep 1, single √2 b, double b². -/
def wgt (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, Real.sqrt 2 * b, b ^ 2; Real.sqrt 2 * b, 1, Real.sqrt 2 * b; b ^ 2, Real.sqrt 2 * b, 1]

/-! ## The encoding frame -/

lemma Hm_ct : PathStructure.Hmᴴ = PathStructure.Hm := by
  rw [← Matrix.star_eq_conjTranspose]
  exact FrameLink2.Hm_star

lemma Hm_sq_mul (A : MM) : PathStructure.Hm * (PathStructure.Hm * A) = A := by
  rw [← Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.one_mul]

lemma frame_conj (U M : MM) :
    PathStructure.Hm * (Uᴴ * M * U) * PathStructure.Hm =
      (PathStructure.Hm * U * PathStructure.Hm)ᴴ * (PathStructure.Hm * M * PathStructure.Hm) *
        (PathStructure.Hm * U * PathStructure.Hm) := by
  simp only [Matrix.conjTranspose_mul, Hm_ct, Matrix.mul_assoc, Hm_sq_mul]

/-- `Hm (g·σ) Hm = [[g₀, g₂ + i g₁], [g₂ − i g₁, −g₀]]`. -/
lemma enc_pvec (g : Fin 3 → ℝ) :
    PathStructure.Hm * GramAverage.pvec g * PathStructure.Hm =
      !![(g 0 : ℂ), (g 2 : ℂ) + Complex.I * (g 1 : ℂ); (g 2 : ℂ) - Complex.I * (g 1 : ℂ), -(g 0 : ℂ)] := by
  have hs := InitBridge.inv_sqrt_two_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PathStructure.Hm, GramAverage.pvec, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (2 * (g 0 : ℂ)) * hs
  · linear_combination (2 * ((g 2 : ℂ) + Complex.I * (g 1 : ℂ))) * hs
  · linear_combination (2 * ((g 2 : ℂ) - Complex.I * (g 1 : ℂ))) * hs
  · linear_combination (-2 * (g 0 : ℂ)) * hs

/-- The conjugated matrix, entry by entry. -/
lemma conj_entries (α β a w w' : ℂ) :
    ((GateControl.suMat α β)ᴴ * !![a, w; w', -a] * GateControl.suMat α β) =
      !![a * (starRingEnd ℂ α * α - starRingEnd ℂ β * β) + starRingEnd ℂ α * β * w + α * starRingEnd ℂ β * w',
         w * starRingEnd ℂ α ^ 2 - w' * starRingEnd ℂ β ^ 2 - 2 * a * starRingEnd ℂ α * starRingEnd ℂ β;
         w' * α ^ 2 - w * β ^ 2 - 2 * a * α * β,
         -(a * (starRingEnd ℂ α * α - starRingEnd ℂ β * β) + starRingEnd ℂ α * β * w + α * starRingEnd ℂ β * w')] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GateControl.suMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

/-- **`cv(Ad(U)⁻¹ g) = T(α, β) cv g`.** -/
theorem cv_adInv {U : MM} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (α β : ℂ)
    (hf : PathStructure.Hm * U * PathStructure.Hm = GateControl.suMat α β) (g : Fin 3 → ℝ) :
    cv (GramAverage.adInv U g) = Tm α β *ᵥ cv g := by
  have key : (!![((GramAverage.adInv U g) 0 : ℂ),
        ((GramAverage.adInv U g) 2 : ℂ) + Complex.I * ((GramAverage.adInv U g) 1 : ℂ);
        ((GramAverage.adInv U g) 2 : ℂ) - Complex.I * ((GramAverage.adInv U g) 1 : ℂ),
        -((GramAverage.adInv U g) 0 : ℂ)] : MM) =
      (GateControl.suMat α β)ᴴ *
        !![(g 0 : ℂ), (g 2 : ℂ) + Complex.I * (g 1 : ℂ); (g 2 : ℂ) - Complex.I * (g 1 : ℂ), -(g 0 : ℂ)] *
        GateControl.suMat α β := by
    rw [← enc_pvec, ← enc_pvec, ← GramAverage.conj_pvec hU, frame_conj, hf]
  rw [conj_entries] at key
  have e00 := congrFun (congrFun key 0) 0
  have e01 := congrFun (congrFun key 0) 1
  have e10 := congrFun (congrFun key 1) 0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e00 e01 e10
  have t := two_r2
  have u := c2_r2
  have h0 : cv (GramAverage.adInv U g) 0 = (Tm α β *ᵥ cv g) 0 := by
    simp only [cv, Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination r2 * e01 - ((g 0 : ℂ) * starRingEnd ℂ α * starRingEnd ℂ β) * t
  have h1 : cv (GramAverage.adInv U g) 1 = (Tm α β *ᵥ cv g) 1 := by
    simp only [cv, Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination e00 - (starRingEnd ℂ α * β * ((g 2 : ℂ) + Complex.I * (g 1 : ℂ)) +
        α * starRingEnd ℂ β * ((g 2 : ℂ) - Complex.I * (g 1 : ℂ))) * u
  have h2 : cv (GramAverage.adInv U g) 2 = (Tm α β *ᵥ cv g) 2 := by
    simp only [cv, Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination r2 * e10 - ((g 0 : ℂ) * α * β) * t
  ext c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2

/-! ## The encoding gate -/

lemma conj_half (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * (x : ℂ) / 2))) = Complex.exp (Complex.I * (x : ℂ) / 2) := by
  rw [← Complex.exp_conj]
  congr 1
  rw [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma rx_frame (x : ℝ) : PathStructure.Hm * RXm x * PathStructure.Hm =
    GateControl.suMat (Complex.exp (-(Complex.I * (x : ℂ) / 2))) 0 := by
  have h1 : RXm x = PathStructure.RXm x := rfl
  rw [h1, PathStructure.RXm_eq]
  have e : PathStructure.Hm * (PathStructure.Hm * PathStructure.Dm (S := Fin 2) id x * PathStructure.Hm) *
      PathStructure.Hm = PathStructure.Dm (S := Fin 2) id x := by
    simp only [← Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.one_mul]
    rw [Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.mul_one]
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PathStructure.Dm, GateControl.suMat, conj_half]

/-- The phase of charge `c`: `e^{icx}`. -/
def phase (c : Fin 3) (x : ℝ) : ℂ := Complex.exp (Complex.I * (chg c : ℂ) * (x : ℂ))

lemma rx_unitary (x : ℝ) : RXm x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h := StateGram.preOp_unitary (fun _ => (1 : MM)) (fun _ => one_mem _) 1 x
  simpa [StateGram.preOp] using h

/-- **For R_X(x), T is diagonal with entries `e^{icx}`.** -/
theorem cv_rx (x : ℝ) (g : Fin 3 → ℝ) (c : Fin 3) :
    cv (GramAverage.adInv (RXm x) g) c = phase c x * cv g c := by
  rw [cv_adInv (rx_unitary x) _ 0 (rx_frame x)]
  have hc := conj_half x
  have h2 : Complex.exp (Complex.I * (x : ℂ) / 2) ^ 2 = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2' : Complex.exp (-(Complex.I * (x : ℂ) / 2)) ^ 2 = Complex.exp (-(Complex.I * (x : ℂ))) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : Complex.exp (Complex.I * (x : ℂ) / 2) * Complex.exp (-(Complex.I * (x : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  fin_cases c <;>
    simp [Tm, phase, chg, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc, h2, h2', h1]

/-! ## Bounds -/

/-- **Matrix-element bounds**: keep ≤ 1, single ≤ √2|β|, double ≤ |β|², when |α|² + |β|² = 1. -/
theorem Tm_le (α β : ℂ) (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (c c' : Fin 3) : ‖Tm α β c c'‖ ≤ wgt ‖β‖ c c' := by
  have ha0 := norm_nonneg α
  have hb0 := norm_nonneg β
  have ha : ‖α‖ ≤ 1 := by nlinarith
  have ha2 : ‖α‖ ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsing : Real.sqrt 2 * ‖α‖ * ‖β‖ ≤ Real.sqrt 2 * ‖β‖ := by
    have := mul_le_mul_of_nonneg_left ha (mul_nonneg hs0 hb0)
    nlinarith
  have hd : ‖starRingEnd ℂ α * α - starRingEnd ℂ β * β‖ ≤ 1 := by
    have e : starRingEnd ℂ α * α - starRingEnd ℂ β * β = ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm (starRingEnd ℂ α), mul_comm (starRingEnd ℂ β), Complex.mul_conj, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  fin_cases c <;> fin_cases c' <;>
    simp only [Tm, wgt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, norm_neg,
      norm_mul, norm_pow, Complex.norm_conj, norm_c2]
  all_goals first | exact hd | exact ha2 | exact le_refl _ | exact hsing

/-- `|α|² + |β|² = 1` for `Hm U Hm = [[α, −β̄], [β, ᾱ]]`, `U` unitary, and `|β|²` is the flip probability. -/
theorem flip_sq {U : MM} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (α β : ℂ)
    (hf : PathStructure.Hm * U * PathStructure.Hm = GateControl.suMat α β) :
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ ‖β‖ ^ 2 = 1 - ‖InitProduct.noFlip InitProduct.ketPlus U‖ ^ 2 := by
  have hm : PathStructure.Hm * U * PathStructure.Hm ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem InitBridge.Hm_mem_unitary hU) InitBridge.Hm_mem_unitary
  have hc := PathExpansion.col_norm_sq _ hm 0
  rw [Fin.sum_univ_two, hf] at hc
  have ha : (PathStructure.Hm * U * PathStructure.Hm) 0 0 = α := by rw [hf]; simp [GateControl.suMat]
  simp only [GateControl.suMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one] at hc
  refine ⟨hc, ?_⟩
  rw [← InitBridge.frame_entry_eq_noFlip, ha]
  linarith

/-! ## Isometry -/

lemma cv_dot (g g' : Fin 3 → ℝ) : g ⬝ᵥ g' = (∑ c, cv g c * starRingEnd ℂ (cv g' c)).re := by
  have hs := r2_sq
  have hI := Complex.I_sq
  have key : (∑ c, cv g c * starRingEnd ℂ (cv g' c)) = ((g ⬝ᵥ g' : ℝ) : ℂ) := by
    simp only [cv, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_mul, map_add, map_sub, conj_r2, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (2 * (g 2 : ℂ) * (g' 2 : ℂ) - 2 * Complex.I ^ 2 * (g 1 : ℂ) * (g' 1 : ℂ)) * hs -
        ((g 1 : ℂ) * (g' 1 : ℂ)) * hI
  rw [key, Complex.ofReal_re]

lemma cv_norm (g : Fin 3 → ℝ) : ∑ c, ‖cv g c‖ ^ 2 = ∑ i, g i ^ 2 := by
  have h := cv_dot g g
  have e : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [Complex.re_sum] at h
  simp only [e] at h
  rw [← h]
  simp [dotProduct, sq]

end NnfGate

#print axioms NnfGate.enc_pvec
#print axioms NnfGate.cv_adInv
#print axioms NnfGate.cv_rx
#print axioms NnfGate.Tm_le
#print axioms NnfGate.flip_sq
#print axioms NnfGate.cv_dot
#print axioms NnfGate.cv_norm
