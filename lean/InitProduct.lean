import Mathlib

/-!
# InitProduct_proved — initialisation results (phase-locking paper), parts A–E

IMPORTANT — RECONSTRUCTION NOTICE / LIST OF CHANGES
---------------------------------------------------
The input file `InitProduct.lean` was NOT received (only the task description was).
Every definition and statement below is therefore a fresh formalisation written from
the table in the task description. It is NOT an edit of the original file. Please compare
it against `InitProduct.lean` before using it in the paper. Conventions chosen:

* Gates (PennyLane conventions), as `Matrix (Fin 2) (Fin 2) ℂ`:
  `rx x = [[cos(x/2), -i sin(x/2)], [-i sin(x/2), cos(x/2)]]`,
  `ry x = [[cos(x/2), -sin(x/2)], [sin(x/2), cos(x/2)]]`,
  `rz x = diag(exp(-i x/2), exp(i x/2))`, and `rot φ θ ω = rz ω * ry θ * rz φ` (= `qml.Rot`).
  Real trig functions are cast to `ℂ` (`(Real.cos y : ℂ)`).
* "No-flip amplitude in the encoding frame": `noFlip v U = ⟨v|U|v⟩ / ⟨v|v⟩`, with
  `v = |+⟩ ∝ (1,1)` for RX encoding, `v = |+i⟩ ∝ (1,i)` for RY encoding and `v = |0⟩`
  for RZ encoding.
* Flip bounds (part A) are stated as explicit inequalities, giving the constants K:
  RX: `1 - |α|² ≤ ((φ+ω)² + θ²)/4` (K = 3/4 for three i.i.d. angles of variance σ²),
  RY: `1 - |α|² ≤ (φ+ω)²/4 + θ²(φ-ω)²/16` (K = 1/2, leading order),
  RZ: `1 - |α|² = sin²(θ/2) ≤ θ²/4` (K = 1/4).
* Part C uses the unnormalised Hadamard `[[1,1],[1,-1]]`, so `H RX(x) H = 2 RZ(x)`, and
  `S = diag(1,i)`, so `S RX(x) S† = RY(x)`.
* Part D: `⟨Z⟩` of a circuit `U` is `expZ U = Re ⟨0|U† Z U|0⟩`. The all-RX circuit with
  `E` layers is `∏_l (RX(θ_l) RX(x))`. The "inserted anywhere" versions place `RY(t)` or
  `RZ(t)` between two arbitrary products of RX gates. Closed forms of `⟨Z⟩` are proved
  and the derivative in `t` at `t = 0` is shown to be `0`.
* Part E: the i.i.d. hypothesis is the form required by Mathlib's strong law
  (pairwise independence plus identical distribution). Uniformity on [0,1] is the
  hypothesis `P.map (A 0) = volume.restrict (Icc 0 1)`. No separate measurability
  or probability-measure hypothesis is needed, because both follow from the others.
* Optional part F was not attempted, because `PathStructure.lean` was not received either.

No `sorry`, `admit` or new `axiom`.
-/

open Complex Matrix MeasureTheory ProbabilityTheory Filter Topology Finset

noncomputable section

namespace InitProduct

/-! ## Gates -/

noncomputable def rx (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (x/2) : ℂ), -I * Real.sin (x/2); -I * Real.sin (x/2), Real.cos (x/2)]

noncomputable def ry (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (x/2) : ℂ), -Real.sin (x/2); Real.sin (x/2), Real.cos (x/2)]

noncomputable def rz (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-I * ((x/2 : ℝ) : ℂ)), 0; 0, exp (I * ((x/2 : ℝ) : ℂ))]

noncomputable def rot (φ θ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := rz ω * ry θ * rz φ

def hadU : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

def sGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def ket0 : Fin 2 → ℂ := ![1, 0]
def ketPlus : Fin 2 → ℂ := ![1, 1]
def ketPlusI : Fin 2 → ℂ := ![1, I]

noncomputable def noFlip (v : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (star v ⬝ᵥ (U *ᵥ v)) / (star v ⬝ᵥ v)

noncomputable def expZ (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ((Uᴴ * pauliZ * U) 0 0).re

lemma cexp_negI (y : ℝ) : exp (-I * y) = (Real.cos y : ℂ) - I * Real.sin y := by
  rw [show -I * (y:ℂ) = ((-y : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  push_cast; simp [Complex.cos_neg, Complex.sin_neg]; ring

lemma cexp_I (y : ℝ) : exp (I * y) = (Real.cos y : ℂ) + I * Real.sin y := by
  rw [show I * (y:ℂ) = (y : ℂ) * I by ring, Complex.exp_mul_I]
  push_cast; ring

/-! ## Part A -/

/-- A1 (RX encoding): no-flip amplitude of `Rot(φ,θ,ω)` in the `|+⟩` frame. -/
theorem noFlipX_rot (φ θ ω : ℝ) : noFlip ketPlus (rot φ θ ω) =
    ((Real.cos (θ/2) * Real.cos ((φ+ω)/2) : ℝ) : ℂ)
      - I * ((Real.sin (θ/2) * Real.sin ((φ-ω)/2) : ℝ) : ℂ) := by
  have h1 : (φ+ω)/2 = φ/2 + ω/2 := by ring
  have h2 : (φ-ω)/2 = φ/2 - ω/2 := by ring
  simp only [noFlip, rot, rz, ry, ketPlus, cexp_negI, cexp_I, h1, h2, Real.cos_add, Real.sin_sub]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [Complex.I_sq]; ring

/-- A1 (RY encoding): no-flip amplitude of `Rot(φ,θ,ω)` in the `|+i⟩` frame. -/
theorem noFlipY_rot (φ θ ω : ℝ) : noFlip ketPlusI (rot φ θ ω) =
    ((Real.cos (θ/2) * Real.cos ((φ+ω)/2) : ℝ) : ℂ)
      - I * ((Real.sin (θ/2) * Real.cos ((φ-ω)/2) : ℝ) : ℂ) := by
  have h1 : (φ+ω)/2 = φ/2 + ω/2 := by ring
  have h2 : (φ-ω)/2 = φ/2 - ω/2 := by ring
  simp only [noFlip, rot, rz, ry, ketPlusI, cexp_negI, cexp_I, h1, h2, Real.cos_add, Real.cos_sub]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [Complex.I_sq]; ring

/-- A1 (RZ encoding): no-flip amplitude of `Rot(φ,θ,ω)` in the `|0⟩` frame. -/
theorem noFlipZ_rot (φ θ ω : ℝ) : noFlip ket0 (rot φ θ ω) =
    exp (-I * (((φ+ω)/2 : ℝ) : ℂ)) * ((Real.cos (θ/2) : ℝ) : ℂ) := by
  have h1 : (φ+ω)/2 = φ/2 + ω/2 := by ring
  simp only [noFlip, rot, rz, ry, ket0, cexp_negI, cexp_I, h1, Real.cos_add, Real.sin_add]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [Complex.I_sq]; ring

lemma normSq_re_sub_I_im (x y : ℝ) : Complex.normSq ((x : ℂ) - I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- A2 (RX): `|α|²`. -/
theorem normSq_noFlipX_rot (φ θ ω : ℝ) : Complex.normSq (noFlip ketPlus (rot φ θ ω)) =
    Real.cos (θ/2) ^ 2 * Real.cos ((φ+ω)/2) ^ 2 + Real.sin (θ/2) ^ 2 * Real.sin ((φ-ω)/2) ^ 2 := by
  rw [noFlipX_rot, normSq_re_sub_I_im]; ring

/-- A2 (RY): `|α|²`. -/
theorem normSq_noFlipY_rot (φ θ ω : ℝ) : Complex.normSq (noFlip ketPlusI (rot φ θ ω)) =
    Real.cos (θ/2) ^ 2 * Real.cos ((φ+ω)/2) ^ 2 + Real.sin (θ/2) ^ 2 * Real.cos ((φ-ω)/2) ^ 2 := by
  rw [noFlipY_rot, normSq_re_sub_I_im]; ring

/-- A2 (RZ): `|α|²`. -/
theorem normSq_noFlipZ_rot (φ θ ω : ℝ) : Complex.normSq (noFlip ket0 (rot φ θ ω)) =
    Real.cos (θ/2) ^ 2 := by
  rw [noFlipZ_rot, map_mul, Complex.normSq_ofReal,
    show -I * (((φ+ω)/2 : ℝ) : ℂ) = ((-((φ+ω)/2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- A3 (RX): flip-probability bound (K = 3/4). -/
theorem flipX_rot_le (φ θ ω : ℝ) :
    1 - Complex.normSq (noFlip ketPlus (rot φ θ ω)) ≤ ((φ + ω) ^ 2 + θ ^ 2) / 4 := by
  rw [normSq_noFlipX_rot]
  have e1 := Real.sin_sq_add_cos_sq (θ/2)
  have e2 := Real.sin_sq_add_cos_sq ((φ+ω)/2)
  have e3 := Real.sin_sq_add_cos_sq ((φ-ω)/2)
  have b1 := Real.sin_sq_le_sq (x := θ/2)
  have b2 := Real.sin_sq_le_sq (x := (φ+ω)/2)
  have p1 := sq_nonneg (Real.cos (θ/2))
  have p2 := sq_nonneg (Real.sin (θ/2))
  have p3 := sq_nonneg (Real.cos ((φ-ω)/2))
  have p4 := sq_nonneg (Real.sin ((φ+ω)/2))
  -- 1 - |α|² = c² sin²u + s² cos²d ≤ sin²u + s²
  have key : 1 - (Real.cos (θ/2) ^ 2 * Real.cos ((φ+ω)/2) ^ 2
      + Real.sin (θ/2) ^ 2 * Real.sin ((φ-ω)/2) ^ 2)
      = Real.cos (θ/2) ^ 2 * Real.sin ((φ+ω)/2) ^ 2
        + Real.sin (θ/2) ^ 2 * Real.cos ((φ-ω)/2) ^ 2 := by
    linear_combination (-1 : ℝ) * e1 - Real.cos (θ/2) ^ 2 * e2 - Real.sin (θ/2) ^ 2 * e3
  rw [key]
  have : (θ/2)^2 = θ^2/4 := by ring
  have : ((φ+ω)/2)^2 = (φ+ω)^2/4 := by ring
  nlinarith [mul_le_mul_of_nonneg_right (show Real.cos (θ/2) ^ 2 ≤ 1 by nlinarith) p4,
    mul_le_mul_of_nonneg_left (show Real.cos ((φ-ω)/2) ^ 2 ≤ 1 by nlinarith) p2]

/-- A3 (RY): flip-probability bound (K = 1/2). -/
theorem flipY_rot_le (φ θ ω : ℝ) :
    1 - Complex.normSq (noFlip ketPlusI (rot φ θ ω)) ≤
      (φ + ω) ^ 2 / 4 + θ ^ 2 * (φ - ω) ^ 2 / 16 := by
  rw [normSq_noFlipY_rot]
  have e1 := Real.sin_sq_add_cos_sq (θ/2)
  have e2 := Real.sin_sq_add_cos_sq ((φ+ω)/2)
  have e3 := Real.sin_sq_add_cos_sq ((φ-ω)/2)
  have b1 := Real.sin_sq_le_sq (x := θ/2)
  have b2 := Real.sin_sq_le_sq (x := (φ+ω)/2)
  have b3 := Real.sin_sq_le_sq (x := (φ-ω)/2)
  have p1 := sq_nonneg (Real.cos (θ/2))
  have p2 := sq_nonneg (Real.sin (θ/2))
  have p3 := sq_nonneg (Real.sin ((φ-ω)/2))
  have p4 := sq_nonneg (Real.sin ((φ+ω)/2))
  have key : 1 - (Real.cos (θ/2) ^ 2 * Real.cos ((φ+ω)/2) ^ 2
      + Real.sin (θ/2) ^ 2 * Real.cos ((φ-ω)/2) ^ 2)
      = Real.cos (θ/2) ^ 2 * Real.sin ((φ+ω)/2) ^ 2
        + Real.sin (θ/2) ^ 2 * Real.sin ((φ-ω)/2) ^ 2 := by
    linear_combination (-1 : ℝ) * e1 - Real.cos (θ/2) ^ 2 * e2 - Real.sin (θ/2) ^ 2 * e3
  rw [key]
  have h1 : Real.cos (θ/2) ^ 2 * Real.sin ((φ+ω)/2) ^ 2 ≤ (φ + ω) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right (show Real.cos (θ/2) ^ 2 ≤ 1 by nlinarith) p4
    nlinarith
  have h2 : Real.sin (θ/2) ^ 2 * Real.sin ((φ-ω)/2) ^ 2 ≤ θ ^ 2 * (φ - ω) ^ 2 / 16 := by
    have := mul_le_mul b1 b3 p3 (sq_nonneg _)
    nlinarith
  linarith

/-- A3 (RZ): flip-probability bound (K = 1/4). -/
theorem flipZ_rot_le (φ θ ω : ℝ) :
    1 - Complex.normSq (noFlip ket0 (rot φ θ ω)) ≤ θ ^ 2 / 4 := by
  rw [normSq_noFlipZ_rot]
  have e1 := Real.sin_sq_add_cos_sq (θ/2)
  have b1 := Real.sin_sq_le_sq (x := θ/2)
  nlinarith

/-! ## Part B -/

/-- B1: `log(1-q) ≥ -2q` on `[0, 1/2]`. -/
theorem log_one_sub_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2) : -2 * q ≤ Real.log (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at h
  have : (1 - q)⁻¹ - 1 ≤ 2 * q := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
  linarith

/-- B2: `log ∏(1-q_l) ≥ -2 Σ q_l` when every `q_l ∈ [0, 1/2]`. -/
theorem log_prod_one_sub_ge {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1/2) :
    -2 * ∑ i ∈ s, q i ≤ Real.log (∏ i ∈ s, (1 - q i)) := by
  rw [Real.log_prod (fun i hi => by have := hq i hi; linarith), Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => log_one_sub_ge (hq i hi).1 (hq i hi).2

/-- B3: B2 combined with A3 for RX-encoding small-angle starts. -/
theorem log_prod_noFlipX_ge {ι : Type*} (s : Finset ι) (φ θ ω : ι → ℝ)
    (hsmall : ∀ i ∈ s, ((φ i + ω i) ^ 2 + θ i ^ 2) / 4 ≤ 1/2) :
    -2 * ∑ i ∈ s, ((φ i + ω i) ^ 2 + θ i ^ 2) / 4 ≤
      Real.log (∏ i ∈ s, Complex.normSq (noFlip ketPlus (rot (φ i) (θ i) (ω i)))) := by
  refine (log_prod_one_sub_ge s _ fun i hi => ⟨by positivity, hsmall i hi⟩).trans ?_
  apply Real.log_le_log
  · exact Finset.prod_pos fun i hi => by have := hsmall i hi; linarith
  · apply Finset.prod_le_prod
    · intro i hi; have := hsmall i hi; linarith
    · intro i _; have := flipX_rot_le (φ i) (θ i) (ω i); linarith

/-- B3 (exponentiated form): `∏ |α_l|² ≥ exp(-2 Σ_l ((φ_l+ω_l)²+θ_l²)/4)`. -/
theorem prod_noFlipX_ge_exp {ι : Type*} (s : Finset ι) (φ θ ω : ι → ℝ)
    (hsmall : ∀ i ∈ s, ((φ i + ω i) ^ 2 + θ i ^ 2) / 4 ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ s, ((φ i + ω i) ^ 2 + θ i ^ 2) / 4) ≤
      ∏ i ∈ s, Complex.normSq (noFlip ketPlus (rot (φ i) (θ i) (ω i))) := by
  have hpos : 0 < ∏ i ∈ s, Complex.normSq (noFlip ketPlus (rot (φ i) (θ i) (ω i))) :=
    Finset.prod_pos fun i hi => by
      have := hsmall i hi; have := flipX_rot_le (φ i) (θ i) (ω i); linarith
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.2 (log_prod_noFlipX_ge s φ θ ω hsmall)

/-! ## Part C -/

theorem rz_eq (x : ℝ) : rz x =
    !![(Real.cos (x/2) : ℂ) - I * Real.sin (x/2), 0; 0, (Real.cos (x/2) : ℂ) + I * Real.sin (x/2)] := by
  simp only [rz, cexp_negI, cexp_I]

/-- C1: `H·RX(x)·H = 2·RZ(x)` (unnormalised `H`). -/
theorem had_rx_had (x : ℝ) : hadU * rx x * hadU = (2 : ℂ) • rz x := by
  rw [rz_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rx, hadU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- C2: `S·RX(x)·S† = RY(x)`. -/
theorem s_rx_sdag (x : ℝ) : sGate * rx x * sGateᴴ = ry x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rx, ry, sGate, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-! ## Part D -/

/-- D1: `RX(a)RX(b) = RX(a+b)`. -/
theorem rx_mul_rx (a b : ℝ) : rx a * rx b = rx (a + b) := by
  have h1 : (a + b) / 2 = a/2 + b/2 := by ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rx, Matrix.mul_apply, Fin.sum_univ_two, h1, Real.cos_add, Real.sin_add] <;>
    ring_nf <;> simp [Complex.I_sq]
  all_goals ring

theorem rx_zero : rx 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rx]

theorem prod_map_rx (as : List ℝ) : (as.map rx).prod = rx as.sum := by
  induction as with
  | nil => simp [rx_zero]
  | cons a as ih => simp [ih, rx_mul_rx]

/-- All-RX circuit: `E = θs.length` layers, each a trainable `RX(θ_l)` followed by the
encoding `RX(x)`. -/
noncomputable def allRX (x : ℝ) (θs : List ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (θs.map (fun t => rx t * rx x)).prod

/-- D2: the all-RX circuit equals `RX(E x + Σθ)`. -/
theorem allRX_eq (x : ℝ) (θs : List ℝ) : allRX x θs = rx (θs.length * x + θs.sum) := by
  induction θs with
  | nil => simp [allRX, rx_zero]
  | cons t θs ih =>
    simp only [allRX] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, rx_mul_rx, rx_mul_rx]
    congr 1; simp; ring

theorem expZ_rx (y : ℝ) : expZ (rx y) = Real.cos y := by
  have hy : y = 2 * (y/2) := by ring
  set p := y/2
  rw [hy]
  simp [expZ, rx, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring_nf; simp only [Real.sin_sq]; ring

/-- D2': `⟨Z⟩ = cos(E x + Σθ)` for the all-RX circuit. -/
theorem expZ_allRX (x : ℝ) (θs : List ℝ) :
    expZ (allRX x θs) = Real.cos (θs.length * x + θs.sum) := by
  rw [allRX_eq, expZ_rx]

/-- Closed form of `⟨Z⟩` with an `RY(t)` inserted between RX gates. -/
theorem expZ_rx_ry_rx (a t b : ℝ) :
    expZ (rx a * ry t * rx b) = Real.cos a * Real.cos b * Real.cos t - Real.sin a * Real.sin b := by
  have ha : a = 2 * (a/2) := by ring
  have hb : b = 2 * (b/2) := by ring
  have ht : t = 2 * (t/2) := by ring
  set p := a/2; set q := t/2; set r := b/2
  rw [ha, hb, ht]
  simp [expZ, rx, ry, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul,
    Real.sin_two_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- Closed form of `⟨Z⟩` with an `RZ(t)` inserted between RX gates. -/
theorem expZ_rx_rz_rx (a t b : ℝ) :
    expZ (rx a * rz t * rx b) = Real.cos a * Real.cos b - Real.sin a * Real.sin b * Real.cos t := by
  have ha : a = 2 * (a/2) := by ring
  have hb : b = 2 * (b/2) := by ring
  have ht : t = 2 * (t/2) := by ring
  set p := a/2; set q := t/2; set r := b/2
  rw [ha, hb, ht, rz_eq]
  simp [expZ, rx, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul,
    Real.sin_two_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- D3 (RY): the derivative along an inserted `RY(t)` vanishes at `t = 0`. -/
theorem deriv_ry_inserted (a b : ℝ) :
    deriv (fun t => expZ (rx a * ry t * rx b)) 0 = 0 := by
  simp only [expZ_rx_ry_rx]
  simp

/-- D3 (RZ): the derivative along an inserted `RZ(t)` vanishes at `t = 0`. -/
theorem deriv_rz_inserted (a b : ℝ) :
    deriv (fun t => expZ (rx a * rz t * rx b)) 0 = 0 := by
  simp only [expZ_rx_rz_rx]
  simp

/-- D3 general position (RY): inserted between arbitrary products of RX gates. -/
theorem deriv_ry_inserted_anywhere (as bs : List ℝ) :
    deriv (fun t => expZ ((as.map rx).prod * ry t * (bs.map rx).prod)) 0 = 0 := by
  simp only [prod_map_rx]; exact deriv_ry_inserted _ _

/-- D3 general position (RZ): inserted between arbitrary products of RX gates. -/
theorem deriv_rz_inserted_anywhere (as bs : List ℝ) :
    deriv (fun t => expZ ((as.map rx).prod * rz t * (bs.map rx).prod)) 0 = 0 := by
  simp only [prod_map_rx]; exact deriv_rz_inserted _ _

/-! ## Part E -/

/-- E1: `∫₀¹ log x dx = -1`. -/
theorem integral_log_zero_one : ∫ x in (0:ℝ)..1, Real.log x = -1 := by
  rw [integral_log]; simp

/-- E2: strong law of large numbers for `log A_i` with `A_i` i.i.d. `U[0,1]`:
`(1/n) Σ_{i<n} log A_i → -1` almost surely. -/
theorem slln_log {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Ω → ℝ)
    (hindep : Pairwise (fun i j => IndepFun (A i) (A j) P))
    (hident : ∀ i, IdentDistrib (A i) (A 0) P P)
    (hunif : P.map (A 0) = volume.restrict (Set.Icc (0:ℝ) 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.log (A i ω)) / n) atTop (𝓝 (-1)) := by
  have hA0 : AEMeasurable (A 0) P := (hident 0).aemeasurable_fst
  have hlogIcc : IntegrableOn Real.log (Set.Icc (0:ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have hint : Integrable (Real.log ∘ A 0) P := by
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable hA0, hunif]
    exact hlogIcc
  have hmean : ∫ ω, (Real.log ∘ A 0) ω ∂P = -1 := by
    rw [show (∫ ω, (Real.log ∘ A 0) ω ∂P) = ∫ x, Real.log x ∂(P.map (A 0)) from
      (integral_map hA0 Real.measurable_log.aestronglyMeasurable).symm, hunif,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_log_zero_one]
  have h := strong_law_ae_real (fun i => Real.log ∘ A i) hint
    (fun i j hij => (hindep hij).comp Real.measurable_log Real.measurable_log)
    (fun i => (hident i).comp Real.measurable_log)
  rw [hmean] at h
  simpa using h

end InitProduct
