/-
PrivacyBound.lean — the linear-algebra core of Theorem A.22 (readout privacy on extreme branches): Steps 4 and 5 of the proof
for any matrix, and the arithmetic of part (ii) (round 1, 30 Nov 2026; written by Claude).

Paper (Appendix A.11). ρ_R = ρ(R Q_A) for an orthonormal basis Q_A of the allowed space 𝒜(a,b) (Proposition A.21), with ρ the private
fraction of Definition 5.1: top rows Re c_E, Im c_E, lower rows the coefficients below E.
  Step 4: if v_θ, v_{θ+π/2} are moves that change no lower coefficient and change c_E by e^{iθ}, e^{i(θ+π/2)}, then the numerator of
          ρ_R is at least √(1/‖v_θ‖² + 1/‖v_{θ+π/2}‖²).
  Step 5: the squared Frobenius norm of the top rows does not increase when restricted to 𝒜(a,b).
  (ii):   from C(θ) + C(θ+π/2) ≤ 1/(1−F²) + (1+F)/(1−F)² and 8 min(P₊, P₋) ≤ 4.

Here, for any matrix `M : Matrix ι ν ℝ` (the rows of R Q_A in the basis Q_A, with the private fraction `ReadoutFactor.priv`):
  * `num_ge`: if `v`, `v′` are annihilated by the lower rows and the two top rows take the values (cos θ, sin θ) on `v` and
    (−sin θ, cos θ) on `v′`, then ‖P⊥ M_{r₁}‖² + ‖P⊥ M_{r₂}‖² ≥ 1/‖v‖² + 1/‖v′‖² (no projections: Cauchy–Schwarz against the rotated
    residuals, then the infimum);
  * `priv_ge`: ρ(M) ≥ √(1/C + 1/C′)/√D when moreover ‖v‖² ≤ C, ‖v′‖² ≤ C′ and the top rows have squared norm ≤ D;
  * `bessel`, `top_norm_le`: ‖(R Q)_r‖ ≤ ‖R_r‖ for `Qᵀ Q = 1` (restriction to the span of Q does not increase the top norm);
  * `part_ii_arith`: √(1/C + 1/C′)/√D ≥ (1 − F) √((1 + F)/((1 − F) + (1 + F)²)) when C + C′ ≤ 1/(1−F²) + (1+F)/(1−F)² and D ≤ 4.
-/
import Mathlib
import ReadoutFactor

open Finset Matrix

noncomputable section

namespace PrivacyBound

variable {ι ν μ : Type*} [Fintype ι] [Fintype ν] [Fintype μ]

/-- `‖v‖²`. -/
def nsq (v : ν → ℝ) : ℝ := ∑ j, v j ^ 2

omit [Fintype ι] in
/-- The value of a residual on a move annihilated by the lower rows is the value of the row itself. -/
lemma resid_pair (low : Finset ι) (M : Matrix ι ν ℝ) (r : ι) (c : ι → ℝ) (v : ν → ℝ)
    (hv : ∀ l ∈ low, (M *ᵥ v) l = 0) :
    ∑ j, (M r j - ∑ l ∈ low, c l * M l j) * v j = (M *ᵥ v) r := by
  have h : ∑ j, (∑ l ∈ low, c l * M l j) * v j = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hl0 := hv l hl
    simp only [Matrix.mulVec, dotProduct] at hl0
    calc ∑ j, c l * M l j * v j = c l * ∑ j, M l j * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by rw [hl0, mul_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, h, sub_zero]
  simp [Matrix.mulVec, dotProduct]

omit [Fintype ι] in
/-- **Step 4 (numerator).** -/
theorem num_ge (low : Finset ι) (M : Matrix ι ν ℝ) (r₁ r₂ : ι) (θ : ℝ) (v v' : ν → ℝ)
    (hv : ∀ l ∈ low, (M *ᵥ v) l = 0) (hv' : ∀ l ∈ low, (M *ᵥ v') l = 0)
    (h1 : (M *ᵥ v) r₁ = Real.cos θ) (h2 : (M *ᵥ v) r₂ = Real.sin θ)
    (h1' : (M *ᵥ v') r₁ = -Real.sin θ) (h2' : (M *ᵥ v') r₂ = Real.cos θ)
    (hpos : 0 < nsq v) (hpos' : 0 < nsq v') :
    1 / nsq v + 1 / nsq v' ≤ ReadoutFactor.privSq low M r₁ + ReadoutFactor.privSq low M r₂ := by
  have key : ∀ c₁ c₂ : ι → ℝ, 1 / nsq v + 1 / nsq v' ≤
      ReadoutFactor.resid low M r₁ c₁ + ReadoutFactor.resid low M r₂ c₂ := by
    intro c₁ c₂
    set d₁ : ν → ℝ := fun j => M r₁ j - ∑ l ∈ low, c₁ l * M l j with hd₁
    set d₂ : ν → ℝ := fun j => M r₂ j - ∑ l ∈ low, c₂ l * M l j with hd₂
    have e₁ : ReadoutFactor.resid low M r₁ c₁ = ∑ j, d₁ j ^ 2 := rfl
    have e₂ : ReadoutFactor.resid low M r₂ c₂ = ∑ j, d₂ j ^ 2 := rfl
    have p₁ : ∑ j, d₁ j * v j = Real.cos θ := (resid_pair low M r₁ c₁ v hv).trans h1
    have p₂ : ∑ j, d₂ j * v j = Real.sin θ := (resid_pair low M r₂ c₂ v hv).trans h2
    have p₁' : ∑ j, d₁ j * v' j = -Real.sin θ := (resid_pair low M r₁ c₁ v' hv').trans h1'
    have p₂' : ∑ j, d₂ j * v' j = Real.cos θ := (resid_pair low M r₂ c₂ v' hv').trans h2'
    set u : ν → ℝ := fun j => Real.cos θ * d₁ j + Real.sin θ * d₂ j with hu
    set u' : ν → ℝ := fun j => -Real.sin θ * d₁ j + Real.cos θ * d₂ j with hu'
    have hsc := Real.sin_sq_add_cos_sq θ
    have uv : ∑ j, u j * v j = 1 := by
      have : ∑ j, u j * v j = Real.cos θ * ∑ j, d₁ j * v j + Real.sin θ * ∑ j, d₂ j * v j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by simp only [hu]; ring)
      rw [this, p₁, p₂]
      linear_combination hsc
    have uv' : ∑ j, u' j * v' j = 1 := by
      have : ∑ j, u' j * v' j = -Real.sin θ * ∑ j, d₁ j * v' j + Real.cos θ * ∑ j, d₂ j * v' j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by simp only [hu']; ring)
      rw [this, p₁', p₂']
      linear_combination hsc
    have cs : 1 / nsq v ≤ ∑ j, u j ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      rw [uv, one_pow] at h
      rw [div_le_iff₀ hpos]
      exact h
    have cs' : 1 / nsq v' ≤ ∑ j, u' j ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u' v'
      rw [uv', one_pow] at h
      rw [div_le_iff₀ hpos']
      exact h
    have rot : ∑ j, u j ^ 2 + ∑ j, u' j ^ 2 = ∑ j, d₁ j ^ 2 + ∑ j, d₂ j ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by
        simp only [hu, hu']
        linear_combination (d₁ j ^ 2 + d₂ j ^ 2) * hsc)
    rw [e₁, e₂]
    linarith
  set B := 1 / nsq v + 1 / nsq v'
  have hB : ∀ c₂, B - ReadoutFactor.resid low M r₂ c₂ ≤ ReadoutFactor.privSq low M r₁ := fun c₂ => by
    unfold ReadoutFactor.privSq
    exact le_ciInf (fun c₁ => by linarith [key c₁ c₂])
  have h2s : B - ReadoutFactor.privSq low M r₁ ≤ ReadoutFactor.privSq low M r₂ := by
    unfold ReadoutFactor.privSq
    exact le_ciInf (fun c₂ => by have := hB c₂; unfold ReadoutFactor.privSq at this; linarith)
  linarith

omit [Fintype ι] in
/-- The top rows are not both zero when they take the values (cos θ, sin θ) on some move. -/
lemma top_pos (M : Matrix ι ν ℝ) (r₁ r₂ : ι) (θ : ℝ) (v : ν → ℝ)
    (h1 : (M *ᵥ v) r₁ = Real.cos θ) (h2 : (M *ᵥ v) r₂ = Real.sin θ) :
    0 < ∑ j, M r₁ j ^ 2 + ∑ j, M r₂ j ^ 2 := by
  have c1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M r₁ j) v
  have c2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M r₂ j) v
  have e1 : ∑ j, M r₁ j * v j = Real.cos θ := by rw [← h1]; simp [Matrix.mulVec, dotProduct]
  have e2 : ∑ j, M r₂ j * v j = Real.sin θ := by rw [← h2]; simp [Matrix.mulVec, dotProduct]
  rw [e1] at c1
  rw [e2] at c2
  have hsc := Real.sin_sq_add_cos_sq θ
  have hn : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have ha : 0 ≤ ∑ j, M r₁ j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hb : 0 ≤ ∑ j, M r₂ j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_contra hcon
  have h0 : ∑ j, M r₁ j ^ 2 + ∑ j, M r₂ j ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (add_nonneg ha hb)
  have ha0 : ∑ j, M r₁ j ^ 2 = 0 := by linarith
  have hb0 : ∑ j, M r₂ j ^ 2 = 0 := by linarith
  rw [ha0, zero_mul] at c1
  rw [hb0, zero_mul] at c2
  nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]

omit [Fintype ι] in
/-- **Step 4 with the denominator:** `ρ(M) ≥ √(1/C + 1/C′)/√D`. -/
theorem priv_ge [DecidableEq ι] (low : Finset ι) (M : Matrix ι ν ℝ) (r₁ r₂ : ι) (hr : r₁ ≠ r₂) (θ : ℝ)
    (v v' : ν → ℝ) (hv : ∀ l ∈ low, (M *ᵥ v) l = 0) (hv' : ∀ l ∈ low, (M *ᵥ v') l = 0)
    (h1 : (M *ᵥ v) r₁ = Real.cos θ) (h2 : (M *ᵥ v) r₂ = Real.sin θ)
    (h1' : (M *ᵥ v') r₁ = -Real.sin θ) (h2' : (M *ᵥ v') r₂ = Real.cos θ)
    {C C' D : ℝ} (hpos : 0 < nsq v) (hpos' : 0 < nsq v') (hC : nsq v ≤ C) (hC' : nsq v' ≤ C')
    (hD : ∑ r ∈ ({r₁, r₂} : Finset ι), ∑ j, M r j ^ 2 ≤ D) :
    Real.sqrt (1 / C + 1 / C') / Real.sqrt D ≤ ReadoutFactor.priv {r₁, r₂} low M := by
  unfold ReadoutFactor.priv
  rw [Finset.sum_pair hr, Finset.sum_pair hr]
  rw [Finset.sum_pair hr] at hD
  have hnum := num_ge low M r₁ r₂ θ v v' hv hv' h1 h2 h1' h2' hpos hpos'
  have hden := top_pos M r₁ r₂ θ v h1 h2
  have hCC : 1 / C + 1 / C' ≤ 1 / nsq v + 1 / nsq v' :=
    add_le_add (one_div_le_one_div_of_le hpos hC) (one_div_le_one_div_of_le hpos' hC')
  apply div_le_div₀ (Real.sqrt_nonneg _)
  · exact Real.sqrt_le_sqrt (hCC.trans hnum)
  · exact Real.sqrt_pos.mpr hden
  · exact Real.sqrt_le_sqrt hD

/-! ## Step 5: restriction does not increase the top norm -/

/-- **Bessel:** `‖xᵀ Q‖² ≤ ‖x‖²` when `Qᵀ Q = 1`. -/
lemma bessel [DecidableEq μ] (Q : Matrix ν μ ℝ) (hQ : Qᵀ * Q = 1) (x : ν → ℝ) :
    ∑ k, (x ᵥ* Q) k ^ 2 ≤ ∑ j, x j ^ 2 := by
  set y := x ᵥ* Q with hy
  have h0 : 0 ≤ (x - Q *ᵥ y) ⬝ᵥ (x - Q *ᵥ y) :=
    Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  have hxy : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
  have hyx : (Q *ᵥ y) ⬝ᵥ x = y ⬝ᵥ y := by rw [dotProduct_comm, hxy]
  have hyy : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hxy, hyx, hyy] at h0
  have ex : x ⬝ᵥ x = ∑ j, x j ^ 2 := by simp [dotProduct, sq]
  have ey : y ⬝ᵥ y = ∑ k, y k ^ 2 := by simp [dotProduct, sq]
  linarith

omit [Fintype ι] in
/-- **Step 5:** the top rows of `R Q` have squared norm at most that of the top rows of `R`. -/
lemma top_norm_le [DecidableEq μ] (R : Matrix ι ν ℝ) (Q : Matrix ν μ ℝ) (hQ : Qᵀ * Q = 1) (top : Finset ι) :
    ∑ r ∈ top, ∑ k, (R * Q) r k ^ 2 ≤ ∑ r ∈ top, ∑ j, R r j ^ 2 := by
  refine Finset.sum_le_sum (fun r _ => ?_)
  have h := bessel Q hQ (fun j => R r j)
  have e : ∀ k, (R * Q) r k = ((fun j => R r j) ᵥ* Q) k := fun k => by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  simp only [e]
  exact h

/-! ## Part (ii): the arithmetic -/

/-- `1/C + 1/C′ ≥ 4/(C + C′)`. -/
lemma inv_add_inv_ge {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') : 4 / (C + C') ≤ 1 / C + 1 / C' := by
  rw [div_add_div _ _ hC.ne' hC'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (C - C')]

/-- The closed form of part (ii): `1/√S = (1 − F) √((1 + F)/((1 − F) + (1 + F)²))` for `S = 1/(1−F²) + (1+F)/(1−F)²`. -/
lemma closed_form {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F < 1) :
    (1 - F) * Real.sqrt ((1 + F) / ((1 - F) + (1 + F) ^ 2)) =
      1 / Real.sqrt (1 / (1 - F ^ 2) + (1 + F) / (1 - F) ^ 2) := by
  have h1 : 0 < 1 - F := by linarith
  have h2 : 0 < 1 + F := by linarith
  have hX : 0 < (1 - F) + (1 + F) ^ 2 := add_pos h1 (pow_pos h2 2)
  have hY : 0 < (1 - F) ^ 2 * (1 + F) := mul_pos (pow_pos h1 2) h2
  have hS : 1 / (1 - F ^ 2) + (1 + F) / (1 - F) ^ 2 = ((1 - F) + (1 + F) ^ 2) / ((1 - F) ^ 2 * (1 + F)) := by
    have : 1 - F ^ 2 = (1 - F) * (1 + F) := by ring
    rw [this, div_add_div _ _ (mul_pos h1 h2).ne' (pow_pos h1 2).ne', div_eq_div_iff
      (mul_ne_zero (mul_pos h1 h2).ne' (pow_pos h1 2).ne') hY.ne']
    ring
  rw [hS, Real.sqrt_div' ((1 - F) + (1 + F) ^ 2) hY.le, Real.sqrt_mul (sq_nonneg (1 - F)) (1 + F),
    Real.sqrt_sq h1.le, Real.sqrt_div' (1 + F) hX.le, one_div_div]
  ring

/-- **Part (ii) from part (i):** if `0 < C, C′`, `C + C′ ≤ 1/(1−F²) + (1+F)/(1−F)²` and `0 < D ≤ 4`, then
`√(1/C + 1/C′)/√D ≥ (1 − F) √((1 + F)/((1 − F) + (1 + F)²))`. -/
theorem part_ii_arith {F C C' D : ℝ} (hF0 : 0 ≤ F) (hF1 : F < 1) (hC : 0 < C) (hC' : 0 < C')
    (hS : C + C' ≤ 1 / (1 - F ^ 2) + (1 + F) / (1 - F) ^ 2) (hD0 : 0 < D) (hD : D ≤ 4) :
    (1 - F) * Real.sqrt ((1 + F) / ((1 - F) + (1 + F) ^ 2)) ≤ Real.sqrt (1 / C + 1 / C') / Real.sqrt D := by
  rw [closed_form hF0 hF1]
  set S := 1 / (1 - F ^ 2) + (1 + F) / (1 - F) ^ 2 with hSdef
  have hCC : 0 < C + C' := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le hCC hS
  -- 4/S ≤ 4/(C + C′) ≤ 1/C + 1/C′
  have h4 : 4 / S ≤ 1 / C + 1 / C' :=
    (div_le_div_of_nonneg_left (by norm_num) hCC hS).trans (inv_add_inv_ge hC hC')
  have hnum : Real.sqrt (4 / S) ≤ Real.sqrt (1 / C + 1 / C') := Real.sqrt_le_sqrt h4
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hden : Real.sqrt D ≤ 2 := by
    rw [← h4]
    exact Real.sqrt_le_sqrt hD
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have e : Real.sqrt (4 / S) = 2 / Real.sqrt S := by
    rw [Real.sqrt_div' 4 hSpos.le, h4]
  have hsS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  calc 1 / Real.sqrt S = (2 / Real.sqrt S) / 2 := by ring
    _ ≤ (2 / Real.sqrt S) / Real.sqrt D := div_le_div_of_nonneg_left (by positivity) hsD hden
    _ = Real.sqrt (4 / S) / Real.sqrt D := by rw [e]
    _ ≤ Real.sqrt (1 / C + 1 / C') / Real.sqrt D := div_le_div_of_nonneg_right hnum hsD.le

end PrivacyBound

#print axioms PrivacyBound.num_ge
#print axioms PrivacyBound.priv_ge
#print axioms PrivacyBound.top_norm_le
#print axioms PrivacyBound.part_ii_arith
