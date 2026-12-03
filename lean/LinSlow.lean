/-
LinSlow.lean — Lean round 4 (compiled on Lean v4.28.0 / Mathlib v4.28.0: no sorry, axioms propext, Classical.choice, Quot.sound): the top band moves slowly under linearised gradient descent near a
small-product start. Self-contained: imports only Mathlib. All statements were derived by hand; S2's bound was checked numerically
on 30 Haar starts of the serial circuit, E = 24 (max ratio |∇c_E| / bound = 0.68).

Three parts:
  S1  one linearised GD step changes any residual coordinate by at most 2 (|j|/σ) |R|, if the step is stable (η σ² ≤ 2)
  S2  product rule: the derivative of a product of factors of modulus ≤ 1 along a perturbation of one factor is at most
      2 × (product of the other factors), if that factor's derivative is at most 2 (true for the no-flip factors of
      `serial_top_product` along a Pauli direction of one gate)
  S3  T stable linearised steps with non-increasing residual change a coordinate by at most 2 T (|j|/σ) |R₀|
Paper use (not in Lean): with j the top coefficient's row, |j| ≤ C √E · max_l ∏_{k≠l} |φ_k| (S2 summed over the gates), which is
e^{-Θ(E)} at a Haar start (round 3, `slln_log`); hence fitting the top band from there needs e^{Θ(E)} linearised steps.
Scope: linearised dynamics around fixed gates only. It does NOT say that gradient descent fails: real paths leave the linear
regime, and the top coefficient is then carried up with the lower ones (NB19).
-/
import Mathlib

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace LinSlow

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-! ## S1 — one stable linearised step -/

/-- Linearised GD step on the residual: the parameters move by `-η g` with `g = Jᵀ R` the gradient, so a residual coordinate whose
Jacobian row is `j` changes by `-η ⟪j, g⟫`. With `‖g‖ ≤ σ ‖R‖` (σ = largest singular value of J) and a stable step `η σ² ≤ 2`, the
change is at most `2 (‖j‖ / σ) ‖R‖`. -/
theorem step_change_le (j g : P) (η σ normR : ℝ) (hη : 0 ≤ η) (hσ : 0 < σ) (hR : 0 ≤ normR)
    (hg : ‖g‖ ≤ σ * normR) (hstab : η * σ ^ 2 ≤ 2) :
    |η * ⟪j, g⟫| ≤ 2 * (‖j‖ / σ) * normR := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hj : 0 ≤ ‖j‖ := norm_nonneg j
  have h1 : |⟪j, g⟫| ≤ ‖j‖ * ‖g‖ := abs_real_inner_le_norm j g
  have h2 : |η * ⟪j, g⟫| = η * |⟪j, g⟫| := by rw [abs_mul, abs_of_nonneg hη]
  have h3 : η * |⟪j, g⟫| ≤ η * (‖j‖ * (σ * normR)) :=
    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hg hj)) hη
  have h4 : η * (‖j‖ * (σ * normR)) ≤ 2 * (‖j‖ / σ) * normR := by
    have hk : 0 ≤ ‖j‖ * normR := mul_nonneg hj hR
    have e1 : η * (‖j‖ * (σ * normR)) = (η * σ ^ 2) * (‖j‖ * normR) / σ := by
      field_simp
    have e2 : 2 * (‖j‖ / σ) * normR = 2 * (‖j‖ * normR) / σ := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstab hk) hσ.le
  rw [h2]
  exact h3.trans h4

/-! ## S3 — many steps -/

/-- `T` linearised steps (fixed row `j`, the linearisation point does not move), stable step sizes, residual norms that do not grow:
the coordinate `r` moves by at most `2 T (‖j‖/σ) ‖R₀‖`. -/
theorem coord_change_le (j : P) (g : ℕ → P) (η normR : ℕ → ℝ) (r : ℕ → ℝ) (σ : ℝ) (T : ℕ)
    (hσ : 0 < σ) (hη : ∀ t, 0 ≤ η t) (hstab : ∀ t, η t * σ ^ 2 ≤ 2)
    (hRmono : ∀ t, normR t ≤ normR 0) (hRnn : ∀ t, 0 ≤ normR t)
    (hg : ∀ t, ‖g t‖ ≤ σ * normR t)
    (hstep : ∀ t, r (t + 1) = r t - η t * ⟪j, g t⟫) :
    |r T - r 0| ≤ 2 * T * (‖j‖ / σ) * normR 0 := by
  have hc : 0 ≤ 2 * (‖j‖ / σ) := by
    have := norm_nonneg j
    have : 0 ≤ ‖j‖ / σ := div_nonneg this hσ.le
    linarith
  induction T with
  | zero => simp
  | succ n ih =>
    have hs := step_change_le j (g n) (η n) σ (normR n) (hη n) hσ (hRnn n) (hg n) (hstab n)
    have hm : 2 * (‖j‖ / σ) * normR n ≤ 2 * (‖j‖ / σ) * normR 0 :=
      mul_le_mul_of_nonneg_left (hRmono n) hc
    have hs' := hs.trans hm
    have e : r (n + 1) - r 0 = (r n - r 0) - η n * ⟪j, g n⟫ := by
      rw [hstep n]; ring
    rw [e]
    have a1 := abs_le.mp ih
    have a2 := abs_le.mp hs'
    have target : 2 * ((n + 1 : ℕ) : ℝ) * (‖j‖ / σ) * normR 0
        = 2 * (n : ℝ) * (‖j‖ / σ) * normR 0 + 2 * (‖j‖ / σ) * normR 0 := by
      push_cast; ring
    rw [target]
    exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-- S3' — the same as a lower bound on the number of steps: to move the coordinate by `Δ > 0` needs at least
`Δ σ / (2 ‖j‖ ‖R₀‖)` steps. -/
theorem steps_ge (j : P) (g : ℕ → P) (η normR : ℕ → ℝ) (r : ℕ → ℝ) (σ Δ : ℝ) (T : ℕ)
    (hσ : 0 < σ) (hη : ∀ t, 0 ≤ η t) (hstab : ∀ t, η t * σ ^ 2 ≤ 2)
    (hR0 : 0 < normR 0) (hRmono : ∀ t, normR t ≤ normR 0) (hRnn : ∀ t, 0 ≤ normR t)
    (hg : ∀ t, ‖g t‖ ≤ σ * normR t)
    (hstep : ∀ t, r (t + 1) = r t - η t * ⟪j, g t⟫)
    (hj : 0 < ‖j‖) (hmove : Δ ≤ |r T - r 0|) :
    Δ * σ / (2 * ‖j‖ * normR 0) ≤ T := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have h := coord_change_le j g η normR r σ T hσ hη hstab hRmono hRnn hg hstep
  have hpos : 0 < 2 * ‖j‖ * normR 0 := mul_pos (mul_pos two_pos hj) hR0
  rw [div_le_iff₀ hpos]
  have h2 : Δ ≤ 2 * T * (‖j‖ / σ) * normR 0 := hmove.trans h
  calc Δ * σ ≤ (2 * T * (‖j‖ / σ) * normR 0) * σ := mul_le_mul_of_nonneg_right h2 hσ.le
    _ = (T : ℝ) * (2 * ‖j‖ * normR 0) := by
      field_simp

/-! ## S2 — the product rule bound for the top coefficient -/

/-- Factors `f k t` (complex, modulus ≤ 1), only factor `l` depends on the parameter, with derivative of modulus ≤ 2. Then the
product's derivative has modulus at most `2 ∏_{k ≠ l} ‖f k t‖`. (For the serial circuit: `f k` = the no-flip factors `phiS` of
`serial_top_product`, the parameter = one Lie coordinate of gate `l`; `‖phiS‖ ≤ 1` for unitary gates, and its derivative along a
Pauli direction has modulus ≤ 2.) -/
theorem prod_deriv_le {n : ℕ} (f : Fin n → ℝ → ℂ) (f' : ℂ) (l : Fin n) (t : ℝ)
    (hconst : ∀ k, k ≠ l → ∀ s, f k s = f k t)
    (hl : HasDerivAt (f l) f' t) (hf' : ‖f'‖ ≤ 2) :
    ∃ D : ℂ, HasDerivAt (fun s => ∏ k, f k s) D t ∧ ‖D‖ ≤ 2 * ∏ k ∈ Finset.univ.erase l, ‖f k t‖ := by
  have hfun : (fun s => ∏ k, f k s) = fun s => f l s * ∏ k ∈ Finset.univ.erase l, f k t := by
    funext s
    rw [← Finset.mul_prod_erase Finset.univ (fun k => f k s) (Finset.mem_univ l)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    exact hconst k (Finset.ne_of_mem_erase hk) s
  refine ⟨f' * ∏ k ∈ Finset.univ.erase l, f k t, ?_, ?_⟩
  · rw [hfun]
    exact hl.mul_const _
  · rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right hf' (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- S2' — the derivative of a no-flip factor `conj(M₀₀) M₁₁` along a perturbation `M ↦ M + s δ` with entries of `δ` of modulus ≤ 1 and
entries of `M` of modulus ≤ 1 has modulus ≤ 2. -/
theorem noflip_factor_deriv_le (a b da db : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hda : ‖da‖ ≤ 1) (hdb : ‖db‖ ≤ 1) :
    ‖(starRingEnd ℂ) da * b + (starRingEnd ℂ) a * db‖ ≤ 2 := by
  have e : ‖(starRingEnd ℂ) da * b‖ + ‖(starRingEnd ℂ) a * db‖ = ‖da‖ * ‖b‖ + ‖a‖ * ‖db‖ := by
    simp
  calc ‖(starRingEnd ℂ) da * b + (starRingEnd ℂ) a * db‖
      ≤ ‖(starRingEnd ℂ) da * b‖ + ‖(starRingEnd ℂ) a * db‖ := norm_add_le _ _
    _ = ‖da‖ * ‖b‖ + ‖a‖ * ‖db‖ := e
    _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul hda hb (norm_nonneg _) zero_le_one)
        (mul_le_mul ha hdb (norm_nonneg _) zero_le_one)
    _ = 2 := by norm_num

end LinSlow

#print axioms LinSlow.step_change_le
#print axioms LinSlow.coord_change_le
#print axioms LinSlow.steps_ge
#print axioms LinSlow.prod_deriv_le
#print axioms LinSlow.noflip_factor_deriv_le
