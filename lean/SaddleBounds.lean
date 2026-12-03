/-
SaddleBounds.lean — Lean round 5: why stalls of the serial circuit look the way they do, and why leaving them is
slow. Self-contained (imports only Mathlib), same style as LinSlow.lean.

Setting (paper, not in Lean): residual rows R (Re c_0..c_E, Im c_1..c_E), loss L = |R|²/V, gradient g = (2/V) Jᵀ R in the Lie
coordinates of the gates. K = span of the lower rows (all rows except Re, Im c_E) in parameter space. Each top row t_j splits as
t_j = π_j + p_j with π_j ∈ K and p_j ∈ Kᗮ (orthogonal projection); the p_j span the private subspace.

  T10  the private pull (2/V) Σ_j r_j p_j is never longer than the gradient: a near-critical point with a top residual must have a
       small private pull (necessary condition for a stall; NOT a sufficient one)
  T11  along a direction u ∈ Kᗮ the lower rows have zero slope and each top row has slope ⟪p_j, u⟫; the curvature of L along a line is
       (2/V) Σ (R'_i² + R_i R''_i); with the lower band fitted it is at most (2/V)(Σ_j ⟪p_j,u⟫² − κ): negative as soon as the top
       residual's second-order term κ beats the private slopes
  T12  linearised escape from a strict saddle with stable steps (η λ_max ≤ 2): growing the escape coordinate by a factor D takes at
       least λ_max log D / (2 |λ_min|) steps (cf. Du et al. 2017 for the non-linearised statement)
Scope: T10 and T11 are exact statements about the gradient and the curvature at a point; T12 is about the linearised dynamics only.
None of them says which runs stall, or that stalls are saddles rather than local minima.
-/
import Mathlib

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace SaddleBounds

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Two vectors that are orthogonal to each other: the second is no longer than their sum (Pythagoras). -/
theorem norm_le_of_orth (s q : P) (h : ⟪s, q⟫ = 0) : ‖q‖ ≤ ‖s + q‖ := by
  have h1 : ‖s + q‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, q⟫ + ‖q‖ ^ 2 := norm_add_sq_real s q
  rw [h, mul_zero, add_zero] at h1
  have h2 : ‖q‖ ^ 2 ≤ ‖s + q‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg ‖s‖]
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg (s + q), norm_nonneg q]

/-- A vector of `K` and a vector of `Kᗮ` are orthogonal. -/
theorem inner_mem_orth (K : Submodule ℝ P) {u v : P} (hu : u ∈ K) (hv : v ∈ Kᗮ) : ⟪u, v⟫ = 0 := by
  exact Submodule.inner_right_of_mem_orthogonal hu hv

/-- A scaled combination of members of a submodule is a member (stated for an explicit submodule `S`, so that `Kᗮ` is not unfolded). -/
theorem smul_sum_mem (S : Submodule ℝ P) {n : ℕ} (c : ℝ) (r : Fin n → ℝ) (v : Fin n → P) (h : ∀ j, v j ∈ S) :
    c • ∑ j, r j • v j ∈ S :=
  S.smul_mem c (S.sum_mem fun j _ => S.smul_mem (r j) (h j))

/-! ## T10 — a stall needs a small private pull -/

/-- T10 (vector form). `gl` (the lower pull) and `gin` (the part of the top pull inside `K`) lie in `K`, `gout` (the private pull) in
`Kᗮ`; the gradient is their sum. Then the private pull is at most the gradient. -/
theorem private_pull_le_grad (K : Submodule ℝ P) (gl gin gout : P) (hl : gl ∈ K) (hin : gin ∈ K) (hout : gout ∈ Kᗮ) :
    ‖gout‖ ≤ ‖gl + gin + gout‖ :=
  norm_le_of_orth (gl + gin) gout (inner_mem_orth K (K.add_mem hl hin) hout)

/-- T10 (row form, the circuit's gradient). Lower rows `low i ∈ K` with residuals `rl i`; top rows `piT j + pT j` with `piT j ∈ K`,
`pT j ∈ Kᗮ` and residuals `rt j`; the gradient is `c • (Σ rl i • low i + Σ rt j • (piT j + pT j))` (c = 2/V). The private pull
`c • Σ rt j • pT j` is never longer than the gradient. -/
theorem private_pull_le_grad_rows (K : Submodule ℝ P) {m n : ℕ} (low : Fin m → P) (piT pT : Fin n → P) (rl : Fin m → ℝ)
    (rt : Fin n → ℝ) (c : ℝ) (hlow : ∀ i, low i ∈ K) (hpi : ∀ j, piT j ∈ K) (hp : ∀ j, pT j ∈ Kᗮ) :
    ‖c • ∑ j, rt j • pT j‖ ≤ ‖c • (∑ i, rl i • low i + ∑ j, rt j • (piT j + pT j))‖ := by
  have e : c • (∑ i, rl i • low i + ∑ j, rt j • (piT j + pT j))
      = c • ∑ i, rl i • low i + c • ∑ j, rt j • piT j + c • ∑ j, rt j • pT j := by
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [e]
  apply private_pull_le_grad K
  · exact smul_sum_mem K c rl low hlow
  · exact smul_sum_mem K c rt piT hpi
  · exact smul_sum_mem Kᗮ c rt pT hp

/-- T10' (no stall with a large private pull): if the gradient is at most `ε`, so is the private pull. -/
theorem no_stall (K : Submodule ℝ P) (gl gin gout : P) (hl : gl ∈ K) (hin : gin ∈ K) (hout : gout ∈ Kᗮ) (ε : ℝ)
    (hg : ‖gl + gin + gout‖ ≤ ε) : ‖gout‖ ≤ ε :=
  (private_pull_le_grad K gl gin gout hl hin hout).trans hg

/-- T10'' (descent): under gradient flow `dL/dt = -‖g‖²`, the loss falls at least at the rate `‖private pull‖²`. -/
theorem descent_ge_private (K : Submodule ℝ P) (gl gin gout : P) (hl : gl ∈ K) (hin : gin ∈ K) (hout : gout ∈ Kᗮ) :
    ‖gout‖ ^ 2 ≤ ‖gl + gin + gout‖ ^ 2 := by
  have h := private_pull_le_grad K gl gin gout hl hin hout
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-! ## T11 — curvature along the non-lower directions -/

/-- Along `u ∈ Kᗮ` a lower row (in `K`) has slope 0. -/
theorem lower_slope_zero (K : Submodule ℝ P) (l u : P) (hl : l ∈ K) (hu : u ∈ Kᗮ) : ⟪l, u⟫ = 0 :=
  inner_mem_orth K hl hu

/-- Along `u ∈ Kᗮ` a top row `π + p` (π ∈ K) has the slope of its private part. -/
theorem top_slope_eq_private (K : Submodule ℝ P) (pi p u : P) (hpi : pi ∈ K) (hu : u ∈ Kᗮ) : ⟪pi + p, u⟫ = ⟪p, u⟫ := by
  rw [inner_add_left, inner_mem_orth K hpi hu, zero_add]

/-- ... and that slope is at most `‖p‖ ‖u‖`. -/
theorem top_slope_le (K : Submodule ℝ P) (pi p u : P) (hpi : pi ∈ K) (hu : u ∈ Kᗮ) : |⟪pi + p, u⟫| ≤ ‖p‖ * ‖u‖ := by
  rw [top_slope_eq_private K pi p u hpi hu]
  exact abs_real_inner_le_norm p u

/-- T11a (curvature of a sum of squares along a line). If `R i` has derivative `R1 i t` at every `t` and `R1 i` has derivative
`R2 i` at 0, then the derivative of `(2/V) Σ R_i R1_i` (the slope of `(1/V) Σ R_i²`) at 0 is `(2/V) Σ (R1_i(0)² + R_i(0) R2_i)`. -/
theorem curvature_sum_sq {n : ℕ} (R R1 : Fin n → ℝ → ℝ) (R2 : Fin n → ℝ) (V : ℝ)
    (h1 : ∀ i t, HasDerivAt (R i) (R1 i t) t) (h2 : ∀ i, HasDerivAt (R1 i) (R2 i) 0) :
    HasDerivAt (fun t => 2 / V * ∑ i, R i t * R1 i t) (2 / V * ∑ i, (R1 i 0 * R1 i 0 + R i 0 * R2 i)) 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t => R i t * R1 i t) (R1 i 0 * R1 i 0 + R i 0 * R2 i) 0 :=
    fun i _ => (h1 i 0).mul (h2 i)
  have hs := HasDerivAt.sum h
  rw [Finset.sum_fn] at hs
  exact hs.const_mul (2 / V)

/-- T11b (negative curvature once the lower band is fitted). Lower residuals `rl` with slopes `rl1` and second derivatives `rl2`,
top residuals `rt`, `rt1`, `rt2`. If the lower band is fitted (`rl = 0`), the direction does not move it (`rl1 = 0`), the top slopes
satisfy `Σ rt1² ≤ A` (by T11: `A = Σ ‖p_j‖² ‖u‖²`) and the top second-order term is `Σ rt rt2 ≤ -κ`, then the curvature is at most
`(2/V)(A - κ)`; negative when `κ > A`. -/
theorem curvature_bound {m n : ℕ} (rl rl1 rl2 : Fin m → ℝ) (rt rt1 rt2 : Fin n → ℝ) (V A κ : ℝ) (hV : 0 < V)
    (hl0 : ∀ i, rl i = 0) (hl1 : ∀ i, rl1 i = 0) (hA : ∑ j, rt1 j * rt1 j ≤ A) (hκ : ∑ j, rt j * rt2 j ≤ -κ) :
    2 / V * (∑ i, (rl1 i * rl1 i + rl i * rl2 i) + ∑ j, (rt1 j * rt1 j + rt j * rt2 j)) ≤ 2 / V * (A - κ) := by
  have e1 : ∑ i, (rl1 i * rl1 i + rl i * rl2 i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hl0 i, hl1 i]; ring
  have e2 : ∑ j, (rt1 j * rt1 j + rt j * rt2 j) = ∑ j, rt1 j * rt1 j + ∑ j, rt j * rt2 j := Finset.sum_add_distrib
  rw [e1, e2, zero_add]
  have hc : 0 ≤ 2 / V := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hc

/-! ## T12 — linearised escape from a strict saddle is slow -/

/-- T12. Linearised gradient descent along the most negative Hessian direction: `x (t+1) = (1 + η λ) x t` with `λ = |λ_min| > 0`,
a stable step `η λ_max ≤ 2`, and `x 0 > 0`. If after `T` steps the coordinate has grown by a factor `D > 0`, then
`T ≥ λ_max log D / (2 λ)`. -/
theorem escape_steps (x : ℕ → ℝ) (η lam lmax D : ℝ) (T : ℕ) (hη : 0 ≤ η) (hlam : 0 < lam) (hlmax : 0 < lmax)
    (hstab : η * lmax ≤ 2) (hx0 : 0 < x 0) (hstep : ∀ t, x (t + 1) = (1 + η * lam) * x t) (hD : 0 < D)
    (hgrow : D * x 0 ≤ x T) :
    Real.log D * lmax / (2 * lam) ≤ T := by
  set a := η * lam with ha
  have ha0 : 0 ≤ a := mul_nonneg hη hlam.le
  -- x t ≥ 0 and x t ≤ exp (a t) x 0
  have hnn : ∀ t, 0 ≤ x t := by
    intro t
    induction t with
    | zero => exact hx0.le
    | succ k ih => rw [hstep k]; exact mul_nonneg (by linarith) ih
  have hub : ∀ t : ℕ, x t ≤ Real.exp (a * t) * x 0 := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      have e1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have e2 : Real.exp (a * ((k + 1 : ℕ) : ℝ)) = Real.exp a * Real.exp (a * k) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [e2]
      calc (1 + a) * x k ≤ (1 + a) * (Real.exp (a * k) * x 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ Real.exp a * (Real.exp (a * k) * x 0) :=
            mul_le_mul_of_nonneg_right e1 (mul_nonneg (Real.exp_pos _).le hx0.le)
        _ = Real.exp a * Real.exp (a * k) * x 0 := by ring
  -- D ≤ exp (a T)
  have hDle : D ≤ Real.exp (a * T) := by
    have h := hgrow.trans (hub T)
    exact le_of_mul_le_mul_right h hx0
  have hlog : Real.log D ≤ a * T := by
    rw [Real.log_le_iff_le_exp hD]; exact hDle
  -- a T = η λ T ≤ (2 / λ_max) λ T
  have haT : a * T * lmax ≤ 2 * lam * T := by
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have : a * lmax ≤ 2 * lam := by
      rw [ha]; nlinarith [hstab, hlam]
    nlinarith [this, hT]
  have hpos : 0 < 2 * lam := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [hlog, haT, hlmax]

end SaddleBounds

#print axioms SaddleBounds.norm_le_of_orth
#print axioms SaddleBounds.private_pull_le_grad
#print axioms SaddleBounds.private_pull_le_grad_rows
#print axioms SaddleBounds.no_stall
#print axioms SaddleBounds.descent_ge_private
#print axioms SaddleBounds.top_slope_le
#print axioms SaddleBounds.curvature_sum_sq
#print axioms SaddleBounds.curvature_bound
#print axioms SaddleBounds.escape_steps
