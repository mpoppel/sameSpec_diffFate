/-
PrivatePull.lean — Lemma 5.1 (private pull and smallest singular value) for the paper's circuit, and the closed equation of
Corollary A.13 (round 1, 23 Nov 2026; written by Claude).

Setting, as in the paper (Section 3, Definition 5.1), for the serial circuit with one gate per block (`tbl = 1`), E = `L` ≥ 1:
  * training inputs: the 2E+1 equispaced points `eqGrid L x₀` (the paper takes x₀ = −π), targets `y` on them;
  * loss  L = (1/V)·(1/n)·Σᵢ (f(xᵢ) − yᵢ)²  (`loss`), n = 2E+1; the paper takes V = Var(f*); every statement holds for every V;
  * c̃ = `gateCoeffVec` (unweighted), the target's coefficients c̃* = (Bᵀy)_r / (BᵀB)_rr on the grid (`cstar`; for a target of
    degree ≤ E these are its coefficients), Parseval weights D = diag(1, √2, …, √2) (`Dw`);
  * the paper's (weighted) Jacobian J = D·J̃ (`Jw`, rows `Jw L W r`), residuals r = D(c̃ − c̃*) (`rvec`);
  * gradient in the Lie coordinates of the gates (W_l ↦ W_l e^{iθ·σ}): `grad`, with ∂_j L the derivative along `lieCurve`
    (`grad_formula`: ∇L = (2/V) Jᵀ r);
  * K = span of the lower rows of J, P⊥ the orthogonal projection onto K^⊥ (`Pp`, characterised by `Pp_spec`, unique by
    `Pp_unique`); q = (2/V) P⊥ J_topᵀ r_top (`q`);
  * gradient flow: gates moving with Lie-coordinate velocity θ̇ = −∇L, i.e. d/dt G = Σ_j θ̇_j ∂_j G with ∂_j G the velocity of
    the curve that moves gate j along `lieCurve` (`dir`, `IsGradFlow`).

Results:
  * `grad_formula`       ∂_j L = (2/V) (Jᵀ r)_j;
  * `private_pull`       Lemma 5.1(i), first claim: q = P⊥ ∇L;
  * `descent`            Lemma 5.1(i), second claim: along gradient flow dL/dt = −‖∇L‖² ≤ −‖q‖²;
  * `smin_le_private`    Lemma 5.1(ii): σ_min(J) ≤ ‖P⊥ J_topᵀ‖₂ ≤ ρ ‖J_top‖_F, with ρ = `RigidPrivate.pf` (Definition 5.1);
  * `coeff_flow`         Corollary A.13, closed equation: near W, along gradient flow, ċ = −(2/V) Φ(c)(c − c*) with c, c* weighted.
-/
import Mathlib
import PhaseLocking
import RigidSmooth
import RigidUniform
import RigidPrivate

open Matrix Filter Topology RigidSmooth
open scoped RealInnerProductSpace

noncomputable section

namespace PrivatePull

variable (L : ℕ)

/-! ## Parseval weights and the split into lower and top rows -/

/-- Parseval weight `D_r`. -/
def Dw (r : Fin (2 * L + 1)) : ℝ := if (r : ℕ) = 0 then 1 else Real.sqrt 2

/-- `D_r²`. -/
def Dsq (r : Fin (2 * L + 1)) : ℝ := if (r : ℕ) = 0 then 1 else 2

/-- Diagonal of `BᵀB` on the grid. -/
def Lam (r : Fin (2 * L + 1)) : ℝ := if (r : ℕ) = 0 then (2 * L + 1 : ℝ) else 2 * (2 * L + 1 : ℝ)

lemma Dw_mul_self (r : Fin (2 * L + 1)) : Dw L r * Dw L r = Dsq L r := by
  unfold Dw Dsq
  split_ifs
  · norm_num
  · exact Real.mul_self_sqrt (by norm_num)

lemma Dw_ne_zero (r : Fin (2 * L + 1)) : Dw L r ≠ 0 := by
  unfold Dw
  split_ifs
  · norm_num
  · exact (Real.sqrt_pos.mpr (by norm_num)).ne'

lemma Lam_ne_zero (r : Fin (2 * L + 1)) : Lam L r ≠ 0 := by
  unfold Lam
  split_ifs <;> positivity

lemma Lam_div (r : Fin (2 * L + 1)) : Lam L r / (2 * L + 1 : ℝ) = Dsq L r := by
  have hn : (2 * L + 1 : ℝ) ≠ 0 := by positivity
  unfold Lam Dsq
  split_ifs
  · rw [div_self hn]
  · rw [mul_div_assoc, div_self hn, mul_one]

lemma sum_split (f : Fin (2 * L + 1) → ℝ) :
    ∑ r, f r = ∑ r ∈ RigidPrivate.lowF L, f r + ∑ r ∈ RigidPrivate.topF L, f r := by
  unfold RigidPrivate.lowF RigidPrivate.topF
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm

lemma not_low_of_top {r : Fin (2 * L + 1)} (h : r ∈ RigidPrivate.topF L) : r ∉ RigidPrivate.lowF L := by
  unfold RigidPrivate.topF at h
  unfold RigidPrivate.lowF
  intro h'
  exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2

lemma not_top_of_low {r : Fin (2 * L + 1)} (h : r ∈ RigidPrivate.lowF L) : r ∉ RigidPrivate.topF L :=
  fun h' => not_low_of_top L h' h

lemma top_ne_zero (hL : 0 < L) (t : Fin (2 * L + 1)) (ht : t ∈ RigidPrivate.topF L) : (t : ℕ) ≠ 0 := by
  have := (RigidPrivate.mem_topF L hL t).mp ht
  omega

/-! ## Loss on the grid and its gradient -/

variable (x₀ V : ℝ) (y : Fin (2 * L + 1) → ℝ)

/-- The real Fourier design matrix `B` of the grid. -/
def Bm : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ := designMatrix L (eqGrid L x₀)

lemma Bm_gram : (Bm L x₀)ᵀ * Bm L x₀ = Matrix.diagonal (Lam L) := by
  unfold Bm Lam
  exact design_gram_eqGrid L x₀

/-- Coefficients of the target on the grid. -/
def cstar (r : Fin (2 * L + 1)) : ℝ := (y ᵥ* Bm L x₀) r / Lam L r

/-- The loss: mean squared error on the grid divided by `V`. -/
def loss (W : Gates L 1 (Fin 2)) : ℝ :=
  1 / V * (1 / (2 * L + 1 : ℝ) * ∑ i, (gateModel L 1 W (eqGrid L x₀ i) - y i) ^ 2)

lemma model_grid (G : Gates L 1 (Fin 2)) (i : Fin (2 * L + 1)) :
    gateModel L 1 G (eqGrid L x₀ i) = (Bm L x₀ *ᵥ gateCoeffVec L 1 G) i := by
  rw [gate_model_eq_design]
  simp [Bm, mulVec, dotProduct, designEntry, designMatrix]

lemma key_sum (c d : Fin (2 * L + 1) → ℝ) :
    1 / (2 * L + 1 : ℝ) * ∑ i, ((Bm L x₀ *ᵥ c) i - y i) * (Bm L x₀ *ᵥ d) i =
      ∑ r, Dsq L r * (c r - cstar L x₀ y r) * d r := by
  have hdot : ∑ i, ((Bm L x₀ *ᵥ c) i - y i) * (Bm L x₀ *ᵥ d) i = ((Bm L x₀ *ᵥ c - y) ᵥ* Bm L x₀) ⬝ᵥ d := by
    rw [← dotProduct_mulVec]
    rfl
  have hv : ∀ r, ((Bm L x₀ *ᵥ c - y) ᵥ* Bm L x₀) r = Lam L r * c r - (y ᵥ* Bm L x₀) r := by
    intro r
    rw [sub_vecMul, Pi.sub_apply, ← vecMul_transpose, vecMul_vecMul, Bm_gram, vecMul_diagonal, mul_comm]
  rw [hdot]
  simp only [dotProduct, hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Lam_div L r]
  unfold cstar
  have hl := Lam_ne_zero L r
  have hn : (2 * L + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The loss along any differentiable motion of the coefficients. -/
lemma loss_hasDerivAt (Γ : ℝ → Gates L 1 (Fin 2)) (t : ℝ) (d : Fin (2 * L + 1) → ℝ)
    (hd : ∀ r, HasDerivAt (fun s => gateCoeffVec L 1 (Γ s) r) (d r) t) :
    HasDerivAt (fun s => loss L x₀ V y (Γ s))
      (2 / V * ∑ r, Dsq L r * (gateCoeffVec L 1 (Γ t) r - cstar L x₀ y r) * d r) t := by
  have hu : ∀ i, HasDerivAt (fun s => (Bm L x₀ *ᵥ gateCoeffVec L 1 (Γ s)) i - y i) ((Bm L x₀ *ᵥ d) i) t := by
    intro i
    simp only [mulVec, dotProduct]
    exact (HasDerivAt.fun_sum fun r _ => (hd r).const_mul (Bm L x₀ i r)).sub_const (y i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hu i).pow 2
  have hL := (hsum.const_mul (1 / (2 * L + 1 : ℝ))).const_mul (1 / V)
  have hf : (fun s => loss L x₀ V y (Γ s)) = fun s => 1 / V * (1 / (2 * L + 1 : ℝ) *
      ∑ i, ((Bm L x₀ *ᵥ gateCoeffVec L 1 (Γ s)) i - y i) ^ 2) := by
    funext s
    unfold loss
    simp only [model_grid]
  rw [hf]
  convert hL using 1
  have e1 : ∑ i, ((2 : ℕ) : ℝ) * ((Bm L x₀ *ᵥ gateCoeffVec L 1 (Γ t)) i - y i) ^ (2 - 1) * (Bm L x₀ *ᵥ d) i =
      2 * ∑ i, ((Bm L x₀ *ᵥ gateCoeffVec L 1 (Γ t)) i - y i) * (Bm L x₀ *ᵥ d) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  rw [e1, ← key_sum L x₀ y]
  ring

/-- The weighted Jacobian `J = D J̃` (rows `Jw L W r`). -/
def Jw (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) (j : SIdx L 1) : ℝ := Dw L r * gateJ L 1 W r j

/-- Weighted residuals `r = D (c̃ − c̃*)`. -/
def rvec (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : ℝ := Dw L r * (gateCoeffVec L 1 W r - cstar L x₀ y r)

/-- `D² (c̃ − c̃*)`. -/
def uvec (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : ℝ := Dsq L r * (gateCoeffVec L 1 W r - cstar L x₀ y r)

/-- The gradient `∇L = (2/V) Jᵀ r` in Lie coordinates. -/
def grad (W : Gates L 1 (Fin 2)) (j : SIdx L 1) : ℝ := 2 / V * ∑ r, Jw L W r j * rvec L x₀ y W r

lemma grad_eq (W : Gates L 1 (Fin 2)) (j : SIdx L 1) :
    grad L x₀ V y W j = 2 / V * ∑ r, Dsq L r * (gateCoeffVec L 1 W r - cstar L x₀ y r) * gateJ L 1 W r j := by
  unfold grad Jw rvec
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Dw_mul_self]
  ring

lemma grad_vec (W : Gates L 1 (Fin 2)) :
    grad L x₀ V y W = (2 / V) • ((gateJ L 1 W)ᵀ *ᵥ uvec L x₀ y W) := by
  funext j
  rw [grad_eq]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, uvec]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **∇L = (2/V) Jᵀ r**: the derivative of the loss along each Lie coordinate. -/
theorem grad_formula (W : Gates L 1 (Fin 2)) (j : SIdx L 1) :
    HasDerivAt (fun s => loss L x₀ V y (perturb W (j.1, j.2.1) (lieCurve (W (j.1, j.2.1)) (pauli j.2.2) s)))
      (grad L x₀ V y W j) 0 := by
  have h := loss_hasDerivAt L x₀ V y (fun s => perturb W (j.1, j.2.1) (lieCurve (W (j.1, j.2.1)) (pauli j.2.2) s)) 0
    (fun r => gateJ L 1 W r j) (fun r => gateCoeffVec_hasDerivAt L 1 W j r)
  rw [grad_eq]
  simp only [lieCurve_zero, perturb_self] at h
  exact h

/-! ## Gradient flow and the chain rule -/

/-- Velocity of the gates when gate `j.1` moves along `lieCurve` in coordinate `j` (the derivative at s = 0). -/
def dir (G : Gates L 1 (Fin 2)) (j : SIdx L 1) : GV L :=
  Function.update (0 : GV L) (j.1, j.2.1) (fun a b => (G (j.1, j.2.1) * (Complex.I • pauli j.2.2)) a b)

/-- `ċ = J̃ θ̇` along any motion of the gates with Lie-coordinate velocity `θ̇`. -/
lemma coeff_hasDerivAt (Γ : ℝ → Gates L 1 (Fin 2)) (θd : SIdx L 1 → ℝ) (t : ℝ)
    (h : HasDerivAt (fun s => ofG (Γ s)) (∑ j, θd j • dir L (Γ t) j) t) (r : Fin (2 * L + 1)) :
    HasDerivAt (fun s => gateCoeffVec L 1 (Γ s) r) (∑ j, gateJ L 1 (Γ t) r j * θd j) t := by
  have hdiff : Differentiable ℝ (Phi L) := by
    exact (Phi_cd L (n := 1)).differentiable one_ne_zero
  have hc := (hdiff (ofG (Γ t))).hasFDerivAt.comp_hasDerivAt t h
  have hv : fderiv ℝ (Phi L) (ofG (Γ t)) (∑ j, θd j • dir L (Γ t) j) =
      fun r => ∑ j, gateJ L 1 (Γ t) r j * θd j := by
    rw [map_sum]
    simp only [map_smul]
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun (gateJ_col L (Γ t) j) r
    simp only at hj
    rw [hj]
    unfold dir
    ring
  rw [hv] at hc
  have := hasDerivAt_pi.mp hc r
  simpa [Phi, Function.comp] using this

/-- Gradient flow in Lie coordinates: the gates move with velocity `θ̇ = −∇L`. -/
def IsGradFlow (Γ : ℝ → Gates L 1 (Fin 2)) : Prop :=
  ∀ t, HasDerivAt (fun s => ofG (Γ s)) (∑ j, (-grad L x₀ V y (Γ t) j) • dir L (Γ t) j) t

/-- Along gradient flow, `dL/dt = −‖∇L‖²`. -/
theorem flow_loss (Γ : ℝ → Gates L 1 (Fin 2)) (hΓ : IsGradFlow L x₀ V y Γ) (t : ℝ) :
    HasDerivAt (fun s => loss L x₀ V y (Γ s)) (-(∑ j, grad L x₀ V y (Γ t) j ^ 2)) t := by
  have hc := fun r => coeff_hasDerivAt L Γ (fun j => -grad L x₀ V y (Γ t) j) t (hΓ t) r
  have h := loss_hasDerivAt L x₀ V y Γ t _ hc
  beta_reduce at h
  convert h using 1
  have hgv := grad_vec L x₀ V y (Γ t)
  have lhs : ∑ j, grad L x₀ V y (Γ t) j ^ 2 =
      2 / V * ((gateJ L 1 (Γ t) *ᵥ grad L x₀ V y (Γ t)) ⬝ᵥ uvec L x₀ y (Γ t)) := by
    have e : ∑ j, grad L x₀ V y (Γ t) j ^ 2 = grad L x₀ V y (Γ t) ⬝ᵥ grad L x₀ V y (Γ t) := by
      simp [dotProduct, sq]
    rw [e]
    nth_rewrite 2 [hgv]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
  have rhs : ∑ r, Dsq L r * (gateCoeffVec L 1 (Γ t) r - cstar L x₀ y r) *
      ∑ j, gateJ L 1 (Γ t) r j * -grad L x₀ V y (Γ t) j =
      -((gateJ L 1 (Γ t) *ᵥ grad L x₀ V y (Γ t)) ⬝ᵥ uvec L x₀ y (Γ t)) := by
    simp only [dotProduct, mulVec, uvec, mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [lhs, rhs]
  ring

/-! ## The span of the lower rows and the projection `P⊥` -/

/-- `v ∈ K`, the span of the lower rows of `J`. -/
def inK (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) : Prop :=
  ∃ c : Fin (2 * L + 1) → ℝ, v = fun j => ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j

/-- `v ∈ K^⊥`. -/
def perpK (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) : Prop :=
  ∀ l ∈ RigidPrivate.lowF L, ∑ j, Jw L W l j * v j = 0

lemma dot_inK_perp (W : Gates L 1 (Fin 2)) {a b : SIdx L 1 → ℝ} (ha : inK L W a) (hb : perpK L W b) :
    ∑ j, a j * b j = 0 := by
  obtain ⟨c, rfl⟩ := ha
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := hb l hl
  calc ∑ j, c l * Jw L W l j * b j = c l * ∑ j, Jw L W l j * b j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [this, mul_zero]

lemma eq_zero_of (W : Gates L 1 (Fin 2)) {d : SIdx L 1 → ℝ} (hK : inK L W d) (hp : perpK L W d) : d = 0 := by
  have h := dot_inK_perp L W hK hp
  have hj : ∀ j ∈ Finset.univ, d j * d j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (d j)).mp h
  funext j
  exact mul_self_eq_zero.mp (hj j (Finset.mem_univ j))

lemma inK_sub (W : Gates L 1 (Fin 2)) {a b : SIdx L 1 → ℝ} (ha : inK L W a) (hb : inK L W b) : inK L W (a - b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨c', rfl⟩ := hb
  refine ⟨c - c', ?_⟩
  funext j
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma inK_add (W : Gates L 1 (Fin 2)) {a b : SIdx L 1 → ℝ} (ha : inK L W a) (hb : inK L W b) : inK L W (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨c', rfl⟩ := hb
  refine ⟨c + c', ?_⟩
  funext j
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma inK_smul (W : Gates L 1 (Fin 2)) (a : ℝ) {v : SIdx L 1 → ℝ} (hv : inK L W v) : inK L W (a • v) := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨a • c, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma perpK_sub (W : Gates L 1 (Fin 2)) {a b : SIdx L 1 → ℝ} (ha : perpK L W a) (hb : perpK L W b) :
    perpK L W (a - b) := by
  intro l hl
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha l hl, hb l hl, sub_zero]

lemma perpK_smul (W : Gates L 1 (Fin 2)) (a : ℝ) {v : SIdx L 1 → ℝ} (hv : perpK L W v) : perpK L W (a • v) := by
  intro l hl
  have h := hv l hl
  calc ∑ j, Jw L W l j * (a • v) j = a * ∑ j, Jw L W l j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = 0 := by rw [h, mul_zero]

/-- Orthogonal decomposition onto the span of finitely many vectors of `ℝ^ι` (via `EuclideanSpace`). -/
lemma exists_perp {ι : Type*} [Fintype ι] {m : ℕ} (R : Fin m → ι → ℝ) (S : Finset (Fin m)) (v : ι → ℝ) :
    ∃ c : Fin m → ℝ, ∀ l ∈ S, ∑ j, R l j * (v j - ∑ k ∈ S, c k * R k j) = 0 := by
  classical
  let T : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have hinner : ∀ u w : ι → ℝ, ⟪T u, T w⟫ = ∑ j, u j * w j := by
    intro u w
    simp [T, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range fun k : S => T (R k))
  have hdec : ∃ a ∈ K, ∃ z ∈ Kᗮ, T v = a + z := by
    exact K.exists_add_mem_mem_orthogonal (T v)
  obtain ⟨a, ha, z, hz, hvz⟩ := hdec
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ha
  let c : Fin m → ℝ := fun k => if h : k ∈ S then c' ⟨k, h⟩ else 0
  have hsum : ∀ j, ∑ k ∈ S, c k * R k j = ∑ k : S, c' k * R k j := by
    intro j
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c, k.2]
  have ha' : a = T (fun j => ∑ k : S, c' k * R k j) := by
    rw [← hc']
    have e : (fun j => ∑ k : S, c' k * R k j) = ∑ k : S, c' k • R k := by
      funext j
      simp [Finset.sum_apply, smul_eq_mul]
    rw [e, map_sum]
    simp only [map_smul]
  have hzT : z = T (v - fun j => ∑ k : S, c' k * R k j) := by
    rw [map_sub, ← ha', hvz]
    abel
  refine ⟨c, fun l hl => ?_⟩
  have hmem : T (R l) ∈ K := Submodule.subset_span (Set.mem_range.mpr ⟨⟨l, hl⟩, rfl⟩)
  have h0 : ⟪T (R l), z⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hz
  rw [hzT, hinner] at h0
  simpa [hsum] using h0

lemma exists_Pp (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) : ∃ p, perpK L W p ∧ inK L W (v - p) := by
  obtain ⟨c, hc⟩ := exists_perp (Jw L W) (RigidPrivate.lowF L) v
  refine ⟨fun j => v j - ∑ k ∈ RigidPrivate.lowF L, c k * Jw L W k j, fun l hl => hc l hl, c, ?_⟩
  funext j
  simp

/-- The orthogonal projection `P⊥` onto `K^⊥`. -/
def Pp (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) : SIdx L 1 → ℝ := Classical.choose (exists_Pp L W v)

lemma Pp_spec (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) : perpK L W (Pp L W v) ∧ inK L W (v - Pp L W v) :=
  Classical.choose_spec (exists_Pp L W v)

lemma Pp_unique (W : Gates L 1 (Fin 2)) {v p : SIdx L 1 → ℝ} (hp : perpK L W p) (hK : inK L W (v - p)) :
    Pp L W v = p := by
  have h1 := Pp_spec L W v
  have e : Pp L W v - p = (v - p) - (v - Pp L W v) := by abel
  have hd : Pp L W v - p = 0 := eq_zero_of L W (by rw [e]; exact inK_sub L W hK h1.2) (perpK_sub L W h1.1 hp)
  exact sub_eq_zero.mp hd

/-! ## Lemma 5.1(i) -/

/-- `J_topᵀ r_top`. -/
def topVec (W : Gates L 1 (Fin 2)) : SIdx L 1 → ℝ :=
  fun j => ∑ t ∈ RigidPrivate.topF L, Jw L W t j * rvec L x₀ y W t

/-- The private pull `q = (2/V) P⊥ J_topᵀ r_top`. -/
def q (W : Gates L 1 (Fin 2)) : SIdx L 1 → ℝ := (2 / V) • Pp L W (topVec L x₀ y W)

/-- **Lemma 5.1(i), first claim.** `q = P⊥ ∇L`. -/
theorem private_pull (W : Gates L 1 (Fin 2)) : Pp L W (grad L x₀ V y W) = q L x₀ V y W := by
  apply Pp_unique
  · exact perpK_smul L W _ (Pp_spec L W _).1
  · have hlow : inK L W (fun j => ∑ l ∈ RigidPrivate.lowF L, rvec L x₀ y W l * Jw L W l j) := ⟨rvec L x₀ y W, rfl⟩
    have e : grad L x₀ V y W - q L x₀ V y W =
        (2 / V) • (fun j => ∑ l ∈ RigidPrivate.lowF L, rvec L x₀ y W l * Jw L W l j) +
          (2 / V) • (topVec L x₀ y W - Pp L W (topVec L x₀ y W)) := by
      funext j
      simp only [grad, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_split L]
      simp only [topVec, mul_comm (Jw L W _ j) _]
      ring
    rw [e]
    exact inK_add L W (inK_smul L W _ hlow) (inK_smul L W _ (Pp_spec L W _).2)

/-- **Lemma 5.1(i), second claim.** Along gradient flow the loss falls at least at the rate `‖q‖²`:
`dL/dt = −‖∇L‖² ≤ −‖q‖²`. -/
theorem descent (Γ : ℝ → Gates L 1 (Fin 2)) (hΓ : IsGradFlow L x₀ V y Γ) (t : ℝ) :
    HasDerivAt (fun s => loss L x₀ V y (Γ s)) (-(∑ j, grad L x₀ V y (Γ t) j ^ 2)) t ∧
      -(∑ j, grad L x₀ V y (Γ t) j ^ 2) ≤ -(∑ j, q L x₀ V y (Γ t) j ^ 2) := by
  refine ⟨flow_loss L x₀ V y Γ hΓ t, ?_⟩
  have h1 := Pp_spec L (Γ t) (grad L x₀ V y (Γ t))
  rw [private_pull] at h1
  have hcross := dot_inK_perp L (Γ t) h1.2 h1.1
  have hsplit : ∀ j, grad L x₀ V y (Γ t) j ^ 2 =
      (grad L x₀ V y (Γ t) - q L x₀ V y (Γ t)) j ^ 2 + q L x₀ V y (Γ t) j ^ 2 +
        2 * ((grad L x₀ V y (Γ t) - q L x₀ V y (Γ t)) j * q L x₀ V y (Γ t) j) := fun j => by
    simp only [Pi.sub_apply]
    ring
  have hsum : ∑ j, grad L x₀ V y (Γ t) j ^ 2 =
      ∑ j, (grad L x₀ V y (Γ t) - q L x₀ V y (Γ t)) j ^ 2 + ∑ j, q L x₀ V y (Γ t) j ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcross, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ j, (grad L x₀ V y (Γ t) - q L x₀ V y (Γ t)) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-! ## Lemma 5.1(ii) -/

/-- The weighted Jacobian as a matrix. -/
def JwM (W : Gates L 1 (Fin 2)) : Matrix (Fin (2 * L + 1)) (SIdx L 1) ℝ := fun r j => Jw L W r j

/-- `J_topᵀ w` for `w` supported on the top rows. -/
def topComb (W : Gates L 1 (Fin 2)) (w : Fin (2 * L + 1) → ℝ) : SIdx L 1 → ℝ :=
  fun j => ∑ t ∈ RigidPrivate.topF L, w t * Jw L W t j

/-- `‖P⊥ J_topᵀ‖₂`. -/
def opPerp (W : Gates L 1 (Fin 2)) : ℝ :=
  sSup {s | ∃ w : Fin (2 * L + 1) → ℝ, (∀ r ∉ RigidPrivate.topF L, w r = 0) ∧ eNorm w = 1 ∧
    s = eNorm (Pp L W (topComb L W w))}

/-- `‖J_top‖_F`. -/
def frobTop (W : Gates L 1 (Fin 2)) : ℝ := Real.sqrt (∑ t ∈ RigidPrivate.topF L, ∑ j, Jw L W t j ^ 2)

lemma wtop (w : Fin (2 * L + 1) → ℝ) (hw0 : ∀ r ∉ RigidPrivate.topF L, w r = 0) (hw : eNorm w = 1) :
    ∑ t ∈ RigidPrivate.topF L, w t ^ 2 = 1 := by
  have hw2 : ∑ r, w r ^ 2 = 1 := by
    have h := hw
    unfold eNorm at h
    rwa [Real.sqrt_eq_one] at h
  rw [sum_split L (fun r => w r ^ 2)] at hw2
  have h0 : ∑ r ∈ RigidPrivate.lowF L, w r ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hw0 r (not_top_of_low L hr)]; ring
  linarith

lemma smin_le (W : Gates L 1 (Fin 2)) (w : Fin (2 * L + 1) → ℝ) (hw0 : ∀ r ∉ RigidPrivate.topF L, w r = 0)
    (hw : eNorm w = 1) : sigmaMin (JwM L W) ≤ eNorm (Pp L W (topComb L W w)) := by
  obtain ⟨c, hc⟩ := (Pp_spec L W (topComb L W w)).2
  obtain ⟨yv, hyv⟩ : ∃ yv : Fin (2 * L + 1) → ℝ,
      yv = fun r => if r ∈ RigidPrivate.lowF L then -c r else w r := ⟨_, rfl⟩
  have hJ : (JwM L W)ᵀ *ᵥ yv = Pp L W (topComb L W w) := by
    funext j
    have hcj := congrFun hc j
    simp only [Pi.sub_apply] at hcj
    simp only [mulVec, dotProduct, transpose_apply, JwM]
    rw [sum_split L]
    have hlow : ∑ r ∈ RigidPrivate.lowF L, Jw L W r j * yv r = -(∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hyv]
      simp only [if_pos hr]
      ring
    have htop : ∑ r ∈ RigidPrivate.topF L, Jw L W r j * yv r = topComb L W w j := by
      unfold topComb
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hyv]
      simp only [if_neg (not_low_of_top L hr)]
      ring
    rw [hlow, htop, ← hcj]
    ring
  have hwt := wtop L w hw0 hw
  have hy2 : 1 ≤ ∑ r, yv r ^ 2 := by
    rw [sum_split L (fun r => yv r ^ 2)]
    have h1 : 0 ≤ ∑ r ∈ RigidPrivate.lowF L, yv r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
    have h2 : ∑ r ∈ RigidPrivate.topF L, yv r ^ 2 = 1 := by
      rw [← hwt]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hyv]
      simp only [if_neg (not_low_of_top L hr)]
    linarith
  have hy1 : 1 ≤ eNorm yv := by
    unfold eNorm
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hy2
  have hpos : 0 < eNorm yv := lt_of_lt_of_le one_pos hy1
  have hu : eNorm ((eNorm yv)⁻¹ • yv) = 1 := by
    rw [eNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hbdd : BddBelow {s | ∃ y' : Fin (2 * L + 1) → ℝ, eNorm y' = 1 ∧ s = eNorm ((JwM L W)ᵀ *ᵥ y')} := by
    refine ⟨0, fun s hs => ?_⟩
    obtain ⟨y', _, rfl⟩ := hs
    exact eNorm_nonneg _
  have hle : sigmaMin (JwM L W) ≤ eNorm ((JwM L W)ᵀ *ᵥ ((eNorm yv)⁻¹ • yv)) :=
    csInf_le hbdd ⟨_, hu, rfl⟩
  rw [mulVec_smul, hJ, eNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div] at hle
  exact hle.trans (div_le_self (eNorm_nonneg _) hy1)

lemma Pp_topComb (W : Gates L 1 (Fin 2)) (w : Fin (2 * L + 1) → ℝ) :
    Pp L W (topComb L W w) = fun j => ∑ t ∈ RigidPrivate.topF L, w t * Pp L W (Jw L W t) j := by
  apply Pp_unique
  · intro l hl
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h := (Pp_spec L W (Jw L W t)).1 l hl
    calc ∑ j, Jw L W l j * (w t * Pp L W (Jw L W t) j) = w t * ∑ j, Jw L W l j * Pp L W (Jw L W t) j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h, mul_zero]
  · choose c hc using fun t => (Pp_spec L W (Jw L W t)).2
    refine ⟨fun l => ∑ t ∈ RigidPrivate.topF L, w t * c t l, ?_⟩
    funext j
    have hcj : ∀ t, Jw L W t j - Pp L W (Jw L W t) j = ∑ l ∈ RigidPrivate.lowF L, c t l * Jw L W l j := by
      intro t
      have := congrFun (hc t) j
      simpa using this
    simp only [Pi.sub_apply, topComb]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hcj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring

lemma cs_bound (W : Gates L 1 (Fin 2)) (w : Fin (2 * L + 1) → ℝ) (hw0 : ∀ r ∉ RigidPrivate.topF L, w r = 0)
    (hw : eNorm w = 1) :
    eNorm (Pp L W (topComb L W w)) ≤ Real.sqrt (∑ t ∈ RigidPrivate.topF L, ∑ j, Pp L W (Jw L W t) j ^ 2) := by
  rw [Pp_topComb]
  unfold eNorm
  apply Real.sqrt_le_sqrt
  have hwt := wtop L w hw0 hw
  calc ∑ j, (∑ t ∈ RigidPrivate.topF L, w t * Pp L W (Jw L W t) j) ^ 2
      ≤ ∑ j, (∑ t ∈ RigidPrivate.topF L, w t ^ 2) * ∑ t ∈ RigidPrivate.topF L, Pp L W (Jw L W t) j ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ t ∈ RigidPrivate.topF L, ∑ j, Pp L W (Jw L W t) j ^ 2 := by
        rw [hwt]
        simp only [one_mul]
        exact Finset.sum_comm

lemma privSq_nonneg (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : 0 ≤ RigidPrivate.privSq L W r :=
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma resid_bdd (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : BddBelow (Set.range (RigidPrivate.resid L W r)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- `‖P⊥ J_t‖² = 2 · privSq` for a top row (the weight of a top row is √2; the span of the lower rows is unweighted). -/
lemma ppsq (hL : 0 < L) (W : Gates L 1 (Fin 2)) (t : Fin (2 * L + 1)) (ht : t ∈ RigidPrivate.topF L) :
    ∑ j, Pp L W (Jw L W t) j ^ 2 = 2 * RigidPrivate.privSq L W t := by
  have hD : Dw L t = Real.sqrt 2 := by
    unfold Dw
    rw [if_neg (top_ne_zero L hL t ht)]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- scaling: residuals of the weighted rows are √2 times residuals of the unweighted rows
  have hscale : ∀ c : Fin (2 * L + 1) → ℝ,
      ∑ j, (Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j) ^ 2 =
        2 * RigidPrivate.resid L W t (fun l => c l * Dw L l / Real.sqrt 2) := by
    intro c
    unfold RigidPrivate.resid
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j =
        Real.sqrt 2 * (gateJ L 1 W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Dw L l / Real.sqrt 2 * gateJ L 1 W l j) := by
      rw [mul_sub, Finset.mul_sum]
      unfold Jw
      rw [hD]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [e, mul_pow, hs2]
  -- minimality of the projection
  have hmin : ∀ c : Fin (2 * L + 1) → ℝ, ∑ j, Pp L W (Jw L W t) j ^ 2 ≤
      ∑ j, (Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j) ^ 2 := by
    intro c
    obtain ⟨c0, hc0⟩ := (Pp_spec L W (Jw L W t)).2
    obtain ⟨p, hp⟩ : ∃ p, p = Pp L W (Jw L W t) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : SIdx L 1 → ℝ, u = fun j => ∑ l ∈ RigidPrivate.lowF L, (c0 - c) l * Jw L W l j := ⟨_, rfl⟩
    have huK : inK L W u := ⟨c0 - c, hu⟩
    have hpP : perpK L W p := by rw [hp]; exact (Pp_spec L W (Jw L W t)).1
    have hcross := dot_inK_perp L W huK hpP
    have hdec : ∀ j, Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j = p j + u j := by
      intro j
      have h := congrFun hc0 j
      simp only [Pi.sub_apply] at h
      rw [hu]
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hp]
      linarith
    rw [← hp]
    calc ∑ j, p j ^ 2 ≤ ∑ j, p j ^ 2 + ∑ j, u j ^ 2 :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
      _ = ∑ j, (p j + u j) ^ 2 := by
          have e : ∀ j, (p j + u j) ^ 2 = p j ^ 2 + u j ^ 2 + 2 * (u j * p j) := fun j => by ring
          rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            hcross, mul_zero, add_zero]
      _ = ∑ j, (Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c l * Jw L W l j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hdec j]
  apply le_antisymm
  · -- ≤ : compare with every unweighted coefficient vector
    have h : (∑ j, Pp L W (Jw L W t) j ^ 2) / 2 ≤ RigidPrivate.privSq L W t := by
      apply le_ciInf
      intro c
      have h1 := hmin (fun l => Real.sqrt 2 * c l / Dw L l)
      rw [hscale] at h1
      have e : (fun l => Real.sqrt 2 * c l / Dw L l * Dw L l / Real.sqrt 2) = c := by
        funext l
        have := Dw_ne_zero L l
        field_simp
      rw [e] at h1
      linarith
    linarith
  · -- ≥ : the projection itself is a residual
    obtain ⟨c0, hc0⟩ := (Pp_spec L W (Jw L W t)).2
    have hp : ∀ j, Pp L W (Jw L W t) j = Jw L W t j - ∑ l ∈ RigidPrivate.lowF L, c0 l * Jw L W l j := by
      intro j
      have h := congrFun hc0 j
      simp only [Pi.sub_apply] at h
      linarith
    have e : ∑ j, Pp L W (Jw L W t) j ^ 2 = 2 * RigidPrivate.resid L W t (fun l => c0 l * Dw L l / Real.sqrt 2) := by
      rw [← hscale]
      exact Finset.sum_congr rfl fun j _ => by rw [hp j]
    rw [e]
    have := ciInf_le (resid_bdd L W t) (fun l => c0 l * Dw L l / Real.sqrt 2)
    unfold RigidPrivate.privSq
    linarith

lemma link (hL : 0 < L) (W : Gates L 1 (Fin 2)) :
    Real.sqrt (∑ t ∈ RigidPrivate.topF L, ∑ j, Pp L W (Jw L W t) j ^ 2) = RigidPrivate.pf L W * frobTop L W := by
  have hP : ∑ t ∈ RigidPrivate.topF L, ∑ j, Pp L W (Jw L W t) j ^ 2 =
      2 * ∑ t ∈ RigidPrivate.topF L, RigidPrivate.privSq L W t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => ppsq L hL W t ht
  have hN : ∑ t ∈ RigidPrivate.topF L, ∑ j, Jw L W t j ^ 2 =
      2 * ∑ t ∈ RigidPrivate.topF L, ∑ j, gateJ L 1 W t j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Jw Dw
    rw [if_neg (top_ne_zero L hL t ht), mul_pow, Real.sq_sqrt (by norm_num)]
  unfold RigidPrivate.pf frobTop
  rw [hP, hN]
  have hN0 : 0 ≤ ∑ t ∈ RigidPrivate.topF L, ∑ j, gateJ L 1 W t j ^ 2 :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hN0.eq_or_lt with h | h
  · have hz : ∀ t ∈ RigidPrivate.topF L, ∑ j, gateJ L 1 W t j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp h.symm
    have hPz : ∑ t ∈ RigidPrivate.topF L, RigidPrivate.privSq L W t = 0 := by
      refine Finset.sum_eq_zero fun t ht => le_antisymm ?_ (privSq_nonneg L W t)
      calc RigidPrivate.privSq L W t ≤ RigidPrivate.resid L W t 0 := ciInf_le (resid_bdd L W t) 0
        _ = 0 := by
            unfold RigidPrivate.resid
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
            exact hz t ht
    rw [← h, hPz]
    simp
  · have hsN : Real.sqrt (∑ t ∈ RigidPrivate.topF L, ∑ j, gateJ L 1 W t j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp

/-- **Lemma 5.1(ii).** `σ_min(J) ≤ ‖P⊥ J_topᵀ‖₂ ≤ ρ ‖J_top‖_F`, with `ρ` the private fraction of Definition 5.1. -/
theorem smin_le_private (hL : 0 < L) (W : Gates L 1 (Fin 2)) :
    sigmaMin (JwM L W) ≤ opPerp L W ∧ opPerp L W ≤ RigidPrivate.pf L W * frobTop L W := by
  have hbound : ∀ s ∈ {s | ∃ w : Fin (2 * L + 1) → ℝ, (∀ r ∉ RigidPrivate.topF L, w r = 0) ∧ eNorm w = 1 ∧
      s = eNorm (Pp L W (topComb L W w))}, s ≤ RigidPrivate.pf L W * frobTop L W := by
    intro s hs
    obtain ⟨w, hw0, hw1, rfl⟩ := hs
    exact (cs_bound L W w hw0 hw1).trans (le_of_eq (link L hL W))
  let t0 : Fin (2 * L + 1) := ⟨2 * L, by omega⟩
  have ht0 : t0 ∈ RigidPrivate.topF L := by
    simp only [RigidPrivate.topF, Finset.mem_filter, Finset.mem_univ, true_and, t0]
    omega
  have hw00 : ∀ r ∉ RigidPrivate.topF L, (Pi.single t0 (1 : ℝ) : Fin (2 * L + 1) → ℝ) r = 0 := by
    intro r hr
    have hne : r ≠ t0 := fun h => hr (h ▸ ht0)
    exact Pi.single_eq_of_ne hne _
  have hw01 : eNorm (Pi.single t0 (1 : ℝ) : Fin (2 * L + 1) → ℝ) = 1 := by
    unfold eNorm
    rw [Real.sqrt_eq_one, Finset.sum_eq_single t0]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]
      ring
    · intro h
      exact absurd (Finset.mem_univ t0) h
  have hne : ({s | ∃ w : Fin (2 * L + 1) → ℝ, (∀ r ∉ RigidPrivate.topF L, w r = 0) ∧ eNorm w = 1 ∧
      s = eNorm (Pp L W (topComb L W w))} : Set ℝ).Nonempty := ⟨_, _, hw00, hw01, rfl⟩
  refine ⟨?_, csSup_le hne hbound⟩
  exact (smin_le L W _ hw00 hw01).trans (le_csSup ⟨_, hbound⟩ ⟨_, hw00, hw01, rfl⟩)

/-! ## Corollary A.13: the closed equation for the coefficients -/

/-- Weighted coefficients `c = D c̃`. -/
def cw (G : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : ℝ := Dw L r * gateCoeffVec L 1 G r

/-- Weighted target coefficients `c* = D c̃*`. -/
def cwstar (r : Fin (2 * L + 1)) : ℝ := Dw L r * cstar L x₀ y r

/-- **Corollary A.13, closed equation.** Near `W`, along gradient flow, `ċ = −(2/V) Φ(c) (c − c*)` for a single function `Φ`
of the (weighted) coefficients, `Φ(c) = J Jᵀ`. -/
theorem coeff_flow (W : Gates L 1 (Fin 2)) (hW : RigidUniform.SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∃ Φ : (Fin (2 * L + 1) → ℝ) → Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ,
      ∀ Γ : ℝ → Gates L 1 (Fin 2), IsGradFlow L x₀ V y Γ → ∀ t, RigidUniform.SUg L (Γ t) → ofG (Γ t) ∈ U →
        ∀ r, HasDerivAt (fun s => cw L (Γ s) r)
          (-(2 / V) * ∑ s, Φ (fun k => cw L (Γ t) k) r s * (cw L (Γ t) s - cwstar L x₀ y s)) t := by
  obtain ⟨U, hU, Φ0, hΦ0⟩ := RigidUniform.gram_fun_of_coeff L W hW hL hrank hax
  refine ⟨U, hU, fun c r s => Dw L r * Φ0 (fun k => c k / Dw L k) r s * Dw L s, ?_⟩
  intro Γ hΓ t hSU hUt r
  have hc := (coeff_hasDerivAt L Γ (fun j => -grad L x₀ V y (Γ t) j) t (hΓ t) r).const_mul (Dw L r)
  beta_reduce at hc
  have hcoef : (fun k => cw L (Γ t) k / Dw L k) = gateCoeffVec L 1 (Γ t) := by
    funext k
    unfold cw
    exact mul_div_cancel_left₀ _ (Dw_ne_zero L k)
  have hg := hΦ0 (Γ t) hSU hUt
  have hvec : (fun j => -grad L x₀ V y (Γ t) j) = (-(2 / V)) • ((gateJ L 1 (Γ t))ᵀ *ᵥ uvec L x₀ y (Γ t)) := by
    funext j
    rw [grad_vec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hd : ∑ j, gateJ L 1 (Γ t) r j * -grad L x₀ V y (Γ t) j =
      -(2 / V) * (RigidUniform.gram L (Γ t) *ᵥ uvec L x₀ y (Γ t)) r := by
    have e : ∑ j, gateJ L 1 (Γ t) r j * -grad L x₀ V y (Γ t) j =
        (gateJ L 1 (Γ t) *ᵥ fun j => -grad L x₀ V y (Γ t) j) r := rfl
    rw [e, hvec, mulVec_smul, mulVec_mulVec]
    rfl
  show HasDerivAt (fun s => Dw L r * gateCoeffVec L 1 (Γ s) r) _ t
  convert hc using 1
  beta_reduce
  rw [hd, hcoef, ← hg]
  simp only [mulVec, dotProduct, cw, cwstar, uvec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Dw_mul_self L s]
  ring

end PrivatePull
