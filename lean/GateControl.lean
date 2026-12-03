/-
GateControl.lean — Proposition A.23 (gate control) for the circuit, in Rayleigh form, and Corollary A.24(i) for the circuit
(step 3 of the averaging layer; round 1, 30 Nov 2026; written by Claude).

Paper (Appendix A.12). G is the Gram matrix of the gate coordinates, ordered as (X, Y, Z of W_0; Y, Z of W_1; …; Y, Z of W_E);
G_mid is its block of W_1, …, W_E. |±⟩ are the eigenvectors of X; P_k = R_X W_{k−1} R_X ⋯ W_1 R_X (P_1 = R_X) is the middle circuit
before W_k, with stay and flip amplitudes s_k = ⟨+|P_k|+⟩, f_k = ⟨+|P_k|−⟩; s_c = Σ_k c_k s_k², f_c = Σ_k c_k f_k², p_c = Σ_k c_k s_k f_k and
Q(c) = ⟨|s_c + conj f_c|²⟩ + 4⟨(Im p_c)²⟩. Proposition A.23: G_00 = I, and G_mid has the same eigenvalues as Q; in particular
λ_min(G_mid) = min_{‖c‖=1} Q(c). In the proof, θᵀ G_mid θ = 2Q(c) = Q(√2 c) with c_l = (θ_{l,Y} + i θ_{l,Z})/√2.

Here (one gate per block, gates `V k ∈ SU(2)`, E = L, ⟨·⟩ the grid average over `xs : Fin N → ℝ`):
  * `Gmid V xs` is G_mid, indexed by (gate l = 1, …, E as `l : Fin L` ↦ `l.succ`, coordinate Y or Z as `Fin 2`), with entries the
    `gram` of `GramAverage` (`pauli_YZ`: the coordinates are Y and Z); `stayA`, `flipA` are ⟨+|P|+⟩, ⟨+|P|−⟩, and `sG`, `fG` the
    families s_k, f_k on the grid;
  * `gate_coords`: for P ∈ SU(2) and γ = a + ib, Ad(P)⁻¹(aY + bZ) = (−2 Im(γ s f), Re(γ s² + conj(γ f²)), Im(γ s² + conj(γ f²)))
    with s = ⟨+|P|+⟩, f = ⟨+|P|−⟩ (a polynomial identity, `four0`–`four2`);
  * `rayleigh`: θᵀ G_mid θ = Q(√2 c) with √2 c_l = θ_{l,Y} + i θ_{l,Z}, and `rayleigh_c`: θᵀ G_mid θ = 2 Q(c);
    `norm_gam`: ‖θ‖² = ‖√2 c‖² (so θ ↦ √2 c is an isometry ℝ^{2E} → ℂ^E);
  * `lamMin_mid`: λ_min(G_mid) = inf_{‖c‖=1} Q(c), with λ_min as the infimum of the Rayleigh quotient (`GateBounds.lamMin`);
  * `cor_i_circuit`, `lamMin_mid_ge`: Corollary A.24(i) for the circuit, θᵀ G_mid θ ≥ (A_S − σ_F)_+² ‖θ‖² and
    λ_min(G_mid) ≥ (A_S − σ_F)_+².
The paper's statement "G_mid has the same eigenvalues as Q" is used only through its "in particular", which is `lamMin_mid`.
-/
import Mathlib
import PhaseLocking
import StateGram
import GateBounds
import GramAverage

open Matrix StateGram GramAverage

noncomputable section

namespace GateControl

/-! ## Stay and flip amplitudes -/

/-- `1/√2`. -/
def isq2 : ℝ := (Real.sqrt 2)⁻¹

/-- `|+⟩`. -/
def plusV : Fin 2 → ℂ := ![(isq2 : ℂ), (isq2 : ℂ)]

/-- `|−⟩`. -/
def minusV : Fin 2 → ℂ := ![(isq2 : ℂ), -(isq2 : ℂ)]

/-- Stay amplitude `⟨+|P|+⟩` (`|+⟩` is real). -/
def stayA (P : M2) : ℂ := plusV ⬝ᵥ (P *ᵥ plusV)

/-- Flip amplitude `⟨+|P|−⟩`. -/
def flipA (P : M2) : ℂ := plusV ⬝ᵥ (P *ᵥ minusV)

/-- `2⟨+|P|+⟩`. -/
def Sm (P : M2) : ℂ := P 0 0 + P 0 1 + P 1 0 + P 1 1

/-- `2⟨+|P|−⟩`. -/
def Fm (P : M2) : ℂ := P 0 0 - P 0 1 + P 1 0 - P 1 1

lemma isq2_sq : (isq2 : ℂ) * (isq2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  unfold isq2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma stay_eq (P : M2) : stayA P = ((1 / 2 : ℝ) : ℂ) * Sm P := by
  simp only [stayA, plusV, Sm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (P 0 0 + P 0 1 + P 1 0 + P 1 1) * isq2_sq

lemma flip_eq (P : M2) : flipA P = ((1 / 2 : ℝ) : ℂ) * Fm P := by
  simp only [flipA, plusV, minusV, Fm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (P 0 0 - P 0 1 + P 1 0 - P 1 1) * isq2_sq

/-! ## SU(2) matrices and the per-gate identity -/

/-- `[[p, −q̄], [q, p̄]]`. -/
def suMat (p q : ℂ) : M2 := !![p, -starRingEnd ℂ q; q, starRingEnd ℂ p]

/-- Every `U ∈ SU(2)` is `[[p, −q̄], [q, p̄]]`. -/
lemma su_form {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : U = suMat (U 0 0) (U 1 0) := by
  have hu : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hd : U.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hu
  have hadj : U⁻¹ = U.adjugate := by rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  have h : star U = !![U 1 1, -U 0 1; -U 1 0, U 0 0] := by rw [← hinv, hadj, Matrix.adjugate_fin_two]
  have e00 : star (U 0 0) = U 1 1 := by simpa [Matrix.star_apply] using congrFun (congrFun h 0) 0
  have e10 : star (U 0 1) = -U 1 0 := by simpa [Matrix.star_apply] using congrFun (congrFun h 1) 0
  have h01 : U 0 1 = -(starRingEnd ℂ) (U 1 0) := by
    have := congrArg star e10
    simpa using this
  have h11 : U 1 1 = (starRingEnd ℂ) (U 0 0) := by simpa using e00.symm
  conv_lhs => rw [Matrix.eta_fin_two U]
  rw [h01, h11]
  rfl

lemma four0 (p q : ℂ) (a b : ℝ) :
    4 * adInv (suMat p q) ![0, a, b] 0 = -2 * (((a : ℂ) + (b : ℂ) * Complex.I) * (Sm (suMat p q) * Fm (suMat p q))).im := by
  simp [adInv, coords, pvec, suMat, Sm, Fm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

lemma four1 (p q : ℂ) (a b : ℝ) :
    4 * adInv (suMat p q) ![0, a, b] 1 = (((a : ℂ) + (b : ℂ) * Complex.I) * Sm (suMat p q) ^ 2 +
      starRingEnd ℂ (((a : ℂ) + (b : ℂ) * Complex.I) * Fm (suMat p q) ^ 2)).re := by
  simp [adInv, coords, pvec, suMat, Sm, Fm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, sq]
  ring

lemma four2 (p q : ℂ) (a b : ℝ) :
    4 * adInv (suMat p q) ![0, a, b] 2 = (((a : ℂ) + (b : ℂ) * Complex.I) * Sm (suMat p q) ^ 2 +
      starRingEnd ℂ (((a : ℂ) + (b : ℂ) * Complex.I) * Fm (suMat p q) ^ 2)).im := by
  simp [adInv, coords, pvec, suMat, Sm, Fm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, sq]
  ring

/-- The right-hand side of the per-gate identity. -/
def gateVec (P : M2) (γ : ℂ) : Fin 3 → ℝ :=
  ![-2 * (γ * (stayA P * flipA P)).im, (γ * stayA P ^ 2 + starRingEnd ℂ (γ * flipA P ^ 2)).re,
    (γ * stayA P ^ 2 + starRingEnd ℂ (γ * flipA P ^ 2)).im]

lemma quarter_sf (P : M2) (γ : ℂ) : γ * (stayA P * flipA P) = ((1 / 4 : ℝ) : ℂ) * (γ * (Sm P * Fm P)) := by
  rw [stay_eq, flip_eq]
  push_cast
  ring

lemma quarter_A (P : M2) (γ : ℂ) :
    γ * stayA P ^ 2 + starRingEnd ℂ (γ * flipA P ^ 2) =
      ((1 / 4 : ℝ) : ℂ) * (γ * Sm P ^ 2 + starRingEnd ℂ (γ * Fm P ^ 2)) := by
  rw [stay_eq, flip_eq]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  ring

/-- **The per-gate identity.** For `P ∈ SU(2)` and `γ = a + ib`,
`Ad(P)⁻¹(aY + bZ) = (−2 Im(γ s f), Re(γ s² + conj(γ f²)), Im(γ s² + conj(γ f²)))`, `s = ⟨+|P|+⟩`, `f = ⟨+|P|−⟩`. -/
theorem gate_coords {P : M2} (hP : P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (a b : ℝ) :
    adInv P ![0, a, b] = gateVec P ((a : ℂ) + (b : ℂ) * Complex.I) := by
  obtain ⟨p, q, hpq⟩ : ∃ p q, P = suMat p q := ⟨_, _, su_form hP⟩
  subst hpq
  funext j
  fin_cases j
  · show adInv (suMat p q) ![0, a, b] 0 = -2 * (((a : ℂ) + (b : ℂ) * Complex.I) *
      (stayA (suMat p q) * flipA (suMat p q))).im
    rw [quarter_sf, Complex.im_ofReal_mul]
    linarith [four0 p q a b]
  · show adInv (suMat p q) ![0, a, b] 1 = (((a : ℂ) + (b : ℂ) * Complex.I) * stayA (suMat p q) ^ 2 +
      starRingEnd ℂ (((a : ℂ) + (b : ℂ) * Complex.I) * flipA (suMat p q) ^ 2)).re
    rw [quarter_A, Complex.re_ofReal_mul]
    linarith [four1 p q a b]
  · show adInv (suMat p q) ![0, a, b] 2 = (((a : ℂ) + (b : ℂ) * Complex.I) * stayA (suMat p q) ^ 2 +
      starRingEnd ℂ (((a : ℂ) + (b : ℂ) * Complex.I) * flipA (suMat p q) ^ 2)).im
    rw [quarter_A, Complex.im_ofReal_mul]
    linarith [four2 p q a b]

/-- The coordinates `Y`, `Z` of a gate `W_l`, `l ≥ 1`. -/
def eYZ : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1]]

lemma pauli_YZ : pauli 1 = pvec (eYZ 0) ∧ pauli 2 = pvec (eYZ 1) := by
  constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [pauli, pauli1, pvec, eYZ]

lemma gateVec_lin (P : M2) (θ0 θ1 : ℝ) (j : Fin 3) :
    θ0 * gateVec P (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) j +
      θ1 * gateVec P (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) j = gateVec P ((θ0 : ℂ) + (θ1 : ℂ) * Complex.I) j := by
  fin_cases j <;> simp [gateVec] <;> ring

lemma gate_lin {P : M2} (hP : P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (θ0 θ1 : ℝ) (j : Fin 3) :
    θ0 * adInv P (eYZ 0) j + θ1 * adInv P (eYZ 1) j = gateVec P ((θ0 : ℂ) + (θ1 : ℂ) * Complex.I) j := by
  rw [show eYZ 0 = ![0, 1, 0] from rfl, show eYZ 1 = ![0, 0, 1] from rfl, gate_coords hP, gate_coords hP]
  exact gateVec_lin P θ0 θ1 j

/-! ## Sums -/

lemma gram_quad {ι : Type*} [Fintype ι] (θ : ι → ℝ) (w : ι → Fin 3 → ℝ) :
    ∑ i, ∑ k, θ i * θ k * (w i ⬝ᵥ w k) = ∑ j, (∑ i, θ i * w i j) ^ 2 := by
  simp only [dotProduct, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma quad_eq {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (θ : ι → ℝ) :
    θ ⬝ᵥ (G *ᵥ θ) = ∑ a, ∑ b, θ a * θ b * G a b := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma sum3_comm {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] (F : ι → κ → τ → ℝ) :
    ∑ a, ∑ b, ∑ t, F a b t = ∑ t, ∑ a, ∑ b, F a b t := by
  calc ∑ a, ∑ b, ∑ t, F a b t = ∑ a, ∑ t, ∑ b, F a b t := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ t, ∑ a, ∑ b, F a b t := Finset.sum_comm

lemma avg_lin {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (u : ι → κ → Fin N → ℝ) :
    ∑ a, ∑ b, c a b * GateBounds.avg (u a b) = GateBounds.avg (fun t => ∑ a, ∑ b, c a b * u a b t) := by
  unfold GateBounds.avg
  simp only [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  exact sum3_comm (fun a b t => c a b * u a b t / (N : ℝ))

lemma avg_add_mul {N : ℕ} (u v : Fin N → ℝ) (r : ℝ) :
    GateBounds.avg u + r * GateBounds.avg v = GateBounds.avg (fun t => u t + r * v t) := by
  unfold GateBounds.avg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma avg_mul_left {N : ℕ} (u : Fin N → ℝ) (r : ℝ) : GateBounds.avg (fun t => r * u t) = r * GateBounds.avg u := by
  unfold GateBounds.avg
  rw [← Finset.mul_sum]
  ring

/-! ## The pointwise identity -/

variable {L : ℕ}

/-- `√2 c_l = θ_{l,Y} + i θ_{l,Z}`. -/
def gam (θ : Fin L × Fin 2 → ℝ) (l : Fin L) : ℂ := (θ (l, 0) : ℂ) + (θ (l, 1) : ℂ) * Complex.I

/-- **Pointwise:** `‖Σ_l Ad(P_l)⁻¹(θ_{l,Y}Y + θ_{l,Z}Z)‖² = |s_γ + conj f_γ|² + 4 (Im p_γ)²`, in the form of the double sum over the
coordinates. -/
theorem point (P : Fin L → M2) (hP : ∀ l, P l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (θ : Fin L × Fin 2 → ℝ) :
    ∑ a, ∑ b, θ a * θ b * (adInv (P a.1) (eYZ a.2) ⬝ᵥ adInv (P b.1) (eYZ b.2)) =
      Complex.normSq (∑ l, gam θ l * stayA (P l) ^ 2 + starRingEnd ℂ (∑ l, gam θ l * flipA (P l) ^ 2)) +
        4 * (∑ l, gam θ l * (stayA (P l) * flipA (P l))).im ^ 2 := by
  rw [gram_quad θ (fun a => adInv (P a.1) (eYZ a.2))]
  have hcomp : ∀ j, ∑ a, θ a * adInv (P a.1) (eYZ a.2) j = ∑ l, gateVec (P l) (gam θ l) j := fun j => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Fin.sum_univ_two]
    exact gate_lin (hP l) (θ (l, 0)) (θ (l, 1)) j
  simp only [hcomp]
  rw [Fin.sum_univ_three]
  have h0 : ∑ l, gateVec (P l) (gam θ l) 0 = -2 * (∑ l, gam θ l * (stayA (P l) * flipA (P l))).im := by
    show ∑ l, -2 * (gam θ l * (stayA (P l) * flipA (P l))).im = _
    rw [Complex.im_sum, Finset.mul_sum]
  have h1 : ∑ l, gateVec (P l) (gam θ l) 1 =
      (∑ l, gam θ l * stayA (P l) ^ 2 + starRingEnd ℂ (∑ l, gam θ l * flipA (P l) ^ 2)).re := by
    show ∑ l, (gam θ l * stayA (P l) ^ 2 + starRingEnd ℂ (gam θ l * flipA (P l) ^ 2)).re = _
    rw [map_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  have h2 : ∑ l, gateVec (P l) (gam θ l) 2 =
      (∑ l, gam θ l * stayA (P l) ^ 2 + starRingEnd ℂ (∑ l, gam θ l * flipA (P l) ^ 2)).im := by
    show ∑ l, (gam θ l * stayA (P l) ^ 2 + starRingEnd ℂ (gam θ l * flipA (P l) ^ 2)).im = _
    rw [map_sum, ← Finset.sum_add_distrib, Complex.im_sum]
  rw [h0, h1, h2, Complex.normSq_apply]
  ring

/-! ## The circuit -/

lemma extB_SU (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (k : ℕ) :
    extB V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold extB
  split_ifs
  · exact hV _
  · exact one_mem _

lemma sufOp_SU (B : ℕ → M2) (hB : ∀ k, B k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (l : ℕ) :
    ∀ n x, sufOp B l n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  | 0, x => by
    show RXm x ∈ _
    exact RXm_mem_SU2 x
  | n + 1, x => by
    show RXm x * B (l + 1 + n) * sufOp B l n x ∈ _
    exact mul_mem (mul_mem (RXm_mem_SU2 x) (hB _)) (sufOp_SU B hB l n x)

lemma Pl_SU (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (l : ℕ) (x : ℝ) :
    Pl V l x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  sufOp_SU (extB V) (extB_SU V hV) 0 (l - 1) x

/-- `G_mid`: the Gram entries of the coordinates `Y, Z` of `W_1, …, W_E` (`l : Fin L` is the gate `l + 1`). -/
def Gmid {N : ℕ} (V : Fin (L + 1) → M2) (xs : Fin N → ℝ) : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℝ :=
  fun a b => gram V xs a.1.succ (eYZ a.2) b.1.succ (eYZ b.2)

/-- The stay amplitudes `s_k = ⟨+|P_k|+⟩` on the grid, `k = 1, …, E`. -/
def sG {N : ℕ} (V : Fin (L + 1) → M2) (xs : Fin N → ℝ) : Fin L → Fin N → ℂ :=
  fun k t => stayA (Pl V (k.succ : ℕ) (xs t))

/-- The flip amplitudes `f_k = ⟨+|P_k|−⟩` on the grid. -/
def fG {N : ℕ} (V : Fin (L + 1) → M2) (xs : Fin N → ℝ) : Fin L → Fin N → ℂ :=
  fun k t => flipA (Pl V (k.succ : ℕ) (xs t))

/-- **Proposition A.23, Rayleigh form:** `θᵀ G_mid θ = Q(√2 c)` with `√2 c_l = θ_{l,Y} + i θ_{l,Z}`. -/
theorem rayleigh {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) (θ : Fin L × Fin 2 → ℝ) :
    θ ⬝ᵥ (Gmid V xs *ᵥ θ) = GateBounds.Q (sG V xs) (fG V xs) (gam θ) := by
  have hU : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k => (hV k).1
  have hg : ∀ a b, Gmid V xs a b = GateBounds.avg (fun t =>
      adInv (Pl V a.1.succ (xs t)) (eYZ a.2) ⬝ᵥ adInv (Pl V b.1.succ (xs t)) (eYZ b.2)) := fun a b =>
    gram_mid V hU xs _ _ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega) _ _
  rw [quad_eq]
  simp only [hg]
  rw [avg_lin (fun a b => θ a * θ b) (fun a b t =>
      adInv (Pl V a.1.succ (xs t)) (eYZ a.2) ⬝ᵥ adInv (Pl V b.1.succ (xs t)) (eYZ b.2))]
  unfold GateBounds.Q
  rw [avg_add_mul]
  congr 1
  funext t
  exact point (fun l => Pl V l.succ (xs t)) (fun l => Pl_SU V hV _ _) θ

/-- `‖θ‖² = ‖√2 c‖²`. -/
lemma norm_gam (θ : Fin L × Fin 2 → ℝ) : θ ⬝ᵥ θ = GateBounds.cn2 (gam θ) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, GateBounds.cn2, gam]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp [Complex.normSq_apply]

lemma sc_smul {N E : ℕ} (s : Fin E → Fin N → ℂ) (c : Fin E → ℂ) (r : ℝ) (t : Fin N) :
    GateBounds.sc s (fun l => (r : ℂ) * c l) t = (r : ℂ) * GateBounds.sc s c t := by
  unfold GateBounds.sc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma pc_smul {N E : ℕ} (s f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) (r : ℝ) (t : Fin N) :
    GateBounds.pc s f (fun l => (r : ℂ) * c l) t = (r : ℂ) * GateBounds.pc s f c t := by
  unfold GateBounds.pc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- `Q(r c) = r² Q(c)` for real `r`. -/
lemma Q_smul {N E : ℕ} (s f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) (r : ℝ) :
    GateBounds.Q s f (fun l => (r : ℂ) * c l) = r ^ 2 * GateBounds.Q s f c := by
  unfold GateBounds.Q
  have e1 : GateBounds.avg (fun t => Complex.normSq (GateBounds.sc s (fun l => (r : ℂ) * c l) t +
      starRingEnd ℂ (GateBounds.sc f (fun l => (r : ℂ) * c l) t))) =
      r ^ 2 * GateBounds.avg (fun t => Complex.normSq (GateBounds.sc s c t + starRingEnd ℂ (GateBounds.sc f c t))) := by
    rw [← avg_mul_left]
    congr 1
    funext t
    rw [sc_smul, sc_smul, map_mul, Complex.conj_ofReal, ← mul_add, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have e2 : GateBounds.avg (fun t => (GateBounds.pc s f (fun l => (r : ℂ) * c l) t).im ^ 2) =
      r ^ 2 * GateBounds.avg (fun t => (GateBounds.pc s f c t).im ^ 2) := by
    rw [← avg_mul_left]
    congr 1
    funext t
    rw [pc_smul, Complex.im_ofReal_mul]
    ring
  rw [e1, e2]
  ring

/-- **Proposition A.23, as in the proof:** `θᵀ G_mid θ = 2 Q(c)` with `c_l = (θ_{l,Y} + i θ_{l,Z})/√2`. -/
theorem rayleigh_c {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) (θ : Fin L × Fin 2 → ℝ) :
    θ ⬝ᵥ (Gmid V xs *ᵥ θ) = 2 * GateBounds.Q (sG V xs) (fG V xs) (fun l => gam θ l / (Real.sqrt 2 : ℂ)) := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hg : gam θ = fun l => ((Real.sqrt 2 : ℝ) : ℂ) * (gam θ l / (Real.sqrt 2 : ℂ)) := by
    funext l
    field_simp
  rw [rayleigh V hV xs θ]
  conv_lhs => rw [hg]
  rw [Q_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **λ_min(G_mid) = inf_{‖c‖=1} Q(c)**, with λ_min the infimum of the Rayleigh quotient. -/
theorem lamMin_mid {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) :
    GateBounds.lamMin (Gmid V xs) =
      sInf {r | ∃ c : Fin L → ℂ, GateBounds.cn2 c = 1 ∧ r = GateBounds.Q (sG V xs) (fG V xs) c} := by
  unfold GateBounds.lamMin
  congr 1
  ext r
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨gam θ, by rw [← norm_gam]; exact hθ, rayleigh V hV xs θ⟩
  · rintro ⟨c, hc, rfl⟩
    have hgam : gam (fun a : Fin L × Fin 2 => if a.2 = 0 then (c a.1).re else (c a.1).im) = c := by
      funext l
      simp [gam]
    refine ⟨fun a => if a.2 = 0 then (c a.1).re else (c a.1).im, ?_, ?_⟩
    · rw [norm_gam, hgam]; exact hc
    · rw [rayleigh V hV xs, hgam]

/-- **Corollary A.24(i) for the circuit, Rayleigh form:** `θᵀ G_mid θ ≥ (A_S − σ_F)_+² ‖θ‖²`. -/
theorem cor_i_circuit {N : ℕ} (hN : 0 < N) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (xs : Fin N → ℝ) (θ : Fin L × Fin 2 → ℝ) :
    (max (Real.sqrt (GateBounds.AS2 (sG V xs)) - Real.sqrt (GateBounds.sF2 (fG V xs))) 0) ^ 2 * (θ ⬝ᵥ θ) ≤
      θ ⬝ᵥ (Gmid V xs *ᵥ θ) := by
  rw [rayleigh V hV xs θ, norm_gam]
  exact GateBounds.cor_i hN _ _ _

/-- **Corollary A.24(i) for the circuit:** `λ_min(G_mid) ≥ (A_S − σ_F)_+²` (E ≥ 1, N ≥ 1). -/
theorem lamMin_mid_ge {N : ℕ} (hN : 0 < N) (hL : 0 < L) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (xs : Fin N → ℝ) :
    (max (Real.sqrt (GateBounds.AS2 (sG V xs)) - Real.sqrt (GateBounds.sF2 (fG V xs))) 0) ^ 2 ≤
      GateBounds.lamMin (Gmid V xs) := by
  rw [lamMin_mid V hV xs]
  apply le_csInf
  · refine ⟨_, Pi.single ⟨0, hL⟩ 1, ?_, rfl⟩
    unfold GateBounds.cn2
    rw [Finset.sum_eq_single ⟨0, hL⟩]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rintro r ⟨c, hc, rfl⟩
    have h := GateBounds.cor_i hN (sG V xs) (fG V xs) c
    rwa [hc, mul_one] at h

end GateControl

#print axioms GateControl.gate_coords
#print axioms GateControl.rayleigh
#print axioms GateControl.rayleigh_c
#print axioms GateControl.lamMin_mid
#print axioms GateControl.cor_i_circuit
#print axioms GateControl.lamMin_mid_ge
