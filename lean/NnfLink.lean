/-
NnfLink.lean — Theorem A.19, step 7: the Gram matrix of the circuit in terms of the walk (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Telescoping" and "Charge walk"). The inner product of the moves of g at W_l and g′ at W_m is
E_x[(Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)]; for m < l, Q_l = P_{ml}Q_m, so the (m, l) block is E_x[Ad(P_ml)⁻¹]; W_0 enters only as an orthogonal
change of the coordinates of W_0; in charge coordinates Ad(P_ml)⁻¹ = A_m Δ ⋯ A_{l−1} Δ.

Here, for the circuit of `StateGram`/`GramAverage` (gates `V : Fin (L+1) → SU(2)`, E = L) and grid points `xs`:
  * `GS V xs` is the Gram matrix of all coordinates (gate, Pauli direction); the paper's D_SᵀD_S is its restriction to S, i.e. the
    quadratic form on vectors θ with θ(l, X) = 0 for l ≥ 1;
  * `quad_split`: θᵀGθ − ‖θ‖² = E_x Σ_{l ≠ l'} a_l·a_{l'} with a_l = Ad(Q_l)⁻¹θ_l (`av`);
  * `TU U` is the charge matrix of a gate (`cv_gate`), `Pml` the circuit between gates m and m+n, `cv_Pml`: its charge matrix is
    `prodUp` of `NnfProd`;
  * `pair_mid` (1 ≤ m < l): a_m·a_l = Re Σ_c u_m(c) conj((T_m D ⋯ T_{l−1} D u_l)(c)), u = cv θ;
    `pair_zero` (0 < l): a_0·a_l = Re Σ_c u_0(c) conj((D T_1 D ⋯ T_{l−1} D u_l)(c)), with u_0 = cv(Ad(W_0)θ_0) (W_0 dropped);
  * `avg_re_bound`: |E_x Re Σ u conj(A u′)| ≤ Σ_{c,c'} |u_c||u′_{c'}| |E_x A_{cc'}|;
  * `coef_up`, `coef_col`, `coef_entry`: on the equispaced grid, E_x of an entry is the walk coefficient at frequency 0;
  * `up_bound`, `col_bound`, `entry_bound`: these coefficients are bounded by the weighted walks of `NnfRows`.
-/
import Mathlib
import StateGram
import GramAverage
import GateControl
import SinglePath
import NnfGate
import NnfWalk
import NnfMass
import NnfProd
import NnfRows

open Matrix StateGram GramAverage NnfWalk NnfProd

noncomputable section

namespace NnfLink

variable {L : ℕ}

/-! ## One gate in charge coordinates -/

def fa (U : M2) : ℂ := (PathStructure.Hm * U * PathStructure.Hm) 0 0
def fb (U : M2) : ℂ := (PathStructure.Hm * U * PathStructure.Hm) 1 0

/-- The charge matrix of a gate. -/
def TU (U : M2) : M3 := NnfGate.Tm (fa U) (fb U)

lemma frame_eq {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    PathStructure.Hm * U * PathStructure.Hm = GateControl.suMat (fa U) (fb U) :=
  GateControl.su_form (SinglePath.frame_mem_SU U hU)

lemma cv_gate {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (g : Fin 3 → ℝ) :
    NnfGate.cv (adInv U g) = TU U *ᵥ NnfGate.cv g :=
  NnfGate.cv_adInv (mem_unitary_of_SU hU) _ _ (frame_eq hU) g

lemma TU_le {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (c c' : Fin 3) :
    ‖TU U c c'‖ ≤ NnfGate.wgt ‖fb U‖ c c' :=
  NnfGate.Tm_le _ _ (NnfGate.flip_sq (mem_unitary_of_SU hU) _ _ (frame_eq hU)).1 c c'

lemma wgt_symm (b : ℝ) (d d' : Fin 3) : NnfGate.wgt b d d' = NnfGate.wgt b d' d := by
  fin_cases d <;> fin_cases d' <;> rfl

lemma cv_rx' (x : ℝ) (g : Fin 3 → ℝ) : NnfGate.cv (adInv (RXm x) g) = Dm x *ᵥ NnfGate.cv g := by
  funext c
  rw [NnfGate.cv_rx, Dm, Matrix.mulVec_diagonal]
  try rfl

/-! ## The circuit between two gates -/

/-- `R_X(x) B_{m+n−1} ⋯ R_X(x) B_m`. -/
def Pml (B : ℕ → M2) (x : ℝ) (m : ℕ) : ℕ → M2
  | 0 => 1
  | n + 1 => RXm x * B (m + n) * Pml B x m n

lemma preOp_split (B : ℕ → M2) (x : ℝ) (m : ℕ) : ∀ n, preOp B (m + n) x = Pml B x m n * preOp B m x
  | 0 => by
    show preOp B m x = (1 : M2) * preOp B m x
    rw [Matrix.one_mul]
  | n + 1 => by
    show RXm x * B (m + n) * preOp B (m + n) x = RXm x * B (m + n) * Pml B x m n * preOp B m x
    rw [preOp_split B x m n]
    simp only [Matrix.mul_assoc]

lemma Pml_unitary (B : ℕ → M2) (hB : ∀ k, B k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : ℝ) (m : ℕ) :
    ∀ n, Pml B x m n ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | 0 => by
    show (1 : M2) ∈ _
    exact one_mem _
  | n + 1 => by
    show RXm x * B (m + n) * Pml B x m n ∈ _
    exact mul_mem (mul_mem (NnfGate.rx_unitary x) (hB _)) (Pml_unitary B hB x m n)

lemma cv_Pml (B : ℕ → M2) (hB : ∀ k, B k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : ℝ) (m : ℕ) :
    ∀ n g, NnfGate.cv (adInv (Pml B x m n) g) = prodUp (fun j => TU (B j)) x m n *ᵥ NnfGate.cv g
  | 0, g => by
    show NnfGate.cv (adInv 1 g) = (1 : M3) *ᵥ NnfGate.cv g
    rw [adInv_one, Matrix.one_mulVec]
  | n + 1, g => by
    show NnfGate.cv (adInv (RXm x * B (m + n) * Pml B x m n) g) =
      (prodUp (fun j => TU (B j)) x m n * (TU (B (m + n)) * Dm x)) *ᵥ NnfGate.cv g
    rw [adInv_mul (mul_mem (NnfGate.rx_unitary x) (mem_unitary_of_SU (hB _))), cv_Pml B hB x m n,
      adInv_mul (NnfGate.rx_unitary x), cv_gate (hB _), cv_rx']
    simp only [Matrix.mulVec_mulVec]

/-! ## Linearity of `Ad⁻¹` -/

lemma pvec_sum (g : Fin 3 → ℝ) : pvec g = ∑ k, ((g k : ℝ) : ℂ) • pvec (Pi.single k 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pvec, Fin.sum_univ_three, Matrix.sum_apply, Pi.single_apply] <;> ring

lemma coords_sum (r : Fin 3 → ℝ) (M : Fin 3 → M2) (j : Fin 3) :
    coords (∑ k, ((r k : ℝ) : ℂ) • M k) j = ∑ k, r k * coords (M k) j := by
  fin_cases j <;> simp [coords, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]

lemma adInv_lin (U : M2) (g : Fin 3 → ℝ) (j : Fin 3) :
    adInv U g j = ∑ k, g k * adInv U (Pi.single k 1) j := by
  have h : Uᴴ * pvec g * U = ∑ k, ((g k : ℝ) : ℂ) • (Uᴴ * pvec (Pi.single k 1) * U) := by
    rw [pvec_sum g, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  unfold adInv
  rw [h, coords_sum]

/-! ## The quadratic form -/

/-- The Gram matrix of all coordinates: entry ((l, j), (m, k)) is E_x Re⟨move of e_j at W_l, move of e_k at W_m⟩. -/
def GS {N : ℕ} (V : Fin (L + 1) → M2) (xs : Fin N → ℝ) :
    Matrix (Fin (L + 1) × Fin 3) (Fin (L + 1) × Fin 3) ℝ :=
  fun a b => gram V xs a.1 (Pi.single a.2 1) b.1 (Pi.single b.2 1)

/-- The coordinates of gate `l` (zero beyond `L`). -/
def θb (θ : Fin (L + 1) × Fin 3 → ℝ) (l : ℕ) : Fin 3 → ℝ :=
  fun k => if h : l < L + 1 then θ (⟨l, h⟩, k) else 0

/-- `a_l = Ad(Q_l)⁻¹ θ_l`. -/
def av (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) (l : ℕ) (x : ℝ) : Fin 3 → ℝ :=
  adInv (preOp (extB V) l x) (θb θ l)

lemma θb_fin (θ : Fin (L + 1) × Fin 3 → ℝ) (l : Fin (L + 1)) : θb θ l = fun k => θ (l, k) := by
  funext k
  simp [θb, l.isLt]

/-- The move of coordinate `e_j` of gate `l`, rotated back to the input: `Ad(Q_l)⁻¹ e_j`. -/
def wv (V : Fin (L + 1) → M2) (x : ℝ) (a : Fin (L + 1) × Fin 3) : Fin 3 → ℝ :=
  adInv (preOp (extB V) a.1 x) (Pi.single a.2 1)

lemma wv_comb (V : Fin (L + 1) → M2) (θ : Fin (L + 1) × Fin 3 → ℝ) (x : ℝ) (i : Fin 3) :
    ∑ a, θ a * wv V x a i = ∑ l ∈ Finset.range (L + 1), av θ V l x i := by
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun l => av θ V l x i) (L + 1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : av θ V (l : ℕ) x = adInv (preOp (extB V) l x) (fun k => θ (l, k)) := by
    unfold av
    rw [θb_fin θ l]
  rw [e, adInv_lin]
  try rfl

theorem quad_form {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) (θ : Fin (L + 1) × Fin 3 → ℝ) :
    θ ⬝ᵥ (GS V xs *ᵥ θ) =
      GateBounds.avg (fun t => ∑ i, (∑ l ∈ Finset.range (L + 1), av θ V l (xs t) i) ^ 2) := by
  have hU : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k => mem_unitary_of_SU (hV k)
  have hG : ∀ a b, GS V xs a b = GateBounds.avg (fun t => wv V (xs t) a ⬝ᵥ wv V (xs t) b) :=
    fun a b => gram_eq V hU xs a.1 b.1 _ _
  have pt : ∀ t, ∑ a, ∑ b, θ a * θ b * (wv V (xs t) a ⬝ᵥ wv V (xs t) b) =
      ∑ i, (∑ l ∈ Finset.range (L + 1), av θ V l (xs t) i) ^ 2 := by
    intro t
    rw [GateControl.gram_quad θ (wv V (xs t))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wv_comb V θ (xs t) i]
  calc θ ⬝ᵥ (GS V xs *ᵥ θ) = ∑ a, ∑ b, θ a * θ b * GS V xs a b := GateControl.quad_eq _ _
    _ = ∑ a, ∑ b, θ a * θ b * GateBounds.avg (fun t => wv V (xs t) a ⬝ᵥ wv V (xs t) b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hG a b]
    _ = GateBounds.avg (fun t => ∑ a, ∑ b, θ a * θ b * (wv V (xs t) a ⬝ᵥ wv V (xs t) b)) :=
        GateControl.avg_lin (fun a b => θ a * θ b) (fun a b t => wv V (xs t) a ⬝ᵥ wv V (xs t) b)
    _ = GateBounds.avg (fun t => ∑ i, (∑ l ∈ Finset.range (L + 1), av θ V l (xs t) i) ^ 2) :=
        congrArg GateBounds.avg (funext pt)

lemma sq_expand (s : Finset ℕ) (a : ℕ → Fin 3 → ℝ) :
    ∑ i, (∑ l ∈ s, a l i) ^ 2 = ∑ l ∈ s, ∑ l' ∈ s, a l ⬝ᵥ a l' := by
  simp only [sq, Finset.sum_mul_sum, dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

lemma off_split (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ l ∈ s, ∑ l' ∈ s, f l l' = ∑ l ∈ s, f l l + ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else f l l') := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h1 : ∑ l' ∈ s, (if l = l' then f l l' else 0) = f l l := by
    rw [Finset.sum_ite_eq, if_pos hl]
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  split_ifs <;> simp

lemma theta_dot (θ : Fin (L + 1) × Fin 3 → ℝ) :
    θ ⬝ᵥ θ = ∑ l ∈ Finset.range (L + 1), θb θ l ⬝ᵥ θb θ l := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => θb θ l ⬝ᵥ θb θ l) (L + 1)]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [θb_fin θ l]

/-- **θᵀGθ − ‖θ‖² is the average of the cross terms.** -/
theorem quad_split {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) (hN : 0 < N) (θ : Fin (L + 1) × Fin 3 → ℝ) :
    θ ⬝ᵥ (GS V xs *ᵥ θ) - θ ⬝ᵥ θ =
      GateBounds.avg (fun t => ∑ l ∈ Finset.range (L + 1), ∑ l' ∈ Finset.range (L + 1),
        (if l = l' then 0 else av θ V l (xs t) ⬝ᵥ av θ V l' (xs t))) := by
  have hU : ∀ k, extB V k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k => mem_unitary_of_SU (GateControl.extB_SU V hV k)
  rw [quad_form V hV xs θ]
  have pt : ∀ t, ∑ i, (∑ l ∈ Finset.range (L + 1), av θ V l (xs t) i) ^ 2 =
      θ ⬝ᵥ θ + ∑ l ∈ Finset.range (L + 1), ∑ l' ∈ Finset.range (L + 1),
        (if l = l' then 0 else av θ V l (xs t) ⬝ᵥ av θ V l' (xs t)) := by
    intro t
    rw [sq_expand, off_split, theta_dot]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact adInv_dot (preOp_unitary _ hU l (xs t)) _ _
  simp only [pt]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold GateBounds.avg
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hN']
  ring

/-! ## Cross terms in charge coordinates -/

/-- **1 ≤ m < l.** -/
theorem pair_mid (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (θ : Fin (L + 1) × Fin 3 → ℝ) (m l : ℕ) (hml : m < l) (x : ℝ) :
    av θ V m x ⬝ᵥ av θ V l x =
      (∑ c, NnfGate.cv (θb θ m) c * starRingEnd ℂ
        ((prodUp (fun j => TU (extB V j)) x m (l - m) *ᵥ NnfGate.cv (θb θ l)) c)).re := by
  have hU : ∀ k, extB V k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k => mem_unitary_of_SU (GateControl.extB_SU V hV k)
  have hs := preOp_split (extB V) x m (l - m)
  rw [show m + (l - m) = l by omega] at hs
  unfold av
  rw [hs, adInv_mul (Pml_unitary _ hU x m _), adInv_dot (preOp_unitary _ hU m x), NnfGate.cv_dot,
    cv_Pml (extB V) (GateControl.extB_SU V hV) x m]

/-- **m = 0 < l**, with `W_0` moved onto the coordinates of `W_0`. -/
theorem pair_zero (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (θ : Fin (L + 1) × Fin 3 → ℝ) (l : ℕ) (hl : 1 ≤ l) (x : ℝ) :
    av θ V 0 x ⬝ᵥ av θ V l x =
      (∑ c, NnfGate.cv (adInv (extB V 0)ᴴ (θb θ 0)) c * starRingEnd ℂ
        (((Dm x * prodUp (fun j => TU (extB V j)) x 1 (l - 1)) *ᵥ NnfGate.cv (θb θ l)) c)).re := by
  have hU : ∀ k, extB V k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k => mem_unitary_of_SU (GateControl.extB_SU V hV k)
  have hH : (extB V 0)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have := Unitary.star_mem (hU 0)
    rwa [Matrix.star_eq_conjTranspose] at this
  have hHB : (extB V 0)ᴴ * extB V 0 = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (hU 0)
    rwa [Matrix.star_eq_conjTranspose] at this
  have hθ0 : θb θ 0 = adInv (extB V 0) (adInv (extB V 0)ᴴ (θb θ 0)) := by
    rw [← adInv_mul hH, hHB, adInv_one]
  have h1 : preOp (extB V) 1 x = RXm x * extB V 0 := by
    show RXm x * extB V 0 * (1 : M2) = _
    rw [Matrix.mul_one]
  have hs := preOp_split (extB V) x 1 (l - 1)
  rw [show 1 + (l - 1) = l by omega, h1] at hs
  unfold av
  rw [show preOp (extB V) 0 x = (1 : M2) from rfl, adInv_one, hs, adInv_mul (Pml_unitary _ hU x 1 _),
    adInv_mul (NnfGate.rx_unitary x)]
  conv_lhs => rw [hθ0]
  rw [adInv_dot (hU 0), NnfGate.cv_dot, cv_rx', cv_Pml (extB V) (GateControl.extB_SU V hV) x 1, Matrix.mulVec_mulVec]

/-! ## Averages of cross terms -/

lemma dot_mulVec (u v : Fin 3 → ℂ) (A : M3) :
    ∑ c, u c * starRingEnd ℂ ((A *ᵥ v) c) = ∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (A c c') := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring

theorem avg_re_bound {N : ℕ} (hN : 0 < N) (u v : Fin 3 → ℂ) (A : Fin N → M3) (f : Fin N → ℝ)
    (hf : ∀ t, f t = (∑ c, u c * starRingEnd ℂ ((A t *ᵥ v) c)).re) :
    |GateBounds.avg f| ≤ ∑ c, ∑ c', ‖u c‖ * ‖v c'‖ * (‖∑ t, A t c c'‖ / N) := by
  have tot : ∑ t, f t = (∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (∑ t, A t c c')).re := by
    simp only [hf, dot_mulVec]
    rw [← Complex.re_sum]
    congr 1
    simp only [map_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Finset.sum_comm
  have hX : |(∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (∑ t, A t c c')).re| ≤
      ∑ c, ∑ c', ‖u c‖ * ‖v c'‖ * ‖∑ t, A t c c'‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold GateBounds.avg
  rw [tot, abs_div, abs_of_pos hNpos]
  have e : ∑ c, ∑ c', ‖u c‖ * ‖v c'‖ * (‖∑ t, A t c c'‖ / N) =
      (∑ c, ∑ c', ‖u c‖ * ‖v c'‖ * ‖∑ t, A t c c'‖) / N := by
    simp only [Finset.sum_div, mul_div_assoc]
  rw [e, div_le_div_iff_of_pos_right hNpos]
  exact hX

/-! ## Grid averages of entries are walk coefficients -/

theorem coef_up (L : ℕ) (hL : 1 ≤ L) (x₀ : ℝ) (T : ℕ → M3) (m n : ℕ) (c c' : Fin 3) (S₀ : ℤ)
    (hS : |S₀| + (n : ℤ) + 1 ≤ (L : ℤ) + 1) :
    ∑ t, ex S₀ (eqGrid L x₀ t) * prodUp T (eqGrid L x₀ t) m n c c' =
      ((2 * L + 1 : ℕ) : ℂ) * walkC (fun k => T (m + k)) true (dl c S₀) n c' 0 := by
  rw [Finset.sum_congr rfl fun t _ => row_eq T (eqGrid L x₀ t) m c S₀ ((L : ℤ) + 1) n hS c']
  exact grid_sum L x₀ (fun S => walkC (fun k => T (m + k)) true (dl c S₀) n c' S) ((L : ℤ) + 1)
    (by positivity) (by omega)

theorem coef_col (L : ℕ) (hL : 1 ≤ L) (x₀ : ℝ) (T : ℕ → M3) (n : ℕ) (c c' : Fin 3)
    (hn : (n : ℤ) + 2 ≤ (L : ℤ) + 1) :
    ∑ t, (Dm (eqGrid L x₀ t) * prodUp T (eqGrid L x₀ t) 1 n) c c' =
      ((2 * L + 1 : ℕ) : ℂ) *
        walkC (fun k => Matrix.transpose (T (1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n c 0 := by
  rw [Finset.sum_congr rfl fun t _ => col_eq T (eqGrid L x₀ t) c' ((L : ℤ) + 1) n 1 hn c]
  exact grid_sum L x₀
    (fun S => walkC (fun k => Matrix.transpose (T (1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n c S)
    ((L : ℤ) + 1) (by positivity) (by omega)

theorem coef_entry (L : ℕ) (hL : 1 ≤ L) (x₀ : ℝ) (T : ℕ → M3) (m n : ℕ) (c c' : Fin 3)
    (hn : (n : ℤ) + 2 ≤ (L : ℤ) + 1) :
    ∑ t, prodUp T (eqGrid L x₀ t) m (n + 1) c c' =
      ((2 * L + 1 : ℕ) : ℂ) * stepC (Matrix.transpose (T m)) false
        (walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n) c 0 := by
  rw [Finset.sum_congr rfl fun t _ => entry_down T (eqGrid L x₀ t) c' ((L : ℤ) + 1) n m hn c]
  exact grid_sum L x₀
    (fun S => stepC (Matrix.transpose (T m)) false
      (walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n) c S)
    ((L : ℤ) + 1) (by positivity) (by omega)

/-! ## Bounds by the weighted walks -/

lemma dl_le (c : Fin 3) (S₀ : ℤ) : ∀ d S, ‖dl c S₀ d S‖ ≤ ∑ o, NnfMass.start c S₀ o d S := by
  intro d S
  by_cases h : d = c ∧ S = S₀
  · obtain ⟨rfl, rfl⟩ := h
    simp [dl, NnfMass.start, Fin.sum_univ_four]
  · rw [show dl c S₀ d S = 0 from if_neg h, norm_zero]
    exact Finset.sum_nonneg fun o _ => NnfMass.start_nonneg c S₀ o d S

/-- Upwards: the coefficient is at most the weighted walk through the amplitudes `bt (m + k)`. -/
theorem up_bound (T : ℕ → M3) (bt : ℕ → ℝ) (hbt : ∀ j, 0 ≤ bt j)
    (hT : ∀ j d d', ‖T j d d'‖ ≤ NnfGate.wgt (bt j) d d') (m n : ℕ) (c c' : Fin 3) (S₀ : ℤ) :
    ‖walkC (fun k => T (m + k)) true (dl c S₀) n c' 0‖ ≤
      ∑ o, NnfRows.Wu (fun k => bt (m + k)) c S₀ n o c' 0 :=
  walk_bound (fun k => T (m + k)) (fun k => NnfGate.wgt (bt (m + k))) (fun k d d' => hT _ d d')
    (fun k d d' => NnfMass.wgt_nonneg (hbt _) d d') true (dl c S₀) (NnfMass.start c S₀)
    (NnfMass.start_nonneg c S₀) (dl_le c S₀) n c' 0

/-- Downwards to `W₀`: through the amplitudes `bt (n − k)`. -/
theorem col_bound (T : ℕ → M3) (bt : ℕ → ℝ) (hbt : ∀ j, 0 ≤ bt j)
    (hT : ∀ j d d', ‖T j d d'‖ ≤ NnfGate.wgt (bt j) d d') (n : ℕ) (c c' : Fin 3) :
    ‖walkC (fun k => Matrix.transpose (T (1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n c 0‖ ≤
      ∑ o, NnfRows.Wu (fun k => bt (n - k)) c' (NnfGate.chg c') n o c 0 := by
  have hG : ∀ k d d', ‖Matrix.transpose (T (1 + n - 1 - k)) d d'‖ ≤ NnfGate.wgt (bt (n - k)) d d' := by
    intro k d d'
    rw [Matrix.transpose_apply, show 1 + n - 1 - k = n - k by omega, wgt_symm]
    exact hT _ d' d
  exact walk_bound _ (fun k => NnfGate.wgt (bt (n - k))) hG
    (fun k d d' => NnfMass.wgt_nonneg (hbt _) d d') true (dl c' (NnfGate.chg c')) (NnfMass.start c' (NnfGate.chg c'))
    (NnfMass.start_nonneg c' _) (dl_le c' _) n c 0

/-- Downwards to a middle gate `m`: the walk through `bt (m + n − k)`, then gate `m` without a phase. -/
theorem entry_bound (T : ℕ → M3) (bt : ℕ → ℝ) (hbt : ∀ j, 0 ≤ bt j)
    (hT : ∀ j d d', ‖T j d d'‖ ≤ NnfGate.wgt (bt j) d d') (m n : ℕ) (c c' : Fin 3) :
    ‖stepC (Matrix.transpose (T m)) false
        (walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n) c 0‖ ≤
      ∑ d, NnfGate.wgt (bt m) d c * ∑ o, NnfRows.Wu (fun k => bt (m + n - k)) c' (NnfGate.chg c') n o d 0 := by
  have hG : ∀ k d d', ‖Matrix.transpose (T (m + 1 + n - 1 - k)) d d'‖ ≤ NnfGate.wgt (bt (m + n - k)) d d' := by
    intro k d d'
    rw [Matrix.transpose_apply, show m + 1 + n - 1 - k = m + n - k by omega, wgt_symm]
    exact hT _ d' d
  have hw := walk_bound _ (fun k => NnfGate.wgt (bt (m + n - k))) hG
    (fun k d d' => NnfMass.wgt_nonneg (hbt _) d d') true (dl c' (NnfGate.chg c')) (NnfMass.start c' (NnfGate.chg c'))
    (NnfMass.start_nonneg c' _) (dl_le c' _) n
  simp only [stepC]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, Matrix.transpose_apply, wgt_symm]
  have h0 : (0 : ℤ) - sh false c = 0 := by simp [sh]
  rw [h0]
  exact mul_le_mul (hT m c d) (hw d 0) (norm_nonneg _) (NnfMass.wgt_nonneg (hbt m) c d)

end NnfLink

#print axioms NnfLink.cv_Pml
#print axioms NnfLink.quad_split
#print axioms NnfLink.pair_mid
#print axioms NnfLink.pair_zero
#print axioms NnfLink.avg_re_bound
#print axioms NnfLink.coef_up
#print axioms NnfLink.coef_col
#print axioms NnfLink.coef_entry
#print axioms NnfLink.up_bound
#print axioms NnfLink.col_bound
#print axioms NnfLink.entry_bound
