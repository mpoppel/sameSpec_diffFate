/-
GramAverage.lean — the Gram matrix of the gate coordinates as a grid average (step 2 of the averaging layer for Proposition A.23;
round 1, 30 Nov 2026; written by Claude).

Paper (proof of Proposition A.23, "The Gram matrix as an average"). Identify traceless Hermitian 2×2 matrices with ℝ³. The inner
product of the moves of the coordinate g of W_l and the coordinate g′ of W_m is E_x[(Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)], where Q_l is the
circuit before W_l (and Q_0 = I). So the block of W_0 is E_x[g·g′] = δ_{gg′}, i.e. G_00 = I. For l ≥ 1, Q_l = P_l W_0, and the
constant rotation Ad(W_0)⁻¹ cancels in the dot products, so (G_mid)_{(l,g),(m,g′)} = E_x[(Ad(P_l)⁻¹g)·(Ad(P_m)⁻¹g′)].

Here, with the circuit of `StateGram` (one gate per block, `V : Fin (L+1) → SU(2)`, E = L) and E_x the grid average `GateBounds.avg`
over grid points `xs : Fin N → ℝ`:
  * `pvec a = a₀X + a₁Y + a₂Z` identifies ℝ³ with the traceless Hermitian matrices; `coords` is its inverse (`herm_expand`), and
    `adInv U g = coords (U† (g·σ) U)` is Ad(U)⁻¹g (`conj_pvec`); `pauli_eq_pvec`: the coordinate X, Y, Z is the unit vector e_j;
  * `move V l P x` is the move of the state under the coordinate P of W_l, i.e. the derivative along s ↦ W_l(cos s + i sin s P)
    (`hasDerivAt_move`); `gram` is the grid average of Re⟨move, move′⟩;
  * `gram_point`: Re⟨t, t′⟩ = (Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′) for the derivatives t, t′ of the state;
  * `gram_eq`: gram = E_x[(Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)];
  * `gram_00`: G_00 = I (entries δ_{jk} for the coordinates X, Y, Z of W_0, N ≥ 1);
  * `Q_eq_P`, `gram_mid`: Q_l = P_l W_0 for l ≥ 1, and the G_mid entries are E_x[(Ad(P_l)⁻¹g)·(Ad(P_m)⁻¹g′)].
-/
import Mathlib
import PhaseLocking
import StateGram
import GateBounds

open Matrix StateGram

noncomputable section

namespace GramAverage

/-! ## ℝ³ ≅ traceless Hermitian matrices -/

/-- `pvec a = a₀X + a₁Y + a₂Z`. -/
def pvec (a : Fin 3 → ℝ) : M2 :=
  !![((a 2 : ℝ) : ℂ), (a 0 : ℂ) - Complex.I * (a 1 : ℂ); (a 0 : ℂ) + Complex.I * (a 1 : ℂ), -((a 2 : ℝ) : ℂ)]

/-- Pauli coordinates of a traceless Hermitian matrix. -/
def coords (M : M2) : Fin 3 → ℝ := ![(M 1 0).re, (M 1 0).im, (M 0 0).re]

/-- `Ad(U)⁻¹ g`: the Pauli coordinates of `U† (g·σ) U`. -/
def adInv (U : M2) (g : Fin 3 → ℝ) : Fin 3 → ℝ := coords (Uᴴ * pvec g * U)

lemma pauli_eq_pvec (j : Fin 3) : pauli j = pvec (Pi.single j 1) := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [pauli, pauli1, pvec]

lemma coords_pvec (a : Fin 3 → ℝ) : coords (pvec a) = a := by
  funext j
  fin_cases j <;> simp [coords, pvec]

lemma pvec_herm (a : Fin 3 → ℝ) : (pvec a)ᴴ = pvec a := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [pvec, Complex.ext_iff]

lemma trace_pvec (a : Fin 3 → ℝ) : trace (pvec a) = 0 := by
  simp [pvec, Matrix.trace, Fin.sum_univ_two]

/-- A traceless Hermitian matrix is `pvec` of its coordinates. -/
lemma herm_expand (M : M2) (hM : Mᴴ = M) (hT : trace M = 0) : M = pvec (coords M) := by
  have e : ∀ i j, star (M j i) = M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    rwa [Matrix.conjTranspose_apply] at this
  have h00 := congrArg Complex.im (e 0 0)
  have h11 := congrArg Complex.im (e 1 1)
  have h10r := congrArg Complex.re (e 1 0)
  have h10i := congrArg Complex.im (e 1 0)
  have hT' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hT
  have hTr := congrArg Complex.re hT'
  have hTi := congrArg Complex.im hT'
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.zero_re, Complex.zero_im] at h00 h11 h10r h10i hTr hTi
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;> simp [pvec, coords] <;> linarith

lemma trace_conj {W : M2} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (M : M2) : trace (Wᴴ * M * W) = trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_conjTranspose_of_unitary hW, Matrix.one_mul]

/-- **`U†(g·σ)U = (Ad(U)⁻¹g)·σ`.** -/
lemma conj_pvec {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (g : Fin 3 → ℝ) :
    Uᴴ * pvec g * U = pvec (adInv U g) := by
  refine herm_expand _ ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pvec_herm,
      Matrix.mul_assoc]
  · rw [trace_conj hU, trace_pvec]

lemma adInv_one (g : Fin 3 → ℝ) : adInv 1 g = g := by
  simp [adInv, coords_pvec]

lemma adInv_mul {A B : M2} (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (g : Fin 3 → ℝ) :
    adInv (A * B) g = adInv B (adInv A g) := by
  show coords ((A * B)ᴴ * pvec g * (A * B)) = coords (Bᴴ * pvec (adInv A g) * B)
  rw [Matrix.conjTranspose_mul]
  have : Bᴴ * Aᴴ * pvec g * (A * B) = Bᴴ * (Aᴴ * pvec g * A) * B := by simp only [Matrix.mul_assoc]
  rw [this, conj_pvec hA]

/-- `a·b = Re tr((a·σ)(b·σ))/2`. -/
lemma dot_eq_trace (a b : Fin 3 → ℝ) : a ⬝ᵥ b = (trace (pvec a * pvec b)).re / 2 := by
  simp [dotProduct, Fin.sum_univ_three, pvec, Matrix.trace, Fin.sum_univ_two]
  ring

/-- **`Ad(W)⁻¹` is a rotation:** it preserves dot products. -/
lemma adInv_dot {W : M2} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin 3 → ℝ) :
    adInv W a ⬝ᵥ adInv W b = a ⬝ᵥ b := by
  rw [dot_eq_trace, dot_eq_trace, ← conj_pvec hW a, ← conj_pvec hW b]
  have hWW := mul_conjTranspose_of_unitary hW
  have : Wᴴ * pvec a * W * (Wᴴ * pvec b * W) = Wᴴ * (pvec a * pvec b) * W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul]
  rw [this, trace_conj hW]

/-- `Re⟨i(a·σ)|0⟩, i(b·σ)|0⟩⟩ = a·b`. -/
lemma re_ip_move (a b : Fin 3 → ℝ) :
    (ip ((Complex.I • pvec a) *ᵥ e0) ((Complex.I • pvec b) *ᵥ e0)).re = a ⬝ᵥ b := by
  simp [ip, e0, pvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-! ## Moves and the Gram matrix -/

variable {L : ℕ}

/-- The move of the state under the coordinate `P` of `W_l`: `(V_L Q_L) Q_l†(iP)Q_l |0⟩`. -/
def move (V : Fin (L + 1) → M2) (ℓ : Fin (L + 1)) (P : M2) (x : ℝ) : Fin 2 → ℂ :=
  (V (Fin.last L) * preOp (extB V) L x) *ᵥ (((preOp (extB V) ℓ x)ᴴ * (Complex.I • P) * preOp (extB V) ℓ x) *ᵥ e0)

/-- `move` is the derivative of the state along `s ↦ W_l(cos s + i sin s P)`. -/
theorem hasDerivAt_move (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ℓ : Fin (L + 1)) (P : M2) (x : ℝ) :
    HasDerivAt (fun s => serialState L (Function.update V ℓ (lieCurve (V ℓ) P s)) x) (move V ℓ P x) 0 := by
  by_cases hℓ : (ℓ : ℕ) < L
  · unfold move
    rw [← tangent_mid_hrep V hV ℓ hℓ P x]
    exact tangent_mid V ℓ hℓ P x
  · have h : ℓ = Fin.last L := Fin.ext (by rw [Fin.val_last]; have := ℓ.isLt; omega)
    subst h
    unfold move
    rw [Fin.val_last, ← tangent_last_hrep V hV P x]
    exact tangent_last V P x

/-- The Gram entry of the coordinates `g` of `W_l` and `g′` of `W_m`: the grid average of `Re⟨move, move′⟩`. -/
def gram {N : ℕ} (V : Fin (L + 1) → M2) (xs : Fin N → ℝ) (ℓ : Fin (L + 1)) (g : Fin 3 → ℝ) (m : Fin (L + 1))
    (g' : Fin 3 → ℝ) : ℝ :=
  GateBounds.avg (fun t => (ip (move V ℓ (pvec g) (xs t)) (move V m (pvec g') (xs t))).re)

lemma smul_conj (A P : M2) : Aᴴ * (Complex.I • P) * A = Complex.I • (Aᴴ * P * A) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma Q_unitary (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ) (x : ℝ) :
    preOp (extB V) k x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  preOp_unitary (extB V) (extB_unitary V hV) k x

/-- The inner product of two moves, pointwise in `x`. -/
lemma re_ip_move_eq (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ℓ m : Fin (L + 1)) (g g' : Fin 3 → ℝ) (x : ℝ) :
    (ip (move V ℓ (pvec g) x) (move V m (pvec g') x)).re =
      adInv (preOp (extB V) ℓ x) g ⬝ᵥ adInv (preOp (extB V) m x) g' := by
  unfold move
  rw [gram_hrep V hV x, smul_conj, smul_conj, conj_pvec (Q_unitary V hV _ x), conj_pvec (Q_unitary V hV _ x),
    re_ip_move]

/-- **Pointwise Gram entry.** For the derivatives `t`, `t′` of the state along the coordinates `g` of `W_l` and `g′` of `W_m`,
`Re⟨t, t′⟩ = (Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)`. -/
theorem gram_point (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ℓ m : Fin (L + 1)) (g g' : Fin 3 → ℝ) (x : ℝ) (t t' : Fin 2 → ℂ)
    (ht : HasDerivAt (fun s => serialState L (Function.update V ℓ (lieCurve (V ℓ) (pvec g) s)) x) t 0)
    (ht' : HasDerivAt (fun s => serialState L (Function.update V m (lieCurve (V m) (pvec g') s)) x) t' 0) :
    (ip t t').re = adInv (preOp (extB V) ℓ x) g ⬝ᵥ adInv (preOp (extB V) m x) g' := by
  rw [ht.unique (hasDerivAt_move V hV ℓ (pvec g) x), ht'.unique (hasDerivAt_move V hV m (pvec g') x)]
  exact re_ip_move_eq V hV ℓ m g g' x

/-- **The Gram matrix as an average:** `G_{(l,g),(m,g′)} = E_x[(Ad(Q_l)⁻¹g)·(Ad(Q_m)⁻¹g′)]`. -/
theorem gram_eq {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (xs : Fin N → ℝ)
    (ℓ m : Fin (L + 1)) (g g' : Fin 3 → ℝ) :
    gram V xs ℓ g m g' =
      GateBounds.avg (fun t => adInv (preOp (extB V) ℓ (xs t)) g ⬝ᵥ adInv (preOp (extB V) m (xs t)) g') := by
  unfold gram
  congr 1
  funext t
  exact re_ip_move_eq V hV ℓ m g g' (xs t)

lemma avg_const {N : ℕ} (hN : 0 < N) (c : ℝ) : GateBounds.avg (fun _ : Fin N => c) = c := by
  unfold GateBounds.avg
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **`G_00 = I`:** for the coordinates `X, Y, Z` (`pvec e_j`) of `W_0`, the Gram entries are `δ_{jk}`. -/
theorem gram_00 {N : ℕ} (hN : 0 < N) (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (xs : Fin N → ℝ) (j k : Fin 3) :
    gram V xs 0 (Pi.single j 1) 0 (Pi.single k 1) = if j = k then 1 else 0 := by
  rw [gram_eq V hV]
  have hQ : ∀ x, preOp (extB V) ((0 : Fin (L + 1)) : ℕ) x = 1 := fun x => by
    rw [Fin.val_zero]
    rfl
  simp only [hQ, adInv_one]
  rw [avg_const hN]
  fin_cases j <;> fin_cases k <;> simp [dotProduct, Pi.single_apply]

/-- `P_l`: the circuit before `W_l` after `W_0`, so that `Q_l = P_l W_0` (`P_l = R_X W_{l−1} ⋯ W_1 R_X`). -/
def Pl (V : Fin (L + 1) → M2) (l : ℕ) (x : ℝ) : M2 := sufOp (extB V) 0 (l - 1) x

lemma extB_zero (V : Fin (L + 1) → M2) : extB V 0 = V 0 := by
  simpa using extB_val V 0

/-- `Q_l = P_l W_0` for `l ≥ 1`. -/
lemma Q_eq_P (V : Fin (L + 1) → M2) (l : ℕ) (hl : 1 ≤ l) (x : ℝ) : preOp (extB V) l x = Pl V l x * V 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, l = 0 + 1 + n := ⟨l - 1, by omega⟩
  rw [preOp_full (extB V) 0 n x, extB_zero]
  unfold Pl
  rw [show 0 + 1 + n - 1 = n by omega]
  show sufOp (extB V) 0 n x * V 0 * 1 = _
  rw [Matrix.mul_one]

lemma sufOp_unitary (B : ℕ → M2) (hB : ∀ k, B k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (l : ℕ) :
    ∀ n x, sufOp B l n x ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | 0, x => by
    show RXm x ∈ _
    exact mem_unitary_of_SU (RXm_mem_SU2 x)
  | n + 1, x => by
    show RXm x * B (l + 1 + n) * sufOp B l n x ∈ _
    exact mul_mem (mul_mem (mem_unitary_of_SU (RXm_mem_SU2 x)) (hB _)) (sufOp_unitary B hB l n x)

/-- **The `G_mid` entries:** for `l, m ≥ 1`, `G_{(l,g),(m,g′)} = E_x[(Ad(P_l)⁻¹g)·(Ad(P_m)⁻¹g′)]` — `Ad(W_0)⁻¹` cancels. -/
theorem gram_mid {N : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (xs : Fin N → ℝ)
    (ℓ m : Fin (L + 1)) (hℓ : 1 ≤ (ℓ : ℕ)) (hm : 1 ≤ (m : ℕ)) (g g' : Fin 3 → ℝ) :
    gram V xs ℓ g m g' = GateBounds.avg (fun t => adInv (Pl V ℓ (xs t)) g ⬝ᵥ adInv (Pl V m (xs t)) g') := by
  rw [gram_eq V hV]
  congr 1
  funext t
  have hP : ∀ (l : ℕ), Pl V l (xs t) ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l =>
    sufOp_unitary (extB V) (extB_unitary V hV) 0 (l - 1) (xs t)
  rw [Q_eq_P V ℓ hℓ, Q_eq_P V m hm, adInv_mul (hP ℓ), adInv_mul (hP m), adInv_dot (hV 0)]

end GramAverage

#print axioms GramAverage.gram_point
#print axioms GramAverage.gram_eq
#print axioms GramAverage.gram_00
#print axioms GramAverage.gram_mid
