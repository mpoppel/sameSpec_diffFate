import Mathlib
import PathStructure
import InitProduct

/-!
# InitBridge — round 3b: connecting the initialisation results to the path structure

Builds on two files that are already proved and must NOT be changed (except, if Lean requires it, the module header of
`InitProduct.lean`; see the instructions):
* `PathStructure.lean` — top coefficient of the serial circuit as a product over blocks (`serial_top_product`), change
  of frame from `R_X` to the diagonal encoding (`reframe`, `circRX_eq_circ`), ancilla circuit (`loc`, `zA`,
  `ancilla_local_flip_locality`).
* `InitProduct.lean` — no-flip amplitude of qml.Rot (`noFlip`, `ketPlus`, `rot`, `noFlipX_rot`, `flipX_rot_le`), the
  product bound (`log_prod_noFlipX_ge`, `prod_noFlipX_ge_exp`), and the zero-initialisation trap (`rx`, `ry`, `rz`,
  `expZ`, `allRX`, `prod_map_rx`, `expZ_rx_ry_rx`, `expZ_rx_rz_rx`).

Every statement below has been checked numerically (random gates, max error 8e-16). Proofs written without a compiler
(3 November 2026); compile with `lake build InitResults` (see the lakefile). Blocks are indexed by `Fin (L + 1 + 1)`: block 0, middle blocks 1 … L, last block L + 1, so the
circuit has E = L + 1 encodings and E − 1 = L middle blocks.
-/

open Complex Matrix Finset

noncomputable section

open Classical

namespace InitBridge

open InitProduct

/-- The middle blocks (neither the first nor the last). -/
def middle (L : ℕ) : Finset (Fin (L + 1 + 1)) := univ.filter (fun l => l ≠ 0 ∧ l ≠ Fin.last (L + 1))

/-! ## G. Bridge from the gate to the path structure -/

lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- A real rotation matrix with `s² + c² = 1` is unitary (stated for opaque reals, so that `simp` does not turn the casts into
complex cosines). -/
lemma rmat_mem (c s : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
    nlinarith [h]

/-- The diagonal phase matrix `diag(c - i s, c + i s)` with `s² + c² = 1` is unitary. -/
lemma zmat_mem (c s : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    !![(c : ℂ) - I * (s : ℂ), 0; 0, (c : ℂ) + I * (s : ℂ)] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
    (try refine ⟨?_, ?_⟩) <;> nlinarith [h]

lemma ry_mem (x : ℝ) : ry x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold ry
  exact rmat_mem (Real.cos (x / 2)) (Real.sin (x / 2)) (Real.sin_sq_add_cos_sq (x / 2))

lemma rz_mem (x : ℝ) : rz x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [rz_eq]
  exact zmat_mem (Real.cos (x / 2)) (Real.sin (x / 2)) (Real.sin_sq_add_cos_sq (x / 2))

theorem rot_mem_unitary (φ θ ω : ℝ) : rot φ θ ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold rot
  exact mul_mem (mul_mem (rz_mem ω) (ry_mem θ)) (rz_mem φ)

theorem Hm_mem_unitary : PathStructure.Hm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hs := inv_sqrt_two_sq
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PathStructure.Hm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    linear_combination 2 * hs

/-- G1: the (0,0) entry of a gate in the diagonal frame of the `R_X` encoding is its no-flip amplitude. -/
theorem frame_entry_eq_noFlip (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (PathStructure.Hm * U * PathStructure.Hm) 0 0 = noFlip ketPlus U := by
  have hs := inv_sqrt_two_sq
  have lhs : (PathStructure.Hm * U * PathStructure.Hm) 0 0
      = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (U 0 0 + U 0 1 + U 1 0 + U 1 1) := by
    simp [PathStructure.Hm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]; ring
  have rhs : noFlip ketPlus U = (U 0 0 + U 0 1 + U 1 0 + U 1 1) / 2 := by
    simp [noFlip, ketPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [lhs, rhs, hs]
  ring

/-- G2: for a unitary 2 × 2 matrix, |conj(M₀₀) M₁₁| = |M₀₀|². -/
theorem unitary_corner_norm (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖starRingEnd ℂ (M 0 0) * M 1 1‖ = Complex.normSq (M 0 0) := by
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) 0) 0
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h1 h2
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.re h2
  simp [Complex.mul_re] at r1 r2
  have n1 : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
    simp only [Complex.normSq_apply]; linarith
  have n2 : Complex.normSq (M 0 1) + Complex.normSq (M 1 1) = 1 := by
    simp only [Complex.normSq_apply]; linarith
  have a : ‖M 1 1‖ ^ 2 = ‖M 0 0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  have e : ‖M 1 1‖ = ‖M 0 0‖ := by
    have := congrArg Real.sqrt a
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hc : ‖(starRingEnd ℂ) (M 0 0)‖ = ‖M 0 0‖ := by simp
  rw [norm_mul, hc, e, Complex.normSq_eq_norm_sq]
  ring

/-- G2': the factor of a middle block in `serial_top_product` has modulus |α|². -/
theorem phiS_middle_norm (L : ℕ) (z : Fin 2 → ℂ) (l : Fin (L + 1 + 1)) (hl : l ∈ middle L)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖PathStructure.phiS (L + 1) z l (PathStructure.Hm * U * PathStructure.Hm)‖
      = Complex.normSq (noFlip ketPlus U) := by
  have hl' : l ≠ 0 ∧ l ≠ Fin.last (L + 1) := by simpa [middle] using hl
  have hM : PathStructure.Hm * U * PathStructure.Hm ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem Hm_mem_unitary hU) Hm_mem_unitary
  unfold PathStructure.phiS
  rw [if_neg hl'.2, if_neg hl'.1, unitary_corner_norm _ hM, frame_entry_eq_noFlip]

/-- G3: |c_E| of the serial `R_X` circuit (gates `V`, written in the diagonal frame by `reframe`, see
`circRX_eq_circ`) = |end factors| × ∏ over the middle blocks of the no-flip probabilities. -/
theorem serial_top_norm (L : ℕ) (z : Fin 2 → ℂ) (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : ∀ l ∈ middle L, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖
      = ‖PathStructure.phiS (L + 1) z 0 (PathStructure.reframe L V 0)‖
        * ‖PathStructure.phiS (L + 1) z (Fin.last (L + 1)) (PathStructure.reframe L V (Fin.last (L + 1)))‖
        * ∏ l ∈ middle L, Complex.normSq (noFlip ketPlus (V l)) := by
  rw [PathStructure.serial_top_product, norm_prod]
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (L + 1 + 1)))]
  rw [← Finset.mul_prod_erase (Finset.univ.erase (0 : Fin (L + 1 + 1))) _
    (Finset.mem_erase.mpr ⟨h0L.symm, Finset.mem_univ _⟩)]
  have hmid : (Finset.univ.erase (0 : Fin (L + 1 + 1))).erase (Fin.last (L + 1)) = middle L := by
    ext l; simp [middle, Finset.mem_erase]; tauto
  rw [hmid, ← mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  have hl' : l ≠ 0 ∧ l ≠ Fin.last (L + 1) := by simpa [middle] using hl
  have hr : PathStructure.reframe L V l = PathStructure.Hm * V l * PathStructure.Hm := by
    simp [PathStructure.reframe, hl'.1, hl'.2]
  show ‖PathStructure.phiS (L + 1) z l (PathStructure.reframe L V l)‖ = _
  rw [hr, phiS_middle_norm L z l hl (V l) (hV l hl)]

/-- G4 (the statement the paper needs): with qml.Rot middle gates of small angles, the top coefficient is at least
the end factors times exp(−2 Σ ((φ+ω)² + θ²)/4) — no exponential decay in depth when Σ stays bounded. -/
theorem serial_top_ge_rot (L : ℕ) (z : Fin 2 → ℂ) (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (φ θ ω : Fin (L + 1 + 1) → ℝ)
    (hrot : ∀ l ∈ middle L, V l = rot (φ l) (θ l) (ω l))
    (hsmall : ∀ l ∈ middle L, ((φ l + ω l) ^ 2 + θ l ^ 2) / 4 ≤ 1 / 2) :
    ‖PathStructure.phiS (L + 1) z 0 (PathStructure.reframe L V 0)‖
        * ‖PathStructure.phiS (L + 1) z (Fin.last (L + 1)) (PathStructure.reframe L V (Fin.last (L + 1)))‖
        * Real.exp (-2 * ∑ l ∈ middle L, ((φ l + ω l) ^ 2 + θ l ^ 2) / 4)
      ≤ ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (PathStructure.reframe L V)
          ((L + 1 : ℕ) : ℤ)‖ := by
  have hU : ∀ l ∈ middle L, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l hl => by
    rw [hrot l hl]; exact rot_mem_unitary _ _ _
  rw [serial_top_norm L z V hU]
  have hprod : ∏ l ∈ middle L, Complex.normSq (noFlip ketPlus (V l))
      = ∏ l ∈ middle L, Complex.normSq (noFlip ketPlus (rot (φ l) (θ l) (ω l))) :=
    Finset.prod_congr rfl (fun l hl => by rw [hrot l hl])
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (prod_noFlipX_ge_exp (middle L) φ θ ω hsmall) (by positivity)

/-! ## D'. The zero-initialisation trap, completed -/

/-- D3 as a derivative statement (round 3 proved `deriv … = 0`, which Mathlib also returns for functions that are not
differentiable). -/
theorem hasDerivAt_ry_inserted (a b : ℝ) :
    HasDerivAt (fun t => expZ (rx a * ry t * rx b)) 0 0 := by
  have h : (fun t => expZ (rx a * ry t * rx b))
      = fun t => Real.cos a * Real.cos b * Real.cos t - Real.sin a * Real.sin b :=
    funext fun t => expZ_rx_ry_rx a t b
  rw [h]
  have h1 := ((Real.hasDerivAt_cos 0).const_mul (Real.cos a * Real.cos b)).sub_const (Real.sin a * Real.sin b)
  convert h1 using 1
  simp

theorem hasDerivAt_rz_inserted (a b : ℝ) :
    HasDerivAt (fun t => expZ (rx a * rz t * rx b)) 0 0 := by
  have h : (fun t => expZ (rx a * rz t * rx b))
      = fun t => Real.cos a * Real.cos b - Real.sin a * Real.sin b * Real.cos t :=
    funext fun t => expZ_rx_rz_rx a t b
  rw [h]
  have h1 := (hasDerivAt_const (0 : ℝ) (Real.cos a * Real.cos b)).sub
    ((Real.hasDerivAt_cos 0).const_mul (Real.sin a * Real.sin b))
  convert h1 using 1
  simp

/-- D2 with all E + 1 trainable gates: `allRX` has E trainable gates; the first gate `RX(θ₀)` acts before them. -/
theorem expZ_allRX_full (x θ₀ : ℝ) (θs : List ℝ) :
    expZ (allRX x θs * rx θ₀) = Real.cos (θs.length * x + θ₀ + θs.sum) := by
  rw [allRX_eq, rx_mul_rx, expZ_rx]
  congr 1
  ring

/-- D4: the trap for the training loss. At a point where every gate is an RX rotation, the squared loss over any finite
data set has zero derivative along an RY (resp. RZ) rotation inserted at any position. `A x` and `B x` list the angles
of all RX gates (trainable and encoding) after and before the insertion point for input `x`. Hence gradient descent
in Lie coordinates never leaves the all-RX set. -/
theorem trap_loss_ry {N : ℕ} (xs ys : Fin N → ℝ) (A B : ℝ → List ℝ) :
    HasDerivAt (fun t => ∑ i, (expZ (((A (xs i)).map rx).prod * ry t * ((B (xs i)).map rx).prod) - ys i) ^ 2)
      0 0 := by
  have hfun : (fun t => ∑ i, (expZ (((A (xs i)).map rx).prod * ry t * ((B (xs i)).map rx).prod) - ys i) ^ 2)
      = fun t => ∑ i, (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum * Real.cos t
          - Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum - ys i) ^ 2 := by
    funext t; simp only [prod_map_rx, expZ_rx_ry_rx]
  rw [hfun]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun t => (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum * Real.cos t
          - Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum - ys i) ^ 2) 0 0 := by
    intro i _
    have h1 := ((((Real.hasDerivAt_cos 0).const_mul (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum)).sub_const
      (Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum)).sub_const (ys i)).pow 2
    convert h1 using 1
    simp
  have hs := HasDerivAt.sum h
  rw [Finset.sum_fn, Finset.sum_const_zero] at hs
  exact hs

theorem trap_loss_rz {N : ℕ} (xs ys : Fin N → ℝ) (A B : ℝ → List ℝ) :
    HasDerivAt (fun t => ∑ i, (expZ (((A (xs i)).map rx).prod * rz t * ((B (xs i)).map rx).prod) - ys i) ^ 2)
      0 0 := by
  have hfun : (fun t => ∑ i, (expZ (((A (xs i)).map rx).prod * rz t * ((B (xs i)).map rx).prod) - ys i) ^ 2)
      = fun t => ∑ i, (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum
          - Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum * Real.cos t - ys i) ^ 2 := by
    funext t; simp only [prod_map_rx, expZ_rx_rz_rx]
  rw [hfun]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun t => (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum
          - Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum * Real.cos t - ys i) ^ 2) 0 0 := by
    intro i _
    have h1 := (((hasDerivAt_const (0 : ℝ) (Real.cos (A (xs i)).sum * Real.cos (B (xs i)).sum)).sub
      ((Real.hasDerivAt_cos 0).const_mul (Real.sin (A (xs i)).sum * Real.sin (B (xs i)).sum))).sub_const (ys i)).pow 2
    convert h1 using 1
    simp
  have hs := HasDerivAt.sum h
  rw [Finset.sum_fn, Finset.sum_const_zero] at hs
  exact hs

/-! ## F. Ancilla circuit with one-qubit middle blocks: the serial funnel returns -/

/-- F1: if every middle block acts on the encoding qubit alone (`loc V = V ⊗ 1`), the top coefficient is the top
coefficient of the same circuit with identity middle blocks (a factor that depends on the end blocks only), times the
serial product over the middle blocks. -/
theorem ancilla_local_middle_top_product (L : ℕ) (z : Fin 2 → ℂ)
    (W : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l ∈ middle L, W l = PathStructure.loc (V l)) :
    PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2) W ((L + 1 : ℕ) : ℤ)
      = PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2)
          (fun l => if l ∈ middle L then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else W l)
          ((L + 1 : ℕ) : ℤ)
        * ∏ l ∈ middle L, (starRingEnd ℂ (V l 0 0) * V l 1 1) := by
  suffices H : ∀ S : Finset (Fin (L + 1 + 1)), S ⊆ middle L →
      PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2) W ((L + 1 : ℕ) : ℤ)
        = PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2)
            (fun l => if l ∈ S then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else W l) ((L + 1 : ℕ) : ℤ)
          * ∏ l ∈ S, (starRingEnd ℂ (V l 0 0) * V l 1 1) by
    exact H (middle L) (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a S ha ih =>
    intro hS
    have haM : a ∈ middle L := hS (Finset.mem_insert_self a S)
    have hSM : S ⊆ middle L := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ha' : a ≠ 0 ∧ a ≠ Fin.last (L + 1) := by simpa [middle] using haM
    set WS : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun l => if l ∈ S then 1 else W l with hWS
    obtain ⟨K, hK⟩ := PathStructure.ancilla_local_flip_locality L z WS a ha'.1 ha'.2 ((L + 1 : ℕ) : ℤ)
    have hV : ∀ U : Matrix (Fin 2) (Fin 2) ℂ,
        PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2)
          (Function.update WS a (PathStructure.loc U)) ((L + 1 : ℕ) : ℤ) = (starRingEnd ℂ (U 0 0) * U 1 1) * K := by
      intro U
      have h := hK U
      rw [PathStructure.touch_top_zero (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2) _ a,
        sub_zero] at h
      exact h
    have e1 : Function.update WS a (PathStructure.loc (V a)) = WS := by
      funext l
      by_cases hl : l = a
      · subst hl; simp [Function.update_self, hWS, ha, hW _ haM]
      · simp [Function.update_of_ne hl]
    have e2 : Function.update WS a (PathStructure.loc 1)
        = (fun l => if l ∈ insert a S then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else W l) := by
      funext l
      by_cases hl : l = a
      · subst hl; simp [Function.update_self, PathStructure.loc]
      · simp [hWS, Finset.mem_insert, hl]
    have hc1 := hV (V a)
    rw [e1] at hc1
    have hc0 := hV 1
    rw [e2] at hc0
    have h11 : (starRingEnd ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      simp
    rw [h11, one_mul] at hc0
    rw [ih hSM, hc1, Finset.prod_insert ha, hc0]
    ring

/-- F2: the same in terms of the gates of the `R_X`-encoded circuit (middle gates `U l` on the encoding qubit, written
in the diagonal frame as `Hm * U l * Hm`): |c_E| = |end factor| × ∏ no-flip probabilities. -/
theorem ancilla_local_middle_top_norm (L : ℕ) (z : Fin 2 → ℂ)
    (W : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ l ∈ middle L, U l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : ∀ l ∈ middle L, W l = PathStructure.loc (PathStructure.Hm * U l * PathStructure.Hm)) :
    ‖PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2) W ((L + 1 : ℕ) : ℤ)‖
      = ‖PathStructure.coeff (L := L + 1) Prod.fst (PathStructure.zA z) ((0, 0) : Fin 2 × Fin 2)
          (fun l => if l ∈ middle L then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else W l)
          ((L + 1 : ℕ) : ℤ)‖
        * ∏ l ∈ middle L, Complex.normSq (noFlip ketPlus (U l)) := by
  rw [ancilla_local_middle_top_product L z W (fun l => PathStructure.Hm * U l * PathStructure.Hm) hW,
    norm_mul, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  have hM : PathStructure.Hm * U l * PathStructure.Hm ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem Hm_mem_unitary (hU l hl)) Hm_mem_unitary
  show ‖(starRingEnd ℂ) ((PathStructure.Hm * U l * PathStructure.Hm) 0 0)
      * (PathStructure.Hm * U l * PathStructure.Hm) 1 1‖ = _
  rw [unitary_corner_norm _ hM, frame_entry_eq_noFlip]

end InitBridge

#print axioms InitBridge.frame_entry_eq_noFlip
#print axioms InitBridge.unitary_corner_norm
#print axioms InitBridge.phiS_middle_norm
#print axioms InitBridge.serial_top_norm
#print axioms InitBridge.serial_top_ge_rot
#print axioms InitBridge.hasDerivAt_ry_inserted
#print axioms InitBridge.hasDerivAt_rz_inserted
#print axioms InitBridge.expZ_allRX_full
#print axioms InitBridge.trap_loss_ry
#print axioms InitBridge.trap_loss_rz
#print axioms InitBridge.ancilla_local_middle_top_product
#print axioms InitBridge.ancilla_local_middle_top_norm
