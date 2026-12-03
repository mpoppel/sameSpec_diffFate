/-
StateGram.lean — the state's tangent vectors as operators, and the h-representation of their inner products
(step 1 of the averaging layer for Theorem A.19 and Proposition A.23; round 1, 30 Nov 2026; written by Claude).

Paper (proof of Theorem A.19, "Telescoping"; proof of Proposition A.23, "The Gram matrix as an average"). The coordinate P of W_l
moves the state by U i Q_l†PQ_l|0⟩, with Q_l = R_X(x)W_{l−1}⋯R_X(x)W_0 the circuit before W_l and U the whole circuit; so the
inner product of the moves of two coordinates is Re⟨0|(Q_l†(iP)Q_l)†(Q_m†(iP′)Q_m)|0⟩: the whole circuit cancels.

Here, for blocks `V : Fin (L+1) → M2` (the paper's W_0, …, W_E, one gate per block, E = L), with `serialState` of `PhaseLocking`:
  * `preOp B k x` is Q_k(x) = R_X(x) B_{k−1} ⋯ R_X(x) B_0 and `state_eq`: ψ(x) = V_L Q_L(x)|0⟩;
  * `sufOp B l n x` is the part of Q_{l+1+n} after block l, and `preOp_update`: replacing block l by M gives
    Q_{l+1+n} = S_{l,n} M Q_l (`preOp_full`: with M = B_l, Q_{l+1+n} = S_{l,n} B_l Q_l) — the telescoping identity;
  * `tangent_mid`, `tangent_last`: the derivative of ψ along the Lie-coordinate curve s ↦ W_l(cos s + i sin s P);
  * `tangent_mid_hrep`, `tangent_last_hrep`: that derivative is (V_L Q_L) Q_l†(iP)Q_l|0⟩ (unitary gates);
  * `gram_hrep` (via the project's `ip_unitary`): inner products of two such moves do not depend on the circuit after the gates (the h-representation).
-/
import Mathlib
import PhaseLocking

open Matrix

noncomputable section

namespace StateGram

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The input state `|0⟩`. -/
def e0 : Fin 2 → ℂ := ![1, 0]

variable {L : ℕ}

/-- ℕ-indexed blocks, identity past the last. -/
def extB (V : Fin (L + 1) → M2) (k : ℕ) : M2 := if h : k < L + 1 then V ⟨k, h⟩ else 1

/-- `Q_k(x) = R_X(x) B_{k−1} ⋯ R_X(x) B_0`, the circuit before block `k`. -/
def preOp (B : ℕ → M2) : ℕ → ℝ → M2
  | 0, _ => 1
  | k + 1, x => RXm x * B k * preOp B k x

/-- `S_{l,n}(x) = R_X(x) B_{l+n} ⋯ R_X(x) B_{l+1} R_X(x)`, the part of `Q_{l+1+n}` after block `l`. -/
def sufOp (B : ℕ → M2) (l : ℕ) : ℕ → ℝ → M2
  | 0, x => RXm x
  | n + 1, x => RXm x * B (l + 1 + n) * sufOp B l n x

/-! ## The state through `Q_k` -/

lemma preState_eq (B : ℕ → M2) : ∀ k x, preState B k x = preOp B k x *ᵥ e0
  | 0, x => by simp [preState, preOp, e0]
  | k + 1, x => by
    simp only [preState, preOp, preState_eq B k x, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma extB_val (V : Fin (L + 1) → M2) (k : Fin (L + 1)) : extB V k = V k := by
  simp [extB, k.isLt]

/-- `ψ(x) = V_L Q_L(x) |0⟩`. -/
lemma state_eq (V : Fin (L + 1) → M2) (x : ℝ) :
    serialState L V x = V (Fin.last L) *ᵥ (preOp (extB V) L x *ᵥ e0) := by
  rw [serialState_eq_preState L V (extB V) (fun k => extB_val V k) x, preState_eq]

lemma extB_update (V : Fin (L + 1) → M2) (ℓ : Fin (L + 1)) (M : M2) :
    extB (Function.update V ℓ M) = Function.update (extB V) (ℓ : ℕ) M := by
  funext k
  by_cases h : k < L + 1
  · by_cases hk : k = (ℓ : ℕ)
    · subst hk
      simp [extB, h, Fin.eta]
    · have hne : (⟨k, h⟩ : Fin (L + 1)) ≠ ℓ := fun e => hk (congrArg Fin.val e)
      rw [Function.update_of_ne hk]
      simp only [extB]
      rw [dif_pos h, dif_pos h, Function.update_of_ne hne]
  · have hne : k ≠ (ℓ : ℕ) := by have := ℓ.isLt; omega
    rw [Function.update_of_ne hne]
    simp [extB, h]

/-! ## Telescoping -/

lemma preOp_update_le (B : ℕ → M2) (l : ℕ) (M : M2) :
    ∀ k, k ≤ l → ∀ x, preOp (Function.update B l M) k x = preOp B k x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    simp only [preOp]
    rw [Function.update_of_ne (by omega : k ≠ l), preOp_update_le B l M k (by omega) x]

/-- **Telescoping.** Replacing block `l` by `M`: `Q_{l+1+n} = S_{l,n} M Q_l`. -/
lemma preOp_update (B : ℕ → M2) (l : ℕ) (M : M2) :
    ∀ n x, preOp (Function.update B l M) (l + 1 + n) x = sufOp B l n x * M * preOp B l x
  | 0, x => by
    show RXm x * Function.update B l M l * preOp (Function.update B l M) l x = RXm x * M * preOp B l x
    rw [Function.update_self, preOp_update_le B l M l le_rfl x]
  | n + 1, x => by
    show RXm x * Function.update B l M (l + 1 + n) * preOp (Function.update B l M) (l + 1 + n) x =
      RXm x * B (l + 1 + n) * sufOp B l n x * M * preOp B l x
    rw [Function.update_of_ne (by omega : l + 1 + n ≠ l), preOp_update B l M n x]
    simp only [Matrix.mul_assoc]

/-- `Q_{l+1+n} = S_{l,n} B_l Q_l`. -/
lemma preOp_full (B : ℕ → M2) (l n : ℕ) (x : ℝ) : preOp B (l + 1 + n) x = sufOp B l n x * B l * preOp B l x := by
  have h := preOp_update B l (B l) n x
  rwa [Function.update_eq_self] at h

/-! ## Tangent vectors -/

/-- **The move of coordinate `P` of a block `W_l` with `l < L`.** -/
theorem tangent_mid (V : Fin (L + 1) → M2) (ℓ : Fin (L + 1)) (hℓ : (ℓ : ℕ) < L) (P : M2) (x : ℝ) :
    HasDerivAt (fun s => serialState L (Function.update V ℓ (lieCurve (V ℓ) P s)) x)
      ((V (Fin.last L) * sufOp (extB V) ℓ (L - ℓ - 1) x) *ᵥ
        ((V ℓ * (Complex.I • P)) *ᵥ (preOp (extB V) ℓ x *ᵥ e0))) 0 := by
  have hlast : Fin.last L ≠ ℓ := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hfun : (fun s => serialState L (Function.update V ℓ (lieCurve (V ℓ) P s)) x) =
      fun s => (V (Fin.last L) * sufOp (extB V) ℓ (L - ℓ - 1) x) *ᵥ
        (lieCurve (V ℓ) P s *ᵥ (preOp (extB V) ℓ x *ᵥ e0)) := by
    funext s
    rw [state_eq, extB_update, Function.update_of_ne hlast]
    have hk := preOp_update (extB V) ℓ (lieCurve (V ℓ) P s) (L - ℓ - 1) x
    rw [show (ℓ : ℕ) + 1 + (L - ℓ - 1) = L by omega] at hk
    rw [hk]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hfun]
  exact hasDerivAt_mulVec_mulVec_const _ (lieCurve (V ℓ) P) _ (lieCurve_hasDerivAt (V ℓ) P) _

/-- **The move of coordinate `P` of the last block `W_L`.** -/
theorem tangent_last (V : Fin (L + 1) → M2) (P : M2) (x : ℝ) :
    HasDerivAt (fun s => serialState L (Function.update V (Fin.last L) (lieCurve (V (Fin.last L)) P s)) x)
      ((V (Fin.last L) * (Complex.I • P)) *ᵥ (preOp (extB V) L x *ᵥ e0)) 0 := by
  have hfun : (fun s => serialState L (Function.update V (Fin.last L) (lieCurve (V (Fin.last L)) P s)) x) =
      fun s => (1 : M2) *ᵥ (lieCurve (V (Fin.last L)) P s *ᵥ (preOp (extB V) L x *ᵥ e0)) := by
    funext s
    rw [state_eq, extB_update, Function.update_self, Matrix.one_mulVec]
    congr 2
    exact preOp_update_le (extB V) L _ L le_rfl x
  rw [hfun]
  have h := hasDerivAt_mulVec_mulVec_const (1 : M2) (lieCurve (V (Fin.last L)) P) _
    (lieCurve_hasDerivAt (V (Fin.last L)) P)
    (preOp (extB V) L x *ᵥ e0)
  simpa only [Matrix.one_mulVec] using h

/-! ## The h-representation -/

lemma mem_unitary_of_SU {A : M2} (h : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : A ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  h.1

lemma preOp_unitary (B : ℕ → M2) (hB : ∀ k, B k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∀ k x, preOp B k x ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | 0, _ => by
    show (1 : M2) ∈ _
    exact one_mem _
  | k + 1, x => by
    show RXm x * B k * preOp B k x ∈ _
    exact mul_mem (mul_mem (mem_unitary_of_SU (RXm_mem_SU2 x)) (hB k)) (preOp_unitary B hB k x)

lemma extB_unitary (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ) :
    extB V k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold extB
  split_ifs
  · exact hV _
  · exact one_mem _

lemma mul_conjTranspose_of_unitary {A : M2} (h : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : A * Aᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp h
  rwa [Matrix.star_eq_conjTranspose] at this

/-- **h-representation, block `l < L`:** the move is `(V_L Q_L) Q_l†(iP)Q_l |0⟩`. -/
theorem tangent_mid_hrep (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ℓ : Fin (L + 1)) (hℓ : (ℓ : ℕ) < L) (P : M2) (x : ℝ) :
    (V (Fin.last L) * sufOp (extB V) ℓ (L - ℓ - 1) x) *ᵥ ((V ℓ * (Complex.I • P)) *ᵥ (preOp (extB V) ℓ x *ᵥ e0)) =
      (V (Fin.last L) * preOp (extB V) L x) *ᵥ
        (((preOp (extB V) ℓ x)ᴴ * (Complex.I • P) * preOp (extB V) ℓ x) *ᵥ e0) := by
  have hfull := preOp_full (extB V) ℓ (L - ℓ - 1) x
  rw [show (ℓ : ℕ) + 1 + (L - ℓ - 1) = L by omega, extB_val] at hfull
  have hQ := mul_conjTranspose_of_unitary (preOp_unitary (extB V) (extB_unitary V hV) ℓ x)
  rw [hfull]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (preOp (extB V) ℓ x) (preOp (extB V) ℓ x)ᴴ, hQ, Matrix.one_mul]

/-- **h-representation, last block:** the move is `(V_L Q_L) Q_L†(iP)Q_L |0⟩`. -/
theorem tangent_last_hrep (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (P : M2) (x : ℝ) :
    (V (Fin.last L) * (Complex.I • P)) *ᵥ (preOp (extB V) L x *ᵥ e0) =
      (V (Fin.last L) * preOp (extB V) L x) *ᵥ
        (((preOp (extB V) L x)ᴴ * (Complex.I • P) * preOp (extB V) L x) *ᵥ e0) := by
  have hQ := mul_conjTranspose_of_unitary (preOp_unitary (extB V) (extB_unitary V hV) L x)
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (preOp (extB V) L x) (preOp (extB V) L x)ᴴ, hQ, Matrix.one_mul]

/-- **The h-representation of the Gram entries.** For two moves of the form `(V_L Q_L) A |0⟩`, `(V_L Q_L) B |0⟩` (as given by
`tangent_mid_hrep`, `tangent_last_hrep`), the inner product is that of `A|0⟩` and `B|0⟩`: the circuit after the gates cancels. -/
theorem gram_hrep (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : ℝ) (A B : M2) :
    ip ((V (Fin.last L) * preOp (extB V) L x) *ᵥ (A *ᵥ e0)) ((V (Fin.last L) * preOp (extB V) L x) *ᵥ (B *ᵥ e0)) =
      ip (A *ᵥ e0) (B *ᵥ e0) :=
  _root_.ip_unitary _ (mul_mem (hV _) (preOp_unitary (extB V) (extB_unitary V hV) L x)) _ _

end StateGram

#print axioms StateGram.preOp_update
#print axioms StateGram.tangent_mid
#print axioms StateGram.tangent_last
#print axioms StateGram.tangent_mid_hrep
#print axioms StateGram.tangent_last_hrep
#print axioms StateGram.gram_hrep
