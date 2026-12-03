/-
MultiGate.lean — several gates per block: J Jᵀ of the gate-level Jacobian is t times J Jᵀ of the block-level Jacobian (round 1,
24 Nov 2026; written by Claude).

Appendix A (conventions): "for several gates per block, read every statement in block coordinates"; Section 6 uses five gates per
block. For the paper's circuit with `t` SU(2) or U(2) gates in each block,

  * `gram_stack`   J_gates J_gatesᵀ = t · J_blocks J_blocksᵀ, where J_blocks is the Jacobian of the circuit with one gate per block
                   (the block products). Hence the two Jacobians have the same rank, the same left singular vectors and the same
                   condition number, and the singular values differ by the factor √t.

Proof. Perturbing gate g of block ℓ along its Pauli coordinate p moves the block along W_ℓ · i(D† P_p D), with D the product of the
gates before g (`blockProd_split_unitary`); the column of J is a real-linear function of that direction (`colDir`, `Dfun`). Conjugation
by D is an orthogonal change of the Pauli basis, which leaves Σ_p (column)(column)ᵀ unchanged (`pauli_frame_invariant`, Lemma B.2);
summing over the t gates of the block gives the factor t.
-/
import Mathlib
import PhaseLocking
import PathStructure
import NoFlipBook
import NoFlipJ

open Matrix Finset

noncomputable section

namespace MultiGate

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The block products -/

/-- The block products of a circuit with several gates per block. -/
def blocks {L tbl : ℕ} (G : Gates L tbl (Fin 2)) : Fin (L + 1) → M2 := fun ℓ => blockProd tbl (fun g => G (ℓ, g))

lemma gcv_blocks {L tbl : ℕ} (G : Gates L tbl (Fin 2)) :
    gateCoeffVec L tbl G = gateCoeffVec L 1 (fun i => blocks G i.1) := by
  have hs : ∀ x, gateState L tbl G x = gateState L 1 (fun i => blocks G i.1) x := by
    intro x
    unfold gateState
    refine congrArg (fun f => serialState L f x) ?_
    funext ℓ
    simp [blocks, blockProd]
  have hm : gateModel L tbl G = gateModel L 1 (fun i => blocks G i.1) := by
    funext x
    unfold gateModel
    rw [hs]
  unfold gateCoeffVec
  rw [hm]

lemma blocks_perturb {L tbl : ℕ} (G : Gates L tbl (Fin 2)) (ℓ : Fin (L + 1)) (g : Fin tbl) (M : M2) :
    blocks (perturb G (ℓ, g) M) =
      Function.update (blocks G) ℓ (blockProd tbl (Function.update (fun g' => G (ℓ, g')) g M)) := by
  funext ℓ'
  by_cases h : ℓ' = ℓ
  · subst h
    rw [Function.update_self]
    unfold blocks perturb
    refine congrArg (blockProd tbl) ?_
    funext g'
    by_cases hg : g' = g
    · subst hg
      simp
    · rw [Function.update_of_ne hg, Function.update_of_ne (fun e => hg (congrArg Prod.snd e))]
  · rw [Function.update_of_ne h]
    unfold blocks perturb
    refine congrArg (blockProd tbl) ?_
    funext g'
    rw [Function.update_of_ne (fun e => h (congrArg Prod.fst e))]

/-! ## The column of J in a direction, as a real-linear map -/

lemma dcoeff_add {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G G' : M2) (ω : ℤ) :
    NoFlipBook.dcoeff z s0 W l0 (G + G') ω = NoFlipBook.dcoeff z s0 W l0 G ω + NoFlipBook.dcoeff z s0 W l0 G' ω := by
  unfold NoFlipBook.dcoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [NoFlipBook.amp_update_add, NoFlipBook.amp_update_add, map_add]
    ring
  · simp

lemma dcoeff_smul {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (c : ℝ) (G : M2) (ω : ℤ) :
    NoFlipBook.dcoeff z s0 W l0 (c • G) ω = (c : ℂ) * NoFlipBook.dcoeff z s0 W l0 G ω := by
  have hc : c • G = (c : ℂ) • G := by
    ext a b
    simp [Complex.real_smul]
  rw [hc]
  unfold NoFlipBook.dcoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [NoFlipBook.amp_update_smul, NoFlipBook.amp_update_smul, map_mul, Complex.conj_ofReal]
    ring
  · simp

lemma realRep_add (L : ℕ) (c d : ℤ → ℂ) (r : Fin (2 * L + 1)) :
    realRep L (fun ω => c ω + d ω) r = realRep L c r + realRep L d r := by
  unfold realRep
  split_ifs <;> simp

lemma realRep_smul (L : ℕ) (a : ℝ) (c : ℤ → ℂ) (r : Fin (2 * L + 1)) :
    realRep L (fun ω => (a : ℂ) * c ω) r = a * realRep L c r := by
  unfold realRep
  split_ifs <;> simp

lemma fr_add (L : ℕ) (l : Fin (L + 1 + 1)) (X Y : M2) : NoFlipJ.fr L l (X + Y) = NoFlipJ.fr L l X + NoFlipJ.fr L l Y := by
  unfold NoFlipJ.fr
  split_ifs <;> simp only [Matrix.add_mul, Matrix.mul_add]

lemma fr_smul (L : ℕ) (l : Fin (L + 1 + 1)) (c : ℝ) (X : M2) : NoFlipJ.fr L l (c • X) = c • NoFlipJ.fr L l X := by
  unfold NoFlipJ.fr
  split_ifs <;> simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Row `r` of the column of `J` for a motion of block `ℓ` in the direction `X`. -/
def Dfun (L : ℕ) (V : Fin (L + 1 + 1) → M2) (ℓ : Fin (L + 1 + 1)) (r : Fin (2 * (L + 1) + 1)) : M2 →ₗ[ℝ] ℝ where
  toFun X := realRep (L + 1) (fun ω => NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) ℓ (NoFlipJ.fr L ℓ X) ω) r
  map_add' X Y := by
    simp only [fr_add, dcoeff_add]
    exact realRep_add (L + 1) _ _ r
  map_smul' c X := by
    simp only [fr_smul, dcoeff_smul, RingHom.id_apply, smul_eq_mul]
    exact realRep_smul (L + 1) c _ r

lemma colDir (L : ℕ) (V : Fin (L + 1 + 1) → M2) (ℓ : Fin (L + 1 + 1)) (X : M2) (r : Fin (2 * (L + 1) + 1)) :
    HasDerivAt (fun s : ℝ => gateCoeffVec (L + 1) 1
        (fun i => Function.update V ℓ ((Real.cos s : ℂ) • V ℓ + (Real.sin s : ℂ) • X) i.1) r)
      (Dfun L V ℓ r X) 0 := by
  have e : ∀ s : ℝ, gateCoeffVec (L + 1) 1
      (fun i => Function.update V ℓ ((Real.cos s : ℂ) • V ℓ + (Real.sin s : ℂ) • X) i.1) r =
      realRep (L + 1) (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0
        (Function.update (PathStructure.reframe L V) ℓ
          ((Real.cos s : ℂ) • PathStructure.reframe L V ℓ + (Real.sin s : ℂ) • NoFlipJ.fr L ℓ X)) ω) r := by
    intro s
    rw [NoFlipJ.coeffVec_link, NoFlipJ.reframe_update', NoFlipJ.fr_lin]
    rfl
  have H := NoFlipJ.realRep_hasDerivAt (L + 1)
    (fun s ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0
        (Function.update (PathStructure.reframe L V) ℓ
          ((Real.cos s : ℂ) • PathStructure.reframe L V ℓ + (Real.sin s : ℂ) • NoFlipJ.fr L ℓ X)) ω)
    (fun ω => NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) ℓ (NoFlipJ.fr L ℓ X) ω)
    (fun ω => NoFlipJ.coeff_cs_hasDerivAt _ _ _ _ _ ω) r
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall e)

/-! ## The columns of the gate-level Jacobian -/

lemma gateJ_stack (L tbl : ℕ) (G : Gates (L + 1) tbl (Fin 2)) (hG : ∀ i, G i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ℓ : Fin (L + 1 + 1)) (g : Fin tbl) :
    ∃ D : M2, D ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ∀ (p : Fin 3) (r : Fin (2 * (L + 1) + 1)),
      gateJ (L + 1) tbl G r (ℓ, g, p) = Dfun L (blocks G) ℓ r (blocks G ℓ * (Complex.I • (Dᴴ * pauli p * D))) := by
  obtain ⟨U, D, hD, hsplit, hW⟩ := blockProd_split_unitary tbl (fun g' => G (ℓ, g')) (fun g' => hG _) g
  refine ⟨D, hD, fun p r => ?_⟩
  have hDD : D * Dᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hD
  have hb : blocks G ℓ = U * G (ℓ, g) * D := hW
  have hblock : ∀ s : ℝ, blockProd tbl (Function.update (fun g' => G (ℓ, g')) g (lieCurve (G (ℓ, g)) (pauli p) s)) =
      (Real.cos s : ℂ) • blocks G ℓ + (Real.sin s : ℂ) • (blocks G ℓ * (Complex.I • (Dᴴ * pauli p * D))) := by
    intro s
    rw [hsplit, NoFlipJ.lieCurve_eq, hb]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dᴴ, hDD, Matrix.one_mul]
  have e : ∀ s : ℝ, gateCoeffVec (L + 1) tbl (perturb G (ℓ, g) (lieCurve (G (ℓ, g)) (pauli p) s)) r =
      gateCoeffVec (L + 1) 1 (fun i => Function.update (blocks G) ℓ ((Real.cos s : ℂ) • blocks G ℓ +
        (Real.sin s : ℂ) • (blocks G ℓ * (Complex.I • (Dᴴ * pauli p * D)))) i.1) r := by
    intro s
    rw [gcv_blocks, blocks_perturb, hblock s]
  unfold gateJ
  apply HasDerivAt.deriv
  exact (colDir L (blocks G) ℓ (blocks G ℓ * (Complex.I • (Dᴴ * pauli p * D))) r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall e)

/-! ## Frame invariance -/

lemma frame_pair (W D : M2) (hD : D ∈ Matrix.unitaryGroup (Fin 2) ℂ) (F F' : M2 →ₗ[ℝ] ℝ) :
    ∑ p, F (W * (Complex.I • (Dᴴ * pauli p * D))) * F' (W * (Complex.I • (Dᴴ * pauli p * D))) =
      ∑ p, F (W * (Complex.I • pauli p)) * F' (W * (Complex.I • pauli p)) := by
  obtain ⟨hherm, htr, horth, hspan⟩ := pauli_basis_props
  let F1 : M2 →ₗ[ℝ] ℝ :=
    { toFun := fun X => F (W * X)
      map_add' := fun X Y => by simp only [Matrix.mul_add, map_add]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, map_smul] }
  let F2 : M2 →ₗ[ℝ] ℝ :=
    { toFun := fun X => F' (W * (Complex.I • X))
      map_add' := fun X Y => by simp only [smul_add, Matrix.mul_add, map_add]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply]
        rw [smul_comm Complex.I c X, Matrix.mul_smul, map_smul] }
  have h := pauli_frame_invariant pauli hherm htr horth hspan F1 D hD
  have h2 := congrArg F2 h
  rw [map_sum, map_sum] at h2
  simp only [map_smul, smul_eq_mul] at h2
  exact h2

/-! ## The Gram matrices -/

/-- **Several gates per block.** For the paper's circuit with `t` unitary gates per block, `J Jᵀ` of the gate-level Jacobian is `t`
times `J Jᵀ` of the Jacobian of the circuit whose gates are the block products. -/
theorem gram_stack (L tbl : ℕ) (G : Gates (L + 1) tbl (Fin 2)) (hG : ∀ i, G i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    gateJ (L + 1) tbl G * (gateJ (L + 1) tbl G)ᵀ =
      (tbl : ℝ) • (gateJ (L + 1) 1 (fun i => blocks G i.1) * (gateJ (L + 1) 1 (fun i => blocks G i.1))ᵀ) := by
  choose D hD hcol using fun ℓ g => gateJ_stack L tbl G hG ℓ g
  have hblk : ∀ (ℓ : Fin (L + 1 + 1)) (p : Fin 3) (r : Fin (2 * (L + 1) + 1)),
      gateJ (L + 1) 1 (fun i => blocks G i.1) r (ℓ, 0, p) = Dfun L (blocks G) ℓ r (blocks G ℓ * (Complex.I • pauli p)) :=
    fun ℓ p r => NoFlipJ.gateJ_eq_dcoeff L (blocks G) (ℓ, 0, p) r
  ext r r'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fin.sum_univ_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [hcol, hblk]
  rw [Finset.sum_congr rfl fun g _ => frame_pair (blocks G ℓ) (D ℓ g) (hD ℓ g) (Dfun L (blocks G) ℓ r)
    (Dfun L (blocks G) ℓ r'), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end MultiGate

#print axioms MultiGate.gram_stack
