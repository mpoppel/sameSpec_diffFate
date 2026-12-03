/-
BranchFacts.lean — three facts of Section 5.2 for the paper's circuit (round 88, 24 Nov 2026; written by Claude).

  * `prod_middle`        reindexing of the middle gates;
  * `end_gate_uncond`    **|c_E| = ½ Π sin α sin β for every circuit with unitary gates** (no condition c_E ≠ 0), with
                         sin α = 2|ψ_0||ψ_1| for the input column of the first gate and sin β = 2|M_00||M_01| for the readout row of
                         the last gate, both in the encoding frame (the paper's circuit enters through the reframed gates of
                         `PathStructure.circRX_eq_circ`);
  * `sign_form_a`, `sign_form_b`  **log t_a = Σ_j ε_j λ^a_j** (and for b) for the circuit, on the branch with root choice ε
                         (t_a = |a_E|/|a_0|, λ_j = log 1/|r_j| for the inner root r_j of each pair);
  * `branch_gram`        **each branch carries its own conditioning**: two circuits with gates in SU(2), the same f ≢ ±1, the
                         same roots of a and of b, and q_l < 1 at the middle gates of the first, have the same JJᵀ.
-/
import Mathlib
import PhaseLocking
import PathStructure
import PathExpansion
import InitBridge
import JensenCircuit
import Cor54
import FrameLink
import SinglePath
import StripSU
import RigidCov

open Finset PathStructure PathExpansion JensenCircuit

noncomputable section

namespace BranchFacts

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Reindexing the middle gates -/

lemma prod_middle (L : ℕ) (g : Fin (L + 1 + 1) → ℝ) :
    ∏ l ∈ InitBridge.middle L, g l = ∏ l : Fin L, g l.castSucc.succ := by
  have hinj : Set.InjOn (fun l : Fin L => (l.castSucc.succ : Fin (L + 1 + 1))) ↑(Finset.univ : Finset (Fin L)) := by
    intro a _ b _ h
    simpa using h
  have himg : InitBridge.middle L = Finset.univ.image (fun l : Fin L => (l.castSucc.succ : Fin (L + 1 + 1))) := by
    ext x
    simp only [InitBridge.middle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h0, h1⟩
      have hx := x.isLt
      have hx0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hx1 : x.val ≠ L + 1 := fun h => h1 (Fin.ext (by simp [h]))
      refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      simp
      omega
    · rintro ⟨l, rfl⟩
      refine ⟨Fin.succ_ne_zero _, fun h => ?_⟩
      have e := congrArg Fin.val h
      simp at e
      have := l.isLt
      omega
  rw [himg, Finset.prod_image hinj]

/-! ## The end-gate form without c_E ≠ 0 -/

/-- **`|c_E| = ½ Π sin α sin β`** for the paper's circuit with unitary gates, without any condition on `c_E`. -/
theorem end_gate_uncond (L : ℕ) (V : Fin (L + 1 + 1) → M2) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ((L + 1 : ℕ) : ℤ)‖ =
      noFlipProd L (PathStructure.reframe L V) *
        (2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) *
        (2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) / 2 := by
  have hWu := FrameLink.reframe_mem L V hV
  rw [SinglePath.top_split, norm_mul, norm_mul, norm_prod]
  have hmid : ∀ l ∈ InitBridge.middle L,
      ‖PathStructure.phiS (L + 1) ![1, -1] l (PathStructure.reframe L V l)‖ =
        ‖InitProduct.noFlip InitProduct.ketPlus (V l)‖ ^ 2 :=
    fun l hl => SinglePath.middle_factor_norm L _ V l hl (hV l)
  rw [Finset.prod_congr rfl hmid, prod_middle, ← FrameLink.noFlipProd_reframe L V]
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  set M0 := PathStructure.reframe L V 0 with hM0
  set M := PathStructure.reframe L V (Fin.last (L + 1)) with hM
  have hc0 : ‖(starRingEnd ℂ) (M0 0 0)‖ = ‖M0 0 0‖ := by simp
  have hcM : ‖(starRingEnd ℂ) (M 0 0)‖ = ‖M 0 0‖ := by simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hφ0 : ‖PathStructure.phiS (L + 1) ![1, -1] 0 M0‖ = ‖M0 0 0‖ * ‖M0 1 0‖ := by
    unfold PathStructure.phiS
    rw [if_neg h0L, if_pos rfl, norm_mul, hc0]
  have horth : (starRingEnd ℂ) (M 0 0) * M 0 1 + (starRingEnd ℂ) (M 1 0) * M 1 1 = 0 := by
    have h : (star M * M) 0 1 = 0 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp (hWu (Fin.last (L + 1)))]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply] at h
    exact h
  have hφE : ‖PathStructure.phiS (L + 1) ![1, -1] (Fin.last (L + 1)) M‖ = 2 * ‖M 0 0‖ * ‖M 0 1‖ := by
    unfold PathStructure.phiS
    rw [if_pos rfl, Fin.sum_univ_two]
    have e : (![1, -1] : Fin 2 → ℂ) 0 * (starRingEnd ℂ) (M 0 0) * M 0 1 +
        (![1, -1] : Fin 2 → ℂ) 1 * (starRingEnd ℂ) (M 1 0) * M 1 1 = 2 * ((starRingEnd ℂ) (M 0 0) * M 0 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -horth
    rw [e, norm_mul, norm_mul, hcM, h2]
    ring
  rw [hφ0, hφE]
  ring

/-! ## The sign form of log t_a -/

section signs

variable (L : ℕ) (W : Fin (L + 1 + 1) → M2)

/-- **`log t_a = Σ_j ε_j λ^a_j`** on the branch with root choice `εa` (encoding frame). -/
theorem sign_form_a (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : Cor54.cE L W ≠ 0) (ζa : Fin (L + 1) → ℂ)
    (h0a : ∀ j, ζa j ≠ 0) (εa : Fin (L + 1) → Bool)
    (hra : (aPoly L W 0 0).roots = (List.ofFn (fun j => Cor54.pick (εa j) (ζa j)) : Multiset ℂ)) :
    Real.log (‖stateCoeff W 0 0 0‖ / ‖stateCoeff W 0 0 (L + 1)‖) = Cor54.sgnSum (fun j => Cor54.lam (ζa j)) εa := by
  obtain ⟨h1, -, -, -⟩ := Cor54.four_ne L W hW hc
  rw [Cor54.ratio_eq L W 0 h1 hra, Cor54.prod_pick ζa εa (fun j => Cor54.pick_ne _ (h0a j)), ← Real.exp_neg, neg_neg,
    Real.log_exp]

/-- **`log t_b = Σ_j ε_j λ^b_j`** on the branch with root choice `εb` (encoding frame). -/
theorem sign_form_b (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : Cor54.cE L W ≠ 0) (ζb : Fin (L + 1) → ℂ)
    (h0b : ∀ j, ζb j ≠ 0) (εb : Fin (L + 1) → Bool)
    (hrb : (aPoly L W 0 1).roots = (List.ofFn (fun j => Cor54.pick (εb j) (ζb j)) : Multiset ℂ)) :
    Real.log (‖stateCoeff W 0 1 0‖ / ‖stateCoeff W 0 1 (L + 1)‖) = Cor54.sgnSum (fun j => Cor54.lam (ζb j)) εb := by
  obtain ⟨-, -, h3, -⟩ := Cor54.four_ne L W hW hc
  rw [Cor54.ratio_eq L W 1 h3 hrb, Cor54.prod_pick ζb εb (fun j => Cor54.pick_ne _ (h0b j)), ← Real.exp_neg, neg_neg,
    Real.log_exp]

end signs

/-! ## Each branch carries its own conditioning -/

/-- **Same function, same roots of `a` and `b`, gates in SU(2), no middle full flip in the first circuit: the same `JJᵀ`.** -/
theorem branch_gram (L : ℕ) (V V' : Fin (L + 1 + 1) → M2)
    (hV : ∀ l, V l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hV' : ∀ l, V' l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hk : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → InitProduct.noFlip InitProduct.ketPlus (V l) ≠ 0)
    (hf : ∀ x : ℝ, FrameLink.fRX L V x = FrameLink.fRX L V' x)
    (hm : ∃ x, FrameLink.fRX L V x ≠ -1) (hp : ∃ x, FrameLink.fRX L V x ≠ 1)
    (hra : (aPoly L (PathStructure.reframe L V) 0 0).roots = (aPoly L (PathStructure.reframe L V') 0 0).roots)
    (hrb : (aPoly L (PathStructure.reframe L V) 0 1).roots = (aPoly L (PathStructure.reframe L V') 0 1).roots) :
    gateJ (L + 1) 1 (fun i => V' i.1) * Matrix.transpose (gateJ (L + 1) 1 (fun i => V' i.1)) =
      gateJ (L + 1) 1 (fun i => V i.1) * Matrix.transpose (gateJ (L + 1) 1 (fun i => V i.1)) := by
  obtain ⟨s, hs⟩ := StripSU.realisations_SU L V V' hV hV' hk hf hm hp hra hrb
  rw [← hs]
  exact RigidCov.cov_gram (L + 1) s _

end BranchFacts

#print axioms BranchFacts.prod_middle
#print axioms BranchFacts.end_gate_uncond
#print axioms BranchFacts.sign_form_a
#print axioms BranchFacts.sign_form_b
#print axioms BranchFacts.branch_gram
