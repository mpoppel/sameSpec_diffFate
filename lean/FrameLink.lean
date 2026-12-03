/-
FrameLink.lean — from the paper's circuit (R_X encodings, input |0⟩, readout Z) to the encoding frame of the circuit-level files
(round 2, 20 Nov 2026; written by Claude).

`PathStructure.circRX_eq_circ`: the paper's circuit `circRX (L+1) V` equals `circ id (L+1) (reframe L V)`, the diagonal-encoding
circuit with gates `V_E H`, `H V_l H`, `H V_0` — as matrices, so the input |0⟩ and the readout Z are unchanged. Hence:

  * `reframe_mem`            unitary gates stay unitary;
  * `fRX`, `fRX_eq`          the paper's f(x) = |⟨0|U(x)|0⟩|² − |⟨1|U(x)|0⟩|² is `JensenBranch.fOut` of the reframed circuit;
  * `fRX_fourier`            f(x) = Σ_ω c_ω e^{iωx} with c_ω the path sums `PathStructure.coeff` of the reframed circuit;
  * `noFlipProd_reframe`     Π of the reframed circuit is the paper's Π = ∏_l |⟨+|V_l|+⟩|² (`InitProduct.noFlip ketPlus`);
  * `no_flip_identity_RX`, `extreme_pi_ge_RX`, `total_flip_RX`, `realisations_RX`
                             Proposition 5.2, Corollary 5.3(ii) and Lemma A.17 for the paper's circuit, with f, Π and q_l in the paper's
                             terms; a, b, c_n and the roots are those of the reframed circuit (the paper writes the gates in the
                             encoding eigenbasis for these, Section 5.2).
-/
import Mathlib
import PathStructure
import InitProduct
import InitBridge
import PathExpansion
import TopCoef
import JensenCircuit
import JensenBranch
import LayerStrip
import LayerStripFull

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace FrameLink

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable (L : ℕ) (V : Fin (L + 1 + 1) → M2)

lemma reframe_mem (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∀ l, reframe L V l ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro l
  unfold reframe
  split_ifs
  · exact mul_mem (hV l) InitBridge.Hm_mem_unitary
  · exact mul_mem InitBridge.Hm_mem_unitary (hV l)
  · exact mul_mem (mul_mem InitBridge.Hm_mem_unitary (hV l)) InitBridge.Hm_mem_unitary

/-- The paper's model: `f(x) = |⟨0|U(x)|0⟩|² − |⟨1|U(x)|0⟩|²` for the `R_X` circuit. -/
def fRX (x : ℝ) : ℝ := ‖circRX (L + 1) V x 0 0‖ ^ 2 - ‖circRX (L + 1) V x 1 0‖ ^ 2

theorem fRX_eq (x : ℝ) : fRX L V x = JensenBranch.fOut L (reframe L V) 0 x := by
  unfold fRX JensenBranch.fOut
  rw [JensenCircuit.output_eq, Complex.ofReal_re, circRX_eq_circ]

/-- The Fourier coefficients of the paper's `f` are the path sums of the reframed circuit. -/
theorem fRX_fourier (x : ℝ) :
    ((fRX L V x : ℝ) : ℂ) = ∑ ω ∈ Icc (-(((L + 1 : ℕ) : ℤ))) ((L + 1 : ℕ) : ℤ),
      coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ω *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
  have h := JensenCircuit.output_eq L (reframe L V) 0 x
  rw [fRX_eq]
  unfold JensenBranch.fOut
  rw [h, Complex.ofReal_re, ← h, output_fourier]

/-- `Π` of the reframed circuit is the paper's `Π = ∏_l |⟨+|V_l|+⟩|²`. -/
theorem noFlipProd_reframe :
    noFlipProd L (reframe L V) = ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  unfold noFlipProd
  refine Finset.prod_congr rfl fun l _ => ?_
  have h1 : (l.castSucc.succ : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; have := l.isLt; simp at * <;> omega
  have h2 : (l.castSucc.succ : Fin (L + 1 + 1)) ≠ 0 := Fin.succ_ne_zero _
  simp only [reframe, if_neg h1, if_neg h2, InitBridge.frame_entry_eq_noFlip]

/-- A middle gate of the reframed circuit keeps with amplitude `⟨+|V_l|+⟩`. -/
lemma reframe_middle (l : Fin (L + 1 + 1)) (h0 : 0 < l.val) (h1 : l.val < L + 1) :
    reframe L V l 0 0 = InitProduct.noFlip InitProduct.ketPlus (V l) := by
  have hl0 : l ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hl1 : l ≠ Fin.last (L + 1) := fun h => by rw [h] at h1; simp at h1
  simp only [reframe, if_neg hl1, if_neg hl0, InitBridge.frame_entry_eq_noFlip]

/-- **Proposition 5.2 for the paper's circuit.** -/
theorem no_flip_identity_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA0 : 0 < ‖stateCoeff (reframe L V) 0 0 (L + 1)‖) (hAE : 0 < ‖stateCoeff (reframe L V) 0 0 0‖)
    (hB0 : 0 < ‖stateCoeff (reframe L V) 0 1 (L + 1)‖) (hBE : 0 < ‖stateCoeff (reframe L V) 0 1 0‖) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 =
      ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ)‖ / 2 *
        ((‖stateCoeff (reframe L V) 0 0 0‖ / ‖stateCoeff (reframe L V) 0 0 (L + 1)‖ +
            (‖stateCoeff (reframe L V) 0 0 0‖ / ‖stateCoeff (reframe L V) 0 0 (L + 1)‖)⁻¹) +
         (‖stateCoeff (reframe L V) 0 1 0‖ / ‖stateCoeff (reframe L V) 0 1 (L + 1)‖ +
            (‖stateCoeff (reframe L V) 0 1 0‖ / ‖stateCoeff (reframe L V) 0 1 (L + 1)‖)⁻¹)) := by
  rw [← noFlipProd_reframe]
  exact TopCoef.no_flip_identity_circuit L (reframe L V) (reframe_mem L V hV) 0 hA0 hAE hB0 hBE

/-- **Corollary 5.3(ii) for the paper's circuit**, minimum-phase branch: `Π ≥ exp(L_f/2)`. -/
theorem extreme_pi_ge_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0)
    (ha : ∀ z ∈ (JensenCircuit.aPoly L (reframe L V) 0 0).roots, ‖z‖ ≤ 1)
    (hb : ∀ z ∈ (JensenCircuit.aPoly L (reframe L V) 0 1).roots, ‖z‖ ≤ 1)
    (hf : ∀ x : ℝ, |fRX L V x| < 1) :
    Real.exp ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fRX L V x ^ 2)) / 2) ≤
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  rw [← noFlipProd_reframe]
  simp only [fRX_eq] at hf ⊢
  exact JensenBranch.extreme_pi_ge_circuit L (reframe L V) 0 (reframe_mem L V hV) hc ha hb hf

/-- **Corollary 5.3(ii), total flip, for the paper's circuit**: `Σ_l log 1/(1 − q_l) ≤ −L_f/2`, `q_l = 1 − |⟨+|V_l|+⟩|²`. -/
theorem total_flip_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (reframe L V) ((L + 1 : ℕ) : ℤ) ≠ 0)
    (ha : ∀ z ∈ (JensenCircuit.aPoly L (reframe L V) 0 0).roots, ‖z‖ ≤ 1)
    (hb : ∀ z ∈ (JensenCircuit.aPoly L (reframe L V) 0 1).roots, ‖z‖ ≤ 1)
    (hf : ∀ x : ℝ, |fRX L V x| < 1) :
    ∑ l : Fin L, Real.log (‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2)⁻¹ ≤
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - fRX L V x ^ 2)) / 2) := by
  have h := JensenBranch.total_flip_circuit L (reframe L V) 0 (reframe_mem L V hV) hc ha hb
    (fun x => by rw [← fRX_eq]; exact hf x)
  have e : ∀ l : Fin L, 1 - JensenBranch.flipProb L (reframe L V) l =
      ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
    intro l
    unfold JensenBranch.flipProb
    rw [sub_sub_cancel, reframe_middle L V _ (by simp) (by simp)]
  simp only [e] at h
  simp only [fRX_eq]
  exact h

/-- **Lemma A.17 for the paper's circuit.** -/
theorem realisations_RX (V' : Fin (L + 1 + 1) → M2)
    (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV' : ∀ l, V' l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hk : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → InitProduct.noFlip InitProduct.ketPlus (V l) ≠ 0)
    (hf : ∀ x : ℝ, fRX L V x = fRX L V' x)
    (ha : JensenCircuit.aPoly L (reframe L V) 0 0 ≠ 0) (ha' : JensenCircuit.aPoly L (reframe L V') 0 0 ≠ 0)
    (hb : JensenCircuit.aPoly L (reframe L V) 0 1 ≠ 0) (hb' : JensenCircuit.aPoly L (reframe L V') 0 1 ≠ 0)
    (hra : (JensenCircuit.aPoly L (reframe L V) 0 0).roots = (JensenCircuit.aPoly L (reframe L V') 0 0).roots)
    (hrb : (JensenCircuit.aPoly L (reframe L V) 0 1).roots = (JensenCircuit.aPoly L (reframe L V') 0 1).roots) :
    ∃ u : Fin 2 → ℂ, (∀ i, ‖u i‖ = 1) ∧
      LayerStrip.Related 0 (L + 1) (reframe L V)
        (Function.update (reframe L V') (Fin.last (L + 1)) (diagonal (star u) * reframe L V' (Fin.last (L + 1)))) :=
  LayerStripFull.realisations_of_branch L (reframe L V) (reframe L V') 0 (reframe_mem L V hV) (reframe_mem L V' hV')
    (fun l h0 h1 => by rw [reframe_middle L V l h0 h1]; exact hk l h0 h1)
    (fun x => by rw [← fRX_eq, ← fRX_eq]; exact hf x) ha ha' hb hb' hra hrb

end FrameLink

#print axioms FrameLink.fRX_eq
#print axioms FrameLink.fRX_fourier
#print axioms FrameLink.noFlipProd_reframe
#print axioms FrameLink.no_flip_identity_RX
#print axioms FrameLink.extreme_pi_ge_RX
#print axioms FrameLink.total_flip_RX
#print axioms FrameLink.realisations_RX
