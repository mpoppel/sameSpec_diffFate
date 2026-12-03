/-
AncillaCount.lean — the count of Section 4 for the two-qubit (ancilla) control (round 1, 23 Nov 2026; written by Claude).

Paper (Section 4): "For the ancilla control the count differs: its fibres have dimension 13E+14, its symmetries at most 7E+16, so at
least 6E−2 directions change the gates without changing the function." Here E = L encodings, one SU(4) gate per block, J =
`ancillaJ L 1 G` (2E+1 rows, 15(E+1) Lie-algebra coordinates).

  * `finrank_ker_ge`, `finrank_ker_full`  the directions that leave every coefficient unchanged to first order (ker J) have
                                          dimension ≥ 15(E+1) − (2E+1) = 13E+14, with equality at full rank;
  * `coordL`                              Lie-algebra coordinates of a generator Y: Re tr(P Y)/4 for each Pauli word P (the tangent
                                          of U e^{isY} is U·iY = Σ_P coordL Y P · U·iP, `PhaseLocking.lieCurve`);
  * `gaugeL k`, `stabL`, `readL`          the tangent vectors of the one-parameter symmetries at the gates G: a gauge rotation e^{isA}
                                          (A in the commutant of the encoding) on the left of gate k and e^{−isA} on the right of
                                          gate k+1, coordinates (W_kᴴ A W_k, −A); the input rotation W_0 e^{isB} (B stabilises |00⟩);
                                          the readout rotation e^{isC} W_E (C commutes with the readout), coordinates W_Eᴴ C W_E;
  * `Sym`, `finrank_Sym`                  the span of all of them has dimension ≤ 7E + 9 + 7 = 7E+16 (`AncillaSym`);
  * `ancilla_count`                       **Section 4:** dim ker J ≥ 13E+14 (= at full rank), dim Sym ≤ 7E+16, and at least 6E−2
                                          dimensions of ker J lie outside the symmetry directions:
                                          dim (ker J ∩ Sym) + (6E − 2) ≤ dim ker J.
The count does not use that the symmetry directions lie in ker J (they do, since the symmetries leave f unchanged).
-/
import Mathlib
import PhaseLocking
import AncillaSym

open Matrix Module AncillaSym

noncomputable section

namespace AncillaCount

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ## Lie-algebra coordinates -/

/-- Coordinates of a generator in the Pauli words: `Re tr(P Y) / 4`. -/
def coordL : M4 →ₗ[ℝ] (PWord → ℝ) where
  toFun Y := fun p => ((pauliWord p * Y).trace).re / 4
  map_add' Y Z := by
    funext p
    simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Pi.add_apply, add_div]
  map_smul' c Y := by
    funext p
    simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_div_assoc]

/-- `Y ↦ Uᴴ Y U`. -/
def conjL (U : M4) : M4 →ₗ[ℝ] M4 where
  toFun Y := Uᴴ * Y * U
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

variable (L : ℕ)

/-- Put a coordinate vector at gate `ℓ`. -/
def place (ℓ : Fin (L + 1)) : (PWord → ℝ) →ₗ[ℝ] (AIdx L 1 → ℝ) where
  toFun v := fun j => if j.1 = ℓ then v j.2.2 else 0
  map_add' v w := by
    funext j
    by_cases h : j.1 = ℓ <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j.1 = ℓ <;> simp [h]

variable (G : Gates L 1 (Fin 2 × Fin 2))

/-- Tangent of the gauge rotation in slot `k` (between gates `k` and `k+1`): `e^{isA}` left of gate `k`, `e^{−isA}` right of
gate `k + 1`. -/
def gaugeL (k : Fin L) : M4 →ₗ[ℝ] (AIdx L 1 → ℝ) :=
  (place L k.castSucc).comp (coordL.comp (conjL (G (k.castSucc, 0)))) - (place L k.succ).comp coordL

/-- Tangent of the input rotation `W_0 e^{isB}`. -/
def stabL : M4 →ₗ[ℝ] (AIdx L 1 → ℝ) := (place L 0).comp coordL

/-- Tangent of the readout rotation `e^{isC} W_E`. -/
def readL : M4 →ₗ[ℝ] (AIdx L 1 → ℝ) :=
  (place L (Fin.last L)).comp (coordL.comp (conjL (G (Fin.last L, 0))))

/-- The symmetry directions at the gates `G`. -/
def Sym : Submodule ℝ (AIdx L 1 → ℝ) :=
  (⨆ k : Fin L, encComm.map (gaugeL L G k)) ⊔ stab.map (stabL L) ⊔ readComm.map (readL L G)

theorem finrank_gauge : finrank ℝ ↥(⨆ k : Fin L, encComm.map (gaugeL L G k)) ≤ 7 * L := by
  set f : Fin L × {p : PWord // encGood p} → (AIdx L 1 → ℝ) := fun kw => gaugeL L G kw.1 (pauliWord kw.2.1) with hf
  have hle : (⨆ k : Fin L, encComm.map (gaugeL L G k)) ≤ Submodule.span ℝ (Set.range f) := by
    refine iSup_le fun k => ?_
    calc encComm.map (gaugeL L G k)
        ≤ (Submodule.span ℝ (Set.range (fun w : {p : PWord // encGood p} => pauliWord w.1))).map (gaugeL L G k) :=
          Submodule.map_mono encComm_le_span
      _ = Submodule.span ℝ (gaugeL L G k '' Set.range (fun w : {p : PWord // encGood p} => pauliWord w.1)) :=
          Submodule.map_span _ _
      _ ≤ Submodule.span ℝ (Set.range f) := by
          apply Submodule.span_mono
          rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨(k, w), rfl⟩
  calc finrank ℝ ↥(⨆ k : Fin L, encComm.map (gaugeL L G k)) ≤ finrank ℝ ↥(Submodule.span ℝ (Set.range f)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin L × {p : PWord // encGood p}) := finrank_range_le_card _
    _ = 7 * L := by rw [Fintype.card_prod, Fintype.card_fin, card_enc, mul_comm]

/-- **The symmetry directions span at most `7E + 16` dimensions.** -/
theorem finrank_Sym : finrank ℝ (Sym L G) ≤ 7 * L + 16 := by
  unfold Sym
  have h1 := Submodule.finrank_add_le_finrank_add_finrank
    ((⨆ k : Fin L, encComm.map (gaugeL L G k)) ⊔ stab.map (stabL L)) (readComm.map (readL L G))
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (⨆ k : Fin L, encComm.map (gaugeL L G k)) (stab.map (stabL L))
  have h3 := finrank_gauge L G
  have h4 : finrank ℝ ↥(stab.map (stabL L)) ≤ 9 := (Submodule.finrank_map_le _ _).trans finrank_stab
  have h5 : finrank ℝ ↥(readComm.map (readL L G)) ≤ 7 := (Submodule.finrank_map_le _ _).trans finrank_readComm
  omega

/-! ## The kernel of J -/

/-- First-order directions that leave every Fourier coefficient unchanged. -/
def kerJ : Submodule ℝ (AIdx L 1 → ℝ) := LinearMap.ker (ancillaJ L 1 G).mulVecLin

lemma card_AIdx : Fintype.card (AIdx L 1) = 15 * (L + 1) := by
  simp only [AIdx, Fintype.card_prod, Fintype.card_fin, card_PWord]
  ring

lemma rank_add_ker : (ancillaJ L 1 G).rank + finrank ℝ (kerJ L G) = 15 * (L + 1) := by
  unfold kerJ Matrix.rank
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card, card_AIdx]

lemma rank_le : (ancillaJ L 1 G).rank ≤ 2 * L + 1 := by
  have := Matrix.rank_le_card_height (ancillaJ L 1 G)
  simpa using this

theorem finrank_ker_ge : 13 * L + 14 ≤ finrank ℝ (kerJ L G) := by
  have := rank_add_ker L G
  have := rank_le L G
  omega

theorem finrank_ker_full (h : (ancillaJ L 1 G).rank = 2 * L + 1) : finrank ℝ (kerJ L G) = 13 * L + 14 := by
  have := rank_add_ker L G
  omega

/-- **Section 4, ancilla count.** The fibre directions (ker J) have dimension at least `13E+14`, exactly `13E+14` at full rank;
the symmetry directions span at most `7E+16`; so at least `6E−2` dimensions of fibre directions are not symmetries. -/
theorem ancilla_count :
    13 * L + 14 ≤ finrank ℝ (kerJ L G) ∧
    ((ancillaJ L 1 G).rank = 2 * L + 1 → finrank ℝ (kerJ L G) = 13 * L + 14) ∧
    finrank ℝ (Sym L G) ≤ 7 * L + 16 ∧
    finrank ℝ ↥(kerJ L G ⊓ Sym L G) + (6 * L - 2) ≤ finrank ℝ (kerJ L G) := by
  have h1 := finrank_ker_ge L G
  have h2 := finrank_Sym L G
  have h3 : finrank ℝ ↥(kerJ L G ⊓ Sym L G) ≤ finrank ℝ (Sym L G) := Submodule.finrank_mono inf_le_right
  have h4 : finrank ℝ ↥(kerJ L G ⊓ Sym L G) ≤ finrank ℝ (kerJ L G) := Submodule.finrank_mono inf_le_left
  refine ⟨h1, finrank_ker_full L G, h2, ?_⟩
  omega

end AncillaCount

#print axioms AncillaCount.finrank_Sym
#print axioms AncillaCount.finrank_ker_ge
#print axioms AncillaCount.finrank_ker_full
#print axioms AncillaCount.ancilla_count
