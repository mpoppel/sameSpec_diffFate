/-
AxisGeneric.lean — the hypotheses of Theorem 4.1 hold for almost every gate tuple (Conclusion: "near almost every choice of gates").

Theorem 4.1 (`RigidMain.rigid_fibre`) assumes rank J = 2E+1 and that not both the input state W_0|0⟩ and the readout axis lie on the
encoding axis. Under the cited null-set property of the Haar measure (`HaarNullHyp`, the same hypothesis as Lemma 3.2(ii)):
  * `input_axis_null`   the input state lies on the encoding axis only on a null set: by `RigidUniform.input_iff` this is the zero set
                        of the polynomial |a² − b²|² in the first column (a, b) of W_0, which is 1 at the identity;
  * `rigid_hyp_generic` both hypotheses of Theorem 4.1 hold outside a null set (with `serial_generic_full_rank` for the rank).
-/
import Mathlib
import PhaseLocking
import RigidA11
import RigidUniform

open Matrix

noncomputable section

namespace AxisGeneric

variable (L : ℕ)

/-- Index of the real (`true`) or imaginary (`false`) part of entry `(r, 0)` of the first gate `W_0`. -/
def ix (r : Fin 2) (b : Bool) : (Fin (L + 1) × Fin 1) × Fin 2 × Fin 2 × Bool := ((0, 0), r, 0, b)

/-- `|a² − b²|²` with `a = (W_0)₀₀`, `b = (W_0)₁₀`, as a real polynomial in the real and imaginary parts of the entries. -/
def axisPoly : MvPolynomial ((Fin (L + 1) × Fin 1) × Fin 2 × Fin 2 × Bool) ℝ :=
  (MvPolynomial.X (ix L 0 true) ^ 2 - MvPolynomial.X (ix L 0 false) ^ 2
      - MvPolynomial.X (ix L 1 true) ^ 2 + MvPolynomial.X (ix L 1 false) ^ 2) ^ 2
    + (2 * MvPolynomial.X (ix L 0 true) * MvPolynomial.X (ix L 0 false)
      - 2 * MvPolynomial.X (ix L 1 true) * MvPolynomial.X (ix L 1 false)) ^ 2

lemma axisPoly_eval (G : Gates L 1 (Fin 2)) :
    MvPolynomial.eval (reIm G) (axisPoly L) =
      ((G (0, 0) 0 0 ^ 2 - G (0, 0) 1 0 ^ 2).re) ^ 2 + ((G (0, 0) 0 0 ^ 2 - G (0, 0) 1 0 ^ 2).im) ^ 2 := by
  simp [axisPoly, ix, reIm, sq, Complex.mul_re, Complex.mul_im] <;> ring

lemma input_poly (G : Gates L 1 (Fin 2)) (h : RigidA11.InputOnAxis L G) :
    MvPolynomial.eval (reIm G) (axisPoly L) = 0 := by
  unfold RigidA11.InputOnAxis at h
  rw [RigidUniform.input_iff] at h
  have h0 : (G (0, 0) *ᵥ ![1, 0]) 0 = G (0, 0) 0 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (G (0, 0) *ᵥ ![1, 0]) 1 = G (0, 0) 1 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, h1] at h
  rw [axisPoly_eval, h, sub_self]
  simp

/-- **The input state lies on the encoding axis only on a null set.** -/
theorem input_axis_null (μ : MeasureTheory.Measure ((Fin (L + 1) × Fin 1) → Fin 2 → Fin 2 → ℂ))
    (hμ : HaarNullHyp μ) :
    μ {G | (∀ i, Matrix.of (G i) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      RigidA11.InputOnAxis L (fun i => Matrix.of (G i))} = 0 := by
  have hne : MvPolynomial.eval (reIm (fun _ : Fin (L + 1) × Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ))) (axisPoly L) ≠ 0 := by
    rw [axisPoly_eval]
    norm_num
  refine MeasureTheory.measure_mono_null ?_ (hμ (axisPoly L) ⟨fun _ => 1, fun _ => one_mem _, hne⟩)
  rintro G ⟨hSU, hax⟩
  exact ⟨hSU, input_poly L _ hax⟩

/-- **The hypotheses of Theorem 4.1 hold almost everywhere.** Outside a null set of SU(2) gate tuples, rank J = 2E+1 and not both the
input state and the readout axis lie on the encoding axis. -/
theorem rigid_hyp_generic (hFR : FejerRieszHyp) (hQ : GQSPHyp) (hS : SardHyp)
    (μ : MeasureTheory.Measure ((Fin (L + 1) × Fin 1) → Fin 2 → Fin 2 → ℂ)) (hμ : HaarNullHyp μ) :
    μ {G | (∀ i, Matrix.of (G i) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ¬ ((gateJ L 1 (fun i => Matrix.of (G i))).rank = 2 * L + 1 ∧
        ¬ (RigidA11.InputOnAxis L (fun i => Matrix.of (G i)) ∧
          RigidA11.ReadoutOnAxis L (fun i => Matrix.of (G i))))} = 0 := by
  refine MeasureTheory.measure_mono_null ?_
    (MeasureTheory.measure_union_null (serial_generic_full_rank hFR hQ hS L 1 le_rfl μ hμ) (input_axis_null L μ hμ))
  rintro G ⟨hSU, hbad⟩
  by_cases hr : (gateJ L 1 (fun i => Matrix.of (G i))).rank = 2 * L + 1
  · have hax : RigidA11.InputOnAxis L (fun i => Matrix.of (G i)) ∧
        RigidA11.ReadoutOnAxis L (fun i => Matrix.of (G i)) := by
      by_contra h
      exact hbad ⟨hr, h⟩
    exact Or.inr ⟨hSU, hax.1⟩
  · have hle : (gateJ L 1 (fun i => Matrix.of (G i))).rank ≤ 2 * L + 1 :=
      (Matrix.rank_le_card_height _).trans (by simp)
    exact Or.inl ⟨hSU, lt_of_le_of_ne hle hr⟩

end AxisGeneric

#print axioms AxisGeneric.input_axis_null
#print axioms AxisGeneric.rigid_hyp_generic
