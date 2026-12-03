/-
RigidChart.lean — a chart of SU(2) near the identity without the logarithm (round 2, 20 Nov 2026; written by Claude).

    χ(p) = √(1 − |p|²) I + i (p₀ X + p₁ Y + p₂ Z) = [[c + i p₂, p₁ + i p₀], [−p₁ + i p₀, c − i p₂]],   c = √(1 − |p|²),
    p(V) = (Im(V₀₁ + V₁₀)/2, Re(V₀₁ − V₁₀)/2, Im(V₀₀ − V₁₁)/2)   (real-linear in V).
  * `pinv_chi`     p(χ(p)) = p for every p;
  * `chi_mem`      χ(p) ∈ SU(2) for |p|² ≤ 1;
  * `su2_form`     V ∈ SU(2) ⇒ V₁₁ = conj V₀₀, V₀₁ = −conj V₁₀;
  * `chi_pinv`     V ∈ SU(2) with Re V₀₀ > 0 ⇒ χ(p(V)) = V and |p(V)|² < 1;
  * `chi_zero`, `pinv_one`.
The derivative of χ at 0 in direction e_k is i σ_k (σ = X, Y, Z), the derivative of the Lie curve U exp(isσ_k) of `PhaseLocking`;
that is used in the next file.
-/
import Mathlib

open Matrix Complex

noncomputable section

namespace RigidChart

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- `|p|²`. -/
def nsq (p : Fin 3 → ℝ) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

/-- The chart `χ(p) = √(1 − |p|²) I + i p·σ`. -/
def chi (p : Fin 3 → ℝ) : M2 :=
  !![(Real.sqrt (1 - nsq p) : ℂ) + I * (p 2 : ℂ), (p 1 : ℂ) + I * (p 0 : ℂ);
     -(p 1 : ℂ) + I * (p 0 : ℂ), (Real.sqrt (1 - nsq p) : ℂ) - I * (p 2 : ℂ)]

/-- Its inverse, real-linear in the matrix. -/
def pinv (V : M2) : Fin 3 → ℝ :=
  ![(V 0 1 + V 1 0).im / 2, (V 0 1 - V 1 0).re / 2, (V 0 0 - V 1 1).im / 2]

theorem pinv_chi (p : Fin 3 → ℝ) : pinv (chi p) = p := by
  funext k
  fin_cases k <;> simp [pinv, chi]

theorem chi_zero : chi 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chi, nsq]

theorem pinv_one : pinv (1 : M2) = 0 := by
  funext k
  fin_cases k <;> simp [pinv]

theorem chi_mem (p : Fin 3 → ℝ) (hp : nsq p ≤ 1) : chi p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hc : Real.sqrt (1 - nsq p) ^ 2 = 1 - nsq p := Real.sq_sqrt (by linarith)
  have hc' : Real.sqrt (1 - nsq p) * Real.sqrt (1 - nsq p) = 1 - nsq p := Real.mul_self_sqrt (by linarith)
  unfold nsq at hc hc'
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [chi, nsq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith [hc, hc']
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [chi, nsq] <;> nlinarith [hc, hc']

/-- The SU(2) form of a special unitary 2×2 matrix. -/
theorem su2_form {V : M2} (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    V 1 1 = starRingEnd ℂ (V 0 0) ∧ V 0 1 = -starRingEnd ℂ (V 1 0) := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hV
  have h1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : V * adjugate V = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have h4 : star V * V = 1 := mul_eq_one_comm.mp h1
  have h3 : star V = adjugate V := by
    calc star V = star V * (V * adjugate V) := by rw [h2, Matrix.mul_one]
      _ = adjugate V := by rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at h3
  have a := congrArg (fun M : M2 => M 0 0) h3
  have b := congrArg (fun M : M2 => M 1 0) h3
  simp [Matrix.star_apply] at a b
  have b' := congrArg (starRingEnd ℂ) b
  exact ⟨by simpa using a.symm, by simpa using b'⟩

/-- Near the identity the chart is onto: `χ(p(V)) = V`. -/
theorem chi_pinv {V : M2} (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hpos : 0 < (V 0 0).re) :
    chi (pinv V) = V ∧ nsq (pinv V) < 1 := by
  obtain ⟨h11, h01⟩ := su2_form hV
  have hnorm : (V 0 0).re ^ 2 + (V 0 0).im ^ 2 + (V 1 0).re ^ 2 + (V 1 0).im ^ 2 = 1 := by
    have h4 : star V * V = 1 :=
      mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hV).1)
    have h := congrArg (fun M : M2 => (M 0 0).re) h4
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
    nlinarith [h]
  have hp : pinv V = ![(V 1 0).im, -(V 1 0).re, (V 0 0).im] := by
    funext k
    fin_cases k <;> simp [pinv, h11, h01]; ring
  have hn : nsq (pinv V) = 1 - (V 0 0).re ^ 2 := by
    rw [hp]
    simp [nsq]
    nlinarith [hnorm]
  have hs : Real.sqrt (1 - nsq (pinv V)) = (V 0 0).re := by
    rw [hn, sub_sub_cancel, Real.sqrt_sq hpos.le]
  refine ⟨?_, by rw [hn]; nlinarith⟩
  unfold chi
  rw [hs, hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h01, Complex.ext_iff]

end RigidChart
