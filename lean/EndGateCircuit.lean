/-
EndGateCircuit.lean — the end-gate form of Proposition 5.2 for the circuit (round 1, 19 Nov 2026; written by Claude).

`EndGate.end_gate_form` takes t_a = u v, t_b = u / v as hypotheses. Here they are proved for the circuit, with
    u = |ψ₁| / |ψ₀|,  ψ = W_0 e_{s0} (the input after the first gate, in the encoding basis),
    v = |W_E[0,1]| / |W_E[0,0]| (the readout row of the last gate),
and the trigonometry is replaced by its algebraic content: for a unit vector (x, y) = (|ψ₀|, |ψ₁|), sin α = 2 x y is the sine of
the angle α of its Bloch vector to the encoding axis (cos α = x² − y², `bloch_sin_cos`). The result:
    |c_E| = ½ Π sin α sin β    with sin α = 2 |ψ₀| |ψ₁|,  sin β = 2 |W_E[0,0]| |W_E[0,1]|.

  * `row_norm_sq`, `offdiag_norm_eq`   rows of a unitary 2 × 2 matrix have norm 1, and |M 1 0| = |M 0 1|;
  * `ta_eq`, `tb_eq`        t_a = u v, t_b = u / v for the circuit;
  * `add_inv_unit`          y/x + x/y = 1/(x y) when x² + y² = 1;
  * `bloch_sin_cos`         (2 x y)² + (x² − y²)² = 1 when x² + y² = 1;
  * `end_gate_circuit`      |c_E| = ½ Π (2 |ψ₀||ψ₁|)(2 |W_E[0,0]||W_E[0,1]|).
-/
import Mathlib
import PathStructure
import PathExpansion
import TopCoef
import EndGate

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace EndGateCircuit

/-- A row of a unitary 2 × 2 matrix has norm 1. -/
lemma row_norm_sq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a : Fin 2) :
    ∑ j, ‖M a j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) a) a
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
  have r := congrArg Complex.re h
  simp [Complex.mul_re] at r
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  linarith

/-- For a unitary 2 × 2 matrix, `‖M 1 0‖ = ‖M 0 1‖`. -/
lemma offdiag_norm_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖M 1 0‖ = ‖M 0 1‖ := by
  have hr := row_norm_sq M hM 0
  have hc := col_norm_sq M hM 0
  simp only [Fin.sum_univ_two] at hr hc
  have a : ‖M 1 0‖ ^ 2 = ‖M 0 1‖ ^ 2 := by linarith
  have := congrArg Real.sqrt a
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- `y/x + x/y = 1/(x y)` on the unit circle. -/
lemma add_inv_unit {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 + y ^ 2 = 1) :
    y / x + (y / x)⁻¹ = 1 / (x * y) := by
  rw [inv_div, div_add_div _ _ hx.ne' hy.ne']
  congr 1
  linear_combination h

/-- `sin α = 2 x y` and `cos α = x² − y²` lie on the unit circle: the Bloch angle of `(x, y)` to the encoding axis. -/
lemma bloch_sin_cos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : (2 * x * y) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 = 1 := by
  have : (2 * x * y) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by ring
  rw [this, h]; norm_num

section circuit

variable (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 : Fin 2)

/-- The middle products on the two labels have the same norm. -/
lemma mid_norm_eq (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖∏ l : Fin L, W l.castSucc.succ 1 1‖ = ‖∏ l : Fin L, W l.castSucc.succ 0 0‖ := by
  rw [norm_prod, norm_prod]
  exact Finset.prod_congr rfl (fun l _ => diag_norm_eq _ (hW _))

/-- `t_a = u v`. -/
theorem ta_eq (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hx : ‖W 0 0 s0‖ ≠ 0) (hp : ‖∏ l : Fin L, W l.castSucc.succ 0 0‖ ≠ 0) (hd : ‖W (Fin.last (L + 1)) 0 0‖ ≠ 0) :
    ‖stateCoeff W s0 0 0‖ / ‖stateCoeff W s0 0 (L + 1)‖ =
      (‖W 0 1 s0‖ / ‖W 0 0 s0‖) * (‖W (Fin.last (L + 1)) 0 1‖ / ‖W (Fin.last (L + 1)) 0 0‖) := by
  rw [stateCoeff_zero, stateCoeff_last, amp_constPath, amp_constPath]
  simp only [norm_mul]
  rw [mid_norm_eq L W hW]
  field_simp
  try ring

/-- `t_b = u / v`. -/
theorem tb_eq (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hx : ‖W 0 0 s0‖ ≠ 0) (hp : ‖∏ l : Fin L, W l.castSucc.succ 0 0‖ ≠ 0) (hd : ‖W (Fin.last (L + 1)) 0 0‖ ≠ 0)
    (ho : ‖W (Fin.last (L + 1)) 0 1‖ ≠ 0) :
    ‖stateCoeff W s0 1 0‖ / ‖stateCoeff W s0 1 (L + 1)‖ =
      (‖W 0 1 s0‖ / ‖W 0 0 s0‖) / (‖W (Fin.last (L + 1)) 0 1‖ / ‖W (Fin.last (L + 1)) 0 0‖) := by
  rw [stateCoeff_zero, stateCoeff_last, amp_constPath, amp_constPath]
  simp only [norm_mul]
  rw [mid_norm_eq L W hW, diag_norm_eq _ (hW (Fin.last (L + 1))), offdiag_norm_eq _ (hW (Fin.last (L + 1)))]
  field_simp
  try ring

/-- **End-gate form for the circuit** (Proposition 5.2): `|c_E| = ½ Π sin α sin β` with `sin α = 2|ψ₀||ψ₁|` (input after the first
gate) and `sin β = 2|W_E[0,0]||W_E[0,1]|` (readout row of the last gate). -/
theorem end_gate_circuit (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hA0 : 0 < ‖stateCoeff W s0 0 (L + 1)‖) (hAE : 0 < ‖stateCoeff W s0 0 0‖)
    (hB0 : 0 < ‖stateCoeff W s0 1 (L + 1)‖) (hBE : 0 < ‖stateCoeff W s0 1 0‖) :
    ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ =
      noFlipProd L W * (2 * ‖W 0 0 s0‖ * ‖W 0 1 s0‖) *
        (2 * ‖W (Fin.last (L + 1)) 0 0‖ * ‖W (Fin.last (L + 1)) 0 1‖) / 2 := by
  have N := TopCoef.no_flip_identity_circuit L W hW s0 hA0 hAE hB0 hBE
  -- nonvanishing factors, read off the extreme coefficients
  have a0 := hA0
  have aE := hAE
  rw [stateCoeff_last, amp_constPath, norm_mul, norm_mul] at a0
  rw [stateCoeff_zero, amp_constPath, norm_mul, norm_mul] at aE
  have hx : ‖W 0 0 s0‖ ≠ 0 := fun h => by rw [h] at a0; simp at a0
  have hp : ‖∏ l : Fin L, W l.castSucc.succ 0 0‖ ≠ 0 := fun h => by rw [h] at a0; simp at a0
  have hd : ‖W (Fin.last (L + 1)) 0 0‖ ≠ 0 := fun h => by rw [h] at a0; simp at a0
  have hy : ‖W 0 1 s0‖ ≠ 0 := fun h => by rw [h] at aE; simp at aE
  have ho : ‖W (Fin.last (L + 1)) 0 1‖ ≠ 0 := fun h => by rw [h] at aE; simp at aE
  have hx' : 0 < ‖W 0 0 s0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hy' : 0 < ‖W 0 1 s0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  have hd' : 0 < ‖W (Fin.last (L + 1)) 0 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  have ho' : 0 < ‖W (Fin.last (L + 1)) 0 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ho)
  have hcol := col_norm_sq _ (hW 0) s0
  have hrow := row_norm_sq _ (hW (Fin.last (L + 1))) 0
  simp only [Fin.sum_univ_two] at hcol hrow
  rw [ta_eq L W s0 hW hx hp hd, tb_eq L W s0 hW hx hp hd ho,
    EndGate.sum_eq_prod (div_pos hy' hx') (div_pos ho' hd'),
    add_inv_unit hx' hy' hcol, add_inv_unit hd' ho' hrow] at N
  rw [N]
  field_simp
  try ring

end circuit

end EndGateCircuit

#print axioms EndGateCircuit.row_norm_sq
#print axioms EndGateCircuit.offdiag_norm_eq
#print axioms EndGateCircuit.add_inv_unit
#print axioms EndGateCircuit.bloch_sin_cos
#print axioms EndGateCircuit.ta_eq
#print axioms EndGateCircuit.tb_eq
#print axioms EndGateCircuit.end_gate_circuit
