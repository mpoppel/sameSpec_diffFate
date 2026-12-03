/-
EndGate.lean — the end-gate form of the no-flip identity (paper: Section 5.2, "End-gate form"; Appendix A.7).
Written by Claude (19 Nov 2026) without a compiler; iteration 1. Self-contained: imports only Mathlib.

Paper statement: with α, β the angles of the input state and of the readout axis to the encoding axis,
  t_a + 1/t_a + t_b + 1/t_b = 4 / (sin α sin β),   hence (with the no-flip identity Π = γ (t_a + 1/t_a + t_b + 1/t_b), γ = |c_E|/2)
  |c_E| = ½ Π sin α sin β.

Formalised here (algebra and trigonometry):
  * `sum_eq_prod`        (uv + 1/(uv)) + (u/v + v/u) = (u + 1/u)(v + 1/v)            for u, v > 0;
  * `tan_half_add_inv`   tan(α/2) + 1/tan(α/2) = 2 / sin α                              for 0 < α < π;
  * `end_gate_sum`       t_a = u v, t_b = u / v with u + 1/u = 2/sin α, v + 1/v = 2/sin β  ⟹  t_a + 1/t_a + t_b + 1/t_b = 4/(sin α sin β);
  * `end_gate_form`      with `QSPBranch.no_flip_identity`'s conclusion as hypothesis: 2γ = ½ Π sin α sin β.

Hypothesis taken from the path expansion (by hand, as in `QSPBranch`): t_a t_b = u², t_a / t_b = v², i.e. t_a = u v, t_b = u / v, where
u = tan(α/2) or its inverse and v = tan(β/2) or its inverse (u + 1/u is the same for both choices).
-/
import Mathlib

open Real

noncomputable section

namespace EndGate

/-- `(uv + 1/(uv)) + (u/v + v/u) = (u + 1/u)(v + 1/v)`. -/
theorem sum_eq_prod {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u * v + (u * v)⁻¹) + (u / v + (u / v)⁻¹) = (u + u⁻¹) * (v + v⁻¹) := by
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := hv.ne'
  field_simp
  ring

/-- `tan(α/2) + 1/tan(α/2) = 2 / sin α` for `0 < α < π`. -/
theorem tan_half_add_inv {α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    tan (α / 2) + (tan (α / 2))⁻¹ = 2 / sin α := by
  have hs : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hpy : sin (α / 2) ^ 2 + cos (α / 2) ^ 2 = 1 := sin_sq_add_cos_sq (α / 2)
  rw [tan_eq_sin_div_cos, inv_div, hsin]
  field_simp
  nlinarith [hpy]

/-- The sum of the four ratios in terms of the end-gate angles. -/
theorem end_gate_sum {α β u v ta tb : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hα : u + u⁻¹ = 2 / sin α) (hβ : v + v⁻¹ = 2 / sin β)
    (hta : ta = u * v) (htb : tb = u / v) :
    (ta + ta⁻¹) + (tb + tb⁻¹) = 4 / (sin α * sin β) := by
  rw [hta, htb, sum_eq_prod hu hv, hα, hβ]
  rw [div_mul_div_comm]
  norm_num

/-- **End-gate form.** If `Π = γ ((t_a + 1/t_a) + (t_b + 1/t_b))` (`QSPBranch.no_flip_identity`), with `t_a`, `t_b` as above and
`0 < α, β < π`, then `2γ = ½ Π sin α sin β`, i.e. `|c_E| = ½ Π sin α sin β`. -/
theorem end_gate_form {α β u v ta tb γ Pm : ℝ} (hα0 : 0 < α) (hα1 : α < π) (hβ0 : 0 < β) (hβ1 : β < π)
    (hu : 0 < u) (hv : 0 < v) (hαu : u + u⁻¹ = 2 / sin α) (hβv : v + v⁻¹ = 2 / sin β)
    (hta : ta = u * v) (htb : tb = u / v)
    (hPi : Pm = γ * ((ta + ta⁻¹) + (tb + tb⁻¹))) :
    2 * γ = Pm * sin α * sin β / 2 := by
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 hα1
  have hsb : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 hβ1
  rw [hPi, end_gate_sum hu hv hαu hβv hta htb]
  field_simp
  ring

/-- The same with `u = tan(α/2)`, `v = tan(β/2)`. -/
theorem end_gate_form_tan {α β ta tb γ Pm : ℝ} (hα0 : 0 < α) (hα1 : α < π) (hβ0 : 0 < β) (hβ1 : β < π)
    (hta : ta = tan (α / 2) * tan (β / 2)) (htb : tb = tan (α / 2) / tan (β / 2))
    (hPi : Pm = γ * ((ta + ta⁻¹) + (tb + tb⁻¹))) :
    2 * γ = Pm * sin α * sin β / 2 := by
  have hu : 0 < tan (α / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hv : 0 < tan (β / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  exact end_gate_form hα0 hα1 hβ0 hβ1 hu hv (tan_half_add_inv hα0 hα1) (tan_half_add_inv hβ0 hβ1) hta htb hPi

end EndGate

#print axioms EndGate.sum_eq_prod
#print axioms EndGate.tan_half_add_inv
#print axioms EndGate.end_gate_sum
#print axioms EndGate.end_gate_form
#print axioms EndGate.end_gate_form_tan
