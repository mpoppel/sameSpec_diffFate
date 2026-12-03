/-
RigidGauge.lean — the gauge torus G = U(1)^{E+2} of the serial circuit and the invariance of f (round 1, 20 Nov 2026; written by Claude).

Paper (Appendix, Rigidity): W_{k-1} ↦ e^{i s_k X} W_{k-1}, W_k ↦ W_k e^{-i s_k X} (k = 1..E), W_0 ↦ W_0 e^{i t_0 Z}, W_E ↦ e^{i t_E Z} W_E.
Here s : Fin (E+2) → ℝ with s 0 = t_0, s k = s_k (k = 1..E), s (E+1) = t_E, and gate l becomes
    B (l+1) · W_l · (l = 0 ? e^{i t_0 Z} : e^{-i s_l X}),    B k = e^{i s_k X} for k ≤ E, B (E+1) = e^{i t_E Z}.
  * `P`, `serialState_P`   the state as a matrix product applied to |0⟩;
  * `P_gauge`              the product telescopes: P(g·W) = B(E+1) · P(W) · e^{i t_0 Z};
  * `gauge_model`          **f is invariant**: `gateModel L 1 (gauge s W) = gateModel L 1 W`;
  * `gauge_coeff`          hence the coefficient vector is invariant.
-/
import Mathlib
import PhaseLocking
import RigidSmooth

open Matrix

noncomputable section

namespace RigidGauge

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The one-parameter rotations -/

/-- `e^{itX}`. -/
def eX (t : ℝ) : M2 := !![(Real.cos t : ℂ), Complex.I * Real.sin t; Complex.I * Real.sin t, (Real.cos t : ℂ)]

def ez (t : ℝ) : ℂ := (Real.cos t : ℂ) + Complex.I * Real.sin t
def ezb (t : ℝ) : ℂ := (Real.cos t : ℂ) - Complex.I * Real.sin t

/-- `e^{itZ}`. -/
def eZ (t : ℝ) : M2 := !![ez t, 0; 0, ezb t]

lemma hcs (t : ℝ) : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq t

lemma ezb_mul_ez (t : ℝ) : ezb t * ez t = 1 := by
  unfold ez ezb
  linear_combination hcs t - (Real.sin t : ℂ) ^ 2 * Complex.I_sq

lemma conj_ez (t : ℝ) : starRingEnd ℂ (ez t) = ezb t := by
  unfold ez ezb
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma conj_ezb (t : ℝ) : starRingEnd ℂ (ezb t) = ez t := by
  rw [← conj_ez, Complex.conj_conj]

lemma eX_neg_mul (t : ℝ) : eX (-t) * eX t = 1 := by
  have h : Complex.cos (t : ℂ) ^ 2 + Complex.sin (t : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eX, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h - Complex.sin (t : ℂ) ^ 2 * Complex.I_sq

lemma RXm_comm_eX (x t : ℝ) : RXm x * eX t = eX t * RXm x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RXm, eX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma eX_RXm_eX (x t : ℝ) : eX (-t) * RXm x * eX t = RXm x := by
  rw [Matrix.mul_assoc, RXm_comm_eX, ← Matrix.mul_assoc, eX_neg_mul, Matrix.one_mul]

lemma eZ_e0 (t : ℝ) : eZ t *ᵥ ![1, 0] = ez t • ![1, 0] := by
  ext i; fin_cases i <;> simp [eZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma eZ_mulVec (t : ℝ) (u : Fin 2 → ℂ) : eZ t *ᵥ u = ![ez t * u 0, ezb t * u 1] := by
  ext i; fin_cases i <;> simp [eZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma Zm_mulVec (u : Fin 2 → ℂ) : Zm *ᵥ u = ![u 0, -u 1] := by
  ext i; fin_cases i <;> simp [Zm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The readout rotation commutes with the readout. -/
lemma ip_eZ (t : ℝ) (u : Fin 2 → ℂ) : ip (eZ t *ᵥ u) (Zm *ᵥ (eZ t *ᵥ u)) = ip u (Zm *ᵥ u) := by
  rw [Zm_mulVec, Zm_mulVec, eZ_mulVec]
  simp only [ip, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, conj_ez, conj_ezb]
  have h1 := ezb_mul_ez t
  have h2 : ez t * ezb t = 1 := by rw [mul_comm]; exact h1
  linear_combination (starRingEnd ℂ (u 0) * u 0) * h1 - (starRingEnd ℂ (u 1) * u 1) * h2

/-- A unit phase does not change the expectation. -/
lemma ip_smul (a : ℂ) (ha : starRingEnd ℂ a * a = 1) (u : Fin 2 → ℂ) :
    ip (a • u) (Zm *ᵥ (a • u)) = ip u (Zm *ᵥ u) := by
  rw [Matrix.mulVec_smul]
  simp only [ip, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (starRingEnd ℂ (u 0) * (Zm *ᵥ u) 0 + starRingEnd ℂ (u 1) * (Zm *ᵥ u) 1) * ha

/-! ## The state as a product -/

/-- `P = V_L R_X V_{L-1} ⋯ R_X V_0`. -/
def P (x : ℝ) : (L : ℕ) → (Fin (L + 1) → M2) → M2
  | 0, V => V 0
  | L + 1, V => V (Fin.last (L + 1)) * RXm x * P x L (fun i => V (Fin.castSucc i))

theorem serialState_P (x : ℝ) : ∀ (L : ℕ) (V : Fin (L + 1) → M2), serialState L V x = P x L V *ᵥ ![1, 0]
  | 0, V => rfl
  | L + 1, V => by
    simp only [serialState, P, serialState_P x L, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Telescoping.** -/
theorem P_gauge (x : ℝ) (B Binv : ℕ → M2) (C : M2) :
    ∀ (L : ℕ), (∀ k, 1 ≤ k → k ≤ L → Binv k * RXm x * B k = RXm x) → ∀ V : Fin (L + 1) → M2,
      P x L (fun l => B (l.val + 1) * V l * (if l.val = 0 then C else Binv l.val)) = B (L + 1) * P x L V * C
  | 0, _, V => by simp [P]
  | L + 1, h, V => by
    have ih := P_gauge x B Binv C L (fun k h1 h2 => h k h1 (by omega)) (fun i => V (Fin.castSucc i))
    have hk : ∀ Y : M2, Binv (L + 1) * (RXm x * (B (L + 1) * Y)) = RXm x * Y := fun Y => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h (L + 1) (by omega) le_rfl]
    simp only [P, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [Nat.add_one_ne_zero, if_false, Matrix.mul_assoc, hk]

/-! ## The gauge action -/

variable (L : ℕ)

/-- `s` read with natural-number indices. -/
def sN (s : Fin (L + 2) → ℝ) (k : ℕ) : ℝ := if h : k < L + 2 then s ⟨k, h⟩ else 0

/-- Left factors. -/
def Bg (s : Fin (L + 2) → ℝ) (k : ℕ) : M2 := if k ≤ L then eX (sN L s k) else eZ (sN L s (L + 1))

/-- Right factors. -/
def Binvg (s : Fin (L + 2) → ℝ) (k : ℕ) : M2 := eX (-sN L s k)

/-- **The gauge rotation of the gates by `s ∈ ℝ^{E+2}`.** -/
def gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) : Gates L 1 (Fin 2) := fun i =>
  Bg L s (i.1.val + 1) * W i * (if i.1.val = 0 then eZ (sN L s 0) else Binvg L s i.1.val)

lemma gateState_eq (G : Gates L 1 (Fin 2)) (x : ℝ) :
    gateState L 1 G x = P x L (fun l => G (l, 0)) *ᵥ ![1, 0] := by
  unfold gateState
  simp only [RigidSmooth.blockProd_one]
  exact serialState_P x L _

/-- **f is invariant under gauge rotations.** -/
theorem gauge_model (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (x : ℝ) :
    gateModel L 1 (gauge L s W) x = gateModel L 1 W x := by
  have hcomm : ∀ k, 1 ≤ k → k ≤ L → Binvg L s k * RXm x * Bg L s k = RXm x := by
    intro k _ hk
    simp only [Binvg, Bg, hk, if_true]
    exact eX_RXm_eX x _
  have hP := P_gauge x (Bg L s) (Binvg L s) (eZ (sN L s 0)) L hcomm (fun l => W (l, 0))
  have hB : Bg L s (L + 1) = eZ (sN L s (L + 1)) := by simp [Bg]
  unfold gateModel
  rw [gateState_eq, gateState_eq]
  have hg : (fun l : Fin (L + 1) => gauge L s W (l, 0)) =
      fun l => Bg L s (l.val + 1) * W (l, 0) * (if l.val = 0 then eZ (sN L s 0) else Binvg L s l.val) := rfl
  rw [hg, hP, hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eZ_e0, Matrix.mulVec_smul, ip_eZ,
    ip_smul (ez (sN L s 0)) (by rw [conj_ez]; exact ezb_mul_ez _)]

/-- The coefficient vector is invariant. -/
theorem gauge_coeff (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) : gateCoeffVec L 1 (gauge L s W) = gateCoeffVec L 1 W := by
  unfold gateCoeffVec
  rw [show gateModel L 1 (gauge L s W) = gateModel L 1 W from funext (gauge_model L s W)]

end RigidGauge
