/-
BridgeData.lean — Lemma A.1 (from J to data), the parts that were by hand (round 1, 23 Nov 2026; written by Claude).

`PhaseLocking.dataJac_eq_design_mul` proves J_data = BJ for any family of outputs that are trigonometric polynomials with a coefficient
Jacobian J; `grid_singular_bounds` proves the bounds [√n, √(2n)] on the grid. Here:

  * `data_jac_circuit`   **J_data = BJ for the circuit**: the derivative of the output at input x_i along the Lie coordinate j of the
                         gates is (B J)_{ij}, with J = `gateJ` (Definition 3.2), at any inputs x;
  * `Qm`, `Q_orth`       on the 2E+1 equispaced points, B D⁻¹/√n is orthogonal (QᵀQ = QQᵀ = 1), D = diag(1, √2, …, √2) (`PrivatePull.Dw`);
  * `data_eq_orth`       B J = √n · Q (D J): J_data is √n times an orthogonal transform of ∂c/∂θ = DJ;
  * `sigma_orth`, `sigma_smul`  σ_max and σ_min (as extremes of ‖Mᵀy‖ over unit y, `sigmaMax`, `sigmaMin`) are unchanged by an
                         orthogonal factor on the left and scale with a nonnegative factor;
  * `bridge_grid`        **Lemma A.1, grid part**: QᵀQ = QQᵀ = 1, BJ = √n Q(DJ), and σ_min(BJ) = √n σ_min(DJ), σ_max(BJ) = √n σ_max(DJ).
-/
import Mathlib
import PhaseLocking
import PrivatePull

open Matrix
open scoped Pointwise

noncomputable section

namespace BridgeData

/-! ## J_data = BJ for the circuit -/

/-- **`J_data = BJ` for the circuit.** -/
theorem data_jac_circuit (L tbl : ℕ) (G : Gates L tbl (Fin 2)) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : SIdx L tbl) :
    HasDerivAt (fun s => gateModel L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauli j.2.2) s)) (x i))
      ((designMatrix L x * gateJ L tbl G) i j) 0 :=
  dataJac_eq_design_mul L
    (fun (j : SIdx L tbl) s y => gateModel L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauli j.2.2) s)) y)
    (fun (j : SIdx L tbl) s => gateCoeffVec L tbl (perturb G (j.1, j.2.1) (lieCurve (G (j.1, j.2.1)) (pauli j.2.2) s)))
    (fun _ _ y => gate_model_eq_design L tbl _ y)
    (gateJ L tbl G) (fun j r => gateCoeffVec_hasDerivAt L tbl G j r) x i j

/-! ## Orthogonality of B D⁻¹ / √n on the grid -/

variable (L : ℕ) (x₀ : ℝ)

/-- `Q = B D⁻¹ / √n`. -/
def Qm : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ :=
  (Real.sqrt (2 * L + 1))⁻¹ • (PrivatePull.Bm L x₀ * diagonal (fun r => (PrivatePull.Dw L r)⁻¹))

lemma inv_sqrt_two_sq' : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma n_pos : (0 : ℝ) < 2 * L + 1 := by positivity

lemma key_diag :
    diagonal (fun r => (PrivatePull.Dw L r)⁻¹) * ((PrivatePull.Bm L x₀)ᵀ * PrivatePull.Bm L x₀) *
        diagonal (fun r => (PrivatePull.Dw L r)⁻¹) = diagonal (fun _ => (2 * L + 1 : ℝ)) := by
  rw [PrivatePull.Bm_gram, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  unfold PrivatePull.Dw PrivatePull.Lam
  split_ifs
  · simp
  · linear_combination (2 * (2 * L + 1 : ℝ)) * inv_sqrt_two_sq'

/-- **`QᵀQ = 1`.** -/
theorem Q_orth : (Qm L x₀)ᵀ * Qm L x₀ = 1 := by
  calc (Qm L x₀)ᵀ * Qm L x₀ = ((Real.sqrt (2 * L + 1))⁻¹ * (Real.sqrt (2 * L + 1))⁻¹) •
        (diagonal (fun r => (PrivatePull.Dw L r)⁻¹) * ((PrivatePull.Bm L x₀)ᵀ * PrivatePull.Bm L x₀) *
          diagonal (fun r => (PrivatePull.Dw L r)⁻¹)) := by
        unfold Qm
        rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = 1 := by
        rw [key_diag, ← mul_inv, Real.mul_self_sqrt (n_pos L).le]
        ext i j
        rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · rw [smul_eq_mul, inv_mul_cancel₀ (n_pos L).ne']
        · simp

/-- **`QQᵀ = 1`.** -/
theorem Q_orth' : Qm L x₀ * (Qm L x₀)ᵀ = 1 := mul_eq_one_comm.mp (Q_orth L x₀)

lemma Dw_ne (r : Fin (2 * L + 1)) : PrivatePull.Dw L r ≠ 0 := by
  unfold PrivatePull.Dw
  split_ifs
  · exact one_ne_zero
  · exact (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- **`BJ = √n · Q (DJ)`.** -/
theorem data_eq_orth {ι : Type*} [Fintype ι] (J : Matrix (Fin (2 * L + 1)) ι ℝ) :
    designMatrix L (eqGrid L x₀) * J =
      Real.sqrt (2 * L + 1) • (Qm L x₀ * (diagonal (PrivatePull.Dw L) * J)) := by
  have hs : Real.sqrt (2 * L + 1) ≠ 0 := (Real.sqrt_pos.mpr (n_pos L)).ne'
  have hd : (fun r => (PrivatePull.Dw L r)⁻¹ * PrivatePull.Dw L r) = fun _ => (1 : ℝ) := by
    funext r; exact inv_mul_cancel₀ (Dw_ne L r)
  show PrivatePull.Bm L x₀ * J = _
  unfold Qm
  rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    Matrix.diagonal_mul_diagonal, hd, Matrix.diagonal_one, Matrix.one_mul]

/-! ## Singular values -/

lemma eNorm_orth {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (hQ' : Q * Qᵀ = 1) (y : Fin m → ℝ) :
    eNorm (Qᵀ *ᵥ y) = eNorm y := by
  unfold eNorm
  congr 1
  have h1 : ∀ v : Fin m → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp [dotProduct, sq]
  rw [h1, h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]

lemma sing_set_orth {m : ℕ} {ι : Type*} [Fintype ι] (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1)
    (hQ' : Q * Qᵀ = 1) (M : Matrix (Fin m) ι ℝ) :
    {t | ∃ y : Fin m → ℝ, eNorm y = 1 ∧ t = eNorm ((Q * M)ᵀ *ᵥ y)} =
      {t | ∃ y : Fin m → ℝ, eNorm y = 1 ∧ t = eNorm (Mᵀ *ᵥ y)} := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Qᵀ *ᵥ y, by rw [eNorm_orth Q hQ', hy], ?_⟩
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  · rintro ⟨z, hz, rfl⟩
    have hn : eNorm (Q *ᵥ z) = eNorm z := by
      have := eNorm_orth Qᵀ (by rw [Matrix.transpose_transpose]; exact hQ) z
      rwa [Matrix.transpose_transpose] at this
    have e : Qᵀ *ᵥ (Q *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    refine ⟨Q *ᵥ z, by rw [hn, hz], ?_⟩
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, e]

/-- An orthogonal factor on the left changes neither `σ_min` nor `σ_max`. -/
theorem sigma_orth {m : ℕ} {ι : Type*} [Fintype ι] (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1)
    (hQ' : Q * Qᵀ = 1) (M : Matrix (Fin m) ι ℝ) :
    sigmaMin (Q * M) = sigmaMin M ∧ sigmaMax (Q * M) = sigmaMax M := by
  unfold sigmaMin sigmaMax
  rw [sing_set_orth Q hQ hQ' M]
  exact ⟨rfl, rfl⟩

lemma smul_mulVec' {α β : Type*} [Fintype β] (c : ℝ) (A : Matrix α β ℝ) (v : β → ℝ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sing_set_smul {m : ℕ} {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) (M : Matrix (Fin m) ι ℝ) :
    {t | ∃ y : Fin m → ℝ, eNorm y = 1 ∧ t = eNorm ((c • M)ᵀ *ᵥ y)} =
      c • {t | ∃ y : Fin m → ℝ, eNorm y = 1 ∧ t = eNorm (Mᵀ *ᵥ y)} := by
  ext t
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨eNorm (Mᵀ *ᵥ y), ⟨y, hy, rfl⟩, ?_⟩
    rw [Matrix.transpose_smul, smul_mulVec', eNorm_smul, abs_of_nonneg hc, smul_eq_mul]
  · rintro ⟨s, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [Matrix.transpose_smul, smul_mulVec', eNorm_smul, abs_of_nonneg hc, smul_eq_mul]

/-- A factor `c ≥ 0` scales `σ_min` and `σ_max`. -/
theorem sigma_smul {m : ℕ} {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) (M : Matrix (Fin m) ι ℝ) :
    sigmaMin (c • M) = c * sigmaMin M ∧ sigmaMax (c • M) = c * sigmaMax M := by
  unfold sigmaMin sigmaMax
  rw [sing_set_smul c hc M, Real.sInf_smul_of_nonneg hc, Real.sSup_smul_of_nonneg hc]
  exact ⟨rfl, rfl⟩

/-- **Lemma A.1, grid part.** On the `2E+1` equispaced points, `Q = B D⁻¹/√n` is orthogonal, `BJ = √n Q (DJ)`, and the largest
and smallest singular values of `J_data = BJ` are `√n` times those of `∂c/∂θ = DJ`, exactly. -/
theorem bridge_grid {ι : Type*} [Fintype ι] (J : Matrix (Fin (2 * L + 1)) ι ℝ) :
    (Qm L x₀)ᵀ * Qm L x₀ = 1 ∧ Qm L x₀ * (Qm L x₀)ᵀ = 1 ∧
      designMatrix L (eqGrid L x₀) * J = Real.sqrt (2 * L + 1) • (Qm L x₀ * (diagonal (PrivatePull.Dw L) * J)) ∧
      sigmaMin (designMatrix L (eqGrid L x₀) * J) = Real.sqrt (2 * L + 1) * sigmaMin (diagonal (PrivatePull.Dw L) * J) ∧
      sigmaMax (designMatrix L (eqGrid L x₀) * J) = Real.sqrt (2 * L + 1) * sigmaMax (diagonal (PrivatePull.Dw L) * J) := by
  have hQ := Q_orth L x₀
  have hQ' := Q_orth' L x₀
  have he := data_eq_orth L x₀ J
  have hs := sigma_smul (Real.sqrt (2 * L + 1)) (Real.sqrt_nonneg _) (Qm L x₀ * (diagonal (PrivatePull.Dw L) * J))
  have ho := sigma_orth (Qm L x₀) hQ hQ' (diagonal (PrivatePull.Dw L) * J)
  refine ⟨hQ, hQ', he, ?_, ?_⟩
  · rw [he, hs.1, ho.1]
  · rw [he, hs.2, ho.2]

end BridgeData

#print axioms BridgeData.data_jac_circuit
#print axioms BridgeData.Q_orth
#print axioms BridgeData.Q_orth'
#print axioms BridgeData.data_eq_orth
#print axioms BridgeData.sigma_orth
#print axioms BridgeData.sigma_smul
#print axioms BridgeData.bridge_grid
