import Mathlib
import PhaseLocking

/-!
# The reference frame `H = X`, `M = Z`, `|0⟩` (Section 2, "without loss of generality")

Main text, after Definition 2.1: *We take `H = X`, i.e. `R_X(x) = e^{-ixX/2}`, without loss of generality: any other
such generator, observable or initial state differs from ours by fixed unitaries that the neighbouring gates absorb.*

For one qubit, "such a generator" is a Hermitian `H` with eigenvalues `±1`, i.e. `H.IsHermitian`, `H * H = 1` and
`trace H = 0`; the observable `M` (a non-identity Pauli word) satisfies the same three conditions; the initial state
is any unit vector `ψ`. `wlog_frame` gives fixed `V, V_M, V_0 ∈ SU(2)` such that the model with encoding
`e^{-ixH/2}`, observable `M` and initial state `ψ` equals the reference model (`R_X`, `Z`, `|0⟩`) evaluated at the
re-framed gates `reframe L V V_M V_0 W` (`V† W_ℓ V` in the middle, `V_M` absorbed by the last gate and `V_0` by the
first), and that this re-framing is a bijection of `SU(2)^{L+1}` (inverse: re-framing with the adjoints).
-/

open Matrix

namespace Wlog

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def Xm : M2 := !![0, 1; 1, 0]

/-- The encoding rotation `e^{-ixH/2}` (matrix exponential). -/
noncomputable def encRot (H : M2) (x : ℝ) : M2 :=
  NormedSpace.exp ((-(Complex.I * ((x : ℂ) / 2))) • H)

/-- Closed form `cos(x/2) I − i sin(x/2) H`. -/
noncomputable def rotForm (H : M2) (x : ℝ) : M2 :=
  Complex.cos ((x : ℂ) / 2) • (1 : M2) - (Complex.I * Complex.sin ((x : ℂ) / 2)) • H

/-! ## Unitary helpers -/

lemma Xm_mem : Xm ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma isUnit_of_unitary (U : M2) (hU : U ∈ unitaryGroup (Fin 2) ℂ) : IsUnit U :=
  ⟨⟨U, star U, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU⟩, rfl⟩

/-- Conjugation of the closed form by a unitary. -/
lemma conj_rotForm (U B : M2) (hU : U * star U = 1) (x : ℝ) :
    U * rotForm B x * star U = rotForm (U * B * star U) x := by
  unfold rotForm
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

/-- Every unitary conjugation is realised by a special unitary one. -/
lemma su_fix (U : M2) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ V ∈ specialUnitaryGroup (Fin 2) ℂ, ∀ B : M2, V * B * star V = U * B * star U := by
  have hdd : star U.det * U.det = 1 := (Matrix.det_of_mem_unitary hU).1
  have hdn : ‖U.det‖ = 1 := by
    have h := hdd
    rw [Complex.star_def, Complex.conj_mul'] at h
    have h' : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h'
  have hd0 : U.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdn
    exact zero_ne_one hdn
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (by norm_num : 0 < 2)
  have hcn : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rw [norm_pow, norm_inv, hdn, inv_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hcn]; simp
  refine ⟨c • U, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, hcc, one_smul, mem_unitaryGroup_iff'.mp hU]
  · rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hd0]
  · intro B
    simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul]

/-! ## Generators and observables: every Hermitian traceless involution is unitarily `Z` -/

lemma conj_Z (H : M2) (hH : H.IsHermitian) (hH2 : H * H = 1) (hHt : H.trace = 0) :
    ∃ U : M2, U ∈ unitaryGroup (Fin 2) ℂ ∧ H = U * Zm * star U := by
  have hsp := hH.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hsp
  obtain ⟨U, hU, c, hsp⟩ : ∃ U : M2, U ∈ unitaryGroup (Fin 2) ℂ ∧
      ∃ c : Fin 2 → ℂ, H = U * diagonal c * star U :=
    ⟨_, hH.eigenvectorUnitary.2, _, hsp⟩
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hcc : diagonal c * diagonal c = 1 := by
    calc diagonal c * diagonal c
        = (star U * U) * diagonal c * (star U * U) * diagonal c * (star U * U) := by
          simp only [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * diagonal c * star U) * (U * diagonal c * star U) * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (H * H) * U := by rw [← hsp, Matrix.mul_assoc (star U) H H]
      _ = 1 := by rw [hH2, Matrix.mul_one, hUU]
  have hc2 : ∀ i, c i * c i = 1 := by
    intro i
    have h := congrFun (congrFun hcc i) i
    simpa [diagonal_mul_diagonal] using h
  have htr : c 0 + c 1 = 0 := by
    have h := hHt
    rw [hsp, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two] at h
    exact h
  have hc1 : c 1 = -c 0 := by linear_combination htr
  rcases mul_self_eq_one_iff.mp (hc2 0) with h0 | h0
  · refine ⟨U, hU, ?_⟩
    have hD : diagonal c = Zm := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Zm, hc1, h0]
    rw [hsp, hD]
  · refine ⟨U * Xm, mul_mem hU Xm_mem, ?_⟩
    have hD : diagonal c = Xm * Zm * star Xm := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Zm, Xm, hc1, h0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    rw [hsp, hD, Matrix.star_mul]
    simp only [Matrix.mul_assoc]

/-- Two Hermitian traceless involutions are conjugate by a fixed element of `SU(2)`. -/
lemma conj_invol (A B : M2) (hA : A.IsHermitian) (hA2 : A * A = 1) (hAt : A.trace = 0)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (hBt : B.trace = 0) :
    ∃ V ∈ specialUnitaryGroup (Fin 2) ℂ, A = V * B * star V := by
  obtain ⟨U, hU, hAU⟩ := conj_Z A hA hA2 hAt
  obtain ⟨U', hU', hBU⟩ := conj_Z B hB hB2 hBt
  obtain ⟨V, hV, hVc⟩ := su_fix (U * star U') (mul_mem hU (Unitary.star_mem hU'))
  refine ⟨V, hV, ?_⟩
  have h1 : ∀ X : M2, star U' * (U' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hU', Matrix.one_mul]
  rw [hVc B, hBU, hAU, Matrix.star_mul, star_star]
  simp only [Matrix.mul_assoc, h1]

lemma Xm_herm : Xm.IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.conjTranspose_apply]

lemma Xm_sq : Xm * Xm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Xm_tr : Xm.trace = 0 := by
  simp [Xm, Matrix.trace, Fin.sum_univ_two]

lemma Zm_herm : Zm.IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.conjTranspose_apply]

lemma Zm_sq : Zm * Zm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Zm_tr : Zm.trace = 0 := by
  simp [Zm, Matrix.trace, Fin.sum_univ_two]

/-! ## The encoding rotation -/

lemma Zm_smul (c : ℂ) : c • Zm = diagonal ![c, -c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm]

lemma exp_smul_Zm (c : ℂ) :
    NormedSpace.exp (c • Zm) = diagonal ![Complex.exp c, Complex.exp (-c)] := by
  rw [Zm_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]

lemma rotForm_Zm (x : ℝ) :
    diagonal ![Complex.exp (-(Complex.I * ((x : ℂ) / 2))), Complex.exp (-(-(Complex.I * ((x : ℂ) / 2))))] =
      rotForm Zm x := by
  set t : ℂ := (x : ℂ) / 2 with ht
  have he1 : Complex.exp (-(Complex.I * t)) = Complex.cos t - Complex.I * Complex.sin t := by
    rw [show -(Complex.I * t) = (-t) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have he2 : Complex.exp (-(-(Complex.I * t))) = Complex.cos t + Complex.I * Complex.sin t := by
    rw [neg_neg, show Complex.I * t = t * Complex.I by ring, Complex.exp_mul_I]
    ring
  rw [he1, he2]
  unfold rotForm
  rw [← ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm]

/-- `e^{-ixH/2} = cos(x/2) I − i sin(x/2) H` for `H = U Z U†`, `U` unitary. -/
lemma encRot_eq (H U : M2) (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hHU : H = U * Zm * star U) (x : ℝ) :
    encRot H x = rotForm H x := by
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv (mem_unitaryGroup_iff'.mp hU)
  unfold encRot
  have hsm : (-(Complex.I * ((x : ℂ) / 2))) • H = U * ((-(Complex.I * ((x : ℂ) / 2))) • Zm) * U⁻¹ := by
    rw [hinv, hHU, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsm, Matrix.exp_conj U _ (isUnit_of_unitary U hU), exp_smul_Zm, rotForm_Zm, hinv,
    conj_rotForm U Zm (mem_unitaryGroup_iff.mp hU), ← hHU]

lemma RXm_eq (x : ℝ) : RXm x = rotForm Xm x := by
  unfold rotForm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RXm, Xm]

/-! ## The initial state -/

lemma state_frame (ψ : Fin 2 → ℂ) (hψ : dotProduct (star ψ) ψ = 1) :
    ∃ V0 ∈ specialUnitaryGroup (Fin 2) ℂ, V0 *ᵥ ![1, 0] = ψ := by
  have hraw : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    have h := hψ
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at h
    exact h
  refine ⟨!![ψ 0, -star (ψ 1); ψ 1, star (ψ 0)], mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      have h := hraw
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h ⊢
      try linear_combination h
      try ring
  · rw [Matrix.det_fin_two_of]
    linear_combination hraw
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## Main statement -/

/-- **Reference frame.** For a one-qubit encoding generator `H` with eigenvalues `±1`, an observable `M` with
eigenvalues `±1` and a unit initial state `ψ`, there are fixed `V, V_M, V_0 ∈ SU(2)` such that the model
`⟨ψ|U(x)† M U(x)|ψ⟩` with encoding `e^{-ixH/2}` equals the reference model (`R_X`, `Z`, `|0⟩`) at the re-framed gates,
for every gate tuple and every `x`; re-framing maps `SU(2)^{L+1}` to itself and is inverted by re-framing with the
adjoints. -/
theorem wlog_frame (L : ℕ) (H M : M2) (hH : H.IsHermitian) (hH2 : H * H = 1) (hHt : H.trace = 0)
    (hM : M.IsHermitian) (hM2 : M * M = 1) (hMt : M.trace = 0)
    (ψ : Fin 2 → ℂ) (hψ : dotProduct (star ψ) ψ = 1) :
    ∃ V VM V0 : M2, V ∈ specialUnitaryGroup (Fin 2) ℂ ∧ VM ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      V0 ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      (∀ (W : Fin (L + 1) → M2) (x : ℝ),
        genModel L (encRot H) M ψ W x = genModel L RXm Zm ![1, 0] (reframe L V VM V0 W) x) ∧
      (∀ W : Fin (L + 1) → M2, (∀ ℓ, W ℓ ∈ specialUnitaryGroup (Fin 2) ℂ) →
        ∀ ℓ, reframe L V VM V0 W ℓ ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ W : Fin (L + 1) → M2, (∀ ℓ, W ℓ ∈ specialUnitaryGroup (Fin 2) ℂ) →
        ∀ ℓ, reframe L (star V) (star VM) (star V0) W ℓ ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ W : Fin (L + 1) → M2, reframe L (star V) (star VM) (star V0) (reframe L V VM V0 W) = W) ∧
      (∀ W : Fin (L + 1) → M2, reframe L V VM V0 (reframe L (star V) (star VM) (star V0) W) = W) := by
  obtain ⟨V, hV, hHV⟩ := conj_invol H Xm hH hH2 hHt Xm_herm Xm_sq Xm_tr
  obtain ⟨VM, hVM, hMV⟩ := conj_invol M Zm hM hM2 hMt Zm_herm Zm_sq Zm_tr
  obtain ⟨V0, hV0, hψV⟩ := state_frame ψ hψ
  obtain ⟨U, hU, hHU⟩ := conj_Z H hH hH2 hHt
  have hs : ∀ A, A ∈ specialUnitaryGroup (Fin 2) ℂ → star A ∈ specialUnitaryGroup (Fin 2) ℂ :=
    fun A hA => (star (⟨A, hA⟩ : specialUnitaryGroup (Fin 2) ℂ)).2
  have hVu : V ∈ unitaryGroup (Fin 2) ℂ := specialUnitaryGroup_le_unitaryGroup hV
  have hVMu : VM ∈ unitaryGroup (Fin 2) ℂ := specialUnitaryGroup_le_unitaryGroup hVM
  have hV0u : V0 ∈ unitaryGroup (Fin 2) ℂ := specialUnitaryGroup_le_unitaryGroup hV0
  have hS : encRot H = fun y => V * RXm y * star V := by
    funext y
    rw [encRot_eq H U hU hHU y, RXm_eq, conj_rotForm V Xm (mem_unitaryGroup_iff.mp hVu), ← hHV]
  refine ⟨V, VM, V0, hV, hVM, hV0, ?_, ?_, ?_, ?_, ?_⟩
  · intro W x
    rw [hS, hMV, ← hψV]
    exact genModel_reframe L RXm Zm V VM V0 ![1, 0] W x
  · intro W hW ℓ
    exact reframe_mem_SU L V VM V0 hV hVM hV0 W hW ℓ
  · intro W hW ℓ
    exact reframe_mem_SU L (star V) (star VM) (star V0) (hs V hV) (hs VM hVM) (hs V0 hV0) W hW ℓ
  · intro W
    exact reframe_reframe L V VM V0 hVu hVMu hV0u W
  · intro W
    have h := reframe_reframe L (star V) (star VM) (star V0) (Unitary.star_mem hVu) (Unitary.star_mem hVMu) (Unitary.star_mem hV0u) W
    simpa only [star_star] using h

end Wlog

#print axioms Wlog.wlog_frame
