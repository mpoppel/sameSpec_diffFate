/-
AncillaSym.lean — the symmetry algebras of the two-qubit (ancilla) control and their dimensions (round 1, 23 Nov 2026;
written by Claude). Part 1 of the formal count in Section 4: "fibres of dimension 13E+14, symmetries at most 7E+16".

Generators of SU(4) are the Hermitian traceless 4 × 4 matrices (`herm0`, at most 15 real dimensions: the Pauli words span it,
`PhaseLocking.pauliWord_basis_props`). The symmetry group of the paper has three kinds of generators:
  * gauge in the commutant of the encoding R_X(x) ⊗ I, i.e. of X ⊗ I (`encComm`): at most 7 dimensions per encoding;
  * the stabiliser of the input |00⟩ (`stab`, B|00⟩ ∈ ℂ|00⟩): at most 9 dimensions;
  * the commutant of the readout I ⊗ Z (`readComm`): at most 7 dimensions.
For the two commutants the argument is: a Pauli word that anticommutes with K has trace pairing zero with every A commuting
with K (`trace_zero_of_anti`), so A lies in the span of the 7 commuting words. For the stabiliser: six independent Hermitian
traceless matrices meet it only in 0 (`M6`), so its dimension is at most 15 − 6.
-/
import Mathlib
import PhaseLocking

open Matrix Module

noncomputable section

namespace AncillaSym

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ## Hermitian traceless matrices -/

/-- Generators of SU(4): Hermitian traceless matrices, a real subspace. -/
def herm0 : Submodule ℝ M4 where
  carrier := {A | Aᴴ = A ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨by rw [Matrix.conjTranspose_add, hA1, hB1], by rw [Matrix.trace_add, hA2, hB2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c A ⟨hA1, hA2⟩
    exact ⟨by rw [Matrix.conjTranspose_smul, hA1, star_trivial], by rw [Matrix.trace_smul, hA2, smul_zero]⟩

lemma card_PWord : Fintype.card PWord = 15 := by decide

theorem finrank_herm0 : finrank ℝ herm0 ≤ 15 := by
  have hle : herm0 ≤ Submodule.span ℝ (Set.range pauliWordFin) := by
    intro A hA
    rw [pauliWord_basis_props.2.2.2 A hA.1 hA.2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  calc finrank ℝ herm0 ≤ finrank ℝ (Submodule.span ℝ (Set.range pauliWordFin)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Fintype.card PWord)) := finrank_range_le_card _
    _ = 15 := by rw [Fintype.card_fin, card_PWord]

/-! ## Commutants -/

/-- Matrices commuting with `K`. -/
def commSub (K : M4) : Submodule ℝ M4 where
  carrier := {A | A * K = K * A}
  add_mem' := by
    intro A B hA hB
    show (A + B) * K = K * (A + B)
    rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  zero_mem' := by show (0 : M4) * K = K * 0; simp
  smul_mem' := by
    intro c A hA
    show (c • A) * K = K * (c • A)
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]

lemma trace_zero_of_anti (K P A : M4) (hK : K * K = 1) (hP : K * P = -(P * K)) (hA : A * K = K * A) :
    (P * A).trace = 0 := by
  have h1 : (P * A).trace = (K * (P * A * K)).trace := by
    rw [Matrix.trace_mul_comm K, Matrix.mul_assoc (P * A) K K, hK, Matrix.mul_one]
  have h2 : K * (P * A * K) = -(P * A) := by
    calc K * (P * A * K) = (K * P) * A * K := by simp only [Matrix.mul_assoc]
      _ = -(P * K) * A * K := by rw [hP]
      _ = -(P * (K * A) * K) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(P * (A * K) * K) := by rw [hA]
      _ = -(P * A) := by rw [← Matrix.mul_assoc P A K, Matrix.mul_assoc (P * A) K K, hK, Matrix.mul_one]
  rw [h2, Matrix.trace_neg] at h1
  linear_combination h1 / 2

/-- If every Pauli word outside `good` anticommutes with `K` (`K² = 1`), the Hermitian traceless matrices commuting with `K` lie
in the span of the words in `good`. -/
theorem mem_span_of_comm (K : M4) (hK : K * K = 1) (good : PWord → Prop) [DecidablePred good]
    (hanti : ∀ p, ¬ good p → K * pauliWord p = -(pauliWord p * K)) (A : M4) (hA : A ∈ herm0) (hc : A * K = K * A) :
    A ∈ Submodule.span ℝ (Set.range (fun w : {p : PWord // good p} => pauliWord w.1)) := by
  rw [pauliWord_basis_props.2.2.2 A hA.1 hA.2]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases hg : good ((Fintype.equivFin PWord).symm a)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hg⟩, rfl⟩)
  · have ht : (pauliWordFin a * A).trace = 0 := trace_zero_of_anti K _ A hK (hanti _ hg) hc
    rw [ht, Complex.zero_re, zero_div, zero_smul]
    exact Submodule.zero_mem _

lemma kron_neg_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) (-A) B = -Matrix.kroneckerMap (· * ·) A B := by
  rw [← neg_one_smul ℂ A, Matrix.smul_kronecker, neg_one_smul]

lemma kron_neg_right (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) A (-B) = -Matrix.kroneckerMap (· * ·) A B := by
  rw [← neg_one_smul ℂ B, Matrix.kronecker_smul, neg_one_smul]

lemma pauli1_zero : pauli1 0 = 1 := rfl

/-- `X ⊗ I`, the generator of the encoding. -/
def Kx : M4 := Matrix.kronecker (pauli1 1) (pauli1 0)

/-- `I ⊗ Z`, the readout. -/
def Kz : M4 := Matrix.kronecker (pauli1 0) (pauli1 3)

lemma hK (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix.kronecker A B = Matrix.kroneckerMap (· * ·) A B := rfl

lemma Kx_sq : Kx * Kx = 1 := pauliWord_mul_self ⟨(1, 0), by decide⟩

lemma Kz_sq : Kz * Kz = 1 := pauliWord_mul_self ⟨(0, 3), by decide⟩

lemma anti_X (i : Fin 4) (hi : ¬ (i = 0 ∨ i = 1)) : pauli1 1 * pauli1 i = -(pauli1 i * pauli1 1) := by
  fin_cases i
  · exact absurd (Or.inl rfl) hi
  · exact absurd (Or.inr rfl) hi
  all_goals (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two])

lemma anti_Z (j : Fin 4) (hj : ¬ (j = 0 ∨ j = 3)) : pauli1 3 * pauli1 j = -(pauli1 j * pauli1 3) := by
  fin_cases j
  · exact absurd (Or.inl rfl) hj
  · ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd (Or.inr rfl) hj

/-- Words commuting with `X ⊗ I`: first factor `I` or `X`. -/
def encGood (p : PWord) : Prop := p.1.1 = 0 ∨ p.1.1 = 1

instance : DecidablePred encGood := fun p => by unfold encGood; infer_instance

/-- Words commuting with `I ⊗ Z`: second factor `I` or `Z`. -/
def readGood (p : PWord) : Prop := p.1.2 = 0 ∨ p.1.2 = 3

instance : DecidablePred readGood := fun p => by unfold readGood; infer_instance

lemma card_enc : Fintype.card {p : PWord // encGood p} = 7 := by decide

lemma card_read : Fintype.card {p : PWord // readGood p} = 7 := by decide

lemma anti_enc (p : PWord) (hp : ¬ encGood p) : Kx * pauliWord p = -(pauliWord p * Kx) := by
  unfold Kx pauliWord
  rw [hK, hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, anti_X _ hp, pauli1_zero, Matrix.one_mul,
    Matrix.mul_one, kron_neg_left]

lemma anti_read (p : PWord) (hp : ¬ readGood p) : Kz * pauliWord p = -(pauliWord p * Kz) := by
  unfold Kz pauliWord
  rw [hK, hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, anti_Z _ hp, pauli1_zero, Matrix.one_mul,
    Matrix.mul_one, kron_neg_right]

/-- Gauge generators: Hermitian traceless, commuting with the encoding `X ⊗ I`. -/
def encComm : Submodule ℝ M4 := herm0 ⊓ commSub Kx

/-- Readout generators: Hermitian traceless, commuting with `I ⊗ Z`. -/
def readComm : Submodule ℝ M4 := herm0 ⊓ commSub Kz

theorem encComm_le_span : encComm ≤ Submodule.span ℝ (Set.range (fun w : {p : PWord // encGood p} => pauliWord w.1)) :=
  fun A hA => mem_span_of_comm Kx Kx_sq encGood anti_enc A hA.1 hA.2

theorem readComm_le_span :
    readComm ≤ Submodule.span ℝ (Set.range (fun w : {p : PWord // readGood p} => pauliWord w.1)) :=
  fun A hA => mem_span_of_comm Kz Kz_sq readGood anti_read A hA.1 hA.2

theorem finrank_encComm : finrank ℝ encComm ≤ 7 := by
  calc finrank ℝ encComm ≤ _ := Submodule.finrank_mono encComm_le_span
    _ ≤ Fintype.card {p : PWord // encGood p} := finrank_range_le_card _
    _ = 7 := card_enc

theorem finrank_readComm : finrank ℝ readComm ≤ 7 := by
  calc finrank ℝ readComm ≤ _ := Submodule.finrank_mono readComm_le_span
    _ ≤ Fintype.card {p : PWord // readGood p} := finrank_range_le_card _
    _ = 7 := card_read

/-! ## The stabiliser of |00⟩ -/

/-- Matrices with `B|00⟩ ∈ ℂ|00⟩`: the entries `B_{x,00}`, `x ≠ 00`, vanish. -/
def keep00 : Submodule ℝ M4 where
  carrier := {B | B (0, 1) (0, 0) = 0 ∧ B (1, 0) (0, 0) = 0 ∧ B (1, 1) (0, 0) = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨by simp [a1, b1], by simp [a2, b2], by simp [a3, b3]⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  smul_mem' := by
    rintro c B ⟨b1, b2, b3⟩
    exact ⟨by simp [b1], by simp [b2], by simp [b3]⟩

/-- Stabiliser generators: Hermitian traceless with `B|00⟩ ∈ ℂ|00⟩`. -/
def stab : Submodule ℝ M4 := herm0 ⊓ keep00

lemma keep00_iff (B : M4) : B ∈ keep00 ↔ ∀ x : Fin 2 × Fin 2, x ≠ (0, 0) → (B *ᵥ ket00) x = 0 := by
  have hv : ∀ x, (B *ᵥ ket00) x = B x (0, 0) := by
    intro x
    simp [Matrix.mulVec, dotProduct, ket00]
  constructor
  · rintro ⟨b1, b2, b3⟩ x hx
    rw [hv]
    obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b
    · exact absurd rfl hx
    · exact b1
    · exact b2
    · exact b3
  · intro h
    exact ⟨by rw [← hv]; exact h _ (by decide), by rw [← hv]; exact h _ (by decide), by rw [← hv]; exact h _ (by decide)⟩

/-- Elementary matrix. -/
def Est (x y : Fin 2 × Fin 2) : M4 := Matrix.of fun a b => if a = x ∧ b = y then 1 else 0

/-- Six Hermitian traceless matrices, one for each real coordinate of `B_{x,00}`, `x ≠ 00`. -/
def M6 : Fin 6 → M4 := ![Est (0, 1) (0, 0) + Est (0, 0) (0, 1), Complex.I • Est (0, 1) (0, 0) - Complex.I • Est (0, 0) (0, 1),
  Est (1, 0) (0, 0) + Est (0, 0) (1, 0), Complex.I • Est (1, 0) (0, 0) - Complex.I • Est (0, 0) (1, 0),
  Est (1, 1) (0, 0) + Est (0, 0) (1, 1), Complex.I • Est (1, 1) (0, 0) - Complex.I • Est (0, 0) (1, 1)]

lemma Est_ct (x y : Fin 2 × Fin 2) : (Est x y)ᴴ = Est y x := by
  ext a b
  simp only [Est, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h1 : a = y <;> by_cases h2 : b = x <;> simp [h1, h2]

lemma herm_sum (x y : Fin 2 × Fin 2) : (Est x y + Est y x)ᴴ = Est x y + Est y x := by
  rw [Matrix.conjTranspose_add, Est_ct, Est_ct, add_comm]

lemma herm_diff (x y : Fin 2 × Fin 2) :
    (Complex.I • Est x y - Complex.I • Est y x)ᴴ = Complex.I • Est x y - Complex.I • Est y x := by
  have hs : star Complex.I = -Complex.I := by simp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Est_ct, Est_ct, hs, neg_smul,
    neg_smul, sub_neg_eq_add, neg_add_eq_sub]

lemma M6_herm0 (i : Fin 6) : M6 i ∈ herm0 := by
  refine ⟨?_, ?_⟩
  · fin_cases i
    · exact herm_sum _ _
    · exact herm_diff _ _
    · exact herm_sum _ _
    · exact herm_diff _ _
    · exact herm_sum _ _
    · exact herm_diff _ _
  · fin_cases i <;> simp [M6, Est, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma M6_entries (c : Fin 6 → ℝ) :
    (∑ i, c i • M6 i) (0, 1) (0, 0) = (c 0 : ℂ) + (c 1 : ℂ) * Complex.I ∧
    (∑ i, c i • M6 i) (1, 0) (0, 0) = (c 2 : ℂ) + (c 3 : ℂ) * Complex.I ∧
    (∑ i, c i • M6 i) (1, 1) (0, 0) = (c 4 : ℂ) + (c 5 : ℂ) * Complex.I := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_six]
  refine ⟨?_, ?_, ?_⟩ <;> simp [M6, Est, Complex.real_smul]

lemma coeffs_zero (c : Fin 6 → ℝ) (h : ∑ i, c i • M6 i ∈ keep00) : ∀ i, c i = 0 := by
  obtain ⟨e1, e2, e3⟩ := M6_entries c
  obtain ⟨h1, h2, h3⟩ := h
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have r1 := congrArg Complex.re h1; have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2; have i2 := congrArg Complex.im h2
  have r3 := congrArg Complex.re h3; have i3 := congrArg Complex.im h3
  simp at r1 i1 r2 i2 r3 i3
  intro i
  fin_cases i
  · exact r1
  · exact i1
  · exact r2
  · exact i2
  · exact r3
  · exact i3

lemma M6_li : LinearIndependent ℝ M6 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply coeffs_zero
  rw [hg]
  exact keep00.zero_mem

/-- **The stabiliser of |00⟩ has dimension at most 9.** -/
theorem finrank_stab : finrank ℝ stab ≤ 9 := by
  set W6 := Submodule.span ℝ (Set.range M6) with hW6
  have hW : finrank ℝ W6 = 6 := by rw [hW6, finrank_span_eq_card M6_li, Fintype.card_fin]
  have hinf : stab ⊓ W6 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro B ⟨hBs, hBW⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hBW
    have hc := coeffs_zero c hBs.2
    simp [hc]
  have hsup : stab ⊔ W6 ≤ herm0 :=
    sup_le inf_le_left (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact M6_herm0 i))
  have e := Submodule.finrank_sup_add_finrank_inf_eq stab W6
  rw [hinf, finrank_bot, add_zero, hW] at e
  have := Submodule.finrank_mono hsup
  have := finrank_herm0
  omega

end AncillaSym

#print axioms AncillaSym.finrank_herm0
#print axioms AncillaSym.finrank_encComm
#print axioms AncillaSym.finrank_readComm
#print axioms AncillaSym.keep00_iff
#print axioms AncillaSym.finrank_stab
