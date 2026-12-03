/-
SpinorIdentities.lean — the algebraic steps of the proof of Proposition A.23 (gate control) (round 1, 30 Nov 2026; written by Claude).

Paper (Appendix A.12, proof of Proposition A.23, "Spinors"). For ξ ∈ ℂ² let ν(ξ) ∈ ℂ³ have the components ν_j(ξ) = ξᵀ ε σ_j ξ / √2,
σ_j = X, Y, Z, ε = [[0,1],[−1,0]]. For all ξ, η ∈ ℂ² and U ∈ SU(2):

  ν(Uξ) = Ad(U) ν(ξ),    conj ν(ξ) · ν(η) = (ξ†η)²,    ν(ξ) · ν(η) = −(ξᵀεη)²,    ē = −i ν(|+⟩),

with e = (Y − iZ)/√2 in the coordinates (X, Y, Z). The squares are unchanged by the Hadamard change of basis since AᵀεA = det A · ε,
and the last step of the proof is the identity |x|² + |y|² + |z|² + Re(2xz − y²) = |x + z̄|² + 2 (Im y)².

Here:
  * `nu ξ j = ξᵀ ε σ_j ξ / √2` (`nn` is ξᵀ ε σ_j ξ), `adM U j k = ½ tr(σ_j U σ_k U†)` is the matrix of g ↦ U g U† in the Pauli
    coordinates, so that U σ_k U† = Σ_j adM U j k σ_j;
  * `nu_equivariant`: ν(Uξ)_j = Σ_k adM U j k ν_k(ξ) for every U = [[p, −q̄], [q, p̄]], in particular for every U ∈ SU(2) (the
    identity is polynomial and needs no |p|² + |q|² = 1);
  * `nu_conj_dot`, `nu_dot`, `ebar_eq`: the other three identities;
  * `transpose_eps`: AᵀεA = det A · ε for every 2 × 2 matrix A;
  * `final_identity`: the last algebraic step.
What is not here: the Gram matrix as an average (the telescoping step, shared with Theorem A.19) and the change of variables
θ ↦ √2 c; both are by hand.
-/
import Mathlib

open Matrix

set_option linter.unnecessarySeqFocus false

noncomputable section

namespace SpinorIdentities

/-- The Pauli matrices `σ_X, σ_Y, σ_Z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- `ε = [[0, 1], [−1, 0]]`. -/
def epsM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- `ξᵀ ε σ_j ξ`. -/
def nn (ξ : Fin 2 → ℂ) (j : Fin 3) : ℂ := ξ ⬝ᵥ ((epsM * pauli j) *ᵥ ξ)

/-- `ν_j(ξ) = ξᵀ ε σ_j ξ / √2`. -/
def nu (ξ : Fin 2 → ℂ) (j : Fin 3) : ℂ := nn ξ j / (Real.sqrt 2 : ℂ)

/-- `Ad(U)` in the Pauli coordinates: `Ad(U)_{jk} = ½ tr(σ_j U σ_k U†)`. -/
def adM (U : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 3) : ℂ :=
  (((1 : ℝ) / 2 : ℝ) : ℂ) * Matrix.trace (pauli j * U * pauli k * Uᴴ)

/-! ## Explicit components -/

lemma nn_zero (ξ : Fin 2 → ℂ) : nn ξ 0 = ξ 0 ^ 2 - ξ 1 ^ 2 := by
  simp [nn, pauli, epsM, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma nn_one (ξ : Fin 2 → ℂ) : nn ξ 1 = Complex.I * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  simp [nn, pauli, epsM, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma nn_two (ξ : Fin 2 → ℂ) : nn ξ 2 = -2 * ξ 0 * ξ 1 := by
  simp [nn, pauli, epsM, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ## The two forms -/

/-- `conj n(ξ) · n(η) = 2 (ξ†η)²`. -/
lemma nn_conj_dot (ξ η : Fin 2 → ℂ) :
    ∑ j, starRingEnd ℂ (nn ξ j) * nn η j =
      2 * (starRingEnd ℂ (ξ 0) * η 0 + starRingEnd ℂ (ξ 1) * η 1) ^ 2 := by
  rw [Fin.sum_univ_three, nn_zero, nn_zero, nn_one, nn_one, nn_two, nn_two]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, Complex.conj_I, map_ofNat]
  linear_combination (-((starRingEnd ℂ (ξ 0)) ^ 2 + (starRingEnd ℂ (ξ 1)) ^ 2) * (η 0 ^ 2 + η 1 ^ 2)) * Complex.I_sq

/-- `n(ξ) · n(η) = −2 (ξᵀεη)²`, with `ξᵀεη = ξ₀η₁ − ξ₁η₀`. -/
lemma nn_dot (ξ η : Fin 2 → ℂ) :
    ∑ j, nn ξ j * nn η j = -2 * (ξ 0 * η 1 - ξ 1 * η 0) ^ 2 := by
  rw [Fin.sum_univ_three, nn_zero, nn_zero, nn_one, nn_one, nn_two, nn_two]
  linear_combination ((ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2)) * Complex.I_sq

lemma eps_form (ξ η : Fin 2 → ℂ) : ξ ⬝ᵥ (epsM *ᵥ η) = ξ 0 * η 1 - ξ 1 * η 0 := by
  simp [epsM, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> ring

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_sq
  rw [h, zero_mul] at this
  norm_num at this

/-- **`conj ν(ξ) · ν(η) = (ξ†η)²`.** -/
theorem nu_conj_dot (ξ η : Fin 2 → ℂ) :
    ∑ j, starRingEnd ℂ (nu ξ j) * nu η j = (starRingEnd ℂ (ξ 0) * η 0 + starRingEnd ℂ (ξ 1) * η 1) ^ 2 := by
  have h : ∀ j, starRingEnd ℂ (nu ξ j) * nu η j = starRingEnd ℂ (nn ξ j) * nn η j / 2 := by
    intro j
    simp only [nu, map_div₀, Complex.conj_ofReal]
    rw [div_mul_div_comm, sqrt2_sq]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_div, nn_conj_dot]
  ring

/-- **`ν(ξ) · ν(η) = −(ξᵀεη)²`.** -/
theorem nu_dot (ξ η : Fin 2 → ℂ) :
    ∑ j, nu ξ j * nu η j = -(ξ ⬝ᵥ (epsM *ᵥ η)) ^ 2 := by
  have h : ∀ j, nu ξ j * nu η j = nn ξ j * nn η j / 2 := by
    intro j
    simp only [nu]
    rw [div_mul_div_comm, sqrt2_sq]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_div, nn_dot, eps_form]
  ring

/-! ## `ē = −i ν(|+⟩)` -/

/-- `|+⟩ = (1, 1)/√2`. -/
def plusV : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

/-- `ē = (Y + iZ)/√2` in the coordinates `(X, Y, Z)`. -/
def ebar : Fin 3 → ℂ := ![0, 1 / (Real.sqrt 2 : ℂ), Complex.I / (Real.sqrt 2 : ℂ)]

/-- **`ē = −i ν(|+⟩)`.** -/
theorem ebar_eq : ∀ j, ebar j = -Complex.I * nu plusV j := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hsdef
  have hs : s * s = 2 := sqrt2_sq
  have hinv : (1 / s) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq, hs]
  have hinv' : 1 / s * (1 / s) = 1 / 2 := by rw [div_mul_div_comm, one_mul, hs]
  have p0 : plusV 0 = 1 / s := by simp [plusV, hsdef]
  have p1 : plusV 1 = 1 / s := by simp [plusV, hsdef]
  have h0 : ebar 0 = -Complex.I * nu plusV 0 := by
    have e0 : ebar 0 = 0 := by simp [ebar]
    rw [e0, nu, nn_zero, p0, p1]
    ring
  have h1 : ebar 1 = -Complex.I * nu plusV 1 := by
    have e1 : ebar 1 = 1 / s := by simp [ebar, hsdef]
    rw [e1, nu, nn_one, p0, p1, ← hsdef, hinv]
    -- 1/s − (−I · I · (1/2 + 1/2)/s) = (1 + I²)/s
    linear_combination (1 / s) * Complex.I_sq
  have h2 : ebar 2 = -Complex.I * nu plusV 2 := by
    have e2 : ebar 2 = Complex.I / s := by simp [ebar, hsdef]
    rw [e2, nu, nn_two, p0, p1, ← hsdef]
    -- I/s − 2I (1/s)(1/s)/s = −(2I/s) ((1/s)(1/s) − 1/2)
    linear_combination (-2 * Complex.I / s) * hinv'
  intro j
  fin_cases j
  exacts [h0, h1, h2]

/-! ## Equivariance -/

/-- The matrices `[[p, −q̄], [q, p̄]]`, which include `SU(2)`. -/
def suMat (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p, -starRingEnd ℂ q; q, starRingEnd ℂ p]

/-- The entries of `Ad(U)` for `U = [[p, −q̄], [q, p̄]]` (each checked separately, which keeps the computation small). -/
lemma ad00 (p q : ℂ) : adM (suMat p q) 0 0 = p ^ 2 / 2 + starRingEnd ℂ p ^ 2 / 2 - q ^ 2 / 2 - starRingEnd ℂ q ^ 2 / 2 := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two] <;> ring

lemma ad01 (p q : ℂ) : adM (suMat p q) 0 1 = -Complex.I * p ^ 2 / 2 + Complex.I * starRingEnd ℂ p ^ 2 / 2 + Complex.I * q ^ 2 / 2 - Complex.I * starRingEnd ℂ q ^ 2 / 2 := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two] <;> ring

lemma ad02 (p q : ℂ) : adM (suMat p q) 0 2 = p * starRingEnd ℂ q + starRingEnd ℂ p * q := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma ad10 (p q : ℂ) : adM (suMat p q) 1 0 = Complex.I * p ^ 2 / 2 - Complex.I * starRingEnd ℂ p ^ 2 / 2 + Complex.I * q ^ 2 / 2 - Complex.I * starRingEnd ℂ q ^ 2 / 2 := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two] <;> ring

lemma ad11 (p q : ℂ) : adM (suMat p q) 1 1 = p ^ 2 / 2 + starRingEnd ℂ p ^ 2 / 2 + q ^ 2 / 2 + starRingEnd ℂ q ^ 2 / 2 := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two] <;> ring

lemma ad12 (p q : ℂ) : adM (suMat p q) 1 2 = Complex.I * p * starRingEnd ℂ q - Complex.I * starRingEnd ℂ p * q := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma ad20 (p q : ℂ) : adM (suMat p q) 2 0 = -p * q - starRingEnd ℂ p * starRingEnd ℂ q := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma ad21 (p q : ℂ) : adM (suMat p q) 2 1 = Complex.I * p * q - Complex.I * starRingEnd ℂ p * starRingEnd ℂ q := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma ad22 (p q : ℂ) : adM (suMat p q) 2 2 = p * starRingEnd ℂ p - q * starRingEnd ℂ q := by
  simp [adM, pauli, suMat, Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

lemma mv0 (p q : ℂ) (ξ : Fin 2 → ℂ) : (suMat p q *ᵥ ξ) 0 = p * ξ 0 - starRingEnd ℂ q * ξ 1 := by
  simp [suMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma mv1 (p q : ℂ) (ξ : Fin 2 → ℂ) : (suMat p q *ᵥ ξ) 1 = q * ξ 0 + starRingEnd ℂ p * ξ 1 := by
  simp [suMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma key0 (p q : ℂ) (ξ : Fin 2 → ℂ) : nn (suMat p q *ᵥ ξ) 0 = ∑ k, adM (suMat p q) 0 k * nn ξ k := by
  rw [nn_zero (suMat p q *ᵥ ξ), mv0, mv1, Fin.sum_univ_three, ad00, ad01, ad02, nn_zero ξ, nn_one ξ, nn_two ξ]
  linear_combination ((ξ 0 ^ 2 + ξ 1 ^ 2) * (p ^ 2 - starRingEnd ℂ p ^ 2 - q ^ 2 + starRingEnd ℂ q ^ 2) / 2) * Complex.I_sq

lemma key1 (p q : ℂ) (ξ : Fin 2 → ℂ) : nn (suMat p q *ᵥ ξ) 1 = ∑ k, adM (suMat p q) 1 k * nn ξ k := by
  rw [nn_one (suMat p q *ᵥ ξ), mv0, mv1, Fin.sum_univ_three, ad10, ad11, ad12, nn_zero ξ, nn_one ξ, nn_two ξ]
  ring

lemma key2 (p q : ℂ) (ξ : Fin 2 → ℂ) : nn (suMat p q *ᵥ ξ) 2 = ∑ k, adM (suMat p q) 2 k * nn ξ k := by
  rw [nn_two (suMat p q *ᵥ ξ), mv0, mv1, Fin.sum_univ_three, ad20, ad21, ad22, nn_zero ξ, nn_one ξ, nn_two ξ]
  linear_combination (-(ξ 0 ^ 2 + ξ 1 ^ 2) * (p * q - starRingEnd ℂ p * starRingEnd ℂ q)) * Complex.I_sq

/-- **`ν(Uξ) = Ad(U) ν(ξ)`** for every `U = [[p, −q̄], [q, p̄]]`, in particular every `U ∈ SU(2)`. -/
theorem nu_equivariant (p q : ℂ) (ξ : Fin 2 → ℂ) (j : Fin 3) :
    nu (suMat p q *ᵥ ξ) j = ∑ k, adM (suMat p q) j k * nu ξ k := by
  have key : nn (suMat p q *ᵥ ξ) j = ∑ k, adM (suMat p q) j k * nn ξ k := by
    fin_cases j
    exacts [key0 p q ξ, key1 p q ξ, key2 p q ξ]
  simp only [nu]
  rw [key, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Change of basis and the last step -/

/-- **`Aᵀ ε A = det A · ε`** for every 2 × 2 matrix, so `(ξᵀεη)²` is unchanged by the Hadamard gate (`det = −1`). -/
theorem transpose_eps (A : Matrix (Fin 2) (Fin 2) ℂ) : Aᵀ * epsM * A = A.det • epsM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [epsM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- **The last step:** `|x|² + |y|² + |z|² + Re(2xz − y²) = |x + z̄|² + 2 (Im y)²`. -/
theorem final_identity (x y z : ℂ) :
    Complex.normSq x + Complex.normSq y + Complex.normSq z + (2 * x * z - y ^ 2).re =
      Complex.normSq (x + starRingEnd ℂ z) + 2 * y.im ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

end SpinorIdentities

#print axioms SpinorIdentities.nu_equivariant
#print axioms SpinorIdentities.nu_conj_dot
#print axioms SpinorIdentities.nu_dot
#print axioms SpinorIdentities.ebar_eq
#print axioms SpinorIdentities.transpose_eps
#print axioms SpinorIdentities.final_identity
