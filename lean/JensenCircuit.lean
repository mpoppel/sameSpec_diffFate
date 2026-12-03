/-
JensenCircuit.lean — Jensen's formula for the circuit's polynomial a (paper: Corollary 5.3, G₊ = exp ⟨log (1 + f)/2⟩), round 2
(20 Nov 2026; written by Claude without a compiler).

The circuit (`PathStructure.circ id (L + 1) W`, encoding frame, E = L + 1 encodings, input basis state s0) has the output state
⟨s|U(x)|s0⟩ = e^{−iEx/2} a_s(e^{ix}) with the polynomials
    a_s(w) = Σ_{n=0}^{E} c_n(s) w^{E−n}        (c_n = `PathExpansion.stateCoeff`; a = a_0, b = a_1 in the paper),
so a_E = c_0(0) is the leading and a_0 = c_E(0) the constant coefficient. With f = |ψ₀|² − |ψ₁|² and unitary gates:

  * `aPoly`, `coeff_aPoly`, `leadingCoeff_aPoly`   the polynomial, its coefficients, and lc = c_0(s) when c_0(s) ≠ 0;
  * `circ_eq_eval`        ⟨s|U(x)|s0⟩ = e^{−iEx/2} a_s(e^{ix});
  * `Dm_mem`, `circ_mem`  the circuit is unitary;
  * `output_eq`           f(x) = |ψ₀(x)|² − |ψ₁(x)|² (readout z = (1, −1));
  * `a_sq_on_circle`      |a(e^{ix})|² = (1 + f(x))/2;
  * `jensen_circuit`      at an extreme branch (all roots of a in the closed unit disc): |a_E|² = exp (2 ⟨log |a|⟩) over the unit circle,
                          where 2 log |a(e^{ix})| = log ((1 + f(x))/2) by `a_sq_on_circle`: this is G₊ of Corollary 5.3.
-/
import Mathlib
import PathStructure
import PathExpansion
import Jensen

open Finset Matrix PathStructure PathExpansion Polynomial Complex

noncomputable section

namespace JensenCircuit

variable (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 : Fin 2)

/-- `a_s(w) = Σ_{n=0}^{E} c_n(s) w^{E−n}`. -/
def aPoly (s : Fin 2) : ℂ[X] :=
  ∑ n ∈ range (L + 2), C (stateCoeff W s0 s n) * X ^ (L + 1 - n)

lemma coeff_aPoly (s : Fin 2) (k : ℕ) (hk : k ≤ L + 1) :
    (aPoly L W s0 s).coeff k = stateCoeff W s0 s (L + 1 - k) := by
  unfold aPoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (L + 1 - k)]
  · rw [if_pos (by omega)]
  · intro n hn hne
    have := mem_range.mp hn
    rw [if_neg]
    intro h
    exact hne (by omega)
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

lemma natDegree_aPoly_le (s : Fin 2) : (aPoly L W s0 s).natDegree ≤ L + 1 := by
  unfold aPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The leading coefficient is `a_E = c_0(s)` (when it is nonzero). -/
lemma leadingCoeff_aPoly (s : Fin 2) (h : stateCoeff W s0 s 0 ≠ 0) :
    (aPoly L W s0 s).leadingCoeff = stateCoeff W s0 s 0 := by
  have hc : (aPoly L W s0 s).coeff (L + 1) = stateCoeff W s0 s 0 := by
    rw [coeff_aPoly L W s0 s (L + 1) le_rfl, Nat.sub_self]
  have hd : (aPoly L W s0 s).natDegree = L + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_aPoly_le L W s0 s) (by rw [hc]; exact h)
  rw [Polynomial.leadingCoeff, hd, hc]

/-- `⟨s|U(x)|s0⟩ = e^{−iEx/2} a_s(e^{ix})`. -/
theorem circ_eq_eval (s : Fin 2) (x : ℝ) :
    circ (id : Fin 2 → Fin 2) (L + 1) W x s s0 =
      Complex.exp (-(((L + 1 : ℕ) : ℂ) * (I * x) / 2)) * (aPoly L W s0 s).eval (Complex.exp (x * I)) := by
  rw [state_fourier]
  unfold aPoly
  rw [eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ L + 1 := by have := mem_range.mp hn; omega
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← Complex.exp_nat_mul, Nat.cast_sub hn']
  have e : Complex.exp (((L + 1 : ℕ) : ℂ) * (I * x / 2) - (n : ℂ) * (I * x)) =
      Complex.exp (-(((L + 1 : ℕ) : ℂ) * (I * x) / 2)) * Complex.exp ((((L + 1 : ℕ) : ℂ) - (n : ℂ)) * (x * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  ring

/-- The diagonal encoding is unitary. -/
lemma Dm_mem (x : ℝ) : Dm (S := Fin 2) id x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← Complex.exp_conj, ← Complex.exp_add]
  -- the two diagonal entries are left as `cexp (… / conj 2 …) = 1`
  all_goals
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    convert Complex.exp_zero using 2
    rw [h2]; ring

/-- The circuit is unitary. -/
theorem circ_mem : ∀ (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) → ∀ x : ℝ, circ (id : Fin 2 → Fin 2) L W x ∈ Matrix.unitaryGroup (Fin 2) ℂ
  | 0, W, hW, x => by simpa [circ] using hW 0
  | L + 1, W, hW, x => by
    rw [circ]
    exact mul_mem (mul_mem (hW _) (Dm_mem x)) (circ_mem L _ (fun l => hW _) x)

/-- `f(x) = |ψ₀|² − |ψ₁|²` for the readout `z = (1, −1)`. -/
lemma output_eq (x : ℝ) :
    output (id : Fin 2 → Fin 2) ![1, -1] s0 (L + 1) W x =
      ((‖circ (id : Fin 2 → Fin 2) (L + 1) W x 0 s0‖ ^ 2 - ‖circ (id : Fin 2 → Fin 2) (L + 1) W x 1 s0‖ ^ 2 : ℝ) : ℂ) := by
  unfold output
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, Complex.conj_mul']
  push_cast
  ring

/-- **`|a(e^{ix})|² = (1 + f(x))/2`** for unitary gates. -/
theorem a_sq_on_circle (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : ℝ) :
    ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ ^ 2 =
      (1 + (output (id : Fin 2 → Fin 2) ![1, -1] s0 (L + 1) W x).re) / 2 := by
  have hph : ‖Complex.exp (-(((L + 1 : ℕ) : ℂ) * (I * x) / 2))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hψ : ‖circ (id : Fin 2 → Fin 2) (L + 1) W x 0 s0‖ = ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ := by
    rw [circ_eq_eval, norm_mul, hph, one_mul]
  have hs := col_norm_sq _ (circ_mem (L + 1) W hW x) s0
  simp only [Fin.sum_univ_two] at hs
  rw [output_eq, Complex.ofReal_re, ← hψ]
  linarith

/-- **Jensen's formula for the circuit, at an extreme branch** (all roots of `a` in the closed unit disc):
`|a_E|² = exp (2 ⟨log |a|⟩)` over the unit circle, with `2 log |a(e^{ix})| = log ((1 + f(x))/2)` (`a_sq_on_circle`). -/
theorem jensen_circuit (h0 : stateCoeff W s0 0 0 ≠ 0) (hroots : ∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) :
    ‖stateCoeff W s0 0 0‖ ^ 2 =
      Real.exp (2 * Real.circleAverage (fun z => Real.log ‖(aPoly L W s0 0).eval z‖) 0 1) := by
  have hp : aPoly L W s0 0 ≠ 0 := by
    intro hz
    apply h0
    rw [← leadingCoeff_aPoly L W s0 0 h0, hz, leadingCoeff_zero]
  rw [← leadingCoeff_aPoly L W s0 0 h0]
  exact Jensen.lc_sq_eq_exp _ hp hroots

/-- The points of `circleAverage _ 0 1` are `e^{iθ}`. -/
lemma circleMap_zero_one (θ : ℝ) : circleMap 0 1 θ = Complex.exp (θ * I) := by
  simp [circleMap]

end JensenCircuit

#print axioms JensenCircuit.coeff_aPoly
#print axioms JensenCircuit.leadingCoeff_aPoly
#print axioms JensenCircuit.circ_eq_eval
#print axioms JensenCircuit.circ_mem
#print axioms JensenCircuit.output_eq
#print axioms JensenCircuit.a_sq_on_circle
#print axioms JensenCircuit.jensen_circuit
#print axioms JensenCircuit.circleMap_zero_one
