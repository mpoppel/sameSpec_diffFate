/-
NoFlipPoint.lean — Lean round 6 (not yet compiled): the algebraic core of T13 (first-order structure of the serial circuit at a
no-flip point) and T14 (the end-gate trade-off). Self-contained, imports only Mathlib.

Setting (paper, derived by hand and checked numerically to 1e-12 at E = 10 and 24): in the encoding (X) eigenbasis every middle gate
is diagonal (no flip), so the middle block is M(z) = diag(m1 z^-E, m2 z^E) with unit phases. ψ = W_0|+⟩ is the input state and
A = W_E† X W_E the readout operator in that basis (Hermitian, eigenvalues ±1). Then
  * f has only the frequencies 0 and E, and |c_E| = |ψ1| |ψ2| |A12|                                   (top_coef_norm_sq)
  * a flip g at middle gate l changes only the frequencies l and E-l, with coefficients
        c_{E-l} ∝ A12 (|ψ1|² - |ψ2|²) conj g        (low_control_eq: two path terms, unit phases cancel)
        c_l     ∝ conj ψ1 ψ2 (A11 - A22) g          (high_control_eq)
    a diagonal (phase) change at a middle gate changes only c_E; end gates change only c_0 and c_E. Hence the rows of c_1..c_{E-1}
    live on the middle gates' flip coordinates, and the top rows are orthogonal to them (orth_of_disjoint, private_eq_self).
  * T14: with s = |ψ1|² - |ψ2|², r = (A11 - A22)/2, |A12|² = 1 - r²:
        4 |c_E|² + (control of c_{E-l})² = 1 - r²,     4 |c_E|² + (control of c_l)² = 1 - s²            (tradeoff_low, tradeoff_high)
    a maximal top coefficient forces both lower-band controls to zero; identity ends (s = r = 0) give exactly that (identity_ends).
Numerically (not in Lean): the lower-band block's singular values are exactly {cl + ch, |cl - ch|} for every frequency pair.
-/
import Mathlib

open ComplexConjugate

noncomputable section

namespace NoFlipPoint

/-! ## T13 — the two path terms of a flip, and their cancellation -/

/-- Frequency `E - l`: the two path terms of a flip `g` at middle gate `l` (`n1 = |ψ1|²`, `n2 = |ψ2|²`, phases `p, w, q` of the
diagonal blocks before and after the gate). With `|q1| = |q2| = 1` they combine to `A12 (n1 - n2)` times a phase factor. -/
theorem low_control_eq (p1 w1 q1 p2 w2 q2 g A12 n1 n2 : ℂ) (hq1 : q1 * conj q1 = 1) (hq2 : q2 * conj q2 = 1) :
    n1 * A12 * (conj p1 * conj w1 * conj q1) * (p2 * w2 * (Complex.I * conj g) * q1)
      + n2 * A12 * (p2 * w2 * q2) * (conj p1 * conj w1 * (-Complex.I * conj g) * conj q2)
    = Complex.I * conj g * A12 * conj p1 * conj w1 * p2 * w2 * (n1 - n2) := by
  linear_combination (Complex.I * conj g * A12 * conj p1 * conj w1 * p2 * w2 * n1) * hq1
    - (Complex.I * conj g * A12 * conj p1 * conj w1 * p2 * w2 * n2) * hq2

/-- Frequency `l`: the two path terms combine to `conj ψ1 ψ2 (A11 - A22)` times a phase factor (`c12 = conj ψ1 ψ2`), with
`|p1| = |w1| = |p2| = |w2| = 1`. -/
theorem high_control_eq (p1 w1 q1 p2 w2 q2 g A11 A22 c12 : ℂ) (hp1 : p1 * conj p1 = 1) (hw1 : w1 * conj w1 = 1)
    (hp2 : p2 * conj p2 = 1) (hw2 : w2 * conj w2 = 1) :
    c12 * A11 * (conj p1 * conj w1 * conj q1) * (p1 * w1 * (Complex.I * g) * q2)
      + c12 * A22 * (p2 * w2 * q2) * (conj p2 * conj w2 * (-Complex.I * g) * conj q1)
    = Complex.I * g * c12 * q2 * conj q1 * (A11 - A22) := by
  linear_combination (Complex.I * g * c12 * q2 * conj q1 * A11 * (w1 * conj w1)) * hp1
    + (Complex.I * g * c12 * q2 * conj q1 * A11) * hw1
    - (Complex.I * g * c12 * q2 * conj q1 * A22 * (w2 * conj w2)) * hp2
    - (Complex.I * g * c12 * q2 * conj q1 * A22) * hw2

/-- The top coefficient's modulus: `|conj(m1 ψ1) A12 m2 ψ2| = |ψ1| |ψ2| |A12|` for unit `m1, m2`. -/
theorem top_coef_norm (m1 m2 ψ1 ψ2 A12 : ℂ) (hm1 : ‖m1‖ = 1) (hm2 : ‖m2‖ = 1) :
    ‖conj (m1 * ψ1) * A12 * (m2 * ψ2)‖ = ‖ψ1‖ * ‖ψ2‖ * ‖A12‖ := by
  simp only [norm_mul, Complex.norm_conj, hm1, hm2]
  ring

/-! ## T13 — disjoint support gives orthogonality, and the private part is the whole top row -/

/-- Rows with disjoint supports are orthogonal (dot product of coordinate vectors). -/
theorem orth_of_disjoint {n : ℕ} (l t : Fin n → ℝ) (h : ∀ j, l j * t j = 0) : ∑ j, l j * t j = 0 :=
  Finset.sum_eq_zero fun j _ => h j

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- If the top row `t` is orthogonal to the lower rows' span `K` and splits as `t = π + p` with `π ∈ K`, `p ∈ Kᗮ`, then `π = 0`:
the private part is the whole top row (private fraction 1). -/
theorem private_eq_self (K : Submodule ℝ P) (t pi p : P) (ht : t ∈ Kᗮ) (hpi : pi ∈ K) (hp : p ∈ Kᗮ) (hsplit : t = pi + p) :
    pi = 0 := by
  have h1 : pi = t - p := by rw [hsplit]; abel
  have h2 : pi ∈ Kᗮ := by rw [h1]; exact Kᗮ.sub_mem ht hp
  have h3 : inner ℝ pi pi = 0 := Submodule.inner_right_of_mem_orthogonal hpi h2
  exact inner_self_eq_zero.mp h3

/-! ## T14 — the end-gate trade-off -/

/-- `n1 = |ψ1|²`, `n2 = |ψ2|²` with `n1 + n2 = 1`; `a = |A12|²`, `r = (A11 - A22)/2` with `a + r² = 1` (eigenvalues ±1).
`|c_E|² = n1 n2 a`, `(control of c_{E-l})² = a (n1 - n2)²`. Then `4 |c_E|² + control² = 1 - r²`. -/
theorem tradeoff_low (n1 n2 a r : ℝ) (hn : n1 + n2 = 1) (ha : a + r ^ 2 = 1) :
    4 * (n1 * n2 * a) + a * (n1 - n2) ^ 2 = 1 - r ^ 2 := by
  have : 4 * (n1 * n2 * a) + a * (n1 - n2) ^ 2 = a * (n1 + n2) ^ 2 := by ring
  rw [this, hn]; linarith

/-- `(control of c_l)² = n1 n2 (2r)²`. Then `4 |c_E|² + control² = 1 - s²` with `s = n1 - n2`. -/
theorem tradeoff_high (n1 n2 a r : ℝ) (hn : n1 + n2 = 1) (ha : a + r ^ 2 = 1) :
    4 * (n1 * n2 * a) + n1 * n2 * (2 * r) ^ 2 = 1 - (n1 - n2) ^ 2 := by
  have e1 : 4 * (n1 * n2 * a) + n1 * n2 * (2 * r) ^ 2 = 4 * (n1 * n2) * (a + r ^ 2) := by ring
  have e2 : 1 - (n1 - n2) ^ 2 = (n1 + n2) ^ 2 - (n1 - n2) ^ 2 := by rw [hn]; ring
  rw [e1, e2, ha]; ring

/-- Identity ends (`n1 = n2`, `r = 0`, so `a = 1`): the top coefficient is maximal (`|c_E|² = 1/4`) and both lower-band controls
vanish — every flip is invisible to first order. -/
theorem identity_ends (n1 n2 a r : ℝ) (hn : n1 + n2 = 1) (hbal : n1 = n2) (hr : r = 0) (ha : a + r ^ 2 = 1) :
    n1 * n2 * a = 1 / 4 ∧ a * (n1 - n2) ^ 2 = 0 ∧ n1 * n2 * (2 * r) ^ 2 = 0 := by
  have ha1 : a = 1 := by rw [hr] at ha; linarith
  have hn1 : n1 = 1 / 2 := by linarith
  have hn2 : n2 = 1 / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ha1, hn1, hn2]; norm_num
  · rw [hbal]; ring
  · rw [hr]; ring

end NoFlipPoint

#print axioms NoFlipPoint.low_control_eq
#print axioms NoFlipPoint.high_control_eq
#print axioms NoFlipPoint.top_coef_norm
#print axioms NoFlipPoint.orth_of_disjoint
#print axioms NoFlipPoint.private_eq_self
#print axioms NoFlipPoint.tradeoff_low
#print axioms NoFlipPoint.tradeoff_high
#print axioms NoFlipPoint.identity_ends
