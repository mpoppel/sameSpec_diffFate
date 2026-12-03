/-
QSPBranch.lean — Lean round 7 (6 Nov 2026): the no-flip identity and its consequences for QSP branches (theory_link note v2, Sec. 3).
Self-contained; imports only Mathlib.

Notation of the note: a(w) = Σ a_k w^k and b(w) = Σ b_k w^k are the Fejér–Riesz factors of a serial circuit (u = z^-E a(z²),
v = z^-E b(z²)); Π is the product of the middle gates' no-flip probabilities; c_E the top Fourier coefficient of f; γ = |c_E|/2.

Formalised:
  * `top_coef`             from |a|² + |b|² ≡ 1 and f = |a|² − |b|² (their w^E-coefficients): c_E = 2 a_E ā_0 and
                           |a_E||a_0| = |b_E||b_0| = |c_E|/2;
  * `pi_eq_four_squares`   Π = |a_0|² + |a_E|² + |b_0|² + |b_E|², from the two no-flip paths (path expansion as hypothesis, see below);
  * `two_squares_eq`       x² + y² = γ (t + 1/t) with t = x/y, γ = x y;
  * `no_flip_identity`     Π = γ (t_a + 1/t_a + t_b + 1/t_b)                                         (Proposition 5.2 of the paper);
  * `add_inv_eq_cosh`, `add_inv_mono`, `abs_signed_sum_le`
                           t + 1/t = 2 cosh(log t) is increasing in |log t|, and |Σ ε_j λ_j| ≤ Σ λ_j: the extreme branches (all
                           signs equal) maximise Π                                                     (Corollary 3.2(i));
  * `extreme_branch_value` with |a_E|² = G (Jensen's formula for the reversed, root-free polynomial, as hypothesis):
                           |a_0|² + |a_E|² = G + γ²/G;
  * `exp_add_exp_ge`, `exp_half_log_four`, `log_one_sub_sq`, `avg_log_one_sub_sq`
                           G₊ + G₋ ≥ 2 exp((L₊+L₋)/2) = exp(L_f/2) with L_f = ∫ log(1 − f²) = log 4 + L₊ + L₋ (the integral identity
                           is proved, with integrability of log((1±f)/2) as hypotheses);
  * `extreme_pi_ge`        assembled: Π ≥ exp(L_f/2) at an extreme branch;
  * `flip_energy_bound`    Σ_l log 1/(1 − q_l) ≤ −L_f/2 whenever Π = ∏(1 − q_l) ≥ exp(L_f/2)             (Corollary 3.2(ii));
  * `flip_le_energy`, `energy_le_ratio`  q ≤ log 1/(1−q) ≤ q/(1−q);
  * `mean_over_signs`      the average of exp(Σ ε_j λ_j) over all 2^n sign patterns is ∏ cosh λ_j;
  * `prod_cosh_le_cosh_sum` ∏ cosh λ_j ≤ cosh Σ λ_j for λ ≥ 0                                         (Corollary 3.3(i));
  * `add_inv_ge_two`, `pi_ge_floor`  t + 1/t ≥ 2, hence Π ≥ 4γ = 2|c_E|                               (Corollary 3.3(ii)).

Hypotheses taken from outside (stated where used): the path expansion of the extreme coefficients of φ (the w^E- and w^0-coefficients
come only from the two no-flip paths), Jensen's formula for a polynomial without zeros in the unit disc, and the factorisation of the
extreme coefficients of a by its roots (|a_0| = |a_E| ∏|ζ_j|). The branch count (Proposition 5.5, argument principle) is in `BranchCount`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open ComplexConjugate Real

noncomputable section

namespace QSPBranch

/-! ## The no-flip identity -/

/-- The `w^E`-coefficients of `|a|² + |b|² ≡ 1` and of `f = |a|² − |b|²`. -/
theorem top_coef (aE a0 bE b0 cE : ℂ) (h1 : aE * conj a0 + bE * conj b0 = 0)
    (h2 : cE = aE * conj a0 - bE * conj b0) :
    cE = 2 * (aE * conj a0) ∧ ‖aE‖ * ‖a0‖ = ‖cE‖ / 2 ∧ ‖bE‖ * ‖b0‖ = ‖cE‖ / 2 := by
  have hc : cE = 2 * (aE * conj a0) := by linear_combination h2 - h1
  have hb : bE * conj b0 = -(aE * conj a0) := by linear_combination h1
  have hnc : ‖cE‖ = 2 * (‖aE‖ * ‖a0‖) := by
    rw [hc, norm_mul, norm_mul, Complex.norm_conj]; norm_num
  have hnb : ‖bE‖ * ‖b0‖ = ‖aE‖ * ‖a0‖ := by
    have := congrArg norm hb
    rwa [norm_mul, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_conj] at this
  refine ⟨hc, by linarith, by linarith⟩

/-- The two no-flip paths. Path expansion (hypothesis, by hand in the note): `‖φ_E‖² = Pm s₁`, `‖φ_{−E}‖² = Pm s₀` with
`s₀ + s₁ = 1` (the input's weights on the two encoding basis states); `H` maps `φ_{±E}` to `(a_E, b_E)` and `(a_0, b_0)`. -/
theorem pi_eq_four_squares (Pm s0 s1 nA0 nAE nB0 nBE : ℝ) (hE : nAE ^ 2 + nBE ^ 2 = Pm * s1)
    (h0 : nA0 ^ 2 + nB0 ^ 2 = Pm * s0) (hs : s0 + s1 = 1) :
    Pm = nA0 ^ 2 + nAE ^ 2 + nB0 ^ 2 + nBE ^ 2 := by
  have : Pm * s0 + Pm * s1 = Pm := by rw [← mul_add, hs, mul_one]
  linarith

/-- `x² + y² = γ (t + 1/t)` with `γ = x y`, `t = x / y`. -/
theorem two_squares_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 + y ^ 2 = (x * y) * (x / y + (x / y)⁻¹) := by
  field_simp

/-- **No-flip identity** (Proposition 5.2): `Pm = γ (t_a + 1/t_a + t_b + 1/t_b)`. -/
theorem no_flip_identity (Pm s0 s1 nA0 nAE nB0 nBE γ : ℝ) (hA0 : 0 < nA0) (hAE : 0 < nAE) (hB0 : 0 < nB0) (hBE : 0 < nBE)
    (hE : nAE ^ 2 + nBE ^ 2 = Pm * s1) (h0 : nA0 ^ 2 + nB0 ^ 2 = Pm * s0) (hs : s0 + s1 = 1)
    (hγa : nAE * nA0 = γ) (hγb : nBE * nB0 = γ) :
    Pm = γ * ((nAE / nA0 + (nAE / nA0)⁻¹) + (nBE / nB0 + (nBE / nB0)⁻¹)) := by
  rw [pi_eq_four_squares Pm s0 s1 nA0 nAE nB0 nBE hE h0 hs]
  have ha := two_squares_eq hAE hA0
  have hb := two_squares_eq hBE hB0
  rw [hγa] at ha; rw [hγb] at hb
  linarith

/-! ## Extreme branches maximise Pm -/

theorem add_inv_eq_cosh {t : ℝ} (ht : 0 < t) : t + t⁻¹ = 2 * cosh (log t) := by
  rw [cosh_log ht]; ring

/-- `t + 1/t` is increasing in `|log t|`. -/
theorem add_inv_mono {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (h : |log t'| ≤ |log t|) :
    t' + t'⁻¹ ≤ t + t⁻¹ := by
  rw [add_inv_eq_cosh ht, add_inv_eq_cosh ht']
  have := cosh_le_cosh.mpr h
  linarith

/-- `|Σ ε_j λ_j| ≤ Σ λ_j` for signs `|ε_j| ≤ 1` and `λ_j ≥ 0`, with equality at constant signs. -/
theorem abs_signed_sum_le {n : ℕ} (ε lam : Fin n → ℝ) (hε : ∀ j, |ε j| ≤ 1) (hlam : ∀ j, 0 ≤ lam j) :
    |∑ j, ε j * lam j| ≤ ∑ j, lam j := by
  calc |∑ j, ε j * lam j| ≤ ∑ j, |ε j * lam j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, lam j := by
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_of_nonneg (hlam j)]
      exact mul_le_of_le_one_left (hlam j) (hε j)

/-- At an extreme branch, Jensen's formula gives `|a_E|² = G` (hypothesis `hG`); with `|a_E||a_0| = γ`:
`|a_0|² + |a_E|² = G + γ²/G`. -/
theorem extreme_branch_value {nA0 nAE γ G : ℝ} (hAE : 0 < nAE) (hγ : nAE * nA0 = γ) (hG : nAE ^ 2 = G) :
    nA0 ^ 2 + nAE ^ 2 = G + γ ^ 2 / G := by
  have hG0 : G ≠ 0 := by rw [← hG]; positivity
  rw [← hG, ← hγ]
  field_simp
  ring

/-! ## The E-independent bound on the total flip -/

theorem exp_add_exp_ge (Lp Lm : ℝ) : 2 * exp ((Lp + Lm) / 2) ≤ exp Lp + exp Lm := by
  have h := sq_nonneg (exp (Lp / 2) - exp (Lm / 2))
  have e1 : exp (Lp / 2) ^ 2 = exp Lp := by rw [← exp_nat_mul]; ring_nf
  have e2 : exp (Lm / 2) ^ 2 = exp Lm := by rw [← exp_nat_mul]; ring_nf
  have e3 : exp (Lp / 2) * exp (Lm / 2) = exp ((Lp + Lm) / 2) := by rw [← exp_add]; ring_nf
  nlinarith [e1, e2, e3]

theorem exp_half_log_four (L : ℝ) : 2 * exp (L / 2) = exp ((log 4 + L) / 2) := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [h4, show (2 * log 2 + L) / 2 = log 2 + L / 2 by ring, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Pointwise: `log(1 − f²) = log 4 + log((1+f)/2) + log((1−f)/2)` for `|f| < 1`. -/
theorem log_one_sub_sq {f : ℝ} (hf : |f| < 1) :
    log (1 - f ^ 2) = log 4 + log ((1 + f) / 2) + log ((1 - f) / 2) := by
  have hp : 0 < (1 + f) / 2 := by have := neg_abs_le f; linarith [abs_lt.mp hf]
  have hm : 0 < (1 - f) / 2 := by linarith [abs_lt.mp hf]
  rw [← log_mul (by norm_num) hp.ne', ← log_mul (by positivity) hm.ne']
  congr 1; ring

/-- The integral identity `∫ log(1 − f²) = 2π log 4 + ∫ log((1+f)/2) + ∫ log((1−f)/2)` over one period. -/
theorem avg_log_one_sub_sq (f : ℝ → ℝ) (hf : ∀ x, |f x| < 1)
    (hp : IntervalIntegrable (fun x => log ((1 + f x) / 2)) MeasureTheory.volume 0 (2 * π))
    (hm : IntervalIntegrable (fun x => log ((1 - f x) / 2)) MeasureTheory.volume 0 (2 * π)) :
    ∫ x in (0 : ℝ)..(2 * π), log (1 - f x ^ 2) =
      2 * π * log 4 + (∫ x in (0 : ℝ)..(2 * π), log ((1 + f x) / 2)) + ∫ x in (0 : ℝ)..(2 * π), log ((1 - f x) / 2) := by
  have hpt : (fun x => log (1 - f x ^ 2)) = fun x => (log 4 + log ((1 + f x) / 2)) + log ((1 - f x) / 2) := by
    funext x; exact log_one_sub_sq (hf x)
  rw [hpt, intervalIntegral.integral_add ((intervalIntegrable_const).add hp) hm,
    intervalIntegral.integral_add intervalIntegrable_const hp, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- **Corollary 3.2(ii), assembled.** At an extreme branch (Jensen: `|a_E|² = exp L₊`, `|b_E|² = exp L₋`, with `L_± = ∫ log g_±`
over one period, normalised), `Π ≥ exp(L_f/2)` where `L_f = log 4 + L₊ + L₋ = ∫ log(1 − f²)` (see `avg_log_one_sub_sq`). -/
theorem extreme_pi_ge {nA0 nAE nB0 nBE γ Lp Lm Lf Pm : ℝ} (hAE : 0 < nAE) (hBE : 0 < nBE) (hγa : nAE * nA0 = γ)
    (hγb : nBE * nB0 = γ) (hGa : nAE ^ 2 = exp Lp) (hGb : nBE ^ 2 = exp Lm)
    (hPm : Pm = nA0 ^ 2 + nAE ^ 2 + nB0 ^ 2 + nBE ^ 2) (hLf : Lf = log 4 + Lp + Lm) : exp (Lf / 2) ≤ Pm := by
  have ha := extreme_branch_value hAE hγa hGa
  have hb := extreme_branch_value hBE hγb hGb
  have h1 := exp_add_exp_ge Lp Lm
  have h2 := exp_half_log_four (Lp + Lm)
  have hga : 0 ≤ γ ^ 2 / exp Lp := by positivity
  have hgb : 0 ≤ γ ^ 2 / exp Lm := by positivity
  rw [hLf, show log 4 + Lp + Lm = log 4 + (Lp + Lm) by ring, ← h2]
  linarith

theorem flip_le_energy {q : ℝ} (_h0 : 0 ≤ q) (h1 : q < 1) : q ≤ log (1 - q)⁻¹ := by
  rw [log_inv]
  have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - q)
  linarith

theorem energy_le_ratio {q : ℝ} (_h0 : 0 ≤ q) (h1 : q < 1) : log (1 - q)⁻¹ ≤ q / (1 - q) := by
  have hpos : (0 : ℝ) < (1 - q)⁻¹ := inv_pos.mpr (by linarith)
  have := log_le_sub_one_of_pos hpos
  have hq : (1 : ℝ) - q ≠ 0 := (by linarith : (0 : ℝ) < 1 - q).ne'
  have e : (1 - q)⁻¹ - 1 = q / (1 - q) := by rw [eq_div_iff hq, sub_mul, inv_mul_cancel₀ hq]; ring
  linarith

/-- **Corollary 3.2(ii).** If `Pm = ∏(1 − q_l) ≥ exp(L_f/2)`, the total flip energy is at most `−L_f/2`. -/
theorem flip_energy_bound {n : ℕ} (q : Fin n → ℝ) (_h0 : ∀ l, 0 ≤ q l) (h1 : ∀ l, q l < 1) (Lf : ℝ)
    (hPi : exp (Lf / 2) ≤ ∏ l, (1 - q l)) :
    ∑ l, log (1 - q l)⁻¹ ≤ -(Lf / 2) := by
  have hpos : ∀ l ∈ Finset.univ, (1 - q l) ≠ 0 := fun l _ => by have := h1 l; linarith
  have hprod : 0 < ∏ l, (1 - q l) := Finset.prod_pos (fun l _ => by have := h1 l; linarith)
  have hsum : ∑ l, log (1 - q l)⁻¹ = -log (∏ l, (1 - q l)) := by
    rw [log_prod hpos, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => log_inv _)
  rw [hsum, neg_le_neg_iff, le_log_iff_exp_le hprod]
  exact hPi

/-! ## Random branches -/

/-- The average of `exp(Σ_j ε_j λ_j)` over all `2^n` sign patterns equals `∏_j cosh λ_j`. -/
theorem mean_over_signs {n : ℕ} (lam : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, exp (∑ j, (if ε j then lam j else -lam j))) / 2 ^ n = ∏ j, cosh (lam j) := by
  have h1 : ∀ ε : Fin n → Bool, exp (∑ j, (if ε j then lam j else -lam j)) =
      ∏ j, exp (if ε j then lam j else -lam j) := fun ε => exp_sum _ _
  simp_rw [h1]
  have h2 : ∑ ε : Fin n → Bool, ∏ j, exp (if ε j then lam j else -lam j) =
      ∏ j, ∑ b : Bool, exp (if b then lam j else -lam j) := by
    rw [← Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun j b => exp (if b then lam j else -lam j)),
      Fintype.piFinset_univ]
  rw [h2]
  have h3 : ∀ j, ∑ b : Bool, exp (if b then lam j else -lam j) = 2 * cosh (lam j) := by
    intro j; rw [Fintype.sum_bool, cosh_eq]; simp; ring
  simp_rw [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- `∏ cosh λ_j ≤ cosh Σ λ_j` for nonnegative `λ_j`. -/
theorem prod_cosh_le_cosh_sum {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (hlam : ∀ j ∈ s, 0 ≤ lam j) :
    ∏ j ∈ s, cosh (lam j) ≤ cosh (∑ j ∈ s, lam j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, cosh_add]
    have hlami : 0 ≤ lam i := hlam i (Finset.mem_insert_self i s)
    have hlams : ∀ j ∈ s, 0 ≤ lam j := fun j hj => hlam j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑ j ∈ s, lam j := Finset.sum_nonneg hlams
    have ih' := ih hlams
    have hci : 0 ≤ cosh (lam i) := (cosh_pos _).le
    have hsi : 0 ≤ sinh (lam i) := sinh_nonneg_iff.mpr hlami
    have hsS : 0 ≤ sinh (∑ j ∈ s, lam j) := sinh_nonneg_iff.mpr hS
    nlinarith [mul_le_mul_of_nonneg_left ih' hci, mul_nonneg hsi hsS]

theorem add_inv_ge_two {t : ℝ} (ht : 0 < t) : 2 ≤ t + t⁻¹ := by
  rw [add_inv_eq_cosh ht]; have := one_le_cosh (log t); linarith

/-- **Corollary 3.3(ii)**: every realisation has `Pm ≥ 4γ = 2|c_E|`. -/
theorem pi_ge_floor {Pm γ ta tb : ℝ} (hγ : 0 ≤ γ) (ha : 0 < ta) (hb : 0 < tb)
    (hPi : Pm = γ * ((ta + ta⁻¹) + (tb + tb⁻¹))) : 4 * γ ≤ Pm := by
  rw [hPi]
  have := add_inv_ge_two ha; have := add_inv_ge_two hb
  nlinarith

end QSPBranch

#print axioms QSPBranch.top_coef
#print axioms QSPBranch.no_flip_identity
#print axioms QSPBranch.add_inv_mono
#print axioms QSPBranch.abs_signed_sum_le
#print axioms QSPBranch.extreme_branch_value
#print axioms QSPBranch.exp_add_exp_ge
#print axioms QSPBranch.avg_log_one_sub_sq
#print axioms QSPBranch.extreme_pi_ge
#print axioms QSPBranch.flip_energy_bound
#print axioms QSPBranch.mean_over_signs
#print axioms QSPBranch.prod_cosh_le_cosh_sum
#print axioms QSPBranch.pi_ge_floor
