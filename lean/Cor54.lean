/-
Cor54.lean — Corollary 5.4 for the circuit (round 1, 20 Nov 2026; written by Claude without a compiler).

The paper (Section 5.2): the roots of w^E (1 + f)/2 come in pairs (r_j, 1/r̄_j) with |r_j| ≤ 1, a takes one root of each pair,
λ_j = log(1/|r_j|), ε_j = +1 when a takes the inner root, and log t_a = Σ_j ε_j λ_j; likewise for b. Corollary 5.4:
  (i)  over branches with independent fair signs, E Π = 2γ (∏_j cosh λ^a_j + ∏_j cosh λ^b_j);
  (ii) every realisation has Π ≥ 2|c_E|, with equality iff t_a = t_b = 1.

Here, for any unitary circuit W with c_E ≠ 0 realising f, and any listing ζ of the roots of its a (and of its b):
  * `pairs_eq`, `pairs_choice`, `branch_complete`   every circuit with the same f has, for a, one root of each pair {ζ_j, 1/ζ̄_j}
                    (with multiplicity), so its roots are `pick ε_j ζ_j` for a sign vector ε (`pick true` = the inner root r_j);
                    likewise for b; and it has the same c_E (`cE_eq_of_f`, Fourier uniqueness);
  * `branch_exists`  every pair of sign vectors is realised by a unitary circuit with the same f (under the cited GQSP theorem);
  * `pi_branch`      on the branch (εa, εb): Π = γ (2 cosh Σ_j ε^a_j λ^a_j + 2 cosh Σ_j ε^b_j λ^b_j), λ_j = log (1/|r_j|) (`lam`);
  * `mean_two`       the mean over all 2^E · 2^E sign vectors is 2γ (∏ cosh λ^a_j + ∏ cosh λ^b_j);
  * `cor54_i`        **Corollary 5.4(i)**: the three statements together;
  * `pi_ge_floor_circuit`, `pi_eq_floor_iff`   **Corollary 5.4(ii)**, with t_a = |a_E|/|a_0| as in Proposition 5.2;
  * `cor54_i_RX`, `pi_ge_floor_RX`, `pi_eq_floor_iff_RX`   the same for the paper's circuit (R_X encodings, `FrameLink`).
-/
import Mathlib
import PhaseLocking
import PathStructure
import PathExpansion
import InitProduct
import TopCoef
import QSPBranch
import RootFactor
import JensenCircuit
import JensenBranch
import ExtremeMax
import Realise
import FrameLink
import FrameLink2

open Finset PathStructure PathExpansion Polynomial JensenCircuit

noncomputable section

namespace Cor54

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Root flips and the sign of a root choice -/

/-- The flip `z ↦ 1/z̄`. -/
def flipC (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

/-- The inner root `r` of the pair `{z, 1/z̄}` (`|r| ≤ 1`). -/
def inner (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else flipC z

/-- `λ = log (1/|r|)` for the pair of `z`. -/
def lam (z : ℂ) : ℝ := -Real.log ‖inner z‖

/-- The root taken from the pair of `z`: the inner one for `true` (ε = +1), the outer one for `false` (ε = −1). -/
def pick (b : Bool) (z : ℂ) : ℂ := if b then inner z else flipC (inner z)

/-- `Σ_j ε_j λ_j`. -/
def sgnSum {n : ℕ} (lm : Fin n → ℝ) (ε : Fin n → Bool) : ℝ := ∑ j, if ε j then lm j else -lm j

lemma flipC_flipC (z : ℂ) : flipC (flipC z) = z := by
  simp [flipC]

lemma norm_flipC (z : ℂ) : ‖flipC z‖ = ‖z‖⁻¹ := by
  simp [flipC]

lemma flipC_ne {z : ℂ} (hz : z ≠ 0) : flipC z ≠ 0 := by
  simp [flipC, hz]

lemma flipC_eq_self {z : ℂ} (h : ‖z‖ = 1) : flipC z = z := by
  have e : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
  unfold flipC
  exact (eq_inv_of_mul_eq_one_left e).symm

lemma inner_ne {z : ℂ} (hz : z ≠ 0) : inner z ≠ 0 := by
  unfold inner
  split_ifs
  · exact hz
  · exact flipC_ne hz

lemma pick_ne (b : Bool) {z : ℂ} (hz : z ≠ 0) : pick b z ≠ 0 := by
  cases b
  · show flipC (inner z) ≠ 0
    exact flipC_ne (inner_ne hz)
  · show inner z ≠ 0
    exact inner_ne hz

lemma norm_inner_le (z : ℂ) (hz : z ≠ 0) : ‖inner z‖ ≤ 1 := by
  unfold inner
  split_ifs with h
  · exact h
  · rw [norm_flipC]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hm : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hpos.ne'
    have hi : 0 < ‖z‖⁻¹ := inv_pos.mpr hpos
    push_neg at h
    nlinarith

/-- `λ ≥ 0`. -/
lemma lam_nonneg (z : ℂ) (hz : z ≠ 0) : 0 ≤ lam z := by
  unfold lam
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (norm_inner_le z hz))

/-- `−log |pick ε z| = ε λ`. -/
lemma log_pick (b : Bool) (z : ℂ) : Real.log ‖pick b z‖ = -(if b then lam z else -lam z) := by
  cases b <;> simp [pick, lam, norm_flipC, Real.log_inv]

lemma pick_cases (b : Bool) (z : ℂ) : pick b z = z ∨ pick b z = flipC z := by
  cases b <;> by_cases h : ‖z‖ ≤ 1 <;> simp [pick, inner, h, flipC_flipC]

/-- A root taken from the pair of `z` is `pick ε z` for the sign `ε = [|c| ≤ 1]`. -/
lemma pick_of_choice (c z : ℂ) (hz : z ≠ 0) (hc : c = z ∨ c = flipC z) : pick (decide (‖c‖ ≤ 1)) z = c := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hm : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hpos.ne'
  have hi : 0 < ‖z‖⁻¹ := inv_pos.mpr hpos
  rcases hc with hc | hc <;> rw [hc]
  · by_cases h : ‖z‖ ≤ 1
    · simp [pick, inner, h]
    · simp [pick, inner, h, flipC_flipC]
  · rw [norm_flipC]
    by_cases h : ‖z‖ ≤ 1
    · rcases h.lt_or_eq with h1 | h1
      · have h2 : ¬ (‖z‖⁻¹ ≤ 1) := by
          intro h3
          nlinarith
        simp [pick, inner, h, h2]
      · have h2 : ‖z‖⁻¹ ≤ 1 := by rw [h1]; simp
        simp [pick, inner, h, h2, flipC_eq_self h1]
    · have h2 : ‖z‖⁻¹ ≤ 1 := by
        push_neg at h
        nlinarith
      simp [pick, inner, h, h2]

/-- `∏_j |pick ε_j ζ_j| = exp(−Σ_j ε_j λ_j)`. -/
lemma prod_pick {n : ℕ} (ζ : Fin n → ℂ) (ε : Fin n → Bool) (hne : ∀ j, pick (ε j) (ζ j) ≠ 0) :
    ∏ j, ‖pick (ε j) (ζ j)‖ = Real.exp (-sgnSum (fun j => lam (ζ j)) ε) := by
  unfold sgnSum
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  show ‖pick (ε j) (ζ j)‖ = Real.exp (-(if ε j then lam (ζ j) else -lam (ζ j)))
  rw [← log_pick (ε j) (ζ j), Real.exp_log (norm_pos_iff.mpr (hne j))]

/-! ## Means over signs -/

/-- The mean of `2 cosh Σ_j ε_j λ_j` over all sign vectors is `2 ∏_j cosh λ_j`. -/
lemma mean_cosh {n : ℕ} (lm : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, 2 * Real.cosh (sgnSum lm ε)) / 2 ^ n = 2 * ∏ j, Real.cosh (lm j) := by
  have h1 := QSPBranch.mean_over_signs lm
  have h2 := QSPBranch.mean_over_signs (fun j => -lm j)
  simp only [Real.cosh_neg] at h2
  have e : ∀ ε : Fin n → Bool, 2 * Real.cosh (sgnSum lm ε) =
      Real.exp (∑ j, if ε j then lm j else -lm j) + Real.exp (∑ j, if ε j then -lm j else - -lm j) := by
    intro ε
    have hn : (∑ j, if ε j then -lm j else - -lm j) = -(∑ j, if ε j then lm j else -lm j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [hn, Real.cosh_eq, sgnSum]
    ring
  rw [Finset.sum_congr rfl fun ε _ => e ε, Finset.sum_add_distrib, add_div, h1, h2]
  ring

/-- The mean over independent fair signs for `a` and `b`. -/
lemma mean_two {n : ℕ} (la lb : Fin n → ℝ) (g : ℝ) :
    (∑ εa : Fin n → Bool, ∑ εb : Fin n → Bool,
        g * (2 * Real.cosh (sgnSum la εa) + 2 * Real.cosh (sgnSum lb εb))) / (2 ^ n * 2 ^ n) =
      2 * g * (∏ j, Real.cosh (la j) + ∏ j, Real.cosh (lb j)) := by
  have hA := mean_cosh la
  have hB := mean_cosh lb
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [div_eq_iff h2] at hA hB
  have key : ∀ (P Q : (Fin n → Bool) → ℝ), ∑ εa : Fin n → Bool, ∑ εb : Fin n → Bool, g * (P εa + Q εb) =
      g * ((2 : ℝ) ^ n * ∑ εa, P εa) + g * ((2 : ℝ) ^ n * ∑ εb, Q εb) := by
    intro P Q
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have k := key (fun εa => 2 * Real.cosh (sgnSum la εa)) (fun εb => 2 * Real.cosh (sgnSum lb εb))
  beta_reduce at k
  rw [k, hA, hB, div_eq_iff (mul_ne_zero h2 h2)]
  ring

/-! ## Polynomials from their roots -/

lemma mem_ofFn {n : ℕ} (c : Fin n → ℂ) (j : Fin n) : c j ∈ (List.ofFn c : Multiset ℂ) := by
  simp

lemma eval_split (K : ℂ) {n : ℕ} (c : Fin n → ℂ) (w : ℂ) :
    (C K * ((List.ofFn c : Multiset ℂ).map fun z => X - C z).prod).eval w = K * ∏ j, (w - c j) := by
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
    List.prod_ofFn]
  simp

/-- Every multiset of roots has a listing. -/
lemma exists_enum (p : ℂ[X]) (n : ℕ) (h : Multiset.card p.roots = n) :
    ∃ ζ : Fin n → ℂ, p.roots = (List.ofFn ζ : Multiset ℂ) := by
  subst h
  refine ⟨fun j => p.roots.toList[j.1]'(by simpa using j.2), ?_⟩
  conv_lhs => rw [← Multiset.coe_toList p.roots]
  congr 1
  exact List.ext_getElem (by simp) (fun m h1 h2 => by simp)

/-- On the unit circle, `|w − z| / √|z|` is the same for `z` and `1/z̄`. -/
lemma factor_norm (w z c : ℂ) (hw : ‖w‖ = 1) (hz : z ≠ 0) (hc : c = z ∨ c = flipC z) :
    Real.sqrt ‖z‖ / Real.sqrt ‖c‖ * ‖w - c‖ = ‖w - z‖ := by
  rcases hc with hc | hc <;> rw [hc]
  · rw [div_self (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)).ne', one_mul]
  · rw [Realise.flip_abs w z hw hz, norm_flipC, Real.sqrt_inv, div_inv_eq_mul, Real.mul_self_sqrt (norm_nonneg _)]
    try rfl

/-- **Any root choice from the pairs of `p`, with the modulus of `p` on the unit circle.** -/
lemma rebranch (p : ℂ[X]) (hp : p ≠ 0) {n : ℕ} (ζ c : Fin n → ℂ) (hz : p.roots = (List.ofFn ζ : Multiset ℂ))
    (hz0 : ∀ j, ζ j ≠ 0) (hc : ∀ j, c j = ζ j ∨ c j = flipC (ζ j)) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧ q.roots = (List.ofFn c : Multiset ℂ) ∧
      ∀ w : ℂ, ‖w‖ = 1 → ‖q.eval w‖ = ‖p.eval w‖ := by
  have hcard : Multiset.card p.roots = p.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hpf : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j
    rcases hc j with h | h <;> rw [h]
    · exact hz0 j
    · exact flipC_ne (hz0 j)
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = ∏ j, Real.sqrt ‖ζ j‖ / Real.sqrt ‖c j‖ := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hr_def]
    exact Finset.prod_pos fun j _ =>
      div_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hz0 j))) (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hc0 j)))
  have hK : p.leadingCoeff * (r : ℂ) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (Complex.ofReal_ne_zero.mpr hr.ne')
  refine ⟨C (p.leadingCoeff * (r : ℂ)) * ((List.ofFn c : Multiset ℂ).map fun z => X - C z).prod, ?_, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, List.length_ofFn]
  · rw [roots_C_mul _ hK, roots_multiset_prod_X_sub_C]
  · intro w hw
    conv_rhs => rw [← hpf, hz]
    rw [eval_split, eval_split, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, Complex.norm_of_nonneg hr.le,
      mul_assoc, hr_def, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => factor_norm w (ζ j) (c j) hw (hz0 j) (hc j)

/-! ## The pairs are fixed by the modulus on the circle -/

/-- On `|w| = 1`: `w · conj(w − z) = −z̄ (w − 1/z̄)`. -/
lemma circ_conj (w z : ℂ) (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    w * starRingEnd ℂ (w - z) = -starRingEnd ℂ z * (w - flipC z) := by
  have hw' : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have hcz : starRingEnd ℂ z ≠ 0 := (_root_.map_ne_zero _).mpr hz
  have h1 : starRingEnd ℂ z * (starRingEnd ℂ z)⁻¹ = 1 := mul_inv_cancel₀ hcz
  unfold flipC
  rw [map_sub]
  linear_combination hw' - h1

lemma conj_prod_circle (w : ℂ) (hw : ‖w‖ = 1) (M : Multiset ℂ) (hM : ∀ z ∈ M, z ≠ 0) :
    w ^ Multiset.card M * starRingEnd ℂ ((M.map fun z => X - C z).prod.eval w) =
      (M.map fun z => -starRingEnd ℂ z).prod * ((M.map flipC).map fun z => X - C z).prod.eval w := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ≠ 0 := hM a (by simp)
    have ih' := ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz))
    have hc := circ_conj w a hw ha
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, pow_succ]
    simp only [eval_sub, eval_X, eval_C]
    linear_combination (w ^ Multiset.card M * starRingEnd ℂ ((M.map fun z => X - C z).prod.eval w)) * hc +
      (-starRingEnd ℂ a * (w - flipC a)) * ih'

/-- `T_p = p · p*`, written through the roots: its roots are those of `p` and their flips. -/
def Tp (p : ℂ[X]) : ℂ[X] :=
  C (p.leadingCoeff * starRingEnd ℂ p.leadingCoeff * (p.roots.map fun z => -starRingEnd ℂ z).prod) *
    ((p.roots + p.roots.map flipC).map fun z => X - C z).prod

lemma Tp_eval (p : ℂ[X]) (h0 : ∀ z ∈ p.roots, z ≠ 0) (w : ℂ) (hw : ‖w‖ = 1) :
    (Tp p).eval w = w ^ p.natDegree * ((‖p.eval w‖ ^ 2 : ℝ) : ℂ) := by
  have hcard : Multiset.card p.roots = p.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hcj := conj_prod_circle w hw p.roots h0
  rw [hcard] at hcj
  have hpe : p.eval w = p.leadingCoeff * (p.roots.map fun a => X - C a).prod.eval w := by
    conv_lhs => rw [← hp]
    rw [eval_mul, eval_C]
  have hns : ((‖p.eval w‖ ^ 2 : ℝ) : ℂ) = p.eval w * starRingEnd ℂ (p.eval w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hns, hpe, map_mul]
  unfold Tp
  rw [eval_mul, eval_C, Multiset.map_add, Multiset.prod_add, eval_mul]
  linear_combination (-(p.leadingCoeff * starRingEnd ℂ p.leadingCoeff *
    (p.roots.map fun a => X - C a).prod.eval w)) * hcj

lemma Tp_roots (p : ℂ[X]) (hp : p ≠ 0) (h0 : ∀ z ∈ p.roots, z ≠ 0) :
    (Tp p).roots = p.roots + p.roots.map flipC := by
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hK : p.leadingCoeff * starRingEnd ℂ p.leadingCoeff * (p.roots.map fun z => -starRingEnd ℂ z).prod ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hl ((_root_.map_ne_zero _).mpr hl)) (Multiset.prod_ne_zero ?_)
    intro hm
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.mp hm
    exact h0 z hz (by simpa using hz0)
  unfold Tp
  rw [roots_C_mul _ hK, roots_multiset_prod_X_sub_C]

/-- **Two polynomials with the same modulus on the unit circle (degree, no root at 0) have the same root pairs.** -/
lemma pairs_eq (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (h0p : ∀ z ∈ p.roots, z ≠ 0) (h0q : ∀ z ∈ q.roots, z ≠ 0)
    (hdeg : p.natDegree = q.natDegree)
    (heq : ∀ x : ℝ, ‖p.eval (Complex.exp (x * Complex.I))‖ ^ 2 = ‖q.eval (Complex.exp (x * Complex.I))‖ ^ 2) :
    p.roots + p.roots.map flipC = q.roots + q.roots.map flipC := by
  rw [← Tp_roots p hp h0p, ← Tp_roots q hq h0q,
    Realise.poly_eq_of_circle (Tp p) (Tp q) (fun x => by
      rw [Tp_eval p h0p _ (Complex.norm_exp_ofReal_mul_I x), Tp_eval q h0q _ (Complex.norm_exp_ofReal_mul_I x), hdeg,
        heq x])]

/-- **One root from each pair.** If `M ∪ flip M = Z ∪ flip Z` (multisets), then `M` takes one element of each pair `{ζ_j, 1/ζ̄_j}`. -/
theorem pairs_choice : ∀ (n : ℕ) (ζ : Fin n → ℂ) (M : Multiset ℂ),
    M + M.map flipC = (List.ofFn ζ : Multiset ℂ) + (List.ofFn ζ : Multiset ℂ).map flipC →
    ∃ σ : Fin n → Bool, M = (List.ofFn (fun j => if σ j then ζ j else flipC (ζ j)) : Multiset ℂ)
  | 0, ζ, M, h => by
    refine ⟨Fin.elim0, ?_⟩
    simp only [List.ofFn_zero, Multiset.coe_nil, Multiset.map_zero, add_zero] at h ⊢
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
    exact Multiset.card_eq_zero.mp (by omega)
  | n + 1, ζ, M, h => by
    rw [List.ofFn_succ, ← Multiset.cons_coe] at h
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] at h
    have hmem : ζ 0 ∈ M + M.map flipC := by rw [h]; simp
    rcases Multiset.mem_add.mp hmem with hm | hm
    · obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hm
      simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨σ', hσ'⟩ := pairs_choice n (fun i => ζ i.succ) M' h
      refine ⟨Fin.cons true σ', ?_⟩
      rw [hσ', List.ofFn_succ, ← Multiset.cons_coe]
      simp
    · obtain ⟨y, hy, hyeq⟩ := Multiset.mem_map.mp hm
      have hy' : y = flipC (ζ 0) := by rw [← hyeq, flipC_flipC]
      rw [hy'] at hy
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hy
      simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, flipC_flipC] at h
      rw [Multiset.cons_swap (flipC (ζ 0)) (ζ 0)] at h
      simp only [Multiset.cons_inj_right] at h
      obtain ⟨σ', hσ'⟩ := pairs_choice n (fun i => ζ i.succ) M' h
      refine ⟨Fin.cons false σ', ?_⟩
      rw [hσ', List.ofFn_succ, ← Multiset.cons_coe]
      simp

/-- With the same pairs, the roots of `p` are `pick ε_j ζ_j` for a sign vector `ε`. -/
lemma side_choice (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (h0p : ∀ z ∈ p.roots, z ≠ 0) (h0q : ∀ z ∈ q.roots, z ≠ 0)
    (hdeg : p.natDegree = q.natDegree)
    (heq : ∀ x : ℝ, ‖p.eval (Complex.exp (x * Complex.I))‖ ^ 2 = ‖q.eval (Complex.exp (x * Complex.I))‖ ^ 2)
    {n : ℕ} (ζ : Fin n → ℂ) (hz : q.roots = (List.ofFn ζ : Multiset ℂ)) :
    ∃ ε : Fin n → Bool, p.roots = (List.ofFn (fun j => pick (ε j) (ζ j)) : Multiset ℂ) := by
  have hpairs := pairs_eq p q hp hq h0p h0q hdeg heq
  rw [hz] at hpairs
  obtain ⟨σ, hσ⟩ := pairs_choice n ζ p.roots hpairs
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j => h0q (ζ j) (by rw [hz]; exact mem_ofFn ζ j)
  refine ⟨fun j => decide (‖(if σ j then ζ j else flipC (ζ j))‖ ≤ 1), ?_⟩
  rw [hσ]
  refine congrArg (fun f : Fin n → ℂ => (List.ofFn f : Multiset ℂ)) (funext fun j => ?_)
  refine (pick_of_choice _ _ (hζ0 j) ?_).symm
  by_cases h : σ j = true <;> simp [h]

/-! ## Fourier uniqueness: f fixes c_E -/

def fpoly (N : ℕ) (d : ℤ → ℂ) : ℂ[X] := ∑ n ∈ Finset.range (2 * N + 1), C (d ((n : ℤ) - N)) * X ^ n

lemma fpoly_eval (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    (fpoly N d).eval (Complex.exp (x * Complex.I)) =
      Complex.exp (Complex.I * (N : ℂ) * x) *
        ∑ ω ∈ Finset.Icc (-(N : ℤ)) N, d ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
  unfold fpoly
  rw [eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ) - N) (fun ω : ℤ => (ω + N).toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hn ⊢
    omega
  · intro ω hω
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hω ⊢
    have h0 : 0 ≤ ω + N := by omega
    have := Int.toNat_of_nonneg h0
    omega
  · intro n _
    simp
  · intro ω hω
    simp only [Finset.mem_coe, Finset.mem_Icc] at hω
    beta_reduce
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · intro n _
    beta_reduce
    have e : Complex.exp (x * Complex.I) ^ n =
        Complex.exp (Complex.I * (N : ℂ) * x) * Complex.exp (Complex.I * (((n : ℤ) - N : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [eval_mul, eval_C, eval_pow, eval_X, e]
    ring

lemma fpoly_coeff (N : ℕ) (d : ℤ → ℂ) : (fpoly N d).coeff (2 * N) = d N := by
  unfold fpoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  congr 1
  push_cast
  ring

/-- A trigonometric polynomial of degree `N` fixes its top coefficient. -/
lemma top_fourier_unique (N : ℕ) (c c' : ℤ → ℂ)
    (h : ∀ x : ℝ, ∑ ω ∈ Finset.Icc (-(N : ℤ)) N, c ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
      ∑ ω ∈ Finset.Icc (-(N : ℤ)) N, c' ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) :
    c N = c' N := by
  rw [← fpoly_coeff N c, ← fpoly_coeff N c',
    Realise.poly_eq_of_circle (fpoly N c) (fpoly N c') (fun x => by rw [fpoly_eval, fpoly_eval, h x])]

/-! ## The circuit -/

variable (L : ℕ) (W : Fin (L + 1 + 1) → M2)

/-- `c_E`. -/
abbrev cE : ℂ := PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 W ((L + 1 : ℕ) : ℤ)

/-- **`f` fixes `c_E`.** -/
lemma cE_eq_of_f (W' : Fin (L + 1 + 1) → M2) (hf : ∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) :
    cE L W' = cE L W := by
  have e : ∀ (V : Fin (L + 1 + 1) → M2) (x : ℝ),
      PathStructure.output (id : Fin 2 → Fin 2) ![1, -1] 0 (L + 1) V x = ((JensenBranch.fOut L V 0 x : ℝ) : ℂ) := by
    intro V x
    unfold JensenBranch.fOut
    rw [JensenCircuit.output_eq, Complex.ofReal_re]
  exact top_fourier_unique (L + 1)
    (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 W' ω)
    (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 W ω) (fun x => by
      beta_reduce
      rw [← PathStructure.output_fourier, ← PathStructure.output_fourier, e, e, hf x])

lemma gam_eq_of_f (W' : Fin (L + 1 + 1) → M2) (hf : ∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) :
    ExtremeMax.gam L W' 0 = ExtremeMax.gam L W 0 := by
  have h := cE_eq_of_f L W W' hf
  unfold cE at h
  unfold ExtremeMax.gam
  rw [h]

/-- `c_E ≠ 0` gives `a_E, a_0, b_E, b_0 ≠ 0`. -/
lemma four_ne (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) :
    stateCoeff W 0 0 0 ≠ 0 ∧ stateCoeff W 0 0 (L + 1) ≠ 0 ∧ stateCoeff W 0 1 0 ≠ 0 ∧ stateCoeff W 0 1 (L + 1) ≠ 0 := by
  obtain ⟨-, hγa, hγb⟩ :=
    QSPBranch.top_coef _ _ _ _ _ (TopCoef.orth_extreme L W (hW _) 0) (TopCoef.top_coeff_ab L W 0)
  have hpos : 0 < ‖cE L W‖ / 2 := half_pos (norm_pos_iff.mpr hc)
  have ha : ‖stateCoeff W 0 0 0‖ * ‖stateCoeff W 0 0 (L + 1)‖ ≠ 0 := by rw [hγa]; exact hpos.ne'
  have hb : ‖stateCoeff W 0 1 0‖ * ‖stateCoeff W 0 1 (L + 1)‖ ≠ 0 := by rw [hγb]; exact hpos.ne'
  exact ⟨norm_ne_zero_iff.mp (left_ne_zero_of_mul ha), norm_ne_zero_iff.mp (right_ne_zero_of_mul ha),
    norm_ne_zero_iff.mp (left_ne_zero_of_mul hb), norm_ne_zero_iff.mp (right_ne_zero_of_mul hb)⟩

lemma natDegree_aPoly_eq (s : Fin 2) (h : stateCoeff W 0 s 0 ≠ 0) : (aPoly L W 0 s).natDegree = L + 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_aPoly_le L W 0 s)
    (by rw [coeff_aPoly L W 0 s (L + 1) le_rfl, Nat.sub_self]; exact h)

lemma roots_ne (s : Fin 2) (h : stateCoeff W 0 s (L + 1) ≠ 0) : ∀ z ∈ (aPoly L W 0 s).roots, z ≠ 0 := by
  intro z hz hz0
  subst hz0
  have hr : (aPoly L W 0 s).eval 0 = 0 := Polynomial.isRoot_of_mem_roots hz
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_aPoly L W 0 s 0 (by omega), Nat.sub_zero] at hr
  exact h hr

/-- `|a_E| / |a_0| = 1 / ∏_j |ζ_j|` (Vieta). -/
lemma ratio_eq (s : Fin 2) (h0 : stateCoeff W 0 s 0 ≠ 0) {c : Fin (L + 1) → ℂ}
    (hr : (aPoly L W 0 s).roots = (List.ofFn c : Multiset ℂ)) :
    ‖stateCoeff W 0 s 0‖ / ‖stateCoeff W 0 s (L + 1)‖ = (∏ j, ‖c j‖)⁻¹ := by
  have e1 := RootFactor.coeff_zero_norm (aPoly L W 0 s)
  rw [coeff_aPoly L W 0 s 0 (by omega), Nat.sub_zero, leadingCoeff_aPoly L W 0 s h0, hr, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn] at e1
  rw [e1, div_mul_eq_div_div, div_self (norm_ne_zero_iff.mpr h0), one_div]
  try rfl

/-- Proposition 5.2 through the roots: `Π = γ (P_a⁻¹ + P_a + P_b⁻¹ + P_b)` with `P = ∏_j |ζ_j|`. -/
lemma pi_roots (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) {ca cb : Fin (L + 1) → ℂ}
    (hra : (aPoly L W 0 0).roots = (List.ofFn ca : Multiset ℂ))
    (hrb : (aPoly L W 0 1).roots = (List.ofFn cb : Multiset ℂ)) :
    noFlipProd L W = ExtremeMax.gam L W 0 *
      (((∏ j, ‖ca j‖)⁻¹ + ∏ j, ‖ca j‖) + ((∏ j, ‖cb j‖)⁻¹ + ∏ j, ‖cb j‖)) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_ne L W hW hc
  unfold ExtremeMax.gam
  rw [TopCoef.no_flip_identity_circuit L W hW 0 (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h4)
      (norm_pos_iff.mpr h3), ratio_eq L W 0 h1 hra, ratio_eq L W 1 h3 hrb, inv_inv, inv_inv]

/-- **Π on the branch `(εa, εb)`**: `Π = γ (2 cosh Σ_j ε^a_j λ^a_j + 2 cosh Σ_j ε^b_j λ^b_j)`. -/
theorem pi_branch (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) (ζa ζb : Fin (L + 1) → ℂ)
    (h0a : ∀ j, ζa j ≠ 0) (h0b : ∀ j, ζb j ≠ 0) (εa εb : Fin (L + 1) → Bool)
    (hra : (aPoly L W 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ))
    (hrb : (aPoly L W 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ)) :
    noFlipProd L W = ExtremeMax.gam L W 0 *
      (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb)) := by
  rw [pi_roots L W hW hc hra hrb]
  beta_reduce
  rw [prod_pick ζa εa (fun j => pick_ne _ (h0a j)), prod_pick ζb εb (fun j => pick_ne _ (h0b j)),
    Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, inv_inv, inv_inv]
  ring

/-- `|a|²` and `|b|²` on the circle are fixed by `f`. -/
lemma sq_eq_of_f (W' : Fin (L + 1 + 1) → M2) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hW' : ∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) (x : ℝ) :
    ‖(aPoly L W' 0 0).eval (Complex.exp (x * Complex.I))‖ ^ 2 = ‖(aPoly L W 0 0).eval (Complex.exp (x * Complex.I))‖ ^ 2 ∧
    ‖(aPoly L W' 0 1).eval (Complex.exp (x * Complex.I))‖ ^ 2 = ‖(aPoly L W 0 1).eval (Complex.exp (x * Complex.I))‖ ^ 2 := by
  constructor
  · rw [JensenCircuit.a_sq_on_circle L W' 0 hW' x, JensenCircuit.a_sq_on_circle L W 0 hW x]
    exact congrArg (fun t => (1 + t) / 2) (hf x)
  · rw [JensenBranch.b_sq_on_circle L W' 0 hW' x, JensenBranch.b_sq_on_circle L W 0 hW x, hf x]

/-- **Every realisation of `f` is a branch**: its roots are `pick ε_j ζ_j` for sign vectors `εa`, `εb`. -/
theorem branch_complete (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (aPoly L W 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (aPoly L W 0 1).roots = (List.ofFn ζb : Multiset ℂ))
    (W' : Fin (L + 1 + 1) → M2) (hW' : ∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) :
    cE L W' = cE L W ∧ ∃ εa εb : Fin (L + 1) → Bool,
      (aPoly L W' 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (aPoly L W' 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) := by
  have hcc := cE_eq_of_f L W W' hf
  have hc' : cE L W' ≠ 0 := by rw [hcc]; exact hc
  obtain ⟨a1, a2, a3, a4⟩ := four_ne L W hW hc
  obtain ⟨b1, b2, b3, b4⟩ := four_ne L W' hW' hc'
  refine ⟨hcc, ?_⟩
  obtain ⟨εa, ha⟩ := side_choice (aPoly L W' 0 0) (aPoly L W 0 0) (ExtremeMax.aPoly_ne L W' 0 0 b1)
    (ExtremeMax.aPoly_ne L W 0 0 a1) (roots_ne L W' 0 b2) (roots_ne L W 0 a2)
    (by rw [natDegree_aPoly_eq L W' 0 b1, natDegree_aPoly_eq L W 0 a1])
    (fun x => (sq_eq_of_f L W W' hW hW' hf x).1) ζa hza
  obtain ⟨εb, hb⟩ := side_choice (aPoly L W' 0 1) (aPoly L W 0 1) (ExtremeMax.aPoly_ne L W' 0 1 b3)
    (ExtremeMax.aPoly_ne L W 0 1 a3) (roots_ne L W' 1 b4) (roots_ne L W 1 a4)
    (by rw [natDegree_aPoly_eq L W' 1 b3, natDegree_aPoly_eq L W 1 a3])
    (fun x => (sq_eq_of_f L W W' hW hW' hf x).2) ζb hzb
  exact ⟨εa, εb, ha, hb⟩

/-- **Every branch is realised** (under the cited GQSP theorem) by a unitary circuit with the same `f`. -/
theorem branch_exists (hMW : GQSPHypMW) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0)
    (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (aPoly L W 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (aPoly L W 0 1).roots = (List.ofFn ζb : Multiset ℂ)) (εa εb : Fin (L + 1) → Bool) :
    ∃ W' : Fin (L + 1 + 1) → M2, (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) ∧
      (aPoly L W' 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (aPoly L W' 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) := by
  obtain ⟨a1, a2, a3, a4⟩ := four_ne L W hW hc
  have h0a : ∀ j, ζa j ≠ 0 := fun j => roots_ne L W 0 a2 (ζa j) (by rw [hza]; exact mem_ofFn ζa j)
  have h0b : ∀ j, ζb j ≠ 0 := fun j => roots_ne L W 1 a4 (ζb j) (by rw [hzb]; exact mem_ofFn ζb j)
  obtain ⟨qa, hqa, hra, hma⟩ := rebranch (aPoly L W 0 0) (ExtremeMax.aPoly_ne L W 0 0 a1) ζa
    (fun j => pick (εa j) (ζa j)) hza h0a (fun j => pick_cases (εa j) (ζa j))
  obtain ⟨qb, hqb, hrb, hmb⟩ := rebranch (aPoly L W 0 1) (ExtremeMax.aPoly_ne L W 0 1 a3) ζb
    (fun j => pick (εb j) (ζb j)) hzb h0b (fun j => pick_cases (εb j) (ζb j))
  obtain ⟨W', hW', e0, e1, ef⟩ := Realise.branch_realised hMW L W hW qa qb hqa hqb
    (fun x => hma _ (Complex.norm_exp_ofReal_mul_I x)) (fun x => hmb _ (Complex.norm_exp_ofReal_mul_I x))
  exact ⟨W', hW', ef, by rw [e0]; exact hra, by rw [e1]; exact hrb⟩

/-- **Corollary 5.4(i) for the circuit.** Let `W` realise `f` with `c_E ≠ 0`, and list the roots of its `a` and `b` as `ζa`,
`ζb`. Then (1) every pair of sign vectors is a realisation of `f`, with Π given by its signs; (2) every realisation of `f` is one
of them; (3) the mean of Π over independent fair signs is `2γ (∏_j cosh λ^a_j + ∏_j cosh λ^b_j)`. -/
theorem cor54_i (hMW : GQSPHypMW) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0)
    (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (aPoly L W 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (aPoly L W 0 1).roots = (List.ofFn ζb : Multiset ℂ)) :
    (∀ εa εb : Fin (L + 1) → Bool, ∃ W' : Fin (L + 1 + 1) → M2, (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) ∧
      (aPoly L W' 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (aPoly L W' 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) ∧
      noFlipProd L W' = ExtremeMax.gam L W 0 *
        (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) ∧
    (∀ W' : Fin (L + 1 + 1) → M2, (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) →
      ∃ εa εb : Fin (L + 1) → Bool,
        (aPoly L W' 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
        (aPoly L W' 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) ∧
        noFlipProd L W' = ExtremeMax.gam L W 0 *
          (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) ∧
    (∑ εa : Fin (L + 1) → Bool, ∑ εb : Fin (L + 1) → Bool, ExtremeMax.gam L W 0 *
        (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) /
        (2 ^ (L + 1) * 2 ^ (L + 1)) =
      2 * ExtremeMax.gam L W 0 * (∏ j, Real.cosh (lam (ζa j)) + ∏ j, Real.cosh (lam (ζb j))) := by
  obtain ⟨a1, a2, a3, a4⟩ := four_ne L W hW hc
  have h0a : ∀ j, ζa j ≠ 0 := fun j => roots_ne L W 0 a2 (ζa j) (by rw [hza]; exact mem_ofFn ζa j)
  have h0b : ∀ j, ζb j ≠ 0 := fun j => roots_ne L W 1 a4 (ζb j) (by rw [hzb]; exact mem_ofFn ζb j)
  refine ⟨fun εa εb => ?_, fun W' hW' hf => ?_, mean_two _ _ _⟩
  · obtain ⟨W', hW', hf, ha, hb⟩ := branch_exists L W hMW hW hc ζa ζb hza hzb εa εb
    have hc' : cE L W' ≠ 0 := by rw [cE_eq_of_f L W W' hf]; exact hc
    refine ⟨W', hW', hf, ha, hb, ?_⟩
    rw [← gam_eq_of_f L W W' hf]
    exact pi_branch L W' hW' hc' ζa ζb h0a h0b εa εb ha hb
  · obtain ⟨hcc, εa, εb, ha, hb⟩ := branch_complete L W hW hc ζa ζb hza hzb W' hW' hf
    have hc' : cE L W' ≠ 0 := by rw [hcc]; exact hc
    refine ⟨εa, εb, ha, hb, ?_⟩
    rw [← gam_eq_of_f L W W' hf]
    exact pi_branch L W' hW' hc' ζa ζb h0a h0b εa εb ha hb

/-- The roots of a circuit with `c_E ≠ 0` can be listed. -/
lemma exists_listing (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) (s : Fin 2) :
    ∃ ζ : Fin (L + 1) → ℂ, (aPoly L W 0 s).roots = (List.ofFn ζ : Multiset ℂ) := by
  obtain ⟨a1, -, a3, -⟩ := four_ne L W hW hc
  have h0 : stateCoeff W 0 s 0 ≠ 0 := by fin_cases s; exacts [a1, a3]
  exact exists_enum _ _ (((Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm).trans
    (natDegree_aPoly_eq L W s h0))

lemma add_inv_eq_two_iff {t : ℝ} (ht : 0 < t) : t + t⁻¹ = 2 ↔ t = 1 := by
  constructor
  · intro h
    have e : (t - 1) ^ 2 = t * (t + t⁻¹ - 2) := by
      rw [mul_sub, mul_add, mul_inv_cancel₀ ht.ne']
      ring
    rw [h, sub_self, mul_zero] at e
    have := (pow_eq_zero_iff two_ne_zero).mp e
    linarith
  · rintro rfl
    norm_num

/-- **Corollary 5.4(ii) for the circuit, bound:** `Π ≥ 2|c_E|` for every unitary circuit. -/
theorem pi_ge_floor_circuit (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) : 2 * ‖cE L W‖ ≤ noFlipProd L W := by
  by_cases hc : cE L W = 0
  · rw [hc, norm_zero, mul_zero]
    unfold noFlipProd
    exact Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  · obtain ⟨h1, h2, h3, h4⟩ := four_ne L W hW hc
    have hn := norm_nonneg (cE L W)
    unfold cE at hn ⊢
    rw [TopCoef.no_flip_identity_circuit L W hW 0 (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h4)
      (norm_pos_iff.mpr h3)]
    have ta := QSPBranch.add_inv_ge_two (div_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2))
    have tb := QSPBranch.add_inv_ge_two (div_pos (norm_pos_iff.mpr h3) (norm_pos_iff.mpr h4))
    nlinarith [mul_nonneg hn (sub_nonneg.mpr ta), mul_nonneg hn (sub_nonneg.mpr tb)]

/-- **Corollary 5.4(ii) for the circuit, equality:** `Π = 2|c_E|` iff `t_a = t_b = 1`, with `t_a = |a_E|/|a_0|`. -/
theorem pi_eq_floor_iff (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hc : cE L W ≠ 0) :
    noFlipProd L W = 2 * ‖cE L W‖ ↔
      (‖stateCoeff W 0 0 0‖ / ‖stateCoeff W 0 0 (L + 1)‖ = 1 ∧ ‖stateCoeff W 0 1 0‖ / ‖stateCoeff W 0 1 (L + 1)‖ = 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_ne L W hW hc
  have hg : 0 < ‖cE L W‖ / 2 := half_pos (norm_pos_iff.mpr hc)
  have hta := div_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  have htb := div_pos (norm_pos_iff.mpr h3) (norm_pos_iff.mpr h4)
  have ta := QSPBranch.add_inv_ge_two hta
  have tb := QSPBranch.add_inv_ge_two htb
  unfold cE at hg ⊢
  rw [TopCoef.no_flip_identity_circuit L W hW 0 (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h4)
    (norm_pos_iff.mpr h3), ← add_inv_eq_two_iff hta, ← add_inv_eq_two_iff htb]
  set t := ‖stateCoeff W 0 0 0‖ / ‖stateCoeff W 0 0 (L + 1)‖
  set u := ‖stateCoeff W 0 1 0‖ / ‖stateCoeff W 0 1 (L + 1)‖
  set g := ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 W ((L + 1 : ℕ) : ℤ)‖
  constructor
  · intro h
    have e : g / 2 * ((t + t⁻¹) + (u + u⁻¹)) = g / 2 * 4 := by rw [h]; ring
    have e4 := mul_left_cancel₀ hg.ne' e
    constructor <;> linarith
  · rintro ⟨e1, e2⟩
    rw [e1, e2]
    ring

/-! ## The paper's circuit (R_X encodings, input |0⟩, readout Z) -/

section RX

open FrameLink FrameLink2

variable (V : Fin (L + 1 + 1) → M2)

/-- **Corollary 5.4(i) for the paper's circuit.** `a`, `b`, `c_E` and the roots are in the encoding eigenbasis
(those of `reframe L V`, Section 5.2); `f` is `fRX` and `Π = ∏_l |⟨+|V_l|+⟩|²`. -/
theorem cor54_i_RX (hMW : GQSPHypMW) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : cE L (PathStructure.reframe L V) ≠ 0) (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (aPoly L (PathStructure.reframe L V) 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (aPoly L (PathStructure.reframe L V) 0 1).roots = (List.ofFn ζb : Multiset ℂ)) :
    (∀ εa εb : Fin (L + 1) → Bool, ∃ V' : Fin (L + 1 + 1) → M2, (∀ l, V' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ x, fRX L V' x = fRX L V x) ∧
      (aPoly L (PathStructure.reframe L V') 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (aPoly L (PathStructure.reframe L V') 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) ∧
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V' l.castSucc.succ)‖ ^ 2 =
        ExtremeMax.gam L (PathStructure.reframe L V) 0 *
          (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) ∧
    (∀ V' : Fin (L + 1 + 1) → M2, (∀ l, V' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) → (∀ x, fRX L V' x = fRX L V x) →
      ∃ εa εb : Fin (L + 1) → Bool,
        (aPoly L (PathStructure.reframe L V') 0 0).roots = (List.ofFn (fun j => pick (εa j) (ζa j)) : Multiset ℂ) ∧
        (aPoly L (PathStructure.reframe L V') 0 1).roots = (List.ofFn (fun j => pick (εb j) (ζb j)) : Multiset ℂ) ∧
        ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V' l.castSucc.succ)‖ ^ 2 =
          ExtremeMax.gam L (PathStructure.reframe L V) 0 *
            (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) ∧
    (∑ εa : Fin (L + 1) → Bool, ∑ εb : Fin (L + 1) → Bool, ExtremeMax.gam L (PathStructure.reframe L V) 0 *
        (2 * Real.cosh (sgnSum (fun j => lam (ζa j)) εa) + 2 * Real.cosh (sgnSum (fun j => lam (ζb j)) εb))) /
        (2 ^ (L + 1) * 2 ^ (L + 1)) =
      2 * ExtremeMax.gam L (PathStructure.reframe L V) 0 * (∏ j, Real.cosh (lam (ζa j)) + ∏ j, Real.cosh (lam (ζb j))) := by
  obtain ⟨E1, E2, E3⟩ := cor54_i L (PathStructure.reframe L V) hMW (reframe_mem L V hV) hc ζa ζb hza hzb
  refine ⟨fun εa εb => ?_, fun V' hV' hf => ?_, E3⟩
  · obtain ⟨W', hW', hf, ha, hb, hp⟩ := E1 εa εb
    refine ⟨PathStructure.reframe L W', reframe_mem L W' hW', fun x => ?_, ?_, ?_, ?_⟩
    · rw [fRX_eq, fRX_eq, reframe_invol]; exact hf x
    · rw [reframe_invol]; exact ha
    · rw [reframe_invol]; exact hb
    · rw [← noFlipProd_reframe L (PathStructure.reframe L W'), reframe_invol]; exact hp
  · obtain ⟨εa, εb, ha, hb, hp⟩ := E2 (PathStructure.reframe L V') (reframe_mem L V' hV')
      (fun x => by rw [← fRX_eq, ← fRX_eq]; exact hf x)
    exact ⟨εa, εb, ha, hb, by rw [← noFlipProd_reframe]; exact hp⟩

/-- **Corollary 5.4(ii), bound, for the paper's circuit.** -/
theorem pi_ge_floor_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    2 * ‖cE L (PathStructure.reframe L V)‖ ≤
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 := by
  rw [← noFlipProd_reframe]
  exact pi_ge_floor_circuit L _ (reframe_mem L V hV)

/-- **Corollary 5.4(ii), equality, for the paper's circuit.** -/
theorem pi_eq_floor_iff_RX (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : cE L (PathStructure.reframe L V) ≠ 0) :
    ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V l.castSucc.succ)‖ ^ 2 = 2 * ‖cE L (PathStructure.reframe L V)‖ ↔
      (‖stateCoeff (PathStructure.reframe L V) 0 0 0‖ / ‖stateCoeff (PathStructure.reframe L V) 0 0 (L + 1)‖ = 1 ∧
        ‖stateCoeff (PathStructure.reframe L V) 0 1 0‖ / ‖stateCoeff (PathStructure.reframe L V) 0 1 (L + 1)‖ = 1) := by
  rw [← noFlipProd_reframe]
  exact pi_eq_floor_iff L _ (reframe_mem L V hV) hc

end RX

end Cor54

#print axioms Cor54.pairs_choice
#print axioms Cor54.cE_eq_of_f
#print axioms Cor54.branch_complete
#print axioms Cor54.branch_exists
#print axioms Cor54.cor54_i
#print axioms Cor54.pi_ge_floor_circuit
#print axioms Cor54.pi_eq_floor_iff
#print axioms Cor54.cor54_i_RX
#print axioms Cor54.pi_ge_floor_RX
#print axioms Cor54.pi_eq_floor_iff_RX
