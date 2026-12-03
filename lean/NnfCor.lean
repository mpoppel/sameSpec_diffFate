/-
NnfCor.lean — Theorem A.19, the "in particular": the bound in terms of Π and the threshold 0.31 (round 1, 1 Dec 2026; written by Claude).

Paper (Theorem A.19). In particular σ_min(D_S)² ≥ 1 − (E−1) ln(1/Π) − τ(√((E−1) ln(1/Π))), which is positive for (E−1) ln(1/Π) < 0.31;
proof: s² ≤ (E−1) Σ_l q_l (Cauchy–Schwarz) and q_l ≤ −ln(1 − q_l).

Here (E = L, Π = ∏_{l=1}^{E−1} |⟨+|W_l|+⟩|², `InitProduct.noFlip` the normalised no-flip amplitude):
  * `bt_sq`: |β_l|² = q_l = 1 − |⟨+|W_l|+⟩|² (from `NnfGate.flip_sq`);
  * `s_sq_le`: s² ≤ (E−1) ln(1/Π) for Π > 0;
  * `nnf_pi`: (1 − u − τ(√u)) ‖θ‖² ≤ θᵀGθ with u = (E−1) ln(1/Π), for θ supported on S (σ_min² in Rayleigh form);
  * `nnf_threshold`: 1 − u − τ(√u) > 0 for 0 ≤ u < 0.31. The margin is small (the root is u ≈ 0.3100031): √u < 0.556778, and
    τ(0.556778) ≤ 0.69 is checked with exp(0.556778) enclosed by its Taylor polynomial of degree 8 and the remainder bound of
    `Real.exp_bound` (`tau_aux`, `tau_s1`).
-/
import Mathlib
import InitProduct
import StateGram
import GateControl
import NnfGate
import NnfRows
import NnfLink
import NnfMain

open Matrix StateGram NnfLink NnfRows NnfMain

noncomputable section

namespace NnfCor

variable {L : ℕ}

/-- `Π = ∏_{l=1}^{E−1} |⟨+|W_l|+⟩|²`. -/
def PiV (V : Fin (L + 1) → M2) : ℝ :=
  ∏ j ∈ Finset.Ico 1 L, ‖InitProduct.noFlip InitProduct.ketPlus (extB V j)‖ ^ 2

lemma bt_sq (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (j : ℕ) :
    bt V j ^ 2 = 1 - ‖InitProduct.noFlip InitProduct.ketPlus (extB V j)‖ ^ 2 :=
  (NnfGate.flip_sq (mem_unitary_of_SU (GateControl.extB_SU V hV j)) _ _ (frame_eq (GateControl.extB_SU V hV j))).2

lemma sum_q_le (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hPi : 0 < PiV V) :
    ∑ j ∈ Finset.Ico 1 L, bt V j ^ 2 ≤ Real.log (1 / PiV V) := by
  have hpos : ∀ j ∈ Finset.Ico 1 L, 0 < ‖InitProduct.noFlip InitProduct.ketPlus (extB V j)‖ ^ 2 := by
    intro j hj
    have h0 : 0 ≤ ‖InitProduct.noFlip InitProduct.ketPlus (extB V j)‖ ^ 2 := sq_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := Finset.prod_eq_zero (f := fun j => ‖InitProduct.noFlip InitProduct.ketPlus (extB V j)‖ ^ 2) hj h.symm
      unfold PiV at hPi
      linarith
  rw [one_div, Real.log_inv, PiV, Real.log_prod (fun j hj => (hpos j hj).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have := Real.log_le_sub_one_of_pos (hpos j hj)
  rw [bt_sq V hV j]
  linarith

/-- **s² ≤ (E−1) ln(1/Π).** -/
theorem s_sq_le (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hPi : 0 < PiV V) :
    (∑ j ∈ Finset.Ico 1 L, bt V j) ^ 2 ≤ ((L - 1 : ℕ) : ℝ) * Real.log (1 / PiV V) := by
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Nat.card_Ico]
  exact mul_le_mul_of_nonneg_left (sum_q_le V hV hPi) (Nat.cast_nonneg _)

lemma tau_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : tau a ≤ tau b := by
  rw [tau_eq, tau_eq]
  have := hF_mono ha hab
  have := gF_mono ha hab
  linarith

/-- **σ_min² ≥ 1 − u − τ(√u)**, u = (E−1) ln(1/Π), in Rayleigh form. -/
theorem nnf_pi (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (θ : Fin (L + 1) × Fin 3 → ℝ) (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0) (hPi : 0 < PiV V) :
    (1 - ((L - 1 : ℕ) : ℝ) * Real.log (1 / PiV V) - tau (Real.sqrt (((L - 1 : ℕ) : ℝ) * Real.log (1 / PiV V)))) *
        (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ j ∈ Finset.Ico 1 L, bt V j := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ((L - 1 : ℕ) : ℝ) * Real.log (1 / PiV V) := ⟨_, rfl⟩
  rw [← hu]
  have h := nnf_rayleigh V hV x₀ θ hθ
  rw [← hs] at h
  have hs0 : 0 ≤ s := by rw [hs]; exact Finset.sum_nonneg fun j _ => bt_nonneg V j
  have hs2 : s ^ 2 ≤ u := by rw [hs, hu]; exact s_sq_le V hV hPi
  have hsu : s ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hs2
  have ht := tau_mono hs0 hsu
  have hθ0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have habs := (abs_le.mp h).1
  have hprod : 0 ≤ (u - s ^ 2 + (tau (Real.sqrt u) - tau s)) * (θ ⬝ᵥ θ) :=
    mul_nonneg (by linarith) hθ0
  nlinarith

/-! ## The threshold 0.31 -/

lemma tau_aux (x E S R : ℝ) (hpos : 0 < S - R) (hlo : -R ≤ E - S) (hhi : E - S ≤ R)
    (hnum : ((S + R) * (S + R) + ((S - R) * (S - R))⁻¹) / 2 + 2 * ((S + R) * (S + R)) - 3 - 4 * x - 6 * x ^ 2 ≤
      69 / 100)
    (hE : E = Real.exp x) : tau x ≤ 69 / 100 := by
  have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos x
  have h1 : E ≤ S + R := by linarith
  have h2 : S - R ≤ E := by linarith
  have hEE : E * E ≤ (S + R) * (S + R) := mul_le_mul h1 h1 hEpos.le (by linarith)
  have hEE' : (S - R) * (S - R) ≤ E * E := mul_le_mul h2 h2 hpos.le hEpos.le
  have hinv : (E * E)⁻¹ ≤ ((S - R) * (S - R))⁻¹ := inv_anti₀ (mul_pos hpos hpos) hEE'
  have ht : tau x = (E * E + (E * E)⁻¹) / 2 + 2 * (E * E) - 3 - 4 * x - 6 * x ^ 2 := by
    unfold tau
    rw [Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add, ← hE]
  rw [ht]
  linarith

lemma tau_s1 : tau (556778 / 1000000) ≤ 69 / 100 := by
  have hx0 : (0 : ℝ) < 556778 / 1000000 := by norm_num
  have hx1 : |(556778 / 1000000 : ℝ)| ≤ 1 := by rw [abs_of_pos hx0]; norm_num
  have hb := Real.exp_bound hx1 (n := 9) (by norm_num)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  rw [abs_of_pos hx0] at hlo hhi
  have e0 : Nat.factorial 0 = 1 := by decide
  have e1 : Nat.factorial 1 = 1 := by decide
  have e2 : Nat.factorial 2 = 2 := by decide
  have e3 : Nat.factorial 3 = 6 := by decide
  have e4 : Nat.factorial 4 = 24 := by decide
  have e5 : Nat.factorial 5 = 120 := by decide
  have e6 : Nat.factorial 6 = 720 := by decide
  have e7 : Nat.factorial 7 = 5040 := by decide
  have e8 : Nat.factorial 8 = 40320 := by decide
  have e9 : Nat.factorial 9 = 362880 := by decide
  exact tau_aux _ _ _ _
    (by norm_num [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]) hlo hhi
    (by norm_num [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]) rfl

/-- **The threshold**: 1 − u − τ(√u) > 0 for 0 ≤ u < 0.31. -/
theorem nnf_threshold (u : ℝ) (hu0 : 0 ≤ u) (hu : u < 31 / 100) : 0 < 1 - u - tau (Real.sqrt u) := by
  have hx : Real.sqrt u < 556778 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : (31 / 100 : ℝ) < (556778 / 1000000) ^ 2 := by norm_num
    linarith
  have hm := tau_mono (Real.sqrt_nonneg u) hx.le
  have := tau_s1
  linarith

end NnfCor

#print axioms NnfCor.s_sq_le
#print axioms NnfCor.nnf_pi
#print axioms NnfCor.tau_s1
#print axioms NnfCor.nnf_threshold
