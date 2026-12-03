/-
ExtremeMax.lean — Corollary 5.3(i) for the circuit (round 3, 20 Nov 2026; rounds 1-2 compiled; written by Claude).

For any unitary serial circuit with c_E ≠ 0, with G_± = exp ⟨log (1 ± f)/2⟩ and γ = |c_E|/2:
    Π ≤ Π_max = G₊ + G₋ + γ² (G₊⁻¹ + G₋⁻¹),
with equality exactly when a has all its roots in the closed unit disc or all outside the open disc, and likewise b.

The proof uses the Mahler measure of the actual a (any branch), not the sign form: with P_in = ∏ min(1, |ζ|) and
P_out = ∏ max(1, |ζ|) over the roots ζ of a,
    |a_0| = |a_E| P_in P_out  (Vieta, `RootFactor.coeff_zero_norm`),     G₊ = M(a)² = (|a_E| P_out)²  (Jensen for any a),
so  G₊ + γ²/G₊ − (|a_0|² + |a_E|²) = |a_E|² (1 − P_in²)(P_out² − 1) ≥ 0, which vanishes iff P_in = 1 or P_out = 1. Likewise for b,
and Π = |a_0|² + |a_E|² + |b_0|² + |b_E|².
No existence statement: that every root choice is realised by some circuit is not needed for the bound, nor for "equality exactly
at the extreme branches"; it is needed only to say that the bound is attained for a given f.

  * `prod_max_min`, `prod_ge_one`, `prod_le_one`, `Pin`, `Pout`, `Pout_spec`, `Pin_spec`   products over the roots;
  * `mahler_sq`                 M(p)² = exp((2π)⁻¹ ∫ log g) when |p(e^{ix})|² = g(x) (any p ≠ 0, no root condition);
  * `alg_gap`                   the algebra above;
  * `pi_gap`, `pi_le_max`, `pi_eq_max_iff`   **Corollary 5.3(i) for the circuit**;
  * `piMax_ge`, `extreme_pi_ge_any`, `total_flip_any`   **Corollary 5.3(ii) on every extreme branch** (inside or outside, for a and b),
                                via Π = Π_max ≥ G₊ + G₋ ≥ exp(L_f/2);
  * `energy_le_moment`          the last inequality of (ii): −L_f/2 ≤ ⟨f²⟩/(2(1 − M)) when f² ≤ M < 1.
-/
import Mathlib
import PathStructure
import PathExpansion
import TopCoef
import QSPBranch
import RootFactor
import Jensen
import JensenCircuit
import JensenBranch

open Finset Matrix PathStructure PathExpansion Polynomial Complex JensenCircuit

noncomputable section

namespace ExtremeMax

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Products over the roots -/

lemma prod_max_min (s : Multiset ℂ) :
    (s.map (fun z => ‖z‖)).prod = (s.map fun z => min 1 ‖z‖).prod * (s.map fun z => max 1 ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    have h := min_mul_max (1 : ℝ) ‖a‖
    rw [one_mul] at h
    linear_combination (-((s.map fun z => min 1 ‖z‖).prod * (s.map fun z => max 1 ‖z‖).prod)) * h

lemma prod_ge_one (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod ∧ (s.prod = 1 ↔ ∀ x ∈ s, x = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hp, hiff⟩ := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    rw [Multiset.prod_cons, Multiset.forall_mem_cons, ← hiff]
    refine ⟨one_le_mul_of_one_le_of_one_le ha hp, fun e => ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro ⟨e1, e2⟩
    rw [e1, e2, one_mul]

lemma prod_le_one (s : Multiset ℝ) (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ s.prod ∧ s.prod ≤ 1 ∧ (s.prod = 1 ↔ ∀ x ∈ s, x = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨ha0, ha1⟩ := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hp0, hp1, hiff⟩ := ih (fun x hx => h x (Multiset.mem_cons.mpr (Or.inr hx)))
    rw [Multiset.prod_cons, Multiset.forall_mem_cons, ← hiff]
    refine ⟨mul_nonneg ha0 hp0, by nlinarith, fun e => ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rintro ⟨e1, e2⟩
    rw [e1, e2, one_mul]

/-- `∏ min(1, |ζ|)` over the roots. -/
def Pin (p : ℂ[X]) : ℝ := (p.roots.map fun z => min 1 ‖z‖).prod

/-- `∏ max(1, |ζ|)` over the roots. -/
def Pout (p : ℂ[X]) : ℝ := (p.roots.map fun z => max 1 ‖z‖).prod

lemma Pout_spec (p : ℂ[X]) : 1 ≤ Pout p ∧ (Pout p = 1 ↔ ∀ z ∈ p.roots, ‖z‖ ≤ 1) := by
  have h := prod_ge_one (p.roots.map fun z => max 1 ‖z‖) (fun x hx => by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_left _ _)
  unfold Pout
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Multiset.forall_mem_map_iff, max_eq_left_iff]

lemma Pin_spec (p : ℂ[X]) : 0 ≤ Pin p ∧ Pin p ≤ 1 ∧ (Pin p = 1 ↔ ∀ z ∈ p.roots, 1 ≤ ‖z‖) := by
  have h := prod_le_one (p.roots.map fun z => min 1 ‖z‖) (fun x hx => by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨le_min zero_le_one (norm_nonneg _), min_le_left _ _⟩)
  unfold Pin
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simp only [Multiset.forall_mem_map_iff, min_eq_left_iff]

/-- Jensen for any non-zero `p`: `M(p)² = exp((2π)⁻¹ ∫ log g)` when `|p(e^{ix})|² = g(x)`. -/
lemma mahler_sq (p : ℂ[X]) (hp : p ≠ 0) (g : ℝ → ℝ) (hg : ∀ x : ℝ, ‖p.eval (Complex.exp (x * I))‖ ^ 2 = g x) :
    p.mahlerMeasure ^ 2 = Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (g x)) := by
  rw [← JensenBranch.two_avg_eq p g hg]
  have h1 : p.mahlerMeasure = Real.exp (Real.circleAverage (fun z => Real.log ‖p.eval z‖) 0 1) := by
    unfold Polynomial.mahlerMeasure Polynomial.logMahlerMeasure
    simp [hp]
  rw [h1, ← Real.exp_nat_mul]
  norm_num

/-- The algebra: `G + γ²/G − (|a_0|² + |a_E|²) = |a_E|² (1 − P_in²)(P_out² − 1)`, for `a` and `b`. -/
lemma alg_gap (aE a0 Ia Oa bE b0 Ib Ob Gp Gm γ P : ℝ) (_haE : aE ≠ 0) (hOa : Oa ≠ 0) (_hbE : bE ≠ 0) (hOb : Ob ≠ 0)
    (ha0 : a0 = aE * Ia * Oa) (hb0 : b0 = bE * Ib * Ob) (hGp : Gp = (aE * Oa) ^ 2) (hGm : Gm = (bE * Ob) ^ 2)
    (hγa : aE * a0 = γ) (hγb : bE * b0 = γ) (hP : P = a0 ^ 2 + aE ^ 2 + b0 ^ 2 + bE ^ 2) :
    Gp + Gm + γ ^ 2 * (Gp⁻¹ + Gm⁻¹) - P =
      aE ^ 2 * (1 - Ia ^ 2) * (Oa ^ 2 - 1) + bE ^ 2 * (1 - Ib ^ 2) * (Ob ^ 2 - 1) := by
  have e : γ ^ 2 * (Gp⁻¹ + Gm⁻¹) = (aE * a0) ^ 2 * Gp⁻¹ + (bE * b0) ^ 2 * Gm⁻¹ := by
    rw [mul_add, hγa, hγb]
  rw [e, hP, hGp, hGm, ha0, hb0]
  field_simp
  ring

/-! ## The circuit -/

section circuit

variable (L : ℕ) (W : Fin (L + 1 + 1) → M2) (s0 : Fin 2)

/-- `G₊ = exp ⟨log (1 + f)/2⟩`. -/
def Gp : ℝ := Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 + JensenBranch.fOut L W s0 x) / 2))

/-- `G₋ = exp ⟨log (1 − f)/2⟩`. -/
def Gm : ℝ := Real.exp ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 - JensenBranch.fOut L W s0 x) / 2))

/-- `γ = |c_E|/2`. -/
def gam : ℝ := ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2

/-- `Π_max = G₊ + G₋ + γ² (G₊⁻¹ + G₋⁻¹)`. -/
def piMax : ℝ := Gp L W s0 + Gm L W s0 + gam L W s0 ^ 2 * ((Gp L W s0)⁻¹ + (Gm L W s0)⁻¹)

lemma aPoly_ne (s : Fin 2) (h0 : stateCoeff W s0 s 0 ≠ 0) : aPoly L W s0 s ≠ 0 := by
  intro hz
  apply h0
  rw [← leadingCoeff_aPoly L W s0 s h0, hz, leadingCoeff_zero]

/-- `|a_0| = |a_E| P_in P_out` (and likewise for `b`). -/
lemma const_norm (s : Fin 2) (h0 : stateCoeff W s0 s 0 ≠ 0) :
    ‖stateCoeff W s0 s (L + 1)‖ = ‖stateCoeff W s0 s 0‖ * Pin (aPoly L W s0 s) * Pout (aPoly L W s0 s) := by
  have e1 := RootFactor.coeff_zero_norm (aPoly L W s0 s)
  rw [coeff_aPoly L W s0 s 0 (by omega), Nat.sub_zero, leadingCoeff_aPoly L W s0 s h0, prod_max_min] at e1
  rw [e1]
  unfold Pin Pout
  ring

lemma Gp_eq (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (h0 : stateCoeff W s0 0 0 ≠ 0) :
    Gp L W s0 = (‖stateCoeff W s0 0 0‖ * Pout (aPoly L W s0 0)) ^ 2 := by
  have h := mahler_sq (aPoly L W s0 0) (aPoly_ne L W s0 0 h0) (fun x => (1 + JensenBranch.fOut L W s0 x) / 2)
    (fun x => a_sq_on_circle L W s0 hW x)
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_aPoly L W s0 0 h0] at h
  unfold Gp Pout
  exact h.symm

lemma Gm_eq (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (h0 : stateCoeff W s0 1 0 ≠ 0) :
    Gm L W s0 = (‖stateCoeff W s0 1 0‖ * Pout (aPoly L W s0 1)) ^ 2 := by
  have h := mahler_sq (aPoly L W s0 1) (aPoly_ne L W s0 1 h0) (fun x => (1 - JensenBranch.fOut L W s0 x) / 2)
    (fun x => JensenBranch.b_sq_on_circle L W s0 hW x)
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_aPoly L W s0 1 h0] at h
  unfold Gm Pout
  exact h.symm

/-- **The gap** `Π_max − Π = |a_E|²(1 − P_in(a)²)(P_out(a)² − 1) + |b_E|²(1 − P_in(b)²)(P_out(b)² − 1)`. -/
theorem pi_gap (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    piMax L W s0 - noFlipProd L W =
      ‖stateCoeff W s0 0 0‖ ^ 2 * (1 - Pin (aPoly L W s0 0) ^ 2) * (Pout (aPoly L W s0 0) ^ 2 - 1) +
      ‖stateCoeff W s0 1 0‖ ^ 2 * (1 - Pin (aPoly L W s0 1) ^ 2) * (Pout (aPoly L W s0 1) ^ 2 - 1) := by
  obtain ⟨-, hγa, hγb⟩ :=
    QSPBranch.top_coef _ _ _ _ _ (TopCoef.orth_extreme L W (hW _) s0) (TopCoef.top_coeff_ab L W s0)
  have hcpos : 0 < ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2 :=
    half_pos (norm_pos_iff.mpr hc)
  have hAE : 0 < ‖stateCoeff W s0 0 0‖ := by
    rcases (norm_nonneg (stateCoeff W s0 0 0)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hγa; linarith
  have hBE : 0 < ‖stateCoeff W s0 1 0‖ := by
    rcases (norm_nonneg (stateCoeff W s0 1 0)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hγb; linarith
  have hPm : noFlipProd L W = ‖stateCoeff W s0 0 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 0 0‖ ^ 2 +
      ‖stateCoeff W s0 1 (L + 1)‖ ^ 2 + ‖stateCoeff W s0 1 0‖ ^ 2 := by
    have hE := extreme_norm_one L W hW s0
    have h0 := extreme_norm_zero L W hW s0
    have hs := col_norm_sq _ (hW 0) s0
    simp only [Fin.sum_univ_two] at hE h0 hs
    linear_combination (-1 : ℝ) * hE - h0 - noFlipProd L W * hs
  have hOa := (Pout_spec (aPoly L W s0 0)).1
  have hOb := (Pout_spec (aPoly L W s0 1)).1
  unfold piMax gam
  exact alg_gap _ _ _ _ _ _ _ _ _ _ _ _ hAE.ne' (by linarith) hBE.ne' (by linarith)
    (const_norm L W s0 0 (norm_pos_iff.mp hAE)) (const_norm L W s0 1 (norm_pos_iff.mp hBE))
    (Gp_eq L W s0 hW (norm_pos_iff.mp hAE)) (Gm_eq L W s0 hW (norm_pos_iff.mp hBE)) hγa hγb hPm

lemma term_nonneg (E I O : ℝ) (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hO : 1 ≤ O) : 0 ≤ E ^ 2 * (1 - I ^ 2) * (O ^ 2 - 1) :=
  mul_nonneg (mul_nonneg (sq_nonneg E) (by nlinarith)) (by nlinarith)

lemma term_zero_iff (E I O : ℝ) (hE : E ≠ 0) (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hO : 1 ≤ O) :
    E ^ 2 * (1 - I ^ 2) * (O ^ 2 - 1) = 0 ↔ I = 1 ∨ O = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hE
      · left; nlinarith
    · right; nlinarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- **Corollary 5.3(i) for the circuit, bound:** `Π ≤ G₊ + G₋ + γ²(G₊⁻¹ + G₋⁻¹)` on every branch. -/
theorem pi_le_max (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    noFlipProd L W ≤ piMax L W s0 := by
  have hg := pi_gap L W s0 hW hc
  have ta := term_nonneg ‖stateCoeff W s0 0 0‖ _ _ (Pin_spec (aPoly L W s0 0)).1 (Pin_spec (aPoly L W s0 0)).2.1
    (Pout_spec (aPoly L W s0 0)).1
  have tb := term_nonneg ‖stateCoeff W s0 1 0‖ _ _ (Pin_spec (aPoly L W s0 1)).1 (Pin_spec (aPoly L W s0 1)).2.1
    (Pout_spec (aPoly L W s0 1)).1
  linarith

/-- **Corollary 5.3(i) for the circuit, equality:** `Π = Π_max` exactly when `a` has all roots in the closed unit disc or all
outside the open disc, and likewise `b`. -/
theorem pi_eq_max_iff (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0) :
    noFlipProd L W = piMax L W s0 ↔
      ((∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (aPoly L W s0 1).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 1).roots, 1 ≤ ‖z‖)) := by
  obtain ⟨-, hγa, hγb⟩ :=
    QSPBranch.top_coef _ _ _ _ _ (TopCoef.orth_extreme L W (hW _) s0) (TopCoef.top_coeff_ab L W s0)
  have hcpos : 0 < ‖PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ)‖ / 2 :=
    half_pos (norm_pos_iff.mpr hc)
  have hAE : ‖stateCoeff W s0 0 0‖ ≠ 0 := by
    intro h; rw [h, zero_mul] at hγa; linarith
  have hBE : ‖stateCoeff W s0 1 0‖ ≠ 0 := by
    intro h; rw [h, zero_mul] at hγb; linarith
  have hg := pi_gap L W s0 hW hc
  obtain ⟨ia0, ia1, ia⟩ := Pin_spec (aPoly L W s0 0)
  obtain ⟨oa1, oa⟩ := Pout_spec (aPoly L W s0 0)
  obtain ⟨ib0, ib1, ib⟩ := Pin_spec (aPoly L W s0 1)
  obtain ⟨ob1, ob⟩ := Pout_spec (aPoly L W s0 1)
  have ta := term_nonneg ‖stateCoeff W s0 0 0‖ _ _ ia0 ia1 oa1
  have tb := term_nonneg ‖stateCoeff W s0 1 0‖ _ _ ib0 ib1 ob1
  have za := term_zero_iff ‖stateCoeff W s0 0 0‖ _ _ hAE ia0 ia1 oa1
  have zb := term_zero_iff ‖stateCoeff W s0 1 0‖ _ _ hBE ib0 ib1 ob1
  rw [ia, oa] at za
  rw [ib, ob] at zb
  constructor
  · intro h
    refine ⟨(za.mp (by linarith)).symm, (zb.mp (by linarith)).symm⟩
  · rintro ⟨ha, hb⟩
    have e1 := za.mpr ha.symm
    have e2 := zb.mpr hb.symm
    linarith

lemma piMax_ge : Gp L W s0 + Gm L W s0 ≤ piMax L W s0 := by
  have hp : 0 < Gp L W s0 := Real.exp_pos _
  have hm : 0 < Gm L W s0 := Real.exp_pos _
  have := mul_nonneg (sq_nonneg (gam L W s0)) (add_pos (inv_pos.mpr hp) (inv_pos.mpr hm)).le
  unfold piMax
  linarith

/-- **Corollary 5.3(ii) on every extreme branch** (all four combinations of inside/outside for `a` and `b`):
`Π ≥ exp(L_f/2)`, `L_f = (2π)⁻¹ ∫ log(1 − f²)`. -/
theorem extreme_pi_ge_any (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0)
    (hext : ((∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (aPoly L W s0 1).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 1).roots, 1 ≤ ‖z‖)))
    (hf : ∀ x : ℝ, |JensenBranch.fOut L W s0 x| < 1) :
    Real.exp ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) / 2) ≤
      noFlipProd L W := by
  rw [(pi_eq_max_iff L W s0 hW hc).mpr hext]
  have hgp : ∀ x : ℝ, ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ ^ 2 = (1 + JensenBranch.fOut L W s0 x) / 2 :=
    fun x => a_sq_on_circle L W s0 hW x
  have hgm : ∀ x : ℝ, ‖(aPoly L W s0 1).eval (Complex.exp (x * I))‖ ^ 2 = (1 - JensenBranch.fOut L W s0 x) / 2 :=
    fun x => JensenBranch.b_sq_on_circle L W s0 hW x
  have hint_p := JensenBranch.intervalIntegrable_log _ _ hgp (fun x => by have := abs_lt.mp (hf x); linarith)
  have hint_m := JensenBranch.intervalIntegrable_log _ _ hgm (fun x => by have := abs_lt.mp (hf x); linarith)
  have hL := QSPBranch.avg_log_one_sub_sq (JensenBranch.fOut L W s0) hf hint_p hint_m
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = (2 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 + JensenBranch.fOut L W s0 x) / 2) := ⟨_, rfl⟩
  obtain ⟨Lm, hLm⟩ : ∃ Lm : ℝ, Lm = (2 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ((1 - JensenBranch.fOut L W s0 x) / 2) := ⟨_, rfl⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hLf : (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) =
      Real.log 4 + Lp + Lm := by
    rw [hL, hLp, hLm]
    have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi
    linear_combination (Real.log 4) * h1
  have eGp : Gp L W s0 = Real.exp Lp := by rw [hLp]; rfl
  have eGm : Gm L W s0 = Real.exp Lm := by rw [hLm]; rfl
  have h1 := QSPBranch.exp_add_exp_ge Lp Lm
  have h2 := QSPBranch.exp_half_log_four (Lp + Lm)
  have hge := piMax_ge L W s0
  rw [hLf, show Real.log 4 + Lp + Lm = Real.log 4 + (Lp + Lm) by ring, ← h2]
  rw [eGp, eGm] at hge
  linarith

/-- **Corollary 5.3(ii), total flip, on every extreme branch.** -/
theorem total_flip_any (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] s0 W ((L + 1 : ℕ) : ℤ) ≠ 0)
    (hext : ((∀ z ∈ (aPoly L W s0 0).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 0).roots, 1 ≤ ‖z‖)) ∧
      ((∀ z ∈ (aPoly L W s0 1).roots, ‖z‖ ≤ 1) ∨ (∀ z ∈ (aPoly L W s0 1).roots, 1 ≤ ‖z‖)))
    (hf : ∀ x : ℝ, |JensenBranch.fOut L W s0 x| < 1) :
    ∑ l, Real.log (1 - JensenBranch.flipProb L W l)⁻¹ ≤
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) / 2) := by
  have hPi := extreme_pi_ge_any L W s0 hW hc hext hf
  have hprod : ∏ l, (1 - JensenBranch.flipProb L W l) = noFlipProd L W := by
    simp [JensenBranch.flipProb, noFlipProd]
  have hpos : 0 < noFlipProd L W := lt_of_lt_of_le (Real.exp_pos _) hPi
  have h0 : ∀ l, 0 ≤ JensenBranch.flipProb L W l := by
    intro l
    have hs := col_norm_sq _ (hW l.castSucc.succ) 0
    simp only [Fin.sum_univ_two] at hs
    unfold JensenBranch.flipProb
    nlinarith [sq_nonneg ‖W l.castSucc.succ 1 0‖]
  have h1 : ∀ l, JensenBranch.flipProb L W l < 1 := by
    intro l
    by_contra h
    push_neg at h
    have hx : ‖W l.castSucc.succ 0 0‖ ^ 2 = 0 := by
      unfold JensenBranch.flipProb at h
      nlinarith [sq_nonneg ‖W l.castSucc.succ 0 0‖]
    have hz : noFlipProd L W = 0 := by
      unfold noFlipProd
      exact Finset.prod_eq_zero (Finset.mem_univ l) hx
    linarith
  exact QSPBranch.flip_energy_bound (JensenBranch.flipProb L W) h0 h1 _ (by rw [hprod]; exact hPi)

/-- **The last inequality of Corollary 5.3(ii):** with `f² ≤ M < 1`,
`−L_f/2 = ½ (2π)⁻¹ ∫ log 1/(1 − f²) ≤ (2π)⁻¹ ∫ f² / (2(1 − M))`. -/
theorem energy_le_moment (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (M : ℝ)
    (hM : ∀ x : ℝ, JensenBranch.fOut L W s0 x ^ 2 ≤ M) (hM1 : M < 1) :
    -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) / 2) ≤
      (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), JensenBranch.fOut L W s0 x ^ 2) / (1 - M) / 2 := by
  have hgp : ∀ x : ℝ, ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ ^ 2 = (1 + JensenBranch.fOut L W s0 x) / 2 :=
    fun x => a_sq_on_circle L W s0 hW x
  have hcont : Continuous (JensenBranch.fOut L W s0) := by
    have e : JensenBranch.fOut L W s0 = fun x : ℝ => 2 * ‖(aPoly L W s0 0).eval (Complex.exp (x * I))‖ ^ 2 - 1 := by
      funext x; rw [hgp x]; ring
    rw [e]
    exact (continuous_const.mul (((aPoly L W s0 0).continuous.comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2)).sub continuous_const
  have hpos : ∀ x, 0 < 1 - JensenBranch.fOut L W s0 x ^ 2 := fun x => by linarith [hM x]
  have hI1 : IntervalIntegrable (fun x => Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const.sub (hcont.pow 2)).log (fun x => (hpos x).ne')).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun x => JensenBranch.fOut L W s0 x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hcont.pow 2).intervalIntegrable _ _
  have hle : ∫ x in (0 : ℝ)..(2 * Real.pi), -Real.log (1 - JensenBranch.fOut L W s0 x ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), JensenBranch.fOut L W s0 x ^ 2 / (1 - M) := by
    apply intervalIntegral.integral_mono_on (by positivity) hI1.neg (hI2.div_const _)
    intro x _
    show -Real.log (1 - JensenBranch.fOut L W s0 x ^ 2) ≤ JensenBranch.fOut L W s0 x ^ 2 / (1 - M)
    have hy0 : 0 ≤ JensenBranch.fOut L W s0 x ^ 2 := sq_nonneg _
    have h1 := QSPBranch.energy_le_ratio hy0 (by linarith [hM x])
    rw [Real.log_inv] at h1
    have h2 : JensenBranch.fOut L W s0 x ^ 2 / (1 - JensenBranch.fOut L W s0 x ^ 2) ≤
        JensenBranch.fOut L W s0 x ^ 2 / (1 - M) :=
      div_le_div_of_nonneg_left hy0 (by linarith) (by linarith [hM x])
    linarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_div] at hle
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hle hc
  calc -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) / 2)
      = ((2 * Real.pi)⁻¹ * -(∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2))) / 2 := by
        ring
    _ ≤ ((2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..(2 * Real.pi), JensenBranch.fOut L W s0 x ^ 2) / (1 - M))) / 2 := by
        linarith
    _ = (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), JensenBranch.fOut L W s0 x ^ 2) / (1 - M) / 2 := by
        ring

end circuit

end ExtremeMax

#print axioms ExtremeMax.mahler_sq
#print axioms ExtremeMax.alg_gap
#print axioms ExtremeMax.pi_gap
#print axioms ExtremeMax.pi_le_max
#print axioms ExtremeMax.pi_eq_max_iff
#print axioms ExtremeMax.extreme_pi_ge_any
#print axioms ExtremeMax.total_flip_any
#print axioms ExtremeMax.energy_le_moment
