/-
NnfRows.lean — Theorem A.19, step 5: the row sums (round 1, 1 Dec 2026; written by Claude).

A row of `G − I` is read along the walk of `NnfWalk` away from the row's gate. With the flip amplitudes `β` of the gates passed, in
the order they are passed, and `σ = Σ β` their total:

  * `row_up_pm`   upwards from charge ±1 (frequency starting at any `S₀` that is not approaching zero sum): the zero-sum mass at
                  charge ±1, summed over all steps, is at most `(cosh 2σ − 1)/2`;
  * `row_up_ax`   upwards from the axis (charge 0, `S₀ = 0`, the X coordinate of `W₀`): at most `√2 (sinh 2σ / 2 − σ)`;
  * `row_down`    downwards from charge ±1 at `S₀ = chg` (the start's own charge counts): an entry at gate `l ≥ 1` is the zero-sum
                  state before gate `l` followed by that gate without a phase, so it weighs `(1 + β_l²)` at charge ±1 and `2√2 β_l` on
                  the axis; at `W₀` all three charges count. Total at most
                  `(cosh 2σ − 1)/2 + (cosh 2σ − 1 − 2σ²) + (sinh 2σ − 2σ)/√2`;
  * `row_mid`, `row_top_pm`, `row_top_ax`   with `a + a' ≤ s` these are at most `s² + τ(s)`,
                  `τ(s) = cosh 2s + 2e^{2s} − 3 − 4s − 6s²` (the paper's `τ`).

The upward bounds use the harvest inequality of `NnfHarvest` with the inflows bounded by the class masses of `NnfMass`; the
downward bound adds the axis entries (order ≥ 3, by `col_low` and the order-2 bound 0) and the factor `β_l²`, telescoped with `hyp1`.
-/
import Mathlib
import NnfGate
import NnfWalk
import NnfMass
import NnfHarvest

open Finset NnfWalk NnfMass NnfHarvest

noncomputable section

namespace NnfRows

/-! ## Functions of the summed amplitude -/

def Fu (σ : ℝ) : ℝ := (Real.cosh (2 * σ) - 1) / 2
def hF (σ : ℝ) : ℝ := Real.cosh (2 * σ) - 1 - 2 * σ ^ 2
def gF (σ : ℝ) : ℝ := Real.sinh (2 * σ) - 2 * σ
def Fa (σ : ℝ) : ℝ := Real.sinh (2 * σ) / 2 - σ

/-- The paper's `τ(s) = cosh 2s + 2e^{2s} − 3 − 4s − 6s²`. -/
def tau (s : ℝ) : ℝ := Real.cosh (2 * s) + 2 * Real.exp (2 * s) - 3 - 4 * s - 6 * s ^ 2

lemma Fu_zero : Fu 0 = 0 := by simp [Fu]
lemma hF_zero : hF 0 = 0 := by simp [hF]
lemma Fa_zero : Fa 0 = 0 := by simp [Fa]

lemma Fu_eq (x : ℝ) : Fu x = x ^ 2 + hF x / 2 := by unfold Fu hF; ring

lemma tau_eq (s : ℝ) : tau s = 3 * hF s + 2 * gF s := by
  unfold tau hF gF
  rw [← Real.cosh_add_sinh]
  ring

lemma hF_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ hF σ := by unfold hF; linarith [cosh_two_ge hσ]
lemma gF_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ gF σ := by unfold gF; linarith [sinh_two_ge hσ]

lemma hF_super {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : hF a + hF b ≤ hF (a + b) := by
  unfold hF
  rw [show 2 * (a + b) = 2 * a + 2 * b by ring, Real.cosh_add]
  have ca := cosh_two_ge ha
  have cb := cosh_two_ge hb
  have sa := sinh_two_ge ha
  have sb := sinh_two_ge hb
  have p1 : 0 ≤ (Real.cosh (2 * a) - 1) * (Real.cosh (2 * b) - 1) :=
    mul_nonneg (by nlinarith [sq_nonneg a]) (by nlinarith [sq_nonneg b])
  have p2 : (2 * a) * (2 * b) ≤ Real.sinh (2 * a) * Real.sinh (2 * b) :=
    mul_le_mul sa sb (by linarith) (by linarith)
  linarith

lemma gF_super {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : gF a + gF b ≤ gF (a + b) := by
  unfold gF
  rw [show 2 * (a + b) = 2 * a + 2 * b by ring, Real.sinh_add]
  have sa := sinh_two_ge ha
  have sb := sinh_two_ge hb
  have p1 : 0 ≤ Real.sinh (2 * a) * (Real.cosh (2 * b) - 1) :=
    mul_nonneg (by linarith) (by linarith [Real.one_le_cosh (2 * b)])
  have p2 : 0 ≤ Real.sinh (2 * b) * (Real.cosh (2 * a) - 1) :=
    mul_nonneg (by linarith) (by linarith [Real.one_le_cosh (2 * a)])
  linarith

lemma hF_mono {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : hF a ≤ hF s := by
  have h1 := hF_super ha (sub_nonneg.mpr h)
  have e : a + (s - a) = s := by ring
  rw [e] at h1
  have := hF_nonneg (sub_nonneg.mpr h)
  linarith

lemma gF_mono {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : gF a ≤ gF s := by
  have h1 := gF_super ha (sub_nonneg.mpr h)
  have e : a + (s - a) = s := by ring
  rw [e] at h1
  have := gF_nonneg (sub_nonneg.mpr h)
  linarith

/-- One step of the upward bound from charge ±1. -/
lemma hypU {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    β * Real.sinh (2 * σ) + β ^ 2 * Real.cosh (2 * σ) ≤ Fu (σ + β) - Fu σ := by
  unfold Fu
  rw [show 2 * (σ + β) = 2 * σ + 2 * β by ring, Real.cosh_add]
  have hc := cosh_two_ge hβ
  have hs := sinh_two_ge hβ
  have c0 : 0 ≤ Real.cosh (2 * σ) := (Real.cosh_pos _).le
  have s0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
  have m1 := mul_le_mul_of_nonneg_left hc c0
  have m2 := mul_le_mul_of_nonneg_left hs s0
  linarith

/-- One step of the upward bound from the axis. -/
lemma hypA {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    β * (Real.cosh (2 * σ) - 1) + β ^ 2 * Real.sinh (2 * σ) ≤ Fa (σ + β) - Fa σ := by
  unfold Fa
  rw [show 2 * (σ + β) = 2 * σ + 2 * β by ring, Real.sinh_add]
  have hc := cosh_two_ge hβ
  have hs := sinh_two_ge hβ
  have c0 : 0 ≤ Real.cosh (2 * σ) := (Real.cosh_pos _).le
  have s0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
  have m1 := mul_le_mul_of_nonneg_left hc s0
  have m2 := mul_le_mul_of_nonneg_left hs c0
  linarith

/-! ## Telescoping along the gates -/

lemma σs_succ (β : ℕ → ℝ) (k : ℕ) : σs β (k + 1) = σs β k + β k := by
  simp only [σs, Finset.sum_range_succ]

lemma σs_zero (β : ℕ → ℝ) : σs β 0 = 0 := by simp [σs]

lemma σs_nonneg (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (k : ℕ) : 0 ≤ σs β k :=
  Finset.sum_nonneg fun j _ => hβ j

lemma telescope (F : ℝ → ℝ) (β : ℕ → ℝ) (t : ℕ → ℝ) (K : ℕ)
    (h : ∀ k < K, t k ≤ F (σs β k + β k) - F (σs β k)) :
    ∑ k ∈ range K, t k ≤ F (σs β K) - F 0 := by
  have e := Finset.sum_range_sub (fun k => F (σs β k)) K
  simp only [σs_zero] at e
  rw [← e]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [σs_succ]
  exact h k (Finset.mem_range.mp hk)

/-! ## Walk facts -/

/-- The walk with gates `β`, phases on, started at charge `c` and frequency `S₀`. -/
def Wu (β : ℕ → ℝ) (c : Fin 3) (S₀ : ℤ) : ℕ → St :=
  walkW (fun j => NnfGate.wgt (β j)) true (start c S₀)

/-- Zero-sum mass at charge ±1. -/
def Hz (w : St) : ℝ := ∑ o, hv w o

/-- Zero-sum mass on the axis. -/
def Az (w : St) : ℝ := ∑ o, w o 1 0

lemma sum_cls (f : Fin 4 → ℝ) (k : ℕ) :
    (∑ o', ∑ o, if capAdd o k = o' then f o else 0) = ∑ o, f o := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp

lemma inflow_sum (β : ℝ) (w : St) (R : ℤ) :
    ∑ o', inflow β w R o' =
      (∑ o, Real.sqrt 2 * β * wm w R o 1 nz) + ∑ o, β ^ 2 * (mass w R o 0 + mass w R o 2) := by
  have e1 : (∑ o', ∑ o, if capAdd o 1 = o' then Real.sqrt 2 * β * wm w R o 1 nz else 0) =
      ∑ o, Real.sqrt 2 * β * wm w R o 1 nz := sum_cls (fun o => Real.sqrt 2 * β * wm w R o 1 nz) 1
  have e2 : (∑ o', ∑ o, if capAdd o 2 = o' then β ^ 2 * (mass w R o 0 + mass w R o 2) else 0) =
      ∑ o, β ^ 2 * (mass w R o 0 + mass w R o 2) :=
    sum_cls (fun o => β ^ 2 * (mass w R o 0 + mass w R o 2)) 2
  unfold inflow
  rw [Finset.sum_add_distrib, e1, e2]

lemma pt_le_mass (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (hR : 0 ≤ R) (o : Fin 4) (d : Fin 3) :
    w o d 0 ≤ mass w R o d := by
  unfold mass
  exact Finset.single_le_sum (f := fun S => w o d S) (fun S _ => hw o d S)
    (Finset.mem_Icc.mpr ⟨by linarith, hR⟩)

lemma wm_nz_le (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (o : Fin 4) (d : Fin 3) :
    wm w R o d nz ≤ mass w R o d := by
  unfold wm mass
  refine Finset.sum_le_sum fun S _ => ?_
  unfold nz
  split_ifs <;> linarith [hw o d S]

lemma psi0_start (c : Fin 3) (S₀ : ℤ) (hS : phiO c S₀ = 0) (R : ℤ) (o : Fin 4) :
    ∑ d, wm (start c S₀) R o d (phiO d) = 0 := by
  unfold wm
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun S _ => ?_
  unfold start
  split_ifs with h
  · obtain ⟨-, rfl, rfl⟩ := h
    rw [hS, zero_mul]
  · rw [mul_zero]

lemma phiO_chg0 : phiO 0 (NnfGate.chg 0) = 0 := by
  rw [phiO_0, if_neg]
  exact (by decide : ¬ ((1 : ℤ) < 0))

lemma phiO_chg2 : phiO 2 (NnfGate.chg 2) = 0 := by
  rw [phiO_2, if_neg]
  exact (by decide : ¬ ((0 : ℤ) < -1))

lemma phiO_chg (c : Fin 3) (hc : c ≠ 1) : phiO c (NnfGate.chg c) = 0 := by
  fin_cases c
  · exact phiO_chg0
  · exact absurd rfl hc
  · exact phiO_chg2

/-- From the axis at `S₀ = 0` the order-0 axis mass sits at `S = 0`, so it sends no single inflow. -/
lemma ax_nz (β : ℕ → ℝ) (k : ℕ) (R : ℤ) : wm (Wu β 1 0 k) R 0 1 nz = 0 := by
  unfold wm
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h : Wu β 1 0 k 0 1 S = 0
  · rw [h, mul_zero]
  · have hS := (ax_order0 (fun j => NnfGate.wgt (β j)) true 0 k 1 S h).2
    subst hS
    simp [nz]

/-! ## Inflows -/

lemma inflow_pm {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ)
    (hB : BndPm σ (mass w R)) :
    ∑ o', inflow β w R o' ≤ Fu (σ + β) - Fu σ := by
  rw [inflow_sum]
  simp only [BndPm, Cc, Yc] at hB
  obtain ⟨c0, c1, c2, c3, y0, y1, y2, y3⟩ := hB
  have p : 0 ≤ Real.sqrt 2 * β := mul_nonneg (Real.sqrt_nonneg 2) hβ
  have a0 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 0 1) p
  have a1 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 1 1) p
  have a2 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 2 1) p
  have a3 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 3 1) p
  have hY : Real.sqrt 2 * (mass w R 0 1 + mass w R 1 1 + mass w R 2 1 + mass w R 3 1) ≤
      Real.sinh (2 * σ) := by linarith
  have s2 := mul_le_mul_of_nonneg_left hY hβ
  have hC : (mass w R 0 0 + mass w R 0 2) + (mass w R 1 0 + mass w R 1 2) + (mass w R 2 0 + mass w R 2 2) +
      (mass w R 3 0 + mass w R 3 2) ≤ Real.cosh (2 * σ) := by linarith
  have s3 := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
  have hU := hypU hσ hβ
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith

lemma inflow_ax {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ)
    (hB : BndAx σ (mass w R)) (h0 : wm w R 0 1 nz = 0) :
    ∑ o', inflow β w R o' ≤ Real.sqrt 2 * (Fa (σ + β) - Fa σ) := by
  rw [inflow_sum]
  simp only [BndAx, Cc, Yc] at hB
  obtain ⟨c0, c1, c2, c3, y0, y1, y2, y3⟩ := hB
  have p : 0 ≤ Real.sqrt 2 * β := mul_nonneg (Real.sqrt_nonneg 2) hβ
  have a1 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 1 1) p
  have a2 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 2 1) p
  have a3 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 3 1) p
  have hY : Real.sqrt 2 * (mass w R 1 1 + mass w R 2 1 + mass w R 3 1) ≤
      Real.sqrt 2 * (Real.cosh (2 * σ) - 1) := by linarith
  have s2 := mul_le_mul_of_nonneg_left hY hβ
  have hC : (mass w R 0 0 + mass w R 0 2) + (mass w R 1 0 + mass w R 1 2) + (mass w R 2 0 + mass w R 2 2) +
      (mass w R 3 0 + mass w R 3 2) ≤ Real.sqrt 2 * Real.sinh (2 * σ) := by linarith
  have s3 := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
  have hA := mul_le_mul_of_nonneg_left (hypA hσ hβ) (Real.sqrt_nonneg 2)
  rw [Fin.sum_univ_four, Fin.sum_univ_four, h0]
  linarith

/-! ## Upward rows -/

/-- **Upwards from charge ±1.** -/
theorem row_up_pm (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (c : Fin 3) (hc : c ≠ 1) (S₀ : ℤ)
    (hS : phiO c S₀ = 0) (K : ℕ) :
    ∑ k ∈ range K, Hz (Wu β c S₀ (k + 1)) ≤ Fu (σs β K) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |S₀| + K := ⟨_, rfl⟩
  have hR : |S₀| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hR0 : 0 ≤ R := by
    have := abs_nonneg S₀
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    linarith
  have hw : ∀ k o d S, 0 ≤ Wu β c S₀ k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg c S₀)
  have hh : ∀ o', ∑ k ∈ range K, hv (Wu β c S₀ (k + 1)) o' ≤
      ∑ k ∈ range K, inflow (β k) (Wu β c S₀ k) R o' := by
    intro o'
    have h := harvest_total β hβ (start c S₀) (start_nonneg c S₀) |S₀| R (start_supp c S₀) K hR hR0 o'
    rw [psi0_start c S₀ hS R o', zero_add] at h
    exact h
  have step : ∀ k < K, ∑ o', inflow (β k) (Wu β c S₀ k) R o' ≤ Fu (σs β k + β k) - Fu (σs β k) := by
    intro k hk
    have hB : BndPm (σs β k) (mass (Wu β c S₀ k) R) := bounds_pm β hβ true c hc S₀ R K hR k hk.le
    exact inflow_pm (hβ k) (σs_nonneg β hβ k) _ (hw k) R hB
  have T := telescope Fu β (fun k => ∑ o', inflow (β k) (Wu β c S₀ k) R o') K step
  rw [Fu_zero, sub_zero] at T
  calc ∑ k ∈ range K, Hz (Wu β c S₀ (k + 1))
      = ∑ o', ∑ k ∈ range K, hv (Wu β c S₀ (k + 1)) o' := by unfold Hz; exact Finset.sum_comm
    _ ≤ ∑ o', ∑ k ∈ range K, inflow (β k) (Wu β c S₀ k) R o' := Finset.sum_le_sum fun o' _ => hh o'
    _ = ∑ k ∈ range K, ∑ o', inflow (β k) (Wu β c S₀ k) R o' := Finset.sum_comm
    _ ≤ Fu (σs β K) := T

/-- **Upwards from the axis.** -/
theorem row_up_ax (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (K : ℕ) :
    ∑ k ∈ range K, Hz (Wu β 1 0 (k + 1)) ≤ Real.sqrt 2 * Fa (σs β K) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |(0 : ℤ)| + K := ⟨_, rfl⟩
  have hR : |(0 : ℤ)| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hR0 : 0 ≤ R := by
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    rw [hRdef, abs_zero]
    linarith
  have hw : ∀ k o d S, 0 ≤ Wu β 1 0 k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg 1 0)
  have hh : ∀ o', ∑ k ∈ range K, hv (Wu β 1 0 (k + 1)) o' ≤
      ∑ k ∈ range K, inflow (β k) (Wu β 1 0 k) R o' := by
    intro o'
    have h := harvest_total β hβ (start 1 0) (start_nonneg 1 0) |(0 : ℤ)| R (start_supp 1 0) K hR hR0 o'
    rw [psi0_start 1 0 (phiO_1 0) R o', zero_add] at h
    exact h
  have step : ∀ k < K, ∑ o', inflow (β k) (Wu β 1 0 k) R o' ≤
      Real.sqrt 2 * Fa (σs β k + β k) - Real.sqrt 2 * Fa (σs β k) := by
    intro k hk
    have hB : BndAx (σs β k) (mass (Wu β 1 0 k) R) := bounds_ax β hβ true 0 R K hR k hk.le
    have := inflow_ax (hβ k) (σs_nonneg β hβ k) _ (hw k) R hB (ax_nz β k R)
    linarith
  have T := telescope (fun σ => Real.sqrt 2 * Fa σ) β (fun k => ∑ o', inflow (β k) (Wu β 1 0 k) R o') K step
  simp only [Fa_zero, mul_zero, sub_zero] at T
  calc ∑ k ∈ range K, Hz (Wu β 1 0 (k + 1))
      = ∑ o', ∑ k ∈ range K, hv (Wu β 1 0 (k + 1)) o' := by unfold Hz; exact Finset.sum_comm
    _ ≤ ∑ o', ∑ k ∈ range K, inflow (β k) (Wu β 1 0 k) R o' := Finset.sum_le_sum fun o' _ => hh o'
    _ = ∑ k ∈ range K, ∑ o', inflow (β k) (Wu β 1 0 k) R o' := Finset.sum_comm
    _ ≤ Real.sqrt 2 * Fa (σs β K) := T

/-! ## Downward rows -/

/-- Zero-sum masses of the downward walk after `k` gates: at charge ±1 at most `cosh 2σ − 1` (orders ≥ 2), on the axis at most
`(sinh 2σ − 2σ)/√2` (orders ≥ 3). -/
lemma hz_le (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (c : Fin 3) (hc : c ≠ 1) (R : ℤ) (K : ℕ)
    (hR : |NnfGate.chg c| + K ≤ R) (k : ℕ) (hk : k ≤ K) :
    Hz (Wu β c (NnfGate.chg c) k) ≤ Real.cosh (2 * σs β k) - 1 ∧
      Real.sqrt 2 * Az (Wu β c (NnfGate.chg c) k) ≤ gF (σs β k) := by
  have hR0 : 0 ≤ R := by
    have := abs_nonneg (NnfGate.chg c)
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    linarith
  have hB : BndPm (σs β k) (mass (Wu β c (NnfGate.chg c) k) R) :=
    bounds_pm β hβ true c hc (NnfGate.chg c) R K hR k hk
  simp only [BndPm, Cc, Yc] at hB
  obtain ⟨c0, c1, c2, c3, y0, y1, y2, y3⟩ := hB
  have hw : ∀ o d S, 0 ≤ Wu β c (NnfGate.chg c) k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg c _) k
  have pm : ∀ o d, Wu β c (NnfGate.chg c) k o d 0 ≤ mass (Wu β c (NnfGate.chg c) k) R o d :=
    fun o d => pt_le_mass _ hw R hR0 o d
  have z0 : ∀ d, Wu β c (NnfGate.chg c) k 0 d 0 = 0 := by
    intro d
    by_contra h
    have := ((col_low (fun j => NnfGate.wgt (β j)) c hc k).1 d 0 h).2
    simp at this
  have z1 : Wu β c (NnfGate.chg c) k 1 1 0 = 0 := by
    by_contra h
    have := (col_low (fun j => NnfGate.wgt (β j)) c hc k).2 0 h
    simp at this
  constructor
  · unfold Hz hv
    rw [Fin.sum_univ_four, z0 0, z0 2]
    have := pm 1 0
    have := pm 1 2
    have := pm 2 0
    have := pm 2 2
    have := pm 3 0
    have := pm 3 2
    linarith
  · unfold Az
    rw [Fin.sum_univ_four, z0 1, z1]
    have m2 := mul_le_mul_of_nonneg_left (pm 2 1) (Real.sqrt_nonneg 2)
    have m3 := mul_le_mul_of_nonneg_left (pm 3 1) (Real.sqrt_nonneg 2)
    unfold gF
    linarith

/-- **Downwards from charge ±1.** Step `k` is the state before gate `k`; the entry at that gate weighs `(1 + β_k²)` from charge ±1
and `2√2 β_k` from the axis; after all `K` gates (at `W₀`) every charge counts. -/
theorem row_down (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (c : Fin 3) (hc : c ≠ 1) (K : ℕ) :
    ∑ k ∈ range K, ((1 + β k ^ 2) * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) +
      Hz (Wu β c (NnfGate.chg c) K) + Az (Wu β c (NnfGate.chg c) K) ≤
    Fu (σs β K) + hF (σs β K) + gF (σs β K) / Real.sqrt 2 := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |NnfGate.chg c| + K := ⟨_, rfl⟩
  have hR : |NnfGate.chg c| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hb := fun k (hk : k ≤ K) => hz_le β hβ c hc R K hR k hk
  -- split off the factor 1
  have e : ∑ k ∈ range K, ((1 + β k ^ 2) * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) =
      ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) k) +
      ∑ k ∈ range K, (β k ^ 2 * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the corrections telescope to `hF`
  have t1 : ∑ k ∈ range K, (β k ^ 2 * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) ≤ hF (σs β K) := by
    have T := telescope hF β (fun k => β k ^ 2 * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) K (fun k hk => by
      obtain ⟨h1, h2⟩ := hb k hk.le
      have σ0 := σs_nonneg β hβ k
      have m1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (β k))
      have m2 := mul_le_mul_of_nonneg_left h2 (by linarith [hβ k] : (0 : ℝ) ≤ 2 * β k)
      have H := hyp1 σ0 (hβ k)
      try dsimp only
      unfold hF
      unfold gF at m2
      linarith)
    rw [hF_zero, sub_zero] at T
    exact T
  -- the harvest at charge ±1, steps 0..K
  have hup := row_up_pm β hβ c hc (NnfGate.chg c) (phiO_chg c hc) K
  have e2 : ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) k) + Hz (Wu β c (NnfGate.chg c) K) =
      ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) (k + 1)) + Hz (Wu β c (NnfGate.chg c) 0) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  have h00 := (hb 0 (Nat.zero_le K)).1
  rw [σs_zero, mul_zero, Real.cosh_zero, sub_self] at h00
  -- the axis at `W₀`
  have az : Az (Wu β c (NnfGate.chg c) K) ≤ gF (σs β K) / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith [(hb K le_rfl).2]
  rw [e]
  linarith

/-! ## The row totals -/

lemma sqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_lt_sqrt_two.le

/-- **A middle row**: upwards with `a`, downwards with `a'`, `a + a' ≤ s`. -/
theorem row_mid {a a' s : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hs : a + a' ≤ s) :
    Fu a + (Fu a' + hF a' + gF a' / Real.sqrt 2) ≤ s ^ 2 + tau s := by
  have hs0 : 0 ≤ s := by linarith
  have h1 := hF_super ha ha'
  have h2 := hF_mono (by linarith : 0 ≤ a + a') hs
  have h3 := hF_mono ha' (by linarith : a' ≤ s)
  have h4 := gF_mono ha' (by linarith : a' ≤ s)
  have g0 := gF_nonneg ha'
  have hF0 := hF_nonneg hs0
  have gs0 := gF_nonneg hs0
  have q : gF a' / Real.sqrt 2 ≤ gF a' := div_le_self g0 sqrt2_ge_one
  have sq : a ^ 2 + a' ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_le_mul hs hs (by linarith) hs0, mul_nonneg ha ha']
  rw [Fu_eq, Fu_eq, tau_eq]
  linarith

/-- **The row of `W₀` at charge ±1** (upwards only). -/
theorem row_top_pm {s : ℝ} (hs : 0 ≤ s) : Fu s ≤ s ^ 2 + tau s := by
  rw [Fu_eq, tau_eq]
  have := hF_nonneg hs
  have := gF_nonneg hs
  linarith

/-- **The axis row of `W₀`** (upwards only). -/
theorem row_top_ax {s : ℝ} (hs : 0 ≤ s) : Real.sqrt 2 * Fa s ≤ s ^ 2 + tau s := by
  have e : Real.sqrt 2 * Fa s = Real.sqrt 2 / 2 * gF s := by unfold Fa gF; ring
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have m := mul_le_mul_of_nonneg_right (show Real.sqrt 2 / 2 ≤ 1 by linarith) (gF_nonneg hs)
  rw [e, tau_eq]
  have := hF_nonneg hs
  have := gF_nonneg hs
  have := sq_nonneg s
  linarith

end NnfRows

#print axioms NnfRows.row_up_pm
#print axioms NnfRows.row_up_ax
#print axioms NnfRows.row_down
#print axioms NnfRows.row_mid
#print axioms NnfRows.row_top_pm
#print axioms NnfRows.row_top_ax
