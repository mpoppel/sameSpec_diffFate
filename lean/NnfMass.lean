/-
NnfMass.lean — Theorem A.19, step 3: masses of the charge walk by order (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Weights by order"): an induction over the gates, without generating functions: with
C = mass at charges ±1 and Z = √2 · mass at charge 0 (the weights (1, √2, 1) of the paper's count), split by order class 0, 1, 2, ≥3,
and σ the sum of the flip amplitudes passed so far,

  start at charge ±1:  C ≤ (1, 0, 2σ², cosh 2σ − 1 − 2σ²),       Z ≤ (0, 2σ, 0, sinh 2σ − 2σ);
  start at charge 0:   C ≤ √2 (0, 2σ, 0, sinh 2σ − 2σ),          Z ≤ √2 (1, 0, 2σ², cosh 2σ − 1 − 2σ²)

(`bounds_pm`, `bounds_ax`). The parity zeros are the paper's "paths between charges ±1 have an even number of singles". One step of a
gate with flip amplitude β moves the classes as in `class_step`; `step_pm`, `step_ax` check the bounds against cosh/sinh at σ + β
(`cosh_two_ge`, `hyp1`–`hyp4`).
-/
import Mathlib
import NnfGate
import NnfWalk

open Finset NnfWalk

noncomputable section

namespace NnfMass

/-! ## Hyperbolic inequalities -/

lemma cosh_two_ge {β : ℝ} (hβ : 0 ≤ β) : 1 + 2 * β ^ 2 ≤ Real.cosh (2 * β) := by
  rw [Real.cosh_two_mul, Real.cosh_sq]
  have h := Real.self_le_sinh_iff.mpr hβ
  nlinarith

lemma sinh_two_ge {β : ℝ} (hβ : 0 ≤ β) : 2 * β ≤ Real.sinh (2 * β) :=
  Real.self_le_sinh_iff.mpr (by linarith)

lemma hyp1 {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    Real.cosh (2 * σ) - 1 - 2 * σ ^ 2 + β ^ 2 * (Real.cosh (2 * σ) - 1) + 2 * β * (Real.sinh (2 * σ) - 2 * σ) ≤
      Real.cosh (2 * (σ + β)) - 1 - 2 * (σ + β) ^ 2 := by
  have e : 2 * (σ + β) = 2 * σ + 2 * β := by ring
  rw [e, Real.cosh_add]
  have hc := cosh_two_ge hβ
  have hs := sinh_two_ge hβ
  have c1 := Real.one_le_cosh (2 * σ)
  have s0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
  have A := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ Real.cosh (2 * σ))
  have B := mul_le_mul_of_nonneg_left hs s0
  have C : 0 ≤ β ^ 2 * (Real.cosh (2 * σ) - 1) := mul_nonneg (sq_nonneg β) (by linarith)
  nlinarith

lemma hyp2 {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    Real.sinh (2 * σ) - 2 * σ + 2 * β * (Real.cosh (2 * σ) - 1) ≤ Real.sinh (2 * (σ + β)) - 2 * (σ + β) := by
  have e : 2 * (σ + β) = 2 * σ + 2 * β := by ring
  rw [e, Real.sinh_add]
  have hc := cosh_two_ge hβ
  have hs := sinh_two_ge hβ
  have c1 := Real.one_le_cosh (2 * σ)
  have s0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
  have A := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ Real.cosh (2 * σ))
  have B : 0 ≤ Real.sinh (2 * σ) * (Real.cosh (2 * β) - 1) := mul_nonneg s0 (by nlinarith)
  nlinarith

lemma hyp3 {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    Real.sinh (2 * σ) - 2 * σ + β ^ 2 * Real.sinh (2 * σ) + 2 * β * (Real.cosh (2 * σ) - 1) ≤
      Real.sinh (2 * (σ + β)) - 2 * (σ + β) := by
  have e : 2 * (σ + β) = 2 * σ + 2 * β := by ring
  rw [e, Real.sinh_add]
  have hc := cosh_two_ge hβ
  have hs := sinh_two_ge hβ
  have c1 := Real.one_le_cosh (2 * σ)
  have s0 : 0 ≤ Real.sinh (2 * σ) := Real.sinh_nonneg_iff.mpr (by linarith)
  have A := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ Real.cosh (2 * σ))
  have B := mul_le_mul_of_nonneg_left hc s0
  have C : 0 ≤ β ^ 2 * Real.sinh (2 * σ) := mul_nonneg (sq_nonneg β) s0
  nlinarith

lemma hyp4 {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) :
    Real.cosh (2 * σ) - 1 - 2 * σ ^ 2 + 2 * β * (Real.sinh (2 * σ) - 2 * σ) ≤
      Real.cosh (2 * (σ + β)) - 1 - 2 * (σ + β) ^ 2 := by
  have h := hyp1 hσ hβ
  have c1 := Real.one_le_cosh (2 * σ)
  have : 0 ≤ β ^ 2 * (Real.cosh (2 * σ) - 1) := mul_nonneg (sq_nonneg β) (by linarith)
  linarith

/-! ## One step on the classes -/

/-- Charges ±1 (indices 0, 2) and charge 0 (index 1). -/
def Cc (M : Fin 4 → Fin 3 → ℝ) (o : Fin 4) : ℝ := M o 0 + M o 2

def Yc (M : Fin 4 → Fin 3 → ℝ) (o : Fin 4) : ℝ := M o 1

/-- The mass recursion of `NnfWalk.mass_step_le` with the weights of `NnfGate.wgt`. -/
def StepIneq (β : ℝ) (M M' : Fin 4 → Fin 3 → ℝ) : Prop :=
  ∀ o' d', M' o' d' ≤ ∑ o, ∑ d, if capAdd o (ordInc d d') = o' then NnfGate.wgt β d d' * M o d else 0

lemma v30 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
lemma v31 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
lemma v32 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- The step on the classes, with `r = √2`. -/
theorem class_step (β : ℝ) (M M' : Fin 4 → Fin 3 → ℝ) (h : StepIneq β M M') :
    Cc M' 0 ≤ Cc M 0 ∧
    Cc M' 1 ≤ Cc M 1 + 2 * Real.sqrt 2 * β * Yc M 0 ∧
    Cc M' 2 ≤ Cc M 2 + β ^ 2 * Cc M 0 + 2 * Real.sqrt 2 * β * Yc M 1 ∧
    Cc M' 3 ≤ Cc M 3 + β ^ 2 * (Cc M 1 + Cc M 2 + Cc M 3) + 2 * Real.sqrt 2 * β * (Yc M 2 + Yc M 3) ∧
    Yc M' 0 ≤ Yc M 0 ∧
    Yc M' 1 ≤ Yc M 1 + Real.sqrt 2 * β * Cc M 0 ∧
    Yc M' 2 ≤ Yc M 2 + Real.sqrt 2 * β * Cc M 1 ∧
    Yc M' 3 ≤ Yc M 3 + Real.sqrt 2 * β * (Cc M 2 + Cc M 3) := by
  have a00 := h 0 0; have a02 := h 0 2; have a01 := h 0 1
  have a10 := h 1 0; have a12 := h 1 2; have a11 := h 1 1
  have a20 := h 2 0; have a22 := h 2 2; have a21 := h 2 1
  have a30 := h 3 0; have a32 := h 3 2; have a31 := h 3 1
  simp (config := { decide := true }) only [Fin.sum_univ_four, Fin.sum_univ_three, NnfGate.wgt, Matrix.of_apply,
    v30, v31, v32, ↓reduceIte, zero_add, add_zero, one_mul] at a00 a02 a01 a10 a12 a11 a20 a22 a21 a30 a32 a31
  simp only [Cc, Yc]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The bounds -/

/-- Bounds for a walk started at charge ±1: C ≤ (1, 0, 2σ², cosh 2σ − 1 − 2σ²), √2·Y ≤ (0, 2σ, 0, sinh 2σ − 2σ). -/
def BndPm (σ : ℝ) (M : Fin 4 → Fin 3 → ℝ) : Prop :=
  Cc M 0 ≤ 1 ∧ Cc M 1 ≤ 0 ∧ Cc M 2 ≤ 2 * σ ^ 2 ∧ Cc M 3 ≤ Real.cosh (2 * σ) - 1 - 2 * σ ^ 2 ∧
  Real.sqrt 2 * Yc M 0 ≤ 0 ∧ Real.sqrt 2 * Yc M 1 ≤ 2 * σ ∧ Real.sqrt 2 * Yc M 2 ≤ 0 ∧
  Real.sqrt 2 * Yc M 3 ≤ Real.sinh (2 * σ) - 2 * σ

/-- Bounds for a walk started at charge 0: C ≤ √2 (0, 2σ, 0, sinh 2σ − 2σ), √2·Y ≤ √2 (1, 0, 2σ², cosh 2σ − 1 − 2σ²). -/
def BndAx (σ : ℝ) (M : Fin 4 → Fin 3 → ℝ) : Prop :=
  Cc M 0 ≤ 0 ∧ Cc M 1 ≤ Real.sqrt 2 * (2 * σ) ∧ Cc M 2 ≤ 0 ∧
  Cc M 3 ≤ Real.sqrt 2 * (Real.sinh (2 * σ) - 2 * σ) ∧
  Real.sqrt 2 * Yc M 0 ≤ Real.sqrt 2 ∧ Real.sqrt 2 * Yc M 1 ≤ 0 ∧
  Real.sqrt 2 * Yc M 2 ≤ Real.sqrt 2 * (2 * σ ^ 2) ∧
  Real.sqrt 2 * Yc M 3 ≤ Real.sqrt 2 * (Real.cosh (2 * σ) - 1 - 2 * σ ^ 2)

lemma sqrt2_mul (x : ℝ) : Real.sqrt 2 * (Real.sqrt 2 * x) = 2 * x := by
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]

theorem step_pm {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (M M' : Fin 4 → Fin 3 → ℝ) (h : StepIneq β M M')
    (hb : BndPm σ M) : BndPm (σ + β) M' := by
  obtain ⟨i0, i1, i2, i3, j0, j1, j2, j3⟩ := class_step β M M' h
  obtain ⟨c0, c1, c2, c3, z0, z1, z2, z3⟩ := hb
  have s0 := Real.sqrt_nonneg 2
  have b2 : 0 ≤ β ^ 2 := sq_nonneg β
  have m2 : ∀ {x y : ℝ}, x ≤ y → 2 * β * x ≤ 2 * β * y := fun hxy => mul_le_mul_of_nonneg_left hxy (by linarith)
  have mb : ∀ {x y : ℝ}, x ≤ y → β ^ 2 * x ≤ β ^ 2 * y := fun hxy => mul_le_mul_of_nonneg_left hxy b2
  have ms : ∀ {x y : ℝ}, x ≤ y → Real.sqrt 2 * x ≤ Real.sqrt 2 * y := fun hxy => mul_le_mul_of_nonneg_left hxy s0
  have e1 := ms j1
  have e2 := ms j2
  have e3 := ms j3
  have k1 := sqrt2_mul (β * Cc M 0)
  have k2 := sqrt2_mul (β * Cc M 1)
  have k3 := sqrt2_mul (β * (Cc M 2 + Cc M 3))
  have n0 := m2 z0
  have n1 := m2 z1
  have n23 := m2 (add_le_add z2 z3)
  have p0 := m2 c0
  have p1 := m2 c1
  have p23 := m2 (add_le_add c2 c3)
  have q0 := mb c0
  have q123 := mb (add_le_add (add_le_add c1 c2) c3)
  have y1 := hyp1 hσ hβ
  have y2 := hyp2 hσ hβ
  have e0 := ms j0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [i0, c0]
  · linarith only [i1, c1, n0]
  · linarith only [i2, c2, q0, n1, b2]
  · linarith only [i3, c3, q123, n23, y1]
  · linarith only [e0, z0]
  · linarith only [e1, k1, z1, p0]
  · linarith only [e2, k2, z2, p1]
  · linarith only [e3, k3, z3, p23, y2]

theorem step_ax {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (M M' : Fin 4 → Fin 3 → ℝ) (h : StepIneq β M M')
    (hb : BndAx σ M) : BndAx (σ + β) M' := by
  obtain ⟨i0, i1, i2, i3, j0, j1, j2, j3⟩ := class_step β M M' h
  obtain ⟨c0, c1, c2, c3, z0, z1, z2, z3⟩ := hb
  have s0 := Real.sqrt_nonneg 2
  have b2 : 0 ≤ β ^ 2 := sq_nonneg β
  have sb : 0 ≤ Real.sqrt 2 * β ^ 2 := mul_nonneg s0 b2
  have m2 : ∀ {x y : ℝ}, x ≤ y → 2 * β * x ≤ 2 * β * y := fun hxy => mul_le_mul_of_nonneg_left hxy (by linarith)
  have mb : ∀ {x y : ℝ}, x ≤ y → β ^ 2 * x ≤ β ^ 2 * y := fun hxy => mul_le_mul_of_nonneg_left hxy b2
  have ms : ∀ {x y : ℝ}, x ≤ y → Real.sqrt 2 * x ≤ Real.sqrt 2 * y := fun hxy => mul_le_mul_of_nonneg_left hxy s0
  have e0 := ms j0
  have e1 := ms j1
  have e2 := ms j2
  have e3 := ms j3
  have k1 := sqrt2_mul (β * Cc M 0)
  have k2 := sqrt2_mul (β * Cc M 1)
  have k3 := sqrt2_mul (β * (Cc M 2 + Cc M 3))
  have n0 := m2 z0
  have n1 := m2 z1
  have n23 := m2 (add_le_add z2 z3)
  have p0 := m2 c0
  have p1 := m2 c1
  have p23 := m2 (add_le_add c2 c3)
  have q0 := mb c0
  have q123 := mb (add_le_add (add_le_add c1 c2) c3)
  have y3 := ms (hyp3 hσ hβ)
  have y4 := ms (hyp4 hσ hβ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [i0, c0]
  · linarith only [i1, c1, n0]
  · linarith only [i2, c2, q0, n1]
  · linarith only [i3, c3, q123, n23, y3]
  · linarith only [e0, z0]
  · linarith only [e1, k1, z1, p0]
  · linarith only [e2, k2, z2, p1, sb]
  · linarith only [e3, k3, z3, p23, y4]

/-! ## The walk -/

/-- A walk started at charge `c`, frequency `S₀`, order 0, with mass 1. -/
def start (c : Fin 3) (S₀ : ℤ) : St := fun o d S => if o = 0 ∧ d = c ∧ S = S₀ then 1 else 0

lemma start_nonneg (c : Fin 3) (S₀ : ℤ) : ∀ o d S, 0 ≤ start c S₀ o d S := by
  intro o d S; unfold start; split_ifs <;> norm_num

lemma start_supp (c : Fin 3) (S₀ : ℤ) : Supp (start c S₀) |S₀| := by
  intro o d S h
  unfold start at h
  split_ifs at h with hh
  · exact le_of_eq (by rw [hh.2.2])
  · exact absurd rfl h

lemma mass_start (c : Fin 3) (S₀ R : ℤ) (hR : |S₀| ≤ R) (o : Fin 4) (d : Fin 3) :
    mass (start c S₀) R o d = if o = 0 ∧ d = c then 1 else 0 := by
  unfold mass start
  have hm : S₀ ∈ Icc (-R) R := Finset.mem_Icc.mpr (abs_le.mp hR)
  by_cases h : o = 0 ∧ d = c
  · obtain ⟨rfl, rfl⟩ := h
    simp [hm]
  · rw [if_neg h]
    rw [Finset.sum_eq_zero]
    intro S _
    rw [if_neg]
    tauto

lemma wgt_nonneg {β : ℝ} (hβ : 0 ≤ β) (d d' : Fin 3) : 0 ≤ NnfGate.wgt β d d' := by
  have s0 := Real.sqrt_nonneg 2
  fin_cases d <;> fin_cases d' <;> simp [NnfGate.wgt] <;>
    positivity

/-- Partial sums of the flip amplitudes. -/
def σs (β : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, β j

lemma Supp_mono {w : St} {R R' : ℤ} (h : Supp w R) (hR : R ≤ R') : Supp w R' :=
  fun o d S hS => (h o d S hS).trans hR

/-- The walk's masses obey `StepIneq` at every step inside the window. -/
lemma walk_step (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (b : Bool) (c : Fin 3) (S₀ R : ℤ) (k : ℕ)
    (hR : |S₀| + k ≤ R) :
    StepIneq (β k) (mass (walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) k) R)
      (mass (walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) (k + 1)) R) := by
  intro o' d'
  have hs := Supp_mono (walkW_supp (fun j => NnfGate.wgt (β j)) b _ _ (start_supp c S₀) k) hR
  exact mass_step_le _ (wgt_nonneg (hβ k)) b _
    (walkW_nonneg _ (fun j => wgt_nonneg (hβ j)) b _ (start_nonneg c S₀) k) R hs o' d'

/-- **Masses of a walk started at charge ±1.** -/
theorem bounds_pm (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (b : Bool) (c : Fin 3) (hc : c ≠ 1) (S₀ R : ℤ) (K : ℕ)
    (hR : |S₀| + K ≤ R) :
    ∀ k ≤ K, BndPm (σs β k) (mass (walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) k) R) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : |S₀| ≤ R := by linarith
    simp only [walkW, σs, Finset.range_zero, Finset.sum_empty, BndPm, Cc, Yc, mass_start c S₀ R h0]
    fin_cases c <;> simp_all
  | succ k ih =>
    intro hk
    have hσ : 0 ≤ σs β k := Finset.sum_nonneg fun j _ => hβ j
    have e : σs β (k + 1) = σs β k + β k := Finset.sum_range_succ _ _
    rw [e]
    have hk' : ((k : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hk
    exact step_pm hσ (hβ k) _ _ (walk_step β hβ b c S₀ R k (by linarith)) (ih (by omega))

/-- **Masses of a walk started at charge 0.** -/
theorem bounds_ax (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (b : Bool) (S₀ R : ℤ) (K : ℕ) (hR : |S₀| + K ≤ R) :
    ∀ k ≤ K, BndAx (σs β k) (mass (walkW (fun j => NnfGate.wgt (β j)) b (start 1 S₀) k) R) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : |S₀| ≤ R := by linarith
    simp only [walkW, σs, Finset.range_zero, Finset.sum_empty, BndAx, Cc, Yc, mass_start 1 S₀ R h0]
    simp
  | succ k ih =>
    intro hk
    have hσ : 0 ≤ σs β k := Finset.sum_nonneg fun j _ => hβ j
    have e : σs β (k + 1) = σs β k + β k := Finset.sum_range_succ _ _
    rw [e]
    have hk' : ((k : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hk
    exact step_ax hσ (hβ k) _ _ (walk_step β hβ b 1 S₀ R k (by linarith)) (ih (by omega))

end NnfMass

#print axioms NnfMass.class_step
#print axioms NnfMass.step_pm
#print axioms NnfMass.step_ax
#print axioms NnfMass.bounds_pm
#print axioms NnfMass.bounds_ax
