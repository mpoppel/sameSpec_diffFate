/-
NnfHarvest.lean — Theorem A.19, step 4: zero-sum paths are charged to their last change (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Charging a path to its last change"): a potential argument on the walk of `NnfWalk`. A state at
charge +1 with frequency S < 0 (or charge −1 with S > 0) is "approaching" zero sum; a keep moves it one step towards S = 0, and a state
at zero sum leaves it at the next keep; only a change can create approaching mass. With the test functions `phiO` (approaching) and `phiN`
(approaching or at zero sum), one shifted step satisfies, class by class (`harvest_step`),
    Ψ_{k+1}(phiN) ≤ Ψ_k(phiO) + In_k,
where In_k is the flow of changes into approaching states: singles from charge 0 at S ≠ 0 (weight √2β; only one of the two
directions approaches) and doubles from charge ±1 (weight β²). Since Ψ(phiN) = harvest + Ψ(phiO) (`psiN_eq`), summing gives
(`harvest_total`)
    Σ_{k=1}^{K} (w_k(o, +1, 0) + w_k(o, −1, 0)) ≤ Ψ_0(phiO) + Σ_{k<K} In_k.

  * `kern`, `stepW_kern`     the step as a kernel;
  * `test_term`              shifted sums against a nonnegative test function;
  * `coef_le`, `harvest_coef`, `coef_eval`, `harvest_step`, `psiN_eq`, `harvest_total`;
  * `ax_order0`, `col_low`   low orders: from charge 0 the order-0 mass stays at S = S₀; from charge ±1 at S₀ = chg the order-0
                             and order-1 masses have chg·S ≥ 1 (so they are never at zero sum).
-/
import Mathlib
import NnfGate
import NnfWalk
import NnfMass

open Finset NnfWalk NnfMass

noncomputable section

namespace NnfHarvest

/-! ## Weighted sums -/

/-- `Σ_{|S| ≤ R} χ(S) w(o, d, S)`. -/
def wm (w : St) (R : ℤ) (o : Fin 4) (d : Fin 3) (χ : ℤ → ℝ) : ℝ := ∑ S ∈ Icc (-R) R, χ S * w o d S

/-- After a step: approaching or at zero sum (charge +1 with S ≤ 0, charge −1 with S ≥ 0). -/
def phiN (d : Fin 3) (S : ℤ) : ℝ := if (d = 0 ∧ S ≤ 0) ∨ (d = 2 ∧ 0 ≤ S) then 1 else 0

/-- Before a step: strictly approaching (charge +1 with S < 0, charge −1 with S > 0). -/
def phiO (d : Fin 3) (S : ℤ) : ℝ := if (d = 0 ∧ S < 0) ∨ (d = 2 ∧ 0 < S) then 1 else 0

/-- `S ≠ 0`. -/
def nz (S : ℤ) : ℝ := if S ≠ 0 then 1 else 0

lemma phiN_nonneg (d : Fin 3) (S : ℤ) : 0 ≤ phiN d S := by unfold phiN; split_ifs <;> norm_num
lemma phiO_nonneg (d : Fin 3) (S : ℤ) : 0 ≤ phiO d S := by unfold phiO; split_ifs <;> norm_num

/-- The step as a kernel. -/
def kern (β : ℝ) (o' o : Fin 4) (d d' : Fin 3) : ℝ :=
  if capAdd o (ordInc d d') = o' then NnfGate.wgt β d d' else 0

lemma kern_nonneg {β : ℝ} (hβ : 0 ≤ β) (o' o : Fin 4) (d d' : Fin 3) : 0 ≤ kern β o' o d d' := by
  unfold kern; split_ifs
  · exact wgt_nonneg hβ d d'
  · exact le_rfl

lemma stepW_kern (β : ℝ) (b : Bool) (w : St) (o' : Fin 4) (d' : Fin 3) (S : ℤ) :
    stepW (NnfGate.wgt β) b w o' d' S = ∑ o, ∑ d, kern β o' o d d' * w o d (S - sh b d') := by
  unfold stepW kern
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-! ## Shifted sums -/

lemma test_term (φ : ℤ → ℝ) (hφ : ∀ S, 0 ≤ φ S) (f : ℤ → ℝ) (hf : ∀ S, 0 ≤ f S) (R δ : ℤ)
    (hs : ∀ S, f S ≠ 0 → |S| ≤ R) :
    ∑ S ∈ Icc (-R) R, φ S * f (S - δ) ≤ ∑ S ∈ Icc (-R) R, φ (S + δ) * f S := by
  have h := sum_shift_le (fun S => φ (S + δ) * f S) (fun S => mul_nonneg (hφ _) (hf S)) R δ
    (fun S hS => hs S (fun h0 => hS (by simp [h0])))
  have e : ∑ S ∈ Icc (-R) R, φ S * f (S - δ) = ∑ S ∈ Icc (-R) R, (fun S => φ (S + δ) * f S) (S - δ) :=
    Finset.sum_congr rfl fun S _ => by simp only [sub_add_cancel]
  rw [e]
  exact h

/-! ## One step -/

/-- **The step against the test function `phiN`**, as a kernel acting on the old states. -/
theorem harvest_coef (β : ℝ) (hβ : 0 ≤ β) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (hs : Supp w R)
    (o' : Fin 4) :
    ∑ d', wm (stepW (NnfGate.wgt β) true w) R o' d' (phiN d') ≤
      ∑ o, ∑ d, ∑ S ∈ Icc (-R) R,
        (∑ d', kern β o' o d d' * phiN d' (S + sh true d')) * w o d S := by
  unfold wm
  simp only [stepW_kern, Finset.mul_sum]
  -- reorder Σ_{d'} Σ_S Σ_o Σ_d into Σ_o Σ_d Σ_{d'} Σ_S
  have e1 : (∑ d' : Fin 3, ∑ S ∈ Icc (-R) R, ∑ o : Fin 4, ∑ d : Fin 3,
        phiN d' S * (kern β o' o d d' * w o d (S - sh true d'))) =
      ∑ o : Fin 4, ∑ d : Fin 3, ∑ d' : Fin 3, ∑ S ∈ Icc (-R) R,
        phiN d' S * (kern β o' o d d' * w o d (S - sh true d')) := by
    calc _ = ∑ d' : Fin 3, ∑ o : Fin 4, ∑ S ∈ Icc (-R) R, ∑ d : Fin 3,
          phiN d' S * (kern β o' o d d' * w o d (S - sh true d')) :=
          Finset.sum_congr rfl fun d' _ => Finset.sum_comm
      _ = ∑ d' : Fin 3, ∑ o : Fin 4, ∑ d : Fin 3, ∑ S ∈ Icc (-R) R,
          phiN d' S * (kern β o' o d d' * w o d (S - sh true d')) :=
          Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun o _ => Finset.sum_comm
      _ = ∑ o : Fin 4, ∑ d' : Fin 3, ∑ d : Fin 3, ∑ S ∈ Icc (-R) R,
          phiN d' S * (kern β o' o d d' * w o d (S - sh true d')) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun o _ => Finset.sum_comm
  have e2 : (∑ o : Fin 4, ∑ d : Fin 3, ∑ S ∈ Icc (-R) R,
        ∑ d' : Fin 3, kern β o' o d d' * phiN d' (S + sh true d') * w o d S) =
      ∑ o : Fin 4, ∑ d : Fin 3, ∑ d' : Fin 3, ∑ S ∈ Icc (-R) R,
        kern β o' o d d' * (phiN d' (S + sh true d') * w o d S) :=
    Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun d _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun S _ => by ring
  simp only [Finset.sum_mul] at e2 ⊢
  rw [e1, e2]
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ => ?_
  have h := test_term (phiN d') (phiN_nonneg d') (w o d) (hw o d) R (sh true d') (hs o d)
  have e3 : ∑ S ∈ Icc (-R) R, phiN d' S * (kern β o' o d d' * w o d (S - sh true d')) =
      kern β o' o d d' * ∑ S ∈ Icc (-R) R, phiN d' S * w o d (S - sh true d') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [e3, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (kern_nonneg hβ o' o d d')

lemma capAdd_zero (o : Fin 4) : capAdd o 0 = o := by
  ext; simp only [capAdd, add_zero]; omega

/-- The coefficient of an old state: keep (if approaching), plus single and double inflows. -/
def coefR (β : ℝ) (o' o : Fin 4) (d : Fin 3) (S : ℤ) : ℝ :=
  (if o = o' then phiO d S else 0) +
  (if capAdd o 1 = o' then (if d = 1 then Real.sqrt 2 * β * nz S else 0) else 0) +
  (if capAdd o 2 = o' then (if d = 1 then 0 else β ^ 2) else 0)

/-! ### Literal values (all by evaluation) -/

lemma ord00 : ordInc 0 0 = 0 := by decide
lemma ord01 : ordInc 0 1 = 1 := by decide
lemma ord02 : ordInc 0 2 = 2 := by decide
lemma ord10 : ordInc 1 0 = 1 := by decide
lemma ord11 : ordInc 1 1 = 0 := by decide
lemma ord12 : ordInc 1 2 = 1 := by decide
lemma ord20 : ordInc 2 0 = 2 := by decide
lemma ord21 : ordInc 2 1 = 1 := by decide
lemma ord22 : ordInc 2 2 = 0 := by decide

lemma sh0 : sh true 0 = 1 := by first | rfl | decide
lemma sh1 : sh true 1 = 0 := by first | rfl | decide
lemma sh2 : sh true 2 = -1 := by first | rfl | decide

lemma w00 (β : ℝ) : NnfGate.wgt β 0 0 = 1 := rfl
lemma w01 (β : ℝ) : NnfGate.wgt β 0 1 = Real.sqrt 2 * β := rfl
lemma w02 (β : ℝ) : NnfGate.wgt β 0 2 = β ^ 2 := rfl
lemma w10 (β : ℝ) : NnfGate.wgt β 1 0 = Real.sqrt 2 * β := rfl
lemma w11 (β : ℝ) : NnfGate.wgt β 1 1 = 1 := rfl
lemma w12 (β : ℝ) : NnfGate.wgt β 1 2 = Real.sqrt 2 * β := rfl
lemma w20 (β : ℝ) : NnfGate.wgt β 2 0 = β ^ 2 := rfl
lemma w21 (β : ℝ) : NnfGate.wgt β 2 1 = Real.sqrt 2 * β := rfl
lemma w22 (β : ℝ) : NnfGate.wgt β 2 2 = 1 := rfl

lemma phiN_0 (x : ℤ) : phiN 0 x = if x ≤ 0 then 1 else 0 := by
  unfold phiN
  by_cases h : x ≤ 0
  · rw [if_pos (Or.inl ⟨rfl, h⟩), if_pos h]
  · rw [if_neg h, if_neg]
    rintro (⟨-, h'⟩ | ⟨h2, -⟩)
    · exact h h'
    · exact absurd h2 (by decide)

lemma phiN_1 (x : ℤ) : phiN 1 x = 0 := by
  unfold phiN
  rw [if_neg]
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

lemma phiN_2 (x : ℤ) : phiN 2 x = if 0 ≤ x then 1 else 0 := by
  unfold phiN
  by_cases h : 0 ≤ x
  · rw [if_pos (Or.inr ⟨rfl, h⟩), if_pos h]
  · rw [if_neg h, if_neg]
    rintro (⟨h2, -⟩ | ⟨-, h'⟩)
    · exact absurd h2 (by decide)
    · exact h h'

lemma phiO_0 (x : ℤ) : phiO 0 x = if x < 0 then 1 else 0 := by
  unfold phiO
  by_cases h : x < 0
  · rw [if_pos (Or.inl ⟨rfl, h⟩), if_pos h]
  · rw [if_neg h, if_neg]
    rintro (⟨-, h'⟩ | ⟨h2, -⟩)
    · exact h h'
    · exact absurd h2 (by decide)

lemma phiO_1 (x : ℤ) : phiO 1 x = 0 := by
  unfold phiO
  rw [if_neg]
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

lemma phiO_2 (x : ℤ) : phiO 2 x = if 0 < x then 1 else 0 := by
  unfold phiO
  by_cases h : 0 < x
  · rw [if_pos (Or.inr ⟨rfl, h⟩), if_pos h]
  · rw [if_neg h, if_neg]
    rintro (⟨h2, -⟩ | ⟨-, h'⟩)
    · exact absurd h2 (by decide)
    · exact h h'

/-- Old charge +1: keep (approaching iff S < 0) and double flip to −1. -/
lemma coef_le0 (β : ℝ) (o' o : Fin 4) (S : ℤ) :
    ∑ d', kern β o' o 0 d' * phiN d' (S + sh true d') ≤ coefR β o' o 0 S := by
  have b2 : 0 ≤ β ^ 2 := sq_nonneg β
  have h01 : ((0 : Fin 3) = 1) ↔ False := iff_false_intro (by decide)
  rw [Fin.sum_univ_three]
  simp only [kern, coefR, nz, ord00, ord01, ord02, capAdd_zero, w00, w01, w02, sh0, sh1, sh2,
    phiN_0, phiN_1, phiN_2, phiO_0, h01, ↓reduceIte, mul_zero, add_zero, zero_add, ite_self]
  split_ifs <;> first | linarith | (exfalso; omega)

/-- Old charge 0: the two single flips; at most one approaches, and none if S = 0. -/
lemma coef_le1 (β : ℝ) (hβ : 0 ≤ β) (o' o : Fin 4) (S : ℤ) :
    ∑ d', kern β o' o 1 d' * phiN d' (S + sh true d') ≤ coefR β o' o 1 S := by
  have s0 : 0 ≤ Real.sqrt 2 * β := mul_nonneg (Real.sqrt_nonneg 2) hβ
  have h11 : ((1 : Fin 3) = 1) ↔ True := iff_true_intro rfl
  rw [Fin.sum_univ_three]
  simp only [kern, coefR, nz, ord10, ord11, ord12, capAdd_zero, w10, w11, w12, sh0, sh1, sh2,
    phiN_0, phiN_1, phiN_2, phiO_1, h11, ↓reduceIte, mul_zero, add_zero, zero_add, ite_self]
  split_ifs <;> first | linarith | (exfalso; omega)

/-- Old charge −1: keep (approaching iff S > 0) and double flip to +1. -/
lemma coef_le2 (β : ℝ) (o' o : Fin 4) (S : ℤ) :
    ∑ d', kern β o' o 2 d' * phiN d' (S + sh true d') ≤ coefR β o' o 2 S := by
  have b2 : 0 ≤ β ^ 2 := sq_nonneg β
  have h21 : ((2 : Fin 3) = 1) ↔ False := iff_false_intro (by decide)
  rw [Fin.sum_univ_three]
  simp only [kern, coefR, nz, ord20, ord21, ord22, capAdd_zero, w20, w21, w22, sh0, sh1, sh2,
    phiN_0, phiN_1, phiN_2, phiO_2, h21, ↓reduceIte, mul_zero, add_zero, zero_add, ite_self]
  split_ifs <;> first | linarith | (exfalso; omega)

lemma coef_le (β : ℝ) (hβ : 0 ≤ β) (o' o : Fin 4) (d : Fin 3) (S : ℤ) :
    ∑ d', kern β o' o d d' * phiN d' (S + sh true d') ≤ coefR β o' o d S := by
  fin_cases d
  · exact coef_le0 β o' o S
  · exact coef_le1 β hβ o' o S
  · exact coef_le2 β o' o S

/-- The coefficients summed against the old states. -/
lemma coef_eval (β : ℝ) (w : St) (R : ℤ) (o' : Fin 4) :
    ∑ o, ∑ d, ∑ S ∈ Icc (-R) R, coefR β o' o d S * w o d S =
      ∑ d, wm w R o' d (phiO d) +
      ∑ o, (if capAdd o 1 = o' then Real.sqrt 2 * β * wm w R o 1 nz else 0) +
      ∑ o, (if capAdd o 2 = o' then β ^ 2 * (mass w R o 0 + mass w R o 2) else 0) := by
  have per : ∀ o : Fin 4, ∑ d, ∑ S ∈ Icc (-R) R, coefR β o' o d S * w o d S =
      (if o = o' then ∑ d, wm w R o' d (phiO d) else 0) +
      (if capAdd o 1 = o' then Real.sqrt 2 * β * wm w R o 1 nz else 0) +
      (if capAdd o 2 = o' then β ^ 2 * (mass w R o 0 + mass w R o 2) else 0) := by
    intro o
    simp only [coefR, add_mul, Finset.sum_add_distrib]
    congr 1
    congr 1
    · by_cases h : o = o'
      · subst h; simp [wm]
      · simp [h]
    · by_cases h : capAdd o 1 = o'
      · simp only [h, if_true, Fin.sum_univ_three, wm]
        simp [Finset.mul_sum, mul_assoc]
      · simp [h]
    · by_cases h : capAdd o 2 = o'
      · simp only [h, if_true, Fin.sum_univ_three, mass]
        simp [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      · simp [h]
  rw [Finset.sum_congr rfl fun o _ => per o, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **One step**: Ψ_{k+1}(phiN) ≤ Ψ_k(phiO) + inflow of changes. -/
theorem harvest_step (β : ℝ) (hβ : 0 ≤ β) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (hs : Supp w R)
    (o' : Fin 4) :
    ∑ d', wm (stepW (NnfGate.wgt β) true w) R o' d' (phiN d') ≤
      ∑ d, wm w R o' d (phiO d) +
      ∑ o, (if capAdd o 1 = o' then Real.sqrt 2 * β * wm w R o 1 nz else 0) +
      ∑ o, (if capAdd o 2 = o' then β ^ 2 * (mass w R o 0 + mass w R o 2) else 0) := by
  rw [← coef_eval]
  refine (harvest_coef β hβ w hw R hs o').trans ?_
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun S _ => ?_
  exact mul_le_mul_of_nonneg_right (coef_le β hβ o' o d S) (hw o d S)

/-- `phiN = phiO + (harvest at S = 0)`. -/
lemma psiN_eq (w : St) (R : ℤ) (hR : 0 ≤ R) (o : Fin 4) :
    ∑ d, wm w R o d (phiN d) = w o 0 0 + w o 2 0 + ∑ d, wm w R o d (phiO d) := by
  have pt : ∀ (d : Fin 3) (S : ℤ), phiN d S = phiO d S + (if S = 0 ∧ d ≠ 1 then 1 else 0) := by
    intro d S
    fin_cases d <;> simp only [phiN, phiO] <;> split_ifs <;> simp_all <;> omega
  have h0 : (0 : ℤ) ∈ Icc (-R) R := Finset.mem_Icc.mpr ⟨by linarith, hR⟩
  simp only [wm, pt, add_mul, Finset.sum_add_distrib, Fin.sum_univ_three]
  have z1 : ∑ S ∈ Icc (-R) R, (if S = 0 ∧ (1 : Fin 3) ≠ 1 then (1 : ℝ) else 0) * w o 1 S = 0 := by
    simp
  have zd : ∀ d : Fin 3, d ≠ 1 →
      ∑ S ∈ Icc (-R) R, (if S = 0 ∧ d ≠ 1 then (1 : ℝ) else 0) * w o d S = w o d 0 := by
    intro d hd
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [hd]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd h0 h
  rw [zd 0 (by decide), z1, zd 2 (by decide)]
  ring

/-! ## Summing the steps -/

/-- Harvest of class `o` at step `k`: charge ±1 at zero sum. -/
def hv (w : St) (o : Fin 4) : ℝ := w o 0 0 + w o 2 0

/-- Inflow of class `o'` at a step with flip amplitude `β`. -/
def inflow (β : ℝ) (w : St) (R : ℤ) (o' : Fin 4) : ℝ :=
  ∑ o, (if capAdd o 1 = o' then Real.sqrt 2 * β * wm w R o 1 nz else 0) +
  ∑ o, (if capAdd o 2 = o' then β ^ 2 * (mass w R o 0 + mass w R o 2) else 0)

lemma wm_nonneg (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (o : Fin 4) (d : Fin 3) (χ : ℤ → ℝ)
    (hχ : ∀ S, 0 ≤ χ S) : 0 ≤ wm w R o d χ :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hχ S) (hw o d S)

/-- **Harvest ≤ initial approaching mass + inflows.** -/
theorem harvest_total (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (w₀ : St) (hw₀ : ∀ o d S, 0 ≤ w₀ o d S) (R₀ R : ℤ)
    (h₀ : Supp w₀ R₀) (K : ℕ) (hR : R₀ + K ≤ R) (hR0 : 0 ≤ R) (o' : Fin 4) :
    ∑ k ∈ range K, hv (walkW (fun j => NnfGate.wgt (β j)) true w₀ (k + 1)) o' ≤
      ∑ d, wm w₀ R o' d (phiO d) +
      ∑ k ∈ range K, inflow (β k) (walkW (fun j => NnfGate.wgt (β j)) true w₀ k) R o' := by
  set ws := walkW (fun j => NnfGate.wgt (β j)) true w₀ with hws
  have hnn : ∀ k o d S, 0 ≤ ws k o d S := walkW_nonneg _ (fun j => wgt_nonneg (hβ j)) true w₀ hw₀
  have key : ∀ n ≤ K, ∑ k ∈ range n, hv (ws (k + 1)) o' + ∑ d, wm (ws n) R o' d (phiO d) ≤
      ∑ d, wm w₀ R o' d (phiO d) + ∑ k ∈ range n, inflow (β k) (ws k) R o' := by
    intro n
    induction n with
    | zero => intro _; simp [hws, walkW]
    | succ n ih =>
      intro hn
      have hsupp : Supp (ws n) R := Supp_mono (walkW_supp _ true w₀ R₀ h₀ n) (by
        have : ((n : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hn
        linarith)
      have st := harvest_step (β n) (hβ n) (ws n) (hnn n) R hsupp o'
      have e : ws (n + 1) = stepW (NnfGate.wgt (β n)) true (ws n) := rfl
      rw [← e, psiN_eq _ R hR0 o'] at st
      have := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      unfold hv inflow at *
      linarith
  have h := key K le_rfl
  have hpos : 0 ≤ ∑ d, wm (ws K) R o' d (phiO d) :=
    Finset.sum_nonneg fun d _ => wm_nonneg _ (hnn K) R o' d _ (phiO_nonneg d)
  linarith

/-! ## Low orders -/

lemma ordInc_eq_zero {d d' : Fin 3} (h : ordInc d d' = 0) : d = d' := by
  fin_cases d <;> fin_cases d' <;> simp_all (config := { decide := true }) [ordInc, NnfGate.chg]

lemma capAdd_eq_zero {o : Fin 4} {k : ℕ} (h : capAdd o k = 0) : o = 0 ∧ k = 0 := by
  have := congrArg Fin.val h
  simp only [capAdd, Fin.val_zero] at this
  constructor
  · ext; simp; omega
  · omega

lemma sh_one (b : Bool) : sh b 1 = 0 := by cases b <;> rfl

lemma sh_true (d : Fin 3) : sh true d = NnfGate.chg d := rfl

/-- From charge 0 the order-0 mass stays at charge 0 and at `S₀`. -/
lemma ax_order0 (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (S₀ : ℤ) :
    ∀ k d S, walkW κs b (start 1 S₀) k 0 d S ≠ 0 → d = 1 ∧ S = S₀
  | 0, d, S, h => by
    unfold walkW start at h
    split_ifs at h with hh
    · exact ⟨hh.2.1, hh.2.2⟩
    · exact absurd rfl h
  | k + 1, d', S, h => by
    simp only [walkW, stepW] at h
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
    split_ifs at hd with hc
    · obtain ⟨rfl, hk⟩ := capAdd_eq_zero hc
      have hdd : d = d' := ordInc_eq_zero hk
      subst d'
      have hw : walkW κs b (start 1 S₀) k 0 d (S - sh b d) ≠ 0 := fun h0 => hd (by rw [h0, mul_zero])
      obtain ⟨rfl, hS⟩ := ax_order0 κs b S₀ k d _ hw
      refine ⟨rfl, ?_⟩
      rw [sh_one, sub_zero] at hS
      exact hS
    · exact absurd rfl hd

/-- From charge ±1 at `S₀ = chg`: order 0 stays at that charge with chg·S ≥ 1, and order 1 at charge 0 has chg·S ≥ 1. -/
lemma col_low (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) (hc : c ≠ 1) :
    ∀ k, (∀ d S, walkW κs true (start c (NnfGate.chg c)) k 0 d S ≠ 0 → d = c ∧ 1 ≤ NnfGate.chg c * S) ∧
      (∀ S, walkW κs true (start c (NnfGate.chg c)) k 1 1 S ≠ 0 → 1 ≤ NnfGate.chg c * S)
  | 0 => by
    have hc2 : NnfGate.chg c * NnfGate.chg c = 1 := by
      fin_cases c <;> simp_all [NnfGate.chg]
    refine ⟨fun d S h => ?_, fun S h => ?_⟩
    · unfold walkW start at h
      split_ifs at h with hh
      · exact ⟨hh.2.1, by rw [hh.2.2, hc2]⟩
      · exact absurd rfl h
    · unfold walkW start at h
      split_ifs at h with hh
      · exact absurd hh.1 (by decide)
      · exact absurd rfl h
  | k + 1 => by
    obtain ⟨ih0, ih1⟩ := col_low κs c hc k
    have hc2 : NnfGate.chg c * NnfGate.chg c = 1 := by
      fin_cases c <;> simp_all [NnfGate.chg]
    refine ⟨fun d' S h => ?_, fun S h => ?_⟩
    · simp only [walkW, stepW] at h
      obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
      split_ifs at hd with hcd
      · obtain ⟨rfl, hk⟩ := capAdd_eq_zero hcd
        have hdd : d = d' := ordInc_eq_zero hk
        subst d'
        have hw : walkW κs true (start c (NnfGate.chg c)) k 0 d (S - sh true d) ≠ 0 :=
          fun h0 => hd (by rw [h0, mul_zero])
        obtain ⟨hdc, hS⟩ := ih0 d _ hw
        subst hdc
        refine ⟨rfl, ?_⟩
        rw [sh_true] at hS
        linarith
      · exact absurd rfl hd
    · simp only [walkW, stepW] at h
      obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
      split_ifs at hd with hcd
      · have hw : walkW κs true (start c (NnfGate.chg c)) k o d (S - sh true 1) ≠ 0 :=
          fun h0 => hd (by rw [h0, mul_zero])
        rw [sh_one, sub_zero] at hw
        -- class 1 comes from class 0 (a single) or class 1 (a keep)
        have hv : min 3 (o.val + ordInc d 1) = 1 := congrArg Fin.val hcd
        have ho : o.val = 0 ∨ o.val = 1 := by omega
        rcases ho with ho | ho
        · have ho' : o = 0 := Fin.ext ho
          subst ho'
          exact (ih0 d S hw).2
        · have hk : ordInc d 1 = 0 := by omega
          have ho' : o = 1 := Fin.ext ho
          subst ho'
          have hd1 := ordInc_eq_zero hk
          subst hd1
          exact ih1 S hw
      · exact absurd rfl hd

end NnfHarvest

#print axioms NnfHarvest.harvest_coef
#print axioms NnfHarvest.coef_le
#print axioms NnfHarvest.coef_eval
#print axioms NnfHarvest.harvest_step
#print axioms NnfHarvest.psiN_eq
#print axioms NnfHarvest.harvest_total
#print axioms NnfHarvest.ax_order0
#print axioms NnfHarvest.col_low
