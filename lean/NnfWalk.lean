/-
NnfWalk.lean — Theorem A.19, step 2: the charge walk (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Charge walk"). Expanding Ad(P_ml)⁻¹ = A_m Δ A_{m+1} Δ ⋯ A_{l−1} Δ writes an entry of a block of G as a sum
over charge sequences with the factor e^{ix Σ c_i}; E_x keeps the zero-sum paths. A path is weighed by the moduli of its matrix
elements, and its order counts singles once and doubles twice.

Here the sum over paths is a walk on states (order, charge, frequency):
  * `stepC G b ρ`: one gate of the product, ρ'(d', S) = Σ_d G(d, d') ρ(d, S − δ(d')), with the frequency shift δ(d') = chg d' when the
    gate is followed by Δ (`b = true`), else 0; iterating gives the coefficient of e^{iSx} in a row of the product (linked to G in
    `NnfLink`);
  * `stepW κ b w`: the same walk with nonnegative weights κ, split by order class o ∈ {0, 1, 2, ≥3} (`capAdd`): a keep adds 0, a single 1,
    a double 2 (`ordInc`);
  * `step_bound`, `walk_bound`: |ρ| ≤ Σ_o w when |G| ≤ κ entrywise;
  * `stepW_nonneg`, `walkW_nonneg`, `stepW_supp`, `walkW_supp`: nonnegativity, and |S| grows by at most 1 per shifted step;
  * `sum_shift_le`, `mass_step_le`: the masses Σ_S w(o, d, S) over a window containing the support obey the recursion with κ.
-/
import Mathlib
import NnfGate

open Finset

noncomputable section

namespace NnfWalk

/-- Walk states: order class (0, 1, 2, ≥3), charge index, frequency. -/
abbrev St := Fin 4 → Fin 3 → ℤ → ℝ

/-- Order increment of a transition: |chg d − chg d'| (keep 0, single 1, double 2). -/
def ordInc (d d' : Fin 3) : ℕ := Int.natAbs (NnfGate.chg d - NnfGate.chg d')

/-- Order classes, with 3 standing for "≥ 3". -/
def capAdd (o : Fin 4) (k : ℕ) : Fin 4 := ⟨min 3 (o.val + k), by omega⟩

/-- Frequency shift of a step: the charge of the new state if the gate is followed by Δ. -/
def sh (b : Bool) (d : Fin 3) : ℤ := if b then NnfGate.chg d else 0

lemma abs_sh (b : Bool) (d : Fin 3) : |sh b d| ≤ 1 := by
  unfold sh
  split_ifs
  · fin_cases d <;> simp [NnfGate.chg]
  · simp

/-- One step of the weighted walk. -/
def stepW (κ : Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (w : St) : St :=
  fun o' d' S => ∑ o, ∑ d, if capAdd o (ordInc d d') = o' then κ d d' * w o d (S - sh b d') else 0

/-- One step of the complex walk (a row vector times the gate, then Δ if `b`). -/
def stepC (G : Matrix (Fin 3) (Fin 3) ℂ) (b : Bool) (ρ : Fin 3 → ℤ → ℂ) : Fin 3 → ℤ → ℂ :=
  fun d' S => ∑ d, G d d' * ρ d (S - sh b d')

/-- Summing a step over the order classes. -/
lemma sum_stepW (κ : Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (w : St) (d' : Fin 3) (S : ℤ) :
    ∑ o', stepW κ b w o' d' S = ∑ o, ∑ d, κ d d' * w o d (S - sh b d') := by
  simp only [stepW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem step_bound (G : Matrix (Fin 3) (Fin 3) ℂ) (κ : Matrix (Fin 3) (Fin 3) ℝ) (b : Bool)
    (hG : ∀ d d', ‖G d d'‖ ≤ κ d d') (ρ : Fin 3 → ℤ → ℂ) (w : St) (hw : ∀ o d S, 0 ≤ w o d S)
    (h : ∀ d S, ‖ρ d S‖ ≤ ∑ o, w o d S) (d' : Fin 3) (S : ℤ) :
    ‖stepC G b ρ d' S‖ ≤ ∑ o, stepW κ b w o d' S := by
  rw [sum_stepW, Finset.sum_comm]
  unfold stepC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul (hG d d') (h d _) (norm_nonneg _) ((norm_nonneg _).trans (hG d d'))

lemma stepW_nonneg (κ : Matrix (Fin 3) (Fin 3) ℝ) (hκ : ∀ d d', 0 ≤ κ d d') (b : Bool) (w : St)
    (hw : ∀ o d S, 0 ≤ w o d S) : ∀ o d S, 0 ≤ stepW κ b w o d S := by
  intro o d S
  refine Finset.sum_nonneg fun o₁ _ => Finset.sum_nonneg fun d₁ _ => ?_
  split_ifs
  · exact mul_nonneg (hκ _ _) (hw _ _ _)
  · exact le_rfl

/-- Iterated walks: `κs k` is the k-th gate (in walk order). -/
def walkW (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (w₀ : St) : ℕ → St
  | 0 => w₀
  | k + 1 => stepW (κs k) b (walkW κs b w₀ k)

def walkC (Gs : ℕ → Matrix (Fin 3) (Fin 3) ℂ) (b : Bool) (ρ₀ : Fin 3 → ℤ → ℂ) : ℕ → Fin 3 → ℤ → ℂ
  | 0 => ρ₀
  | k + 1 => stepC (Gs k) b (walkC Gs b ρ₀ k)

lemma walkW_nonneg (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hκ : ∀ k d d', 0 ≤ κs k d d') (b : Bool) (w₀ : St)
    (hw : ∀ o d S, 0 ≤ w₀ o d S) : ∀ k o d S, 0 ≤ walkW κs b w₀ k o d S
  | 0 => hw
  | k + 1 => stepW_nonneg _ (hκ k) b _ (walkW_nonneg κs hκ b w₀ hw k)

theorem walk_bound (Gs : ℕ → Matrix (Fin 3) (Fin 3) ℂ) (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ k d d', ‖Gs k d d'‖ ≤ κs k d d') (hκ : ∀ k d d', 0 ≤ κs k d d') (b : Bool)
    (ρ₀ : Fin 3 → ℤ → ℂ) (w₀ : St) (hw : ∀ o d S, 0 ≤ w₀ o d S) (h₀ : ∀ d S, ‖ρ₀ d S‖ ≤ ∑ o, w₀ o d S) :
    ∀ k d S, ‖walkC Gs b ρ₀ k d S‖ ≤ ∑ o, walkW κs b w₀ k o d S
  | 0 => h₀
  | k + 1 => step_bound _ _ b (hG k) _ _ (walkW_nonneg κs hκ b w₀ hw k) (walk_bound Gs κs hG hκ b ρ₀ w₀ hw h₀ k)

/-! ## Support -/

/-- `w` vanishes outside `|S| ≤ R`. -/
def Supp (w : St) (R : ℤ) : Prop := ∀ o d S, w o d S ≠ 0 → |S| ≤ R

lemma stepW_supp (κ : Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (w : St) (R : ℤ) (h : Supp w R) :
    Supp (stepW κ b w) (R + 1) := by
  intro o' d' S hS
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
  have hw : w o d (S - sh b d') ≠ 0 := by
    intro h0
    apply hd
    split_ifs <;> simp [h0]
  have h1 := h o d _ hw
  have h2 := abs_sh b d'
  have e : S = (S - sh b d') + sh b d' := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

lemma walkW_supp (κs : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (b : Bool) (w₀ : St) (R : ℤ) (h : Supp w₀ R) :
    ∀ k : ℕ, Supp (walkW κs b w₀ k) (R + k)
  | 0 => by
    show Supp w₀ (R + ((0 : ℕ) : ℤ))
    simpa using h
  | k + 1 => by
    have := stepW_supp (κs k) b _ _ (walkW_supp κs b w₀ R h k)
    have e : R + ((k + 1 : ℕ) : ℤ) = R + k + 1 := by push_cast; ring
    rw [e]
    exact this

/-! ## Masses -/

/-- A shifted sum over a window containing the support does not increase. -/
lemma sum_shift_le (f : ℤ → ℝ) (hf : ∀ S, 0 ≤ f S) (R δ : ℤ) (hs : ∀ S, f S ≠ 0 → |S| ≤ R) :
    ∑ S ∈ Icc (-R) R, f (S - δ) ≤ ∑ S ∈ Icc (-R) R, f S := by
  have h1 : ∑ S ∈ Icc (-R) R, f (S - δ) = ∑ S ∈ (Icc (-R) R).filter (fun S => |S - δ| ≤ R), f (S - δ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hs _ hne)
  rw [h1]
  have h2 : ∑ S ∈ (Icc (-R) R).filter (fun S => |S - δ| ≤ R), f (S - δ) =
      ∑ T ∈ ((Icc (-R) R).filter (fun S => |S - δ| ≤ R)).image (fun S => S - δ), f T := by
    rw [Finset.sum_image]
    intro x _ y _ h
    simpa using h
  rw [h2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_Icc]
    exact abs_le.mp hS.2
  · intro T _ _
    exact hf T

/-- Mass of order class `o` at charge `d` over the window `|S| ≤ R`. -/
def mass (w : St) (R : ℤ) (o : Fin 4) (d : Fin 3) : ℝ := ∑ S ∈ Icc (-R) R, w o d S

theorem mass_step_le (κ : Matrix (Fin 3) (Fin 3) ℝ) (hκ : ∀ d d', 0 ≤ κ d d') (b : Bool) (w : St)
    (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ) (hs : Supp w R) (o' : Fin 4) (d' : Fin 3) :
    mass (stepW κ b w) R o' d' ≤
      ∑ o, ∑ d, if capAdd o (ordInc d d') = o' then κ d d' * mass w R o d else 0 := by
  unfold mass stepW
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hc : capAdd o (ordInc d d') = o'
  · simp only [if_pos hc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_shift_le (w o d) (hw o d) R (sh b d') (fun S hS => hs o d S hS)) (hκ d d')
  · simp only [if_neg hc, Finset.sum_const_zero, le_refl]

end NnfWalk

#print axioms NnfWalk.step_bound
#print axioms NnfWalk.walk_bound
#print axioms NnfWalk.walkW_supp
#print axioms NnfWalk.sum_shift_le
#print axioms NnfWalk.mass_step_le
