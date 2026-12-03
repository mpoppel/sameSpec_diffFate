/-
NnfProd.lean — Theorem A.19, step 6: products of gates and phases as trigonometric polynomials (round 1, 1 Dec 2026; written by Claude).

Paper (proof of Theorem A.19, "Charge walk"). Expanding Ad(P_ml)⁻¹ = A_m Δ A_{m+1} Δ ⋯ A_{l−1} Δ writes an entry of a block as a sum over
charge sequences with the factor e^{ix Σ c_i}, and E_x keeps the zero-sum paths.

Here, for any 3 × 3 complex matrices `T j` (the gates in charge coordinates) and `Dm x = diag(e^{i chg(c) x})`:
  * `prodUp T x m n = T_m D T_{m+1} D ⋯ T_{m+n−1} D` and `prodUp_cons`: the same product built from the left;
  * `row_eq`:   e^{iS₀x} · (row c of the product) = Σ_S ρ(·, S) e^{iSx}, with ρ the walk `walkC` of `NnfWalk` through the gates
                `T_m, T_{m+1}, …` (phases on), started at charge c and frequency S₀ (reading upwards);
  * `col_eq`:   (column c' of D · product) = Σ_S ρ(·, S) e^{iSx}, with ρ the walk through the transposed gates `T_{m+n−1}ᵀ, …, T_mᵀ`
                (phases on), started at charge c' and frequency chg c' (reading downwards);
  * `entry_down`: an entry of the product itself, the last gate taken without a phase (`stepC … false`);
  * `grid_sum`: the sum over the equispaced grid of `PhaseLocking` (2L+1 points) of Σ_{|S|≤R} a_S e^{iSx} is (2L+1)·a_0 for R ≤ 2L.
-/
import Mathlib
import NnfGate
import NnfWalk

open Finset NnfWalk

noncomputable section

namespace NnfProd

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- `e^{iSx}`. -/
def ex (S : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (S : ℂ) * (x : ℂ))

lemma ex_add (S δ : ℤ) (x : ℝ) : ex (S + δ) x = ex S x * ex δ x := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ex_zero (x : ℝ) : ex 0 x = 1 := by simp [ex]

lemma phase_eq (c : Fin 3) (x : ℝ) : NnfGate.phase c x = ex (NnfGate.chg c) x := rfl

lemma abs_chg_le (c : Fin 3) : |NnfGate.chg c| ≤ 1 := abs_sh true c

/-- `D(x) = diag(e^{i chg(c) x})`. -/
def Dm (x : ℝ) : M3 := Matrix.diagonal (fun c => ex (NnfGate.chg c) x)

/-- `T_m D T_{m+1} D ⋯ T_{m+n−1} D`. -/
def prodUp (T : ℕ → M3) (x : ℝ) (m : ℕ) : ℕ → M3
  | 0 => 1
  | n + 1 => prodUp T x m n * (T (m + n) * Dm x)

lemma prodUp_cons (T : ℕ → M3) (x : ℝ) : ∀ (n m : ℕ),
    prodUp T x m (n + 1) = T m * (Dm x * prodUp T x (m + 1) n)
  | 0, m => by
    show 1 * (T (m + 0) * Dm x) = T m * (Dm x * 1)
    simp
  | n + 1, m => by
    show prodUp T x m (n + 1) * (T (m + (n + 1)) * Dm x) = T m * (Dm x * (prodUp T x (m + 1) n * (T (m + 1 + n) * Dm x)))
    rw [prodUp_cons T x n m, show m + (n + 1) = m + 1 + n by omega]
    simp only [Matrix.mul_assoc]

/-! ## Starting vectors and supports -/

/-- A single charge `c` at frequency `S₀`. -/
def dl (c : Fin 3) (S₀ : ℤ) : Fin 3 → ℤ → ℂ := fun d S => if d = c ∧ S = S₀ then 1 else 0

def SuppC (ρ : Fin 3 → ℤ → ℂ) (R : ℤ) : Prop := ∀ d S, ρ d S ≠ 0 → |S| ≤ R

lemma dl_supp (c : Fin 3) (S₀ : ℤ) : SuppC (dl c S₀) |S₀| := by
  intro d S h
  unfold dl at h
  split_ifs at h with hh
  · rw [hh.2]
  · exact absurd rfl h

lemma stepC_supp (G : M3) (b : Bool) (ρ : Fin 3 → ℤ → ℂ) (R : ℤ) (h : SuppC ρ R) :
    SuppC (stepC G b ρ) (R + 1) := by
  intro d' S hS
  simp only [stepC] at hS
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hw : ρ d (S - sh b d') ≠ 0 := fun h0 => hd (by rw [h0, mul_zero])
  have h1 := h d _ hw
  have h2 := abs_sh b d'
  have e : S = (S - sh b d') + sh b d' := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

lemma walkC_supp (Gs : ℕ → M3) (b : Bool) (ρ₀ : Fin 3 → ℤ → ℂ) (R : ℤ) (h : SuppC ρ₀ R) :
    ∀ k : ℕ, SuppC (walkC Gs b ρ₀ k) (R + k)
  | 0 => by
    show SuppC ρ₀ (R + ((0 : ℕ) : ℤ))
    simpa using h
  | k + 1 => by
    have := stepC_supp (Gs k) b _ _ (walkC_supp Gs b ρ₀ R h k)
    have e : R + ((k + 1 : ℕ) : ℤ) = R + k + 1 := by push_cast; ring
    rw [e]
    exact this

/-- Shifting the frequency inside a window that contains the support with a margin of one. -/
lemma sum_shift_eq (f g : ℤ → ℂ) (R δ : ℤ) (hδ : |δ| ≤ 1) (hs : ∀ S, f S ≠ 0 → |S| ≤ R - 1) :
    ∑ S ∈ Icc (-R) R, f (S - δ) * g S = ∑ S ∈ Icc (-R) R, f S * g (S + δ) := by
  refine Finset.sum_bij_ne_zero (fun S _ _ => S - δ) ?_ ?_ ?_ ?_
  · intro S _ h2
    have hf : f (S - δ) ≠ 0 := by
      intro h0
      apply h2
      simp [h0]
    have h1 := abs_le.mp (hs _ hf)
    simp only [Finset.mem_Icc]
    constructor <;> linarith [h1.1, h1.2]
  · intro a _ _ b _ _ h
    have h' : a - δ = b - δ := h
    linarith
  · intro T _ h2
    have hf : f T ≠ 0 := by
      intro h0
      apply h2
      simp [h0]
    have h1 := abs_le.mp (hs T hf)
    have h3 := abs_le.mp hδ
    refine ⟨T + δ, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · simpa using h2
    · simp
  · intro S _ _
    simp only [sub_add_cancel]

/-! ## Reading a row upwards -/

/-- **Rows.** `e^{iS₀x}` times row `c` of `T_m D ⋯ T_{m+n−1} D` is the trigonometric polynomial of the walk through `T_m, T_{m+1}, …`
started at charge `c`, frequency `S₀`. -/
theorem row_eq (T : ℕ → M3) (x : ℝ) (m : ℕ) (c : Fin 3) (S₀ R : ℤ) :
    ∀ n : ℕ, |S₀| + (n : ℤ) + 1 ≤ R → ∀ d,
      ex S₀ x * prodUp T x m n c d =
        ∑ S ∈ Icc (-R) R, walkC (fun k => T (m + k)) true (dl c S₀) n d S * ex S x := by
  intro n
  induction n with
  | zero =>
    intro hn d
    simp only [Nat.cast_zero, add_zero] at hn
    show ex S₀ x * (1 : M3) c d = ∑ S ∈ Icc (-R) R, dl c S₀ d S * ex S x
    rw [Finset.sum_eq_single S₀]
    · by_cases h : d = c
      · subst h
        simp [dl]
      · rw [Matrix.one_apply_ne (Ne.symm h)]
        simp [dl, h]
    · intro S _ hS
      simp [dl, hS]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Icc]
      exact abs_le.mp (by linarith)
  | succ n ih =>
    intro hn d'
    have hn' : |S₀| + (n : ℤ) + 1 ≤ R := by push_cast at hn; linarith
    have hsupp := walkC_supp (fun k => T (m + k)) true (dl c S₀) |S₀| (dl_supp c S₀) n
    calc ex S₀ x * prodUp T x m (n + 1) c d'
        = ∑ d, (ex S₀ x * prodUp T x m n c d) * (T (m + n) d d' * ex (NnfGate.chg d') x) := by
          show ex S₀ x * (prodUp T x m n * (T (m + n) * Dm x)) c d' = _
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Dm, Matrix.mul_diagonal]
          ring
      _ = ∑ d, T (m + n) d d' * ∑ S ∈ Icc (-R) R,
            walkC (fun k => T (m + k)) true (dl c S₀) n d (S - NnfGate.chg d') * ex S x := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hsh := sum_shift_eq (fun S => walkC (fun k => T (m + k)) true (dl c S₀) n d S) (fun S => ex S x) R
            (NnfGate.chg d') (abs_chg_le d') (fun S hS => (hsupp d S hS).trans (by push_cast at hn; linarith))
          try simp only at hsh
          rw [ih hn' d, hsh]
          simp only [ex_add, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ S ∈ Icc (-R) R, walkC (fun k => T (m + k)) true (dl c S₀) (n + 1) d' S * ex S x := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          show _ = (∑ d, T (m + n) d d' * walkC (fun k => T (m + k)) true (dl c S₀) n d (S - sh true d')) * ex S x
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          show _ = T (m + n) d d' * walkC (fun k => T (m + k)) true (dl c S₀) n d (S - NnfGate.chg d') * ex S x
          ring

/-! ## Reading a column downwards -/

/-- **Columns.** Column `c'` of `D · T_m D ⋯ T_{m+n−1} D` is the trigonometric polynomial of the walk through
`T_{m+n−1}ᵀ, …, T_mᵀ` started at charge `c'`, frequency `chg c'`. -/
theorem col_eq (T : ℕ → M3) (x : ℝ) (c' : Fin 3) (R : ℤ) :
    ∀ n m : ℕ, (n : ℤ) + 2 ≤ R → ∀ c,
      (Dm x * prodUp T x m n) c c' =
        ∑ S ∈ Icc (-R) R, walkC (fun k => Matrix.transpose (T (m + n - 1 - k))) true (dl c' (NnfGate.chg c')) n c S * ex S x := by
  intro n
  induction n with
  | zero =>
    intro m hn c
    simp only [Nat.cast_zero, zero_add] at hn
    have hin : NnfGate.chg c' ∈ Icc (-R) R := by
      rw [Finset.mem_Icc]
      have := abs_chg_le c'
      exact abs_le.mp (by linarith)
    show (Dm x * 1) c c' = ∑ S ∈ Icc (-R) R, dl c' (NnfGate.chg c') c S * ex S x
    rw [Matrix.mul_one, Finset.sum_eq_single (NnfGate.chg c')]
    · unfold Dm
      rw [Matrix.diagonal_apply]
      by_cases h : c = c'
      · subst h
        simp [dl]
      · simp [dl, h]
    · intro S _ hS
      simp [dl, hS]
    · intro h
      exact absurd hin h
  | succ n ih =>
    intro m hn c
    have hn' : (n : ℤ) + 2 ≤ R := by push_cast at hn; linarith
    have hG : (fun k => Matrix.transpose (T (m + (n + 1) - 1 - k))) = (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) := by
      funext k
      rw [show m + (n + 1) - 1 - k = m + 1 + n - 1 - k by omega]
    rw [hG]
    have hsupp := walkC_supp (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) |NnfGate.chg c'|
      (dl_supp c' _) n
    have hstep : ∀ S, walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) (n + 1) c S =
        ∑ d, T m c d * walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d
          (S - NnfGate.chg c) := by
      intro S
      show ∑ d, Matrix.transpose (T (m + 1 + n - 1 - n)) d c *
          walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d (S - sh true c) = _
      rw [show m + 1 + n - 1 - n = m by omega]
      rfl
    have hc1 := abs_chg_le c'
    calc (Dm x * prodUp T x m (n + 1)) c c'
        = ex (NnfGate.chg c) x * ∑ d, T m c d * (Dm x * prodUp T x (m + 1) n) d c' := by
          rw [prodUp_cons T x n m, Dm, Matrix.diagonal_mul, Matrix.mul_apply]
      _ = ex (NnfGate.chg c) x * ∑ d, T m c d * ∑ S ∈ Icc (-R) R,
            walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d S * ex S x := by
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [ih (m + 1) hn' d]
      _ = ∑ S ∈ Icc (-R) R,
            walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) (n + 1) c S * ex S x := by
          simp only [hstep, Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hsh := sum_shift_eq (fun S => walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d S)
            (fun S => ex S x) R (NnfGate.chg c) (abs_chg_le c)
            (fun S hS => (hsupp d S hS).trans (by push_cast at hn; linarith))
          try simp only at hsh
          have e : ∑ S ∈ Icc (-R) R, T m c d *
              walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d (S - NnfGate.chg c) * ex S x =
              T m c d * ∑ S ∈ Icc (-R) R,
              walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n d (S - NnfGate.chg c) * ex S x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by ring
          rw [e, hsh]
          simp only [ex_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring

/-- **Entries, read downwards.** An entry of `T_m D ⋯ T_{m+n} D` is the column walk of `T_{m+n}ᵀ, …, T_{m+1}ᵀ` followed by `T_mᵀ`
without a phase. -/
theorem entry_down (T : ℕ → M3) (x : ℝ) (c' : Fin 3) (R : ℤ) (n m : ℕ) (hn : (n : ℤ) + 2 ≤ R) (c : Fin 3) :
    prodUp T x m (n + 1) c c' =
      ∑ S ∈ Icc (-R) R, stepC (Matrix.transpose (T m)) false
        (walkC (fun k => Matrix.transpose (T (m + 1 + n - 1 - k))) true (dl c' (NnfGate.chg c')) n) c S * ex S x := by
  rw [prodUp_cons T x n m, Matrix.mul_apply]
  simp only [col_eq T x c' R n (m + 1) hn]
  unfold stepC
  have hsh : ∀ d : Fin 3, sh false d = 0 := fun d => rfl
  simp only [hsh, sub_zero, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun d _ => by ring

/-! ## The grid average keeps frequency zero -/

theorem grid_sum (L : ℕ) (x₀ : ℝ) (a : ℤ → ℂ) (R : ℤ) (hR0 : 0 ≤ R) (hR : R ≤ 2 * L) :
    ∑ t : Fin (2 * L + 1), ∑ S ∈ Icc (-R) R, a S * ex S (eqGrid L x₀ t) = ((2 * L + 1 : ℕ) : ℂ) * a 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : ℤ)]
  · simp [ex_zero]
  · intro S hS h0
    rw [← Finset.mul_sum]
    have hb : |S| ≤ 2 * (L : ℤ) := by
      have := abs_le.mpr (Finset.mem_Icc.mp hS)
      linarith
    have := eqGrid_exp_sum L x₀ S h0 hb
    unfold ex
    rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨by linarith, hR0⟩) h

end NnfProd

#print axioms NnfProd.prodUp_cons
#print axioms NnfProd.row_eq
#print axioms NnfProd.col_eq
#print axioms NnfProd.entry_down
#print axioms NnfProd.grid_sum
