/-
CornerExpansion.lean — the model in several dimensions has a Fourier expansion on `[−E, E]^d` (round 1, 1 Dec 2026;
written by Claude). Companion to `CornerIdentity`: Corollary A.20 is stated for every family `c` with
`f(x) = Σ_{k ∈ [−E,E]^d} c_k e^{i k·x}`, and `fd_expansion` shows that such a family exists.

Route: in the encoding frame `R_X(y) = e^{−iy/2} H diag(1, e^{iy}) H` (`rx_diag`), so after the encodings at positions `1, …, L`
every entry of the circuit matrix is `e^{−i n·x/2} P(z)` with `z_r = e^{i x_r}`, `P` a polynomial of degree `≤ n_r` in `z_r`, and
`n_r` the number of encodings of input `r` (`Rep`, `rep_circ`). Then `|P(z)|² = Σ_{m,m'} p_m conj(p_{m'}) e^{i(m−m')·x}` has its
frequencies in `[−E, E]^d` (`sq_expand`).

  * `Dm_eq`, `rx_diag`, `rx_entry`, `Qp_deg`          one encoding gate;
  * `Rep`, `rep_mul_const`, `rx_step`, `cnt`, `cnt_eq`, `rep_circ`   the circuit;
  * `mono`, `conj_ex`, `ex_sub`, `sq_expand`          `|P(z)|²`;
  * `fd_expansion`                                     the expansion of `f`.
-/
import Mathlib
import PathStructure
import CornerIdentity

open Finset PathStructure CornerIdentity

noncomputable section

namespace CornerExpansion

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable {d : ℕ}

/-! ## One encoding gate -/

lemma Dm_eq (y : ℝ) : Dm (S := Fin 2) id y =
    Complex.exp (-(Complex.I * (y : ℂ) / 2)) • Matrix.diagonal ![1, Complex.exp (Complex.I * (y : ℂ))] := by
  have e1 : Complex.exp (Complex.I * (y : ℂ) / 2) =
      Complex.exp (-(Complex.I * (y : ℂ) / 2)) * Complex.exp (Complex.I * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dm, e1]

/-- `R_X(y) = e^{−iy/2} H diag(1, e^{iy}) H`. -/
lemma rx_diag (y : ℝ) : PathStructure.RXm y =
    Complex.exp (-(Complex.I * (y : ℂ) / 2)) • (Hm * Matrix.diagonal ![1, Complex.exp (Complex.I * (y : ℂ))] * Hm) := by
  rw [PathStructure.RXm_eq, Dm_eq, Matrix.mul_smul, Matrix.smul_mul]

/-- The polynomial entries of `H diag(1, z_{r0}) H`. -/
def Qp (r0 : Fin d) (m k : Fin 2) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.C (Hm m 0 * Hm 0 k) + MvPolynomial.C (Hm m 1 * Hm 1 k) * MvPolynomial.X r0

lemma rx_entry (r0 : Fin d) (y : ℝ) (z : Fin d → ℂ) (hz : z r0 = Complex.exp (Complex.I * (y : ℂ))) (m k : Fin 2) :
    PathStructure.RXm y m k = Complex.exp (-(Complex.I * (y : ℂ) / 2)) * MvPolynomial.eval z (Qp r0 m k) := by
  rw [rx_diag, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal,
    Matrix.mul_diagonal]
  simp only [Qp, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hz, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

lemma Qp_deg (r0 : Fin d) (m k : Fin 2) (r : Fin d) : (Qp r0 m k).degreeOf r ≤ if r0 = r then 1 else 0 := by
  refine (MvPolynomial.degreeOf_add_le r _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _
  · refine (MvPolynomial.degreeOf_C_mul_le _ r _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    by_cases h : r = r0
    · subst h; simp
    · simp [h]

/-! ## The circuit -/

/-- `z_r = e^{i x_r}`. -/
def zv (x : Fin d → ℝ) : Fin d → ℂ := fun r => Complex.exp (Complex.I * (x r : ℂ))

/-- `e^{−i n·x/2}`. -/
def ph (n : Fin d → ℕ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (((-(∑ r, (n r : ℝ) * x r) / 2 : ℝ) : ℂ) * Complex.I)

lemma norm_ph (n : Fin d → ℕ) (x : Fin d → ℝ) : ‖ph n x‖ = 1 := by
  unfold ph
  exact Complex.norm_exp_ofReal_mul_I _

lemma ph_step (r0 : Fin d) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    ph (fun r => n r + if r0 = r then 1 else 0) x = Complex.exp (-(Complex.I * (x r0 : ℂ) / 2)) * ph n x := by
  have hs : (∑ r, (((n r + if r0 = r then 1 else 0 : ℕ) : ℝ)) * x r) = (∑ r, (n r : ℝ) * x r) + x r0 := by
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [ph]
  rw [hs, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every entry of `F x` is `e^{−i n·x/2} P(z)` with `deg_r P ≤ n_r`. -/
def Rep (n : Fin d → ℕ) (F : (Fin d → ℝ) → M2) : Prop :=
  ∃ P : Fin 2 → Fin 2 → MvPolynomial (Fin d) ℂ, (∀ i j r, (P i j).degreeOf r ≤ n r) ∧
    ∀ x i j, F x i j = ph n x * MvPolynomial.eval (zv x) (P i j)

lemma rep_mul_const (A : M2) (n : Fin d → ℕ) (F : (Fin d → ℝ) → M2) (h : Rep n F) :
    Rep n (fun x => A * F x) := by
  obtain ⟨P, hdeg, hF⟩ := h
  refine ⟨fun i j => ∑ k, MvPolynomial.C (A i k) * P k j, fun i j r => ?_, fun x i j => ?_⟩
  · beta_reduce
    refine (MvPolynomial.degreeOf_sum_le r _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ r _).trans (hdeg k j r)
  · beta_reduce
    rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF x k j, map_mul, MvPolynomial.eval_C]
    ring

lemma rx_step (r0 : Fin d) (n : Fin d → ℕ) (F : (Fin d → ℝ) → M2) (h : Rep n F) :
    Rep (fun r => n r + if r0 = r then 1 else 0) (fun x => PathStructure.RXm (x r0) * F x) := by
  obtain ⟨P, hdeg, hF⟩ := h
  refine ⟨fun i j => ∑ k, Qp r0 i k * P k j, fun i j r => ?_, fun x i j => ?_⟩
  · beta_reduce
    refine (MvPolynomial.degreeOf_sum_le r _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le r _ _).trans ?_
    have h1 := Qp_deg r0 i k r
    have h2 := hdeg k j r
    omega
  · beta_reduce
    rw [Matrix.mul_apply, ph_step, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rx_entry r0 (x r0) (zv x) rfl, hF x k j, map_mul]
    ring

/-- Number of encodings of input `r` among positions `1, …, L`. -/
def cnt (inp : ℕ → Fin d) : ℕ → Fin d → ℕ
  | 0, _ => 0
  | L + 1, r => cnt inp L r + if inp (L + 1) = r then 1 else 0

lemma cnt_succ (inp : ℕ → Fin d) (L : ℕ) :
    cnt inp (L + 1) = fun r => cnt inp L r + if inp (L + 1) = r then 1 else 0 := by
  funext r
  rw [cnt]

lemma cnt_eq (inp : ℕ → Fin d) (r : Fin d) : ∀ L, cnt inp L r = ((Icc 1 L).filter (fun l => inp l = r)).card
  | 0 => by
    rw [cnt, Finset.Icc_eq_empty_of_lt (show 0 < 1 by omega)]
    simp
  | L + 1 => by
    rw [cnt, cnt_eq inp r L, Finset.card_filter, Finset.card_filter,
      Finset.sum_Icc_succ_top (show 1 ≤ L + 1 by omega)]

lemma rep_circ (inp : ℕ → Fin d) : ∀ (L : ℕ) (V : Fin (L + 1) → M2),
    Rep (cnt inp L) (fun x => circP L V (fun l => x (inp l)))
  | 0, V => by
    refine ⟨fun i j => MvPolynomial.C (V 0 i j), fun i j r => ?_, fun x i j => ?_⟩
    · simp
    · simp [circP, ph, cnt]
  | L + 1, V => by
    have e : (fun x : Fin d → ℝ => circP (L + 1) V (fun l => x (inp l))) =
        fun x => V (Fin.last (L + 1)) *
          (PathStructure.RXm (x (inp (L + 1))) * circP L (fun i => V (Fin.castSucc i)) (fun l => x (inp l))) := by
      funext x
      simp only [circP, mul_assoc]
    rw [e, cnt_succ]
    exact rep_mul_const _ _ _ (rx_step (inp (L + 1)) _ _ (rep_circ inp L _))

/-! ## `|P(z)|²` -/

/-- `e^{i k·x}`. -/
def ex (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ := Complex.exp (Complex.I * ∑ r, (k r : ℂ) * (x r : ℂ))

/-- `m − m'`. -/
def dif (q : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) : Fin d → ℤ := fun r => (q.1 r : ℤ) - q.2 r

lemma mono (m : Fin d →₀ ℕ) (x : Fin d → ℝ) : ∏ r, zv x r ^ m r = ex (fun r => (m r : ℤ)) x := by
  unfold ex zv
  simp only [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

lemma conj_ex (k : Fin d → ℤ) (x : Fin d → ℝ) : starRingEnd ℂ (ex k x) = ex (fun r => -k r) x := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sum, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma ex_sub (m1 m2 : Fin d →₀ ℕ) (x : Fin d → ℝ) :
    ex (dif (m1, m2)) x = ex (fun r => (m1 r : ℤ)) x * ex (fun r => -(m2 r : ℤ)) x := by
  unfold ex dif
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

/-- `|P(z)|²` has its frequencies in `[−E, E]^d` when `deg_r P ≤ E`. -/
lemma sq_expand (E : ℕ) (p : MvPolynomial (Fin d) ℂ) (hp : ∀ r, p.degreeOf r ≤ E) :
    ∃ c : (Fin d → ℤ) → ℂ, ∀ x : Fin d → ℝ,
      ((‖MvPolynomial.eval (zv x) p‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ box d E, c k * ex k x := by
  have hmaps : ∀ q ∈ p.support ×ˢ p.support, dif q ∈ box d E := by
    intro q hq
    rw [Finset.mem_product] at hq
    have h1 := fun r => (MvPolynomial.monomial_le_degreeOf r hq.1).trans (hp r)
    have h2 := fun r => (MvPolynomial.monomial_le_degreeOf r hq.2).trans (hp r)
    show dif q ∈ Fintype.piFinset fun _ => Icc (-(E : ℤ)) E
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, dif]
    intro r
    have := h1 r
    have := h2 r
    omega
  refine ⟨fun k => ∑ q ∈ (p.support ×ˢ p.support).filter (fun q => dif q = k),
    p.coeff q.1 * starRingEnd ℂ (p.coeff q.2), fun x => ?_⟩
  beta_reduce
  have hev : MvPolynomial.eval (zv x) p = ∑ m ∈ p.support, p.coeff m * ex (fun r => (m r : ℤ)) x := by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun m _ => by rw [mono]
  have hcj : starRingEnd ℂ (MvPolynomial.eval (zv x) p) =
      ∑ m ∈ p.support, starRingEnd ℂ (p.coeff m) * ex (fun r => -(m r : ℤ)) x := by
    rw [hev, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, conj_ex]
  have hnorm : ((‖MvPolynomial.eval (zv x) p‖ ^ 2 : ℝ) : ℂ) =
      MvPolynomial.eval (zv x) p * starRingEnd ℂ (MvPolynomial.eval (zv x) p) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  calc ((‖MvPolynomial.eval (zv x) p‖ ^ 2 : ℝ) : ℂ)
      = ∑ q ∈ p.support ×ˢ p.support, p.coeff q.1 * starRingEnd ℂ (p.coeff q.2) * ex (dif q) x := by
        rw [hnorm, hcj, hev, Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
        try dsimp only
        rw [ex_sub]
        ring
    _ = ∑ k ∈ box d E, (∑ q ∈ (p.support ×ˢ p.support).filter (fun q => dif q = k),
          p.coeff q.1 * starRingEnd ℂ (p.coeff q.2)) * ex k x := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqk : dif q = k := (Finset.mem_filter.mp hq).2
        rw [hqk]

/-! ## The expansion of `f` -/

/-- **`f` is a trigonometric polynomial on `[−E, E]^d`**: for the model of `CornerIdentity` (no condition on the gates), there is
a family `c` with `f(x) = Σ_{k ∈ [−E,E]^d} c_k e^{i k·x}`. -/
theorem fd_expansion (E L : ℕ) (V : Fin (L + 1 + 1) → M2) (inp : ℕ → Fin d)
    (hcount : ∀ r, ((Icc 1 (L + 1)).filter (fun l => inp l = r)).card = E) :
    ∃ c : (Fin d → ℤ) → ℂ, ∀ x : Fin d → ℝ, ((fd L V inp x : ℝ) : ℂ) =
      ∑ k ∈ box d E, c k * Complex.exp (Complex.I * ∑ r, (k r : ℂ) * (x r : ℂ)) := by
  obtain ⟨P, hdeg, hF⟩ := rep_circ inp (L + 1) V
  have hE : ∀ i j r, (P i j).degreeOf r ≤ E := fun i j r => by
    have h := hdeg i j r
    rw [cnt_eq, hcount] at h
    exact h
  obtain ⟨c0, hc0⟩ := sq_expand E (P 0 0) (hE 0 0)
  obtain ⟨c1, hc1⟩ := sq_expand E (P 1 0) (hE 1 0)
  refine ⟨fun k => c0 k - c1 k, fun x => ?_⟩
  beta_reduce
  have hn : ∀ i, ‖circP (L + 1) V (fun l => x (inp l)) i 0‖ = ‖MvPolynomial.eval (zv x) (P i 0)‖ := by
    intro i
    have h := hF x i 0
    beta_reduce at h
    rw [h, norm_mul, norm_ph, one_mul]
  simp only [fd, hn]
  rw [Complex.ofReal_sub, hc0 x, hc1 x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ex]
  ring

end CornerExpansion

#print axioms CornerExpansion.rx_diag
#print axioms CornerExpansion.rep_circ
#print axioms CornerExpansion.sq_expand
#print axioms CornerExpansion.fd_expansion
