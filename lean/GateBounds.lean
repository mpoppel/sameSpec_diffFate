/-
GateBounds.lean — Corollary A.24 of the paper (a frame-bound reduction for gate control) (round 1, 30 Nov 2026; written by Claude).

Paper (Appendix A.12). With s_c = Σ_k c_k s_k², f_c = Σ_k c_k f_k², p_c = Σ_k c_k s_k f_k and
Q(c) = ⟨|s_c + conj f_c|²⟩ + 4⟨(Im p_c)²⟩ (Proposition A.23), let A_S² be the smallest eigenvalue of the Gram matrix of {s_k²} and σ_F²
the largest eigenvalue of that of {f_k²}. Then
  (i)  λ_min(G_mid) ≥ (A_S − σ_F)_+²,    and    (ii)  λ_min(G) ≥ min(1, λ_min(G_mid)) − ‖C‖
for G = [[I, C], [Cᵀ, G_mid]].

Here:
  * the average ⟨u⟩ over x is the exact average over an equispaced grid of `N` points, `avg u = (Σ_t u_t)/N`; the families
    s_k, f_k are given by their values on the grid;
  * the Gram matrix of {s_k²} has Rayleigh quotient c†Γc = ⟨|s_c|²⟩, so its smallest eigenvalue is the infimum of ⟨|s_c|²⟩ over unit c
    (`AS2`) and the largest of {f_k²} is the supremum of ⟨|f_c|²⟩ (`sF2`), as `sigmaMin`/`sigmaMax` are defined in `PhaseLocking`;
  * `Q_ge_frame`: Q(c) ≥ (A − σ)_+² ‖c‖² whenever A²‖c‖² ≤ ⟨|s_c|²⟩ and ⟨|f_c|²⟩ ≤ σ²‖c‖² for all c (the paper's proof of (i));
  * `cor_i`: (i) with A = √AS2, σ = √sF2, in the form Q(c) ≥ (A_S − σ_F)_+² ‖c‖² for all c, i.e. min over unit c of Q, which is
    λ_min(G_mid) by Proposition A.23 (that identification is the part of A.23 proved by hand);
  * `block_bound`, `cor_ii`: (ii), with λ_min of G and of G_mid as infima of their Rayleigh quotients and ‖C‖ entering through the
    bound |aᵀCb| ≤ ‖C‖ ‖a‖ ‖b‖ (Weyl's inequality in Rayleigh form).
-/
import Mathlib

open Finset Matrix

noncomputable section

namespace GateBounds

/-! ## Part (i) -/

section PartI

variable {N E : ℕ}

/-- Grid average `⟨u⟩`. -/
def avg (u : Fin N → ℝ) : ℝ := (∑ t, u t) / N

/-- `‖c‖²` for `c ∈ ℂ^E`. -/
def cn2 (c : Fin E → ℂ) : ℝ := ∑ k, Complex.normSq (c k)

/-- `s_c = Σ_k c_k s_k²` on the grid. -/
def sc (s : Fin E → Fin N → ℂ) (c : Fin E → ℂ) (t : Fin N) : ℂ := ∑ k, c k * s k t ^ 2

/-- `p_c = Σ_k c_k s_k f_k` on the grid. -/
def pc (s f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) (t : Fin N) : ℂ := ∑ k, c k * (s k t * f k t)

/-- `Q(c) = ⟨|s_c + conj f_c|²⟩ + 4⟨(Im p_c)²⟩` (Proposition A.23); `f_c` is `sc f c`. -/
def Q (s f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) : ℝ :=
  avg (fun t => Complex.normSq (sc s c t + starRingEnd ℂ (sc f c t))) + 4 * avg (fun t => (pc s f c t).im ^ 2)

/-- `A_S²`: the smallest eigenvalue of the Gram matrix of `{s_k²}`, as the infimum of its Rayleigh quotient `⟨|s_c|²⟩`. -/
def AS2 (s : Fin E → Fin N → ℂ) : ℝ :=
  sInf {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc s c t))}

/-- `σ_F²`: the largest eigenvalue of the Gram matrix of `{f_k²}`, as the supremum of `⟨|f_c|²⟩`. -/
def sF2 (f : Fin E → Fin N → ℂ) : ℝ :=
  sSup {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc f c t))}

lemma avg_nonneg {u : Fin N → ℝ} (h : ∀ t, 0 ≤ u t) : 0 ≤ avg u :=
  div_nonneg (Finset.sum_nonneg fun t _ => h t) (Nat.cast_nonneg N)

/-- Pointwise: `|a + conj b|² = |a|² + |b|² + 2 Re(a b)`. -/
lemma normSq_add_conj (a b : ℂ) :
    Complex.normSq (a + starRingEnd ℂ b) = Complex.normSq a + Complex.normSq b + 2 * (a * b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.mul_re]
  ring

/-- Pointwise: `−√(|a|²) √(|b|²) ≤ Re(a b)`. -/
lemma re_mul_ge (a b : ℂ) :
    -(Real.sqrt (Complex.normSq a) * Real.sqrt (Complex.normSq b)) ≤ (a * b).re := by
  have h : (a * b).re ^ 2 ≤ Complex.normSq a * Complex.normSq b := by
    simp only [Complex.normSq_apply, Complex.mul_re]
    nlinarith [sq_nonneg (a.re * b.im + a.im * b.re)]
  have h2 := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (Complex.normSq_nonneg a)] at h2
  exact (abs_le.mp h2).1

/-- **Reverse triangle inequality** on the grid: `(√U − √V)² ≤ Σ_t |u_t + conj v_t|²` with `U = Σ|u_t|²`, `V = Σ|v_t|²`. -/
lemma rev_tri (u v : Fin N → ℂ) :
    (Real.sqrt (∑ t, Complex.normSq (u t)) - Real.sqrt (∑ t, Complex.normSq (v t))) ^ 2 ≤
      ∑ t, Complex.normSq (u t + starRingEnd ℂ (v t)) := by
  set U := ∑ t, Complex.normSq (u t) with hU
  set V := ∑ t, Complex.normSq (v t) with hV
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  have hsum : ∑ t, Complex.normSq (u t + starRingEnd ℂ (v t)) = U + V + 2 * ∑ t, (u t * v t).re := by
    rw [hU, hV, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => normSq_add_conj (u t) (v t)
  -- Cauchy–Schwarz for the square roots of the pointwise norms
  have hcs : (∑ t, Real.sqrt (Complex.normSq (u t)) * Real.sqrt (Complex.normSq (v t))) ^ 2 ≤ U * V := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t => Real.sqrt (Complex.normSq (u t)))
      (fun t => Real.sqrt (Complex.normSq (v t)))
    simpa only [Real.sq_sqrt, Complex.normSq_nonneg] using this
  have hS0 : 0 ≤ ∑ t, Real.sqrt (Complex.normSq (u t)) * Real.sqrt (Complex.normSq (v t)) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS : ∑ t, Real.sqrt (Complex.normSq (u t)) * Real.sqrt (Complex.normSq (v t)) ≤ Real.sqrt U * Real.sqrt V := by
    rw [← Real.sqrt_mul hU0]
    calc _ = Real.sqrt ((∑ t, Real.sqrt (Complex.normSq (u t)) * Real.sqrt (Complex.normSq (v t))) ^ 2) :=
          (Real.sqrt_sq hS0).symm
      _ ≤ Real.sqrt (U * V) := Real.sqrt_le_sqrt hcs
  have hX : -(Real.sqrt U * Real.sqrt V) ≤ ∑ t, (u t * v t).re := by
    have h1 : -(∑ t, Real.sqrt (Complex.normSq (u t)) * Real.sqrt (Complex.normSq (v t))) ≤ ∑ t, (u t * v t).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun t _ => re_mul_ge (u t) (v t)
    linarith
  rw [hsum]
  have e1 : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU0
  have e2 : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0
  nlinarith [e1, e2, hX]

/-- **The bound of Corollary A.24(i)** under frame inequalities with constants `A`, `σ`. -/
theorem Q_ge_frame (hN : 0 < N) (s f : Fin E → Fin N → ℂ) {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 ≤ σ)
    (hS : ∀ c, A ^ 2 * cn2 c ≤ avg (fun t => Complex.normSq (sc s c t)))
    (hF : ∀ c, avg (fun t => Complex.normSq (sc f c t)) ≤ σ ^ 2 * cn2 c) (c : Fin E → ℂ) :
    (max (A - σ) 0) ^ 2 * cn2 c ≤ Q s f c := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set U := ∑ t, Complex.normSq (sc s c t) with hU
  set V := ∑ t, Complex.normSq (sc f c t) with hV
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
  have hc0 : 0 ≤ cn2 c := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  -- the second term of Q is nonnegative
  have hQ : avg (fun t => Complex.normSq (sc s c t + starRingEnd ℂ (sc f c t))) ≤ Q s f c := by
    unfold Q
    have : 0 ≤ avg (fun t => (pc s f c t).im ^ 2) := avg_nonneg fun t => sq_nonneg _
    linarith
  have hrt := rev_tri (sc s c) (sc f c)
  rw [← hU, ← hV] at hrt
  -- frame bounds in terms of U, V
  have hSU : A ^ 2 * cn2 c * N ≤ U := by
    have := hS c
    unfold avg at this
    rw [le_div_iff₀ hn] at this
    exact this
  have hFV : V ≤ σ ^ 2 * cn2 c * N := by
    have := hF c
    unfold avg at this
    rw [div_le_iff₀ hn] at this
    exact this
  set k := Real.sqrt (cn2 c) with hk
  set m := Real.sqrt (N : ℝ) with hm
  have hk2 : k ^ 2 = cn2 c := Real.sq_sqrt hc0
  have hm2 : m ^ 2 = N := Real.sq_sqrt hn.le
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have ha0 : 0 ≤ Real.sqrt U := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  have ha2 : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU0
  have hb2 : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0
  -- √U ≥ A k m and √V ≤ σ k m
  have hP : A * k * m ≤ Real.sqrt U := by
    have hP0 : 0 ≤ A * k * m := mul_nonneg (mul_nonneg hA hk0) hm0
    have hsq : (A * k * m) ^ 2 ≤ Real.sqrt U ^ 2 := by
      rw [ha2, mul_pow, mul_pow, hk2, hm2]; exact hSU
    calc A * k * m = Real.sqrt ((A * k * m) ^ 2) := (Real.sqrt_sq hP0).symm
      _ ≤ Real.sqrt (Real.sqrt U ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt U := Real.sqrt_sq ha0
  have hR : Real.sqrt V ≤ σ * k * m := by
    have hR0 : 0 ≤ σ * k * m := mul_nonneg (mul_nonneg hσ hk0) hm0
    have hsq : Real.sqrt V ^ 2 ≤ (σ * k * m) ^ 2 := by
      rw [hb2, mul_pow, mul_pow, hk2, hm2]; exact hFV
    calc Real.sqrt V = Real.sqrt (Real.sqrt V ^ 2) := (Real.sqrt_sq hb0).symm
      _ ≤ Real.sqrt ((σ * k * m) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = σ * k * m := Real.sqrt_sq hR0
  -- combine
  have hgoal : (max (A - σ) 0) ^ 2 * cn2 c * N ≤ ∑ t, Complex.normSq (sc s c t + starRingEnd ℂ (sc f c t)) := by
    rcases le_total (A - σ) 0 with h | h
    · rw [max_eq_right h]
      have h0 : (0 : ℝ) ^ 2 * cn2 c * N = 0 := by ring
      rw [h0]
      exact Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
    · rw [max_eq_left h]
      have hd : (A - σ) * k * m ≤ Real.sqrt U - Real.sqrt V := by nlinarith
      have hd0 : 0 ≤ (A - σ) * k * m := mul_nonneg (mul_nonneg h hk0) hm0
      have hsq : ((A - σ) * k * m) ^ 2 ≤ (Real.sqrt U - Real.sqrt V) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hd hd hd0 (hd0.trans hd)
      calc (A - σ) ^ 2 * cn2 c * N = ((A - σ) * k * m) ^ 2 := by rw [mul_pow, mul_pow, hk2, hm2]
        _ ≤ (Real.sqrt U - Real.sqrt V) ^ 2 := hsq
        _ ≤ _ := hrt
  have hn' : (N : ℝ) ≠ 0 := hn.ne'
  calc (max (A - σ) 0) ^ 2 * cn2 c
      = (max (A - σ) 0) ^ 2 * cn2 c * N / N := by field_simp
    _ ≤ (∑ t, Complex.normSq (sc s c t + starRingEnd ℂ (sc f c t))) / N :=
        div_le_div_of_nonneg_right hgoal hn.le
    _ = avg (fun t => Complex.normSq (sc s c t + starRingEnd ℂ (sc f c t))) := rfl
    _ ≤ Q s f c := hQ

/-! ### The frame constants as extremes of the Rayleigh quotients -/

lemma sc_smul (s : Fin E → Fin N → ℂ) (r : ℝ) (c : Fin E → ℂ) (t : Fin N) :
    sc s (fun k => (r : ℂ) * c k) t = (r : ℂ) * sc s c t := by
  unfold sc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma avg_smul (s : Fin E → Fin N → ℂ) (r : ℝ) (c : Fin E → ℂ) :
    avg (fun t => Complex.normSq (sc s (fun k => (r : ℂ) * c k) t)) = r ^ 2 * avg (fun t => Complex.normSq (sc s c t)) := by
  unfold avg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [sc_smul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

lemma cn2_smul (r : ℝ) (c : Fin E → ℂ) : cn2 (fun k => (r : ℂ) * c k) = r ^ 2 * cn2 c := by
  unfold cn2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring

lemma cn2_eq_zero {c : Fin E → ℂ} (h : cn2 c = 0) : c = 0 := by
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (c k))).1 h k (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp hk

lemma sc_zero (s : Fin E → Fin N → ℂ) (t : Fin N) : sc s 0 t = 0 := by
  simp [sc]

/-- Homogeneity: the Rayleigh quotient on any `c ≠ 0` is that on the unit vector `c/‖c‖`. -/
lemma unit_of (c : Fin E → ℂ) (hc : cn2 c ≠ 0) :
    cn2 (fun k => ((Real.sqrt (cn2 c))⁻¹ : ℝ) * c k) = 1 := by
  have hc0 : 0 ≤ cn2 c := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  rw [cn2_smul, inv_pow, Real.sq_sqrt hc0, inv_mul_cancel₀ hc]

lemma AS2_frame (s : Fin E → Fin N → ℂ) (c : Fin E → ℂ) :
    AS2 s * cn2 c ≤ avg (fun t => Complex.normSq (sc s c t)) := by
  by_cases hc : cn2 c = 0
  · rw [hc, mul_zero]
    exact avg_nonneg fun t => Complex.normSq_nonneg _
  · have hc0 : 0 < cn2 c := lt_of_le_of_ne (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Ne.symm hc)
    set r : ℝ := (Real.sqrt (cn2 c))⁻¹ with hr
    have hu := unit_of c hc
    have hmem : avg (fun t => Complex.normSq (sc s (fun k => (r : ℂ) * c k) t)) ∈
        {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc s c t))} := ⟨_, hu, rfl⟩
    have hbdd : BddBelow {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc s c t))} :=
      ⟨0, fun _ ⟨c, _, h⟩ => h ▸ avg_nonneg fun t => Complex.normSq_nonneg _⟩
    have h1 := csInf_le hbdd hmem
    rw [avg_smul] at h1
    have hr2 : r ^ 2 = (cn2 c)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hc0.le]
    rw [hr2] at h1
    -- h1 : AS2 s ≤ (cn2 c)⁻¹ * avg …
    have := mul_le_mul_of_nonneg_right h1 hc0.le
    rwa [mul_comm (cn2 c)⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one] at this

/-- `√(|z|²) = ‖z‖`. -/
lemma sqrt_normSq (z : ℂ) : Real.sqrt (Complex.normSq z) = ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]

/-- Cauchy–Schwarz: `|Σ_k c_k a_k|² ≤ (Σ |c_k|²)(Σ |a_k|²)`. -/
lemma normSq_sum_le (c a : Fin E → ℂ) :
    Complex.normSq (∑ k, c k * a k) ≤ cn2 c * ∑ k, Complex.normSq (a k) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖c k‖) (fun k => ‖a k‖)
  have htri : ‖∑ k, c k * a k‖ ≤ ∑ k, ‖c k‖ * ‖a k‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  have hnn : 0 ≤ ‖∑ k, c k * a k‖ := norm_nonneg _
  have hsq : ‖∑ k, c k * a k‖ ^ 2 ≤ (∑ k, ‖c k‖ * ‖a k‖) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul htri htri hnn (hnn.trans htri)
  unfold cn2
  simp only [Complex.normSq_eq_norm_sq]
  exact hsq.trans h

/-- The flip Rayleigh quotient is bounded on unit vectors. -/
lemma sF2_bdd (f : Fin E → Fin N → ℂ) :
    BddAbove {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc f c t))} := by
  refine ⟨avg (fun t => ∑ k, Complex.normSq (f k t ^ 2)), fun r ⟨c, hc, hr⟩ => ?_⟩
  rw [hr]
  unfold avg
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine Finset.sum_le_sum fun t _ => ?_
  have h := normSq_sum_le c (fun k => f k t ^ 2)
  rw [hc, one_mul] at h
  exact h

lemma sF2_frame (f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) :
    avg (fun t => Complex.normSq (sc f c t)) ≤ sF2 f * cn2 c := by
  by_cases hc : cn2 c = 0
  · have h0 : c = 0 := cn2_eq_zero hc
    subst h0
    rw [hc, mul_zero]
    have : ∀ t, sc f 0 t = 0 := sc_zero f
    simp only [this, map_zero]
    unfold avg
    simp
  · have hc0 : 0 < cn2 c := lt_of_le_of_ne (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Ne.symm hc)
    set r : ℝ := (Real.sqrt (cn2 c))⁻¹ with hr
    have hu := unit_of c hc
    have hmem : avg (fun t => Complex.normSq (sc f (fun k => (r : ℂ) * c k) t)) ∈
        {r | ∃ c : Fin E → ℂ, cn2 c = 1 ∧ r = avg (fun t => Complex.normSq (sc f c t))} := ⟨_, hu, rfl⟩
    have h1 := le_csSup (sF2_bdd f) hmem
    rw [avg_smul] at h1
    have hr2 : r ^ 2 = (cn2 c)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hc0.le]
    rw [hr2] at h1
    have := mul_le_mul_of_nonneg_right h1 hc0.le
    rwa [mul_comm (cn2 c)⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one] at this

lemma AS2_nonneg (s : Fin E → Fin N → ℂ) : 0 ≤ AS2 s :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ avg_nonneg fun _ => Complex.normSq_nonneg _

lemma sF2_nonneg (f : Fin E → Fin N → ℂ) : 0 ≤ sF2 f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ avg_nonneg fun _ => Complex.normSq_nonneg _

/-- **Corollary A.24(i).** With `A_S = √(λ_min)` of the stay Gram matrix and `σ_F = √(λ_max)` of the flip Gram matrix,
`Q(c) ≥ (A_S − σ_F)_+² ‖c‖²` for every `c`; so the minimum of `Q` on unit vectors, which is `λ_min(G_mid)` by
Proposition A.23, is at least `(A_S − σ_F)_+²`. -/
theorem cor_i (hN : 0 < N) (s f : Fin E → Fin N → ℂ) (c : Fin E → ℂ) :
    (max (Real.sqrt (AS2 s) - Real.sqrt (sF2 f)) 0) ^ 2 * cn2 c ≤ Q s f c := by
  refine Q_ge_frame hN s f (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun c => ?_) (fun c => ?_) c
  · rw [Real.sq_sqrt (AS2_nonneg s)]; exact AS2_frame s c
  · rw [Real.sq_sqrt (sF2_nonneg f)]; exact sF2_frame f c

end PartI

/-! ## Part (ii) -/

section PartII

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma dot_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq κ] in
/-- **Weyl's inequality in Rayleigh form** for `G = [[I, C], [Cᵀ, G_mid]]`, written through its quadratic form. -/
theorem block_bound (Gm : Matrix κ κ ℝ) (C : Matrix (Fin 3) κ ℝ) {lam cn : ℝ} (hcn : 0 ≤ cn)
    (hG : ∀ w : κ → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Gm *ᵥ w))
    (hC : ∀ (a : Fin 3 → ℝ) (w : κ → ℝ), |a ⬝ᵥ (C *ᵥ w)| ≤ cn * Real.sqrt (a ⬝ᵥ a) * Real.sqrt (w ⬝ᵥ w))
    (a : Fin 3 → ℝ) (w : κ → ℝ) :
    (min 1 lam - cn) * (a ⬝ᵥ a + w ⬝ᵥ w) ≤ a ⬝ᵥ a + w ⬝ᵥ (Gm *ᵥ w) + 2 * (a ⬝ᵥ (C *ᵥ w)) := by
  set x := Real.sqrt (a ⬝ᵥ a) with hx
  set y := Real.sqrt (w ⬝ᵥ w) with hy
  have hx2 : x ^ 2 = a ⬝ᵥ a := Real.sq_sqrt (dot_self_nonneg a)
  have hy2 : y ^ 2 = w ⬝ᵥ w := Real.sq_sqrt (dot_self_nonneg w)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hc : -(cn * x * y) ≤ a ⬝ᵥ (C *ᵥ w) := (abs_le.mp (hC a w)).1
  have hg : lam * y ^ 2 ≤ w ⬝ᵥ (Gm *ᵥ w) := by rw [hy2]; exact hG w
  have hm1 : min 1 lam ≤ 1 := min_le_left _ _
  have hm2 : min 1 lam ≤ lam := min_le_right _ _
  have hxy : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  rw [← hx2, ← hy2]
  nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg x), mul_le_mul_of_nonneg_right hm2 (sq_nonneg y),
    mul_le_mul_of_nonneg_left hxy hcn]

omit [DecidableEq κ] in
/-- The dot product of two vectors on a sum type splits. -/
lemma dot_elim (a X : Fin 3 → ℝ) (b Y : κ → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim X Y = a ⬝ᵥ X + b ⬝ᵥ Y := by
  simp [dotProduct, Fintype.sum_sum_type]

omit [DecidableEq κ] in
/-- The quadratic form of `G = [[I, C], [Cᵀ, G_mid]]`. -/
lemma block_form (Gm : Matrix κ κ ℝ) (C : Matrix (Fin 3) κ ℝ) (v : Fin 3 ⊕ κ → ℝ) :
    v ⬝ᵥ (Matrix.fromBlocks 1 C Cᵀ Gm *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (Gm *ᵥ (v ∘ Sum.inr)) +
        2 * ((v ∘ Sum.inl) ⬝ᵥ (C *ᵥ (v ∘ Sum.inr))) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
  conv_lhs => rw [hv]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dot_elim, Matrix.one_mulVec]
  set a := v ∘ Sum.inl with ha
  set b := v ∘ Sum.inr with hb
  have e1 : a ⬝ᵥ (a + C *ᵥ b) = a ⬝ᵥ a + a ⬝ᵥ (C *ᵥ b) := by
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have e2 : b ⬝ᵥ (Cᵀ *ᵥ a + Gm *ᵥ b) = b ⬝ᵥ (Cᵀ *ᵥ a) + b ⬝ᵥ (Gm *ᵥ b) := by
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have ht : b ⬝ᵥ (Cᵀ *ᵥ a) = a ⬝ᵥ (C *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, e2, ht]
  ring

/-- `λ_min`: the infimum of the Rayleigh quotient on unit vectors. -/
def lamMin {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) : ℝ :=
  sInf {r | ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (G *ᵥ v)}

/-- **Corollary A.24(ii).** If `λ ‖w‖² ≤ wᵀ G_mid w` for all `w` (as for `λ = λ_min(G_mid)`) and `|aᵀ C w| ≤ ‖C‖ ‖a‖ ‖w‖`, then
`λ_min(G) ≥ min(1, λ) − ‖C‖` for `G = [[I, C], [Cᵀ, G_mid]]`. -/
theorem cor_ii (Gm : Matrix κ κ ℝ) (C : Matrix (Fin 3) κ ℝ) {lam cn : ℝ} (hcn : 0 ≤ cn)
    (hG : ∀ w : κ → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Gm *ᵥ w))
    (hC : ∀ (a : Fin 3 → ℝ) (w : κ → ℝ), |a ⬝ᵥ (C *ᵥ w)| ≤ cn * Real.sqrt (a ⬝ᵥ a) * Real.sqrt (w ⬝ᵥ w)) :
    min 1 lam - cn ≤ lamMin (Matrix.fromBlocks 1 C Cᵀ Gm) := by
  have hne : ({r | ∃ v : Fin 3 ⊕ κ → ℝ, v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ (Matrix.fromBlocks 1 C Cᵀ Gm *ᵥ v)} : Set ℝ).Nonempty := by
    refine ⟨_, Pi.single (Sum.inl 0) 1, ?_, rfl⟩
    simp [dotProduct, Pi.single_apply]
  refine le_csInf hne fun r ⟨v, hv, hr⟩ => ?_
  rw [hr, block_form]
  have hsplit : (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) = 1 := by
    rw [← hv]
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  have := block_bound Gm C hcn hG hC (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [hsplit, mul_one] at this
  exact this

end PartII

end GateBounds

#print axioms GateBounds.cor_i
#print axioms GateBounds.cor_ii
#print axioms GateBounds.block_form
