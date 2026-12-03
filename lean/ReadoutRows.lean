/-
ReadoutRows.lean — the readout map R of Appendix A.10 in coordinates, its top rows, and the Parseval bound
(assembly of Theorem A.22, part 1; round 1, 30 Nov 2026; written by Claude, names checked against the Mathlib source of the build).

Paper. Collect the real and imaginary parts of the coefficients of a and b in p = (Re a, Im a, Re b, Im b) ∈ ℝ^{4E+4}; R sends
(δa, δb) to the coefficient vector c̃ = (Re c_0, Re c_1, Im c_1, …, Re c_E, Im c_E) (Definition A.1) of 4 Re(ā δa) on |w| = 1. The
top rows are Re c_E, Im c_E, the lower rows the others (Definition 5.1). Step 5 of Theorem A.22: the top coefficient is
c_E = 2(ā_0 δa_E + a_E conj δa_0), whose squared Frobenius norm is 8(|a_0|² + |a_E|²); on 𝒜(a, b) it equals the top coefficient
of −4 Re(b̄ δb), which gives 8(|b_0|² + |b_E|²).

Here:
  * `κ E = Fin 2 × Fin (E+1) × Fin 2` indexes the coordinates (polynomial a or b, index k, real or imaginary part); `toPair` reads
    (δa, δb) off a coordinate vector and `sum_sq_toPair` is ‖u‖² = Σ_k |δa_k|² + Σ_k |δb_k|²;
  * `ι E` indexes c̃ (pairs (k, re/im) without Im c_0); `top`, `low` are the top and lower rows;
  * `Rm p σ sel` is the matrix of u ↦ c̃ of σ Re(p̄ · sel(u)) times 2, i.e. `Rm a 2 fst` is R (c_k = 2·coeff_{E+k}(S_a δa), the
    w^k-coefficient of 4 Re(ā δa)); `Rm b (−2) snd` is the b-form;
  * `cval_top`: the w^{2E}-coefficient of S_a δ is ā_0 δ_E + a_E conj δ_0;
  * `top_norm`: the top rows of `Rm p (±2) sel` have squared norm ≤ 8(|p_0|² + |p_E|²) (Step 5; the paper's value is exact, ≤ is
    what the proof uses);
  * `rows_eq`: on 𝒜(a, b) the two forms agree;
  * `coeff_sum_le_one`: |a_0|² + |a_E|² + |b_0|² + |b_E|² ≤ 1 when |a|² + |b|² = 1 on the circle (Parseval; this replaces Π_max ≤ 1
    in part (ii) of the theorem, so that no circuit is needed).
-/
import Mathlib
import ExtremeOnto
import CircleTools

open Polynomial ExtremeOnto CircleTools Matrix

noncomputable section

namespace ReadoutRows

local notation "cj" => starRingEnd ℂ

variable {E : ℕ}

/-- Coefficient vectors. -/
abbrev V (E : ℕ) := Fin (E + 1) → ℂ

/-- Coordinates: (polynomial a or b, index k, real or imaginary part). -/
abbrev κ (E : ℕ) := Fin 2 × Fin (E + 1) × Fin 2

/-- `(δa, δb)` of a coordinate vector. -/
def toPair (E : ℕ) : (κ E → ℝ) →ₗ[ℝ] V E × V E where
  toFun u := (fun k => ⟨u (0, k, 0), u (0, k, 1)⟩, fun k => ⟨u (1, k, 0), u (1, k, 1)⟩)
  map_add' u w := Prod.ext (funext fun k => Complex.ext (by simp) (by simp))
    (funext fun k => Complex.ext (by simp) (by simp))
  map_smul' r u := Prod.ext (funext fun k => Complex.ext (by simp) (by simp))
    (funext fun k => Complex.ext (by simp) (by simp))

/-- The coordinate vector of `(δa, δb)`. -/
def coord (v : V E × V E) : κ E → ℝ := fun x =>
  if x.1 = 0 then (if x.2.2 = 0 then (v.1 x.2.1).re else (v.1 x.2.1).im)
  else (if x.2.2 = 0 then (v.2 x.2.1).re else (v.2 x.2.1).im)

lemma toPair_coord (v : V E × V E) : toPair E (coord v) = v :=
  Prod.ext (funext fun k => Complex.ext (by simp [toPair, coord]) (by simp [toPair, coord]))
    (funext fun k => Complex.ext (by simp [toPair, coord]) (by simp [toPair, coord]))

/-- `‖u‖² = Σ_k |δa_k|² + Σ_k |δb_k|²`. -/
lemma sum_sq_toPair (u : κ E → ℝ) :
    ∑ x, u x ^ 2 = ∑ k, Complex.normSq ((toPair E u).1 k) + ∑ k, Complex.normSq ((toPair E u).2 k) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, toPair, LinearMap.coe_mk, AddHom.coe_mk, Complex.normSq_mk, sq,
    Finset.sum_add_distrib]
  ring

lemma sum_sq_coord (v : V E × V E) :
    ∑ x, coord v x ^ 2 = ∑ k, Complex.normSq (v.1 k) + ∑ k, Complex.normSq (v.2 k) := by
  rw [sum_sq_toPair, toPair_coord]

lemma fst_le (u : κ E → ℝ) : ∑ k, Complex.normSq ((toPair E u).1 k) ≤ ∑ x, u x ^ 2 := by
  rw [sum_sq_toPair]
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg ((toPair E u).2 k))
  linarith

lemma snd_le (u : κ E → ℝ) : ∑ k, Complex.normSq ((toPair E u).2 k) ≤ ∑ x, u x ^ 2 := by
  rw [sum_sq_toPair]
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg ((toPair E u).1 k))
  linarith

/-! ## Rows -/

/-- Indices of `c̃`: `(k, 0)` is `Re c_k`, `(k, 1)` is `Im c_k`, without `Im c_0`. -/
abbrev ι (E : ℕ) := {p : Fin (E + 1) × Fin 2 // ¬(p.1 = 0 ∧ p.2 = 1)}

lemma last_ne_zero (hE : 0 < E) : (Fin.last E) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- The row `Re c_E`. -/
def rRe (E : ℕ) : ι E := ⟨(Fin.last E, 0), by simp⟩

/-- The row `Im c_E`. -/
def rIm (hE : 0 < E) : ι E := ⟨(Fin.last E, 1), fun h => last_ne_zero hE h.1⟩

/-- The top rows. -/
def top (hE : 0 < E) : Finset (ι E) := {rRe E, rIm hE}

/-- The lower rows. -/
def low (E : ℕ) : Finset (ι E) := Finset.univ.filter (fun r => r.1.1 ≠ Fin.last E)

lemma rRe_ne_rIm (hE : 0 < E) : rRe E ≠ rIm hE := by
  intro h
  have := congrArg (fun r : ι E => r.1.2) h
  simp [rRe, rIm] at this

/-- `c_k` of `S_p δ`: the `w^{E+k}`-coefficient. -/
def cval (p δ : V E) (k : ℕ) : ℂ := (Sa p δ).coeff (E + k)

/-- The row functional of `r` for `σ Re(p̄ · sel(u))`-type readouts. -/
def rowL (p : V E) (σ : ℝ) (sel : (V E × V E) →ₗ[ℝ] V E) (r : ι E) : (κ E → ℝ) →ₗ[ℝ] ℝ :=
  (if r.1.2 = 0 then Complex.reLm else Complex.imLm).comp
    (σ • (((lcoeff ℂ (E + r.1.1)).restrictScalars ℝ).comp ((Sa p).comp (sel.comp (toPair E)))))

/-- The readout as a linear map into `ℝ^ι`. -/
def Rlin (p : V E) (σ : ℝ) (sel : (V E × V E) →ₗ[ℝ] V E) : (κ E → ℝ) →ₗ[ℝ] (ι E → ℝ) := LinearMap.pi (rowL p σ sel)

/-- The readout matrix. -/
def Rm (p : V E) (σ : ℝ) (sel : (V E × V E) →ₗ[ℝ] V E) : Matrix (ι E) (κ E) ℝ := LinearMap.toMatrix' (Rlin p σ sel)

lemma Rm_mulVec (p : V E) (σ : ℝ) (sel : (V E × V E) →ₗ[ℝ] V E) (u : κ E → ℝ) (r : ι E) :
    (Rm p σ sel *ᵥ u) r =
      if r.1.2 = 0 then σ * (cval p (sel (toPair E u)) r.1.1).re else σ * (cval p (sel (toPair E u)) r.1.1).im := by
  rw [Rm, LinearMap.toMatrix'_mulVec]
  unfold Rlin rowL cval
  by_cases h : r.1.2 = 0 <;> simp [h]

lemma coeff_P_zero (δ : V E) : (P E δ).coeff 0 = δ 0 := by
  simp [P_apply]

/-- **The top coefficient:** `coeff_{2E}(S_p δ) = p̄_0 δ_E + p_E conj δ_0`. -/
lemma cval_top (p δ : V E) : cval p δ E = cj (p 0) * δ (Fin.last E) + p (Fin.last E) * cj (δ 0) := by
  unfold cval
  rw [Sa_apply, coeff_add, coeff_mul_add_eq_of_natDegree_le (natDegree_sharp_le (natDegree_P p)) (natDegree_P δ),
    coeff_mul_add_eq_of_natDegree_le (natDegree_P p) (natDegree_sharp_le (natDegree_P δ)), coeff_sharp, coeff_sharp,
    revAt_le le_rfl, Nat.sub_self, coeff_P_zero, coeff_P_zero, coeff_P_last, coeff_P_last]

/-! ## Step 5: the top rows -/

/-- A row with `(row · u)² ≤ B ‖u‖²` for all `u` has `‖row‖² ≤ B`. -/
lemma row_sq_le (row : κ E → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : κ E → ℝ, (∑ j, row j * u j) ^ 2 ≤ B * ∑ j, u j ^ 2) :
    ∑ j, row j ^ 2 ≤ B := by
  have h1 := h row
  have e : ∑ j, row j * row j = ∑ j, row j ^ 2 := Finset.sum_congr rfl (fun j _ => by ring)
  rw [e] at h1
  have hs : 0 ≤ ∑ j, row j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hB
  · nlinarith

/-- `|x y + z w|² ≤ (|x|² + |z|²)(|y|² + |w|²)`. -/
lemma normSq_two_le (x y z w : ℂ) :
    Complex.normSq (x * y + z * w) ≤ (Complex.normSq x + Complex.normSq z) * (Complex.normSq y + Complex.normSq w) := by
  have h1 : ‖x * y + z * w‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  have h2 : ‖x * y + z * w‖ ^ 2 ≤ (‖x‖ * ‖y‖ + ‖z‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖x‖ * ‖w‖ - ‖z‖ * ‖y‖)]

lemma two_le_sum (hE : 0 < E) (δ : V E) :
    Complex.normSq (δ (Fin.last E)) + Complex.normSq (δ 0) ≤ ∑ k, Complex.normSq (δ k) := by
  have hp := Finset.sum_pair (f := fun k => Complex.normSq (δ k)) (last_ne_zero hE)
  simp only at hp
  rw [← hp]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Complex.normSq_nonneg _)

/-- The bound for one top row. -/
lemma top_row_bound (hE : 0 < E) (p : V E) (σ : ℝ) (hσ : σ ^ 2 = 4) (sel : (V E × V E) →ₗ[ℝ] V E)
    (hsel : ∀ u : κ E → ℝ, ∑ k, Complex.normSq (sel (toPair E u) k) ≤ ∑ x, u x ^ 2) (r : ι E)
    (hr : r.1.1 = Fin.last E) :
    ∑ j, Rm p σ sel r j ^ 2 ≤ 4 * (Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) := by
  have hp0 : 0 ≤ Complex.normSq (p 0) + Complex.normSq (p (Fin.last E)) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  apply row_sq_le _ (by linarith)
  intro u
  have hrow : ∑ j, Rm p σ sel r j * u j = (Rm p σ sel *ᵥ u) r := by simp [mulVec, dotProduct]
  have hc : cval p (sel (toPair E u)) r.1.1 = cj (p 0) * sel (toPair E u) (Fin.last E) + p (Fin.last E) * cj (sel (toPair E u) 0) := by
    rw [hr, Fin.val_last, cval_top]
  have hn : Complex.normSq (cval p (sel (toPair E u)) r.1.1) ≤
      (Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) * ∑ x, u x ^ 2 := by
    rw [hc]
    calc Complex.normSq (cj (p 0) * sel (toPair E u) (Fin.last E) + p (Fin.last E) * cj (sel (toPair E u) 0))
        ≤ (Complex.normSq (cj (p 0)) + Complex.normSq (p (Fin.last E))) *
            (Complex.normSq (sel (toPair E u) (Fin.last E)) + Complex.normSq (cj (sel (toPair E u) 0))) := normSq_two_le _ _ _ _
      _ = (Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) *
            (Complex.normSq (sel (toPair E u) (Fin.last E)) + Complex.normSq (sel (toPair E u) 0)) := by rw [Complex.normSq_conj, Complex.normSq_conj]
      _ ≤ (Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) * ∑ x, u x ^ 2 :=
          mul_le_mul_of_nonneg_left ((two_le_sum hE (sel (toPair E u))).trans (hsel u)) hp0
  rw [hrow, Rm_mulVec]
  have hre := Complex.re_sq_le_normSq (cval p (sel (toPair E u)) r.1.1)
  have him := Complex.im_sq_le_normSq (cval p (sel (toPair E u)) r.1.1)
  have hu : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  split_ifs
  · calc (σ * (cval p (sel (toPair E u)) r.1.1).re) ^ 2 = σ ^ 2 * ((cval p (sel (toPair E u)) r.1.1).re * (cval p (sel (toPair E u)) r.1.1).re) := by ring
      _ ≤ 4 * ((Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) * ∑ x, u x ^ 2) := by
          rw [hσ]; exact mul_le_mul_of_nonneg_left (hre.trans hn) (by norm_num)
      _ = _ := by ring
  · calc (σ * (cval p (sel (toPair E u)) r.1.1).im) ^ 2 = σ ^ 2 * ((cval p (sel (toPair E u)) r.1.1).im * (cval p (sel (toPair E u)) r.1.1).im) := by ring
      _ ≤ 4 * ((Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) * ∑ x, u x ^ 2) := by
          rw [hσ]; exact mul_le_mul_of_nonneg_left (him.trans hn) (by norm_num)
      _ = _ := by ring

/-- **Step 5:** the top rows have squared Frobenius norm at most `8(|p_0|² + |p_E|²)`. -/
theorem top_norm (hE : 0 < E) (p : V E) (σ : ℝ) (hσ : σ ^ 2 = 4) (sel : (V E × V E) →ₗ[ℝ] V E)
    (hsel : ∀ u : κ E → ℝ, ∑ k, Complex.normSq (sel (toPair E u) k) ≤ ∑ x, u x ^ 2) :
    ∑ r ∈ top hE, ∑ j, Rm p σ sel r j ^ 2 ≤ 8 * (Complex.normSq (p 0) + Complex.normSq (p (Fin.last E))) := by
  rw [top, Finset.sum_pair (rRe_ne_rIm hE)]
  have h1 := top_row_bound hE p σ hσ sel hsel (rRe E) rfl
  have h2 := top_row_bound hE p σ hσ sel hsel (rIm hE) rfl
  linarith

lemma hsel_fst (u : κ E → ℝ) :
    ∑ k, Complex.normSq ((LinearMap.fst ℝ (V E) (V E)) (toPair E u) k) ≤ ∑ x, u x ^ 2 := fst_le u

lemma hsel_snd (u : κ E → ℝ) :
    ∑ k, Complex.normSq ((LinearMap.snd ℝ (V E) (V E)) (toPair E u) k) ≤ ∑ x, u x ^ 2 := snd_le u

/-- **On 𝒜(a, b) the a-form and the b-form of R agree.** -/
lemma rows_eq (a b : V E) (u : κ E → ℝ) (hu : toPair E u ∈ allowed a b) :
    Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ u = Rm b (-2) (LinearMap.snd ℝ (V E) (V E)) *ᵥ u := by
  have h0 : Sa a (toPair E u).1 + Sa b (toPair E u).2 = 0 := hu
  have hc : ∀ k, cval a (toPair E u).1 k = -cval b (toPair E u).2 k := fun k => by
    unfold cval
    have h := congrArg (fun q : ℂ[X] => q.coeff (E + k)) h0
    simp only [coeff_add, coeff_zero] at h
    linear_combination h
  funext r
  rw [Rm_mulVec, Rm_mulVec]
  simp only [LinearMap.fst_apply, LinearMap.snd_apply, hc]
  split_ifs <;> simp [Complex.neg_re, Complex.neg_im]

/-! ## Parseval: the four extreme coefficients -/

/-- **`|a_0|² + |a_E|² + |b_0|² + |b_E|² ≤ 1`** when `|a|² + |b|² = 1` on the unit circle. -/
theorem coeff_sum_le_one (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1) :
    Complex.normSq (a 0) + Complex.normSq (a (Fin.last E)) + Complex.normSq (b 0) + Complex.normSq (b (Fin.last E)) ≤ 1 := by
  have ca : Continuous (fun z => Complex.normSq ((P E a).eval z)) :=
    Complex.continuous_normSq.comp (Polynomial.continuous _)
  have cb : Continuous (fun z => Complex.normSq ((P E b).eval z)) :=
    Complex.continuous_normSq.comp (Polynomial.continuous _)
  have hsum : Real.circleAverage (fun z => Complex.normSq ((P E a).eval z)) 0 1 +
      Real.circleAverage (fun z => Complex.normSq ((P E b).eval z)) 0 1 = 1 := by
    rw [← Real.circleAverage_fun_add ca.continuousOn.circleIntegrable' cb.continuousOn.circleIntegrable']
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (1 : ℝ)) (fun z hz => hunit z (norm_of_mem hz)),
      Real.circleAverage_const]
  rw [parseval_P, parseval_P] at hsum
  have ha := two_le_sum hE a
  have hb := two_le_sum hE b
  linarith

end ReadoutRows

#print axioms ReadoutRows.cval_top
#print axioms ReadoutRows.top_norm
#print axioms ReadoutRows.rows_eq
#print axioms ReadoutRows.coeff_sum_le_one
