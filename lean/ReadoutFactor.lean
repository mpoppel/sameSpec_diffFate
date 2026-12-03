/-
ReadoutFactor.lean — Proposition A.21(ii) of the paper (readout factorisation: the two-sided bound) and the independence of
the readout privacy from the choice of orthonormal basis (round 2, 30 Nov 2026; written by Claude).

Paper (Appendix A.10). Write D = Q G, with the columns of Q an orthonormal basis of range D and G = QᵀD of full row rank r, whose
singular values are the non-zero singular values σ_1 ≥ … ≥ σ_r > 0 of D. With J = R D,

  (ii)   κ_D ρ_R ≤ ρ ≤ ρ_R / κ_D,    κ_D = σ_r(D)/σ_1(D),  ρ = ρ(J),  ρ_R = ρ(RQ),

and ρ_R does not depend on the choice of Q.

Here:
  * `priv top low A` is the private fraction of Definition 5.1 for any matrix `A` whose rows are split into the top rows `top`
    and the lower rows `low`, written as in `RigidPrivate.pf`: ‖P⊥ t‖² is the least-squares residual of the row t against the
    lower rows (`privSq`), and ρ = (Σ_top ‖P⊥ t‖²)^{1/2} / (Σ_top ‖t‖²)^{1/2}. For the circuit, `priv (topF L) (lowF L) (gateJ L 1 W)`
    is `RigidPrivate.pf L W` by definition (`pf_eq_priv`).
  * `priv_mul_bounds`: the bound for `M * G` whenever `s ‖u‖ ≤ ‖Gᵀ u‖ ≤ S ‖u‖` for all `u` (the proof of (ii) in the paper).
  * `sigma_bounds`: σ_min(G) and σ_max(G) of `PhaseLocking` (extremes of ‖Gᵀ y‖ over unit `y`) satisfy that hypothesis.
  * `readout_bounds`: **Proposition A.21(ii)**, with J = R (Q G), ρ_R = ρ(RQ) and κ_D = σ_min(G)/σ_max(G). That these are
    σ_r(D) and σ_1(D) is the statement that G = QᵀD carries the non-zero singular values of D when Q is an isometry; it is not
    part of this file (stated in the paper's proof).
  * `priv_orth`, `readout_basis`: ρ(M O) = ρ(M) for orthogonal O, so ρ_R = ρ(RQ) does not depend on the choice of Q.
-/
import Mathlib
import PhaseLocking
import RigidPrivate

open Finset Matrix

noncomputable section

namespace ReadoutFactor

section Generic

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable (top low : Finset ι)

/-- Residual of row `r` of `A` against the combination `c` of the lower rows. -/
def resid (A : Matrix ι κ ℝ) (r : ι) (c : ι → ℝ) : ℝ :=
  ∑ j, (A r j - ∑ l ∈ low, c l * A l j) ^ 2

/-- `‖P⊥ A_r‖²`: the squared distance of row `r` from the span of the lower rows. -/
def privSq (A : Matrix ι κ ℝ) (r : ι) : ℝ := ⨅ c : ι → ℝ, resid low A r c

/-- **Definition 5.1** for a matrix with top rows `top` and lower rows `low`: `ρ = ‖P⊥ A_topᵀ‖_F / ‖A_top‖_F`. -/
def priv (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ r ∈ top, privSq low A r) / Real.sqrt (∑ r ∈ top, ∑ j, A r j ^ 2)

omit [Fintype ι] in
lemma resid_nonneg (A : Matrix ι κ ℝ) (r : ι) (c : ι → ℝ) : 0 ≤ resid low A r c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
lemma resid_bdd (A : Matrix ι κ ℝ) (r : ι) : BddBelow (Set.range (resid low A r)) :=
  ⟨0, fun _ ⟨c, hc⟩ => hc ▸ resid_nonneg low A r c⟩

omit [Fintype ι] in
lemma privSq_le (A : Matrix ι κ ℝ) (r : ι) (c : ι → ℝ) : privSq low A r ≤ resid low A r c :=
  ciInf_le (resid_bdd low A r) c

omit [Fintype ι] in
lemma privSq_nonneg (A : Matrix ι κ ℝ) (r : ι) : 0 ≤ privSq low A r :=
  le_ciInf fun c => resid_nonneg low A r c

/-- The residual vector `M_r − Σ_{l ∈ low} c_l M_l`. -/
def rvec (M : Matrix ι ν ℝ) (r : ι) (c : ι → ℝ) : ν → ℝ := fun i => M r i - ∑ l ∈ low, c l * M l i

lemma sumsq_eq_eNorm_sq (v : ν → ℝ) : ∑ i, v i ^ 2 = eNorm v ^ 2 := by
  unfold eNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))]

omit [Fintype ι] in
lemma resid_eq (M : Matrix ι ν ℝ) (r : ι) (c : ι → ℝ) : resid low M r c = eNorm (rvec low M r c) ^ 2 := by
  rw [← sumsq_eq_eNorm_sq]
  rfl

omit [Fintype ι] in
/-- The residual of a row of `M * G` is `‖Gᵀ u‖²` for the residual vector `u` of `M`. -/
lemma resid_mul (M : Matrix ι ν ℝ) (G : Matrix ν κ ℝ) (r : ι) (c : ι → ℝ) :
    resid low (M * G) r c = eNorm (Gᵀ *ᵥ rvec low M r c) ^ 2 := by
  rw [← sumsq_eq_eNorm_sq]
  unfold resid
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hR : (Gᵀ *ᵥ rvec low M r c) j = ∑ i, G i j * rvec low M r c i := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hR]
  simp only [Matrix.mul_apply, rvec, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

omit [Fintype ι] in
/-- Rows of `M * G`: `‖(M G)_r‖² = ‖Gᵀ M_r‖²`. -/
lemma rowsq_mul (M : Matrix ι ν ℝ) (G : Matrix ν κ ℝ) (r : ι) :
    ∑ j, (M * G) r j ^ 2 = eNorm (Gᵀ *ᵥ (fun i => M r i)) ^ 2 := by
  have h := resid_mul (∅ : Finset ι) M G r 0
  have hv : rvec (∅ : Finset ι) M r 0 = fun i => M r i := by
    funext i
    simp [rvec]
  rw [hv] at h
  simp only [resid, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at h
  exact h

omit [Fintype ι] in
lemma rowsq_eq (M : Matrix ι ν ℝ) (r : ι) : ∑ i, M r i ^ 2 = eNorm (fun i => M r i) ^ 2 :=
  sumsq_eq_eNorm_sq (fun i => M r i)

/-- Squared form of the hypothesis `s ‖u‖ ≤ ‖Gᵀ u‖ ≤ S ‖u‖`. -/
lemma sq_bounds {G : Matrix ν κ ℝ} {s S : ℝ} (hs : 0 ≤ s)
    (hG : ∀ u : ν → ℝ, s * eNorm u ≤ eNorm (Gᵀ *ᵥ u) ∧ eNorm (Gᵀ *ᵥ u) ≤ S * eNorm u) (u : ν → ℝ) :
    s ^ 2 * eNorm u ^ 2 ≤ eNorm (Gᵀ *ᵥ u) ^ 2 ∧ eNorm (Gᵀ *ᵥ u) ^ 2 ≤ S ^ 2 * eNorm u ^ 2 := by
  obtain ⟨h1, h2⟩ := hG u
  have hu := eNorm_nonneg u
  have hg := eNorm_nonneg (Gᵀ *ᵥ u)
  have ha : 0 ≤ s * eNorm u := mul_nonneg hs hu
  have hb : 0 ≤ S * eNorm u := hg.trans h2
  constructor
  · nlinarith [mul_le_mul h1 h1 ha hg]
  · nlinarith [mul_le_mul h2 h2 hg hb]

omit [Fintype ι] in
lemma privSq_mul_bounds (M : Matrix ι ν ℝ) (G : Matrix ν κ ℝ) {s S : ℝ} (hs : 0 ≤ s) (hS : 0 < S)
    (hG : ∀ u : ν → ℝ, s * eNorm u ≤ eNorm (Gᵀ *ᵥ u) ∧ eNorm (Gᵀ *ᵥ u) ≤ S * eNorm u) (r : ι) :
    s ^ 2 * privSq low M r ≤ privSq low (M * G) r ∧ privSq low (M * G) r ≤ S ^ 2 * privSq low M r := by
  constructor
  · show s ^ 2 * privSq low M r ≤ ⨅ c : ι → ℝ, resid low (M * G) r c
    refine le_ciInf fun c => ?_
    calc s ^ 2 * privSq low M r ≤ s ^ 2 * resid low M r c :=
          mul_le_mul_of_nonneg_left (privSq_le low M r c) (sq_nonneg s)
      _ = s ^ 2 * eNorm (rvec low M r c) ^ 2 := by rw [resid_eq]
      _ ≤ eNorm (Gᵀ *ᵥ rvec low M r c) ^ 2 := (sq_bounds hs hG _).1
      _ = resid low (M * G) r c := (resid_mul low M G r c).symm
  · have hS2 : 0 < S ^ 2 := by positivity
    have key : privSq low (M * G) r / S ^ 2 ≤ privSq low M r := by
      show privSq low (M * G) r / S ^ 2 ≤ ⨅ c : ι → ℝ, resid low M r c
      refine le_ciInf fun c => ?_
      rw [div_le_iff₀ hS2]
      calc privSq low (M * G) r ≤ resid low (M * G) r c := privSq_le low (M * G) r c
        _ = eNorm (Gᵀ *ᵥ rvec low M r c) ^ 2 := resid_mul low M G r c
        _ ≤ S ^ 2 * eNorm (rvec low M r c) ^ 2 := (sq_bounds hs hG _).2
        _ = resid low M r c * S ^ 2 := by rw [resid_eq]; ring
    rw [div_le_iff₀ hS2] at key
    linarith

/-- Square roots of the sandwich `s² X ≤ X' ≤ S² X`. -/
lemma sqrt_bounds {X X' s S : ℝ} (hs : 0 ≤ s) (hS : 0 ≤ S) (h1 : s ^ 2 * X ≤ X') (h2 : X' ≤ S ^ 2 * X) :
    s * Real.sqrt X ≤ Real.sqrt X' ∧ Real.sqrt X' ≤ S * Real.sqrt X := by
  constructor
  · calc s * Real.sqrt X = Real.sqrt (s ^ 2 * X) := by
          rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
      _ ≤ Real.sqrt X' := Real.sqrt_le_sqrt h1
  · calc Real.sqrt X' ≤ Real.sqrt (S ^ 2 * X) := Real.sqrt_le_sqrt h2
      _ = S * Real.sqrt X := by rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS]

/-- **The bound of Proposition A.21(ii)** for `M * G` under `s ‖u‖ ≤ ‖Gᵀ u‖ ≤ S ‖u‖`. -/
theorem priv_mul_bounds (M : Matrix ι ν ℝ) (G : Matrix ν κ ℝ) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hG : ∀ u : ν → ℝ, s * eNorm u ≤ eNorm (Gᵀ *ᵥ u) ∧ eNorm (Gᵀ *ᵥ u) ≤ S * eNorm u)
    (htop : 0 < ∑ r ∈ top, ∑ i, M r i ^ 2) :
    (s / S) * priv top low M ≤ priv top low (M * G) ∧ priv top low (M * G) ≤ priv top low M / (s / S) := by
  have hS : 0 < S := lt_of_lt_of_le hs hsS
  -- numerators
  set A := ∑ r ∈ top, privSq low M r with hA
  set A' := ∑ r ∈ top, privSq low (M * G) r with hA'
  have hA1 : s ^ 2 * A ≤ A' := by
    rw [hA, hA', Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (privSq_mul_bounds low M G hs.le hS hG r).1
  have hA2 : A' ≤ S ^ 2 * A := by
    rw [hA, hA', Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (privSq_mul_bounds low M G hs.le hS hG r).2
  -- denominators
  set B := ∑ r ∈ top, ∑ i, M r i ^ 2 with hB
  set B' := ∑ r ∈ top, ∑ j, (M * G) r j ^ 2 with hB'
  have hB1 : s ^ 2 * B ≤ B' := by
    rw [hB, hB', Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [rowsq_eq M r, rowsq_mul M G r]
    exact (sq_bounds hs.le hG _).1
  have hB2 : B' ≤ S ^ 2 * B := by
    rw [hB, hB', Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [rowsq_eq M r, rowsq_mul M G r]
    exact (sq_bounds hs.le hG _).2
  obtain ⟨ha1, ha2⟩ := sqrt_bounds hs.le hS.le hA1 hA2
  obtain ⟨hb1, hb2⟩ := sqrt_bounds hs.le hS.le hB1 hB2
  have hb : 0 < Real.sqrt B := Real.sqrt_pos.mpr htop
  have hb' : 0 < Real.sqrt B' := lt_of_lt_of_le (mul_pos hs hb) hb1
  have ha : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hsne : s ≠ 0 := hs.ne'
  have hSne : S ≠ 0 := hS.ne'
  have hbne : Real.sqrt B ≠ 0 := hb.ne'
  unfold priv
  rw [← hA, ← hA', ← hB, ← hB']
  constructor
  · rw [le_div_iff₀ hb']
    calc s / S * (Real.sqrt A / Real.sqrt B) * Real.sqrt B'
        ≤ s / S * (Real.sqrt A / Real.sqrt B) * (S * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = s * Real.sqrt A := by field_simp
      _ ≤ Real.sqrt A' := ha1
  · rw [div_le_iff₀ hb']
    calc Real.sqrt A' ≤ S * Real.sqrt A := ha2
      _ = Real.sqrt A / Real.sqrt B / (s / S) * (s * Real.sqrt B) := by field_simp
      _ ≤ Real.sqrt A / Real.sqrt B / (s / S) * Real.sqrt B' :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)

/-! ## Independence of the orthonormal basis -/

lemma eNorm_orth' [DecidableEq ν] (O : Matrix ν ν ℝ) (hO : O * Oᵀ = 1) (u : ν → ℝ) :
    eNorm (Oᵀ *ᵥ u) = eNorm u := by
  unfold eNorm
  congr 1
  have h1 : ∀ v : ν → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp [dotProduct, sq]
  rw [h1, h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

/-- `ρ(M O) = ρ(M)` for orthogonal `O`; with `M = R Q` this is the independence of `ρ_R` from the choice of `Q`. -/
theorem priv_orth [DecidableEq ν] (M : Matrix ι ν ℝ) (O : Matrix ν ν ℝ) (hO : O * Oᵀ = 1) :
    priv top low (M * O) = priv top low M := by
  have hG : ∀ u : ν → ℝ, 1 * eNorm u ≤ eNorm (Oᵀ *ᵥ u) ∧ eNorm (Oᵀ *ᵥ u) ≤ 1 * eNorm u := fun u => by
    rw [eNorm_orth' O hO u, one_mul]; exact ⟨le_rfl, le_rfl⟩
  have hB0 : 0 ≤ ∑ r ∈ top, ∑ i, M r i ^ 2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hB0.eq_or_lt with h | h
  · -- no top rows: both fractions are `x / 0 = 0`
    have hB' : ∑ r ∈ top, ∑ j, (M * O) r j ^ 2 = 0 := by
      have hrow : ∀ r, ∑ j, (M * O) r j ^ 2 = ∑ i, M r i ^ 2 := fun r => by
        rw [rowsq_mul M O r, rowsq_eq M r, eNorm_orth' O hO]
      simp only [hrow]
      exact h.symm
    unfold priv
    rw [hB', ← h]
    simp
  · have hb := priv_mul_bounds top low M O one_pos le_rfl hG h
    simp only [div_one, one_mul] at hb
    exact le_antisymm hb.2 hb.1

end Generic

/-! ## Singular values -/

/-- `σ_min(G) ‖u‖ ≤ ‖Gᵀ u‖ ≤ σ_max(G) ‖u‖`, with `σ_min`, `σ_max` as defined in `PhaseLocking`. -/
theorem sigma_bounds {m : ℕ} {κ : Type*} [Fintype κ] (G : Matrix (Fin m) κ ℝ) (u : Fin m → ℝ) :
    sigmaMin G * eNorm u ≤ eNorm (Gᵀ *ᵥ u) ∧ eNorm (Gᵀ *ᵥ u) ≤ sigmaMax G * eNorm u := by
  by_cases hu : eNorm u = 0
  · have h0 : u = 0 := eNorm_eq_zero u hu
    subst h0
    simp [eNorm]
  · have hpos : 0 < eNorm u := lt_of_le_of_ne (eNorm_nonneg u) (Ne.symm hu)
    set y : Fin m → ℝ := (eNorm u)⁻¹ • u with hy
    have hy1 : eNorm y = 1 := by
      rw [hy, eNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hGy : eNorm (Gᵀ *ᵥ y) = (eNorm u)⁻¹ * eNorm (Gᵀ *ᵥ u) := by
      rw [hy, Matrix.mulVec_smul, eNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
    have hmem : eNorm (Gᵀ *ᵥ y) ∈ {t | ∃ y : Fin m → ℝ, eNorm y = 1 ∧ t = eNorm (Gᵀ *ᵥ y)} := ⟨y, hy1, rfl⟩
    have h1 : sigmaMin G ≤ eNorm (Gᵀ *ᵥ y) := csInf_le (singSet_bddBelow G) hmem
    have h2 : eNorm (Gᵀ *ᵥ y) ≤ sigmaMax G := le_csSup (singSet_bddAbove G) hmem
    rw [hGy] at h1 h2
    have hune : eNorm u ≠ 0 := hu
    have e1 : (eNorm u)⁻¹ * eNorm (Gᵀ *ᵥ u) * eNorm u = eNorm (Gᵀ *ᵥ u) := by
      rw [mul_comm (eNorm u)⁻¹, mul_assoc, inv_mul_cancel₀ hune, mul_one]
    constructor
    · calc sigmaMin G * eNorm u ≤ (eNorm u)⁻¹ * eNorm (Gᵀ *ᵥ u) * eNorm u :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = eNorm (Gᵀ *ᵥ u) := e1
    · calc eNorm (Gᵀ *ᵥ u) = (eNorm u)⁻¹ * eNorm (Gᵀ *ᵥ u) * eNorm u := e1.symm
        _ ≤ sigmaMax G * eNorm u := mul_le_mul_of_nonneg_right h2 hpos.le

theorem sigmaMin_le_sigmaMax {m : ℕ} {κ : Type*} [Fintype κ] (G : Matrix (Fin (m + 1)) κ ℝ) :
    sigmaMin G ≤ sigmaMax G := by
  obtain ⟨t, ht⟩ := singSet_nonempty G
  exact (csInf_le (singSet_bddBelow G) ht).trans (le_csSup (singSet_bddAbove G) ht)

/-! ## Proposition A.21(ii) -/

section Readout

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable (top low : Finset ι)

/-- **Proposition A.21(ii).** Let `D = Q G` with `G` of full row rank (`σ_min(G) > 0`), `J = R D`, `κ_D = σ_min(G)/σ_max(G)`
and `ρ_R = ρ(RQ)`. If the top rows of `RQ` are not both zero, then `κ_D ρ_R ≤ ρ(J) ≤ ρ_R / κ_D`. -/
theorem readout_bounds {m : ℕ} (R : Matrix ι ν ℝ) (Q : Matrix ν (Fin (m + 1)) ℝ) (G : Matrix (Fin (m + 1)) κ ℝ)
    (hmin : 0 < sigmaMin G) (htop : 0 < ∑ r ∈ top, ∑ i, (R * Q) r i ^ 2) :
    (sigmaMin G / sigmaMax G) * priv top low (R * Q) ≤ priv top low (R * (Q * G)) ∧
      priv top low (R * (Q * G)) ≤ priv top low (R * Q) / (sigmaMin G / sigmaMax G) := by
  rw [← Matrix.mul_assoc]
  exact priv_mul_bounds top low (R * Q) G hmin (sigmaMin_le_sigmaMax G) (sigma_bounds G) htop

/-- **Proposition A.21, `ρ_R` independent of `Q`.** Replacing `Q` by `Q O` with `O` orthogonal leaves `ρ(RQ)` unchanged. -/
theorem readout_basis {m : ℕ} (R : Matrix ι ν ℝ) (Q : Matrix ν (Fin m) ℝ) (O : Matrix (Fin m) (Fin m) ℝ) (hO : O * Oᵀ = 1) :
    priv top low (R * (Q * O)) = priv top low (R * Q) := by
  rw [← Matrix.mul_assoc]
  exact priv_orth top low (R * Q) O hO

end Readout

/-! ## The circuit's private fraction is an instance -/

/-- `RigidPrivate.pf` (Definition 5.1 for the circuit) is `priv` with the circuit's top and lower rows. -/
theorem pf_eq_priv (L : ℕ) (W : Gates L 1 (Fin 2)) :
    RigidPrivate.pf L W = priv (RigidPrivate.topF L) (RigidPrivate.lowF L) (gateJ L 1 W) := rfl

end ReadoutFactor

#print axioms ReadoutFactor.readout_bounds
#print axioms ReadoutFactor.readout_basis
#print axioms ReadoutFactor.pf_eq_priv
