/-
RigidCov.lean — Lemma A.11 (covariance) for the paper's circuit (round 1, 20 Nov 2026; written by Claude).

Paper: "For g ∈ G, J(g·W) = J(W) O_g with O_g = blockdiag(O_0, …, O_E), O_l ∈ SO(3). Hence JJ^⊤, the singular values of J and ρ are
G-invariant."  Here, for the gauge rotation `gauge L s W` (gate l ↦ B_{l+1} W_l C_l):
  * `Rg s l`       the 3×3 block: the rotation Ad_{C_l} of the Pauli coordinates (about Z for l = 0, about X otherwise);
  * `Rg_orth`      R Rᵀ = 1 and det R = 1 (R ∈ SO(3));
  * `cov`          **J(g·W)_{r,(l,k)} = Σ_m J(W)_{r,(l,m)} R_l(m,k)**, i.e. J(g·W) = J(W) blockdiag(R_l);
  * `cov_gram`     **J(g·W) J(g·W)ᵀ = J(W) J(W)ᵀ** (so the singular values of J, and every quantity defined from the Gram matrix of the
                   rows is G-invariant; ρ is not covered by this file).
-/
import Mathlib
import PhaseLocking
import RigidSmooth
import RigidGauge
import RigidOrbit

open Matrix RigidGauge RigidOrbit RigidSmooth

noncomputable section

namespace RigidCov

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The rotations of the Pauli coordinates -/

/-- `Ad_{e^{iaX}}` on (X, Y, Z) coordinates (column k = image of σ_k). -/
def OX (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.cos a ^ 2 - Real.sin a ^ 2, 2 * Real.cos a * Real.sin a;
     0, -(2 * Real.cos a * Real.sin a), Real.cos a ^ 2 - Real.sin a ^ 2]

/-- `Ad_{e^{iaZ}}`. -/
def OZ (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos a ^ 2 - Real.sin a ^ 2, 2 * Real.cos a * Real.sin a, 0;
     -(2 * Real.cos a * Real.sin a), Real.cos a ^ 2 - Real.sin a ^ 2, 0;
     0, 0, 1]

lemma Ad_eX (a : ℝ) (k : Fin 3) :
    eX a * pauli k * eX (-a) = ∑ m, ((OX a m k : ℝ) : ℂ) • pauli m := by
  have h := Real.cos_sq_add_sin_sq a
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [eX, OX, pauli, pauli1, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sum_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow] <;>
    first | ring1 | linear_combination h

lemma Ad_eZ (a : ℝ) (k : Fin 3) :
    eZ a * pauli k * eZ (-a) = ∑ m, ((OZ a m k : ℝ) : ℂ) • pauli m := by
  have h := Real.cos_sq_add_sin_sq a
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [eZ, ez, ezb, OZ, pauli, pauli1, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sum_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_pow] <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma star_eX (a : ℝ) : star (eX a) = eX (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eX, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma star_eZ (a : ℝ) : star (eZ a) = eZ (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eZ, ez, ezb, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma OX_orth (a : ℝ) : OX a * (OX a)ᵀ = 1 ∧ (OX a).det = 1 := by
  have h := Real.cos_sq_add_sin_sq a
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OX, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination h | linear_combination -h |
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * h
  · rw [Matrix.det_fin_three]
    simp [OX]
    first | ring1 | linear_combination h | linear_combination -h |
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * h

lemma OZ_orth (a : ℝ) : OZ a * (OZ a)ᵀ = 1 ∧ (OZ a).det = 1 := by
  have h := Real.cos_sq_add_sin_sq a
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination h | linear_combination -h |
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * h
  · rw [Matrix.det_fin_three]
    simp [OZ]
    first | ring1 | linear_combination h | linear_combination -h |
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * h

variable (L : ℕ)

/-- The right factor of gate `l`. -/
def Cg (s : Fin (L + 2) → ℝ) (l : ℕ) : M2 := if l = 0 then eZ (sN L s 0) else Binvg L s l

/-- **The block of gate `l`.** -/
def Rg (s : Fin (L + 2) → ℝ) (l : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := if l = 0 then OZ (sN L s 0) else OX (-sN L s l)

lemma Rg_orth (s : Fin (L + 2) → ℝ) (l : ℕ) : Rg L s l * (Rg L s l)ᵀ = 1 ∧ (Rg L s l).det = 1 := by
  unfold Rg; split_ifs
  · exact OZ_orth _
  · exact OX_orth _

lemma Ad_Cg (s : Fin (L + 2) → ℝ) (l : ℕ) (k : Fin 3) :
    Cg L s l * pauli k * star (Cg L s l) = ∑ m, ((Rg L s l m k : ℝ) : ℂ) • pauli m := by
  unfold Cg Rg Binvg; split_ifs
  · rw [star_eZ]; exact Ad_eZ _ k
  · rw [star_eX]; exact Ad_eX _ k

lemma Cg_mem (s : Fin (L + 2) → ℝ) (l : ℕ) : Cg L s l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold Cg Binvg; split_ifs
  · exact eZ_mem _
  · exact eX_mem _

lemma gauge_eq (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (i : Fin (L + 1) × Fin 1) :
    RigidGauge.gauge L s W i = Bg L s (i.1.val + 1) * W i * Cg L s i.1.val := rfl

/-! ## Covariance -/

/-- Moving a gate of the rotated circuit is moving a gate of the original circuit. -/
lemma perturb_gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (i : Fin (L + 1) × Fin 1) (M : M2)
    (hC : star (Cg L s i.1.val) * Cg L s i.1.val = 1) :
    perturb (RigidGauge.gauge L s W) i (RigidGauge.gauge L s W i * M) =
      RigidGauge.gauge L s (perturb W i (W i * (Cg L s i.1.val * M * star (Cg L s i.1.val)))) := by
  funext i'
  by_cases h : i' = i
  · rw [h]
    simp only [perturb, Function.update_self, gauge_eq]
    simp only [Matrix.mul_assoc]
    rw [hC, Matrix.mul_one]
  · simp only [perturb, Function.update_of_ne h, gauge_eq]

/-- **Lemma A.11 (covariance), column form.** -/
theorem cov (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) (i : Fin (L + 1) × Fin 1) (k : Fin 3) :
    gateJ L 1 (RigidGauge.gauge L s W) r (i.1, i.2, k) = ∑ m, gateJ L 1 W r (i.1, i.2, m) * Rg L s i.1.val m k := by
  set C := Cg L s i.1.val with hCdef
  have hCm := Cg_mem L s i.1.val
  have hC : star C * C = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hCm).1
  have hC' : C * star C = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hCm).1
  -- the curve of the original gate
  let c : ℝ → M2 := fun t => W i * (C * lieCurve 1 (pauli k) t * star C)
  have hc0 : c 0 = W i := by
    simp only [c, lieCurve_zero, Matrix.mul_one, hC']
  have hlc := lieCurve_hasDerivAt (1 : M2) (pauli k)
  have h1 := fun a b => mat_mul_deriv (A := fun _ : ℝ => C) (B := fun t => lieCurve 1 (pauli k) t)
    (A' := 0) rfl (lieCurve_zero _ _) (fun _ _ => hasDerivAt_const _ _) hlc a b
  have h2 := fun a b => mat_mul_deriv (A := fun t : ℝ => C * lieCurve 1 (pauli k) t) (B := fun _ : ℝ => star C)
    (B' := 0) (A0 := C) (by simp [lieCurve_zero]) rfl h1 (fun _ _ => hasDerivAt_const _ _) a b
  have h3 := fun a b => mat_mul_deriv (A := fun _ : ℝ => W i) (B := fun t : ℝ => C * lieCurve 1 (pauli k) t * star C)
    (A' := 0) (B0 := C * star C) rfl (by simp [lieCurve_zero]) (fun _ _ => hasDerivAt_const _ _) h2 a b
  set D : M2 := W i * (C * (Complex.I • pauli k) * star C) with hD
  have hc : ∀ a b, HasDerivAt (fun t => c t a b) (D a b) 0 := by
    intro a b
    have h := h3 a b
    convert h using 1
    simp [hD, Matrix.mul_assoc]
  have hcurve := curve_deriv L W i c hc0 D hc
  -- the column of J(g·W) is the velocity of this curve
  have hJ : HasDerivAt (fun t => gateCoeffVec L 1 (perturb (RigidGauge.gauge L s W) i
      (lieCurve (RigidGauge.gauge L s W i) (pauli k) t)) r) (gateJ L 1 (RigidGauge.gauge L s W) r (i.1, i.2, k)) 0 :=
    gateCoeffVec_hasDerivAt L 1 _ (i.1, i.2, k) r
  have heq : (fun t => gateCoeffVec L 1 (perturb (RigidGauge.gauge L s W) i
      (lieCurve (RigidGauge.gauge L s W i) (pauli k) t)) r) = fun t => gateCoeffVec L 1 (perturb W i (c t)) r := by
    funext t
    have e : lieCurve (RigidGauge.gauge L s W i) (pauli k) t =
        RigidGauge.gauge L s W i * lieCurve 1 (pauli k) t := by
      simp [lieCurve]
    rw [e, perturb_gauge L s W i _ hC, gauge_coeff]
  rw [heq] at hJ
  have hr := (hasDerivAt_pi.mp hcurve) r
  rw [hJ.unique hr]
  -- expand the direction in the Pauli basis
  have hD' : (fun a b => D a b) = ∑ m, ((Rg L s i.1.val m k : ℝ)) •
      (fun a b => (W i * (Complex.I • pauli m)) a b : Fin 2 → Fin 2 → ℂ) := by
    have hAd : C * (Complex.I • pauli k) * star C = Complex.I • ∑ m, ((Rg L s i.1.val m k : ℝ) : ℂ) • pauli m := by
      rw [← Ad_Cg L s i.1.val k, Matrix.mul_smul, Matrix.smul_mul]
    funext a b
    rw [hD, hAd]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hupd : Function.update (0 : GV L) i (fun a b => D a b) =
      ∑ m, (Rg L s i.1.val m k : ℝ) • Function.update (0 : GV L) i (fun a b => (W i * (Complex.I • pauli m)) a b) := by
    rw [hD']
    funext i'
    by_cases h : i' = i
    · rw [h]; simp [Finset.sum_apply]
    · simp [Function.update_of_ne h, Finset.sum_apply]
  rw [hupd, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcol := gateJ_col L W (i.1, i.2, m)
  have hcr := congrFun hcol r
  simp only [Prod.mk.eta] at hcr
  rw [mul_comm, hcr]

/-- **Lemma A.11, Gram form: `J(g·W) J(g·W)ᵀ = J(W) J(W)ᵀ`.** -/
theorem cov_gram (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) :
    gateJ L 1 (RigidGauge.gauge L s W) * (gateJ L 1 (RigidGauge.gauge L s W))ᵀ = gateJ L 1 W * (gateJ L 1 W)ᵀ := by
  ext r r'
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hR := (Rg_orth L s l.val).1
  have e : ∀ m m' : Fin 3, ∑ k, Rg L s l.val m k * Rg L s l.val m' k = if m = m' then 1 else 0 := by
    intro m m'
    have := congrFun (congrFun hR m) m'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have cv := fun r k => cov L s W r (l, g) k
  simp only at cv
  simp only [cv]
  simp only [Fin.sum_univ_three] at e ⊢
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  set a0 := gateJ L 1 W r (l, g, 0); set a1 := gateJ L 1 W r (l, g, 1); set a2 := gateJ L 1 W r (l, g, 2)
  set b0 := gateJ L 1 W r' (l, g, 0); set b1 := gateJ L 1 W r' (l, g, 1); set b2 := gateJ L 1 W r' (l, g, 2)
  linear_combination a0 * b0 * e00 + a0 * b1 * e01 + a0 * b2 * e02 + a1 * b0 * e10 + a1 * b1 * e11 +
    a1 * b2 * e12 + a2 * b0 * e20 + a2 * b1 * e21 + a2 * b2 * e22

end RigidCov
