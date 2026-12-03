/-
RigidOrbit.lean — the gauge orbit in the chart: Γ(s) = (p(W_l† (g(s)·W)_l))_l, its smoothness and its derivative at 0
(round 1, 20 Nov 2026; written by Claude).

  * `eX_mem`, `eZ_mem`, `gauge_mem`   gauge rotations stay in SU(2);
  * `Gam`, `Gam_zero`, `Gam_cd`       the orbit map in chart coordinates, Γ(0) = 0, C^1;
  * `Tg`                              the tangent of gate l along direction v:
        Tg v l = B'_{l+1}(v) W_l + W_l C'_l(v),   B'_k = v_k iX (k ≤ E), B'_{E+1} = v_{E+1} iZ,   C'_0 = v_0 iZ, C'_l = −v_l iX;
  * `Gam_fderiv`                      DΓ(0) v = (p(W_l† Tg v l))_l.
-/
import Mathlib
import PhaseLocking
import RigidChart
import RigidSmooth
import RigidGauge

open Matrix Filter Topology RigidGauge

noncomputable section

namespace RigidOrbit

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## SU(2) membership -/

lemma eX_mem (t : ℝ) : eX t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := Real.cos_sq_add_sin_sq t
  have h' : (Complex.cos (t : ℂ)).re ^ 2 + (Complex.sin (t : ℂ)).re ^ 2 = 1 := by
    rw [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; exact h
  have hci : (Complex.cos (t : ℂ)).im = 0 := Complex.cos_ofReal_im t
  have hsi : (Complex.sin (t : ℂ)).im = 0 := Complex.sin_ofReal_im t
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [eX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith [h, h', hci, hsi]
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [eX]
    nlinarith [h, h', hci, hsi]

lemma eZ_mem (t : ℝ) : eZ t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := Real.cos_sq_add_sin_sq t
  have h' : (Complex.cos (t : ℂ)).re ^ 2 + (Complex.sin (t : ℂ)).re ^ 2 = 1 := by
    rw [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; exact h
  have hci : (Complex.cos (t : ℂ)).im = 0 := Complex.cos_ofReal_im t
  have hsi : (Complex.sin (t : ℂ)).im = 0 := Complex.sin_ofReal_im t
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [eZ, ez, ezb, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith [h, h', hci, hsi]
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [eZ, ez, ezb] <;> nlinarith [h, h', hci, hsi]

variable (L : ℕ)

lemma Bg_mem (s : Fin (L + 2) → ℝ) (k : ℕ) : Bg L s k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold Bg; split_ifs
  · exact eX_mem _
  · exact eZ_mem _

lemma gauge_mem (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (i : Fin (L + 1) × Fin 1) : RigidGauge.gauge L s W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold RigidGauge.gauge
  refine mul_mem (mul_mem (Bg_mem L s _) (hW i)) ?_
  split_ifs
  · exact eZ_mem _
  · exact eX_mem _

lemma eX_zero : eX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eX]

lemma eZ_zero : eZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eZ, ez, ezb]

lemma sN_zero (k : ℕ) : sN L 0 k = 0 := by
  unfold sN; split_ifs <;> rfl

lemma gauge_zero (W : Gates L 1 (Fin 2)) : RigidGauge.gauge L 0 W = W := by
  funext i
  unfold RigidGauge.gauge Bg Binvg
  simp only [sN_zero, neg_zero, eX_zero, eZ_zero, ite_self, Matrix.one_mul, Matrix.mul_one]

/-! ## The orbit map in the chart -/

/-- `Γ(s)`: chart coordinates of the gauge-rotated gates. -/
def Gam (W : Gates L 1 (Fin 2)) (s : Fin (L + 2) → ℝ) : SIdx L 1 → ℝ := fun j =>
  RigidChart.pinv (star (W (j.1, j.2.1)) * RigidGauge.gauge L s W (j.1, j.2.1)) j.2.2

theorem Gam_zero (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : Gam L W 0 = 0 := by
  funext j
  have hU : star (W (j.1, j.2.1)) * W (j.1, j.2.1) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hW _)).1
  simp only [Gam, gauge_zero, hU, RigidChart.pinv_one, Pi.zero_apply]

/-! ## Smoothness -/

section CD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

lemma im_cd {f : X → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun g => (f g).im := by
  have h := Complex.imCLM.contDiff.comp hf
  simpa [Function.comp_def] using h

lemma mat_mul_cd {A B : X → M2} (hA : ∀ a b, ContDiff ℝ n fun g => A g a b) (hB : ∀ a b, ContDiff ℝ n fun g => B g a b)
    (a b : Fin 2) : ContDiff ℝ n fun g => (A g * B g) a b := by
  have e : (fun g => (A g * B g) a b) = fun g => A g a 0 * B g 0 b + A g a 1 * B g 1 b := by
    funext g; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact ((hA a 0).mul (hB 0 b)).add ((hA a 1).mul (hB 1 b))

lemma real_cd {f : X → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun g => ((f g : ℝ) : ℂ) := by
  simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hf

lemma eX_cd {f : X → ℝ} (hf : ContDiff ℝ n f) (a b : Fin 2) : ContDiff ℝ n fun g => eX (f g) a b := by
  have hc : ContDiff ℝ n fun g => ((Real.cos (f g) : ℝ) : ℂ) := real_cd (Real.contDiff_cos.comp hf)
  have hs : ContDiff ℝ n fun g => Complex.I * ((Real.sin (f g) : ℝ) : ℂ) :=
    contDiff_const.mul (real_cd (Real.contDiff_sin.comp hf))
  fin_cases a <;> fin_cases b
  · exact hc
  · exact hs
  · exact hs
  · exact hc

lemma eZ_cd {f : X → ℝ} (hf : ContDiff ℝ n f) (a b : Fin 2) : ContDiff ℝ n fun g => eZ (f g) a b := by
  have hc : ContDiff ℝ n fun g => ((Real.cos (f g) : ℝ) : ℂ) := real_cd (Real.contDiff_cos.comp hf)
  have hs : ContDiff ℝ n fun g => Complex.I * ((Real.sin (f g) : ℝ) : ℂ) :=
    contDiff_const.mul (real_cd (Real.contDiff_sin.comp hf))
  fin_cases a <;> fin_cases b
  · exact hc.add hs
  · exact contDiff_const
  · exact contDiff_const
  · exact hc.sub hs

lemma pinv_cd {M : X → M2} (hM : ∀ a b, ContDiff ℝ n fun g => M g a b) (k : Fin 3) :
    ContDiff ℝ n fun g => RigidChart.pinv (M g) k := by
  fin_cases k
  · exact (im_cd ((hM 0 1).add (hM 1 0))).div_const 2
  · exact (RigidSmooth.re_cd ((hM 0 1).sub (hM 1 0))).div_const 2
  · exact (im_cd ((hM 0 0).sub (hM 1 1))).div_const 2

end CD

lemma sN_cd {n : WithTop ℕ∞} (k : ℕ) : ContDiff ℝ n fun s : Fin (L + 2) → ℝ => sN L s k := by
  unfold sN
  split_ifs with h
  · exact contDiff_apply ℝ ℝ (⟨k, h⟩ : Fin (L + 2))
  · exact contDiff_const

lemma gauge_cd {n : WithTop ℕ∞} (W : Gates L 1 (Fin 2)) (i : Fin (L + 1) × Fin 1) (a b : Fin 2) :
    ContDiff ℝ n fun s : Fin (L + 2) → ℝ => RigidGauge.gauge L s W i a b := by
  have hB : ∀ a b, ContDiff ℝ n fun s : Fin (L + 2) → ℝ => Bg L s (i.1.val + 1) a b := by
    intro a b
    by_cases h : i.1.val + 1 ≤ L
    · have e : (fun s : Fin (L + 2) → ℝ => Bg L s (i.1.val + 1) a b) =
          fun s => eX (sN L s (i.1.val + 1)) a b := by
        funext s; simp only [Bg, h, if_true]
      rw [e]; exact eX_cd (sN_cd L _) a b
    · have e : (fun s : Fin (L + 2) → ℝ => Bg L s (i.1.val + 1) a b) =
          fun s => eZ (sN L s (L + 1)) a b := by
        funext s; simp only [Bg, h, if_false]
      rw [e]; exact eZ_cd (sN_cd L _) a b
  have hC : ∀ a b, ContDiff ℝ n fun s : Fin (L + 2) → ℝ =>
      (if i.1.val = 0 then eZ (sN L s 0) else Binvg L s i.1.val) a b := by
    intro a b
    by_cases h : i.1.val = 0
    · have e : (fun s : Fin (L + 2) → ℝ => (if i.1.val = 0 then eZ (sN L s 0) else Binvg L s i.1.val) a b) =
          fun s => eZ (sN L s 0) a b := by
        funext s; simp only [h, if_true]
      rw [e]; exact eZ_cd (sN_cd L _) a b
    · have e : (fun s : Fin (L + 2) → ℝ => (if i.1.val = 0 then eZ (sN L s 0) else Binvg L s i.1.val) a b) =
          fun s => eX (-sN L s i.1.val) a b := by
        funext s; simp only [h, if_false, Binvg]
      rw [e]; exact eX_cd (sN_cd L _).neg a b
  have hBW := mat_mul_cd (A := fun s : Fin (L + 2) → ℝ => Bg L s (i.1.val + 1)) (B := fun _ => W i)
    hB (fun _ _ => contDiff_const)
  have h := mat_mul_cd (A := fun s : Fin (L + 2) → ℝ => Bg L s (i.1.val + 1) * W i)
    (B := fun s : Fin (L + 2) → ℝ => if i.1.val = 0 then eZ (sN L s 0) else Binvg L s i.1.val) hBW hC a b
  exact h

theorem Gam_cd (W : Gates L 1 (Fin 2)) : ContDiff ℝ 1 (Gam L W) := by
  refine contDiff_pi.mpr fun j => ?_
  show ContDiff ℝ 1 fun s => RigidChart.pinv (star (W (j.1, j.2.1)) * RigidGauge.gauge L s W (j.1, j.2.1)) j.2.2
  exact pinv_cd (fun a b => mat_mul_cd (A := fun _ => star (W (j.1, j.2.1))) (fun _ _ => contDiff_const)
    (gauge_cd L W (j.1, j.2.1)) a b) j.2.2

/-! ## The derivative along a line -/

lemma sN_smul (t : ℝ) (v : Fin (L + 2) → ℝ) (k : ℕ) : sN L (t • v) k = t * sN L v k := by
  unfold sN; split_ifs <;> simp

lemma cos_line (a : ℝ) : HasDerivAt (fun t : ℝ => ((Real.cos (t * a) : ℝ) : ℂ)) 0 0 := by
  have h := ((Real.hasDerivAt_cos (0 * a)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const a)).ofReal_comp
  convert h using 1
  simp

lemma sin_line (a : ℝ) : HasDerivAt (fun t : ℝ => ((Real.sin (t * a) : ℝ) : ℂ)) (a : ℂ) 0 := by
  have h := ((Real.hasDerivAt_sin (0 * a)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const a)).ofReal_comp
  convert h using 1
  simp

lemma eX_line (a : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => eX (t * a) i j) (((a : ℂ) • (Complex.I • pauli 0)) i j) 0 := by
  have hc := cos_line a
  have hs := (sin_line a).const_mul Complex.I
  fin_cases i <;> fin_cases j
  · convert hc using 1; simp [pauli, pauli1]
  · convert hs using 1; simp [pauli, pauli1, mul_comm]
  · convert hs using 1; simp [pauli, pauli1, mul_comm]
  · convert hc using 1; simp [pauli, pauli1]

lemma eZ_line (a : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => eZ (t * a) i j) (((a : ℂ) • (Complex.I • pauli 2)) i j) 0 := by
  have hc := cos_line a
  have hs := (sin_line a).const_mul Complex.I
  fin_cases i <;> fin_cases j
  · show HasDerivAt (fun t : ℝ => ((Real.cos (t * a) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * a) : ℝ) : ℂ)) _ 0
    convert hc.add hs using 1; simp [pauli, pauli1, mul_comm]
  · convert hasDerivAt_const (0 : ℝ) (0 : ℂ) using 1; simp [pauli, pauli1]
  · convert hasDerivAt_const (0 : ℝ) (0 : ℂ) using 1; simp [pauli, pauli1]
  · show HasDerivAt (fun t : ℝ => ((Real.cos (t * a) : ℝ) : ℂ) - Complex.I * ((Real.sin (t * a) : ℝ) : ℂ)) _ 0
    convert hc.sub hs using 1; simp [pauli, pauli1, mul_comm]

lemma mat_mul_deriv {A B : ℝ → M2} {A' B' A0 B0 : M2} (hA0 : A 0 = A0) (hB0 : B 0 = B0)
    (hA : ∀ a b, HasDerivAt (fun t => A t a b) (A' a b) 0) (hB : ∀ a b, HasDerivAt (fun t => B t a b) (B' a b) 0)
    (a b : Fin 2) : HasDerivAt (fun t => (A t * B t) a b) ((A' * B0 + A0 * B') a b) 0 := by
  have e : (fun t => (A t * B t) a b) = fun t => A t a 0 * B t 0 b + A t a 1 * B t 1 b := by
    funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  have h := ((hA a 0).mul (hB 0 b)).add ((hA a 1).mul (hB 1 b))
  rw [hA0, hB0] at h
  convert h using 1
  simp [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
  ring

lemma pinv_deriv {M : ℝ → M2} {M' : M2} (hM : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) 0) (k : Fin 3) :
    HasDerivAt (fun t => RigidChart.pinv (M t) k) (RigidChart.pinv M' k) 0 := by
  have him : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 → HasDerivAt (fun t => (f t).im) f'.im 0 := fun h => by
    simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have hre : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 → HasDerivAt (fun t => (f t).re) f'.re 0 := fun h => by
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  fin_cases k
  · exact (him ((hM 0 1).add (hM 1 0))).div_const 2
  · exact (hre ((hM 0 1).sub (hM 1 0))).div_const 2
  · exact (him ((hM 0 0).sub (hM 1 1))).div_const 2

/-- Left-factor tangent. -/
def BgD (v : Fin (L + 2) → ℝ) (k : ℕ) : M2 :=
  if k ≤ L then ((sN L v k : ℝ) : ℂ) • (Complex.I • pauli 0) else ((sN L v (L + 1) : ℝ) : ℂ) • (Complex.I • pauli 2)

/-- Right-factor tangent. -/
def CgD (v : Fin (L + 2) → ℝ) (l : ℕ) : M2 :=
  if l = 0 then ((sN L v 0 : ℝ) : ℂ) • (Complex.I • pauli 2) else ((-sN L v l : ℝ) : ℂ) • (Complex.I • pauli 0)

/-- **Tangent of gate `l` along `v`.** -/
def Tg (W : Gates L 1 (Fin 2)) (v : Fin (L + 2) → ℝ) (i : Fin (L + 1) × Fin 1) : M2 :=
  BgD L v (i.1.val + 1) * W i + W i * CgD L v i.1.val

lemma gauge_line (W : Gates L 1 (Fin 2)) (v : Fin (L + 2) → ℝ) (i : Fin (L + 1) × Fin 1) (a b : Fin 2) :
    HasDerivAt (fun t : ℝ => RigidGauge.gauge L (t • v) W i a b) (Tg L W v i a b) 0 := by
  unfold RigidGauge.gauge
  have hB : ∀ a b, HasDerivAt (fun t : ℝ => Bg L (t • v) (i.1.val + 1) a b) (BgD L v (i.1.val + 1) a b) 0 := by
    intro a b
    unfold Bg BgD
    split_ifs
    · simp only [sN_smul]; exact eX_line _ a b
    · simp only [sN_smul]; exact eZ_line _ a b
  have hB0 : Bg L ((0 : ℝ) • v) (i.1.val + 1) = 1 := by
    unfold Bg; split_ifs <;> simp [sN_zero, eX_zero, eZ_zero]
  have hC : ∀ a b, HasDerivAt (fun t : ℝ =>
      (if i.1.val = 0 then eZ (sN L (t • v) 0) else Binvg L (t • v) i.1.val) a b) (CgD L v i.1.val a b) 0 := by
    intro a b
    unfold Binvg CgD
    split_ifs
    · simp only [sN_smul]; exact eZ_line _ a b
    · simp only [sN_smul]
      have h := eX_line (-sN L v i.1.val) a b
      simp only [mul_neg] at h
      exact h
  have hC0 : (if i.1.val = 0 then eZ (sN L ((0 : ℝ) • v) 0) else Binvg L ((0 : ℝ) • v) i.1.val) = 1 := by
    unfold Binvg; split_ifs <;> simp [sN_zero, eX_zero, eZ_zero]
  have hW : ∀ a b, HasDerivAt (fun _ : ℝ => W i a b) ((0 : M2) a b) 0 := fun a b => hasDerivAt_const _ _
  have h1 := mat_mul_deriv (A := fun t : ℝ => Bg L (t • v) (i.1.val + 1)) (B := fun _ : ℝ => W i)
    (A' := BgD L v (i.1.val + 1)) (B' := 0) (A0 := 1) (B0 := W i) hB0 rfl hB hW
  have h2 := mat_mul_deriv (A := fun t : ℝ => Bg L (t • v) (i.1.val + 1) * W i)
    (B := fun t : ℝ => if i.1.val = 0 then eZ (sN L (t • v) 0) else Binvg L (t • v) i.1.val)
    (A0 := W i) (B0 := 1)
    (by show Bg L ((0 : ℝ) • v) (i.1.val + 1) * W i = W i; rw [hB0, Matrix.one_mul]) hC0 h1 hC a b
  convert h2 using 1
  simp [Tg]

/-- **The derivative of the orbit map at 0.** -/
theorem Gam_fderiv (W : Gates L 1 (Fin 2)) (v : Fin (L + 2) → ℝ) :
    fderiv ℝ (Gam L W) 0 v = fun j => RigidChart.pinv (star (W (j.1, j.2.1)) * Tg L W v (j.1, j.2.1)) j.2.2 := by
  have hline : HasDerivAt (fun t : ℝ => Gam L W (t • v)) (fderiv ℝ (Gam L W) 0 v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hF : HasFDerivAt (Gam L W) (fderiv ℝ (Gam L W) 0) ((fun t : ℝ => t • v) 0) := by
      simp only [zero_smul]
      exact ((Gam_cd L W).differentiable one_ne_zero 0).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hl
  have hcomp : HasDerivAt (fun t : ℝ => Gam L W (t • v))
      (fun j => RigidChart.pinv (star (W (j.1, j.2.1)) * Tg L W v (j.1, j.2.1)) j.2.2) 0 := by
    refine hasDerivAt_pi.mpr fun j => ?_
    show HasDerivAt (fun t : ℝ => RigidChart.pinv (star (W (j.1, j.2.1)) * RigidGauge.gauge L (t • v) W (j.1, j.2.1)) j.2.2) _ 0
    have hM : ∀ a b, HasDerivAt (fun t : ℝ => (star (W (j.1, j.2.1)) * RigidGauge.gauge L (t • v) W (j.1, j.2.1)) a b)
        ((star (W (j.1, j.2.1)) * Tg L W v (j.1, j.2.1)) a b) 0 := by
      intro a b
      have h := mat_mul_deriv (A := fun _ => star (W (j.1, j.2.1))) (B := fun t => RigidGauge.gauge L (t • v) W (j.1, j.2.1))
        (A' := 0) rfl rfl (fun _ _ => hasDerivAt_const _ _) (gauge_line L W v (j.1, j.2.1)) a b
      simpa using h
    exact pinv_deriv hM j.2.2
  exact hline.unique hcomp

end RigidOrbit
