/-
RigidSmooth.lean — the coefficient map of the serial circuit in the chart χ, and its derivative at W = gateJ
(round 2, 20 Nov 2026; written by Claude).

Circuit: PhaseLocking's `gateModel L 1` (one gate per block, R_X encodings, start |0⟩, readout Z), coefficient vector `gateCoeffVec`,
Jacobian `gateJ` in the Lie coordinates U exp(isσ) (Definition 3.2 of the paper).
`Gates L 1 (Fin 2)` has matrix entries and no norm; `GV L` is the same data as a normed real space, with the explicit maps
`toG`, `ofG` between them (`toG (ofG G) = G`).
  * `Phi_cd`        the coefficient vector is C^∞ in the gate entries;
  * `curve_deriv`   along any curve of one gate with velocity D at W, the coefficients move with velocity DΦ_W(update 0 i D);
  * `gatesOf`       the chart: gate i ↦ W_i χ(p_i), p ∈ ℝ^{SIdx} (three coordinates per gate);
  * `F_strict`      F(p) = coefficients of `gatesOf W p` is strictly differentiable at 0;
  * `DF_apply`      **its derivative is the paper's J**: DF(v) = gateJ *ᵥ v;
  * `DF_surj_iff`   DF is onto iff rank J = 2L+1.
-/
import Mathlib
import PhaseLocking
import RigidChart

open Matrix Filter Topology

noncomputable section

namespace RigidSmooth

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- Gates as a normed real vector space. -/
abbrev GV (L : ℕ) := Fin (L + 1) × Fin 1 → Fin 2 → Fin 2 → ℂ

def toG {L : ℕ} (G : GV L) : Gates L 1 (Fin 2) := fun i => Matrix.of (G i)
def ofG {L : ℕ} (G : Gates L 1 (Fin 2)) : GV L := fun i a b => G i a b

@[simp] lemma toG_ofG {L : ℕ} (G : Gates L 1 (Fin 2)) : toG (ofG G) = G := by
  funext i; ext a b; rfl

@[simp] lemma ofG_apply {L : ℕ} (G : Gates L 1 (Fin 2)) (i : Fin (L + 1) × Fin 1) (a b : Fin 2) :
    ofG G i a b = G i a b := rfl

@[simp] lemma toG_apply {L : ℕ} (G : GV L) (i : Fin (L + 1) × Fin 1) (a b : Fin 2) : toG G i a b = G i a b := rfl

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

lemma conj_cd {f : X → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun g => starRingEnd ℂ (f g) := by
  have h := Complex.conjCLE.contDiff.comp hf
  simpa [Function.comp_def] using h

lemma re_cd {f : X → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun g => (f g).re := by
  have h := Complex.reCLM.contDiff.comp hf
  simpa [Function.comp_def] using h

lemma mulVec_cd (M : X → M2) (v : X → Fin 2 → ℂ) (hM : ∀ a b, ContDiff ℝ n fun g => M g a b)
    (hv : ∀ b, ContDiff ℝ n fun g => v g b) (i : Fin 2) : ContDiff ℝ n fun g => (M g *ᵥ v g) i := by
  have e : (fun g => (M g *ᵥ v g) i) = fun g => M g i 0 * v g 0 + M g i 1 * v g 1 := by
    funext g; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e]
  exact ((hM i 0).mul (hv 0)).add ((hM i 1).mul (hv 1))

theorem serialState_cd : ∀ (L : ℕ) (V : X → Fin (L + 1) → M2), (∀ l a b, ContDiff ℝ n fun g => V g l a b) →
    ∀ (x : ℝ) (i : Fin 2), ContDiff ℝ n fun g => serialState L (V g) x i
  | 0, V, hV, x, i => by
    simp only [serialState]
    exact mulVec_cd (fun g => V g 0) (fun _ => ![1, 0]) (hV 0) (fun _ => contDiff_const) i
  | L + 1, V, hV, x, i => by
    simp only [serialState]
    exact mulVec_cd (fun g => V g (Fin.last (L + 1)))
      (fun g => RXm x *ᵥ serialState L (fun j => V g (Fin.castSucc j)) x) (hV _)
      (fun b => mulVec_cd (fun _ => RXm x) (fun g => serialState L (fun j => V g (Fin.castSucc j)) x)
        (fun _ _ => contDiff_const)
        (fun c => serialState_cd L (fun g j => V g (Fin.castSucc j)) (fun l a b => hV _ a b) x c) b) i

end Smooth

variable (L : ℕ)

lemma entry_cd {n : WithTop ℕ∞} (i : Fin (L + 1) × Fin 1) (a b : Fin 2) : ContDiff ℝ n fun G : GV L => G i a b :=
  contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_id i) a) b

lemma blockProd_one (h : Fin 1 → M2) : blockProd 1 h = h 0 := by
  simp [blockProd]

lemma gateState_cd {n : WithTop ℕ∞} (x : ℝ) (c : Fin 2) :
    ContDiff ℝ n fun G : GV L => gateState L 1 (toG G) x c := by
  unfold gateState
  refine serialState_cd L (fun (G : GV L) l => blockProd 1 (fun g => toG G (l, g))) (fun l a b => ?_) x c
  have e : (fun G : GV L => blockProd 1 (fun g => toG G (l, g)) a b) = fun G : GV L => G (l, 0) a b := by
    funext G; simp only [blockProd_one, toG_apply]
  rw [e]
  exact entry_cd L (l, 0) a b

lemma gateModel_cd {n : WithTop ℕ∞} (x : ℝ) : ContDiff ℝ n fun G : GV L => gateModel L 1 (toG G) x := by
  have hψ := gateState_cd (n := n) L x
  unfold gateModel ip
  exact re_cd (((conj_cd (hψ 0)).mul (mulVec_cd (fun _ => Zm) (fun G : GV L => gateState L 1 (toG G) x)
    (fun _ _ => contDiff_const) hψ 0)).add
    ((conj_cd (hψ 1)).mul (mulVec_cd (fun _ => Zm) (fun G : GV L => gateState L 1 (toG G) x)
    (fun _ _ => contDiff_const) hψ 1)))

lemma Phi_eq (G : Gates L 1 (Fin 2)) :
    gateCoeffVec L 1 G = (designMatrix L (eqGrid L 0))⁻¹ *ᵥ (fun k => gateModel L 1 G (eqGrid L 0 k)) := by
  conv_lhs => rw [vec_eq_design_inv L 0 (gateCoeffVec L 1 G)]
  congr 1
  funext k
  rw [gate_model_eq_design]

/-- The coefficient vector as a function on the normed space `GV L`. -/
def Phi (G : GV L) : Fin (2 * L + 1) → ℝ := gateCoeffVec L 1 (toG G)

/-- **The coefficient vector is smooth in the gate entries.** -/
theorem Phi_cd {n : WithTop ℕ∞} : ContDiff ℝ n (Phi L) := by
  have h : Phi L = fun G : GV L =>
      (designMatrix L (eqGrid L 0))⁻¹ *ᵥ (fun k => gateModel L 1 (toG G) (eqGrid L 0 k)) :=
    funext fun G => Phi_eq L (toG G)
  rw [h]
  refine contDiff_pi.mpr fun r => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun k _ => contDiff_const.mul (gateModel_cd L _)

/-- **Velocity of the coefficients along a curve of gate `i`.** -/
theorem curve_deriv (W : Gates L 1 (Fin 2)) (i : Fin (L + 1) × Fin 1) (c : ℝ → M2) (hc0 : c 0 = W i) (D : M2)
    (hc : ∀ a b, HasDerivAt (fun t => c t a b) (D a b) 0) :
    HasDerivAt (fun t => gateCoeffVec L 1 (perturb W i (c t)))
      (fderiv ℝ (Phi L) (ofG W) (Function.update (0 : GV L) i (fun a b => D a b))) 0 := by
  have hcurve : HasDerivAt (fun t => ofG (perturb W i (c t))) (Function.update (0 : GV L) i (fun a b => D a b)) 0 := by
    refine hasDerivAt_pi.mpr fun i' => hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ?_
    by_cases h : i' = i
    · rw [h]
      have e : (fun t => ofG (perturb W i (c t)) i a b) = fun t => c t a b := by
        funext t; simp [ofG_apply, perturb]
      rw [e]
      simpa using hc a b
    · have e : (fun t => ofG (perturb W i (c t)) i' a b) = fun _ => W i' a b := by
        funext t; simp [ofG_apply, perturb, Function.update_of_ne h]
      rw [e]
      simpa [Function.update_of_ne h] using hasDerivAt_const (0 : ℝ) (W i' a b)
  have h0 : ofG (perturb W i (c 0)) = ofG W := by
    simp only [perturb, hc0, Function.update_eq_self]
  have hPhi : HasFDerivAt (Phi L) (fderiv ℝ (Phi L) (ofG (perturb W i (c 0)))) (ofG (perturb W i (c 0))) :=
    ((Phi_cd L (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h := hPhi.comp_hasDerivAt (0 : ℝ) hcurve
  rw [h0] at h
  have e : (Phi L ∘ fun t => ofG (perturb W i (c t))) = fun t => gateCoeffVec L 1 (perturb W i (c t)) := by
    funext t; simp [Phi]
  rw [e] at h
  exact h

/-- The Jacobian column as a velocity: `J e_j = DΦ_W(update 0 i (W_i · iσ_k))`. -/
theorem gateJ_col (W : Gates L 1 (Fin 2)) (j : SIdx L 1) :
    (fun r => gateJ L 1 W r j) =
      fderiv ℝ (Phi L) (ofG W)
        (Function.update (0 : GV L) (j.1, j.2.1) (fun a b => (W (j.1, j.2.1) * (Complex.I • pauli j.2.2)) a b)) := by
  have h := curve_deriv L W (j.1, j.2.1) (lieCurve (W (j.1, j.2.1)) (pauli j.2.2)) (lieCurve_zero _ _) _
    (lieCurve_hasDerivAt (W (j.1, j.2.1)) (pauli j.2.2))
  funext r
  have hr := (hasDerivAt_pi.mp h) r
  exact (gateCoeffVec_hasDerivAt L 1 W j r).unique hr

/-! ## The chart -/

/-- The chart around `W`: gate `i` ↦ `W_i χ(p_i)`. -/
def gatesOf (W : Gates L 1 (Fin 2)) (p : SIdx L 1 → ℝ) : Gates L 1 (Fin 2) :=
  fun i => W i * RigidChart.chi (fun k => p (i.1, i.2, k))

theorem gatesOf_zero (W : Gates L 1 (Fin 2)) : gatesOf L W 0 = W := by
  funext i
  have : (fun k : Fin 3 => (0 : SIdx L 1 → ℝ) (i.1, i.2, k)) = 0 := rfl
  simp only [gatesOf, this, RigidChart.chi_zero, Matrix.mul_one]

/-- `χ` along a coordinate line. -/
theorem chi_line (k : Fin 3) (t : ℝ) :
    RigidChart.chi (fun m => if m = k then t else 0) =
      ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) • (1 : M2) + (Complex.I * (t : ℂ)) • pauli k := by
  have hn : RigidChart.nsq (fun m => if m = k then t else 0) = t ^ 2 := by
    fin_cases k <;> simp [RigidChart.nsq]
  unfold RigidChart.chi
  rw [hn]
  ext a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [pauli, pauli1] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq])

theorem chi_line_zero (k : Fin 3) : RigidChart.chi (fun m => if m = k then (0 : ℝ) else 0) = 1 := by
  rw [chi_line]; simp

lemma sqrt_line : HasDerivAt (fun t : ℝ => ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * (0 : ℝ))) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
  have h2 := h1.sqrt (by norm_num)
  have h3 := h2.ofReal_comp
  convert h3 using 1
  simp

lemma chi_line_deriv (U : M2) (k : Fin 3) (a b : Fin 2) :
    HasDerivAt (fun t => (U * RigidChart.chi (fun m => if m = k then t else 0)) a b)
      ((U * (Complex.I • pauli k)) a b) 0 := by
  simp only [chi_line, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h2 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have := (sqrt_line.mul_const (U a b)).add ((h2.const_mul Complex.I).mul_const ((U * pauli k) a b))
  convert this using 1
  simp

/-- The coefficient map in the chart. -/
def Fc (W : Gates L 1 (Fin 2)) (p : SIdx L 1 → ℝ) : Fin (2 * L + 1) → ℝ := gateCoeffVec L 1 (gatesOf L W p)

lemma gatesOf_cd (W : Gates L 1 (Fin 2)) :
    ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => ofG (gatesOf L W p)) 0 := by
  have hq : ∀ (i : Fin (L + 1) × Fin 1) (k : Fin 3), ContDiff ℝ 1 fun p : SIdx L 1 → ℝ => p (i.1, i.2, k) :=
    fun i k => contDiff_apply ℝ ℝ (i.1, i.2, k)
  have hqC : ∀ (i : Fin (L + 1) × Fin 1) (k : Fin 3),
      ContDiff ℝ 1 fun p : SIdx L 1 → ℝ => ((p (i.1, i.2, k) : ℝ) : ℂ) :=
    fun i k => by simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (hq i k)
  have hs : ∀ i : Fin (L + 1) × Fin 1, ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ =>
      ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ)) 0 := by
    intro i
    have hn : ContDiff ℝ 1 fun p : SIdx L 1 → ℝ => 1 - RigidChart.nsq (fun k => p (i.1, i.2, k)) := by
      unfold RigidChart.nsq
      exact contDiff_const.sub ((((hq i 0).pow 2).add ((hq i 1).pow 2)).add ((hq i 2).pow 2))
    have h0 : (1 - RigidChart.nsq (fun k => (0 : SIdx L 1 → ℝ) (i.1, i.2, k))) ≠ 0 := by
      simp [RigidChart.nsq]
    have := (hn.contDiffAt.sqrt h0)
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp_contDiffAt 0 this
  have hchi : ∀ (i : Fin (L + 1) × Fin 1) (a b : Fin 2),
      ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => RigidChart.chi (fun k => p (i.1, i.2, k)) a b) 0 := by
    intro i a b
    fin_cases a <;> fin_cases b
    · show ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ) +
        Complex.I * ((p (i.1, i.2, 2) : ℝ) : ℂ)) 0
      exact (hs i).add (contDiffAt_const.mul (hqC i 2).contDiffAt)
    · show ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => ((p (i.1, i.2, 1) : ℝ) : ℂ) + Complex.I * ((p (i.1, i.2, 0) : ℝ) : ℂ)) 0
      exact (hqC i 1).contDiffAt.add (contDiffAt_const.mul (hqC i 0).contDiffAt)
    · show ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => -((p (i.1, i.2, 1) : ℝ) : ℂ) + Complex.I * ((p (i.1, i.2, 0) : ℝ) : ℂ)) 0
      exact (hqC i 1).contDiffAt.neg.add (contDiffAt_const.mul (hqC i 0).contDiffAt)
    · show ContDiffAt ℝ 1 (fun p : SIdx L 1 → ℝ => ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ) -
        Complex.I * ((p (i.1, i.2, 2) : ℝ) : ℂ)) 0
      exact (hs i).sub (contDiffAt_const.mul (hqC i 2).contDiffAt)
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
  have e : (fun p : SIdx L 1 → ℝ => ofG (gatesOf L W p) i a b) =
      fun p => W i a 0 * RigidChart.chi (fun k => p (i.1, i.2, k)) 0 b +
        W i a 1 * RigidChart.chi (fun k => p (i.1, i.2, k)) 1 b := by
    funext p; simp [ofG, gatesOf, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact (contDiffAt_const.mul (hchi i 0 b)).add (contDiffAt_const.mul (hchi i 1 b))

theorem Fc_eq (W : Gates L 1 (Fin 2)) : Fc L W = Phi L ∘ fun p => ofG (gatesOf L W p) := by
  funext p; simp [Fc, Phi]

theorem Fc_cd (W : Gates L 1 (Fin 2)) : ContDiffAt ℝ 1 (Fc L W) 0 := by
  rw [Fc_eq]
  exact (Phi_cd L (n := 1)).comp_contDiffAt (0 : SIdx L 1 → ℝ) (gatesOf_cd L W)

/-- **F is strictly differentiable at 0.** -/
theorem F_strict (W : Gates L 1 (Fin 2)) : HasStrictFDerivAt (Fc L W) (fderiv ℝ (Fc L W) 0) 0 :=
  (Fc_cd L W).hasStrictFDerivAt one_ne_zero

/-- The basis vector of coordinate `j`. -/
def ej (j : SIdx L 1) : SIdx L 1 → ℝ := Pi.single j (1 : ℝ)

/-- On a coordinate line, the chart moves one gate. -/
theorem gatesOf_line (W : Gates L 1 (Fin 2)) (j : SIdx L 1) (t : ℝ) :
    gatesOf L W (t • ej L j) =
      perturb W (j.1, j.2.1) (W (j.1, j.2.1) * RigidChart.chi (fun m => if m = j.2.2 then t else 0)) := by
  obtain ⟨l, g, k0⟩ := j
  funext i
  by_cases h : i = (l, g)
  · subst h
    simp only [perturb, Function.update_self, gatesOf]
    congr 2
    funext m
    simp only [ej, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Prod.mk.injEq, true_and]
    split_ifs <;> simp_all
  · simp only [perturb, Function.update_of_ne h, gatesOf]
    have hz : (fun k : Fin 3 => (t • ej L (l, g, k0)) (i.1, i.2, k)) = 0 := by
      funext k
      have hne : (i.1, i.2, k) ≠ (l, g, k0) := by
        intro he
        simp only [Prod.mk.injEq] at he
        exact h (Prod.ext he.1 he.2.1)
      simp [ej, hne]
    rw [hz, RigidChart.chi_zero, Matrix.mul_one]

/-- **The derivative of F at 0 is the paper's Jacobian J on basis vectors.** -/
theorem DF_single (W : Gates L 1 (Fin 2)) (j : SIdx L 1) :
    fderiv ℝ (Fc L W) 0 (ej L j) = fun r => gateJ L 1 W r j := by
  have hline : HasDerivAt (fun t : ℝ => Fc L W (t • ej L j)) (fderiv ℝ (Fc L W) 0 (ej L j)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • ej L j) (ej L j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ej L j)
    have hF : HasFDerivAt (Fc L W) (fderiv ℝ (Fc L W) 0) ((fun t : ℝ => t • ej L j) 0) := by
      simp only [zero_smul]; exact (F_strict L W).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hl
  have hcurve := curve_deriv L W (j.1, j.2.1)
    (fun t => W (j.1, j.2.1) * RigidChart.chi (fun m => if m = j.2.2 then t else 0))
    (by simp only [chi_line_zero, Matrix.mul_one]) _ (chi_line_deriv (W (j.1, j.2.1)) j.2.2)
  have heq : (fun t : ℝ => Fc L W (t • ej L j)) =
      fun t => gateCoeffVec L 1 (perturb W (j.1, j.2.1)
        (W (j.1, j.2.1) * RigidChart.chi (fun m => if m = j.2.2 then t else 0))) := by
    funext t; unfold Fc; rw [gatesOf_line]
  rw [heq] at hline
  rw [hline.unique hcurve, gateJ_col]

/-- **DF = J as linear maps:** `DF v = J *ᵥ v`. -/
theorem DF_apply (W : Gates L 1 (Fin 2)) (v : SIdx L 1 → ℝ) :
    fderiv ℝ (Fc L W) 0 v = gateJ L 1 W *ᵥ v := by
  have hv : v = ∑ j, v j • ej L j := by
    funext m; simp [ej, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, DF_single]
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **DF is onto iff rank J = 2L + 1.** -/
theorem DF_surj_iff (W : Gates L 1 (Fin 2)) :
    Function.Surjective (fderiv ℝ (Fc L W) 0) ↔ (gateJ L 1 W).rank = 2 * L + 1 := by
  have hcoe : (⇑(fderiv ℝ (Fc L W) 0)) = ⇑(gateJ L 1 W).mulVecLin := funext fun v => by
    rw [DF_apply]; rfl
  rw [hcoe, ← LinearMap.range_eq_top, Matrix.rank]
  constructor
  · intro h; rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]

end RigidSmooth
