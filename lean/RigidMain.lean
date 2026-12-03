/-
RigidMain.lean — Theorem 4.1, first part (the fibre is the orbit), for the paper's circuit (round 1, 20 Nov 2026; written by Claude).

**Theorem 4.1 (rigidity), first sentence.** Let the gates W ∈ SU(2)^{E+1} (E ≥ 1) have rank J = 2E+1, and let not both the input state
W_0|0⟩ and the readout axis lie on the encoding axis. Then all gates close enough to W that realise the same function are gauge rotations
of W.  (`rigid_fibre`; "close enough": a neighbourhood of W in the gate entries; "realise the same function": the same f(x) for all x.)

Assembly: `RigidCore.fibre_param_mem` with F = coefficients in the chart (`RigidSmooth`), Γ = gauge orbit in the chart (`RigidOrbit`),
DF onto by the rank (`DF_surj_iff`), DΓ one-to-one by Lemma A.11 (`RigidA11.orbit_inj`), F ∘ Γ = F(0) by gauge invariance
(`RigidGauge.gauge_coeff`) and the chart (`RigidChart.chi_pinv`); gates near W are put into chart coordinates by Θ(G) = p(W_l† G_l).
-/
import Mathlib
import PhaseLocking
import RigidCore
import RigidChart
import RigidSmooth
import RigidGauge
import RigidOrbit
import RigidA11

open Matrix Filter Topology RigidGauge RigidOrbit RigidSmooth

noncomputable section

namespace RigidMain

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

lemma star_mem {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU ⊢
  refine ⟨Unitary.star_mem hU.1, ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hU.2, star_one]

lemma left_inv {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : star U * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1

lemma right_inv {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : U * star U = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1

variable (L : ℕ)

/-- Chart coordinates of gates `G` near `W`. -/
def Th (W : Gates L 1 (Fin 2)) (G : GV L) : SIdx L 1 → ℝ := fun j =>
  RigidChart.pinv (star (W (j.1, j.2.1)) * toG G (j.1, j.2.1)) j.2.2

lemma Th_cont (W : Gates L 1 (Fin 2)) : Continuous (Th L W) := by
  have h : ContDiff ℝ 1 (Th L W) := by
    refine contDiff_pi.mpr fun j => ?_
    show ContDiff ℝ 1 fun G : GV L => RigidChart.pinv (star (W (j.1, j.2.1)) * toG G (j.1, j.2.1)) j.2.2
    exact pinv_cd (fun a b => mat_mul_cd (A := fun _ => star (W (j.1, j.2.1))) (B := fun G : GV L => toG G (j.1, j.2.1))
      (fun _ _ => contDiff_const) (fun a b => entry_cd L (j.1, j.2.1) a b) a b) j.2.2
  exact h.continuous

lemma Th_zero (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : Th L W (ofG W) = 0 := by
  funext j
  simp only [Th, toG_ofG, left_inv (hW _), RigidChart.pinv_one, Pi.zero_apply]

/-- Gates near `W` in SU(2) are the chart image of their coordinates. -/
lemma Th_spec (W W' : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hW' : ∀ i, W' i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hpos : ∀ i, 0 < ((star (W i) * W' i) 0 0).re) :
    gatesOf L W (Th L W (ofG W')) = W' := by
  funext i
  have e : (fun k => Th L W (ofG W') (i.1, i.2, k)) = RigidChart.pinv (star (W i) * W' i) := by
    funext k; simp [Th]
  show W i * RigidChart.chi (fun k => Th L W (ofG W') (i.1, i.2, k)) = W' i
  rw [e, (RigidChart.chi_pinv (mul_mem (star_mem (hW i)) (hW' i)) (hpos i)).1, ← Matrix.mul_assoc,
    right_inv (hW i), Matrix.one_mul]

/-- The orbit in the chart is the gauge orbit, where the chart applies. -/
lemma gatesOf_Gam (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (s : Fin (L + 2) → ℝ)
    (hs : ∀ i, 0 < ((star (W i) * RigidGauge.gauge L s W i) 0 0).re) :
    gatesOf L W (Gam L W s) = RigidGauge.gauge L s W := by
  funext i
  have e : (fun k => Gam L W s (i.1, i.2, k)) = RigidChart.pinv (star (W i) * RigidGauge.gauge L s W i) := by
    funext k; rfl
  show W i * RigidChart.chi (fun k => Gam L W s (i.1, i.2, k)) = RigidGauge.gauge L s W i
  rw [e, (RigidChart.chi_pinv (mul_mem (star_mem (hW i)) (gauge_mem L s W hW i)) (hs i)).1, ← Matrix.mul_assoc,
    right_inv (hW i), Matrix.one_mul]

lemma one_re : ((1 : M2) 0 0).re = 1 := by simp

/-- **Theorem 4.1 (rigidity), fibre version.** -/
theorem rigid_fibre (W : Gates L 1 (Fin 2)) (hW : ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W' : Gates L 1 (Fin 2), (∀ i, W' i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) → ofG W' ∈ U →
      (∀ x, gateModel L 1 W' x = gateModel L 1 W x) → ∃ s : Fin (L + 2) → ℝ, W' = RigidGauge.gauge L s W := by
  -- the ingredients
  have hF := F_strict L W
  have hΓ : HasStrictFDerivAt (Gam L W) (fderiv ℝ (Gam L W) 0) 0 :=
    (Gam_cd L W).contDiffAt.hasStrictFDerivAt one_ne_zero
  have hsurj := (DF_surj_iff L W).mpr hrank
  have hinj := RigidA11.orbit_inj L W hW hL hax
  have hdim : Module.finrank ℝ (Fin (L + 2) → ℝ) + Module.finrank ℝ (Fin (2 * L + 1) → ℝ) =
      Module.finrank ℝ (SIdx L 1 → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    simp only [SIdx, Fintype.card_prod, Fintype.card_fin]
    ring
  -- the chart applies along the orbit near s = 0
  let V : Set (Fin (L + 2) → ℝ) := {s | ∀ i, 0 < ((star (W i) * RigidGauge.gauge L s W i) 0 0).re}
  have hV : V ∈ 𝓝 (0 : Fin (L + 2) → ℝ) := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun s : Fin (L + 2) → ℝ => ((star (W i) * RigidGauge.gauge L s W i) 0 0).re :=
      (RigidSmooth.re_cd (n := 1) (mat_mul_cd (A := fun _ => star (W i))
        (B := fun s : Fin (L + 2) → ℝ => RigidGauge.gauge L s W i) (fun _ _ => contDiff_const)
        (fun a b => gauge_cd L W i a b) 0 0)).continuous
    have h0 : 0 < ((star (W i) * RigidGauge.gauge L 0 W i) 0 0).re := by
      rw [gauge_zero, left_inv (hW i), one_re]; exact one_pos
    exact (hc.tendsto (0 : Fin (L + 2) → ℝ)).eventually_const_lt h0
  have hinv : ∀ᶠ s in 𝓝 (0 : Fin (L + 2) → ℝ), Fc L W (Gam L W s) = Fc L W 0 := by
    filter_upwards [hV] with s hs
    unfold Fc
    rw [gatesOf_Gam L W hW s hs, gatesOf_zero, gauge_coeff]
  have key := RigidCore.fibre_param_mem V hV (Fc L W) (Gam L W) _ _ hF hΓ (Gam_zero L W hW) hinv hsurj hinj hdim
  -- pull back to the gates
  have hpull : ∀ᶠ G in 𝓝 (ofG W), Fc L W (Th L W G) = Fc L W 0 → ∃ s ∈ V, Th L W G = Gam L W s := by
    have ht := (Th_cont L W).tendsto (ofG W)
    rw [Th_zero L W hW] at ht
    exact ht.eventually key
  have hpos : ∀ᶠ G in 𝓝 (ofG W), ∀ i, 0 < ((star (W i) * toG G i) 0 0).re := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun G : GV L => ((star (W i) * toG G i) 0 0).re :=
      (RigidSmooth.re_cd (n := 1) (mat_mul_cd (A := fun _ => star (W i)) (B := fun G : GV L => toG G i)
        (fun _ _ => contDiff_const) (fun a b => entry_cd L i a b) 0 0)).continuous
    have h0 : 0 < ((star (W i) * toG (ofG W) i) 0 0).re := by
      rw [toG_ofG, left_inv (hW i), one_re]; exact one_pos
    exact (hc.tendsto (ofG W)).eventually_const_lt h0
  refine ⟨_, hpull.and hpos, ?_⟩
  intro W' hW' hU hf
  obtain ⟨h1, h2⟩ := hU
  have h2' : ∀ i, 0 < ((star (W i) * W' i) 0 0).re := by
    intro i; have := h2 i; rwa [toG_ofG] at this
  have hg : gatesOf L W (Th L W (ofG W')) = W' := Th_spec L W W' hW hW' h2'
  have hFeq : Fc L W (Th L W (ofG W')) = Fc L W 0 := by
    unfold Fc
    rw [hg, gatesOf_zero]
    unfold gateCoeffVec
    rw [show gateModel L 1 W' = gateModel L 1 W from funext hf]
  obtain ⟨s, hsV, hs⟩ := h1 hFeq
  refine ⟨s, ?_⟩
  rw [← hg, hs, gatesOf_Gam L W hW s hsV]

end RigidMain
