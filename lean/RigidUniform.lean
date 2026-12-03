/-
RigidUniform.lean — Theorem 4.1 (rigidity), second part (uniform version), for the paper's circuit (round 1, 20 Nov 2026; written by Claude).

Paper (Theorem 4.1 (rigidity)): "... Hence, near W, the matrix JJ^⊤ and the singular values of J depend on the gates only through the function
they realise."  Formalised as:
  * `rigid_uniform`     there is a neighbourhood U of W such that any two SU(2) gate tuples in U that realise the same function have
                        the same JJ^⊤;
  * `rigid_uniform_charpoly`   hence the same characteristic polynomial of JJ^⊤, i.e. the same singular values of J (the singular
                        values are the square roots of the eigenvalues of JJ^⊤);
  * `gram_fun_of_coeff` (the appendix's "JJ^⊤ a function of c") near W, JJ^⊤ = Φ(c) for a single function Φ of the coefficients.

The fibre version (`RigidMain.rigid_fibre`) only covers gates in the fibre of W itself. Proof of the uniform version:
  1. full rank and the axis condition hold on a neighbourhood of W (`rank_eventually`: det(JJ^⊤) ≠ 0 is open, J is continuous in the
     gates via `gateJ_col`; `axis_eventually`: both axis conditions are closed);
  2. at every such point the fibre version applies (`rigid_fibre_c`, the coefficient form of `rigid_fibre`), so JJ^⊤ is locally
     constant along fibres (`RigidCov.cov_gram`);
  3. in the implicit-function chart of the coefficient map, the fibres near W are images of balls, hence connected, so JJ^⊤ is
     constant on each of them (`slice_const`).
-/
import Mathlib
import PhaseLocking
import RigidCore
import RigidChart
import RigidSmooth
import RigidGauge
import RigidOrbit
import RigidA11
import RigidMain
import RigidCov

open Matrix Filter Topology RigidGauge RigidOrbit RigidSmooth

noncomputable section

namespace RigidUniform

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable (L : ℕ)

/-- All gates in SU(2). -/
abbrev SUg (W : Gates L 1 (Fin 2)) : Prop := ∀ i, W i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The Gram matrix `J Jᵀ`. -/
def gram (W : Gates L 1 (Fin 2)) : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ := gateJ L 1 W * (gateJ L 1 W)ᵀ

/-! ## The fibre version with equal coefficients as hypothesis -/

theorem rigid_fibre_c (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W' : Gates L 1 (Fin 2), SUg L W' → ofG W' ∈ U →
      gateCoeffVec L 1 W' = gateCoeffVec L 1 W → ∃ s : Fin (L + 2) → ℝ, W' = RigidGauge.gauge L s W := by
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
  let V : Set (Fin (L + 2) → ℝ) := {s | ∀ i, 0 < ((star (W i) * RigidGauge.gauge L s W i) 0 0).re}
  have hV : V ∈ 𝓝 (0 : Fin (L + 2) → ℝ) := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun s : Fin (L + 2) → ℝ => ((star (W i) * RigidGauge.gauge L s W i) 0 0).re :=
      (RigidSmooth.re_cd (n := 1) (mat_mul_cd (A := fun _ => star (W i))
        (B := fun s : Fin (L + 2) → ℝ => RigidGauge.gauge L s W i) (fun _ _ => contDiff_const)
        (fun a b => gauge_cd L W i a b) 0 0)).continuous
    have h0 : 0 < ((star (W i) * RigidGauge.gauge L 0 W i) 0 0).re := by
      rw [gauge_zero, RigidMain.left_inv (hW i), RigidMain.one_re]; exact one_pos
    exact (hc.tendsto (0 : Fin (L + 2) → ℝ)).eventually_const_lt h0
  have hinv : ∀ᶠ s in 𝓝 (0 : Fin (L + 2) → ℝ), Fc L W (Gam L W s) = Fc L W 0 := by
    filter_upwards [hV] with s hs
    unfold Fc
    rw [RigidMain.gatesOf_Gam L W hW s hs, gatesOf_zero, gauge_coeff]
  have key := RigidCore.fibre_param_mem V hV (Fc L W) (Gam L W) _ _ hF hΓ (Gam_zero L W hW) hinv hsurj hinj hdim
  have hpull : ∀ᶠ G in 𝓝 (ofG W), Fc L W (RigidMain.Th L W G) = Fc L W 0 →
      ∃ s ∈ V, RigidMain.Th L W G = Gam L W s := by
    have ht := (RigidMain.Th_cont L W).tendsto (ofG W)
    rw [RigidMain.Th_zero L W hW] at ht
    exact ht.eventually key
  have hpos : ∀ᶠ G in 𝓝 (ofG W), ∀ i, 0 < ((star (W i) * toG G i) 0 0).re := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun G : GV L => ((star (W i) * toG G i) 0 0).re :=
      (RigidSmooth.re_cd (n := 1) (mat_mul_cd (A := fun _ => star (W i)) (B := fun G : GV L => toG G i)
        (fun _ _ => contDiff_const) (fun a b => entry_cd L i a b) 0 0)).continuous
    have h0 : 0 < ((star (W i) * toG (ofG W) i) 0 0).re := by
      rw [toG_ofG, RigidMain.left_inv (hW i), RigidMain.one_re]; exact one_pos
    exact (hc.tendsto (ofG W)).eventually_const_lt h0
  refine ⟨_, hpull.and hpos, ?_⟩
  intro W' hW' hU hc
  obtain ⟨h1, h2⟩ := hU
  have h2' : ∀ i, 0 < ((star (W i) * W' i) 0 0).re := by
    intro i; have := h2 i; rwa [toG_ofG] at this
  have hg : gatesOf L W (RigidMain.Th L W (ofG W')) = W' := RigidMain.Th_spec L W W' hW hW' h2'
  have hFeq : Fc L W (RigidMain.Th L W (ofG W')) = Fc L W 0 := by
    unfold Fc
    rw [hg, gatesOf_zero, hc]
  obtain ⟨s, hsV, hs⟩ := h1 hFeq
  refine ⟨s, ?_⟩
  rw [← hg, hs, RigidMain.gatesOf_Gam L W hW s hsV]

/-! ## Step 1a: full rank is an open condition -/

/-- `rank A = n` iff `det (A Aᵀ) ≠ 0`. -/
lemma rank_iff_det {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix (Fin n) m ℝ) :
    A.rank = n ↔ (A * Aᵀ).det ≠ 0 := by
  have hr : (A * Aᵀ).rank = A.rank := Matrix.rank_self_mul_transpose A
  rw [← hr]
  constructor
  · intro h
    have htop : LinearMap.range (A * Aᵀ).mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      rw [Matrix.rank] at h
      exact h
    have hs : Function.Surjective (A * Aᵀ).mulVec := LinearMap.range_eq_top.mp htop
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)).ne_zero
  · intro h
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)), Fintype.card_fin]

/-- `J` is continuous in the gate entries. -/
lemma gateJ_cont : Continuous fun g : GV L => gateJ L 1 (toG g) := by
  have hD : Continuous fun g : GV L => fderiv ℝ (Phi L) g := (Phi_cd L (n := 1)).continuous_fderiv one_ne_zero
  refine continuous_matrix fun r j => ?_
  have e : (fun g : GV L => gateJ L 1 (toG g) r j) = fun g => fderiv ℝ (Phi L) g
      (Function.update (0 : GV L) (j.1, j.2.1) (fun a b => (toG g (j.1, j.2.1) * (Complex.I • pauli j.2.2)) a b)) r := by
    funext g
    have h := congrFun (gateJ_col L (toG g) j) r
    have hg : ofG (toG g) = g := rfl
    rw [hg] at h
    exact h
  rw [e]
  have hm : Continuous fun g : GV L => (fun a b => (toG g (j.1, j.2.1) * (Complex.I • pauli j.2.2)) a b) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Matrix.mul_apply, toG_apply]
    refine continuous_finset_sum _ fun c _ => ?_
    have h3 : Continuous fun g : GV L => g (j.1, j.2.1) a c :=
      (continuous_apply c).comp ((continuous_apply a).comp (continuous_apply (j.1, j.2.1)))
    exact h3.mul continuous_const
  have hv : Continuous fun g : GV L =>
      Function.update (0 : GV L) (j.1, j.2.1) (fun a b => (toG g (j.1, j.2.1) * (Complex.I • pauli j.2.2)) a b) :=
    continuous_const.update (j.1, j.2.1) hm
  exact (continuous_apply r).comp (hD.clm_apply hv)

lemma rank_eventually (W : Gates L 1 (Fin 2)) (hrank : (gateJ L 1 W).rank = 2 * L + 1) :
    ∀ᶠ g in 𝓝 (ofG W), (gateJ L 1 (toG g)).rank = 2 * L + 1 := by
  have hc : Continuous fun g : GV L => (gateJ L 1 (toG g) * (gateJ L 1 (toG g))ᵀ).det :=
    ((gateJ_cont L).matrix_mul (gateJ_cont L).matrix_transpose).matrix_det
  have h0 : (gateJ L 1 (toG (ofG W)) * (gateJ L 1 (toG (ofG W)))ᵀ).det ≠ 0 := by
    rw [toG_ofG]; exact (rank_iff_det _).mp hrank
  filter_upwards [(hc.tendsto (ofG W)).eventually_ne h0] with g hg
  exact (rank_iff_det _).mpr hg

/-! ## Step 1b: the axis condition is open -/

lemma input_iff (v : Fin 2 → ℂ) : (∃ c : ℂ, pauli 0 *ᵥ v = c • v) ↔ v 0 ^ 2 = v 1 ^ 2 := by
  have hX : ∀ u : Fin 2 → ℂ, pauli 0 *ᵥ u = ![u 1, u 0] := by
    intro u; funext k; fin_cases k <;> simp [pauli, pauli1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨c, hc⟩
    rw [hX] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linear_combination v 0 * h1 - v 1 * h0
  · intro h
    have hf : (v 0 - v 1) * (v 0 + v 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · refine ⟨1, ?_⟩
      rw [hX]; funext k
      fin_cases k <;> simp <;> first | linear_combination h' | linear_combination -h'
    · refine ⟨-1, ?_⟩
      rw [hX]; funext k
      fin_cases k <;> simp <;> linear_combination h'

lemma toG_cont (i : Fin (L + 1) × Fin 1) : Continuous fun g : GV L => toG g i :=
  continuous_matrix fun a b => by
    simp only [toG_apply]
    exact (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i))

lemma input_closed : IsClosed {g : GV L | RigidA11.InputOnAxis L (toG g)} := by
  have e : {g : GV L | RigidA11.InputOnAxis L (toG g)} = {g | g (0, 0) 0 0 ^ 2 = g (0, 0) 1 0 ^ 2} := by
    ext g
    simp only [Set.mem_setOf_eq, RigidA11.InputOnAxis]
    rw [input_iff]
    have h0 : (toG g (0, 0) *ᵥ ![1, 0]) 0 = g (0, 0) 0 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (toG g (0, 0) *ᵥ ![1, 0]) 1 = g (0, 0) 1 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
  rw [e]
  exact isClosed_eq (((continuous_apply 0).comp ((continuous_apply 0).comp (continuous_apply (0, 0)))).pow 2)
    (((continuous_apply 0).comp ((continuous_apply 1).comp (continuous_apply (0, 0)))).pow 2)

lemma readout_closed : IsClosed {g : GV L | RigidA11.ReadoutOnAxis L (toG g)} := by
  have hs : Continuous fun g : GV L => star (toG g (Fin.last L, 0)) := by
    exact (toG_cont L _).star
  have hc : Continuous fun g : GV L => star (toG g (Fin.last L, 0)) * pauli 2 * toG g (Fin.last L, 0) :=
    (hs.matrix_mul continuous_const).matrix_mul (toG_cont L _)
  have e : {g : GV L | RigidA11.ReadoutOnAxis L (toG g)} =
      {g | star (toG g (Fin.last L, 0)) * pauli 2 * toG g (Fin.last L, 0) = pauli 0} ∪
        {g | star (toG g (Fin.last L, 0)) * pauli 2 * toG g (Fin.last L, 0) = -pauli 0} := by
    ext g; exact Iff.rfl
  rw [e]
  exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)

lemma axis_eventually (W : Gates L 1 (Fin 2)) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∀ᶠ g in 𝓝 (ofG W), ¬ (RigidA11.InputOnAxis L (toG g) ∧ RigidA11.ReadoutOnAxis L (toG g)) := by
  rcases not_and_or.mp hax with h | h
  · have hm : ofG W ∈ {g : GV L | RigidA11.InputOnAxis L (toG g)}ᶜ := by simpa using h
    filter_upwards [(input_closed L).isOpen_compl.mem_nhds hm] with g hg hg'
    exact hg hg'.1
  · have hm : ofG W ∈ {g : GV L | RigidA11.ReadoutOnAxis L (toG g)}ᶜ := by simpa using h
    filter_upwards [(readout_closed L).isOpen_compl.mem_nhds hm] with g hg hg'
    exact hg hg'.2

/-! ## The chart around W, everywhere -/

lemma gatesOf_cont (W : Gates L 1 (Fin 2)) : Continuous fun p : SIdx L 1 → ℝ => ofG (gatesOf L W p) := by
  have hq : ∀ (i : Fin (L + 1) × Fin 1) (k : Fin 3), Continuous fun p : SIdx L 1 → ℝ => p (i.1, i.2, k) :=
    fun i k => continuous_apply (i.1, i.2, k)
  have hqC : ∀ (i : Fin (L + 1) × Fin 1) (k : Fin 3), Continuous fun p : SIdx L 1 → ℝ => ((p (i.1, i.2, k) : ℝ) : ℂ) :=
    fun i k => Complex.continuous_ofReal.comp (hq i k)
  have hs : ∀ i : Fin (L + 1) × Fin 1, Continuous fun p : SIdx L 1 → ℝ =>
      ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ) := by
    intro i
    have hn : Continuous fun p : SIdx L 1 → ℝ => 1 - RigidChart.nsq (fun k => p (i.1, i.2, k)) := by
      unfold RigidChart.nsq
      exact continuous_const.sub ((((hq i 0).pow 2).add ((hq i 1).pow 2)).add ((hq i 2).pow 2))
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hn)
  have hchi : ∀ (i : Fin (L + 1) × Fin 1) (a b : Fin 2),
      Continuous fun p : SIdx L 1 → ℝ => RigidChart.chi (fun k => p (i.1, i.2, k)) a b := by
    intro i a b
    fin_cases a <;> fin_cases b
    · show Continuous fun p : SIdx L 1 → ℝ => ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ) +
        Complex.I * ((p (i.1, i.2, 2) : ℝ) : ℂ)
      exact (hs i).add (continuous_const.mul (hqC i 2))
    · show Continuous fun p : SIdx L 1 → ℝ => ((p (i.1, i.2, 1) : ℝ) : ℂ) + Complex.I * ((p (i.1, i.2, 0) : ℝ) : ℂ)
      exact (hqC i 1).add (continuous_const.mul (hqC i 0))
    · show Continuous fun p : SIdx L 1 → ℝ => -((p (i.1, i.2, 1) : ℝ) : ℂ) + Complex.I * ((p (i.1, i.2, 0) : ℝ) : ℂ)
      exact (hqC i 1).neg.add (continuous_const.mul (hqC i 0))
    · show Continuous fun p : SIdx L 1 → ℝ => ((Real.sqrt (1 - RigidChart.nsq (fun k => p (i.1, i.2, k))) : ℝ) : ℂ) -
        Complex.I * ((p (i.1, i.2, 2) : ℝ) : ℂ)
      exact (hs i).sub (continuous_const.mul (hqC i 2))
  refine continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => ?_
  have e : (fun p : SIdx L 1 → ℝ => ofG (gatesOf L W p) i a b) =
      fun p => W i a 0 * RigidChart.chi (fun k => p (i.1, i.2, k)) 0 b +
        W i a 1 * RigidChart.chi (fun k => p (i.1, i.2, k)) 1 b := by
    funext p; simp [ofG, gatesOf, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact (continuous_const.mul (hchi i 0 b)).add (continuous_const.mul (hchi i 1 b))

lemma gatesOf_mem (W : Gates L 1 (Fin 2)) (hW : SUg L W) (θ : SIdx L 1 → ℝ)
    (hθ : ∀ i : Fin (L + 1) × Fin 1, RigidChart.nsq (fun k => θ (i.1, i.2, k)) < 1) : SUg L (gatesOf L W θ) := by
  intro i
  show W i * RigidChart.chi (fun k => θ (i.1, i.2, k)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  exact mul_mem (hW i) (RigidChart.chi_mem _ (hθ i).le)

/-- The points of the chart where the fibre version applies. -/
abbrev good (W : Gates L 1 (Fin 2)) (θ : SIdx L 1 → ℝ) : Prop :=
  (∀ i : Fin (L + 1) × Fin 1, RigidChart.nsq (fun k => θ (i.1, i.2, k)) < 1) ∧
    (gateJ L 1 (gatesOf L W θ)).rank = 2 * L + 1 ∧
    ¬ (RigidA11.InputOnAxis L (gatesOf L W θ) ∧ RigidA11.ReadoutOnAxis L (gatesOf L W θ))

lemma good_eventually (W : Gates L 1 (Fin 2)) (hrank : (gateJ L 1 W).rank = 2 * L + 1)
    (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∀ᶠ θ in 𝓝 (0 : SIdx L 1 → ℝ), good L W θ := by
  have hn : ∀ᶠ θ in 𝓝 (0 : SIdx L 1 → ℝ), ∀ i : Fin (L + 1) × Fin 1, RigidChart.nsq (fun k => θ (i.1, i.2, k)) < 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun θ : SIdx L 1 → ℝ => RigidChart.nsq (fun k => θ (i.1, i.2, k)) := by
      unfold RigidChart.nsq
      exact (((continuous_apply (i.1, i.2, (0 : Fin 3))).pow 2).add ((continuous_apply (i.1, i.2, (1 : Fin 3))).pow 2)).add
        ((continuous_apply (i.1, i.2, (2 : Fin 3))).pow 2)
    have h0 : RigidChart.nsq (fun k => (0 : SIdx L 1 → ℝ) (i.1, i.2, k)) < 1 := by simp [RigidChart.nsq]
    exact (hc.tendsto 0).eventually_lt_const h0
  have hgt := (gatesOf_cont L W).tendsto 0
  rw [gatesOf_zero] at hgt
  have hr := hgt.eventually (rank_eventually L W hrank)
  have ha := hgt.eventually (axis_eventually L W hax)
  filter_upwards [hn, hr, ha] with θ h1 h2 h3
  rw [toG_ofG] at h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## Step 2: JJᵀ is locally constant along fibres at good points -/

lemma inv_local {α : Type*} (Q : Gates L 1 (Fin 2) → α) (hQ : ∀ (s : Fin (L + 2) → ℝ) (W' : Gates L 1 (Fin 2)), Q (RigidGauge.gauge L s W') = Q W')
    (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L) (θ : SIdx L 1 → ℝ) (hθ : good L W θ) :
    ∀ᶠ θ' in 𝓝 θ, good L W θ' → Fc L W θ' = Fc L W θ → Q (gatesOf L W θ') = Q (gatesOf L W θ) := by
  obtain ⟨hn, hr, ha⟩ := hθ
  obtain ⟨U, hU, hprop⟩ := rigid_fibre_c L (gatesOf L W θ) (gatesOf_mem L W hW θ hn) hL hr ha
  filter_upwards [(gatesOf_cont L W).continuousAt.preimage_mem_nhds hU] with θ' hθ' hg hF
  obtain ⟨s, hs⟩ := hprop (gatesOf L W θ') (gatesOf_mem L W hW θ' hg.1) hθ' hF
  rw [hs]
  exact hQ s (gatesOf L W θ)

/-! ## Step 3: the fibres near W are connected -/

theorem inv_slice_const {α : Type*} (Q : Gates L 1 (Fin 2) → α) (hQ : ∀ (s : Fin (L + 2) → ℝ) (W' : Gates L 1 (Fin 2)), Q (RigidGauge.gauge L s W') = Q W')
    (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ N ∈ 𝓝 (0 : SIdx L 1 → ℝ), ∀ θ₁ ∈ N, ∀ θ₂ ∈ N, Fc L W θ₁ = Fc L W θ₂ →
      Q (gatesOf L W θ₁) = Q (gatesOf L W θ₂) := by
  have hGd := good_eventually L W hrank hax
  have hrange : LinearMap.range ((fderiv ℝ (Fc L W) 0 : (SIdx L 1 → ℝ) →ₗ[ℝ] (Fin (2 * L + 1) → ℝ))) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact (DF_surj_iff L W).mpr hrank
  -- the implicit-function chart: e θ = (F θ, kernel coordinate)
  let e := (F_strict L W).implicitToOpenPartialHomeomorph (Fc L W) (fderiv ℝ (Fc L W) 0) hrange
  have hfst : ∀ θ, (e θ).1 = Fc L W θ := by
    intro θ
    first
    | exact (F_strict L W).implicitToOpenPartialHomeomorph_fst (Fc L W) (fderiv ℝ (Fc L W) 0) hrange θ
    | exact (F_strict L W).implicitToOpenPartialHomeomorph_fst hrange θ
  have h0 : (0 : SIdx L 1 → ℝ) ∈ e.source := by
    first
    | exact (F_strict L W).mem_implicitToOpenPartialHomeomorph_source (Fc L W) (fderiv ℝ (Fc L W) 0) hrange
    | exact (F_strict L W).mem_implicitToOpenPartialHomeomorph_source hrange
  -- a ball around e 0 inside the image of the good points
  have hs : e.source ∩ {θ | good L W θ} ∈ 𝓝 (0 : SIdx L 1 → ℝ) := Filter.inter_mem (e.open_source.mem_nhds h0) hGd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.image_mem_nhds h0 hs)
  have hgood : ∀ θ ∈ e.source, e θ ∈ Metric.ball (e 0) ε → good L W θ := by
    intro θ hθ hb
    obtain ⟨θ', ⟨hθ's, hθ'G⟩, he⟩ := hball hb
    have : θ' = θ := e.injOn hθ's hθ he
    rw [← this]; exact hθ'G
  have htarget : ∀ q ∈ Metric.ball (e 0) ε, q ∈ e.target := by
    intro q hq
    obtain ⟨θ', ⟨hs', _⟩, rfl⟩ := hball hq
    exact e.map_source hs'
  have hbp : ∀ q, q ∈ Metric.ball (e 0) ε ↔ q.1 ∈ Metric.ball (e 0).1 ε ∧ q.2 ∈ Metric.ball (e 0).2 ε := by
    intro q
    have h := ball_prod_same (e 0).1 (e 0).2 ε
    rw [Prod.mk.eta] at h
    rw [← h, Set.mem_prod]
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e 0) ε,
    Filter.inter_mem (e.open_source.mem_nhds h0) ((e.continuousAt h0).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_⟩
  rintro θ₁ ⟨h1s, h1b⟩ θ₂ ⟨h2s, h2b⟩ hF12
  -- the slice through θ₁: the image of {F θ₁} × ball
  let D : Set ((Fin (2 * L + 1) → ℝ) × _) := ({Fc L W θ₁} : Set (Fin (2 * L + 1) → ℝ)) ×ˢ Metric.ball (e 0).2 ε
  have hDb : ∀ p ∈ D, p ∈ Metric.ball (e 0) ε := by
    rintro p ⟨hp1, hp2⟩
    rw [hbp]
    refine ⟨?_, hp2⟩
    rw [Set.mem_singleton_iff.mp hp1, ← hfst θ₁]
    exact ((hbp _).mp h1b).1
  let T := e.symm '' D
  have hT : ∀ y ∈ T, y ∈ e.source ∧ e y ∈ Metric.ball (e 0) ε ∧ Fc L W y = Fc L W θ₁ := by
    rintro y ⟨p, hp, rfl⟩
    have hpt := htarget p (hDb p hp)
    refine ⟨e.map_target hpt, ?_, ?_⟩
    · rw [e.right_inv hpt]; exact hDb p hp
    · rw [← hfst, e.right_inv hpt]; exact Set.mem_singleton_iff.mp hp.1
  have hTc : IsPreconnected T := by
    have hP : IsPreconnected D := isPreconnected_singleton.prod (convex_ball _ _).isPreconnected
    exact hP.image _ (e.continuousOn_symm.mono fun p hp => htarget p (hDb p hp))
  have h1T : θ₁ ∈ T := by
    refine ⟨e θ₁, ⟨Set.mem_singleton_iff.mpr (hfst θ₁), ((hbp _).mp h1b).2⟩, e.left_inv h1s⟩
  have h2T : θ₂ ∈ T := by
    refine ⟨e θ₂, ⟨Set.mem_singleton_iff.mpr ((hfst θ₂).trans hF12.symm), ((hbp _).mp h2b).2⟩, e.left_inv h2s⟩
  refine hTc.induction₂' (fun x y => Q (gatesOf L W x) = Q (gatesOf L W y)) ?_ ?_ h1T h2T
  · intro x hx
    have hxG : good L W x := hgood x (hT x hx).1 (hT x hx).2.1
    filter_upwards [nhdsWithin_le_nhds (inv_local L Q hQ W hW hL x hxG), self_mem_nhdsWithin] with y hy hyT
    have h := hy (hgood y (hT y hyT).1 (hT y hyT).2.1) ((hT y hyT).2.2.trans (hT x hx).2.2.symm)
    exact ⟨h.symm, h⟩
  · intro x y z _ _ _ h1 h2
    exact h1.trans h2

/-! ## Theorem 4.1 (rigidity), second part -/

/-- Coefficient form, for any gauge-invariant quantity `Q`: near `W`, SU(2) gates with the same coefficients have the same `Q`. -/
theorem inv_uniform_c {α : Type*} (Q : Gates L 1 (Fin 2) → α) (hQ : ∀ (s : Fin (L + 2) → ℝ) (W' : Gates L 1 (Fin 2)), Q (RigidGauge.gauge L s W') = Q W')
    (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W₁ W₂ : Gates L 1 (Fin 2), SUg L W₁ → SUg L W₂ → ofG W₁ ∈ U → ofG W₂ ∈ U →
      gateCoeffVec L 1 W₁ = gateCoeffVec L 1 W₂ → Q W₁ = Q W₂ := by
  obtain ⟨N, hN, hconst⟩ := inv_slice_const L Q hQ W hW hL hrank hax
  have hpull : ∀ᶠ G in 𝓝 (ofG W), RigidMain.Th L W G ∈ N := by
    have ht := (RigidMain.Th_cont L W).tendsto (ofG W)
    rw [RigidMain.Th_zero L W hW] at ht
    exact ht hN
  have hpos : ∀ᶠ G in 𝓝 (ofG W), ∀ i, 0 < ((star (W i) * toG G i) 0 0).re := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous fun G : GV L => ((star (W i) * toG G i) 0 0).re :=
      (RigidSmooth.re_cd (n := 1) (mat_mul_cd (A := fun _ => star (W i)) (B := fun G : GV L => toG G i)
        (fun _ _ => contDiff_const) (fun a b => entry_cd L i a b) 0 0)).continuous
    have h0 : 0 < ((star (W i) * toG (ofG W) i) 0 0).re := by
      rw [toG_ofG, RigidMain.left_inv (hW i), RigidMain.one_re]; exact one_pos
    exact (hc.tendsto (ofG W)).eventually_const_lt h0
  refine ⟨_, hpull.and hpos, ?_⟩
  rintro W₁ W₂ h1 h2 ⟨hN1, hp1⟩ ⟨hN2, hp2⟩ hc
  have hp1' : ∀ i, 0 < ((star (W i) * W₁ i) 0 0).re := by
    intro i; have := hp1 i; rwa [toG_ofG] at this
  have hp2' : ∀ i, 0 < ((star (W i) * W₂ i) 0 0).re := by
    intro i; have := hp2 i; rwa [toG_ofG] at this
  have g1 := RigidMain.Th_spec L W W₁ hW h1 hp1'
  have g2 := RigidMain.Th_spec L W W₂ hW h2 hp2'
  have hF : Fc L W (RigidMain.Th L W (ofG W₁)) = Fc L W (RigidMain.Th L W (ofG W₂)) := by
    unfold Fc; rw [g1, g2, hc]
  have := hconst _ hN1 _ hN2 hF
  rwa [g1, g2] at this

lemma gram_gauge (s : Fin (L + 2) → ℝ) (W' : Gates L 1 (Fin 2)) : gram L (RigidGauge.gauge L s W') = gram L W' :=
  RigidCov.cov_gram L s W'

/-- `J Jᵀ` is constant on the fibres near `W`, in chart coordinates. -/
theorem slice_const (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ N ∈ 𝓝 (0 : SIdx L 1 → ℝ), ∀ θ₁ ∈ N, ∀ θ₂ ∈ N, Fc L W θ₁ = Fc L W θ₂ →
      gram L (gatesOf L W θ₁) = gram L (gatesOf L W θ₂) :=
  inv_slice_const L (gram L) (gram_gauge L) W hW hL hrank hax

/-- Coefficient form: near `W`, SU(2) gates with the same coefficients have the same `J Jᵀ`. -/
theorem rigid_uniform_c (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W₁ W₂ : Gates L 1 (Fin 2), SUg L W₁ → SUg L W₂ → ofG W₁ ∈ U → ofG W₂ ∈ U →
      gateCoeffVec L 1 W₁ = gateCoeffVec L 1 W₂ → gram L W₁ = gram L W₂ :=
  inv_uniform_c L (gram L) (gram_gauge L) W hW hL hrank hax

/-- **Theorem 4.1 (rigidity), second part.** Near `W`, `J Jᵀ` depends on the gates only through the function they realise. -/
theorem rigid_uniform (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W₁ W₂ : Gates L 1 (Fin 2), SUg L W₁ → SUg L W₂ → ofG W₁ ∈ U → ofG W₂ ∈ U →
      (∀ x, gateModel L 1 W₁ x = gateModel L 1 W₂ x) → gram L W₁ = gram L W₂ := by
  obtain ⟨U, hU, h⟩ := rigid_uniform_c L W hW hL hrank hax
  refine ⟨U, hU, fun W₁ W₂ h1 h2 hU1 hU2 hf => h W₁ W₂ h1 h2 hU1 hU2 ?_⟩
  unfold gateCoeffVec
  rw [show gateModel L 1 W₁ = gateModel L 1 W₂ from funext hf]

/-- The singular values of `J` (square roots of the eigenvalues of `J Jᵀ`) likewise. -/
theorem rigid_uniform_charpoly (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W₁ W₂ : Gates L 1 (Fin 2), SUg L W₁ → SUg L W₂ → ofG W₁ ∈ U → ofG W₂ ∈ U →
      (∀ x, gateModel L 1 W₁ x = gateModel L 1 W₂ x) → (gram L W₁).charpoly = (gram L W₂).charpoly := by
  obtain ⟨U, hU, h⟩ := rigid_uniform L W hW hL hrank hax
  exact ⟨U, hU, fun W₁ W₂ h1 h2 hU1 hU2 hf => by rw [h W₁ W₂ h1 h2 hU1 hU2 hf]⟩

/-- Near `W`, `J Jᵀ` is a function of the coefficient vector `c`. -/
theorem gram_fun_of_coeff (W : Gates L 1 (Fin 2)) (hW : SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∃ Φ : (Fin (2 * L + 1) → ℝ) → Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ,
      ∀ W' : Gates L 1 (Fin 2), SUg L W' → ofG W' ∈ U → gram L W' = Φ (gateCoeffVec L 1 W') := by
  classical
  obtain ⟨U, hU, h⟩ := rigid_uniform_c L W hW hL hrank hax
  refine ⟨U, hU, fun c => if hc : ∃ W'' : Gates L 1 (Fin 2), SUg L W'' ∧ ofG W'' ∈ U ∧ gateCoeffVec L 1 W'' = c
    then gram L hc.choose else 0, ?_⟩
  intro W' hW' hU'
  have hex : ∃ W'' : Gates L 1 (Fin 2), SUg L W'' ∧ ofG W'' ∈ U ∧ gateCoeffVec L 1 W'' = gateCoeffVec L 1 W' :=
    ⟨W', hW', hU', rfl⟩
  dsimp only
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact h W' _ hW' h1 hU' h2 h3.symm

end RigidUniform
