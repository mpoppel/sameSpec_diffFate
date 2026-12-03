/-
NoFlipJ.lean — the columns of J in terms of the path sums (round 1, 23 Nov 2026; written by Claude). Groundwork for Proposition A.16
at the level of the rows of J.

The rows of J (`gateJ`, Definition 3.2) are derivatives of the real coefficient vector `gateCoeffVec` of the paper's circuit along
the Lie coordinates of the gates; the frequency statements of Proposition A.16 are about the path sums `PathStructure.coeff` of the
circuit written in the encoding frame (`PathStructure.reframe`). Here:

  * `P_eq_circRX`, `gateModel_eq_fRX`   the circuit of `PhaseLocking` (`gateModel`, one gate per block) is the paper's circuit of
                                        `FrameLink` (`fRX`);
  * `realRep_congr`, `coeffVec_link`    its real coefficient vector is `realRep` of the path sums of the reframed circuit;
  * `lieCurve_eq`                       U exp(isP) = cos s · U + sin s · U(iP);
  * `fr`, `reframe_update'`, `fr_lin`   changing gate l of the paper's circuit changes gate l of the reframed circuit by the linear
                                        frame map `fr l` (V ↦ V H, H V or H V H);
  * `coeff_cs`                          coeff ω (W_l → a W_l + b G) = a² coeff ω + a b dcoeff ω + b² ddcoeff ω for real a, b;
  * `coeff_cs_hasDerivAt`, `realRep_hasDerivAt`
  * `gateJ_eq_dcoeff`                   **column j = (l, P) of J is `realRep` of the first-order path sums `dcoeff` for the
                                        perturbation G = fr l (V_l · iP) of gate l of the reframed circuit.**
-/
import Mathlib
import PhaseLocking
import PathStructure
import NoFlipBook
import FrameLink
import FrameLink2
import RigidSmooth
import RigidGauge

open Matrix Finset

noncomputable section

namespace NoFlipJ

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The two descriptions of the circuit agree -/

theorem P_eq_circRX (x : ℝ) : ∀ (L : ℕ) (V : Fin (L + 1) → M2), RigidGauge.P x L V = PathStructure.circRX L V x
  | 0, _ => rfl
  | L + 1, V => by
    show V (Fin.last (L + 1)) * RXm x * RigidGauge.P x L (fun i => V (Fin.castSucc i)) =
      V (Fin.last (L + 1)) * PathStructure.RXm x * PathStructure.circRX L (fun i => V (Fin.castSucc i)) x
    rw [P_eq_circRX x L]
    rfl

lemma ip_Zm_re (u : Fin 2 → ℂ) : (ip u (Zm *ᵥ u)).re = ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 := by
  rw [RigidGauge.Zm_mulVec]
  simp [ip, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  try ring

theorem gateModel_eq_fRX (L : ℕ) (V : Fin (L + 1 + 1) → M2) (x : ℝ) :
    gateModel (L + 1) 1 (fun i => V i.1) x = FrameLink.fRX L V x := by
  unfold gateModel
  rw [RigidGauge.gateState_eq (L + 1), P_eq_circRX, ip_Zm_re]
  unfold FrameLink.fRX
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma realRep_congr (L : ℕ) (c d : ℤ → ℂ) (h : ∀ m ∈ Finset.Icc (-(L : ℤ)) L, c m = d m) :
    realRep L c = realRep L d := by
  funext r
  have hr := r.isLt
  unfold realRep
  split_ifs
  · rw [h 0 (by simp)]
  · rw [h _ (by rw [Finset.mem_Icc]; constructor <;> omega)]
  · rw [h _ (by rw [Finset.mem_Icc]; constructor <;> omega)]

/-- **The real coefficient vector of the paper's circuit is `realRep` of the path sums of the reframed circuit.** -/
theorem coeffVec_link (L : ℕ) (V : Fin (L + 1 + 1) → M2) :
    gateCoeffVec (L + 1) 1 (fun i => V i.1) =
      realRep (L + 1) (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L V) ω) := by
  unfold gateCoeffVec
  apply realRep_congr
  intro m hm
  refine realFourierCoeff_of_trig (L + 1) _ _ (fun x => ?_) m hm
  rw [gateModel_eq_fRX, FrameLink.fRX_fourier]
  rfl

/-! ## Lie curves and the frame map -/

lemma lieCurve_eq (U P : M2) (s : ℝ) :
    lieCurve U P s = (Real.cos s : ℂ) • U + (Real.sin s : ℂ) • (U * (Complex.I • P)) := by
  ext a b
  simp only [lieCurve, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The frame map of gate `l` (`PathStructure.reframe` gate by gate). -/
def fr (L : ℕ) (l : Fin (L + 1 + 1)) (X : M2) : M2 :=
  if l = Fin.last (L + 1) then X * PathStructure.Hm else if l = 0 then PathStructure.Hm * X else
    PathStructure.Hm * X * PathStructure.Hm

lemma reframe_eq_fr (L : ℕ) (V : Fin (L + 1 + 1) → M2) (l : Fin (L + 1 + 1)) :
    PathStructure.reframe L V l = fr L l (V l) := rfl

lemma reframe_update' (L : ℕ) (V : Fin (L + 1 + 1) → M2) (l : Fin (L + 1 + 1)) (X : M2) :
    PathStructure.reframe L (Function.update V l X) = Function.update (PathStructure.reframe L V) l (fr L l X) := by
  funext m
  by_cases hm : m = l
  · subst hm
    rw [Function.update_self, reframe_eq_fr, Function.update_self]
  · rw [Function.update_of_ne hm, reframe_eq_fr, reframe_eq_fr, Function.update_of_ne hm]

lemma fr_lin (L : ℕ) (l : Fin (L + 1 + 1)) (a b : ℂ) (X Y : M2) :
    fr L l (a • X + b • Y) = a • fr L l X + b • fr L l Y := by
  unfold fr
  split_ifs <;> simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]

/-! ## Path sums along a Lie curve -/

lemma coeff_cs {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G : M2) (ω : ℤ)
    (a b : ℝ) :
    PathStructure.coeff (id : Fin 2 → Fin 2) z s0 (Function.update W l0 ((a : ℂ) • W l0 + (b : ℂ) • G)) ω =
      (a : ℂ) ^ 2 * PathStructure.coeff (id : Fin 2 → Fin 2) z s0 W ω + (a : ℂ) * (b : ℂ) * NoFlipBook.dcoeff z s0 W l0 G ω +
        (b : ℂ) ^ 2 * NoFlipBook.ddcoeff z s0 W l0 G ω := by
  unfold PathStructure.coeff NoFlipBook.dcoeff NoFlipBook.ddcoeff
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  split_ifs
  · unfold PathStructure.term
    simp only [NoFlipBook.amp_update_add, NoFlipBook.amp_update_smul, Function.update_eq_self, map_add, map_mul,
      Complex.conj_ofReal]
    ring
  · simp

lemma coeff_cs_hasDerivAt {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G : M2) (ω : ℤ) :
    HasDerivAt (fun s : ℝ => PathStructure.coeff (id : Fin 2 → Fin 2) z s0
        (Function.update W l0 ((Real.cos s : ℂ) • W l0 + (Real.sin s : ℂ) • G)) ω)
      (NoFlipBook.dcoeff z s0 W l0 G ω) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 := (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 := (Real.hasDerivAt_sin 0).ofReal_comp
  have H := (((hc.mul hc).mul_const (PathStructure.coeff (id : Fin 2 → Fin 2) z s0 W ω)).add
    ((hc.mul hs).mul_const (NoFlipBook.dcoeff z s0 W l0 G ω))).add
    ((hs.mul hs).mul_const (NoFlipBook.ddcoeff z s0 W l0 G ω))
  have hfun : ∀ s : ℝ, PathStructure.coeff (id : Fin 2 → Fin 2) z s0
      (Function.update W l0 ((Real.cos s : ℂ) • W l0 + (Real.sin s : ℂ) • G)) ω =
        (Real.cos s : ℂ) * (Real.cos s : ℂ) * PathStructure.coeff (id : Fin 2 → Fin 2) z s0 W ω +
          (Real.cos s : ℂ) * (Real.sin s : ℂ) * NoFlipBook.dcoeff z s0 W l0 G ω +
          (Real.sin s : ℂ) * (Real.sin s : ℂ) * NoFlipBook.ddcoeff z s0 W l0 G ω := by
    intro s; rw [coeff_cs]; ring
  simp_rw [hfun]
  convert H using 1
  simp [Real.sin_zero, Real.cos_zero]

lemma realRep_hasDerivAt (L : ℕ) (F : ℝ → ℤ → ℂ) (D : ℤ → ℂ) (hF : ∀ ω, HasDerivAt (fun s => F s ω) (D ω) 0)
    (r : Fin (2 * L + 1)) :
    HasDerivAt (fun s => realRep L (F s) r) (realRep L D r) 0 := by
  by_cases h0 : (r : ℕ) = 0
  · simp only [realRep, h0, if_true]
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF 0)
    simpa [Function.comp_def] using this
  · by_cases h1 : (r : ℕ) % 2 = 1
    · simp only [realRep, h0, h1, if_true, if_false]
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF ((((r : ℕ) + 1) / 2 : ℕ) : ℤ))
      simpa [Function.comp_def] using this
    · simp only [realRep, h0, h1, if_false]
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF (((r : ℕ) / 2 : ℕ) : ℤ))
      simpa [Function.comp_def] using this

/-! ## The columns of J -/

lemma perturb_eq (L : ℕ) (V : Fin (L + 1 + 1) → M2) (l : Fin (L + 1 + 1)) (t : Fin 1) (M : M2) :
    perturb (fun i : Fin (L + 1 + 1) × Fin 1 => V i.1) (l, t) M = fun i => Function.update V l M i.1 := by
  funext i
  obtain ⟨m, u⟩ := i
  have hu : u = t := Subsingleton.elim _ _
  subst hu
  by_cases hm : m = l
  · subst hm
    simp [perturb]
  · have hne : (m, u) ≠ (l, u) := fun h => hm (congrArg Prod.fst h)
    simp only [perturb, Function.update_of_ne hne, Function.update_of_ne hm]

/-- **Column `j = (l, P)` of `J` is `realRep` of the first-order path sums** for the perturbation `fr l (V_l · iP)` of gate `l` of
the reframed circuit. -/
theorem gateJ_eq_dcoeff (L : ℕ) (V : Fin (L + 1 + 1) → M2) (j : SIdx (L + 1) 1) (r : Fin (2 * (L + 1) + 1)) :
    gateJ (L + 1) 1 (fun i => V i.1) r j =
      realRep (L + 1) (fun ω => NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) j.1
        (fr L j.1 (V j.1 * (Complex.I • pauli j.2.2))) ω) r := by
  unfold gateJ
  apply HasDerivAt.deriv
  have e : ∀ s : ℝ, gateCoeffVec (L + 1) 1 (perturb (fun i : Fin (L + 1 + 1) × Fin 1 => V i.1) (j.1, j.2.1)
      (lieCurve ((fun i : Fin (L + 1 + 1) × Fin 1 => V i.1) (j.1, j.2.1)) (pauli j.2.2) s)) r =
      realRep (L + 1) (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0
        (Function.update (PathStructure.reframe L V) j.1
          ((Real.cos s : ℂ) • PathStructure.reframe L V j.1 +
            (Real.sin s : ℂ) • fr L j.1 (V j.1 * (Complex.I • pauli j.2.2)))) ω) r := by
    intro s
    rw [perturb_eq, coeffVec_link, reframe_update', lieCurve_eq, fr_lin]
    rfl
  have H := realRep_hasDerivAt (L + 1)
    (fun s ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0
        (Function.update (PathStructure.reframe L V) j.1
          ((Real.cos s : ℂ) • PathStructure.reframe L V j.1 +
            (Real.sin s : ℂ) • fr L j.1 (V j.1 * (Complex.I • pauli j.2.2)))) ω)
    (fun ω => NoFlipBook.dcoeff ![1, -1] 0 (PathStructure.reframe L V) j.1
        (fr L j.1 (V j.1 * (Complex.I • pauli j.2.2))) ω)
    (fun ω => coeff_cs_hasDerivAt _ _ _ _ _ ω) r
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall e)

end NoFlipJ

#print axioms NoFlipJ.P_eq_circRX
#print axioms NoFlipJ.gateModel_eq_fRX
#print axioms NoFlipJ.coeffVec_link
#print axioms NoFlipJ.lieCurve_eq
#print axioms NoFlipJ.coeff_cs
#print axioms NoFlipJ.coeff_cs_hasDerivAt
#print axioms NoFlipJ.realRep_hasDerivAt
#print axioms NoFlipJ.gateJ_eq_dcoeff
