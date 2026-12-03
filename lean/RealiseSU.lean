/-
RealiseSU.lean — realisations with gates in SU(2) (Corollary 5.4(i), and the realisations behind Corollary 5.3), and the step from
|f| < 1 to ‖f‖²_∞ < 1 in Corollary 5.3(ii) (round 1, 23 Nov 2026; written by Claude).

`Cor54.cor54_i` and `Cor54.cor54_i_RX` build the realising circuits with gates in U(2) (from the cited GQSP theorem). The paper's
circuits have gates in SU(2). Multiplying every gate by a unit phase (`smulG`) multiplies the circuit by the product of the phases
(`circ_smulG`), so it changes neither f (`fOut_smulG`), nor the roots of a and b (`aPoly_smulG`), nor Π (`noFlipProd_smulG`), and
every unitary gate is a phase times a gate in SU(2) (`exists_su`). Hence:
  * `cor54_realise_SU`, `cor54_realise_RX_SU`  every sign vector is realised by a circuit with gates in SU(2), with the same f and
                                                the Π of Corollary 5.4(i), in the encoding frame and for the paper's circuit;
  * `sup_attained`, `energy_le_sup`, `energy_le_sup_RX`  ‖f‖²_∞ = max f² is attained and < 1 when |f| < 1, so the last
                                                inequality of Corollary 5.3(ii) holds with ‖f‖²_∞ itself.
-/
import Mathlib
import PhaseLocking
import PathStructure
import PathExpansion
import JensenCircuit
import JensenBranch
import ExtremeMax
import FrameLink
import FrameLink2
import Cor54

open Finset Matrix PathStructure PathExpansion Polynomial

noncomputable section

namespace RealiseSU

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- Multiply every gate by a scalar. -/
def smulG {n : ℕ} (u : Fin (n + 1) → ℂ) (W : Fin (n + 1) → M2) : Fin (n + 1) → M2 := fun l => u l • W l

lemma circ_smulG (lab : Fin 2 → Fin 2) (x : ℝ) : ∀ (n : ℕ) (u : Fin (n + 1) → ℂ) (W : Fin (n + 1) → M2),
    circ lab n (smulG u W) x = (∏ l, u l) • circ lab n W x
  | 0, u, W => by simp [circ, smulG]
  | n + 1, u, W => by
      have ih := circ_smulG lab x n (fun i => u (Fin.castSucc i)) (fun i => W (Fin.castSucc i))
      have e : (fun i => smulG u W (Fin.castSucc i)) = smulG (fun i => u (Fin.castSucc i)) (fun i => W (Fin.castSucc i)) :=
        rfl
      simp only [circ]
      rw [e, ih]
      simp only [smulG, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Fin.prod_univ_castSucc u]

lemma amp_smulG {n : ℕ} (u : Fin (n + 1) → ℂ) (W : Fin (n + 1) → M2) (σ : Path (Fin 2) n) :
    amp (smulG u W) σ = (∏ l, u l) * amp W σ := by
  unfold amp smulG
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

lemma stateCoeff_smulG {n : ℕ} (u : Fin (n + 1) → ℂ) (W : Fin (n + 1) → M2) (s0 s : Fin 2) (k : ℕ) :
    stateCoeff (smulG u W) s0 s k = (∏ l, u l) * stateCoeff W s0 s k := by
  unfold stateCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp [amp_smulG]

variable (L : ℕ)

lemma aPoly_smulG (u : Fin (L + 1 + 1) → ℂ) (W : Fin (L + 1 + 1) → M2) (s0 s : Fin 2) :
    JensenCircuit.aPoly L (smulG u W) s0 s = C (∏ l, u l) * JensenCircuit.aPoly L W s0 s := by
  unfold JensenCircuit.aPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stateCoeff_smulG, C_mul]
  ring

lemma roots_smulG (u : Fin (L + 1 + 1) → ℂ) (hu : ∀ l, ‖u l‖ = 1) (W : Fin (L + 1 + 1) → M2) (s0 s : Fin 2) :
    (JensenCircuit.aPoly L (smulG u W) s0 s).roots = (JensenCircuit.aPoly L W s0 s).roots := by
  have h0 : (∏ l, u l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ h => by
    have := hu l; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [aPoly_smulG, roots_C_mul _ h0]

lemma fOut_smulG (u : Fin (L + 1 + 1) → ℂ) (hu : ∀ l, ‖u l‖ = 1) (W : Fin (L + 1 + 1) → M2) (s0 : Fin 2) (x : ℝ) :
    JensenBranch.fOut L (smulG u W) s0 x = JensenBranch.fOut L W s0 x := by
  have hκ : ‖∏ l, u l‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun l _ => hu l
  have hk : (starRingEnd ℂ) (∏ l, u l) * (∏ l, u l) = 1 := by
    rw [Complex.conj_mul', hκ]
    simp
  simp only [JensenBranch.fOut, output]
  rw [circ_smulG]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  linear_combination (![(1 : ℂ), -1] s * (starRingEnd ℂ) (circ (id : Fin 2 → Fin 2) (L + 1) W x s s0) *
    circ (id : Fin 2 → Fin 2) (L + 1) W x s s0) * hk

lemma noFlipProd_smulG (u : Fin (L + 1 + 1) → ℂ) (hu : ∀ l, ‖u l‖ = 1) (W : Fin (L + 1 + 1) → M2) :
    noFlipProd L (smulG u W) = noFlipProd L W := by
  unfold noFlipProd
  refine Finset.prod_congr rfl fun l _ => ?_
  simp [smulG, hu]

/-- Every tuple of unitary gates is a tuple of phases times a tuple of gates in SU(2). -/
lemma exists_su {n : ℕ} (W : Fin (n + 1) → M2) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ u : Fin (n + 1) → ℂ, (∀ l, ‖u l‖ = 1) ∧ ∀ l, smulG u W l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  choose c hc V hV hWV using fun l => unitary2_eq_phase_smul_SU2 (W l) (hW l)
  refine ⟨fun l => (c l)⁻¹, fun l => by rw [norm_inv, hc l, inv_one], fun l => ?_⟩
  have hc0 : c l ≠ 0 := by
    intro h
    have := hc l
    rw [h, norm_zero] at this
    exact zero_ne_one this
  show (c l)⁻¹ • W l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [hWV l, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  exact hV l

/-! ## Corollary 5.4(i) with gates in SU(2) -/

/-- **Corollary 5.4(i), realisations in SU(2)** (encoding frame). -/
theorem cor54_realise_SU (hMW : GQSPHypMW) (W : Fin (L + 1 + 1) → M2) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : Cor54.cE L W ≠ 0) (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (JensenCircuit.aPoly L W 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (JensenCircuit.aPoly L W 0 1).roots = (List.ofFn ζb : Multiset ℂ)) :
    ∀ εa εb : Fin (L + 1) → Bool, ∃ W' : Fin (L + 1 + 1) → M2,
      (∀ l, W' l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ x, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x) ∧
      (JensenCircuit.aPoly L W' 0 0).roots = (List.ofFn (fun j => Cor54.pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (JensenCircuit.aPoly L W' 0 1).roots = (List.ofFn (fun j => Cor54.pick (εb j) (ζb j)) : Multiset ℂ) ∧
      noFlipProd L W' = ExtremeMax.gam L W 0 *
        (2 * Real.cosh (Cor54.sgnSum (fun j => Cor54.lam (ζa j)) εa) +
          2 * Real.cosh (Cor54.sgnSum (fun j => Cor54.lam (ζb j)) εb)) := by
  obtain ⟨E1, -, -⟩ := Cor54.cor54_i (L := L) (W := W) hMW hW hc ζa ζb hza hzb
  intro εa εb
  obtain ⟨W', hW', hf, ha, hb, hp⟩ := E1 εa εb
  obtain ⟨u, hu1, hu⟩ := exists_su W' hW'
  refine ⟨smulG u W', hu, fun x => ?_, ?_, ?_, ?_⟩
  · rw [fOut_smulG L u hu1]
    exact hf x
  · rw [roots_smulG L u hu1]
    exact ha
  · rw [roots_smulG L u hu1]
    exact hb
  · rw [noFlipProd_smulG L u hu1]
    exact hp

lemma reframe_smulG (u : Fin (L + 1 + 1) → ℂ) (V : Fin (L + 1 + 1) → M2) :
    reframe L (smulG u V) = smulG u (reframe L V) := by
  funext l
  unfold PathStructure.reframe smulG
  beta_reduce
  split_ifs <;> simp

/-- **Corollary 5.4(i), realisations in SU(2), for the paper's circuit** (R_X encodings, input |0⟩, readout Z). -/
theorem cor54_realise_RX_SU (hMW : GQSPHypMW) (V : Fin (L + 1 + 1) → M2) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hc : Cor54.cE L (reframe L V) ≠ 0) (ζa ζb : Fin (L + 1) → ℂ)
    (hza : (JensenCircuit.aPoly L (reframe L V) 0 0).roots = (List.ofFn ζa : Multiset ℂ))
    (hzb : (JensenCircuit.aPoly L (reframe L V) 0 1).roots = (List.ofFn ζb : Multiset ℂ)) :
    ∀ εa εb : Fin (L + 1) → Bool, ∃ V' : Fin (L + 1 + 1) → M2,
      (∀ l, V' l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ x, FrameLink.fRX L V' x = FrameLink.fRX L V x) ∧
      (JensenCircuit.aPoly L (reframe L V') 0 0).roots = (List.ofFn (fun j => Cor54.pick (εa j) (ζa j)) : Multiset ℂ) ∧
      (JensenCircuit.aPoly L (reframe L V') 0 1).roots = (List.ofFn (fun j => Cor54.pick (εb j) (ζb j)) : Multiset ℂ) ∧
      ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (V' l.castSucc.succ)‖ ^ 2 =
        ExtremeMax.gam L (reframe L V) 0 *
          (2 * Real.cosh (Cor54.sgnSum (fun j => Cor54.lam (ζa j)) εa) +
            2 * Real.cosh (Cor54.sgnSum (fun j => Cor54.lam (ζb j)) εb)) := by
  obtain ⟨E1, -, -⟩ := Cor54.cor54_i_RX (L := L) (V := V) hMW hV hc ζa ζb hza hzb
  intro εa εb
  obtain ⟨V', hV', hf, ha, hb, hp⟩ := E1 εa εb
  obtain ⟨u, hu1, hu⟩ := exists_su V' hV'
  refine ⟨smulG u V', hu, fun x => ?_, ?_, ?_, ?_⟩
  · rw [FrameLink.fRX_eq, reframe_smulG, fOut_smulG L u hu1, ← FrameLink.fRX_eq]
    exact hf x
  · rw [reframe_smulG, roots_smulG L u hu1]
    exact ha
  · rw [reframe_smulG, roots_smulG L u hu1]
    exact hb
  · rw [← FrameLink.noFlipProd_reframe, reframe_smulG, noFlipProd_smulG L u hu1, FrameLink.noFlipProd_reframe]
    exact hp

/-! ## Corollary 5.3(ii): `‖f‖²_∞` -/

/-- For `|f| < 1`, the supremum of `f²` is attained and `< 1`. -/
theorem sup_attained (W : Fin (L + 1 + 1) → M2) (s0 : Fin 2) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ x : ℝ, |JensenBranch.fOut L W s0 x| < 1) :
    ∃ x0 : ℝ, (∀ x, JensenBranch.fOut L W s0 x ^ 2 ≤ JensenBranch.fOut L W s0 x0 ^ 2) ∧
      JensenBranch.fOut L W s0 x0 ^ 2 < 1 := by
  have e : JensenBranch.fOut L W s0 =
      fun x : ℝ => 2 * ‖(JensenCircuit.aPoly L W s0 0).eval (Complex.exp (x * Complex.I))‖ ^ 2 - 1 := by
    funext x
    rw [JensenCircuit.a_sq_on_circle L W s0 hW x]
    simp only [JensenBranch.fOut]
    ring
  have hcont : Continuous (JensenBranch.fOut L W s0) := by
    rw [e]
    exact (continuous_const.mul (((Polynomial.continuous _).comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2)).sub continuous_const
  have hexp : ∀ x : ℝ, Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
    intro x
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hper : Function.Periodic (JensenBranch.fOut L W s0) (2 * Real.pi) := by
    intro x
    rw [e]
    simp only [hexp]
  obtain ⟨x0, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (hcont.pow 2).continuousOn
  refine ⟨x0, fun x => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ (by positivity) x
    rw [hxy]
    exact isMaxOn_iff.mp hmax y (Set.Ico_subset_Icc_self hy)
  · have h := hf x0
    rw [← sq_abs]
    nlinarith [abs_nonneg (JensenBranch.fOut L W s0 x0)]

/-- **Corollary 5.3(ii), last inequality, with `‖f‖²_∞`** (encoding frame). -/
theorem energy_le_sup (W : Fin (L + 1 + 1) → M2) (s0 : Fin 2) (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ x : ℝ, |JensenBranch.fOut L W s0 x| < 1) :
    ∃ x0 : ℝ, (∀ x, JensenBranch.fOut L W s0 x ^ 2 ≤ JensenBranch.fOut L W s0 x0 ^ 2) ∧
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - JensenBranch.fOut L W s0 x ^ 2)) / 2) ≤
        (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), JensenBranch.fOut L W s0 x ^ 2) /
          (1 - JensenBranch.fOut L W s0 x0 ^ 2) / 2 := by
  obtain ⟨x0, hmax, h1⟩ := sup_attained L W s0 hW hf
  exact ⟨x0, hmax, ExtremeMax.energy_le_moment (L := L) (W := W) (s0 := s0) hW _ hmax h1⟩

/-- **Corollary 5.3(ii), last inequality, with `‖f‖²_∞`, for the paper's circuit.** -/
theorem energy_le_sup_RX (V : Fin (L + 1 + 1) → M2) (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ x : ℝ, |FrameLink.fRX L V x| < 1) :
    ∃ x0 : ℝ, (∀ x, FrameLink.fRX L V x ^ 2 ≤ FrameLink.fRX L V x0 ^ 2) ∧
      -((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Real.log (1 - FrameLink.fRX L V x ^ 2)) / 2) ≤
        (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), FrameLink.fRX L V x ^ 2) / (1 - FrameLink.fRX L V x0 ^ 2) / 2 := by
  have hf' : ∀ x : ℝ, |JensenBranch.fOut L (reframe L V) 0 x| < 1 := fun x => by
    rw [← FrameLink.fRX_eq]; exact hf x
  obtain ⟨x0, hmax, h1⟩ := sup_attained L (reframe L V) 0 (FrameLink.reframe_mem L V hV) hf'
  have hmax' : ∀ x, FrameLink.fRX L V x ^ 2 ≤ FrameLink.fRX L V x0 ^ 2 := fun x => by
    rw [FrameLink.fRX_eq, FrameLink.fRX_eq]; exact hmax x
  have h1' : FrameLink.fRX L V x0 ^ 2 < 1 := by rw [FrameLink.fRX_eq]; exact h1
  exact ⟨x0, hmax', FrameLink2.energy_le_moment_RX (L := L) (V := V) hV _ hmax' h1'⟩

end RealiseSU

#print axioms RealiseSU.cor54_realise_SU
#print axioms RealiseSU.cor54_realise_RX_SU
#print axioms RealiseSU.sup_attained
#print axioms RealiseSU.energy_le_sup
#print axioms RealiseSU.energy_le_sup_RX
