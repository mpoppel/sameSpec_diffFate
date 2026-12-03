/-
StripSU.lean — Lemma A.17 (realisations of a branch) exactly as stated in the paper (round 1, 23 Nov 2026; written by Claude).

Paper: Let two serial circuits have the same function f ≢ ±1 and the same root choices for a and b, and let the first have no
middle gate with q_l = 1. Then they are related by the torus G.

`FrameLink.realisations_RX` proves this for unitary gates in the encoding frame, with a,b ≠ 0 as hypotheses and the conclusion
`LayerStrip.Related` (diagonal unit phases between layers, after a readout rotation diag(ū) of the second circuit). Here:

  * `a_ne_zero`, `b_ne_zero`   f ≢ −1 makes a ≠ 0, f ≢ 1 makes b ≠ 0 (|a|² = (1 + f)/2, |b|² = (1 − f)/2 on the unit circle);
  * `Expl`, `expl`             `Related` written gate by gate: W'_l = diag(h_{l+1}) W_l diag(h̄_l) for l ≥ 1 and
                               W'_0 e_{s0} = diag(h_1) W_0 e_{s0}, with unit phases h_k and h at the top equal to the readout phase;
  * `det_one_phases`           for gates in SU(2) the phases can be chosen with determinant 1, i.e. as e^{iθZ} (a common phase δ
                               with δ² = det diag(h_k) is split off; it cancels between neighbouring gates and goes into the input);
  * `HZH`                      H e^{iθZ} H = e^{iθX}, so in the paper's frame these are the gauge rotations of `RigidGauge.gauge`;
  * `realisations_SU`          **Lemma A.17.** Two circuits with gates in SU(2), the same f, f ≢ ±1, the same roots of a and of b,
                               and q_l < 1 at the middle gates of the first: `gauge s V = V'` for some s ∈ ℝ^{E+2}, with `gauge` the
                               action of the torus G = U(1)^{E+2} of Section 4 (`RigidGauge.gauge`, the same G as in Theorem 4.1).
-/
import Mathlib
import PhaseLocking
import PathStructure
import PathExpansion
import InitProduct
import InitBridge
import JensenCircuit
import JensenBranch
import LayerStrip
import LayerStripFull
import FrameLink
import FrameLink2
import RigidGauge

open Matrix

noncomputable section

namespace StripSU

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## f ≢ ±1 makes a and b nonzero -/

section nonzero

variable (L : ℕ) (W : Fin (L + 1 + 1) → M2) (s0 : Fin 2)

theorem a_ne_zero (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∃ x, JensenBranch.fOut L W s0 x ≠ -1) :
    JensenCircuit.aPoly L W s0 0 ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hf
  have e := JensenCircuit.a_sq_on_circle L W s0 hW x
  rw [h, Polynomial.eval_zero, norm_zero] at e
  apply hx
  show (PathStructure.output (id : Fin 2 → Fin 2) ![1, -1] s0 (L + 1) W x).re = -1
  have e2 : (1 + (PathStructure.output (id : Fin 2 → Fin 2) ![1, -1] s0 (L + 1) W x).re) / 2 = 0 := by
    rw [← e]; norm_num
  linarith

theorem b_ne_zero (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hf : ∃ x, JensenBranch.fOut L W s0 x ≠ 1) :
    JensenCircuit.aPoly L W s0 1 ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hf
  have e := JensenBranch.b_sq_on_circle L W s0 hW x
  rw [h, Polynomial.eval_zero, norm_zero] at e
  apply hx
  have e2 : (1 - JensenBranch.fOut L W s0 x) / 2 = 0 := by
    rw [← e]; norm_num
  linarith

end nonzero

/-! ## `Related`, gate by gate -/

/-- The gauge relation written gate by gate, with the phase `τ` at the top. -/
def Expl (s0 : Fin 2) (n : ℕ) (W W' : Fin (n + 1) → M2) (τ : Fin 2 → ℂ) : Prop :=
  ∃ h : ℕ → Fin 2 → ℂ, (∀ k i, ‖h k i‖ = 1) ∧ h (n + 1) = τ ∧
    (∀ l : Fin (n + 1), 0 < l.val → W' l = diagonal (h (l.val + 1)) * W l * diagonal (star (h l.val))) ∧
    (∀ s, W' 0 s s0 = (diagonal (h 1) * W 0) s s0)

lemma drop_update_last {n : ℕ} (W : Fin (n + 1 + 1) → M2) (X : M2) :
    LayerStrip.drop (Function.update W (Fin.last (n + 1)) X) = LayerStrip.drop W := by
  funext i
  exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _

lemma unit_mul_star (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact LayerStrip.unit_star_mul z hz

theorem expl (s0 : Fin 2) : ∀ (n : ℕ) (W W' : Fin (n + 1) → M2) (τ : Fin 2 → ℂ), (∀ i, ‖τ i‖ = 1) →
    LayerStrip.Related s0 n W (Function.update W' (Fin.last n) (diagonal (star τ) * W' (Fin.last n))) →
    Expl s0 n W W' τ
  | 0, W, W', τ, hτ, hR => by
    have hR' : ∀ s, Function.update W' (Fin.last 0) (diagonal (star τ) * W' (Fin.last 0)) 0 s s0 = W 0 s s0 := hR
    refine ⟨fun _ => τ, fun _ i => hτ i, rfl, fun l hl => absurd hl (by have := l.isLt; omega), fun s => ?_⟩
    have e := hR' s
    rw [Fin.last_zero, Function.update_self, Matrix.diagonal_mul, Pi.star_apply] at e
    rw [Matrix.diagonal_mul]
    calc W' 0 s s0 = (τ s * star (τ s)) * W' 0 s s0 := by rw [unit_mul_star _ (hτ s), one_mul]
      _ = τ s * (star (τ s) * W' 0 s s0) := by ring
      _ = τ s * W 0 s s0 := by rw [e]
  | n + 1, W, W', τ, hτ, hR => by
    obtain ⟨g, hg, htop, hrest⟩ : ∃ g : Fin 2 → ℂ, (∀ i, ‖g i‖ = 1) ∧
        Function.update W' (Fin.last (n + 1)) (diagonal (star τ) * W' (Fin.last (n + 1))) (Fin.last (n + 1)) =
          W (Fin.last (n + 1)) * diagonal (star g) ∧
        LayerStrip.Related s0 n (LayerStrip.drop W)
          (Function.update (LayerStrip.drop (Function.update W' (Fin.last (n + 1)) (diagonal (star τ) * W' (Fin.last (n + 1)))))
            (Fin.last n)
            (diagonal (star g) *
              LayerStrip.drop (Function.update W' (Fin.last (n + 1)) (diagonal (star τ) * W' (Fin.last (n + 1)))) (Fin.last n))) :=
      hR
    rw [drop_update_last] at hrest
    rw [Function.update_self] at htop
    obtain ⟨h', hu', htop', hmid', hbot'⟩ := expl s0 n (LayerStrip.drop W) (LayerStrip.drop W') g hg hrest
    refine ⟨fun k => if k = n + 2 then τ else h' k, ?_, ?_, ?_, ?_⟩
    · intro k i
      by_cases hk : k = n + 2
      · simp only [hk, if_true]; exact hτ i
      · simp only [hk, if_false]; exact hu' k i
    · show (if n + 1 + 1 = n + 2 then τ else h' (n + 1 + 1)) = τ
      rw [if_pos (by omega)]
    · intro l hl
      by_cases hlast : l = Fin.last (n + 1)
      · subst hlast
        show W' (Fin.last (n + 1)) = diagonal (if n + 1 + 1 = n + 2 then τ else h' (n + 1 + 1)) * W (Fin.last (n + 1)) *
          diagonal (star (if n + 1 = n + 2 then τ else h' (n + 1)))
        rw [if_pos (by omega), if_neg (by omega), htop']
        calc W' (Fin.last (n + 1)) = diagonal τ * (diagonal (star τ) * W' (Fin.last (n + 1))) := by
              rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
              have : (fun i => τ i * star τ i) = fun _ => (1 : ℂ) := by
                funext i; exact unit_mul_star _ (hτ i)
              rw [this, Matrix.diagonal_one, Matrix.one_mul]
          _ = diagonal τ * W (Fin.last (n + 1)) * diagonal (star g) := by rw [htop, Matrix.mul_assoc]
      · obtain ⟨l', rfl⟩ : ∃ l' : Fin (n + 1), l = l'.castSucc := ⟨l.castPred hlast, (Fin.castSucc_castPred l hlast).symm⟩
        have hl' : 0 < l'.val := by simpa using hl
        have e := hmid' l' hl'
        show W' l'.castSucc = diagonal (if l'.val + 1 = n + 2 then τ else h' (l'.val + 1)) * W l'.castSucc *
          diagonal (star (if l'.val = n + 2 then τ else h' l'.val))
        have := l'.isLt
        rw [if_neg (by omega), if_neg (by omega)]
        exact e
    · intro s
      show W' 0 s s0 = (diagonal (if (1 : ℕ) = n + 2 then τ else h' 1) * W 0) s s0
      rw [if_neg (by omega)]
      have e := hbot' s
      simp only [LayerStrip.drop, Fin.castSucc_zero] at e
      exact e

/-! ## Angles -/

open RigidGauge

lemma ez_exp (t : ℝ) : ez t = Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; unfold ez; ring

lemma ezb_eq_conj (t : ℝ) : ezb t = starRingEnd ℂ (ez t) := (conj_ez t).symm

lemma ez_neg (t : ℝ) : ez (-t) = ezb t := by
  unfold ez ezb; rw [Real.cos_neg, Real.sin_neg]; push_cast; ring

lemma ezb_neg (t : ℝ) : ezb (-t) = ez t := by
  unfold ez ezb; rw [Real.cos_neg, Real.sin_neg]; push_cast; ring

lemma ez_add (a b : ℝ) : ez (a + b) = ez a * ez b := by
  rw [ez_exp, ez_exp, ez_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A unit complex number is `ez` of its argument. -/
lemma unit_eq_ez (p : ℂ) (hp : ‖p‖ = 1) : ez (Complex.arg p) = p := by
  rw [ez_exp]
  have h := Complex.norm_mul_exp_arg_mul_I p
  rw [hp, Complex.ofReal_one, one_mul] at h
  exact h

lemma norm_ez (t : ℝ) : ‖ez t‖ = 1 := by
  rw [ez_exp, Complex.norm_exp_ofReal_mul_I]

lemma eZ_diag (t : ℝ) : eZ t = diagonal ![ez t, ezb t] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eZ]

/-- `H e^{iθZ} H = e^{iθX}`. -/
lemma HZH (t : ℝ) : PathStructure.Hm * eZ t * PathStructure.Hm = eX t := by
  have hs := InitBridge.inv_sqrt_two_sq
  have hH : PathStructure.Hm = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1] := rfl
  rw [hH]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eZ, eX, ez, ezb] <;> ring

/-! ## Determinant-one phases for SU(2) gates -/

lemma det_Hm_ne : Matrix.det PathStructure.Hm ≠ 0 := by
  intro h
  have := congrArg Matrix.det FrameLink2.Hm_sq
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

section frames

variable (L : ℕ) (V V' : Fin (L + 1 + 1) → M2)

lemma det_reframe (hV : ∀ l, Matrix.det (V l) = 1) (hV' : ∀ l, Matrix.det (V' l) = 1) (l : Fin (L + 1 + 1)) :
    Matrix.det (PathStructure.reframe L V' l) = Matrix.det (PathStructure.reframe L V l) := by
  unfold PathStructure.reframe
  split_ifs <;> simp only [Matrix.det_mul, hV l, hV' l]

lemma det_reframe_ne (hV : ∀ l, Matrix.det (V l) = 1) (l : Fin (L + 1 + 1)) :
    Matrix.det (PathStructure.reframe L V l) ≠ 0 := by
  unfold PathStructure.reframe
  split_ifs <;> simp only [Matrix.det_mul, hV l, one_mul, mul_one] <;>
    first | exact det_Hm_ne | exact mul_ne_zero det_Hm_ne det_Hm_ne

end frames

/-- The determinant of a diagonal 2 × 2 matrix. -/
lemma det_diag2 (d : Fin 2 → ℂ) : Matrix.det (diagonal d) = d 0 * d 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]

lemma star_unit_mul (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : (star a * star b) * (a * b) = 1 := by
  have e1 := LayerStrip.unit_star_mul a ha
  have e2 := LayerStrip.unit_star_mul b hb
  linear_combination (star b * b) * e1 + e2

/-- If `x y = 1` and `|x| = 1`, then `y = x̄`. -/
lemma eq_conj_of_mul (x y : ℂ) (hx : ‖x‖ = 1) (h : x * y = 1) : y = star x := by
  have e := LayerStrip.unit_star_mul x hx
  linear_combination star x * h - y * e

/-- Unit phases with determinant `δ²` are `δ` times the determinant-one phases `(e^{iθ}, e^{−iθ})`, `θ = arg(δ̄ h₀)`. -/
lemma split_phase (h : Fin 2 → ℂ) (hu : ∀ i, ‖h i‖ = 1) (δ : ℂ) (hδ : ‖δ‖ = 1) (hd : h 0 * h 1 = δ ^ 2) :
    h = fun i => δ * (![ez (Complex.arg (star δ * h 0)), ezb (Complex.arg (star δ * h 0))] : Fin 2 → ℂ) i := by
  have hpn : ‖star δ * h 0‖ = 1 := by rw [norm_mul, norm_star, hδ, hu 0, one_mul]
  have hδs := LayerStrip.unit_star_mul δ hδ
  have hδs' := unit_mul_star δ hδ
  funext i
  fin_cases i
  · show h 0 = δ * ez (Complex.arg (star δ * h 0))
    rw [unit_eq_ez _ hpn]
    linear_combination (-(h 0)) * hδs'
  · show h 1 = δ * ezb (Complex.arg (star δ * h 0))
    have hprod : (star δ * h 0) * (star δ * h 1) = 1 := by
      linear_combination (star δ) ^ 2 * hd + (star δ * δ + 1) * hδs
    have hc := eq_conj_of_mul _ _ hpn hprod
    rw [ezb_eq_conj, unit_eq_ez _ hpn]
    change h 1 = δ * star (star δ * h 0)
    rw [← hc]
    linear_combination (-(h 1)) * hδs'

lemma star_ez (t : ℝ) : star (ez t) = ezb t := conj_ez t

lemma star_ezb (t : ℝ) : star (ezb t) = ez t := conj_ezb t

lemma diag_e (a : ℝ) : diagonal ![ez a, ezb a] = eZ a := (eZ_diag a).symm

lemma diag_star_e (b : ℝ) : diagonal (star (![ez b, ezb b] : Fin 2 → ℂ)) = eZ (-b) := by
  rw [eZ_diag, ez_neg, ezb_neg]
  congr 1
  funext i
  fin_cases i
  · show star (ez b) = ezb b; exact star_ez b
  · show star (ezb b) = ez b; exact star_ezb b

/-- A common phase `δ` cancels: `diag(δ e(a)) M diag(conj(δ e(b))) = e^{iaZ} M e^{−ibZ}`. -/
lemma phase_conj (δ : ℂ) (hδ : ‖δ‖ = 1) (a b : ℝ) (M : M2) :
    diagonal (fun i => δ * (![ez a, ezb a] : Fin 2 → ℂ) i) * M *
        diagonal (star fun i => δ * (![ez b, ezb b] : Fin 2 → ℂ) i) = eZ a * M * eZ (-b) := by
  have e1 : (fun i => δ * (![ez a, ezb a] : Fin 2 → ℂ) i) = δ • (![ez a, ezb a] : Fin 2 → ℂ) := rfl
  have e2 : (star fun i => δ * (![ez b, ezb b] : Fin 2 → ℂ) i) = star δ • star (![ez b, ezb b] : Fin 2 → ℂ) := by
    funext i; simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [e1, e2, Matrix.diagonal_smul, Matrix.diagonal_smul, diag_e, diag_star_e]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [LayerStrip.unit_star_mul δ hδ, one_smul]

/-- The input phase: `diag(δ e(a)) M diag(1, δ̄²) = e^{iaZ} M e^{iφZ}` for `δ = e^{iφ}`. -/
lemma phase_bot (φ a : ℝ) (M : M2) :
    diagonal (fun i => ez φ * (![ez a, ezb a] : Fin 2 → ℂ) i) * M * diagonal ![1, star (ez φ) ^ 2] = eZ a * M * eZ φ := by
  have hδ := norm_ez φ
  have e1 : (fun i => ez φ * (![ez a, ezb a] : Fin 2 → ℂ) i) = ez φ • (![ez a, ezb a] : Fin 2 → ℂ) := rfl
  have e2 : (![1, star (ez φ) ^ 2] : Fin 2 → ℂ) = star (ez φ) • (![ez φ, ezb φ] : Fin 2 → ℂ) := by
    funext i
    fin_cases i
    · show (1 : ℂ) = star (ez φ) * ez φ
      exact (LayerStrip.unit_star_mul _ hδ).symm
    · show star (ez φ) ^ 2 = star (ez φ) * ezb φ
      rw [star_ez]; ring
  rw [e1, e2, Matrix.diagonal_smul, Matrix.diagonal_smul, diag_e, diag_e]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [LayerStrip.unit_star_mul _ hδ, one_smul]

/-! ## Back to the paper's frame -/

lemma unframe_mid (a b : ℝ) (X Y : M2)
    (h : PathStructure.Hm * Y * PathStructure.Hm = eZ a * (PathStructure.Hm * X * PathStructure.Hm) * eZ b) :
    Y = eX a * X * eX b := by
  calc Y = PathStructure.Hm * (PathStructure.Hm * Y * PathStructure.Hm) * PathStructure.Hm := by
        simp only [← Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.one_mul]
        rw [Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.mul_one]
    _ = PathStructure.Hm * (eZ a * (PathStructure.Hm * X * PathStructure.Hm) * eZ b) * PathStructure.Hm := by rw [h]
    _ = (PathStructure.Hm * eZ a * PathStructure.Hm) * X * (PathStructure.Hm * eZ b * PathStructure.Hm) := by
        simp only [Matrix.mul_assoc]
    _ = eX a * X * eX b := by rw [HZH, HZH]

lemma unframe_top (a b : ℝ) (X Y : M2)
    (h : Y * PathStructure.Hm = eZ a * (X * PathStructure.Hm) * eZ b) :
    Y = eZ a * X * eX b := by
  calc Y = Y * PathStructure.Hm * PathStructure.Hm := by
        rw [Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.mul_one]
    _ = eZ a * (X * PathStructure.Hm) * eZ b * PathStructure.Hm := by rw [h]
    _ = eZ a * X * (PathStructure.Hm * eZ b * PathStructure.Hm) := by simp only [Matrix.mul_assoc]
    _ = eZ a * X * eX b := by rw [HZH]

lemma unframe_bot (a b : ℝ) (X Y : M2)
    (h : PathStructure.Hm * Y = eZ a * (PathStructure.Hm * X) * eZ b) :
    Y = eX a * X * eZ b := by
  calc Y = PathStructure.Hm * (PathStructure.Hm * Y) := by
        rw [← Matrix.mul_assoc, FrameLink2.Hm_sq, Matrix.one_mul]
    _ = PathStructure.Hm * (eZ a * (PathStructure.Hm * X) * eZ b) := by rw [h]
    _ = (PathStructure.Hm * eZ a * PathStructure.Hm) * X * eZ b := by simp only [Matrix.mul_assoc]
    _ = eX a * X * eZ b := by rw [HZH]

/-! ## The bottom gate -/

/-- If `W'₀ e₀ = A e₀` for unitary `A` and `W'₀`, then `W'₀ = A diag(1, μ)` with `μ = det(A)⁻¹ det W'₀` (written `star (det A)`). -/
lemma bottom_form (A W0' : M2) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hW : W0' ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hcol : ∀ s, W0' s 0 = A s 0) :
    W0' = A * diagonal ![1, star (Matrix.det A) * Matrix.det W0'] := by
  set N := star A * W0' with hN
  have hNu : N ∈ Matrix.unitaryGroup (Fin 2) ℂ := mul_mem (Unitary.star_mem hA) hW
  have hAA : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hcolN : ∀ i, N i 0 = (1 : M2) i 0 := by
    intro i
    rw [hN, ← hAA, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hcol k]
  have n00 : N 0 0 = 1 := by rw [hcolN 0]; simp
  have n10 : N 1 0 = 0 := by rw [hcolN 1]; simp
  have hr := EndGateCircuit.row_norm_sq N hNu 0
  simp only [Fin.sum_univ_two, n00, norm_one, one_pow] at hr
  have n01 : N 0 1 = 0 := by
    have : ‖N 0 1‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hdetN : Matrix.det N = star (Matrix.det A) * Matrix.det W0' := by
    rw [hN, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  have hNd : N = diagonal ![1, star (Matrix.det A) * Matrix.det W0'] := by
    rw [← hdetN, Matrix.det_fin_two, n01, n00]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n00, n01, n10]
  calc W0' = (A * star A) * W0' := by rw [Matrix.mem_unitaryGroup_iff.mp hA, Matrix.one_mul]
    _ = A * N := by rw [hN, Matrix.mul_assoc]
    _ = A * diagonal ![1, star (Matrix.det A) * Matrix.det W0'] := by rw [hNd]

lemma det_unit (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) : star (Matrix.det M) * Matrix.det M = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hM)
  rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h

/-- `|h₀ h₁| = 1`. -/
lemma norm_dt (h : Fin 2 → ℂ) (hu : ∀ i, ‖h i‖ = 1) : ‖h 0 * h 1‖ = 1 := by
  rw [norm_mul, hu 0, hu 1, one_mul]

/-! ## Lemma A.17 -/

section main

variable (L : ℕ) (V V' : Fin (L + 1 + 1) → M2)

/-- The gauge action of `RigidGauge` on one gate, for angles given by `θ : ℕ → ℝ`. -/
lemma gauge_gate (θ : ℕ → ℝ) (W : Gates (L + 1) 1 (Fin 2)) (l : Fin (L + 1 + 1)) (t : Fin 1) :
    RigidGauge.gauge (L + 1) (fun k => θ k.val) W (l, t) =
      (if l.val + 1 ≤ L + 1 then eX (θ (l.val + 1)) else eZ (θ (L + 1 + 1))) * W (l, t) *
        (if l.val = 0 then eZ (θ 0) else eX (-θ l.val)) := by
  have hs : ∀ k, k < L + 1 + 2 → RigidGauge.sN (L + 1) (fun k => θ k.val) k = θ k := by
    intro k hk; unfold RigidGauge.sN; rw [dif_pos hk]
  have := l.isLt
  unfold RigidGauge.gauge RigidGauge.Bg RigidGauge.Binvg
  dsimp only
  rw [hs (l.val + 1) (by omega), hs (L + 1 + 1) (by omega), hs 0 (by omega), hs l.val (by omega)]

/-- **Lemma A.17 (realisations of a branch).** Two serial circuits with gates in SU(2), the same function f with f ≢ ±1, the same
roots of a and of b, and no middle gate of the first with q_l = 1 (i.e. ⟨+|V_l|+⟩ ≠ 0) are related by the torus G:
`V' = g · V` for the gauge action `RigidGauge.gauge` of G = U(1)^{E+2}. -/
theorem realisations_SU
    (hV : ∀ l, V l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hV' : ∀ l, V' l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hk : ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 → InitProduct.noFlip InitProduct.ketPlus (V l) ≠ 0)
    (hf : ∀ x : ℝ, FrameLink.fRX L V x = FrameLink.fRX L V' x)
    (hm : ∃ x, FrameLink.fRX L V x ≠ -1) (hp : ∃ x, FrameLink.fRX L V x ≠ 1)
    (hra : (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 0).roots =
      (JensenCircuit.aPoly L (PathStructure.reframe L V') 0 0).roots)
    (hrb : (JensenCircuit.aPoly L (PathStructure.reframe L V) 0 1).roots =
      (JensenCircuit.aPoly L (PathStructure.reframe L V') 0 1).roots) :
    ∃ s : Fin (L + 1 + 2) → ℝ, RigidGauge.gauge (L + 1) s (fun i => V i.1) = fun i => V' i.1 := by
  have hU : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV l)).1
  have hU' : ∀ l, V' l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV' l)).1
  have hd : ∀ l, Matrix.det (V l) = 1 := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV l)).2
  have hd' : ∀ l, Matrix.det (V' l) = 1 := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV' l)).2
  have hWu := FrameLink.reframe_mem L V hU
  have hWu' := FrameLink.reframe_mem L V' hU'
  -- f ≢ ±1 gives a, b ≠ 0 for both circuits
  have hm1 : ∃ x, JensenBranch.fOut L (PathStructure.reframe L V) 0 x ≠ -1 := by
    obtain ⟨x, hx⟩ := hm; exact ⟨x, by rw [← FrameLink.fRX_eq]; exact hx⟩
  have hm2 : ∃ x, JensenBranch.fOut L (PathStructure.reframe L V') 0 x ≠ -1 := by
    obtain ⟨x, hx⟩ := hm; exact ⟨x, by rw [← FrameLink.fRX_eq, ← hf x]; exact hx⟩
  have hp1 : ∃ x, JensenBranch.fOut L (PathStructure.reframe L V) 0 x ≠ 1 := by
    obtain ⟨x, hx⟩ := hp; exact ⟨x, by rw [← FrameLink.fRX_eq]; exact hx⟩
  have hp2 : ∃ x, JensenBranch.fOut L (PathStructure.reframe L V') 0 x ≠ 1 := by
    obtain ⟨x, hx⟩ := hp; exact ⟨x, by rw [← FrameLink.fRX_eq, ← hf x]; exact hx⟩
  obtain ⟨u, hu, hR⟩ := FrameLink.realisations_RX L V V' hU hU' hk hf
    (a_ne_zero L _ 0 hWu hm1) (a_ne_zero L _ 0 hWu' hm2) (b_ne_zero L _ 0 hWu hp1) (b_ne_zero L _ 0 hWu' hp2) hra hrb
  obtain ⟨h, hhu, -, hmid, hbot⟩ := expl 0 (L + 1) _ _ u hu hR
  -- the determinants of the phases are all equal
  have hcancel : ∀ l : Fin (L + 1 + 1), 0 < l.val →
      h (l.val + 1) 0 * h (l.val + 1) 1 = h l.val 0 * h l.val 1 := by
    intro l hl
    have e := congrArg Matrix.det (hmid l hl)
    rw [Matrix.det_mul, Matrix.det_mul, det_diag2, det_diag2, det_reframe L V V' hd hd' l] at e
    simp only [Pi.star_apply] at e
    have hD := det_reframe_ne L V hd l
    have hc : (h (l.val + 1) 0 * h (l.val + 1) 1) * (star (h l.val 0) * star (h l.val 1)) = 1 := by
      apply mul_left_cancel₀ hD
      linear_combination -e
    have su := star_unit_mul (h l.val 0) (h l.val 1) (hhu _ 0) (hhu _ 1)
    linear_combination (h l.val 0 * h l.val 1) * hc - (h (l.val + 1) 0 * h (l.val + 1) 1) * su
  have hconst : ∀ m, 1 ≤ m → m ≤ L + 2 → h m 0 * h m 1 = h 1 0 * h 1 1 := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; rfl
    | succ m hm ih =>
      intro hmL
      exact (hcancel ⟨m, by omega⟩ (by show 0 < m; omega)).trans (ih (by omega))
  -- the common phase δ = e^{iφ}, δ² = det diag(h_1)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Complex.arg (h 1 0 * h 1 1) / 2 := ⟨_, rfl⟩
  have hδ2 : ez φ ^ 2 = h 1 0 * h 1 1 := by
    rw [sq, ← ez_add, show φ + φ = Complex.arg (h 1 0 * h 1 1) by rw [hφ]; ring, unit_eq_ez _ (norm_dt _ (hhu 1))]
  have hsplit : ∀ m, 1 ≤ m → m ≤ L + 2 → h m = fun i => ez φ *
      (![ez (Complex.arg (star (ez φ) * h m 0)), ezb (Complex.arg (star (ez φ) * h m 0))] : Fin 2 → ℂ) i := by
    intro m h1 h2
    exact split_phase (h m) (hhu m) (ez φ) (norm_ez φ) (by rw [hconst m h1 h2, hδ2])
  -- the angles
  let θ : ℕ → ℝ := fun k => if k = 0 then φ else Complex.arg (star (ez φ) * h k 0)
  have hθ : ∀ k, k ≠ 0 → θ k = Complex.arg (star (ez φ) * h k 0) := fun k hk => if_neg hk
  have hθ0 : θ 0 = φ := if_pos rfl
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro e; have := congrArg Fin.val e; simp at this
  refine ⟨fun k => θ k.val, ?_⟩
  funext i
  obtain ⟨l, t⟩ := i
  rw [gauge_gate L θ (fun i => V i.1) l t]
  show _ = V' l
  rcases Nat.eq_zero_or_pos l.val with h0 | hpos
  · -- the first gate
    have hl : l = 0 := Fin.ext h0
    subst hl
    have hb := bottom_form (diagonal (h 1) * PathStructure.reframe L V 0) (PathStructure.reframe L V' 0)
      (mul_mem (LayerStrip.diag_mem _ (hhu 1)) (hWu 0)) (hWu' 0) hbot
    have hμ : star (Matrix.det (diagonal (h 1) * PathStructure.reframe L V 0)) * Matrix.det (PathStructure.reframe L V' 0) =
        star (ez φ) ^ 2 := by
      rw [Matrix.det_mul, det_diag2, det_reframe L V V' hd hd' 0, star_mul', ← hδ2, star_pow]
      linear_combination (star (ez φ)) ^ 2 * det_unit _ (hWu 0)
    rw [hμ, hsplit 1 le_rfl (by omega), phase_bot] at hb
    have r0 : ∀ X : Fin (L + 1 + 1) → M2, PathStructure.reframe L X 0 = PathStructure.Hm * X 0 := by
      intro X; simp [PathStructure.reframe, h0L]
    rw [r0, r0] at hb
    have e := unframe_bot _ _ _ _ hb
    rw [if_pos (by simp), if_pos (by simp)]
    simp only [Fin.val_zero, zero_add]
    rw [hθ 1 one_ne_zero, hθ0]
    exact e.symm
  · have hm' := hmid l hpos
    have hlt := l.isLt
    rw [hsplit (l.val + 1) (by omega) (by omega), hsplit l.val hpos (by omega), phase_conj _ (norm_ez φ)] at hm'
    by_cases htop : l = Fin.last (L + 1)
    · -- the last gate
      subst htop
      have rl : ∀ X : Fin (L + 1 + 1) → M2, PathStructure.reframe L X (Fin.last (L + 1)) =
          X (Fin.last (L + 1)) * PathStructure.Hm := by
        intro X; simp [PathStructure.reframe]
      rw [rl, rl] at hm'
      have e := unframe_top _ _ _ _ hm'
      rw [if_neg (by simp), if_neg (by simp)]
      simp only [Fin.val_last] at e ⊢
      rw [hθ _ (by omega), hθ _ (by omega)]
      exact e.symm
    · -- a middle gate
      have hlL : l.val < L + 1 := Fin.val_lt_last htop
      have hl0 : l ≠ 0 := fun e => by rw [e] at hpos; simp at hpos
      have rm : ∀ X : Fin (L + 1 + 1) → M2, PathStructure.reframe L X l =
          PathStructure.Hm * X l * PathStructure.Hm := by
        intro X; simp [PathStructure.reframe, htop, hl0]
      rw [rm, rm] at hm'
      have e := unframe_mid _ _ _ _ hm'
      rw [if_pos (by omega), if_neg (by omega), hθ _ (by omega), hθ _ (by omega)]
      exact e.symm

end main

end StripSU

#print axioms StripSU.a_ne_zero
#print axioms StripSU.b_ne_zero
#print axioms StripSU.expl
#print axioms StripSU.split_phase
#print axioms StripSU.HZH
#print axioms StripSU.bottom_form
#print axioms StripSU.realisations_SU
