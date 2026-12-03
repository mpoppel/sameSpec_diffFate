/-
PrivacyExtreme.lean — **Theorem A.22 (readout privacy on extreme branches)** (assembly, part 4; round 1, 30 Nov 2026; written by
Claude, names checked against the Mathlib source of the build).

Paper (Appendix A.11). Let c_E ≠ 0 and F < 1, and let (a, b) lie on an extreme branch. With C(θ) as in `PrivacyMoves.Cθ`,
G_± = exp⟨log((1 ± f)/2)⟩, γ = |c_E|/2 and P_± = G_± + γ²/G_±:
  (i)  ρ_R ≥ max_θ √(1/C(θ) + 1/C(θ + π/2)) / √(8 min(P_+, P_−));
  (ii) in particular ρ_R ≥ (1 − F) √((1 + F)/((1 − F) + (1 + F)²)).
Here ρ_R = ρ(R Q) for an orthonormal basis Q of 𝒜(a, b) (Proposition A.21; any such Q, `ReadoutFactor.priv_orth`).

Lean statement (`part_i`, `part_ii`): for E ≥ 1 and coefficient vectors a, b of degree ≤ E with |a|² + |b|² = 1 on the unit circle,
c_E ≠ 0 (`ExtremeFacts.cE`, the top Fourier coefficient of f = |a|² − |b|²), F < 1 (`PrivacyMoves.Fn`), all roots of a inside
the open unit disc or all outside the closed one, and likewise for b; for every real matrix Q with orthonormal columns
(Qᵀ Q = 1) whose column space is 𝒜(a, b) in the coordinates (Re a, Im a, Re b, Im b), and for every θ,
  (i)  √(1/C(θ) + 1/C(θ + π/2)) / √(8 min(P_+, P_−)) ≤ ρ(R Q),
  (ii) (1 − F) √((1 + F)/((1 − F) + (1 + F)²)) ≤ ρ(R Q),
with ρ = `ReadoutFactor.priv` (Definition 5.1) for the top rows Re c_E, Im c_E and the lower rows of c̃ (Definition A.1), and
R = `ReadoutRows.Rm a 2 fst` (the coefficients of 4 Re(ā δa)). "max over θ" is stated as "for every θ".
Averages are over the unit circle, z = e^{ix} (⟨u⟩ = (2π)⁻¹ ∫₀^{2π} u dx, the paper's ∫_{−π}^{π} u dx/2π by periodicity).
-/
import Mathlib
import ReadoutFactor
import PrivacyBound
import ExtremeOnto
import CircleTools
import PrivateMove
import ReadoutRows
import ExtremeFacts
import PrivacyMoves

open Polynomial Metric ExtremeOnto CircleTools ReadoutRows ExtremeFacts PrivacyMoves Complex Matrix

noncomputable section

namespace PrivacyExtreme

local notation "cj" => starRingEnd ℂ

variable {E : ℕ}

/-- `G_+ = exp⟨log((1 + f)/2)⟩`. -/
def Gp (a b : V E) : ℝ := Real.exp (Real.circleAverage (fun z => Real.log ((1 + fz a b z) / 2)) 0 1)

/-- `G_− = exp⟨log((1 − f)/2)⟩`. -/
def Gm (a b : V E) : ℝ := Real.exp (Real.circleAverage (fun z => Real.log ((1 - fz a b z) / 2)) 0 1)

/-- `γ = |c_E|/2`. -/
def gam (a b : V E) : ℝ := ‖cE a b‖ / 2

/-- `P_+ = G_+ + γ²/G_+`. -/
def Pp (a b : V E) : ℝ := Gp a b + gam a b ^ 2 / Gp a b

/-- `P_− = G_− + γ²/G_−`. -/
def Pm (a b : V E) : ℝ := Gm a b + gam a b ^ 2 / Gm a b

/-! ## Linear algebra of Q -/

lemma Q_norm {d : ℕ} (Q : Matrix (κ E) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (x : Fin d → ℝ) :
    ∑ j, (Q *ᵥ x) j ^ 2 = ∑ k, x k ^ 2 := by
  have h : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec,
      dotProduct_comm]
  simpa [dotProduct, sq] using h

lemma coords_Q {d : ℕ} (Q : Matrix (κ E) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (u : κ E → ℝ) (hu : ∃ x, Q *ᵥ x = u) :
    Q *ᵥ (Qᵀ *ᵥ u) = u ∧ ∑ k, (Qᵀ *ᵥ u) k ^ 2 = ∑ j, u j ^ 2 := by
  obtain ⟨x, rfl⟩ := hu
  have e : Qᵀ *ᵥ (Q *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [e]
  exact ⟨rfl, (Q_norm Q hQ x).symm⟩

lemma pos_of {ι ν : Type*} [Fintype ν] (M : Matrix ι ν ℝ) (v : ν → ℝ) (r₁ r₂ : ι) (θ : ℝ)
    (h1 : (M *ᵥ v) r₁ = Real.cos θ) (h2 : (M *ᵥ v) r₂ = Real.sin θ) : 0 < ∑ k, v k ^ 2 := by
  by_contra h
  push_neg at h
  have h0 : ∑ k, v k ^ 2 = 0 := le_antisymm h (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hv : v = 0 := funext fun k =>
    (pow_eq_zero_iff two_ne_zero).mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp h0 k
      (Finset.mem_univ k))
  rw [hv, Matrix.mulVec_zero] at h1 h2
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [Pi.zero_apply] at h1 h2
  rw [← h1, ← h2] at hsc
  norm_num at hsc

/-! ## The extreme coefficients -/

lemma nonzero (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0) :
    a (Fin.last E) ≠ 0 ∧ a 0 ≠ 0 ∧ b (Fin.last E) ≠ 0 ∧ b 0 ≠ 0 := by
  have hc := cE_eq hE a b hunit
  have hu := unit_rel hE a b hunit
  have haE : a (Fin.last E) ≠ 0 := fun h => hcE (by rw [hc, h, zero_mul, mul_zero])
  have ha0 : a 0 ≠ 0 := fun h => hcE (by rw [hc, h, map_zero, mul_zero, mul_zero])
  have hprod : a (Fin.last E) * cj (a 0) ≠ 0 := mul_ne_zero haE (by simpa using ha0)
  refine ⟨haE, ha0, fun h => hprod ?_, fun h => hprod ?_⟩
  · rw [h, zero_mul, add_zero] at hu; exact hu
  · rw [h, map_zero, mul_zero, add_zero] at hu; exact hu

lemma gam_eq (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1) :
    gam a b = ‖a (Fin.last E)‖ * ‖a 0‖ := by
  unfold gam
  rw [cE_eq hE a b hunit, norm_mul, norm_mul, Complex.norm_conj, (RCLike.norm_two : ‖(2 : ℂ)‖ = 2)]
  ring

lemma gam_eq_b (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1) :
    gam a b = ‖b (Fin.last E)‖ * ‖b 0‖ := by
  rw [gam_eq hE a b hunit]
  have hu := unit_rel hE a b hunit
  have e : b (Fin.last E) * cj (b 0) = -(a (Fin.last E) * cj (a 0)) := by linear_combination hu
  have := congrArg norm e
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at this
  exact this.symm

/-- **Step 5 for a:** `|a_0|² + |a_E|² = P_+`. -/
lemma sum_a (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0)
    (hextA : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖)) :
    Complex.normSq (a 0) + Complex.normSq (a (Fin.last E)) = Pp a b := by
  obtain ⟨haE, ha0, -, -⟩ := nonzero hE a b hunit hcE
  rw [jensen_sum a haE ha0 hextA]
  have hG : Real.exp (Real.circleAverage (fun z => Real.log (Complex.normSq ((P E a).eval z))) 0 1) = Gp a b := by
    unfold Gp
    congr 1
    exact Real.circleAverage_congr_sphere (fun z hz => by rw [nA a b hunit (norm_of_mem hz)])
  unfold Pp
  rw [hG, gam_eq hE a b hunit]

/-- **Step 5 for b:** `|b_0|² + |b_E|² = P_−`. -/
lemma sum_b (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0)
    (hextB : (∀ z, (P E b).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E b).eval z = 0 → 1 < ‖z‖)) :
    Complex.normSq (b 0) + Complex.normSq (b (Fin.last E)) = Pm a b := by
  obtain ⟨-, -, hbE, hb0⟩ := nonzero hE a b hunit hcE
  rw [jensen_sum b hbE hb0 hextB]
  have hG : Real.exp (Real.circleAverage (fun z => Real.log (Complex.normSq ((P E b).eval z))) 0 1) = Gm a b := by
    unfold Gm
    congr 1
    exact Real.circleAverage_congr_sphere (fun z hz => by rw [nB a b hunit (norm_of_mem hz)])
  unfold Pm
  rw [hG, gam_eq_b hE a b hunit]

/-! ## Part (i) -/

/-- **Theorem A.22(i).** -/
theorem part_i (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0) (hF : Fn a b < 1)
    (hextA : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖))
    (hextB : (∀ z, (P E b).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E b).eval z = 0 → 1 < ‖z‖))
    {d : ℕ} (Q : Matrix (κ E) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (hspan : ∀ u : κ E → ℝ, toPair E u ∈ allowed a b ↔ ∃ x, Q *ᵥ x = u) (θ : ℝ) :
    Real.sqrt (1 / Cθ a b θ + 1 / Cθ a b (θ + Real.pi / 2)) / Real.sqrt (8 * min (Pp a b) (Pm a b)) ≤
      ReadoutFactor.priv (top hE) (low E) (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) := by
  obtain ⟨u, huA, hlow, hre, him, hcost⟩ := move hE a b hunit hcE hF hextA hextB θ
  obtain ⟨u', huA', hlow', hre', him', hcost'⟩ := move hE a b hunit hcE hF hextA hextB (θ + Real.pi / 2)
  obtain ⟨hQu, hnu⟩ := coords_Q Q hQ u ((hspan u).mp huA)
  obtain ⟨hQu', hnu'⟩ := coords_Q Q hQ u' ((hspan u').mp huA')
  have hRQ : ∀ w : κ E → ℝ, Q *ᵥ (Qᵀ *ᵥ w) = w →
      (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ w) = Rm a 2 (LinearMap.fst ℝ (V E) (V E)) *ᵥ w := by
    intro w hw
    rw [← Matrix.mulVec_mulVec, hw]
  have hv := hRQ u hQu
  have hv' := hRQ u' hQu'
  -- the top-row norm
  have hcol : ∀ k : Fin d, toPair E (fun i => Q i k) ∈ allowed a b := fun k =>
    (hspan _).mpr ⟨Pi.single k 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hab : Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q = Rm b (-2) (LinearMap.snd ℝ (V E) (V E)) * Q := by
    ext r k
    have e := congrFun (rows_eq a b (fun i => Q i k) (hcol k)) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using e
  have hDa : ∑ r ∈ top hE, ∑ k, (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) r k ^ 2 ≤ 8 * Pp a b := by
    rw [← sum_a hE a b hunit hcE hextA]
    exact (PrivacyBound.top_norm_le _ Q hQ (top hE)).trans (top_norm hE a 2 (by norm_num) _ hsel_fst)
  have hDb : ∑ r ∈ top hE, ∑ k, (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) r k ^ 2 ≤ 8 * Pm a b := by
    rw [hab, ← sum_b hE a b hunit hcE hextB]
    exact (PrivacyBound.top_norm_le _ Q hQ (top hE)).trans (top_norm hE b (-2) (by norm_num) _ hsel_snd)
  have hD : ∑ r ∈ ({rRe E, rIm hE} : Finset (ι E)), ∑ k, (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) r k ^ 2 ≤
      8 * min (Pp a b) (Pm a b) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
    exact le_min hDa hDb
  -- Step 4
  have h1 : ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u)) (rRe E) = Real.cos θ := by rw [hv, hre]
  have h2 : ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u)) (rIm hE) = Real.sin θ := by rw [hv, him]
  have h1' : ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u')) (rRe E) = -Real.sin θ := by
    rw [hv', hre', Real.cos_add_pi_div_two]
  have h2' : ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u')) (rIm hE) = Real.cos θ := by
    rw [hv', him', Real.sin_add_pi_div_two]
  have hl : ∀ l ∈ low E, ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u)) l = 0 := fun l hl => by
    rw [hv]; exact hlow l hl
  have hl' : ∀ l ∈ low E, ((Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) *ᵥ (Qᵀ *ᵥ u')) l = 0 := fun l hl => by
    rw [hv']; exact hlow' l hl
  have hpos := pos_of _ _ _ _ θ h1 h2
  have hpos' := pos_of _ _ _ _ (θ + Real.pi / 2) (by rw [h1', Real.cos_add_pi_div_two])
    (by rw [h2', Real.sin_add_pi_div_two])
  have hC : PrivacyBound.nsq (Qᵀ *ᵥ u) ≤ Cθ a b θ := by unfold PrivacyBound.nsq; rw [hnu]; exact hcost
  have hC' : PrivacyBound.nsq (Qᵀ *ᵥ u') ≤ Cθ a b (θ + Real.pi / 2) := by
    unfold PrivacyBound.nsq; rw [hnu']; exact hcost'
  exact PrivacyBound.priv_ge (low E) _ (rRe E) (rIm hE) (rRe_ne_rIm hE) θ _ _ hl hl' h1 h2 h1' h2' hpos hpos' hC hC' hD

/-! ## Part (ii) -/

lemma ci {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) |(1 : ℝ)|)) : CircleIntegrable g 0 1 := hg.circleIntegrable'

/-- `cos²(Ex + θ) + cos²(Ex + θ + π/2) = 1` on the unit circle. -/
lemma cos_sq_add (θ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : cosE E θ z ^ 2 + cosE E (θ + Real.pi / 2) z ^ 2 = 1 := by
  have he : Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * I) = Complex.exp (θ * I) * I := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hx : (Complex.exp (θ * I) * z ^ E).re ^ 2 + (Complex.exp (θ * I) * z ^ E).im ^ 2 = 1 := by
    have h := Complex.normSq_apply (Complex.exp (θ * I) * z ^ E)
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, hz, one_pow, mul_one,
      one_pow] at h
    nlinarith [h]
  have h2 : cosE E (θ + Real.pi / 2) z = -(Complex.exp (θ * I) * z ^ E).im := by
    unfold cosE
    rw [he, show Complex.exp (θ * I) * I * z ^ E = I * (Complex.exp (θ * I) * z ^ E) by ring, Complex.I_mul_re]
  rw [h2]
  unfold cosE
  nlinarith [hx]

/-- **`C(θ) + C(θ + π/2) ≤ 1/(1 − F²) + (1 + F)/(1 − F)²`.** -/
lemma C_sum_le (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hF : Fn a b < 1) (θ : ℝ) :
    Cθ a b θ + Cθ a b (θ + Real.pi / 2) ≤ 1 / (1 - Fn a b ^ 2) + (1 + Fn a b) / (1 - Fn a b) ^ 2 := by
  have hF0 := Fn_nonneg a b hunit
  have hpos : 0 < 1 - Fn a b := by linarith
  have hp : ∀ z : ℂ, ‖z‖ = 1 → 0 < 1 + fz a b z := fun z hz => one_add_pos a b hunit hF hz
  have hm : ∀ z : ℂ, ‖z‖ = 1 → 0 < 1 - fz a b z := fun z hz => one_sub_pos a b hunit hF hz
  have hlo : ∀ z : ℂ, ‖z‖ = 1 → 1 - Fn a b ≤ 1 + fz a b z := fun z hz => by
    have := (abs_le.mp (abs_le_Fn a b hunit hz)).1; linarith
  have hlo' : ∀ z : ℂ, ‖z‖ = 1 → 1 - Fn a b ≤ 1 - fz a b z := fun z hz => by
    have := (abs_le.mp (abs_le_Fn a b hunit hz)).2; linarith
  have hsq : ∀ z : ℂ, ‖z‖ = 1 → 1 - Fn a b ^ 2 ≤ 1 - fz a b z ^ 2 := fun z hz => by
    have h := abs_le_Fn a b hunit hz
    have : fz a b z ^ 2 ≤ Fn a b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith
  have hF2 : 0 < 1 - Fn a b ^ 2 := by nlinarith
  have cf := cont_f a b
  have c1 := cont_cos (E := E) θ
  have c2 := cont_cos (E := E) (θ + Real.pi / 2)
  -- continuity on the circle
  have nz1 : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, 1 - fz a b z ^ 2 ≠ 0 := fun z hz =>
    (lt_of_lt_of_le hF2 (hsq z (norm_of_mem hz))).ne'
  have nz2 : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, 1 + fz a b z ≠ 0 := fun z hz => (hp z (norm_of_mem hz)).ne'
  have nz3 : ∀ z ∈ sphere (0 : ℂ) |(1 : ℝ)|, 1 - fz a b z ≠ 0 := fun z hz => (hm z (norm_of_mem hz)).ne'
  have kA : ∀ c : ℂ → ℝ, Continuous c → CircleIntegrable (fun z => c z ^ 2 / (1 - fz a b z ^ 2)) 0 1 := fun c hc =>
    ci ((hc.pow 2).continuousOn.div (continuous_const.sub (cf.pow 2)).continuousOn nz1)
  have kB : ∀ c : ℂ → ℝ, Continuous c → CircleIntegrable (fun z => (c z / (1 + fz a b z)) ^ 2) 0 1 := fun c hc =>
    ci ((hc.continuousOn.div (continuous_const.add cf).continuousOn nz2).pow 2)
  have kC : ∀ c : ℂ → ℝ, Continuous c → CircleIntegrable (fun z => (c z / (1 - fz a b z)) ^ 2) 0 1 := fun c hc =>
    ci ((hc.continuousOn.div (continuous_const.sub cf).continuousOn nz3).pow 2)
  -- the three bounds
  have bA : Real.circleAverage (fun z => cosE E θ z ^ 2 / (1 - fz a b z ^ 2)) 0 1 +
      Real.circleAverage (fun z => cosE E (θ + Real.pi / 2) z ^ 2 / (1 - fz a b z ^ 2)) 0 1 ≤ 1 / (1 - Fn a b ^ 2) := by
    rw [← Real.circleAverage_fun_add (kA _ c1) (kA _ c2)]
    apply Real.circleAverage_mono_on_of_le_circle ((kA _ c1).add (kA _ c2))
    intro z hz
    have hz1 := norm_of_mem hz
    show cosE E θ z ^ 2 / (1 - fz a b z ^ 2) + cosE E (θ + Real.pi / 2) z ^ 2 / (1 - fz a b z ^ 2) ≤ 1 / (1 - Fn a b ^ 2)
    rw [← add_div, cos_sq_add θ hz1]
    exact one_div_le_one_div_of_le hF2 (hsq z hz1)
  have bB : Real.circleAverage (fun z => (cosE E θ z / (1 + fz a b z)) ^ 2) 0 1 +
      Real.circleAverage (fun z => (cosE E (θ + Real.pi / 2) z / (1 + fz a b z)) ^ 2) 0 1 ≤ 1 / (1 - Fn a b) ^ 2 := by
    rw [← Real.circleAverage_fun_add (kB _ c1) (kB _ c2)]
    apply Real.circleAverage_mono_on_of_le_circle ((kB _ c1).add (kB _ c2))
    intro z hz
    have hz1 := norm_of_mem hz
    show (cosE E θ z / (1 + fz a b z)) ^ 2 + (cosE E (θ + Real.pi / 2) z / (1 + fz a b z)) ^ 2 ≤ 1 / (1 - Fn a b) ^ 2
    rw [div_pow, div_pow, ← add_div, cos_sq_add θ hz1]
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le (hlo z hz1) 2)
  have bC : Real.circleAverage (fun z => (cosE E θ z / (1 - fz a b z)) ^ 2) 0 1 +
      Real.circleAverage (fun z => (cosE E (θ + Real.pi / 2) z / (1 - fz a b z)) ^ 2) 0 1 ≤ 1 / (1 - Fn a b) ^ 2 := by
    rw [← Real.circleAverage_fun_add (kC _ c1) (kC _ c2)]
    apply Real.circleAverage_mono_on_of_le_circle ((kC _ c1).add (kC _ c2))
    intro z hz
    have hz1 := norm_of_mem hz
    show (cosE E θ z / (1 - fz a b z)) ^ 2 + (cosE E (θ + Real.pi / 2) z / (1 - fz a b z)) ^ 2 ≤ 1 / (1 - Fn a b) ^ 2
    rw [div_pow, div_pow, ← add_div, cos_sq_add θ hz1]
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le (hlo' z hz1) 2)
  have nB1 : 0 ≤ Real.circleAverage (fun z => (cosE E θ z / (1 + fz a b z)) ^ 2) 0 1 +
      Real.circleAverage (fun z => (cosE E (θ + Real.pi / 2) z / (1 + fz a b z)) ^ 2) 0 1 :=
    add_nonneg (Real.circleAverage_nonneg_of_nonneg (fun z _ => sq_nonneg _))
      (Real.circleAverage_nonneg_of_nonneg (fun z _ => sq_nonneg _))
  have nC1 : 0 ≤ Real.circleAverage (fun z => (cosE E θ z / (1 - fz a b z)) ^ 2) 0 1 +
      Real.circleAverage (fun z => (cosE E (θ + Real.pi / 2) z / (1 - fz a b z)) ^ 2) 0 1 :=
    add_nonneg (Real.circleAverage_nonneg_of_nonneg (fun z _ => sq_nonneg _))
      (Real.circleAverage_nonneg_of_nonneg (fun z _ => sq_nonneg _))
  -- the multipliers
  have ma0 : 0 ≤ (1 + fmax a b) / 2 := by linarith [fmax_ge_neg_one a b hunit]
  have maF : (1 + fmax a b) / 2 ≤ (1 + Fn a b) / 2 := by linarith [fmax_le_Fn a b hunit]
  have mb0 : 0 ≤ (1 - fmin a b) / 2 := by linarith [fmin_le_one a b hunit]
  have mbF : (1 - fmin a b) / 2 ≤ (1 + Fn a b) / 2 := by linarith [neg_Fn_le_fmin a b hunit]
  have kB2 := mul_le_mul maF bB nB1 (by linarith)
  have kC2 := mul_le_mul mbF bC nC1 (by linarith)
  simp only [Cθ, var]
  set mθ1 := Real.circleAverage (fun z => cosE E θ z / (1 + fz a b z)) 0 1
  set mθ2 := Real.circleAverage (fun z => cosE E (θ + Real.pi / 2) z / (1 + fz a b z)) 0 1
  set mθ3 := Real.circleAverage (fun z => cosE E θ z / (1 - fz a b z)) 0 1
  set mθ4 := Real.circleAverage (fun z => cosE E (θ + Real.pi / 2) z / (1 - fz a b z)) 0 1
  have kB1 := mul_le_mul_of_nonneg_left (show -(mθ1 ^ 2) + -(mθ2 ^ 2) ≤ 0 by nlinarith [sq_nonneg mθ1, sq_nonneg mθ2]) ma0
  have kC1 := mul_le_mul_of_nonneg_left (show -(mθ3 ^ 2) + -(mθ4 ^ 2) ≤ 0 by nlinarith [sq_nonneg mθ3, sq_nonneg mθ4]) mb0
  have hS : (1 + Fn a b) / 2 * (1 / (1 - Fn a b) ^ 2) + (1 + Fn a b) / 2 * (1 / (1 - Fn a b) ^ 2) =
      (1 + Fn a b) / (1 - Fn a b) ^ 2 := by ring
  linarith [bA, kB2, kC2, kB1, kC1, hS]

/-- **Theorem A.22(ii).** -/
theorem part_ii (hE : 0 < E) (a b : V E)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → Complex.normSq ((P E a).eval z) + Complex.normSq ((P E b).eval z) = 1)
    (hcE : cE a b ≠ 0) (hF : Fn a b < 1)
    (hextA : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖))
    (hextB : (∀ z, (P E b).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E b).eval z = 0 → 1 < ‖z‖))
    {d : ℕ} (Q : Matrix (κ E) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (hspan : ∀ u : κ E → ℝ, toPair E u ∈ allowed a b ↔ ∃ x, Q *ᵥ x = u) :
    (1 - Fn a b) * Real.sqrt ((1 + Fn a b) / ((1 - Fn a b) + (1 + Fn a b) ^ 2)) ≤
      ReadoutFactor.priv (top hE) (low E) (Rm a 2 (LinearMap.fst ℝ (V E) (V E)) * Q) := by
  refine le_trans ?_ (part_i hE a b hunit hcE hF hextA hextB Q hQ hspan 0)
  obtain ⟨u, -, -, hre, him, hcost⟩ := move hE a b hunit hcE hF hextA hextB 0
  obtain ⟨u', -, -, hre', him', hcost'⟩ := move hE a b hunit hcE hF hextA hextB (0 + Real.pi / 2)
  have hC := lt_of_lt_of_le (pos_of _ _ _ _ 0 hre him) hcost
  have hC' := lt_of_lt_of_le (pos_of _ _ _ _ (0 + Real.pi / 2) hre' him') hcost'
  have hsum := coeff_sum_le_one hE a b hunit
  have hsum2 : Pp a b + Pm a b ≤ 1 := by
    rw [← sum_a hE a b hunit hcE hextA, ← sum_b hE a b hunit hcE hextB]
    linarith
  have hPp : 0 < Pp a b := by
    unfold Pp Gp
    have := Real.exp_pos (Real.circleAverage (fun z => Real.log ((1 + fz a b z) / 2)) 0 1)
    positivity
  have hPm : 0 < Pm a b := by
    unfold Pm Gm
    have := Real.exp_pos (Real.circleAverage (fun z => Real.log ((1 - fz a b z) / 2)) 0 1)
    positivity
  have hD0 : 0 < 8 * min (Pp a b) (Pm a b) := by positivity
  have hD4 : 8 * min (Pp a b) (Pm a b) ≤ 4 := by
    have h1 := min_le_left (Pp a b) (Pm a b)
    have h2 := min_le_right (Pp a b) (Pm a b)
    linarith
  exact PrivacyBound.part_ii_arith (Fn_nonneg a b hunit) hF hC hC' (C_sum_le a b hunit hF 0) hD0 hD4

end PrivacyExtreme

#print axioms PrivacyExtreme.part_i
#print axioms PrivacyExtreme.part_ii
