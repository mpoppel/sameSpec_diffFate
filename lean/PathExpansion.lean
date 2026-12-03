/-
PathExpansion.lean — the path expansion of the extreme coefficients of the serial circuit's state (paper: proof of
Proposition 5.2, first equality; Lemma A.12), compiled 19 Nov 2026 (round 3; round 4 removes an unused tactic). Written by Claude without a compiler.

`QSPBranch.pi_eq_four_squares` takes as hypotheses
    ‖a_E‖² + ‖b_E‖² = Π s₁,   ‖a_0‖² + ‖b_0‖² = Π s₀,   s₀ + s₁ = 1,
where (u, v) = z^{-E} (a(w), b(w)) is the output state after the change of frame H, Π the no-flip product of the middle
gates and s₀, s₁ the weights of the input on the two encoding eigenstates. This file proves them for the circuit
`PathStructure.circ id (L + 1) W` (encoding frame, `L + 1 = E` encodings, any input basis state `s0`, unitary gates):

  * `state_fourier`        the state entry ⟨s|U(x)|s0⟩ is Σ_{n=0}^{E} c_n(s) e^{i x (E/2 − n)}, with c_n(s) the sum of the amplitudes
                           of the paths from s0 to s with n interior points of label 0 (`stateCoeff`); c_0 multiplies z^E, c_E z^{−E};
  * `stateCoeff_zero`, `stateCoeff_last`   c_0(s) and c_E(s) are the amplitudes of single paths: the path that stays on label 1,
                           resp. 0, at every interior point (the two no-flip paths);
  * `amp_constPath`        that amplitude is W_0[b, s0] · ∏_middle W_l[b, b] · W_E[s, b];
  * `extreme_norm_one`, `extreme_norm_zero`   Σ_s ‖c_0(s)‖² = Π ‖W_0[1, s0]‖², Σ_s ‖c_E(s)‖² = Π ‖W_0[0, s0]‖², with Π = ∏_middle ‖W_l[0, 0]‖²;
  * `Hm_norm_sq`           the change of frame H preserves Σ_i ‖v_i‖²;
  * `pi_eq_four_squares_circuit`   Π = ‖a_0‖² + ‖a_E‖² + ‖b_0‖² + ‖b_E‖² with (a_E, b_E) = H c_0, (a_0, b_0) = H c_E:
                           the hypotheses of `QSPBranch.pi_eq_four_squares` hold for the circuit, so the first equality of
                           Proposition 5.2 is proved for every serial circuit with unitary gates.
-/
import Mathlib
import PathStructure

open Finset Matrix PathStructure

noncomputable section

namespace PathExpansion

/-! ## State coefficients -/

/-- `c_n(s)`: the sum of the amplitudes of the paths from `s0` to `s` with `n` interior points of label 0. -/
def stateCoeff {L : ℕ} (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 s : Fin 2) (n : ℕ) : ℂ :=
  ∑ σ : Path (Fin 2) L,
    if σ 0 = s0 ∧ σ (Fin.last (L + 1)) = s ∧ zeros (id : Fin 2 → Fin 2) σ = n then amp W σ else 0

/-- **Fourier form of the state** (encoding frame): `⟨s|U(x)|s0⟩ = Σ_{n=0}^{L} c_n(s) e^{i x (L/2 − n)}`. -/
theorem state_fourier (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 s : Fin 2) (x : ℝ) :
    circ (id : Fin 2 → Fin 2) L W x s s0 =
      ∑ n ∈ range (L + 1), stateCoeff W s0 s n *
        Complex.exp ((L : ℂ) * (Complex.I * x / 2) - (n : ℂ) * (Complex.I * x)) := by
  rw [circ_path]
  unfold stateCoeff
  simp only [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hmem : zeros (id : Fin 2 → Fin 2) σ ∈ range (L + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (zeros_le _ σ))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · by_cases h : σ 0 = s0 ∧ σ (Fin.last (L + 1)) = s
    · rw [if_pos h, if_pos ⟨h.1, h.2, rfl⟩, phase_eq]
      ring
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), zero_mul]
  · intro n _ hn
    rw [if_neg (fun h' => hn h'.2.2.symm), zero_mul]

/-! ## The two no-flip paths -/

/-- The path from `s0` to `s` that is at `b` at every interior point. -/
def constPath (L : ℕ) (s0 s b : Fin 2) : Path (Fin 2) L :=
  fun p => if p = Fin.last (L + 1) then s else if p = 0 then s0 else b

lemma constPath_interior {L : ℕ} (s0 s b : Fin 2) (k : Fin L) : constPath L s0 s b (interior k) = b := by
  simp [constPath, interior_ne_last k, interior_ne_zero k]

lemma zeros_constPath (L : ℕ) (s0 s b : Fin 2) :
    zeros (id : Fin 2 → Fin 2) (constPath L s0 s b) = if b = 0 then L else 0 := by
  unfold zeros
  simp only [constPath_interior, id_eq]
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb]

lemma all_one_of_zeros_zero {L : ℕ} {σ : Path (Fin 2) L} (h : zeros (id : Fin 2 → Fin 2) σ = 0) (k : Fin L) :
    σ (interior k) = 1 := by
  unfold zeros at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact fin2_eq_one_of_ne_zero (h (mem_univ k))

lemma all_zero_of_zeros_full {L : ℕ} {σ : Path (Fin 2) L} (h : zeros (id : Fin 2 → Fin 2) σ = L) (k : Fin L) :
    σ (interior k) = 0 := by
  unfold zeros at h
  have h' : (univ.filter (fun k : Fin L => (id : Fin 2 → Fin 2) (σ (interior k)) = 0)) = univ :=
    eq_univ_of_card _ (by simpa using h)
  have hk : k ∈ univ.filter (fun k : Fin L => (id : Fin 2 → Fin 2) (σ (interior k)) = 0) := by
    rw [h']; exact mem_univ k
  exact (mem_filter.mp hk).2

/-- A path with the given ends that is at `b` at every interior point is `constPath`. -/
lemma eq_constPath {L : ℕ} {σ : Path (Fin 2) L} {s0 s b : Fin 2} (h1 : σ 0 = s0) (h2 : σ (Fin.last (L + 1)) = s)
    (h3 : ∀ k, σ (interior k) = b) : σ = constPath L s0 s b := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  funext p
  by_cases hl : p = Fin.last (L + 1)
  · subst hl; simp [constPath, h2]
  by_cases hp0 : p = 0
  · subst hp0; simp [constPath, h1, h0]
  obtain ⟨k, rfl⟩ := exists_interior p hp0 hl
  rw [h3 k, constPath_interior]

/-- `c_0(s)` is the amplitude of the path that stays on label 1 (it multiplies `z^L`). -/
theorem stateCoeff_zero (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 s : Fin 2) :
    stateCoeff W s0 s 0 = amp W (constPath L s0 s 1) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  unfold stateCoeff
  rw [Fintype.sum_eq_single (constPath L s0 s 1)]
  · rw [if_pos]
    refine ⟨by simp [constPath, h0], by simp [constPath], ?_⟩
    rw [zeros_constPath]; simp
  · intro σ hσ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hσ (eq_constPath h1 h2 (all_one_of_zeros_zero h3))

/-- `c_L(s)` is the amplitude of the path that stays on label 0 (it multiplies `z^{-L}`). -/
theorem stateCoeff_last (L : ℕ) (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 s : Fin 2) :
    stateCoeff W s0 s L = amp W (constPath L s0 s 0) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  unfold stateCoeff
  rw [Fintype.sum_eq_single (constPath L s0 s 0)]
  · rw [if_pos]
    refine ⟨by simp [constPath, h0], by simp [constPath], ?_⟩
    rw [zeros_constPath]; simp
  · intro σ hσ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hσ (eq_constPath h1 h2 (all_zero_of_zeros_full h3))

/-! ## The amplitude of a no-flip path, and its norm -/

/-- `amp` of a no-flip path with `L + 1` encodings: `W_0[b, s0] · ∏_{middle} W_l[b, b] · W_{L+1}[s, b]`. -/
theorem amp_constPath (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (s0 s b : Fin 2) :
    amp W (constPath (L + 1) s0 s b) =
      W 0 b s0 * (∏ l : Fin L, W l.castSucc.succ b b) * W (Fin.last (L + 1)) s b := by
  have h0 : (0 : Fin (L + 1 + 2)) ≠ Fin.last (L + 1 + 1) := (Fin.last_pos).ne
  have hfirst : W 0 (constPath (L + 1) s0 s b (0 : Fin (L + 1 + 1)).succ)
      (constPath (L + 1) s0 s b (0 : Fin (L + 1 + 1)).castSucc) = W 0 b s0 := by
    have hp : ((0 : Fin (L + 1 + 1)).succ : Fin (L + 1 + 2)) = PathStructure.interior (0 : Fin (L + 1)) := by
      ext; simp [PathStructure.interior_val]
    rw [hp, Fin.castSucc_zero, constPath_interior]
    simp [constPath, h0]
  have hmid : ∀ j : Fin L, W j.castSucc.succ (constPath (L + 1) s0 s b j.castSucc.succ.succ)
      (constPath (L + 1) s0 s b j.castSucc.succ.castSucc) = W j.castSucc.succ b b := by
    intro j
    have hp : (j.castSucc.succ.succ : Fin (L + 1 + 2)) = PathStructure.interior j.succ := by
      ext; simp [PathStructure.interior_val]
    have hq : (j.castSucc.succ.castSucc : Fin (L + 1 + 2)) = PathStructure.interior j.castSucc := rfl
    rw [hp, hq, constPath_interior, constPath_interior]
  have hlast : W (Fin.last L).succ (constPath (L + 1) s0 s b (Fin.last L).succ.succ)
      (constPath (L + 1) s0 s b (Fin.last L).succ.castSucc) = W (Fin.last (L + 1)) s b := by
    have hq : ((Fin.last L).succ.castSucc : Fin (L + 1 + 2)) = PathStructure.interior (Fin.last L) := rfl
    rw [hq, constPath_interior, Fin.succ_last, Fin.succ_last]
    simp [constPath]
  unfold amp
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  rw [hfirst, Finset.prod_congr rfl (fun j _ => hmid j), hlast]
  ring

/-- A column of a unitary 2 × 2 matrix has norm 1. -/
lemma col_norm_sq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    ∑ s, ‖M s b‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM) b) b
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
  have r := congrArg Complex.re h
  simp [Complex.mul_re] at r
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  linarith

/-- For a unitary 2 × 2 matrix, `‖M 1 1‖ = ‖M 0 0‖` (as in `InitBridge.unitary_corner_norm`). -/
lemma diag_norm_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖M 1 1‖ = ‖M 0 0‖ := by
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) 0) 0
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h1 h2
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.re h2
  simp [Complex.mul_re] at r1 r2
  have n1 : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
    simp only [Complex.normSq_apply]; linarith
  have n2 : Complex.normSq (M 0 1) + Complex.normSq (M 1 1) = 1 := by
    simp only [Complex.normSq_apply]; linarith
  have a : ‖M 1 1‖ ^ 2 = ‖M 0 0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  have := congrArg Real.sqrt a
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- Π: the no-flip product of the middle gates (in the encoding frame). -/
def noFlipProd (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∏ l : Fin L, ‖W l.castSucc.succ 0 0‖ ^ 2

theorem extreme_norm (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 b : Fin 2) :
    ∑ s, ‖amp W (constPath (L + 1) s0 s b)‖ ^ 2 = noFlipProd L W * ‖W 0 b s0‖ ^ 2 := by
  have hmid : ∀ l : Fin L, ‖W l.castSucc.succ b b‖ ^ 2 = ‖W l.castSucc.succ 0 0‖ ^ 2 := by
    intro l
    fin_cases b
    · rfl
    · exact congrArg (· ^ 2) (diag_norm_eq _ (hW _))
  simp only [amp_constPath, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
  rw [← Finset.mul_sum, col_norm_sq _ (hW _) b, mul_one, noFlipProd, Finset.prod_congr rfl (fun l _ => hmid l)]
  ring

/-- Σ_s ‖c_0(s)‖² = Π ‖W_0[1, s0]‖² (the weight of the input on label 1). -/
theorem extreme_norm_one (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 : Fin 2) :
    ∑ s, ‖stateCoeff W s0 s 0‖ ^ 2 = noFlipProd L W * ‖W 0 1 s0‖ ^ 2 := by
  simp only [stateCoeff_zero]
  exact extreme_norm L W hW s0 1

/-- Σ_s ‖c_{L+1}(s)‖² = Π ‖W_0[0, s0]‖². -/
theorem extreme_norm_zero (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 : Fin 2) :
    ∑ s, ‖stateCoeff W s0 s (L + 1)‖ ^ 2 = noFlipProd L W * ‖W 0 0 s0‖ ^ 2 := by
  simp only [stateCoeff_last]
  exact extreme_norm L W hW s0 0

/-! ## The change of frame H, and the hypotheses of `QSPBranch.pi_eq_four_squares` -/

/-- The change of frame `H` preserves `Σ_i ‖v_i‖²`. -/
theorem Hm_norm_sq (v : Fin 2 → ℂ) : ∑ i, ‖(Hm *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have e0 : (Hm *ᵥ v) 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v 0 + v 1) := by
    simp [Hm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have e1 : (Hm *ᵥ v) 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v 0 - v 1) := by
    simp [Hm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hs : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [Fin.sum_univ_two, e0, e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, hs, Complex.normSq_add,
    Complex.normSq_sub]
  ring

/-- **The first equality of Proposition 5.2 for the circuit.** With `(a_E, b_E) = H c_0` and `(a_0, b_0) = H c_{L+1}`
(the extreme coefficients of the state after the change of frame `H`): `Π = ‖a_0‖² + ‖a_E‖² + ‖b_0‖² + ‖b_E‖²`. -/
theorem pi_eq_four_squares_circuit (L : ℕ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (s0 : Fin 2) :
    noFlipProd L W =
      ‖(Hm *ᵥ fun s => stateCoeff W s0 s (L + 1)) 0‖ ^ 2 + ‖(Hm *ᵥ fun s => stateCoeff W s0 s 0) 0‖ ^ 2 +
      ‖(Hm *ᵥ fun s => stateCoeff W s0 s (L + 1)) 1‖ ^ 2 + ‖(Hm *ᵥ fun s => stateCoeff W s0 s 0) 1‖ ^ 2 := by
  have hT1 := Hm_norm_sq (fun s => stateCoeff W s0 s 0)
  have hT2 := extreme_norm_one L W hW s0
  have hB1 := Hm_norm_sq (fun s => stateCoeff W s0 s (L + 1))
  have hB2 := extreme_norm_zero L W hW s0
  have hS := col_norm_sq _ (hW 0) s0
  simp only [Fin.sum_univ_two] at hT1 hT2 hB1 hB2 hS
  linear_combination -hT1 - hT2 - hB1 - hB2 - noFlipProd L W * hS

end PathExpansion

#print axioms PathExpansion.state_fourier
#print axioms PathExpansion.stateCoeff_zero
#print axioms PathExpansion.stateCoeff_last
#print axioms PathExpansion.amp_constPath
#print axioms PathExpansion.extreme_norm_one
#print axioms PathExpansion.extreme_norm_zero
#print axioms PathExpansion.Hm_norm_sq
#print axioms PathExpansion.pi_eq_four_squares_circuit
