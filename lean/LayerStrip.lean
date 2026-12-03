/-
LayerStrip.lean — Lemma A.15 (realisations of a branch), the layer-stripping core (compiled 20 Nov 2026, round 5; written by Claude).

Encoding frame, input basis state s0, readout diagonal. Two circuits with the same state polynomials (a, b), i.e. the same state
coefficients c_n(s) (`PathExpansion.stateCoeff`), are related by the gauge torus, layer by layer from the top:

  * `zeros_snoc`, `stateCoeff_succ`   the state coefficients after one more layer: c(s)_m = (W_E · (c'_0(m−1), c'_1(m)))_s, where c' are
                                      the coefficients of the circuit without its last gate (label 0 shifts the count by one);
  * `peel`                            the linear-algebra step: if U v_m = U' v'_m for all m, with v_0, v'_0 zero in component 0 and
                                      v_{N+1}, v'_{N+1} zero in component 1, and v_0 ≠ 0 in component 1 or v_{N+1} ≠ 0 in component 0,
                                      then U' = U diag(ḡ) and v'_m = diag(g) v_m with |g_i| = 1;
  * `stateCoeff_diag_last`            multiplying the last gate by diag(d) multiplies c(s) by d_s;
  * `NonDeg`                          at every depth the state before the next gate has a non-zero extreme coefficient (an all-1 or
                                      all-0 path survives); round 2 derives it from q_l < 1 for the middle gates;
  * `Related`                         the gauge relation, peeled from the top: W'_E = W_E diag(ḡ), and the rest is related after
                                      diag(ḡ) is pushed into the gate below; at the bottom W'_0 e_{s0} = W_0 e_{s0};
  * `strip`                           **the same state coefficients and `NonDeg` imply `Related`.**

Round 2 (planned): `NonDeg` from q_l < 1; the step "same function and root choices ⇒ (a, b) equal up to unit factors" (same roots and
the same Mahler measure), and the unit factors as a readout rotation diag(u_a, u_b) of the last gate.
-/
import Mathlib
import PathStructure
import PathExpansion
import EndGateCircuit

open Finset Matrix PathStructure PathExpansion

noncomputable section

namespace LayerStrip

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- The circuit without its last gate. -/
abbrev drop {L : ℕ} (W : Fin (L + 1 + 1) → M2) : Fin (L + 1) → M2 := fun i => W i.castSucc

/-! ## One more layer -/

lemma zeros_snoc {S : Type} (lab : S → Fin 2) {L : ℕ} (σ' : Path S L) (a : S) :
    zeros lab (Fin.snoc σ' a : Path S (L + 1)) = zeros lab σ' + if lab (σ' (Fin.last (L + 1))) = 0 then 1 else 0 := by
  unfold zeros
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have h1 : ∀ k : Fin L, (PathStructure.interior (Fin.castSucc k) : Fin (L + 1 + 2)) = Fin.castSucc (PathStructure.interior k) := by
    intro k; ext; simp [PathStructure.interior]
  have h2 : (PathStructure.interior (Fin.last L) : Fin (L + 1 + 2)) = Fin.castSucc (Fin.last (L + 1)) := by
    ext; simp [PathStructure.interior]
  simp only [h1, h2, Fin.snoc_castSucc]

/-- The coefficient vector entering the last gate at count `m`: `(c_0(m − 1), c_1(m))`, with `c_0(−1) = 0`. -/
def shiftVec (c : Fin 2 → ℕ → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  fun t => if t = 0 then (if m = 0 then 0 else c 0 (m - 1)) else c 1 m

lemma shiftVec_zero (c : Fin 2 → ℕ → ℂ) (m : ℕ) : shiftVec c m 0 = if m = 0 then 0 else c 0 (m - 1) := by
  simp [shiftVec]

lemma shiftVec_one (c : Fin 2 → ℕ → ℂ) (m : ℕ) : shiftVec c m 1 = c 1 m := by
  simp [shiftVec]

/-- `c_n(s) = 0` for `n > L`: a path has at most `L` interior points. -/
lemma stateCoeff_eq_zero_of_lt {L : ℕ} (W : Fin (L + 1) → M2) (s0 s : Fin 2) (n : ℕ) (hn : L < n) :
    stateCoeff W s0 s n = 0 := by
  unfold stateCoeff
  refine Finset.sum_eq_zero fun σ _ => if_neg ?_
  rintro ⟨-, -, h⟩
  have := zeros_le (id : Fin 2 → Fin 2) σ
  omega

/-- Depth 0: `c_0(s) = W_0[s, s0]`. -/
lemma stateCoeff_depth0 (W : Fin (0 + 1) → M2) (s0 s : Fin 2) : stateCoeff W s0 s 0 = W 0 s s0 := by
  rw [stateCoeff_zero]
  simp [amp, constPath]

/-- **The state coefficients after one more layer.** -/
theorem stateCoeff_succ (L : ℕ) (W : Fin (L + 1 + 1) → M2) (s0 s : Fin 2) (m : ℕ) :
    stateCoeff W s0 s m = (W (Fin.last (L + 1)) *ᵥ shiftVec (stateCoeff (drop W) s0) m) s := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [shiftVec_zero, shiftVec_one]
  unfold stateCoeff
  -- `drop W` and the `fun i => W i.castSucc` of `amp_snoc` must be the same term for `ring1`
  rw [show drop W = (fun i => W i.castSucc) from rfl]
  rw [sum_path_succ, Fintype.sum_eq_single s]
  · simp only [snoc_zero, snoc_last, zeros_snoc, amp_snoc, id, true_and]
    by_cases hm : m = 0
    · rw [if_pos hm, mul_zero, zero_add, Finset.mul_sum]
      refine sum_congr rfl fun σ' _ => ?_
      by_cases h0 : σ' 0 = s0
      · simp only [h0, true_and]
        generalize σ' (Fin.last (L + 1)) = b
        fin_cases b <;> split_ifs <;> first | omega | ring1 | (simp only [mul_zero]; exact mul_comm _ _) | simp_all
      · simp [h0]
    · rw [if_neg hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun σ' _ => ?_
      by_cases h0 : σ' 0 = s0
      · simp only [h0, true_and]
        generalize σ' (Fin.last (L + 1)) = b
        fin_cases b <;> split_ifs <;> first | omega | ring1 | (simp only [mul_zero, add_zero, zero_add]; exact mul_comm _ _) | (simp_all; done) | (simp_all; omega)
      · simp [h0]
  · intro a ha
    exact sum_eq_zero fun σ' _ => if_neg (fun hh => ha (by rw [← hh.2.1, snoc_last]))

/-! ## The linear-algebra step -/

lemma unit_star_mul (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]; simp

lemma diag_mem (g : Fin 2 → ℂ) (hg : ∀ i, ‖g i‖ = 1) : diagonal g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact unit_star_mul (g i) (hg i)

/-- **Peeling one layer.** -/
lemma peel (U U' : M2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (v v' : ℕ → Fin 2 → ℂ) (N : ℕ) (h : ∀ m, U *ᵥ v m = U' *ᵥ v' m)
    (hv0 : v' 0 0 = 0) (hvN : v' (N + 1) 1 = 0) (hw0 : v 0 0 = 0) (hwN : v (N + 1) 1 = 0)
    (hnd : v 0 1 ≠ 0 ∨ v (N + 1) 0 ≠ 0) :
    ∃ g : Fin 2 → ℂ, (∀ i, ‖g i‖ = 1) ∧ (∀ m i, v' m i = g i * v m i) ∧ U' = U * diagonal (star g) := by
  set V := star U' * U with hVdef
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := mul_mem (Unitary.star_mem hU') hU
  have hv' : ∀ m, v' m = V *ᵥ v m := by
    intro m
    have hu : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp hU'
    rw [hVdef, ← Matrix.mulVec_mulVec, h m, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have e1 : V 0 1 * v 0 1 = 0 := by
    have := congrFun (hv' 0) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0, hv0, mul_zero, zero_add] at this
    exact this.symm
  have e2 : V 1 0 * v (N + 1) 0 = 0 := by
    have := congrFun (hv' (N + 1)) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hwN, hvN, mul_zero, add_zero] at this
    exact this.symm
  have hc := col_norm_sq V hV 0
  have hr := EndGateCircuit.row_norm_sq V hV 0
  simp only [Fin.sum_univ_two] at hc hr
  have heq : ‖V 1 0‖ ^ 2 = ‖V 0 1‖ ^ 2 := by linarith
  have hoff : V 0 1 = 0 ∧ V 1 0 = 0 := by
    rcases hnd with h1 | h1
    · have a : V 0 1 = 0 := (mul_eq_zero.mp e1).resolve_right h1
      refine ⟨a, ?_⟩
      rw [a] at heq
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by rw [heq]; simp))
    · have a : V 1 0 = 0 := (mul_eq_zero.mp e2).resolve_right h1
      refine ⟨?_, a⟩
      rw [a] at heq
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by rw [← heq]; simp))
  obtain ⟨h01, h10⟩ := hoff
  have hc0 := col_norm_sq V hV 0
  have hc1 := col_norm_sq V hV 1
  simp only [Fin.sum_univ_two, h01, h10, norm_zero] at hc0 hc1
  have n0 : ‖V 0 0‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [one_pow]; linarith)
  have n1 : ‖V 1 1‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [one_pow]; linarith)
  refine ⟨fun i => V i i, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact n0
    · exact n1
  · intro m i
    rw [hv' m]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10]
  · have hVd : V = diagonal (fun i => V i i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
    have hVV : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    have hUV : U = U' * V := by
      rw [hVdef, ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU', one_mul]
    calc U' = U' * (V * star V) := by rw [hVV, mul_one]
      _ = U * star V := by rw [← mul_assoc, ← hUV]
      _ = U * diagonal (star fun i => V i i) := by
        conv_lhs => rw [hVd]
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- Multiplying the last gate by `diag(d)` multiplies `c_n(s)` by `d_s`. -/
lemma stateCoeff_diag_last {L : ℕ} (W : Fin (L + 1) → M2) (d : Fin 2 → ℂ) (s0 s : Fin 2) (n : ℕ) :
    stateCoeff (Function.update W (Fin.last L) (diagonal d * W (Fin.last L))) s0 s n = d s * stateCoeff W s0 s n := by
  unfold stateCoeff
  rw [Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · unfold amp
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hu : ∀ l : Fin L, Function.update W (Fin.last L) (diagonal d * W (Fin.last L)) l.castSucc = W l.castSucc :=
      fun l => Function.update_of_ne (Fin.castSucc_lt_last l).ne _ _
    simp only [hu, Function.update_self, Matrix.diagonal_mul, Fin.succ_last, h.2.1]
    ring
  · rw [mul_zero]

/-! ## The gauge relation and the stripping theorem -/

/-- At every depth the state before the next gate keeps an extreme coefficient: the all-1 path (`c_1(0)`) or the all-0 path
(`c_0(L)`). -/
def NonDeg (s0 : Fin 2) : (L : ℕ) → (Fin (L + 1) → M2) → Prop
  | 0, _ => True
  | L + 1, W => (stateCoeff (drop W) s0 1 0 ≠ 0 ∨ stateCoeff (drop W) s0 0 L ≠ 0) ∧ NonDeg s0 L (drop W)

/-- The gauge relation, peeled from the top: `W'_E = W_E diag(ḡ)` with `|g_i| = 1`, and the circuits below are related after
`diag(ḡ)` is pushed into the gate below (it commutes with the encoding); at the bottom `W'_0 e_{s0} = W_0 e_{s0}`. -/
def Related (s0 : Fin 2) : (L : ℕ) → (Fin (L + 1) → M2) → (Fin (L + 1) → M2) → Prop
  | 0, W, W' => ∀ s, W' 0 s s0 = W 0 s s0
  | L + 1, W, W' => ∃ g : Fin 2 → ℂ, (∀ i, ‖g i‖ = 1) ∧ W' (Fin.last (L + 1)) = W (Fin.last (L + 1)) * diagonal (star g) ∧
      Related s0 L (drop W) (Function.update (drop W') (Fin.last L) (diagonal (star g) * drop W' (Fin.last L)))

/-- **Layer stripping** (Lemma A.15, core): unitary circuits with the same state coefficients, the first non-degenerate, are
related by the gauge torus. -/
theorem strip (s0 : Fin 2) : ∀ (L : ℕ) (W W' : Fin (L + 1) → M2),
    (∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) → (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) → NonDeg s0 L W →
    (∀ s n, stateCoeff W s0 s n = stateCoeff W' s0 s n) → Related s0 L W W'
  | 0, W, W', _, _, _, h => by
    simp only [Related]
    intro s
    rw [← stateCoeff_depth0 W' s0 s, ← stateCoeff_depth0 W s0 s, h s 0]
  | L + 1, W, W', hW, hW', hnd, h => by
    simp only [NonDeg] at hnd
    obtain ⟨hnd1, hnd2⟩ := hnd
    have hrec : ∀ m, W (Fin.last (L + 1)) *ᵥ shiftVec (stateCoeff (drop W) s0) m =
        W' (Fin.last (L + 1)) *ᵥ shiftVec (stateCoeff (drop W') s0) m := by
      intro m; funext s
      rw [← stateCoeff_succ L W s0 s m, ← stateCoeff_succ L W' s0 s m]
      exact h s m
    have z0 : ∀ V : Fin (L + 1 + 1) → M2, shiftVec (stateCoeff (drop V) s0) 0 0 = 0 := fun V => by
      rw [shiftVec_zero, if_pos rfl]
    have zN : ∀ V : Fin (L + 1 + 1) → M2, shiftVec (stateCoeff (drop V) s0) (L + 1) 1 = 0 := fun V => by
      rw [shiftVec_one]; exact stateCoeff_eq_zero_of_lt _ _ _ _ (by omega)
    have hnd' : shiftVec (stateCoeff (drop W) s0) 0 1 ≠ 0 ∨ shiftVec (stateCoeff (drop W) s0) (L + 1) 0 ≠ 0 := by
      rw [shiftVec_one, shiftVec_zero, if_neg (by omega), Nat.add_sub_cancel]
      exact hnd1
    obtain ⟨g, hg, hv, hU⟩ := peel _ _ (hW _) (hW' _) _ _ L hrec (z0 W') (zN W') (z0 W) (zN W) hnd'
    -- c'_t(n) = g_t c_t(n)
    have hc : ∀ t n, stateCoeff (drop W') s0 t n = g t * stateCoeff (drop W) s0 t n := by
      intro t n
      fin_cases t
      · have := hv (n + 1) 0
        rw [shiftVec_zero, shiftVec_zero, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
        exact this
      · have := hv n 1
        rw [shiftVec_one, shiftVec_one] at this
        exact this
    have hsame : ∀ s n, stateCoeff (drop W) s0 s n =
        stateCoeff (Function.update (drop W') (Fin.last L) (diagonal (star g) * drop W' (Fin.last L))) s0 s n := by
      intro s n
      rw [stateCoeff_diag_last, hc s n, ← mul_assoc, Pi.star_apply, unit_star_mul _ (hg s), one_mul]
    have hW'' : ∀ l, Function.update (drop W') (Fin.last L) (diagonal (star g) * drop W' (Fin.last L)) l ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
      intro l
      by_cases hl : l = Fin.last L
      · subst hl
        rw [Function.update_self]
        exact mul_mem (diag_mem _ (fun i => by rw [Pi.star_apply, norm_star]; exact hg i)) (hW' _)
      · rw [Function.update_of_ne hl]
        exact hW' _
    simp only [Related]
    exact ⟨g, hg, hU, strip s0 L (drop W) _ (fun l => hW _) hW'' hnd2 hsame⟩

end LayerStrip

#print axioms LayerStrip.zeros_snoc
#print axioms LayerStrip.stateCoeff_succ
#print axioms LayerStrip.peel
#print axioms LayerStrip.stateCoeff_diag_last
#print axioms LayerStrip.strip
