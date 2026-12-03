/-
NnfMain.lean — Theorem A.19 (steering near the no-flip point), main bound (round 1, 1 Dec 2026; written by Claude).

Paper (Theorem A.19). For all gates, every singular value σ of D_S satisfies |σ² − 1| ≤ s² + τ(s), τ(s) = cosh 2s + 2e^{2s} − 3 − 4s − 6s²,
with s = Σ_{l=1}^{E−1} |β_l| and |β_l| the flip amplitude of middle gate l in the encoding basis.

Here (E = L, gates `V : Fin (L+1) → SU(2)`, E_x the average over the equispaced grid `eqGrid L x₀` of 2L+1 points, which is exact for
the trigonometric polynomials involved):
  * `GS V xs` (`NnfLink`) is the Gram matrix of all gate coordinates; D_SᵀD_S is its restriction to S, i.e. its quadratic form on
    vectors θ with θ(l, X) = 0 for l ≥ 1. The statement "every singular value σ of D_S satisfies |σ² − 1| ≤ b" is stated in Rayleigh
    form, |θᵀGθ − ‖θ‖²| ≤ b‖θ‖² for all such θ (as for Proposition A.23);
  * `bt V j = |β_j|` is the modulus of the off-diagonal frame entry of W_j (`NnfGate.flip_sq`: |β_j|² is the flip probability q_j);
  * `nnf_rayleigh`: the bound with s = Σ_{j ∈ [1, L)} bt V j.

Route (as in the paper's proof, paragraphs "Schur test" to "Rows"; see `NnfHarvest`, `NnfRows`): θᵀ(G − I)θ is the average of the
cross terms (`quad_split`), each cross term is bounded by walk coefficients (`pair_abs`), the Schur test in AM-GM form (`schur`) reduces
the bound to row sums, and every row sum is at most s² + τ(s) (`row_total`, from `NnfRows`).
-/
import Mathlib
import StateGram
import GramAverage
import GateControl
import NnfGate
import NnfWalk
import NnfMass
import NnfHarvest
import NnfRows
import NnfProd
import NnfLink

open Matrix StateGram GramAverage NnfWalk NnfProd NnfLink NnfRows

noncomputable section

namespace NnfMain

variable {L : ℕ}

/-! ## Amplitudes, coefficients, vectors -/

/-- `|β_j|`: the modulus of the off-diagonal frame entry of gate `j`. -/
def bt (V : Fin (L + 1) → M2) (j : ℕ) : ℝ := ‖fb (extB V j)‖

lemma bt_nonneg (V : Fin (L + 1) → M2) (j : ℕ) : 0 ≤ bt V j := norm_nonneg _

lemma TU_bt (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (j : ℕ) (d d' : Fin 3) :
    ‖TU (extB V j) d d'‖ ≤ NnfGate.wgt (bt V j) d d' :=
  TU_le (GateControl.extB_SU V hV j) d d'

/-- The charge matrix of the cross term (m, l), m < l. -/
def At (V : Fin (L + 1) → M2) (m l : ℕ) (x : ℝ) : M3 :=
  if m = 0 then Dm x * prodUp (fun j => TU (extB V j)) x 1 (l - 1)
  else prodUp (fun j => TU (extB V j)) x m (l - m)

lemma At_zero (V : Fin (L + 1) → M2) (l : ℕ) (x : ℝ) :
    At V 0 l x = Dm x * prodUp (fun j => TU (extB V j)) x 1 (l - 1) := if_pos rfl

lemma At_pos (V : Fin (L + 1) → M2) {m : ℕ} (h : m ≠ 0) (l : ℕ) (x : ℝ) :
    At V m l x = prodUp (fun j => TU (extB V j)) x m (l - m) := if_neg h

/-- `|E_x (At)_{cc'}|`. -/
def kap (V : Fin (L + 1) → M2) (x₀ : ℝ) (m l : ℕ) (c c' : Fin 3) : ℝ :=
  ‖∑ t, At V m l (eqGrid L x₀ t) c c'‖ / ((2 * L + 1 : ℕ) : ℝ)

lemma kap_nonneg (V : Fin (L + 1) → M2) (x₀ : ℝ) (m l : ℕ) (c c' : Fin 3) : 0 ≤ kap V x₀ m l c c' :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

/-- The coefficient of an ordered pair. -/
def KK (V : Fin (L + 1) → M2) (x₀ : ℝ) (l l' : ℕ) (c c' : Fin 3) : ℝ :=
  if l < l' then kap V x₀ l l' c c' else kap V x₀ l' l c' c

lemma KK_nonneg (V : Fin (L + 1) → M2) (x₀ : ℝ) : ∀ l l' c c', 0 ≤ KK V x₀ l l' c c' := by
  intro l l' c c'
  unfold KK
  split_ifs
  · exact kap_nonneg V x₀ _ _ _ _
  · exact kap_nonneg V x₀ _ _ _ _

lemma KK_sym (V : Fin (L + 1) → M2) (x₀ : ℝ) : ∀ l l' c c', l ≠ l' → KK V x₀ l l' c c' = KK V x₀ l' l c' c := by
  intro l l' c c' h
  unfold KK
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [if_pos h1, if_neg (show ¬ l' < l by omega)]
  · rw [if_neg (show ¬ l < l' by omega), if_pos h1]

/-- Charge coordinates of the gate coordinates; for `W₀` after the orthogonal change `Ad(W₀)`. -/
def uu (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) (l : ℕ) : Fin 3 → ℂ :=
  if l = 0 then NnfGate.cv (adInv (extB V 0)ᴴ (θb θ 0)) else NnfGate.cv (θb θ l)

lemma uu_zero (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) :
    uu θ V 0 = NnfGate.cv (adInv (extB V 0)ᴴ (θb θ 0)) := if_pos rfl

lemma uu_pos (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) {l : ℕ} (h : l ≠ 0) :
    uu θ V l = NnfGate.cv (θb θ l) := if_neg h

lemma uu_one (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0)
    (l : ℕ) (h : l ≠ 0) : uu θ V l 1 = 0 := by
  rw [uu_pos θ V h]
  show (((if hl : l < L + 1 then θ (⟨l, hl⟩, 0) else 0 : ℝ)) : ℂ) = 0
  split_ifs with hl
  · rw [hθ ⟨l, hl⟩ (fun e => h (congrArg Fin.val e)), Complex.ofReal_zero]
  · exact Complex.ofReal_zero

lemma uu_sq (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (l : ℕ) : ∑ c, ‖uu θ V l c‖ ^ 2 = θb θ l ⬝ᵥ θb θ l := by
  by_cases h : l = 0
  · subst h
    have hU : extB V 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := mem_unitary_of_SU (GateControl.extB_SU V hV 0)
    have hH : (extB V 0)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      have := Unitary.star_mem hU
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [uu_zero, NnfGate.cv_norm, ← adInv_dot hH (θb θ 0) (θb θ 0)]
    simp only [dotProduct, sq]
  · rw [uu_pos θ V h, NnfGate.cv_norm]
    simp only [dotProduct, sq]

lemma norm_total (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∑ l ∈ Finset.range (L + 1), ∑ c, ‖uu θ V l c‖ ^ 2 = θ ⬝ᵥ θ := by
  rw [theta_dot]
  exact Finset.sum_congr rfl fun l _ => uu_sq θ V hV l

/-! ## Cross terms -/

lemma avg_sum2 {N : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → Fin N → ℝ) :
    GateBounds.avg (fun t => ∑ l ∈ s, ∑ l' ∈ s, g l l' t) = ∑ l ∈ s, ∑ l' ∈ s, GateBounds.avg (g l l') := by
  unfold GateBounds.avg
  have e : ∑ t, ∑ l ∈ s, ∑ l' ∈ s, g l l' t = ∑ l ∈ s, ∑ l' ∈ s, ∑ t, g l l' t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [e, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_div]

theorem pair_bound (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ) (m l : ℕ) (hml : m < l) (hl : l ≤ L) :
    |GateBounds.avg (fun t => av θ V m (eqGrid L x₀ t) ⬝ᵥ av θ V l (eqGrid L x₀ t))| ≤
      ∑ c, ∑ c', ‖uu θ V m c‖ * ‖uu θ V l c'‖ * kap V x₀ m l c c' := by
  have hN : 0 < 2 * L + 1 := by omega
  have hl0 : l ≠ 0 := by omega
  refine avg_re_bound hN (uu θ V m) (uu θ V l) (fun t => At V m l (eqGrid L x₀ t)) _ fun t => ?_
  dsimp only
  rw [uu_pos θ V hl0]
  by_cases hm : m = 0
  · subst hm
    rw [uu_zero, At_zero]
    exact pair_zero V hV θ l (by omega) _
  · rw [uu_pos θ V hm, At_pos V hm]
    exact pair_mid V hV θ m l hml _

theorem pair_abs (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ) (l l' : ℕ) (hl : l ≤ L) (hl' : l' ≤ L) :
    |GateBounds.avg (fun t => if l = l' then 0 else av θ V l (eqGrid L x₀ t) ⬝ᵥ av θ V l' (eqGrid L x₀ t))| ≤
      if l = l' then 0 else ∑ c, ∑ c', ‖uu θ V l c‖ * ‖uu θ V l' c'‖ * KK V x₀ l l' c c' := by
  by_cases h : l = l'
  · simp [h, GateBounds.avg]
  · simp only [if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simp only [KK, if_pos hlt]
      exact pair_bound θ V hV x₀ l l' hlt hl'
    · simp only [KK, if_neg (show ¬ l < l' by omega)]
      have hb := pair_bound θ V hV x₀ l' l hgt hl
      have e : (fun t => av θ V l (eqGrid L x₀ t) ⬝ᵥ av θ V l' (eqGrid L x₀ t)) =
          (fun t => av θ V l' (eqGrid L x₀ t) ⬝ᵥ av θ V l (eqGrid L x₀ t)) :=
        funext fun t => dotProduct_comm _ _
      rw [e]
      refine hb.trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring

/-! ## The Schur test in AM-GM form -/

def Qm (w : ℕ → Fin 3 → ℝ) (K : ℕ → ℕ → Fin 3 → Fin 3 → ℝ) (l l' : ℕ) (c c' : Fin 3) : ℝ :=
  if w l c = 0 ∨ w l' c' = 0 then 0 else K l l' c c'

lemma half_split (s : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    ∑ l ∈ s, ∑ l' ∈ s, (f l l' + g l l') / 2 = ((∑ l ∈ s, ∑ l' ∈ s, f l l') + ∑ l ∈ s, ∑ l' ∈ s, g l l') / 2 := by
  simp only [Finset.sum_div, Finset.sum_add_distrib, add_div]

theorem schur (s : Finset ℕ) (w : ℕ → Fin 3 → ℝ) (hw : ∀ l c, 0 ≤ w l c)
    (K : ℕ → ℕ → Fin 3 → Fin 3 → ℝ) (hK : ∀ l l' c c', 0 ≤ K l l' c c')
    (hsym : ∀ l l' c c', l ≠ l' → K l l' c c' = K l' l c' c) (M : ℝ)
    (hrow : ∀ l ∈ s, ∀ c, w l c ≠ 0 →
      ∑ l' ∈ s, (if l = l' then 0 else ∑ c', (if w l' c' = 0 then 0 else K l l' c c')) ≤ M) :
    ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', w l c * w l' c' * K l l' c c') ≤
      M * ∑ l ∈ s, ∑ c, w l c ^ 2 := by
  have hQsym : ∀ l l' c c', l ≠ l' → Qm w K l l' c c' = Qm w K l' l c' c := by
    intro l l' c c' h
    unfold Qm
    rw [hsym l l' c c' h]
    by_cases h1 : w l c = 0 <;> by_cases h2 : w l' c' = 0 <;> simp [h1, h2]
  have amgm : ∀ l l' c c', w l c * w l' c' * K l l' c c' ≤
      (Qm w K l l' c c' * w l c ^ 2 + Qm w K l l' c c' * w l' c' ^ 2) / 2 := by
    intro l l' c c'
    unfold Qm
    by_cases h1 : w l c = 0
    · simp [h1]
    · by_cases h2 : w l' c' = 0
      · simp [h2]
      · rw [if_neg (show ¬ (w l c = 0 ∨ w l' c' = 0) by tauto)]
        have := mul_nonneg (hK l l' c c') (sq_nonneg (w l c - w l' c'))
        nlinarith
  have hBA : ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l' c' ^ 2) =
      ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l c ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : b = a
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h)]
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hQsym b a y x h]
  have hA : ∀ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l c ^ 2) =
      ∑ c, w l c ^ 2 * ∑ l' ∈ s, (if l = l' then 0 else ∑ c', Qm w K l l' c c') := by
    intro l _
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs
    · simp
    · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  have hrow' : ∀ l ∈ s, ∀ c, w l c ^ 2 * ∑ l' ∈ s, (if l = l' then 0 else ∑ c', Qm w K l l' c c') ≤
      w l c ^ 2 * M := by
    intro l hl c
    by_cases h : w l c = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have e : ∀ l' c', Qm w K l l' c c' = if w l' c' = 0 then 0 else K l l' c c' := by
        intro l' c'
        unfold Qm
        by_cases h2 : w l' c' = 0 <;> simp [h, h2]
      simp only [e]
      exact hrow l hl c h
  calc ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', w l c * w l' c' * K l l' c c')
      ≤ ∑ l ∈ s, ∑ l' ∈ s, ((if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l c ^ 2) +
          (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l' c' ^ 2)) / 2 := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => ?_
        split_ifs
        · simp
        · rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_le_sum fun c' _ => ?_
          have := amgm l l' c c'
          linarith
    _ = ((∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l c ^ 2)) +
          ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l' c' ^ 2)) / 2 :=
        half_split s _ _
    _ = ∑ l ∈ s, ∑ l' ∈ s, (if l = l' then 0 else ∑ c, ∑ c', Qm w K l l' c c' * w l c ^ 2) := by
        rw [hBA]
        ring
    _ = ∑ l ∈ s, ∑ c, w l c ^ 2 * ∑ l' ∈ s, (if l = l' then 0 else ∑ c', Qm w K l l' c c') :=
        Finset.sum_congr rfl fun l hl => hA l hl
    _ ≤ ∑ l ∈ s, ∑ c, w l c ^ 2 * M :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun c _ => hrow' l hl c
    _ = M * ∑ l ∈ s, ∑ c, w l c ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring

/-! ## Coefficients bounded by the walks -/

theorem kap_up (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (m l : ℕ) (hm : 1 ≤ m) (hml : m < l) (hl : l ≤ L) (c c' : Fin 3) :
    kap V x₀ m l c c' ≤ ∑ o, Wu (fun k => bt V (m + k)) c 0 (l - m) o c' 0 := by
  have hL : 1 ≤ L := by omega
  have hN : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hA : ∀ t, At V m l (eqGrid L x₀ t) c c' =
      ex 0 (eqGrid L x₀ t) * prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) m (l - m) c c' := by
    intro t
    rw [At_pos V (by omega : m ≠ 0), ex_zero, one_mul]
  unfold kap
  rw [Finset.sum_congr rfl fun t _ => hA t,
    coef_up L hL x₀ (fun j => TU (extB V j)) m (l - m) c c' 0 (by rw [abs_zero]; omega),
    norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hN]
  exact up_bound (fun j => TU (extB V j)) (bt V) (bt_nonneg V) (TU_bt V hV) m (l - m) c c' 0

theorem kap_up0 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ L) (c c' : Fin 3) :
    kap V x₀ 0 l c c' ≤ ∑ o, Wu (fun k => bt V (1 + k)) c (NnfGate.chg c) (l - 1) o c' 0 := by
  have hL : 1 ≤ L := by omega
  have hN : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hA : ∀ t, At V 0 l (eqGrid L x₀ t) c c' =
      ex (NnfGate.chg c) (eqGrid L x₀ t) * prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) 1 (l - 1) c c' := by
    intro t
    rw [At_zero, Dm, Matrix.diagonal_mul]
  have hc := abs_chg_le c
  unfold kap
  rw [Finset.sum_congr rfl fun t _ => hA t,
    coef_up L hL x₀ (fun j => TU (extB V j)) 1 (l - 1) c c' (NnfGate.chg c)
      (by have h1 : ((l - 1 : ℕ) : ℤ) + 1 ≤ L := by omega
          linarith),
    norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hN]
  exact up_bound (fun j => TU (extB V j)) (bt V) (bt_nonneg V) (TU_bt V hV) 1 (l - 1) c c' (NnfGate.chg c)

theorem kap_down (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (m l : ℕ) (hm : 1 ≤ m) (hml : m < l) (hl : l ≤ L) (c' c : Fin 3) :
    kap V x₀ m l c' c ≤
      ∑ d, NnfGate.wgt (bt V m) d c' * ∑ o, Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - m - 1) o d 0 := by
  have hL : 1 ≤ L := by omega
  have hN : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨n, rfl⟩ : ∃ n, l = m + n + 1 := ⟨l - m - 1, by omega⟩
  have hA : ∀ t, At V m (m + n + 1) (eqGrid L x₀ t) c' c =
      prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) m (n + 1) c' c := by
    intro t
    rw [At_pos V (by omega : m ≠ 0), show m + n + 1 - m = n + 1 by omega]
  unfold kap
  rw [Finset.sum_congr rfl fun t _ => hA t,
    coef_entry L hL x₀ (fun j => TU (extB V j)) m n c' c (by omega),
    norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hN]
  have hb := entry_bound (fun j => TU (extB V j)) (bt V) (bt_nonneg V) (TU_bt V hV) m n c' c
  rw [show m + n + 1 - 1 = m + n by omega, show m + n + 1 - m - 1 = n by omega]
  exact hb

theorem kap_down0 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ L) (c' c : Fin 3) :
    kap V x₀ 0 l c' c ≤ ∑ o, Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - 1) o c' 0 := by
  have hL : 1 ≤ L := by omega
  have hN : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hA : ∀ t, At V 0 l (eqGrid L x₀ t) c' c =
      (Dm (eqGrid L x₀ t) * prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) 1 (l - 1)) c' c := by
    intro t
    rw [At_zero]
  unfold kap
  rw [Finset.sum_congr rfl fun t _ => hA t,
    coef_col L hL x₀ (fun j => TU (extB V j)) (l - 1) c' c (by omega),
    norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hN]
  exact col_bound (fun j => TU (extB V j)) (bt V) (bt_nonneg V) (TU_bt V hV) (l - 1) c' c

/-! ## Reindexing -/

lemma up_reindex (f : ℕ → ℝ) (l n : ℕ) (hl : l ≤ n) :
    ∑ l' ∈ Finset.range (n + 1), (if l < l' then f (l' - l - 1) else 0) = ∑ k ∈ Finset.range (n - l), f k := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range (n + 1)).filter (fun l' => l < l') = Finset.Ico (l + 1) (n + 1) := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf, Finset.sum_Ico_eq_sum_range, show n + 1 - (l + 1) = n - l by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  omega

lemma down_reindex (g : ℕ → ℝ) (l n : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ n) :
    ∑ l' ∈ Finset.range (n + 1), (if l' < l then g l' else 0) =
      g 0 + ∑ k ∈ Finset.range (l - 1), g (l - 1 - k) := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range (n + 1)).filter (fun l' => l' < l) = Finset.range l := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Finset.sum_range_succ', add_comm, Nat.add_sub_cancel]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => g (j + 1)) m]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  omega

lemma shift_sum (f : ℕ → ℝ) (n : ℕ) (h0 : f 0 = 0) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range (n - 1), f (k + 1) := by
  cases n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ', h0, add_zero, Nat.add_sub_cancel]

lemma msk_pos (l' : ℕ) (h : l' ≠ 0) (f : Fin 3 → ℝ) :
    ∑ c', (if l' = 0 ∨ c' ≠ 1 then f c' else 0) = f 0 + f 2 := by
  rw [Fin.sum_univ_three]
  simp [h]

lemma msk_zero (f : Fin 3 → ℝ) : ∑ c', (if (0 : ℕ) = 0 ∨ c' ≠ 1 then f c' else 0) = ∑ c', f c' := by
  simp

lemma phiO_zero (c : Fin 3) : NnfHarvest.phiO c 0 = 0 := by
  simp [NnfHarvest.phiO]

lemma start_zero_ne (c d : Fin 3) (hd : d ≠ 1) (o : Fin 4) : NnfMass.start c (NnfGate.chg c) o d 0 = 0 := by
  unfold NnfMass.start
  rw [if_neg]
  rintro ⟨-, hdc, h⟩
  rw [← hdc] at h
  fin_cases d
  · exact absurd h (by decide)
  · exact absurd rfl hd
  · exact absurd h (by decide)

lemma hz_start (c : Fin 3) : Hz (NnfMass.start c (NnfGate.chg c)) = 0 := by
  unfold Hz NnfHarvest.hv
  exact Finset.sum_eq_zero fun o _ => by
    rw [start_zero_ne c 0 (by decide) o, start_zero_ne c 2 (by decide) o, add_zero]

/-! ## Row sums -/

theorem rowU (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (l : ℕ) (c : Fin 3) (hl1 : 1 ≤ l) (hl : l ≤ L) (hc : c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l l' c c' else 0) else 0) ≤
      Fu (NnfMass.σs (fun k => bt V (l + k)) (L - l)) := by
  have hle : ∀ l' ∈ Finset.range (L + 1),
      (if l < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l l' c c' else 0) else 0) ≤
      (if l < l' then Hz (Wu (fun k => bt V (l + k)) c 0 (l' - l - 1 + 1)) else 0) := by
    intro l' hl'
    rw [Finset.mem_range] at hl'
    split_ifs with h
    · rw [msk_pos l' (by omega), show l' - l - 1 + 1 = l' - l by omega]
      have h0 := kap_up V hV x₀ l l' hl1 h (by omega) c 0
      have h2 := kap_up V hV x₀ l l' hl1 h (by omega) c 2
      unfold Hz NnfHarvest.hv
      rw [Finset.sum_add_distrib]
      linarith
    · exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [up_reindex (fun k => Hz (Wu (fun k => bt V (l + k)) c 0 (k + 1))) l L hl]
  exact row_up_pm (fun k => bt V (l + k)) (fun k => bt_nonneg V _) c hc 0 (phiO_zero c) (L - l)

theorem rowU0 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (c : Fin 3) :
    ∑ l' ∈ Finset.range (L + 1), (if 0 < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ 0 l' c c' else 0) else 0) ≤
      if c = 1 then Real.sqrt 2 * Fa (NnfMass.σs (fun k => bt V (1 + k)) (L - 1))
      else Fu (NnfMass.σs (fun k => bt V (1 + k)) (L - 1)) := by
  have hle : ∀ l' ∈ Finset.range (L + 1),
      (if 0 < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ 0 l' c c' else 0) else 0) ≤
      (if 0 < l' then Hz (Wu (fun k => bt V (1 + k)) c (NnfGate.chg c) (l' - 0 - 1)) else 0) := by
    intro l' hl'
    rw [Finset.mem_range] at hl'
    split_ifs with h
    · rw [msk_pos l' (by omega), show l' - 0 - 1 = l' - 1 by omega]
      have h0 := kap_up0 V hV x₀ l' h (by omega) c 0
      have h2 := kap_up0 V hV x₀ l' h (by omega) c 2
      unfold Hz NnfHarvest.hv
      rw [Finset.sum_add_distrib]
      linarith
    · exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [up_reindex (fun k => Hz (Wu (fun k => bt V (1 + k)) c (NnfGate.chg c) k)) 0 L (Nat.zero_le L), Nat.sub_zero,
    shift_sum (fun k => Hz (Wu (fun k => bt V (1 + k)) c (NnfGate.chg c) k)) L (hz_start c)]
  by_cases hc : c = 1
  · subst hc
    rw [if_pos rfl]
    exact row_up_ax (fun k => bt V (1 + k)) (fun k => bt_nonneg V _) (L - 1)
  · rw [if_neg hc]
    exact row_up_pm (fun k => bt V (1 + k)) (fun k => bt_nonneg V _) c hc (NnfGate.chg c) (phiO_chg c hc) (L - 1)

/-- The downward entries of row (l, c) at partner `l'`, bounded by the walk read from `l`. -/
def gD (V : Fin (L + 1) → M2) (l : ℕ) (c : Fin 3) (l' : ℕ) : ℝ :=
  if l' = 0 then
    Hz (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - 1)) + Az (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - 1))
  else
    (1 + bt V l' ^ 2) * Hz (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - l' - 1)) +
      2 * Real.sqrt 2 * bt V l' * Az (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) (l - l' - 1))

theorem rowD (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (l : ℕ) (c : Fin 3) (hl1 : 1 ≤ l) (hl : l ≤ L) (hc : c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l' < l then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' l c' c else 0) else 0) ≤
      Fu (NnfMass.σs (fun k => bt V (l - 1 - k)) (l - 1)) + hF (NnfMass.σs (fun k => bt V (l - 1 - k)) (l - 1)) +
        gF (NnfMass.σs (fun k => bt V (l - 1 - k)) (l - 1)) / Real.sqrt 2 := by
  have hle : ∀ l' ∈ Finset.range (L + 1),
      (if l' < l then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' l c' c else 0) else 0) ≤
      (if l' < l then gD V l c l' else 0) := by
    intro l' hl'
    rw [Finset.mem_range] at hl'
    split_ifs with h
    · by_cases h0 : l' = 0
      · subst h0
        rw [msk_zero, gD, if_pos rfl, Fin.sum_univ_three]
        have a0 := kap_down0 V hV x₀ l hl1 hl 0 c
        have a1 := kap_down0 V hV x₀ l hl1 hl 1 c
        have a2 := kap_down0 V hV x₀ l hl1 hl 2 c
        unfold Hz NnfHarvest.hv Az
        rw [Finset.sum_add_distrib]
        linarith
      · rw [msk_pos l' h0, gD, if_neg h0]
        have a0 := kap_down V hV x₀ l' l (by omega) h hl 0 c
        have a2 := kap_down V hV x₀ l' l (by omega) h hl 2 c
        rw [Fin.sum_univ_three, NnfHarvest.w00, NnfHarvest.w10, NnfHarvest.w20] at a0
        rw [Fin.sum_univ_three, NnfHarvest.w02, NnfHarvest.w12, NnfHarvest.w22] at a2
        unfold Hz NnfHarvest.hv Az
        rw [Finset.sum_add_distrib]
        linarith
    · exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [down_reindex (gD V l c) l L hl1 hl]
  have hk : ∀ k ∈ Finset.range (l - 1), gD V l c (l - 1 - k) =
      (1 + bt V (l - 1 - k) ^ 2) * Hz (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * bt V (l - 1 - k) * Az (Wu (fun k => bt V (l - 1 - k)) c (NnfGate.chg c) k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [gD, if_neg (show l - 1 - k ≠ 0 by omega), show l - (l - 1 - k) - 1 = k by omega]
  rw [Finset.sum_congr rfl hk, gD, if_pos rfl]
  have hrd := row_down (fun k => bt V (l - 1 - k)) (fun k => bt_nonneg V _) c hc (l - 1)
  linarith

lemma split_s (V : Fin (L + 1) → M2) (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ L) :
    NnfMass.σs (fun k => bt V (l - 1 - k)) (l - 1) + NnfMass.σs (fun k => bt V (l + k)) (L - l) =
      NnfMass.σs (fun k => bt V (1 + k)) (L - 1) := by
  simp only [NnfMass.σs]
  rw [show L - 1 = (l - 1) + (L - l) by omega, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_range_reflect (fun j => bt V (1 + j)) (l - 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    show bt V (l - 1 - k) = bt V (1 + (l - 1 - 1 - k))
    congr 1
    omega
  · refine Finset.sum_congr rfl fun k _ => ?_
    show bt V (l + k) = bt V (1 + (l - 1 + k))
    congr 1
    omega

theorem row_total (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (l : ℕ) (c : Fin 3) (hl : l ≤ L) (hm : l = 0 ∨ c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l = l' then 0 else ∑ c', (if l' = 0 ∨ c' ≠ 1 then KK V x₀ l l' c c' else 0)) ≤
      NnfMass.σs (fun k => bt V (1 + k)) (L - 1) ^ 2 + tau (NnfMass.σs (fun k => bt V (1 + k)) (L - 1)) := by
  have hsplit : (∑ l' ∈ Finset.range (L + 1),
      (if l = l' then 0 else ∑ c', (if l' = 0 ∨ c' ≠ 1 then KK V x₀ l l' c c' else 0))) =
      ∑ l' ∈ Finset.range (L + 1), (if l < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l l' c c' else 0) else 0) +
      ∑ l' ∈ Finset.range (L + 1), (if l' < l then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' l c' c else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rcases lt_trichotomy l l' with h | h | h
    · rw [if_neg (show ¬ l = l' by omega), if_pos h, if_neg (show ¬ l' < l by omega), add_zero]
      simp only [KK, if_pos h]
    · subst h
      simp
    · rw [if_neg (show ¬ l = l' by omega), if_neg (show ¬ l < l' by omega), if_pos h, zero_add]
      simp only [KK, if_neg (show ¬ l < l' by omega)]
  have s0 := σs_nonneg (fun k => bt V (1 + k)) (fun k => bt_nonneg V _) (L - 1)
  rw [hsplit]
  by_cases hl0 : l = 0
  · subst hl0
    have hD : ∑ l' ∈ Finset.range (L + 1),
        (if l' < 0 then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' 0 c' c else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun l' _ => if_neg (Nat.not_lt_zero l')
    rw [hD, add_zero]
    refine (rowU0 V hV x₀ c).trans ?_
    split_ifs
    · exact row_top_ax s0
    · exact row_top_pm s0
  · have hc : c ≠ 1 := hm.resolve_left hl0
    have hU := rowU V hV x₀ l c (by omega) hl hc
    have hD := rowD V hV x₀ l c (by omega) hl hc
    have hs := split_s V l (by omega) hl
    have ha := σs_nonneg (fun k => bt V (l + k)) (fun k => bt_nonneg V _) (L - l)
    have ha' := σs_nonneg (fun k => bt V (l - 1 - k)) (fun k => bt_nonneg V _) (l - 1)
    have hmid := row_mid ha ha'
      (show NnfMass.σs (fun k => bt V (l + k)) (L - l) + NnfMass.σs (fun k => bt V (l - 1 - k)) (l - 1) ≤
        NnfMass.σs (fun k => bt V (1 + k)) (L - 1) by linarith)
    linarith

theorem hrow (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0) :
    ∀ l ∈ Finset.range (L + 1), ∀ c, ‖uu θ V l c‖ ≠ 0 →
      ∑ l' ∈ Finset.range (L + 1), (if l = l' then 0 else ∑ c', (if ‖uu θ V l' c'‖ = 0 then 0 else KK V x₀ l l' c c')) ≤
        NnfMass.σs (fun k => bt V (1 + k)) (L - 1) ^ 2 + tau (NnfMass.σs (fun k => bt V (1 + k)) (L - 1)) := by
  intro l hl c hc
  rw [Finset.mem_range] at hl
  have hmk : ∀ l' c', ‖uu θ V l' c'‖ ≠ 0 → l' = 0 ∨ c' ≠ 1 := by
    intro l' c' h
    by_contra h2
    push_neg at h2
    obtain ⟨h3, h4⟩ := h2
    subst h4
    exact h (by rw [uu_one θ V hθ l' h3, norm_zero])
  refine le_trans ?_ (row_total V hV x₀ l c (by omega) (hmk l c hc))
  refine Finset.sum_le_sum fun l' _ => ?_
  split_ifs with h
  · exact le_rfl
  · refine Finset.sum_le_sum fun c' _ => ?_
    by_cases h1 : ‖uu θ V l' c'‖ = 0
    · rw [if_pos h1]
      split_ifs
      · exact KK_nonneg V x₀ l l' c c'
      · exact le_rfl
    · simp only [if_neg h1, if_pos (hmk l' c' h1), le_refl]

lemma s_eq (V : Fin (L + 1) → M2) :
    ∑ j ∈ Finset.Ico 1 L, bt V j = NnfMass.σs (fun k => bt V (1 + k)) (L - 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  rfl

/-! ## Theorem A.19 -/

/-- **Theorem A.19 (steering near the no-flip point)**, in Rayleigh form: for every θ supported on the coordinates S
(X, Y, Z of W₀; Y, Z of W₁, …, W_E), |θᵀGθ − ‖θ‖²| ≤ (s² + τ(s))‖θ‖² with s = Σ_{l=1}^{E−1} |β_l|. -/
theorem nnf_rayleigh (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (θ : Fin (L + 1) × Fin 3 → ℝ) (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0) :
    |θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ| ≤
      ((∑ j ∈ Finset.Ico 1 L, bt V j) ^ 2 + tau (∑ j ∈ Finset.Ico 1 L, bt V j)) * (θ ⬝ᵥ θ) := by
  have hN : 0 < 2 * L + 1 := by omega
  rw [s_eq V, quad_split V hV (eqGrid L x₀) hN θ, avg_sum2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' =>
    pair_abs θ V hV x₀ l l' (by rw [Finset.mem_range] at hl; omega) (by rw [Finset.mem_range] at hl'; omega)).trans ?_
  refine (schur (Finset.range (L + 1)) (fun l c => ‖uu θ V l c‖) (fun l c => norm_nonneg _) (KK V x₀)
    (KK_nonneg V x₀) (KK_sym V x₀) _ (hrow θ V hV x₀ hθ)).trans (le_of_eq ?_)
  rw [norm_total θ V hV]

end NnfMain

#print axioms NnfMain.schur
#print axioms NnfMain.row_total
#print axioms NnfMain.nnf_rayleigh
