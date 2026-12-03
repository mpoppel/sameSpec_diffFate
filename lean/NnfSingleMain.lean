/-
NnfSingleMain.lean — Theorem A.19, single flip, step 2: ‖D_SᵀD_S − I‖ ≤ q (round 1, 1 Dec 2026; written by Claude).

If at most one middle gate has a nonzero flip amplitude (`OneFlip`), every row sum of |G − I| on S is at most Σ_{l=1}^{E−1} |β_l|² (which is
q_j for the flipping gate j, and 0 if none flips), so `single_upper`: |θᵀGθ − ‖θ‖²| ≤ (Σ_l |β_l|²)‖θ‖² for θ supported on S.
Same route as `NnfMain` (Schur test, coefficient bounds, reindexing), with the row bounds of `NnfSingle`.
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
import NnfMain
import NnfSingle

open Matrix StateGram GramAverage NnfWalk NnfProd NnfLink NnfRows NnfMain NnfSingle

noncomputable section

namespace NnfSingleMain

variable {L : ℕ}

/-- At most one middle gate flips. -/
def OneFlip (V : Fin (L + 1) → M2) : Prop :=
  ∀ i ∈ Finset.Ico 1 L, ∀ j ∈ Finset.Ico 1 L, bt V i ≠ 0 → bt V j ≠ 0 → i = j

lemma one_up (V : Fin (L + 1) → M2) (h : OneFlip V) (l : ℕ) (hl1 : 1 ≤ l) :
    One (fun k => bt V (l + k)) (L - l) := by
  intro i hi j hj hbi hbj
  have := h (l + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (l + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hbi hbj
  omega

lemma one_down (V : Fin (L + 1) → M2) (h : OneFlip V) (l : ℕ) (hl : l ≤ L) :
    One (fun k => bt V (l - 1 - k)) (l - 1) := by
  intro i hi j hj hbi hbj
  have := h (l - 1 - i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (l - 1 - j)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hbi hbj
  omega

theorem rowU1 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hone : OneFlip V) (l : ℕ) (c : Fin 3) (hl1 : 1 ≤ l) (hl : l ≤ L) (hc : c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l l' c c' else 0) else 0) ≤
      ∑ k ∈ Finset.range (L - l), bt V (l + k) ^ 2 := by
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
  exact up_single (fun k => bt V (l + k)) (fun k => bt_nonneg V _) c hc 0 (phiO_zero c) (L - l)
    (one_up V hone l hl1)

theorem rowU01 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hone : OneFlip V) (c : Fin 3) :
    ∑ l' ∈ Finset.range (L + 1), (if 0 < l' then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ 0 l' c c' else 0) else 0) ≤
      ∑ k ∈ Finset.range (L - 1), bt V (1 + k) ^ 2 := by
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
  have hq : 0 ≤ ∑ k ∈ Finset.range (L - 1), bt V (1 + k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hc : c = 1
  · subst hc
    exact (up_single_ax (fun k => bt V (1 + k)) (fun k => bt_nonneg V _) (L - 1) (one_up V hone 1 le_rfl)).trans hq
  · exact up_single (fun k => bt V (1 + k)) (fun k => bt_nonneg V _) c hc (NnfGate.chg c) (phiO_chg c hc) (L - 1)
      (one_up V hone 1 le_rfl)

theorem rowD1 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hone : OneFlip V) (l : ℕ) (c : Fin 3) (hl1 : 1 ≤ l) (hl : l ≤ L) (hc : c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l' < l then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' l c' c else 0) else 0) ≤
      ∑ k ∈ Finset.range (l - 1), bt V (l - 1 - k) ^ 2 := by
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
  have hrd := down_single (fun k => bt V (l - 1 - k)) (fun k => bt_nonneg V _) c hc (l - 1) (one_down V hone l hl)
  linarith

lemma split_gen (f : ℕ → ℝ) (l n : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ n) :
    ∑ k ∈ Finset.range (l - 1), f (l - 1 - k) + ∑ k ∈ Finset.range (n - l), f (l + k) =
      ∑ k ∈ Finset.range (n - 1), f (1 + k) := by
  rw [show n - 1 = (l - 1) + (n - l) by omega, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_range_reflect (fun j => f (1 + j)) (l - 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    show f (l - 1 - k) = f (1 + (l - 1 - 1 - k))
    congr 1
    omega
  · refine Finset.sum_congr rfl fun k _ => ?_
    show f (l + k) = f (1 + (l - 1 + k))
    congr 1
    omega

lemma q_eq (V : Fin (L + 1) → M2) :
    ∑ j ∈ Finset.Ico 1 L, bt V j ^ 2 = ∑ k ∈ Finset.range (L - 1), bt V (1 + k) ^ 2 := by
  rw [Finset.sum_Ico_eq_sum_range]

theorem row_total1 (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hone : OneFlip V) (l : ℕ) (c : Fin 3) (hl : l ≤ L) (hm : l = 0 ∨ c ≠ 1) :
    ∑ l' ∈ Finset.range (L + 1), (if l = l' then 0 else ∑ c', (if l' = 0 ∨ c' ≠ 1 then KK V x₀ l l' c c' else 0)) ≤
      ∑ j ∈ Finset.Ico 1 L, bt V j ^ 2 := by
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
  rw [hsplit, q_eq V]
  by_cases hl0 : l = 0
  · subst hl0
    have hD : ∑ l' ∈ Finset.range (L + 1),
        (if l' < 0 then ∑ c', (if l' = 0 ∨ c' ≠ 1 then kap V x₀ l' 0 c' c else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun l' _ => if_neg (Nat.not_lt_zero l')
    rw [hD, add_zero]
    exact rowU01 V hV x₀ hone c
  · have hc : c ≠ 1 := hm.resolve_left hl0
    have hU := rowU1 V hV x₀ hone l c (by omega) hl hc
    have hD := rowD1 V hV x₀ hone l c (by omega) hl hc
    have hs := split_gen (fun j => bt V j ^ 2) l L (by omega) hl
    linarith

theorem hrow1 (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0) (hone : OneFlip V) :
    ∀ l ∈ Finset.range (L + 1), ∀ c, ‖uu θ V l c‖ ≠ 0 →
      ∑ l' ∈ Finset.range (L + 1), (if l = l' then 0 else ∑ c', (if ‖uu θ V l' c'‖ = 0 then 0 else KK V x₀ l l' c c')) ≤
        ∑ j ∈ Finset.Ico 1 L, bt V j ^ 2 := by
  intro l hl c hc
  rw [Finset.mem_range] at hl
  have hmk : ∀ l' c', ‖uu θ V l' c'‖ ≠ 0 → l' = 0 ∨ c' ≠ 1 := by
    intro l' c' h
    by_contra h2
    push_neg at h2
    obtain ⟨h3, h4⟩ := h2
    subst h4
    exact h (by rw [uu_one θ V hθ l' h3, norm_zero])
  refine le_trans ?_ (row_total1 V hV x₀ hone l c (by omega) (hmk l c hc))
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

/-- **One flip: |θᵀGθ − ‖θ‖²| ≤ (Σ_l |β_l|²) ‖θ‖²** for θ supported on S. -/
theorem single_upper (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (θ : Fin (L + 1) × Fin 3 → ℝ) (hθ : ∀ l : Fin (L + 1), l ≠ 0 → θ (l, 0) = 0) (hone : OneFlip V) :
    |θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ| ≤ (∑ j ∈ Finset.Ico 1 L, bt V j ^ 2) * (θ ⬝ᵥ θ) := by
  have hN : 0 < 2 * L + 1 := by omega
  rw [quad_split V hV (eqGrid L x₀) hN θ, avg_sum2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' =>
    pair_abs θ V hV x₀ l l' (by rw [Finset.mem_range] at hl; omega) (by rw [Finset.mem_range] at hl'; omega)).trans ?_
  refine (schur (Finset.range (L + 1)) (fun l c => ‖uu θ V l c‖) (fun l c => norm_nonneg _) (KK V x₀)
    (KK_nonneg V x₀) (KK_sym V x₀) _ (hrow1 θ V hV x₀ hθ hone)).trans (le_of_eq ?_)
  rw [norm_total θ V hV]

end NnfSingleMain

#print axioms NnfSingleMain.row_total1
#print axioms NnfSingleMain.single_upper
