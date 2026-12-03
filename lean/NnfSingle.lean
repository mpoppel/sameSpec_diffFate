/-
NnfSingle.lean — Theorem A.19, single flip, step 1: the row sums when at most one amplitude is nonzero (round 1, 1 Dec 2026; written by
Claude).

Paper (Theorem A.19, last sentence, and its proof, paragraph "One flip"): "every inflow vanishes except at W_j, paths have order at most
2, and the row sums are at most q_j". Here, on the walks of `NnfRows`: if among the amplitudes β_0, …, β_{K−1} passed at most one is
nonzero (`One`),
  * `ord_one`, `class3_zero`  the order of every path is 0, or at most 2 after the flipping gate;
  * `up_single`     upwards from charge ±1: the zero-sum mass at charge ±1, summed over the steps, is at most Σ_k β_k²;
  * `up_single_ax`  upwards from the axis: 0;
  * `down_single`   downwards from charge ±1: the weighted row sum of `row_down` is at most Σ_k β_k².
These replace (cosh 2σ − 1)/2 etc. of `NnfRows` in the single-flip case: before the flip all mass sits at order 0, so the inflows of
`NnfHarvest` vanish except at the flip, where they are at most β² (`inflow_pm0`, `inflow_ax0`).
-/
import Mathlib
import NnfGate
import NnfWalk
import NnfMass
import NnfHarvest
import NnfRows

open Finset NnfWalk NnfMass NnfHarvest NnfRows

noncomputable section

namespace NnfSingle

/-- At most one nonzero amplitude among the first `K`. -/
def One (β : ℕ → ℝ) (K : ℕ) : Prop := ∀ i < K, ∀ j < K, β i ≠ 0 → β j ≠ 0 → i = j

lemma σs_zero_of_one {β : ℕ → ℝ} {K k : ℕ} (h : One β K) (hk : k < K) (hb : β k ≠ 0) : σs β k = 0 := by
  unfold σs
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_contra hne
  have := h j (by omega) k hk hne hb
  omega

/-! ## Orders -/

lemma wgt_zero_ord (d d' : Fin 3) (h : ordInc d d' ≠ 0) : NnfGate.wgt 0 d d' = 0 := by
  fin_cases d <;> fin_cases d'
  · exact absurd ord00 h
  · show NnfGate.wgt 0 0 1 = 0
    rw [w01]; simp
  · show NnfGate.wgt 0 0 2 = 0
    rw [w02]; simp
  · show NnfGate.wgt 0 1 0 = 0
    rw [w10]; simp
  · exact absurd ord11 h
  · show NnfGate.wgt 0 1 2 = 0
    rw [w12]; simp
  · show NnfGate.wgt 0 2 0 = 0
    rw [w20]; simp
  · show NnfGate.wgt 0 2 1 = 0
    rw [w21]; simp
  · exact absurd ord22 h

lemma ordInc_le (d d' : Fin 3) : ordInc d d' ≤ 2 := by
  fin_cases d <;> fin_cases d' <;> decide

/-- **Orders with one flip.** -/
lemma ord_one (β : ℕ → ℝ) (b : Bool) (c : Fin 3) (S₀ : ℤ) (K : ℕ) (h : One β K) :
    ∀ k, k ≤ K → ∀ o d S, walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) k o d S ≠ 0 →
      o = 0 ∨ ((o : ℕ) ≤ 2 ∧ ∃ j < k, β j ≠ 0)
  | 0, _, o, d, S, hw => by
    left
    unfold walkW start at hw
    split_ifs at hw with hh
    · exact hh.1
    · exact absurd rfl hw
  | k + 1, hk, o', d', S, hw => by
    simp only [walkW, stepW] at hw
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
    split_ifs at hd with hc
    · have hκ : NnfGate.wgt (β k) d d' ≠ 0 := fun h0 => hd (by rw [h0, zero_mul])
      have hw' : walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) k o d (S - sh b d') ≠ 0 :=
        fun h0 => hd (by rw [h0, mul_zero])
      have ih := ord_one β b c S₀ K h k (by omega) o d _ hw'
      have hv : (o' : ℕ) = min 3 ((o : ℕ) + ordInc d d') := by rw [← hc]; rfl
      by_cases hb : β k = 0
      · have h0 : ordInc d d' = 0 := by
          by_contra hne
          rw [hb] at hκ
          exact hκ (wgt_zero_ord d d' hne)
        have heq : o' = o := by rw [← hc, h0]; exact capAdd_zero o
        rw [heq]
        rcases ih with h1 | ⟨h2, j, hj, hbj⟩
        · left; exact h1
        · right; exact ⟨h2, j, by omega, hbj⟩
      · have ho0 : o = 0 := by
          rcases ih with h1 | ⟨-, j, hj, hbj⟩
          · exact h1
          · exact absurd (h j (by omega) k (by omega) hbj hb) (by omega)
        have hov : (o : ℕ) = 0 := by rw [ho0]; rfl
        right
        refine ⟨?_, k, by omega, hb⟩
        have := ordInc_le d d'
        rw [hv]
        omega
    · exact absurd rfl hd

lemma class3_zero (β : ℕ → ℝ) (b : Bool) (c : Fin 3) (S₀ : ℤ) (K : ℕ) (h : One β K) :
    ∀ k, k ≤ K → ∀ d S, walkW (fun j => NnfGate.wgt (β j)) b (start c S₀) k 3 d S = 0 := by
  intro k hk d S
  by_contra hne
  rcases ord_one β b c S₀ K h k hk 3 d S hne with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide)
  · have : ((3 : Fin 4) : ℕ) = 3 := rfl
    omega

/-! ## Inflows before the flip -/

lemma inflow_pm0 {β : ℝ} (hβ : 0 ≤ β) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ)
    (hB : BndPm 0 (mass w R)) : ∑ o', inflow β w R o' ≤ β ^ 2 := by
  rw [inflow_sum]
  simp only [BndPm, Cc, Yc] at hB
  obtain ⟨c0, c1, c2, c3, y0, y1, y2, y3⟩ := hB
  have hc0 : Real.cosh (2 * 0) = 1 := by simp
  have hs0 : Real.sinh (2 * 0) = 0 := by simp
  rw [hc0] at c3
  rw [hs0] at y3
  have p : 0 ≤ Real.sqrt 2 * β := mul_nonneg (Real.sqrt_nonneg 2) hβ
  have a0 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 0 1) p
  have a1 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 1 1) p
  have a2 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 2 1) p
  have a3 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 3 1) p
  have hY : Real.sqrt 2 * (mass w R 0 1 + mass w R 1 1 + mass w R 2 1 + mass w R 3 1) ≤ 0 := by linarith
  have s2 := mul_le_mul_of_nonneg_left hY hβ
  have hC : (mass w R 0 0 + mass w R 0 2) + (mass w R 1 0 + mass w R 1 2) + (mass w R 2 0 + mass w R 2 2) +
      (mass w R 3 0 + mass w R 3 2) ≤ 1 := by linarith
  have s3 := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith

lemma inflow_ax0 {β : ℝ} (hβ : 0 ≤ β) (w : St) (hw : ∀ o d S, 0 ≤ w o d S) (R : ℤ)
    (hB : BndAx 0 (mass w R)) (h0 : wm w R 0 1 nz = 0) : ∑ o', inflow β w R o' ≤ 0 := by
  rw [inflow_sum]
  simp only [BndAx, Cc, Yc] at hB
  obtain ⟨c0, c1, c2, c3, y0, y1, y2, y3⟩ := hB
  have hc0 : Real.cosh (2 * 0) = 1 := by simp
  have hs0 : Real.sinh (2 * 0) = 0 := by simp
  rw [hs0] at c3
  rw [hc0] at y3
  have p : 0 ≤ Real.sqrt 2 * β := mul_nonneg (Real.sqrt_nonneg 2) hβ
  have a1 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 1 1) p
  have a2 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 2 1) p
  have a3 := mul_le_mul_of_nonneg_left (wm_nz_le w hw R 3 1) p
  have hY : Real.sqrt 2 * (mass w R 1 1 + mass w R 2 1 + mass w R 3 1) ≤ 0 := by linarith
  have s2 := mul_le_mul_of_nonneg_left hY hβ
  have hC : (mass w R 0 0 + mass w R 0 2) + (mass w R 1 0 + mass w R 1 2) + (mass w R 2 0 + mass w R 2 2) +
      (mass w R 3 0 + mass w R 3 2) ≤ 0 := by linarith
  have s3 := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
  rw [Fin.sum_univ_four, Fin.sum_univ_four, h0]
  linarith

/-! ## Rows -/

/-- **Upwards from charge ±1, one flip.** -/
theorem up_single (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (c : Fin 3) (hc : c ≠ 1) (S₀ : ℤ)
    (hS : phiO c S₀ = 0) (K : ℕ) (h1 : One β K) :
    ∑ k ∈ range K, Hz (Wu β c S₀ (k + 1)) ≤ ∑ k ∈ range K, β k ^ 2 := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |S₀| + K := ⟨_, rfl⟩
  have hR : |S₀| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hR0 : 0 ≤ R := by
    have := abs_nonneg S₀
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    linarith
  have hw : ∀ k o d S, 0 ≤ Wu β c S₀ k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg c S₀)
  have hh : ∀ o', ∑ k ∈ range K, hv (Wu β c S₀ (k + 1)) o' ≤
      ∑ k ∈ range K, inflow (β k) (Wu β c S₀ k) R o' := by
    intro o'
    have h := harvest_total β hβ (start c S₀) (start_nonneg c S₀) |S₀| R (start_supp c S₀) K hR hR0 o'
    rw [psi0_start c S₀ hS R o', zero_add] at h
    exact h
  have step : ∀ k < K, ∑ o', inflow (β k) (Wu β c S₀ k) R o' ≤ β k ^ 2 := by
    intro k hk
    by_cases hb : β k = 0
    · rw [inflow_sum, hb]
      simp
    · have hB : BndPm (σs β k) (mass (Wu β c S₀ k) R) := bounds_pm β hβ true c hc S₀ R K hR k hk.le
      rw [σs_zero_of_one h1 hk hb] at hB
      exact inflow_pm0 (hβ k) _ (hw k) R hB
  calc ∑ k ∈ range K, Hz (Wu β c S₀ (k + 1))
      = ∑ o', ∑ k ∈ range K, hv (Wu β c S₀ (k + 1)) o' := by unfold Hz; exact Finset.sum_comm
    _ ≤ ∑ o', ∑ k ∈ range K, inflow (β k) (Wu β c S₀ k) R o' := Finset.sum_le_sum fun o' _ => hh o'
    _ = ∑ k ∈ range K, ∑ o', inflow (β k) (Wu β c S₀ k) R o' := Finset.sum_comm
    _ ≤ ∑ k ∈ range K, β k ^ 2 := Finset.sum_le_sum fun k hk => step k (Finset.mem_range.mp hk)

/-- **Upwards from the axis, one flip**: no zero-sum mass at charge ±1. -/
theorem up_single_ax (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (K : ℕ) (h1 : One β K) :
    ∑ k ∈ range K, Hz (Wu β 1 0 (k + 1)) ≤ 0 := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |(0 : ℤ)| + K := ⟨_, rfl⟩
  have hR : |(0 : ℤ)| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hR0 : 0 ≤ R := by
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    rw [hRdef, abs_zero]
    linarith
  have hw : ∀ k o d S, 0 ≤ Wu β 1 0 k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg 1 0)
  have hh : ∀ o', ∑ k ∈ range K, hv (Wu β 1 0 (k + 1)) o' ≤
      ∑ k ∈ range K, inflow (β k) (Wu β 1 0 k) R o' := by
    intro o'
    have h := harvest_total β hβ (start 1 0) (start_nonneg 1 0) |(0 : ℤ)| R (start_supp 1 0) K hR hR0 o'
    rw [psi0_start 1 0 (phiO_1 0) R o', zero_add] at h
    exact h
  have step : ∀ k < K, ∑ o', inflow (β k) (Wu β 1 0 k) R o' ≤ 0 := by
    intro k hk
    by_cases hb : β k = 0
    · rw [inflow_sum, hb]
      simp
    · have hB : BndAx (σs β k) (mass (Wu β 1 0 k) R) := bounds_ax β hβ true 0 R K hR k hk.le
      rw [σs_zero_of_one h1 hk hb] at hB
      exact inflow_ax0 (hβ k) _ (hw k) R hB (ax_nz β k R)
  calc ∑ k ∈ range K, Hz (Wu β 1 0 (k + 1))
      = ∑ o', ∑ k ∈ range K, hv (Wu β 1 0 (k + 1)) o' := by unfold Hz; exact Finset.sum_comm
    _ ≤ ∑ o', ∑ k ∈ range K, inflow (β k) (Wu β 1 0 k) R o' := Finset.sum_le_sum fun o' _ => hh o'
    _ = ∑ k ∈ range K, ∑ o', inflow (β k) (Wu β 1 0 k) R o' := Finset.sum_comm
    _ ≤ ∑ k ∈ range K, (0 : ℝ) := Finset.sum_le_sum fun k hk => step k (Finset.mem_range.mp hk)
    _ = 0 := Finset.sum_const_zero

/-- **Downwards from charge ±1, one flip.** -/
theorem down_single (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (c : Fin 3) (hc : c ≠ 1) (K : ℕ) (h1 : One β K) :
    ∑ k ∈ range K, ((1 + β k ^ 2) * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) +
      Hz (Wu β c (NnfGate.chg c) K) + Az (Wu β c (NnfGate.chg c) K) ≤ ∑ k ∈ range K, β k ^ 2 := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = |NnfGate.chg c| + K := ⟨_, rfl⟩
  have hR : |NnfGate.chg c| + (K : ℤ) ≤ R := le_of_eq hRdef.symm
  have hR0 : 0 ≤ R := by
    have := abs_nonneg (NnfGate.chg c)
    have : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    linarith
  have hw : ∀ k o d S, 0 ≤ Wu β c (NnfGate.chg c) k o d S :=
    walkW_nonneg (fun j => NnfGate.wgt (β j)) (fun j => wgt_nonneg (hβ j)) true _ (start_nonneg c _)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- the harvest at charge ±1, steps 0..K
  have hup := up_single β hβ c hc (NnfGate.chg c) (phiO_chg c hc) K h1
  have e2 : ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) k) + Hz (Wu β c (NnfGate.chg c) K) =
      ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) (k + 1)) + Hz (Wu β c (NnfGate.chg c) 0) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  have h00 := (hz_le β hβ c hc R K hR 0 (Nat.zero_le K)).1
  rw [σs_zero, mul_zero, Real.cosh_zero, sub_self] at h00
  -- the corrections vanish: the flipping gate is reached with all mass at order 0, away from zero sum
  have hcorr : ∀ k ∈ range K, β k ^ 2 * Hz (Wu β c (NnfGate.chg c) k) +
      2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k) ≤ 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hb : β k = 0
    · rw [hb]
      simp
    · obtain ⟨hz1, hz2⟩ := hz_le β hβ c hc R K hR k hk.le
      rw [σs_zero_of_one h1 hk hb, mul_zero, Real.cosh_zero, sub_self] at hz1
      have g0 : gF 0 = 0 := by simp [gF]
      rw [σs_zero_of_one h1 hk hb, g0] at hz2
      have hA : Az (Wu β c (NnfGate.chg c) k) ≤ 0 := by nlinarith
      have t1 := mul_le_mul_of_nonneg_left hz1 (sq_nonneg (β k))
      have t2 := mul_le_mul_of_nonneg_left hA
        (mul_nonneg (by positivity) (hβ k) : (0 : ℝ) ≤ 2 * Real.sqrt 2 * β k)
      linarith
  -- the axis at zero sum after all K gates is empty: orders 0, 1 by `col_low`, 2 by the class bound, 3 by `class3_zero`
  have hAzK : Az (Wu β c (NnfGate.chg c) K) ≤ 0 := by
    have hB : BndPm (σs β K) (mass (Wu β c (NnfGate.chg c) K) R) :=
      bounds_pm β hβ true c hc (NnfGate.chg c) R K hR K le_rfl
    simp only [BndPm, Cc, Yc] at hB
    obtain ⟨-, -, -, -, -, -, y2, -⟩ := hB
    have z0 : Wu β c (NnfGate.chg c) K 0 1 0 = 0 := by
      by_contra h
      have := ((col_low (fun j => NnfGate.wgt (β j)) c hc K).1 1 0 h).2
      simp at this
    have z1 : Wu β c (NnfGate.chg c) K 1 1 0 = 0 := by
      by_contra h
      have := (col_low (fun j => NnfGate.wgt (β j)) c hc K).2 0 h
      simp at this
    have z3 : Wu β c (NnfGate.chg c) K 3 1 0 = 0 :=
      class3_zero β true c (NnfGate.chg c) K h1 K le_rfl 1 0
    have pt := pt_le_mass _ (hw K) R hR0 2 1
    unfold Az
    rw [Fin.sum_univ_four, z0, z1, z3]
    nlinarith
  have e : ∑ k ∈ range K, ((1 + β k ^ 2) * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) =
      ∑ k ∈ range K, Hz (Wu β c (NnfGate.chg c) k) +
      ∑ k ∈ range K, (β k ^ 2 * Hz (Wu β c (NnfGate.chg c) k) +
        2 * Real.sqrt 2 * β k * Az (Wu β c (NnfGate.chg c) k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc2 := Finset.sum_le_sum hcorr
  rw [Finset.sum_const_zero] at hc2
  rw [e]
  linarith

end NnfSingle

#print axioms NnfSingle.class3_zero
#print axioms NnfSingle.up_single
#print axioms NnfSingle.up_single_ax
#print axioms NnfSingle.down_single
