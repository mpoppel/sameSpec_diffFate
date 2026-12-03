/-
NnfSingleAttain.lean — Theorem A.19, single flip, step 3: the bound q is attained, so ‖D_SᵀD_S − I‖ = q exactly (round 1, 1 Dec 2026;
written by Claude).

If only middle gate j flips, the cross term between gate m = j − 1 and gate l = j + 1 is the double at j: its coefficient
k = E_x (A_{ml})_{+,−} has modulus q_j (`|k| = |β_j|² |α_m|²`, |α_m| = 1), the entry (−, +) is k̄, and the entries (+, +), (−, −) vanish
(gate m does not flip). With θ = Z at gate m (for m = 0 after the change Ad(W₀)) and θ = Re w Z + Im w Y at gate l, w = k/|k|:
θᵀGθ − ‖θ‖² = 2|k| = q ‖θ‖² (`attain_gen`, `single_attain`). With `NnfSingleMain.single_upper` this gives `single_flip`: the operator
norm of D_SᵀD_S − I on S is q_j, in Rayleigh form (the bound, and a θ ≠ 0 attaining it).
-/
import Mathlib
import StateGram
import GramAverage
import GateControl
import NnfGate
import NnfWalk
import NnfMass
import NnfProd
import NnfLink
import NnfMain
import NnfSingleMain

open Matrix StateGram GramAverage NnfWalk NnfProd NnfLink NnfMain NnfSingleMain

noncomputable section

namespace NnfSingleAttain

variable {L : ℕ}

/-! ## Basics -/

lemma adInv_zero (U : M2) : adInv U 0 = 0 := by
  funext j
  rw [adInv_lin]
  simp

lemma av_zero (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2) (l : ℕ) (x : ℝ) (h : θb θ l = 0) :
    av θ V l x = 0 := by
  unfold av
  rw [h, adInv_zero]

/-- The cross term (m, l), m < l, in charge coordinates. -/
theorem pair_eq (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (m l : ℕ) (hml : m < l) (x : ℝ) :
    av θ V m x ⬝ᵥ av θ V l x = (∑ c, uu θ V m c * starRingEnd ℂ ((At V m l x *ᵥ uu θ V l) c)).re := by
  have hl0 : l ≠ 0 := by omega
  rw [uu_pos θ V hl0]
  by_cases hm : m = 0
  · subst hm
    rw [uu_zero, At_zero]
    exact pair_zero V hV θ l (by omega) x
  · rw [uu_pos θ V hm, At_pos V hm]
    exact pair_mid V hV θ m l hml x

/-- The grid average of a cross term, exactly. -/
theorem avg_re_eq {N : ℕ} (hN : 0 < N) (u v : Fin 3 → ℂ) (A : Fin N → M3) (K : M3)
    (hK : ∀ c c', ∑ t, A t c c' = (N : ℂ) * K c c') (f : Fin N → ℝ)
    (hf : ∀ t, f t = (∑ c, u c * starRingEnd ℂ ((A t *ᵥ v) c)).re) :
    GateBounds.avg f = (∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (K c c')).re := by
  have tot : ∑ t, f t = (∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (∑ t, A t c c')).re := by
    simp only [hf, dot_mulVec]
    rw [← Complex.re_sum]
    congr 1
    simp only [map_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Finset.sum_comm
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : (∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (∑ t, A t c c')) =
      ((N : ℝ) : ℂ) * ∑ c, ∑ c', u c * starRingEnd ℂ (v c') * starRingEnd ℂ (K c c') := by
    simp only [hK, map_mul, map_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    push_cast
    ring
  unfold GateBounds.avg
  rw [tot, e, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hN']

/-! ## Two-gate and one-gate walks -/

lemma walk2_eq (T : ℕ → M3) (m : ℕ) (c c' : Fin 3) :
    walkC (fun k => T (m + k)) true (dl c 0) 2 c' 0 =
      ∑ d, (if NnfGate.chg c' + NnfGate.chg d = 0 then T (m + 1) d c' * T m c d else 0) := by
  have hsh : ∀ d : Fin 3, sh true d = NnfGate.chg d := fun d => rfl
  show ∑ d, T (m + 1) d c' * (∑ d₀, T (m + 0) d₀ d * dl c 0 d₀ (0 - sh true c' - sh true d)) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single c]
  · simp only [dl, hsh, add_zero, true_and]
    split_ifs <;> first | (exfalso; omega) | ring1
  · intro d₀ _ hd₀
    simp [dl, hd₀]
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma walk1_eq (T : ℕ → M3) (c c' : Fin 3) :
    walkC (fun k => T (1 + k)) true (dl c (NnfGate.chg c)) 1 c' 0 =
      if NnfGate.chg c' + NnfGate.chg c = 0 then T 1 c c' else 0 := by
  have hsh : ∀ d : Fin 3, sh true d = NnfGate.chg d := fun d => rfl
  show ∑ d, T (1 + 0) d c' * dl c (NnfGate.chg c) d (0 - sh true c') = _
  rw [Finset.sum_eq_single c]
  · simp only [dl, hsh, add_zero, true_and]
    split_ifs <;> first | (exfalso; omega) | ring1
  · intro d _ hd
    simp [dl, hd]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-! ## The cross term of two Y/Z vectors -/

lemma r2_conj : starRingEnd ℂ NnfGate.r2 = NnfGate.r2 := by
  unfold NnfGate.r2
  rw [map_inv₀, Complex.conj_ofReal]

lemma cross_val (gm gl : Fin 3 → ℝ) (hm0 : gm 0 = 0) (hl0 : gl 0 = 0) (K : M3) (h00 : K 0 0 = 0)
    (h22 : K 2 2 = 0) (h20 : K 2 0 = starRingEnd ℂ (K 0 2)) :
    (∑ c, ∑ c', NnfGate.cv gm c * starRingEnd ℂ (NnfGate.cv gl c') * starRingEnd ℂ (K c c')).re =
      (((gm 2 : ℂ) + Complex.I * (gm 1 : ℂ)) * ((gl 2 : ℂ) + Complex.I * (gl 1 : ℂ)) *
        starRingEnd ℂ (K 0 2)).re := by
  have cv0 : ∀ g : Fin 3 → ℝ, NnfGate.cv g 0 = NnfGate.r2 * ((g 2 : ℂ) + Complex.I * (g 1 : ℂ)) :=
    fun g => rfl
  have cv1 : ∀ g : Fin 3 → ℝ, NnfGate.cv g 1 = (g 0 : ℂ) := fun g => rfl
  have cv2 : ∀ g : Fin 3 → ℝ, NnfGate.cv g 2 = NnfGate.r2 * starRingEnd ℂ ((g 2 : ℂ) + Complex.I * (g 1 : ℂ)) := by
    intro g
    show NnfGate.r2 * ((g 2 : ℂ) - Complex.I * (g 1 : ℂ)) = _
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  obtain ⟨z, hz⟩ : ∃ z : ℂ,
      z = ((gm 2 : ℂ) + Complex.I * (gm 1 : ℂ)) * ((gl 2 : ℂ) + Complex.I * (gl 1 : ℂ)) * starRingEnd ℂ (K 0 2) :=
    ⟨_, rfl⟩
  have hA : (∑ c, ∑ c', NnfGate.cv gm c * starRingEnd ℂ (NnfGate.cv gl c') * starRingEnd ℂ (K c c')) =
      ((1 / 2 : ℝ) : ℂ) * (z + starRingEnd ℂ z) := by
    have hr : ((1 / 2 : ℝ) : ℂ) = NnfGate.r2 * NnfGate.r2 := by
      rw [NnfGate.r2_sq]
      push_cast
      ring
    rw [hr, hz]
    simp only [Fin.sum_univ_three, cv0, cv1, cv2, hm0, hl0, h00, h22, h20, map_mul, map_zero, Complex.ofReal_zero,
      Complex.conj_conj, r2_conj, mul_zero, zero_mul, add_zero, zero_add]
    ring
  rw [hA, ← hz, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
  ring

/-! ## Only two gates carry θ -/

theorem attain_core (θ : Fin (L + 1) × Fin 3 → ℝ) (V : Fin (L + 1) → M2)
    (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ) (m l : ℕ) (hml : m < l) (hl : l ≤ L)
    (hz : ∀ b, b ≠ m → b ≠ l → θb θ b = 0) (K : M3)
    (hK : ∀ c c', ∑ t, At V m l (eqGrid L x₀ t) c c' = ((2 * L + 1 : ℕ) : ℂ) * K c c') :
    θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ =
      2 * (∑ c, ∑ c', uu θ V m c * starRingEnd ℂ (uu θ V l c') * starRingEnd ℂ (K c c')).re := by
  have hN : 0 < 2 * L + 1 := by omega
  have hav : ∀ b x, b ≠ m → b ≠ l → av θ V b x = 0 := fun b x h1 h2 => av_zero θ V b x (hz b h1 h2)
  have hm' : m ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have hl' : l ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have hml' : m ≠ l := by omega
  have inner : ∀ x, (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
      (if a = b then 0 else av θ V a x ⬝ᵥ av θ V b x)) = 2 * (av θ V m x ⬝ᵥ av θ V l x) := by
    intro x
    have rm : ∑ b ∈ Finset.range (L + 1), (if m = b then 0 else av θ V m x ⬝ᵥ av θ V b x) =
        av θ V m x ⬝ᵥ av θ V l x := by
      rw [Finset.sum_eq_single l]
      · rw [if_neg hml']
      · intro b _ hbl
        by_cases hbm : m = b
        · rw [if_pos hbm]
        · rw [if_neg hbm, hav b x (Ne.symm hbm) hbl, dotProduct_zero]
      · intro h
        exact absurd hl' h
    have rl : ∑ b ∈ Finset.range (L + 1), (if l = b then 0 else av θ V l x ⬝ᵥ av θ V b x) =
        av θ V l x ⬝ᵥ av θ V m x := by
      rw [Finset.sum_eq_single m]
      · rw [if_neg hml'.symm]
      · intro b _ hbm
        by_cases hbl : l = b
        · rw [if_pos hbl]
        · rw [if_neg hbl, hav b x hbm (Ne.symm hbl), dotProduct_zero]
      · intro h
        exact absurd hm' h
    rw [Finset.sum_eq_add m l hml', rm, rl, dotProduct_comm (av θ V l x)]
    · ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs
      · rfl
      · rw [hav a x ha.1 ha.2, zero_dotProduct]
    · intro h
      exact absurd hm' h
    · intro h
      exact absurd hl' h
  rw [quad_split V hV (eqGrid L x₀) hN θ]
  simp only [inner]
  have h2 : GateBounds.avg (fun t => 2 * (av θ V m (eqGrid L x₀ t) ⬝ᵥ av θ V l (eqGrid L x₀ t))) =
      2 * GateBounds.avg (fun t => av θ V m (eqGrid L x₀ t) ⬝ᵥ av θ V l (eqGrid L x₀ t)) := by
    unfold GateBounds.avg
    rw [← Finset.mul_sum]
    ring
  rw [h2, avg_re_eq hN (uu θ V m) (uu θ V l) (fun t => At V m l (eqGrid L x₀ t)) K hK _
    (fun t => pair_eq θ V hV m l hml _)]

/-! ## The test vector -/

/-- Z. -/
def gZ : Fin 3 → ℝ := fun k => if k = 2 then 1 else 0

/-- Re w · Z + Im w · Y. -/
def gW (w : ℂ) : Fin 3 → ℝ := fun k => if k = 1 then w.im else if k = 2 then w.re else 0

lemma gZ0 : gZ 0 = 0 := by simp [gZ]
lemma gZ1 : gZ 1 = 0 := by simp [gZ]
lemma gZ2 : gZ 2 = 1 := by simp [gZ]
lemma gW0 (w : ℂ) : gW w 0 = 0 := by simp [gW]
lemma gW1 (w : ℂ) : gW w 1 = w.im := by simp [gW]
lemma gW2 (w : ℂ) : gW w 2 = w.re := by simp [gW]

lemma gZ_dot : gZ ⬝ᵥ gZ = 1 := by
  unfold dotProduct
  rw [Fin.sum_univ_three, gZ0, gZ1, gZ2]
  ring

lemma gW_dot (w : ℂ) (hw : ‖w‖ = 1) : gW w ⬝ᵥ gW w = 1 := by
  unfold dotProduct
  rw [Fin.sum_univ_three, gW0, gW1, gW2]
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  linarith

/-- θ carried by gates `m` and `l` only. -/
def thS (m l : ℕ) (g0 gl : Fin 3 → ℝ) : Fin (L + 1) × Fin 3 → ℝ :=
  fun a => if (a.1 : ℕ) = m then g0 a.2 else if (a.1 : ℕ) = l then gl a.2 else 0

lemma θb_thS (m l : ℕ) (g0 gl : Fin 3 → ℝ) (b : ℕ) (hb : b < L + 1) :
    θb (thS (L := L) m l g0 gl) b = if b = m then g0 else if b = l then gl else 0 := by
  funext k
  simp only [θb, dif_pos hb, thS]
  split_ifs <;> rfl

lemma θb_thS_zero (m l : ℕ) (g0 gl : Fin 3 → ℝ) (b : ℕ) (hbm : b ≠ m) (hbl : b ≠ l) :
    θb (thS (L := L) m l g0 gl) b = 0 := by
  by_cases hb : b < L + 1
  · rw [θb_thS m l g0 gl b hb, if_neg hbm, if_neg hbl]
  · funext k
    simp [θb, hb]

theorem attain_gen (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (m l : ℕ) (hml : m < l) (hl : l ≤ L) (K : M3)
    (hK : ∀ c c', ∑ t, At V m l (eqGrid L x₀ t) c c' = ((2 * L + 1 : ℕ) : ℂ) * K c c')
    (h00 : K 0 0 = 0) (h22 : K 2 2 = 0) (h20 : K 2 0 = starRingEnd ℂ (K 0 2)) :
    ∃ θ : Fin (L + 1) × Fin 3 → ℝ, (∀ a : Fin (L + 1), a ≠ 0 → θ (a, 0) = 0) ∧ θ ⬝ᵥ θ = 2 ∧
      θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ = 2 * ‖K 0 2‖ := by
  have hU : ∀ k, extB V k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k => mem_unitary_of_SU (GateControl.extB_SU V hV k)
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = if K 0 2 = 0 then 1 else K 0 2 / (‖K 0 2‖ : ℂ) := ⟨_, rfl⟩
  have hw1 : ‖w‖ = 1 := by
    by_cases h : K 0 2 = 0
    · rw [hwdef, if_pos h, norm_one]
    · rw [hwdef, if_neg h, norm_div, Complex.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hwr : (w * starRingEnd ℂ (K 0 2)).re = ‖K 0 2‖ := by
    by_cases h : K 0 2 = 0
    · rw [hwdef, if_pos h, h]
      simp
    · have hn : (‖K 0 2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [hwdef, if_neg h, div_mul_eq_mul_div, Complex.mul_conj', pow_two, mul_div_assoc, div_self hn, mul_one,
        Complex.ofReal_re]
  obtain ⟨g0, hg0⟩ : ∃ g0 : Fin 3 → ℝ, g0 = if m = 0 then adInv (extB V 0) gZ else gZ := ⟨_, rfl⟩
  refine ⟨thS m l g0 (gW w), ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext (by rw [h]; rfl))
    simp only [thS]
    split_ifs with h1 h2
    · rw [hg0, if_neg (show ¬ m = 0 by omega), gZ0]
    · exact gW0 w
    · rfl
  · rw [theta_dot]
    rw [Finset.sum_eq_add m l (by omega)]
    · rw [θb_thS m l g0 (gW w) m (by omega), if_pos rfl, θb_thS m l g0 (gW w) l (by omega),
        if_neg (show ¬ l = m by omega), if_pos rfl, gW_dot w hw1]
      have hg : g0 ⬝ᵥ g0 = 1 := by
        rw [hg0]
        split_ifs
        · rw [adInv_dot (hU 0), gZ_dot]
        · exact gZ_dot
      rw [hg]
      norm_num
    · intro b _ hb
      rw [θb_thS_zero m l g0 (gW w) b hb.1 hb.2, zero_dotProduct]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · have hz : ∀ b, b ≠ m → b ≠ l → θb (thS (L := L) m l g0 (gW w)) b = 0 :=
      fun b h1 h2 => θb_thS_zero m l g0 (gW w) b h1 h2
    rw [attain_core (thS m l g0 (gW w)) V hV x₀ m l hml hl hz K hK]
    have hl0 : l ≠ 0 := by omega
    have uul : uu (thS (L := L) m l g0 (gW w)) V l = NnfGate.cv (gW w) := by
      rw [uu_pos _ V hl0, θb_thS m l g0 (gW w) l (by omega), if_neg (show ¬ l = m by omega), if_pos rfl]
    have uum : uu (thS (L := L) m l g0 (gW w)) V m = NnfGate.cv gZ := by
      by_cases hm0 : m = 0
      · subst hm0
        have hWW : extB V 0 * (extB V 0)ᴴ = 1 := by
          have := Matrix.mem_unitaryGroup_iff.mp (hU 0)
          rwa [Matrix.star_eq_conjTranspose] at this
        rw [uu_zero, θb_thS 0 l g0 (gW w) 0 (by omega), if_pos rfl, hg0, if_pos rfl, ← adInv_mul (hU 0), hWW,
          adInv_one]
      · rw [uu_pos _ V hm0, θb_thS m l g0 (gW w) m (by omega), if_pos rfl, hg0, if_neg hm0]
    rw [uul, uum, cross_val gZ (gW w) gZ0 (gW0 w) K h00 h22 h20]
    have hz' : ((gZ 2 : ℂ) + Complex.I * (gZ 1 : ℂ)) = 1 := by
      rw [gZ2, gZ1]
      simp
    have hw' : ((gW w 2 : ℂ) + Complex.I * (gW w 1 : ℂ)) = w := by
      rw [gW2, gW1, mul_comm]
      exact Complex.re_add_im w
    rw [hz', hw', one_mul, hwr]

/-! ## The coefficient of the double -/

lemma T00 (U : M2) : TU U 0 0 = starRingEnd ℂ (fa U) ^ 2 := rfl
lemma T02 (U : M2) : TU U 0 2 = -(starRingEnd ℂ (fb U) ^ 2) := rfl
lemma T20 (U : M2) : TU U 2 0 = -(fb U ^ 2) := rfl
lemma T22 (U : M2) : TU U 2 2 = fa U ^ 2 := rfl

lemma fb_zero (V : Fin (L + 1) → M2) (j : ℕ) (h : bt V j = 0) : fb (extB V j) = 0 :=
  norm_eq_zero.mp h

lemma fa_norm (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (j : ℕ)
    (h : bt V j = 0) : ‖fa (extB V j)‖ = 1 := by
  have h1 := (NnfGate.flip_sq (mem_unitary_of_SU (GateControl.extB_SU V hV j)) _ _
    (frame_eq (GateControl.extB_SU V hV j))).1
  have hb : ‖fb (extB V j)‖ = 0 := h
  rw [hb] at h1
  have h0 := norm_nonneg (fa (extB V j))
  nlinarith

/-- **The bound is attained.** If no middle gate other than `j` flips, some θ ≠ 0 supported on S has
θᵀGθ − ‖θ‖² = |β_j|² ‖θ‖². -/
theorem single_attain (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (j : ℕ) (hj : j ∈ Finset.Ico 1 L) (hz : ∀ i ∈ Finset.Ico 1 L, i ≠ j → bt V i = 0) :
    ∃ θ : Fin (L + 1) × Fin 3 → ℝ, (∀ a : Fin (L + 1), a ≠ 0 → θ (a, 0) = 0) ∧ θ ⬝ᵥ θ = 2 ∧
      θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ = bt V j ^ 2 * (θ ⬝ᵥ θ) := by
  obtain ⟨hj1, hjL⟩ := Finset.mem_Ico.mp hj
  have hL : 1 ≤ L := by omega
  have c00 : ¬ (NnfGate.chg (0 : Fin 3) + NnfGate.chg (0 : Fin 3) = 0) := by decide
  have c01 : ¬ (NnfGate.chg (0 : Fin 3) + NnfGate.chg (1 : Fin 3) = 0) := by decide
  have c02 : NnfGate.chg (0 : Fin 3) + NnfGate.chg (2 : Fin 3) = 0 := by decide
  have c20 : NnfGate.chg (2 : Fin 3) + NnfGate.chg (0 : Fin 3) = 0 := by decide
  have c21 : ¬ (NnfGate.chg (2 : Fin 3) + NnfGate.chg (1 : Fin 3) = 0) := by decide
  have c22 : ¬ (NnfGate.chg (2 : Fin 3) + NnfGate.chg (2 : Fin 3) = 0) := by decide
  suffices hs : ∃ θ : Fin (L + 1) × Fin 3 → ℝ, (∀ a : Fin (L + 1), a ≠ 0 → θ (a, 0) = 0) ∧ θ ⬝ᵥ θ = 2 ∧
      θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ = 2 * bt V j ^ 2 by
    obtain ⟨θ, h1, h2, h3⟩ := hs
    exact ⟨θ, h1, h2, by rw [h3, h2]; ring⟩
  by_cases hj0 : j = 1
  · -- the flipping gate is the first middle gate: pair (W₀, W₂)
    subst hj0
    have hK : ∀ c c', ∑ t, At V 0 2 (eqGrid L x₀ t) c c' = ((2 * L + 1 : ℕ) : ℂ) *
        walkC (fun k => TU (extB V (1 + k))) true (dl c (NnfGate.chg c)) 1 c' 0 := by
      intro c c'
      have hc := abs_chg_le c
      have hA : ∀ t, At V 0 2 (eqGrid L x₀ t) c c' = ex (NnfGate.chg c) (eqGrid L x₀ t) *
          prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) 1 1 c c' := by
        intro t
        rw [At_zero, Dm, Matrix.diagonal_mul]
        try rfl
      rw [Finset.sum_congr rfl fun t _ => hA t]
      exact coef_up L hL x₀ (fun j => TU (extB V j)) 1 1 c c' (NnfGate.chg c)
        (by have h2 : (2 : ℤ) ≤ L := by omega
            push_cast; linarith)
    have w1 : ∀ c c' : Fin 3,
        walkC (fun k => TU (extB V (1 + k))) true (dl c (NnfGate.chg c)) 1 c' 0 =
          if NnfGate.chg c' + NnfGate.chg c = 0 then TU (extB V 1) c c' else 0 :=
      fun c c' => walk1_eq (fun n => TU (extB V n)) c c'
    obtain ⟨θ, h1, h2, h3⟩ := attain_gen V hV x₀ 0 2 (by omega) (by omega) _ hK
      (by rw [w1, if_neg c00]) (by rw [w1, if_neg c22])
      (by rw [w1, w1, if_pos c02, if_pos c20, T20, T02]; simp)
    refine ⟨θ, h1, h2, ?_⟩
    rw [h3, w1, if_pos c20, T02, norm_neg, norm_pow, Complex.norm_conj]
    rfl
  · -- pair (W_{j−1}, W_{j+1}); gate j − 1 does not flip
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hbm : bt V m = 0 := hz m (Finset.mem_Ico.mpr ⟨hm1, by omega⟩) (by omega)
    have hfb := fb_zero V m hbm
    have hfa := fa_norm V hV m hbm
    have hK : ∀ c c', ∑ t, At V m (m + 2) (eqGrid L x₀ t) c c' = ((2 * L + 1 : ℕ) : ℂ) *
        walkC (fun k => TU (extB V (m + k))) true (dl c 0) 2 c' 0 := by
      intro c c'
      have hA : ∀ t, At V m (m + 2) (eqGrid L x₀ t) c c' =
          ex 0 (eqGrid L x₀ t) * prodUp (fun j => TU (extB V j)) (eqGrid L x₀ t) m 2 c c' := by
        intro t
        rw [At_pos V (by omega : m ≠ 0), show m + 2 - m = 2 by omega, ex_zero, one_mul]
      rw [Finset.sum_congr rfl fun t _ => hA t]
      exact coef_up L hL x₀ (fun j => TU (extB V j)) m 2 c c' 0 (by rw [abs_zero]; omega)
    have w2 : ∀ c c' : Fin 3,
        walkC (fun k => TU (extB V (m + k))) true (dl c 0) 2 c' 0 =
          ∑ d, (if NnfGate.chg c' + NnfGate.chg d = 0 then
            TU (extB V (m + 1)) d c' * TU (extB V m) c d else 0) :=
      fun c c' => walk2_eq (fun n => TU (extB V n)) m c c'
    have k02 : walkC (fun k => TU (extB V (m + k))) true (dl 0 0) 2 2 0 =
        TU (extB V (m + 1)) 0 2 * TU (extB V m) 0 0 := by
      rw [w2, Fin.sum_univ_three, if_pos c20, if_neg c21, if_neg c22]
      ring
    have k20 : walkC (fun k => TU (extB V (m + k))) true (dl 2 0) 2 0 0 =
        TU (extB V (m + 1)) 2 0 * TU (extB V m) 2 2 := by
      rw [w2, Fin.sum_univ_three, if_neg c00, if_neg c01, if_pos c02]
      ring
    have k00 : walkC (fun k => TU (extB V (m + k))) true (dl 0 0) 2 0 0 = 0 := by
      rw [w2, Fin.sum_univ_three, if_neg c00, if_neg c01, if_pos c02, T02, hfb]
      simp
    have k22 : walkC (fun k => TU (extB V (m + k))) true (dl 2 0) 2 2 0 = 0 := by
      rw [w2, Fin.sum_univ_three, if_pos c20, if_neg c21, if_neg c22, T20, hfb]
      simp
    obtain ⟨θ, h1, h2, h3⟩ := attain_gen V hV x₀ m (m + 2) (by omega) (by omega) _ hK k00 k22
      (by rw [k20, k02, T20, T22, T02, T00]; simp)
    refine ⟨θ, h1, h2, ?_⟩
    rw [h3, k02, T02, T00, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_conj, hfa]
    unfold bt
    ring

/-- **Theorem A.19, last sentence.** If only middle gate `j` flips, ‖D_SᵀD_S − I‖ = q_j = |β_j|²: the bound holds for every θ
supported on S, and some θ ≠ 0 supported on S attains it. -/
theorem single_flip (V : Fin (L + 1) → M2) (hV : ∀ k, V k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (x₀ : ℝ)
    (j : ℕ) (hj : j ∈ Finset.Ico 1 L) (hz : ∀ i ∈ Finset.Ico 1 L, i ≠ j → bt V i = 0) :
    (∀ θ : Fin (L + 1) × Fin 3 → ℝ, (∀ a : Fin (L + 1), a ≠ 0 → θ (a, 0) = 0) →
        |θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ| ≤ bt V j ^ 2 * (θ ⬝ᵥ θ)) ∧
      ∃ θ : Fin (L + 1) × Fin 3 → ℝ, (∀ a : Fin (L + 1), a ≠ 0 → θ (a, 0) = 0) ∧ 0 < θ ⬝ᵥ θ ∧
        |θ ⬝ᵥ (GS V (eqGrid L x₀) *ᵥ θ) - θ ⬝ᵥ θ| = bt V j ^ 2 * (θ ⬝ᵥ θ) := by
  have hone : OneFlip V := by
    intro a ha b hb hba hbb
    by_contra hne
    by_cases haj : a = j
    · exact hbb (hz b hb (by omega))
    · exact hba (hz a ha haj)
  have hsum : ∑ i ∈ Finset.Ico 1 L, bt V i ^ 2 = bt V j ^ 2 := by
    rw [Finset.sum_eq_single j]
    · intro i hi hij
      rw [hz i hi hij]
      ring
    · intro h
      exact absurd hj h
  refine ⟨fun θ hθ => ?_, ?_⟩
  · have := NnfSingleMain.single_upper V hV x₀ θ hθ hone
    rwa [hsum] at this
  · obtain ⟨θ, h1, h2, h3⟩ := single_attain V hV x₀ j hj hz
    refine ⟨θ, h1, by rw [h2]; norm_num, ?_⟩
    rw [h3, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by rw [h2]; norm_num))]

end NnfSingleAttain

#print axioms NnfSingleAttain.cross_val
#print axioms NnfSingleAttain.attain_core
#print axioms NnfSingleAttain.attain_gen
#print axioms NnfSingleAttain.single_attain
#print axioms NnfSingleAttain.single_flip
