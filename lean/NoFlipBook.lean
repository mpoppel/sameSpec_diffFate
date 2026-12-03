/-
NoFlipBook.lean — the frequency bookkeeping of Proposition A.16 (no-flip point), round 2 (20 Nov 2026; written by Claude). Encoding frame, `L` encodings, the path sums of `PathStructure.coeff`.

  * `zeros_of_amp_diag`    if every middle gate is diagonal, a path with non-zero amplitude stays on one label: its count of
                           label-0 interior points is 0 or L;
  * `coeff_eq_zero_diag`   **(i)** hence f has only the frequencies 0 and ±L: `coeff ω = 0` for every other ω;
  * `zeros_of_amp_flip`    if middle gate l0 is off-diagonal and the others diagonal, a path with non-zero amplitude flips exactly
                           once, at l0: its count is l0 or L − l0;
  * `amp_update_add`, `amp_update_smul`, `coeff_expand`
                           a perturbation W_{l0} → W_{l0} + ε G (ε real) changes `coeff ω` by ε·`dcoeff ω` + ε²·`ddcoeff ω`;
  * `dcoeff_eq_zero`       **(ii)** at a no-flip point, a flip G (off-diagonal) at middle gate l0 changes, to first order, only the
                           frequencies ±l0 and ±(L − l0); in particular not ±L, so the top rows have no component along flips.
-/
import Mathlib
import PathStructure

open Finset Matrix PathStructure

noncomputable section

namespace NoFlipBook

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

def IsDiag (M : M2) : Prop := M 0 1 = 0 ∧ M 1 0 = 0
def IsOff (M : M2) : Prop := M 0 0 = 0 ∧ M 1 1 = 0

lemma eq_of_diag {M : M2} (h : IsDiag M) {a b : Fin 2} (hab : M a b ≠ 0) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [IsDiag]

lemma ne_of_off {M : M2} (h : IsOff M) {a b : Fin 2} (hab : M a b ≠ 0) : a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all [IsOff]

lemma factor_ne {L : ℕ} {V : Fin (L + 1) → M2} {σ : Path (Fin 2) L} (h : amp V σ ≠ 0) (l : Fin (L + 1)) :
    V l (σ l.succ) (σ l.castSucc) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp h l (mem_univ l)

lemma succ_eq_interior {L : ℕ} (n : ℕ) (hn : n + 1 < L) :
    (⟨n + 1, by omega⟩ : Fin (L + 1)).succ = interior (⟨n + 1, hn⟩ : Fin L) := by
  ext; simp [interior_val]

lemma castSucc_eq_interior {L : ℕ} (n : ℕ) (hn : n + 1 < L) :
    (⟨n + 1, by omega⟩ : Fin (L + 1)).castSucc = interior (⟨n, by omega⟩ : Fin L) := by
  ext; simp [interior_val]

/-! ## (i) Diagonal middle gates: one label per path -/

theorem interior_const {L : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → IsDiag (V l))
    (σ : Path (Fin 2) L) (h : amp V σ ≠ 0) (hL : 0 < L) :
    ∀ k : Fin L, σ (interior k) = σ (interior ⟨0, hL⟩) := by
  suffices H : ∀ n (hn : n < L), σ (interior ⟨n, hn⟩) = σ (interior ⟨0, hL⟩) from fun k => H k.val k.isLt
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hg := factor_ne h ⟨n + 1, by omega⟩
    rw [succ_eq_interior n hn, castSucc_eq_interior n hn] at hg
    rw [eq_of_diag (hV _ (by show 0 < n + 1; omega) (by show n + 1 < L; omega)) hg]
    exact ih (by omega)

theorem zeros_of_amp_diag {L : ℕ} (V : Fin (L + 1) → M2) (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → IsDiag (V l))
    (σ : Path (Fin 2) L) (h : amp V σ ≠ 0) :
    zeros (id : Fin 2 → Fin 2) σ = 0 ∨ zeros (id : Fin 2 → Fin 2) σ = L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · left
    have := zeros_le (id : Fin 2 → Fin 2) σ
    omega
  · have hc := interior_const V hV σ h hL
    by_cases hb : σ (interior ⟨0, hL⟩) = 0
    · right
      unfold zeros
      rw [Finset.filter_true_of_mem (fun k _ => by simp [hc k, hb])]
      simp
    · left
      unfold zeros
      rw [Finset.filter_false_of_mem (fun k _ => by simp [hc k, hb])]
      simp

/-- **Proposition A.16(i), frequencies.** With diagonal middle gates, `f` has only the frequencies `0` and `±L`. -/
theorem coeff_eq_zero_diag {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (V : Fin (L + 1) → M2)
    (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → IsDiag (V l)) (ω : ℤ)
    (hω : ω ≠ 0 ∧ ω ≠ (L : ℤ) ∧ ω ≠ -(L : ℤ)) :
    coeff (id : Fin 2 → Fin 2) z s0 V ω = 0 := by
  unfold coeff
  refine sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => ?_
  split_ifs with hA
  · unfold term
    by_cases hτ : amp V τ = 0
    · simp [hτ]
    by_cases hσ : amp V σ = 0
    · simp [hσ]
    exfalso
    have h3 := hA.2.2.2
    rcases zeros_of_amp_diag V hV τ hτ with a | a <;> rcases zeros_of_amp_diag V hV σ hσ with b | b <;>
      rw [a, b] at h3 <;> push_cast at h3 <;> omega
  · rfl

/-! ## One flip -/

theorem zeros_of_amp_flip {L : ℕ} (V : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L)
    (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → l ≠ l0 → IsDiag (V l)) (hG : IsOff (V l0))
    (σ : Path (Fin 2) L) (h : amp V σ ≠ 0) :
    zeros (id : Fin 2 → Fin 2) σ = l0.val ∨ zeros (id : Fin 2 → Fin 2) σ = L - l0.val := by
  have hL : 0 < L := by omega
  -- before the flip: the label of the first interior point
  have hbefore : ∀ n (hn : n < L), n < l0.val → σ (interior ⟨n, hn⟩) = σ (interior ⟨0, hL⟩) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro hn hlt
      have hg := factor_ne h ⟨n + 1, by omega⟩
      rw [succ_eq_interior n hn, castSucc_eq_interior n hn] at hg
      have hne : (⟨n + 1, by omega⟩ : Fin (L + 1)) ≠ l0 := fun he => by
        have := congrArg Fin.val he; simp at this; omega
      rw [eq_of_diag (hV _ (by show 0 < n + 1; omega) (by show n + 1 < L; omega) hne) hg]
      exact ih (by omega) (by omega)
  -- after the flip: the label of interior point l0
  have hafter : ∀ n (hn : n < L), l0.val ≤ n → σ (interior ⟨n, hn⟩) = σ (interior ⟨l0.val, h1⟩) := by
    intro n
    induction n with
    | zero => intro _ hle; omega
    | succ n ih =>
      intro hn hle
      by_cases heq : n + 1 = l0.val
      · exact congrArg (fun k => σ (interior k)) (Fin.ext heq)
      · have hg := factor_ne h ⟨n + 1, by omega⟩
        rw [succ_eq_interior n hn, castSucc_eq_interior n hn] at hg
        have hne : (⟨n + 1, by omega⟩ : Fin (L + 1)) ≠ l0 := fun he => heq (congrArg Fin.val he)
        rw [eq_of_diag (hV _ (by show 0 < n + 1; omega) (by show n + 1 < L; omega) hne) hg]
        exact ih (by omega) (by omega)
  -- the flip
  have hflip : σ (interior ⟨l0.val, h1⟩) ≠ σ (interior ⟨0, hL⟩) := by
    have hg := factor_ne h l0
    have e1 : l0.succ = interior (⟨l0.val, h1⟩ : Fin L) := by ext; simp [interior_val]
    have e2 : l0.castSucc = interior (⟨l0.val - 1, by omega⟩ : Fin L) := by ext; simp [interior_val]; omega
    rw [e1, e2] at hg
    rw [← hbefore (l0.val - 1) (by omega) (by omega)]
    exact ne_of_off hG hg
  have hk : ∀ k : Fin L, σ (interior k) =
      if k.val < l0.val then σ (interior ⟨0, hL⟩) else σ (interior ⟨l0.val, h1⟩) := by
    intro k
    split_ifs with hkl
    · exact hbefore k.val k.isLt hkl
    · exact hafter k.val k.isLt (by omega)
  -- counting
  have hcard_lt : (univ.filter (fun k : Fin L => k.val < l0.val)).card = l0.val := by
    have hm : (univ.filter (fun k : Fin L => k.val < l0.val)).map Fin.valEmbedding = range l0.val := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hi; exact ⟨⟨i, by omega⟩, hi, rfl⟩
    rw [← Finset.card_map, hm, card_range]
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
    (fun k : Fin L => k.val < l0.val)
  simp only [card_univ, Fintype.card_fin] at hsum
  unfold zeros
  by_cases ha : σ (interior ⟨0, hL⟩) = 0
  · left
    have hb : σ (interior ⟨l0.val, h1⟩) ≠ 0 := by rw [← ha]; exact hflip
    have e : univ.filter (fun k : Fin L => id (σ (interior k)) = 0) = univ.filter (fun k : Fin L => k.val < l0.val) := by
      apply Finset.filter_congr
      intro k _
      rw [hk k]
      split_ifs with hkl <;> simp [hkl, ha, hb]
    rw [e, hcard_lt]
  · right
    have hb : σ (interior ⟨l0.val, h1⟩) = 0 := by
      by_contra hb
      exact hflip (by rw [fin2_eq_one_of_ne_zero hb, fin2_eq_one_of_ne_zero ha])
    have e : univ.filter (fun k : Fin L => id (σ (interior k)) = 0) =
        univ.filter (fun k : Fin L => ¬ k.val < l0.val) := by
      apply Finset.filter_congr
      intro k _
      rw [hk k]
      split_ifs with hkl <;> simp [hkl, ha, hb]
    rw [e]
    omega

/-! ## (ii) First order in a flip -/

lemma amp_update_add {L : ℕ} (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (A B : M2) (σ : Path (Fin 2) L) :
    amp (Function.update W l0 (A + B)) σ = amp (Function.update W l0 A) σ + amp (Function.update W l0 B) σ := by
  unfold amp
  have hr : ∀ C : M2, ∏ l ∈ univ.erase l0, Function.update W l0 C l (σ l.succ) (σ l.castSucc) =
      ∏ l ∈ univ.erase l0, W l (σ l.succ) (σ l.castSucc) :=
    fun C => Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  rw [← Finset.mul_prod_erase univ _ (mem_univ l0), ← Finset.mul_prod_erase univ _ (mem_univ l0),
    ← Finset.mul_prod_erase univ _ (mem_univ l0), hr, hr, hr]
  simp only [Function.update_self, Matrix.add_apply]
  ring

lemma amp_update_smul {L : ℕ} (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (c : ℂ) (A : M2) (σ : Path (Fin 2) L) :
    amp (Function.update W l0 (c • A)) σ = c * amp (Function.update W l0 A) σ := by
  unfold amp
  have hr : ∀ C : M2, ∏ l ∈ univ.erase l0, Function.update W l0 C l (σ l.succ) (σ l.castSucc) =
      ∏ l ∈ univ.erase l0, W l (σ l.succ) (σ l.castSucc) :=
    fun C => Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  rw [← Finset.mul_prod_erase univ _ (mem_univ l0), ← Finset.mul_prod_erase univ _ (mem_univ l0), hr, hr]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
  ring

open Classical in
/-- The first-order part of `coeff ω` in a perturbation `G` of gate `l0`. -/
def dcoeff {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G : M2) (ω : ℤ) : ℂ :=
  ∑ τ : Path (Fin 2) L, ∑ σ : Path (Fin 2) L, if Adm (id : Fin 2 → Fin 2) s0 ω τ σ then
    z (σ (Fin.last (L + 1))) * (starRingEnd ℂ (amp W τ) * amp (Function.update W l0 G) σ +
      starRingEnd ℂ (amp (Function.update W l0 G) τ) * amp W σ) else 0

open Classical in
/-- The second-order part. -/
def ddcoeff {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G : M2) (ω : ℤ) : ℂ :=
  ∑ τ : Path (Fin 2) L, ∑ σ : Path (Fin 2) L, if Adm (id : Fin 2 → Fin 2) s0 ω τ σ then
    z (σ (Fin.last (L + 1))) * (starRingEnd ℂ (amp (Function.update W l0 G) τ) * amp (Function.update W l0 G) σ) else 0

/-- `coeff ω (W_{l0} + ε G) = coeff ω W + ε dcoeff ω + ε² ddcoeff ω` for real `ε`. -/
theorem coeff_expand {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (G : M2) (ω : ℤ)
    (ε : ℝ) :
    coeff (id : Fin 2 → Fin 2) z s0 (Function.update W l0 (W l0 + (ε : ℂ) • G)) ω =
      coeff (id : Fin 2 → Fin 2) z s0 W ω + (ε : ℂ) * dcoeff z s0 W l0 G ω + (ε : ℂ) ^ 2 * ddcoeff z s0 W l0 G ω := by
  unfold coeff dcoeff ddcoeff
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  split_ifs
  · unfold term
    rw [amp_update_add, amp_update_add, amp_update_smul, amp_update_smul, Function.update_eq_self]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    ring
  · simp

/-- **Proposition A.16(ii), frequencies.** At a no-flip point (diagonal middle gates), a flip `G` at middle gate `l0` changes, to
first order, only the frequencies `±l0` and `±(L − l0)`. -/
theorem dcoeff_eq_zero {L : ℕ} (z : Fin 2 → ℂ) (s0 : Fin 2) (W : Fin (L + 1) → M2)
    (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → IsDiag (W l))
    (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L) (G : M2) (hG : IsOff G) (ω : ℤ)
    (hω : ω ≠ (l0.val : ℤ) ∧ ω ≠ -(l0.val : ℤ) ∧ ω ≠ (L : ℤ) - l0.val ∧ ω ≠ -((L : ℤ) - l0.val)) :
    dcoeff z s0 W l0 G ω = 0 := by
  have hd : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → l ≠ l0 → IsDiag (Function.update W l0 G l) :=
    fun l a b c => by rw [Function.update_of_ne c]; exact hV l a b
  have hoff : IsOff (Function.update W l0 G l0) := by rw [Function.update_self]; exact hG
  have hle : l0.val ≤ L := by omega
  unfold dcoeff
  refine sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => ?_
  split_ifs with hA
  · have h3 := hA.2.2.2
    have t1 : starRingEnd ℂ (amp W τ) * amp (Function.update W l0 G) σ = 0 := by
      by_cases hτ : amp W τ = 0
      · simp [hτ]
      by_cases hσ : amp (Function.update W l0 G) σ = 0
      · simp [hσ]
      exfalso
      rcases zeros_of_amp_diag W hV τ hτ with a | a <;>
        rcases zeros_of_amp_flip _ l0 h0 h1 hd hoff σ hσ with b | b <;>
        rw [a, b] at h3 <;> push_cast [hle] at h3 <;> omega
    have t2 : starRingEnd ℂ (amp (Function.update W l0 G) τ) * amp W σ = 0 := by
      by_cases hσ : amp W σ = 0
      · simp [hσ]
      by_cases hτ : amp (Function.update W l0 G) τ = 0
      · simp [hτ]
      exfalso
      rcases zeros_of_amp_flip _ l0 h0 h1 hd hoff τ hτ with a | a <;>
        rcases zeros_of_amp_diag W hV σ hσ with b | b <;>
        rw [a, b] at h3 <;> push_cast [hle] at h3 <;> omega
    rw [t1, t2, add_zero, mul_zero]
  · rfl

end NoFlipBook

#print axioms NoFlipBook.zeros_of_amp_diag
#print axioms NoFlipBook.coeff_eq_zero_diag
#print axioms NoFlipBook.zeros_of_amp_flip
#print axioms NoFlipBook.coeff_expand
#print axioms NoFlipBook.dcoeff_eq_zero
