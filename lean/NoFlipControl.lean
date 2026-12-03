/-
NoFlipControl.lean — Proposition A.16(iii): the lower-band controls are the actual entries of J (round 1, 24 Nov 2026; written by
Claude).

`NoFlipA16.part_iii` proves the identities 4|c_E|² + c_lo² = sin²β and 4|c_E|² + c_hi² = sin²α for the numbers
c_lo = sin β |cos α| and c_hi = sin α |cos β|. This file proves that these numbers are what the proposition calls them: at a no-flip
point, for a flip (Pauli Y or Z) at a middle gate l with 2l ≠ E, the two rows of J that belong to c_{E−l} have entries of total
size c_lo, and the two rows of c_l entries of total size c_hi:

  * `control_lo`   J_{2k−1, j}² + J_{2k, j}² = (sin β |cos α|)²,   k = E − l;
  * `control_hi`   J_{2k−1, j}² + J_{2k, j}² = (sin α |cos β|)²,   k = l.

(For 2l = E the two frequencies coincide and the column carries the sum of both contributions.)

Proof. With diagonal middle gates and the flip at l, a bra/ket pair contributes to the first-order path sum only if one path stays
on one label and the other flips once, at l (`shape_c`, `shape_f`); the label counts fix which pairs reach c_{E−l} and c_l
(`zeros_cPath`, `zeros_fPath`), two for each output state. Their amplitudes are products over the blocks (`amp_c`, `amp_f`); the
factors of all blocks other than the first and block l agree between the two pairs and have modulus one (`two_prod`), and the first
block and block l give |ψ_0|² − |ψ_1|² (resp. conj ψ_0 ψ_1) times a unit factor.
-/
import Mathlib
import PhaseLocking
import PathStructure
import NoFlipBook
import FrameLink
import FrameLink2
import EndGateCircuit
import PathExpansion
import NoFlipJ
import NoFlipA16

open Finset Matrix PathStructure NoFlipBook

noncomputable section

namespace NoFlipControl

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Two families of paths -/

/-- The other label. -/
def fl (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

lemma fl_zero : fl 0 = 1 := by simp [fl]
lemma fl_one : fl 1 = 0 := by simp [fl]

lemma fl_of_ne : ∀ a b : Fin 2, b ≠ a → b = fl a := by decide

/-- Label at position `p` of a path that flips once, after position `l0`. -/
def lab (l0 : ℕ) (a : Fin 2) (p : ℕ) : Fin 2 := if p ≤ l0 then a else fl a

/-- Input 0, label `a` at every interior point, output `i`. -/
def cPath (L : ℕ) (a i : Fin 2) : Path (Fin 2) L :=
  fun p => if p = Fin.last (L + 1) then i else if p = 0 then 0 else a

/-- Input 0, label `a` at the interior points `1, …, l0`, the other label after, output `i`. -/
def fPath (L l0 : ℕ) (a i : Fin 2) : Path (Fin 2) L :=
  fun p => if p = Fin.last (L + 1) then i else if p = 0 then 0 else lab l0 a p.val

section paths

variable {L : ℕ}

lemma cPath_apply (a i : Fin 2) (p : Fin (L + 2)) :
    cPath L a i p = if p.val = L + 1 then i else if p.val = 0 then 0 else a := by
  unfold cPath
  have e1 : (p = Fin.last (L + 1)) ↔ p.val = L + 1 := by rw [Fin.ext_iff, Fin.val_last]
  have e2 : (p = 0) ↔ p.val = 0 := ⟨fun h => by subst h; simp, fun h => Fin.ext (h.trans (by simp))⟩
  by_cases h1 : p.val = L + 1
  · rw [if_pos (e1.mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1]
    by_cases h2 : p.val = 0
    · rw [if_pos (e2.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2]

lemma fPath_apply (l0 : ℕ) (a i : Fin 2) (p : Fin (L + 2)) :
    fPath L l0 a i p = if p.val = L + 1 then i else if p.val = 0 then 0 else lab l0 a p.val := by
  unfold fPath
  have e1 : (p = Fin.last (L + 1)) ↔ p.val = L + 1 := by rw [Fin.ext_iff, Fin.val_last]
  have e2 : (p = 0) ↔ p.val = 0 := ⟨fun h => by subst h; simp, fun h => Fin.ext (h.trans (by simp))⟩
  by_cases h1 : p.val = L + 1
  · rw [if_pos (e1.mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1]
    by_cases h2 : p.val = 0
    · rw [if_pos (e2.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2]

lemma cPath_zero (a i : Fin 2) : cPath L a i 0 = 0 := by
  unfold cPath; rw [if_neg (Fin.last_pos).ne, if_pos rfl]

lemma fPath_zero (l0 : ℕ) (a i : Fin 2) : fPath L l0 a i 0 = 0 := by
  unfold fPath; rw [if_neg (Fin.last_pos).ne, if_pos rfl]

lemma cPath_last (a i : Fin 2) : cPath L a i (Fin.last (L + 1)) = i := by
  unfold cPath; rw [if_pos rfl]

lemma fPath_last (l0 : ℕ) (a i : Fin 2) : fPath L l0 a i (Fin.last (L + 1)) = i := by
  unfold fPath; rw [if_pos rfl]

lemma cPath_interior (a i : Fin 2) (k : Fin L) : cPath L a i (interior k) = a := by
  have hk := k.isLt
  rw [cPath_apply, interior_val, if_neg (by omega), if_neg (by omega)]

lemma fPath_interior (l0 : ℕ) (a i : Fin 2) (k : Fin L) :
    fPath L l0 a i (interior k) = if k.val < l0 then a else fl a := by
  have hk := k.isLt
  rw [fPath_apply, interior_val, if_neg (by omega), if_neg (by omega)]
  unfold lab
  by_cases h : k.val < l0
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma cPath_label (hL : 0 < L) {a a' i i' : Fin 2} (h : cPath L a i = cPath L a' i') : a = a' := by
  have := congrFun h (interior ⟨0, hL⟩)
  rwa [cPath_interior, cPath_interior] at this

lemma fPath_label (l0 : ℕ) (hl : 0 < l0) (hL : 0 < L) {a a' i i' : Fin 2} (h : fPath L l0 a i = fPath L l0 a' i') :
    a = a' := by
  have := congrFun h (interior ⟨0, hL⟩)
  rwa [fPath_interior, fPath_interior, if_pos (show (0 : ℕ) < l0 from hl), if_pos (show (0 : ℕ) < l0 from hl)] at this

/-! ## Label counts -/

lemma zeros_cPath (a i : Fin 2) : zeros (id : Fin 2 → Fin 2) (cPath L a i) = if a = 0 then L else 0 := by
  unfold zeros
  simp only [id, cPath_interior]
  by_cases ha : a = 0
  · rw [if_pos ha, Finset.filter_true_of_mem (fun k _ => ha)]
    simp
  · rw [if_neg ha, Finset.filter_false_of_mem (fun k _ => ha)]
    simp

lemma card_lt (l0 : ℕ) (h : l0 ≤ L) : (univ.filter (fun k : Fin L => k.val < l0)).card = l0 := by
  have hm : (univ.filter (fun k : Fin L => k.val < l0)).map Fin.valEmbedding = range l0 := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hi; exact ⟨⟨i, by omega⟩, hi, rfl⟩
  rw [← Finset.card_map, hm, card_range]

lemma zeros_fPath (l0 : ℕ) (hl : l0 ≤ L) (a i : Fin 2) :
    zeros (id : Fin 2 → Fin 2) (fPath L l0 a i) = if a = 0 then l0 else L - l0 := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) (fun k : Fin L => k.val < l0)
  simp only [card_univ, Fintype.card_fin] at hsum
  rw [card_lt l0 hl] at hsum
  unfold zeros
  simp only [id, fPath_interior]
  by_cases ha : a = 0
  · rw [if_pos ha]
    have e : univ.filter (fun k : Fin L => (if k.val < l0 then a else fl a) = 0) =
        univ.filter (fun k : Fin L => k.val < l0) := by
      apply Finset.filter_congr
      intro k _
      by_cases hk : k.val < l0
      · simp [hk, ha]
      · simp [hk, ha, fl]
    rw [e, card_lt l0 hl]
  · rw [if_neg ha]
    have ha1 : a = 1 := fin2_eq_one_of_ne_zero ha
    have e : univ.filter (fun k : Fin L => (if k.val < l0 then a else fl a) = 0) =
        univ.filter (fun k : Fin L => ¬ k.val < l0) := by
      apply Finset.filter_congr
      intro k _
      by_cases hk : k.val < l0
      · simp [hk, ha1]
      · simp [hk, ha1, fl]
    rw [e]
    omega

/-! ## Shapes of the paths with non-zero amplitude -/

lemma shape_c (W : Fin (L + 1) → M2) (hD : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → NoFlipBook.IsDiag (W l)) (hL : 0 < L)
    (τ : Path (Fin 2) L) (h : amp W τ ≠ 0) (h0 : τ 0 = 0) :
    τ = cPath L (τ (interior ⟨0, hL⟩)) (τ (Fin.last (L + 1))) := by
  have hc := interior_const W hD τ h hL
  funext p
  by_cases hl : p = Fin.last (L + 1)
  · rw [hl, cPath_last]
  by_cases hp0 : p = 0
  · rw [hp0, cPath_zero, h0]
  obtain ⟨k, rfl⟩ := exists_interior p hp0 hl
  rw [cPath_interior]
  exact hc k

lemma flip_labels (V : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L)
    (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → l ≠ l0 → NoFlipBook.IsDiag (V l)) (hG : NoFlipBook.IsOff (V l0))
    (σ : Path (Fin 2) L) (h : amp V σ ≠ 0) (hL : 0 < L) :
    ∀ k : Fin L, σ (interior k) =
      if k.val < l0.val then σ (interior ⟨0, hL⟩) else fl (σ (interior ⟨0, hL⟩)) := by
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
  have hflip : σ (interior ⟨l0.val, h1⟩) ≠ σ (interior ⟨0, hL⟩) := by
    have hg := factor_ne h l0
    have e1 : l0.succ = interior (⟨l0.val, h1⟩ : Fin L) := by ext; simp [interior_val]
    have e2 : l0.castSucc = interior (⟨l0.val - 1, by omega⟩ : Fin L) := by ext; simp [interior_val]; omega
    rw [e1, e2] at hg
    rw [← hbefore (l0.val - 1) (by omega) (by omega)]
    exact ne_of_off hG hg
  intro k
  by_cases hkl : k.val < l0.val
  · rw [if_pos hkl]
    exact hbefore k.val k.isLt hkl
  · rw [if_neg hkl]
    exact (hafter k.val k.isLt (by omega)).trans (fl_of_ne _ _ hflip)

lemma shape_f (V : Fin (L + 1) → M2) (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L)
    (hV : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → l ≠ l0 → NoFlipBook.IsDiag (V l)) (hG : NoFlipBook.IsOff (V l0))
    (σ : Path (Fin 2) L) (h : amp V σ ≠ 0) (hs0 : σ 0 = 0) (hL : 0 < L) :
    σ = fPath L l0.val (σ (interior ⟨0, hL⟩)) (σ (Fin.last (L + 1))) := by
  have hk := flip_labels V l0 h0 h1 hV hG σ h hL
  funext p
  by_cases hl : p = Fin.last (L + 1)
  · rw [hl, fPath_last]
  by_cases hp0 : p = 0
  · rw [hp0, fPath_zero, hs0]
  obtain ⟨k, rfl⟩ := exists_interior p hp0 hl
  rw [fPath_interior]
  exact hk k

/-! ## Reducing a double path sum to the two families -/

lemma pair_sum (A B : Fin 2 → Fin 2 → Path (Fin 2) L)
    (hA : ∀ a i, A a i (Fin.last (L + 1)) = i)
    (hAi : ∀ a a' i i', A a i = A a' i' → a = a') (hBi : ∀ b b' i i', B b i = B b' i' → b = b')
    (F : Path (Fin 2) L → Path (Fin 2) L → ℂ)
    (hF : ∀ τ σ, F τ σ ≠ 0 → τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) ∧
      ∃ a b, τ = A a (τ (Fin.last (L + 1))) ∧ σ = B b (σ (Fin.last (L + 1)))) :
    ∑ τ, ∑ σ, F τ σ = ∑ i : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, F (A a i) (B b i) := by
  rw [← Fintype.sum_prod_type' F]
  have e : ∑ i : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, F (A a i) (B b i) =
      ∑ t : Fin 2 × Fin 2 × Fin 2, F (A t.2.1 t.1) (B t.2.2 t.1) := by
    simp only [Fintype.sum_prod_type]
  rw [e]
  symm
  refine Finset.sum_bij_ne_zero (fun t _ _ => (A t.2.1 t.1, B t.2.2 t.1)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · rintro ⟨i, a, b⟩ _ _ ⟨i', a', b'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : i = i' := by
      have := congrFun h1 (Fin.last (L + 1))
      rwa [hA, hA] at this
    have ha := hAi _ _ _ _ h1
    have hb := hBi _ _ _ _ h2
    subst hi ha hb
    rfl
  · rintro ⟨τ, σ⟩ _ hne
    obtain ⟨hl, a, b, hτ, hσ⟩ := hF τ σ hne
    refine ⟨(τ (Fin.last (L + 1)), a, b), Finset.mem_univ _, ?_, ?_⟩
    · show F (A a (τ (Fin.last (L + 1)))) (B b (τ (Fin.last (L + 1)))) ≠ 0
      rw [← hτ, hl, ← hσ]
      exact hne
    · show (A a (τ (Fin.last (L + 1))), B b (τ (Fin.last (L + 1)))) = (τ, σ)
      refine Prod.ext hτ.symm ?_
      show B b (τ (Fin.last (L + 1))) = σ
      rw [hl]
      exact hσ.symm

/-! ## Amplitudes of the two families -/

/-- Factor of block `l` (`l < L`) of a path of the first family. -/
def cf (V : Fin (L + 1) → M2) (a : Fin 2) (l : Fin L) : ℂ := V l.castSucc a (if l.val = 0 then 0 else a)

/-- Factor of block `l` (`l < L`) of a path of the second family. -/
def ff (V : Fin (L + 1) → M2) (l0 : ℕ) (b : Fin 2) (l : Fin L) : ℂ :=
  V l.castSucc (lab l0 b (l.val + 1)) (if l.val = 0 then 0 else lab l0 b l.val)

lemma amp_c (V : Fin (L + 1) → M2) (hL : 0 < L) (a i : Fin 2) :
    amp V (cPath L a i) = (∏ l, cf V a l) * V (Fin.last L) i a := by
  unfold amp
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    have hl := l.isLt
    unfold cf
    rw [cPath_apply, cPath_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [cPath_apply, cPath_apply, Fin.succ_last, Fin.val_last, if_pos rfl, Fin.val_castSucc, Fin.val_last,
      if_neg (by omega), if_neg (by omega)]

lemma amp_f (V : Fin (L + 1) → M2) (l0 : ℕ) (hl0 : l0 < L) (b i : Fin 2) :
    amp V (fPath L l0 b i) = (∏ l, ff V l0 b l) * V (Fin.last L) i (fl b) := by
  unfold amp
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    have hl := l.isLt
    unfold ff
    rw [fPath_apply, fPath_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have e : lab l0 b L = fl b := by unfold lab; rw [if_neg (by omega)]
    rw [fPath_apply, fPath_apply, Fin.succ_last, Fin.val_last, if_pos rfl, Fin.val_castSucc, Fin.val_last,
      if_neg (by omega), if_neg (by omega), e]

lemma cf_zero (V : Fin (L + 1) → M2) (a : Fin 2) (hL : 0 < L) : cf V a ⟨0, hL⟩ = V 0 a 0 := by
  unfold cf
  rw [if_pos rfl, show ((⟨0, hL⟩ : Fin L).castSucc : Fin (L + 1)) = 0 from Fin.ext (by simp)]

lemma cf_mid (V : Fin (L + 1) → M2) (a : Fin 2) (l : Fin L) (hl : l.val ≠ 0) : cf V a l = V l.castSucc a a := by
  unfold cf; rw [if_neg hl]

lemma ff_zero (V : Fin (L + 1) → M2) (l0 : ℕ) (b : Fin 2) (hL : 0 < L) (hl0 : 0 < l0) :
    ff V l0 b ⟨0, hL⟩ = V 0 b 0 := by
  unfold ff lab
  rw [if_pos rfl, if_pos (show (0 : ℕ) + 1 ≤ l0 by omega),
    show ((⟨0, hL⟩ : Fin L).castSucc : Fin (L + 1)) = 0 from Fin.ext (by simp)]

lemma ff_before (V : Fin (L + 1) → M2) (l0 : ℕ) (b : Fin 2) (l : Fin L) (hl : l.val ≠ 0) (hlt : l.val < l0) :
    ff V l0 b l = V l.castSucc b b := by
  unfold ff lab
  rw [if_neg hl, if_pos (by omega), if_pos (by omega)]

lemma ff_at (V : Fin (L + 1) → M2) (l0 : ℕ) (b : Fin 2) (l : Fin L) (hl : l.val ≠ 0) (heq : l.val = l0) :
    ff V l0 b l = V l.castSucc (fl b) b := by
  unfold ff lab
  rw [if_neg hl, if_neg (by omega), if_pos (by omega)]

lemma ff_after (V : Fin (L + 1) → M2) (l0 : ℕ) (b : Fin 2) (l : Fin L) (hl : l.val ≠ 0) (hgt : l0 < l.val) :
    ff V l0 b l = V l.castSucc (fl b) (fl b) := by
  unfold ff lab
  rw [if_neg hl, if_neg (by omega), if_neg (by omega)]

/-! ## Two products that agree away from two blocks -/

lemma two_prod {n : ℕ} (u v : Fin n → ℂ) (a b : Fin n) (hab : a ≠ b)
    (h : ∀ l, l ≠ a → l ≠ b → u l = v l ∧ ‖u l‖ = 1) (X Y : ℂ) :
    ‖(∏ l, u l) * X + (∏ l, v l) * Y‖ = ‖u a * u b * X + v a * v b * Y‖ := by
  have hb : b ∈ (univ : Finset (Fin n)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hu : ∏ l, u l = u a * (u b * ∏ l ∈ ((univ.erase a).erase b), u l) := by
    rw [← Finset.mul_prod_erase univ u (Finset.mem_univ a), ← Finset.mul_prod_erase _ u hb]
  have hv : ∏ l, v l = v a * (v b * ∏ l ∈ ((univ.erase a).erase b), v l) := by
    rw [← Finset.mul_prod_erase univ v (Finset.mem_univ a), ← Finset.mul_prod_erase _ v hb]
  have hR : ∏ l ∈ ((univ.erase a).erase b), v l = ∏ l ∈ ((univ.erase a).erase b), u l := by
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨hlb, hl'⟩ := Finset.mem_erase.mp hl
    obtain ⟨hla, _⟩ := Finset.mem_erase.mp hl'
    exact (h l hla hlb).1.symm
  have hn : ‖∏ l ∈ ((univ.erase a).erase b), u l‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun l hl => ?_
    obtain ⟨hlb, hl'⟩ := Finset.mem_erase.mp hl
    obtain ⟨hla, _⟩ := Finset.mem_erase.mp hl'
    exact (h l hla hlb).2
  rw [hu, hv, hR]
  have e : u a * (u b * ∏ l ∈ ((univ.erase a).erase b), u l) * X +
      v a * (v b * ∏ l ∈ ((univ.erase a).erase b), u l) * Y =
      (∏ l ∈ ((univ.erase a).erase b), u l) * (u a * u b * X + v a * v b * Y) := by ring
  rw [e, norm_mul, hn, one_mul]

lemma cm1 (z : ℂ) (hz : ‖z‖ = 1) : starRingEnd ℂ z * z = 1 := by
  rw [Complex.conj_mul', hz]; simp

/-! ## The first-order path sums at the two frequencies -/

section generic

variable (W : Fin (L + 1) → M2) (z : Fin 2 → ℂ) (l0 : Fin (L + 1)) (h0 : 0 < l0.val) (h1 : l0.val < L)
  (hD : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → NoFlipBook.IsDiag (W l))
  (hU : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → ‖W l 0 0‖ = 1 ∧ ‖W l 1 1‖ = 1)
  (K : M2) (hK : NoFlipBook.IsOff K) (hKh : starRingEnd ℂ (K 0 1) = K 1 0) (hK1 : ‖K 1 0‖ = 1)

open Classical in
/-- `dcoeff` as the sum of its two halves. -/
lemma dcoeff_split (G : M2) (ω : ℤ) :
    dcoeff z 0 W l0 G ω =
      (∑ τ : Path (Fin 2) L, ∑ σ : Path (Fin 2) L, if Adm (id : Fin 2 → Fin 2) 0 ω τ σ then
        z (σ (Fin.last (L + 1))) * (starRingEnd ℂ (amp W τ) * amp (Function.update W l0 G) σ) else 0) +
      (∑ τ : Path (Fin 2) L, ∑ σ : Path (Fin 2) L, if Adm (id : Fin 2 → Fin 2) 0 ω τ σ then
        z (σ (Fin.last (L + 1))) * (starRingEnd ℂ (amp (Function.update W l0 G) τ) * amp W σ) else 0) := by
  unfold dcoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> ring

lemma adm_cf (ω : ℤ) (a b i : Fin 2) :
    Adm (id : Fin 2 → Fin 2) 0 ω (cPath L a i) (fPath L l0.val b i) ↔
      ((zeros (id : Fin 2 → Fin 2) (cPath L a i) : ℤ) - zeros (id : Fin 2 → Fin 2) (fPath L l0.val b i) = ω) := by
  unfold Adm
  exact ⟨fun h => h.2.2.2, fun h => ⟨cPath_zero a i, fPath_zero _ b i, by rw [cPath_last, fPath_last], h⟩⟩

lemma adm_fc (ω : ℤ) (a b i : Fin 2) :
    Adm (id : Fin 2 → Fin 2) 0 ω (fPath L l0.val b i) (cPath L a i) ↔
      ((zeros (id : Fin 2 → Fin 2) (fPath L l0.val b i) : ℤ) - zeros (id : Fin 2 → Fin 2) (cPath L a i) = ω) := by
  unfold Adm
  exact ⟨fun h => h.2.2.2, fun h => ⟨fPath_zero _ b i, cPath_zero a i, by rw [cPath_last, fPath_last], h⟩⟩

open Classical in
include h0 h1 hD hK in
/-- The pairs that survive in the two halves: a constant path against a path flipping at `l0`. -/
lemma halves (ω : ℤ) :
    dcoeff z 0 W l0 (W l0 * (Complex.I • K)) ω =
      (∑ i : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        if Adm (id : Fin 2 → Fin 2) 0 ω (cPath L a i) (fPath L l0.val b i) then
          z i * (starRingEnd ℂ (amp W (cPath L a i)) *
            amp (Function.update W l0 (W l0 * (Complex.I • K))) (fPath L l0.val b i)) else 0) +
      (∑ i : Fin 2, ∑ b : Fin 2, ∑ a : Fin 2,
        if Adm (id : Fin 2 → Fin 2) 0 ω (fPath L l0.val b i) (cPath L a i) then
          z i * (starRingEnd ℂ (amp (Function.update W l0 (W l0 * (Complex.I • K))) (fPath L l0.val b i)) *
            amp W (cPath L a i)) else 0) := by
  have hL : 0 < L := by omega
  have hDl0 := hD l0 h0 h1
  have hd' : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → l ≠ l0 →
      NoFlipBook.IsDiag (Function.update W l0 (W l0 * (Complex.I • K)) l) :=
    fun l a b c => by rw [Function.update_of_ne c]; exact hD l a b
  have hoff : NoFlipBook.IsOff (Function.update W l0 (W l0 * (Complex.I • K)) l0) := by
    rw [Function.update_self]
    unfold NoFlipBook.IsDiag at hDl0
    unfold NoFlipBook.IsOff at hK ⊢
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hDl0.1, hDl0.2, hK.1, hK.2]
  rw [dcoeff_split]
  congr 1
  · refine (pair_sum (cPath L) (fPath L l0.val) (fun a i => cPath_last a i)
      (fun a a' i i' h => cPath_label hL h) (fun b b' i i' h => fPath_label _ h0 hL h) _ ?_).trans ?_
    · intro τ σ hne
      split_ifs at hne with hA
      · have hτ : amp W τ ≠ 0 := fun h => hne (by rw [h]; simp)
        have hσ : amp (Function.update W l0 (W l0 * (Complex.I • K))) σ ≠ 0 := fun h => hne (by rw [h]; simp)
        exact ⟨hA.2.2.1, τ (interior ⟨0, hL⟩), σ (interior ⟨0, hL⟩), shape_c W hD hL τ hτ hA.1,
          shape_f _ l0 h0 h1 hd' hoff σ hσ hA.2.1 hL⟩
      · exact absurd rfl hne
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [fPath_last]
  · refine (pair_sum (fPath L l0.val) (cPath L) (fun b i => fPath_last _ b i)
      (fun b b' i i' h => fPath_label _ h0 hL h) (fun a a' i i' h => cPath_label hL h) _ ?_).trans ?_
    · intro τ σ hne
      split_ifs at hne with hA
      · have hτ : amp (Function.update W l0 (W l0 * (Complex.I • K))) τ ≠ 0 := fun h => hne (by rw [h]; simp)
        have hσ : amp W σ ≠ 0 := fun h => hne (by rw [h]; simp)
        exact ⟨hA.2.2.1, τ (interior ⟨0, hL⟩), σ (interior ⟨0, hL⟩), shape_f _ l0 h0 h1 hd' hoff τ hτ hA.1 hL,
          shape_c W hD hL σ hσ hA.2.1⟩
      · exact absurd rfl hne
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [cPath_last]

lemma zc0 (i : Fin 2) : zeros (id : Fin 2 → Fin 2) (cPath L 0 i) = L := by rw [zeros_cPath, if_pos rfl]
lemma zc1 (i : Fin 2) : zeros (id : Fin 2 → Fin 2) (cPath L 1 i) = 0 := by rw [zeros_cPath, if_neg (by decide)]

include h1 in
lemma zf0 (i : Fin 2) : zeros (id : Fin 2 → Fin 2) (fPath L l0.val 0 i) = l0.val := by
  rw [zeros_fPath _ (by omega), if_pos rfl]

include h1 in
lemma zf1 (i : Fin 2) : zeros (id : Fin 2 → Fin 2) (fPath L l0.val 1 i) = L - l0.val := by
  rw [zeros_fPath _ (by omega), if_neg (by decide)]

/-- Common facts about the perturbed gate `G = W_{l0} (iK)`. -/
lemma G_entries (hDl0 : NoFlipBook.IsDiag (W l0)) :
    (W l0 * (Complex.I • K)) 1 0 = W l0 1 1 * (Complex.I * K 1 0) ∧
      (W l0 * (Complex.I • K)) 0 1 = W l0 0 0 * (Complex.I * K 0 1) := by
  unfold NoFlipBook.IsDiag at hDl0
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hDl0.1, hDl0.2]

include h0 h1 hD hU hK hKh hK1 in
/-- **Lower band.** `|∂c_{E−l}| = |Σ_i z_i conj(W_E i0) W_E i1| · | |ψ_0|² − |ψ_1|² |` for a flip `G = W_l (iK)` at middle gate `l`
with `2l ≠ E`. -/
theorem dcoeff_lo (h2 : 2 * l0.val ≠ L) :
    ‖dcoeff z 0 W l0 (W l0 * (Complex.I • K)) ((L - l0.val : ℕ) : ℤ)‖ =
      ‖∑ i, z i * starRingEnd ℂ (W (Fin.last L) i 0) * W (Fin.last L) i 1‖ * |‖W 0 0 0‖ ^ 2 - ‖W 0 1 0‖ ^ 2| := by
  classical
  have hL : 0 < L := by omega
  rw [halves (h0 := h0) (h1 := h1) (hD := hD) (hK := hK)]
  set G := W l0 * (Complex.I • K) with hGdef
  set W' := Function.update W l0 G with hW'
  have hlast : W' (Fin.last L) = W (Fin.last L) := by
    rw [hW', Function.update_of_ne]; intro h; rw [← h] at h1; simp at h1
  have hW0 : W' 0 = W 0 := by
    rw [hW', Function.update_of_ne]; intro h; rw [← h] at h0; simp at h0
  have hWl0 : W' l0 = G := by rw [hW', Function.update_self]
  have S1 : ∀ i : Fin 2, (∑ a : Fin 2, ∑ b : Fin 2,
      if Adm (id : Fin 2 → Fin 2) 0 ((L - l0.val : ℕ) : ℤ) (cPath L a i) (fPath L l0.val b i) then
        z i * (starRingEnd ℂ (amp W (cPath L a i)) * amp W' (fPath L l0.val b i)) else 0) =
      z i * (starRingEnd ℂ (amp W (cPath L 0 i)) * amp W' (fPath L l0.val 0 i)) := by
    intro i
    simp only [Fin.sum_univ_two]
    rw [if_pos ((adm_cf l0 ((L - l0.val : ℕ) : ℤ) 0 0 i).mpr (by rw [zc0, zf0 l0 h1]; omega)),
      if_neg (fun h => by
        have := (adm_cf l0 ((L - l0.val : ℕ) : ℤ) 0 1 i).mp h; rw [zc0, zf1 l0 h1] at this; omega),
      if_neg (fun h => by
        have := (adm_cf l0 ((L - l0.val : ℕ) : ℤ) 1 0 i).mp h; rw [zc1, zf0 l0 h1] at this; omega),
      if_neg (fun h => by
        have := (adm_cf l0 ((L - l0.val : ℕ) : ℤ) 1 1 i).mp h; rw [zc1, zf1 l0 h1] at this; omega)]
    ring
  have S2 : ∀ i : Fin 2, (∑ b : Fin 2, ∑ a : Fin 2,
      if Adm (id : Fin 2 → Fin 2) 0 ((L - l0.val : ℕ) : ℤ) (fPath L l0.val b i) (cPath L a i) then
        z i * (starRingEnd ℂ (amp W' (fPath L l0.val b i)) * amp W (cPath L a i)) else 0) =
      z i * (starRingEnd ℂ (amp W' (fPath L l0.val 1 i)) * amp W (cPath L 1 i)) := by
    intro i
    simp only [Fin.sum_univ_two]
    rw [if_neg (fun h => by
        have := (adm_fc l0 ((L - l0.val : ℕ) : ℤ) 0 0 i).mp h; rw [zf0 l0 h1, zc0] at this; omega),
      if_neg (fun h => by
        have := (adm_fc l0 ((L - l0.val : ℕ) : ℤ) 1 0 i).mp h; rw [zf0 l0 h1, zc1] at this; omega),
      if_neg (fun h => by
        have := (adm_fc l0 ((L - l0.val : ℕ) : ℤ) 0 1 i).mp h; rw [zf1 l0 h1, zc0] at this; omega),
      if_pos ((adm_fc l0 ((L - l0.val : ℕ) : ℤ) 1 1 i).mpr (by rw [zf1 l0 h1, zc1]; omega))]
    ring
  rw [Finset.sum_congr rfl fun i _ => S1 i, Finset.sum_congr rfl fun i _ => S2 i]
  set A := ∑ i, z i * starRingEnd ℂ (W (Fin.last L) i 0) * W (Fin.last L) i 1 with hA
  have e : (∑ i : Fin 2, z i * (starRingEnd ℂ (amp W (cPath L 0 i)) * amp W' (fPath L l0.val 0 i))) +
      (∑ i : Fin 2, z i * (starRingEnd ℂ (amp W' (fPath L l0.val 1 i)) * amp W (cPath L 1 i))) =
      (∏ l, (starRingEnd ℂ (cf W 0 l) * ff W' l0.val 0 l)) * A +
        (∏ l, (starRingEnd ℂ (ff W' l0.val 1 l) * cf W 1 l)) * A := by
    simp only [Finset.prod_mul_distrib, ← map_prod, hA, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [amp_c W hL, amp_f W' _ h1, amp_f W' _ h1, amp_c W hL, hlast, fl_zero, fl_one, map_mul, map_mul]
    ring
  rw [e]
  have hab : (⟨0, hL⟩ : Fin L) ≠ ⟨l0.val, h1⟩ := fun h => by
    have := congrArg Fin.val h
    exact absurd this (show (0 : ℕ) ≠ l0.val by omega)
  rw [two_prod _ _ (⟨0, hL⟩ : Fin L) ⟨l0.val, h1⟩ hab]
  · try beta_reduce
    have hcl : ((⟨l0.val, h1⟩ : Fin L).castSucc : Fin (L + 1)) = l0 := Fin.ext (by simp)
    have hl0ne : (⟨l0.val, h1⟩ : Fin L).val ≠ 0 := by show l0.val ≠ 0; omega
    obtain ⟨hG10, hG01⟩ := G_entries W l0 K (hD l0 h0 h1)
    obtain ⟨hW00, hW11⟩ := hU l0 h0 h1
    rw [cf_zero W 0 hL, ff_zero W' _ 0 hL h0, ff_zero W' _ 1 hL h0, cf_zero W 1 hL,
      cf_mid W 0 _ hl0ne, ff_at W' l0.val 0 ⟨l0.val, h1⟩ hl0ne rfl, ff_at W' l0.val 1 ⟨l0.val, h1⟩ hl0ne rfl,
      cf_mid W 1 _ hl0ne, hcl, hW0, hWl0, fl_zero, fl_one]
    rw [← hGdef] at hG10 hG01
    rw [hG10, hG01, map_mul, map_mul, Complex.conj_I, hKh]
    have hp0 := Complex.conj_mul' (W 0 0 0)
    have hp1 := Complex.conj_mul' (W 0 1 0)
    refine (congrArg norm (?_ : _ = (starRingEnd ℂ (W l0 0 0) * W l0 1 1 * Complex.I * K 1 0 * A) *
      ((‖W 0 0 0‖ : ℂ) ^ 2 - (‖W 0 1 0‖ : ℂ) ^ 2))).trans ?_
    · linear_combination (starRingEnd ℂ (W l0 0 0) * W l0 1 1 * Complex.I * K 1 0 * A) * hp0 -
        (starRingEnd ℂ (W l0 0 0) * W l0 1 1 * Complex.I * K 1 0 * A) * hp1
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
      simp only [norm_mul, Complex.norm_conj, hW00, hW11, Complex.norm_I, hK1, Complex.norm_real, Real.norm_eq_abs,
        one_mul]
  · intro l hla hlb
    beta_reduce
    have hlv0 : l.val ≠ 0 := fun h => hla (Fin.ext h)
    have hlv1 : l.val ≠ l0.val := fun h => hlb (Fin.ext h)
    have hne : (l.castSucc : Fin (L + 1)) ≠ l0 := fun h => hlv1 (by rw [← h]; simp)
    have hm0 : 0 < (l.castSucc : Fin (L + 1)).val := by rw [Fin.val_castSucc]; omega
    have hm1 : (l.castSucc : Fin (L + 1)).val < L := by rw [Fin.val_castSucc]; exact l.isLt
    obtain ⟨hn0, hn1⟩ := hU _ hm0 hm1
    have hWl : W' l.castSucc = W l.castSucc := by rw [hW', Function.update_of_ne hne]
    rw [cf_mid W 0 l hlv0, cf_mid W 1 l hlv0]
    rcases Nat.lt_or_gt_of_ne hlv1 with hlt | hgt
    · rw [ff_before W' _ 0 l hlv0 hlt, ff_before W' _ 1 l hlv0 hlt, hWl, cm1 _ hn0, cm1 _ hn1]
      simp
    · rw [ff_after W' _ 0 l hlv0 hgt, ff_after W' _ 1 l hlv0 hgt, hWl, fl_zero, fl_one]
      refine ⟨rfl, ?_⟩
      rw [norm_mul, Complex.norm_conj, hn0, hn1, one_mul]

include h0 h1 hD hU hK hKh hK1 in
/-- **Upper band.** `|∂c_l| = |ψ_0||ψ_1| · |Σ_i z_i (|W_E i0|² − |W_E i1|²)|` for a flip `G = W_l (iK)` at middle gate `l` with
`2l ≠ E`. -/
theorem dcoeff_hi (h2 : 2 * l0.val ≠ L) :
    ‖dcoeff z 0 W l0 (W l0 * (Complex.I • K)) (l0.val : ℤ)‖ =
      ‖W 0 0 0‖ * ‖W 0 1 0‖ * ‖∑ i, z i * (starRingEnd ℂ (W (Fin.last L) i 0) * W (Fin.last L) i 0 -
        starRingEnd ℂ (W (Fin.last L) i 1) * W (Fin.last L) i 1)‖ := by
  classical
  have hL : 0 < L := by omega
  rw [halves (h0 := h0) (h1 := h1) (hD := hD) (hK := hK)]
  set G := W l0 * (Complex.I • K) with hGdef
  set W' := Function.update W l0 G with hW'
  have hlast : W' (Fin.last L) = W (Fin.last L) := by
    rw [hW', Function.update_of_ne]; intro h; rw [← h] at h1; simp at h1
  have hW0 : W' 0 = W 0 := by
    rw [hW', Function.update_of_ne]; intro h; rw [← h] at h0; simp at h0
  have hWl0 : W' l0 = G := by rw [hW', Function.update_self]
  have S1 : ∀ i : Fin 2, (∑ a : Fin 2, ∑ b : Fin 2,
      if Adm (id : Fin 2 → Fin 2) 0 (l0.val : ℤ) (cPath L a i) (fPath L l0.val b i) then
        z i * (starRingEnd ℂ (amp W (cPath L a i)) * amp W' (fPath L l0.val b i)) else 0) =
      z i * (starRingEnd ℂ (amp W (cPath L 0 i)) * amp W' (fPath L l0.val 1 i)) := by
    intro i
    simp only [Fin.sum_univ_two]
    rw [if_neg (fun h => by
        have := (adm_cf l0 (l0.val : ℤ) 0 0 i).mp h; rw [zc0, zf0 l0 h1] at this; omega),
      if_pos ((adm_cf l0 (l0.val : ℤ) 0 1 i).mpr (by rw [zc0, zf1 l0 h1]; omega)),
      if_neg (fun h => by
        have := (adm_cf l0 (l0.val : ℤ) 1 0 i).mp h; rw [zc1, zf0 l0 h1] at this; omega),
      if_neg (fun h => by
        have := (adm_cf l0 (l0.val : ℤ) 1 1 i).mp h; rw [zc1, zf1 l0 h1] at this; omega)]
    ring
  have S2 : ∀ i : Fin 2, (∑ b : Fin 2, ∑ a : Fin 2,
      if Adm (id : Fin 2 → Fin 2) 0 (l0.val : ℤ) (fPath L l0.val b i) (cPath L a i) then
        z i * (starRingEnd ℂ (amp W' (fPath L l0.val b i)) * amp W (cPath L a i)) else 0) =
      z i * (starRingEnd ℂ (amp W' (fPath L l0.val 0 i)) * amp W (cPath L 1 i)) := by
    intro i
    simp only [Fin.sum_univ_two]
    rw [if_neg (fun h => by
        have := (adm_fc l0 (l0.val : ℤ) 0 0 i).mp h; rw [zf0 l0 h1, zc0] at this; omega),
      if_pos ((adm_fc l0 (l0.val : ℤ) 1 0 i).mpr (by rw [zf0 l0 h1, zc1]; omega)),
      if_neg (fun h => by
        have := (adm_fc l0 (l0.val : ℤ) 0 1 i).mp h; rw [zf1 l0 h1, zc0] at this; omega),
      if_neg (fun h => by
        have := (adm_fc l0 (l0.val : ℤ) 1 1 i).mp h; rw [zf1 l0 h1, zc1] at this; omega)]
    ring
  rw [Finset.sum_congr rfl fun i _ => S1 i, Finset.sum_congr rfl fun i _ => S2 i]
  set B0 := ∑ i, z i * (starRingEnd ℂ (W (Fin.last L) i 0) * W (Fin.last L) i 0) with hB0
  set B1 := ∑ i, z i * (starRingEnd ℂ (W (Fin.last L) i 1) * W (Fin.last L) i 1) with hB1
  have e : (∑ i : Fin 2, z i * (starRingEnd ℂ (amp W (cPath L 0 i)) * amp W' (fPath L l0.val 1 i))) +
      (∑ i : Fin 2, z i * (starRingEnd ℂ (amp W' (fPath L l0.val 0 i)) * amp W (cPath L 1 i))) =
      (∏ l, (starRingEnd ℂ (cf W 0 l) * ff W' l0.val 1 l)) * B0 +
        (∏ l, (starRingEnd ℂ (ff W' l0.val 0 l) * cf W 1 l)) * B1 := by
    simp only [Finset.prod_mul_distrib, ← map_prod, hB0, hB1, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [amp_c W hL, amp_f W' _ h1, amp_f W' _ h1, amp_c W hL, hlast, fl_zero, fl_one, map_mul, map_mul]
    ring
  rw [e]
  have hsum : ∑ i, z i * (starRingEnd ℂ (W (Fin.last L) i 0) * W (Fin.last L) i 0 -
      starRingEnd ℂ (W (Fin.last L) i 1) * W (Fin.last L) i 1) = B0 - B1 := by
    rw [hB0, hB1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hab : (⟨0, hL⟩ : Fin L) ≠ ⟨l0.val, h1⟩ := fun h => by
    have := congrArg Fin.val h
    exact absurd this (show (0 : ℕ) ≠ l0.val by omega)
  rw [hsum, two_prod _ _ (⟨0, hL⟩ : Fin L) ⟨l0.val, h1⟩ hab]
  · try beta_reduce
    have hcl : ((⟨l0.val, h1⟩ : Fin L).castSucc : Fin (L + 1)) = l0 := Fin.ext (by simp)
    have hl0ne : (⟨l0.val, h1⟩ : Fin L).val ≠ 0 := by show l0.val ≠ 0; omega
    obtain ⟨hG10, hG01⟩ := G_entries W l0 K (hD l0 h0 h1)
    obtain ⟨hW00, hW11⟩ := hU l0 h0 h1
    have hK01 : K 0 1 = starRingEnd ℂ (K 1 0) := by rw [← hKh, Complex.conj_conj]
    rw [cf_zero W 0 hL, ff_zero W' _ 1 hL h0, ff_zero W' _ 0 hL h0, cf_zero W 1 hL,
      cf_mid W 0 _ hl0ne, ff_at W' l0.val 1 ⟨l0.val, h1⟩ hl0ne rfl, ff_at W' l0.val 0 ⟨l0.val, h1⟩ hl0ne rfl,
      cf_mid W 1 _ hl0ne, hcl, hW0, hWl0, fl_zero, fl_one]
    rw [← hGdef] at hG10 hG01
    rw [hG10, hG01, map_mul, map_mul, Complex.conj_I, hK01]
    have h00 := cm1 _ hW00
    have h11 := cm1 _ hW11
    refine (congrArg norm (?_ : _ = (starRingEnd ℂ (W 0 0 0) * W 0 1 0 * Complex.I * starRingEnd ℂ (K 1 0)) *
      (B0 - B1))).trans ?_
    · linear_combination (starRingEnd ℂ (W 0 0 0) * W 0 1 0 * Complex.I * starRingEnd ℂ (K 1 0) * B0) * h00 -
        (starRingEnd ℂ (W 0 0 0) * W 0 1 0 * Complex.I * starRingEnd ℂ (K 1 0) * B1) * h11
    · simp only [norm_mul, Complex.norm_conj, Complex.norm_I, hK1, mul_one]
  · intro l hla hlb
    beta_reduce
    have hlv0 : l.val ≠ 0 := fun h => hla (Fin.ext h)
    have hlv1 : l.val ≠ l0.val := fun h => hlb (Fin.ext h)
    have hne : (l.castSucc : Fin (L + 1)) ≠ l0 := fun h => hlv1 (by rw [← h]; simp)
    have hm0 : 0 < (l.castSucc : Fin (L + 1)).val := by rw [Fin.val_castSucc]; omega
    have hm1 : (l.castSucc : Fin (L + 1)).val < L := by rw [Fin.val_castSucc]; exact l.isLt
    obtain ⟨hn0, hn1⟩ := hU _ hm0 hm1
    have hWl : W' l.castSucc = W l.castSucc := by rw [hW', Function.update_of_ne hne]
    rw [cf_mid W 0 l hlv0, cf_mid W 1 l hlv0]
    rcases Nat.lt_or_gt_of_ne hlv1 with hlt | hgt
    · rw [ff_before W' _ 1 l hlv0 hlt, ff_before W' _ 0 l hlv0 hlt, hWl]
      refine ⟨rfl, ?_⟩
      rw [norm_mul, Complex.norm_conj, hn0, hn1, one_mul]
    · rw [ff_after W' _ 1 l hlv0 hgt, ff_after W' _ 0 l hlv0 hgt, hWl, fl_zero, fl_one, cm1 _ hn0, cm1 _ hn1]
      simp

end generic

end paths

/-! ## The paper's circuit: the entries of J -/

section circuit

variable (L : ℕ) (V : Fin (L + 1 + 1) → M2)

lemma readout_off (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖∑ i, (![1, -1] : Fin 2 → ℂ) i * starRingEnd ℂ (M i 0) * M i 1‖ = 2 * ‖M 0 0‖ * ‖M 0 1‖ := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM) 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Complex.star_def] at h
  have e : ∑ i, (![1, -1] : Fin 2 → ℂ) i * starRingEnd ℂ (M i 0) * M i 1 = 2 * (starRingEnd ℂ (M 0 0) * M 0 1) := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -h
  rw [e, norm_mul, norm_mul, Complex.norm_conj, show ‖(2 : ℂ)‖ = 2 by norm_num]
  ring

lemma readout_diag (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖∑ i, (![1, -1] : Fin 2 → ℂ) i * (starRingEnd ℂ (M i 0) * M i 0 - starRingEnd ℂ (M i 1) * M i 1)‖ =
      2 * |‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2| := by
  have c0 := PathExpansion.col_norm_sq M hM 0
  have c1 := PathExpansion.col_norm_sq M hM 1
  simp only [Fin.sum_univ_two] at c0 c1
  have hr : ‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2 - (‖M 1 0‖ ^ 2 - ‖M 1 1‖ ^ 2) = 2 * (‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2) := by
    linarith
  have e : ∑ i, (![1, -1] : Fin 2 → ℂ) i * (starRingEnd ℂ (M i 0) * M i 0 - starRingEnd ℂ (M i 1) * M i 1) =
      ((‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2 - (‖M 1 0‖ ^ 2 - ‖M 1 1‖ ^ 2) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two, Complex.conj_mul', Complex.conj_mul', Complex.conj_mul', Complex.conj_mul']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [e, hr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

lemma reframe_unit (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hNF : NoFlipA16.NoFlip L V) :
    ∀ l : Fin (L + 1 + 1), 0 < l.val → l.val < L + 1 →
      ‖PathStructure.reframe L V l 0 0‖ = 1 ∧ ‖PathStructure.reframe L V l 1 1‖ = 1 := by
  intro l a b
  have hd := NoFlipA16.W_diag L V hNF l a b
  unfold NoFlipBook.IsDiag at hd
  have c0 := PathExpansion.col_norm_sq _ (FrameLink.reframe_mem L V hV l) 0
  have c1 := PathExpansion.col_norm_sq _ (FrameLink.reframe_mem L V hV l) 1
  simp only [Fin.sum_univ_two, hd.1, hd.2, norm_zero] at c0 c1
  constructor
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by simpa using c0)
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by simpa using c1)

lemma flip_gen (p : Fin 3) (hp : p ≠ 0) :
    NoFlipBook.IsOff (PathStructure.Hm * pauli p * PathStructure.Hm) ∧
      starRingEnd ℂ ((PathStructure.Hm * pauli p * PathStructure.Hm) 0 1) =
        (PathStructure.Hm * pauli p * PathStructure.Hm) 1 0 ∧
      ‖(PathStructure.Hm * pauli p * PathStructure.Hm) 1 0‖ = 1 := by
  have hp12 : ∀ q : Fin 3, q ≠ 0 → q = 1 ∨ q = 2 := by decide
  rcases hp12 p hp with h | h <;> rw [h]
  · rw [NoFlipA16.HYH]
    exact ⟨by unfold NoFlipBook.IsOff; simp, by simp, by simp⟩
  · rw [NoFlipA16.HZH']
    exact ⟨by unfold NoFlipBook.IsOff; simp, by simp, by simp⟩

lemma col_dcoeff (j : SIdx (L + 1) 1) (hj0 : 0 < j.1.val) (hj1 : j.1.val < L + 1) (r : Fin (2 * (L + 1) + 1)) :
    gateJ (L + 1) 1 (fun i => V i.1) r j =
      realRep (L + 1) (fun ω => dcoeff ![1, -1] 0 (PathStructure.reframe L V) j.1
        (PathStructure.reframe L V j.1 * (Complex.I • (PathStructure.Hm * pauli j.2.2 * PathStructure.Hm))) ω) r := by
  obtain ⟨hl0, hl1⟩ := FrameLink2.middle_ne L j.1 hj0 hj1
  rw [NoFlipJ.gateJ_eq_dcoeff, NoFlipA16.fr_mid L j.1 hl0 hl1, NoFlipA16.frame_mid,
    ← NoFlipA16.reframe_mid L V j.1 hl0 hl1]

lemma rows_norm (c : ℤ → ℂ) (k : ℕ) (hk1 : 1 ≤ k) (r1 r2 : Fin (2 * (L + 1) + 1)) (h1 : (r1 : ℕ) = 2 * k - 1)
    (h2 : (r2 : ℕ) = 2 * k) :
    realRep (L + 1) c r1 ^ 2 + realRep (L + 1) c r2 ^ 2 = ‖c (k : ℤ)‖ ^ 2 := by
  unfold realRep
  rw [h1, h2, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * k - 1 + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Proposition A.16(iii), lower-band control.** At a no-flip point, for a flip (Pauli `Y` or `Z`, `j.2.2 ≠ 0`) at a middle gate
`l` with `2l ≠ E`, the two rows of `J` that belong to `c_{E−l}` carry `c_lo = sin β |cos α|`. -/
theorem control_lo (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hNF : NoFlipA16.NoFlip L V) (j : SIdx (L + 1) 1)
    (hj0 : 0 < j.1.val) (hj1 : j.1.val < L + 1) (hp : j.2.2 ≠ 0) (h2 : 2 * j.1.val ≠ L + 1) :
    gateJ (L + 1) 1 (fun i => V i.1) ⟨2 * (L + 1 - j.1.val) - 1, by omega⟩ j ^ 2 +
        gateJ (L + 1) 1 (fun i => V i.1) ⟨2 * (L + 1 - j.1.val), by omega⟩ j ^ 2 =
      ((2 * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ * ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖) *
        |‖PathStructure.reframe L V 0 0 0‖ ^ 2 - ‖PathStructure.reframe L V 0 1 0‖ ^ 2|) ^ 2 := by
  obtain ⟨hK, hKh, hK1⟩ := flip_gen j.2.2 hp
  rw [col_dcoeff L V j hj0 hj1, col_dcoeff L V j hj0 hj1, rows_norm L _ (L + 1 - j.1.val) (by omega)
      ⟨2 * (L + 1 - j.1.val) - 1, by omega⟩ ⟨2 * (L + 1 - j.1.val), by omega⟩ rfl rfl,
    dcoeff_lo (PathStructure.reframe L V) ![1, -1] j.1 hj0 hj1 (NoFlipA16.W_diag L V hNF) (reframe_unit L V hV hNF)
      _ hK hKh hK1 h2,
    readout_off _ (FrameLink.reframe_mem L V hV (Fin.last (L + 1)))]

/-- **Proposition A.16(iii), upper-band control.** At a no-flip point, for a flip (Pauli `Y` or `Z`) at a middle gate `l` with
`2l ≠ E`, the two rows of `J` that belong to `c_l` carry `c_hi = sin α |cos β|`. -/
theorem control_hi (hV : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hNF : NoFlipA16.NoFlip L V) (j : SIdx (L + 1) 1)
    (hj0 : 0 < j.1.val) (hj1 : j.1.val < L + 1) (hp : j.2.2 ≠ 0) (h2 : 2 * j.1.val ≠ L + 1) :
    gateJ (L + 1) 1 (fun i => V i.1) ⟨2 * j.1.val - 1, by omega⟩ j ^ 2 +
        gateJ (L + 1) 1 (fun i => V i.1) ⟨2 * j.1.val, by omega⟩ j ^ 2 =
      ((2 * ‖PathStructure.reframe L V 0 0 0‖ * ‖PathStructure.reframe L V 0 1 0‖) *
        |‖PathStructure.reframe L V (Fin.last (L + 1)) 0 0‖ ^ 2 - ‖PathStructure.reframe L V (Fin.last (L + 1)) 0 1‖ ^ 2|) ^ 2 := by
  obtain ⟨hK, hKh, hK1⟩ := flip_gen j.2.2 hp
  rw [col_dcoeff L V j hj0 hj1, col_dcoeff L V j hj0 hj1, rows_norm L _ j.1.val (by omega) ⟨2 * j.1.val - 1, by omega⟩ ⟨2 * j.1.val, by omega⟩ rfl rfl,
    dcoeff_hi (PathStructure.reframe L V) ![1, -1] j.1 hj0 hj1 (NoFlipA16.W_diag L V hNF) (reframe_unit L V hV hNF)
      _ hK hKh hK1 h2,
    readout_diag _ (FrameLink.reframe_mem L V hV (Fin.last (L + 1)))]
  ring

end circuit

end NoFlipControl

#print axioms NoFlipControl.dcoeff_lo
#print axioms NoFlipControl.dcoeff_hi
#print axioms NoFlipControl.control_lo
#print axioms NoFlipControl.control_hi
