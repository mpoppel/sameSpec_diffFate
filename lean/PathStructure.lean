module

public import Mathlib

/-!
# Path structure of the Fourier coefficients of re-uploading circuits

Companion to the analysis of NB5/NB6 (weak directions of the Jacobian). Not part of the verified supplement
`PhaseLocking.lean`; a separate file so that the supplement stays unchanged.

## Setting

A circuit on a finite basis `S` with `L` encodings is `U(x) = W_L D(x) W_{L-1} ⋯ D(x) W_0`, where the encoding is
diagonal, `D(x) = diag(e^{∓ix/2})` with sign fixed by a label `lab : S → Fin 2` (label 0: `e^{-ix/2}`, label 1:
`e^{+ix/2}`). The output is `f(x) = Σ_s z_s |⟨s|U(x)|s₀⟩|²` with a diagonal readout `z`. Every `R_X` re-uploading
circuit has this form after a change of frame (Part A, `RXm_eq`, `circRX_eq_circ`):
* serial circuit: `S = Fin 2`, `lab = id`, `z = (1, -1)`, `s₀ = 0`;
* ancilla circuit: `S = Fin 2 × Fin 2` (encoding qubit, readout qubit), `lab = Prod.fst`, `z (a, b) = z_b`,
  `s₀ = (0, 0)`; a block acting on the encoding qubit alone is `loc V = V ⊗ 1`.

A path `σ : Fin (L+2) → S` runs from the input `σ 0` through the interior points `σ 1, …, σ L` (the eigenstate chosen
at each encoding) to the output `σ (L+1)`; block `l` maps `σ l` to `σ (l+1)`. The Fourier coefficient `c_ω` is the
sum over pairs (bra path `τ`, ket path `σ`) with common input `s₀`, common output, and
`#zeros(τ) - #zeros(σ) = ω` of `z(σ_out) · conj(amp τ) · amp σ` (`coeff`; `output_fourier` shows that these are the
Fourier coefficients of `f`).

## Results

* Part A: Fourier form of the output and the change of frame from `R_X` to the diagonal encoding.
* Part B (serial circuit): the top coefficient is a product of one factor per block (`serial_top_product`), and for
  every block `l` and every frequency `ω`, `c_ω` minus the terms whose paths deviate from the top paths next to block
  `l` depends on the gate of block `l` through the same factor (`serial_flip_locality`). Hence, as functions of
  that gate, `c_ω - (touching terms)` is proportional to `c_top` (`serial_rows_proportional`, and its derivative
  form `serial_rows_proportional_deriv`): the row of `c_ω` in the Jacobian, restricted to the parameters of block `l`,
  is a multiple of the row of `c_top` plus the contribution of the touching terms only.
* Part C (ancilla circuit): the same holds for every block that acts on the encoding qubit alone
  (`ancilla_local_flip_locality`); a general block enters through a sum of up to 16 products
  (`ancilla_block_sesquilinear`), and for such a block the top coefficient is not of product form
  (`ancilla_general_block_not_rank_one`, explicit witness), whereas for the serial circuit it always is
  (`serial_top_rank_one`).

What is NOT stated here: that the touching terms are small (they are a fraction of about `2m/L` of the paths of
`c_{L-m}`, but a statement about their size needs a distribution over the gates), that the rows are therefore nearly
collinear, and anything about conditioning or convergence. Those are conjectures supported by NB5/NB6 numerics.
-/

@[expose] public section

open Matrix Finset

open scoped Kronecker

set_option autoImplicit false

noncomputable section

open Classical

namespace PathStructure

/-! ## 0. Paths, amplitudes, coefficients -/

/-- Paths through `L` encodings: position `0` is the input, `1, …, L` the interior points, `L + 1` the output. -/
abbrev Path (S : Type) (L : ℕ) := Fin (L + 2) → S

variable {S : Type} [Fintype S]

/-- Amplitude of a path: block `l` contributes its matrix element from `σ l` to `σ (l+1)`. -/
def amp {L : ℕ} (W : Fin (L + 1) → Matrix S S ℂ) (σ : Path S L) : ℂ :=
  ∏ l : Fin (L + 1), W l (σ l.succ) (σ l.castSucc)

/-- Position of the interior point `k = 0, …, L-1` (the point after encoding `k`). -/
def interior {L : ℕ} (k : Fin L) : Fin (L + 2) := k.succ.castSucc

/-- Number of interior points with label 0. -/
def zeros {L : ℕ} (lab : S → Fin 2) (σ : Path S L) : ℕ :=
  (univ.filter (fun k : Fin L => lab (σ (interior k)) = 0)).card

/-- Pairs (bra path `τ`, ket path `σ`) contributing to frequency `ω`. -/
def Adm {L : ℕ} (lab : S → Fin 2) (s0 : S) (ω : ℤ) (τ σ : Path S L) : Prop :=
  τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) ∧ ((zeros lab τ : ℤ) - zeros lab σ = ω)

/-- Contribution of a pair of paths. -/
def term {L : ℕ} (z : S → ℂ) (W : Fin (L + 1) → Matrix S S ℂ) (τ σ : Path S L) : ℂ :=
  z (σ (Fin.last (L + 1))) * starRingEnd ℂ (amp W τ) * amp W σ

/-- Fourier coefficient `c_ω` as a sum over pairs of paths. -/
def coeff {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ) (ω : ℤ) : ℂ :=
  ∑ τ : Path S L, ∑ σ : Path S L, if Adm lab s0 ω τ σ then term z W τ σ else 0

/-- A pair of paths *touches* block `l` if at an interior point next to block `l` (positions `l` and `l + 1`) the
bra path is off label 0 or the ket path is off label 1, i.e. it deviates there from the top-frequency paths. -/
def Touches {L : ℕ} (lab : S → Fin 2) (l : Fin (L + 1)) (τ σ : Path S L) : Prop :=
  ∃ k : Fin L, (interior k = l.castSucc ∨ interior k = l.succ) ∧
    (lab (τ (interior k)) ≠ 0 ∨ lab (σ (interior k)) ≠ 1)

/-- The part of `c_ω` from pairs of paths that touch block `l`. -/
def touchPart {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (l : Fin (L + 1)) (ω : ℤ) : ℂ :=
  ∑ τ : Path S L, ∑ σ : Path S L, if Adm lab s0 ω τ σ ∧ Touches lab l τ σ then term z W τ σ else 0

/-! ### Helper lemmas (paths, top-frequency pairs, block expansion) -/

lemma interior_val {L : ℕ} (k : Fin L) : (interior k).val = k.val + 1 := by
  simp [interior]

lemma interior_ne_zero {L : ℕ} (k : Fin L) : interior k ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [interior_val] at this

lemma interior_ne_last {L : ℕ} (k : Fin L) : interior k ≠ Fin.last (L + 1) := by
  intro h; have := congrArg Fin.val h; simp [interior_val] at this; omega

lemma exists_interior {L : ℕ} (p : Fin (L + 2)) (h0 : p ≠ 0) (hl : p ≠ Fin.last (L + 1)) :
    ∃ k : Fin L, interior k = p := by
  have h0' : p.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hl' : p.val ≠ L + 1 := fun h => hl (Fin.ext h)
  have := p.isLt
  refine ⟨⟨p.val - 1, by omega⟩, ?_⟩
  ext; simp [interior_val]; omega

omit [Fintype S] in
lemma zeros_le {L : ℕ} (lab : S → Fin 2) (σ : Path S L) : zeros lab σ ≤ L := by
  unfold zeros; exact (card_filter_le _ _).trans (by simp)

lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

omit [Fintype S] in
/-- At the top frequency, the bra path has label 0 and the ket path label 1 at every interior point. -/
lemma adm_top_labels {L : ℕ} {lab : S → Fin 2} {s0 : S} {τ σ : Path S L}
    (h : Adm lab s0 (L : ℤ) τ σ) (k : Fin L) :
    lab (τ (interior k)) = 0 ∧ lab (σ (interior k)) = 1 := by
  obtain ⟨-, -, -, hz⟩ := h
  have h1 := zeros_le lab τ
  have h2 := zeros_le lab σ
  have hτ : zeros lab τ = L := by omega
  have hσ : zeros lab σ = 0 := by omega
  unfold zeros at hτ hσ
  rw [card_eq_zero, filter_eq_empty_iff] at hσ
  have hτ' : (univ.filter (fun k : Fin L => lab (τ (interior k)) = 0)) = univ :=
    eq_univ_of_card _ (by simpa using hτ)
  refine ⟨?_, fin2_eq_one_of_ne_zero (hσ (mem_univ k))⟩
  have : k ∈ univ.filter (fun k : Fin L => lab (τ (interior k)) = 0) := by rw [hτ']; exact mem_univ k
  exact (mem_filter.mp this).2

omit [Fintype S] in
lemma adm_top_iff {L : ℕ} {lab : S → Fin 2} {s0 : S} {τ σ : Path S L} :
    Adm lab s0 (L : ℤ) τ σ ↔ τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) ∧
      ∀ k : Fin L, lab (τ (interior k)) = 0 ∧ lab (σ (interior k)) = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, adm_top_labels h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    have hτ : zeros lab τ = L := by
      unfold zeros
      rw [filter_true_of_mem (fun k _ => (h4 k).1)]; simp
    have hσ : zeros lab σ = 0 := by
      unfold zeros
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _ hk; rw [(h4 k).2] at hk; exact absurd hk (by decide)
    rw [hτ, hσ]; simp

omit [Fintype S] in
/-- A pair that does not touch block `l` sits on the top labels at the interior points next to block `l`. -/
lemma not_touches_apply {L : ℕ} {lab : S → Fin 2} {l : Fin (L + 1)} {τ σ : Path S L}
    (h : ¬ Touches lab l τ σ) {p : Fin (L + 2)} (hp : p = l.castSucc ∨ p = l.succ) (h0 : p ≠ 0)
    (hl : p ≠ Fin.last (L + 1)) : lab (τ p) = 0 ∧ lab (σ p) = 1 := by
  obtain ⟨k, rfl⟩ := exists_interior p h0 hl
  by_contra hc
  exact h ⟨k, hp, not_and_or.mp hc⟩

/-- The amplitude without the factor of block `l`. -/
def restAmp {L : ℕ} (W : Fin (L + 1) → Matrix S S ℂ) (l : Fin (L + 1)) (σ : Path S L) : ℂ :=
  ∏ j ∈ univ.erase l, W j (σ j.succ) (σ j.castSucc)

omit [Fintype S] in
lemma amp_update {L : ℕ} (W : Fin (L + 1) → Matrix S S ℂ) (l : Fin (L + 1)) (M : Matrix S S ℂ)
    (σ : Path S L) :
    amp (Function.update W l M) σ = M (σ l.succ) (σ l.castSucc) * restAmp W l σ := by
  unfold amp restAmp
  rw [← Finset.mul_prod_erase univ _ (mem_univ l)]
  simp only [Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Coefficient of `conj (M a' a) * M b' b` in the non-touching part of `c_ω` (block `l` replaced by `M`). -/
def blockK {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (l : Fin (L + 1)) (ω : ℤ) (a a' b b' : S) : ℂ :=
  ∑ τ : Path S L, ∑ σ : Path S L,
    if Adm lab s0 ω τ σ ∧ ¬ Touches lab l τ σ ∧ τ l.castSucc = a ∧ τ l.succ = a' ∧
        σ l.castSucc = b ∧ σ l.succ = b' then
      z (σ (Fin.last (L + 1))) * starRingEnd ℂ (restAmp W l τ) * restAmp W l σ
    else 0

lemma coeff_sub_touchPart {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (l : Fin (L + 1)) (ω : ℤ) :
    coeff lab z s0 W ω - touchPart lab z s0 W l ω =
      ∑ τ : Path S L, ∑ σ : Path S L,
        if Adm lab s0 ω τ σ ∧ ¬ Touches lab l τ σ then term z W τ σ else 0 := by
  unfold coeff touchPart
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h1 : Adm lab s0 ω τ σ <;> by_cases h2 : Touches lab l τ σ <;> simp [h1, h2]

lemma sum_comm_one_four {B C : Type} [Fintype B] [Fintype C] (h : B → C → C → C → C → ℂ) :
    ∑ b, ∑ c1, ∑ c2, ∑ c3, ∑ c4, h b c1 c2 c3 c4 = ∑ c1, ∑ c2, ∑ c3, ∑ c4, ∑ b, h b c1 c2 c3 c4 := by
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma sum_comm_two_four {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (g : A → B → C → C → C → C → ℂ) :
    ∑ a, ∑ b, ∑ c1, ∑ c2, ∑ c3, ∑ c4, g a b c1 c2 c3 c4 =
      ∑ c1, ∑ c2, ∑ c3, ∑ c4, ∑ a, ∑ b, g a b c1 c2 c3 c4 := by
  rw [← sum_comm_one_four (fun a c1 c2 c3 c4 => ∑ b, g a b c1 c2 c3 c4)]
  exact sum_congr rfl fun a _ => sum_comm_one_four (g a)

/-- **Block expansion.** The non-touching part of `c_ω` is sesquilinear in the gate of block `l`. -/
lemma block_expansion {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (l : Fin (L + 1)) (M : Matrix S S ℂ) (ω : ℤ) :
    coeff lab z s0 (Function.update W l M) ω - touchPart lab z s0 (Function.update W l M) l ω =
      ∑ a, ∑ a', ∑ b, ∑ b', starRingEnd ℂ (M a' a) * M b' b * blockK lab z s0 W l ω a a' b b' := by
  rw [coeff_sub_touchPart]
  unfold blockK
  have hpt : ∀ τ σ : Path S L,
      (if Adm lab s0 ω τ σ ∧ ¬ Touches lab l τ σ then term z (Function.update W l M) τ σ else 0) =
      ∑ a, ∑ a', ∑ b, ∑ b', starRingEnd ℂ (M a' a) * M b' b *
        (if Adm lab s0 ω τ σ ∧ ¬ Touches lab l τ σ ∧ τ l.castSucc = a ∧ τ l.succ = a' ∧
          σ l.castSucc = b ∧ σ l.succ = b' then
            z (σ (Fin.last (L + 1))) * starRingEnd ℂ (restAmp W l τ) * restAmp W l σ else 0) := by
    intro τ σ
    by_cases hc : Adm lab s0 ω τ σ ∧ ¬ Touches lab l τ σ
    · rw [if_pos hc]
      simp only [hc, not_false_eq_true, true_and, mul_ite, mul_zero]
      rw [Fintype.sum_eq_single (τ l.castSucc) (fun x hx => sum_eq_zero fun _ _ => sum_eq_zero
        fun _ _ => sum_eq_zero fun _ _ => if_neg (fun h => hx h.1.symm))]
      rw [Fintype.sum_eq_single (τ l.succ) (fun x hx => sum_eq_zero
        fun _ _ => sum_eq_zero fun _ _ => if_neg (fun h => hx h.2.1.symm))]
      rw [Fintype.sum_eq_single (σ l.castSucc) (fun x hx => sum_eq_zero
        fun _ _ => if_neg (fun h => hx h.2.2.1.symm))]
      rw [Fintype.sum_eq_single (σ l.succ) (fun x hx => if_neg (fun h => hx h.2.2.2.symm))]
      simp only [and_self, if_true]
      unfold term
      rw [amp_update, amp_update, map_mul]
      ring
    · rw [if_neg hc]
      symm
      refine sum_eq_zero fun a _ => sum_eq_zero fun a' _ => sum_eq_zero fun b _ => sum_eq_zero fun b' _ => ?_
      rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
  simp_rw [hpt, mul_sum]
  exact sum_comm_two_four _

lemma blockK_eq_zero {L : ℕ} {lab : S → Fin 2} {z : S → ℂ} {s0 : S} {W : Fin (L + 1) → Matrix S S ℂ}
    {l : Fin (L + 1)} {ω : ℤ} {a a' b b' : S}
    (h : ∀ τ σ : Path S L, Adm lab s0 ω τ σ → ¬ Touches lab l τ σ → τ l.castSucc = a → τ l.succ = a' →
      σ l.castSucc = b → σ l.succ = b' → False) :
    blockK lab z s0 W l ω a a' b b' = 0 := by
  unfold blockK
  exact sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => if_neg fun hc =>
    h τ σ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2

lemma sum4_eq_single {C : Type} [Fintype C] (g : C → C → C → C → ℂ) (a0 a0' b0 b0' : C)
    (h : ∀ a a' b b', ¬ (a = a0 ∧ a' = a0' ∧ b = b0 ∧ b' = b0') → g a a' b b' = 0) :
    ∑ a, ∑ a', ∑ b, ∑ b', g a a' b b' = g a0 a0' b0 b0' := by
  rw [Fintype.sum_eq_single a0 (fun a ha => sum_eq_zero fun a' _ => sum_eq_zero fun b _ =>
    sum_eq_zero fun b' _ => h _ _ _ _ (fun hh => ha hh.1))]
  rw [Fintype.sum_eq_single a0' (fun a' ha => sum_eq_zero fun b _ => sum_eq_zero fun b' _ =>
    h _ _ _ _ (fun hh => ha hh.2.1))]
  rw [Fintype.sum_eq_single b0 (fun b ha => sum_eq_zero fun b' _ => h _ _ _ _ (fun hh => ha hh.2.2.1))]
  rw [Fintype.sum_eq_single b0' (fun b' ha => h _ _ _ _ (fun hh => ha hh.2.2.2))]

/-- At the last block the readout factor depends only on the output index `b'`. -/
lemma blockK_last_z {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (ω : ℤ) (a a' b b' : S) :
    blockK lab z s0 W (Fin.last L) ω a a' b b' =
      z b' * blockK lab (fun _ => 1) s0 W (Fin.last L) ω a a' b b' := by
  unfold blockK
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with hc
  · rw [Fin.succ_last] at hc
    rw [hc.2.2.2.2.2]; ring
  · simp

/-- Relabel the output of a path by a permutation `e` of `S`. -/
def outMap {L : ℕ} (e : S ≃ S) : Path S L ≃ Path S L :=
  Equiv.piCongrRight (fun p : Fin (L + 2) => if p = Fin.last (L + 1) then e else Equiv.refl S)

omit [Fintype S] in
lemma outMap_ne {L : ℕ} (e : S ≃ S) (τ : Path S L) {p : Fin (L + 2)} (hp : p ≠ Fin.last (L + 1)) :
    outMap e τ p = τ p := by
  simp [outMap, Equiv.piCongrRight, hp]

omit [Fintype S] in
lemma outMap_last {L : ℕ} (e : S ≃ S) (τ : Path S L) :
    outMap e τ (Fin.last (L + 1)) = e (τ (Fin.last (L + 1))) := by
  simp [outMap, Equiv.piCongrRight]

omit [Fintype S] in
lemma zeros_outMap {L : ℕ} (lab : S → Fin 2) (e : S ≃ S) (τ : Path S L) :
    zeros lab (outMap e τ) = zeros lab τ := by
  unfold zeros
  simp only [outMap_ne e τ (interior_ne_last _)]

omit [Fintype S] in
lemma adm_outMap {L : ℕ} (lab : S → Fin 2) (s0 : S) (ω : ℤ) (e : S ≃ S) (τ σ : Path S L) :
    Adm lab s0 ω (outMap e τ) (outMap e σ) ↔ Adm lab s0 ω τ σ := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  unfold Adm
  rw [outMap_ne e τ h0, outMap_ne e σ h0, outMap_last, outMap_last, zeros_outMap, zeros_outMap,
    e.apply_eq_iff_eq]

omit [Fintype S] in
lemma touches_outMap {L : ℕ} (lab : S → Fin 2) (l : Fin (L + 1)) (e : S ≃ S) (τ σ : Path S L) :
    Touches lab l (outMap e τ) (outMap e σ) ↔ Touches lab l τ σ := by
  unfold Touches
  simp only [outMap_ne e _ (interior_ne_last _)]

omit [Fintype S] in
lemma restAmp_last_outMap {L : ℕ} (W : Fin (L + 1) → Matrix S S ℂ) (e : S ≃ S) (τ : Path S L) :
    restAmp W (Fin.last L) (outMap e τ) = restAmp W (Fin.last L) τ := by
  unfold restAmp
  refine prod_congr rfl fun j hj => ?_
  have hj' : j ≠ Fin.last L := ne_of_mem_erase hj
  have h1 : j.succ ≠ Fin.last (L + 1) := by
    intro h; apply hj'; rw [← Fin.succ_last] at h; exact Fin.succ_injective _ h
  have h2 : j.castSucc ≠ Fin.last (L + 1) := (Fin.castSucc_lt_last j).ne
  rw [outMap_ne e τ h1, outMap_ne e τ h2]

/-- At the last block (without readout) the coefficient does not depend on the common output. -/
lemma blockK_last_indep {L : ℕ} (lab : S → Fin 2) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (ω : ℤ) (a b i j : S) :
    blockK lab (fun _ => 1) s0 W (Fin.last L) ω a i b i =
      blockK lab (fun _ => 1) s0 W (Fin.last L) ω a j b j := by
  unfold blockK
  set e : Path S L ≃ Path S L := outMap (Equiv.swap i j) with he
  have hcs : (Fin.last L).castSucc ≠ Fin.last (L + 1) := (Fin.castSucc_lt_last _).ne
  refine Fintype.sum_equiv e _ _ fun τ => Fintype.sum_equiv e _ _ fun σ => ?_
  rw [restAmp_last_outMap, restAmp_last_outMap]
  refine if_congr ?_ rfl rfl
  rw [adm_outMap, touches_outMap, outMap_ne _ τ hcs, outMap_ne _ σ hcs, Fin.succ_last, outMap_last,
    outMap_last]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

lemma sum_prod_fst_single {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℂ) (x0 : α)
    (hf : ∀ a : α × β, a.1 ≠ x0 → f a = 0) : ∑ a, f a = ∑ y, f (x0, y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x0 (fun x hx => sum_eq_zero fun y _ => hf (x, y) hx)]

lemma sum4_prod_restrict {α β : Type} [Fintype α] [Fintype β] (g : α × β → α × β → α × β → α × β → ℂ)
    (x0 x0' y0 y0' : α)
    (h : ∀ a a' b b', ¬ (a.1 = x0 ∧ a'.1 = x0' ∧ b.1 = y0 ∧ b'.1 = y0') → g a a' b b' = 0) :
    ∑ a, ∑ a', ∑ b, ∑ b', g a a' b b' =
      ∑ x, ∑ x', ∑ y, ∑ y', g (x0, x) (x0', x') (y0, y) (y0', y') := by
  rw [sum_prod_fst_single _ x0 (fun a ha => sum_eq_zero fun a' _ => sum_eq_zero fun b _ =>
    sum_eq_zero fun b' _ => h _ _ _ _ (fun hh => ha hh.1))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_prod_fst_single _ x0' (fun a' ha => sum_eq_zero fun b _ =>
    sum_eq_zero fun b' _ => h _ _ _ _ (fun hh => ha hh.2.1))]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_prod_fst_single _ y0 (fun b ha => sum_eq_zero fun b' _ => h _ _ _ _ (fun hh => ha hh.2.2.1))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_prod_fst_single _ y0' (fun b' ha => h _ _ _ _ (fun hh => ha hh.2.2.2))]

lemma sum_comm_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- **Top coefficient as a sum over outputs of products of path sums.** -/
lemma coeff_top_factor {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ) :
    coeff lab z s0 W (L : ℤ) = ∑ i, z i *
      starRingEnd ℂ (∑ τ : Path S L, if τ 0 = s0 ∧ τ (Fin.last (L + 1)) = i ∧
          ∀ k, lab (τ (interior k)) = 0 then amp W τ else 0) *
      (∑ σ : Path S L, if σ 0 = s0 ∧ σ (Fin.last (L + 1)) = i ∧
          ∀ k, lab (σ (interior k)) = 1 then amp W σ else 0) := by
  have hpt : ∀ τ σ : Path S L, (if Adm lab s0 (L : ℤ) τ σ then term z W τ σ else 0) =
      ∑ i, z i * starRingEnd ℂ (if τ 0 = s0 ∧ τ (Fin.last (L + 1)) = i ∧
          ∀ k, lab (τ (interior k)) = 0 then amp W τ else 0) *
        (if σ 0 = s0 ∧ σ (Fin.last (L + 1)) = i ∧ ∀ k, lab (σ (interior k)) = 1 then amp W σ else 0) := by
    intro τ σ
    rw [Fintype.sum_eq_single (σ (Fin.last (L + 1)))]
    · by_cases h : Adm lab s0 (L : ℤ) τ σ
      · obtain ⟨h1, h2, h3, h4⟩ := adm_top_iff.mp h
        rw [if_pos h, if_pos ⟨h1, h3, fun k => (h4 k).1⟩, if_pos ⟨h2, rfl, fun k => (h4 k).2⟩]
        unfold term; ring
      · rw [if_neg h]
        by_cases hP : τ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) ∧
            ∀ k, lab (τ (interior k)) = 0
        · by_cases hQ : σ 0 = s0 ∧ σ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) ∧
              ∀ k, lab (σ (interior k)) = 1
          · exact absurd (adm_top_iff.mpr ⟨hP.1, hQ.1, hP.2.1, fun k => ⟨hP.2.2 k, hQ.2.2 k⟩⟩) h
          · rw [if_neg hQ, mul_zero]
        · rw [if_neg hP, map_zero, mul_zero, zero_mul]
    · intro i hi
      rw [if_neg (show ¬(σ 0 = s0 ∧ σ (Fin.last (L + 1)) = i ∧ ∀ k, lab (σ (interior k)) = 1) from
        fun hQ => hi hQ.2.1.symm), mul_zero]
  unfold coeff
  simp only [hpt, map_sum, mul_sum, sum_mul]
  rw [sum_comm_three]
  exact sum_congr rfl fun i _ => Finset.sum_comm

/-- Top bra path of the serial circuit: state 0 everywhere except the output `i`. -/
def topBra (L : ℕ) (i : Fin 2) : Path (Fin 2) L := fun p => if p = Fin.last (L + 1) then i else 0

/-- Top ket path of the serial circuit: input 0, state 1 at every interior point, output `i`. -/
def topKet (L : ℕ) (i : Fin 2) : Path (Fin 2) L :=
  fun p => if p = Fin.last (L + 1) then i else if p = 0 then 0 else 1

lemma bra_sum_serial {L : ℕ} (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2)
    (inst : ∀ τ : Path (Fin 2) L, Decidable (τ 0 = 0 ∧ τ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (τ (interior k)) = 0)) :
    (∑ τ : Path (Fin 2) L, @ite _ (τ 0 = 0 ∧ τ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (τ (interior k)) = 0) (inst τ) (amp W τ) 0) = amp W (topBra L i) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  rw [Fintype.sum_eq_single (topBra L i)]
  · rw [if_pos]
    refine ⟨by simp [topBra, h0], by simp [topBra], fun k => by simp [topBra, interior_ne_last k]⟩
  · intro τ hτ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hτ
    funext p
    by_cases hl : p = Fin.last (L + 1)
    · subst hl; simp [topBra, h2]
    by_cases hp0 : p = 0
    · subst hp0; simp [topBra, h1]
    obtain ⟨k, rfl⟩ := exists_interior p hp0 hl
    simpa [topBra, hl] using h3 k

lemma ket_sum_serial {L : ℕ} (W : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2)
    (inst : ∀ σ : Path (Fin 2) L, Decidable (σ 0 = 0 ∧ σ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (σ (interior k)) = 1)) :
    (∑ σ : Path (Fin 2) L, @ite _ (σ 0 = 0 ∧ σ (Fin.last (L + 1)) = i ∧
        ∀ k, (id : Fin 2 → Fin 2) (σ (interior k)) = 1) (inst σ) (amp W σ) 0) = amp W (topKet L i) := by
  have h0 : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := (Fin.last_pos).ne
  rw [Fintype.sum_eq_single (topKet L i)]
  · rw [if_pos]
    refine ⟨by simp [topKet, h0], by simp [topKet],
      fun k => by simp [topKet, interior_ne_last k, interior_ne_zero k]⟩
  · intro σ hσ
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hσ
    funext p
    by_cases hl : p = Fin.last (L + 1)
    · subst hl; simp [topKet, h2]
    by_cases hp0 : p = 0
    · subst hp0; simp [topKet, h1, h0]
    obtain ⟨k, rfl⟩ := exists_interior p hp0 hl
    simpa [topKet, hl, hp0] using h3 k

lemma sum_path_two (f : Path S 2 → ℂ) : ∑ τ, f τ = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  let e : S × S × S × S ≃ Path S 2 :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun τ => (τ 0, τ 1, τ 2, τ 3)
      left_inv := fun x => rfl
      right_inv := fun τ => by funext p; fin_cases p <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Path sum with fixed labels for two encodings. -/
lemma path_sum_two (lab : S → Fin 2) (s0 i : S) (c : Fin 2) (W : Fin 3 → Matrix S S ℂ)
    (inst : ∀ τ : Path S 2, Decidable (τ 0 = s0 ∧ τ (Fin.last 3) = i ∧ ∀ k, lab (τ (interior k)) = c)) :
    (∑ τ : Path S 2, @ite _ (τ 0 = s0 ∧ τ (Fin.last 3) = i ∧ ∀ k, lab (τ (interior k)) = c) (inst τ)
      (amp W τ) 0) =
      ∑ t1, ∑ t2, if lab t1 = c ∧ lab t2 = c then W 2 i t2 * W 1 t2 t1 * W 0 t1 s0 else 0 := by
  rw [sum_path_two]
  rw [Fintype.sum_eq_single s0 (fun a ha => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
    sum_eq_zero fun d _ => if_neg (fun h => ha (by simpa using h.1)))]
  refine sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => ?_
  rw [Fintype.sum_eq_single i (fun d hd => if_neg (fun h => hd (by simpa using h.2.1)))]
  have h1 : interior (0 : Fin 2) = 1 := rfl
  have h2 : interior (1 : Fin 2) = 2 := rfl
  by_cases hc : lab t1 = c ∧ lab t2 = c
  · rw [if_pos hc, if_pos]
    · simp [amp, Fin.prod_univ_three]; ring
    · simp [Fin.forall_fin_two, h1, h2, hc]
  · rw [if_neg hc, if_neg]
    simpa [Fin.forall_fin_two, h1, h2] using hc

lemma label_sum_restrict (c : Fin 2) (g : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ) :
    (∑ t1 : Fin 2 × Fin 2, ∑ t2 : Fin 2 × Fin 2, if t1.1 = c ∧ t2.1 = c then g t1 t2 else 0) =
      ∑ x1, ∑ x2, g (c, x1) (c, x2) := by
  rw [sum_prod_fst_single _ c (fun a ha => sum_eq_zero fun b _ => if_neg (fun h => ha h.1))]
  refine sum_congr rfl fun x1 _ => ?_
  rw [sum_prod_fst_single _ c (fun b hb => if_neg (fun h => hb h.2))]
  exact sum_congr rfl fun x2 _ => if_pos ⟨rfl, rfl⟩

/-- Top coefficient of the ancilla circuit with two encodings. -/
lemma coeff_ancilla_two_top (zz : Fin 2 × Fin 2 → ℂ) (W : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    coeff (L := 2) Prod.fst zz ((0, 0) : Fin 2 × Fin 2) W ((2 : ℕ) : ℤ) =
      ∑ i : Fin 2 × Fin 2, zz i *
        starRingEnd ℂ (∑ x1, ∑ x2, W 2 i (0, x2) * W 1 (0, x2) (0, x1) * W 0 (0, x1) (0, 0)) *
        (∑ y1, ∑ y2, W 2 i (1, y2) * W 1 (1, y2) (1, y1) * W 0 (1, y1) (0, 0)) := by
  rw [coeff_top_factor]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  · congr 2
    refine (path_sum_two Prod.fst ((0, 0) : Fin 2 × Fin 2) i 0 W _).trans ?_
    exact label_sum_restrict 0 (fun t1 t2 => W 2 i t2 * W 1 t2 t1 * W 0 t1 (0, 0))
  · refine (path_sum_two Prod.fst ((0, 0) : Fin 2 × Fin 2) i 1 W _).trans ?_
    exact label_sum_restrict 1 (fun t1 t2 => W 2 i t2 * W 1 t2 t1 * W 0 t1 (0, 0))

/-! ## A. The circuit, its Fourier form, and the change of frame -/

/-- Diagonal encoding: `e^{-ix/2}` on label 0, `e^{+ix/2}` on label 1. -/
def Dm (lab : S → Fin 2) (x : ℝ) : Matrix S S ℂ :=
  diagonal fun s => if lab s = 0 then Complex.exp (-(Complex.I * (x : ℂ) / 2)) else Complex.exp (Complex.I * (x : ℂ) / 2)

/-- `U(x) = W_L D(x) W_{L-1} ⋯ D(x) W_0`. -/
def circ (lab : S → Fin 2) : (L : ℕ) → (Fin (L + 1) → Matrix S S ℂ) → ℝ → Matrix S S ℂ
  | 0, W, _ => W 0
  | L + 1, W, x => W (Fin.last (L + 1)) * Dm lab x * circ lab L (fun i => W (Fin.castSucc i)) x

/-- Output `f(x) = Σ_s z_s |⟨s|U(x)|s₀⟩|²`. -/
def output (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (L : ℕ) (W : Fin (L + 1) → Matrix S S ℂ) (x : ℝ) : ℂ :=
  ∑ s, z s * starRingEnd ℂ (circ lab L W x s s0) * circ lab L W x s s0

/-! ### Helper lemmas for the path expansion of the circuit -/

lemma sum_path_succ {L : ℕ} (f : Path S (L + 1) → ℂ) :
    ∑ σ, f σ = ∑ a, ∑ σ' : Path S L, f (Fin.snoc σ' a) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ => S) _ _ (fun p => rfl)).symm

/-- Diagonal entry of the encoding `Dm lab x` at `s`. -/
def dval (lab : S → Fin 2) (x : ℝ) (s : S) : ℂ :=
  if lab s = 0 then Complex.exp (-(Complex.I * (x : ℂ) / 2)) else Complex.exp (Complex.I * (x : ℂ) / 2)

/-- Phase of a path: the product of the encoding entries at its interior points. -/
def phase (lab : S → Fin 2) (x : ℝ) {L : ℕ} (σ : Path S L) : ℂ :=
  ∏ k : Fin L, dval lab x (σ (PathStructure.interior k))

omit [Fintype S] in
lemma snoc_zero {L : ℕ} (σ' : Path S L) (a : S) : (Fin.snoc σ' a : Path S (L + 1)) 0 = σ' 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

omit [Fintype S] in
lemma snoc_last {L : ℕ} (σ' : Path S L) (a : S) :
    (Fin.snoc σ' a : Path S (L + 1)) (Fin.last (L + 1 + 1)) = a := Fin.snoc_last _ _

omit [Fintype S] in
lemma phase_snoc (lab : S → Fin 2) (x : ℝ) {L : ℕ} (σ' : Path S L) (a : S) :
    phase lab x (Fin.snoc σ' a : Path S (L + 1)) = phase lab x σ' * dval lab x (σ' (Fin.last (L + 1))) := by
  unfold phase
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ k : Fin L, (PathStructure.interior (Fin.castSucc k) : Fin (L + 1 + 2)) = Fin.castSucc (PathStructure.interior k) := by
    intro k; ext; simp [PathStructure.interior]
  have h2 : (PathStructure.interior (Fin.last L) : Fin (L + 1 + 2)) = Fin.castSucc (Fin.last (L + 1)) := by
    ext; simp [PathStructure.interior]
  simp only [h1, h2, Fin.snoc_castSucc]

omit [Fintype S] in
lemma amp_snoc {L : ℕ} (W : Fin (L + 1 + 1) → Matrix S S ℂ) (σ' : Path S L) (a : S) :
    amp W (Fin.snoc σ' a : Path S (L + 1)) =
      amp (fun i => W (Fin.castSucc i)) σ' * W (Fin.last (L + 1)) a (σ' (Fin.last (L + 1))) := by
  unfold amp
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma circ_path (lab : S → Fin 2) (x : ℝ) : ∀ (L : ℕ) (W : Fin (L + 1) → Matrix S S ℂ) (s s0 : S),
    circ lab L W x s s0 =
      ∑ σ : Path S L, if σ 0 = s0 ∧ σ (Fin.last (L + 1)) = s then phase lab x σ * amp W σ else 0
  | 0, W, s, s0 => by
    rw [Fintype.sum_eq_single (![s0, s] : Path S 0)]
    · rw [if_pos (by simp)]
      simp [circ, phase, amp]
    · intro σ hσ
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hσ
      funext p
      fin_cases p
      · simpa using h1
      · simpa using h2
  | L + 1, W, s, s0 => by
    have hR : (∑ σ : Path S (L + 1), if σ 0 = s0 ∧ σ (Fin.last (L + 1 + 1)) = s then
        phase lab x σ * amp W σ else 0) =
        ∑ σ' : Path S L, if σ' 0 = s0 then phase lab x σ' * dval lab x (σ' (Fin.last (L + 1))) *
          (amp (fun i => W (Fin.castSucc i)) σ' * W (Fin.last (L + 1)) s (σ' (Fin.last (L + 1)))) else 0 := by
      rw [sum_path_succ, Fintype.sum_eq_single s]
      · refine sum_congr rfl fun σ' _ => ?_
        rw [snoc_zero, snoc_last, phase_snoc, amp_snoc]
        simp only [and_true]
      · intro a ha
        exact sum_eq_zero fun σ' _ => if_neg (fun hh => ha (by rw [← hh.2, snoc_last]))
    rw [hR, circ, Matrix.mul_apply]
    have hD : Dm lab x = diagonal (dval lab x) := rfl
    simp only [hD, Matrix.mul_diagonal, circ_path lab x L, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ' _ => ?_
    rw [Fintype.sum_eq_single (σ' (Fin.last (L + 1)))]
    · by_cases h : σ' 0 = s0
      · rw [if_pos ⟨h, rfl⟩, if_pos h]; ring
      · rw [if_neg (fun hh => h hh.1), if_neg h, mul_zero]
    · intro t ht
      rw [if_neg (fun hh => ht hh.2.symm), mul_zero]

omit [Fintype S] in
lemma phase_eq (lab : S → Fin 2) (x : ℝ) {L : ℕ} (σ : Path S L) :
    phase lab x σ = Complex.exp ((L : ℂ) * (Complex.I * x / 2) - (zeros lab σ : ℂ) * (Complex.I * x)) := by
  have hd : ∀ s, dval lab x s = Complex.exp (Complex.I * x / 2 - if lab s = 0 then Complex.I * x else 0) := by
    intro s; unfold dval; split_ifs <;> congr 1 <;> ring
  unfold phase zeros
  simp only [hd]
  rw [← Complex.exp_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite, sum_const_zero,
    add_zero, sum_const]
  simp only [nsmul_eq_mul]

omit [Fintype S] in
lemma conj_phase_mul (lab : S → Fin 2) (x : ℝ) {L : ℕ} (τ σ : Path S L) :
    starRingEnd ℂ (phase lab x τ) * phase lab x σ =
      Complex.exp (Complex.I * (((zeros lab τ : ℤ) - zeros lab σ : ℤ) : ℂ) * (x : ℂ)) := by
  rw [phase_eq, phase_eq, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_mul, map_natCast, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
  push_cast
  ring

/-- The path sums `coeff` are the Fourier coefficients of the output.
-- PROVIDED SOLUTION
First prove the path expansion `circ lab L W x s s0 = Σ_{σ : σ 0 = s0, σ (L+1) = s} e^{-ix(zeros σ - L/2)} amp W σ`
by induction on `L` (a path of length `L+1` is a path of length `L` extended by `Fin.snoc`-style at the output; the new
interior point is the old output; `D` contributes `e^{-ix/2}` for label 0 and `e^{+ix/2}` for label 1, i.e.
`e^{-ix(1/2 - [lab = 1])}`). Then `conj(ψ_s) ψ_s` is a double sum over `τ, σ` with phase `e^{ix(zeros τ - zeros σ)}`
(the `L/2` cancels); group by `ω = zeros τ - zeros σ ∈ [-L, L]`. -/
theorem output_fourier (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (L : ℕ) (W : Fin (L + 1) → Matrix S S ℂ) (x : ℝ) :
    output lab z s0 L W x =
      ∑ ω ∈ Icc (-(L : ℤ)) L, coeff lab z s0 W ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
  set E : Path S L → Path S L → ℂ := fun τ σ =>
    Complex.exp (Complex.I * (((zeros lab τ : ℤ) - zeros lab σ : ℤ) : ℂ) * (x : ℂ)) with hE
  have hL : ∀ τ σ : Path S L,
      (∑ s, z s * starRingEnd ℂ (if τ 0 = s0 ∧ τ (Fin.last (L + 1)) = s then phase lab x τ * amp W τ else 0) *
        (if σ 0 = s0 ∧ σ (Fin.last (L + 1)) = s then phase lab x σ * amp W σ else 0)) =
      if τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) then term z W τ σ * E τ σ
        else 0 := by
    intro τ σ
    rw [Fintype.sum_eq_single (σ (Fin.last (L + 1)))]
    · by_cases h : τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1))
      · rw [if_pos ⟨h.1, h.2.2⟩, if_pos ⟨h.2.1, rfl⟩, if_pos h, hE]
        simp only
        rw [← conj_phase_mul]
        unfold term
        rw [map_mul]
        ring
      · rw [if_neg h]
        by_cases h1 : τ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1))
        · rw [if_neg (show ¬(σ 0 = s0 ∧ σ (Fin.last (L + 1)) = σ (Fin.last (L + 1))) from
            fun h2 => h ⟨h1.1, h2.1, h1.2⟩), mul_zero]
        · rw [if_neg h1, map_zero, mul_zero, zero_mul]
    · intro s hs
      rw [if_neg (show ¬(σ 0 = s0 ∧ σ (Fin.last (L + 1)) = s) from fun h => hs h.2.symm), mul_zero]
  have hR : ∀ τ σ : Path S L,
      (∑ ω ∈ Icc (-(L : ℤ)) L, (if Adm lab s0 ω τ σ then term z W τ σ else 0) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      if τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1)) then term z W τ σ * E τ σ
        else 0 := by
    intro τ σ
    have hmem : ((zeros lab τ : ℤ) - zeros lab σ) ∈ Icc (-(L : ℤ)) L := by
      have h1 := zeros_le lab τ
      have h2 := zeros_le lab σ
      rw [mem_Icc]; constructor <;> omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · by_cases h : τ 0 = s0 ∧ σ 0 = s0 ∧ τ (Fin.last (L + 1)) = σ (Fin.last (L + 1))
      · rw [if_pos ⟨h.1, h.2.1, h.2.2, rfl⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩), if_neg h, zero_mul]
    · intro ω _ hω
      rw [if_neg (fun h' => hω h'.2.2.2.symm), zero_mul]
  unfold output coeff
  simp only [circ_path, map_sum, mul_sum, sum_mul]
  conv_lhs => rw [Finset.sum_comm]; enter [2, σ]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, τ]; rw [Finset.sum_comm]
  simp only [hL, hR]
  exact Finset.sum_comm

/-- `R_X(x)` as in `PhaseLocking.lean`. -/
def RXm (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (x / 2), -Complex.I * Complex.sin (x / 2);
     -Complex.I * Complex.sin (x / 2), Complex.cos (x / 2)]

/-- Hadamard. -/
def Hm : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- `R_X(x) = H D(x) H` with the serial labels.
-- PROVIDED SOLUTION
Entrywise: `(H D H)_{00} = (e^{-ix/2} + e^{ix/2})/2 = cos(x/2)`, `(H D H)_{01} = (e^{-ix/2} - e^{ix/2})/2 =
-i sin(x/2)`; use `Complex.cos`, `Complex.sin` in terms of `Complex.exp` and `Real.sqrt 2 * Real.sqrt 2 = 2`. -/
theorem RXm_eq (x : ℝ) : RXm x = Hm * Dm (S := Fin 2) id x * Hm := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e1 : Complex.exp (-(Complex.I * (x : ℂ) / 2)) = Complex.exp (-((x : ℂ) / 2) * Complex.I) := by
    ring_nf
  have e2 : Complex.exp (Complex.I * (x : ℂ) / 2) = Complex.exp (((x : ℂ) / 2) * Complex.I) := by
    ring_nf
  set A := Complex.exp (((x : ℂ) / 2) * Complex.I)
  set B := Complex.exp (-(((x : ℂ) / 2) * Complex.I))
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [RXm, Hm, Dm, Complex.cos, Complex.sin, e1, e2, A]
  · linear_combination (-(A + B)) * hs
  · linear_combination (A - B) * hs + (-(B - A) / 2) * Complex.I_sq
  · linear_combination (A - B) * hs + (-(B - A) / 2) * Complex.I_sq
  · linear_combination (-(A + B)) * hs

/-- Serial circuit with `R_X` encodings, as `serialState` in `PhaseLocking.lean` (as a matrix). -/
def circRX : (L : ℕ) → (Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, V, _ => V 0
  | L + 1, V, x => V (Fin.last (L + 1)) * RXm x * circRX L (fun i => V (Fin.castSucc i)) x

/-- Change of frame: last block `V H`, first block `H V`, the others `H V H`. Unitary gates stay unitary, the input
`e₀` and the readout `Z` are unchanged. -/
def reframe (L : ℕ) (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun l => if l = Fin.last (L + 1) then V l * Hm else if l = 0 then Hm * V l else Hm * V l * Hm

/-- First-block-aware change of frame used in the induction for `circRX_eq_circ`: first block `H V`, the others
`H V H`. -/
def frameIn {L : ℕ} (V : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ) : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun l => if l = 0 then Hm * V l else Hm * V l * Hm

lemma Hm_circRX (x : ℝ) : ∀ (L : ℕ) (V : Fin (L + 1) → Matrix (Fin 2) (Fin 2) ℂ),
    Hm * circRX L V x = circ (S := Fin 2) id L (frameIn V) x
  | 0, V => by simp [circRX, circ, frameIn]
  | L + 1, V => by
    have ih := Hm_circRX x L (fun i => V (Fin.castSucc i))
    have hfun : (fun i : Fin (L + 1) => frameIn V (Fin.castSucc i)) =
        frameIn (fun i => V (Fin.castSucc i)) := by
      funext i
      simp only [frameIn, Fin.castSucc_eq_zero_iff]
    rw [circRX, circ, hfun, ← ih, RXm_eq]
    have hl : (Fin.last (L + 1)) ≠ 0 := Fin.last_pos.ne'
    simp only [frameIn, if_neg hl]
    simp only [Matrix.mul_assoc]

/-- The `R_X` circuit equals the diagonal-encoding circuit with reframed gates (at least one encoding).
-- PROVIDED SOLUTION
`Hm * Hm = 1`. Prove by induction on `L` the auxiliary statement `Hm * circRX L V x = circ id L V' x` where `V'` has
first block `Hm * V 0` and every other block `Hm * V l * Hm` (for `L = 0`: `Hm * V 0`); then
`circRX (L+1) V x = V_{L+1} * Hm * Dm x * (Hm * circRX L _ x)` by `RXm_eq`. -/
theorem circRX_eq_circ (L : ℕ) (V : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    circRX (L + 1) V x = circ (S := Fin 2) id (L + 1) (reframe L V) x := by
  have hfun : (fun i : Fin (L + 1) => reframe L V (Fin.castSucc i)) =
      frameIn (fun i => V (Fin.castSucc i)) := by
    funext i
    simp only [reframe, frameIn, Fin.castSucc_eq_zero_iff, if_neg (Fin.castSucc_lt_last i).ne]
  rw [circRX, circ, hfun, ← Hm_circRX, RXm_eq]
  simp only [reframe, if_true, Matrix.mul_assoc]

/-- Top-frequency pairs never touch any block: they have bra label 0 and ket label 1 at every interior point.
-- PROVIDED SOLUTION
`zeros` lies in `[0, L]`, so `zeros τ - zeros σ = L` forces `zeros τ = L` and `zeros σ = 0`, i.e. every interior
label of `τ` is 0 and every interior label of `σ` is `≠ 0`, hence `= 1` in `Fin 2`. So `Touches` is false and every
summand of `touchPart` is 0. -/
theorem touch_top_zero {L : ℕ} (lab : S → Fin 2) (z : S → ℂ) (s0 : S) (W : Fin (L + 1) → Matrix S S ℂ)
    (l : Fin (L + 1)) : touchPart lab z s0 W l (L : ℤ) = 0 := by
  unfold touchPart
  refine sum_eq_zero fun τ _ => sum_eq_zero fun σ _ => if_neg ?_
  rintro ⟨hA, k, -, hk⟩
  have := adm_top_labels hA k
  tauto

/-! ## B. Serial circuit -/

/-- The factor of block `l` in the top coefficient of the serial circuit with `n` encodings (blocks `0, …, n`). -/
def phiS (n : ℕ) (z : Fin 2 → ℂ) (l : Fin (n + 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  if l = Fin.last n then ∑ i, z i * starRingEnd ℂ (M i 0) * M i 1
  else if l = 0 then starRingEnd ℂ (M 0 0) * M 1 0
  else starRingEnd ℂ (M 0 0) * M 1 1

/-- **Top coefficient of the serial circuit is a product of one factor per block.**
-- PROVIDED SOLUTION
With `lab = id` on `Fin 2`, an admissible pair for `ω = L + 1` has `τ` equal to 0 and `σ` equal to 1 at every
interior point (see `touch_top_zero`), input 0 and a common output `i`. So the double sum runs over `i : Fin 2` only:
`c = Σ_i z_i conj(Π_l W_l(τ_{l+1}, τ_l)) Π_l W_l(σ_{l+1}, σ_l)` with `τ = (0, 0, …, 0, i)`, `σ = (0, 1, …, 1, i)`.
Block 0 gives `conj(W_0 0 0) * W_0 1 0`, a middle block `conj(W_l 0 0) * W_l 1 1`, the last block together with
`z_i` and the sum over `i` gives `Σ_i z_i conj(W_last i 0) W_last i 1`. Rearrange with `Finset.prod_mul_distrib`
and `map_prod`. -/
theorem serial_top_product (L : ℕ) (z : Fin 2 → ℂ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ) = ∏ l, phiS (L + 1) z l (W l) := by
  rw [coeff_top_factor]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (?_ : ∑ i : Fin 2, z i * starRingEnd ℂ (amp W (topBra (L + 1) i)) * amp W (topKet (L + 1) i) = _)
  · congr 1
    · congr 2
      exact bra_sum_serial W i _
    · exact ket_sum_serial W i _
  have hA : ∀ l : Fin (L + 1), (l.castSucc.succ : Fin (L + 1 + 2)) ≠ Fin.last (L + 1 + 1) := by
    intro l h; have := congrArg Fin.val h; simp at this; omega
  have hB : ∀ l : Fin (L + 1), (l.castSucc.castSucc : Fin (L + 1 + 2)) ≠ Fin.last (L + 1 + 1) := by
    intro l h; have := congrArg Fin.val h; simp at this; omega
  have hC : ∀ l : Fin (L + 1), (l.castSucc.succ : Fin (L + 1 + 2)) ≠ 0 := fun l => Fin.succ_ne_zero _
  have hD : ∀ l : Fin (L + 1), ((l.castSucc.castSucc : Fin (L + 1 + 2)) = 0 ↔ l = 0) := by
    intro l; constructor
    · intro h; have := congrArg Fin.val h; ext; simpa using this
    · rintro rfl; rfl
  have hE : ((Fin.last (L + 1)).castSucc : Fin (L + 1 + 2)) ≠ Fin.last (L + 1 + 1) :=
    (Fin.castSucc_lt_last _).ne
  have hE0 : ((Fin.last (L + 1)).castSucc : Fin (L + 1 + 2)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have bra : ∀ i, amp W (topBra (L + 1) i) =
      (∏ l : Fin (L + 1), W l.castSucc 0 0) * W (Fin.last (L + 1)) i 0 := by
    intro i
    unfold amp
    rw [Fin.prod_univ_castSucc]
    simp only [topBra, if_neg (hA _), if_neg (hB _), Fin.succ_last, if_neg hE, if_true]
  have ket : ∀ i, amp W (topKet (L + 1) i) =
      (∏ l : Fin (L + 1), W l.castSucc 1 (if l = 0 then 0 else 1)) * W (Fin.last (L + 1)) i 1 := by
    intro i
    unfold amp
    rw [Fin.prod_univ_castSucc]
    simp only [topKet, if_neg (hA _), if_neg (hB _), if_neg (hC _), hD, Fin.succ_last, if_true,
      if_neg hE, if_neg hE0]
  have phis : ∏ l, phiS (L + 1) z l (W l) =
      (∏ l : Fin (L + 1), starRingEnd ℂ (W l.castSucc 0 0) * W l.castSucc 1 (if l = 0 then 0 else 1)) *
        ∑ i, z i * starRingEnd ℂ (W (Fin.last (L + 1)) i 0) * W (Fin.last (L + 1)) i 1 := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine prod_congr rfl fun l _ => ?_
      unfold phiS
      rw [if_neg (Fin.castSucc_lt_last l).ne]
      by_cases hl : l = 0
      · subst hl; simp
      · have : (l.castSucc : Fin (L + 2)) ≠ 0 := by
          intro h; apply hl; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
        rw [if_neg this, if_neg hl]
    · unfold phiS; rw [if_pos rfl]
  rw [phis, prod_mul_distrib, ← map_prod, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [bra, ket, map_mul]
  ring

/-- **Flip locality (serial).** For every block `l` and frequency `ω`, the part of `c_ω` from pairs that do not touch
block `l` depends on the gate of block `l` only through the factor `phiS l`.
-- PROVIDED SOLUTION
For a pair that does not touch `l`, the bra path is on 0 and the ket path on 1 at the interior points next to block
`l`; with `lab = id` on `Fin 2` this fixes the states there. Hence the block-`l` part of `term` is
`conj(M 0 0) * M 1 1` (middle block), `conj(M 0 0) * M 1 0` (block 0, input 0), or, for the last block,
`z_i conj(M i 0) M i 1` with `i` the common output, which appears in no other block (sum over `i` separately:
reindex pairs by (interior part, output)). The rest of `term` does not involve block `l`
(`Function.update_of_ne`). Admissibility and touching do not depend on `W`. Take `K` = the sum of the rests. -/
theorem serial_flip_locality (L : ℕ) (z : Fin 2 → ℂ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (l : Fin (L + 1 + 1)) (ω : ℤ) :
    ∃ K : ℂ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) ω
        - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) l ω
        = phiS (L + 1) z l M * K := by
  by_cases hlast : l = Fin.last (L + 1)
  · subst hlast
    refine ⟨blockK id (fun _ => 1) 0 W (Fin.last (L + 1)) ω 0 0 1 0, fun M => ?_⟩
    rw [block_expansion]
    have hcs0 : (Fin.last (L + 1)).castSucc ≠ (0 : Fin (L + 1 + 2)) := by
      rw [Ne, Fin.ext_iff]; simp
    have hcsl : (Fin.last (L + 1)).castSucc ≠ Fin.last (L + 1 + 1) := (Fin.castSucc_lt_last _).ne
    have hv : ∀ a a' b b', ¬ (a = 0 ∧ b = 1 ∧ b' = a') →
        blockK id z 0 W (Fin.last (L + 1)) ω a a' b b' = 0 := by
      intro a a' b b' hn
      apply blockK_eq_zero
      intro τ σ hA hT h1 h2 h3 h4
      apply hn
      have hp := not_touches_apply hT (Or.inl rfl) hcs0 hcsl
      have hout := hA.2.2.1
      rw [Fin.succ_last] at h2 h4
      refine ⟨by simpa [h1] using hp.1, by simpa [h3] using hp.2, ?_⟩
      rw [← h2, ← h4, hout]
    rw [Fintype.sum_eq_single 0 (fun a ha => sum_eq_zero fun a' _ => sum_eq_zero fun b _ =>
      sum_eq_zero fun b' _ => by rw [hv a a' b b' (fun h => ha h.1), mul_zero])]
    have hs : ∀ a' : Fin 2, ∑ b, ∑ b', starRingEnd ℂ (M a' 0) * M b' b *
        blockK id z 0 W (Fin.last (L + 1)) ω 0 a' b b' =
        z a' * starRingEnd ℂ (M a' 0) * M a' 1 * blockK id (fun _ => 1) 0 W (Fin.last (L + 1)) ω 0 0 1 0 := by
      intro a'
      rw [Fintype.sum_eq_single 1 (fun b hb => sum_eq_zero fun b' _ => by
        rw [hv 0 a' b b' (fun h => hb h.2.1), mul_zero])]
      rw [Fintype.sum_eq_single a' (fun b' hb => by rw [hv 0 a' 1 b' (fun h => hb h.2.2), mul_zero])]
      rw [blockK_last_z, blockK_last_indep (j := 0)]
      ring
    rw [sum_congr rfl fun a' _ => hs a']
    unfold phiS
    rw [if_pos rfl, sum_mul]
  · by_cases hzero : l = 0
    · subst hzero
      refine ⟨blockK id z 0 W 0 ω 0 0 0 1, fun M => ?_⟩
      rw [block_expansion]
      have hs0 : (0 : Fin (L + 1 + 1)).succ ≠ (0 : Fin (L + 1 + 2)) := Fin.succ_ne_zero _
      have hsl : (0 : Fin (L + 1 + 1)).succ ≠ Fin.last (L + 1 + 1) := by
        rw [Ne, Fin.ext_iff]; simp
      rw [sum4_eq_single _ 0 0 0 1]
      · unfold phiS; rw [if_neg hlast, if_pos rfl]
      intro a a' b b' hn
      rw [blockK_eq_zero, mul_zero]
      intro τ σ hA hT h1 h2 h3 h4
      apply hn
      have hp := not_touches_apply hT (Or.inr rfl) hs0 hsl
      rw [Fin.castSucc_zero] at h1 h3
      exact ⟨by rw [← h1, hA.1], by rw [← h2]; exact hp.1, by rw [← h3, hA.2.1], by rw [← h4]; exact hp.2⟩
    · refine ⟨blockK id z 0 W l ω 0 0 1 1, fun M => ?_⟩
      rw [block_expansion]
      have hcs0 : l.castSucc ≠ (0 : Fin (L + 1 + 2)) := by
        intro h; apply hzero; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
      have hcsl : l.castSucc ≠ Fin.last (L + 1 + 1) := (Fin.castSucc_lt_last _).ne
      have hs0 : l.succ ≠ (0 : Fin (L + 1 + 2)) := Fin.succ_ne_zero _
      have hsl : l.succ ≠ Fin.last (L + 1 + 1) := by
        rw [← Fin.succ_last]; exact fun h => hlast (Fin.succ_injective _ h)
      rw [sum4_eq_single _ 0 0 1 1]
      · unfold phiS; rw [if_neg hlast, if_neg hzero]
      intro a a' b b' hn
      rw [blockK_eq_zero, mul_zero]
      intro τ σ hA hT h1 h2 h3 h4
      apply hn
      have hp := not_touches_apply hT (Or.inl rfl) hcs0 hcsl
      have hq := not_touches_apply hT (Or.inr rfl) hs0 hsl
      exact ⟨by rw [← h1]; exact hp.1, by rw [← h2]; exact hq.1, by rw [← h3]; exact hp.2,
        by rw [← h4]; exact hq.2⟩

/-- **Proportional rows up to the touching terms (serial).** As functions of the gate of block `l`, the non-touching
part of `c_ω` is a fixed multiple of `c_top`.
-- PROVIDED SOLUTION
Apply `serial_flip_locality` at `ω` (constant `K`) and at the top frequency (constant `K₀`; the touching part is 0 by
`touch_top_zero`). At `M = W l` (`Function.update_eq_self`) `c_top W = phiS (W l) * K₀ ≠ 0`, so `K₀ ≠ 0` and the
multiple is `K / K₀ = (c_ω W - touch W) / c_top W`. -/
theorem serial_rows_proportional (L : ℕ) (z : Fin 2 → ℂ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (l : Fin (L + 1 + 1)) (ω : ℤ)
    (h : coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ) ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) ω
        - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) l ω
      = ((coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ω - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 W l ω)
          / coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ))
        * coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) ((L + 1 : ℕ) : ℤ) := by
  obtain ⟨K, hK⟩ := serial_flip_locality L z W l ω
  obtain ⟨K₀, hK₀⟩ := serial_flip_locality L z W l ((L + 1 : ℕ) : ℤ)
  have htop : ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
      coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M') ((L + 1 : ℕ) : ℤ) =
        phiS (L + 1) z l M' * K₀ := by
    intro M'
    have := hK₀ M'
    rwa [touch_top_zero, sub_zero] at this
  have hW := htop (W l)
  have hW' := hK (W l)
  rw [Function.update_eq_self] at hW hW'
  rw [hK M, htop M, hW', hW]
  rw [hW] at h
  field_simp
  rw [eq_div_iff h]
  ring

/-- Derivative form: along any differentiable family of gates in block `l`, the derivative of the non-touching part
of `c_ω` is the same multiple of the derivative of `c_top` (one row of the Jacobian, restricted to block `l`, is a
multiple of another plus the touching terms).
-- PROVIDED SOLUTION
By `serial_rows_proportional` the two functions of `t` differ by a constant factor; `HasDerivAt.const_mul`. -/
theorem serial_rows_proportional_deriv (L : ℕ) (z : Fin 2 → ℂ) (W : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (l : Fin (L + 1 + 1)) (ω : ℤ)
    (h : coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ) ≠ 0)
    (Mt : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ) (d : ℂ)
    (hd : HasDerivAt (fun t => coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t))
      ((L + 1 : ℕ) : ℤ)) d t₀) :
    HasDerivAt (fun t => coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t)) ω
        - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t)) l ω)
      (((coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ω - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 W l ω)
          / coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ)) * d) t₀ := by
  have hfun : (fun t => coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t)) ω
        - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t)) l ω) =
      fun t => ((coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ω
          - touchPart (L := L + 1) (id : Fin 2 → Fin 2) z 0 W l ω)
          / coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 W ((L + 1 : ℕ) : ℤ))
        * coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l (Mt t)) ((L + 1 : ℕ) : ℤ) := by
    funext t
    exact serial_rows_proportional L z W l ω h (Mt t)
  rw [hfun]
  exact hd.const_mul _

/-- **Rank one (serial).** Across backgrounds, the top coefficient as a function of the gate of one block has rank
one: the cross-ratio below vanishes.
-- PROVIDED SOLUTION
`serial_top_product`: both sides equal `phiS l M * phiS l M' * Π_{j ≠ l} phiS j (W j) * Π_{j ≠ l} phiS j (W' j)`
(`Finset.prod_update_of_mem` or `Finset.mul_prod_erase`). -/
theorem serial_top_rank_one (L : ℕ) (z : Fin 2 → ℂ) (l : Fin (L + 1 + 1))
    (W W' : Fin (L + 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M) ((L + 1 : ℕ) : ℤ)
        * coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W' l M') ((L + 1 : ℕ) : ℤ)
      = coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W l M') ((L + 1 : ℕ) : ℤ)
        * coeff (L := L + 1) (id : Fin 2 → Fin 2) z 0 (Function.update W' l M) ((L + 1 : ℕ) : ℤ) := by
  obtain ⟨K, hK⟩ := serial_flip_locality L z W l ((L + 1 : ℕ) : ℤ)
  obtain ⟨K', hK'⟩ := serial_flip_locality L z W' l ((L + 1 : ℕ) : ℤ)
  have e1 := hK M
  have e2 := hK M'
  have e3 := hK' M
  have e4 := hK' M'
  rw [touch_top_zero, sub_zero] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  ring

/-! ## C. Ancilla circuit -/

/-- Readout on the second qubit. -/
def zA (z : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun s => z s.2

/-- A gate on the encoding qubit alone: `V ⊗ 1`. -/
def loc (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := V ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Helper: the statement of `ancilla_block_sesquilinear`, proved before `ancilla_local_flip_locality`. -/
lemma ancilla_block_sesquilinear_aux (L : ℕ) (z : Fin 2 → ℂ)
    (W : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (l : Fin (L + 1 + 1))
    (hl0 : l ≠ 0) (hlL : l ≠ Fin.last (L + 1)) (ω : ℤ) :
    ∃ K : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      coeff (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l M) ω
        - touchPart (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l M) l ω
        = ∑ b, ∑ b', ∑ c, ∑ c', starRingEnd ℂ (M (0, b') (0, b)) * M (1, c') (1, c) * K b b' c c' := by
  refine ⟨fun b b' c c' => blockK Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) W l ω (0, b) (0, b') (1, c) (1, c'),
    fun M => ?_⟩
  rw [block_expansion]
  have hcs0 : l.castSucc ≠ (0 : Fin (L + 1 + 2)) := by
    intro h; apply hl0; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
  have hcsl : l.castSucc ≠ Fin.last (L + 1 + 1) := (Fin.castSucc_lt_last _).ne
  have hs0 : l.succ ≠ (0 : Fin (L + 1 + 2)) := Fin.succ_ne_zero _
  have hsl : l.succ ≠ Fin.last (L + 1 + 1) := by
    rw [← Fin.succ_last]; exact fun h => hlL (Fin.succ_injective _ h)
  rw [sum4_prod_restrict _ 0 0 1 1]
  intro a a' b b' hn
  rw [blockK_eq_zero, mul_zero]
  intro τ σ hA hT h1 h2 h3 h4
  apply hn
  have hp := not_touches_apply hT (Or.inl rfl) hcs0 hcsl
  have hq := not_touches_apply hT (Or.inr rfl) hs0 hsl
  exact ⟨by rw [← h1]; exact hp.1, by rw [← h2]; exact hq.1, by rw [← h3]; exact hp.2,
    by rw [← h4]; exact hq.2⟩

/-- **Flip locality for local blocks (ancilla).** A middle block acting on the encoding qubit alone enters the
non-touching part of every `c_ω` through the serial factor `conj(V 0 0) * V 1 1`, whatever the other blocks are.
-- PROVIDED SOLUTION
For a non-touching pair the bra path is at `(0, b)`, `(0, b')` and the ket path at `(1, c)`, `(1, c')` on the two sides
of block `l`. `loc V (a', b') (a, b) = V a' a * [b' = b]`, so the block-`l` part of `term` is
`conj(V 0 0) * V 1 1 * [b' = b] * [c' = c]`; the indicator and everything else do not depend on `V`. -/
theorem ancilla_local_flip_locality (L : ℕ) (z : Fin 2 → ℂ)
    (W : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (l : Fin (L + 1 + 1))
    (hl0 : l ≠ 0) (hlL : l ≠ Fin.last (L + 1)) (ω : ℤ) :
    ∃ K : ℂ, ∀ V : Matrix (Fin 2) (Fin 2) ℂ,
      coeff (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l (loc V)) ω
        - touchPart (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l (loc V)) l ω
        = (starRingEnd ℂ (V 0 0) * V 1 1) * K := by
  obtain ⟨K, hK⟩ := ancilla_block_sesquilinear_aux L z W l hl0 hlL ω
  refine ⟨∑ b, ∑ c, K b b c c, fun V => ?_⟩
  rw [hK]
  simp only [loc, kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two, map_mul]
  simp
  ring

/-- **A general block (ancilla).** A middle block enters the non-touching part of `c_ω` through a sum of up to 16
products of an entry of its label-0 block and an entry of its label-1 block.
-- PROVIDED SOLUTION
As for `ancilla_local_flip_locality`, without the indicator: the block-`l` part of `term` is
`conj(M (0, b') (0, b)) * M (1, c') (1, c)` with `b, b', c, c'` the second-qubit indices of the paths next to the
block; group the sum by `(b, b', c, c')`. -/
theorem ancilla_block_sesquilinear (L : ℕ) (z : Fin 2 → ℂ)
    (W : Fin (L + 1 + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (l : Fin (L + 1 + 1))
    (hl0 : l ≠ 0) (hlL : l ≠ Fin.last (L + 1)) (ω : ℤ) :
    ∃ K : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ, ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      coeff (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l M) ω
        - touchPart (L := L + 1) Prod.fst (zA z) ((0, 0) : Fin 2 × Fin 2) (Function.update W l M) l ω
        = ∑ b, ∑ b', ∑ c, ∑ c', starRingEnd ℂ (M (0, b') (0, b)) * M (1, c') (1, c) * K b b' c c' := by
  exact ancilla_block_sesquilinear_aux L z W l hl0 hlL ω

/-- Unnormalised `H ⊗ 1` (Hadamard on the encoding qubit). -/
def HxI : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => (if p.2 = q.2 then 1 else 0) * (if p.1 = 1 ∧ q.1 = 1 then -1 else 1)

/-- Unnormalised `1 ⊗ H` (Hadamard on the readout qubit). -/
def IxH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => (if p.1 = q.1 then 1 else 0) * (if p.2 = 1 ∧ q.2 = 1 then -1 else 1)

/-- CNOT with control on the encoding qubit: `(a, b) ↦ (a, b + a)`. -/
def CNOTab : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => if p = (q.1, q.2 + q.1) then 1 else 0

/-- SWAP: `(a, b) ↦ (b, a)`. -/
def SWAPm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => if p = (q.2, q.1) then 1 else 0

/-- **A general block breaks the product form (ancilla, two encodings, middle block).** Contrast with
`serial_top_rank_one`. The witness gates are `√2` (resp. `2`) times unitary gates; rescaling a gate by a positive
factor rescales every coefficient by a positive factor, so the unitary gates are a witness as well.
-- PROVIDED SOLUTION
Numerically (check_paths.py): with `W₀ = HxI`, background A: `W₂ = CNOTab * HxI`, background B: `W₂ = SWAPm * HxI`,
`M = 1`, `M' = IxH`, the four top coefficients are `c(A, M) = 2`, `c(B, M') = 4`, `c(A, M') = 0`, `c(B, M) = 2`,
so `2 * 4 ≠ 0 * 2`. To compute: for `ω = 2` with two encodings the bra path is `(0,0) → (0,b₁) → (0,b₂) → i` and the
ket path `(0,0) → (1,c₁) → (1,c₂) → i`, so `c = Σ_i Σ_{b₁ b₂ c₁ c₂} z_{i.2} conj(W₂ i (0,b₂) M (0,b₂) (0,b₁) W₀ (0,b₁) (0,0))
· W₂ i (1,c₂) M (1,c₂) (1,c₁) W₀ (1,c₁) (0,0)`; first prove this reduction of `coeff` at the top frequency for two
encodings (as in `serial_top_product`), then evaluate the finite sums (`Fin.sum_univ_two`, `Fintype.sum_prod_type`). -/
theorem ancilla_general_block_not_rank_one :
    coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, 1, CNOTab * HxI] ((2 : ℕ) : ℤ)
        * coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, IxH, SWAPm * HxI] ((2 : ℕ) : ℤ)
      ≠ coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, IxH, CNOTab * HxI] ((2 : ℕ) : ℤ)
        * coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, 1, SWAPm * HxI] ((2 : ℕ) : ℤ) := by
  have hA : coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, 1, CNOTab * HxI] ((2 : ℕ) : ℤ) = 2 := by
    rw [coeff_ancilla_two_top]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
    simp [zA, HxI, CNOTab]
    norm_num
  have hB : coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, IxH, SWAPm * HxI] ((2 : ℕ) : ℤ) = 4 := by
    rw [coeff_ancilla_two_top]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
    simp [zA, HxI, IxH, SWAPm]
    norm_num
  have hC : coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, IxH, CNOTab * HxI] ((2 : ℕ) : ℤ) = 0 := by
    rw [coeff_ancilla_two_top]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
    simp [zA, HxI, IxH, CNOTab]
  have hD : coeff (L := 2) Prod.fst (zA ![1, -1]) ((0, 0) : Fin 2 × Fin 2) ![HxI, 1, SWAPm * HxI] ((2 : ℕ) : ℤ) = 2 := by
    rw [coeff_ancilla_two_top]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
    simp [zA, HxI, SWAPm]
    norm_num
  rw [hA, hB, hC, hD]
  norm_num

end PathStructure

end

end
