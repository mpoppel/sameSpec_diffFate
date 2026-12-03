/-
CornerIdentity.lean — Corollary A.20 (corner identity in several dimensions), round 1 (1 Dec 2026; written by Claude).

One qubit encodes `d` inputs: encoding position `l = 1, …, dE` carries `R_X(x_{inp l})`, the gates are `V 0, …, V (dE)` in SU(2),
input `|0⟩`, readout `Z`, and every input occurs `E` times (`hcount`). We write `dE = L + 1`.

Route (as in the paper's proof):
  * restrict to the diagonal `x = s t`: a coefficient `c_k` of `f` lands at frequency `Σ_r s_r k_r ≤ dE` of `t ↦ f(s t)`, with
    equality only at the corner `k = s E`, so `c_{sE}` is the top coefficient of `t ↦ f(s t)` (`restrict_top`);
  * `R_X(−t) = Z R_X(t) Z`, so `t ↦ f(s t)` is the serial circuit with `dE` encodings `R_X(t)` and gates
    `V'_l = Z^{a_{l+1}} V_l Z^{a_l}`, `a_l = [s_{inp l} = −1]`, `a_0 = a_{dE+1} = 0` (`circP_sign`, `restrict_circuit`);
  * in the encoding frame `Z` is the swap `X` (`Hm_Zm_Hm`): a middle gate between equal signs keeps `|⟨+|V|+⟩|`, one between
    opposite signs gets `|⟨+|V|+⟩|² ↦ 1 − |⟨+|V|+⟩|²` (`mid_factor`); the end factors `sin α`, `sin β` are unchanged
    (`end_first`, `end_last`);
  * the end-gate form `BranchFacts.end_gate_uncond` (unitary gates, no condition on `c_E`) gives `|c_{sE}| = ½ Π_s sin α sin β`.

The theorem is stated for every family `c` with `f(x) = Σ_{k ∈ [−E,E]^d} c_k e^{i k·x}`; that such a family exists is
`CornerExpansion.fd_expansion`.

  * `circP`, `circP_congr`, `circP_sign`, `restrict_circuit`   the circuit and its restriction to a diagonal;
  * `Hm_Zm_Hm`, `entry_cases`, `mid_factor`, `end_first`, `end_last`   frame facts;
  * `corner_identity`   Corollary A.20.
-/
import Mathlib
import PathStructure
import PathExpansion
import InitProduct
import InitBridge
import EndGateCircuit
import FrameLink
import FrameLink2
import Cor54
import BranchFacts

open Finset PathStructure

noncomputable section

namespace CornerIdentity

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## The circuit with one angle per encoding position -/

/-- Serial `R_X` circuit with angle `y l` at encoding position `l = 1, …, L` and gates `V 0, …, V L`
(for constant `y` this is `circRX`). -/
def circP : (L : ℕ) → (Fin (L + 1) → M2) → (ℕ → ℝ) → M2
  | 0, V, _ => V 0
  | L + 1, V, y => V (Fin.last (L + 1)) * PathStructure.RXm (y (L + 1)) * circP L (fun i => V (Fin.castSucc i)) y

lemma circP_congr : ∀ (L : ℕ) (V : Fin (L + 1) → M2) (y y' : ℕ → ℝ),
    (∀ l, 1 ≤ l → l ≤ L → y l = y' l) → circP L V y = circP L V y'
  | 0, _, _, _, _ => rfl
  | L + 1, V, y, y', h => by
    rw [circP, circP, h (L + 1) (by omega) le_rfl,
      circP_congr L _ y y' (fun l h1 h2 => h l h1 (by omega))]

/-! ## Sign flips -/

def zMat : M2 := !![1, 0; 0, -1]

def xMat : M2 := !![0, 1; 1, 0]

/-- `Z^b`. -/
def zz (b : Bool) : M2 := if b then zMat else 1

/-- `X^b`. -/
def xx (b : Bool) : M2 := if b then xMat else 1

/-- `(−1)^b t`. -/
def sg (b : Bool) (t : ℝ) : ℝ := if b then -t else t

lemma zMat_sq : zMat * zMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma zz_false : zz false = 1 := by simp [zz]

lemma zz_sq (b : Bool) : zz b * zz b = 1 := by
  cases b
  · simp [zz]
  · simp [zz, zMat_sq]

lemma zz_sq_mul (b : Bool) (A : M2) : zz b * (zz b * A) = A := by
  rw [← mul_assoc, zz_sq, one_mul]

lemma zMat_mem : zMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma zz_mem (b : Bool) : zz b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases b
  · rw [zz_false]; exact one_mem _
  · simpa [zz] using zMat_mem

/-- `R_X(−t) = Z R_X(t) Z`. -/
lemma rx_sign (b : Bool) (t : ℝ) : PathStructure.RXm (sg b t) = zz b * PathStructure.RXm t * zz b := by
  cases b
  · simp [sg, zz]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sg, zz, zMat, PathStructure.RXm, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Complex.cos_neg, Complex.sin_neg]

/-- The gates after moving the signs out of the encodings: `V'_l = Z^{a_{l+1}} V_l Z^{a_l}`. -/
def tw {L : ℕ} (a : ℕ → Bool) (V : Fin (L + 1) → M2) : Fin (L + 1) → M2 :=
  fun l => zz (a (l.val + 1)) * V l * zz (a l.val)

lemma circP_sign (a : ℕ → Bool) (t : ℝ) : ∀ (L : ℕ) (V : Fin (L + 1) → M2),
    circP L V (fun l => sg (a l) t) = zz (a (L + 1)) * circRX L (tw a V) t * zz (a 0)
  | 0, V => by
    simp only [circP, circRX, tw, Fin.val_zero, zero_add, mul_assoc, zz_sq_mul, zz_sq, mul_one]
  | L + 1, V => by
    have hfun : (fun i : Fin (L + 1) => tw a V (Fin.castSucc i)) = tw a (fun i => V (Fin.castSucc i)) := by
      funext i
      simp only [tw, Fin.val_castSucc]
    simp only [circP]
    rw [circRX, hfun, circP_sign a t L, rx_sign]
    simp only [tw, Fin.val_last, mul_assoc, zz_sq_mul]

/-! ## The model in several dimensions -/

variable {d : ℕ}

/-- `f(x) = |⟨0|U(x)|0⟩|² − |⟨1|U(x)|0⟩|²` for one qubit with encoding `R_X(x_{inp l})` at position `l = 1, …, L + 1`. -/
def fd (L : ℕ) (V : Fin (L + 1 + 1) → M2) (inp : ℕ → Fin d) (x : Fin d → ℝ) : ℝ :=
  ‖circP (L + 1) V (fun l => x (inp l)) 0 0‖ ^ 2 - ‖circP (L + 1) V (fun l => x (inp l)) 1 0‖ ^ 2

/-- The frequency box `[−E, E]^d`. -/
abbrev box (d E : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(E : ℤ)) E

/-- Flip probability `q = 1 − |⟨+|W|+⟩|²`. -/
def qflip (W : M2) : ℝ := 1 - ‖InitProduct.noFlip InitProduct.ketPlus W‖ ^ 2

/-- `Π_s = ∏_{l=1}^{dE−1} p_l`, `p_l = 1 − q_l` if `s_{inp l} = s_{inp (l+1)}`, else `q_l`; the middle gate `V l` sits between the
encodings at positions `l` and `l + 1`. -/
def PiS (L : ℕ) (V : Fin (L + 1 + 1) → M2) (inp : ℕ → Fin d) (s : Fin d → ℤ) : ℝ :=
  ∏ l : Fin L, if s (inp (l.val + 1)) = s (inp (l.val + 1 + 1)) then 1 - qflip (V l.castSucc.succ)
    else qflip (V l.castSucc.succ)

/-- `a_l = [1 ≤ l ≤ N, s_{inp l} = −1]`. -/
def sa (s : Fin d → ℤ) (inp : ℕ → Fin d) (N l : ℕ) : Bool := decide (1 ≤ l ∧ l ≤ N ∧ s (inp l) = -1)

/-- The gates of the restricted circuit. -/
def Vs (L : ℕ) (V : Fin (L + 1 + 1) → M2) (inp : ℕ → Fin d) (s : Fin d → ℤ) : Fin (L + 1 + 1) → M2 :=
  tw (sa s inp (L + 1)) V

lemma sa_zero (s : Fin d → ℤ) (inp : ℕ → Fin d) (N : ℕ) : sa s inp N 0 = false :=
  decide_eq_false (by omega)

lemma sa_top (s : Fin d → ℤ) (inp : ℕ → Fin d) (N : ℕ) : sa s inp N (N + 1) = false :=
  decide_eq_false (by omega)

lemma sa_mid (s : Fin d → ℤ) (inp : ℕ → Fin d) (N m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ N) :
    sa s inp N m = decide (s (inp m) = -1) := by
  simp [sa, h1, h2]

/-- `t ↦ f(s t)` is the serial circuit with gates `V'`. -/
lemma restrict_circuit (L : ℕ) (V : Fin (L + 1 + 1) → M2) (inp : ℕ → Fin d) (s : Fin d → ℤ)
    (hs : ∀ r, s r = 1 ∨ s r = -1) (t : ℝ) :
    circP (L + 1) V (fun l => (s (inp l) : ℝ) * t) = circRX (L + 1) (Vs L V inp s) t := by
  have h1 : circP (L + 1) V (fun l => (s (inp l) : ℝ) * t) =
      circP (L + 1) V (fun l => sg (sa s inp (L + 1) l) t) := by
    refine circP_congr (L + 1) V _ _ fun l hl1 hl2 => ?_
    show (s (inp l) : ℝ) * t = sg (sa s inp (L + 1) l) t
    rw [sa_mid s inp (L + 1) l hl1 hl2]
    rcases hs (inp l) with h | h <;> simp [sg, h]
  rw [Vs, h1, circP_sign, sa_zero, sa_top, zz_false, one_mul, mul_one]

/-! ## Frame facts -/

lemma Hm_sq_mul (A : M2) : Hm * (Hm * A) = A := by
  rw [← mul_assoc, FrameLink2.Hm_sq, one_mul]

/-- In the encoding frame `Z` is the swap `X`. -/
lemma Hm_Zm_Hm : Hm * zMat * Hm = xMat := by
  have hs := InitBridge.inv_sqrt_two_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hm, zMat, xMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination 2 * hs

lemma Hm_zz_Hm (b : Bool) : Hm * zz b * Hm = xx b := by
  cases b
  · simp [zz, xx, FrameLink2.Hm_sq]
  · simp [zz, xx, Hm_Zm_Hm]

lemma frame_split (A W B : M2) : Hm * (A * W * B) * Hm = (Hm * A * Hm) * (Hm * W * Hm) * (Hm * B * Hm) := by
  simp only [mul_assoc, Hm_sq_mul]

/-- The `(0,0)` entry after swaps on either side, for a unitary `M`. -/
lemma entry_cases (M : M2) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b c : Bool) :
    ‖(xx b * M * xx c) 0 0‖ ^ 2 = if b = c then ‖M 0 0‖ ^ 2 else 1 - ‖M 0 0‖ ^ 2 := by
  have hcol := PathExpansion.col_norm_sq _ hM 0
  have hrow := EndGateCircuit.row_norm_sq _ hM 0
  have hdiag := PathExpansion.diag_norm_eq _ hM
  rw [Fin.sum_univ_two] at hcol hrow
  have e_ff : (xx false * M * xx false) 0 0 = M 0 0 := by simp [xx]
  have e_ft : (xx false * M * xx true) 0 0 = M 0 1 := by simp [xx, xMat, Matrix.mul_apply, Fin.sum_univ_two]
  have e_tf : (xx true * M * xx false) 0 0 = M 1 0 := by simp [xx, xMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have e_tt : (xx true * M * xx true) 0 0 = M 1 1 := by simp [xx, xMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  cases b <;> cases c
  · rw [e_ff, if_pos (rfl : false = false)]
  · rw [e_ft, if_neg (show ¬(false = true) by decide)]; linarith
  · rw [e_tf, if_neg (show ¬(true = false) by decide)]; linarith
  · rw [e_tt, if_pos (rfl : true = true), hdiag]

/-- A middle gate between equal signs keeps its no-flip probability; between opposite signs it is exchanged with the flip
probability. -/
lemma mid_factor (W : M2) (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b c : Bool) :
    ‖InitProduct.noFlip InitProduct.ketPlus (zz b * W * zz c)‖ ^ 2 =
      if b = c then ‖InitProduct.noFlip InitProduct.ketPlus W‖ ^ 2
        else 1 - ‖InitProduct.noFlip InitProduct.ketPlus W‖ ^ 2 := by
  have hM : Hm * W * Hm ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem InitBridge.Hm_mem_unitary hW) InitBridge.Hm_mem_unitary
  rw [← InitBridge.frame_entry_eq_noFlip, ← InitBridge.frame_entry_eq_noFlip, frame_split, Hm_zz_Hm, Hm_zz_Hm]
  exact entry_cases _ hM b c

lemma swap_col (N : M2) (b : Bool) : ‖(xx b * N) 0 0‖ * ‖(xx b * N) 1 0‖ = ‖N 0 0‖ * ‖N 1 0‖ := by
  cases b
  · simp [xx]
  · simp [xx, xMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma swap_row (N : M2) (b : Bool) : ‖(N * xx b) 0 0‖ * ‖(N * xx b) 0 1‖ = ‖N 0 0‖ * ‖N 0 1‖ := by
  cases b
  · simp [xx]
  · simp [xx, xMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `sin α` of the first gate is unchanged. -/
lemma end_first (b : Bool) (A : M2) :
    2 * ‖(Hm * (zz b * A * zz false)) 0 0‖ * ‖(Hm * (zz b * A * zz false)) 1 0‖ =
      2 * ‖(Hm * A) 0 0‖ * ‖(Hm * A) 1 0‖ := by
  have e : Hm * (zz b * A * zz false) = xx b * (Hm * A) := by
    rw [← Hm_zz_Hm b, zz_false, mul_one]
    simp only [mul_assoc, Hm_sq_mul]
  rw [e]
  linarith [swap_col (Hm * A) b]

/-- `sin β` of the last gate is unchanged. -/
lemma end_last (b : Bool) (A : M2) :
    2 * ‖((zz false * A * zz b) * Hm) 0 0‖ * ‖((zz false * A * zz b) * Hm) 0 1‖ =
      2 * ‖(A * Hm) 0 0‖ * ‖(A * Hm) 0 1‖ := by
  have e : (zz false * A * zz b) * Hm = (A * Hm) * xx b := by
    rw [← Hm_zz_Hm b, zz_false, one_mul]
    simp only [mul_assoc, Hm_sq_mul]
  rw [e]
  linarith [swap_row (A * Hm) b]

/-! ## The restriction picks out the corner -/

/-- Coefficient of `e^{iωt}` in `t ↦ Σ_k c_k e^{i(s·k)t}`. -/
def rc (d E : ℕ) (s : Fin d → ℤ) (c : (Fin d → ℤ) → ℂ) (ω : ℤ) : ℂ :=
  ∑ k ∈ (box d E).filter (fun k => ∑ r, s r * k r = ω), c k

/-! ## Corollary A.20 -/

/-- **Corollary A.20 (corner identity).** One qubit encodes `d` inputs, each `E` times, by `R_X(x_{inp l})` at positions
`l = 1, …, dE = L + 1`, with gates `V 0, …, V (dE)` in SU(2), input `|0⟩` and readout `Z`. For `s ∈ {±1}^d` the coefficient of `f` at
the corner `k = (s_1 E, …, s_d E)` satisfies `|c_k| = ½ Π_s sin α sin β`, with `sin α = 2|ψ₀||ψ₁|` for `ψ = V_0|0⟩` and
`sin β = 2|M₀₀||M₀₁|` for the readout row of `M = V_{dE}`, both in the encoding basis (as in the end-gate form of Proposition 5.2). -/
theorem corner_identity (E L : ℕ) (V : Fin (L + 1 + 1) → M2)
    (hV : ∀ l, V l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (inp : ℕ → Fin d)
    (hcount : ∀ r, ((Icc 1 (L + 1)).filter (fun l => inp l = r)).card = E)
    (s : Fin d → ℤ) (hs : ∀ r, s r = 1 ∨ s r = -1) (c : (Fin d → ℤ) → ℂ)
    (hc : ∀ x : Fin d → ℝ, ((fd L V inp x : ℝ) : ℂ) =
      ∑ k ∈ box d E, c k * Complex.exp (Complex.I * ∑ r, (k r : ℂ) * (x r : ℂ))) :
    ‖c (fun r => s r * E)‖ =
      1 / 2 * PiS L V inp s * (2 * ‖(Hm * V 0) 0 0‖ * ‖(Hm * V 0) 1 0‖) *
        (2 * ‖(V (Fin.last (L + 1)) * Hm) 0 0‖ * ‖(V (Fin.last (L + 1)) * Hm) 0 1‖) := by
  have hU : ∀ l, V l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l => (Matrix.mem_specialUnitaryGroup_iff.mp (hV l)).1
  have hE0 : (0 : ℤ) ≤ E := Nat.cast_nonneg E
  -- `d E = L + 1`
  have hdE : d * E = L + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := inp) (s := Icc 1 (L + 1)) (t := (univ : Finset (Fin d)))
      (by intro x _; simp)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    simp only [hcount, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h.symm
  have hsumE : ∑ _r : Fin d, (E : ℤ) = ((L + 1 : ℕ) : ℤ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hdE
  have hb : ∀ k ∈ box d E, ∀ r, -(E : ℤ) ≤ s r * k r ∧ s r * k r ≤ E := by
    intro k hk r
    have hkr := (Fintype.mem_piFinset.mp hk) r
    rw [Finset.mem_Icc] at hkr
    rcases hs r with h | h <;> rw [h] <;> constructor <;> linarith [hkr.1, hkr.2]
  have hmaps : ∀ k ∈ box d E, (∑ r, s r * k r) ∈ Icc (-(((L + 1 : ℕ) : ℤ))) ((L + 1 : ℕ) : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc, ← hsumE]
    constructor
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun r _ => (hb k hk r).1
    · exact Finset.sum_le_sum fun r _ => (hb k hk r).2
  -- only the corner reaches the top frequency
  have hkc_mem : (fun r => s r * (E : ℤ)) ∈ box d E := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro r
    rcases hs r with h | h <;> rw [h] <;> constructor <;> linarith
  have hfiber : (box d E).filter (fun k => ∑ r, s r * k r = ((L + 1 : ℕ) : ℤ)) = {fun r => s r * (E : ℤ)} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · simp only [Finset.mem_filter]
      refine ⟨hkc_mem, ?_⟩
      rw [← hsumE]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases hs r with h | h <;> rw [h] <;> ring
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨hk, hω⟩ := hk
      have hz : ∑ r, ((E : ℤ) - s r * k r) = 0 := by
        rw [Finset.sum_sub_distrib, hsumE, hω, sub_self]
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.mpr (hb k hk r).2)).mp hz
      funext r
      have h0 := hz' r (Finset.mem_univ r)
      show k r = s r * (E : ℤ)
      rcases hs r with h | h <;> rw [h] at h0 ⊢ <;> linarith
  have hc'N : rc d E s c ((L + 1 : ℕ) : ℤ) = c (fun r => s r * (E : ℤ)) := by
    rw [rc, hfiber, Finset.sum_singleton]
  -- `t ↦ f(s t)` has coefficients `rc`
  have hrestr : ∀ t : ℝ, ((fd L V inp (fun r => (s r : ℝ) * t) : ℝ) : ℂ) =
      ∑ ω ∈ Icc (-(((L + 1 : ℕ) : ℤ))) ((L + 1 : ℕ) : ℤ), rc d E s c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    intro t
    rw [hc]
    have hph : ∀ k : Fin d → ℤ, Complex.exp (Complex.I * ∑ r, (k r : ℂ) * (((s r : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((∑ r, s r * k r : ℤ) : ℂ) * (t : ℂ)) := by
      intro k
      congr 1
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hph]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => ∑ r, s r * k r) hmaps]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [rc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkω : ∑ r, s r * k r = ω := (Finset.mem_filter.mp hk).2
    simp only [hkω]
  -- the restricted function is the serial circuit with gates `V'`
  have htop := Cor54.top_fourier_unique (L + 1) (rc d E s c)
    (fun ω => PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L (Vs L V inp s)) ω)
    (fun t => by
      beta_reduce
      have e3 : fd L V inp (fun r => (s r : ℝ) * t) = FrameLink.fRX L (Vs L V inp s) t := by
        simp only [fd, FrameLink.fRX]
        rw [restrict_circuit L V inp s hs t]
      rw [← hrestr t, e3, FrameLink.fRX_fourier])
  have htop' : rc d E s c ((L + 1 : ℕ) : ℤ) =
      PathStructure.coeff (L := L + 1) (id : Fin 2 → Fin 2) ![1, -1] 0 (PathStructure.reframe L (Vs L V inp s)) ((L + 1 : ℕ) : ℤ) := htop
  -- the gates `V'` are unitary
  have hVu : ∀ l, Vs L V inp s l ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun l => by
    simp only [Vs, tw]
    exact mul_mem (mul_mem (zz_mem _) (hU l)) (zz_mem _)
  -- middle factors
  have hprod : ∏ l : Fin L, ‖InitProduct.noFlip InitProduct.ketPlus (Vs L V inp s l.castSucc.succ)‖ ^ 2 = PiS L V inp s := by
    unfold PiS
    refine Finset.prod_congr rfl fun l _ => ?_
    have hl := l.isLt
    have e : Vs L V inp s l.castSucc.succ =
        zz (sa s inp (L + 1) (l.val + 1 + 1)) * V l.castSucc.succ * zz (sa s inp (L + 1) (l.val + 1)) := by
      simp only [Vs, tw, Fin.val_succ, Fin.val_castSucc]
    rw [e, mid_factor _ (hU _), sa_mid s inp (L + 1) (l.val + 1 + 1) (by omega) (by omega),
      sa_mid s inp (L + 1) (l.val + 1) (by omega) (by omega)]
    rcases hs (inp (l.val + 1)) with h1 | h1 <;> rcases hs (inp (l.val + 1 + 1)) with h2 | h2 <;>
      rw [h1, h2] <;> simp [qflip]
  -- end factors
  have h0L : (0 : Fin (L + 1 + 1)) ≠ Fin.last (L + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hend0 : 2 * ‖PathStructure.reframe L (Vs L V inp s) 0 0 0‖ * ‖PathStructure.reframe L (Vs L V inp s) 0 1 0‖ =
      2 * ‖(Hm * V 0) 0 0‖ * ‖(Hm * V 0) 1 0‖ := by
    have r0 : PathStructure.reframe L (Vs L V inp s) 0 = Hm * (zz (sa s inp (L + 1) 1) * V 0 * zz false) := by
      simp only [PathStructure.reframe, h0L, ↓reduceIte, Vs, tw, Fin.val_zero, zero_add, sa_zero]
    rw [r0, end_first]
  have hendL : 2 * ‖PathStructure.reframe L (Vs L V inp s) (Fin.last (L + 1)) 0 0‖ *
        ‖PathStructure.reframe L (Vs L V inp s) (Fin.last (L + 1)) 0 1‖ =
      2 * ‖(V (Fin.last (L + 1)) * Hm) 0 0‖ * ‖(V (Fin.last (L + 1)) * Hm) 0 1‖ := by
    have rL : PathStructure.reframe L (Vs L V inp s) (Fin.last (L + 1)) =
        (zz false * V (Fin.last (L + 1)) * zz (sa s inp (L + 1) (L + 1))) * Hm := by
      simp only [PathStructure.reframe, ↓reduceIte, Vs, tw, Fin.val_last, sa_top]
    rw [rL, end_last]
  rw [← hc'N, htop', BranchFacts.end_gate_uncond L (Vs L V inp s) hVu, FrameLink.noFlipProd_reframe, hprod,
    hend0, hendL]
  ring

end CornerIdentity

#print axioms CornerIdentity.circP_sign
#print axioms CornerIdentity.restrict_circuit
#print axioms CornerIdentity.mid_factor
#print axioms CornerIdentity.end_first
#print axioms CornerIdentity.end_last
#print axioms CornerIdentity.corner_identity
