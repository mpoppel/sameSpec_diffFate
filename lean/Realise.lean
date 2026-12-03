/-
Realise.lean — every pair (a, b) is realised by a circuit (round 3, 20 Nov 2026; rounds 1-2 compiled; written by Claude).

From the cited theorem `GQSPHypMW` (Motlagh and Wiebe 2024, Theorem 3; stated in `PhaseLocking`), in our encoding frame:
every pair of polynomials a, b of degree ≤ E with |a|² + |b|² = 1 on the unit circle is the pair of state polynomials
(`JensenCircuit.aPoly … 0`, `aPoly … 1`) of a unitary serial circuit with E encodings and input e₀.

  * `circle_infinite`, `poly_eq_of_circle`   a polynomial is fixed by its values on the unit circle;
  * `cf`, `cf_support`, `trig_cf`           a polynomial as a coefficient function on ℤ, and `trig` = evaluation at e^{ix};
  * `pauliXm`, `Xm_Dm_Xm`                   X D(x) X = e^{−ix/2} diag(e^{ix}, 1): our encoding, conjugated by X, is their signal;
  * `convInG`, `convGates`, `Xm_circ`, `circ_conv`   their circuit U_E S U_{E−1} ⋯ S U_0 e₀ is e^{iEx/2} times ours with gates
                                            U_E X, X U_l X, X U_0;
  * `realise`                               **the realisation theorem** (under `GQSPHypMW`);
  * `flip_abs`, `flip_eval`, `flip_deg`, `branch_realised`, `flip_realised`
                                            a root flip r → 1/r̄ keeps |a| on the circle, so every branch of a circuit's f is
                                            realised by a circuit with the same f.
-/
import Mathlib
import PhaseLocking
import PathStructure
import JensenCircuit
import JensenBranch

open Polynomial Matrix

noncomputable section

namespace Realise

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Polynomials on the unit circle -/

lemma circle_infinite : (Set.range fun x : ℝ => Complex.exp (x * Complex.I)).Infinite := by
  have hinj : Set.InjOn (fun x : ℝ => Complex.exp (x * Complex.I)) (Set.Ioo 0 1) := by
    intro x hx y hy h
    have h2 := congrArg Complex.re h
    simp only [Complex.exp_ofReal_mul_I_re] at h2
    have hpi := Real.pi_gt_three
    exact Real.injOn_cos ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩ h2
  exact ((Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj).mono (Set.image_subset_range _ _)

lemma poly_eq_of_circle (p q : ℂ[X]) (h : ∀ x : ℝ, p.eval (Complex.exp (x * Complex.I)) = q.eval (Complex.exp (x * Complex.I))) :
    p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (circle_infinite.mono (by rintro _ ⟨x, rfl⟩; exact h x))

/-- A polynomial as a coefficient function on ℤ. -/
def cf (p : ℂ[X]) : ℤ → ℂ := fun k => if 0 ≤ k then p.coeff k.toNat else 0

lemma cf_support (p : ℂ[X]) (N : ℕ) (hp : p.natDegree ≤ N) : ∀ k, k ∉ Finset.Icc (0 : ℤ) N → cf p k = 0 := by
  intro k hk
  unfold cf
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    have := hk h0
    omega
  · rfl

lemma trig_cf (p : ℂ[X]) (N : ℕ) (hp : p.natDegree ≤ N) (x : ℝ) :
    trig N (cf p) x = p.eval (Complex.exp (x * Complex.I)) := by
  unfold trig
  have hsub : (Finset.range (N + 1)).map Nat.castEmbedding ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Icc, Nat.castEmbedding_apply]
    omega
  have hzero : ∀ k ∈ Finset.Icc (-(N : ℤ)) N, k ∉ (Finset.range (N + 1)).map Nat.castEmbedding →
      cf p k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) = 0 := by
    intro k hk hnot
    have hneg : k < 0 := by
      by_contra h
      push_neg at h
      apply hnot
      refine Finset.mem_map.mpr ⟨k.toNat, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · simp [Int.toNat_of_nonneg h]
    simp [cf, not_le.mpr hneg]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map, eval_eq_sum_range' (by omega : p.natDegree < N + 1)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.castEmbedding_apply]
  rw [show cf p (n : ℤ) = p.coeff n by simp [cf], ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ## Their signal and our encoding -/

/-- Pauli X. -/
def pauliXm : M2 := !![0, 1; 1, 0]

lemma Xm_mul_Xm : pauliXm * pauliXm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Xm_mem : pauliXm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- `X D(x) X = e^{−ix/2} diag(e^{ix}, 1)`. -/
lemma Xm_Dm_Xm (x : ℝ) :
    pauliXm * PathStructure.Dm (S := Fin 2) id x * pauliXm = Complex.exp (-(Complex.I * x / 2)) • sigMatMW x := by
  have hD : PathStructure.Dm (S := Fin 2) id x =
      !![Complex.exp (-(Complex.I * x / 2)), 0; 0, Complex.exp (Complex.I * x / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PathStructure.Dm]
  rw [hD, pauliXm, sigMatMW, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals (try (rw [← Complex.exp_add]; ring_nf))

/-- Gates of the prefix: `X U_0` first, `X U_l X` after. -/
def convInG {L : ℕ} (U : Fin (L + 1) → M2) : Fin (L + 1) → M2 :=
  fun l => if l = 0 then pauliXm * U l else pauliXm * U l * pauliXm

/-- Gates of the full circuit: `U_E X` last, `X U_0` first, `X U_l X` between. -/
def convGates (L : ℕ) (U : Fin (L + 1 + 1) → M2) : Fin (L + 1 + 1) → M2 :=
  fun l => if l = Fin.last (L + 1) then U l * pauliXm else if l = 0 then pauliXm * U l else pauliXm * U l * pauliXm

lemma reassoc (A D C : M2) :
    pauliXm * (pauliXm * A * pauliXm * D * C) = A * (pauliXm * D * pauliXm) * (pauliXm * C) := by
  calc pauliXm * (pauliXm * A * pauliXm * D * C) = (pauliXm * pauliXm) * A * pauliXm * D * C := by
        simp only [Matrix.mul_assoc]
    _ = A * pauliXm * D * C := by rw [Xm_mul_Xm, Matrix.one_mul]
    _ = A * pauliXm * D * (pauliXm * pauliXm) * C := by rw [Xm_mul_Xm, Matrix.mul_one]
    _ = A * (pauliXm * D * pauliXm) * (pauliXm * C) := by simp only [Matrix.mul_assoc]

/-- `X · (our prefix circuit) · e₀ = e^{−iLx/2} · (their state)`. -/
theorem Xm_circ (x : ℝ) : ∀ (L : ℕ) (U : Fin (L + 1) → M2),
    (pauliXm * PathStructure.circ (S := Fin 2) id L (convInG U) x) *ᵥ ![1, 0] =
      Complex.exp (-((L : ℂ) * (Complex.I * x / 2))) • sigStateMW L U x
  | 0, U => by
    simp [PathStructure.circ, convInG, ← Matrix.mul_assoc, Xm_mul_Xm, sigStateMW]
  | L + 1, U => by
    have ih := Xm_circ x L (fun i => U i.castSucc)
    have hfun : (fun i : Fin (L + 1) => convInG U i.castSucc) = convInG (fun i => U i.castSucc) := by
      funext i
      simp only [convInG, Fin.castSucc_eq_zero_iff]
    have hl : Fin.last (L + 1) ≠ 0 := Fin.last_pos.ne'
    have e2 : convInG U (Fin.last (L + 1)) = pauliXm * U (Fin.last (L + 1)) * pauliXm := if_neg hl
    rw [PathStructure.circ, hfun, e2, reassoc, Xm_Dm_Xm]
    rw [show (U (Fin.last (L + 1)) * (Complex.exp (-(Complex.I * x / 2)) • sigMatMW x) *
          (pauliXm * PathStructure.circ (S := Fin 2) id L (convInG fun i => U i.castSucc) x)) *ᵥ ![1, 0] =
        U (Fin.last (L + 1)) *ᵥ ((Complex.exp (-(Complex.I * x / 2)) • sigMatMW x) *ᵥ
          ((pauliXm * PathStructure.circ (S := Fin 2) id L (convInG fun i => U i.castSucc) x) *ᵥ ![1, 0])) by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    rw [ih, sigStateMW]
    have hs : ∀ (c : ℂ) (A : M2) (v : Fin 2 → ℂ), (c • A) *ᵥ v = c • (A *ᵥ v) := fun c A v => by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [Matrix.mulVec_smul, hs, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Our full circuit with gates `convGates U` is `X` times the prefix circuit. -/
lemma circ_conv (L : ℕ) (U : Fin (L + 1 + 1) → M2) (x : ℝ) :
    PathStructure.circ (S := Fin 2) id (L + 1) (convGates L U) x =
      pauliXm * PathStructure.circ (S := Fin 2) id (L + 1) (convInG U) x := by
  rw [PathStructure.circ, PathStructure.circ]
  have h1 : (fun i : Fin (L + 1) => convGates L U i.castSucc) = (fun i => convInG U i.castSucc) := by
    funext i
    simp [convGates, convInG, (Fin.castSucc_lt_last i).ne]
  have hl : Fin.last (L + 1) ≠ 0 := Fin.last_pos.ne'
  have e1 : convGates L U (Fin.last (L + 1)) = U (Fin.last (L + 1)) * pauliXm := if_pos rfl
  have e2 : convInG U (Fin.last (L + 1)) = pauliXm * U (Fin.last (L + 1)) * pauliXm := if_neg hl
  rw [h1, e1, e2]
  simp only [← Matrix.mul_assoc, Xm_mul_Xm, Matrix.one_mul]

lemma convGates_mem (L : ℕ) (U : Fin (L + 1 + 1) → M2) (hU : ∀ l, U l ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∀ l, convGates L U l ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro l
  unfold convGates
  split_ifs
  · exact mul_mem (hU l) Xm_mem
  · exact mul_mem Xm_mem (hU l)
  · exact mul_mem (mul_mem Xm_mem (hU l)) Xm_mem

lemma mulVec_e0 (M : M2) (s : Fin 2) : (M *ᵥ ![1, 0]) s = M s 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## The realisation theorem -/

/-- **Realisation.** Under the cited GQSP theorem, every pair `a, b` of degree `≤ E = L + 1` with `|a|² + |b|² = 1` on the unit
circle is the pair of state polynomials of a unitary serial circuit with input `e₀`. -/
theorem realise (hMW : GQSPHypMW) (L : ℕ) (a b : ℂ[X]) (ha : a.natDegree ≤ L + 1) (hb : b.natDegree ≤ L + 1)
    (hab : ∀ x : ℝ, ‖a.eval (Complex.exp (x * Complex.I))‖ ^ 2 + ‖b.eval (Complex.exp (x * Complex.I))‖ ^ 2 = 1) :
    ∃ W : Fin (L + 1 + 1) → M2, (∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      JensenCircuit.aPoly L W 0 0 = a ∧ JensenCircuit.aPoly L W 0 1 = b := by
  obtain ⟨U, hU, hS⟩ := hMW (L + 1) (cf a) (cf b) (cf_support a _ ha) (cf_support b _ hb) (fun x => by
    rw [trig_cf a _ ha, trig_cf b _ hb, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact hab x)
  -- the state of our circuit, entry by entry
  have hstate : ∀ (s : Fin 2) (x : ℝ), PathStructure.circ (S := Fin 2) id (L + 1) (convGates L U) x s 0 =
      Complex.exp (-(((L + 1 : ℕ) : ℂ) * (Complex.I * x) / 2)) * (![trig (L + 1) (cf a) x, trig (L + 1) (cf b) x] : Fin 2 → ℂ) s := by
    intro s x
    have h := congrFun (Xm_circ x (L + 1) U) s
    rw [← circ_conv, mulVec_e0, Pi.smul_apply, smul_eq_mul, hS x] at h
    rw [h]
    congr 2
    ring
  have hpoly : ∀ (s : Fin 2) (p : ℂ[X]), (∀ x : ℝ, trig (L + 1) (cf p) x =
      (![trig (L + 1) (cf a) x, trig (L + 1) (cf b) x] : Fin 2 → ℂ) s) → p.natDegree ≤ L + 1 →
      JensenCircuit.aPoly L (convGates L U) 0 s = p := by
    intro s p hp hpd
    apply poly_eq_of_circle
    intro x
    have h1 := JensenCircuit.circ_eq_eval L (convGates L U) 0 s x
    rw [hstate s x, ← hp x, trig_cf p _ hpd] at h1
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h1).symm
  exact ⟨convGates L U, convGates_mem L U hU, hpoly 0 a (fun x => rfl) ha, hpoly 1 b (fun x => rfl) hb⟩

/-! ## Root flips: every branch -/

/-- On the unit circle, `|w − r| = |r| |w − 1/r̄|`. -/
lemma flip_abs (w r : ℂ) (hw : ‖w‖ = 1) (hr : r ≠ 0) :
    ‖w - r‖ = ‖r‖ * ‖w - (starRingEnd ℂ r)⁻¹‖ := by
  have hw' : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have hcr : starRingEnd ℂ r ≠ 0 := (_root_.map_ne_zero _).mpr hr
  have e : starRingEnd ℂ r * (w - (starRingEnd ℂ r)⁻¹) = w * starRingEnd ℂ (r - w) := by
    rw [mul_sub, mul_inv_cancel₀ hcr, map_sub]
    linear_combination hw'
  have h := congrArg norm e
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hw, one_mul, norm_sub_rev r w] at h
  exact h.symm

/-- Flipping the root `r` of `(X − r) g` to `1/r̄` (and rescaling by `|r|`) keeps the modulus on the unit circle. -/
lemma flip_eval (r : ℂ) (hr : r ≠ 0) (g : ℂ[X]) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖(C ((‖r‖ : ℝ) : ℂ) * ((X - C (starRingEnd ℂ r)⁻¹) * g)).eval w‖ = ‖((X - C r) * g).eval w‖ := by
  simp only [eval_mul, eval_C, eval_sub, eval_X, norm_mul]
  rw [flip_abs w r hw hr, show ‖((‖r‖ : ℝ) : ℂ)‖ = ‖r‖ by simp]
  ring

lemma flip_deg (r s : ℂ) (c : ℂ) (g : ℂ[X]) (hg : g ≠ 0) :
    (C c * ((X - C s) * g)).natDegree ≤ ((X - C r) * g).natDegree := by
  calc (C c * ((X - C s) * g)).natDegree ≤ ((X - C s) * g).natDegree := natDegree_C_mul_le _ _
    _ = ((X - C r) * g).natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hg, natDegree_mul (X_sub_C_ne_zero _) hg, natDegree_X_sub_C,
        natDegree_X_sub_C]

/-- **Every pair with the moduli of a circuit's `(a, b)` is realised, with the same `f`** (under the cited GQSP theorem). -/
theorem branch_realised (hMW : GQSPHypMW) (L : ℕ) (W : Fin (L + 1 + 1) → M2)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a' b' : ℂ[X]) (ha' : a'.natDegree ≤ L + 1) (hb' : b'.natDegree ≤ L + 1)
    (hma : ∀ x : ℝ, ‖a'.eval (Complex.exp (x * Complex.I))‖ = ‖(JensenCircuit.aPoly L W 0 0).eval (Complex.exp (x * Complex.I))‖)
    (hmb : ∀ x : ℝ, ‖b'.eval (Complex.exp (x * Complex.I))‖ = ‖(JensenCircuit.aPoly L W 0 1).eval (Complex.exp (x * Complex.I))‖) :
    ∃ W' : Fin (L + 1 + 1) → M2, (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      JensenCircuit.aPoly L W' 0 0 = a' ∧ JensenCircuit.aPoly L W' 0 1 = b' ∧
      ∀ x : ℝ, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x := by
  have hsum : ∀ x : ℝ, ‖a'.eval (Complex.exp (x * Complex.I))‖ ^ 2 + ‖b'.eval (Complex.exp (x * Complex.I))‖ ^ 2 = 1 := by
    intro x
    rw [hma, hmb]
    have h1 := JensenCircuit.a_sq_on_circle L W 0 hW x
    have h2 := JensenBranch.b_sq_on_circle L W 0 hW x
    unfold JensenBranch.fOut at h2
    linarith
  obtain ⟨W', hW', e0, e1⟩ := realise hMW L a' b' ha' hb' hsum
  refine ⟨W', hW', e0, e1, fun x => ?_⟩
  have h1 := JensenCircuit.a_sq_on_circle L W' 0 hW' x
  have h2 := JensenCircuit.a_sq_on_circle L W 0 hW x
  rw [e0, hma x] at h1
  unfold JensenBranch.fOut
  linarith

/-- **One root flip of `a` is realised, with the same `f` and the same `b`.** Applied repeatedly (to `a` and, in the same way,
to `b`), every choice of roots — every branch — is realised. -/
theorem flip_realised (hMW : GQSPHypMW) (L : ℕ) (W : Fin (L + 1 + 1) → M2)
    (hW : ∀ l, W l ∈ Matrix.unitaryGroup (Fin 2) ℂ) (r : ℂ) (hr : r ≠ 0) (g : ℂ[X]) (hg : g ≠ 0)
    (hfac : JensenCircuit.aPoly L W 0 0 = (X - C r) * g) :
    ∃ W' : Fin (L + 1 + 1) → M2, (∀ l, W' l ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      JensenCircuit.aPoly L W' 0 0 = C ((‖r‖ : ℝ) : ℂ) * ((X - C (starRingEnd ℂ r)⁻¹) * g) ∧
      JensenCircuit.aPoly L W' 0 1 = JensenCircuit.aPoly L W 0 1 ∧
      ∀ x : ℝ, JensenBranch.fOut L W' 0 x = JensenBranch.fOut L W 0 x := by
  have hdeg : (C ((‖r‖ : ℝ) : ℂ) * ((X - C (starRingEnd ℂ r)⁻¹) * g)).natDegree ≤ L + 1 := by
    have := JensenCircuit.natDegree_aPoly_le L W 0 0
    rw [hfac] at this
    exact (flip_deg r _ _ g hg).trans this
  refine branch_realised hMW L W hW _ _ hdeg (JensenCircuit.natDegree_aPoly_le L W 0 1) (fun x => ?_) (fun x => rfl)
  rw [hfac]
  exact flip_eval r hr g _ (Complex.norm_exp_ofReal_mul_I x)

end Realise

#print axioms Realise.poly_eq_of_circle
#print axioms Realise.trig_cf
#print axioms Realise.Xm_circ
#print axioms Realise.circ_conv
#print axioms Realise.realise
#print axioms Realise.flip_abs
#print axioms Realise.branch_realised
#print axioms Realise.flip_realised
