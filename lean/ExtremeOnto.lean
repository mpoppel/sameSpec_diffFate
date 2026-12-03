/-
ExtremeOnto.lean — Step 0 of the proof of Theorem A.22: on an extreme branch the readout constraint is onto and
dim 𝒜(a,b) = 2E + 3 (round 1, 30 Nov 2026; written by Claude, names checked against the Mathlib source of the build).

Paper (Appendix A.11, Step 0). Write p^♯(w) = w^E conj p(1/w̄); on |w| = 1, conj p = w^{−E} p^♯. If Re(ā δa) ≡ 0 on the circle, then
a^♯ δa + a δa^♯ = 0 as polynomials, so a divides a^♯ δa. Since a has no root on the circle and, on an extreme branch, no two roots
ζ, 1/ζ̄, a and a^♯ have no common root, a divides δa, and δa = μ a with μ ∈ iℝ. The real-linear map S_a : δa ↦ Re(ā δa), from the
2E + 2 real dimensions of δa to the 2E + 1 of real trigonometric polynomials of degree ≤ E, therefore has a one-dimensional kernel and
is onto. Hence (δa, δb) ↦ Re(ā δa + b̄ δb) is onto and dim 𝒜(a, b) = 2E + 3.

Here coefficient vectors `δ : Fin (E+1) → ℂ` are polynomials of degree ≤ E (`P E δ`, Mathlib's `Polynomial.ofFn`), and
  * `sharp N p` is p^♯ = reflect N (conj p) (coefficients reversed and conjugated);
  * `Sa a δ = a^♯ δ + a δ^♯`, which is 2 w^E Re(ā δ) on |w| = 1, as an ℝ-linear map into ℂ[X];
  * `W E` is its target: the polynomials Q of degree ≤ 2E with Q^♯ = Q (w^E times a real trigonometric polynomial of degree ≤ E);
    `finrank_W_le`: dim W ≤ 2E + 1;
  * `coprime`: a and a^♯ are coprime if a_E ≠ 0 and all roots of a lie in the open unit disc, or all outside the closed disc;
  * `ker_Sa`, `finrank_ker_Sa`: under these hypotheses the kernel of S_a is ℝ·(i a), of dimension 1;
  * `range_Sa`, `onto`: S_a is onto W;
  * `allowed a b` is 𝒜(a, b) = ker((δa, δb) ↦ S_a δa + S_b δb) and `dim_allowed`: dim 𝒜(a, b) = 2E + 3.
That `Sa a δ` is 2 w^E Re(ā δ) on the circle (so that `allowed` is the paper's 𝒜(a, b)) is in the assembly file.
-/
import Mathlib

open Polynomial Module

noncomputable section

namespace ExtremeOnto

local notation "cj" => starRingEnd ℂ

/-! ## The reflection p ↦ p^♯ -/

/-- `p^♯ = reflect N (conj p)`, i.e. `w^N conj p(1/w̄)`. -/
def sharp (N : ℕ) (p : ℂ[X]) : ℂ[X] := reflect N (p.map cj)

lemma coeff_sharp (N : ℕ) (p : ℂ[X]) (i : ℕ) : (sharp N p).coeff i = cj (p.coeff (revAt N i)) := by
  simp [sharp, coeff_reflect, coeff_map]

lemma sharp_add (N : ℕ) (p q : ℂ[X]) : sharp N (p + q) = sharp N p + sharp N q := by
  ext i
  simp only [coeff_sharp, coeff_add, map_add]

lemma sharp_smul (N : ℕ) (r : ℝ) (p : ℂ[X]) : sharp N (r • p) = r • sharp N p := by
  ext i
  rw [coeff_sharp, coeff_smul, coeff_smul, coeff_sharp, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal]

lemma sharp_sharp (N : ℕ) (p : ℂ[X]) : sharp N (sharp N p) = p := by
  ext i
  simp [coeff_sharp, revAt_invol]

lemma sharp_mul (F G : ℕ) (f g : ℂ[X]) (hf : f.natDegree ≤ F) (hg : g.natDegree ≤ G) :
    sharp (F + G) (f * g) = sharp F f * sharp G g := by
  unfold sharp
  rw [Polynomial.map_mul]
  exact reflect_mul _ _ (natDegree_map_le.trans hf) (natDegree_map_le.trans hg)

lemma sharp_mul_C (N : ℕ) (p : ℂ[X]) (c : ℂ) : sharp N (p * C c) = sharp N p * C (cj c) := by
  ext i
  rw [coeff_sharp, coeff_mul_C, coeff_mul_C, coeff_sharp, map_mul]

lemma sharp_C_mul (N : ℕ) (p : ℂ[X]) (c : ℂ) : sharp N (C c * p) = C (cj c) * sharp N p := by
  ext i
  rw [coeff_sharp, coeff_C_mul, coeff_C_mul, coeff_sharp, map_mul]

lemma natDegree_sharp_le {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) : (sharp N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl (natDegree_map_le.trans hp))

lemma sharp_ne_zero {N : ℕ} {p : ℂ[X]} (hp : p ≠ 0) : sharp N p ≠ 0 := by
  unfold sharp
  rw [Ne, reflect_eq_zero_iff, Polynomial.map_eq_zero]
  exact hp

/-! ## Coefficient vectors -/

variable {E : ℕ}

/-- The polynomial `Σ_k δ_k w^k` of a coefficient vector. -/
def P (E : ℕ) : (Fin (E + 1) → ℂ) →ₗ[ℝ] ℂ[X] := (Polynomial.ofFn (E + 1)).restrictScalars ℝ

lemma P_apply (δ : Fin (E + 1) → ℂ) : P E δ = Polynomial.ofFn (E + 1) δ := rfl

lemma natDegree_P (δ : Fin (E + 1) → ℂ) : (P E δ).natDegree ≤ E :=
  Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) δ)

lemma coeff_P (δ : Fin (E + 1) → ℂ) (k : Fin (E + 1)) : (P E δ).coeff k = δ k :=
  ofFn_coeff_eq_val_of_lt δ k.isLt

lemma coeff_P_last (δ : Fin (E + 1) → ℂ) : (P E δ).coeff E = δ (Fin.last E) :=
  ofFn_coeff_eq_val_of_lt δ (Nat.lt_succ_self E)

/-! ## The map S_a and its target -/

/-- `S_a δ = a^♯ δ + a δ^♯` (on |w| = 1 this is `2 w^E Re(ā δ)`). -/
def Sa (a : Fin (E + 1) → ℂ) : (Fin (E + 1) → ℂ) →ₗ[ℝ] ℂ[X] where
  toFun δ := sharp E (P E a) * P E δ + P E a * sharp E (P E δ)
  map_add' x y := by
    simp only [map_add, sharp_add]
    ring
  map_smul' r x := by
    simp only [map_smul, sharp_smul, RingHom.id_apply]
    rw [smul_add, mul_smul_comm, mul_smul_comm]

lemma Sa_apply (a δ : Fin (E + 1) → ℂ) : Sa a δ = sharp E (P E a) * P E δ + P E a * sharp E (P E δ) := rfl

/-- The target: polynomials of degree ≤ 2E with `Q^♯ = Q`. -/
def W (E : ℕ) : Submodule ℝ ℂ[X] where
  carrier := {Q | Q.natDegree ≤ E + E ∧ sharp (E + E) Q = Q}
  add_mem' := fun {Q R} hQ hR => ⟨(natDegree_add_le _ _).trans (max_le hQ.1 hR.1), by rw [sharp_add, hQ.2, hR.2]⟩
  zero_mem' := ⟨by simp, by ext i; simp [coeff_sharp]⟩
  smul_mem' := fun r Q hQ => ⟨(natDegree_smul_le r Q).trans hQ.1, by rw [sharp_smul, hQ.2]⟩

lemma range_le (a : Fin (E + 1) → ℂ) : LinearMap.range (Sa a) ≤ W E := by
  rintro _ ⟨δ, rfl⟩
  have hA := natDegree_P a
  have hD := natDegree_P δ
  show (Sa a δ).natDegree ≤ E + E ∧ sharp (E + E) (Sa a δ) = Sa a δ
  refine ⟨?_, ?_⟩
  · rw [Sa_apply]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (add_le_add (natDegree_sharp_le hA) hD))
      (natDegree_mul_le.trans (add_le_add hA (natDegree_sharp_le hD))))
  · rw [Sa_apply, sharp_add, sharp_mul E E _ _ (natDegree_sharp_le hA) hD,
      sharp_mul E E _ _ hA (natDegree_sharp_le hD), sharp_sharp, sharp_sharp]
    ring

/-- `Q ↦ (Re Q_E, Q_{E+1}, …, Q_{2E})`, injective on `W`. -/
def φ (E : ℕ) : ℂ[X] →ₗ[ℝ] ℝ × (Fin E → ℂ) :=
  (Complex.reLm.comp ((lcoeff ℂ E).restrictScalars ℝ)).prod
    (LinearMap.pi (fun k : Fin E => (lcoeff ℂ (E + 1 + k)).restrictScalars ℝ))

lemma φ_inj (E : ℕ) : Function.Injective ((φ E).comp (W E).subtype) := by
  refine (injective_iff_map_eq_zero _).mpr (fun Q hQ0 => ?_)
  obtain ⟨Q, hdeg, hsym⟩ := Q
  have h1 : (Q.coeff E).re = 0 := by
    have := congrArg Prod.fst hQ0
    simpa [φ] using this
  have h2 : ∀ k : Fin E, Q.coeff (E + 1 + k) = 0 := fun k => by
    have := congrFun (congrArg Prod.snd hQ0) k
    simpa [φ] using this
  have h2' : ∀ m, E < m → m ≤ E + E → Q.coeff m = 0 := fun m hm hm' => by
    have h := h2 ⟨m - E - 1, by omega⟩
    have e : E + 1 + (m - E - 1) = m := by omega
    simp only [e] at h
    exact h
  have hc : ∀ n, Q.coeff n = 0 := by
    intro n
    rcases lt_trichotomy n E with hn | hn | hn
    · have h := congrArg (fun p => p.coeff n) hsym
      simp only [coeff_sharp, revAt_le (by omega : n ≤ E + E)] at h
      rw [← h, h2' (E + E - n) (by omega) (by omega), map_zero]
    · rw [hn]
      have h := congrArg (fun p => p.coeff E) hsym
      simp only [coeff_sharp, revAt_le (by omega : E ≤ E + E), show E + E - E = E by omega] at h
      apply Complex.ext
      · simpa using h1
      · have hi := congrArg Complex.im h
        simp only [Complex.conj_im] at hi
        simp only [Complex.zero_im]
        linarith
    · by_cases hn' : n ≤ E + E
      · exact h2' n hn hn'
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact Subtype.ext (Polynomial.ext (fun n => by simpa using hc n))

lemma finrank_W_le (E : ℕ) : finrank ℝ (W E) ≤ 2 * E + 1 := by
  have hinj := φ_inj E
  calc finrank ℝ (W E) ≤ finrank ℝ (ℝ × (Fin E → ℂ)) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 2 * E + 1 := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Complex.finrank_real_complex]
      ring

instance (E : ℕ) : FiniteDimensional ℝ (W E) := Module.Finite.of_injective _ (φ_inj E)

lemma finrank_V (E : ℕ) : finrank ℝ (Fin (E + 1) → ℂ) = 2 * E + 2 := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Complex.finrank_real_complex]
  ring

/-! ## Coprimality on an extreme branch -/

lemma eval_map_conj (p : ℂ[X]) (w : ℂ) : (p.map cj).eval w = cj (p.eval (cj w)) := by
  rw [eval_map, eval, hom_eval₂, RingHom.comp_id, Complex.conj_conj]

/-- A root `z` of `A^♯` is nonzero and `(z̄)⁻¹` is a root of `A`. -/
lemma sharp_root (A : ℂ[X]) (hdeg : A.natDegree ≤ E) (hE : A.coeff E ≠ 0) {z : ℂ} (hz : (sharp E A).eval z = 0) :
    z ≠ 0 ∧ A.eval (cj z)⁻¹ = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_eval_zero, coeff_sharp, revAt_le (Nat.zero_le E), Nat.sub_zero] at hz
    exact hE (by simpa using hz)
  refine ⟨hz0, ?_⟩
  haveI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have key := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ E (A.map cj) (natDegree_map_le.trans hdeg)
  rw [invOf_eq_inv, inv_inv] at key
  have h1 : eval₂ (RingHom.id ℂ) z (reflect E (A.map cj)) = 0 := hz
  rw [h1, zero_mul] at key
  have h2 : (A.map cj).eval z⁻¹ = 0 := key.symm
  rw [eval_map_conj] at h2
  have h3 : A.eval (cj z⁻¹) = 0 := by simpa using h2
  rwa [map_inv₀] at h3

/-- **`a` and `a^♯` are coprime** when `a_E ≠ 0` and all roots of `a` lie inside the open unit disc, or all outside the closed one
(an extreme branch with no root on the circle). -/
theorem coprime (A : ℂ[X]) (hdeg : A.natDegree ≤ E) (hE : A.coeff E ≠ 0)
    (hext : (∀ z, A.eval z = 0 → ‖z‖ < 1) ∨ (∀ z, A.eval z = 0 → 1 < ‖z‖)) : IsCoprime A (sharp E A) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  push_neg at hcon
  obtain ⟨ha, hs⟩ := hcon
  rw [coe_aeval_eq_eval] at ha hs
  obtain ⟨hz0, hinv⟩ := sharp_root A hdeg hE hs
  have hn : ‖(cj z)⁻¹‖ = ‖z‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rcases hext with h | h
  · have h1 := h z ha
    have h2 := h _ hinv
    rw [hn] at h2
    have h3 := (one_lt_inv₀ hzpos).mpr h1
    linarith
  · have h1 := h z ha
    have h2 := h _ hinv
    rw [hn] at h2
    have h3 := (inv_lt_one₀ hzpos).mpr h1
    linarith

/-! ## Kernel and range of S_a -/

section Branch

variable (a : Fin (E + 1) → ℂ) (haE : a (Fin.last E) ≠ 0)
  (hext : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖))

include haE in
lemma P_ne_zero : P E a ≠ 0 := fun h => haE (by rw [← coeff_P_last a, h, coeff_zero])

include haE in
lemma natDegree_P_eq : (P E a).natDegree = E :=
  le_antisymm (natDegree_P a) (le_natDegree_of_ne_zero (by rw [coeff_P_last]; exact haE))

include haE hext in
/-- **The kernel of S_a is ℝ·(i a).** -/
theorem ker_Sa : LinearMap.ker (Sa a) = Submodule.span ℝ {Complex.I • a} := by
  apply le_antisymm
  · intro δ hδ
    rw [LinearMap.mem_ker, Sa_apply] at hδ
    have hA0 : P E a ≠ 0 := P_ne_zero a haE
    have hdvd : P E a ∣ sharp E (P E a) * P E δ := ⟨-(sharp E (P E δ)), by linear_combination hδ⟩
    have hcop := coprime (P E a) (natDegree_P a) (by rw [coeff_P_last]; exact haE) hext
    obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hq0 : q.natDegree = 0 := by
      by_cases hqz : q = 0
      · simp [hqz]
      · have h := natDegree_mul hA0 hqz
        rw [← hq, natDegree_P_eq a haE] at h
        have hD := natDegree_P δ
        omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq0
    set μ := q.coeff 0 with hμdef
    rw [hqC] at hq
    rw [hq, sharp_mul_C] at hδ
    have hfac : (P E a * sharp E (P E a)) * C (μ + cj μ) = 0 := by
      rw [map_add]
      linear_combination hδ
    have hAs : P E a * sharp E (P E a) ≠ 0 := mul_ne_zero hA0 (sharp_ne_zero hA0)
    have hμ : μ + cj μ = 0 := C_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hAs)
    have hre : μ.re = 0 := by
      have h := congrArg Complex.re hμ
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
      linarith
    have hμI : μ = (μ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [Submodule.mem_span_singleton]
    refine ⟨μ.im, ?_⟩
    funext k
    have hδk : δ k = a k * μ := by
      rw [← coeff_P δ k, hq, coeff_mul_C, coeff_P]
    rw [hδk]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_rhs => rw [hμI]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker, Sa_apply]
    have hI : P E (Complex.I • a) = C Complex.I * P E a := by
      rw [← smul_eq_C_mul, P_apply, P_apply]
      exact map_smul (Polynomial.ofFn (E + 1)) Complex.I a
    rw [hI, sharp_C_mul, Complex.conj_I, map_neg]
    ring

include haE hext in
theorem finrank_ker_Sa : finrank ℝ (LinearMap.ker (Sa a)) = 1 := by
  rw [ker_Sa a haE hext]
  apply finrank_span_singleton
  intro h
  have := congrFun h (Fin.last E)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Complex.I_ne_zero, false_or] at this
  exact haE this

include haE hext in
theorem finrank_range_Sa : finrank ℝ (LinearMap.range (Sa a)) = 2 * E + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Sa a)
  rw [finrank_ker_Sa a haE hext, finrank_V] at h
  omega

include haE hext in
/-- **S_a is onto** its target `W E` (the real trigonometric polynomials of degree ≤ E). -/
theorem range_Sa : LinearMap.range (Sa a) = W E := by
  apply Submodule.eq_of_le_of_finrank_le (range_le a)
  rw [finrank_range_Sa a haE hext]
  exact finrank_W_le E

include haE hext in
theorem onto : ∀ T ∈ W E, ∃ δ, Sa a δ = T := by
  intro T hT
  rw [← range_Sa a haE hext] at hT
  exact LinearMap.mem_range.mp hT

include haE hext in
lemma finrank_W : finrank ℝ (W E) = 2 * E + 1 := by
  rw [← range_Sa a haE hext, finrank_range_Sa a haE hext]

end Branch

/-! ## The allowed space -/

/-- `(δa, δb) ↦ S_a δa + S_b δb`, i.e. `2 w^E Re(ā δa + b̄ δb)` on the circle. -/
def Tab (a b : Fin (E + 1) → ℂ) : (Fin (E + 1) → ℂ) × (Fin (E + 1) → ℂ) →ₗ[ℝ] ℂ[X] := (Sa a).coprod (Sa b)

/-- The allowed space `𝒜(a, b)`. -/
def allowed (a b : Fin (E + 1) → ℂ) : Submodule ℝ ((Fin (E + 1) → ℂ) × (Fin (E + 1) → ℂ)) := LinearMap.ker (Tab a b)

/-- **`dim 𝒜(a, b) = 2E + 3`** on an extreme branch of `a` (any `b` of degree ≤ E). -/
theorem dim_allowed (a b : Fin (E + 1) → ℂ) (haE : a (Fin.last E) ≠ 0)
    (hext : (∀ z, (P E a).eval z = 0 → ‖z‖ < 1) ∨ (∀ z, (P E a).eval z = 0 → 1 < ‖z‖)) :
    finrank ℝ (allowed a b) = 2 * E + 3 := by
  have hr : LinearMap.range (Tab a b) = W E := by
    apply le_antisymm
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      simp only [Tab, LinearMap.coprod_apply]
      exact add_mem (range_le a (LinearMap.mem_range_self _ x)) (range_le b (LinearMap.mem_range_self _ y))
    · rw [← range_Sa a haE hext]
      rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), by simp [Tab, LinearMap.coprod_apply]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Tab a b)
  rw [hr, finrank_W a haE hext, Module.finrank_prod, finrank_V] at h
  unfold allowed
  omega

end ExtremeOnto

#print axioms ExtremeOnto.coprime
#print axioms ExtremeOnto.ker_Sa
#print axioms ExtremeOnto.range_Sa
#print axioms ExtremeOnto.dim_allowed
