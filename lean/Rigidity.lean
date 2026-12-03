/-
Rigidity.lean — Lean round 7 (6 Nov 2026): the linear-algebra core of the rigidity theorem and of Lemma 4.1(ii) of the merged paper
(theory_link note, Sections 1 and 2). Self-contained; imports only Mathlib.

What is formalised here:
  * `decomp_unique`              the split t = π + p with π ∈ K, p ∈ Kᗮ is unique (so the private part is well defined);
  * `map_decomp`, `private_norm_map`
                                 an isometry L of parameter space maps the split of t w.r.t. K to the split of L t w.r.t. L(K), with the
                                 same norms: the private fraction is invariant when all rows of J are moved by the same orthogonal map
                                 (the symmetries of the serial circuit act this way, J ↦ J O; Lemma 1 of the note);
  * `gram_map`                   the Gram matrix of the rows (the tangent kernel J Jᵀ) is invariant under the same map;
  * `smin_le_private`            Lemma 4.1(ii): any lower bound s on ‖Jᵀa‖/‖a‖ (i.e. on the smallest singular value) is at most the norm
                                 of the private part of a top row;
  * `ker_eq_of_finrank`          infinitesimal rigidity: if J is onto and a submodule S of ker J has dimension dim V − dim W, then
                                 S = ker J (for the serial circuit: the E+2 symmetry generators span ker J at every full-rank point);
  * `generators_independent`     the chain argument that the E+2 symmetry generators are linearly independent (Lemma 2 of the note),
                                 stated on the block components of a vanishing linear combination.

Not formalised (cited, standard): the passage from the infinitesimal statement to the local one (implicit-function theorem for the
level set and invariance of domain for the orbit), which turns `ker_eq_of_finrank` into "near a full-rank point, every realisation of
the same function is a symmetry image".
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped InnerProductSpace

noncomputable section

namespace Rigidity

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-! ## The private part is well defined -/

/-- The split of a vector into a part in `K` and a part in `Kᗮ` is unique. -/
theorem decomp_unique (K : Submodule ℝ P) {π π' p p' : P} (hπ : π ∈ K) (hπ' : π' ∈ K) (hp : p ∈ Kᗮ)
    (hp' : p' ∈ Kᗮ) (h : π + p = π' + p') : p = p' := by
  have h1 : π - π' = p' - p := by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hK : π - π' ∈ K := K.sub_mem hπ hπ'
  have hKp : π - π' ∈ Kᗮ := by rw [h1]; exact Kᗮ.sub_mem hp' hp
  have h0 : π - π' = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hK hKp
    exact inner_self_eq_zero.mp this
  have : p' - p = 0 := by rw [← h1, h0]
  exact (sub_eq_zero.mp this).symm

/-! ## Invariance under a common isometry of all rows -/

/-- An isometry maps the orthogonal complement of `K` into the orthogonal complement of its image. -/
theorem map_orth (L : P ≃ₗᵢ[ℝ] P) (K : Submodule ℝ P) {p : P} (hp : p ∈ Kᗮ) :
    L p ∈ (K.map (L.toLinearEquiv.toLinearMap))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have : ⟪x, p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hx hp
  simpa [LinearIsometryEquiv.inner_map_map] using this

/-- The split of `L t` with respect to `L(K)` is the image of the split of `t` with respect to `K`. -/
theorem map_decomp (L : P ≃ₗᵢ[ℝ] P) (K : Submodule ℝ P) {t π p : P} (hπ : π ∈ K) (hp : p ∈ Kᗮ)
    (h : t = π + p) :
    L π ∈ K.map (L.toLinearEquiv.toLinearMap) ∧ L p ∈ (K.map (L.toLinearEquiv.toLinearMap))ᗮ ∧
      L t = L π + L p := by
  refine ⟨Submodule.mem_map.mpr ⟨π, hπ, rfl⟩, map_orth L K hp, ?_⟩
  rw [h, map_add]

/-- Hence the private part of `L t` has the norm of the private part of `t`, and `‖L t‖ = ‖t‖`: the private fraction is invariant. -/
theorem private_norm_map (L : P ≃ₗᵢ[ℝ] P) (K : Submodule ℝ P) {t π p π' p' : P} (hπ : π ∈ K) (hp : p ∈ Kᗮ)
    (h : t = π + p) (hπ' : π' ∈ K.map (L.toLinearEquiv.toLinearMap))
    (hp' : p' ∈ (K.map (L.toLinearEquiv.toLinearMap))ᗮ) (h' : L t = π' + p') :
    ‖p'‖ = ‖p‖ ∧ ‖L t‖ = ‖t‖ := by
  obtain ⟨h1, h2, h3⟩ := map_decomp L K hπ hp h
  have : L p = p' := decomp_unique _ h1 hπ' h2 hp' (h3.symm.trans h')
  exact ⟨by rw [← this, LinearIsometryEquiv.norm_map], LinearIsometryEquiv.norm_map L t⟩

/-- The Gram matrix of the rows (the tangent kernel `J Jᵀ`) is invariant under a common isometry. -/
theorem gram_map {m : ℕ} (L : P ≃ₗᵢ[ℝ] P) (r : Fin m → P) (i j : Fin m) :
    ⟪L (r i), L (r j)⟫_ℝ = ⟪r i, r j⟫_ℝ :=
  LinearIsometryEquiv.inner_map_map L _ _

/-! ## Lemma 4.1(ii): a small private part forces a small singular value -/

/-- Let the top row `t` split as `π + p` with `π` in the span of the lower rows `l` and `p` orthogonal to it. If `s ≥ 0` satisfies
`s ‖a‖ ≤ ‖Jᵀ a‖` for every coefficient vector `a = (c, d)` (lower rows `c`, top row `d`), i.e. `s` is a lower bound on the smallest
singular value of the Jacobian with rows `l` and `t`, then `s ≤ ‖p‖`. -/
theorem smin_le_private {n : ℕ} (l : Fin n → P) {t π p : P}
    (hπ : π ∈ Submodule.span ℝ (Set.range l)) (h : t = π + p) {s : ℝ} (hs : 0 ≤ s)
    (hlow : ∀ (c : Fin n → ℝ) (d : ℝ), s * Real.sqrt (∑ j, c j ^ 2 + d ^ 2) ≤ ‖d • t + ∑ j, c j • l j‖) :
    s ≤ ‖p‖ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hπ
  have key := hlow (fun j => -c j) 1
  have hvec : (1 : ℝ) • t + ∑ j, (-c j) • l j = p := by
    simp only [one_smul, neg_smul, Finset.sum_neg_distrib, hc, h]; abel
  rw [hvec] at key
  have hsq : 1 ≤ Real.sqrt (∑ j, (-c j) ^ 2 + 1 ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ ∑ j, (-c j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    simp only [Real.sqrt_one] at *; nlinarith
  calc s = s * 1 := (mul_one s).symm
    _ ≤ s * Real.sqrt (∑ j, (-c j) ^ 2 + 1 ^ 2) := mul_le_mul_of_nonneg_left hsq hs
    _ ≤ ‖p‖ := key

/-! ## Infinitesimal rigidity: the symmetry generators span ker J -/

/-- If `J : V → W` is onto and a submodule `S ≤ ker J` has dimension `dim V − dim W`, then `S = ker J`. For the serial circuit:
`dim V = 3(E+1)`, `dim W = 2E+1`, and the `E+2` symmetry generators (Lemma 2 of the note) span `ker J` at every full-rank point. -/
theorem ker_eq_of_finrank {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (J : V →ₗ[ℝ] W) (hJ : LinearMap.range J = ⊤) (S : Submodule ℝ V)
    (hS : S ≤ LinearMap.ker J) (hdim : Module.finrank ℝ S + Module.finrank ℝ W = Module.finrank ℝ V) :
    S = LinearMap.ker J := by
  apply Submodule.eq_of_le_of_finrank_eq hS
  have h1 := LinearMap.finrank_range_add_finrank_ker J
  rw [hJ, finrank_top] at h1
  omega

/-! ## The E+2 symmetry generators are linearly independent -/

/-- Components of a vanishing combination `b·u₀ + Σ_k a_k v_k + c·u_E` of the generators, block by block (`A k = W_kᴴ X W_k` at block
`k`, `B = W_Eᴴ Z W_E`, encoding generator `X`, input generator `Z`):
  block 0:            `a 1 • A 0 + b • Z = 0`;
  block k (1 ≤ k < E): `a (k+1) • A k - a k • X = 0`;
  block E:            `c • B - a E • X = 0`.
If `A 0` and `Z` are linearly independent (the input state is not on the encoding axis) and no `A k` and `B` vanish, then every
coefficient vanishes. -/
theorem generators_independent {M : Type*} [AddCommGroup M] [Module ℝ M] (E : ℕ) (hE : 1 ≤ E) (A : ℕ → M) (X Z B : M)
    (a : ℕ → ℝ) (b c : ℝ) (hli : LinearIndependent ℝ ![A 0, Z]) (hA : ∀ k, A k ≠ 0) (hB : B ≠ 0)
    (h0 : a 1 • A 0 + b • Z = 0)
    (hmid : ∀ k, 1 ≤ k → k < E → a (k + 1) • A k - a k • X = 0)
    (hEnd : c • B - a E • X = 0) :
    b = 0 ∧ c = 0 ∧ ∀ k, 1 ≤ k → k ≤ E → a k = 0 := by
  have hpair := LinearIndependent.pair_iff.mp hli (a 1) b h0
  obtain ⟨ha1, hb⟩ := hpair
  have hall : ∀ k, 1 ≤ k → k ≤ E → a k = 0 := by
    intro k hk1 hkE
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simpa using ha1
      · have hj0 : a j = 0 := ih hj (by omega)
        have := hmid j hj (by omega)
        rw [hj0, zero_smul, sub_zero] at this
        exact (smul_eq_zero.mp this).resolve_right (hA j)
  refine ⟨hb, ?_, hall⟩
  have haE : a E = 0 := hall E hE le_rfl
  rw [haE, zero_smul, sub_zero] at hEnd
  exact (smul_eq_zero.mp hEnd).resolve_right hB

end Rigidity

#print axioms Rigidity.decomp_unique
#print axioms Rigidity.private_norm_map
#print axioms Rigidity.gram_map
#print axioms Rigidity.smin_le_private
#print axioms Rigidity.ker_eq_of_finrank
#print axioms Rigidity.generators_independent
