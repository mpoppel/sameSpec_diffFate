/-
RigidCore.lean — the analytic core of the rigidity theorem (Theorem 4.1), in finite-dimensional real normed spaces
(round 2, 20 Nov 2026; round 1: precedence of × fixed; written by Claude).

Setting: F : E → Y (the coefficient map in chart coordinates, F(0) = coefficients of W), Γ : S → E (the gauge orbit in the same chart,
Γ(0) = 0), F constant along Γ near 0, DF onto, DΓ one-to-one, dim S + dim Y = dim E. Then every point near 0 with the same F-value lies
on Γ. No invariance of domain: two applications of the inverse function theorem.
  * H(s, y) = Γ(s) + K y with K a linear right inverse of DF: DH = DΓ ∘ fst + K ∘ snd is invertible, so H maps neighbourhoods of 0 onto
    neighbourhoods of 0;
  * Ψ(s, y) = (s, F(H(s, y))) has DΨ(0) = id (DF ∘ DΓ = 0, DF ∘ K = id), so Ψ is injective near 0;
  * F(H(s, y)) = F(0) = F(Γ s) = F(H(s, 0)) gives Ψ(s, y) = Ψ(s, 0), hence y = 0 and the point is Γ(s).

  * `comp_deriv_zero`   DF ∘ DΓ = 0 when F ∘ Γ is constant near 0;
  * `fibre_param`       **the local fibre is the orbit**.
-/
import Mathlib

open Filter Topology

noncomputable section

namespace RigidCore

variable {S Y E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
/-- If `F ∘ Γ` is constant near `0` then `DF ∘ DΓ = 0`. -/
theorem comp_deriv_zero (F : E → Y) (Γ : S → E) (DF : E →L[ℝ] Y) (DΓ : S →L[ℝ] E)
    (hF : HasFDerivAt F DF 0) (hΓ : HasFDerivAt Γ DΓ 0) (hΓ0 : Γ 0 = 0)
    (hinv : ∀ᶠ s in 𝓝 0, F (Γ s) = F 0) : DF.comp DΓ = 0 := by
  have hF' : HasFDerivAt F DF (Γ 0) := by rw [hΓ0]; exact hF
  have h1 : HasFDerivAt (F ∘ Γ) (DF.comp DΓ) 0 := hF'.comp 0 hΓ
  have h2 : HasFDerivAt (F ∘ Γ) (0 : S →L[ℝ] Y) 0 :=
    (hasFDerivAt_const (F 0) (0 : S)).congr_of_eventuallyEq (hinv.mono fun s hs => hs)
  exact h1.unique h2

/-- **The local fibre is the orbit.** -/
theorem fibre_param (F : E → Y) (Γ : S → E) (DF : E →L[ℝ] Y) (DΓ : S →L[ℝ] E)
    (hF : HasStrictFDerivAt F DF 0) (hΓ : HasStrictFDerivAt Γ DΓ 0) (hΓ0 : Γ 0 = 0)
    (hinv : ∀ᶠ s in 𝓝 0, F (Γ s) = F 0)
    (hsurj : Function.Surjective DF) (hinj : Function.Injective DΓ)
    (hdim : Module.finrank ℝ S + Module.finrank ℝ Y = Module.finrank ℝ E) :
    ∀ᶠ θ in 𝓝 (0 : E), F θ = F 0 → ∃ s, θ = Γ s := by
  -- a continuous linear right inverse of DF
  obtain ⟨K₀, hK₀⟩ := (DF : E →ₗ[ℝ] Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let K : Y →L[ℝ] E := LinearMap.toContinuousLinearMap K₀
  have hDFK : ∀ y, DF (K y) = y := fun y => LinearMap.congr_fun hK₀ y
  have hDFΓ : ∀ s, DF (DΓ s) = 0 := fun s => by
    have h := comp_deriv_zero F Γ DF DΓ hF.hasFDerivAt hΓ.hasFDerivAt hΓ0 hinv
    exact congrArg (fun T : S →L[ℝ] Y => T s) h
  -- H(s, y) = Γ s + K y
  let H : S × Y → E := fun q => Γ q.1 + K q.2
  let DH : (S × Y) →L[ℝ] E := DΓ.comp (ContinuousLinearMap.fst ℝ S Y) + K.comp (ContinuousLinearMap.snd ℝ S Y)
  have hDHapp : ∀ q : S × Y, DH q = DΓ q.1 + K q.2 := fun q => rfl
  have hH : HasStrictFDerivAt H DH 0 := by
    have h1 : HasStrictFDerivAt (fun q : S × Y => Γ q.1) (DΓ.comp (ContinuousLinearMap.fst ℝ S Y)) 0 :=
      hΓ.comp (0 : S × Y) hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun q : S × Y => K q.2) (K.comp (ContinuousLinearMap.snd ℝ S Y)) 0 :=
      K.hasStrictFDerivAt.comp (0 : S × Y) hasStrictFDerivAt_snd
    exact h1.add h2
  have hH0 : H 0 = 0 := by
    show Γ (0 : S × Y).1 + K (0 : S × Y).2 = 0
    rw [Prod.fst_zero, Prod.snd_zero, hΓ0, map_zero, add_zero]
  -- DH is invertible
  have hDHinj : Function.Injective DH := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [hDHapp] at hq
    have hy : q.2 = 0 := by
      have h := congrArg DF hq
      rwa [map_add, hDFΓ, hDFK, map_zero, zero_add] at h
    have hs : q.1 = 0 := by
      apply hinj
      rw [hy, map_zero, add_zero] at hq
      rw [hq, map_zero]
    exact Prod.ext hs hy
  have hfin : Module.finrank ℝ (S × Y) = Module.finrank ℝ E := by rw [Module.finrank_prod, hdim]
  have hDHsurj : Function.Surjective DH :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (DH : (S × Y) →ₗ[ℝ] E))).mp hDHinj
  let eqv : (S × Y) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (DH : (S × Y) →ₗ[ℝ] E) ⟨hDHinj, hDHsurj⟩).toContinuousLinearEquiv
  have hcoe : ((eqv : (S × Y) ≃L[ℝ] E) : (S × Y) →L[ℝ] E) = DH := ContinuousLinearMap.ext fun q => rfl
  have hH' : HasStrictFDerivAt H ((eqv : (S × Y) ≃L[ℝ] E) : (S × Y) →L[ℝ] E) 0 := by rw [hcoe]; exact hH
  have hmap : Filter.map H (𝓝 0) = 𝓝 (H 0) := hH'.map_nhds_eq_of_equiv
  -- Ψ(s, y) = (s, F(H(s, y))) has derivative id at 0
  let Ψ : S × Y → S × Y := fun q => (q.1, F (H q))
  have hFH : HasStrictFDerivAt (fun q => F (H q)) (DF.comp DH) 0 := by
    have hF' : HasStrictFDerivAt F DF (H 0) := by rw [hH0]; exact hF
    exact hF'.comp (0 : S × Y) hH
  have hΨ : HasStrictFDerivAt Ψ ((ContinuousLinearMap.fst ℝ S Y).prod (DF.comp DH)) 0 :=
    hasStrictFDerivAt_fst.prodMk hFH
  have hid : (ContinuousLinearMap.fst ℝ S Y).prod (DF.comp DH) =
      ((ContinuousLinearEquiv.refl ℝ (S × Y) : (S × Y) ≃L[ℝ] (S × Y)) : (S × Y) →L[ℝ] (S × Y)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    show (q.1, DF (DH q)) = q
    rw [hDHapp, map_add, hDFΓ, hDFK, zero_add]
  have hΨ' : HasStrictFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ (S × Y) : (S × Y) ≃L[ℝ] (S × Y)) : (S × Y) →L[ℝ] (S × Y)) 0 := by
    rw [← hid]; exact hΨ
  let e := hΨ'.toOpenPartialHomeomorph Ψ
  have hecoe : ∀ q, e q = Ψ q := fun q => rfl
  have hU : e.source ∈ 𝓝 (0 : S × Y) := e.open_source.mem_nhds hΨ'.mem_toOpenPartialHomeomorph_source
  -- the neighbourhood of (0, 0) on which we work
  have hU2 : {q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∈ 𝓝 (0 : S × Y) := by
    have hc : ContinuousAt (fun q : S × Y => (q.1, (0 : Y))) 0 := (continuous_fst.prodMk continuous_const).continuousAt
    have h0 : ((0 : S × Y).1, (0 : Y)) = (0 : S × Y) := by simp
    exact hc.preimage_mem_nhds (by rw [h0]; exact hU)
  have hU3 : {q : S × Y | F (Γ q.1) = F 0} ∈ 𝓝 (0 : S × Y) := by
    have hinv' : {s : S | F (Γ s) = F 0} ∈ 𝓝 ((0 : S × Y).1) := by rw [Prod.fst_zero]; exact hinv
    exact continuous_fst.continuousAt.preimage_mem_nhds hinv'
  have hA : e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0}) ∈ 𝓝 (0 : S × Y) :=
    Filter.inter_mem hU (Filter.inter_mem hU2 hU3)
  have himg : H '' (e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0})) ∈ 𝓝 (0 : E) := by
    have h : H '' (e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0})) ∈
        Filter.map H (𝓝 (0 : S × Y)) := Filter.image_mem_map hA
    rwa [hmap, hH0] at h
  filter_upwards [himg] with θ hθ hFθ
  obtain ⟨q, ⟨hqU, hq0U, hqinv⟩, rfl⟩ := hθ
  refine ⟨q.1, ?_⟩
  have hqinv' : F (Γ q.1) = F 0 := hqinv
  have hH_s0 : H (q.1, 0) = Γ q.1 := by
    show Γ q.1 + K 0 = Γ q.1
    rw [map_zero, add_zero]
  have heq : e q = e (q.1, 0) := by
    rw [hecoe, hecoe]
    show (q.1, F (H q)) = (q.1, F (H (q.1, 0)))
    rw [hFθ, hH_s0, hqinv']
  have hq : q = (q.1, 0) := e.injOn hqU hq0U heq
  calc H q = H (q.1, 0) := congrArg H hq
    _ = Γ q.1 := hH_s0

/-- **The local fibre is the orbit**, with the orbit parameter in a prescribed neighbourhood `V` of 0. -/
theorem fibre_param_mem (V : Set S) (hV : V ∈ 𝓝 (0 : S)) (F : E → Y) (Γ : S → E) (DF : E →L[ℝ] Y) (DΓ : S →L[ℝ] E)
    (hF : HasStrictFDerivAt F DF 0) (hΓ : HasStrictFDerivAt Γ DΓ 0) (hΓ0 : Γ 0 = 0)
    (hinv : ∀ᶠ s in 𝓝 0, F (Γ s) = F 0)
    (hsurj : Function.Surjective DF) (hinj : Function.Injective DΓ)
    (hdim : Module.finrank ℝ S + Module.finrank ℝ Y = Module.finrank ℝ E) :
    ∀ᶠ θ in 𝓝 (0 : E), F θ = F 0 → ∃ s ∈ V, θ = Γ s := by
  -- a continuous linear right inverse of DF
  obtain ⟨K₀, hK₀⟩ := (DF : E →ₗ[ℝ] Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let K : Y →L[ℝ] E := LinearMap.toContinuousLinearMap K₀
  have hDFK : ∀ y, DF (K y) = y := fun y => LinearMap.congr_fun hK₀ y
  have hDFΓ : ∀ s, DF (DΓ s) = 0 := fun s => by
    have h := comp_deriv_zero F Γ DF DΓ hF.hasFDerivAt hΓ.hasFDerivAt hΓ0 hinv
    exact congrArg (fun T : S →L[ℝ] Y => T s) h
  -- H(s, y) = Γ s + K y
  let H : S × Y → E := fun q => Γ q.1 + K q.2
  let DH : (S × Y) →L[ℝ] E := DΓ.comp (ContinuousLinearMap.fst ℝ S Y) + K.comp (ContinuousLinearMap.snd ℝ S Y)
  have hDHapp : ∀ q : S × Y, DH q = DΓ q.1 + K q.2 := fun q => rfl
  have hH : HasStrictFDerivAt H DH 0 := by
    have h1 : HasStrictFDerivAt (fun q : S × Y => Γ q.1) (DΓ.comp (ContinuousLinearMap.fst ℝ S Y)) 0 :=
      hΓ.comp (0 : S × Y) hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun q : S × Y => K q.2) (K.comp (ContinuousLinearMap.snd ℝ S Y)) 0 :=
      K.hasStrictFDerivAt.comp (0 : S × Y) hasStrictFDerivAt_snd
    exact h1.add h2
  have hH0 : H 0 = 0 := by
    show Γ (0 : S × Y).1 + K (0 : S × Y).2 = 0
    rw [Prod.fst_zero, Prod.snd_zero, hΓ0, map_zero, add_zero]
  -- DH is invertible
  have hDHinj : Function.Injective DH := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [hDHapp] at hq
    have hy : q.2 = 0 := by
      have h := congrArg DF hq
      rwa [map_add, hDFΓ, hDFK, map_zero, zero_add] at h
    have hs : q.1 = 0 := by
      apply hinj
      rw [hy, map_zero, add_zero] at hq
      rw [hq, map_zero]
    exact Prod.ext hs hy
  have hfin : Module.finrank ℝ (S × Y) = Module.finrank ℝ E := by rw [Module.finrank_prod, hdim]
  have hDHsurj : Function.Surjective DH :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (DH : (S × Y) →ₗ[ℝ] E))).mp hDHinj
  let eqv : (S × Y) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (DH : (S × Y) →ₗ[ℝ] E) ⟨hDHinj, hDHsurj⟩).toContinuousLinearEquiv
  have hcoe : ((eqv : (S × Y) ≃L[ℝ] E) : (S × Y) →L[ℝ] E) = DH := ContinuousLinearMap.ext fun q => rfl
  have hH' : HasStrictFDerivAt H ((eqv : (S × Y) ≃L[ℝ] E) : (S × Y) →L[ℝ] E) 0 := by rw [hcoe]; exact hH
  have hmap : Filter.map H (𝓝 0) = 𝓝 (H 0) := hH'.map_nhds_eq_of_equiv
  -- Ψ(s, y) = (s, F(H(s, y))) has derivative id at 0
  let Ψ : S × Y → S × Y := fun q => (q.1, F (H q))
  have hFH : HasStrictFDerivAt (fun q => F (H q)) (DF.comp DH) 0 := by
    have hF' : HasStrictFDerivAt F DF (H 0) := by rw [hH0]; exact hF
    exact hF'.comp (0 : S × Y) hH
  have hΨ : HasStrictFDerivAt Ψ ((ContinuousLinearMap.fst ℝ S Y).prod (DF.comp DH)) 0 :=
    hasStrictFDerivAt_fst.prodMk hFH
  have hid : (ContinuousLinearMap.fst ℝ S Y).prod (DF.comp DH) =
      ((ContinuousLinearEquiv.refl ℝ (S × Y) : (S × Y) ≃L[ℝ] (S × Y)) : (S × Y) →L[ℝ] (S × Y)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    show (q.1, DF (DH q)) = q
    rw [hDHapp, map_add, hDFΓ, hDFK, zero_add]
  have hΨ' : HasStrictFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ (S × Y) : (S × Y) ≃L[ℝ] (S × Y)) : (S × Y) →L[ℝ] (S × Y)) 0 := by
    rw [← hid]; exact hΨ
  let e := hΨ'.toOpenPartialHomeomorph Ψ
  have hecoe : ∀ q, e q = Ψ q := fun q => rfl
  have hU : e.source ∈ 𝓝 (0 : S × Y) := e.open_source.mem_nhds hΨ'.mem_toOpenPartialHomeomorph_source
  -- the neighbourhood of (0, 0) on which we work
  have hU2 : {q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∈ 𝓝 (0 : S × Y) := by
    have hc : ContinuousAt (fun q : S × Y => (q.1, (0 : Y))) 0 := (continuous_fst.prodMk continuous_const).continuousAt
    have h0 : ((0 : S × Y).1, (0 : Y)) = (0 : S × Y) := by simp
    exact hc.preimage_mem_nhds (by rw [h0]; exact hU)
  have hU3 : {q : S × Y | F (Γ q.1) = F 0 ∧ q.1 ∈ V} ∈ 𝓝 (0 : S × Y) := by
    have hinv' : {s : S | F (Γ s) = F 0 ∧ s ∈ V} ∈ 𝓝 ((0 : S × Y).1) := by
      rw [Prod.fst_zero]; exact Filter.inter_mem hinv hV
    exact continuous_fst.continuousAt.preimage_mem_nhds hinv'
  have hA : e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0 ∧ q.1 ∈ V}) ∈ 𝓝 (0 : S × Y) :=
    Filter.inter_mem hU (Filter.inter_mem hU2 hU3)
  have himg : H '' (e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0 ∧ q.1 ∈ V})) ∈ 𝓝 (0 : E) := by
    have h : H '' (e.source ∩ ({q : S × Y | (q.1, (0 : Y)) ∈ e.source} ∩ {q : S × Y | F (Γ q.1) = F 0 ∧ q.1 ∈ V})) ∈
        Filter.map H (𝓝 (0 : S × Y)) := Filter.image_mem_map hA
    rwa [hmap, hH0] at h
  filter_upwards [himg] with θ hθ hFθ
  obtain ⟨q, ⟨hqU, hq0U, hqinv⟩, rfl⟩ := hθ
  refine ⟨q.1, hqinv.2, ?_⟩
  have hqinv' : F (Γ q.1) = F 0 := hqinv.1
  have hH_s0 : H (q.1, 0) = Γ q.1 := by
    show Γ q.1 + K 0 = Γ q.1
    rw [map_zero, add_zero]
  have heq : e q = e (q.1, 0) := by
    rw [hecoe, hecoe]
    show (q.1, F (H q)) = (q.1, F (H (q.1, 0)))
    rw [hFθ, hH_s0, hqinv']
  have hq : q = (q.1, 0) := e.injOn hqU hq0U heq
  calc H q = H (q.1, 0) := congrArg H hq
    _ = Γ q.1 := hH_s0

end RigidCore
