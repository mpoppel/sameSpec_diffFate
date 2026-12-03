/-
RigidPrivate.lean — the private fraction ρ of the paper's circuit: gauge invariance (Lemma A.11 (covariance), last claim) and local dependence on
the function only (Corollary A.13, first claim) (round 1, 22 Nov 2026; written by Claude).

Paper (Definition 5.1): ρ = ‖P⊥ J_topᵀ‖_F / ‖J_top‖_F, with J_top the rows of Re c_E and Im c_E, K the span of the other (lower) rows
and P⊥ the orthogonal projection onto K^⊥.  Here:
  * the rows of `gateJ` are indexed as in `PhaseLocking.realRep`: row 0 is c_0, row 2k−1 is Re c_k, row 2k is Im c_k; so the top rows
    are 2E−1 and 2E (`topF_eq`, `realRep_top_re`, `realRep_top_im`), the lower rows those with index + 2 ≤ 2E;
  * ‖P⊥ t‖² is written as the least-squares residual  min over c of ‖t − Σ_{lower l} c_l J_l‖²  (`privSq`), the squared distance
    from t to K, which is ‖P⊥ t‖²; and ‖P⊥ J_topᵀ‖_F² = Σ_{top r} ‖P⊥ J_r‖²;
  * the Lean coefficient vector omits the Parseval factors √2 of the paper. They multiply both top rows by √2 and leave the span of
    the lower rows unchanged, so ρ is the same.

Results:
  * `pf_gauge`   ρ(g·W) = ρ(W) for every gauge rotation g (Lemma A.11 (covariance)), from `RigidCov.cov`: a gauge rotation multiplies J from the
                 right by a block-diagonal matrix with blocks in SO(3), which preserves every residual norm;
  * `pf_uniform` near W (full rank, axis condition), SU(2) gates that realise the same function have the same ρ (Corollary A.13),
                 by the generic uniform argument `RigidUniform.inv_uniform_c`.
-/
import Mathlib
import PhaseLocking
import RigidGauge
import RigidSmooth
import RigidA11
import RigidCov
import RigidUniform

open Matrix Filter Topology RigidSmooth

noncomputable section

namespace RigidPrivate

variable (L : ℕ)

/-- Lower rows: c_0, …, c_{E−1}. -/
def lowF : Finset (Fin (2 * L + 1)) := Finset.univ.filter fun r => (r : ℕ) + 2 ≤ 2 * L

/-- Top rows: Re c_E and Im c_E. -/
def topF : Finset (Fin (2 * L + 1)) := Finset.univ.filter fun r => ¬ ((r : ℕ) + 2 ≤ 2 * L)

lemma mem_topF (hL : 0 < L) (r : Fin (2 * L + 1)) : r ∈ topF L ↔ (r : ℕ) = 2 * L - 1 ∨ (r : ℕ) = 2 * L := by
  have := r.isLt
  simp only [topF, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Row `2E − 1` of the coefficient vector is Re c_E. -/
lemma realRep_top_re (hL : 0 < L) (c : ℤ → ℂ) : realRep L c ⟨2 * L - 1, by omega⟩ = (c L).re := by
  have h1 : ¬ (2 * L - 1 = 0) := by omega
  have h2 : (2 * L - 1) % 2 = 1 := by omega
  have h3 : (2 * L - 1 + 1) / 2 = L := by omega
  simp only [realRep, h1, h2, h3, if_false, if_true]

/-- Row `2E` of the coefficient vector is Im c_E. -/
lemma realRep_top_im (hL : 0 < L) (c : ℤ → ℂ) : realRep L c ⟨2 * L, by omega⟩ = (c L).im := by
  have h1 : ¬ (2 * L = 0) := by omega
  have h2 : ¬ ((2 * L) % 2 = 1) := by omega
  have h3 : (2 * L) / 2 = L := by omega
  simp only [realRep, h1, h2, h3, if_false]

/-- Residual of row `r` against a combination `c` of the lower rows. -/
def resid (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) (c : Fin (2 * L + 1) → ℝ) : ℝ :=
  ∑ j : SIdx L 1, (gateJ L 1 W r j - ∑ l ∈ lowF L, c l * gateJ L 1 W l j) ^ 2

/-- `‖P⊥ J_r‖²`: the squared distance of row `r` from the span of the lower rows. -/
def privSq (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) : ℝ := ⨅ c : Fin (2 * L + 1) → ℝ, resid L W r c

/-- **Definition 5.1.** The private fraction `ρ = ‖P⊥ J_topᵀ‖_F / ‖J_top‖_F`. -/
def pf (W : Gates L 1 (Fin 2)) : ℝ :=
  Real.sqrt (∑ r ∈ topF L, privSq L W r) / Real.sqrt (∑ r ∈ topF L, ∑ j : SIdx L 1, gateJ L 1 W r j ^ 2)

/-! ## Gauge invariance -/

/-- Right multiplication by an orthogonal 3×3 block preserves the squared norm. -/
lemma block_norm (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) (v : Fin 3 → ℝ) :
    ∑ k, (∑ m, v m * R m k) ^ 2 = ∑ m, v m ^ 2 := by
  have e : ∀ a b : Fin 3, ∑ k, R a k * R b k = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hR a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have e00 : R 0 0 * R 0 0 + R 0 1 * R 0 1 + R 0 2 * R 0 2 = 1 := by simpa [Fin.sum_univ_three] using e 0 0
  have e11 : R 1 0 * R 1 0 + R 1 1 * R 1 1 + R 1 2 * R 1 2 = 1 := by simpa [Fin.sum_univ_three] using e 1 1
  have e22 : R 2 0 * R 2 0 + R 2 1 * R 2 1 + R 2 2 * R 2 2 = 1 := by simpa [Fin.sum_univ_three] using e 2 2
  have e01 : R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2 = 0 := by simpa [Fin.sum_univ_three] using e 0 1
  have e02 : R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 := by simpa [Fin.sum_univ_three] using e 0 2
  have e12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by simpa [Fin.sum_univ_three] using e 1 2
  simp only [Fin.sum_univ_three]
  linear_combination v 0 ^ 2 * e00 + v 1 ^ 2 * e11 + v 2 ^ 2 * e22 + 2 * v 0 * v 1 * e01 + 2 * v 0 * v 2 * e02 +
    2 * v 1 * v 2 * e12

/-- The block-diagonal matrix of a gauge rotation preserves squared norms of vectors indexed by the parameters. -/
lemma orth_sum (s : Fin (L + 2) → ℝ) (v : SIdx L 1 → ℝ) :
    ∑ j : SIdx L 1, (∑ m, v (j.1, j.2.1, m) * RigidCov.Rg L s j.1.val m j.2.2) ^ 2 = ∑ j : SIdx L 1, v j ^ 2 := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  exact block_norm _ (RigidCov.Rg_orth L s i.val).1 (fun m => v (i, b, m))

/-- `RigidCov.cov` for a parameter index `j`. -/
lemma cov' (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) (j : SIdx L 1) :
    gateJ L 1 (RigidGauge.gauge L s W) r j = ∑ m, gateJ L 1 W r (j.1, j.2.1, m) * RigidCov.Rg L s j.1.val m j.2.2 :=
  RigidCov.cov L s W r (j.1, j.2.1) j.2.2

lemma resid_gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) (c : Fin (2 * L + 1) → ℝ) :
    resid L (RigidGauge.gauge L s W) r c = resid L W r c := by
  have hv : ∀ j : SIdx L 1,
      gateJ L 1 (RigidGauge.gauge L s W) r j - ∑ l ∈ lowF L, c l * gateJ L 1 (RigidGauge.gauge L s W) l j =
        ∑ m, (gateJ L 1 W r (j.1, j.2.1, m) - ∑ l ∈ lowF L, c l * gateJ L 1 W l (j.1, j.2.1, m)) *
          RigidCov.Rg L s j.1.val m j.2.2 := by
    intro j
    simp only [cov', sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  unfold resid
  simp only [hv]
  exact orth_sum L s (fun j => gateJ L 1 W r j - ∑ l ∈ lowF L, c l * gateJ L 1 W l j)

lemma privSq_gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) :
    privSq L (RigidGauge.gauge L s W) r = privSq L W r := by
  simp only [privSq, resid_gauge]

lemma rownorm_gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) (r : Fin (2 * L + 1)) :
    ∑ j : SIdx L 1, gateJ L 1 (RigidGauge.gauge L s W) r j ^ 2 = ∑ j : SIdx L 1, gateJ L 1 W r j ^ 2 := by
  simp only [cov']
  exact orth_sum L s (fun j => gateJ L 1 W r j)

/-- **Lemma A.11 (covariance), last claim.** The private fraction is invariant under gauge rotations. -/
theorem pf_gauge (s : Fin (L + 2) → ℝ) (W : Gates L 1 (Fin 2)) : pf L (RigidGauge.gauge L s W) = pf L W := by
  simp only [pf, privSq_gauge, rownorm_gauge]

/-! ## Corollary A.13, first claim -/

/-- **Corollary A.13, first claim.** Near `W`, the private fraction depends on the gates only through the function they realise. -/
theorem pf_uniform (W : Gates L 1 (Fin 2)) (hW : RigidUniform.SUg L W) (hL : 0 < L)
    (hrank : (gateJ L 1 W).rank = 2 * L + 1) (hax : ¬ (RigidA11.InputOnAxis L W ∧ RigidA11.ReadoutOnAxis L W)) :
    ∃ U ∈ 𝓝 (ofG W), ∀ W₁ W₂ : Gates L 1 (Fin 2), RigidUniform.SUg L W₁ → RigidUniform.SUg L W₂ → ofG W₁ ∈ U →
      ofG W₂ ∈ U → (∀ x, gateModel L 1 W₁ x = gateModel L 1 W₂ x) → pf L W₁ = pf L W₂ := by
  obtain ⟨U, hU, h⟩ := RigidUniform.inv_uniform_c L (pf L) (pf_gauge L) W hW hL hrank hax
  refine ⟨U, hU, fun W₁ W₂ h1 h2 hU1 hU2 hf => h W₁ W₂ h1 h2 hU1 hU2 ?_⟩
  unfold gateCoeffVec
  rw [show gateModel L 1 W₁ = gateModel L 1 W₂ from funext hf]

end RigidPrivate
