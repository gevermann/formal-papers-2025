module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2502_02002.ConvexConvergence

import Mathlib.Logic.Equiv.Prod

/-!
# Stochastic Ball-Proximal Point Method

Appendix I of `arXiv:2502.02002v2` (`arXiv:2502.02002`) on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:
- Empirical objective, unprojected non-convergence, metric projection,
  and `SBPM`: `empiricalObj`,
  `IsUnprojectedStochasticBPMSeq`, `exists_unprojected_stochastic_brox_nonconvergent`,
  `metricProj`, `sbpmStep`, `sbpmRun`, `sbpmExtendDraws`.
- Projection lemma: `sbpmStep_eq_metricProj_inter_and_minimizers`,
  `sbpmStep_eq_of_inter_empty`, `sbpmStep_piecewise`.
- Descent Lemmas I–III: `sbpmMultiplier`, `gradient_sbpmStep_eq_smul`, `sbpm_descent_one`,
  `sbpm_norm_sub_le`, `sbpm_descent_two`, `sbpm_descent_three`, `sbpmMultiplier_le`.
- Expected `O(1 / K)` rate and multi-client witness: `sbpmSamplePMF`,
  `sbpm_expected_suboptimality_le`, `twoClientFlatQuad`, `exists_twoClient_sbpm_witness`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_02002

open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped ENNReal RealInnerProductSpace

section SetupAndProjection
variable {d : ℕ}

/-- Distributed empirical average objective `f(x) = (1 / n) * ∑ i : Fin n, f i x`. -/
def empiricalObj {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, f i x
theorem empiricalObj_def {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : empiricalObj f x = (1 / (n : ℝ)) * ∑ i : Fin n, f i x := rfl
@[simp, grind =] theorem empiricalObj_apply {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : empiricalObj f x = (1 / (n : ℝ)) * ∑ i : Fin n, f i x := rfl

/-- Stationary points `gradient g x_star = 0` of differentiable convex `g` are global minimizers. -/
theorem mem_realMinimizers_of_gradient_eq_zero {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    {x_star : EuclideanSpace ℝ (Fin d)} (hgrad : gradient g x_star = 0) :
    x_star ∈ realMinimizers g := mem_realMinimizers_iff.2 fun y ↦ by
  simpa [hgrad] using
    hg_conv.add_inner_le_of_hasFDerivAt (hg_diff x_star).hasGradientAt.hasFDerivAt y
/-- A common global minimizer of every client objective `f i` minimizes `empiricalObj f`. -/
theorem mem_realMinimizers_empiricalObj {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x_star ∈ realMinimizers (f i)) :
    x_star ∈ realMinimizers (empiricalObj f) := mem_realMinimizers_iff.2 fun y ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mem_realMinimizers_iff.1 (hx i) y)
    (by positivity)
/-- Unprojected stochastic broximal trajectory `x (k + 1) ∈ realBrox (f (ξ k)) (t k) (x k)`. -/
def IsUnprojectedStochasticBPMSeq {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℕ → ℝ) (ξ : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ realBrox (f (ξ k)) (t k) (x k)
theorem isUnprojectedStochasticBPMSeq_def {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℕ → ℝ) (ξ : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsUnprojectedStochasticBPMSeq f t ξ x = ∀ k, x (k + 1) ∈ realBrox (f (ξ k)) (t k) (x k) := rfl
@[simp, grind =] theorem isUnprojectedStochasticBPMSeq_iff {n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ} {ξ : ℕ → Fin n}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsUnprojectedStochasticBPMSeq f t ξ x ↔ ∀ k, x (k + 1) ∈ realBrox (f (ξ k)) (t k) (x k) := by
  rfl
/-- Lower semicontinuous real objectives attain their minimum on `closedBall x t` for `0 ≤ t`. -/
theorem nonempty_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_lsc : LowerSemicontinuous g)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) : (realBrox g t x).Nonempty := by
  rw [← brox_erealOfReal]; exact brox_nonempty (lowerSemicontinuous_erealOfReal hg_lsc) ht x
/-- For lower semicontinuous `g : ℝ^d → ℝ`, `realBrox g t x` is closed. -/
theorem isClosed_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_lsc : LowerSemicontinuous g)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : IsClosed (realBrox g t x) := by
  have hset : realBrox g t x = closedBall x t ∩ ⋂ z ∈ closedBall x t, {u | g u ≤ g z} := by
    ext u; simp [mem_realBrox_iff]
  exact hset ▸ isClosed_closedBall.inter (isClosed_biInter fun z _ ↦ hg_lsc.isClosed_preimage (g z))
/-- For lower semicontinuous `g : ℝ^d → ℝ`, `realBrox g t x` is compact. -/
theorem isCompact_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_lsc : LowerSemicontinuous g)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : IsCompact (realBrox g t x) :=
  (isCompact_closedBall x t).of_isClosed_subset (isClosed_realBrox hg_lsc t x) fun _ hu ↦ hu.1
/-- For convex `g : ℝ^d → ℝ`, `realBrox g t x` is convex. -/
theorem convex_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (realBrox g t x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_realBrox_iff] at hu₁ hu₂ ⊢
  refine ⟨convex_closedBall x t hu₁.1 hu₂.1 ha hb hab, fun z hz ↦ ?_⟩
  calc g (a • u₁ + b • u₂) ≤ a * g u₁ + b * g u₂ := hg_conv.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    _ ≤ a * g z + b * g z := add_le_add (mul_le_mul_of_nonneg_left (hu₁.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hu₂.2 z hz) hb)
    _ = g z := by rw [← add_mul, hab, one_mul]
/-- For convex `g : ℝ^d → ℝ`, the global minimizer set `realMinimizers g` is convex. -/
theorem convex_realMinimizers {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) : Convex ℝ (realMinimizers g) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_realMinimizers_iff] at hu₁ hu₂ ⊢; intro z
  calc g (a • u₁ + b • u₂) ≤ a * g u₁ + b * g u₂ := hg_conv.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    _ ≤ a * g z + b * g z :=
      add_le_add (mul_le_mul_of_nonneg_left (hu₁ z) ha) (mul_le_mul_of_nonneg_left (hu₂ z) hb)
    _ = g z := by rw [← add_mul, hab, one_mul]
/-- Unique nearest-point existence in `realBrox g t x` for LSC convex `g` and `0 ≤ t`. -/
theorem existsUnique_mem_nearestPts_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_conv : ConvexOn ℝ Set.univ g) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : ∃! z, z ∈ VariationalAnalysis.nearestPts (realBrox g t x) x :=
  VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    (nonempty_realBrox hg_lsc ht x) (isClosed_realBrox hg_lsc t x) (convex_realBrox hg_conv t x) x
/-- Single-valued Euclidean metric projection selector onto `S : Set (EuclideanSpace ℝ (Fin d))`. -/
def metricProj (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  @dite _ (VariationalAnalysis.nearestPts S x).Nonempty (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x)
theorem metricProj_def (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    metricProj S x = @dite _ (VariationalAnalysis.nearestPts S x).Nonempty
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x) := rfl
/-- On any nonempty closed set `S ⊆ ℝ^d`, `metricProj S x ∈ VariationalAnalysis.nearestPts S x`. -/
theorem metricProj_mem_nearestPts {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (x : EuclideanSpace ℝ (Fin d)) :
    metricProj S x ∈ VariationalAnalysis.nearestPts S x := by
  have hne := VariationalAnalysis.nonempty_nearestPts_of_isClosed hSne hScl x
  rw [metricProj_def, dite_eq_left_of_eq_true (eq_true hne)]; exact hne.choose_spec
/-- Uniqueness characterization of `metricProj S x` on nonempty closed convex sets `S ⊆ ℝ^d`. -/
theorem eq_metricProj_iff_mem_nearestPts {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    {x y : EuclideanSpace ℝ (Fin d)} :
    y = metricProj S x ↔ y ∈ VariationalAnalysis.nearestPts S x :=
  have hmem := metricProj_mem_nearestPts hSne hScl x
  ⟨fun hy ↦ hy ▸ hmem,
    fun hy ↦ VariationalAnalysis.subsingleton_nearestPts_of_convex hSconv x hy hmem⟩
@[simp] theorem metricProj_singleton (y x : EuclideanSpace ℝ (Fin d)) :
    metricProj ({y} : Set (EuclideanSpace ℝ (Fin d))) x = y := ((eq_metricProj_iff_mem_nearestPts
  (singleton_nonempty y) isClosed_singleton (convex_singleton y)).2 (by simp)).symm
/-- Single iteration map `x ↦ Π(x, brox_g^t(x))` of the Stochastic Ball-Proximal Point Method. -/
def sbpmStep (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := metricProj (realBrox g t x) x
theorem sbpmStep_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : sbpmStep g t x = metricProj (realBrox g t x) x := rfl
/-- Nearest-point membership `sbpmStep g t x ∈ nearestPts (realBrox g t x) x` for LSC `g`. -/
theorem sbpmStep_mem_nearestPts_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lsc : LowerSemicontinuous g) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    sbpmStep g t x ∈ VariationalAnalysis.nearestPts (realBrox g t x) x :=
  metricProj_mem_nearestPts (nonempty_realBrox hg_lsc ht x) (isClosed_realBrox hg_lsc t x) x
/-- For lower semicontinuous `g` and `0 ≤ t`, `sbpmStep g t x ∈ realBrox g t x`. -/
theorem sbpmStep_mem_realBrox {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lsc : LowerSemicontinuous g) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    sbpmStep g t x ∈ realBrox g t x := (sbpmStep_mem_nearestPts_realBrox hg_lsc ht x).1

/-- Infinite-horizon `SBPM` trajectory `x_0 = x₀`, `x_{k+1} = sbpmStep (f (ξ k)) t x_k`. -/
def sbpmRun {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin n) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => sbpmStep (f (ξ k)) t (sbpmRun f t x₀ ξ k)
@[simp, grind =] theorem sbpmRun_zero {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin n) : sbpmRun f t x₀ ξ 0 = x₀ := rfl
@[simp, grind =] theorem sbpmRun_succ {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin n) (k : ℕ) :
    sbpmRun f t x₀ ξ (k + 1) = sbpmStep (f (ξ k)) t (sbpmRun f t x₀ ξ k) := rfl
/-- Causality of `sbpmRun`: the `k`-th iterate depends only on draws `ξ 0, ..., ξ (k - 1)`. -/
theorem sbpmRun_congr {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ξ₁ ξ₂ : ℕ → Fin n} {k : ℕ} (hξ : ∀ j < k, ξ₁ j = ξ₂ j) :
    sbpmRun f t x₀ ξ₁ k = sbpmRun f t x₀ ξ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sbpmRun_succ, sbpmRun_succ, hξ k (Nat.lt_succ_self k),
      ih fun j hj ↦ hξ j (Nat.lt_succ_of_lt hj)]
/-- Periodic extension of `ξ : Fin K → Fin n` (`K ≥ 1`) agreeing with `ξ` on `{0, ..., K - 1}`. -/
def sbpmExtendDraws {K n : ℕ} (hK : 0 < K) (ξ : Fin K → Fin n) (m : ℕ) : Fin n :=
  ξ ⟨m % K, Nat.mod_lt m hK⟩
theorem sbpmExtendDraws_def {K n : ℕ} (hK : 0 < K) (ξ : Fin K → Fin n) (m : ℕ) :
    sbpmExtendDraws hK ξ m = ξ ⟨m % K, Nat.mod_lt m hK⟩ := rfl
@[simp, grind =] theorem sbpmExtendDraws_coe {K n : ℕ} (hK : 0 < K) (ξ : Fin K → Fin n)
    (j : Fin K) : sbpmExtendDraws hK ξ j = ξ j := by simp [sbpmExtendDraws, Nat.mod_eq_of_lt j.2]
end SetupAndProjection

section ProjectionLemma
variable {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Projection lemma: whenever `closedBall x t ∩ realMinimizers g` is nonempty for LSC convex `g`,
`realBrox g t x = closedBall x t ∩ realMinimizers g` and `sbpmStep g t x` equals both
`metricProj (closedBall x t ∩ realMinimizers g) x` and `metricProj (realMinimizers g) x`. -/
theorem sbpmStep_eq_metricProj_inter_and_minimizers (hg_lsc : LowerSemicontinuous g)
    (hg_conv : ConvexOn ℝ Set.univ g) {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinter : (closedBall x t ∩ realMinimizers g).Nonempty) :
    realBrox g t x = closedBall x t ∩ realMinimizers g ∧
      sbpmStep g t x = metricProj (closedBall x t ∩ realMinimizers g) x ∧
      sbpmStep g t x = metricProj (realMinimizers g) x := by
  have hbrox : realBrox g t x = closedBall x t ∩ realMinimizers g := by
    rw [← brox_erealOfReal, ← minimizers_erealOfReal]
    exact brox_eq_closedBall_inter_minimizers (minimizers_erealOfReal g ▸ hinter)
  refine ⟨hbrox, by rw [sbpmStep_def, hbrox], ?_⟩; obtain ⟨z₀, hz₀_ball, hz₀_min⟩ := hinter
  have ht : 0 ≤ t := dist_nonneg.trans (mem_closedBall.1 hz₀_ball)
  have hu_brox := hbrox ▸ sbpmStep_mem_realBrox hg_lsc ht x
  have hu'_near := metricProj_mem_nearestPts ⟨z₀, hz₀_min⟩ (isClosed_realMinimizers hg_lsc) x
  have hu'_ball : metricProj (realMinimizers g) x ∈ closedBall x t := by
    rw [mem_closedBall, dist_comm]
    exact (hu'_near.2 (sbpmStep g t x) hu_brox.2).trans
      (dist_comm x (sbpmStep g t x) ▸ mem_closedBall.1 hu_brox.1)
  exact ((eq_metricProj_iff_mem_nearestPts (nonempty_realBrox hg_lsc ht x)
    (isClosed_realBrox hg_lsc t x) (convex_realBrox hg_conv t x)).2
    ⟨hbrox ▸ ⟨hu'_ball, hu'_near.1⟩, fun w hw ↦ hu'_near.2 w ((hbrox ▸ hw).2)⟩).symm

/-- Singleton boundary step `realBrox g t x = {sbpmStep g t x}` and `‖x - sbpmStep g t x‖ = t`
when `closedBall x t ∩ realMinimizers g = ∅` and `0 ≤ t`. -/
theorem sbpmStep_eq_of_inter_empty (hg_lsc : LowerSemicontinuous g)
    (hg_conv : ConvexOn ℝ Set.univ g) {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin d)}
    (hempty : closedBall x t ∩ realMinimizers g = ∅) :
    realBrox g t x = {sbpmStep g t x} ∧ ‖x - sbpmStep g t x‖ = t := by
  obtain ⟨⟨u₀, hu₀, huniq⟩, hnorm⟩ := existsUnique_mem_brox_and_norm_sub_eq
    (isProperPotential_erealOfReal g) (lowerSemicontinuous_erealOfReal hg_lsc)
    (convex_epigraph_erealOfReal_iff.2 hg_conv) (by simp) ht (minimizers_erealOfReal g ▸ hempty)
  have hsing : realBrox g t x = {u₀} := by
    ext u; rw [← brox_erealOfReal, mem_singleton_iff]; exact ⟨huniq u, fun h ↦ h ▸ hu₀⟩
  have hstep : sbpmStep g t x = u₀ := by rw [sbpmStep_def, hsing, metricProj_singleton]
  exact ⟨hstep.symm ▸ hsing, hstep.symm ▸ hnorm u₀ hu₀⟩

/-- Two-branch piecewise characterization of `sbpmStep`. -/
theorem sbpmStep_piecewise (hg_lsc : LowerSemicontinuous g) (hg_conv : ConvexOn ℝ Set.univ g)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (closedBall x t ∩ realMinimizers g = ∅ ∧
        realBrox g t x = {sbpmStep g t x} ∧ ‖x - sbpmStep g t x‖ = t) ∨
      ((closedBall x t ∩ realMinimizers g).Nonempty ∧
        sbpmStep g t x = metricProj (realMinimizers g) x ∧ sbpmStep g t x ∈ realBrox g t x) :=
  (closedBall x t ∩ realMinimizers g).eq_empty_or_nonempty.imp
    (fun hemp ↦ ⟨hemp, sbpmStep_eq_of_inter_empty hg_lsc hg_conv ht hemp⟩)
    (fun hne ↦ ⟨hne, (sbpmStep_eq_metricProj_inter_and_minimizers hg_lsc hg_conv hne).2.2,
      sbpmStep_mem_realBrox hg_lsc ht x⟩)
end ProjectionLemma

section DescentLemmas
variable {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Nonnegative optimality multiplier `c_t(x) = ‖gradient g (sbpmStep g t x)‖ / t`. -/
def sbpmMultiplier (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖gradient g (sbpmStep g t x)‖ / t
theorem sbpmMultiplier_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : sbpmMultiplier g t x = ‖gradient g (sbpmStep g t x)‖ / t := rfl
/-- For `0 ≤ t`, `sbpmMultiplier g t x` is nonnegative. -/
theorem sbpmMultiplier_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sbpmMultiplier g t x := div_nonneg (norm_nonneg _) ht
/-- Boundary step length `‖x - sbpmStep g t x‖ = t` when `sbpmStep g t x ∉ realMinimizers g`. -/
theorem norm_sub_sbpmStep_eq_of_notMem_realMinimizers (hg_diff : Differentiable ℝ g)
    (hg_conv : ConvexOn ℝ Set.univ g) {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin d)}
    (hnot : sbpmStep g t x ∉ realMinimizers g) : ‖x - sbpmStep g t x‖ = t := by
  have hg_lsc := hg_diff.continuous.lowerSemicontinuous
  exact (sbpmStep_eq_of_inter_empty hg_lsc hg_conv ht (eq_empty_iff_forall_notMem.2 fun z hz ↦ hnot
    (((sbpmStep_eq_metricProj_inter_and_minimizers hg_lsc hg_conv ⟨z, hz⟩).1 ▸
      sbpmStep_mem_realBrox hg_lsc ht x).2))).2
private lemma gradient_eq_zero_of_mem_realMinimizers {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realMinimizers g) : gradient g u = 0 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal g) u :=
    (mem_subdifferential_iff _).2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun y ↦ by simpa using mem_realMinimizers_iff.1 hu y⟩
  rwa [subdifferential_erealOfReal_eq_singleton_gradient hg_diff hg_conv u,
    mem_singleton_iff, eq_comm] at hzero

/-- First-order optimality identity `gradient g (sbpmStep g t x) = sbpmMultiplier g t x • (x - u)`
for differentiable convex `g` and `0 < t`. -/
theorem gradient_sbpmStep_eq_smul (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    gradient g (sbpmStep g t x) = sbpmMultiplier g t x • (x - sbpmStep g t x) := by
  let u := sbpmStep g t x
  by_cases hu_min : u ∈ realMinimizers g
  · have h0 := gradient_eq_zero_of_mem_realMinimizers hg_diff hg_conv hu_min
    change gradient g u = sbpmMultiplier g t x • (x - u); simp [sbpmMultiplier_def, h0, u]
  · obtain ⟨c, hc, hsub, _⟩ := exists_nonneg_realBrox_le hg_conv ht
      (sbpmStep_mem_realBrox hg_diff.continuous.lowerSemicontinuous ht.le x)
    rw [subdifferential_erealOfReal_eq_singleton_gradient hg_diff hg_conv u,
      mem_singleton_iff] at hsub
    have hnorm := norm_sub_sbpmStep_eq_of_notMem_realMinimizers hg_diff hg_conv ht.le hu_min
    have hc_eq : sbpmMultiplier g t x = c := by
      rw [sbpmMultiplier_def]; change ‖gradient g u‖ / t = c
      rw [← hsub, norm_smul, Real.norm_of_nonneg hc, hnorm, mul_div_cancel_right₀ c ht.ne']
    change gradient g u = sbpmMultiplier g t x • (x - u); rw [hc_eq, hsub]
/-- Optimality test `sbpmMultiplier g t x = 0 ↔ sbpmStep g t x ∈ realMinimizers g` (`0 < t`). -/
theorem sbpmMultiplier_eq_zero_iff_mem_realMinimizers (hg_diff : Differentiable ℝ g)
    (hg_conv : ConvexOn ℝ Set.univ g) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    sbpmMultiplier g t x = 0 ↔ sbpmStep g t x ∈ realMinimizers g := by
  rw [sbpmMultiplier_def, div_eq_zero_iff, or_iff_left ht.ne', norm_eq_zero]
  exact ⟨mem_realMinimizers_of_gradient_eq_zero hg_diff hg_conv,
    gradient_eq_zero_of_mem_realMinimizers hg_diff hg_conv⟩

/-- Descent lemma I for differentiable convex `g`, `0 < t`, and `x_star ∈ realMinimizers g`. -/
theorem sbpm_descent_one (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers g) :
    -sbpmMultiplier g t x * ⟪sbpmStep g t x - x_star, x - sbpmStep g t x⟫ ≤
        g x_star - g (sbpmStep g t x) ∧
      0 ≤ ⟪sbpmStep g t x - x_star, x - sbpmStep g t x⟫ := by
  let u := sbpmStep g t x
  have hconv := hg_conv.add_inner_le_of_hasFDerivAt (hg_diff u).hasGradientAt.hasFDerivAt x_star
  have hinner_eq : ⟪gradient g u, x_star - u⟫ = -sbpmMultiplier g t x * ⟪u - x_star, x - u⟫ := by
    change ⟪gradient g (sbpmStep g t x), x_star - u⟫ = _
    rw [gradient_sbpmStep_eq_smul hg_diff hg_conv ht x, real_inner_smul_left,
      show x_star - u = -(u - x_star) by abel, inner_neg_right, real_inner_comm (x - u)]; ring
  refine ⟨by linarith, ?_⟩
  rcases (sbpmMultiplier_nonneg (g := g) ht.le x).eq_or_lt with hc0 | hc_pos
  · have hu_min := (sbpmMultiplier_eq_zero_iff_mem_realMinimizers hg_diff hg_conv ht x).1 hc0.symm
    have hg_lsc := hg_diff.continuous.lowerSemicontinuous
    have hinter : (closedBall x t ∩ realMinimizers g).Nonempty :=
      ⟨u, (sbpmStep_mem_realBrox hg_lsc ht.le x).1, hu_min⟩
    have hnear := (sbpmStep_eq_metricProj_inter_and_minimizers hg_lsc hg_conv hinter).2.2 ▸
      metricProj_mem_nearestPts ⟨x_star, hx_star⟩ (isClosed_realMinimizers hg_lsc) x
    have hvi := ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex
      (convex_realMinimizers hg_conv)).1 hnear).2 x_star hx_star
    rw [show x_star - sbpmStep g t x = -(sbpmStep g t x - x_star) by abel,
      inner_neg_right, real_inner_comm] at hvi; linarith
  · have hmin_le := sub_nonpos.2 (mem_realMinimizers_iff.1 hx_star u)
    by_contra hneg; push Not at hneg; nlinarith
private lemma norm_sub_sq_three_pt {d : ℕ} (x u x_star : EuclideanSpace ℝ (Fin d)) :
    ‖u - x_star‖ ^ 2 = ‖x - x_star‖ ^ 2 - ‖x - u‖ ^ 2 - 2 * ⟪u - x_star, x - u⟫ := by
  have h := norm_sub_sq_real (x - x_star) (x - u)
  rw [show (x - x_star) - (x - u) = u - x_star by abel] at h
  have h2 : ⟪x - x_star, x - u⟫ = ⟪u - x_star, x - u⟫ + ‖x - u‖ ^ 2 := by
    rw [show x - x_star = (u - x_star) + (x - u) by abel, inner_add_left,
      real_inner_self_eq_norm_sq]
  linarith
/-- Fejér-type distance non-increase of `sbpmStep` toward any `x_star ∈ realMinimizers g`. -/
theorem sbpm_norm_sub_le (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : x_star ∈ realMinimizers g) : ‖sbpmStep g t x - x_star‖ ≤ ‖x - x_star‖ := by
  let u := sbpmStep g t x
  have hsq : ‖u - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 := by
    nlinarith [norm_sub_sq_three_pt x u x_star, (sbpm_descent_one hg_diff hg_conv ht x hx_star).2,
      sq_nonneg ‖x - u‖]
  by_contra hgt; push Not at hgt; nlinarith [norm_nonneg (u - x_star), norm_nonneg (x - x_star)]
/-- Un-divided smoothness descent bound for `sbpmStep` valid for all `L ≥ 0`. -/
theorem sbpm_sub_le_mul_norm_sub_sq (hg_conv : ConvexOn ℝ Set.univ g) {L : ℝ}
    (hg_smooth : TauCeti.HasLipschitzGrad L g (gradient g)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    g x - g (sbpmStep g t x) ≤ (L / 2 + sbpmMultiplier g t x) * ‖x - sbpmStep g t x‖ ^ 2 := by
  let u := sbpmStep g t x
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  have hquad := hg_smooth.apply_le_add_inner_add_div_norm_sq u x
  have hinner : ⟪gradient g u, x - u⟫ = sbpmMultiplier g t x * ‖x - u‖ ^ 2 := by
    change ⟪gradient g (sbpmStep g t x), x - u⟫ = _
    rw [gradient_sbpmStep_eq_smul hg_diff hg_conv ht x, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  linarith
/-- Descent lemma II for convex `L`-smooth `g` (`0 < L`) and `0 < t`. -/
theorem sbpm_descent_two (hg_conv : ConvexOn ℝ Set.univ g) {L : ℝ} (hL : 0 < L)
    (hg_smooth : TauCeti.HasLipschitzGrad L g (gradient g)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / (L / 2 + sbpmMultiplier g t x)) * (g x - g (sbpmStep g t x)) ≤
      ‖x - sbpmStep g t x‖ ^ 2 := by
  rw [one_div, inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg (half_pos hL)
    (sbpmMultiplier_nonneg ht.le x))]
  exact sbpm_sub_le_mul_norm_sub_sq hg_conv hg_smooth ht x
/-- Descent lemma III for convex `L`-smooth `g` (`0 < L`) and `0 < t`. -/
theorem sbpm_descent_three (hg_conv : ConvexOn ℝ Set.univ g) {L : ℝ} (hL : 0 < L)
    (hg_smooth : TauCeti.HasLipschitzGrad L g (gradient g)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : x_star ∈ realMinimizers g) : ‖sbpmStep g t x - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 - (1 / (L / 2 + sbpmMultiplier g t x)) * (g x - g x_star) := by
  let u := sbpmStep g t x; let c := sbpmMultiplier g t x
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  have hdecomp := norm_sub_sq_three_pt x u x_star
  have hd2 := sbpm_descent_two hg_conv hL hg_smooth ht x
  obtain ⟨hd1, hinner_nn⟩ := sbpm_descent_one hg_diff hg_conv ht x hx_star
  have hden := add_pos_of_pos_of_nonneg (half_pos hL) (sbpmMultiplier_nonneg (g := g) ht.le x)
  rcases (sbpmMultiplier_nonneg (g := g) ht.le x).eq_or_lt with hc0 | hc_pos
  · have hu_min := (sbpmMultiplier_eq_zero_iff_mem_realMinimizers hg_diff hg_conv ht x).1 hc0.symm
    have hgu_eq := (apply_eq_realOptVal_of_mem_realMinimizers hu_min).trans
      (apply_eq_realOptVal_of_mem_realMinimizers hx_star).symm
    change ‖u - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 - (1 / (L / 2 + c)) * (g x - g x_star)
    rw [← hgu_eq]; linarith
  · have h2c : (2 / c) * (g u - g x_star) ≤ 2 * ⟪u - x_star, x - u⟫ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      change 2 * (g u - g x_star) ≤ 2 * ⟪u - x_star, x - u⟫ * c; linarith
    have hcoef : 1 / (L / 2 + c) ≤ 2 / c := by rw [div_le_div_iff₀ hden hc_pos]; linarith
    have hterm2 := (mul_le_mul_of_nonneg_right hcoef
      (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star u))).trans h2c
    change ‖u - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 - (1 / (L / 2 + c)) * (g x - g x_star); linarith
/-- Quadratic upper bound `sbpmMultiplier g t x ≤ L * ‖x - x_star‖ ^ 2 / (2 * t ^ 2)`. -/
theorem sbpmMultiplier_le (hg_conv : ConvexOn ℝ Set.univ g) {L : ℝ}
    (hg_smooth : TauCeti.HasLipschitzGrad L g (gradient g)) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : x_star ∈ realMinimizers g) :
    sbpmMultiplier g t x ≤ L * ‖x - x_star‖ ^ 2 / (2 * t ^ 2) := by
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  rcases (sbpmMultiplier_nonneg (g := g) ht.le x).eq_or_lt with hc0 | hc_pos
  · rw [← hc0]; exact div_nonneg (mul_nonneg hg_smooth.nonneg (sq_nonneg _)) (by positivity)
  · let u := sbpmStep g t x
    have hu_not : u ∉ realMinimizers g := fun hu_min ↦
      hc_pos.ne' ((sbpmMultiplier_eq_zero_iff_mem_realMinimizers hg_diff hg_conv ht x).2 hu_min)
    have hnorm := norm_sub_sbpmStep_eq_of_notMem_realMinimizers hg_diff hg_conv ht.le hu_not
    have hsupp := hg_conv.add_inner_le_of_hasFDerivAt (hg_smooth.hasFDerivAt u) x
    have hinner : ⟪gradient g u, x - u⟫ = sbpmMultiplier g t x * t ^ 2 := by
      change ⟪gradient g (sbpmStep g t x), x - u⟫ = _
      rw [gradient_sbpmStep_eq_smul hg_diff hg_conv ht x, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm]
    have hgu_ge := mem_realMinimizers_iff.1 hx_star u
    have hquad := hg_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hx_star x
    rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2)]; nlinarith
end DescentLemmas

section ConvergenceRate
/-- Joint uniform `PMF` over iterate index `Fin K` and `K` client draws `Fin K → Fin n`. -/
def sbpmSamplePMF {K n : ℕ} (hK : 0 < K) (hn : 0 < n) : PMF (Fin K × (Fin K → Fin n)) :=
  PMF.ofFintype (fun _ ↦ ((K * n ^ K : ℕ) : ℝ≥0∞)⁻¹) (by
    have hcard : Fintype.card (Fin K × (Fin K → Fin n)) = K * n ^ K := by
      simp [Fintype.card_prod, Fintype.card_pi]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.mul_pos hK (Nat.pow_pos hn)).ne')
      (ENNReal.natCast_ne_top _))
@[simp, grind =] theorem sbpmSamplePMF_apply {K n : ℕ} (hK : 0 < K) (hn : 0 < n)
    (ω : Fin K × (Fin K → Fin n)) : sbpmSamplePMF hK hn ω = ((K * n ^ K : ℕ) : ℝ≥0∞)⁻¹ := rfl
/-- Deterministic pathwise bound `‖sbpmRun f t x₀ ξ k - x_star‖ ≤ ‖x₀ - x_star‖`. -/
theorem sbpmRun_norm_sub_le_init {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ∀ i, Differentiable ℝ (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {t : ℝ} (ht : 0 < t) (x₀ : EuclideanSpace ℝ (Fin d)) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : ∀ i, x_star ∈ realMinimizers (f i)) (ξ : ℕ → Fin n) (k : ℕ) :
    ‖sbpmRun f t x₀ ξ k - x_star‖ ≤ ‖x₀ - x_star‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (sbpm_norm_sub_le (hf_diff (ξ k)) (hf_conv (ξ k)) ht (sbpmRun f t x₀ ξ k)
      (hx_star (ξ k))).trans ih
private lemma sum_fin_nat_telescope (ψ : ℕ → ℝ) (K : ℕ) :
    ∑ k : Fin K, (ψ k.1 - ψ (k.1 + 1)) = ψ 0 - ψ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
private lemma sum_empiricalObj_sbpmRun_eq {d n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x₀ x_star : EuclideanSpace ℝ (Fin d))
    (k : Fin K) : ∑ ξ : Fin K → Fin n,
        (empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - empiricalObj f x_star) =
      ∑ ξ : Fin K → Fin n,
        (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star) := by
  let e := Equiv.funSplitAt k (Fin n); let i₀ : Fin n := ⟨0, hn⟩
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hx_eq : ∀ i : Fin n, sbpmRun f t x₀ (sbpmExtendDraws hK (e.symm (i, η))) k =
      sbpmRun f t x₀ (sbpmExtendDraws hK (e.symm (i₀, η))) k := fun i ↦
    sbpmRun_congr f t x₀ fun m hm ↦ by
      let j : Fin K := ⟨m, hm.trans k.2⟩; have hjk : j ≠ k := Fin.ne_of_lt hm
      change sbpmExtendDraws hK (e.symm (i, η)) j = sbpmExtendDraws hK (e.symm (i₀, η)) j
      simp [e, hjk]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hlhs : ∑ i : Fin n,
      (empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK (e.symm (i, η))) k) -
        empiricalObj f x_star) =
      ∑ j : Fin n, (f j (sbpmRun f t x₀ (sbpmExtendDraws hK (e.symm (i₀, η))) k) - f j x_star) := by
    simp only [hx_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      empiricalObj_apply, ← mul_sub, ← Finset.sum_sub_distrib]; field_simp [hn_ne]
  exact hlhs.trans (Finset.sum_congr rfl fun j _ ↦ by
    rw [hx_eq j, show e.symm (j, η) k = j by simp [e]]).symm

/-- Expected `O(1 / K)` suboptimality guarantee of constant-radius `SBPM` (`PMF` formulation). -/
theorem sbpm_expected_suboptimality_le {d n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))) {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin d)) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : ∀ i, gradient (f i) x_star = 0) :
    let Lmax := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hn)) L
    (∑ ω : Fin K × (Fin K → Fin n),
        (sbpmSamplePMF hK hn ω).toReal *
          empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK ω.2) ω.1)) - empiricalObj f x_star ≤
      Lmax * (1 + ‖x₀ - x_star‖ ^ 2 / t ^ 2) * (‖x₀ - x_star‖ ^ 2 / (2 * (K : ℝ))) := by
  intro Lmax
  have hf_diff : ∀ i, Differentiable ℝ (f i) :=
    fun i z ↦ ((hf_smooth i).hasFDerivAt z).differentiableAt
  have hx_min : ∀ i, x_star ∈ realMinimizers (f i) :=
    fun i ↦ mem_realMinimizers_of_gradient_eq_zero (hf_diff i) (hf_conv i) (hx_star i)
  have hL_le : ∀ i, L i ≤ Lmax := fun i ↦ Finset.le_sup' L (Finset.mem_univ i)
  have hLmax_nn : 0 ≤ Lmax := ((hf_smooth ⟨0, hn⟩).nonneg).trans (hL_le ⟨0, hn⟩)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hN_pos : 0 < (K : ℝ) * (n : ℝ) ^ K := mul_pos hK_pos (pow_pos hn_pos K)
  have hlhs_eq : (∑ ω : Fin K × (Fin K → Fin n),
        (sbpmSamplePMF hK hn ω).toReal *
          empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK ω.2) ω.1)) - empiricalObj f x_star =
      (1 / ((K : ℝ) * (n : ℝ) ^ K)) * ∑ k : Fin K, ∑ ξ : Fin K → Fin n,
          (empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - empiricalObj f x_star) := by
    have hp : ∀ ω, (sbpmSamplePMF hK hn ω).toReal = 1 / ((K : ℝ) * (n : ℝ) ^ K) := fun _ ↦ by
      simp [ENNReal.toReal_inv, one_div]
    simp_rw [hp, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hconst : ∑ _k : Fin K, ∑ _ξ : Fin K → Fin n, empiricalObj f x_star =
        ((K : ℝ) * (n : ℝ) ^ K) * empiricalObj f x_star := by
      simp [Finset.sum_const, Fintype.card_pi, nsmul_eq_mul, mul_assoc]
    simp_rw [Finset.sum_sub_distrib, hconst]; field_simp [hN_pos.ne']
  rw [hlhs_eq]; rcases hLmax_nn.eq_or_lt with hL0 | hLmax_pos
  · have hf_const : ∀ i z, f i z = f i x_star := fun i z ↦ by
      have hLi : L i = 0 := le_antisymm ((hL_le i).trans_eq hL0.symm) (hf_smooth i).nonneg
      have hup := (hf_smooth i).sub_le_half_mul_norm_sub_sq_of_isMin (hx_min i) z
      rw [hLi, zero_div, zero_mul] at hup
      exact le_antisymm (by linarith) (mem_realMinimizers_iff.1 (hx_min i) z)
    have hemp_const : ∀ z, empiricalObj f z = empiricalObj f x_star := fun z ↦ by
      simp [empiricalObj_apply, hf_const]
    simp_rw [hemp_const, sub_self]; simp [← hL0]
  · set C : ℝ := Lmax / 2 + Lmax * ‖x₀ - x_star‖ ^ 2 / (2 * t ^ 2) with hC_def
    have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (half_pos hLmax_pos) (by positivity)
    have hsmooth_max : ∀ i, TauCeti.HasLipschitzGrad Lmax (f i) (gradient (f i)) :=
      fun i ↦ (hf_smooth i).mono (hL_le i)
    have hstep_bound : ∀ (ξ : Fin K → Fin n) (k : Fin K),
        (1 / C) * (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star) ≤
          ‖sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k.1 - x_star‖ ^ 2 -
            ‖sbpmRun f t x₀ (sbpmExtendDraws hK ξ) (k.1 + 1) - x_star‖ ^ 2 := fun ξ k ↦ by
      let xk := sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k
      have hd3 := sbpm_descent_three (hf_conv (ξ k)) hLmax_pos (hsmooth_max (ξ k)) ht xk (hx_min _)
      have hdist_le :=
        sbpmRun_norm_sub_le_init hf_diff hf_conv ht x₀ hx_min (sbpmExtendDraws hK ξ) k
      have hc_le : sbpmMultiplier (f (ξ k)) t xk ≤ Lmax * ‖x₀ - x_star‖ ^ 2 / (2 * t ^ 2) :=
        (sbpmMultiplier_le (hf_conv (ξ k)) (hsmooth_max (ξ k)) ht xk (hx_min (ξ k))).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2) hLmax_pos.le) (by positivity))
      have hcoef : 1 / C ≤ 1 / (Lmax / 2 + sbpmMultiplier (f (ξ k)) t xk) :=
        one_div_le_one_div_of_le
          (add_pos_of_pos_of_nonneg (half_pos hLmax_pos) (sbpmMultiplier_nonneg ht.le xk))
          (by rw [hC_def]; linarith)
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (sub_nonneg.2 (mem_realMinimizers_iff.1 (hx_min (ξ k)) xk))
      rw [sbpmRun_succ, sbpmExtendDraws_coe hK ξ k]; linarith
    have hsum_k : ∀ ξ : Fin K → Fin n, ∑ k : Fin K,
          (1 / C) * (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star) ≤
          ‖x₀ - x_star‖ ^ 2 := fun ξ ↦ by
      refine (Finset.sum_le_sum fun k _ ↦ hstep_bound ξ k).trans ?_
      rw [sum_fin_nat_telescope (fun m ↦ ‖sbpmRun f t x₀ (sbpmExtendDraws hK ξ) m - x_star‖ ^ 2) K,
        sbpmRun_zero]; linarith [sq_nonneg ‖sbpmRun f t x₀ (sbpmExtendDraws hK ξ) K - x_star‖]
    have hmart : ∑ k : Fin K, ∑ ξ : Fin K → Fin n,
          (empiricalObj f (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - empiricalObj f x_star) =
        ∑ ξ : Fin K → Fin n, ∑ k : Fin K,
          (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star) := by
      simp_rw [sum_empiricalObj_sbpmRun_eq hn hK f t x₀ x_star]; rw [Finset.sum_comm]
    have htotal : ∑ ξ : Fin K → Fin n, ∑ k : Fin K,
          (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star) ≤
        (n : ℝ) ^ K * (C * ‖x₀ - x_star‖ ^ 2) := by
      calc ∑ ξ : Fin K → Fin n, ∑ k : Fin K,
            (f (ξ k) (sbpmRun f t x₀ (sbpmExtendDraws hK ξ) k) - f (ξ k) x_star)
          ≤ ∑ _ξ : Fin K → Fin n, C * ‖x₀ - x_star‖ ^ 2 := Finset.sum_le_sum fun ξ _ ↦ by
            have h := mul_le_mul_of_nonneg_left (hsum_k ξ) hC_pos.le
            rwa [← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hC_pos.ne', one_mul] at h
        _ = (n : ℝ) ^ K * (C * ‖x₀ - x_star‖ ^ 2) := by
            simp [Finset.sum_const, Fintype.card_pi, nsmul_eq_mul]
    rw [hmart]
    refine (mul_le_mul_of_nonneg_left htotal (one_div_nonneg.2 hN_pos.le)).trans_eq ?_
    have hnK_ne : ((n : ℝ) ^ K) ≠ 0 := (pow_pos hn_pos K).ne'
    rw [hC_def]; field_simp [hK_pos.ne', hnK_ne, ht.ne']
end ConvergenceRate

section CounterexampleAndWitness
private def flatQuad1D (s : ℝ) : ℝ :=
  if s < -1 then (s + 1) ^ 2 / 2 else if s ≤ 1 then 0 else (s - 1) ^ 2 / 2
private def flatQuadDeriv1D (s : ℝ) : ℝ := if s < -1 then s + 1 else if s ≤ 1 then 0 else s - 1
private lemma flatQuad1D_sandwich (x y : ℝ) :
    0 ≤ flatQuad1D y - flatQuad1D x - flatQuadDeriv1D x * (y - x) ∧
      flatQuad1D y - flatQuad1D x - flatQuadDeriv1D x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [flatQuad1D, flatQuadDeriv1D]; split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (y - x), sq_nonneg (y + 1), sq_nonneg (y - 1)]
private lemma flatQuadDeriv1D_lipschitz (x y : ℝ) :
    |flatQuadDeriv1D x - flatQuadDeriv1D y| ≤ |x - y| := by
  rw [abs_le]; dsimp [flatQuadDeriv1D]
  split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
private lemma flatQuad1D_nonneg (s : ℝ) : 0 ≤ flatQuad1D s := by
  dsimp [flatQuad1D]; split_ifs <;> nlinarith [sq_nonneg (s + 1), sq_nonneg (s - 1)]
private lemma flatQuad1D_eq_zero_iff (s : ℝ) : flatQuad1D s = 0 ↔ s ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc]; dsimp [flatQuad1D]
  split_ifs <;> refine ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Two-client `1`-smooth convex objective family on `EuclideanSpace ℝ (Fin 2)` with overlapping
compact line-segment minimizer sets `[-1, 1] × {0}` (client `0`) and `[0, 2] × {0}` (client `1`). -/
def twoClientFlatQuad (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s := z 0 - if i = 0 then 0 else 1
  (if s < -1 then (s + 1) ^ 2 / 2 else if s ≤ 1 then 0 else (s - 1) ^ 2 / 2) + (z 1) ^ 2 / 2
theorem twoClientFlatQuad_def (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    twoClientFlatQuad i z = (let s := z 0 - if i = 0 then 0 else 1
      (if s < -1 then (s + 1) ^ 2 / 2 else if s ≤ 1 then 0 else (s - 1) ^ 2 / 2)) +
      (z 1) ^ 2 / 2 := rfl
private def shiftedFlatQuad2D (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  flatQuad1D (z 0 - c) + (z 1) ^ 2 / 2
private def shiftedFlatQuadGrad2D (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (flatQuadDeriv1D (z 0 - c)) + EuclideanSpace.single 1 (z 1)
private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
private lemma shiftedFlatQuad2D_sandwich (c : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ shiftedFlatQuad2D c y - shiftedFlatQuad2D c x - ⟪shiftedFlatQuadGrad2D c x, y - x⟫ ∧
      shiftedFlatQuad2D c y - shiftedFlatQuad2D c x - ⟪shiftedFlatQuadGrad2D c x, y - x⟫ ≤
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  obtain ⟨hlow, hupp⟩ := flatQuad1D_sandwich (x 0 - c) (y 0 - c)
  have hsub0 : (y 0 - c) - (x 0 - c) = (y - x) 0 := by simp
  have hinner : ⟪shiftedFlatQuadGrad2D c x, y - x⟫ =
      flatQuadDeriv1D (x 0 - c) * (y - x) 0 + x 1 * (y - x) 1 := by
    rw [shiftedFlatQuadGrad2D, inner_add_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]; simp
  rw [hinner, norm_sq_fin_two]; dsimp [shiftedFlatQuad2D]
  rw [hsub0] at hlow hupp; simp only [PiLp.sub_apply] at hlow hupp ⊢
  constructor <;> nlinarith [sq_nonneg (y 1 - x 1)]
private lemma hasGradientAt_shiftedFlatQuad2D (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (shiftedFlatQuad2D c) (shiftedFlatQuadGrad2D c x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < 2 * ε)] with y hy
  rw [mem_ball, dist_eq_norm] at hy; obtain ⟨hlow, hupp⟩ := shiftedFlatQuad2D_sandwich c x y
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]; nlinarith [norm_nonneg (y - x)]
private lemma convexOn_shiftedFlatQuad2D (c : ℝ) : ConvexOn ℝ Set.univ (shiftedFlatQuad2D c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := a • x + b • y
  have hxz := (shiftedFlatQuad2D_sandwich c z x).1; have hyz := (shiftedFlatQuad2D_sandwich c z y).1
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    dsimp [z]; rw [show a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
      (a * (1 - a) - b * a) • x + (b * (1 - b) - a * b) • y by module,
      show a * (1 - a) - b * a = a * (1 - (a + b)) by ring,
      show b * (1 - b) - a * b = b * (1 - (a + b)) by ring, hab]; simp
  have hinner : a * ⟪shiftedFlatQuadGrad2D c z, x - z⟫ +
      b * ⟪shiftedFlatQuadGrad2D c z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]; change shiftedFlatQuad2D c z ≤ _
  have hmul1 := mul_nonneg ha hxz; have hmul2 := mul_nonneg hb hyz
  have hsum : a * (shiftedFlatQuad2D c x - shiftedFlatQuad2D c z -
        ⟪shiftedFlatQuadGrad2D c z, x - z⟫) +
      b * (shiftedFlatQuad2D c y - shiftedFlatQuad2D c z - ⟪shiftedFlatQuadGrad2D c z, y - z⟫) =
      a * shiftedFlatQuad2D c x + b * shiftedFlatQuad2D c y - (a + b) * shiftedFlatQuad2D c z -
        (a * ⟪shiftedFlatQuadGrad2D c z, x - z⟫ + b * ⟪shiftedFlatQuadGrad2D c z, y - z⟫) := by ring
  rw [hab, one_mul, hinner, sub_zero] at hsum; linarith
private lemma hasLipschitzGrad_shiftedFlatQuad2D (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (shiftedFlatQuad2D c) (gradient (shiftedFlatQuad2D c)) := by
  have hgrad : gradient (shiftedFlatQuad2D c) = shiftedFlatQuadGrad2D c :=
    funext fun x ↦ (hasGradientAt_shiftedFlatQuad2D c x).gradient
  refine ⟨zero_le_one, fun x ↦ hgrad ▸
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_shiftedFlatQuad2D c x), fun x y ↦ ?_⟩
  rw [hgrad, one_mul]; have hlip := flatQuadDeriv1D_lipschitz (x 0 - c) (y 0 - c)
  rw [show (x 0 - c) - (y 0 - c) = x 0 - y 0 by ring] at hlip
  have hsq1 : (flatQuadDeriv1D (x 0 - c) - flatQuadDeriv1D (y 0 - c)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
  have hdiff_sq : ‖shiftedFlatQuadGrad2D c x - shiftedFlatQuadGrad2D c y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sq_fin_two, norm_sq_fin_two]
    have h0 : (shiftedFlatQuadGrad2D c x - shiftedFlatQuadGrad2D c y) 0 =
        flatQuadDeriv1D (x 0 - c) - flatQuadDeriv1D (y 0 - c) := by simp [shiftedFlatQuadGrad2D]
    have h1 : (shiftedFlatQuadGrad2D c x - shiftedFlatQuadGrad2D c y) 1 = x 1 - y 1 := by
      simp [shiftedFlatQuadGrad2D]
    rw [h0, h1]; simp only [PiLp.sub_apply]; linarith
  by_contra hgt; push Not at hgt
  nlinarith [norm_nonneg (shiftedFlatQuadGrad2D c x - shiftedFlatQuadGrad2D c y),
    norm_nonneg (x - y)]
private lemma realMinimizers_shiftedFlatQuad2D (c : ℝ) :
    realMinimizers (shiftedFlatQuad2D c) =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc (c - 1) (c + 1) ∧ z 1 = 0} := by
  let zc : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 c
  have hzc : shiftedFlatQuad2D c zc = 0 := by
    have hf0 : flatQuad1D 0 = 0 := (flatQuad1D_eq_zero_iff 0).2 ⟨by norm_num, by norm_num⟩
    rw [shiftedFlatQuad2D, show zc 0 - c = 0 by simp [zc],
      show zc 1 = 0 by simp [zc], hf0]; norm_num
  have hnn : ∀ w, 0 ≤ shiftedFlatQuad2D c w := fun w ↦
    add_nonneg (flatQuad1D_nonneg _) (div_nonneg (sq_nonneg _) zero_le_two)
  ext z; rw [mem_realMinimizers_iff, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, fun ⟨hz0, hz1⟩ y ↦ ?_⟩
  · have hle0 : shiftedFlatQuad2D c z ≤ 0 := hzc ▸ hz zc
    have hge0 := flatQuad1D_nonneg (z 0 - c); have hge1 : 0 ≤ (z 1) ^ 2 / 2 := by positivity
    have heq0 : flatQuad1D (z 0 - c) = 0 := by dsimp [shiftedFlatQuad2D] at hle0; linarith
    have heq1 : (z 1) ^ 2 = 0 := by dsimp [shiftedFlatQuad2D] at hle0; linarith
    obtain ⟨h1, h2⟩ := (flatQuad1D_eq_zero_iff (z 0 - c)).1 heq0
    exact ⟨⟨by linarith, by linarith⟩, sq_eq_zero_iff.1 heq1⟩
  · have hsub : z 0 - c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
    rw [shiftedFlatQuad2D, (flatQuad1D_eq_zero_iff _).2 hsub, hz1]; simp [hnn y]
private lemma twoClientFlatQuad_eq_shifted (i : Fin 2) :
    twoClientFlatQuad i = shiftedFlatQuad2D (if i = 0 then 0 else 1) := funext fun _ ↦ rfl
private lemma mem_closedBall_three_of_seg {z w : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hz : z 0 ∈ Icc a₁ b₁ ∧ z 1 = 0) (hw : w 0 ∈ Icc a₂ b₂ ∧ w 1 = 0)
    (h1 : b₂ - a₁ ≤ 3) (h2 : b₁ - a₂ ≤ 3) : w ∈ closedBall z 3 := by
  rw [mem_closedBall, dist_eq_norm]
  have hsq : ‖w - z‖ ^ 2 ≤ 3 ^ 2 := by
    rw [norm_sq_fin_two]; simp only [PiLp.sub_apply, hw.2, hz.2, sub_zero]
    nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  by_contra hgt; push Not at hgt; nlinarith [norm_nonneg (w - z)]

/-- Explicit `1`-smooth convex `n = 2` counterexample on `EuclideanSpace ℝ (Fin 2)` showing that
the unprojected stochastic broximal method fails to converge for radius `t = 3`. -/
theorem exists_unprojected_stochastic_brox_nonconvergent :
    (∀ i : Fin 2, Differentiable ℝ (twoClientFlatQuad i) ∧
        ConvexOn ℝ Set.univ (twoClientFlatQuad i) ∧
        TauCeti.HasLipschitzGrad 1 (twoClientFlatQuad i) (gradient (twoClientFlatQuad i))) ∧
      (realMinimizers (twoClientFlatQuad 0) ∩ realMinimizers (twoClientFlatQuad 1)).Nonempty ∧
      let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1 : ℝ)
      x₀ ∈ realMinimizers (twoClientFlatQuad 0) \ realMinimizers (twoClientFlatQuad 1) ∧
      (∀ z ∈ realMinimizers (twoClientFlatQuad 1),
        realMinimizers (twoClientFlatQuad 0) ⊆ closedBall z 3) ∧
      (∀ z ∈ realMinimizers (twoClientFlatQuad 0),
        realMinimizers (twoClientFlatQuad 1) ⊆ closedBall z 3) ∧
      ¬ (realBrox (twoClientFlatQuad 1) 3 x₀).Subsingleton ∧
      ∀ ξ : ℕ → Fin 2, (∃ᶠ k in atTop, ξ k = 0) → (∃ᶠ k in atTop, ξ k = 1) →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
          x 0 = x₀ ∧ IsUnprojectedStochasticBPMSeq twoClientFlatQuad (fun _ ↦ 3) ξ x ∧
          ¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim) := by
  have hprops : ∀ i : Fin 2, Differentiable ℝ (twoClientFlatQuad i) ∧
      ConvexOn ℝ Set.univ (twoClientFlatQuad i) ∧
      TauCeti.HasLipschitzGrad 1 (twoClientFlatQuad i)
        (gradient (twoClientFlatQuad i)) := fun i ↦ by
    rw [twoClientFlatQuad_eq_shifted i]
    exact ⟨fun z ↦ (hasGradientAt_shiftedFlatQuad2D _ z).differentiableAt,
      convexOn_shiftedFlatQuad2D _, hasLipschitzGrad_shiftedFlatQuad2D _⟩
  have hmin0 : realMinimizers (twoClientFlatQuad 0) =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 = 0} := by
    rw [twoClientFlatQuad_eq_shifted 0, show (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0 by simp,
      realMinimizers_shiftedFlatQuad2D]; norm_num
  have hmin1 : realMinimizers (twoClientFlatQuad 1) =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc (0 : ℝ) 2 ∧ z 1 = 0} := by
    rw [twoClientFlatQuad_eq_shifted 1, show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1 by simp,
      realMinimizers_shiftedFlatQuad2D]; norm_num
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  have h0_in_1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ realMinimizers (twoClientFlatQuad 1) := by
    simp [hmin1]
  have hx₀_min0 : x₀ ∈ realMinimizers (twoClientFlatQuad 0) := by simp [hmin0, x₀]
  have hx₀_not1 : x₀ ∉ realMinimizers (twoClientFlatQuad 1) := by simp [hmin1, x₀]
  have hx₂_min1 : x₂ ∈ realMinimizers (twoClientFlatQuad 1) := by simp [hmin1, x₂]
  have hcov01 : ∀ z ∈ realMinimizers (twoClientFlatQuad 1),
      realMinimizers (twoClientFlatQuad 0) ⊆ closedBall z 3 := fun z hz w hw ↦
    mem_closedBall_three_of_seg (hmin1 ▸ hz) (hmin0 ▸ hw) (by norm_num) (by norm_num)
  have hcov10 : ∀ z ∈ realMinimizers (twoClientFlatQuad 0),
      realMinimizers (twoClientFlatQuad 1) ⊆ closedBall z 3 := fun z hz w hw ↦
    mem_closedBall_three_of_seg (hmin0 ▸ hz) (hmin1 ▸ hw) (by norm_num) (by norm_num)
  have hnot_sub : ¬ (realBrox (twoClientFlatQuad 1) 3 x₀).Subsingleton := fun hsub ↦ by
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hsub
      (mem_realBrox_iff.2 ⟨hcov10 x₀ hx₀_min0 h0_in_1,
        fun z _ ↦ mem_realMinimizers_iff.1 h0_in_1 z⟩)
      (mem_realBrox_iff.2 ⟨hcov10 x₀ hx₀_min0 hx₂_min1,
        fun z _ ↦ mem_realMinimizers_iff.1 hx₂_min1 z⟩))
    simp [x₂] at heq
  refine ⟨hprops, ⟨0, by simp [hmin0], h0_in_1⟩, ⟨hx₀_min0, hx₀_not1⟩, hcov01, hcov10, hnot_sub,
    fun ξ hfreq0 hfreq1 ↦ ?_⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ fun m _ ↦ if ξ m = 0 then x₀ else x₂
  have hx_succ : ∀ m, x (m + 1) = if ξ m = 0 then x₀ else x₂ := fun _ ↦ rfl
  have hx_mem : ∀ k, x k = x₀ ∨ x k = x₂ := fun k ↦ by
    cases k with | zero => exact Or.inl rfl | succ m => rw [hx_succ]; split_ifs <;> simp
  have hseq : IsUnprojectedStochasticBPMSeq twoClientFlatQuad (fun _ ↦ 3) ξ x := fun k ↦ by
    rw [hx_succ]; by_cases hξ : ξ k = 0
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hξ h, hξ]
      exact mem_realBrox_iff.2 ⟨(hx_mem k).elim (fun h ↦ h ▸ mem_closedBall_self (by norm_num))
        (fun h ↦ h ▸ hcov01 x₂ hx₂_min1 hx₀_min0), fun z _ ↦ mem_realMinimizers_iff.1 hx₀_min0 z⟩
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hξ, show ξ k = 1 by omega]
      exact mem_realBrox_iff.2 ⟨(hx_mem k).elim (fun h ↦ h ▸ hcov10 x₀ hx₀_min0 hx₂_min1)
        (fun h ↦ h ▸ mem_closedBall_self (by norm_num)),
        fun z _ ↦ mem_realMinimizers_iff.1 hx₂_min1 z⟩
  refine ⟨x, rfl, hseq, ?_⟩; rintro ⟨x_lim, hlim⟩
  have hlim0 : Tendsto (fun k ↦ (x (k + 1)) 0) atTop (𝓝 (x_lim 0)) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x_lim).comp
      (hlim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk₀, hball₀⟩ :=
    (hfreq0.and_eventually (hlim0.eventually (Metric.ball_mem_nhds _ zero_lt_one))).exists
  obtain ⟨k₁, hk₁, hball₁⟩ :=
    (hfreq1.and_eventually (hlim0.eventually (Metric.ball_mem_nhds _ zero_lt_one))).exists
  have hv₀ : (x (k₀ + 1)) 0 = -1 := by
    rw [hx_succ, ite_eq_left_iff.2 fun h ↦ absurd hk₀ h]; simp [x₀]
  have hv₁ : (x (k₁ + 1)) 0 = 2 := by
    have hne : ξ k₁ ≠ 0 := by rw [hk₁]; decide
    rw [hx_succ, ite_eq_right_iff.2 fun h ↦ absurd h hne]; simp [x₂]
  rw [Real.dist_eq, hv₀, abs_lt] at hball₀; rw [Real.dist_eq, hv₁, abs_lt] at hball₁; linarith

/-- Non-degenerate two-client witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating all
hypotheses of `sbpm_expected_suboptimality_le` with distinct local minimizer sets. -/
theorem exists_twoClient_sbpm_witness :
    realMinimizers (twoClientFlatQuad 0) ≠ realMinimizers (twoClientFlatQuad 1) ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (twoClientFlatQuad i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (twoClientFlatQuad i)
        (gradient (twoClientFlatQuad i))) ∧
      (∀ i : Fin 2, gradient (twoClientFlatQuad i) 0 = 0) ∧
      ∀ (K : ℕ) (hK : 0 < K),
        let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1 : ℝ)
        (∑ ω : Fin K × (Fin K → Fin 2),
            (sbpmSamplePMF hK (by decide : 0 < 2) ω).toReal *
              empiricalObj twoClientFlatQuad
                (sbpmRun twoClientFlatQuad 3 x₀ (sbpmExtendDraws hK ω.2) ω.1)) -
          realOptVal (empiricalObj twoClientFlatQuad) ≤
          (10 / 9 : ℝ) * (1 / (2 * (K : ℝ))) := by
  obtain ⟨hprops, _, ⟨hx₀_0, hx₀_not1⟩, _⟩ := exists_unprojected_stochastic_brox_nonconvergent
  have h0_grad : ∀ i : Fin 2, gradient (twoClientFlatQuad i) 0 = 0 := fun i ↦ by
    rw [twoClientFlatQuad_eq_shifted i, (hasGradientAt_shiftedFlatQuad2D _ 0).gradient]
    fin_cases i <;> (ext j; fin_cases j <;> simp [shiftedFlatQuadGrad2D, flatQuadDeriv1D])
  refine ⟨fun heq ↦ hx₀_not1 (heq ▸ hx₀_0), fun i ↦ (hprops i).2.1, fun i ↦ (hprops i).2.2,
    h0_grad, fun K hK ↦ ?_⟩; intro x₀
  have h0_emp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ realMinimizers (empiricalObj twoClientFlatQuad) :=
    mem_realMinimizers_empiricalObj fun i ↦
      mem_realMinimizers_of_gradient_eq_zero (hprops i).1 (hprops i).2.1 (h0_grad i)
  rw [← apply_eq_realOptVal_of_mem_realMinimizers h0_emp]
  refine (sbpm_expected_suboptimality_le (by decide : 0 < 2) hK (L := fun _ ↦ (1 : ℝ))
    (fun i ↦ (hprops i).2.1) (fun i ↦ (hprops i).2.2) (by norm_num : (0 : ℝ) < 3) x₀
    h0_grad).trans_eq ?_
  have hx₀_sq : ‖x₀ - 0‖ ^ 2 = 1 := by rw [sub_zero, norm_sq_fin_two]; simp [x₀]
  simp only [Finset.sup'_const, hx₀_sq]; norm_num
end CounterexampleAndWitness

end Papers.arxiv_2502_02002
