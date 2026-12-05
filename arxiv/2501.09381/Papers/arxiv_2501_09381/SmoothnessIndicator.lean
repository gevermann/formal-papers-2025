module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Least-Squares Smoothness Indicators, Benchmark Functions, and Convergence Metrics

Section 5 (`\eqref{smoothindicators}`) and Sections 1 and 6 (`\label{expnum}`) of Ramón,
Ruiz-Álvarez, and Yáñez, "Non-linear Partition of Unity method" (`arXiv:2501.09381v1`): local
least-squares smoothness indicators $I_j$, $O(h^2)$ smooth bounds, jump non-vanishing bounds, 2D
Franke/trigonometric benchmarks, and discrete `MAE`/`RMSE` convergence-rate metrics.

## Main declarations

* `Papers.«arxiv-2501.09381».affineEvalSubspace`, `lsqAffineFit`, `lsqSmoothnessIndicator`,
  `exists_mem_euclideanPolySubspace_eq_lsqAffineFit`, `sum_sq_sub_lsqAffineFit_le`,
  `sum_sq_sub_eq_lsqAffineFit_iff`, `existsUnique_lsqAffinePoly_of_isPolyUnisolventOn`,
  `existsUnique_lsqAffinePoly_of_isStencilUnisolvent`, `lsqSmoothnessIndicator_nonneg`,
  `lsqSmoothnessIndicator_eq_zero_of_mem`, `lsqSmoothnessIndicator_eq_zero_iff`,
  `lsqSmoothnessIndicator_add_poly`, `lsqSmoothnessIndicator_const_mul`,
  `lsqSmoothnessIndicator_add_le`, `lsqSmoothnessIndicator_eq_zero_of_affineEvalSubspace_eq_top`,
  `lsqSmoothnessIndicator_eq_zero_of_isStencilUnisolvent`,
  `lsqSmoothnessIndicator_le_smooth_closedBall`, `lsqSmoothnessIndicator_le_smooth_scale`,
  `lsqSmoothnessIndicator_ge_of_affineNullWeights`, `diagJumpStencil2D`,
  `lsqSmoothnessIndicator_diagJumpStencil2D_ge`,
  `lsqSmoothnessIndicator_diagJumpStencil2D_ge_eight`.
* `Papers.«arxiv-2501.09381».frankesFunction`, `contDiff_frankesFunction`, `frankeInterface1`,
  `frankeDisc1`, `frankeCornerSet2`, `frankeDisc2`, `frankeInterface3`, `frankeDisc3`,
  `trigInterface`, `trigDiscBenchmark`, `tendsto_frankeDisc1_neg`, `frankeDisc1_jump_at_zero`,
  `tendsto_frankeDisc3_neg`, `frankeDisc3_jump_at_zero`.
* `Papers.«arxiv-2501.09381».unitGrid2D`, `card_unitGrid2D`, `fillDistance_unitGrid2D_le`,
  `discreteMAE`, `discreteRMSE`, `empiricalConvRate`, `discreteRMSE_le_discreteMAE`,
  `discreteMAE_le_sqrt_card_mul_discreteRMSE`, `empiricalConvRate_power_law`.

## Source correspondence

* Section 5, lines 323–336 (`\eqref{smoothindicators}`): `affineEvalSubspace`, `lsqAffineFit`,
  `lsqSmoothnessIndicator`, `lsqSmoothnessIndicator_eq_zero_of_isStencilUnisolvent`,
  `lsqSmoothnessIndicator_le_smooth_closedBall`, `lsqSmoothnessIndicator_le_smooth_scale`,
  `lsqSmoothnessIndicator_ge_of_affineNullWeights`, `lsqSmoothnessIndicator_diagJumpStencil2D_ge`,
  `lsqSmoothnessIndicator_diagJumpStencil2D_ge_eight`.
* Section 1 (`\eqref{frankesfunction}`, `\eqref{frankesdisc}`) and Section 6 (`\label{expnum}`,
  `\eqref{ejemplonuma}`, lines 434–575): `frankesFunction`, `frankeInterface1`, `frankeDisc1`,
  `frankeCornerSet2`, `frankeDisc2`, `frankeInterface3`, `frankeDisc3`, `trigInterface`,
  `trigDiscBenchmark`, `unitGrid2D`, `card_unitGrid2D`, `fillDistance_unitGrid2D_le`,
  `discreteMAE`, `discreteRMSE`, `empiricalConvRate`, `empiricalConvRate_power_law`.

-/

public section

open Filter Set
open scoped InnerProductSpace Topology ContDiff
namespace Papers.arxiv_2501_09381
/-! ### 1. Linear Least-Squares Affine Fit and Smoothness Indicator $I_j$ -/
section SmoothnessIndicator
/-- Nodal evaluation linear map from `EuclideanSpace ℝ (Fin n) → ℝ` into `EuclideanSpace ℝ ι`. -/
noncomputable def nodalEvalEuclideanLM {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun p := WithLp.toLp 2 fun i ↦ p (x i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
@[simp, grind =] theorem nodalEvalEuclideanLM_apply {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (i : ι) :
    (nodalEvalEuclideanLM x p).ofLp i = p (x i) := by rfl

/-- Subspace of `EuclideanSpace ℝ ι` formed by nodal evaluations of affine polynomials
`p ∈ RadialBasis.euclideanPolySubspace n 1` at a stencil `x`. -/
noncomputable def affineEvalSubspace {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (RadialBasis.euclideanPolySubspace n 1).map (nodalEvalEuclideanLM x)
theorem affineEvalSubspace_def {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) : affineEvalSubspace x =
      (RadialBasis.euclideanPolySubspace n 1).map (nodalEvalEuclideanLM x) := by rfl
@[simp, grind =] theorem mem_affineEvalSubspace_iff {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ ι} : v ∈ affineEvalSubspace x ↔
      ∃ p ∈ RadialBasis.euclideanPolySubspace n 1, ∀ i : ι, p (x i) = v.ofLp i := by
  rw [affineEvalSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, fun i ↦ by rw [← heq]; rfl⟩,
    fun ⟨p, hp, heq⟩ ↦ ⟨p, hp, by ext i; exact heq i⟩⟩
instance instHasOrthogonalProjectionAffineEvalSubspace {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) : (affineEvalSubspace x).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (affineEvalSubspace x)

/-- Canonical $\ell^2$ orthogonal projection of `(f (x i))_{i : ι}` onto `affineEvalSubspace x`,
well-defined for every finite stencil `x` even without unisolvency. -/
noncomputable def lsqAffineFit {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ ι :=
  (affineEvalSubspace x).starProjection (nodalEvalEuclideanLM x f)
theorem lsqAffineFit_def {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqAffineFit x f = (affineEvalSubspace x).starProjection (nodalEvalEuclideanLM x f) := by rfl

/-- `lsqAffineFit x f` is realized by an affine polynomial in `euclideanPolySubspace n 1`. -/
theorem exists_mem_euclideanPolySubspace_eq_lsqAffineFit {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ p ∈ RadialBasis.euclideanPolySubspace n 1, ∀ i : ι, p (x i) = (lsqAffineFit x f).ofLp i :=
  mem_affineEvalSubspace_iff.mp ((affineEvalSubspace x).starProjection_apply_mem _)

private lemma sum_sq_sub_eq_norm_sq {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ∑ i : ι, (u.ofLp i - v.ofLp i) ^ 2 = ‖u - v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma pythagoras_lsqAffineFit {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    ∑ i : ι, (f (x i) - p (x i)) ^ 2 = (∑ i : ι, (f (x i) - (lsqAffineFit x f).ofLp i) ^ 2) +
      ∑ i : ι, ((lsqAffineFit x f).ofLp i - p (x i)) ^ 2 := by
  let y := nodalEvalEuclideanLM x f; let u := lsqAffineFit x f; let w := nodalEvalEuclideanLM x p
  have huw : u - w ∈ affineEvalSubspace x :=
    (affineEvalSubspace x).sub_mem ((affineEvalSubspace x).starProjection_apply_mem y)
      (Submodule.mem_map_of_mem hp)
  have horth : ⟪y - u, u - w⟫_ℝ = 0 :=
    (affineEvalSubspace x).starProjection_inner_eq_zero y (u - w) huw
  have hyw : ∑ i : ι, (f (x i) - p (x i)) ^ 2 = ‖y - w‖ ^ 2 := sum_sq_sub_eq_norm_sq y w
  have hyu : ∑ i : ι, (f (x i) - (lsqAffineFit x f).ofLp i) ^ 2 = ‖y - u‖ ^ 2 :=
    sum_sq_sub_eq_norm_sq y u
  have huw_sq : ∑ i : ι, ((lsqAffineFit x f).ofLp i - p (x i)) ^ 2 = ‖u - w‖ ^ 2 :=
    sum_sq_sub_eq_norm_sq u w
  rw [hyw, hyu, huw_sq, show y - w = (y - u) + (u - w) from (sub_add_sub_cancel y u w).symm,
    norm_add_sq_real, horth, mul_zero, add_zero]

/-- **Least-squares `argmin` optimality**: for every
`p ∈ RadialBasis.euclideanPolySubspace n 1`, `lsqAffineFit x f` minimizes
`∑ i, (f (x i) - p (x i)) ^ 2`. -/
theorem sum_sq_sub_lsqAffineFit_le {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    ∑ i : ι, (f (x i) - (lsqAffineFit x f).ofLp i) ^ 2 ≤ ∑ i : ι, (f (x i) - p (x i)) ^ 2 := by
  rw [pythagoras_lsqAffineFit x f hp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equality in the least-squares residual holds for `p ∈ RadialBasis.euclideanPolySubspace n 1`
iff `p` agrees with `lsqAffineFit x f` at every node `x i`. -/
theorem sum_sq_sub_eq_lsqAffineFit_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    ∑ i : ι, (f (x i) - p (x i)) ^ 2 = ∑ i : ι, (f (x i) - (lsqAffineFit x f).ofLp i) ^ 2 ↔
      ∀ i : ι, p (x i) = (lsqAffineFit x f).ofLp i := by
  rw [pythagoras_lsqAffineFit x f hp, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).symm,
    fun h i _ ↦ by rw [h i, sub_self, sq, mul_zero]⟩

/-- When `x` is unisolvent on `RadialBasis.euclideanPolySubspace n 1`, there exists a **unique**
affine polynomial `p_j ∈ RadialBasis.euclideanPolySubspace n 1` minimizing
`∑ i, (f (x i) - p (x i)) ^ 2`, and `(lsqAffineFit x f).ofLp i = p_j (x i)`. -/
theorem existsUnique_lsqAffinePoly_of_isPolyUnisolventOn {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (huni : RadialBasis.IsPolyUnisolventOn n 1 x)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃! pj, pj ∈ RadialBasis.euclideanPolySubspace n 1 ∧
      (∀ p ∈ RadialBasis.euclideanPolySubspace n 1,
        ∑ i : ι, (f (x i) - pj (x i)) ^ 2 ≤ ∑ i : ι, (f (x i) - p (x i)) ^ 2) ∧
      ∀ i : ι, pj (x i) = (lsqAffineFit x f).ofLp i := by
  obtain ⟨pj, hpj_mem, hpj_eq⟩ := exists_mem_euclideanPolySubspace_eq_lsqAffineFit x f
  exact ⟨pj, ⟨hpj_mem, fun p hp ↦ by simpa [hpj_eq] using sum_sq_sub_lsqAffineFit_le x f hp,
    hpj_eq⟩, fun q ⟨hq_mem, _, hq_eq⟩ ↦ sub_eq_zero.mp <| huni (q - pj)
      ((RadialBasis.euclideanPolySubspace n 1).sub_mem hq_mem hpj_mem)
      fun i ↦ by simp [hq_eq i, hpj_eq i]⟩

/-- Unisolvent-finset specialization under `Shepard.IsStencilUnisolvent n 1 τ`: `p_j` is the unique
minimizer of `∑ y : τ, (f y - p y) ^ 2` over `RadialBasis.euclideanPolySubspace n 1`. -/
theorem existsUnique_lsqAffinePoly_of_isStencilUnisolvent {n : ℕ}
    {τ : Finset (EuclideanSpace ℝ (Fin n))} (huni : Shepard.IsStencilUnisolvent n 1 τ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃! pj, pj ∈ RadialBasis.euclideanPolySubspace n 1 ∧
      ∀ p ∈ RadialBasis.euclideanPolySubspace n 1,
        ∑ y : τ, (f y.1 - pj y.1) ^ 2 ≤ ∑ y : τ, (f y.1 - p y.1) ^ 2 := by
  obtain ⟨pj, hpj_mem, hpj_eq⟩ :=
    exists_mem_euclideanPolySubspace_eq_lsqAffineFit (fun y : τ ↦ y.1) f
  refine ⟨pj, ⟨hpj_mem, fun p hp ↦ ?_⟩, fun q ⟨hq_mem, hq_min⟩ ↦ ?_⟩
  · have hle := sum_sq_sub_lsqAffineFit_le (fun y : τ ↦ y.1) f hp; simpa [hpj_eq] using hle
  · have hsq_eq : ∑ y : τ, (f y.1 - q y.1) ^ 2 =
        ∑ y : τ, (f y.1 - (lsqAffineFit (fun y : τ ↦ y.1) f).ofLp y) ^ 2 :=
      le_antisymm (by simpa [hpj_eq] using hq_min pj hpj_mem)
        (sum_sq_sub_lsqAffineFit_le (fun y : τ ↦ y.1) f hq_mem)
    have hval := (sum_sq_sub_eq_lsqAffineFit_iff (fun y : τ ↦ y.1) f hq_mem).mp hsq_eq
    exact sub_eq_zero.mp <| huni.isPolyUnisolventOn (q - pj)
      ((RadialBasis.euclideanPolySubspace n 1).sub_mem hq_mem hpj_mem)
      fun y ↦ by simp [hval y, hpj_eq y]

/-- Local linear least-squares smoothness indicator:
$I_j = \frac{1}{N_j} \sum_{i=1}^{N_j} |f(x_{j_i}) - p_j(x_{j_i})|$. -/
noncomputable def lsqSmoothnessIndicator {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i|
theorem lsqSmoothnessIndicator_def {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator x f =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i| := by rfl
@[simp, grind =] theorem lsqSmoothnessIndicator_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator x f =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i| := by
  rw [lsqSmoothnessIndicator_def, one_div]

/-- `lsqSmoothnessIndicator x f` is always nonnegative. -/
theorem lsqSmoothnessIndicator_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ lsqSmoothnessIndicator x f :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
@[simp, grind =] theorem lsqAffineFit_of_mem {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    lsqAffineFit x p = nodalEvalEuclideanLM x p :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map_of_mem hp)

/-- Exact vanishing of `lsqSmoothnessIndicator` on `RadialBasis.euclideanPolySubspace n 1`. -/
theorem lsqSmoothnessIndicator_eq_zero_of_mem {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    lsqSmoothnessIndicator x p = 0 := by simp [lsqAffineFit_of_mem x hp]

/-- On a nonempty stencil, `lsqSmoothnessIndicator x f = 0` iff `f` coincides at all stencil nodes
with an affine polynomial `p ∈ RadialBasis.euclideanPolySubspace n 1`. -/
theorem lsqSmoothnessIndicator_eq_zero_iff {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator x f = 0 ↔
      ∃ p ∈ RadialBasis.euclideanPolySubspace n 1, ∀ i : ι, f (x i) = p (x i) := by
  have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [lsqSmoothnessIndicator_apply, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hfp⟩ i _ ↦ ?_⟩
  · obtain ⟨p, hp, hp_eq⟩ := exists_mem_euclideanPolySubspace_eq_lsqAffineFit x f
    exact ⟨p, hp, fun i ↦ by
      rw [hp_eq i]; exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))⟩
  · have hp_mem : nodalEvalEuclideanLM x p ∈ affineEvalSubspace x := Submodule.mem_map_of_mem hp
    have hy : nodalEvalEuclideanLM x f = nodalEvalEuclideanLM x p := by ext j; exact hfp j
    have hpj : lsqAffineFit x f = nodalEvalEuclideanLM x p := by
      rw [lsqAffineFit_def, hy, Submodule.starProjection_eq_self_iff.mpr hp_mem]
    simp [hpj, hfp i]

/-- Affine shift invariance: adding any `p ∈ RadialBasis.euclideanPolySubspace n 1` leaves
`lsqSmoothnessIndicator x` unchanged. -/
theorem lsqSmoothnessIndicator_add_poly {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    lsqSmoothnessIndicator x (fun z ↦ f z + p z) = lsqSmoothnessIndicator x f := by
  have hfit : lsqAffineFit x (f + p) = lsqAffineFit x f + nodalEvalEuclideanLM x p := by
    rw [lsqAffineFit_def, map_add, map_add, ← lsqAffineFit_def, ← lsqAffineFit_def,
      lsqAffineFit_of_mem x hp]
  change lsqSmoothnessIndicator x (f + p) = lsqSmoothnessIndicator x f
  rw [lsqSmoothnessIndicator_def, lsqSmoothnessIndicator_def, hfit]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change |f (x i) + p (x i) - ((lsqAffineFit x f).ofLp i + p (x i))| = _; ring_nf

/-- Positive homogeneity of `lsqSmoothnessIndicator`. -/
theorem lsqSmoothnessIndicator_const_mul {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator x (fun z ↦ c * f z) = |c| * lsqSmoothnessIndicator x f := by
  have hfit : lsqAffineFit x (c • f) = c • lsqAffineFit x f := by
    rw [lsqAffineFit_def, map_smul, map_smul, ← lsqAffineFit_def]
  change lsqSmoothnessIndicator x (c • f) = |c| * lsqSmoothnessIndicator x f
  rw [lsqSmoothnessIndicator_def, lsqSmoothnessIndicator_def, hfit]
  have hsum : (∑ i : ι, |c * f (x i) - c * (lsqAffineFit x f).ofLp i|) =
      |c| * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, abs_mul]
  change (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |c * f (x i) - c * (lsqAffineFit x f).ofLp i| = _
  rw [hsum]; ring

/-- Triangle subadditivity of `lsqSmoothnessIndicator`. -/
theorem lsqSmoothnessIndicator_add_le {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin n)) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator x (fun z ↦ f z + g z) ≤
      lsqSmoothnessIndicator x f + lsqSmoothnessIndicator x g := by
  have hfit : lsqAffineFit x (f + g) = lsqAffineFit x f + lsqAffineFit x g := by
    rw [lsqAffineFit_def, map_add, map_add, ← lsqAffineFit_def, ← lsqAffineFit_def]
  change lsqSmoothnessIndicator x (f + g) ≤ lsqSmoothnessIndicator x f + lsqSmoothnessIndicator x g
  rw [lsqSmoothnessIndicator_def, lsqSmoothnessIndicator_def, lsqSmoothnessIndicator_def,
    ← mul_add, hfit]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  change |f (x i) + g (x i) - ((lsqAffineFit x f).ofLp i + (lsqAffineFit x g).ofLp i)| ≤ _
  rw [show f (x i) + g (x i) - ((lsqAffineFit x f).ofLp i + (lsqAffineFit x g).ofLp i) =
    (f (x i) - (lsqAffineFit x f).ofLp i) + (g (x i) - (lsqAffineFit x g).ofLp i) by ring]
  exact abs_add_le _ _

/-- Degeneracy when `affineEvalSubspace x = ⊤`: `lsqSmoothnessIndicator x f = 0` for all `f`. -/
theorem lsqSmoothnessIndicator_eq_zero_of_affineEvalSubspace_eq_top {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} (htop : affineEvalSubspace x = ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : lsqSmoothnessIndicator x f = 0 := by
  have hself : lsqAffineFit x f = nodalEvalEuclideanLM x f :=
    Submodule.starProjection_eq_self_iff.mpr (htop ▸ Submodule.mem_top)
  simp [hself]

/-- Explanation of the `N_j > 3` requirement in $\mathbb{R}^2$ (line 324, where
$\dim \Pi_1(\mathbb{R}^2) = 3$): on any $\Pi_1$-unisolvent stencil `τ` in $\mathbb{R}^n$,
`lsqSmoothnessIndicator` vanishes identically for **every** function `f`. -/
theorem lsqSmoothnessIndicator_eq_zero_of_isStencilUnisolvent {n : ℕ}
    {τ : Finset (EuclideanSpace ℝ (Fin n))} (huni : Shepard.IsStencilUnisolvent n 1 τ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    lsqSmoothnessIndicator (fun y : τ ↦ y.1) f = 0 := by
  refine lsqSmoothnessIndicator_eq_zero_of_affineEvalSubspace_eq_top ?_ f
  rw [eq_top_iff]; intro v _; rw [mem_affineEvalSubspace_iff]
  exact ⟨huni.nodalEquiv.symm v.ofLp, (huni.nodalEquiv.symm v.ofLp).2,
    fun y ↦ huni.apply_nodalEquiv_symm v.ofLp y⟩

/-! ### 2. Smooth $O(h^2)$ Upper Bound and Jump Discontinuity Non-Vanishing Lower Bound -/
private lemma abs_sub_taylorPoly_one_le {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {δ M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hy : y ∈ Metric.closedBall x₀ δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Metric.closedBall x₀ δ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    |f y - Shepard.taylorPoly 1 x₀ f y| ≤ (1 / 2) * M₂ * δ ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1) f (x₀ + t • (y - x₀)) :=
    fun _ _ ↦ hf.contDiffAt
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd
  rw [add_sub_cancel] at htay
  have hdiff : f y - Shepard.taylorPoly 1 x₀ f y =
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 f (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀) := by
    simp [htay, Shepard.taylorPoly_def, smul_eq_mul]
  have hcont : Continuous fun t : ℝ ↦
      (1 - t) * iteratedFDeriv ℝ 2 f (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀) :=
    (continuous_const.sub continuous_id).mul
      (((hf.continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const))).eval_const _)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) * iteratedFDeriv ℝ 2 f (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀)‖ ≤
        (1 - t) * (M₂ * δ ^ 2) := fun t ht ↦ by
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmem : x₀ + t • (y - x₀) ∈ Metric.closedBall x₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
    rw [norm_mul, Real.norm_of_nonneg h1mt]; refine mul_le_mul_of_nonneg_left ?_ h1mt
    have hop := (iteratedFDeriv ℝ 2 f (x₀ + t • (y - x₀))).le_opNorm (fun _ ↦ y - x₀)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul (hbound _ hmem) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (sq_nonneg _) hM₂)
  have hint_one_sub : ∫ t in (0 : ℝ)..1, (1 - t) * (M₂ * δ ^ 2) = (1 / 2) * M₂ * δ ^ 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 / 2 : ℝ) * (1 - s) ^ 2 * (M₂ * δ ^ 2)))
          ((1 - t) * (M₂ * δ ^ 2)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert ((h1.pow 2).const_mul (1 / 2 : ℝ) |>.mul_const (M₂ * δ ^ 2)).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (M₂ * δ ^ 2)).intervalIntegrable 0 1)]; ring
  rw [hdiff, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (M₂ * δ ^ 2)).intervalIntegrable 0 1)
      hpt).trans_eq hint_one_sub

private lemma mean_abs_le_sqrt_mean_sq {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |r i| ≤
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (r i) ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |r i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |r i| :=
    mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_; rw [mul_pow, inv_pow]
  exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by field_simp [hN.ne'])

/-- **Smooth $O(\delta^2)$ bound for $I_j$** (line 333): if all stencil nodes `x i` lie in
`Metric.closedBall x₀ δ` and `f` is $C^2$ with `‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂` on
`Metric.closedBall x₀ δ`, then `lsqSmoothnessIndicator x f ≤ (1 / 2) * M₂ * δ ^ 2`. -/
theorem lsqSmoothnessIndicator_le_smooth_closedBall {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)} {δ M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hx : ∀ i : ι, x i ∈ Metric.closedBall x₀ δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Metric.closedBall x₀ δ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    lsqSmoothnessIndicator x f ≤ (1 / 2) * M₂ * δ ^ 2 := by
  let T₁ := Shepard.taylorPoly 1 x₀ f
  have hT₁_mem : T₁ ∈ RadialBasis.euclideanPolySubspace n 1 :=
    Shepard.taylorPoly_mem_euclideanPolySubspace 1 x₀ f
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let B : ℝ := (1 / 2) * M₂ * δ ^ 2
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ i : ι, (f (x i) - T₁ (x i)) ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [← sq_abs (f (x i) - T₁ (x i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_taylorPoly_one_le hM₂ (hx i) hf hbound) 2
  rw [lsqSmoothnessIndicator_apply]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i|
      ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, (f (x i) - (lsqAffineFit x f).ofLp i) ^ 2) := mean_abs_le_sqrt_mean_sq _
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f (x i) - T₁ (x i)) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (sum_sq_sub_lsqAffineFit_le x f hT₁_mem) (inv_nonneg.mpr hN.le))
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, B ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hN.le))
    _ = B := by
        have hc : (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, B ^ 2 = B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN.ne']
        rw [hc, Real.sqrt_sq hB]

/-- **$O(h^2)$ patch-scaling corollary** (line 333): for patch radius `δ = C_δ * h`, a smooth $C^2$
function satisfies `lsqSmoothnessIndicator x f ≤ ((1 / 2) * M₂ * C_δ ^ 2) * h ^ 2`. -/
theorem lsqSmoothnessIndicator_le_smooth_scale {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)} {C_δ h M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hx : ∀ i : ι, x i ∈ Metric.closedBall x₀ (C_δ * h))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Metric.closedBall x₀ (C_δ * h), ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    lsqSmoothnessIndicator x f ≤ ((1 / 2) * M₂ * C_δ ^ 2) * h ^ 2 :=
  (lsqSmoothnessIndicator_le_smooth_closedBall hM₂ hx hf hbound).trans_eq (by ring)

private lemma sum_affineNull_mul_poly_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} {lam : ι → ℝ}
    (hsum0 : ∑ i : ι, lam i = 0) (hmom0 : ∑ i : ι, lam i • x i = 0)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace n 1) :
    ∑ i : ι, lam i * p (x i) = 0 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    rcases Nat.eq_zero_or_pos (∑ j : Fin n, α.1 j) with h0 | hpos
    · have hα0 : α.1 = 0 := funext fun j ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans h0.le)
      simp [hα0, hsum0]
    · have hex : ∃ j₀ : Fin n, α.1 = Pi.single j₀ 1 := by
        have h1 : ∑ j : Fin n, α.1 j = 1 := le_antisymm α.2 hpos
        obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, α.1 j ≠ 0)
        refine ⟨j₀, funext fun j ↦ ?_⟩
        by_cases hjj : j = j₀
        · subst hjj
          have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)).trans h1.le
          classical simp; omega
        · classical
          rw [Pi.single_eq_of_ne hjj]; by_contra hne
          have htwo := Finset.add_le_sum (f := α.1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j) (Finset.mem_univ j₀) hjj
          omega
      obtain ⟨j₀, hα1⟩ := hex
      simpa [hα1, Finset.sum_apply] using congrFun (congrArg WithLp.ofLp hmom0) j₀
  | zero => simp
  | add u v _ _ hu hv => simp [mul_add, Finset.sum_add_distrib, hu, hv]
  | smul c u _ hu =>
    have : ∑ i : ι, lam i * (c * u (x i)) = c * ∑ i : ι, lam i * u (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [Pi.smul_apply, smul_eq_mul, this] using Or.inr hu

/-- **General affine-nullvector lower bound for $I_j$**: if `lam : ι → ℝ` satisfies
`∑ i, lam i = 0`, `∑ i, lam i • x i = 0`, and `∀ i, |lam i| ≤ B` (`0 < B`), then
`(1 / (B * Fintype.card ι)) * |∑ i, lam i * f (x i)| ≤ lsqSmoothnessIndicator x f`. -/
theorem lsqSmoothnessIndicator_ge_of_affineNullWeights {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin n)} {lam : ι → ℝ} {B : ℝ} (hB : 0 < B)
    (hsum0 : ∑ i : ι, lam i = 0) (hmom0 : ∑ i : ι, lam i • x i = 0)
    (hlam : ∀ i : ι, |lam i| ≤ B) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (1 / (B * (Fintype.card ι : ℝ))) * |∑ i : ι, lam i * f (x i)| ≤
      lsqSmoothnessIndicator x f := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨pj, hpj_mem, hpj_eq⟩ := exists_mem_euclideanPolySubspace_eq_lsqAffineFit x f
  have hann := sum_affineNull_mul_poly_eq_zero hsum0 hmom0 hpj_mem
  have hres : ∑ i : ι, lam i * f (x i) =
      ∑ i : ι, lam i * (f (x i) - (lsqAffineFit x f).ofLp i) := by
    simp_rw [← hpj_eq, mul_sub, Finset.sum_sub_distrib, hann, sub_zero]
  have habs : |∑ i : ι, lam i * f (x i)| ≤
      B * ∑ i : ι, |f (x i) - (lsqAffineFit x f).ofLp i| := by
    rw [hres, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hlam i) (abs_nonneg _)
  rw [lsqSmoothnessIndicator_def]
  exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by field_simp [hB.ne', hN.ne'])

/-- Four-point $h$-scaled planar square stencil (`N_j = 4 > 3`, line 324) straddling
$\zeta_3(x, y) = x + y - 1 = 0$. -/
noncomputable def diagJumpStencil2D (h : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 2 - h, 1 / 2 - h]
  | 1 => WithLp.toLp 2 ![1 / 2, 1 / 2 - h]
  | 2 => WithLp.toLp 2 ![1 / 2 - h, 1 / 2]
  | 3 => WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- **Quantitative jump non-vanishing bound** (line 335: $I_j \not\to 0$ as $h \to 0$): for any
piecewise-Lipschitz function `f z = if 0 ≤ z 0 + z 1 - 1 then g z + Δ else g z` across
$\zeta_3(x, y) = x + y - 1 = 0$ where `g` is $L$-Lipschitz, every `0 < h` satisfies
`|Δ| / 4 - (1 / 2) * L * h ≤ lsqSmoothnessIndicator (diagJumpStencil2D h) f`. -/
theorem lsqSmoothnessIndicator_diagJumpStencil2D_ge {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Δ L h : ℝ} (hh : 0 < h)
    (hg : ∀ u v : EuclideanSpace ℝ (Fin 2), |g u - g v| ≤ L * ‖u - v‖) :
    |Δ| / 4 - (1 / 2) * L * h ≤
      lsqSmoothnessIndicator (diagJumpStencil2D h)
        (fun z ↦ if 0 ≤ z 0 + z 1 - 1 then g z + Δ else g z) := by
  let lam : Fin 4 → ℝ := ![1, -1, -1, 1]; let x := diagJumpStencil2D h
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if 0 ≤ z 0 + z 1 - 1 then g z + Δ else g z
  have hsum0 : ∑ i : Fin 4, lam i = 0 := by simp [Fin.sum_univ_four, lam]
  have hmom0 : ∑ i : Fin 4, lam i • x i = 0 := by
    ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · simp [Fin.sum_univ_four, lam, x, diagJumpStencil2D]; ring
    · simp [Fin.sum_univ_four, lam, x, diagJumpStencil2D]
  have hlam : ∀ i : Fin 4, |lam i| ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hbase := lsqSmoothnessIndicator_ge_of_affineNullWeights (x := x) (lam := lam) zero_lt_one
    hsum0 hmom0 hlam f
  have hf0 : f (x 0) = g (x 0) := ite_eq_right_iff.mpr fun hge ↦ by
    have : (x 0) 0 + (x 0) 1 - 1 = -2 * h := by simp [x, diagJumpStencil2D]; ring
    linarith
  have hf1 : f (x 1) = g (x 1) := ite_eq_right_iff.mpr fun hge ↦ by
    have : (x 1) 0 + (x 1) 1 - 1 = -h := by simp [x, diagJumpStencil2D]; ring
    linarith
  have hf2 : f (x 2) = g (x 2) := ite_eq_right_iff.mpr fun hge ↦ by
    have : (x 2) 0 + (x 2) 1 - 1 = -h := by simp [x, diagJumpStencil2D]; ring
    linarith
  have hf3 : f (x 3) = g (x 3) + Δ := ite_eq_left_iff.mpr fun hn ↦ by
    have : (x 3) 0 + (x 3) 1 - 1 = 0 := by simp [x, diagJumpStencil2D]; ring
    linarith
  have hcomb : ∑ i : Fin 4, lam i * f (x i) = Δ + (g (x 0) - g (x 1)) + (g (x 3) - g (x 2)) := by
    rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3]
    change 1 * g (x 0) + (-1) * g (x 1) + (-1) * g (x 2) + 1 * (g (x 3) + Δ) = _; ring
  have hnorm01 : ‖x 0 - x 1‖ = h := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc0 : (x 0 - x 1) 0 = -h := by simp [x, diagJumpStencil2D]
    have hc1 : (x 0 - x 1) 1 = 0 := by simp [x, diagJumpStencil2D]
    rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hh, abs_zero]
    ring_nf; exact Real.sqrt_sq hh.le
  have hnorm32 : ‖x 3 - x 2‖ = h := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc0 : (x 3 - x 2) 0 = h := by simp [x, diagJumpStencil2D]
    have hc1 : (x 3 - x 2) 1 = 0 := by simp [x, diagJumpStencil2D]
    rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_zero]
    ring_nf; exact Real.sqrt_sq hh.le
  let δg := g (x 0) - g (x 1) + (g (x 3) - g (x 2))
  have hrev : |Δ| - 2 * L * h ≤ |∑ i : Fin 4, lam i * f (x i)| := by
    have htri := abs_add_le (∑ i : Fin 4, lam i * f (x i)) (-δg)
    have heq : ∑ i : Fin 4, lam i * f (x i) + -δg = Δ := by dsimp [δg]; rw [hcomb]; ring
    rw [heq, abs_neg] at htri
    linarith [abs_add_le (g (x 0) - g (x 1)) (g (x 3) - g (x 2)),
      (hg (x 0) (x 1)).trans_eq (by rw [hnorm01]), (hg (x 3) (x 2)).trans_eq (by rw [hnorm32])]
  have hcard4 : (1 : ℝ) / (1 * (Fintype.card (Fin 4) : ℝ)) = 1 / 4 := by norm_num
  rw [hcard4] at hbase; linarith

/-- Uniform positive lower bound `|Δ| / 8 ≤ lsqSmoothnessIndicator (diagJumpStencil2D h) f` for
`0 < h` and `L * h ≤ |Δ| / 4` (`Δ ≠ 0`), proving $I_j \not\to 0$ as $h \to 0^+$. -/
theorem lsqSmoothnessIndicator_diagJumpStencil2D_ge_eight {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Δ L h : ℝ} (hh : 0 < h) (hsmall : L * h ≤ |Δ| / 4)
    (hg : ∀ u v : EuclideanSpace ℝ (Fin 2), |g u - g v| ≤ L * ‖u - v‖) :
    |Δ| / 8 ≤
      lsqSmoothnessIndicator (diagJumpStencil2D h)
        (fun z ↦ if 0 ≤ z 0 + z 1 - 1 then g z + Δ else g z) := by
  linarith [lsqSmoothnessIndicator_diagJumpStencil2D_ge (Δ := Δ) hh hg]
end SmoothnessIndicator

/-! ### 3. Section 6 Benchmark Functions and Discontinuity Interfaces -/
section Benchmarks
/-- **Franke's bivariate test function** on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def frankesFunction (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let x := z 0; let y := z 1
  (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * x - 2) ^ 2 + (9 * y - 2) ^ 2)) +
    (3 / 4 : ℝ) * Real.exp (-(1 / 49 : ℝ) * (9 * x + 1) ^ 2 - (1 / 10 : ℝ) * (9 * y + 1)) +
    (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * x - 7) ^ 2 + (9 * y - 3) ^ 2)) -
    (1 / 5 : ℝ) * Real.exp (-(9 * x - 4) ^ 2 - (9 * y - 7) ^ 2)
theorem frankesFunction_def (z : EuclideanSpace ℝ (Fin 2)) :
    frankesFunction z =
      (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2)) +
        (3 / 4 : ℝ) *
          Real.exp (-(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1)) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2)) -
        (1 / 5 : ℝ) * Real.exp (-(9 * z 0 - 4) ^ 2 - (9 * z 1 - 7) ^ 2) := by rfl

/-- Franke's test function is $C^\infty$ smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_frankesFunction : ContDiff ℝ (⊤ : ℕ∞) frankesFunction := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 4 : ℝ) * ((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2)) := by fun_prop
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1)) := by fun_prop
  have hp3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 4 : ℝ) * ((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2)) := by fun_prop
  have hp4 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -(9 * z 0 - 4) ^ 2 - (9 * z 1 - 7) ^ 2) := by fun_prop
  exact (((contDiff_const.mul hp1.exp).add (contDiff_const.mul hp2.exp)).add
    (contDiff_const.mul hp3.exp)).sub (contDiff_const.mul hp4.exp)

/-- Circular discontinuity level-set function $\zeta_1(x, y) = x^2 + y^2 - (1/2)^2$. -/
noncomputable def frankeInterface1 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0) ^ 2 + (z 1) ^ 2 - (1 / 2 : ℝ) ^ 2
@[simp, grind =] theorem frankeInterface1_apply (z : EuclideanSpace ℝ (Fin 2)) :
    frankeInterface1 z = (z 0) ^ 2 + (z 1) ^ 2 - (1 / 2 : ℝ) ^ 2 := by rfl
/-- Piecewise-smooth benchmark $f_1$ with circular jump discontinuity. -/
noncomputable def frankeDisc1 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ frankeInterface1 z then 1 + frankesFunction z else frankesFunction z
theorem frankeDisc1_def (z : EuclideanSpace ℝ (Fin 2)) : frankeDisc1 z =
    if 0 ≤ frankeInterface1 z then 1 + frankesFunction z else frankesFunction z := by rfl

/-- Axis-aligned corner discontinuity curve
$\Gamma_2 = (\{1/2\} \times [1/2, 1]) \cup ([0, 1/2] \times \{1/2\})$. -/
def frankeCornerSet2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (z 0 = 1 / 2 ∧ z 1 ∈ Set.Icc (1 / 2 : ℝ) 1) ∨
       (z 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ z 1 = 1 / 2)}
theorem frankeCornerSet2_def : frankeCornerSet2 =
    {z | (z 0 = 1 / 2 ∧ z 1 ∈ Set.Icc (1 / 2 : ℝ) 1) ∨
         (z 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ z 1 = 1 / 2)} := by rfl
/-- Piecewise-smooth benchmark $f_2$ bounded by `frankeCornerSet2`. -/
noncomputable def frankeDisc2 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z 0 ≤ 1 / 2 ∧ 1 / 2 ≤ z 1 then 1 + frankesFunction z else frankesFunction z
theorem frankeDisc2_def (z : EuclideanSpace ℝ (Fin 2)) : frankeDisc2 z =
    if z 0 ≤ 1 / 2 ∧ 1 / 2 ≤ z 1 then 1 + frankesFunction z else frankesFunction z := by rfl

/-- Diagonal discontinuity level-set function $\zeta_3(x, y) = x + y - 1$. -/
noncomputable def frankeInterface3 (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0 + z 1 - 1
@[simp, grind =] theorem frankeInterface3_apply (z : EuclideanSpace ℝ (Fin 2)) :
    frankeInterface3 z = z 0 + z 1 - 1 := by rfl
/-- Piecewise-smooth benchmark $f_3$ with diagonal jump discontinuity. -/
noncomputable def frankeDisc3 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ frankeInterface3 z then 1 + frankesFunction z else frankesFunction z
theorem frankeDisc3_def (z : EuclideanSpace ℝ (Fin 2)) : frankeDisc3 z =
    if 0 ≤ frankeInterface3 z then 1 + frankesFunction z else frankesFunction z := by rfl

/-- Circular interface $\zeta(x, y) = (x - 1/2)^2 + (y - 1/2)^2 - (1/4)^2$. -/
noncomputable def trigInterface (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0 - 1 / 2) ^ 2 + (z 1 - 1 / 2) ^ 2 - (1 / 4 : ℝ) ^ 2
@[simp, grind =] theorem trigInterface_apply (z : EuclideanSpace ℝ (Fin 2)) :
    trigInterface z = (z 0 - 1 / 2) ^ 2 + (z 1 - 1 / 2) ^ 2 - (1 / 4 : ℝ) ^ 2 := by rfl
/-- Trigonometric piecewise-smooth benchmark across `trigInterface`. -/
noncomputable def trigDiscBenchmark (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ trigInterface z then Real.sin (z 0 * z 1) else Real.cos (z 0 * z 1)
theorem trigDiscBenchmark_def (z : EuclideanSpace ℝ (Fin 2)) : trigDiscBenchmark z =
    if 0 ≤ trigInterface z then Real.sin (z 0 * z 1) else Real.cos (z 0 * z 1) := by rfl

/-- Limit of `frankeDisc1` from `{z | frankeInterface1 z < 0}` at `z₀` equals `frankesFunction z₀`.
-/
theorem tendsto_frankeDisc1_neg (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto frankeDisc1 (𝓝[{z | frankeInterface1 z < 0}] z₀) (𝓝 (frankesFunction z₀)) :=
  (contDiff_frankesFunction.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact (ite_eq_right_iff.mpr fun hge ↦ absurd hz (not_lt.mpr hge)).symm)

/-- Unit jump of `frankeDisc1` at every point `z₀` on `frankeInterface1 z₀ = 0`. -/
theorem frankeDisc1_jump_at_zero {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : frankeInterface1 z₀ = 0) :
    frankeDisc1 z₀ = 1 + frankesFunction z₀ ∧ frankeDisc1 z₀ ≠ frankesFunction z₀ := by
  have hval : frankeDisc1 z₀ = 1 + frankesFunction z₀ := by
    rw [frankeDisc1_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hz₀ ▸ le_rfl) hn
  exact ⟨hval, by linarith⟩

/-- Limit of `frankeDisc3` from `{z | frankeInterface3 z < 0}` at `z₀` equals `frankesFunction z₀`.
-/
theorem tendsto_frankeDisc3_neg (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto frankeDisc3 (𝓝[{z | frankeInterface3 z < 0}] z₀) (𝓝 (frankesFunction z₀)) :=
  (contDiff_frankesFunction.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact (ite_eq_right_iff.mpr fun hge ↦ absurd hz (not_lt.mpr hge)).symm)

/-- Unit jump of `frankeDisc3` at every point `z₀` on `frankeInterface3 z₀ = 0`. -/
theorem frankeDisc3_jump_at_zero {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : frankeInterface3 z₀ = 0) :
    frankeDisc3 z₀ = 1 + frankesFunction z₀ ∧ frankeDisc3 z₀ ≠ frankesFunction z₀ := by
  have hval : frankeDisc3 z₀ = 1 + frankesFunction z₀ := by
    rw [frankeDisc3_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hz₀ ▸ le_rfl) hn
  exact ⟨hval, by linarith⟩
end Benchmarks

/-! ### 4. Discrete Error Norms (`MAE`, `RMSE`) and Empirical Convergence Rates -/
section ConvergenceMetrics
/-- Maximum absolute error $\mathrm{MAE}_l = \max_k |f(\hat{x}_k) - \mathcal{I}(\hat{x}_k)|$ on a
nonempty finite evaluation sample `xhat : ι → EuclideanSpace ℝ (Fin n)` (line 438). -/
noncomputable def discreteMAE {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |f (xhat k) - I_op (xhat k)|)
theorem discreteMAE_def {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    discreteMAE f I_op xhat =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |f (xhat k) - I_op (xhat k)|) := by rfl

/-- Root mean square error $\mathrm{RMSE}_l = \left(\frac{1}{|\iota|} \sum_k
(f(\hat{x}_k) - \mathcal{I}(\hat{x}_k))^2\right)^{1/2}$ (line 438). -/
noncomputable def discreteRMSE {n : ℕ} {ι : Type*} [Fintype ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ k : ι, (f (xhat k) - I_op (xhat k)) ^ 2)
theorem discreteRMSE_def {n : ℕ} {ι : Type*} [Fintype ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    discreteRMSE f I_op xhat =
      Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ k : ι, (f (xhat k) - I_op (xhat k)) ^ 2) := by rfl

/-- Empirical convergence rate $r_l = \frac{\log(e_{l-1} / e_l)}{\log(h_{l-1} / h_l)}$ between
consecutive mesh levels (line 439). -/
noncomputable def empiricalConvRate (ePrev eCurr hPrev hCurr : ℝ) : ℝ :=
  Real.log (ePrev / eCurr) / Real.log (hPrev / hCurr)
theorem empiricalConvRate_def (ePrev eCurr hPrev hCurr : ℝ) :
    empiricalConvRate ePrev eCurr hPrev hCurr =
      Real.log (ePrev / eCurr) / Real.log (hPrev / hCurr) := by rfl
@[simp, grind =] theorem empiricalConvRate_apply (ePrev eCurr hPrev hCurr : ℝ) :
    empiricalConvRate ePrev eCurr hPrev hCurr =
      Real.log (ePrev / eCurr) / Real.log (hPrev / hCurr) := by rfl

/-- Nonnegativity of `discreteMAE`. -/
theorem discreteMAE_nonneg {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    0 ≤ discreteMAE f I_op xhat := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |f (xhat k) - I_op (xhat k)|) (Finset.mem_univ k₀))

/-- Nonnegativity of `discreteRMSE`. -/
theorem discreteRMSE_nonneg {n : ℕ} {ι : Type*} [Fintype ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    0 ≤ discreteRMSE f I_op xhat := Real.sqrt_nonneg _

/-- Norm comparison `discreteRMSE ≤ discreteMAE` on any nonempty finite sample. -/
theorem discreteRMSE_le_discreteMAE {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    discreteRMSE f I_op xhat ≤ discreteMAE f I_op xhat := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteRMSE_def, ← Real.sqrt_sq (discreteMAE_nonneg f I_op xhat)]
  refine Real.sqrt_le_sqrt ?_
  have hle : ∑ k : ι, (f (xhat k) - I_op (xhat k)) ^ 2 ≤
      ∑ _k : ι, (discreteMAE f I_op xhat) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [← sq_abs (f (xhat k) - I_op (xhat k))]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |f (xhat j) - I_op (xhat j)|) (Finset.mem_univ k)) 2
  exact (mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hN.le)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN.ne'])

/-- Inverse norm comparison `discreteMAE ≤ √|ι| * discreteRMSE` on any nonempty finite sample. -/
theorem discreteMAE_le_sqrt_card_mul_discreteRMSE {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (f I_op : EuclideanSpace ℝ (Fin n) → ℝ) (xhat : ι → EuclideanSpace ℝ (Fin n)) :
    discreteMAE f I_op xhat ≤ Real.sqrt (Fintype.card ι : ℝ) * discreteRMSE f I_op xhat := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteMAE_def, Finset.sup'_le_iff]; intro k _
  rw [discreteRMSE_def, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j : ι ↦ (f (xhat j) - I_op (xhat j)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans_eq (by field_simp [hN.ne']))

/-- **Exact power-law order recovery**: if $e_{l-1} = C h_{l-1}^p$ and $e_l = C h_l^p$ with
`0 < C`, `0 < hCurr`, and `hCurr < hPrev`, then `empiricalConvRate` recovers `p`. -/
theorem empiricalConvRate_power_law {C p hPrev hCurr : ℝ}
    (hC : 0 < C) (hhCurr : 0 < hCurr) (hh : hCurr < hPrev) :
    empiricalConvRate (C * hPrev ^ p) (C * hCurr ^ p) hPrev hCurr = p := by
  rw [empiricalConvRate_def, mul_div_mul_left _ _ hC.ne',
    ← Real.div_rpow (hhCurr.trans hh).le hhCurr.le p,
    Real.log_rpow (div_pos (hhCurr.trans hh) hhCurr) p,
    mul_div_cancel_right₀ p (Real.log_pos ((one_lt_div hhCurr).mpr hh)).ne']

/-- Regular dyadic tensor-product grid `{(i / 2^l, j / 2^l) : 0 ≤ i, j ≤ 2^l}` on `[0, 1]^2`
(Section 6.1, line 434). -/
@[expose] noncomputable def unitGrid2D (l : ℕ) :
    Fin (2 ^ l + 1) × Fin (2 ^ l + 1) → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ WithLp.toLp 2 ![(p.1.1 : ℝ) / (2 : ℝ) ^ l, (p.2.1 : ℝ) / (2 : ℝ) ^ l]

/-- Definitional formula for `unitGrid2D`. -/
theorem unitGrid2D_def (l : ℕ) (p : Fin (2 ^ l + 1) × Fin (2 ^ l + 1)) :
    unitGrid2D l p = WithLp.toLp 2 ![(p.1.1 : ℝ) / (2 : ℝ) ^ l, (p.2.1 : ℝ) / (2 : ℝ) ^ l] := rfl

/-- The dyadic grid `unitGrid2D l` has `(2^l + 1)^2` distinct points. -/
theorem card_unitGrid2D (l : ℕ) :
    Fintype.card (Fin (2 ^ l + 1) × Fin (2 ^ l + 1)) = (2 ^ l + 1) ^ 2 := by
  simp [sq]

/-- Fill distance upper bound `h_{X_l, [0, 1]^2} ≤ √2 / 2^{l + 1}` for the dyadic grid
`unitGrid2D l` on `[0, 1]^2` (Section 6.1, line 434). -/
theorem fillDistance_unitGrid2D_le (l : ℕ) :
    Metric.fillDistance (Set.range (unitGrid2D l))
        {z : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, z i ∈ Set.Icc (0 : ℝ) 1} ≤
      Real.sqrt 2 / (2 : ℝ) ^ (l + 1) := by
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, z i ∈ Set.Icc (0 : ℝ) 1}
  have hΩ_ne : Ω.Nonempty := ⟨WithLp.toLp 2 ![0, 0], fun i ↦ by fin_cases i <;> simp⟩
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc0 : ‖z 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [(hz 0).1, (hz 0).2]
    have hc1 : ‖z 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [(hz 1).1, (hz 1).2]
    calc √(‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  rw [Metric.fillDistance_le_iff hΩ_ne hΩ_bdd]
  intro z hz
  have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ a : Fin (2 ^ l + 1), |t - (a.1 : ℝ) / (2 : ℝ) ^ l| ≤ 1 / (2 : ℝ) ^ (l + 1) := by
    intro t ht
    let m : ℕ := Nat.floor (t * (2 : ℝ) ^ l + 1 / 2)
    have hm_nn : 0 ≤ t * (2 : ℝ) ^ l + 1 / 2 := by linarith [ht.1, mul_nonneg ht.1 h2l_pos.le]
    have hm_le : m ≤ 2 ^ l := by
      have hfl : (m : ℝ) ≤ t * (2 : ℝ) ^ l + 1 / 2 := Nat.floor_le hm_nn
      have ht1 : t * (2 : ℝ) ^ l ≤ (2 : ℝ) ^ l := by nlinarith [ht.2]
      have hlt : (m : ℝ) < (2 : ℝ) ^ l + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
    have hfl_le : (m : ℝ) ≤ t * (2 : ℝ) ^ l + 1 / 2 := Nat.floor_le hm_nn
    have hlt_fl : t * (2 : ℝ) ^ l + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |t * (2 : ℝ) ^ l - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show t - (m : ℝ) / (2 : ℝ) ^ l = (t * (2 : ℝ) ^ l - (m : ℝ)) / (2 : ℝ) ^ l by
      field_simp [h2l_pos.ne'], abs_div, abs_of_pos h2l_pos]
    calc |t * (2 : ℝ) ^ l - (m : ℝ)| / (2 : ℝ) ^ l
        ≤ (1 / 2) / (2 : ℝ) ^ l := div_le_div_of_nonneg_right habs h2l_pos.le
      _ = 1 / (2 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
  obtain ⟨a₀, ha₀⟩ := hcoord (z 0) (hz 0)
  obtain ⟨a₁, ha₁⟩ := hcoord (z 1) (hz 1)
  have hdist : dist z (unitGrid2D l (a₀, a₁)) ≤ Real.sqrt 2 / (2 : ℝ) ^ (l + 1) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc0 : ‖(z - unitGrid2D l (a₀, a₁)) 0‖ ^ 2 ≤ (1 / (2 : ℝ) ^ (l + 1)) ^ 2 := by
      change ‖z 0 - (a₀.1 : ℝ) / (2 : ℝ) ^ l‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha₀ 2
    have hc1 : ‖(z - unitGrid2D l (a₀, a₁)) 1‖ ^ 2 ≤ (1 / (2 : ℝ) ^ (l + 1)) ^ 2 := by
      change ‖z 1 - (a₁.1 : ℝ) / (2 : ℝ) ^ l‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha₁ 2
    have hsum : ‖(z - unitGrid2D l (a₀, a₁)) 0‖ ^ 2 + ‖(z - unitGrid2D l (a₀, a₁)) 1‖ ^ 2 ≤
        2 * (1 / (2 : ℝ) ^ (l + 1)) ^ 2 := (add_le_add hc0 hc1).trans_eq (two_mul _).symm
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self (a₀, a₁))).trans hdist
end ConvergenceMetrics
end Papers.arxiv_2501_09381
