module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Minimizer Sets, `M`-Metric Basins, and Barrier Geometry

This module formalizes the local optimization geometry on `EuclideanSpace ℝ ι` induced by a
symmetric positive-definite preconditioner matrix `M : Matrix ι ι ℝ`:

1. **Local minimizer sets and infimum values**:
   `localMinSet`, `localMinVal`, and interior first-order stationarity
   `gradient_eq_zero_of_mem_localMinSet`.
2. **`M`-weighted set distance and metric basins**:
   `weightedSetDist`, triangle inequality and Lipschitz continuity (`continuous_weightedSetDist`),
   `metricBasin`, closedness and Borel measurability (`isClosed_metricBasin`,
   `measurableSet_metricBasin`), and the one-step overshoot lower bound
   `sub_lt_weightedNorm_of_mem_of_notMem_metricBasin`.
3. **Local PL, local `M`-Lipschitz gradient, and local quadratic-growth assumptions**:
   `HasLocalMPL`, `HasLocalMLipschitzGradOn`, local quadratic upper bound
   (`HasLocalMLipschitzGradOn.apply_le_quadratic_upper`), local gradient and gap bounds inside
   `metricBasin`, `HasLocalQuadraticGrowth`, the sub-barrier self-bounding gradient inequality
   `sub_localMinVal_ge_inv_two_mul_grad_sq_of_lt_barrier`, quadratic-model nonnegativity
   `quadratic_upper_nonneg_of_lt_barrier`, and the anisotropic `Fin 2` non-vacuity witness
   `anisotropic_quadratic_basin_witness_fin_two`.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».localMinSet`, `Papers.«arxiv-2511.19716».localMinSet_def`,
  `Papers.«arxiv-2511.19716».mem_localMinSet_iff`, `Papers.«arxiv-2511.19716».localMinSet_subset`,
  `Papers.«arxiv-2511.19716».localMinVal`, `Papers.«arxiv-2511.19716».localMinVal_def`,
  `Papers.«arxiv-2511.19716».localMinVal_eq_apply`, `Papers.«arxiv-2511.19716».localMinVal_le`,
  `Papers.«arxiv-2511.19716».gradient_eq_zero_of_mem_localMinSet`.
- `Papers.«arxiv-2511.19716».weightedSetDist`, `Papers.«arxiv-2511.19716».weightedSetDist_def`,
  `Papers.«arxiv-2511.19716».weightedSetDist_nonneg`,
  `Papers.«arxiv-2511.19716».weightedSetDist_le_of_mem`,
  `Papers.«arxiv-2511.19716».weightedSetDist_eq_zero_of_mem`,
  `Papers.«arxiv-2511.19716».weightedSetDist_le_add_weightedNorm`,
  `Papers.«arxiv-2511.19716».continuous_weightedSetDist`.
- `Papers.«arxiv-2511.19716».metricBasin`, `Papers.«arxiv-2511.19716».metricBasin_def`,
  `Papers.«arxiv-2511.19716».mem_metricBasin_iff`, `Papers.«arxiv-2511.19716».subset_metricBasin`,
  `Papers.«arxiv-2511.19716».metricBasin_mono`, `Papers.«arxiv-2511.19716».isClosed_metricBasin`,
  `Papers.«arxiv-2511.19716».measurableSet_metricBasin`,
  `Papers.«arxiv-2511.19716».sub_lt_weightedNorm_of_mem_of_notMem_metricBasin`.
- `Papers.«arxiv-2511.19716».HasLocalMPL`, `Papers.«arxiv-2511.19716».hasLocalMPL_def`,
  `Papers.«arxiv-2511.19716».hasLocalMPL_iff`, `Papers.«arxiv-2511.19716».HasLocalMPL.pos`,
  `Papers.«arxiv-2511.19716».HasLocalMPL.two_mul_sub_le`.
- `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn`,
  `Papers.«arxiv-2511.19716».hasLocalMLipschitzGradOn_def`,
  `Papers.«arxiv-2511.19716».hasLocalMLipschitzGradOn_iff`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.apply_le_quadratic_upper`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.weightedNorm_inv_grad_le_of_mem_metricBasin`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.sub_localMinVal_le_of_mem_metricBasin`.
- `Papers.«arxiv-2511.19716».HasLocalQuadraticGrowth`,
  `Papers.«arxiv-2511.19716».hasLocalQuadraticGrowth_def`,
  `Papers.«arxiv-2511.19716».hasLocalQuadraticGrowth_iff`,
  `Papers.«arxiv-2511.19716».HasLocalQuadraticGrowth.pos`,
  `Papers.«arxiv-2511.19716».HasLocalQuadraticGrowth.le_sub_localMinVal`.
- `Papers.«arxiv-2511.19716».sub_localMinVal_ge_inv_two_mul_grad_sq_of_lt_barrier`,
  `Papers.«arxiv-2511.19716».quadratic_upper_nonneg_of_lt_barrier`,
  `Papers.«arxiv-2511.19716».anisotropic_quadratic_basin_witness_fin_two`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{sec:local}`: `Papers.«arxiv-2511.19716».localMinSet`,
  `Papers.«arxiv-2511.19716».localMinVal`, `Papers.«arxiv-2511.19716».weightedSetDist`,
  `Papers.«arxiv-2511.19716».metricBasin`,
  `Papers.«arxiv-2511.19716».sub_lt_weightedNorm_of_mem_of_notMem_metricBasin`.
- `\label{assumption:localPL}`: `Papers.«arxiv-2511.19716».HasLocalMPL`.
- `\label{assumption:localL-PL}`: `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.apply_le_quadratic_upper`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.weightedNorm_inv_grad_le_of_mem_metricBasin`,
  `Papers.«arxiv-2511.19716».HasLocalMLipschitzGradOn.sub_localMinVal_le_of_mem_metricBasin`.
- `\label{assumption:localQG}`: `Papers.«arxiv-2511.19716».HasLocalQuadraticGrowth`,
  `Papers.«arxiv-2511.19716».sub_localMinVal_ge_inv_two_mul_grad_sq_of_lt_barrier`,
  `Papers.«arxiv-2511.19716».quadratic_upper_nonneg_of_lt_barrier`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter InnerProductSpace Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace NNReal

/-! ### Local Minimizer Sets -/

section LocalMinima

variable {ι : Type*}

/-- The local minimizer set `{s ∈ U | ∀ w ∈ U, F s ≤ F w}` of `F` within a region `U`. -/
def localMinSet (U : Set (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℝ) :
    Set (EuclideanSpace ℝ ι) := {s ∈ U | ∀ w ∈ U, F s ≤ F w}

theorem localMinSet_def (U : Set (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℝ) :
    localMinSet U F = {s ∈ U | ∀ w ∈ U, F s ≤ F w} := by rfl

@[simp, grind =]
theorem mem_localMinSet_iff {U : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → ℝ}
    {s : EuclideanSpace ℝ ι} : s ∈ localMinSet U F ↔ s ∈ U ∧ ∀ w ∈ U, F s ≤ F w := by
  rw [localMinSet_def]; rfl

/-- Inclusion `localMinSet U F ⊆ U`. -/
theorem localMinSet_subset (U : Set (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℝ) :
    localMinSet U F ⊆ U := by exact fun _ hs ↦ (mem_localMinSet_iff.mp hs).1

/-- The infimum value `sInf (F '' U)` of `F` over `U`. -/
noncomputable def localMinVal (U : Set (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  sInf (F '' U)

theorem localMinVal_def (U : Set (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℝ) :
    localMinVal U F = sInf (F '' U) := by rfl

/-- At every point `s ∈ localMinSet U F`, `localMinVal U F = F s`. -/
theorem localMinVal_eq_apply {U : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → ℝ}
    {s : EuclideanSpace ℝ ι} (hs : s ∈ localMinSet U F) : localMinVal U F = F s := by
  rw [localMinVal_def]
  exact IsLeast.csInf_eq ⟨⟨s, hs.1, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hs.2 w hw⟩

/-- Whenever `localMinSet U F` is nonempty, `localMinVal U F ≤ F w` for every `w ∈ U`. -/
theorem localMinVal_le {U : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → ℝ}
    (hS : (localMinSet U F).Nonempty) {w : EuclideanSpace ℝ ι} (hw : w ∈ U) :
    localMinVal U F ≤ F w := by
  obtain ⟨s, hs⟩ := hS; rw [localMinVal_eq_apply hs]; exact hs.2 w hw

variable [Fintype ι]

/-- First-order interior stationarity: if `U` is open, `F` is differentiable at `s`, and
`s ∈ localMinSet U F`, then `gradient F s = 0`. -/
theorem gradient_eq_zero_of_mem_localMinSet {U : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ} {s : EuclideanSpace ℝ ι} (hU : IsOpen U)
    (hd : DifferentiableAt ℝ F s) (hs : s ∈ localMinSet U F) :
    gradient F s = 0 := by
  have hloc : IsLocalMin F s := eventually_of_mem (hU.mem_nhds hs.1) fun w hw ↦ hs.2 w hw
  have hf0 := hloc.hasFDerivAt_eq_zero hd.hasGradientAt.hasFDerivAt
  exact (toDual ℝ (EuclideanSpace ℝ ι)).injective (hf0.trans (map_zero _).symm)

end LocalMinima

/-! ### `M`-Metric Basins, Curvature Assumptions, and Barrier Lemmas -/

section LocalBasinGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `M`-weighted distance `inf_{s ∈ S} weightedNorm M (w - s)` from `w` to a set `S`. -/
noncomputable def weightedSetDist (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι)
    (S : Set (EuclideanSpace ℝ ι)) : ℝ :=
  sInf ((fun s ↦ Matrix.weightedNorm M (w - s)) '' S)

theorem weightedSetDist_def (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι)
    (S : Set (EuclideanSpace ℝ ι)) :
    weightedSetDist M w S = sInf ((fun s ↦ Matrix.weightedNorm M (w - s)) '' S) := by rfl

/-- Nonnegativity of `weightedSetDist`. -/
theorem weightedSetDist_nonneg (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι)
    (S : Set (EuclideanSpace ℝ ι)) : 0 ≤ weightedSetDist M w S := by
  rw [weightedSetDist_def]
  exact Real.sInf_nonneg (by rintro _ ⟨s, _, rfl⟩; exact Matrix.weightedNorm_nonneg M (w - s))

/-- Upper bound `weightedSetDist M w S ≤ weightedNorm M (w - s)` for any `s ∈ S`. -/
theorem weightedSetDist_le_of_mem (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι)
    {S : Set (EuclideanSpace ℝ ι)} {s : EuclideanSpace ℝ ι} (hs : s ∈ S) :
    weightedSetDist M w S ≤ Matrix.weightedNorm M (w - s) := by
  rw [weightedSetDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨s', _, rfl⟩; exact Matrix.weightedNorm_nonneg M (w - s')⟩
    ⟨s, hs, rfl⟩

/-- At any point `w ∈ S`, `weightedSetDist M w S = 0`. -/
theorem weightedSetDist_eq_zero_of_mem (M : Matrix ι ι ℝ) {w : EuclideanSpace ℝ ι}
    {S : Set (EuclideanSpace ℝ ι)} (hw : w ∈ S) : weightedSetDist M w S = 0 :=
  le_antisymm
    ((weightedSetDist_le_of_mem M w hw).trans_eq (by rw [sub_self, Matrix.weightedNorm_zero]))
    (weightedSetDist_nonneg M w S)

/-- Triangle inequality `weightedSetDist M w₁ S ≤ weightedSetDist M w₂ S + weightedNorm M (w₁ - w₂)`
when `S` is nonempty and `M` is positive semidefinite. -/
theorem weightedSetDist_le_add_weightedNorm {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)}
    (hS : S.Nonempty) (hM : M.PosSemidef) (w₁ w₂ : EuclideanSpace ℝ ι) :
    weightedSetDist M w₁ S ≤ weightedSetDist M w₂ S + Matrix.weightedNorm M (w₁ - w₂) := by
  have hle : weightedSetDist M w₁ S - Matrix.weightedNorm M (w₁ - w₂) ≤ weightedSetDist M w₂ S := by
    rw [weightedSetDist_def M w₂ S]; refine le_csInf (hS.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have htri : Matrix.weightedNorm M (w₁ - s) ≤
        Matrix.weightedNorm M (w₁ - w₂) + Matrix.weightedNorm M (w₂ - s) := by
      rw [show w₁ - s = (w₁ - w₂) + (w₂ - s) by abel]
      exact Matrix.weightedNorm_add_le_of_posSemidef hM (w₁ - w₂) (w₂ - s)
    linarith [weightedSetDist_le_of_mem M w₁ hs]
  linarith

/-- Continuity of `w ↦ weightedSetDist M w S` when `S.Nonempty` and `M.PosSemidef`. -/
theorem continuous_weightedSetDist {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)}
    (hS : S.Nonempty) (hM : M.PosSemidef) : Continuous (fun w ↦ weightedSetDist M w S) := by
  let K : ℝ≥0 := Real.toNNReal ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)‖
  refine (LipschitzWith.of_dist_le_mul (K := K) fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)]
  have h1 := weightedSetDist_le_add_weightedNorm hS hM w₁ w₂
  have h2 := weightedSetDist_le_add_weightedNorm hS hM w₂ w₁
  rw [show w₂ - w₁ = -(w₁ - w₂) by abel, Matrix.weightedNorm_neg] at h2
  have habs : |weightedSetDist M w₁ S - weightedSetDist M w₂ S| ≤
      Matrix.weightedNorm M (w₁ - w₂) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Matrix.weightedNorm_eq_norm_sqrt hM, ← Matrix.toEuclideanCLM_apply] at habs
  exact habs.trans ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)).le_opNorm (w₁ - w₂))

/-- The `M`-metric neighborhood `{w | weightedSetDist M w S ≤ r}` of radius `r` around `S`. -/
def metricBasin (M : Matrix ι ι ℝ) (S : Set (EuclideanSpace ℝ ι)) (r : ℝ) :
    Set (EuclideanSpace ℝ ι) := {w | weightedSetDist M w S ≤ r}

theorem metricBasin_def (M : Matrix ι ι ℝ) (S : Set (EuclideanSpace ℝ ι)) (r : ℝ) :
    metricBasin M S r = {w | weightedSetDist M w S ≤ r} := by rfl

@[simp, grind =] theorem mem_metricBasin_iff {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)}
    {r : ℝ} {w : EuclideanSpace ℝ ι} : w ∈ metricBasin M S r ↔ weightedSetDist M w S ≤ r := by
  rw [metricBasin_def]; rfl

/-- Inclusion `S ⊆ metricBasin M S r` whenever `0 ≤ r`. -/
theorem subset_metricBasin {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    (hr : 0 ≤ r) : S ⊆ metricBasin M S r :=
  fun _ hs ↦ mem_metricBasin_iff.mpr ((weightedSetDist_eq_zero_of_mem M hs).trans_le hr)

/-- Monotonicity of `metricBasin M S r` in the radius `r`. -/
theorem metricBasin_mono (M : Matrix ι ι ℝ) (S : Set (EuclideanSpace ℝ ι)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : metricBasin M S r₁ ⊆ metricBasin M S r₂ :=
  fun _ hw ↦ (mem_metricBasin_iff.mp hw).trans hr

/-- Closedness of `metricBasin M S r` when `S.Nonempty` and `M.PosSemidef`. -/
theorem isClosed_metricBasin {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)}
    (hS : S.Nonempty) (hM : M.PosSemidef) (r : ℝ) : IsClosed (metricBasin M S r) := by
  rw [metricBasin_def]; exact isClosed_le (continuous_weightedSetDist hS hM) continuous_const

/-- Borel measurability of `metricBasin M S r` when `S.Nonempty` and `M.PosSemidef`. -/
theorem measurableSet_metricBasin {M : Matrix ι ι ℝ} {S : Set (EuclideanSpace ℝ ι)}
    (hS : S.Nonempty) (hM : M.PosSemidef) (r : ℝ) : MeasurableSet (metricBasin M S r) :=
  (isClosed_metricBasin hS hM r).measurableSet

/-- One-step overshoot distance lower bound: if `w ∈ metricBasin M S r` and
`w' ∉ metricBasin M S r_plus` (`S.Nonempty`, `M.PosSemidef`), then
`r_plus - r < weightedNorm M (w' - w)`. -/
theorem sub_lt_weightedNorm_of_mem_of_notMem_metricBasin {M : Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ} (hS : S.Nonempty) (hM : M.PosSemidef)
    {w w' : EuclideanSpace ℝ ι} (hw : w ∈ metricBasin M S r)
    (hw' : w' ∉ metricBasin M S r_plus) : r_plus - r < Matrix.weightedNorm M (w' - w) := by
  rw [mem_metricBasin_iff] at hw hw'; push Not at hw'
  linarith [weightedSetDist_le_add_weightedNorm hS hM w' w]

/-- Local `M`-Polyak–Łojasiewicz inequality on `metricBasin M (localMinSet U F) r` (`μPL > 0`). -/
def HasLocalMPL (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r μPL : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < μPL ∧ ∀ w ∈ metricBasin M (localMinSet U F) r,
    2 * μPL * (F w - localMinVal U F) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2

theorem hasLocalMPL_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r μPL : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) : HasLocalMPL M U r μPL F =
      (0 < μPL ∧ ∀ w ∈ metricBasin M (localMinSet U F) r,
        2 * μPL * (F w - localMinVal U F) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2) := by rfl

@[grind =] theorem hasLocalMPL_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r μPL : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} : HasLocalMPL M U r μPL F ↔
      0 < μPL ∧ ∀ w ∈ metricBasin M (localMinSet U F) r,
        2 * μPL * (F w - localMinVal U F) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
  rw [hasLocalMPL_def]

/-- Strict positivity of the local `M`-PL constant `μPL`. -/
theorem HasLocalMPL.pos {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r μPL : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (h : HasLocalMPL M U r μPL F) : 0 < μPL := by exact h.1

/-- Pointwise local `M`-PL inequality for `w ∈ metricBasin M (localMinSet U F) r`. -/
theorem HasLocalMPL.two_mul_sub_le {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r μPL : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (h : HasLocalMPL M U r μPL F) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ metricBasin M (localMinSet U F) r) :
    2 * μPL * (F w - localMinVal U F) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
  exact h.2 w hw

/-- Local `M`-Lipschitz gradient smoothness of `F` (`L > 0`) on an open convex set `V`. -/
def HasLocalMLipschitzGradOn (M : Matrix ι ι ℝ) (V : Set (EuclideanSpace ℝ ι)) (L : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsOpen V ∧ Convex ℝ V ∧ 0 < L ∧ DifferentiableOn ℝ F V ∧ ∀ w_bar ∈ V, ∀ w ∈ V,
    Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
      L * Matrix.weightedNorm M (w_bar - w)

theorem hasLocalMLipschitzGradOn_def (M : Matrix ι ι ℝ) (V : Set (EuclideanSpace ℝ ι)) (L : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) : HasLocalMLipschitzGradOn M V L F =
      (IsOpen V ∧ Convex ℝ V ∧ 0 < L ∧ DifferentiableOn ℝ F V ∧ ∀ w_bar ∈ V, ∀ w ∈ V,
        Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
          L * Matrix.weightedNorm M (w_bar - w)) := by rfl

@[grind =]
theorem hasLocalMLipschitzGradOn_iff {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} : HasLocalMLipschitzGradOn M V L F ↔
      IsOpen V ∧ Convex ℝ V ∧ 0 < L ∧ DifferentiableOn ℝ F V ∧ ∀ w_bar ∈ V, ∀ w ∈ V,
        Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
          L * Matrix.weightedNorm M (w_bar - w) := by rw [hasLocalMLipschitzGradOn_def]

/-- Openness of `V` in `HasLocalMLipschitzGradOn M V L F`. -/
theorem HasLocalMLipschitzGradOn.isOpen {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hL : HasLocalMLipschitzGradOn M V L F) : IsOpen V := by exact hL.1

/-- Convexity of `V` in `HasLocalMLipschitzGradOn M V L F`. -/
theorem HasLocalMLipschitzGradOn.convex {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hL : HasLocalMLipschitzGradOn M V L F) : Convex ℝ V := by
  exact hL.2.1

/-- Strict positivity of `L` in `HasLocalMLipschitzGradOn M V L F`. -/
theorem HasLocalMLipschitzGradOn.pos {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hL : HasLocalMLipschitzGradOn M V L F) : 0 < L := by
  exact hL.2.2.1

/-- Differentiability of `F` on `V` under `HasLocalMLipschitzGradOn M V L F`. -/
theorem HasLocalMLipschitzGradOn.differentiableOn {M : Matrix ι ι ℝ}
    {V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) : DifferentiableOn ℝ F V := by exact hL.2.2.2.1

/-- Pointwise differentiability of `F` at every `w ∈ V` under `HasLocalMLipschitzGradOn`. -/
theorem HasLocalMLipschitzGradOn.differentiableAt {M : Matrix ι ι ℝ}
    {V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) {w : EuclideanSpace ℝ ι} (hw : w ∈ V) :
    DifferentiableAt ℝ F w :=
  (hL.differentiableOn w hw).differentiableAt (hL.isOpen.mem_nhds hw)

/-- Dual-norm `M`-Lipschitz gradient bound on `V`. -/
theorem HasLocalMLipschitzGradOn.weightedNorm_sub_le {M : Matrix ι ι ℝ}
    {V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) {w_bar w : EuclideanSpace ℝ ι}
    (hw_bar : w_bar ∈ V) (hw : w ∈ V) :
    Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
      L * Matrix.weightedNorm M (w_bar - w) := by exact hL.2.2.2.2 w_bar hw_bar w hw

/-- Continuity of `F` on `V` under `HasLocalMLipschitzGradOn M V L F`. -/
theorem HasLocalMLipschitzGradOn.continuousOn_F {M : Matrix ι ι ℝ}
    {V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) : ContinuousOn F V := hL.differentiableOn.continuousOn

/-- Local quadratic upper bound along any segment contained in the convex open neighborhood `V`. -/
theorem HasLocalMLipschitzGradOn.apply_le_quadratic_upper {M : Matrix ι ι ℝ}
    {V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef)
    (hL : HasLocalMLipschitzGradOn M V L F) {w w_bar : EuclideanSpace ℝ ι} (hw : w ∈ V)
    (hw_bar : w_bar ∈ V) :
    F w_bar ≤ F w + ⟪gradient F w, w_bar - w⟫_ℝ +
      (L / 2) * Matrix.weightedNorm M (w_bar - w) ^ 2 := by
  let d := w_bar - w
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ w + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦ by
    have heq : γ t = (1 - t) • w + t • w_bar := by dsimp only [γ, d]; module
    rw [heq]
    exact hL.convex hw hw_bar (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let φ : ℝ → ℝ := fun t ↦
    F w + t * ⟪gradient F w, d⟫_ℝ + (L / 2) * Matrix.weightedNorm M d ^ 2 * t ^ 2 - F (γ t)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (L * Matrix.weightedNorm M d ^ 2 * t -
        ⟪gradient F (γ t) - gradient F w, d⟫_ℝ) t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add w
    have h1 : HasDerivAt (fun s : ℝ ↦ F (γ s)) ⟪gradient F (γ t), d⟫_ℝ t := by
      simpa [Function.comp_def, toDual_apply_apply] using
        (hL.differentiableAt (hγ_mem t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ F w + s * ⟪gradient F w, d⟫_ℝ) ⟪gradient F w, d⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪gradient F w, d⟫_ℝ).const_add (F w)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * Matrix.weightedNorm M d ^ 2 * s ^ 2)
        (L * Matrix.weightedNorm M d ^ 2 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul ((L / 2) * Matrix.weightedNorm M d ^ 2)).congr_deriv (by ring)
    exact ((h2.add h3).sub h1).congr_deriv (by rw [inner_sub_left]; ring)
  have hφ_mono : MonotoneOn φ (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht_cc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hφ_deriv t ht_cc).deriv]
      have hcs := Matrix.inner_le_weightedNorm_inv_mul_weightedNorm hM
        (gradient F (γ t) - gradient F w) d
      have hlip := hL.weightedNorm_sub_le (hγ_mem t ht_cc) hw
      rw [show γ t - w = t • d by simp [γ], Matrix.weightedNorm_smul,
        abs_of_nonneg ht_cc.1] at hlip
      have hprod : ⟪gradient F (γ t) - gradient F w, d⟫_ℝ ≤ L * Matrix.weightedNorm M d ^ 2 * t :=
        (hcs.trans (mul_le_mul_of_nonneg_right hlip
          (Matrix.weightedNorm_nonneg M d))).trans_eq (by ring)
      linarith
  have h01 : φ 0 ≤ φ 1 := hφ_mono (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = F w + ⟪gradient F w, w_bar - w⟫_ℝ +
      (L / 2) * Matrix.weightedNorm M (w_bar - w) ^ 2 - F w_bar := by simp [φ, γ, d, add_sub_cancel]
  linarith

private lemma gradient_eq_zero_of_mem_localMinSet_of_mem_V {M : Matrix ι ι ℝ}
    {U V : Set (EuclideanSpace ℝ ι)} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) (hVU : V ⊆ U) {s : EuclideanSpace ℝ ι}
    (hs : s ∈ localMinSet U F) (hsV : s ∈ V) :
    gradient F s = 0 := by
  have hloc : IsLocalMin F s :=
    eventually_of_mem (hL.isOpen.mem_nhds hsV) fun w hw ↦ hs.2 w (hVU hw)
  have hf0 := hloc.hasFDerivAt_eq_zero (hL.differentiableAt hsV).hasGradientAt.hasFDerivAt
  exact (toDual ℝ (EuclideanSpace ℝ ι)).injective (hf0.trans (map_zero _).symm)

/-- Local dual-norm gradient bound inside `metricBasin M (localMinSet U F) r`. -/
theorem HasLocalMLipschitzGradOn.weightedNorm_inv_grad_le_of_mem_metricBasin
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasLocalMLipschitzGradOn M V L F) (hS : (localMinSet U F).Nonempty) (hr : 0 ≤ r)
    (hsub : metricBasin M (localMinSet U F) r ⊆ V) (hVU : V ⊆ U) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ metricBasin M (localMinSet U F) r) :
    Matrix.weightedNorm M⁻¹ (gradient F w) ≤ L * weightedSetDist M w (localMinSet U F) ∧
      Matrix.weightedNorm M⁻¹ (gradient F w) ≤ L * r := by
  have hdist : Matrix.weightedNorm M⁻¹ (gradient F w) / L ≤
      weightedSetDist M w (localMinSet U F) := by
    rw [weightedSetDist_def]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsV : s ∈ V := hsub (subset_metricBasin hr hs)
    have hg0 : gradient F s = 0 := gradient_eq_zero_of_mem_localMinSet_of_mem_V hL hVU hs hsV
    have hlip := hL.weightedNorm_sub_le (hsub hw) hsV
    rw [hg0, sub_zero] at hlip
    exact (div_le_iff₀' hL.pos).mpr hlip
  have h1 : Matrix.weightedNorm M⁻¹ (gradient F w) ≤ L * weightedSetDist M w (localMinSet U F) :=
    (div_le_iff₀' hL.pos).mp hdist
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (mem_metricBasin_iff.mp hw) hL.pos.le)⟩

/-- Local suboptimality upper bound inside `metricBasin M (localMinSet U F) r`. -/
theorem HasLocalMLipschitzGradOn.sub_localMinVal_le_of_mem_metricBasin
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hL : HasLocalMLipschitzGradOn M V L F) (hS : (localMinSet U F).Nonempty)
    (hr : 0 ≤ r) (hsub : metricBasin M (localMinSet U F) r ⊆ V) (hVU : V ⊆ U)
    {w : EuclideanSpace ℝ ι} (hw : w ∈ metricBasin M (localMinSet U F) r) :
    F w - localMinVal U F ≤ (L / 2) * weightedSetDist M w (localMinSet U F) ^ 2 ∧
      F w - localMinVal U F ≤ (L / 2) * r ^ 2 := by
  have hgap_nn : 0 ≤ F w - localMinVal U F :=
    sub_nonneg.mpr (localMinVal_le hS (hVU (hsub hw)))
  have hL_pos : 0 < L := hL.pos
  have hsqrt_le : Real.sqrt ((2 / L) * (F w - localMinVal U F)) ≤
      weightedSetDist M w (localMinSet U F) := by
    rw [weightedSetDist_def]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsV : s ∈ V := hsub (subset_metricBasin hr hs)
    have hg0 : gradient F s = 0 := gradient_eq_zero_of_mem_localMinSet_of_mem_V hL hVU hs hsV
    have hupp := hL.apply_le_quadratic_upper hM hsV (hsub hw)
    rw [hg0, inner_zero_left, add_zero, ← localMinVal_eq_apply hs] at hupp
    have hdiv : (2 / L) * (F w - localMinVal U F) ≤ Matrix.weightedNorm M (w - s) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hupp)
        (by positivity : (0 : ℝ) ≤ 2 / L)
      rwa [← mul_assoc, show (2 / L) * (L / 2) = 1 by field_simp, one_mul] at hmul
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (Matrix.weightedNorm_nonneg M (w - s)))
  have hsq : (2 / L) * (F w - localMinVal U F) ≤ weightedSetDist M w (localMinSet U F) ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h
  have h1 : F w - localMinVal U F ≤ (L / 2) * weightedSetDist M w (localMinSet U F) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ L / 2)
    rwa [← mul_assoc, show (L / 2) * (2 / L) = 1 by field_simp, one_mul] at hmul
  have hd_nn : 0 ≤ weightedSetDist M w (localMinSet U F) :=
    weightedSetDist_nonneg M w (localMinSet U F)
  have h2 : F w - localMinVal U F ≤ (L / 2) * r ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq₀ hd_nn hr |>.mpr (mem_metricBasin_iff.mp hw)) (by positivity))
  exact ⟨h1, h2⟩

/-- Local quadratic growth on `metricBasin M (localMinSet U F) r_plus` (`αQG > 0`). -/
def HasLocalQuadraticGrowth (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r_plus αQG : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < αQG ∧ ∀ w ∈ metricBasin M (localMinSet U F) r_plus,
    (αQG / 2) * weightedSetDist M w (localMinSet U F) ^ 2 ≤ F w - localMinVal U F

theorem hasLocalQuadraticGrowth_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι))
    (r_plus αQG : ℝ) (F : EuclideanSpace ℝ ι → ℝ) : HasLocalQuadraticGrowth M U r_plus αQG F =
      (0 < αQG ∧ ∀ w ∈ metricBasin M (localMinSet U F) r_plus,
        (αQG / 2) * weightedSetDist M w (localMinSet U F) ^ 2 ≤ F w - localMinVal U F) := by rfl

@[grind =]
theorem hasLocalQuadraticGrowth_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)}
    {r_plus αQG : ℝ} {F : EuclideanSpace ℝ ι → ℝ} : HasLocalQuadraticGrowth M U r_plus αQG F ↔
      0 < αQG ∧ ∀ w ∈ metricBasin M (localMinSet U F) r_plus,
        (αQG / 2) * weightedSetDist M w (localMinSet U F) ^ 2 ≤ F w - localMinVal U F := by
  rw [hasLocalQuadraticGrowth_def]

/-- Strict positivity of the local quadratic-growth modulus `αQG`. -/
theorem HasLocalQuadraticGrowth.pos {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)}
    {r_plus αQG : ℝ} {F : EuclideanSpace ℝ ι → ℝ} (h : HasLocalQuadraticGrowth M U r_plus αQG F) :
    0 < αQG := by exact h.1

/-- Pointwise local quadratic-growth lower bound on `metricBasin M (localMinSet U F) r_plus`. -/
theorem HasLocalQuadraticGrowth.le_sub_localMinVal {M : Matrix ι ι ℝ}
    {U : Set (EuclideanSpace ℝ ι)} {r_plus αQG : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (h : HasLocalQuadraticGrowth M U r_plus αQG F) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ metricBasin M (localMinSet U F) r_plus) :
    (αQG / 2) * weightedSetDist M w (localMinSet U F) ^ 2 ≤ F w - localMinVal U F := by
  exact h.2 w hw

/-- Sub-barrier self-bounding gradient inequality in the `M`-geometry: if `M.PosDef`,
`(localMinSet U F).Nonempty`, `0 < r < r_plus`, `metricBasin M (localMinSet U F) r_plus ⊆ V ⊆ U`,
`F` has `L`-Lipschitz gradients on `V` and `αQG`-quadratic growth on `N_{r_+}`, and `w ∈ N_r` lies
strictly below the barrier `F w - localMinVal U F < (αQG / 2) * r²`, then
`(1 / (2 * L)) * weightedNorm M⁻¹ (gradient F w) ^ 2 ≤ F w - localMinVal U F`. -/
theorem sub_localMinVal_ge_inv_two_mul_grad_sq_of_lt_barrier
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r r_plus L αQG : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hS : (localMinSet U F).Nonempty)
    (hr : 0 < r) (hrr : r < r_plus) (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V)
    (hVU : V ⊆ U) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ metricBasin M (localMinSet U F) r)
    (hB : F w - localMinVal U F < (αQG / 2) * r ^ 2) :
    (1 / (2 * L)) * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 ≤ F w - localMinVal U F := by
  set S := localMinSet U F
  have hL_pos : 0 < L := hL.pos
  have hw_plus : w ∈ metricBasin M S r_plus := metricBasin_mono M S hrr.le hw
  have hwV : w ∈ V := hsub hw_plus
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ w - t • M⁻¹.toEuclideanLin (gradient F w)
  have hγ_upp : ∀ t : ℝ, γ t ∈ V →
      F (γ t) ≤ F w + (-t + (L / 2) * t ^ 2) * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
    intro t hγV
    have hupp := hL.apply_le_quadratic_upper hM hwV hγV
    have hdiff : γ t - w = -(t • M⁻¹.toEuclideanLin (gradient F w)) := by simp [γ]
    have hinner : ⟪gradient F w, γ t - w⟫_ℝ =
        -t * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
      rw [hdiff, inner_neg_right, inner_smul_right, Matrix.weightedNorm_inv_sq_eq_inner hM]; ring
    have hwn : Matrix.weightedNorm M (γ t - w) ^ 2 =
        t ^ 2 * Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
      rw [hdiff, Matrix.weightedNorm_neg, Matrix.weightedNorm_smul,
        Matrix.weightedNorm_toEuclideanLin_inv_eq hM, mul_pow, sq_abs]
    rw [hinner, hwn] at hupp; linarith
  by_cases hmem : γ (1 / L) ∈ metricBasin M S r_plus
  · have hγ1V : γ (1 / L) ∈ V := hsub hmem
    have hmin_le : localMinVal U F ≤ F (γ (1 / L)) := localMinVal_le hS (hVU hγ1V)
    have hupp := hγ_upp (1 / L) hγ1V
    rw [show -(1 / L) + (L / 2) * (1 / L) ^ 2 = -(1 / (2 * L)) by field_simp; ring] at hupp
    linarith
  · exfalso
    rw [mem_metricBasin_iff] at hmem; push Not at hmem
    let φ : ℝ → ℝ := fun t ↦ weightedSetDist M (γ t) S
    have hφ_cont : Continuous φ := (continuous_weightedSetDist hS hM.posSemidef).comp
      (continuous_const.sub (continuous_id.smul continuous_const))
    have hφ0_lt : φ 0 < r := by
      have hqg0 := hQG.le_sub_localMinVal hw_plus
      have hsq_lt : φ 0 ^ 2 < r ^ 2 := by
        dsimp only [φ]; rw [show γ 0 = w by simp [γ]]
        have hpos : 0 < αQG / 2 := half_pos hQG.pos
        nlinarith
      by_contra hge; push Not at hge
      linarith [sq_le_sq₀ hr.le (hr.le.trans hge) |>.mpr hge]
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 1 / L)
      hφ_cont.continuousOn ⟨hφ0_lt.le, hrr.le.trans hmem.le⟩
    have hγt₀_plus : γ t₀ ∈ metricBasin M S r_plus := by
      rw [mem_metricBasin_iff]; change φ t₀ ≤ r_plus; linarith
    have hqg_t₀ := hQG.le_sub_localMinVal hγt₀_plus
    change (αQG / 2) * φ t₀ ^ 2 ≤ F (γ t₀) - localMinVal U F at hqg_t₀
    rw [ht₀_eq] at hqg_t₀
    have hupp_t₀ := hγ_upp t₀ (hsub hγt₀_plus)
    have hcoef_nonpos : (-t₀ + (L / 2) * t₀ ^ 2) *
        Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 ≤ 0 := by
      have hhalf : (L / 2) * t₀ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left ht₀_mem.2 (by positivity : (0 : ℝ) ≤ L / 2)
        rwa [show (L / 2) * (1 / L) = 1 / 2 by field_simp] at this
      rw [show -t₀ + (L / 2) * t₀ ^ 2 = t₀ * ((L / 2) * t₀ - 1) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ht₀_mem.1 (by linarith)) (sq_nonneg _)
    linarith

/-- Nonnegativity of the quadratic smoothness upper model relative to `localMinVal U F` at any
point `w ∈ metricBasin M (localMinSet U F) r` strictly below the quadratic-growth barrier. -/
theorem quadratic_upper_nonneg_of_lt_barrier
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r r_plus L αQG : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hS : (localMinSet U F).Nonempty)
    (hr : 0 < r) (hrr : r < r_plus) (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V)
    (hVU : V ⊆ U) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) {w : EuclideanSpace ℝ ι}
    (hw : w ∈ metricBasin M (localMinSet U F) r)
    (hB : F w - localMinVal U F < (αQG / 2) * r ^ 2)
    (g : EuclideanSpace ℝ ι) (α : ℝ) :
    0 ≤ F w - localMinVal U F - α * ⟪gradient F w, M⁻¹.toEuclideanLin g⟫_ℝ +
      (L / 2) * α ^ 2 * Matrix.weightedNorm M⁻¹ g ^ 2 := by
  have hgrad_sq := sub_localMinVal_ge_inv_two_mul_grad_sq_of_lt_barrier
    hM hS hr hrr hsub hVU hL hQG hw hB
  have hL_pos : 0 < L := hL.pos
  set a := Matrix.weightedNorm M⁻¹ (gradient F w)
  set b := Matrix.weightedNorm M⁻¹ g
  have hcs : α * ⟪gradient F w, M⁻¹.toEuclideanLin g⟫_ℝ ≤ |α| * (a * b) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      simpa only [a, b, Matrix.weightedNorm_toEuclideanLin_inv_eq hM g] using
        Matrix.abs_inner_le_weightedNorm_inv_mul_weightedNorm hM
          (gradient F w) (M⁻¹.toEuclideanLin g)
  have hcomplete : (1 / (2 * L)) * (a - L * |α| * b) ^ 2 =
      (1 / (2 * L)) * a ^ 2 - |α| * (a * b) + (L / 2) * α ^ 2 * b ^ 2 := by
    calc (1 / (2 * L)) * (a - L * |α| * b) ^ 2
        = (1 / (2 * L)) * a ^ 2 - |α| * (a * b) + (L / 2) * |α| ^ 2 * b ^ 2 := by
            field_simp; ring
      _ = (1 / (2 * L)) * a ^ 2 - |α| * (a * b) + (L / 2) * α ^ 2 * b ^ 2 := by rw [sq_abs]
  have hnn : 0 ≤ (1 / (2 * L)) * (a - L * |α| * b) ^ 2 := by positivity
  linarith

end LocalBasinGeometry

/-! ### Joint Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `M = diag(1, 4)`:
`F(w) = (1 / 2) ‖w‖_M²` satisfies `HasLocalMPL M univ 1 1 F`,
`HasLocalMLipschitzGradOn M univ 1 F`, and `HasLocalQuadraticGrowth M univ 2 1 F`, with a nonzero
`w₀ ∈ metricBasin M (localMinSet univ F) 1` strictly below the quadratic-growth barrier. -/
theorem anisotropic_quadratic_basin_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
    let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    Nontrivial (Fin 2) ∧ M.PosDef ∧
      (localMinSet univ F).Nonempty ∧ HasLocalMPL M univ 1 1 F ∧
      HasLocalMLipschitzGradOn M univ 1 F ∧ HasLocalQuadraticGrowth M univ 2 1 F ∧
      w₀ ≠ 0 ∧ w₀ ∈ metricBasin M (localMinSet univ F) 1 ∧
      F w₀ - localMinVal univ F < (1 / 2 : ℝ) * 1 ^ 2 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
  set w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hF_eq : F = fun w ↦ (1 / 2 : ℝ) * ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) M w⟫_ℝ :=
    funext fun w ↦ by
      simp only [F, Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef, Matrix.toEuclideanCLM_apply]
  have hgrad_at : ∀ w, HasGradientAt F (M.toEuclideanLin w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, hF_eq]
    have hquad := (hasFDerivAt_id w).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt
    refine (hquad.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, toDual_apply_apply,
      Matrix.toEuclideanCLM_apply, smul_eq_mul]
    rw [Matrix.inner_toEuclideanLin_comm hM.isHermitian w v,
      real_inner_comm v (M.toEuclideanLin w)]
    ring
  have hF_diff : Differentiable ℝ F := fun w ↦ (hgrad_at w).differentiableAt
  have hF_grad : ∀ w, gradient F w = M.toEuclideanLin w := fun w ↦ (hgrad_at w).gradient
  have hF0 : F 0 = 0 := by change (1 / 2 : ℝ) * Matrix.weightedNorm M 0 ^ 2 = 0; simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ localMinSet univ F := ⟨mem_univ 0, fun w _ ↦ by
    rw [hF0]; exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
  have hmin0 : localMinVal univ F = 0 := (localMinVal_eq_apply h0_mem).trans hF0
  have hw₀_wn : Matrix.weightedNorm M w₀ = 1 / 2 := by
    have hw₀_M : M.toEuclideanLin w₀ = w₀ := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [M, w₀]
    rw [Matrix.weightedNorm_def, hw₀_M, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    simp [w₀, PiLp.norm_single]
  refine ⟨inferInstance, hM, ⟨0, h0_mem⟩,
    ⟨zero_lt_one, fun w _ ↦ by
      rw [hmin0, sub_zero, hF_grad, Matrix.weightedNorm_inv_toEuclideanLin_eq hM w]
      dsimp only [F]; ring_nf; exact le_rfl⟩,
    ⟨isOpen_univ, convex_univ, zero_lt_one, hF_diff.differentiableOn, fun w_bar _ w _ ↦ by
      rw [hF_grad, hF_grad, ← map_sub, Matrix.weightedNorm_inv_toEuclideanLin_eq hM (w_bar - w),
        one_mul]⟩,
    ⟨zero_lt_one, fun w _ ↦ by
      rw [hmin0, sub_zero]; dsimp only [F]
      have hd := weightedSetDist_le_of_mem M w h0_mem; rw [sub_zero] at hd
      nlinarith [weightedSetDist_nonneg M w (localMinSet univ F)]⟩,
    fun h ↦ by have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [w₀] at h1,
    mem_metricBasin_iff.mpr ((weightedSetDist_le_of_mem M w₀ h0_mem).trans
      (by rw [sub_zero, hw₀_wn]; norm_num)),
    by rw [hmin0, sub_zero, hw₀_wn]; norm_num⟩

end Witness

end Papers.arxiv_2511_19716
