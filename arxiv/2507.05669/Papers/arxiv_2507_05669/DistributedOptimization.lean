module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin, "A Fully
   Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its Application to
   Centralized Distributed Optimization", arXiv:2507.05669 (v2),
   https://arxiv.org/abs/2507.05669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RegularizedBregman
public import Papers.arxiv_2507_05669.Defs
public import Papers.arxiv_2507_05669.LinearConvergence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Application of Fully Adaptive Frank–Wolfe to Centralized Distributed Optimization

Formalization of Section 3 (Application to Distributed Optimization) and concrete non-degenerate
intended-domain single-step and trajectory witnesses on `EuclideanSpace ℝ (Fin 2)` for Vyguzov
and Stonyakin, *A Fully Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its
Application to Centralized Distributed Optimization* (`arXiv:2507.05669v2`).

## Main declarations

* `Papers.arxiv_2507_05669.distributedAvg`,
  `Papers.arxiv_2507_05669.hasGradientAt_distributedAvg`,
  `Papers.arxiv_2507_05669.strongConvexOn_distributedAvg`,
  `Papers.arxiv_2507_05669.lipschitzGrad_distributedAvg`: finite-network average objective
  `F(x) = (1 / |ι|) * ∑ j, f j x` together with its aggregate
  gradient, Euclidean `μEuk`-strong convexity, and `LEuk`-smoothness.
* `Papers.arxiv_2507_05669.HasStatisticalSimilarityOn`,
  `Papers.arxiv_2507_05669.HasLinearStatisticalSimilarityOn`: quadratic and Lipschitz gradient
  similarity conditions between global `F` and local `FTilde`.
* `Papers.arxiv_2507_05669.localPreconditionedPotential`,
  `Papers.arxiv_2507_05669.bregmanDivergence_localPreconditionedPotential`: preconditioned
  potential `d_FTilde(x) = FTilde(x) + (σTilde / 2) * ‖x‖ ^ 2` and identification of its
  Bregman divergence with `Optimization.regBregmanDiv FTilde σTilde`.
* `Papers.arxiv_2507_05669.distributed_isRelativelySmoothOn_of_linear`,
  `Papers.arxiv_2507_05669.distributed_isRelativelySmoothOn`,
  `Papers.arxiv_2507_05669.distributed_isRelativelyStronglyConvexOn_of_linear`,
  `Papers.arxiv_2507_05669.distributed_isRelativelyStronglyConvexOn`,
  `Papers.arxiv_2507_05669.distributedRelativeConditionNumber`,
  `Papers.arxiv_2507_05669.one_div_distributed_rel_modulus`,
  `Papers.arxiv_2507_05669.counterexample_quadratic_similarity_unscaled_sigma`: `1`-relative
  smoothness, `(μEuk / (μEuk + 2 * σTilde))`-relative strong convexity, relative condition number
  `1 + 2 * σTilde / μEuk`, and a counterexample showing that unscaled
  `σ` in quadratic similarity fails `1`-relative smoothness.
* `Papers.arxiv_2507_05669.IsDistributedAdaptiveFWStepOn`,
  `Papers.arxiv_2507_05669.IsDistributedAdaptiveFWRunOn`,
  `Papers.arxiv_2507_05669.distributedAdaptiveFW_inner_loop_terminates`,
  `Papers.arxiv_2507_05669.distributed_adaptiveFW_one_step_linear`,
  `Papers.arxiv_2507_05669.distributed_adaptiveFW_linear_rate_of_linear`,
  `Papers.arxiv_2507_05669.distributed_adaptiveFW_linear_rate`,
  `Papers.arxiv_2507_05669.distributed_adaptiveFW_linear_rate_interior_of_linear`,
  `Papers.arxiv_2507_05669.distributed_adaptiveFW_linear_rate_interior`: Algorithm 2 step and
  trajectory predicates, finite termination of the
  exponent backtracking inner loop, and one-step / multi-step / interior linear convergence rates.
* `Papers.arxiv_2507_05669.exists_intended_domain_adaptiveFW_witness`,
  `Papers.arxiv_2507_05669.exists_intended_domain_adaptiveFW_run_witness`: simultaneous
  single-step and full-trajectory witnesses on `EuclideanSpace ℝ (Fin 2)` and
  `Metric.closedBall 0 1`.

## Source correspondence

Read against
`FW_rs_distributed_and_full_adaptive_long_version.tex`
(`arXiv:2507.05669v2`, Section 3).

## Formalization Notes

In Section 3, Eq. (20)–(21) (`FW_rs_distributed_and_full_adaptive_long_version.tex:565-587`),
the source writes quadratic statistical similarity
`‖∇F(x) - ∇FTilde(x) - ∇F(y) + ∇FTilde(y)‖^2 ≤ σ ‖x - y‖^2` and then defines
`d_FTilde(x) = FTilde(x) + (σ / 2) ‖x‖^2` without taking `√σ` (which is the actual Lipschitz
constant of `∇(F - FTilde)`). `counterexample_quadratic_similarity_unscaled_sigma` exhibits a
two-node distributed instance on `Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` satisfying
all Section 3 standing hypotheses (`μEuk = 1`, `LEuk = 2`, `σ = 1 / 4 < LEuk`) where unscaled
`σ = 1 / 4` satisfies quadratic similarity while failing `1`-relative smoothness, and
`distributed_isRelativelySmoothOn` / `distributed_adaptiveFW_linear_rate` formalize the sharp
`Real.sqrt σ` scaling.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05669

open Set Real PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace BigOperators

/-! ### Distributed objective, Euclidean aggregation, and statistical similarity -/

section DistributedObjective

/-- Finite-network average objective `F(x) = (1 / |ι|) * ∑ j, f j x`. -/
@[nolint defsWithUnderscore]
def distributedAvg {ι H : Type*} [Fintype ι] (f : ι → H → ℝ) (x : H) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ j : ι, f j x

/-- Definitional unfolding of `distributedAvg`. -/
theorem distributedAvg_def {ι H : Type*} [Fintype ι] (f : ι → H → ℝ) :
    distributedAvg f = fun x ↦ (1 / (Fintype.card ι : ℝ)) * ∑ j : ι, f j x :=
  (rfl)

/-- Application formula for `distributedAvg`. -/
@[grind =]
theorem distributedAvg_apply {ι H : Type*} [Fintype ι] (f : ι → H → ℝ) (x : H) :
    distributedAvg f x = (1 / (Fintype.card ι : ℝ)) * ∑ j : ι, f j x :=
  (rfl)

/-- Gradient of `distributedAvg f` at `x` when every local objective `f j` has gradient
`g j x`. -/
theorem hasGradientAt_distributedAvg {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ι → H → ℝ} {g : ι → H → H} {x : H}
    (hf : ∀ j : ι, HasGradientAt (f j) (g j x) x) :
    HasGradientAt (distributedAvg f) ((1 / (Fintype.card ι : ℝ)) • ∑ j : ι, g j x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : HasFDerivAt (fun y : H ↦ ∑ j : ι, f j y) (∑ j : ι, innerSL ℝ (g j x)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf j)
  have hconst := hsum.const_mul (1 / (Fintype.card ι : ℝ))
  have hmap :
      (1 / (Fintype.card ι : ℝ)) • (∑ j : ι, innerSL ℝ (g j x)) =
        innerSL ℝ ((1 / (Fintype.card ι : ℝ)) • ∑ j : ι, g j x) := by
    rw [← map_sum, ← map_smul]
  rwa [hmap] at hconst

/-- If every local objective `f j` on a nonempty finite network `ι` is Euclidean `μEuk`-strongly
convex on `Q`, then `distributedAvg f` is also Euclidean `μEuk`-strongly convex on `Q`. -/
theorem strongConvexOn_distributedAvg {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : Set H} (hQ : Convex ℝ Q)
    {f : ι → H → ℝ} {μEuk : ℝ}
    (hf : ∀ j : ι, StrongConvexOn Q μEuk (f j)) :
    StrongConvexOn Q μEuk (distributedAvg f) := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hinv_nn : 0 ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  have hsum_le :
      ∑ j : ι, f j (a • x + b • y) ≤
        ∑ j : ι, (a * f j x + b * f j y - a * b * (μEuk / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun j _ ↦ (hf j).2 hx hy ha hb hab
  have hsum_rhs :
      ∑ j : ι, (a * f j x + b * f j y - a * b * (μEuk / 2 * ‖x - y‖ ^ 2)) =
        a * (∑ j : ι, f j x) + b * (∑ j : ι, f j y) -
          (Fintype.card ι : ℝ) * (a * b * (μEuk / 2 * ‖x - y‖ ^ 2)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [distributedAvg_apply, distributedAvg_apply, distributedAvg_apply]
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_rhs) hinv_nn
  have hcancel :
      (1 / (Fintype.card ι : ℝ)) *
          ((Fintype.card ι : ℝ) * (a * b * (μEuk / 2 * ‖x - y‖ ^ 2))) =
        a * b * (μEuk / 2 * ‖x - y‖ ^ 2) := by
    field_simp [hcard_pos.ne']
  simp only [smul_eq_mul]
  linarith

/-- If every local gradient `g j` on a nonempty finite network `ι` is `LEuk`-Lipschitz on `Q`,
then the aggregate gradient `(1 / |ι|) • ∑ j, g j` is also `LEuk`-Lipschitz on `Q`. -/
theorem lipschitzGrad_distributedAvg {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : Set H}
    {g : ι → H → H} {LEuk : ℝ}
    (hg : ∀ j : ι, ∀ x ∈ Q, ∀ y ∈ Q, ‖g j x - g j y‖ ≤ LEuk * ‖x - y‖) :
    ∀ x ∈ Q, ∀ y ∈ Q,
      ‖((1 / (Fintype.card ι : ℝ)) • ∑ j : ι, g j x) -
          ((1 / (Fintype.card ι : ℝ)) • ∑ j : ι, g j y)‖ ≤
        LEuk * ‖x - y‖ := by
  intro x hx y hy
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hinv_nn : 0 ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hinv_nn]
  have hsum_le : ‖∑ j : ι, (g j x - g j y)‖ ≤ (Fintype.card ι : ℝ) * (LEuk * ‖x - y‖) := by
    calc
      ‖∑ j : ι, (g j x - g j y)‖ ≤ ∑ j : ι, ‖g j x - g j y‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ι, (LEuk * ‖x - y‖) := Finset.sum_le_sum fun j _ ↦ hg j x hx y hy
      _ = (Fintype.card ι : ℝ) * (LEuk * ‖x - y‖) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (1 / (Fintype.card ι : ℝ)) * ‖∑ j : ι, (g j x - g j y)‖
      ≤ (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * (LEuk * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le hinv_nn
    _ = LEuk * ‖x - y‖ := by
        field_simp [hcard_pos.ne']

/-- Quadratic statistical similarity between gradients `gF` and
`gFTilde` on `Q`: `‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ σ * ‖x - y‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def HasStatisticalSimilarityOn {H : Type*} [NormedAddCommGroup H]
    (Q : Set H) (σ : ℝ) (gF gFTilde : H → H) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ σ * ‖x - y‖ ^ 2

/-- Definitional unfolding of `HasStatisticalSimilarityOn`. -/
theorem hasStatisticalSimilarityOn_def {H : Type*} [NormedAddCommGroup H]
    (Q : Set H) (σ : ℝ) (gF gFTilde : H → H) :
    HasStatisticalSimilarityOn Q σ gF gFTilde =
      (∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ σ * ‖x - y‖ ^ 2) :=
  (rfl)

/-- Equivalence characterization of `HasStatisticalSimilarityOn`. -/
@[grind =]
theorem hasStatisticalSimilarityOn_iff {H : Type*} [NormedAddCommGroup H]
    {Q : Set H} {σ : ℝ} {gF gFTilde : H → H} :
    HasStatisticalSimilarityOn Q σ gF gFTilde ↔
      ∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ σ * ‖x - y‖ ^ 2 :=
  (Iff.rfl)

/-- Linear (Lipschitz) statistical similarity between gradients `gF` and `gFTilde` on `Q`:
`‖gF x - gFTilde x - (gF y - gFTilde y)‖ ≤ σ * ‖x - y‖`. -/
@[nolint defsWithUnderscore]
def HasLinearStatisticalSimilarityOn {H : Type*} [NormedAddCommGroup H]
    (Q : Set H) (σ : ℝ) (gF gFTilde : H → H) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ≤ σ * ‖x - y‖

/-- Definitional unfolding of `HasLinearStatisticalSimilarityOn`. -/
theorem hasLinearStatisticalSimilarityOn_def {H : Type*} [NormedAddCommGroup H]
    (Q : Set H) (σ : ℝ) (gF gFTilde : H → H) :
    HasLinearStatisticalSimilarityOn Q σ gF gFTilde =
      (∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ≤ σ * ‖x - y‖) :=
  (rfl)

/-- Equivalence characterization of `HasLinearStatisticalSimilarityOn`. -/
@[grind =]
theorem hasLinearStatisticalSimilarityOn_iff {H : Type*} [NormedAddCommGroup H]
    {Q : Set H} {σ : ℝ} {gF gFTilde : H → H} :
    HasLinearStatisticalSimilarityOn Q σ gF gFTilde ↔
      ∀ x ∈ Q, ∀ y ∈ Q, ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ≤ σ * ‖x - y‖ :=
  (Iff.rfl)

/-- Linear statistical similarity with constant `σ` implies quadratic statistical similarity
with constant `σ ^ 2`. -/
theorem HasLinearStatisticalSimilarityOn.toHasStatisticalSimilarityOn
    {H : Type*} [NormedAddCommGroup H] {Q : Set H} {σ : ℝ} {gF gFTilde : H → H}
    (h : HasLinearStatisticalSimilarityOn Q σ gF gFTilde) :
    HasStatisticalSimilarityOn Q (σ ^ 2) gF gFTilde := by
  intro x hx y hy
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h x hx y hy) 2
  linarith [show (σ * ‖x - y‖) ^ 2 = σ ^ 2 * ‖x - y‖ ^ 2 by ring]

/-- Quadratic statistical similarity with constant `σ ≥ 0` implies linear statistical similarity
with constant `Real.sqrt σ`. -/
theorem HasStatisticalSimilarityOn.toHasLinearStatisticalSimilarityOn
    {H : Type*} [NormedAddCommGroup H] {Q : Set H} {σ : ℝ} {gF gFTilde : H → H}
    (h : HasStatisticalSimilarityOn Q σ gF gFTilde) (hσ : 0 ≤ σ) :
    HasLinearStatisticalSimilarityOn Q (Real.sqrt σ) gF gFTilde := by
  intro x hx y hy
  have hsq : ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ (Real.sqrt σ * ‖x - y‖) ^ 2 := by
    calc
      ‖gF x - gFTilde x - (gF y - gFTilde y)‖ ^ 2 ≤ σ * ‖x - y‖ ^ 2 := h x hx y hy
      _ = Real.sqrt σ ^ 2 * ‖x - y‖ ^ 2 := by rw [Real.sq_sqrt hσ]
      _ = (Real.sqrt σ * ‖x - y‖) ^ 2 := by ring
  have hnn : 0 ≤ Real.sqrt σ * ‖x - y‖ := by positivity
  nlinarith [norm_nonneg (gF x - gFTilde x - (gF y - gFTilde y))]

end DistributedObjective

/-! ### Local preconditioned potential and Bregman identity -/

section PreconditionedPotential

/-- Quadratically regularized local potential
`d_FTilde(x) = FTilde(x) + (σTilde / 2) * ‖x‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def localPreconditionedPotential {E : Type*} [NormedAddCommGroup E]
    (FTilde : E → ℝ) (σTilde : ℝ) (x : E) : ℝ :=
  FTilde x + (σTilde / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `localPreconditionedPotential`. -/
theorem localPreconditionedPotential_def {E : Type*} [NormedAddCommGroup E]
    (FTilde : E → ℝ) (σTilde : ℝ) :
    localPreconditionedPotential FTilde σTilde =
      fun x ↦ FTilde x + (σTilde / 2) * ‖x‖ ^ 2 :=
  (rfl)

/-- Application formula for `localPreconditionedPotential`. -/
@[grind =]
theorem localPreconditionedPotential_apply {E : Type*} [NormedAddCommGroup E]
    (FTilde : E → ℝ) (σTilde : ℝ) (x : E) :
    localPreconditionedPotential FTilde σTilde x = FTilde x + (σTilde / 2) * ‖x‖ ^ 2 :=
  (rfl)

private theorem hasGradientAt_half_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : H,
      (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - innerSL ℝ x h =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro h
    rw [norm_add_sq_real, innerSL_apply_apply]
    ring
  simp_rw [hdiff]
  have ho : (fun h : H ↦ ‖h‖ ^ 2) =o[nhds (0 : H)] fun h : H ↦ h :=
    Asymptotics.isLittleO_norm_right.mp
      ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero)
  simpa using ho.const_mul_left (1 / 2 : ℝ)

/-- Gradient of `localPreconditionedPotential FTilde σTilde` at `x`. -/
theorem hasGradientAt_localPreconditionedPotential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {FTilde : H → ℝ} {gFTilde : H → H} {x : H}
    (hFTilde : HasGradientAt FTilde (gFTilde x) x) (σTilde : ℝ) :
    HasGradientAt (localPreconditionedPotential FTilde σTilde) (gFTilde x + σTilde • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp hFTilde
  have h2 := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_norm_sq x)).const_mul
    σTilde
  convert h1.fun_add h2 using 1
  · ext y
    simp only [localPreconditionedPotential_apply]
    ring
  · ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- Identification of the Bregman divergence of `localPreconditionedPotential FTilde σTilde`
with `Optimization.regBregmanDiv FTilde σTilde`. -/
theorem bregmanDivergence_localPreconditionedPotential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {FTilde : H → ℝ} {gFTilde : H → H} {x : H}
    (hFTilde : HasGradientAt FTilde (gFTilde x) x) (σTilde : ℝ) (y : H) :
    bregmanDivergence (localPreconditionedPotential FTilde σTilde) y x =
      Optimization.regBregmanDiv FTilde σTilde y x := by
  have hpot := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_localPreconditionedPotential hFTilde σTilde)
  rw [hpot.bregmanDivergence_eq, Optimization.regBregmanDiv_eq_of_hasGradientAt hFTilde]
  simp only [localPreconditionedPotential_apply, innerSL_apply_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [hnorm]
  ring

/-- Additive expansion of the Bregman divergence of
`localPreconditionedPotential FTilde σTilde`. -/
theorem bregmanDivergence_localPreconditionedPotential_eq_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {FTilde : H → ℝ} {gFTilde : H → H} {x : H}
    (hFTilde : HasGradientAt FTilde (gFTilde x) x) (σTilde : ℝ) (y : H) :
    bregmanDivergence (localPreconditionedPotential FTilde σTilde) y x =
      bregmanDivergence FTilde y x + (σTilde / 2) * ‖y - x‖ ^ 2 := by
  rw [bregmanDivergence_localPreconditionedPotential hFTilde, Optimization.regBregmanDiv_def]

/-- Quadratic lower bound `(σTilde / 2) * ‖y - x‖ ^ 2 ≤ V_{d_FTilde}(y, x)` when `FTilde` is
convex on `Q`. -/
theorem bregmanDivergence_localPreconditionedPotential_ge_half_mul_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q) {FTilde : H → ℝ} {gFTilde : H → H}
    (hFTilde_conv : ConvexOn ℝ Q FTilde)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (σTilde : ℝ) {y x : H} (hy : y ∈ Q) (hx : x ∈ Q) :
    (σTilde / 2) * ‖y - x‖ ^ 2 ≤
      bregmanDivergence (localPreconditionedPotential FTilde σTilde) y x := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt hQ hFTilde).1 hFTilde_conv x hx y hy
  have hft_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hFTilde x hx)).bregmanDivergence_eq
  have hdiv := bregmanDivergence_localPreconditionedPotential_eq_add (hFTilde x hx) σTilde y
  simp only [innerSL_apply_apply] at hft_eq
  rw [hft_eq] at hdiv
  linarith

end PreconditionedPotential

/-! ### Relative smoothness, relative strong convexity, condition number,
and counterexample witness -/

section RelativeProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem bregmanDivergence_sub_le_of_linear_sim {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {σTilde : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    {y x : H} (hy : y ∈ Q) (hx : x ∈ Q) :
    (F y - F x - ⟪gF x, y - x⟫_ℝ) - bregmanDivergence FTilde y x ≤
      (σTilde / 2) * ‖y - x‖ ^ 2 := by
  let ψ : H → ℝ := fun z ↦ F z - FTilde z
  have hψ : ∀ z ∈ Q, HasGradientAt ψ (gF z - gFTilde z) z := by
    intro z hz
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hFz := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF z hz)
    have hFTz := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hFTilde z hz)
    convert hFz.fun_sub hFTz using 1
    ext v
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
  have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z := fun z hz ↦ (hψ z hz).differentiableAt
  have hlip : ∀ u ∈ Q, ∀ v ∈ Q, ‖gradient ψ u - gradient ψ v‖ ≤ σTilde * ‖u - v‖ := by
    intro u hu v hv
    rw [(hψ u hu).gradient, (hψ v hv).gradient]
    exact hsim u hu v hv
  have hbd := PaperLib.Optimization.bregmanDivergence_le_half_mul_norm_sq_of_gradient_lipschitz
    hQ hdiff hlip hy hx
  have hψ_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hψ x hx)).bregmanDivergence_eq
  have hFT_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hFTilde x hx)).bregmanDivergence_eq
  rw [hψ_eq] at hbd
  rw [hFT_eq]
  simp only [ψ, innerSL_apply_apply, inner_sub_left] at hbd ⊢
  linarith

private theorem neg_bregmanDivergence_sub_le_of_linear_sim {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {σTilde : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    {y x : H} (hy : y ∈ Q) (hx : x ∈ Q) :
    bregmanDivergence FTilde y x - (F y - F x - ⟪gF x, y - x⟫_ℝ) ≤
      (σTilde / 2) * ‖y - x‖ ^ 2 := by
  have hsim' : HasLinearStatisticalSimilarityOn Q σTilde gFTilde gF := by
    intro u hu v hv
    have hvec : gFTilde u - gF u - (gFTilde v - gF v) =
        -(gF u - gFTilde u - (gF v - gFTilde v)) := by module
    rw [hvec, norm_neg]
    exact hsim u hu v hv
  have hbd := bregmanDivergence_sub_le_of_linear_sim hQ hFTilde hF hsim' hy hx
  have hF_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF x hx)).bregmanDivergence_eq
  have hFT_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hFTilde x hx)).bregmanDivergence_eq
  simp only [innerSL_apply_apply] at hF_eq hFT_eq
  rw [hF_eq] at hbd
  rw [hFT_eq]
  linarith

/-- Under linear statistical similarity with constant `σTilde`, `F` is `1`-relatively smooth
on convex `Q` with respect to `localPreconditionedPotential FTilde σTilde`. -/
theorem distributed_isRelativelySmoothOn_of_linear {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {σTilde : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde) :
    Optimization.IsRelativelySmoothOn Q 1 (localPreconditionedPotential FTilde σTilde) F := by
  have hpot : ∀ x ∈ Q,
      HasGradientAt (localPreconditionedPotential FTilde σTilde) (gFTilde x + σTilde • x) x :=
    fun x hx ↦ hasGradientAt_localPreconditionedPotential (hFTilde x hx) σTilde
  rw [Optimization.isRelativelySmoothOn_iff_of_hasGradientAt hpot hF]
  intro y hy x hx
  have hbd := bregmanDivergence_sub_le_of_linear_sim hQ hF hFTilde hsim hy hx
  have hdiv := bregmanDivergence_localPreconditionedPotential_eq_add (hFTilde x hx) σTilde y
  have hpot_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hpot x hx)).bregmanDivergence_eq
  simp only [innerSL_apply_apply] at hpot_eq
  rw [hpot_eq] at hdiv
  linarith

/-- Under quadratic statistical similarity with constant `σ ≥ 0`, `F` is `1`-relatively smooth on
convex `Q` with respect to `localPreconditionedPotential FTilde (Real.sqrt σ)`. -/
theorem distributed_isRelativelySmoothOn {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {σ : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hσ : 0 ≤ σ)
    (hsim : HasStatisticalSimilarityOn Q σ gF gFTilde) :
    Optimization.IsRelativelySmoothOn Q 1
      (localPreconditionedPotential FTilde (Real.sqrt σ)) F :=
  distributed_isRelativelySmoothOn_of_linear hQ hF hFTilde
    (hsim.toHasLinearStatisticalSimilarityOn hσ)

/-- Under Euclidean `μEuk`-strong convexity (`0 < μEuk`) and linear statistical similarity
(`0 < σTilde`), `F` is `(μEuk / (μEuk + 2 * σTilde))`-relatively strongly convex on convex `Q`
with respect to `localPreconditionedPotential FTilde σTilde`. -/
theorem distributed_isRelativelyStronglyConvexOn_of_linear {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {μEuk σTilde : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσTilde : 0 < σTilde)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde) :
    IsRelativelyStronglyConvexOn Q (μEuk / (μEuk + 2 * σTilde)) 1
      (localPreconditionedPotential FTilde σTilde) F := by
  have hpot : ∀ x ∈ Q,
      HasGradientAt (localPreconditionedPotential FTilde σTilde) (gFTilde x + σTilde • x) x :=
    fun x hx ↦ hasGradientAt_localPreconditionedPotential (hFTilde x hx) σTilde
  rw [isRelativelyStronglyConvexOn_iff_of_hasGradientAt hpot hF]
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hQ hF).1 hsc
  intro y hy x hx
  have hlow1 := neg_bregmanDivergence_sub_le_of_linear_sim hQ hF hFTilde hsim hy hx
  have hlow2 := htan x hx y hy
  set C := μEuk / (μEuk + 2 * σTilde)
  have hden : 0 < μEuk + 2 * σTilde := by linarith
  have hC_nn : 0 ≤ C := by positivity
  have h1mC : 1 - C = (2 * σTilde) / (μEuk + 2 * σTilde) := by
    simp only [C]; field_simp; ring
  have h1mC_nn : 0 ≤ 1 - C := by rw [h1mC]; positivity
  have hcomb :
      C * (bregmanDivergence FTilde y x - (σTilde / 2) * ‖y - x‖ ^ 2) +
        (1 - C) * ((μEuk / 2) * ‖y - x‖ ^ 2) ≤
      C * (F y - F x - ⟪gF x, y - x⟫_ℝ) + (1 - C) * (F y - F x - ⟪gF x, y - x⟫_ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
      (mul_le_mul_of_nonneg_left (by linarith) h1mC_nn)
  have hsum_c :
      C * (F y - F x - ⟪gF x, y - x⟫_ℝ) + (1 - C) * (F y - F x - ⟪gF x, y - x⟫_ℝ) =
        F y - F x - ⟪gF x, y - x⟫_ℝ := by ring
  have halg :
      C * (bregmanDivergence FTilde y x - (σTilde / 2) * ‖y - x‖ ^ 2) +
        (1 - C) * ((μEuk / 2) * ‖y - x‖ ^ 2) =
      C * (bregmanDivergence FTilde y x + (σTilde / 2) * ‖y - x‖ ^ 2) := by
    rw [h1mC]
    simp only [C]
    field_simp
    ring
  have hdiv := bregmanDivergence_localPreconditionedPotential_eq_add (hFTilde x hx) σTilde y
  have hpot_eq := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hpot x hx)).bregmanDivergence_eq
  simp only [innerSL_apply_apply] at hpot_eq
  rw [hpot_eq] at hdiv
  rw [mul_one, hdiv]
  linarith

/-- Under Euclidean `μEuk`-strong convexity (`0 < μEuk`) and quadratic statistical similarity
(`0 < σ`), `F` is `(μEuk / (μEuk + 2 * Real.sqrt σ))`-relatively strongly convex on convex `Q`
with respect to `localPreconditionedPotential FTilde (Real.sqrt σ)`. -/
theorem distributed_isRelativelyStronglyConvexOn {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H} {μEuk σ : ℝ}
    (hF : ∀ x ∈ Q, HasGradientAt F (gF x) x)
    (hFTilde : ∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σ)
    (hsim : HasStatisticalSimilarityOn Q σ gF gFTilde) :
    IsRelativelyStronglyConvexOn Q (μEuk / (μEuk + 2 * Real.sqrt σ)) 1
      (localPreconditionedPotential FTilde (Real.sqrt σ)) F :=
  distributed_isRelativelyStronglyConvexOn_of_linear hQ hF hFTilde hsc hμ
    (Real.sqrt_pos.2 hσ) (hsim.toHasLinearStatisticalSimilarityOn hσ.le)

/-- Relative condition number `1 + 2 * σTilde / μEuk`. -/
@[nolint defsWithUnderscore]
def distributedRelativeConditionNumber (μEuk σTilde : ℝ) : ℝ :=
  1 + 2 * σTilde / μEuk

/-- Definitional unfolding of `distributedRelativeConditionNumber`. -/
theorem distributedRelativeConditionNumber_def (μEuk σTilde : ℝ) :
    distributedRelativeConditionNumber μEuk σTilde = 1 + 2 * σTilde / μEuk :=
  (rfl)

/-- Application formula for `distributedRelativeConditionNumber`. -/
@[grind =]
theorem distributedRelativeConditionNumber_apply (μEuk σTilde : ℝ) :
    distributedRelativeConditionNumber μEuk σTilde = 1 + 2 * σTilde / μEuk :=
  (rfl)

/-- Reciprocal identity `1 / (μEuk / (μEuk + 2 * σTilde)) = 1 + 2 * σTilde / μEuk`. -/
theorem one_div_distributed_rel_modulus {μEuk σTilde : ℝ}
    (hμ : μEuk ≠ 0) (hden : μEuk + 2 * σTilde ≠ 0) :
    1 / (μEuk / (μEuk + 2 * σTilde)) = distributedRelativeConditionNumber μEuk σTilde := by
  rw [distributedRelativeConditionNumber_apply]
  field_simp

/-- Two-node counterexample on `EuclideanSpace ℝ (Fin 1)` with `Q = Metric.closedBall 0 1`,
local objectives `f 0 x = (1 / 2) * ‖x‖ ^ 2` and `f 1 x = ‖x‖ ^ 2`, global average
`F = distributedAvg f` (`F x = (3 / 4) * ‖x‖ ^ 2`), central objective `FTilde = f 0`, and
`σ = 1 / 4`: all standing distributed-optimization hypotheses hold (`Q` is convex and compact,
each `f j` is `1`-strongly convex with `2`-Lipschitz gradient, `0 < σ < 2`, and quadratic
statistical similarity `HasStatisticalSimilarityOn Q (1 / 4) gF gFTilde` holds), whereas using
the unscaled `σ = 1 / 4` in `localPreconditionedPotential FTilde (1 / 4)` violates `1`-relative
smoothness. -/
theorem counterexample_quadratic_similarity_unscaled_sigma :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun j x ↦ if j = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else ‖x‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun j x ↦ if j = 0 then x else (2 : ℝ) • x
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := distributedAvg f
    let FTilde : EuclideanSpace ℝ (Fin 1) → ℝ := f 0
    let gF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (3 / 2 : ℝ) • x
    let gFTilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    Convex ℝ Q ∧
      IsCompact Q ∧
      (∀ j : Fin 2, ∀ x ∈ Q, HasGradientAt (f j) (g j x) x) ∧
      (∀ j : Fin 2, StrongConvexOn Q 1 (f j)) ∧
      (∀ j : Fin 2, ∀ x ∈ Q, ∀ y ∈ Q, ‖g j x - g j y‖ ≤ 2 * ‖x - y‖) ∧
      (∀ x ∈ Q, HasGradientAt F (gF x) x) ∧
      HasStatisticalSimilarityOn Q (1 / 4) gF gFTilde ∧
      ¬ Optimization.IsRelativelySmoothOn Q 1
        (localPreconditionedPotential FTilde (1 / 4)) F := by
  intro Q f g F FTilde gF gFTilde
  let H1 := EuclideanSpace ℝ (Fin 1)
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hgrad0 : ∀ x : H1, HasGradientAt (f 0) x x := hasGradientAt_half_norm_sq
  have hgrad1 : ∀ x : H1, HasGradientAt (f 1) ((2 : ℝ) • x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_norm_sq x)).const_mul
      (2 : ℝ)
    convert h using 1
    · ext y
      simp only [f, one_ne_zero, ↓reduceIte]
      ring
    · ext v
      simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]
  have hf_grad_all : ∀ j : Fin 2, ∀ x : H1, HasGradientAt (f j) (g j x) x := by
    intro j x
    fin_cases j
    · exact hgrad0 x
    · exact hgrad1 x
  have hf_grad : ∀ j : Fin 2, ∀ x ∈ Q, HasGradientAt (f j) (g j x) x :=
    fun j x _ ↦ hf_grad_all j x
  have hf_sc : ∀ j : Fin 2, StrongConvexOn Q 1 (f j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hQ_conv (hf_grad 0)]
      intro x _ y _
      simp only [g, ↓reduceIte, real_inner_self_eq_norm_sq, one_mul, le_rfl]
    · rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hQ_conv (hf_grad 1)]
      intro x _ y _
      simp only [g, one_ne_zero, ↓reduceIte]
      rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖y - x‖]
  have hf_lip : ∀ j : Fin 2, ∀ x ∈ Q, ∀ y ∈ Q, ‖g j x - g j y‖ ≤ 2 * ‖x - y‖ := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro x _ y _
      simp only [g, ↓reduceIte]
      linarith [norm_nonneg (x - y)]
    · intro x _ y _
      simp only [g, one_ne_zero, ↓reduceIte]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hF_grad : ∀ x ∈ Q, HasGradientAt F (gF x) x := by
    intro x _
    have h := hasGradientAt_distributedAvg (fun j : Fin 2 ↦ hf_grad_all j x)
    convert h using 1
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, g, gF, ↓reduceIte, one_ne_zero]
    module
  have hsim : HasStatisticalSimilarityOn Q (1 / 4) gF gFTilde := by
    intro x _ y _
    have hvec : gF x - gFTilde x - (gF y - gFTilde y) = (1 / 2 : ℝ) • (x - y) := by
      dsimp only [gF, gFTilde]
      module
    rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring_nf
    exact le_rfl
  refine ⟨hQ_conv, hQ_comp, hf_grad, hf_sc, hf_lip, hF_grad, hsim, ?_⟩
  intro hrs
  have hpot_grad : ∀ x ∈ Q,
      HasGradientAt (localPreconditionedPotential FTilde (1 / 4))
        (gFTilde x + (1 / 4 : ℝ) • x) x :=
    fun x _ ↦ hasGradientAt_localPreconditionedPotential (hgrad0 x) (1 / 4)
  rw [Optimization.isRelativelySmoothOn_iff_of_hasGradientAt hpot_grad hF_grad] at hrs
  let y : H1 := EuclideanSpace.single 0 (1 : ℝ)
  have hy_norm : ‖y‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [y, EuclideanSpace.single]
  have hyQ : y ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
  have h0Q : (0 : H1) ∈ Q := Metric.mem_closedBall_self zero_le_one
  have hstep := hrs y hyQ 0 h0Q
  simp only [F, distributedAvg_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
    localPreconditionedPotential_apply, FTilde, f, gF, gFTilde, ↓reduceIte, one_ne_zero,
    smul_zero, add_zero, inner_zero_left, hy_norm, norm_zero] at hstep
  norm_num at hstep

end RelativeProperties

/-! ### Algorithm 2: distributed step, trajectory, inner loop, and linear convergence -/

section DistributedAdaptiveFW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One accepted step of Algorithm 2: with fixed
`L > 0`, exponent `γ ∈ (1, 2]`, LMO point `s`, adaptive step size
`α = adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x)`, and next iterate
`xNext = x + α • (s - x)`, acceptance is verified strictly via the local Bregman divergence test
`bregmanDivergence hF xNext x ≤ α ^ γ * bregmanDivergence hF s x` without evaluating `F(xNext)`. -/
@[nolint defsWithUnderscore]
def IsDistributedAdaptiveFWStepOn (Q : Set H) (hF : H → ℝ) (gF : H → H)
    (x xNext s : H) (L γ α : ℝ) : Prop :=
  x ∈ Q ∧
    Optimization.IsLinearMinOracle Q (gF x) s ∧
    0 < L ∧
    γ ∈ Ioc (1 : ℝ) 2 ∧
    α = adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x) ∧
    xNext = x + α • (s - x) ∧
    bregmanDivergence hF xNext x ≤ α ^ γ * bregmanDivergence hF s x

/-- Definitional unfolding of `IsDistributedAdaptiveFWStepOn`. -/
theorem isDistributedAdaptiveFWStepOn_def (Q : Set H) (hF : H → ℝ) (gF : H → H)
    (x xNext s : H) (L γ α : ℝ) :
    IsDistributedAdaptiveFWStepOn Q hF gF x xNext s L γ α =
      (x ∈ Q ∧ Optimization.IsLinearMinOracle Q (gF x) s ∧ 0 < L ∧ γ ∈ Ioc (1 : ℝ) 2 ∧
        α = adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x) ∧
        xNext = x + α • (s - x) ∧
        bregmanDivergence hF xNext x ≤ α ^ γ * bregmanDivergence hF s x) :=
  (rfl)

/-- Equivalence characterization of `IsDistributedAdaptiveFWStepOn`. -/
@[grind =]
theorem isDistributedAdaptiveFWStepOn_iff {Q : Set H} {hF : H → ℝ} {gF : H → H}
    {x xNext s : H} {L γ α : ℝ} :
    IsDistributedAdaptiveFWStepOn Q hF gF x xNext s L γ α ↔
      x ∈ Q ∧ Optimization.IsLinearMinOracle Q (gF x) s ∧ 0 < L ∧ γ ∈ Ioc (1 : ℝ) 2 ∧
        α = adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x) ∧
        xNext = x + α • (s - x) ∧
        bregmanDivergence hF xNext x ≤ α ^ γ * bregmanDivergence hF s x :=
  (Iff.rfl)

/-- If `Q` is convex, every accepted Algorithm 2 step preserves feasibility `xNext ∈ Q`. -/
theorem IsDistributedAdaptiveFWStepOn.next_mem {Q : Set H} (hQ : Convex ℝ Q)
    {hF : H → ℝ} {gF : H → H} {x xNext s : H} {L γ α : ℝ}
    (hstep : IsDistributedAdaptiveFWStepOn Q hF gF x xNext s L γ α) :
    xNext ∈ Q := by
  obtain ⟨hx, hs, hL, _, rfl, rfl, _⟩ := hstep
  have hα := adaptiveStepSize_mem_Icc (γ := γ) (divVal := bregmanDivergence hF s x)
    hL (neg_inner_sub_nonneg_of_isLinearMinOracle hs hx)
  have hcomb : x + adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x) • (s - x) =
      (1 - adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x)) • x +
        adaptiveStepSize L γ (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x) • s := by
    module
  rw [hcomb]
  exact hQ hx hs.mem (sub_nonneg.2 hα.2) hα.1 (sub_add_cancel _ _)

/-- Whenever `F` is `L`-relatively smooth with respect to `hF` on convex `Q`, every accepted
Algorithm 2 step (`IsDistributedAdaptiveFWStepOn`) satisfies the surrogate descent condition
of `IsAdaptiveFWStepOn Q hF F gF x xNext s L γ α`. -/
theorem IsDistributedAdaptiveFWStepOn.toIsAdaptiveFWStepOn [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q) {hF F : H → ℝ} {gF : H → H}
    {x xNext s : H} {L γ α : ℝ}
    (hstep : IsDistributedAdaptiveFWStepOn Q hF gF x xNext s L γ α)
    (hrs : Optimization.IsRelativelySmoothOn Q L hF F)
    (hF_grad : HasGradientAt F (gF x) x) :
    IsAdaptiveFWStepOn Q hF F gF x xNext s L γ α := by
  have hxNext_mem : xNext ∈ Q := hstep.next_mem hQ
  obtain ⟨hx, hs, hL, hγ, hα, hxNext, hdiv⟩ := hstep
  rw [isAdaptiveFWStepOn_iff]
  refine ⟨hx, hs, hL, hγ, hα, hxNext, ?_⟩
  have hrs_step := hrs xNext hxNext_mem x hx
  have hF' := hasGradientAt_iff_hasFDerivAt_innerSL.mp hF_grad
  rw [hF'.fderiv, innerSL_apply_apply] at hrs_step
  have hdir : ⟪gF x, xNext - x⟫_ℝ = α * ⟪gF x, s - x⟫_ℝ := by
    rw [hxNext]
    simp [inner_smul_right]
  rw [hdir] at hrs_step
  have hmul : L * bregmanDivergence hF xNext x ≤ α ^ γ * L * bregmanDivergence hF s x := by
    calc
      L * bregmanDivergence hF xNext x ≤ L * (α ^ γ * bregmanDivergence hF s x) :=
        mul_le_mul_of_nonneg_left hdiv hL.le
      _ = α ^ γ * L * bregmanDivergence hF s x := by ring
  linarith

/-- Full trajectory predicate for Algorithm 2 with
fixed smoothness parameter `L` and adaptive exponent sequence `γ : ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def IsDistributedAdaptiveFWRunOn (Q : Set H) (hF : H → ℝ) (gF : H → H)
    (x s : ℕ → H) (L : ℝ) (γ α : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, IsDistributedAdaptiveFWStepOn Q hF gF (x k) (x (k + 1)) (s k) L (γ k) (α k)

/-- Definitional unfolding of `IsDistributedAdaptiveFWRunOn`. -/
theorem isDistributedAdaptiveFWRunOn_def (Q : Set H) (hF : H → ℝ) (gF : H → H)
    (x s : ℕ → H) (L : ℝ) (γ α : ℕ → ℝ) :
    IsDistributedAdaptiveFWRunOn Q hF gF x s L γ α =
      (∀ k : ℕ, IsDistributedAdaptiveFWStepOn Q hF gF (x k) (x (k + 1)) (s k) L (γ k) (α k)) :=
  (rfl)

/-- Equivalence characterization of `IsDistributedAdaptiveFWRunOn`. -/
@[grind =]
theorem isDistributedAdaptiveFWRunOn_iff {Q : Set H} {hF : H → ℝ} {gF : H → H}
    {x s : ℕ → H} {L : ℝ} {γ α : ℕ → ℝ} :
    IsDistributedAdaptiveFWRunOn Q hF gF x s L γ α ↔
      ∀ k : ℕ, IsDistributedAdaptiveFWStepOn Q hF gF (x k) (x (k + 1)) (s k) L (γ k) (α k) :=
  (Iff.rfl)

/-- Every step of an Algorithm 2 trajectory on a convex set `Q` produces a feasible next iterate
`x (k + 1) ∈ Q`. -/
theorem IsDistributedAdaptiveFWRunOn.next_mem {Q : Set H} (hQ : Convex ℝ Q)
    {hF : H → ℝ} {gF : H → H} {x s : ℕ → H} {L : ℝ} {γ α : ℕ → ℝ}
    (hrun : IsDistributedAdaptiveFWRunOn Q hF gF x s L γ α) (k : ℕ) :
    x (k + 1) ∈ Q :=
  (hrun k).next_mem hQ

/-- Every Algorithm 2 trajectory (`IsDistributedAdaptiveFWRunOn`) embeds into an adaptive
Frank–Wolfe trajectory (`IsAdaptiveFWRunOn`) with constant smoothness sequence `fun _ ↦ L`
whenever `F` is `L`-relatively smooth with respect to `hF` on convex `Q`. -/
theorem IsDistributedAdaptiveFWRunOn.toIsAdaptiveFWRunOn [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q) {hF F : H → ℝ} {gF : H → H}
    {x s : ℕ → H} {L : ℝ} {γ α : ℕ → ℝ}
    (hrun : IsDistributedAdaptiveFWRunOn Q hF gF x s L γ α)
    (hrs : Optimization.IsRelativelySmoothOn Q L hF F)
    (hF_grad : ∀ z ∈ Q, HasGradientAt F (gF z) z) :
    IsAdaptiveFWRunOn Q hF F gF x s (fun _ ↦ L) γ α := by
  rw [isAdaptiveFWRunOn_iff]
  exact fun k ↦ (hrun k).toIsAdaptiveFWStepOn hQ hrs (hF_grad (x k) (hrun k).1)

/-- Finite termination of the Algorithm 2 inner backtracking loop: under `HasTriangleScalingOn Q
γ hF` (`1 < γ`),
repeatedly shrinking `γ_m = 1 + (γ_init - 1) / η ^ m` (`η > 1`) reaches `γ_m ∈ (1, 2]` with
`γ_m ≤ γ` and satisfies the local Bregman divergence acceptance condition
`bregmanDivergence hF (x + α_m • (s - x)) x ≤ α_m ^ γ_m * bregmanDivergence hF s x` in finitely
many inner steps. -/
theorem distributedAdaptiveFW_inner_loop_terminates {Q : Set H}
    {hF : H → ℝ} {gF : H → H} {x s : H} {L γ γ_init η : ℝ}
    (htse : HasTriangleScalingOn Q γ hF) (hγ : 1 < γ)
    (hx : x ∈ Q) (hs : Optimization.IsLinearMinOracle Q (gF x) s)
    (hV : 0 ≤ bregmanDivergence hF s x)
    (hL : 0 < L) (hγ_init : γ_init ∈ Ioc (1 : ℝ) 2) (hη : 1 < η) :
    ∃ m : ℕ,
      let γ_m := 1 + (γ_init - 1) / η ^ m
      let α_m := adaptiveStepSize L γ_m (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x)
      γ_m ∈ Ioc (1 : ℝ) 2 ∧
        γ_m ≤ γ ∧
        bregmanDivergence hF (x + α_m • (s - x)) x ≤
          α_m ^ γ_m * bregmanDivergence hF s x := by
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hinv_nn : 0 ≤ η⁻¹ := inv_nonneg.2 hη_pos.le
  have hinv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (γ_init - 1) * (η⁻¹) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).const_mul (γ_init - 1)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (γ_init - 1) * (η⁻¹) ^ m < γ - 1 :=
    hlim.eventually (gt_mem_nhds (sub_pos.2 hγ))
  obtain ⟨m, hm⟩ := hev.exists
  have hγm_gt : 1 < 1 + (γ_init - 1) / η ^ m := by
    have hpos : 0 < (γ_init - 1) / η ^ m := div_pos (sub_pos.2 hγ_init.1) (pow_pos hη_pos m)
    linarith
  have hγm_le_two : 1 + (γ_init - 1) / η ^ m ≤ 2 := by
    have hpow_ge : (1 : ℝ) ≤ η ^ m := one_le_pow₀ hη.le
    have hdiv_le : (γ_init - 1) / η ^ m ≤ γ_init - 1 :=
      div_le_self (sub_nonneg.2 hγ_init.1.le) hpow_ge
    linarith [hγ_init.2]
  have hγm_le : 1 + (γ_init - 1) / η ^ m ≤ γ := by
    have heq : (γ_init - 1) / η ^ m = (γ_init - 1) * (η⁻¹) ^ m := by
      rw [div_eq_mul_inv, inv_pow]
    linarith
  refine ⟨m, ⟨hγm_gt, hγm_le_two⟩, hγm_le, ?_⟩
  set γ_m := 1 + (γ_init - 1) / η ^ m
  set α_m := adaptiveStepSize L γ_m (-⟪gF x, s - x⟫_ℝ) (bregmanDivergence hF s x)
  have hα_m : α_m ∈ Icc (0 : ℝ) 1 :=
    adaptiveStepSize_mem_Icc hL (neg_inner_sub_nonneg_of_isLinearMinOracle hs hx)
  have hbase := htse.bregmanDivergence_add_smul_le hx hs.mem hα_m
  have hrpow : α_m ^ γ ≤ α_m ^ γ_m := by
    rcases eq_or_lt_of_le hα_m.1 with hα0 | hα_pos
    · rw [← hα0, zero_rpow (by linarith), zero_rpow (by linarith)]
    · exact rpow_le_rpow_of_exponent_ge hα_pos hα_m.2 hγm_le
  exact hbase.trans (mul_le_mul_of_nonneg_right hrpow hV)

private theorem distributed_adaptiveFW_one_step_linear_le [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {μEuk σTilde τ γMin γ α : ℝ} {x xNext s xStar : H}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hFTilde_conv : ConvexOn ℝ Q FTilde)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σTilde) (hτ : 0 < τ)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hstep : IsDistributedAdaptiveFWStepOn Q
      (localPreconditionedPotential FTilde σTilde) gF x xNext s 1 γ α)
    (hscale : SatisfiesScalingConditionOn
      (localPreconditionedPotential FTilde σTilde) gF xStar τ x s)
    (hγMin_gt : 1 < γMin) (hγMin_le : γMin ≤ γ) :
    F xNext - F xStar ≤
      (F x - F xStar) *
        linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin α := by
  have hx : x ∈ Q := hstep.1
  have hs : Optimization.IsLinearMinOracle Q (gF x) s := hstep.2.1
  have hγ : γ ∈ Ioc (1 : ℝ) 2 := hstep.2.2.2.1
  have hrs := distributed_isRelativelySmoothOn_of_linear hQ hF hFTilde hsim
  have hrsc := distributed_isRelativelyStronglyConvexOn_of_linear hQ hF hFTilde hsc hμ hσ hsim
  have hstep' := hstep.toIsAdaptiveFWStepOn hQ hrs (hF x hx)
  have hF_conv : ConvexOn ℝ Q F := hsc.convexOn fun r ↦ by positivity
  have hVsx : 0 ≤ bregmanDivergence (localPreconditionedPotential FTilde σTilde) s x :=
    (by positivity : 0 ≤ (σTilde / 2) * ‖s - x‖ ^ 2).trans
      (bregmanDivergence_localPreconditionedPotential_ge_half_mul_norm_sq
        hQ hFTilde_conv hFTilde σTilde hs.mem hx)
  by_cases hx_eq : x = xStar
  · subst hx_eq
    have hprog := adaptiveFW_progress_le hstep' hVsx le_rfl hγ.1 le_rfl
    have hG_nn : 0 ≤ -⟪gF x, s - x⟫_ℝ := neg_inner_sub_nonneg_of_isLinearMinOracle hs hx
    have hmin_nn :
        0 ≤ min (1 / 2)
          ((1 / 2) * ((-⟪gF x, s - x⟫_ℝ) /
            (2 * 1 * bregmanDivergence (localPreconditionedPotential FTilde σTilde) s x)) ^
            (1 / (γ - 1))) :=
      le_min (by norm_num)
        (mul_nonneg (by norm_num) (rpow_nonneg (div_nonneg hG_nn (by positivity)) _))
    have hneg_le :
        ⟪gF x, s - x⟫_ℝ *
          min (1 / 2)
            ((1 / 2) * ((-⟪gF x, s - x⟫_ℝ) /
              (2 * 1 * bregmanDivergence (localPreconditionedPotential FTilde σTilde) s x)) ^
              (1 / (γ - 1))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hmin_nn
    simp only [sub_self, zero_mul]
    linarith
  · have hx_ne : xStar ≠ x := Ne.symm hx_eq
    have hVxStar : 0 < bregmanDivergence (localPreconditionedPotential FTilde σTilde) xStar x :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (sub_ne_zero.2 hx_ne); positivity)
        (bregmanDivergence_localPreconditionedPotential_ge_half_mul_norm_sq
          hQ hFTilde_conv hFTilde σTilde hxStar hx)
    exact adaptiveFW_one_step_linear_contract hF_conv hF hxStar hmin hrsc
      (by positivity) zero_lt_one hstep' hVsx hVxStar hscale hτ le_rfl hγMin_gt hγMin_le

/-- One-step linear contraction of `F xNext - F xStar` for Algorithm 2 under linear statistical
similarity and the Bregman scaling condition. -/
theorem distributed_adaptiveFW_one_step_linear [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {μEuk σTilde τ γ α : ℝ} {x xNext s xStar : H}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hFTilde_conv : ConvexOn ℝ Q FTilde)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σTilde) (hτ : 0 < τ)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hstep : IsDistributedAdaptiveFWStepOn Q
      (localPreconditionedPotential FTilde σTilde) gF x xNext s 1 γ α)
    (hscale : SatisfiesScalingConditionOn
      (localPreconditionedPotential FTilde σTilde) gF xStar τ x s) :
    F xNext - F xStar ≤
      (F x - F xStar) *
        linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γ α :=
  distributed_adaptiveFW_one_step_linear_le hQ hF hFTilde hFTilde_conv hsc hμ hσ hτ hsim
    hxStar hmin hstep hscale hstep.2.2.2.1.1 le_rfl

/-- Multi-step linear convergence of Algorithm 2 under linear statistical similarity. -/
theorem distributed_adaptiveFW_linear_rate_of_linear [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {x s : ℕ → H} {γSeq αSeq : ℕ → ℝ} {xStar : H} {μEuk σTilde τ : ℝ} {k : ℕ}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hFTilde_conv : ConvexOn ℝ Q FTilde)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σTilde) (hτ : 0 < τ)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hscale : ∀ i < k, SatisfiesScalingConditionOn
      (localPreconditionedPotential FTilde σTilde) gF xStar τ (x i) (s i))
    (hrun : IsDistributedAdaptiveFWRunOn Q
      (localPreconditionedPotential FTilde σTilde) gF x s 1 γSeq αSeq) :
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    F (x k) - F xStar ≤
      (F (x 0) - F xStar) *
        ∏ i ∈ Finset.range k,
          linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq i) := by
  intro γMin
  have hγMin_gt : 1 < γMin :=
    (Finset.lt_inf'_iff Finset.nonempty_range_add_one).2 fun i _ ↦ (hrun i).2.2.2.1.1
  have hμRel_pos : 0 < μEuk / (μEuk + 2 * σTilde) := by positivity
  have hpref : ∀ m ≤ k,
      F (x m) - F xStar ≤
        (F (x 0) - F xStar) *
          ∏ i ∈ Finset.range m,
            linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq i) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hmk
      have hlt : m < k := Nat.lt_of_succ_le hmk
      have hm_mem : m ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_lt hlt)
      have hγMin_le : γMin ≤ γSeq m := Finset.inf'_le γSeq hm_mem
      have hfac_nn :
          0 ≤ linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq m) :=
        (linearContractionFactor_mem_Ico hτ hμRel_pos zero_lt_one zero_lt_one hγMin_gt).1.le
      have hstep_c := distributed_adaptiveFW_one_step_linear_le hQ hF hFTilde hFTilde_conv hsc
        hμ hσ hτ hsim hxStar hmin (hrun m) (hscale m hlt) hγMin_gt hγMin_le
      calc
        F (x (m + 1)) - F xStar ≤
            (F (x m) - F xStar) *
              linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq m) := hstep_c
        _ ≤ ((F (x 0) - F xStar) *
              ∏ i ∈ Finset.range m,
                linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq i)) *
              linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq m) :=
          mul_le_mul_of_nonneg_right (ih hlt.le) hfac_nn
        _ = (F (x 0) - F xStar) *
              ∏ i ∈ Finset.range (m + 1),
                linearContractionFactor τ (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq i) := by
          rw [Finset.prod_range_succ, mul_assoc]
  exact hpref k le_rfl

/-- Multi-step linear convergence of Algorithm 2 under quadratic statistical similarity
`HasStatisticalSimilarityOn Q σ gF gFTilde` (`0 < σ`), with sharp effective modulus
`μEuk / (μEuk + 2 * Real.sqrt σ)`. -/
theorem distributed_adaptiveFW_linear_rate [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {x s : ℕ → H} {γSeq αSeq : ℕ → ℝ} {xStar : H} {μEuk σ τ : ℝ} {k : ℕ}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hFTilde_conv : ConvexOn ℝ Q FTilde)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsim : HasStatisticalSimilarityOn Q σ gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hscale : ∀ i < k, SatisfiesScalingConditionOn
      (localPreconditionedPotential FTilde (Real.sqrt σ)) gF xStar τ (x i) (s i))
    (hrun : IsDistributedAdaptiveFWRunOn Q
      (localPreconditionedPotential FTilde (Real.sqrt σ)) gF x s 1 γSeq αSeq) :
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    F (x k) - F xStar ≤
      (F (x 0) - F xStar) *
        ∏ i ∈ Finset.range k,
          linearContractionFactor τ (μEuk / (μEuk + 2 * Real.sqrt σ)) 1 1 γMin (αSeq i) :=
  distributed_adaptiveFW_linear_rate_of_linear hQ hF hFTilde hFTilde_conv hsc hμ
    (Real.sqrt_pos.2 hσ) hτ (hsim.toHasLinearStatisticalSimilarityOn hσ.le)
    hxStar hmin hscale hrun

/-- Interior-minimizer multi-step linear convergence of Algorithm 2 under linear statistical
similarity, specializing `τ = (δ / D) * (ε / D_V)`
when `Metric.closedBall xStar δ ⊆ Q`. -/
theorem distributed_adaptiveFW_linear_rate_interior_of_linear [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {x s : ℕ → H} {γSeq αSeq : ℕ → ℝ} {xStar : H} {μEuk σTilde δ D D_V ε : ℝ} {k : ℕ}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σTilde)
    (hsim : HasLinearStatisticalSimilarityOn Q σTilde gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hδ : 0 < δ) (hball : Metric.closedBall xStar δ ⊆ Q)
    (hD : 0 < D) (hDV : 0 < D_V) (hε : 0 < ε)
    (hVxStar : ∀ i < k, ε ≤
      bregmanDivergence (localPreconditionedPotential FTilde σTilde) xStar (x i))
    (hVsx_pos : ∀ i < k, 0 <
      bregmanDivergence (localPreconditionedPotential FTilde σTilde) (s i) (x i))
    (hVsx_le : ∀ i < k,
      bregmanDivergence (localPreconditionedPotential FTilde σTilde) (s i) (x i) ≤ D_V)
    (hdist_pos : ∀ i < k, 0 < ‖xStar - x i‖)
    (hdist_le : ∀ i < k, ‖xStar - x i‖ ≤ D)
    (hrun : IsDistributedAdaptiveFWRunOn Q
      (localPreconditionedPotential FTilde σTilde) gF x s 1 γSeq αSeq) :
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    F (x k) - F xStar ≤
      (F (x 0) - F xStar) *
        ∏ i ∈ Finset.range k,
          linearContractionFactor ((δ / D) * (ε / D_V))
            (μEuk / (μEuk + 2 * σTilde)) 1 1 γMin (αSeq i) := by
  have hF_conv : ConvexOn ℝ Q F := hsc.convexOn fun r ↦ by positivity
  have hrs := distributed_isRelativelySmoothOn_of_linear hQ hF hFTilde hsim
  have hrsc := distributed_isRelativelyStronglyConvexOn_of_linear hQ hF hFTilde hsc hμ hσ hsim
  have hrun' := hrun.toIsAdaptiveFWRunOn hQ hrs hF
  have hres := adaptiveFW_linear_rate_interior hF_conv hF hxStar hmin hrsc
    (by positivity) zero_lt_one hδ hball hD hDV hε hVxStar hVsx_pos hVsx_le
    hdist_pos hdist_le hrun'
  simpa only [Finset.sup'_const] using hres

/-- Interior-minimizer multi-step linear convergence of Algorithm 2 under quadratic statistical
similarity `HasStatisticalSimilarityOn Q σ gF gFTilde` (`0 < σ`), specializing
`τ = (δ / D) * (ε / D_V)` when `Metric.closedBall xStar δ ⊆ Q`. -/
theorem distributed_adaptiveFW_linear_rate_interior [CompleteSpace H]
    {Q : Set H} (hQ : Convex ℝ Q)
    {F FTilde : H → ℝ} {gF gFTilde : H → H}
    {x s : ℕ → H} {γSeq αSeq : ℕ → ℝ} {xStar : H} {μEuk σ δ D D_V ε : ℝ} {k : ℕ}
    (hF : ∀ z ∈ Q, HasGradientAt F (gF z) z)
    (hFTilde : ∀ z ∈ Q, HasGradientAt FTilde (gFTilde z) z)
    (hsc : StrongConvexOn Q μEuk F)
    (hμ : 0 < μEuk) (hσ : 0 < σ)
    (hsim : HasStatisticalSimilarityOn Q σ gF gFTilde)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn F Q xStar)
    (hδ : 0 < δ) (hball : Metric.closedBall xStar δ ⊆ Q)
    (hD : 0 < D) (hDV : 0 < D_V) (hε : 0 < ε)
    (hVxStar : ∀ i < k, ε ≤
      bregmanDivergence (localPreconditionedPotential FTilde (Real.sqrt σ)) xStar (x i))
    (hVsx_pos : ∀ i < k, 0 <
      bregmanDivergence (localPreconditionedPotential FTilde (Real.sqrt σ)) (s i) (x i))
    (hVsx_le : ∀ i < k,
      bregmanDivergence (localPreconditionedPotential FTilde (Real.sqrt σ)) (s i) (x i) ≤ D_V)
    (hdist_pos : ∀ i < k, 0 < ‖xStar - x i‖)
    (hdist_le : ∀ i < k, ‖xStar - x i‖ ≤ D)
    (hrun : IsDistributedAdaptiveFWRunOn Q
      (localPreconditionedPotential FTilde (Real.sqrt σ)) gF x s 1 γSeq αSeq) :
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    F (x k) - F xStar ≤
      (F (x 0) - F xStar) *
        ∏ i ∈ Finset.range k,
          linearContractionFactor ((δ / D) * (ε / D_V))
            (μEuk / (μEuk + 2 * Real.sqrt σ)) 1 1 γMin (αSeq i) :=
  distributed_adaptiveFW_linear_rate_interior_of_linear hQ hF hFTilde hsc hμ
    (Real.sqrt_pos.2 hσ) (hsim.toHasLinearStatisticalSimilarityOn hσ.le)
    hxStar hmin hδ hball hD hDV hε hVxStar hVsx_pos hVsx_le hdist_pos hdist_le hrun

end DistributedAdaptiveFW

/-! ### Concrete non-degenerate intended-domain joint and trajectory witnesses -/

section Witness

private theorem norm_euclidean2_single_zero (a : ℝ) :
    ‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [EuclideanSpace.single, Real.sqrt_sq_eq_abs]

private theorem single_zero_sub_single_zero (a b : ℝ) :
    (EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 b =
      EuclideanSpace.single 0 (a - b) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private theorem isLinearMinOracle_unitBall2_single_zero_pos {a : ℝ} (ha : 0 < a) :
    Optimization.IsLinearMinOracle
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace.single 0 a)
      (EuclideanSpace.single 0 (-1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean2_single_zero]
    norm_num
  · intro y hy
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy0_abs : |y 0| ≤ 1 := by
      have hcomp : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
      simpa [Real.norm_eq_abs] using hcomp.trans hy_norm
    have hy0_ge : -1 ≤ y 0 := (abs_le.1 hy0_abs).1
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp only [RCLike.conj_to_real, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    nlinarith

private theorem isLinearMinOracle_unitBall2_zero :
    Optimization.IsLinearMinOracle
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 0 :=
  ⟨Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ by simp⟩

/-- Concrete non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with
`Q = Metric.closedBall 0 1`, `F(x) = ‖x‖ ^ 2`, `FTilde(x) = (1 / 2) * ‖x‖ ^ 2`, and `xStar = 0`,
simultaneously verifying convexity and compactness of `Q`, interior optimality of `xStar`,
Euclidean `2`-strong convexity of `F`, `1`-linear statistical similarity, `1`-relative smoothness,
`(1 / 2)`-relative strong convexity, and Triangle Scaling Exponent `γ = 2`. -/
theorem exists_intended_domain_adaptiveFW_witness :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (F FTilde : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gF gFTilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ Q ∧
        IsCompact Q ∧
        xStar ∈ interior Q ∧
        IsMinOn F Q xStar ∧
        (∀ x ∈ Q, HasGradientAt F (gF x) x) ∧
        (∀ x ∈ Q, HasGradientAt FTilde (gFTilde x) x) ∧
        StrongConvexOn Q 2 F ∧
        HasLinearStatisticalSimilarityOn Q 1 gF gFTilde ∧
        Optimization.IsRelativelySmoothOn Q 1 (localPreconditionedPotential FTilde 1) F ∧
        IsRelativelyStronglyConvexOn Q (1 / 2) 1 (localPreconditionedPotential FTilde 1) F ∧
        HasTriangleScalingOn Q 2 (localPreconditionedPotential FTilde 1) := by
  let H2 := EuclideanSpace ℝ (Fin 2)
  refine ⟨Metric.closedBall (0 : H2) 1,
    fun x : H2 ↦ ‖x‖ ^ 2,
    fun x : H2 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2,
    fun x : H2 ↦ (2 : ℝ) • x,
    fun x : H2 ↦ x,
    (0 : H2), ?_⟩
  have hF_grad : ∀ x : H2, HasGradientAt (fun y : H2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_norm_sq x)).const_mul
      (2 : ℝ)
    convert h using 1
    · ext y
      ring
    · ext v
      simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]
  have hFT_grad : ∀ x : H2, HasGradientAt (fun y : H2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x :=
    hasGradientAt_half_norm_sq
  have hQ_conv : Convex ℝ (Metric.closedBall (0 : H2) 1) := convex_closedBall 0 1
  have hQ_comp : IsCompact (Metric.closedBall (0 : H2) 1) := isCompact_closedBall 0 1
  have hxStar_int : (0 : H2) ∈ interior (Metric.closedBall (0 : H2) 1) :=
    Metric.isOpen_ball.subset_interior_iff.2 Metric.ball_subset_closedBall
      (Metric.mem_ball_self zero_lt_one)
  have hxStar_min : IsMinOn (fun y : H2 ↦ ‖y‖ ^ 2) (Metric.closedBall (0 : H2) 1) 0 := by
    intro x _
    simp
  have hF_sc : StrongConvexOn (Metric.closedBall (0 : H2) 1) 2 (fun y : H2 ↦ ‖y‖ ^ 2) := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hQ_conv (fun x _ ↦ hF_grad x)]
    intro x _ y _
    have hinner : ⟪(2 : ℝ) • y - (2 : ℝ) • x, y - x⟫_ℝ = 2 * ‖y - x‖ ^ 2 := by
      rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith
  have hsim : HasLinearStatisticalSimilarityOn (Metric.closedBall (0 : H2) 1) 1
      (fun x : H2 ↦ (2 : ℝ) • x) (fun x : H2 ↦ x) := by
    intro x _ y _
    have hvec : (2 : ℝ) • x - x - ((2 : ℝ) • y - y) = x - y := by module
    rw [hvec, one_mul]
  have hrs := distributed_isRelativelySmoothOn_of_linear hQ_conv
    (fun x _ ↦ hF_grad x) (fun x _ ↦ hFT_grad x) hsim
  have hrsc : IsRelativelyStronglyConvexOn (Metric.closedBall (0 : H2) 1) (1 / 2) 1
      (localPreconditionedPotential (fun y : H2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 1)
      (fun y : H2 ↦ ‖y‖ ^ 2) := by
    have h := distributed_isRelativelyStronglyConvexOn_of_linear hQ_conv
      (fun x _ ↦ hF_grad x) (fun x _ ↦ hFT_grad x) hF_sc two_pos zero_lt_one hsim
    have hnum : (2 : ℝ) / (2 + 2 * 1) = 1 / 2 := by norm_num
    rwa [hnum] at h
  have htse : HasTriangleScalingOn (Metric.closedBall (0 : H2) 1) 2
      (localPreconditionedPotential (fun y : H2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 1) := by
    rw [hasTriangleScalingOn_iff]
    intro x _ z _ zTilde _ θ hθ
    have hpot_eq : localPreconditionedPotential (fun y : H2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 1 =
        fun y : H2 ↦ ‖y‖ ^ 2 := by
      ext y; simp only [localPreconditionedPotential_apply]; ring
    have hdiv_norm : ∀ u v : H2,
        bregmanDivergence (fun y : H2 ↦ ‖y‖ ^ 2) u v = ‖u - v‖ ^ 2 := by
      intro u v
      have hgrad := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF_grad v)).bregmanDivergence_eq
      rw [hgrad, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
        norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
      ring
    rw [hpot_eq, hdiv_norm, hdiv_norm]
    have hcomb : ((1 - θ) • x + θ • z) - ((1 - θ) • x + θ • zTilde) = θ • (z - zTilde) := by
      module
    rw [hcomb, norm_smul, Real.norm_of_nonneg hθ.1, mul_pow, ← rpow_natCast]
    norm_num
  exact ⟨hQ_conv, hQ_comp, hxStar_int, hxStar_min,
    fun x _ ↦ hF_grad x, fun x _ ↦ hFT_grad x, hF_sc, hsim, hrs, hrsc, htse⟩

/-- Full infinite non-degenerate trajectory witness on `EuclideanSpace ℝ (Fin 2)` with
`Q = Metric.closedBall 0 1`, `F x = ‖x‖ ^ 2`, `FTilde x = (1 / 2) * ‖x‖ ^ 2`, and `xStar = 0`:
exhibits both an infinite strictly non-stationary `IsAdaptiveFWRunOn` trajectory
`x k = EuclideanSpace.single 0 (1 / 2 ^ (k + 1))` (`x k ≠ xStar` and `0 < F (x k) - F xStar` for
every `k : ℕ`) and a non-degenerate `IsDistributedAdaptiveFWRunOn` trajectory. -/
theorem exists_intended_domain_adaptiveFW_run_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let FTilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (LSeq γSeq αSeq : ℕ → ℝ)
      (xDist sDist : ℕ → EuclideanSpace ℝ (Fin 2)) (αDist : ℕ → ℝ),
      (∀ k : ℕ, x k = EuclideanSpace.single 0 (1 / (2 : ℝ) ^ (k + 1))) ∧
      (∀ k : ℕ, s k = EuclideanSpace.single 0 (-1 : ℝ)) ∧
      (∀ k : ℕ, LSeq k = 2) ∧
      (∀ k : ℕ, γSeq k = 2) ∧
      IsAdaptiveFWRunOn Q (localPreconditionedPotential FTilde 1) F gF x s LSeq γSeq αSeq ∧
      (∀ k : ℕ, x k ≠ xStar) ∧
      (∀ k : ℕ, 0 < F (x k) - F xStar) ∧
      IsDistributedAdaptiveFWRunOn Q
        (localPreconditionedPotential FTilde 1) gF xDist sDist 1 (fun _ ↦ 2) αDist ∧
      xDist 0 ≠ xStar ∧
      0 < F (xDist 0) - F xStar := by
  intro Q F FTilde gF xStar
  let H2 := EuclideanSpace ℝ (Fin 2)
  let c : ℕ → ℝ := fun k ↦ 1 / (2 : ℝ) ^ (k + 1)
  let x : ℕ → H2 := fun k ↦ EuclideanSpace.single 0 (c k)
  let s : ℕ → H2 := fun _ ↦ EuclideanSpace.single 0 (-1 : ℝ)
  let LSeq : ℕ → ℝ := fun _ ↦ 2
  let γSeq : ℕ → ℝ := fun _ ↦ 2
  let αSeq : ℕ → ℝ := fun k ↦ c k / (2 * (1 + c k))
  let xDist : ℕ → H2 := fun n ↦ if n = 0 then EuclideanSpace.single 0 (1 / 2 : ℝ) else 0
  let sDist : ℕ → H2 := fun n ↦ if n = 0 then EuclideanSpace.single 0 (-1 : ℝ) else 0
  let αDist : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 3 else 1
  have hF_grad : ∀ z : H2, HasGradientAt F (gF z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_norm_sq z)).const_mul
      (2 : ℝ)
    convert h using 1
    · ext y
      dsimp [F]
      ring
    · ext v
      simp only [gF, smul_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]
  have hpot_eq : localPreconditionedPotential FTilde 1 = F := by
    ext y
    simp only [localPreconditionedPotential_apply, FTilde, F]
    ring
  have hdiv_norm : ∀ u v : H2,
      bregmanDivergence (localPreconditionedPotential FTilde 1) u v = ‖u - v‖ ^ 2 := by
    intro u v
    rw [hpot_eq]
    have hgrad := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF_grad v)).bregmanDivergence_eq
    rw [hgrad, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
    dsimp [c]
    positivity
  have hc_le_half : ∀ k : ℕ, c k ≤ 1 / 2 := by
    intro k
    dsimp [c]
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 k)
    rw [pow_one] at hpow
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hrun :
      IsAdaptiveFWRunOn Q (localPreconditionedPotential FTilde 1) F gF x s LSeq γSeq αSeq := by
    rw [isAdaptiveFWRunOn_iff]
    intro k
    rw [isAdaptiveFWStepOn_iff]
    have hck_pos : 0 < c k := hc_pos k
    have hck_le : c k ≤ 1 / 2 := hc_le_half k
    have hxk_mem : x k ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [x]
      rw [norm_euclidean2_single_zero, abs_of_pos hck_pos]
      linarith
    have hsk_lmo : Optimization.IsLinearMinOracle Q (gF (x k)) (s k) := by
      have hg_eq : gF (x k) = EuclideanSpace.single 0 (2 * c k) := by
        ext i
        fin_cases i <;> simp [gF, x, EuclideanSpace.single]
      rw [hg_eq]
      exact isLinearMinOracle_unitBall2_single_zero_pos (by positivity)
    have hdiff_sk : s k - x k = EuclideanSpace.single 0 (-1 - c k) :=
      single_zero_sub_single_zero (-1) (c k)
    have hG_eq : -⟪gF (x k), s k - x k⟫_ℝ = 2 * c k * (1 + c k) := by
      rw [hdiff_sk]
      dsimp [gF, x]
      rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
      ring
    have hV_eq :
        bregmanDivergence (localPreconditionedPotential FTilde 1) (s k) (x k) =
          (1 + c k) ^ 2 := by
      rw [hdiv_norm, hdiff_sk, norm_euclidean2_single_zero, sq_abs]
      ring
    have hα_eq :
        αSeq k = adaptiveStepSize (LSeq k) (γSeq k) (-⟪gF (x k), s k - x k⟫_ℝ)
          (bregmanDivergence (localPreconditionedPotential FTilde 1) (s k) (x k)) := by
      have hV_pos : 0 < (1 + c k) ^ 2 := by positivity
      rw [hG_eq, hV_eq, adaptiveStepSize_of_pos hV_pos]
      dsimp [LSeq, γSeq, αSeq]
      have hratio :
          ((2 * c k * (1 + c k)) / (2 * 2 * (1 + c k) ^ 2)) ^ (1 / ((2 : ℝ) - 1)) =
            c k / (2 * (1 + c k)) := by
        have h1c : 1 + c k ≠ 0 := by linarith
        have hexp : (1 : ℝ) / (2 - 1) = 1 := by norm_num
        rw [hexp, rpow_one]
        field_simp [h1c]
      rw [hratio, min_eq_left]
      rw [div_le_one (by positivity)]
      linarith
    have hx_next : x (k + 1) = x k + αSeq k • (s k - x k) := by
      have hc_succ : c (k + 1) = c k / 2 := by
        dsimp [c]
        rw [pow_succ]
        ring
      rw [hdiff_sk]
      dsimp [x, αSeq]
      apply PiLp.ext
      intro i
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      fin_cases i
      · simp [EuclideanSpace.single, hc_succ]
        have h1c : 1 + c k ≠ 0 := by linarith
        field_simp [h1c]
        ring
      · simp [EuclideanSpace.single]
    have hdesc :
        F (x (k + 1)) ≤
          F (x k) + αSeq k * ⟪gF (x k), s k - x k⟫_ℝ +
            αSeq k ^ γSeq k * LSeq k *
              bregmanDivergence (localPreconditionedPotential FTilde 1) (s k) (x k) := by
      have hquad : F (x (k + 1)) =
          F (x k) + ⟪gF (x k), x (k + 1) - x k⟫_ℝ + ‖x (k + 1) - x k‖ ^ 2 := by
        have hgrad :=
          (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF_grad (x k))).bregmanDivergence_eq
            (x (k + 1))
        rw [innerSL_apply_apply] at hgrad
        have h1 : bregmanDivergence F (x (k + 1)) (x k) = ‖x (k + 1) - x k‖ ^ 2 := by
          rw [← hpot_eq]
          exact hdiv_norm (x (k + 1)) (x k)
        linarith
      have hstep_vec : x (k + 1) - x k = αSeq k • (s k - x k) := by
        rw [hx_next]
        module
      rw [hquad, hstep_vec, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by dsimp [αSeq]; positivity),
        mul_pow, ← hdiv_norm (s k) (x k)]
      dsimp [γSeq, LSeq]
      rw [rpow_two]
      have hV_nn :
          0 ≤ αSeq k ^ 2 *
            bregmanDivergence (localPreconditionedPotential FTilde 1) (s k) (x k) := by
        rw [hdiv_norm]
        positivity
      linarith
    exact ⟨hxk_mem, hsk_lmo, by dsimp [LSeq]; norm_num,
      ⟨by dsimp [γSeq]; norm_num, by dsimp [γSeq]; norm_num⟩, hα_eq, hx_next, hdesc⟩
  have hdist_run :
      IsDistributedAdaptiveFWRunOn Q
        (localPreconditionedPotential FTilde 1) gF xDist sDist 1 (fun _ ↦ 2) αDist := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hdiff0 : sDist 0 - xDist 0 = EuclideanSpace.single 0 (-3 / 2 : ℝ) := by
        dsimp [sDist, xDist]
        rw [single_zero_sub_single_zero]
        norm_num
      refine ⟨?_, ?_, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [xDist]
        rw [norm_euclidean2_single_zero]
        norm_num
      · have hg0 : gF (xDist 0) = EuclideanSpace.single 0 (1 : ℝ) := by
          ext i
          fin_cases i <;> simp [gF, xDist, EuclideanSpace.single]
        rw [hg0]
        exact isLinearMinOracle_unitBall2_single_zero_pos zero_lt_one
      · have hG0 : -⟪gF (xDist 0), sDist 0 - xDist 0⟫_ℝ = 3 / 2 := by
          rw [hdiff0]
          dsimp [gF, xDist]
          rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
          simp only [EuclideanSpace.single]
          norm_num
        have hV0 :
            bregmanDivergence (localPreconditionedPotential FTilde 1) (sDist 0) (xDist 0) =
              9 / 4 := by
          rw [hdiv_norm, hdiff0, norm_euclidean2_single_zero]
          norm_num
        rw [hG0, hV0, adaptiveStepSize_of_pos (by norm_num)]
        dsimp [αDist]
        have hratio : ((3 / 2 : ℝ) / (2 * 1 * (9 / 4))) ^ (1 / ((2 : ℝ) - 1)) = 1 / 3 := by
          norm_num
        rw [hratio]
        norm_num
      · ext i
        fin_cases i <;> simp [xDist, sDist, αDist, EuclideanSpace.single]
        norm_num
      · have hx1 : xDist 1 = 0 := by simp [xDist]
        rw [hx1, hdiv_norm, hdiv_norm]
        have h0x : (0 : H2) - xDist 0 = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
          have hzero : (0 : H2) = EuclideanSpace.single 0 0 := by
            ext i
            fin_cases i <;> simp [EuclideanSpace.single]
          dsimp [xDist]
          rw [hzero, single_zero_sub_single_zero]
          norm_num
        rw [h0x, hdiff0, norm_euclidean2_single_zero, norm_euclidean2_single_zero]
        dsimp [αDist]
        norm_num
    · have hk0 : k ≠ 0 := hk_pos.ne'
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hxk : xDist k = 0 := ite_eq_right fun h0 ↦ absurd h0 hk0
      have hxk1 : xDist (k + 1) = 0 := ite_eq_right fun h0 ↦ absurd h0 hk1
      have hsk : sDist k = 0 := ite_eq_right fun h0 ↦ absurd h0 hk0
      have hαk : αDist k = 1 := ite_eq_right fun h0 ↦ absurd h0 hk0
      rw [hxk, hxk1, hsk, hαk]
      refine ⟨Metric.mem_closedBall_self zero_le_one, ?_, zero_lt_one, ⟨by norm_num, by norm_num⟩,
        ?_, by simp, ?_⟩
      · have hg0 : gF 0 = 0 := by simp [gF]
        rw [hg0]
        exact isLinearMinOracle_unitBall2_zero
      · rw [hdiv_norm]
        simp [adaptiveStepSize_of_nonpos]
      · rw [hdiv_norm]
        simp
  refine ⟨x, s, LSeq, γSeq, αSeq, xDist, sDist, αDist,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hrun, ?_, ?_, hdist_run, ?_, ?_⟩
  · intro k h0
    have hn : ‖x k‖ = ‖xStar‖ := congrArg norm h0
    dsimp [x, xStar] at hn
    rw [norm_euclidean2_single_zero, abs_of_pos (hc_pos k), norm_zero] at hn
    exact (hc_pos k).ne' hn
  · intro k
    dsimp [F, x, xStar]
    rw [norm_euclidean2_single_zero, abs_of_pos (hc_pos k), norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact sq_pos_of_pos (hc_pos k)
  · intro h0
    have hn : ‖xDist 0‖ = ‖xStar‖ := congrArg norm h0
    dsimp [xDist, xStar] at hn
    rw [norm_euclidean2_single_zero, norm_zero] at hn
    norm_num at hn
  · dsimp [F, xDist, xStar]
    rw [norm_euclidean2_single_zero, norm_zero]
    norm_num

end Witness

end Papers.arxiv_2507_05669
