module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lévy-Type Integro-Differential Operators, Ergodicity, and Lyapunov Rate Functions

Foundational definitions and analytic preliminaries for studying ergodic properties of Lévy-type
Markov processes on $\mathbb{R}^d$ via Foster–Lyapunov inequalities and local Dobrushin
minorization.

## Main declarations

- **Lévy-type integro-differential operators**: `levyTypeIntegrand`, `levyTypeDomain`,
  `levyTypeOp`, local Taylor remainder integrability `integrableOn_levyTypeIntegrand_ball`,
  full jump-measure integrability `integrable_levyTypeIntegrand`, compactly supported $C^2$
  domain inclusion `mem_levyTypeDomain_of_hasCompactSupport`, and linearity rules
  `levyTypeOp_const`, `levyTypeOp_add`, `levyTypeOp_smul`.
- **Semigroup generators, ergodicity, and local Dobrushin conditions**:
  `HasSemigroupGenerator`, `IsStronglyErgodic`, `IsPsiErgodic`, `IsLocalDobrushin`,
  `IsLocalDobrushin.of_isSmallSetDoeblinMinorized`,
  `isLocalDobrushin_univ_iff_dobrushinCoeff_lt_one`, `IsPsiErgodic.isStronglyErgodic`, and
  `IsStronglyErgodic.unique_invariant`.
- **Lyapunov rate functions and drift inequalities**: `IsLyapunovRateFun`,
  `IsGeneratorLyapunov`, `IsSkeletonLyapunov`, `isLyapunovRateFun_const_mul_rpow`,
  sublinearity `IsLyapunovRateFun.le_mul_self`, and non-vacuity benchmark
  `exists_isGeneratorLyapunov`.
- **Rate integral $F$, generalized inverse $F^{-1}$, and ergodic rate $\psi$**:
  `rateIntegralF`, `rateIntegralInv`, `ergodicRatePsi`, continuity, monotonicity, and
  antitonicity (`continuousOn_rateIntegralF`, `strictMonoOn_rateIntegralF`,
  `rateIntegralInv_monotone`, `ergodicRatePsi_antitoneOn`), divergence and inversion
  (`tendsto_rateIntegralF_atTop`, `rateIntegralF_rateIntegralInv`,
  `tendsto_rateIntegralInv_atTop`), decay `tendsto_ergodicRatePsi_zero`, and closed-form
  polynomial ($0 < \theta < 1$) and exponential ($\theta = 1$) rate formulas.
- **Pseudo-differential symbols**: `levyTypeSymbolIntegrand`, `levyTypeSymbol`,
  `integrable_levyTypeSymbolIntegrand`, `norm_levyTypeSymbol_le`, `HasBoundedContSymbol`,
  `HasVanishingLargeScaleSymbol`, `hasBoundedContSymbol_const`, and
  `hasVanishingLargeScaleSymbol_const`.

## Source correspondence

Formalizes the analytic setup and ergodic-rate preliminaries from Section 1 of Yana Mokanu,
*On ergodic property of some Lévy-type processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`).

## Formalization notes

- In the displayed formula for the symbol $q(x, \xi)$ in Section 1 of the source manuscript, the
  oscillatory factor inside the jump integral against $\nu(x, \mathrm{d}u)$ is printed as
  $e^{i \xi \cdot x}$ with truncation $\mathbb{I}_{|u| \le 1}$; `levyTypeSymbol` uses the
  jump variable $e^{i \langle \xi, u \rangle}$ and truncation $\mathbb{I}_{\|u\| < 1}$ matching
  the operator $L$ so that the jump integral converges for every Lévy measure and aligns with
  `levyTypeIntegrand`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### 1. Lévy-Type Integro-Differential Operators -/

section LevyTypeOperator

variable {d : ℕ}

/-- Jump-compensated integrand
$f(x + u) - f(x) - \langle \nabla f(x), u \rangle \mathbb{I}_{\|u\| < 1}$
appearing in the Lévy-type integro-differential operator on $\mathbb{R}^d$. -/
def levyTypeIntegrand (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + u) - f x - if ‖u‖ < 1 then ⟪eucGrad f x, u⟫ else 0

/-- Definitional unfolding of `levyTypeIntegrand`. -/
theorem levyTypeIntegrand_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    levyTypeIntegrand f = fun x u ↦
      f (x + u) - f x - if ‖u‖ < 1 then ⟪eucGrad f x, u⟫ else 0 := rfl

/-- Pointwise evaluation of `levyTypeIntegrand`. -/
@[simp, grind =]
theorem levyTypeIntegrand_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    levyTypeIntegrand f x u =
      f (x + u) - f x - if ‖u‖ < 1 then ⟪eucGrad f x, u⟫ else 0 := rfl

/-- Natural domain $\mathcal{D}_0$ of the Lévy-type operator with jump kernel $\nu$, consisting
of $C^2$ functions on $\mathbb{R}^d$ whose increments $u \mapsto f(x + u) - f(x)$ are
$\nu(x, \cdot)$-integrable on $\{u \mid \|u\| \ge 1\}$ for every $x \in \mathbb{R}^d$. -/
def levyTypeDomain
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ContDiff ℝ 2 f ∧ ∀ x, IntegrableOn (fun u ↦ f (x + u) - f x) {u | 1 ≤ ‖u‖} (ν x)}

/-- Definitional unfolding of `levyTypeDomain`. -/
theorem levyTypeDomain_def
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) :
    levyTypeDomain ν =
      {f | ContDiff ℝ 2 f ∧ ∀ x, IntegrableOn (fun u ↦ f (x + u) - f x) {u | 1 ≤ ‖u‖} (ν x)} :=
  rfl

/-- Membership characterization for `levyTypeDomain`. -/
@[simp, grind =]
theorem mem_levyTypeDomain_iff
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ levyTypeDomain ν ↔
      ContDiff ℝ 2 f ∧ ∀ x, IntegrableOn (fun u ↦ f (x + u) - f x) {u | 1 ≤ ‖u‖} (ν x) :=
  Iff.rfl

/-- Lévy-type integro-differential operator
$Lf(x) = \langle \ell(x), \nabla f(x) \rangle +
\int_{\mathbb{R}^d} \bigl(f(x + u) - f(x) -
\langle \nabla f(x), u \rangle \mathbb{I}_{\|u\| < 1}\bigr)\,\nu(x, \mathrm{d}u)$
with drift coefficient $\ell$ and jump kernel $\nu$. -/
def levyTypeOp (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪ℓ x, eucGrad f x⟫ + ∫ u, levyTypeIntegrand f x u ∂(ν x)

/-- Definitional unfolding of `levyTypeOp`. -/
theorem levyTypeOp_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    levyTypeOp ℓ ν f = fun x ↦ ⟪ℓ x, eucGrad f x⟫ + ∫ u, levyTypeIntegrand f x u ∂(ν x) := rfl

/-- Pointwise evaluation of `levyTypeOp`. -/
@[simp, grind =]
theorem levyTypeOp_apply (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeOp ℓ ν f x = ⟪ℓ x, eucGrad f x⟫ + ∫ u, levyTypeIntegrand f x u ∂(ν x) := rfl

private lemma measurable_levyTypeIntegrand {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (levyTypeIntegrand f x) := by
  have h1 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + u) - f x :=
    (hf.comp (continuous_const.add continuous_id)).sub continuous_const |>.measurable
  have h2 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      if ‖u‖ < 1 then ⟪eucGrad f x, u⟫ else 0 :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      (continuous_const.inner continuous_id).measurable measurable_const
  exact h1.sub h2

private lemma exists_taylor_bound_closedBall {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      ‖f (x + u) - f x - ⟪eucGrad f x, u⟫‖ ≤ C * ‖u‖ ^ 2 := by
  let F := fderiv ℝ f
  have hF1 : ContDiff ℝ 1 F := hf.fderiv_right (by norm_num)
  have hF_diff : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hF'_cont : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩ hF'_cont.norm.continuousOn
  refine ⟨‖fderiv ℝ F y₀‖, norm_nonneg _, fun u hu ↦ ?_⟩
  have hF_lip : ∀ y ∈ Metric.closedBall x 1, ‖F y - F x‖ ≤ ‖fderiv ℝ F y₀‖ * ‖y - x‖ :=
    fun y hy ↦ (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hF_diff z) (fun z hz ↦ hy₀ hz) (Metric.mem_closedBall_self zero_le_one) hy
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y - f x - F x (y - x)
  have hh_deriv : ∀ y, HasFDerivAt h (F y - F x) y := fun y ↦ by
    have h1 := ((hf.differentiable (by norm_num)) y).hasFDerivAt.sub_const (f x)
    have h2 : HasFDerivAt (fun z ↦ F x (z - x)) (F x) y := by
      have heq : (fun z ↦ F x (z - x)) = fun z ↦ F x z - F x x := by
        ext z; exact (F x).map_sub z x
      rw [heq]
      exact (F x).hasFDerivAt.sub_const (F x x)
    exact h1.sub h2
  have hxu_mem : x + u ∈ Metric.closedBall x 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hseg_sub : segment ℝ x (x + u) ⊆ Metric.closedBall x 1 :=
    (convex_closedBall x 1).segment_subset (Metric.mem_closedBall_self zero_le_one) hxu_mem
  have hh_bound : ∀ y ∈ segment ℝ x (x + u), ‖fderiv ℝ h y‖ ≤ ‖fderiv ℝ F y₀‖ * ‖u‖ := by
    intro y hy
    rw [(hh_deriv y).fderiv]
    have hyx : ‖y - x‖ ≤ ‖u‖ := by
      rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
      have hdiff : a • x + b • (x + u) - x = b • u := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg u) (by linarith)
    exact (hF_lip y (hseg_sub hy)).trans
      (mul_le_mul_of_nonneg_left hyx (norm_nonneg _))
  have hmvi := (convex_segment x (x + u)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hh_deriv z).differentiableAt) hh_bound
    (left_mem_segment ℝ x (x + u)) (right_mem_segment ℝ x (x + u))
  have hhx : h x = 0 := by simp [h]
  have hhxu : h (x + u) = f (x + u) - f x - ⟪eucGrad f x, u⟫ := by
    simp [h, F, inner_eucGrad]
  rw [hhxu, hhx, sub_zero, add_sub_cancel_left] at hmvi
  exact hmvi.trans_eq (by ring)

/-- For $f \in C^2(\mathbb{R}^d)$ and a Lévy measure $\nu(x, \cdot)$, the jump-compensated
integrand `levyTypeIntegrand f x` is $\nu(x, \cdot)$-integrable on the unit ball
$\{u \mid \|u\| < 1\}$. -/
theorem integrableOn_levyTypeIntegrand_ball
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) :
    IntegrableOn (levyTypeIntegrand f x) {u | ‖u‖ < 1} (ν x) := by
  obtain ⟨C, _, hC⟩ := exists_taylor_bound_closedBall hf x
  have hdom : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ C * min (1 : ℝ) (‖u‖ ^ 2))
      {u | ‖u‖ < 1} (ν x) :=
    (hν.integrable_min_one_norm_sq.const_mul C).integrableOn
  refine hdom.mono' (measurable_levyTypeIntegrand hf.continuous x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt continuous_norm.measurable measurable_const)]
    with u hu
  change ‖u‖ < 1 at hu
  rw [levyTypeIntegrand_apply]
  split_ifs
  have hmin : min (1 : ℝ) (‖u‖ ^ 2) = ‖u‖ ^ 2 := min_eq_right (by nlinarith [norm_nonneg u])
  rw [hmin]
  exact hC u hu.le

/-- For $f$ in the natural domain `levyTypeDomain ν` and a Lévy measure $\nu(x, \cdot)$,
`levyTypeIntegrand f x` is $\nu(x, \cdot)$-integrable on all of $\mathbb{R}^d$. -/
theorem integrable_levyTypeIntegrand
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) :
    Integrable (levyTypeIntegrand f x) (ν x) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {u | ‖u‖ < 1}
  have h1 : IntegrableOn (levyTypeIntegrand f x) s (ν x) :=
    integrableOn_levyTypeIntegrand_ball hf.1 hν
  have h2 : IntegrableOn (levyTypeIntegrand f x) sᶜ (ν x) := by
    have hcompl : sᶜ = {u : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖u‖} := by
      ext u; simp [s]
    rw [hcompl]
    refine (hf.2 x).congr_fun (fun u hu ↦ ?_)
      (measurableSet_le measurable_const continuous_norm.measurable)
    change 1 ≤ ‖u‖ at hu
    rw [levyTypeIntegrand_apply]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hu)
    · ring
  exact integrableOn_univ.mp (by simpa only [union_compl_self] using h1.union h2)

/-- Every compactly supported $C^2$ function on $\mathbb{R}^d$ belongs to `levyTypeDomain ν`
whenever $\nu(x, \cdot)$ is a Lévy measure for every $x \in \mathbb{R}^d$. -/
theorem mem_levyTypeDomain_of_hasCompactSupport
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ x, IsLevyMeasure (ν x))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) :
    f ∈ levyTypeDomain ν := by
  refine ⟨hf, fun x ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hsupp.exists_bound_of_continuousOn hf.continuous.continuousOn
  set C : ℝ := max C₀ 0
  have hC : ∀ y, ‖f y‖ ≤ C := fun y ↦ by
    by_cases hy : y ∈ tsupport f
    · exact (hC₀ y hy).trans (le_max_left C₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact le_max_right C₀ 0
  have : IsFiniteMeasure ((ν x).restrict {u : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖u‖}) :=
    (hν x).isFiniteMeasure_restrict_norm_ge zero_lt_one
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + u) - f x :=
    (hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  refine Integrable.of_bound hcont.aestronglyMeasurable (2 * C) (ae_of_all _ fun u ↦ ?_)
  calc
    ‖f (x + u) - f x‖ ≤ ‖f (x + u)‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hC (x + u)) (hC x)
    _ = 2 * C := by ring

private lemma eucGrad_add_apply {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    eucGrad (f + g) x = eucGrad f x + eucGrad g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_eucGrad, fderiv_add hf hg, add_apply,
    inner_add_left, inner_eucGrad, inner_eucGrad]

private lemma eucGrad_smul_apply (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    eucGrad (c • f) x = c • eucGrad f x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_eucGrad, fderiv_const_smul hf, smul_apply, smul_eq_mul,
    real_inner_smul_left, inner_eucGrad]

/-- `levyTypeDomain ν` is closed under pointwise addition. -/
theorem levyTypeDomain_add
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ levyTypeDomain ν) (hg : g ∈ levyTypeDomain ν) :
    f + g ∈ levyTypeDomain ν := by
  refine ⟨hf.1.add hg.1, fun x ↦ ?_⟩
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (f + g) (x + u) - (f + g) x) =
      (fun u ↦ f (x + u) - f x) + (fun u ↦ g (x + u) - g x) := by
    ext u; simp only [Pi.add_apply]; ring
  rw [heq]
  exact (hf.2 x).add (hg.2 x)

/-- `levyTypeDomain ν` is closed under scalar multiplication. -/
theorem levyTypeDomain_smul
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ levyTypeDomain ν) :
    c • f ∈ levyTypeDomain ν := by
  refine ⟨hf.1.const_smul c, fun x ↦ ?_⟩
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (c • f) (x + u) - (c • f) x) =
      c • (fun u ↦ f (x + u) - f x) := by
    ext u; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact (hf.2 x).smul c

/-- `levyTypeOp` annihilates constant functions. -/
theorem levyTypeOp_const (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeOp ℓ ν (fun _ ↦ c) x = 0 := by
  simp [eucGrad_const]

/-- Additivity of `levyTypeOp` on `levyTypeDomain ν` when $\nu(x, \cdot)$ is a Lévy measure. -/
theorem levyTypeOp_add (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ levyTypeDomain ν) (hg : g ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) :
    levyTypeOp ℓ ν (f + g) x = levyTypeOp ℓ ν f x + levyTypeOp ℓ ν g x := by
  have hfd : DifferentiableAt ℝ f x := (hf.1.differentiable (by norm_num)) x
  have hgd : DifferentiableAt ℝ g x := (hg.1.differentiable (by norm_num)) x
  have hint_f : Integrable (levyTypeIntegrand f x) (ν x) := integrable_levyTypeIntegrand hf hν
  have hint_g : Integrable (levyTypeIntegrand g x) (ν x) := integrable_levyTypeIntegrand hg hν
  have heq : ∀ u, levyTypeIntegrand (f + g) x u =
      levyTypeIntegrand f x u + levyTypeIntegrand g x u := fun u ↦ by
    simp only [levyTypeIntegrand_apply, Pi.add_apply]
    rw [eucGrad_add_apply hfd hgd, inner_add_left]
    split_ifs <;> ring
  simp_rw [levyTypeOp_apply, eucGrad_add_apply hfd hgd, inner_add_right, heq,
    integral_add hint_f hint_g]
  ring

/-- Homogeneity of `levyTypeOp` on `C^2` functions. -/
theorem levyTypeOp_smul (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeOp ℓ ν (c • f) x = c * levyTypeOp ℓ ν f x := by
  have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)) x
  have heq : ∀ u, levyTypeIntegrand (c • f) x u = c • levyTypeIntegrand f x u := fun u ↦ by
    simp only [levyTypeIntegrand_apply, Pi.smul_apply, smul_eq_mul]
    rw [eucGrad_smul_apply c hfd, real_inner_smul_left]
    split_ifs <;> ring
  simp_rw [levyTypeOp_apply, eucGrad_smul_apply c hfd, real_inner_smul_right, heq,
    integral_smul, smul_eq_mul]
  ring

end LevyTypeOperator

/-! ### 2. Semigroup Generators, Ergodicity, and Local Dobrushin Condition -/

section SemigroupErgodicity

/-- A Markov transition semigroup $(P_t)_{t \ge 0}$ has generator $(L, \mathcal{D})$ in the
Dynkin sense if for every $f \in \mathcal{D}$, $t \ge 0$, and $x$, $f$ is
$P_t(x, \cdot)$-integrable, $s \mapsto P_s(Lf)(x)$ is integrable on $[0, t]$, and
$P_t f(x) - f(x) = \int_0^t P_s Lf(x)\,\mathrm{d}s$. -/
def HasSemigroupGenerator {S : Type*} [MeasurableSpace S]
    (P : ℝ → Kernel S S) (L : (S → ℝ) → (S → ℝ)) (D : Set (S → ℝ)) : Prop :=
  IsMarkovSemigroup P ∧
    ∀ f ∈ D, ∀ t ≥ (0 : ℝ), ∀ x : S,
      Integrable f (P t x) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, Integrable (L f) (P s x)) ∧
      IntervalIntegrable (fun s ↦ ∫ y, L f y ∂(P s x)) volume 0 t ∧
      ∫ y, f y ∂(P t x) - f x = ∫ s in (0 : ℝ)..t, ∫ y, L f y ∂(P s x)

/-- Definitional unfolding of `HasSemigroupGenerator`. -/
theorem hasSemigroupGenerator_def {S : Type*} [MeasurableSpace S]
    (P : ℝ → Kernel S S) (L : (S → ℝ) → (S → ℝ)) (D : Set (S → ℝ)) :
    HasSemigroupGenerator P L D =
      (IsMarkovSemigroup P ∧
        ∀ f ∈ D, ∀ t ≥ (0 : ℝ), ∀ x : S,
          Integrable f (P t x) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t, Integrable (L f) (P s x)) ∧
          IntervalIntegrable (fun s ↦ ∫ y, L f y ∂(P s x)) volume 0 t ∧
          ∫ y, f y ∂(P t x) - f x = ∫ s in (0 : ℝ)..t, ∫ y, L f y ∂(P s x)) := rfl

/-- Characterization of `HasSemigroupGenerator`. -/
@[simp, grind =]
theorem hasSemigroupGenerator_iff {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} {L : (S → ℝ) → (S → ℝ)} {D : Set (S → ℝ)} :
    HasSemigroupGenerator P L D ↔
      IsMarkovSemigroup P ∧
        ∀ f ∈ D, ∀ t ≥ (0 : ℝ), ∀ x : S,
          Integrable f (P t x) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t, Integrable (L f) (P s x)) ∧
          IntervalIntegrable (fun s ↦ ∫ y, L f y ∂(P s x)) volume 0 t ∧
          ∫ y, f y ∂(P t x) - f x = ∫ s in (0 : ℝ)..t, ∫ y, L f y ∂(P s x) := Iff.rfl

/-- **Strong ergodicity**: a Markov semigroup $(P_t)_{t \ge 0}$ admits an invariant probability
measure $\pi$ such that $\|P_t(x, \cdot) - \pi\|_{\mathrm{TV}} \to 0$ as $t \to \infty$ for
every $x$. -/
def IsStronglyErgodic {S : Type*} [MeasurableSpace S] (P : ℝ → Kernel S S) : Prop :=
  IsMarkovSemigroup P ∧
    ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
      ∀ x : S, Tendsto (fun t : ℝ ↦ MeasureTheory.tvDist (P t x) π) atTop (𝓝 0)

/-- Definitional unfolding of `IsStronglyErgodic`. -/
theorem isStronglyErgodic_def {S : Type*} [MeasurableSpace S] (P : ℝ → Kernel S S) :
    IsStronglyErgodic P =
      (IsMarkovSemigroup P ∧
        ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
          ∀ x : S, Tendsto (fun t : ℝ ↦ MeasureTheory.tvDist (P t x) π) atTop (𝓝 0)) := rfl

/-- Characterization of `IsStronglyErgodic`. -/
@[simp, grind =]
theorem isStronglyErgodic_iff {S : Type*} [MeasurableSpace S] {P : ℝ → Kernel S S} :
    IsStronglyErgodic P ↔
      IsMarkovSemigroup P ∧
        ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
          ∀ x : S, Tendsto (fun t : ℝ ↦ MeasureTheory.tvDist (P t x) π) atTop (𝓝 0) := Iff.rfl

/-- **Non-uniform $\psi$-ergodicity**: a Markov semigroup $(P_t)_{t \ge 0}$ is $\psi$-ergodic
for a rate function $\psi \ge 0$ with $\psi(t) \to 0$ as $t \to \infty$ if there exist an
invariant probability measure $\pi$ and $C : S \to [0, \infty)$ such that
$\|P_t(x, \cdot) - \pi\|_{\mathrm{TV}} \le C(x)\psi(t)$ for all $t \ge 1$ and $x$. -/
def IsPsiErgodic {S : Type*} [MeasurableSpace S]
    (P : ℝ → Kernel S S) (ψ : ℝ → ℝ) : Prop :=
  IsMarkovSemigroup P ∧
    (∀ t ≥ (0 : ℝ), 0 ≤ ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
      ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
        ∃ C : S → ℝ, (∀ x, 0 ≤ C x) ∧
          ∀ t ≥ (1 : ℝ), ∀ x : S, MeasureTheory.tvDist (P t x) π ≤ C x * ψ t

/-- Definitional unfolding of `IsPsiErgodic`. -/
theorem isPsiErgodic_def {S : Type*} [MeasurableSpace S]
    (P : ℝ → Kernel S S) (ψ : ℝ → ℝ) :
    IsPsiErgodic P ψ =
      (IsMarkovSemigroup P ∧
        (∀ t ≥ (0 : ℝ), 0 ≤ ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
          ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
            ∃ C : S → ℝ, (∀ x, 0 ≤ C x) ∧
              ∀ t ≥ (1 : ℝ), ∀ x : S, MeasureTheory.tvDist (P t x) π ≤ C x * ψ t) := rfl

/-- Characterization of `IsPsiErgodic`. -/
@[simp, grind =]
theorem isPsiErgodic_iff {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} {ψ : ℝ → ℝ} :
    IsPsiErgodic P ψ ↔
      IsMarkovSemigroup P ∧
        (∀ t ≥ (0 : ℝ), 0 ≤ ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
          ∃ π : Measure S, IsProbabilityMeasure π ∧ (∀ t ≥ (0 : ℝ), (P t).Invariant π) ∧
            ∃ C : S → ℝ, (∀ x, 0 ≤ C x) ∧
              ∀ t ≥ (1 : ℝ), ∀ x : S, MeasureTheory.tvDist (P t x) π ≤ C x * ψ t := Iff.rfl

/-- Any $\psi$-ergodic Markov semigroup is strongly ergodic. -/
theorem IsPsiErgodic.isStronglyErgodic {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} {ψ : ℝ → ℝ} (h : IsPsiErgodic P ψ) :
    IsStronglyErgodic P := by
  obtain ⟨hP, _, hψ_tend, π, hπ_prob, hπ_inv, C, _, hbound⟩ := h
  refine ⟨hP, π, hπ_prob, hπ_inv, fun x ↦ ?_⟩
  have hmul : Tendsto (fun t : ℝ ↦ C x * ψ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hψ_tend.const_mul (C x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Eventually.of_forall fun _ ↦ tvDist_nonneg)
    ((eventually_ge_atTop 1).mono fun t ht ↦ hbound t ht x)

/-- Monotonicity of total-variation distance to an invariant probability measure along a Markov
semigroup. -/
theorem tvDist_semigroup_antitone {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : ∀ t ≥ (0 : ℝ), (P t).Invariant π)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : S) :
    MeasureTheory.tvDist (P t x) π ≤ MeasureTheory.tvDist (P s x) π := by
  have hr : 0 ≤ t - s := sub_nonneg.mpr hst
  have : IsMarkovKernel (P s) := hP.isMarkovKernel hs
  have : IsMarkovKernel (P (t - s)) := hP.isMarkovKernel hr
  have hPt : P t x = (P (t - s)) ∘ₘ (P s x) := by
    have hadd : s + (t - s) = t := add_sub_cancel s t
    conv_lhs => rw [← hadd, hP.comp_apply hs hr x]
  have hinv : (P (t - s)) ∘ₘ π = π := (hπ (t - s) hr).def
  have huniv : (P s x) Set.univ = π Set.univ := by rw [measure_univ, measure_univ]
  conv_lhs => rw [hPt, ← hinv]
  exact tvDist_comp_le (P (t - s)) huniv

/-- Uniqueness of the invariant probability measure for a strongly ergodic Markov semigroup. -/
theorem IsStronglyErgodic.unique_invariant {S : Type*} [MeasurableSpace S]
    {P : ℝ → Kernel S S} (h : IsStronglyErgodic P)
    {π₁ π₂ : Measure S} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h1 : ∀ t ≥ (0 : ℝ), (P t).Invariant π₁)
    (h2 : ∀ t ≥ (0 : ℝ), (P t).Invariant π₂) :
    π₁ = π₂ := by
  obtain ⟨hP, π, hπ_prob, _, hconv⟩ := h
  suffices huniq : ∀ π' : Measure S, IsProbabilityMeasure π' →
      (∀ t ≥ (0 : ℝ), (P t).Invariant π') → π' = π from
    (huniq π₁ ‹_› h1).trans (huniq π₂ ‹_› h2).symm
  intro π' hπ'_prob hπ'_inv
  ext B hB
  have hreal_eq : ∀ t : ℕ, π'.real B = ∫ x, (P (t : ℝ) x).real B ∂π' := fun t ↦ by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : IsMarkovKernel (P (t : ℝ)) := hP.isMarkovKernel ht0
    have hmeas_enn : Measurable fun x ↦ P (t : ℝ) x B := (P (t : ℝ)).measurable_coe hB
    have hinv_apply : ((P (t : ℝ)) ∘ₘ π') B = π' B := by rw [(hπ'_inv t ht0).def]
    have hlint : π' B = ∫⁻ x, P (t : ℝ) x B ∂π' := by
      rw [← hinv_apply, Measure.bind_apply hB (P (t : ℝ)).aemeasurable]
    have hfin_ae : ∀ᵐ x ∂π', P (t : ℝ) x B < ⊤ :=
      ae_of_all _ fun x ↦ measure_lt_top _ _
    rw [Measure.real, hlint, ← integral_toReal hmeas_enn.aemeasurable hfin_ae]
    rfl
  have hdiff_le : ∀ (μ ν : Measure S), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      |μ.real B - ν.real B| ≤ MeasureTheory.tvDist μ ν := fun μ ν _ _ ↦ by
    have htv := tvDist_restrict_add_compl (μ := μ) (ν := ν) hB
    have h1_le : |(μ.restrict B).real Set.univ - (ν.restrict B).real Set.univ| ≤
        MeasureTheory.tvDist (μ.restrict B) (ν.restrict B) := by
      have htri1 : (μ.restrict B).real Set.univ ≤
          MeasureTheory.tvDist (μ.restrict B) (ν.restrict B) + (ν.restrict B).real Set.univ := by
        simpa only [tvDist_zero_right] using tvDist_triangle (μ.restrict B) (ν.restrict B) 0
      have htri2 : (ν.restrict B).real Set.univ ≤
          MeasureTheory.tvDist (μ.restrict B) (ν.restrict B) + (μ.restrict B).real Set.univ := by
        simpa only [tvDist_zero_right, tvDist_comm (ν.restrict B) (μ.restrict B)] using
          tvDist_triangle (ν.restrict B) (μ.restrict B) 0
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1_le
    exact h1_le.trans (htv ▸ le_add_of_nonneg_right tvDist_nonneg)
  have htend_int : Tendsto (fun t : ℕ ↦ ∫ x, (P (t : ℝ) x).real B ∂π')
      atTop (𝓝 (∫ _, π.real B ∂π')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun t ↦ ((P (t : ℝ)).measurable_coe hB).ennreal_toReal.aestronglyMeasurable)
      (integrable_const 1)
      (fun t ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · have : IsMarkovKernel (P (t : ℝ)) := hP.isMarkovKernel (Nat.cast_nonneg t)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · have htend_tv : Tendsto (fun t : ℕ ↦ MeasureTheory.tvDist (P (t : ℝ) x) π) atTop (𝓝 0) :=
        (hconv x).comp tendsto_natCast_atTop_atTop
      have hbound : ∀ t : ℕ, |(P (t : ℝ) x).real B - π.real B| ≤
          MeasureTheory.tvDist (P (t : ℝ) x) π := fun t ↦ by
        have : IsMarkovKernel (P (t : ℝ)) := hP.isMarkovKernel (Nat.cast_nonneg t)
        exact hdiff_le (P (t : ℝ) x) π inferInstance hπ_prob
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hbound t) htend_tv)
  have hconst : Tendsto (fun _ : ℕ ↦ π'.real B) atTop (𝓝 (π.real B)) := by
    have heq_fn : (fun _ : ℕ ↦ π'.real B) = fun t : ℕ ↦ ∫ x, (P (t : ℝ) x).real B ∂π' :=
      funext hreal_eq
    rw [heq_fn]
    simpa [integral_const, smul_eq_mul, Measure.real, measure_univ] using htend_int
  have hreal_eq_π : π'.real B = π.real B := tendsto_const_nhds_iff.mp hconst
  have h1_lt : π' B ≠ ⊤ := measure_ne_top π' B
  have h2_lt : π B ≠ ⊤ := measure_ne_top π B
  exact (ENNReal.toReal_eq_toReal_iff' h1_lt h2_lt).mp hreal_eq_π

/-- **Local Dobrushin condition**: a transition kernel $\kappa$ satisfies the local Dobrushin
condition on a set $B$ if
$\sup_{x, y \in B} \|\kappa(x, \cdot) - \kappa(y, \cdot)\|_{\mathrm{TV}} < 2$. -/
def IsLocalDobrushin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (B : Set X) : Prop :=
  ∃ δ < (2 : ℝ), ∀ x ∈ B, ∀ y ∈ B, MeasureTheory.tvDist (κ x) (κ y) ≤ δ

/-- Definitional unfolding of `IsLocalDobrushin`. -/
theorem isLocalDobrushin_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (B : Set X) :
    IsLocalDobrushin κ B =
      (∃ δ < (2 : ℝ), ∀ x ∈ B, ∀ y ∈ B, MeasureTheory.tvDist (κ x) (κ y) ≤ δ) := rfl

/-- Characterization of `IsLocalDobrushin`. -/
@[simp, grind =]
theorem isLocalDobrushin_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Kernel X Y} {B : Set X} :
    IsLocalDobrushin κ B ↔
      ∃ δ < (2 : ℝ), ∀ x ∈ B, ∀ y ∈ B, MeasureTheory.tvDist (κ x) (κ y) ≤ δ := Iff.rfl

/-- On the whole state space `Set.univ`, a Markov kernel $\kappa$ satisfies `IsLocalDobrushin`
if and only if its Dobrushin contraction coefficient satisfies `dobrushinCoeff κ < 1`. -/
theorem isLocalDobrushin_univ_iff_dobrushinCoeff_lt_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsLocalDobrushin κ Set.univ ↔ dobrushinCoeff κ < 1 := by
  by_cases hX : IsEmpty X
  · rw [dobrushinCoeff_of_isEmpty κ]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ ⟨0, zero_lt_two, fun x ↦ IsEmpty.elim hX x⟩⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
    have : Nonempty (X × X) := ⟨(x₀, x₀)⟩
    have hbdd : BddAbove (Set.range fun p : X × X ↦ MeasureTheory.tvDist (κ p.1) (κ p.2)) := by
      refine ⟨2, fun r ⟨p, hp⟩ ↦ hp ▸ ?_⟩
      have hle := tvDist_le_add (μ := κ p.1) (ν := κ p.2)
      simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hle
      linarith
    refine ⟨fun ⟨δ, hδ, hle⟩ ↦ ?_, fun hdob ↦ ?_⟩
    · have hsup : (⨆ p : X × X, MeasureTheory.tvDist (κ p.1) (κ p.2)) ≤ δ :=
        ciSup_le fun p ↦ hle p.1 trivial p.2 trivial
      rw [← two_mul_dobrushinCoeff κ] at hsup
      linarith
    · refine ⟨2 * dobrushinCoeff κ, by linarith, fun x _ y _ ↦ ?_⟩
      rw [two_mul_dobrushinCoeff κ]
      exact le_ciSup hbdd (x, y)

/-- Monotonicity of `IsLocalDobrushin` under shrinking the subset $B$. -/
theorem IsLocalDobrushin.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Kernel X Y} {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (h : IsLocalDobrushin κ B₂) :
    IsLocalDobrushin κ B₁ :=
  let ⟨δ, hδ, hle⟩ := h
  ⟨δ, hδ, fun x hx y hy ↦ hle x (hsub hx) y (hsub hy)⟩

/-- Small-set Doeblin minorization with strictly positive minorization constant $\varepsilon > 0$
implies the local Dobrushin condition on $B$. -/
theorem IsLocalDobrushin.of_isSmallSetDoeblinMinorized {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {κ : Kernel X Y} [IsMarkovKernel κ]
    {B : Set X} {ε : ℝ} {ν : Measure Y} (h : IsSmallSetDoeblinMinorized κ B ε ν) (hε : 0 < ε) :
    IsLocalDobrushin κ B :=
  ⟨2 * (1 - ε), by linarith, fun _ hx _ hy ↦ h.tvDist_le hx hy⟩

end SemigroupErgodicity

/-! ### 3. Lyapunov Rate Functions and Drift Conditions -/

section LyapunovConditions

/-- **Lyapunov rate function**: a function $f : \mathbb{R} \to \mathbb{R}$ that is strictly
positive on $[1, \infty)$ and admits a non-negative, increasing, concave extension $g$ to
$[0, \infty)$. -/
def IsLyapunovRateFun (f : ℝ → ℝ) : Prop :=
  (∀ u ≥ 1, 0 < f u) ∧
    ∃ g : ℝ → ℝ, (∀ u ≥ 1, g u = f u) ∧ (∀ u ≥ 0, 0 ≤ g u) ∧
      MonotoneOn g (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) g

/-- Definitional unfolding of `IsLyapunovRateFun`. -/
theorem isLyapunovRateFun_def (f : ℝ → ℝ) :
    IsLyapunovRateFun f =
      ((∀ u ≥ 1, 0 < f u) ∧
        ∃ g : ℝ → ℝ, (∀ u ≥ 1, g u = f u) ∧ (∀ u ≥ 0, 0 ≤ g u) ∧
          MonotoneOn g (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) g) := rfl

/-- Characterization of `IsLyapunovRateFun`. -/
@[simp, grind =]
theorem isLyapunovRateFun_iff {f : ℝ → ℝ} :
    IsLyapunovRateFun f ↔
      (∀ u ≥ 1, 0 < f u) ∧
        ∃ g : ℝ → ℝ, (∀ u ≥ 1, g u = f u) ∧ (∀ u ≥ 0, 0 ≤ g u) ∧
          MonotoneOn g (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) g := Iff.rfl

/-- Strict positivity of a Lyapunov rate function on $[1, \infty)$. -/
theorem IsLyapunovRateFun.pos {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {u : ℝ} (hu : 1 ≤ u) : 0 < f u :=
  hf.1 u hu

/-- Monotonicity of a Lyapunov rate function on $[1, \infty)$. -/
theorem IsLyapunovRateFun.monotoneOn {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    MonotoneOn f (Set.Ici 1) := by
  obtain ⟨_, g, hg_eq, _, hg_mono, _⟩ := hf
  intro x hx y hy hxy
  rw [← hg_eq x hx, ← hg_eq y hy]
  exact hg_mono (le_trans zero_le_one hx) (le_trans zero_le_one hy) hxy

/-- Continuity of a Lyapunov rate function on $[1, \infty)$, deduced from concavity of its
non-negative extension on the open interval $(0, \infty) = \mathrm{int}([0, \infty))$. -/
theorem IsLyapunovRateFun.continuousOn {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    ContinuousOn f (Set.Ici 1) := by
  obtain ⟨_, g, hg_eq, _, _, hg_conc⟩ := hf
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    simpa only [interior_Ici] using hg_conc.continuousOn_interior
  exact (hg_cont.mono (Ici_subset_Ioi.mpr zero_lt_one)).congr
    fun u hu ↦ (hg_eq u hu).symm

/-- Sublinear growth bound $f(w) \le f(1) w$ for every $w \ge 1$ and every Lyapunov rate
function $f$. -/
theorem IsLyapunovRateFun.le_mul_self {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {w : ℝ} (hw : 1 ≤ w) : f w ≤ f 1 * w := by
  obtain ⟨_, g, hg_eq, hg0, _, hg_conc⟩ := hf
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have ha : 0 ≤ 1 - w⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hw)
  have hb : 0 ≤ w⁻¹ := inv_nonneg.mpr hw0.le
  have hab : (1 - w⁻¹) + w⁻¹ = 1 := sub_add_cancel 1 w⁻¹
  have hcomb : (1 - w⁻¹) • (0 : ℝ) + w⁻¹ • w = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact inv_mul_cancel₀ hw0.ne'
  have hconc := hg_conc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_trans zero_le_one hw) ha hb hab
  rw [hcomb, hg_eq 1 le_rfl, hg_eq w hw] at hconc
  have h1 : w⁻¹ * f w ≤ f 1 := by
    have h0 : 0 ≤ (1 - w⁻¹) * g 0 := mul_nonneg ha (hg0 0 le_rfl)
    simp only [smul_eq_mul] at hconc
    linarith
  calc
    f w = w * (w⁻¹ * f w) := by rw [← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
    _ ≤ w * f 1 := mul_le_mul_of_nonneg_left h1 hw0.le
    _ = f 1 * w := mul_comm w (f 1)

/-- Power-type functions $u \mapsto K u^\theta$ with $K > 0$ and $\theta \in (0, 1]$ are
Lyapunov rate functions. -/
theorem isLyapunovRateFun_const_mul_rpow {K θ : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsLyapunovRateFun (fun u : ℝ ↦ K * u ^ θ) := by
  refine ⟨fun u hu ↦ mul_pos hK (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu) θ),
    fun u : ℝ ↦ K * u ^ θ, fun _ _ ↦ rfl,
    fun u hu ↦ mul_nonneg hK.le (Real.rpow_nonneg hu θ), ?_, ?_⟩
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hθ.1.le) hK.le
  · simpa only [smul_eq_mul] using (Real.concaveOn_rpow hθ.1.le hθ.2).smul hK.le

/-- **Continuous-time generator Lyapunov condition**: for an operator $L$ on $\mathbb{R}^d$,
norm-like measurable function $V \ge 1$ bounded on a compact set $K$ with $K^c$ nonempty,
Lyapunov rate function $f$, and constant $C > 0$, we have $LV(x) \le -f(V(x)) + C$ for all
$x \in \mathbb{R}^d$ and $f\bigl(1 + \inf_{x \notin K} V(x)\bigr) > 2C$. -/
def IsGeneratorLyapunov {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  Measurable V ∧ (∀ x, 1 ≤ V x) ∧
  Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
  IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
  IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, L V x ≤ - f (V x) + C) ∧
  2 * C < f (1 + sInf (V '' Kᶜ))

/-- Definitional unfolding of `IsGeneratorLyapunov`. -/
theorem isGeneratorLyapunov_def {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    IsGeneratorLyapunov L V f K C =
      (Measurable V ∧ (∀ x, 1 ≤ V x) ∧
      Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
      IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
      IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, L V x ≤ - f (V x) + C) ∧
      2 * C < f (1 + sInf (V '' Kᶜ))) := rfl

/-- Characterization of `IsGeneratorLyapunov`. -/
@[simp, grind =]
theorem isGeneratorLyapunov_iff {d : ℕ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    IsGeneratorLyapunov L V f K C ↔
      Measurable V ∧ (∀ x, 1 ≤ V x) ∧
      Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
      IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
      IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, L V x ≤ - f (V x) + C) ∧
      2 * C < f (1 + sInf (V '' Kᶜ)) := Iff.rfl

/-- Lower bound $1 \le \inf_{x \notin K} V(x)$ under `IsGeneratorLyapunov`. -/
theorem IsGeneratorLyapunov.one_le_sInf {d : ℕ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (h : IsGeneratorLyapunov L V f K C) :
    1 ≤ sInf (V '' Kᶜ) := by
  obtain ⟨_, hV1, _, _, hKc, _⟩ := h
  exact le_csInf (hKc.image V) fun y ⟨x, _, hxy⟩ ↦ hxy ▸ hV1 x

/-- **Discrete-time skeleton Lyapunov condition**: for a Markov kernel $\kappa$ on
$\mathbb{R}^d$, norm-like measurable function $V \ge 1$ bounded on a compact set $K$ with $K^c$
nonempty, Lyapunov rate function $f$, and constant $C > 0$, $V$ is $\kappa(x, \cdot)$-integrable
and satisfies $\int V(y)\,\kappa(x, \mathrm{d}y) - V(x) \le -f(V(x)) + C$ for all $x$, with
$f\bigl(1 + \inf_{x \notin K} V(x)\bigr) > 2C$. -/
def IsSkeletonLyapunov {d : ℕ}
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  IsMarkovKernel κ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
  Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
  IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
  IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, Integrable V (κ x)) ∧
  (∀ x, ∫ y, V y ∂(κ x) - V x ≤ - f (V x) + C) ∧
  2 * C < f (1 + sInf (V '' Kᶜ))

/-- Definitional unfolding of `IsSkeletonLyapunov`. -/
theorem isSkeletonLyapunov_def {d : ℕ}
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    IsSkeletonLyapunov κ V f K C =
      (IsMarkovKernel κ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
      Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
      IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
      IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, Integrable V (κ x)) ∧
      (∀ x, ∫ y, V y ∂(κ x) - V x ≤ - f (V x) + C) ∧
      2 * C < f (1 + sInf (V '' Kᶜ))) := rfl

/-- Characterization of `IsSkeletonLyapunov`. -/
@[simp, grind =]
theorem isSkeletonLyapunov_iff {d : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    IsSkeletonLyapunov κ V f K C ↔
      IsMarkovKernel κ ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧
      Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop ∧
      IsCompact K ∧ (Kᶜ).Nonempty ∧ BddAbove (V '' K) ∧
      IsLyapunovRateFun f ∧ 0 < C ∧ (∀ x, Integrable V (κ x)) ∧
      (∀ x, ∫ y, V y ∂(κ x) - V x ≤ - f (V x) + C) ∧
      2 * C < f (1 + sInf (V '' Kᶜ)) := Iff.rfl

/-- Lower bound $1 \le \inf_{x \notin K} V(x)$ under `IsSkeletonLyapunov`. -/
theorem IsSkeletonLyapunov.one_le_sInf {d : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (h : IsSkeletonLyapunov κ V f K C) :
    1 ≤ sInf (V '' Kᶜ) := by
  obtain ⟨_, _, hV1, _, _, hKc, _⟩ := h
  exact le_csInf (hKc.image V) fun y ⟨x, _, hxy⟩ ↦ hxy ▸ hV1 x

/-- Non-vacuity benchmark: the Ornstein–Uhlenbeck linear-drift operator
$Lf(x) = \langle -x, \nabla f(x)\rangle$ on $\mathbb{R}^1$ with quadratic Lyapunov function
$V(x) = 1 + \|x\|^2$, linear rate $f(u) = u$, compact ball $K = \overline{B}(0, 2)$, and
$C = 2$ satisfies `IsGeneratorLyapunov`. -/
theorem exists_isGeneratorLyapunov :
    ∃ (L : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ))
      (V : EuclideanSpace ℝ (Fin 1) → ℝ) (f : ℝ → ℝ)
      (K : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      IsGeneratorLyapunov L V f K C := by
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  let f : ℝ → ℝ := fun u ↦ u
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  have hx₀_norm : ‖x₀‖ = 3 := by simp [x₀, EuclideanSpace.norm_eq]
  have hx₀_mem : x₀ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)ᶜ := by
    simp [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    norm_num
  have hf_id : IsLyapunovRateFun f := by
    simpa only [f, one_mul, Real.rpow_one] using
      isLyapunovRateFun_const_mul_rpow zero_lt_one ⟨zero_lt_one, le_rfl⟩
  refine ⟨levyTypeOp (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) (fun _ ↦ 0),
    V, f, Metric.closedBall 0 2, 2,
    (continuous_const.add (continuous_norm.pow 2)).measurable,
    fun x ↦ by linarith [sq_nonneg ‖x‖],
    Filter.tendsto_atTop_add_const_left (cobounded (EuclideanSpace ℝ (Fin 1))) 1
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop),
    isCompact_closedBall 0 2, ⟨x₀, hx₀_mem⟩, ?_, hf_id, zero_lt_two, ?_, ?_⟩
  · refine ⟨5, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    nlinarith [norm_nonneg x]
  · intro x
    have hgrad : eucGrad V x = (2 : ℝ) • x := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_eucGrad, fderiv_const_add, fderiv_norm_sq_apply]
      simp [inner_smul_left]
    rw [levyTypeOp_apply, hgrad]
    simp only [integral_zero_measure, add_zero, f]
    rw [inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  · have hle : 5 ≤ sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)ᶜ) := by
      refine le_csInf ⟨V x₀, x₀, hx₀_mem, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hgt : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      nlinarith
    change 2 * (2 : ℝ) < 1 + sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)ᶜ)
    linarith

end LyapunovConditions

/-! ### 4. Rate Integral $F$, Generalized Inverse $F^{-1}$, and Ergodic Rate $\psi$ -/

section ErgodicRateFunctions

/-- Rate integral $F(t) = \int_1^t \frac{\mathrm{d}w}{f(w)}$ associated with a Lyapunov rate
function $f$. -/
def rateIntegralF (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w in (1 : ℝ)..t, (f w)⁻¹

/-- Definitional unfolding of `rateIntegralF`. -/
theorem rateIntegralF_def (f : ℝ → ℝ) :
    rateIntegralF f = fun t ↦ ∫ w in (1 : ℝ)..t, (f w)⁻¹ := rfl

/-- Pointwise evaluation of `rateIntegralF`. -/
@[simp, grind =]
theorem rateIntegralF_apply (f : ℝ → ℝ) (t : ℝ) :
    rateIntegralF f t = ∫ w in (1 : ℝ)..t, (f w)⁻¹ := rfl

/-- Generalized right-continuous inverse $F^{-1}(s) = \inf\{t \ge 1 \mid s \le F(t)\}$ of
`rateIntegralF f`. -/
def rateIntegralInv (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t}

/-- Definitional unfolding of `rateIntegralInv`. -/
theorem rateIntegralInv_def (f : ℝ → ℝ) :
    rateIntegralInv f = fun s ↦ sInf {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t} := rfl

/-- Pointwise evaluation of `rateIntegralInv`. -/
@[simp, grind =]
theorem rateIntegralInv_apply (f : ℝ → ℝ) (s : ℝ) :
    rateIntegralInv f s = sInf {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t} := rfl

/-- Ergodic convergence rate function
$\psi(t) = \bigl(f(F^{-1}(\gamma t))\bigr)^{-\delta}$. -/
def ergodicRatePsi (f : ℝ → ℝ) (γ δ t : ℝ) : ℝ :=
  (f (rateIntegralInv f (γ * t))) ^ (-δ)

/-- Definitional unfolding of `ergodicRatePsi`. -/
theorem ergodicRatePsi_def (f : ℝ → ℝ) (γ δ : ℝ) :
    ergodicRatePsi f γ δ = fun t ↦ (f (rateIntegralInv f (γ * t))) ^ (-δ) := rfl

/-- Pointwise evaluation of `ergodicRatePsi`. -/
@[simp, grind =]
theorem ergodicRatePsi_apply (f : ℝ → ℝ) (γ δ t : ℝ) :
    ergodicRatePsi f γ δ t = (f (rateIntegralInv f (γ * t))) ^ (-δ) := rfl

private lemma continuousOn_inv_rate {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    ContinuousOn (fun w ↦ (f w)⁻¹) (Set.Ici 1) :=
  hf.continuousOn.inv₀ fun _ hw ↦ (hf.pos hw).ne'

private lemma intervalIntegrable_inv_rate {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun w ↦ (f w)⁻¹) volume a b :=
  ((continuousOn_inv_rate hf).mono
    (fun (_ : ℝ) (hx : _ ∈ Set.uIcc a b) ↦ le_trans (le_min ha hb) hx.1)).intervalIntegrable

/-- Vanishing of the rate integral at $t = 1$: $F(1) = 0$. -/
theorem rateIntegralF_one (f : ℝ → ℝ) : rateIntegralF f 1 = 0 := by
  simp [rateIntegralF]

/-- Continuity of $t \mapsto F(t) = \int_1^t \frac{\mathrm{d}w}{f(w)}$ on $[1, \infty)$. -/
theorem continuousOn_rateIntegralF {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    ContinuousOn (rateIntegralF f) (Set.Ici 1) := by
  intro t ht
  have ht1 : 1 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntegrableOn (fun w ↦ (f w)⁻¹) (Set.uIcc 1 (t + 1)) volume := by
    rw [Set.uIcc_of_le ht1]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mp
      (intervalIntegrable_inv_rate hf le_rfl ht1)
  have hIcc : ContinuousOn (rateIntegralF f) (Set.Icc 1 (t + 1)) := by
    rw [← Set.uIcc_of_le ht1]
    exact intervalIntegral.continuousOn_primitive_interval hint
  have hnhds : Set.Icc 1 (t + 1) ∈ 𝓝[Set.Ici 1] t := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici 1) (isOpen_Iio.mem_nhds (lt_add_one t))) ?_
    rintro y ⟨hy1, hy2⟩
    exact ⟨hy1, hy2.le⟩
  exact (hIcc t ⟨mem_Ici.mp ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin
    hnhds

/-- Strict monotonicity of $t \mapsto F(t) = \int_1^t \frac{\mathrm{d}w}{f(w)}$ on $[1, \infty)$. -/
theorem strictMonoOn_rateIntegralF {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    StrictMonoOn (rateIntegralF f) (Set.Ici 1) := by
  intro a ha b hb hab
  change rateIntegralF f a < rateIntegralF f b
  simp only [rateIntegralF_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_rate hf le_rfl ha) (intervalIntegrable_inv_rate hf ha hb)]
  refine lt_add_of_pos_right _ ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_inv_rate hf ha hb)
    (fun _ hw ↦ inv_pos.mpr (hf.pos (le_trans ha hw.1.le))) hab

/-- Non-negativity of $F(t)$ for $t \ge 1$. -/
theorem rateIntegralF_nonneg {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ rateIntegralF f t := by
  simpa only [rateIntegralF_one] using (strictMonoOn_rateIntegralF hf).monotoneOn le_rfl ht ht

/-- Divergence $F(t) \to +\infty$ as $t \to +\infty$ for any Lyapunov rate function $f$. -/
theorem tendsto_rateIntegralF_atTop {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    Tendsto (rateIntegralF f) atTop atTop := by
  have hf1 : 0 < f 1 := hf.pos le_rfl
  have hlower : Tendsto (fun t : ℝ ↦ (f 1)⁻¹ * Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (inv_pos.mpr hf1)
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hint1 : IntervalIntegrable (fun w : ℝ ↦ (f 1)⁻¹ * w⁻¹) volume 1 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    exact continuousOn_const.mul
      (continuousOn_id.inv₀ fun _ hw ↦ (lt_of_lt_of_le zero_lt_one hw.1).ne')
  have hint2 : IntervalIntegrable (fun w ↦ (f w)⁻¹) volume 1 t :=
    intervalIntegrable_inv_rate hf le_rfl ht
  have hmono : ∫ w in (1 : ℝ)..t, (f 1)⁻¹ * w⁻¹ ≤ ∫ w in (1 : ℝ)..t, (f w)⁻¹ := by
    refine intervalIntegral.integral_mono_on ht hint1 hint2 fun w hw ↦ ?_
    rw [← mul_inv]
    exact inv_anti₀ (hf.pos hw.1) (hf.le_mul_self hw.1)
  have hlog : ∫ w in (1 : ℝ)..t, (f 1)⁻¹ * w⁻¹ = (f 1)⁻¹ * Real.log t := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht)]
    simp
  simpa only [rateIntegralF_apply, hlog] using hmono

/-- Lower bound $1 \le F^{-1}(s)$ for all $s \in \mathbb{R}$. -/
theorem one_le_rateIntegralInv {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) (s : ℝ) :
    1 ≤ rateIntegralInv f s := by
  obtain ⟨T, hT⟩ := (tendsto_atTop.mp (tendsto_rateIntegralF_atTop hf) s).exists_forall_of_atTop
  have hne : {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t}.Nonempty :=
    ⟨max 1 T, le_max_left 1 T, hT (max 1 T) (le_max_right 1 T)⟩
  exact le_csInf hne fun _ ht ↦ ht.1

/-- Monotonicity of the generalized inverse $F^{-1} : \mathbb{R} \to [1, \infty)$. -/
theorem rateIntegralInv_monotone {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    Monotone (rateIntegralInv f) := by
  intro s₁ s₂ hs
  obtain ⟨T, hT⟩ := (tendsto_atTop.mp (tendsto_rateIntegralF_atTop hf) s₂).exists_forall_of_atTop
  have hne : {t : ℝ | 1 ≤ t ∧ s₂ ≤ rateIntegralF f t}.Nonempty :=
    ⟨max 1 T, le_max_left 1 T, hT (max 1 T) (le_max_right 1 T)⟩
  exact csInf_le_csInf ⟨1, fun _ ht ↦ ht.1⟩ hne fun t ⟨ht1, hFt⟩ ↦ ⟨ht1, le_trans hs hFt⟩

/-- Right-inverse property $F(F^{-1}(s)) = s$ for all $s \ge 0$. -/
theorem rateIntegralF_rateIntegralInv {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {s : ℝ} (hs : 0 ≤ s) :
    rateIntegralF f (rateIntegralInv f s) = s := by
  obtain ⟨T, hT⟩ := (tendsto_atTop.mp (tendsto_rateIntegralF_atTop hf) s).exists_forall_of_atTop
  let t₁ : ℝ := max 1 T
  have ht₁ : 1 ≤ t₁ := le_max_left 1 T
  have hFt₁ : s ≤ rateIntegralF f t₁ := hT t₁ (le_max_right 1 T)
  have hF1 : rateIntegralF f 1 = 0 := by simp [rateIntegralF]
  have hivt : s ∈ rateIntegralF f '' Set.Icc 1 t₁ :=
    intermediate_value_Icc ht₁ ((continuousOn_rateIntegralF hf).mono Icc_subset_Ici_self)
      ⟨hF1 ▸ hs, hFt₁⟩
  obtain ⟨tstar, ⟨htstar1, _⟩, hFtstar⟩ := hivt
  have hne : {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t}.Nonempty := ⟨t₁, ht₁, hFt₁⟩
  have hbdd : BddBelow {t : ℝ | 1 ≤ t ∧ s ≤ rateIntegralF f t} := ⟨1, fun _ ht ↦ ht.1⟩
  have hle : rateIntegralInv f s ≤ tstar := csInf_le hbdd ⟨htstar1, hFtstar.ge⟩
  have hge : tstar ≤ rateIntegralInv f s := by
    refine le_csInf hne fun t ⟨ht1, hFt⟩ ↦ ?_
    by_contra hlt
    have hlt' : t < tstar := not_le.mp hlt
    have hstrict := strictMonoOn_rateIntegralF hf ht1 htstar1 hlt'
    linarith
  rw [le_antisymm hle hge, hFtstar]

/-- Characterization of `rateIntegralInv f s` by solving `rateIntegralF f t = s` on
$[1, \infty)$. -/
theorem rateIntegralInv_eq_of_eq {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {s t : ℝ} (ht : 1 ≤ t) (hFt : rateIntegralF f t = s) :
    rateIntegralInv f s = t := by
  have hs : 0 ≤ s := hFt ▸ rateIntegralF_nonneg hf ht
  have heq : rateIntegralF f (rateIntegralInv f s) = rateIntegralF f t :=
    (rateIntegralF_rateIntegralInv hf hs).trans hFt.symm
  exact (strictMonoOn_rateIntegralF hf).injOn (one_le_rateIntegralInv hf s) ht heq

/-- Left-inverse property $F^{-1}(F(t)) = t$ for all $t \ge 1$. -/
theorem rateIntegralInv_rateIntegralF {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {t : ℝ} (ht : 1 ≤ t) :
    rateIntegralInv f (rateIntegralF f t) = t :=
  rateIntegralInv_eq_of_eq hf ht rfl

/-- Divergence $F^{-1}(s) \to +\infty$ as $s \to +\infty$. -/
theorem tendsto_rateIntegralInv_atTop {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) :
    Tendsto (rateIntegralInv f) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let t₁ : ℝ := max 1 M
  have ht₁ : 1 ≤ t₁ := le_max_left 1 M
  refine eventually_atTop.mpr ⟨max 0 (rateIntegralF f t₁), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := le_trans (le_max_left 0 _) hs
  have hFs : rateIntegralF f t₁ ≤ rateIntegralF f (rateIntegralInv f s) := by
    rw [rateIntegralF_rateIntegralInv hf hs0]
    exact le_trans (le_max_right 0 _) hs
  have hle : t₁ ≤ rateIntegralInv f s := by
    by_contra hlt
    have hlt' : rateIntegralInv f s < t₁ := not_le.mp hlt
    have hstrict := strictMonoOn_rateIntegralF hf (one_le_rateIntegralInv hf s) ht₁ hlt'
    linarith
  exact le_trans (le_max_right 1 M) hle

/-- Non-negativity of the ergodic rate function $\psi(t) \ge 0$ for all $t \in \mathbb{R}$. -/
theorem ergodicRatePsi_nonneg {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) (γ δ t : ℝ) :
    0 ≤ ergodicRatePsi f γ δ t :=
  Real.rpow_nonneg (hf.pos (one_le_rateIntegralInv hf (γ * t))).le (-δ)

/-- Antitonicity of $t \mapsto \psi(t)$ on $[0, \infty)$ when $\gamma \ge 0$ and $\delta \ge 0$. -/
theorem ergodicRatePsi_antitoneOn {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    AntitoneOn (ergodicRatePsi f γ δ) (Set.Ici 0) := by
  intro t₁ _ t₂ _ ht
  simp only [ergodicRatePsi_apply]
  have hinv : rateIntegralInv f (γ * t₁) ≤ rateIntegralInv f (γ * t₂) :=
    rateIntegralInv_monotone hf (mul_le_mul_of_nonneg_left ht hγ)
  have hf_le : f (rateIntegralInv f (γ * t₁)) ≤ f (rateIntegralInv f (γ * t₂)) :=
    hf.monotoneOn (one_le_rateIntegralInv hf (γ * t₁)) (one_le_rateIntegralInv hf (γ * t₂)) hinv
  have hpos1 : 0 < f (rateIntegralInv f (γ * t₁)) := hf.pos (one_le_rateIntegralInv hf (γ * t₁))
  have hpos2 : 0 < f (rateIntegralInv f (γ * t₂)) := hf.pos (one_le_rateIntegralInv hf (γ * t₂))
  rw [Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 δ) (Real.rpow_le_rpow hpos1.le hf_le hδ)

/-- Convergence $\psi(t) \to 0$ as $t \to +\infty$ whenever $\gamma > 0$, $\delta > 0$, and
$f(u) \to +\infty$ as $u \to +\infty$. -/
theorem tendsto_ergodicRatePsi_zero {f : ℝ → ℝ} (hf : IsLyapunovRateFun f)
    (hf_top : Tendsto f atTop atTop) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Tendsto (ergodicRatePsi f γ δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ γ * t) atTop atTop := tendsto_id.const_mul_atTop hγ
  have h2 : Tendsto (fun t : ℝ ↦ rateIntegralInv f (γ * t)) atTop atTop :=
    (tendsto_rateIntegralInv_atTop hf).comp h1
  have h3 : Tendsto (fun t : ℝ ↦ f (rateIntegralInv f (γ * t))) atTop atTop := hf_top.comp h2
  exact (tendsto_rpow_neg_atTop hδ).comp h3

/-- Closed-form rate integral $F(t) = \frac{t^{1 - \theta} - 1}{K(1 - \theta)}$ for
$f(u) = K u^\theta$ with $K > 0$, $\theta < 1$, and $t \ge 1$. -/
theorem rateIntegralF_const_mul_rpow {K θ t : ℝ}
    (hK : 0 < K) (hθ1 : θ < 1) (ht : 1 ≤ t) :
    rateIntegralF (fun u : ℝ ↦ K * u ^ θ) t = (t ^ (1 - θ) - 1) / (K * (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hden : K * (1 - θ) ≠ 0 := (mul_pos hK h1θ).ne'
  let Φ : ℝ → ℝ := fun w ↦ (w ^ (1 - θ) - 1) / (K * (1 - θ))
  have hderiv : ∀ w ∈ Set.uIcc 1 t, HasDerivAt Φ ((K * w ^ θ)⁻¹) w := by
    intro w hw
    rw [Set.uIcc_of_le ht] at hw
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw.1
    have hrpow : HasDerivAt (fun w : ℝ ↦ w ^ (1 - θ)) ((1 - θ) * w ^ (1 - θ - 1)) w :=
      Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
    have hΦ : HasDerivAt Φ (((1 - θ) * w ^ (1 - θ - 1)) / (K * (1 - θ))) w :=
      (hrpow.sub_const 1).div_const (K * (1 - θ))
    have hexp : 1 - θ - 1 = -θ := by ring
    have hval : ((1 - θ) * w ^ (1 - θ - 1)) / (K * (1 - θ)) = (K * w ^ θ)⁻¹ := by
      rw [hexp, Real.rpow_neg hw0.le]
      field_simp [hden]
    rwa [hval] at hΦ
  have hint : IntervalIntegrable (fun w : ℝ ↦ (K * w ^ θ)⁻¹) volume 1 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw.1
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hw0.ne'))).inv₀
      (mul_pos hK (Real.rpow_pos_of_pos hw0 θ)).ne' |>.continuousWithinAt
  rw [rateIntegralF_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Φ]

/-- Closed-form inverse rate integral $F^{-1}(s) = (1 + K(1 - \theta)s)^{1/(1 - \theta)}$ for
$f(u) = K u^\theta$ with $K > 0$, $0 < \theta < 1$, and $s \ge 0$. -/
theorem rateIntegralInv_const_mul_rpow {K θ s : ℝ}
    (hK : 0 < K) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : 0 ≤ s) :
    rateIntegralInv (fun u : ℝ ↦ K * u ^ θ) s = (1 + K * (1 - θ) * s) ^ (1 - θ)⁻¹ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpos : 0 ≤ K * (1 - θ) * s := mul_nonneg (mul_nonneg hK.le h1θ.le) hs
  have hbase : 1 ≤ 1 + K * (1 - θ) * s := by linarith
  have ht1 : 1 ≤ (1 + K * (1 - θ) * s) ^ (1 - θ)⁻¹ :=
    Real.one_le_rpow hbase (inv_nonneg.mpr h1θ.le)
  refine rateIntegralInv_eq_of_eq
    (isLyapunovRateFun_const_mul_rpow hK ⟨hθ0, hθ1.le⟩) ht1 ?_
  rw [rateIntegralF_const_mul_rpow hK hθ1 ht1,
    Real.rpow_inv_rpow (by linarith) h1θ.ne']
  field_simp [hK.ne', h1θ.ne']
  ring

/-- Closed-form polynomial ergodic rate
$\psi(t) = K^{-\delta} \bigl(1 + K(1 - \theta)\gamma t\bigr)^{-\delta\theta/(1 - \theta)}$
for $f(u) = K u^\theta$ with $K > 0$, $0 < \theta < 1$, $\gamma \ge 0$, and $t \ge 0$. -/
theorem ergodicRatePsi_const_mul_rpow {K θ γ δ t : ℝ}
    (hK : 0 < K) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    ergodicRatePsi (fun u : ℝ ↦ K * u ^ θ) γ δ t =
      K ^ (-δ) * (1 + K * (1 - θ) * γ * t) ^ (-δ * θ / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hgt : 0 ≤ γ * t := mul_nonneg hγ ht
  have hpos : 0 ≤ K * (1 - θ) * (γ * t) := mul_nonneg (mul_nonneg hK.le h1θ.le) hgt
  have hbase : 0 < 1 + K * (1 - θ) * (γ * t) := by linarith
  rw [ergodicRatePsi_apply, rateIntegralInv_const_mul_rpow hK hθ0 hθ1 hgt,
    ← Real.rpow_mul hbase.le,
    Real.mul_rpow hK.le (Real.rpow_nonneg hbase.le _),
    ← Real.rpow_mul hbase.le]
  have hexp : (1 - θ)⁻¹ * θ * (-δ) = -δ * θ / (1 - θ) := by ring
  have harg : 1 + K * (1 - θ) * (γ * t) = 1 + K * (1 - θ) * γ * t := by ring
  rw [hexp, harg]

/-- Closed-form rate integral $F(t) = K^{-1} \ln t$ for linear $f(u) = K u$ ($K > 0$, $t \ge 1$). -/
theorem rateIntegralF_const_mul {K t : ℝ} (hK : 0 < K) (ht : 1 ≤ t) :
    rateIntegralF (fun u : ℝ ↦ K * u) t = K⁻¹ * Real.log t := by
  have hderiv : ∀ w ∈ Set.uIcc 1 t,
      HasDerivAt (fun w : ℝ ↦ K⁻¹ * Real.log w) ((K * w)⁻¹) w := by
    intro w hw
    rw [Set.uIcc_of_le ht] at hw
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw.1
    simpa only [mul_inv] using (Real.hasDerivAt_log hw0.ne').const_mul K⁻¹
  have hint : IntervalIntegrable (fun w : ℝ ↦ (K * w)⁻¹) volume 1 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw.1
    exact (continuousAt_const.mul continuousAt_id).inv₀ (mul_pos hK hw0).ne' |>.continuousWithinAt
  rw [rateIntegralF_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Closed-form inverse rate integral $F^{-1}(s) = e^{K s}$ for linear $f(u) = K u$
($K > 0$, $s \ge 0$). -/
theorem rateIntegralInv_const_mul {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    rateIntegralInv (fun u : ℝ ↦ K * u) s = Real.exp (K * s) := by
  have hf : IsLyapunovRateFun (fun u : ℝ ↦ K * u) := by
    simpa only [Real.rpow_one] using isLyapunovRateFun_const_mul_rpow hK ⟨zero_lt_one, le_rfl⟩
  have ht1 : 1 ≤ Real.exp (K * s) := Real.one_le_exp (mul_nonneg hK.le hs)
  refine rateIntegralInv_eq_of_eq hf ht1 ?_
  rw [rateIntegralF_const_mul hK ht1, Real.log_exp, inv_mul_cancel_left₀ hK.ne']

/-- Closed-form exponential ergodic rate $\psi(t) = K^{-\delta} e^{-\delta K \gamma t}$ for
linear $f(u) = K u$ ($K > 0$, $\gamma \ge 0$, $t \ge 0$). -/
theorem ergodicRatePsi_const_mul {K γ δ t : ℝ} (hK : 0 < K) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    ergodicRatePsi (fun u : ℝ ↦ K * u) γ δ t = K ^ (-δ) * Real.exp (-δ * K * γ * t) := by
  rw [ergodicRatePsi_apply, rateIntegralInv_const_mul hK (mul_nonneg hγ ht),
    Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

end ErgodicRateFunctions

/-! ### 5. Lévy-Type Pseudo-Differential Symbols -/

section LevyTypeSymbol

variable {d : ℕ}

/-- Jump integrand
$1 - e^{i \langle \xi, u \rangle} + i \langle \xi, u \rangle \mathbb{I}_{\|u\| < 1}$
of the Lévy-type pseudo-differential symbol. -/
def levyTypeSymbolIntegrand (ξ u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) +
    if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0

/-- Definitional unfolding of `levyTypeSymbolIntegrand`. -/
theorem levyTypeSymbolIntegrand_def (ξ : EuclideanSpace ℝ (Fin d)) :
    levyTypeSymbolIntegrand ξ = fun u ↦
      1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) +
        if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0 := rfl

/-- Pointwise evaluation of `levyTypeSymbolIntegrand`. -/
@[simp, grind =]
theorem levyTypeSymbolIntegrand_apply (ξ u : EuclideanSpace ℝ (Fin d)) :
    levyTypeSymbolIntegrand ξ u =
      1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) +
        if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0 := rfl

/-- Pseudo-differential symbol
$q(x, \xi) = -i \langle \ell(x), \xi \rangle +
\int_{\mathbb{R}^d} \bigl(1 - e^{i \langle \xi, u \rangle} +
i \langle \xi, u \rangle \mathbb{I}_{\|u\| < 1}\bigr)\,\nu(x, \mathrm{d}u)$
of the Lévy-type operator with drift $\ell$ and jump kernel $\nu$. -/
def levyTypeSymbol (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -((⟪ℓ x, ξ⟫ : ℂ) * Complex.I) + ∫ u, levyTypeSymbolIntegrand ξ u ∂(ν x)

/-- Definitional unfolding of `levyTypeSymbol`. -/
theorem levyTypeSymbol_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) :
    levyTypeSymbol ℓ ν = fun x ξ ↦
      -((⟪ℓ x, ξ⟫ : ℂ) * Complex.I) + ∫ u, levyTypeSymbolIntegrand ξ u ∂(ν x) := rfl

/-- Pointwise evaluation of `levyTypeSymbol`. -/
@[simp, grind =]
theorem levyTypeSymbol_apply (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    levyTypeSymbol ℓ ν x ξ =
      -((⟪ℓ x, ξ⟫ : ℂ) * Complex.I) + ∫ u, levyTypeSymbolIntegrand ξ u ∂(ν x) := rfl

private lemma norm_cexp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
    have h1 := Complex.norm_exp_sub_one_sub_id_le hnorm
    have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by
      simp [Complex.norm_real, Real.norm_eq_abs]
    rw [hsq] at h1
    nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    calc
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| := by
        refine add_le_add (norm_sub_le _ _) ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ = 2 + |θ| := by rw [hexp, norm_one]; ring
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]

private lemma norm_levyTypeSymbolIntegrand_le (ξ u : EuclideanSpace ℝ (Fin d)) :
    ‖levyTypeSymbolIntegrand ξ u‖ ≤ (2 + 3 * ‖ξ‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) := by
  by_cases hu : ‖u‖ < 1
  · have hmin : min (1 : ℝ) (‖u‖ ^ 2) = ‖u‖ ^ 2 := min_eq_right (by nlinarith [norm_nonneg u])
    rw [levyTypeSymbolIntegrand_apply, hmin]
    split_ifs
    have hneg : 1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) + (⟪ξ, u⟫ : ℂ) * Complex.I =
        -(Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) - 1 - (⟪ξ, u⟫ : ℂ) * Complex.I) := by ring
    rw [hneg, norm_neg]
    have hcs : |⟪ξ, u⟫| ≤ ‖ξ‖ * ‖u‖ := abs_real_inner_le_norm ξ u
    calc
      ‖Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) - 1 - (⟪ξ, u⟫ : ℂ) * Complex.I‖
          ≤ 3 * ⟪ξ, u⟫ ^ 2 := norm_cexp_mul_I_sub_one_sub_le ⟪ξ, u⟫
      _ = 3 * |⟪ξ, u⟫| ^ 2 := by rw [sq_abs]
      _ ≤ 3 * (‖ξ‖ * ‖u‖) ^ 2 := by gcongr
      _ = (3 * ‖ξ‖ ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ (2 + 3 * ‖ξ‖ ^ 2) * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  · have hu1 : 1 ≤ ‖u‖ := not_lt.mp hu
    have hmin : min (1 : ℝ) (‖u‖ ^ 2) = 1 := min_eq_left (by nlinarith)
    rw [levyTypeSymbolIntegrand_apply, hmin, mul_one]
    split_ifs
    have hexp : ‖Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    calc
      ‖1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) + 0‖
          = ‖1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)‖ := by rw [add_zero]
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hexp]; ring
      _ ≤ 2 + 3 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]

/-- Integrability of the symbol jump integrand `levyTypeSymbolIntegrand ξ` against any
Lévy measure $\nu$ on $\mathbb{R}^d$. -/
theorem integrable_levyTypeSymbolIntegrand
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (levyTypeSymbolIntegrand ξ) ν := by
  have hmeas : Measurable (levyTypeSymbolIntegrand ξ) := by
    have h1 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) :=
      (continuous_const.sub (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const))).measurable
    have h2 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0 :=
      Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const).measurable measurable_const
    exact h1.add h2
  exact (hν.integrable_min_one_norm_sq.const_mul (2 + 3 * ‖ξ‖ ^ 2)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ (norm_levyTypeSymbolIntegrand_le ξ))

/-- Vanishing of the Lévy-type symbol at zero frequency: $q(x, 0) = 0$. -/
theorem levyTypeSymbol_zero (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeSymbol ℓ ν x 0 = 0 := by
  simp [levyTypeSymbol]

/-- Pointwise norm bound on the Lévy-type symbol $q(x, \xi)$ in terms of $\|\ell(x)\|$,
$\|\xi\|$, and $\int_{\mathbb{R}^d} (1 \wedge \|u\|^2)\,\nu(x, \mathrm{d}u)$. -/
theorem norm_levyTypeSymbol_le
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖levyTypeSymbol ℓ ν x ξ‖ ≤
      ‖ℓ x‖ * ‖ξ‖ + (2 + 3 * ‖ξ‖ ^ 2) * ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(ν x) := by
  rw [levyTypeSymbol_apply]
  have h1 : ‖-((⟪ℓ x, ξ⟫ : ℂ) * Complex.I)‖ ≤ ‖ℓ x‖ * ‖ξ‖ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact abs_real_inner_le_norm (ℓ x) ξ
  have h2 : ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(ν x)‖ ≤
      (2 + 3 * ‖ξ‖ ^ 2) * ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(ν x) := by
    calc
      ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(ν x)‖
          ≤ ∫ u, ‖levyTypeSymbolIntegrand ξ u‖ ∂(ν x) := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (2 + 3 * ‖ξ‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) ∂(ν x) :=
        integral_mono (integrable_levyTypeSymbolIntegrand hν ξ).norm
          (hν.integrable_min_one_norm_sq.const_mul (2 + 3 * ‖ξ‖ ^ 2))
          (norm_levyTypeSymbolIntegrand_le ξ)
      _ = (2 + 3 * ‖ξ‖ ^ 2) * ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(ν x) := integral_const_mul _ _
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Symbol regularity condition**: $q : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{C}$ is
locally bounded, continuous in $x$ for every $\xi$, and satisfies $q(x, 0) = 0$ for all $x$. -/
def HasBoundedContSymbol
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
    ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R → ‖q x ξ‖ ≤ M) ∧
  (∀ ξ : EuclideanSpace ℝ (Fin d), Continuous (fun x ↦ q x ξ)) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), q x 0 = 0)

/-- Definitional unfolding of `HasBoundedContSymbol`. -/
theorem hasBoundedContSymbol_def
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    HasBoundedContSymbol q =
      ((∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R → ‖q x ξ‖ ≤ M) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), Continuous (fun x ↦ q x ξ)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), q x 0 = 0)) := rfl

/-- Characterization of `HasBoundedContSymbol`. -/
@[simp, grind =]
theorem hasBoundedContSymbol_iff
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ} :
    HasBoundedContSymbol q ↔
      (∀ R : ℝ, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R → ‖q x ξ‖ ≤ M) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), Continuous (fun x ↦ q x ξ)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), q x 0 = 0) := Iff.rfl

/-- **Large-scale vanishing symbol condition**:
$\lim_{R \to \infty} \sup_{\|x\| \le R} \sup_{\|\xi\| \le R^{-1}} |q(x, \xi)| = 0$. -/
def HasVanishingLargeScaleSymbol
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
      ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R⁻¹ → ‖q x ξ‖ ≤ ε

/-- Definitional unfolding of `HasVanishingLargeScaleSymbol`. -/
theorem hasVanishingLargeScaleSymbol_def
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    HasVanishingLargeScaleSymbol q =
      (∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
        ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
          ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R⁻¹ → ‖q x ξ‖ ≤ ε) := rfl

/-- Characterization of `HasVanishingLargeScaleSymbol`. -/
@[simp, grind =]
theorem hasVanishingLargeScaleSymbol_iff
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ} :
    HasVanishingLargeScaleSymbol q ↔
      ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
        ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
          ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ R⁻¹ → ‖q x ξ‖ ≤ ε := Iff.rfl

/-- Any spatially homogeneous Lévy symbol `levyTypeSymbol (fun _ ↦ ℓ₀) (fun _ ↦ ν₀)` with
Lévy measure $\nu_0$ satisfies `HasBoundedContSymbol`. -/
theorem hasBoundedContSymbol_const
    (ℓ₀ : EuclideanSpace ℝ (Fin d))
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν₀ : IsLevyMeasure ν₀) :
    HasBoundedContSymbol (levyTypeSymbol (fun _ ↦ ℓ₀) (fun _ ↦ ν₀)) := by
  refine ⟨fun R ↦ ⟨‖ℓ₀‖ * max R 0 + (2 + 3 * (max R 0) ^ 2) *
      ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂ν₀, fun x _ ξ hξ ↦ ?_⟩,
    fun ξ ↦ continuous_const, fun x ↦ levyTypeSymbol_zero _ _ x⟩
  have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
  have hint0 : 0 ≤ ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂ν₀ :=
    integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
  refine (norm_levyTypeSymbol_le (fun _ ↦ ℓ₀) hν₀ ξ).trans ?_
  gcongr

/-- Any spatially homogeneous Lévy symbol `levyTypeSymbol (fun _ ↦ ℓ₀) (fun _ ↦ ν₀)` with
Lévy measure $\nu_0$ satisfies `HasVanishingLargeScaleSymbol`. -/
theorem hasVanishingLargeScaleSymbol_const
    (ℓ₀ : EuclideanSpace ℝ (Fin d))
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν₀ : IsLevyMeasure ν₀) :
    HasVanishingLargeScaleSymbol (levyTypeSymbol (fun _ ↦ ℓ₀) (fun _ ↦ ν₀)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ -((⟪ℓ₀, ξ⟫ : ℂ) * Complex.I) + ∫ u, levyTypeSymbolIntegrand ξ u ∂ν₀
  have h1 : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦ -((⟪ℓ₀, ξ⟫ : ℂ) * Complex.I))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ -((⟪ℓ₀, ξ⟫ : ℂ) * Complex.I) :=
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const).neg
    simpa only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero] using hc.tendsto 0
  have h2 : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∫ u, levyTypeSymbolIntegrand ξ u ∂ν₀)
      (𝓝 0) (𝓝 0) := by
    have hcont : ∀ u, Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
        levyTypeSymbolIntegrand ξ u := fun u ↦ by
      unfold levyTypeSymbolIntegrand
      refine (continuous_const.sub (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const))).add ?_
      split_ifs <;> fun_prop
    have hlim : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∫ u, levyTypeSymbolIntegrand ξ u ∂ν₀)
        (𝓝 0) (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℂ) ∂ν₀)) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun u : EuclideanSpace ℝ (Fin d) ↦ (5 : ℝ) * min (1 : ℝ) (‖u‖ ^ 2))
        (Eventually.of_forall fun ξ ↦
          (integrable_levyTypeSymbolIntegrand hν₀ ξ).aestronglyMeasurable)
        (eventually_nhds_iff.mpr ⟨Metric.ball 0 1, fun ξ hξ ↦ ae_of_all _ fun u ↦
          (norm_levyTypeSymbolIntegrand_le ξ u).trans (mul_le_mul_of_nonneg_right
            (by rw [Metric.mem_ball, dist_zero_right] at hξ; nlinarith [norm_nonneg ξ])
            (le_min zero_le_one (sq_nonneg _))),
          Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩)
        (hν₀.integrable_min_one_norm_sq.const_mul 5)
        (ae_of_all _ fun u ↦ by simpa using (hcont u).tendsto 0)
    simpa only [integral_zero] using hlim
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [g, add_zero] using h1.add h2
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hg ε hε
  refine ⟨max 1 (2 * δ⁻¹), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun R hR x _ ξ hξ ↦ ?_⟩
  have hR2 : 2 * δ⁻¹ ≤ R := (le_max_right 1 _).trans hR
  have hξ_lt : ‖ξ‖ < δ := calc
    ‖ξ‖ ≤ R⁻¹ := hξ
    _ ≤ (2 * δ⁻¹)⁻¹ := inv_anti₀ (by positivity) hR2
    _ = δ / 2 := by field_simp [hδ.ne']
    _ < δ := half_lt_self hδ
  exact (by simpa only [dist_zero_right] using hball (by simpa [dist_zero_right] using hξ_lt) :
    ‖g ξ‖ < ε).le

end LevyTypeSymbol

end Papers.arxiv_2509_19177
