module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Stochastic Convex Optimization Definitions: Subdifferential, Convexity, and Trajectories

This module formalizes the foundational definitions and non-`@[expose]` APIs for the stochastic
convex optimization setup on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) from Fabian Schaipp,
Alexander Hägele, Adrien Taylor, Umut Simsekli, and Francis Bach, *The Surprising Agreement Between
Convex Optimization Theory and Learning-Rate Scheduling for Large Model Training*
(`arXiv:2501.18965v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_18965.expectedObjective`: Expected objective $f(x) = \mathbb{E}_s[f(x, s)]$.
- `Papers.arxiv_2501_18965.sampleSubdiff`: Samplewise Fréchet subdifferential $\partial f(x, s)$
  via `VariationalAnalysis.frechetSubdiff` (through the Riesz map `innerSL ℝ`), together with its
  agreement with `Optimization.hilbertSubdiff` under convexity
  (`sampleSubdiff_eq_hilbertSubdiff_of_convexOn`) and its strict extension on nonconvex objectives
  (`exists_sampleSubdiff_ne_hilbertSubdiff_nonconvex`).
- `Papers.arxiv_2501_18965.IsSampleConvex`: Samplewise convexity assumption `(A1)`.
- `Papers.arxiv_2501_18965.IsMeasurableWrtIterate`,
  `Papers.arxiv_2501_18965.IsUnitSGDTrajectory`, `Papers.arxiv_2501_18965.IsSGDTrajectory`:
  Adapted reference vectors and stochastic subgradient trajectories `(A2)`, deriving iterate
  squared-distance integrability from step-norm bounds.
- `Papers.arxiv_2501_18965.HasGradNormSqBound`,
  `Papers.arxiv_2501_18965.hasGradNormSqBound_of_lipschitz`: Second-moment gradient norm bound
  `(A3)` and its derivation from samplewise Lipschitzness (`paper.tex:236-238`, Remark 3.2).

## Source correspondence

- Setup equations and subdifferential notation: `paper.tex:136-151` (`\eqref{eqn:update}`).
- Assumptions `(A1)`, `(A2)`, `(A3)` and Remark 3.2 (Lipschitz): `paper.tex:193-238`
  (`\label{item:asum:convexity}`, `\eqref{eqn:alpha-beta}`,
  `\eqref{eqn:update-gamma}`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2501_18965

/-! ### 1. Expected Objective, Fréchet Sample Subdifferential, and Sample Convexity -/

section ObjectiveAndSubdiff

/-- Expected objective $f(x) := \mathbb{E}_s[f(x, s)] = \int s, f(x, s)\,d\nu$ over a sample space
`S` equipped with measure `ν`. -/
noncomputable def expectedObjective {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, f x s ∂ν

/-- Definitional unfolding of `expectedObjective`. -/
theorem expectedObjective_def {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective ν f x = ∫ s, f x s ∂ν := by rfl

@[simp, grind =] theorem expectedObjective_apply {d : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective ν f x = ∫ s, f x s ∂ν := by rfl

/-- The expected objective of the identically zero loss is zero. -/
theorem expectedObjective_zero {d : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective ν (fun _ _ ↦ (0 : ℝ)) x = 0 := by simp

/-- Under a probability measure `ν`, the expected objective of a sample-independent function
`fun z _ ↦ g z` recovers `g x`. -/
theorem expectedObjective_const {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective ν (fun z _ ↦ g z) x = g x := by simp

/-- Linearity of `expectedObjective` under addition of samplewise integrable losses. -/
theorem expectedObjective_add {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → S → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf₁ : Integrable (f₁ x) ν) (hf₂ : Integrable (f₂ x) ν) :
    expectedObjective ν (fun z s ↦ f₁ z s + f₂ z s) x =
      expectedObjective ν f₁ x + expectedObjective ν f₂ x := by
  simpa [expectedObjective_def] using integral_add hf₁ hf₂

/-- Linearity of `expectedObjective` under subtraction of samplewise integrable losses. -/
theorem expectedObjective_sub {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → S → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf₁ : Integrable (f₁ x) ν) (hf₂ : Integrable (f₂ x) ν) :
    expectedObjective ν (fun z s ↦ f₁ z s - f₂ z s) x =
      expectedObjective ν f₁ x - expectedObjective ν f₂ x := by
  simpa [expectedObjective_def] using integral_sub hf₁ hf₂

/-- Scalar homogeneity of `expectedObjective`. -/
theorem expectedObjective_smul {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective ν (fun z s ↦ c * f z s) x = c * expectedObjective ν f x := by
  simpa [expectedObjective_def] using integral_const_mul c (f x)

/-- Monotonicity of `expectedObjective` with respect to pointwise sample inequalities. -/
theorem expectedObjective_mono {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → S → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf₁ : Integrable (f₁ x) ν) (hf₂ : Integrable (f₂ x) ν) (hle : ∀ s, f₁ x s ≤ f₂ x s) :
    expectedObjective ν f₁ x ≤ expectedObjective ν f₂ x :=
  integral_mono hf₁ hf₂ hle

/-- Samplewise Fréchet subdifferential $\partial f(x, s)$ of $z \mapsto f(z, s)$ at
$x \in \mathbb{R}^d$, using the canonical variational Fréchet subdifferential
`VariationalAnalysis.frechetSubdiff` pulled back through the Riesz map `innerSL ℝ`. Under sample
convexity `(A1)`, it coincides with the global convex subdifferential
`Optimization.hilbertSubdiff`. -/
noncomputable def sampleSubdiff {d : ℕ} {S : Type*}
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (s : S) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {g : EuclideanSpace ℝ (Fin d) |
    innerSL ℝ g ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z s : EReal)) x}

/-- Definitional unfolding of `sampleSubdiff`. -/
theorem sampleSubdiff_def {d : ℕ} {S : Type*}
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (s : S) (x : EuclideanSpace ℝ (Fin d)) :
    sampleSubdiff f s x =
      {g : EuclideanSpace ℝ (Fin d) |
        innerSL ℝ g ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z s : EReal)) x} := by rfl

/-- Local Fréchet characterization of `g ∈ sampleSubdiff f s x`. -/
@[simp, grind =] theorem mem_sampleSubdiff_iff {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {s : S} {x g : EuclideanSpace ℝ (Fin d)} :
    g ∈ sampleSubdiff f s x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f x s + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y s := by
  rw [sampleSubdiff_def, Set.mem_ofPred_eq, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  simp only [innerSL_apply_apply]

/-- If $z \mapsto f(z, s)$ has Fréchet derivative `innerSL ℝ g` at $x$, then
`sampleSubdiff f s x = {g}`. -/
theorem sampleSubdiff_eq_singleton_of_hasFDerivAt {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {s : S} {x g : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt (fun z ↦ f z s) (innerSL ℝ g) x) :
    sampleSubdiff f s x = {g} := by
  ext g'
  simp only [Set.mem_singleton_iff, mem_sampleSubdiff_iff]
  constructor
  · intro hg'
    by_contra hne
    set v : EuclideanSpace ℝ (Fin d) := g' - g
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hε_pos : 0 < ‖v‖ / 4 := by positivity
    have h1 := hg' (‖v‖ / 4) hε_pos
    have h2 : ∀ᶠ y in 𝓝 x, ‖f y s - f x s - ⟪g, y - x⟫_ℝ‖ ≤ (‖v‖ / 4) * ‖y - x‖ := by
      have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO) hε_pos
      simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hlo
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    set t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := by positivity
    set y : EuclideanSpace ℝ (Fin d) := x + t • v
    have hy_sub : y - x = t • v := by simp [y]
    have hy_dist : dist y x < δ := by
      rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
      linarith
    obtain ⟨ha, hb⟩ := hball hy_dist
    rw [Real.norm_eq_abs] at hb
    have hupper : f y s - f x s - ⟪g, y - x⟫_ℝ ≤ (‖v‖ / 4) * ‖y - x‖ := (abs_le.mp hb).2
    have hinner : ⟪v, y - x⟫_ℝ ≤ (‖v‖ / 2) * ‖y - x‖ := by
      have hsub : ⟪v, y - x⟫_ℝ = ⟪g', y - x⟫_ℝ - ⟪g, y - x⟫_ℝ := inner_sub_left g' g (y - x)
      linarith
    rw [hy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hinner
    nlinarith [sq_pos_of_pos hv_pos]
  · rintro rfl ε hε
    have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO) hε
    filter_upwards [hlo] with y hy
    simp only [innerSL_apply_apply, Real.norm_eq_abs] at hy
    linarith [(abs_le.mp hy).1]

/-- Every convex subgradient belongs to the Fréchet sample subdifferential `sampleSubdiff`. -/
theorem hilbertSubdiff_subset_sampleSubdiff {d : ℕ} {S : Type*}
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (s : S) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.hilbertSubdiff (fun z ↦ f z s) x ⊆ sampleSubdiff f s x := by
  intro g hg
  rw [Optimization.mem_hilbertSubdiff_iff] at hg
  rw [mem_sampleSubdiff_iff]
  intro ε hε
  exact Filter.Eventually.of_forall fun y ↦ by
    have hnonneg : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith [hg y]

/-- Exact convex subdifferential equality (`paper.tex:141, 195`): when $z \mapsto f(z, s)$ is
convex on $\mathbb{R}^d$, the Fréchet sample subdifferential coincides with
`Optimization.hilbertSubdiff`. -/
theorem sampleSubdiff_eq_hilbertSubdiff_of_convexOn {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {s : S}
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ f z s)) (x : EuclideanSpace ℝ (Fin d)) :
    sampleSubdiff f s x = Optimization.hilbertSubdiff (fun z ↦ f z s) x := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((f p.1 s : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    have h1 := TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv
    simpa only [Set.mem_univ, ↓reduceIte] using h1
  ext g
  rw [sampleSubdiff_def, Set.mem_ofPred_eq,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hepi,
    TauCeti.mem_subdifferential_coe_iff, Optimization.mem_hilbertSubdiff_iff]
  simp only [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply]

/-- Under convexity of $z \mapsto f(z, s)$, `g ∈ sampleSubdiff f s x` characterizes the global
supporting hyperplane condition $f(x, s) + \langle g, y - x \rangle \le f(y, s)$
(`\eqref{eqn:alpha-beta}`). -/
theorem mem_sampleSubdiff_iff_of_convexOn {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {s : S}
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ f z s)) {x g : EuclideanSpace ℝ (Fin d)} :
    g ∈ sampleSubdiff f s x ↔ ∀ y, f x s + ⟪g, y - x⟫_ℝ ≤ f y s := by
  rw [sampleSubdiff_eq_hilbertSubdiff_of_convexOn hconv x, Optimization.mem_hilbertSubdiff_iff]

/-- Separation witness demonstrating why sample convexity `(A1)` is strictly required: for the
nonconvex function $f(z, s) = -\|z\|^2$ at $x = 0$, $0 \in \mathrm{sampleSubdiff}\ f\ s\ 0$ (the
Fréchet subdifferential is $\{0\}$), whereas the global convex subdifferential `hilbertSubdiff` is
empty. -/
theorem exists_sampleSubdiff_ne_hilbertSubdiff_nonconvex :
    let f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun z _ ↦ -(‖z‖ ^ 2)
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ sampleSubdiff f () 0 ∧
    Optimization.hilbertSubdiff (fun z ↦ f z ()) 0 = ∅ := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun z _ ↦ -(‖z‖ ^ 2)
  have hfderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f z ())
      (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
    have h0 := (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 1))).hasFDerivAt.neg
    have hclm : -((2 : ℕ) • innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) = innerSL ℝ 0 := by
      ext w; simp
    rw [hclm] at h0
    exact h0
  refine ⟨by rw [sampleSubdiff_eq_singleton_of_hasFDerivAt hfderiv]; rfl, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  rw [Optimization.mem_hilbertSubdiff_iff] at hg
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have h1 := hg e₀
  have h2 := hg (-e₀)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_add, sub_zero, inner_neg_right, norm_neg, he₀_norm, one_pow] at h1 h2
  linarith

/-- The sample subdifferential `sampleSubdiff f s x` is convex. -/
theorem convex_sampleSubdiff {d : ℕ} {S : Type*}
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (s : S) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (sampleSubdiff f s x) := by
  have hc := VariationalAnalysis.convex_frechetSubdiff (fun z ↦ (f z s : EReal)) x
  rw [sampleSubdiff_def]
  exact hc.linear_preimage (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearMap

/-- The sample subdifferential `sampleSubdiff f s x` is closed. -/
theorem isClosed_sampleSubdiff {d : ℕ} {S : Type*}
    (f : EuclideanSpace ℝ (Fin d) → S → ℝ) (s : S) (x : EuclideanSpace ℝ (Fin d)) :
    IsClosed (sampleSubdiff f s x) := by
  have hcl := VariationalAnalysis.isClosed_frechetSubdiff (fun z ↦ (f z s : EReal)) x
  rw [sampleSubdiff_def]
  exact hcl.preimage (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous

/-- Samplewise convexity condition `(A1)` (`paper.tex:195`): for each sample $s \in \mathcal{S}$,
the sample objective $x \mapsto f(x, s)$ is convex on $\mathbb{R}^d$. -/
def IsSampleConvex {d : ℕ} {S : Type*} (f : EuclideanSpace ℝ (Fin d) → S → ℝ) : Prop :=
  ∀ s : S, ConvexOn ℝ Set.univ (fun x ↦ f x s)

/-- Definitional unfolding of `IsSampleConvex`. -/
theorem isSampleConvex_def {d : ℕ} {S : Type*} (f : EuclideanSpace ℝ (Fin d) → S → ℝ) :
    IsSampleConvex f = ∀ s : S, ConvexOn ℝ Set.univ (fun x ↦ f x s) := by rfl

@[simp, grind =] theorem isSampleConvex_iff {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} :
    IsSampleConvex f ↔ ∀ s : S, ConvexOn ℝ Set.univ (fun x ↦ f x s) := by rfl

/-- Subgradient lower bound $f(y, s) - f(x, s) \ge \langle g, y - x \rangle$ for
$g \in \partial f(x, s)$ under samplewise convexity `IsSampleConvex f`
(`\eqref{eqn:alpha-beta}`). -/
theorem sub_ge_inner_of_mem_sampleSubdiff {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {s : S} {x g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ sampleSubdiff f s x) (y : EuclideanSpace ℝ (Fin d)) :
    f y s - f x s ≥ ⟪g, y - x⟫_ℝ := by
  linarith [(mem_sampleSubdiff_iff_of_convexOn (hconv s)).mp hg y]

/-- Equivalent subgradient upper bound $f(x, s) - f(y, s) \le \langle g, x - y \rangle$ for
$g \in \partial f(x, s)$ under samplewise convexity `IsSampleConvex f`
(`\eqref{eqn:alpha-beta}`). -/
theorem sub_le_inner_of_mem_sampleSubdiff {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {s : S} {x g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ sampleSubdiff f s x) (y : EuclideanSpace ℝ (Fin d)) :
    f x s - f y s ≤ ⟪g, x - y⟫_ℝ := by
  have h := (mem_sampleSubdiff_iff_of_convexOn (hconv s)).mp hg y
  have hneg : ⟪g, x - y⟫_ℝ = -⟪g, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- If the convex subdifferential `Optimization.hilbertSubdiff (fun z ↦ f z s) x` is nonempty at
every $x \in \mathbb{R}^d$ and $s \in S$, then `IsSampleConvex f` holds. -/
theorem isSampleConvex_of_forall_hilbertSubdiff_nonempty {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    (hsub : ∀ s : S, ∀ x : EuclideanSpace ℝ (Fin d),
      (Optimization.hilbertSubdiff (fun z ↦ f z s) x).Nonempty) :
    IsSampleConvex f := fun s ↦ by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set w : EuclideanSpace ℝ (Fin d) := a • x + b • y
  obtain ⟨g, hg⟩ := hsub s w
  rw [Optimization.mem_hilbertSubdiff_iff] at hg
  have hinner : a * ⟪g, x - w⟫_ℝ + b * ⟪g, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = w - (a + b) • w by dsimp [w]; module, hab, one_smul,
      sub_self, inner_zero_right]
  nlinarith [mul_le_mul_of_nonneg_left (hg x) ha, mul_le_mul_of_nonneg_left (hg y) hb,
    show a * f w s + b * f w s = f w s by rw [← add_mul, hab, one_mul]]

/-- Under `IsSampleConvex f`, the expected objective `expectedObjective ν f` is convex on `ℝ^d`
whenever every `s ↦ f x s` is `ν`-integrable. -/
theorem convexOn_expectedObjective {d : ℕ} {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    (hint : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (f x) ν) :
    ConvexOn ℝ Set.univ (expectedObjective ν f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expectedObjective_def, smul_eq_mul]
  have hle : ∀ s, f (a • x + b • y) s ≤ a * f x s + b * f y s := fun s ↦ by
    simpa [smul_eq_mul] using (hconv s).2 (mem_univ x) (mem_univ y) ha hb hab
  have hint_rhs : Integrable (fun s ↦ a * f x s + b * f y s) ν :=
    ((hint x).const_mul a).add ((hint y).const_mul b)
  refine (integral_mono (hint (a • x + b • y)) hint_rhs hle).trans_eq ?_
  rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b),
    integral_const_mul, integral_const_mul]

end ObjectiveAndSubdiff

/-! ### 2. Adapted Reference Vectors, SGD Trajectories, and Second-Moment Bounds -/

section TrajectoriesAndAssumptions

/-- A random reference vector $u : \Omega \to \mathbb{R}^d$ is measurable with respect to iterate
$x_k$ over horizon $T$ when $u = \varphi \circ x_k$ for some measurable
$\varphi : \mathbb{R}^d \to \mathbb{R}^d$, the squared distances $\|x_t - u\|^2$ are
$\mathbb{P}$-integrable for $k \le t \le T + 1$, and $(z, s) \mapsto f(z, s)$ is integrable under
$(\mathrm{Measure.map}\ u\ \mathbb{P}) \times \nu$. -/
def IsMeasurableWrtIterate {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (u : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    Measurable φ ∧ u = φ ∘ x k) ∧
  (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ ‖x t ω - u ω‖ ^ 2) ℙ) ∧
  Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2) ((Measure.map u ℙ).prod ν)

/-- Definitional unfolding of `IsMeasurableWrtIterate`. -/
theorem isMeasurableWrtIterate_def {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (u : Ω → EuclideanSpace ℝ (Fin d)) :
    IsMeasurableWrtIterate ℙ ν f T x k u =
      ((∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable φ ∧ u = φ ∘ x k) ∧
      (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ ‖x t ω - u ω‖ ^ 2) ℙ) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
        ((Measure.map u ℙ).prod ν)) := by rfl

@[simp, grind =] theorem isMeasurableWrtIterate_iff {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} :
    IsMeasurableWrtIterate ℙ ν f T x k u ↔
      (∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable φ ∧ u = φ ∘ x k) ∧
      (∀ t ∈ Finset.Icc k (T + 1), Integrable (fun ω ↦ ‖x t ω - u ω‖ ^ 2) ℙ) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
        ((Measure.map u ℙ).prod ν) := by rfl

/-- If `u` is measurable with respect to `x k` and `x k` is measurable, then `u` is measurable. -/
theorem IsMeasurableWrtIterate.measurable {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) (hxk : Measurable (x k)) :
    Measurable u := by rcases hu.1 with ⟨φ, hφ, rfl⟩; exact hφ.comp hxk

/-- If `u` is measurable with respect to `x k` and `x k` is independent of `Y`, then `u` is
independent of `Y`. -/
theorem IsMeasurableWrtIterate.indepFun {d : ℕ} {Ω S α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace α]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → α}
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) (hind : ProbabilityTheory.IndepFun (x k) Y ℙ) :
    ProbabilityTheory.IndepFun u Y ℙ := by
  rcases hu.1 with ⟨φ, hφ, rfl⟩; exact hind.comp hφ measurable_id

/-- Truncating the horizon from `T` to `t ≤ T` preserves `IsMeasurableWrtIterate`. -/
theorem IsMeasurableWrtIterate.truncate {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T t : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) (ht : t ≤ T) :
    IsMeasurableWrtIterate ℙ ν f t x k u :=
  ⟨hu.1, fun j hj ↦ hu.2.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    by have := (Finset.mem_Icc.mp hj).2; omega⟩), hu.2.2⟩

/-- Stochastic subgradient trajectory with effective step sizes $\eta_t$ over horizon $T$:
$x_1(\omega) = x_1$, $x_{t+1}(\omega) = x_t(\omega) - \eta_t g_t(\omega)$ with
$g_t(\omega) \in \partial f(x_t(\omega), s_t(\omega))$ for $1 \le t \le T$, where each sample $s_t$
has distribution $\nu$ and is independent of past and current iterates $x_k$ ($1 \le k \le t$),
together with second-moment integrability of `‖g t ω‖ ^ 2` and product-measure integrability of
sample evaluations. Iterated distance square integrabilities are derived inductively as theorems. -/
structure IsUnitSGDTrajectory {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → S) : Prop where
  init : ∀ ω, x 1 ω = x₁
  step : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x (t + 1) ω = x t ω - (η t) • g t ω
  subgrad : ∀ t ∈ Finset.Icc 1 T, ∀ ω, g t ω ∈ sampleSubdiff f (s t ω) (x t ω)
  measurable_x : ∀ t ∈ Finset.Icc 1 (T + 1), Measurable (x t)
  measurable_s : ∀ t ∈ Finset.Icc 1 T, Measurable (s t)
  law_s : ∀ t ∈ Finset.Icc 1 T, Measure.map (s t) ℙ = ν
  indep_x_s : ∀ k ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc k T, ProbabilityTheory.IndepFun (x k) (s t) ℙ
  integrable_norm_g_sq : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) ℙ
  integrable_sample_x : ∀ k ∈ Finset.Icc 1 T,
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2) ((Measure.map (x k) ℙ).prod ν)
  integrable_sample_const : ∀ z : EuclideanSpace ℝ (Fin d),
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      ((Measure.map (fun _ : Ω ↦ z) ℙ).prod ν)

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have hsq : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Inductively derived squared displacement integrability
`Integrable (fun ω ↦ ‖x t ω - x₁‖ ^ 2) ℙ` for `1 ≤ t ≤ T + 1` along any `IsUnitSGDTrajectory`. -/
theorem IsUnitSGDTrajectory.integrable_norm_sub_init_sq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) :
    ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ ‖x t ω - x₁‖ ^ 2) ℙ := by
  intro t ht
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  clear ht
  revert htT
  induction t, ht1 using Nat.le_induction with
  | base =>
    intro _
    simp [htraj.init]
  | succ m hm ih =>
    intro hm1
    have hm1T : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    have ihm : Integrable (fun ω ↦ ‖x m ω - x₁‖ ^ 2) ℙ := ih (by omega)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖x (m + 1) ω - x₁‖ ^ 2) ℙ :=
      (((htraj.measurable_x (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm1⟩)).sub_const
        x₁).norm.pow_const 2).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 2 * ‖x m ω - x₁‖ ^ 2 + 2 * ((η m) ^ 2 * ‖g m ω‖ ^ 2)) ℙ :=
      (ihm.const_mul 2).add
        (((htraj.integrable_norm_g_sq m hm1T).const_mul ((η m) ^ 2)).const_mul 2)
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), htraj.step m hm1T ω, sub_right_comm]
    have hbd := norm_sub_sq_le_two_mul_add (x m ω - x₁) ((η m) • g m ω)
    have hsmul : ‖(η m) • g m ω‖ ^ 2 = (η m) ^ 2 * ‖g m ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [hbd, hsmul]

/-- Derived integrability of squared distances `‖x t ω - z‖ ^ 2` to any deterministic point `z`
along any `IsUnitSGDTrajectory` over a finite measure space. -/
theorem IsUnitSGDTrajectory.integrable_norm_sub_const_sq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + 1)) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖x t ω - z‖ ^ 2) ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖x t ω - z‖ ^ 2) ℙ :=
    (((htraj.measurable_x t ht).sub_const z).norm.pow_const 2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2 * ‖x t ω - x₁‖ ^ 2 + 2 * ‖z - x₁‖ ^ 2) ℙ :=
    ((htraj.integrable_norm_sub_init_sq t ht).const_mul 2).add (integrable_const _)
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),
    show x t ω - z = (x t ω - x₁) - (z - x₁) by abel]
  exact norm_sub_sq_le_two_mul_add (x t ω - x₁) (z - x₁)

/-- Derived integrability of pairwise iterate squared distances `‖x t ω - x k ω‖ ^ 2` along any
`IsUnitSGDTrajectory`. -/
theorem IsUnitSGDTrajectory.integrable_norm_sub_x_sq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) {t : ℕ} (ht : t ∈ Finset.Icc k (T + 1)) :
    Integrable (fun ω ↦ ‖x t ω - x k ω‖ ^ 2) ℙ := by
  have hk1 : k ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩
  have ht1 : t ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖x t ω - x k ω‖ ^ 2) ℙ :=
    (((htraj.measurable_x t ht1).sub (htraj.measurable_x k hk1)).norm.pow_const
      2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2 * ‖x t ω - x₁‖ ^ 2 + 2 * ‖x k ω - x₁‖ ^ 2) ℙ :=
    ((htraj.integrable_norm_sub_init_sq t ht1).const_mul 2).add
      ((htraj.integrable_norm_sub_init_sq k hk1).const_mul 2)
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),
    show x t ω - x k ω = (x t ω - x₁) - (x k ω - x₁) by abel]
  exact norm_sub_sq_le_two_mul_add (x t ω - x₁) (x k ω - x₁)

/-- For any $k \in \{1, \ldots, T\}$, the iterate $x_k$ is measurable with respect to itself. -/
theorem IsUnitSGDTrajectory.isMeasurableWrtIterate_self {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    IsMeasurableWrtIterate ℙ ν f T x k (x k) :=
  ⟨⟨id, measurable_id, rfl⟩, fun _ ht ↦ htraj.integrable_norm_sub_x_sq hk ht,
    htraj.integrable_sample_x k hk⟩

/-- For any $k \in \{1, \ldots, T\}$ and deterministic point $x_\star \in \mathbb{R}^d$, the
constant reference vector $\omega \mapsto x_\star$ is measurable with respect to $x_k$. -/
theorem IsUnitSGDTrajectory.isMeasurableWrtIterate_const {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 T) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMeasurableWrtIterate ℙ ν f T x k (fun _ ↦ xStar) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine ⟨⟨fun _ ↦ xStar, measurable_const, rfl⟩, fun t ht ↦ ?_,
    htraj.integrable_sample_const xStar⟩
  obtain ⟨htk, htT⟩ := Finset.mem_Icc.mp ht
  exact htraj.integrable_norm_sub_const_sq (Finset.mem_Icc.mpr ⟨hk1.trans htk, htT⟩) xStar

/-- Any trajectory over horizon `T` restricts to a trajectory over any prefix horizon `t ≤ T`. -/
theorem IsUnitSGDTrajectory.truncate {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T t : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (ht : t ≤ T) :
    IsUnitSGDTrajectory ℙ ν f t η x₁ x g s where
  init := htraj.init
  step j hj := htraj.step j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans ht⟩)
  subgrad j hj := htraj.subgrad j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans ht⟩)
  measurable_x j hj := htraj.measurable_x j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  measurable_s j hj := htraj.measurable_s j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans ht⟩)
  law_s j hj := htraj.law_s j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans ht⟩)
  indep_x_s k hk j hj := htraj.indep_x_s k
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans ht⟩) j
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩)
  integrable_norm_g_sq j hj := htraj.integrable_norm_g_sq j
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩)
  integrable_sample_x k hk := htraj.integrable_sample_x k
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans ht⟩)
  integrable_sample_const := htraj.integrable_sample_const

/-- At `k = 1`, the expected squared distance from `x 1` to any deterministic `xStar` is
`‖x₁ - xStar‖ ^ 2`. -/
theorem IsUnitSGDTrajectory.integral_norm_init_sub_sq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure ℙ] {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (xStar : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, ‖x 1 ω - xStar‖ ^ 2 ∂ℙ) = ‖x₁ - xStar‖ ^ 2 := by simp [htraj.init]

/-- Stochastic subgradient trajectory with base learning-rate $\gamma$ and schedule $\eta_t$,
governed by the update rule $x_{t+1} = x_t - \gamma \eta_t g_t$ with
$g_t \in \partial f(x_t, s_t)$ (`\eqref{eqn:update-gamma}`). -/
def IsSGDTrajectory {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (γ : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → S) : Prop :=
  IsUnitSGDTrajectory ℙ ν f T (fun t ↦ γ * η t) x₁ x g s

/-- Definitional unfolding of `IsSGDTrajectory`. -/
theorem isSGDTrajectory_def {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) (f : EuclideanSpace ℝ (Fin d) → S → ℝ)
    (T : ℕ) (γ : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → S) :
    IsSGDTrajectory ℙ ν f T γ η x₁ x g s =
      IsUnitSGDTrajectory ℙ ν f T (fun t ↦ γ * η t) x₁ x g s := by rfl

@[simp, grind =] theorem isSGDTrajectory_iff {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {γ : ℝ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} :
    IsSGDTrajectory ℙ ν f T γ η x₁ x g s ↔
      IsUnitSGDTrajectory ℙ ν f T (fun t ↦ γ * η t) x₁ x g s := by rfl

/-- Prefix horizon truncation for `IsSGDTrajectory`. -/
theorem IsSGDTrajectory.truncate {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ℙ : Measure Ω} {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T t : ℕ} {γ : ℝ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (ht : t ≤ T) :
    IsSGDTrajectory ℙ ν f t γ η x₁ x g s :=
  IsUnitSGDTrajectory.truncate htraj ht

/-- Second-moment subgradient norm bound `(A3)` (`paper.tex:232-233`):
$\mathbb{E}\|g_t\|^2 \le G_t^2$ with $G_t > 0$ for all $1 \le t \le T$. -/
def HasGradNormSqBound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (T : ℕ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G : ℕ → ℝ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, 0 < G t ∧ (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) ≤ (G t) ^ 2

/-- Definitional unfolding of `HasGradNormSqBound`. -/
theorem hasGradNormSqBound_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (T : ℕ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G : ℕ → ℝ) :
    HasGradNormSqBound ℙ T g G =
      (∀ t ∈ Finset.Icc 1 T, 0 < G t ∧ (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) ≤ (G t) ^ 2) := by rfl

@[simp, grind =] theorem hasGradNormSqBound_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {T : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → ℝ} :
    HasGradNormSqBound ℙ T g G ↔
      ∀ t ∈ Finset.Icc 1 T, 0 < G t ∧ (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) ≤ (G t) ^ 2 := by rfl

/-- Strict positivity $G_t > 0$ extracted from `HasGradNormSqBound`. -/
theorem HasGradNormSqBound.pos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → ℝ}
    (hG : HasGradNormSqBound ℙ T g G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) : 0 < G t := (hG t ht).1

/-- Expected squared norm bound $\mathbb{E}\|g_t\|^2 \le G_t^2$ extracted from
`HasGradNormSqBound`. -/
theorem HasGradNormSqBound.integral_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → ℝ}
    (hG : HasGradNormSqBound ℙ T g G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) ≤ (G t) ^ 2 := (hG t ht).2

/-- Prefix horizon truncation for `HasGradNormSqBound`. -/
theorem HasGradNormSqBound.truncate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T t : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → ℝ}
    (hG : HasGradNormSqBound ℙ T g G) (ht : t ≤ T) : HasGradNormSqBound ℙ t g G :=
  fun j hj ↦ hG j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans ht⟩)

/-- Pointwise subgradient norm bounds $\|g_t(\omega)\| \le G_t$ with $G_t > 0$ imply
`HasGradNormSqBound` under a probability measure $\mathbb{P}$. -/
theorem hasGradNormSqBound_of_pointwise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {T : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → ℝ}
    (hint : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) ℙ)
    (hpos : ∀ t ∈ Finset.Icc 1 T, 0 < G t) (hle : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ‖g t ω‖ ≤ G t) :
    HasGradNormSqBound ℙ T g G := fun t ht ↦ by
  refine ⟨hpos t ht, ?_⟩
  have hsq : ∀ ω, ‖g t ω‖ ^ 2 ≤ (G t) ^ 2 := fun ω ↦
    sq_le_sq' (by linarith [norm_nonneg (g t ω), (hpos t ht).le]) (hle t ht ω)
  exact (integral_mono (hint t ht) (integrable_const ((G t) ^ 2)) hsq).trans_eq (by simp)

/-- Uniform $G$-Lipschitzness of every sample loss $x \mapsto f(x, s)$ (`paper.tex:236-238`,
Remark 3.2) implies `HasGradNormSqBound` with constant bound $G_t = G > 0$ along any trajectory. -/
theorem hasGradNormSqBound_of_lipschitz {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {ν : Measure S} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) {G : ℝ} (hG : 0 < G)
    (hlip : ∀ s₀ : S, LipschitzWith ⟨G, hG.le⟩ (fun z ↦ f z s₀)) :
    HasGradNormSqBound ℙ T g (fun _ ↦ G) :=
  hasGradNormSqBound_of_pointwise ℙ htraj.integrable_norm_g_sq (fun _ _ ↦ hG) fun t ht ω ↦ by
    set v : EuclideanSpace ℝ (Fin d) := g t ω
    set x₀ : EuclideanSpace ℝ (Fin d) := x t ω
    set s₀ : S := s t ω
    by_cases hv : v = 0
    · rw [hv, norm_zero]; exact hG.le
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hsub := (mem_sampleSubdiff_iff.mp (htraj.subgrad t ht ω)) ε hε
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hsub
      set r : ℝ := δ / (2 * ‖v‖)
      have hr_pos : 0 < r := by positivity
      set y : EuclideanSpace ℝ (Fin d) := x₀ + r • v
      have hy_sub : y - x₀ = r • v := by simp [y]
      have hy_dist : dist y x₀ < δ := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg hr_pos.le]
        have : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
        linarith
      have h1 := hball hy_dist
      have h2 : f y s₀ - f x₀ s₀ ≤ G * ‖y - x₀‖ := by
        have hdl := (hlip s₀).dist_le_mul y x₀
        rw [Real.dist_eq, dist_eq_norm] at hdl
        exact (le_abs_self _).trans hdl
      have h3 : ⟪v, y - x₀⟫_ℝ ≤ (G + ε) * ‖y - x₀‖ := by linarith
      rw [hy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg hr_pos.le] at h3
      nlinarith [mul_pos hr_pos hv_pos]

end TrajectoriesAndAssumptions

end Papers.arxiv_2501_18965
