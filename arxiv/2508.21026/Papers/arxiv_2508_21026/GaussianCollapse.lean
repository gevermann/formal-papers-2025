module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21026.SyntheticGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Example 2.4.2: Collapsing a Gaussian

This module formalizes the three-step Gaussian collapse problem from Section 2.4.2
of Corella and González-Sánchez (arXiv:2508.21026).

## Main declarations

- `Papers.arxiv_2508_21026.gaussianCollapseDyn`,
  `Papers.arxiv_2508_21026.gaussianCollapseInitPolicy`,
  `Papers.arxiv_2508_21026.gaussianCollapseOptPolicy`: dynamics, initial policy, and exact
  zero-cost optimal policy for Example 2.4.2.
- `Papers.arxiv_2508_21026.gaussianCollapse_proposition2_1_hyps`,
  `Papers.arxiv_2508_21026.gaussianCollapse_partialX`,
  `Papers.arxiv_2508_21026.gaussianCollapse_partialU`,
  `Papers.arxiv_2508_21026.gaussianCollapse_closedLoopJacobian_init`,
  `Papers.arxiv_2508_21026.gaussianCollapse_pontryagin_hyps_init`,
  `Papers.arxiv_2508_21026.gaussianCollapse_gd_isMarkovPolicy`,
  `Papers.arxiv_2508_21026.gaussianCollapse_zeroCost_optimal`: feasibility, closed-loop
  Jacobian computation, gradient-descent admissibility, and zero-cost optimality together with
  verification of the bounded-derivative Pontryagin and fixed-point theorems.

## Source correspondence

- Section 2.4.2 ("Collapsing a Gaussian"): `gaussianCollapseDyn`,
  `gaussianCollapseInitPolicy`, `gaussianCollapseOptPolicy`,
  `gaussianCollapse_proposition2_1_hyps`, `gaussianCollapse_closedLoopJacobian_init`,
  `gaussianCollapse_pontryagin_hyps_init`, `gaussianCollapse_gd_isMarkovPolicy`,
  `gaussianCollapse_zeroCost_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2508_21026

/-! ### Auxiliary Euclidean Coordinate Helpers -/

section Helpers

private noncomputable def basisTwoC (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

private noncomputable def coordTwoC (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ (basisTwoC i)

private lemma coordTwoC_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordTwoC i x = x i :=
  EuclideanSpace.basisFun_inner (Fin 2) ℝ x i

private lemma basisTwoC_norm (i : Fin 2) : ‖basisTwoC i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

private lemma basisTwoC_apply (i j : Fin 2) :
    basisTwoC i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [basisTwoC, EuclideanSpace.basisFun_apply]

private lemma eucl2_coord_abs_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma memLp_two_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) {C : ℝ} (hg_bd : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖))
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hX_memLp : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hdom : MemLp (fun ω ↦ C * (1 + ‖X ω‖)) 2 P :=
    ((memLp_const (1 : ℝ)).add hX_memLp.norm).const_mul C
  exact hdom.mono' (hg_meas.comp hX_meas).aestronglyMeasurable
    (ae_of_all P fun ω ↦ hg_bd (X ω))

end Helpers

/-! ### Example 2.4.2: Definitions and Dynamics -/

section GaussianCollapse

/-- Fully actuated nonlinear transition dynamics
$f(x, u) = (x_0 + x_1 + u_0, \beta x_1 + \sin x_0 + u_1)^\top$ in Example 2.4.2. -/
noncomputable def gaussianCollapseDyn (β : ℝ) (_t : ℕ)
    (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 + x 1 + u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (β * x 1 + Real.sin (x 0) + u 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `gaussianCollapseDyn`. -/
theorem gaussianCollapseDyn_def (β : ℝ) (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseDyn β t x u =
      (x 0 + x 1 + u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (β * x 1 + Real.sin (x 0) + u 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

/-- First coordinate of `gaussianCollapseDyn`. -/
@[simp, grind =]
lemma gaussianCollapseDyn_apply_zero (β : ℝ) (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseDyn β t x u 0 = x 0 + x 1 + u 0 := by
  simp [gaussianCollapseDyn_def, EuclideanSpace.basisFun_apply]

/-- Second coordinate of `gaussianCollapseDyn`. -/
@[simp, grind =]
lemma gaussianCollapseDyn_apply_one (β : ℝ) (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseDyn β t x u 1 = β * x 1 + Real.sin (x 0) + u 1 := by
  simp [gaussianCollapseDyn_def, EuclideanSpace.basisFun_apply]

/-- Linear initial policy $\varphi^0_t(x) = -\frac{1}{2} x$ in Example 2.4.2. -/
noncomputable def gaussianCollapseInitPolicy :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x ↦ (-(2⁻¹ : ℝ)) • x

/-- Definitional unfolding of `gaussianCollapseInitPolicy`. -/
theorem gaussianCollapseInitPolicy_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseInitPolicy t x = (-(2⁻¹ : ℝ)) • x :=
  rfl

/-- Coordinate evaluation of `gaussianCollapseInitPolicy`. -/
@[simp, grind =]
lemma gaussianCollapseInitPolicy_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gaussianCollapseInitPolicy t x i = -(2⁻¹ : ℝ) * x i :=
  rfl

/-- Exact deadbeat optimal policy steering every state to the origin in one step
in Example 2.4.2. -/
noncomputable def gaussianCollapseOptPolicy (β : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x ↦ (-(x 0 + x 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (-(β * x 1 + Real.sin (x 0))) • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `gaussianCollapseOptPolicy`. -/
theorem gaussianCollapseOptPolicy_def (β : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseOptPolicy β t x =
      (-(x 0 + x 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (-(β * x 1 + Real.sin (x 0))) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

/-- First coordinate of `gaussianCollapseOptPolicy`. -/
@[simp, grind =]
lemma gaussianCollapseOptPolicy_apply_zero (β : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseOptPolicy β t x 0 = -(x 0 + x 1) := by
  simp [gaussianCollapseOptPolicy_def, EuclideanSpace.basisFun_apply]

/-- Second coordinate of `gaussianCollapseOptPolicy`. -/
@[simp, grind =]
lemma gaussianCollapseOptPolicy_apply_one (β : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseOptPolicy β t x 1 = -(β * x 1 + Real.sin (x 0)) := by
  simp [gaussianCollapseOptPolicy_def, EuclideanSpace.basisFun_apply]

private lemma gaussianCollapseDyn_eq_drift_add (β : ℝ) (t : ℕ)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    gaussianCollapseDyn β t x u = -gaussianCollapseOptPolicy β t x + u := by
  ext i
  fin_cases i <;> simp

private lemma continuous_gaussianCollapseDyn (β : ℝ) (t : ℕ) :
    Continuous (Function.uncurry (gaussianCollapseDyn β t)) := by
  have hfun : Function.uncurry (gaussianCollapseDyn β t) = fun p ↦
      (coordTwoC 0 p.1 + coordTwoC 1 p.1 + coordTwoC 0 p.2) • basisTwoC 0 +
      (β * coordTwoC 1 p.1 + Real.sin (coordTwoC 0 p.1) + coordTwoC 1 p.2) • basisTwoC 1 := by
    funext p
    rw [Function.uncurry_apply_pair, gaussianCollapseDyn_def,
      coordTwoC_apply, coordTwoC_apply, coordTwoC_apply, coordTwoC_apply]
    rfl
  rw [hfun]
  have hc0₁ : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 0 p.1) := (coordTwoC 0).continuous.comp continuous_fst
  have hc1₁ : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 1 p.1) := (coordTwoC 1).continuous.comp continuous_fst
  have hc0₂ : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 0 p.2) := (coordTwoC 0).continuous.comp continuous_snd
  have hc1₂ : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 1 p.2) := (coordTwoC 1).continuous.comp continuous_snd
  exact (((hc0₁.add hc1₁).add hc0₂).smul continuous_const).add
    ((((continuous_const.mul hc1₁).add (Real.continuous_sin.comp hc0₁)).add hc1₂).smul
      continuous_const)

private lemma gaussianCollapseDyn_differentiable (β : ℝ) (t : ℕ) :
    Differentiable ℝ (Function.uncurry (gaussianCollapseDyn β t)) := by
  have hfun : Function.uncurry (gaussianCollapseDyn β t) = fun p ↦
      (coordTwoC 0 p.1 + coordTwoC 1 p.1 + coordTwoC 0 p.2) • basisTwoC 0 +
      (β * coordTwoC 1 p.1 + Real.sin (coordTwoC 0 p.1) + coordTwoC 1 p.2) • basisTwoC 1 := by
    funext p
    rw [Function.uncurry_apply_pair, gaussianCollapseDyn_def,
      coordTwoC_apply, coordTwoC_apply, coordTwoC_apply, coordTwoC_apply]
    rfl
  rw [hfun]
  have hc0₁ : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 0 p.1) := (coordTwoC 0).differentiable.comp differentiable_fst
  have hc1₁ : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 1 p.1) := (coordTwoC 1).differentiable.comp differentiable_fst
  have hc0₂ : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 0 p.2) := (coordTwoC 0).differentiable.comp differentiable_snd
  have hc1₂ : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      coordTwoC 1 p.2) := (coordTwoC 1).differentiable.comp differentiable_snd
  exact (((hc0₁.add hc1₁).add hc0₂).smul_const (basisTwoC 0)).add
    ((((hc1₁.const_mul β).add (Real.differentiable_sin.comp hc0₁)).add hc1₂).smul_const
      (basisTwoC 1))

/-- Verification of all hypotheses of `exists_finite_steeringCost_policy` for Example 2.4.2
at $\beta = 9 / 10$, horizon $T = 3$, initial law $\mathcal{N}(0, I)$, and zero target map. -/
theorem gaussianCollapse_proposition2_1_hyps :
    let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    IsProbabilityMeasure P ∧ U.Nonempty ∧
      Measurable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 P ∧
      Measurable (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      MemLp (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map id) ∧
      (∀ t < 3, ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
        IsCompact {u ∈ U | ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ r}) ∧
      (∀ t < 3, Continuous (Function.uncurry (gaussianCollapseDyn (9 / 10) t))) ∧
      (∀ t < 3, ∃ m_t : ℝ, 0 < m_t ∧
        ∀ x : EuclideanSpace ℝ (Fin 2), ∃ u ∈ U,
          ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ m_t * (1 + ‖x‖)) := by
  dsimp only
  have hprob : IsProbabilityMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    inferInstance
  have hid_memLp : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hcompact : ∀ t < 3, ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      IsCompact {u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) |
        ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ r} := by
    intro t _ x r _
    have hcont_u : Continuous (fun u ↦ gaussianCollapseDyn (9 / 10) t x u) :=
      (continuous_gaussianCollapseDyn (9 / 10) t).comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed
        {u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) |
          ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ r} := by
      simpa only [Set.mem_univ, true_and] using isClosed_le hcont_u.norm continuous_const
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (r + ‖gaussianCollapseOptPolicy (9 / 10) t x‖)).of_isClosed_subset hclosed fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdyn_norm : ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ r := hu.2
    have hu_eq : u = gaussianCollapseDyn (9 / 10) t x u +
        gaussianCollapseOptPolicy (9 / 10) t x := by
      rw [gaussianCollapseDyn_eq_drift_add]; abel
    rw [hu_eq]
    exact (norm_add_le _ _).trans (add_le_add hdyn_norm le_rfl)
  have hgrowth : ∀ t < 3, ∃ m_t : ℝ, 0 < m_t ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∃ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖gaussianCollapseDyn (9 / 10) t x u‖ ≤ m_t * (1 + ‖x‖) := by
    intro t _
    refine ⟨1, zero_lt_one, fun x ↦ ⟨gaussianCollapseOptPolicy (9 / 10) t x, Set.mem_univ _, ?_⟩⟩
    rw [gaussianCollapseDyn_eq_drift_add, neg_add_cancel, norm_zero]
    positivity
  exact ⟨hprob, Set.univ_nonempty, measurable_id, hid_memLp, measurable_const, MemLp.zero,
    hcompact, fun t _ ↦ continuous_gaussianCollapseDyn (9 / 10) t, hgrowth⟩

/-- Explicit formula for `partialX (gaussianCollapseDyn β t) x u`. -/
theorem gaussianCollapse_partialX (β : ℝ) (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let c0 := innerSL ℝ e0
    let c1 := innerSL ℝ e1
    partialX (gaussianCollapseDyn β t) x u =
      (c0 + c1).smulRight e0 + (Real.cos (x 0) • c0 + β • c1).smulRight e1 := by
  have hfun : (fun y ↦ gaussianCollapseDyn β t y u) = fun y ↦
      ((coordTwoC 0 + coordTwoC 1) y + u 0) • basisTwoC 0 +
        ((β * coordTwoC 1 y + Real.sin (coordTwoC 0 y)) + u 1) • basisTwoC 1 := by
    funext y
    rw [gaussianCollapseDyn_def]
    simp only [add_apply, coordTwoC_apply]
    rfl
  have hd0 : HasFDerivAt (fun y ↦ ((coordTwoC 0 + coordTwoC 1) y + u 0) • basisTwoC 0)
      ((coordTwoC 0 + coordTwoC 1).smulRight (basisTwoC 0)) x :=
    ((coordTwoC 0 + coordTwoC 1).hasFDerivAt.add_const (u 0)).smul_const (basisTwoC 0)
  have hd1 : HasFDerivAt
      (fun y ↦ ((β * coordTwoC 1 y + Real.sin (coordTwoC 0 y)) + u 1) • basisTwoC 1)
      ((Real.cos (x 0) • coordTwoC 0 + β • coordTwoC 1).smulRight (basisTwoC 1)) x := by
    have hsin : HasFDerivAt (fun y ↦ Real.sin (coordTwoC 0 y))
        (Real.cos (x 0) • coordTwoC 0) x := by
      have h0 := (Real.hasDerivAt_sin (coordTwoC 0 x)).comp_hasFDerivAt x (coordTwoC 0).hasFDerivAt
      rw [coordTwoC_apply] at h0
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hlin : HasFDerivAt (fun y ↦ β * coordTwoC 1 y) (β • coordTwoC 1) x :=
      (coordTwoC 1).hasFDerivAt.const_mul β
    have hsum := (hlin.add hsin).add_const (u 1)
    convert hsum.smul_const (basisTwoC 1) using 2
    ext v
    simp [add_comm]
  rw [partialX_def, hfun]
  exact (hd0.add hd1).fderiv

/-- Explicit formula `partialU (gaussianCollapseDyn β t) x u = id` for Example 2.4.2. -/
theorem gaussianCollapse_partialU (β : ℝ) (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    partialU (gaussianCollapseDyn β t) x u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hfun : (fun v ↦ gaussianCollapseDyn β t x v) =
      fun v ↦ -gaussianCollapseOptPolicy β t x + v := by
    funext v
    exact gaussianCollapseDyn_eq_drift_add β t x v
  rw [partialU_def, hfun]
  exact ((hasFDerivAt_id (𝕜 := ℝ) u).const_add _).fderiv

/-- Explicit partial derivatives and closed-loop Jacobian matrix under
`gaussianCollapseInitPolicy` at step `t = 0`: rows `![1 / 2, 1]` and `![Real.cos (x 0), β - 1 / 2]`.
-/
theorem gaussianCollapse_closedLoopJacobian_init (β : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let c0 := innerSL ℝ e0
    let c1 := innerSL ℝ e1
    partialX (gaussianCollapseDyn β 0) x u =
      (c0 + c1).smulRight e0 + (Real.cos (x 0) • c0 + β • c1).smulRight e1 ∧
    partialU (gaussianCollapseDyn β 0) x u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    jacobianMatrix (fun y ↦ gaussianCollapseDyn β 0 y (gaussianCollapseInitPolicy 0 y)) x =
      Matrix.of ![ ![1 / 2, 1], ![Real.cos (x 0), β - 1 / 2] ] := by
  refine ⟨gaussianCollapse_partialX β 0 x u, gaussianCollapse_partialU β 0 x u, ?_⟩
  have hf : DifferentiableAt ℝ (Function.uncurry (gaussianCollapseDyn β 0))
      (x, gaussianCollapseInitPolicy 0 x) :=
    gaussianCollapseDyn_differentiable β 0 _
  have hφ : DifferentiableAt ℝ (gaussianCollapseInitPolicy 0) x := by
    change DifferentiableAt ℝ ((-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x
    exact ContinuousLinearMap.differentiableAt _
  have hfderiv : fderiv ℝ (fun y ↦ gaussianCollapseDyn β 0 y (gaussianCollapseInitPolicy 0 y)) x =
      partialX (gaussianCollapseDyn β 0) x (gaussianCollapseInitPolicy 0 x) +
        (-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [fderiv_comp_policy hf hφ, gaussianCollapse_partialU]
    have hφ_deriv : fderiv ℝ (gaussianCollapseInitPolicy 0) x =
        (-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      change fderiv ℝ ((-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x = _
      exact ContinuousLinearMap.fderiv _
    rw [hφ_deriv, ContinuousLinearMap.id_comp]
  ext i j
  rw [jacobianMatrix_apply, hfderiv, add_apply, gaussianCollapse_partialX, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply]
  change (((coordTwoC 0 + coordTwoC 1).smulRight (basisTwoC 0) +
      (Real.cos (x 0) • coordTwoC 0 + β • coordTwoC 1).smulRight (basisTwoC 1))
      (basisTwoC j)) i + ((-(2⁻¹ : ℝ)) • basisTwoC j) i = _
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, coordTwoC_apply, basisTwoC_apply]
  fin_cases i <;> fin_cases j <;> norm_num
  ring

private lemma gaussianCollapse_partialX_cont_bdd (β : ℝ) (t : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      partialX (gaussianCollapseDyn β t) p.1 p.2) ∧
    ∃ C : ℝ, ∀ x u, ‖partialX (gaussianCollapseDyn β t) x u‖ ≤ C := by
  have hsm : ∀ (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)),
      Continuous g → Continuous (fun p ↦ (g p).smulRight v) :=
    fun g v hg ↦ ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).continuous.comp hg).clm_apply continuous_const
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      partialX (gaussianCollapseDyn β t) p.1 p.2) := by
    simp_rw [gaussianCollapse_partialX β t]
    refine continuous_const.add ?_
    have hcos : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (coordTwoC 0 p.1) • coordTwoC 0 + β • coordTwoC 1) :=
      ((Real.continuous_cos.comp ((coordTwoC 0).continuous.comp continuous_fst)).smul
        continuous_const).add continuous_const
    exact (hsm _ (basisTwoC 1) hcos).congr fun p ↦ by
      rw [coordTwoC_apply]; rfl
  refine ⟨hcont, ‖(coordTwoC 0 + coordTwoC 1).smulRight (basisTwoC 0)‖ +
    (‖coordTwoC 0‖ + |β| * ‖coordTwoC 1‖) * ‖basisTwoC 1‖, fun x u ↦ ?_⟩
  rw [gaussianCollapse_partialX β t]
  change ‖(coordTwoC 0 + coordTwoC 1).smulRight (basisTwoC 0) +
      (Real.cos (x 0) • coordTwoC 0 + β • coordTwoC 1).smulRight (basisTwoC 1)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (basisTwoC 1))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg (coordTwoC 0)) (Real.abs_cos_le_one (x 0))
  · rw [norm_smul, Real.norm_eq_abs]

/-- Verification of Pontryagin differentiability, continuous and uniformly bounded partial
derivatives of `gaussianCollapseDyn (9 / 10)` and `gaussianCollapseInitPolicy`, Markov policy
admissibility, and finite steering cost at $\beta = 9 / 10$. -/
theorem gaussianCollapse_pontryagin_hyps_init :
    let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let β : ℝ := 9 / 10
    IsMarkovPolicy 3 Set.univ gaussianCollapseInitPolicy ∧
      (∀ t < 3, Differentiable ℝ (Function.uncurry (gaussianCollapseDyn β t))) ∧
      (∀ t < 3, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        partialX (gaussianCollapseDyn β t) p.1 p.2)) ∧
      (∀ t < 3, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        partialU (gaussianCollapseDyn β t) p.1 p.2)) ∧
      (∀ t < 3, ∃ C : ℝ, ∀ x u, ‖partialX (gaussianCollapseDyn β t) x u‖ ≤ C) ∧
      (∀ t < 3, ∃ C : ℝ, ∀ x u, ‖partialU (gaussianCollapseDyn β t) x u‖ ≤ C) ∧
      (∀ t < 3, Differentiable ℝ (gaussianCollapseInitPolicy t)) ∧
      (∀ t < 3, Continuous (fderiv ℝ (gaussianCollapseInitPolicy t))) ∧
      (∀ t < 3, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (gaussianCollapseInitPolicy t) x‖ ≤ C) ∧
      steeringCost P 3 (gaussianCollapseDyn β) id 0 gaussianCollapseInitPolicy < ⊤ := by
  dsimp only
  let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  let β : ℝ := 9 / 10
  have hpol : IsMarkovPolicy 3 Set.univ gaussianCollapseInitPolicy := fun _ _ ↦
    ⟨(show Continuous ((-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) from
        ContinuousLinearMap.continuous _).measurable,
      fun _ ↦ Set.mem_univ _⟩
  have hpU_cont : ∀ t < 3, Continuous
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        partialU (gaussianCollapseDyn β t) p.1 p.2) := fun t _ ↦ by
    simp_rw [gaussianCollapse_partialU β t]
    exact continuous_const
  have hpU_bdd : ∀ t < 3, ∃ C : ℝ, ∀ x u, ‖partialU (gaussianCollapseDyn β t) x u‖ ≤ C :=
    fun t _ ↦ ⟨1, fun x u ↦ by
      rw [gaussianCollapse_partialU β t]
      exact ContinuousLinearMap.norm_id_le⟩
  have hφ_fderiv : ∀ t, fderiv ℝ (gaussianCollapseInitPolicy t) =
      fun _ ↦ (-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun t ↦ by
    funext x
    change fderiv ℝ ((-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x = _
    exact ContinuousLinearMap.fderiv _
  have hφ_diff : ∀ t < 3, Differentiable ℝ (gaussianCollapseInitPolicy t) := fun _ _ ↦ by
    change Differentiable ℝ ((-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    exact ContinuousLinearMap.differentiable _
  have hstep_bd : ∀ x, ‖gaussianCollapseDyn β 0 x (gaussianCollapseInitPolicy 0 x)‖ ≤
      4 * (1 + ‖x‖) := fun x ↦ by
    have he0_norm : ‖basisTwoC 0‖ = 1 := basisTwoC_norm 0
    have he1_norm : ‖basisTwoC 1‖ = 1 := basisTwoC_norm 1
    have hx0 : |x 0| ≤ ‖x‖ := eucl2_coord_abs_le_norm x 0
    have hx1 : |x 1| ≤ ‖x‖ := eucl2_coord_abs_le_norm x 1
    have hc0 : |x 0 + x 1 + gaussianCollapseInitPolicy 0 x 0| ≤ 2 * ‖x‖ := by
      rw [gaussianCollapseInitPolicy_apply]
      calc |x 0 + x 1 + -(2⁻¹ : ℝ) * x 0|
          = |2⁻¹ * x 0 + x 1| := by ring_nf
        _ ≤ |2⁻¹ * x 0| + |x 1| := abs_add_le _ _
        _ = 2⁻¹ * |x 0| + |x 1| := by rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2⁻¹ * ‖x‖ + ‖x‖ := by linarith
        _ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]
    have hc1 : |β * x 1 + Real.sin (x 0) + gaussianCollapseInitPolicy 0 x 1| ≤ 1 + ‖x‖ := by
      rw [gaussianCollapseInitPolicy_apply]
      calc |β * x 1 + Real.sin (x 0) + -(2⁻¹ : ℝ) * x 1|
          = |(9 / 10 - 2⁻¹ : ℝ) * x 1 + Real.sin (x 0)| := by dsimp [β]; ring_nf
        _ ≤ |(9 / 10 - 2⁻¹ : ℝ) * x 1| + |Real.sin (x 0)| := abs_add_le _ _
        _ ≤ (2 / 5) * |x 1| + 1 := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            linarith [Real.abs_sin_le_one (x 0)]
        _ ≤ 1 + ‖x‖ := by linarith [abs_nonneg (x 1)]
    change ‖(x 0 + x 1 + gaussianCollapseInitPolicy 0 x 0) • basisTwoC 0 +
      (β * x 1 + Real.sin (x 0) + gaussianCollapseInitPolicy 0 x 1) • basisTwoC 1‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, he1_norm,
      mul_one, mul_one]
    linarith [norm_nonneg x]
  have hstep_meas : Measurable (fun x ↦
      gaussianCollapseDyn β 0 x (gaussianCollapseInitPolicy 0 x)) :=
    (continuous_gaussianCollapseDyn β 0).measurable.comp
      (measurable_id.prodMk (hpol.measurable (by norm_num : 0 < 3)))
  have hmemLp_roll : ∀ t ≤ 3, MemLp (fun ω ↦
      closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) t) 2 P := by
    intro t ht
    induction t with
    | zero => simpa only [closedLoopState_zero] using ProbabilityTheory.IsGaussian.memLp_two_id
    | succ t ih =>
      have iht := ih (Nat.le_of_succ_le ht)
      have hmeas_t : Measurable (fun ω ↦
          closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) t) :=
        (measurable_closedLoopState (t := t)
          (fun s _ ↦ (continuous_gaussianCollapseDyn β s).measurable)
          (fun s hs ↦ hpol.measurable (hs.trans_le (Nat.le_of_succ_le ht)))).comp measurable_id
      have hsucc : (fun ω ↦
          closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) (t + 1)) =
          fun ω ↦ gaussianCollapseDyn β 0
            (closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) t)
            (gaussianCollapseInitPolicy 0
              (closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) t)) := by
        funext ω
        rw [closedLoopState_succ]
        rfl
      rw [hsucc]
      exact memLp_two_of_linear_growth hstep_meas hstep_bd hmeas_t iht
  have hres_meas : Measurable (fun ω ↦
      closedLoopState (gaussianCollapseDyn β) gaussianCollapseInitPolicy (id ω) 3 -
        (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (id ω)) :=
    ((measurable_closedLoopState (t := 3)
      (fun s _ ↦ (continuous_gaussianCollapseDyn β s).measurable)
      (fun s hs ↦ hpol.measurable hs)).comp measurable_id).sub measurable_const
  have hcost : steeringCost P 3 (gaussianCollapseDyn β) id 0 gaussianCollapseInitPolicy < ⊤ := by
    rw [steeringCost_lt_top_iff_memLp hres_meas.aestronglyMeasurable]
    simpa only [Pi.zero_apply, sub_zero] using hmemLp_roll 3 le_rfl
  exact ⟨hpol, fun t _ ↦ gaussianCollapseDyn_differentiable β t,
    fun t _ ↦ (gaussianCollapse_partialX_cont_bdd β t).1, hpU_cont,
    fun t _ ↦ (gaussianCollapse_partialX_cont_bdd β t).2, hpU_bdd, hφ_diff,
    fun t _ ↦ by rw [hφ_fderiv t]; exact continuous_const,
    fun t _ ↦ ⟨‖(-(2⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖,
      fun _ ↦ by rw [hφ_fderiv t]⟩,
    hcost⟩

/-- Every iterate of `projectedGradientDescent` in Example 2.4.2 with step size $\alpha = 7/50$
and initial policy `gaussianCollapseInitPolicy` is a Markov policy. -/
theorem gaussianCollapse_gd_isMarkovPolicy (k : ℕ) :
    IsMarkovPolicy 3 Set.univ (projectedGradientDescent
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
      3 Set.univ (gaussianCollapseDyn (9 / 10)) id 0 (7 / 50) gaussianCollapseInitPolicy k) :=
  isMarkovPolicy_projectedGradientDescent
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
    Set.univ_nonempty isClosed_univ convex_univ id 0 (7 / 50)
    (fun t _ ↦ gaussianCollapseDyn_differentiable (9 / 10) t)
    gaussianCollapse_pontryagin_hyps_init.1 k

private lemma continuous_gaussianCollapseOptPolicy (β : ℝ) (t : ℕ) :
    Continuous (gaussianCollapseOptPolicy β t) := by
  have hfun : gaussianCollapseOptPolicy β t = fun x ↦
      (-(coordTwoC 0 x + coordTwoC 1 x)) • basisTwoC 0 +
        (-(β * coordTwoC 1 x + Real.sin (coordTwoC 0 x))) • basisTwoC 1 := by
    funext x
    rw [gaussianCollapseOptPolicy_def, coordTwoC_apply, coordTwoC_apply]
    rfl
  rw [hfun]
  exact ((((coordTwoC 0).continuous.add (coordTwoC 1).continuous).neg).smul continuous_const).add
    ((((continuous_const.mul (coordTwoC 1).continuous).add
      (Real.continuous_sin.comp (coordTwoC 0).continuous)).neg).smul continuous_const)

private lemma gaussianCollapseOptPolicy_fderiv_eq (β : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gaussianCollapseOptPolicy β t) x = -partialX (gaussianCollapseDyn β t) x 0 := by
  have hfun : gaussianCollapseOptPolicy β t = -(fun y ↦ gaussianCollapseDyn β t y 0) := by
    funext y
    have h0 := gaussianCollapseDyn_eq_drift_add β t y 0
    rw [add_zero] at h0
    change _ = -(gaussianCollapseDyn β t y 0)
    rw [h0, neg_neg]
  rw [hfun, fderiv_neg]
  rfl

/-- Zero steering cost, global optimality, bounded-derivative Pontryagin conditions, and
fixed-point optimality for `gaussianCollapseOptPolicy (9 / 10)` in Example 2.4.2. -/
theorem gaussianCollapse_zeroCost_optimal :
    let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let β : ℝ := 9 / 10
    let φ_opt := gaussianCollapseOptPolicy β
    steeringCost P 3 (gaussianCollapseDyn β) id 0 φ_opt = 0 ∧
      IsOptimalPolicy P 3 Set.univ (gaussianCollapseDyn β) id 0 φ_opt ∧
      ((∀ᵐ ω ∂P, adjointVar P 3 (gaussianCollapseDyn β) id 0 φ_opt 3 ω =
          closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) 3 -
            P[fun ω' ↦ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (id ω') |
              MeasurableSpace.comap
                (fun ω' ↦ closedLoopState (gaussianCollapseDyn β) φ_opt (id ω') (3 - 1))
                inferInstance] ω) ∧
        (∀ t ∈ Set.Ico 1 3, ∀ᵐ ω ∂P,
          P[adjointVar P 3 (gaussianCollapseDyn β) id 0 φ_opt t |
            MeasurableSpace.comap
              (fun ω' ↦ closedLoopState (gaussianCollapseDyn β) φ_opt (id ω') t)
              inferInstance] ω =
            (partialX (gaussianCollapseDyn β t)
              (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t)
              (φ_opt t (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t))).adjoint
              (adjointVar P 3 (gaussianCollapseDyn β) id 0 φ_opt (t + 1) ω)) ∧
        (∀ t < 3, ∀ᵐ ω ∂P,
          (0 : EuclideanSpace ℝ (Fin 2)) ∈
            {(partialU (gaussianCollapseDyn β t)
              (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t)
              (φ_opt t (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t))).adjoint
              (adjointVar P 3 (gaussianCollapseDyn β) id 0 φ_opt (t + 1) ω)} +
              VariationalAnalysis.convexNormalCone (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
                (φ_opt t (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t)))) ∧
      (∀ {α : ℝ}, 0 < α → ∀ t < 3, ∀ᵐ ω ∂P,
        syntheticGradientStep P 3 Set.univ (gaussianCollapseDyn β) id 0 α φ_opt t
          (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t) =
          φ_opt t (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t)) := by
  dsimp only
  let P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  let β : ℝ := 9 / 10
  let φ_opt := gaussianCollapseOptPolicy β
  have hpol : IsMarkovPolicy 3 Set.univ φ_opt := fun t _ ↦
    ⟨(continuous_gaussianCollapseOptPolicy β t).measurable, fun _ ↦ Set.mem_univ _⟩
  have hstep_zero : ∀ t x, gaussianCollapseDyn β t x (φ_opt t x) = 0 := fun t x ↦ by
    rw [gaussianCollapseDyn_eq_drift_add, neg_add_cancel]
  have hstate3 : ∀ x, closedLoopState (gaussianCollapseDyn β) φ_opt x 3 = 0 := fun x ↦ by
    rw [closedLoopState_succ, hstep_zero]
  have hcost : steeringCost P 3 (gaussianCollapseDyn β) id 0 φ_opt = 0 := by
    rw [steeringCost_def]
    have hzero : (fun ω ↦
        (‖closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) 3 -
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (id ω)‖ₑ) ^ (2 : ℕ)) =
        fun _ ↦ 0 := by
      funext ω
      rw [id_eq, hstate3 ω, Pi.zero_apply, sub_self, eNorm_zero, zero_pow (by norm_num)]
    rw [hzero, lintegral_zero, mul_zero]
  have hopt : IsOptimalPolicy P 3 Set.univ (gaussianCollapseDyn β) id 0 φ_opt :=
    ⟨hpol, by rw [hcost]; exact ENNReal.zero_lt_top, fun ψ _ ↦ by rw [hcost]; exact zero_le⟩
  have hhyps := gaussianCollapse_pontryagin_hyps_init
  have hf_diff : ∀ t < 3, Differentiable ℝ (Function.uncurry (gaussianCollapseDyn β t)) :=
    hhyps.2.1
  have hf_cX : ∀ t < 3, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      partialX (gaussianCollapseDyn β t) p.1 p.2) := hhyps.2.2.1
  have hf_cU : ∀ t < 3, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      partialU (gaussianCollapseDyn β t) p.1 p.2) := hhyps.2.2.2.1
  have hf_bX : ∀ t < 3, ∃ C : ℝ, ∀ x u, ‖partialX (gaussianCollapseDyn β t) x u‖ ≤ C :=
    hhyps.2.2.2.2.1
  have hf_bU : ∀ t < 3, ∃ C : ℝ, ∀ x u, ‖partialU (gaussianCollapseDyn β t) x u‖ ≤ C :=
    hhyps.2.2.2.2.2.1
  have hφ_diff : ∀ t < 3, Differentiable ℝ (φ_opt t) := fun t _ x ↦ by
    have hpair : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, (0 : EuclideanSpace ℝ (Fin 2)))) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have h1 : DifferentiableAt ℝ
        (Function.uncurry (gaussianCollapseDyn β t) ∘
          fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, (0 : EuclideanSpace ℝ (Fin 2)))) x :=
      (gaussianCollapseDyn_differentiable β t (x, 0)).comp x hpair
    refine h1.neg.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    have heq := gaussianCollapseDyn_eq_drift_add β t y 0
    rw [add_zero] at heq
    change _ = -(gaussianCollapseDyn β t y 0)
    rw [heq, neg_neg]
  have hφ_cont : ∀ t < 3, Continuous (fderiv ℝ (φ_opt t)) := fun t ht ↦ by
    have heq : fderiv ℝ (φ_opt t) = fun x ↦ -partialX (gaussianCollapseDyn β t) x 0 :=
      funext (gaussianCollapseOptPolicy_fderiv_eq β t)
    rw [heq]
    exact ((hf_cX t ht).comp (continuous_id.prodMk continuous_const)).neg
  have hφ_bdd : ∀ t < 3, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ_opt t) x‖ ≤ C := fun t ht ↦ by
    obtain ⟨C, hC⟩ := hf_bX t ht
    refine ⟨C, fun x ↦ ?_⟩
    rw [gaussianCollapseOptPolicy_fderiv_eq, norm_neg]
    exact hC x 0
  have hpont := pontryagin_of_bdd (n := 2) (m := 2) (T := 3) (by norm_num) convex_univ
    measurable_id measurable_const MemLp.zero hf_diff hf_cX hf_cU hf_bX hf_bU
    hφ_diff hφ_cont hφ_bdd hopt
  have hfix : ∀ {α : ℝ}, 0 < α → ∀ t < 3, ∀ᵐ ω ∂P,
      syntheticGradientStep P 3 Set.univ (gaussianCollapseDyn β) id 0 α φ_opt t
        (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t) =
        φ_opt t (closedLoopState (gaussianCollapseDyn β) φ_opt (id ω) t) := fun hα ↦
    syntheticGradientStep_fixed_ae_of_optimal_of_bdd isClosed_univ convex_univ measurable_id
      measurable_const hf_diff hf_cX hf_cU hf_bX hf_bU hφ_diff hφ_cont hφ_bdd hopt hα
  exact ⟨hcost, hopt, hpont, hfix⟩

end GaussianCollapse

end Papers.arxiv_2508_21026
