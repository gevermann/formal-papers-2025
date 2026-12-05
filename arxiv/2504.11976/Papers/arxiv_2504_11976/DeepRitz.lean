module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976 (v3),
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Quadrature.StochasticMesh
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# The Deep Ritz Method, Deterministic Overfitting, and Barakat–Bianchi Adam Schedule

This module formalizes the Deep Ritz Method (DRM) formulation, neural network trial architecture,
catastrophic unboundedness of deterministic quadrature, and stochastic gradient optimization
framework from Jamie M. Taylor and David Pardo, *Stochastic Quadrature Rules for Solving PDEs
using Neural Networks* (`arXiv:2504.11976v3`, `StochasticIntegrationFinal.tex`, Sections 2, 3, 4.3).

## Source Correspondence

- **Section 2 (`subsec.DRM`, lines 96–173)**: unit hypercube `(0, 1)^d` and `[0, 1]^d`, manufactured
  solution (`eq.exact.sol`), continuum DRM functional on `TauCeti.W1p0 volume Ω 2`, weak Dirichlet
  Poisson existence/uniqueness, Gateaux first variation matching the VPINN/WAN weak form
  (`hasDerivAt_drmContinuumLoss`, `deriv_drmContinuumLoss_zero`,
  `isWeakPoissonSolution_iff_firstVariation_zero`), exact energy-error equivalence
  (`eq.loss.equiv.error`), normalized boundary cutoff, 3-hidden-layer width-30 `tanh` `ANNChain`
  (`1951`, `1981`, `2011` params), discretized DRM loss, AD gradient inheritance, PINN vs. DRM.
- **Section 3 (`secDeterministic`, lines 171–204)**: catastrophic unboundedness from below of
  deterministic DRM quadrature over `C^∞_c(Ω)` via smooth bump functions with zero gradient at
  all quadrature nodes.
- **Section 4.3 (`subsecAdam`, lines 367–442)**: stochastic gradient covariance matrix (symmetry,
  PSD, trace = sum of component variances, unbiasedness), Barakat–Bianchi Adam variant (`alg.Adam`),
  hyperparameter schedule (`eqAdamHyperparamters`), `O(1/k)` step-size bound, and `O(1/√k)` `H¹₀`
  convergence transfer (`eq.H1.converge`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

namespace Papers.arxiv_2504_11976

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace Gradient

local notation3 "E^" d:max => EuclideanSpace ℝ (Fin d)

public section

/-! ### 1. Unit Hypercube and Manufactured Model Solution -/

private def coordCLM {d : ℕ} (i : Fin d) : E^d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma contDiff_finset_prod {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n fun _ : X ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, g i x) =
        fun x ↦ g a x * ∏ i ∈ s, g i x := funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The open unit hypercube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeOpen (d : ℕ) : Opens (E^d) where
  carrier := {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}
  is_open' := by
    have hset : {x : E^d | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin d, (coordCLM i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by ext x; simp [coordCLM]
    exact hset ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (coordCLM i).continuous

theorem coe_unitCubeOpen (d : ℕ) :
    (unitCubeOpen d : Set (E^d)) = {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp] theorem mem_unitCubeOpen_iff {d : ℕ} {x : E^d} :
    x ∈ unitCubeOpen d ↔ ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- The closed unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeClosed (d : ℕ) : Set (E^d) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCubeClosed_def (d : ℕ) :
    unitCubeClosed d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp] theorem mem_unitCubeClosed_iff {d : ℕ} {x : E^d} :
    x ∈ unitCubeClosed d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The open unit hypercube is contained in the closed unit hypercube. -/
theorem unitCubeOpen_subset_unitCubeClosed (d : ℕ) :
    (unitCubeOpen d : Set (E^d)) ⊆ unitCubeClosed d :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

/-- The closed unit hypercube `[0, 1]^d` is compact. -/
theorem isCompact_unitCubeClosed (d : ℕ) : IsCompact (unitCubeClosed d) := by
  have himg : unitCubeClosed d = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (Set.mem_univ i)⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The open unit hypercube `(0, 1)^d` is metrically bounded. -/
theorem isBounded_unitCubeOpen (d : ℕ) : Bornology.IsBounded (unitCubeOpen d : Set (E^d)) :=
  (isCompact_unitCubeClosed d).isBounded.subset (unitCubeOpen_subset_unitCubeClosed d)

/-- Geometric center `(1/2, …, 1/2)` of the unit hypercube in dimension `d`. -/
def cubeCenter (d : ℕ) : E^d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))

theorem cubeCenter_def (d : ℕ) : cubeCenter d = WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)) := by
  rfl

@[simp] theorem cubeCenter_apply (d : ℕ) (i : Fin d) : cubeCenter d i = 1 / 2 := by rfl

/-- The center `(1/2, …, 1/2)` belongs to `(0, 1)^d`. -/
theorem cubeCenter_mem_unitCubeOpen (d : ℕ) : cubeCenter d ∈ unitCubeOpen d := by
  intro i; simp only [cubeCenter_apply, Set.mem_Ioo]; norm_num

/-- The open unit hypercube `(0, 1)^d` is nonempty. -/
theorem unitCubeOpen_nonempty (d : ℕ) : (unitCubeOpen d : Set (E^d)).Nonempty :=
  ⟨cubeCenter d, cubeCenter_mem_unitCubeOpen d⟩

/-- Smooth manufactured Dirichlet solution `u*(x) = 10 (‖x - x₀‖² - 1/16) ∏ᵢ sin(π xᵢ)`. -/
def manufacturedSolution (d : ℕ) (x : E^d) : ℝ :=
  10 * (‖x - cubeCenter d‖ ^ 2 - 1 / 16) * ∏ i : Fin d, Real.sin (Real.pi * x i)

theorem manufacturedSolution_def (d : ℕ) : manufacturedSolution d = fun x ↦
    10 * (‖x - cubeCenter d‖ ^ 2 - 1 / 16) * ∏ i : Fin d, Real.sin (Real.pi * x i) := by rfl

@[simp] theorem manufacturedSolution_apply (d : ℕ) (x : E^d) : manufacturedSolution d x =
    10 * (‖x - cubeCenter d‖ ^ 2 - 1 / 16) * ∏ i : Fin d, Real.sin (Real.pi * x i) := by rfl

/-- The manufactured solution is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_manufacturedSolution (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (manufacturedSolution d) := by
  have heq : manufacturedSolution d = fun x : E^d ↦
      10 * ((∑ i : Fin d, (coordCLM i x - 1 / 2) ^ 2) - 1 / 16) *
        ∏ i : Fin d, Real.sin (Real.pi * coordCLM i x) := by
    ext x; rw [manufacturedSolution_apply, PiLp.norm_sq_eq_of_L2]
    simp [coordCLM, Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine (contDiff_const.mul ((ContDiff.sum fun i _ ↦ ?_).sub contDiff_const)).mul
    (contDiff_finset_prod Finset.univ fun i _ ↦
      Real.contDiff_sin.comp (contDiff_const.mul (coordCLM i).contDiff))
  exact ((coordCLM i).contDiff.sub contDiff_const).pow 2

/-- The manufactured solution vanishes whenever any coordinate lies in `{0, 1}`. -/
theorem manufacturedSolution_eq_zero_of_coord_boundary {d : ℕ} {x : E^d}
    (hx : ∃ i : Fin d, x i = 0 ∨ x i = 1) : manufacturedSolution d x = 0 := by
  rcases hx with ⟨i, h0 | h1⟩ <;>
    rw [manufacturedSolution_apply, Finset.prod_eq_zero (Finset.mem_univ i)]
  · ring
  · simp [h0]
  · ring
  · simp [h1]

/-- At the hypercube center `x₀`, the manufactured solution evaluates to `-5 / 8`. -/
theorem manufacturedSolution_cubeCenter (d : ℕ) :
    manufacturedSolution d (cubeCenter d) = -5 / 8 := by
  rw [manufacturedSolution_apply, sub_self, norm_zero]
  have hsin : (∏ i : Fin d, Real.sin (Real.pi * cubeCenter d i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [cubeCenter_apply, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin]; norm_num

/-! ### 2. Continuum Deep Ritz Loss, Weak Poisson Problem, and Energy-Error Equivalence -/

private lemma integrable_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ a, (∑ i ∈ s, g i a) ∂μ) = ∑ i ∈ s, ∫ a, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hg i (Finset.mem_insert_self i s))
      (integrable_finset_sum_aux s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Continuum Deep Ritz Method energy functional
`L_C(u) = ∫_Ω ((1/2) ‖∇u(x)‖² + f(x) u(x)) dx` on `W^{1,2}_0(Ω)`. -/
def drmContinuumLoss {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ)
    (u : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (E^d)), ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 +
    f x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x)

theorem drmContinuumLoss_def {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ) :
    drmContinuumLoss Ω f = fun u : TauCeti.W1p0 volume Ω 2 ↦ ∫ x in (Ω : Set (E^d)),
      ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 +
        f x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) := by rfl

@[simp] theorem drmContinuumLoss_apply {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ)
    (u : TauCeti.W1p0 volume Ω 2) :
    drmContinuumLoss Ω f u = ∫ x in (Ω : Set (E^d)),
      ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 +
        f x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) := by rfl

/-- Weak homogeneous Dirichlet Poisson formulation `∫_Ω (⟪∇u*(x), ∇v(x)⟫ + f(x) v(x)) dx = 0`
for all `v ∈ W^{1,2}_0(Ω)`, corresponding to `Δu* = f` in `Ω` with `u* = 0` on `∂Ω`. -/
def IsWeakPoissonSolution {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ)
    (uStar : TauCeti.W1p0 volume Ω 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume Ω 2, ∫ x in (Ω : Set (E^d)),
    (⟪TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ +
      f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) = 0

theorem isWeakPoissonSolution_def {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ)
    (uStar : TauCeti.W1p0 volume Ω 2) :
    IsWeakPoissonSolution Ω f uStar = ∀ v : TauCeti.W1p0 volume Ω 2, ∫ x in (Ω : Set (E^d)),
      (⟪TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ +
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) = 0 := by rfl

@[simp] theorem isWeakPoissonSolution_iff {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    {uStar : TauCeti.W1p0 volume Ω 2} :
    IsWeakPoissonSolution Ω f uStar ↔ ∀ v : TauCeti.W1p0 volume Ω 2, ∫ x in (Ω : Set (E^d)),
      (⟪TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ +
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) = 0 := by rfl

private lemma integrable_inner_gradient {d : ℕ} {Ω : Opens (E^d)}
    (u v : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (E^d))) :=
  L2.integrable_inner (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
    (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))

private lemma integrable_rhs_mul_value {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (v : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (E^d))) :=
  hf.integrable_mul (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))

private lemma drmContinuumLoss_eq_norm_add_integral {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u : TauCeti.W1p0 volume Ω 2) :
    drmContinuumLoss Ω f u = (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 +
      ∫ x in (Ω : Set (E^d)), f x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x := by
  rw [drmContinuumLoss_apply, integral_add
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq.const_mul
      (1 / 2)) (integrable_rhs_mul_value hf u), integral_const_mul,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

private lemma isWeakPoissonSolution_iff_inner {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) {uStar : TauCeti.W1p0 volume Ω 2} :
    IsWeakPoissonSolution Ω f uStar ↔ ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
        (∫ x in (Ω : Set (E^d)), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) = 0 := by
  rw [isWeakPoissonSolution_iff]
  exact forall_congr' fun v ↦ by
    rw [integral_add (integrable_inner_gradient uStar v) (integrable_rhs_mul_value hf v),
      ← L2.inner_def]

/-- At the zero function, the continuum Deep Ritz loss vanishes. -/
theorem drmContinuumLoss_zero {d : ℕ} (Ω : Opens (E^d)) (f : E^d → ℝ) :
    drmContinuumLoss Ω f 0 = 0 := by
  rw [drmContinuumLoss_apply]
  have hcoe : ((0 : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) = 0 := rfl
  have hgrad : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hval : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  rw [hcoe, hgrad, hval]
  have hae : (fun x ↦ (1 / 2 : ℝ) *
      ‖(0 : Lp (E^d) 2 (volume.restrict (Ω : Set (E^d)))) x‖ ^ 2 +
      f x * (0 : Lp ℝ 2 (volume.restrict (Ω : Set (E^d)))) x) =ᵐ[
      volume.restrict (Ω : Set (E^d))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero (E^d) 2 (volume.restrict (Ω : Set (E^d))),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (E^d)))] with x hg hv
    rw [hg, hv]; simp
  rw [integral_congr_ae hae]; simp

/-- Existence and uniqueness of the weak homogeneous Dirichlet Poisson solution in `W^{1,2}_0(Ω)`
on any bounded open set `Ω ⊆ ℝ^{n+1}` with `L²` forcing `f`. -/
theorem existsUnique_isWeakPoissonSolution {n : ℕ} {Ω : Opens (E^(n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (E^(n + 1)))) {f : E^(n + 1) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^(n + 1))))) :
    ∃! uStar : TauCeti.W1p0 volume Ω 2, IsWeakPoissonSolution Ω f uStar := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E^(n + 1))
  have hex := TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hR
    (hf.neg.toLp (-f))
  have hiff : ∀ u : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hf.neg.toLp (-f)) u ↔
        IsWeakPoissonSolution Ω f u := by
    intro u
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff, isWeakPoissonSolution_iff_inner hf]
    refine forall_congr' fun v ↦ ?_
    have hlhs := TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner
      (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2)
    have hrhs : (∫ x in (Ω : Set (E^(n + 1))),
        (hf.neg.toLp (-f)) x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) =
        -∫ x in (Ω : Set (E^(n + 1))), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hf.neg.coeFn_toLp] with x hx
      exact (congrArg (· * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) hx).trans (neg_mul _ _)
    constructor
    · intro h; linarith [hlhs.symm.trans (h.trans hrhs)]
    · intro h
      have h' : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          -∫ x in (Ω : Set (E^(n + 1))),
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by linarith
      exact hlhs.trans (h'.trans hrhs.symm)
  simpa only [hiff] using hex

/-- Exact `L²`-norm energy-error identity: `L_C(u) - L_C(uStar) = (1/2) ‖∇u - ∇uStar‖²` for every
`u ∈ W^{1,2}_0(Ω)` when `uStar` solves the weak Poisson problem. -/
theorem drmContinuumLoss_sub_eq_half_norm_grad_sub_sq {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d))))
    {uStar : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar)
    (u : TauCeti.W1p0 volume Ω 2) :
    drmContinuumLoss Ω f u - drmContinuumLoss Ω f uStar =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) -
        TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  set gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  set gs := TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2)
  have hweak := (isWeakPoissonSolution_iff_inner hf).mp huStar (u - uStar)
  have hcoe : ((u - uStar : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      (u : TauCeti.W1p volume Ω 2) - (uStar : TauCeti.W1p volume Ω 2) := rfl
  have hgrad_inner : ⟪gs, TauCeti.W1p.gradient ((u - uStar : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪gu, gs⟫_ℝ - ‖gs‖ ^ 2 := by
    have hg : TauCeti.W1p.gradient ((u - uStar : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2) = gu - gs := by rw [hcoe, TauCeti.W1p.gradient_sub]
    calc
      ⟪gs, TauCeti.W1p.gradient ((u - uStar : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪gs, gu - gs⟫_ℝ := congrArg (⟪gs, ·⟫_ℝ) hg
      _ = ⟪gs, gu⟫_ℝ - ⟪gs, gs⟫_ℝ := inner_sub_right gs gu gs
      _ = ⟪gu, gs⟫_ℝ - ‖gs‖ ^ 2 :=
        congrArg₂ (· - ·) (real_inner_comm gu gs) (real_inner_self_eq_norm_sq gs)
  have hval_sub : (∫ x in (Ω : Set (E^d)),
      f x * TauCeti.W1p.value ((u - uStar : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2) x) =
      (∫ x in (Ω : Set (E^d)), f x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) -
      (∫ x in (Ω : Set (E^d)), f x * TauCeti.W1p.value (uStar : TauCeti.W1p volume Ω 2) x) := by
    rw [hcoe, ← integral_sub (integrable_rhs_mul_value hf u) (integrable_rhs_mul_value hf uStar)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_sub_ae (u : TauCeti.W1p volume Ω 2)
      (uStar : TauCeti.W1p volume Ω 2)] with x hx
    simp only [Pi.sub_apply] at hx; rw [hx, mul_sub]
  have hweak' := (congrArg₂ (· + ·) hgrad_inner hval_sub).symm.trans hweak
  linarith [drmContinuumLoss_eq_norm_add_integral hf u,
    drmContinuumLoss_eq_norm_add_integral hf uStar, norm_sub_sq_real gu gs, hweak']

/-- Exact integral energy-error identity:
`L_C(u) - L_C(uStar) = (1/2) ∫_Ω ‖∇u(x) - ∇uStar(x)‖² dx` for every `u ∈ W^{1,2}_0(Ω)`. -/
theorem drmContinuumLoss_sub_eq_half_grad_error_sq {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d))))
    {uStar : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar)
    (u : TauCeti.W1p0 volume Ω 2) :
    drmContinuumLoss Ω f u - drmContinuumLoss Ω f uStar =
      (1 / 2 : ℝ) * ∫ x in (Ω : Set (E^d)),
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x -
          TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  rw [drmContinuumLoss_sub_eq_half_norm_grad_sub_sq hf huStar u]; congr 1
  have hsub : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) -
      TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient ((u : TauCeti.W1p volume Ω 2) - (uStar : TauCeti.W1p volume Ω 2)) :=
    (TauCeti.W1p.gradient_sub _ _).symm
  rw [hsub, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
    (TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2))] with x hx
  rw [← hsub, hx, Pi.sub_apply]

/-- Every weak Poisson solution globally minimizes `drmContinuumLoss` on `W^{1,2}_0(Ω)`. -/
theorem drmContinuumLoss_le_of_isWeakPoissonSolution {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d))))
    {uStar : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar)
    (u : TauCeti.W1p0 volume Ω 2) :
    drmContinuumLoss Ω f uStar ≤ drmContinuumLoss Ω f u := by
  have h := drmContinuumLoss_sub_eq_half_norm_grad_sub_sq hf huStar u
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) -
      TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2)‖ ^ 2 := by positivity
  linarith

/-- On a bounded open set in dimension `n + 1`, `L_C(u) = L_C(uStar)` holds iff `u = uStar`. -/
theorem drmContinuumLoss_eq_min_iff {n : ℕ} {Ω : Opens (E^(n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (E^(n + 1)))) {f : E^(n + 1) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^(n + 1)))))
    {uStar u : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar) :
    drmContinuumLoss Ω f u = drmContinuumLoss Ω f uStar ↔ u = uStar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := drmContinuumLoss_sub_eq_half_norm_grad_sub_sq hf huStar u
  rw [heq, sub_self] at hdiff
  have hnorm0 : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) -
      TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2)‖ = 0 := by
    nlinarith [norm_nonneg (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) -
      TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2))]
  have hgrad_eq : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2) :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hu : IsWeakPoissonSolution Ω f u := by
    rw [isWeakPoissonSolution_iff_inner hf, hgrad_eq]
    exact (isWeakPoissonSolution_iff_inner hf).mp huStar
  exact (existsUnique_isWeakPoissonSolution hΩ hf).unique hu huStar

/-- At the weak Poisson solution `uStar`, the minimum loss equals `-(1/2) ‖∇uStar‖²`. -/
theorem drmContinuumLoss_eq_neg_half_norm_grad_sq {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d))))
    {uStar : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar) :
    drmContinuumLoss Ω f uStar =
      -(1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (uStar : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have hself := (isWeakPoissonSolution_iff_inner hf).mp huStar uStar
  rw [real_inner_self_eq_norm_sq] at hself
  rw [drmContinuumLoss_eq_norm_add_integral hf uStar]; linarith

/-- Any nonzero weak Poisson solution on a bounded open set in `ℝ^{n+1}` has `L_C(uStar) < 0`. -/
theorem drmContinuumLoss_neg_of_ne_zero {n : ℕ} {Ω : Opens (E^(n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (E^(n + 1)))) {f : E^(n + 1) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^(n + 1)))))
    {uStar : TauCeti.W1p0 volume Ω 2} (huStar : IsWeakPoissonSolution Ω f uStar)
    (hne : uStar ≠ 0) : drmContinuumLoss Ω f uStar < 0 := by
  have hle := drmContinuumLoss_le_of_isWeakPoissonSolution hf huStar 0
  have hneq : drmContinuumLoss Ω f uStar ≠ drmContinuumLoss Ω f 0 :=
    fun heq ↦ hne ((drmContinuumLoss_eq_min_iff hΩ hf huStar).mp heq.symm).symm
  rw [drmContinuumLoss_zero] at hle hneq
  exact lt_of_le_of_ne hle hneq

section
open TauCeti
private lemma norm_add_smul_sq_real {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) (t : ℝ) : ‖a + t • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (t * ⟪a, b⟫_ℝ) + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma integral_rhs_mul_value_add_smul {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u φ : W1p0 volume Ω 2) (t : ℝ) :
    (∫ x in (Ω : Set (E^d)), f x * W1p.value ((u + t • φ : W1p0 volume Ω 2) : W1p volume Ω 2) x) =
      (∫ x in (Ω : Set (E^d)), f x * W1p.value (u : W1p volume Ω 2) x) +
      t * ∫ x in (Ω : Set (E^d)), f x * W1p.value (φ : W1p volume Ω 2) x := by
  rw [← integral_const_mul, ← integral_add (integrable_rhs_mul_value hf u)
    ((integrable_rhs_mul_value hf φ).const_mul t)]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_ae (u : W1p volume Ω 2) (t • (φ : W1p volume Ω 2)),
    W1p.value_smul_ae t (φ : W1p volume Ω 2)] with x ha hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs
  exact (congrArg (f x * ·) (ha.trans (congrArg (_ + ·) hs))).trans (by ring)

private lemma drmContinuumLoss_add_smul {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u φ : W1p0 volume Ω 2) (t : ℝ) :
    drmContinuumLoss Ω f (u + t • φ) = drmContinuumLoss Ω f u +
      t * (⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ +
        ∫ x in (Ω : Set (E^d)), f x * W1p.value (φ : W1p volume Ω 2) x) +
      ((1 / 2 : ℝ) * ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2) * (t * t) := by
  have hg := (congrArg (‖·‖ ^ 2) ((W1p.gradient_add (u : W1p volume Ω 2)
    (t • (φ : W1p volume Ω 2))).trans (congrArg (_ + ·)
    (W1p.gradient_smul t (φ : W1p volume Ω 2))))).trans (norm_add_smul_sq_real _ _ t)
  rw [(drmContinuumLoss_eq_norm_add_integral hf (u + t • φ)).trans (congrArg₂ (· + ·)
    (congrArg ((1 / 2 : ℝ) * ·) hg) (integral_rhs_mul_value_add_smul hf u φ t)),
    drmContinuumLoss_eq_norm_add_integral hf u]; ring

/-- First variation of `L_C` along `φ ∈ W^{1,2}_0(Ω)` equals the VPINN/WAN weak-form integral. -/
theorem hasDerivAt_drmContinuumLoss {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u φ : W1p0 volume Ω 2) :
    HasDerivAt (fun t : ℝ ↦ drmContinuumLoss Ω f (u + t • φ))
      (∫ x in (Ω : Set (E^d)), (⟪W1p.gradient (u : W1p volume Ω 2) x,
        W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ + W1p.value (φ : W1p volume Ω 2) x * f x)) 0 := by
  have hc₁ := (congrArg (· + _) (L2.inner_def (W1p.gradient (u : W1p volume Ω 2))
    (W1p.gradient (φ : W1p volume Ω 2)))).trans
    (integral_add (integrable_inner_gradient u φ) (integrable_rhs_mul_value hf φ)).symm
  simp_rw [mul_comm (W1p.value _ _) (f _)]; rw [funext (drmContinuumLoss_add_smul hf u φ), ← hc₁]
  exact (((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id' (0 : ℝ)).mul_const _)).add
    (HasDerivAt.const_mul _ ((hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_id' (0 : ℝ))))).congr_deriv (by ring)

/-- The first variation `d/dt|_{t=0} L_C(u + t • φ)` equals the VPINN/WAN weak-form integral. -/
theorem deriv_drmContinuumLoss_zero {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u φ : W1p0 volume Ω 2) :
    deriv (fun t : ℝ ↦ drmContinuumLoss Ω f (u + t • φ)) 0 = ∫ x in (Ω : Set (E^d)),
      (⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ +
        W1p.value (φ : W1p volume Ω 2) x * f x) :=
  (hasDerivAt_drmContinuumLoss hf u φ).deriv

/-- `u ∈ W^{1,2}_0(Ω)` is a weak Poisson solution iff every first variation of `L_C` vanishes. -/
theorem isWeakPoissonSolution_iff_firstVariation_zero {d : ℕ} {Ω : Opens (E^d)} {f : E^d → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E^d)))) (u : W1p0 volume Ω 2) :
    IsWeakPoissonSolution Ω f u ↔ ∀ φ : W1p0 volume Ω 2,
      deriv (fun t : ℝ ↦ drmContinuumLoss Ω f (u + t • φ)) 0 = 0 := by
  rw [isWeakPoissonSolution_iff]
  exact forall_congr' fun φ ↦ by rw [deriv_drmContinuumLoss_zero hf u φ]; simp_rw [mul_comm (f _)]
end

/-! ### 3. Boundary Cutoff Function, Exact `H¹₀` Normalization, and Trial Network Architecture -/

/-- Unnormalized polynomial Dirichlet cutoff `∏ᵢ xᵢ (1 - xᵢ)` on `[0, 1]^d`. -/
def cutoffPoly (d : ℕ) (x : E^d) : ℝ := ∏ i : Fin d, x i * (1 - x i)

theorem cutoffPoly_def (d : ℕ) : cutoffPoly d = fun x ↦ ∏ i : Fin d, x i * (1 - x i) := by rfl

@[simp] theorem cutoffPoly_apply (d : ℕ) (x : E^d) :
    cutoffPoly d x = ∏ i : Fin d, x i * (1 - x i) := by rfl

/-- The polynomial cutoff `cutoffPoly d` is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_cutoffPoly (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffPoly d) :=
  contDiff_finset_prod Finset.univ fun i _ ↦
    (coordCLM i).contDiff.mul (contDiff_const.sub (coordCLM i).contDiff)

/-- The polynomial cutoff vanishes whenever any coordinate lies in `{0, 1}`. -/
theorem cutoffPoly_eq_zero_of_coord_boundary {d : ℕ} {x : E^d}
    (hx : ∃ i : Fin d, x i = 0 ∨ x i = 1) : cutoffPoly d x = 0 := by
  rcases hx with ⟨i, h0 | h1⟩ <;> rw [cutoffPoly_apply]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1])

private lemma hasFDerivAt_finset_prod_real {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have hmul := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y ↦ ∏ i ∈ insert a s, g i y) =
        ((g a) * fun y ↦ ∏ i ∈ s, g i y) := by ext y; simp [Finset.prod_insert ha]
    rw [hfun]
    refine hmul.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm)), mul_smul]

private lemma hasGradientAt_cutoffPoly (d : ℕ) (x : E^d) :
    HasGradientAt (cutoffPoly d)
      (WithLp.toLp 2 fun i : Fin d ↦
        (1 - 2 * x i) * ∏ j ∈ Finset.univ.erase i, x j * (1 - x j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, cutoffPoly_def]
  have hfderiv := hasFDerivAt_finset_prod_real (Finset.univ : Finset (Fin d))
    (g := fun i (y : E^d) ↦ y i * (1 - y i))
    (g' := fun i ↦ (1 - 2 * x i) • coordCLM i) (x := x) fun i _ ↦ by
      have h1d : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x i) (x i) :=
        ((hasDerivAt_id' (x i)).mul ((hasDerivAt_const (x i) (1 : ℝ)).sub
          (hasDerivAt_id' (x i)))).congr_deriv (by dsimp; ring)
      exact h1d.comp_hasFDerivAt x (coordCLM i).hasFDerivAt
  refine hfderiv.congr_fderiv ?_
  ext v
  have hc : ∀ (j : Fin d) (w : E^d), coordCLM j w = w j := fun _ _ ↦ rfl
  simp only [sum_apply, smul_apply, hc, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∏ j ∈ Finset.univ.erase i, x j * (1 - x j)) * ((1 - 2 * x i) * v i) =
    v i * ((1 - 2 * x i) * ∏ j ∈ Finset.univ.erase i, x j * (1 - x j))
  ring

private lemma integral_Ioo_one_sub_two_mul_sq :
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - 2 * t) ^ 2 = 1 / 3 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - 2 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3) ((1 - 2 * t) ^ 2) t :=
    fun t _ ↦ (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add
      ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ))).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ ↦ (1 - 2 * t) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num

private lemma integral_Ioo_mul_one_sub_sq :
    ∫ t in Set.Ioo (0 : ℝ) 1, (t * (1 - t)) ^ 2 = 1 / 30 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5) ((t * (1 - t)) ^ 2) t :=
    fun t _ ↦ ((((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 4 t).div_const 2)).add
      ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ ↦ (t * (1 - t)) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num

private lemma integral_unitCubeOpen_prod (d : ℕ) (g : Fin d → ℝ → ℝ) :
    (∫ x in (unitCubeOpen d : Set (E^d)), ∏ j : Fin d, g j (x j)) =
      ∏ j : Fin d, ∫ t in Set.Ioo (0 : ℝ) 1, g j t := by
  let fLp : E^d → (Fin d → ℝ) := WithLp.ofLp
  have hpre : (unitCubeOpen d : Set (E^d)) =
      fLp ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) :=
    Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
  have hmp : MeasurePreserving fLp volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding fLp :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [hpre]
  calc
    (∫ x in fLp ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1), ∏ j : Fin d, g j (fLp x j)) =
        ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1), ∏ j : Fin d, g j (y j) :=
      hmp.setIntegral_preimage_emb hemb (fun y : Fin d → ℝ ↦ ∏ j : Fin d, g j (y j)) _
    _ = ∏ j : Fin d, ∫ t in Set.Ioo (0 : ℝ) 1, g j t := by
      rw [volume_pi, Measure.restrict_pi_pi]; exact MeasureTheory.integral_fintype_prod_eq_prod g

/-- Exact `H¹₀`-seminorm squared of `cutoffPoly d` on `(0, 1)^d`: `d / (3 · 30^{d - 1})`. -/
theorem integral_norm_gradient_cutoffPoly_sq (d : ℕ) :
    (∫ x in (unitCubeOpen d : Set (E^d)), ‖∇ (cutoffPoly d) x‖ ^ 2) =
      (d : ℝ) / (3 * (30 : ℝ) ^ (d - 1)) := by
  have hpt : ∀ x : E^d, ‖∇ (cutoffPoly d) x‖ ^ 2 =
      ∑ i : Fin d, ∏ j : Fin d,
        (if j = i then (1 - 2 * x j) ^ 2 else (x j * (1 - x j)) ^ 2) := fun x ↦ by
    rw [(hasGradientAt_cutoffPoly d x).gradient, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    change ((1 - 2 * x i) * ∏ j ∈ Finset.univ.erase i, x j * (1 - x j)) ^ 2 = _
    rw [mul_pow, ← Finset.prod_pow]; symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ if j = i then (1 - 2 * x j) ^ 2 else (x j * (1 - x j)) ^ 2) (Finset.mem_univ i)]
    simp only [↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim ((Finset.ne_of_mem_erase hj) h)
  simp_rw [hpt]
  have hint : ∀ i : Fin d, IntegrableOn
      (fun x : E^d ↦ ∏ j : Fin d, (if j = i then (1 - 2 * x j) ^ 2 else (x j * (1 - x j)) ^ 2))
      (unitCubeOpen d : Set (E^d)) volume := fun i ↦ by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E^d ↦
        ∏ j : Fin d, (if j = i then (1 - 2 * x j) ^ 2 else (x j * (1 - x j)) ^ 2)) :=
      contDiff_finset_prod Finset.univ fun j _ ↦ by
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte]
          exact (contDiff_const.sub (contDiff_const.mul (coordCLM i).contDiff)).pow 2
        · simp only [hji, ↓reduceIte]
          exact ((coordCLM j).contDiff.mul (contDiff_const.sub (coordCLM j).contDiff)).pow 2
    exact (hcd.continuous.continuousOn.integrableOn_compact (isCompact_unitCubeClosed d)).mono_set
      (unitCubeOpen_subset_unitCubeClosed d)
  rw [integral_finset_sum_aux Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin d,
      (∫ x in (unitCubeOpen d : Set (E^d)),
        ∏ j : Fin d, (if j = i then (1 - 2 * x j) ^ 2 else (x j * (1 - x j)) ^ 2)) =
      1 / (3 * (30 : ℝ) ^ (d - 1)) := fun i ↦ by
    rw [integral_unitCubeOpen_prod d
      (fun j t ↦ if j = i then (1 - 2 * t) ^ 2 else (t * (1 - t)) ^ 2),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, integral_Ioo_one_sub_two_mul_sq]
    have herase : (∏ x ∈ Finset.univ.erase i,
        ∫ t in Set.Ioo (0 : ℝ) 1, (if x = i then (1 - 2 * t) ^ 2 else (t * (1 - t)) ^ 2)) =
        1 / (30 : ℝ) ^ (d - 1) := by
      calc
        _ = ∏ _x ∈ Finset.univ.erase i, (1 / 30 : ℝ) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            simp only [hne, ↓reduceIte, integral_Ioo_mul_one_sub_sq]
        _ = (1 / 30 : ℝ) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        _ = 1 / (30 : ℝ) ^ (d - 1) := one_div_pow (30 : ℝ) (d - 1)
    rw [herase, one_div_mul_one_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Dimension-dependent cutoff normalization constant `c_d = √(3 · 30^{d - 1} / d)`. -/
def cutoffNormConst (d : ℕ) : ℝ := Real.sqrt ((3 * (30 : ℝ) ^ (d - 1)) / (d : ℝ))

theorem cutoffNormConst_def (d : ℕ) :
    cutoffNormConst d = Real.sqrt ((3 * (30 : ℝ) ^ (d - 1)) / (d : ℝ)) := by rfl

/-- For `d ≥ 1`, `cutoffNormConst d` is strictly positive. -/
theorem cutoffNormConst_pos {d : ℕ} (hd : 0 < d) : 0 < cutoffNormConst d := by
  rw [cutoffNormConst_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- For `d ≥ 1`, `x ↦ cutoffNormConst d * cutoffPoly d x` has unit `H¹₀`-seminorm squared on
`(0, 1)^d`. -/
theorem integral_norm_gradient_normalizedCutoff_sq {d : ℕ} (hd : 0 < d) :
    (∫ x in (unitCubeOpen d : Set (E^d)),
      ‖∇ (fun y ↦ cutoffNormConst d * cutoffPoly d y) x‖ ^ 2) = 1 := by
  have hpt : ∀ x : E^d, ‖∇ (fun y ↦ cutoffNormConst d * cutoffPoly d y) x‖ ^ 2 =
      cutoffNormConst d ^ 2 * ‖∇ (cutoffPoly d) x‖ ^ 2 := fun x ↦ by
    change ‖∇ (cutoffNormConst d • cutoffPoly d) x‖ ^ 2 = _
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  simp_rw [hpt, integral_const_mul, integral_norm_gradient_cutoffPoly_sq]
  rw [cutoffNormConst_def, Real.sq_sqrt (by positivity)]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h30 : (3 : ℝ) * (30 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  field_simp

/-- The 3-hidden-layer width-30 feed-forward neural network chain `ℝ^d → ℝ^{30} → ℝ^{30} →
ℝ^{30} → ℝ¹` employed for Deep Ritz trial functions. -/
def drmThreeHiddenChain (d : ℕ) (L1 : NeuralNetwork.AffineLayer d 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    NeuralNetwork.ANNChain d 1 := .cons L1 (.cons L2 (.cons L3 (.single L4)))

theorem drmThreeHiddenChain_def (d : ℕ) (L1 : NeuralNetwork.AffineLayer d 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    drmThreeHiddenChain d L1 L2 L3 L4 = .cons L1 (.cons L2 (.cons L3 (.single L4))) := by rfl

/-- `drmThreeHiddenChain` has 3 hidden layers of width 30 (`hiddenDim = [30, 30, 30]`). -/
@[simp] theorem hiddenDim_drmThreeHiddenChain (d : ℕ) (L1 : NeuralNetwork.AffineLayer d 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    (drmThreeHiddenChain d L1 L2 L3 L4).hiddenDim = [30, 30, 30] := by
  simp [drmThreeHiddenChain_def, NeuralNetwork.ANNChain.hiddenDim_cons,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_single]

/-- General trainable parameter count `30 * d + 1921` of `drmThreeHiddenChain d`. -/
@[simp] theorem paramCount_drmThreeHiddenChain (d : ℕ) (L1 : NeuralNetwork.AffineLayer d 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    (drmThreeHiddenChain d L1 L2 L3 L4).paramCount = 30 * d + 1921 := by
  simp only [drmThreeHiddenChain_def, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]; ring

/-- In 1D, the 3-hidden-layer width-30 Deep Ritz network has `1951` trainable parameters. -/
theorem paramCount_drmThreeHiddenChain_one (L1 : NeuralNetwork.AffineLayer 1 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    (drmThreeHiddenChain 1 L1 L2 L3 L4).paramCount = 1951 := by simp

/-- In 2D, the 3-hidden-layer width-30 Deep Ritz network has `1981` trainable parameters. -/
theorem paramCount_drmThreeHiddenChain_two (L1 : NeuralNetwork.AffineLayer 2 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    (drmThreeHiddenChain 2 L1 L2 L3 L4).paramCount = 1981 := by simp

/-- In 3D, the 3-hidden-layer width-30 Deep Ritz network has `2011` trainable parameters. -/
theorem paramCount_drmThreeHiddenChain_three (L1 : NeuralNetwork.AffineLayer 3 30)
    (L2 L3 : NeuralNetwork.AffineLayer 30 30) (L4 : NeuralNetwork.AffineLayer 30 1) :
    (drmThreeHiddenChain 3 L1 L2 L3 L4).paramCount = 2011 := by simp

/-- Uncut scalar `tanh` neural network realization `ũ(x; θ)` on `ℝ^d`. -/
def drmRawNet (d : ℕ) (c : NeuralNetwork.ANNChain d 1) (x : E^d) : ℝ :=
  c.realize Real.tanh x.ofLp 0

theorem drmRawNet_def (d : ℕ) (c : NeuralNetwork.ANNChain d 1) :
    drmRawNet d c = fun x ↦ c.realize Real.tanh x.ofLp 0 := by rfl

@[simp] theorem drmRawNet_apply (d : ℕ) (c : NeuralNetwork.ANNChain d 1) (x : E^d) :
    drmRawNet d c x = c.realize Real.tanh x.ofLp 0 := by rfl

/-- Boundary-enforced Deep Ritz trial network `u(x; θ) = ũ(x; θ) (c_d ∏ᵢ xᵢ (1 - xᵢ))`. -/
def drmTrialNet (d : ℕ) (c : NeuralNetwork.ANNChain d 1) (x : E^d) : ℝ :=
  drmRawNet d c x * (cutoffNormConst d * cutoffPoly d x)

theorem drmTrialNet_def (d : ℕ) (c : NeuralNetwork.ANNChain d 1) :
    drmTrialNet d c = fun x ↦ drmRawNet d c x * (cutoffNormConst d * cutoffPoly d x) := by rfl

@[simp] theorem drmTrialNet_apply (d : ℕ) (c : NeuralNetwork.ANNChain d 1) (x : E^d) :
    drmTrialNet d c x = drmRawNet d c x * (cutoffNormConst d * cutoffPoly d x) := by rfl

/-- Every `tanh` Deep Ritz trial network `drmTrialNet d c` is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_drmTrialNet (d : ℕ) (c : NeuralNetwork.ANNChain d 1) :
    ContDiff ℝ (⊤ : ℕ∞) (drmTrialNet d c) := by
  rw [drmTrialNet_def, drmRawNet_def]
  have hraw : ContDiff ℝ (⊤ : ℕ∞) (fun x : E^d ↦ c.realize Real.tanh x.ofLp 0) :=
    (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((c.contDiff_realize NeuralNetwork.contDiff_tanh).comp
        (EuclideanSpace.equiv (Fin d) ℝ).contDiff)
  exact hraw.mul (contDiff_const.mul (contDiff_cutoffPoly d))

/-- Every `drmTrialNet d c` vanishes on all faces `xᵢ ∈ {0, 1}` of `[0, 1]^d`. -/
theorem drmTrialNet_eq_zero_of_coord_boundary {d : ℕ} (c : NeuralNetwork.ANNChain d 1)
    {x : E^d} (hx : ∃ i : Fin d, x i = 0 ∨ x i = 1) : drmTrialNet d c x = 0 := by
  rw [drmTrialNet_apply, cutoffPoly_eq_zero_of_coord_boundary hx, mul_zero, mul_zero]

/-! ### 4. Discretized Loss, Gradient Quadrature Inheritance, and Interpolation Property -/

/-- Pointwise Deep Ritz integrand `(1/2) ‖fderiv ℝ u x‖² + f(x) u(x)` at `x ∈ ℝ^d`. -/
def drmPointwiseIntegrand {d : ℕ} (f u : E^d → ℝ) (x : E^d) : ℝ :=
  (1 / 2 : ℝ) * ‖fderiv ℝ u x‖ ^ 2 + f x * u x

theorem drmPointwiseIntegrand_def {d : ℕ} (f u : E^d → ℝ) :
    drmPointwiseIntegrand f u = fun x ↦ (1 / 2 : ℝ) * ‖fderiv ℝ u x‖ ^ 2 + f x * u x := by rfl

@[simp] theorem drmPointwiseIntegrand_apply {d : ℕ} (f u : E^d → ℝ) (x : E^d) :
    drmPointwiseIntegrand f u x = (1 / 2 : ℝ) * ‖fderiv ℝ u x‖ ^ 2 + f x * u x := by rfl

/-- By Riesz duality, `drmPointwiseIntegrand` equals `(1/2) ‖∇u(x)‖² + f(x) u(x)`. -/
theorem drmPointwiseIntegrand_eq_gradient {d : ℕ} (f u : E^d → ℝ) (x : E^d) :
    drmPointwiseIntegrand f u x = (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2 + f x * u x := by
  rw [drmPointwiseIntegrand_apply, TauCeti.norm_gradient_eq_norm_fderiv]

/-- Quadrature-discretized Deep Ritz loss `L(θ; ξ) = ξ.eval (drmPointwiseIntegrand f (u θ))`. -/
def drmDiscreteLoss {d J : ℕ} {Θ : Type*} (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J) : ℝ :=
  ξ.eval (drmPointwiseIntegrand f (u θ))

theorem drmDiscreteLoss_def {d J : ℕ} {Θ : Type*} (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J) :
    drmDiscreteLoss f u θ ξ = ξ.eval (drmPointwiseIntegrand f (u θ)) := by rfl

@[simp] theorem drmDiscreteLoss_apply {d J : ℕ} {Θ : Type*} (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J) :
    drmDiscreteLoss f u θ ξ = ξ.eval (drmPointwiseIntegrand f (u θ)) := by rfl

/-- Explicit nodal sum expansion of `drmDiscreteLoss`. -/
theorem drmDiscreteLoss_eq_sum {d J : ℕ} {Θ : Type*} (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J) :
    drmDiscreteLoss f u θ ξ =
      ∑ j : Fin J, ξ.weights j * drmPointwiseIntegrand f (u θ) (ξ.nodes j) := by
  rw [drmDiscreteLoss_apply, Quadrature.QuadratureRule.eval_def]

/-- Automatic-differentiation quadrature inheritance (`HasFDerivAt` form). -/
theorem hasFDerivAt_drmDiscreteLoss {d J : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J) {D : Fin J → Θ →L[ℝ] ℝ}
    (hD : ∀ j : Fin J,
      HasFDerivAt (fun θ' ↦ drmPointwiseIntegrand f (u θ') (ξ.nodes j)) (D j) θ) :
    HasFDerivAt (fun θ' ↦ drmDiscreteLoss f u θ' ξ) (∑ j : Fin J, ξ.weights j • D j) θ := by
  have heq : (fun θ' ↦ drmDiscreteLoss f u θ' ξ) =
      ∑ j : Fin J, fun θ' ↦ ξ.weights j • drmPointwiseIntegrand f (u θ') (ξ.nodes j) := by
    ext θ'; simp [drmDiscreteLoss_apply, Quadrature.QuadratureRule.eval_def, Finset.sum_apply]
  rw [heq]
  exact HasFDerivAt.sum fun j _ ↦ (hD j).const_smul (ξ.weights j)

/-- Automatic-differentiation quadrature inheritance (`fderiv` form). -/
theorem fderiv_drmDiscreteLoss {d J : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (f : E^d → ℝ) (u : Θ → E^d → ℝ)
    (θ : Θ) (ξ : Quadrature.QuadratureRule d J)
    (hdiff : ∀ j : Fin J,
      DifferentiableAt ℝ (fun θ' ↦ drmPointwiseIntegrand f (u θ') (ξ.nodes j)) θ) :
    fderiv ℝ (fun θ' ↦ drmDiscreteLoss f u θ' ξ) θ =
      ∑ j : Fin J, ξ.weights j •
        fderiv ℝ (fun θ' ↦ drmPointwiseIntegrand f (u θ') (ξ.nodes j)) θ :=
  (hasFDerivAt_drmDiscreteLoss f u θ ξ fun j ↦ (hdiff j).hasFDerivAt).fderiv

/-- Interpolation property for a family of loss summands: a single `θStar` minimizes every `f_i`. -/
def HasInterpolationProperty {ι Θ : Type*} (lossTerm : ι → Θ → ℝ) : Prop :=
  ∃ θStar : Θ, ∀ i : ι, ∀ θ : Θ, lossTerm i θStar ≤ lossTerm i θ

theorem hasInterpolationProperty_def {ι Θ : Type*} (lossTerm : ι → Θ → ℝ) :
    HasInterpolationProperty lossTerm =
      ∃ θStar : Θ, ∀ i : ι, ∀ θ : Θ, lossTerm i θStar ≤ lossTerm i θ := by rfl

@[simp] theorem hasInterpolationProperty_iff {ι Θ : Type*} {lossTerm : ι → Θ → ℝ} :
    HasInterpolationProperty lossTerm ↔
      ∃ θStar : Θ, ∀ i : ι, ∀ θ : Θ, lossTerm i θStar ≤ lossTerm i θ := by rfl

/-- Global finite-sum minimization from `HasInterpolationProperty`. -/
theorem exists_sum_min_of_hasInterpolationProperty {ι Θ : Type*} [Fintype ι]
    {lossTerm : ι → Θ → ℝ} (h : HasInterpolationProperty lossTerm) :
    ∃ θStar : Θ, ∀ θ : Θ, ∑ i : ι, lossTerm i θStar ≤ ∑ i : ι, lossTerm i θ := by
  rcases h with ⟨θStar, hθ⟩
  exact ⟨θStar, fun θ ↦ Finset.sum_le_sum fun i _ ↦ hθ i θ⟩

/-- Squared-residual PINN collocation summands satisfy `HasInterpolationProperty` whenever an
exact collocation solution exists in the trial family. -/
theorem hasInterpolationProperty_pinnResidualSq {ι Θ X Y W : Type*}
    [SeminormedAddCommGroup W] (D : (X → Y) → X → W) (rhs : X → W) (pts : ι → X)
    (u : Θ → X → Y) (hexact : ∃ θStar : Θ, ∀ i : ι, D (u θStar) (pts i) = rhs (pts i)) :
    HasInterpolationProperty
      (fun i θ ↦ ‖NeuralNetwork.physicsResidual D rhs (u θ) (pts i)‖ ^ 2) := by
  rcases hexact with ⟨θStar, hθ⟩
  refine ⟨θStar, fun i θ ↦ ?_⟩
  dsimp only
  rw [NeuralNetwork.physicsResidual_apply, hθ i, sub_self, norm_zero, zero_pow (by decide)]
  positivity

/-! ### 5. Catastrophic Unboundedness of Deterministic DRM Quadrature -/

/-- Exact evaluation of a smooth bump trial function in `C^∞_c(Ω)` isolating node `p = ξ.nodes j₀`
from all distinct quadrature nodes and having zero Fréchet derivative at every quadrature node. -/
theorem exists_smooth_compactSupport_drmDiscreteLoss_eq {d J : ℕ} {Ω : Set (E^d)}
    (hΩ : IsOpen Ω) (f : E^d → ℝ) (ξ : Quadrature.QuadratureRule d J)
    (hsupp : ξ.SupportedIn Ω) (j₀ : Fin J) (A : ℝ) :
    ∃ φ : E^d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      (∀ j : Fin J, fderiv ℝ φ (ξ.nodes j) = 0) ∧
      ξ.eval (drmPointwiseIntegrand f φ) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ ξ.nodes j = ξ.nodes j₀), ξ.weights j) *
          f (ξ.nodes j₀) * A := by
  classical
  let p : E^d := ξ.nodes j₀
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ p (hsupp j₀)
  let R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hR₀_pos
  have hR₁_sub : Metric.closedBall p R₁ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
  let S : Finset (Fin J) := Finset.univ.filter (fun j ↦ ξ.nodes j ≠ p)
  let R : ℝ :=
    if hS : S.Nonempty then min R₁ (S.inf' hS (fun j ↦ dist (ξ.nodes j) p) / 2) else R₁
  have hR_pos : 0 < R := by
    by_cases hS : S.Nonempty
    · simp only [R, hS, ↓reduceDIte, lt_min_iff]
      exact ⟨hR₁_pos, half_pos ((Finset.lt_inf'_iff hS).mpr fun j hj ↦
        dist_pos.mpr (Finset.mem_filter.mp hj).2)⟩
    · simp [R, hS, hR₁_pos]
  have hR_le : R ≤ R₁ := by by_cases hS : S.Nonempty <;> simp [R, hS]
  have hR_sub : Metric.closedBall p R ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hR_le).trans hR₁_sub
  have hR_sep : ∀ j : Fin J, ξ.nodes j ≠ p → R < dist (ξ.nodes j) p := fun j hj ↦ by
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hS : S.Nonempty := ⟨j, hjS⟩
    have hle : R ≤ dist (ξ.nodes j) p / 2 := by
      simp only [R, hS, ↓reduceDIte]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hjS) zero_le_two)
    linarith [dist_pos.mpr hj]
  let b : ContDiffBump p := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let φ : E^d → ℝ := (fun _ ↦ A) * (b : E^d → ℝ)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul b.contDiff
  have hφ_comp : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hφ_tsupp : tsupport φ ⊆ Ω :=
    tsupport_mul_subset_right.trans (b.tsupport_eq.trans_subset hR_sub)
  have hb_fderiv_p : fderiv ℝ b p = 0 := by
    rw [(b.eventuallyEq_one : (b : E^d → ℝ) =ᶠ[nhds p] 1).fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hb_fderiv_ne : ∀ j : Fin J, ξ.nodes j ≠ p → fderiv ℝ b (ξ.nodes j) = 0 := fun j hj ↦ by
    have hnotmem : ξ.nodes j ∈ (Metric.closedBall p R)ᶜ :=
      fun hm ↦ not_le.mpr (hR_sep j hj) (Metric.mem_closedBall.mp hm)
    have hclosed : IsClosed (Metric.closedBall p R) := Metric.isClosed_closedBall
    have hev : (b : E^d → ℝ) =ᶠ[nhds (ξ.nodes j)] 0 := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnotmem] with y hy
      have hdist : R < dist y p := not_le.mp fun hle ↦ hy (Metric.mem_closedBall.mpr hle)
      exact b.zero_of_le_dist hdist.le
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hφ_fderiv : ∀ j : Fin J, fderiv ℝ φ (ξ.nodes j) = 0 := fun j ↦ by
    change fderiv ℝ (A • (b : E^d → ℝ)) (ξ.nodes j) = 0
    have hb_diff : DifferentiableAt ℝ (b : E^d → ℝ) (ξ.nodes j) :=
      ((b.contDiff (n := (1 : ℕ∞))).differentiable (by decide)).differentiableAt
    rw [fderiv_const_smul hb_diff]
    by_cases hj : ξ.nodes j = p
    · rw [hj, hb_fderiv_p, smul_zero]
    · rw [hb_fderiv_ne j hj, smul_zero]
  refine ⟨φ, hφ_smooth, hφ_comp, hφ_tsupp, hφ_fderiv, ?_⟩
  rw [Quadrature.QuadratureRule.eval_def]
  have hterm : ∀ j : Fin J, ξ.weights j * drmPointwiseIntegrand f φ (ξ.nodes j) =
      if ξ.nodes j = p then (ξ.weights j * f p) * A else 0 := fun j ↦ by
    rw [drmPointwiseIntegrand_apply, hφ_fderiv j, norm_zero]
    by_cases hj : ξ.nodes j = p
    · simp only [hj, ↓reduceIte, φ, Pi.mul_apply]
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hR_pos).le)]; ring
    · simp only [hj, ↓reduceIte, φ, Pi.mul_apply]
      rw [b.zero_of_le_dist (hR_sep j hj).le]; ring
  simp_rw [hterm, ← Finset.sum_filter]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- **Deterministic DRM quadrature unboundedness from below**: if at some node `p = ξ.nodes j₀`
the aggregated nodal weight `W_p` satisfies `W_p * f(p) ≠ 0`, then for every threshold `M` there
exists `φ ∈ C^∞_c(Ω)` with zero gradient at every quadrature node and discrete loss `< M`. -/
theorem exists_smooth_compactSupport_drmDiscreteLoss_lt {d J : ℕ} {Ω : Set (E^d)}
    (hΩ : IsOpen Ω) {f : E^d → ℝ} {ξ : Quadrature.QuadratureRule d J}
    (hsupp : ξ.SupportedIn Ω) {j₀ : Fin J}
    (hWf : (∑ j ∈ Finset.univ.filter (fun j ↦ ξ.nodes j = ξ.nodes j₀), ξ.weights j) *
      f (ξ.nodes j₀) ≠ 0) (M : ℝ) :
    ∃ φ : E^d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      (∀ j : Fin J, fderiv ℝ φ (ξ.nodes j) = 0) ∧ ξ.eval (drmPointwiseIntegrand f φ) < M := by
  let c := (∑ j ∈ Finset.univ.filter (fun j ↦ ξ.nodes j = ξ.nodes j₀), ξ.weights j) *
    f (ξ.nodes j₀)
  obtain ⟨φ, hsmooth, hcomp, htsupp, hfderiv, heval⟩ :=
    exists_smooth_compactSupport_drmDiscreteLoss_eq hΩ f ξ hsupp j₀ ((M - 1) / c)
  exact ⟨φ, hsmooth, hcomp, htsupp, hfderiv, by linarith [mul_div_cancel₀ (M - 1) hWf]⟩

/-- Specialization to injective quadrature nodes with `0 < w_{j₀}` and `f(x_{j₀}) ≠ 0`. -/
theorem exists_smooth_compactSupport_drmDiscreteLoss_lt_of_injective {d J : ℕ} {Ω : Set (E^d)}
    (hΩ : IsOpen Ω) {f : E^d → ℝ} {ξ : Quadrature.QuadratureRule d J}
    (hsupp : ξ.SupportedIn Ω) (hinj : Function.Injective ξ.nodes) {j₀ : Fin J}
    (hw : 0 < ξ.weights j₀) (hf : f (ξ.nodes j₀) ≠ 0) (M : ℝ) :
    ∃ φ : E^d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      (∀ j : Fin J, fderiv ℝ φ (ξ.nodes j) = 0) ∧ ξ.eval (drmPointwiseIntegrand f φ) < M := by
  refine exists_smooth_compactSupport_drmDiscreteLoss_lt hΩ hsupp (j₀ := j₀) ?_ M
  have hfilt : Finset.univ.filter (fun j : Fin J ↦ ξ.nodes j = ξ.nodes j₀) = {j₀} := by
    ext j; simp [hinj.eq_iff]
  rw [hfilt, Finset.sum_singleton]
  exact mul_ne_zero hw.ne' hf

/-- Pointwise DRM nodal integrand unboundedness on `C^∞_c(Ω)` whenever `x₀ ∈ Ω` and `f(x₀) ≠ 0`. -/
theorem exists_smooth_compactSupport_drmPointwiseIntegrand_lt {d : ℕ} {Ω : Set (E^d)}
    (hΩ : IsOpen Ω) {f : E^d → ℝ} {x₀ : E^d} (hx₀ : x₀ ∈ Ω) (hf : f x₀ ≠ 0) (M : ℝ) :
    ∃ φ : E^d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      fderiv ℝ φ x₀ = 0 ∧ drmPointwiseIntegrand f φ x₀ < M := by
  let ξ : Quadrature.QuadratureRule d 1 := ⟨fun _ ↦ x₀, fun _ ↦ 1⟩
  obtain ⟨φ, hsmooth, hcomp, htsupp, hfderiv, hlt⟩ :=
    exists_smooth_compactSupport_drmDiscreteLoss_lt_of_injective (ξ := ξ) hΩ (fun _ ↦ hx₀)
      (fun i j _ ↦ Subsingleton.elim i j) (j₀ := 0) zero_lt_one hf M
  exact ⟨φ, hsmooth, hcomp, htsupp, hfderiv 0, by
    simpa [ξ, Quadrature.QuadratureRule.eval_def] using hlt⟩

/-- Failure of `HasInterpolationProperty` for weighted DRM nodal summands over `C^∞_c(Ω)`. -/
theorem not_hasInterpolationProperty_drmNodalSummands {d : ℕ} {ι : Type*} {Ω : Set (E^d)}
    (hΩ : IsOpen Ω) {f : E^d → ℝ} {pts : ι → E^d} {w : ι → ℝ} (i₀ : ι)
    (hpt : pts i₀ ∈ Ω) (hw : 0 < w i₀) (hf : f (pts i₀) ≠ 0) :
    ¬ HasInterpolationProperty
      (fun i (φ : {φ : E^d → ℝ // ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}) ↦
        w i * drmPointwiseIntegrand f φ.1 (pts i)) := by
  rintro ⟨φStar, hmin⟩
  obtain ⟨φ, hsmooth, hcomp, htsupp, _, hlt⟩ :=
    exists_smooth_compactSupport_drmPointwiseIntegrand_lt hΩ hpt hf
      (drmPointwiseIntegrand f φStar.1 (pts i₀))
  linarith [hmin i₀ ⟨φ, hsmooth, hcomp, htsupp⟩, mul_lt_mul_of_pos_left hlt hw]

/-! ### 6. Stochastic Gradient Covariance Matrix and Unbiased Quadrature Gradients -/

/-- Covariance matrix `Cov(G) = E[G ⊗ G] - E[G] ⊗ E[G]` of a stochastic gradient `G`. -/
def stochGradCovMatrix {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) (G : Ξ → Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i j ↦ (∫ ξ, G ξ i * G ξ j ∂μ) - (∫ ξ, G ξ i ∂μ) * (∫ ξ, G ξ j ∂μ)

theorem stochGradCovMatrix_def {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) (G : Ξ → Fin P → ℝ) : stochGradCovMatrix μ G =
      Matrix.of fun i j ↦ (∫ ξ, G ξ i * G ξ j ∂μ) - (∫ ξ, G ξ i ∂μ) * (∫ ξ, G ξ j ∂μ) := by rfl

@[simp] theorem stochGradCovMatrix_apply {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) (G : Ξ → Fin P → ℝ) (i j : Fin P) : stochGradCovMatrix μ G i j =
      (∫ ξ, G ξ i * G ξ j ∂μ) - (∫ ξ, G ξ i ∂μ) * (∫ ξ, G ξ j ∂μ) := by rfl

/-- Centered outer-product representation of `stochGradCovMatrix` on a probability space. -/
theorem stochGradCovMatrix_eq_centered_integral {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {G : Ξ → Fin P → ℝ}
    (hG : ∀ i : Fin P, MemLp (fun ξ ↦ G ξ i) 2 μ) (i j : Fin P) :
    stochGradCovMatrix μ G i j =
      ∫ ξ, (G ξ i - ∫ ω, G ω i ∂μ) * (G ξ j - ∫ ω, G ω j ∂μ) ∂μ := by
  let mi : ℝ := ∫ ω, G ω i ∂μ
  let mj : ℝ := ∫ ω, G ω j ∂μ
  have hi1 : Integrable (fun ξ ↦ G ξ i) μ := (hG i).integrable one_le_two
  have hj1 : Integrable (fun ξ ↦ G ξ j) μ := (hG j).integrable one_le_two
  have hij : Integrable (fun ξ ↦ G ξ i * G ξ j) μ := (hG i).integrable_mul (hG j)
  have h1 : Integrable (fun ξ ↦ G ξ i * G ξ j - mj * G ξ i) μ := hij.sub (hi1.const_mul mj)
  have h2 : Integrable (fun ξ ↦ mi * G ξ j - mi * mj) μ :=
    (hj1.const_mul mi).sub (integrable_const _)
  calc
    stochGradCovMatrix μ G i j = (∫ ξ, G ξ i * G ξ j ∂μ) - mi * mj := by rfl
    _ = ((∫ ξ, G ξ i * G ξ j ∂μ) - mj * mi) - (mi * mj - mi * mj) := by ring
    _ = (∫ ξ, (G ξ i * G ξ j - mj * G ξ i) ∂μ) - ∫ ξ, (mi * G ξ j - mi * mj) ∂μ := by
      rw [integral_sub hij (hi1.const_mul mj), integral_sub (hj1.const_mul mi) (integrable_const _),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = ∫ ξ, (G ξ i - mi) * (G ξ j - mj) ∂μ := by
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)

/-- The stochastic gradient covariance matrix is symmetric. -/
theorem isSymm_stochGradCovMatrix {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) (G : Ξ → Fin P → ℝ) : (stochGradCovMatrix μ G).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, stochGradCovMatrix_apply]
  have hmul : (fun ξ ↦ G ξ j * G ξ i) = fun ξ ↦ G ξ i * G ξ j := funext fun _ ↦ mul_comm _ _
  rw [hmul, mul_comm (∫ ξ, G ξ j ∂μ)]

/-- On a probability space with `L²` gradient components, `stochGradCovMatrix` is PSD. -/
theorem posSemidef_stochGradCovMatrix {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {G : Ξ → Fin P → ℝ}
    (hG : ∀ i : Fin P, MemLp (fun ξ ↦ G ξ i) 2 μ) :
    (stochGradCovMatrix μ G).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; rw [Matrix.conjTranspose_apply, star_trivial]
    exact Matrix.IsSymm.apply (isSymm_stochGradCovMatrix μ G) i j
  · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * stochGradCovMatrix μ G i j * xj) =
        ∑ i : Fin P, ∑ j : Fin P, x i * stochGradCovMatrix μ G i j * x j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp [Finsupp.sum])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp only [mul_zero])]
      simp only [star_trivial]
    rw [hsum]
    have hint_ij : ∀ i j : Fin P,
        Integrable (fun ξ ↦ x i * ((G ξ i - ∫ ω, G ω i ∂μ) *
          (G ξ j - ∫ ω, G ω j ∂μ)) * x j) μ := fun i j ↦
      ((((hG i).sub (memLp_const _)).integrable_mul
        ((hG j).sub (memLp_const _))).const_mul (x i)).mul_const (x j)
    have hrewrite : ∀ i j : Fin P,
        x i * (∫ ξ, (G ξ i - ∫ ω, G ω i ∂μ) * (G ξ j - ∫ ω, G ω j ∂μ) ∂μ) * x j =
          ∫ ξ, x i * ((G ξ i - ∫ ω, G ω i ∂μ) * (G ξ j - ∫ ω, G ω j ∂μ)) * x j ∂μ :=
      fun i j ↦ by rw [integral_mul_const, integral_const_mul]
    have hinner : ∀ i : Fin P,
        (∑ j : Fin P, x i * stochGradCovMatrix μ G i j * x j) =
          ∫ ξ, ∑ j : Fin P,
            x i * ((G ξ i - ∫ ω, G ω i ∂μ) * (G ξ j - ∫ ω, G ω j ∂μ)) * x j ∂μ := fun i ↦ by
      simp_rw [stochGradCovMatrix_eq_centered_integral μ hG, hrewrite]
      exact (integral_finset_sum_aux Finset.univ fun j _ ↦ hint_ij i j).symm
    simp_rw [hinner]
    rw [← integral_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ hint_ij i j]
    have hsq : (∫ ξ, ∑ i : Fin P, ∑ j : Fin P,
        x i * ((G ξ i - ∫ ω, G ω i ∂μ) * (G ξ j - ∫ ω, G ω j ∂μ)) * x j ∂μ) =
        ∫ ξ, (∑ i : Fin P, x i * (G ξ i - ∫ ω, G ω i ∂μ)) ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Each diagonal entry of `stochGradCovMatrix μ G` equals `Var(Gᵢ)`. -/
theorem stochGradCovMatrix_diag {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {G : Ξ → Fin P → ℝ}
    (hG : ∀ i : Fin P, MemLp (fun ξ ↦ G ξ i) 2 μ) (i : Fin P) :
    stochGradCovMatrix μ G i i = variance (fun ξ ↦ G ξ i) μ := by
  rw [stochGradCovMatrix_apply, variance_eq_sub (hG i)]; simp [Pi.pow_apply, sq]

/-- The trace of `stochGradCovMatrix μ G` equals the sum of component variances `∑ᵢ Var(Gᵢ)`. -/
theorem trace_stochGradCovMatrix {Ξ : Type*} [MeasurableSpace Ξ] {P : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {G : Ξ → Fin P → ℝ}
    (hG : ∀ i : Fin P, MemLp (fun ξ ↦ G ξ i) 2 μ) :
    (stochGradCovMatrix μ G).trace = ∑ i : Fin P, variance (fun ξ ↦ G ξ i) μ := by
  rw [Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ stochGradCovMatrix_diag μ hG i

/-- Unbiasedness of `drmDiscreteLoss` under an unbiased stochastic quadrature rule `μ`. -/
theorem integral_drmDiscreteLoss_eq_of_isUnbiasedRule {d J : ℕ} {Θ : Type*}
    {μ : Measure (Quadrature.QuadratureRule d J)} {Ω₀ : Set (E^d)}
    (hμ : Quadrature.IsUnbiasedRule μ Ω₀) (f : E^d → ℝ) (u : Θ → E^d → ℝ) (θ : Θ)
    (hint : IntegrableOn (drmPointwiseIntegrand f (u θ)) Ω₀ volume) :
    (∫ ξ, drmDiscreteLoss f u θ ξ ∂μ) = ∫ x in Ω₀, drmPointwiseIntegrand f (u θ) x :=
  (Quadrature.isUnbiasedRule_iff.mp hμ _ hint).2

/-- Unbiasedness of quadrature-inherited stochastic gradient components under an unbiased rule. -/
theorem integral_quadratureStochGrad_eq_of_isUnbiasedRule {d J P : ℕ}
    {μ : Measure (Quadrature.QuadratureRule d J)} {Ω₀ : Set (E^d)}
    (hμ : Quadrature.IsUnbiasedRule μ Ω₀) (gComp : Fin P → E^d → ℝ)
    (hint : ∀ i : Fin P, IntegrableOn (gComp i) Ω₀ volume) (i : Fin P) :
    (∫ ξ, ξ.eval (gComp i) ∂μ) = ∫ x in Ω₀, gComp i x :=
  (Quadrature.isUnbiasedRule_iff.mp hμ (gComp i) (hint i)).2

/-! ### 7. Barakat–Bianchi Adam Optimizer and Hyperparameter Schedule -/

/-- Optimizer state `(θ_k, m_k, v_k, r¹_k, r²_k)` for the Barakat–Bianchi Adam variant. -/
@[ext]
structure BarakatAdamState (P : ℕ) where
  /-- Current parameter vector `θ_k ∈ ℝ^P`. -/
  theta : Fin P → ℝ
  /-- First-order moment vector `m_k ∈ ℝ^P`. -/
  m : Fin P → ℝ
  /-- Second-order moment vector `v_k ∈ ℝ^P`. -/
  v : Fin P → ℝ
  /-- First-order scalar bias-correction accumulator `r¹_k`. -/
  r1 : ℝ
  /-- Second-order scalar bias-correction accumulator `r²_k`. -/
  r2 : ℝ

/-- Zero-moment initial state `(θ₀, 0, 0, 0, 0)` of the Barakat–Bianchi Adam optimizer. -/
def BarakatAdamState.init {P : ℕ} (θ₀ : Fin P → ℝ) : BarakatAdamState P := ⟨θ₀, 0, 0, 0, 0⟩

theorem BarakatAdamState.init_def {P : ℕ} (θ₀ : Fin P → ℝ) :
    BarakatAdamState.init θ₀ = ⟨θ₀, 0, 0, 0, 0⟩ := by rfl

@[simp] theorem BarakatAdamState.init_theta {P : ℕ} (θ₀ : Fin P → ℝ) :
    (BarakatAdamState.init θ₀).theta = θ₀ := by rfl

@[simp] theorem BarakatAdamState.init_m {P : ℕ} (θ₀ : Fin P → ℝ) :
    (BarakatAdamState.init θ₀).m = 0 := by rfl

@[simp] theorem BarakatAdamState.init_v {P : ℕ} (θ₀ : Fin P → ℝ) :
    (BarakatAdamState.init θ₀).v = 0 := by rfl

@[simp] theorem BarakatAdamState.init_r1 {P : ℕ} (θ₀ : Fin P → ℝ) :
    (BarakatAdamState.init θ₀).r1 = 0 := by rfl

@[simp] theorem BarakatAdamState.init_r2 {P : ℕ} (θ₀ : Fin P → ℝ) :
    (BarakatAdamState.init θ₀).r2 = 0 := by rfl

/-- Single componentwise update step of the Barakat–Bianchi Adam optimizer. -/
def barakatAdamStep {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P) (g : Fin P → ℝ) :
    BarakatAdamState P :=
  let mNext : Fin P → ℝ := fun i ↦ β1 * st.m i + (1 - β1) * g i
  let vNext : Fin P → ℝ := fun i ↦ β2 * st.v i + (1 - β2) * g i ^ 2
  let r1Next : ℝ := β1 * st.r1 + (1 - β1)
  let r2Next : ℝ := β2 * st.r2 + (1 - β2)
  { theta := fun i ↦ st.theta i - γ * ((mNext i / r1Next) / (ε + Real.sqrt (vNext i / r2Next)))
    m := mNext, v := vNext, r1 := r1Next, r2 := r2Next }

@[simp] theorem barakatAdamStep_m {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P)
    (g : Fin P → ℝ) (i : Fin P) :
    (barakatAdamStep γ β1 β2 ε st g).m i = β1 * st.m i + (1 - β1) * g i := by rfl

@[simp] theorem barakatAdamStep_v {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P)
    (g : Fin P → ℝ) (i : Fin P) :
    (barakatAdamStep γ β1 β2 ε st g).v i = β2 * st.v i + (1 - β2) * g i ^ 2 := by rfl

@[simp] theorem barakatAdamStep_r1 {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P)
    (g : Fin P → ℝ) : (barakatAdamStep γ β1 β2 ε st g).r1 = β1 * st.r1 + (1 - β1) := by rfl

@[simp] theorem barakatAdamStep_r2 {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P)
    (g : Fin P → ℝ) : (barakatAdamStep γ β1 β2 ε st g).r2 = β2 * st.r2 + (1 - β2) := by rfl

@[simp] theorem barakatAdamStep_theta {P : ℕ} (γ β1 β2 ε : ℝ) (st : BarakatAdamState P)
    (g : Fin P → ℝ) (i : Fin P) :
    (barakatAdamStep γ β1 β2 ε st g).theta i =
      st.theta i - γ * (((β1 * st.m i + (1 - β1) * g i) / (β1 * st.r1 + (1 - β1))) /
        (ε + Real.sqrt ((β2 * st.v i + (1 - β2) * g i ^ 2) / (β2 * st.r2 + (1 - β2))))) := by rfl

/-- Multi-step rollout `(st_k)_{k ∈ ℕ}` of the Barakat–Bianchi Adam optimizer from `θ₀`. -/
def barakatAdamRollout {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) : ℕ → BarakatAdamState P
  | 0 => BarakatAdamState.init θ₀
  | k + 1 => barakatAdamStep (γ k) (β1 k) (β2 k) ε (barakatAdamRollout γ β1 β2 ε θ₀ gSeq k) (gSeq k)

@[simp] theorem barakatAdamRollout_zero {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) : barakatAdamRollout γ β1 β2 ε θ₀ gSeq 0 = BarakatAdamState.init θ₀ := by
  rfl

@[simp] theorem barakatAdamRollout_succ {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) (k : ℕ) : barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1) =
      barakatAdamStep (γ k) (β1 k) (β2 k) ε
        (barakatAdamRollout γ β1 β2 ε θ₀ gSeq k) (gSeq k) := by rfl

/-- Closed-form identity `r¹_k = 1 - ∏_{j < k} β¹_j` for the first-moment bias accumulator. -/
theorem barakatAdamRollout_r1_eq {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) (k : ℕ) :
    (barakatAdamRollout γ β1 β2 ε θ₀ gSeq k).r1 = 1 - ∏ j ∈ Finset.range k, β1 j := by
  induction k with
  | zero => simp
  | succ k ih => rw [barakatAdamRollout_succ, barakatAdamStep_r1, ih, Finset.prod_range_succ]; ring

/-- Closed-form identity `r²_k = 1 - ∏_{j < k} β²_j` for the second-moment bias accumulator. -/
theorem barakatAdamRollout_r2_eq {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) (k : ℕ) :
    (barakatAdamRollout γ β1 β2 ε θ₀ gSeq k).r2 = 1 - ∏ j ∈ Finset.range k, β2 j := by
  induction k with
  | zero => simp
  | succ k ih => rw [barakatAdamRollout_succ, barakatAdamStep_r2, ih, Finset.prod_range_succ]; ring

/-- Nonnegativity of `v_k` when `β²_j ∈ [0, 1]` for all `j < k`. -/
theorem barakatAdamRollout_v_nonneg {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) {k : ℕ} (hβ2 : ∀ j < k, β2 j ∈ Set.Icc (0 : ℝ) 1) (i : Fin P) :
    0 ≤ (barakatAdamRollout γ β1 β2 ε θ₀ gSeq k).v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [barakatAdamRollout_succ, barakatAdamStep_v]
    rcases hβ2 k (Nat.lt_succ_self k) with ⟨h0, h1⟩
    have hv := ih fun j hj ↦ hβ2 j (Nat.lt_succ_of_lt hj)
    have hsub : 0 ≤ 1 - β2 k := sub_nonneg.mpr h1
    positivity

/-- Strict positivity of `r¹_{k+1}` whenever `β¹_j ∈ [0, 1)` for all `j ≤ k`. -/
theorem barakatAdamRollout_r1_pos {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) {k : ℕ} (hβ1 : ∀ j ≤ k, β1 j ∈ Set.Ico (0 : ℝ) 1) :
    0 < (barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).r1 := by
  have hr1_nonneg : ∀ m ≤ k, 0 ≤ (barakatAdamRollout γ β1 β2 ε θ₀ gSeq m).r1 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [barakatAdamRollout_succ, barakatAdamStep_r1]
      rcases hβ1 m (Nat.le_of_succ_le hm) with ⟨h0, h1⟩
      have hprev := ihm (Nat.le_of_succ_le hm)
      have hsub : 0 ≤ 1 - β1 m := sub_nonneg.mpr h1.le
      positivity
  rw [barakatAdamRollout_succ, barakatAdamStep_r1]
  rcases hβ1 k le_rfl with ⟨h0, h1⟩
  nlinarith [hr1_nonneg k le_rfl, sub_pos.mpr h1]

/-- Strict positivity of `r²_{k+1}` whenever `β²_j ∈ [0, 1)` for all `j ≤ k`. -/
theorem barakatAdamRollout_r2_pos {P : ℕ} (γ β1 β2 : ℕ → ℝ) (ε : ℝ) (θ₀ : Fin P → ℝ)
    (gSeq : ℕ → Fin P → ℝ) {k : ℕ} (hβ2 : ∀ j ≤ k, β2 j ∈ Set.Ico (0 : ℝ) 1) :
    0 < (barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).r2 := by
  have hr2_nonneg : ∀ m ≤ k, 0 ≤ (barakatAdamRollout γ β1 β2 ε θ₀ gSeq m).r2 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [barakatAdamRollout_succ, barakatAdamStep_r2]
      rcases hβ2 m (Nat.le_of_succ_le hm) with ⟨h0, h1⟩
      have hprev := ihm (Nat.le_of_succ_le hm)
      have hsub : 0 ≤ 1 - β2 m := sub_nonneg.mpr h1.le
      positivity
  rw [barakatAdamRollout_succ, barakatAdamStep_r2]
  rcases hβ2 k le_rfl with ⟨h0, h1⟩
  nlinarith [hr2_nonneg k le_rfl, sub_pos.mpr h1]

/-- Nonnegativity of `v̂_{k+1}` and strict positivity of `ε + √v̂_{k+1}` when `β²_j ∈ [0, 1)` and
`0 < ε`. -/
theorem barakatAdamRollout_vHat_nonneg_and_denom_pos {P : ℕ} (γ β1 β2 : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (θ₀ : Fin P → ℝ) (gSeq : ℕ → Fin P → ℝ) {k : ℕ}
    (hβ2 : ∀ j ≤ k, β2 j ∈ Set.Ico (0 : ℝ) 1) (i : Fin P) :
    0 ≤ (barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).v i /
        (barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).r2 ∧
      0 < ε + Real.sqrt ((barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).v i /
        (barakatAdamRollout γ β1 β2 ε θ₀ gSeq (k + 1)).r2) := by
  have hv := barakatAdamRollout_v_nonneg γ β1 β2 ε θ₀ gSeq
    (fun j hj ↦ Set.Ico_subset_Icc_self (hβ2 j (Nat.lt_succ_iff.mp hj))) i
  have hr2 := barakatAdamRollout_r2_pos γ β1 β2 ε θ₀ gSeq hβ2
  exact ⟨div_nonneg hv hr2.le, add_pos_of_pos_of_nonneg hε (Real.sqrt_nonneg _)⟩

/-- Shift constant `b = (-(γ_f / γ_0) k_max + √k_max) / (-1 + γ_f / γ_0)` in the Adam schedule. -/
def adamParamB (γ0 γf kMax : ℝ) : ℝ :=
  (-(γf / γ0) * kMax + Real.sqrt kMax) / (-1 + (γf / γ0))

theorem adamParamB_def (γ0 γf kMax : ℝ) :
    adamParamB γ0 γf kMax = (-(γf / γ0) * kMax + Real.sqrt kMax) / (-1 + (γf / γ0)) := by rfl

/-- Scale constant `c = γ_0 ((√k_max - k_max) (γ_f / γ_0) / (-1 + γ_f / γ_0))` in the schedule. -/
def adamParamC (γ0 γf kMax : ℝ) : ℝ :=
  γ0 * (((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + (γf / γ0)))

theorem adamParamC_def (γ0 γf kMax : ℝ) :
    adamParamC γ0 γf kMax =
      γ0 * (((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + (γf / γ0))) := by rfl

/-- Iteration-dependent learning rate `γ_k`: `γ_0` for `k < √k_max` and `c / (b + k)` otherwise. -/
def adamStepSize (γ0 γf : ℝ) (kMax k : ℕ) : ℝ :=
  if (k : ℝ) < Real.sqrt (kMax : ℝ) then γ0
  else adamParamC γ0 γf (kMax : ℝ) / (adamParamB γ0 γf (kMax : ℝ) + (k : ℝ))

theorem adamStepSize_def (γ0 γf : ℝ) (kMax k : ℕ) :
    adamStepSize γ0 γf kMax k =
      if (k : ℝ) < Real.sqrt (kMax : ℝ) then γ0
      else adamParamC γ0 γf (kMax : ℝ) / (adamParamB γ0 γf (kMax : ℝ) + (k : ℝ)) := by rfl

/-- First-moment decay schedule `β¹_k = 1 - 0.9 (γ_k / γ_0)`. -/
def adamBeta1 (γ0 γf : ℝ) (kMax k : ℕ) : ℝ :=
  1 - (9 / 10 : ℝ) * (adamStepSize γ0 γf kMax k / γ0)

theorem adamBeta1_def (γ0 γf : ℝ) (kMax k : ℕ) :
    adamBeta1 γ0 γf kMax k = 1 - (9 / 10 : ℝ) * (adamStepSize γ0 γf kMax k / γ0) := by rfl

/-- Second-moment decay schedule `β²_k = 1 - 0.1 (γ_k / γ_0)`. -/
def adamBeta2 (γ0 γf : ℝ) (kMax k : ℕ) : ℝ :=
  1 - (1 / 10 : ℝ) * (adamStepSize γ0 γf kMax k / γ0)

theorem adamBeta2_def (γ0 γf : ℝ) (kMax k : ℕ) :
    adamBeta2 γ0 γf kMax k = 1 - (1 / 10 : ℝ) * (adamStepSize γ0 γf kMax k / γ0) := by rfl

private lemma sqrt_lt_self_of_one_lt {x : ℝ} (hx : 1 < x) : Real.sqrt x < x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (zero_lt_one.trans hx)
  have hs_gt_one : 1 < Real.sqrt x := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hx
  nlinarith [Real.mul_self_sqrt (zero_lt_one.trans hx).le]

private lemma adamParamB_add_sqrt_eq {γ0 γf kMax : ℝ} (hγ0 : γ0 ≠ 0) (hne : γf ≠ γ0) :
    adamParamB γ0 γf kMax + Real.sqrt kMax =
      ((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + (γf / γ0)) := by
  rw [adamParamB_def]
  have hratio_ne : -1 + γf / γ0 ≠ 0 := fun h ↦ hne ((div_eq_one_iff_eq hγ0).mp (by linarith))
  rw [div_add' _ _ _ hratio_ne]; congr 1; ring

private lemma adamParamB_add_self_eq {γ0 γf kMax : ℝ} (hγ0 : γ0 ≠ 0) (hne : γf ≠ γ0) :
    adamParamB γ0 γf kMax + kMax = (Real.sqrt kMax - kMax) / (-1 + (γf / γ0)) := by
  rw [adamParamB_def]
  have hratio_ne : -1 + γf / γ0 ≠ 0 := fun h ↦ hne ((div_eq_one_iff_eq hγ0).mp (by linarith))
  rw [div_add' _ _ _ hratio_ne]; congr 1; ring

/-- Continuity matching identity at `k = √k_max`: `c / (b + √k_max) = γ_0`. -/
theorem adamParamC_div_adamParamB_add_sqrt {γ0 γf kMax : ℝ}
    (hγ0 : 0 < γ0) (hγf : 0 < γf) (hne : γf ≠ γ0) (hk : 1 < kMax) :
    adamParamC γ0 γf kMax / (adamParamB γ0 γf kMax + Real.sqrt kMax) = γ0 := by
  rw [adamParamB_add_sqrt_eq hγ0.ne' hne, adamParamC_def]
  have hratio_ne : -1 + γf / γ0 ≠ 0 := fun h ↦ hne ((div_eq_one_iff_eq hγ0.ne').mp (by linarith))
  have hsk : Real.sqrt kMax - kMax ≠ 0 := sub_ne_zero.mpr (sqrt_lt_self_of_one_lt hk).ne
  have hfrac_ne : ((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + γf / γ0) ≠ 0 :=
    div_ne_zero (mul_ne_zero hsk (div_ne_zero hγf.ne' hγ0.ne')) hratio_ne
  exact mul_div_cancel_right₀ γ0 hfrac_ne

/-- Endpoint matching identity at `k = k_max`: `c / (b + k_max) = γ_f`. -/
theorem adamParamC_div_adamParamB_add_kMax {γ0 γf kMax : ℝ}
    (hγ0 : 0 < γ0) (hne : γf ≠ γ0) (hk : 1 < kMax) :
    adamParamC γ0 γf kMax / (adamParamB γ0 γf kMax + kMax) = γf := by
  rw [adamParamB_add_self_eq hγ0.ne' hne, adamParamC_def]
  have hratio_ne : -1 + γf / γ0 ≠ 0 := fun h ↦ hne ((div_eq_one_iff_eq hγ0.ne').mp (by linarith))
  have hsk : Real.sqrt kMax - kMax ≠ 0 := sub_ne_zero.mpr (sqrt_lt_self_of_one_lt hk).ne
  have hq_ne : (Real.sqrt kMax - kMax) / (-1 + γf / γ0) ≠ 0 := div_ne_zero hsk hratio_ne
  calc
    (γ0 * (((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + γf / γ0))) /
        ((Real.sqrt kMax - kMax) / (-1 + γf / γ0)) =
        (γ0 * (γf / γ0)) * (((Real.sqrt kMax - kMax) / (-1 + γf / γ0)) /
          ((Real.sqrt kMax - kMax) / (-1 + γf / γ0))) := by ring
    _ = γf := by rw [div_self hq_ne, mul_one, mul_div_cancel₀ _ hγ0.ne']

/-- Exact terminal learning-rate identity `γ_{k_max} = γ_f` for integer `k_max > 1`. -/
theorem adamStepSize_at_kMax {γ0 γf : ℝ} {kMax : ℕ}
    (hγ0 : 0 < γ0) (hne : γf ≠ γ0) (hk : 1 < kMax) :
    adamStepSize γ0 γf kMax kMax = γf := by
  have hk_real : (1 : ℝ) < (kMax : ℝ) := by exact_mod_cast hk
  rw [adamStepSize_def]
  split_ifs with hlt
  · exact False.elim ((not_lt.mpr (sqrt_lt_self_of_one_lt hk_real).le) hlt)
  · exact adamParamC_div_adamParamB_add_kMax hγ0 hne hk_real

private lemma adamParamC_pos_and_denom_pos {γ0 γf kMax : ℝ}
    (hγf : 0 < γf) (hγ : γf < γ0) (hk : 1 < kMax) :
    0 < adamParamC γ0 γf kMax ∧ 0 < adamParamB γ0 γf kMax + Real.sqrt kMax := by
  have hγ0 : 0 < γ0 := hγf.trans hγ
  have hden_neg : -1 + γf / γ0 < 0 := by linarith [(div_lt_one hγ0).mpr hγ]
  have hsk_neg : Real.sqrt kMax - kMax < 0 := sub_neg.mpr (sqrt_lt_self_of_one_lt hk)
  have hfrac_pos : 0 < ((Real.sqrt kMax - kMax) * (γf / γ0)) / (-1 + γf / γ0) :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hsk_neg (div_pos hγf hγ0)) hden_neg
  exact ⟨by rw [adamParamC_def]; exact mul_pos hγ0 hfrac_pos,
    by rw [adamParamB_add_sqrt_eq hγ0.ne' hγ.ne]; exact hfrac_pos⟩

/-- For `0 < γ_f < γ_0` and `1 < k_max`, `0 < γ_k ≤ γ_0` at every iteration `k : ℕ`. -/
theorem adamStepSize_pos_and_le_gamma0 {γ0 γf : ℝ} {kMax : ℕ}
    (hγf : 0 < γf) (hγ : γf < γ0) (hk : 1 < kMax) (k : ℕ) :
    0 < adamStepSize γ0 γf kMax k ∧ adamStepSize γ0 γf kMax k ≤ γ0 := by
  have hγ0 : 0 < γ0 := hγf.trans hγ
  have hk_real : (1 : ℝ) < (kMax : ℝ) := by exact_mod_cast hk
  rw [adamStepSize_def]
  split_ifs with hlt
  · exact ⟨hγ0, le_rfl⟩
  · obtain ⟨hC, hBs⟩ := adamParamC_pos_and_denom_pos hγf hγ hk_real
    have hBk_ge : adamParamB γ0 γf (kMax : ℝ) + Real.sqrt (kMax : ℝ) ≤
        adamParamB γ0 γf (kMax : ℝ) + (k : ℝ) := by linarith [not_lt.mp hlt]
    exact ⟨div_pos hC (hBs.trans_le hBk_ge),
      (div_le_div_of_nonneg_left hC.le hBs hBk_ge).trans
        (adamParamC_div_adamParamB_add_sqrt hγ0 hγf hγ.ne hk_real).le⟩

/-- For `0 < γ_f < γ_0` and `1 < k_max`, both `β¹_k` and `β²_k` lie in `(0, 1)` for all `k`. -/
theorem adamBeta1_and_adamBeta2_mem_Ioo {γ0 γf : ℝ} {kMax : ℕ}
    (hγf : 0 < γf) (hγ : γf < γ0) (hk : 1 < kMax) (k : ℕ) :
    adamBeta1 γ0 γf kMax k ∈ Set.Ioo (0 : ℝ) 1 ∧
      adamBeta2 γ0 γf kMax k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hγ0 : 0 < γ0 := hγf.trans hγ
  obtain ⟨hpos, hle⟩ := adamStepSize_pos_and_le_gamma0 hγf hγ hk k
  have hq_pos : 0 < adamStepSize γ0 γf kMax k / γ0 := div_pos hpos hγ0
  have hq_le : adamStepSize γ0 γf kMax k / γ0 ≤ 1 := (div_le_one hγ0).mpr hle
  rw [adamBeta1_def, adamBeta2_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Global `O(1 / k)` upper bound on `adamStepSize`: for `0 < γ_f < γ_0` and `1 < k_max`, there
exists `C > 0` with `adamStepSize γ0 γf kMax k ≤ C / k` for all `k ≥ 1`. -/
theorem exists_adamStepSize_le_div {γ0 γf : ℝ} {kMax : ℕ}
    (hγf : 0 < γf) (hγ : γf < γ0) (hk : 1 < kMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → adamStepSize γ0 γf kMax k ≤ C / (k : ℝ) := by
  have hγ0 : 0 < γ0 := hγf.trans hγ
  have hk_real : (1 : ℝ) < (kMax : ℝ) := by exact_mod_cast hk
  let s : ℝ := Real.sqrt (kMax : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans hk_real)
  obtain ⟨hC_pos, hBs_pos⟩ := adamParamC_pos_and_denom_pos hγf hγ hk_real
  let δ : ℝ := min 1 ((adamParamB γ0 γf (kMax : ℝ) + s) / s)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hBs_pos hs_pos)
  let C : ℝ := max (γ0 * s) (adamParamC γ0 γf (kMax : ℝ) / δ)
  refine ⟨C, lt_max_of_lt_left (mul_pos hγ0 hs_pos), fun k hk1 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk1)
  rw [adamStepSize_def]
  split_ifs with hlt
  · exact ((le_div_iff₀ hk_pos).mpr (mul_le_mul_of_nonneg_left hlt.le hγ0.le)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le)
  · have hge : s ≤ (k : ℝ) := not_lt.mp hlt
    have hδs : δ * s ≤ adamParamB γ0 γf (kMax : ℝ) + s :=
      (le_div_iff₀ hs_pos).mp (min_le_right _ _)
    have hδ_rem : δ * ((k : ℝ) - s) ≤ (k : ℝ) - s := by
      nlinarith [min_le_left 1 ((adamParamB γ0 γf (kMax : ℝ) + s) / s), sub_nonneg.mpr hge]
    have h1 : adamParamC γ0 γf (kMax : ℝ) / (adamParamB γ0 γf (kMax : ℝ) + (k : ℝ)) ≤
        (adamParamC γ0 γf (kMax : ℝ) / δ) / (k : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hC_pos.le (mul_pos hδ_pos hk_pos) (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hk_pos.le)

/-- Rate-transfer theorem from central-limit parameter scaling `‖θ_k - θ*‖ ≤ C₁ √γ_k` under the
scheduled learning rate `γ_k` to `O(1 / √k)` parameter and `H¹₀(Ω)` error convergence. -/
theorem norm_w1p0_sub_le_inv_sqrt_of_adamStepSize {d : ℕ} {Θ : Type*} [SeminormedAddCommGroup Θ]
    {Ω : Opens (E^d)} {γ0 γf : ℝ} {kMax : ℕ} (hγf : 0 < γf) (hγ : γf < γ0) (hkMax : 1 < kMax)
    {θ : ℕ → Θ} {θStar : Θ} {C₁ R : ℝ} (hC₁ : 0 ≤ C₁)
    (hclt : ∀ k : ℕ, 1 ≤ k → ‖θ k - θStar‖ ≤ C₁ * Real.sqrt (adamStepSize γ0 γf kMax k))
    (hball : ∀ k : ℕ, 1 ≤ k → θ k ∈ Metric.closedBall θStar R)
    {uParam : Θ → TauCeti.W1p0 volume Ω 2} {L : NNReal}
    (hlip : LipschitzOnWith L uParam (Metric.closedBall θStar R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      ‖θ k - θStar‖ ≤ C / Real.sqrt (k : ℝ) ∧
      ‖uParam (θ k) - uParam θStar‖ ≤ (L : ℝ) * C / Real.sqrt (k : ℝ) ∧
      ‖TauCeti.W1p.gradient (uParam (θ k) : TauCeti.W1p volume Ω 2) -
        TauCeti.W1p.gradient (uParam θStar : TauCeti.W1p volume Ω 2)‖ ≤
        (L : ℝ) * C / Real.sqrt (k : ℝ) := by
  obtain ⟨C₂, hC₂_pos, hstep⟩ := exists_adamStepSize_le_div hγf hγ hkMax
  refine ⟨C₁ * Real.sqrt C₂, mul_nonneg hC₁ (Real.sqrt_nonneg _), fun k hk1 ↦ ?_⟩
  have hθ : ‖θ k - θStar‖ ≤ (C₁ * Real.sqrt C₂) / Real.sqrt (k : ℝ) := by
    calc
      ‖θ k - θStar‖ ≤ C₁ * Real.sqrt (adamStepSize γ0 γf kMax k) := hclt k hk1
      _ ≤ C₁ * Real.sqrt (C₂ / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hstep k hk1)) hC₁
      _ = (C₁ * Real.sqrt C₂) / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div hC₂_pos.le, mul_div_assoc]
  have hR_nonneg : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hball 1 le_rfl))
  have hu : ‖uParam (θ k) - uParam θStar‖ ≤
      (L : ℝ) * (C₁ * Real.sqrt C₂) / Real.sqrt (k : ℝ) := by
    have hdist := hlip.dist_le_mul (θ k) (hball k hk1) θStar (Metric.mem_closedBall_self hR_nonneg)
    rw [dist_eq_norm, dist_eq_norm] at hdist
    calc
      ‖uParam (θ k) - uParam θStar‖ ≤ (L : ℝ) * ‖θ k - θStar‖ := hdist
      _ ≤ (L : ℝ) * ((C₁ * Real.sqrt C₂) / Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hθ L.coe_nonneg
      _ = (L : ℝ) * (C₁ * Real.sqrt C₂) / Real.sqrt (k : ℝ) := by ring
  have hcoe : ((uParam (θ k) - uParam θStar : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      (uParam (θ k) : TauCeti.W1p volume Ω 2) - (uParam θStar : TauCeti.W1p volume Ω 2) := rfl
  have hgle := TauCeti.W1p.norm_gradient_le
    ((uParam (θ k) - uParam θStar : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)
  rw [hcoe, TauCeti.W1p.gradient_sub] at hgle
  exact ⟨hθ, hu, hgle.trans hu⟩

end

end Papers.arxiv_2504_11976
