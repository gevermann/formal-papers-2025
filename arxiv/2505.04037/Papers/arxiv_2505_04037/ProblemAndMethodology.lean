module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.InputConvexNetwork.UniversalApprox
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Constrained Optimization, ALM, ICNN, Constraint Correction, and Benchmarks

Core mathematical formulation, augmented Lagrangian construction, input convex neural network
composition principle, gradient-based constraint satisfaction correction, and concrete benchmark
instantiations for Liu, Peng, and Hu, *"Learning based convex approximation for constrained
parametric optimization"* (`arXiv:2505.04037v1`).

## Main declarations

- **Parametric constrained programs & regularity assumptions**:
  `ParametricConstrainedProgram`, `IsFeasible`, `feasibleSet`, `optValue`, `solutionSet`,
  `mem_solutionSet_iff_obj_eq_optValue`, `toNonlinearProgram`, `HasCompactFeasible`,
  `HasSmoothFunctions`, `HasMFCQOnFeasible`, `HasLICQOnFeasible`, `stdLagrangian`,
  `gradient_stdLagrangian`, `IsKKTPoint`, `isKKTPoint_iff_toNonlinearProgram`,
  `exists_isKKTPoint_of_isLocalMinOn_hasMFCQ`.
- **Augmented Lagrangian construction & KKT residual**:
  `almIneqPenalty`, `almEqPenalty`, `hasDerivAt_half_relu_sq`, `contDiff_half_relu_sq`,
  `alnAugLagrangian`, `classicalAugLagrangian`, `contDiff_classicalAugLagrangian`,
  `gradient_classicalAugLagrangian`, `classicalAugLagrangian_le_obj_of_isFeasible`,
  `alnUpdateMu`, `classicalUpdateMu`, `almUpdateLam`, `auxIneqViolation`, `maxConstrViolation`,
  `maxConstrViolation_eq_zero_iff`, `almUpdatePenalty`, `almUpdatePenaltyUncapped`,
  `almKktResidual`, `almKktResidual_eq_zero_iff`.
- **ICNN convexity principle & Euclidean evaluation**:
  `icnn_convex_composition`, `evalFicnnEuclidean`, `continuous_evalFicnnEuclidean`,
  `convexOn_evalFicnnEuclidean`.
- **Constraint satisfaction correction**:
  `joinEuclidean`, `paramIneqViolation`, `paramCorrectionStep`, `paramCorrectionLifted`,
  `jointViolation`, `gradient_jointViolation`, `jointCorrectionStep`, `jointCorrectionIter`,
  `jointCorrectionIter_eq_self_of_isFeasible`.
- **Concrete benchmark instantiations**:
  `parametricQP`, `hasSmoothFunctions_parametricQP`, `convexOn_obj_parametricQP`,
  `parametricSinProgram`, `hasSmoothFunctions_parametricSinProgram`, `AcopfNetwork`,
  `acopfProgram`, `hasSmoothFunctions_acopfProgram`.

## Source correspondence

Formalizes compiled material from `arXiv:2505.04037v1` (`neurips_2025.tex`):

- Section 3.1–3.2: `ParametricConstrainedProgram`, `IsFeasible`, `feasibleSet`,
  `optValue`, `solutionSet`, `mem_solutionSet_iff_obj_eq_optValue`, `toNonlinearProgram`.
- Section 5.1 & Appendix A.1:
  `HasCompactFeasible`, `HasSmoothFunctions`, `HasMFCQOnFeasible`, `HasLICQOnFeasible`,
  `stdLagrangian`, `IsKKTPoint`, `exists_isKKTPoint_of_isLocalMinOn_hasMFCQ`.
- Section 4.1 & Appendix A.1.2 (`\label{eq:alm_loss}`, KKT convergence check): `almIneqPenalty`,
  `almEqPenalty`,
  `alnAugLagrangian`, `classicalAugLagrangian`, `alnUpdateMu`, `classicalUpdateMu`, `almUpdateLam`,
  `auxIneqViolation`, `maxConstrViolation`, `almUpdatePenalty`, `almUpdatePenaltyUncapped`,
  `almKktResidual`.
- Section 4.2:
  `icnn_convex_composition`, `evalFicnnEuclidean`, `continuous_evalFicnnEuclidean`,
  `convexOn_evalFicnnEuclidean`.
- Section 4.3:
  `joinEuclidean`, `paramIneqViolation`, `paramCorrectionStep`, `paramCorrectionLifted`,
  `jointViolation`, `jointCorrectionStep`, `jointCorrectionIter`.
- Sections 6.1–6.2 & Appendix B.2: `parametricQP`, `parametricSinProgram`, `AcopfNetwork`,
  `acopfProgram`.

## Formalization Notes

None in the definitions and methodology formalized in this module.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. Parametric Constrained Optimization Programs and Standing Assumptions -/

/-- A continuous parametric constrained optimization problem over `EuclideanSpace ℝ (Fin n)` with
parameter space `X`, ambient region `domain` ($\mathcal{Y}$), objective `obj` ($f_x(y)$), `p`
inequality constraints `ineqCon` ($g_x(y) \le 0$), and `q` equality constraints `eqCon`
($h_x(y) = 0$). -/
@[ext]
structure ParametricConstrainedProgram (X : Type*) (n p q : ℕ) where
  /-- Ambient decision region $\mathcal{Y} \subseteq \mathbb{R}^n$. -/
  domain : Set (EuclideanSpace ℝ (Fin n))
  /-- Parametric objective function $f_x(y) = f(x, y)$. -/
  obj : X → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Parametric inequality constraint vector $g_x(y) \in \mathbb{R}^p$ with $g_x(y) \le 0$. -/
  ineqCon : X → EuclideanSpace ℝ (Fin n) → Fin p → ℝ
  /-- Parametric equality constraint vector $h_x(y) \in \mathbb{R}^q$ with $h_x(y) = 0$. -/
  eqCon : X → EuclideanSpace ℝ (Fin n) → Fin q → ℝ

namespace ParametricConstrainedProgram

section Core

variable {X : Type*} {n p q : ℕ} (P : ParametricConstrainedProgram X n p q)

/-- Primal feasibility at parameter `x`: `y ∈ P.domain`, `g_j(x, y) ≤ 0`, and `h_i(x, y) = 0`. -/
def IsFeasible (x : X) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  y ∈ P.domain ∧ (∀ j, P.ineqCon x y j ≤ 0) ∧ (∀ i, P.eqCon x y i = 0)
theorem isFeasible_def (x : X) (y : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x y = (y ∈ P.domain ∧ (∀ j, P.ineqCon x y j ≤ 0) ∧ (∀ i, P.eqCon x y i = 0)) :=
  rfl
@[simp, grind =] theorem isFeasible_iff (x : X) (y : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x y ↔ y ∈ P.domain ∧ (∀ j, P.ineqCon x y j ≤ 0) ∧ (∀ i, P.eqCon x y i = 0) :=
  Iff.rfl

/-- Feasible set $Y(x) = \{y \in \mathcal{Y} \mid g_x(y) \le 0,\ h_x(y) = 0\}$. -/
def feasibleSet (x : X) : Set (EuclideanSpace ℝ (Fin n)) := {y | P.IsFeasible x y}
theorem feasibleSet_def (x : X) : P.feasibleSet x = {y | P.IsFeasible x y} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff (x : X) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ P.feasibleSet x ↔ P.IsFeasible x y := Iff.rfl
/-- The feasible set `P.feasibleSet x` is a subset of `P.domain`. -/
theorem feasibleSet_subset_domain (x : X) : P.feasibleSet x ⊆ P.domain := fun _ hy ↦ hy.1

/-- Optimal value function $v(x) = \inf_{y \in Y(x)} f_x(y)$. -/
noncomputable def optValue (x : X) : ℝ := sInf (P.obj x '' P.feasibleSet x)
theorem optValue_def (x : X) : P.optValue x = sInf (P.obj x '' P.feasibleSet x) := rfl
/-- `P.optValue x ≤ P.obj x y` for feasible `y` when `P.obj x '' P.feasibleSet x` is bounded
below. -/
theorem optValue_le_of_mem {x : X} (hbdd : BddBelow (P.obj x '' P.feasibleSet x))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.feasibleSet x) : P.optValue x ≤ P.obj x y :=
  csInf_le hbdd ⟨y, hy, rfl⟩
/-- Any lower bound `c` for `P.obj x` on nonempty `P.feasibleSet x` satisfies `c ≤ P.optValue x`. -/
theorem le_optValue_of_forall_le {x : X} (hne : (P.feasibleSet x).Nonempty) {c : ℝ}
    (hc : ∀ y ∈ P.feasibleSet x, c ≤ P.obj x y) : c ≤ P.optValue x :=
  le_csInf (hne.image (P.obj x)) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

/-- Optimal solution mapping $S(x) = \{y \in Y(x) \mid y \text{ minimizes } f_x \text{ on } Y(x)\}$.
-/
def solutionSet (x : X) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ P.feasibleSet x | IsMinOn (P.obj x) (P.feasibleSet x) y}
theorem solutionSet_def (x : X) :
    P.solutionSet x = {y ∈ P.feasibleSet x | IsMinOn (P.obj x) (P.feasibleSet x) y} := rfl
@[simp, grind =] theorem mem_solutionSet_iff (x : X) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ P.solutionSet x ↔ y ∈ P.feasibleSet x ∧ IsMinOn (P.obj x) (P.feasibleSet x) y := Iff.rfl
/-- Characterization $S(x) = \{y \in Y(x) \mid f_x(y) = v(x)\}$ under `BddBelow`. -/
theorem mem_solutionSet_iff_obj_eq_optValue {x : X}
    (hbdd : BddBelow (P.obj x '' P.feasibleSet x)) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ P.solutionSet x ↔ y ∈ P.feasibleSet x ∧ P.obj x y = P.optValue x :=
  ⟨fun ⟨hy, hmin⟩ ↦ ⟨hy, le_antisymm
      (P.le_optValue_of_forall_le ⟨y, hy⟩ fun _ hz ↦ hmin hz) (P.optValue_le_of_mem hbdd hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun _ hz ↦ heq.symm ▸ P.optValue_le_of_mem hbdd hz⟩⟩

/-- Bridge converting a fixed-parameter slice of `P` to a standard `Optimization.NonlinearProgram`
(flipping inequality sign from `g_j ≤ 0` to `0 ≤ -g_j`). -/
def toNonlinearProgram (x : X) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin q) (Fin p) :=
  ⟨P.obj x, fun i y ↦ P.eqCon x y i, fun j y ↦ -P.ineqCon x y j⟩
theorem toNonlinearProgram_def (x : X) :
    P.toNonlinearProgram x = ⟨P.obj x, fun i y ↦ P.eqCon x y i, fun j y ↦ -P.ineqCon x y j⟩ := rfl
@[simp, grind =] theorem toNonlinearProgram_obj (x : X) :
    (P.toNonlinearProgram x).obj = P.obj x := rfl
@[simp, grind =] theorem toNonlinearProgram_eqCon (x : X) (i : Fin q)
    (y : EuclideanSpace ℝ (Fin n)) : (P.toNonlinearProgram x).eqCon i y = P.eqCon x y i := rfl
@[simp, grind =] theorem toNonlinearProgram_ineqCon (x : X) (j : Fin p)
    (y : EuclideanSpace ℝ (Fin n)) : (P.toNonlinearProgram x).ineqCon j y = -P.ineqCon x y j := rfl
/-- Equivalence between `P.IsFeasible x y` and membership in `P.domain` plus feasibility for
`P.toNonlinearProgram x`. -/
theorem isFeasible_iff_toNonlinearProgram (x : X) (y : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x y ↔ y ∈ P.domain ∧ (P.toNonlinearProgram x).IsFeasible y := by
  simp only [isFeasible_iff, NonlinearProgram.isFeasible_iff, toNonlinearProgram_eqCon,
    toNonlinearProgram_ineqCon, Left.nonneg_neg_iff]; tauto

/-- Active-set membership for `P.toNonlinearProgram x` corresponds to `P.ineqCon x y j = 0`. -/
theorem mem_activeSet_toNonlinearProgram_iff (x : X)
    {y : EuclideanSpace ℝ (Fin n)} {j : Fin p} :
    j ∈ (P.toNonlinearProgram x).activeSet y ↔ P.ineqCon x y j = 0 := by
  simp [NonlinearProgram.mem_activeSet_iff]

/-- Standing compactness assumption: `P.domain` is compact, and `P.feasibleSet x` is nonempty and
compact. -/
def HasCompactFeasible (x : X) : Prop :=
  IsCompact P.domain ∧ (P.feasibleSet x).Nonempty ∧ IsCompact (P.feasibleSet x)
theorem hasCompactFeasible_def (x : X) :
    P.HasCompactFeasible x =
      (IsCompact P.domain ∧ (P.feasibleSet x).Nonempty ∧ IsCompact (P.feasibleSet x)) := rfl
@[simp, grind =] theorem hasCompactFeasible_iff (x : X) :
    P.HasCompactFeasible x ↔
      IsCompact P.domain ∧ (P.feasibleSet x).Nonempty ∧ IsCompact (P.feasibleSet x) := Iff.rfl
/-- Under `P.HasCompactFeasible x`, the ambient domain `P.domain` is nonempty. -/
theorem HasCompactFeasible.domain_nonempty {P : ParametricConstrainedProgram X n p q} {x : X}
    (h : P.HasCompactFeasible x) : P.domain.Nonempty := h.2.1.mono (P.feasibleSet_subset_domain x)

/-- Standing $C^1$ regularity assumption: objective and all constraint coordinates are $C^1$. -/
def HasSmoothFunctions (x : X) : Prop :=
  ContDiff ℝ 1 (P.obj x) ∧
    (∀ j, ContDiff ℝ 1 (fun y ↦ P.ineqCon x y j)) ∧ (∀ i, ContDiff ℝ 1 (fun y ↦ P.eqCon x y i))
theorem hasSmoothFunctions_def (x : X) :
    P.HasSmoothFunctions x = (ContDiff ℝ 1 (P.obj x) ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ P.ineqCon x y j)) ∧
      (∀ i, ContDiff ℝ 1 (fun y ↦ P.eqCon x y i))) := rfl
@[simp, grind =] theorem hasSmoothFunctions_iff (x : X) :
    P.HasSmoothFunctions x ↔ ContDiff ℝ 1 (P.obj x) ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ P.ineqCon x y j)) ∧
      (∀ i, ContDiff ℝ 1 (fun y ↦ P.eqCon x y i)) := Iff.rfl

/-- Standing MFCQ assumption across `P.feasibleSet x`. -/
def HasMFCQOnFeasible (x : X) : Prop := ∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasMFCQ y
theorem hasMFCQOnFeasible_def (x : X) :
    P.HasMFCQOnFeasible x = (∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasMFCQ y) := rfl
@[simp, grind =] theorem hasMFCQOnFeasible_iff (x : X) :
    P.HasMFCQOnFeasible x ↔ ∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasMFCQ y := Iff.rfl

/-- Standing LICQ assumption across `P.feasibleSet x`. -/
def HasLICQOnFeasible (x : X) : Prop := ∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasLICQ y
theorem hasLICQOnFeasible_def (x : X) :
    P.HasLICQOnFeasible x = (∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasLICQ y) := rfl
@[simp, grind =] theorem hasLICQOnFeasible_iff (x : X) :
    P.HasLICQOnFeasible x ↔ ∀ y ∈ P.feasibleSet x, (P.toNonlinearProgram x).HasLICQ y := Iff.rfl
/-- LICQ on `P.feasibleSet x` implies MFCQ on `P.feasibleSet x`. -/
theorem HasLICQOnFeasible.hasMFCQOnFeasible {P : ParametricConstrainedProgram X n p q} {x : X}
    (h : P.HasLICQOnFeasible x) : P.HasMFCQOnFeasible x := fun y hy ↦ (h y hy).hasMFCQ

/-- Under `P.HasCompactFeasible x` and continuity on `P.feasibleSet x`, the objective image is
bounded below. -/
theorem bddBelow_obj_image_of_hasCompactFeasible {x : X}
    (hcomp : P.HasCompactFeasible x) (hcont : ContinuousOn (P.obj x) (P.feasibleSet x)) :
    BddBelow (P.obj x '' P.feasibleSet x) := (hcomp.2.2.image_of_continuousOn hcont).bddBelow

/-- Under `P.HasCompactFeasible x` and continuity on `P.feasibleSet x`, `P.solutionSet x` is
nonempty. -/
theorem solutionSet_nonempty {x : X} (hcomp : P.HasCompactFeasible x)
    (hcont : ContinuousOn (P.obj x) (P.feasibleSet x)) : (P.solutionSet x).Nonempty := by
  obtain ⟨y, hy, hmin⟩ := hcomp.2.2.exists_isMinOn hcomp.2.1 hcont; exact ⟨y, hy, hmin⟩

/-- Under `P.HasCompactFeasible x` and continuity on `P.feasibleSet x`, `P.solutionSet x` is
compact. -/
theorem isCompact_solutionSet {x : X} (hcomp : P.HasCompactFeasible x)
    (hcont : ContinuousOn (P.obj x) (P.feasibleSet x)) : IsCompact (P.solutionSet x) := by
  have hbdd := P.bddBelow_obj_image_of_hasCompactFeasible hcomp hcont
  have heq : P.solutionSet x = P.feasibleSet x ∩ {y | P.obj x y = P.optValue x} := by
    ext y; exact P.mem_solutionSet_iff_obj_eq_optValue hbdd
  rw [heq]
  have hcl : IsClosed {y : P.feasibleSet x | P.obj x y.1 = P.optValue x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hcont) continuous_const
  have : CompactSpace (P.feasibleSet x) := isCompact_iff_compactSpace.mp hcomp.2.2
  convert hcl.isCompact.image continuous_subtype_val using 1
  ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists]
  exact ⟨fun ⟨hy, hval⟩ ↦ ⟨y, hy, hval, rfl⟩, by rintro ⟨_, hy, hval, rfl⟩; exact ⟨hy, hval⟩⟩

/-- Specialization of `mem_solutionSet_iff_obj_eq_optValue` under `HasCompactFeasible`. -/
theorem mem_solutionSet_iff_obj_eq_optValue_of_hasCompactFeasible {x : X}
    (hcomp : P.HasCompactFeasible x) (hcont : ContinuousOn (P.obj x) (P.feasibleSet x))
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ P.solutionSet x ↔ y ∈ P.feasibleSet x ∧ P.obj x y = P.optValue x :=
  P.mem_solutionSet_iff_obj_eq_optValue (P.bddBelow_obj_image_of_hasCompactFeasible hcomp hcont)

/-- Standard Lagrangian
$\mathcal{L}(y, \mu, \lambda) = f_x(y) + \mu^\top g_x(y) + \lambda^\top h_x(y)$. -/
def stdLagrangian (x : X) (μ : Fin p → ℝ) (lam : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x y + (∑ j, μ j * P.ineqCon x y j) + (∑ i, lam i * P.eqCon x y i)
theorem stdLagrangian_def (x : X) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    P.stdLagrangian x μ lam =
      fun y ↦ P.obj x y + (∑ j, μ j * P.ineqCon x y j) + (∑ i, lam i * P.eqCon x y i) := rfl
@[simp, grind =] theorem stdLagrangian_apply (x : X) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    P.stdLagrangian x μ lam y =
      P.obj x y + (∑ j, μ j * P.ineqCon x y j) + (∑ i, lam i * P.eqCon x y i) := rfl

/-- Relation between `P.stdLagrangian` and `(P.toNonlinearProgram x).lagrangian`. -/
theorem stdLagrangian_eq_toNonlinearProgram_lagrangian (x : X) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    P.stdLagrangian x μ lam y = (P.toNonlinearProgram x).lagrangian y (-lam) μ := by
  simp only [stdLagrangian_apply, NonlinearProgram.lagrangian_apply, toNonlinearProgram_obj,
    toNonlinearProgram_eqCon, toNonlinearProgram_ineqCon, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]; ring

private lemma gradient_neg_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f y) : ∇ (fun z ↦ -f z) y = -∇ f y := by
  have hfd : HasFDerivAt (fun z ↦ -f z)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-∇ f y)) y := by
    rw [map_neg]; exact hf.hasGradientAt.hasFDerivAt.neg
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Exact gradient formula for `P.stdLagrangian x μ lam` under differentiability at `y`. -/
theorem gradient_stdLagrangian (x : X) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (P.obj x) y)
    (hg : ∀ j, DifferentiableAt ℝ (fun z ↦ P.ineqCon x z j) y)
    (hh : ∀ i, DifferentiableAt ℝ (fun z ↦ P.eqCon x z i) y) :
    ∇ (P.stdLagrangian x μ lam) y =
      ∇ (P.obj x) y + (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) +
        (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) := by
  have heq : P.stdLagrangian x μ lam = fun z ↦ (P.toNonlinearProgram x).lagrangian z (-lam) μ :=
    funext fun z ↦ P.stdLagrangian_eq_toNonlinearProgram_lagrangian x μ lam z
  rw [heq, (P.toNonlinearProgram x).gradient_lagrangian (-lam) μ hf hh (fun j ↦ (hg j).neg)]
  have h_eq : ∀ i, ∇ ((P.toNonlinearProgram x).eqCon i) y = ∇ (fun z ↦ P.eqCon x z i) y :=
    fun _ ↦ rfl
  have h_ineq : ∀ j, ∇ ((P.toNonlinearProgram x).ineqCon j) y = -∇ (fun z ↦ P.ineqCon x z j) y :=
    fun j ↦ gradient_neg_apply (hg j)
  simp only [toNonlinearProgram_obj, h_eq, h_ineq, Pi.neg_apply, neg_smul, smul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]; abel

/-- First-order KKT conditions for `P` at `(y, μ, lam)`: primal feasibility, dual feasibility
`0 ≤ μ`, complementary slackness `μ j * g_j(x, y) = 0`, and gradient stationarity. -/
def IsKKTPoint (x : X) (y : EuclideanSpace ℝ (Fin n)) (μ : Fin p → ℝ) (lam : Fin q → ℝ) : Prop :=
  y ∈ P.feasibleSet x ∧ (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon x y j = 0) ∧
    ∇ (P.obj x) y + (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) +
      (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) = 0
theorem isKKTPoint_def (x : X) (y : EuclideanSpace ℝ (Fin n)) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    P.IsKKTPoint x y μ lam =
      (y ∈ P.feasibleSet x ∧ (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon x y j = 0) ∧
        ∇ (P.obj x) y + (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) +
          (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) = 0) := rfl
@[simp, grind =] theorem isKKTPoint_iff (x : X) (y : EuclideanSpace ℝ (Fin n)) (μ : Fin p → ℝ)
    (lam : Fin q → ℝ) :
    P.IsKKTPoint x y μ lam ↔
      y ∈ P.feasibleSet x ∧ (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.ineqCon x y j = 0) ∧
        ∇ (P.obj x) y + (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) +
          (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) = 0 := Iff.rfl

/-- Equivalence between `P.IsKKTPoint x y μ lam` and
`y ∈ P.domain ∧ (P.toNonlinearProgram x).IsKKTPoint y (-lam) μ` under differentiability of
`ineqCon` at `y`. -/
theorem isKKTPoint_iff_toNonlinearProgram (x : X) {y : EuclideanSpace ℝ (Fin n)}
    (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (hg : ∀ j, DifferentiableAt ℝ (fun z ↦ P.ineqCon x z j) y) :
    P.IsKKTPoint x y μ lam ↔ y ∈ P.domain ∧ (P.toNonlinearProgram x).IsKKTPoint y (-lam) μ := by
  have h_eq : ∀ i, ∇ ((P.toNonlinearProgram x).eqCon i) y = ∇ (fun z ↦ P.eqCon x z i) y :=
    fun _ ↦ rfl
  have h_ineq : ∀ j, ∇ ((P.toNonlinearProgram x).ineqCon j) y = -∇ (fun z ↦ P.ineqCon x z j) y :=
    fun j ↦ gradient_neg_apply (hg j)
  rw [isKKTPoint_iff, (P.toNonlinearProgram x).isKKTPoint_iff_gradient y (-lam) μ]
  simp only [mem_feasibleSet_iff, isFeasible_iff_toNonlinearProgram, toNonlinearProgram_obj,
    toNonlinearProgram_ineqCon, h_eq, h_ineq, mul_neg, neg_eq_zero, Pi.neg_apply, neg_smul,
    smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hstat :
      ∇ (P.obj x) y + (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) +
        (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) =
      ∇ (P.obj x) y + (∑ i, lam i • ∇ (fun z ↦ P.eqCon x z i) y) +
        (∑ j, μ j • ∇ (fun z ↦ P.ineqCon x z j) y) := by abel
  rw [hstat]; tauto

/-- **KKT necessity under MFCQ at an interior local minimizer**: if `y ∈ P.feasibleSet x` lies in
the interior of `P.domain` (`P.domain ∈ 𝓝 y`), minimizes `P.obj x` locally on `P.feasibleSet x`,
`P.HasSmoothFunctions x` holds, and `P.HasMFCQOnFeasible x` holds, then KKT multipliers exist. -/
theorem exists_isKKTPoint_of_isLocalMinOn_hasMFCQ {x : X} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ P.feasibleSet x) (hy_int : P.domain ∈ 𝓝 y)
    (hmin : IsLocalMinOn (P.obj x) (P.feasibleSet x) y)
    (hsmooth : P.HasSmoothFunctions x) (hmfcq : P.HasMFCQOnFeasible x) :
    ∃ (μ : Fin p → ℝ) (lam : Fin q → ℝ), P.IsKKTPoint x y μ lam := by
  have hy_nlp : (P.toNonlinearProgram x).IsFeasible y :=
    ((P.isFeasible_iff_toNonlinearProgram x y).mp hy).2
  have hmin_nlp : IsLocalMinOn (P.toNonlinearProgram x).obj
      (P.toNonlinearProgram x).feasibleSet y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, hy_int] with z hz hz_dom hz_nlp
    exact hz ((P.isFeasible_iff_toNonlinearProgram x z).mpr ⟨hz_dom, hz_nlp⟩)
  obtain ⟨lam', μ, hkkt⟩ :=
    (P.toNonlinearProgram x).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ hy_nlp hmin_nlp
      (hsmooth.1.differentiable one_ne_zero y) (fun i ↦ (hsmooth.2.2 i).contDiffAt)
      (fun j ↦ (hsmooth.2.1 j).neg.contDiffAt) (hmfcq y hy)
  refine ⟨μ, -lam', (P.isKKTPoint_iff_toNonlinearProgram x μ (-lam')
    (fun j ↦ (hsmooth.2.1 j).differentiable one_ne_zero y)).mpr ⟨hy.1, ?_⟩⟩
  simpa only [neg_neg] using hkkt

end Core

end ParametricConstrainedProgram

/-! ### 2. Augmented Lagrangian Construction, Updates, and KKT Residual -/

section AlmPenalties

private lemma relu_eq_zero_iff (z : ℝ) : Real.relu z = 0 ↔ z ≤ 0 := by
  rw [Real.relu_def, max_eq_left_iff]

/-- Quadratic ReLU penalty $v(z) = (\mathrm{ReLU}(z))^2$ for inequality violations. -/
def almIneqPenalty (z : ℝ) : ℝ := (Real.relu z) ^ 2
theorem almIneqPenalty_def (z : ℝ) : almIneqPenalty z = (Real.relu z) ^ 2 := rfl
@[simp, grind =] theorem almIneqPenalty_apply (z : ℝ) : almIneqPenalty z = (Real.relu z) ^ 2 := rfl
/-- `almIneqPenalty z` is nonnegative for every `z : ℝ`. -/
theorem almIneqPenalty_nonneg (z : ℝ) : 0 ≤ almIneqPenalty z := sq_nonneg _
/-- `almIneqPenalty z` vanishes if and only if `z ≤ 0`. -/
theorem almIneqPenalty_eq_zero_iff (z : ℝ) : almIneqPenalty z = 0 ↔ z ≤ 0 := by
  rw [almIneqPenalty_apply, sq_eq_zero_iff, relu_eq_zero_iff]

/-- Quadratic penalty $v(z) = z^2$ for equality violations. -/
def almEqPenalty (z : ℝ) : ℝ := z ^ 2
theorem almEqPenalty_def (z : ℝ) : almEqPenalty z = z ^ 2 := rfl
@[simp, grind =] theorem almEqPenalty_apply (z : ℝ) : almEqPenalty z = z ^ 2 := rfl
/-- `almEqPenalty z` is nonnegative for every `z : ℝ`. -/
theorem almEqPenalty_nonneg (z : ℝ) : 0 ≤ almEqPenalty z := sq_nonneg _
/-- `almEqPenalty z` vanishes if and only if `z = 0`. -/
theorem almEqPenalty_eq_zero_iff (z : ℝ) : almEqPenalty z = 0 ↔ z = 0 := by
  rw [almEqPenalty_apply, sq_eq_zero_iff]

/-- Exact derivative of $z \mapsto \tfrac{1}{2} (\mathrm{ReLU}(z))^2$ everywhere on `ℝ`:
its derivative at every `z : ℝ` is `Real.relu z`. -/
theorem hasDerivAt_half_relu_sq (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.relu t) ^ 2) (Real.relu z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h0 : (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.relu t) ^ 2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_le_nhds hz] with t ht; simp [Real.relu_of_nonpos ht]
    rw [Real.relu_of_nonpos hz.le]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0
  · rw [Real.relu_zero, hasDerivAt_iff_tendsto_slope]
    have hslope :
        (fun t : ℝ ↦ slope (fun s : ℝ ↦ (1 / 2 : ℝ) * (Real.relu s) ^ 2) 0 t) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ (1 / 2 : ℝ) * Real.relu t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases le_total t 0 with hle | hge
      · simp [slope, Real.relu_of_nonpos hle]
      · simp only [slope, Real.relu_of_nonneg hge, Real.relu_zero, sub_zero, vsub_eq_sub,
          smul_eq_mul]
        have htne : t ≠ 0 := ht; field_simp [htne]; ring
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.relu t) :=
      continuous_const.mul Real.continuous_relu
    have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.relu t) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hpos : (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.relu t) ^ 2) =ᶠ[𝓝 z]
        fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [eventually_ge_nhds hz] with t ht; rw [Real.relu_of_nonneg ht]
    rw [Real.relu_of_nonneg hz.le]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) z z := by
      convert (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ) using 1; ring
    exact hd.congr_of_eventuallyEq hpos

/-- The half squared ReLU function $z \mapsto \tfrac{1}{2} (\mathrm{ReLU}(z))^2$ is $C^1$ on `ℝ`. -/
theorem contDiff_half_relu_sq :
    ContDiff ℝ 1 (fun z : ℝ ↦ (1 / 2 : ℝ) * (Real.relu z) ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasDerivAt_half_relu_sq z).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * (Real.relu z) ^ 2) =
      fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.relu z) := by
    ext z; rw [(hasDerivAt_half_relu_sq z).hasFDerivAt.fderiv]
  rw [hfderiv]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp Real.continuous_relu

private lemma hasFDerivAt_half_relu_sq_comp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f y) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * (Real.relu (f z)) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Real.relu (f y) • ∇ f y)) y := by
  have hcomp : HasFDerivAt ((fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.relu t) ^ 2) ∘ f)
      (Real.relu (f y) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f y)) y :=
    (hasDerivAt_half_relu_sq (f y)).comp_hasFDerivAt y hf.hasGradientAt.hasFDerivAt
  rw [map_smul]; exact hcomp

private lemma hasFDerivAt_half_sq_comp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (c : ℝ) (hf : DifferentiableAt ℝ f y) :
    HasFDerivAt (fun z ↦ (c / 2) * (f z) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((c * f y) • ∇ f y)) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ (c / 2) * t ^ 2) (c * f y) (f y) := by
    convert (hasDerivAt_pow 2 (f y)).const_mul (c / 2) using 1; ring
  have hcomp : HasFDerivAt ((fun t : ℝ ↦ (c / 2) * t ^ 2) ∘ f)
      ((c * f y) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f y)) y :=
    hd.comp_hasFDerivAt y hf.hasGradientAt.hasFDerivAt
  rw [map_smul]; exact hcomp

end AlmPenalties

namespace ParametricConstrainedProgram

section AlmConstruction

variable {X : Type*} {n p q : ℕ} (P : ParametricConstrainedProgram X n p q)

/-- ALN ReLU augmented Lagrangian loss function:
$L_\rho(y \mid \mu, \lambda) = f_x(y) + \mu^\top \mathrm{ReLU}(g_x(y)) +
\lambda^\top h_x(y) + \tfrac{\rho}{2}(\sum_j \mathrm{ReLU}(g_{x,j}(y))^2 +
\sum_i h_{x,i}(y)^2)$. -/
noncomputable def alnAugLagrangian (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x y + (∑ j, μ j * Real.relu (P.ineqCon x y j)) + (∑ i, lam i * P.eqCon x y i) +
    (ρ / 2) * ((∑ j, almIneqPenalty (P.ineqCon x y j)) + (∑ i, almEqPenalty (P.eqCon x y i)))
theorem alnAugLagrangian_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    P.alnAugLagrangian x ρ μ lam = fun y ↦ P.obj x y +
      (∑ j, μ j * Real.relu (P.ineqCon x y j)) + (∑ i, lam i * P.eqCon x y i) +
      (ρ / 2) * ((∑ j, almIneqPenalty (P.ineqCon x y j)) +
        (∑ i, almEqPenalty (P.eqCon x y i))) := rfl
@[simp, grind =] theorem alnAugLagrangian_apply (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    P.alnAugLagrangian x ρ μ lam y = P.obj x y + (∑ j, μ j * Real.relu (P.ineqCon x y j)) +
      (∑ i, lam i * P.eqCon x y i) +
      (ρ / 2) * ((∑ j, almIneqPenalty (P.ineqCon x y j)) +
        (∑ i, almEqPenalty (P.eqCon x y i))) := rfl

/-- Continuity of `P.alnAugLagrangian x ρ μ lam` under continuity of `obj`, `ineqCon`, `eqCon`. -/
theorem continuous_alnAugLagrangian (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (hf : Continuous (P.obj x)) (hg : ∀ j, Continuous (fun y ↦ P.ineqCon x y j))
    (hh : ∀ i, Continuous (fun y ↦ P.eqCon x y i)) :
    Continuous (P.alnAugLagrangian x ρ μ lam) :=
  ((hf.add (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (Real.continuous_relu.comp (hg j)))).add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hh i))).add
    (continuous_const.mul
      ((continuous_finsetSum _ fun j _ ↦ (Real.continuous_relu.comp (hg j)).pow 2).add
        (continuous_finsetSum _ fun i _ ↦ (hh i).pow 2)))

/-- Continuity of `P.alnAugLagrangian x ρ μ lam` under `P.HasSmoothFunctions x`. -/
theorem continuous_alnAugLagrangian_of_hasSmoothFunctions {x : X} (hsmooth : P.HasSmoothFunctions x)
    (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) : Continuous (P.alnAugLagrangian x ρ μ lam) :=
  P.continuous_alnAugLagrangian x ρ μ lam hsmooth.1.continuous
    (fun j ↦ (hsmooth.2.1 j).continuous) (fun i ↦ (hsmooth.2.2 i).continuous)

/-- At any feasible point `y`, the ALN ReLU augmented Lagrangian equals `P.obj x y`. -/
theorem alnAugLagrangian_eq_obj_of_isFeasible {x : X} (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : P.IsFeasible x y) :
    P.alnAugLagrangian x ρ μ lam y = P.obj x y := by
  have h1 : ∑ j, μ j * Real.relu (P.ineqCon x y j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [Real.relu_of_nonpos (hy.2.1 j), mul_zero]
  have h2 : ∑ i, lam i * P.eqCon x y i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy.2.2 i, mul_zero]
  have h3 : ∑ j, almIneqPenalty (P.ineqCon x y j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ (almIneqPenalty_eq_zero_iff _).mpr (hy.2.1 j)
  have h4 : ∑ i, almEqPenalty (P.eqCon x y i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (almEqPenalty_eq_zero_iff _).mpr (hy.2.2 i)
  rw [alnAugLagrangian_apply, h1, h2, h3, h4]; ring

/-- Classical Rockafellar–Powell–Hestenes augmented Lagrangian:
$L_\rho(y, \mu, \lambda) = f_x(y) + \tfrac{1}{2\rho} \sum_j ((\max(0, \mu_j + \rho g_{x,j}(y)))^2 -
\mu_j^2) + \sum_i \lambda_i h_{x,i}(y) + \tfrac{\rho}{2} \sum_i h_{x,i}(y)^2$. -/
noncomputable def classicalAugLagrangian (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x y + (1 / (2 * ρ)) * (∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2)) +
    (∑ i, lam i * P.eqCon x y i) + (ρ / 2) * (∑ i, (P.eqCon x y i) ^ 2)
theorem classicalAugLagrangian_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    P.classicalAugLagrangian x ρ μ lam = fun y ↦ P.obj x y +
      (1 / (2 * ρ)) * (∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2)) +
      (∑ i, lam i * P.eqCon x y i) + (ρ / 2) * (∑ i, (P.eqCon x y i) ^ 2) := rfl
@[simp, grind =] theorem classicalAugLagrangian_apply (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (lam : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.classicalAugLagrangian x ρ μ lam y = P.obj x y +
      (1 / (2 * ρ)) * (∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2)) +
      (∑ i, lam i * P.eqCon x y i) + (ρ / 2) * (∑ i, (P.eqCon x y i) ^ 2) := rfl

private lemma classicalAugLagrangian_eq_half_relu_form (x : X) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    P.classicalAugLagrangian x ρ μ lam =
      fun y ↦ P.obj x y +
        (∑ j, ((1 / ρ) * ((1 / 2 : ℝ) * (Real.relu (μ j + ρ * P.ineqCon x y j)) ^ 2) -
          (1 / (2 * ρ)) * (μ j) ^ 2)) +
        (∑ i, (lam i * P.eqCon x y i + (ρ / 2) * (P.eqCon x y i) ^ 2)) := by
  funext y
  rw [classicalAugLagrangian_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 :
      ∑ j : Fin p, 1 / (2 * ρ) * (max 0 (μ j + ρ * P.ineqCon x y j) ^ 2 - μ j ^ 2) =
        ∑ j : Fin p, (1 / ρ * (1 / 2 * Real.relu (μ j + ρ * P.ineqCon x y j) ^ 2) -
          1 / (2 * ρ) * μ j ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.relu_def, max_comm]; have hρne : ρ ≠ 0 := hρ.ne'; field_simp [hρne]
  rw [h1]; ring

/-- For `0 < ρ` and `P.HasSmoothFunctions x`, `P.classicalAugLagrangian x ρ μ lam` is $C^1$. -/
theorem contDiff_classicalAugLagrangian {x : X} {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) (lam : Fin q → ℝ) (hsmooth : P.HasSmoothFunctions x) :
    ContDiff ℝ 1 (P.classicalAugLagrangian x ρ μ lam) := by
  rw [P.classicalAugLagrangian_eq_half_relu_form x hρ μ lam]
  refine (hsmooth.1.add (ContDiff.sum fun j _ ↦ ?_)).add (ContDiff.sum fun i _ ↦ ?_)
  · exact (contDiff_const.mul (contDiff_half_relu_sq.comp
      (contDiff_const.add (contDiff_const.mul (hsmooth.2.1 j))))).sub contDiff_const
  · exact (contDiff_const.mul (hsmooth.2.2 i)).add (contDiff_const.mul ((hsmooth.2.2 i).pow 2))

/-- Exact gradient formula for the classical augmented Lagrangian when `0 < ρ` and
`P.HasSmoothFunctions x`:
$\nabla_y L_\rho(y, \mu, \lambda) = \nabla_y f_x(y) +
\sum_j \max(0, \mu_j + \rho g_{x,j}(y)) \nabla_y g_{x,j}(y) +
\sum_i (\lambda_i + \rho h_{x,i}(y)) \nabla_y h_{x,i}(y)$. -/
theorem gradient_classicalAugLagrangian {x : X} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    (lam : Fin q → ℝ) (hsmooth : P.HasSmoothFunctions x) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (P.classicalAugLagrangian x ρ μ lam) y =
      ∇ (P.obj x) y +
        (∑ j, max 0 (μ j + ρ * P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y) +
        (∑ i, (lam i + ρ * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y) := by
  rw [P.classicalAugLagrangian_eq_half_relu_form x hρ μ lam]
  have hobj := (hsmooth.1.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt
  have hineq : ∀ j : Fin p,
      HasFDerivAt
        (fun z ↦ 1 / ρ * (1 / 2 * Real.relu (μ j + ρ * P.ineqCon x z j) ^ 2) -
          1 / (2 * ρ) * μ j ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (max 0 (μ j + ρ * P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y)) y := fun j ↦ by
    have hgj := ((hsmooth.2.1 j).differentiable one_ne_zero y).hasGradientAt.hasFDerivAt
    have haff_fd : HasFDerivAt (fun z ↦ μ j + ρ * P.ineqCon x z j)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (ρ • ∇ (fun z ↦ P.ineqCon x z j) y)) y := by
      rw [map_smul]; exact (hgj.const_mul ρ).const_add (μ j)
    have hcomp := hasFDerivAt_half_relu_sq_comp haff_fd.differentiableAt
    rw [(hasGradientAt_iff_hasFDerivAt.mpr haff_fd).gradient] at hcomp
    convert (hcomp.const_mul (1 / ρ)).sub_const (1 / (2 * ρ) * μ j ^ 2) using 1
    rw [← map_smul, Real.relu_def, max_comm, smul_smul, smul_smul]
    congr 2; have hρne : ρ ≠ 0 := hρ.ne'; field_simp [hρne]
  have heq : ∀ i : Fin q,
      HasFDerivAt (fun z ↦ lam i * P.eqCon x z i + ρ / 2 * (P.eqCon x z i) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((lam i + ρ * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y)) y := fun i ↦ by
    have hhi := (hsmooth.2.2 i).differentiable one_ne_zero y
    have hlin : HasFDerivAt (fun z ↦ lam i * P.eqCon x z i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (lam i • ∇ (fun z ↦ P.eqCon x z i) y)) y := by
      rw [map_smul]; exact hhi.hasGradientAt.hasFDerivAt.const_mul (lam i)
    rw [add_smul, map_add]; exact hlin.fun_add (hasFDerivAt_half_sq_comp ρ hhi)
  have htot :
      HasFDerivAt
        (fun z ↦ P.obj x z +
          (∑ j : Fin p,
            (1 / ρ * (1 / 2 * Real.relu (μ j + ρ * P.ineqCon x z j) ^ 2) -
              1 / (2 * ρ) * μ j ^ 2)) +
          (∑ i : Fin q, (lam i * P.eqCon x z i + ρ / 2 * (P.eqCon x z i) ^ 2)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∇ (P.obj x) y +
            (∑ j, max 0 (μ j + ρ * P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y) +
            (∑ i, (lam i + ρ * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y))) y := by
    rw [map_add, map_add, map_sum, map_sum]
    exact (hobj.fun_add (HasFDerivAt.fun_sum fun j _ ↦ hineq j)).fun_add
      (HasFDerivAt.fun_sum fun i _ ↦ heq i)
  exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient

/-- At any constraint-satisfying point (`g_j ≤ 0`, `h_i = 0`) with `0 < ρ`, the classical augmented
Lagrangian is bounded above by `P.obj x y` for all multipliers `μ, lam`. -/
theorem classicalAugLagrangian_le_obj_of_isFeasible {x : X} {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Fin p → ℝ) (lam : Fin q → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j, P.ineqCon x y j ≤ 0) (hh : ∀ i, P.eqCon x y i = 0) :
    P.classicalAugLagrangian x ρ μ lam y ≤ P.obj x y := by
  have h1 : ∑ i, lam i * P.eqCon x y i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hh i, mul_zero]
  have h2 : ∑ i, (P.eqCon x y i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hh i, zero_pow two_ne_zero]
  have h3 : ∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ by
      have hρg : ρ * P.ineqCon x y j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le (hg j)
      rcases le_total 0 (μ j + ρ * P.ineqCon x y j) with hpos | hneg
      · rw [max_eq_right hpos]; nlinarith
      · rw [max_eq_left hneg]; nlinarith [sq_nonneg (μ j)]
  rw [classicalAugLagrangian_apply, h1, h2]
  have hmul : (1 / (2 * ρ)) * ∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
  linarith

/-- ALN ReLU inequality multiplier update
$\mu_{k+1,j} = \max(\mu_{k,j} + \rho \mathrm{ReLU}(g_{x,j}(y)), 0)$. -/
def alnUpdateMu (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) : Fin p → ℝ :=
  fun j ↦ max (μ j + ρ * Real.relu (P.ineqCon x y j)) 0
theorem alnUpdateMu_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.alnUpdateMu x ρ μ y = fun j ↦ max (μ j + ρ * Real.relu (P.ineqCon x y j)) 0 := rfl
@[simp, grind =] theorem alnUpdateMu_apply (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    P.alnUpdateMu x ρ μ y j = max (μ j + ρ * Real.relu (P.ineqCon x y j)) 0 := rfl
/-- Every coordinate of `P.alnUpdateMu x ρ μ y` is nonnegative. -/
theorem alnUpdateMu_nonneg (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin p) : 0 ≤ P.alnUpdateMu x ρ μ y j := le_max_right _ _
/-- Monotonicity of the ReLU inequality multiplier update when `0 ≤ ρ`. -/
theorem le_alnUpdateMu (x : X) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ : Fin p → ℝ} {j : Fin p}
    (y : EuclideanSpace ℝ (Fin n)) : μ j ≤ P.alnUpdateMu x ρ μ y j :=
  (le_add_of_nonneg_right (mul_nonneg hρ (Real.relu_nonneg _))).trans (le_max_left _ _)

/-- Classical ALM inequality multiplier update
$\mu_{k+1,j} = \max(0, \mu_{k,j} + \rho g_{x,j}(y))$. -/
def classicalUpdateMu (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Fin p → ℝ :=
  fun j ↦ max 0 (μ j + ρ * P.ineqCon x y j)
theorem classicalUpdateMu_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.classicalUpdateMu x ρ μ y = fun j ↦ max 0 (μ j + ρ * P.ineqCon x y j) := rfl
@[simp, grind =] theorem classicalUpdateMu_apply (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    P.classicalUpdateMu x ρ μ y j = max 0 (μ j + ρ * P.ineqCon x y j) := rfl
/-- Every coordinate of `P.classicalUpdateMu x ρ μ y` is nonnegative. -/
theorem classicalUpdateMu_nonneg (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin p) : 0 ≤ P.classicalUpdateMu x ρ μ y j := le_max_left _ _

/-- Equality multiplier update $\lambda_{k+1,i} = \lambda_{k,i} + \rho h_{x,i}(y)$. -/
def almUpdateLam (x : X) (ρ : ℝ) (lam : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin n)) : Fin q → ℝ :=
  fun i ↦ lam i + ρ * P.eqCon x y i
theorem almUpdateLam_def (x : X) (ρ : ℝ) (lam : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.almUpdateLam x ρ lam y = fun i ↦ lam i + ρ * P.eqCon x y i := rfl
@[simp, grind =] theorem almUpdateLam_apply (x : X) (ρ : ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    P.almUpdateLam x ρ lam y i = lam i + ρ * P.eqCon x y i := rfl

/-- Auxiliary inequality violation measure $\sigma_{x,j}(y) = \max(g_{x,j}(y), -\mu_j / \rho)$. -/
noncomputable def auxIneqViolation (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Fin p → ℝ :=
  fun j ↦ max (P.ineqCon x y j) (-μ j / ρ)
theorem auxIneqViolation_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.auxIneqViolation x ρ μ y = fun j ↦ max (P.ineqCon x y j) (-μ j / ρ) := rfl
@[simp, grind =] theorem auxIneqViolation_apply (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    P.auxIneqViolation x ρ μ y j = max (P.ineqCon x y j) (-μ j / ρ) := rfl

/-- Maximal constraint violation degree
$\nu = \max(\|h_x(y)\|_\infty, \|\sigma_x(y)\|_\infty)$. -/
noncomputable def maxConstrViolation (x : X) (ρ : ℝ) (μ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ‖P.eqCon x y‖ ‖P.auxIneqViolation x ρ μ y‖
theorem maxConstrViolation_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.maxConstrViolation x ρ μ y = max ‖P.eqCon x y‖ ‖P.auxIneqViolation x ρ μ y‖ := rfl
/-- `P.maxConstrViolation x ρ μ y` is always nonnegative. -/
theorem maxConstrViolation_nonneg (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.maxConstrViolation x ρ μ y := le_trans (norm_nonneg _) (le_max_left _ _)

/-- For `0 < ρ` and nonnegative `μ`, vanishing of `P.maxConstrViolation x ρ μ y` characterizes
equality feasibility, inequality feasibility, and complementary slackness simultaneously. -/
theorem maxConstrViolation_eq_zero_iff (x : X) {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Fin p → ℝ} (hμ : ∀ j, 0 ≤ μ j) (y : EuclideanSpace ℝ (Fin n)) :
    P.maxConstrViolation x ρ μ y = 0 ↔
      (∀ i, P.eqCon x y i = 0) ∧ (∀ j, P.ineqCon x y j ≤ 0) ∧
        (∀ j, μ j * P.ineqCon x y j = 0) := by
  rw [maxConstrViolation_def]
  have hmax : max ‖P.eqCon x y‖ ‖P.auxIneqViolation x ρ μ y‖ = 0 ↔
      P.eqCon x y = 0 ∧ P.auxIneqViolation x ρ μ y = 0 :=
    ⟨fun h ↦ ⟨norm_eq_zero.mp (le_antisymm (h ▸ le_max_left _ _) (norm_nonneg _)),
        norm_eq_zero.mp (le_antisymm (h ▸ le_max_right _ _) (norm_nonneg _))⟩,
      fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rw [hmax, funext_iff, funext_iff]
  refine and_congr Iff.rfl ?_
  simp only [Pi.zero_apply, auxIneqViolation_apply]
  constructor
  · intro hall
    refine ⟨fun j ↦ (hall j ▸ le_max_left _ _), fun j ↦ ?_⟩
    have hj := hall j
    rcases max_choice (P.ineqCon x y j) (-μ j / ρ) with hl | hr
    · rw [hl] at hj; rw [hj, mul_zero]
    · rw [hr] at hj
      have hneg : -μ j = 0 := (div_eq_zero_iff.mp hj).resolve_right hρ.ne'
      have hμj : μ j = 0 := by linarith
      rw [hμj, zero_mul]
  · rintro ⟨hle, hcomp⟩ j
    have hneg_nonpos : -μ j / ρ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hμ j)) hρ.le
    rcases mul_eq_zero.mp (hcomp j) with hμ0 | hg0
    · rw [hμ0, neg_zero, zero_div]; exact max_eq_right (hle j)
    · rw [hg0]; exact max_eq_left hneg_nonpos

/-- KKT residual
$R_{\mathrm{KKT}} = \max(\nu, \|\nabla_y \mathcal{L}(y, \mu, \lambda)\|_\infty)$. -/
noncomputable def almKktResidual (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (P.maxConstrViolation x ρ μ y) ‖WithLp.ofLp (∇ (P.stdLagrangian x μ lam) y)‖
theorem almKktResidual_def (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    P.almKktResidual x ρ μ lam y =
      max (P.maxConstrViolation x ρ μ y) ‖WithLp.ofLp (∇ (P.stdLagrangian x μ lam) y)‖ := rfl
/-- `P.almKktResidual x ρ μ lam y` is always nonnegative. -/
theorem almKktResidual_nonneg (x : X) (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.almKktResidual x ρ μ lam y :=
  le_trans (P.maxConstrViolation_nonneg x ρ μ y) (le_max_left _ _)

/-- For `y ∈ P.domain`, `0 < ρ`, nonnegative `μ`, and `P.HasSmoothFunctions x`,
`P.almKktResidual x ρ μ lam y = 0 ↔ P.IsKKTPoint x y μ lam`. -/
theorem almKktResidual_eq_zero_iff {x : X} {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Fin p → ℝ} (hμ : ∀ j, 0 ≤ μ j) (lam : Fin q → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy_dom : y ∈ P.domain) (hsmooth : P.HasSmoothFunctions x) :
    P.almKktResidual x ρ μ lam y = 0 ↔ P.IsKKTPoint x y μ lam := by
  rw [almKktResidual_def]
  have hmax :
      max (P.maxConstrViolation x ρ μ y) ‖WithLp.ofLp (∇ (P.stdLagrangian x μ lam) y)‖ = 0 ↔
        P.maxConstrViolation x ρ μ y = 0 ∧ ∇ (P.stdLagrangian x μ lam) y = 0 :=
    ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left _ _) (P.maxConstrViolation_nonneg x ρ μ y),
        WithLp.ofLp_injective 2
          (norm_eq_zero.mp (le_antisymm (h ▸ le_max_right _ _) (norm_nonneg _)))⟩,
      fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rw [hmax, P.maxConstrViolation_eq_zero_iff x hρ hμ y,
    P.gradient_stdLagrangian x μ lam (hsmooth.1.differentiable one_ne_zero y)
      (fun j ↦ (hsmooth.2.1 j).differentiable one_ne_zero y)
      (fun i ↦ (hsmooth.2.2 i).differentiable one_ne_zero y),
    isKKTPoint_iff, mem_feasibleSet_iff, isFeasible_iff]; tauto

end AlmConstruction

end ParametricConstrainedProgram

section AlmPenaltySchedule

/-- Capped ALM penalty update: `min (α * ρ) ρMax` if `τ * νPrev < νCurr`, else `ρ`. -/
noncomputable def almUpdatePenalty (α τ ρMax ρ νPrev νCurr : ℝ) : ℝ :=
  if τ * νPrev < νCurr then min (α * ρ) ρMax else ρ
theorem almUpdatePenalty_def (α τ ρMax ρ νPrev νCurr : ℝ) :
    almUpdatePenalty α τ ρMax ρ νPrev νCurr =
      if τ * νPrev < νCurr then min (α * ρ) ρMax else ρ := rfl
/-- Positivity of `almUpdatePenalty` whenever `0 < α`, `0 < ρ`, and `0 < ρMax`. -/
theorem almUpdatePenalty_pos {α τ ρMax ρ νPrev νCurr : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hρMax : 0 < ρMax) :
    0 < almUpdatePenalty α τ ρMax ρ νPrev νCurr := by
  rw [almUpdatePenalty_def]; split_ifs; exacts [lt_min (mul_pos hα hρ) hρMax, hρ]
/-- Monotonicity of `almUpdatePenalty` whenever `1 ≤ α`, `0 ≤ ρ`, and `ρ ≤ ρMax`. -/
theorem le_almUpdatePenalty {α τ ρMax ρ νPrev νCurr : ℝ}
    (hα : 1 ≤ α) (hρ : 0 ≤ ρ) (hcap : ρ ≤ ρMax) :
    ρ ≤ almUpdatePenalty α τ ρMax ρ νPrev νCurr := by
  rw [almUpdatePenalty_def]; split_ifs; exacts [le_min (by nlinarith) hcap, le_rfl]
/-- Upper cap `almUpdatePenalty α τ ρMax ρ νPrev νCurr ≤ ρMax` whenever `ρ ≤ ρMax`. -/
theorem almUpdatePenalty_le_max {α τ ρMax ρ νPrev νCurr : ℝ} (hcap : ρ ≤ ρMax) :
    almUpdatePenalty α τ ρMax ρ νPrev νCurr ≤ ρMax := by
  rw [almUpdatePenalty_def]; split_ifs; exacts [min_le_right _ _, hcap]

/-- Uncapped ALM penalty update: `α * ρ` if `τ * νPrev < νCurr`, else `ρ`. -/
noncomputable def almUpdatePenaltyUncapped (α τ ρ νPrev νCurr : ℝ) : ℝ :=
  if τ * νPrev < νCurr then α * ρ else ρ
theorem almUpdatePenaltyUncapped_def (α τ ρ νPrev νCurr : ℝ) :
    almUpdatePenaltyUncapped α τ ρ νPrev νCurr = if τ * νPrev < νCurr then α * ρ else ρ := rfl
/-- Positivity of `almUpdatePenaltyUncapped` whenever `0 < α` and `0 < ρ`. -/
theorem almUpdatePenaltyUncapped_pos {α τ ρ νPrev νCurr : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    0 < almUpdatePenaltyUncapped α τ ρ νPrev νCurr := by
  rw [almUpdatePenaltyUncapped_def]; split_ifs; exacts [mul_pos hα hρ, hρ]
/-- Monotonicity of `almUpdatePenaltyUncapped` whenever `1 ≤ α` and `0 ≤ ρ`. -/
theorem le_almUpdatePenaltyUncapped {α τ ρ νPrev νCurr : ℝ} (hα : 1 ≤ α) (hρ : 0 ≤ ρ) :
    ρ ≤ almUpdatePenaltyUncapped α τ ρ νPrev νCurr := by
  rw [almUpdatePenaltyUncapped_def]; split_ifs; exacts [by nlinarith, le_rfl]

end AlmPenaltySchedule

/-! ### 3. ICNN Convexity Principle and Euclidean Evaluation -/

section IcnnEuclidean

/-- **Convex composition principle for ICNNs**: if `h : ℝ → ℝ` is convex on `Set.univ` and
nondecreasing, and `u : E → ℝ` is convex on `s`, then `fun y ↦ h (u y)` is convex on `s`. -/
theorem icnn_convex_composition {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} {h : ℝ → ℝ} {u : E → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_mono : Monotone h) (hu : ConvexOn ℝ s u) :
    ConvexOn ℝ s (fun y ↦ h (u y)) :=
  convexOn_comp_monotone hh_conv hh_mono hu

/-- Scalar ReLU evaluation of a single-output `Ficnn` on `EuclideanSpace ℝ (Fin n)`. -/
def evalFicnnEuclidean {n k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  net.evalScalar Real.relu (WithLp.ofLp y)
theorem evalFicnnEuclidean_def {n k : ℕ} {width : Fin (k + 1) → ℕ} (net : Ficnn n 1 width) :
    evalFicnnEuclidean net = fun y ↦ net.evalScalar Real.relu (WithLp.ofLp y) := rfl
@[simp, grind =] theorem evalFicnnEuclidean_apply {n k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (y : EuclideanSpace ℝ (Fin n)) :
    evalFicnnEuclidean net y = net.evalScalar Real.relu (WithLp.ofLp y) := rfl
/-- `evalFicnnEuclidean net` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalFicnnEuclidean {n k : ℕ} {width : Fin (k + 1) → ℕ} (net : Ficnn n 1 width) :
    Continuous (evalFicnnEuclidean net) :=
  net.continuous_evalScalar_relu.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
/-- Every nonnegative-weight ReLU `Ficnn` defines a globally convex scalar function on
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_evalFicnnEuclidean {n k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (evalFicnnEuclidean net) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [evalFicnnEuclidean_apply, WithLp.ofLp_add, WithLp.ofLp_smul] using
      (net.convexOn_evalScalar_relu hW).2 (Set.mem_univ (WithLp.ofLp x))
        (Set.mem_univ (WithLp.ofLp y)) ha hb hab⟩

end IcnnEuclidean

/-! ### 4. Constraint Satisfaction Correction -/

section ConstraintCorrection

/-- Concatenation of `z : EuclideanSpace ℝ (Fin nInd)` and `w : EuclideanSpace ℝ (Fin q)` into
`EuclideanSpace ℝ (Fin (nInd + q))`. -/
def joinEuclidean {nInd q : ℕ} (z : EuclideanSpace ℝ (Fin nInd)) (w : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin (nInd + q)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp z) (WithLp.ofLp w))
theorem joinEuclidean_def {nInd q : ℕ}
    (z : EuclideanSpace ℝ (Fin nInd)) (w : EuclideanSpace ℝ (Fin q)) :
    joinEuclidean z w = WithLp.toLp 2 (Fin.append (WithLp.ofLp z) (WithLp.ofLp w)) := rfl
@[simp, grind =] theorem joinEuclidean_castAdd {nInd q : ℕ}
    (z : EuclideanSpace ℝ (Fin nInd)) (w : EuclideanSpace ℝ (Fin q)) (i : Fin nInd) :
    joinEuclidean z w (Fin.castAdd q i) = z i := by simp [joinEuclidean_def, Fin.append_left]
@[simp, grind =] theorem joinEuclidean_natAdd {nInd q : ℕ}
    (z : EuclideanSpace ℝ (Fin nInd)) (w : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    joinEuclidean z w (Fin.natAdd nInd j) = w j := by simp [joinEuclidean_def, Fin.append_right]

private lemma contDiff_joinEuclidean {nInd q : ℕ} :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin nInd) × EuclideanSpace ℝ (Fin q) ↦
        joinEuclidean p.1 p.2) := by
  let L : EuclideanSpace ℝ (Fin nInd) × EuclideanSpace ℝ (Fin q) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (nInd + q)) :=
    { toFun := fun p ↦ joinEuclidean p.1 p.2
      map_add' := fun _ _ ↦ by
        ext k; exact Fin.addCases (fun _ ↦ by simp [joinEuclidean_castAdd])
          (fun _ ↦ by simp [joinEuclidean_natAdd]) k
      map_smul' := fun _ _ ↦ by
        ext k; exact Fin.addCases (fun _ ↦ by simp [joinEuclidean_castAdd])
          (fun _ ↦ by simp [joinEuclidean_natAdd]) k }
  exact L.toContinuousLinearMap.contDiff

namespace ParametricConstrainedProgram

section ParamCorrection

variable {X : Type*} {nInd p q : ℕ} (P : ParametricConstrainedProgram X (nInd + q) p q)

/-- Inequality violation measure under explicit equality parametrization $w = \varphi_x(z)$:
$V_g(z; x) = \tfrac{1}{2} \sum_j (\mathrm{ReLU}(g_{x,j}(z, \varphi_x(z))))^2$. -/
noncomputable def paramIneqViolation (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q))
    (z : EuclideanSpace ℝ (Fin nInd)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, (Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j)) ^ 2
theorem paramIneqViolation_def (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)) :
    P.paramIneqViolation x φ =
      fun z ↦ (1 / 2 : ℝ) * ∑ j, (Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j)) ^ 2 := rfl
@[simp, grind =] theorem paramIneqViolation_apply (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q))
    (z : EuclideanSpace ℝ (Fin nInd)) :
    P.paramIneqViolation x φ z =
      (1 / 2 : ℝ) * ∑ j, (Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j)) ^ 2 := rfl
/-- `P.paramIneqViolation x φ z` is nonnegative for every `z`. -/
theorem paramIneqViolation_nonneg (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q))
    (z : EuclideanSpace ℝ (Fin nInd)) : 0 ≤ P.paramIneqViolation x φ z :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `P.paramIneqViolation x φ z = 0` iff all inequality constraints hold at `(z, φ x z)`. -/
theorem paramIneqViolation_eq_zero_iff (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q))
    (z : EuclideanSpace ℝ (Fin nInd)) :
    P.paramIneqViolation x φ z = 0 ↔ ∀ j, P.ineqCon x (joinEuclidean z (φ x z)) j ≤ 0 := by
  rw [paramIneqViolation_apply, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h j ↦ (relu_eq_zero_iff _).mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))),
    fun h j _ ↦ by rw [Real.relu_of_nonpos (h j), zero_pow two_ne_zero]⟩

/-- $C^1$ regularity of `P.paramIneqViolation x φ` under `P.HasSmoothFunctions x` and
`ContDiff ℝ 1 (φ x)`. -/
theorem contDiff_paramIneqViolation {x : X}
    {φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)}
    (hsmooth : P.HasSmoothFunctions x) (hφ : ContDiff ℝ 1 (φ x)) :
    ContDiff ℝ 1 (P.paramIneqViolation x φ) := by
  have heq : P.paramIneqViolation x φ =
      fun z ↦ ∑ j : Fin p,
        (1 / 2 : ℝ) * (Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j)) ^ 2 := by
    funext z; rw [paramIneqViolation_apply, Finset.mul_sum]
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    contDiff_half_relu_sq.comp ((hsmooth.2.1 j).comp (contDiff_joinEuclidean.comp
      (contDiff_id.prodMk hφ)))

/-- Single gradient-descent correction step on the independent variables:
$z^{(k+1)} = z^{(k)} - \gamma \nabla_z V_g(z^{(k)}; x)$. -/
noncomputable def paramCorrectionStep (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin nInd)) : EuclideanSpace ℝ (Fin nInd) :=
  z - γ • ∇ (P.paramIneqViolation x φ) z
theorem paramCorrectionStep_def (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin nInd)) :
    P.paramCorrectionStep x φ γ z = z - γ • ∇ (P.paramIneqViolation x φ) z := rfl

/-- Lifted full-space point $y' = (z', \varphi_x(z'))$ after one parametrized correction step. -/
noncomputable def paramCorrectionLifted (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin nInd)) : EuclideanSpace ℝ (Fin (nInd + q)) :=
  joinEuclidean (P.paramCorrectionStep x φ γ z) (φ x (P.paramCorrectionStep x φ γ z))
theorem paramCorrectionLifted_def (x : X)
    (φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin nInd)) :
    P.paramCorrectionLifted x φ γ z =
      joinEuclidean (P.paramCorrectionStep x φ γ z) (φ x (P.paramCorrectionStep x φ γ z)) := rfl

/-- Equality constraint preservation after one parametrized correction step. -/
theorem eqCon_paramCorrectionLifted (x : X)
    {φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)}
    (hφ_eq : ∀ z, P.eqCon x (joinEuclidean z (φ x z)) = 0)
    (γ : ℝ) (z : EuclideanSpace ℝ (Fin nInd)) :
    P.eqCon x (P.paramCorrectionLifted x φ γ z) = 0 := hφ_eq (P.paramCorrectionStep x φ γ z)

/-- Equality constraint preservation after `T` iterations of `P.paramCorrectionStep x φ γ`. -/
theorem eqCon_iter_paramCorrectionStep (x : X)
    {φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)}
    (hφ_eq : ∀ z, P.eqCon x (joinEuclidean z (φ x z)) = 0)
    (γ : ℝ) (T : ℕ) (z₀ : EuclideanSpace ℝ (Fin nInd)) :
    P.eqCon x (joinEuclidean ((P.paramCorrectionStep x φ γ)^[T] z₀)
      (φ x ((P.paramCorrectionStep x φ γ)^[T] z₀))) = 0 :=
  hφ_eq ((P.paramCorrectionStep x φ γ)^[T] z₀)

end ParamCorrection

section JointCorrection

variable {X : Type*} {n p q : ℕ} (P : ParametricConstrainedProgram X n p q)

/-- Joint constraint violation measure
$V(y; x) = \tfrac{1}{2} \sum_j (\mathrm{ReLU}(g_{x,j}(y)))^2 +
\tfrac{\alpha}{2} \sum_i (h_{x,i}(y))^2$. -/
noncomputable def jointViolation (x : X) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∑ j, (Real.relu (P.ineqCon x y j)) ^ 2) + (α / 2) * (∑ i, (P.eqCon x y i) ^ 2)
theorem jointViolation_def (x : X) (α : ℝ) :
    P.jointViolation x α = fun y ↦ (1 / 2 : ℝ) * (∑ j, (Real.relu (P.ineqCon x y j)) ^ 2) +
      (α / 2) * (∑ i, (P.eqCon x y i) ^ 2) := rfl
@[simp, grind =] theorem jointViolation_apply (x : X) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.jointViolation x α y = (1 / 2 : ℝ) * (∑ j, (Real.relu (P.ineqCon x y j)) ^ 2) +
      (α / 2) * (∑ i, (P.eqCon x y i) ^ 2) := rfl
/-- `P.jointViolation x α y` is nonnegative whenever `0 ≤ α`. -/
theorem jointViolation_nonneg (x : X) {α : ℝ} (hα : 0 ≤ α) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.jointViolation x α y :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- For `0 < α`, `P.jointViolation x α y = 0` iff all inequality and equality constraints hold. -/
theorem jointViolation_eq_zero_iff (x : X) {α : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin n)) :
    P.jointViolation x α y = 0 ↔ (∀ j, P.ineqCon x y j ≤ 0) ∧ (∀ i, P.eqCon x y i = 0) := by
  rw [jointViolation_apply]
  have h1_nn : 0 ≤ (1 / 2 : ℝ) * ∑ j, (Real.relu (P.ineqCon x y j)) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ (α / 2) * ∑ i, (P.eqCon x y i) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg h1_nn h2_nn]
  have hα2 : (α / 2) ≠ 0 := by linarith
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hα2]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun ⟨hg, hh⟩ ↦
      ⟨fun j ↦ (relu_eq_zero_iff _).mp (sq_eq_zero_iff.mp (hg j (Finset.mem_univ j))),
        fun i ↦ sq_eq_zero_iff.mp (hh i (Finset.mem_univ i))⟩,
    fun ⟨hg, hh⟩ ↦
      ⟨fun j _ ↦ by rw [Real.relu_of_nonpos (hg j), zero_pow two_ne_zero],
        fun i _ ↦ by rw [hh i, zero_pow two_ne_zero]⟩⟩

private lemma jointViolation_eq_sum_form (x : X) (α : ℝ) :
    P.jointViolation x α =
      fun y ↦ (∑ j : Fin p, (1 / 2 : ℝ) * (Real.relu (P.ineqCon x y j)) ^ 2) +
        (∑ i : Fin q, (α / 2) * (P.eqCon x y i) ^ 2) := by
  funext y; rw [jointViolation_apply, Finset.mul_sum, Finset.mul_sum]

/-- $C^1$ regularity of `P.jointViolation x α` under `P.HasSmoothFunctions x`. -/
theorem contDiff_jointViolation {x : X} (α : ℝ) (hsmooth : P.HasSmoothFunctions x) :
    ContDiff ℝ 1 (P.jointViolation x α) := by
  rw [P.jointViolation_eq_sum_form x α]
  exact (ContDiff.sum fun j _ ↦ contDiff_half_relu_sq.comp (hsmooth.2.1 j)).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul ((hsmooth.2.2 i).pow 2))

/-- Exact gradient formula for `P.jointViolation x α` under `P.HasSmoothFunctions x`:
$\nabla_y V(y; x) = \sum_j \mathrm{ReLU}(g_{x,j}(y)) \nabla_y g_{x,j}(y) +
\alpha \sum_i h_{x,i}(y) \nabla_y h_{x,i}(y)$. -/
theorem gradient_jointViolation {x : X} (α : ℝ) (hsmooth : P.HasSmoothFunctions x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (P.jointViolation x α) y =
      (∑ j, Real.relu (P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y) +
        (∑ i, (α * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y) := by
  rw [P.jointViolation_eq_sum_form x α]
  have hineq :
      HasFDerivAt (fun z ↦ ∑ j : Fin p, (1 / 2 : ℝ) * (Real.relu (P.ineqCon x z j)) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∑ j : Fin p, Real.relu (P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y)) y := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun j _ ↦
      hasFDerivAt_half_relu_sq_comp ((hsmooth.2.1 j).differentiable one_ne_zero y)
  have heq :
      HasFDerivAt (fun z ↦ ∑ i : Fin q, (α / 2) * (P.eqCon x z i) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∑ i : Fin q, (α * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y)) y := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_half_sq_comp α ((hsmooth.2.2 i).differentiable one_ne_zero y)
  have htot :
      HasFDerivAt
        (fun z ↦ (∑ j : Fin p, (1 / 2 : ℝ) * (Real.relu (P.ineqCon x z j)) ^ 2) +
          (∑ i : Fin q, (α / 2) * (P.eqCon x z i) ^ 2))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((∑ j : Fin p, Real.relu (P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y) +
            (∑ i : Fin q, (α * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y))) y := by
    rw [map_add]; exact hineq.fun_add heq
  exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient

/-- Single joint constraint correction step
$y^{(k+1)} = y^{(k)} - \gamma \nabla_y V(y^{(k)}; x)$. -/
noncomputable def jointCorrectionStep (x : X) (α γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - γ • ∇ (P.jointViolation x α) y
theorem jointCorrectionStep_def (x : X) (α γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    P.jointCorrectionStep x α γ y = y - γ • ∇ (P.jointViolation x α) y := rfl

/-- `T`-step iterative joint constraint correction $y^{(T)} = C_x^T(y^{(0)})$. -/
noncomputable def jointCorrectionIter (x : X) (α γ : ℝ) (T : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (P.jointCorrectionStep x α γ)^[T] y₀
theorem jointCorrectionIter_def (x : X) (α γ : ℝ) (T : ℕ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    P.jointCorrectionIter x α γ T y₀ = (P.jointCorrectionStep x α γ)^[T] y₀ := rfl
@[simp, grind =] theorem jointCorrectionIter_zero (x : X) (α γ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) : P.jointCorrectionIter x α γ 0 y₀ = y₀ := rfl
@[simp, grind =] theorem jointCorrectionIter_succ (x : X) (α γ : ℝ) (T : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    P.jointCorrectionIter x α γ (T + 1) y₀ =
      P.jointCorrectionStep x α γ (P.jointCorrectionIter x α γ T y₀) :=
  Function.iterate_succ_apply' _ T y₀

/-- At any feasible point `y ∈ P.feasibleSet x` (under `P.HasSmoothFunctions x`), one joint
correction step leaves `y` fixed. -/
theorem jointCorrectionStep_eq_self_of_isFeasible {x : X} (α γ : ℝ)
    (hsmooth : P.HasSmoothFunctions x) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.feasibleSet x) :
    P.jointCorrectionStep x α γ y = y := by
  rw [jointCorrectionStep_def, P.gradient_jointViolation α hsmooth y]
  have h1 : ∑ j : Fin p, Real.relu (P.ineqCon x y j) • ∇ (fun z ↦ P.ineqCon x z j) y = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [Real.relu_of_nonpos (hy.2.1 j), zero_smul]
  have h2 : ∑ i : Fin q, (α * P.eqCon x y i) • ∇ (fun z ↦ P.eqCon x z i) y = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy.2.2 i, mul_zero, zero_smul]
  rw [h1, h2, add_zero, smul_zero, sub_zero]

/-- Fixed-point stationarity of iterative joint correction on feasible points. -/
theorem jointCorrectionIter_eq_self_of_isFeasible {x : X} (α γ : ℝ) (T : ℕ)
    (hsmooth : P.HasSmoothFunctions x) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.feasibleSet x) :
    P.jointCorrectionIter x α γ T y = y := by
  induction T with
  | zero => rfl
  | succ k ih =>
    rw [jointCorrectionIter_succ, ih]
    exact P.jointCorrectionStep_eq_self_of_isFeasible α γ hsmooth hy

end JointCorrection

end ParametricConstrainedProgram

end ConstraintCorrection

/-! ### 5. Concrete Benchmark Instantiations: QP, Nonconvex Sin-QP, and ACOPF -/

section Benchmarks

private lemma contDiff_euclidean_coord {n : ℕ} (r : Fin n) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y r) :=
  (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff

private lemma contDiff_quadForm_euclidean {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y))) := by
  have heq :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y))) =
      fun y ↦ (1 / 2 : ℝ) * ∑ r : Fin n, y r * ∑ s : Fin n, Q r s * y s := by
    funext y; simp only [dotProduct, Matrix.mulVec]
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun r _ ↦
    (contDiff_euclidean_coord r).mul
      (ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_euclidean_coord s)))

private lemma contDiff_mulVec_coord_euclidean {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (M *ᵥ WithLp.ofLp y) i) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (M *ᵥ WithLp.ofLp y) i) =
      fun y ↦ ∑ r : Fin n, M i r * y r := by
    funext y; simp only [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_euclidean_coord r)

/-- Parametric convex quadratic programming benchmark:
$\min_{y \in \mathcal{Y}} \tfrac{1}{2} y^\top Q y + p^\top y$ subject to
$A y = x$ and $G y \le h_{\mathrm{ub}}$. -/
noncomputable def parametricQP {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (A : Matrix (Fin nEq) (Fin n) ℝ)
    (G : Matrix (Fin nIneq) (Fin n) ℝ) (hUb : Fin nIneq → ℝ) :
    ParametricConstrainedProgram (Fin nEq → ℝ) n nIneq nEq where
  domain := domain
  obj := fun _ y ↦ (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y)) + (c ⬝ᵥ WithLp.ofLp y)
  ineqCon := fun _ y j ↦ (G *ᵥ WithLp.ofLp y) j - hUb j
  eqCon := fun x y i ↦ (A *ᵥ WithLp.ofLp y) i - x i
theorem parametricQP_def {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (A : Matrix (Fin nEq) (Fin n) ℝ)
    (G : Matrix (Fin nIneq) (Fin n) ℝ) (hUb : Fin nIneq → ℝ) :
    parametricQP domain Q c A G hUb =
      ⟨domain,
        fun _ y ↦ (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y)) + (c ⬝ᵥ WithLp.ofLp y),
        fun _ y j ↦ (G *ᵥ WithLp.ofLp y) j - hUb j,
        fun x y i ↦ (A *ᵥ WithLp.ofLp y) i - x i⟩ := rfl

/-- `parametricQP` satisfies `HasSmoothFunctions` for every parameter vector `x`. -/
theorem hasSmoothFunctions_parametricQP {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (A : Matrix (Fin nEq) (Fin n) ℝ)
    (G : Matrix (Fin nIneq) (Fin n) ℝ) (hUb : Fin nIneq → ℝ) (x : Fin nEq → ℝ) :
    (parametricQP domain Q c A G hUb).HasSmoothFunctions x := by
  refine ⟨?_, fun j ↦ (contDiff_mulVec_coord_euclidean G j).sub contDiff_const,
    fun i ↦ (contDiff_mulVec_coord_euclidean A i).sub contDiff_const⟩
  have hlin : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ WithLp.ofLp y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ WithLp.ofLp y) =
        fun y ↦ ∑ r : Fin n, c r * y r := by funext y; simp [dotProduct]
    rw [heq]; exact ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_euclidean_coord r)
  exact (contDiff_quadForm_euclidean Q).add hlin

/-- Whenever `Q` is positive semidefinite, the objective of `parametricQP` is globally convex. -/
theorem convexOn_obj_parametricQP {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Fin n → ℝ)
    (A : Matrix (Fin nEq) (Fin n) ℝ) (G : Matrix (Fin nIneq) (Fin n) ℝ)
    (hUb : Fin nIneq → ℝ) (x : Fin nEq → ℝ) :
    ConvexOn ℝ Set.univ ((parametricQP domain Q c A G hUb).obj x) := by
  have hconv := convexOn_qpObj_of_posSemidef hQ c
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simpa only [parametricQP, qpObj_def, WithLp.ofLp_add, WithLp.ofLp_smul, add_comm] using
    hconv.2 (Set.mem_univ (WithLp.ofLp u)) (Set.mem_univ (WithLp.ofLp v)) ha hb hab

/-- Parametric nonconvex trigonometric-quadratic benchmark:
$\min_{y \in \mathcal{Y}} \tfrac{1}{2} y^\top Q y + \sum_r p_r \sin(y_r)$ subject to
$A y = x$ and $G y \le h_{\mathrm{ub}}$. -/
noncomputable def parametricSinProgram {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (A : Matrix (Fin nEq) (Fin n) ℝ)
    (G : Matrix (Fin nIneq) (Fin n) ℝ) (hUb : Fin nIneq → ℝ) :
    ParametricConstrainedProgram (Fin nEq → ℝ) n nIneq nEq where
  domain := domain
  obj := fun _ y ↦
    (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y)) + ∑ r : Fin n, c r * Real.sin (y r)
  ineqCon := fun _ y j ↦ (G *ᵥ WithLp.ofLp y) j - hUb j
  eqCon := fun x y i ↦ (A *ᵥ WithLp.ofLp y) i - x i
theorem parametricSinProgram_def {n nIneq nEq : ℕ} (domain : Set (EuclideanSpace ℝ (Fin n)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (A : Matrix (Fin nEq) (Fin n) ℝ)
    (G : Matrix (Fin nIneq) (Fin n) ℝ) (hUb : Fin nIneq → ℝ) :
    parametricSinProgram domain Q c A G hUb =
      ⟨domain,
        fun _ y ↦ (1 / 2 : ℝ) * (WithLp.ofLp y ⬝ᵥ (Q *ᵥ WithLp.ofLp y)) +
          ∑ r : Fin n, c r * Real.sin (y r),
        fun _ y j ↦ (G *ᵥ WithLp.ofLp y) j - hUb j,
        fun x y i ↦ (A *ᵥ WithLp.ofLp y) i - x i⟩ := rfl

/-- `parametricSinProgram` satisfies `HasSmoothFunctions` for every parameter vector `x`. -/
theorem hasSmoothFunctions_parametricSinProgram {n nIneq nEq : ℕ}
    (domain : Set (EuclideanSpace ℝ (Fin n))) (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (A : Matrix (Fin nEq) (Fin n) ℝ) (G : Matrix (Fin nIneq) (Fin n) ℝ)
    (hUb : Fin nIneq → ℝ) (x : Fin nEq → ℝ) :
    (parametricSinProgram domain Q c A G hUb).HasSmoothFunctions x :=
  ⟨(contDiff_quadForm_euclidean Q).add
      (ContDiff.sum fun r _ ↦
        contDiff_const.mul (Real.contDiff_sin.comp (contDiff_euclidean_coord r))),
    fun j ↦ (contDiff_mulVec_coord_euclidean G j).sub contDiff_const,
    fun i ↦ (contDiff_mulVec_coord_euclidean A i).sub contDiff_const⟩

/-- Physical electrical power network specification for AC Optimal Power Flow (ACOPF) with
`nBus` buses and `nLine` transmission lines. -/
@[ext]
structure AcopfNetwork (nBus nLine : ℕ) where
  /-- Ambient decision region $\mathcal{Y} \subseteq \mathbb{R}^{4 n_{\mathrm{bus}}}$. -/
  domain : Set (EuclideanSpace ℝ (Fin (4 * nBus)))
  /-- Bus conductance matrix $G_{ij}$. -/
  conductance : Matrix (Fin nBus) (Fin nBus) ℝ
  /-- Bus susceptance matrix $B_{ij}$. -/
  susceptance : Matrix (Fin nBus) (Fin nBus) ℝ
  /-- Quadratic generation cost coefficients $c_{2,i}$. -/
  costQuad : Fin nBus → ℝ
  /-- Linear generation cost coefficients $c_{1,i}$. -/
  costLin : Fin nBus → ℝ
  /-- Constant generation cost offsets $c_{0,i}$. -/
  costConst : Fin nBus → ℝ
  /-- Lower voltage magnitude limits $V_i^{\min}$. -/
  vMin : Fin nBus → ℝ
  /-- Upper voltage magnitude limits $V_i^{\max}$. -/
  vMax : Fin nBus → ℝ
  /-- Lower active power generation limits $P_{G_i}^{\min}$. -/
  pgMin : Fin nBus → ℝ
  /-- Upper active power generation limits $P_{G_i}^{\max}$. -/
  pgMax : Fin nBus → ℝ
  /-- Lower reactive power generation limits $Q_{G_i}^{\min}$. -/
  qgMin : Fin nBus → ℝ
  /-- Upper reactive power generation limits $Q_{G_i}^{\max}$. -/
  qgMax : Fin nBus → ℝ
  /-- Sending-end bus of each transmission line $\ell \in \mathcal{L}$. -/
  lineFrom : Fin nLine → Fin nBus
  /-- Receiving-end bus of each transmission line $\ell \in \mathcal{L}$. -/
  lineTo : Fin nLine → Fin nBus
  /-- Series conductance $g_\ell$ of transmission line $\ell$. -/
  lineG : Fin nLine → ℝ
  /-- Series susceptance $b_\ell$ of transmission line $\ell$. -/
  lineB : Fin nLine → ℝ
  /-- Thermal apparent power limit $S_\ell^{\max}$ on transmission line $\ell$. -/
  sMax : Fin nLine → ℝ

/-- Voltage magnitude $V_i$ unpacked from block 0 of `y : EuclideanSpace ℝ (Fin (4 * nBus))`. -/
def acopfVoltage {nBus : ℕ} (y : EuclideanSpace ℝ (Fin (4 * nBus))) (i : Fin nBus) : ℝ :=
  y ⟨i.val, by omega⟩
/-- Voltage angle $\theta_i$ unpacked from block 1 of `y : EuclideanSpace ℝ (Fin (4 * nBus))`. -/
def acopfAngle {nBus : ℕ} (y : EuclideanSpace ℝ (Fin (4 * nBus))) (i : Fin nBus) : ℝ :=
  y ⟨nBus + i.val, by omega⟩
/-- Active power generation $P_{G_i}$ unpacked from block 2 of `y`. -/
def acopfActiveGen {nBus : ℕ} (y : EuclideanSpace ℝ (Fin (4 * nBus))) (i : Fin nBus) : ℝ :=
  y ⟨2 * nBus + i.val, by omega⟩
/-- Reactive power generation $Q_{G_i}$ unpacked from block 3 of `y`. -/
def acopfReactiveGen {nBus : ℕ} (y : EuclideanSpace ℝ (Fin (4 * nBus))) (i : Fin nBus) : ℝ :=
  y ⟨3 * nBus + i.val, by omega⟩

/-- Active power flow $P_{\ell}(V, \theta)$ along transmission line $\ell$. -/
noncomputable def acopfLineActiveFlow {nBus nLine : ℕ} (N : AcopfNetwork nBus nLine)
    (y : EuclideanSpace ℝ (Fin (4 * nBus))) (ℓ : Fin nLine) : ℝ :=
  N.lineG ℓ * (acopfVoltage y (N.lineFrom ℓ)) ^ 2 -
    acopfVoltage y (N.lineFrom ℓ) * acopfVoltage y (N.lineTo ℓ) *
      (N.lineG ℓ * Real.cos (acopfAngle y (N.lineFrom ℓ) - acopfAngle y (N.lineTo ℓ)) +
        N.lineB ℓ * Real.sin (acopfAngle y (N.lineFrom ℓ) - acopfAngle y (N.lineTo ℓ)))

/-- Reactive power flow $Q_{\ell}(V, \theta)$ along transmission line $\ell$. -/
noncomputable def acopfLineReactiveFlow {nBus nLine : ℕ} (N : AcopfNetwork nBus nLine)
    (y : EuclideanSpace ℝ (Fin (4 * nBus))) (ℓ : Fin nLine) : ℝ :=
  (-N.lineB ℓ) * (acopfVoltage y (N.lineFrom ℓ)) ^ 2 -
    acopfVoltage y (N.lineFrom ℓ) * acopfVoltage y (N.lineTo ℓ) *
      (N.lineG ℓ * Real.sin (acopfAngle y (N.lineFrom ℓ) - acopfAngle y (N.lineTo ℓ)) -
        N.lineB ℓ * Real.cos (acopfAngle y (N.lineFrom ℓ) - acopfAngle y (N.lineTo ℓ)))

/-- AC Optimal Power Flow (ACOPF) parametric constrained program parameterized by bus load pairs
`(P_D, Q_D) : (Fin nBus → ℝ) × (Fin nBus → ℝ)`. Packing `y = (V, θ, P_G, Q_G)` in
`EuclideanSpace ℝ (Fin (4 * nBus))`, it encodes quadratic generation cost, `2 * nBus` nonlinear
Kirchhoff active/reactive power-flow equations, and `6 * nBus + nLine` operational inequality
limits (two-sided bounds on `P_G`, `Q_G`, `V`, and squared thermal apparent-power limits
$P_\ell^2 + Q_\ell^2 - (S_\ell^{\max})^2 \le 0$). -/
noncomputable def acopfProgram {nBus nLine : ℕ} (N : AcopfNetwork nBus nLine) :
    ParametricConstrainedProgram ((Fin nBus → ℝ) × (Fin nBus → ℝ))
      (4 * nBus) (6 * nBus + nLine) (2 * nBus) where
  domain := N.domain
  obj := fun _ y ↦
    ∑ i : Fin nBus,
      (N.costQuad i * (acopfActiveGen y i) ^ 2 + N.costLin i * acopfActiveGen y i + N.costConst i)
  ineqCon := fun _ y idx ↦
    if h1 : idx.val < nBus then
      N.pgMin ⟨idx.val, h1⟩ - acopfActiveGen y ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * nBus then
      acopfActiveGen y ⟨idx.val - nBus, by omega⟩ - N.pgMax ⟨idx.val - nBus, by omega⟩
    else if h3 : idx.val < 3 * nBus then
      N.qgMin ⟨idx.val - 2 * nBus, by omega⟩ - acopfReactiveGen y ⟨idx.val - 2 * nBus, by omega⟩
    else if h4 : idx.val < 4 * nBus then
      acopfReactiveGen y ⟨idx.val - 3 * nBus, by omega⟩ - N.qgMax ⟨idx.val - 3 * nBus, by omega⟩
    else if h5 : idx.val < 5 * nBus then
      N.vMin ⟨idx.val - 4 * nBus, by omega⟩ - acopfVoltage y ⟨idx.val - 4 * nBus, by omega⟩
    else if h6 : idx.val < 6 * nBus then
      acopfVoltage y ⟨idx.val - 5 * nBus, by omega⟩ - N.vMax ⟨idx.val - 5 * nBus, by omega⟩
    else
      let ℓ : Fin nLine := ⟨idx.val - 6 * nBus, by omega⟩
      (acopfLineActiveFlow N y ℓ) ^ 2 + (acopfLineReactiveFlow N y ℓ) ^ 2 - (N.sMax ℓ) ^ 2
  eqCon := fun x y idx ↦
    if h : idx.val < nBus then
      let i : Fin nBus := ⟨idx.val, h⟩
      acopfActiveGen y i - x.1 i -
        ∑ j : Fin nBus,
          acopfVoltage y i * acopfVoltage y j *
            (N.conductance i j * Real.cos (acopfAngle y i - acopfAngle y j) +
              N.susceptance i j * Real.sin (acopfAngle y i - acopfAngle y j))
    else
      let i : Fin nBus := ⟨idx.val - nBus, by omega⟩
      acopfReactiveGen y i - x.2 i -
        ∑ j : Fin nBus,
          acopfVoltage y i * acopfVoltage y j *
            (N.conductance i j * Real.sin (acopfAngle y i - acopfAngle y j) -
              N.susceptance i j * Real.cos (acopfAngle y i - acopfAngle y j))
theorem acopfProgram_obj_apply {nBus nLine : ℕ} (N : AcopfNetwork nBus nLine)
    (x : (Fin nBus → ℝ) × (Fin nBus → ℝ)) (y : EuclideanSpace ℝ (Fin (4 * nBus))) :
    (acopfProgram N).obj x y =
      ∑ i : Fin nBus,
        (N.costQuad i * (acopfActiveGen y i) ^ 2 +
          N.costLin i * acopfActiveGen y i + N.costConst i) := rfl

private lemma contDiff_acopfVoltage {nBus : ℕ} (i : Fin nBus) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (4 * nBus)) ↦ acopfVoltage y i) :=
  contDiff_euclidean_coord ⟨i.val, by omega⟩
private lemma contDiff_acopfAngle {nBus : ℕ} (i : Fin nBus) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (4 * nBus)) ↦ acopfAngle y i) :=
  contDiff_euclidean_coord ⟨nBus + i.val, by omega⟩
private lemma contDiff_acopfActiveGen {nBus : ℕ} (i : Fin nBus) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (4 * nBus)) ↦ acopfActiveGen y i) :=
  contDiff_euclidean_coord ⟨2 * nBus + i.val, by omega⟩
private lemma contDiff_acopfReactiveGen {nBus : ℕ} (i : Fin nBus) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (4 * nBus)) ↦ acopfReactiveGen y i) :=
  contDiff_euclidean_coord ⟨3 * nBus + i.val, by omega⟩

/-- `acopfProgram N` satisfies `HasSmoothFunctions` for every load pair `x = (P_D, Q_D)`. -/
theorem hasSmoothFunctions_acopfProgram {nBus nLine : ℕ} (N : AcopfNetwork nBus nLine)
    (x : (Fin nBus → ℝ) × (Fin nBus → ℝ)) :
    (acopfProgram N).HasSmoothFunctions x := by
  refine ⟨?_, fun idx ↦ ?_, fun idx ↦ ?_⟩
  · change ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (4 * nBus)) ↦ ∑ i : Fin nBus,
      (N.costQuad i * (acopfActiveGen y i) ^ 2 + N.costLin i * acopfActiveGen y i + N.costConst i))
    exact ContDiff.sum fun i _ ↦
      ((contDiff_const.mul ((contDiff_acopfActiveGen i).pow 2)).add
        (contDiff_const.mul (contDiff_acopfActiveGen i))).add contDiff_const
  · simp only [acopfProgram]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact contDiff_const.sub (contDiff_acopfActiveGen _)
    · exact (contDiff_acopfActiveGen _).sub contDiff_const
    · exact contDiff_const.sub (contDiff_acopfReactiveGen _)
    · exact (contDiff_acopfReactiveGen _).sub contDiff_const
    · exact contDiff_const.sub (contDiff_acopfVoltage _)
    · exact (contDiff_acopfVoltage _).sub contDiff_const
    · let ℓ : Fin nLine := ⟨idx.val - 6 * nBus, by omega⟩
      have hvi := contDiff_acopfVoltage (N.lineFrom ℓ)
      have hvj := contDiff_acopfVoltage (N.lineTo ℓ)
      have hdθ := (contDiff_acopfAngle (N.lineFrom ℓ)).sub (contDiff_acopfAngle (N.lineTo ℓ))
      have hp : ContDiff ℝ 1 (fun y ↦ acopfLineActiveFlow N y ℓ) :=
        (contDiff_const.mul (hvi.pow 2)).sub
          ((hvi.mul hvj).mul
            ((contDiff_const.mul (Real.contDiff_cos.comp hdθ)).add
              (contDiff_const.mul (Real.contDiff_sin.comp hdθ))))
      have hq : ContDiff ℝ 1 (fun y ↦ acopfLineReactiveFlow N y ℓ) :=
        (contDiff_const.mul (hvi.pow 2)).sub
          ((hvi.mul hvj).mul
            ((contDiff_const.mul (Real.contDiff_sin.comp hdθ)).sub
              (contDiff_const.mul (Real.contDiff_cos.comp hdθ))))
      exact ((hp.pow 2).add (hq.pow 2)).sub contDiff_const
  · simp only [acopfProgram]
    split_ifs with h
    · let i : Fin nBus := ⟨idx.val, h⟩
      refine ((contDiff_acopfActiveGen i).sub contDiff_const).sub (ContDiff.sum fun j _ ↦ ?_)
      have hdθ := (contDiff_acopfAngle i).sub (contDiff_acopfAngle j)
      exact ((contDiff_acopfVoltage i).mul (contDiff_acopfVoltage j)).mul
        ((contDiff_const.mul (Real.contDiff_cos.comp hdθ)).add
          (contDiff_const.mul (Real.contDiff_sin.comp hdθ)))
    · let i : Fin nBus := ⟨idx.val - nBus, by omega⟩
      refine ((contDiff_acopfReactiveGen i).sub contDiff_const).sub (ContDiff.sum fun j _ ↦ ?_)
      have hdθ := (contDiff_acopfAngle i).sub (contDiff_acopfAngle j)
      exact ((contDiff_acopfVoltage i).mul (contDiff_acopfVoltage j)).mul
        ((contDiff_const.mul (Real.contDiff_sin.comp hdθ)).sub
          (contDiff_const.mul (Real.contDiff_cos.comp hdθ)))

end Benchmarks

end Papers.arxiv_2505_04037

