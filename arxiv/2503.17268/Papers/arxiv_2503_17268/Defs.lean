/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Average
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UnitInterval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Definitions for Dynamical Systems on Graphons

This module establishes the shared definitions, standing hypotheses, canonical `TauCeti` graphon and
$L^p$ space embeddings, integral and ODE operators, weak solution predicate, and dimension
reduction operators for the formalization of *Dimensional reduction of dynamical systems on
graphons* (`arXiv:2503.17268`).

## Main declarations

- **Standing assumptions**: `IsSelfLipschitz`, `IsCouplingLipschitz`, `IsGraphonAEContinuous`.
- **Equipartition and step graphons**: `stepGraphonMap`, `stepFun`, `stepFunLp`, `stepFunLpCLM`,
  `inducedBlockMatrix`, `inducedStepGraphon`.
- **Graphon degree and integral operators**: `graphonWeightedDegree`, `graphonCouplingMap`,
  `graphonCouplingLp`, `graphonRHSLp`, `lipschitzWith_graphonRHSLp`.
- **Solution predicates**: `IsGraphonSolution`, `finiteNetworkRHS`, `IsFiniteNetworkSolution`,
  `IsWeakSolution`, `gbbReducedRHS`, `IsGBBReducedSolution`.
- **GBB and spectral observables**: `discreteWeightedDegree`, `gbbDiscreteOp`, `gbbOp`,
  `spectralOp`, `IsGraphonEigenpair`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 2: `stepGraphonMap` ($\eta$), `stepFun` ($\tilde{\eta}$),
    `inducedBlockMatrix` (`\eqref{eq:Aij-from-W}`), `finiteNetworkRHS` (`\eqref{eq_1}`),
    `graphonRHSLp` (`\eqref{eq4}`).
  - Section 3: global Lipschitz predicates `IsSelfLipschitz`,
    `IsCouplingLipschitz` (extended to bounded domains `\label{assumption_1}`–`\label{assumption_2}`
    in `InvariantDomain.lean`), `IsGraphonAEContinuous`,
    `IsWeakSolution`.
  - Section 4: `gbbDiscreteOp` (`\eqref{eq_45}`), `gbbOp` (`\eqref{eq_48}`),
    `gbbReducedRHS` (`\eqref{eq_46}`), `spectralOp` (`\eqref{eq:def-R}`),
    `IsGraphonEigenpair` (`\eqref{eq:SM-graphon-condition-2}`).

## Formalization notes

- While `\eqref{eq_1}` in `arXiv_v2.tex` includes the $1/N$ mean-field factor matching
  `finiteNetworkRHS`, `\eqref{eq_20}` and `\eqref{eq_45}`–`\eqref{eq_46}` omit $1/N$;
  see `Papers/arxiv_2503_17268/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Standing Lipschitz and Continuity Assumptions -/

section Assumptions

/-- Global-domain version of Assumption 1 (`\label{assumption_1}`, $\Omega = \mathbb{R}$): the
self-dynamics $f : \mathbb{R} \to \mathbb{R}$ is globally Lipschitz continuous with constant
$L_f$. See `IsSelfLipschitzOn` in `InvariantDomain.lean` for bounded intervals $\Omega$. -/
def IsSelfLipschitz (f : ℝ → ℝ) (Lf : ℝ) : Prop :=
  ∀ x x' : ℝ, |f x - f x'| ≤ Lf * |x - x'|

@[simp, grind =]
theorem isSelfLipschitz_iff (f : ℝ → ℝ) (Lf : ℝ) :
    IsSelfLipschitz f Lf ↔ ∀ x x' : ℝ, |f x - f x'| ≤ Lf * |x - x'| := by
  rw [IsSelfLipschitz]

/-- Any Lipschitz constant in `IsSelfLipschitz` is nonnegative. -/
theorem IsSelfLipschitz.nonneg {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf) : 0 ≤ Lf := by
  have h := hf 0 1
  simp only [zero_sub, abs_neg, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Converts `IsSelfLipschitz` to Mathlib's `LipschitzWith`. -/
theorem IsSelfLipschitz.lipschitzWith {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf) :
    LipschitzWith ⟨Lf, hf.nonneg⟩ f :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact hf x x'

/-- Any `IsSelfLipschitz` function is continuous. -/
theorem IsSelfLipschitz.continuous {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf) :
    Continuous f :=
  hf.lipschitzWith.continuous

/-- Linear growth bound `|f x| ≤ |f 0| + Lf * |x|` from `IsSelfLipschitz`. -/
theorem IsSelfLipschitz.abs_le {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf) (x : ℝ) :
    |f x| ≤ |f 0| + Lf * |x| := by
  calc |f x| = |f x - f 0 + f 0| := by ring_nf
    _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
    _ ≤ Lf * |x - 0| + |f 0| := add_le_add (hf x 0) le_rfl
    _ = |f 0| + Lf * |x| := by simp [add_comm]

/-- Global-domain version of Assumption 1 (`\label{assumption_1}`, $\Omega = \mathbb{R}$): the
coupling function $G : \mathbb{R}^2 \to \mathbb{R}$ is globally Lipschitz continuous with respect to
the Euclidean norm on $\mathbb{R}^2$ with constant $L_G$. See `IsCouplingLipschitzOn` in
`InvariantDomain.lean` for bounded intervals $\Omega$. -/
def IsCouplingLipschitz (G : ℝ → ℝ → ℝ) (LG : ℝ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℝ,
    |G x₁ y₁ - G x₂ y₂| ≤ LG * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)

@[simp, grind =]
theorem isCouplingLipschitz_iff (G : ℝ → ℝ → ℝ) (LG : ℝ) :
    IsCouplingLipschitz G LG ↔
      ∀ x₁ y₁ x₂ y₂ : ℝ,
        |G x₁ y₁ - G x₂ y₂| ≤ LG * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [IsCouplingLipschitz]

/-- Any Lipschitz constant in `IsCouplingLipschitz` is nonnegative. -/
theorem IsCouplingLipschitz.nonneg {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) : 0 ≤ LG := by
  have h := hG 0 0 1 0
  simp only [zero_sub, neg_sq, one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Bounds `|G x₁ y₁ - G x₂ y₂| ≤ LG * (|x₁ - x₂| + |y₁ - y₂|)` from `IsCouplingLipschitz`. -/
theorem IsCouplingLipschitz.abs_sub_le_add {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (x₁ y₁ x₂ y₂ : ℝ) :
    |G x₁ y₁ - G x₂ y₂| ≤ LG * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hsq : Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) ≤ |x₁ - x₂| + |y₁ - y₂| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (x₁ - x₂) ^ 2 = |x₁ - x₂| ^ 2 := (sq_abs _).symm
    have h2 : (y₁ - y₂) ^ 2 = |y₁ - y₂| ^ 2 := (sq_abs _).symm
    rw [h1, h2]
    nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂)]
  exact (hG x₁ y₁ x₂ y₂).trans (mul_le_mul_of_nonneg_left hsq hG.nonneg)

/-- Any `IsCouplingLipschitz` function is jointly continuous on `ℝ × ℝ`. -/
theorem IsCouplingLipschitz.continuous {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) : Continuous (Function.uncurry G) := by
  have hL : 0 ≤ LG := hG.nonneg
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (2 * (LG + 1)), by positivity, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have h1 : |q.1 - p.1| < ε / (2 * (LG + 1)) := (le_max_left _ _).trans_lt hq
  have h2 : |q.2 - p.2| < ε / (2 * (LG + 1)) := (le_max_right _ _).trans_lt hq
  calc dist (G q.1 q.2) (G p.1 p.2) = |G q.1 q.2 - G p.1 p.2| := Real.dist_eq _ _
    _ ≤ LG * (|q.1 - p.1| + |q.2 - p.2|) := hG.abs_sub_le_add q.1 q.2 p.1 p.2
    _ ≤ (LG + 1) * (|q.1 - p.1| + |q.2 - p.2|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (LG + 1) * (ε / (2 * (LG + 1)) + ε / (2 * (LG + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by positivity)
    _ = ε := by field_simp; ring

/-- Linear growth bound `|G x y| ≤ |G 0 0| + LG * (|x| + |y|)` from `IsCouplingLipschitz`. -/
theorem IsCouplingLipschitz.abs_le {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (x y : ℝ) :
    |G x y| ≤ |G 0 0| + LG * (|x| + |y|) := by
  calc |G x y| = |G x y - G 0 0 + G 0 0| := by ring_nf
    _ ≤ |G x y - G 0 0| + |G 0 0| := abs_add_le _ _
    _ ≤ LG * (|x - 0| + |y - 0|) + |G 0 0| := add_le_add (hG.abs_sub_le_add x y 0 0) le_rfl
    _ = |G 0 0| + LG * (|x| + |y|) := by simp [add_comm]

/-- Assumption 3: the graphon $W : I^2 \to I$ is continuous almost
everywhere on $I^2$. -/
def IsGraphonAEContinuous (W : Graphon I (volume : Measure I)) : Prop :=
  ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
    ContinuousAt (fun q : I × I ↦ W q.1 q.2) p

@[simp, grind =]
theorem isGraphonAEContinuous_iff (W : Graphon I (volume : Measure I)) :
    IsGraphonAEContinuous W ↔
      ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        ContinuousAt (fun q : I × I ↦ W q.1 q.2) p := by
  rw [IsGraphonAEContinuous]

end Assumptions

/-! ### 2. Step Graphons, Equipartition Embeddings, and Induced Block Matrices -/

section StepGraphons

/-- The step-graphon map $\eta : \mathbb{M}_N \to \mathbb{W}$ carrying a symmetric $[0,1]$-valued
$N \times N$ matrix to a graphon on $(I, \mathrm{volume})$ constant on the $N \times N$ cells
$I_{N,i} \times I_{N,j}$. -/
def stepGraphonMap {N : ℕ} [NeZero N] (A : Fin N → Fin N → I)
    (hA : ∀ i j, A i j = A j i) : Graphon I (volume : Measure I) :=
  (Graphon.ofMatrix (uniformOn Set.univ) A hA).comap (cellFin N) measurable_cellFin volume

theorem stepGraphonMap_def {N : ℕ} [NeZero N] (A : Fin N → Fin N → I)
    (hA : ∀ i j, A i j = A j i) :
    stepGraphonMap A hA =
      (Graphon.ofMatrix (uniformOn Set.univ) A hA).comap (cellFin N) measurable_cellFin volume := by
  rw [stepGraphonMap]

@[simp, grind =]
theorem stepGraphonMap_apply {N : ℕ} [NeZero N] (A : Fin N → Fin N → I)
    (hA : ∀ i j, A i j = A j i) (y y' : I) :
    stepGraphonMap A hA y y' = (A (cellFin N y) (cellFin N y') : ℝ) := by
  rw [stepGraphonMap_def, Graphon.comap_apply, Graphon.ofMatrix_apply]

/-- Indicator-sum expansion matching `\eqref{eq_a1}`:
$\eta(A)(y,y') = \sum_{i,j} A_{ij} \chi_{I_{N,i}}(y) \chi_{I_{N,j}}(y')$. -/
theorem stepGraphonMap_eq_sum_indicator {N : ℕ} [NeZero N] (A : Fin N → Fin N → I)
    (hA : ∀ i j, A i j = A j i) (y y' : I) :
    stepGraphonMap A hA y y' =
      ∑ i : Fin N, ∑ j : Fin N,
        (A i j : ℝ) * (cellFin N ⁻¹' {i}).indicator 1 y * (cellFin N ⁻¹' {j}).indicator 1 y' := by
  classical
  rw [stepGraphonMap_apply]
  symm
  rw [Finset.sum_eq_single_of_mem (cellFin N y) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (cellFin N y') (Finset.mem_univ _)]
    · have hy : y ∈ cellFin N ⁻¹' {cellFin N y} := rfl
      have hy' : y' ∈ cellFin N ⁻¹' {cellFin N y'} := rfl
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', Pi.one_apply, Pi.one_apply, mul_one,
        mul_one]
    · intro j _ hj
      have hnot : y' ∉ cellFin N ⁻¹' {j} := fun h ↦ hj (Set.mem_singleton_iff.mp h).symm
      rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : y ∉ cellFin N ⁻¹' {i} := fun h ↦ hi (Set.mem_singleton_iff.mp h).symm
    rw [Set.indicator_of_notMem hnot, mul_zero, zero_mul]

/-- The piecewise-constant embedding $\tilde{\eta} : \mathbb{R}^N \to (I \to \mathbb{R})$
defined by $\tilde{\eta}(\mathbf{u})(y) = u_{\mathrm{cellFin}_N(y)}$. -/
def stepFun {N : ℕ} [NeZero N] (u : Fin N → ℝ) (y : I) : ℝ :=
  u (cellFin N y)

theorem stepFun_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    stepFun u = fun y ↦ u (cellFin N y) := by
  funext y
  rw [stepFun]

@[simp, grind =]
theorem stepFun_apply {N : ℕ} [NeZero N] (u : Fin N → ℝ) (y : I) :
    stepFun u y = u (cellFin N y) := by
  rw [stepFun]

/-- Indicator-sum representation `\eqref{eq_7}`:
$\tilde{\eta}(\mathbf{u})(y) = \sum_{i} u_i \chi_{I_{N,i}}(y)$. -/
theorem stepFun_eq_sum_indicator {N : ℕ} [NeZero N] (u : Fin N → ℝ) (y : I) :
    stepFun u y = ∑ i : Fin N, u i * (cellFin N ⁻¹' {i}).indicator 1 y := by
  classical
  rw [stepFun_apply]
  symm
  rw [Finset.sum_eq_single_of_mem (cellFin N y) (Finset.mem_univ _)]
  · have hy : y ∈ cellFin N ⁻¹' {cellFin N y} := rfl
    rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
  · intro i _ hi
    have hnot : y ∉ cellFin N ⁻¹' {i} := fun h ↦ hi (Set.mem_singleton_iff.mp h).symm
    rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Composition identity `\eqref{eq_8}`:
$f(\tilde{\eta}(\mathbf{u})(y)) = \tilde{\eta}(f \circ \mathbf{u})(y)$. -/
theorem stepFun_comp {N : ℕ} [NeZero N] (f : ℝ → ℝ) (u : Fin N → ℝ) (y : I) :
    f (stepFun u y) = stepFun (fun i ↦ f (u i)) y := by
  rw [stepFun_apply, stepFun_apply]

/-- `stepFun u` is measurable on `I`. -/
theorem measurable_stepFun {N : ℕ} [NeZero N] (u : Fin N → ℝ) : Measurable (stepFun u) := by
  rw [stepFun_def]
  exact (measurable_of_countable u).comp measurable_cellFin

/-- `stepFun u` is bounded and hence in `L^q(I)` for every `q : ℝ≥0∞`. -/
theorem memLp_stepFun {N : ℕ} [NeZero N] (q : ℝ≥0∞) (u : Fin N → ℝ) :
    MemLp (stepFun u) q (volume : Measure I) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|)
  have hM : ∀ y : I, ‖stepFun u y‖ ≤ M := fun y ↦ by
    rw [Real.norm_eq_abs, stepFun_apply]
    exact Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ (cellFin N y))
  exact MemLp.of_bound (measurable_stepFun u).aestronglyMeasurable M (ae_of_all _ hM)

/-- Cell-wise integral of a `stepFun` over cell `i` is `u i / N`. -/
theorem setIntegral_cell_stepFun {N : ℕ} [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    ∫ y in cellFin N ⁻¹' {i}, stepFun u y = (N : ℝ)⁻¹ * u i := by
  have hset : EqOn (stepFun u) (fun _ ↦ u i) (cellFin N ⁻¹' {i}) := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    rw [stepFun_apply, hy]
  have hm : MeasurableSet (cellFin N ⁻¹' {i}) := by
    rw [preimage_cellFin_singleton]
    exact measurableSet_preimage_cellIdx N (i : ℕ)
  rw [setIntegral_congr_fun hm hset, setIntegral_const, smul_eq_mul, measureReal_def,
    preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Integral of `stepFun u` over the unit interval `I` equals the mean `N⁻¹ ∑ i, u i`. -/
theorem integral_stepFun {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    ∫ y : I, stepFun u y = (N : ℝ)⁻¹ * ∑ i : Fin N, u i := by
  classical
  have hsum : stepFun u = ∑ i : Fin N, (cellFin N ⁻¹' {i}).indicator (fun _ ↦ u i) := by
    funext y
    rw [Finset.sum_apply, stepFun_eq_sum_indicator]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable ((cellFin N ⁻¹' {i}).indicator (fun _ : I ↦ u i)) volume := fun i _ ↦
    (integrable_const (u i)).indicator
      (measurable_cellFin (measurableSet_singleton i))
  rw [hsum]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurable_cellFin (measurableSet_singleton i)), smul_eq_mul,
    measureReal_def, preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `stepFunLp q u` embeds `u : Fin N → ℝ` as an element of `Lp ℝ q volume`. -/
def stepFunLp {N : ℕ} [NeZero N] (q : ℝ≥0∞) (u : Fin N → ℝ) :
    Lp ℝ q (volume : Measure I) :=
  (memLp_stepFun q u).toLp (stepFun u)

theorem stepFunLp_def {N : ℕ} [NeZero N] (q : ℝ≥0∞) (u : Fin N → ℝ) :
    stepFunLp q u = (memLp_stepFun q u).toLp (stepFun u) := by
  rw [stepFunLp]

theorem coeFn_stepFunLp {N : ℕ} [NeZero N] (q : ℝ≥0∞) (u : Fin N → ℝ) :
    (stepFunLp q u : I → ℝ) =ᵐ[volume] stepFun u := by
  rw [stepFunLp_def]
  exact (memLp_stepFun q u).coeFn_toLp

@[simp]
theorem stepFunLp_add {N : ℕ} [NeZero N] (q : ℝ≥0∞) (u v : Fin N → ℝ) :
    stepFunLp q (u + v) = stepFunLp q u + stepFunLp q v := by
  apply Lp.ext
  filter_upwards [coeFn_stepFunLp q (u + v), Lp.coeFn_add (stepFunLp q u) (stepFunLp q v),
    coeFn_stepFunLp q u, coeFn_stepFunLp q v] with y huv hadd hu hv
  rw [huv, hadd, Pi.add_apply, hu, hv]
  simp [stepFun_apply]

@[simp]
theorem stepFunLp_smul {N : ℕ} [NeZero N] (q : ℝ≥0∞) (c : ℝ) (u : Fin N → ℝ) :
    stepFunLp q (c • u) = c • stepFunLp q u := by
  apply Lp.ext
  filter_upwards [coeFn_stepFunLp q (c • u), Lp.coeFn_smul c (stepFunLp q u),
    coeFn_stepFunLp q u] with y hcu hsmul hu
  rw [hcu, hsmul, Pi.smul_apply, hu]
  simp [stepFun_apply]

/-- Bundled continuous linear map embedding `Fin N → ℝ` into `Lp ℝ q (volume : Measure I)`. -/
def stepFunLpCLM {N : ℕ} [NeZero N] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (Fin N → ℝ) →L[ℝ] Lp ℝ q (volume : Measure I) :=
  { toFun := stepFunLp q
    map_add' := stepFunLp_add q
    map_smul' := stepFunLp_smul q
    cont := LinearMap.continuous_of_finiteDimensional
      { toFun := stepFunLp q
        map_add' := stepFunLp_add q
        map_smul' := stepFunLp_smul q } }

@[simp]
theorem stepFunLpCLM_apply {N : ℕ} [NeZero N] (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : Fin N → ℝ) :
    stepFunLpCLM q u = stepFunLp q u := by
  rw [stepFunLpCLM]
  rfl

/-- Squared $L^2(I)$ norm of `stepFunLp 2 u` equals $N^{-1} \sum_i u_i^2$. -/
theorem norm_stepFunLp_sq {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    ‖stepFunLp 2 u‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, u i ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
  have hcongr : ∫ y : I, ‖(stepFunLp 2 u : I → ℝ) y‖ ^ 2 =
      ∫ y : I, stepFun (fun i ↦ u i ^ 2) y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stepFunLp 2 u] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs, stepFun_apply, stepFun_apply]
  rw [hcongr, integral_stepFun]

/-- $L^2(I)$ inner product of `stepFunLp 2 u` and `stepFunLp 2 v` equals $N^{-1} \sum_i u_i v_i$. -/
theorem inner_stepFunLp_eq {N : ℕ} [NeZero N] (u v : Fin N → ℝ) :
    ⟪stepFunLp 2 u, stepFunLp 2 v⟫_ℝ = (N : ℝ)⁻¹ * ∑ i : Fin N, u i * v i := by
  rw [L2.inner_def]
  have hcongr : ∫ y : I, ⟪(stepFunLp 2 u : I → ℝ) y, (stepFunLp 2 v : I → ℝ) y⟫_ℝ =
      ∫ y : I, stepFun (fun i ↦ u i * v i) y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stepFunLp 2 u, coeFn_stepFunLp 2 v] with y hu hv
    rw [hu, hv, RCLike.inner_apply, conj_trivial, mul_comm, stepFun_apply, stepFun_apply,
      stepFun_apply]
  rw [hcongr, integral_stepFun]

/-- Induced $N \times N$ block matrix `\eqref{eq:Aij-from-W}`:
$(W_N)_{ij} = N^2 \int_{I_{N,i} \times I_{N,j}} W(y,y')\,dy\,dy' \in [0,1]$. -/
def inducedBlockMatrix (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (i j : Fin N) : I :=
  ⟨(N : ℝ) ^ 2 *
      ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}), W p.1 p.2 ∂(volume.prod volume),
    by
      have hnonneg : 0 ≤ ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}),
          W p.1 p.2 ∂(volume.prod volume) :=
        setIntegral_nonneg
          (((measurableSet_preimage_cellIdx N i.1).congr
            (by rw [preimage_cellFin_singleton])).prod
            ((measurableSet_preimage_cellIdx N j.1).congr
              (by rw [preimage_cellFin_singleton])))
          fun p _ ↦ W.nonneg p.1 p.2
      exact mul_nonneg (by positivity) hnonneg,
    by
      let s := (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j})
      have hint : IntegrableOn (fun p : I × I ↦ W p.1 p.2) s (volume.prod volume) :=
        W.toSymmKernel.integrable_uncurry.integrableOn
      have hone : IntegrableOn (fun _ : I × I ↦ (1 : ℝ)) s (volume.prod volume) :=
        integrableOn_const (C := 1) (measure_ne_top _ _)
      have hle : ∫ p in s, W p.1 p.2 ∂(volume.prod volume) ≤
          ∫ _ in s, (1 : ℝ) ∂(volume.prod volume) :=
        setIntegral_mono hint hone fun p ↦ W.le_one p.1 p.2
      have hvol : (volume.prod volume).real s = ((N : ℝ) ^ 2)⁻¹ := by
        rw [measureReal_def, Measure.prod_prod, preimage_cellFin_singleton,
          preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
          volume_preimage_cellIdx j.isLt, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        ring
      rw [setIntegral_const, smul_eq_mul, mul_one, hvol] at hle
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      calc (N : ℝ) ^ 2 * ∫ p in s, W p.1 p.2 ∂(volume.prod volume)
          ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hN)⟩

theorem inducedBlockMatrix_apply (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (i j : Fin N) :
    (inducedBlockMatrix W N i j : ℝ) =
      (N : ℝ) ^ 2 *
        ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}), W p.1 p.2 ∂(volume.prod volume) := by
  rw [inducedBlockMatrix]

/-- `inducedBlockMatrix W N` is symmetric. -/
theorem inducedBlockMatrix_symm (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (i j : Fin N) : inducedBlockMatrix W N i j = inducedBlockMatrix W N j i := by
  apply Subtype.ext
  simp only [inducedBlockMatrix_apply]
  congr 1
  have h1 : ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}), W p.1 p.2 ∂(volume.prod volume) =
      W.toSymmKernel.rectIntegral volume (cellFin N ⁻¹' {i}) (cellFin N ⁻¹' {j}) := by
    rw [SymmKernel.rectIntegral_def, Graphon.coe_toSymmKernel]
  have h2 : ∫ p in (cellFin N ⁻¹' {j}) ×ˢ (cellFin N ⁻¹' {i}), W p.1 p.2 ∂(volume.prod volume) =
      W.toSymmKernel.rectIntegral volume (cellFin N ⁻¹' {j}) (cellFin N ⁻¹' {i}) := by
    rw [SymmKernel.rectIntegral_def, Graphon.coe_toSymmKernel]
  rw [h1, h2, W.toSymmKernel.rectIntegral_comm]

/-- Each entry of `inducedBlockMatrix W N` equals the set average over the cell rectangle. -/
theorem inducedBlockMatrix_eq_setAverage (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (i j : Fin N) :
    (inducedBlockMatrix W N i j : ℝ) =
      ⨍ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}), W p.1 p.2 ∂(volume.prod volume) := by
  rw [inducedBlockMatrix_apply, setAverage_eq, measureReal_def, Measure.prod_prod,
    preimage_cellFin_singleton, preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
    volume_preimage_cellIdx j.isLt, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  field_simp

/-- The step graphon $W_N = \eta((W_N)_{ij})$ induced by $W$ on the $N$-cell equipartition. -/
def inducedStepGraphon (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N] :
    Graphon I (volume : Measure I) :=
  stepGraphonMap (inducedBlockMatrix W N) (inducedBlockMatrix_symm W N)

theorem inducedStepGraphon_def (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N] :
    inducedStepGraphon W N =
      stepGraphonMap (inducedBlockMatrix W N) (inducedBlockMatrix_symm W N) := by
  rw [inducedStepGraphon]

@[simp, grind =]
theorem inducedStepGraphon_apply (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (y y' : I) :
    inducedStepGraphon W N y y' =
      (inducedBlockMatrix W N (cellFin N y) (cellFin N y') : ℝ) := by
  rw [inducedStepGraphon_def, stepGraphonMap_apply]

/-- Rectangle integral preservation for `inducedStepGraphon W N`. -/
theorem rectIntegral_inducedStepGraphon (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (i j : Fin N) :
    ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}),
        inducedStepGraphon W N p.1 p.2 ∂(volume.prod volume) =
      ∫ p in (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j}), W p.1 p.2 ∂(volume.prod volume) := by
  let s := (cellFin N ⁻¹' {i}) ×ˢ (cellFin N ⁻¹' {j})
  have hs_meas : MeasurableSet s :=
    (measurable_cellFin (measurableSet_singleton i)).prod
      (measurable_cellFin (measurableSet_singleton j))
  have hconst : EqOn (fun p : I × I ↦ inducedStepGraphon W N p.1 p.2)
      (fun _ ↦ (inducedBlockMatrix W N i j : ℝ)) s := fun p hp ↦ by
    dsimp only [s] at hp
    simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hp
    dsimp only
    rw [inducedStepGraphon_apply, hp.1, hp.2]
  have hvol : (volume.prod volume).real s = ((N : ℝ) ^ 2)⁻¹ := by
    rw [measureReal_def, Measure.prod_prod, preimage_cellFin_singleton,
      preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt,
      volume_preimage_cellIdx j.isLt, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    ring
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [setIntegral_congr_fun hs_meas hconst, setIntegral_const, smul_eq_mul, hvol,
    inducedBlockMatrix_apply, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN), one_mul]

/-- Total integral of `inducedStepGraphon W N` over $I^2$ equals that of $W$. -/
theorem integral_inducedStepGraphon_eq (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N] :
    ∫ p : I × I, inducedStepGraphon W N p.1 p.2 ∂(volume.prod volume) =
      ∫ p : I × I, W p.1 p.2 ∂(volume.prod volume) := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin N × Fin N)) : Set (Fin N × Fin N)).PairwiseDisjoint
      (fun ij : Fin N × Fin N ↦ (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) := by
    intro ij₁ _ ij₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff] at hp₁ hp₂
    exact hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))
  have hcov : (⋃ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
      (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff, exists_true_left, Set.mem_univ, iff_true]
    exact ⟨(cellFin N p.1, cellFin N p.2), rfl, rfl⟩
  have hmeas : ∀ ij : Fin N × Fin N,
      MeasurableSet ((cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) := fun ij ↦
    (measurable_cellFin (measurableSet_singleton ij.1)).prod
      (measurable_cellFin (measurableSet_singleton ij.2))
  have hL : ∫ p : I × I, inducedStepGraphon W N p.1 p.2 ∂(volume.prod volume) =
      ∑ ij : Fin N × Fin N, ∫ p in (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2}),
        inducedStepGraphon W N p.1 p.2 ∂(volume.prod volume) := by
    have h_int : ∀ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
        IntegrableOn (fun p : I × I ↦ inducedStepGraphon W N p.1 p.2)
          ((cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) (volume.prod volume) := fun ij _ ↦
      (inducedStepGraphon W N).toSymmKernel.integrable_uncurry.integrableOn
    rw [← setIntegral_univ, ← hcov]
    exact integral_biUnion_finset Finset.univ (fun ij _ ↦ hmeas ij) hdisj h_int
  have hR : ∫ p : I × I, W p.1 p.2 ∂(volume.prod volume) =
      ∑ ij : Fin N × Fin N, ∫ p in (cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2}),
        W p.1 p.2 ∂(volume.prod volume) := by
    have h_int : ∀ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
        IntegrableOn (fun p : I × I ↦ W p.1 p.2)
          ((cellFin N ⁻¹' {ij.1}) ×ˢ (cellFin N ⁻¹' {ij.2})) (volume.prod volume) := fun ij _ ↦
      W.toSymmKernel.integrable_uncurry.integrableOn
    rw [← setIntegral_univ, ← hcov]
    exact integral_biUnion_finset Finset.univ (fun ij _ ↦ hmeas ij) hdisj h_int
  rw [hL, hR]
  refine Finset.sum_congr rfl fun ij _ ↦ rectIntegral_inducedStepGraphon W N ij.1 ij.2

end StepGraphons

/-! ### 3. Graphon Weighted Degree, Integral Operators, and $L^q$ Lipschitz Bounds -/

section GraphonOperators

/-- Weighted degree function `\eqref{eq:def-s(y)}` of a graphon:
$s(y) = \int_0^1 W(y, y')\,dy'$. -/
def graphonWeightedDegree (W : Graphon I (volume : Measure I)) (y : I) : ℝ :=
  ∫ y' : I, W y y'

theorem graphonWeightedDegree_def (W : Graphon I (volume : Measure I)) :
    graphonWeightedDegree W = fun y ↦ ∫ y' : I, W y y' := by
  funext y
  rw [graphonWeightedDegree]

theorem graphonWeightedDegree_nonneg (W : Graphon I (volume : Measure I)) (y : I) :
    0 ≤ graphonWeightedDegree W y := by
  rw [graphonWeightedDegree_def]
  exact integral_nonneg fun y' ↦ W.nonneg y y'

theorem graphonWeightedDegree_le_one (W : Graphon I (volume : Measure I)) (y : I) :
    graphonWeightedDegree W y ≤ 1 := by
  have hmeas : Measurable (fun y' : I ↦ W y y') :=
    W.measurable.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun y' : I ↦ W y y') volume :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun y' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg y y')]
      exact W.le_one y y')
  calc graphonWeightedDegree W y = ∫ y' : I, W y y' := by rw [graphonWeightedDegree_def]
    _ ≤ ∫ _ : I, (1 : ℝ) := integral_mono hint (integrable_const 1) fun y' ↦ W.le_one y y'
    _ = 1 := by simp

theorem abs_graphonWeightedDegree_le_one (W : Graphon I (volume : Measure I)) (y : I) :
    |graphonWeightedDegree W y| ≤ 1 := by
  rw [abs_of_nonneg (graphonWeightedDegree_nonneg W y)]
  exact graphonWeightedDegree_le_one W y

theorem measurable_graphonWeightedDegree (W : Graphon I (volume : Measure I)) :
    Measurable (graphonWeightedDegree W) := by
  rw [graphonWeightedDegree_def]
  exact (W.measurable.stronglyMeasurable.integral_prod_right).measurable

theorem memLp_graphonWeightedDegree (W : Graphon I (volume : Measure I)) (p : ℝ≥0∞) :
    MemLp (graphonWeightedDegree W) p (volume : Measure I) :=
  MemLp.of_bound (measurable_graphonWeightedDegree W).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_graphonWeightedDegree_le_one W y)

/-- Total integral of `graphonWeightedDegree W` over $I$ equals $\int_{I^2} W$. -/
theorem integral_graphonWeightedDegree_eq (W : Graphon I (volume : Measure I)) :
    ∫ y : I, graphonWeightedDegree W y = ∫ p : I × I, W p.1 p.2 ∂(volume.prod volume) := by
  rw [graphonWeightedDegree_def]
  exact (integral_prod (fun p : I × I ↦ W p.1 p.2) W.toSymmKernel.integrable_uncurry).symm

/-- Raw integral coupling operator `\eqref{eq_36}`:
$[\tilde{K}(u)](y) = \int_I W(y, y') G(u(y), u(y'))\,dy'$. -/
def graphonCouplingMap (W : Graphon I (volume : Measure I)) (G : ℝ → ℝ → ℝ) (u : I → ℝ)
    (y : I) : ℝ :=
  ∫ y' : I, W y y' * G (u y) (u y')

theorem graphonCouplingMap_def (W : Graphon I (volume : Measure I)) (G : ℝ → ℝ → ℝ)
    (u : I → ℝ) :
    graphonCouplingMap W G u = fun y ↦ ∫ y' : I, W y y' * G (u y) (u y') := by
  funext y
  rw [graphonCouplingMap]

/-- Raw graphon ODE vector field `\eqref{eq4}` on functions $I \to \mathbb{R}$:
$y \mapsto f(u(y)) + \int_I W(y, y') G(u(y), u(y'))\,dy'$. -/
def graphonRHSMap (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (W : Graphon I (volume : Measure I))
    (u : I → ℝ) (y : I) : ℝ :=
  f (u y) + graphonCouplingMap W G u y

theorem graphonRHSMap_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (W : Graphon I (volume : Measure I))
    (u : I → ℝ) :
    graphonRHSMap f G W u = fun y ↦ f (u y) + graphonCouplingMap W G u y := by
  funext y
  rw [graphonRHSMap]

private lemma integrable_of_memLp_one {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) : Integrable (u : I → ℝ) volume :=
  (Lp.memLp u).integrable (Fact.out : 1 ≤ q)

private lemma volume_real_univ_unitInterval : (volume : Measure I).real Set.univ = 1 := by
  simp [measureReal_def]

private lemma integral_abs_le_norm_lp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) : ∫ y : I, |u y| ≤ ‖u‖ := by
  have h := MeasureTheory.Lp.integral_norm_le_mul_norm u
  simpa only [Real.norm_eq_abs, measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using h

private lemma aesm_coupling_prod {G : ℝ → ℝ → ℝ} {LG : ℝ} (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {u : I → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun p : I × I ↦ W p.1 p.2 * G (u p.1) (u p.2))
      (volume.prod volume) := by
  have hW : AEStronglyMeasurable (fun p : I × I ↦ W p.1 p.2) (volume.prod volume) :=
    W.measurable.aestronglyMeasurable
  have hu1 : AEStronglyMeasurable (fun p : I × I ↦ u p.1) (volume.prod volume) :=
    hu.comp_fst
  have hu2 : AEStronglyMeasurable (fun p : I × I ↦ u p.2) (volume.prod volume) :=
    hu.comp_snd
  have hpair : AEStronglyMeasurable (fun p : I × I ↦ (u p.1, u p.2)) (volume.prod volume) :=
    hu1.prodMk hu2
  exact hW.mul (hG.continuous.comp_aestronglyMeasurable hpair)

/-- Post-composition by a self-Lipschitz map `f` preserves membership in $L^q(I)$. -/
theorem memLp_comp_selfLipschitz {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf)
    {q : ℝ≥0∞} (u : Lp ℝ q (volume : Measure I)) :
    MemLp (fun y : I ↦ f (u y)) q (volume : Measure I) := by
  have hmeas : AEStronglyMeasurable (fun y : I ↦ f (u y)) volume :=
    hf.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hdom : MemLp (fun y : I ↦ |f 0| + Lf * ‖(u : I → ℝ) y‖) q (volume : Measure I) :=
    (memLp_const |f 0|).add ((Lp.memLp u).norm.const_mul Lf)
  refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  simpa [Real.norm_eq_abs] using hf.abs_le (u y)

/-- The integral coupling operator preserves membership in $L^q(I)$. -/
theorem memLp_graphonCouplingMap {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (W : Graphon I (volume : Measure I))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (volume : Measure I)) :
    MemLp (graphonCouplingMap W G u) q (volume : Measure I) := by
  have hprod : AEStronglyMeasurable (fun p : I × I ↦ W p.1 p.2 * G (u p.1) (u p.2))
      (volume.prod volume) :=
    aesm_coupling_prod hG W (Lp.aestronglyMeasurable u)
  have hmeas : AEStronglyMeasurable (graphonCouplingMap W G u) volume := by
    rw [graphonCouplingMap_def]
    exact hprod.integral_prod_right'
  have hu1 : Integrable (fun y' : I ↦ |u y'|) volume :=
    (integrable_of_memLp_one u).norm
  let C₀ : ℝ := |G 0 0| + LG * ∫ y' : I, |u y'|
  have hdom : MemLp (fun y : I ↦ C₀ + LG * ‖(u : I → ℝ) y‖) q (volume : Measure I) :=
    (memLp_const C₀).add ((Lp.memLp u).norm.const_mul LG)
  refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  have hslice_meas : AEStronglyMeasurable (fun y' : I ↦ W y y' * G (u y) (u y')) volume :=
    ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))
  have hbound_y' : ∀ y' : I, ‖W y y' * G (u y) (u y')‖ ≤
      (|G 0 0| + LG * |u y|) + LG * |u y'| := fun y' ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
    calc W y y' * |G (u y) (u y')|
        ≤ 1 * |G (u y) (u y')| := mul_le_mul_of_nonneg_right (W.le_one y y') (abs_nonneg _)
      _ = |G (u y) (u y')| := one_mul _
      _ ≤ |G 0 0| + LG * (|u y| + |u y'|) := hG.abs_le (u y) (u y')
      _ = (|G 0 0| + LG * |u y|) + LG * |u y'| := by ring
  have hslice_int : Integrable (fun y' : I ↦ W y y' * G (u y) (u y')) volume :=
    ((integrable_const (|G 0 0| + LG * |u y|)).add (hu1.const_mul LG)).mono' hslice_meas
      (ae_of_all _ hbound_y')
  have hbound_int : Integrable (fun y' : I ↦ (|G 0 0| + LG * |u y|) + LG * |u y'|) volume :=
    (integrable_const _).add (hu1.const_mul LG)
  calc ‖graphonCouplingMap W G u y‖
      = ‖∫ y' : I, W y y' * G (u y) (u y')‖ := by rw [graphonCouplingMap_def]
    _ ≤ ∫ y' : I, ‖W y y' * G (u y) (u y')‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y' : I, ((|G 0 0| + LG * |u y|) + LG * |u y'|) :=
        integral_mono hslice_int.norm hbound_int hbound_y'
    _ = C₀ + LG * ‖(u : I → ℝ) y‖ := by
        rw [integral_add (integrable_const _) (hu1.const_mul LG), integral_const,
          integral_const_mul, smul_eq_mul, volume_real_univ_unitInterval, one_mul,
          Real.norm_eq_abs]
        dsimp only [C₀]
        ring

/-- Coupling operator $\tilde{K} : L^q(I) \to L^q(I)$ on `MeasureTheory.Lp`. -/
def graphonCouplingLp (G : ℝ → ℝ → ℝ) {LG : ℝ} (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) : Lp ℝ q (volume : Measure I) :=
  (memLp_graphonCouplingMap hG W u).toLp (graphonCouplingMap W G u)

theorem graphonCouplingLp_def (G : ℝ → ℝ → ℝ) {LG : ℝ} (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) :
    graphonCouplingLp G hG W q u =
      (memLp_graphonCouplingMap hG W u).toLp (graphonCouplingMap W G u) := by
  rw [graphonCouplingLp]

theorem coeFn_graphonCouplingLp (G : ℝ → ℝ → ℝ) {LG : ℝ} (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) :
    (graphonCouplingLp G hG W q u : I → ℝ) =ᵐ[volume] graphonCouplingMap W G u := by
  rw [graphonCouplingLp_def]
  exact (memLp_graphonCouplingMap hG W u).coeFn_toLp

/-- Graphon ODE vector field `\eqref{eq4}` as an autonomous map $L^q(I) \to L^q(I)$. -/
def graphonRHSLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) : Lp ℝ q (volume : Measure I) :=
  (memLp_comp_selfLipschitz hf u).toLp (fun y ↦ f (u y)) + graphonCouplingLp G hG W q u

theorem graphonRHSLp_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) :
    graphonRHSLp f G hf hG W q u =
      (memLp_comp_selfLipschitz hf u).toLp (fun y ↦ f (u y)) +
        graphonCouplingLp G hG W q u := by
  rw [graphonRHSLp]

theorem coeFn_graphonRHSLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ q (volume : Measure I)) :
    (graphonRHSLp f G hf hG W q u : I → ℝ) =ᵐ[volume] graphonRHSMap f G W u := by
  rw [graphonRHSLp_def]
  filter_upwards [Lp.coeFn_add ((memLp_comp_selfLipschitz hf u).toLp (fun y ↦ f (u y)))
      (graphonCouplingLp G hG W q u),
    (memLp_comp_selfLipschitz hf u).coeFn_toLp,
    coeFn_graphonCouplingLp G hG W q u] with y hadd hf0 hK
  rw [hadd, Pi.add_apply, hf0, hK, graphonRHSMap_def]

/-- Norm bound at zero for `graphonRHSLp`: `‖F(0)‖ ≤ |f 0| + |G 0 0|`. -/
theorem norm_graphonRHSLp_zero_le (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖graphonRHSLp f G hf hG W q 0‖ ≤ |f 0| + |G 0 0| := by
  have hbound : ∀ᵐ y ∂(volume : Measure I),
      ‖(graphonRHSLp f G hf hG W q 0 : I → ℝ) y‖ ≤ |f 0| + |G 0 0| := by
    filter_upwards [coeFn_graphonRHSLp f G hf hG W q 0, Lp.coeFn_zero ℝ q volume] with y hy hz
    have hy0 : (0 : Lp ℝ q (volume : Measure I)) y = 0 := hz
    rw [hy, graphonRHSMap_def, graphonCouplingMap_def]
    simp only [hy0, Real.norm_eq_abs]
    have hK : |∫ y' : I, W y y' * G 0 ((0 : Lp ℝ q (volume : Measure I)) y')| ≤ |G 0 0| := by
      have hsub : (fun y' : I ↦ W y y' * G 0 ((0 : Lp ℝ q (volume : Measure I)) y')) =ᵐ[volume]
          fun y' : I ↦ W y y' * G 0 0 := by
        filter_upwards [Lp.coeFn_zero ℝ q volume] with y' hy'
        have hy'0 : (0 : Lp ℝ q (volume : Measure I)) y' = 0 := hy'
        rw [hy'0]
      rw [integral_congr_ae hsub, integral_mul_const, abs_mul,
        show ∫ y' : I, W y y' = graphonWeightedDegree W y by rw [graphonWeightedDegree_def]]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_graphonWeightedDegree_le_one W y)
    exact (abs_add_le _ _).trans (add_le_add le_rfl hK)
  have hle := Lp.norm_le_of_ae_bound (add_nonneg (abs_nonneg _) (abs_nonneg _)) hbound
  simpa [measureUnivNNReal] using hle

/-- Pointwise a.e. difference bound for `graphonRHSLp`. -/
theorem ae_norm_graphonRHSLp_sub_le (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u v : Lp ℝ q (volume : Measure I)) :
    ∀ᵐ y ∂(volume : Measure I),
      ‖((graphonRHSLp f G hf hG W q u - graphonRHSLp f G hf hG W q v :
          Lp ℝ q (volume : Measure I)) : I → ℝ) y‖ ≤
        (Lf + LG) * ‖((u - v : Lp ℝ q (volume : Measure I)) : I → ℝ) y‖ + LG * ‖u - v‖ := by
  have huv_int : Integrable (fun y' : I ↦ |u y' - v y'|) volume :=
    ((integrable_of_memLp_one u).sub (integrable_of_memLp_one v)).norm
  have hnorm_uv : ∫ y' : I, |u y' - v y'| ≤ ‖u - v‖ := by
    calc ∫ y' : I, |u y' - v y'|
        = ∫ y' : I, |(u - v : Lp ℝ q (volume : Measure I)) y'| := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub u v] with y' hy'
          rw [hy', Pi.sub_apply]
      _ ≤ ‖u - v‖ := integral_abs_le_norm_lp (u - v)
  filter_upwards [Lp.coeFn_sub (graphonRHSLp f G hf hG W q u) (graphonRHSLp f G hf hG W q v),
    coeFn_graphonRHSLp f G hf hG W q u, coeFn_graphonRHSLp f G hf hG W q v,
    Lp.coeFn_sub u v] with y hsub hu_rhs hv_rhs huv
  rw [hsub, Pi.sub_apply, hu_rhs, hv_rhs, huv, Pi.sub_apply, graphonRHSMap_def,
    graphonRHSMap_def, graphonCouplingMap_def, graphonCouplingMap_def, Real.norm_eq_abs,
    Real.norm_eq_abs]
  dsimp only
  have hf_le : |f (u y) - f (v y)| ≤ Lf * |u y - v y| := hf (u y) (v y)
  have hmeas_u : AEStronglyMeasurable (fun y' : I ↦ W y y' * G (u y) (u y')) volume :=
    ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))
  have hmeas_v : AEStronglyMeasurable (fun y' : I ↦ W y y' * G (v y) (v y')) volume :=
    ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v))
  have hint_u : Integrable (fun y' : I ↦ W y y' * G (u y) (u y')) volume :=
    ((integrable_const (|G 0 0| + LG * |u y|)).add
      ((integrable_of_memLp_one u).norm.const_mul LG)).mono' hmeas_u (ae_of_all _ fun y' ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
      exact (mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y')).trans
        ((hG.abs_le (u y) (u y')).trans_eq (by
          simp only [Pi.add_apply, Real.norm_eq_abs]; ring)))
  have hint_v : Integrable (fun y' : I ↦ W y y' * G (v y) (v y')) volume :=
    ((integrable_const (|G 0 0| + LG * |v y|)).add
      ((integrable_of_memLp_one v).norm.const_mul LG)).mono' hmeas_v (ae_of_all _ fun y' ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
      exact (mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y')).trans
        ((hG.abs_le (v y) (v y')).trans_eq (by
          simp only [Pi.add_apply, Real.norm_eq_abs]; ring)))
  have hK_le : |(∫ y' : I, W y y' * G (u y) (u y')) - (∫ y' : I, W y y' * G (v y) (v y'))| ≤
      LG * |u y - v y| + LG * ‖u - v‖ := by
    rw [← integral_sub hint_u hint_v]
    have hdiff_le : ∀ y' : I, |W y y' * G (u y) (u y') - W y y' * G (v y) (v y')| ≤
        LG * |u y - v y| + LG * |u y' - v y'| := fun y' ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg y y')]
      calc W y y' * |G (u y) (u y') - G (v y) (v y')|
          ≤ 1 * |G (u y) (u y') - G (v y) (v y')| :=
            mul_le_mul_of_nonneg_right (W.le_one y y') (abs_nonneg _)
        _ = |G (u y) (u y') - G (v y) (v y')| := one_mul _
        _ ≤ LG * (|u y - v y| + |u y' - v y'|) := hG.abs_sub_le_add (u y) (u y') (v y) (v y')
        _ = LG * |u y - v y| + LG * |u y' - v y'| := by ring
    have hint_dom : Integrable (fun y' : I ↦ LG * |u y - v y| + LG * |u y' - v y'|) volume :=
      (integrable_const _).add (huv_int.const_mul LG)
    calc |∫ y' : I, (W y y' * G (u y) (u y') - W y y' * G (v y) (v y'))|
        ≤ ∫ y' : I, |W y y' * G (u y) (u y') - W y y' * G (v y) (v y')| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun y' : I ↦ W y y' * G (u y) (u y') - W y y' * G (v y) (v y'))
      _ ≤ ∫ y' : I, (LG * |u y - v y| + LG * |u y' - v y'|) :=
          integral_mono (hint_u.sub hint_v).norm hint_dom hdiff_le
      _ = LG * |u y - v y| + LG * ∫ y' : I, |u y' - v y'| := by
          rw [integral_add (integrable_const _) (huv_int.const_mul LG), integral_const,
            integral_const_mul, smul_eq_mul, volume_real_univ_unitInterval, one_mul]
      _ ≤ LG * |u y - v y| + LG * ‖u - v‖ := by gcongr; exact hG.nonneg
  calc |(f (u y) + ∫ y' : I, W y y' * G (u y) (u y')) -
        (f (v y) + ∫ y' : I, W y y' * G (v y) (v y'))|
      = |(f (u y) - f (v y)) +
          ((∫ y' : I, W y y' * G (u y) (u y')) - (∫ y' : I, W y y' * G (v y) (v y')))| := by
          ring_nf
    _ ≤ |f (u y) - f (v y)| +
          |(∫ y' : I, W y y' * G (u y) (u y')) - (∫ y' : I, W y y' * G (v y) (v y'))| :=
        abs_add_le _ _
    _ ≤ Lf * |u y - v y| + (LG * |u y - v y| + LG * ‖u - v‖) := add_le_add hf_le hK_le
    _ = (Lf + LG) * |u y - v y| + LG * ‖u - v‖ := by ring

/-- Global Lipschitz bound `‖F(u) - F(v)‖_q ≤ (Lf + 2 * LG) * ‖u - v‖_q` for `graphonRHSLp`. -/
theorem norm_graphonRHSLp_sub_le (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u v : Lp ℝ q (volume : Measure I)) :
    ‖graphonRHSLp f G hf hG W q u - graphonRHSLp f G hf hG W q v‖ ≤
      (Lf + 2 * LG) * ‖u - v‖ := by
  let c : Lp ℝ q (volume : Measure I) := (memLp_const (‖u - v‖)).toLp (fun _ ↦ ‖u - v‖)
  have hc_norm : ‖c‖ ≤ ‖u - v‖ := by
    have hbd : ∀ᵐ y ∂(volume : Measure I), ‖(c : I → ℝ) y‖ ≤ ‖u - v‖ := by
      filter_upwards [(memLp_const (‖u - v‖)).coeFn_toLp] with y hy
      rw [hy, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg _) hbd
  have hae : ∀ᵐ y ∂(volume : Measure I),
      ‖((graphonRHSLp f G hf hG W q u - graphonRHSLp f G hf hG W q v :
          Lp ℝ q (volume : Measure I)) : I → ℝ) y‖ ≤
        (Lf + LG) * ‖((u - v : Lp ℝ q (volume : Measure I)) : I → ℝ) y‖ + LG * ‖(c : I → ℝ) y‖ := by
    filter_upwards [ae_norm_graphonRHSLp_sub_le f G hf hG W q u v,
      (memLp_const (‖u - v‖)).coeFn_toLp] with y hy hc
    rw [hc, norm_norm]
    exact hy
  have hbound := MeasureTheory.Lp.norm_le_add_of_ae_norm_le
    (add_nonneg hf.nonneg hG.nonneg) hG.nonneg hae
  calc ‖graphonRHSLp f G hf hG W q u - graphonRHSLp f G hf hG W q v‖
      ≤ (Lf + LG) * ‖u - v‖ + LG * ‖c‖ := hbound
    _ ≤ (Lf + LG) * ‖u - v‖ + LG * ‖u - v‖ := by gcongr; exact hG.nonneg
    _ = (Lf + 2 * LG) * ‖u - v‖ := by ring

/-- `graphonRHSLp` is globally Lipschitz on $L^q(I)$ with constant $L_f + 2 L_G$. -/
theorem lipschitzWith_graphonRHSLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    LipschitzWith ⟨Lf + 2 * LG, by linarith [hf.nonneg, hG.nonneg]⟩
      (graphonRHSLp f G hf hG W q) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_graphonRHSLp_sub_le f G hf hG W q u v

/-- Weakened `LipschitzWith` with constant $3 \max\{L_f, L_G\}$ matching the paper's constant
$3 L$. -/
theorem lipschitzWith_three_max_graphonRHSLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    LipschitzWith ⟨3 * max Lf LG, by linarith [hf.nonneg, le_max_left Lf LG]⟩
      (graphonRHSLp f G hf hG W q) :=
  (lipschitzWith_graphonRHSLp f G hf hG W q).weaken <| by
    change Lf + 2 * LG ≤ 3 * max Lf LG
    linarith [le_max_left Lf LG, le_max_right Lf LG]

end GraphonOperators

/-! ### 4. Dynamical System Solutions, Weak Formulation, and Reduction Operators -/

section SolutionsAndReductions

/-- A curve $\mathbf{x} : \mathbb{R} \to L^q(I)$ solves the graphon IVP `\eqref{eq4}` with
initial condition $\mathbf{g} \in L^q(I)$. -/
def IsGraphonSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) : Prop :=
  x 0 = g ∧ ∀ t : ℝ, HasDerivAt x (graphonRHSLp f G hf hG W q (x t)) t

@[simp, grind =]
theorem isGraphonSolution_iff (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) :
    IsGraphonSolution f G hf hG W q g x ↔
      x 0 = g ∧ ∀ t : ℝ, HasDerivAt x (graphonRHSLp f G hf hG W q (x t)) t := by
  rw [IsGraphonSolution]

/-- Mean-field $1/N$-normalized right-hand side for the finite-network ODE `\eqref{eq_1}`
matching the step-graphon integral equation `\eqref{eq:pre-graphon-dynamical-system}`:
$f(u_i) + \frac{1}{N} \sum_{j} A_{ij} G(u_i, u_j)$. -/
def finiteNetworkRHS (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  f (u i) + (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j)

theorem finiteNetworkRHS_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) :
    finiteNetworkRHS f G A u = fun i ↦
      f (u i) + (N : ℝ)⁻¹ * ∑ j : Fin N, A i j * G (u i) (u j) := by
  funext i
  rw [finiteNetworkRHS]

/-- Literal unnormalized finite-network RHS as printed in `\eqref{eq_20}` without $1/N$:
$f(u_i) + \sum_j A_{ij} G(u_i, u_j)$. -/
def unnormalizedFiniteNetworkRHS (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  f (u i) + ∑ j : Fin N, A i j * G (u i) (u j)

theorem unnormalizedFiniteNetworkRHS_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) :
    unnormalizedFiniteNetworkRHS f G A u = fun i ↦
      f (u i) + ∑ j : Fin N, A i j * G (u i) (u j) := by
  funext i
  rw [unnormalizedFiniteNetworkRHS]

/-- Solution predicate for the continuum-normalized finite-network IVP `\eqref{eq_1}`. -/
def IsFiniteNetworkSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ) : Prop :=
  xN 0 = gN ∧ ∀ t : ℝ, HasDerivAt xN (finiteNetworkRHS f G A (xN t)) t

@[simp, grind =]
theorem isFiniteNetworkSolution_iff (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ) :
    IsFiniteNetworkSolution f G A gN xN ↔
      xN 0 = gN ∧ ∀ t : ℝ, HasDerivAt xN (finiteNetworkRHS f G A (xN t)) t := by
  rw [IsFiniteNetworkSolution]

/-- Definition: a trajectory $\mathbf{x} \in H^1((0,T); L^2(I))$ (represented via
`TauCeti.EvolutionSpace`) is a weak solution of `\eqref{eq4}` with initial value $\mathbf{g} \in
L^2(I)$ if $\mathbf{x}(0) = \mathbf{g}$ and
$\langle \mathbf{x}'(t) - f(\mathbf{x}(t)) - \tilde{K}[\mathbf{x}(t)], \mathbf{v} \rangle = 0$
for all $\mathbf{v} \in L^2(I)$ and a.e. $t \in (0,T)$. -/
def IsWeakSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I))
    (x : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T) :
    Prop :=
  TauCeti.EvolutionSpace.toContinuousMap hT x ⟨0, le_rfl, hT.le⟩ = g ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : Lp ℝ 2 (volume : Measure I),
      TauCeti.EvolutionSpace.timeDeriv x t v -
        ⟪graphonRHSLp f G hf hG W 2 (TauCeti.EvolutionSpace.value x t), v⟫_ℝ = 0

@[simp, grind =]
theorem isWeakSolution_iff (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I))
    (x : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T) :
    IsWeakSolution f G hf hG W hT g x ↔
      TauCeti.EvolutionSpace.toContinuousMap hT x ⟨0, le_rfl, hT.le⟩ = g ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : Lp ℝ 2 (volume : Measure I),
          TauCeti.EvolutionSpace.timeDeriv x t v -
            ⟪graphonRHSLp f G hf hG W 2 (TauCeti.EvolutionSpace.value x t), v⟫_ℝ = 0 :=
  Iff.rfl

/-- Continuum-normalized discrete weighted degree $s_{Ni} = N^{-1} \sum_j A_{ij}$. -/
def discreteWeightedDegree {N : ℕ} (A : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, A i j

theorem discreteWeightedDegree_def {N : ℕ} (A : Fin N → Fin N → ℝ) :
    discreteWeightedDegree A = fun i ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, A i j := by
  funext i
  rw [discreteWeightedDegree]

/-- Unnormalized discrete weighted degree $\sum_j A_{ij}$ as printed in `\eqref{eq_45}`. -/
def unnormalizedDiscreteWeightedDegree {N : ℕ} (A : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, A i j

theorem unnormalizedDiscreteWeightedDegree_def {N : ℕ} (A : Fin N → Fin N → ℝ) :
    unnormalizedDiscreteWeightedDegree A = fun i ↦ ∑ j : Fin N, A i j := by
  funext i
  rw [unnormalizedDiscreteWeightedDegree]

/-- Discrete GBB reduction linear functional `\eqref{eq_45}`:
$\mathcal{L}_N(\mathbf{u}) = \frac{\sum_{i,j} A_{ij} u_i}{\sum_{i,j} A_{ij}}$. -/
def gbbDiscreteOp {N : ℕ} (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, A i j * u i) / (∑ i : Fin N, ∑ j : Fin N, A i j)

theorem gbbDiscreteOp_def {N : ℕ} (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) :
    gbbDiscreteOp A u =
      (∑ i : Fin N, ∑ j : Fin N, A i j * u i) / (∑ i : Fin N, ∑ j : Fin N, A i j) := by
  rw [gbbDiscreteOp]

/-- Continuum GBB reduction functional `\eqref{eq_48}`:
$\mathcal{L}(\mathbf{u}) = \frac{\int_0^1 s(y) u(y)\,dy}{\int_0^1 s(y)\,dy}$. -/
def gbbOp (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) : ℝ :=
  (∫ y : I, graphonWeightedDegree W y * u y) / (∫ y : I, graphonWeightedDegree W y)

theorem gbbOp_def (W : Graphon I (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I)) :
    gbbOp W u =
      (∫ y : I, graphonWeightedDegree W y * u y) / (∫ y : I, graphonWeightedDegree W y) := by
  rw [gbbOp]

/-- One-dimensional GBB/spectral reduced ODE vector field `\eqref{eq_46}`:
$u \mapsto f(u) + \beta G(u, u)$. -/
def gbbReducedRHS (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β u : ℝ) : ℝ :=
  f u + β * G u u

theorem gbbReducedRHS_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β u : ℝ) :
    gbbReducedRHS f G β u = f u + β * G u u := by
  rw [gbbReducedRHS]

/-- Solution predicate for the one-dimensional reduced ODE `\eqref{eq_46}`. -/
def IsGBBReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (gbbReducedRHS f G β (x t)) t

@[simp, grind =]
theorem isGBBReducedSolution_iff (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β x₀ : ℝ) (x : ℝ → ℝ) :
    IsGBBReducedSolution f G β x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (gbbReducedRHS f G β (x t)) t := by
  rw [IsGBBReducedSolution]

/-- Spectral reduction observable `\eqref{eq:def-R}`:
$\tilde{\mathcal{L}}(\mathbf{u}) = \int_0^1 a(y) u(y)\,dy$. -/
def spectralOp (a : I → ℝ) (u : Lp ℝ 2 (volume : Measure I)) : ℝ :=
  ∫ y : I, a y * u y

theorem spectralOp_def (a : I → ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    spectralOp a u = ∫ y : I, a y * u y := by
  rw [spectralOp]

/-- Paired eigenvalue $\alpha$ and normalized eigenfunction $a$ of a graphon $W$ satisfying
$\int_0^1 a(y)\,dy = 1$ and $\int_0^1 W(y, y') a(y)\,dy = \alpha a(y')$ a.e. -/
def IsGraphonEigenpair (W : Graphon I (volume : Measure I)) (α : ℝ) (a : I → ℝ) : Prop :=
  Integrable a volume ∧ (∫ y : I, a y = 1) ∧
    ∀ᵐ y' : I ∂volume, ∫ y : I, W y y' * a y = α * a y'

@[simp, grind =]
theorem isGraphonEigenpair_iff (W : Graphon I (volume : Measure I)) (α : ℝ) (a : I → ℝ) :
    IsGraphonEigenpair W α a ↔
      Integrable a volume ∧ (∫ y : I, a y = 1) ∧
        ∀ᵐ y' : I ∂volume, ∫ y : I, W y y' * a y = α * a y' := by
  rw [IsGraphonEigenpair]

end SolutionsAndReductions

end Papers.arxiv_2503_17268
