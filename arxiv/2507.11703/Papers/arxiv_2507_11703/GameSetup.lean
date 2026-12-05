module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko, Angelia Nedić, "Fast
   Distributed Nash Equilibrium Seeking in Monotone Games", arXiv:2507.11703,
   https://arxiv.org/abs/2507.11703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NormalMap
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convex Game Model, Lipschitz Pseudo-Gradients, Mixing Contraction, and Gap Function

This module formalizes the game-theoretic setup, communication graph mixing assumptions,
pseudo-gradient Lipschitz bounds, and variational gap function from Section 2 of Tatiana Tatarenko
and Angelia Nedić, *"Fast Distributed Nash Equilibrium Seeking in Monotone Games"*
(`arXiv:2507.11703`, `automatica.tex`), under standard Lean axioms.

## Main declarations

- **Game carriers and Nash/VI characterizations**: `jointSet`, `partialDeriv`, `pseudoGradient`,
  `IsNashEquilibrium`, `IsConvexGame`, `IsBoundedGame`,
  `isNashEquilibrium_iff_isVariationalInequalitySol`, `exists_isNashEquilibrium`,
  `eq_of_isNashEquilibrium_of_isStarStronglyMonotoneAt`.
- **Lipschitz assumptions and bounds**: `otherNorm`, `IsLipschitzGame`, `IsGlobalLipschitzGame`,
  `lipConst`, `pseudoGradLipConst`, `abs_partialDeriv_sub_le`, `norm_pseudoGradient_sub_le`,
  `lipschitzOnWith_pseudoGradient`, `continuousOn_pseudoGradient`,
  `norm_pseudoGradient_sub_le_univ`, `lipschitzWith_pseudoGradient`, `continuous_pseudoGradient`,
  `lipConst_pos_of_isStarStronglyMonotoneAt`, and `erratum2_mapLip_false`.
- **Graph mixing matrices and spectral contraction**: `IsConnectedMixingMatrix`,
  `IsSpectralContraction`, `exists_isSpectralContraction_lt_one_of_pos_diag`,
  `isSpectralContraction_completeConsensus`, and `erratum1_connected_mixing_no_strict_contraction`.
- **Gap function and approximate Nash equilibria**: `gapFunction`, `gapFunction_nonneg_of_mem`,
  `le_gapFunction`, `gapFunction_le_iff`, `continuous_gapFunction`,
  `isNashEquilibrium_of_gapFunction_eq_zero`, `gapFunction_eq_zero_iff_isNashEquilibrium`,
  `isEpsNashEquilibrium_of_gapFunction_lt`.
- **Intended-domain joint witness**: `skewQuadCost`, `lazyMixMat2`, and
  `joint_intended_domain_witness`.

## Source correspondence

Anchored to `automatica.tex` (lines 289–445):

- `\label{assum:convex}`: `IsConvexGame`, `jointSet`,
  `isCompact_jointSet_of_isConvexGame_isBoundedGame`.
- `\label{def:gamemapping}`: `partialDeriv`, `pseudoGradient`.
- `\label{def:NE}` and `\label{eq:NE}`: `IsNashEquilibrium`,
  `isNashEquilibrium_iff_isVariationalInequalitySol`.
- `\label{assum:compact}`: `IsBoundedGame`, `exists_isNashEquilibrium`,
  `eq_of_isNashEquilibrium_of_isStarStronglyMonotoneAt`.
- `\label{assum:Lipschitz}` and `\label{eq-mapLip}`: `otherNorm`, `IsLipschitzGame`,
  `IsGlobalLipschitzGame`, `lipConst`, `pseudoGradLipConst`, `norm_pseudoGradient_sub_le`,
  `erratum2_mapLip_false`.
- `\label{assum:connected}` and `\label{eq:sigma}`: `IsConnectedMixingMatrix`,
  `IsSpectralContraction`, `exists_isSpectralContraction_lt_one_of_pos_diag`,
  `isSpectralContraction_completeConsensus`, `erratum1_connected_mixing_no_strict_contraction`.
- `\label{eq:gap}` and `\label{rem:gap}`: `gapFunction`, `continuous_gapFunction`,
  `isNashEquilibrium_of_gapFunction_eq_zero`, `gapFunction_eq_zero_iff_isNashEquilibrium`,
  `isEpsNashEquilibrium_of_gapFunction_lt`.

## Mathematical remarks

Connectedness and symmetric row-stochasticity with `0 < W i j ↔ G.Adj i j` (Assumption 4) do not
by themselves exclude eigenvalue `-1` when diagonal entries vanish (e.g. `K₂` with the anti-diagonal
swap matrix), nor do they rule out contraction factor `σ = 0` for `n = 1` or `completeConsensus`,
whereas Equation (3) states `σ ∈ (0, 1)`; see `erratum1_connected_mixing_no_strict_contraction` and
the positive result `exists_isSpectralContraction_lt_one_of_pos_diag` under `∃ i, 0 < W i i`.
Separately, the coordinatewise Lipschitz constant `L = max_i √(L_i² + L_{-i}²)` of Equation (2)
bounds the augmented diagonal operator, whereas the full pseudo-gradient has Euclidean Lipschitz
constant `pseudoGradLipConst L_own L_other = √(∑_i (L_i² + L_{-i}²)) ≤ √n · L`; see
`norm_pseudoGradient_sub_le`, `pseudoGradLipConst_le_sqrt_mul_lipConst`, and
`erratum2_mapLip_false`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2507_11703

/-! ### 1. Game Carriers, Convexity, Boundedness, and Nash / VI Characterizations -/

section GameCarriers

/-- Joint action set `Ω₁ × ⋯ × Ωₙ` embedded into `EuclideanSpace ℝ (Fin n)`. -/
def jointSet {n : ℕ} (Ω : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  GameTheory.piLpStrategySet Ω

/-- Definitional equality for `jointSet`. -/
theorem jointSet_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    jointSet Ω = GameTheory.piLpStrategySet Ω := rfl

@[simp, grind =]
theorem mem_jointSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ jointSet Ω ↔ ∀ i, x i ∈ Ω i := Iff.rfl

theorem nonempty_jointSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) :
    (jointSet Ω).Nonempty :=
  GameTheory.nonempty_piLpStrategySet hne

theorem convex_jointSet {n : ℕ} {Ω : Fin n → Set ℝ} (hconv : ∀ i, Convex ℝ (Ω i)) :
    Convex ℝ (jointSet Ω) :=
  GameTheory.convex_piLpStrategySet hconv

theorem isClosed_jointSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsClosed (jointSet Ω) :=
  GameTheory.isClosed_piLpStrategySet hclosed

theorem isComplete_jointSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsComplete (jointSet Ω) :=
  GameTheory.isComplete_piLpStrategySet hclosed

theorem isCompact_jointSet {n : ℕ} {Ω : Fin n → Set ℝ} (hcomp : ∀ i, IsCompact (Ω i)) :
    IsCompact (jointSet Ω) :=
  GameTheory.isCompact_piLpStrategySet hcomp

/-- Partial derivative `∇ᵢ Jᵢ(x)` of player `i`'s cost with respect to its own action `xᵢ`. -/
noncomputable def partialDeriv {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun y ↦ J i (Function.update x i y)) (x i)

/-- Definitional equality for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv J i x = deriv (fun y ↦ J i (Function.update x i y)) (x i) := rfl

@[simp, grind =]
theorem partialDeriv_apply {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv J i x = deriv (fun y ↦ J i (Function.update x i y)) (x i) := rfl

/-- Pseudo-gradient mapping `F(x) = [∇₁ J₁(x), …, ∇ₙ Jₙ(x)]ᵀ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pseudoGradient {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  GameTheory.costPseudoGradient J

/-- Definitional equality for `pseudoGradient`. -/
theorem pseudoGradient_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ) :
    pseudoGradient J = GameTheory.costPseudoGradient J := rfl

@[simp, grind =]
theorem pseudoGradient_apply {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pseudoGradient J x i = partialDeriv J i (WithLp.ofLp x) := by
  rw [pseudoGradient_def, GameTheory.costPseudoGradient_apply, gradient_eq_deriv',
    partialDeriv_apply]

/-- A profile `x` is a Nash equilibrium if `x ∈ jointSet Ω` and no unilateral deviation strictly
decreases any player's cost `J i`. -/
def IsNashEquilibrium {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  GameTheory.IsCostNashEquilibriumOn Ω J (WithLp.ofLp x)

/-- Definitional equality for `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNashEquilibrium Ω J x = GameTheory.IsCostNashEquilibriumOn Ω J (WithLp.ofLp x) := rfl

@[simp, grind =]
theorem isNashEquilibrium_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsNashEquilibrium Ω J x ↔
      (∀ i, x i ∈ Ω i) ∧
        ∀ i (y : ℝ), y ∈ Ω i → J i (WithLp.ofLp x) ≤ J i (Function.update (WithLp.ofLp x) i y) :=
  Iff.rfl

/-- Convex game hypothesis: each `Ω i` is nonempty, closed, and convex, and each unilateral cost
section `y ↦ J i (Function.update x i y)` is globally convex and `C¹` smooth on `ℝ`. -/
def IsConvexGame {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i, (Ω i).Nonempty) ∧ (∀ i, IsClosed (Ω i)) ∧ (∀ i, Convex ℝ (Ω i)) ∧
    (∀ i (x : Fin n → ℝ),
      ConvexOn ℝ Set.univ (fun y ↦ J i (Function.update x i y)) ∧
        ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)))

/-- Definitional equality for `IsConvexGame`. -/
theorem isConvexGame_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ) :
    IsConvexGame Ω J =
      ((∀ i, (Ω i).Nonempty) ∧ (∀ i, IsClosed (Ω i)) ∧ (∀ i, Convex ℝ (Ω i)) ∧
        (∀ i (x : Fin n → ℝ),
          ConvexOn ℝ Set.univ (fun y ↦ J i (Function.update x i y)) ∧
            ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)))) := rfl

@[simp, grind =]
theorem isConvexGame_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ} :
    IsConvexGame Ω J ↔
      (∀ i, (Ω i).Nonempty) ∧ (∀ i, IsClosed (Ω i)) ∧ (∀ i, Convex ℝ (Ω i)) ∧
        (∀ i (x : Fin n → ℝ),
          ConvexOn ℝ Set.univ (fun y ↦ J i (Function.update x i y)) ∧
            ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y))) := Iff.rfl

namespace IsConvexGame

theorem nonempty {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) : (Ω i).Nonempty := h.1 i

theorem isClosed {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) : IsClosed (Ω i) := h.2.1 i

theorem convex {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) : Convex ℝ (Ω i) := h.2.2.1 i

theorem convexOn_univ {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun y ↦ J i (Function.update x i y)) := (h.2.2.2 i x).1

theorem convexOn {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    ConvexOn ℝ (Ω i) (fun y ↦ J i (Function.update x i y)) :=
  (h.convexOn_univ i x).subset (Set.subset_univ _) (h.convex i)

theorem contDiff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    ContDiff ℝ 1 (fun y ↦ J i (Function.update x i y)) := (h.2.2.2 i x).2

theorem differentiable {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) :
    Differentiable ℝ (fun y ↦ J i (Function.update x i y)) :=
  (h.contDiff i x).differentiable one_ne_zero

theorem differentiableAt {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (h : IsConvexGame Ω J) (i : Fin n) (x : Fin n → ℝ) (y : ℝ) :
    DifferentiableAt ℝ (fun w ↦ J i (Function.update x i w)) y :=
  h.differentiable i x y

end IsConvexGame

/-- Boundedness of every player's action set `Ω i`. -/
def IsBoundedGame {n : ℕ} (Ω : Fin n → Set ℝ) : Prop :=
  ∀ i, Bornology.IsBounded (Ω i)

/-- Definitional equality for `IsBoundedGame`. -/
theorem isBoundedGame_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    IsBoundedGame Ω = (∀ i, Bornology.IsBounded (Ω i)) := rfl

@[simp, grind =]
theorem isBoundedGame_iff {n : ℕ} {Ω : Fin n → Set ℝ} :
    IsBoundedGame Ω ↔ ∀ i, Bornology.IsBounded (Ω i) := Iff.rfl

theorem IsBoundedGame.isBounded {n : ℕ} {Ω : Fin n → Set ℝ} (h : IsBoundedGame Ω) (i : Fin n) :
    Bornology.IsBounded (Ω i) := h i

/-- Under convex-game closedness and boundedness of all action sets, `jointSet Ω` is compact. -/
theorem isCompact_jointSet_of_isConvexGame_isBoundedGame {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω) :
    IsCompact (jointSet Ω) :=
  isCompact_jointSet fun i ↦ Metric.isCompact_of_isClosed_isBounded (hconv.isClosed i) (hbdd i)

/-- Variational inequality characterization of Nash equilibria in smooth convex games. -/
theorem isNashEquilibrium_iff_isVariationalInequalitySol {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J) (x : EuclideanSpace ℝ (Fin n)) :
    IsNashEquilibrium Ω J x ↔
      GameTheory.IsVariationalInequalitySol (jointSet Ω) (pseudoGradient J) x :=
  GameTheory.isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn
    (fun i ↦ hconv.convexOn i (WithLp.ofLp x))
    (fun i ↦ hconv.differentiableAt i (WithLp.ofLp x) (x i))

/-- Existence of a Nash equilibrium in compact convex games with continuous pseudo-gradient. -/
theorem exists_isNashEquilibrium {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hcont : ContinuousOn (pseudoGradient J) (jointSet Ω)) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsNashEquilibrium Ω J x := by
  obtain ⟨x, hx⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_jointSet hconv.nonempty)
    (isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd)
    (convex_jointSet hconv.convex) hcont
  exact ⟨x, (isNashEquilibrium_iff_isVariationalInequalitySol hconv x).mpr hx⟩

/-- Uniqueness of the Nash equilibrium when the pseudo-gradient is globally `1`-star strongly
monotone at `xStar` with positive modulus `μ > 0`. -/
theorem eq_of_isNashEquilibrium_of_isStarStronglyMonotoneAt {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar y : EuclideanSpace ℝ (Fin n)}
    (hconv : IsConvexGame Ω J) (hμ : 0 < μ)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J))
    (hxStar : IsNashEquilibrium Ω J xStar) (hy : IsNashEquilibrium Ω J y) :
    y = xStar :=
  GameTheory.eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt
    ((isNashEquilibrium_iff_isVariationalInequalitySol hconv xStar).mp hxStar)
    (hstar.mono (Set.subset_univ _)) hμ
    ((isNashEquilibrium_iff_isVariationalInequalitySol hconv y).mp hy)

end GameCarriers

/-! ### 2. Lipschitz Assumptions, Pseudo-Gradient Lipschitz Bounds, and Erratum 2 -/

section LipschitzGame

/-- Euclidean norm `‖x_{-i}‖` of all coordinates other than `i`. -/
noncomputable def otherNorm {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.univ.erase i, x j ^ 2)

/-- Definitional equality for `otherNorm`. -/
theorem otherNorm_def {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    otherNorm i x = Real.sqrt (∑ j ∈ Finset.univ.erase i, x j ^ 2) := rfl

theorem otherNorm_nonneg {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : 0 ≤ otherNorm i x :=
  Real.sqrt_nonneg _

theorem otherNorm_sq {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    otherNorm i x ^ 2 = ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Splitting identity `‖x_{-i}‖² + xᵢ² = ‖x‖²` in `EuclideanSpace ℝ (Fin n)`. -/
theorem otherNorm_sq_add_apply_sq {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    otherNorm i x ^ 2 + x i ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [otherNorm_sq, EuclideanSpace.real_norm_sq_eq, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i)

/-- Coordinatewise own- and other-player Lipschitz assumption for `partialDeriv J`. -/
def IsLipschitzGame {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_own L_other : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ L_own i ∧ 0 ≤ L_other i) ∧
    (∀ i (x : Fin n → ℝ) {y₁ y₂ : ℝ}, y₁ ∈ Ω i → y₂ ∈ Ω i →
      |partialDeriv J i (Function.update x i y₁) - partialDeriv J i (Function.update x i y₂)| ≤
        L_own i * |y₁ - y₂|) ∧
    (∀ i {y : ℝ}, y ∈ Ω i → ∀ x₁ x₂ : Fin n → ℝ,
      |partialDeriv J i (Function.update x₁ i y) - partialDeriv J i (Function.update x₂ i y)| ≤
        L_other i * otherNorm i (x₁ - x₂))

/-- Definitional equality for `IsLipschitzGame`. -/
theorem isLipschitzGame_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_own L_other : Fin n → ℝ) :
    IsLipschitzGame Ω J L_own L_other =
      ((∀ i, 0 ≤ L_own i ∧ 0 ≤ L_other i) ∧
        (∀ i (x : Fin n → ℝ) {y₁ y₂ : ℝ}, y₁ ∈ Ω i → y₂ ∈ Ω i →
          |partialDeriv J i (Function.update x i y₁) -
              partialDeriv J i (Function.update x i y₂)| ≤
            L_own i * |y₁ - y₂|) ∧
        (∀ i {y : ℝ}, y ∈ Ω i → ∀ x₁ x₂ : Fin n → ℝ,
          |partialDeriv J i (Function.update x₁ i y) -
              partialDeriv J i (Function.update x₂ i y)| ≤
            L_other i * otherNorm i (x₁ - x₂))) := rfl

@[simp, grind =]
theorem isLipschitzGame_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} :
    IsLipschitzGame Ω J L_own L_other ↔
      (∀ i, 0 ≤ L_own i ∧ 0 ≤ L_other i) ∧
        (∀ i (x : Fin n → ℝ) {y₁ y₂ : ℝ}, y₁ ∈ Ω i → y₂ ∈ Ω i →
          |partialDeriv J i (Function.update x i y₁) -
              partialDeriv J i (Function.update x i y₂)| ≤
            L_own i * |y₁ - y₂|) ∧
        (∀ i {y : ℝ}, y ∈ Ω i → ∀ x₁ x₂ : Fin n → ℝ,
          |partialDeriv J i (Function.update x₁ i y) -
              partialDeriv J i (Function.update x₂ i y)| ≤
            L_other i * otherNorm i (x₁ - x₂)) := Iff.rfl

/-- Global coordinatewise Lipschitz assumption on all of `ℝⁿ`. -/
def IsGlobalLipschitzGame {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_own L_other : Fin n → ℝ) : Prop :=
  IsLipschitzGame (fun _ ↦ Set.univ) J L_own L_other

/-- Definitional equality for `IsGlobalLipschitzGame`. -/
theorem isGlobalLipschitzGame_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (L_own L_other : Fin n → ℝ) :
    IsGlobalLipschitzGame J L_own L_other =
      IsLipschitzGame (fun _ ↦ Set.univ) J L_own L_other := rfl

@[simp, grind =]
theorem isGlobalLipschitzGame_iff {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} :
    IsGlobalLipschitzGame J L_own L_other ↔
      IsLipschitzGame (fun _ ↦ Set.univ) J L_own L_other := Iff.rfl

/-- Restricting a globally Lipschitz game to any strategy sets `Ω` yields `IsLipschitzGame`. -/
theorem IsGlobalLipschitzGame.isLipschitzGame {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (h : IsGlobalLipschitzGame J L_own L_other)
    (Ω : Fin n → Set ℝ) : IsLipschitzGame Ω J L_own L_other :=
  ⟨h.1, fun i x _ _ _ _ ↦ h.2.1 i x (Set.mem_univ _) (Set.mem_univ _),
    fun i _ _ x₁ x₂ ↦ h.2.2 i (Set.mem_univ _) x₁ x₂⟩

/-- Per-player worst-case Lipschitz constant `maxᵢ √(L_ownᵢ² + L_otherᵢ²)` (`0` when `n = 0`). -/
noncomputable def lipConst {n : ℕ} (L_own L_other : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2))
  else 0

/-- Definitional equality for `lipConst`. -/
theorem lipConst_def {n : ℕ} (L_own L_other : Fin n → ℝ) :
    lipConst L_own L_other =
      if hn : 0 < n then
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2))
      else 0 := rfl

theorem lipConst_eq_sup' {n : ℕ} (hn : 0 < n) (L_own L_other : Fin n → ℝ) :
    lipConst L_own L_other =
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2)) := by
  rw [lipConst_def]
  split_ifs
  rfl

theorem lipConst_nonneg {n : ℕ} (L_own L_other : Fin n → ℝ) :
    0 ≤ lipConst L_own L_other := by
  dsimp only [lipConst]
  split_ifs with hn
  · exact le_trans (Real.sqrt_nonneg _)
      (Finset.le_sup' (fun i ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2))
        (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

theorem sqrt_sq_add_sq_le_lipConst {n : ℕ} (L_own L_other : Fin n → ℝ) (i : Fin n) :
    Real.sqrt (L_own i ^ 2 + L_other i ^ 2) ≤ lipConst L_own L_other := by
  rw [lipConst_eq_sup' (Nat.zero_lt_of_lt i.isLt)]
  exact Finset.le_sup' (fun j ↦ Real.sqrt (L_own j ^ 2 + L_other j ^ 2)) (Finset.mem_univ i)

/-- Sharp Euclidean Lipschitz constant `√(∑ᵢ (L_ownᵢ² + L_otherᵢ²))` of `pseudoGradient J`. -/
noncomputable def pseudoGradLipConst {n : ℕ} (L_own L_other : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (L_own i ^ 2 + L_other i ^ 2))

/-- Definitional equality for `pseudoGradLipConst`. -/
theorem pseudoGradLipConst_def {n : ℕ} (L_own L_other : Fin n → ℝ) :
    pseudoGradLipConst L_own L_other = Real.sqrt (∑ i, (L_own i ^ 2 + L_other i ^ 2)) := rfl

theorem pseudoGradLipConst_nonneg {n : ℕ} (L_own L_other : Fin n → ℝ) :
    0 ≤ pseudoGradLipConst L_own L_other :=
  Real.sqrt_nonneg _

/-- Comparison `pseudoGradLipConst ≤ √n * lipConst`. -/
theorem pseudoGradLipConst_le_sqrt_mul_lipConst {n : ℕ} (L_own L_other : Fin n → ℝ) :
    pseudoGradLipConst L_own L_other ≤ Real.sqrt n * lipConst L_own L_other := by
  have hsum : ∑ i, (L_own i ^ 2 + L_other i ^ 2) ≤ (n : ℝ) * lipConst L_own L_other ^ 2 := by
    calc ∑ i : Fin n, (L_own i ^ 2 + L_other i ^ 2)
        ≤ ∑ _i : Fin n, lipConst L_own L_other ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := sqrt_sq_add_sq_le_lipConst L_own L_other i
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
      _ = (n : ℝ) * lipConst L_own L_other ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc pseudoGradLipConst L_own L_other
      ≤ Real.sqrt ((n : ℝ) * lipConst L_own L_other ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (lipConst L_own L_other ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * lipConst L_own L_other := by
        rw [Real.sqrt_sq (lipConst_nonneg L_own L_other)]

/-- Coordinatewise Lipschitz estimate for `partialDeriv J i` when `x i, y i ∈ Ω i`. -/
theorem abs_partialDeriv_sub_le {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsLipschitzGame Ω J L_own L_other)
    (i : Fin n) {x y : Fin n → ℝ} (hxi : x i ∈ Ω i) (hyi : y i ∈ Ω i) :
    |partialDeriv J i x - partialDeriv J i y| ≤
      Real.sqrt (L_own i ^ 2 + L_other i ^ 2) * ‖WithLp.toLp 2 (x - y)‖ := by
  have hown := hlip.2.1 i x hxi hyi
  have hoth := hlip.2.2 i hyi x y
  rw [Function.update_eq_self] at hown hoth
  have htri : |partialDeriv J i x - partialDeriv J i y| ≤
      L_own i * |x i - y i| + L_other i * otherNorm i (x - y) := by
    calc |partialDeriv J i x - partialDeriv J i y|
        = |(partialDeriv J i x - partialDeriv J i (Function.update x i (y i))) +
            (partialDeriv J i (Function.update x i (y i)) - partialDeriv J i y)| := by ring_nf
      _ ≤ |partialDeriv J i x - partialDeriv J i (Function.update x i (y i))| +
            |partialDeriv J i (Function.update x i (y i)) - partialDeriv J i y| :=
          abs_add_le _ _
      _ ≤ L_own i * |x i - y i| + L_other i * otherNorm i (x - y) := add_le_add hown hoth
  have hcs_sq : (L_own i * |x i - y i| + L_other i * otherNorm i (x - y)) ^ 2 ≤
      (L_own i ^ 2 + L_other i ^ 2) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
    have hsplit : |x i - y i| ^ 2 + otherNorm i (x - y) ^ 2 = ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
      rw [← Pi.sub_apply, sq_abs, add_comm]
      exact otherNorm_sq_add_apply_sq i (x - y)
    nlinarith [hsplit, sq_nonneg (L_own i * otherNorm i (x - y) - L_other i * |x i - y i|)]
  have hcs : L_own i * |x i - y i| + L_other i * otherNorm i (x - y) ≤
      Real.sqrt (L_own i ^ 2 + L_other i ^ 2) * ‖WithLp.toLp 2 (x - y)‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs_sq
  exact htri.trans hcs

/-- Euclidean Lipschitz bound for `pseudoGradient J` on `jointSet Ω`. -/
theorem norm_pseudoGradient_sub_le {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsLipschitzGame Ω J L_own L_other)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointSet Ω) (hy : y ∈ jointSet Ω) :
    ‖pseudoGradient J x - pseudoGradient J y‖ ≤ pseudoGradLipConst L_own L_other * ‖x - y‖ := by
  have hsq : ‖pseudoGradient J x - pseudoGradient J y‖ ^ 2 ≤
      (pseudoGradLipConst L_own L_other * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, pseudoGradLipConst_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hisq := pow_le_pow_left₀ (abs_nonneg _) (abs_partialDeriv_sub_le hlip i (hx i) (hy i)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hisq
    change |partialDeriv J i (WithLp.ofLp x) - partialDeriv J i (WithLp.ofLp y)| ^ 2 ≤
      (L_own i ^ 2 + L_other i ^ 2) * ‖x - y‖ ^ 2 at hisq
    simpa only [PiLp.sub_apply, pseudoGradient_apply, sq_abs] using hisq
  exact le_of_sq_le_sq hsq (mul_nonneg (pseudoGradLipConst_nonneg _ _) (norm_nonneg _))

/-- `LipschitzOnWith` form of `norm_pseudoGradient_sub_le` on `jointSet Ω`. -/
theorem lipschitzOnWith_pseudoGradient {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsLipschitzGame Ω J L_own L_other) :
    LipschitzOnWith (Real.toNNReal (pseudoGradLipConst L_own L_other))
      (pseudoGradient J) (jointSet Ω) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (pseudoGradLipConst_nonneg _ _)]
  exact norm_pseudoGradient_sub_le hlip hx hy

/-- Continuity of `pseudoGradient J` on `jointSet Ω` under `IsLipschitzGame`. -/
theorem continuousOn_pseudoGradient {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsLipschitzGame Ω J L_own L_other) :
    ContinuousOn (pseudoGradient J) (jointSet Ω) :=
  (lipschitzOnWith_pseudoGradient hlip).continuousOn

/-- Existence of a Nash equilibrium in compact convex Lipschitz games. -/
theorem exists_isNashEquilibrium_of_isLipschitzGame {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ} (hconv : IsConvexGame Ω J)
    (hbdd : IsBoundedGame Ω) (hlip : IsLipschitzGame Ω J L_own L_other) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsNashEquilibrium Ω J x :=
  exists_isNashEquilibrium hconv hbdd (continuousOn_pseudoGradient hlip)

/-- Global Euclidean Lipschitz bound for `pseudoGradient J` under `IsGlobalLipschitzGame`. -/
theorem norm_pseudoGradient_sub_le_univ {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsGlobalLipschitzGame J L_own L_other)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖pseudoGradient J x - pseudoGradient J y‖ ≤ pseudoGradLipConst L_own L_other * ‖x - y‖ :=
  norm_pseudoGradient_sub_le hlip (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-- Global `LipschitzWith` form of `norm_pseudoGradient_sub_le_univ`. -/
theorem lipschitzWith_pseudoGradient {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsGlobalLipschitzGame J L_own L_other) :
    LipschitzWith (Real.toNNReal (pseudoGradLipConst L_own L_other)) (pseudoGradient J) := by
  have huniv : jointSet (fun _ : Fin n ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
  rw [← lipschitzOnWith_univ, ← huniv]
  exact lipschitzOnWith_pseudoGradient hlip

/-- Global continuity of `pseudoGradient J` under `IsGlobalLipschitzGame`. -/
theorem continuous_pseudoGradient {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsGlobalLipschitzGame J L_own L_other) :
    Continuous (pseudoGradient J) :=
  (lipschitzWith_pseudoGradient hlip).continuous

/-- Lower bound `μ ≤ pseudoGradLipConst` under global `1`-star strong monotonicity at `xStar`. -/
theorem le_pseudoGradLipConst_of_isStarStronglyMonotoneAt {n : ℕ} (hn : 0 < n)
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ} {μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J))
    (hlip : IsGlobalLipschitzGame J L_own L_other) :
    μ ≤ pseudoGradLipConst L_own L_other := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := GameTheory.isStarStronglyMonotoneAt_one_iff.mp hstar (xStar + e) (Set.mem_univ _)
  rw [add_sub_cancel_left, he, one_pow, mul_one] at h1
  have h2 := real_inner_le_norm (pseudoGradient J (xStar + e) - pseudoGradient J xStar) e
  have h3 := norm_pseudoGradient_sub_le_univ hlip (xStar + e) xStar
  rw [he, mul_one] at h2
  rw [add_sub_cancel_left, he, mul_one] at h3
  linarith

/-- Positivity of `lipConst` for nonempty global Lipschitz games with `1`-star strongly monotone
pseudo-gradient (`0 < μ`). -/
theorem lipConst_pos_of_isStarStronglyMonotoneAt {n : ℕ} (hn : 0 < n)
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ} {μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hμ : 0 < μ)
    (hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ μ 1 xStar (pseudoGradient J))
    (hlip : IsGlobalLipschitzGame J L_own L_other) :
    0 < lipConst L_own L_other := by
  have hle : μ ≤ Real.sqrt n * lipConst L_own L_other :=
    (le_pseudoGradLipConst_of_isStarStronglyMonotoneAt hn hstar hlip).trans
      (pseudoGradLipConst_le_sqrt_mul_lipConst L_own L_other)
  rcases lt_or_eq_of_le (lipConst_nonneg L_own L_other) with hpos | heq
  · exact hpos
  · rw [← heq, mul_zero] at hle
    linarith

section Erratum2

private def erratum2Omega : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1) 1

private noncomputable def erratum2Cost : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i x ↦ if i = 0 then x 0 ^ 2 / 2 + x 0 * x 1 else x 1 ^ 2 / 2 + x 0 * x 1

private lemma erratum2Cost_update_zero (x : Fin 2 → ℝ) :
    (fun y ↦ erratum2Cost 0 (Function.update x 0 y)) = fun y : ℝ ↦ y ^ 2 / 2 + y * x 1 := by
  ext y; simp [erratum2Cost]

private lemma erratum2Cost_update_one (x : Fin 2 → ℝ) :
    (fun y ↦ erratum2Cost 1 (Function.update x 1 y)) = fun y : ℝ ↦ y ^ 2 / 2 + x 0 * y := by
  ext y; simp [erratum2Cost]

private lemma convexOn_half_sq_add_linear (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2 / 2 + c * y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * (x ^ 2 / 2 + c * x) + b * (y ^ 2 / 2 + c * y) -
      ((a * x + b * y) ^ 2 / 2 + c * (a * x + b * y)) =
      a * (1 - a) * (x - y) ^ 2 / 2 := by
    rw [hb_eq]; ring
  have h1a : 0 ≤ 1 - a := by linarith
  linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 / 2 by positivity]

private lemma hasDerivAt_half_sq_add_linear (c a : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + c * y) (a + c) a := by
  have h1 := ((hasDerivAt_pow 2 a).div_const 2).add ((hasDerivAt_id a).const_mul c)
  convert h1 using 1
  · ext y; simp
  · ring

private lemma contDiff_half_sq_add_linear (c : ℝ) :
    ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2 + c * y) := by
  fun_prop

private lemma erratum2Cost_partialDeriv_zero (x : Fin 2 → ℝ) :
    partialDeriv erratum2Cost 0 x = x 0 + x 1 := by
  rw [partialDeriv_apply, erratum2Cost_update_zero]
  have hd := hasDerivAt_half_sq_add_linear (x 1) (x 0)
  have heq : (fun y : ℝ ↦ y ^ 2 / 2 + y * x 1) = fun y : ℝ ↦ y ^ 2 / 2 + x 1 * y := by
    ext y; ring
  rw [heq, hd.deriv]

private lemma erratum2Cost_partialDeriv_one (x : Fin 2 → ℝ) :
    partialDeriv erratum2Cost 1 x = x 1 + x 0 := by
  rw [partialDeriv_apply, erratum2Cost_update_one,
    (hasDerivAt_half_sq_add_linear (x 0) (x 1)).deriv]

/-- **Erratum 2 counterexample (`\label{eq-mapLip}`)**: for the two-player convex bounded monotone
game on `[-1, 1]²` with `J₀(x) = x₀²/2 + x₀x₁`, `J₁(x) = x₁²/2 + x₀x₁`, and `L_own = L_other = 1`,
`lipConst` equals `√2`, yet `‖pseudoGradient J (1, 1) - pseudoGradient J (0, 0)‖ = 2√2 > 2`. -/
theorem erratum2_mapLip_false :
    ∃ (Ω : Fin 2 → Set ℝ) (J : Fin 2 → (Fin 2 → ℝ) → ℝ) (L_own L_other : Fin 2 → ℝ),
      IsConvexGame Ω J ∧ IsBoundedGame Ω ∧ IsGlobalLipschitzGame J L_own L_other ∧
        GameTheory.IsMonotoneOperatorOn Set.univ (pseudoGradient J) ∧
        lipConst L_own L_other = Real.sqrt 2 ∧
        ∃ x ∈ jointSet Ω, ∃ y ∈ jointSet Ω,
          lipConst L_own L_other * ‖x - y‖ < ‖pseudoGradient J x - pseudoGradient J y‖ := by
  let L₁ : Fin 2 → ℝ := fun _ ↦ 1
  have hlip_eq : lipConst L₁ L₁ = Real.sqrt 2 := by
    rw [lipConst_eq_sup' (by decide : 0 < 2)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · simp only [L₁, one_pow]; norm_num
    · exact (by simp only [L₁, one_pow]; norm_num :
        Real.sqrt 2 ≤ Real.sqrt (L₁ 0 ^ 2 + L₁ 0 ^ 2)).trans
        (Finset.le_sup' (fun i : Fin 2 ↦ Real.sqrt (L₁ i ^ 2 + L₁ i ^ 2)) (Finset.mem_univ 0))
  refine ⟨erratum2Omega, erratum2Cost, L₁, L₁, ?_, ?_, ?_, ?_, hlip_eq, ?_⟩
  · refine ⟨fun _ ↦ ⟨0, by simp [erratum2Omega]⟩, fun _ ↦ isClosed_Icc, fun _ ↦ convex_Icc _ _,
      fun i x ↦ ?_⟩
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [erratum2Cost_update_zero]
      have heq : (fun y : ℝ ↦ y ^ 2 / 2 + y * x 1) = fun y : ℝ ↦ y ^ 2 / 2 + x 1 * y := by
        ext y; ring
      rw [heq]
      exact ⟨convexOn_half_sq_add_linear (x 1), contDiff_half_sq_add_linear (x 1)⟩
    · rw [erratum2Cost_update_one]
      exact ⟨convexOn_half_sq_add_linear (x 0), contDiff_half_sq_add_linear (x 0)⟩
  · exact fun _ ↦ Metric.isBounded_Icc (-1) 1
  · refine ⟨fun _ ↦ ⟨zero_le_one, zero_le_one⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · intro x y₁ y₂ _ _
        rw [erratum2Cost_partialDeriv_zero, erratum2Cost_partialDeriv_zero]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          L₁, one_mul]
        exact le_of_eq (by ring_nf)
      · intro x y₁ y₂ _ _
        rw [erratum2Cost_partialDeriv_one, erratum2Cost_partialDeriv_one]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          L₁, one_mul]
        exact le_of_eq (by ring_nf)
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · intro y _ x₁ x₂
        rw [erratum2Cost_partialDeriv_zero, erratum2Cost_partialDeriv_zero]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          L₁, one_mul, otherNorm_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
          Finset.sum_singleton, Pi.sub_apply, Real.sqrt_sq_eq_abs, add_sub_add_left_eq_sub,
          le_refl]
      · intro y _ x₁ x₂
        rw [erratum2Cost_partialDeriv_one, erratum2Cost_partialDeriv_one]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          L₁, one_mul, otherNorm_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
          Finset.sum_singleton, Pi.sub_apply, Real.sqrt_sq_eq_abs, add_sub_add_left_eq_sub,
          le_refl]
  · intro x _ y _
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pseudoGradient_apply, erratum2Cost_partialDeriv_zero,
      erratum2Cost_partialDeriv_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    have hx : x ∈ jointSet erratum2Omega := fun i ↦ by fin_cases i <;> simp [x, erratum2Omega]
    have hy : y ∈ jointSet erratum2Omega := fun i ↦ by fin_cases i <;> simp [y, erratum2Omega]
    refine ⟨x, hx, y, hy, ?_⟩
    have hnorm_xy : ‖x - y‖ = Real.sqrt 2 := by
      rw [sub_zero, EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]; norm_num
    have hnorm_F :
        ‖pseudoGradient erratum2Cost x - pseudoGradient erratum2Cost y‖ = Real.sqrt 8 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, pseudoGradient_apply, erratum2Cost_partialDeriv_zero,
        erratum2Cost_partialDeriv_one, x, y, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hlip_eq, hnorm_xy, hnorm_F, Real.mul_self_sqrt (by norm_num),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Erratum2

end LipschitzGame

/-! ### 3. Communication Graph Mixing Matrix, Spectral Contraction, and Erratum 1 -/

section MixingMatrix

/-- Connected symmetric row-stochastic mixing matrix compatible with a communication graph `G`. -/
def IsConnectedMixingMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.Connected ∧ (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, ∑ j, W i j = 1) ∧
    (∀ i j, i ≠ j → (0 < W i j ↔ G.Adj i j))

/-- Definitional equality for `IsConnectedMixingMatrix`. -/
theorem isConnectedMixingMatrix_def {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) :
    IsConnectedMixingMatrix G W =
      (G.Connected ∧ (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, ∑ j, W i j = 1) ∧
        (∀ i j, i ≠ j → (0 < W i j ↔ G.Adj i j))) := rfl

@[simp, grind =]
theorem isConnectedMixingMatrix_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} :
    IsConnectedMixingMatrix G W ↔
      G.Connected ∧ (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, ∑ j, W i j = 1) ∧
        (∀ i j, i ≠ j → (0 < W i j ↔ G.Adj i j)) := Iff.rfl

namespace IsConnectedMixingMatrix

theorem connected {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) : G.Connected := h.1

theorem nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) (i j : Fin n) : 0 ≤ W i j := h.2.1 i j

theorem isSymm {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) : W.IsSymm := h.2.2.1

theorem isHermitian {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) : W.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm

theorem rowSum_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) (i : Fin n) : ∑ j, W i j = 1 := h.2.2.2.1 i

theorem colSum_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) (j : Fin n) : ∑ i, W i j = 1 := by
  simpa only [Matrix.IsSymm.apply h.isSymm] using h.rowSum_eq_one j

theorem pos_iff_adj {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) {i j : Fin n} (hij : i ≠ j) :
    0 < W i j ↔ G.Adj i j := h.2.2.2.2 i j hij

theorem mulVec_one {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) : W *ᵥ 1 = 1 := by
  ext i
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using h.rowSum_eq_one i

theorem isStronglyConnected {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : IsConnectedMixingMatrix G W) : W.IsStronglyConnected := by
  intro i j
  induction (h.connected.preconnected i j).some with
  | nil => exact .refl
  | @cons a b c hab _ ih =>
    exact Relation.ReflTransGen.head ((h.pos_iff_adj (G.ne_of_adj hab)).mpr hab) ih

end IsConnectedMixingMatrix

/-- Spectral consensus contraction condition for a mixing matrix `W` with factor `σ ≥ 0`:
`‖W x - 1 x̄‖ ≤ σ ‖x - 1 x̄‖` for all `x ∈ EuclideanSpace ℝ (Fin n)`. -/
def IsSpectralContraction {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
    ‖WithLp.toLp 2 (W *ᵥ WithLp.ofLp x) -
        WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖ ≤
      σ * ‖x - WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖

/-- Definitional equality for `IsSpectralContraction`. -/
theorem isSpectralContraction_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    IsSpectralContraction W σ =
      (0 ≤ σ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 (W *ᵥ WithLp.ofLp x) -
            WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖ ≤
          σ * ‖x - WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖) := rfl

@[simp, grind =]
theorem isSpectralContraction_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} :
    IsSpectralContraction W σ ↔
      0 ≤ σ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 (W *ᵥ WithLp.ofLp x) -
            WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖ ≤
          σ * ‖x - WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)‖ := Iff.rfl

/-- `Matrix.completeConsensus (Fin n)` satisfies `IsSpectralContraction` with contraction `0`. -/
theorem isSpectralContraction_completeConsensus (n : ℕ) :
    IsSpectralContraction (Matrix.completeConsensus (Fin n)) 0 :=
  ⟨le_rfl, fun x ↦ by simp⟩

private lemma abs_eigenvalue_le_one_of_isConnectedMixingMatrix {n : ℕ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) (k : Fin n) :
    |hW.isHermitian.eigenvalues k| ≤ 1 := by
  have hne_fin : Nonempty (Fin n) := hW.connected.nonempty
  let v : Fin n → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
  let lam : ℝ := hW.isHermitian.eigenvalues k
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hW.isHermitian.eigenvectorBasis.orthonormal.1 k
    rw [WithLp.ofLp_injective 2 h0, WithLp.toLp_zero, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
    Finset.univ_nonempty
  have hv_pos : 0 < |v i₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₀_max j (Finset.mem_univ j))
  have hmul : |lam| * |v i₀| ≤ 1 * |v i₀| := by
    calc |lam| * |v i₀| = |lam * v i₀| := (abs_mul lam (v i₀)).symm
      _ = |(W *ᵥ v) i₀| := by rw [hW.isHermitian.mulVec_eigenvectorBasis k]; rfl
      _ = |∑ j, W i₀ j * v j| := rfl
      _ ≤ ∑ j, |W i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, W i₀ j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hW.nonneg i₀ j)]
      _ ≤ ∑ j, W i₀ j * |v i₀| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (hW.nonneg i₀ j)
      _ = (∑ j, W i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |v i₀| := by rw [hW.rowSum_eq_one i₀]
  exact le_of_mul_le_mul_right hmul hv_pos

private lemma eigenvector_const_of_eigenvalue_eq_one {n : ℕ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {k : Fin n}
    (hk : hW.isHermitian.eigenvalues k = 1) :
    ∃ c : ℝ, (⇑(hW.isHermitian.eigenvectorBasis k) : Fin n → ℝ) = fun _ ↦ c := by
  let v : Fin n → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
  have hWv : W *ᵥ v = v := by
    rw [hW.isHermitian.mulVec_eigenvectorBasis k, hk, one_smul]
  have hL : W.outLaplacian *ᵥ v = 0 := by
    ext i
    rw [Matrix.outLaplacian_mulVec_apply, Pi.zero_apply]
    have hsum : ∑ j, W i j * (v i - v j) = (∑ j, W i j) * v i - (W *ᵥ v) i := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; rfl
    rw [hsum, hW.rowSum_eq_one i, one_mul, hWv, sub_self]
  exact Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hW.nonneg hW.isStronglyConnected hL

private lemma eigenvalue_ne_neg_one_of_pos_diag {n : ℕ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) (hdiag : ∃ i, 0 < W i i) (k : Fin n) :
    hW.isHermitian.eigenvalues k ≠ -1 := by
  intro hneg1
  have hne_fin : Nonempty (Fin n) := hW.connected.nonempty
  let v : Fin n → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
  have hWv : W *ᵥ v = -v := by
    rw [hW.isHermitian.mulVec_eigenvectorBasis k, hneg1, neg_one_smul]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hW.isHermitian.eigenvectorBasis.orthonormal.1 k
    rw [WithLp.ofLp_injective 2 h0, WithLp.toLp_zero, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
    Finset.univ_nonempty
  let M : ℝ := |v i₁|
  have hM_pos : 0 < M := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₁_max j (Finset.mem_univ j))
  have hstep : ∀ {u w : Fin n}, |v u| = M → 0 < W u w → v w = -v u ∧ |v w| = M := by
    intro u w hu hWuw
    have hsum0 : ∑ j, W u j * (v j + v u) = 0 := by
      have hsplit : ∑ j, W u j * (v j + v u) = (W *ᵥ v) u + (∑ j, W u j) * v u := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; rfl
      rw [hsplit, hWv, Pi.neg_apply, hW.rowSum_eq_one u, one_mul, neg_add_cancel]
    have hsign : (∀ j, 0 ≤ W u j * (v j + v u)) ∨ (∀ j, W u j * (v j + v u) ≤ 0) := by
      rcases abs_cases (v u) with ⟨hval, _⟩ | ⟨hval, _⟩
      · left; intro j
        have hle := neg_le_of_abs_le ((hi₁_max j (Finset.mem_univ j)).trans_eq hu.symm)
        exact mul_nonneg (hW.nonneg u j) (by linarith)
      · right; intro j
        have hle := le_of_abs_le ((hi₁_max j (Finset.mem_univ j)).trans_eq hu.symm)
        exact mul_nonpos_of_nonneg_of_nonpos (hW.nonneg u j) (by linarith)
    have hterm_zero : W u w * (v w + v u) = 0 := by
      rcases hsign with hpos | hnonpos
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpos j).mp hsum0 w (Finset.mem_univ w)
      · have hnegsum : ∑ j, -(W u j * (v j + v u)) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hnonpos j)).mp
          hnegsum w (Finset.mem_univ w)
        linarith
    have hvw : v w = -v u := by
      have := (mul_eq_zero.mp hterm_zero).resolve_left hWuw.ne'
      linarith
    refine ⟨hvw, ?_⟩
    rw [hvw, abs_neg, hu]
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), |v a| = M → |v b| = M := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hac p ih =>
      intro ha
      exact ih (hstep ha ((hW.pos_iff_adj (G.ne_of_adj hac)).mpr hac)).2
  obtain ⟨i₀, hi₀⟩ := hdiag
  have hi₀_eq : |v i₀| = M := hwalk (hW.connected.preconnected i₁ i₀).some rfl
  have hv0 : v i₀ = 0 := by linarith [(hstep hi₀_eq hi₀).1]
  rw [hv0, abs_zero] at hi₀_eq
  linarith

/-- **Constructive spectral contraction theorem**: every connected symmetric mixing matrix with at
least one positive diagonal entry admits a strict spectral contraction factor `0 ≤ σ < 1`. -/
theorem exists_isSpectralContraction_lt_one_of_pos_diag {n : ℕ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) (hdiag : ∃ i, 0 < W i i) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ IsSpectralContraction W σ := by
  have hne_fin : Nonempty (Fin n) := hW.connected.nonempty
  let b := hW.isHermitian.eigenvectorBasis
  let lam := hW.isHermitian.eigenvalues
  let μ : Fin n → ℝ := fun k ↦ if lam k = 1 then 0 else lam k
  let σ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|)
  have hσ_nonneg : 0 ≤ σ :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k ↦ |μ k|) (Finset.mem_univ (Classical.arbitrary (Fin n))))
  have hσ_lt : σ < 1 := by
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ ?_
    dsimp only [μ]
    split_ifs with hk
    · simpa only [abs_zero] using zero_lt_one
    · have hle : |lam k| ≤ 1 := abs_eigenvalue_le_one_of_isConnectedMixingMatrix hW k
      have hne1 : lam k ≠ -1 := eigenvalue_ne_neg_one_of_pos_diag hW hdiag k
      rcases abs_cases (lam k) with ⟨hval, _⟩ | ⟨hval, _⟩
      · rw [hval]; exact lt_of_le_of_ne (hval ▸ hle) hk
      · rw [hval]; exact lt_of_le_of_ne (hval ▸ hle) fun heq ↦ hne1 (by linarith)
  refine ⟨σ, hσ_nonneg, hσ_lt, hσ_nonneg, fun x ↦ ?_⟩
  let xbar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp x)
  let z : EuclideanSpace ℝ (Fin n) := x - xbar
  have hsum_z : ∑ i, z i = 0 := by
    have hnpos : (n : ℝ) ≠ 0 := by
      have hpos : 0 < n := Nat.zero_lt_of_lt (Classical.arbitrary (Fin n)).isLt
      exact Nat.cast_ne_zero.mpr hpos.ne'
    simp only [z, PiLp.sub_apply, xbar, Matrix.completeConsensus_mulVec_apply,
      Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hWxbar : WithLp.toLp 2 (W *ᵥ WithLp.ofLp xbar) = xbar := by
    let avg : ℝ := (n : ℝ)⁻¹ * ∑ j, x j
    have hxbar_const : WithLp.ofLp xbar = avg • (1 : Fin n → ℝ) := by
      ext i
      simp [xbar, Matrix.completeConsensus_mulVec_apply, avg]
    apply WithLp.ofLp_injective 2
    change W *ᵥ WithLp.ofLp xbar = WithLp.ofLp xbar
    rw [hxbar_const, Matrix.mulVec_smul, hW.mulVec_one]
  have hWz_eq : WithLp.toLp 2 (W *ᵥ WithLp.ofLp x) - xbar =
      WithLp.toLp 2 (W *ᵥ WithLp.ofLp z) := by
    have hWxbar_ofLp : W *ᵥ WithLp.ofLp xbar = WithLp.ofLp xbar := congrArg WithLp.ofLp hWxbar
    apply WithLp.ofLp_injective 2
    change W *ᵥ WithLp.ofLp x - WithLp.ofLp xbar = W *ᵥ (WithLp.ofLp x - WithLp.ofLp xbar)
    rw [Matrix.mulVec_sub, hWxbar_ofLp]
  have hWz_lin : WithLp.toLp 2 (W *ᵥ WithLp.ofLp z) = W.toEuclideanLin z := rfl
  let c : Fin n → ℝ := fun k ↦ inner ℝ (b k) z
  have hz_repr : z = ∑ k, c k • b k := (b.sum_repr' z).symm
  have hWz_repr : W.toEuclideanLin z = ∑ k, (lam k * c k) • b k := by
    conv_lhs => rw [hz_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hW.isHermitian.toEuclideanLin_eigenvectorBasis, smul_smul, mul_comm]
    rfl
  have hck_zero : ∀ k, lam k = 1 → c k = 0 := by
    intro k hk
    obtain ⟨a, ha⟩ := eigenvector_const_of_eigenvalue_eq_one hW hk
    dsimp only [c]
    rw [PiLp.inner_apply]
    calc ∑ i, inner ℝ (b k i) (z i)
        = ∑ i, a * z i := Finset.sum_congr rfl fun i _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]
            rw [show b k i = a from congrFun ha i, mul_comm]
      _ = a * ∑ i, z i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hsum_z, mul_zero]
  have hWz_sq : ‖W.toEuclideanLin z‖ ^ 2 = ∑ k, (μ k) ^ 2 * (c k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hWz_repr, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [μ]
    split_ifs with hk
    · rw [hck_zero k hk]; ring
    · rw [RCLike.conj_to_real]; ring
  have hz_sq : ‖z‖ ^ 2 = ∑ k, (c k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hz_repr]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.conj_to_real, sq]
  have hsq : ‖WithLp.toLp 2 (W *ᵥ WithLp.ofLp x) - xbar‖ ^ 2 ≤ (σ * ‖z‖) ^ 2 := by
    rw [hWz_eq, hWz_lin, hWz_sq, mul_pow, hz_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hμk : (μ k) ^ 2 ≤ σ ^ 2 := by
      have hle : |μ k| ≤ σ := Finset.le_sup' (fun j ↦ |μ j|) (Finset.mem_univ k)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact mul_le_mul_of_nonneg_right hμk (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hσ_nonneg (norm_nonneg z))

section Erratum1

private def erratum1SwapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![1, 0]]

/-- **Erratum 1 counterexample (`\label{assum:connected}`, `\label{eq:sigma}`)**: on `K₂`,
`![![0, 1], ![1, 0]]` satisfies `IsConnectedMixingMatrix` (and `0 < W i j ↔ G.Adj i j`), yet
admits no strict contraction `σ < 1` because `(-1)` is an eigenvalue on `(1, -1)`. -/
theorem erratum1_connected_mixing_no_strict_contraction :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      IsConnectedMixingMatrix G W ∧ (∀ i j, 0 < W i j ↔ G.Adj i j) ∧
        ∀ σ : ℝ, σ < 1 → ¬ IsSpectralContraction W σ := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)), erratum1SwapMat, ?_, ?_, ?_⟩
  · refine ⟨⟨fun u v ↦ ?_⟩, fun i j ↦ ?_, ?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      exacts [.rfl, SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide), .rfl]
    · fin_cases i <;> fin_cases j <;> simp [erratum1SwapMat]
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> simp [erratum1SwapMat, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;> simp [erratum1SwapMat]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [erratum1SwapMat]
  · intro σ hσ ⟨hσ0, hcontr⟩
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    have hxbar : Matrix.completeConsensus (Fin 2) *ᵥ WithLp.ofLp x = 0 := by
      ext i
      fin_cases i <;> simp [x, Matrix.completeConsensus_mulVec_apply, Fin.sum_univ_two]
    have hWx : erratum1SwapMat *ᵥ WithLp.ofLp x = -WithLp.ofLp x := by
      ext i
      fin_cases i <;> simp [erratum1SwapMat, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htest := hcontr x
    rw [hxbar, WithLp.toLp_zero, sub_zero, sub_zero, hWx, WithLp.toLp_neg, WithLp.toLp_ofLp,
      norm_neg] at htest
    have hnorm : 0 < ‖x‖ := by
      rw [norm_pos_iff]
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [x] at h00
    nlinarith

end Erratum1

end MixingMatrix

/-! ### 4. Variational Gap Function, Equilibria, and Approximate Nash Bounds -/

section GapFunction

/-- Variational gap function `g(y) = sup_{x ∈ jointSet Ω} ⟨F(x), y - x⟩`. -/
noncomputable def gapFunction {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x ↦ inner ℝ (pseudoGradient J x) (y - x)) '' jointSet Ω)

/-- Definitional equality for `gapFunction`. -/
theorem gapFunction_def {n : ℕ} (Ω : Fin n → Set ℝ) (J : Fin n → (Fin n → ℝ) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gapFunction Ω J y =
      sSup ((fun x ↦ inner ℝ (pseudoGradient J x) (y - x)) '' jointSet Ω) := rfl

theorem bddAbove_gapFunction_image {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hcont : ContinuousOn (pseudoGradient J) (jointSet Ω))
    (y : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun x ↦ inner ℝ (pseudoGradient J x) (y - x)) '' jointSet Ω) := by
  have hcomp : IsCompact (jointSet Ω) := isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
  exact (hcomp.image_of_continuousOn
    (hcont.inner (continuousOn_const.sub continuousOn_id))).bddAbove

theorem le_gapFunction {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {y x : EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (pseudoGradient J z) (y - z)) '' jointSet Ω))
    (hx : x ∈ jointSet Ω) :
    inner ℝ (pseudoGradient J x) (y - x) ≤ gapFunction Ω J y :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

theorem gapFunction_nonneg_of_mem {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove ((fun z ↦ inner ℝ (pseudoGradient J z) (y - z)) '' jointSet Ω))
    (hy : y ∈ jointSet Ω) :
    0 ≤ gapFunction Ω J y := by
  have h0 : inner ℝ (pseudoGradient J y) (y - y) = 0 := by simp
  rw [← h0]
  exact le_gapFunction hbdd hy

theorem gapFunction_le_iff {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hne : (jointSet Ω).Nonempty)
    (hbdd : BddAbove ((fun z ↦ inner ℝ (pseudoGradient J z) (y - z)) '' jointSet Ω)) :
    gapFunction Ω J y ≤ c ↔ ∀ x ∈ jointSet Ω, inner ℝ (pseudoGradient J x) (y - x) ≤ c := by
  refine ⟨fun h x hx ↦ (le_gapFunction hbdd hx).trans h, fun h ↦ csSup_le (hne.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Continuity of `gapFunction Ω J` on `EuclideanSpace ℝ (Fin n)` under continuous pseudo-gradient
on compact convex `jointSet Ω`. -/
theorem continuous_gapFunction_of_continuousOn {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hcont : ContinuousOn (pseudoGradient J) (jointSet Ω)) :
    Continuous (gapFunction Ω J) := by
  have hne : (jointSet Ω).Nonempty := nonempty_jointSet hconv.nonempty
  have hcomp : IsCompact (jointSet Ω) := isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hne
    have h0 := hM ⟨x₀, hx₀, rfl⟩
    rw [mem_closedBall_zero_iff] at h0
    exact (norm_nonneg _).trans h0
  have hlip : LipschitzWith (Real.toNNReal M) (gapFunction Ω J) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM_nonneg]
    have hbound : ∀ u v : EuclideanSpace ℝ (Fin n),
        gapFunction Ω J u - gapFunction Ω J v ≤ M * ‖u - v‖ := by
      intro u v
      have hbd_u := bddAbove_gapFunction_image hconv hbdd hcont u
      have hbd_v := bddAbove_gapFunction_image hconv hbdd hcont v
      rw [sub_le_iff_le_add', gapFunction_le_iff hne hbd_u]
      intro x hx
      have hxM : ‖pseudoGradient J x‖ ≤ M := by
        simpa only [mem_closedBall_zero_iff] using hM ⟨x, hx, rfl⟩
      have hdiff : inner ℝ (pseudoGradient J x) (u - x) - inner ℝ (pseudoGradient J x) (v - x) =
          inner ℝ (pseudoGradient J x) (u - v) := by
        rw [← inner_sub_right]; congr 1; abel
      have hcs : inner ℝ (pseudoGradient J x) (u - v) ≤ M * ‖u - v‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxM (norm_nonneg _))
      linarith [le_gapFunction hbd_v hx]
    rw [abs_le]
    refine ⟨?_, hbound y₁ y₂⟩
    have h21 := hbound y₂ y₁
    rw [norm_sub_rev] at h21
    linarith
  exact hlip.continuous

/-- Continuity of `gapFunction Ω J` in compact convex Lipschitz games. -/
theorem continuous_gapFunction {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hlip : IsLipschitzGame Ω J L_own L_other) :
    Continuous (gapFunction Ω J) :=
  continuous_gapFunction_of_continuousOn hconv hbdd (continuousOn_pseudoGradient hlip)

/-- Without monotonicity, vanishing of `gapFunction Ω J y` at `y ∈ jointSet Ω` implies that `y` is
a Nash equilibrium (via Minty's limit argument). -/
theorem isNashEquilibrium_of_gapFunction_eq_zero_of_continuousOn {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hcont : ContinuousOn (pseudoGradient J) (jointSet Ω)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ jointSet Ω) (hgap : gapFunction Ω J y = 0) :
    IsNashEquilibrium Ω J y := by
  rw [isNashEquilibrium_iff_isVariationalInequalitySol hconv]
  refine ⟨hy, fun x hx ↦ ?_⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - t k) • y + t k • x
  have ht_pos : ∀ k, 0 < t k := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_le : ∀ k, t k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hz_mem : ∀ k, z k ∈ jointSet Ω := fun k ↦
    convex_jointSet hconv.convex hy hx (sub_nonneg.mpr (ht_le k)) (ht_pos k).le
      (sub_add_cancel 1 (t k))
  have hnonneg : ∀ k, 0 ≤ inner ℝ (pseudoGradient J (z k)) (x - y) := by
    intro k
    have hsub : y - z k = -(t k • (x - y)) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hle := le_gapFunction (bddAbove_gapFunction_image hconv hbdd hcont y) (hz_mem k)
    rw [hgap, hsub, inner_neg_right, real_inner_smul_right, neg_nonpos] at hle
    exact (mul_nonneg_iff_of_pos_left (ht_pos k)).mp hle
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto z atTop (𝓝 y) := by
    have h1 : Tendsto (fun k ↦ (1 - t k) • y + t k • x) atTop
        (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • x)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const y).add (ht_lim.smul_const x)
    simpa using h1
  have hz_within : Tendsto z atTop (𝓝[jointSet Ω] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_mem⟩
  have hF_lim : Tendsto (fun k ↦ pseudoGradient J (z k)) atTop (𝓝 (pseudoGradient J y)) :=
    (hcont y hy).tendsto.comp hz_within
  exact ge_of_tendsto' (hF_lim.inner tendsto_const_nhds) hnonneg

/-- Without monotonicity, `y ∈ jointSet Ω` with `gapFunction Ω J y = 0` is a Nash equilibrium in
compact convex Lipschitz games. -/
theorem isNashEquilibrium_of_gapFunction_eq_zero {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ} (hconv : IsConvexGame Ω J)
    (hbdd : IsBoundedGame Ω) (hlip : IsLipschitzGame Ω J L_own L_other)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ jointSet Ω) (hgap : gapFunction Ω J y = 0) :
    IsNashEquilibrium Ω J y :=
  isNashEquilibrium_of_gapFunction_eq_zero_of_continuousOn hconv hbdd
    (continuousOn_pseudoGradient hlip) hy hgap

/-- Exact characterization `gapFunction Ω J y = 0 ↔ IsNashEquilibrium Ω J y` for monotone games. -/
theorem gapFunction_eq_zero_iff_isNashEquilibrium {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω)
    (hcont : ContinuousOn (pseudoGradient J) (jointSet Ω))
    (hmono : GameTheory.IsMonotoneOperatorOn (jointSet Ω) (pseudoGradient J))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ jointSet Ω) :
    gapFunction Ω J y = 0 ↔ IsNashEquilibrium Ω J y := by
  refine ⟨isNashEquilibrium_of_gapFunction_eq_zero_of_continuousOn hconv hbdd hcont hy,
    fun hne ↦ ?_⟩
  have hvi := (isNashEquilibrium_iff_isVariationalInequalitySol hconv y).mp hne
  have hminty := (GameTheory.isVariationalInequalitySol_iff_minty
    (convex_jointSet hconv.convex) hmono hcont).mp hvi
  have hbd := bddAbove_gapFunction_image hconv hbdd hcont y
  refine le_antisymm ?_ (gapFunction_nonneg_of_mem hbd hy)
  rw [gapFunction_le_iff (nonempty_jointSet hconv.nonempty) hbd]
  intro x hx
  have hmx := hminty.2 x hx
  rw [show y - x = -(x - y) by abel, inner_neg_right, neg_nonpos]
  exact hmx

private lemma deriv_mul_sub_le_sub_of_convexOn {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (a b : ℝ) :
    deriv g a * (b - a) ≤ g b - g a := by
  have hline : HasDerivAt (fun t : ℝ ↦ g (a + t * (b - a))) (deriv g a * (b - a)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t * (b - a)) (b - a) 0 := by
      simpa only [one_mul] using
        HasDerivAt.const_add a (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) (b - a))
    have hg0 : HasDerivAt g (deriv g a) (a + (0 : ℝ) * (b - a)) := by
      simpa only [zero_mul, add_zero] using (hg_diff a).hasDerivAt
    simpa only [Function.comp_def] using hg0.comp 0 h1
  have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hline.hasDerivWithinAt
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hconv := hg_conv.2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have heq : (1 - t) • a + t • b = a + t * (b - a) := by simp only [smul_eq_mul]; ring
  rw [heq] at hconv
  rw [slope_def_field, zero_mul, add_zero, sub_zero, div_le_iff₀ ht.1]
  dsimp only [smul_eq_mul] at hconv
  linarith

/-- Approximate Nash equilibrium bound from a small gap value: if `0 < ε < 1`, `y ∈ jointSet Ω`,
and `gapFunction Ω J y < ε`, then `y` is an
`((1 + pseudoGradLipConst L_own L_other * D) * √ε)`-Nash equilibrium of the game. -/
theorem isEpsNashEquilibrium_of_gapFunction_lt {n : ℕ} {Ω : Fin n → Set ℝ}
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hbdd : IsBoundedGame Ω) (hlip : IsLipschitzGame Ω J L_own L_other)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ jointSet Ω)
    (hgap : gapFunction Ω J y < ε) :
    let D : ℝ := sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ 2) '' (jointSet Ω ×ˢ jointSet Ω))
    GameTheory.IsEpsNashEquilibriumOn Ω (fun i z ↦ -J i z)
      ((1 + pseudoGradLipConst L_own L_other * D) * Real.sqrt ε) (WithLp.ofLp y) := by
  intro D
  let L := pseudoGradLipConst L_own L_other
  let s := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε₀
  have hs_le : s ≤ 1 := ((Real.sqrt_lt_sqrt hε₀.le hε₁).trans_eq Real.sqrt_one).le
  have hs_sq : s * s = ε := Real.mul_self_sqrt hε₀.le
  have hcomp_joint : IsCompact (jointSet Ω) :=
    isCompact_jointSet_of_isConvexGame_isBoundedGame hconv hbdd
  have hbdd_D : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ 2) '' (jointSet Ω ×ˢ jointSet Ω)) :=
    ((hcomp_joint.prod hcomp_joint).image_of_continuousOn
      ((continuous_fst.sub continuous_snd).norm.pow 2).continuousOn).bddAbove
  have hD_bound : ∀ z ∈ jointSet Ω, ‖z - y‖ ^ 2 ≤ D := fun z hz ↦
    le_csSup hbdd_D ⟨(z, y), ⟨hz, hy⟩, rfl⟩
  have hgap_vi : ∀ z ∈ jointSet Ω,
      -((1 + L * D) * s) < inner ℝ (pseudoGradient J y) (z - y) := by
    intro z hz
    let x : EuclideanSpace ℝ (Fin n) := s • z + (1 - s) • y
    have hx_mem : x ∈ jointSet Ω :=
      convex_jointSet hconv.convex hz hy hs_pos.le (sub_nonneg.mpr hs_le) (add_sub_cancel s 1)
    have hx_sub : x - y = s • (z - y) := by
      dsimp only [x]; rw [sub_smul, one_smul, smul_sub]; abel
    have hyx : y - x = s • (y - z) := by
      rw [← neg_sub x y, hx_sub, ← smul_neg, neg_sub]
    have hbd_gap := bddAbove_gapFunction_image hconv hbdd (continuousOn_pseudoGradient hlip) y
    have h1 : inner ℝ (pseudoGradient J x) (y - x) < ε :=
      (le_gapFunction hbd_gap hx_mem).trans_lt hgap
    rw [hyx, real_inner_smul_right, ← hs_sq] at h1
    have h2 : inner ℝ (pseudoGradient J x) (y - z) < s := lt_of_mul_lt_mul_left h1 hs_pos.le
    have h3 : -s < inner ℝ (pseudoGradient J x) (z - y) := by
      rw [show z - y = -(y - z) by abel, inner_neg_right]; linarith
    have h4 : inner ℝ (pseudoGradient J x) (z - y) ≤
        inner ℝ (pseudoGradient J y) (z - y) + s * L * D := by
      have hsplit : inner ℝ (pseudoGradient J x) (z - y) =
          inner ℝ (pseudoGradient J y) (z - y) +
            inner ℝ (pseudoGradient J x - pseudoGradient J y) (z - y) := by
        rw [inner_sub_left]; ring
      have hcs : inner ℝ (pseudoGradient J x - pseudoGradient J y) (z - y) ≤
          ‖pseudoGradient J x - pseudoGradient J y‖ * ‖z - y‖ := real_inner_le_norm _ _
      have hL_step : ‖pseudoGradient J x - pseudoGradient J y‖ * ‖z - y‖ ≤ s * L * ‖z - y‖ ^ 2 := by
        have hlip_xy := norm_pseudoGradient_sub_le hlip hx_mem hy
        rw [hx_sub, norm_smul, Real.norm_of_nonneg hs_pos.le] at hlip_xy
        calc ‖pseudoGradient J x - pseudoGradient J y‖ * ‖z - y‖
            ≤ (L * (s * ‖z - y‖)) * ‖z - y‖ :=
              mul_le_mul_of_nonneg_right hlip_xy (norm_nonneg _)
          _ = s * L * ‖z - y‖ ^ 2 := by ring
      have hD_step : s * L * ‖z - y‖ ^ 2 ≤ s * L * D :=
        mul_le_mul_of_nonneg_left (hD_bound z hz)
          (mul_nonneg hs_pos.le (pseudoGradLipConst_nonneg _ _))
      linarith
    linarith
  refine ⟨fun i ↦ hy i, fun i w hw ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (WithLp.ofLp y) i w)
  have hz_mem : z ∈ jointSet Ω := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [mem_jointSet_iff, z, PiLp.toLp_apply, Function.update_self] using hw
    · simpa only [mem_jointSet_iff, z, PiLp.toLp_apply, Function.update_of_ne hji] using hy j
  have hinner : inner ℝ (pseudoGradient J y) (z - y) =
      partialDeriv J i (WithLp.ofLp y) * (w - y i) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp only [PiLp.sub_apply, z, Function.update_self, pseudoGradient_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
    · intro j _ hji
      simp [z, Function.update_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hconv_ineq := deriv_mul_sub_le_sub_of_convexOn (hconv.convexOn_univ i (WithLp.ofLp y))
    (hconv.differentiable i (WithLp.ofLp y)) (y i) w
  rw [Function.update_eq_self] at hconv_ineq
  change partialDeriv J i (WithLp.ofLp y) * (w - y i) ≤
    J i (Function.update (WithLp.ofLp y) i w) - J i (WithLp.ofLp y) at hconv_ineq
  have hgt := hgap_vi z hz_mem
  rw [hinner] at hgt
  dsimp only
  linarith

end GapFunction

/-! ### 5. Intended-Domain Joint Witness -/

section JointWitness

/-- Skew-coupled two-player convex quadratic cost game on `[-1, 1]²`:
`J₀(x) = x₀²/2 - x₀x₁/2`, `J₁(x) = x₁²/2 + x₀x₁/2`. -/
noncomputable def skewQuadCost : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i x ↦ if i = 0 then x 0 ^ 2 / 2 - (1 / 2) * (x 0 * x 1)
    else x 1 ^ 2 / 2 + (1 / 2) * (x 0 * x 1)

/-- Lazy symmetric mixing matrix `![![3/4, 1/4], ![1/4, 3/4]]` on `K₂`. -/
noncomputable def lazyMixMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]

private lemma skewQuadCost_update_zero (x : Fin 2 → ℝ) :
    (fun y ↦ skewQuadCost 0 (Function.update x 0 y)) =
      fun y : ℝ ↦ y ^ 2 / 2 + (-(1 / 2) * x 1) * y := by
  ext y; simp only [skewQuadCost, ↓reduceIte, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring

private lemma skewQuadCost_update_one (x : Fin 2 → ℝ) :
    (fun y ↦ skewQuadCost 1 (Function.update x 1 y)) =
      fun y : ℝ ↦ y ^ 2 / 2 + ((1 / 2) * x 0) * y := by
  ext y; simp only [skewQuadCost, one_ne_zero, ↓reduceIte, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring

private lemma skewQuadCost_partialDeriv_zero (x : Fin 2 → ℝ) :
    partialDeriv skewQuadCost 0 x = x 0 - (1 / 2) * x 1 := by
  rw [partialDeriv_apply, skewQuadCost_update_zero,
    (hasDerivAt_half_sq_add_linear (-(1 / 2) * x 1) (x 0)).deriv]
  ring

private lemma skewQuadCost_partialDeriv_one (x : Fin 2 → ℝ) :
    partialDeriv skewQuadCost 1 x = x 1 + (1 / 2) * x 0 := by
  rw [partialDeriv_apply, skewQuadCost_update_one,
    (hasDerivAt_half_sq_add_linear ((1 / 2) * x 0) (x 1)).deriv]

/-- **Joint intended-domain witness**: `skewQuadCost` on `[-1, 1]²` with `lazyMixMat2` over `K₂`
simultaneously satisfies `IsConvexGame`, `IsBoundedGame`, `IsGlobalLipschitzGame` (with
`L_own = 1`, `L_other = 1/2`), global `1`-strong monotonicity and `1`-star strong monotonicity at
`0`, `IsNashEquilibrium` at `0`, `gapFunction = 0` at `0`, `IsConnectedMixingMatrix` with positive
diagonal entries, and `IsSpectralContraction lazyMixMat2 (1 / 2)` (`0 ≤ 1/2 < 1`). -/
theorem joint_intended_domain_witness :
    let Ω : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    let L_own : Fin 2 → ℝ := fun _ ↦ 1
    let L_other : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsConvexGame Ω skewQuadCost ∧ IsBoundedGame Ω ∧
      IsGlobalLipschitzGame skewQuadCost L_own L_other ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1 (pseudoGradient skewQuadCost) ∧
      GameTheory.IsStarStronglyMonotoneAt Set.univ 1 1 0 (pseudoGradient skewQuadCost) ∧
      IsNashEquilibrium Ω skewQuadCost 0 ∧
      gapFunction Ω skewQuadCost 0 = 0 ∧
      IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) lazyMixMat2 ∧
      (∃ i, 0 < lazyMixMat2 i i) ∧
      IsSpectralContraction lazyMixMat2 (1 / 2) := by
  intro Ω L_own L_other
  have hconv : IsConvexGame Ω skewQuadCost := by
    refine ⟨fun _ ↦ ⟨0, by simp [Ω]⟩, fun _ ↦ isClosed_Icc, fun _ ↦ convex_Icc _ _,
      fun i x ↦ ?_⟩
    revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [skewQuadCost_update_zero]
      exact ⟨convexOn_half_sq_add_linear _, contDiff_half_sq_add_linear _⟩
    · rw [skewQuadCost_update_one]
      exact ⟨convexOn_half_sq_add_linear _, contDiff_half_sq_add_linear _⟩
  have hbdd : IsBoundedGame Ω := fun _ ↦ Metric.isBounded_Icc (-1) 1
  have hlip : IsGlobalLipschitzGame skewQuadCost L_own L_other := by
    refine ⟨fun _ ↦ ⟨zero_le_one, by norm_num⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · intro x y₁ y₂ _ _
        rw [skewQuadCost_partialDeriv_zero, skewQuadCost_partialDeriv_zero]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          L_own, one_mul]
        exact le_of_eq (by ring_nf)
      · intro x y₁ y₂ _ _
        rw [skewQuadCost_partialDeriv_one, skewQuadCost_partialDeriv_one]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          L_own, one_mul]
        exact le_of_eq (by ring_nf)
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · intro y _ x₁ x₂
        rw [skewQuadCost_partialDeriv_zero, skewQuadCost_partialDeriv_zero]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          L_other, otherNorm_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
          Finset.sum_singleton, Pi.sub_apply, Real.sqrt_sq_eq_abs]
        rw [show y - 1 / 2 * x₁ 1 - (y - 1 / 2 * x₂ 1) = -(1 / 2) * (x₁ 1 - x₂ 1) by ring,
          abs_mul, abs_neg]
        norm_num
      · intro y _ x₁ x₂
        rw [skewQuadCost_partialDeriv_one, skewQuadCost_partialDeriv_one]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          L_other, otherNorm_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
          Finset.sum_singleton, Pi.sub_apply, Real.sqrt_sq_eq_abs]
        rw [show y + 1 / 2 * x₁ 0 - (y + 1 / 2 * x₂ 0) = (1 / 2) * (x₁ 0 - x₂ 0) by ring,
          abs_mul]
        norm_num
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1
      (pseudoGradient skewQuadCost) := by
    intro x _ y _
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      one_mul]
    simp only [PiLp.sub_apply, pseudoGradient_apply, skewQuadCost_partialDeriv_zero,
      skewQuadCost_partialDeriv_one, RCLike.inner_apply, conj_trivial]
    linarith
  have hstar : GameTheory.IsStarStronglyMonotoneAt Set.univ 1 1 0 (pseudoGradient skewQuadCost) :=
    hstrong.isStarStronglyMonotoneAt (Set.mem_univ 0)
  have hne0 : IsNashEquilibrium Ω skewQuadCost 0 := by
    rw [isNashEquilibrium_iff_isVariationalInequalitySol hconv]
    refine ⟨fun _ ↦ by simp [Ω], fun y _ ↦ ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [sub_zero, pseudoGradient_apply, RCLike.inner_apply, conj_trivial]
    change 0 ≤ y 0 * partialDeriv skewQuadCost 0 0 + y 1 * partialDeriv skewQuadCost 1 0
    rw [skewQuadCost_partialDeriv_zero, skewQuadCost_partialDeriv_one]
    simp
  have hgap0 : gapFunction Ω skewQuadCost 0 = 0 :=
    (gapFunction_eq_zero_iff_isNashEquilibrium hconv hbdd
      (continuousOn_pseudoGradient (hlip.isLipschitzGame Ω))
      (fun x _ y _ ↦ hstrong.isMonotoneOperatorOn zero_le_one x (Set.mem_univ x) y (Set.mem_univ y))
      (fun _ ↦ by simp [Ω])).mpr hne0
  have hW : IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) lazyMixMat2 := by
    refine ⟨⟨fun u v ↦ ?_⟩, fun i j ↦ ?_, ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      exacts [.rfl, SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide), .rfl]
    · fin_cases i <;> fin_cases j <;> simp [lazyMixMat2] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> simp [lazyMixMat2, Fin.sum_univ_two] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp_all [lazyMixMat2]
  have hdiag : ∃ i, 0 < lazyMixMat2 i i := ⟨0, by simp [lazyMixMat2]⟩
  have hcontr : IsSpectralContraction lazyMixMat2 (1 / 2) := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    have hvec : WithLp.toLp 2 (lazyMixMat2 *ᵥ WithLp.ofLp x) -
          WithLp.toLp 2 (Matrix.completeConsensus (Fin 2) *ᵥ WithLp.ofLp x) =
        (1 / 2 : ℝ) • (x - WithLp.toLp 2 (Matrix.completeConsensus (Fin 2) *ᵥ WithLp.ofLp x)) := by
      ext i
      fin_cases i <;>
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          lazyMixMat2, Matrix.of_apply, Matrix.completeConsensus_apply, Fintype.card_fin,
          Fin.sum_univ_two]
        norm_num
        ring
    rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨hconv, hbdd, hlip, hstrong, hstar, hne0, hgap0, hW, hdiag, hcontr⟩

end JointWitness

end Papers.arxiv_2507_11703
