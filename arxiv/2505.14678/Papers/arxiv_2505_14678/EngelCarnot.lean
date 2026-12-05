module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.EngelGroup
public import PaperLib.Geometry.ScatteringDiagram.NilpotentBCH
public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import PaperLib.Geometry.SubRiemannian.CarnotDrift
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.Rat

/-!
# The Engel Lie Algebra, Second Exponential Coordinates, and Horizontal Curves

This module formalizes the Lie-algebraic stratification, step-`3` Baker--Campbell--Hausdorff
formula, second-kind exponential coordinate identification, BCH derivation of the left-invariant
horizontal frame, and coordinate characterization of absolutely continuous horizontal curves on
`EngelGroup` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.14678».engelX1`–`engelX4`, `engelStratum`,
  `isInternal_engelStratum`, `isCarnotStratification_engel`,
  `mulInvariantVectorField_engelX1`, `mulInvariantVectorField_engelX2`: the stratified basis
  $\{X_1, X_2, X_3, X_4\}$ of the Engel Lie algebra with $[X_1, X_2] = X_3$ and
  $[X_1, X_3] = X_4$, its step-`3` Carnot grading, and the coordinate horizontal vector fields.
* `Papers.«arxiv-2505.14678».bchMul_of_stepThree`, `engelSecondExpInv`,
  `engelSecondExpInv_eq_exp`, `engelSecondExpInv_mul_exp_X2`, `engelSecondExpMulEquiv`,
  `engelSecondExp_mul_exp_X1`, `engelSecondExp_mul_exp_X2`,
  `hasDerivAt_engelSecondExp_mul_exp_X1`, `hasDerivAt_engelSecondExp_mul_exp_X2`: step-`3`
  Baker--Campbell--Hausdorff formula, second exponential coordinates on `EngelGroup`, and the
  BCH derivation of the horizontal vector fields.
* `Papers.«arxiv-2505.14678».engelCoords`, `IsEngelHorizontalCurve`,
  `isEngelHorizontalCurve_iff`: coordinate characterization of absolutely continuous horizontal
  curves in the Engel group.

## Source correspondence

* `main.tex` (`arXiv:2505.14678v1`):
  * Definition 2.12 (`\label{Engeldef}`): `engelX1`–`engelX4`, `bracket_engelX1_engelX2`,
    `bracket_engelX1_engelX3`, `engelStratum`, `isInternal_engelStratum`,
    `isCarnotStratification_engel`.
  * Equation (2.3) (`\label{engelhorizontalvectors}`): `mulInvariantVectorField_engelX1`,
    `mulInvariantVectorField_engelX2`.
  * Lemma 2.13 (`\label{Engellift}`): `IsEngelHorizontalCurve`, `isEngelHorizontalCurve_iff`.
  * Section 5 Appendix, step-`3` BCH formula and Equations (5.1)–(5.2)
    (`\label{fornextstep}`, `\label{nextstep}`): `bchMul_of_stepThree`, `engelSecondExpInv`,
    `engelSecondExpInv_mul_exp_X2`, `engelSecondExpInv_eq_exp`, `engelSecondExpMulEquiv`,
    `engelSecondExp_mul_exp_X1`, `engelSecondExp_mul_exp_X2`,
    `hasDerivAt_engelSecondExp_mul_exp_X1`, `hasDerivAt_engelSecondExp_mul_exp_X2`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff DirectSum ENNReal Manifold NNReal Topology commutatorElement

namespace Papers.arxiv_2505_14678

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### 1. Engel Lie Algebra Stratification and Horizontal Vector Fields -/

/-- Canonical ℝ-linear identification between `GroupLieAlgebra I4 EngelGroup` and `E4`. -/
def engelLieEquiv : GroupLieAlgebra I4 EngelGroup ≃ₗ[ℝ] E4 where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem engelLieEquiv_eq_tangentEuc (v : GroupLieAlgebra I4 EngelGroup) :
    engelLieEquiv v = EngelGroup.tangentEuc v := rfl

/-- First horizontal generator $X_1 = (1, 0, 0, 0)$ of the Engel Lie algebra. -/
def engelX1 : GroupLieAlgebra I4 EngelGroup := -EngelGroup.basisE4

/-- Second horizontal generator $X_2 = (0, 1, 0, 0)$ of the Engel Lie algebra. -/
def engelX2 : GroupLieAlgebra I4 EngelGroup := EngelGroup.basisE3

/-- Second-layer generator $X_3 = (0, 0, 1, 0)$ of the Engel Lie algebra. -/
def engelX3 : GroupLieAlgebra I4 EngelGroup := EngelGroup.basisE2

/-- Third-layer central generator $X_4 = (0, 0, 0, 1)$ of the Engel Lie algebra. -/
def engelX4 : GroupLieAlgebra I4 EngelGroup := EngelGroup.basisE1

theorem engelX1_def : engelX1 = -EngelGroup.basisE4 := rfl
theorem engelX2_def : engelX2 = EngelGroup.basisE3 := rfl
theorem engelX3_def : engelX3 = EngelGroup.basisE2 := rfl
theorem engelX4_def : engelX4 = EngelGroup.basisE1 := rfl

private theorem engelLie_ext {x y : GroupLieAlgebra I4 EngelGroup}
    (h : ∀ i : Fin 4, (engelLieEquiv x).ofLp i = (engelLieEquiv y).ofLp i) : x = y :=
  engelLieEquiv.injective (PiLp.ext h)

@[simp] theorem engelLieEquiv_engelX1 : engelLieEquiv engelX1 = WithLp.toLp 2 ![1, 0, 0, 0] := by
  have hb4 : engelLieEquiv EngelGroup.basisE4 = WithLp.toLp 2 ![-1, 0, 0, 0] := rfl
  rw [engelX1_def, map_neg, hb4]
  ext i; fin_cases i <;> simp

@[simp] theorem engelLieEquiv_engelX2 : engelLieEquiv engelX2 = WithLp.toLp 2 ![0, 1, 0, 0] := rfl
@[simp] theorem engelLieEquiv_engelX3 : engelLieEquiv engelX3 = WithLp.toLp 2 ![0, 0, 1, 0] := rfl
@[simp] theorem engelLieEquiv_engelX4 : engelLieEquiv engelX4 = WithLp.toLp 2 ![0, 0, 0, 1] := rfl

/-- Coordinate representation of `engelX1` as `![1, 0, 0, 0]`. -/
theorem engelX1_eq_toLp : engelX1 = engelLieEquiv.symm (WithLp.toLp 2 ![1, 0, 0, 0]) :=
  engelLieEquiv.injective (by simp)

/-- Coordinate representation of `engelX2` as `![0, 1, 0, 0]`. -/
theorem engelX2_eq_toLp : engelX2 = engelLieEquiv.symm (WithLp.toLp 2 ![0, 1, 0, 0]) := rfl

/-- Coordinate representation of `engelX3` as `![0, 0, 1, 0]`. -/
theorem engelX3_eq_toLp : engelX3 = engelLieEquiv.symm (WithLp.toLp 2 ![0, 0, 1, 0]) := rfl

/-- Coordinate representation of `engelX4` as `![0, 0, 0, 1]`. -/
theorem engelX4_eq_toLp : engelX4 = engelLieEquiv.symm (WithLp.toLp 2 ![0, 0, 0, 1]) := rfl

/-- Nonzero Engel Lie bracket $[X_1, X_2] = X_3$. -/
@[simp, grind =]
theorem bracket_engelX1_engelX2 : ⁅engelX1, engelX2⁆ = engelX3 := by
  rw [engelX1_def, engelX2_def, engelX3_def, neg_lie,
    lie_skew EngelGroup.basisE3 EngelGroup.basisE4, EngelGroup.bracket_basisE3_basisE4]

/-- Skew-symmetric counterpart $[X_2, X_1] = -X_3$. -/
@[simp, grind =]
theorem bracket_engelX2_engelX1 : ⁅engelX2, engelX1⁆ = -engelX3 := by
  rw [← lie_skew, bracket_engelX1_engelX2]

/-- Nonzero Engel Lie bracket $[X_1, X_3] = X_4$. -/
@[simp, grind =]
theorem bracket_engelX1_engelX3 : ⁅engelX1, engelX3⁆ = engelX4 := by
  rw [engelX1_def, engelX3_def, engelX4_def, neg_lie,
    lie_skew EngelGroup.basisE2 EngelGroup.basisE4, EngelGroup.bracket_basisE2_basisE4]

/-- Skew-symmetric counterpart $[X_3, X_1] = -X_4$. -/
@[simp, grind =]
theorem bracket_engelX3_engelX1 : ⁅engelX3, engelX1⁆ = -engelX4 := by
  rw [← lie_skew, bracket_engelX1_engelX3]

/-- Vanishing Lie bracket $[X_1, X_4] = 0$. -/
@[simp, grind =]
theorem bracket_engelX1_engelX4 : ⁅engelX1, engelX4⁆ = 0 := by
  rw [engelX1_def, engelX4_def, neg_lie, lie_skew EngelGroup.basisE1 EngelGroup.basisE4,
    EngelGroup.bracket_basisE1_basisE4]

/-- Vanishing Lie bracket $[X_4, X_1] = 0$. -/
@[simp, grind =]
theorem bracket_engelX4_engelX1 : ⁅engelX4, engelX1⁆ = 0 := by
  rw [← lie_skew, bracket_engelX1_engelX4, neg_zero]

/-- Vanishing Lie bracket $[X_2, X_3] = 0$. -/
@[simp, grind =]
theorem bracket_engelX2_engelX3 : ⁅engelX2, engelX3⁆ = 0 := by
  rw [engelX2_def, engelX3_def, ← lie_skew EngelGroup.basisE3 EngelGroup.basisE2,
    EngelGroup.bracket_basisE2_basisE3, neg_zero]

/-- Vanishing Lie bracket $[X_3, X_2] = 0$. -/
@[simp, grind =]
theorem bracket_engelX3_engelX2 : ⁅engelX3, engelX2⁆ = 0 := by
  rw [← lie_skew, bracket_engelX2_engelX3, neg_zero]

/-- Vanishing Lie bracket $[X_2, X_4] = 0$. -/
@[simp, grind =]
theorem bracket_engelX2_engelX4 : ⁅engelX2, engelX4⁆ = 0 := by
  rw [engelX2_def, engelX4_def, ← lie_skew EngelGroup.basisE3 EngelGroup.basisE1,
    EngelGroup.bracket_basisE1_basisE3, neg_zero]

/-- Vanishing Lie bracket $[X_4, X_2] = 0$. -/
@[simp, grind =]
theorem bracket_engelX4_engelX2 : ⁅engelX4, engelX2⁆ = 0 := by
  rw [← lie_skew, bracket_engelX2_engelX4, neg_zero]

/-- Vanishing Lie bracket $[X_3, X_4] = 0$. -/
@[simp, grind =]
theorem bracket_engelX3_engelX4 : ⁅engelX3, engelX4⁆ = 0 := by
  rw [engelX3_def, engelX4_def, ← lie_skew EngelGroup.basisE2 EngelGroup.basisE1,
    EngelGroup.bracket_basisE1_basisE2, neg_zero]

/-- Vanishing Lie bracket $[X_4, X_3] = 0$. -/
@[simp, grind =]
theorem bracket_engelX4_engelX3 : ⁅engelX4, engelX3⁆ = 0 := by
  rw [← lie_skew, bracket_engelX3_engelX4, neg_zero]

/-- Canonical ℝ-basis `(X₁, X₂, X₃, X₄)` of the Engel Lie algebra. -/
def engelBasis : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4 EngelGroup) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map engelLieEquiv.symm

@[simp] theorem engelBasis_zero : engelBasis 0 = engelX1 :=
  engelLie_ext fun i ↦ by fin_cases i <;> simp [engelBasis]

@[simp] theorem engelBasis_one : engelBasis 1 = engelX2 :=
  engelLie_ext fun i ↦ by fin_cases i <;> simp [engelBasis]

@[simp] theorem engelBasis_two : engelBasis 2 = engelX3 :=
  engelLie_ext fun i ↦ by fin_cases i <;> simp [engelBasis]

@[simp] theorem engelBasis_three : engelBasis 3 = engelX4 :=
  engelLie_ext fun i ↦ by fin_cases i <;> simp [engelBasis]

/-- Coordinates of `c₁ • X₁ + c₂ • X₂ + c₃ • X₃ + c₄ • X₄` under `engelLieEquiv`. -/
@[simp]
theorem engelLieEquiv_linearComb (c₁ c₂ c₃ c₄ : ℝ) :
    engelLieEquiv (c₁ • engelX1 + c₂ • engelX2 + c₃ • engelX3 + c₄ • engelX4) =
      WithLp.toLp 2 ![c₁, c₂, c₃, c₄] := by
  simp only [map_add, map_smul, engelLieEquiv_engelX1, engelLieEquiv_engelX2,
    engelLieEquiv_engelX3, engelLieEquiv_engelX4]
  ext i; fin_cases i <;> simp

/-- Every element of the Engel Lie algebra expands uniquely along `(X₁, X₂, X₃, X₄)`. -/
theorem eq_engelLinearComb (v : GroupLieAlgebra I4 EngelGroup) :
    v = (engelLieEquiv v).ofLp 0 • engelX1 + (engelLieEquiv v).ofLp 1 • engelX2 +
          (engelLieEquiv v).ofLp 2 • engelX3 + (engelLieEquiv v).ofLp 3 • engelX4 :=
  engelLie_ext fun i ↦ by rw [engelLieEquiv_linearComb]; fin_cases i <;> rfl

/-- Explicit Lie bracket formula in the `(X₁, X₂, X₃, X₄)` basis. -/
theorem bracket_engel_eq_linearComb (v w : GroupLieAlgebra I4 EngelGroup) :
    ⁅v, w⁆ =
      ((engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 1 -
        (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 1) • engelX3 +
      ((engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 2 -
        (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 2) • engelX4 := by
  have h : ⁅v, w⁆ = (0 : ℝ) • engelX1 + (0 : ℝ) • engelX2 +
      ((engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 1 -
        (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 1) • engelX3 +
      ((engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 2 -
        (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 2) • engelX4 := by
    refine engelLie_ext fun i ↦ ?_
    rw [engelLieEquiv_linearComb]
    have hb : engelLieEquiv ⁅v, w⁆ = WithLp.toLp 2 ![0, 0,
        (engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 1 -
          (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 1,
        (engelLieEquiv v).ofLp 0 * (engelLieEquiv w).ofLp 2 -
          (engelLieEquiv w).ofLp 0 * (engelLieEquiv v).ofLp 2] :=
      EngelGroup.bracket_apply v w
    rw [hb]
  simpa using h

/-- The step-`3` Carnot stratification `V₁ ⊕ V₂ ⊕ V₃` of the Engel Lie algebra, with
`V₁ = span ℝ {X₁, X₂}`, `V₂ = span ℝ {X₃}`, `V₃ = span ℝ {X₄}`, and `⊥` in degrees `0` and `≥ 4`. -/
def engelStratum : ℕ → Submodule ℝ (GroupLieAlgebra I4 EngelGroup)
  | 1 => Submodule.span ℝ {engelX1, engelX2}
  | 2 => Submodule.span ℝ {engelX3}
  | 3 => Submodule.span ℝ {engelX4}
  | _ => ⊥

theorem engelStratum_def (k : ℕ) :
    engelStratum k =
      match k with
      | 1 => Submodule.span ℝ {engelX1, engelX2}
      | 2 => Submodule.span ℝ {engelX3}
      | 3 => Submodule.span ℝ {engelX4}
      | _ => ⊥ := rfl

@[simp, grind =] theorem engelStratum_zero : engelStratum 0 = ⊥ := rfl
@[simp, grind =] theorem engelStratum_one :
    engelStratum 1 = Submodule.span ℝ {engelX1, engelX2} := rfl
@[simp, grind =] theorem engelStratum_two : engelStratum 2 = Submodule.span ℝ {engelX3} := rfl
@[simp, grind =] theorem engelStratum_three : engelStratum 3 = Submodule.span ℝ {engelX4} := rfl
@[simp, grind =] theorem engelStratum_of_gt_three {k : ℕ} (hk : 3 < k) : engelStratum k = ⊥ := by
  rcases k with _ | _ | _ | _ | k <;> try omega
  rfl

/-- `engelStratum` forms an internal direct sum decomposition `V₁ ⊕ V₂ ⊕ V₃` of the Engel Lie
algebra. -/
theorem isInternal_engelStratum : DirectSum.IsInternal engelStratum := by
  let w : Fin 4 → ℕ := ![1, 1, 2, 3]
  have hbot {d : ℕ} (hd : ∀ i : Fin 4, w i ≠ d) :
      Submodule.span ℝ (engelBasis '' {i : Fin 4 | w i = d}) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨i, hi, rfl⟩; exact False.elim (hd i hi)
  have hfib (c : ℕ) : engelStratum c = Submodule.span ℝ (engelBasis '' {i : Fin 4 | w i = c}) := by
    rcases c with _ | _ | _ | _ | c
    · exact (hbot fun i ↦ by fin_cases i <;> decide).symm
    · rw [engelStratum_one]; congr 1; ext v; constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl, engelBasis_zero⟩
        · exact ⟨1, rfl, engelBasis_one⟩
      · rintro ⟨i, hw, rfl⟩
        fin_cases i
        · exact Or.inl engelBasis_zero
        · exact Or.inr engelBasis_one
        · simp [w] at hw
        · simp [w] at hw
    · rw [engelStratum_two]; congr 1; ext v; constructor
      · rintro rfl; exact ⟨2, rfl, engelBasis_two⟩
      · rintro ⟨i, hw, rfl⟩
        fin_cases i <;> first | exact engelBasis_two | simp [w] at hw
    · rw [engelStratum_three]; congr 1; ext v; constructor
      · rintro rfl; exact ⟨3, rfl, engelBasis_three⟩
      · rintro ⟨i, hw, rfl⟩
        fin_cases i <;> first | exact engelBasis_three | simp [w] at hw
    · rw [engelStratum_of_gt_three (by omega)]
      exact (hbot fun i ↦ by fin_cases i <;> simp [w]).symm
  simpa only [← hfib] using engelBasis.isInternal_span_image_fiber w

private theorem mem_engelStratum_one_coords {v : GroupLieAlgebra I4 EngelGroup}
    (hv : v ∈ engelStratum 1) :
    (engelLieEquiv v).ofLp 2 = 0 ∧ (engelLieEquiv v).ofLp 3 = 0 := by
  rw [engelStratum_one] at hv
  refine Submodule.span_induction (p := fun v _ ↦
      (engelLieEquiv v).ofLp 2 = 0 ∧ (engelLieEquiv v).ofLp 3 = 0)
    ?_ ⟨by simp, by simp⟩
    (fun x y _ _ hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
    (fun c x _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩) hv
  rintro _ (rfl | rfl) <;> simp

/-- Compatibility of the Engel Lie bracket with the `ℕ`-grading `engelStratum`. -/
scoped instance instGradedBracketEngelStratum :
    SetLike.GradedBracket engelStratum engelStratum where
  bracket_mem := by
    intro i j x y hx hy
    change ⁅x, y⁆ ∈ engelStratum (i + j)
    rcases i with _ | _ | _ | _ | i
    · rw [engelStratum_zero, Submodule.mem_bot] at hx; simp [hx]
    · obtain ⟨hx2, _⟩ := mem_engelStratum_one_coords hx
      rcases j with _ | _ | _ | _ | j
      · rw [engelStratum_zero, Submodule.mem_bot] at hy; simp [hy]
      · obtain ⟨hy2, _⟩ := mem_engelStratum_one_coords hy
        rw [show 1 + 1 = 2 from rfl, engelStratum_two, Submodule.mem_span_singleton]
        refine ⟨(engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 1 -
          (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 1, ?_⟩
        rw [bracket_engel_eq_linearComb, hx2, hy2]; simp
      · rw [engelStratum_two, Submodule.mem_span_singleton] at hy; obtain ⟨c, rfl⟩ := hy
        rw [show 1 + 2 = 3 from rfl, engelStratum_three, Submodule.mem_span_singleton]
        refine ⟨(engelLieEquiv x).ofLp 0 * c, ?_⟩
        rw [bracket_engel_eq_linearComb, hx2]; simp
      · rw [engelStratum_three, Submodule.mem_span_singleton] at hy; obtain ⟨c, rfl⟩ := hy
        rw [engelStratum_of_gt_three (by omega), Submodule.mem_bot, bracket_engel_eq_linearComb]
        simp
      · rw [engelStratum_of_gt_three (by omega), Submodule.mem_bot] at hy; simp [hy]
    · rw [engelStratum_two, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
      rcases j with _ | _ | _ | _ | j
      · rw [engelStratum_zero, Submodule.mem_bot] at hy; simp [hy]
      · obtain ⟨hy2, _⟩ := mem_engelStratum_one_coords hy
        rw [show 2 + 1 = 3 from rfl, engelStratum_three, Submodule.mem_span_singleton]
        refine ⟨-((engelLieEquiv y).ofLp 0 * c), ?_⟩
        rw [bracket_engel_eq_linearComb, hy2]; simp [neg_smul]
      · rw [engelStratum_two, Submodule.mem_span_singleton] at hy; obtain ⟨c', rfl⟩ := hy; simp
      · rw [engelStratum_three, Submodule.mem_span_singleton] at hy; obtain ⟨c', rfl⟩ := hy; simp
      · rw [engelStratum_of_gt_three (by omega), Submodule.mem_bot] at hy; simp [hy]
    · rw [engelStratum_three, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
      rcases j with _ | j
      · rw [engelStratum_zero, Submodule.mem_bot] at hy; simp [hy]
      · rw [engelStratum_of_gt_three (by omega), Submodule.mem_bot, bracket_engel_eq_linearComb]
        simp
    · rw [engelStratum_of_gt_three (by omega), Submodule.mem_bot] at hx; simp [hx]

/-- Scoped `GradedLieAlgebra` instance on the Engel Lie algebra via `engelStratum`. -/
scoped instance instGradedLieAlgebraEngelStratum : GradedLieAlgebra engelStratum where
  toGradedBracket := inferInstance
  toDecomposition := isInternal_engelStratum.chooseDecomposition

/-- `engelStratum` is a step-`3` Carnot stratification of the Engel Lie algebra. -/
theorem isCarnotStratification_engel : LieAlgebra.IsCarnotStratification engelStratum 3 := by
  rw [LieAlgebra.isCarnotStratification_iff]
  refine ⟨engelStratum_zero, fun k hk ↦ engelStratum_of_gt_three hk, fun k hk ↦ ?_⟩
  rcases k with _ | _ | _ | k
  · omega
  · refine le_antisymm ?_ (Submodule.lieBracketSpan_le.mpr fun u hu w hw ↦
      SetLike.GradedBracket.bracket_mem hu hw)
    rw [show 1 + 1 = 2 from rfl, engelStratum_two, Submodule.span_singleton_le_iff_mem,
      ← bracket_engelX1_engelX2, engelStratum_one]
    exact Submodule.lie_mem_lieBracketSpan (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · refine le_antisymm ?_ (Submodule.lieBracketSpan_le.mpr fun u hu w hw ↦
      SetLike.GradedBracket.bracket_mem hu hw)
    rw [show 2 + 1 = 3 from rfl, engelStratum_three, Submodule.span_singleton_le_iff_mem,
      ← bracket_engelX1_engelX3, engelStratum_one, engelStratum_two]
    exact Submodule.lie_mem_lieBracketSpan (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_singleton _))
  · rw [engelStratum_of_gt_three (by omega), eq_comm, eq_bot_iff, Submodule.lieBracketSpan_le]
    intro u hu w hw
    have hmem := SetLike.GradedBracket.bracket_mem hu hw
    change ⁅u, w⁆ ∈ engelStratum (1 + (k + 3)) at hmem
    rwa [engelStratum_of_gt_three (by omega)] at hmem

/-- Scoped nilpotency witness for the Engel Lie algebra. -/
scoped instance instIsNilpotentEngelLieAlgebra :
    LieRing.IsNilpotent (GroupLieAlgebra I4 EngelGroup) :=
  LieAlgebra.isNilpotent_of_isCarnotStratification isCarnotStratification_engel

/-- Scoped rational module structure on the Engel Lie algebra via `ℚ → ℝ`. -/
scoped instance instModuleRatEngelLieAlgebra : Module ℚ (GroupLieAlgebra I4 EngelGroup) :=
  Module.compHom (GroupLieAlgebra I4 EngelGroup) (algebraMap ℚ ℝ)

/-- Compatibility between `ℚ` and `ℝ` scalar actions on the Engel Lie algebra. -/
scoped instance instIsScalarTowerRatRealEngelLieAlgebra :
    IsScalarTower ℚ ℝ (GroupLieAlgebra I4 EngelGroup) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- All four-fold nested brackets vanish in the Engel Lie algebra. -/
theorem bracket_four_engel_eq_zero (a b c d : GroupLieAlgebra I4 EngelGroup) :
    ⁅a, ⁅b, ⁅c, d⁆⁆⁆ = 0 := by
  have h1 : ⁅c, d⁆ ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I4 EngelGroup)
      (GroupLieAlgebra I4 EngelGroup) 1 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial
  have h2 : ⁅b, ⁅c, d⁆⁆ ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I4 EngelGroup)
      (GroupLieAlgebra I4 EngelGroup) 2 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial h1
  have h3 : ⁅a, ⁅b, ⁅c, d⁆⁆⁆ ∈ LieModule.lowerCentralSeries ℝ (GroupLieAlgebra I4 EngelGroup)
      (GroupLieAlgebra I4 EngelGroup) 3 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial h2
  rwa [isCarnotStratification_engel.lowerCentralSeries_eq_bot, LieSubmodule.mem_bot] at h3

/-- The algebraic homogeneous dimension of `engelStratum` equals `7 = 1·2 + 2·1 + 3·1`. -/
@[simp, grind =]
theorem homogeneousDim_engelStratum : LieAlgebra.homogeneousDim engelStratum = 7 := by
  have hsum := LieAlgebra.finrank_eq_sum_Icc_of_isCarnotStratification isCarnotStratification_engel
  have hhom := LieAlgebra.homogeneousDim_eq_sum_Icc engelStratum
    (fun k hk ↦ isCarnotStratification_engel.eq_bot_of_gt hk)
  have hfr4 : Module.finrank ℝ (GroupLieAlgebra I4 EngelGroup) = 4 := by
    rw [Module.finrank_eq_card_basis engelBasis, Fintype.card_fin]
  have hx3 : engelX3 ≠ 0 := by rw [← engelBasis_two]; exact engelBasis.ne_zero 2
  have hx4 : engelX4 ≠ 0 := by rw [← engelBasis_three]; exact engelBasis.ne_zero 3
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hfr4,
    engelStratum_two, finrank_span_singleton hx3, engelStratum_three,
    finrank_span_singleton hx4] at hsum
  rw [hhom, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    engelStratum_two, finrank_span_singleton hx3, engelStratum_three,
    finrank_span_singleton hx4]
  omega

/-- Coordinate formula $X_1(g) = \partial_1 = (1, 0, 0, 0)$ for the first horizontal left-invariant
vector field on `EngelGroup`. -/
@[simp, grind =]
theorem mulInvariantVectorField_engelX1 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) engelX1 g = WithLp.toLp 2 ![1, 0, 0, 0] := by
  have h1 : EngelGroup.tangentEuc engelX1 = WithLp.toLp 2 ![1, 0, 0, 0] := engelLieEquiv_engelX1
  exact PiLp.ext fun i ↦ by
    rw [EngelGroup.mulInvariantVectorField_apply, h1]
    fin_cases i <;> simp

/-- Coordinate formula $X_2(g) = \partial_2 + g_1 \partial_3 + \tfrac{1}{2} g_1^2 \partial_4$ for
the second horizontal left-invariant vector field on `EngelGroup`. -/
@[simp, grind =]
theorem mulInvariantVectorField_engelX2 (g : EngelGroup) :
    mulInvariantVectorField (I := I4) engelX2 g =
      WithLp.toLp 2 ![0, 1, g.a, (1 / 2 : ℝ) * g.a ^ 2] :=
  EngelGroup.mulInvariantVectorField_basisE3 g

/-! ### 2. Step-3 Baker--Campbell--Hausdorff Formula and Second Exponential Coordinates -/

private theorem assoc_exp_stepThree {A : Type*} [Ring A] [Algebra ℚ A] (J : Ideal A)
    [J.IsTwoSided] (hJ4 : J ^ 4 = ⊥) {a b : A} (ha : a ∈ J) (hb : b ∈ J) :
    IsNilpotent.exp
        (a + b + (1 / 2 : ℚ) • (a * b - b * a) +
          (1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) -
          (1 / 12 : ℚ) • (b * (a * b - b * a) - (a * b - b * a) * b)) =
      IsNilpotent.exp a * IsNilpotent.exp b := by
  have hmem4_zero : ∀ {u : A}, u ∈ J ^ 4 → u = 0 := fun hu ↦ by rwa [hJ4, Ideal.mem_bot] at hu
  have hmul4 : ∀ {w x y z : A}, w ∈ J → x ∈ J → y ∈ J → z ∈ J → w * x * y * z = 0 :=
    fun hw hx hy hz ↦ hmem4_zero (by
      rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hw hx) hy) hz)
  have hmul22 : ∀ {x y : A}, x ∈ J ^ 2 → y ∈ J ^ 2 → x * y = 0 := fun {x y} hx hy ↦ by
    rw [Submodule.pow_succ, Submodule.pow_one] at hx hy
    refine Submodule.mul_induction_on hx (fun u₁ hu₁ u₂ hu₂ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    refine Submodule.mul_induction_on hy (fun v₁ hv₁ v₂ hv₂ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
    rw [← mul_assoc]; exact hmul4 hu₁ hu₂ hv₁ hv₂
  let d : A := a * b - b * a
  have hd_mem2 : d ∈ J ^ 2 := by
    dsimp only [d]; rw [Submodule.pow_succ, Submodule.pow_one]
    exact sub_mem (Ideal.mul_mem_mul ha hb) (Ideal.mul_mem_mul hb ha)
  let c₂ : A := (1 / 2 : ℚ) • d
  have hc₂_mem2 : c₂ ∈ J ^ 2 := by
    dsimp only [c₂]; rw [Algebra.smul_def]; exact (J ^ 2).mul_mem_left _ hd_mem2
  have hc₂_memJ : c₂ ∈ J := Ideal.pow_le_self (by decide : 2 ≠ 0) hc₂_mem2
  let c₃ : A := (1 / 12 : ℚ) • (a * d - d * a) - (1 / 12 : ℚ) • (b * d - d * b)
  have hc₃_mem3 : c₃ ∈ J ^ 3 := by
    dsimp only [c₃]; rw [Algebra.smul_def, Algebra.smul_def]
    have had : a * d - d * a ∈ J ^ 3 := sub_mem
      (by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul ha hd_mem2)
      (by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hd_mem2 ha)
    have hbd : b * d - d * b ∈ J ^ 3 := sub_mem
      (by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hb hd_mem2)
      (by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hd_mem2 hb)
    exact sub_mem ((J ^ 3).mul_mem_left _ had) ((J ^ 3).mul_mem_left _ hbd)
  have hc₃_memJ : c₃ ∈ J := Ideal.pow_le_self (by decide : 3 ≠ 0) hc₃_mem3
  have hmul_c₃_right : ∀ {u : A}, u ∈ J → u * c₃ = 0 := fun hu ↦
    hmem4_zero (by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hu hc₃_mem3)
  have hmul_c₃_left : ∀ {u : A}, u ∈ J → c₃ * u = 0 := fun hu ↦
    hmem4_zero (by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hc₃_mem3 hu)
  have hc₂_sq : c₂ * c₂ = 0 := hmul22 hc₂_mem2 hc₂_mem2
  have hmul_c₂_uv : ∀ {u v : A}, u ∈ J → v ∈ J → c₂ * u * v = 0 := fun hu hv ↦
    hmem4_zero (by
      rw [Submodule.pow_succ, Submodule.pow_succ]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hc₂_mem2 hu) hv)
  have hmul_u_c₂_v : ∀ {u v : A}, u ∈ J → v ∈ J → u * c₂ * v = 0 := fun {u v} hu hv ↦
    hmem4_zero (by
      rw [Submodule.pow_succ]
      have huc : u * c₂ ∈ J ^ 3 := by
        rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hu hc₂_mem2
      exact Ideal.mul_mem_mul huc hv)
  have hmul_uv_c₂ : ∀ {u v : A}, u ∈ J → v ∈ J → u * v * c₂ = 0 := fun {u v} hu hv ↦
    hmul22 (by rw [Submodule.pow_succ, Submodule.pow_one]; exact Ideal.mul_mem_mul hu hv) hc₂_mem2
  let s := a + b
  have hs_mem : s ∈ J := J.add_mem ha hb
  let z := s + c₂ + c₃
  have hz_eq : a + b + (1 / 2 : ℚ) • (a * b - b * a) +
      (1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) -
      (1 / 12 : ℚ) • (b * (a * b - b * a) - (a * b - b * a) * b) = z := by
    dsimp only [z, s, c₂, c₃, d]; abel
  rw [hz_eq]
  have hz_mem : z ∈ J := J.add_mem (J.add_mem hs_mem hc₂_memJ) hc₃_memJ
  have ha4 : a ^ 4 = 0 := by rw [pow_succ, pow_succ, pow_two]; exact hmul4 ha ha ha ha
  have hb4 : b ^ 4 = 0 := by rw [pow_succ, pow_succ, pow_two]; exact hmul4 hb hb hb hb
  have hz4 : z ^ 4 = 0 := by
    rw [pow_succ, pow_succ, pow_two]; exact hmul4 hz_mem hz_mem hz_mem hz_mem
  have hz2 : z ^ 2 = s ^ 2 + s * c₂ + c₂ * s := by
    dsimp only [z]
    rw [show (s + c₂ + c₃) ^ 2 =
          s ^ 2 + s * c₂ + c₂ * s + c₂ * c₂ + (s + c₂) * c₃ + c₃ * (s + c₂ + c₃) by noncomm_ring,
      hc₂_sq, hmul_c₃_right (J.add_mem hs_mem hc₂_memJ), hmul_c₃_left hz_mem]
    abel
  have hz3 : z ^ 3 = s ^ 3 := by
    rw [pow_succ z 2, hz2]
    dsimp only [z]
    rw [show (s ^ 2 + s * c₂ + c₂ * s) * (s + c₂ + c₃) =
          s ^ 3 + s * s * c₂ + s * c₂ * s + c₂ * s * s + s * (c₂ * c₂) + c₂ * s * c₂ +
            (s ^ 2 + s * c₂ + c₂ * s) * c₃ by noncomm_ring,
      hmul_uv_c₂ hs_mem hs_mem, hmul_u_c₂_v hs_mem hs_mem, hmul_c₂_uv hs_mem hs_mem, hc₂_sq,
      hmul_c₂_uv hs_mem hc₂_memJ,
      hmul_c₃_right (add_mem (add_mem (by rw [pow_two]; exact J.mul_mem_left s hs_mem)
        (J.mul_mem_left s hc₂_memJ)) (J.mul_mem_left c₂ hs_mem))]
    simp
  rw [IsNilpotent.exp_eq_sum hz4, IsNilpotent.exp_eq_sum ha4, IsNilpotent.exp_eq_sum hb4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one, hz2, hz3]
  rw [show ((2 : ℕ) : ℚ) = 2 by norm_num, show ((6 : ℕ) : ℚ) = 6 by norm_num]
  have hb2_mem : b ^ 2 ∈ J := by rw [pow_two]; exact J.mul_mem_left b hb
  have hb3_mem : b ^ 3 ∈ J := by rw [pow_succ]; exact J.mul_mem_left (b ^ 2) hb
  have hab3 : a * b ^ 3 = 0 := by
    rw [pow_succ b 2, pow_two, ← mul_assoc, ← mul_assoc]; exact hmul4 ha hb hb hb
  have ha2b2 : a ^ 2 * b ^ 2 = 0 := by
    rw [pow_two a, pow_two b, ← mul_assoc]; exact hmul4 ha ha hb hb
  have ha2b3 : a ^ 2 * b ^ 3 = 0 := by
    rw [pow_two a, pow_succ b 2, ← mul_assoc]; exact hmul4 ha ha hb2_mem hb
  have ha3b : a ^ 3 * b = 0 := by rw [pow_succ a 2, pow_two]; exact hmul4 ha ha ha hb
  have ha3b2 : a ^ 3 * b ^ 2 = 0 := by rw [pow_succ a 2, pow_two]; exact hmul4 ha ha ha hb2_mem
  have ha3b3 : a ^ 3 * b ^ 3 = 0 := by rw [pow_succ a 2, pow_two]; exact hmul4 ha ha ha hb3_mem
  have hrhs : (1 + a + (2 : ℚ)⁻¹ • a ^ 2 + (6 : ℚ)⁻¹ • a ^ 3) *
        (1 + b + (2 : ℚ)⁻¹ • b ^ 2 + (6 : ℚ)⁻¹ • b ^ 3) =
      1 + a + b + (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 +
        (6 : ℚ)⁻¹ • a ^ 3 + (2 : ℚ)⁻¹ • (a ^ 2 * b) + (2 : ℚ)⁻¹ • (a * b ^ 2) +
        (6 : ℚ)⁻¹ • b ^ 3 := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      hab3, ha2b2, ha2b3, ha3b, ha3b2, ha3b3, smul_zero, add_zero]
    abel
  rw [hrhs]
  dsimp only [z, s, c₂, c₃, d]
  have hdeg2 : (1 / 2 : ℚ) • (a * b - b * a) + (2 : ℚ)⁻¹ • (a + b) ^ 2 =
      (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 := by
    rw [show (1 / 2 : ℚ) = (2 : ℚ)⁻¹ by norm_num, ← smul_add,
      show (a * b - b * a) + (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 by noncomm_ring,
      ← two_smul ℚ (a * b), smul_add, smul_add, smul_smul]
    norm_num
  have hdeg3 :
      ((1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) -
        (1 / 12 : ℚ) • (b * (a * b - b * a) - (a * b - b * a) * b)) +
      (2 : ℚ)⁻¹ • ((a + b) * ((1 / 2 : ℚ) • (a * b - b * a)) +
        ((1 / 2 : ℚ) • (a * b - b * a)) * (a + b)) +
      (6 : ℚ)⁻¹ • (a + b) ^ 3 =
      (6 : ℚ)⁻¹ • a ^ 3 + (2 : ℚ)⁻¹ • (a ^ 2 * b) + (2 : ℚ)⁻¹ • (a * b ^ 2) +
        (6 : ℚ)⁻¹ • b ^ 3 := by
    have hcore :
        (a * (a * b - b * a) - (a * b - b * a) * a) -
          (b * (a * b - b * a) - (a * b - b * a) * b) +
          (3 : ℕ) • ((a + b) * (a * b - b * a) + (a * b - b * a) * (a + b)) +
          (2 : ℕ) • (a + b) ^ 3 =
        (2 : ℕ) • a ^ 3 + (6 : ℕ) • (a ^ 2 * b) + (6 : ℕ) • (a * b ^ 2) +
          (2 : ℕ) • b ^ 3 := by noncomm_ring
    have h12 := congrArg ((1 / 12 : ℚ) • ·) hcore
    simp only [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at h12
    norm_num at h12
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul]
    norm_num
    simp only [smul_sub]
    exact h12
  calc 1 + (a + b + (1 / 2 : ℚ) • (a * b - b * a) +
        ((1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) -
          (1 / 12 : ℚ) • (b * (a * b - b * a) - (a * b - b * a) * b))) +
      (2 : ℚ)⁻¹ • ((a + b) ^ 2 + (a + b) * ((1 / 2 : ℚ) • (a * b - b * a)) +
        ((1 / 2 : ℚ) • (a * b - b * a)) * (a + b)) +
      (6 : ℚ)⁻¹ • (a + b) ^ 3
    _ = 1 + a + b + ((1 / 2 : ℚ) • (a * b - b * a) + (2 : ℚ)⁻¹ • (a + b) ^ 2) +
        (((1 / 12 : ℚ) • (a * (a * b - b * a) - (a * b - b * a) * a) -
            (1 / 12 : ℚ) • (b * (a * b - b * a) - (a * b - b * a) * b)) +
          (2 : ℚ)⁻¹ • ((a + b) * ((1 / 2 : ℚ) • (a * b - b * a)) +
            ((1 / 2 : ℚ) • (a * b - b * a)) * (a + b)) +
          (6 : ℚ)⁻¹ • (a + b) ^ 3) := by simp only [smul_add]; abel
    _ = 1 + a + b + (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 +
        (6 : ℚ)⁻¹ • a ^ 3 + (2 : ℚ)⁻¹ • (a ^ 2 * b) + (2 : ℚ)⁻¹ • (a * b ^ 2) +
        (6 : ℚ)⁻¹ • b ^ 3 := by rw [hdeg2, hdeg3]; abel

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Step-`3` Baker--Campbell--Hausdorff formula**: in any nilpotent `ℚ`-Lie ring whose four-fold
nested brackets vanish (`∀ a b c d, ⁅a, ⁅b, ⁅c, d⁆⁆⁆ = 0`),
$$x \ast_{\mathrm{BCH}} y = x + y + \tfrac{1}{2}[x, y] + \tfrac{1}{12}[x, [x, y]]
  - \tfrac{1}{12}[y, [x, y]].$$ -/
theorem bchMul_of_stepThree {L : Type*} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L]
    (hL : ∀ a b c d : L, ⁅a, ⁅b, ⁅c, d⁆⁆⁆ = 0) (x y : L) :
    TauCeti.bchMul x y =
      x + y + (1 / 2 : ℚ) • ⁅x, y⁆ + (1 / 12 : ℚ) • ⁅x, ⁅x, y⁆⁆ -
        (1 / 12 : ℚ) • ⁅y, ⁅x, y⁆⁆ := by
  let _ : LieAlgebra ℚ L := TauCeti.lieAlgebraRatOfModule L
  have hlcs3 : LieModule.lowerCentralSeries ℚ L L 3 = ⊥ := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
    intro a _ m hm
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
    refine Submodule.span_induction (p := fun m _ ↦ ⁅a, m⁆ = 0) ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [lie_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [lie_smul, hu, smul_zero]) hm
    rintro _ ⟨b, -, n, hn, rfl⟩
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hn
    exact Submodule.span_induction (p := fun n _ ↦ ⁅a, ⁅b, n⁆⁆ = 0)
      (by rintro _ ⟨c, -, d, -, rfl⟩; exact hL a b c d) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [lie_add, lie_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [lie_smul, lie_smul, hu, smul_zero]) hn
  apply TauCeti.truncatedEnvelopingLieHom_injective ℚ L (by decide : 1 ≤ 4) hlcs3
  let f := TauCeti.truncatedEnvelopingLieHom ℚ L 4
  have hexp := assoc_exp_stepThree (TauCeti.truncatedAugIdeal ℚ L 4)
    (TauCeti.truncatedAugIdeal_pow_eq_bot ℚ L 4)
    (TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℚ L 4 x)
    (TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℚ L 4 y)
  have hmap : f (x + y + (1 / 2 : ℚ) • ⁅x, y⁆ + (1 / 12 : ℚ) • ⁅x, ⁅x, y⁆⁆ -
        (1 / 12 : ℚ) • ⁅y, ⁅x, y⁆⁆) =
      f x + f y + (1 / 2 : ℚ) • (f x * f y - f y * f x) +
        (1 / 12 : ℚ) • (f x * (f x * f y - f y * f x) - (f x * f y - f y * f x) * f x) -
        (1 / 12 : ℚ) • (f y * (f x * f y - f y * f x) - (f x * f y - f y * f x) * f y) := by
    simp only [map_sub, map_add, map_smul, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  rw [TauCeti.truncatedEnvelopingLieHom_rat_bchMul 4 x y, ← hexp, ← hmap,
    IsNilpotent.log_exp (TauCeti.isNilpotent_truncatedEnvelopingLieHom ℚ L 4 _)]

/-- Step-`3` Baker--Campbell--Hausdorff formula on the Engel Lie algebra with real scalars. -/
theorem bchMul_engel_eq (x y : GroupLieAlgebra I4 EngelGroup) :
    TauCeti.bchMul x y =
      x + y + (1 / 2 : ℝ) • ⁅x, y⁆ + (1 / 12 : ℝ) • ⁅x, ⁅x, y⁆⁆ -
        (1 / 12 : ℝ) • ⁅y, ⁅x, y⁆⁆ := by
  rw [bchMul_of_stepThree bracket_four_engel_eq_zero x y]
  change x + y + ((1 / 2 : ℚ) : ℝ) • ⁅x, y⁆ + ((1 / 12 : ℚ) : ℝ) • ⁅x, ⁅x, y⁆⁆ -
      ((1 / 12 : ℚ) : ℝ) • ⁅y, ⁅x, y⁆⁆ = _
  push_cast
  rfl

/-- Explicit coordinate formula for `TauCeti.bchMul` on the Engel Lie algebra. -/
theorem bchMul_engel_coords (x y : GroupLieAlgebra I4 EngelGroup) :
    TauCeti.bchMul x y =
      ((engelLieEquiv x).ofLp 0 + (engelLieEquiv y).ofLp 0) • engelX1 +
      ((engelLieEquiv x).ofLp 1 + (engelLieEquiv y).ofLp 1) • engelX2 +
      ((engelLieEquiv x).ofLp 2 + (engelLieEquiv y).ofLp 2 +
        (1 / 2 : ℝ) * ((engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 1 -
          (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 1)) • engelX3 +
      ((engelLieEquiv x).ofLp 3 + (engelLieEquiv y).ofLp 3 +
        (1 / 2 : ℝ) * ((engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 2 -
          (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 2) +
        (1 / 12 : ℝ) * ((engelLieEquiv x).ofLp 0 - (engelLieEquiv y).ofLp 0) *
          ((engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 1 -
            (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 1)) • engelX4 := by
  rw [bchMul_engel_eq]
  refine engelLie_ext fun i ↦ ?_
  rw [engelLieEquiv_linearComb]
  simp only [map_sub, map_add, map_smul]
  have hb1 : engelLieEquiv ⁅x, y⁆ = WithLp.toLp 2 ![0, 0,
      (engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 1 -
        (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 1,
      (engelLieEquiv x).ofLp 0 * (engelLieEquiv y).ofLp 2 -
        (engelLieEquiv y).ofLp 0 * (engelLieEquiv x).ofLp 2] :=
    EngelGroup.bracket_apply x y
  have hb2 : engelLieEquiv ⁅x, ⁅x, y⁆⁆ = WithLp.toLp 2 ![0, 0,
      (engelLieEquiv x).ofLp 0 * (engelLieEquiv ⁅x, y⁆).ofLp 1 -
        (engelLieEquiv ⁅x, y⁆).ofLp 0 * (engelLieEquiv x).ofLp 1,
      (engelLieEquiv x).ofLp 0 * (engelLieEquiv ⁅x, y⁆).ofLp 2 -
        (engelLieEquiv ⁅x, y⁆).ofLp 0 * (engelLieEquiv x).ofLp 2] :=
    EngelGroup.bracket_apply x ⁅x, y⁆
  have hb3 : engelLieEquiv ⁅y, ⁅x, y⁆⁆ = WithLp.toLp 2 ![0, 0,
      (engelLieEquiv y).ofLp 0 * (engelLieEquiv ⁅x, y⁆).ofLp 1 -
        (engelLieEquiv ⁅x, y⁆).ofLp 0 * (engelLieEquiv y).ofLp 1,
      (engelLieEquiv y).ofLp 0 * (engelLieEquiv ⁅x, y⁆).ofLp 2 -
        (engelLieEquiv ⁅x, y⁆).ofLp 0 * (engelLieEquiv y).ofLp 2] :=
    EngelGroup.bracket_apply y ⁅x, y⁆
  rw [hb2, hb3, hb1]
  fin_cases i <;> simp ; ring

/-- Inverse second-exponential-coordinate map
`(x₁, x₂, x₃, x₄) ↦ exp(x₄ X₄) exp(x₃ X₃) exp(x₂ X₂) exp(x₁ X₁)` into the BCH group of the Engel
Lie algebra. -/
def engelSecondExpInv (x : EngelGroup) :
    TauCeti.NilpotentBCHGroup (GroupLieAlgebra I4 EngelGroup) :=
  TauCeti.NilpotentBCHGroup.exp (x.d • engelX4) *
    TauCeti.NilpotentBCHGroup.exp (x.c • engelX3) *
    TauCeti.NilpotentBCHGroup.exp (x.b • engelX2) *
    TauCeti.NilpotentBCHGroup.exp (x.a • engelX1)

theorem engelSecondExpInv_def (x : EngelGroup) :
    engelSecondExpInv x =
      TauCeti.NilpotentBCHGroup.exp (x.d • engelX4) *
        TauCeti.NilpotentBCHGroup.exp (x.c • engelX3) *
        TauCeti.NilpotentBCHGroup.exp (x.b • engelX2) *
        TauCeti.NilpotentBCHGroup.exp (x.a • engelX1) := rfl

private theorem exp_X4_mul_exp_X3_mul_exp_X2 (b c d : ℝ) :
    TauCeti.NilpotentBCHGroup.exp (d • engelX4) *
      TauCeti.NilpotentBCHGroup.exp (c • engelX3) *
      TauCeti.NilpotentBCHGroup.exp (b • engelX2) =
    TauCeti.NilpotentBCHGroup.exp (b • engelX2 + c • engelX3 + d • engelX4) := by
  have h43 : ⁅d • engelX4, c • engelX3⁆ = 0 := by simp
  have h432 : ⁅d • engelX4 + c • engelX3, b • engelX2⁆ = 0 := by simp [add_lie]
  rw [TauCeti.NilpotentBCHGroup.exp_mul_exp, TauCeti.bchMul_of_commute h43,
    TauCeti.NilpotentBCHGroup.exp_mul_exp, TauCeti.bchMul_of_commute h432]
  congr 1; abel

private theorem engelLieEquiv_bch_12 (a t : ℝ) :
    engelLieEquiv (TauCeti.bchMul (a • engelX1) (t • engelX2)) =
      WithLp.toLp 2 ![a, t, t * a / 2, t * a ^ 2 / 12] := by
  rw [bchMul_engel_coords, engelLieEquiv_linearComb]
  ext i; fin_cases i <;> simp <;> ring

private theorem engelLieEquiv_comb234 (b c d : ℝ) :
    engelLieEquiv (b • engelX2 + c • engelX3 + d • engelX4) = WithLp.toLp 2 ![0, b, c, d] := by
  have h : b • engelX2 + c • engelX3 + d • engelX4 =
      (0 : ℝ) • engelX1 + b • engelX2 + c • engelX3 + d • engelX4 := by simp
  rw [h, engelLieEquiv_linearComb]

/-- Single-exponential BCH expansion of `engelSecondExpInv x * exp(t • engelX2)`. -/
theorem engelSecondExpInv_mul_exp_X2 (x : EngelGroup) (t : ℝ) :
    engelSecondExpInv x * TauCeti.NilpotentBCHGroup.exp (t • engelX2) =
      TauCeti.NilpotentBCHGroup.exp
        (x.a • engelX1 + (x.b + t) • engelX2 +
          (x.c + t * x.a / 2 - x.a * x.b / 2) • engelX3 +
          (x.d + t * x.a ^ 2 / 12 + x.a ^ 2 * x.b / 12 - x.a * x.c / 2) • engelX4) := by
  rw [engelSecondExpInv_def, exp_X4_mul_exp_X3_mul_exp_X2, mul_assoc,
    TauCeti.NilpotentBCHGroup.exp_mul_exp (x.a • engelX1) (t • engelX2),
    TauCeti.NilpotentBCHGroup.exp_mul_exp]
  congr 1
  have h12 : TauCeti.bchMul (x.a • engelX1) (t • engelX2) =
      x.a • engelX1 + t • engelX2 + (t * x.a / 2) • engelX3 +
        (t * x.a ^ 2 / 12) • engelX4 :=
    engelLie_ext fun i ↦ by rw [engelLieEquiv_bch_12, engelLieEquiv_linearComb]
  rw [h12, bchMul_engel_coords]
  refine engelLie_ext fun i ↦ ?_
  rw [engelLieEquiv_linearComb, engelLieEquiv_linearComb, engelLieEquiv_comb234]
  fin_cases i <;> simp <;> ring

/-- Single-exponential BCH expansion of second exponential coordinates `engelSecondExpInv x`. -/
theorem engelSecondExpInv_eq_exp (x : EngelGroup) :
    engelSecondExpInv x =
      TauCeti.NilpotentBCHGroup.exp
        (x.a • engelX1 + x.b • engelX2 +
          (x.c - x.a * x.b / 2) • engelX3 +
          (x.d + x.a ^ 2 * x.b / 12 - x.a * x.c / 2) • engelX4) := by
  have h := engelSecondExpInv_mul_exp_X2 x 0
  simpa using h

/-- Right-multiplication formula
`engelSecondExpInv x * exp(t • engelX1) = engelSecondExpInv ⟨x.a + t, x.b, x.c, x.d⟩`. -/
theorem engelSecondExpInv_mul_exp_X1 (x : EngelGroup) (t : ℝ) :
    engelSecondExpInv x * TauCeti.NilpotentBCHGroup.exp (t • engelX1) =
      engelSecondExpInv ⟨x.a + t, x.b, x.c, x.d⟩ := by
  rw [engelSecondExpInv_def, engelSecondExpInv_def, mul_assoc,
    TauCeti.NilpotentBCHGroup.exp_mul_exp (x.a • engelX1) (t • engelX1),
    TauCeti.bchMul_of_commute (by simp [smul_lie, lie_smul]), ← add_smul]

/-- Second-exponential-coordinate map `ψ : NilpotentBCHGroup(𝔤) → EngelGroup` inverse to
`engelSecondExpInv`. -/
def engelSecondExp (g : TauCeti.NilpotentBCHGroup (GroupLieAlgebra I4 EngelGroup)) : EngelGroup :=
  let u := (engelLieEquiv g.log).ofLp
  ⟨u 0, u 1, u 2 + u 0 * u 1 / 2, u 3 + u 0 * u 2 / 2 + (u 0) ^ 2 * u 1 / 6⟩

/-- Group isomorphism `EngelGroup ≃* NilpotentBCHGroup(𝔤)` induced by second exponential
coordinates `x ↦ exp(x₄ X₄) exp(x₃ X₃) exp(x₂ X₂) exp(x₁ X₁)`. -/
def engelSecondExpMulEquiv :
    EngelGroup ≃* TauCeti.NilpotentBCHGroup (GroupLieAlgebra I4 EngelGroup) where
  toFun := engelSecondExpInv
  invFun := engelSecondExp
  left_inv x := by
    rw [engelSecondExpInv_eq_exp]
    dsimp only [engelSecondExp, TauCeti.NilpotentBCHGroup.log_exp]
    rw [engelLieEquiv_linearComb]
    ext <;> simp; ring
  right_inv g := by
    apply TauCeti.NilpotentBCHGroup.ext
    rw [engelSecondExpInv_eq_exp, TauCeti.NilpotentBCHGroup.log_exp]
    dsimp only [engelSecondExp]
    refine engelLie_ext fun i ↦ ?_
    rw [engelLieEquiv_linearComb]
    fin_cases i <;> simp; ring
  map_mul' x y := by
    rw [engelSecondExpInv_eq_exp, engelSecondExpInv_eq_exp, engelSecondExpInv_eq_exp,
      TauCeti.NilpotentBCHGroup.exp_mul_exp]
    congr 1
    rw [bchMul_engel_coords]
    refine engelLie_ext fun i ↦ ?_
    rw [engelLieEquiv_linearComb, engelLieEquiv_linearComb, engelLieEquiv_linearComb,
      engelLieEquiv_linearComb]
    fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem engelSecondExpMulEquiv_apply (x : EngelGroup) :
    engelSecondExpMulEquiv x = engelSecondExpInv x := rfl

@[simp, grind =]
theorem engelSecondExpMulEquiv_symm_apply
    (g : TauCeti.NilpotentBCHGroup (GroupLieAlgebra I4 EngelGroup)) :
    engelSecondExpMulEquiv.symm g = engelSecondExp g := rfl

/-- Right-translation flow along `exp(t • engelX1)` in second exponential coordinates. -/
@[grind =]
theorem engelSecondExp_mul_exp_X1 (x : EngelGroup) (t : ℝ) :
    engelSecondExpMulEquiv.symm
        (engelSecondExpMulEquiv x * TauCeti.NilpotentBCHGroup.exp (t • engelX1)) =
      ⟨x.a + t, x.b, x.c, x.d⟩ := by
  rw [engelSecondExpMulEquiv_apply, engelSecondExpInv_mul_exp_X1,
    ← engelSecondExpMulEquiv_apply, MulEquiv.symm_apply_apply]

/-- Right-translation flow along `exp(t • engelX2)` in second exponential coordinates. -/
@[grind =]
theorem engelSecondExp_mul_exp_X2 (x : EngelGroup) (t : ℝ) :
    engelSecondExpMulEquiv.symm
        (engelSecondExpMulEquiv x * TauCeti.NilpotentBCHGroup.exp (t • engelX2)) =
      ⟨x.a, x.b + t, x.c + t * x.a, x.d + t * x.a ^ 2 / 2⟩ := by
  apply engelSecondExpMulEquiv.injective
  rw [MulEquiv.apply_symm_apply, engelSecondExpMulEquiv_apply, engelSecondExpMulEquiv_apply,
    engelSecondExpInv_mul_exp_X2, engelSecondExpInv_eq_exp]
  congr 1
  refine engelLie_ext fun i ↦ ?_
  rw [engelLieEquiv_linearComb, engelLieEquiv_linearComb]
  fin_cases i <;> simp <;> ring

/-- Second exponential coordinates of `exp(a • engelX1 + b • engelX2)`. -/
@[grind =]
theorem engelSecondExp_symm_exp_horizontal (a b : ℝ) :
    engelSecondExpMulEquiv.symm (TauCeti.NilpotentBCHGroup.exp (a • engelX1 + b • engelX2)) =
      ⟨a, b, (1 / 2 : ℝ) * a * b, (1 / 6 : ℝ) * a ^ 2 * b⟩ := by
  have heq : a • engelX1 + b • engelX2 =
      a • engelX1 + b • engelX2 + (0 : ℝ) • engelX3 + (0 : ℝ) • engelX4 := by simp
  rw [engelSecondExpMulEquiv_symm_apply, engelSecondExp, TauCeti.NilpotentBCHGroup.log_exp, heq,
    engelLieEquiv_linearComb]
  ext <;> simp <;> ring

/-- Global coordinate tuple `![g.a, g.b, g.c, g.d]` of an element `g : EngelGroup`. -/
def engelCoords (g : EngelGroup) : Fin 4 → ℝ := ![g.a, g.b, g.c, g.d]

theorem engelCoords_def (g : EngelGroup) : engelCoords g = ![g.a, g.b, g.c, g.d] := rfl

@[simp, grind =] theorem engelCoords_apply_zero (g : EngelGroup) : engelCoords g 0 = g.a := rfl
@[simp, grind =] theorem engelCoords_apply_one (g : EngelGroup) : engelCoords g 1 = g.b := rfl
@[simp, grind =] theorem engelCoords_apply_two (g : EngelGroup) : engelCoords g 2 = g.c := rfl
@[simp, grind =] theorem engelCoords_apply_three (g : EngelGroup) : engelCoords g 3 = g.d := rfl
@[simp, grind =] theorem engelCoords_one : engelCoords (1 : EngelGroup) = 0 := by
  ext i; fin_cases i <;> rfl

/-- Differentiating `t ↦ ψ(ψ⁻¹(x) exp(t X₁))` at `t = 0` yields `![1, 0, 0, 0]`, matching
`mulInvariantVectorField engelX1 x`. -/
theorem hasDerivAt_engelSecondExp_mul_exp_X1 (x : EngelGroup) :
    HasDerivAt (fun t : ℝ ↦ engelCoords (engelSecondExpMulEquiv.symm
        (engelSecondExpMulEquiv x * TauCeti.NilpotentBCHGroup.exp (t • engelX1))))
      ![1, 0, 0, 0] 0 := by
  simp only [engelSecondExp_mul_exp_X1]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using (hasDerivAt_id (0 : ℝ)).const_add x.a
  · exact hasDerivAt_const 0 x.b
  · exact hasDerivAt_const 0 x.c
  · exact hasDerivAt_const 0 x.d

/-- Differentiating `t ↦ ψ(ψ⁻¹(x) exp(t X₂))` at `t = 0` yields
`![0, 1, x.a, (1 / 2) * x.a ^ 2]`, matching `mulInvariantVectorField engelX2 x`. -/
theorem hasDerivAt_engelSecondExp_mul_exp_X2 (x : EngelGroup) :
    HasDerivAt (fun t : ℝ ↦ engelCoords (engelSecondExpMulEquiv.symm
        (engelSecondExpMulEquiv x * TauCeti.NilpotentBCHGroup.exp (t • engelX2))))
      ![0, 1, x.a, (1 / 2 : ℝ) * x.a ^ 2] 0 := by
  simp only [engelSecondExp_mul_exp_X2]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const 0 x.a
  · simpa using (hasDerivAt_id (0 : ℝ)).const_add x.b
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x.a).const_add x.c
  · have h : HasDerivAt (fun t : ℝ ↦ x.d + t * x.a ^ 2 / 2) (1 * x.a ^ 2 / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (x.a ^ 2)).div_const 2).const_add x.d
    simpa [div_eq_mul_inv, mul_comm] using h

/-! ### 3. Horizontal Curves in the Engel Group -/

/-- Coordinate projection `F ↦ (fun t ↦ F t i)` preserves absolute continuity on `[a, b]`. -/
theorem ac_apply_of_ac {m : ℕ} {F : ℝ → (Fin m → ℝ)} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (i : Fin m) :
    AbsolutelyContinuousOnInterval (fun t ↦ F t i) a b := by
  have hlip : LipschitzWith 1 (fun u : Fin m → ℝ ↦ u i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using norm_le_pi_norm (u - v) i
  exact hlip.comp_absolutelyContinuousOnInterval hF

/-- A tuple-valued path `F : ℝ → (Fin m → ℝ)` is absolutely continuous on `[a, b]` iff every
coordinate is absolutely continuous on `[a, b]`. -/
theorem ac_pi_iff {m : ℕ} {F : ℝ → (Fin m → ℝ)} {a b : ℝ} :
    AbsolutelyContinuousOnInterval F a b ↔
      ∀ i : Fin m, AbsolutelyContinuousOnInterval (fun t ↦ F t i) a b := by
  refine ⟨ac_apply_of_ac, fun h ↦ ?_⟩
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, zero_lt_one, fun ⟨n, I⟩ _ _ ↦ by
      have h0 : ∀ j, dist (F (I j).1) (F (I j).2) = 0 := fun j ↦ by
        rw [Subsingleton.elim (F (I j).1) (F (I j).2), dist_self]
      simpa [h0] using hε⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    choose δ hδpos hδ using fun i : Fin m ↦
      ((absolutelyContinuousOnInterval_iff (f := fun t ↦ F t i) (a := a) (b := b)).mp (h i))
        (ε / m) (div_pos hε hm_pos)
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδpos i
    refine ⟨δ₀, hδ₀_pos, fun E hdisj hsum ↦ ?_⟩
    have hbound : ∀ i : Fin m, ∑ j ∈ Finset.range E.1, dist (F (E.2 j).1 i) (F (E.2 j).2 i) <
        ε / m := fun i ↦
      hδ i E hdisj (hsum.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))
    have hle_sum : ∀ j : ℕ, dist (F (E.2 j).1) (F (E.2 j).2) ≤
        ∑ i : Fin m, dist (F (E.2 j).1 i) (F (E.2 j).2 i) := fun j ↦
      (dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).mpr fun i ↦
        Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
    calc ∑ j ∈ Finset.range E.1, dist (F (E.2 j).1) (F (E.2 j).2)
      _ ≤ ∑ j ∈ Finset.range E.1, ∑ i : Fin m, dist (F (E.2 j).1 i) (F (E.2 j).2 i) :=
          Finset.sum_le_sum fun j _ ↦ hle_sum j
      _ = ∑ i : Fin m, ∑ j ∈ Finset.range E.1, dist (F (E.2 j).1 i) (F (E.2 j).2 i) :=
          Finset.sum_comm
      _ < ∑ _i : Fin m, (ε / m) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hbound i
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ ε hm_pos.ne'

private theorem ae_deriv_pi_of_ac {m : ℕ} {F : ℝ → (Fin m → ℝ)} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), deriv F t = fun i ↦ deriv (fun s ↦ F s i) t := by
  have hall : ∀ᵐ t ∂volume, ∀ i : Fin m, t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ F s i) t :=
    eventually_all.mpr fun i ↦ (ac_apply_of_ac hF i).ae_differentiableAt
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hall] with t ht hmem
  have huIcc : t ∈ uIcc a b := Icc_subset_uIcc hmem
  exact (hasDerivAt_pi.mpr fun i ↦ (ht i huIcc).hasDerivAt).deriv

/-- An absolutely continuous curve `γ : ℝ → EngelGroup` on `[a, b]` (`a ≤ b`) is **horizontal** if
its coordinate derivative lies a.e. in the horizontal frame `u₁(t) X₁(γ(t)) + u₂(t) X₂(γ(t))` with
integrable horizontal controls `u₁, u₂` on `[a, b]`. -/
def IsEngelHorizontalCurve (γ : ℝ → EngelGroup) (a b : ℝ) : Prop :=
  a ≤ b ∧
  AbsolutelyContinuousOnInterval (engelCoords ∘ γ) a b ∧
  ∃ u₁ u₂ : ℝ → ℝ,
    IntegrableOn u₁ (Set.Icc a b) volume ∧
    IntegrableOn u₂ (Set.Icc a b) volume ∧
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      deriv (engelCoords ∘ γ) t =
        ![u₁ t, u₂ t, (γ t).a * u₂ t, (1 / 2 : ℝ) * (γ t).a ^ 2 * u₂ t]

theorem isEngelHorizontalCurve_def (γ : ℝ → EngelGroup) (a b : ℝ) :
    IsEngelHorizontalCurve γ a b =
      (a ≤ b ∧
        AbsolutelyContinuousOnInterval (engelCoords ∘ γ) a b ∧
        ∃ u₁ u₂ : ℝ → ℝ,
          IntegrableOn u₁ (Set.Icc a b) volume ∧
          IntegrableOn u₂ (Set.Icc a b) volume ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
            deriv (engelCoords ∘ γ) t =
              ![u₁ t, u₂ t, (γ t).a * u₂ t, (1 / 2 : ℝ) * (γ t).a ^ 2 * u₂ t]) := rfl

/-- **Horizontal lift differential characterization** in second exponential coordinates: an
absolutely continuous curve `γ` on `[a, b]` (`a ≤ b`) is horizontal in `EngelGroup` if and only if
almost everywhere on `[a, b]`,
`γ₃'(t) = γ₁(t) γ₂'(t)` and `γ₄'(t) = (1 / 2) γ₁(t)² γ₂'(t)`. -/
theorem isEngelHorizontalCurve_iff {γ : ℝ → EngelGroup} {a b : ℝ} (hab : a ≤ b) :
    IsEngelHorizontalCurve γ a b ↔
      AbsolutelyContinuousOnInterval (engelCoords ∘ γ) a b ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        deriv (fun s ↦ (γ s).c) t = (γ t).a * deriv (fun s ↦ (γ s).b) t ∧
        deriv (fun s ↦ (γ s).d) t = (1 / 2 : ℝ) * (γ t).a ^ 2 * deriv (fun s ↦ (γ s).b) t := by
  constructor
  · rintro ⟨_, hAC, u₁, u₂, _, _, hae⟩
    refine ⟨hAC, ?_⟩
    filter_upwards [hae, ae_deriv_pi_of_ac hAC] with t ht hpi
    have hfun := hpi.symm.trans ht
    have hb' : deriv (fun s ↦ (γ s).b) t = u₂ t := congrFun hfun 1
    have hc' : deriv (fun s ↦ (γ s).c) t = (γ t).a * u₂ t := congrFun hfun 2
    have hd' : deriv (fun s ↦ (γ s).d) t = (1 / 2 : ℝ) * (γ t).a ^ 2 * u₂ t := congrFun hfun 3
    rw [hb', hc', hd']
    exact ⟨rfl, rfl⟩
  · rintro ⟨hAC, hae⟩
    refine ⟨hab, hAC, deriv (fun s ↦ (γ s).a), deriv (fun s ↦ (γ s).b), ?_, ?_, ?_⟩
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        (ac_apply_of_ac hAC 0).intervalIntegrable_deriv
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        (ac_apply_of_ac hAC 1).intervalIntegrable_deriv
    · filter_upwards [hae, ae_deriv_pi_of_ac hAC] with t ⟨hc, hd⟩ hpi
      rw [hpi]
      ext i; fin_cases i
      · rfl
      · rfl
      · exact hc
      · exact hd

end Papers.arxiv_2505_14678
