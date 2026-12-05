module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Analytic Disc Spaces, Almost Multiplicative Operators, and Algebraic Consistency

This module develops the shared operator-theoretic framework on normed and Banach spaces of
analytic functions on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ used across
the formalization of Behera, Liu, and Muthukumar (`arXiv:2512.05798v1`):

1. **Analytic self-maps of $\mathbb{D}$**: `IsAnalyticSelfMap` (`id`, `const`, `comp`, `linear`).
2. **Normed spaces of analytic functions on $\mathbb{D}$**: the `Prop` mixin `IsAnalyticDiskSpace`
   requiring holomorphicity on `Metric.ball (0 : ℂ) 1`, extensionality on `Metric.ball (0 : ℂ) 1`,
   and pointwise vector-space operations on `Metric.ball (0 : ℂ) 1`, together with derived
   pointwise zero/negation/subtraction/sum rules and instances for `Complex.DiskHardySpace p`,
   `Complex.DiskBlochSpace`, and `Complex.DiskWeightedBergmanSpace p α`.
3. **Almost multiplicative operators and composition operators**: `IsAlmostMultiplicative`,
   `IsAlmostMultiplicativeFunctional`, `IsCompositionOp`, automatic almost multiplicativity of
   composition operators (`IsCompositionOp.isAlmostMultiplicative`), composition with point
   evaluations (`IsAlmostMultiplicative.comp_eval`), invariance of the constant function $1$
   (`map_const_one_eq`, `apply_eq_one_of_isAlmostMultiplicative`), and action on polynomials
   (`apply_eval_polynomial_of_isAlmostMultiplicative`).
4. **General polynomial-density criterion**: continuous point-evaluation functionals `diskEvalCLM`
   and the equivalence `isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials`
   characterizing almost multiplicative operators on Banach spaces of analytic functions in which
   polynomials are dense and point evaluations are continuous.
5. **Algebraic consistency and closed-graph multipliers**: `IsAlgebraicallyConsistent`, the bridge
   from composition-operator rigidity to algebraic consistency
   (`isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp`), and boundedness of
   pointwise multiplication operators via the closed graph theorem (`mulLinearMap`, `mulOpCLM`).

## Main declarations

* `Papers.arxiv_2512_05798.IsAnalyticSelfMap`
* `Papers.arxiv_2512_05798.IsAnalyticDiskSpace`
* `Papers.arxiv_2512_05798.IsAlmostMultiplicative`
* `Papers.arxiv_2512_05798.IsAlmostMultiplicativeFunctional`
* `Papers.arxiv_2512_05798.IsCompositionOp`
* `Papers.arxiv_2512_05798.map_const_one_eq`,
  `Papers.arxiv_2512_05798.apply_eq_one_of_isAlmostMultiplicative`,
  `Papers.arxiv_2512_05798.apply_eval_polynomial_of_isAlmostMultiplicative`
* `Papers.arxiv_2512_05798.diskEvalCLM`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials`
* `Papers.arxiv_2512_05798.IsAlgebraicallyConsistent`,
  `isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp`
* `Papers.arxiv_2512_05798.mulLinearMap`, `Papers.arxiv_2512_05798.mulOpCLM`

## Source correspondence

In `Multiplicative_operators_5-12-2025.tex`:
* Section 1 (`\label{Introprelim}`, lines 176–193): `IsAnalyticSelfMap`, `IsAnalyticDiskSpace`,
  `IsAlmostMultiplicative`, `IsAlmostMultiplicativeFunctional`, `IsCompositionOp`,
  `IsCompositionOp.isAlmostMultiplicative`, `IsAlmostMultiplicative.comp_eval`.
* `\label{remT1eq1}` (lines 226–231): `map_const_one_eq`,
  `apply_eq_one_of_isAlmostMultiplicative`, `apply_eval_polynomial_of_isAlmostMultiplicative`.
* `\label{almultgenfnsp}` (lines 420–440): `diskEvalCLM`,
  `isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials`.
* `\label{algconsdefn}` (lines 777–782): `IsAlgebraicallyConsistent`.
* `\label{fnspalgcon}` (lines 784–791):
  `isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp`.
* Section 6 multiplier boundedness (lines 793–800): `mulLinearMap`, `mulOpCLM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05798

open Filter Metric Set Topology

/-! ### Section 1: Analytic Self-Maps of the Open Unit Disc -/

section AnalyticSelfMap

/-- A map `φ : ℂ → ℂ` is an analytic self-map of the open unit disc `Metric.ball (0 : ℂ) 1` if it
is complex-differentiable on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into itself.
-/
def IsAnalyticSelfMap (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsAnalyticSelfMap`. -/
theorem isAnalyticSelfMap_def (φ : ℂ → ℂ) :
    IsAnalyticSelfMap φ =
      (DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :=
  rfl

@[simp, grind =]
theorem isAnalyticSelfMap_iff {φ : ℂ → ℂ} :
    IsAnalyticSelfMap φ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

namespace IsAnalyticSelfMap

/-- Holomorphicity of an analytic self-map on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
  hφ.1

/-- Self-mapping property of an analytic self-map on `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hφ.2

/-- Membership `φ z ∈ Metric.ball (0 : ℂ) 1` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem apply_mem {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    φ z ∈ ball (0 : ℂ) 1 :=
  hφ.2 hz

/-- Continuity of an analytic self-map on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    ContinuousOn φ (ball (0 : ℂ) 1) :=
  hφ.1.continuousOn

/-- Analyticity of an analytic self-map at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ φ z :=
  hφ.1.analyticAt (isOpen_ball.mem_nhds hz)

/-- The identity map on `ℂ` is an analytic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem id : IsAnalyticSelfMap (fun z : ℂ ↦ z) :=
  ⟨differentiableOn_id, mapsTo_id _⟩

/-- For `w ∈ Metric.ball (0 : ℂ) 1`, the constant function `fun _ ↦ w` is an analytic self-map of
`Metric.ball (0 : ℂ) 1`. -/
theorem const {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : IsAnalyticSelfMap (fun _ : ℂ ↦ w) :=
  ⟨differentiableOn_const w, fun _ _ ↦ hw⟩

/-- Analytic self-maps of `Metric.ball (0 : ℂ) 1` are closed under composition. -/
theorem comp {ψ φ : ℂ → ℂ} (hψ : IsAnalyticSelfMap ψ) (hφ : IsAnalyticSelfMap φ) :
    IsAnalyticSelfMap (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1 hφ.2, hψ.2.comp hφ.2⟩

/-- For any scalar `a : ℂ` with `‖a‖ ≤ 1`, the linear map `fun z ↦ a * z` is an analytic self-map
of `Metric.ball (0 : ℂ) 1`. -/
theorem linear {a : ℂ} (ha : ‖a‖ ≤ 1) : IsAnalyticSelfMap (fun z : ℂ ↦ a * z) := by
  refine ⟨(differentiable_const a |>.mul differentiable_id).differentiableOn, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ha) (mem_ball_zero_iff.mp hz)

end IsAnalyticSelfMap

end AnalyticSelfMap

/-! ### Section 2: Normed Spaces of Analytic Functions on the Unit Disc -/

section AnalyticDiskSpace

/-- Typeclass characterizing a normed `ℂ`-vector space `X` of analytic functions on the open unit
disc `Metric.ball (0 : ℂ) 1` whose elements are uniquely determined by their values on
`Metric.ball (0 : ℂ) 1` and whose addition and scalar multiplication act pointwise on
`Metric.ball (0 : ℂ) 1`. -/
class IsAnalyticDiskSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FunLike X ℂ ℂ] : Prop where
  /-- Every element of `X` is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1)
  /-- Elements of `X` are uniquely determined by their values on `Metric.ball (0 : ℂ) 1`. -/
  ext_ball : ∀ {f g : X}, (∀ z ∈ ball (0 : ℂ) 1, f z = g z) → f = g
  /-- Addition in `X` evaluates pointwise on `Metric.ball (0 : ℂ) 1`. -/
  add_apply_of_mem : ∀ (f g : X) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → (f + g) z = f z + g z
  /-- Scalar multiplication in `X` evaluates pointwise on `Metric.ball (0 : ℂ) 1`. -/
  smul_apply_of_mem : ∀ (c : ℂ) (f : X) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → (c • f) z = c * f z

namespace IsAnalyticDiskSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
  [IsAnalyticDiskSpace X]

/-- Pointwise evaluation of `(0 : X)` on `Metric.ball (0 : ℂ) 1`. -/
theorem zero_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (0 : X) z = 0 := by
  have h := smul_apply_of_mem (0 : ℂ) (0 : X) hz
  simpa using h

/-- Pointwise evaluation of `(-f : X)` on `Metric.ball (0 : ℂ) 1`. -/
theorem neg_apply_of_mem (f : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (-f) z = -f z := by
  have h := smul_apply_of_mem (-1 : ℂ) f hz
  simpa using h

/-- Pointwise evaluation of `(f - g : X)` on `Metric.ball (0 : ℂ) 1`. -/
theorem sub_apply_of_mem (f g : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply_of_mem f (-g) hz, neg_apply_of_mem g hz, sub_eq_add_neg]

/-- Pointwise evaluation of a finite sum `∑ i ∈ s, F i` on `Metric.ball (0 : ℂ) 1`. -/
theorem sum_apply_of_mem {ι : Type*} (s : Finset ι) (F : ι → X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply_of_mem hz]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply_of_mem _ _ hz, ih, Finset.sum_insert ha]

/-- Analyticity of `f : X` at any point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt_of_mem (f : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ f z :=
  (differentiableOn f).analyticAt (isOpen_ball.mem_nhds hz)

/-- Continuity of `f : X` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : X) : ContinuousOn f (ball (0 : ℂ) 1) :=
  (differentiableOn f).continuousOn

end IsAnalyticDiskSpace

/-- The Hardy space `Complex.DiskHardySpace p` ($1 \le p < \infty$) is a normed space of analytic
functions on the open unit disc. -/
instance instIsAnalyticDiskSpaceDiskHardySpace (p : ℝ) [Fact (1 ≤ p)] :
    IsAnalyticDiskSpace (Complex.DiskHardySpace p) where
  differentiableOn := Complex.DiskHardySpace.differentiableOn
  ext_ball := Complex.DiskHardySpace.ext
  add_apply_of_mem f g _ _ := Complex.DiskHardySpace.add_apply f g _
  smul_apply_of_mem c f _ _ := Complex.DiskHardySpace.smul_apply c f _

/-- The Bloch space `Complex.DiskBlochSpace` is a normed space of analytic functions on the open
unit disc. -/
instance instIsAnalyticDiskSpaceDiskBlochSpace :
    IsAnalyticDiskSpace Complex.DiskBlochSpace where
  differentiableOn := Complex.DiskBlochSpace.differentiableOn
  ext_ball := Complex.DiskBlochSpace.ext_on_ball
  add_apply_of_mem f g _ _ := Complex.DiskBlochSpace.add_apply f g _
  smul_apply_of_mem c f _ _ := Complex.DiskBlochSpace.smul_apply c f _

/-- The weighted Bergman space `Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$)
is a normed space of analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpaceDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] :
    IsAnalyticDiskSpace (Complex.DiskWeightedBergmanSpace p α) where
  differentiableOn := Complex.DiskWeightedBergmanSpace.differentiableOn
  ext_ball := Complex.DiskWeightedBergmanSpace.ext
  add_apply_of_mem f g _ _ := Complex.DiskWeightedBergmanSpace.add_apply f g _
  smul_apply_of_mem c f _ _ := Complex.DiskWeightedBergmanSpace.smul_apply c f _

end AnalyticDiskSpace

/-! ### Section 3: Almost Multiplicative Operators and Composition Operators -/

section AlmostMultiplicative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]

/-- A continuous linear operator `T : X →L[ℂ] X` on a normed space of functions on the open unit
disc is almost multiplicative if `T(fg) = T(f) T(g)` pointwise on `Metric.ball (0 : ℂ) 1` whenever
`f, g, fg ∈ X` satisfy `fg z = f z * g z` on `Metric.ball (0 : ℂ) 1`. -/
def IsAlmostMultiplicative (T : X →L[ℂ] X) : Prop :=
  ∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) →
    ∀ z ∈ ball (0 : ℂ) 1, T fg z = T f z * T g z

/-- Definitional unfolding of `IsAlmostMultiplicative`. -/
theorem isAlmostMultiplicative_def (T : X →L[ℂ] X) :
    IsAlmostMultiplicative T =
      (∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) →
        ∀ z ∈ ball (0 : ℂ) 1, T fg z = T f z * T g z) :=
  rfl

@[simp, grind =]
theorem isAlmostMultiplicative_iff {T : X →L[ℂ] X} :
    IsAlmostMultiplicative T ↔
      ∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) →
        ∀ z ∈ ball (0 : ℂ) 1, T fg z = T f z * T g z :=
  Iff.rfl

/-- A continuous linear functional `k : X →L[ℂ] ℂ` on a normed space of functions on the open unit
disc is almost multiplicative if `k(fg) = k(f) k(g)` whenever `f, g, fg ∈ X` satisfy
`fg z = f z * g z` on `Metric.ball (0 : ℂ) 1`. -/
def IsAlmostMultiplicativeFunctional (k : X →L[ℂ] ℂ) : Prop :=
  ∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) → k fg = k f * k g

/-- Definitional unfolding of `IsAlmostMultiplicativeFunctional`. -/
theorem isAlmostMultiplicativeFunctional_def (k : X →L[ℂ] ℂ) :
    IsAlmostMultiplicativeFunctional k =
      (∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) → k fg = k f * k g) :=
  rfl

@[simp, grind =]
theorem isAlmostMultiplicativeFunctional_iff {k : X →L[ℂ] ℂ} :
    IsAlmostMultiplicativeFunctional k ↔
      ∀ f g fg : X, (∀ z ∈ ball (0 : ℂ) 1, fg z = f z * g z) → k fg = k f * k g :=
  Iff.rfl

/-- A continuous linear operator `T : X →L[ℂ] X` is a composition operator if there exists an
analytic self-map `φ` of `Metric.ball (0 : ℂ) 1` such that `T f z = f (φ z)` for all `f : X` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsCompositionOp (T : X →L[ℂ] X) : Prop :=
  ∃ φ : ℂ → ℂ, IsAnalyticSelfMap φ ∧ ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)

/-- Definitional unfolding of `IsCompositionOp`. -/
theorem isCompositionOp_def (T : X →L[ℂ] X) :
    IsCompositionOp T =
      (∃ φ : ℂ → ℂ, IsAnalyticSelfMap φ ∧ ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)) :=
  rfl

@[simp, grind =]
theorem isCompositionOp_iff {T : X →L[ℂ] X} :
    IsCompositionOp T ↔
      ∃ φ : ℂ → ℂ, IsAnalyticSelfMap φ ∧ ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z) :=
  Iff.rfl

/-- Every composition operator on `X` is almost multiplicative. -/
theorem IsCompositionOp.isAlmostMultiplicative {T : X →L[ℂ] X} (hT : IsCompositionOp T) :
    IsAlmostMultiplicative T := by
  rcases hT with ⟨φ, hφ, hTφ⟩
  intro f g fg hfg z hz
  rw [hTφ fg z hz, hfg (φ z) (hφ.apply_mem hz), hTφ f z hz, hTφ g z hz]

/-- Composing an almost multiplicative operator `T : X →L[ℂ] X` with a bounded point-evaluation
functional at `x ∈ Metric.ball (0 : ℂ) 1` yields an almost multiplicative functional. -/
theorem IsAlmostMultiplicative.comp_eval {T : X →L[ℂ] X} (hT : IsAlmostMultiplicative T)
    {K : X →L[ℂ] ℂ} {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hK : ∀ f : X, K f = f x) :
    IsAlmostMultiplicativeFunctional (K.comp T) := by
  intro f g fg hfg
  simp only [ContinuousLinearMap.comp_apply, hK]
  exact hT f g fg hfg x hx

end AlmostMultiplicative

/-! ### Section 4: Action of Almost Multiplicative Operators on Constants and Polynomials -/

section ConstantsAndPolynomials

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
  [IsAnalyticDiskSpace X]

/-- If `T : X →L[ℂ] X` is a nonzero almost multiplicative operator on a normed space of analytic
functions on `Metric.ball (0 : ℂ) 1` containing the constant function `one` (`one z = 1` on
`Metric.ball (0 : ℂ) 1`), then `T one z = 1` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem apply_eq_one_of_isAlmostMultiplicative {T : X →L[ℂ] X} (hT0 : T ≠ 0)
    (hTm : IsAlmostMultiplicative T) {one : X} (hone : ∀ z ∈ ball (0 : ℂ) 1, one z = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : T one z = 1 := by
  have hidem : ∀ w ∈ ball (0 : ℂ) 1, T one w * (1 - T one w) = 0 := fun w hw ↦ by
    have hsq : T one w = T one w * T one w :=
      hTm one one one (fun u hu ↦ by simp [hone u hu]) w hw
    linear_combination hsq
  have hmem : (T one) '' ball (0 : ℂ) 1 ⊆ ({0} : Set ℂ) ∪ {1} := by
    rintro _ ⟨w, hw, rfl⟩
    rcases mul_eq_zero.mp (hidem w hw) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  have hpre : IsPreconnected ((T one) '' ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image (T one) (IsAnalyticDiskSpace.continuousOn (T one))
  have hdichot : (T one) '' ball (0 : ℂ) 1 ⊆ {0} ∨ (T one) '' ball (0 : ℂ) 1 ⊆ {1} :=
    isPreconnected_iff_subset_of_disjoint_closed.mp hpre {0} {1} isClosed_singleton
      isClosed_singleton hmem (by ext x; simp)
  rcases hdichot with h0 | h1
  · exfalso
    apply hT0
    ext f
    refine IsAnalyticDiskSpace.ext_ball fun w hw ↦ ?_
    have hfw : T f w = T f w * T one w :=
      hTm f one f (fun u hu ↦ by simp [hone u hu]) w hw
    have hw0 : T one w = 0 := h0 ⟨w, hw, rfl⟩
    rw [hw0, mul_zero] at hfw
    simpa [IsAnalyticDiskSpace.zero_apply_of_mem hw] using hfw
  · exact h1 ⟨z, hz, rfl⟩

/-- If `T : X →L[ℂ] X` is a nonzero almost multiplicative operator and `one : X` equals `1` on
`Metric.ball (0 : ℂ) 1`, then `T one = one`. -/
theorem map_const_one_eq {T : X →L[ℂ] X} (hT0 : T ≠ 0) (hTm : IsAlmostMultiplicative T)
    {one : X} (hone : ∀ z ∈ ball (0 : ℂ) 1, one z = 1) : T one = one :=
  IsAnalyticDiskSpace.ext_ball fun z hz ↦
    (apply_eq_one_of_isAlmostMultiplicative hT0 hTm hone hz).trans (hone z hz).symm

private lemma apply_monomial_of_isAlmostMultiplicative {T : X →L[ℂ] X} (hT0 : T ≠ 0)
    (hTm : IsAlmostMultiplicative T)
    (hpoly : ∀ P : Polynomial ℂ, ∃ f : X, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    {coord : X} (hcoord : ∀ z ∈ ball (0 : ℂ) 1, coord z = z) :
    ∀ (n : ℕ) (fn : X), (∀ z ∈ ball (0 : ℂ) 1, fn z = z ^ n) →
      ∀ z ∈ ball (0 : ℂ) 1, T fn z = (T coord z) ^ n
  | 0, f0, hf0, z, hz => by
    have hone : ∀ w ∈ ball (0 : ℂ) 1, f0 w = 1 := fun w hw ↦ by simpa using hf0 w hw
    simpa using apply_eq_one_of_isAlmostMultiplicative hT0 hTm hone hz
  | n + 1, fn1, hfn1, z, hz => by
    obtain ⟨fn, hfn⟩ := hpoly (Polynomial.X ^ n)
    have hfn' : ∀ w ∈ ball (0 : ℂ) 1, fn w = w ^ n := fun w hw ↦ by simpa using hfn w hw
    have hprod : ∀ w ∈ ball (0 : ℂ) 1, fn1 w = fn w * coord w := fun w hw ↦ by
      rw [hfn1 w hw, hfn' w hw, hcoord w hw, pow_succ]
    rw [hTm fn coord fn1 hprod z hz,
      apply_monomial_of_isAlmostMultiplicative hT0 hTm hpoly hcoord n fn hfn' z hz, pow_succ]

/-- If `T : X →L[ℂ] X` is a nonzero almost multiplicative operator, every polynomial is represented
in `X`, and `coord : X` represents the coordinate function `z` on `Metric.ball (0 : ℂ) 1`, then
`T f_P z = P.eval (T coord z)` on `Metric.ball (0 : ℂ) 1` for every `f_P : X` representing `P`. -/
theorem apply_eval_polynomial_of_isAlmostMultiplicative {T : X →L[ℂ] X} (hT0 : T ≠ 0)
    (hTm : IsAlmostMultiplicative T)
    (hpoly : ∀ P : Polynomial ℂ, ∃ f : X, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    {coord : X} (hcoord : ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    (P : Polynomial ℂ) {f_P : X} (hf_P : ∀ z ∈ ball (0 : ℂ) 1, f_P z = P.eval z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    T f_P z = P.eval (T coord z) := by
  induction P using Polynomial.induction_on' generalizing f_P with
  | add p q ihp ihq =>
    obtain ⟨fp, hfp⟩ := hpoly p
    obtain ⟨fq, hfq⟩ := hpoly q
    have heq : f_P = fp + fq := IsAnalyticDiskSpace.ext_ball fun w hw ↦ by
      rw [hf_P w hw, Polynomial.eval_add, IsAnalyticDiskSpace.add_apply_of_mem fp fq hw,
        hfp w hw, hfq w hw]
    rw [heq, map_add, IsAnalyticDiskSpace.add_apply_of_mem _ _ hz, ihp hfp, ihq hfq,
      Polynomial.eval_add]
  | monomial n a =>
    obtain ⟨fn, hfn⟩ := hpoly (Polynomial.X ^ n)
    have hfn' : ∀ w ∈ ball (0 : ℂ) 1, fn w = w ^ n := fun w hw ↦ by simpa using hfn w hw
    have heq : f_P = a • fn := IsAnalyticDiskSpace.ext_ball fun w hw ↦ by
      rw [hf_P w hw, Polynomial.eval_monomial, IsAnalyticDiskSpace.smul_apply_of_mem a fn hw,
        hfn' w hw]
    rw [heq, map_smul, IsAnalyticDiskSpace.smul_apply_of_mem _ _ hz,
      apply_monomial_of_isAlmostMultiplicative hT0 hTm hpoly hcoord n fn hfn' z hz,
      Polynomial.eval_monomial]

end ConstantsAndPolynomials

/-! ### Section 5: Point Evaluation and Polynomial-Density Criterion -/

section DensePolynomials

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ]
  [IsAnalyticDiskSpace X]

/-- The linear point-evaluation map `f ↦ f a` at `a ∈ Metric.ball (0 : ℂ) 1` on an analytic disc
space `X`. -/
def diskEvalLinearMap (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : X →ₗ[ℂ] ℂ where
  toFun f := f a
  map_add' f g := IsAnalyticDiskSpace.add_apply_of_mem f g ha
  map_smul' c f := by simpa using IsAnalyticDiskSpace.smul_apply_of_mem c f ha

@[simp, grind =]
theorem diskEvalLinearMap_apply (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (f : X) :
    diskEvalLinearMap a ha f = f a :=
  rfl

/-- Continuous linear point-evaluation functional `f ↦ f a` at `a ∈ Metric.ball (0 : ℂ) 1`, built
from continuity of point evaluations on `X`. -/
def diskEvalCLM
    (heval : ∀ a ∈ ball (0 : ℂ) 1, Continuous (fun f : X ↦ f a))
    (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : X →L[ℂ] ℂ where
  toLinearMap := diskEvalLinearMap a ha
  cont := heval a ha

@[simp, grind =]
theorem diskEvalCLM_apply
    (heval : ∀ a ∈ ball (0 : ℂ) 1, Continuous (fun f : X ↦ f a))
    (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (f : X) :
    diskEvalCLM heval a ha f = f a :=
  rfl

/-- On a normed space `X` of analytic functions on `Metric.ball (0 : ℂ) 1` in which polynomials
belong to and are dense in `X`, `T coord` maps `Metric.ball (0 : ℂ) 1` into itself, and point
evaluations on `Metric.ball (0 : ℂ) 1` are continuous, a nonzero continuous linear operator
`T : X →L[ℂ] X` is almost multiplicative if and only if it is a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials
    {T : X →L[ℂ] X} (hT : T ≠ 0)
    (hpoly_mem : ∀ P : Polynomial ℂ, ∃ f : X, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    (hpoly_dense : Dense {f : X | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z})
    (hTz : ∀ coord : X, (∀ z ∈ ball (0 : ℂ) 1, coord z = z) →
      MapsTo (T coord) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (heval : ∀ a ∈ ball (0 : ℂ) 1, Continuous (fun f : X ↦ f a)) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  obtain ⟨coord, hcoord⟩ := hpoly_mem Polynomial.X
  have hcoord' : ∀ z ∈ ball (0 : ℂ) 1, coord z = z := fun z hz ↦ by simpa using hcoord z hz
  have hφ_self : IsAnalyticSelfMap (T coord) :=
    ⟨IsAnalyticDiskSpace.differentiableOn (T coord), hTz coord hcoord'⟩
  refine ⟨T coord, hφ_self, fun f z hz ↦ ?_⟩
  have hclosed : IsClosed {g : X | T g z = g (T coord z)} :=
    isClosed_eq ((heval z hz).comp T.continuous) (heval (T coord z) (hφ_self.apply_mem hz))
  have hsub : {g : X | ∃ P : Polynomial ℂ, ∀ w ∈ ball (0 : ℂ) 1, g w = P.eval w} ⊆
      {g : X | T g z = g (T coord z)} := by
    rintro g ⟨P, hgP⟩
    change T g z = g (T coord z)
    rw [apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord' P hgP hz,
      hgP (T coord z) (hφ_self.apply_mem hz)]
  exact closure_minimal hsub hclosed (hpoly_dense f)

end DensePolynomials

/-! ### Section 6: Algebraic Consistency and Closed-Graph Multiplier Operators -/

section AlgebraicConsistencyAndMultipliers

/-- A normed space `A` of functions on `Metric.ball (0 : ℂ) 1` is algebraically consistent if every
point evaluation on `Metric.ball (0 : ℂ) 1` is continuous and every nonzero almost multiplicative
continuous linear functional on `A` is given by evaluation at some point of
`Metric.ball (0 : ℂ) 1`. -/
def IsAlgebraicallyConsistent (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] : Prop :=
  (∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) ∧
    ∀ k : A →L[ℂ] ℂ, k ≠ 0 → IsAlmostMultiplicativeFunctional k →
      ∃ w ∈ ball (0 : ℂ) 1, ∀ f : A, k f = f w

/-- Definitional unfolding of `IsAlgebraicallyConsistent`. -/
theorem isAlgebraicallyConsistent_def (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] :
    IsAlgebraicallyConsistent A =
      ((∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) ∧
        ∀ k : A →L[ℂ] ℂ, k ≠ 0 → IsAlmostMultiplicativeFunctional k →
          ∃ w ∈ ball (0 : ℂ) 1, ∀ f : A, k f = f w) :=
  rfl

@[simp, grind =]
theorem isAlgebraicallyConsistent_iff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] :
    IsAlgebraicallyConsistent A ↔
      (∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) ∧
        ∀ k : A →L[ℂ] ℂ, k ≠ 0 → IsAlmostMultiplicativeFunctional k →
          ∃ w ∈ ball (0 : ℂ) 1, ∀ f : A, k f = f w :=
  Iff.rfl

/-- Any normed space `A` of analytic functions on `Metric.ball (0 : ℂ) 1` with continuous point
evaluations, containing the constant function `1`, and satisfying composition-operator rigidity for
all nonzero almost multiplicative operators is algebraically consistent. -/
theorem isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z))
    (hone_exists : ∃ one : A, ∀ z ∈ ball (0 : ℂ) 1, one z = 1)
    (hrigid : ∀ T : A →L[ℂ] A, T ≠ 0 → IsAlmostMultiplicative T → IsCompositionOp T) :
    IsAlgebraicallyConsistent A := by
  refine ⟨heval, fun k hk0 hkm ↦ ?_⟩
  rcases hone_exists with ⟨one, hone⟩
  let T : A →L[ℂ] A := ContinuousLinearMap.smulRight k one
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hT_apply : ∀ (f : A) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → T f z = k f := fun f {z} hz ↦ by
    change (k f • one) z = k f
    rw [IsAnalyticDiskSpace.smul_apply_of_mem (k f) one hz, hone z hz, mul_one]
  have hT0 : T ≠ 0 := by
    obtain ⟨f, hf⟩ : ∃ f : A, k f ≠ 0 := by
      by_contra! h
      exact hk0 (ContinuousLinearMap.ext fun g ↦ h g)
    intro hT_zero
    apply hf
    have hval : T f 0 = (0 : A →L[ℂ] A) f 0 := by rw [hT_zero]
    simpa [hT_apply f h0_mem, IsAnalyticDiskSpace.zero_apply_of_mem h0_mem] using hval
  have hTm : IsAlmostMultiplicative T := by
    intro f g fg hfg z hz
    rw [hT_apply fg hz, hT_apply f hz, hT_apply g hz]
    exact hkm f g fg hfg
  rcases hrigid T hT0 hTm with ⟨φ, hφ, hTφ⟩
  refine ⟨φ 0, hφ.apply_mem h0_mem, fun f ↦ ?_⟩
  rw [← hT_apply f h0_mem, hTφ f 0 h0_mem]

/-- The linear multiplication operator `f ↦ ψ * f` on an analytic disc space `A` induced by a
function `ψ : ℂ → ℂ` multiplying `A` into itself on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def mulLinearMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A] {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) : A →ₗ[ℂ] A where
  toFun f := Classical.choose (hψ f)
  map_add' f₁ f₂ := IsAnalyticDiskSpace.ext_ball fun z hz ↦ by
    rw [Classical.choose_spec (hψ (f₁ + f₂)) z hz,
      IsAnalyticDiskSpace.add_apply_of_mem (Classical.choose (hψ f₁))
        (Classical.choose (hψ f₂)) hz,
      Classical.choose_spec (hψ f₁) z hz, Classical.choose_spec (hψ f₂) z hz,
      IsAnalyticDiskSpace.add_apply_of_mem f₁ f₂ hz, mul_add]
  map_smul' c f := IsAnalyticDiskSpace.ext_ball fun z hz ↦ by
    rw [Classical.choose_spec (hψ (c • f)) z hz, RingHom.id_apply,
      IsAnalyticDiskSpace.smul_apply_of_mem c (Classical.choose (hψ f)) hz,
      Classical.choose_spec (hψ f) z hz,
      IsAnalyticDiskSpace.smul_apply_of_mem c f hz, mul_left_comm]

@[simp, grind =]
theorem mulLinearMap_apply_of_mem {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A] {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    (f : A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mulLinearMap hψ f z = ψ z * f z :=
  Classical.choose_spec (hψ f) z hz

/-- By the closed graph theorem, any multiplier `ψ : ℂ → ℂ` mapping a Banach space `A` of analytic
functions on `Metric.ball (0 : ℂ) 1` (with continuous point evaluations) into itself defines a
continuous linear multiplication operator `mulOpCLM heval hψ : A →L[ℂ] A`. -/
noncomputable def mulOpCLM {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) : A →L[ℂ] A where
  toLinearMap := mulLinearMap hψ
  cont := by
    refine (mulLinearMap hψ).continuous_of_isClosed_graph ?_
    have hgraph : ((mulLinearMap hψ).graph : Set (A × A)) =
        ⋂ z : ball (0 : ℂ) 1, {fg : A × A | fg.2 z.1 = ψ z.1 * fg.1 z.1} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ⟨z, hz⟩ ↦ by rw [h, mulLinearMap_apply_of_mem hψ f hz], fun h ↦
        IsAnalyticDiskSpace.ext_ball fun z hz ↦
          (h ⟨z, hz⟩).trans (mulLinearMap_apply_of_mem hψ f hz).symm⟩
    rw [hgraph]
    exact isClosed_iInter fun ⟨z, hz⟩ ↦
      isClosed_eq ((heval z hz).comp continuous_snd)
        (continuous_const.mul ((heval z hz).comp continuous_fst))

/-- Definitional unfolding of `mulOpCLM` to `mulLinearMap`. -/
theorem mulOpCLM_toLinearMap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) :
    (mulOpCLM heval hψ).toLinearMap = mulLinearMap hψ :=
  rfl

@[simp, grind =]
theorem mulOpCLM_apply_of_mem {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z)) {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    (f : A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mulOpCLM heval hψ f z = ψ z * f z :=
  mulLinearMap_apply_of_mem hψ f hz

end AlgebraicConsistencyAndMultipliers

end Papers.arxiv_2512_05798
