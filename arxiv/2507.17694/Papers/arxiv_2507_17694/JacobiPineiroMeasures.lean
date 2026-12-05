module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2507_17694.JacobiPineiroIntegrals
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Bivariate Jacobi–Piñeiro Signed Measures and Compact-Closure Moment Bridges

This module constructs the weighted Borel measures, `q × p` signed measure matrices, and bivariate
moment blocks of the Jacobi–Piñeiro mixed-type multiple orthogonal polynomial system on the
simplex triangle in `ℝ × ℝ`, proved under standard Lean axioms.

Because general step-line multiple orthogonal polynomials are integrated against matrices of
signed Borel measures on a compact support `K ⊆ ℝ × ℝ` via Jordan decomposition (`posPart` minus
`negPart`), while the Jacobi–Piñeiro power densities are defined on the open simplex triangle
`bivariateTriangle`, we establish both open-triangle and compact-closure (`closure
bivariateTriangle`) restriction, integrability, and integral-evaluation bridges so that the general
semi-infinite Gauss–Borel moment theory specializes directly to `closure bivariateTriangle`.

## Main declarations

* `Papers.arxiv_2507_17694.jacobiPineiroMeasure`: the `(b, a)` component Borel measure on
  `ℝ × ℝ` supported on `bivariateTriangle`, together with
  `jacobiPineiroMeasure_restrict_bivariateTriangle`,
  `jacobiPineiroMeasure_restrict_closure_bivariateTriangle`,
  `isFiniteMeasure_jacobiPineiroMeasure`, `integrableOn_jacobiPineiroMeasure_iff`, and
  `integrableOn_mvPolynomial_jacobiPineiroMeasure`.
* `Papers.arxiv_2507_17694.jacobiPineiroSignedMeasureMatrix`: the `q × p` matrix of signed Borel
  measures associated with admissible Jacobi–Piñeiro parameters, together with explicit `posPart`
  and `negPart` Jordan-decomposition formulas.
* `Papers.arxiv_2507_17694.integral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix` and
  `Papers.arxiv_2507_17694.integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix`:
  identities equating Jordan-decomposition integrals over `bivariateTriangle` and over its compact
  closure `closure bivariateTriangle` to the weighted Lebesgue integral on `bivariateTriangle`.
* `Papers.arxiv_2507_17694.jacobiPineiroMomentBlock`,
  `Papers.arxiv_2507_17694.jacobiPineiroMomentBlock_apply_eq_gamma`,
  `Papers.arxiv_2507_17694.integral_monomial_jacobiPineiroSignedMeasureMatrix`,
  `Papers.arxiv_2507_17694.integral_closure_monomial_jacobiPineiroSignedMeasureMatrix`, and
  `Papers.arxiv_2507_17694.integral_closure_monomial_jacobiPineiroSignedMeasureMatrix_eq_gamma`:
  `q × p` moment blocks `m^{i, j}` and their exact Euler Gamma evaluations via signed-measure
  integration over both `bivariateTriangle` and `closure bivariateTriangle`.
* `Papers.arxiv_2507_17694.jacobiPineiro_mixedType_example_admissible`: verification of the
  sharp pairwise sum bounds and strict positivity of all `(0, 0)` moment entries on the
  representative `q = 2`, `p = 3` mixed-type parameter family.

## Source correspondence

* Section 6 (`A Study Case: Bivariate Jacobi–Piñeiro of the Mixed-Type on the Triangle`),
  arXiv:2507.17694v2: `q × p` measure matrix `dμ(x) = x^α w_{(q)}(x) v_{(p)}(x) dx dy`, moment
  blocks `m^{i, j} = ∫_Δ x^i y^j dμ(x)`, Euler Gamma evaluation of `m^{i, j}_{b, a}`, and the
  representative `q = 2, p = 3` multiple mixed-type case.

## Formalization Notes

* All measure-finiteness and signed-measure constructions use the sharp pairwise sum hypotheses
  `-1 < α`, `∀ b a, -1 < γq b + γp a`, and `∀ b a, -1 < βq b + βp a` established in
  `Papers/arxiv_2507_17694/JacobiPineiroIntegrals.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Weighted Borel Measures on `bivariateTriangle` and Its Compact Closure -/

/-- The `(b, a)` component positive Borel measure of the bivariate Jacobi–Piñeiro system on
`ℝ × ℝ`, defined by weighting Lebesgue measure restricted to `bivariateTriangle` by
`ENNReal.ofReal (jacobiPineiroDensity α γq βq γp βp x b a)`. -/
noncomputable def jacobiPineiroMeasure {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (b : Fin q) (a : Fin p) : Measure (ℝ × ℝ) :=
  (volume.restrict bivariateTriangle).withDensity
    fun x ↦ ENNReal.ofReal (jacobiPineiroDensity α γq βq γp βp x b a)

/-- Unfolded definition of `jacobiPineiroMeasure`. -/
theorem jacobiPineiroMeasure_def {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (b : Fin q) (a : Fin p) :
    jacobiPineiroMeasure α γq βq γp βp b a =
      (volume.restrict bivariateTriangle).withDensity
        fun x ↦ ENNReal.ofReal (jacobiPineiroDensity α γq βq γp βp x b a) := by
  rfl

/-- Restricting `jacobiPineiroMeasure` to `bivariateTriangle` leaves the measure unchanged. -/
@[simp]
theorem jacobiPineiroMeasure_restrict_bivariateTriangle {q p : ℕ} (α : ℝ)
    (γq βq : Fin q → ℝ) (γp βp : Fin p → ℝ) (b : Fin q) (a : Fin p) :
    (jacobiPineiroMeasure α γq βq γp βp b a).restrict bivariateTriangle =
      jacobiPineiroMeasure α γq βq γp βp b a := by
  rw [jacobiPineiroMeasure_def, restrict_withDensity measurableSet_bivariateTriangle,
    Measure.restrict_restrict_of_subset Subset.rfl]

/-- Restricting `jacobiPineiroMeasure` to the compact simplex `closure bivariateTriangle` leaves
the measure unchanged. -/
@[simp]
theorem jacobiPineiroMeasure_restrict_closure_bivariateTriangle {q p : ℕ} (α : ℝ)
    (γq βq : Fin q → ℝ) (γp βp : Fin p → ℝ) (b : Fin q) (a : Fin p) :
    (jacobiPineiroMeasure α γq βq γp βp b a).restrict (closure bivariateTriangle) =
      jacobiPineiroMeasure α γq βq γp βp b a := by
  rw [jacobiPineiroMeasure_def, restrict_withDensity isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]

/-- Under `-1 < α`, `∀ b a, -1 < γq b + γp a`, and `∀ b a, -1 < βq b + βp a`, each component
measure `jacobiPineiroMeasure α γq βq γp βp b a` is a finite measure on `ℝ × ℝ`. -/
theorem isFiniteMeasure_jacobiPineiroMeasure {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (b : Fin q) (a : Fin p) :
    IsFiniteMeasure (jacobiPineiroMeasure α γq βq γp βp b a) :=
  isFiniteMeasure_withDensity_ofReal
    (integrableOn_jacobiPineiroDensity hα hγ hβ b a).hasFiniteIntegral

/-- Integrability with respect to `jacobiPineiroMeasure` on `bivariateTriangle` is equivalent to
Lebesgue integrability against `jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem integrableOn_jacobiPineiroMeasure_iff {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} {f : ℝ × ℝ → ℝ} {b : Fin q} {a : Fin p} :
    IntegrableOn f bivariateTriangle (jacobiPineiroMeasure α γq βq γp βp b a) ↔
      IntegrableOn (fun x ↦ f x * jacobiPineiroDensity α γq βq γp βp x b a)
        bivariateTriangle volume := by
  rw [IntegrableOn, jacobiPineiroMeasure_restrict_bivariateTriangle, jacobiPineiroMeasure_def]
  have hm : Measurable fun x : ℝ × ℝ ↦
      ENNReal.ofReal (jacobiPineiroDensity α γq βq γp βp x b a) :=
    (measurable_jacobiPineiroDensity_apply α γq βq γp βp b a).ennreal_ofReal
  rw [integrable_withDensity_iff hm (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_bivariateTriangle
  rw [ENNReal.toReal_ofReal (jacobiPineiroDensity_nonneg_of_mem α γq βq γp βp hx b a)]

/-- Integrability with respect to `jacobiPineiroMeasure` on `closure bivariateTriangle` is
equivalent to Lebesgue integrability against `jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem integrableOn_closure_bivariateTriangle_jacobiPineiroMeasure_iff {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} {f : ℝ × ℝ → ℝ} {b : Fin q} {a : Fin p} :
    IntegrableOn f (closure bivariateTriangle) (jacobiPineiroMeasure α γq βq γp βp b a) ↔
      IntegrableOn (fun x ↦ f x * jacobiPineiroDensity α γq βq γp βp x b a)
        bivariateTriangle volume := by
  rw [IntegrableOn, jacobiPineiroMeasure_restrict_closure_bivariateTriangle,
    ← jacobiPineiroMeasure_restrict_bivariateTriangle, ← IntegrableOn,
    integrableOn_jacobiPineiroMeasure_iff]

/-- Every real-valued function continuous on `closure bivariateTriangle` is integrable on
`closure bivariateTriangle` with respect to `jacobiPineiroMeasure`. -/
theorem integrableOn_closure_jacobiPineiroMeasure_of_continuousOn {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (closure bivariateTriangle)) (b : Fin q) (a : Fin p) :
    IntegrableOn f (closure bivariateTriangle) (jacobiPineiroMeasure α γq βq γp βp b a) := by
  have _hfin : IsFiniteMeasure (jacobiPineiroMeasure α γq βq γp βp b a) :=
    isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a
  exact hf.integrableOn_compact isCompact_closure_bivariateTriangle

/-- Every real-valued function continuous on `closure bivariateTriangle` is integrable on
`bivariateTriangle` with respect to `jacobiPineiroMeasure`. -/
theorem integrableOn_jacobiPineiroMeasure_of_continuousOn {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (closure bivariateTriangle)) (b : Fin q) (a : Fin p) :
    IntegrableOn f bivariateTriangle (jacobiPineiroMeasure α γq βq γp βp b a) :=
  (integrableOn_closure_jacobiPineiroMeasure_of_continuousOn hα hγ hβ hf b a).mono_set
    subset_closure

/-- Every bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` is integrable on
`closure bivariateTriangle` with respect to `jacobiPineiroMeasure`. -/
theorem integrableOn_closure_mvPolynomial_jacobiPineiroMeasure {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (P : MvPolynomial (Fin 2) ℝ) (b : Fin q) (a : Fin p) :
    IntegrableOn (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] P)
      (closure bivariateTriangle) (jacobiPineiroMeasure α γq βq γp βp b a) := by
  refine integrableOn_closure_jacobiPineiroMeasure_of_continuousOn hα hγ hβ ?_ b a
  have hcoord : Continuous fun x : ℝ × ℝ ↦ (![x.1, x.2] : Fin 2 → ℝ) :=
    continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_fst, continuous_snd⟩)
  exact ((MvPolynomial.continuous_eval (p := P)).comp hcoord).continuousOn

/-- Every bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` is integrable on `bivariateTriangle`
with respect to `jacobiPineiroMeasure`. -/
theorem integrableOn_mvPolynomial_jacobiPineiroMeasure {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (P : MvPolynomial (Fin 2) ℝ) (b : Fin q) (a : Fin p) :
    IntegrableOn (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] P)
      bivariateTriangle (jacobiPineiroMeasure α γq βq γp βp b a) :=
  (integrableOn_closure_mvPolynomial_jacobiPineiroMeasure hα hγ hβ P b a).mono_set subset_closure

/-! ### 2. `SignedMeasure` Matrix and Jordan Decomposition on `Δ` and `closure Δ` -/

/-- The `q × p` matrix of signed measures on `ℝ × ℝ` associated with the bivariate Jacobi–Piñeiro
system under the sharp integrability hypotheses `-1 < α`, `∀ b a, -1 < γq b + γp a`, and
`∀ b a, -1 < βq b + βp a`. -/
noncomputable def jacobiPineiroSignedMeasureMatrix {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)) :=
  Matrix.of fun b a ↦
    @Measure.toSignedMeasure (ℝ × ℝ) _ (jacobiPineiroMeasure α γq βq γp βp b a)
      (isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a)

/-- Unfolded matrix definition of `jacobiPineiroSignedMeasureMatrix`. -/
theorem jacobiPineiroSignedMeasureMatrix_def {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) :
    jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ =
      Matrix.of fun b a ↦
        @Measure.toSignedMeasure (ℝ × ℝ) _ (jacobiPineiroMeasure α γq βq γp βp b a)
          (isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a) := by
  rfl

/-- Matrix entry formula for `jacobiPineiroSignedMeasureMatrix`. -/
@[simp, grind =]
theorem jacobiPineiroSignedMeasureMatrix_apply {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (b : Fin q) (a : Fin p) :
    jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ b a =
      @Measure.toSignedMeasure (ℝ × ℝ) _ (jacobiPineiroMeasure α γq βq γp βp b a)
        (isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a) := by
  rfl

private lemma toJordanDecomposition_measure_toSignedMeasure (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

/-- The positive part of the Jordan decomposition of `(b, a)` in
`jacobiPineiroSignedMeasureMatrix` is `jacobiPineiroMeasure α γq βq γp βp b a`. -/
theorem posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix {q p : ℕ} (α : ℝ)
    (γq βq : Fin q → ℝ) (γp βp : Fin p → ℝ) (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (b : Fin q) (a : Fin p) :
    (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ b a).toJordanDecomposition.posPart =
      jacobiPineiroMeasure α γq βq γp βp b a := by
  have _hfin : IsFiniteMeasure (jacobiPineiroMeasure α γq βq γp βp b a) :=
    isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a
  rw [jacobiPineiroSignedMeasureMatrix_apply, toJordanDecomposition_measure_toSignedMeasure]

/-- The negative part of the Jordan decomposition of `(b, a)` in
`jacobiPineiroSignedMeasureMatrix` is the zero measure. -/
theorem negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix {q p : ℕ} (α : ℝ)
    (γq βq : Fin q → ℝ) (γp βp : Fin p → ℝ) (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (b : Fin q) (a : Fin p) :
    (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ b a).toJordanDecomposition.negPart =
      0 := by
  have _hfin : IsFiniteMeasure (jacobiPineiroMeasure α γq βq γp βp b a) :=
    isFiniteMeasure_jacobiPineiroMeasure hα hγ hβ b a
  rw [jacobiPineiroSignedMeasureMatrix_apply, toJordanDecomposition_measure_toSignedMeasure]

/-- Integrability on `bivariateTriangle` against both parts of the Jordan decomposition of
`jacobiPineiroSignedMeasureMatrix` is equivalent to integrability with respect to
`jacobiPineiroMeasure`. -/
theorem integrableOn_jordanDecomposition_jacobiPineiroSignedMeasureMatrix_iff {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {f : ℝ × ℝ → ℝ} {b : Fin q} {a : Fin p} :
    (IntegrableOn f bivariateTriangle
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart ∧
      IntegrableOn f bivariateTriangle
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) ↔
      IntegrableOn f bivariateTriangle (jacobiPineiroMeasure α γq βq γp βp b a) := by
  rw [posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
    negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix]
  simp [IntegrableOn]

/-- Integrability on `closure bivariateTriangle` against both parts of the Jordan decomposition of
`jacobiPineiroSignedMeasureMatrix` is equivalent to integrability with respect to
`jacobiPineiroMeasure` on `bivariateTriangle`. -/
theorem integrableOn_closure_jordanDecomposition_jacobiPineiroSignedMeasureMatrix_iff {q p : ℕ}
    {α : ℝ} {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {f : ℝ × ℝ → ℝ} {b : Fin q} {a : Fin p} :
    (IntegrableOn f (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart ∧
      IntegrableOn f (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) ↔
      IntegrableOn f bivariateTriangle (jacobiPineiroMeasure α γq βq γp βp b a) := by
  rw [posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
    negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix]
  simp [IntegrableOn]

/-- **Jordan-decomposition integral identity on `bivariateTriangle`**: for every function
`f : ℝ × ℝ → ℝ`, integrating `f` over `bivariateTriangle` against the positive and negative parts
of the Jordan decomposition of `jacobiPineiroSignedMeasureMatrix` recovers the Lebesgue integral
of `f` against `jacobiPineiroDensity` over `bivariateTriangle`. -/
theorem integral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (f : ℝ × ℝ → ℝ) (b : Fin q) (a : Fin p) :
    (∫ x in bivariateTriangle, f x
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart) -
      (∫ x in bivariateTriangle, f x
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) =
      ∫ x in bivariateTriangle, f x * jacobiPineiroDensity α γq βq γp βp x b a := by
  rw [posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
    negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
    Measure.restrict_zero, integral_zero_measure, sub_zero,
    jacobiPineiroMeasure_restrict_bivariateTriangle, jacobiPineiroMeasure_def]
  have hm : Measurable fun x : ℝ × ℝ ↦
      ENNReal.ofReal (jacobiPineiroDensity α γq βq γp βp x b a) :=
    (measurable_jacobiPineiroDensity_apply α γq βq γp βp b a).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_bivariateTriangle fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (jacobiPineiroDensity_nonneg_of_mem α γq βq γp βp hx b a),
    smul_eq_mul, mul_comm]

/-- **Compact-closure Jordan-decomposition integral identity**: for every function
`f : ℝ × ℝ → ℝ`, integrating `f` over the compact simplex `closure bivariateTriangle` against the
positive and negative parts of the Jordan decomposition of `jacobiPineiroSignedMeasureMatrix`
equals the weighted Lebesgue integral of `f` against `jacobiPineiroDensity` over
`bivariateTriangle`. -/
theorem integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (f : ℝ × ℝ → ℝ) (b : Fin q) (a : Fin p) :
    (∫ x in closure bivariateTriangle, f x
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart) -
      (∫ x in closure bivariateTriangle, f x
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) =
      ∫ x in bivariateTriangle, f x * jacobiPineiroDensity α γq βq γp βp x b a := by
  rw [← integral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix hα hγ hβ f b a,
    posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
    negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix]
  simp only [Measure.restrict_zero, integral_zero_measure, sub_zero,
    jacobiPineiroMeasure_restrict_closure_bivariateTriangle,
    jacobiPineiroMeasure_restrict_bivariateTriangle]

/-! ### 3. Moment Blocks, Compact-Closure Monomial Bridges, and Mixed-Type Admissibility -/

/-- The `q × p` bivariate Jacobi–Piñeiro moment block `m^{i, j}` on `bivariateTriangle`. -/
noncomputable def jacobiPineiroMomentBlock {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (i j : ℕ) : Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun b a ↦
    ∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j * jacobiPineiroDensity α γq βq γp βp x b a

/-- Unfolded matrix definition of `jacobiPineiroMomentBlock`. -/
theorem jacobiPineiroMomentBlock_def {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (i j : ℕ) :
    jacobiPineiroMomentBlock α γq βq γp βp i j =
      Matrix.of fun b a ↦
        ∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j *
          jacobiPineiroDensity α γq βq γp βp x b a := by
  rfl

/-- Matrix entry formula for `jacobiPineiroMomentBlock`. -/
@[simp, grind =]
theorem jacobiPineiroMomentBlock_apply {q p : ℕ} (α : ℝ) (γq βq : Fin q → ℝ)
    (γp βp : Fin p → ℝ) (i j : ℕ) (b : Fin q) (a : Fin p) :
    jacobiPineiroMomentBlock α γq βq γp βp i j b a =
      ∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j *
        jacobiPineiroDensity α γq βq γp βp x b a := by
  rfl

/-- Explicit Gamma evaluation of `jacobiPineiroMomentBlock` under the sharp pairwise sum bounds. -/
theorem jacobiPineiroMomentBlock_apply_eq_gamma {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (i j : ℕ) (b : Fin q) (a : Fin p) :
    jacobiPineiroMomentBlock α γq βq γp βp i j b a =
      Real.Gamma (α + i + 1) * Real.Gamma (j + γq b + γp a + 1) *
        Real.Gamma (βq b + βp a + 1) /
        Real.Gamma (α + i + j + γq b + γp a + βq b + βp a + 3) := by
  rw [jacobiPineiroMomentBlock_apply,
    integral_monomial_mul_jacobiPineiroDensity hα hγ hβ i j b a]

/-- Under the sharp pairwise sum bounds, every entry of `jacobiPineiroMomentBlock` is strictly
positive for all monomial degrees `i, j : ℕ`. -/
theorem jacobiPineiroMomentBlock_pos {q p : ℕ} {α : ℝ} {γq βq : Fin q → ℝ}
    {γp βp : Fin p → ℝ} (hα : -1 < α) (hγ : ∀ b a, -1 < γq b + γp a)
    (hβ : ∀ b a, -1 < βq b + βp a) (i j : ℕ) (b : Fin q) (a : Fin p) :
    0 < jacobiPineiroMomentBlock α γq βq γp βp i j b a := by
  rw [jacobiPineiroMomentBlock_apply_eq_gamma hα hγ hβ i j b a]
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : 0 < α + (i : ℝ) + 1 := by linarith
  have h2 : 0 < (j : ℝ) + γq b + γp a + 1 := by linarith [hγ b a]
  have h3 : 0 < βq b + βp a + 1 := by linarith [hβ b a]
  have h4 : 0 < α + (i : ℝ) + (j : ℝ) + γq b + γp a + βq b + βp a + 3 := by
    linarith [hγ b a, hβ b a]
  have hΓ1 := Real.Gamma_pos_of_pos h1
  have hΓ2 := Real.Gamma_pos_of_pos h2
  have hΓ3 := Real.Gamma_pos_of_pos h3
  have hΓ4 := Real.Gamma_pos_of_pos h4
  positivity

/-- **Signed-measure moment formula on `bivariateTriangle`**: integrating the monomial
`x ↦ x.1 ^ i * x.2 ^ j` over `bivariateTriangle` against the Jordan decomposition of the `(b, a)`
entry of `jacobiPineiroSignedMeasureMatrix` yields the Euler Gamma moment value. -/
theorem integral_monomial_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (i j : ℕ) (b : Fin q) (a : Fin p) :
    (∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart) -
      (∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) =
      Real.Gamma (α + i + 1) * Real.Gamma (j + γq b + γp a + 1) *
        Real.Gamma (βq b + βp a + 1) /
        Real.Gamma (α + i + j + γq b + γp a + βq b + βp a + 3) := by
  rw [integral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix hα hγ hβ _ b a,
    integral_monomial_mul_jacobiPineiroDensity hα hγ hβ i j b a]

/-- **Compact-closure signed-measure moment bridge**: integrating `x ↦ x.1 ^ i * x.2 ^ j` over the
compact simplex `closure bivariateTriangle` against the Jordan decomposition of the `(b, a)` entry
of `jacobiPineiroSignedMeasureMatrix` recovers `jacobiPineiroMomentBlock α γq βq γp βp i j b a`. -/
theorem integral_closure_monomial_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (i j : ℕ) (b : Fin q) (a : Fin p) :
    (∫ x in closure bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart) -
      (∫ x in closure bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) =
      jacobiPineiroMomentBlock α γq βq γp βp i j b a := by
  rw [integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix hα hγ hβ _ b a,
    jacobiPineiroMomentBlock_apply]

/-- **Compact-closure signed-measure Euler Gamma moment formula**: integrating
`x ↦ x.1 ^ i * x.2 ^ j` over `closure bivariateTriangle` against the Jordan decomposition of the
`(b, a)` entry of `jacobiPineiroSignedMeasureMatrix` equals the explicit Euler Gamma quotient. -/
theorem integral_closure_monomial_jacobiPineiroSignedMeasureMatrix_eq_gamma {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (i j : ℕ) (b : Fin q) (a : Fin p) :
    (∫ x in closure bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.posPart) -
      (∫ x in closure bivariateTriangle, x.1 ^ i * x.2 ^ j
        ∂(jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ
          b a).toJordanDecomposition.negPart) =
      Real.Gamma (α + i + 1) * Real.Gamma (j + γq b + γp a + 1) *
        Real.Gamma (βq b + βp a + 1) /
        Real.Gamma (α + i + j + γq b + γp a + βq b + βp a + 3) := by
  rw [integral_closure_monomial_jacobiPineiroSignedMeasureMatrix hα hγ hβ i j b a,
    jacobiPineiroMomentBlock_apply_eq_gamma hα hγ hβ i j b a]

/-- Intended-domain admissibility check on the representative `q = 2`, `p = 3` mixed-type
Jacobi–Piñeiro parameter family `α = 0`, `γq = ![1 / 2, 0]`, `βq = ![1, 1 / 2]`,
`γp = ![0, 1 / 4, 1 / 2]`, and `βp = ![0, 3 / 2, 1 / 4]`: all pairwise sum hypotheses hold and the
associated `2 × 3` signed measure matrix has strictly positive `(0, 0)` moment mass in every
entry. -/
theorem jacobiPineiro_mixedType_example_admissible :
    (-1 : ℝ) < 0 ∧
      (∀ (b : Fin 2) (a : Fin 3), -1 < (![(1 / 2 : ℝ), 0] b) + (![(0 : ℝ), 1 / 4, 1 / 2] a)) ∧
      (∀ (b : Fin 2) (a : Fin 3), -1 < (![(1 : ℝ), 1 / 2] b) + (![(0 : ℝ), 3 / 2, 1 / 4] a)) ∧
      (∀ (b : Fin 2) (a : Fin 3),
        0 < jacobiPineiroMomentBlock 0 ![1 / 2, 0] ![1, 1 / 2]
          ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] 0 0 b a) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hγ : ∀ (b : Fin 2) (a : Fin 3),
      -1 < (![(1 / 2 : ℝ), 0] b) + (![(0 : ℝ), 1 / 4, 1 / 2] a) := by
    intro b a
    fin_cases b <;> fin_cases a <;> norm_num
  have hβ : ∀ (b : Fin 2) (a : Fin 3),
      -1 < (![(1 : ℝ), 1 / 2] b) + (![(0 : ℝ), 3 / 2, 1 / 4] a) := by
    intro b a
    fin_cases b <;> fin_cases a <;> norm_num
  exact ⟨hα, hγ, hβ, fun b a ↦ jacobiPineiroMomentBlock_pos hα hγ hβ 0 0 b a⟩

end Papers.arxiv_2507_17694
