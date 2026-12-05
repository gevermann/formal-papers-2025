module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the regularity of
   generic Hausdorff-type transformations", arXiv:2508.01452, https://arxiv.org/abs/2508.01452,
   DOI: https://doi.org/10.1134/S1995080225616108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Generic Hausdorff-Type Operators, Discrete Specialization, and Regularity

This module establishes the foundational definitions and basic properties for generic
Hausdorff-type operators acting on Banach-space-valued functions between arbitrary sets,
their one-variable kernel and discrete specializations, Hausdorff-type operators of the
second kind, Bochner integrability criteria, filter regularity, and filter agreement, under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.01452».hausdorffTypeOp` and `Papers.«arxiv-2508.01452».broadHausdorffOp`:
  generic Hausdorff-type operator and its one-variable kernel (broad Hausdorff) specialization,
  with algebraic linearity, constant evaluation, and norm estimate APIs.
- `Papers.«arxiv-2508.01452».integrable_hausdorffTypeOp_integrand` and
  `Papers.«arxiv-2508.01452».norm_hausdorffTypeOp_le_mul_integral_norm`: Bochner integrability
  criterion and uniform integral bound for bounded `μ`-measurable operands.
- `Papers.«arxiv-2508.01452».discreteHausdorffTypeOp`,
  `Papers.«arxiv-2508.01452».hausdorffTypeOp_discreteMeasure_eq`, and
  `Papers.«arxiv-2508.01452».discreteHausdorffTypeOp_eq_matrixTransform`: discrete Hausdorff-type
  operator, equivalence with Bochner integration against a sum of weighted Dirac masses on `ℕ`,
  and specialization to matrix transforms via `SequenceSpace.matrixTransform`.
- `Papers.«arxiv-2508.01452».hausdorffTypeSecondKindOp`: Hausdorff-type operator of the second
  kind `a x • f x + hausdorffTypeOp Φ A μ f x` and its algebraic API.
- `Papers.«arxiv-2508.01452».IsRegularHausdorff`,
  `Papers.«arxiv-2508.01452».IsRegularHausdorffSecondKind`,
  `Papers.«arxiv-2508.01452».AgreesWithFilters`, and
  `Papers.«arxiv-2508.01452».AgreesWithFilter`: regularity predicates, constant-function
  necessity lemmas, and filter agreement characterizations.

## Source correspondence

Corresponds to Section 1 and the definitions of Section 2 of A. R. Mirotin, "On the regularity
of generic Hausdorff-type transformations" (`arXiv:2508.01452v1`):

- `\ref{general1}`, `\eqref{general}`: `hausdorffTypeOp`, `hausdorffTypeOp_def`,
  `hausdorffTypeOp_apply`.
- `\ref{rem:1}`: `integrable_hausdorffTypeOp_integrand`,
  `integrable_hausdorffTypeOp_integrand_of_measurable`,
  `norm_hausdorffTypeOp_le_mul_integral_norm`.
- `\ref{rem:10}`: `broadHausdorffOp`, `broadHausdorffOp_def`, `broadHausdorffOp_apply`,
  `hausdorffTypeOp_oneVar`.
- `\eqref{discrete}`, `\eqref{tm}`: `discreteHausdorffTypeOp`,
  `hausdorffTypeOp_discreteMeasure_eq`, `hausdorffTypeOp_nat_eq_discrete`,
  `discreteHausdorffTypeOp_constMap`, `discreteHausdorffTypeOp_constMap_seriesLim`,
  `discreteHausdorffTypeOp_eq_matrixTransform`.
- `\ref{df:regular}`: `IsRegularHausdorff`, `isRegularHausdorff_def`, `isRegularHausdorff_iff`.
- `\ref{df:filter}`: `AgreesWithFilters`, `agreesWithFilters_iff_image_basis`,
  `agreesWithFilters_iff_hasBasis`, `AgreesWithFilter`.
- `\ref{df:T}`, `\eqref{eq:Ta}`: `hausdorffTypeSecondKindOp`, `IsRegularHausdorffSecondKind`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01452

open Filter MeasureTheory Set
open scoped ENNReal Topology

section HausdorffTypeOp

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

/-- Generic Hausdorff-type operator acting on functions `f : S' → V` via
`x ↦ ∫ u, Φ u x • f (A u x) ∂μ`. -/
noncomputable def hausdorffTypeOp
    (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V) (x : S) : V :=
  ∫ u, Φ u x • f (A u x) ∂μ

/-- Definitional unfolding of `hausdorffTypeOp`. -/
theorem hausdorffTypeOp_def (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V) :
    hausdorffTypeOp Φ A μ f = fun x ↦ ∫ u, Φ u x • f (A u x) ∂μ :=
  rfl

/-- Pointwise evaluation of `hausdorffTypeOp`. -/
@[simp, grind =]
theorem hausdorffTypeOp_apply (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V)
    (x : S) : hausdorffTypeOp Φ A μ f x = ∫ u, Φ u x • f (A u x) ∂μ :=
  rfl

/-- Applying `hausdorffTypeOp` to the zero function yields zero. -/
theorem hausdorffTypeOp_zero (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (x : S) :
    hausdorffTypeOp Φ A μ (0 : S' → V) x = 0 := by
  simp

/-- Pointwise negation commutes with `hausdorffTypeOp`. -/
theorem hausdorffTypeOp_neg (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V)
    (x : S) : hausdorffTypeOp Φ A μ (-f) x = -hausdorffTypeOp Φ A μ f x := by
  simp only [hausdorffTypeOp_apply, Pi.neg_apply, smul_neg, integral_neg]

/-- Additivity of `hausdorffTypeOp` on integrable operands at a point `x`. -/
theorem hausdorffTypeOp_add {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω} {f g : S' → V}
    {x : S} (hf : Integrable (fun u ↦ Φ u x • f (A u x)) μ)
    (hg : Integrable (fun u ↦ Φ u x • g (A u x)) μ) :
    hausdorffTypeOp Φ A μ (f + g) x =
      hausdorffTypeOp Φ A μ f x + hausdorffTypeOp Φ A μ g x := by
  simp only [hausdorffTypeOp_apply, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of `hausdorffTypeOp` on integrable operands at a point `x`. -/
theorem hausdorffTypeOp_sub {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω} {f g : S' → V}
    {x : S} (hf : Integrable (fun u ↦ Φ u x • f (A u x)) μ)
    (hg : Integrable (fun u ↦ Φ u x • g (A u x)) μ) :
    hausdorffTypeOp Φ A μ (f - g) x =
      hausdorffTypeOp Φ A μ f x - hausdorffTypeOp Φ A μ g x := by
  simp only [hausdorffTypeOp_apply, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

/-- Scalar homogeneity of `hausdorffTypeOp` over `𝕜`. -/
theorem hausdorffTypeOp_smul [SMulCommClass ℝ 𝕜 V] (Φ : Ω → S → 𝕜) (A : Ω → S → S')
    (μ : Measure Ω) (c : 𝕜) (f : S' → V) (x : S) :
    hausdorffTypeOp Φ A μ (c • f) x = c • hausdorffTypeOp Φ A μ f x := by
  simp only [hausdorffTypeOp_apply, Pi.smul_apply, smul_comm (Φ _ x) c, integral_smul]

/-- Value of `hausdorffTypeOp` on a constant function `fun _ ↦ c`. -/
theorem hausdorffTypeOp_const [CompleteSpace V] (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω)
    (c : V) (x : S) : hausdorffTypeOp Φ A μ (fun _ ↦ c) x = (∫ u, Φ u x ∂μ) • c := by
  simp only [hausdorffTypeOp_apply, integral_smul_const]

/-- Congruence of `hausdorffTypeOp` under `μ`-almost everywhere equality of kernels and maps. -/
theorem hausdorffTypeOp_congr_ae {Φ Ψ : Ω → S → 𝕜} {A B : Ω → S → S'} {μ : Measure Ω}
    {f g : S' → V} {x : S} (hΦ : ∀ᵐ u ∂μ, Φ u x = Ψ u x) (hA : ∀ᵐ u ∂μ, A u x = B u x)
    (hf : ∀ y, f y = g y) : hausdorffTypeOp Φ A μ f x = hausdorffTypeOp Ψ B μ g x := by
  refine integral_congr_ae ?_
  filter_upwards [hΦ, hA] with u huΦ huA
  rw [huΦ, huA, hf]

/-- Pointwise norm estimate for `hausdorffTypeOp` by the integral of `‖Φ u x‖ * ‖f (A u x)‖`. -/
theorem norm_hausdorffTypeOp_le_integral_norm (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω)
    (f : S' → V) (x : S) :
    ‖hausdorffTypeOp Φ A μ f x‖ ≤ ∫ u, ‖Φ u x‖ * ‖f (A u x)‖ ∂μ := by
  simpa only [hausdorffTypeOp_apply, norm_smul] using
    norm_integral_le_integral_norm (μ := μ) fun u ↦ Φ u x • f (A u x)

/-- Hausdorff operator with a one-variable kernel (broad Hausdorff operator), in which the kernel
`φ : Ω → 𝕜` does not depend on the external variable `x`. -/
noncomputable def broadHausdorffOp
    (φ : Ω → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V) (x : S) : V :=
  hausdorffTypeOp (fun u _ ↦ φ u) A μ f x

/-- Definitional unfolding of `broadHausdorffOp`. -/
theorem broadHausdorffOp_def (φ : Ω → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V) :
    broadHausdorffOp φ A μ f = hausdorffTypeOp (fun u _ ↦ φ u) A μ f :=
  rfl

/-- Pointwise evaluation of `broadHausdorffOp`. -/
@[simp, grind =]
theorem broadHausdorffOp_apply (φ : Ω → 𝕜) (A : Ω → S → S') (μ : Measure Ω) (f : S' → V)
    (x : S) : broadHausdorffOp φ A μ f x = ∫ u, φ u • f (A u x) ∂μ :=
  rfl

/-- Any Hausdorff-type operator whose kernel is independent of the external variable equals a
broad Hausdorff operator. -/
theorem hausdorffTypeOp_oneVar {Φ : Ω → S → 𝕜} {φ : Ω → 𝕜} (hΦ : ∀ u x, Φ u x = φ u)
    (A : Ω → S → S') (μ : Measure Ω) (f : S' → V) (x : S) :
    hausdorffTypeOp Φ A μ f x = broadHausdorffOp φ A μ f x := by
  simp only [hausdorffTypeOp_apply, broadHausdorffOp_apply, hΦ]

end HausdorffTypeOp

section BochnerCriterion

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Bochner integrability criterion for the integrand `u ↦ Φ u x • f (A u x)` when `Φ · x` is
integrable, `f` is bounded, and `u ↦ f (A u x)` is `μ`-a.e. strongly measurable. -/
theorem integrable_hausdorffTypeOp_integrand {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    {f : S' → V} {x : S} (hΦ : Integrable (fun u ↦ Φ u x) μ)
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : AEStronglyMeasurable (fun u ↦ f (A u x)) μ) :
    Integrable (fun u ↦ Φ u x • f (A u x)) μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact hΦ.smul_bdd C hf_meas (ae_of_all _ fun u ↦ hC (A u x))

/-- Borel-measurable specialization of `integrable_hausdorffTypeOp_integrand` for separable-target
Banach spaces. -/
theorem integrable_hausdorffTypeOp_integrand_of_measurable [MeasurableSpace S'] [MeasurableSpace V]
    [OpensMeasurableSpace V] [SecondCountableTopology V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {f : S' → V} {x : S} (hΦ : Integrable (fun u ↦ Φ u x) μ)
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) (hf : Measurable f)
    (hA : Measurable fun u ↦ A u x) : Integrable (fun u ↦ Φ u x • f (A u x)) μ :=
  integrable_hausdorffTypeOp_integrand hΦ hf_bdd
    (hf.comp hA).stronglyMeasurable.aestronglyMeasurable

/-- Uniform norm bound `‖hausdorffTypeOp Φ A μ f x‖ ≤ C * ∫ u, ‖Φ u x‖ ∂μ` under Bochner
integrability hypotheses. -/
theorem norm_hausdorffTypeOp_le_mul_integral_norm [NormedSpace ℝ V] {Φ : Ω → S → 𝕜}
    {A : Ω → S → S'} {μ : Measure Ω} {f : S' → V} {x : S} {C : ℝ}
    (hΦ : Integrable (fun u ↦ Φ u x) μ) (hC : ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : AEStronglyMeasurable (fun u ↦ f (A u x)) μ) :
    ‖hausdorffTypeOp Φ A μ f x‖ ≤ C * ∫ u, ‖Φ u x‖ ∂μ := by
  have hint : Integrable (fun u ↦ ‖Φ u x‖ * ‖f (A u x)‖) μ := by
    refine (integrable_hausdorffTypeOp_integrand hΦ ⟨C, hC⟩ hf_meas).norm.congr ?_
    exact ae_of_all _ fun u ↦ norm_smul (Φ u x) (f (A u x))
  calc
    ‖hausdorffTypeOp Φ A μ f x‖ ≤ ∫ u, ‖Φ u x‖ * ‖f (A u x)‖ ∂μ :=
      norm_hausdorffTypeOp_le_integral_norm Φ A μ f x
    _ ≤ ∫ u, ‖Φ u x‖ * C ∂μ :=
      integral_mono hint (hΦ.norm.mul_const C) fun u ↦
        mul_le_mul_of_nonneg_left (hC (A u x)) (norm_nonneg _)
    _ = C * ∫ u, ‖Φ u x‖ ∂μ := by rw [integral_mul_const, mul_comm]

end BochnerCriterion

section DiscreteMeasure

/-- Characterization of Bochner integrability with respect to a weighted sum of Dirac masses on
`ℕ` with nonnegative weights `μₙ`. -/
theorem integrable_discreteMeasure_iff {E : Type*} [NormedAddCommGroup E] {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) (g : ℕ → E) :
    Integrable g (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) ↔
      Summable fun n ↦ μₙ n * ‖g n‖ := by
  have hc : ∀ n : ℕ, ENNReal.ofReal (μₙ n) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  simpa only [id_eq, ENNReal.toReal_ofReal (hμ _)] using
    integrable_sum_dirac_iff (x := id) (f := g) hc

end DiscreteMeasure

section Discrete

variable {S S' 𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

/-- Discrete Hausdorff-type operator acting on `f : S' → V` by
`x ↦ ∑' n, μₙ n • (c n x • f (A n x))`. -/
noncomputable def discreteHausdorffTypeOp
    (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ) (f : S' → V) (x : S) : V :=
  ∑' n, μₙ n • (c n x • f (A n x))

/-- Definitional unfolding of `discreteHausdorffTypeOp`. -/
theorem discreteHausdorffTypeOp_def (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ) (f : S' → V) :
    discreteHausdorffTypeOp c A μₙ f = fun x ↦ ∑' n, μₙ n • (c n x • f (A n x)) :=
  rfl

/-- Pointwise evaluation of `discreteHausdorffTypeOp`. -/
@[simp, grind =]
theorem discreteHausdorffTypeOp_apply (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (f : S' → V) (x : S) :
    discreteHausdorffTypeOp c A μₙ f x = ∑' n, μₙ n • (c n x • f (A n x)) :=
  rfl

/-- A Hausdorff-type operator over `ℕ` with weighted Dirac measure
`∑ n, ENNReal.ofReal (μₙ n) • dirac n` agrees with `discreteHausdorffTypeOp` when the weighted
terms are absolutely summable. -/
theorem hausdorffTypeOp_discreteMeasure_eq [CompleteSpace V] (c : ℕ → S → 𝕜) (A : ℕ → S → S')
    {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) (f : S' → V) (x : S)
    (hs : Summable fun n ↦ μₙ n * ‖c n x • f (A n x)‖) :
    hausdorffTypeOp c A (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) f x =
      discreteHausdorffTypeOp c A μₙ f x := by
  have hc : ∀ n : ℕ, ENNReal.ofReal (μₙ n) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hs' : Summable fun n ↦ (ENNReal.ofReal (μₙ n)).toReal * ‖c n x • f (A n x)‖ := by
    simpa only [ENNReal.toReal_ofReal (hμ _)] using hs
  rw [hausdorffTypeOp_apply, discreteHausdorffTypeOp_apply]
  simpa only [id_eq, ENNReal.toReal_ofReal (hμ _)] using
    integral_sum_dirac_eq_tsum (x := id) (f := fun n ↦ c n x • f (A n x)) hc hs'

/-- Under `∑ n, μₙ n * ‖c n x‖ < ∞` and boundedness of `f`, the discrete measure Hausdorff-type
operator equals `discreteHausdorffTypeOp`. -/
theorem hausdorffTypeOp_discreteMeasure_eq_of_summable_norm [CompleteSpace V] (c : ℕ → S → 𝕜)
    (A : ℕ → S → S') {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) {f : S' → V}
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) (x : S)
    (hc : Summable fun n ↦ μₙ n * ‖c n x‖) :
    hausdorffTypeOp c A (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) f x =
      discreteHausdorffTypeOp c A μₙ f x := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine hausdorffTypeOp_discreteMeasure_eq c A hμ f x ?_
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hμ n) (norm_nonneg _)) (fun n ↦ ?_)
    (hc.mul_right (max C 0))
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC (A n x)).trans (le_max_left C 0))
    (mul_nonneg (hμ n) (norm_nonneg _))

/-- Any Hausdorff-type operator over `(ℕ, μ)` on a Banach space `V` agrees with
`discreteHausdorffTypeOp` for weights `n ↦ μ.real {n}` whenever the integrand is `μ`-integrable. -/
theorem hausdorffTypeOp_nat_eq_discrete [CompleteSpace V] (c : ℕ → S → 𝕜) (A : ℕ → S → S')
    (μ : Measure ℕ) (f : S' → V) (x : S)
    (hint : Integrable (fun n ↦ c n x • f (A n x)) μ) :
    hausdorffTypeOp c A μ f x = discreteHausdorffTypeOp c A (fun n ↦ μ.real {n}) f x := by
  rw [hausdorffTypeOp_apply, discreteHausdorffTypeOp_apply]
  exact integral_countable hint

/-- Discrete Hausdorff-type operator when every mapping `A n` is constant with value `s n`. -/
theorem discreteHausdorffTypeOp_constMap (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (f : S' → V) (x : S) (s : ℕ → S') (hA : ∀ n, A n x = s n) :
    discreteHausdorffTypeOp c A μₙ f x = ∑' n, μₙ n • (c n x • f (s n)) := by
  simp only [discreteHausdorffTypeOp_apply, hA]

/-- Unit-weight specialization of `discreteHausdorffTypeOp_constMap`. -/
theorem discreteHausdorffTypeOp_constMap_one (c : ℕ → S → 𝕜) (s : ℕ → S') (f : S' → V) (x : S) :
    discreteHausdorffTypeOp c (fun n _ ↦ s n) (fun _ ↦ (1 : ℝ)) f x =
      ∑' n, c n x • f (s n) := by
  simp only [discreteHausdorffTypeOp_apply, one_smul]

/-- Agreement of `discreteHausdorffTypeOp` with `SequenceSpace.seriesLim` when `A n x = s n`,
`μₙ ≡ 1`, and the series is unconditionally summable. -/
theorem discreteHausdorffTypeOp_constMap_seriesLim (c : ℕ → S → 𝕜) (s : ℕ → S') (f : S' → V)
    (x : S) (hs : Summable fun n ↦ c n x • f (s n)) :
    discreteHausdorffTypeOp c (fun n _ ↦ s n) (fun _ ↦ (1 : ℝ)) f x =
      SequenceSpace.seriesLim fun n ↦ c n x • f (s n) := by
  rw [discreteHausdorffTypeOp_constMap_one, SequenceSpace.seriesLim_eq_tsum_of_summable hs]

end Discrete

section MatrixBridge

/-- Bridge between the discrete Hausdorff-type operator and `SequenceSpace.matrixTransform` when
`S = S' = ℕ`, `V = 𝕜`, `A n _ = n`, `μₙ ≡ 1`, and each row series is unconditionally summable. -/
theorem discreteHausdorffTypeOp_eq_matrixTransform {𝕜 : Type*} [RCLike 𝕜] (M : ℕ → ℕ → 𝕜)
    (f : ℕ → 𝕜) (m : ℕ) (hs : Summable fun n ↦ M m n * f n) :
    discreteHausdorffTypeOp (fun n m ↦ M m n) (fun n _ ↦ n) (fun _ ↦ (1 : ℝ)) f m =
      SequenceSpace.matrixTransform M f m := by
  have h1 := discreteHausdorffTypeOp_constMap_seriesLim (fun n m ↦ M m n) (fun n ↦ n) f m
    (by simpa only [smul_eq_mul] using hs)
  simpa only [smul_eq_mul, SequenceSpace.matrixTransform_apply] using h1

end MatrixBridge

section SecondKind

variable {Ω S 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

/-- Hausdorff-type operator of the second kind acting on `f : S → V` via
`(T_a f)(x) = a x • f x + (H_{Φ, A, μ} f)(x)`. -/
noncomputable def hausdorffTypeSecondKindOp
    (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω) (f : S → V) (x : S) : V :=
  a x • f x + hausdorffTypeOp Φ A μ f x

/-- Definitional unfolding of `hausdorffTypeSecondKindOp`. -/
theorem hausdorffTypeSecondKindOp_def (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (f : S → V) :
    hausdorffTypeSecondKindOp a Φ A μ f = fun x ↦ a x • f x + hausdorffTypeOp Φ A μ f x :=
  rfl

/-- Decomposition of `hausdorffTypeSecondKindOp` in terms of `hausdorffTypeOp`. -/
theorem hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp (a : S → 𝕜) (Φ : Ω → S → 𝕜)
    (A : Ω → S → S) (μ : Measure Ω) (f : S → V) (x : S) :
    hausdorffTypeSecondKindOp a Φ A μ f x = a x • f x + hausdorffTypeOp Φ A μ f x :=
  rfl

/-- Pointwise evaluation of `hausdorffTypeSecondKindOp`. -/
@[simp, grind =]
theorem hausdorffTypeSecondKindOp_apply (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (f : S → V) (x : S) :
    hausdorffTypeSecondKindOp a Φ A μ f x = a x • f x + ∫ u, Φ u x • f (A u x) ∂μ :=
  rfl

/-- When `a = 0`, `hausdorffTypeSecondKindOp` reduces to `hausdorffTypeOp`. -/
theorem hausdorffTypeSecondKindOp_zero_left (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (f : S → V) (x : S) :
    hausdorffTypeSecondKindOp (0 : S → 𝕜) Φ A μ f x = hausdorffTypeOp Φ A μ f x := by
  simp

/-- Applying `hausdorffTypeSecondKindOp` to the zero function yields zero. -/
theorem hausdorffTypeSecondKindOp_zero (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (x : S) : hausdorffTypeSecondKindOp a Φ A μ (0 : S → V) x = 0 := by
  simp

/-- Pointwise negation commutes with `hausdorffTypeSecondKindOp`. -/
theorem hausdorffTypeSecondKindOp_neg (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (f : S → V) (x : S) :
    hausdorffTypeSecondKindOp a Φ A μ (-f) x = -hausdorffTypeSecondKindOp a Φ A μ f x := by
  simp only [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, Pi.neg_apply, smul_neg,
    hausdorffTypeOp_neg, neg_add]

/-- Additivity of `hausdorffTypeSecondKindOp` on integrable operands at a point `x`. -/
theorem hausdorffTypeSecondKindOp_add {a : S → 𝕜} {Φ : Ω → S → 𝕜} {A : Ω → S → S}
    {μ : Measure Ω} {f g : S → V} {x : S} (hf : Integrable (fun u ↦ Φ u x • f (A u x)) μ)
    (hg : Integrable (fun u ↦ Φ u x • g (A u x)) μ) :
    hausdorffTypeSecondKindOp a Φ A μ (f + g) x =
      hausdorffTypeSecondKindOp a Φ A μ f x + hausdorffTypeSecondKindOp a Φ A μ g x := by
  simp only [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, Pi.add_apply, smul_add,
    hausdorffTypeOp_add hf hg]
  abel

/-- Subtractivity of `hausdorffTypeSecondKindOp` on integrable operands at a point `x`. -/
theorem hausdorffTypeSecondKindOp_sub {a : S → 𝕜} {Φ : Ω → S → 𝕜} {A : Ω → S → S}
    {μ : Measure Ω} {f g : S → V} {x : S} (hf : Integrable (fun u ↦ Φ u x • f (A u x)) μ)
    (hg : Integrable (fun u ↦ Φ u x • g (A u x)) μ) :
    hausdorffTypeSecondKindOp a Φ A μ (f - g) x =
      hausdorffTypeSecondKindOp a Φ A μ f x - hausdorffTypeSecondKindOp a Φ A μ g x := by
  simp only [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, Pi.sub_apply, smul_sub,
    hausdorffTypeOp_sub hf hg]
  abel

/-- Scalar homogeneity of `hausdorffTypeSecondKindOp` over `𝕜`. -/
theorem hausdorffTypeSecondKindOp_smul [SMulCommClass ℝ 𝕜 V] (a : S → 𝕜) (Φ : Ω → S → 𝕜)
    (A : Ω → S → S) (μ : Measure Ω) (c : 𝕜) (f : S → V) (x : S) :
    hausdorffTypeSecondKindOp a Φ A μ (c • f) x = c • hausdorffTypeSecondKindOp a Φ A μ f x := by
  simp only [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, Pi.smul_apply,
    smul_comm (a x) c, hausdorffTypeOp_smul, smul_add]

/-- Value of `hausdorffTypeSecondKindOp` on a constant function `fun _ ↦ c`. -/
theorem hausdorffTypeSecondKindOp_const [CompleteSpace V] (a : S → 𝕜) (Φ : Ω → S → 𝕜)
    (A : Ω → S → S) (μ : Measure Ω) (c : V) (x : S) :
    hausdorffTypeSecondKindOp a Φ A μ (fun _ ↦ c) x = (a x + ∫ u, Φ u x ∂μ) • c := by
  rw [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, hausdorffTypeOp_const, add_smul]

end SecondKind

section Regularity

variable {Ω S S' 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- Regularity of a Hausdorff-type operator `hausdorffTypeOp Φ A μ` with respect to filters
`F` on `S`, `F'` on `S'`, and a normed space `V`: every bounded `f : S' → V` for which each
`u ↦ f (A u x)` is `μ`-a.e. strongly measurable and `f → l` along `F'` satisfies
`hausdorffTypeOp Φ A μ f → l` along `F`. -/
def IsRegularHausdorff
    (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] : Prop :=
  ∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
    (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
    ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (hausdorffTypeOp Φ A μ f) F (𝓝 l)

/-- Definitional unfolding of `IsRegularHausdorff`. -/
theorem isRegularHausdorff_def (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHausdorff Φ A μ F F' V =
      (∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
        (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
        ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (hausdorffTypeOp Φ A μ f) F (𝓝 l)) :=
  rfl

/-- Characterization of `IsRegularHausdorff`. -/
@[simp, grind =]
theorem isRegularHausdorff_iff (Φ : Ω → S → 𝕜) (A : Ω → S → S') (μ : Measure Ω)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHausdorff Φ A μ F F' V ↔
      ∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
        (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
        ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (hausdorffTypeOp Φ A μ f) F (𝓝 l) :=
  Iff.rfl

private theorem tendsto_scalar_of_tendsto_smul_ne_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {g : S → 𝕜} {F : Filter S} {l : V} (hl : l ≠ 0)
    (htend : Tendsto (fun x ↦ g x • l) F (𝓝 l)) : Tendsto g F (𝓝 1) := by
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hzero : Tendsto (fun x ↦ ‖(g x - 1) • l‖) F (𝓝 0) := by
    simpa only [sub_smul, one_smul, ← dist_eq_norm] using
      (tendsto_iff_dist_tendsto_zero.mp htend)
  have hnorm_tend : Tendsto (fun x ↦ ‖g x - 1‖) F (𝓝 0) := by
    have hdiv := hzero.div_const ‖l‖
    simp only [norm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne', zero_div] at hdiv
    exact hdiv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

/-- Regularity of `hausdorffTypeOp Φ A μ` for any nontrivial Banach space `V` implies
`∫ u, Φ u x ∂μ → 1` along `F`. -/
theorem IsRegularHausdorff.tendsto_integral_one {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    {F : Filter S} {F' : Filter S'} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] [Nontrivial V]
    (hreg : IsRegularHausdorff Φ A μ F F' V) :
    Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) := by
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩
    (fun _ ↦ aestronglyMeasurable_const) l tendsto_const_nhds
  exact tendsto_scalar_of_tendsto_smul_ne_zero hl
    (hconst.congr fun x ↦ hausdorffTypeOp_const Φ A μ l x)

/-- On `Ω = ℕ` with a weighted Dirac measure `∑ n, ENNReal.ofReal (μₙ n) • dirac n` satisfying
`∀ n, 0 ≤ μₙ n` and `∀ x, Summable (fun n ↦ μₙ n * ‖c n x‖)`, `IsRegularHausdorff` agrees
with filter regularity of `discreteHausdorffTypeOp` over all bounded functions `f : S' → V`. -/
theorem isRegularHausdorff_discreteMeasure_iff (c : ℕ → S → 𝕜) (A : ℕ → S → S')
    {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) (hc : ∀ x : S, Summable fun n ↦ μₙ n * ‖c n x‖)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] :
    IsRegularHausdorff c A (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n)
      F F' V ↔
      ∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
        ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (discreteHausdorffTypeOp c A μₙ f) F (𝓝 l) := by
  refine ⟨fun h f hf_bdd l hfl ↦ ?_, fun h f hf_bdd _ l hfl ↦ ?_⟩
  · have hmeas : ∀ x : S, AEStronglyMeasurable (fun n ↦ f (A n x))
        (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) :=
      fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable
    have heq : hausdorffTypeOp c A
        (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) f =
        discreteHausdorffTypeOp c A μₙ f :=
      funext fun x ↦ hausdorffTypeOp_discreteMeasure_eq_of_summable_norm c A hμ hf_bdd x (hc x)
    simpa only [heq] using h f hf_bdd hmeas l hfl
  · have heq : discreteHausdorffTypeOp c A μₙ f =
        hausdorffTypeOp c A
          (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) f :=
      funext fun x ↦
        (hausdorffTypeOp_discreteMeasure_eq_of_summable_norm c A hμ hf_bdd x (hc x)).symm
    simpa only [heq] using h f hf_bdd l hfl

/-- Regularity of a Hausdorff-type operator of the second kind `hausdorffTypeSecondKindOp a Φ A μ`
with respect to a filter `F` on `S` and a normed space `V`. -/
def IsRegularHausdorffSecondKind
    (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (F : Filter S) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] : Prop :=
  ∀ (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
    (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
    ∀ l : V, Tendsto f F (𝓝 l) → Tendsto (hausdorffTypeSecondKindOp a Φ A μ f) F (𝓝 l)

/-- Definitional unfolding of `IsRegularHausdorffSecondKind`. -/
theorem isRegularHausdorffSecondKind_def (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (F : Filter S) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHausdorffSecondKind a Φ A μ F V =
      (∀ (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
        ∀ l : V, Tendsto f F (𝓝 l) → Tendsto (hausdorffTypeSecondKindOp a Φ A μ f) F (𝓝 l)) :=
  rfl

/-- Characterization of `IsRegularHausdorffSecondKind`. -/
@[simp, grind =]
theorem isRegularHausdorffSecondKind_iff (a : S → 𝕜) (Φ : Ω → S → 𝕜) (A : Ω → S → S)
    (μ : Measure Ω) (F : Filter S) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHausdorffSecondKind a Φ A μ F V ↔
      ∀ (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ) →
        ∀ l : V, Tendsto f F (𝓝 l) → Tendsto (hausdorffTypeSecondKindOp a Φ A μ f) F (𝓝 l) :=
  Iff.rfl

/-- For `a = 0`, regularity of the second-kind operator reduces to `IsRegularHausdorff`. -/
theorem isRegularHausdorffSecondKind_zero_iff (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (F : Filter S) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHausdorffSecondKind (0 : S → 𝕜) Φ A μ F V ↔ IsRegularHausdorff Φ A μ F F V := by
  simp only [isRegularHausdorffSecondKind_iff, isRegularHausdorff_iff]
  refine forall₅_congr fun f _ _ l _ ↦ ?_
  have heq : hausdorffTypeSecondKindOp (0 : S → 𝕜) Φ A μ f = hausdorffTypeOp Φ A μ f :=
    funext fun x ↦ hausdorffTypeSecondKindOp_zero_left Φ A μ f x
  rw [heq]

/-- Regularity of `hausdorffTypeSecondKindOp a Φ A μ` for any nontrivial Banach space `V` implies
`a x + ∫ u, Φ u x ∂μ → 1` along `F`. -/
theorem IsRegularHausdorffSecondKind.tendsto_add_integral_one {a : S → 𝕜} {Φ : Ω → S → 𝕜}
    {A : Ω → S → S} {μ : Measure Ω} {F : Filter S} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] [Nontrivial V]
    (hreg : IsRegularHausdorffSecondKind a Φ A μ F V) :
    Tendsto (fun x ↦ a x + ∫ u, Φ u x ∂μ) F (𝓝 1) := by
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩
    (fun _ ↦ aestronglyMeasurable_const) l tendsto_const_nhds
  exact tendsto_scalar_of_tendsto_smul_ne_zero hl
    (hconst.congr fun x ↦ hausdorffTypeSecondKindOp_const a Φ A μ l x)

end Regularity

section FilterAgreement

variable {Ω S S' : Type*} [MeasurableSpace Ω]

/-- A family of mappings `A u : S → S'` agrees with filters `F` on `S` and `F'` on `S'`
(with respect to `μ`) if `A u (F)` is a base of `F'` (`Filter.map (A u) F = F'`) for `μ`-a.e.
`u ∈ Ω`. -/
def AgreesWithFilters (A : Ω → S → S') (μ : Measure Ω) (F : Filter S) (F' : Filter S') : Prop :=
  ∀ᵐ u ∂μ, Filter.map (A u) F = F'

/-- Definitional unfolding of `AgreesWithFilters`. -/
theorem agreesWithFilters_def (A : Ω → S → S') (μ : Measure Ω) (F : Filter S) (F' : Filter S') :
    AgreesWithFilters A μ F F' = (∀ᵐ u ∂μ, Filter.map (A u) F = F') :=
  rfl

/-- Characterization of `AgreesWithFilters`. -/
@[simp, grind =]
theorem agreesWithFilters_iff (A : Ω → S → S') (μ : Measure Ω) (F : Filter S) (F' : Filter S') :
    AgreesWithFilters A μ F F' ↔ ∀ᵐ u ∂μ, Filter.map (A u) F = F' :=
  Iff.rfl

private theorem map_filter_eq_iff_image_basis (g : S → S') (F : Filter S) (F' : Filter S') :
    Filter.map g F = F' ↔ (∀ M' ∈ F', ∃ N ∈ F, g '' N ⊆ M') ∧ (∀ N ∈ F, g '' N ∈ F') := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · refine ⟨fun M' hM' ↦ ?_, fun N hN ↦ ?_⟩
    · refine ⟨g ⁻¹' M', ?_, image_preimage_subset g M'⟩
      simpa only [← heq, mem_map] using hM'
    · rw [← heq, mem_map]
      exact mem_of_superset hN (subset_preimage_image g N)
  · ext M'
    refine ⟨fun hM' ↦ mem_of_superset (h2 (g ⁻¹' M') (mem_map.mp hM')) (image_preimage_subset g M'),
      fun hM' ↦ ?_⟩
    obtain ⟨N, hNF, hsub⟩ := h1 M' hM'
    exact mem_map.mpr (mem_of_superset hNF (image_subset_iff.mp hsub))

/-- Explicit image-basis characterization of `AgreesWithFilters`. -/
theorem agreesWithFilters_iff_image_basis (A : Ω → S → S') (μ : Measure Ω) (F : Filter S)
    (F' : Filter S') :
    AgreesWithFilters A μ F F' ↔
      ∀ᵐ u ∂μ, (∀ M' ∈ F', ∃ N ∈ F, A u '' N ⊆ M') ∧ (∀ N ∈ F, A u '' N ∈ F') := by
  simp only [agreesWithFilters_iff, map_filter_eq_iff_image_basis]

/-- Filter-basis characterization of `AgreesWithFilters`: `F'` has basis `{A u '' N | N ∈ F}`
for `μ`-a.e. `u ∈ Ω`. -/
theorem agreesWithFilters_iff_hasBasis (A : Ω → S → S') (μ : Measure Ω) (F : Filter S)
    (F' : Filter S') :
    AgreesWithFilters A μ F F' ↔ ∀ᵐ u ∂μ, F'.HasBasis (· ∈ F) (fun N ↦ A u '' N) := by
  rw [agreesWithFilters_iff_image_basis]
  refine eventually_congr (Eventually.of_forall fun u ↦ ?_)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun M' ↦ ⟨fun hM' ↦ h1 M' hM',
      fun ⟨N, hN, hsub⟩ ↦ mem_of_superset (h2 N hN) hsub⟩⟩,
    fun hb ↦ ⟨fun M' hM' ↦ hb.mem_iff.mp hM', fun N hN ↦ hb.mem_iff.mpr ⟨N, hN, Subset.rfl⟩⟩⟩

/-- Filter agreement implies `Tendsto (A u) F F'` for `μ`-a.e. `u ∈ Ω`. -/
theorem AgreesWithFilters.ae_tendsto {A : Ω → S → S'} {μ : Measure Ω} {F : Filter S}
    {F' : Filter S'} (hA : AgreesWithFilters A μ F F') : ∀ᵐ u ∂μ, Tendsto (A u) F F' :=
  hA.mono fun _ hu ↦ le_of_eq hu

/-- Filter agreement transfers `Tendsto f F' G` to `Tendsto (fun x ↦ f (A u x)) F G` for
`μ`-a.e. `u ∈ Ω`. -/
theorem AgreesWithFilters.ae_tendsto_comp {Y : Type*} {A : Ω → S → S'} {μ : Measure Ω}
    {F : Filter S} {F' : Filter S'} {G : Filter Y} (hA : AgreesWithFilters A μ F F')
    {f : S' → Y} (hf : Tendsto f F' G) : ∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F G :=
  hA.ae_tendsto.mono fun _ hu ↦ hf.comp hu

/-- Single-space filter agreement: `A u (F)` is a base of `F` for `μ`-a.e. `u ∈ Ω`. -/
def AgreesWithFilter (A : Ω → S → S) (μ : Measure Ω) (F : Filter S) : Prop :=
  AgreesWithFilters A μ F F

/-- Definitional unfolding of `AgreesWithFilter`. -/
theorem agreesWithFilter_def (A : Ω → S → S) (μ : Measure Ω) (F : Filter S) :
    AgreesWithFilter A μ F = AgreesWithFilters A μ F F :=
  rfl

/-- Characterization of `AgreesWithFilter`. -/
@[simp, grind =]
theorem agreesWithFilter_iff (A : Ω → S → S) (μ : Measure Ω) (F : Filter S) :
    AgreesWithFilter A μ F ↔ ∀ᵐ u ∂μ, Filter.map (A u) F = F :=
  Iff.rfl

/-- Equivalence between `AgreesWithFilter` and `AgreesWithFilters` with `F' = F`. -/
theorem agreesWithFilter_eq_agreesWithFilters (A : Ω → S → S) (μ : Measure Ω) (F : Filter S) :
    AgreesWithFilter A μ F = AgreesWithFilters A μ F F :=
  rfl

/-- Explicit image-basis characterization of `AgreesWithFilter`. -/
theorem agreesWithFilter_iff_image_basis (A : Ω → S → S) (μ : Measure Ω) (F : Filter S) :
    AgreesWithFilter A μ F ↔
      ∀ᵐ u ∂μ, (∀ M ∈ F, ∃ N ∈ F, A u '' N ⊆ M) ∧ (∀ N ∈ F, A u '' N ∈ F) :=
  agreesWithFilters_iff_image_basis A μ F F

/-- Single-space filter agreement implies `Tendsto (A u) F F` for `μ`-a.e. `u ∈ Ω`. -/
theorem AgreesWithFilter.ae_tendsto {A : Ω → S → S} {μ : Measure Ω} {F : Filter S}
    (hA : AgreesWithFilter A μ F) : ∀ᵐ u ∂μ, Tendsto (A u) F F :=
  AgreesWithFilters.ae_tendsto hA

/-- Single-space filter agreement transfers `Tendsto f F G` to `Tendsto (fun x ↦ f (A u x)) F G`
for `μ`-a.e. `u ∈ Ω`. -/
theorem AgreesWithFilter.ae_tendsto_comp {Y : Type*} {A : Ω → S → S} {μ : Measure Ω}
    {F : Filter S} {G : Filter Y} (hA : AgreesWithFilter A μ F) {f : S → Y}
    (hf : Tendsto f F G) : ∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F G :=
  AgreesWithFilters.ae_tendsto_comp hA hf

end FilterAgreement

section DiscreteFilterAgreement

/-- Almost-everywhere characterization for a weighted Dirac measure on `ℕ`. -/
theorem ae_discreteMeasure_iff (μₙ : ℕ → ℝ) (P : ℕ → Prop) :
    (∀ᵐ n ∂(Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n), P n) ↔
      ∀ n : ℕ, 0 < μₙ n → P n := by
  rw [ae_iff, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
  refine forall_congr' fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hPn : P n
  · rw [Set.indicator_of_notMem (by simpa using hPn)]
    simp [hPn]
  · rw [Set.indicator_of_mem (by simpa using hPn), Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero]
    exact ⟨fun hle hpos ↦ (not_le_of_gt hpos hle).elim,
      fun h ↦ le_of_not_gt fun hpos ↦ hPn (h hpos)⟩

/-- Characterization of `AgreesWithFilters` for a weighted Dirac measure on `ℕ` with weights
`μₙ`. -/
theorem agreesWithFilters_discreteMeasure_iff {S S' : Type*} (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (F : Filter S) (F' : Filter S') :
    AgreesWithFilters A (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n) F F' ↔
      ∀ n : ℕ, 0 < μₙ n → Filter.map (A n) F = F' :=
  ae_discreteMeasure_iff μₙ fun n ↦ Filter.map (A n) F = F'

end DiscreteFilterAgreement

end Papers.arxiv_2508_01452
