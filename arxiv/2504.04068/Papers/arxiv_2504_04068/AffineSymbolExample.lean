module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Fricain, Jaydeb Sarkar, "The
   Cowen-Douglas class and de Branges-Rovnyak spaces", arXiv:2504.04068,
   https://arxiv.org/abs/2504.04068v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04068.CurvatureInvariants

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Concrete Example Separating Unitary Equivalence of $X_b$ and $S_b$

Formalizes Section 5 of Fricain and Sarkar (`arXiv:2504.04068`) for the
pair of affine Schur symbols $b_1(z) = (1 + z) / 2$ and $b_2(z) = (1 - z) / 2$ on $\mathbb{D}$:

* Both $b_1$ and $b_2$ are rational, non-inner, non-extreme points of $H^\infty_1$, and
  $(b_2, b_1)$ and $(b_1, b_2)$ are Pythagorean pairs.
* Their Pythagorean ratios $\Phi_1(z) = (1 + z)/(1 - z)$ and $\Phi_2(z) = (1 - z)/(1 + z)$ both
  satisfy $|\Phi_j'(z)| / (1 + |\Phi_j(z)|^2) = 1 / (1 + |z|^2)$ on $\mathbb{D}$, so
  $X_{b_1} \cong X_{b_2}$.
* Nevertheless $\mathcal{H}(b_1) \neq \mathcal{H}(b_2)$ as subspaces of $H^2$ (and
  $a_1 / a_2 = (1 - z)/(1 + z) \notin H^\infty(\mathbb{D})$), while $b_1$ has a Carathéodory
  angular derivative only at $1 \in \mathbb{T}$ and $b_2$ only at $-1 \in \mathbb{T}$, so
  $S_{b_1} \not\cong S_{b_2}$.

## Main declarations

* `Papers.arxiv_2504_04068.exampleSymbolOne`, `Papers.arxiv_2504_04068.exampleSymbolTwo`:
  the Schur symbols $b_1(z) = (1 + z)/2$ and $b_2(z) = (1 - z)/2$ in $H^\infty_1$.
* `Papers.arxiv_2504_04068.isPythagoreanPair_two_one`,
  `Papers.arxiv_2504_04068.isPythagoreanPair_one_two`: mutual Pythagorean-pair property of
  $(b_2, b_1)$ and $(b_1, b_2)$.
* `Papers.arxiv_2504_04068.example_backwardShift_unitarilyEquivalent`: unitary equivalence
  $X_{b_1} \cong X_{b_2}$.
* `Papers.arxiv_2504_04068.example_deBrangesRovnyakSpace_range_ne`,
  `Papers.arxiv_2504_04068.example_pythagoreanRatio_not_hInfty`: distinctness of
  $\mathcal{H}(b_1)$ and $\mathcal{H}(b_2)$ in $H^2$ and unboundedness of $a_1 / a_2$ on
  $\mathbb{D}$.
* `Papers.arxiv_2504_04068.exampleSymbolOne_hasAngularDerivativeAt_iff`,
  `Papers.arxiv_2504_04068.exampleSymbolTwo_hasAngularDerivativeAt_iff`,
  `Papers.arxiv_2504_04068.example_forwardShift_not_unitarilyEquivalent`: exact angular
  derivative sets $\{1\}$ and $\{-1\}$ and non-unitary equivalence $S_{b_1} \not\cong S_{b_2}$.

## Source correspondence

In `Version-4-4-25.tex` (`arXiv:2504.04068`, Section 5
`\label{sec: examples}`):

* $b_1(z) = (1 + z)/2$, $b_2(z) = (1 - z)/2$, Pythagorean pairs $(b_2, b_1)$ and $(b_1, b_2)$,
  and $X_{b_1} \cong X_{b_2}$: `exampleSymbolOne`, `exampleSymbolTwo`,
  `isPythagoreanPair_two_one`, `isPythagoreanPair_one_two`,
  `hyperbolicDeriv_pythagoreanRatio_one`, `hyperbolicDeriv_pythagoreanRatio_two`,
  `example_backwardShift_unitarilyEquivalent`.
* $\mathcal{H}(b_1) \neq \mathcal{H}(b_2)$ and $(1 - z)/(1 + z) \notin H^\infty$:
  `example_pythagoreanRatio_not_hInfty`, `example_deBrangesRovnyakSpace_range_ne`.
* Angular derivatives at $1$ and $-1$ and $S_{b_1} \not\cong S_{b_2}$:
  `exampleSymbolOne_hasAngularDerivativeAt_iff`, `exampleSymbolTwo_hasAngularDerivativeAt_iff`,
  `example_forwardShift_not_unitarilyEquivalent`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Submodule
open Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal Polynomial

namespace Papers.arxiv_2504_04068

open TauCeti DeBrangesRovnyak DeBrangesRovnyak.DeBrangesRovnyakSpace

section Definitions

/-- The affine Schur symbol $b_1(z) = (1 + z) / 2$ on $\mathbb{D}$. -/
noncomputable def exampleSymbolOne : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  ((1 / 2 : ℂ)) • (1 + Complex.hInftyCoord)

/-- The affine Schur symbol $b_2(z) = (1 - z) / 2$ on $\mathbb{D}$. -/
noncomputable def exampleSymbolTwo : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  ((1 / 2 : ℂ)) • (1 - Complex.hInftyCoord)

/-- Explicit algebraic definition of `exampleSymbolOne`. -/
theorem exampleSymbolOne_def :
    exampleSymbolOne = ((1 / 2 : ℂ)) • (1 + Complex.hInftyCoord) := by rfl

/-- Explicit algebraic definition of `exampleSymbolTwo`. -/
theorem exampleSymbolTwo_def :
    exampleSymbolTwo = ((1 / 2 : ℂ)) • (1 - Complex.hInftyCoord) := by rfl

/-- Pointwise evaluation of `exampleSymbolOne` on $\mathbb{D}$. -/
@[simp, grind =]
theorem evalHInftyDisc_exampleSymbolOne_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc exampleSymbolOne z = (1 + z) / 2 := by
  simp only [exampleSymbolOne_def, Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_add,
    Complex.evalHInftyDisc_one_of_mem hz, Complex.evalHInftyDisc_hInftyCoord_of_mem hz]
  ring

/-- Pointwise evaluation of `exampleSymbolTwo` on $\mathbb{D}$. -/
@[simp, grind =]
theorem evalHInftyDisc_exampleSymbolTwo_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc exampleSymbolTwo z = (1 - z) / 2 := by
  simp only [exampleSymbolTwo_def, Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_sub,
    Complex.evalHInftyDisc_one_of_mem hz, Complex.evalHInftyDisc_hInftyCoord_of_mem hz]
  ring

end Definitions

section SymbolProperties

/-- Membership $b_1 \in H^\infty_1$. -/
theorem exampleSymbolOne_mem_closedBall :
    exampleSymbolOne ∈
      Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 := by
  rw [mem_closedBall_zero_iff]
  refine BoundedContinuousFunction.norm_le zero_le_one |>.mpr fun z ↦ ?_
  have hz : Complex.evalHInftyDisc exampleSymbolOne z.1 = exampleSymbolOne.1 z := by
    rw [Complex.evalHInftyDisc_def]
    exact Complex.bcfZeroExtend_of_mem exampleSymbolOne.1 z.2
  change ‖exampleSymbolOne.1 z‖ ≤ 1
  rw [← hz, evalHInftyDisc_exampleSymbolOne_of_mem z.2, norm_div, Complex.norm_ofNat]
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := (mem_ball_zero_iff.mp z.2).le
  linarith [norm_add_le (1 : ℂ) (z : ℂ), norm_one (α := ℂ)]

/-- Membership $b_2 \in H^\infty_1$. -/
theorem exampleSymbolTwo_mem_closedBall :
    exampleSymbolTwo ∈
      Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 := by
  rw [mem_closedBall_zero_iff]
  refine BoundedContinuousFunction.norm_le zero_le_one |>.mpr fun z ↦ ?_
  have hz : Complex.evalHInftyDisc exampleSymbolTwo z.1 = exampleSymbolTwo.1 z := by
    rw [Complex.evalHInftyDisc_def]
    exact Complex.bcfZeroExtend_of_mem exampleSymbolTwo.1 z.2
  change ‖exampleSymbolTwo.1 z‖ ≤ 1
  rw [← hz, evalHInftyDisc_exampleSymbolTwo_of_mem z.2, norm_div, Complex.norm_ofNat]
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := (mem_ball_zero_iff.mp z.2).le
  linarith [norm_sub_le (1 : ℂ) (z : ℂ), norm_one (α := ℂ)]

/-- Rationality of $b_1(z) = (1 + z)/2$ in $H^\infty(\mathbb{D})$. -/
theorem isRationalHInfty_exampleSymbolOne : Complex.IsRationalHInfty exampleSymbolOne := by
  rw [Complex.isRationalHInfty_iff]
  refine ⟨Polynomial.C (1 / 2 : ℂ) * (1 + Polynomial.X), 1, one_ne_zero, fun z hz ↦ ?_⟩
  rw [evalHInftyDisc_exampleSymbolOne_of_mem hz]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X]
  ring

/-- Rationality of $b_2(z) = (1 - z)/2$ in $H^\infty(\mathbb{D})$. -/
theorem isRationalHInfty_exampleSymbolTwo : Complex.IsRationalHInfty exampleSymbolTwo := by
  rw [Complex.isRationalHInfty_iff]
  refine ⟨Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X), 1, one_ne_zero, fun z hz ↦ ?_⟩
  rw [evalHInftyDisc_exampleSymbolTwo_of_mem hz]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  ring

private lemma hasRadialBoundaryLimitAt_exampleSymbolOne (t : UnitAddCircle) :
    Complex.HasRadialBoundaryLimitAt exampleSymbolOne t
      ((1 + (AddCircle.toCircle t : ℂ)) / 2) := by
  have h1 := Complex.hasRadialBoundaryLimitAt_one t
  have h2 := Complex.hasRadialBoundaryLimitAt_hInftyCoord t
  rw [exampleSymbolOne_def]
  convert (h1.add h2).smul (1 / 2 : ℂ) using 1
  ring

private lemma radialBoundaryValue_exampleSymbolOne (t : UnitAddCircle) :
    Complex.radialBoundaryValue exampleSymbolOne t = (1 + (AddCircle.toCircle t : ℂ)) / 2 :=
  (hasRadialBoundaryLimitAt_exampleSymbolOne t).radialBoundaryValue_eq

private lemma hasRadialBoundaryLimitAt_exampleSymbolTwo (t : UnitAddCircle) :
    Complex.HasRadialBoundaryLimitAt exampleSymbolTwo t
      ((1 - (AddCircle.toCircle t : ℂ)) / 2) := by
  have h1 := Complex.hasRadialBoundaryLimitAt_one t
  have h2 := (Complex.hasRadialBoundaryLimitAt_hInftyCoord t).smul (-1 : ℂ)
  rw [exampleSymbolTwo_def, sub_eq_add_neg, ← neg_one_smul ℂ Complex.hInftyCoord]
  convert (h1.add h2).smul (1 / 2 : ℂ) using 1
  ring

private lemma radialBoundaryValue_exampleSymbolTwo (t : UnitAddCircle) :
    Complex.radialBoundaryValue exampleSymbolTwo t = (1 - (AddCircle.toCircle t : ℂ)) / 2 :=
  (hasRadialBoundaryLimitAt_exampleSymbolTwo t).radialBoundaryValue_eq

private lemma norm_one_add_div_two_eq_one_iff {ζ : Circle} :
    ‖(1 + (ζ : ℂ)) / 2‖ = 1 ↔ ζ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have h2 : ‖1 + (ζ : ℂ)‖ = 2 := by
    rw [norm_div, Complex.norm_ofNat] at h
    linarith
  have hsq : Complex.normSq (1 + (ζ : ℂ)) = 4 := by
    rw [← Complex.sq_norm, h2]
    norm_num
  have hζ_sq : Complex.normSq (ζ : ℂ) = 1 := by
    rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  have hre : (ζ : ℂ).re = 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add] at hsq hζ_sq
    linarith
  have him : (ζ : ℂ).im = 0 := by
    simp only [Complex.normSq_apply] at hζ_sq
    nlinarith
  exact Subtype.ext (Complex.ext hre him)

private lemma norm_one_sub_div_two_eq_one_iff {ζ : Circle} :
    ‖(1 - (ζ : ℂ)) / 2‖ = 1 ↔ ζ = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hneg : ‖(1 + ((-ζ : Circle) : ℂ)) / 2‖ = 1 := by
    simpa only [Circle.coe_neg, sub_eq_add_neg] using h
  have heq : (-ζ : Circle) = 1 := norm_one_add_div_two_eq_one_iff.mp hneg
  exact neg_eq_iff_eq_neg.mp heq

/-- $b_1(z) = (1 + z)/2$ is not an inner function. -/
theorem not_isInnerElement_exampleSymbolOne : ¬ Complex.IsInnerElement exampleSymbolOne := by
  intro hin
  have hae : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue exampleSymbolOne t‖ = 1 := by
    filter_upwards [hin.2] with t ⟨L, hL, hnorm⟩
    rwa [hL.radialBoundaryValue_eq]
  have hae1 : ∀ᵐ t : UnitAddCircle ∂volume, AddCircle.toCircle t = 1 := by
    filter_upwards [hae] with t ht
    rw [radialBoundaryValue_exampleSymbolOne] at ht
    exact norm_one_add_div_two_eq_one_iff.mp ht
  have hzero : volume {t : UnitAddCircle | AddCircle.toCircle t ≠ 1} = 0 :=
    ae_iff.mp hae1
  have hopen : IsOpen {t : UnitAddCircle | AddCircle.toCircle t ≠ 1} :=
    isOpen_ne.preimage AddCircle.continuous_toCircle
  have hne : {t : UnitAddCircle | AddCircle.toCircle t ≠ 1}.Nonempty := by
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩
    have hval := congrArg Subtype.val h
    simp only [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Circle.coe_one] at hval
    have hexp : Complex.exp (↑(2 * Real.pi * (1 / 2 : ℝ)) * Complex.I) = -1 := by
      have : (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hexp] at hval
    norm_num at hval
  exact (hopen.measure_pos volume hne).ne' hzero

/-- $b_2(z) = (1 - z)/2$ is not an inner function. -/
theorem not_isInnerElement_exampleSymbolTwo : ¬ Complex.IsInnerElement exampleSymbolTwo := by
  intro hin
  have hae : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue exampleSymbolTwo t‖ = 1 := by
    filter_upwards [hin.2] with t ⟨L, hL, hnorm⟩
    rwa [hL.radialBoundaryValue_eq]
  have hae1 : ∀ᵐ t : UnitAddCircle ∂volume, AddCircle.toCircle t = -1 := by
    filter_upwards [hae] with t ht
    rw [radialBoundaryValue_exampleSymbolTwo] at ht
    exact norm_one_sub_div_two_eq_one_iff.mp ht
  have hzero : volume {t : UnitAddCircle | AddCircle.toCircle t ≠ -1} = 0 :=
    ae_iff.mp hae1
  have hopen : IsOpen {t : UnitAddCircle | AddCircle.toCircle t ≠ -1} :=
    isOpen_ne.preimage AddCircle.continuous_toCircle
  have hne : {t : UnitAddCircle | AddCircle.toCircle t ≠ -1}.Nonempty := by
    refine ⟨(0 : UnitAddCircle), fun h ↦ ?_⟩
    have hval := congrArg Subtype.val h
    simp only [Circle.coe_one, Circle.coe_neg] at hval
    norm_num at hval
  exact (hopen.measure_pos volume hne).ne' hzero

/-- $b_1(z) = (1 + z)/2$ is a non-extreme point of $H^\infty_1$. -/
theorem exampleSymbolOne_not_mem_extremePoints :
    exampleSymbolOne ∉ extremePoints ℝ
      (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) :=
  isRationalHInfty_exampleSymbolOne.not_mem_extremePoints_of_not_isInnerElement
    exampleSymbolOne_mem_closedBall not_isInnerElement_exampleSymbolOne

/-- $b_2(z) = (1 - z)/2$ is a non-extreme point of $H^\infty_1$. -/
theorem exampleSymbolTwo_not_mem_extremePoints :
    exampleSymbolTwo ∉ extremePoints ℝ
      (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) :=
  isRationalHInfty_exampleSymbolTwo.not_mem_extremePoints_of_not_isInnerElement
    exampleSymbolTwo_mem_closedBall not_isInnerElement_exampleSymbolTwo

private lemma unitAddCircle_measure_toCircle_eq_zero (ζ₀ : Circle) :
    volume {t : UnitAddCircle | AddCircle.toCircle t = ζ₀} = 0 := by
  have hsub : {t : UnitAddCircle | AddCircle.toCircle t = ζ₀}.Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦
    AddCircle.injective_toCircle one_ne_zero (ht₁.trans ht₂.symm)
  rcases hsub.eq_empty_or_singleton with hempty | ⟨t₀, ht₀⟩
  · rw [hempty, measure_empty]
  · rw [ht₀]
    have hmeas : MeasurableSet ({t₀} : Set UnitAddCircle) := measurableSet_singleton t₀
    rw [← (AddCircle.measurePreserving_mk 1 0).measure_preimage hmeas.nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Ioc]
    have hsubR :
        (((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' {t₀}) ∩ Ioc 0 (0 + 1)).Subsingleton := by
      rintro x ⟨hx, hxI⟩ y ⟨hy, hyI⟩
      rw [zero_add] at hxI hyI
      have hx' : (x : UnitAddCircle) = t₀ := hx
      have hy' : (y : UnitAddCircle) = t₀ := hy
      have hdiff : ((x - y : ℝ) : UnitAddCircle) = 0 := by
        change QuotientAddGroup.mk (x - y) = 0
        rw [QuotientAddGroup.mk_sub]
        change (x : UnitAddCircle) - (y : UnitAddCircle) = 0
        rw [hx', hy', sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hdiff
      obtain ⟨k, hk⟩ := hdiff
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk1 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by
        push_cast; linarith [hxI.1, hyI.2]
      have hk2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; linarith [hxI.2, hyI.1]
      have hk0 : k = 0 := by
        have h1' := Int.cast_lt.mp hk1
        have h2' := Int.cast_lt.mp hk2
        omega
      subst hk0
      simp only [Int.cast_zero] at hk
      linarith
    exact hsubR.measure_zero _

private lemma ne_mem_codiscreteWithin_sphere (w : ℂ) :
    {z : ℂ | z ≠ w} ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |1|) := by
  rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro z _
  refine ⟨Set.univ, univ_mem, (Set.finite_singleton w).subset fun y hy ↦ ?_⟩
  simp only [Set.univ_inter, Set.mem_sdiff, Set.mem_ofPred_eq, Decidable.not_not] at hy
  exact hy.2

/-- $b_1(z) = (1 + z)/2$ is an outer function in $H^\infty(\mathbb{D})$. -/
theorem isOuterElement_exampleSymbolOne : Complex.IsOuterElement exampleSymbolOne := by
  rw [Complex.isOuterElement_iff]
  have hae_ne : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.radialBoundaryValue exampleSymbolOne t ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (unitAddCircle_measure_toCircle_eq_zero (-1))
    simp only [Set.mem_ofPred_eq, not_not, radialBoundaryValue_exampleSymbolOne, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false] at ht
    exact Subtype.ext (eq_neg_of_add_eq_zero_right ht)
  let g : ℂ → ℂ := fun z ↦ (1 + z) / 2
  have hg_log : ∀ z : ℂ, z ≠ -1 →
      Real.log ‖g z‖ = Real.log (1 / 2) + Real.log ‖z - (-1 : ℂ)‖ := by
    intro z hz
    have h1z : ‖z - (-1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    have hnorm : ‖g z‖ = (1 / 2 : ℝ) * ‖z - (-1 : ℂ)‖ := by
      dsimp [g]
      rw [norm_div, Complex.norm_ofNat, sub_neg_eq_add, add_comm]
      ring
    rw [hnorm, Real.log_mul (by positivity) h1z]
  have hcod : (fun z ↦ Real.log ‖g z‖) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |1|)]
      fun z ↦ Real.log (1 / 2) + Real.log ‖z - (-1 : ℂ)‖ := by
    filter_upwards [ne_mem_codiscreteWithin_sphere (-1)] with z hz using hg_log z hz
  have hci : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 1 :=
    (circleIntegrable_congr_codiscreteWithin hcod).mpr
      ((circleIntegrable_const _ 0 1).add
        (circleIntegrable_log_norm_sub_const (c := 0) (r := 1) (a := -1)))
  have havg : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 1 = Real.log (1 / 2) := by
    rw [Real.circleAverage_congr_codiscreteWithin hcod (zero_ne_one' ℝ).symm, ← Pi.add_def,
      Real.circleAverage_add (circleIntegrable_const _ 0 1)
        (circleIntegrable_log_norm_sub_const (c := 0) (r := 1) (a := -1)),
      Real.circleAverage_const, circleAverage_log_norm_sub_const₁ (by norm_num), add_zero]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦
      Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖) volume 0 1 := by
    simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
  have hfun_eq :
      (fun t : UnitAddCircle ↦ Real.log ‖Complex.radialBoundaryValue exampleSymbolOne t‖) =
      fun t : UnitAddCircle ↦ Real.log ‖g (AddCircle.toCircle t : ℂ)‖ :=
    funext fun t ↦ by rw [radialBoundaryValue_exampleSymbolOne]
  have hint_unit : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue exampleSymbolOne t‖) volume := by
    rw [hfun_eq, ← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure
      (Real.measurable_log.comp (continuous_norm.comp
        ((continuous_const.add
          (continuous_subtype_val.comp AddCircle.continuous_toCircle)).div_const 2)).measurable
        ).aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    have hsub : (fun x : ℝ ↦ Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖) =
        fun x : ℝ ↦ Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖ := funext fun x ↦ by
      simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    change Integrable (fun x : ℝ ↦ Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖)
      (volume.restrict (Ioc 0 (0 + 1)))
    rw [zero_add, hsub]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  refine ⟨fun z ↦ ?_, Eventually.of_forall fun t ↦ ?_, hae_ne, hint_unit, ?_⟩
  · have hbz : exampleSymbolOne.1 z = (1 + (z : ℂ)) / 2 := by
      rw [← Complex.bcfZeroExtend_of_mem exampleSymbolOne.1 z.2, ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_exampleSymbolOne_of_mem z.2]
    rw [hbz]
    intro h0
    have h1 : (z : ℂ) = -1 := eq_neg_of_add_eq_zero_right (div_eq_zero_iff.mp h0 |>.resolve_right
      (by norm_num))
    have hz1 := mem_ball_zero_iff.mp z.2
    rw [h1, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  · exact ⟨_, hasRadialBoundaryLimitAt_exampleSymbolOne t⟩
  · have hb0 : exampleSymbolOne.1 ⟨0, mem_ball_self zero_lt_one⟩ = (1 : ℂ) / 2 := by
      rw [← Complex.bcfZeroExtend_of_mem exampleSymbolOne.1 (mem_ball_self zero_lt_one),
        ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_exampleSymbolOne_of_mem (mem_ball_self zero_lt_one)]
      ring
    rw [hb0, norm_div, norm_one, Complex.norm_ofNat, hfun_eq,
      ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    have hsub : ∀ x : ℝ, Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖ =
        Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖ := fun x ↦ by
      simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖g (circleMap 0 1 θ)‖)
      Real.two_pi_pos.ne', mul_zero, mul_one]
    simpa [Real.circleAverage_def] using havg.symm

/-- $b_2(z) = (1 - z)/2$ is an outer function in $H^\infty(\mathbb{D})$. -/
theorem isOuterElement_exampleSymbolTwo : Complex.IsOuterElement exampleSymbolTwo := by
  rw [Complex.isOuterElement_iff]
  have hae_ne : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.radialBoundaryValue exampleSymbolTwo t ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (unitAddCircle_measure_toCircle_eq_zero 1)
    simp only [Set.mem_ofPred_eq, not_not, radialBoundaryValue_exampleSymbolTwo, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false] at ht
    exact Subtype.ext (sub_eq_zero.mp ht).symm
  let g : ℂ → ℂ := fun z ↦ (1 - z) / 2
  have hg_log : ∀ z : ℂ, z ≠ 1 →
      Real.log ‖g z‖ = Real.log (1 / 2) + Real.log ‖z - (1 : ℂ)‖ := by
    intro z hz
    have h1z : ‖z - (1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    have hnorm : ‖g z‖ = (1 / 2 : ℝ) * ‖z - (1 : ℂ)‖ := by
      dsimp [g]
      rw [norm_div, Complex.norm_ofNat, norm_sub_rev]
      ring
    rw [hnorm, Real.log_mul (by positivity) h1z]
  have hcod : (fun z ↦ Real.log ‖g z‖) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |1|)]
      fun z ↦ Real.log (1 / 2) + Real.log ‖z - (1 : ℂ)‖ := by
    filter_upwards [ne_mem_codiscreteWithin_sphere 1] with z hz using hg_log z hz
  have hci : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 1 :=
    (circleIntegrable_congr_codiscreteWithin hcod).mpr
      ((circleIntegrable_const _ 0 1).add
        (circleIntegrable_log_norm_sub_const (c := 0) (r := 1) (a := 1)))
  have havg : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 1 = Real.log (1 / 2) := by
    rw [Real.circleAverage_congr_codiscreteWithin hcod (zero_ne_one' ℝ).symm, ← Pi.add_def,
      Real.circleAverage_add (circleIntegrable_const _ 0 1)
        (circleIntegrable_log_norm_sub_const (c := 0) (r := 1) (a := 1)),
      Real.circleAverage_const, circleAverage_log_norm_sub_const₁ (by norm_num), add_zero]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦
      Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖) volume 0 1 := by
    simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
  have hfun_eq :
      (fun t : UnitAddCircle ↦ Real.log ‖Complex.radialBoundaryValue exampleSymbolTwo t‖) =
      fun t : UnitAddCircle ↦ Real.log ‖g (AddCircle.toCircle t : ℂ)‖ :=
    funext fun t ↦ by rw [radialBoundaryValue_exampleSymbolTwo]
  have hint_unit : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue exampleSymbolTwo t‖) volume := by
    rw [hfun_eq, ← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure
      (Real.measurable_log.comp (continuous_norm.comp
        ((continuous_const.sub
          (continuous_subtype_val.comp AddCircle.continuous_toCircle)).div_const 2)).measurable
        ).aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    have hsub : (fun x : ℝ ↦ Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖) =
        fun x : ℝ ↦ Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖ := funext fun x ↦ by
      simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    change Integrable (fun x : ℝ ↦ Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖)
      (volume.restrict (Ioc 0 (0 + 1)))
    rw [zero_add, hsub]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  refine ⟨fun z ↦ ?_, Eventually.of_forall fun t ↦ ?_, hae_ne, hint_unit, ?_⟩
  · have hbz : exampleSymbolTwo.1 z = (1 - (z : ℂ)) / 2 := by
      rw [← Complex.bcfZeroExtend_of_mem exampleSymbolTwo.1 z.2, ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_exampleSymbolTwo_of_mem z.2]
    rw [hbz]
    intro h0
    have h1 : (z : ℂ) = 1 := (sub_eq_zero.mp (div_eq_zero_iff.mp h0 |>.resolve_right
      (by norm_num))).symm
    have hz1 := mem_ball_zero_iff.mp z.2
    rw [h1, norm_one] at hz1
    exact lt_irrefl 1 hz1
  · exact ⟨_, hasRadialBoundaryLimitAt_exampleSymbolTwo t⟩
  · have hb0 : exampleSymbolTwo.1 ⟨0, mem_ball_self zero_lt_one⟩ = (1 : ℂ) / 2 := by
      rw [← Complex.bcfZeroExtend_of_mem exampleSymbolTwo.1 (mem_ball_self zero_lt_one),
        ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_exampleSymbolTwo_of_mem (mem_ball_self zero_lt_one)]
      ring
    rw [hb0, norm_div, norm_one, Complex.norm_ofNat, hfun_eq,
      ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    have hsub : ∀ x : ℝ, Real.log ‖g ((AddCircle.toCircle (x : UnitAddCircle) : ℂ))‖ =
        Real.log ‖g (circleMap 0 1 (2 * Real.pi * x))‖ := fun x ↦ by
      simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖g (circleMap 0 1 θ)‖)
      Real.two_pi_pos.ne', mul_zero, mul_one]
    simpa [Real.circleAverage_def] using havg.symm

private lemma parallelogram_circle_boundary (t : UnitAddCircle) :
    ‖Complex.radialBoundaryValue exampleSymbolTwo t‖ ^ 2 +
      ‖Complex.radialBoundaryValue exampleSymbolOne t‖ ^ 2 = 1 := by
  rw [radialBoundaryValue_exampleSymbolTwo, radialBoundaryValue_exampleSymbolOne, norm_div,
    norm_div, Complex.norm_ofNat, div_pow, div_pow]
  have hpar := parallelogram_law_with_norm ℂ (1 : ℂ) (AddCircle.toCircle t : ℂ)
  rw [norm_one, Circle.norm_coe] at hpar
  linarith

/-- $(b_2, b_1)$ is a Pythagorean pair. -/
theorem isPythagoreanPair_two_one :
    Complex.IsPythagoreanPair exampleSymbolTwo exampleSymbolOne := by
  rw [Complex.isPythagoreanPair_iff]
  refine ⟨mem_closedBall_zero_iff.mp exampleSymbolTwo_mem_closedBall,
    mem_closedBall_zero_iff.mp exampleSymbolOne_mem_closedBall,
    isOuterElement_exampleSymbolTwo, ?_, ?_, Eventually.of_forall parallelogram_circle_boundary⟩
  · rw [evalHInftyDisc_exampleSymbolTwo_of_mem (mem_ball_self zero_lt_one)]
    norm_num
  · rw [evalHInftyDisc_exampleSymbolTwo_of_mem (mem_ball_self zero_lt_one)]
    norm_num

/-- $(b_1, b_2)$ is a Pythagorean pair. -/
theorem isPythagoreanPair_one_two :
    Complex.IsPythagoreanPair exampleSymbolOne exampleSymbolTwo := by
  rw [Complex.isPythagoreanPair_iff]
  refine ⟨mem_closedBall_zero_iff.mp exampleSymbolOne_mem_closedBall,
    mem_closedBall_zero_iff.mp exampleSymbolTwo_mem_closedBall,
    isOuterElement_exampleSymbolOne, ?_, ?_, Eventually.of_forall fun t ↦ ?_⟩
  · rw [evalHInftyDisc_exampleSymbolOne_of_mem (mem_ball_self zero_lt_one)]
    norm_num
  · rw [evalHInftyDisc_exampleSymbolOne_of_mem (mem_ball_self zero_lt_one)]
    norm_num
  · linarith [parallelogram_circle_boundary t]

end SymbolProperties

section BackwardShiftEquivalence

/-- Hyperbolic derivative of $\Phi_1(z) = b_1(z) / b_2(z) = (1 + z)/(1 - z)$ on $\mathbb{D}$:
$|\Phi_1'(z)| / (1 + |\Phi_1(z)|^2) = 1 / (1 + |z|^2)$. -/
theorem hyperbolicDeriv_pythagoreanRatio_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (pythagoreanRatio exampleSymbolTwo exampleSymbolOne) z‖ /
        (1 + ‖pythagoreanRatio exampleSymbolTwo exampleSymbolOne z‖ ^ 2) =
      1 / (1 + ‖z‖ ^ 2) := by
  have hz1 : 1 - z ≠ 0 := by
    intro h0
    have hzeq : z = 1 := sub_eq_zero.mp h0 |>.symm
    have hlt := mem_ball_zero_iff.mp hz
    rw [hzeq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hev : pythagoreanRatio exampleSymbolTwo exampleSymbolOne =ᶠ[𝓝 z]
      fun w ↦ (1 + w) / (1 - w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [pythagoreanRatio_apply, evalHInftyDisc_exampleSymbolOne_of_mem hw,
      evalHInftyDisc_exampleSymbolTwo_of_mem hw]
    field_simp
  have hderiv : deriv (pythagoreanRatio exampleSymbolTwo exampleSymbolOne) z =
      2 / (1 - z) ^ 2 := by
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add 1
    have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add 1
    rw [show (fun w : ℂ ↦ (1 + w) / (1 - w)) = (fun w : ℂ ↦ 1 + w) / (fun w : ℂ ↦ 1 - w) from rfl,
      (hd1.div hd2 hz1).deriv]
    ring
  rw [hderiv, hev.eq_of_nhds, norm_div, norm_pow, Complex.norm_ofNat, norm_div, div_pow]
  have h1z_pos : ‖1 - z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz1)
  have hpar := parallelogram_law_with_norm ℂ (1 : ℂ) z
  rw [norm_one] at hpar
  field_simp [h1z_pos]
  linarith

/-- Hyperbolic derivative of $\Phi_2(z) = b_2(z) / b_1(z) = (1 - z)/(1 + z)$ on $\mathbb{D}$:
$|\Phi_2'(z)| / (1 + |\Phi_2(z)|^2) = 1 / (1 + |z|^2)$. -/
theorem hyperbolicDeriv_pythagoreanRatio_two {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (pythagoreanRatio exampleSymbolOne exampleSymbolTwo) z‖ /
        (1 + ‖pythagoreanRatio exampleSymbolOne exampleSymbolTwo z‖ ^ 2) =
      1 / (1 + ‖z‖ ^ 2) := by
  have hz1 : 1 + z ≠ 0 := by
    intro h0
    have hzeq : z = -1 := eq_neg_of_add_eq_zero_right h0
    have hlt := mem_ball_zero_iff.mp hz
    rw [hzeq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hev : pythagoreanRatio exampleSymbolOne exampleSymbolTwo =ᶠ[𝓝 z]
      fun w ↦ (1 - w) / (1 + w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [pythagoreanRatio_apply, evalHInftyDisc_exampleSymbolOne_of_mem hw,
      evalHInftyDisc_exampleSymbolTwo_of_mem hw]
    field_simp
  have hderiv : deriv (pythagoreanRatio exampleSymbolOne exampleSymbolTwo) z =
      -2 / (1 + z) ^ 2 := by
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add 1
    have hd2 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add 1
    rw [show (fun w : ℂ ↦ (1 - w) / (1 + w)) = (fun w : ℂ ↦ 1 - w) / (fun w : ℂ ↦ 1 + w) from rfl,
      (hd1.div hd2 hz1).deriv]
    ring
  rw [hderiv, hev.eq_of_nhds, norm_div, norm_pow, norm_neg, Complex.norm_ofNat, norm_div, div_pow]
  have h1z_pos : ‖1 + z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz1)
  have hpar := parallelogram_law_with_norm ℂ (1 : ℂ) z
  rw [norm_one] at hpar
  field_simp [h1z_pos]
  linarith

/-- **Section 5 unitary equivalence $X_{b_1} \cong X_{b_2}$.** For $b_1(z) = (1 + z)/2$ and
$b_2(z) = (1 - z)/2$, the backward shifts $X_{b_1}$ and $X_{b_2}$ are unitarily equivalent. -/
theorem example_backwardShift_unitarilyEquivalent :
    (backwardShift exampleSymbolOne exampleSymbolOne_mem_closedBall).AreUnitarilyEquivalent
      (backwardShift exampleSymbolTwo exampleSymbolTwo_mem_closedBall) :=
  (thm_xb_unitary_equivalence
    exampleSymbolOne_mem_closedBall exampleSymbolOne_not_mem_extremePoints
    exampleSymbolTwo_mem_closedBall exampleSymbolTwo_not_mem_extremePoints
    isPythagoreanPair_two_one isPythagoreanPair_one_two).mpr fun _ hz ↦
    (hyperbolicDeriv_pythagoreanRatio_one hz).trans (hyperbolicDeriv_pythagoreanRatio_two hz).symm

end BackwardShiftEquivalence

section DistinctSpacesAndForwardShift

/-- The quotient $a_1(z) / a_2(z) = (1 - z) / (1 + z)$ does not belong to $H^\infty(\mathbb{D})$. -/
theorem example_pythagoreanRatio_not_hInfty :
    ¬ ∃ g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc g z * (1 + z) = 1 - z := by
  rintro ⟨g, hg⟩
  let M : ℝ := ‖g‖ + 1
  have hM : 0 < M := by positivity
  let r : ℝ := M / (M + 1)
  have hr0 : 0 < r := div_pos hM (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let z : ℂ := (-r : ℝ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    exact hr1
  have hrel := hg z hz
  have hnorm := congrArg norm hrel
  rw [norm_mul] at hnorm
  have h1z : ‖1 + z‖ = 1 - r := by
    have : 1 + z = ((1 - r : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
    rw [this, Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
  have h2z : ‖1 - z‖ = 1 + r := by
    have : 1 - z = ((1 + r : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
    rw [this, Complex.norm_of_nonneg (by linarith)]
  rw [h1z, h2z] at hnorm
  have hg_le : ‖Complex.evalHInftyDisc g z‖ ≤ M :=
    (Complex.norm_evalHInftyDisc_le g z).trans (by dsimp [M]; linarith)
  have hmul : ‖Complex.evalHInftyDisc g z‖ * (1 - r) ≤ M * (1 - r) :=
    mul_le_mul_of_nonneg_right hg_le (sub_nonneg.mpr hr1.le)
  have h1r : 1 - r = 1 / (M + 1) := by dsimp [r]; field_simp; ring
  have h1pr : 1 + r = (2 * M + 1) / (M + 1) := by dsimp [r]; field_simp; ring
  rw [hnorm, h1r, h1pr] at hmul
  have hM1 : 0 < M + 1 := by linarith
  have hmul2 := mul_le_mul_of_nonneg_right hmul hM1.le
  rw [div_mul_cancel₀ _ hM1.ne', mul_assoc, one_div, inv_mul_cancel₀ hM1.ne', mul_one] at hmul2
  linarith

/-- **Section 5 distinctness $\mathcal{H}(b_1) \neq \mathcal{H}(b_2)$.** The de Branges–Rovnyak
spaces $\mathcal{H}(b_1)$ and $\mathcal{H}(b_2)$ have distinct ranges in $H^2$. -/
theorem example_deBrangesRovnyakSpace_range_ne :
    Set.range (toHardy exampleSymbolOne) ≠ Set.range (toHardy exampleSymbolTwo) := by
  classical
  intro hrange
  let ι₁ := toHardy exampleSymbolOne
  let ι₂ := toHardy exampleSymbolTwo
  have hmem : ∀ x : DeBrangesRovnyakSpace exampleSymbolTwo,
      ∃ y : DeBrangesRovnyakSpace exampleSymbolOne, ι₁ y = ι₂ x := fun x ↦ by
    have hx : ι₂ x ∈ Set.range ι₁ := hrange ▸ ⟨x, rfl⟩
    exact hx
  let Tfun : DeBrangesRovnyakSpace exampleSymbolTwo → DeBrangesRovnyakSpace exampleSymbolOne :=
    fun x ↦ Classical.choose (hmem x)
  have hT_spec : ∀ x : DeBrangesRovnyakSpace exampleSymbolTwo, ι₁ (Tfun x) = ι₂ x :=
    fun x ↦ Classical.choose_spec (hmem x)
  let Tlin : DeBrangesRovnyakSpace exampleSymbolTwo →ₗ[ℂ] DeBrangesRovnyakSpace exampleSymbolOne :=
    { toFun := Tfun
      map_add' := fun x y ↦ injective_toHardy exampleSymbolOne <| by
        change ι₁ (Tfun (x + y)) = ι₁ (Tfun x + Tfun y)
        rw [hT_spec, map_add, map_add, hT_spec, hT_spec]
      map_smul' := fun c x ↦ injective_toHardy exampleSymbolOne <| by
        change ι₁ (Tfun (c • x)) = ι₁ (c • Tfun x)
        rw [hT_spec, map_smul, map_smul, hT_spec] }
  let Tclm : DeBrangesRovnyakSpace exampleSymbolTwo →L[ℂ] DeBrangesRovnyakSpace exampleSymbolOne :=
    ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun u x y hu hy ↦ by
      have h1 : Tendsto (fun n ↦ ι₁ (Tlin (u n))) atTop (𝓝 (ι₁ y)) :=
        ι₁.continuous.tendsto y |>.comp hy
      have h2 : Tendsto (fun n ↦ ι₂ (u n)) atTop (𝓝 (ι₂ x)) :=
        ι₂.continuous.tendsto x |>.comp hu
      simp_rw [show ∀ n, ι₁ (Tlin (u n)) = ι₂ (u n) from fun n ↦ hT_spec (u n)] at h1
      have hy_eq : ι₁ y = ι₁ (Tlin x) :=
        (tendsto_nhds_unique h1 h2).trans (hT_spec x).symm
      exact injective_toHardy exampleSymbolOne hy_eq
  have hTclm_apply : ∀ x : DeBrangesRovnyakSpace exampleSymbolTwo, Tclm x = Tfun x := fun x ↦
    congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph _) x
  let C : ℝ := ‖Tclm‖ + 1
  have hC : 0 < C := by positivity
  let r : ℝ := C / (C + 1)
  have hr0 : 0 < r := div_pos hC (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let ω : Metric.ball (0 : ℂ) 1 := ⟨(r : ℝ), by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1⟩
  have hTk : Tclm (cauchyKernel exampleSymbolTwo exampleSymbolTwo_mem_closedBall
      exampleSymbolTwo_not_mem_extremePoints ω) =
      cauchyKernel exampleSymbolOne exampleSymbolOne_mem_closedBall
        exampleSymbolOne_not_mem_extremePoints ω :=
    injective_toHardy exampleSymbolOne <| by
      rw [hTclm_apply]
      change ι₁ (Tfun _) = _
      rw [hT_spec, toHardy_cauchyKernel, toHardy_cauchyKernel]
  have hnorm_le :
      ‖cauchyKernel exampleSymbolOne exampleSymbolOne_mem_closedBall
          exampleSymbolOne_not_mem_extremePoints ω‖ ≤
        C * ‖cauchyKernel exampleSymbolTwo exampleSymbolTwo_mem_closedBall
          exampleSymbolTwo_not_mem_extremePoints ω‖ := by
    rw [← hTk]
    exact (Tclm.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith) (norm_nonneg _))
  have hsq_le :
      ‖cauchyKernel exampleSymbolOne exampleSymbolOne_mem_closedBall
          exampleSymbolOne_not_mem_extremePoints ω‖ ^ 2 ≤
        C ^ 2 * ‖cauchyKernel exampleSymbolTwo exampleSymbolTwo_mem_closedBall
          exampleSymbolTwo_not_mem_extremePoints ω‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rwa [mul_pow] at h1
  rw [norm_cauchyKernel_sq exampleSymbolOne exampleSymbolOne_mem_closedBall
        exampleSymbolOne_not_mem_extremePoints ω,
      norm_cauchyKernel_sq exampleSymbolTwo exampleSymbolTwo_mem_closedBall
        exampleSymbolTwo_not_mem_extremePoints ω] at hsq_le
  have hω_norm : ‖(ω : ℂ)‖ = r := Complex.norm_of_nonneg hr0.le
  have h1r2 : 0 < 1 - ‖(ω : ℂ)‖ ^ 2 := by rw [hω_norm]; nlinarith
  have ha1_ω : Complex.evalHInftyDisc (Complex.pythagoreanMate exampleSymbolOne) ω =
      ((1 - r : ℝ) : ℂ) / 2 := by
    rw [← Complex.eq_pythagoreanMate_of_isPythagoreanPair isPythagoreanPair_two_one,
      evalHInftyDisc_exampleSymbolTwo_of_mem ω.2]
    dsimp [ω]; push_cast; ring
  have ha2_ω : Complex.evalHInftyDisc (Complex.pythagoreanMate exampleSymbolTwo) ω =
      ((1 + r : ℝ) : ℂ) / 2 := by
    rw [← Complex.eq_pythagoreanMate_of_isPythagoreanPair isPythagoreanPair_one_two,
      evalHInftyDisc_exampleSymbolOne_of_mem ω.2]
    dsimp [ω]; push_cast; ring
  have hb1_ω : Complex.evalHInftyDisc exampleSymbolOne ω = ((1 + r : ℝ) : ℂ) / 2 := by
    rw [evalHInftyDisc_exampleSymbolOne_of_mem ω.2]
    dsimp [ω]; push_cast; ring
  have hb2_ω : Complex.evalHInftyDisc exampleSymbolTwo ω = ((1 - r : ℝ) : ℂ) / 2 := by
    rw [evalHInftyDisc_exampleSymbolTwo_of_mem ω.2]
    dsimp [ω]; push_cast; ring
  rw [hb1_ω, ha1_ω, hb2_ω, ha2_ω, norm_div, norm_div, Complex.norm_ofNat,
    Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)] at hsq_le
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr_pos : 0 < 1 + r := by linarith
  have hcleared : (1 + r) ^ 2 ≤ C ^ 2 * (1 - r) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsq_le h1r2.le
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h1r2.ne', mul_one,
      mul_assoc (C ^ 2), div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h1r2.ne', mul_one] at hmul
    have hmul2 : ((1 - r) ^ 2 * (1 + r) ^ 2) * (1 +
        ((1 + r) / 2) ^ 2 / ((1 - r) / 2) ^ 2) ≤
        ((1 - r) ^ 2 * (1 + r) ^ 2) * (C ^ 2 * (1 + ((1 - r) / 2) ^ 2 / ((1 + r) / 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have h1r_sq : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 h1r_pos.ne'
    have h1pr_sq : (1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 h1pr_pos.ne'
    field_simp [h1r_sq, h1pr_sq] at hmul2
    nlinarith
  have hlin : 1 + r ≤ C * (1 - r) := by nlinarith [mul_nonneg hC.le h1r_pos.le]
  have hr_eq1 : 1 - r = 1 / (C + 1) := by dsimp [r]; field_simp; ring
  have hr_eq2 : 1 + r = (2 * C + 1) / (C + 1) := by dsimp [r]; field_simp; ring
  rw [hr_eq1, hr_eq2] at hlin
  have hC1 : 0 < C + 1 := by linarith
  have hlin2 := mul_le_mul_of_nonneg_right hlin hC1.le
  rw [div_mul_cancel₀ _ hC1.ne', mul_assoc, one_div, inv_mul_cancel₀ hC1.ne', mul_one] at hlin2
  linarith

/-- $b_1(z) = (1 + z)/2$ has a Carathéodory angular derivative at $\zeta \in \mathbb{T}$ if and
only if $\zeta = 1$. -/
theorem exampleSymbolOne_hasAngularDerivativeAt_iff (ζ : Circle) :
    Complex.HasAngularDerivativeAt exampleSymbolOne ζ ↔ ζ = 1 := by
  rw [Complex.IsRationalHInfty.hasAngularDerivativeAt_iff
    (p₀ := Polynomial.C (1 / 2 : ℂ) * (1 + Polynomial.X))
    (q₀ := 1)
    (fun _ _ ↦ by simp only [Polynomial.eval_one, ne_eq, one_ne_zero, not_false_eq_true])
    (fun z hz ↦ by
      rw [evalHInftyDisc_exampleSymbolOne_of_mem hz]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, div_one]
      ring) ζ]
  have heval : (Polynomial.C (1 / 2 : ℂ) * (1 + Polynomial.X)).eval (ζ : ℂ) /
      (1 : ℂ[X]).eval (ζ : ℂ) = (1 + (ζ : ℂ)) / 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, div_one]
    ring
  rw [heval]
  exact norm_one_add_div_two_eq_one_iff

/-- $b_2(z) = (1 - z)/2$ has a Carathéodory angular derivative at $\zeta \in \mathbb{T}$ if and
only if $\zeta = -1$. -/
theorem exampleSymbolTwo_hasAngularDerivativeAt_iff (ζ : Circle) :
    Complex.HasAngularDerivativeAt exampleSymbolTwo ζ ↔ ζ = -1 := by
  rw [Complex.IsRationalHInfty.hasAngularDerivativeAt_iff
    (p₀ := Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X))
    (q₀ := 1)
    (fun _ _ ↦ by simp only [Polynomial.eval_one, ne_eq, one_ne_zero, not_false_eq_true])
    (fun z hz ↦ by
      rw [evalHInftyDisc_exampleSymbolTwo_of_mem hz]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, div_one]
      ring) ζ]
  have heval : (Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X)).eval (ζ : ℂ) /
      (1 : ℂ[X]).eval (ζ : ℂ) = (1 - (ζ : ℂ)) / 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, div_one]
    ring
  rw [heval]
  exact norm_one_sub_div_two_eq_one_iff

/-- **Section 5 non-equivalence $S_{b_1} \not\cong S_{b_2}$.** By Theorem 4.1 (`thm_cor_adc`),
since $b_1$ has an angular derivative at $1$ whereas $b_2$ does not, $S_{b_1}$ and $S_{b_2}$ are
not unitarily equivalent. -/
theorem example_forwardShift_not_unitarilyEquivalent :
    ¬ (forwardShift exampleSymbolOne exampleSymbolOne_mem_closedBall
        exampleSymbolOne_not_mem_extremePoints).AreUnitarilyEquivalent
      (forwardShift exampleSymbolTwo exampleSymbolTwo_mem_closedBall
        exampleSymbolTwo_not_mem_extremePoints) := by
  intro hue
  have hsets := thm_cor_adc
    exampleSymbolOne_mem_closedBall exampleSymbolTwo_mem_closedBall
    isRationalHInfty_exampleSymbolOne isRationalHInfty_exampleSymbolTwo
    not_isInnerElement_exampleSymbolOne not_isInnerElement_exampleSymbolTwo hue
  have h1 : Complex.HasAngularDerivativeAt exampleSymbolOne 1 :=
    (exampleSymbolOne_hasAngularDerivativeAt_iff 1).mpr rfl
  have h2 : Complex.HasAngularDerivativeAt exampleSymbolTwo 1 := by
    have hmem : (1 : Circle) ∈ {ζ : Circle | Complex.HasAngularDerivativeAt exampleSymbolTwo ζ} :=
      hsets ▸ h1
    exact hmem
  have heq : (1 : Circle) = -1 := (exampleSymbolTwo_hasAngularDerivativeAt_iff 1).mp h2
  have hval := congrArg Subtype.val heq
  simp only [Circle.coe_one, Circle.coe_neg] at hval
  norm_num at hval

end DistinctSpacesAndForwardShift

end Papers.arxiv_2504_04068
