module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16660.FunctionSpaces
public import Papers.arxiv_2501_16660.SurfaceEnergyMatrix

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Conservative Weak Formulation and Structure Preservation (`arXiv:2501.16660v1`)

This module formalizes continuous curve geometric functionals (`curveLength`, `arclengthParam`,
`enclosedArea`, `freeEnergy`), curve-weighted $L^2$ inner products and Frenet fields (`curveInner`,
`curveInnerVec`, `curveAngle`, `curveTangent`, `curveNormal`, `arclengthDeriv`,
`arclengthDerivVec`, `IsImmersedCurve`), conservative weak formulation and strong-to-weak
integration-by-parts derivation (`IsWeakSolutionAt`, `IsWeakSolution`,
`weak_deduce_first_ofContDiff`, `weak_deduce_second_ofContDiff`, `isWeakSolutionAt_ofContDiff`),
and variational time derivatives, enclosed-area conservation, and total free-energy dissipation
(`hasDerivAt_enclosedArea`, `hasDerivAt_freeEnergy`, `enclosedArea_eq_initial`,
`antitoneOn_freeEnergy`, `area_conservation_and_energy_dissipation`) for two-dimensional
anisotropic surface diffusion on `PeriodicH1` and `PeriodicH1Vec` (`arXiv:2501.16660v1`,
Sections 1 and 2.2–2.3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_16660.curveLength`, `Papers.arxiv_2501_16660.arclengthParam`,
  `Papers.arxiv_2501_16660.enclosedArea`, `Papers.arxiv_2501_16660.freeEnergy`: continuous
  geometric functionals.
* `Papers.arxiv_2501_16660.curveInner`, `Papers.arxiv_2501_16660.curveInnerVec`,
  `Papers.arxiv_2501_16660.curveAngle`, `Papers.arxiv_2501_16660.curveTangent`,
  `Papers.arxiv_2501_16660.curveNormal`, `Papers.arxiv_2501_16660.arclengthDeriv`,
  `Papers.arxiv_2501_16660.arclengthDerivVec`, `Papers.arxiv_2501_16660.IsImmersedCurve`,
  `Papers.arxiv_2501_16660.curveInner_eval_arclengthDeriv_eq_enclosedArea`: curve-weighted $L^2$
  inner products, Frenet fields, arc-length derivatives, and regular immersion predicate.
* `Papers.arxiv_2501_16660.IsWeakSolutionAt`, `Papers.arxiv_2501_16660.IsWeakSolution`,
  `Papers.arxiv_2501_16660.weak_deduce_first_ofContDiff`,
  `Papers.arxiv_2501_16660.weak_deduce_second_ofContDiff`,
  `Papers.arxiv_2501_16660.isWeakSolutionAt_ofContDiff`: weak formulation and strong-to-weak
  derivation.
* `Papers.arxiv_2501_16660.hasDerivAt_enclosedArea`,
  `Papers.arxiv_2501_16660.hasDerivAt_freeEnergy`,
  `Papers.arxiv_2501_16660.hasDerivAt_enclosedArea_of_isWeakSolutionAt`,
  `Papers.arxiv_2501_16660.hasDerivAt_freeEnergy_of_isWeakSolutionAt`,
  `Papers.arxiv_2501_16660.enclosedArea_eq_initial`,
  `Papers.arxiv_2501_16660.antitoneOn_freeEnergy`,
  `Papers.arxiv_2501_16660.area_conservation_and_energy_dissipation`: exact variational
  derivatives, area conservation, and free-energy dissipation.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\eqref{eqn:tot free energy}`: `Papers.arxiv_2501_16660.freeEnergy`,
  `Papers.arxiv_2501_16660.freeEnergy_const_one_eq_curveLength`
* `\eqref{eqn:conservative form}`: `Papers.arxiv_2501_16660.curveLength`,
  `Papers.arxiv_2501_16660.arclengthParam`, `Papers.arxiv_2501_16660.monotoneOn_arclengthParam`,
  `Papers.arxiv_2501_16660.ae_hasDerivAt_arclengthParam`
* `\eqref{eqn:weak deduce 1}`, `\eqref{eqn:weak deduce 2}`:
  `Papers.arxiv_2501_16660.weak_deduce_first_ofContDiff`,
  `Papers.arxiv_2501_16660.weak_deduce_second_ofContDiff`,
  `Papers.arxiv_2501_16660.isWeakSolutionAt_ofContDiff`
* `\eqref{eqn:weak formulation}`, `\eqref{eqn:weak formulation a}`,
  `\eqref{eqn:weak formulation b}`: `Papers.arxiv_2501_16660.curveInner`,
  `Papers.arxiv_2501_16660.curveInnerVec`, `Papers.arxiv_2501_16660.IsWeakSolutionAt`,
  `Papers.arxiv_2501_16660.IsWeakSolution`
* `\label{prop:area conser. energy dissip.}`: `Papers.arxiv_2501_16660.enclosedArea`,
  `Papers.arxiv_2501_16660.curveInner_eval_arclengthDeriv_eq_enclosedArea`,
  `Papers.arxiv_2501_16660.hasDerivAt_enclosedArea`,
  `Papers.arxiv_2501_16660.hasDerivAt_freeEnergy`,
  `Papers.arxiv_2501_16660.hasDerivAt_enclosedArea_of_isWeakSolutionAt`,
  `Papers.arxiv_2501_16660.hasDerivAt_freeEnergy_of_isWeakSolutionAt`,
  `Papers.arxiv_2501_16660.enclosedArea_eq_initial`,
  `Papers.arxiv_2501_16660.antitoneOn_freeEnergy`,
  `Papers.arxiv_2501_16660.area_conservation_and_energy_dissipation`
-/

public section

namespace Papers.arxiv_2501_16660

open Asymptotics Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Measurability, Smoothness, and Integrability Helpers -/

private noncomputable abbrev unitIooMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure unitIooMeasure := ⟨by simp [unitIooMeasure]⟩

private lemma ae_restrict_Icc_of_Ioo {P : ℝ → Prop} (h : ∀ᵐ ρ ∂unitIooMeasure, P ρ) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), P ρ := by
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private lemma intervalIntegral_zero_one_eq_integral_unitIoo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = ∫ ρ, f ρ ∂unitIooMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_congr_ae_unitIoo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (h : f =ᵐ[unitIooMeasure] g) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = ∫ ρ in (0 : ℝ)..1, g ρ := by
  rw [intervalIntegral_zero_one_eq_integral_unitIoo, intervalIntegral_zero_one_eq_integral_unitIoo]
  exact MeasureTheory.integral_congr_ae h

private lemma integral_zero_of_ae {f : ℝ → ℝ} (h : ∀ᵐ ρ ∂unitIooMeasure, f ρ = 0) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = 0 :=
  (intervalIntegral_congr_ae_unitIoo h).trans intervalIntegral.integral_zero

private lemma contDiff_one_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (_root_.deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private lemma contDiff_unitTangent : ContDiff ℝ 1 unitTangent := by
  have heq : unitTangent = fun θ : ℝ ↦
      Real.cos θ • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    funext θ; ext i; fin_cases i <;> simp
  rw [heq]; fun_prop

private lemma contDiff_unitNormal : ContDiff ℝ 1 unitNormal := by
  have heq : unitNormal = fun θ : ℝ ↦
      (-Real.sin θ) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.cos θ • (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    funext θ; ext i; fin_cases i <;> simp
  rw [heq]; fun_prop

private noncomputable def surfaceEnergyFlux (γ : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ θ • unitTangent θ + _root_.deriv γ θ • unitNormal θ

private lemma contDiff_surfaceEnergyFlux {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) :
    ContDiff ℝ 1 (surfaceEnergyFlux γ) :=
  ((hγ.of_le one_le_two).smul contDiff_unitTangent).add
    ((contDiff_one_deriv_of_two hγ).smul contDiff_unitNormal)

private lemma periodic_surfaceEnergyFlux {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (surfaceEnergyFlux γ) (2 * Real.pi) := fun θ ↦ by
  simp only [surfaceEnergyFlux, hper θ, hper.deriv θ, periodic_unitTangent θ, periodic_unitNormal θ]

private noncomputable def euclideanFin2ToComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) +
    Complex.I • Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)

private lemma euclideanFin2ToComplexCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2ToComplexCLM v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [euclideanFin2ToComplexCLM]

/-- `vecAngle` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_vecAngle : Measurable vecAngle := by
  have heq : vecAngle = fun v ↦ Complex.arg (euclideanFin2ToComplexCLM v) := by
    funext v; rw [vecAngle_def, euclideanFin2ToComplexCLM_apply]
  rw [heq]; exact Complex.measurable_arg.comp euclideanFin2ToComplexCLM.continuous.measurable

/-- `vecAngle v` always lies in `[-π, π]`. -/
theorem vecAngle_mem_Icc (v : EuclideanSpace ℝ (Fin 2)) :
    vecAngle v ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [vecAngle_def]; exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

private def periodicH1VecToH1 (X : PeriodicH1Vec) (i : Fin 2) : H1Unit := (X i).1

private noncomputable def h1VecDeriv (U : Fin 2 → H1Unit) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[H1Unit.deriv (U 0) ρ, H1Unit.deriv (U 1) ρ]

private lemma periodicH1Vec_deriv_eq_h1VecDeriv (X : PeriodicH1Vec) :
    PeriodicH1Vec.deriv X = h1VecDeriv (periodicH1VecToH1 X) := by
  funext ρ; ext i; fin_cases i <;> simp [h1VecDeriv, periodicH1VecToH1, PeriodicH1.deriv_apply]

private lemma integrable_h1VecDeriv (U : Fin 2 → H1Unit) :
    Integrable (h1VecDeriv U) unitIooMeasure := by
  have heq : h1VecDeriv U = fun ρ ↦
      H1Unit.deriv (U 0) ρ • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        H1Unit.deriv (U 1) ρ • (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    funext ρ; ext i; fin_cases i <;> simp [h1VecDeriv]
  rw [heq]; exact ((H1Unit.integrableOn_deriv (U 0)).smul_const _).add
    ((H1Unit.integrableOn_deriv (U 1)).smul_const _)

private lemma bdd_of_continuous_comp_vecAngle {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin 2), |γ (vecAngle v)| ≤ C := by
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp hγ).continuousOn
  exact ⟨|γ x₀|, abs_nonneg _, fun v ↦ hx₀ (vecAngle_mem_Icc v)⟩

private lemma integrable_freeEnergy_h1Vec {γ : ℝ → ℝ} (hγ : Continuous γ) (U : Fin 2 → H1Unit) :
    Integrable (fun ρ ↦ γ (vecAngle (h1VecDeriv U ρ)) * ‖h1VecDeriv U ρ‖) unitIooMeasure := by
  obtain ⟨C, _, hC⟩ := bdd_of_continuous_comp_vecAngle hγ
  have hmeas_coef : AEStronglyMeasurable (fun ρ ↦ γ (vecAngle (h1VecDeriv U ρ))) unitIooMeasure :=
    ((hγ.measurable.comp measurable_vecAngle).comp_aemeasurable
      (integrable_h1VecDeriv U).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact Integrable.bdd_mul (integrable_h1VecDeriv U).norm hmeas_coef
    (Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hC _)

/-- Universal planar identity `‖v‖ • unitNormal (vecAngle v) = -perpVec v` for all `v`. -/
theorem norm_smul_unitNormal_vecAngle (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ • unitNormal (vecAngle v) = -perpVec v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [unitNormal_vecAngle hv, smul_neg, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]

/-! ### 2. Continuous Curve Geometric Functionals on `PeriodicH1Vec` -/

/-- Total length `L(X) = ∫_0^1 ‖∂_ρ X(ρ)‖ dρ` of a closed curve `X : PeriodicH1Vec`. -/
noncomputable def curveLength (X : PeriodicH1Vec) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, ‖PeriodicH1Vec.deriv X ρ‖
/-- Definitional expansion of `curveLength`. -/
theorem curveLength_def (X : PeriodicH1Vec) :
    curveLength X = ∫ ρ in (0 : ℝ)..1, ‖PeriodicH1Vec.deriv X ρ‖ := by rfl
/-- Total curve length is always nonnegative. -/
theorem curveLength_nonneg (X : PeriodicH1Vec) : 0 ≤ curveLength X :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
@[simp, grind =] theorem curveLength_const (v : EuclideanSpace ℝ (Fin 2)) :
    curveLength (PeriodicH1Vec.const v) = 0 :=
  integral_zero_of_ae ((PeriodicH1Vec.deriv_const_ae v).mono fun ρ hρ ↦ by simp [hρ])
@[simp, grind =] theorem curveLength_zero : curveLength 0 = 0 :=
  integral_zero_of_ae (PeriodicH1Vec.deriv_zero_ae.mono fun ρ hρ ↦ by simp [hρ])

/-- The arc-length parameter `s(ρ) = ∫_0^ρ ‖∂_ρ X(q)‖ dq` along `X : PeriodicH1Vec`. -/
noncomputable def arclengthParam (X : PeriodicH1Vec) (ρ : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..ρ, ‖PeriodicH1Vec.deriv X q‖
/-- Definitional expansion of `arclengthParam`. -/
theorem arclengthParam_def (X : PeriodicH1Vec) (ρ : ℝ) :
    arclengthParam X ρ = ∫ q in (0 : ℝ)..ρ, ‖PeriodicH1Vec.deriv X q‖ := by rfl
@[simp, grind =] theorem arclengthParam_zero (X : PeriodicH1Vec) : arclengthParam X 0 = 0 := by
  simp [arclengthParam_def]
/-- At `ρ = 1`, `arclengthParam X 1` equals `curveLength X`. -/
theorem arclengthParam_one_eq_curveLength (X : PeriodicH1Vec) :
    arclengthParam X 1 = curveLength X := by rfl

/-- `arclengthParam X` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_arclengthParam (X : PeriodicH1Vec) :
    MonotoneOn (arclengthParam X) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hnonneg : 0 ≤ ∫ q in a..b, ‖PeriodicH1Vec.deriv X q‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  rw [arclengthParam_def, arclengthParam_def, ← intervalIntegral.integral_add_adjacent_intervals
    (PeriodicH1Vec.intervalIntegrable_deriv X h0 ha).norm
    (PeriodicH1Vec.intervalIntegrable_deriv X ha hb).norm]; linarith

/-- Almost everywhere on `(0, 1)`, `arclengthParam X` has derivative `‖PeriodicH1Vec.deriv X ρ‖`. -/
theorem ae_hasDerivAt_arclengthParam (X : PeriodicH1Vec) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (arclengthParam X) ‖PeriodicH1Vec.deriv X ρ‖ ρ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hint := (PeriodicH1Vec.intervalIntegrable_deriv X h0 h1).norm
  rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
  filter_upwards [hint.ae_hasDerivAt_integral] with ρ hρ hmem
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  exact hρ (hu ▸ Set.Ioo_subset_Icc_self hmem) 0 (hu ▸ h0)

/-- Signed area `A_c(X) = ∫_0^1 y(ρ) ∂_ρ x(ρ) dρ` enclosed by `X = (x, y)^T : PeriodicH1Vec`. -/
noncomputable def enclosedArea (X : PeriodicH1Vec) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, PeriodicH1.eval (X 1) ρ * PeriodicH1.deriv (X 0) ρ

/-- Definitional expansion of `enclosedArea`. -/
theorem enclosedArea_def (X : PeriodicH1Vec) :
    enclosedArea X = ∫ ρ in (0 : ℝ)..1, PeriodicH1.eval (X 1) ρ * PeriodicH1.deriv (X 0) ρ := by rfl

@[simp, grind =] theorem enclosedArea_const (v : EuclideanSpace ℝ (Fin 2)) :
    enclosedArea (PeriodicH1Vec.const v) = 0 := by
  rw [enclosedArea_def, PeriodicH1Vec.const_def]
  exact integral_zero_of_ae ((PeriodicH1.deriv_const_ae (v 0)).mono fun ρ hρ ↦ by simp [hρ])

@[simp, grind =] theorem enclosedArea_zero : enclosedArea 0 = 0 :=
  integral_zero_of_ae (PeriodicH1.deriv_zero_ae.mono fun ρ hρ ↦ by simp [hρ])

/-- Periodic integration-by-parts form `A_c(X) = -∫_0^1 ∂_ρ y(ρ) x(ρ) dρ` of `enclosedArea`. -/
theorem enclosedArea_eq_neg_integral (X : PeriodicH1Vec) :
    enclosedArea X = -∫ ρ in (0 : ℝ)..1, PeriodicH1.deriv (X 1) ρ * PeriodicH1.eval (X 0) ρ :=
  PeriodicH1.integral_eval_mul_deriv_eq_neg (X 1) (X 0)

/-- Green's-theorem representation `A_c(X) = (1 / 2) ∫_0^1 ⟪-(∂_ρ X)^⊥, X⟫ dρ`. -/
theorem enclosedArea_eq_half_integral (X : PeriodicH1Vec) :
    enclosedArea X = (1 / 2 : ℝ) *
      ∫ ρ in (0 : ℝ)..1, ⟪-perpVec (PeriodicH1Vec.deriv X ρ), PeriodicH1Vec.eval X ρ⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have heq : (fun ρ ↦ ⟪-perpVec (PeriodicH1Vec.deriv X ρ), PeriodicH1Vec.eval X ρ⟫_ℝ) =
      fun ρ ↦ PeriodicH1.eval (X 1) ρ * PeriodicH1.deriv (X 0) ρ -
        PeriodicH1.deriv (X 1) ρ * PeriodicH1.eval (X 0) ρ := by
    funext ρ; rw [inner_neg_perpVec]
    simp only [PeriodicH1Vec.deriv_apply, PeriodicH1Vec.eval_apply, mul_comm]
  rw [heq, intervalIntegral.integral_sub
      (PeriodicH1.intervalIntegrable_eval_mul_deriv (X 1) (X 0) h0 h1)
      (PeriodicH1.intervalIntegrable_deriv_mul_eval (X 1) (X 0) h0 h1),
    ← enclosedArea_def, sub_eq_add_neg, ← enclosedArea_eq_neg_integral]; ring

/-- Total anisotropic free energy `W_c(X) = ∫_0^1 γ(vecAngle (∂_ρ X(ρ))) ‖∂_ρ X(ρ)‖ dρ`. -/
noncomputable def freeEnergy (γ : ℝ → ℝ) (X : PeriodicH1Vec) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, γ (vecAngle (PeriodicH1Vec.deriv X ρ)) * ‖PeriodicH1Vec.deriv X ρ‖

/-- Definitional expansion of `freeEnergy`. -/
theorem freeEnergy_def (γ : ℝ → ℝ) (X : PeriodicH1Vec) :
    freeEnergy γ X =
      ∫ ρ in (0 : ℝ)..1, γ (vecAngle (PeriodicH1Vec.deriv X ρ)) * ‖PeriodicH1Vec.deriv X ρ‖ := by
  rfl

/-- Isotropic benchmark: for `γ ≡ 1`, `freeEnergy (fun _ ↦ 1) X` equals `curveLength X`. -/
@[simp, grind =] theorem freeEnergy_const_one_eq_curveLength (X : PeriodicH1Vec) :
    freeEnergy (fun _ ↦ 1) X = curveLength X := by simp [freeEnergy_def, curveLength_def]

@[simp, grind =] theorem freeEnergy_const (γ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    freeEnergy γ (PeriodicH1Vec.const v) = 0 :=
  integral_zero_of_ae ((PeriodicH1Vec.deriv_const_ae v).mono fun ρ hρ ↦ by simp [hρ])

/-- When `γ` is pointwise nonnegative, `freeEnergy γ X` is nonnegative for every `X`. -/
theorem freeEnergy_nonneg {γ : ℝ → ℝ} (hγ : ∀ θ : ℝ, 0 ≤ γ θ) (X : PeriodicH1Vec) :
    0 ≤ freeEnergy γ X :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (hγ _) (norm_nonneg _)

/-- For continuous `γ`, the integrand of `freeEnergy γ X` is interval integrable on `0..1`. -/
theorem intervalIntegrable_freeEnergy {γ : ℝ → ℝ} (hγ : Continuous γ) (X : PeriodicH1Vec) :
    IntervalIntegrable
      (fun ρ ↦ γ (vecAngle (PeriodicH1Vec.deriv X ρ)) * ‖PeriodicH1Vec.deriv X ρ‖)
      MeasureTheory.volume 0 1 := by
  rw [periodicH1Vec_deriv_eq_h1VecDeriv X]
  exact intervalIntegrable_of_integrableOn_unitIoo (integrable_freeEnergy_h1Vec hγ _)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-! ### 3. Curve-Weighted $L^2$ Inner Products, Frenet Fields, and Immersion -/

/-- Scalar curve-weighted $L^2$ inner product `(u, v)_Γ = ∫_0^1 u(ρ) v(ρ) ‖∂_ρ X(ρ)‖ dρ`. -/
noncomputable def curveInner (X : PeriodicH1Vec) (u v : ℝ → ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, u ρ * v ρ * ‖PeriodicH1Vec.deriv X ρ‖
/-- Definitional expansion of `curveInner`. -/
theorem curveInner_def (X : PeriodicH1Vec) (u v : ℝ → ℝ) :
    curveInner X u v = ∫ ρ in (0 : ℝ)..1, u ρ * v ρ * ‖PeriodicH1Vec.deriv X ρ‖ := by rfl
/-- Symmetry of `curveInner`. -/
theorem curveInner_comm (X : PeriodicH1Vec) (u v : ℝ → ℝ) :
    curveInner X u v = curveInner X v u := by simp only [curveInner_def]; congr 1; ext ρ; ring
/-- Nonnegativity `(u, u)_Γ ≥ 0` of the scalar curve-weighted self-inner product. -/
theorem curveInner_self_nonneg (X : PeriodicH1Vec) (u : ℝ → ℝ) : 0 ≤ curveInner X u u :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg (mul_self_nonneg _) (norm_nonneg _)
@[simp, grind =] theorem curveInner_zero_left (X : PeriodicH1Vec) (v : ℝ → ℝ) :
    curveInner X (fun _ ↦ 0) v = 0 := by simp [curveInner_def]
@[simp, grind =] theorem curveInner_zero_right (X : PeriodicH1Vec) (u : ℝ → ℝ) :
    curveInner X u (fun _ ↦ 0) = 0 := by simp [curveInner_def]

/-- Vector curve-weighted $L^2$ inner product `(U, V)_Γ = ∫_0^1 ⟪U(ρ), V(ρ)⟫ ‖∂_ρ X(ρ)‖ dρ`. -/
noncomputable def curveInnerVec (X : PeriodicH1Vec) (U V : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, ⟪U ρ, V ρ⟫_ℝ * ‖PeriodicH1Vec.deriv X ρ‖
/-- Definitional expansion of `curveInnerVec`. -/
theorem curveInnerVec_def (X : PeriodicH1Vec) (U V : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveInnerVec X U V = ∫ ρ in (0 : ℝ)..1, ⟪U ρ, V ρ⟫_ℝ * ‖PeriodicH1Vec.deriv X ρ‖ := by rfl
/-- Symmetry of `curveInnerVec`. -/
theorem curveInnerVec_comm (X : PeriodicH1Vec) (U V : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveInnerVec X U V = curveInnerVec X V U := by
  simp only [curveInnerVec_def]; congr 1; ext ρ; rw [real_inner_comm]
/-- Nonnegativity `(U, U)_Γ ≥ 0` of the vector curve-weighted self-inner product. -/
theorem curveInnerVec_self_nonneg (X : PeriodicH1Vec) (U : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ curveInnerVec X U U :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg real_inner_self_nonneg (norm_nonneg _)
@[simp, grind =] theorem curveInnerVec_zero_left (X : PeriodicH1Vec)
    (V : ℝ → EuclideanSpace ℝ (Fin 2)) : curveInnerVec X (fun _ ↦ 0) V = 0 := by
  simp [curveInnerVec_def]
@[simp, grind =] theorem curveInnerVec_zero_right (X : PeriodicH1Vec)
    (U : ℝ → EuclideanSpace ℝ (Fin 2)) : curveInnerVec X U (fun _ ↦ 0) = 0 := by
  simp [curveInnerVec_def]

/-- Pointwise inclination angle `θ(ρ) = vecAngle (∂_ρ X(ρ))` along `X : PeriodicH1Vec`. -/
noncomputable def curveAngle (X : PeriodicH1Vec) (ρ : ℝ) : ℝ := vecAngle (PeriodicH1Vec.deriv X ρ)
/-- Definitional expansion of `curveAngle`. -/
theorem curveAngle_def (X : PeriodicH1Vec) (ρ : ℝ) :
    curveAngle X ρ = vecAngle (PeriodicH1Vec.deriv X ρ) := by rfl

/-- Pointwise unit tangent vector `τ(ρ) = unitTangent (curveAngle X ρ)` along `X`. -/
noncomputable def curveTangent (X : PeriodicH1Vec) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitTangent (curveAngle X ρ)
/-- Definitional expansion of `curveTangent`. -/
theorem curveTangent_def (X : PeriodicH1Vec) (ρ : ℝ) :
    curveTangent X ρ = unitTangent (curveAngle X ρ) := by rfl
@[simp, grind =] theorem norm_curveTangent (X : PeriodicH1Vec) (ρ : ℝ) : ‖curveTangent X ρ‖ = 1 :=
  norm_unitTangent (curveAngle X ρ)

/-- Pointwise outward unit normal vector `n(ρ) = unitNormal (curveAngle X ρ)` along `X`. -/
noncomputable def curveNormal (X : PeriodicH1Vec) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitNormal (curveAngle X ρ)
/-- Definitional expansion of `curveNormal`. -/
theorem curveNormal_def (X : PeriodicH1Vec) (ρ : ℝ) :
    curveNormal X ρ = unitNormal (curveAngle X ρ) := by rfl
@[simp, grind =] theorem norm_curveNormal (X : PeriodicH1Vec) (ρ : ℝ) : ‖curveNormal X ρ‖ = 1 :=
  norm_unitNormal (curveAngle X ρ)
/-- Universal weighted normal identity `‖∂_ρ X(ρ)‖ • curveNormal X ρ = -perpVec (∂_ρ X(ρ))`. -/
theorem norm_deriv_smul_curveNormal (X : PeriodicH1Vec) (ρ : ℝ) :
    ‖PeriodicH1Vec.deriv X ρ‖ • curveNormal X ρ = -perpVec (PeriodicH1Vec.deriv X ρ) :=
  norm_smul_unitNormal_vecAngle (PeriodicH1Vec.deriv X ρ)

/-- Scalar arc-length weak derivative `∂_s u(ρ) = ∂_ρ u(ρ) / ‖∂_ρ X(ρ)‖` along `X`. -/
noncomputable def arclengthDeriv (X : PeriodicH1Vec) (u : PeriodicH1) (ρ : ℝ) : ℝ :=
  PeriodicH1.deriv u ρ / ‖PeriodicH1Vec.deriv X ρ‖
/-- Definitional expansion of `arclengthDeriv`. -/
theorem arclengthDeriv_def (X : PeriodicH1Vec) (u : PeriodicH1) (ρ : ℝ) :
    arclengthDeriv X u ρ = PeriodicH1.deriv u ρ / ‖PeriodicH1Vec.deriv X ρ‖ := by rfl

/-- Vector arc-length weak derivative `∂_s W(ρ) = ‖∂_ρ X(ρ)‖⁻¹ • ∂_ρ W(ρ)` along `X`. -/
noncomputable def arclengthDerivVec (X W : PeriodicH1Vec) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (‖PeriodicH1Vec.deriv X ρ‖)⁻¹ • PeriodicH1Vec.deriv W ρ
/-- Definitional expansion of `arclengthDerivVec`. -/
theorem arclengthDerivVec_def (X W : PeriodicH1Vec) (ρ : ℝ) :
    arclengthDerivVec X W ρ = (‖PeriodicH1Vec.deriv X ρ‖)⁻¹ • PeriodicH1Vec.deriv W ρ := by rfl
@[simp, grind =] theorem arclengthDerivVec_apply (X W : PeriodicH1Vec) (ρ : ℝ) (i : Fin 2) :
    arclengthDerivVec X W ρ i = arclengthDeriv X (W i) ρ := by
  rw [arclengthDerivVec_def, arclengthDeriv_def, PiLp.smul_apply, PeriodicH1Vec.deriv_apply,
    smul_eq_mul, inv_mul_eq_div]
/-- Wherever `∂_ρ X(ρ) ≠ 0`, `arclengthDerivVec X X ρ` coincides with `curveTangent X ρ`. -/
theorem arclengthDerivVec_self_eq_curveTangent {X : PeriodicH1Vec} {ρ : ℝ}
    (h : PeriodicH1Vec.deriv X ρ ≠ 0) : arclengthDerivVec X X ρ = curveTangent X ρ := by
  rw [curveTangent_def, curveAngle_def, unitTangent_vecAngle h, arclengthDerivVec_def]

/-- Uniform a.e. regular immersion condition: `∃ c > 0, c ≤ ‖∂_ρ X(ρ)‖` a.e. on `(0, 1)`. -/
def IsImmersedCurve (X : PeriodicH1Vec) : Prop :=
  ∃ c > 0, ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), c ≤ ‖PeriodicH1Vec.deriv X ρ‖
@[simp, grind =] theorem isImmersedCurve_iff (X : PeriodicH1Vec) :
    IsImmersedCurve X ↔ ∃ c > 0,
      ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), c ≤ ‖PeriodicH1Vec.deriv X ρ‖ := by
  rfl
/-- Along an immersed curve, `∂_ρ X(ρ) ≠ 0` almost everywhere on `(0, 1)`. -/
theorem ae_deriv_ne_zero_of_isImmersedCurve {X : PeriodicH1Vec} (hX : IsImmersedCurve X) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), PeriodicH1Vec.deriv X ρ ≠ 0 := by
  obtain ⟨c, hc, hae⟩ := hX; exact hae.mono fun _ hρ ↦ norm_ne_zero_iff.mp (hc.trans_le hρ).ne'

/-- Every immersed curve has strictly positive total length `0 < curveLength X`. -/
theorem curveLength_pos_of_isImmersedCurve {X : PeriodicH1Vec} (hX : IsImmersedCurve X) :
    0 < curveLength X := by
  obtain ⟨c, hc, hae⟩ := hX
  have hle := intervalIntegral.integral_mono_ae_restrict zero_le_one
    (intervalIntegrable_const (c := c))
    (PeriodicH1Vec.intervalIntegrable_deriv X
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)).norm
    (ae_restrict_Icc_of_Ioo hae)
  have hconst : (∫ _ in (0 : ℝ)..1, c) = c := by simp
  rw [hconst, ← curveLength_def] at hle; exact hc.trans_le hle

/-- Every immersed curve has strictly positive total free energy `0 < freeEnergy γ X` for any
continuous strictly positive surface energy density `γ`. -/
theorem freeEnergy_pos_of_isImmersedCurve {γ : ℝ → ℝ} {X : PeriodicH1Vec}
    (hcont : Continuous γ) (hpos : ∀ θ : ℝ, 0 < γ θ) (hX : IsImmersedCurve X) :
    0 < freeEnergy γ X := by
  obtain ⟨c, hc, hae⟩ := hX
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  obtain ⟨θ₀, _, hθ₀⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hm : 0 < γ θ₀ := hpos θ₀
  have hbound : ∀ᵐ ρ ∂unitIooMeasure,
      γ θ₀ * c ≤ γ (vecAngle (PeriodicH1Vec.deriv X ρ)) * ‖PeriodicH1Vec.deriv X ρ‖ :=
    hae.mono fun _ hρ ↦
      mul_le_mul (hθ₀ (vecAngle_mem_Icc _)) hρ hc.le (hm.le.trans (hθ₀ (vecAngle_mem_Icc _)))
  have hle := intervalIntegral.integral_mono_ae_restrict zero_le_one
    intervalIntegrable_const (intervalIntegrable_freeEnergy hcont X) (ae_restrict_Icc_of_Ioo hbound)
  have hconst : (∫ _ in (0 : ℝ)..1, γ θ₀ * c) = γ θ₀ * c := by simp
  rw [hconst, ← freeEnergy_def] at hle; exact (mul_pos hm hc).trans_le hle

/-- Any `C¹` closed planar curve `g` with `g 0 = g 1` and nowhere-vanishing derivative on `[0, 1]`
lifts via `PeriodicH1Vec.ofContDiff` to an `IsImmersedCurve`. -/
theorem isImmersedCurve_ofContDiff {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hg : ContDiff ℝ 1 g) (hper : g 0 = g 1)
    (hreg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, _root_.deriv g ρ ≠ 0) :
    IsImmersedCurve (PeriodicH1Vec.ofContDiff hg hper) := by
  have hcont_norm : Continuous (fun ρ ↦ ‖_root_.deriv g ρ‖) :=
    continuous_norm.comp (hg.continuous_deriv le_rfl)
  obtain ⟨ρ₀, hρ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont_norm.continuousOn
  refine ⟨‖_root_.deriv g ρ₀‖, norm_pos_iff.mpr (hreg ρ₀ hρ₀), ?_⟩
  filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae hg hper,
    ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hderiv hmem
  rw [hderiv]; exact hmin (Set.Ioo_subset_Icc_self hmem)

/-- For any immersed curve `X`, the arc-length integral `(y, ∂_s x)_Γ` coincides with
`enclosedArea X`. -/
theorem curveInner_eval_arclengthDeriv_eq_enclosedArea {X : PeriodicH1Vec}
    (hX : IsImmersedCurve X) :
    curveInner X (PeriodicH1.eval (X 1)) (arclengthDeriv X (X 0)) = enclosedArea X := by
  rw [curveInner_def, enclosedArea_def]
  apply intervalIntegral_congr_ae_unitIoo
  filter_upwards [ae_deriv_ne_zero_of_isImmersedCurve hX] with ρ hne
  have hnorm_ne : ‖PeriodicH1Vec.deriv X ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [arclengthDeriv_def]; field_simp [hnorm_ne]

/-! ### 4. Conservative Weak Formulation and Strong-to-Weak Derivation -/

/-- Instantaneous conservative weak formulation at curve state `X`, velocity `Xt`, and weighted
curvature `μ` against all periodic $H^1$ scalar and vector test functions. -/
def IsWeakSolutionAt (γ k : ℝ → ℝ) (X Xt : PeriodicH1Vec) (μ : PeriodicH1) : Prop :=
  IsImmersedCurve X ∧
    (∀ φ : PeriodicH1,
      curveInner X (fun ρ ↦ ⟪curveNormal X ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ) (PeriodicH1.eval φ) +
        curveInner X (arclengthDeriv X μ) (arclengthDeriv X φ) = 0) ∧
    (∀ W : PeriodicH1Vec,
      curveInnerVec X (fun ρ ↦ PeriodicH1.eval μ ρ • curveNormal X ρ) (PeriodicH1Vec.eval W) -
        curveInnerVec X
          (fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ))
          (arclengthDerivVec X W) = 0)

@[simp, grind =] theorem isWeakSolutionAt_iff (γ k : ℝ → ℝ) (X Xt : PeriodicH1Vec)
    (μ : PeriodicH1) :
    IsWeakSolutionAt γ k X Xt μ ↔
      IsImmersedCurve X ∧
        (∀ φ : PeriodicH1,
          curveInner X (fun ρ ↦ ⟪curveNormal X ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ) (PeriodicH1.eval φ) +
            curveInner X (arclengthDeriv X μ) (arclengthDeriv X φ) = 0) ∧
        (∀ W : PeriodicH1Vec,
          curveInnerVec X (fun ρ ↦ PeriodicH1.eval μ ρ • curveNormal X ρ) (PeriodicH1Vec.eval W) -
            curveInnerVec X
              (fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ))
              (arclengthDerivVec X W) = 0) := by rfl

/-- Time-dependent weak solution `(X, μ)` of anisotropic surface diffusion on `[0, ∞)`: `X` is
differentiable at every `t ≥ 0` and `(X t, deriv X t, μ t)` satisfies `IsWeakSolutionAt γ k`. -/
def IsWeakSolution (γ k : ℝ → ℝ) (X : ℝ → PeriodicH1Vec) (μ : ℝ → PeriodicH1) : Prop :=
  ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ X t ∧ IsWeakSolutionAt γ k (X t) (_root_.deriv X t) (μ t)

@[simp, grind =] theorem isWeakSolution_iff (γ k : ℝ → ℝ) (X : ℝ → PeriodicH1Vec)
    (μ : ℝ → PeriodicH1) :
    IsWeakSolution γ k X μ ↔ ∀ t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ X t ∧ IsWeakSolutionAt γ k (X t) (_root_.deriv X t) (μ t) := by rfl

private lemma deriv_ne_zero_of_periodic_one {X₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic X₀ 1)
    (hreg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, _root_.deriv X₀ ρ ≠ 0) (ρ : ℝ) : _root_.deriv X₀ ρ ≠ 0 := by
  obtain ⟨q, hq_mem, hq_eq⟩ := hper.deriv.exists_mem_Ico zero_lt_one ρ 0
  exact hq_eq ▸ hreg q ⟨hq_mem.1, by linarith [hq_mem.2]⟩

private lemma contDiffAt_norm_euclideanFin2 {n : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ≠ 0) :
    ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) v₀ := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = Real.sqrt (p0 v ^ 2 + p1 v ^ 2) := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p0, p1, Real.norm_eq_abs, sq_abs]
  have hpos : p0 v₀ ^ 2 + p1 v₀ ^ 2 ≠ 0 := fun hzero ↦
    hv₀ (norm_eq_zero.mp (by rw [hsq v₀, hzero, Real.sqrt_zero]))
  rw [funext hsq]
  exact ContDiffAt.sqrt ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).contDiffAt hpos

private lemma contDiffAt_vecAngle_of_mem_slitPlane {n : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hslit : euclideanFin2ToComplexCLM v₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ n vecAngle v₀ := by
  have heq : vecAngle = fun v ↦ Complex.imCLM (Complex.log (euclideanFin2ToComplexCLM v)) := by
    funext v; rw [vecAngle_def, euclideanFin2ToComplexCLM_apply]; exact (Complex.log_im _).symm
  rw [heq]; exact Complex.imCLM.contDiff.contDiffAt.comp v₀
    (((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp v₀
      euclideanFin2ToComplexCLM.contDiff.contDiffAt)

private lemma contDiffAt_periodic_comp_vecAngle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : ℝ → F} {n : WithTop ℕ∞} (hG : ContDiff ℝ n G)
    (hper : Function.Periodic G (2 * Real.pi)) {v₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ≠ 0) :
    ContDiffAt ℝ n (fun v ↦ G (vecAngle v)) v₀ := by
  by_cases hslit : euclideanFin2ToComplexCLM v₀ ∈ Complex.slitPlane
  · exact hG.contDiffAt.comp v₀ (contDiffAt_vecAngle_of_mem_slitPlane hslit)
  · have hneg_slit : euclideanFin2ToComplexCLM (-v₀) ∈ Complex.slitPlane := by
      rw [euclideanFin2ToComplexCLM_apply, Complex.mem_slitPlane_iff] at hslit ⊢; push Not at hslit
      have hv0_ne : v₀ 0 ≠ 0 := fun h0 ↦ hv₀ (by ext i; fin_cases i <;> [exact h0; exact hslit.2])
      exact Or.inl (by simp [lt_of_le_of_ne hslit.1 hv0_ne])
    have hnhds : {v : EuclideanSpace ℝ (Fin 2) |
        euclideanFin2ToComplexCLM (-v) ∈ Complex.slitPlane} ∈ 𝓝 v₀ :=
      (Complex.isOpen_slitPlane.preimage
        (euclideanFin2ToComplexCLM.continuous.comp continuous_neg)).mem_nhds hneg_slit
    have hang := (contDiffAt_vecAngle_of_mem_slitPlane (n := n) hneg_slit).comp v₀
      contDiff_neg.contDiffAt
    refine (hG.contDiffAt.comp v₀
      (hang.add (contDiffAt_const (c := Real.pi)))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with v hv_mem
    have hv_ne : v ≠ 0 := neg_ne_zero.mp fun h0 ↦ Complex.slitPlane_ne_zero hv_mem (by simp [h0])
    have hv_tan : v = ‖v‖ • unitTangent (vecAngle (-v) + Real.pi) := by
      rw [unitTangent_add_pi, smul_neg, ← norm_neg v, norm_smul_unitTangent_vecAngle, neg_neg]
    exact periodic_apply_vecAngle_of_pos_smul hper (norm_pos_iff.mpr hv_ne) hv_tan

/-- First integration-by-parts deduction: any `1`-periodic `C²` immersed curve `X₀`, `C¹` closed
velocity `Vt` (`Vt 0 = Vt 1`), and `1`-periodic `C²` scalar `μ₀` satisfying `⟪n, Vt⟫ - ∂_s² μ₀ = 0`
on `[0, 1]` satisfy the first variational equation of `IsWeakSolutionAt` against all `φ`. -/
theorem weak_deduce_first_ofContDiff {X₀ Vt : ℝ → EuclideanSpace ℝ (Fin 2)} {μ₀ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ 2 X₀) (hper_X₀ : Function.Periodic X₀ 1)
    (hreg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, _root_.deriv X₀ ρ ≠ 0)
    (hVt : ContDiff ℝ 1 Vt) (hper_Vt : Vt 0 = Vt 1)
    (hμ₀ : ContDiff ℝ 2 μ₀) (hper_μ₀ : Function.Periodic μ₀ 1)
    (hstrong₁ : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      ⟪unitNormal (vecAngle (_root_.deriv X₀ ρ)), Vt ρ⟫_ℝ -
        _root_.deriv (fun r ↦ _root_.deriv μ₀ r / ‖_root_.deriv X₀ r‖) ρ /
          ‖_root_.deriv X₀ ρ‖ = 0)
    (φ : PeriodicH1) :
    let X := PeriodicH1Vec.ofContDiff (hX₀.of_le one_le_two)
      ((hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1)))
    let Xt := PeriodicH1Vec.ofContDiff hVt hper_Vt
    let μ := PeriodicH1.ofContDiff (hμ₀.of_le one_le_two)
      ((hper_μ₀ 0).symm.trans (congrArg μ₀ (zero_add 1)))
    curveInner X (fun ρ ↦ ⟪curveNormal X ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ) (PeriodicH1.eval φ) +
      curveInner X (arclengthDeriv X μ) (arclengthDeriv X φ) = 0 := by
  intro X Xt μ
  have hX₀_per := (hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1))
  have hμ₀_per := (hper_μ₀ 0).symm.trans (congrArg μ₀ (zero_add 1))
  have hdX_ne : ∀ ρ : ℝ, _root_.deriv X₀ ρ ≠ 0 := deriv_ne_zero_of_periodic_one hper_X₀ hreg
  have hdX_c1 : ContDiff ℝ 1 (_root_.deriv X₀) := contDiff_one_deriv_of_two hX₀
  have hnorm_c1 : ContDiff ℝ 1 (fun r ↦ ‖_root_.deriv X₀ r‖) :=
    contDiff_iff_contDiffAt.mpr fun r ↦
      (contDiffAt_norm_euclideanFin2 (hdX_ne r)).comp r hdX_c1.contDiffAt
  let q : ℝ → ℝ := fun r ↦ _root_.deriv μ₀ r / ‖_root_.deriv X₀ r‖
  have hq_c1 : ContDiff ℝ 1 q :=
    (contDiff_one_deriv_of_two hμ₀).div hnorm_c1 fun r ↦ norm_ne_zero_iff.mpr (hdX_ne r)
  have hq_per : q 0 = q 1 := by
    dsimp only [q]
    have hdμ_eq : _root_.deriv μ₀ 0 = _root_.deriv μ₀ 1 := by simpa using (hper_μ₀.deriv 0).symm
    have hdX_eq : _root_.deriv X₀ 0 = _root_.deriv X₀ 1 := by simpa using (hper_X₀.deriv 0).symm
    rw [hdμ_eq, hdX_eq]
  let qH1 : PeriodicH1 := PeriodicH1.ofContDiff hq_c1 hq_per
  have hterm2 : curveInner X (arclengthDeriv X μ) (arclengthDeriv X φ) =
      ∫ ρ in (0 : ℝ)..1, PeriodicH1.eval qH1 ρ * PeriodicH1.deriv φ ρ := by
    rw [curveInner_def]; apply intervalIntegral_congr_ae_unitIoo
    filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae (hX₀.of_le one_le_two) hX₀_per,
      PeriodicH1.deriv_ofContDiff_ae (hμ₀.of_le one_le_two) hμ₀_per,
      ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hdX hdμ hmem
    have hne : ‖_root_.deriv X₀ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (hdX_ne ρ)
    rw [arclengthDeriv_def, arclengthDeriv_def, hdX, hdμ,
      PeriodicH1.eval_ofContDiff hq_c1 hq_per (Set.Ioo_subset_Icc_self hmem)]
    dsimp only [q]; field_simp [hne]
  have hterm1 : curveInner X (fun ρ ↦ ⟪curveNormal X ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ)
      (PeriodicH1.eval φ) = ∫ ρ in (0 : ℝ)..1, PeriodicH1.deriv qH1 ρ * PeriodicH1.eval φ ρ := by
    rw [curveInner_def]; apply intervalIntegral_congr_ae_unitIoo
    filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae (hX₀.of_le one_le_two) hX₀_per,
      PeriodicH1.deriv_ofContDiff_ae hq_c1 hq_per,
      ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hdX hdq hmem
    have hIcc : ρ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hmem
    have hne : ‖_root_.deriv X₀ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (hdX_ne ρ)
    have hmul : ⟪unitNormal (vecAngle (_root_.deriv X₀ ρ)), Vt ρ⟫_ℝ * ‖_root_.deriv X₀ ρ‖ =
        _root_.deriv q ρ := by rw [sub_eq_zero.mp (hstrong₁ ρ hIcc), div_mul_cancel₀ _ hne]
    rw [curveNormal_def, curveAngle_def, hdX, PeriodicH1Vec.eval_ofContDiff hVt hper_Vt hIcc,
      hdq, ← hmul]; ring
  rw [hterm1, hterm2, PeriodicH1.integral_eval_mul_deriv_eq_neg qH1 φ, add_neg_cancel]

/-- Second integration-by-parts deduction: for any `2π`-periodic `C²` surface energy density `γ`,
arbitrary `k : ℝ → ℝ`, `1`-periodic `C²` immersed curve `X₀`, and closed `C¹` scalar `μ₀`
satisfying `μ₀ n + ∂_s(Ẑ_k(θ) ∂_s X₀) = 0` on `[0, 1]`, `(X, μ)` satisfies the second variational
equation of `IsWeakSolutionAt` against all `W : PeriodicH1Vec`. -/
theorem weak_deduce_second_ofContDiff {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper_γ : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    {X₀ : ℝ → EuclideanSpace ℝ (Fin 2)} {μ₀ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ 2 X₀) (hper_X₀ : Function.Periodic X₀ 1)
    (hreg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, _root_.deriv X₀ ρ ≠ 0)
    (hμ₀ : ContDiff ℝ 1 μ₀) (hper_μ₀ : μ₀ 0 = μ₀ 1)
    (hstrong₂ : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      μ₀ ρ • unitNormal (vecAngle (_root_.deriv X₀ ρ)) +
        (‖_root_.deriv X₀ ρ‖)⁻¹ • _root_.deriv (fun r ↦
          surfaceEnergyLin γ k (vecAngle (_root_.deriv X₀ r))
            ((‖_root_.deriv X₀ r‖)⁻¹ • _root_.deriv X₀ r)) ρ = 0)
    (W : PeriodicH1Vec) :
    let X := PeriodicH1Vec.ofContDiff (hX₀.of_le one_le_two)
      ((hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1)))
    let μ := PeriodicH1.ofContDiff hμ₀ hper_μ₀
    curveInnerVec X (fun ρ ↦ PeriodicH1.eval μ ρ • curveNormal X ρ) (PeriodicH1Vec.eval W) -
      curveInnerVec X
        (fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ))
        (arclengthDerivVec X W) = 0 := by
  intro X μ
  have hX₀_per := (hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1))
  have hdX_ne : ∀ ρ : ℝ, _root_.deriv X₀ ρ ≠ 0 := deriv_ne_zero_of_periodic_one hper_X₀ hreg
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦
    surfaceEnergyLin γ k (vecAngle (_root_.deriv X₀ r))
      ((‖_root_.deriv X₀ r‖)⁻¹ • _root_.deriv X₀ r)
  have hF_eq : F = fun r ↦ surfaceEnergyFlux γ (vecAngle (_root_.deriv X₀ r)) := by
    funext r; dsimp only [F, surfaceEnergyFlux]
    rw [← unitTangent_vecAngle (hdX_ne r), surfaceEnergyLin_unitTangent]
  have hdX_c1 : ContDiff ℝ 1 (_root_.deriv X₀) := contDiff_one_deriv_of_two hX₀
  have hF_c1 : ContDiff ℝ 1 F := by
    rw [hF_eq, contDiff_iff_contDiffAt]
    exact fun r ↦ (contDiffAt_periodic_comp_vecAngle (contDiff_surfaceEnergyFlux hγ)
      (periodic_surfaceEnergyFlux hper_γ) (hdX_ne r)).comp r hdX_c1.contDiffAt
  have hF_per : F 0 = F 1 := by
    dsimp only [F]
    have hdX_eq : _root_.deriv X₀ 0 = _root_.deriv X₀ 1 := by simpa using (hper_X₀.deriv 0).symm
    rw [hdX_eq]
  let FH1 : PeriodicH1Vec := PeriodicH1Vec.ofContDiff hF_c1 hF_per
  have hterm2 : curveInnerVec X
      (fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ))
      (arclengthDerivVec X W) =
        ∫ ρ in (0 : ℝ)..1, ⟪PeriodicH1Vec.eval FH1 ρ, PeriodicH1Vec.deriv W ρ⟫_ℝ := by
    rw [curveInnerVec_def]; apply intervalIntegral_congr_ae_unitIoo
    filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae (hX₀.of_le one_le_two) hX₀_per,
      ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hdX hmem
    have hne : ‖_root_.deriv X₀ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (hdX_ne ρ)
    rw [curveAngle_def, arclengthDerivVec_def, arclengthDerivVec_def, hdX,
      PeriodicH1Vec.eval_ofContDiff hF_c1 hF_per (Set.Ioo_subset_Icc_self hmem),
      real_inner_smul_right]
    dsimp only [F]; field_simp [hne]
  have hterm1 : curveInnerVec X (fun ρ ↦ PeriodicH1.eval μ ρ • curveNormal X ρ)
      (PeriodicH1Vec.eval W) =
        -∫ ρ in (0 : ℝ)..1, ⟪PeriodicH1Vec.deriv FH1 ρ, PeriodicH1Vec.eval W ρ⟫_ℝ := by
    rw [curveInnerVec_def, ← intervalIntegral.integral_neg]
    apply intervalIntegral_congr_ae_unitIoo
    filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae (hX₀.of_le one_le_two) hX₀_per,
      PeriodicH1Vec.deriv_ofContDiff_ae hF_c1 hF_per,
      ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hdX hdF hmem
    have hIcc : ρ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hmem
    have hne : ‖_root_.deriv X₀ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (hdX_ne ρ)
    have hs := eq_neg_of_add_eq_zero_left (hstrong₂ ρ hIcc)
    have hvec : ‖_root_.deriv X₀ ρ‖ • (μ₀ ρ • unitNormal (vecAngle (_root_.deriv X₀ ρ))) =
        -_root_.deriv F ρ := by
      have hsmul := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖_root_.deriv X₀ ρ‖ • v) hs
      simpa only [F, smul_neg, smul_inv_smul₀ hne] using hsmul
    rw [curveNormal_def, curveAngle_def, hdX, PeriodicH1.eval_ofContDiff hμ₀ hper_μ₀ hIcc, hdF,
      ← inner_neg_left, ← hvec, smul_smul, real_inner_smul_left, real_inner_smul_left]; ring
  rw [hterm1, hterm2, PeriodicH1Vec.integral_inner_eval_deriv_eq_neg FH1 W, sub_self]

/-- Complete strong-to-weak consistency theorem: any `1`-periodic `C²` immersed curve `X₀`, `C¹`
closed velocity `Vt`, and `1`-periodic `C²` weighted curvature `μ₀` satisfying both strong
conservative equations on `[0, 1]` lift via `ofContDiff` to a solution of `IsWeakSolutionAt`. -/
theorem isWeakSolutionAt_ofContDiff {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper_γ : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    {X₀ Vt : ℝ → EuclideanSpace ℝ (Fin 2)} {μ₀ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ 2 X₀) (hper_X₀ : Function.Periodic X₀ 1)
    (hreg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, _root_.deriv X₀ ρ ≠ 0)
    (hVt : ContDiff ℝ 1 Vt) (hper_Vt : Vt 0 = Vt 1)
    (hμ₀ : ContDiff ℝ 2 μ₀) (hper_μ₀ : Function.Periodic μ₀ 1)
    (hstrong₁ : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      ⟪unitNormal (vecAngle (_root_.deriv X₀ ρ)), Vt ρ⟫_ℝ -
        _root_.deriv (fun r ↦ _root_.deriv μ₀ r / ‖_root_.deriv X₀ r‖) ρ /
          ‖_root_.deriv X₀ ρ‖ = 0)
    (hstrong₂ : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      μ₀ ρ • unitNormal (vecAngle (_root_.deriv X₀ ρ)) +
        (‖_root_.deriv X₀ ρ‖)⁻¹ • _root_.deriv (fun r ↦
          surfaceEnergyLin γ k (vecAngle (_root_.deriv X₀ r))
            ((‖_root_.deriv X₀ r‖)⁻¹ • _root_.deriv X₀ r)) ρ = 0) :
    IsWeakSolutionAt γ k
      (PeriodicH1Vec.ofContDiff (hX₀.of_le one_le_two)
        ((hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1))))
      (PeriodicH1Vec.ofContDiff hVt hper_Vt)
      (PeriodicH1.ofContDiff (hμ₀.of_le one_le_two)
        ((hper_μ₀ 0).symm.trans (congrArg μ₀ (zero_add 1)))) :=
  ⟨isImmersedCurve_ofContDiff (hX₀.of_le one_le_two)
      ((hper_X₀ 0).symm.trans (congrArg X₀ (zero_add 1))) hreg,
    weak_deduce_first_ofContDiff hX₀ hper_X₀ hreg hVt hper_Vt hμ₀ hper_μ₀ hstrong₁,
    weak_deduce_second_ofContDiff hγ hper_γ k hX₀ hper_X₀ hreg (hμ₀.of_le one_le_two)
      ((hper_μ₀ 0).symm.trans (congrArg μ₀ (zero_add 1))) hstrong₂⟩

/-! ### 5. Variational Differentiability, Area Conservation, and Free-Energy Dissipation -/

private lemma hasDerivAt_periodicH1VecToH1 {X : ℝ → PeriodicH1Vec} {Xt : PeriodicH1Vec} {t : ℝ}
    (hX : HasDerivAt X Xt t) :
    HasDerivAt (fun s ↦ periodicH1VecToH1 (X s)) (periodicH1VecToH1 Xt) t := by
  have hc : Continuous periodicH1VecToH1 :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have ht := (hc.tendsto' 0 0 rfl).comp hX.hasFDerivAt.isLittleOTVS.tendsto_inv_smul
  have heq : (periodicH1VecToH1 ∘ fun x : ℝ ↦ (x - t)⁻¹ •
      (X x - X t - (ContinuousLinearMap.toSpanSingleton ℝ Xt) (x - t))) =
      fun x : ℝ ↦ (x - t)⁻¹ • (periodicH1VecToH1 (X x) - periodicH1VecToH1 (X t) -
        (ContinuousLinearMap.toSpanSingleton ℝ (periodicH1VecToH1 Xt)) (x - t)) := by
    funext x; ext i; rfl
  rw [heq] at ht
  exact hasFDerivAt_iff_isLittleOTVS.mpr <| (isLittleOTVS_iff_tendsto_inv_smul
    (Eventually.of_forall fun x hx ↦ by simp [sub_eq_zero.mp hx])).mpr ht

private noncomputable def h1VecValCLM (i : Fin 2) :
    (Fin 2 → H1Unit) →L[ℝ] MeasureTheory.Lp ℝ 2 unitIooMeasure :=
  (TauCeti.W1p.valueL : H1Unit →L[ℝ] MeasureTheory.Lp ℝ 2 unitIooMeasure).comp
    (ContinuousLinearMap.proj (R := ℝ) i)

private noncomputable def h1VecGradCLM (i : Fin 2) :
    (Fin 2 → H1Unit) →L[ℝ] MeasureTheory.Lp ℝ 2 unitIooMeasure :=
  (TauCeti.W1p.gradientL : H1Unit →L[ℝ] MeasureTheory.Lp ℝ 2 unitIooMeasure).comp
    (ContinuousLinearMap.proj (R := ℝ) i)

private lemma inner_h1VecValCLM_gradCLM_eq (Y Z : PeriodicH1Vec) (i j : Fin 2) :
    ⟪h1VecValCLM i (periodicH1VecToH1 Y), h1VecGradCLM j (periodicH1VecToH1 Z)⟫_ℝ =
      ∫ ρ in (0 : ℝ)..1, PeriodicH1.eval (Y i) ρ * PeriodicH1.deriv (Z j) ρ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral_zero_one_eq_integral_unitIoo]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [H1Unit.value_ae_eq_eval (Y i).1] with ρ hval
  simp only [h1VecValCLM, h1VecGradCLM, periodicH1VecToH1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    RCLike.inner_apply, conj_trivial]
  rw [hval, ← PeriodicH1.eval_def, PeriodicH1.deriv_apply, ← H1Unit.deriv_def, mul_comm]

/-- Exact time derivative of `enclosedArea (X s)` for any differentiable trajectory
`X : ℝ → PeriodicH1Vec` with `HasDerivAt X Xt t`, requiring zero spatial regularity beyond
`PeriodicH1Vec`. -/
theorem hasDerivAt_enclosedArea {X : ℝ → PeriodicH1Vec} {Xt : PeriodicH1Vec} {t : ℝ}
    (hX : HasDerivAt X Xt t) :
    HasDerivAt (fun s ↦ enclosedArea (X s))
      (∫ ρ in (0 : ℝ)..1, ⟪-perpVec (PeriodicH1Vec.deriv (X t) ρ), PeriodicH1Vec.eval Xt ρ⟫_ℝ)
      t := by
  have hinc := hasDerivAt_periodicH1VecToH1 hX
  have hfun : (fun s ↦ enclosedArea (X s)) = fun s ↦
      ⟪h1VecValCLM 1 (periodicH1VecToH1 (X s)), h1VecGradCLM 0 (periodicH1VecToH1 (X s))⟫_ℝ := by
    funext s; rw [inner_h1VecValCLM_gradCLM_eq, enclosedArea_def]
  have hderiv := ((h1VecValCLM 1).hasFDerivAt.comp_hasDerivAt t hinc).inner ℝ
    ((h1VecGradCLM 0).hasFDerivAt.comp_hasDerivAt t hinc)
  dsimp only [Function.comp_apply] at hderiv
  change HasDerivAt (fun s ↦
      ⟪h1VecValCLM 1 (periodicH1VecToH1 (X s)), h1VecGradCLM 0 (periodicH1VecToH1 (X s))⟫_ℝ) _ t
    at hderiv
  rw [← hfun, inner_h1VecValCLM_gradCLM_eq, inner_h1VecValCLM_gradCLM_eq,
    PeriodicH1.integral_eval_mul_deriv_eq_neg (X t 1) (Xt 0)] at hderiv
  have ha : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hb : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  refine hderiv.congr_deriv ?_
  rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
    (PeriodicH1.intervalIntegrable_eval_mul_deriv (Xt 1) (X t 0) ha hb)
    (PeriodicH1.intervalIntegrable_deriv_mul_eval (X t 1) (Xt 0) ha hb)]
  congr 1; ext ρ; rw [inner_neg_perpVec]
  simp only [PeriodicH1Vec.deriv_apply, PeriodicH1Vec.eval_apply, mul_comm]

private noncomputable def freeEnergyTaylorAux (γ : ℝ → ℝ) (θ ψ : ℝ) : ℝ :=
  γ (θ - ψ) - γ θ * Real.cos ψ + _root_.deriv γ θ * Real.sin ψ

private lemma periodic_freeEnergyTaylorAux {γ : ℝ → ℝ}
    (hper : Function.Periodic γ (2 * Real.pi)) (θ : ℝ) :
    Function.Periodic (freeEnergyTaylorAux γ θ) (2 * Real.pi) := fun ψ ↦ by
  have hsub : θ - (ψ + 2 * Real.pi) = θ - ψ - 2 * Real.pi := by ring
  simp [freeEnergyTaylorAux, hsub, hper.sub_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma contDiff_freeEnergyTaylorAux {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ : ℝ) :
    ContDiff ℝ 2 (freeEnergyTaylorAux γ θ) := by
  unfold freeEnergyTaylorAux
  have hsub : ContDiff ℝ 2 (fun ψ : ℝ ↦ γ (θ - ψ)) := hγ.comp (by fun_prop)
  fun_prop

private lemma deriv_freeEnergyTaylorAux {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ ψ : ℝ) :
    _root_.deriv (freeEnergyTaylorAux γ θ) ψ =
      -_root_.deriv γ (θ - ψ) + γ θ * Real.sin ψ + _root_.deriv γ θ * Real.cos ψ := by
  have hd : DifferentiableAt ℝ γ (θ - ψ) := (hγ.differentiable (by norm_num)).differentiableAt
  exact (((HasDerivAt.comp_const_sub θ ψ hd.hasDerivAt).sub
    ((Real.hasDerivAt_cos ψ).const_mul (γ θ))).add
    ((Real.hasDerivAt_sin ψ).const_mul (_root_.deriv γ θ))).deriv.trans (by ring)

private lemma iteratedDeriv_two_freeEnergyTaylorAux {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ ξ : ℝ) :
    iteratedDeriv 2 (freeEnergyTaylorAux γ θ) ξ =
      iteratedDeriv 2 γ (θ - ξ) + γ θ * Real.cos ξ - _root_.deriv γ θ * Real.sin ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_freeEnergyTaylorAux hγ θ)]
  have hd' : Differentiable ℝ (_root_.deriv γ) := by
    simpa only [iteratedDeriv_one] using hγ.differentiable_iteratedDeriv 1 (by norm_num)
  have h1 : HasDerivAt (fun x : ℝ ↦ -_root_.deriv γ (θ - x)) (iteratedDeriv 2 γ (θ - ξ)) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← neg_neg (_root_.deriv (_root_.deriv γ) (θ - ξ))]
    exact (HasDerivAt.comp_const_sub θ ξ (hd' (θ - ξ)).hasDerivAt).neg
  exact ((h1.add ((Real.hasDerivAt_sin ξ).const_mul (γ θ))).add
    ((Real.hasDerivAt_cos ξ).const_mul (_root_.deriv γ θ))).deriv.trans (by ring)

private lemma sq_le_half_pi_sq_mul_one_sub_cos {ψ : ℝ} (hψ : |ψ| ≤ Real.pi) :
    ψ ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos ψ) := by
  have hhalf : |ψ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hψ (by norm_num)
  have hj := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hhalf) Real.pi_pos.le
  have habs : |ψ| ≤ Real.pi * |Real.sin (ψ / 2)| := by
    have hleft : Real.pi * (2 / Real.pi * |ψ / 2|) = |ψ| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    rwa [hleft] at hj
  have hsq := pow_le_pow_left₀ (abs_nonneg ψ) habs 2
  have hcos : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (ψ / 2); have h2 := Real.sin_sq_add_cos_sq (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at h1; linarith
  rw [sq_abs] at hsq
  calc
    ψ ^ 2 ≤ (Real.pi * |Real.sin (ψ / 2)|) ^ 2 := hsq
    _ = Real.pi ^ 2 / 2 * (2 * Real.sin (ψ / 2) ^ 2) := by rw [mul_pow, sq_abs]; ring
    _ = Real.pi ^ 2 / 2 * (1 - Real.cos ψ) := by rw [hcos]

private lemma bddAbove_abs_of_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : BddAbove (Set.range fun x : ℝ ↦ |f x|) := by
  change BddAbove (Set.range (abs ∘ f))
  rw [← (hper.comp abs).image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image (continuous_abs.comp hf)).bddAbove

/-- Global pointwise quadratic remainder estimate for `v ↦ γ (vecAngle v) * ‖v‖`: for any
`2π`-periodic `C²` density `γ`, there exists `M ≥ 0` such that for all `p, q` with `q ≠ 0`,
`|γ (vecAngle p) * ‖p‖ - γ θ * ‖q‖ - ⟪γ θ • τ(θ) + γ'(θ) • n(θ), p - q⟫| ≤ (M / ‖q‖) ‖p - q‖²`. -/
theorem exists_freeEnergy_quadratic_remainder_bound {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p q : EuclideanSpace ℝ (Fin 2)), q ≠ 0 →
      |γ (vecAngle p) * ‖p‖ - γ (vecAngle q) * ‖q‖ -
          ⟪γ (vecAngle q) • unitTangent (vecAngle q) +
              _root_.deriv γ (vecAngle q) • unitNormal (vecAngle q), p - q⟫_ℝ| ≤
        M / ‖q‖ * ‖p - q‖ ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := bddAbove_abs_of_periodic hγ.continuous hper
  obtain ⟨C₁, hC₁⟩ := bddAbove_abs_of_periodic (hγ.continuous_deriv (by norm_num)) hper.deriv
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg (γ 0)).trans (hC₀ (Set.mem_range_self 0))
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg (_root_.deriv γ 0)).trans (hC₁ (Set.mem_range_self 0))
  let K₀ : ℝ := secondDerivSup γ + C₀ + C₁
  have hK₀_nn : 0 ≤ K₀ := by have hs := secondDerivSup_nonneg γ; positivity
  refine ⟨Real.pi ^ 2 * K₀ / 8, by positivity, fun p q hq ↦ ?_⟩
  set θ : ℝ := vecAngle q; set φ : ℝ := vecAngle p
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hrem_eq : γ φ * ‖p‖ - γ θ * ‖q‖ -
      ⟪γ θ • unitTangent θ + _root_.deriv γ θ • unitNormal θ, p - q⟫_ℝ =
        ‖p‖ * freeEnergyTaylorAux γ θ (θ - φ) := by
    have hq_in : ⟪γ θ • unitTangent θ + _root_.deriv γ θ • unitNormal θ, q⟫_ℝ = γ θ * ‖q‖ := by
      nth_rw 1 [← norm_smul_unitTangent_vecAngle q]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, inner_unitTangent_self, inner_unitNormal_unitTangent]; ring
    have hp_in : ⟪γ θ • unitTangent θ + _root_.deriv γ θ • unitNormal θ, p⟫_ℝ =
        ‖p‖ * (γ θ * Real.cos (θ - φ) - _root_.deriv γ θ * Real.sin (θ - φ)) := by
      nth_rw 1 [← norm_smul_unitTangent_vecAngle p]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm _ (unitTangent θ),
        inner_unitTangent_unitTangent φ θ, real_inner_comm _ (unitNormal θ),
        inner_unitTangent_unitNormal_sub φ θ]; ring
    rw [inner_sub_right, hp_in, hq_in, freeEnergyTaylorAux, show θ - (θ - φ) = φ by ring]; ring
  have hH_d2 : ∀ ξ : ℝ, |iteratedDeriv 2 (freeEnergyTaylorAux γ θ) ξ| ≤ K₀ := fun ξ ↦ by
    rw [iteratedDeriv_two_freeEnergyTaylorAux hγ θ ξ]
    have hb2 := abs_iteratedDeriv_two_le_secondDerivSup hγ hper (θ - ξ)
    have hb0 : |γ θ * Real.cos ξ| ≤ C₀ := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one ξ)).trans
        (hC₀ (Set.mem_range_self θ))
    have hb1 : |_root_.deriv γ θ * Real.sin ξ| ≤ C₁ := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ξ)).trans
        (hC₁ (Set.mem_range_self θ))
    have ht1 := abs_sub (iteratedDeriv 2 γ (θ - ξ) + γ θ * Real.cos ξ)
      (_root_.deriv γ θ * Real.sin ξ)
    have ht2 := abs_add_le (iteratedDeriv 2 γ (θ - ξ)) (γ θ * Real.cos ξ)
    dsimp only [K₀]; linarith
  have hH_c2 : ContDiff ℝ 2 (freeEnergyTaylorAux γ θ) := contDiff_freeEnergyTaylorAux hγ θ
  have hH0 : freeEnergyTaylorAux γ θ 0 = 0 := by simp [freeEnergyTaylorAux]
  have hdH0 : _root_.deriv (freeEnergyTaylorAux γ θ) 0 = 0 := by
    rw [deriv_freeEnergyTaylorAux hγ θ 0]; simp
  have hH_quad : ∀ ψ : ℝ, |freeEnergyTaylorAux γ θ ψ| ≤ K₀ / 2 * ψ ^ 2 := fun ψ ↦ by
    have hup := apply_add_le_add_deriv_mul_add_half_sq hH_c2 hH_d2 0 ψ
    have hneg_d2 : ∀ ξ : ℝ, |iteratedDeriv 2 (-freeEnergyTaylorAux γ θ) ξ| ≤ K₀ := fun ξ ↦ by
      rw [iteratedDeriv_neg, abs_neg]; exact hH_d2 ξ
    have hdn := apply_add_le_add_deriv_mul_add_half_sq (f := -freeEnergyTaylorAux γ θ)
      hH_c2.neg hneg_d2 0 ψ
    have hdneg0 : _root_.deriv (-freeEnergyTaylorAux γ θ) 0 = 0 := by
      rw [deriv.neg, hdH0, neg_zero]
    simp only [zero_add, Pi.neg_apply, hH0, hdH0, hdneg0, zero_mul, add_zero, neg_zero] at hup hdn
    exact abs_le.mpr ⟨by linarith, hup⟩
  let ψ₀ : ℝ := toIcoMod Real.two_pi_pos (-Real.pi) (θ - φ)
  have hψ₀_mem := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (θ - φ)
  have hψ₀_abs : |ψ₀| ≤ Real.pi := abs_le.mpr ⟨hψ₀_mem.1, by linarith [hψ₀_mem.2]⟩
  have hmod_eq : ψ₀ + (toIcoDiv Real.two_pi_pos (-Real.pi) (θ - φ) : ℝ) * (2 * Real.pi) =
      θ - φ := by
    simpa only [zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (θ - φ)
  have hH_cos : |freeEnergyTaylorAux γ θ (θ - φ)| ≤
      Real.pi ^ 2 * K₀ / 4 * (1 - Real.cos (θ - φ)) := by
    rw [← hmod_eq, (periodic_freeEnergyTaylorAux hper θ).int_mul _ ψ₀,
      Real.cos_periodic.int_mul _ ψ₀]
    calc
      |freeEnergyTaylorAux γ θ ψ₀| ≤ K₀ / 2 * ψ₀ ^ 2 := hH_quad ψ₀
      _ ≤ K₀ / 2 * (Real.pi ^ 2 / 2 * (1 - Real.cos ψ₀)) := by
        gcongr; exact sq_le_half_pi_sq_mul_one_sub_cos hψ₀_abs
      _ = Real.pi ^ 2 * K₀ / 4 * (1 - Real.cos ψ₀) := by ring
  have hp_cos : ‖p‖ * (1 - Real.cos (θ - φ)) ≤ ‖p - q‖ ^ 2 / (2 * ‖q‖) := by
    have hinner_pq : ⟪p, q⟫_ℝ = ‖p‖ * ‖q‖ * Real.cos (θ - φ) := by
      nth_rw 1 [← norm_smul_unitTangent_vecAngle p, ← norm_smul_unitTangent_vecAngle q]
      rw [real_inner_smul_left, real_inner_smul_right, inner_unitTangent_unitTangent]; ring
    have hexp : ‖p - q‖ ^ 2 = (‖p‖ - ‖q‖) ^ 2 + 2 * ‖p‖ * ‖q‖ * (1 - Real.cos (θ - φ)) := by
      rw [norm_sub_sq_real, hinner_pq]; ring
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  rw [hrem_eq, abs_mul, abs_of_nonneg (norm_nonneg p)]
  calc
    ‖p‖ * |freeEnergyTaylorAux γ θ (θ - φ)|
      ≤ ‖p‖ * (Real.pi ^ 2 * K₀ / 4 * (1 - Real.cos (θ - φ))) := by gcongr
    _ = Real.pi ^ 2 * K₀ / 4 * (‖p‖ * (1 - Real.cos (θ - φ))) := by ring
    _ ≤ Real.pi ^ 2 * K₀ / 4 * (‖p - q‖ ^ 2 / (2 * ‖q‖)) := by gcongr
    _ = Real.pi ^ 2 * K₀ / 8 / ‖q‖ * ‖p - q‖ ^ 2 := by
      have hq_ne : ‖q‖ ≠ 0 := hq_pos.ne'; field_simp [hq_ne]; ring

private noncomputable def freeEnergyH1 (γ : ℝ → ℝ) (U : Fin 2 → H1Unit) : ℝ :=
  ∫ ρ, γ (vecAngle (h1VecDeriv U ρ)) * ‖h1VecDeriv U ρ‖ ∂unitIooMeasure

private lemma memLp_freeEnergyFlux (γ k : ℝ → ℝ) (hγ : ContDiff ℝ 2 γ)
    (X : PeriodicH1Vec) (i : Fin 2) :
    MemLp (fun ρ ↦ (surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ) i : ℝ))
      2 unitIooMeasure := by
  let W : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ)
  have hW_eq : W = fun ρ ↦ surfaceEnergyFlux γ (curveAngle X ρ) := by
    funext ρ; dsimp only [W, curveTangent, surfaceEnergyFlux]
    exact surfaceEnergyLin_unitTangent γ k (curveAngle X ρ)
  obtain ⟨C₀, _, hC₀⟩ := bdd_of_continuous_comp_vecAngle hγ.continuous
  obtain ⟨C₁, _, hC₁⟩ := bdd_of_continuous_comp_vecAngle (hγ.continuous_deriv (by norm_num))
  have hmeas_ang : AEMeasurable (curveAngle X) unitIooMeasure := by
    rw [funext (curveAngle_def X), periodicH1Vec_deriv_eq_h1VecDeriv X]
    exact measurable_vecAngle.comp_aemeasurable
      (integrable_h1VecDeriv _).aestronglyMeasurable.aemeasurable
  have hcont_i : Continuous (fun θ : ℝ ↦ (surfaceEnergyFlux γ θ i : ℝ)) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous).comp
      (contDiff_surfaceEnergyFlux hγ).continuous
  have hmeas_i : AEStronglyMeasurable (fun ρ ↦ (W ρ i : ℝ)) unitIooMeasure := by
    rw [hW_eq]; exact (hcont_i.measurable.comp_aemeasurable hmeas_ang).aestronglyMeasurable
  refine MemLp.of_bound hmeas_i (C₀ + C₁) (Eventually.of_forall fun ρ ↦ ?_)
  refine (PiLp.norm_apply_le (W ρ) i).trans ?_
  rw [hW_eq]; dsimp only [surfaceEnergyFlux]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_unitTangent, norm_unitNormal, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (hC₀ _) (hC₁ _)

private noncomputable def freeEnergyH1FDeriv (γ k : ℝ → ℝ) (hγ : ContDiff ℝ 2 γ)
    (X : PeriodicH1Vec) : (Fin 2 → H1Unit) →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_freeEnergyFlux γ k hγ X 0).toLp _)).comp (h1VecGradCLM 0) +
    (innerSL ℝ ((memLp_freeEnergyFlux γ k hγ X 1).toLp _)).comp (h1VecGradCLM 1)

private lemma freeEnergyH1FDeriv_apply_eq (γ k : ℝ → ℝ) (hγ : ContDiff ℝ 2 γ)
    (X : PeriodicH1Vec) (U : Fin 2 → H1Unit) :
    freeEnergyH1FDeriv γ k hγ X U =
      ∫ ρ, ⟪surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ), h1VecDeriv U ρ⟫_ℝ
        ∂unitIooMeasure ∧
      Integrable (fun ρ ↦
        ⟪surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ), h1VecDeriv U ρ⟫_ℝ)
        unitIooMeasure := by
  have hi0 := L2.integrable_inner (𝕜 := ℝ)
    ((memLp_freeEnergyFlux γ k hγ X 0).toLp _) (h1VecGradCLM 0 U)
  have hi1 := L2.integrable_inner (𝕜 := ℝ)
    ((memLp_freeEnergyFlux γ k hγ X 1).toLp _) (h1VecGradCLM 1 U)
  have hae : (fun ρ ↦
      ⟪((memLp_freeEnergyFlux γ k hγ X 0).toLp _) ρ, (h1VecGradCLM 0 U) ρ⟫_ℝ +
        ⟪((memLp_freeEnergyFlux γ k hγ X 1).toLp _) ρ, (h1VecGradCLM 1 U) ρ⟫_ℝ) =ᵐ[unitIooMeasure]
      fun ρ ↦ ⟪surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ), h1VecDeriv U ρ⟫_ℝ := by
    filter_upwards [(memLp_freeEnergyFlux γ k hγ X 0).coeFn_toLp,
      (memLp_freeEnergyFlux γ k hγ X 1).coeFn_toLp] with ρ h0 h1
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h0, h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, h1VecGradCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, TauCeti.W1p.gradientL_apply, h1VecDeriv, H1Unit.deriv_def,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨?_, (hi0.add hi1).congr hae⟩
  simp only [freeEnergyH1FDeriv, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_add hi0 hi1]
  exact MeasureTheory.integral_congr_ae hae

private lemma hasFDerivAt_freeEnergyH1 {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    {X : PeriodicH1Vec} (himm : IsImmersedCurve X) :
    HasFDerivAt (freeEnergyH1 γ) (freeEnergyH1FDeriv γ k hγ X) (periodicH1VecToH1 X) := by
  obtain ⟨c, hc, hae_c⟩ := himm
  obtain ⟨M, hM_nn, hM⟩ := exists_freeEnergy_quadratic_remainder_bound hγ hper
  let U₀ : Fin 2 → H1Unit := periodicH1VecToH1 X
  have hX_deriv : PeriodicH1Vec.deriv X = h1VecDeriv U₀ := periodicH1Vec_deriv_eq_h1VecDeriv X
  have hbound : ∀ U : Fin 2 → H1Unit,
      ‖freeEnergyH1 γ U - freeEnergyH1 γ U₀ - freeEnergyH1FDeriv γ k hγ X (U - U₀)‖ ≤
        2 * (M / c) * ‖U - U₀‖ ^ 2 := fun U ↦ by
    have hiU := integrable_freeEnergy_h1Vec hγ.continuous U
    have hiU0 := integrable_freeEnergy_h1Vec hγ.continuous U₀
    obtain ⟨hdf_eq, hiL⟩ := freeEnergyH1FDeriv_apply_eq γ k hγ X (U - U₀)
    let remFun : ℝ → ℝ := fun ρ ↦
      γ (vecAngle (h1VecDeriv U ρ)) * ‖h1VecDeriv U ρ‖ -
        γ (vecAngle (h1VecDeriv U₀ ρ)) * ‖h1VecDeriv U₀ ρ‖ -
        ⟪surfaceEnergyLin γ k (curveAngle X ρ) (curveTangent X ρ), h1VecDeriv (U - U₀) ρ⟫_ℝ
    have hi_sub : Integrable (fun ρ ↦ γ (vecAngle (h1VecDeriv U ρ)) * ‖h1VecDeriv U ρ‖ -
        γ (vecAngle (h1VecDeriv U₀ ρ)) * ‖h1VecDeriv U₀ ρ‖) unitIooMeasure := hiU.sub hiU0
    have hdiff_eq : freeEnergyH1 γ U - freeEnergyH1 γ U₀ - freeEnergyH1FDeriv γ k hγ X (U - U₀) =
        ∫ ρ, remFun ρ ∂unitIooMeasure := by
      rw [freeEnergyH1, freeEnergyH1, hdf_eq, ← integral_sub hiU hiU0, ← integral_sub hi_sub hiL]
    have heq_sq : (fun ρ ↦ ‖h1VecDeriv (U - U₀) ρ‖ ^ 2) = fun ρ ↦
        ‖TauCeti.W1p.gradient ((U - U₀) 0) ρ‖ ^ 2 + ‖TauCeti.W1p.gradient ((U - U₀) 1) ρ‖ ^ 2 := by
      funext ρ; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [h1VecDeriv, H1Unit.deriv_def]
    have hi_g0 : Integrable (fun ρ ↦ ‖TauCeti.W1p.gradient ((U - U₀) 0) ρ‖ ^ 2) unitIooMeasure := by
      have heq0 : (fun ρ ↦ ‖TauCeti.W1p.gradient ((U - U₀) 0) ρ‖ ^ 2) =
          fun ρ ↦ ⟪TauCeti.W1p.gradient ((U - U₀) 0) ρ,
            TauCeti.W1p.gradient ((U - U₀) 0) ρ⟫_ℝ := by
        funext ρ
        simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        ring
      rw [heq0]
      exact L2.integrable_inner (𝕜 := ℝ)
        (TauCeti.W1p.gradient ((U - U₀) 0)) (TauCeti.W1p.gradient ((U - U₀) 0))
    have hi_g1 : Integrable (fun ρ ↦ ‖TauCeti.W1p.gradient ((U - U₀) 1) ρ‖ ^ 2) unitIooMeasure := by
      have heq1 : (fun ρ ↦ ‖TauCeti.W1p.gradient ((U - U₀) 1) ρ‖ ^ 2) =
          fun ρ ↦ ⟪TauCeti.W1p.gradient ((U - U₀) 1) ρ,
            TauCeti.W1p.gradient ((U - U₀) 1) ρ⟫_ℝ := by
        funext ρ
        simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        ring
      rw [heq1]
      exact L2.integrable_inner (𝕜 := ℝ)
        (TauCeti.W1p.gradient ((U - U₀) 1)) (TauCeti.W1p.gradient ((U - U₀) 1))
    have hgrad_sq : Integrable (fun ρ ↦ ‖h1VecDeriv (U - U₀) ρ‖ ^ 2) unitIooMeasure := by
      rw [heq_sq]; exact hi_g0.add hi_g1
    have hae_sub : ∀ᵐ ρ ∂unitIooMeasure,
        h1VecDeriv (U - U₀) ρ = h1VecDeriv U ρ - h1VecDeriv U₀ ρ := by
      filter_upwards [H1Unit.deriv_sub_ae (U 0) (U₀ 0),
        H1Unit.deriv_sub_ae (U 1) (U₀ 1)] with ρ h0 h1
      ext i; fin_cases i
      · simp only [h1VecDeriv, Pi.sub_apply, Fin.zero_eta, PiLp.sub_apply, PiLp.toLp_apply,
          Matrix.cons_val_zero]; exact h0
      · simp only [h1VecDeriv, Pi.sub_apply, Fin.mk_one, PiLp.sub_apply, PiLp.toLp_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact h1
    have hae_rem : ∀ᵐ ρ ∂unitIooMeasure,
        ‖remFun ρ‖ ≤ M / c * ‖h1VecDeriv (U - U₀) ρ‖ ^ 2 := by
      filter_upwards [hae_c, hae_sub] with ρ hρ_c hρ_sub
      rw [hX_deriv] at hρ_c
      have hU0_ne : h1VecDeriv U₀ ρ ≠ 0 := norm_ne_zero_iff.mp (hc.trans_le hρ_c).ne'
      have hrem_rw : remFun ρ = γ (vecAngle (h1VecDeriv U ρ)) * ‖h1VecDeriv U ρ‖ -
          γ (vecAngle (h1VecDeriv U₀ ρ)) * ‖h1VecDeriv U₀ ρ‖ -
          ⟪surfaceEnergyFlux γ (vecAngle (h1VecDeriv U₀ ρ)),
            h1VecDeriv U ρ - h1VecDeriv U₀ ρ⟫_ℝ := by
        dsimp only [remFun, curveTangent, curveAngle, surfaceEnergyFlux]
        rw [surfaceEnergyLin_unitTangent, hX_deriv, hρ_sub]
      rw [Real.norm_eq_abs, hrem_rw]
      exact (hM _ _ hU0_ne).trans (by rw [← hρ_sub]; gcongr)
    have hint_sq : (∫ ρ, ‖h1VecDeriv (U - U₀) ρ‖ ^ 2 ∂unitIooMeasure) ≤ 2 * ‖U - U₀‖ ^ 2 := by
      have hsq0 : (∫ ρ, ‖TauCeti.W1p.gradient ((U - U₀) 0) ρ‖ ^ 2 ∂unitIooMeasure) =
          ‖TauCeti.W1p.gradient ((U - U₀) 0)‖ ^ 2 :=
        TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ((U - U₀) 0)
      have hsq1 : (∫ ρ, ‖TauCeti.W1p.gradient ((U - U₀) 1) ρ‖ ^ 2 ∂unitIooMeasure) =
          ‖TauCeti.W1p.gradient ((U - U₀) 1)‖ ^ 2 :=
        TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ((U - U₀) 1)
      rw [heq_sq, integral_add hi_g0 hi_g1, hsq0, hsq1]
      have hn0 := pow_le_pow_left₀ (norm_nonneg _)
        ((TauCeti.W1p.norm_gradient_le ((U - U₀) 0)).trans (norm_le_pi_norm (U - U₀) 0)) 2
      have hn1 := pow_le_pow_left₀ (norm_nonneg _)
        ((TauCeti.W1p.norm_gradient_le ((U - U₀) 1)).trans (norm_le_pi_norm (U - U₀) 1)) 2
      linarith
    rw [hdiff_eq]
    calc
      ‖∫ ρ, remFun ρ ∂unitIooMeasure‖
        ≤ ∫ ρ, ‖remFun ρ‖ ∂unitIooMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ ρ, (M / c * ‖h1VecDeriv (U - U₀) ρ‖ ^ 2) ∂unitIooMeasure :=
          integral_mono_ae (hi_sub.sub hiL).norm (hgrad_sq.const_mul (M / c)) hae_rem
      _ = M / c * ∫ ρ, ‖h1VecDeriv (U - U₀) ρ‖ ^ 2 ∂unitIooMeasure := integral_const_mul _ _
      _ ≤ M / c * (2 * ‖U - U₀‖ ^ 2) := mul_le_mul_of_nonneg_left hint_sq (div_nonneg hM_nn hc.le)
      _ = 2 * (M / c) * ‖U - U₀‖ ^ 2 := by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hBigO : (fun h : Fin 2 → H1Unit ↦
      freeEnergyH1 γ (U₀ + h) - freeEnergyH1 γ U₀ - freeEnergyH1FDeriv γ k hγ X h) =O[𝓝 0]
        fun h : Fin 2 → H1Unit ↦ ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * (M / c)) (Eventually.of_forall fun h ↦ ?_)
    have hb := hbound (U₀ + h); rw [add_sub_cancel_left] at hb
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hb
  have ho : (fun h : Fin 2 → H1Unit ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : Fin 2 → H1Unit ↦ ‖h‖) :=
    (Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero
  exact hBigO.trans_isLittleO ho.of_norm_right

/-- Exact time derivative of `freeEnergy γ (X s)` for any `2π`-periodic `C²` surface energy
density `γ`, arbitrary `k : ℝ → ℝ`, and differentiable trajectory `X` with `IsImmersedCurve`. -/
theorem hasDerivAt_freeEnergy {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    {X : ℝ → PeriodicH1Vec} {Xt : PeriodicH1Vec} {t : ℝ}
    (hX : HasDerivAt X Xt t) (himm : IsImmersedCurve (X t)) :
    HasDerivAt (fun s ↦ freeEnergy γ (X s))
      (∫ ρ in (0 : ℝ)..1,
        ⟪surfaceEnergyLin γ k (curveAngle (X t) ρ) (curveTangent (X t) ρ),
          PeriodicH1Vec.deriv Xt ρ⟫_ℝ) t := by
  have hd := (hasFDerivAt_freeEnergyH1 hγ hper k himm).comp_hasDerivAt t
    (hasDerivAt_periodicH1VecToH1 hX)
  have hfun : (freeEnergyH1 γ ∘ fun s ↦ periodicH1VecToH1 (X s)) = fun s ↦ freeEnergy γ (X s) := by
    funext s; rw [Function.comp_apply, freeEnergy_def,
      intervalIntegral_zero_one_eq_integral_unitIoo, freeEnergyH1,
      periodicH1Vec_deriv_eq_h1VecDeriv (X s)]
  rw [hfun] at hd; refine hd.congr_deriv ?_
  rw [(freeEnergyH1FDeriv_apply_eq γ k hγ (X t) (periodicH1VecToH1 Xt)).1,
    intervalIntegral_zero_one_eq_integral_unitIoo, periodicH1Vec_deriv_eq_h1VecDeriv Xt]

/-- Any instantaneous weak solution `IsWeakSolutionAt γ k (X t) Xt μ` has `∂_t A_c = 0`. -/
theorem hasDerivAt_enclosedArea_of_isWeakSolutionAt {γ k : ℝ → ℝ}
    {X : ℝ → PeriodicH1Vec} {Xt : PeriodicH1Vec} {μ : PeriodicH1} {t : ℝ}
    (hX : HasDerivAt X Xt t) (hweak : IsWeakSolutionAt γ k (X t) Xt μ) :
    HasDerivAt (fun s ↦ enclosedArea (X s)) 0 t := by
  have htest := hweak.2.1 (PeriodicH1.const 1)
  have hconst_zero : curveInner (X t) (arclengthDeriv (X t) μ)
      (arclengthDeriv (X t) (PeriodicH1.const 1)) = 0 :=
    integral_zero_of_ae ((PeriodicH1.deriv_const_ae 1).mono fun ρ hρ ↦ by
      simp [arclengthDeriv_def, hρ])
  rw [hconst_zero, add_zero] at htest
  have hfirst_eq : curveInner (X t) (fun ρ ↦ ⟪curveNormal (X t) ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ)
      (PeriodicH1.eval (PeriodicH1.const 1)) =
        ∫ ρ in (0 : ℝ)..1, ⟪-perpVec (PeriodicH1Vec.deriv (X t) ρ), PeriodicH1Vec.eval Xt ρ⟫_ℝ := by
    rw [curveInner_def]; congr 1; ext ρ
    rw [PeriodicH1.eval_const, mul_one, ← norm_deriv_smul_curveNormal, real_inner_smul_left,
      mul_comm]
  rw [hfirst_eq] at htest; exact (hasDerivAt_enclosedArea hX).congr_deriv htest

/-- Exact free-energy dissipation identity `∂_t W_c(t) = -(∂_s μ, ∂_s μ)_{Γ(t)}` for any
instantaneous weak solution. -/
theorem hasDerivAt_freeEnergy_of_isWeakSolutionAt {γ k : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi))
    {X : ℝ → PeriodicH1Vec} {Xt : PeriodicH1Vec} {μ : PeriodicH1} {t : ℝ}
    (hX : HasDerivAt X Xt t) (hweak : IsWeakSolutionAt γ k (X t) Xt μ) :
    HasDerivAt (fun s ↦ freeEnergy γ (X s))
      (-curveInner (X t) (arclengthDeriv (X t) μ) (arclengthDeriv (X t) μ)) t := by
  have hd := hasDerivAt_freeEnergy hγ hper k hX hweak.1
  have hZ_eq : (∫ ρ in (0 : ℝ)..1,
        ⟪surfaceEnergyLin γ k (curveAngle (X t) ρ) (curveTangent (X t) ρ),
          PeriodicH1Vec.deriv Xt ρ⟫_ℝ) =
      curveInnerVec (X t)
        (fun ρ ↦ surfaceEnergyLin γ k (curveAngle (X t) ρ) (arclengthDerivVec (X t) (X t) ρ))
        (arclengthDerivVec (X t) Xt) := by
    rw [curveInnerVec_def]; apply intervalIntegral_congr_ae_unitIoo
    filter_upwards [ae_deriv_ne_zero_of_isImmersedCurve hweak.1] with ρ hne
    have hnorm_ne : ‖PeriodicH1Vec.deriv (X t) ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [arclengthDerivVec_self_eq_curveTangent hne, arclengthDerivVec_def, real_inner_smul_right]
    field_simp [hnorm_ne]
  have hb := sub_eq_zero.mp (hweak.2.2 Xt)
  have hvec_to_scal : curveInnerVec (X t)
      (fun ρ ↦ PeriodicH1.eval μ ρ • curveNormal (X t) ρ) (PeriodicH1Vec.eval Xt) =
        curveInner (X t) (fun ρ ↦ ⟪curveNormal (X t) ρ, PeriodicH1Vec.eval Xt ρ⟫_ℝ)
          (PeriodicH1.eval μ) := by
    rw [curveInnerVec_def, curveInner_def]; congr 1; ext ρ; rw [real_inner_smul_left]; ring
  exact hd.congr_deriv (by rw [hZ_eq, ← hb, hvec_to_scal, eq_neg_of_add_eq_zero_left (hweak.2.1 μ)])

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t) (hf' : ∀ t : ℝ, 0 ≤ t → f' t ≤ 0) :
    AntitoneOn f (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hf' t (interior_subset ht))

/-- **Enclosed area conservation**: for any weak solution `(X, μ)` of `IsWeakSolution γ k`,
`enclosedArea (X t) = enclosedArea (X 0)` holds for all `t ≥ 0`. -/
theorem enclosedArea_eq_initial {γ k : ℝ → ℝ} {X : ℝ → PeriodicH1Vec} {μ : ℝ → PeriodicH1}
    (hsol : IsWeakSolution γ k X μ) {t : ℝ} (ht : 0 ≤ t) :
    enclosedArea (X t) = enclosedArea (X 0) := by
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r ↦ enclosedArea (X r)) 0 s := fun s hs ↦
    hasDerivAt_enclosedArea_of_isWeakSolutionAt (hsol s hs).1.hasFDerivAt.hasDerivAt (hsol s hs).2
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hle1 := antitoneOn_Ici_of_hasDerivAt_nonpos hd (fun _ _ ↦ le_rfl) h0 ht ht
  have hle2 := antitoneOn_Ici_of_hasDerivAt_nonpos (f := fun r ↦ -enclosedArea (X r))
    (fun s hs ↦ (hd s hs).neg.congr_deriv neg_zero) (fun _ _ ↦ le_rfl) h0 ht ht
  linarith

/-- **Total free-energy monotonicity**: for any `2π`-periodic `C²` surface energy density `γ`,
arbitrary `k : ℝ → ℝ`, and weak solution `IsWeakSolution γ k X μ`, `t ↦ freeEnergy γ (X t)` is
antitone on `[0, ∞)`. -/
theorem antitoneOn_freeEnergy {γ k : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {X : ℝ → PeriodicH1Vec} {μ : ℝ → PeriodicH1}
    (hsol : IsWeakSolution γ k X μ) : AntitoneOn (fun t ↦ freeEnergy γ (X t)) (Set.Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos
    (fun s hs ↦ hasDerivAt_freeEnergy_of_isWeakSolutionAt hγ hper
      (hsol s hs).1.hasFDerivAt.hasDerivAt (hsol s hs).2)
    (fun s _ ↦ neg_nonpos.mpr (curveInner_self_nonneg (X s) (arclengthDeriv (X s) (μ s))))

/-- **Area conservation and free-energy dissipation** for weak solutions of anisotropic surface
diffusion: for all `0 ≤ t₁ ≤ t`, `A_c(t) = A_c(0)` and `W_c(t) ≤ W_c(t₁) ≤ W_c(0)`. -/
theorem area_conservation_and_energy_dissipation {γ k : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi))
    {X : ℝ → PeriodicH1Vec} {μ : ℝ → PeriodicH1} (hsol : IsWeakSolution γ k X μ)
    {t₁ t : ℝ} (ht₁ : 0 ≤ t₁) (htt₁ : t₁ ≤ t) :
    enclosedArea (X t) = enclosedArea (X 0) ∧
      freeEnergy γ (X t) ≤ freeEnergy γ (X t₁) ∧
      freeEnergy γ (X t₁) ≤ freeEnergy γ (X 0) := by
  have hanti := antitoneOn_freeEnergy hγ hper hsol
  exact ⟨enclosedArea_eq_initial hsol (ht₁.trans htt₁),
    hanti ht₁ (ht₁.trans htt₁) htt₁, hanti (Set.mem_Ici.mpr le_rfl) ht₁ ht₁⟩


end Papers.arxiv_2501_16660
