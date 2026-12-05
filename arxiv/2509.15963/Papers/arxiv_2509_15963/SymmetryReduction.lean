module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Kavousanakis, Gianluca Fabiani,
   Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis Kevrekidis, "Going
   with the Flow: Solving for Symmetry-Driven PDE dynamics with Physics-informed Neural
   Networks", arXiv:2509.15963 (arXiv:2509.15963v1), https://arxiv.org/abs/2509.15963v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Symmetry-Driven PDE Reduction and Algebraic Closure Index Reduction

This module formalizes Sections 2 and 3 of Kavousanakis, Fabiani, Georgiou, Siettos, Kevrekidis,
and Kevrekidis, *"Going with the Flow: Solving for Symmetry-Driven PDE dynamics with
Physics-informed Neural Networks"* (`arXiv:2509.15963v1`), proved under standard Lean axioms.

1. **Autonomous evolution PDEs, self-similarity, and dynamic space-time rescaling**:
   `d`-dimensional evolution equations `∂_t u = L(u)`, time-shift reduction, `timeSign`,
   anisotropic self-similar ansätze with chain-rule derivatives and profile reduction, and 1D
   scale-shift equivariance with dynamic modulation `u(x, t) = B(τ) w((x - c(τ)) / A(τ), τ)` and
   `∂_t τ = σ A^a B^{b - 1}`.
2. **Algebraic closure strategies and index reduction**:
   pinning constraints, mass-conservation scaling under `scaleShiftProfile`, variational `L^2`
   template-mismatch derivatives on `[yMin, yMax]` (including coupled `B = 1 / A` scaling),
   differentiation of index-2 linear constraints to index-1 relations, callback-free concrete
   index-reduction theorems for pinning and interval-integral closures, and a Gaussian heat-equation
   counterexample demonstrating the `+` sign correction on the convective terms.

## Main declarations

- **Section 2**: `IsEvolutionPDESolution`, `timeShiftField`,
  `isEvolutionPDESolution_timeShiftField_iff`, `timeSign`, `timeSign_sq_eq_one`, `deriv_abs_sub`,
  `selfSimilarCoord`, `selfSimilarAnsatz`, `hasDerivAt_selfSimilarAnsatz`,
  `deriv_selfSimilarAnsatz`, `selfSimilarAnsatz_pde_iff`, `IsEvolutionPDESolution1D`,
  `scaleShiftProfile`, `IsScaleShiftEquivariant`, `IsTranslationEquivariant`, `rescaledCoord`,
  `dynamicAnsatz`, `logRate`, `rescaledTimeRate`, `hasDerivAt_dynamicAnsatz`,
  `deriv_t_dynamicAnsatz`, `transformed_pde_iff`, `transformed_pde_final_iff`,
  `deriv_tau_transformed_pde_iff_of_sq_eq_one`, `deriv_tau_transformed_pde_iff`.
- **Section 3**: `pinningConstraint`, `massConstraint`, `integrable_scaleShiftProfile_iff`,
  `integral_scaleShiftProfile`, `templateMismatch`, `templateScaleResidual`, `templateAmpResidual`,
  `templateShiftResidual`, `hasDerivAt_templateMismatch_A`, `hasDerivAt_templateMismatch_B`,
  `hasDerivAt_templateMismatch_c`, `templateMismatch_critical_iff`,
  `hasDerivAt_templateMismatch_invScale`, `index_reduction_differentiate`,
  `index_reduction_substituted`, `index_reduction_of_dynamicAnsatz`,
  `index_reduction_pinning_of_dynamicAnsatz`, `index_reduction_integral_of_dynamicAnsatz`,
  `erratum_index_reduction_sign_counterexample`.

## Source correspondence

From `AA_main_Arxiv.tex`:
- Section 2 (`\label{sec:problem}`, lines 178–241): Eqs. `\label{eq:PDE1}`, (2),
  `\label{eq:PDE_transformed_final}`.
- Section 3 (lines 248–362) and Section 5.4 (lines 1109–1118): pinning (i), mass conservation (ii),
  template mismatch `\label{eq:loss_template}` – `\label{eq:template_conditions_explicit}` (iii),
  and index reduction (lines 341–360).

## Formalization Notes

In `arXiv:2509.15963v1`, Section 3 (lines 353–356), substituting `∂_τ w` from
Eq. `\label{eq:PDE_transformed_final}` into `L_cons(∂_τ w) = 0` writes minus signs before
`(∂_τ A / A) y ∂_y w` and `(∂_τ c / A) ∂_y w`; isolating `∂_τ w` with `σ^2 = 1` gives `+` signs
(consistent with Eq. `\label{eq:burgersMN}`, line 1102). Proved in `index_reduction_substituted`,
`index_reduction_pinning_of_dynamicAnsatz`, and `index_reduction_integral_of_dynamicAnsatz`, and
witnessed on the 1D Gaussian heat solution in `erratum_index_reduction_sign_counterexample`.
In Eq. `\label{eq:PDE_transformed}` (line 221), `L_y(f(y))` is a notation slip for `L_y(w(y, τ))`.
-/

public section

namespace Papers.arxiv_2509_15963

/-! ### Autonomous Evolution PDEs, Time Shifts, and Multi-Dimensional Self-Similarity -/

section AutonomousAndSelfSimilar

/-- Pointwise satisfaction of a `d`-dimensional autonomous evolution PDE
`∂_t u(x, t) = L(u(·, t))(x)` for `x ∈ Ω` and `t ∈ I`. -/
def IsEvolutionPDESolution {d : ℕ} (L : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (Ω : Set (Fin d → ℝ)) (I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun y ↦ u y t) x

lemma isEvolutionPDESolution_def {d : ℕ} (L : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (Ω : Set (Fin d → ℝ)) (I : Set ℝ) :
    IsEvolutionPDESolution L u Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun y ↦ u y t) x) := by rfl

@[simp, grind =]
lemma isEvolutionPDESolution_iff {d : ℕ} (L : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (Ω : Set (Fin d → ℝ)) (I : Set ℝ) :
    IsEvolutionPDESolution L u Ω I ↔
      ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun y ↦ u y t) x := by rfl

/-- Time-shifted spatio-temporal field `(x, t) ↦ u x (t + tStar)` centering `tStar` at `0`. -/
def timeShiftField {d : ℕ} (tStar : ℝ) (u : (Fin d → ℝ) → ℝ → ℝ)
    (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  u x (t + tStar)

lemma timeShiftField_def {d : ℕ} (tStar : ℝ) (u : (Fin d → ℝ) → ℝ → ℝ)
    (x : Fin d → ℝ) (t : ℝ) : timeShiftField tStar u x t = u x (t + tStar) := by rfl

@[simp, grind =]
lemma timeShiftField_apply {d : ℕ} (tStar : ℝ) (u : (Fin d → ℝ) → ℝ → ℝ)
    (x : Fin d → ℝ) (t : ℝ) : timeShiftField tStar u x t = u x (t + tStar) := by rfl

private lemma deriv_comp_affine_div (f : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0) (c x : ℝ) :
    deriv (fun z ↦ f ((z - c) / A)) x = A⁻¹ * deriv f ((x - c) / A) := by
  by_cases hf : DifferentiableAt ℝ f ((x - c) / A)
  · have hlin : HasDerivAt (fun z ↦ (z - c) / A) A⁻¹ x := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id x).sub_const c).div_const A
    have hcomp : HasDerivAt (fun z ↦ f ((z - c) / A)) (deriv f ((x - c) / A) * A⁻¹) x :=
      hf.hasDerivAt.comp x hlin
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ f ((z - c) / A)) x := by
      intro hg
      have hinv : DifferentiableAt ℝ (fun y ↦ A * y + c) ((x - c) / A) :=
        (differentiableAt_id.const_mul A).add_const c
      have hpt : A * ((x - c) / A) + c = x := by field_simp [hA]; ring
      have hg' : DifferentiableAt ℝ (fun z ↦ f ((z - c) / A)) (A * ((x - c) / A) + c) :=
        hpt.symm ▸ hg
      have hcomp := DifferentiableAt.comp (g := fun z ↦ f ((z - c) / A))
        (f := fun y ↦ A * y + c) ((x - c) / A) hg' hinv
      have heq : ((fun z ↦ f ((z - c) / A)) ∘ fun y ↦ A * y + c) = f := by
        ext y; change f (((A * y + c) - c) / A) = f y; congr 1; field_simp [hA]; ring
      exact hf (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Time derivative of `timeShiftField tStar u`. -/
lemma deriv_timeShiftField {d : ℕ} (tStar : ℝ) (u : (Fin d → ℝ) → ℝ → ℝ)
    (x : Fin d → ℝ) (t : ℝ) :
    deriv (timeShiftField tStar u x) t = deriv (u x) (t + tStar) := by
  have h := deriv_comp_affine_div (u x) one_ne_zero (-tStar) t
  have heq : (fun z ↦ u x ((z - -tStar) / 1)) = timeShiftField tStar u x := by
    ext z; simp [timeShiftField, sub_neg_eq_add]
  rw [heq] at h; simpa [sub_neg_eq_add] using h

/-- Autonomous evolution PDEs are invariant under time translation: `timeShiftField tStar u` solves
the PDE on `{t | t + tStar ∈ I}` if and only if `u` solves it on `I`. -/
theorem isEvolutionPDESolution_timeShiftField_iff {d : ℕ}
    (L : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) (tStar : ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (Ω : Set (Fin d → ℝ)) (I : Set ℝ) :
    IsEvolutionPDESolution L (timeShiftField tStar u) Ω {t | t + tStar ∈ I} ↔
      IsEvolutionPDESolution L u Ω I := by
  refine ⟨fun h x hx s hs ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · have hstep := h x hx (s - tStar) (by simpa using hs)
    rw [deriv_timeShiftField] at hstep
    simpa [timeShiftField, sub_add_cancel] using hstep
  · rw [deriv_timeShiftField]; exact h x hx (t + tStar) ht

/-- Sign factor `σ = sgn(t - tStar)` equal to `1` (`t > tStar`), `-1` (`t < tStar`), or `0`. -/
noncomputable def timeSign (t tStar : ℝ) : ℝ :=
  if tStar < t then 1 else if t < tStar then -1 else 0

lemma timeSign_def (t tStar : ℝ) :
    timeSign t tStar = if tStar < t then 1 else if t < tStar then -1 else 0 := by rfl

@[simp, grind =]
lemma timeSign_of_gt {t tStar : ℝ} (h : tStar < t) : timeSign t tStar = 1 := by simp [timeSign, h]

@[simp, grind =]
lemma timeSign_of_lt {t tStar : ℝ} (h : t < tStar) : timeSign t tStar = -1 := by
  simp [timeSign, not_lt.mpr h.le, h]

@[simp, grind =]
lemma timeSign_self (tStar : ℝ) : timeSign tStar tStar = 0 := by simp [timeSign]

/-- Away from `tStar`, `timeSign t tStar` has unit square. -/
theorem timeSign_sq_eq_one {t tStar : ℝ} (h : t ≠ tStar) : timeSign t tStar ^ 2 = 1 := by
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · simp [timeSign_of_lt hlt]
  · exact absurd rfl h
  · simp [timeSign_of_gt hgt]

/-- Away from `tStar`, `timeSign t tStar` is nonzero. -/
lemma timeSign_ne_zero {t tStar : ℝ} (h : t ≠ tStar) : timeSign t tStar ≠ 0 := by
  intro hz; have hsq := timeSign_sq_eq_one h; rw [hz, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

/-- Derivative of `s ↦ |s - tStar|` at any `t ≠ tStar` equals `timeSign t tStar`. -/
theorem deriv_abs_sub {t tStar : ℝ} (h : t ≠ tStar) :
    HasDerivAt (fun s ↦ |s - tStar|) (timeSign t tStar) t := by
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · rw [timeSign_of_lt hlt]
    have hbase : HasDerivAt (fun s ↦ tStar - s) (-1) t :=
      ((hasDerivAt_const t tStar).sub (hasDerivAt_id t)).congr_deriv (by ring)
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs
    simp [abs_of_neg (sub_neg.mpr hs)]
  · exact absurd rfl h
  · rw [timeSign_of_gt hgt]
    have hbase : HasDerivAt (fun s ↦ s - tStar) 1 t := by
      simpa using (hasDerivAt_id t).sub_const tStar
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with s hs
    exact abs_of_pos (sub_pos.mpr hs)

/-- Anisotropic self-similar spatial coordinate vector `ξ_i = x_i / |t - tStar| ^ (α i)`. -/
noncomputable def selfSimilarCoord {d : ℕ} (α : Fin d → ℝ) (tStar : ℝ)
    (x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ x i / |t - tStar| ^ α i

lemma selfSimilarCoord_def {d : ℕ} (α : Fin d → ℝ) (tStar : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    selfSimilarCoord α tStar x t = fun i ↦ x i / |t - tStar| ^ α i := by rfl

@[simp, grind =]
lemma selfSimilarCoord_apply {d : ℕ} (α : Fin d → ℝ) (tStar : ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    selfSimilarCoord α tStar x t i = x i / |t - tStar| ^ α i := by rfl

/-- Multi-dimensional anisotropic self-similar ansatz
`u(x, t) = |t - tStar| ^ β * F(selfSimilarCoord α tStar x t)`. -/
noncomputable def selfSimilarAnsatz {d : ℕ} (α : Fin d → ℝ) (β tStar : ℝ)
    (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  |t - tStar| ^ β * F (selfSimilarCoord α tStar x t)

lemma selfSimilarAnsatz_def {d : ℕ} (α : Fin d → ℝ) (β tStar : ℝ)
    (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    selfSimilarAnsatz α β tStar F x t =
      |t - tStar| ^ β * F (selfSimilarCoord α tStar x t) := by rfl

@[simp, grind =]
lemma selfSimilarAnsatz_apply {d : ℕ} (α : Fin d → ℝ) (β tStar : ℝ)
    (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    selfSimilarAnsatz α β tStar F x t =
      |t - tStar| ^ β * F (selfSimilarCoord α tStar x t) := by rfl

private lemma partial_deriv_eq_fderiv_single {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    {ξ : Fin d → ℝ} (hF : DifferentiableAt ℝ F ξ) (i : Fin d) :
    deriv (fun s ↦ F (Function.update ξ i s)) (ξ i) = (fderiv ℝ F ξ) (Pi.single i 1) := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - ξ i) 1 (ξ i) := by
    simpa using (hasDerivAt_id (ξ i)).sub_const (ξ i)
  have hcurve : HasDerivAt (fun s ↦ Function.update ξ i s) (Pi.single i 1) (ξ i) := by
    refine ((hsub.smul_const (Pi.single i (1 : ℝ))).const_add ξ).congr_deriv
      (by simp [one_smul]) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ext j; by_cases hji : j = i
    · subst hji; simp [Function.update]
    · simp [Function.update, hji]
  have hcomp : HasDerivAt (fun s ↦ F (Function.update ξ i s))
      ((fderiv ℝ F ξ) (Pi.single i 1)) (ξ i) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s ↦ Function.update ξ i s)
      (ξ i) hF.hasFDerivAt hcurve (Function.update_eq_self i ξ).symm
  exact hcomp.deriv

private lemma hasDerivAt_selfSimilarCoord {d : ℕ} (α : Fin d → ℝ) {t tStar : ℝ}
    (ht : t ≠ tStar) (x : Fin d → ℝ) :
    HasDerivAt (selfSimilarCoord α tStar x)
      (fun i ↦ -timeSign t tStar * |t - tStar|⁻¹ * (α i * selfSimilarCoord α tStar x t i)) t := by
  have hr : 0 < |t - tStar| := abs_pos.mpr (sub_ne_zero.mpr ht)
  rw [hasDerivAt_pi]; intro i
  have hrpow : HasDerivAt (fun s ↦ |s - tStar| ^ (-α i))
      ((-α i) * |t - tStar| ^ (-α i - 1) * timeSign t tStar) t :=
    ((deriv_abs_sub ht).rpow_const (Or.inl hr.ne')).congr_deriv (by ring)
  have hcongr : HasDerivAt (fun s ↦ selfSimilarCoord α tStar x s i)
      (x i * ((-α i) * |t - tStar| ^ (-α i - 1) * timeSign t tStar)) t := by
    refine (hrpow.const_mul (x i)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht] with s _
    simp [selfSimilarCoord, Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
  refine hcongr.congr_deriv ?_
  rw [show -α i - 1 = -α i + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one,
    selfSimilarCoord_apply, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  ring

/-- Exact `HasDerivAt` formula for the multi-dimensional anisotropic self-similar ansatz away from
`t = tStar`. -/
theorem hasDerivAt_selfSimilarAnsatz {d : ℕ} (α : Fin d → ℝ) (β tStar : ℝ)
    {F : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ) {t : ℝ} (ht : t ≠ tStar)
    (hF : DifferentiableAt ℝ F (selfSimilarCoord α tStar x t)) :
    HasDerivAt (selfSimilarAnsatz α β tStar F x)
      (timeSign t tStar * |t - tStar| ^ (β - 1) *
        (β * F (selfSimilarCoord α tStar x t) -
          ∑ i : Fin d, α i * selfSimilarCoord α tStar x t i *
            deriv (fun s ↦ F (Function.update (selfSimilarCoord α tStar x t) i s))
              (selfSimilarCoord α tStar x t i))) t := by
  set ξ := selfSimilarCoord α tStar x t
  have hr : 0 < |t - tStar| := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hpow : HasDerivAt (fun s ↦ |s - tStar| ^ β)
      (β * |t - tStar| ^ (β - 1) * timeSign t tStar) t :=
    ((deriv_abs_sub ht).rpow_const (Or.inl hr.ne')).congr_deriv (by ring)
  set v : Fin d → ℝ := fun i ↦ -timeSign t tStar * |t - tStar|⁻¹ * (α i * ξ i)
  have hFcomp : HasDerivAt (fun s ↦ F (selfSimilarCoord α tStar x s)) ((fderiv ℝ F ξ) v) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_selfSimilarCoord α ht x)
  refine (hpow.mul hFcomp).congr_deriv ?_
  have hv_decomp : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hfderiv : (fderiv ℝ F ξ) v =
      ∑ i : Fin d, v i * deriv (fun s ↦ F (Function.update ξ i s)) (ξ i) := by
    conv_lhs => rw [hv_decomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, partial_deriv_eq_fderiv_single hF i]
  have hrpow_inv : |t - tStar| ^ β * |t - tStar|⁻¹ = |t - tStar| ^ (β - 1) := by
    rw [show β - 1 = β + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one]
  have hsum : |t - tStar| ^ β *
      (∑ i : Fin d, v i * deriv (fun s ↦ F (Function.update ξ i s)) (ξ i)) =
      -timeSign t tStar * |t - tStar| ^ (β - 1) *
        ∑ i : Fin d, α i * ξ i * deriv (fun s ↦ F (Function.update ξ i s)) (ξ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v]
    rw [show |t - tStar| ^ β * (-timeSign t tStar * |t - tStar|⁻¹ * (α i * ξ i) *
          deriv (fun s ↦ F (Function.update ξ i s)) (ξ i)) =
        -timeSign t tStar * (|t - tStar| ^ β * |t - tStar|⁻¹) *
          (α i * ξ i * deriv (fun s ↦ F (Function.update ξ i s)) (ξ i)) by ring, hrpow_inv]
  rw [hfderiv, hsum]; ring

/-- Chain-rule time-derivative formula for the multi-dimensional anisotropic self-similar ansatz
away from `t = tStar`. -/
theorem deriv_selfSimilarAnsatz {d : ℕ} (α : Fin d → ℝ) (β tStar : ℝ)
    {F : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ) {t : ℝ} (ht : t ≠ tStar)
    (hF : DifferentiableAt ℝ F (selfSimilarCoord α tStar x t)) :
    deriv (selfSimilarAnsatz α β tStar F x) t =
      timeSign t tStar * |t - tStar| ^ (β - 1) *
        (β * F (selfSimilarCoord α tStar x t) -
          ∑ i : Fin d, α i * selfSimilarCoord α tStar x t i *
            deriv (fun s ↦ F (Function.update (selfSimilarCoord α tStar x t) i s))
              (selfSimilarCoord α tStar x t i)) :=
  (hasDerivAt_selfSimilarAnsatz α β tStar x ht hF).deriv

/-- Stationary profile reduction for the anisotropic self-similar ansatz when `L` scales the
ansatz with exponent `β - 1` at `(x, t)` (`t ≠ tStar`). -/
theorem selfSimilarAnsatz_pde_iff {d : ℕ} (L : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (α : Fin d → ℝ) (β tStar : ℝ) {F : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ) {t : ℝ}
    (ht : t ≠ tStar) (hF : DifferentiableAt ℝ F (selfSimilarCoord α tStar x t))
    (hScale : L (fun y ↦ selfSimilarAnsatz α β tStar F y t) x =
      |t - tStar| ^ (β - 1) * L F (selfSimilarCoord α tStar x t)) :
    deriv (selfSimilarAnsatz α β tStar F x) t =
      L (fun y ↦ selfSimilarAnsatz α β tStar F y t) x ↔
      timeSign t tStar *
        (β * F (selfSimilarCoord α tStar x t) -
          ∑ i : Fin d, α i * selfSimilarCoord α tStar x t i *
            deriv (fun s ↦ F (Function.update (selfSimilarCoord α tStar x t) i s))
              (selfSimilarCoord α tStar x t i)) =
        L F (selfSimilarCoord α tStar x t) := by
  rw [deriv_selfSimilarAnsatz α β tStar x ht hF, hScale]
  set ξ := selfSimilarCoord α tStar x t
  have hr : 0 < |t - tStar| := abs_pos.mpr (sub_ne_zero.mpr ht)
  rw [show timeSign t tStar * |t - tStar| ^ (β - 1) *
        (β * F ξ - ∑ i : Fin d, α i * ξ i * deriv (fun s ↦ F (Function.update ξ i s)) (ξ i)) =
      |t - tStar| ^ (β - 1) * (timeSign t tStar *
        (β * F ξ - ∑ i : Fin d, α i * ξ i *
          deriv (fun s ↦ F (Function.update ξ i s)) (ξ i))) by ring]
  exact mul_right_inj' (Real.rpow_pos_of_pos hr (β - 1)).ne'

end AutonomousAndSelfSimilar

/-! ### One-Dimensional Scale-Shift Equivariance and Dynamic Space-Time Rescaling -/

section DynamicRescaling1D

/-- Pointwise satisfaction of a 1D autonomous evolution PDE `∂_t u(x, t) = L(u(·, t))(x)`. -/
def IsEvolutionPDESolution1D (L : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun z ↦ u z t) x

lemma isEvolutionPDESolution1D_def (L : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsEvolutionPDESolution1D L u Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun z ↦ u z t) x) := by rfl

@[simp, grind =]
lemma isEvolutionPDESolution1D_iff (L : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsEvolutionPDESolution1D L u Ω I ↔
      ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = L (fun z ↦ u z t) x := by rfl

/-- Spatial profile `x ↦ B * f ((x - c) / A)` scaled in width by `A`, amplitude by `B`, and
translated by `c`. -/
noncomputable def scaleShiftProfile (A B c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  B * f ((x - c) / A)

lemma scaleShiftProfile_def (A B c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scaleShiftProfile A B c f x = B * f ((x - c) / A) := by rfl

@[simp, grind =]
lemma scaleShiftProfile_apply (A B c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scaleShiftProfile A B c f x = B * f ((x - c) / A) := by rfl

/-- Scale-shift equivariance of a 1D spatial operator `L` with exponents `(a, b)` for `A, B > 0`. -/
def IsScaleShiftEquivariant (L : (ℝ → ℝ) → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃A B : ℝ⦄, 0 < A → 0 < B → ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
    L (scaleShiftProfile A B c f) x = A ^ a * B ^ b * L f ((x - c) / A)

lemma isScaleShiftEquivariant_def (L : (ℝ → ℝ) → ℝ → ℝ) (a b : ℝ) :
    IsScaleShiftEquivariant L a b =
      (∀ ⦃A B : ℝ⦄, 0 < A → 0 < B → ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
        L (scaleShiftProfile A B c f) x = A ^ a * B ^ b * L f ((x - c) / A)) := by rfl

lemma isScaleShiftEquivariant_iff (L : (ℝ → ℝ) → ℝ → ℝ) (a b : ℝ) :
    IsScaleShiftEquivariant L a b ↔
      ∀ ⦃A B : ℝ⦄, 0 < A → 0 < B → ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
        L (scaleShiftProfile A B c f) x = A ^ a * B ^ b * L f ((x - c) / A) := by rfl

/-- Spatial translation equivariance `L (fun z ↦ f (z - c)) x = L f (x - c)` of a 1D operator. -/
def IsTranslationEquivariant (L : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), L (fun z ↦ f (z - c)) x = L f (x - c)

lemma isTranslationEquivariant_def (L : (ℝ → ℝ) → ℝ → ℝ) :
    IsTranslationEquivariant L =
      (∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), L (fun z ↦ f (z - c)) x = L f (x - c)) := by rfl

lemma isTranslationEquivariant_iff (L : (ℝ → ℝ) → ℝ → ℝ) :
    IsTranslationEquivariant L ↔
      ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), L (fun z ↦ f (z - c)) x = L f (x - c) := by rfl

/-- Specializing `IsScaleShiftEquivariant L a b` to `A = 1`, `B = 1` gives translation
equivariance. -/
theorem IsScaleShiftEquivariant.isTranslationEquivariant {L : (ℝ → ℝ) → ℝ → ℝ} {a b : ℝ}
    (h : IsScaleShiftEquivariant L a b) : IsTranslationEquivariant L := by
  intro c f x
  have hprof : scaleShiftProfile 1 1 c f = fun z ↦ f (z - c) := by ext z; simp [scaleShiftProfile]
  simpa [hprof] using h zero_lt_one zero_lt_one c f x

/-- Co-moving and rescaled spatial coordinate `y(x, τ) = (x - c(τ)) / A(τ)`. -/
noncomputable def rescaledCoord (A c : ℝ → ℝ) (x τ : ℝ) : ℝ := (x - c τ) / A τ

lemma rescaledCoord_def (A c : ℝ → ℝ) (x τ : ℝ) :
    rescaledCoord A c x τ = (x - c τ) / A τ := by rfl

@[simp, grind =]
lemma rescaledCoord_apply (A c : ℝ → ℝ) (x τ : ℝ) :
    rescaledCoord A c x τ = (x - c τ) / A τ := by rfl

/-- Dynamically scaled and shifted ansatz `u(x, t) = B(τ(t)) * w((x - c(τ(t))) / A(τ(t)), τ(t))`. -/
noncomputable def dynamicAnsatz (A B c τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  B (τ t) * w (rescaledCoord A c x (τ t)) (τ t)

lemma dynamicAnsatz_def (A B c τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    dynamicAnsatz A B c τ w x t = B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) := by rfl

@[simp, grind =]
lemma dynamicAnsatz_apply (A B c τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    dynamicAnsatz A B c τ w x t = B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) := by rfl

lemma dynamicAnsatz_spatial_eq_scaleShiftProfile (A B c τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    (fun z ↦ dynamicAnsatz A B c τ w z t) =
      scaleShiftProfile (A (τ t)) (B (τ t)) (c (τ t)) (fun y ↦ w y (τ t)) := by rfl

/-- Logarithmic growth/decay rate `(∂_τ f)(τ) / f(τ)` of a modulation parameter `f`. -/
noncomputable def logRate (f : ℝ → ℝ) (τ : ℝ) : ℝ := deriv f τ / f τ

lemma logRate_def (f : ℝ → ℝ) (τ : ℝ) : logRate f τ = deriv f τ / f τ := by rfl

@[simp, grind =]
lemma logRate_apply (f : ℝ → ℝ) (τ : ℝ) : logRate f τ = deriv f τ / f τ := by rfl

/-- Rescaled-time Jacobian `σ * A(τ) ^ a * B(τ) ^ (b - 1)` governing `∂_t τ`. -/
noncomputable def rescaledTimeRate (σ a b : ℝ) (A B : ℝ → ℝ) (τ : ℝ) : ℝ :=
  σ * (A τ) ^ a * (B τ) ^ (b - 1)

lemma rescaledTimeRate_def (σ a b : ℝ) (A B : ℝ → ℝ) (τ : ℝ) :
    rescaledTimeRate σ a b A B τ = σ * (A τ) ^ a * (B τ) ^ (b - 1) := by rfl

@[simp, grind =]
lemma rescaledTimeRate_apply (σ a b : ℝ) (A B : ℝ → ℝ) (τ : ℝ) :
    rescaledTimeRate σ a b A B τ = σ * (A τ) ^ a * (B τ) ^ (b - 1) := by rfl

private lemma fderiv_uncurry_apply {w : ℝ → ℝ → ℝ} {y s₀ : ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (y, s₀)) (vy vs : ℝ) :
    (fderiv ℝ (Function.uncurry w) (y, s₀)) (vy, vs) =
      deriv (fun z ↦ w z s₀) y * vy + deriv (w y) s₀ * vs := by
  have hy_in : HasDerivAt (fun z : ℝ ↦ (z, s₀)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s₀)
  have hs_in : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) s₀ :=
    (hasDerivAt_const s₀ y).prodMk (hasDerivAt_id s₀)
  have hy : HasDerivAt (fun z ↦ w z s₀) ((fderiv ℝ (Function.uncurry w) (y, s₀)) (1, 0)) y :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry w) (f := fun z : ℝ ↦ (z, s₀))
      y hw.hasFDerivAt hy_in rfl
  have hs : HasDerivAt (w y) ((fderiv ℝ (Function.uncurry w) (y, s₀)) (0, 1)) s₀ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry w) (f := fun s : ℝ ↦ (y, s))
      s₀ hw.hasFDerivAt hs_in rfl
  have hdecomp : ((vy, vs) : ℝ × ℝ) = vy • ((1 : ℝ), (0 : ℝ)) + vs • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy.deriv, hs.deriv]; ring

/-- Exact `HasDerivAt` formula for `t ↦ dynamicAnsatz A B c τ w x t`. -/
theorem hasDerivAt_dynamicAnsatz {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : A (τ t) ≠ 0) (hDiffA : DifferentiableAt ℝ A (τ t))
    (hDiffB : DifferentiableAt ℝ B (τ t)) (hDiffc : DifferentiableAt ℝ c (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t)) :
    HasDerivAt (dynamicAnsatz A B c τ w x)
      ((deriv B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) +
          B (τ t) * deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) *
            ((-deriv c (τ t) - deriv A (τ t) * rescaledCoord A c x (τ t)) / A (τ t)) +
          B (τ t) * deriv (w (rescaledCoord A c x (τ t))) (τ t)) * deriv τ t) t := by
  set s₀ := τ t
  set y := rescaledCoord A c x s₀
  have hy_coord : HasDerivAt (rescaledCoord A c x)
      ((-deriv c s₀ - deriv A s₀ * y) / A s₀) s₀ := by
    have hnum : HasDerivAt (fun s ↦ x - c s) (-deriv c s₀) s₀ :=
      ((hasDerivAt_const s₀ x).sub hDiffc.hasDerivAt).congr_deriv (by ring)
    refine (hnum.div hDiffA.hasDerivAt hA).congr_deriv ?_
    have hxy : x - c s₀ = y * A s₀ := (div_mul_cancel₀ (x - c s₀) hA).symm
    rw [hxy]; field_simp [hA]
  have hcurve : HasDerivAt (fun s : ℝ ↦ (rescaledCoord A c x s, s))
      ((-deriv c s₀ - deriv A s₀ * y) / A s₀, 1) s₀ :=
    hy_coord.prodMk (hasDerivAt_id s₀)
  have hw_comp : HasDerivAt (fun s ↦ w (rescaledCoord A c x s) s)
      ((fderiv ℝ (Function.uncurry w) (y, s₀))
        ((-deriv c s₀ - deriv A s₀ * y) / A s₀, 1)) s₀ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry w)
      (f := fun s : ℝ ↦ (rescaledCoord A c x s, s)) s₀ hDiffw.hasFDerivAt hcurve rfl
  have hw_tau := hw_comp.congr_deriv (by rw [fderiv_uncurry_apply hDiffw, mul_one])
  exact ((hDiffB.hasDerivAt.mul hw_tau).congr_deriv (by ring)).comp t hDiffτ.hasDerivAt

/-- Chain-rule time-derivative formula for `dynamicAnsatz A B c τ w x` at `(x, t)`. -/
theorem deriv_t_dynamicAnsatz {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : A (τ t) ≠ 0) (hDiffA : DifferentiableAt ℝ A (τ t))
    (hDiffB : DifferentiableAt ℝ B (τ t)) (hDiffc : DifferentiableAt ℝ c (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t =
      (deriv B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) +
          B (τ t) * deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) *
            ((-deriv c (τ t) - deriv A (τ t) * rescaledCoord A c x (τ t)) / A (τ t)) +
          B (τ t) * deriv (w (rescaledCoord A c x (τ t))) (τ t)) * deriv τ t :=
  (hasDerivAt_dynamicAnsatz hA hDiffA hDiffB hDiffc hDiffτ hDiffw).deriv

/-- Equivalence between `∂_t u = L(u)` for `u = dynamicAnsatz A B c τ w` and the unnormalized
transformed PDE under `IsScaleShiftEquivariant L a b`. -/
theorem transformed_pde_iff {L : (ℝ → ℝ) → ℝ → ℝ} {a b : ℝ}
    (hEq : IsScaleShiftEquivariant L a b) {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t = L (fun z ↦ dynamicAnsatz A B c τ w z t) x ↔
      (deriv B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) +
          B (τ t) * deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) *
            ((-deriv c (τ t) - deriv A (τ t) * rescaledCoord A c x (τ t)) / A (τ t)) +
          B (τ t) * deriv (w (rescaledCoord A c x (τ t))) (τ t)) * deriv τ t =
        (A (τ t)) ^ a * (B (τ t)) ^ b *
          L (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) := by
  rw [deriv_t_dynamicAnsatz hA.ne' hDiffA hDiffB hDiffc hDiffτ hDiffw,
    dynamicAnsatz_spatial_eq_scaleShiftProfile, hEq hA hB (c (τ t)) (fun z ↦ w z (τ t)) x]; rfl

/-- Equivalence between the original PDE and the rescaled PDE when
`deriv τ t = rescaledTimeRate σ a b A B (τ t)` for an arbitrary factor `σ : ℝ`. -/
theorem transformed_pde_final_iff_of_sigma {L : (ℝ → ℝ) → ℝ → ℝ} {a b σ : ℝ}
    (hEq : IsScaleShiftEquivariant L a b) {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t))
    (hτ : deriv τ t = rescaledTimeRate σ a b A B (τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t = L (fun z ↦ dynamicAnsatz A B c τ w z t) x ↔
      σ * (logRate B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) -
          logRate A (τ t) * rescaledCoord A c x (τ t) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) -
          (deriv c (τ t) / A (τ t)) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) +
          deriv (w (rescaledCoord A c x (τ t))) (τ t)) =
        L (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) := by
  rw [transformed_pde_iff hEq hA hB hDiffA hDiffB hDiffc hDiffτ hDiffw, hτ]
  set s₀ := τ t
  set y := rescaledCoord A c x s₀
  have hScale_pos : 0 < (A s₀) ^ a * (B s₀) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b)
  have hBpow : B s₀ * (B s₀) ^ (b - 1) = (B s₀) ^ b := by
    calc B s₀ * (B s₀) ^ (b - 1) = (B s₀) ^ (1 : ℝ) * (B s₀) ^ (b - 1) := by rw [Real.rpow_one]
      _ = (B s₀) ^ ((1 : ℝ) + (b - 1)) := (Real.rpow_add hB 1 (b - 1)).symm
      _ = (B s₀) ^ b := by ring_nf
  have hinner :
      deriv B s₀ * w y s₀ +
          B s₀ * deriv (fun z ↦ w z s₀) y * ((-deriv c s₀ - deriv A s₀ * y) / A s₀) +
          B s₀ * deriv (w y) s₀ =
        B s₀ * (logRate B s₀ * w y s₀ - logRate A s₀ * y * deriv (fun z ↦ w z s₀) y -
          (deriv c s₀ / A s₀) * deriv (fun z ↦ w z s₀) y + deriv (w y) s₀) := by
    simp only [logRate]; field_simp [hA.ne', hB.ne']; ring
  rw [hinner, rescaledTimeRate_apply,
    show B s₀ * (logRate B s₀ * w y s₀ - logRate A s₀ * y * deriv (fun z ↦ w z s₀) y -
        deriv c s₀ / A s₀ * deriv (fun z ↦ w z s₀) y + deriv (w y) s₀) *
      (σ * A s₀ ^ a * B s₀ ^ (b - 1)) =
      A s₀ ^ a * (B s₀ * B s₀ ^ (b - 1)) *
        (σ * (logRate B s₀ * w y s₀ - logRate A s₀ * y * deriv (fun z ↦ w z s₀) y -
          deriv c s₀ / A s₀ * deriv (fun z ↦ w z s₀) y + deriv (w y) s₀)) by ring, hBpow]
  exact mul_right_inj' hScale_pos.ne'

/-- Equivalence between the original PDE and the transformed PDE with `σ = timeSign t tStar`. -/
theorem transformed_pde_final_iff {L : (ℝ → ℝ) → ℝ → ℝ} {a b : ℝ}
    (hEq : IsScaleShiftEquivariant L a b) {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t tStar : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t))
    (hτ : deriv τ t = rescaledTimeRate (timeSign t tStar) a b A B (τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t = L (fun z ↦ dynamicAnsatz A B c τ w z t) x ↔
      timeSign t tStar * (logRate B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) -
          logRate A (τ t) * rescaledCoord A c x (τ t) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) -
          (deriv c (τ t) / A (τ t)) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) +
          deriv (w (rescaledCoord A c x (τ t))) (τ t)) =
        L (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) :=
  transformed_pde_final_iff_of_sigma hEq hA hB hDiffA hDiffB hDiffc hDiffτ hDiffw hτ

/-- Explicit isolation of `∂_τ w(y, τ(t))` from the transformed PDE for any sign factor `σ`
satisfying `σ ^ 2 = 1` (such as `σ = 1` or `σ = -1`). -/
theorem deriv_tau_transformed_pde_iff_of_sq_eq_one {L : (ℝ → ℝ) → ℝ → ℝ} {a b σ : ℝ}
    (hEq : IsScaleShiftEquivariant L a b) (hσ : σ ^ 2 = 1)
    {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t))
    (hτ : deriv τ t = rescaledTimeRate σ a b A B (τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t = L (fun z ↦ dynamicAnsatz A B c τ w z t) x ↔
      deriv (w (rescaledCoord A c x (τ t))) (τ t) =
        σ * L (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) -
          logRate B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) +
          logRate A (τ t) * rescaledCoord A c x (τ t) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) +
          (deriv c (τ t) / A (τ t)) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) := by
  rw [transformed_pde_final_iff_of_sigma hEq hA hB hDiffA hDiffB hDiffc hDiffτ hDiffw hτ]
  set s₀ := τ t
  set y := rescaledCoord A c x s₀
  set P := logRate B s₀ * w y s₀ - logRate A s₀ * y * deriv (fun z ↦ w z s₀) y -
    (deriv c s₀ / A s₀) * deriv (fun z ↦ w z s₀) y
  have hσ_ne : σ ≠ 0 := fun hz ↦ zero_ne_one (by rw [hz, zero_pow two_ne_zero] at hσ; exact hσ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : σ * (σ * (P + deriv (w y) s₀)) = σ * L (fun z ↦ w z s₀) y := congrArg (σ * ·) h
    rw [show σ * (σ * (P + deriv (w y) s₀)) = σ ^ 2 * (P + deriv (w y) s₀) by ring,
      hσ, one_mul] at hmul
    simp only [P] at hmul; linarith
  · apply mul_left_cancel₀ hσ_ne
    rw [show σ * (σ * (P + deriv (w y) s₀)) = σ ^ 2 * (P + deriv (w y) s₀) by ring, hσ, one_mul]
    simp only [P]; linarith

/-- Explicit `∂_τ w` evolution form of the transformed PDE with `σ = timeSign t tStar` for
`t ≠ tStar`. -/
theorem deriv_tau_transformed_pde_iff {L : (ℝ → ℝ) → ℝ → ℝ} {a b : ℝ}
    (hEq : IsScaleShiftEquivariant L a b) {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t tStar : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t))
    (ht : t ≠ tStar)
    (hτ : deriv τ t = rescaledTimeRate (timeSign t tStar) a b A B (τ t)) :
    deriv (dynamicAnsatz A B c τ w x) t = L (fun z ↦ dynamicAnsatz A B c τ w z t) x ↔
      deriv (w (rescaledCoord A c x (τ t))) (τ t) =
        timeSign t tStar * L (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) -
          logRate B (τ t) * w (rescaledCoord A c x (τ t)) (τ t) +
          logRate A (τ t) * rescaledCoord A c x (τ t) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) +
          (deriv c (τ t) / A (τ t)) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) :=
  deriv_tau_transformed_pde_iff_of_sq_eq_one hEq (timeSign_sq_eq_one ht) hA hB
    hDiffA hDiffB hDiffc hDiffτ hDiffw hτ

end DynamicRescaling1D

/-! ### Algebraic Closure Strategies: Pinning, Mass Conservation, and Variational Templates -/

section AlgebraicClosures

/-- Pointwise spatial pinning residual `f yStar - wStar` anchoring `f` to `wStar` at `yStar`. -/
def pinningConstraint (yStar wStar : ℝ) (f : ℝ → ℝ) : ℝ := f yStar - wStar

lemma pinningConstraint_def (yStar wStar : ℝ) (f : ℝ → ℝ) :
    pinningConstraint yStar wStar f = f yStar - wStar := by rfl

@[simp, grind =]
lemma pinningConstraint_apply (yStar wStar : ℝ) (f : ℝ → ℝ) :
    pinningConstraint yStar wStar f = f yStar - wStar := by rfl

@[grind =]
theorem pinningConstraint_eq_zero_iff (yStar wStar : ℝ) (f : ℝ → ℝ) :
    pinningConstraint yStar wStar f = 0 ↔ f yStar = wStar := sub_eq_zero

/-- Total spatial mass conservation residual `(∫ y : ℝ, f y) - K` on `ℝ`. -/
noncomputable def massConstraint (K : ℝ) (f : ℝ → ℝ) : ℝ := (∫ y : ℝ, f y) - K

lemma massConstraint_def (K : ℝ) (f : ℝ → ℝ) :
    massConstraint K f = (∫ y : ℝ, f y) - K := by rfl

@[simp, grind =]
lemma massConstraint_apply (K : ℝ) (f : ℝ → ℝ) :
    massConstraint K f = (∫ y : ℝ, f y) - K := by rfl

@[grind =]
theorem massConstraint_eq_zero_iff (K : ℝ) (f : ℝ → ℝ) :
    massConstraint K f = 0 ↔ (∫ y : ℝ, f y) = K := sub_eq_zero

/-- Nondegenerate scaling (`A ≠ 0`, `B ≠ 0`) and translation preserve Lebesgue integrability on
`ℝ`. -/
theorem integrable_scaleShiftProfile_iff {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (c : ℝ)
    (f : ℝ → ℝ) :
    MeasureTheory.Integrable (scaleShiftProfile A B c f) ↔ MeasureTheory.Integrable f := by
  have hmul : MeasureTheory.Integrable (scaleShiftProfile A B c f) ↔
      MeasureTheory.Integrable (fun x ↦ f ((x - c) / A)) :=
    ⟨fun h ↦ (h.const_mul B⁻¹).congr (Filter.Eventually.of_forall fun x ↦ by
      simp [scaleShiftProfile, inv_mul_cancel_left₀ hB]), fun h ↦ h.const_mul B⟩
  have hshift : MeasureTheory.Integrable (fun x ↦ f ((x - c) / A)) ↔
      MeasureTheory.Integrable (fun z ↦ f (z / A)) :=
    ⟨fun h ↦ by simpa [add_sub_cancel_right] using h.comp_add_right c,
      fun h ↦ h.comp_sub_right c⟩
  exact hmul.trans (hshift.trans (MeasureTheory.integrable_comp_div_iff f hA))

/-- Total mass of `scaleShiftProfile A B c f` over `ℝ` scales by `A * B` for `0 < A`. -/
theorem integral_scaleShiftProfile {A : ℝ} (hA : 0 < A) (B c : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, scaleShiftProfile A B c f x) = A * B * ∫ y : ℝ, f y := by
  simp only [scaleShiftProfile]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun z ↦ f (z / A)) c,
    MeasureTheory.Measure.integral_comp_div f A, abs_of_pos hA, smul_eq_mul]
  ring

/-- When `0 < A` and `A * B = 1`, `scaleShiftProfile A B c` preserves total spatial mass on `ℝ`. -/
theorem integral_scaleShiftProfile_of_mul_eq_one {A B : ℝ} (hA : 0 < A) (hAB : A * B = 1)
    (c : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, scaleShiftProfile A B c f x) = ∫ y : ℝ, f y := by
  rw [integral_scaleShiftProfile hA B c f, hAB, one_mul]

/-- Under `0 < A` and `A * B = 1`, `massConstraint` is invariant under `scaleShiftProfile`. -/
theorem massConstraint_scaleShiftProfile_of_mul_eq_one {A B : ℝ} (hA : 0 < A) (hAB : A * B = 1)
    (c K : ℝ) (f : ℝ → ℝ) :
    massConstraint K (scaleShiftProfile A B c f) = massConstraint K f := by
  simp only [massConstraint]; rw [integral_scaleShiftProfile_of_mul_eq_one hA hAB c f]

/-- `L^2` template-mismatch functional
`E(A, B, c) = ∫_{yMin}^{yMax} (w(x) - B * T((x - c) / A))^2 dx` on `[yMin, yMax]`. -/
noncomputable def templateMismatch (yMin yMax : ℝ) (w T : ℝ → ℝ) (A B c : ℝ) : ℝ :=
  ∫ x in yMin..yMax, (w x - B * T ((x - c) / A)) ^ 2

lemma templateMismatch_def (yMin yMax : ℝ) (w T : ℝ → ℝ) (A B c : ℝ) :
    templateMismatch yMin yMax w T A B c =
      ∫ x in yMin..yMax, (w x - B * T ((x - c) / A)) ^ 2 := by rfl

/-- Scale orthogonality residual `∫_{yMin}^{yMax} (w(y) - T(y)) y ∂_y T(y) dy`. -/
noncomputable def templateScaleResidual (yMin yMax : ℝ) (w T : ℝ → ℝ) : ℝ :=
  ∫ y in yMin..yMax, (w y - T y) * y * deriv T y

lemma templateScaleResidual_def (yMin yMax : ℝ) (w T : ℝ → ℝ) :
    templateScaleResidual yMin yMax w T =
      ∫ y in yMin..yMax, (w y - T y) * y * deriv T y := by rfl

/-- Amplitude orthogonality residual `∫_{yMin}^{yMax} (w(y) - T(y)) T(y) dy`. -/
noncomputable def templateAmpResidual (yMin yMax : ℝ) (w T : ℝ → ℝ) : ℝ :=
  ∫ y in yMin..yMax, (w y - T y) * T y

lemma templateAmpResidual_def (yMin yMax : ℝ) (w T : ℝ → ℝ) :
    templateAmpResidual yMin yMax w T = ∫ y in yMin..yMax, (w y - T y) * T y := by rfl

/-- Translation orthogonality residual `∫_{yMin}^{yMax} (w(y) - T(y)) ∂_y T(y) dy`. -/
noncomputable def templateShiftResidual (yMin yMax : ℝ) (w T : ℝ → ℝ) : ℝ :=
  ∫ y in yMin..yMax, (w y - T y) * deriv T y

lemma templateShiftResidual_def (yMin yMax : ℝ) (w T : ℝ → ℝ) :
    templateShiftResidual yMin yMax w T = ∫ y in yMin..yMax, (w y - T y) * deriv T y := by rfl

private lemma hasDerivAt_intervalIntegral_of_contOn (yMin yMax p₀ r : ℝ) (hr : 0 < r)
    (F F' : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (h_deriv : ∀ x ∈ Set.uIcc yMin yMax, ∀ p ∈ Set.Icc (p₀ - r) (p₀ + r),
      HasDerivAt (fun q ↦ F q x) (F' p x) p) :
    HasDerivAt (fun p ↦ ∫ x in yMin..yMax, F p x) (∫ x in yMin..yMax, F' p₀ x) p₀ := by
  set s := Set.Icc (p₀ - r) (p₀ + r)
  set K := s ×ˢ Set.uIcc yMin yMax
  have hs_nhds : s ∈ nhds p₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hp₀ : p₀ ∈ s := ⟨by linarith, by linarith⟩
  have hFp : ∀ p ∈ s, ContinuousOn (F p) (Set.uIcc yMin yMax) := fun p hp ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hp, hx⟩
  have hF'p₀ : ContinuousOn (F' p₀) (Set.uIcc yMin yMax) :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hp₀, hx⟩
  have hK_ne : K.Nonempty := ⟨(p₀, yMin), hp₀, Set.left_mem_uIcc⟩
  obtain ⟨qMax, _, hqMax⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_isMaxOn hK_ne hF'.norm
  have hF_meas : ∀ᶠ p in nhds p₀, MeasureTheory.AEStronglyMeasurable (F p)
      (MeasureTheory.volume.restrict (Set.uIoc yMin yMax)) := by
    filter_upwards [hs_nhds] with p hp
    exact ((hFp p hp).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' p₀)
      (MeasureTheory.volume.restrict (Set.uIoc yMin yMax)) :=
    (hF'p₀.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc yMin yMax →
      ∀ p ∈ s, ‖F' p x‖ ≤ ‖Function.uncurry F' qMax‖ :=
    Filter.Eventually.of_forall fun x hx p hp ↦
      isMaxOn_iff.mp hqMax (p, x) ⟨hp, Set.uIoc_subset_uIcc hx⟩
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc yMin yMax →
      ∀ p ∈ s, HasDerivAt (fun q ↦ F q x) (F' p x) p :=
    Filter.Eventually.of_forall fun x hx p hp ↦ h_deriv x (Set.uIoc_subset_uIcc hx) p hp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas (hFp p₀ hp₀).intervalIntegrable hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma hasDerivAt_template_param (yMin yMax p₀ r : ℝ) (hr : 0 < r)
    {w T : ℝ → ℝ} (hw : Continuous w) (hT : ContDiff ℝ 1 T)
    (β β' : ℝ → ℝ) (φ φ' : ℝ → ℝ → ℝ)
    (hβ_cont : ContinuousOn β (Set.Icc (p₀ - r) (p₀ + r)))
    (hβ'_cont : ContinuousOn β' (Set.Icc (p₀ - r) (p₀ + r)))
    (hβ_deriv : ∀ p ∈ Set.Icc (p₀ - r) (p₀ + r), HasDerivAt β (β' p) p)
    (hφ_cont : ContinuousOn (Function.uncurry φ)
      (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (hφ'_cont : ContinuousOn (Function.uncurry φ')
      (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (hφ_deriv : ∀ x ∈ Set.uIcc yMin yMax, ∀ p ∈ Set.Icc (p₀ - r) (p₀ + r),
      HasDerivAt (fun q ↦ φ q x) (φ' p x) p) :
    HasDerivAt (fun p ↦ ∫ x in yMin..yMax, (w x - β p * T (φ p x)) ^ 2)
      (∫ x in yMin..yMax,
        -2 * (w x - β p₀ * T (φ p₀ x)) *
          (β' p₀ * T (φ p₀ x) + β p₀ * deriv T (φ p₀ x) * φ' p₀ x)) p₀ := by
  set K := Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2) K :=
    hw.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1) K :=
    hβ_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have h3 : ContinuousOn (fun q : ℝ × ℝ ↦ β' q.1) K :=
    hβ'_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have h4 : ContinuousOn (fun q : ℝ × ℝ ↦ T (φ q.1 q.2)) K :=
    hT.continuous.comp_continuousOn hφ_cont
  have h5 : ContinuousOn (fun q : ℝ × ℝ ↦ deriv T (φ q.1 q.2)) K :=
    hT.continuous_deriv_one.comp_continuousOn hφ_cont
  refine hasDerivAt_intervalIntegral_of_contOn yMin yMax p₀ r hr
    (fun p x ↦ (w x - β p * T (φ p x)) ^ 2)
    (fun p x ↦ -2 * (w x - β p * T (φ p x)) *
      (β' p * T (φ p x) + β p * deriv T (φ p x) * φ' p x))
    ((h1.sub (h2.mul h4)).pow 2)
    ((continuousOn_const.mul (h1.sub (h2.mul h4))).mul ((h3.mul h4).add ((h2.mul h5).mul hφ'_cont)))
    fun x hx p hp ↦ ?_
  have hTφ : HasDerivAt (fun q ↦ T (φ q x)) (deriv T (φ p x) * φ' p x) p :=
    (hT.differentiable one_ne_zero (φ p x)).hasDerivAt.comp p (hφ_deriv x hx p hp)
  have hsub : HasDerivAt (fun q ↦ w x - β q * T (φ q x))
      (-(β' p * T (φ p x) + β p * (deriv T (φ p x) * φ' p x))) p :=
    ((hasDerivAt_const p (w x)).sub ((hβ_deriv p hp).mul hTφ)).congr_deriv (by ring)
  exact (hsub.pow 2).congr_deriv (by ring)

private lemma scale_coord_props (yMin yMax : ℝ) :
    let s := Set.Icc ((1 : ℝ) - 1 / 2) (1 + 1 / 2)
    let K := s ×ˢ Set.uIcc yMin yMax
    (∀ p ∈ s, p ≠ 0) ∧ (∀ p ∈ s, p ^ 2 ≠ 0) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 - 0) / q.1) K ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ -(q.2 - 0) / q.1 ^ 2) K ∧
      ∀ x ∈ Set.uIcc yMin yMax, ∀ p ∈ s,
        HasDerivAt (fun q ↦ (x - 0) / q) (-(x - 0) / p ^ 2) p := by
  intro s K
  have hpos : ∀ p ∈ s, p ≠ 0 := fun _ hp ↦ by linarith [hp.1]
  have hpos2 : ∀ p ∈ s, p ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hpos p hp)
  exact ⟨hpos, hpos2,
    (continuousOn_snd.sub continuousOn_const).div continuousOn_fst fun q hq ↦ hpos q.1 hq.1,
    (continuousOn_snd.sub continuousOn_const).neg.div (continuousOn_fst.pow 2)
      fun q hq ↦ hpos2 q.1 hq.1,
    fun x _ p hp ↦ ((hasDerivAt_const p (x - 0)).div (hasDerivAt_id p) (hpos p hp)).congr_deriv
      (by simp only [id]; ring)⟩

/-- Partial derivative of `templateMismatch yMin yMax w T A 1 0` with respect to `A` at `A = 1`
equals `2 * templateScaleResidual yMin yMax w T`. -/
theorem hasDerivAt_templateMismatch_A (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    HasDerivAt (fun A ↦ templateMismatch yMin yMax w T A 1 0)
      (2 * templateScaleResidual yMin yMax w T) 1 := by
  obtain ⟨_, _, hφ_cont, hφ'_cont, hφ_deriv⟩ := scale_coord_props yMin yMax
  have hmain := hasDerivAt_template_param yMin yMax 1 (1 / 2) (by norm_num) hw hT
    (fun _ ↦ 1) (fun _ ↦ 0) (fun q x ↦ (x - 0) / q) (fun q x ↦ -(x - 0) / q ^ 2)
    continuousOn_const continuousOn_const (fun p _ ↦ hasDerivAt_const p 1)
    hφ_cont hφ'_cont hφ_deriv
  refine hmain.congr_deriv ?_
  rw [templateScaleResidual_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf

/-- Partial derivative of `templateMismatch yMin yMax w T 1 B 0` with respect to `B` at `B = 1`
equals `-2 * templateAmpResidual yMin yMax w T`. -/
theorem hasDerivAt_templateMismatch_B (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    HasDerivAt (fun B ↦ templateMismatch yMin yMax w T 1 B 0)
      (-2 * templateAmpResidual yMin yMax w T) 1 := by
  have hmain := hasDerivAt_template_param yMin yMax 1 (1 / 2) (by norm_num) hw hT
    (fun B ↦ B) (fun _ ↦ 1) (fun _ x ↦ (x - 0) / 1) (fun _ _ ↦ 0)
    continuousOn_id continuousOn_const (fun p _ ↦ hasDerivAt_id p)
    ((continuousOn_snd.sub continuousOn_const).div_const 1) continuousOn_const
    (fun x _ p _ ↦ hasDerivAt_const p ((x - 0) / 1))
  refine hmain.congr_deriv ?_
  rw [templateAmpResidual_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf

/-- Partial derivative of `templateMismatch yMin yMax w T 1 1 c` with respect to `c` at `c = 0`
equals `2 * templateShiftResidual yMin yMax w T`. -/
theorem hasDerivAt_templateMismatch_c (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    HasDerivAt (fun c ↦ templateMismatch yMin yMax w T 1 1 c)
      (2 * templateShiftResidual yMin yMax w T) 0 := by
  have hφ_deriv : ∀ x ∈ Set.uIcc yMin yMax, ∀ p ∈ Set.Icc ((0 : ℝ) - 1) (0 + 1),
      HasDerivAt (fun q ↦ (x - q) / 1) (-1) p := fun x _ p _ ↦
    (((hasDerivAt_const p x).sub (hasDerivAt_id p)).div_const 1).congr_deriv (by ring)
  have hmain := hasDerivAt_template_param yMin yMax 0 1 zero_lt_one hw hT
    (fun _ ↦ 1) (fun _ ↦ 0) (fun q x ↦ (x - q) / 1) (fun _ _ ↦ -1)
    continuousOn_const continuousOn_const (fun p _ ↦ hasDerivAt_const p 1)
    ((continuousOn_snd.sub continuousOn_fst).div_const 1) continuousOn_const hφ_deriv
  refine hmain.congr_deriv ?_
  rw [templateShiftResidual_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf

/-- Stationarity of `templateMismatch` at `(A, B, c) = (1, 1, 0)` is equivalent to simultaneous
vanishing of the three explicit orthogonality residuals. -/
theorem templateMismatch_critical_iff (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    (deriv (fun A ↦ templateMismatch yMin yMax w T A 1 0) 1 = 0 ∧
        deriv (fun B ↦ templateMismatch yMin yMax w T 1 B 0) 1 = 0 ∧
        deriv (fun c ↦ templateMismatch yMin yMax w T 1 1 c) 0 = 0) ↔
      (templateScaleResidual yMin yMax w T = 0 ∧
        templateAmpResidual yMin yMax w T = 0 ∧
        templateShiftResidual yMin yMax w T = 0) := by
  rw [(hasDerivAt_templateMismatch_A yMin yMax hw hT).deriv,
    (hasDerivAt_templateMismatch_B yMin yMax hw hT).deriv,
    (hasDerivAt_templateMismatch_c yMin yMax hw hT).deriv]
  simp [mul_eq_zero]

/-- Variational derivative of the coupled mass-preserving template mismatch (`B = 1 / A`) with
respect to `A` at `A = 1`, yielding `2 * ∫_{yMin}^{yMax} (w(y) - T(y)) (T(y) + y ∂_y T(y)) dy`. -/
theorem hasDerivAt_templateMismatch_invScale (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    HasDerivAt (fun A ↦ templateMismatch yMin yMax w T A (1 / A) 0)
      (2 * ∫ y in yMin..yMax, (w y - T y) * (T y + y * deriv T y)) 1 := by
  obtain ⟨hpos, hpos2, hφ_cont, hφ'_cont, hφ_deriv⟩ := scale_coord_props yMin yMax
  have hβ_deriv : ∀ p ∈ Set.Icc ((1 : ℝ) - 1 / 2) (1 + 1 / 2),
      HasDerivAt (fun q : ℝ ↦ 1 / q) (-1 / p ^ 2) p := fun p hp ↦
    ((hasDerivAt_const p (1 : ℝ)).div (hasDerivAt_id p) (hpos p hp)).congr_deriv
      (by simp only [id]; ring)
  have hmain := hasDerivAt_template_param yMin yMax 1 (1 / 2) (by norm_num) hw hT
    (fun q ↦ 1 / q) (fun q ↦ -1 / q ^ 2) (fun q x ↦ (x - 0) / q) (fun q x ↦ -(x - 0) / q ^ 2)
    (continuousOn_const.div continuousOn_id hpos)
    (continuousOn_const.div (continuousOn_id.pow 2) hpos2) hβ_deriv hφ_cont hφ'_cont hφ_deriv
  refine hmain.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf

/-- Stationarity of the coupled (`B = 1 / A`) template mismatch at `A = 1` is equivalent to
`∫_{yMin}^{yMax} (w(y) - T(y)) (T(y) + y ∂_y T(y)) dy = 0`. -/
theorem templateMismatch_invScale_critical_iff (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    deriv (fun A ↦ templateMismatch yMin yMax w T A (1 / A) 0) 1 = 0 ↔
      (∫ y in yMin..yMax, (w y - T y) * (T y + y * deriv T y)) = 0 := by
  rw [(hasDerivAt_templateMismatch_invScale yMin yMax hw hT).deriv]; simp [mul_eq_zero]

end AlgebraicClosures

/-! ### Index Reduction from Index-2 to Index-1 DAE and Sign-Correction Counterexample -/

section IndexReduction

/-- Pointwise evaluation `f ↦ f yStar` commutes with `τ`-differentiation of `w`. -/
theorem hasDerivAt_pinning_constraint (yStar : ℝ) {w : ℝ → ℝ → ℝ} {τ : ℝ}
    (hw : DifferentiableAt ℝ (w yStar) τ) :
    HasDerivAt (fun s ↦ (fun f : ℝ → ℝ ↦ f yStar) (fun y ↦ w y s))
      ((fun f : ℝ → ℝ ↦ f yStar) (fun y ↦ deriv (w y) τ)) τ := hw.hasDerivAt

/-- Interval-integral linear functionals `f ↦ ∫_{yMin}^{yMax} f(y) ψ(y) dy` commute with
`τ`-differentiation when `ψ` is continuous and `Function.uncurry w` is `C^1`. -/
theorem hasDerivAt_integral_linear_constraint (yMin yMax : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 1 (Function.uncurry w)) (τ : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in yMin..yMax, w y s * ψ y)
      (∫ y in yMin..yMax, deriv (w y) τ * ψ y) τ := by
  have hw_diff : Differentiable ℝ (Function.uncurry w) := hw.differentiable one_ne_zero
  have hw_hasDeriv : ∀ y s, HasDerivAt (w y)
      ((fderiv ℝ (Function.uncurry w) (y, s)) (0, 1)) s := fun y s ↦
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry w) (f := fun r : ℝ ↦ (y, r))
      s (hw_diff (y, s)).hasFDerivAt ((hasDerivAt_const s y).prodMk (hasDerivAt_id s)) rfl
  have hderiv_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (w q.2) q.1) := by
    have hcomp : Continuous (fun q : ℝ × ℝ ↦
        (fderiv ℝ (Function.uncurry w) (q.2, q.1)) (0, 1)) :=
      (hw.continuous_fderiv_apply one_ne_zero).comp
        ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)
    exact (funext fun q : ℝ × ℝ ↦ (hw_hasDeriv q.2 q.1).deriv.symm) ▸ hcomp
  have hF_cont : Continuous (fun q : ℝ × ℝ ↦ w q.2 q.1 * ψ q.2) :=
    (hw.continuous.comp (continuous_snd.prodMk continuous_fst)).mul (hψ.comp continuous_snd)
  exact hasDerivAt_intervalIntegral_of_contOn yMin yMax τ 1 zero_lt_one
    (fun s y ↦ w y s * ψ y) (fun s y ↦ deriv (w y) s * ψ y)
    hF_cont.continuousOn (hderiv_cont.mul (hψ.comp continuous_snd)).continuousOn
    fun y _ s _ ↦ (hw_hasDeriv y s).differentiableAt.hasDerivAt.mul_const (ψ y)

/-- Differentiating an affine constraint `Lcons(w(·, s)) + Gcons = 0` with respect to `τ` when
`Lcons` commutes with `τ`-differentiation yields `Lcons(∂_τ w(·, τ)) = 0`. -/
theorem index_reduction_differentiate {Lcons : (ℝ → ℝ) → ℝ} {Gcons : ℝ}
    {w : ℝ → ℝ → ℝ} {τ : ℝ}
    (hCons : ∀ s : ℝ, Lcons (fun y ↦ w y s) + Gcons = 0)
    (hComm : HasDerivAt (fun s ↦ Lcons (fun y ↦ w y s)) (Lcons (fun y ↦ deriv (w y) τ)) τ) :
    Lcons (fun y ↦ deriv (w y) τ) = 0 := by
  have h1 : HasDerivAt (fun s ↦ Lcons (fun y ↦ w y s) + Gcons)
      (Lcons (fun y ↦ deriv (w y) τ)) τ := by simpa using hComm.add_const Gcons
  exact h1.unique ((funext hCons) ▸ hasDerivAt_const τ 0)

/-- Repaired index-1 DAE relation obtained by substituting `∂_τ w` into `Lcons(∂_τ w) = 0`,
carrying `+` signs before `logRate A τ` and `deriv c τ / A τ`. -/
theorem index_reduction_substituted {Lcons : (ℝ → ℝ) → ℝ} {Gcons σ : ℝ}
    {L : (ℝ → ℝ) → ℝ → ℝ} {A B c : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {τ : ℝ}
    (hCons : ∀ s : ℝ, Lcons (fun y ↦ w y s) + Gcons = 0)
    (hComm : HasDerivAt (fun s ↦ Lcons (fun y ↦ w y s)) (Lcons (fun y ↦ deriv (w y) τ)) τ)
    (hPDE : ∀ y : ℝ, deriv (w y) τ =
      σ * L (fun z ↦ w z τ) y - logRate B τ * w y τ +
        logRate A τ * y * deriv (fun z ↦ w z τ) y +
        (deriv c τ / A τ) * deriv (fun z ↦ w z τ) y) :
    Lcons (fun y ↦
      σ * L (fun z ↦ w z τ) y - logRate B τ * w y τ +
        logRate A τ * y * deriv (fun z ↦ w z τ) y +
        (deriv c τ / A τ) * deriv (fun z ↦ w z τ) y) = 0 := by
  have hdiff := index_reduction_differentiate hCons hComm
  rwa [← funext hPDE]

/-- Full index-2 to index-1 reduction along a 1D scale-shift equivariant PDE solution
`dynamicAnsatz A B c τ w` on `ℝ`. -/
theorem index_reduction_of_dynamicAnsatz {Lcons : (ℝ → ℝ) → ℝ} {Gcons a b : ℝ}
    {L : (ℝ → ℝ) → ℝ → ℝ} (hEq : IsScaleShiftEquivariant L a b)
    {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {t tStar : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : ∀ y : ℝ, DifferentiableAt ℝ (Function.uncurry w) (y, τ t))
    (ht : t ≠ tStar)
    (hτ : deriv τ t = rescaledTimeRate (timeSign t tStar) a b A B (τ t))
    (hSol : ∀ x : ℝ, deriv (dynamicAnsatz A B c τ w x) t =
      L (fun z ↦ dynamicAnsatz A B c τ w z t) x)
    (hCons : ∀ s : ℝ, Lcons (fun y ↦ w y s) + Gcons = 0)
    (hComm : HasDerivAt (fun s ↦ Lcons (fun y ↦ w y s))
      (Lcons (fun y ↦ deriv (w y) (τ t))) (τ t)) :
    Lcons (fun y ↦
      timeSign t tStar * L (fun z ↦ w z (τ t)) y -
        logRate B (τ t) * w y (τ t) +
        logRate A (τ t) * y * deriv (fun z ↦ w z (τ t)) y +
        (deriv c (τ t) / A (τ t)) * deriv (fun z ↦ w z (τ t)) y) = 0 := by
  refine index_reduction_substituted hCons hComm fun y ↦ ?_
  set x := A (τ t) * y + c (τ t)
  have hy_eq : rescaledCoord A c x (τ t) = y := by
    simp only [rescaledCoord, x]; field_simp [hA.ne']; ring
  have hstep := (deriv_tau_transformed_pde_iff hEq hA hB hDiffA hDiffB hDiffc hDiffτ
    (hy_eq ▸ hDiffw y) ht hτ).mp (hSol x)
  rwa [hy_eq] at hstep

/-- Callback-free index-2 to index-1 reduction for a pointwise pinning closure
`w(yStar, s) = wStar` along a 1D scale-shift equivariant PDE solution `dynamicAnsatz A B c τ w`. -/
theorem index_reduction_pinning_of_dynamicAnsatz (yStar wStar : ℝ) {a b : ℝ}
    {L : (ℝ → ℝ) → ℝ → ℝ} (hEq : IsScaleShiftEquivariant L a b)
    {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {t tStar : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : ∀ y : ℝ, DifferentiableAt ℝ (Function.uncurry w) (y, τ t))
    (ht : t ≠ tStar)
    (hτ : deriv τ t = rescaledTimeRate (timeSign t tStar) a b A B (τ t))
    (hSol : ∀ x : ℝ, deriv (dynamicAnsatz A B c τ w x) t =
      L (fun z ↦ dynamicAnsatz A B c τ w z t) x)
    (hPin : ∀ s : ℝ, pinningConstraint yStar wStar (fun y ↦ w y s) = 0) :
    timeSign t tStar * L (fun z ↦ w z (τ t)) yStar -
      logRate B (τ t) * wStar +
      logRate A (τ t) * yStar * deriv (fun z ↦ w z (τ t)) yStar +
      (deriv c (τ t) / A (τ t)) * deriv (fun z ↦ w z (τ t)) yStar = 0 := by
  have hw_s : DifferentiableAt ℝ (w yStar) (τ t) :=
    (hDiffw yStar).comp (τ t) ((differentiableAt_const yStar).prodMk differentiableAt_id)
  have hComm := hasDerivAt_pinning_constraint yStar hw_s
  have hCons : ∀ s : ℝ, (fun f : ℝ → ℝ ↦ f yStar) (fun y ↦ w y s) + (-wStar) = 0 := fun s ↦ by
    simpa [pinningConstraint_apply, sub_eq_add_neg] using hPin s
  have hred := index_reduction_of_dynamicAnsatz (Lcons := fun f : ℝ → ℝ ↦ f yStar)
    hEq hA hB hDiffA hDiffB hDiffc hDiffτ hDiffw ht hτ hSol hCons hComm
  have hw_val : w yStar (τ t) = wStar := (pinningConstraint_eq_zero_iff yStar wStar _).mp (hPin _)
  dsimp only at hred
  rwa [hw_val] at hred

/-- Callback-free index-2 to index-1 reduction for an interval-integral closure
`(∫ y in yMin..yMax, w(y, s) * ψ(y)) + Gcons = 0` along a 1D scale-shift equivariant PDE
solution `dynamicAnsatz A B c τ w`, yielding both the unexpanded integral constraint and the
explicit expanded index-1 linear algebraic equation in `logRate B`, `logRate A`, and
`deriv c / A`. -/
theorem index_reduction_integral_of_dynamicAnsatz (yMin yMax : ℝ) {ψ : ℝ → ℝ}
    {Gcons a b : ℝ} {L : (ℝ → ℝ) → ℝ → ℝ} (hEq : IsScaleShiftEquivariant L a b)
    {A B c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {t tStar : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hw : ContDiff ℝ 1 (Function.uncurry w)) (hψ : Continuous ψ)
    (hLw : Continuous (fun y ↦ L (fun z ↦ w z (τ t)) y))
    (ht : t ≠ tStar)
    (hτ : deriv τ t = rescaledTimeRate (timeSign t tStar) a b A B (τ t))
    (hSol : ∀ x : ℝ, deriv (dynamicAnsatz A B c τ w x) t =
      L (fun z ↦ dynamicAnsatz A B c τ w z t) x)
    (hCons : ∀ s : ℝ, (∫ y in yMin..yMax, w y s * ψ y) + Gcons = 0) :
    (∫ y in yMin..yMax,
      (timeSign t tStar * L (fun z ↦ w z (τ t)) y -
        logRate B (τ t) * w y (τ t) +
        logRate A (τ t) * y * deriv (fun z ↦ w z (τ t)) y +
        (deriv c (τ t) / A (τ t)) * deriv (fun z ↦ w z (τ t)) y) * ψ y) = 0 ∧
      timeSign t tStar * (∫ y in yMin..yMax, L (fun z ↦ w z (τ t)) y * ψ y) -
        logRate B (τ t) * (∫ y in yMin..yMax, w y (τ t) * ψ y) +
        logRate A (τ t) * (∫ y in yMin..yMax, y * deriv (fun z ↦ w z (τ t)) y * ψ y) +
        (deriv c (τ t) / A (τ t)) * (∫ y in yMin..yMax, deriv (fun z ↦ w z (τ t)) y * ψ y) =
          0 := by
  have hw_diff : Differentiable ℝ (Function.uncurry w) := hw.differentiable one_ne_zero
  have hDiffw : ∀ y : ℝ, DifferentiableAt ℝ (Function.uncurry w) (y, τ t) :=
    fun y ↦ hw_diff (y, τ t)
  have hComm : HasDerivAt (fun s ↦ ∫ y in yMin..yMax, w y s * ψ y)
      (∫ y in yMin..yMax, deriv (w y) (τ t) * ψ y) (τ t) :=
    hasDerivAt_integral_linear_constraint yMin yMax hψ hw (τ t)
  have hunexp :
      (∫ y in yMin..yMax,
        (timeSign t tStar * L (fun z ↦ w z (τ t)) y -
          logRate B (τ t) * w y (τ t) +
          logRate A (τ t) * y * deriv (fun z ↦ w z (τ t)) y +
          (deriv c (τ t) / A (τ t)) * deriv (fun z ↦ w z (τ t)) y) * ψ y) = 0 :=
    index_reduction_of_dynamicAnsatz (Lcons := fun f : ℝ → ℝ ↦ ∫ y in yMin..yMax, f y * ψ y)
      hEq hA hB hDiffA hDiffB hDiffc hDiffτ hDiffw ht hτ hSol hCons hComm
  refine ⟨hunexp, ?_⟩
  have hw_cont : Continuous (fun y ↦ w y (τ t)) :=
    hw.continuous.comp (continuous_id.prodMk continuous_const)
  have hw_x_hasDeriv : ∀ y : ℝ, HasDerivAt (fun z ↦ w z (τ t))
      ((fderiv ℝ (Function.uncurry w) (y, τ t)) (1, 0)) y := fun y ↦
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry w) (f := fun z : ℝ ↦ (z, τ t)) y
      (hw_diff (y, τ t)).hasFDerivAt ((hasDerivAt_id y).prodMk (hasDerivAt_const y (τ t))) rfl
  have hwx_cont : Continuous (fun y ↦ deriv (fun z ↦ w z (τ t)) y) := by
    have hcomp : Continuous (fun y : ℝ ↦ (fderiv ℝ (Function.uncurry w) (y, τ t)) (1, 0)) :=
      (hw.continuous_fderiv_apply one_ne_zero).comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact (funext fun y : ℝ ↦ (hw_x_hasDeriv y).deriv.symm) ▸ hcomp
  have hf1 : IntervalIntegrable (fun y ↦ L (fun z ↦ w z (τ t)) y * ψ y)
      MeasureTheory.volume yMin yMax := (hLw.mul hψ).intervalIntegrable yMin yMax
  have hf2 : IntervalIntegrable (fun y ↦ w y (τ t) * ψ y)
      MeasureTheory.volume yMin yMax := (hw_cont.mul hψ).intervalIntegrable yMin yMax
  have hf3 : IntervalIntegrable (fun y ↦ y * deriv (fun z ↦ w z (τ t)) y * ψ y)
      MeasureTheory.volume yMin yMax :=
    ((continuous_id.mul hwx_cont).mul hψ).intervalIntegrable yMin yMax
  have hf4 : IntervalIntegrable (fun y ↦ deriv (fun z ↦ w z (τ t)) y * ψ y)
      MeasureTheory.volume yMin yMax := (hwx_cont.mul hψ).intervalIntegrable yMin yMax
  have heq : (fun y ↦
      (timeSign t tStar * L (fun z ↦ w z (τ t)) y -
        logRate B (τ t) * w y (τ t) +
        logRate A (τ t) * y * deriv (fun z ↦ w z (τ t)) y +
        (deriv c (τ t) / A (τ t)) * deriv (fun z ↦ w z (τ t)) y) * ψ y) =
      fun y ↦
        ((timeSign t tStar * (L (fun z ↦ w z (τ t)) y * ψ y) -
          logRate B (τ t) * (w y (τ t) * ψ y)) +
          logRate A (τ t) * (y * deriv (fun z ↦ w z (τ t)) y * ψ y)) +
          (deriv c (τ t) / A (τ t)) * (deriv (fun z ↦ w z (τ t)) y * ψ y) := by
    ext y; ring
  have h12 := (hf1.const_mul (timeSign t tStar)).sub (hf2.const_mul (logRate B (τ t)))
  have h123 := h12.add (hf3.const_mul (logRate A (τ t)))
  have h4 := hf4.const_mul (deriv c (τ t) / A (τ t))
  rw [heq, intervalIntegral.integral_add h123 h4, intervalIntegral.integral_add h12
    (hf3.const_mul (logRate A (τ t))), intervalIntegral.integral_sub
    (hf1.const_mul (timeSign t tStar)) (hf2.const_mul (logRate B (τ t))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hunexp
  exact hunexp

private lemma isScaleShiftEquivariant_heat1D :
    IsScaleShiftEquivariant (fun f x ↦ deriv (deriv f) x) (-2) 1 := by
  intro A B hA hB c f x
  have h1 : deriv (scaleShiftProfile A B c f) =
      fun z ↦ (B * A⁻¹) * deriv f ((z - c) / A) := by
    ext z; change deriv (fun s ↦ B * f ((s - c) / A)) z = _
    rw [deriv_const_mul_field, deriv_comp_affine_div f hA.ne' c z]; ring
  change deriv (deriv (scaleShiftProfile A B c f)) x =
    A ^ (-2 : ℝ) * B ^ (1 : ℝ) * deriv (deriv f) ((x - c) / A)
  rw [h1, deriv_const_mul_field, deriv_comp_affine_div (deriv f) hA.ne' c x,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq, mul_inv,
    Real.rpow_one]
  ring

private lemma deriv_stdGaussian (y : ℝ) :
    deriv (fun z ↦ Real.exp (-(z ^ 2) / 2)) y = -y * Real.exp (-(y ^ 2) / 2) := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2) / 2) (-y) y :=
    (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by ring)
  exact (h1.exp.congr_deriv (by ring)).deriv

private lemma deriv2_stdGaussian (y : ℝ) :
    deriv (deriv (fun z ↦ Real.exp (-(z ^ 2) / 2))) y =
      (-1 + y ^ 2) * Real.exp (-(y ^ 2) / 2) := by
  rw [funext deriv_stdGaussian]
  have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
  have hinner : HasDerivAt (fun z : ℝ ↦ -(z ^ 2) / 2) (-y) y :=
    (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by ring)
  exact ((h1.mul hinner.exp).congr_deriv (by ring)).deriv

/-- Concrete intended-domain counterexample on the 1D heat equation `∂_t u = ∂_{xx} u` with its
exact Gaussian fundamental solution and the amplitude template constraint on `[-1, 1]`: all
symmetry-reduction and index-2 constraint hypotheses hold at `t = 1 / 2` (`τ = 0`), both the
unexpanded and expanded index-1 expressions with `+` signs vanish (instantiating
`index_reduction_integral_of_dynamicAnsatz`), whereas the literal expression with `-` signs is
strictly positive (hence nonzero). -/
theorem erratum_index_reduction_sign_counterexample :
    let L : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ deriv (deriv f) x
    let A : ℝ → ℝ := Real.exp
    let B : ℝ → ℝ := fun τ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ)
    let c : ℝ → ℝ := fun _ ↦ 0
    let τ : ℝ → ℝ := fun s ↦ (1 / 2) * Real.log (2 * s)
    let T : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2) / 2)
    let w : ℝ → ℝ → ℝ := fun y _ ↦ T y
    let Lcons : (ℝ → ℝ) → ℝ := fun f ↦ ∫ y in (-1 : ℝ)..1, f y * T y
    let Gcons : ℝ := -∫ y in (-1 : ℝ)..1, T y ^ 2
    IsScaleShiftEquivariant L (-2) 1 ∧
      0 < A (τ (1 / 2)) ∧
      0 < B (τ (1 / 2)) ∧
      deriv τ (1 / 2) = rescaledTimeRate (timeSign (1 / 2) 0) (-2) 1 A B (τ (1 / 2)) ∧
      (∀ x : ℝ, deriv (dynamicAnsatz A B c τ w x) (1 / 2) =
        L (fun z ↦ dynamicAnsatz A B c τ w z (1 / 2)) x) ∧
      (∀ s : ℝ, Lcons (fun y ↦ w y s) + Gcons = 0) ∧
      Lcons (fun y ↦ deriv (w y) 0) = 0 ∧
      Lcons (fun y ↦
        1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 +
          logRate A 0 * y * deriv (fun z ↦ w z 0) y +
          (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) = 0 ∧
      1 * (∫ y in (-1 : ℝ)..1, L (fun z ↦ w z 0) y * T y) -
        logRate B 0 * (∫ y in (-1 : ℝ)..1, w y 0 * T y) +
        logRate A 0 * (∫ y in (-1 : ℝ)..1, y * deriv (fun z ↦ w z 0) y * T y) +
        (deriv c 0 / A 0) * (∫ y in (-1 : ℝ)..1, deriv (fun z ↦ w z 0) y * T y) = 0 ∧
      0 < Lcons (fun y ↦
        1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 -
          logRate A 0 * y * deriv (fun z ↦ w z 0) y -
          (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) ∧
      Lcons (fun y ↦
        1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 -
          logRate A 0 * y * deriv (fun z ↦ w z 0) y -
          (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) ≠ 0 := by
  intro L A B c τ T w Lcons Gcons
  have hτ_val : τ (1 / 2) = 0 := by simp [τ]
  have hA0 : A 0 = 1 := Real.exp_zero
  have hC_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
  have hB0_pos : 0 < B 0 := by simpa [B] using hC_pos
  have hA_pos : 0 < A (τ (1 / 2)) := by rw [hτ_val, hA0]; exact zero_lt_one
  have hB_pos : 0 < B (τ (1 / 2)) := by rw [hτ_val]; exact hB0_pos
  have hτ_hasDeriv : HasDerivAt τ 1 (1 / 2) := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 2
    exact ((hmul.log (by norm_num)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
  have hτ_rate : deriv τ (1 / 2) =
      rescaledTimeRate (timeSign (1 / 2) 0) (-2) 1 A B (τ (1 / 2)) := by
    rw [hτ_hasDeriv.deriv, hτ_val, timeSign_of_gt (by norm_num : (0 : ℝ) < 1 / 2),
      rescaledTimeRate_apply, hA0]; norm_num
  have hlogA : logRate A 0 = 1 := by simp [logRate, A, Real.deriv_exp]
  have hB_deriv : deriv B 0 = -(Real.sqrt (2 * Real.pi))⁻¹ := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    simpa [B] using (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).deriv
  have hlogB : logRate B 0 = -1 := by
    rw [logRate_apply, hB_deriv, show B 0 = (Real.sqrt (2 * Real.pi))⁻¹ by simp [B],
      neg_div_self hC_pos.ne']
  have hc_deriv : deriv c 0 = 0 := deriv_const 0 0
  have hDiffB : DifferentiableAt ℝ B (τ (1 / 2)) :=
    (Real.differentiableAt_exp.comp _ differentiableAt_id.neg).const_mul _
  have hw_smooth : ContDiff ℝ ⊤ (Function.uncurry w) := by
    change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 ^ 2) / 2))
    exact Real.contDiff_exp.comp (((contDiff_fst.pow 2).neg).div_const 2)
  have hPDE_sol : ∀ x : ℝ, deriv (dynamicAnsatz A B c τ w x) (1 / 2) =
      L (fun z ↦ dynamicAnsatz A B c τ w z (1 / 2)) x := by
    intro x
    have hDiffw : DifferentiableAt ℝ (Function.uncurry w)
        (rescaledCoord A c x (τ (1 / 2)), τ (1 / 2)) :=
      (hw_smooth.differentiable (by simp)).differentiableAt
    rw [transformed_pde_final_iff isScaleShiftEquivariant_heat1D hA_pos hB_pos
      Real.differentiableAt_exp hDiffB (differentiableAt_const 0) hτ_hasDeriv.differentiableAt
      hDiffw hτ_rate]
    set y := rescaledCoord A c x (τ (1 / 2))
    rw [timeSign_of_gt (by norm_num : (0 : ℝ) < 1 / 2), hτ_val, hlogB, hlogA, hc_deriv, hA0]
    have hw_tau0 : deriv (w y) 0 = 0 := deriv_const 0 (T y)
    have hw_y : deriv (fun z ↦ w z 0) y = -y * T y := deriv_stdGaussian y
    have hLw : deriv (deriv fun z ↦ w z 0) y = (-1 + y ^ 2) * T y := deriv2_stdGaussian y
    rw [hw_tau0, hw_y, hLw]
    change 1 * (-1 * T y - 1 * y * (-y * T y) - 0 / 1 * (-y * T y) + 0) = (-1 + y ^ 2) * T y
    ring
  have hCons_all : ∀ s : ℝ, Lcons (fun y ↦ w y s) + Gcons = 0 := fun _ ↦ by
    simp only [Lcons, Gcons, w, sq]; ring
  have hCons_deriv : Lcons (fun y ↦ deriv (w y) 0) = 0 := by simp [Lcons, w, deriv_const]
  have hT_cont : Continuous T :=
    Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
  have hLw_cont : Continuous (fun y ↦ L (fun z ↦ w z (τ (1 / 2))) y) := by
    have heq : (fun y ↦ L (fun z ↦ w z (τ (1 / 2))) y) =
        fun y ↦ (-1 + y ^ 2) * T y := funext fun y ↦ deriv2_stdGaussian y
    rw [heq]
    exact (continuous_const.add (continuous_id.pow 2)).mul hT_cont
  obtain ⟨hRepaired_raw, hExpanded_raw⟩ := index_reduction_integral_of_dynamicAnsatz (-1) 1
    isScaleShiftEquivariant_heat1D hA_pos hB_pos Real.differentiableAt_exp hDiffB
    (differentiableAt_const 0) hτ_hasDeriv.differentiableAt (hw_smooth.of_le (by simp))
    hT_cont hLw_cont (by norm_num) hτ_rate hPDE_sol hCons_all
  have hRepaired : Lcons (fun y ↦ 1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 +
      logRate A 0 * y * deriv (fun z ↦ w z 0) y +
      (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) = 0 := by
    rw [hτ_val, timeSign_of_gt (by norm_num : (0 : ℝ) < 1 / 2)] at hRepaired_raw
    exact hRepaired_raw
  have hExpanded :
      1 * (∫ y in (-1 : ℝ)..1, L (fun z ↦ w z 0) y * T y) -
        logRate B 0 * (∫ y in (-1 : ℝ)..1, w y 0 * T y) +
        logRate A 0 * (∫ y in (-1 : ℝ)..1, y * deriv (fun z ↦ w z 0) y * T y) +
        (deriv c 0 / A 0) * (∫ y in (-1 : ℝ)..1, deriv (fun z ↦ w z 0) y * T y) = 0 := by
    rw [hτ_val, timeSign_of_gt (by norm_num : (0 : ℝ) < 1 / 2)] at hExpanded_raw
    exact hExpanded_raw
  have hLiteral_pos : 0 < Lcons (fun y ↦ 1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 -
      logRate A 0 * y * deriv (fun z ↦ w z 0) y -
      (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) := by
    have hint_eq : (fun y ↦ (1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 -
        logRate A 0 * y * deriv (fun z ↦ w z 0) y -
        (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) * T y) =
        fun y ↦ 2 * y ^ 2 * Real.exp (-(y ^ 2)) := by
      ext y
      have hw_y : deriv (fun z ↦ w z 0) y = -y * T y := deriv_stdGaussian y
      have hLw : L (fun z ↦ w z 0) y = (-1 + y ^ 2) * T y := deriv2_stdGaussian y
      rw [hw_y, hLw, hlogB, hlogA, hc_deriv, hA0]
      have hexp_mul : T y * T y = Real.exp (-(y ^ 2)) := by
        simp only [T, ← Real.exp_add]; congr 1; ring
      calc (1 * ((-1 + y ^ 2) * T y) - -1 * T y - 1 * y * (-y * T y) - 0 / 1 * (-y * T y)) * T y
        _ = 2 * y ^ 2 * (T y * T y) := by ring
        _ = 2 * y ^ 2 * Real.exp (-(y ^ 2)) := by rw [hexp_mul]
    change 0 < ∫ y in (-1 : ℝ)..1, (1 * L (fun z ↦ w z 0) y - logRate B 0 * w y 0 -
      logRate A 0 * y * deriv (fun z ↦ w z 0) y - (deriv c 0 / A 0) * deriv (fun z ↦ w z 0) y) * T y
    rw [hint_eq]
    set g : ℝ → ℝ := fun y ↦ 2 * y ^ 2 * Real.exp (-(y ^ 2))
    have hg_cont : Continuous g := (continuous_const.mul (continuous_id.pow 2)).mul
      (Real.continuous_exp.comp (continuous_id.pow 2).neg)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)]
    exact add_pos_of_nonneg_of_pos
      (intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg y)) (Real.exp_pos _).le)
      (intervalIntegral.intervalIntegral_pos_of_pos_on (hg_cont.intervalIntegrable 0 1)
        (fun _ hy ↦ mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hy.1)) (Real.exp_pos _))
        zero_lt_one)
  exact ⟨isScaleShiftEquivariant_heat1D, hA_pos, hB_pos, hτ_rate, hPDE_sol,
    hCons_all, hCons_deriv, hRepaired, hExpanded, hLiteral_pos, hLiteral_pos.ne'⟩

end IndexReduction

end Papers.arxiv_2509_15963
