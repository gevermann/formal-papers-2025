module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundaryDerivative
public import Papers.arxiv_2504_17351.SingularIntegrals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Conformal Difference Quotients and Component Bounds near Corner Points

This module formalizes Section 3.2 of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method
for solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351`), together with disproofs and faithful repairs of two component-quotient
estimates (`\label{relatSigCoTLow2}` and `\label{DiffDkNearZ0}`), proved in Lean with standard
axioms.

## Main declarations

* `conformalRe`, `conformalIm`, `conformalQuot`, `conformalQuotRe`, `conformalQuotIm`,
  `circleDerivRe`, `circleDerivIm`, `excisedClosedDomain`, `excisedBoundary`,
  `IsSubadditiveOnPos`, `cornerModulus`: real/imaginary conformal parts, difference quotients,
  tangential circle component derivatives, excised domains, and piecewise corner moduli.
* `hasDerivWithinAt_sphere_sdiff_iff`, `continuousOn_derivExt_closedBall_sdiff`,
  `derivExt_ne_zero_closedBall_sdiff`, `continuousOn_chordQuotient_closedBall_sdiff`,
  `chordQuotient_ne_zero_closedBall_sdiff`, `conformalQuot_eq_chordQuotient`: Walsh–Sewell /
  Tamrazov regularity bridge on `Metric.closedBall (0 : ℂ) 1 \ cornerSet X`.
* `exists_bound_conformalQuot_excised`, `exists_lower_bound_conformalQuot_excised`: upper and
  lower bounds on excised domains.
* `exists_upper_bound_conformalQuot`, `exists_upper_bound_conformalQuot_components`,
  `exists_lower_bound_conformalQuot`: corner-weighted global quotient bounds.
* `witness_id_satisfies_hypotheses`, `not_lemma8_literal_component_quotient`,
  `not_lemma9_literal_component_quotient`: counterexamples refuting the literal component-quotient
  statements on the unit disk (`Errata 1` and `2`).
* `exists_upper_bound_deriv_sub_conformalQuot`, `exists_upper_bound_diff_conformalQuot`,
  `exists_upper_bound_circleDeriv_sub_conformalQuot_components`: faithful complex and boundary
  component repairs of `\label{relatSigCoTLow2}` and `\label{DiffDkNearZ0}`.

## Source correspondence

Formalizes Section 3.2 (`\label{DbiggerZe}`–`\label{DiffDkNearZ0}`) of
`main.tex` (`arXiv:2504.17351`).

## Formalization Notes

* **Erratum 1 (`\label{relatSigCoTLow2}` / `\eqref{Lemm8MainOts}`)**: `sigma_k` is harmonic rather
  than holomorphic, so on radial approaches to the unit circle `d_k(S, Z)` need not converge to
  either `(sigma'(S))_k` or `sigma_k'(S)`; refuted in `not_lemma8_literal_component_quotient`
  and repaired both for complex `d(S, Z)` (`exists_upper_bound_deriv_sub_conformalQuot`) and for
  boundary pairs `S, T ∈ sphere 0 1 \ cornerSet X`
  (`exists_upper_bound_circleDeriv_sub_conformalQuot_components`).
* **Erratum 2 (`\label{DiffDkNearZ0}` / `\eqref{IneqdifDZ0}`)**: the literal component difference
  estimate fails on radial-tangential pairs near the circle; refuted in
  `not_lemma9_literal_component_quotient` and repaired for complex `d(S, Z)` in
  `exists_upper_bound_diff_conformalQuot`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Section 1: Core Definitions and Algebraic/Geometric Identities -/

section CoreDefinitions

/-- Real part `σ₁(Z) = Re σ(Z)` of a conformal map `σ`. -/
def conformalRe (σ : ℂ → ℂ) (Z : ℂ) : ℝ := (σ Z).re

/-- Definitional unfolding for `conformalRe`. -/
theorem conformalRe_def (σ : ℂ → ℂ) (Z : ℂ) : conformalRe σ Z = (σ Z).re := rfl

@[simp, grind =]
theorem conformalRe_apply (σ : ℂ → ℂ) (Z : ℂ) : conformalRe σ Z = (σ Z).re := rfl

/-- Imaginary part `σ₂(Z) = Im σ(Z)` of a conformal map `σ`. -/
def conformalIm (σ : ℂ → ℂ) (Z : ℂ) : ℝ := (σ Z).im

/-- Definitional unfolding for `conformalIm`. -/
theorem conformalIm_def (σ : ℂ → ℂ) (Z : ℂ) : conformalIm σ Z = (σ Z).im := rfl

@[simp, grind =]
theorem conformalIm_apply (σ : ℂ → ℂ) (Z : ℂ) : conformalIm σ Z = (σ Z).im := rfl

/-- Complex difference quotient `d(S, Z) = (σ S - σ Z) / (S - Z)`. -/
def conformalQuot (σ : ℂ → ℂ) (S Z : ℂ) : ℂ := (σ S - σ Z) / (S - Z)

/-- Definitional unfolding for `conformalQuot`. -/
theorem conformalQuot_def (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuot σ S Z = (σ S - σ Z) / (S - Z) := rfl

@[simp, grind =]
theorem conformalQuot_apply (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuot σ S Z = (σ S - σ Z) / (S - Z) := rfl

/-- Real-component difference quotient `d₁(S, Z) = (σ₁ S - σ₁ Z) / (S - Z)`. -/
def conformalQuotRe (σ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  ((conformalRe σ S - conformalRe σ Z : ℝ) : ℂ) / (S - Z)

/-- Definitional unfolding for `conformalQuotRe`. -/
theorem conformalQuotRe_def (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuotRe σ S Z = ((conformalRe σ S - conformalRe σ Z : ℝ) : ℂ) / (S - Z) := rfl

@[simp, grind =]
theorem conformalQuotRe_apply (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuotRe σ S Z = ((conformalRe σ S - conformalRe σ Z : ℝ) : ℂ) / (S - Z) := rfl

/-- Imaginary-component difference quotient `d₂(S, Z) = (σ₂ S - σ₂ Z) / (S - Z)`. -/
def conformalQuotIm (σ : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  ((conformalIm σ S - conformalIm σ Z : ℝ) : ℂ) / (S - Z)

/-- Definitional unfolding for `conformalQuotIm`. -/
theorem conformalQuotIm_def (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuotIm σ S Z = ((conformalIm σ S - conformalIm σ Z : ℝ) : ℂ) / (S - Z) := rfl

@[simp, grind =]
theorem conformalQuotIm_apply (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuotIm σ S Z = ((conformalIm σ S - conformalIm σ Z : ℝ) : ℂ) / (S - Z) := rfl

/-- Tangential circle derivative `σ₁'(S)` of `conformalRe σ` along `sphere 0 1`. -/
def circleDerivRe (σ'Γ : ℂ → ℂ) (S : ℂ) : ℂ :=
  (σ'Γ S - starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / 2

/-- Definitional unfolding for `circleDerivRe`. -/
theorem circleDerivRe_def (σ'Γ : ℂ → ℂ) (S : ℂ) :
    circleDerivRe σ'Γ S = (σ'Γ S - starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / 2 := rfl

@[simp, grind =]
theorem circleDerivRe_apply (σ'Γ : ℂ → ℂ) (S : ℂ) :
    circleDerivRe σ'Γ S = (σ'Γ S - starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / 2 := rfl

/-- Tangential circle derivative `σ₂'(S)` of `conformalIm σ` along `sphere 0 1`. -/
def circleDerivIm (σ'Γ : ℂ → ℂ) (S : ℂ) : ℂ :=
  (σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / (2 * Complex.I)

/-- Definitional unfolding for `circleDerivIm`. -/
theorem circleDerivIm_def (σ'Γ : ℂ → ℂ) (S : ℂ) :
    circleDerivIm σ'Γ S = (σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / (2 * Complex.I) := rfl

@[simp, grind =]
theorem circleDerivIm_apply (σ'Γ : ℂ → ℂ) (S : ℂ) :
    circleDerivIm σ'Γ S = (σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)) / (2 * Complex.I) := rfl

/-- Closed excised domain `closedBall 0 1` with open `r₀`-balls around `X j` removed. -/
def excisedClosedDomain {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) : Set ℂ :=
  {Z ∈ closedBall (0 : ℂ) 1 | ∀ j, r₀ ≤ ‖Z - X j‖}

/-- Definitional unfolding for `excisedClosedDomain`. -/
theorem excisedClosedDomain_def {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) :
    excisedClosedDomain X r₀ = {Z ∈ closedBall (0 : ℂ) 1 | ∀ j, r₀ ≤ ‖Z - X j‖} := rfl

@[simp, grind =]
theorem mem_excisedClosedDomain_iff {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ} {Z : ℂ} :
    Z ∈ excisedClosedDomain X r₀ ↔ Z ∈ closedBall (0 : ℂ) 1 ∧ ∀ j, r₀ ≤ ‖Z - X j‖ := Iff.rfl

/-- Excised contour `γ_{r₀}` bounding `excisedClosedDomain X r₀`. -/
def excisedBoundary {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) : Set ℂ :=
  (sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X) ∪
    ⋃ j : Fin m, {S ∈ closedBall (0 : ℂ) 1 | ‖S - X j‖ = r₀}

/-- Definitional unfolding for `excisedBoundary`. -/
theorem excisedBoundary_def {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) :
    excisedBoundary X r₀ =
      (sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X) ∪
        ⋃ j : Fin m, {S ∈ closedBall (0 : ℂ) 1 | ‖S - X j‖ = r₀} := rfl

@[simp, grind =]
theorem mem_excisedBoundary_iff {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ} {S : ℂ} :
    S ∈ excisedBoundary X r₀ ↔
      S ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X ∨
        ∃ j : Fin m, S ∈ closedBall (0 : ℂ) 1 ∧ ‖S - X j‖ = r₀ := by
  simp [excisedBoundary_def]

/-- Subadditivity of `ω : ℝ → ℝ` on `(0, ∞)`. -/
def IsSubadditiveOnPos (ω : ℝ → ℝ) : Prop :=
  ∀ η₁ > 0, ∀ η₂ > 0, ω (η₁ + η₂) ≤ ω η₁ + ω η₂

/-- Definitional unfolding for `IsSubadditiveOnPos`. -/
theorem isSubadditiveOnPos_def (ω : ℝ → ℝ) :
    IsSubadditiveOnPos ω ↔ ∀ η₁ > 0, ∀ η₂ > 0, ω (η₁ + η₂) ≤ ω η₁ + ω η₂ := Iff.rfl

/-- Piecewise corner modulus `ω` centered at `Z` using `ω₁'` near `X` and `ω₁ + ω₁'` away from
`X`. -/
def cornerModulus {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (ω₁ ω₁' : ℝ → ℝ)
    (Z : ℂ) (ε : ℝ) : ℝ :=
  if mathcalR X Z ≤ r₀ / 2 then ω₁' ε else ω₁ ε + ω₁' ε

/-- Definitional unfolding for `cornerModulus`. -/
theorem cornerModulus_def {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (ω₁ ω₁' : ℝ → ℝ) (Z : ℂ) (ε : ℝ) :
    cornerModulus X r₀ ω₁ ω₁' Z ε =
      if mathcalR X Z ≤ r₀ / 2 then ω₁' ε else ω₁ ε + ω₁' ε := rfl

@[simp, grind =]
theorem cornerModulus_apply {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (ω₁ ω₁' : ℝ → ℝ) (Z : ℂ) (ε : ℝ) :
    cornerModulus X r₀ ω₁ ω₁' Z ε =
      if mathcalR X Z ≤ r₀ / 2 then ω₁' ε else ω₁ ε + ω₁' ε := rfl

theorem cornerModulus_of_le {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (ω₁ ω₁' : ℝ → ℝ) {Z : ℂ}
    (hZ : mathcalR X Z ≤ r₀ / 2) (ε : ℝ) :
    cornerModulus X r₀ ω₁ ω₁' Z ε = ω₁' ε :=
  ite_eq_left hZ

theorem cornerModulus_of_gt {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (ω₁ ω₁' : ℝ → ℝ) {Z : ℂ}
    (hZ : r₀ / 2 < mathcalR X Z) (ε : ℝ) :
    cornerModulus X r₀ ω₁ ω₁' Z ε = ω₁ ε + ω₁' ε :=
  ite_eq_right (not_le.mpr hZ)

theorem conformalQuotRe_add_I_mul_conformalQuotIm (σ : ℂ → ℂ) (S Z : ℂ) :
    conformalQuotRe σ S Z + Complex.I * conformalQuotIm σ S Z = conformalQuot σ S Z := by
  simp only [conformalQuotRe_apply, conformalQuotIm_apply, conformalQuot_apply, conformalRe_apply,
    conformalIm_apply]
  have h1 : (((σ S).re - (σ Z).re : ℝ) : ℂ) + Complex.I * (((σ S).im - (σ Z).im : ℝ) : ℂ) =
      σ S - σ Z := by
    apply Complex.ext <;> simp
  rw [← h1]
  ring

theorem norm_conformalQuotRe_le (σ : ℂ → ℂ) (S Z : ℂ) :
    ‖conformalQuotRe σ S Z‖ ≤ ‖conformalQuot σ S Z‖ := by
  rw [conformalQuotRe_apply, conformalQuot_apply, conformalRe_apply, conformalRe_apply, norm_div,
    norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm (σ S - σ Z)) (norm_nonneg _)

theorem norm_conformalQuotIm_le (σ : ℂ → ℂ) (S Z : ℂ) :
    ‖conformalQuotIm σ S Z‖ ≤ ‖conformalQuot σ S Z‖ := by
  rw [conformalQuotIm_apply, conformalQuot_apply, conformalIm_apply, conformalIm_apply, norm_div,
    norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm (σ S - σ Z)) (norm_nonneg _)

theorem circleDerivRe_add_I_mul_circleDerivIm (σ'Γ : ℂ → ℂ) (S : ℂ) :
    circleDerivRe σ'Γ S + Complex.I * circleDerivIm σ'Γ S = σ'Γ S := by
  simp only [circleDerivRe_apply, circleDerivIm_apply]
  field_simp [Complex.I_ne_zero]
  ring

private lemma starRingEnd_eq_inv_of_mem_sphere {S : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) :
    starRingEnd ℂ S = S⁻¹ := by
  have hnorm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.mp hS
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

theorem hasDerivAt_conformalRe_circleMap {σ σ'Γ : ℂ → ℂ} {θ : ℝ}
    (hderiv : HasDerivWithinAt σ (σ'Γ (circleMap 0 1 θ)) (sphere (0 : ℂ) 1) (circleMap 0 1 θ)) :
    HasDerivAt (fun t : ℝ ↦ (conformalRe σ (circleMap 0 1 t) : ℂ))
      (circleMap 0 1 θ * Complex.I * circleDerivRe σ'Γ (circleMap 0 1 θ)) θ := by
  set S : ℂ := circleMap 0 1 θ
  have hS : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
  have hS_ne : S ≠ 0 := circleMap_ne_center one_ne_zero
  have hcomp : HasDerivAt (fun t : ℝ ↦ σ (circleMap 0 1 t)) (S * Complex.I * σ'Γ S) θ := by
    simpa [Function.comp_def, smul_eq_mul] using
      hderiv.scomp_hasDerivAt θ (hasDerivAt_circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one)
  have hre : HasDerivAt (fun t : ℝ ↦ (conformalRe σ (circleMap 0 1 t) : ℂ))
      (((S * Complex.I * σ'Γ S).re : ℝ) : ℂ) θ := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hcomp
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hr
  refine hre.congr_deriv ?_
  have hconj : starRingEnd ℂ S = S⁻¹ := starRingEnd_eq_inv_of_mem_sphere hS
  have hadd : ((((S * Complex.I * σ'Γ S).re : ℝ) : ℂ) : ℂ) =
      (S * Complex.I * σ'Γ S + starRingEnd ℂ (S * Complex.I * σ'Γ S)) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have hzpow : S ^ (-2 : ℤ) = (S ^ 2)⁻¹ := by simp [zpow_neg]
  rw [hadd, circleDerivRe_apply, map_mul, map_mul, hconj, Complex.conj_I, hzpow]
  field_simp [hS_ne]
  ring

theorem hasDerivAt_conformalIm_circleMap {σ σ'Γ : ℂ → ℂ} {θ : ℝ}
    (hderiv : HasDerivWithinAt σ (σ'Γ (circleMap 0 1 θ)) (sphere (0 : ℂ) 1) (circleMap 0 1 θ)) :
    HasDerivAt (fun t : ℝ ↦ (conformalIm σ (circleMap 0 1 t) : ℂ))
      (circleMap 0 1 θ * Complex.I * circleDerivIm σ'Γ (circleMap 0 1 θ)) θ := by
  set S : ℂ := circleMap 0 1 θ
  have hS : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
  have hS_ne : S ≠ 0 := circleMap_ne_center one_ne_zero
  have hcomp : HasDerivAt (fun t : ℝ ↦ σ (circleMap 0 1 t)) (S * Complex.I * σ'Γ S) θ := by
    simpa [Function.comp_def, smul_eq_mul] using
      hderiv.scomp_hasDerivAt θ (hasDerivAt_circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one)
  have him : HasDerivAt (fun t : ℝ ↦ (conformalIm σ (circleMap 0 1 t) : ℂ))
      (((S * Complex.I * σ'Γ S).im : ℝ) : ℂ) θ := by
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hcomp
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hi
  refine him.congr_deriv ?_
  have hconj : starRingEnd ℂ S = S⁻¹ := starRingEnd_eq_inv_of_mem_sphere hS
  have hsub : ((((S * Complex.I * σ'Γ S).im : ℝ) : ℂ) : ℂ) =
      (S * Complex.I * σ'Γ S - starRingEnd ℂ (S * Complex.I * σ'Γ S)) / (2 * Complex.I) := by
    rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero]
  have hzpow : S ^ (-2 : ℤ) = (S ^ 2)⁻¹ := by simp [zpow_neg]
  rw [hsub, circleDerivIm_apply, map_mul, map_mul, hconj, Complex.conj_I, hzpow]
  field_simp [hS_ne, Complex.I_ne_zero]
  ring

theorem excisedBoundary_subset_excisedClosedDomain {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ}
    (hr₀ : r₀ ≤ mathcalR0 X / 2) :
    excisedBoundary X r₀ ⊆ excisedClosedDomain X r₀ := by
  intro S hS
  rw [mem_excisedBoundary_iff] at hS
  rcases hS with hS_sph | ⟨j, hS_cb, hS_eq⟩
  · refine ⟨sphere_subset_closedBall hS_sph.1, fun j ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hS_sph.2 (mem_cornerNbhd_iff.mpr ⟨j, hS_sph.1, hlt.le⟩)
  · refine ⟨hS_cb, fun k ↦ ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact hS_eq.ge
    · have hdist := mathcalR0_le_dist X hkj.symm
      have htri : ‖X j - X k‖ ≤ ‖S - X j‖ + ‖S - X k‖ := by
        rw [show X j - X k = (S - X k) - (S - X j) by ring, add_comm]
        exact norm_sub_le _ _
      linarith

theorem excisedClosedDomain_subset_closedBall_sdiff {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    excisedClosedDomain X r₀ ⊆ closedBall (0 : ℂ) 1 \ cornerSet X := by
  intro Z hZ
  refine ⟨hZ.1, ?_⟩
  rw [mem_cornerSet_iff]
  rintro ⟨j, rfl⟩
  have hle := hZ.2 j
  rw [sub_self, norm_zero] at hle
  linarith

theorem isCompact_excisedClosedDomain {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) :
    IsCompact (excisedClosedDomain X r₀) := by
  have heq : excisedClosedDomain X r₀ =
      closedBall (0 : ℂ) 1 ∩ ⋂ j : Fin m, {Z : ℂ | r₀ ≤ ‖Z - X j‖} := by
    ext Z; simp [mem_excisedClosedDomain_iff]
  rw [heq]
  refine (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_iInter fun j ↦ ?_)
  exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm

theorem zero_mem_excisedClosedDomain {m : ℕ} {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {r₀ : ℝ} (hr₀ : r₀ ≤ 1) :
    (0 : ℂ) ∈ excisedClosedDomain X r₀ := by
  refine ⟨mem_closedBall_self zero_le_one, fun j ↦ ?_⟩
  rw [zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp (hX j)]
  exact hr₀

theorem IsSubadditiveOnPos.mul_nat {ω : ℝ → ℝ} (hω : IsSubadditiveOnPos ω) :
    ∀ n : ℕ, 0 < n → ∀ η > 0, ω ((n : ℝ) * η) ≤ (n : ℝ) * ω η := by
  intro n hn η hη
  induction n with
  | zero => exact False.elim (lt_irrefl 0 hn)
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk : 0 < k + 1 := Nat.succ_pos k
      have h1 : 0 < ((k + 1 : ℕ) : ℝ) * η := by positivity
      have hstep := hω (((k + 1 : ℕ) : ℝ) * η) h1 η hη
      have ihk := ih hk
      push_cast at hstep ihk ⊢
      have hm1 : ((k : ℝ) + 1 + 1) * η = ((k : ℝ) + 1) * η + η := by ring
      have hm2 : ((k : ℝ) + 1 + 1) * ω η = ((k : ℝ) + 1) * ω η + ω η := by ring
      rw [hm1, hm2]
      linarith

theorem IsSubadditiveOnPos.mul_le {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ioi 0))
    (hω_sub : IsSubadditiveOnPos ω) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ω (lam * η) ≤ (lam + 1) * ω η := by
  let n : ℕ := Nat.ceil lam
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hlam
  have hle_n : lam ≤ n := Nat.le_ceil lam
  have hn_lt : (n : ℝ) < lam + 1 := Nat.ceil_lt_add_one hlam.le
  have h1 : 0 < lam * η := mul_pos hlam hη
  have h2 : 0 < (n : ℝ) * η := mul_pos (Nat.cast_pos.mpr hn_pos) hη
  have hm := hω_mono h1 h2 (mul_le_mul_of_nonneg_right hle_n hη.le)
  have hnat := hω_sub.mul_nat n hn_pos η hη
  have hω_nn : 0 ≤ ω η := by
    have hself := hω_sub η hη η hη
    have h2η := hω_mono hη (add_pos hη hη) (le_add_of_nonneg_right hη.le)
    linarith
  exact hm.trans (hnat.trans (mul_le_mul_of_nonneg_right hn_lt.le hω_nn))

theorem IsSubadditiveOnPos.id_le_const_mul {ω : ℝ → ℝ} (hω_pos : ∀ η > 0, 0 < ω η)
    (hω_mono : MonotoneOn ω (Ioi 0)) (hω_sub : IsSubadditiveOnPos ω)
    {η : ℝ} (hη : η ∈ Ioc 0 2) :
    η ≤ (2 / ω 1) * ω η := by
  have hω1 : 0 < ω 1 := hω_pos 1 one_pos
  rcases le_or_gt η 1 with hη1 | hη1
  · let n : ℕ := Nat.floor (1 / η) + 1
    have hn_pos : 0 < n := Nat.succ_pos _
    have hinv_ge : 1 ≤ 1 / η := (one_le_div hη.1).mpr hη1
    have hlt_n : 1 / η < (n : ℝ) := by
      push_cast [n]
      exact Nat.lt_floor_add_one (1 / η)
    have hn_le : (n : ℝ) ≤ 2 / η := by
      have hf := Nat.floor_le (by positivity : 0 ≤ 1 / η)
      have h2 : 2 / η = 1 / η + 1 / η := by ring
      push_cast [n]
      linarith
    have h1_lt : 1 < (n : ℝ) * η := by
      calc (1 : ℝ) = (1 / η) * η := (div_mul_cancel₀ 1 hη.1.ne').symm
        _ < (n : ℝ) * η := mul_lt_mul_of_pos_right hlt_n hη.1
    have hpos_nη : 0 < (n : ℝ) * η := mul_pos (Nat.cast_pos.mpr hn_pos) hη.1
    have hm : ω 1 ≤ ω ((n : ℝ) * η) := hω_mono one_pos hpos_nη h1_lt.le
    have hnat := hω_sub.mul_nat n hn_pos η hη.1
    have hup : (n : ℝ) * ω η ≤ (2 / η) * ω η :=
      mul_le_mul_of_nonneg_right hn_le (hω_pos η hη.1).le
    have hcomb : ω 1 ≤ (2 / η) * ω η := hm.trans (hnat.trans hup)
    have hmul : η * ω 1 ≤ 2 * ω η := by
      calc η * ω 1 ≤ η * ((2 / η) * ω η) := mul_le_mul_of_nonneg_left hcomb hη.1.le
        _ = 2 * ω η := by field_simp [hη.1.ne']
    calc η = η * ω 1 / ω 1 := by field_simp [hω1.ne']
      _ ≤ 2 * ω η / ω 1 := div_le_div_of_nonneg_right hmul hω1.le
      _ = (2 / ω 1) * ω η := by ring
  · have hm : ω 1 ≤ ω η := hω_mono one_pos hη.1 hη1.le
    have h1 : 1 ≤ ω η / ω 1 := (one_le_div hω1).mpr hm
    calc η ≤ 2 := hη.2
      _ ≤ 2 * (ω η / ω 1) := le_mul_of_one_le_right zero_le_two h1
      _ = (2 / ω 1) * ω η := by ring

theorem IsSubadditiveOnPos.id_le_const_mul_of_le_one {ω : ℝ → ℝ}
    (hω_pos : ∀ η > 0, 0 < ω η) (hω_mono : MonotoneOn ω (Ioi 0)) (hω_sub : IsSubadditiveOnPos ω)
    {r η : ℝ} (hr : r ∈ Ioc 0 1) (hη : η ∈ Ioc 0 2) :
    η ≤ 2 * (ω η / ω r) := by
  have h1 := hω_sub.id_le_const_mul hω_pos hω_mono hη
  have hωr_pos : 0 < ω r := hω_pos r hr.1
  have hωr_le : ω r ≤ ω 1 := hω_mono hr.1 one_pos hr.2
  have hωη_nn : 0 ≤ ω η := (hω_pos η hη.1).le
  calc η ≤ (2 / ω 1) * ω η := h1
    _ ≤ (2 / ω r) * ω η := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two hωr_pos hωr_le) hωη_nn
    _ = 2 * (ω η / ω r) := by ring

end CoreDefinitions

/-! ### Section 2: Walsh–Sewell / Tamrazov Conformal Regularity Bridge -/

section RegularityBridge

private lemma isOpen_compl_cornerSet {m : ℕ} (X : Fin m → ℂ) : IsOpen (cornerSet X)ᶜ :=
  (Set.finite_range X).isClosed.isOpen_compl

private lemma ball_union_compl_cornerSet_inter_sphere {m : ℕ} {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) :
    ball (0 : ℂ) 1 ∪ ((cornerSet X)ᶜ ∩ sphere (0 : ℂ) 1) =
      closedBall (0 : ℂ) 1 \ cornerSet X := by
  ext z
  simp only [mem_union, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_cornerSet_iff]
  constructor
  · rintro (hz | ⟨hz_not, hz_sph⟩)
    · refine ⟨ball_subset_closedBall hz, ?_⟩
      rintro ⟨j, rfl⟩
      have h1 : ‖X j‖ = 1 := mem_sphere_zero_iff_norm.mp (hX j)
      have h2 : ‖X j‖ < 1 := mem_ball_zero_iff.mp hz
      linarith
    · exact ⟨sphere_subset_closedBall hz_sph, hz_not⟩
  · rintro ⟨hz_cb, hz_not⟩
    rw [← ball_union_sphere (x := (0 : ℂ)) (ε := 1)] at hz_cb
    rcases hz_cb with hz_ball | hz_sph
    · exact Or.inl hz_ball
    · exact Or.inr ⟨hz_not, hz_sph⟩

theorem hasDerivWithinAt_sphere_sdiff_iff {m : ℕ} {X : Fin m → ℂ} {σ : ℂ → ℂ} {v T : ℂ}
    (hT : T ∉ cornerSet X) :
    HasDerivWithinAt σ v (sphere (0 : ℂ) 1 \ cornerSet X) T ↔
      HasDerivWithinAt σ v (sphere (0 : ℂ) 1) T := by
  have hmem : (cornerSet X)ᶜ ∈ 𝓝 T := (isOpen_compl_cornerSet X).mem_nhds hT
  rw [hasDerivWithinAt_iff_tendsto_slope, hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : 𝓝[(sphere (0 : ℂ) 1 \ cornerSet X) \ {T}] T = 𝓝[sphere (0 : ℂ) 1 \ {T}] T := by
    rw [Set.sdiff_eq, Set.sdiff_eq, Set.inter_right_comm, ← Set.sdiff_eq (sphere (0 : ℂ) 1) {T},
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)]
  rw [hdiff]

theorem continuousOn_derivExt_closedBall_sdiff {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) :
    ContinuousOn (Complex.derivExt σ σ'Γ) (closedBall (0 : ℂ) 1 \ cornerSet X) := by
  rw [← ball_union_compl_cornerSet_inter_sphere hX]
  refine Complex.continuousOn_derivExt_ball_union_of_isOpen (isOpen_compl_cornerSet X)
    hσ_cont hσ_diff ?_ ?_
  · intro T hT
    have hT' : T ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hT.2, hT.1⟩
    exact (hasDerivWithinAt_sphere_sdiff_iff hT.1).mp (hσ'Γ_deriv T hT')
  · simpa only [Set.inter_comm, ← Set.sdiff_eq] using hσ'Γ_cont

theorem derivExt_ne_zero_closedBall_sdiff {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (ball (0 : ℂ) 1))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X) :
    Complex.derivExt σ σ'Γ Z ≠ 0 := by
  have hz_cb := hZ.1
  rw [← ball_union_sphere (x := (0 : ℂ)) (ε := 1)] at hz_cb
  rcases hz_cb with hz_ball | hz_sph
  · rw [Complex.derivExt_of_mem_ball hz_ball]
    exact TauCeti.deriv_ne_zero_of_injOn hσ_diff isOpen_ball hσ_inj hz_ball
  · rw [Complex.derivExt_of_mem_sphere hz_sph]
    exact hσ'Γ_ne Z ⟨hz_sph, hZ.2⟩

theorem continuousOn_chordQuotient_closedBall_sdiff {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ Complex.chordQuotient σ σ'Γ p.1 p.2)
      ((closedBall (0 : ℂ) 1 \ cornerSet X) ×ˢ (closedBall (0 : ℂ) 1 \ cornerSet X)) := by
  rw [← ball_union_compl_cornerSet_inter_sphere hX]
  refine Complex.continuousOn_chordQuotient_ball_union_of_isOpen (isOpen_compl_cornerSet X)
    hσ_cont hσ_diff ?_ ?_
  · intro T hT
    have hT' : T ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hT.2, hT.1⟩
    exact (hasDerivWithinAt_sphere_sdiff_iff hT.1).mp (hσ'Γ_deriv T hT')
  · simpa only [Set.inter_comm, ← Set.sdiff_eq] using hσ'Γ_cont

theorem chordQuotient_ne_zero_closedBall_sdiff {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    {S Z : ℂ} (hS : S ∈ closedBall (0 : ℂ) 1 \ cornerSet X)
    (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X) :
    Complex.chordQuotient σ σ'Γ S Z ≠ 0 := by
  by_cases hSZ : S = Z
  · rw [Complex.chordQuotient_of_eq hSZ]
    exact derivExt_ne_zero_closedBall_sdiff hσ_diff (hσ_inj.mono ball_subset_closedBall)
      hσ'Γ_ne hS
  · rw [Complex.chordQuotient_of_ne hSZ]
    exact div_ne_zero (sub_ne_zero.mpr (hσ_inj.ne hS.1 hZ.1 hSZ)) (sub_ne_zero.mpr hSZ)

theorem conformalQuot_eq_chordQuotient {σ σ'Γ : ℂ → ℂ} {S Z : ℂ} (hSZ : S ≠ Z) :
    conformalQuot σ S Z = Complex.chordQuotient σ σ'Γ S Z := by
  rw [conformalQuot_apply, Complex.chordQuotient_of_ne hSZ]

end RegularityBridge

/-! ### Section 3: Excised-Domain Quotient Bounds (Lemmas 4–5) -/

section ExcisedBounds

private lemma chordQuotient_continuousOn_excised {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {r₀ : ℝ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) :
    ContinuousOn (fun p : ℂ × ℂ ↦ Complex.chordQuotient σ σ'Γ p.1 p.2)
      (excisedClosedDomain X r₀ ×ˢ excisedClosedDomain X r₀) :=
  (continuousOn_chordQuotient_closedBall_sdiff hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont).mono
    (Set.prod_mono (excisedClosedDomain_subset_closedBall_sdiff hr₀_pos)
      (excisedClosedDomain_subset_closedBall_sdiff hr₀_pos))

/-- **Lemma 4**: uniform upper bound on `conformalQuot`, `conformalQuotRe`,
and `conformalQuotIm` over `excisedClosedDomain X r₀`. -/
theorem exists_bound_conformalQuot_excised {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ} {r₀ : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1) :
    ∃ M > 0, ∀ S ∈ excisedClosedDomain X r₀, ∀ Z ∈ excisedClosedDomain X r₀, S ≠ Z →
      ‖conformalQuot σ S Z‖ ≤ M ∧
      ‖conformalQuotRe σ S Z‖ ≤ M ∧
      ‖conformalQuotIm σ S Z‖ ≤ M := by
  let K : Set ℂ := excisedClosedDomain X r₀
  have hcont := chordQuotient_continuousOn_excised hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hr₀_pos
  have h0 : (0 : ℂ) ∈ K := zero_mem_excisedClosedDomain hX hr₀_le
  obtain ⟨p₀, _, hp₀_max⟩ := ((isCompact_excisedClosedDomain X r₀).prod
    (isCompact_excisedClosedDomain X r₀)).exists_isMaxOn ⟨(0, 0), h0, h0⟩ hcont.norm
  refine ⟨max ‖Complex.chordQuotient σ σ'Γ p₀.1 p₀.2‖ 1, by positivity, fun S hS Z hZ hSZ ↦ ?_⟩
  have hbd : ‖conformalQuot σ S Z‖ ≤ max ‖Complex.chordQuotient σ σ'Γ p₀.1 p₀.2‖ 1 := by
    rw [conformalQuot_eq_chordQuotient (σ'Γ := σ'Γ) hSZ]
    have hp : (S, Z) ∈ K ×ˢ K := ⟨hS, hZ⟩
    exact (hp₀_max hp).trans (le_max_left _ _)
  exact ⟨hbd, (norm_conformalQuotRe_le σ S Z).trans hbd,
    (norm_conformalQuotIm_le σ S Z).trans hbd⟩

/-- **Lemma 5**: uniform strictly positive lower bound on
`‖conformalQuot σ S Z‖` over `excisedClosedDomain X r₀`. -/
theorem exists_lower_bound_conformalQuot_excised {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {r₀ : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1) :
    ∃ m₀ > 0, ∀ S ∈ excisedClosedDomain X r₀, ∀ Z ∈ excisedClosedDomain X r₀, S ≠ Z →
      m₀ ≤ ‖conformalQuot σ S Z‖ := by
  let K : Set ℂ := excisedClosedDomain X r₀
  have hK_sub : K ⊆ closedBall (0 : ℂ) 1 \ cornerSet X :=
    excisedClosedDomain_subset_closedBall_sdiff hr₀_pos
  have hcont := chordQuotient_continuousOn_excised hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hr₀_pos
  have h0 : (0 : ℂ) ∈ K := zero_mem_excisedClosedDomain hX hr₀_le
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := ((isCompact_excisedClosedDomain X r₀).prod
    (isCompact_excisedClosedDomain X r₀)).exists_isMinOn ⟨(0, 0), h0, h0⟩ hcont.norm
  have hne := chordQuotient_ne_zero_closedBall_sdiff hσ_diff hσ_inj hσ'Γ_ne
    (hK_sub hp₀_mem.1) (hK_sub hp₀_mem.2)
  refine ⟨‖Complex.chordQuotient σ σ'Γ p₀.1 p₀.2‖, norm_pos_iff.mpr hne, fun S hS Z hZ hSZ ↦ ?_⟩
  rw [conformalQuot_eq_chordQuotient (σ'Γ := σ'Γ) hSZ]
  have hp : (S, Z) ∈ K ×ˢ K := ⟨hS, hZ⟩
  exact hp₀_min hp

end ExcisedBounds

/-! ### Section 4: Corner-Weighted Global Quotient Bounds (Lemmas 6–7) -/

section CornerWeightedBounds

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma rpow_le_max_of_mem_Icc {a b x p : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    x ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (ha.trans_le hx.1).le hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hx.1 hp).trans (le_max_left _ _)

private lemma min_le_rpow_of_mem_Icc {a b x p : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    min (a ^ p) (b ^ p) ≤ x ^ p := by
  rcases le_total 0 p with hp | hp
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1 hp)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2 hp)

private lemma norm_sub_corner_le_two {S Xj : ℂ} (hS : S ∈ closedBall (0 : ℂ) 1)
    (hXj : Xj ∈ sphere (0 : ℂ) 1) : ‖S - Xj‖ ≤ 2 := by
  have hS1 : ‖S‖ ≤ 1 := mem_closedBall_zero_iff.mp hS
  have hX1 : ‖Xj‖ = 1 := mem_sphere_zero_iff_norm.mp hXj
  exact (norm_sub_le _ _).trans (by linarith)

private lemma prod_add_le_const_of_forall_ge {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {a : ℝ} (ha : 0 < a) {S Z : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hZ : Z ∈ closedBall (0 : ℂ) 1)
    (hge : ∀ j, a ≤ ‖S - X j‖ + ‖Z - X j‖) :
    ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ∏ j, max (a ^ (β j)) (4 ^ (β j)) := by
  refine prod_le_prod_nn Finset.univ (fun j _ ↦ Real.rpow_nonneg (by positivity) _) fun j _ ↦ ?_
  refine rpow_le_max_of_mem_Icc ha ⟨hge j, ?_⟩
  linarith [norm_sub_corner_le_two (sphere_subset_closedBall hS) (hX j),
    norm_sub_corner_le_two hZ (hX j)]

private lemma const_le_prod_add_of_forall_ge {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {a : ℝ} (ha : 0 < a) {S Z : ℂ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hZ : Z ∈ closedBall (0 : ℂ) 1)
    (hge : ∀ j, a ≤ ‖S - X j‖ + ‖Z - X j‖) :
    ∏ j, min (a ^ (β j)) (4 ^ (β j)) ≤ ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
  refine prod_le_prod_nn Finset.univ (fun j _ ↦ le_min (Real.rpow_pos_of_pos ha _).le
    (Real.rpow_pos_of_pos (by norm_num) _).le) fun j _ ↦ ?_
  refine min_le_rpow_of_mem_Icc ha ⟨hge j, ?_⟩
  linarith [norm_sub_corner_le_two (sphere_subset_closedBall hS) (hX j),
    norm_sub_corner_le_two hZ (hX j)]

private lemma convex_combo_mem_closedBall {A B : ℂ} (hA : A ∈ closedBall (0 : ℂ) 1)
    (hB : B ∈ closedBall (0 : ℂ) 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • A + t • B ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hA hB ⊢
  calc ‖(1 - t) • A + t • B‖ ≤ ‖(1 - t) • A‖ + ‖t • B‖ := norm_add_le _ _
    _ = (1 - t) * ‖A‖ + t * ‖B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * 1 + t * 1 := by gcongr
    _ = 1 := by ring

private lemma not_mem_cornerSet_of_near {m : ℕ} {X : Fin m → ℂ} {p : ℂ} {j : Fin m} {a : ℝ}
    (hlow : 0 < ‖p - X j‖) (hup : ‖p - X j‖ < a) (hsep : 2 * a ≤ mathcalR0 X) :
    p ∉ cornerSet X := by
  rw [mem_cornerSet_iff]; rintro ⟨k, hk⟩
  rcases eq_or_ne k j with rfl | hkj
  · rw [hk, sub_self, norm_zero] at hlow; exact lt_irrefl 0 hlow
  · have hdist := mathcalR0_le_dist X hkj.symm
    have htri := norm_sub_le (p - X k) (p - X j)
    rw [show (p - X k) - (p - X j) = X j - X k by ring, add_comm] at htri
    have hk0 : ‖p - X k‖ = 0 := by rw [hk, sub_self, norm_zero]
    linarith

private lemma prod_erase_le_const_of_near {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) {j : Fin m}
    {a b : ℝ} (ha : 0 < a) (hup : ‖p - X j‖ ≤ b) (hsep : a + b ≤ mathcalR0 X) :
    ∏ k ∈ Finset.univ.erase j, ‖p - X k‖ ^ (β k) ≤
      ∏ k : Fin m, max (max (a ^ (β k)) (4 ^ (β k))) 1 := by
  have h1 : ∏ k ∈ Finset.univ.erase j, ‖p - X k‖ ^ (β k) ≤
      ∏ k ∈ Finset.univ.erase j, max (max (a ^ (β k)) (4 ^ (β k))) 1 := by
    refine prod_le_prod_nn _ (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hdist := mathcalR0_le_dist X hkj.symm
    have htri := norm_sub_le (p - X k) (p - X j)
    rw [show (p - X k) - (p - X j) = X j - X k by ring, add_comm] at htri
    have ha_le : a ≤ ‖p - X k‖ := by linarith
    have h4 : ‖p - X k‖ ≤ 4 := (norm_sub_corner_le_two hp (hX k)).trans (by norm_num)
    exact (rpow_le_max_of_mem_Icc ha ⟨ha_le, h4⟩).trans (le_max_left _ _)
  refine h1.trans ?_
  rw [← Finset.prod_erase_mul Finset.univ
    (fun k ↦ max (max (a ^ (β k)) (4 ^ (β k))) 1) (Finset.mem_univ j)]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg fun k _ ↦ le_trans zero_le_one (le_max_right _ _)) (le_max_right _ _)

private lemma sub_corner_bound_of_mem_closedDiskAt {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {c r₀ : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hσ'_bd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j))
    (hr₀_pos : 0 < r₀) (hr₀_sep : 8 * r₀ ≤ mathcalR0 X) :
    ∃ C > 0, ∀ j : Fin m, ∀ W ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖W - X j‖ ≤ 2 * r₀ → ‖σ W - σ (X j)‖ ≤ C * ‖W - X j‖ ^ (β j + 1) := by
  let c' : ℝ := max c 1
  let K : ℝ := ∏ k : Fin m, max (max ((6 * r₀) ^ (β k)) (4 ^ (β k))) 1
  let B : ℝ := 1 + ∑ k : Fin m, (β k + 1)⁻¹
  have hc'_pos : 0 < c' := by positivity
  have hK_pos : 0 < K := Finset.prod_pos fun k _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_pos : 0 < B := by
    have hs : 0 ≤ ∑ k : Fin m, (β k + 1)⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by linarith [(hβ k).1])
    linarith
  refine ⟨c' * K * B, by positivity, fun j W hW hW_r₀ ↦ ?_⟩
  have hWX_pos : 0 < ‖W - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hW.2 ⟨j, h.symm⟩)
  have hcont_d := continuousOn_derivExt_closedBall_sdiff hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont
  have hball_eq := ball_union_compl_cornerSet_inter_sphere hX
  let U : Set ℂ := (cornerSet X)ᶜ ∩ sphere (0 : ℂ) 1
  have hcont_bu : ContinuousOn (Complex.derivExt σ σ'Γ) (ball (0 : ℂ) 1 ∪ U) :=
    hball_eq.symm ▸ hcont_d
  have hW_mem : W ∈ ball (0 : ℂ) 1 ∪ U := hball_eq.symm ▸ hW
  have hB_ge : (β j + 1)⁻¹ ≤ B := by
    have hs := Finset.single_le_sum (f := fun k ↦ (β k + 1)⁻¹)
      (fun k _ ↦ inv_nonneg.mpr (by linarith [(hβ k).1])) (Finset.mem_univ j)
    linarith
  have hε_bd : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ‖σ W - σ ((1 - ε) • X j + ε • W)‖ ≤ c' * K * B * ‖W - X j‖ ^ (β j + 1) := by
    intro ε hε
    let Wε : ℂ := (1 - ε) • X j + ε • W
    have hWε_cb : Wε ∈ closedBall (0 : ℂ) 1 := convex_combo_mem_closedBall
      (sphere_subset_closedBall (hX j)) hW.1 hε.1.le hε.2.le
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • Wε + t • W ∈ closedBall (0 : ℂ) 1 \ cornerSet X := fun t ht ↦ by
      let s : ℝ := ε + (1 - ε) * t
      have hs_pos : 0 < s := by nlinarith [hε.1, hε.2, ht.1]
      have hs_le : s ≤ 1 := by nlinarith [hε.1, hε.2, ht.1, ht.2]
      have hsub_j : ((1 - t) • Wε + t • W) - X j = (s : ℂ) * (W - X j) := by
        simp only [Wε, Complex.real_smul, s]; push_cast; ring
      have hnorm_j : ‖((1 - t) • Wε + t • W) - X j‖ = s * ‖W - X j‖ := by
        rw [hsub_j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      refine ⟨convex_combo_mem_closedBall hWε_cb hW.1 ht.1 ht.2,
        not_mem_cornerSet_of_near (a := 4 * r₀) (hnorm_j ▸ mul_pos hs_pos hWX_pos) ?_
          (by linarith)⟩
      calc ‖(1 - t) • Wε + t • W - X j‖ = s * ‖W - X j‖ := hnorm_j
        _ ≤ 1 * (2 * r₀) := mul_le_mul hs_le hW_r₀ hWX_pos.le zero_le_one
        _ < 4 * r₀ := by linarith
    have hWε_mem : Wε ∈ ball (0 : ℂ) 1 ∪ U := by
      rw [hball_eq]; simpa using hseg_mem 0 ⟨le_rfl, zero_le_one⟩
    have hftc := Complex.sub_eq_mul_integral_derivExt_of_continuousOn inter_subset_right hσ_cont
      hσ_diff hcont_bu hW_mem hWε_mem
    have hdiff_W : W - Wε = ((1 - ε : ℝ) : ℂ) * (W - X j) := by
      simp only [Wε, Complex.real_smul]; push_cast; ring
    have hγ_cont : Continuous fun t : ℝ ↦ (1 - t) • Wε + t • W :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hnorm_int : ‖∫ t in (0 : ℝ)..1, Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖ := by
      simpa using intervalIntegral.norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)) zero_le_one
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ ‖Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖) volume 0 1 :=
      (hcont_d.comp hγ_cont.continuousOn fun t ht ↦
        hseg_mem t ht).norm.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ c' * K * ‖W - X j‖ ^ (β j) * (ε + (1 - ε) * t) ^ (β j)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
      refine ContinuousOn.rpow_const (f := fun t : ℝ ↦ ε + (1 - ε) * t)
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun t ht ↦ Or.inl ?_
      rw [uIcc_of_le zero_le_one] at ht; linarith [hε.1, mul_nonneg (sub_nonneg.mpr hε.2.le) ht.1]
    have hint_le : ∫ t in (0 : ℝ)..1, ‖Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖ ≤
        c' * K * ‖W - X j‖ ^ (β j) * ∫ t in (0 : ℝ)..1, (ε + (1 - ε) * t) ^ (β j) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
      have hmem := hseg_mem t ht
      let s : ℝ := ε + (1 - ε) * t
      have hs_pos : 0 < s := by nlinarith [hε.1, hε.2, ht.1]
      have hs_le : s ≤ 1 := by nlinarith [hε.1, hε.2, ht.1, ht.2]
      have hsub_j : ((1 - t) • Wε + t • W) - X j = (s : ℂ) * (W - X j) := by
        simp only [Wε, Complex.real_smul, s]; push_cast; ring
      have hnorm_j : ‖((1 - t) • Wε + t • W) - X j‖ = s * ‖W - X j‖ := by
        rw [hsub_j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have hle_2r : ‖((1 - t) • Wε + t • W) - X j‖ ≤ 2 * r₀ := by
        rw [hnorm_j]; exact (mul_le_of_le_one_left hWX_pos.le hs_le).trans hW_r₀
      have hprod_other := prod_erase_le_const_of_near (β := β) (a := 6 * r₀)
        hX hmem.1 (by positivity) hle_2r (by linarith)
      have hderiv_le := hσ'_bd ((1 - t) • Wε + t • W) hmem
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ ‖((1 - t) • Wε + t • W) - X k‖ ^ (β k)) (Finset.mem_univ j)] at hderiv_le
      have hprod_nn : 0 ≤ ‖((1 - t) • Wε + t • W) - X j‖ ^ (β j) *
          ∏ k ∈ Finset.univ.erase j, ‖((1 - t) • Wε + t • W) - X k‖ ^ (β k) :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      calc ‖Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖
          ≤ c * (‖((1 - t) • Wε + t • W) - X j‖ ^ (β j) *
              ∏ k ∈ Finset.univ.erase j, ‖((1 - t) • Wε + t • W) - X k‖ ^ (β k)) := hderiv_le
        _ ≤ c' * (‖((1 - t) • Wε + t • W) - X j‖ ^ (β j) * K) := by
            gcongr; exact le_max_left _ _
        _ = c' * K * ‖W - X j‖ ^ (β j) * s ^ (β j) := by
            rw [hnorm_j, Real.mul_rpow hs_pos.le hWX_pos.le]; ring
    have hint_pow : (1 - ε) * ∫ t in (0 : ℝ)..1, (ε + (1 - ε) * t) ^ (β j) ≤ B := by
      let F : ℝ → ℝ := fun t ↦ (ε + (1 - ε) * t) ^ (β j + 1) / (β j + 1)
      have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F ((1 - ε) * (ε + (1 - ε) * t) ^ (β j)) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have hs_pos : 0 < ε + (1 - ε) * t := by nlinarith [hε.1, hε.2, ht.1]
        have hg : HasDerivAt (fun x : ℝ ↦ ε + (1 - ε) * x) (1 - ε) t := by
          simpa using ((hasDerivAt_id t).const_mul (1 - ε)).const_add ε
        refine (((Real.hasDerivAt_rpow_const (p := β j + 1)
          (Or.inl hs_pos.ne')).comp t hg).div_const (β j + 1)).congr_deriv ?_
        have hne : β j + 1 ≠ 0 := by linarith [(hβ j).1]
        rw [add_sub_cancel_right]; field_simp [hne]
      have hint_s : IntervalIntegrable
          (fun t : ℝ ↦ (1 - ε) * (ε + (1 - ε) * t) ^ (β j)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
        refine ContinuousOn.rpow_const (f := fun t : ℝ ↦ ε + (1 - ε) * t)
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun t ht ↦ Or.inl ?_
        rw [uIcc_of_le zero_le_one] at ht; linarith [hε.1, mul_nonneg (sub_nonneg.mpr hε.2.le) ht.1]
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_s]
      simp only [F, mul_one, mul_zero, add_zero]
      have hβ1 : 0 < β j + 1 := by linarith [(hβ j).1]
      have hε_nn : 0 ≤ ε ^ (β j + 1) := Real.rpow_nonneg hε.1.le _
      calc (ε + (1 - ε)) ^ (β j + 1) / (β j + 1) - ε ^ (β j + 1) / (β j + 1)
          = (1 - ε ^ (β j + 1)) / (β j + 1) := by rw [add_sub_cancel, Real.one_rpow]; ring
        _ ≤ 1 / (β j + 1) := div_le_div_of_nonneg_right (by linarith) hβ1.le
        _ ≤ B := by simpa [one_div] using hB_ge
    have hnorm_diff : ‖W - Wε‖ = (1 - ε) * ‖W - X j‖ := by
      rw [hdiff_W, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hε.2.le)]
    calc ‖σ W - σ Wε‖
        = ‖W - Wε‖ * ‖∫ t in (0 : ℝ)..1, Complex.derivExt σ σ'Γ ((1 - t) • Wε + t • W)‖ := by
          rw [hftc, norm_mul]
      _ ≤ (1 - ε) * ‖W - X j‖ *
            (c' * K * ‖W - X j‖ ^ (β j) * ∫ t in (0 : ℝ)..1, (ε + (1 - ε) * t) ^ (β j)) := by
          rw [hnorm_diff]
          exact mul_le_mul_of_nonneg_left (hnorm_int.trans hint_le)
            (mul_nonneg (sub_nonneg.mpr hε.2.le) hWX_pos.le)
      _ = c' * K * ((1 - ε) * ∫ t in (0 : ℝ)..1, (ε + (1 - ε) * t) ^ (β j)) *
            (‖W - X j‖ ^ (β j) * ‖W - X j‖) := by ring
      _ = c' * K * ((1 - ε) * ∫ t in (0 : ℝ)..1, (ε + (1 - ε) * t) ^ (β j)) *
            ‖W - X j‖ ^ (β j + 1) := by rw [← Real.rpow_add_one hWX_pos.ne']
      _ ≤ c' * K * B * ‖W - X j‖ ^ (β j + 1) := by gcongr
  have hlim_pt : Tendsto (fun ε : ℝ ↦ (1 - ε) • X j + ε • W) (𝓝[>] 0) (𝓝 (X j)) := by
    have hc : Continuous fun ε : ℝ ↦ (1 - ε) • X j + ε • W :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem_cb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε) • X j + ε • W ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact convex_combo_mem_closedBall (sphere_subset_closedBall (hX j)) hW.1 hε.1.le hε.2.le
  have hlim_σ : Tendsto (fun ε : ℝ ↦ ‖σ W - σ ((1 - ε) • X j + ε • W)‖) (𝓝[>] 0)
      (𝓝 ‖σ W - σ (X j)‖) :=
    (tendsto_const_nhds.sub ((hσ_cont (X j) (sphere_subset_closedBall (hX j))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_pt hmem_cb))).norm
  exact le_of_tendsto hlim_σ (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hε_bd ε hε)

private lemma upper_bound_of_dist_ge_half_r0 {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {σ : ℂ → ℂ} {Mσ' r₀ L_half : ℝ}
    (hMσ' : ∀ x ∈ closedBall (0 : ℂ) 1, ‖σ x‖ ≤ Mσ') (hr₀_pos : 0 < r₀)
    (hL_half_pos : 0 < L_half)
    (hL_half_def : L_half = ∏ k : Fin m, min ((r₀ / 2) ^ (β k)) (4 ^ (β k)))
    {S Z : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) (hZ : Z ∈ closedBall (0 : ℂ) 1)
    (hSZ_ge : r₀ / 2 ≤ ‖S - Z‖)
    (hge : ∀ k, r₀ / 2 ≤ ‖S - X k‖ + ‖Z - X k‖) :
    ‖conformalQuot σ S Z‖ ≤ (4 * Mσ' / r₀ / L_half) * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
  have hnum : ‖σ S - σ Z‖ ≤ 2 * Mσ' := by
    have h1 := hMσ' S (sphere_subset_closedBall hS)
    have h2 := hMσ' Z hZ
    exact (norm_sub_le _ _).trans (by linarith)
  have hq : ‖conformalQuot σ S Z‖ ≤ 4 * Mσ' / r₀ := by
    rw [conformalQuot_apply, norm_div]
    calc ‖σ S - σ Z‖ / ‖S - Z‖ ≤ (2 * Mσ') / (r₀ / 2) :=
          div_le_div₀ (by linarith [norm_nonneg (σ S - σ Z)]) hnum (half_pos hr₀_pos) hSZ_ge
      _ = 4 * Mσ' / r₀ := by ring
  have hprod := const_le_prod_add_of_forall_ge (β := β) hX (half_pos hr₀_pos) hS hZ hge
  rw [← hL_half_def] at hprod
  have hMσ'_nn : 0 ≤ Mσ' := (norm_nonneg (σ S)).trans (hMσ' S (sphere_subset_closedBall hS))
  calc ‖conformalQuot σ S Z‖ ≤ 4 * Mσ' / r₀ := hq
    _ = (4 * Mσ' / r₀ / L_half) * L_half := by field_simp [hL_half_pos.ne']
    _ ≤ (4 * Mσ' / r₀ / L_half) * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) :=
        mul_le_mul_of_nonneg_left hprod
          (div_nonneg (div_nonneg (mul_nonneg (by norm_num) hMσ'_nn) hr₀_pos.le) hL_half_pos.le)

/-- **Lemma 6**: corner-weighted upper bound on `conformalQuot`. -/
theorem exists_upper_bound_conformalQuot {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {c : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hσ'_bd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j)) :
    ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖conformalQuot σ S Z‖ ≤ C * ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
  let r₀ : ℝ := mathcalR0 X / 8
  have hr₀_pos : 0 < r₀ := div_pos (mathcalR0_pos hX_inj) (by norm_num)
  have hr₀_le_quarter : r₀ ≤ 1 / 4 := by have := mathcalR0_le_two hX; dsimp [r₀]; linarith
  have hr₀_sep : 8 * r₀ ≤ mathcalR0 X := by dsimp [r₀]; linarith
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_conformalQuot_excised hX hσ_cont hσ_diff hσ'Γ_deriv
    hσ'Γ_cont (half_pos hr₀_pos) (by linarith)
  obtain ⟨Mσ, hMσ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hσ_cont
  let Mσ' : ℝ := max Mσ 1
  have hMσ' : ∀ x ∈ closedBall (0 : ℂ) 1, ‖σ x‖ ≤ Mσ' := fun x hx ↦
    (hMσ x hx).trans (le_max_left Mσ 1)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := sub_corner_bound_of_mem_closedDiskAt hX hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ hσ'_bd hr₀_pos hr₀_sep
  let c' : ℝ := max c 1
  let K6 : ℝ := ∏ k : Fin m, max (max ((6 * r₀) ^ (β k)) (4 ^ (β k))) 1
  let L13 : ℝ := ∏ k : Fin m, min (min ((13 * r₀) ^ (β k)) (4 ^ (β k))) 1
  let L_half : ℝ := ∏ k : Fin m, min ((r₀ / 2) ^ (β k)) (4 ^ (β k))
  have hc'_pos : 0 < c' := by positivity
  have hK6_pos : 0 < K6 := Finset.prod_pos fun k _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL13_pos : 0 < L13 := Finset.prod_pos fun k _ ↦ lt_min (lt_min
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)) zero_lt_one
  have hL_half_pos : 0 < L_half := Finset.prod_pos fun k _ ↦ lt_min
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
  let C₁ : ℝ := c' * K6 * 5 / L13
  let C₂' : ℝ := 12 * C₂ / L13
  let C₃₄ : ℝ := 4 * Mσ' / r₀ / L_half
  let C₅ : ℝ := M / L_half
  let C : ℝ := max (max C₁ C₂') (max C₃₄ C₅)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C₅)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun Z hZ S hS hSZ ↦ ?_⟩
  have hcont_d := continuousOn_derivExt_closedBall_sdiff hX hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont
  have hball_eq := ball_union_compl_cornerSet_inter_sphere hX
  let U : Set ℂ := (cornerSet X)ᶜ ∩ sphere (0 : ℂ) 1
  have hcont_bu : ContinuousOn (Complex.derivExt σ σ'Γ) (ball (0 : ℂ) 1 ∪ U) :=
    hball_eq.symm ▸ hcont_d
  by_cases hZ_near : ∃ j : Fin m, ‖Z - X j‖ ≤ r₀
  · obtain ⟨j, hj⟩ := hZ_near
    by_cases hS_near : ‖S - X j‖ ≤ 2 * r₀
    · have hprod_low : L13 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤
          ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
        have h1 : L13 ≤ ∏ k ∈ Finset.univ.erase j, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
          have hstep1 : L13 ≤
              ∏ k ∈ Finset.univ.erase j, min (min ((13 * r₀) ^ (β k)) (4 ^ (β k))) 1 := by
            dsimp only [L13]
            rw [← Finset.prod_erase_mul Finset.univ
              (fun k ↦ min (min ((13 * r₀) ^ (β k)) (4 ^ (β k))) 1) (Finset.mem_univ j)]
            exact mul_le_of_le_one_right
              (Finset.prod_nonneg fun k _ ↦ (lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_pos_of_pos (by norm_num) _)) zero_lt_one).le) (min_le_right _ _)
          refine hstep1.trans (prod_le_prod_nn _ (fun k _ ↦ (lt_min (lt_min
            (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _))
            zero_lt_one).le) fun k hk ↦ ?_)
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hdist := mathcalR0_le_dist X hkj.symm
          have htriZ := norm_sub_le (Z - X k) (Z - X j)
          rw [show (Z - X k) - (Z - X j) = X j - X k by ring, add_comm] at htriZ
          have htriS := norm_sub_le (S - X k) (S - X j)
          rw [show (S - X k) - (S - X j) = X j - X k by ring, add_comm] at htriS
          have h13 : 13 * r₀ ≤ ‖S - X k‖ + ‖Z - X k‖ := by linarith
          have h4 : ‖S - X k‖ + ‖Z - X k‖ ≤ 4 := by
            linarith [norm_sub_corner_le_two (sphere_subset_closedBall hS.1) (hX k),
              norm_sub_corner_le_two hZ.1 (hX k)]
          exact (min_le_left _ _).trans (min_le_rpow_of_mem_Icc (by positivity) ⟨h13, h4⟩)
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (‖S - X k‖ + ‖Z - X k‖) ^ (β k)) (Finset.mem_univ j), mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
      have hZj_pos : 0 < ‖Z - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ.2 ⟨j, h.symm⟩)
      have hsum_pos : 0 < ‖S - X j‖ + ‖Z - X j‖ := by linarith [norm_nonneg (S - X j)]
      by_cases hSZ_le : ‖S - Z‖ ≤ (1 / 2) * ‖Z - X j‖
      · have hS_mem : S ∈ ball (0 : ℂ) 1 ∪ U :=
          hball_eq.symm ▸ ⟨sphere_subset_closedBall hS.1, hS.2⟩
        have hZ_mem : Z ∈ ball (0 : ℂ) 1 ∪ U := hball_eq.symm ▸ hZ
        have hftc := Complex.sub_eq_mul_integral_derivExt_of_continuousOn inter_subset_right
          hσ_cont hσ_diff hcont_bu hS_mem hZ_mem
        have hq_eq : conformalQuot σ S Z =
            ∫ t in (0 : ℝ)..1, Complex.derivExt σ σ'Γ ((1 - t) • Z + t • S) := by
          rw [conformalQuot_apply, hftc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hSZ)]
        have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
            (1 - t) • Z + t • S ∈ closedBall (0 : ℂ) 1 \ cornerSet X ∧
              (1 / 2) * ‖Z - X j‖ ≤ ‖((1 - t) • Z + t • S) - X j‖ ∧
              ‖((1 - t) • Z + t • S) - X j‖ ≤ (3 / 2) * ‖Z - X j‖ := fun t ht ↦ by
          have hsub_j : ((1 - t) • Z + t • S) - X j = (Z - X j) + t • (S - Z) := by
            simp only [Complex.real_smul]; push_cast; ring
          have htri1 : ‖((1 - t) • Z + t • S) - X j‖ ≤ ‖Z - X j‖ + t * ‖S - Z‖ := by
            rw [hsub_j]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht.1]
          have htri2 : ‖Z - X j‖ - t * ‖S - Z‖ ≤ ‖((1 - t) • Z + t • S) - X j‖ := by
            rw [hsub_j]
            have h := norm_sub_norm_le (Z - X j) (-(t • (S - Z)))
            rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1, sub_neg_eq_add] at h; exact h
          have hlow : (1 / 2) * ‖Z - X j‖ ≤ ‖((1 - t) • Z + t • S) - X j‖ := by
            nlinarith [ht.1, ht.2, norm_nonneg (S - Z), hSZ_le]
          have hup : ‖((1 - t) • Z + t • S) - X j‖ ≤ (3 / 2) * ‖Z - X j‖ := by
            nlinarith [ht.1, ht.2, norm_nonneg (S - Z), hSZ_le]
          refine ⟨⟨convex_combo_mem_closedBall hZ.1 (sphere_subset_closedBall hS.1) ht.1 ht.2,
            not_mem_cornerSet_of_near (a := 4 * r₀) (by linarith) (by linarith) (by linarith)⟩,
            hlow, hup⟩
        have hnorm_q : ‖conformalQuot σ S Z‖ ≤ c' * K6 * 5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
          rw [hq_eq]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (f := fun t : ℝ ↦ Complex.derivExt σ σ'Γ ((1 - t) • Z + t • S))
            (C := c' * K6 * 5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) fun t ht ↦ by
              rw [uIoc_of_le zero_le_one] at ht
              obtain ⟨hmem, hlow, hup⟩ := hseg t (Ioc_subset_Icc_self ht)
              have hsum_le : ‖S - X j‖ + ‖Z - X j‖ ≤ (5 / 2) * ‖Z - X j‖ := by
                have h1 : ‖S - X j‖ ≤ ‖Z - X j‖ + ‖S - Z‖ := by
                  rw [show S - X j = (Z - X j) + (S - Z) by ring]; exact norm_add_le _ _
                linarith
              have hpow_j : ‖((1 - t) • Z + t • S) - X j‖ ^ (β j) ≤
                  5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
                rcases le_total 0 (β j) with hβ0 | hβ0
                · have h1 := Real.rpow_le_rpow (norm_nonneg _) hup hβ0
                  have h2 := Real.rpow_le_rpow (by positivity)
                    (show (3 / 2 : ℝ) * ‖Z - X j‖ ≤ (3 / 2) * (‖S - X j‖ + ‖Z - X j‖) by
                      linarith [norm_nonneg (S - X j)]) hβ0
                  have h3 : (3 / 2 : ℝ) ^ (β j) ≤ 5 := by
                    have := Real.rpow_le_rpow (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 5) hβ0
                    have h5 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (hβ j).2
                    linarith [show (5 : ℝ) ^ (1 : ℝ) = 5 by norm_num]
                  rw [Real.mul_rpow (by norm_num) hsum_pos.le] at h2
                  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3
                    (Real.rpow_nonneg hsum_pos.le _)))
                · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlow hβ0
                  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity)
                    (show (1 / 5 : ℝ) * (‖S - X j‖ + ‖Z - X j‖) ≤ (1 / 2) * ‖Z - X j‖ by linarith)
                    hβ0
                  have h5 : (1 / 5 : ℝ) ^ (β j) = 5 ^ (-β j) := by
                    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                  have h5_le : (5 : ℝ) ^ (-β j) ≤ 5 := by
                    calc (5 : ℝ) ^ (-β j) ≤ (5 : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(hβ j).1])
                      _ = 5 := by norm_num
                  rw [Real.mul_rpow (by positivity) hsum_pos.le, h5] at h2
                  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h5_le
                    (Real.rpow_nonneg hsum_pos.le _)))
              have hprod_other := prod_erase_le_const_of_near (β := β) (a := 6 * r₀)
                hX hmem.1 (by positivity) (by linarith : ‖((1 - t) • Z + t • S) - X j‖ ≤ 2 * r₀)
                (by linarith)
              have hderiv_le := hσ'_bd ((1 - t) • Z + t • S) hmem
              rw [← Finset.mul_prod_erase Finset.univ
                (fun k ↦ ‖((1 - t) • Z + t • S) - X k‖ ^ (β k)) (Finset.mem_univ j)] at hderiv_le
              have hprod_nn : 0 ≤ ‖((1 - t) • Z + t • S) - X j‖ ^ (β j) *
                  ∏ k ∈ Finset.univ.erase j, ‖((1 - t) • Z + t • S) - X k‖ ^ (β k) :=
                mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                  (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              calc ‖Complex.derivExt σ σ'Γ ((1 - t) • Z + t • S)‖
                  ≤ c * (‖((1 - t) • Z + t • S) - X j‖ ^ (β j) *
                      ∏ k ∈ Finset.univ.erase j,
                        ‖((1 - t) • Z + t • S) - X k‖ ^ (β k)) := hderiv_le
                _ ≤ c' * ((5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) * K6) := by
                    gcongr; exact le_max_left _ _
                _ = c' * K6 * 5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by ring
          simpa using h
        have hC₁_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
        calc ‖conformalQuot σ S Z‖ ≤ c' * K6 * 5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := hnorm_q
          _ = C₁ * (L13 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) := by
              dsimp [C₁]; field_simp [hL13_pos.ne']
          _ ≤ C * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
              exact mul_le_mul hC₁_le hprod_low (mul_nonneg hL13_pos.le
                (Real.rpow_nonneg hsum_pos.le _)) hC_pos.le
      · push Not at hSZ_le
        have hσS := hC₂ j S ⟨sphere_subset_closedBall hS.1, hS.2⟩ hS_near
        have hσZ := hC₂ j Z hZ (by linarith)
        let M_norm : ℝ := max ‖S - X j‖ ‖Z - X j‖
        have hM_pos' : 0 < M_norm := lt_of_lt_of_le hZj_pos (le_max_right _ _)
        have hM_le_sum : M_norm ≤ ‖S - X j‖ + ‖Z - X j‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        have hsum_le_2M : ‖S - X j‖ + ‖Z - X j‖ ≤ 2 * M_norm := by
          linarith [le_max_left ‖S - X j‖ ‖Z - X j‖, le_max_right ‖S - X j‖ ‖Z - X j‖]
        have hM_le_3SZ : M_norm ≤ 3 * ‖S - Z‖ := by
          have htriS : ‖S - X j‖ ≤ ‖S - Z‖ + ‖Z - X j‖ := by
            rw [show S - X j = (S - Z) + (Z - X j) by ring]; exact norm_add_le _ _
          exact max_le (by linarith) (by linarith)
        have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ)
        have hβ1 : 0 < β j + 1 := by linarith [(hβ j).1]
        have hdiff_bd : ‖σ S - σ Z‖ ≤ 2 * C₂ * M_norm ^ (β j + 1) := by
          have htri : ‖σ S - σ Z‖ ≤ ‖σ S - σ (X j)‖ + ‖σ Z - σ (X j)‖ := by
            rw [show σ S - σ Z = (σ S - σ (X j)) - (σ Z - σ (X j)) by ring]; exact norm_sub_le _ _
          have hs1 : C₂ * ‖S - X j‖ ^ (β j + 1) ≤ C₂ * M_norm ^ (β j + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hβ1.le)
              hC₂_pos.le
          have hs2 : C₂ * ‖Z - X j‖ ^ (β j + 1) ≤ C₂ * M_norm ^ (β j + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hβ1.le)
              hC₂_pos.le
          linarith
        have hM_rpow : M_norm ^ (β j) ≤ 2 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
          rcases le_total 0 (β j) with hβ0 | hβ0
          · exact (Real.rpow_le_rpow hM_pos'.le hM_le_sum hβ0).trans
              (le_mul_of_one_le_left (Real.rpow_nonneg hsum_pos.le _) one_le_two)
          · have h1 := Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le_2M hβ0
            have h2_inv : (2 : ℝ) ^ (-β j) ≤ 2 := by
              calc (2 : ℝ) ^ (-β j) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [(hβ j).1])
                _ = 2 := by norm_num
            have hmul_eq : M_norm ^ (β j) = 2 ^ (-β j) * (2 * M_norm) ^ (β j) := by
              rw [Real.mul_rpow zero_le_two hM_pos'.le, ← mul_assoc, ← Real.rpow_add two_pos,
                neg_add_cancel, Real.rpow_zero, one_mul]
            rw [hmul_eq]
            exact mul_le_mul h2_inv h1
              (Real.rpow_nonneg (mul_nonneg zero_le_two hM_pos'.le) (β j)) zero_le_two
        have hq_bd : ‖conformalQuot σ S Z‖ ≤ 12 * C₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
          rw [conformalQuot_apply, norm_div]
          have hdiv : M_norm / ‖S - Z‖ ≤ 3 := (div_le_iff₀ hSZ_pos).mpr hM_le_3SZ
          calc ‖σ S - σ Z‖ / ‖S - Z‖ ≤ (2 * C₂ * (M_norm * M_norm ^ (β j))) / ‖S - Z‖ := by
                refine div_le_div_of_nonneg_right ?_ hSZ_pos.le
                rw [mul_comm M_norm, ← Real.rpow_add_one hM_pos'.ne']; exact hdiff_bd
            _ = 2 * C₂ * (M_norm / ‖S - Z‖) * M_norm ^ (β j) := by ring
            _ ≤ (2 * C₂ * 3) * (2 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) := by
                have hm1 : 0 ≤ 2 * C₂ := by positivity
                have hm2 : 0 ≤ M_norm / ‖S - Z‖ := div_nonneg hM_pos'.le hSZ_pos.le
                have hm3 : 0 ≤ M_norm ^ (β j) := Real.rpow_nonneg hM_pos'.le _
                gcongr
            _ = 12 * C₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by ring
        have hC₂'_le : C₂' ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        calc ‖conformalQuot σ S Z‖ ≤ 12 * C₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := hq_bd
          _ = C₂' * (L13 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) := by
              dsimp [C₂']; field_simp [hL13_pos.ne']
          _ ≤ C * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
              exact mul_le_mul hC₂'_le hprod_low (mul_nonneg hL13_pos.le
                (Real.rpow_nonneg hsum_pos.le _)) hC_pos.le
    · push Not at hS_near
      have hSZ_ge : r₀ / 2 ≤ ‖S - Z‖ := by
        have htri : ‖S - X j‖ ≤ ‖S - Z‖ + ‖Z - X j‖ := by
          rw [show S - X j = (S - Z) + (Z - X j) by ring]; exact norm_add_le _ _
        linarith
      have hbd := upper_bound_of_dist_ge_half_r0 hX hMσ' hr₀_pos hL_half_pos rfl hS.1 hZ.1
        hSZ_ge fun k ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · linarith [norm_nonneg (Z - X k)]
        · have hdist := mathcalR0_le_dist X hkj.symm
          have htriZ := norm_sub_le (Z - X k) (Z - X j)
          rw [show (Z - X k) - (Z - X j) = X j - X k by ring, add_comm] at htriZ
          linarith [norm_nonneg (S - X k)]
      exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
  · push Not at hZ_near
    by_cases hS_near : ∃ j : Fin m, ‖S - X j‖ ≤ r₀ / 2
    · obtain ⟨j, hj⟩ := hS_near
      have hSZ_ge : r₀ / 2 ≤ ‖S - Z‖ := by
        have hZj := hZ_near j
        have htri : ‖Z - X j‖ ≤ ‖S - X j‖ + ‖S - Z‖ := by
          rw [show Z - X j = (S - X j) - (S - Z) by ring]; exact norm_sub_le _ _
        linarith
      have hbd := upper_bound_of_dist_ge_half_r0 hX hMσ' hr₀_pos hL_half_pos rfl hS.1 hZ.1
        hSZ_ge fun k ↦ by linarith [hZ_near k, norm_nonneg (S - X k)]
      exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
    · push Not at hS_near
      have hprod_low := const_le_prod_add_of_forall_ge (β := β) hX (half_pos hr₀_pos) hS.1 hZ.1
        fun k ↦ by linarith [hZ_near k, norm_nonneg (S - X k)]
      have hq_bd : ‖conformalQuot σ S Z‖ ≤ M :=
        (hM S ⟨sphere_subset_closedBall hS.1, fun k ↦ (hS_near k).le⟩
          Z ⟨hZ.1, fun k ↦ by linarith [hZ_near k]⟩ hSZ).1
      have hC₅_le : C₅ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc ‖conformalQuot σ S Z‖ ≤ M := hq_bd
        _ = C₅ * L_half := by dsimp [C₅]; field_simp [hL_half_pos.ne']
        _ ≤ C * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) := by
            exact mul_le_mul hC₅_le hprod_low hL_half_pos.le hC_pos.le

/-- **Lemma 6**: component form — corner-weighted upper bound on
`‖conformalQuotRe σ S Z‖ + ‖conformalQuotIm σ S Z‖`. -/
theorem exists_upper_bound_conformalQuot_components {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {c : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (hσ'_bd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c * ∏ j, ‖Z - X j‖ ^ (β j)) :
    ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖conformalQuotRe σ S Z‖ + ‖conformalQuotIm σ S Z‖ ≤
          C * ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_upper_bound_conformalQuot hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ hσ'_bd
  refine ⟨2 * C, by linarith, fun Z hZ S hS hSZ ↦ ?_⟩
  linarith [(norm_conformalQuotRe_le σ S Z).trans (hC Z hZ S hS hSZ),
    (norm_conformalQuotIm_le σ S Z).trans (hC Z hZ S hS hSZ)]

private lemma lower_bound_of_dist_ge_half_r0 {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {σ : ℂ → ℂ} {r₀ δ K_half : ℝ}
    (hδ_pos : 0 < δ) (hK_half_pos : 0 < K_half)
    (hK_half_def : K_half = ∏ k : Fin m, max ((r₀ / 2) ^ (β k)) (4 ^ (β k)))
    (hp₀_min : ∀ S ∈ sphere (0 : ℂ) 1, ∀ Z ∈ closedBall (0 : ℂ) 1, r₀ / 2 ≤ ‖S - Z‖ →
      δ ≤ ‖σ S - σ Z‖)
    (hr₀_pos : 0 < r₀) {S Z : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) (hZ : Z ∈ closedBall (0 : ℂ) 1)
    (hSZ : S ≠ Z) (hSZ_ge : r₀ / 2 ≤ ‖S - Z‖)
    (hge : ∀ k, r₀ / 2 ≤ ‖S - X k‖ + ‖Z - X k‖) :
    (δ / (2 * K_half)) * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z‖ := by
  have hSZ_le_2 : ‖S - Z‖ ≤ 2 := by
    have h1 := mem_sphere_zero_iff_norm.mp hS
    have h2 := mem_closedBall_zero_iff.mp hZ
    exact (norm_sub_le _ _).trans (by linarith)
  have hlow : δ / 2 ≤ ‖conformalQuot σ S Z‖ := by
    rw [conformalQuot_apply, norm_div]
    exact div_le_div₀ (norm_nonneg _) (hp₀_min S hS Z hZ hSZ_ge)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ)) hSZ_le_2
  have hprod_up := prod_add_le_const_of_forall_ge (β := β) hX (half_pos hr₀_pos) hS hZ hge
  rw [← hK_half_def] at hprod_up
  calc (δ / (2 * K_half)) * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
      ≤ (δ / (2 * K_half)) * K_half := by gcongr
    _ = δ / 2 := by field_simp [hK_half_pos.ne']
    _ ≤ ‖conformalQuot σ S Z‖ := hlow

/-- **Lemma 7**: global corner-weighted lower bound on
`‖conformalQuot σ S Z‖` deduced from local lower bounds near each corner point. -/
theorem exists_lower_bound_conformalQuot {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c : ℝ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀)
    (hr₀_lt : r₀ < mathcalR0 X / 4)
    (hc : 0 < c)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall 0 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere 0 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖) :
    ∃ C > 0, ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        C * ∏ j, (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖ := by
  have hr₀_lt_half : r₀ < 1 / 2 := by have := mathcalR0_le_two hX; linarith
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_lower_bound_conformalQuot_excised hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne (half_pos hr₀_pos) (by linarith)
  let K34 : Set (ℂ × ℂ) :=
    {p : ℂ × ℂ | p.1 ∈ closedBall (0 : ℂ) 1 ∧ p.2 ∈ closedBall (0 : ℂ) 1 ∧ r₀ / 2 ≤ ‖p.1 - p.2‖}
  have hK34_cmp : IsCompact K34 := by
    have heq : K34 = (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩
        {p : ℂ × ℂ | r₀ / 2 ≤ ‖p.1 - p.2‖} := by ext p; simp [K34, and_assoc]
    rw [heq]
    exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hK34_ne : K34.Nonempty := ⟨(1, -1), mem_closedBall_zero_iff.mpr (by norm_num),
    mem_closedBall_zero_iff.mpr (by norm_num), by
      rw [show (1 : ℂ) - (-1) = (2 : ℂ) by ring]; norm_num; linarith⟩
  have hK34_cont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖σ p.1 - σ p.2‖) K34 :=
    ((hσ_cont.comp continuousOn_fst fun p (hp : p ∈ K34) ↦ hp.1).sub
      (hσ_cont.comp continuousOn_snd fun p (hp : p ∈ K34) ↦ hp.2.1)).norm
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK34_cmp.exists_isMinOn hK34_ne hK34_cont
  let δ : ℝ := ‖σ p₀.1 - σ p₀.2‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hσ_inj.ne hp₀_mem.1 hp₀_mem.2.1
    fun h ↦ by have h2 := hp₀_mem.2.2; rw [h, sub_self, norm_zero] at h2; linarith))
  have hδ_min : ∀ S ∈ sphere (0 : ℂ) 1, ∀ Z ∈ closedBall (0 : ℂ) 1, r₀ / 2 ≤ ‖S - Z‖ →
      δ ≤ ‖σ S - σ Z‖ := fun S hS Z hZ hSZ ↦
    hp₀_min (⟨sphere_subset_closedBall hS, hZ, hSZ⟩ : (S, Z) ∈ K34)
  let K5 : ℝ := ∏ k : Fin m, max (max ((5 * r₀) ^ (β k)) (4 ^ (β k))) 1
  let K_half : ℝ := ∏ k : Fin m, max ((r₀ / 2) ^ (β k)) (4 ^ (β k))
  have hK5_pos : 0 < K5 := Finset.prod_pos fun k _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_half_pos : 0 < K_half := Finset.prod_pos fun k _ ↦
    lt_of_lt_of_le (Real.rpow_pos_of_pos (half_pos hr₀_pos) _) (le_max_left _ _)
  let C : ℝ := min (c / K5) (min (δ / (2 * K_half)) (m₀ / K_half))
  have hC_pos : 0 < C := lt_min (div_pos hc hK5_pos)
    (lt_min (div_pos hδ_pos (by positivity)) (div_pos hm₀_pos hK_half_pos))
  refine ⟨C, hC_pos, fun Z hZ S hS hSZ ↦ ?_⟩
  have hprod_nn : 0 ≤ ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  by_cases hZ_near : ∃ j : Fin m, ‖Z - X j‖ ≤ r₀
  · obtain ⟨j, hj⟩ := hZ_near
    by_cases hS_near : ‖S - X j‖ ≤ 2 * r₀
    · have hprod_up : ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤
          K5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by
        have h1 : ∏ k ∈ Finset.univ.erase j, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ K5 := by
          have hstep1 : ∏ k ∈ Finset.univ.erase j, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤
              ∏ k ∈ Finset.univ.erase j, max (max ((5 * r₀) ^ (β k)) (4 ^ (β k))) 1 := by
            refine prod_le_prod_nn _ (fun k _ ↦ Real.rpow_nonneg (by positivity) _) fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hdist := mathcalR0_le_dist X hkj.symm
            have htriZ := norm_sub_le (Z - X k) (Z - X j)
            rw [show (Z - X k) - (Z - X j) = X j - X k by ring, add_comm] at htriZ
            have htriS := norm_sub_le (S - X k) (S - X j)
            rw [show (S - X k) - (S - X j) = X j - X k by ring, add_comm] at htriS
            have h5r : 5 * r₀ ≤ ‖S - X k‖ + ‖Z - X k‖ := by linarith
            have h4 : ‖S - X k‖ + ‖Z - X k‖ ≤ 4 := by
              linarith [norm_sub_corner_le_two (sphere_subset_closedBall hS.1) (hX k),
                norm_sub_corner_le_two hZ.1 (hX k)]
            exact (rpow_le_max_of_mem_Icc (by positivity) ⟨h5r, h4⟩).trans (le_max_left _ _)
          refine hstep1.trans ?_
          dsimp only [K5]
          rw [← Finset.prod_erase_mul Finset.univ
            (fun k ↦ max (max ((5 * r₀) ^ (β k)) (4 ^ (β k))) 1) (Finset.mem_univ j)]
          exact le_mul_of_one_le_right
            (Finset.prod_nonneg fun k _ ↦ le_trans zero_le_one (le_max_right _ _))
            (le_max_right _ _)
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (‖S - X k‖ + ‖Z - X k‖) ^ (β k)) (Finset.mem_univ j), mul_comm K5]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
      have hloc := h_loc_low j Z ⟨⟨hZ.1, hj⟩, hZ.2⟩ S ⟨⟨hS.1, hS_near⟩, hS.2⟩ hSZ
      calc C * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
          ≤ (c / K5) * (K5 * (‖S - X j‖ + ‖Z - X j‖) ^ (β j)) :=
            mul_le_mul (min_le_left _ _) hprod_up hprod_nn (div_nonneg hc.le hK5_pos.le)
        _ = c * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) := by field_simp [hK5_pos.ne']
        _ ≤ ‖conformalQuot σ S Z‖ := hloc
    · push Not at hS_near
      have hSZ_ge : r₀ / 2 ≤ ‖S - Z‖ := by
        have htri : ‖S - X j‖ ≤ ‖S - Z‖ + ‖Z - X j‖ := by
          rw [show S - X j = (S - Z) + (Z - X j) by ring]; exact norm_add_le _ _
        linarith
      have hlow := lower_bound_of_dist_ge_half_r0 hX hδ_pos hK_half_pos rfl hδ_min hr₀_pos hS.1
        hZ.1 hSZ hSZ_ge fun k ↦ by
          rcases eq_or_ne k j with rfl | hkj
          · linarith [norm_nonneg (Z - X k)]
          · have hdist := mathcalR0_le_dist X hkj.symm
            have htriZ := norm_sub_le (Z - X k) (Z - X j)
            rw [show (Z - X k) - (Z - X j) = X j - X k by ring, add_comm] at htriZ
            linarith [norm_nonneg (S - X k)]
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        hprod_nn).trans hlow
  · push Not at hZ_near
    by_cases hS_near : ∃ j : Fin m, ‖S - X j‖ ≤ r₀ / 2
    · obtain ⟨j, hj⟩ := hS_near
      have hSZ_ge : r₀ / 2 ≤ ‖S - Z‖ := by
        have hZj := hZ_near j
        have htri : ‖Z - X j‖ ≤ ‖S - X j‖ + ‖S - Z‖ := by
          rw [show Z - X j = (S - X j) - (S - Z) by ring]; exact norm_sub_le _ _
        linarith
      have hlow := lower_bound_of_dist_ge_half_r0 hX hδ_pos hK_half_pos rfl hδ_min hr₀_pos hS.1
        hZ.1 hSZ hSZ_ge fun k ↦ by linarith [hZ_near k, norm_nonneg (S - X k)]
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        hprod_nn).trans hlow
    · push Not at hS_near
      have hprod_up := prod_add_le_const_of_forall_ge (β := β) hX (half_pos hr₀_pos) hS.1 hZ.1
        fun k ↦ by linarith [hZ_near k, norm_nonneg (S - X k)]
      have hm₀_bd := hm₀ S ⟨sphere_subset_closedBall hS.1, fun k ↦ (hS_near k).le⟩
        Z ⟨hZ.1, fun k ↦ by linarith [hZ_near k]⟩ hSZ
      have hC_le : C ≤ m₀ / K_half := (min_le_right _ _).trans (min_le_right _ _)
      calc C * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
          ≤ (m₀ / K_half) * K_half := mul_le_mul hC_le hprod_up hprod_nn (by positivity)
        _ = m₀ := by field_simp [hK_half_pos.ne']
        _ ≤ ‖conformalQuot σ S Z‖ := hm₀_bd

end CornerWeightedBounds

end Papers.arxiv_2504_17351
