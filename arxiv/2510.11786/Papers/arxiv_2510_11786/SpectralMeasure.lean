module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Spectral Measure, Functional Calculus, and Dynamical Transforms

This module establishes the spectral measure `μ_{H, ψ₀}` on `ℝ` for a bounded self-adjoint
Hamiltonian `H` and state `ψ₀` on a complex Hilbert space `E`, together with the Borel functional
calculus, moments, Schrödinger time evolution, survival amplitude, partition function (Laplace
transform), and Green's function (Stieltjes transform) from Section 2 of
Kiran Adhikari, *Krylov Polynomials and Quantum Query Complexity* (`arXiv:2510.11786`).

## Main definitions

* `Papers.arxiv_2510_11786.spectralMeasure`: the real spectral measure `μ_{H, ψ₀}` on `ℝ`,
  obtained as the pushforward of `TauCeti`'s `ContinuousLinearMap.diagMeasure` to `ℝ`.
* `Papers.arxiv_2510_11786.borelOp`: the bounded Borel functional calculus
  `BoundedBorelFunction ℝ →⋆ₐ[ℂ] (E →L[ℂ] E)` for a bounded self-adjoint operator `H`.
* `Papers.arxiv_2510_11786.moment`: the `k`-th moment `M_k = ⟪ψ₀, H^k ψ₀⟫`.
* `Papers.arxiv_2510_11786.timeEvolution`: the unitary Schrödinger evolution `e^{-iHt}`.
* `Papers.arxiv_2510_11786.survivalAmplitude`: `S(t) = ⟪ψ₀, e^{-iHt} ψ₀⟫`.
* `Papers.arxiv_2510_11786.partitionFunction`: `Z(β) = ⟪ψ₀, e^{-βH} ψ₀⟫`.
* `Papers.arxiv_2510_11786.greensFunction`: `G(z) = ⟪ψ₀, (z - H)⁻¹ ψ₀⟫`.

## Main results

* `Papers.arxiv_2510_11786.inner_borelOp_self`: `⟪ψ₀, f(H) ψ₀⟫ = ∫ λ, f λ ∂μ`
  (`main.tex:280`).
* `Papers.arxiv_2510_11786.norm_sq_borelOp_sub_aeval`:
  `‖(f(H) - p(H)) ψ₀‖² = ∫ λ, ‖f λ - p(λ)‖² ∂μ` (`main.tex:482-484`).
* `Papers.arxiv_2510_11786.eq_spectralMeasure_of_moments`: uniqueness of a compactly supported
  finite measure matching all moments `M_k`.
* `Papers.arxiv_2510_11786.hasDerivAt_timeEvolution_apply`: Schrödinger equation
  `i ∂_t |ψ(t)⟩ = H |ψ(t)⟩` (`main.tex:199`) and power-series expansion (`main.tex:203`).
* `Papers.arxiv_2510_11786.survivalAmplitude_eq_integral`,
  `Papers.arxiv_2510_11786.hasSum_survivalAmplitude`,
  `Papers.arxiv_2510_11786.iteratedDeriv_survivalAmplitude_zero`: Fourier transform, Taylor
  series, and exact `n`-th derivative `(-i)^n M_n` (and `i^n M_n` for `⟪ψ(t), ψ₀⟫`), paired with
  counterexamples `survivalAmplitude_deriv_ne_moment_counterexample` and
  `survivalAmplitude_conj_ne_counterexample` for `main.tex:263,271,290`.
* `Papers.arxiv_2510_11786.partitionFunction_eq_integral` (`main.tex:299`) and
  `Papers.arxiv_2510_11786.greensFunction_eq_integral` (`main.tex:304`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology TauCeti
open scoped InnerProductSpace ENNReal Polynomial

namespace Papers.arxiv_2510_11786

section SpectralMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every element of the complex spectrum of a bounded self-adjoint operator is real. -/
theorem spectrum_complex_eq_ofReal_re {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {z : ℂ} (hz : z ∈ spectrum ℂ H) : ((z.re : ℝ) : ℂ) = z := by
  have hmem := hH.spectrumRestricts.algebraMap_image
  have hz' : z ∈ (algebraMap ℝ ℂ) '' spectrum ℝ H := hmem.symm ▸ hz
  rcases hz' with ⟨r, -, rfl⟩
  simp

/-- The real part of any element of `spectrum ℂ H` lies in `spectrum ℝ H`. -/
theorem re_mem_spectrum_real {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {z : ℂ} (hz : z ∈ spectrum ℂ H) : z.re ∈ spectrum ℝ H := by
  have hmem := hH.spectrumRestricts.algebraMap_image
  have hz' : z ∈ (algebraMap ℝ ℂ) '' spectrum ℝ H := hmem.symm ▸ hz
  rcases hz' with ⟨r, hr, rfl⟩
  simpa using hr

omit [CompleteSpace E] in
/-- The real part map `spectrum ℂ H → ℝ` is measurable. -/
private theorem measurable_specRe (H : E →L[ℂ] E) :
    Measurable (fun z : spectrum ℂ H ↦ (z : ℂ).re) :=
  Complex.continuous_re.measurable.comp continuous_subtype_val.measurable

/-- The real spectral measure `μ_{H, ψ₀}` on `ℝ` associated with a bounded self-adjoint operator
`H` and state `ψ₀`, defined as the pushforward of `H.diagMeasure ψ₀` to `ℝ`. -/
def spectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) : Measure ℝ :=
  let _ : IsStarNormal H := hH.isStarNormal
  Measure.map (fun z : spectrum ℂ H ↦ (z : ℂ).re) (H.diagMeasure ψ₀)

/-- The real spectral measure `μ_{H, ψ₀}` is a finite measure. -/
instance isFiniteMeasure_spectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    IsFiniteMeasure (spectralMeasure H hH ψ₀) := by
  let _ : IsStarNormal H := hH.isStarNormal
  unfold spectralMeasure
  exact Measure.isFiniteMeasure_map (H.diagMeasure ψ₀) (fun z : spectrum ℂ H ↦ (z : ℂ).re)

/-- The total mass of `μ_{H, ψ₀}` is `‖ψ₀‖ₑ ^ 2`. -/
theorem spectralMeasure_univ (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    spectralMeasure H hH ψ₀ Set.univ = ‖ψ₀‖ₑ ^ 2 := by
  let _ : IsStarNormal H := hH.isStarNormal
  rw [spectralMeasure, Measure.map_apply (measurable_specRe H) MeasurableSet.univ]
  simp [ContinuousLinearMap.diagMeasure_univ]

/-- The real total mass of `μ_{H, ψ₀}` is `‖ψ₀‖ ^ 2`. -/
theorem spectralMeasure_real_univ (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    (spectralMeasure H hH ψ₀).real Set.univ = ‖ψ₀‖ ^ 2 := by
  rw [Measure.real, spectralMeasure_univ]
  simp [ENNReal.toReal_pow]

/-- For a unit state `‖ψ₀‖ = 1`, the spectral measure `μ_{H, ψ₀}` is a probability measure. -/
theorem isProbabilityMeasure_spectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) : IsProbabilityMeasure (spectralMeasure H hH ψ₀) := by
  refine ⟨?_⟩
  rw [spectralMeasure_univ, ← ofReal_norm, hψ]
  simp

/-- The spectral measure `μ_{H, ψ₀}` vanishes outside `spectrum ℝ H`. -/
theorem spectralMeasure_compl_spectrum (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    spectralMeasure H hH ψ₀ (spectrum ℝ H)ᶜ = 0 := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hcl : IsClosed (spectrum ℝ H) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H).isClosed
  rw [spectralMeasure, Measure.map_apply (measurable_specRe H) hcl.measurableSet.compl]
  have hempty : (fun z : spectrum ℂ H ↦ (z : ℂ).re) ⁻¹' (spectrum ℝ H)ᶜ = ∅ := by
    ext z
    simp [re_mem_spectrum_real hH z.property]
  rw [hempty, measure_empty]

/-- The topological support of `μ_{H, ψ₀}` is contained in `spectrum ℝ H`. -/
theorem support_spectralMeasure_subset (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    (spectralMeasure H hH ψ₀).support ⊆ spectrum ℝ H := by
  have hcl : IsClosed (spectrum ℝ H) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H).isClosed
  intro x hx
  by_contra hx'
  have hopen : IsOpen (spectrum ℝ H)ᶜ := hcl.isOpen_compl
  have hpos : 0 < spectralMeasure H hH ψ₀ (spectrum ℝ H)ᶜ :=
    (Measure.mem_support_iff_forall x).mp hx (spectrum ℝ H)ᶜ (hopen.mem_nhds hx')
  rw [spectralMeasure_compl_spectrum H hH ψ₀] at hpos
  exact lt_irrefl 0 hpos

/-- Almost every point with respect to `μ_{H, ψ₀}` lies in `spectrum ℝ H`. -/
theorem ae_mem_spectrum_spectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) :
    ∀ᵐ x ∂(spectralMeasure H hH ψ₀), x ∈ spectrum ℝ H :=
  ae_iff.mpr (spectralMeasure_compl_spectrum H hH ψ₀)

/-- The bounded Borel functional calculus `f ↦ f(H)` for bounded Borel functions on `ℝ`,
obtained by pulling back along the real part map on `spectrum ℂ H`. -/
def borelOp (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    BoundedBorelFunction ℝ →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  let _ : IsStarNormal H := hH.isStarNormal
  H.borelCalculus.comp
    (BoundedBorelFunction.compStarAlgHom' (fun z : spectrum ℂ H ↦ (z : ℂ).re) (measurable_specRe H))

/-- Spectral measure integration formula (`main.tex:280`):
`⟪ψ₀, f(H) ψ₀⟫ = ∫ λ, f λ ∂μ_{H, ψ₀}` for every bounded Borel function `f : ℝ → ℂ`. -/
theorem inner_borelOp_self (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (f : BoundedBorelFunction ℝ) (ψ₀ : E) :
    ⟪ψ₀, borelOp H hH f ψ₀⟫_ℂ = ∫ x, f x ∂(spectralMeasure H hH ψ₀) := by
  let _ : IsStarNormal H := hH.isStarNormal
  rw [spectralMeasure, integral_map (measurable_specRe H).aemeasurable
    f.measurable.aestronglyMeasurable]
  simpa [borelOp] using H.inner_borelCalculus_self
    (BoundedBorelFunction.compStarAlgHom' (fun z : spectrum ℂ H ↦ (z : ℂ).re)
      (measurable_specRe H) f) ψ₀

/-- Vector norm identity for the bounded Borel functional calculus:
`‖f(H) ψ₀‖² = ∫ λ, ‖f λ‖² ∂μ_{H, ψ₀}`. -/
theorem norm_sq_borelOp_apply (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (f : BoundedBorelFunction ℝ) (ψ₀ : E) :
    ‖borelOp H hH f ψ₀‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(spectralMeasure H hH ψ₀) := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x‖ ^ 2)
      (Measure.map (fun z : spectrum ℂ H ↦ (z : ℂ).re) (H.diagMeasure ψ₀)) :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp f.measurable |>.aestronglyMeasurable
  rw [spectralMeasure, integral_map (measurable_specRe H).aemeasurable hmeas]
  simpa [borelOp] using H.norm_sq_borelCalculus_apply
    (BoundedBorelFunction.compStarAlgHom' (fun z : spectrum ℂ H ↦ (z : ℂ).re)
      (measurable_specRe H) f) ψ₀

/-- Any operator commuting with `H` commutes with every bounded Borel operator `borelOp H hH f`. -/
theorem commute_borelOp_of_commute {H P : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hcomm : Commute P H) (f : BoundedBorelFunction ℝ) :
    Commute P (borelOp H hH f) := by
  let _ : IsStarNormal H := hH.isStarNormal
  unfold borelOp
  exact (H.forall_commute_borelCalculus_iff P).mpr hcomm _

/-- Restricting a continuous function `g : ℝ → ℂ` on `spectrum ℝ H` and extending by zero gives
a bounded Borel symbol on `ℝ`. -/
def specCutSymbol (H : E →L[ℂ] E) (_hH : IsSelfAdjoint H) (g : ℝ → ℂ)
    (hg : ContinuousOn g (spectrum ℝ H)) : BoundedBorelFunction ℝ := by
  classical
  have hcomp : IsCompact (spectrum ℝ H) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H
  have hmeas : Measurable ((spectrum ℝ H).indicator g) := by
    have hpw : (spectrum ℝ H).indicator g = (spectrum ℝ H).piecewise g 0 := by
      ext x; by_cases hx : x ∈ spectrum ℝ H <;> simp [hx]
    rw [hpw]
    exact hg.measurable_piecewise continuousOn_const hcomp.isClosed.measurableSet
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖(spectrum ℝ H).indicator g x‖ ≤ M := by
    by_cases hne : (spectrum ℝ H).Nonempty
    · obtain ⟨x₀, -, hx₀⟩ := hcomp.exists_isMaxOn hne (continuous_norm.comp_continuousOn hg)
      refine ⟨‖g x₀‖, norm_nonneg _, fun x ↦ ?_⟩
      by_cases hx : x ∈ spectrum ℝ H
      · simpa [Set.indicator_of_mem hx] using hx₀ hx
      · simp [Set.indicator_of_notMem hx, norm_nonneg]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have hx : x ∉ spectrum ℝ H := fun h ↦ hne ⟨x, h⟩
      simp [Set.indicator_of_notMem hx]
  exact BoundedBorelFunction.ofFunction ((spectrum ℝ H).indicator g) hmeas hbdd

/-- Evaluation of `specCutSymbol` on `spectrum ℝ H`. -/
@[simp]
theorem specCutSymbol_apply_of_mem (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (g : ℝ → ℂ)
    (hg : ContinuousOn g (spectrum ℝ H)) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    specCutSymbol H hH g hg x = g x := by
  simp [specCutSymbol, Set.indicator_of_mem hx]

/-- `borelOp` applied to `specCutSymbol` agrees with `cfc` of `z ↦ g z.re`. -/
theorem borelOp_specCutSymbol_eq_cfc (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (g : ℝ → ℂ) (hg : ContinuousOn g (spectrum ℝ H)) :
    borelOp H hH (specCutSymbol H hH g hg) = cfc (fun z : ℂ ↦ g z.re) H := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hcont : ContinuousOn (fun z : ℂ ↦ g z.re) (spectrum ℂ H) :=
    hg.comp Complex.continuous_re.continuousOn fun z hz ↦ re_mem_spectrum_real hH hz
  rw [← H.borelCalculus_ofContinuousMap_domRestrict (fun z : ℂ ↦ g z.re) hcont]
  change H.borelCalculus _ = H.borelCalculus _
  congr 1
  ext z
  simp [specCutSymbol_apply_of_mem _ _ _ _ (re_mem_spectrum_real hH z.property)]

/-- `borelOp` applied to a real-variable polynomial agrees with `Polynomial.aeval H p`. -/
theorem borelOp_specCutSymbol_poly (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (p : ℂ[X]) :
    borelOp H hH (specCutSymbol H hH (fun x : ℝ ↦ p.eval (x : ℂ))
      (p.continuous.comp Complex.continuous_ofReal).continuousOn) = Polynomial.aeval H p := by
  let _ : IsStarNormal H := hH.isStarNormal
  rw [borelOp_specCutSymbol_eq_cfc]
  rw [cfc_congr (show Set.EqOn (fun z : ℂ ↦ p.eval (z.re : ℂ)) (fun z : ℂ ↦ p.eval z)
    (spectrum ℂ H) from fun z hz ↦ by dsimp only; rw [spectrum_complex_eq_ofReal_re hH hz])]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontp : ContinuousOn (fun z : ℂ ↦ p.eval z) (spectrum ℂ H) := p.continuous.continuousOn
    have hcontq : ContinuousOn (fun z : ℂ ↦ q.eval z) (spectrum ℂ H) := q.continuous.continuousOn
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (R := ℂ) (a := H) (fun z ↦ p.eval z) (fun z ↦ q.eval z) hcontp hcontq, hp, hq]
  | monomial n c =>
    have hcontc : ContinuousOn (fun _ : ℂ ↦ c) (spectrum ℂ H) := continuousOn_const
    have hcontp : ContinuousOn (fun z : ℂ ↦ z ^ n) (spectrum ℂ H) :=
      (continuous_pow n).continuousOn
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    rw [cfc_mul (R := ℂ) (fun _ ↦ c) (fun z ↦ z ^ n) H hcontc hcontp,
      cfc_const (R := ℂ) c H, cfc_pow_id (R := ℂ) H n]

/-- Spectral integral identity for continuous functions `g : ℝ → ℂ` on `spectrum ℝ H`. -/
theorem inner_cfc_eq_integral_spectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (g : ℝ → ℂ) (hg : ContinuousOn g (spectrum ℝ H)) (ψ₀ : E) :
    ⟪ψ₀, cfc (fun z : ℂ ↦ g z.re) H ψ₀⟫_ℂ = ∫ x, g x ∂(spectralMeasure H hH ψ₀) := by
  rw [← borelOp_specCutSymbol_eq_cfc H hH g hg, inner_borelOp_self]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_spectrum_spectralMeasure H hH ψ₀] with x hx
  simp [specCutSymbol_apply_of_mem H hH g hg hx]

/-- State-error isometry (`main.tex:482-484`):
`‖(f(H) - p(H)) ψ₀‖² = ∫ λ, ‖f λ - p(λ)‖² ∂μ_{H, ψ₀}` for any bounded Borel function `f`
and complex polynomial `p`. -/
theorem norm_sq_borelOp_sub_aeval (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (f : BoundedBorelFunction ℝ) (p : ℂ[X]) (ψ₀ : E) :
    ‖(borelOp H hH f - Polynomial.aeval H p) ψ₀‖ ^ 2 =
      ∫ x, ‖f x - p.eval (x : ℂ)‖ ^ 2 ∂(spectralMeasure H hH ψ₀) := by
  have hp := borelOp_specCutSymbol_poly H hH p
  set gp := specCutSymbol H hH (fun x : ℝ ↦ p.eval (x : ℂ))
    (p.continuous.comp Complex.continuous_ofReal).continuousOn
  have hsub : borelOp H hH f - Polynomial.aeval H p = borelOp H hH (f - gp) := by
    rw [map_sub, hp]
  rw [hsub, norm_sq_borelOp_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_spectrum_spectralMeasure H hH ψ₀] with x hx
  simp [gp, specCutSymbol_apply_of_mem _ _ _ _ hx]

/-- Polynomial norm isometry: `‖p(H) ψ₀‖² = ∫ λ, ‖p(λ)‖² ∂μ_{H, ψ₀}`. -/
theorem norm_sq_aeval_apply (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (p : ℂ[X]) (ψ₀ : E) :
    ‖Polynomial.aeval H p ψ₀‖ ^ 2 =
      ∫ x, ‖p.eval (x : ℂ)‖ ^ 2 ∂(spectralMeasure H hH ψ₀) := by
  have h := norm_sq_borelOp_sub_aeval H hH 0 (-p) ψ₀
  simpa using h

/-- Polynomial inner-product isometry: `⟪p(H) ψ₀, q(H) ψ₀⟫ = ∫ λ, conj(p(λ)) * q(λ) ∂μ`. -/
theorem inner_aeval_apply (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (p q : ℂ[X]) (ψ₀ : E) :
    ⟪Polynomial.aeval H p ψ₀, Polynomial.aeval H q ψ₀⟫_ℂ =
      ∫ x, star (p.eval (x : ℂ)) * q.eval (x : ℂ) ∂(spectralMeasure H hH ψ₀) := by
  have hp := borelOp_specCutSymbol_poly H hH p
  have hq := borelOp_specCutSymbol_poly H hH q
  set gp := specCutSymbol H hH (fun x : ℝ ↦ p.eval (x : ℂ))
    (p.continuous.comp Complex.continuous_ofReal).continuousOn
  set gq := specCutSymbol H hH (fun x : ℝ ↦ q.eval (x : ℂ))
    (q.continuous.comp Complex.continuous_ofReal).continuousOn
  have hadj : (borelOp H hH gp).adjoint = borelOp H hH (star gp) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, map_star]
  calc ⟪Polynomial.aeval H p ψ₀, Polynomial.aeval H q ψ₀⟫_ℂ
      = ⟪borelOp H hH gp ψ₀, borelOp H hH gq ψ₀⟫_ℂ := by rw [hp, hq]
    _ = ⟪ψ₀, (borelOp H hH gp).adjoint (borelOp H hH gq ψ₀)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ψ₀, borelOp H hH (star gp * gq) ψ₀⟫_ℂ := by
        rw [hadj, map_mul]; rfl
    _ = ∫ x, (star gp * gq) x ∂(spectralMeasure H hH ψ₀) := inner_borelOp_self H hH _ ψ₀
    _ = ∫ x, star (p.eval (x : ℂ)) * q.eval (x : ℂ) ∂(spectralMeasure H hH ψ₀) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_spectrum_spectralMeasure H hH ψ₀] with x hx
        simp [gp, gq, specCutSymbol_apply_of_mem _ _ _ _ hx]

/-- Inner product between a polynomial vector `p(H) ψ₀` and a Borel functional vector `f(H) ψ₀`:
`⟪p(H) ψ₀, f(H) ψ₀⟫ = ∫ λ, conj(p(λ)) * f(λ) ∂μ`. -/
theorem inner_aeval_borelOp_apply (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (p : ℂ[X]) (f : BoundedBorelFunction ℝ) (ψ₀ : E) :
    ⟪Polynomial.aeval H p ψ₀, borelOp H hH f ψ₀⟫_ℂ =
      ∫ x, star (p.eval (x : ℂ)) * f x ∂(spectralMeasure H hH ψ₀) := by
  have hp := borelOp_specCutSymbol_poly H hH p
  set gp := specCutSymbol H hH (fun x : ℝ ↦ p.eval (x : ℂ))
    (p.continuous.comp Complex.continuous_ofReal).continuousOn
  have hadj : (borelOp H hH gp).adjoint = borelOp H hH (star gp) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, map_star]
  calc ⟪Polynomial.aeval H p ψ₀, borelOp H hH f ψ₀⟫_ℂ
      = ⟪borelOp H hH gp ψ₀, borelOp H hH f ψ₀⟫_ℂ := by rw [hp]
    _ = ⟪ψ₀, (borelOp H hH gp).adjoint (borelOp H hH f ψ₀)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ψ₀, borelOp H hH (star gp * f) ψ₀⟫_ℂ := by
        rw [hadj, map_mul]; rfl
    _ = ∫ x, (star gp * f) x ∂(spectralMeasure H hH ψ₀) := inner_borelOp_self H hH _ ψ₀
    _ = ∫ x, star (p.eval (x : ℂ)) * f x ∂(spectralMeasure H hH ψ₀) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_spectrum_spectralMeasure H hH ψ₀] with x hx
        simp [gp, specCutSymbol_apply_of_mem _ _ _ _ hx]

/-- The `k`-th moment `M_k = ⟪ψ₀, H^k ψ₀⟫` (`main.tex:259`). -/
def moment (H : E →L[ℂ] E) (ψ₀ : E) (k : ℕ) : ℂ :=
  ⟪ψ₀, (H ^ k) ψ₀⟫_ℂ

omit [CompleteSpace E] in
/-- Evaluation lemma for `moment`. -/
theorem moment_eq_inner (H : E →L[ℂ] E) (ψ₀ : E) (k : ℕ) :
    moment H ψ₀ k = ⟪ψ₀, (H ^ k) ψ₀⟫_ℂ := by
  unfold moment; rfl

/-- Moment representation (`main.tex:284`): `M_k = ∫ λ^k ∂μ_{H, ψ₀}`. -/
theorem moment_eq_integral (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) (k : ℕ) :
    moment H ψ₀ k = ∫ x, (x : ℂ) ^ k ∂(spectralMeasure H hH ψ₀) := by
  have h := inner_aeval_apply H hH 1 (Polynomial.X ^ k) ψ₀
  simpa [moment] using h

/-- Uniqueness of the spectral measure on `spectrum ℝ H` from its moments (`main.tex:277,324`):
any finite measure `ν` on `ℝ` vanishing outside `spectrum ℝ H` with the same moments as
`μ_{H, ψ₀}` must equal `μ_{H, ψ₀}`. -/
theorem eq_spectralMeasure_of_moments (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν_supp : ν (spectrum ℝ H)ᶜ = 0)
    (hν_mom : ∀ k : ℕ, ∫ x, (x : ℂ) ^ k ∂ν = moment H ψ₀ k) :
    ν = spectralMeasure H hH ψ₀ := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hcomp : IsCompact (spectrum ℝ H) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H
  have hcl : IsClosed (spectrum ℝ H) := hcomp.isClosed
  let emb : spectrum ℝ H → spectrum ℂ H := fun r ↦
    ⟨(r : ℂ), hH.spectrumRestricts.algebraMap_image ▸ ⟨r.1, r.2, rfl⟩⟩
  have hemb_cont : Continuous emb :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
  let νS : Measure (spectrum ℝ H) := Measure.comap Subtype.val ν
  have hmap_val : Measure.map Subtype.val νS = ν := by
    rw [(MeasurableEmbedding.subtype_coe hcl.measurableSet).map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_supp)
  have _ : IsFiniteMeasure νS := by
    refine ⟨?_⟩
    have hlt : ν (spectrum ℝ H) < ⊤ := measure_lt_top ν _
    have hcomap : νS Set.univ = ν (spectrum ℝ H) := by
      simpa [νS] using
        (MeasurableEmbedding.subtype_coe hcl.measurableSet).comap_apply ν Set.univ
    rw [hcomap]
    exact hlt
  let νC : Measure (spectrum ℂ H) := Measure.map emb νS
  have _ : IsFiniteMeasure νC := Measure.isFiniteMeasure_map νS emb
  have hre_emb : (fun z : spectrum ℂ H ↦ (z : ℂ).re) ∘ emb = Subtype.val := by
    ext r; simp [emb]
  have hmap_re : Measure.map (fun z : spectrum ℂ H ↦ (z : ℂ).re) νC = ν := by
    rw [Measure.map_map (measurable_specRe H) hemb_cont.measurable, hre_emb, hmap_val]
  have hνC_eq : νC = H.diagMeasure ψ₀ := by
    rw [H.eq_diagMeasure_iff ψ₀ νC]
    have _ : CompactSpace (spectrum ℂ H) :=
      isCompact_iff_compactSpace.mp
        (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (p := IsStarNormal) H)
    have hpoly : ∀ p : ℂ[X],
        ∫ z : spectrum ℂ H, p.eval (z : ℂ) ∂νC =
          ⟪ψ₀, cfcHom (a := H) hH.isStarNormal
            ⟨fun z : spectrum ℂ H ↦ p.eval (z : ℂ),
              p.continuous.comp continuous_subtype_val⟩ ψ₀⟫_ℂ := by
      intro p
      have hlhs : ∫ z : spectrum ℂ H, p.eval (z : ℂ) ∂νC =
          ∫ x : ℝ, p.eval (x : ℂ) ∂ν := by
        symm
        rw [← hmap_re]
        have hcontp : Continuous (fun y : ℝ ↦ p.eval (y : ℂ)) :=
          p.continuous.comp Complex.continuous_ofReal
        rw [integral_map (measurable_specRe H).aemeasurable hcontp.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [spectrum_complex_eq_ofReal_re hH z.property]
      have hrhs : cfcHom (a := H) hH.isStarNormal
            ⟨fun z : spectrum ℂ H ↦ p.eval (z : ℂ),
              p.continuous.comp continuous_subtype_val⟩ = Polynomial.aeval H p := by
        rw [← H.borelCalculus_ofContinuousMap, ← borelOp_specCutSymbol_poly H hH p]
        change H.borelCalculus _ = H.borelCalculus _
        congr 1
        ext z
        simp [specCutSymbol_apply_of_mem _ _ _ _ (re_mem_spectrum_real hH z.property),
          spectrum_complex_eq_ofReal_re hH z.property]
      rw [hlhs, hrhs]
      clear hlhs hrhs
      have hint_poly : ∀ r : ℂ[X], Integrable (fun x : ℝ ↦ r.eval (x : ℂ)) ν := by
        intro r
        set g := specCutSymbol H hH (fun x : ℝ ↦ r.eval (x : ℂ))
          (r.continuous.comp Complex.continuous_ofReal).continuousOn
        obtain ⟨M, -, hM⟩ := g.exists_bound
        refine Integrable.of_bound
          (r.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable M ?_
        filter_upwards [ae_iff.mpr hν_supp] with x hx
        simpa [g, specCutSymbol_apply_of_mem _ _ _ _ hx] using hM x
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [Polynomial.eval_add, map_add, FunLike.coe_add, Pi.add_apply,
          inner_add_right]
        rw [integral_add (hint_poly p) (hint_poly q), hp, hq]
      | monomial n c =>
        simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          FunLike.coe_smul, Pi.smul_apply, inner_smul_right, integral_const_mul]
        rw [hν_mom n]
        rfl
    intro f
    have hclosed : IsClosed {g : C(spectrum ℂ H, ℂ) |
        ∫ z, g z ∂νC = ⟪ψ₀, cfcHom (a := H) hH.isStarNormal g ψ₀⟫_ℂ} := by
      have hcontL : Continuous (fun g : C(spectrum ℂ H, ℂ) ↦ ∫ z, g z ∂νC) := by
        rw [Metric.continuous_iff]
        intro g ε hε
        set M : ℝ := νC.real Set.univ + 1
        have hM : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
        refine ⟨ε / M, div_pos hε hM, fun g' hg' ↦ ?_⟩
        rw [dist_eq_norm] at hg' ⊢
        rw [← integral_sub
          (g'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        calc ‖∫ z, (g' z - g z) ∂νC‖
            ≤ ∫ z, ‖g' z - g z‖ ∂νC := norm_integral_le_integral_norm _
          _ ≤ ∫ _z, ‖g' - g‖ ∂νC := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun z ↦ ?_)
              simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (g' - g) z
          _ = νC.real Set.univ * ‖g' - g‖ := by simp [Measure.real, smul_eq_mul]
          _ ≤ M * ‖g' - g‖ := by gcongr; linarith
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hg' hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
      have hcontR : Continuous (fun g : C(spectrum ℂ H, ℂ) ↦
          ⟪ψ₀, cfcHom (a := H) hH.isStarNormal g ψ₀⟫_ℂ) := by
        have h1 : Continuous (cfcHom (R := ℂ) (a := H) hH.isStarNormal) :=
          cfcHom_continuous (R := ℂ) hH.isStarNormal
        have h2 : Continuous (fun T : E →L[ℂ] E ↦ T ψ₀) :=
          (ContinuousLinearMap.apply ℂ E ψ₀).continuous
        exact Continuous.inner continuous_const (h2.comp h1)
      exact isClosed_eq hcontL hcontR
    let polySub : StarSubalgebra ℂ C(spectrum ℂ H, ℂ) :=
      { carrier := {g | ∃ p : ℂ[X], ∀ z : spectrum ℂ H, g z = p.eval (z : ℂ)}
        mul_mem' := by
          rintro _ _ ⟨p, hp⟩ ⟨q, hq⟩
          exact ⟨p * q, fun z ↦ by simp [hp z, hq z]⟩
        one_mem' := ⟨1, fun _ ↦ by simp⟩
        add_mem' := by
          rintro _ _ ⟨p, hp⟩ ⟨q, hq⟩
          exact ⟨p + q, fun z ↦ by simp [hp z, hq z]⟩
        zero_mem' := ⟨0, fun _ ↦ by simp⟩
        algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, fun _ ↦ by simp⟩
        star_mem' := by
          rintro _ ⟨p, hp⟩
          refine ⟨p.map (starRingEnd ℂ), fun z ↦ ?_⟩
          have hz : (starRingEnd ℂ) (z : ℂ) = (z : ℂ) := by
            rw [← spectrum_complex_eq_ofReal_re hH z.property]
            simp
          rw [ContinuousMap.star_apply, hp z, Complex.star_def,
            ← Polynomial.eval_map_apply (starRingEnd ℂ) (p := p) (x := (z : ℂ)), hz] }
    have hsep : polySub.SeparatesPoints := by
      intro z₁ z₂ hne
      refine ⟨fun z : spectrum ℂ H ↦ (z : ℂ),
        ⟨⟨fun z : spectrum ℂ H ↦ (z : ℂ), continuous_subtype_val⟩,
          ⟨Polynomial.X, fun _ ↦ by simp⟩, rfl⟩, ?_⟩
      exact Subtype.coe_ne_coe.mpr hne
    have hdense : polySub.topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints polySub hsep
    have hf_mem : f ∈ closure (polySub : Set C(spectrum ℂ H, ℂ)) := by
      have : f ∈ (polySub.topologicalClosure : Set C(spectrum ℂ H, ℂ)) := by
        rw [hdense]; trivial
      exact this
    have hsub : (polySub : Set C(spectrum ℂ H, ℂ)) ⊆
        {g | ∫ z, g z ∂νC = ⟪ψ₀, cfcHom (a := H) hH.isStarNormal g ψ₀⟫_ℂ} := by
      rintro g ⟨p, hp⟩
      have hg : g = ⟨fun z : spectrum ℂ H ↦ p.eval (z : ℂ),
          p.continuous.comp continuous_subtype_val⟩ := by
        ext z; exact hp z
      rw [hg]
      exact hpoly p
    exact hclosed.closure_subset_iff.mpr hsub hf_mem
  rw [← hmap_re, hνC_eq, spectralMeasure]

end SpectralMeasure

section DynamicalTransforms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Unitary Schrödinger time-evolution operator `e^{-iHt}` (`main.tex:201`). -/
def timeEvolution (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- At `t = 0`, time evolution is the identity. -/
@[simp]
theorem timeEvolution_zero (H : E →L[ℂ] E) : timeEvolution H 0 = 1 := by
  simp [timeEvolution]

/-- Group law `e^{-iH(t+s)} = e^{-iHt} e^{-iHs}`. -/
theorem timeEvolution_add (H : E →L[ℂ] E) (t s : ℝ) :
    timeEvolution H (t + s) = timeEvolution H t * timeEvolution H s := by
  unfold timeEvolution
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • H) ((-Complex.I * (s : ℂ)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  have hrad : (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
    (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _)]
  congr 1
  push_cast
  rw [mul_add, add_smul]

/-- Adjoint of `e^{-iHt}` for self-adjoint `H` is `e^{iHt} = e^{-iH(-t)}`. -/
theorem adjoint_timeEvolution {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    (timeEvolution H t).adjoint = timeEvolution H (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, timeEvolution, NormedSpace.star_exp, star_smul,
    hH.star_eq]
  simp [timeEvolution]

/-- `e^{-iHt}` is unitary for self-adjoint `H`. -/
theorem timeEvolution_mul_adjoint {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    timeEvolution H t * (timeEvolution H t).adjoint = 1 := by
  rw [adjoint_timeEvolution hH t, ← timeEvolution_add, add_neg_cancel, timeEvolution_zero]

/-- `e^{iHt} e^{-iHt} = 1` for self-adjoint `H`. -/
theorem adjoint_timeEvolution_mul {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    (timeEvolution H t).adjoint * timeEvolution H t = 1 := by
  rw [adjoint_timeEvolution hH t, ← timeEvolution_add, neg_add_cancel, timeEvolution_zero]

/-- `e^{-iHt}` preserves norms for self-adjoint `H`. -/
theorem norm_timeEvolution_apply {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) (ψ : E) :
    ‖timeEvolution H t ψ‖ = ‖ψ‖ := by
  have hinner : ⟪timeEvolution H t ψ, timeEvolution H t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hmul : (timeEvolution H t).adjoint (timeEvolution H t ψ) = ψ := by
      change ((timeEvolution H t).adjoint * timeEvolution H t) ψ = ψ
      rw [adjoint_timeEvolution_mul hH t]
      rfl
    rw [hmul]
  have hsq : ‖timeEvolution H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hC : ((‖timeEvolution H t ψ‖ : ℂ) ^ 2) = ((‖ψ‖ : ℂ) ^ 2) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    have hC' : ((‖timeEvolution H t ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using hC
    exact Complex.ofReal_injective hC'
  nlinarith [norm_nonneg (timeEvolution H t ψ), norm_nonneg ψ]

/-- Power-series expansion of `timeEvolution H t ψ₀` (`main.tex:203`):
`e^{-iHt} ψ₀ = ∑_{n=0}^∞ ((-it)^n / n!) H^n ψ₀`. -/
theorem hasSum_timeEvolution_apply (H : E →L[ℂ] E) (t : ℝ) (ψ₀ : E) :
    HasSum (fun n : ℕ ↦ (((-Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) • (H ^ n) ψ₀))
      (timeEvolution H t ψ₀) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((-Complex.I * (t : ℂ)) • H)
  have heval : HasSum (fun n : ℕ ↦
      (NormedSpace.expSeries ℂ (E →L[ℂ] E) n (fun _ ↦ (-Complex.I * (t : ℂ)) • H)) ψ₀)
      (timeEvolution H t ψ₀) :=
    h.map (ContinuousLinearMap.apply ℂ E ψ₀) (ContinuousLinearMap.apply ℂ E ψ₀).continuous
  refine heval.congr_fun fun n ↦ ?_
  rw [NormedSpace.expSeries_apply_eq, smul_pow, ← smul_assoc]
  simp only [FunLike.coe_smul, Pi.smul_apply, div_eq_inv_mul, smul_eq_mul]

/-- Derivative of `t ↦ NormedSpace.exp ((c * t) • H)` along `t : ℝ`. -/
private theorem hasDerivAt_exp_mul_smul (H : E →L[ℂ] E) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • H))
      ((c • H) * NormedSpace.exp ((c * (t : ℂ)) • H)) t := by
  have hsmul : ∀ s : ℝ, (c * (s : ℂ)) • H = s • (c • H) := fun s ↦ by
    rw [mul_comm, ← smul_smul, Complex.coe_smul]
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • H)) =
      fun s : ℝ ↦ NormedSpace.exp (s • (c • H)) := by
    ext s
    rw [hsmul s]
  rw [heq, hsmul t]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • H) t

/-- Derivative of `t ↦ e^{-iHt}` as an operator: `d/dt (e^{-iHt}) = (-i) H e^{-iHt}`. -/
theorem hasDerivAt_timeEvolution (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (timeEvolution H) (((-Complex.I) • H) * timeEvolution H t) t :=
  hasDerivAt_exp_mul_smul H (-Complex.I) t

/-- Schrödinger equation (`main.tex:199`):
`i ∂_t |ψ(t)⟩ = H |ψ(t)⟩` for `|ψ(t)⟩ = e^{-iHt} |ψ₀⟩`. -/
theorem hasDerivAt_timeEvolution_apply (H : E →L[ℂ] E) (t : ℝ) (ψ₀ : E) :
    HasDerivAt (fun s : ℝ ↦ timeEvolution H s ψ₀)
      ((-Complex.I) • H (timeEvolution H t ψ₀)) t := by
  have h := ((ContinuousLinearMap.apply ℂ E ψ₀).hasFDerivAt (x :=
    timeEvolution H t)).restrictScalars ℝ
  have hc := h.comp_hasDerivAt t (hasDerivAt_timeEvolution H t)
  simpa [Function.comp_def, ContinuousLinearMap.mul_apply', FunLike.coe_smul,
    Pi.smul_apply] using hc

/-- Operator exponential equals the continuous functional calculus of `z ↦ exp (c * z)`. -/
theorem exp_smul_eq_cfc (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (c : ℂ) :
    NormedSpace.exp (c • H) = cfc (fun z : ℂ ↦ Complex.exp (c * z)) H := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * c ^ n) • H ^ n)
      (NormedSpace.exp (c • H)) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c • H)
    refine h.congr_fun fun n ↦ ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, ← smul_assoc, smul_eq_mul]
  have hcomp : IsCompact (spectrum ℂ H) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (p := IsStarNormal) H
  have _ : CompactSpace (spectrum ℂ H) := isCompact_iff_compactSpace.mp hcomp
  let fExp : C(spectrum ℂ H, ℂ) :=
    ⟨fun z ↦ Complex.exp (c * (z : ℂ)),
      (Complex.continuous_exp.comp (continuous_const.mul continuous_subtype_val))⟩
  let term : ℕ → C(spectrum ℂ H, ℂ) := fun n ↦
    ⟨fun z ↦ ((n.factorial : ℂ)⁻¹ * c ^ n) * (z : ℂ) ^ n,
      continuous_const.mul ((continuous_pow n).comp continuous_subtype_val)⟩
  have hcfc_term : ∀ n : ℕ, cfcHom (a := H) hH.isStarNormal (term n) =
      ((n.factorial : ℂ)⁻¹ * c ^ n) • H ^ n := by
    intro n
    have hpow : term n = ((n.factorial : ℂ)⁻¹ * c ^ n) •
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ H)) ^ n := by
      ext z; simp [term]
    rw [hpow, map_smul, map_pow, cfcHom_id]
  have hM : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : spectrum ℂ H, ‖(z : ℂ)‖ ≤ R := by
    by_cases hne : (spectrum ℂ H).Nonempty
    · obtain ⟨z₀, -, hz₀⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z₀‖, norm_nonneg _, fun z ↦ hz₀ z.property⟩
    · exact ⟨0, le_rfl, fun z ↦ False.elim (hne ⟨z.1, z.2⟩)⟩
  obtain ⟨R, hR, hRle⟩ := hM
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖term n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial (‖c‖ * R))
    have hnonneg : 0 ≤ (‖c‖ * R) ^ n / (n.factorial : ℝ) := by positivity
    rw [ContinuousMap.norm_le _ hnonneg]
    intro z
    simp only [term, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * ‖c‖ ^ n * ‖(z : ℂ)‖ ^ n
        ≤ (n.factorial : ℝ)⁻¹ * ‖c‖ ^ n * R ^ n := by gcongr; exact hRle z
      _ = (‖c‖ * R) ^ n / (n.factorial : ℝ) := by rw [mul_pow, div_eq_inv_mul]; ring
  have hhasSum_C : HasSum term fExp := by
    have hsumm : Summable term := hsumm_norm.of_norm
    have heq : ∑' n, term n = fExp := by
      ext z
      have hev := hsumm.hasSum.map (ContinuousMap.evalCLM ℂ z)
        (ContinuousMap.evalCLM ℂ z).continuous
      have hexp_z : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * c ^ n) * (z : ℂ) ^ n)
          (Complex.exp (c * (z : ℂ))) := by
        have h := Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c * (z : ℂ))
        refine h.congr_fun fun n ↦ ?_
        rw [NormedSpace.expSeries_apply_eq, mul_pow, smul_eq_mul]
        ring
      exact hev.unique hexp_z
    exact heq ▸ hsumm.hasSum
  have hhasSum_op := hhasSum_C.map (cfcHom (a := H) hH.isStarNormal)
    (cfcHom_continuous hH.isStarNormal)
  have hhasSum_op' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * c ^ n) • H ^ n)
      (cfcHom (a := H) hH.isStarNormal fExp) :=
    hhasSum_op.congr_fun fun n ↦ (hcfc_term n).symm
  have heq_op : NormedSpace.exp (c • H) = cfcHom (a := H) hH.isStarNormal fExp :=
    hsum.unique hhasSum_op'
  rw [heq_op, cfc_apply (fun z : ℂ ↦ Complex.exp (c * z)) H]
  congr 1

/-- `timeEvolution H t` equals the continuous functional calculus of `z ↦ exp (-i t z)`. -/
theorem timeEvolution_eq_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    timeEvolution H t = cfc (fun z : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * z)) H :=
  exp_smul_eq_cfc H hH (-Complex.I * (t : ℂ))

/-- Survival amplitude `S(t) = ⟪ψ₀, e^{-iHt} ψ₀⟫` (`main.tex:290`). -/
def survivalAmplitude (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) : ℂ :=
  ⟪ψ₀, timeEvolution H t ψ₀⟫_ℂ

/-- Conjugate survival amplitude `⟪e^{-iHt} ψ₀, ψ₀⟫ = ⟪ψ₀, e^{iHt} ψ₀⟫` (`main.tex:263`). -/
def survivalAmplitudeConj (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) : ℂ :=
  ⟪timeEvolution H t ψ₀, ψ₀⟫_ℂ

/-- `survivalAmplitudeConj` is the complex conjugate of `survivalAmplitude` (`main.tex:263`). -/
theorem survivalAmplitudeConj_eq_star (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
    survivalAmplitudeConj H ψ₀ t = star (survivalAmplitude H ψ₀ t) :=
  (inner_conj_symm _ _).symm

/-- `survivalAmplitudeConj` equals `⟪ψ₀, e^{iHt} ψ₀⟫` for self-adjoint `H` (`main.tex:269`). -/
theorem survivalAmplitudeConj_eq_exp_pos {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    survivalAmplitudeConj H ψ₀ t = ⟪ψ₀, NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ψ₀⟫_ℂ := by
  unfold survivalAmplitudeConj
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_timeEvolution hH t, timeEvolution]
  simp

/-- Fourier-transform representation of the survival amplitude (`main.tex:290`):
`S(t) = ∫ e^{-i λ t} ∂μ_{H, ψ₀}(λ)`. -/
theorem survivalAmplitude_eq_integral (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) (t : ℝ) :
    survivalAmplitude H ψ₀ t =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) ∂(spectralMeasure H hH ψ₀) := by
  unfold survivalAmplitude timeEvolution
  rw [exp_smul_eq_cfc H hH (-Complex.I * (t : ℂ))]
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))
      (spectrum ℝ H) :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn
  have h := inner_cfc_eq_integral_spectralMeasure H hH
    (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))) hcont ψ₀
  rw [← h]
  congr 2
  refine cfc_congr fun z hz ↦ ?_
  rw [spectrum_complex_eq_ofReal_re hH hz]
  ring_nf

/-- Taylor series of the survival amplitude in terms of moments (`main.tex:295`):
`S(t) = ∑_{k=0}^∞ ((-it)^k / k!) M_k`. -/
theorem hasSum_survivalAmplitude (H : E →L[ℂ] E) (ψ₀ : E) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((-Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) * moment H ψ₀ k)
      (survivalAmplitude H ψ₀ t) := by
  have h := (hasSum_timeEvolution_apply H t ψ₀).map
    (innerSL ℂ ψ₀) (innerSL ℂ ψ₀).continuous
  refine h.congr_fun fun k ↦ ?_
  simp [moment, inner_smul_right]

/-- `n`-th derivative of `t ↦ ⟪ψ₀, exp (c * t • H) ψ₀⟫` at `t` equals
`c^n * ⟪ψ₀, H^n exp(c * t • H) ψ₀⟫`. -/
private theorem iteratedDeriv_inner_exp_smul (H : E →L[ℂ] E) (ψ₀ : E) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ ⟪ψ₀, NormedSpace.exp ((c * (t : ℂ)) • H) ψ₀⟫_ℂ) =
      fun t : ℝ ↦ c ^ n * ⟪ψ₀, (H ^ n * NormedSpace.exp ((c * (t : ℂ)) • H)) ψ₀⟫_ℂ := by
  induction n with
  | zero =>
    ext t
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have hderiv_exp := hasDerivAt_exp_mul_smul H c t
    let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
      (innerSL ℂ ψ₀).comp ((ContinuousLinearMap.apply ℂ E ψ₀).comp
        (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (H ^ n)))
    have hL : HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp ((c * (s : ℂ)) • H)))
        (L ((c • H) * NormedSpace.exp ((c * (t : ℂ)) • H))) t := by
      have hc := ((L.hasFDerivAt
        (x := NormedSpace.exp ((c * (t : ℂ)) • H))).restrictScalars ℝ).comp_hasDerivAt t hderiv_exp
      simpa [Function.comp_def] using hc
    have hfun : (fun s : ℝ ↦ c ^ n * ⟪ψ₀, (H ^ n * NormedSpace.exp ((c * (s : ℂ)) • H)) ψ₀⟫_ℂ) =
        fun s : ℝ ↦ c ^ n * L (NormedSpace.exp ((c * (s : ℂ)) • H)) := rfl
    rw [hfun, (hL.const_mul (c ^ n)).deriv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    have hmul : H ^ n * ((c • H) * NormedSpace.exp ((c * (t : ℂ)) • H)) =
        c • (H ^ (n + 1) * NormedSpace.exp ((c * (t : ℂ)) • H)) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, pow_succ]
    rw [hmul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
    ring

/-- Exact `n`-th derivative of the survival amplitude `S(t) = ⟪ψ₀, e^{-iHt} ψ₀⟫` at `t = 0`:
`S^{(n)}(0) = (-i)^n M_n`. -/
theorem iteratedDeriv_survivalAmplitude_zero (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    iteratedDeriv n (survivalAmplitude H ψ₀) 0 = (-Complex.I) ^ n * moment H ψ₀ n := by
  have h := congrFun (iteratedDeriv_inner_exp_smul H ψ₀ (-Complex.I) n) 0
  have hfun : (fun t : ℝ ↦ ⟪ψ₀, NormedSpace.exp (((-Complex.I) * (t : ℂ)) • H) ψ₀⟫_ℂ) =
      survivalAmplitude H ψ₀ := rfl
  rw [hfun] at h
  simpa [moment] using h

/-- Exact `n`-th derivative of `⟪e^{-iHt} ψ₀, ψ₀⟫ = ⟪ψ₀, e^{iHt} ψ₀⟫` at `t = 0`
(repaired form of `main.tex:267-271`): equals `i^n M_n`, not `M_n`. -/
theorem iteratedDeriv_survivalAmplitudeConj_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ψ₀ : E) (n : ℕ) :
    iteratedDeriv n (survivalAmplitudeConj H ψ₀) 0 = Complex.I ^ n * moment H ψ₀ n := by
  have hfun : survivalAmplitudeConj H ψ₀ =
      fun t : ℝ ↦ ⟪ψ₀, NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ψ₀⟫_ℂ := by
    ext t; exact survivalAmplitudeConj_eq_exp_pos hH ψ₀ t
  rw [hfun]
  have h := congrFun (iteratedDeriv_inner_exp_smul H ψ₀ Complex.I n) 0
  simpa [moment] using h

/-- Counterexample to the literal omission of `i^n` in `main.tex:271`
(`(d^n/dt^n) S(t)|_{t=0} = M_n`): on `E = ℂ` with `H = id` and unit state `ψ₀ = 1`, both
`S(t) = ⟪ψ₀, e^{-iHt} ψ₀⟫` and `S_conj(t) = ⟪e^{-iHt} ψ₀, ψ₀⟫` have first derivatives `∓i ≠ 1 =
  M_1`. -/
theorem survivalAmplitude_deriv_ne_moment_counterexample :
    ∃ (H : ℂ →L[ℂ] ℂ) (ψ₀ : ℂ), IsSelfAdjoint H ∧ ‖ψ₀‖ = 1 ∧
      iteratedDeriv 1 (survivalAmplitude H ψ₀) 0 ≠ moment H ψ₀ 1 ∧
      iteratedDeriv 1 (survivalAmplitudeConj H ψ₀) 0 ≠ moment H ψ₀ 1 := by
  have hH : IsSelfAdjoint (ContinuousLinearMap.id ℂ ℂ) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact ContinuousLinearMap.adjoint_id
  refine ⟨ContinuousLinearMap.id ℂ ℂ, 1, hH, by simp, ?_, ?_⟩
  · rw [iteratedDeriv_survivalAmplitude_zero]
    intro h
    simp only [moment, pow_one, ContinuousLinearMap.id_apply, RCLike.inner_apply, mul_one,
      map_one] at h
    have him := congrArg Complex.im h
    norm_num at him
  · rw [iteratedDeriv_survivalAmplitudeConj_zero hH]
    intro h
    simp only [moment, pow_one, ContinuousLinearMap.id_apply, RCLike.inner_apply, mul_one,
      map_one] at h
    have him := congrArg Complex.im h
    norm_num at him

/-- Counterexample showing the two conventions `⟪ψ(t), ψ₀⟫` (`main.tex:263`) and
`⟪ψ₀, e^{-iHt} ψ₀⟫` (`main.tex:290`) differ in general: for `H = id`, `ψ₀ = 1`, `t = π / 2`,
they equal `i` and `-i` respectively. -/
theorem survivalAmplitude_conj_ne_counterexample :
    ∃ (H : ℂ →L[ℂ] ℂ) (ψ₀ : ℂ) (t : ℝ), IsSelfAdjoint H ∧ ‖ψ₀‖ = 1 ∧
      survivalAmplitudeConj H ψ₀ t ≠ survivalAmplitude H ψ₀ t := by
  have hH : IsSelfAdjoint (ContinuousLinearMap.id ℂ ℂ) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact ContinuousLinearMap.adjoint_id
  refine ⟨ContinuousLinearMap.id ℂ ℂ, 1, Real.pi / 2, hH, by simp, ?_⟩
  rw [survivalAmplitudeConj_eq_exp_pos hH, survivalAmplitude, timeEvolution]
  have hmap_exp : ∀ c : ℂ, NormedSpace.exp (c • ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) =
      Complex.exp c := by
    intro c
    have hsmul : c • ContinuousLinearMap.id ℂ ℂ = Algebra.ofId ℂ (ℂ →L[ℂ] ℂ) c := rfl
    rw [hsmul, ← NormedSpace.map_exp (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ))
      (continuous_algebraMap ℂ (ℂ →L[ℂ] ℂ)), ← Complex.exp_eq_exp_ℂ]
    change Complex.exp c * 1 = Complex.exp c
    exact mul_one _
  rw [hmap_exp, hmap_exp]
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have h2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [neg_mul, Complex.exp_neg, h1, inv_I]
  rw [h1, h2]
  intro h
  simp only [RCLike.inner_apply, map_one, mul_one] at h
  have him := congrArg Complex.im h
  norm_num at him

/-- Partition function / Laplace transform `Z(β) = ⟪ψ₀, e^{-βH} ψ₀⟫` (`main.tex:299`). -/
def partitionFunction (H : E →L[ℂ] E) (ψ₀ : E) (β : ℝ) : ℂ :=
  ⟪ψ₀, NormedSpace.exp ((-(β : ℂ)) • H) ψ₀⟫_ℂ

/-- Laplace transform identity (`main.tex:299`):
`Z(β) = ∫ e^{-β λ} ∂μ_{H, ψ₀}(λ)`. -/
theorem partitionFunction_eq_integral (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E) (β : ℝ) :
    partitionFunction H ψ₀ β =
      ∫ x : ℝ, Complex.exp (-(β : ℂ) * (x : ℂ)) ∂(spectralMeasure H hH ψ₀) := by
  unfold partitionFunction
  rw [exp_smul_eq_cfc H hH (-(β : ℂ))]
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.exp (-(β : ℂ) * (x : ℂ))) (spectrum ℝ H) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have h := inner_cfc_eq_integral_spectralMeasure H hH
    (fun x : ℝ ↦ Complex.exp (-(β : ℂ) * (x : ℂ))) hcont ψ₀
  rw [← h]
  congr 2
  refine cfc_congr fun z hz ↦ ?_
  rw [spectrum_complex_eq_ofReal_re hH hz]

/-- Green's function / Stieltjes transform `G(z) = ⟪ψ₀, (z - H)⁻¹ ψ₀⟫` (`main.tex:304`). -/
def greensFunction (H : E →L[ℂ] E) (ψ₀ : E) (z : ℂ) : ℂ :=
  ⟪ψ₀, Ring.inverse (algebraMap ℂ (E →L[ℂ] E) z - H) ψ₀⟫_ℂ

omit [CompleteSpace E] in
/-- Inner-product evaluation of `greensFunction`. -/
theorem greensFunction_eq_inner (H : E →L[ℂ] E) (ψ₀ : E) (z : ℂ) :
    greensFunction H ψ₀ z = ⟪ψ₀, Ring.inverse (algebraMap ℂ (E →L[ℂ] E) z - H) ψ₀⟫_ℂ := by
  unfold greensFunction; rfl

/-- Every `z : ℂ` with `z.im ≠ 0` lies in the resolvent set of a self-adjoint operator `H`. -/
theorem mem_resolventSet_of_im_ne_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {z : ℂ} (hz : z.im ≠ 0) : z ∈ resolventSet ℂ H := by
  rw [spectrum.mem_resolventSet_iff]
  by_contra hnu
  have hspec : z ∈ spectrum ℂ H := (spectrum.mem_iff).mpr hnu
  have hre := spectrum_complex_eq_ofReal_re hH hspec
  have him : z.im = 0 := by
    have := congrArg Complex.im hre
    simpa using this.symm
  exact hz him

/-- Resolvent operator equals `cfc (fun w ↦ (z - w)⁻¹) H` for `z ∈ resolventSet ℂ H`. -/
theorem resolvent_eq_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {z : ℂ} (hz : z ∈ resolventSet ℂ H) :
    Ring.inverse (algebraMap ℂ (E →L[ℂ] E) z - H) = cfc (fun w : ℂ ↦ (z - w)⁻¹) H := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hz' : z ∉ spectrum ℂ H := by
    rw [spectrum.mem_iff, not_not]
    exact (spectrum.mem_resolventSet_iff).mp hz
  have hne : ∀ w ∈ spectrum ℂ H, z - w ≠ 0 := fun w hw hzw ↦
    hz' (sub_eq_zero.mp hzw ▸ hw)
  have hcont_inv : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹) (spectrum ℂ H) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  have hcont_sub : ContinuousOn (fun w : ℂ ↦ z - w) (spectrum ℂ H) :=
    continuousOn_const.sub continuousOn_id
  have hmul : (algebraMap ℂ (E →L[ℂ] E) z - H) * cfc (fun w : ℂ ↦ (z - w)⁻¹) H = 1 := by
    have h1 : algebraMap ℂ (E →L[ℂ] E) z - H = cfc (fun w : ℂ ↦ z - w) H := by
      rw [cfc_sub (R := ℂ) (a := H) (fun _ ↦ z) (fun w ↦ w) continuousOn_const continuousOn_id,
        cfc_const (R := ℂ) z H, cfc_id' (R := ℂ) H]
    rw [h1, ← cfc_mul (R := ℂ) (a := H) (fun w ↦ z - w) (fun w ↦ (z - w)⁻¹) hcont_sub hcont_inv]
    have hEq : Set.EqOn (fun w : ℂ ↦ (z - w) * (z - w)⁻¹) (fun _ ↦ 1) (spectrum ℂ H) :=
      fun w hw ↦ mul_inv_cancel₀ (hne w hw)
    rw [cfc_congr hEq, cfc_const_one ℂ H]
  have hunit : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - H) := hz
  rcases hunit with ⟨u, hu⟩
  rw [← hu, Ring.inverse_unit]
  have hmul' : (u : E →L[ℂ] E) * cfc (fun w : ℂ ↦ (z - w)⁻¹) H = 1 := hu.symm ▸ hmul
  calc (↑u⁻¹ : E →L[ℂ] E)
      = (↑u⁻¹ : E →L[ℂ] E) * ((u : E →L[ℂ] E) * cfc (fun w : ℂ ↦ (z - w)⁻¹) H) := by
          rw [hmul', mul_one]
    _ = ((↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E)) * cfc (fun w : ℂ ↦ (z - w)⁻¹) H := by
          rw [mul_assoc]
    _ = cfc (fun w : ℂ ↦ (z - w)⁻¹) H := by simp

/-- Stieltjes transform identity (`main.tex:304`):
`G(z) = ∫ (z - λ)⁻¹ ∂μ_{H, ψ₀}(λ)` for every `z ∈ resolventSet ℂ H`. -/
theorem greensFunction_eq_integral (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    {z : ℂ} (hz : z ∈ resolventSet ℂ H) :
    greensFunction H ψ₀ z = ∫ x : ℝ, (z - (x : ℂ))⁻¹ ∂(spectralMeasure H hH ψ₀) := by
  unfold greensFunction
  rw [resolvent_eq_cfc hH hz]
  have hz' : z ∉ spectrum ℂ H := by
    rw [spectrum.mem_iff, not_not]
    exact (spectrum.mem_resolventSet_iff).mp hz
  have hne : ∀ x ∈ spectrum ℝ H, z - (x : ℂ) ≠ 0 := by
    intro x hx hzx
    have hxC : (x : ℂ) ∈ spectrum ℂ H :=
      hH.spectrumRestricts.algebraMap_image ▸ ⟨x, hx, rfl⟩
    exact hz' (sub_eq_zero.mp hzx ▸ hxC)
  have hcont : ContinuousOn (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (spectrum ℝ H) :=
    (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).inv₀ hne
  have h := inner_cfc_eq_integral_spectralMeasure H hH
    (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) hcont ψ₀
  rw [← h]
  congr 2
  refine cfc_congr fun w hw ↦ ?_
  rw [spectrum_complex_eq_ofReal_re hH hw]

end DynamicalTransforms

end Papers.arxiv_2510_11786
