module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2512_06294.DynkinAndIsometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Koopman Semigroup Eigenfunctions and Spectral Expansions

Stochastic Koopman transition semigroup on real and complex observables (`eq:koopman_def`), forward
Kolmogorov differentiation via Dynkin's formula, eigenfunction exponential evolution (`line 1130`)
and trigonometric consistency (`eq:koopman_consistency`), and infinite-series complex and
conjugate-paired real spectral expansions (`eq:spectral_f`, `eq:complex_decomposition_raw`,
`eq:complex_decomposition_expanded`, `eq:real_decomposition_expanded`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.koopmanOp`, `complexExpectedOutput`, `complexKoopmanOp`: stochastic
  Koopman transition semigroup on real and complex observables.
* `Papers.arxiv_2512_06294.IsReactionProcess.hasDerivWithinAt_expectedOutput_forward`,
  `IsReactionProcess.hasDerivWithinAt_complexExpectedOutput_forward`: forward Kolmogorov
  differentiation via Dynkin's formula.
* `Papers.arxiv_2512_06294.IsReactionProcess.complexKoopmanOp_eigenfunction_of_hasDerivWithinAt`,
  `IsReactionProcess.complexKoopmanOp_eigenfunction`,
  `koopman_consistency_of_complexKoopmanOp`, `IsReactionProcess.koopman_consistency`:
  eigenfunction exponential evolution and real/imaginary trigonometric consistency.
* `Papers.arxiv_2512_06294.spectralTerm`, `expectedOutput_spectral_eq_tsum`,
  `IsReactionProcess.expectedOutput_spectral_eq_tsum_of_eigenfunctions`,
  `expectedOutput_real_spectral_eq_tsum`: complex and conjugate-paired real spectral series.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Results (lines 224–235) and Supplementary Section 3 (lines 986–1017, 1128–1140).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section KoopmanSemigroup

/-- Stochastic Koopman transition semigroup `[𝒦_t f](x) = U(x, f, t)` on real-valued
observables (`eq:koopman_def`). -/
noncomputable def koopmanOp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (f : (Fin N → ℕ) → ℝ) (t : ℝ) (x : Fin N → ℕ) : ℝ :=
  expectedOutput P X x f t

theorem koopmanOp_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    koopmanOp P X f t = fun x ↦ expectedOutput P X x f t := by rfl

@[simp]
theorem koopmanOp_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (f : (Fin N → ℕ) → ℝ) (t : ℝ) (x : Fin N → ℕ) :
    koopmanOp P X f t x = expectedOutput P X x f t := by rfl

/-- At `t = 0`, the Koopman operator acts as the identity on observables. -/
theorem IsReactionProcess.koopmanOp_zero {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    koopmanOp P X f 0 x = f x :=
  hproc.expectedOutput_zero x f

/-- Complex expected output `𝔼_x[φ(X(t))]` for a complex-valued state observable `φ`. -/
noncomputable def complexExpectedOutput {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (t : ℝ) : ℂ :=
  ∫ ω, φ (X t ω) ∂(P x)

theorem complexExpectedOutput_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) :
    complexExpectedOutput P X x φ = fun t ↦ ∫ ω, φ (X t ω) ∂(P x) := by rfl

@[simp]
theorem complexExpectedOutput_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (t : ℝ) :
    complexExpectedOutput P X x φ t = ∫ ω, φ (X t ω) ∂(P x) := by rfl

/-- Complex stochastic Koopman operator `[𝒦_t φ](x) = 𝔼_x[φ(X(t))]`. -/
noncomputable def complexKoopmanOp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (φ : (Fin N → ℕ) → ℂ) (t : ℝ) (x : Fin N → ℕ) : ℂ :=
  complexExpectedOutput P X x φ t

theorem complexKoopmanOp_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (φ : (Fin N → ℕ) → ℂ) (t : ℝ) :
    complexKoopmanOp P X φ t = fun x ↦ complexExpectedOutput P X x φ t := by rfl

@[simp]
theorem complexKoopmanOp_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (φ : (Fin N → ℕ) → ℂ) (t : ℝ) (x : Fin N → ℕ) :
    complexKoopmanOp P X φ t x = complexExpectedOutput P X x φ t := by rfl

/-- At `t = 0`, `complexKoopmanOp` evaluates to `φ x`. -/
theorem IsReactionProcess.complexKoopmanOp_zero {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (φ : (Fin N → ℕ) → ℂ) (x : Fin N → ℕ) :
    complexKoopmanOp P X φ 0 x = φ x := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hae : (fun ω ↦ φ (X 0 ω)) =ᵐ[P x] fun _ ↦ φ x :=
    (hproc.ae_trajectory x).mono fun ω hω ↦ congr_arg φ (hω.state_nonpos 0 le_rfl)
  rw [complexKoopmanOp_apply, complexExpectedOutput_apply, integral_congr_ae hae,
    integral_const, probReal_univ, one_smul]

/-- Complex expected output of a real-valued observable equals its cast real expected output. -/
theorem complexExpectedOutput_ofReal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    complexExpectedOutput P X x (fun y ↦ (f y : ℂ)) t = (expectedOutput P X x f t : ℂ) := by
  rw [complexExpectedOutput_apply, expectedOutput_apply]
  exact integral_ofReal

/-- Real and imaginary decomposition of `complexExpectedOutput` for integrable observables. -/
theorem complexExpectedOutput_eq_add_I {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (t : ℝ)
    (hInt : Integrable (fun ω ↦ φ (X t ω)) (P x)) :
    complexExpectedOutput P X x φ t =
      (expectedOutput P X x (fun y ↦ (φ y).re) t : ℂ) +
        Complex.I * (expectedOutput P X x (fun y ↦ (φ y).im) t : ℂ) := by
  have hre : Integrable (fun ω ↦ ((φ (X t ω)).re : ℂ)) (P x) :=
    (Complex.reCLM.integrable_comp hInt).ofReal
  have him : Integrable (fun ω ↦ Complex.I * ((φ (X t ω)).im : ℂ)) (P x) :=
    (Complex.imCLM.integrable_comp hInt).ofReal.const_mul Complex.I
  have hsplit : (fun ω ↦ φ (X t ω)) =
      fun ω ↦ ((φ (X t ω)).re : ℂ) + Complex.I * ((φ (X t ω)).im : ℂ) :=
    funext fun ω ↦ by simp [mul_comm Complex.I _]
  have h1 : (∫ ω, ((φ (X t ω)).re : ℂ) ∂(P x)) =
      (expectedOutput P X x (fun y ↦ (φ y).re) t : ℂ) := by
    rw [expectedOutput_apply]; exact integral_ofReal
  have h2 : (∫ ω, ((φ (X t ω)).im : ℂ) ∂(P x)) =
      (expectedOutput P X x (fun y ↦ (φ y).im) t : ℂ) := by
    rw [expectedOutput_apply]; exact integral_ofReal
  rw [complexExpectedOutput_apply, hsplit, integral_add hre him, integral_const_mul, h1, h2]

private lemma integrable_complex_of_bound {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (t : ℝ)
    (φ : (Fin N → ℕ) → ℂ) (hφ : ∃ B : ℝ, ∀ y, ‖φ y‖ ≤ B) :
    Integrable (fun ω ↦ φ (X t ω)) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hφ
  exact Integrable.of_bound
    ((measurable_of_countable φ).comp (hproc.measurable_state_at t)).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun ω ↦ hB _)

/-- Real and imaginary decomposition of `complexExpectedOutput` for bounded observables on an
`IsReactionProcess`. -/
theorem IsReactionProcess.complexExpectedOutput_eq_add_I {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (t : ℝ)
    (hφ : ∃ B : ℝ, ∀ y, ‖φ y‖ ≤ B) :
    complexExpectedOutput P X x φ t =
      (expectedOutput P X x (fun y ↦ (φ y).re) t : ℂ) +
        Complex.I * (expectedOutput P X x (fun y ↦ (φ y).im) t : ℂ) :=
  Papers.arxiv_2512_06294.complexExpectedOutput_eq_add_I P X x φ t
    (integrable_complex_of_bound hproc x t φ hφ)

private lemma hasDerivWithinAt_const_add_integral {F : ℝ → ℝ} (c : ℝ)
    (hF : ContinuousOn F (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ c + ∫ s in (0 : ℝ)..τ, F s) (F t) (Set.Ici 0) t := by
  refine HasDerivWithinAt.const_add c ?_
  have hF_ii : IntervalIntegrable F volume 0 t :=
    (hF.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hF_ii
      ((hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
      ((hF 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right hF_ii
      ((hF.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
      ((hF t ht).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt

/-- Forward Kolmogorov derivative of `expectedOutput` via Dynkin's formula: when `f` and
`net.generator f` are bounded, `d/dt U(x, f, t) = U(x, 𝔸f, t)` on `[0, ∞)`. -/
theorem IsReactionProcess.hasDerivWithinAt_expectedOutput_forward {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (f : (Fin N → ℕ) → ℝ)
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hg : ∃ B' : ℝ, ∀ y, |net.generator f y| ≤ B')
    (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ expectedOutput P X x f τ)
      (expectedOutput P X x (net.generator f) t) (Set.Ici 0) t := by
  have hcont : ContinuousOn (fun s ↦ expectedOutput P X x (net.generator f) s) (Set.Ici 0) :=
    fun s hs ↦
      (hproc.hasDerivWithinAt_expectedOutput (net.generator f) hg x s hs).continuousWithinAt
  have hdyn : ∀ τ ∈ Set.Ici (0 : ℝ), expectedOutput P X x f τ =
      f x + ∫ s in (0 : ℝ)..τ, expectedOutput P X x (net.generator f) s := fun τ hτ ↦ by
    have h := hproc.dynkin_formula_integral x le_rfl hτ f hf
    rw [hproc.expectedOutput_zero] at h; linarith
  exact (hasDerivWithinAt_const_add_integral (f x) hcont ht).congr hdyn (hdyn t ht)

/-- Real part of `net.complexGenerator φ` equals `net.generator (fun z ↦ (φ z).re)`. -/
theorem StochasticReactionNetwork.complexGenerator_re {N M : ℕ}
    (net : StochasticReactionNetwork N M) (φ : (Fin N → ℕ) → ℂ) (y : Fin N → ℕ) :
    (net.complexGenerator φ y).re = net.generator (fun z ↦ (φ z).re) y := by
  simp [StochasticReactionNetwork.complexGenerator_apply,
    StochasticReactionNetwork.generator_apply, shiftDiff_apply]

/-- Imaginary part of `net.complexGenerator φ` equals `net.generator (fun z ↦ (φ z).im)`. -/
theorem StochasticReactionNetwork.complexGenerator_im {N M : ℕ}
    (net : StochasticReactionNetwork N M) (φ : (Fin N → ℕ) → ℂ) (y : Fin N → ℕ) :
    (net.complexGenerator φ y).im = net.generator (fun z ↦ (φ z).im) y := by
  simp [StochasticReactionNetwork.complexGenerator_apply,
    StochasticReactionNetwork.generator_apply, shiftDiff_apply]

/-- Forward Kolmogorov derivative of `complexExpectedOutput` for bounded observables with
bounded generator image. -/
theorem IsReactionProcess.hasDerivWithinAt_complexExpectedOutput_forward {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (φ : (Fin N → ℕ) → ℂ)
    (hφ : ∃ B : ℝ, ∀ y, ‖φ y‖ ≤ B) (hg : ∃ B' : ℝ, ∀ y, ‖net.complexGenerator φ y‖ ≤ B')
    (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ complexExpectedOutput P X x φ τ)
      (complexExpectedOutput P X x (net.complexGenerator φ) t) (Set.Ici 0) t := by
  obtain ⟨B, hB⟩ := hφ
  obtain ⟨B', hB'⟩ := hg
  have hd_re := (hproc.hasDerivWithinAt_expectedOutput_forward (fun z ↦ (φ z).re)
    ⟨B, fun y ↦ (Complex.abs_re_le_norm (φ y)).trans (hB y)⟩
    ⟨B', fun y ↦ by
      rw [← net.complexGenerator_re]; exact (Complex.abs_re_le_norm _).trans (hB' y)⟩
    x ht).ofReal_comp
  have hd_im := ((hproc.hasDerivWithinAt_expectedOutput_forward (fun z ↦ (φ z).im)
    ⟨B, fun y ↦ (Complex.abs_im_le_norm (φ y)).trans (hB y)⟩
    ⟨B', fun y ↦ by
      rw [← net.complexGenerator_im]; exact (Complex.abs_im_le_norm _).trans (hB' y)⟩
    x ht).ofReal_comp).const_mul Complex.I
  have hcongr_val : ∀ τ ∈ Set.Ici (0 : ℝ),
      (expectedOutput P X x (fun z ↦ (φ z).re) τ : ℂ) +
        Complex.I * (expectedOutput P X x (fun z ↦ (φ z).im) τ : ℂ) =
      complexExpectedOutput P X x φ τ :=
    fun τ _ ↦ (hproc.complexExpectedOutput_eq_add_I x φ τ ⟨B, hB⟩).symm
  have hcongr_deriv :
      (expectedOutput P X x (net.generator (fun z ↦ (φ z).re)) t : ℂ) +
        Complex.I * (expectedOutput P X x (net.generator (fun z ↦ (φ z).im)) t : ℂ) =
      complexExpectedOutput P X x (net.complexGenerator φ) t := by
    have hr : net.generator (fun z ↦ (φ z).re) = fun y ↦ (net.complexGenerator φ y).re :=
      funext fun y ↦ (net.complexGenerator_re φ y).symm
    have hi : net.generator (fun z ↦ (φ z).im) = fun y ↦ (net.complexGenerator φ y).im :=
      funext fun y ↦ (net.complexGenerator_im φ y).symm
    rw [hr, hi]
    exact (hproc.complexExpectedOutput_eq_add_I x (net.complexGenerator φ) t ⟨B', hB'⟩).symm
  have hsum := hd_re.add hd_im
  rw [hcongr_deriv] at hsum
  exact hsum.congr (fun τ hτ ↦ (hcongr_val τ hτ).symm) (hcongr_val t ht).symm

private lemma eq_const_of_hasDerivWithinAt_Ici_zero {g : ℝ → ℂ}
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have hdiff : DifferentiableOn ℝ g (Set.Ici 0) := fun s hs ↦ (hg s hs).differentiableWithinAt
  have hfderiv : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ g (Set.Ici 0) s = 0 := fun s hs ↦ by
    rw [(hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hg s hs)).fderivWithin
      (uniqueDiffOn_Ici 0 s hs)]
    simp
  exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht le_rfl

/-- General Koopman eigenfunction evolution under an explicit `HasDerivWithinAt` hypothesis
(valid for unbounded eigenfunctions such as moments). -/
theorem IsReactionProcess.complexKoopmanOp_eigenfunction_of_hasDerivWithinAt {N M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {net : StochasticReactionNetwork N M}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (σ : ℂ)
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ complexKoopmanOp P X φ τ x)
        ((-σ) * complexKoopmanOp P X φ t x) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    complexKoopmanOp P X φ t x = Complex.exp (-σ * (t : ℂ)) * φ x := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (σ * (τ : ℂ)) * complexKoopmanOp P X φ τ x
  have hg_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt g 0 (Set.Ici 0) τ := fun τ hτ ↦ by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (σ * (s : ℂ)))
        (Complex.exp (σ * (τ : ℂ)) * σ) (Set.Ici 0) τ := by
      simpa [mul_one] using (((hasDerivWithinAt_id τ (Set.Ici 0)).ofReal_comp).const_mul σ).cexp
    convert h1.mul (hderiv τ hτ) using 1
    ring
  have hconst := eq_const_of_hasDerivWithinAt_Ici_zero hg_deriv ht
  have h0 : g 0 = φ x := by
    dsimp only [g]
    rw [hproc.complexKoopmanOp_zero φ x, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [h0] at hconst
  calc complexKoopmanOp P X φ t x
      = Complex.exp (-σ * (t : ℂ)) * g t := by
        dsimp only [g]
        rw [← mul_assoc, ← Complex.exp_add]
        have hexp : -σ * (t : ℂ) + σ * (t : ℂ) = 0 := by ring
        rw [hexp, Complex.exp_zero, one_mul]
    _ = Complex.exp (-σ * (t : ℂ)) * φ x := by rw [hconst]

/-- Generator eigenfunction theorem: if `φ` is bounded and `𝔸φ = (-σ) φ`, then for every
`t ≥ 0`, `[𝒦_t φ](x) = e^{-σ t} φ(x)`. -/
theorem IsReactionProcess.complexKoopmanOp_eigenfunction {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (φ : (Fin N → ℕ) → ℂ) (σ : ℂ)
    (hφ : ∃ B : ℝ, ∀ y, ‖φ y‖ ≤ B) (heig : ∀ y, net.complexGenerator φ y = (-σ) * φ y)
    {t : ℝ} (ht : 0 ≤ t) :
    complexKoopmanOp P X φ t x = Complex.exp (-σ * (t : ℂ)) * φ x := by
  obtain ⟨B, hB⟩ := hφ
  have hg_bdd : ∃ B' : ℝ, ∀ y, ‖net.complexGenerator φ y‖ ≤ B' := ⟨‖σ‖ * B, fun y ↦ by
    rw [heig y, norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)⟩
  refine hproc.complexKoopmanOp_eigenfunction_of_hasDerivWithinAt x φ σ (fun τ hτ ↦ ?_) ht
  have hd := hproc.hasDerivWithinAt_complexExpectedOutput_forward φ ⟨B, hB⟩ hg_bdd x hτ
  have hgen : complexExpectedOutput P X x (net.complexGenerator φ) τ =
      (-σ) * complexKoopmanOp P X φ τ x := by
    rw [complexKoopmanOp_apply, complexExpectedOutput_apply, complexExpectedOutput_apply]
    simp_rw [heig]; exact integral_const_mul (-σ) _
  rwa [hgen] at hd

private lemma cexp_neg_mul_eq {a b t : ℝ} :
    Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ)) =
      (Real.exp (-a * t) : ℂ) *
        ((Real.cos (b * t) : ℂ) - (Real.sin (b * t) : ℂ) * Complex.I) := by
  have harg : -((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) =
      ((-a * t : ℝ) : ℂ) + ((-(b * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_neg_mul_re {a b t : ℝ} :
    (Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ))).re =
      Real.exp (-a * t) * Real.cos (b * t) := by
  rw [cexp_neg_mul_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma cexp_neg_mul_im {a b t : ℝ} :
    (Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ))).im =
      -(Real.exp (-a * t) * Real.sin (b * t)) := by
  rw [cexp_neg_mul_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Real and imaginary Koopman eigenfunction consistency equations (`eq:koopman_consistency`)
deduced from `complexKoopmanOp` evolution. -/
theorem koopman_consistency_of_complexKoopmanOp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)}
    (x : Fin N → ℕ) (a b : ℝ) (c d : (Fin N → ℕ) → ℝ) (t : ℝ)
    (hInt : Integrable (fun ω ↦ (c (X t ω) : ℂ) + (d (X t ω) : ℂ) * Complex.I) (P x))
    (heig : complexKoopmanOp P X (fun y ↦ (c y : ℂ) + (d y : ℂ) * Complex.I) t x =
      Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ)) *
        ((c x : ℂ) + (d x : ℂ) * Complex.I)) :
    expectedOutput P X x c t =
        Real.exp (-a * t) * (c x * Real.cos (b * t) + d x * Real.sin (b * t)) ∧
      expectedOutput P X x d t =
        Real.exp (-a * t) * (d x * Real.cos (b * t) - c x * Real.sin (b * t)) := by
  let φ : (Fin N → ℕ) → ℂ := fun y ↦ (c y : ℂ) + (d y : ℂ) * Complex.I
  have hdec := complexExpectedOutput_eq_add_I P X x φ t hInt
  have hre_φ : (fun y ↦ (φ y).re) = c := funext fun y ↦ by simp [φ]
  have him_φ : (fun y ↦ (φ y).im) = d := funext fun y ↦ by simp [φ]
  rw [hre_φ, him_φ] at hdec
  rw [complexKoopmanOp_apply, hdec, cexp_neg_mul_eq] at heig
  have hre := congr_arg Complex.re heig
  have him := congr_arg Complex.im heig
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre him
  constructor <;> linarith

/-- Real and imaginary Koopman eigenfunction consistency equations (`eq:koopman_consistency`) for
bounded eigenfunctions of an `IsReactionProcess`. -/
theorem IsReactionProcess.koopman_consistency {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (a b : ℝ)
    (c d : (Fin N → ℕ) → ℝ) (hc : ∃ B : ℝ, ∀ y, |c y| ≤ B) (hd : ∃ B : ℝ, ∀ y, |d y| ≤ B)
    (heig : ∀ y, net.complexGenerator (fun z ↦ (c z : ℂ) + (d z : ℂ) * Complex.I) y =
      -((a : ℂ) + (b : ℂ) * Complex.I) * ((c y : ℂ) + (d y : ℂ) * Complex.I))
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput P X x c t =
        Real.exp (-a * t) * (c x * Real.cos (b * t) + d x * Real.sin (b * t)) ∧
      expectedOutput P X x d t =
        Real.exp (-a * t) * (d x * Real.cos (b * t) - c x * Real.sin (b * t)) := by
  obtain ⟨Bc, hBc⟩ := hc
  obtain ⟨Bd, hBd⟩ := hd
  let φ : (Fin N → ℕ) → ℂ := fun y ↦ (c y : ℂ) + (d y : ℂ) * Complex.I
  have hφ_bdd : ∃ B : ℝ, ∀ y, ‖φ y‖ ≤ B := ⟨Bc + Bd, fun y ↦ by
    calc ‖φ y‖ ≤ ‖(c y : ℂ)‖ + ‖(d y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |c y| + |d y| := by simp
      _ ≤ Bc + Bd := add_le_add (hBc y) (hBd y)⟩
  exact koopman_consistency_of_complexKoopmanOp x a b c d t
    (integrable_complex_of_bound hproc x t φ hφ_bdd)
    (hproc.complexKoopmanOp_eigenfunction x φ ((a : ℂ) + (b : ℂ) * Complex.I) hφ_bdd heig ht)

end KoopmanSemigroup

section SpectralExpansions

/-- Single complex spectral mode `e^{-σ t} γ φ(x)` appearing in `eq:complex_decomposition_raw`. -/
noncomputable def spectralTerm {N : ℕ} (σ γ : ℂ) (φ : (Fin N → ℕ) → ℂ)
    (x : Fin N → ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-σ * (t : ℂ)) * γ * φ x

theorem spectralTerm_def {N : ℕ} (σ γ : ℂ) (φ : (Fin N → ℕ) → ℂ) (x : Fin N → ℕ) :
    spectralTerm σ γ φ x = fun t : ℝ ↦ Complex.exp (-σ * (t : ℂ)) * γ * φ x := by rfl

@[simp]
theorem spectralTerm_apply {N : ℕ} (σ γ : ℂ) (φ : (Fin N → ℕ) → ℂ)
    (x : Fin N → ℕ) (t : ℝ) :
    spectralTerm σ γ φ x t = Complex.exp (-σ * (t : ℂ)) * γ * φ x := by rfl

/-- Real part of a complex spectral term in trigonometric coordinates
(`eq:real_decomposition_expanded`). -/
theorem spectralTerm_re {N : ℕ} (a b g h : ℝ) (c d : (Fin N → ℕ) → ℝ)
    (x : Fin N → ℕ) (t : ℝ) :
    (spectralTerm ((a : ℂ) + (b : ℂ) * Complex.I) ((g : ℂ) + (h : ℂ) * Complex.I)
        (fun y ↦ (c y : ℂ) + (d y : ℂ) * Complex.I) x t).re =
      Real.exp (-a * t) *
        (g * (c x * Real.cos (b * t) + d x * Real.sin (b * t)) +
          h * (c x * Real.sin (b * t) - d x * Real.cos (b * t))) := by
  rw [spectralTerm_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, cexp_neg_mul_re, cexp_neg_mul_im]
  ring

/-- Complex conjugation commutes with `spectralTerm`. -/
theorem spectralTerm_conj {N : ℕ} (σ γ : ℂ) (φ : (Fin N → ℕ) → ℂ)
    (x : Fin N → ℕ) (t : ℝ) :
    spectralTerm (star σ) (star γ) (fun y ↦ star (φ y)) x t =
      star (spectralTerm σ γ φ x t) := by
  simp only [spectralTerm_apply, star_mul']
  congr 2
  change Complex.exp (-star σ * (t : ℂ)) = starRingEnd ℂ (Complex.exp (-σ * (t : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  rfl

/-- Sum of a conjugate pair of spectral terms equals twice its real part
(`eq:real_decomposition_expanded`). -/
theorem conj_pair_spectralTerm {N : ℕ} (σ γ : ℂ) (φ : (Fin N → ℕ) → ℂ)
    (x : Fin N → ℕ) (t : ℝ) :
    spectralTerm σ γ φ x t + spectralTerm (star σ) (star γ) (fun y ↦ star (φ y)) x t =
      ((2 * (spectralTerm σ γ φ x t).re : ℝ) : ℂ) := by
  rw [spectralTerm_conj]
  simpa [two_mul] using Complex.add_conj (spectralTerm σ γ φ x t)

private lemma integrable_of_hasSum_summable_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℂ} {g : Ω → ℂ} (hg_meas : AEStronglyMeasurable g μ)
    (hF_int : ∀ ℓ, Integrable (F ℓ) μ)
    (hF_sum : Summable fun ℓ ↦ ∫ ω, ‖F ℓ ω‖ ∂μ)
    (hg_sum : ∀ ω, HasSum (fun ℓ ↦ F ℓ ω) (g ω)) :
    Integrable g μ := by
  refine ⟨hg_meas, ?_⟩
  have h_le : ∀ ω, ‖g ω‖ₑ ≤ ∑' ℓ : ℕ, ‖F ℓ ω‖ₑ := fun ω ↦ by
    have h2 : Tendsto (fun n ↦ ‖∑ ℓ ∈ Finset.range n, F ℓ ω‖ₑ) atTop (𝓝 ‖g ω‖ₑ) :=
      continuous_eNorm.continuousAt.tendsto.comp (hg_sum ω).tendsto_sum_nat
    exact le_of_tendsto h2 (Filter.Eventually.of_forall fun n ↦
      (eNorm_sum_le (Finset.range n) (fun ℓ ↦ F ℓ ω)).trans (sum_le_tsum (Finset.range n)))
  have h_lint : ∫⁻ ω, ‖g ω‖ₑ ∂μ ≤ ∑' ℓ : ℕ, ∫⁻ ω, ‖F ℓ ω‖ₑ ∂μ :=
    (lintegral_mono h_le).trans_eq (lintegral_tsum fun ℓ ↦ (hF_int ℓ).1.aemeasurable.eNorm)
  have h_fin : ∑' ℓ : ℕ, ∫⁻ ω, ‖F ℓ ω‖ₑ ∂μ ≠ ⊤ := by
    have heq : (fun ℓ ↦ ∫⁻ ω, ‖F ℓ ω‖ₑ ∂μ) = fun ℓ ↦ ENNReal.ofReal (∫ ω, ‖F ℓ ω‖ ∂μ) :=
      funext fun ℓ ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int ℓ)).symm
    rw [heq]
    refine ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp ?_)
    exact hF_sum.congr fun ℓ ↦ (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  rw [HasFiniteIntegral]
  exact lt_of_le_of_lt h_lint (lt_top_iff_ne_top.mpr h_fin)

/-- Infinite-series complex spectral decomposition (`eq:complex_decomposition_raw`,
`eq:complex_decomposition_expanded`) via `integral_tsum_of_summable_integral_norm`. -/
theorem expectedOutput_spectral_eq_tsum {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (t : ℝ) [IsProbabilityMeasure (P x)] (hX : Measurable (X t))
    (f : (Fin N → ℕ) → ℝ) (uStat : ℝ) (σ γ : ℕ → ℂ) (φ : ℕ → (Fin N → ℕ) → ℂ)
    (hf_exp : ∀ y, HasSum (fun ℓ ↦ γ ℓ * φ ℓ y) ((f y : ℂ) - (uStat : ℂ)))
    (hF_int : ∀ ℓ, Integrable (fun ω ↦ γ ℓ * φ ℓ (X t ω)) (P x))
    (hF_sum : Summable fun ℓ ↦ ∫ ω, ‖γ ℓ * φ ℓ (X t ω)‖ ∂(P x))
    (heig : ∀ ℓ, complexKoopmanOp P X (φ ℓ) t x = Complex.exp (-σ ℓ * (t : ℂ)) * φ ℓ x) :
    (expectedOutput P X x f t : ℂ) =
      (uStat : ℂ) + ∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x t := by
  have hg_meas : Measurable (fun ω ↦ (f (X t ω) : ℂ) - (uStat : ℂ)) :=
    (measurable_of_countable fun y ↦ (f y : ℂ) - (uStat : ℂ)).comp hX
  have hg_int := integrable_of_hasSum_summable_norm hg_meas.aestronglyMeasurable hF_int hF_sum
    fun ω ↦ hf_exp (X t ω)
  have hf_int : Integrable (fun ω ↦ (f (X t ω) : ℂ)) (P x) :=
    (hg_int.add (integrable_const (uStat : ℂ))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : (fun ω ↦ ∑' ℓ : ℕ, γ ℓ * φ ℓ (X t ω)) =
      fun ω ↦ (f (X t ω) : ℂ) - (uStat : ℂ) := funext fun ω ↦ (hf_exp (X t ω)).tsum_eq
  have hlhs : (fun ℓ ↦ ∫ ω, γ ℓ * φ ℓ (X t ω) ∂(P x)) =
      fun ℓ ↦ spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x t := funext fun ℓ ↦ by
    rw [integral_const_mul, ← complexExpectedOutput_apply, ← complexKoopmanOp_apply, heig ℓ,
      spectralTerm_apply]
    ring
  have hf_eq : ∫ ω, (f (X t ω) : ℂ) ∂(P x) = (expectedOutput P X x f t : ℂ) := by
    rw [expectedOutput_apply]; exact integral_ofReal
  rw [hlhs, hpt, integral_sub hf_int (integrable_const _), integral_const, probReal_univ,
    one_smul, hf_eq] at htsum
  exact eq_add_of_sub_eq' htsum.symm

/-- Spectral decomposition of `expectedOutput` on an `IsReactionProcess` from norm-bounded
generator eigenfunctions. -/
theorem IsReactionProcess.expectedOutput_spectral_eq_tsum_of_eigenfunctions {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : (Fin N → ℕ) → ℝ) (uStat : ℝ) (σ γ : ℕ → ℂ) (φ : ℕ → (Fin N → ℕ) → ℂ)
    (B : ℕ → ℝ) (hφ_bdd : ∀ ℓ y, ‖φ ℓ y‖ ≤ B ℓ)
    (hB_sum : Summable fun ℓ ↦ ‖γ ℓ‖ * B ℓ)
    (hf_exp : ∀ y, HasSum (fun ℓ ↦ γ ℓ * φ ℓ y) ((f y : ℂ) - (uStat : ℂ)))
    (heig : ∀ ℓ y, net.complexGenerator (φ ℓ) y = (-σ ℓ) * φ ℓ y) :
    (expectedOutput P X x f t : ℂ) =
      (uStat : ℂ) + ∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x t := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hF_int : ∀ ℓ, Integrable (fun ω ↦ γ ℓ * φ ℓ (X t ω)) (P x) := fun ℓ ↦
    (integrable_complex_of_bound hproc x t (φ ℓ) ⟨B ℓ, hφ_bdd ℓ⟩).const_mul (γ ℓ)
  have hF_sum : Summable fun ℓ ↦ ∫ ω, ‖γ ℓ * φ ℓ (X t ω)‖ ∂(P x) := by
    refine hB_sum.of_nonneg_of_le (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
    have hbd : ∀ᵐ ω ∂(P x), ‖γ ℓ * φ ℓ (X t ω)‖ ≤ ‖γ ℓ‖ * B ℓ :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hφ_bdd ℓ (X t ω)) (norm_nonneg _)
    exact (integral_mono_ae (hF_int ℓ).norm (integrable_const _) hbd).trans_eq (by
      simp [probReal_univ])
  exact expectedOutput_spectral_eq_tsum P X x t (hproc.measurable_state_at t) f uStat σ γ φ
    hf_exp hF_int hF_sum fun ℓ ↦
      hproc.complexKoopmanOp_eigenfunction x (φ ℓ) (σ ℓ) ⟨B ℓ, hφ_bdd ℓ⟩ (heig ℓ) ht

/-- Conjugate-paired real infinite-series spectral expansion (`eq:real_decomposition_expanded`). -/
theorem expectedOutput_real_spectral_eq_tsum {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (t : ℝ) [IsProbabilityMeasure (P x)] (hX : Measurable (X t))
    (f : (Fin N → ℕ) → ℝ) (uStat : ℝ)
    (a b g h : ℕ → ℝ) (c d : ℕ → (Fin N → ℕ) → ℝ)
    (hf_exp : ∀ y, HasSum (fun m ↦
      (((g m : ℂ) + (h m : ℂ) * Complex.I) * ((c m y : ℂ) + (d m y : ℂ) * Complex.I)) +
      (star ((g m : ℂ) + (h m : ℂ) * Complex.I) *
        star ((c m y : ℂ) + (d m y : ℂ) * Complex.I)))
      ((f y : ℂ) - (uStat : ℂ)))
    (hφ_int : ∀ m, Integrable (fun ω ↦ (c m (X t ω) : ℂ) + (d m (X t ω) : ℂ) * Complex.I) (P x))
    (hF_sum : Summable fun m ↦ ∫ ω,
      ‖(((g m : ℂ) + (h m : ℂ) * Complex.I) *
          ((c m (X t ω) : ℂ) + (d m (X t ω) : ℂ) * Complex.I)) +
        (star ((g m : ℂ) + (h m : ℂ) * Complex.I) *
          star ((c m (X t ω) : ℂ) + (d m (X t ω) : ℂ) * Complex.I))‖ ∂(P x))
    (heig : ∀ m, complexKoopmanOp P X (fun y ↦ (c m y : ℂ) + (d m y : ℂ) * Complex.I) t x =
      Complex.exp (-((a m : ℂ) + (b m : ℂ) * Complex.I) * (t : ℂ)) *
        ((c m x : ℂ) + (d m x : ℂ) * Complex.I)) :
    expectedOutput P X x f t =
      uStat + 2 * ∑' m : ℕ, Real.exp (-a m * t) *
        (g m * (c m x * Real.cos (b m * t) + d m x * Real.sin (b m * t)) +
          h m * (c m x * Real.sin (b m * t) - d m x * Real.cos (b m * t))) := by
  let σ : ℕ → ℂ := fun m ↦ (a m : ℂ) + (b m : ℂ) * Complex.I
  let γ : ℕ → ℂ := fun m ↦ (g m : ℂ) + (h m : ℂ) * Complex.I
  let φ : ℕ → (Fin N → ℕ) → ℂ := fun m y ↦ (c m y : ℂ) + (d m y : ℂ) * Complex.I
  let G : ℕ → Ω → ℂ := fun m ω ↦ γ m * φ m (X t ω) + star (γ m) * star (φ m (X t ω))
  have hφ_conj : ∀ m, Integrable (fun ω ↦ star (φ m (X t ω))) (P x) := fun m ↦
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hφ_int m)
  have hG_int : ∀ m, Integrable (G m) (P x) := fun m ↦
    ((hφ_int m).const_mul (γ m)).add ((hφ_conj m).const_mul (star (γ m)))
  have hg_meas : Measurable (fun ω ↦ (f (X t ω) : ℂ) - (uStat : ℂ)) :=
    (measurable_of_countable fun y ↦ (f y : ℂ) - (uStat : ℂ)).comp hX
  have hg_int := integrable_of_hasSum_summable_norm hg_meas.aestronglyMeasurable hG_int hF_sum
    fun ω ↦ hf_exp (X t ω)
  have hf_int : Integrable (fun ω ↦ (f (X t ω) : ℂ)) (P x) :=
    (hg_int.add (integrable_const (uStat : ℂ))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hF_sum
  have hpt : (fun ω ↦ ∑' m : ℕ, G m ω) = fun ω ↦ (f (X t ω) : ℂ) - (uStat : ℂ) :=
    funext fun ω ↦ (hf_exp (X t ω)).tsum_eq
  have heig_conj : ∀ m, complexKoopmanOp P X (fun y ↦ star (φ m y)) t x =
      Complex.exp (-star (σ m) * (t : ℂ)) * star (φ m x) := fun m ↦ by
    have hconj_int : ∫ ω, star (φ m (X t ω)) ∂(P x) = star (∫ ω, φ m (X t ω) ∂(P x)) :=
      integral_conj (μ := P x) (f := fun ω ↦ φ m (X t ω))
    rw [complexKoopmanOp_apply, complexExpectedOutput_apply, hconj_int,
      ← complexExpectedOutput_apply, ← complexKoopmanOp_apply, heig m]
    change starRingEnd ℂ (Complex.exp (-σ m * (t : ℂ)) * φ m x) =
      Complex.exp (-star (σ m) * (t : ℂ)) * star (φ m x)
    rw [map_mul, ← Complex.exp_conj]
    have harg : starRingEnd ℂ (-σ m * (t : ℂ)) = -star (σ m) * (t : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal]; rfl
    rw [harg]; rfl
  have hterm : ∀ m, ∫ ω, G m ω ∂(P x) =
      ((2 * (spectralTerm (σ m) (γ m) (φ m) x t).re : ℝ) : ℂ) := fun m ↦ by
    dsimp only [G]
    rw [integral_add ((hφ_int m).const_mul (γ m)) ((hφ_conj m).const_mul (star (γ m))),
      integral_const_mul, integral_const_mul]
    have h1 : (∫ ω, φ m (X t ω) ∂(P x)) = complexKoopmanOp P X (φ m) t x := rfl
    have h2 : (∫ ω, star (φ m (X t ω)) ∂(P x)) =
        complexKoopmanOp P X (fun y ↦ star (φ m y)) t x := rfl
    rw [h1, h2, heig m, heig_conj m]
    have hlhs : γ m * (Complex.exp (-σ m * (t : ℂ)) * φ m x) +
        star (γ m) * (Complex.exp (-star (σ m) * (t : ℂ)) * star (φ m x)) =
        spectralTerm (σ m) (γ m) (φ m) x t +
          spectralTerm (star (σ m)) (star (γ m)) (fun y ↦ star (φ m y)) x t := by
      simp only [spectralTerm_apply]; ring
    rw [hlhs, conj_pair_spectralTerm]
  have hsum_real : Summable fun m : ℕ ↦ 2 * (spectralTerm (σ m) (γ m) (φ m) x t).re := by
    have hsum_c : Summable fun m : ℕ ↦ ∫ ω, G m ω ∂(P x) :=
      hF_sum.of_norm_bounded fun m ↦ norm_integral_le_integral_norm _
    simp_rw [hterm] at hsum_c
    exact (Complex.reCLM.summable hsum_c).congr fun m ↦ by simp [Complex.reCLM_apply]
  have hf_eq : ∫ ω, (f (X t ω) : ℂ) ∂(P x) = (expectedOutput P X x f t : ℂ) := by
    rw [expectedOutput_apply]; exact integral_ofReal
  simp_rw [hterm] at htsum
  rw [hpt, integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul,
    hf_eq] at htsum
  have hcast : (∑' m : ℕ, ((2 * (spectralTerm (σ m) (γ m) (φ m) x t).re : ℝ) : ℂ)) =
      ((∑' m : ℕ, 2 * (spectralTerm (σ m) (γ m) (φ m) x t).re : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_real).symm
  rw [hcast] at htsum
  have hre_term : ∀ m : ℕ, (spectralTerm (σ m) (γ m) (φ m) x t).re = Real.exp (-a m * t) *
      (g m * (c m x * Real.cos (b m * t) + d m x * Real.sin (b m * t)) +
        h m * (c m x * Real.sin (b m * t) - d m x * Real.cos (b m * t))) := fun m ↦
    spectralTerm_re (a m) (b m) (g m) (h m) (c m) (d m) x t
  have hre_eq := congr_arg Complex.re htsum
  simp only [Complex.sub_re, Complex.ofReal_re] at hre_eq
  rw [tsum_mul_left] at hre_eq
  simp_rw [hre_term] at hre_eq
  linarith

end SpectralExpansions

end Papers.arxiv_2512_06294
