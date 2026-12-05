module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Conditional Generative Exposure Mappings and Asymmetry Coefficients

Formalization under standard Lean axioms of the population-level theory of Conditional Generative
Exposure Mappings (CGEMs), conditional differential entropy functions, contracting and expanding
generating function dynamics, functional orthogonality between exposure distributions and
generating mechanisms, the change-of-variables differential entropy identity, and conditional
asymmetry coefficients for covariate-adjusted bivariate causal discovery.

## Main declarations

- `cgemOutcome`, `IsCondDensityOn`, `uniformCondDensity`, `isCondDensityOn_uniformCondDensity`,
  `isCondDensityOn_uniform_Icc_zero_one`, `uniformCondDensity_eqOn_Ioo_uniformPDFReal`,
  `uniformCondDensity_ae_eq_uniformPDFReal`, `withDensity_uniformCondDensity_eq_uniformMeasure`:
  conditional generative exposure mapping `Y = g(X, Z = z) = g_z(X)`, conditional Lebesgue
  probability densities on covariate-indexed supports `X_supp z`, bridge to `IsProbabilityMeasure`,
  and uniform conditional densities on `[a, b]` and `[0, 1]` bridged to
  `TauCeti.Probability.uniformPDFReal` and `TauCeti.Probability.uniformMeasure`.
- `condDiffEntropy`, `IsCondDensityOn.condDiffEntropy_eq_toReal_diffEntropy`,
  `condDiffEntropy_uniformCondDensity`, `condDiffEntropy_uniform_Icc_zero_one`: conditional
  differential entropy `H(X | Z = z)`, bridge to `InformationTheory.diffEntropy`, and exact
  evaluations for uniform conditional distributions.
- `meanLogAbsGrad`, `geomMeanAbsGrad`, `IsContractingGF`, `IsExpandingGF`,
  `isContractingGF_iff_meanLogAbsGrad_neg`, `isContractingGF_iff_integral_neg`,
  `isExpandingGF_iff_meanLogAbsGrad_pos`, `isExpandingGF_iff_integral_pos`,
  `not_isExpandingGF_of_isContractingGF`, `isContractingGF_affine_Icc`, `isExpandingGF_affine_Icc`,
  `isContractingGF_exp_add_Icc_zero_one`, `isExpandingGF_exp_add_Icc_zero_one`: contracting (`G`)
  and expanding (`G*`) generating function classes, sign characterizations, mutual exclusivity, and
  linear and nonlinear exponential witnesses.
- `expectedLogAbsGrad`, `IsFunctionallyOrthogonal`, `isFunctionallyOrthogonal_of_uniform`,
  `isFunctionallyOrthogonal_of_uniformCondDensity`,
  `isFunctionallyOrthogonal_of_uniform_Icc_zero_one`, `isFunctionallyOrthogonal_of_affine`,
  `beta22Density`, `isCondDensityOn_beta22Density`, `beta22Density_eq_betaPDFReal_of_mem_Ioo`,
  `beta22Density_ae_eq_betaPDFReal`, `withDensity_beta22Density_eq_betaMeasure`,
  `isFunctionallyOrthogonal_exp_beta22Density`, `uniformMechDensityCov`,
  `IsCondDensityOn.uniformMechDensityCov_eq_sub`,
  `IsCondDensityOn.isFunctionallyOrthogonal_iff_uniformMechDensityCov_eq_zero`: functional
  orthogonality between conditional exposure density and log-gradient dynamics, satisfaction under
  uniform distributions, affine mechanisms, and non-uniform `Beta(2, 2)` distributions (bridged to
  `ProbabilityTheory.betaPDFReal 2 2` and `ProbabilityTheory.betaMeasure 2 2`) balanced with
  nonlinear exponential mechanisms, and the uniform-measure covariance characterization.
- `pushforwardCondDensity`, `isCondDensityOn_pushforwardCondDensity`,
  `condDiffEntropy_pushforwardCondDensity_eq`,
  `condDiffEntropy_pushforwardCondDensity_eq_add_meanLogAbsGrad`, `pointwiseCondAsymmetry`,
  `condAsymmetryCoeff`, `condAsymmetryCoeffStar`,
  `pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad`,
  `pointwiseCondAsymmetry_pushforward_pos_of_isContractingGF`,
  `pointwiseCondAsymmetry_pushforward_neg_of_isExpandingGF`, `ContractingNullHyp`,
  `ContractingAltHyp`, `ExpandingNullHyp`, `ExpandingAltHyp`,
  `contractingAltHyp_of_uniform_margin`, `contractingAltHyp_of_isCompact`,
  `expandingAltHyp_of_uniform_margin`, `expandingAltHyp_of_isCompact`: pushforward conditional
  density under 1D change of variables, differential entropy identity
  `H(Y | Z = z) = H(X | Z = z) + E_{X | Z = z}[log |g_z'(X)|]`, conditional asymmetry coefficients
  `C_{X → Y | Z}` and `C*_{X → Y | Z}`, and directional identification of contracting and expanding
  causal pathways.

## Source correspondence

- `01_manuscript.tex`, Section 2:
  Subsection 2.1 corresponds to `cgemOutcome` and `IsCondDensityOn`;
  Subsection 2.2 corresponds to `condDiffEntropy` and its bridge to
  `InformationTheory.diffEntropy`.
- `01_manuscript.tex`, Section 3:
  Definition 1 corresponds to `IsContractingGF`;
  Definition 2 corresponds to `IsExpandingGF`;
  Assumption 1 corresponds to `IsFunctionallyOrthogonal`;
  Remark 1 corresponds to
  `isFunctionallyOrthogonal_of_uniform_Icc_zero_one`, `isFunctionallyOrthogonal_of_affine`, and
  `isFunctionallyOrthogonal_exp_beta22Density`;
  Remark 2 (lines 167–172) corresponds to `uniformMechDensityCov` and
  `IsCondDensityOn.isFunctionallyOrthogonal_iff_uniformMechDensityCov_eq_zero`;
  the differential entropy change-of-variables formula (lines 175–177) corresponds to
  `condDiffEntropy_pushforwardCondDensity_eq`;
  Definition 3 (lines 179–186) and hypothesis tests (`\label{eq:hypo_cont}`,
  lines 188–197) correspond to `pointwiseCondAsymmetry`, `condAsymmetryCoeff`,
  `condAsymmetryCoeffStar`, `ContractingNullHyp`, `ContractingAltHyp`, `ExpandingNullHyp`,
  `ExpandingAltHyp`, and the identification theorems.

## Formalization Notes: None.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317

/-! ### Conditional Generative Exposure Mapping and Conditional Probability Densities -/

/-- Conditional generative exposure mapping (CGEM) outcome `Y = g(X, Z = z) = g_z(X)` evaluating
the covariate-indexed generating mechanism `g : Z → ℝ → ℝ` at exposure `x` and covariate `z`. -/
def cgemOutcome {Z : Type*} (g : Z → ℝ → ℝ) (x : ℝ) (z : Z) : ℝ := g z x
theorem cgemOutcome_def {Z : Type*} (g : Z → ℝ → ℝ) (x : ℝ) (z : Z) :
    cgemOutcome g x z = g z x := rfl
@[simp, grind =] theorem cgemOutcome_apply {Z : Type*} (g : Z → ℝ → ℝ) (x : ℝ) (z : Z) :
    cgemOutcome g x z = g z x := rfl
/-- Fixing covariate `z`, the map `x ↦ cgemOutcome g x z` coincides with `g z`. -/
theorem cgemOutcome_fn_eq {Z : Type*} (g : Z → ℝ → ℝ) (z : Z) :
    (fun x ↦ cgemOutcome g x z) = g z := rfl
/-- Left-inversion of `cgemOutcome g x z` under a left inverse `gInv z` on `X_supp z`. -/
theorem cgemOutcome_leftInv_of_mem {Z : Type*} {g gInv : Z → ℝ → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) {x : ℝ} (hx : x ∈ X_supp z) :
    gInv z (cgemOutcome g x z) = x := hinv x hx

/-- Conditional probability density predicate for `X | Z = z` with support `X_supp z ⊆ ℝ`:
`X_supp z` is Lebesgue-measurable, `f · z` is nonnegative, vanishes outside `X_supp z`, is
Lebesgue-integrable on `ℝ`, and integrates to `1` over `X_supp z`. -/
def IsCondDensityOn {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) : Prop :=
  MeasurableSet (X_supp z) ∧ (∀ x, 0 ≤ f x z) ∧ (∀ x ∉ X_supp z, f x z = 0) ∧
    Integrable (fun x ↦ f x z) volume ∧ ∫ x in X_supp z, f x z = 1
theorem isCondDensityOn_def {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) :
    IsCondDensityOn f X_supp z ↔ MeasurableSet (X_supp z) ∧ (∀ x, 0 ≤ f x z) ∧
      (∀ x ∉ X_supp z, f x z = 0) ∧ Integrable (fun x ↦ f x z) volume ∧
      ∫ x in X_supp z, f x z = 1 := Iff.rfl
@[simp, grind =] theorem isCondDensityOn_iff {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {z : Z} : IsCondDensityOn f X_supp z ↔ MeasurableSet (X_supp z) ∧ (∀ x, 0 ≤ f x z) ∧
      (∀ x ∉ X_supp z, f x z = 0) ∧ Integrable (fun x ↦ f x z) volume ∧
      ∫ x in X_supp z, f x z = 1 := Iff.rfl
theorem IsCondDensityOn.measurableSet {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) : MeasurableSet (X_supp z) := hf.1
theorem IsCondDensityOn.nonneg {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) (x : ℝ) : 0 ≤ f x z := hf.2.1 x
theorem IsCondDensityOn.eq_zero_of_notMem {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) {x : ℝ} (hx : x ∉ X_supp z) : f x z = 0 := hf.2.2.1 x hx
theorem IsCondDensityOn.integrable {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) : Integrable (fun x ↦ f x z) volume := hf.2.2.2.1
theorem IsCondDensityOn.integrableOn {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) : IntegrableOn (fun x ↦ f x z) (X_supp z) volume :=
  hf.integrable.integrableOn
theorem IsCondDensityOn.setIntegral_eq_one {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f X_supp z) : ∫ x in X_supp z, f x z = 1 := hf.2.2.2.2
/-- For a conditional density supported on `X_supp z`, the integral of any product `h x * f x z`
over `X_supp z` equals the whole-line integral over `ℝ`. -/
theorem IsCondDensityOn.setIntegral_mul_eq_integral {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z) (h : ℝ → ℝ) :
    ∫ x in X_supp z, h x * f x z = ∫ x, h x * f x z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hf.eq_zero_of_notMem hx, mul_zero]
/-- A conditional probability density on `X_supp z` has unit total integral over `ℝ`. -/
theorem IsCondDensityOn.integral_univ_eq_one {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {z : Z} (hf : IsCondDensityOn f X_supp z) : ∫ x, f x z = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf.eq_zero_of_notMem hx]
  exact hf.setIntegral_eq_one
/-- Bridge from `IsCondDensityOn` to `MeasureTheory.IsProbabilityMeasure` on
`volume.withDensity (ENNReal.ofReal ∘ (f · z))`. -/
theorem IsCondDensityOn.isProbabilityMeasure_withDensity {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x z)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_univ_eq_one, ENNReal.ofReal_one]⟩
/-- Non-tautology witness: the identically zero function is never a conditional probability
density. -/
theorem not_isCondDensityOn_zero {Z : Type*} (X_supp : Z → Set ℝ) (z : Z) :
    ¬ IsCondDensityOn (fun _ _ ↦ (0 : ℝ)) X_supp z := fun h ↦ by
  have h1 := h.setIntegral_eq_one; simp at h1
/-- Non-tautology witness: a negative constant function is never a conditional probability
density. -/
theorem not_isCondDensityOn_const_neg_one {Z : Type*} (X_supp : Z → Set ℝ) (z : Z) :
    ¬ IsCondDensityOn (fun _ _ ↦ (-1 : ℝ)) X_supp z := fun h ↦ by linarith [h.nonneg 0]

/-- Uniform conditional probability density on `[a, b]` (`a < b`), taking value `(b - a)⁻¹` on
`Set.Icc a b` when `a < b` and `0` otherwise. -/
def uniformCondDensity (a b : ℝ) (x : ℝ) : ℝ :=
  if a < b ∧ x ∈ Set.Icc a b then (b - a)⁻¹ else 0
theorem uniformCondDensity_def (a b : ℝ) (x : ℝ) :
    uniformCondDensity a b x = if a < b ∧ x ∈ Set.Icc a b then (b - a)⁻¹ else 0 := rfl
@[simp, grind =] theorem uniformCondDensity_apply (a b : ℝ) (x : ℝ) :
    uniformCondDensity a b x = if a < b ∧ x ∈ Set.Icc a b then (b - a)⁻¹ else 0 := rfl
theorem uniformCondDensity_of_mem {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    uniformCondDensity a b x = (b - a)⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hx⟩ h
theorem uniformCondDensity_of_notMem {a b x : ℝ} (hx : x ∉ Set.Icc a b) :
    uniformCondDensity a b x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx
theorem uniformCondDensity_of_le {a b : ℝ} (hab : b ≤ a) (x : ℝ) :
    uniformCondDensity a b x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt_of_ge hab)
theorem uniformCondDensity_nonneg (a b x : ℝ) : 0 ≤ uniformCondDensity a b x := by
  rw [uniformCondDensity_def]; split_ifs with h
  · exact inv_nonneg.mpr (sub_nonneg.mpr h.1.le)
  · exact le_rfl
private lemma uniformCondDensity_eq_indicator {a b : ℝ} (hab : a < b) :
    uniformCondDensity a b = (Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹) := by
  ext x; by_cases hx : x ∈ Set.Icc a b
  · rw [uniformCondDensity_of_mem hab hx, Set.indicator_of_mem hx]
  · rw [uniformCondDensity_of_notMem hx, Set.indicator_of_notMem hx]
/-- For `a z < b z`, `uniformCondDensity (a z) (b z)` is a valid conditional probability density
on `Set.Icc (a z) (b z)`. -/
theorem isCondDensityOn_uniformCondDensity {Z : Type*} {a b : Z → ℝ} (z : Z) (hab : a z < b z) :
    IsCondDensityOn (fun x w ↦ uniformCondDensity (a w) (b w) x)
      (fun w ↦ Set.Icc (a w) (b w)) z := by
  have hsub : 0 < b z - a z := sub_pos.mpr hab
  refine ⟨measurableSet_Icc, fun x ↦ uniformCondDensity_nonneg (a z) (b z) x,
    fun x hx ↦ uniformCondDensity_of_notMem hx, ?_, ?_⟩
  · dsimp only; rw [uniformCondDensity_eq_indicator hab, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  · rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ uniformCondDensity_of_mem hab hx),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le, mul_inv_cancel₀ hsub.ne']
/-- The standard uniform density `U(0, 1)` on `Set.Icc 0 1` satisfies `IsCondDensityOn`. -/
theorem isCondDensityOn_uniform_Icc_zero_one {Z : Type*} (z : Z) :
    IsCondDensityOn (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1) z :=
  isCondDensityOn_uniformCondDensity (a := fun _ ↦ 0) (b := fun _ ↦ 1) z zero_lt_one
/-- On `Set.Ioo a b` (`a < b`), `uniformCondDensity a b` agrees pointwise with
`TauCeti.Probability.uniformPDFReal a b`. -/
theorem uniformCondDensity_eqOn_Ioo_uniformPDFReal {a b : ℝ} (hab : a < b) :
    Set.EqOn (uniformCondDensity a b) (TauCeti.Probability.uniformPDFReal a b) (Set.Ioo a b) :=
  fun _ hx ↦ by
    rw [uniformCondDensity_of_mem hab ⟨hx.1.le, hx.2.le⟩,
      TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
/-- For `a < b`, `uniformCondDensity a b` agrees Lebesgue almost everywhere with
`TauCeti.Probability.uniformPDFReal a b`. -/
theorem uniformCondDensity_ae_eq_uniformPDFReal {a b : ℝ} (hab : a < b) :
    uniformCondDensity a b =ᵐ[volume] TauCeti.Probability.uniformPDFReal a b := by
  filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b)] with x hx
  by_cases hmem : x ∈ Set.Ioc a b
  · rw [uniformCondDensity_of_mem hab (hx.mp hmem),
      TauCeti.Probability.uniformPDFReal_of_mem hmem]
  · rw [uniformCondDensity_of_notMem (mt hx.mpr hmem),
      TauCeti.Probability.uniformPDFReal_of_notMem hmem]
/-- For `a < b`, weighting Lebesgue measure by `uniformCondDensity a b` yields
`TauCeti.Probability.uniformMeasure a b`. -/
theorem withDensity_uniformCondDensity_eq_uniformMeasure {a b : ℝ} (hab : a < b) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (uniformCondDensity a b x)) =
      TauCeti.Probability.uniformMeasure a b := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [uniformCondDensity_ae_eq_uniformPDFReal hab] with x hx
  rw [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]

/-! ### Conditional Differential Entropy Functions -/

/-- Conditional differential entropy `H(X | Z = z) = ∫ x in X_supp z, -log (f(x | z)) * f(x | z)`
of the conditional probability density `f · z` over its support `X_supp z`. -/
def condDiffEntropy {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) : ℝ :=
  ∫ x in X_supp z, -log (f x z) * f x z
theorem condDiffEntropy_def {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) :
    condDiffEntropy f X_supp z = ∫ x in X_supp z, -log (f x z) * f x z := rfl
@[simp, grind =] theorem condDiffEntropy_apply {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (z : Z) : condDiffEntropy f X_supp z = ∫ x in X_supp z, -log (f x z) * f x z := rfl
/-- Rewrite `condDiffEntropy` as `-∫ x in X_supp z, f x z * log (f x z)`. -/
theorem condDiffEntropy_eq_neg_setIntegral {Z : Type*} (f : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (z : Z) : condDiffEntropy f X_supp z = -∫ x in X_supp z, f x z * log (f x z) := by
  rw [condDiffEntropy_def, ← integral_neg]; congr 1; ext x; ring
/-- Bridge between `condDiffEntropy` and `InformationTheory.diffEntropy` of the induced measure
`volume.withDensity (ENNReal.ofReal ∘ (f · z))`. -/
theorem IsCondDensityOn.condDiffEntropy_eq_toReal_diffEntropy {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z)
    (hlog : Integrable (fun x ↦ f x z * log (f x z)) volume) :
    condDiffEntropy f X_supp z = (InformationTheory.diffEntropy
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x z))).toReal := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x z)
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hfm : AEMeasurable (fun x ↦ ENNReal.ofReal (f x z)) volume :=
    hf.integrable.aemeasurable.ennreal_ofReal
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x z) := by
    have hμ_eq : μ = volume.withDensity (hfm.mk _) := withDensity_congr_ae hfm.ae_eq_mk
    exact (hμ_eq ▸ Measure.rnDeriv_withDensity volume hfm.measurable_mk).trans hfm.ae_eq_mk.symm
  have hrn_real : (fun x ↦ (μ.rnDeriv volume x).toReal) =ᵐ[volume] fun x ↦ f x z :=
    hrn.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, ENNReal.toReal_ofReal (hf.nonneg x)]
  have hlog_eq : (fun x ↦ (μ.rnDeriv volume x).toReal * log (μ.rnDeriv volume x).toReal)
      =ᵐ[volume] fun x ↦ f x z * log (f x z) :=
    hrn_real.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hlog_rn : Integrable (fun x ↦ (μ.rnDeriv volume x).toReal * log (μ.rnDeriv volume x).toReal)
      volume := hlog.congr hlog_eq.symm
  rw [InformationTheory.diffEntropy_def,
    InformationTheory.relDiffEntropy_of_integrable hμ_ac hlog_rn,
    EReal.toReal_coe, integral_congr_ae hlog_eq, condDiffEntropy_eq_neg_setIntegral]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hf.eq_zero_of_notMem hx, zero_mul]
/-- Exact evaluation of `condDiffEntropy` for a uniform conditional density on `[a z, b z]`
(`a z < b z`): `H(X | Z = z) = log (b z - a z)`. -/
theorem condDiffEntropy_uniformCondDensity {Z : Type*} {a b : Z → ℝ} (z : Z) (hab : a z < b z) :
    condDiffEntropy (fun x w ↦ uniformCondDensity (a w) (b w) x)
      (fun w ↦ Set.Icc (a w) (b w)) z = log (b z - a z) := by
  have hsub : 0 < b z - a z := sub_pos.mpr hab
  rw [condDiffEntropy_def, setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ by
      rw [uniformCondDensity_of_mem hab hx, log_inv, neg_neg]),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le]
  field_simp [hsub.ne']
/-- The standard uniform conditional density `U(0, 1)` on `[0, 1]` has zero conditional
differential entropy. -/
theorem condDiffEntropy_uniform_Icc_zero_one {Z : Type*} (z : Z) :
    condDiffEntropy (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1) z = 0 := by
  rw [condDiffEntropy_uniformCondDensity (a := fun _ ↦ 0) (b := fun _ ↦ 1) z zero_lt_one,
    sub_zero, log_one]

/-! ### Contracting and Expanding Generative Dynamics -/

/-- Arithmetic mean `|γ|⁻¹ ∫_γ log |g'(x)| dx` of the log-absolute gradient of `g` on `γ ⊆ ℝ`. -/
def meanLogAbsGrad (γ : Set ℝ) (g : ℝ → ℝ) : ℝ := (volume.real γ)⁻¹ * ∫ x in γ, log |deriv g x|
theorem meanLogAbsGrad_def (γ : Set ℝ) (g : ℝ → ℝ) :
    meanLogAbsGrad γ g = (volume.real γ)⁻¹ * ∫ x in γ, log |deriv g x| := rfl
@[simp, grind =] theorem meanLogAbsGrad_apply (γ : Set ℝ) (g : ℝ → ℝ) :
    meanLogAbsGrad γ g = (volume.real γ)⁻¹ * ∫ x in γ, log |deriv g x| := rfl
/-- Geometric mean `exp(|γ|⁻¹ ∫_γ log |g'(x)| dx)` of `|g'(x)|` over `γ ⊆ ℝ`. -/
def geomMeanAbsGrad (γ : Set ℝ) (g : ℝ → ℝ) : ℝ := exp (meanLogAbsGrad γ g)
theorem geomMeanAbsGrad_def (γ : Set ℝ) (g : ℝ → ℝ) :
    geomMeanAbsGrad γ g = exp (meanLogAbsGrad γ g) := rfl
@[simp, grind =] theorem geomMeanAbsGrad_apply (γ : Set ℝ) (g : ℝ → ℝ) :
    geomMeanAbsGrad γ g = exp (meanLogAbsGrad γ g) := rfl
theorem geomMeanAbsGrad_pos (γ : Set ℝ) (g : ℝ → ℝ) : 0 < geomMeanAbsGrad γ g := exp_pos _
theorem geomMeanAbsGrad_lt_one_iff (γ : Set ℝ) (g : ℝ → ℝ) :
    geomMeanAbsGrad γ g < 1 ↔ meanLogAbsGrad γ g < 0 := by rw [geomMeanAbsGrad_def, exp_lt_one_iff]
theorem one_lt_geomMeanAbsGrad_iff (γ : Set ℝ) (g : ℝ → ℝ) :
    1 < geomMeanAbsGrad γ g ↔ 0 < meanLogAbsGrad γ g := by rw [geomMeanAbsGrad_def, one_lt_exp_iff]

/-- A generating function `g : ℝ → ℝ` exhibits contracting dynamics on `γ ⊆ ℝ` (`g ∈ G`) if `γ`
is compact with positive Lebesgue measure, `g` is monotonic and differentiable on `γ` with
non-vanishing derivative and Lebesgue-integrable `log |g'|` on `γ`, and the geometric mean of
`|g'|` over `γ` is strictly less than `1`. -/
def IsContractingGF (γ : Set ℝ) (g : ℝ → ℝ) : Prop :=
  IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
    DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
    IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ geomMeanAbsGrad γ g < 1
theorem isContractingGF_def (γ : Set ℝ) (g : ℝ → ℝ) : IsContractingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ geomMeanAbsGrad γ g < 1 := Iff.rfl
@[simp, grind =] theorem isContractingGF_iff {γ : Set ℝ} {g : ℝ → ℝ} : IsContractingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ geomMeanAbsGrad γ g < 1 := Iff.rfl

/-- A generating function `g : ℝ → ℝ` exhibits expanding dynamics on `γ ⊆ ℝ` (`g ∈ G*`) if `γ`
is compact with positive Lebesgue measure, `g` is monotonic and differentiable on `γ` with
non-vanishing derivative and Lebesgue-integrable `log |g'|` on `γ`, and the geometric mean of
`|g'|` over `γ` is strictly greater than `1`. -/
def IsExpandingGF (γ : Set ℝ) (g : ℝ → ℝ) : Prop :=
  IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
    DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
    IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ 1 < geomMeanAbsGrad γ g
theorem isExpandingGF_def (γ : Set ℝ) (g : ℝ → ℝ) : IsExpandingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ 1 < geomMeanAbsGrad γ g := Iff.rfl
@[simp, grind =] theorem isExpandingGF_iff {γ : Set ℝ} {g : ℝ → ℝ} : IsExpandingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ 1 < geomMeanAbsGrad γ g := Iff.rfl
theorem IsContractingGF.isCompact {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    IsCompact γ := hg.1
theorem IsContractingGF.measurableSet {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    MeasurableSet γ := hg.isCompact.measurableSet
theorem IsContractingGF.measureReal_pos {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    0 < volume.real γ := hg.2.1
theorem IsContractingGF.mono_or_anti {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    MonotoneOn g γ ∨ AntitoneOn g γ := hg.2.2.1
theorem IsContractingGF.differentiableOn {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    DifferentiableOn ℝ g γ := hg.2.2.2.1
theorem IsContractingGF.deriv_ne_zero {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g)
    {x : ℝ} (hx : x ∈ γ) : deriv g x ≠ 0 := hg.2.2.2.2.1 x hx
theorem IsContractingGF.integrableOn_log_abs_deriv {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsContractingGF γ g) : IntegrableOn (fun x ↦ log |deriv g x|) γ volume := hg.2.2.2.2.2.1
theorem IsContractingGF.geomMeanAbsGrad_lt_one {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsContractingGF γ g) : geomMeanAbsGrad γ g < 1 := hg.2.2.2.2.2.2
theorem IsContractingGF.meanLogAbsGrad_neg {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsContractingGF γ g) :
    meanLogAbsGrad γ g < 0 := (geomMeanAbsGrad_lt_one_iff γ g).mp hg.geomMeanAbsGrad_lt_one
theorem IsContractingGF.integral_log_abs_deriv_neg {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsContractingGF γ g) : ∫ x in γ, log |deriv g x| < 0 := by
  have h1 := hg.meanLogAbsGrad_neg; rw [meanLogAbsGrad_def, mul_neg_iff] at h1
  exact (h1.resolve_right fun h ↦ not_lt_of_ge h.1.le (inv_pos.mpr hg.measureReal_pos)).2
theorem IsExpandingGF.isCompact {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    IsCompact γ := hg.1
theorem IsExpandingGF.measurableSet {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    MeasurableSet γ := hg.isCompact.measurableSet
theorem IsExpandingGF.measureReal_pos {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    0 < volume.real γ := hg.2.1
theorem IsExpandingGF.mono_or_anti {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    MonotoneOn g γ ∨ AntitoneOn g γ := hg.2.2.1
theorem IsExpandingGF.differentiableOn {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    DifferentiableOn ℝ g γ := hg.2.2.2.1
theorem IsExpandingGF.deriv_ne_zero {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g)
    {x : ℝ} (hx : x ∈ γ) : deriv g x ≠ 0 := hg.2.2.2.2.1 x hx
theorem IsExpandingGF.integrableOn_log_abs_deriv {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsExpandingGF γ g) : IntegrableOn (fun x ↦ log |deriv g x|) γ volume := hg.2.2.2.2.2.1
theorem IsExpandingGF.one_lt_geomMeanAbsGrad {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsExpandingGF γ g) : 1 < geomMeanAbsGrad γ g := hg.2.2.2.2.2.2
theorem IsExpandingGF.meanLogAbsGrad_pos {γ : Set ℝ} {g : ℝ → ℝ} (hg : IsExpandingGF γ g) :
    0 < meanLogAbsGrad γ g := (one_lt_geomMeanAbsGrad_iff γ g).mp hg.one_lt_geomMeanAbsGrad
theorem IsExpandingGF.integral_log_abs_deriv_pos {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsExpandingGF γ g) : 0 < ∫ x in γ, log |deriv g x| := by
  have h1 := hg.meanLogAbsGrad_pos; rw [meanLogAbsGrad_def, mul_pos_iff] at h1
  exact (h1.resolve_right fun h ↦ not_lt_of_ge h.1.le (inv_pos.mpr hg.measureReal_pos)).2
/-- Characterization of `IsContractingGF` via negativity of `meanLogAbsGrad γ g`. -/
theorem isContractingGF_iff_meanLogAbsGrad_neg (γ : Set ℝ) (g : ℝ → ℝ) : IsContractingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ meanLogAbsGrad γ g < 0 := by
  rw [isContractingGF_def, geomMeanAbsGrad_lt_one_iff]
/-- Characterization of `IsContractingGF` via negativity of `∫ x in γ, log |deriv g x|`. -/
theorem isContractingGF_iff_integral_neg (γ : Set ℝ) (g : ℝ → ℝ) : IsContractingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ ∫ x in γ, log |deriv g x| < 0 := by
  rw [isContractingGF_iff_meanLogAbsGrad_neg]
  refine and_congr_right fun _ ↦ and_congr_right fun hvol ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [meanLogAbsGrad_def]; have hp : 0 < (volume.real γ)⁻¹ := inv_pos.mpr hvol
  exact ⟨fun h ↦ ((mul_neg_iff.mp h).resolve_right fun h' ↦ not_lt_of_ge h'.1.le hp).2,
    fun h ↦ mul_neg_of_pos_of_neg hp h⟩
/-- Characterization of `IsExpandingGF` via positivity of `meanLogAbsGrad γ g`. -/
theorem isExpandingGF_iff_meanLogAbsGrad_pos (γ : Set ℝ) (g : ℝ → ℝ) : IsExpandingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ 0 < meanLogAbsGrad γ g := by
  rw [isExpandingGF_def, one_lt_geomMeanAbsGrad_iff]
/-- Characterization of `IsExpandingGF` via positivity of `∫ x in γ, log |deriv g x|`. -/
theorem isExpandingGF_iff_integral_pos (γ : Set ℝ) (g : ℝ → ℝ) : IsExpandingGF γ g ↔
    IsCompact γ ∧ 0 < volume.real γ ∧ (MonotoneOn g γ ∨ AntitoneOn g γ) ∧
      DifferentiableOn ℝ g γ ∧ (∀ x ∈ γ, deriv g x ≠ 0) ∧
      IntegrableOn (fun x ↦ log |deriv g x|) γ volume ∧ 0 < ∫ x in γ, log |deriv g x| := by
  rw [isExpandingGF_iff_meanLogAbsGrad_pos]
  refine and_congr_right fun _ ↦ and_congr_right fun hvol ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [meanLogAbsGrad_def, mul_pos_iff_of_pos_left (inv_pos.mpr hvol)]
/-- Contracting and expanding generating function classes are mutually exclusive. -/
theorem not_isExpandingGF_of_isContractingGF {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsContractingGF γ g) : ¬ IsExpandingGF γ g := fun hexp ↦
  not_lt_of_gt hg.geomMeanAbsGrad_lt_one hexp.one_lt_geomMeanAbsGrad
/-- Expanding and contracting generating function classes are mutually exclusive. -/
theorem not_isContractingGF_of_isExpandingGF {γ : Set ℝ} {g : ℝ → ℝ}
    (hg : IsExpandingGF γ g) : ¬ IsContractingGF γ g :=
  fun hcont ↦ not_isExpandingGF_of_isContractingGF hcont hg

private lemma deriv_affine (c d x : ℝ) : deriv (fun t : ℝ ↦ c * t + d) x = c :=
  ((hasDerivAt_id x).const_mul c |>.add_const d |>.congr_deriv (by ring)).deriv
/-- Closed-form `meanLogAbsGrad` of an affine map `x ↦ c * x + d` on any set `γ` with
`0 < volume.real γ`: `meanLogAbsGrad γ (fun x ↦ c * x + d) = log |c|`. -/
theorem meanLogAbsGrad_affine {γ : Set ℝ} (hvol : 0 < volume.real γ) (c d : ℝ) :
    meanLogAbsGrad γ (fun x ↦ c * x + d) = log |c| := by
  simp_rw [meanLogAbsGrad_def, deriv_affine, setIntegral_const, smul_eq_mul,
    inv_mul_cancel_left₀ hvol.ne']
/-- Closed-form `geomMeanAbsGrad` of an affine map `x ↦ c * x + d` (`c ≠ 0`) on `γ` with
`0 < volume.real γ`: `geomMeanAbsGrad γ (fun x ↦ c * x + d) = |c|`. -/
theorem geomMeanAbsGrad_affine {γ : Set ℝ} (hvol : 0 < volume.real γ) {c : ℝ} (hc : c ≠ 0)
    (d : ℝ) : geomMeanAbsGrad γ (fun x ↦ c * x + d) = |c| := by
  rw [geomMeanAbsGrad_def, meanLogAbsGrad_affine hvol, exp_log (abs_pos.mpr hc)]
/-- Benchmark witness: an affine map `x ↦ c * x + d` on `[a, b]` (`a < b`) with `0 < |c| < 1`
exhibits contracting dynamics (`IsContractingGF`). -/
theorem isContractingGF_affine_Icc {a b c d : ℝ} (hab : a < b) (hc0 : c ≠ 0) (hc1 : |c| < 1) :
    IsContractingGF (Set.Icc a b) (fun x ↦ c * x + d) := by
  have hvol : 0 < volume.real (Set.Icc a b) := by
    rw [Real.volume_real_Icc_of_le hab.le]; exact sub_pos.mpr hab
  refine ⟨isCompact_Icc, hvol, ?_, ((differentiable_id.const_mul c).add_const d).differentiableOn,
    fun x _ ↦ by rw [deriv_affine]; exact hc0,
    by simp_rw [deriv_affine]; exact integrableOn_const (by simp),
    by rw [geomMeanAbsGrad_affine hvol hc0]; exact hc1⟩
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · right; intro x _ y _ hxy; dsimp only; nlinarith
  · left; intro x _ y _ hxy; dsimp only; nlinarith
/-- Benchmark witness: an affine map `x ↦ c * x + d` on `[a, b]` (`a < b`) with `1 < |c|`
exhibits expanding dynamics (`IsExpandingGF`). -/
theorem isExpandingGF_affine_Icc {a b c d : ℝ} (hab : a < b) (hc1 : 1 < |c|) :
    IsExpandingGF (Set.Icc a b) (fun x ↦ c * x + d) := by
  have hc0 : c ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hc1)
  have hvol : 0 < volume.real (Set.Icc a b) := by
    rw [Real.volume_real_Icc_of_le hab.le]; exact sub_pos.mpr hab
  refine ⟨isCompact_Icc, hvol, ?_, ((differentiable_id.const_mul c).add_const d).differentiableOn,
    fun x _ ↦ by rw [deriv_affine]; exact hc0,
    by simp_rw [deriv_affine]; exact integrableOn_const (by simp),
    by rw [geomMeanAbsGrad_affine hvol hc0]; exact hc1⟩
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · right; intro x _ y _ hxy; dsimp only; nlinarith
  · left; intro x _ y _ hxy; dsimp only; nlinarith
/-- Non-tautology witness: an isometric affine map `x ↦ x + d` is neither contracting nor
expanding on `[a, b]` (`a < b`). -/
theorem not_isContractingGF_and_not_isExpandingGF_add_const {a b d : ℝ} (hab : a < b) :
    ¬ IsContractingGF (Set.Icc a b) (fun x ↦ 1 * x + d) ∧
      ¬ IsExpandingGF (Set.Icc a b) (fun x ↦ 1 * x + d) := by
  have hvol : 0 < volume.real (Set.Icc a b) := by
    rw [Real.volume_real_Icc_of_le hab.le]; exact sub_pos.mpr hab
  have hgeom : geomMeanAbsGrad (Set.Icc a b) (fun x ↦ 1 * x + d) = 1 := by
    rw [geomMeanAbsGrad_affine hvol one_ne_zero, abs_one]
  exact ⟨fun h ↦ (ne_of_lt h.geomMeanAbsGrad_lt_one) hgeom,
    fun h ↦ (ne_of_gt h.one_lt_geomMeanAbsGrad) hgeom⟩
private lemma deriv_exp_linear (a b x : ℝ) :
    deriv (fun t : ℝ ↦ exp (a + b * t)) x = b * exp (a + b * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + b * t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  exact (by simpa [mul_comm] using h1.exp : HasDerivAt _ _ x).deriv
private lemma setIntegral_Icc_zero_one_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ x in Set.Icc (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
private lemma setIntegral_linear_Icc_zero_one (a b : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (a + b * x) = a + b / 2 := by
  rw [setIntegral_Icc_zero_one_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ a * t + b * (t ^ 2 / 2)) (a + b * x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ b * (t ^ 2 / 2)) (b * x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).const_mul b using 1; push_cast; ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ a + b * x) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
/-- Closed-form `meanLogAbsGrad` of the nonlinear exponential map `x ↦ exp (a + x)` on `[0, 1]`:
`meanLogAbsGrad (Set.Icc 0 1) (fun x ↦ exp (a + x)) = a + 1 / 2`. -/
theorem meanLogAbsGrad_exp_add_Icc_zero_one (a : ℝ) :
    meanLogAbsGrad (Set.Icc 0 1) (fun x ↦ exp (a + x)) = a + 1 / 2 := by
  have hrew : (fun x : ℝ ↦ log |deriv (fun t : ℝ ↦ exp (a + t)) x|) = fun x ↦ a + 1 * x := by
    ext x; have hd := deriv_exp_linear a 1 x; simp only [one_mul] at hd ⊢
    rw [hd, abs_of_pos (exp_pos _), log_exp]
  rw [meanLogAbsGrad_def, Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul,
    hrew, setIntegral_linear_Icc_zero_one]
/-- Nonlinear contracting witness: `x ↦ exp (a + x)` on `[0, 1]` satisfies `IsContractingGF`
whenever `a < -1 / 2`. -/
theorem isContractingGF_exp_add_Icc_zero_one {a : ℝ} (ha : a < -(1 / 2 : ℝ)) :
    IsContractingGF (Set.Icc 0 1) (fun x ↦ exp (a + x)) := by
  rw [isContractingGF_iff_meanLogAbsGrad_neg]
  have hvol : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hrew : (fun x : ℝ ↦ log |deriv (fun t : ℝ ↦ exp (a + t)) x|) = fun x ↦ a + x := by
    ext x; have hd := deriv_exp_linear a 1 x; simp only [one_mul] at hd ⊢
    rw [hd, abs_of_pos (exp_pos _), log_exp]
  refine ⟨isCompact_Icc, hvol, Or.inl fun x _ y _ hxy ↦ exp_le_exp.mpr (by linarith),
    ((differentiable_id.const_add a).exp).differentiableOn,
    fun x _ ↦ by
      have hd := deriv_exp_linear a 1 x; simp only [one_mul] at hd; rw [hd]; exact (exp_pos _).ne',
    hrew ▸ (continuous_const.add continuous_id).integrableOn_Icc,
    by rw [meanLogAbsGrad_exp_add_Icc_zero_one]; linarith⟩
/-- Nonlinear expanding witness: `x ↦ exp (a + x)` on `[0, 1]` satisfies `IsExpandingGF`
whenever `-1 / 2 < a`. -/
theorem isExpandingGF_exp_add_Icc_zero_one {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    IsExpandingGF (Set.Icc 0 1) (fun x ↦ exp (a + x)) := by
  rw [isExpandingGF_iff_meanLogAbsGrad_pos]
  have hvol : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hrew : (fun x : ℝ ↦ log |deriv (fun t : ℝ ↦ exp (a + t)) x|) = fun x ↦ a + x := by
    ext x; have hd := deriv_exp_linear a 1 x; simp only [one_mul] at hd ⊢
    rw [hd, abs_of_pos (exp_pos _), log_exp]
  refine ⟨isCompact_Icc, hvol, Or.inl fun x _ y _ hxy ↦ exp_le_exp.mpr (by linarith),
    ((differentiable_id.const_add a).exp).differentiableOn,
    fun x _ ↦ by
      have hd := deriv_exp_linear a 1 x; simp only [one_mul] at hd; rw [hd]; exact (exp_pos _).ne',
    hrew ▸ (continuous_const.add continuous_id).integrableOn_Icc,
    by rw [meanLogAbsGrad_exp_add_Icc_zero_one]; linarith⟩

/-! ### Functional Orthogonality and Uniform-Measure Covariance -/

/-- Conditional expectation
`E_{X | Z = z}[log |g_z'(X)|] = ∫_{X_supp z} log |g_z'(x)| f_X(x | z) dx`
of the log-absolute gradient of `g z` under the conditional exposure density `f_X · z`. -/
def expectedLogAbsGrad {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : ℝ := ∫ x in X_supp z, log |deriv (g z) x| * f_X x z
theorem expectedLogAbsGrad_def {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) :
    expectedLogAbsGrad g f_X X_supp z = ∫ x in X_supp z, log |deriv (g z) x| * f_X x z := rfl
@[simp, grind =] theorem expectedLogAbsGrad_apply {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) :
    expectedLogAbsGrad g f_X X_supp z = ∫ x in X_supp z, log |deriv (g z) x| * f_X x z := rfl

/-- Functional orthogonality between the conditional exposure density `f_X(· | z)` and the
log-gradient dynamics `log |g_z'|` on `X_supp z`:
`∫_{X_supp z} log |g_z'(x)| f_X(x | z) dx = |X_supp z|⁻¹ ∫_{X_supp z} log |g_z'(x)| dx`. -/
def IsFunctionallyOrthogonal {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : Prop :=
  ∫ x in X_supp z, log |deriv (g z) x| * f_X x z =
    (volume.real (X_supp z))⁻¹ * ∫ x in X_supp z, log |deriv (g z) x|
theorem isFunctionallyOrthogonal_def {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : IsFunctionallyOrthogonal g f_X X_supp z ↔
      ∫ x in X_supp z, log |deriv (g z) x| * f_X x z =
        (volume.real (X_supp z))⁻¹ * ∫ x in X_supp z, log |deriv (g z) x| := Iff.rfl
@[simp, grind =] theorem isFunctionallyOrthogonal_iff {Z : Type*} {g : Z → ℝ → ℝ}
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} : IsFunctionallyOrthogonal g f_X X_supp z ↔
      ∫ x in X_supp z, log |deriv (g z) x| * f_X x z =
        (volume.real (X_supp z))⁻¹ * ∫ x in X_supp z, log |deriv (g z) x| := Iff.rfl
/-- Characterization of `IsFunctionallyOrthogonal` as equality between `expectedLogAbsGrad` and
`meanLogAbsGrad`. -/
theorem isFunctionallyOrthogonal_iff_expectedLogAbsGrad_eq {Z : Type*} (g : Z → ℝ → ℝ)
    (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ) (z : Z) :
    IsFunctionallyOrthogonal g f_X X_supp z ↔
      expectedLogAbsGrad g f_X X_supp z = meanLogAbsGrad (X_supp z) (g z) := Iff.rfl
theorem IsFunctionallyOrthogonal.expectedLogAbsGrad_eq {Z : Type*} {g : Z → ℝ → ℝ}
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (horth : IsFunctionallyOrthogonal g f_X X_supp z) :
    expectedLogAbsGrad g f_X X_supp z = meanLogAbsGrad (X_supp z) (g z) := horth
/-- Functional orthogonality holds automatically for every generating function `g` whenever the
conditional exposure density `f_X(· | z)` is constant equal to `(volume.real (X_supp z))⁻¹` on
`X_supp z`. -/
theorem isFunctionallyOrthogonal_of_uniform {Z : Type*} (g : Z → ℝ → ℝ) {f_X : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hmeas : MeasurableSet (X_supp z))
    (hunif : ∀ x ∈ X_supp z, f_X x z = (volume.real (X_supp z))⁻¹) :
    IsFunctionallyOrthogonal g f_X X_supp z := by
  rw [isFunctionallyOrthogonal_def,
    setIntegral_congr_fun hmeas (fun x hx ↦ by rw [hunif x hx, mul_comm]), integral_const_mul]
/-- Functional orthogonality holds automatically under `uniformCondDensity (a z) (b z)` on
`Set.Icc (a z) (b z)` (`a z < b z`) for any generating function `g`. -/
theorem isFunctionallyOrthogonal_of_uniformCondDensity {Z : Type*} (g : Z → ℝ → ℝ)
    {a b : Z → ℝ} (z : Z) (hab : a z < b z) :
    IsFunctionallyOrthogonal g (fun x w ↦ uniformCondDensity (a w) (b w) x)
      (fun w ↦ Set.Icc (a w) (b w)) z :=
  isFunctionallyOrthogonal_of_uniform g measurableSet_Icc fun x hx ↦ by
    rw [uniformCondDensity_of_mem hab hx, Real.volume_real_Icc_of_le hab.le]
/-- Functional orthogonality holds automatically when `X | Z = z ~ U(0, 1)` on `[0, 1]`. -/
theorem isFunctionallyOrthogonal_of_uniform_Icc_zero_one {Z : Type*} (g : Z → ℝ → ℝ) (z : Z) :
    IsFunctionallyOrthogonal g (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1) z :=
  isFunctionallyOrthogonal_of_uniformCondDensity g (a := fun _ ↦ 0) (b := fun _ ↦ 1) z zero_lt_one
/-- Functional orthogonality holds automatically for any affine generating function
`g z x = c z * x + d z` under any conditional probability density `f_X` on `X_supp z` with
`0 < volume.real (X_supp z)`. -/
theorem isFunctionallyOrthogonal_of_affine {Z : Type*} (c d : Z → ℝ) {f_X : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f_X X_supp z)
    (hvol : 0 < volume.real (X_supp z)) :
    IsFunctionallyOrthogonal (fun w x ↦ c w * x + d w) f_X X_supp z := by
  rw [isFunctionallyOrthogonal_iff_expectedLogAbsGrad_eq, expectedLogAbsGrad_def,
    meanLogAbsGrad_affine hvol]
  simp_rw [deriv_affine, integral_const_mul, hf.setIntegral_eq_one, mul_one]

/-- Non-uniform `Beta(2, 2)` conditional probability density `6 * x * (1 - x)` on `[0, 1]`. -/
def beta22Density (x : ℝ) : ℝ := if x ∈ Set.Icc (0 : ℝ) 1 then 6 * x * (1 - x) else 0
theorem beta22Density_def (x : ℝ) :
    beta22Density x = if x ∈ Set.Icc (0 : ℝ) 1 then 6 * x * (1 - x) else 0 := rfl
@[simp, grind =] theorem beta22Density_apply (x : ℝ) :
    beta22Density x = if x ∈ Set.Icc (0 : ℝ) 1 then 6 * x * (1 - x) else 0 := rfl
theorem beta22Density_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    beta22Density x = 6 * x * (1 - x) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem beta22Density_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    beta22Density x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
/-- `beta22Density` is genuinely non-uniform on `[0, 1]`: its value at `1 / 2` is `3 / 2 ≠ 1`. -/
theorem beta22Density_half_ne_uniform :
    beta22Density (1 / 2 : ℝ) = 3 / 2 ∧
      beta22Density (1 / 2 : ℝ) ≠ uniformCondDensity 0 1 (1 / 2 : ℝ) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [beta22Density_of_mem hmem, uniformCondDensity_of_mem zero_lt_one hmem]
  constructor <;> norm_num
private lemma setIntegral_beta22Density_eq_one : ∫ x in Set.Icc (0 : ℝ) 1, beta22Density x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ beta22Density_of_mem hx),
    setIntegral_Icc_zero_one_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2) using 1
    push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ 6 * x * (1 - x)) volume 0 1 :=
    ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
private lemma setIntegral_mul_beta22Density_eq_half :
    ∫ x in Set.Icc (0 : ℝ) 1, x * beta22Density x = 1 / 2 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ by rw [beta22Density_of_mem hx]),
    setIntegral_Icc_zero_one_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 - (3 / 2 : ℝ) * t ^ 4)
        (x * (6 * x * (1 - x))) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 3 x).const_mul 2).sub
      ((hasDerivAt_pow 4 x).const_mul (3 / 2 : ℝ)) using 1
    push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (6 * x * (1 - x))) volume 0 1 :=
    (continuous_id.mul ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
/-- The non-uniform `Beta(2, 2)` density `beta22Density` satisfies `IsCondDensityOn` on `[0, 1]`. -/
theorem isCondDensityOn_beta22Density {Z : Type*} (z : Z) :
    IsCondDensityOn (fun x _ ↦ beta22Density x) (fun _ ↦ Set.Icc 0 1) z := by
  have hind : beta22Density = (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ 6 * x * (1 - x)) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [beta22Density_of_mem hx, Set.indicator_of_mem hx]
    · rw [beta22Density_of_notMem hx, Set.indicator_of_notMem hx]
  refine ⟨measurableSet_Icc, fun x ↦ ?_, fun x hx ↦ beta22Density_of_notMem hx, ?_,
    setIntegral_beta22Density_eq_one⟩
  · dsimp only; rw [beta22Density_def]; split_ifs with hx
    · nlinarith [hx.1, hx.2]
    · exact le_rfl
  · dsimp only; rw [hind, integrable_indicator_iff measurableSet_Icc]
    exact ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).integrableOn_Icc
/-- On `Set.Ioo 0 1`, `beta22Density` agrees pointwise with `ProbabilityTheory.betaPDFReal 2 2`. -/
theorem beta22Density_eq_betaPDFReal_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    beta22Density x = ProbabilityTheory.betaPDFReal 2 2 x := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hG2, mul_one]
  have hG4 : Real.Gamma (2 + 2 : ℝ) = 6 := by
    rw [show (2 + 2 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]
    norm_num
  have hbeta : ProbabilityTheory.beta 2 2 = 1 / 6 := by
    rw [ProbabilityTheory.beta, hG2, hG4]
    norm_num
  rw [beta22Density_of_mem ⟨hx.1.le, hx.2.le⟩, ProbabilityTheory.betaPDFReal,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h, hbeta,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  ring
/-- `beta22Density` agrees Lebesgue almost everywhere with `ProbabilityTheory.betaPDFReal 2 2`
(in fact pointwise everywhere on `ℝ`). -/
theorem beta22Density_ae_eq_betaPDFReal :
    beta22Density =ᵐ[volume] ProbabilityTheory.betaPDFReal 2 2 := by
  refine Filter.Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · exact beta22Density_eq_betaPDFReal_of_mem_Ioo hx
  · rw [ProbabilityTheory.betaPDFReal,
      ite_eq_right_iff.mpr fun h : 0 < x ∧ x < 1 ↦ absurd h hx]
    by_cases hcc : x ∈ Set.Icc (0 : ℝ) 1
    · rw [beta22Density_of_mem hcc]
      rcases eq_or_lt_of_le hcc.1 with rfl | hx0
      · ring
      · have hx1 : x = 1 := le_antisymm hcc.2 (not_lt.mp fun hlt ↦ hx ⟨hx0, hlt⟩)
        rw [hx1]; ring
    · exact beta22Density_of_notMem hcc
/-- Weighting Lebesgue measure by `beta22Density` yields `ProbabilityTheory.betaMeasure 2 2`. -/
theorem withDensity_beta22Density_eq_betaMeasure :
    volume.withDensity (fun x ↦ ENNReal.ofReal (beta22Density x)) =
      ProbabilityTheory.betaMeasure 2 2 := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [beta22Density_ae_eq_betaPDFReal] with x hx
  rw [hx]
/-- Non-uniform `Beta(2, 2)` satisfaction of `IsFunctionallyOrthogonal` for nonlinear exponential
generating functions `g z x = exp (a z + b z * x)` (`0 < b z`) on `[0, 1]`. -/
theorem isFunctionallyOrthogonal_exp_beta22Density {Z : Type*} {a b : Z → ℝ} (z : Z)
    (hb : 0 < b z) :
    IsFunctionallyOrthogonal (fun w x ↦ exp (a w + b w * x))
      (fun x _ ↦ beta22Density x) (fun _ ↦ Set.Icc 0 1) z := by
  have hgrad : ∀ x : ℝ, log |deriv (fun t : ℝ ↦ exp (a z + b z * t)) x| =
      (log (b z) + a z) + b z * x := fun x ↦ by
    rw [deriv_exp_linear, abs_of_pos (mul_pos hb (exp_pos _)),
      log_mul hb.ne' (exp_pos _).ne', log_exp]; ring
  rw [isFunctionallyOrthogonal_def]; simp_rw [hgrad]
  have h1 : IntegrableOn (fun _ : ℝ ↦ (log (b z) + a z) * beta22Density _)
      (Set.Icc (0 : ℝ) 1) volume :=
    ((isCondDensityOn_beta22Density z).integrableOn).const_mul (log (b z) + a z)
  have h2 : IntegrableOn (fun x : ℝ ↦ b z * (x * beta22Density x))
      (Set.Icc (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ b z * (x * (6 * x * (1 - x)))) (Set.Icc 0 1) :=
      (continuous_const.mul (continuous_id.mul ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)))).continuousOn
    exact hcont.integrableOn_Icc.congr_fun
      (fun x hx ↦ by rw [beta22Density_of_mem hx]) measurableSet_Icc
  have hrew : (fun x : ℝ ↦ ((log (b z) + a z) + b z * x) * beta22Density x) =
      fun x ↦ (log (b z) + a z) * beta22Density x + b z * (x * beta22Density x) := by ext x; ring
  rw [hrew, integral_add h1 h2, integral_const_mul, integral_const_mul,
    setIntegral_beta22Density_eq_one, setIntegral_mul_beta22Density_eq_half,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul,
    setIntegral_linear_Icc_zero_one]; ring

/-- Unnormalized uniform-measure covariance on `X_supp z` between the log-gradient mechanism
`log |g_z'(x)|` and the conditional exposure density `f_X(x | z)`:
`(∫_{X_supp z} log |g_z'(x)| f_X(x | z) dx) -
  |X_supp z|⁻¹ (∫_{X_supp z} log |g_z'(x)| dx) (∫_{X_supp z} f_X(x | z) dx)`. -/
def uniformMechDensityCov {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : ℝ :=
  (∫ x in X_supp z, log |deriv (g z) x| * f_X x z) -
    (volume.real (X_supp z))⁻¹ * (∫ x in X_supp z, log |deriv (g z) x|) * ∫ x in X_supp z, f_X x z
theorem uniformMechDensityCov_def {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : uniformMechDensityCov g f_X X_supp z =
      (∫ x in X_supp z, log |deriv (g z) x| * f_X x z) -
        (volume.real (X_supp z))⁻¹ * (∫ x in X_supp z, log |deriv (g z) x|) *
          ∫ x in X_supp z, f_X x z := rfl
@[simp, grind =] theorem uniformMechDensityCov_apply {Z : Type*} (g : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (z : Z) : uniformMechDensityCov g f_X X_supp z =
      (∫ x in X_supp z, log |deriv (g z) x| * f_X x z) -
        (volume.real (X_supp z))⁻¹ * (∫ x in X_supp z, log |deriv (g z) x|) *
          ∫ x in X_supp z, f_X x z := rfl
/-- For a valid conditional density (`∫_{X_supp z} f_X(x | z) dx = 1`), `uniformMechDensityCov`
simplifies to `expectedLogAbsGrad g f_X X_supp z - meanLogAbsGrad (X_supp z) (g z)`. -/
theorem IsCondDensityOn.uniformMechDensityCov_eq_sub {Z : Type*} {f_X : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f_X X_supp z) (g : Z → ℝ → ℝ) :
    uniformMechDensityCov g f_X X_supp z =
      expectedLogAbsGrad g f_X X_supp z - meanLogAbsGrad (X_supp z) (g z) := by
  rw [uniformMechDensityCov_def, hf.setIntegral_eq_one, mul_one, expectedLogAbsGrad_def,
    meanLogAbsGrad_def]
/-- Under `IsCondDensityOn f_X X_supp z`, functional orthogonality holds if and only if the
uniform-measure covariance `uniformMechDensityCov g f_X X_supp z` vanishes. -/
theorem IsCondDensityOn.isFunctionallyOrthogonal_iff_uniformMechDensityCov_eq_zero
    {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z}
    (hf : IsCondDensityOn f_X X_supp z) (g : Z → ℝ → ℝ) :
    IsFunctionallyOrthogonal g f_X X_supp z ↔ uniformMechDensityCov g f_X X_supp z = 0 := by
  rw [hf.uniformMechDensityCov_eq_sub, sub_eq_zero,
    isFunctionallyOrthogonal_iff_expectedLogAbsGrad_eq]

/-! ### Change-of-Variables Differential Entropy Identity and Asymmetry Coefficients -/

/-- Conditional density `f_Y(y | z)` of the outcome `Y = g_z(X)` on `Y_supp z = g_z '' (X_supp z)`
induced by a differentiable injective generating function `g z` with inverse `gInv z` on
`Y_supp z`: `f_X(g_z⁻¹(y) | z) / |g_z'(g_z⁻¹(y))|` for `y ∈ Y_supp z` and `0` outside. -/
def pushforwardCondDensity {Z : Type*} (g gInv : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (Y_supp : Z → Set ℝ) (y : ℝ) (z : Z) : ℝ := by
  classical
  exact if y ∈ Y_supp z then f_X (gInv z y) z / |deriv (g z) (gInv z y)| else 0
theorem pushforwardCondDensity_def {Z : Type*} (g gInv : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (Y_supp : Z → Set ℝ) (y : ℝ) (z : Z) [Decidable (y ∈ Y_supp z)] :
    pushforwardCondDensity g gInv f_X Y_supp y z =
      if y ∈ Y_supp z then f_X (gInv z y) z / |deriv (g z) (gInv z y)| else 0 := by
  unfold pushforwardCondDensity; congr
@[simp, grind =] theorem pushforwardCondDensity_apply {Z : Type*} (g gInv : Z → ℝ → ℝ)
    (f_X : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (y : ℝ) (z : Z) [Decidable (y ∈ Y_supp z)] :
    pushforwardCondDensity g gInv f_X Y_supp y z =
      if y ∈ Y_supp z then f_X (gInv z y) z / |deriv (g z) (gInv z y)| else 0 :=
  pushforwardCondDensity_def g gInv f_X Y_supp y z
theorem pushforwardCondDensity_of_mem {Z : Type*} (g gInv : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (Y_supp : Z → Set ℝ) {y : ℝ} {z : Z} (hy : y ∈ Y_supp z) :
    pushforwardCondDensity g gInv f_X Y_supp y z =
      f_X (gInv z y) z / |deriv (g z) (gInv z y)| := by
  classical rw [pushforwardCondDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
theorem pushforwardCondDensity_of_notMem {Z : Type*} (g gInv : Z → ℝ → ℝ) (f_X : ℝ → Z → ℝ)
    (Y_supp : Z → Set ℝ) {y : ℝ} {z : Z} (hy : y ∉ Y_supp z) :
    pushforwardCondDensity g gInv f_X Y_supp y z = 0 := by
  classical rw [pushforwardCondDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
theorem pushforwardCondDensity_nonneg {Z : Type*} (g gInv : Z → ℝ → ℝ) {f_X : ℝ → Z → ℝ}
    (Y_supp : Z → Set ℝ) {z : Z} (hf : ∀ x, 0 ≤ f_X x z) (y : ℝ) :
    0 ≤ pushforwardCondDensity g gInv f_X Y_supp y z := by
  by_cases hy : y ∈ Y_supp z
  · rw [pushforwardCondDensity_of_mem g gInv f_X Y_supp hy]
    exact div_nonneg (hf _) (abs_nonneg _)
  · rw [pushforwardCondDensity_of_notMem g gInv f_X Y_supp hy]
/-- Under 1D change of variables (`InjOn (g z) (X_supp z)`, `HasDerivWithinAt`, non-vanishing
derivative, and left inverse `gInv z`), `pushforwardCondDensity` is a valid conditional
probability density (`IsCondDensityOn`) on `Y_supp z = g z '' X_supp z`. -/
theorem isCondDensityOn_pushforwardCondDensity {Z : Type*} {g gInv : Z → ℝ → ℝ}
    {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (honz : ∀ x ∈ X_supp z, deriv (g z) x ≠ 0)
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) (hY : Y_supp z = g z '' X_supp z) :
    IsCondDensityOn (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z := by
  have hY_meas : MeasurableSet (Y_supp z) := hY ▸
    hf_X.measurableSet.image_of_continuousOn_injOn
      (fun x hx ↦ (hderiv x hx).continuousWithinAt) hinj
  have hpt : ∀ x ∈ X_supp z,
      |deriv (g z) x| • pushforwardCondDensity g gInv f_X Y_supp (g z x) z = f_X x z := by
    intro x hx; have hmem : g z x ∈ Y_supp z := hY ▸ Set.mem_image_of_mem (g z) hx
    rw [pushforwardCondDensity_of_mem g gInv f_X Y_supp hmem, hinv x hx, smul_eq_mul,
      mul_div_cancel₀ _ (abs_ne_zero.mpr (honz x hx))]
  have hintOn : IntegrableOn (fun y ↦ pushforwardCondDensity g gInv f_X Y_supp y z)
      (Y_supp z) volume := by
    rw [hY, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      hf_X.measurableSet hderiv hinj]
    exact hf_X.integrableOn.congr_fun (fun x hx ↦ (hpt x hx).symm) hf_X.measurableSet
  have hind : (fun y ↦ pushforwardCondDensity g gInv f_X Y_supp y z) =
      (Y_supp z).indicator (fun y ↦ pushforwardCondDensity g gInv f_X Y_supp y z) := by
    ext y; by_cases hy : y ∈ Y_supp z
    · rw [Set.indicator_of_mem hy]
    · rw [pushforwardCondDensity_of_notMem g gInv f_X Y_supp hy, Set.indicator_of_notMem hy]
  refine ⟨hY_meas, pushforwardCondDensity_nonneg g gInv Y_supp hf_X.nonneg,
    fun y hy ↦ pushforwardCondDensity_of_notMem g gInv f_X Y_supp hy,
    by rw [hind, integrable_indicator_iff hY_meas]; exact hintOn, ?_⟩
  rw [hY, MeasureTheory.integral_image_eq_integral_abs_deriv_smul hf_X.measurableSet hderiv hinj,
    setIntegral_congr_fun hf_X.measurableSet hpt, hf_X.setIntegral_eq_one]

/-- **Change-of-variables differential entropy identity**: for `Y = g_z(X)` with injective
differentiable generating function `g z` on `X_supp z`,
`H(Y | Z = z) = H(X | Z = z) + E_{X | Z = z}[log |g_z'(X)|]`. -/
theorem condDiffEntropy_pushforwardCondDensity_eq {Z : Type*} {g gInv : Z → ℝ → ℝ}
    {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (honz : ∀ x ∈ X_supp z, deriv (g z) x ≠ 0)
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume) :
    condDiffEntropy (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z =
      condDiffEntropy f_X X_supp z + expectedLogAbsGrad g f_X X_supp z := by
  rw [condDiffEntropy_def, condDiffEntropy_def, expectedLogAbsGrad_def, hY,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul hf_X.measurableSet hderiv hinj]
  have hpt : ∀ x ∈ X_supp z,
      |deriv (g z) x| • (-log (pushforwardCondDensity g gInv f_X Y_supp (g z x) z) *
        pushforwardCondDensity g gInv f_X Y_supp (g z x) z) =
        -log (f_X x z) * f_X x z + log |deriv (g z) x| * f_X x z := fun x hx ↦ by
    have hmem : g z x ∈ Y_supp z := hY ▸ Set.mem_image_of_mem (g z) hx
    have hdz : |deriv (g z) x| ≠ 0 := abs_ne_zero.mpr (honz x hx)
    rw [pushforwardCondDensity_of_mem g gInv f_X Y_supp hmem, hinv x hx, smul_eq_mul]
    by_cases hfx : f_X x z = 0
    · simp [hfx]
    · rw [log_div hfx hdz]; field_simp [hdz]; ring
  rw [setIntegral_congr_fun hf_X.measurableSet hpt, integral_add hent_int hgrad_int]
/-- Under functional orthogonality (`IsFunctionallyOrthogonal g f_X X_supp z`) on a positive-volume
support `X_supp z` with integrable `log |g_z'|`, the conditional differential entropy of
`Y = g_z(X)` decomposes as
`H(Y | Z = z) = H(X | Z = z) + |X_supp z|⁻¹ ∫_{X_supp z} log |g_z'(x)| dx`. -/
theorem condDiffEntropy_pushforwardCondDensity_eq_add_meanLogAbsGrad
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (honz : ∀ x ∈ X_supp z, deriv (g z) x ≠ 0)
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z)
    (hvol : 0 < volume.real (X_supp z))
    (hlog_grad : IntegrableOn (fun x ↦ log |deriv (g z) x|) (X_supp z) volume) :
    condDiffEntropy (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z =
      condDiffEntropy f_X X_supp z + meanLogAbsGrad (X_supp z) (g z) := by
  rw [condDiffEntropy_pushforwardCondDensity_eq hf_X hderiv hinj honz hinv hY hent_int hgrad_int]
  refine congrArg (condDiffEntropy f_X X_supp z + ·) ?_
  have hfin : volume (X_supp z) ≠ ⊤ := fun htop ↦ by simp [Measure.real, htop] at hvol
  set u : ℝ := (volume.real (X_supp z))⁻¹
  set m : ℝ := meanLogAbsGrad (X_supp z) (g z)
  have huL : IntegrableOn (fun x ↦ u * log |deriv (g z) x|) (X_supp z) volume :=
    hlog_grad.const_mul u
  have hum : IntegrableOn (fun _ : ℝ ↦ u * m) (X_supp z) volume := integrableOn_const hfin
  have hdiff1 : IntegrableOn
      (fun x ↦ log |deriv (g z) x| * f_X x z - u * log |deriv (g z) x|) (X_supp z) volume :=
    hgrad_int.sub huL
  have hdiff2 : IntegrableOn (fun x ↦ u * log |deriv (g z) x| - u * m) (X_supp z) volume :=
    huL.sub hum
  have hsum1 : IntegrableOn
      (fun x ↦ u * m + (log |deriv (g z) x| * f_X x z - u * log |deriv (g z) x|))
      (X_supp z) volume :=
    hum.add hdiff1
  have hrew : (fun x ↦ log |deriv (g z) x| * f_X x z) = fun x ↦
      (u * m + (log |deriv (g z) x| * f_X x z - u * log |deriv (g z) x|)) +
        (u * log |deriv (g z) x| - u * m) := by ext x; ring
  have hu_mul : u * volume.real (X_supp z) = 1 := inv_mul_cancel₀ hvol.ne'
  rw [expectedLogAbsGrad_def, hrew, integral_add hsum1 hdiff2, integral_add hum hdiff1,
    integral_sub hgrad_int huL, integral_sub huL hum, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul, ← mul_assoc, hu_mul, one_mul]
  have horth' : (∫ x in X_supp z, log |deriv (g z) x| * f_X x z) = m := horth.expectedLogAbsGrad_eq
  have hm : u * (∫ x in X_supp z, log |deriv (g z) x|) = m := rfl
  rw [horth', hm, sub_self, add_zero, add_zero]

/-- Pointwise conditional entropy asymmetry `H(X | Z = z) - H(Y | Z = z)` at covariate value
`z : Z`. -/
def pointwiseCondAsymmetry {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (z : Z) : ℝ :=
  condDiffEntropy f_X X_supp z - condDiffEntropy f_Y Y_supp z
theorem pointwiseCondAsymmetry_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (z : Z) :
    pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z =
      condDiffEntropy f_X X_supp z - condDiffEntropy f_Y Y_supp z := rfl
@[simp, grind =] theorem pointwiseCondAsymmetry_apply {Z : Type*} (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (z : Z) :
    pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z =
      condDiffEntropy f_X X_supp z - condDiffEntropy f_Y Y_supp z := rfl
/-- Conditional asymmetry coefficient `C_{X → Y | Z} = inf_{z ∈ Z_supp} (H(X | z) - H(Y | z))`
for contracting generating mechanisms. -/
def condAsymmetryCoeff {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : ℝ :=
  sInf (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp)
theorem condAsymmetryCoeff_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp =
      sInf (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp) := rfl
@[simp, grind =] theorem condAsymmetryCoeff_apply {Z : Type*} (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp =
      sInf (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp) := rfl
/-- Dual conditional asymmetry coefficient
`C*_{X → Y | Z} = sup_{z ∈ Z_supp} (H(X | z) - H(Y | z))` for expanding generating mechanisms. -/
def condAsymmetryCoeffStar {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : ℝ :=
  sSup (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp)
theorem condAsymmetryCoeffStar_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp =
      sSup (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp) := rfl
@[simp, grind =] theorem condAsymmetryCoeffStar_apply {Z : Type*} (f_X : ℝ → Z → ℝ)
    (X_supp : Z → Set ℝ) (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp =
      sSup (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp) := rfl
/-- Under 1D change of variables, the pointwise conditional asymmetry equals
`-expectedLogAbsGrad g f_X X_supp z`. -/
theorem pointwiseCondAsymmetry_pushforward_eq_neg_expectedLogAbsGrad
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (honz : ∀ x ∈ X_supp z, deriv (g z) x ≠ 0)
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume) :
    pointwiseCondAsymmetry f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z =
      -expectedLogAbsGrad g f_X X_supp z := by
  rw [pointwiseCondAsymmetry_def,
    condDiffEntropy_pushforwardCondDensity_eq hf_X hderiv hinj honz hinv hY hent_int hgrad_int,
    sub_add_cancel_left]
/-- Under 1D change of variables and functional orthogonality on a positive-volume support
`X_supp z` with integrable `log |g_z'|`, the pointwise conditional asymmetry equals
`-meanLogAbsGrad (X_supp z) (g z)`. -/
theorem pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (honz : ∀ x ∈ X_supp z, deriv (g z) x ≠ 0)
    (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x) (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z)
    (hvol : 0 < volume.real (X_supp z))
    (hlog_grad : IntegrableOn (fun x ↦ log |deriv (g z) x|) (X_supp z) volume) :
    pointwiseCondAsymmetry f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z =
      -meanLogAbsGrad (X_supp z) (g z) := by
  rw [pointwiseCondAsymmetry_def,
    condDiffEntropy_pushforwardCondDensity_eq_add_meanLogAbsGrad
      hf_X hderiv hinj honz hinv hY hent_int hgrad_int horth hvol hlog_grad,
    sub_add_cancel_left]
/-- For a contracting generating function `g z` (`IsContractingGF (X_supp z) (g z)`) satisfying
functional orthogonality, the pointwise conditional asymmetry `H(X | z) - H(Y | z)` is strictly
positive (`H(Y | z) < H(X | z)`). -/
theorem pointwiseCondAsymmetry_pushforward_pos_of_isContractingGF
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x)
    (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z) (hcont : IsContractingGF (X_supp z) (g z)) :
    0 < pointwiseCondAsymmetry f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z := by
  rw [pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    hf_X hderiv hinj (fun _ hx ↦ hcont.deriv_ne_zero hx) hinv hY hent_int hgrad_int horth
    hcont.measureReal_pos hcont.integrableOn_log_abs_deriv, neg_pos]
  exact hcont.meanLogAbsGrad_neg
/-- For an expanding generating function `g z` (`IsExpandingGF (X_supp z) (g z)`) satisfying
functional orthogonality, the pointwise conditional asymmetry `H(X | z) - H(Y | z)` is strictly
negative (`H(X | z) < H(Y | z)`). -/
theorem pointwiseCondAsymmetry_pushforward_neg_of_isExpandingGF
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x)
    (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z) (hexp : IsExpandingGF (X_supp z) (g z)) :
    pointwiseCondAsymmetry f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z < 0 := by
  rw [pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    hf_X hderiv hinj (fun _ hx ↦ hexp.deriv_ne_zero hx) hinv hY hent_int hgrad_int horth
    hexp.measureReal_pos hexp.integrableOn_log_abs_deriv, neg_lt_zero]
  exact hexp.meanLogAbsGrad_pos

/-- Null hypothesis `H₀ : C_{X → Y | Z} ≤ 0` for contracting conditional generative mappings. -/
def ContractingNullHyp {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : Prop :=
  condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp ≤ 0
theorem contractingNullHyp_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ContractingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp ≤ 0 := Iff.rfl
@[simp, grind =] theorem contractingNullHyp_iff {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} :
    ContractingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp ≤ 0 := Iff.rfl
/-- Alternative hypothesis `H₁ : C_{X → Y | Z} > 0` confirming the causal pathway `X → Y | Z`
for contracting conditional generative mappings. -/
def ContractingAltHyp {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : Prop :=
  0 < condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp
theorem contractingAltHyp_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ContractingAltHyp f_X X_supp f_Y Y_supp Z_supp ↔
      0 < condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp := Iff.rfl
@[simp, grind =] theorem contractingAltHyp_iff {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} :
    ContractingAltHyp f_X X_supp f_Y Y_supp Z_supp ↔
      0 < condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp := Iff.rfl
/-- Complementarity between `ContractingNullHyp` and `ContractingAltHyp`. -/
theorem not_contractingNullHyp_iff {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ¬ ContractingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      ContractingAltHyp f_X X_supp f_Y Y_supp Z_supp := not_le
/-- Null hypothesis `H₀ : C*_{X → Y | Z} ≥ 0` for expanding conditional generative mappings. -/
def ExpandingNullHyp {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : Prop :=
  0 ≤ condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp
theorem expandingNullHyp_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ExpandingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      0 ≤ condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp := Iff.rfl
@[simp, grind =] theorem expandingNullHyp_iff {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} :
    ExpandingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      0 ≤ condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp := Iff.rfl
/-- Alternative hypothesis `H₁ : C*_{X → Y | Z} < 0` confirming the causal pathway `X → Y | Z`
for expanding conditional generative mappings. -/
def ExpandingAltHyp {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) : Prop :=
  condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp < 0
theorem expandingAltHyp_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp ↔
      condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp < 0 := Iff.rfl
@[simp, grind =] theorem expandingAltHyp_iff {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} :
    ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp ↔
      condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp < 0 := Iff.rfl
/-- Complementarity between `ExpandingNullHyp` and `ExpandingAltHyp`. -/
theorem not_expandingNullHyp_iff {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (Z_supp : Set Z) :
    ¬ ExpandingNullHyp f_X X_supp f_Y Y_supp Z_supp ↔
      ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp := not_le
/-- Population identification of `ContractingAltHyp` (`C_{X → Y | Z} > 0`) under a uniform positive
pointwise asymmetry margin `δ > 0` across `Z_supp`. -/
theorem contractingAltHyp_of_uniform_margin {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} (hZ : Z_supp.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ z ∈ Z_supp, δ ≤ pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z) :
    ContractingAltHyp f_X X_supp f_Y Y_supp Z_supp := by
  rw [contractingAltHyp_def, condAsymmetryCoeff_def]
  refine lt_of_lt_of_le hδ (le_csInf (hZ.image _) ?_)
  rintro _ ⟨z, hz, rfl⟩; exact hmargin z hz
/-- Population identification of `ContractingAltHyp` (`C_{X → Y | Z} > 0`) on a nonempty compact
covariate support `Z_supp` when `pointwiseCondAsymmetry` is continuous and strictly positive on
`Z_supp`. -/
theorem contractingAltHyp_of_isCompact {Z : Type*} [TopologicalSpace Z]
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} (hcomp : IsCompact Z_supp) (hZ : Z_supp.Nonempty)
    (hcont : ContinuousOn (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp) Z_supp)
    (hpos : ∀ z ∈ Z_supp, 0 < pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z) :
    ContractingAltHyp f_X X_supp f_Y Y_supp Z_supp := by
  rw [contractingAltHyp_def, condAsymmetryCoeff_def]
  obtain ⟨z, hz, hmin⟩ := (hcomp.image_of_continuousOn hcont).sInf_mem (hZ.image _)
  rw [← hmin]; exact hpos z hz
/-- Population identification of `ExpandingAltHyp` (`C*_{X → Y | Z} < 0`) under a uniform negative
pointwise asymmetry margin `-δ < 0` across `Z_supp`. -/
theorem expandingAltHyp_of_uniform_margin {Z : Type*} {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {Z_supp : Set Z} (hZ : Z_supp.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ z ∈ Z_supp, pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z ≤ -δ) :
    ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp := by
  rw [expandingAltHyp_def, condAsymmetryCoeffStar_def]
  refine lt_of_le_of_lt (csSup_le (hZ.image _) ?_) (neg_lt_zero.mpr hδ)
  rintro _ ⟨z, hz, rfl⟩; exact hmargin z hz
/-- Population identification of `ExpandingAltHyp` (`C*_{X → Y | Z} < 0`) on a nonempty compact
covariate support `Z_supp` when `pointwiseCondAsymmetry` is continuous and strictly negative on
`Z_supp`. -/
theorem expandingAltHyp_of_isCompact {Z : Type*} [TopologicalSpace Z]
    {f_X : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} (hcomp : IsCompact Z_supp) (hZ : Z_supp.Nonempty)
    (hcont : ContinuousOn (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp) Z_supp)
    (hneg : ∀ z ∈ Z_supp, pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z < 0) :
    ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp := by
  rw [expandingAltHyp_def, condAsymmetryCoeffStar_def]
  obtain ⟨z, hz, hmax⟩ := (hcomp.image_of_continuousOn hcont).sSup_mem (hZ.image _)
  rw [← hmax]; exact hneg z hz

end Papers.arxiv_2502_10317
