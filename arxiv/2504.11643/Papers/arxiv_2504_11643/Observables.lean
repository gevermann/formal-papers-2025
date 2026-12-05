module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import Papers.arxiv_2504_11643.MatrixDMD
public import Papers.arxiv_2504_11643.RandomDynamicalSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Distributional Observables, Invariant Subspaces, Variance Prediction, and SKO Lifting

This module formalizes under standard Lean axioms the observable hierarchy of the Distributional
Koopman Operator (DKO), its affine and spectral properties, variance observables, and the exact
relationship between the DKO and the Stochastic Koopman Operator (SKO) in Oprea, Townsend, and Yang
(`arXiv:2504.11643`).

## Main declarations

* `Papers.arxiv_2504_11643.linearObservable`, `linearObservable_injective`,
  `linearObservable_convexComb`, `linearObservable_convexComb_real`: linear expectation observables
  $\pi \mapsto \int_M \hat{h}(x)\,d\pi(x)$ over `RCLike 𝕜`, Dirac point-mass recovery, injectivity,
  and convex-combination affinity on `ProbabilityMeasure M`.
* `Papers.arxiv_2504_11643.linearDKOObservable`, `linearDKOObservableLM`,
  `norm_linearDKOObservable`: isometric linear embedding of bounded continuous state observables
  `M →ᵇ ℝ` into `DKOObservable M`.
* `Papers.arxiv_2504_11643.H1Meas`, `Papers.arxiv_2504_11643.H1Cont`,
  `continuous_linearObservable_iff`: measurable and weakly continuous linear-observable subspaces
  and the exact characterization `Continuous (linearObservable ĥ) ↔ Continuous ĥ` for bounded
  measurable `ĥ`.
* `Papers.arxiv_2504_11643.not_continuous_linearObservable_indicator_Ici`,
  `Papers.arxiv_2504_11643.exists_nonFeller_rds_dkoRaw_not_continuous`,
  `Papers.arxiv_2504_11643.dkoRaw_mapsTo_H1Meas`,
  `Papers.arxiv_2504_11643.dkoFeller_mapsTo_H1Cont`: counterexamples witnessing the necessity of
  continuity of `ĥ` and Feller continuity of `transferOp`, paired with unconditional invariance of
  `H1Meas` under `dkoRaw` and Feller invariance of `H1Cont` under `dkoFeller`.
* `Papers.arxiv_2504_11643.H2Meas`, `Papers.arxiv_2504_11643.H2Cont`,
  `Papers.arxiv_2504_11643.varianceObservableRaw`, `Papers.arxiv_2504_11643.varianceObservable`,
  `dkoRaw_varianceObservable_dirac`, `varianceObservable_sum_mem_span`: quadratic observable
  subspaces, subspace inclusions $H_1 \le H_2$, distributional variance observables, conditional
  variance evolution from Dirac initial laws, and finite-basis quadratic span membership.
* `Papers.arxiv_2504_11643.dkoRaw_linearObservable_dirac`,
  `Papers.arxiv_2504_11643.dkoRaw_linearObservable_eq_integral_sko`,
  `Papers.arxiv_2504_11643.dkoDMDMatrix_dirac`,
  `Papers.arxiv_2504_11643.IsSKOEigenfunction`, `Papers.arxiv_2504_11643.IsDKOEigenfunction`,
  `Papers.arxiv_2504_11643.IsSKOEigenfunction.isDKOEigenfunction_linearObservable`: recovery of
  the SKO and its trajectory DMD matrix from the DKO on Dirac measures, spatial expectation
  duality, and lifting of SKO eigenfunctions to DKO eigenfunctions over `RCLike 𝕜`.

## Source correspondence

* Section 3.2:
  `linearObservable`, `linearObservable_convexComb`, `linearObservable_convexComb_real`,
  `linearDKOObservable`, `H1Meas`, `H1Cont`, `continuous_linearObservable_iff`,
  `dkoRaw_linearObservable_eq`, `dkoRaw_mapsTo_H1Meas`, `dkoFeller_mapsTo_H1Cont`, `H2Meas`,
  `H2Cont`, `H1Meas_le_H2Meas`, `H1Cont_le_H2Cont`, `varianceObservableRaw`, `varianceObservable`.
* Section 3.3 and Section 1 (line 221):
  `dkoRaw_linearObservable_dirac`, `dkoRaw_linearObservable_eq_integral_sko`,
  `dkoPsiMatrix_dirac`, `dkoPhiMatrix_dirac`, `dkoDMDMatrix_dirac`, `IsSKOEigenfunction`,
  `IsDKOEigenfunction`, `IsDKOFellerEigenfunction`,
  `IsSKOEigenfunction.isDKOEigenfunction_linearObservable`,
  `isDKOFellerEigenfunction_linearDKOObservable`.
* Section 6.2.3: `varianceObservableRaw_eq_variance`,
  `varianceObservable_nonneg`, `dkoRaw_varianceObservable_dirac`,
  `varianceObservable_sum_mem_span`, `varianceObservable_sum_mem_span_le`.

## Formalization Notes

* In Section 3.2 (eq. `\eqref{eq:linear}`, lines 385–387) of `arXiv:2504.11643`, $H_1$ is written
  as a subspace of $H = C_b(\mathcal{P}(M))$ spanned by $\pi \mapsto \int_M \hat{h}\,d\pi$ over all
  $\hat{h} \in \mathcal{L}^\infty(M)$. For bounded Borel $\hat{h}$, the map
  $\pi \mapsto \int_M \hat{h}\,d\pi$ is weakly continuous if and only if $\hat{h}$ is continuous
  (`continuous_linearObservable_iff`); in particular, $\hat{h} = \mathbf{1}_{[0, \infty)}$ on
  $\mathbb{R}$ induces a bounded measurable linear functional that is discontinuous on
  $\mathcal{P}(\mathbb{R})$ (`not_continuous_linearObservable_indicator_Ici`).
* In Section 3.2 (`\label{lemma:invariance1}`, lines 395–410) of `arXiv:2504.11643`, the statement
  asserts that $H_1 \subset H$ is always invariant under $\mathcal{D}_t$ without assuming weak
  continuity of $T_t$. On $M = \mathbb{R}^2$, a deterministic Markov RDS with smooth bounded
  $\hat{h}(x_1, x_2) = \arctan(x_1)$ maps $h \in H_1 \cap H$ to a discontinuous function on
  $\mathcal{P}(\mathbb{R}^2)$ (`exists_nonFeller_rds_dkoRaw_not_continuous`). Measurable $H_1$
  invariance holds unconditionally (`dkoRaw_mapsTo_H1Meas`), while continuous $H_1 \subset H$
  invariance holds whenever $T_t$ is weakly continuous (`dkoFeller_mapsTo_H1Cont`).
* In Section 6.2.3 (eq. `\eqref{eq:V}`, lines 865–869) of `arXiv:2504.11643`, the index range is
  written $1 \le i < j \le 9$ ($72$ observables) while the surrounding prose specifies $90$ basis
  observables ($45$ pairs $p_{ij}$ and $45$ pairs $q_{ij}$, i.e. $1 \le i \le j \le 9$ including the
  diagonal terms $i = j$ required to represent individual variances $p_{ii} - q_{ii}$); both the
  full pair family and the upper-triangular $i \le j$ family are formalized in
  `varianceObservable_sum_mem_span` and `varianceObservable_sum_mem_span_le`.
-/

public section

open MeasureTheory Filter Set Topology ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2504_11643

/-! ### 1. Linear DKO Observables and Convex-Combination Affinity -/

section LinearObservable

variable {M 𝕜 : Type*} [MeasurableSpace M] [RCLike 𝕜]

/-- The linear distributional observable $h(\pi) = \int_M \hat{h}(x)\,d\pi(x)$ associated with a
state-space function `ĥ : M → 𝕜`. -/
noncomputable def linearObservable (ĥ : M → 𝕜) (π : ProbabilityMeasure M) : 𝕜 :=
  ∫ x, ĥ x ∂(π : Measure M)

theorem linearObservable_def (ĥ : M → 𝕜) :
    linearObservable ĥ = fun π : ProbabilityMeasure M ↦ ∫ x, ĥ x ∂(π : Measure M) := by rfl

@[simp, grind =]
theorem linearObservable_apply (ĥ : M → 𝕜) (π : ProbabilityMeasure M) :
    linearObservable ĥ π = ∫ x, ĥ x ∂(π : Measure M) := by rfl

@[simp]
private theorem integral_diracProba' {ĥ : M → 𝕜} (hĥ : StronglyMeasurable ĥ) (x : M) :
    ∫ y, ĥ y ∂(diracProba x : Measure M) = ĥ x := by
  have hd : (diracProba x : Measure M) = Measure.dirac x := rfl
  rw [hd, integral_dirac' ĥ x hĥ]

@[simp]
private theorem integral_diracProba [MeasurableSingletonClass M] (ĥ : M → 𝕜) (x : M) :
    ∫ y, ĥ y ∂(diracProba x : Measure M) = ĥ x := by
  have hd : (diracProba x : Measure M) = Measure.dirac x := rfl
  rw [hd, integral_dirac ĥ x]

/-- Evaluating `linearObservable ĥ` at a Dirac probability measure `diracProba x` recovers `ĥ x`
whenever `ĥ` is measurable. -/
@[grind =]
theorem linearObservable_dirac_of_measurable {ĥ : M → 𝕜} (hĥ : Measurable ĥ) (x : M) :
    linearObservable ĥ (diracProba x) = ĥ x := by
  rw [linearObservable_apply, integral_diracProba' hĥ.stronglyMeasurable x]

/-- On any measurable space with measurable singletons, evaluating `linearObservable ĥ` at
`diracProba x` recovers `ĥ x` for every function `ĥ : M → 𝕜`. -/
@[grind =]
theorem linearObservable_dirac [MeasurableSingletonClass M] (ĥ : M → 𝕜) (x : M) :
    linearObservable ĥ (diracProba x) = ĥ x := by
  simp

/-- A constant state-space function induces the corresponding constant distributional observable. -/
@[simp]
theorem linearObservable_const (c : 𝕜) :
    linearObservable (fun _ : M ↦ c) = fun _ : ProbabilityMeasure M ↦ c := by ext π; simp

/-- The zero state-space function induces the zero distributional observable. -/
@[simp]
theorem linearObservable_zero : linearObservable (0 : M → 𝕜) = 0 := by ext π; simp

/-- Scalar-multiplication homogeneity of `linearObservable`. -/
theorem linearObservable_smul (c : 𝕜) (ĥ : M → 𝕜) :
    linearObservable (c • ĥ) = c • linearObservable ĥ := by ext π; exact integral_smul c ĥ

/-- Pointwise scalar-multiplication identity for `linearObservable`. -/
theorem linearObservable_smul_apply (c : 𝕜) (ĥ : M → 𝕜) (π : ProbabilityMeasure M) :
    linearObservable (c • ĥ) π = c * linearObservable ĥ π :=
  congrFun (linearObservable_smul c ĥ) π

/-- Negation commutes with `linearObservable`. -/
theorem linearObservable_neg (ĥ : M → 𝕜) :
    linearObservable (-ĥ) = -linearObservable ĥ := by ext π; exact integral_neg ĥ

/-- Additivity of `linearObservable` on bounded measurable state-space observables. -/
theorem linearObservable_add {ĥ₁ ĥ₂ : M → 𝕜}
    (h₁ : IsBoundedMeasurable ĥ₁) (h₂ : IsBoundedMeasurable ĥ₂) :
    linearObservable (ĥ₁ + ĥ₂) = linearObservable ĥ₁ + linearObservable ĥ₂ := by
  ext π; exact integral_add (h₁.integrable _) (h₂.integrable _)

/-- Subtraction linearity of `linearObservable` on bounded measurable state-space observables. -/
theorem linearObservable_sub {ĥ₁ ĥ₂ : M → 𝕜}
    (h₁ : IsBoundedMeasurable ĥ₁) (h₂ : IsBoundedMeasurable ĥ₂) :
    linearObservable (ĥ₁ - ĥ₂) = linearObservable ĥ₁ - linearObservable ĥ₂ := by
  ext π; exact integral_sub (h₁.integrable _) (h₂.integrable _)

/-- Uniform supremum-norm bound `‖linearObservable ĥ π‖ ≤ C` when `∀ x, ‖ĥ x‖ ≤ C`. -/
theorem norm_linearObservable_le {ĥ : M → 𝕜} {C : ℝ} (hC : ∀ x, ‖ĥ x‖ ≤ C)
    (π : ProbabilityMeasure M) :
    ‖linearObservable ĥ π‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := (π : Measure M))
    (f := ĥ) (C := C) (ae_of_all _ hC)

/-- Two measurable state observables induce the same `linearObservable` if and only if they are
pointwise equal. -/
theorem linearObservable_eq_iff_of_measurable {ĥ₁ ĥ₂ : M → 𝕜}
    (h₁ : Measurable ĥ₁) (h₂ : Measurable ĥ₂) :
    linearObservable ĥ₁ = linearObservable ĥ₂ ↔ ĥ₁ = ĥ₂ := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← linearObservable_dirac_of_measurable h₁ x, ← linearObservable_dirac_of_measurable h₂ x, h]

/-- A nonzero measurable state observable induces a nonzero `linearObservable`. -/
theorem linearObservable_ne_zero_of_measurable_of_ne_zero {ĥ : M → 𝕜}
    (hmeas : Measurable ĥ) (hne : ĥ ≠ 0) :
    linearObservable ĥ ≠ 0 := by
  intro hzero
  apply hne
  exact (linearObservable_eq_iff_of_measurable hmeas measurable_const).mp
    (hzero.trans linearObservable_zero.symm)

/-- Injectivity of `linearObservable` on any measurable space with measurable singletons, proved by
evaluating against Dirac probability measures. -/
theorem linearObservable_injective [MeasurableSingletonClass M] :
    Function.Injective (linearObservable (M := M) (𝕜 := 𝕜)) := by
  intro ĥ₁ ĥ₂ h
  ext x
  simpa only [linearObservable_dirac] using congrFun h (diracProba x)

/-- Equality characterization for `linearObservable` under `[MeasurableSingletonClass M]`. -/
theorem linearObservable_inj [MeasurableSingletonClass M] {ĥ₁ ĥ₂ : M → 𝕜} :
    linearObservable ĥ₁ = linearObservable ĥ₂ ↔ ĥ₁ = ĥ₂ :=
  linearObservable_injective.eq_iff

/-- Under `[MeasurableSingletonClass M]`, any nonzero function `ĥ : M → 𝕜` induces a nonzero
distributional observable `linearObservable ĥ`. -/
theorem linearObservable_ne_zero_of_ne_zero [MeasurableSingletonClass M] {ĥ : M → 𝕜}
    (hne : ĥ ≠ 0) :
    linearObservable ĥ ≠ 0 := by
  intro hzero
  exact hne (linearObservable_injective (hzero.trans linearObservable_zero.symm))

/-- Convex-combination affinity of `linearObservable` with respect to
`ProbabilityMeasure.convexComb` for extended-nonnegative weights summing to `1`. -/
theorem linearObservable_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) {ĥ : M → 𝕜}
    (hĥ : IsBoundedMeasurable ĥ) (π₁ π₂ : ProbabilityMeasure M) :
    linearObservable ĥ (ProbabilityMeasure.convexComb hab π₁ π₂) =
      (a.toReal : 𝕜) * linearObservable ĥ π₁ + (b.toReal : 𝕜) * linearObservable ĥ π₂ := by
  have htop : a + b ≠ ∞ := hab ▸ ENNReal.one_ne_top
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp htop).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp htop).2
  rw [linearObservable_apply, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure ((hĥ.integrable _).smul_measure ha) ((hĥ.integrable _).smul_measure hb),
    integral_smul_measure, integral_smul_measure, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, linearObservable_apply, linearObservable_apply]

/-- Real convex-combination affinity $h(\alpha \pi_1 + (1 - \alpha)\pi_2) = \alpha h(\pi_1) +
(1 - \alpha) h(\pi_2)$ for $\alpha \in [0, 1]$ and bounded measurable `ĥ : M → ℝ`. -/
theorem linearObservable_convexComb_real {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (π₁ π₂ : ProbabilityMeasure M) :
    linearObservable ĥ
      (ProbabilityMeasure.convexComb
        ((ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁)).symm.trans
          ((congrArg ENNReal.ofReal (add_sub_cancel α 1)).trans ENNReal.ofReal_one))
        π₁ π₂) =
      α * linearObservable ĥ π₁ + (1 - α) * linearObservable ĥ π₂ := by
  rw [linearObservable_convexComb _ hĥ]
  simp [ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁)]

end LinearObservable

section LinearDKOObservable

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]

/-- Bundled bounded continuous linear observable on `ProbabilityMeasure M` associated with a
bounded continuous state observable `ĥ : M →ᵇ ℝ`. -/
noncomputable def linearDKOObservable (ĥ : M →ᵇ ℝ) : DKOObservable M :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (linearObservable ĥ)
    (by
      simpa only [linearObservable_def] using
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction ĥ)
    ‖ĥ‖
    (by exact norm_linearObservable_le ĥ.norm_coe_le_norm)

/-- Pointwise evaluation of `linearDKOObservable ĥ` at a probability measure `π`. -/
@[simp, grind =]
theorem linearDKOObservable_apply (ĥ : M →ᵇ ℝ) (π : ProbabilityMeasure M) :
    linearDKOObservable ĥ π = ∫ x, ĥ x ∂(π : Measure M) := by
  rfl

/-- Coercing `linearDKOObservable ĥ` to a function yields `linearObservable ĥ`. -/
theorem coe_linearDKOObservable (ĥ : M →ᵇ ℝ) :
    (linearDKOObservable ĥ : ProbabilityMeasure M → ℝ) = linearObservable ĥ := by
  rfl

/-- Evaluating `linearDKOObservable ĥ` on `diracProba x` recovers `ĥ x`. -/
@[grind =]
theorem linearDKOObservable_dirac (ĥ : M →ᵇ ℝ) (x : M) :
    linearDKOObservable ĥ (diracProba x) = ĥ x :=
  linearObservable_dirac_of_measurable ĥ.continuous.measurable x

/-- `linearDKOObservable` maps the unit constant `1 : M →ᵇ ℝ` to `1 : DKOObservable M`. -/
theorem linearDKOObservable_one :
    linearDKOObservable (1 : M →ᵇ ℝ) = 1 := by
  ext π
  simp

/-- `linearDKOObservable` bundled as an `ℝ`-linear map `(M →ᵇ ℝ) →ₗ[ℝ] DKOObservable M`. -/
noncomputable def linearDKOObservableLM : (M →ᵇ ℝ) →ₗ[ℝ] DKOObservable M where
  toFun := linearDKOObservable
  map_add' ĥ₁ ĥ₂ := by
    ext π
    exact congrFun (linearObservable_add (isBoundedMeasurable_bcf ĥ₁)
      (isBoundedMeasurable_bcf ĥ₂)) π
  map_smul' c ĥ := by
    ext π
    exact congrFun (linearObservable_smul c (ĥ : M → ℝ)) π

/-- Evaluation of `linearDKOObservableLM` agrees with `linearDKOObservable`. -/
@[simp, grind =]
theorem linearDKOObservableLM_apply (ĥ : M →ᵇ ℝ) :
    linearDKOObservableLM ĥ = linearDKOObservable ĥ := by
  rfl

/-- `linearDKOObservable` is injective: distinct bounded continuous state functions induce distinct
DKO observables. -/
theorem linearDKOObservable_injective :
    Function.Injective (linearDKOObservable (M := M)) := by
  intro ĥ₁ ĥ₂ h
  ext x
  rw [← linearDKOObservable_dirac ĥ₁ x, ← linearDKOObservable_dirac ĥ₂ x, h]

/-- `linearDKOObservable` is an isometry for the supremum norms on `M →ᵇ ℝ` and
`DKOObservable M`. -/
@[simp]
theorem norm_linearDKOObservable (ĥ : M →ᵇ ℝ) :
    ‖linearDKOObservable ĥ‖ = ‖ĥ‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg ĥ)).mpr
      (norm_linearObservable_le ĥ.norm_coe_le_norm)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg (linearDKOObservable ĥ))).mpr fun x ↦ ?_
    rw [← linearDKOObservable_dirac ĥ x]
    exact (linearDKOObservable ĥ).norm_coe_le_norm (diracProba x)

end LinearDKOObservable

/-! ### 2. Subspaces $H_1$, Continuity Characterization, Counterexamples, and Invariance -/

section SubspaceH1

/-- The linear-observable subspace $H_1^{\mathrm{meas}}$ of `ProbabilityMeasure M → ℝ` spanned by
integrals of bounded measurable state functions. -/
noncomputable def H1Meas (M : Type*) [MeasurableSpace M] :
    Submodule ℝ (ProbabilityMeasure M → ℝ) :=
  Submodule.span ℝ {h | ∃ ĥ : M → ℝ, IsBoundedMeasurable ĥ ∧ h = linearObservable ĥ}

/-- Unfolding identity for `H1Meas`. -/
theorem H1Meas_def (M : Type*) [MeasurableSpace M] :
    H1Meas M =
      Submodule.span ℝ {h | ∃ ĥ : M → ℝ, IsBoundedMeasurable ĥ ∧ h = linearObservable ĥ} := by
  rfl

/-- Because bounded measurable state functions form an `ℝ`-vector space and `linearObservable` is
linear on them, membership in `H1Meas M` is equivalent to being `linearObservable ĥ` for a single
bounded measurable `ĥ : M → ℝ`. -/
@[simp, grind =]
theorem mem_H1Meas_iff {M : Type*} [MeasurableSpace M] {h : ProbabilityMeasure M → ℝ} :
    h ∈ H1Meas M ↔ ∃ ĥ : M → ℝ, IsBoundedMeasurable ĥ ∧ h = linearObservable ĥ := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ Submodule.subset_span hh⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · exact fun _ hx ↦ hx
  · exact ⟨0, IsBoundedMeasurable.zero, linearObservable_zero.symm⟩
  · rintro _ _ _ _ ⟨ĥ₁, h₁, rfl⟩ ⟨ĥ₂, h₂, rfl⟩
    exact ⟨ĥ₁ + ĥ₂, h₁.add h₂, (linearObservable_add h₁ h₂).symm⟩
  · rintro c _ _ ⟨ĥ, hĥ, rfl⟩
    exact ⟨c • ĥ, hĥ.smul c, (linearObservable_smul c ĥ).symm⟩

/-- The weakly continuous linear-observable subspace $H_1 \subseteq H = C_b(\mathcal{P}(M))$
spanned by `Set.range linearDKOObservable`. -/
noncomputable def H1Cont (M : Type*) [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] : Submodule ℝ (DKOObservable M) :=
  Submodule.span ℝ (Set.range linearDKOObservable)

/-- Unfolding identity for `H1Cont`. -/
theorem H1Cont_def (M : Type*) [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] :
    H1Cont M = Submodule.span ℝ (Set.range linearDKOObservable) := by
  rfl

/-- Because `Set.range linearDKOObservable` is already the range of `linearDKOObservableLM`, an
element of `DKOObservable M` lies in `H1Cont M` if and only if it equals `linearDKOObservable ĥ`
for some `ĥ : M →ᵇ ℝ`. -/
@[simp, grind =]
theorem mem_H1Cont_iff {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] {h : DKOObservable M} :
    h ∈ H1Cont M ↔ ∃ ĥ : M →ᵇ ℝ, h = linearDKOObservable ĥ := by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨ĥ, rfl⟩
      exact ⟨ĥ, rfl⟩
    · exact ⟨0, (map_zero linearDKOObservableLM).symm⟩
    · rintro _ _ _ _ ⟨ĥ₁, rfl⟩ ⟨ĥ₂, rfl⟩
      exact ⟨ĥ₁ + ĥ₂, (map_add linearDKOObservableLM ĥ₁ ĥ₂).symm⟩
    · rintro c _ _ ⟨ĥ, rfl⟩
      exact ⟨c • ĥ, (map_smul linearDKOObservableLM c ĥ).symm⟩
  · rintro ⟨ĥ, rfl⟩
    exact Submodule.subset_span ⟨ĥ, rfl⟩

/-- Exact weak-continuity criterion for linear observables: for any bounded measurable function
`ĥ : M → ℝ`, the distributional functional `linearObservable ĥ` is weakly continuous on
`ProbabilityMeasure M` if and only if `ĥ` is continuous on `M`. -/
theorem continuous_linearObservable_iff {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ) :
    Continuous (linearObservable ĥ) ↔ Continuous ĥ := by
  refine ⟨fun hcont ↦ ?_, fun hcont ↦ ?_⟩
  · have hcomp : ĥ = linearObservable ĥ ∘ diracProba :=
      funext fun x ↦ (linearObservable_dirac_of_measurable hĥ.measurable x).symm
    rw [hcomp]
    exact hcont.comp continuous_diracProba
  · obtain ⟨_, C, hC⟩ := (isBoundedMeasurable_iff ĥ).mp hĥ
    let ĥ_bcf : M →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ĥ hcont C hC
    have heq : linearObservable ĥ = (linearDKOObservable ĥ_bcf : ProbabilityMeasure M → ℝ) := rfl
    rw [heq]
    exact (linearDKOObservable ĥ_bcf).continuous

private theorem not_isOpen_Ici_zero_real : ¬ IsOpen (Set.Ici (0 : ℝ)) := by
  intro hopen
  have hmem : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by
    rw [hopen.interior_eq]
    exact Set.mem_Ici.mpr le_rfl
  rw [interior_Ici] at hmem
  exact lt_irrefl (0 : ℝ) hmem

/-- On the Polish smooth state space `ℝ`, the indicator `Set.indicator (Set.Ici 0) 1` is bounded and
Borel measurable, so its linear observable belongs to `H1Meas ℝ`, yet `linearObservable` of that
indicator is not weakly continuous on `ProbabilityMeasure ℝ`. -/
theorem not_continuous_linearObservable_indicator_Ici :
    IsBoundedMeasurable (Set.indicator (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))) ∧
      linearObservable (Set.indicator (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))) ∈ H1Meas ℝ ∧
      ¬ Continuous (linearObservable (Set.indicator (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)))) := by
  let ĥ : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hbm : IsBoundedMeasurable ĥ := by
    rw [isBoundedMeasurable_iff]
    refine ⟨measurable_const.indicator measurableSet_Ici, ⟨1, fun x ↦ ?_⟩⟩
    simp only [ĥ, Set.indicator_apply]
    split_ifs <;> norm_num
  refine ⟨hbm, mem_H1Meas_iff.mpr ⟨ĥ, hbm, rfl⟩, ?_⟩
  rw [continuous_linearObservable_iff hbm]
  intro hcont
  have hpre : ĥ ⁻¹' Set.Ioi (1 / 2 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x
    simp only [ĥ, Set.mem_preimage, Set.indicator_apply, Set.mem_Ioi, Set.mem_Ici]
    split_ifs with hx
    · simp only [hx, iff_true]
      norm_num
    · simp only [hx, iff_false, not_lt]
      norm_num
  exact not_isOpen_Ici_zero_real (hpre ▸ isOpen_Ioi.preimage hcont)

private noncomputable def halfPlaneShearFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 0 ≤ p.2 then (p.1 + t, p.2) else p

private theorem measurable_halfPlaneShearFlow :
    Measurable (Function.uncurry halfPlaneShearFlow) := by
  refine Measurable.ite
    (measurableSet_Ici.preimage (measurable_snd.comp measurable_snd))
    (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
    measurable_snd

private theorem halfPlaneShearFlow_zero (p : ℝ × ℝ) : halfPlaneShearFlow 0 p = p := by
  simp only [halfPlaneShearFlow]
  split_ifs <;> simp

private theorem halfPlaneShearFlow_add (t s : ℝ) (p : ℝ × ℝ) :
    halfPlaneShearFlow (t + s) p = halfPlaneShearFlow t (halfPlaneShearFlow s p) := by
  by_cases hp : 0 ≤ p.2
  · simp [halfPlaneShearFlow, hp, add_assoc, add_comm t s]
  · simp [halfPlaneShearFlow, hp]

private noncomputable def halfPlaneShearRDS : RandomDynamicalSystem ℝ ℝ (ℝ × ℝ) where
  p := uniformIcc01
  θ _ := id
  Φ t _ p := halfPlaneShearFlow t p
  measurable_θ _ _ := measurable_id
  measurePreserving_θ _ _ := MeasurePreserving.id _
  θ_zero _ := rfl
  θ_add _ _ _ _ _ := rfl
  measurable_Φ :=
    measurable_halfPlaneShearFlow.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  Φ_zero _ p := halfPlaneShearFlow_zero p
  Φ_add _ _ _ _ _ p := halfPlaneShearFlow_add _ _ p

private noncomputable def arctanFirstCoordBCF : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℝ × ℝ ↦ Real.arctan p.1)
    (by exact Real.continuous_arctan.comp continuous_fst)
    (Real.pi / 2)
    (by
      intro p
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan p.1).le, (Real.arctan_lt_pi_div_two p.1).le⟩)

/-- On the Polish smooth state space `ℝ × ℝ` over continuous time `ℝ`, there exist a Markov random
dynamical system `rds` and a smooth bounded continuous linear observable `h ∈ H1Cont (ℝ × ℝ)` such
that `rds.dkoRaw 1 h` is discontinuous on `ProbabilityMeasure (ℝ × ℝ)` (showing that weak
continuity of `transferOp` is required for `H1Cont` invariance inside `DKOObservable`). -/
theorem exists_nonFeller_rds_dkoRaw_not_continuous :
    ∃ (rds : RandomDynamicalSystem ℝ ℝ (ℝ × ℝ)), IsMarkovRDS rds ∧
      ∃ h : DKOObservable (ℝ × ℝ), h ∈ H1Cont (ℝ × ℝ) ∧
        ¬ Continuous (rds.dkoRaw (1 : ℝ) h) := by
  have hmarkov : IsMarkovRDS halfPlaneShearRDS := by
    rw [isMarkovRDS_iff]
    exact fun _ _ p ↦ indepFun_const_right id (halfPlaneShearFlow _ p)
  let h : DKOObservable (ℝ × ℝ) := linearDKOObservable arctanFirstCoordBCF
  refine ⟨halfPlaneShearRDS, hmarkov, h, mem_H1Cont_iff.mpr ⟨arctanFirstCoordBCF, rfl⟩, ?_⟩
  intro hcont
  let slice : ℝ → ℝ := fun y ↦ halfPlaneShearRDS.dkoRaw (1 : ℝ) h (diracProba ((0 : ℝ), y))
  have hslice_cont : Continuous slice :=
    hcont.comp (continuous_diracProba.comp (continuous_const.prodMk continuous_id))
  have hslice_eq (y : ℝ) : slice y = if 0 ≤ y then Real.arctan 1 else 0 := by
    change halfPlaneShearRDS.dkoRaw (1 : ℝ) h (diracProba ((0 : ℝ), y)) = _
    rw [halfPlaneShearRDS.dkoRaw_apply, halfPlaneShearRDS.transferOp_dirac 1 (0, y),
      linearDKOObservable_apply, ProbabilityMeasure.toMeasure_map,
      integral_map (halfPlaneShearRDS.measurable_Φ_state 1 (0, y)).aemeasurable
        arctanFirstCoordBCF.continuous.aestronglyMeasurable]
    have hconst (ω : ℝ) :
        arctanFirstCoordBCF (halfPlaneShearRDS.Φ 1 ω (0, y)) =
          if 0 ≤ y then Real.arctan 1 else 0 := by
      change Real.arctan (halfPlaneShearFlow 1 (0, y)).1 = _
      by_cases hy : 0 ≤ y <;> simp [halfPlaneShearFlow, hy]
    simp_rw [hconst]
    simp
  have hpre : slice ⁻¹' Set.Ioi (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext y
    rw [Set.mem_preimage, hslice_eq y, Set.mem_Ioi, Set.mem_Ici]
    split_ifs with hy
    · simp [hy, Real.pi_pos]
    · simp [hy]
  exact not_isOpen_Ici_zero_real (hpre ▸ isOpen_Ioi.preimage hslice_cont)

section InvarianceH1

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M) (t : T)

/-- Duality identity $\mathcal{D}_t(\mathrm{linearObservable}\,\hat{h}) =
\mathrm{linearObservable}(\mathcal{S}_t \hat{h})$ for bounded measurable state observables over
`RCLike 𝕜`. -/
theorem dkoRaw_linearObservable_eq {𝕜 : Type*} [RCLike 𝕜] {ĥ : M → 𝕜}
    (hĥ : IsBoundedMeasurable ĥ) :
    rds.dkoRaw t (linearObservable ĥ) = linearObservable (rds.sko t ĥ) := by
  ext π
  rw [rds.dkoRaw_apply, linearObservable_apply, linearObservable_apply,
    rds.integral_transferOp_eq_integral_sko t hĥ π]

/-- Supremum-norm contraction bound `‖rds.dkoRaw t (linearObservable ĥ) π‖ ≤ C` whenever
`∀ x, ‖ĥ x‖ ≤ C` and `ĥ` is bounded measurable. -/
theorem norm_dkoRaw_linearObservable_le {𝕜 : Type*} [RCLike 𝕜] {ĥ : M → 𝕜}
    (hĥ : IsBoundedMeasurable ĥ) {C : ℝ} (hC : ∀ x, ‖ĥ x‖ ≤ C) (π : ProbabilityMeasure M) :
    ‖rds.dkoRaw t (linearObservable ĥ) π‖ ≤ C := by
  rw [dkoRaw_linearObservable_eq rds t hĥ]
  exact norm_linearObservable_le (rds.norm_sko_le t hC) π

/-- Unconditional invariance of the measurable linear-observable subspace `H1Meas M` under
`rds.dkoRaw t` for every random dynamical system `rds` and time `t`. -/
theorem dkoRaw_mapsTo_H1Meas {h : ProbabilityMeasure M → ℝ} (hh : h ∈ H1Meas M) :
    rds.dkoRaw t h ∈ H1Meas M := by
  rcases mem_H1Meas_iff.mp hh with ⟨ĥ, hĥ, rfl⟩
  exact mem_H1Meas_iff.mpr ⟨rds.sko t ĥ, rds.isBoundedMeasurable_sko t hĥ,
    dkoRaw_linearObservable_eq rds t hĥ⟩

private theorem dkoFeller_linearDKOObservable_coe [TopologicalSpace M] [OpensMeasurableSpace M]
    (ht : Continuous (rds.transferOp t)) (ĥ : M →ᵇ ℝ) :
    (rds.dkoFeller t ht (linearDKOObservable ĥ) : ProbabilityMeasure M → ℝ) =
      rds.dkoRaw t (linearObservable (ĥ : M → ℝ)) := by
  rw [rds.coe_dkoFeller, coe_linearDKOObservable]

/-- Whenever `rds.transferOp t` is weakly continuous (Feller), `rds.sko t` maps every bounded
continuous function `ĥ : M →ᵇ ℝ` to a continuous function on `M`. -/
theorem continuous_sko_of_continuous_transferOp [TopologicalSpace M] [OpensMeasurableSpace M]
    (ht : Continuous (rds.transferOp t)) (ĥ : M →ᵇ ℝ) :
    Continuous (rds.sko t (ĥ : M → ℝ)) := by
  have hbm_sko : IsBoundedMeasurable (rds.sko t (ĥ : M → ℝ)) :=
    rds.isBoundedMeasurable_sko t (isBoundedMeasurable_bcf ĥ)
  rw [← continuous_linearObservable_iff hbm_sko]
  have heq : linearObservable (rds.sko t (ĥ : M → ℝ)) =
      (rds.dkoFeller t ht (linearDKOObservable ĥ) : ProbabilityMeasure M → ℝ) := by
    rw [dkoFeller_linearDKOObservable_coe,
      dkoRaw_linearObservable_eq rds t (isBoundedMeasurable_bcf ĥ)]
  rw [heq]
  exact (rds.dkoFeller t ht (linearDKOObservable ĥ)).continuous

/-- Feller invariance of the continuous linear-observable subspace `H1Cont M ⊆ DKOObservable M`
under `rds.dkoFeller t ht` whenever `rds.transferOp t` is weakly continuous. -/
theorem dkoFeller_mapsTo_H1Cont [TopologicalSpace M] [OpensMeasurableSpace M]
    (ht : Continuous (rds.transferOp t)) {h : DKOObservable M} (hh : h ∈ H1Cont M) :
    rds.dkoFeller t ht h ∈ H1Cont M := by
  rcases mem_H1Cont_iff.mp hh with ⟨ĥ, rfl⟩
  let ĝ : M →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (rds.sko t (ĥ : M → ℝ))
      (continuous_sko_of_continuous_transferOp rds t ht ĥ)
      ‖ĥ‖
      (rds.norm_sko_le t ĥ.norm_coe_le_norm)
  refine mem_H1Cont_iff.mpr ⟨ĝ, ?_⟩
  ext π
  rw [congrFun (dkoFeller_linearDKOObservable_coe rds t ht ĥ) π,
    dkoRaw_linearObservable_eq rds t (isBoundedMeasurable_bcf ĥ)]
  rfl

end InvarianceH1

end SubspaceH1

/-! ### 3. Quadratic Observables $H_2$ and Distributional Variance Predictions -/

/-- The quadratic-observable subspace $H_2^{\mathrm{meas}}$ of `ProbabilityMeasure M → ℝ` spanned
by products of bounded measurable linear observables. -/
noncomputable def H2Meas (M : Type*) [MeasurableSpace M] :
    Submodule ℝ (ProbabilityMeasure M → ℝ) :=
  Submodule.span ℝ
    {h | ∃ ĥ₁ ĥ₂ : M → ℝ, IsBoundedMeasurable ĥ₁ ∧ IsBoundedMeasurable ĥ₂ ∧
      h = fun π ↦ linearObservable ĥ₁ π * linearObservable ĥ₂ π}

theorem H2Meas_def (M : Type*) [MeasurableSpace M] :
    H2Meas M =
      Submodule.span ℝ
        {h | ∃ ĥ₁ ĥ₂ : M → ℝ, IsBoundedMeasurable ĥ₁ ∧ IsBoundedMeasurable ĥ₂ ∧
          h = fun π ↦ linearObservable ĥ₁ π * linearObservable ĥ₂ π} := by rfl

/-- Any pointwise product of two bounded measurable linear observables belongs to `H2Meas M`. -/
theorem mul_linearObservable_mem_H2Meas {M : Type*} [MeasurableSpace M] {ĥ₁ ĥ₂ : M → ℝ}
    (h₁ : IsBoundedMeasurable ĥ₁) (h₂ : IsBoundedMeasurable ĥ₂) :
    (fun π ↦ linearObservable ĥ₁ π * linearObservable ĥ₂ π) ∈ H2Meas M :=
  Submodule.subset_span ⟨ĥ₁, ĥ₂, h₁, h₂, rfl⟩

/-- Nested subspace inclusion $H_1^{\mathrm{meas}} \le H_2^{\mathrm{meas}}$ obtained by pairing
any linear observable with the constant observable `1`. -/
theorem H1Meas_le_H2Meas (M : Type*) [MeasurableSpace M] : H1Meas M ≤ H2Meas M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ĥ, hĥ, rfl⟩
  have hprod : linearObservable ĥ =
      fun π ↦ linearObservable ĥ π * linearObservable (fun _ : M ↦ (1 : ℝ)) π := by ext π; simp
  rw [hprod]
  exact mul_linearObservable_mem_H2Meas hĥ (IsBoundedMeasurable.const 1)

section SubspaceH2Meas

variable {M : Type*} [MeasurableSpace M]

/-- Unbundled distributional variance observable
$\mathrm{Var}_{\hat{h}}(\pi) = \int_M \hat{h}(x)^2\,d\pi(x) - (\int_M \hat{h}(x)\,d\pi(x))^2$. -/
noncomputable def varianceObservableRaw (ĥ : M → ℝ) (π : ProbabilityMeasure M) : ℝ :=
  linearObservable (fun x ↦ (ĥ x) ^ 2) π - (linearObservable ĥ π) ^ 2

theorem varianceObservableRaw_def (ĥ : M → ℝ) :
    varianceObservableRaw ĥ =
      fun π ↦ linearObservable (fun x ↦ (ĥ x) ^ 2) π - (linearObservable ĥ π) ^ 2 := by rfl

@[simp, grind =]
theorem varianceObservableRaw_apply (ĥ : M → ℝ) (π : ProbabilityMeasure M) :
    varianceObservableRaw ĥ π =
      linearObservable (fun x ↦ (ĥ x) ^ 2) π - (linearObservable ĥ π) ^ 2 := by rfl

/-- For every bounded measurable state function `ĥ : M → ℝ`, `varianceObservableRaw ĥ` belongs to
the quadratic observable subspace `H2Meas M`. -/
theorem varianceObservableRaw_mem_H2Meas {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ) :
    varianceObservableRaw ĥ ∈ H2Meas M := by
  have hsq_eq : (fun x ↦ (ĥ x) ^ 2) = ĥ * ĥ := by ext x; exact sq (ĥ x)
  have hsq_bm : IsBoundedMeasurable (fun x ↦ (ĥ x) ^ 2) := hsq_eq ▸ hĥ.mul hĥ
  have hlin : linearObservable (fun x ↦ (ĥ x) ^ 2) ∈ H2Meas M :=
    H1Meas_le_H2Meas M (mem_H1Meas_iff.mpr ⟨_, hsq_bm, rfl⟩)
  have hquad : (fun π ↦ linearObservable ĥ π * linearObservable ĥ π) ∈ H2Meas M :=
    mul_linearObservable_mem_H2Meas hĥ hĥ
  have hsub : varianceObservableRaw ĥ =
      linearObservable (fun x ↦ (ĥ x) ^ 2) -
        fun π ↦ linearObservable ĥ π * linearObservable ĥ π := by ext π; simp [sq]
  rw [hsub]
  exact Submodule.sub_mem (H2Meas M) hlin hquad

/-- Identification of `varianceObservableRaw ĥ π` with
`ProbabilityTheory.variance ĥ (π : Measure M)` for any bounded measurable `ĥ : M → ℝ`. -/
theorem varianceObservableRaw_eq_variance {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ)
    (π : ProbabilityMeasure M) :
    varianceObservableRaw ĥ π = ProbabilityTheory.variance ĥ (π : Measure M) := by
  have hL2 : MemLp ĥ 2 (π : Measure M) := (hĥ.memLp_top (π : Measure M)).mono_exponent le_top
  rw [ProbabilityTheory.variance_eq_sub hL2, varianceObservableRaw_apply, linearObservable_apply,
    linearObservable_apply]
  rfl

/-- Nonnegativity of `varianceObservableRaw ĥ π` for bounded measurable `ĥ : M → ℝ`. -/
theorem varianceObservableRaw_nonneg {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ)
    (π : ProbabilityMeasure M) :
    0 ≤ varianceObservableRaw ĥ π := by
  rw [varianceObservableRaw_eq_variance hĥ π]
  exact ProbabilityTheory.variance_nonneg ĥ (π : Measure M)

end SubspaceH2Meas

/-- The weakly continuous quadratic-observable subspace $H_2 \subseteq H = C_b(\mathcal{P}(M))$
spanned by pairwise products of `linearDKOObservable` elements. -/
noncomputable def H2Cont (M : Type*) [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] : Submodule ℝ (DKOObservable M) :=
  Submodule.span ℝ {h | ∃ ĥ₁ ĥ₂ : M →ᵇ ℝ, h = linearDKOObservable ĥ₁ * linearDKOObservable ĥ₂}

theorem H2Cont_def (M : Type*) [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M] :
    H2Cont M =
      Submodule.span ℝ
        {h | ∃ ĥ₁ ĥ₂ : M →ᵇ ℝ, h = linearDKOObservable ĥ₁ * linearDKOObservable ĥ₂} := by rfl

/-- Any product `linearDKOObservable ĥ₁ * linearDKOObservable ĥ₂` belongs to `H2Cont M`. -/
theorem mul_linearDKOObservable_mem_H2Cont {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] (ĥ₁ ĥ₂ : M →ᵇ ℝ) :
    linearDKOObservable ĥ₁ * linearDKOObservable ĥ₂ ∈ H2Cont M :=
  Submodule.subset_span ⟨ĥ₁, ĥ₂, rfl⟩

/-- Nested subspace inclusion $H_1 \le H_2$ inside `DKOObservable M`. -/
theorem H1Cont_le_H2Cont (M : Type*) [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] : H1Cont M ≤ H2Cont M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ĥ, rfl⟩
  have hprod : linearDKOObservable ĥ =
      linearDKOObservable ĥ * linearDKOObservable (1 : M →ᵇ ℝ) := by
    rw [linearDKOObservable_one, mul_one]
  rw [hprod]
  exact mul_linearDKOObservable_mem_H2Cont ĥ 1

section SubspaceH2Cont

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]

/-- Bundled weakly continuous distributional variance observable in `DKOObservable M` associated
with `ĥ : M →ᵇ ℝ`. -/
noncomputable def varianceObservable (ĥ : M →ᵇ ℝ) : DKOObservable M :=
  linearDKOObservable (ĥ * ĥ) - linearDKOObservable ĥ * linearDKOObservable ĥ

theorem varianceObservable_def (ĥ : M →ᵇ ℝ) :
    varianceObservable ĥ =
      linearDKOObservable (ĥ * ĥ) - linearDKOObservable ĥ * linearDKOObservable ĥ := by rfl

@[simp, grind =]
theorem varianceObservable_apply (ĥ : M →ᵇ ℝ) (π : ProbabilityMeasure M) :
    varianceObservable ĥ π =
      (∫ x, (ĥ x) ^ 2 ∂(π : Measure M)) - (∫ x, ĥ x ∂(π : Measure M)) ^ 2 := by
  simp [varianceObservable_def, sq]

/-- Coercing `varianceObservable ĥ` to a function agrees with `varianceObservableRaw ĥ`. -/
theorem coe_varianceObservable (ĥ : M →ᵇ ℝ) :
    (varianceObservable ĥ : ProbabilityMeasure M → ℝ) = varianceObservableRaw ĥ := by ext π; simp

/-- For every bounded continuous state function `ĥ : M →ᵇ ℝ`, `varianceObservable ĥ` belongs to
the quadratic DKO observable subspace `H2Cont M`. -/
theorem varianceObservable_mem_H2Cont (ĥ : M →ᵇ ℝ) : varianceObservable ĥ ∈ H2Cont M := by
  rw [varianceObservable_def]
  exact Submodule.sub_mem (H2Cont M)
    (H1Cont_le_H2Cont M (mem_H1Cont_iff.mpr ⟨ĥ * ĥ, rfl⟩))
    (mul_linearDKOObservable_mem_H2Cont ĥ ĥ)

/-- Identification of `varianceObservable ĥ π` with
`ProbabilityTheory.variance ĥ (π : Measure M)`. -/
theorem varianceObservable_eq_variance (ĥ : M →ᵇ ℝ) (π : ProbabilityMeasure M) :
    varianceObservable ĥ π = ProbabilityTheory.variance ĥ (π : Measure M) := by
  rw [congrFun (coe_varianceObservable ĥ) π]
  exact varianceObservableRaw_eq_variance (isBoundedMeasurable_bcf ĥ) π

/-- Nonnegativity of `varianceObservable ĥ π` for every `ĥ : M →ᵇ ℝ` and
`π : ProbabilityMeasure M`. -/
theorem varianceObservable_nonneg (ĥ : M →ᵇ ℝ) (π : ProbabilityMeasure M) :
    0 ≤ varianceObservable ĥ π := by
  rw [varianceObservable_eq_variance ĥ π]
  exact ProbabilityTheory.variance_nonneg ĥ (π : Measure M)

/-- For any finite family `ĥ : Fin r → (M →ᵇ ℝ)` and linear-combination weights `α : Fin r → ℝ`,
the distributional variance of `∑ i, α i • ĥ i` lies in the span of the linear product observables
`linearDKOObservable (ĥ i * ĥ j)` and quadratic product observables
`linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)`. -/
theorem varianceObservable_sum_mem_span {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (α : Fin r → ℝ) :
    varianceObservable (∑ i, α i • ĥ i) ∈
      Submodule.span ℝ
        ({linearDKOObservable (ĥ i * ĥ j) | (i : Fin r) (j : Fin r)} ∪
          {linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j) | (i : Fin r) (j : Fin r)}) := by
  let S : Set (DKOObservable M) :=
    {linearDKOObservable (ĥ i * ĥ j) | (i : Fin r) (j : Fin r)} ∪
      {linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j) | (i : Fin r) (j : Fin r)}
  let W : Submodule ℝ (DKOObservable M) := Submodule.span ℝ S
  change varianceObservable (∑ i, α i • ĥ i) ∈ W
  rw [varianceObservable_def]
  have hprod₁ : (∑ i : Fin r, α i • ĥ i) * (∑ j : Fin r, α j • ĥ j) =
      ∑ i : Fin r, ∑ j : Fin r, (α i * α j) • (ĥ i * ĥ j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext x
    simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin_sum : linearDKOObservable (∑ i, α i • ĥ i) =
      ∑ i : Fin r, α i • linearDKOObservable (ĥ i) := by
    simpa only [linearDKOObservableLM_apply] using map_sum linearDKOObservableLM
      (fun i : Fin r ↦ α i • ĥ i) Finset.univ |>.trans
        (Finset.sum_congr rfl fun i _ ↦ map_smul linearDKOObservableLM (α i) (ĥ i))
  have hterm₁ : linearDKOObservable ((∑ i, α i • ĥ i) * (∑ j, α j • ĥ j)) ∈ W := by
    rw [hprod₁]
    have hmap : linearDKOObservable (∑ i : Fin r, ∑ j : Fin r, (α i * α j) • (ĥ i * ĥ j)) =
        ∑ i : Fin r, ∑ j : Fin r, (α i * α j) • linearDKOObservable (ĥ i * ĥ j) := by
      change linearDKOObservableLM _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, linearDKOObservableLM_apply]
    rw [hmap]
    exact Submodule.sum_mem W fun i _ ↦ Submodule.sum_mem W fun j _ ↦
      Submodule.smul_mem W (α i * α j) (Submodule.subset_span (Or.inl ⟨i, j, rfl⟩))
  have hterm₂ : linearDKOObservable (∑ i, α i • ĥ i) *
      linearDKOObservable (∑ j, α j • ĥ j) ∈ W := by
    rw [hlin_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem W fun i _ ↦ Submodule.sum_mem W fun j _ ↦ ?_
    have hsmul : (α i • linearDKOObservable (ĥ i)) * (α j • linearDKOObservable (ĥ j)) =
        (α i * α j) • (linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)) := by
      ext π
      simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    exact Submodule.smul_mem W (α i * α j) (Submodule.subset_span (Or.inr ⟨i, j, rfl⟩))
  exact Submodule.sub_mem W hterm₁ hterm₂

/-- Symmetry reduction to the upper-triangular basis `i ≤ j` (of cardinality `2 * r * (r + 1) / 2`,
e.g. `90` observables for `r = 9`): `varianceObservable (∑ i, α i • ĥ i)` belongs to the span of
`linearDKOObservable (ĥ i * ĥ j)` and `linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)` with
`i ≤ j`. -/
theorem varianceObservable_sum_mem_span_le {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (α : Fin r → ℝ) :
    varianceObservable (∑ i, α i • ĥ i) ∈
      Submodule.span ℝ
        ({h | ∃ (i j : Fin r), i ≤ j ∧ h = linearDKOObservable (ĥ i * ĥ j)} ∪
          {h | ∃ (i j : Fin r), i ≤ j ∧
            h = linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)}) := by
  refine Submodule.span_mono (fun h hh ↦ ?_) (varianceObservable_sum_mem_span ĥ α)
  rcases hh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rcases le_total i j with hij | hji
    · exact Or.inl ⟨i, j, hij, rfl⟩
    · exact Or.inl ⟨j, i, hji, by rw [mul_comm (ĥ i) (ĥ j)]⟩
  · rcases le_total i j with hij | hji
    · exact Or.inr ⟨i, j, hij, rfl⟩
    · exact Or.inr ⟨j, i, hji, mul_comm _ _⟩

end SubspaceH2Cont

/-- Evaluating the DKO evolution of `varianceObservableRaw ĥ` at a Dirac initial distribution
`diracProba x` yields the conditional state-observable variance
$\mathrm{Var}_{\omega \sim p}[\hat{h}(\Phi_t(\omega, x))]$. -/
theorem dkoRaw_varianceObservable_dirac {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) (t : T) {ĥ : M → ℝ} (hĥ : IsBoundedMeasurable ĥ)
    (x : M) :
    rds.dkoRaw t (varianceObservableRaw ĥ) (diracProba x) =
      ProbabilityTheory.variance (fun ω ↦ ĥ (rds.Φ t ω x)) (rds.p : Measure Ω) := by
  have hcomp_bm : IsBoundedMeasurable (fun ω ↦ ĥ (rds.Φ t ω x)) :=
    hĥ.comp_measurable (rds.measurable_Φ_state t x)
  have hcomp_L2 : MemLp (fun ω ↦ ĥ (rds.Φ t ω x)) 2 (rds.p : Measure Ω) :=
    (hcomp_bm.memLp_top (rds.p : Measure Ω)).mono_exponent le_top
  have hsq_meas : Measurable (fun y : M ↦ (ĥ y) ^ 2) := hĥ.measurable.pow_const 2
  rw [rds.dkoRaw_apply, rds.transferOp_dirac t x, varianceObservableRaw_apply,
    linearObservable_apply, linearObservable_apply, ProbabilityMeasure.toMeasure_map,
    integral_map (rds.measurable_Φ_state t x).aemeasurable hsq_meas.aestronglyMeasurable,
    integral_map (rds.measurable_Φ_state t x).aemeasurable hĥ.measurable.aestronglyMeasurable,
    ProbabilityTheory.variance_eq_sub hcomp_L2]
  rfl

/-! ### 4. DKO as a Generalization of SKO, Trajectory DMD Reduction, and Eigenfunction Lifting -/

section SKORecovery

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M) (t : T)

/-- Evaluating the DKO action on a bounded measurable linear observable at `diracProba x` recovers
the SKO evaluation `rds.sko t ĥ x` over `RCLike 𝕜`. -/
theorem dkoRaw_linearObservable_dirac {𝕜 : Type*} [RCLike 𝕜] {ĥ : M → 𝕜}
    (hĥ : IsBoundedMeasurable ĥ) (x : M) :
    rds.dkoRaw t (linearObservable ĥ) (diracProba x) = rds.sko t ĥ x := by
  rw [dkoRaw_linearObservable_eq rds t hĥ,
    linearObservable_dirac_of_measurable (rds.isBoundedMeasurable_sko t hĥ).measurable x]

/-- Spatial expectation formula $\mathcal{D}_t(\mathrm{linearObservable}\,\hat{h})(\pi) =
\int_M (\mathcal{S}_t \hat{h})(x)\,d\pi(x)$ expressing the DKO on linear observables as the
`π`-average of the SKO over `RCLike 𝕜`. -/
theorem dkoRaw_linearObservable_eq_integral_sko {𝕜 : Type*} [RCLike 𝕜] {ĥ : M → 𝕜}
    (hĥ : IsBoundedMeasurable ĥ) (π : ProbabilityMeasure M) :
    rds.dkoRaw t (linearObservable ĥ) π = ∫ x, rds.sko t ĥ x ∂(π : Measure M) := by
  rw [dkoRaw_linearObservable_eq rds t hĥ, linearObservable_apply]

/-- Feller specialization of Dirac point-mass recovery: evaluating
`rds.dkoFeller t ht (linearDKOObservable ĥ)` at `diracProba x` yields `rds.sko t ĥ x`. -/
theorem dkoFeller_linearDKOObservable_dirac [TopologicalSpace M] [OpensMeasurableSpace M]
    (ht : Continuous (rds.transferOp t)) (ĥ : M →ᵇ ℝ) (x : M) :
    rds.dkoFeller t ht (linearDKOObservable ĥ) (diracProba x) = rds.sko t (ĥ : M → ℝ) x := by
  rw [congrFun (dkoFeller_linearDKOObservable_coe rds t ht ĥ) (diracProba x),
    dkoRaw_linearObservable_dirac rds t (isBoundedMeasurable_bcf ĥ) x]

/-- Feller specialization of spatial expectation averaging:
`rds.dkoFeller t ht (linearDKOObservable ĥ) π = ∫ x, rds.sko t ĥ x ∂π`. -/
theorem dkoFeller_linearDKOObservable_eq_integral_sko [TopologicalSpace M]
    [OpensMeasurableSpace M] (ht : Continuous (rds.transferOp t)) (ĥ : M →ᵇ ℝ)
    (π : ProbabilityMeasure M) :
    rds.dkoFeller t ht (linearDKOObservable ĥ) π =
      ∫ x, rds.sko t (ĥ : M → ℝ) x ∂(π : Measure M) := by
  rw [congrFun (dkoFeller_linearDKOObservable_coe rds t ht ĥ) π,
    dkoRaw_linearObservable_eq_integral_sko rds t (isBoundedMeasurable_bcf ĥ) π]

end SKORecovery

section TrajectoryDMDReduction

variable {M : Type*} [MeasurableSpace M] {n m : ℕ}

/-- When input distributions are Dirac masses along a trajectory `x : Fin (m + 1) → M` and the
state observables `ĥ i` are measurable, `dkoPsiMatrix` reduces to `skoPsiMatrix`. -/
theorem dkoPsiMatrix_dirac_of_measurable {ĥ : Fin n → M → ℝ} (hĥ : ∀ i, Measurable (ĥ i))
    (x : Fin (m + 1) → M) :
    dkoPsiMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.castSucc)) = skoPsiMatrix ĥ x := by
  ext i j
  rw [dkoPsiMatrix_apply, skoPsiMatrix_apply,
    linearObservable_dirac_of_measurable (hĥ i) (x j.castSucc)]

/-- When output distributions are shifted Dirac masses along `x : Fin (m + 1) → M` and the state
observables `ĥ i` are measurable, `dkoPhiMatrix` reduces to `skoPhiMatrix`. -/
theorem dkoPhiMatrix_dirac_of_measurable {ĥ : Fin n → M → ℝ} (hĥ : ∀ i, Measurable (ĥ i))
    (x : Fin (m + 1) → M) :
    dkoPhiMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.succ)) = skoPhiMatrix ĥ x := by
  ext i j
  rw [dkoPhiMatrix_apply, skoPhiMatrix_apply,
    linearObservable_dirac_of_measurable (hĥ i) (x j.succ)]

/-- When snapshot distributions are consecutive Dirac trajectory pairs and `ĥ i` are measurable,
the DKO DMD matrix `dkoDMDMatrix` coincides with the SKO DMD matrix `skoDMDMatrix`. -/
theorem dkoDMDMatrix_dirac_of_measurable {ĥ : Fin n → M → ℝ} (hĥ : ∀ i, Measurable (ĥ i))
    (x : Fin (m + 1) → M) :
    dkoDMDMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.castSucc))
      (fun j : Fin m ↦ diracProba (x j.succ)) = skoDMDMatrix ĥ x := by
  rw [dkoDMDMatrix_def, skoDMDMatrix_def, dkoPhiMatrix_dirac_of_measurable hĥ x,
    dkoPsiMatrix_dirac_of_measurable hĥ x]

/-- On any measurable space with measurable singletons, `dkoPsiMatrix` on linear observables and
Dirac past snapshots coincides unconditionally with `skoPsiMatrix`. -/
theorem dkoPsiMatrix_dirac [MeasurableSingletonClass M] (ĥ : Fin n → M → ℝ)
    (x : Fin (m + 1) → M) :
    dkoPsiMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.castSucc)) = skoPsiMatrix ĥ x := by
  ext i j
  rw [dkoPsiMatrix_apply, skoPsiMatrix_apply, linearObservable_dirac]

/-- On any measurable space with measurable singletons, `dkoPhiMatrix` on linear observables and
Dirac future snapshots coincides unconditionally with `skoPhiMatrix`. -/
theorem dkoPhiMatrix_dirac [MeasurableSingletonClass M] (ĥ : Fin n → M → ℝ)
    (x : Fin (m + 1) → M) :
    dkoPhiMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.succ)) = skoPhiMatrix ĥ x := by
  ext i j
  rw [dkoPhiMatrix_apply, skoPhiMatrix_apply, linearObservable_dirac]

/-- Single-trajectory Dirac DMD reduction: on any measurable space with measurable singletons,
applying DKO DMD to linear observables `fun i ↦ linearObservable (ĥ i)` and consecutive Dirac
snapshot pairs `(δ_{x_j}, δ_{x_{j + 1}})` produces the exact SKO DMD matrix `skoDMDMatrix ĥ x`. -/
theorem dkoDMDMatrix_dirac [MeasurableSingletonClass M] (ĥ : Fin n → M → ℝ)
    (x : Fin (m + 1) → M) :
    dkoDMDMatrix (fun i ↦ linearObservable (ĥ i))
      (fun j : Fin m ↦ diracProba (x j.castSucc))
      (fun j : Fin m ↦ diracProba (x j.succ)) = skoDMDMatrix ĥ x := by
  rw [dkoDMDMatrix_def, skoDMDMatrix_def, dkoPhiMatrix_dirac, dkoPsiMatrix_dirac]

end TrajectoryDMDReduction

section EigenfunctionLifting

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]

/-- Predicate stating that `ĥ : M → 𝕜` is a nonzero bounded measurable eigenfunction of the SKO
`rds.sko t` with eigenvalue `lam : 𝕜`. -/
def IsSKOEigenfunction {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (ĥ : M → 𝕜) (lam : 𝕜) : Prop :=
  IsBoundedMeasurable ĥ ∧ ĥ ≠ 0 ∧ rds.sko t ĥ = lam • ĥ

theorem isSKOEigenfunction_def {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (ĥ : M → 𝕜) (lam : 𝕜) :
    IsSKOEigenfunction rds t ĥ lam =
      (IsBoundedMeasurable ĥ ∧ ĥ ≠ 0 ∧ rds.sko t ĥ = lam • ĥ) := by rfl

@[grind =]
theorem isSKOEigenfunction_iff {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (ĥ : M → 𝕜) (lam : 𝕜) :
    IsSKOEigenfunction rds t ĥ lam ↔
      IsBoundedMeasurable ĥ ∧ ĥ ≠ 0 ∧ rds.sko t ĥ = lam • ĥ := by rfl

/-- Predicate stating that `h : ProbabilityMeasure M → 𝕜` is a nonzero eigenfunction of the raw
DKO `rds.dkoRaw t` with eigenvalue `lam : 𝕜`. -/
def IsDKOEigenfunction {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (h : ProbabilityMeasure M → 𝕜) (lam : 𝕜) : Prop :=
  h ≠ 0 ∧ rds.dkoRaw t h = lam • h

theorem isDKOEigenfunction_def {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (h : ProbabilityMeasure M → 𝕜) (lam : 𝕜) :
    IsDKOEigenfunction rds t h lam = (h ≠ 0 ∧ rds.dkoRaw t h = lam • h) := by rfl

@[grind =]
theorem isDKOEigenfunction_iff {𝕜 : Type*} [RCLike 𝕜] (rds : RandomDynamicalSystem T Ω M) (t : T)
    (h : ProbabilityMeasure M → 𝕜) (lam : 𝕜) :
    IsDKOEigenfunction rds t h lam ↔ h ≠ 0 ∧ rds.dkoRaw t h = lam • h := by rfl

/-- Predicate stating that `h : DKOObservable M` is a nonzero weakly continuous eigenfunction of
the Feller DKO `rds.dkoFeller t ht` with real eigenvalue `lam`. -/
def IsDKOFellerEigenfunction [TopologicalSpace M] [OpensMeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) (t : T) (ht : Continuous (rds.transferOp t))
    (h : DKOObservable M) (lam : ℝ) : Prop :=
  h ≠ 0 ∧ rds.dkoFeller t ht h = lam • h

theorem isDKOFellerEigenfunction_def [TopologicalSpace M] [OpensMeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) (t : T) (ht : Continuous (rds.transferOp t))
    (h : DKOObservable M) (lam : ℝ) :
    IsDKOFellerEigenfunction rds t ht h lam = (h ≠ 0 ∧ rds.dkoFeller t ht h = lam • h) := by rfl

@[grind =]
theorem isDKOFellerEigenfunction_iff [TopologicalSpace M] [OpensMeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) (t : T) (ht : Continuous (rds.transferOp t))
    (h : DKOObservable M) (lam : ℝ) :
    IsDKOFellerEigenfunction rds t ht h lam ↔ h ≠ 0 ∧ rds.dkoFeller t ht h = lam • h := by rfl

/-- Every Feller DKO eigenfunction in `DKOObservable M` is in particular an eigenfunction of
`rds.dkoRaw t` on `ProbabilityMeasure M → ℝ` with the same eigenvalue. -/
theorem IsDKOFellerEigenfunction.isDKOEigenfunction [TopologicalSpace M] [OpensMeasurableSpace M]
    {rds : RandomDynamicalSystem T Ω M} {t : T} {ht : Continuous (rds.transferOp t)}
    {h : DKOObservable M} {lam : ℝ} (heig : IsDKOFellerEigenfunction rds t ht h lam) :
    IsDKOEigenfunction rds t (h : ProbabilityMeasure M → ℝ) lam := by
  rcases heig with ⟨hne, hfeller⟩
  refine ⟨fun hzero ↦ hne (DFunLike.ext _ _ (congrFun hzero)), ?_⟩
  rw [← rds.coe_dkoFeller t ht h, hfeller]
  rfl

/-- Lifting of SKO eigenfunctions to DKO eigenfunctions over `RCLike 𝕜`: if `ĥ : M → 𝕜` is an SKO
eigenfunction of `rds.sko t` with eigenvalue `lam`, then `linearObservable ĥ` is a nonzero DKO
eigenfunction of `rds.dkoRaw t` with the same eigenvalue `lam`. -/
theorem IsSKOEigenfunction.isDKOEigenfunction_linearObservable {𝕜 : Type*} [RCLike 𝕜]
    {rds : RandomDynamicalSystem T Ω M} {t : T} {ĥ : M → 𝕜} {lam : 𝕜}
    (heig : IsSKOEigenfunction rds t ĥ lam) :
    IsDKOEigenfunction rds t (linearObservable ĥ) lam := by
  rcases heig with ⟨hbdd, hne, hsko⟩
  refine ⟨linearObservable_ne_zero_of_measurable_of_ne_zero hbdd.measurable hne, ?_⟩
  rw [dkoRaw_linearObservable_eq rds t hbdd, hsko, linearObservable_smul]

/-- Feller specialization of SKO-to-DKO eigenfunction lifting: if `ĥ : M →ᵇ ℝ` is an SKO
eigenfunction of `rds.sko t` with eigenvalue `lam` and `rds.transferOp t` is weakly continuous,
then `linearDKOObservable ĥ` is a Feller DKO eigenfunction of `rds.dkoFeller t ht` in
`DKOObservable M` with eigenvalue `lam`. -/
theorem isDKOFellerEigenfunction_linearDKOObservable [TopologicalSpace M] [OpensMeasurableSpace M]
    {rds : RandomDynamicalSystem T Ω M} {t : T} (ht : Continuous (rds.transferOp t))
    {ĥ : M →ᵇ ℝ} {lam : ℝ} (heig : IsSKOEigenfunction rds t (ĥ : M → ℝ) lam) :
    IsDKOFellerEigenfunction rds t ht (linearDKOObservable ĥ) lam := by
  rcases heig with ⟨hbdd, hne, hsko⟩
  have hĥ_ne : ĥ ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hlin_ne : linearDKOObservable ĥ ≠ 0 := fun h0 ↦
    hĥ_ne (linearDKOObservable_injective (h0.trans (map_zero linearDKOObservableLM).symm))
  refine ⟨hlin_ne, ?_⟩
  ext π
  rw [congrFun (dkoFeller_linearDKOObservable_coe rds t ht ĥ) π,
    dkoRaw_linearObservable_eq rds t hbdd, hsko, linearObservable_smul]
  rfl

end EigenfunctionLifting

/-- Non-vacuity witness on a non-degenerate Markov RDS: on `uniformRandomWalkRDS` over `M = ℝ` at
time `1 : ℕ`, the unit constant observable is an SKO eigenfunction with eigenvalue `1` whose lift
`linearObservable 1` is a DKO eigenfunction with eigenvalue `1`. -/
theorem isDKOEigenfunction_const_one_uniformRandomWalkRDS :
    IsSKOEigenfunction RandomDynamicalSystem.uniformRandomWalkRDS 1
      (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
    IsDKOEigenfunction RandomDynamicalSystem.uniformRandomWalkRDS 1
      (linearObservable (fun _ : ℝ ↦ (1 : ℝ))) 1 := by
  have hsko : IsSKOEigenfunction RandomDynamicalSystem.uniformRandomWalkRDS 1
      (fun _ : ℝ ↦ (1 : ℝ)) 1 := by
    refine ⟨IsBoundedMeasurable.const 1, ?_, ?_⟩
    · intro h0
      have h10 : (1 : ℝ) = 0 := congrFun h0 0
      norm_num at h10
    · ext x
      simp
  exact ⟨hsko, hsko.isDKOEigenfunction_linearObservable⟩

end Papers.arxiv_2504_11643
