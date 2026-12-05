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

public import PaperLib.Statistics.MultipleTesting.Bonferroni
public import Papers.arxiv_2502_10317.Asymmetry
public import Papers.arxiv_2502_10317.GridLoess
public import Papers.arxiv_2502_10317.NoiseRobustness

/-!
# Collider Detection and Density-to-Measure Bridge

Formalization under standard Lean axioms of the density-to-measure bridge connecting conditional
probability densities (`Asymmetry.lean`) with Borel conditional measures (`NoiseRobustness.lean`),
the bivariate collider detection methodology (`X → COL ← Y`), joint contracting and expanding
hypothesis systems, Bonferroni simultaneous confidence-interval decision rules bridged to the
weighted LOESS intervals (`GridLoess.lean`), density-level collider noise robustness, and concrete
non-vacuity bivariate collider witnesses on `[0, 1]²`.

## Main declarations

- `condDensityMeasure`, `IsCondDensityOn.isProbabilityMeasure_condDensityMeasure`,
  `measureCondEntropy_condDensityMeasure_eq`,
  `IsCondDensityOn.diffEntropy_condDensityMeasure_ne_bot`,
  `IsCondDensityOn.diffEntropy_condDensityMeasure_ne_top`,
  `measurePointwiseAsymmetry_condDensityMeasure_eq`,
  `measureCondAsymmetry_condDensityMeasure_eq`, `measureCondAsymmetryStar_condDensityMeasure_eq`,
  `pointwiseNoiseThreshold_condDensityMeasure_eq`,
  `noisyMeasureCondEntropy_condDensityMeasure_lt_condDiffEntropy`,
  `condDiffEntropy_lt_noisyMeasureCondEntropy_condDensityMeasure_of_expanding`,
  `noisyMeasureCondAsymmetryStar_condDensityMeasure_neg_of_expandingAltHyp`: bridge from
  conditional probability densities `f : ℝ → Z → ℝ` to conditional measures `Z → Measure ℝ`,
  identifying measure-level and density-level conditional entropies, asymmetry coefficients, and
  contracting/expanding noise-tolerance thresholds.
- `colliderSliceX`, `colliderSliceY`, `cgemOutcome_colliderSliceX_eq_colliderSliceY`,
  `ColliderContractingNull1`, `ColliderContractingAlt1`, `ColliderContractingNull2`,
  `ColliderContractingAlt2`, `IsConfirmedContractingCollider`, `ColliderExpandingNull1`,
  `ColliderExpandingAlt1`, `ColliderExpandingNull2`, `ColliderExpandingAlt2`,
  `IsConfirmedExpandingCollider`, `pointwise_contracting_collider_pos`,
  `pointwise_expanding_collider_neg`, `isConfirmedContractingCollider_of_uniform_margin`,
  `isConfirmedContractingCollider_of_isCompact`, `isConfirmedExpandingCollider_of_uniform_margin`,
  `isConfirmedExpandingCollider_of_isCompact`, `colliderNoiseThreshold_condDensityMeasure_eq`,
  `collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_isCompact`,
  `collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_fisherInfo_ge`: pathway slicing
  maps for `COL = g(X, Y)`, joint hypothesis systems for contracting and expanding collider
  v-structures `X → COL ← Y`, population collider identification theorems, and density-level
  Section 6.3 collider noise robustness connecting `condDensityMeasure`, `colliderNoiseThreshold`,
  and `IsConfirmedContractingCollider`.
- `bonferroniLevel`, `bonferroniLevel_zero_point_zero_five`, `bonferroni_noncoverage_union_le`,
  `bonferroni_simultaneous_coverage_ge`, `bonferroni_simultaneous_coverage_ge_via_rejectionSet`,
  `bonferroni_simultaneous_coverage_ge_of_pvalues`, `confirmContractingColliderByCI`,
  `confirmExpandingColliderByCI`, `isConfirmedContractingCollider_of_confirmByCI`,
  `isConfirmedExpandingCollider_of_confirmByCI`,
  `isConfirmedContractingCollider_of_loessConfidenceInterval`,
  `isConfirmedExpandingCollider_of_loessConfidenceInterval`,
  `isConfirmedContractingCollider_of_loessContractingCI`,
  `isConfirmedExpandingCollider_of_loessExpandingCI`,
  `bonferroni_loess_simultaneous_coverage_ge`,
  `loess_bonferroni_contracting_collider_sound`,
  `loess_bonferroni_expanding_collider_sound`: Bonferroni multiplicity correction
  (`α* = α / 2`, reusing `Statistics.bonferroniThreshold (Fin 2) α`), simultaneous confidence
  coverage bounds (including the direct bridge to `Statistics.bonferroniRejectionSet` and
  `Statistics.prob_subset_bonferroniRejectionSet_ge_one_sub_sum`), confidence-interval decision
  rules confirming collider structures, and bridges to `loessConfidenceInterval`,
  `loessContractingCI`, and `loessExpandingCI` from `GridLoess.lean`.
- `exists_confirmed_contracting_collider_witness`, `exists_confirmed_expanding_collider_witness`:
  concrete non-vacuity bivariate collider witnesses on `[0, 1]²` under `U(0, 1)` conditional
  densities, constructed from `(1 / 2) * x + (1 / 2) * y` (contracting) and `2 * x + 2 * y`
  (expanding).

## Source correspondence

- `01_manuscript.tex`, Section 6:
  Subsection 6.1 (lines 320–326) corresponds to `colliderSliceX` and `colliderSliceY`;
  Subsection 6.2 (`\label{eq:hypo_cont_col}`, lines 327–335) corresponds to
  `ColliderContractingNull1`, `ColliderContractingAlt1`, `ColliderContractingNull2`,
  `ColliderContractingAlt2`, `IsConfirmedContractingCollider`, `IsConfirmedExpandingCollider`,
  `bonferroniLevel`, `bonferroni_simultaneous_coverage_ge`,
  `bonferroni_simultaneous_coverage_ge_via_rejectionSet`, `confirmContractingColliderByCI`,
  `confirmExpandingColliderByCI`, and the weighted LOESS collider bridges connecting Section 5.4
  (`GridLoess.lean`) with `isConfirmedContractingCollider_of_loessConfidenceInterval`,
  `isConfirmedExpandingCollider_of_loessConfidenceInterval`,
  `isConfirmedContractingCollider_of_loessContractingCI`,
  `isConfirmedExpandingCollider_of_loessExpandingCI`, and
  `bonferroni_loess_simultaneous_coverage_ge`;
  Subsection 6.3 (lines 336–340) corresponds to `colliderNoiseThreshold_condDensityMeasure_eq`,
  `collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_isCompact`, and
  `collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_fisherInfo_ge`.

## Formalization Notes

None.
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317

/-! ### Density-to-Measure Bridge between `Asymmetry.lean` and `NoiseRobustness.lean` -/

/-- The conditional Borel measure on `ℝ` induced by a conditional probability density
`f : ℝ → Z → ℝ` at covariate value `z : Z`. -/
def condDensityMeasure {Z : Type*} (f : ℝ → Z → ℝ) (z : Z) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x z)
theorem condDensityMeasure_def {Z : Type*} (f : ℝ → Z → ℝ) (z : Z) :
    condDensityMeasure f z = volume.withDensity fun x ↦ ENNReal.ofReal (f x z) := by rfl
@[simp, grind =] theorem condDensityMeasure_apply {Z : Type*} (f : ℝ → Z → ℝ) (z : Z) :
    condDensityMeasure f z = volume.withDensity fun x ↦ ENNReal.ofReal (f x z) := by rfl
/-- Under `IsCondDensityOn f X_supp z`, `condDensityMeasure f z` is a Borel probability measure. -/
theorem IsCondDensityOn.isProbabilityMeasure_condDensityMeasure {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z) :
    IsProbabilityMeasure (condDensityMeasure f z) := hf.isProbabilityMeasure_withDensity
/-- Bridge between `measureCondEntropy (condDensityMeasure f) z` and
`condDiffEntropy f X_supp z`. -/
theorem measureCondEntropy_condDensityMeasure_eq {Z : Type*} {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ}
    {z : Z} (hf : IsCondDensityOn f X_supp z)
    (hlog : Integrable (fun x ↦ f x z * log (f x z)) volume) :
    measureCondEntropy (condDensityMeasure f) z = condDiffEntropy f X_supp z := by
  rw [measureCondEntropy_def, condDensityMeasure_def,
    ← hf.condDiffEntropy_eq_toReal_diffEntropy hlog]
private lemma IsCondDensityOn.exists_coe_diffEntropy_condDensityMeasure {Z : Type*}
    {f : ℝ → Z → ℝ} {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z)
    (hlog : Integrable (fun x ↦ f x z * log (f x z)) volume) :
    ∃ r : ℝ, diffEntropy (condDensityMeasure f z) = (r : EReal) := by
  let μ : Measure ℝ := condDensityMeasure f z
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
  exact ⟨_, by rw [InformationTheory.diffEntropy_def,
    InformationTheory.relDiffEntropy_of_integrable hμ_ac hlog_rn]⟩
/-- Under `IsCondDensityOn f X_supp z` and `Integrable (fun x ↦ f x z * log (f x z)) volume`,
`diffEntropy (condDensityMeasure f z)` is not `⊥`. -/
theorem IsCondDensityOn.diffEntropy_condDensityMeasure_ne_bot {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z)
    (hlog : Integrable (fun x ↦ f x z * log (f x z)) volume) :
    diffEntropy (condDensityMeasure f z) ≠ ⊥ := by
  obtain ⟨r, hr⟩ := hf.exists_coe_diffEntropy_condDensityMeasure hlog
  rw [hr]; exact EReal.coe_ne_bot r
/-- Under `IsCondDensityOn f X_supp z` and `Integrable (fun x ↦ f x z * log (f x z)) volume`,
`diffEntropy (condDensityMeasure f z)` is not `⊤`. -/
theorem IsCondDensityOn.diffEntropy_condDensityMeasure_ne_top {Z : Type*} {f : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {z : Z} (hf : IsCondDensityOn f X_supp z)
    (hlog : Integrable (fun x ↦ f x z * log (f x z)) volume) :
    diffEntropy (condDensityMeasure f z) ≠ ⊤ := by
  obtain ⟨r, hr⟩ := hf.exists_coe_diffEntropy_condDensityMeasure hlog
  rw [hr]; exact EReal.coe_ne_top r
/-- Bridge between `measurePointwiseAsymmetry` on `condDensityMeasure` and
`pointwiseCondAsymmetry`. -/
theorem measurePointwiseAsymmetry_condDensityMeasure_eq {Z : Type*} {f_X f_Y : ℝ → Z → ℝ}
    {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hlog_X : Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume) :
    measurePointwiseAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) z =
      pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z := by
  rw [measurePointwiseAsymmetry_def, pointwiseCondAsymmetry_def,
    measureCondEntropy_condDensityMeasure_eq hf_X hlog_X,
    measureCondEntropy_condDensityMeasure_eq hf_Y hlog_Y]
/-- Bridge between population `measureCondAsymmetry` on `condDensityMeasure` and
`condAsymmetryCoeff` across `Z_supp`. -/
theorem measureCondAsymmetry_condDensityMeasure_eq {Z : Type*} {f_X f_Y : ℝ → Z → ℝ}
    {X_supp Y_supp : Z → Set ℝ} {Z_supp : Set Z}
    (hf_X : ∀ z ∈ Z_supp, IsCondDensityOn f_X X_supp z)
    (hlog_X : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : ∀ z ∈ Z_supp, IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume) :
    measureCondAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) Z_supp =
      condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp := by
  rw [measureCondAsymmetry_def, condAsymmetryCoeff_def]; congr 1
  exact image_congr fun z hz ↦ measurePointwiseAsymmetry_condDensityMeasure_eq
    (hf_X z hz) (hlog_X z hz) (hf_Y z hz) (hlog_Y z hz)
/-- Bridge between population `measureCondAsymmetryStar` on `condDensityMeasure` and
`condAsymmetryCoeffStar` across `Z_supp`. -/
theorem measureCondAsymmetryStar_condDensityMeasure_eq {Z : Type*} {f_X f_Y : ℝ → Z → ℝ}
    {X_supp Y_supp : Z → Set ℝ} {Z_supp : Set Z}
    (hf_X : ∀ z ∈ Z_supp, IsCondDensityOn f_X X_supp z)
    (hlog_X : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : ∀ z ∈ Z_supp, IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume) :
    measureCondAsymmetryStar (condDensityMeasure f_X) (condDensityMeasure f_Y) Z_supp =
      condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp := by
  rw [measureCondAsymmetryStar_def, condAsymmetryCoeffStar_def]; congr 1
  exact image_congr fun z hz ↦ measurePointwiseAsymmetry_condDensityMeasure_eq
    (hf_X z hz) (hlog_X z hz) (hf_Y z hz) (hlog_Y z hz)
/-- Express `pointwiseNoiseThreshold` on `condDensityMeasure` via `pointwiseCondAsymmetry`. -/
theorem pointwiseNoiseThreshold_condDensityMeasure_eq {Z : Type*} {f_X f_Y : ℝ → Z → ℝ}
    {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hlog_X : Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume) :
    pointwiseNoiseThreshold (condDensityMeasure f_X) (condDensityMeasure f_Y) z =
      (exp (2 * pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z) - 1) /
        measureCondFisherInfo (condDensityMeasure f_Y) z := by
  rw [pointwiseNoiseThreshold_def,
    measurePointwiseAsymmetry_condDensityMeasure_eq hf_X hlog_X hf_Y hlog_Y]
/-- **Density-level contracting noise tolerance**: when `0 ≤ σ` lies strictly below the SNR
threshold `(exp (2 * pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z) - 1) / I(Y | z)`,
`H(Y* | z) < H(X | z)` and the contaminated pointwise asymmetry remains strictly positive. -/
theorem noisyMeasureCondEntropy_condDensityMeasure_lt_condDiffEntropy {Z : Type*}
    {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hlog_X : Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume)
    {ρ : Lp ℝ 2 (condDensityMeasure f_Y z)} (hρ : HasLocationScore (condDensityMeasure f_Y z) ρ)
    (h2 : MemLp id 2 (condDensityMeasure f_Y z)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < (exp (2 * pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z) - 1) /
      measureCondFisherInfo (condDensityMeasure f_Y) z) :
    noisyMeasureCondEntropy (condDensityMeasure f_Y) σ z < condDiffEntropy f_X X_supp z ∧
      0 < noisyMeasurePointwiseAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) σ z := by
  have hthresh : σ < pointwiseNoiseThreshold (condDensityMeasure f_X) (condDensityMeasure f_Y) z :=
    by rwa [pointwiseNoiseThreshold_condDensityMeasure_eq hf_X hlog_X hf_Y hlog_Y]
  refine ⟨?_, noisyMeasurePointwiseAsymmetry_pos_of_lt_pointwiseNoiseThreshold
    (hf_X.diffEntropy_condDensityMeasure_ne_bot hlog_X)
    (hf_X.diffEntropy_condDensityMeasure_ne_top hlog_X) hρ h2 hσ hthresh⟩
  rw [← measureCondEntropy_condDensityMeasure_eq hf_X hlog_X]
  exact noisyMeasureCondEntropy_lt_of_lt_pointwiseNoiseThreshold
    (hf_X.diffEntropy_condDensityMeasure_ne_bot hlog_X)
    (hf_X.diffEntropy_condDensityMeasure_ne_top hlog_X) hρ h2 hσ hthresh
/-- **Density-level expanding noise tolerance**: when `pointwiseCondAsymmetry f_X X_supp f_Y Y_supp
z < 0`, for every `σ ≥ 0`, `H(X | z) < H(Y | z) ≤ H(Y* | z)` and the noise-contaminated pointwise
asymmetry remains strictly negative. -/
theorem condDiffEntropy_lt_noisyMeasureCondEntropy_condDensityMeasure_of_expanding {Z : Type*}
    {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z} (hf_X : IsCondDensityOn f_X X_supp z)
    (hlog_X : Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume)
    {ρ : Lp ℝ 2 (condDensityMeasure f_Y z)} (hρ : HasLocationScore (condDensityMeasure f_Y z) ρ)
    (h2 : MemLp id 2 (condDensityMeasure f_Y z))
    (h_neg : pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z < 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    condDiffEntropy f_X X_supp z < condDiffEntropy f_Y Y_supp z ∧
      condDiffEntropy f_Y Y_supp z ≤ noisyMeasureCondEntropy (condDensityMeasure f_Y) σ z ∧
      noisyMeasurePointwiseAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) σ z < 0 := by
  have hm_neg :
      measurePointwiseAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) z < 0 := by
    rwa [measurePointwiseAsymmetry_condDensityMeasure_eq hf_X hlog_X hf_Y hlog_Y]
  have hlt : condDiffEntropy f_X X_supp z < condDiffEntropy f_Y Y_supp z := by
    rw [pointwiseCondAsymmetry_def] at h_neg; linarith
  refine ⟨hlt, ?_, noisyMeasurePointwiseAsymmetry_neg_of_expanding
    (hf_X.diffEntropy_condDensityMeasure_ne_bot hlog_X)
    (hf_X.diffEntropy_condDensityMeasure_ne_top hlog_X) hρ h2 hm_neg hσ⟩
  rw [← measureCondEntropy_condDensityMeasure_eq hf_Y hlog_Y]
  exact measureCondEntropy_le_noisyMeasureCondEntropy hρ h2 hσ
/-- **Population-level expanding noise tolerance for conditional densities**: if
`ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp` (`C*_{X → Y | Z} < 0`) holds on a nonempty support
`Z_supp`, then for every `σ ≥ 0`, `C*_{X → Y* | Z} ≤ C*_{X → Y | Z} < 0`. -/
theorem noisyMeasureCondAsymmetryStar_condDensityMeasure_neg_of_expandingAltHyp {Z : Type*}
    {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {Z_supp : Set Z} (hne : Z_supp.Nonempty)
    (hbdd : BddAbove (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp))
    (hf_X : ∀ z ∈ Z_supp, IsCondDensityOn f_X X_supp z)
    (hlog_X : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_X x z * log (f_X x z)) volume)
    (hf_Y : ∀ z ∈ Z_supp, IsCondDensityOn f_Y Y_supp z)
    (hlog_Y : ∀ z ∈ Z_supp, Integrable (fun x ↦ f_Y x z * log (f_Y x z)) volume)
    (hρ : ∀ z ∈ Z_supp,
      ∃ ρ : Lp ℝ 2 (condDensityMeasure f_Y z), HasLocationScore (condDensityMeasure f_Y z) ρ)
    (h2 : ∀ z ∈ Z_supp, MemLp id 2 (condDensityMeasure f_Y z))
    (halt : ExpandingAltHyp f_X X_supp f_Y Y_supp Z_supp) {σ : ℝ} (hσ : 0 ≤ σ) :
    noisyMeasureCondAsymmetryStar (condDensityMeasure f_X) (condDensityMeasure f_Y) σ Z_supp ≤
        condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp ∧
      noisyMeasureCondAsymmetryStar (condDensityMeasure f_X) (condDensityMeasure f_Y) σ Z_supp <
        0 := by
  have himg : measurePointwiseAsymmetry (condDensityMeasure f_X) (condDensityMeasure f_Y) ''
      Z_supp = pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp :=
    image_congr fun z hz ↦ measurePointwiseAsymmetry_condDensityMeasure_eq
      (hf_X z hz) (hlog_X z hz) (hf_Y z hz) (hlog_Y z hz)
  have hbdd_m : BddAbove (measurePointwiseAsymmetry (condDensityMeasure f_X)
      (condDensityMeasure f_Y) '' Z_supp) := himg ▸ hbdd
  have hle : noisyMeasureCondAsymmetryStar (condDensityMeasure f_X) (condDensityMeasure f_Y)
      σ Z_supp ≤ condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp := by
    rw [← measureCondAsymmetryStar_condDensityMeasure_eq hf_X hlog_X hf_Y hlog_Y]
    exact noisyMeasureCondAsymmetryStar_le hne hbdd_m
      (fun z hz ↦ (hf_X z hz).diffEntropy_condDensityMeasure_ne_bot (hlog_X z hz))
      (fun z hz ↦ (hf_X z hz).diffEntropy_condDensityMeasure_ne_top (hlog_X z hz))
      hρ h2 hσ
  rw [expandingAltHyp_iff] at halt; exact ⟨hle, hle.trans_lt halt⟩

/-! ### Application to Collider Detection (`X → COL ← Y`) -/

/-- First pathway slice `x ↦ g x y` of a bivariate collider mechanism `COL = g(X, Y)`, treating
`Y = y` as the conditioning covariate and `X` as the exposure (`X → COL | Y = y`). -/
def colliderSliceX (g : ℝ → ℝ → ℝ) (y : ℝ) (x : ℝ) : ℝ := g x y
theorem colliderSliceX_def (g : ℝ → ℝ → ℝ) (y : ℝ) (x : ℝ) : colliderSliceX g y x = g x y := by rfl
@[simp, grind =] theorem colliderSliceX_apply (g : ℝ → ℝ → ℝ) (y : ℝ) (x : ℝ) :
    colliderSliceX g y x = g x y := by rfl
/-- Second pathway slice `y ↦ g x y` of a bivariate collider mechanism `COL = g(X, Y)`, treating
`X = x` as the conditioning covariate and `Y` as the exposure (`Y → COL | X = x`). -/
def colliderSliceY (g : ℝ → ℝ → ℝ) (x : ℝ) (y : ℝ) : ℝ := g x y
theorem colliderSliceY_def (g : ℝ → ℝ → ℝ) (x : ℝ) (y : ℝ) : colliderSliceY g x y = g x y := by rfl
@[simp, grind =] theorem colliderSliceY_apply (g : ℝ → ℝ → ℝ) (x : ℝ) (y : ℝ) :
    colliderSliceY g x y = g x y := by rfl
/-- Compatibility of `colliderSliceX` and `colliderSliceY` with `cgemOutcome`. -/
theorem cgemOutcome_colliderSliceX_eq_colliderSliceY (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    cgemOutcome (colliderSliceX g) x y = cgemOutcome (colliderSliceY g) y x := by rfl

/-- First contracting collider null hypothesis `H₀₁ : C_{Y → COL | X} ≤ 0`. -/
def ColliderContractingNull1 (C_Y_to_COL_given_X : ℝ) : Prop := C_Y_to_COL_given_X ≤ 0
theorem colliderContractingNull1_def (C_Y_to_COL_given_X : ℝ) :
    ColliderContractingNull1 C_Y_to_COL_given_X ↔ C_Y_to_COL_given_X ≤ 0 := Iff.rfl
@[simp, grind =] theorem colliderContractingNull1_iff {C_Y_to_COL_given_X : ℝ} :
    ColliderContractingNull1 C_Y_to_COL_given_X ↔ C_Y_to_COL_given_X ≤ 0 := Iff.rfl
/-- First contracting collider alternative hypothesis `H₁₁ : C_{Y → COL | X} > 0`. -/
def ColliderContractingAlt1 (C_Y_to_COL_given_X : ℝ) : Prop := 0 < C_Y_to_COL_given_X
theorem colliderContractingAlt1_def (C_Y_to_COL_given_X : ℝ) :
    ColliderContractingAlt1 C_Y_to_COL_given_X ↔ 0 < C_Y_to_COL_given_X := Iff.rfl
@[simp, grind =] theorem colliderContractingAlt1_iff {C_Y_to_COL_given_X : ℝ} :
    ColliderContractingAlt1 C_Y_to_COL_given_X ↔ 0 < C_Y_to_COL_given_X := Iff.rfl
/-- Second contracting collider null hypothesis `H₀₂ : C_{X → COL | Y} ≤ 0`. -/
def ColliderContractingNull2 (C_X_to_COL_given_Y : ℝ) : Prop := C_X_to_COL_given_Y ≤ 0
theorem colliderContractingNull2_def (C_X_to_COL_given_Y : ℝ) :
    ColliderContractingNull2 C_X_to_COL_given_Y ↔ C_X_to_COL_given_Y ≤ 0 := Iff.rfl
@[simp, grind =] theorem colliderContractingNull2_iff {C_X_to_COL_given_Y : ℝ} :
    ColliderContractingNull2 C_X_to_COL_given_Y ↔ C_X_to_COL_given_Y ≤ 0 := Iff.rfl
/-- Second contracting collider alternative hypothesis `H₁₂ : C_{X → COL | Y} > 0`. -/
def ColliderContractingAlt2 (C_X_to_COL_given_Y : ℝ) : Prop := 0 < C_X_to_COL_given_Y
theorem colliderContractingAlt2_def (C_X_to_COL_given_Y : ℝ) :
    ColliderContractingAlt2 C_X_to_COL_given_Y ↔ 0 < C_X_to_COL_given_Y := Iff.rfl
@[simp, grind =] theorem colliderContractingAlt2_iff {C_X_to_COL_given_Y : ℝ} :
    ColliderContractingAlt2 C_X_to_COL_given_Y ↔ 0 < C_X_to_COL_given_Y := Iff.rfl
/-- Joint confirmation of a contracting collider v-structure `X → COL ← Y`: both
`H₁₂ : C_{X → COL | Y} > 0` and `H₁₁ : C_{Y → COL | X} > 0` hold simultaneously. -/
def IsConfirmedContractingCollider (C_X_to_COL_given_Y C_Y_to_COL_given_X : ℝ) : Prop :=
  ColliderContractingAlt2 C_X_to_COL_given_Y ∧ ColliderContractingAlt1 C_Y_to_COL_given_X
theorem isConfirmedContractingCollider_def (C_X_to_COL_given_Y C_Y_to_COL_given_X : ℝ) :
    IsConfirmedContractingCollider C_X_to_COL_given_Y C_Y_to_COL_given_X ↔
      0 < C_X_to_COL_given_Y ∧ 0 < C_Y_to_COL_given_X := Iff.rfl
@[simp, grind =] theorem isConfirmedContractingCollider_iff
    {C_X_to_COL_given_Y C_Y_to_COL_given_X : ℝ} :
    IsConfirmedContractingCollider C_X_to_COL_given_Y C_Y_to_COL_given_X ↔
      0 < C_X_to_COL_given_Y ∧ 0 < C_Y_to_COL_given_X := Iff.rfl
/-- Rejection of both null hypotheses `H₀₁` and `H₀₂` is equivalent to
`IsConfirmedContractingCollider`. -/
theorem isConfirmedContractingCollider_iff_not_null (C_X_to_COL_given_Y C_Y_to_COL_given_X : ℝ) :
    IsConfirmedContractingCollider C_X_to_COL_given_Y C_Y_to_COL_given_X ↔
      ¬ ColliderContractingNull2 C_X_to_COL_given_Y ∧
        ¬ ColliderContractingNull1 C_Y_to_COL_given_X := by
  simp only [isConfirmedContractingCollider_iff, colliderContractingNull2_iff,
    colliderContractingNull1_iff, not_le]

/-- First expanding collider null hypothesis `H₀₁* : C*_{Y → COL | X} ≥ 0`. -/
def ColliderExpandingNull1 (CStar_Y_to_COL_given_X : ℝ) : Prop := 0 ≤ CStar_Y_to_COL_given_X
theorem colliderExpandingNull1_def (CStar_Y_to_COL_given_X : ℝ) :
    ColliderExpandingNull1 CStar_Y_to_COL_given_X ↔ 0 ≤ CStar_Y_to_COL_given_X := Iff.rfl
@[simp, grind =] theorem colliderExpandingNull1_iff {CStar_Y_to_COL_given_X : ℝ} :
    ColliderExpandingNull1 CStar_Y_to_COL_given_X ↔ 0 ≤ CStar_Y_to_COL_given_X := Iff.rfl
/-- First expanding collider alternative hypothesis `H₁₁* : C*_{Y → COL | X} < 0`. -/
def ColliderExpandingAlt1 (CStar_Y_to_COL_given_X : ℝ) : Prop := CStar_Y_to_COL_given_X < 0
theorem colliderExpandingAlt1_def (CStar_Y_to_COL_given_X : ℝ) :
    ColliderExpandingAlt1 CStar_Y_to_COL_given_X ↔ CStar_Y_to_COL_given_X < 0 := Iff.rfl
@[simp, grind =] theorem colliderExpandingAlt1_iff {CStar_Y_to_COL_given_X : ℝ} :
    ColliderExpandingAlt1 CStar_Y_to_COL_given_X ↔ CStar_Y_to_COL_given_X < 0 := Iff.rfl
/-- Second expanding collider null hypothesis `H₀₂* : C*_{X → COL | Y} ≥ 0`. -/
def ColliderExpandingNull2 (CStar_X_to_COL_given_Y : ℝ) : Prop := 0 ≤ CStar_X_to_COL_given_Y
theorem colliderExpandingNull2_def (CStar_X_to_COL_given_Y : ℝ) :
    ColliderExpandingNull2 CStar_X_to_COL_given_Y ↔ 0 ≤ CStar_X_to_COL_given_Y := Iff.rfl
@[simp, grind =] theorem colliderExpandingNull2_iff {CStar_X_to_COL_given_Y : ℝ} :
    ColliderExpandingNull2 CStar_X_to_COL_given_Y ↔ 0 ≤ CStar_X_to_COL_given_Y := Iff.rfl
/-- Second expanding collider alternative hypothesis `H₁₂* : C*_{X → COL | Y} < 0`. -/
def ColliderExpandingAlt2 (CStar_X_to_COL_given_Y : ℝ) : Prop := CStar_X_to_COL_given_Y < 0
theorem colliderExpandingAlt2_def (CStar_X_to_COL_given_Y : ℝ) :
    ColliderExpandingAlt2 CStar_X_to_COL_given_Y ↔ CStar_X_to_COL_given_Y < 0 := Iff.rfl
@[simp, grind =] theorem colliderExpandingAlt2_iff {CStar_X_to_COL_given_Y : ℝ} :
    ColliderExpandingAlt2 CStar_X_to_COL_given_Y ↔ CStar_X_to_COL_given_Y < 0 := Iff.rfl
/-- Joint confirmation of an expanding collider v-structure `X → COL ← Y`: both
`C*_{X → COL | Y} < 0` and `C*_{Y → COL | X} < 0` hold simultaneously. -/
def IsConfirmedExpandingCollider (CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X : ℝ) : Prop :=
  ColliderExpandingAlt2 CStar_X_to_COL_given_Y ∧ ColliderExpandingAlt1 CStar_Y_to_COL_given_X
theorem isConfirmedExpandingCollider_def (CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X : ℝ) :
    IsConfirmedExpandingCollider CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X ↔
      CStar_X_to_COL_given_Y < 0 ∧ CStar_Y_to_COL_given_X < 0 := Iff.rfl
@[simp, grind =] theorem isConfirmedExpandingCollider_iff
    {CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X : ℝ} :
    IsConfirmedExpandingCollider CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X ↔
      CStar_X_to_COL_given_Y < 0 ∧ CStar_Y_to_COL_given_X < 0 := Iff.rfl
/-- Rejection of both expanding null hypotheses is equivalent to `IsConfirmedExpandingCollider`. -/
theorem isConfirmedExpandingCollider_iff_not_null
    (CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X : ℝ) :
    IsConfirmedExpandingCollider CStar_X_to_COL_given_Y CStar_Y_to_COL_given_X ↔
      ¬ ColliderExpandingNull2 CStar_X_to_COL_given_Y ∧
        ¬ ColliderExpandingNull1 CStar_Y_to_COL_given_X := by
  simp only [isConfirmedExpandingCollider_iff, colliderExpandingNull2_iff,
    colliderExpandingNull1_iff, not_le]
/-- Equivalence between `IsConfirmedContractingCollider` evaluated on density-level conditional
asymmetry coefficients and the conjunction of `ContractingAltHyp` for both pathways. -/
theorem isConfirmedContractingCollider_condAsymmetryCoeff_iff {X Y : Type*}
    (f_X_given_Y : ℝ → Y → ℝ) (X_supp_Y : Y → Set ℝ) (f_COL_given_Y : ℝ → Y → ℝ)
    (COL_supp_Y : Y → Set ℝ) (Y_supp : Set Y) (f_Y_given_X : ℝ → X → ℝ) (Y_supp_X : X → Set ℝ)
    (f_COL_given_X : ℝ → X → ℝ) (COL_supp_X : X → Set ℝ) (X_supp : Set X) :
    IsConfirmedContractingCollider
        (condAsymmetryCoeff f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
        (condAsymmetryCoeff f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) ↔
      ContractingAltHyp f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp ∧
        ContractingAltHyp f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp := Iff.rfl
/-- Equivalence between `IsConfirmedExpandingCollider` evaluated on density-level dual conditional
asymmetry coefficients and the conjunction of `ExpandingAltHyp` for both pathways. -/
theorem isConfirmedExpandingCollider_condAsymmetryCoeffStar_iff {X Y : Type*}
    (f_X_given_Y : ℝ → Y → ℝ) (X_supp_Y : Y → Set ℝ) (f_COL_given_Y : ℝ → Y → ℝ)
    (COL_supp_Y : Y → Set ℝ) (Y_supp : Set Y) (f_Y_given_X : ℝ → X → ℝ) (Y_supp_X : X → Set ℝ)
    (f_COL_given_X : ℝ → X → ℝ) (COL_supp_X : X → Set ℝ) (X_supp : Set X) :
    IsConfirmedExpandingCollider
        (condAsymmetryCoeffStar f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
        (condAsymmetryCoeffStar f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) ↔
      ExpandingAltHyp f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp ∧
        ExpandingAltHyp f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp := Iff.rfl

/-- **Pointwise Contracting Collider Identification**: when both slices `colliderSliceX g y` and
`colliderSliceY g x` of `COL = g(X, Y)` exhibit contracting dynamics (`IsContractingGF`) and
functional orthogonality (`IsFunctionallyOrthogonal`), both pointwise conditional asymmetries
`H(X | Y = y) - H(COL | Y = y)` and `H(Y | X = x) - H(COL | X = x)` are strictly positive. -/
theorem pointwise_contracting_collider_pos {g gInvX gInvY : ℝ → ℝ → ℝ}
    {f_X_given_Y f_Y_given_X : ℝ → ℝ → ℝ} {X_supp_Y COL_supp_Y Y_supp_X COL_supp_X : ℝ → Set ℝ}
    {x y : ℝ} (hfX : IsCondDensityOn f_X_given_Y X_supp_Y y)
    (hderivX : ∀ u ∈ X_supp_Y y,
      HasDerivWithinAt (colliderSliceX g y) (deriv (colliderSliceX g y) u) (X_supp_Y y) u)
    (hinjX : InjOn (colliderSliceX g y) (X_supp_Y y))
    (hinvX : ∀ u ∈ X_supp_Y y, gInvX y (colliderSliceX g y u) = u)
    (hCOL_Y : COL_supp_Y y = colliderSliceX g y '' X_supp_Y y)
    (hentX : IntegrableOn (fun u ↦ -log (f_X_given_Y u y) * f_X_given_Y u y) (X_supp_Y y) volume)
    (hgradX : IntegrableOn
      (fun u ↦ log |deriv (colliderSliceX g y) u| * f_X_given_Y u y) (X_supp_Y y) volume)
    (horthX : IsFunctionallyOrthogonal (colliderSliceX g) f_X_given_Y X_supp_Y y)
    (hcontX : IsContractingGF (X_supp_Y y) (colliderSliceX g y))
    (hfY : IsCondDensityOn f_Y_given_X Y_supp_X x)
    (hderivY : ∀ v ∈ Y_supp_X x,
      HasDerivWithinAt (colliderSliceY g x) (deriv (colliderSliceY g x) v) (Y_supp_X x) v)
    (hinjY : InjOn (colliderSliceY g x) (Y_supp_X x))
    (hinvY : ∀ v ∈ Y_supp_X x, gInvY x (colliderSliceY g x v) = v)
    (hCOL_X : COL_supp_X x = colliderSliceY g x '' Y_supp_X x)
    (hentY : IntegrableOn (fun v ↦ -log (f_Y_given_X v x) * f_Y_given_X v x) (Y_supp_X x) volume)
    (hgradY : IntegrableOn
      (fun v ↦ log |deriv (colliderSliceY g x) v| * f_Y_given_X v x) (Y_supp_X x) volume)
    (horthY : IsFunctionallyOrthogonal (colliderSliceY g) f_Y_given_X Y_supp_X x)
    (hcontY : IsContractingGF (Y_supp_X x) (colliderSliceY g x)) :
    0 < pointwiseCondAsymmetry f_X_given_Y X_supp_Y
          (pushforwardCondDensity (colliderSliceX g) gInvX f_X_given_Y COL_supp_Y) COL_supp_Y y ∧
      0 < pointwiseCondAsymmetry f_Y_given_X Y_supp_X
          (pushforwardCondDensity (colliderSliceY g) gInvY f_Y_given_X COL_supp_X) COL_supp_X x :=
  ⟨pointwiseCondAsymmetry_pushforward_pos_of_isContractingGF
      hfX hderivX hinjX hinvX hCOL_Y hentX hgradX horthX hcontX,
    pointwiseCondAsymmetry_pushforward_pos_of_isContractingGF
      hfY hderivY hinjY hinvY hCOL_X hentY hgradY horthY hcontY⟩
/-- **Pointwise Expanding Collider Identification**: when both slices `colliderSliceX g y` and
`colliderSliceY g x` of `COL = g(X, Y)` exhibit expanding dynamics (`IsExpandingGF`) and functional
orthogonality (`IsFunctionallyOrthogonal`), both pointwise conditional asymmetries are strictly
negative. -/
theorem pointwise_expanding_collider_neg {g gInvX gInvY : ℝ → ℝ → ℝ}
    {f_X_given_Y f_Y_given_X : ℝ → ℝ → ℝ} {X_supp_Y COL_supp_Y Y_supp_X COL_supp_X : ℝ → Set ℝ}
    {x y : ℝ} (hfX : IsCondDensityOn f_X_given_Y X_supp_Y y)
    (hderivX : ∀ u ∈ X_supp_Y y,
      HasDerivWithinAt (colliderSliceX g y) (deriv (colliderSliceX g y) u) (X_supp_Y y) u)
    (hinjX : InjOn (colliderSliceX g y) (X_supp_Y y))
    (hinvX : ∀ u ∈ X_supp_Y y, gInvX y (colliderSliceX g y u) = u)
    (hCOL_Y : COL_supp_Y y = colliderSliceX g y '' X_supp_Y y)
    (hentX : IntegrableOn (fun u ↦ -log (f_X_given_Y u y) * f_X_given_Y u y) (X_supp_Y y) volume)
    (hgradX : IntegrableOn
      (fun u ↦ log |deriv (colliderSliceX g y) u| * f_X_given_Y u y) (X_supp_Y y) volume)
    (horthX : IsFunctionallyOrthogonal (colliderSliceX g) f_X_given_Y X_supp_Y y)
    (hexpX : IsExpandingGF (X_supp_Y y) (colliderSliceX g y))
    (hfY : IsCondDensityOn f_Y_given_X Y_supp_X x)
    (hderivY : ∀ v ∈ Y_supp_X x,
      HasDerivWithinAt (colliderSliceY g x) (deriv (colliderSliceY g x) v) (Y_supp_X x) v)
    (hinjY : InjOn (colliderSliceY g x) (Y_supp_X x))
    (hinvY : ∀ v ∈ Y_supp_X x, gInvY x (colliderSliceY g x v) = v)
    (hCOL_X : COL_supp_X x = colliderSliceY g x '' Y_supp_X x)
    (hentY : IntegrableOn (fun v ↦ -log (f_Y_given_X v x) * f_Y_given_X v x) (Y_supp_X x) volume)
    (hgradY : IntegrableOn
      (fun v ↦ log |deriv (colliderSliceY g x) v| * f_Y_given_X v x) (Y_supp_X x) volume)
    (horthY : IsFunctionallyOrthogonal (colliderSliceY g) f_Y_given_X Y_supp_X x)
    (hexpY : IsExpandingGF (Y_supp_X x) (colliderSliceY g x)) :
    pointwiseCondAsymmetry f_X_given_Y X_supp_Y
        (pushforwardCondDensity (colliderSliceX g) gInvX f_X_given_Y COL_supp_Y) COL_supp_Y y < 0 ∧
      pointwiseCondAsymmetry f_Y_given_X Y_supp_X
        (pushforwardCondDensity (colliderSliceY g) gInvY f_Y_given_X COL_supp_X) COL_supp_X x < 0 :=
  ⟨pointwiseCondAsymmetry_pushforward_neg_of_isExpandingGF
      hfX hderivX hinjX hinvX hCOL_Y hentX hgradX horthX hexpX,
    pointwiseCondAsymmetry_pushforward_neg_of_isExpandingGF
      hfY hderivY hinjY hinvY hCOL_X hentY hgradY horthY hexpY⟩
/-- **Population Contracting Collider Identification under Uniform Margin**: if both pathways
`X → COL | Y` and `Y → COL | X` have uniform positive pointwise asymmetry margins `δ₁, δ₂ > 0`
across nonempty supports `Y_supp` and `X_supp`, then `IsConfirmedContractingCollider` holds. -/
theorem isConfirmedContractingCollider_of_uniform_margin {X Y : Type*}
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y COL_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X COL_supp_X : X → Set ℝ} {X_supp : Set X}
    (hY : Y_supp.Nonempty) (hX : X_supp.Nonempty) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hmarginY : ∀ y ∈ Y_supp,
      δ₁ ≤ pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y y)
    (hmarginX : ∀ x ∈ X_supp,
      δ₂ ≤ pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X x) :
    IsConfirmedContractingCollider
      (condAsymmetryCoeff f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
      (condAsymmetryCoeff f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) :=
  ⟨contractingAltHyp_of_uniform_margin hY hδ₁ hmarginY,
    contractingAltHyp_of_uniform_margin hX hδ₂ hmarginX⟩
/-- **Population Contracting Collider Identification on Compact Supports**: if both pathways have
continuous, strictly positive pointwise conditional asymmetries on nonempty compact supports
`Y_supp` and `X_supp`, then `IsConfirmedContractingCollider` holds. -/
theorem isConfirmedContractingCollider_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y COL_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X COL_supp_X : X → Set ℝ} {X_supp : Set X}
    (hcompY : IsCompact Y_supp) (hY : Y_supp.Nonempty)
    (hcontY : ContinuousOn (pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y)
      Y_supp)
    (hposY : ∀ y ∈ Y_supp,
      0 < pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y y)
    (hcompX : IsCompact X_supp) (hX : X_supp.Nonempty)
    (hcontX : ContinuousOn (pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X)
      X_supp)
    (hposX : ∀ x ∈ X_supp,
      0 < pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X x) :
    IsConfirmedContractingCollider
      (condAsymmetryCoeff f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
      (condAsymmetryCoeff f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) :=
  ⟨contractingAltHyp_of_isCompact hcompY hY hcontY hposY,
    contractingAltHyp_of_isCompact hcompX hX hcontX hposX⟩
/-- **Population Expanding Collider Identification under Uniform Margin**: if both pathways
`X → COL | Y` and `Y → COL | X` have uniform negative pointwise asymmetry margins `-δ₁, -δ₂ < 0`
across nonempty supports `Y_supp` and `X_supp`, then `IsConfirmedExpandingCollider` holds. -/
theorem isConfirmedExpandingCollider_of_uniform_margin {X Y : Type*}
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y COL_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X COL_supp_X : X → Set ℝ} {X_supp : Set X}
    (hY : Y_supp.Nonempty) (hX : X_supp.Nonempty) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hmarginY : ∀ y ∈ Y_supp,
      pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y y ≤ -δ₁)
    (hmarginX : ∀ x ∈ X_supp,
      pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X x ≤ -δ₂) :
    IsConfirmedExpandingCollider
      (condAsymmetryCoeffStar f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
      (condAsymmetryCoeffStar f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) :=
  ⟨expandingAltHyp_of_uniform_margin hY hδ₁ hmarginY,
    expandingAltHyp_of_uniform_margin hX hδ₂ hmarginX⟩
/-- **Population Expanding Collider Identification on Compact Supports**: if both pathways have
continuous, strictly negative pointwise conditional asymmetries on nonempty compact supports
`Y_supp` and `X_supp`, then `IsConfirmedExpandingCollider` holds. -/
theorem isConfirmedExpandingCollider_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y COL_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X COL_supp_X : X → Set ℝ} {X_supp : Set X}
    (hcompY : IsCompact Y_supp) (hY : Y_supp.Nonempty)
    (hcontY : ContinuousOn (pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y)
      Y_supp)
    (hnegY : ∀ y ∈ Y_supp,
      pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y y < 0)
    (hcompX : IsCompact X_supp) (hX : X_supp.Nonempty)
    (hcontX : ContinuousOn (pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X)
      X_supp)
    (hnegX : ∀ x ∈ X_supp,
      pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X x < 0) :
    IsConfirmedExpandingCollider
      (condAsymmetryCoeffStar f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y Y_supp)
      (condAsymmetryCoeffStar f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X X_supp) :=
  ⟨expandingAltHyp_of_isCompact hcompY hY hcontY hnegY,
    expandingAltHyp_of_isCompact hcompX hX hcontX hnegX⟩

/-! ### Density-Level Collider Noise Robustness (Section 6.3) -/

/-- Express `colliderNoiseThreshold` on `condDensityMeasure` for both collider pathways
(`X → COL | Y` and `Y → COL | X`) directly via `pointwiseCondAsymmetry` and
`measureCondFisherInfo`. -/
theorem colliderNoiseThreshold_condDensityMeasure_eq {X Y : Type*}
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y COL_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X COL_supp_X : X → Set ℝ} {X_supp : Set X}
    (hf_X_Y : ∀ y ∈ Y_supp, IsCondDensityOn f_X_given_Y X_supp_Y y)
    (hlog_X_Y : ∀ y ∈ Y_supp, Integrable (fun u ↦ f_X_given_Y u y * log (f_X_given_Y u y)) volume)
    (hf_COL_Y : ∀ y ∈ Y_supp, IsCondDensityOn f_COL_given_Y COL_supp_Y y)
    (hlog_COL_Y : ∀ y ∈ Y_supp,
      Integrable (fun u ↦ f_COL_given_Y u y * log (f_COL_given_Y u y)) volume)
    (hf_Y_X : ∀ x ∈ X_supp, IsCondDensityOn f_Y_given_X Y_supp_X x)
    (hlog_Y_X : ∀ x ∈ X_supp, Integrable (fun v ↦ f_Y_given_X v x * log (f_Y_given_X v x)) volume)
    (hf_COL_X : ∀ x ∈ X_supp, IsCondDensityOn f_COL_given_X COL_supp_X x)
    (hlog_COL_X : ∀ x ∈ X_supp,
      Integrable (fun v ↦ f_COL_given_X v x * log (f_COL_given_X v x)) volume) :
    colliderNoiseThreshold (condDensityMeasure f_X_given_Y) (condDensityMeasure f_COL_given_Y)
        Y_supp (condDensityMeasure f_Y_given_X) (condDensityMeasure f_COL_given_X) X_supp =
      min (sInf ((fun y ↦
            (exp (2 * pointwiseCondAsymmetry f_X_given_Y X_supp_Y f_COL_given_Y COL_supp_Y y) -
              1) / measureCondFisherInfo (condDensityMeasure f_COL_given_Y) y) '' Y_supp))
        (sInf ((fun x ↦
            (exp (2 * pointwiseCondAsymmetry f_Y_given_X Y_supp_X f_COL_given_X COL_supp_X x) -
              1) / measureCondFisherInfo (condDensityMeasure f_COL_given_X) x) '' X_supp)) := by
  rw [colliderNoiseThreshold_def, popNoiseThreshold_def, popNoiseThreshold_def]
  congr 1
  · congr 1
    exact image_congr fun y hy ↦ pointwiseNoiseThreshold_condDensityMeasure_eq
      (hf_X_Y y hy) (hlog_X_Y y hy) (hf_COL_Y y hy) (hlog_COL_Y y hy)
  · congr 1
    exact image_congr fun x hx ↦ pointwiseNoiseThreshold_condDensityMeasure_eq
      (hf_Y_X x hx) (hlog_Y_X x hx) (hf_COL_X x hx) (hlog_COL_X x hx)

/-- **Density-level Section 6.3 collider noise robustness on compact supports**: if `0 ≤ σ` lies
strictly below `colliderNoiseThreshold` for the conditional density measures of both collider
pathways (`X → COL | Y` and `Y → COL | X`) on nonempty compact supports `Y_supp` and `X_supp`, then
the noise-contaminated population asymmetries satisfy `IsConfirmedContractingCollider`. -/
theorem collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X : X → Set ℝ} {X_supp : Set X}
    (hf_X_Y : ∀ y ∈ Y_supp, IsCondDensityOn f_X_given_Y X_supp_Y y)
    (hlog_X_Y : ∀ y ∈ Y_supp, Integrable (fun u ↦ f_X_given_Y u y * log (f_X_given_Y u y)) volume)
    (hf_Y_X : ∀ x ∈ X_supp, IsCondDensityOn f_Y_given_X Y_supp_X x)
    (hlog_Y_X : ∀ x ∈ X_supp, Integrable (fun v ↦ f_Y_given_X v x * log (f_Y_given_X v x)) volume)
    (hcompY : IsCompact Y_supp) (hneY : Y_supp.Nonempty)
    (hbddY : BddBelow (pointwiseNoiseThreshold (condDensityMeasure f_X_given_Y)
      (condDensityMeasure f_COL_given_Y) '' Y_supp))
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (condDensityMeasure f_COL_given_Y y),
      HasLocationScore (condDensityMeasure f_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (condDensityMeasure f_COL_given_Y y))
    (hcompX : IsCompact X_supp) (hneX : X_supp.Nonempty)
    (hbddX : BddBelow (pointwiseNoiseThreshold (condDensityMeasure f_Y_given_X)
      (condDensityMeasure f_COL_given_X) '' X_supp))
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (condDensityMeasure f_COL_given_X x),
      HasLocationScore (condDensityMeasure f_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (condDensityMeasure f_COL_given_X x))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hcontY : ContinuousOn (noisyMeasurePointwiseAsymmetry (condDensityMeasure f_X_given_Y)
      (condDensityMeasure f_COL_given_Y) σ) Y_supp)
    (hcontX : ContinuousOn (noisyMeasurePointwiseAsymmetry (condDensityMeasure f_Y_given_X)
      (condDensityMeasure f_COL_given_X) σ) X_supp)
    (h_lt : σ < colliderNoiseThreshold (condDensityMeasure f_X_given_Y)
      (condDensityMeasure f_COL_given_Y) Y_supp
      (condDensityMeasure f_Y_given_X) (condDensityMeasure f_COL_given_X) X_supp) :
    IsConfirmedContractingCollider
      (noisyMeasureCondAsymmetry (condDensityMeasure f_X_given_Y)
        (condDensityMeasure f_COL_given_Y) σ Y_supp)
      (noisyMeasureCondAsymmetry (condDensityMeasure f_Y_given_X)
        (condDensityMeasure f_COL_given_X) σ X_supp) :=
  collider_noisyMeasureCondAsymmetry_pos_of_isCompact hcompY hneY hbddY
    (fun y hy ↦ (hf_X_Y y hy).diffEntropy_condDensityMeasure_ne_bot (hlog_X_Y y hy))
    (fun y hy ↦ (hf_X_Y y hy).diffEntropy_condDensityMeasure_ne_top (hlog_X_Y y hy))
    hρY h2Y hcompX hneX hbddX
    (fun x hx ↦ (hf_Y_X x hx).diffEntropy_condDensityMeasure_ne_bot (hlog_Y_X x hx))
    (fun x hx ↦ (hf_Y_X x hx).diffEntropy_condDensityMeasure_ne_top (hlog_Y_X x hx))
    hρX h2X hσ hcontY hcontX h_lt

/-- **Density-level Section 6.3 collider noise robustness under uniform Fisher lower bounds**: if
`0 ≤ σ` lies strictly below `colliderNoiseThreshold` for the conditional density measures of both
collider pathways (`X → COL | Y` and `Y → COL | X`) on arbitrary nonempty supports `Y_supp` and
`X_supp` with uniform positive Fisher information lower bounds, then the noise-contaminated
population asymmetries satisfy `IsConfirmedContractingCollider`. -/
theorem collider_noisyMeasureCondAsymmetry_condDensityMeasure_pos_of_fisherInfo_ge {X Y : Type*}
    {f_X_given_Y f_COL_given_Y : ℝ → Y → ℝ} {X_supp_Y : Y → Set ℝ} {Y_supp : Set Y}
    {f_Y_given_X f_COL_given_X : ℝ → X → ℝ} {Y_supp_X : X → Set ℝ} {X_supp : Set X}
    (hf_X_Y : ∀ y ∈ Y_supp, IsCondDensityOn f_X_given_Y X_supp_Y y)
    (hlog_X_Y : ∀ y ∈ Y_supp, Integrable (fun u ↦ f_X_given_Y u y * log (f_X_given_Y u y)) volume)
    (hf_Y_X : ∀ x ∈ X_supp, IsCondDensityOn f_Y_given_X Y_supp_X x)
    (hlog_Y_X : ∀ x ∈ X_supp, Integrable (fun v ↦ f_Y_given_X v x * log (f_Y_given_X v x)) volume)
    (hneY : Y_supp.Nonempty)
    (hbddY : BddBelow (pointwiseNoiseThreshold (condDensityMeasure f_X_given_Y)
      (condDensityMeasure f_COL_given_Y) '' Y_supp))
    (hρY : ∀ y ∈ Y_supp, ∃ ρ : Lp ℝ 2 (condDensityMeasure f_COL_given_Y y),
      HasLocationScore (condDensityMeasure f_COL_given_Y y) ρ)
    (h2Y : ∀ y ∈ Y_supp, MemLp id 2 (condDensityMeasure f_COL_given_Y y))
    {I_minY : ℝ} (hIY_pos : 0 < I_minY)
    (hIY_ge : ∀ y ∈ Y_supp, I_minY ≤ measureCondFisherInfo (condDensityMeasure f_COL_given_Y) y)
    (hneX : X_supp.Nonempty)
    (hbddX : BddBelow (pointwiseNoiseThreshold (condDensityMeasure f_Y_given_X)
      (condDensityMeasure f_COL_given_X) '' X_supp))
    (hρX : ∀ x ∈ X_supp, ∃ ρ : Lp ℝ 2 (condDensityMeasure f_COL_given_X x),
      HasLocationScore (condDensityMeasure f_COL_given_X x) ρ)
    (h2X : ∀ x ∈ X_supp, MemLp id 2 (condDensityMeasure f_COL_given_X x))
    {I_minX : ℝ} (hIX_pos : 0 < I_minX)
    (hIX_ge : ∀ x ∈ X_supp, I_minX ≤ measureCondFisherInfo (condDensityMeasure f_COL_given_X) x)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_lt : σ < colliderNoiseThreshold (condDensityMeasure f_X_given_Y)
      (condDensityMeasure f_COL_given_Y) Y_supp
      (condDensityMeasure f_Y_given_X) (condDensityMeasure f_COL_given_X) X_supp) :
    IsConfirmedContractingCollider
      (noisyMeasureCondAsymmetry (condDensityMeasure f_X_given_Y)
        (condDensityMeasure f_COL_given_Y) σ Y_supp)
      (noisyMeasureCondAsymmetry (condDensityMeasure f_Y_given_X)
        (condDensityMeasure f_COL_given_X) σ X_supp) :=
  collider_noisyMeasureCondAsymmetry_pos_of_fisherInfo_ge hneY hbddY
    (fun y hy ↦ (hf_X_Y y hy).diffEntropy_condDensityMeasure_ne_bot (hlog_X_Y y hy))
    (fun y hy ↦ (hf_X_Y y hy).diffEntropy_condDensityMeasure_ne_top (hlog_X_Y y hy))
    hρY h2Y hIY_pos hIY_ge hneX hbddX
    (fun x hx ↦ (hf_Y_X x hx).diffEntropy_condDensityMeasure_ne_bot (hlog_Y_X x hx))
    (fun x hx ↦ (hf_Y_X x hx).diffEntropy_condDensityMeasure_ne_top (hlog_Y_X x hx))
    hρX h2X hIX_pos hIX_ge hσ h_lt

/-! ### Bonferroni Multiplicity Correction and Confidence-Interval Collider Decision Rules -/

/-- Bonferroni-adjusted per-pathway significance level `α* = α / 2` for testing the two collider
pathways `X → COL | Y` and `Y → COL | X` at family-wise level `α`, instantiated from the canonical
`Statistics.bonferroniThreshold` on `Fin 2`. -/
def bonferroniLevel (α : ℝ) : ℝ := Statistics.bonferroniThreshold (Fin 2) α
theorem bonferroniLevel_def (α : ℝ) : bonferroniLevel α = α / 2 := by
  change Statistics.bonferroniThreshold (Fin 2) α = α / 2
  rw [Statistics.bonferroniThreshold_def]
  simp
@[simp, grind =] theorem bonferroniLevel_apply (α : ℝ) : bonferroniLevel α = α / 2 :=
  bonferroniLevel_def α
/-- At nominal family-wise error rate `α = 0.05`, the Bonferroni per-test level is `α* = 0.025`
and the individual confidence level is `1 - α* = 0.975` (`97.5%`). -/
theorem bonferroniLevel_zero_point_zero_five :
    bonferroniLevel (0.05 : ℝ) = 0.025 ∧ 1 - bonferroniLevel (0.05 : ℝ) = 0.975 := by
  rw [bonferroniLevel_def]; constructor <;> norm_num
/-- **Bonferroni union error bound**: if two non-coverage or false-rejection events `E₁, E₂` each
have probability at most `bonferroniLevel α = α / 2`, then `μ.real (E₁ ∪ E₂) ≤ α`. -/
theorem bonferroni_noncoverage_union_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E₁ E₂ : Set Ω} {α : ℝ} (hE₁ : μ.real E₁ ≤ bonferroniLevel α)
    (hE₂ : μ.real E₂ ≤ bonferroniLevel α) : μ.real (E₁ ∪ E₂) ≤ α := by
  rw [bonferroniLevel_def] at hE₁ hE₂; linarith [measureReal_union_le (μ := μ) E₁ E₂]
/-- **Bonferroni simultaneous confidence coverage bound**: on any probability space `(Ω, μ)`, if two
measurable confidence-interval non-coverage events `E₁, E₂` satisfy `μ.real E₁ ≤ α / 2` and
`μ.real E₂ ≤ α / 2`, then `1 - α ≤ μ.real (E₁ᶜ ∩ E₂ᶜ)`. -/
theorem bonferroni_simultaneous_coverage_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω} {α : ℝ} (hmeas₁ : MeasurableSet E₁)
    (hmeas₂ : MeasurableSet E₂) (hE₁ : μ.real E₁ ≤ bonferroniLevel α)
    (hE₂ : μ.real E₂ ≤ bonferroniLevel α) : 1 - α ≤ μ.real (E₁ᶜ ∩ E₂ᶜ) := by
  have hunion : μ.real (E₁ ∪ E₂) ≤ α := bonferroni_noncoverage_union_le μ hE₁ hE₂
  have hcompl : μ.real (E₁ ∪ E₂) + μ.real (E₁ ∪ E₂)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (hmeas₁.union hmeas₂), probReal_univ]
  rw [← Set.compl_union]; linarith
/-- Bridge between two-pathway simultaneous rejection
`{x | P 0 x ≤ bonferroniLevel α ∧ P 1 x ≤ bonferroniLevel α}` and
`Statistics.bonferroniRejectionSet α` on `Fin 2`, yielding the simultaneous coverage bound directly
via `Statistics.prob_subset_bonferroniRejectionSet_ge_one_sub_sum`. -/
theorem bonferroni_simultaneous_coverage_ge_via_rejectionSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℝ) (P : Fin 2 → Ω → ℝ) :
    {x | P 0 x ≤ bonferroniLevel α ∧ P 1 x ≤ bonferroniLevel α} =
        {x | Finset.univ ⊆ Statistics.bonferroniRejectionSet α (fun i ↦ P i x)} ∧
      1 - (μ.real {x | bonferroniLevel α < P 0 x} + μ.real {x | bonferroniLevel α < P 1 x}) ≤
        μ.real {x | P 0 x ≤ bonferroniLevel α ∧ P 1 x ≤ bonferroniLevel α} := by
  have hset : {x | P 0 x ≤ bonferroniLevel α ∧ P 1 x ≤ bonferroniLevel α} =
      {x | Finset.univ ⊆ Statistics.bonferroniRejectionSet α (fun i ↦ P i x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, Finset.mem_univ, forall_true_left,
      Statistics.mem_bonferroniRejectionSet_iff, Fin.forall_fin_two]
    rfl
  refine ⟨hset, ?_⟩
  have hbound :=
    Statistics.prob_subset_bonferroniRejectionSet_ge_one_sub_sum (μ := μ) α P Finset.univ
  rw [Fin.sum_univ_two, ← hset] at hbound
  exact hbound
/-- Simultaneous `1 - α` probability bound for two-pathway Bonferroni rejection when each pathway's
non-rejection probability is bounded by `bonferroniLevel α = α / 2`. -/
theorem bonferroni_simultaneous_coverage_ge_of_pvalues {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α : ℝ} (P : Fin 2 → Ω → ℝ)
    (h0 : μ.real {x | bonferroniLevel α < P 0 x} ≤ bonferroniLevel α)
    (h1 : μ.real {x | bonferroniLevel α < P 1 x} ≤ bonferroniLevel α) :
    1 - α ≤ μ.real {x | P 0 x ≤ bonferroniLevel α ∧ P 1 x ≤ bonferroniLevel α} := by
  have hbridge := (bonferroni_simultaneous_coverage_ge_via_rejectionSet μ α P).2
  have hα : bonferroniLevel α = α / 2 := bonferroniLevel_def α
  linarith
/-- Operational confidence-interval decision rule confirming a contracting collider v-structure
`X → COL ← Y`: both `100(1 - α/2)%` lower confidence bounds `L_X_to_COL` and `L_Y_to_COL` lie
strictly above `0`. -/
def confirmContractingColliderByCI (L_X_to_COL L_Y_to_COL : ℝ) : Prop :=
  0 < L_X_to_COL ∧ 0 < L_Y_to_COL
theorem confirmContractingColliderByCI_def (L_X_to_COL L_Y_to_COL : ℝ) :
    confirmContractingColliderByCI L_X_to_COL L_Y_to_COL ↔
      0 < L_X_to_COL ∧ 0 < L_Y_to_COL := Iff.rfl
@[simp, grind =] theorem confirmContractingColliderByCI_iff {L_X_to_COL L_Y_to_COL : ℝ} :
    confirmContractingColliderByCI L_X_to_COL L_Y_to_COL ↔
      0 < L_X_to_COL ∧ 0 < L_Y_to_COL := Iff.rfl
/-- Operational confidence-interval decision rule confirming an expanding collider v-structure
`X → COL ← Y`: both `100(1 - α/2)%` upper confidence bounds `U_X_to_COL` and `U_Y_to_COL` lie
strictly below `0`. -/
def confirmExpandingColliderByCI (U_X_to_COL U_Y_to_COL : ℝ) : Prop :=
  U_X_to_COL < 0 ∧ U_Y_to_COL < 0
theorem confirmExpandingColliderByCI_def (U_X_to_COL U_Y_to_COL : ℝ) :
    confirmExpandingColliderByCI U_X_to_COL U_Y_to_COL ↔
      U_X_to_COL < 0 ∧ U_Y_to_COL < 0 := Iff.rfl
@[simp, grind =] theorem confirmExpandingColliderByCI_iff {U_X_to_COL U_Y_to_COL : ℝ} :
    confirmExpandingColliderByCI U_X_to_COL U_Y_to_COL ↔
      U_X_to_COL < 0 ∧ U_Y_to_COL < 0 := Iff.rfl
/-- **Soundness of the contracting confidence-interval collider decision rule**: if
`confirmContractingColliderByCI L₁ L₂` holds and the true population coefficients lie in their
respective confidence intervals (`C_X ∈ Ici L₁`, `C_Y ∈ Ici L₂`), then `0` is excluded from both
intervals and `IsConfirmedContractingCollider C_X C_Y` holds. -/
theorem isConfirmedContractingCollider_of_confirmByCI {L₁ L₂ C_X C_Y : ℝ}
    (hCI : confirmContractingColliderByCI L₁ L₂) (hcovX : C_X ∈ Set.Ici L₁)
    (hcovY : C_Y ∈ Set.Ici L₂) :
    (0 : ℝ) ∉ Set.Ici L₁ ∧ (0 : ℝ) ∉ Set.Ici L₂ ∧ IsConfirmedContractingCollider C_X C_Y := by
  rw [confirmContractingColliderByCI_iff] at hCI; rw [Set.mem_Ici] at hcovX hcovY
  refine ⟨by rw [Set.mem_Ici]; linarith, by rw [Set.mem_Ici]; linarith,
    ⟨lt_of_lt_of_le hCI.1 hcovX, lt_of_lt_of_le hCI.2 hcovY⟩⟩
/-- **Soundness of the expanding confidence-interval collider decision rule**: if
`confirmExpandingColliderByCI U₁ U₂` holds and the true population coefficients lie in their
respective confidence intervals (`CStar_X ∈ Iic U₁`, `CStar_Y ∈ Iic U₂`), then `0` is excluded from
both intervals and `IsConfirmedExpandingCollider CStar_X CStar_Y` holds. -/
theorem isConfirmedExpandingCollider_of_confirmByCI {U₁ U₂ CStar_X CStar_Y : ℝ}
    (hCI : confirmExpandingColliderByCI U₁ U₂) (hcovX : CStar_X ∈ Set.Iic U₁)
    (hcovY : CStar_Y ∈ Set.Iic U₂) :
    (0 : ℝ) ∉ Set.Iic U₁ ∧ (0 : ℝ) ∉ Set.Iic U₂ ∧
      IsConfirmedExpandingCollider CStar_X CStar_Y := by
  rw [confirmExpandingColliderByCI_iff] at hCI; rw [Set.mem_Iic] at hcovX hcovY
  refine ⟨by rw [Set.mem_Iic]; linarith, by rw [Set.mem_Iic]; linarith,
    ⟨lt_of_le_of_lt hcovX hCI.1, lt_of_le_of_lt hcovY hCI.2⟩⟩

/-- **Weighted LOESS two-sided CI soundness for contracting collider confirmation**: if the lower
endpoints of both two-sided weighted LOESS confidence intervals `loessConfidenceInterval` satisfy
`confirmContractingColliderByCI` and the true population coefficients `C_X`, `C_Y` belong to those
intervals, then `0` lies outside both intervals and `IsConfirmedContractingCollider C_X C_Y`
holds. -/
theorem isConfirmedContractingCollider_of_loessConfidenceInterval
    {C_hat_X C_hat_Y z_crit se_X se_Y C_X C_Y : ℝ}
    (hCI : confirmContractingColliderByCI (C_hat_X - z_crit * se_X) (C_hat_Y - z_crit * se_Y))
    (hcovX : C_X ∈ loessConfidenceInterval C_hat_X z_crit se_X)
    (hcovY : C_Y ∈ loessConfidenceInterval C_hat_Y z_crit se_Y) :
    (0 : ℝ) ∉ loessConfidenceInterval C_hat_X z_crit se_X ∧
      (0 : ℝ) ∉ loessConfidenceInterval C_hat_Y z_crit se_Y ∧
      IsConfirmedContractingCollider C_X C_Y := by
  rw [confirmContractingColliderByCI_iff] at hCI
  exact ⟨fun h0 ↦ lt_irrefl (0 : ℝ) (pos_of_mem_loessConfidenceInterval_of_lower_pos hCI.1 h0),
    fun h0 ↦ lt_irrefl (0 : ℝ) (pos_of_mem_loessConfidenceInterval_of_lower_pos hCI.2 h0),
    ⟨pos_of_mem_loessConfidenceInterval_of_lower_pos hCI.1 hcovX,
     pos_of_mem_loessConfidenceInterval_of_lower_pos hCI.2 hcovY⟩⟩

/-- **Weighted LOESS two-sided CI soundness for expanding collider confirmation**: if the upper
endpoints of both two-sided weighted LOESS confidence intervals `loessConfidenceInterval` satisfy
`confirmExpandingColliderByCI` and the true population coefficients `CStar_X`, `CStar_Y` belong to
those intervals, then `0` lies outside both intervals and `IsConfirmedExpandingCollider CStar_X
CStar_Y` holds. -/
theorem isConfirmedExpandingCollider_of_loessConfidenceInterval
    {CStar_hat_X CStar_hat_Y z_crit se_X se_Y CStar_X CStar_Y : ℝ}
    (hCI : confirmExpandingColliderByCI
      (CStar_hat_X + z_crit * se_X) (CStar_hat_Y + z_crit * se_Y))
    (hcovX : CStar_X ∈ loessConfidenceInterval CStar_hat_X z_crit se_X)
    (hcovY : CStar_Y ∈ loessConfidenceInterval CStar_hat_Y z_crit se_Y) :
    (0 : ℝ) ∉ loessConfidenceInterval CStar_hat_X z_crit se_X ∧
      (0 : ℝ) ∉ loessConfidenceInterval CStar_hat_Y z_crit se_Y ∧
      IsConfirmedExpandingCollider CStar_X CStar_Y := by
  rw [confirmExpandingColliderByCI_iff] at hCI
  exact ⟨fun h0 ↦ lt_irrefl (0 : ℝ) (neg_of_mem_loessConfidenceInterval_of_upper_neg hCI.1 h0),
    fun h0 ↦ lt_irrefl (0 : ℝ) (neg_of_mem_loessConfidenceInterval_of_upper_neg hCI.2 h0),
    ⟨neg_of_mem_loessConfidenceInterval_of_upper_neg hCI.1 hcovX,
     neg_of_mem_loessConfidenceInterval_of_upper_neg hCI.2 hcovY⟩⟩

/-- **Weighted LOESS one-sided contracting CI soundness for collider confirmation**: if the lower
endpoints of both one-sided `loessContractingCI` regions satisfy `confirmContractingColliderByCI`
and the true population coefficients `C_X`, `C_Y` belong to those regions, then `0` is excluded from
both `loessContractingCI` regions and `IsConfirmedContractingCollider C_X C_Y` holds. -/
theorem isConfirmedContractingCollider_of_loessContractingCI
    {C_hat_X C_hat_Y z_crit se_X se_Y C_X C_Y : ℝ}
    (hCI : confirmContractingColliderByCI (C_hat_X - z_crit * se_X) (C_hat_Y - z_crit * se_Y))
    (hcovX : C_X ∈ loessContractingCI C_hat_X z_crit se_X)
    (hcovY : C_Y ∈ loessContractingCI C_hat_Y z_crit se_Y) :
    (0 : ℝ) ∉ loessContractingCI C_hat_X z_crit se_X ∧
      (0 : ℝ) ∉ loessContractingCI C_hat_Y z_crit se_Y ∧
      IsConfirmedContractingCollider C_X C_Y := by
  rw [confirmContractingColliderByCI_iff] at hCI
  rw [loessContractingCI_def, Set.mem_Ioi] at hcovX hcovY
  simp_rw [loessContractingCI_def, Set.mem_Ioi]
  exact ⟨not_lt_of_ge hCI.1.le, not_lt_of_ge hCI.2.le,
    ⟨lt_trans hCI.1 hcovX, lt_trans hCI.2 hcovY⟩⟩

/-- **Weighted LOESS one-sided expanding CI soundness for collider confirmation**: if the upper
endpoints of both one-sided `loessExpandingCI` regions satisfy `confirmExpandingColliderByCI` and
the true population coefficients `CStar_X`, `CStar_Y` belong to those regions, then `0` is excluded
from both `loessExpandingCI` regions and `IsConfirmedExpandingCollider CStar_X CStar_Y` holds. -/
theorem isConfirmedExpandingCollider_of_loessExpandingCI
    {CStar_hat_X CStar_hat_Y z_crit se_X se_Y CStar_X CStar_Y : ℝ}
    (hCI : confirmExpandingColliderByCI
      (CStar_hat_X + z_crit * se_X) (CStar_hat_Y + z_crit * se_Y))
    (hcovX : CStar_X ∈ loessExpandingCI CStar_hat_X z_crit se_X)
    (hcovY : CStar_Y ∈ loessExpandingCI CStar_hat_Y z_crit se_Y) :
    (0 : ℝ) ∉ loessExpandingCI CStar_hat_X z_crit se_X ∧
      (0 : ℝ) ∉ loessExpandingCI CStar_hat_Y z_crit se_Y ∧
      IsConfirmedExpandingCollider CStar_X CStar_Y := by
  rw [confirmExpandingColliderByCI_iff] at hCI
  rw [loessExpandingCI_def, Set.mem_Iio] at hcovX hcovY
  simp_rw [loessExpandingCI_def, Set.mem_Iio]
  exact ⟨not_lt_of_ge hCI.1.le, not_lt_of_ge hCI.2.le,
    ⟨lt_trans hcovX hCI.1, lt_trans hcovY hCI.2⟩⟩

/-- **Bonferroni simultaneous coverage guarantee for two-pathway weighted LOESS confidence
intervals**: if each pathway's `loessConfidenceInterval` has non-coverage probability at most
`bonferroniLevel α = α / 2`, then the joint probability that both intervals simultaneously cover
their respective population conditional asymmetry coefficients `C_X` and `C_Y` is at least
`1 - α`. -/
theorem bonferroni_loess_simultaneous_coverage_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C_hat_X C_hat_Y se_X se_Y : Ω → ℝ) (z_crit C_X C_Y : ℝ) {α : ℝ}
    (hmeasX : MeasurableSet {ω | C_X ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω)})
    (hmeasY : MeasurableSet {ω | C_Y ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)})
    (hcovX :
      μ.real {ω | C_X ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω)} ≤ bonferroniLevel α)
    (hcovY :
      μ.real {ω | C_Y ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)} ≤ bonferroniLevel α) :
    1 - α ≤ μ.real {ω | C_X ∈ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω) ∧
      C_Y ∈ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)} := by
  have hcov := bonferroni_simultaneous_coverage_ge μ hmeasX hmeasY hcovX hcovY
  have hset : ({ω | C_X ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω)}ᶜ ∩
      {ω | C_Y ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)}ᶜ) =
      {ω | C_X ∈ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω) ∧
        C_Y ∈ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)} := by
    ext ω; simp
  simpa only [hset] using hcov

/-- **Bonferroni simultaneous weighted LOESS soundness for contracting collider confirmation**:
under two-pathway Bonferroni non-coverage bounds `≤ bonferroniLevel α`, joint coverage holds with
probability at least `1 - α`, and on every sample outcome where both `loessConfidenceInterval`s
cover `C_X` and `C_Y` and `confirmContractingColliderByCI` triggers, both intervals exclude `0` and
`IsConfirmedContractingCollider C_X C_Y` holds. -/
theorem loess_bonferroni_contracting_collider_sound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C_hat_X C_hat_Y se_X se_Y : Ω → ℝ)
    (z_crit C_X C_Y : ℝ) {α : ℝ}
    (hmeasX : MeasurableSet {ω | C_X ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω)})
    (hmeasY : MeasurableSet {ω | C_Y ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)})
    (hcovX :
      μ.real {ω | C_X ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω)} ≤ bonferroniLevel α)
    (hcovY :
      μ.real {ω | C_Y ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)} ≤ bonferroniLevel α) :
    1 - α ≤ μ.real {ω | C_X ∈ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω) ∧
        C_Y ∈ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω)} ∧
      ∀ ω, C_X ∈ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω) →
        C_Y ∈ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω) →
        confirmContractingColliderByCI
          (C_hat_X ω - z_crit * se_X ω) (C_hat_Y ω - z_crit * se_Y ω) →
        (0 : ℝ) ∉ loessConfidenceInterval (C_hat_X ω) z_crit (se_X ω) ∧
          (0 : ℝ) ∉ loessConfidenceInterval (C_hat_Y ω) z_crit (se_Y ω) ∧
          IsConfirmedContractingCollider C_X C_Y :=
  ⟨bonferroni_loess_simultaneous_coverage_ge μ C_hat_X C_hat_Y se_X se_Y z_crit C_X C_Y
      hmeasX hmeasY hcovX hcovY,
    fun _ hX hY hCI ↦ isConfirmedContractingCollider_of_loessConfidenceInterval hCI hX hY⟩

/-- **Bonferroni simultaneous weighted LOESS soundness for expanding collider confirmation**: under
two-pathway Bonferroni non-coverage bounds `≤ bonferroniLevel α`, joint coverage holds with
probability at least `1 - α`, and on every sample outcome where both `loessConfidenceInterval`s
cover `CStar_X` and `CStar_Y` and `confirmExpandingColliderByCI` triggers, both intervals exclude
`0` and `IsConfirmedExpandingCollider CStar_X CStar_Y` holds. -/
theorem loess_bonferroni_expanding_collider_sound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (CStar_hat_X CStar_hat_Y se_X se_Y : Ω → ℝ)
    (z_crit CStar_X CStar_Y : ℝ) {α : ℝ}
    (hmeasX :
      MeasurableSet {ω | CStar_X ∉ loessConfidenceInterval (CStar_hat_X ω) z_crit (se_X ω)})
    (hmeasY :
      MeasurableSet {ω | CStar_Y ∉ loessConfidenceInterval (CStar_hat_Y ω) z_crit (se_Y ω)})
    (hcovX :
      μ.real {ω | CStar_X ∉ loessConfidenceInterval (CStar_hat_X ω) z_crit (se_X ω)} ≤
        bonferroniLevel α)
    (hcovY :
      μ.real {ω | CStar_Y ∉ loessConfidenceInterval (CStar_hat_Y ω) z_crit (se_Y ω)} ≤
        bonferroniLevel α) :
    1 - α ≤ μ.real {ω | CStar_X ∈ loessConfidenceInterval (CStar_hat_X ω) z_crit (se_X ω) ∧
        CStar_Y ∈ loessConfidenceInterval (CStar_hat_Y ω) z_crit (se_Y ω)} ∧
      ∀ ω, CStar_X ∈ loessConfidenceInterval (CStar_hat_X ω) z_crit (se_X ω) →
        CStar_Y ∈ loessConfidenceInterval (CStar_hat_Y ω) z_crit (se_Y ω) →
        confirmExpandingColliderByCI
          (CStar_hat_X ω + z_crit * se_X ω) (CStar_hat_Y ω + z_crit * se_Y ω) →
        (0 : ℝ) ∉ loessConfidenceInterval (CStar_hat_X ω) z_crit (se_X ω) ∧
          (0 : ℝ) ∉ loessConfidenceInterval (CStar_hat_Y ω) z_crit (se_Y ω) ∧
          IsConfirmedExpandingCollider CStar_X CStar_Y :=
  ⟨bonferroni_loess_simultaneous_coverage_ge μ CStar_hat_X CStar_hat_Y se_X se_Y z_crit
      CStar_X CStar_Y hmeasX hmeasY hcovX hcovY,
    fun _ hX hY hCI ↦ isConfirmedExpandingCollider_of_loessConfidenceInterval hCI hX hY⟩

/-! ### Non-Vacuity Bivariate Collider Witnesses on `[0, 1]²` -/

private lemma affineSlice_deriv (c d u : ℝ) : deriv (fun t : ℝ ↦ c * t + d) u = c :=
  (((hasDerivAt_id u).const_mul c).add_const d |>.congr_deriv (by ring)).deriv

private lemma integrableOn_neg_log_uniform_zero_one :
    IntegrableOn (fun u : ℝ ↦ -log (uniformCondDensity 0 1 u) * uniformCondDensity 0 1 u)
      (Set.Icc 0 1) volume := by
  refine (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun (fun u hu ↦ ?_) measurableSet_Icc
  rw [uniformCondDensity_of_mem zero_lt_one hu]; simp

private lemma integrableOn_log_abs_deriv_affine_uniform (c d : ℝ) :
    IntegrableOn (fun u : ℝ ↦ log |deriv (fun t ↦ c * t + d) u| * uniformCondDensity 0 1 u)
      (Set.Icc 0 1) volume := by
  refine (integrableOn_const (C := log |c|) (by simp)).congr_fun (fun u hu ↦ ?_) measurableSet_Icc
  rw [affineSlice_deriv, uniformCondDensity_of_mem zero_lt_one hu, sub_zero, inv_one, mul_one]

private lemma pointwiseCondAsymmetry_symmAffine_sliceX {c : ℝ} (hc : 0 < c) (y : ℝ) :
    pointwiseCondAsymmetry (fun u _ ↦ uniformCondDensity 0 1 u) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity (colliderSliceX fun x y ↦ c * x + c * y)
        (fun w z ↦ (z - c * w) / c) (fun u _ ↦ uniformCondDensity 0 1 u)
        (fun w ↦ colliderSliceX (fun x y ↦ c * x + c * y) w '' Set.Icc 0 1))
      (fun w ↦ colliderSliceX (fun x y ↦ c * x + c * y) w '' Set.Icc 0 1) y = -log c := by
  have hvol : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hinv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((colliderSliceX (fun x y ↦ c * x + c * y) y u) - c * y) / c = u := fun u _ ↦ by
    rw [colliderSliceX_def]; field_simp [hc.ne']; ring
  have hinj : InjOn (colliderSliceX (fun x y ↦ c * x + c * y) y) (Set.Icc 0 1) :=
    fun u₁ hu₁ u₂ hu₂ h ↦ by
      have h1 := hinv u₁ hu₁; have h2 := hinv u₂ hu₂; rw [h] at h1; linarith
  have hdiff : Differentiable ℝ (colliderSliceX (fun x y ↦ c * x + c * y) y) :=
    (differentiable_id.const_mul c).add_const (c * y)
  have hgrad : IntegrableOn
      (fun u ↦ log |deriv (colliderSliceX (fun x y ↦ c * x + c * y) y) u| *
        uniformCondDensity 0 1 u) (Set.Icc 0 1) volume :=
    integrableOn_log_abs_deriv_affine_uniform c (c * y)
  have hlog_grad : IntegrableOn
      (fun u ↦ log |deriv (colliderSliceX (fun x y ↦ c * x + c * y) y) u|)
      (Set.Icc 0 1) volume := by
    refine (integrableOn_const (C := log |c|) (by simp)).congr_fun (fun u _ ↦ ?_)
      measurableSet_Icc
    change log |c| = log |deriv (fun t ↦ c * t + c * y) u|
    rw [affineSlice_deriv]
  rw [pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
      (isCondDensityOn_uniform_Icc_zero_one y) (fun u _ ↦ (hdiff u).hasDerivAt.hasDerivWithinAt)
      hinj (fun u _ ↦ by
        change deriv (fun t ↦ c * t + c * y) u ≠ 0; rw [affineSlice_deriv]; exact hc.ne')
      hinv rfl integrableOn_neg_log_uniform_zero_one hgrad
      (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ y) hvol hlog_grad]
  change -meanLogAbsGrad (Set.Icc 0 1) (fun u ↦ c * u + c * y) = -log c
  rw [meanLogAbsGrad_affine hvol, abs_of_pos hc]

private lemma colliderSliceY_symmAffine_eq (c x : ℝ) :
    colliderSliceY (fun u v ↦ c * u + c * v) x = fun v ↦ c * v + c * x := by
  ext v; rw [colliderSliceY_def]; ring

private lemma pointwiseCondAsymmetry_symmAffine_sliceY {c : ℝ} (hc : 0 < c) (x : ℝ) :
    pointwiseCondAsymmetry (fun v _ ↦ uniformCondDensity 0 1 v) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity (colliderSliceY fun x y ↦ c * x + c * y)
        (fun w z ↦ (z - c * w) / c) (fun v _ ↦ uniformCondDensity 0 1 v)
        (fun w ↦ colliderSliceY (fun x y ↦ c * x + c * y) w '' Set.Icc 0 1))
      (fun w ↦ colliderSliceY (fun x y ↦ c * x + c * y) w '' Set.Icc 0 1) x = -log c := by
  have hvol : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hinv : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ((colliderSliceY (fun x y ↦ c * x + c * y) x v) - c * x) / c = v := fun v _ ↦ by
    rw [colliderSliceY_def]; field_simp [hc.ne']; ring
  have hinj : InjOn (colliderSliceY (fun x y ↦ c * x + c * y) x) (Set.Icc 0 1) :=
    fun v₁ hv₁ v₂ hv₂ h ↦ by
      have h1 := hinv v₁ hv₁; have h2 := hinv v₂ hv₂; rw [h] at h1; linarith
  have hdiff : Differentiable ℝ (colliderSliceY (fun x y ↦ c * x + c * y) x) := by
    rw [colliderSliceY_symmAffine_eq]; exact (differentiable_id.const_mul c).add_const (c * x)
  have hgrad : IntegrableOn
      (fun v ↦ log |deriv (colliderSliceY (fun x y ↦ c * x + c * y) x) v| *
        uniformCondDensity 0 1 v) (Set.Icc 0 1) volume := by
    rw [colliderSliceY_symmAffine_eq]; exact integrableOn_log_abs_deriv_affine_uniform c (c * x)
  have hlog_grad : IntegrableOn
      (fun v ↦ log |deriv (colliderSliceY (fun x y ↦ c * x + c * y) x) v|)
      (Set.Icc 0 1) volume := by
    rw [colliderSliceY_symmAffine_eq]
    refine (integrableOn_const (C := log |c|) (by simp)).congr_fun (fun v _ ↦ ?_)
      measurableSet_Icc
    rw [affineSlice_deriv]
  rw [pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
      (isCondDensityOn_uniform_Icc_zero_one x) (fun v _ ↦ (hdiff v).hasDerivAt.hasDerivWithinAt)
      hinj (fun v _ ↦ by
        rw [colliderSliceY_symmAffine_eq, affineSlice_deriv]; exact hc.ne')
      hinv rfl integrableOn_neg_log_uniform_zero_one hgrad
      (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ x) hvol hlog_grad,
    colliderSliceY_symmAffine_eq, meanLogAbsGrad_affine hvol, abs_of_pos hc]

/-- **Non-vacuity contracting collider witness on `[0, 1]²`**: the bivariate contracting mechanism
`g(x, y) = (1 / 2) * x + (1 / 2) * y` under `U(0, 1)` conditional densities satisfies
`IsContractingGF` on both slices, strictly positive pointwise conditional asymmetries via
`pointwise_contracting_collider_pos`, and population-level `IsConfirmedContractingCollider` via
`isConfirmedContractingCollider_of_uniform_margin`. -/
theorem exists_confirmed_contracting_collider_witness :
    ∃ g gInvX gInvY : ℝ → ℝ → ℝ,
      (∀ y ∈ Set.Icc (0 : ℝ) 1, IsContractingGF (Set.Icc 0 1) (colliderSliceX g y)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IsContractingGF (Set.Icc 0 1) (colliderSliceY g x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        0 < pointwiseCondAsymmetry (fun u _ ↦ uniformCondDensity 0 1 u) (fun _ ↦ Set.Icc 0 1)
              (pushforwardCondDensity (colliderSliceX g) gInvX
                (fun u _ ↦ uniformCondDensity 0 1 u)
                (fun w ↦ colliderSliceX g w '' Set.Icc 0 1))
              (fun w ↦ colliderSliceX g w '' Set.Icc 0 1) y ∧
        0 < pointwiseCondAsymmetry (fun v _ ↦ uniformCondDensity 0 1 v) (fun _ ↦ Set.Icc 0 1)
              (pushforwardCondDensity (colliderSliceY g) gInvY
                (fun v _ ↦ uniformCondDensity 0 1 v)
                (fun w ↦ colliderSliceY g w '' Set.Icc 0 1))
              (fun w ↦ colliderSliceY g w '' Set.Icc 0 1) x) ∧
      IsConfirmedContractingCollider
        (condAsymmetryCoeff (fun u _ ↦ uniformCondDensity 0 1 u) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity (colliderSliceX g) gInvX
            (fun u _ ↦ uniformCondDensity 0 1 u)
            (fun w ↦ colliderSliceX g w '' Set.Icc 0 1))
          (fun w ↦ colliderSliceX g w '' Set.Icc 0 1) (Set.Icc 0 1))
        (condAsymmetryCoeff (fun v _ ↦ uniformCondDensity 0 1 v) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity (colliderSliceY g) gInvY
            (fun v _ ↦ uniformCondDensity 0 1 v)
            (fun w ↦ colliderSliceY g w '' Set.Icc 0 1))
          (fun w ↦ colliderSliceY g w '' Set.Icc 0 1) (Set.Icc 0 1)) := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y
  let gInv : ℝ → ℝ → ℝ := fun w z ↦ (z - (1 / 2 : ℝ) * w) / (1 / 2 : ℝ)
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hcontX : ∀ y : ℝ, IsContractingGF (Set.Icc 0 1) (colliderSliceX g y) := fun y ↦ by
    change IsContractingGF (Set.Icc 0 1) (fun u ↦ (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * y)
    exact isContractingGF_affine_Icc zero_lt_one hc.ne' (by norm_num)
  have hcontY : ∀ x : ℝ, IsContractingGF (Set.Icc 0 1) (colliderSliceY g x) := fun x ↦ by
    rw [colliderSliceY_symmAffine_eq]
    exact isContractingGF_affine_Icc zero_lt_one hc.ne' (by norm_num)
  refine ⟨g, gInv, gInv, fun y _ ↦ hcontX y, fun x _ ↦ hcontY x, fun x _ y _ ↦ ?_,
    isConfirmedContractingCollider_of_uniform_margin
      (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
      (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
      (by rw [one_div, log_inv, neg_neg]; exact log_pos one_lt_two)
      (by rw [one_div, log_inv, neg_neg]; exact log_pos one_lt_two)
      (fun y _ ↦ (pointwiseCondAsymmetry_symmAffine_sliceX hc y).ge)
      (fun x _ ↦ (pointwiseCondAsymmetry_symmAffine_sliceY hc x).ge)⟩
  have hdiffX : Differentiable ℝ (colliderSliceX g y) :=
    (differentiable_id.const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * y)
  have hdiffY : Differentiable ℝ (colliderSliceY g x) := by
    rw [colliderSliceY_symmAffine_eq]
    exact (differentiable_id.const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * x)
  have hinvX : ∀ u ∈ Set.Icc (0 : ℝ) 1, gInv y (colliderSliceX g y u) = u := fun u _ ↦ by
    change ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * y - (1 / 2 : ℝ) * y) / (1 / 2 : ℝ) = u; ring
  have hinvY : ∀ v ∈ Set.Icc (0 : ℝ) 1, gInv x (colliderSliceY g x v) = v := fun v _ ↦ by
    change ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * v - (1 / 2 : ℝ) * x) / (1 / 2 : ℝ) = v; ring
  exact pointwise_contracting_collider_pos
    (isCondDensityOn_uniform_Icc_zero_one y) (fun u _ ↦ (hdiffX u).hasDerivAt.hasDerivWithinAt)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      have h1 := hinvX u₁ hu₁; have h2 := hinvX u₂ hu₂; rw [h] at h1; linarith)
    hinvX rfl integrableOn_neg_log_uniform_zero_one
    (integrableOn_log_abs_deriv_affine_uniform (1 / 2) ((1 / 2) * y))
    (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ y) (hcontX y)
    (isCondDensityOn_uniform_Icc_zero_one x) (fun v _ ↦ (hdiffY v).hasDerivAt.hasDerivWithinAt)
    (fun v₁ hv₁ v₂ hv₂ h ↦ by
      have h1 := hinvY v₁ hv₁; have h2 := hinvY v₂ hv₂; rw [h] at h1; linarith)
    hinvY rfl integrableOn_neg_log_uniform_zero_one
    (by rw [colliderSliceY_symmAffine_eq]
        exact integrableOn_log_abs_deriv_affine_uniform (1 / 2) ((1 / 2) * x))
    (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ x) (hcontY x)

/-- **Non-vacuity expanding collider witness on `[0, 1]²`**: the bivariate expanding mechanism
`g(x, y) = 2 * x + 2 * y` under `U(0, 1)` conditional densities satisfies `IsExpandingGF` on both
slices, strictly negative pointwise conditional asymmetries via `pointwise_expanding_collider_neg`,
and population-level `IsConfirmedExpandingCollider` via
`isConfirmedExpandingCollider_of_uniform_margin`. -/
theorem exists_confirmed_expanding_collider_witness :
    ∃ g gInvX gInvY : ℝ → ℝ → ℝ,
      (∀ y ∈ Set.Icc (0 : ℝ) 1, IsExpandingGF (Set.Icc 0 1) (colliderSliceX g y)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IsExpandingGF (Set.Icc 0 1) (colliderSliceY g x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        pointwiseCondAsymmetry (fun u _ ↦ uniformCondDensity 0 1 u) (fun _ ↦ Set.Icc 0 1)
              (pushforwardCondDensity (colliderSliceX g) gInvX
                (fun u _ ↦ uniformCondDensity 0 1 u)
                (fun w ↦ colliderSliceX g w '' Set.Icc 0 1))
              (fun w ↦ colliderSliceX g w '' Set.Icc 0 1) y < 0 ∧
        pointwiseCondAsymmetry (fun v _ ↦ uniformCondDensity 0 1 v) (fun _ ↦ Set.Icc 0 1)
              (pushforwardCondDensity (colliderSliceY g) gInvY
                (fun v _ ↦ uniformCondDensity 0 1 v)
                (fun w ↦ colliderSliceY g w '' Set.Icc 0 1))
              (fun w ↦ colliderSliceY g w '' Set.Icc 0 1) x < 0) ∧
      IsConfirmedExpandingCollider
        (condAsymmetryCoeffStar (fun u _ ↦ uniformCondDensity 0 1 u) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity (colliderSliceX g) gInvX
            (fun u _ ↦ uniformCondDensity 0 1 u)
            (fun w ↦ colliderSliceX g w '' Set.Icc 0 1))
          (fun w ↦ colliderSliceX g w '' Set.Icc 0 1) (Set.Icc 0 1))
        (condAsymmetryCoeffStar (fun v _ ↦ uniformCondDensity 0 1 v) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity (colliderSliceY g) gInvY
            (fun v _ ↦ uniformCondDensity 0 1 v)
            (fun w ↦ colliderSliceY g w '' Set.Icc 0 1))
          (fun w ↦ colliderSliceY g w '' Set.Icc 0 1) (Set.Icc 0 1)) := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ 2 * x + 2 * y
  let gInv : ℝ → ℝ → ℝ := fun w z ↦ (z - 2 * w) / 2
  have hc : (0 : ℝ) < 2 := zero_lt_two
  have hexpX : ∀ y : ℝ, IsExpandingGF (Set.Icc 0 1) (colliderSliceX g y) := fun y ↦ by
    change IsExpandingGF (Set.Icc 0 1) (fun u ↦ 2 * u + 2 * y)
    exact isExpandingGF_affine_Icc zero_lt_one (by norm_num)
  have hexpY : ∀ x : ℝ, IsExpandingGF (Set.Icc 0 1) (colliderSliceY g x) := fun x ↦ by
    rw [colliderSliceY_symmAffine_eq]
    exact isExpandingGF_affine_Icc zero_lt_one (by norm_num)
  refine ⟨g, gInv, gInv, fun y _ ↦ hexpX y, fun x _ ↦ hexpY x, fun x _ y _ ↦ ?_,
    isConfirmedExpandingCollider_of_uniform_margin
      (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
      (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
      (log_pos one_lt_two) (log_pos one_lt_two)
      (fun y _ ↦ (pointwiseCondAsymmetry_symmAffine_sliceX hc y).le)
      (fun x _ ↦ (pointwiseCondAsymmetry_symmAffine_sliceY hc x).le)⟩
  have hdiffX : Differentiable ℝ (colliderSliceX g y) :=
    (differentiable_id.const_mul (2 : ℝ)).add_const (2 * y)
  have hdiffY : Differentiable ℝ (colliderSliceY g x) := by
    rw [colliderSliceY_symmAffine_eq]
    exact (differentiable_id.const_mul (2 : ℝ)).add_const (2 * x)
  have hinvX : ∀ u ∈ Set.Icc (0 : ℝ) 1, gInv y (colliderSliceX g y u) = u := fun u _ ↦ by
    change (2 * u + 2 * y - 2 * y) / 2 = u; ring
  have hinvY : ∀ v ∈ Set.Icc (0 : ℝ) 1, gInv x (colliderSliceY g x v) = v := fun v _ ↦ by
    change (2 * x + 2 * v - 2 * x) / 2 = v; ring
  exact pointwise_expanding_collider_neg
    (isCondDensityOn_uniform_Icc_zero_one y) (fun u _ ↦ (hdiffX u).hasDerivAt.hasDerivWithinAt)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      have h1 := hinvX u₁ hu₁; have h2 := hinvX u₂ hu₂; rw [h] at h1; linarith)
    hinvX rfl integrableOn_neg_log_uniform_zero_one
    (integrableOn_log_abs_deriv_affine_uniform 2 (2 * y))
    (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ y) (hexpX y)
    (isCondDensityOn_uniform_Icc_zero_one x) (fun v _ ↦ (hdiffY v).hasDerivAt.hasDerivWithinAt)
    (fun v₁ hv₁ v₂ hv₂ h ↦ by
      have h1 := hinvY v₁ hv₁; have h2 := hinvY v₂ hv₂; rw [h] at h1; linarith)
    hinvY rfl integrableOn_neg_log_uniform_zero_one
    (by rw [colliderSliceY_symmAffine_eq]
        exact integrableOn_log_abs_deriv_affine_uniform 2 (2 * x))
    (isFunctionallyOrthogonal_of_uniform_Icc_zero_one _ x) (hexpY x)

end Papers.arxiv_2502_10317
