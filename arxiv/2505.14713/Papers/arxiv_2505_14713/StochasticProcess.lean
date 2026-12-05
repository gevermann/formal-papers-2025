module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.Defs
public import Papers.arxiv_2505_14713.MarginalFunctions
public import Papers.arxiv_2505_14713.ModeClassification
public import Papers.arxiv_2505_14713.QuantileFitAndSpatialKernels
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# κ-Lognormal Stochastic Processes, Joint Density, and Warped GPR

Formalization of Section 4 (`\label{sec:kp-lognormal-process}`, L1188–1315) of `arXiv:2505.14713v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **κ-lognormal stochastic processes (`defi:kln-ssp`)**: covariance-kernel extraction, univariate
   `IsKappaLogNormalRV` marginals, and finite-sample multivariate Gaussian warped laws.
2. **Jacobi's multivariate theorem (`theorem:Jacobi-mult`, Eqs. 43–44b)**: measure pushforward,
   `HasLaw`, and `HasPDF` transformation for bijective differentiable maps between open domains on
   `EuclideanSpace ℝ ι`.
3. **Multivariate joint PDF (Eq. 45)**: positive-orthant Fréchet derivative of coordinatewise
   `Real.kappaLog κ`, Jacobian determinant `2 ^ (-N) ∏ (x_i^(κ-1) + x_i^(-κ-1))`, explicit
   `kappaLogNormalJointPDF` density identity, and `HasPDF` for finite-dimensional sample vectors.
4. **Warped Gaussian process regression (`ssec:warped-GPR`, Eqs. 46–50)**: noisy latent conditioning
   via `TauCeti.Probability.condDistrib_multivariateGaussian`, simple-kriging predictive mean
   `μ_*` and Schur-complement variance `σ_*^2`, observation-space predictive law and PDF,
   quantile invariance, `(1 - α)` prediction intervals, and Eq. (50) finite-root mode bound.
5. **Non-vacuity witness**: two-site + target spatial anisotropic exponential/Matérn `ν = 1/2`
   witness with `PosDef` covariances, `HasPDF`, and exact `95%` prediction interval.

## Main declarations

* `Papers.arxiv_2505_14713.isKappaLogNormalProcess_isCovarianceKernel`,
  `Papers.arxiv_2505_14713.hasLaw_toLp_of_isKappaLogNormalProcess`,
  `Papers.arxiv_2505_14713.isKappaLogNormalProcess_marginal_laws`: ambient probability measure,
  covariance kernel extraction, univariate `IsKappaLogNormalRV` marginals, and finite-sample
  warped Gaussian laws for `IsKappaLogNormalProcess` (`defi:kln-ssp`).
* `Papers.arxiv_2505_14713.map_withDensity_jacobi`,
  `Papers.arxiv_2505_14713.hasLaw_jacobi_of_hasLaw_withDensity`,
  `Papers.arxiv_2505_14713.hasPDF_jacobi_of_hasLaw_withDensity`: measure pushforward, `HasLaw`,
  and `HasPDF` / Radon–Nikodym `pdf` forms of Jacobi's multivariate transformation (Eqs. 43–44b).
* `Papers.arxiv_2505_14713.hasFDerivAt_kappaLog_toLp`,
  `Papers.arxiv_2505_14713.det_kappaLog_jacobian`,
  `Papers.arxiv_2505_14713.map_kappaExp_multivariateGaussian_eq_withDensity`,
  `Papers.arxiv_2505_14713.kappaLogNormalJointPDFReal_eq_inv_mul`,
  `Papers.arxiv_2505_14713.hasPDF_of_isKappaLogNormalProcess`: positive-orthant Jacobian of
  `Real.kappaLog κ` and `HasLaw` / `HasPDF` for `kappaLogNormalJointPDF` (Eq. 45).
* `Papers.arxiv_2505_14713.warpedGPRJointCov`, `Papers.arxiv_2505_14713.warpedGPRPredMean`,
  `Papers.arxiv_2505_14713.warpedGPRPredVar`: warped GPR noisy block covariance matrix, latent
  predictive mean `μ_*` (Eq. 46), and Schur-complement predictive variance `σ_*^2` (Eq. 47), with
  bridges to `simpleKrigingMean` / `simpleKrigingPredCov` and positivity bounds.
* `Papers.arxiv_2505_14713.warpedGPR_joint_hasLaw`,
  `Papers.arxiv_2505_14713.warpedGPR_condDistrib_latent`,
  `Papers.arxiv_2505_14713.warpedGPR_condDistrib_obs`: joint Gaussian law and exact conditional
  predictive distributions in latent space (`gaussianReal μ_* v_*`, Eqs. 46–47) and observation
  space (`kappaLogNormalMeasure μ_* v_* κ` with `HasPDF` and `kappaLogNormalPDF`, Eq. 48).
* `Papers.arxiv_2505_14713.quantileInvariance_kappaExp`,
  `Papers.arxiv_2505_14713.warpedGPR_predictionInterval_measure`: `Real.kappaExp κ` quantile
  invariance, median predictor `exp_κ(μ_*)`, and exact `(1 - α)` prediction interval mass (Eq. 49).
* `Papers.arxiv_2505_14713.warpedGPR_modePredictor_charPoly_roots`: positive-root mode predictor
  set `S` from `kappaLogNormalCharPoly` with `1 ≤ S.card ≤ 3`, critical-point property, and global
  maximality of `kappaLogNormalPDFReal μ_* σ_* κ` (Eq. 50).
* `Papers.arxiv_2505_14713.warpedGPR_fin_two_witness`: two-site spatial warped GPR non-vacuity
  witness using `anisoExpCovKernel` / `anisoMaternCovKernel` (`ν = 1/2`) with `PosDef` covariances,
  `HasPDF`, conditional observation law, and a `95%` prediction interval.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Section 4 (`\label{sec:kp-lognormal-process}`, L1188–1315), Definition `\label{defi:kln-ssp}`,
  Theorem `\label{theorem:Jacobi-mult}` (Eqs. 43–44b), Eq. `\label{eq:klogn-pdf-joint}` (Eq. 45),
  Section `\label{ssec:warped-GPR}` (Eqs. 46–50, Remark `Mode predictor`).

## Formalization notes

None for the formalization in this file; in Eq. (48) (`\label{eq:predictive-marginal}`, L1293),
`\lnk (x)_{\ast}` denotes `\lnk (x_{\ast})`, matching `kappaLogNormalPDFReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_14713

/-! ### 1. κ-Lognormal stochastic process marginals (Definition `defi:kln-ssp`) -/

/-- Any `IsKappaLogNormalProcess` induces a probability ambient measure `P` and a valid
covariance kernel `C_Y` (positive semidefinite on every finite site configuration). -/
theorem isKappaLogNormalProcess_isCovarianceKernel {Ω D : Type*} [MeasurableSpace Ω]
    {X : D → Ω → ℝ} {P : Measure Ω} {m : D → ℝ} {C_Y : D → D → ℝ} {κ : ℝ}
    (hX : IsKappaLogNormalProcess X P m C_Y κ) :
    IsProbabilityMeasure P ∧ IsCovarianceKernel C_Y := by
  rw [isKappaLogNormalProcess_def] at hX
  obtain ⟨Y, hY, _⟩ := hX
  exact ⟨hY.isGaussianProcess.isProbabilityMeasure, hY.isCovarianceKernel⟩

/-- Finite-dimensional `EuclideanSpace` marginal laws of `IsKappaLogNormalProcess`: the warped
vector `ln_κ ∘ X(sites)` is multivariate Gaussian and `X(sites)` is its `exp_κ` pushforward. -/
theorem hasLaw_toLp_of_isKappaLogNormalProcess {Ω D ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {X : D → Ω → ℝ} {P : Measure Ω} {m : D → ℝ}
    {C_Y : D → D → ℝ} {κ : ℝ} (hX : IsKappaLogNormalProcess X P m C_Y κ) (sites : ι → D) :
    let mVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (sites i)
    let CMat : Matrix ι ι ℝ := Matrix.of fun i j ↦ C_Y (sites i) (sites j)
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X (sites i) ω))
        (multivariateGaussian mVec CMat) P ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω)
        ((multivariateGaussian mVec CMat).map
          fun y ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (y i)) P := by
  intro mVec CMat
  obtain ⟨hpos, hlog⟩ := (isKappaLogNormalProcess_iff_kappaLog X P m C_Y κ).mp hX
  have hY : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X (sites i) ω))
      (multivariateGaussian mVec CMat) P := hlog.hasLaw_toLp sites
  refine ⟨hY, ?_⟩
  let gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (y i)
  have hgInv : Continuous gInv :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (Real.continuous_kappaExp κ).comp (PiLp.continuous_apply 2 _ i))
  have hcomp : (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω) =
      gInv ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X (sites i) ω) := by
    ext ω i
    exact (Real.kappaExp_kappaLog κ (hpos (sites i) ω)).symm
  rw [hcomp]
  exact ⟨hgInv.measurable.comp_aemeasurable hY.aemeasurable, by
    change P.map (gInv ∘ _) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hgInv.measurable.aemeasurable hY.aemeasurable,
      hY.map_eq]⟩

/-- General marginal and finite-dimensional laws of an `IsKappaLogNormalProcess`: strict
positivity, univariate `IsKappaLogNormalRV` at every `s`, and finite-sample warped Gaussian law. -/
theorem isKappaLogNormalProcess_marginal_laws {Ω D : Type*} [MeasurableSpace Ω]
    {X : D → Ω → ℝ} {P : Measure Ω} {m : D → ℝ} {C_Y : D → D → ℝ} {κ : ℝ}
    (hX : IsKappaLogNormalProcess X P m C_Y κ) :
    (∀ s ω, 0 < X s ω) ∧
      (∀ s, IsKappaLogNormalRV (X s) P (m s) (C_Y s s).toNNReal κ) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (sites : ι → D),
        HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X (sites i) ω))
          (multivariateGaussian (WithLp.toLp 2 fun i ↦ m (sites i))
            (Matrix.of fun i j ↦ C_Y (sites i) (sites j))) P := by
  have hX' := hX
  rw [isKappaLogNormalProcess_def] at hX'
  obtain ⟨Y, hY, hXY⟩ := hX'
  refine ⟨fun s ω ↦ by rw [hXY]; exact Real.kappaExp_pos κ _, fun s ↦ ?_,
    fun sites ↦ (hasLaw_toLp_of_isKappaLogNormalProcess hX sites).1⟩
  have heq : X s = fun ω ↦ Real.kappaExp κ (Y s ω) := funext (hXY s)
  rw [heq]
  exact isKappaLogNormalRV_comp_kappaExp (hY.hasLaw_eval s) κ

/-- Stationary specialization (`m = fun _ ↦ μ`, `C_Y s s = σ ^ 2`) of
`isKappaLogNormalProcess_marginal_laws` (`defi:kln-ssp`, L1207). -/
theorem isKappaLogNormalProcess_stationary_marginal_laws {Ω D : Type*} [MeasurableSpace Ω]
    {X : D → Ω → ℝ} {P : Measure Ω} {μ σ : ℝ} {C_Y : D → D → ℝ} {κ : ℝ}
    (hX : IsKappaLogNormalProcess X P (fun _ ↦ μ) C_Y κ) (hdiag : ∀ s, C_Y s s = σ ^ 2) :
    (∀ s ω, 0 < X s ω) ∧
      (∀ s, IsKappaLogNormalRV (X s) P μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) ∧
      (∀ s, HasLaw (fun ω ↦ Real.kappaLog κ (X s ω))
        (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (sites : ι → D),
        HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X (sites i) ω))
          (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ)
            (Matrix.of fun i j ↦ C_Y (sites i) (sites j))) P := by
  obtain ⟨hpos, hm, hvec⟩ := isKappaLogNormalProcess_marginal_laws hX
  have hv : ∀ s, (C_Y s s).toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ := fun s ↦
    Subtype.ext (by simp [hdiag s, sq_nonneg σ])
  refine ⟨hpos, fun s ↦ ?_, fun s ↦ ?_, hvec⟩
  · simpa only [hv s] using hm s
  · simpa only [hv s] using hasLaw_kappaLog_of_isKappaLogNormalRV (hm s)

/-! ### 2. Jacobi's multivariate theorem (`theorem:Jacobi-mult`, Eqs. 43–44b) -/

private lemma inter_preimage_piecewise_eq {ι : Type*}
    {U V : Set (EuclideanSpace ℝ ι)} [DecidablePred (· ∈ V)]
    {g gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg_img : g '' U = V)
    (hgInv : ∀ x ∈ U, gInv (g x) = x) (A : Set (EuclideanSpace ℝ ι)) :
    V ∩ V.piecewise gInv 0 ⁻¹' A = g '' (U ∩ A) := by
  ext y
  by_cases hy : y ∈ V
  · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hy,
      Set.mem_image, hy, true_and]
    constructor
    · intro hgA
      obtain ⟨x, hxU, rfl⟩ := hg_img ▸ hy
      exact ⟨x, ⟨hxU, by rwa [hgInv x hxU] at hgA⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hxA⟩, rfl⟩
      rwa [hgInv x hxU]
  · simp only [Set.mem_inter_iff, hy, false_and, Set.mem_image, false_iff, not_exists, not_and]
    rintro x ⟨hxU, _⟩ rfl
    exact hy (hg_img ▸ Set.mem_image_of_mem g hxU)

private lemma measurable_piecewise_inv {ι : Type*} [Finite ι]
    {U V : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) [DecidablePred (· ∈ V)]
    {g gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hg' : ∀ x ∈ U, HasFDerivAt g (g' x) x) (hg_inj : Set.InjOn g U) (hg_img : g '' U = V)
    (hgInv : ∀ x ∈ U, gInv (g x) = x) :
    Measurable (V.piecewise gInv 0) := by
  cases nonempty_fintype ι
  have hg'_within : ∀ x ∈ U, HasFDerivWithinAt g (g' x) U x := fun x hx ↦
    (hg' x hx).hasFDerivWithinAt
  have hV : MeasurableSet V := hg_img ▸ measurable_image_of_fderivWithin hU.measurableSet
    hg'_within hg_inj
  refine measurable_of_isOpen fun A hA ↦ ?_
  have hpre_eq : V.piecewise gInv 0 ⁻¹' A =
      (g '' (U ∩ A)) ∪ (Vᶜ ∩ (fun _ : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι)) ⁻¹' A) := by
    rw [← inter_preimage_piecewise_eq hg_img hgInv A]
    ext y
    by_cases hy : y ∈ V <;> simp [hy]
  rw [hpre_eq]
  exact (measurable_image_of_fderivWithin (hU.measurableSet.inter hA.measurableSet)
    (fun x hx ↦ (hg'_within x hx.1).mono Set.inter_subset_left)
    (hg_inj.mono Set.inter_subset_left)).union (hV.compl.inter (measurable_const hA.measurableSet))

/-- **Jacobi's multivariate density transformation (`theorem:Jacobi-mult`, Eqs. 43–44b)**:
if `g` is differentiable and injective on open `U ⊆ EuclideanSpace ℝ ι` mapping `U` onto `V`
with inverse `gInv` (`∀ x ∈ U, gInv (g x) = x`), then pushing `(volume.restrict V).withDensity f_Y`
forward along `gInv` yields `(volume.restrict U).withDensity (fun x ↦ |det (g' x)| * f_Y (g x))`. -/
theorem map_withDensity_jacobi {ι : Type*} [Fintype ι]
    {U V : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {g gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hg' : ∀ x ∈ U, HasFDerivAt g (g' x) x) (hg_inj : Set.InjOn g U) (hg_img : g '' U = V)
    (hgInv : ∀ x ∈ U, gInv (g x) = x) (f_Y : EuclideanSpace ℝ ι → ℝ≥0∞) :
    ((volume.restrict V).withDensity f_Y).map gInv =
      (volume.restrict U).withDensity fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x) := by
  classical
  have hg'_within : ∀ x ∈ U, HasFDerivWithinAt g (g' x) U x := fun x hx ↦
    (hg' x hx).hasFDerivWithinAt
  have hV : MeasurableSet V := hg_img ▸ measurable_image_of_fderivWithin hU.measurableSet
    hg'_within hg_inj
  set gInvTilde := V.piecewise gInv 0
  have hgInvTilde : Measurable gInvTilde :=
    measurable_piecewise_inv hU hg' hg_inj hg_img hgInv
  have hae_inv : gInvTilde =ᵐ[(volume.restrict V).withDensity f_Y] gInv := by
    filter_upwards [(withDensity_absolutelyContinuous (volume.restrict V) f_Y)
      (ae_restrict_mem hV)] with y hy
    exact Set.piecewise_eq_of_mem _ _ _ hy
  rw [← Measure.map_congr hae_inv]
  ext A hA
  rw [Measure.map_apply hgInvTilde hA, withDensity_apply _ (hgInvTilde hA),
    withDensity_apply _ hA, Measure.restrict_restrict (hgInvTilde hA),
    Measure.restrict_restrict hA, Set.inter_comm (gInvTilde ⁻¹' A) V,
    inter_preimage_piecewise_eq hg_img hgInv A,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hU.measurableSet.inter hA)
      (fun x hx ↦ (hg'_within x hx.1).mono Set.inter_subset_left)
      (hg_inj.mono Set.inter_subset_left) f_Y,
    Set.inter_comm U A]

/-- Law-level version of Jacobi's multivariate transformation (`theorem:Jacobi-mult`):
if `Y` has law `(volume.restrict V).withDensity f_Y`, then `gInv ∘ Y` has law
`(volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x))`. -/
theorem hasLaw_jacobi_of_hasLaw_withDensity {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {U V : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {g gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hg' : ∀ x ∈ U, HasFDerivAt g (g' x) x) (hg_inj : Set.InjOn g U) (hg_img : g '' U = V)
    (hgInv : ∀ x ∈ U, gInv (g x) = x) {f_Y : EuclideanSpace ℝ ι → ℝ≥0∞}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y ((volume.restrict V).withDensity f_Y) P) :
    HasLaw (gInv ∘ Y)
      ((volume.restrict U).withDensity fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x)) P := by
  classical
  have hV : MeasurableSet V := hg_img ▸ measurable_image_of_fderivWithin hU.measurableSet
    (fun x hx ↦ (hg' x hx).hasFDerivWithinAt) hg_inj
  set gInvTilde := V.piecewise gInv 0
  have hgInvTilde : Measurable gInvTilde :=
    measurable_piecewise_inv hU hg' hg_inj hg_img hgInv
  have hae_inv : gInvTilde =ᵐ[(volume.restrict V).withDensity f_Y] gInv := by
    filter_upwards [(withDensity_absolutelyContinuous (volume.restrict V) f_Y)
      (ae_restrict_mem hV)] with y hy
    exact Set.piecewise_eq_of_mem _ _ _ hy
  have hae_P : gInvTilde ∘ Y =ᵐ[P] gInv ∘ Y :=
    ae_of_ae_map (p := fun y ↦ gInvTilde y = gInv y) hY.aemeasurable
      (by rw [hY.map_eq]; exact hae_inv)
  have hm : AEMeasurable (gInv ∘ Y) P :=
    (hgInvTilde.comp_aemeasurable hY.aemeasurable).congr hae_P
  refine ⟨hm, ?_⟩
  rw [← Measure.map_congr hae_P,
    ← AEMeasurable.map_map_of_aemeasurable hgInvTilde.aemeasurable hY.aemeasurable,
    hY.map_eq, Measure.map_congr hae_inv]
  exact map_withDensity_jacobi hU hg' hg_inj hg_img hgInv f_Y

private lemma aemeasurable_indicator_of_restrict {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {U : Set E} (hU : MeasurableSet U) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict U)) :
    AEMeasurable (U.indicator f) μ := by
  refine ⟨U.indicator (hf.mk f), (hf.measurable_mk).indicator hU, ?_⟩
  have hae := (ae_restrict_iff' hU).mp hf.ae_eq_mk
  filter_upwards [hae] with x hx
  by_cases hxU : x ∈ U
  · simp [Set.indicator_of_mem hxU, hx hxU]
  · simp [Set.indicator_of_notMem hxU]

/-- Density (`HasPDF` and Radon–Nikodym `pdf`) form of Jacobi's multivariate transformation
(`theorem:Jacobi-mult`, Eqs. 43–44b). -/
theorem hasPDF_jacobi_of_hasLaw_withDensity {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {U V : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {g gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hg' : ∀ x ∈ U, HasFDerivAt g (g' x) x) (hg_inj : Set.InjOn g U) (hg_img : g '' U = V)
    (hgInv : ∀ x ∈ U, gInv (g x) = x) {f_Y : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf_Y : AEMeasurable f_Y (volume.restrict V)) {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y ((volume.restrict V).withDensity f_Y) P) :
    HasPDF (gInv ∘ Y) P volume ∧
      pdf (gInv ∘ Y) P volume =ᵐ[volume]
        U.indicator fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x) := by
  classical
  have hlaw := hasLaw_jacobi_of_hasLaw_withDensity hU hg' hg_inj hg_img hgInv hY
  rw [← withDensity_indicator hU.measurableSet] at hlaw
  have hg'_within : ∀ x ∈ U, HasFDerivWithinAt g (g' x) U x := fun x hx ↦
    (hg' x hx).hasFDerivWithinAt
  have hV : MeasurableSet V := hg_img ▸ measurable_image_of_fderivWithin hU.measurableSet
    hg'_within hg_inj
  have hdet_ae : AEMeasurable (fun x ↦ ENNReal.ofReal |(g' x).det|) (volume.restrict U) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hU.measurableSet hg'_within
  let fY' := hf_Y.mk f_Y
  have hfY'_meas : Measurable fY' := hf_Y.measurable_mk
  have hfY_ae : f_Y =ᵐ[volume.restrict V] fY' := hf_Y.ae_eq_mk
  have hg_cont : ContinuousOn g U := fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt
  let gTilde := U.piecewise g 0
  have hgTilde : Measurable gTilde :=
    ContinuousOn.measurable_piecewise hg_cont continuous_zero.continuousOn hU.measurableSet
  have hnull_V : volume {y ∈ V | f_Y y ≠ fY' y} = 0 := by
    have h0 := ae_iff.mp ((ae_restrict_iff' hV).mp hfY_ae)
    simpa [Set.ofPred_and] using h0
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hnull_V
  let S : Set (EuclideanSpace ℝ ι) := U ∩ gTilde ⁻¹' N
  have hS_meas : MeasurableSet S := hU.measurableSet.inter (hgTilde hN_meas)
  have hS_sub : S ⊆ U := Set.inter_subset_left
  have hS_img : g '' S ⊆ N := by
    rintro y ⟨x, hxS, rfl⟩
    have hxN : gTilde x ∈ N := hxS.2
    have hgTx : gTilde x = g x := Set.piecewise_eq_of_mem _ _ _ hxS.1
    rwa [hgTx] at hxN
  have hdet_S : ∫⁻ x in S, ENNReal.ofReal |(g' x).det| ∂volume = 0 := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hS_meas
      (fun x hx ↦ (hg'_within x hx.1).mono hS_sub) (hg_inj.mono hS_sub)]
    exact measure_mono_null hS_img hN_vol
  have hdet_ae_S : ∀ᵐ x ∂volume.restrict S, ENNReal.ofReal |(g' x).det| = 0 :=
    (lintegral_eq_zero_iff' (hdet_ae.mono_measure (Measure.restrict_mono hS_sub le_rfl))).mp hdet_S
  have hdet_ae_all : ∀ᵐ x ∂volume, x ∈ S → ENNReal.ofReal |(g' x).det| = 0 :=
    (ae_restrict_iff' hS_meas).mp hdet_ae_S
  have hfg_ae : (fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x)) =ᵐ[volume.restrict U]
      fun x ↦ ENNReal.ofReal |(g' x).det| * fY' (gTilde x) := by
    filter_upwards [ae_restrict_of_ae hdet_ae_all, ae_restrict_mem hU.measurableSet]
      with x hxS hxU
    have hgTx : gTilde x = g x := Set.piecewise_eq_of_mem _ _ _ hxU
    rw [hgTx]
    by_cases hxN : g x ∈ N
    · have hmem : x ∈ S := ⟨hxU, by simp only [Set.mem_preimage, hgTx, hxN]⟩
      rw [hxS hmem, zero_mul, zero_mul]
    · have hnot : g x ∉ {y ∈ V | f_Y y ≠ fY' y} := fun h ↦ hxN (hN_sub h)
      simp only [Set.mem_ofPred_eq, hg_img ▸ Set.mem_image_of_mem g hxU, true_and, not_not] at hnot
      rw [hnot]
  have hfY'_comp : Measurable (fun x ↦ fY' (gTilde x)) := hfY'_meas.comp hgTilde
  have hm_restrict : AEMeasurable (fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x))
      (volume.restrict U) :=
    (hdet_ae.mul hfY'_comp.aemeasurable).congr hfg_ae.symm
  have hm_ind : AEMeasurable
      (U.indicator fun x ↦ ENNReal.ofReal |(g' x).det| * f_Y (g x)) volume :=
    aemeasurable_indicator_of_restrict hU.measurableSet hm_restrict
  exact ⟨TauCeti.Probability.hasPDF_of_hasLaw_withDensity hm_ind hlaw,
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hm_ind hlaw⟩

/-! ### 3. Joint PDF of `κ`-lognormal processes (Eq. 45) -/

/-- Nonnegativity of `kappaLogNormalJointPDFReal` for all `m`, `C_Y`, `κ`, `x`. -/
theorem kappaLogNormalJointPDFReal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ kappaLogNormalJointPDFReal m C_Y κ x := by
  by_cases hx : ∀ i, 0 < x i
  · rw [kappaLogNormalJointPDFReal_of_pos m C_Y κ hx]
    have hpdf := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m C_Y
      (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i))
    have hprod : 0 ≤ ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1)) :=
      Finset.prod_nonneg fun i _ ↦ add_nonneg (Real.rpow_nonneg (hx i).le _)
        (Real.rpow_nonneg (hx i).le _)
    positivity
  · rw [kappaLogNormalJointPDFReal_of_not_pos m C_Y κ hx]

/-- Measurability of `kappaLogNormalJointPDFReal`. -/
@[fun_prop]
theorem measurable_kappaLogNormalJointPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) :
    Measurable (kappaLogNormalJointPDFReal m C_Y κ) := by
  classical
  have hopen : IsOpen {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} := by
    rw [show {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} =
        ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Set.Ioi 0 by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
  have hfun : kappaLogNormalJointPDFReal m C_Y κ =
      fun x ↦ if x ∈ {z : EuclideanSpace ℝ ι | ∀ i, 0 < z i} then
        (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
          TauCeti.Probability.multivariateGaussianPDFReal m C_Y
            (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) *
            ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1)) else 0 :=
    funext (kappaLogNormalJointPDFReal_def m C_Y κ)
  rw [hfun]
  refine Measurable.ite hopen.measurableSet ?_ measurable_const
  have hm_log : Measurable fun x : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦
      (Real.measurable_kappaLog κ).comp (PiLp.continuous_apply 2 _ i).measurable)
  exact (measurable_const.mul
    ((TauCeti.Probability.measurable_multivariateGaussianPDFReal m C_Y).comp hm_log)).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦
      ((PiLp.continuous_apply 2 _ i).measurable.pow_const _).add
        ((PiLp.continuous_apply 2 _ i).measurable.pow_const _))

/-- Measurability of `kappaLogNormalJointPDF`. -/
@[fun_prop]
theorem measurable_kappaLogNormalJointPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) :
    Measurable (kappaLogNormalJointPDF m C_Y κ) := by
  rw [show kappaLogNormalJointPDF m C_Y κ =
      fun x ↦ ENNReal.ofReal (kappaLogNormalJointPDFReal m C_Y κ x) from
    funext (kappaLogNormalJointPDF_def m C_Y κ)]
  exact (measurable_kappaLogNormalJointPDFReal m C_Y κ).ennreal_ofReal

/-- Fréchet derivative of the coordinatewise `Real.kappaLog κ` warping map on the positive orthant
`{x | ∀ i, 0 < x i}`. -/
theorem hasFDerivAt_kappaLog_toLp {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (z i))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i ↦ (x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2)) x := by
  let eLp : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  have hcoord : ∀ i : ι, HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.kappaLog κ (z i))
      (((x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro i
    have hd : HasDerivAt (Real.kappaLog κ) ((x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2) (x i) := by
      refine (Real.hasDerivAt_kappaLog κ (hx i)).congr_deriv ?_
      rw [Real.rpow_sub (hx i), Real.rpow_sub (hx i), Real.rpow_one]
      field_simp [(hx i).ne']
    exact hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcomp := eLp.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  refine hcomp.congr_fderiv ?_
  ext y i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Matrix.toEuclideanCLM_apply, eLp]
  change (((x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2) * y i) =
    (Matrix.diagonal (fun j ↦ (x j ^ (κ - 1) + x j ^ (-κ - 1)) / 2) *ᵥ y.ofLp) i
  rw [Matrix.mulVec_diagonal]

/-- Determinant of the `kappaLog` diagonal Jacobian:
`det J(x) = 2 ^ (-N) * ∏ i, (x_i^(κ-1) + x_i^(-κ-1))`. -/
theorem det_kappaLog_jacobian {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i ↦ (x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2)).det =
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
  rw [Matrix.det_toEuclideanCLM, Matrix.det_diagonal, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, div_eq_mul_inv, mul_comm, ← Real.rpow_natCast (2 : ℝ) (Fintype.card ι),
    ← Real.rpow_neg (by norm_num)]

/-- Pushing `multivariateGaussian m C_Y` (`C_Y.PosDef`) forward by coordinatewise `Real.kappaExp κ`
yields `volume.withDensity (kappaLogNormalJointPDF m C_Y κ)` (Eq. 45). -/
theorem map_kappaExp_multivariateGaussian_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {C_Y : Matrix ι ι ℝ} (hC : C_Y.PosDef) (κ : ℝ) :
    (multivariateGaussian m C_Y).map (fun y ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (y i)) =
      volume.withDensity (kappaLogNormalJointPDF m C_Y κ) := by
  let U : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 < x i}
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
  let gInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (y i)
  let g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun i ↦ (x i ^ (κ - 1) + x i ^ (-κ - 1)) / 2)
  have hU : IsOpen U := by
    rw [show U = ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Set.Ioi 0 by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
  have hgInv_eq : ∀ x ∈ U, gInv (g x) = x := fun x hx ↦ by
    ext i; exact Real.kappaExp_kappaLog κ (hx i)
  have hg_inj : Set.InjOn g U := fun x hx y hy hxy ↦ by
    rw [← hgInv_eq x hx, ← hgInv_eq y hy, hxy]
  have hg_img : g '' U = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ⟨gInv y, fun i ↦ Real.kappaExp_pos κ _, ?_⟩
    ext i; exact Real.kappaLog_kappaExp κ _
  have hmap := map_withDensity_jacobi hU (fun x hx ↦ hasFDerivAt_kappaLog_toLp κ hx)
    hg_inj hg_img hgInv_eq (TauCeti.Probability.multivariateGaussianPDF m C_Y)
  simp only [Measure.restrict_univ, ← TauCeti.Probability.multivariateGaussian_eq_withDensity hC m]
    at hmap
  rw [hmap, ← withDensity_indicator hU.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ U
  · have hx_pos : ∀ i, 0 < x i := hx
    have hdet_nn : 0 ≤ (g' x).det := by
      rw [det_kappaLog_jacobian]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Finset.prod_nonneg fun i _ ↦ add_nonneg (Real.rpow_nonneg (hx_pos i).le _)
          (Real.rpow_nonneg (hx_pos i).le _))
    rw [Set.indicator_of_mem hx, abs_of_nonneg hdet_nn,
      TauCeti.Probability.multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul hdet_nn, kappaLogNormalJointPDF_def,
      kappaLogNormalJointPDFReal_of_pos m C_Y κ hx_pos, det_kappaLog_jacobian]
    congr 1
    change (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * (∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1))) *
        TauCeti.Probability.multivariateGaussianPDFReal m C_Y (g x) = _
    ring
  · rw [Set.indicator_of_notMem hx, kappaLogNormalJointPDF_def,
      kappaLogNormalJointPDFReal_of_not_pos m C_Y κ hx, ENNReal.ofReal_zero]

/-- Explicit fraction form of the `κ`-lognormal joint PDF (Eq. 45)
on the positive orthant for `C_Y.PosDef`. -/
theorem kappaLogNormalJointPDFReal_eq_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {C_Y : Matrix ι ι ℝ} (hC : C_Y.PosDef) (κ : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    kappaLogNormalJointPDFReal m C_Y κ x =
      (1 / ((2 * √(2 * Real.pi)) ^ Fintype.card ι * √|C_Y.det|)) *
        Real.exp (-((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m).ofLp ⬝ᵥ
          (C_Y⁻¹ *ᵥ ((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m).ofLp) / 2) *
        ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
  have hdet_pos : 0 < C_Y.det := hC.det_pos
  have h2_eq : (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpi_eq : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) =
      (√(2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
    rw [show -(Fintype.card ι : ℝ) / 2 = -((1 / 2 : ℝ) * Fintype.card ι) by ring,
      Real.rpow_neg (by positivity), Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow,
      Real.rpow_natCast]
  have hdet_eq : C_Y.det ^ (-(1 : ℝ) / 2) = (√|C_Y.det|)⁻¹ := by
    rw [abs_of_pos hdet_pos, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hdet_pos.le, ← Real.sqrt_eq_rpow]
  have hquad : ⟪(WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m,
      C_Y⁻¹.toEuclideanLin ((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m)⟫ =
      ((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m).ofLp ⬝ᵥ
        (C_Y⁻¹ *ᵥ ((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - m).ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    rfl
  rw [kappaLogNormalJointPDFReal_of_pos m C_Y κ hx,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [h2_eq, hpi_eq, hdet_eq, hquad, mul_pow, neg_dotProduct, neg_div]
  field_simp

/-- Finite-dimensional `HasLaw`, `HasPDF`, and Radon–Nikodym `pdf` for `IsKappaLogNormalProcess`
sample vectors whenever the sample covariance matrix is positive definite (Eq. 45). -/
theorem hasPDF_of_isKappaLogNormalProcess {Ω D ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {X : D → Ω → ℝ} {P : Measure Ω} {m : D → ℝ}
    {C_Y : D → D → ℝ} {κ : ℝ} (hX : IsKappaLogNormalProcess X P m C_Y κ) (sites : ι → D)
    (hC : (Matrix.of fun i j ↦ C_Y (sites i) (sites j)).PosDef) :
    let mVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ m (sites i)
    let CMat : Matrix ι ι ℝ := Matrix.of fun i j ↦ C_Y (sites i) (sites j)
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω)
        (volume.withDensity (kappaLogNormalJointPDF mVec CMat κ)) P ∧
      HasPDF (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω) P volume ∧
      pdf (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω) P volume =ᵐ[volume]
        kappaLogNormalJointPDF mVec CMat κ := by
  intro mVec CMat
  have hlaw := (hasLaw_toLp_of_isKappaLogNormalProcess hX sites).2
  rw [map_kappaExp_multivariateGaussian_eq_withDensity mVec hC κ] at hlaw
  exact ⟨hlaw,
    TauCeti.Probability.hasPDF_of_hasLaw_withDensity
      (measurable_kappaLogNormalJointPDF mVec CMat κ).aemeasurable hlaw,
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
      (measurable_kappaLogNormalJointPDF mVec CMat κ).aemeasurable hlaw⟩

/-! ### 4. Warped Gaussian process regression (`ssec:warped-GPR`, Eqs. 46–50) -/

/-- Joint `(Fin 1 ⊕ ι) × (Fin 1 ⊕ ι)` covariance matrix for warped GPR at target `s_star`,
observation sites `sites`, and observation white-noise standard deviation `σ_ε`. -/
def warpedGPRJointCov {D ι : Type*} [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 ↦ C_Y s_star s_star)
    (Matrix.of fun (_ : Fin 1) i ↦ C_Y s_star (sites i))
    (Matrix.of fun i (_ : Fin 1) ↦ C_Y (sites i) s_star)
    ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `warpedGPRJointCov`. -/
theorem warpedGPRJointCov_def {D ι : Type*} [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    warpedGPRJointCov C_Y s_star sites σ_ε =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ C_Y s_star s_star)
        (Matrix.of fun (_ : Fin 1) i ↦ C_Y s_star (sites i))
        (Matrix.of fun i (_ : Fin 1) ↦ C_Y (sites i) s_star)
        ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- Warped GPR latent predictive mean `μ_*` (Eq. 46). -/
def warpedGPRPredMean {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (μ σ_ε : ℝ) (y_S : ι → ℝ) : ℝ :=
  let C_SS := (Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ)
  let c_vec : ι → ℝ := fun i ↦ C_Y s_star (sites i)
  μ + c_vec ⬝ᵥ (C_SS⁻¹ *ᵥ (y_S - μ • fun _ ↦ 1))

/-- Definitional unfolding of `warpedGPRPredMean`. -/
theorem warpedGPRPredMean_def {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (μ σ_ε : ℝ) (y_S : ι → ℝ) :
    warpedGPRPredMean C_Y s_star sites μ σ_ε y_S =
      μ + (fun i ↦ C_Y s_star (sites i)) ⬝ᵥ
        (((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ
          (y_S - μ • fun _ ↦ 1)) := by
  rfl

/-- Warped GPR latent predictive variance `σ_*^2` (Eq. 47). -/
def warpedGPRPredVar {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (σ_ε : ℝ) : ℝ :=
  let C_SS := (Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ)
  let c_vec : ι → ℝ := fun i ↦ C_Y s_star (sites i)
  C_Y s_star s_star - c_vec ⬝ᵥ (C_SS⁻¹ *ᵥ c_vec)

/-- Definitional unfolding of `warpedGPRPredVar`. -/
theorem warpedGPRPredVar_def {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    warpedGPRPredVar C_Y s_star sites σ_ε =
      C_Y s_star s_star - (fun i ↦ C_Y s_star (sites i)) ⬝ᵥ
        (((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ
          fun i ↦ C_Y s_star (sites i)) := by
  rfl

private lemma warpedGPRJointCov_eq_add {D ι : Type*} [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    warpedGPRJointCov C_Y s_star sites σ_ε =
      (Matrix.of fun k l : Fin 1 ⊕ ι ↦
        C_Y (Sum.elim (fun _ ↦ s_star) sites k) (Sum.elim (fun _ ↦ s_star) sites l)) +
        Matrix.fromBlocks 0 0 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) := by
  ext (i | i) (j | j) <;> simp [warpedGPRJointCov_def]

private lemma fromRows_zero_one_mul_cov {ι : Type*} [Fintype ι] [DecidableEq ι] (σ_ε : ℝ) :
    (Matrix.fromRows (0 : Matrix (Fin 1) ι ℝ) (1 : Matrix ι ι ℝ)) *
        (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) *
        (Matrix.fromRows (0 : Matrix (Fin 1) ι ℝ) (1 : Matrix ι ι ℝ))ᵀ =
      Matrix.fromBlocks 0 0 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) := by
  let B : Matrix (Fin 1 ⊕ ι) ι ℝ := Matrix.fromRows 0 1
  change B * (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) * Bᵀ = _
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hBB : B * Bᵀ = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 := by
    ext (i | i) (j | j)
    · simp [B, Matrix.mul_apply]
    · simp [B, Matrix.mul_apply]
    · simp [B, Matrix.mul_apply]
    · simp [B, Matrix.mul_apply, Matrix.one_apply]
  rw [hBB]
  ext (i | i) (j | j) <;> simp

private lemma posSemidef_fromBlocks_zero_noise {ι : Type*} [Finite ι] [DecidableEq ι]
    (σ_ε : ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) ι ℝ)
      (0 : Matrix ι (Fin 1) ℝ) (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))).PosSemidef := by
  cases nonempty_fintype ι
  let B : Matrix (Fin 1 ⊕ ι) ι ℝ := Matrix.fromRows 0 1
  have hB : B * (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) * Bᴴ =
      Matrix.fromBlocks 0 0 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact fromRows_zero_one_mul_cov σ_ε
  rw [← hB]
  exact (Matrix.PosSemidef.one.smul (sq_nonneg σ_ε)).mul_mul_conjTranspose_same B

/-- Whenever `C_Y` is a covariance kernel, `warpedGPRJointCov C_Y s_star sites σ_ε` is
positive semidefinite for all `σ_ε : ℝ`. -/
theorem posSemidef_warpedGPRJointCov {D ι : Type*} [Finite ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    (warpedGPRJointCov C_Y s_star sites σ_ε).PosSemidef := by
  cases nonempty_fintype ι
  classical
  rw [warpedGPRJointCov_eq_add]
  let jointSites : Fin 1 ⊕ ι → D := Sum.elim (fun _ ↦ s_star) sites
  have hC : (Matrix.of fun k l : Fin 1 ⊕ ι ↦ C_Y (jointSites k) (jointSites l)).PosSemidef :=
    (hK.comp jointSites Finset.univ).submatrix fun k ↦ ⟨k, Finset.mem_univ k⟩
  exact hC.add (posSemidef_fromBlocks_zero_noise σ_ε)

/-- When the joint latent site covariance is `PosDef`, `warpedGPRJointCov` is `PosDef`. -/
theorem posDef_warpedGPRJointCov {D ι : Type*} [Finite ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (s_star : D) (sites : ι → D) (σ_ε : ℝ)
    (hjoint : (Matrix.of fun k l : Fin 1 ⊕ ι ↦
      C_Y (Sum.elim (fun _ ↦ s_star) sites k) (Sum.elim (fun _ ↦ s_star) sites l)).PosDef) :
    (warpedGPRJointCov C_Y s_star sites σ_ε).PosDef := by
  rw [warpedGPRJointCov_eq_add]
  exact hjoint.add_posSemidef (posSemidef_fromBlocks_zero_noise σ_ε)

/-- Bridge from `warpedGPRPredMean` to `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem warpedGPRPredMean_eq_simpleKrigingPredMean {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (C_Y : D → D → ℝ) (s_star : D) (sites : ι → D) (μ σ_ε : ℝ) (y_S : ι → ℝ) :
    warpedGPRPredMean C_Y s_star sites μ σ_ε y_S =
      simpleKrigingPredMean
        ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))
        (Matrix.replicateRow (Fin 1) fun i ↦ C_Y s_star (sites i))
        y_S (fun _ ↦ μ) (fun _ ↦ μ) 0 := by
  have hmu : (fun _ : ι ↦ μ) = μ • fun _ : ι ↦ (1 : ℝ) := by ext; simp
  rw [warpedGPRPredMean_def, simpleKrigingPredMean_apply, hmu]
  rfl

/-- Bridge from `warpedGPRPredMean` to scalar `ProbabilityTheory.simpleKrigingMean` when the
observation covariance block is symmetric. -/
theorem warpedGPRPredMean_eq_simpleKrigingMean {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D)
    (μ σ_ε : ℝ) (y_S : ι → ℝ) :
    warpedGPRPredMean C_Y s_star sites μ σ_ε y_S =
      simpleKrigingMean
        ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))
        (fun i ↦ C_Y s_star (sites i)) y_S μ := by
  have hobs : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (posSemidef_warpedGPRJointCov hK s_star sites σ_ε).submatrix Sum.inr
  have hsymm : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).IsSymm :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hobs.isHermitian.eq
  rw [warpedGPRPredMean_eq_simpleKrigingPredMean, simpleKrigingPredMean_replicateRow_apply hsymm]

/-- Bridge from `warpedGPRPredVar` to `ProbabilityTheory.simpleKrigingPredCov`. -/
theorem warpedGPRPredVar_eq_simpleKrigingPredCov {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D) (σ_ε : ℝ) :
    warpedGPRPredVar C_Y s_star sites σ_ε =
      simpleKrigingPredCov
        (Matrix.of fun _ _ : Fin 1 ↦ C_Y s_star s_star)
        (Matrix.replicateRow (Fin 1) fun i ↦ C_Y s_star (sites i))
        ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 := by
  have hobs : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (posSemidef_warpedGPRJointCov hK s_star sites σ_ε).submatrix Sum.inr
  have hC : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).IsSymm :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hobs.isHermitian.eq
  let C_SS := (Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ)
  let c : ι → ℝ := fun i ↦ C_Y s_star (sites i)
  change C_Y s_star s_star - c ⬝ᵥ (C_SS⁻¹ *ᵥ c) =
    C_Y s_star s_star - (Matrix.replicateRow (Fin 1) c * C_SS⁻¹ *
      (Matrix.replicateRow (Fin 1) c)ᵀ) 0 0
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateRow_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : C_SS⁻¹ j i = C_SS⁻¹ i j := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hC.inv
  rw [hij]; ring

/-- Stationary diagonal form `σ^2 - cᵀ (C_SS)⁻¹ c` of `warpedGPRPredVar` (Eq. 47). -/
theorem warpedGPRPredVar_eq_sub_dotProduct {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} {s_star : D} {σ : ℝ} (hdiag : C_Y s_star s_star = σ ^ 2)
    (sites : ι → D) (σ_ε : ℝ) :
    warpedGPRPredVar C_Y s_star sites σ_ε =
      σ ^ 2 - (fun i ↦ C_Y s_star (sites i)) ⬝ᵥ
        (((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ
          fun i ↦ C_Y s_star (sites i)) := by
  rw [warpedGPRPredVar_def, hdiag]

private lemma gaussianCondMean_warpedGPR {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (s_star : D) (sites : ι → D) (μ σ_ε : ℝ)
    (hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) (y_S : EuclideanSpace ℝ ι) :
    (EuclideanSpace.gaussianCondMean (WithLp.toLp 2 fun _ : Fin 1 ⊕ ι ↦ μ)
      (warpedGPRJointCov C_Y s_star sites σ_ε) y_S) 0 =
      warpedGPRPredMean C_Y s_star sites μ σ_ε y_S.ofLp := by
  have hsub₂₂ : ((warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inr Sum.inr).PosDef :=
    hS₂₂
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hsub₂₂ y_S, warpedGPRPredMean_def]
  change μ + (((warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inl Sum.inr *
      ((warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inr Sum.inr)⁻¹).toLpLin 2 2
      (y_S - WithLp.toLp 2 fun _ ↦ μ)) 0 = _
  rw [Matrix.toLpLin_apply]
  change μ + (((Matrix.of fun (_ : Fin 1) i ↦ C_Y s_star (sites i)) *
      ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) + σ_ε ^ 2 • (1 : Matrix ι ι ℝ))⁻¹) *ᵥ
      (y_S.ofLp - fun _ ↦ μ)) 0 = _
  have hmu : (fun _ : ι ↦ μ) = μ • fun _ : ι ↦ (1 : ℝ) := by ext; simp
  rw [← Matrix.mulVec_mulVec, hmu]
  congr 1

private lemma gaussianCondCov_warpedGPR {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D) (σ_ε : ℝ)
    (hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) :
    (warpedGPRJointCov C_Y s_star sites σ_ε).gaussianCondCov 0 0 =
      warpedGPRPredVar C_Y s_star sites σ_ε := by
  have hsub₂₂ : ((warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inr Sum.inr).PosDef :=
    hS₂₂
  rw [Matrix.gaussianCondCov_of_posDef hsub₂₂, warpedGPRPredVar_eq_simpleKrigingPredCov hK,
    simpleKrigingPredCov_apply]
  have hS_psd := posSemidef_warpedGPRJointCov hK s_star sites σ_ε
  have hsymm : (warpedGPRJointCov C_Y s_star sites σ_ε).IsSymm :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hS_psd.isHermitian.eq
  have h12 : (warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inr Sum.inl =
      ((warpedGPRJointCov C_Y s_star sites σ_ε).submatrix Sum.inl Sum.inr)ᵀ := by
    ext i j
    exact congrArg (fun M : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inl j))
      hsymm.symm
  rw [h12]
  rfl

/-- Nonnegativity and prior-variance upper bound (`0 ≤ σ_*^2 ≤ C_Y s_* s_*`) for
`warpedGPRPredVar` whenever `C_SS.PosDef`. -/
theorem warpedGPRPredVar_nonneg_and_le {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D) (σ_ε : ℝ)
    (hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) :
    0 ≤ warpedGPRPredVar C_Y s_star sites σ_ε ∧
      warpedGPRPredVar C_Y s_star sites σ_ε ≤ C_Y s_star s_star := by
  have hpsd := (posSemidef_warpedGPRJointCov hK s_star sites σ_ε).gaussianCondCov
  have hnn : 0 ≤ warpedGPRPredVar C_Y s_star sites σ_ε := by
    rw [← gaussianCondCov_warpedGPR hK s_star sites σ_ε hS₂₂]
    exact hpsd.diag_nonneg
  have hle : warpedGPRPredVar C_Y s_star sites σ_ε ≤ C_Y s_star s_star := by
    rw [warpedGPRPredVar_eq_simpleKrigingPredCov hK]
    exact sub_nonneg.mp ((Matrix.le_iff.mp (simpleKrigingPredCov_le
      (Matrix.of fun _ _ : Fin 1 ↦ C_Y s_star s_star)
      (Matrix.replicateRow (Fin 1) fun i ↦ C_Y s_star (sites i))
      hS₂₂.posSemidef)).diag_nonneg (i := 0))
  exact ⟨hnn, hle⟩

/-- Strict positivity `0 < σ_*^2` of the predictive variance when `warpedGPRJointCov` is
positive definite. -/
theorem warpedGPRPredVar_pos {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_Y : D → D → ℝ} (hK : IsCovarianceKernel C_Y) (s_star : D) (sites : ι → D) (σ_ε : ℝ)
    (hS : (warpedGPRJointCov C_Y s_star sites σ_ε).PosDef) :
    0 < warpedGPRPredVar C_Y s_star sites σ_ε := by
  have hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := hS.submatrix Sum.inr_injective
  rw [← gaussianCondCov_warpedGPR hK s_star sites σ_ε hS₂₂]
  exact hS.gaussianCondCov.diag_pos

/-- Joint Gaussian law of the target `Y(s_*)` paired with the noisy latent observation vector
`Y(sites) + E` on `EuclideanSpace ℝ (Fin 1 ⊕ ι)`. -/
theorem warpedGPR_joint_hasLaw {Ω D ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Y : D → Ω → ℝ} {μ : ℝ} {C_Y : D → D → ℝ}
    (hY : IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P) (s_star : D) (sites : ι → D)
    {E : Ω → EuclideanSpace ℝ ι} {σ_ε : ℝ}
    (hE : HasLaw E (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hInd : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ ι ↦ Y (Sum.elim (fun _ ↦ s_star) sites k) ω) E P) :
    HasLaw (fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun _ : Fin 1 ↦ Y s_star ω) (fun i ↦ Y (sites i) ω + E ω i)))
      (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ⊕ ι ↦ μ)
        (warpedGPRJointCov C_Y s_star sites σ_ε)) P := by
  let jointSites : Fin 1 ⊕ ι → D := Sum.elim (fun _ ↦ s_star) sites
  let Yj : Ω → EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    fun ω ↦ WithLp.toLp 2 fun k ↦ Y (jointSites k) ω
  have hYj : HasLaw Yj (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ)
      (Matrix.of fun k l ↦ C_Y (jointSites k) (jointSites l))) P :=
    hY.hasLaw_toLp jointSites
  have hC_psd : (Matrix.of fun k l : Fin 1 ⊕ ι ↦ C_Y (jointSites k) (jointSites l)).PosSemidef :=
    (hY.isCovarianceKernel.comp jointSites Finset.univ).submatrix
      fun k ↦ ⟨k, Finset.mem_univ k⟩
  let B : Matrix (Fin 1 ⊕ ι) ι ℝ := Matrix.fromRows 0 1
  let B_map : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    fun e ↦ Matrix.toEuclideanLin B e + 0
  have hE_pad_map : (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))).map B_map =
      multivariateGaussian 0 (Matrix.fromBlocks 0 0 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))) := by
    have hE_psd : (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ_ε)
    have hmul := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hE_psd B 0
    rw [map_zero, zero_add, fromRows_zero_one_mul_cov σ_ε] at hmul
    exact hmul
  have hB_cont : Continuous fun e : EuclideanSpace ℝ ι ↦ Matrix.toEuclideanLin B e := by fun_prop
  have hE_pad_law : HasLaw (fun ω ↦ Matrix.toEuclideanLin B (E ω))
      (multivariateGaussian 0 (Matrix.fromBlocks 0 0 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ)))) P := by
    refine ⟨hB_cont.measurable.comp_aemeasurable hE.aemeasurable, ?_⟩
    change P.map ((fun e ↦ Matrix.toEuclideanLin B e) ∘ E) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hB_cont.measurable.aemeasurable hE.aemeasurable,
      hE.map_eq]
    simpa [B_map] using hE_pad_map
  have hInd_pad : IndepFun Yj (fun ω ↦ Matrix.toEuclideanLin B (E ω)) P :=
    hInd.comp measurable_id hB_cont.measurable
  have hsum := hInd_pad.hasLaw_add_multivariateGaussian hYj hE_pad_law hC_psd
    (posSemidef_fromBlocks_zero_noise σ_ε)
  rw [add_zero, ← warpedGPRJointCov_eq_add] at hsum
  have hfun : (Yj + fun ω ↦ Matrix.toEuclideanLin B (E ω)) =
      fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun _ : Fin 1 ↦ Y s_star ω) (fun i ↦ Y (sites i) ω + E ω i)) := by
    ext ω (i | i)
    · change (Yj ω) (Sum.inl i) + (Matrix.toEuclideanLin B (E ω)) (Sum.inl i) = Y s_star ω
      have h0 : (Matrix.toEuclideanLin B (E ω)) (Sum.inl i) = 0 := by
        change (B *ᵥ (E ω).ofLp) (Sum.inl i) = 0
        simp [B, Matrix.fromRows_mulVec]
      rw [h0, add_zero]
      rfl
    · change (Yj ω) (Sum.inr i) + (Matrix.toEuclideanLin B (E ω)) (Sum.inr i) =
        Y (sites i) ω + E ω i
      have hi : (Matrix.toEuclideanLin B (E ω)) (Sum.inr i) = E ω i := by
        change (B *ᵥ (E ω).ofLp) (Sum.inr i) = E ω i
        simp [B, Matrix.fromRows_mulVec]
      rw [hi]
      rfl
  rwa [hfun] at hsum

private lemma condDistrib_eval_gaussianCondKernel {Ω D ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : D → Ω → ℝ} {μ : ℝ}
    {C_Y : D → D → ℝ} (hY : IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P) (s_star : D)
    (sites : ι → D) {E : Ω → EuclideanSpace ℝ ι} {σ_ε : ℝ}
    (hE : HasLaw E (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hInd : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ ι ↦ Y (Sum.elim (fun _ ↦ s_star) sites k) ω) E P) :
    let Y_obs : Ω → EuclideanSpace ℝ ι :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ Y (sites i) ω + E ω i
    let mJ : EuclideanSpace ℝ (Fin 1 ⊕ ι) := WithLp.toLp 2 fun _ ↦ μ
    let S := warpedGPRJointCov C_Y s_star sites σ_ε
    ⇑(condDistrib (Y s_star) Y_obs P) =ᵐ[P.map Y_obs]
      fun y_S ↦ (mJ.gaussianCondKernel S y_S).map fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 := by
  intro Y_obs mJ S
  have hZ := warpedGPR_joint_hasLaw hY s_star sites hE hInd
  have hS := posSemidef_warpedGPRJointCov hY.isCovarianceKernel s_star sites σ_ε
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian _ mJ hZ hS
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ Y s_star ω) (fun i ↦ Y (sites i) ω + E ω i)))).1) =
      fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Y s_star ω := rfl
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ Y s_star ω) (fun i ↦ Y (sites i) ω + E ω i)))).2) =
      Y_obs := rfl
  rw [hfst, hsnd] at hcd
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin 1 ⊕ ι) ↦
      (EuclideanSpace.sumEquivProd z).1 :=
    (continuous_fst.comp (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1)
      (κ := ι)).continuous).measurable
  have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin 1 ⊕ ι) ↦
      (EuclideanSpace.sumEquivProd z).2 :=
    (continuous_snd.comp (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1)
      (κ := ι)).continuous).measurable
  have hcomp := ProbabilityTheory.condDistrib_comp
    (X := Y_obs) (Y := fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Y s_star ω)
    (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (μ := P)
    (hm2.comp_aemeasurable hZ.aemeasurable) (hm1.comp_aemeasurable hZ.aemeasurable)
    (PiLp.continuous_apply 2 _ 0).measurable
  change ⇑(condDistrib (Y s_star) Y_obs P) =ᵐ[P.map Y_obs] _ at hcomp
  refine hcomp.trans ?_
  filter_upwards [hcd] with y_S hy_S
  have hm0 : Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 :=
    (PiLp.continuous_apply 2 _ 0).measurable
  rw [Kernel.map_apply _ hm0, hy_S]

/-- **Warped GPR conditional predictive distribution in latent space** (`ssec:warped-GPR`,
Eqs. 46–47): conditioning `Y(s_*)` on `Y_obs = Y(sites) + E` yields `N(μ_*, σ_*^2)` with
`μ_* = warpedGPRPredMean` and `σ_*^2 = warpedGPRPredVar`. -/
theorem warpedGPR_condDistrib_latent {Ω D ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : D → Ω → ℝ} {μ : ℝ}
    {C_Y : D → D → ℝ} (hY : IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P) (s_star : D)
    (sites : ι → D) {E : Ω → EuclideanSpace ℝ ι} {σ_ε : ℝ}
    (hE : HasLaw E (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hInd : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ ι ↦ Y (Sum.elim (fun _ ↦ s_star) sites k) ω) E P)
    (hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) :
    let Y_obs : Ω → EuclideanSpace ℝ ι :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ Y (sites i) ω + E ω i
    let v_star : ℝ≥0 := ⟨warpedGPRPredVar C_Y s_star sites σ_ε,
      (warpedGPRPredVar_nonneg_and_le hY.isCovarianceKernel s_star sites σ_ε hS₂₂).1⟩
    ⇑(condDistrib (Y s_star) Y_obs P) =ᵐ[P.map Y_obs]
      fun y_S ↦ gaussianReal (warpedGPRPredMean C_Y s_star sites μ σ_ε y_S.ofLp) v_star := by
  intro Y_obs v_star
  have hS := posSemidef_warpedGPRJointCov hY.isCovarianceKernel s_star sites σ_ε
  filter_upwards [condDistrib_eval_gaussianCondKernel hY s_star sites hE hInd] with y_S hy_S
  rw [hy_S, EuclideanSpace.gaussianCondKernel_apply]
  have hmp := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := EuclideanSpace.gaussianCondMean (WithLp.toLp 2 fun _ ↦ μ)
      (warpedGPRJointCov C_Y s_star sites σ_ε) y_S)
    (i := (0 : Fin 1)) hS.gaussianCondCov).map_eq
  rw [hmp, gaussianCondMean_warpedGPR s_star sites μ σ_ε hS₂₂ y_S,
    gaussianCondCov_warpedGPR hY.isCovarianceKernel s_star sites σ_ε hS₂₂]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal _ (warpedGPRPredVar_nonneg_and_le
    hY.isCovarianceKernel s_star sites σ_ε hS₂₂).1)

/-- **Warped GPR conditional predictive distribution in observation space** (`ssec:warped-GPR`,
Eq. 48): for `X = exp_κ ∘ Y` and noisy observations `X_obs = exp_κ(Y(sites) + E)`,
`condDistrib (X s_*) X_obs P` equals `kappaLogNormalMeasure μ_* v_* κ` with `μ_*` evaluated at
`y_S = ln_κ(x_S)` (and has Lebesgue density `kappaLogNormalPDF μ_* σ_* κ` whenever `0 < σ_*^2`).
-/
theorem warpedGPR_condDistrib_obs {Ω D ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : D → Ω → ℝ} {μ : ℝ}
    {C_Y : D → D → ℝ} (hY : IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P) (s_star : D)
    (sites : ι → D) {E : Ω → EuclideanSpace ℝ ι} {σ_ε : ℝ}
    (hE : HasLaw E (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hInd : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ ι ↦ Y (Sum.elim (fun _ ↦ s_star) sites k) ω) E P)
    (hS₂₂ : ((Matrix.of fun i j ↦ C_Y (sites i) (sites j)) +
      σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) (κ : ℝ) :
    let Y_obs : Ω → EuclideanSpace ℝ ι :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ Y (sites i) ω + E ω i
    let X_obs : Ω → EuclideanSpace ℝ ι :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (Y_obs ω i)
    let v_star : ℝ≥0 := ⟨warpedGPRPredVar C_Y s_star sites σ_ε,
      (warpedGPRPredVar_nonneg_and_le hY.isCovarianceKernel s_star sites σ_ε hS₂₂).1⟩
    ⇑(condDistrib (fun ω ↦ Real.kappaExp κ (Y s_star ω)) X_obs P) =ᵐ[P.map X_obs]
      (fun x_S ↦ kappaLogNormalMeasure
        (warpedGPRPredMean C_Y s_star sites μ σ_ε fun i ↦ Real.kappaLog κ (x_S i)) v_star κ) ∧
      (0 < warpedGPRPredVar C_Y s_star sites σ_ε →
        let σ_star := √(warpedGPRPredVar C_Y s_star sites σ_ε)
        (∀ x_S : EuclideanSpace ℝ ι,
          let μ_star := warpedGPRPredMean C_Y s_star sites μ σ_ε fun i ↦ Real.kappaLog κ (x_S i)
          HasPDF id (kappaLogNormalMeasure μ_star v_star κ) volume ∧
          pdf id (kappaLogNormalMeasure μ_star v_star κ) volume =ᵐ[volume]
            kappaLogNormalPDF μ_star σ_star κ)) := by
  intro Y_obs X_obs v_star
  have hZ := warpedGPR_joint_hasLaw hY s_star sites hE hInd
  have hY_obs_ae : AEMeasurable Y_obs P :=
    (continuous_snd.comp (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1)
      (κ := ι)).continuous).measurable.comp_aemeasurable hZ.aemeasurable
  have hY_star_ae : AEMeasurable (Y s_star) P := hY.isGaussianProcess.aemeasurable s_star
  let expVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp κ (y i)
  have hexpVec : Measurable expVec :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (Real.continuous_kappaExp κ).comp (PiLp.continuous_apply 2 _ i))).measurable
  have hX_obs_ae : AEMeasurable X_obs P := hexpVec.comp_aemeasurable hY_obs_ae
  have hX_star_ae : AEMeasurable (fun ω ↦ Real.kappaExp κ (Y s_star ω)) P :=
    (Real.measurable_kappaExp κ).comp_aemeasurable hY_star_ae
  let K_obs : Kernel (EuclideanSpace ℝ ι) ℝ :=
    { toFun := fun x_S ↦ kappaLogNormalMeasure
        (warpedGPRPredMean C_Y s_star sites μ σ_ε fun i ↦ Real.kappaLog κ (x_S i)) v_star κ
      measurable' := by
        have hm_mean : Measurable fun x_S : EuclideanSpace ℝ ι ↦
            warpedGPRPredMean C_Y s_star sites μ σ_ε fun i ↦ Real.kappaLog κ (x_S i) := by
          simp only [warpedGPRPredMean_def]
          refine measurable_const.add ?_
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
          exact measurable_const.mul (((Real.measurable_kappaLog κ).comp
            (PiLp.continuous_apply 2 _ j).measurable).sub measurable_const)
        have hkm : Measurable fun μ_val : ℝ ↦ kappaLogNormalMeasure μ_val v_star κ := by
          simp only [funext (kappaLogNormalMeasure_def · v_star κ)]
          exact (Measure.measurable_map _ (Real.measurable_kappaExp κ)).comp
            (ProbabilityTheory.measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
        exact hkm.comp hm_mean }
  have : IsMarkovKernel K_obs := ⟨fun _ ↦ instIsProbabilityMeasureKappaLogNormalMeasure _ _ _⟩
  have hcomp_latent :
      (P.map Y_obs) ⊗ₘ (condDistrib (Y s_star) Y_obs P) =
        P.map (fun ω ↦ (Y_obs ω, Y s_star ω)) :=
    compProd_map_condDistrib hY_obs_ae hY_star_ae
  have hlat_cd := warpedGPR_condDistrib_latent hY s_star sites hE hInd hS₂₂
  have hcomp_eq : P.map (fun ω ↦ (X_obs ω, Real.kappaExp κ (Y s_star ω))) =
      P.map X_obs ⊗ₘ K_obs := by
    let phi : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι × ℝ :=
      fun p ↦ (expVec p.1, Real.kappaExp κ p.2)
    have hphi : Measurable phi := (hexpVec.comp measurable_fst).prodMk
      ((Real.measurable_kappaExp κ).comp measurable_snd)
    have hLHS : P.map (fun ω ↦ (X_obs ω, Real.kappaExp κ (Y s_star ω))) =
        (P.map (fun ω ↦ (Y_obs ω, Y s_star ω))).map phi := by
      rw [AEMeasurable.map_map_of_aemeasurable hphi.aemeasurable (hY_obs_ae.prodMk hY_star_ae)]
      rfl
    have hXmap : P.map X_obs = (P.map Y_obs).map expVec :=
      (AEMeasurable.map_map_of_aemeasurable hexpVec.aemeasurable hY_obs_ae).symm
    rw [hLHS, ← hcomp_latent, hXmap]
    ext A hA
    rw [Measure.map_apply hphi hA, Measure.compProd_apply (hphi hA),
      Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hexpVec]
    refine lintegral_congr_ae ?_
    filter_upwards [hlat_cd] with y_S hy_S
    change (condDistrib (Y s_star) Y_obs P y_S) (Prod.mk y_S ⁻¹' (phi ⁻¹' A)) =
      (K_obs (expVec y_S)) (Prod.mk (expVec y_S) ⁻¹' A)
    have hk_eq : K_obs (expVec y_S) =
        (gaussianReal (warpedGPRPredMean C_Y s_star sites μ σ_ε y_S.ofLp) v_star).map
          (Real.kappaExp κ) := by
      simp only [K_obs, Kernel.coe_mk, expVec, Real.kappaLog_kappaExp, kappaLogNormalMeasure_def]
    rw [hy_S, hk_eq, Measure.map_apply (Real.measurable_kappaExp κ)
      (measurable_prodMk_left hA)]
    rfl
  have hcd_obs := condDistrib_ae_eq_of_measure_eq_compProd hX_obs_ae hX_star_ae hcomp_eq
  refine ⟨hcd_obs, ?_⟩
  intro hvar_pos σ_star x_S μ_star
  have hσ_pos : 0 < σ_star := Real.sqrt_pos.mpr hvar_pos
  have hv_eq : v_star = ⟨σ_star ^ 2, sq_nonneg σ_star⟩ := Subtype.ext (by
    change warpedGPRPredVar C_Y s_star sites σ_ε = (√(warpedGPRPredVar C_Y s_star sites σ_ε)) ^ 2
    exact (Real.sq_sqrt hvar_pos.le).symm)
  rw [hv_eq]
  have hid : IsKappaLogNormalRV id
      (kappaLogNormalMeasure μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ)
      μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ :=
    (isKappaLogNormalRV_iff _ _ _ _ _).mpr HasLaw.id
  exact ⟨hasPDF_of_isKappaLogNormalRV hσ_pos hid,
    pdf_eq_kappaLogNormalPDF_of_isKappaLogNormalRV hσ_pos hid⟩

/-- **General quantile invariance**: pushing any probability measure `μ_Y` on `ℝ` forward by a
strictly increasing map `gInv : ℝ → ℝ` preserves the CDF at mapped quantiles:
`cdf (μ_Y.map gInv) (gInv y) = cdf μ_Y y`. -/
theorem cdf_map_strictMono (μ_Y : Measure ℝ) [IsProbabilityMeasure μ_Y] {gInv : ℝ → ℝ}
    (hg : StrictMono gInv) (y : ℝ) :
    cdf (μ_Y.map gInv) (gInv y) = cdf μ_Y y := by
  have hmeas : Measurable gInv := hg.monotone.measurable
  have hprob : IsProbabilityMeasure (μ_Y.map gInv) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hpre : gInv ⁻¹' Set.Iic (gInv y) = Set.Iic y := by
    ext z; exact hg.le_iff_le
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hmeas measurableSet_Iic, hpre]

/-- **Quantile invariance for `Real.kappaExp κ`**: for `Y ~ N(μ_*, σ_*^2)` (`0 < σ_*`),
standard-normal quantile `z_p` with `cdf (gaussianReal 0 1) z_p = p` maps to
`x_p = exp_κ(μ_* + σ_* * z_p)` satisfying `cdf (kappaLogNormalMeasure μ_* ⟨σ_*^2, _⟩ κ) x_p = p`,
plus the median predictor `x_{0.5} = exp_κ(μ_*)`. -/
theorem quantileInvariance_kappaExp (μ_star : ℝ) {σ_star : ℝ} (hσ_star : 0 < σ_star) (κ : ℝ) :
    (∀ {p z_p : ℝ}, cdf (gaussianReal 0 1) z_p = p →
      cdf (kappaLogNormalMeasure μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ)
          (Real.kappaExp κ (μ_star + σ_star * z_p)) = p ∧
        (0 < p → p < 1 →
          Real.kappaExp κ (μ_star + σ_star * z_p) = kappaLogNormalQuantile μ_star σ_star κ p)) ∧
      cdf (kappaLogNormalMeasure μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ)
        (Real.kappaExp κ μ_star) = 1 / 2 := by
  let v_star : ℝ≥0 := ⟨σ_star ^ 2, sq_nonneg σ_star⟩
  have hv_star : v_star ≠ 0 :=
    fun h ↦ hσ_star.ne' (sq_eq_zero_iff.mp (congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h))
  refine ⟨fun {p z_p} hz ↦ ?_,
    kappaLogNormalMedian_def μ_star κ ▸ cdf_kappaLogNormalMeasure_median μ_star hσ_star κ⟩
  have hcdf_eq : cdf (kappaLogNormalMeasure μ_star v_star κ)
      (Real.kappaExp κ (μ_star + σ_star * z_p)) = p := by
    rw [kappaLogNormalMeasure_def, cdf_map_strictMono _ (Real.strictMono_kappaExp κ),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ_star hv_star]
    have hsqrt : √(v_star : ℝ) = σ_star := Real.sqrt_sq hσ_star.le
    rw [hsqrt, show (μ_star + σ_star * z_p - μ_star) / σ_star = z_p by
      field_simp [hσ_star.ne']; ring, hz]
  refine ⟨hcdf_eq, fun hp0 hp1 ↦ ?_⟩
  rw [← cdf_kappaLogNormalQuantile μ_star hσ_star κ hp0 hp1] at hcdf_eq
  have hx1 : 0 < Real.kappaExp κ (μ_star + σ_star * z_p) := Real.kappaExp_pos _ _
  have hx2 : 0 < kappaLogNormalQuantile μ_star σ_star κ p := kappaLogNormalQuantile_pos _ _ _ _
  have harg := congrArg (kappaLogNormalQuantile μ_star σ_star κ) hcdf_eq
  rw [kappaLogNormalQuantile_cdf μ_star hσ_star κ hx1,
    kappaLogNormalQuantile_cdf μ_star hσ_star κ hx2] at harg
  exact harg

/-- **`(1 - α)` prediction interval (Eq. 49)**:
for `0 < α < 1`, `0 < σ_*`, and `z = √2 * Real.erfInv (1 - α)` (`cdf N(0, 1) z = 1 - α / 2`),
the observation-space interval `[exp_κ(μ_* - z σ_*), exp_κ(μ_* + z σ_*)]` (and its interior) has
exact `kappaLogNormalMeasure μ_* ⟨σ_*^2, _⟩ κ` mass `ENNReal.ofReal (1 - α)`. -/
theorem warpedGPR_predictionInterval_measure (μ_star : ℝ) {σ_star : ℝ} (hσ_star : 0 < σ_star)
    (κ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let z := √2 * Real.erfInv (1 - α)
    let l := Real.kappaExp κ (μ_star - z * σ_star)
    let u := Real.kappaExp κ (μ_star + z * σ_star)
    cdf (gaussianReal 0 1) z = 1 - α / 2 ∧
      l < u ∧
      kappaLogNormalMeasure μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ (Set.Icc l u) =
        ENNReal.ofReal (1 - α) ∧
      kappaLogNormalMeasure μ_star ⟨σ_star ^ 2, sq_nonneg σ_star⟩ κ (Set.Ioo l u) =
        ENNReal.ofReal (1 - α) := by
  intro z l u
  let v_star : ℝ≥0 := ⟨σ_star ^ 2, sq_nonneg σ_star⟩
  have hv_star : v_star ≠ 0 :=
    fun h ↦ hσ_star.ne' (sq_eq_zero_iff.mp (congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h))
  have h1α : 1 - α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcdf_z : cdf (gaussianReal 0 1) z = 1 - α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    have hdiv : z / √2 = Real.erfInv (1 - α) := by
      dsimp [z]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [hdiv, Real.erf_erfInv h1α]; ring
  have hcdf_neg_z : cdf (gaussianReal 0 1) (-z) = α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_z]; ring
  have hz_pos : 0 < z := by
    have hlt := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
      (by linarith [hcdf_z, hcdf_neg_z] : cdf (gaussianReal 0 1) (-z) < cdf (gaussianReal 0 1) z)
    linarith
  have hlu_lat : μ_star - z * σ_star < μ_star + z * σ_star := by nlinarith
  have hlu : l < u := (Real.strictMono_kappaExp κ) hlu_lat
  have hsqrt : √(v_star : ℝ) = σ_star := Real.sqrt_sq hσ_star.le
  have hreal_between : ∀ {s : Set ℝ}, Set.Ioo (μ_star - z * σ_star) (μ_star + z * σ_star) ⊆ s →
      s ⊆ Set.Icc (μ_star - z * σ_star) (μ_star + z * σ_star) →
      (gaussianReal μ_star v_star).real s = 1 - α := fun hs1 hs2 ↦ by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ_star hv_star hlu_lat.le
      hs1 hs2, hsqrt,
      show (μ_star + z * σ_star - μ_star) / σ_star = z by field_simp [hσ_star.ne']; ring,
      show (μ_star - z * σ_star - μ_star) / σ_star = -z by field_simp [hσ_star.ne']; ring,
      hcdf_z, hcdf_neg_z]
    ring
  have hIcc_pre : Real.kappaExp κ ⁻¹' Set.Icc l u = Set.Icc (μ_star - z * σ_star)
      (μ_star + z * σ_star) := by
    ext y; exact ⟨fun h ↦ ⟨(Real.strictMono_kappaExp κ).le_iff_le.mp h.1,
      (Real.strictMono_kappaExp κ).le_iff_le.mp h.2⟩,
      fun h ↦ ⟨(Real.strictMono_kappaExp κ).le_iff_le.mpr h.1,
        (Real.strictMono_kappaExp κ).le_iff_le.mpr h.2⟩⟩
  have hIoo_pre : Real.kappaExp κ ⁻¹' Set.Ioo l u = Set.Ioo (μ_star - z * σ_star)
      (μ_star + z * σ_star) := by
    ext y; exact ⟨fun h ↦ ⟨(Real.strictMono_kappaExp κ).lt_iff_lt.mp h.1,
      (Real.strictMono_kappaExp κ).lt_iff_lt.mp h.2⟩,
      fun h ↦ ⟨(Real.strictMono_kappaExp κ).lt_iff_lt.mpr h.1,
        (Real.strictMono_kappaExp κ).lt_iff_lt.mpr h.2⟩⟩
  refine ⟨hcdf_z, hlu, ?_, ?_⟩
  · change (kappaLogNormalMeasure μ_star v_star κ) (Set.Icc l u) = ENNReal.ofReal (1 - α)
    rw [kappaLogNormalMeasure_def, Measure.map_apply (Real.measurable_kappaExp κ) measurableSet_Icc,
      hIcc_pre, ← hreal_between Set.Ioo_subset_Icc_self Subset.rfl, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · change (kappaLogNormalMeasure μ_star v_star κ) (Set.Ioo l u) = ENNReal.ofReal (1 - α)
    rw [kappaLogNormalMeasure_def, Measure.map_apply (Real.measurable_kappaExp κ) measurableSet_Ioo,
      hIoo_pre, ← hreal_between Subset.rfl Set.Ioo_subset_Icc_self, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Mode predictor via positive roots of `p_1(z)` (Remark `Mode predictor`, Eq. 50)**:
for `0 < σ_*` and `0 < κ`, the finite set `S` of `κ`-th roots `z ^ (1 / κ)` of positive roots
`z` of `kappaLogNormalCharPoly μ_* σ_* κ` has `1 ≤ S.card ≤ 3`, consists of positive critical
points of `f_* = kappaLogNormalPDFReal μ_* σ_* κ`, and attains the global maximum of `f_*`
over `ℝ`. -/
theorem warpedGPR_modePredictor_charPoly_roots (μ_star : ℝ) {σ_star κ : ℝ} (hσ_star : 0 < σ_star)
    (hκ : 0 < κ) :
    let S : Finset ℝ :=
      ((kappaLogNormalCharPoly μ_star σ_star κ).roots.toFinset.filter (0 < ·)).image
        (fun z ↦ z ^ (1 / κ))
    ∃ hS : S.Nonempty,
      1 ≤ S.card ∧ S.card ≤ 3 ∧
      (∀ x_star ∈ S, 0 < x_star ∧ deriv (kappaLogNormalPDFReal μ_star σ_star κ) x_star = 0) ∧
      ∃ x_mode ∈ S,
        IsMaxOn (kappaLogNormalPDFReal μ_star σ_star κ) Set.univ x_mode ∧
        kappaLogNormalPDFReal μ_star σ_star κ x_mode =
          S.sup' hS (kappaLogNormalPDFReal μ_star σ_star κ) ∧
        ∀ x : ℝ, kappaLogNormalPDFReal μ_star σ_star κ x ≤
          S.sup' hS (kappaLogNormalPDFReal μ_star σ_star κ) := by
  intro S
  obtain ⟨xm, hxm_pos, hmax, _, hderiv⟩ := exists_globalMax_kappaLogNormalPDFReal μ_star hσ_star hκ
  have hroot_val : (kappaLogNormalCharPoly μ_star σ_star κ).eval (xm ^ κ) = 0 :=
    (hasDerivAt_kappaLogNormalPDFReal_eq_zero_iff_charPoly_eval
      μ_star hσ_star hκ hxm_pos).mp hderiv
  have hmem_roots : xm ^ κ ∈ (kappaLogNormalCharPoly μ_star σ_star κ).roots :=
    (Polynomial.mem_roots (kappaLogNormalCharPoly_ne_zero μ_star σ_star κ)).mpr hroot_val
  have hxm_inv : (xm ^ κ) ^ (1 / κ) = xm := by
    rw [← Real.rpow_mul hxm_pos.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
  have hxm_mem : xm ∈ S := Finset.mem_image.mpr ⟨xm ^ κ, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hmem_roots, Real.rpow_pos_of_pos hxm_pos κ⟩, hxm_inv⟩
  have hS : S.Nonempty := ⟨xm, hxm_mem⟩
  have hcard_le : S.card ≤ 3 := by
    have h1 := Finset.card_image_le
      (s := (kappaLogNormalCharPoly μ_star σ_star κ).roots.toFinset.filter (0 < ·))
      (f := fun z ↦ z ^ (1 / κ))
    have h2 : ((kappaLogNormalCharPoly μ_star σ_star κ).roots.toFinset.filter (0 < ·)).card ≤
        (kappaLogNormalCharPoly μ_star σ_star κ).roots.countP (0 < ·) := by
      rw [Multiset.countP_eq_card_filter,
        show (kappaLogNormalCharPoly μ_star σ_star κ).roots.toFinset.filter (0 < ·) =
          ((kappaLogNormalCharPoly μ_star σ_star κ).roots.filter (0 < ·)).toFinset by
          ext z; simp]
      exact Multiset.toFinset_card_le _
    exact h1.trans (h2.trans (charPoly_pos_roots_card_bounds μ_star hσ_star hκ).2)
  have hcrit : ∀ x_star ∈ S,
      0 < x_star ∧ deriv (kappaLogNormalPDFReal μ_star σ_star κ) x_star = 0 := by
    intro x_star hxS
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxS
    rw [Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (kappaLogNormalCharPoly_ne_zero μ_star σ_star κ)] at hz
    have hpow_pos : 0 < z ^ (1 / κ) := Real.rpow_pos_of_pos hz.2 _
    refine ⟨hpow_pos, (hasDerivAt_kappaLogNormalPDFReal_eq_zero_iff_charPoly_eval
      μ_star hσ_star hκ hpow_pos).mpr ?_⟩
    rw [← Real.rpow_mul hz.2.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
    exact hz.1
  have hsup_eq : kappaLogNormalPDFReal μ_star σ_star κ xm =
      S.sup' hS (kappaLogNormalPDFReal μ_star σ_star κ) :=
    le_antisymm (Finset.le_sup' (kappaLogNormalPDFReal μ_star σ_star κ) hxm_mem)
      (Finset.sup'_le hS _ fun y _ ↦ hmax (Set.mem_univ y))
  exact ⟨hS, Finset.Nonempty.card_pos hS, hcard_le, hcrit,
    ⟨xm, hxm_mem, hmax, hsup_eq, fun x ↦ (hmax (Set.mem_univ x)).trans_eq hsup_eq⟩⟩

/-! ### 5. Non-vacuity witness: two-site spatial warped GPR -/

/-- Non-vacuity witness instantiating a two-site spatial warped GPR model (`anisoExpCovKernel` /
`anisoMaternCovKernel` at `ν = 1/2`) on `EuclideanSpace ℝ (Fin 2)` with `PosDef` joint and
observation covariances, verified `HasPDF` of both the 2-site process vector and the predictive
observation distribution at `x_S = ![2, 3]`, and an exact `95%` Eq. (49) prediction interval. -/
theorem warpedGPR_fin_two_witness :
    let K := anisoExpCovKernel 2 2 (Real.pi / 4) 3
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let s_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let sites : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![s₀, s₁]
    let C_SS := (Matrix.of fun i j ↦ K (sites i) (sites j)) +
      (1 / 2 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let hK : IsCovarianceKernel K := by
      rw [isCovarianceKernel_iff]
      intro I
      exact ((posSemidef_anisoExpKernel 2 2 (Real.pi / 4) (ξ := 3) (by norm_num)).2).submatrix
        (fun i : I ↦ i.1)
    let P_Y := gaussianProcessLaw (fun _ ↦ (1 : ℝ)) K hK
    let P_E := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      ((1 / 2 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let P := P_Y.prod P_E
    let Y : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) → ℝ) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s ω ↦ ω.1 s
    let X : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) → ℝ) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s ω ↦ Real.kappaExp 3 (Y s ω)
    let E : (EuclideanSpace ℝ (Fin 2) → ℝ) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ ω.2
    let x_S : Fin 2 → ℝ := ![2, 3]
    let μ_star := warpedGPRPredMean K s_star sites 1 (1 / 2) (fun i ↦ Real.kappaLog 3 (x_S i))
    let σ_starSq := warpedGPRPredVar K s_star sites (1 / 2)
    (K = anisoMaternCovKernel 2 (1 / 2) 2 (Real.pi / 4) 3) ∧
      (warpedGPRJointCov K s_star sites (1 / 2)).PosDef ∧
      C_SS.PosDef ∧
      0 < σ_starSq ∧ σ_starSq ≤ 2 ^ 2 ∧
      HasPDF (fun ω ↦ WithLp.toLp 2 fun i ↦ X (sites i) ω) P volume ∧
      (let Y_obs := fun ω ↦ WithLp.toLp 2 fun i ↦ Y (sites i) ω + E ω i
       let X_obs := fun ω ↦ WithLp.toLp 2 fun i ↦ Real.kappaExp 3 (Y_obs ω i)
       ⇑(condDistrib (fun ω ↦ Real.kappaExp 3 (Y s_star ω)) X_obs P) =ᵐ[P.map X_obs]
         fun x ↦ kappaLogNormalMeasure
           (warpedGPRPredMean K s_star sites 1 (1 / 2) fun i ↦ Real.kappaLog 3 (x i))
           σ_starSq.toNNReal 3) ∧
      HasPDF id (kappaLogNormalMeasure μ_star σ_starSq.toNNReal 3) volume ∧
      (let z := √2 * Real.erfInv (1 - 1 / 20)
       let l := Real.kappaExp 3 (μ_star - z * √σ_starSq)
       let u := Real.kappaExp 3 (μ_star + z * √σ_starSq)
       l < u ∧
       kappaLogNormalMeasure μ_star σ_starSq.toNNReal 3 (Set.Icc l u) =
         ENNReal.ofReal (19 / 20)) := by
  intro K s₀ s₁ s_star sites C_SS hK P_Y P_E P Y X E x_S μ_star σ_starSq
  have hK_eq : K = anisoMaternCovKernel 2 (1 / 2) 2 (Real.pi / 4) 3 := by
    ext s s'
    exact (anisoMaternCovKernel_one_half 2 2 (Real.pi / 4) (by norm_num) s s').symm
  have hjoint_inj : Function.Injective (Sum.elim (fun _ : Fin 1 ↦ s_star) sites) := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · fin_cases b
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [s_star, sites, s₀] at h0
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [s_star, sites, s₁] at h0
    · fin_cases a
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [s_star, sites, s₀] at h0
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [s_star, sites, s₁] at h0
    · fin_cases a <;> fin_cases b <;> try rfl
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [sites, s₀, s₁] at h0
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simp [sites, s₀, s₁] at h0
  have hsites_inj : Function.Injective sites := fun i j hij ↦ by
    have := hjoint_inj (show Sum.elim (fun _ : Fin 1 ↦ s_star) sites (Sum.inr i) =
      Sum.elim (fun _ : Fin 1 ↦ s_star) sites (Sum.inr j) from hij)
    exact Sum.inr.inj this
  have hstrict := isStrictlyPosDef_anisoExpKernel (σ := 2) (ρ := 2)
    (by norm_num) (by norm_num) (Real.pi / 4) (ξ := 3) (by norm_num)
  have hjoint_pd : (Matrix.of fun k l : Fin 1 ⊕ Fin 2 ↦
      K (Sum.elim (fun _ ↦ s_star) sites k) (Sum.elim (fun _ ↦ s_star) sites l)).PosDef :=
    (hstrict.2.2 hjoint_inj 0).1
  have hcov_joint_pd := posDef_warpedGPRJointCov s_star sites (1 / 2) hjoint_pd
  have hCSS_pd : C_SS.PosDef := (hstrict.2.2 hsites_inj (1 / 2)).2
  have hsites_pd : (Matrix.of fun i j ↦ K (sites i) (sites j)).PosDef :=
    (hstrict.2.2 hsites_inj 0).1
  have hvar_pos : 0 < σ_starSq := warpedGPRPredVar_pos hK s_star sites (1 / 2) hcov_joint_pd
  have hvar_le : σ_starSq ≤ 2 ^ 2 := by
    have hdiag : K s_star s_star = 2 ^ 2 :=
      (anisoExp_regularity 2 2 (Real.pi / 4) (by norm_num) s_star s_star).1
    exact (warpedGPRPredVar_nonneg_and_le hK s_star sites (1 / 2) hCSS_pd).2.trans_eq hdiag
  have hY_base := isMeanCovGaussianProcess_gaussianProcessLaw (fun _ ↦ (1 : ℝ)) hK
  have hmp_fst : MeasurePreserving (Prod.fst : (EuclideanSpace ℝ (Fin 2) → ℝ) ×
      EuclideanSpace ℝ (Fin 2) → _) P P_Y :=
    MeasureTheory.measurePreserving_fst
  have hmp_snd : MeasurePreserving (Prod.snd : (EuclideanSpace ℝ (Fin 2) → ℝ) ×
      EuclideanSpace ℝ (Fin 2) → _) P P_E :=
    MeasureTheory.measurePreserving_snd
  have hY_mc : IsMeanCovGaussianProcess Y (fun _ ↦ 1) K P := by
    rw [isMeanCovGaussianProcess_iff]
    refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun s t ↦ ?_⟩
    · have hG := hY_base.isGaussianProcess.hasGaussianLaw I
      have hm_res : Measurable fun ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ ↦
          I.restrict fun t ↦ ω₁ t :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      refine ⟨(hm_res.comp measurable_fst).aemeasurable, ?_⟩
      change IsGaussian (P.map ((fun ω₁ ↦ I.restrict fun t ↦ ω₁ t) ∘ Prod.fst))
      rw [← Measure.map_map hm_res measurable_fst, hmp_fst.map_eq]
      exact hG.isGaussian_map
    · have hi := (integral_map (μ := P) measurable_fst.aemeasurable
          (Measurable.aestronglyMeasurable
            (measurable_pi_apply t :
              Measurable fun ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ ↦ ω₁ t))).symm
      rw [hmp_fst.map_eq] at hi
      exact hi.trans (hY_base.integral_eq t)
    · change cov[(fun ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ ↦ ω₁ s) ∘ Prod.fst,
          (fun ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ ↦ ω₁ t) ∘ Prod.fst; P] = K s t
      rw [← covariance_map (Measurable.aestronglyMeasurable (measurable_pi_apply s))
          (Measurable.aestronglyMeasurable (measurable_pi_apply t)) measurable_fst.aemeasurable,
        hmp_fst.map_eq]
      exact hY_base.covariance_eq s t
  have hX_klp : IsKappaLogNormalProcess X P (fun _ ↦ 1) K 3 :=
    (isKappaLogNormalProcess_def X P (fun _ ↦ 1) K 3).mpr ⟨Y, hY_mc, fun _ _ ↦ rfl⟩
  have hX_pdf := (hasPDF_of_isKappaLogNormalProcess hX_klp sites hsites_pd).2.1
  have hE_law : HasLaw E P_E P := ⟨measurable_snd.aemeasurable, hmp_snd.map_eq⟩
  have hInd : IndepFun (fun ω ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 2 ↦
      Y (Sum.elim (fun _ ↦ s_star) sites k) ω) E P := by
    have hm1 : Measurable fun ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ ↦
        WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 2 ↦ ω₁ (Sum.elim (fun _ ↦ s_star) sites k) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    exact ProbabilityTheory.indepFun_prod hm1 measurable_id
  have hobs := warpedGPR_condDistrib_obs hY_mc s_star sites hE_law hInd hCSS_pd 3
  have hv_toNN :
      (⟨warpedGPRPredVar K s_star sites (1 / 2),
        (warpedGPRPredVar_nonneg_and_le hK s_star sites (1 / 2) hCSS_pd).1⟩ : ℝ≥0) =
      σ_starSq.toNNReal :=
    Subtype.ext (Real.coe_toNNReal σ_starSq hvar_pos.le).symm
  have hobs_cd := hobs.1
  rw [hv_toNN] at hobs_cd
  have hobs_pdf := (hobs.2 hvar_pos (WithLp.toLp 2 x_S)).1
  rw [hv_toNN] at hobs_pdf
  have hσ_pos : 0 < √σ_starSq := Real.sqrt_pos.mpr hvar_pos
  have hsq : (⟨(√σ_starSq) ^ 2, sq_nonneg (√σ_starSq)⟩ : ℝ≥0) = σ_starSq.toNNReal :=
    Subtype.ext ((Real.sq_sqrt hvar_pos.le).trans (Real.coe_toNNReal σ_starSq hvar_pos.le).symm)
  have hpi := warpedGPR_predictionInterval_measure μ_star hσ_pos 3
    (α := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
  have hpi_meas := hpi.2.2.1
  rw [hsq] at hpi_meas
  rw [show ENNReal.ofReal (1 - (1 / 20 : ℝ)) = ENNReal.ofReal (19 / 20) by norm_num] at hpi_meas
  refine ⟨hK_eq, hcov_joint_pd, hCSS_pd, hvar_pos, hvar_le, hX_pdf, ?_, ?_, hpi.2.1, hpi_meas⟩
  · exact hobs_cd
  · exact hobs_pdf

end Papers.arxiv_2505_14713
