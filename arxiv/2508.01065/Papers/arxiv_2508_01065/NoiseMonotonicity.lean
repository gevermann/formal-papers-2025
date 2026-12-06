module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.WaterLeveling
public import Papers.arxiv_2508_01065.WaterLevelingExistence
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Additive Noise Convolution and Monotonicity of Optimal Gershgorin Radius

This module formalizes Section 5.2 of Patrone and Kearsley (`arXiv:2508.01065v1`), studying the
effect of additive independent measurement noise $\tilde{\mathbf{r}} = \mathbf{r} + \eta$ on
confusion matrices and the optimal maximum column-wise Gershgorin radius $\rho_{\max}^\star$.

## Main declarations

- `Papers.«arxiv-2508.01065».convolvePDF`: Additive noise convolution
  $\tilde{p}_k(\mathbf{r}) = \int \mathcal{N}(\mathbf{r} - \mathbf{x}) p_k(\mathbf{x})\,d\mathbf{x}$
  (Eq. 57b).
- `Papers.«arxiv-2508.01065».measure_add_withDensity_eq_convolvePDF`: Pushforward of the product
  probability measure under addition equals the measure with density `convolvePDF` (Eqs. 56–57b).
- `Papers.«arxiv-2508.01065».noisyConfusionMatrix` and
  `Papers.«arxiv-2508.01065».noisyConfusionMatrix_eq_map_add_real`: Confusion matrix induced by
  convolved conditional densities $\tilde{P}_{j,k} = \int_{D_j}
  \tilde{p}_k(\mathbf{r})\,d\mathbf{r}$
  and its pushforward-measure characterization (Eq. 57a).
- `Papers.«arxiv-2508.01065».isCondPDF_convolvePDF`: Closure of `IsCondPDF` under additive noise
  convolution.
- `Papers.«arxiv-2508.01065».convolvePDF_assoc_ae` and
  `Papers.«arxiv-2508.01065».convolvePDF_assoc_of_bdd`: Associativity of density convolution.
- `Papers.«arxiv-2508.01065».IsBinaryWaterLevelOptimal`: Binary water-leveling optimal decision
  partition at likelihood-ratio threshold $t^\star > 0$.
- `Papers.«arxiv-2508.01065».maxGershgorinRadius_convolve_ge`: Core binary kernel degradation
  inequality $\rho_{\max}(\mathbf{P}) \le \rho_{\max}(\tilde{\mathbf{P}})$ for arbitrary noise
  densities (Eqs. 58–66).
- `Papers.«arxiv-2508.01065».gaussianNoisePDF`,
  `Papers.«arxiv-2508.01065».exists_gaussian_waterLevel_optimal`,
  `Papers.«arxiv-2508.01065».optGaussianNoisyMaxGershgorinRadius`,
  `Papers.«arxiv-2508.01065».gaussian_noise_monotone_opt_maxGershgorinRadius`,
  `Papers.«arxiv-2508.01065».monotoneOn_optGaussianNoisyMaxGershgorinRadius`, and
  `Papers.«arxiv-2508.01065».lemma5_nonvacuity_witness`: Multivariate Gaussian noise density
  $\mathcal{N}(0, \varsigma^2 \Phi)$, unconditional existence of optimal water-leveling partitions,
  and Lemma 5 (`lem:noise`), proving that $\rho_{\max}^\star(\varsigma^2)$ is monotone increasing
  in $\varsigma^2 \ge 0$.

## Source correspondence

- `sec:noise`, Eqs. (56)–(57b) (`Assay_Inequalities_7_02.tex`, lines 618–630): `convolvePDF`,
  `measure_add_withDensity_eq_convolvePDF`, `noisyConfusionMatrix`,
  `noisyConfusionMatrix_eq_map_add_real`.
- Lemma 5 (lines 633–635) and Eqs. (58)–(66) (lines 638–690):
  `IsBinaryWaterLevelOptimal`, `maxGershgorinRadius_convolve_ge`,
  `exists_gaussian_waterLevel_optimal`, `optGaussianNoisyMaxGershgorinRadius`,
  `gaussian_noise_monotone_opt_maxGershgorinRadius`,
  `monotoneOn_optGaussianNoisyMaxGershgorinRadius`.
-/

public section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped Convolution ENNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2508_01065

/-! ### Additive Noise Convolution Model -/

/-- Additive noise convolution $\tilde{p}(\mathbf{r}) = \int \mathcal{N}(\mathbf{r} - \mathbf{x})
p(\mathbf{x})\,d\mathbf{x}$ on $\mathbb{R}^n$ (Eq. 57b). -/
@[expose, nolint defsWithUnderscore]
noncomputable def convolvePDF {n : ℕ} (N p : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, N (r - x) * p x

/-- Unfolding lemma for `convolvePDF`. -/
lemma convolvePDF_def {n : ℕ} (N p : EuclideanSpace ℝ (Fin n) → ℝ) :
    convolvePDF N p = fun r ↦ ∫ x, N (r - x) * p x :=
  rfl

/-- Pointwise evaluation of `convolvePDF`. -/
@[simp]
lemma convolvePDF_apply {n : ℕ} (N p : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    convolvePDF N p r = ∫ x, N (r - x) * p x :=
  rfl

/-- Identification of `convolvePDF N p` with Mathlib's Bochner convolution `p ⋆ N`. -/
lemma convolvePDF_eq_convolution {n : ℕ} (N p : EuclideanSpace ℝ (Fin n) → ℝ) :
    convolvePDF N p = p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] N := by
  ext r
  simp only [convolvePDF_apply, convolution_def, ContinuousLinearMap.mul_apply', mul_comm]

/-- Nonnegativity of `convolvePDF` for nonnegative densities. -/
lemma convolvePDF_nonneg {n : ℕ} {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : ∀ r, 0 ≤ N r) (hp : ∀ x, 0 ≤ p x) (r : EuclideanSpace ℝ (Fin n)) :
    0 ≤ convolvePDF N p r :=
  integral_nonneg fun x ↦ mul_nonneg (hN (r - x)) (hp x)

/-- Confusion matrix $\tilde{P}_{j,k} = \int_{D_j} \tilde{p}_k(\mathbf{r})\,d\mathbf{r}$
induced by convolving class-conditional densities with noise density `N` (Eq. 57a). -/
@[expose, nolint defsWithUnderscore]
noncomputable def noisyConfusionMatrix {ι : Type*} {n : ℕ}
    (N : EuclideanSpace ℝ (Fin n) → ℝ) (p : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) : Matrix ι ι ℝ :=
  confusionMatrix volume (fun k ↦ convolvePDF N (p k)) U

/-- Unfolding lemma for `noisyConfusionMatrix`. -/
lemma noisyConfusionMatrix_def {ι : Type*} {n : ℕ}
    (N : EuclideanSpace ℝ (Fin n) → ℝ) (p : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) :
    noisyConfusionMatrix N p U = confusionMatrix volume (fun k ↦ convolvePDF N (p k)) U :=
  rfl

/-- Entrywise evaluation of `noisyConfusionMatrix`. -/
@[simp]
lemma noisyConfusionMatrix_apply {ι : Type*} {n : ℕ}
    (N : EuclideanSpace ℝ (Fin n) → ℝ) (p : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (j k : ι) :
    noisyConfusionMatrix N p U j k = ∫ r in U j, convolvePDF N (p k) r :=
  confusionMatrix_apply volume (fun m ↦ convolvePDF N (p m)) U j k

private lemma lintegral_ofReal_convolve_kernel {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p) :
    ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (N (z.1 - z.2) * p z.2) ∂(volume.prod volume) = 1 := by
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (N (z.1 - z.2) * p z.2) :=
    ((hN.measurable.comp measurable_sub).mul (hp.measurable.comp measurable_snd)).ennreal_ofReal
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ r, ENNReal.ofReal (N (r - x)) = 1 := by
    intro x
    rw [lintegral_sub_right_eq_self (fun r ↦ ENNReal.ofReal (N r)) x,
      ← ofReal_integral_eq_lintegral_ofReal hN.integrable (.of_forall hN.nonneg),
      hN.integral_eq_one, ENNReal.ofReal_one]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hcol : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫⁻ r, ENNReal.ofReal (N (r - x) * p x)) = ENNReal.ofReal (p x) := by
    intro x
    simp_rw [ENNReal.ofReal_mul (hN.nonneg _)]
    have hm : Measurable fun r : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (N (r - x)) :=
      (hN.measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
    rw [lintegral_mul_const _ hm, hinner x, one_mul]
  simp_rw [hcol]
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable (.of_forall hp.nonneg),
    hp.integral_eq_one, ENNReal.ofReal_one]

private lemma integrable_prod_convolve_kernel {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      N (z.1 - z.2) * p z.2) (volume.prod volume) := by
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      N (z.1 - z.2) * p z.2 :=
    (hN.measurable.comp measurable_sub).mul (hp.measurable.comp measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnonneg : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      0 ≤ N (z.1 - z.2) * p z.2 :=
    fun z ↦ mul_nonneg (hN.nonneg _) (hp.nonneg _)
  have hlint : ∫⁻ z, ‖N (z.1 - z.2) * p z.2‖ₑ ∂(volume.prod volume) = 1 := by
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg _)]
    exact lintegral_ofReal_convolve_kernel hN hp
  rw [hasFiniteIntegral_iff_eNorm, hlint]
  exact ENNReal.one_lt_top

private lemma integrable_restrict_prod_convolve_kernel {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p)
    (A B : Set (EuclideanSpace ℝ (Fin n))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      N (z.1 - z.2) * p z.2) ((volume.restrict A).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (integrable_prod_convolve_kernel hN hp).integrableOn

/-- Convolving a conditional PDF with an additive noise PDF yields a conditional PDF. -/
theorem isCondPDF_convolvePDF {n : ℕ} {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p) :
    IsCondPDF volume (convolvePDF N p) := by
  have hintProd := integrable_prod_convolve_kernel hN hp
  rw [isCondPDF_iff]
  refine ⟨?_, convolvePDF_nonneg hN.nonneg hp.nonneg, ?_⟩
  · have hsm : StronglyMeasurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        N (z.1 - z.2) * p z.2 :=
      ((hN.measurable.comp measurable_sub).mul
        (hp.measurable.comp measurable_snd)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  · simp_rw [convolvePDF_apply]
    rw [← integral_prod _ hintProd, integral_prod_symm _ hintProd]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫ r, N (r - x) * p x = p x := by
      intro x
      rw [integral_mul_const, integral_sub_right_eq_self N x, hN.integral_eq_one, one_mul]
    simp_rw [hinner]
    exact hp.integral_eq_one

private lemma withDensity_convolvePDF {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (convolvePDF N p x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∗
        volume.withDensity (fun x ↦ ENNReal.ofReal (N x)) := by
  have hae : ∀ᵐ r ∂volume, ConvolutionExistsAt p N r (ContinuousLinearMap.mul ℝ ℝ) volume := by
    filter_upwards [(integrable_prod_convolve_kernel hN hp).prod_right_ae] with r hr
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm] using hr
  rw [conv_withDensity_ofReal_eq_withDensity_convolution hp.measurable hN.measurable
    hp.nonneg hN.nonneg hae, ← convolvePDF_eq_convolution]

/-- Pushforward of the product of independent class-conditional and additive noise probability
measures under vector addition $\tilde{\mathbf{r}} = \mathbf{r} + \eta$ equals the measure with
density `convolvePDF N p` (Eqs. 56–57b). -/
theorem measure_add_withDensity_eq_convolvePDF {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
      (volume.withDensity fun x ↦ ENNReal.ofReal (N x))).map (fun z ↦ z.1 + z.2) =
        volume.withDensity fun x ↦ ENNReal.ofReal (convolvePDF N p x) :=
  (withDensity_convolvePDF hN hp).symm

/-- Entry `(j, k)` of `noisyConfusionMatrix N p U` equals the real measure of `U j` under the
pushforward of the product measure of `p k` and `N` under addition (Eqs. 56–57a). -/
theorem noisyConfusionMatrix_eq_map_add_real {ι : Type*} {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → ℝ} {p : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : ∀ k, IsCondPDF volume (p k))
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (j k : ι) (hUj : MeasurableSet (U j)) :
    noisyConfusionMatrix N p U j k =
      (((volume.withDensity fun x ↦ ENNReal.ofReal (p k x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (N x))).map
          (fun z ↦ z.1 + z.2)).real (U j) := by
  have hconv := isCondPDF_convolvePDF hN (hp k)
  rw [measure_add_withDensity_eq_convolvePDF hN (hp k), Measure.real_def,
    withDensity_apply _ hUj,
    ← ofReal_integral_eq_lintegral_ofReal (hconv.integrableOn (U j)) (ae_of_all _ hconv.nonneg),
    ENNReal.toReal_ofReal (hconv.setIntegral_nonneg (U j)), noisyConfusionMatrix_apply]

/-- Almost-everywhere associativity of additive noise density convolution. -/
theorem convolvePDF_assoc_ae {n : ℕ} {N₁ N₂ p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN₁ : IsCondPDF volume N₁) (hN₂ : IsCondPDF volume N₂) (hp : IsCondPDF volume p) :
    convolvePDF (convolvePDF N₁ N₂) p =ᵐ[volume] convolvePDF N₁ (convolvePDF N₂ p) := by
  have h12 : IsCondPDF volume (convolvePDF N₁ N₂) := isCondPDF_convolvePDF hN₁ hN₂
  have h2p : IsCondPDF volume (convolvePDF N₂ p) := isCondPDF_convolvePDF hN₂ hp
  have hlhs : IsCondPDF volume (convolvePDF (convolvePDF N₁ N₂) p) := isCondPDF_convolvePDF h12 hp
  have hrhs : IsCondPDF volume (convolvePDF N₁ (convolvePDF N₂ p)) := isCondPDF_convolvePDF hN₁ h2p
  have hw1 : volume.withDensity (fun x ↦ ENNReal.ofReal (convolvePDF (convolvePDF N₁ N₂) p x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (convolvePDF N₁ (convolvePDF N₂ p) x)) := by
    have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (N₁ x)) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            ← ofReal_integral_eq_lintegral_ofReal hN₁.integrable (.of_forall hN₁.nonneg),
            hN₁.integral_eq_one, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (N₂ x)) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            ← ofReal_integral_eq_lintegral_ofReal hN₂.integrable (.of_forall hN₂.nonneg),
            hN₂.integral_eq_one, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            ← ofReal_integral_eq_lintegral_ofReal hp.integrable (.of_forall hp.nonneg),
            hp.integral_eq_one, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
    rw [withDensity_convolvePDF h12 hp, withDensity_convolvePDF hN₁ h2p,
      withDensity_convolvePDF hN₁ hN₂, withDensity_convolvePDF hN₂ hp, Measure.conv_assoc]
  have hae := (withDensity_eq_iff_of_sigmaFinite hlhs.measurable.ennreal_ofReal.aemeasurable
    hrhs.measurable.ennreal_ofReal.aemeasurable).mp hw1
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hlhs.nonneg x) (hrhs.nonneg x)).mp hx

/-- Pointwise associativity of density convolution when the outer kernel `N₁` is bounded. -/
theorem convolvePDF_assoc_of_bdd {n : ℕ} {N₁ N₂ p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN₁ : IsCondPDF volume N₁) (hN₂ : IsCondPDF volume N₂) (hp : IsCondPDF volume p)
    {M : ℝ} (hN₁_bdd : ∀ x, N₁ x ≤ M) :
    convolvePDF (convolvePDF N₁ N₂) p = convolvePDF N₁ (convolvePDF N₂ p) := by
  rw [convolvePDF_eq_convolution, convolvePDF_eq_convolution,
    convolvePDF_eq_convolution, convolvePDF_eq_convolution]
  have hM : ∀ᵐ x ∂volume, ‖N₁ x‖ ≤ M := .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hN₁.nonneg x)]
    exact hN₁_bdd x
  exact (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (fun x y z ↦ mul_assoc x y z)
    hp.integrable hN₂.integrable hN₁.measurable.aestronglyMeasurable hM).symm

/-! ### Core Binary Kernel Degradation Inequality (Eqs. 58–66) -/

/-- A binary measurable partition `U` on $\mathbb{R}^n$ is water-leveling optimal at ratio
threshold $t^\star > 0$ if $p_0(x) \ge t^\star p_1(x)$ on $U_0$, $p_0(x) \le t^\star p_1(x)$ on
$U_1$, and the confusion matrix has equal diagonal entries $P_{0,0} = P_{1,1}$ (Lemma 2). -/
@[expose, nolint defsWithUnderscore]
def IsBinaryWaterLevelOptimal {n : ℕ} (p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (tStar : ℝ) : Prop :=
  0 < tStar ∧ IsMeasurablePartition U ∧
    (∀ x ∈ U 0, tStar * p 1 x ≤ p 0 x) ∧
    (∀ x ∈ U 1, p 0 x ≤ tStar * p 1 x) ∧
    confusionMatrix volume p U 0 0 = confusionMatrix volume p U 1 1

/-- Unfolding lemma for `IsBinaryWaterLevelOptimal`. -/
@[grind =]
lemma isBinaryWaterLevelOptimal_iff {n : ℕ} (p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (tStar : ℝ) :
    IsBinaryWaterLevelOptimal p U tStar ↔
      0 < tStar ∧ IsMeasurablePartition U ∧
        (∀ x ∈ U 0, tStar * p 1 x ≤ p 0 x) ∧
        (∀ x ∈ U 1, p 0 x ≤ tStar * p 1 x) ∧
        confusionMatrix volume p U 0 0 = confusionMatrix volume p U 1 1 :=
  Iff.rfl

private lemma iUnion_finTwo {α : Type*} (U : Fin 2 → Set α) :
    (⋃ j, U j) = U 0 ∪ U 1 := by
  ext x
  simp [Fin.exists_fin_two]

private lemma binary_maxGershgorinRadius_eq_offDiag {n : ℕ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))}
    (hp : ∀ k : Fin 2, IsCondPDF volume (p k))
    (hU : IsMeasurablePartition U)
    (hdiag : confusionMatrix volume p U 0 0 = confusionMatrix volume p U 1 1) :
    maxGershgorinRadius (confusionMatrix volume p U) = confusionMatrix volume p U 0 1 ∧
      confusionMatrix volume p U 0 1 = confusionMatrix volume p U 1 0 := by
  have hP := confusionMatrix_isLeftStochastic hp hU
  have hcol0 := hP.col_sum 0
  have hcol1 := hP.col_sum 1
  rw [Fin.sum_univ_two] at hcol0 hcol1
  have hr0 :
      gershgorinColRadius (confusionMatrix volume p U) 0 = confusionMatrix volume p U 0 1 := by
    rw [gershgorinColRadius_apply]
    linarith
  have hr1 :
      gershgorinColRadius (confusionMatrix volume p U) 1 = confusionMatrix volume p U 0 1 := by
    rw [gershgorinColRadius_apply]
    linarith
  have hsymm : confusionMatrix volume p U 0 1 = confusionMatrix volume p U 1 0 := by
    linarith
  refine ⟨?_, hsymm⟩
  apply le_antisymm
  · rw [maxGershgorinRadius_le_iff]
    intro j
    fin_cases j
    · exact le_of_eq hr0
    · exact le_of_eq hr1
  · rw [← hr0]
    exact gershgorinColRadius_le_maxGershgorinRadius (confusionMatrix volume p U) 0

private lemma setIntegral_convolvePDF_split {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p)
    {U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} (hU : IsMeasurablePartition U)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ r in A, convolvePDF N p r =
      (∫ r in A, ∫ x in U 0, N (r - x) * p x) +
        (∫ r in A, ∫ x in U 1, N (r - x) * p x) := by
  have hint0 := integrable_restrict_prod_convolve_kernel hN hp A (U 0)
  have hint1 := integrable_restrict_prod_convolve_kernel hN hp A (U 1)
  have hae : ∀ᵐ r ∂volume, Integrable (fun x ↦ N (r - x) * p x) volume :=
    (integrable_prod_convolve_kernel hN hp).prod_right_ae
  have hae_eq : convolvePDF N p =ᵐ[volume.restrict A]
      fun r ↦ (∫ x in U 0, N (r - x) * p x) + (∫ x in U 1, N (r - x) * p x) := by
    filter_upwards [ae_restrict_of_ae hae] with r hr
    rw [convolvePDF_apply, ← setIntegral_univ]
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = U 0 ∪ U 1 := by
      rw [← iUnion_finTwo, hU.iUnion_eq_univ]
    rw [huniv, setIntegral_union (hU.pairwise_disjoint (by decide)) (hU.measurableSet 1)
      hr.integrableOn hr.integrableOn]
  rw [integral_congr_ae hae_eq]
  exact integral_add hint0.integral_prod_left hint1.integral_prod_left

private lemma setIntegral_pdf_split_convolve {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : IsCondPDF volume N) (hp : IsCondPDF volume p)
    {Utilde : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} (hUtilde : IsMeasurablePartition Utilde)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    ∫ x in B, p x =
      (∫ r in Utilde 0, ∫ x in B, N (r - x) * p x) +
        (∫ r in Utilde 1, ∫ x in B, N (r - x) * p x) := by
  have hint0 := integrable_restrict_prod_convolve_kernel hN hp (Utilde 0) B
  have hint1 := integrable_restrict_prod_convolve_kernel hN hp (Utilde 1) B
  have hpx : ∀ x, p x =
      (∫ r in Utilde 0, N (r - x) * p x) + (∫ r in Utilde 1, N (r - x) * p x) := by
    intro x
    have htot : ∫ r, N (r - x) * p x = p x := by
      rw [integral_mul_const, integral_sub_right_eq_self N x, hN.integral_eq_one, one_mul]
    conv_lhs => rw [← htot, ← setIntegral_univ]
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = Utilde 0 ∪ Utilde 1 := by
      rw [← iUnion_finTwo, hUtilde.iUnion_eq_univ]
    have hint_x : Integrable (fun r ↦ N (r - x) * p x) volume :=
      (hN.integrable.comp_sub_right x).mul_const (p x)
    rw [huniv, setIntegral_union (hUtilde.pairwise_disjoint (by decide)) (hUtilde.measurableSet 1)
      hint_x.integrableOn hint_x.integrableOn]
  calc
    ∫ x in B, p x = ∫ x in B,
        ((∫ r in Utilde 0, N (r - x) * p x) + (∫ r in Utilde 1, N (r - x) * p x)) :=
      setIntegral_congr_fun hB fun x _ ↦ hpx x
    _ = (∫ x in B, ∫ r in Utilde 0, N (r - x) * p x) +
          (∫ x in B, ∫ r in Utilde 1, N (r - x) * p x) :=
      integral_add hint0.integral_prod_right hint1.integral_prod_right
    _ = (∫ r in Utilde 0, ∫ x in B, N (r - x) * p x) +
          (∫ r in Utilde 1, ∫ x in B, N (r - x) * p x) := by
      rw [← integral_prod_symm _ hint0, integral_prod _ hint0,
        ← integral_prod_symm _ hint1, integral_prod _ hint1]

/-- Core binary kernel degradation inequality (Eqs. 58–66): for any binary conditional PDFs
`p 0, p 1` and additive noise PDF `N`, the maximum Gershgorin radius at a water-leveling optimal
partition `Utilde` for the convolved densities `convolvePDF N (p k)` is at least that at a
water-leveling optimal partition `U` for the noiseless densities `p k`. -/
theorem maxGershgorinRadius_convolve_ge {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {U Utilde : Fin 2 → Set (EuclideanSpace ℝ (Fin n))}
    {tStar tTildeStar : ℝ}
    (hp : ∀ k : Fin 2, IsCondPDF volume (p k))
    (hN : IsCondPDF volume N)
    (hU : IsBinaryWaterLevelOptimal p U tStar)
    (hUtilde : IsBinaryWaterLevelOptimal (fun k ↦ convolvePDF N (p k)) Utilde tTildeStar) :
    maxGershgorinRadius (confusionMatrix volume p U) ≤
      maxGershgorinRadius (noisyConfusionMatrix N p Utilde) := by
  obtain ⟨htStar, hU_part, hU0, hU1, hU_diag⟩ := hU
  obtain ⟨_, hUt_part, _, _, hUt_diag⟩ := hUtilde
  have hpt : ∀ k : Fin 2, IsCondPDF volume (convolvePDF N (p k)) :=
    fun k ↦ isCondPDF_convolvePDF hN (hp k)
  obtain ⟨hP_max, hP_symm⟩ := binary_maxGershgorinRadius_eq_offDiag hp hU_part hU_diag
  obtain ⟨hPt_max, hPt_symm⟩ := binary_maxGershgorinRadius_eq_offDiag hpt hUt_part hUt_diag
  rw [noisyConfusionMatrix_def, hP_max, hPt_max]
  have hdiff1 :
      confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
        confusionMatrix volume p U 0 1 =
      (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 1 x) -
        (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 1 x) := by
    simp only [confusionMatrix_apply]
    rw [setIntegral_convolvePDF_split hN (hp 1) hU_part (Utilde 0),
      setIntegral_pdf_split_convolve hN (hp 1) hUt_part (hU_part.measurableSet 0)]
    ring
  have hdiff0 :
      confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
        confusionMatrix volume p U 0 1 =
      (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 0 x) -
        (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 0 x) := by
    rw [hPt_symm, hP_symm]
    simp only [confusionMatrix_apply]
    rw [setIntegral_convolvePDF_split hN (hp 0) hU_part (Utilde 1),
      setIntegral_pdf_split_convolve hN (hp 0) hUt_part (hU_part.measurableSet 1)]
    ring
  have hint0_10 := integrable_restrict_prod_convolve_kernel hN (hp 0) (Utilde 1) (U 0)
  have hint1_10 := integrable_restrict_prod_convolve_kernel hN (hp 1) (Utilde 1) (U 0)
  have hint0_01 := integrable_restrict_prod_convolve_kernel hN (hp 0) (Utilde 0) (U 1)
  have hint1_01 := integrable_restrict_prod_convolve_kernel hN (hp 1) (Utilde 0) (U 1)
  have hae0 := (integrable_prod_convolve_kernel hN (hp 0)).prod_right_ae
  have hae1 := (integrable_prod_convolve_kernel hN (hp 1)).prod_right_ae
  have hterm01 :
      0 ≤ tStar * (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 1 x) -
        (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 0 x) := by
    rw [← integral_const_mul,
      ← integral_sub (hint1_01.integral_prod_left.const_mul tStar) hint0_01.integral_prod_left]
    refine setIntegral_nonneg_of_ae ?_
    filter_upwards [hae1, hae0] with r hr1 hr0
    rw [← integral_const_mul, ← integral_sub (hr1.integrableOn.const_mul tStar) hr0.integrableOn]
    refine setIntegral_nonneg (hU_part.measurableSet 1) fun x hx ↦ ?_
    have hle := hU1 x hx
    have hN0 := hN.nonneg (r - x)
    nlinarith
  have hterm10 :
      0 ≤ (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 0 x) -
        tStar * (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 1 x) := by
    rw [← integral_const_mul,
      ← integral_sub hint0_10.integral_prod_left (hint1_10.integral_prod_left.const_mul tStar)]
    refine setIntegral_nonneg_of_ae ?_
    filter_upwards [hae0, hae1] with r hr0 hr1
    rw [← integral_const_mul, ← integral_sub hr0.integrableOn (hr1.integrableOn.const_mul tStar)]
    refine setIntegral_nonneg (hU_part.measurableSet 0) fun x hx ↦ ?_
    have hle := hU0 x hx
    have hN0 := hN.nonneg (r - x)
    nlinarith
  have hcomb :
      0 ≤ (1 + tStar) * (confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
        confusionMatrix volume p U 0 1) := by
    calc
      0 ≤ (tStar * (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 1 x) -
            (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 0 x)) +
          ((∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 0 x) -
            tStar * (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 1 x)) :=
        add_nonneg hterm01 hterm10
      _ = tStar * ((∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 1 x) -
            (∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 1 x)) +
          ((∫ r in Utilde 1, ∫ x in U 0, N (r - x) * p 0 x) -
            (∫ r in Utilde 0, ∫ x in U 1, N (r - x) * p 0 x)) := by ring
      _ = tStar * (confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
            confusionMatrix volume p U 0 1) +
          (confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
            confusionMatrix volume p U 0 1) := by rw [← hdiff1, ← hdiff0]
      _ = (1 + tStar) * (confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
            confusionMatrix volume p U 0 1) := by ring
  have h1t : 0 < 1 + tStar := by linarith
  have hnonneg : 0 ≤ confusionMatrix volume (fun k ↦ convolvePDF N (p k)) Utilde 0 1 -
      confusionMatrix volume p U 0 1 :=
    nonneg_of_mul_nonneg_right hcomb h1t
  linarith

private lemma maxGershgorinRadius_eq_of_isBinaryWaterLevelOptimal {n : ℕ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {U₁ U₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin n))}
    {t₁ t₂ : ℝ}
    (hp : ∀ k : Fin 2, IsCondPDF volume (p k))
    (hU₁ : IsBinaryWaterLevelOptimal p U₁ t₁)
    (hU₂ : IsBinaryWaterLevelOptimal p U₂ t₂) :
    maxGershgorinRadius (confusionMatrix volume p U₁) =
      maxGershgorinRadius (confusionMatrix volume p U₂) := by
  have hle : ∀ {A B : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} {tA tB : ℝ},
      IsBinaryWaterLevelOptimal p A tA → IsBinaryWaterLevelOptimal p B tB →
      maxGershgorinRadius (confusionMatrix volume p A) ≤
        maxGershgorinRadius (confusionMatrix volume p B) := by
    intro A B tA tB ⟨htA, hA_part, hA0, hA1, hA_diag⟩ ⟨_, hB_part, _, _, hB_diag⟩
    obtain ⟨hPA_max, hPA_symm⟩ := binary_maxGershgorinRadius_eq_offDiag hp hA_part hA_diag
    obtain ⟨hPB_max, hPB_symm⟩ := binary_maxGershgorinRadius_eq_offDiag hp hB_part hB_diag
    rw [hPA_max, hPB_max]
    have hsplitA : ∀ k : Fin 2,
        confusionMatrix volume p A 0 k =
          (∫ x in A 0 ∩ B 0, p k x) + (∫ x in A 0 ∩ B 1, p k x) := by
      intro k
      rw [confusionMatrix_apply]
      have hunion : A 0 = (A 0 ∩ B 0) ∪ (A 0 ∩ B 1) := by
        rw [← inter_union_distrib_left, ← iUnion_finTwo, hB_part.iUnion_eq_univ, inter_univ]
      have hdisj : Disjoint (A 0 ∩ B 0) (A 0 ∩ B 1) :=
        (hB_part.pairwise_disjoint (by decide)).mono inter_subset_right inter_subset_right
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
        ((hA_part.measurableSet 0).inter (hB_part.measurableSet 1))
        ((hp k).integrableOn _) ((hp k).integrableOn _)]
    have hsplitB : ∀ k : Fin 2,
        confusionMatrix volume p B 0 k =
          (∫ x in A 0 ∩ B 0, p k x) + (∫ x in A 1 ∩ B 0, p k x) := by
      intro k
      rw [confusionMatrix_apply]
      have hunion : B 0 = (A 0 ∩ B 0) ∪ (A 1 ∩ B 0) := by
        rw [← union_inter_distrib_right, ← iUnion_finTwo, hA_part.iUnion_eq_univ, univ_inter]
      have hdisj : Disjoint (A 0 ∩ B 0) (A 1 ∩ B 0) :=
        (hA_part.pairwise_disjoint (by decide)).mono inter_subset_left inter_subset_left
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
        ((hA_part.measurableSet 1).inter (hB_part.measurableSet 0))
        ((hp k).integrableOn _) ((hp k).integrableOn _)]
    have hsplitA1 :
        confusionMatrix volume p A 1 0 =
          (∫ x in A 1 ∩ B 0, p 0 x) + (∫ x in A 1 ∩ B 1, p 0 x) := by
      rw [confusionMatrix_apply]
      have hunion : A 1 = (A 1 ∩ B 0) ∪ (A 1 ∩ B 1) := by
        rw [← inter_union_distrib_left, ← iUnion_finTwo, hB_part.iUnion_eq_univ, inter_univ]
      have hdisj : Disjoint (A 1 ∩ B 0) (A 1 ∩ B 1) :=
        (hB_part.pairwise_disjoint (by decide)).mono inter_subset_right inter_subset_right
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
        ((hA_part.measurableSet 1).inter (hB_part.measurableSet 1))
        ((hp 0).integrableOn _) ((hp 0).integrableOn _)]
    have hsplitB1 :
        confusionMatrix volume p B 1 0 =
          (∫ x in A 0 ∩ B 1, p 0 x) + (∫ x in A 1 ∩ B 1, p 0 x) := by
      rw [confusionMatrix_apply]
      have hunion : B 1 = (A 0 ∩ B 1) ∪ (A 1 ∩ B 1) := by
        rw [← union_inter_distrib_right, ← iUnion_finTwo, hA_part.iUnion_eq_univ, univ_inter]
      have hdisj : Disjoint (A 0 ∩ B 1) (A 1 ∩ B 1) :=
        (hA_part.pairwise_disjoint (by decide)).mono inter_subset_left inter_subset_left
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
        ((hA_part.measurableSet 1).inter (hB_part.measurableSet 1))
        ((hp 0).integrableOn _) ((hp 0).integrableOn _)]
    have hd1 : confusionMatrix volume p B 0 1 - confusionMatrix volume p A 0 1 =
        (∫ x in A 1 ∩ B 0, p 1 x) - (∫ x in A 0 ∩ B 1, p 1 x) := by
      rw [hsplitB 1, hsplitA 1]; ring
    have hd0 : confusionMatrix volume p B 0 1 - confusionMatrix volume p A 0 1 =
        (∫ x in A 0 ∩ B 1, p 0 x) - (∫ x in A 1 ∩ B 0, p 0 x) := by
      rw [hPB_symm, hPA_symm, hsplitB1, hsplitA1]; ring
    have ht10 : 0 ≤ tA * (∫ x in A 1 ∩ B 0, p 1 x) - (∫ x in A 1 ∩ B 0, p 0 x) := by
      rw [← integral_const_mul,
        ← integral_sub (((hp 1).integrableOn _).const_mul tA) ((hp 0).integrableOn _)]
      exact setIntegral_nonneg ((hA_part.measurableSet 1).inter (hB_part.measurableSet 0))
        fun x hx ↦ sub_nonneg.mpr (hA1 x hx.1)
    have ht01 : 0 ≤ (∫ x in A 0 ∩ B 1, p 0 x) - tA * (∫ x in A 0 ∩ B 1, p 1 x) := by
      rw [← integral_const_mul,
        ← integral_sub ((hp 0).integrableOn _) (((hp 1).integrableOn _).const_mul tA)]
      exact setIntegral_nonneg ((hA_part.measurableSet 0).inter (hB_part.measurableSet 1))
        fun x hx ↦ sub_nonneg.mpr (hA0 x hx.1)
    have hcomb : 0 ≤ (1 + tA) *
        (confusionMatrix volume p B 0 1 - confusionMatrix volume p A 0 1) := by
      calc
        0 ≤ (tA * (∫ x in A 1 ∩ B 0, p 1 x) - (∫ x in A 1 ∩ B 0, p 0 x)) +
              ((∫ x in A 0 ∩ B 1, p 0 x) - tA * (∫ x in A 0 ∩ B 1, p 1 x)) :=
          add_nonneg ht10 ht01
        _ = tA * ((∫ x in A 1 ∩ B 0, p 1 x) - (∫ x in A 0 ∩ B 1, p 1 x)) +
              ((∫ x in A 0 ∩ B 1, p 0 x) - (∫ x in A 1 ∩ B 0, p 0 x)) := by ring
        _ = (1 + tA) * (confusionMatrix volume p B 0 1 - confusionMatrix volume p A 0 1) := by
          rw [← hd1, ← hd0]; ring
    linarith [nonneg_of_mul_nonneg_right hcomb (by linarith : 0 < 1 + tA)]
  exact le_antisymm (hle hU₁ hU₂) (hle hU₂ hU₁)

/-! ### Multivariate Gaussian Noise and Lemma 5 -/

/-- Probability density function $\mathcal{N}(\mathbf{x}; 0, \varsigma^2 \Phi)$ of mean-zero
multivariate normal noise on $\mathbb{R}^n$ with covariance $\varsigma^2 \Phi$ (Section 5.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianNoisePDF {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (sSq : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (sSq • Φ)

/-- Unfolding lemma for `gaussianNoisePDF`. -/
lemma gaussianNoisePDF_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (sSq : ℝ) :
    gaussianNoisePDF Φ sSq = TauCeti.Probability.multivariateGaussianPDFReal 0 (sSq • Φ) :=
  rfl

/-- Pointwise evaluation of `gaussianNoisePDF`. -/
@[simp]
lemma gaussianNoisePDF_apply {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (sSq : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianNoisePDF Φ sSq x = TauCeti.Probability.multivariateGaussianPDFReal 0 (sSq • Φ) x :=
  rfl

private lemma isCondPDF_multivariateGaussianPDFReal {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsCondPDF volume (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [isCondPDF_iff]
  refine ⟨TauCeti.Probability.measurable_multivariateGaussianPDFReal m S,
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S, ?_⟩
  have hgauss := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have huniv :
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ = 1 := by
    rw [← hgauss, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnonneg := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg _)]
    exact huniv.trans_lt ENNReal.one_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- For positive-definite $\Phi$ and $\varsigma^2 > 0$, `gaussianNoisePDF Φ sSq` is a
conditional PDF with respect to Lebesgue measure on $\mathbb{R}^n$. -/
theorem isCondPDF_gaussianNoisePDF {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ} {sSq : ℝ}
    (hΦ : Φ.PosDef) (hsSq : 0 < sSq) :
    IsCondPDF volume (gaussianNoisePDF Φ sSq) := by
  rw [gaussianNoisePDF_def]
  exact isCondPDF_multivariateGaussianPDFReal 0 (hΦ.smul hsSq)

private lemma continuous_gaussianNoisePDF {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (sSq : ℝ) :
    Continuous (gaussianNoisePDF Φ sSq) := by
  rw [gaussianNoisePDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  fun_prop

private lemma gaussianNoisePDF_le_peak {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ} {sSq : ℝ}
    (hΦ : Φ.PosDef) (hsSq : 0 < sSq) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianNoisePDF Φ sSq x ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (sSq • Φ).det ^ (-(1 : ℝ) / 2) := by
  rw [gaussianNoisePDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hS : (sSq • Φ).PosDef := hΦ.smul hsSq
  have hinv : (sSq • Φ)⁻¹.PosSemidef := hS.inv.posSemidef
  have hR : (CFC.sqrt (sSq • Φ)⁻¹).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hRR : (CFC.sqrt (sSq • Φ)⁻¹).conjTranspose * CFC.sqrt (sSq • Φ)⁻¹ = (sSq • Φ)⁻¹ := by
    rw [hR.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hinv.nonneg]
  have hquad : 0 ≤ ⟪x - 0, (sSq • Φ)⁻¹.toEuclideanLin (x - 0)⟫ := by
    rw [sub_zero, ← hRR, ← mul_one (CFC.sqrt (sSq • Φ)⁻¹)ᴴ,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin]
    simp
  have hexp : Real.exp (-⟪x - 0, (sSq • Φ)⁻¹.toEuclideanLin (x - 0)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hc : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
      (sSq • Φ).det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  calc
    (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (sSq • Φ).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - 0, (sSq • Φ)⁻¹.toEuclideanLin (x - 0)⟫ / 2)
      ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (sSq • Φ).det ^ (-(1 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp hc
    _ = (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (sSq • Φ).det ^ (-(1 : ℝ) / 2) :=
        mul_one _

private lemma continuous_convolvePDF_of_continuous_bdd {n : ℕ}
    {N p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN_cont : Continuous N) (hN_nonneg : ∀ x, 0 ≤ N x) {M : ℝ} (hN_bdd : ∀ x, N x ≤ M)
    (hp : IsCondPDF volume p) :
    Continuous (convolvePDF N p) := by
  rw [continuous_iff_seqContinuous]
  intro u r hu
  simp only [convolvePDF_apply]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ M * p x)
    (fun k ↦ ((hN_cont.measurable.comp (measurable_const.sub measurable_id)).mul
      hp.measurable).aestronglyMeasurable)
    (hp.integrable.const_mul M)
    (fun k ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (hN_nonneg _) (hp.nonneg x))]
    exact mul_le_mul_of_nonneg_right (hN_bdd _) (hp.nonneg x)
  · exact (hN_cont.continuousAt.tendsto.comp (hu.sub tendsto_const_nhds)).mul
      tendsto_const_nhds

/-- Infinite divisibility / semigroup convolution identity for mean-zero multivariate Gaussian
noise densities: $\mathcal{N}(0, (\varsigma_2^2 - \varsigma_1^2)\Phi) * \mathcal{N}(0,
\varsigma_1^2 \Phi) = \mathcal{N}(0, \varsigma_2^2 \Phi)$ for
$0 < \varsigma_1^2 < \varsigma_2^2$. -/
theorem gaussianNoisePDF_convolve {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ} {sSq₁ sSq₂ : ℝ}
    (hΦ : Φ.PosDef) (hsSq₁ : 0 < sSq₁) (hsSq₁₂ : sSq₁ < sSq₂) :
    convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁)) (gaussianNoisePDF Φ sSq₁) =
      gaussianNoisePDF Φ sSq₂ := by
  have hδ : 0 < sSq₂ - sSq₁ := sub_pos.mpr hsSq₁₂
  have hsSq₂ : 0 < sSq₂ := lt_trans hsSq₁ hsSq₁₂
  have hpdf₁ := isCondPDF_gaussianNoisePDF hΦ hsSq₁
  have hpdfδ := isCondPDF_gaussianNoisePDF hΦ hδ
  have hpdf₂ := isCondPDF_gaussianNoisePDF hΦ hsSq₂
  have hconv_pdf := isCondPDF_convolvePDF hpdfδ hpdf₁
  have hcontL : Continuous (convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁))
      (gaussianNoisePDF Φ sSq₁)) :=
    continuous_convolvePDF_of_continuous_bdd (continuous_gaussianNoisePDF Φ (sSq₂ - sSq₁))
      hpdfδ.nonneg (gaussianNoisePDF_le_peak hΦ hδ) hpdf₁
  have hcontR : Continuous (gaussianNoisePDF Φ sSq₂) :=
    continuous_gaussianNoisePDF Φ sSq₂
  have hw_eq :
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁)) (gaussianNoisePDF Φ sSq₁) x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianNoisePDF Φ sSq₂ x)) := by
    have hg₁ : volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianNoisePDF Φ sSq₁ x)) =
        multivariateGaussian 0 (sSq₁ • Φ) := by
      simpa only [gaussianNoisePDF_def, TauCeti.Probability.multivariateGaussianPDF_def] using
        (TauCeti.Probability.multivariateGaussian_eq_withDensity (hΦ.smul hsSq₁) 0).symm
    have hgδ : volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianNoisePDF Φ (sSq₂ - sSq₁) x)) =
        multivariateGaussian 0 ((sSq₂ - sSq₁) • Φ) := by
      simpa only [gaussianNoisePDF_def, TauCeti.Probability.multivariateGaussianPDF_def] using
        (TauCeti.Probability.multivariateGaussian_eq_withDensity (hΦ.smul hδ) 0).symm
    have hg₂ : volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianNoisePDF Φ sSq₂ x)) =
        multivariateGaussian 0 (sSq₂ • Φ) := by
      simpa only [gaussianNoisePDF_def, TauCeti.Probability.multivariateGaussianPDF_def] using
        (TauCeti.Probability.multivariateGaussian_eq_withDensity (hΦ.smul hsSq₂) 0).symm
    rw [withDensity_convolvePDF hpdfδ hpdf₁, hg₁, hgδ, hg₂,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
        (hΦ.smul hsSq₁).posSemidef (hΦ.smul hδ).posSemidef]
    congr 1
    · exact add_zero 0
    · rw [← add_smul, add_sub_cancel]
  have hae := (withDensity_eq_iff_of_sigmaFinite hconv_pdf.measurable.ennreal_ofReal.aemeasurable
    hpdf₂.measurable.ennreal_ofReal.aemeasurable).mp hw_eq
  have hae_real :
      convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁)) (gaussianNoisePDF Φ sSq₁) =ᵐ[volume]
        gaussianNoisePDF Φ sSq₂ := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hconv_pdf.nonneg x) (hpdf₂.nonneg x)).mp hx
  exact (hcontL.ae_eq_iff_eq volume hcontR).mp hae_real

/-- Conditional density under mean-zero multivariate Gaussian additive noise with covariance
$\varsigma^2 \Phi$ for $\varsigma^2 \ge 0$ (reducing to the noiseless density $p$ at
$\varsigma^2 = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def gaussianNoisyCondPDF {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (sSq : ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  if sSq ≤ 0 then p else convolvePDF (gaussianNoisePDF Φ sSq) p

/-- At zero noise variance $\varsigma^2 = 0$, `gaussianNoisyCondPDF` reduces to `p`. -/
@[simp]
lemma gaussianNoisyCondPDF_zero {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    gaussianNoisyCondPDF Φ 0 p = p :=
  ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h

/-- At positive noise variance $\varsigma^2 > 0$, `gaussianNoisyCondPDF` equals convolution with
`gaussianNoisePDF Φ sSq`. -/
lemma gaussianNoisyCondPDF_of_pos {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) {sSq : ℝ}
    (hsSq : 0 < sSq) (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    gaussianNoisyCondPDF Φ sSq p = convolvePDF (gaussianNoisePDF Φ sSq) p :=
  ite_eq_right_iff.mpr fun h ↦ absurd hsSq (not_lt.mpr h)

/-- Lemma 5 (Noise Decreases Optimal Performance, lines 633–635): in the binary setting,
for mean-zero multivariate normal additive noise with covariance $\varsigma^2 \Phi$
($\Phi \succ 0$), the optimal maximum column-wise Gershgorin radius $\rho_{\max}^\star(\varsigma^2)$
is a monotone increasing function of $\varsigma^2 \ge 0$. -/
theorem gaussian_noise_monotone_opt_maxGershgorinRadius {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ} {sSq₁ sSq₂ : ℝ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {U₁ U₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin n))}
    {tStar₁ tStar₂ : ℝ}
    (hΦ : Φ.PosDef) (hsSq₁ : 0 ≤ sSq₁) (hsSq₁₂ : sSq₁ ≤ sSq₂)
    (hp : ∀ k : Fin 2, IsCondPDF volume (p k))
    (hU₁ : IsBinaryWaterLevelOptimal (fun k ↦ gaussianNoisyCondPDF Φ sSq₁ (p k)) U₁ tStar₁)
    (hU₂ : IsBinaryWaterLevelOptimal (fun k ↦ gaussianNoisyCondPDF Φ sSq₂ (p k)) U₂ tStar₂) :
    maxGershgorinRadius
        (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq₁ (p k)) U₁) ≤
      maxGershgorinRadius
        (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq₂ (p k)) U₂) := by
  have hp₁ : ∀ k : Fin 2, IsCondPDF volume (gaussianNoisyCondPDF Φ sSq₁ (p k)) := by
    intro k
    rcases eq_or_lt_of_le hsSq₁ with rfl | hpos₁
    · simpa only [gaussianNoisyCondPDF_zero] using hp k
    · rw [gaussianNoisyCondPDF_of_pos Φ hpos₁]
      exact isCondPDF_convolvePDF (isCondPDF_gaussianNoisePDF hΦ hpos₁) (hp k)
  rcases eq_or_lt_of_le hsSq₁₂ with rfl | hlt
  · exact le_of_eq (maxGershgorinRadius_eq_of_isBinaryWaterLevelOptimal hp₁ hU₁ hU₂)
  · rcases eq_or_lt_of_le hsSq₁ with rfl | hpos₁
    · have hsSq₂ : 0 < sSq₂ := hlt
      have hU₁' : IsBinaryWaterLevelOptimal p U₁ tStar₁ := by
        simpa only [gaussianNoisyCondPDF_zero] using hU₁
      have hU₂' : IsBinaryWaterLevelOptimal
          (fun k ↦ convolvePDF (gaussianNoisePDF Φ sSq₂) (p k)) U₂ tStar₂ := by
        simpa only [gaussianNoisyCondPDF_of_pos Φ hsSq₂] using hU₂
      have hgoal := maxGershgorinRadius_convolve_ge hp (isCondPDF_gaussianNoisePDF hΦ hsSq₂)
        hU₁' hU₂'
      simpa only [gaussianNoisyCondPDF_zero, gaussianNoisyCondPDF_of_pos Φ hsSq₂,
        noisyConfusionMatrix_def] using hgoal
    · have hδ : 0 < sSq₂ - sSq₁ := sub_pos.mpr hlt
      have hsSq₂ : 0 < sSq₂ := lt_trans hpos₁ hlt
      have hsemigroup : ∀ k : Fin 2,
          gaussianNoisyCondPDF Φ sSq₂ (p k) =
            convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁))
              (gaussianNoisyCondPDF Φ sSq₁ (p k)) := by
        intro k
        rw [gaussianNoisyCondPDF_of_pos Φ hsSq₂, gaussianNoisyCondPDF_of_pos Φ hpos₁,
          ← gaussianNoisePDF_convolve hΦ hpos₁ hlt]
        exact convolvePDF_assoc_of_bdd (isCondPDF_gaussianNoisePDF hΦ hδ)
          (isCondPDF_gaussianNoisePDF hΦ hpos₁) (hp k) (gaussianNoisePDF_le_peak hΦ hδ)
      have hU₂' : IsBinaryWaterLevelOptimal
          (fun k ↦ convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁))
            (gaussianNoisyCondPDF Φ sSq₁ (p k))) U₂ tStar₂ := by
        have hfun : (fun k ↦ gaussianNoisyCondPDF Φ sSq₂ (p k)) =
            (fun k ↦ convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁))
              (gaussianNoisyCondPDF Φ sSq₁ (p k))) :=
          funext hsemigroup
        rwa [← hfun]
      have hgoal := maxGershgorinRadius_convolve_ge hp₁ (isCondPDF_gaussianNoisePDF hΦ hδ)
        hU₁ hU₂'
      have hfun : (fun k ↦ gaussianNoisyCondPDF Φ sSq₂ (p k)) =
          (fun k ↦ convolvePDF (gaussianNoisePDF Φ (sSq₂ - sSq₁))
            (gaussianNoisyCondPDF Φ sSq₁ (p k))) :=
        funext hsemigroup
      simpa only [hfun, noisyConfusionMatrix_def] using hgoal

private lemma isCondPDF_gaussianNoisyCondPDF {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ.PosDef) {sSq : ℝ} (hsSq : 0 ≤ sSq)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsCondPDF volume p) :
    IsCondPDF volume (gaussianNoisyCondPDF Φ sSq p) := by
  rcases eq_or_lt_of_le hsSq with rfl | hpos
  · simpa only [gaussianNoisyCondPDF_zero] using hp
  · rw [gaussianNoisyCondPDF_of_pos Φ hpos]
    exact isCondPDF_convolvePDF (isCondPDF_gaussianNoisePDF hΦ hpos) hp

private lemma isBinaryWaterLevelOptimal_minimizes_maxGershgorinRadius {n : ℕ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ} (hp : ∀ k, IsCondPDF volume (p k))
    {U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} {tStar : ℝ}
    (hU : IsBinaryWaterLevelOptimal p U tStar)
    {U' : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} (hU' : IsMeasurablePartition U') :
    maxGershgorinRadius (confusionMatrix volume p U) ≤
      maxGershgorinRadius (confusionMatrix volume p U') := by
  obtain ⟨htStar, hU_part, hU0, hU1, hdiag⟩ := hU
  let Db := binaryBoundarySet (p 0) (p 1) tStar
  let B₁ := U 0 ∩ Db
  let B₂ := U 1 ∩ Db
  have hDb : MeasurableSet Db := by
    dsimp only [Db]
    rw [binaryBoundarySet_def]
    exact measurableSet_eq_fun (hp 0).measurable (measurable_const.mul (hp 1).measurable)
  have hB₁ : MeasurableSet B₁ := (hU_part.measurableSet 0).inter hDb
  have hB₂ : MeasurableSet B₂ := (hU_part.measurableSet 1).inter hDb
  have hdisj : Disjoint B₁ B₂ :=
    (hU_part.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)).mono
      inter_subset_left inter_subset_left
  have huniv : U 0 ∪ U 1 = Set.univ := by
    rw [← iUnion_finTwo, hU_part.iUnion_eq_univ]
  have hcov : B₁ ∪ B₂ = Db := by
    rw [← union_inter_distrib_right, huniv, univ_inter]
  have hU0_eq : U 0 = binaryDomain₁ (p 0) (p 1) tStar B₁ := by
    ext x
    rw [mem_binaryDomain₁_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le (hU0 x hx) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨hx, (mem_binaryBoundarySet_iff (p 0) (p 1) tStar x).mpr heq.symm⟩
    · intro hx
      rcases hx with hlt | hxB
      · have hmem : x ∈ U 0 ∪ U 1 := huniv ▸ mem_univ x
        exact hmem.resolve_right fun hx1 ↦ hlt.not_ge (hU1 x hx1)
      · exact hxB.1
  have hU1_eq : U 1 = binaryDomain₂ (p 0) (p 1) tStar B₂ := by
    ext x
    rw [mem_binaryDomain₂_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le (hU1 x hx) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨hx, (mem_binaryBoundarySet_iff (p 0) (p 1) tStar x).mpr heq⟩
    · intro hx
      rcases hx with hlt | hxB
      · have hmem : x ∈ U 0 ∪ U 1 := huniv ▸ mem_univ x
        exact hmem.resolve_left fun hx0 ↦ hlt.not_ge (hU0 x hx0)
      · exact hxB.1
  have hU_eq : U = binaryPartition (p 0) (p 1) tStar B₁ B₂ := by
    funext k
    fin_cases k
    · exact hU0_eq.trans (binaryPartition_zero (p 0) (p 1) tStar B₁ B₂).symm
    · exact hU1_eq.trans (binaryPartition_one (p 0) (p 1) tStar B₁ B₂).symm
  have hdisj₁ : Disjoint (binaryStrictSet₁ (p 0) (p 1) tStar) B₁ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      ((mem_binaryStrictSet₁_iff (p 0) (p 1) tStar x).mp hx₁).ne'
        ((mem_binaryBoundarySet_iff (p 0) (p 1) tStar x).mp hx₂.2)
  have hdisj₂ : Disjoint (binaryStrictSet₂ (p 0) (p 1) tStar) B₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      ((mem_binaryStrictSet₂_iff (p 0) (p 1) tStar x).mp hx₁).ne
        ((mem_binaryBoundarySet_iff (p 0) (p 1) tStar x).mp hx₂.2)
  have hbal :
      binaryMass₁ volume (p 0) (p 1) tStar + binaryBoundaryMass₁ volume (p 0) B₁ =
        binaryMass₂ volume (p 0) (p 1) tStar + binaryBoundaryMass₂ volume (p 1) B₂ := by
    have h0 : confusionMatrix volume p U 0 0 =
        binaryMass₁ volume (p 0) (p 1) tStar + binaryBoundaryMass₁ volume (p 0) B₁ := by
      rw [confusionMatrix_apply, hU0_eq, binaryDomain₁_def,
        setIntegral_union hdisj₁ hB₁ ((hp 0).integrableOn _) ((hp 0).integrableOn _),
        binaryMass₁_def, binaryBoundaryMass₁_def]
    have h1 : confusionMatrix volume p U 1 1 =
        binaryMass₂ volume (p 0) (p 1) tStar + binaryBoundaryMass₂ volume (p 1) B₂ := by
      rw [confusionMatrix_apply, hU1_eq, binaryDomain₂_def,
        setIntegral_union hdisj₂ hB₂ ((hp 1).integrableOn _) ((hp 1).integrableOn _),
        binaryMass₂_def, binaryBoundaryMass₂_def]
    rw [← h0, ← h1, hdiag]
  have hp_eq : p = ![p 0, p 1] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hp_eq, hU_eq]
  exact (waterLeveling_minimizes_maxGershgorinRadius (hp 0) (hp 1) htStar
    hB₁ hB₂ hdisj hcov hbal).2 U' hU'

/-- Unconditional existence of a binary water-leveling optimal partition and minimizer of
`maxGershgorinRadius` for Gaussian-convolved conditional densities on $\mathbb{R}^n$
($n \ge 1$). -/
theorem exists_gaussian_waterLevel_optimal {n : ℕ} [NeZero n]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ.PosDef) {sSq : ℝ} (hsSq : 0 ≤ sSq)
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ} (hp : ∀ k, IsCondPDF volume (p k)) :
    ∃ (U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (tStar : ℝ),
      IsBinaryWaterLevelOptimal (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U tStar ∧
      ∀ U' : Fin 2 → Set (EuclideanSpace ℝ (Fin n)), IsMeasurablePartition U' →
        maxGershgorinRadius
            (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U) ≤
          maxGershgorinRadius
            (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U') := by
  let q : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)
  have hq : ∀ k, IsCondPDF volume (q k) :=
    fun k ↦ isCondPDF_gaussianNoisyCondPDF hΦ hsSq (hp k)
  obtain ⟨tStar, B₁, B₂, htStar, hB₁, hB₂, hdisj, hcov, hbal, _, hopt⟩ :=
    @exists_binary_waterLevel_optimal _ _ _ _ (isAtomless_volume_euclideanSpace n)
      _ _ (hq 0) (hq 1)
  let U := binaryPartition (q 0) (q 1) tStar B₁ B₂
  have hU_part : IsMeasurablePartition U :=
    isMeasurablePartition_binaryPartition (hq 0).measurable (hq 1).measurable
      tStar hB₁ hB₂ hdisj hcov
  have hB₁sub : B₁ ⊆ binaryBoundarySet (q 0) (q 1) tStar := hcov ▸ subset_union_left
  have hB₂sub : B₂ ⊆ binaryBoundarySet (q 0) (q 1) tStar := hcov ▸ subset_union_right
  have hU0 : ∀ x ∈ U 0, tStar * q 1 x ≤ q 0 x := by
    intro x hx
    dsimp only [U] at hx
    rw [binaryPartition_zero, mem_binaryDomain₁_iff] at hx
    rcases hx with hlt | hb
    · exact hlt.le
    · exact ((mem_binaryBoundarySet_iff (q 0) (q 1) tStar x).mp (hB₁sub hb)).symm.le
  have hU1 : ∀ x ∈ U 1, q 0 x ≤ tStar * q 1 x := by
    intro x hx
    dsimp only [U] at hx
    rw [binaryPartition_one, mem_binaryDomain₂_iff] at hx
    rcases hx with hlt | hb
    · exact hlt.le
    · exact ((mem_binaryBoundarySet_iff (q 0) (q 1) tStar x).mp (hB₂sub hb)).le
  have hdisj₁ : Disjoint (binaryStrictSet₁ (q 0) (q 1) tStar) B₁ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      ((mem_binaryStrictSet₁_iff (q 0) (q 1) tStar x).mp hx₁).ne'
        ((mem_binaryBoundarySet_iff (q 0) (q 1) tStar x).mp (hB₁sub hx₂))
  have hdisj₂ : Disjoint (binaryStrictSet₂ (q 0) (q 1) tStar) B₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      ((mem_binaryStrictSet₂_iff (q 0) (q 1) tStar x).mp hx₁).ne
        ((mem_binaryBoundarySet_iff (q 0) (q 1) tStar x).mp (hB₂sub hx₂))
  have hdiag : confusionMatrix volume q U 0 0 = confusionMatrix volume q U 1 1 := by
    have h0 : confusionMatrix volume q U 0 0 =
        binaryMass₁ volume (q 0) (q 1) tStar + binaryBoundaryMass₁ volume (q 0) B₁ := by
      simp only [confusionMatrix_apply, U, binaryPartition_zero, binaryDomain₁_def]
      rw [setIntegral_union hdisj₁ hB₁ ((hq 0).integrableOn _) ((hq 0).integrableOn _),
        binaryMass₁_def, binaryBoundaryMass₁_def]
    have h1 : confusionMatrix volume q U 1 1 =
        binaryMass₂ volume (q 0) (q 1) tStar + binaryBoundaryMass₂ volume (q 1) B₂ := by
      simp only [confusionMatrix_apply, U, binaryPartition_one, binaryDomain₂_def]
      rw [setIntegral_union hdisj₂ hB₂ ((hq 1).integrableOn _) ((hq 1).integrableOn _),
        binaryMass₂_def, binaryBoundaryMass₂_def]
    rw [h0, h1, hbal]
  have hq_eq : q = ![q 0, q 1] := funext fun k ↦ by fin_cases k <;> rfl
  refine ⟨U, tStar, ⟨htStar, hU_part, hU0, hU1, hdiag⟩, fun U' hU' ↦ ?_⟩
  change maxGershgorinRadius (confusionMatrix volume q U) ≤
    maxGershgorinRadius (confusionMatrix volume q U')
  rw [hq_eq]
  exact hopt U' hU'

/-- Optimal maximum column-wise Gershgorin radius $\rho_{\max}^\star(\varsigma^2)$ over all
binary measurable partitions under Gaussian additive noise covariance $\varsigma^2 \Phi$. -/
@[nolint defsWithUnderscore]
noncomputable def optGaussianNoisyMaxGershgorinRadius {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ) (sSq : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ U : Fin 2 → Set (EuclideanSpace ℝ (Fin n)),
    IsMeasurablePartition U ∧
      r = maxGershgorinRadius
        (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U)}

/-- Unfolding lemma for `optGaussianNoisyMaxGershgorinRadius`. -/
lemma optGaussianNoisyMaxGershgorinRadius_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ) (sSq : ℝ) :
    optGaussianNoisyMaxGershgorinRadius Φ p sSq =
      sInf {r : ℝ | ∃ U : Fin 2 → Set (EuclideanSpace ℝ (Fin n)),
        IsMeasurablePartition U ∧
          r = maxGershgorinRadius
            (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U)} := by
  unfold optGaussianNoisyMaxGershgorinRadius
  rfl

/-- Any binary water-leveling optimal partition attains `optGaussianNoisyMaxGershgorinRadius`. -/
theorem optGaussianNoisyMaxGershgorinRadius_eq_of_isBinaryWaterLevelOptimal {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ.PosDef) {sSq : ℝ} (hsSq : 0 ≤ sSq)
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ} (hp : ∀ k, IsCondPDF volume (p k))
    {U : Fin 2 → Set (EuclideanSpace ℝ (Fin n))} {tStar : ℝ}
    (hU : IsBinaryWaterLevelOptimal (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U tStar) :
    optGaussianNoisyMaxGershgorinRadius Φ p sSq =
      maxGershgorinRadius
        (confusionMatrix volume (fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)) U) := by
  let q : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ gaussianNoisyCondPDF Φ sSq (p k)
  let S : Set ℝ := {r : ℝ | ∃ U' : Fin 2 → Set (EuclideanSpace ℝ (Fin n)),
    IsMeasurablePartition U' ∧ r = maxGershgorinRadius (confusionMatrix volume q U')}
  have hq : ∀ k, IsCondPDF volume (q k) :=
    fun k ↦ isCondPDF_gaussianNoisyCondPDF hΦ hsSq (hp k)
  have hmem : maxGershgorinRadius (confusionMatrix volume q U) ∈ S := ⟨U, hU.2.1, rfl⟩
  have hlb : ∀ r ∈ S, maxGershgorinRadius (confusionMatrix volume q U) ≤ r := by
    rintro r ⟨U', hU', rfl⟩
    exact isBinaryWaterLevelOptimal_minimizes_maxGershgorinRadius hq hU hU'
  have hbdd : BddBelow S := ⟨maxGershgorinRadius (confusionMatrix volume q U), hlb⟩
  rw [optGaussianNoisyMaxGershgorinRadius_def]
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Unconditional Lemma 5 (lines 633–635): on $\mathbb{R}^n$ ($n \ge 1$), for
positive-definite $\Phi$ and binary conditional PDFs `p`,
`optGaussianNoisyMaxGershgorinRadius Φ p` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_optGaussianNoisyMaxGershgorinRadius {n : ℕ} [NeZero n]
    {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Φ.PosDef)
    {p : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ} (hp : ∀ k, IsCondPDF volume (p k)) :
    MonotoneOn (optGaussianNoisyMaxGershgorinRadius Φ p) (Set.Ici 0) := by
  intro sSq₁ hsSq₁ sSq₂ hsSq₂ hsSq₁₂
  obtain ⟨U₁, tStar₁, hU₁, _⟩ := exists_gaussian_waterLevel_optimal hΦ hsSq₁ hp
  obtain ⟨U₂, tStar₂, hU₂, _⟩ := exists_gaussian_waterLevel_optimal hΦ hsSq₂ hp
  rw [optGaussianNoisyMaxGershgorinRadius_eq_of_isBinaryWaterLevelOptimal hΦ hsSq₁ hp hU₁,
    optGaussianNoisyMaxGershgorinRadius_eq_of_isBinaryWaterLevelOptimal hΦ hsSq₂ hp hU₂]
  exact gaussian_noise_monotone_opt_maxGershgorinRadius hΦ hsSq₁ hsSq₁₂ hp hU₁ hU₂

/-- Joint-hypothesis non-vacuity witness for Lemma 5 on $\mathbb{R}^1$ with $\Phi = I_1$ and
two shifted unit-variance Gaussian class densities. -/
theorem lemma5_nonvacuity_witness :
    ∃ (Φ : Matrix (Fin 1) (Fin 1) ℝ) (p : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      Φ.PosDef ∧ (∀ k, IsCondPDF volume (p k)) ∧
        optGaussianNoisyMaxGershgorinRadius Φ p 0 ≤
          optGaussianNoisyMaxGershgorinRadius Φ p 1 := by
  let Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  let m₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let p : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![TauCeti.Probability.multivariateGaussianPDFReal m₀ 1,
      TauCeti.Probability.multivariateGaussianPDFReal m₁ 1]
  have hΦ : Φ.PosDef := Matrix.PosDef.one
  have hp : ∀ k : Fin 2, IsCondPDF volume (p k) := by
    intro k
    fin_cases k
    · exact isCondPDF_multivariateGaussianPDFReal m₀ hΦ
    · exact isCondPDF_multivariateGaussianPDFReal m₁ hΦ
  exact ⟨Φ, p, hΦ, hp,
    monotoneOn_optGaussianNoisyMaxGershgorinRadius hΦ hp (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr zero_le_one) zero_le_one⟩

end Papers.arxiv_2508_01065
