module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2505_09584.TropicalTorus
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Tactic
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Isotropic Gaussian Perturbations and Tropical Norm Concentration

This module develops the probability, concentration, and extreme-value foundations for the
stochastic safety radius of tropical Fermat–Weber $M$-ultrametrics in *Tropical Fermat-Weber Points
over Spaces of $M$-Ultrametrics* (`arXiv:2505.09584v1`) under standard Lean axioms:

1. **Isotropic Gaussian product measures**: the standard Gaussian product law `stdGaussianPi ι`
   ($N(0, I_q)$ on `ι → ℝ`), the scaled isotropic law `isotropicGaussianPi ι σ` ($N(0, \sigma^2 I)$
   on `ι → ℝ`), and the $n$-sample perturbation law `sampleGaussianPi κ ι σ` on `κ → ι → ℝ`,
   together with scaling, negation, and reindexing measure-preservation theorems and compatibility
   with independent `HasLaw` families on general probability spaces.
2. **Expectation, variance, positivity, and Poincaré bound for the Gaussian tropical seminorm**:
   Lipschitz continuity and $L^p$-integrability of `tropNorm`, the index-invariant expectation
   `gaussTropMean q` ($E(q) = \mathbb{E}\|Z\|_{\mathrm{tr}}$) and variance `gaussTropVar q`
   ($V(q) = \mathrm{Var}(\|Z\|_{\mathrm{tr}})$), strict positivity $E(q) > 0$ and $V(q) > 0$ for all
   $q \ge 2$, and the dimension-free Gaussian Poincaré variance bound $V(q) \le 4$.
3. **Chebyshev sum-of-norms concentration**: lower bounds $\ge 1 - \eta$ on both
   $\mathbb{P}(\sum_j \|\varepsilon_j\|_{\mathrm{tr}} \le R)$ and
   $\mathbb{P}(\sum_j \|\varepsilon_j\|_{\mathrm{tr}} < R)$ for isotropic Gaussian perturbations
   whenever $\sigma(n E(q) + \sqrt{n V(q) / \eta}) \le R$ (respectively $< R$), proved both on
   `sampleGaussianPi κ ι σ` and for arbitrary independent `HasLaw` families.
4. **Gaussian maximum expectation and $\sqrt{\log q}$ asymptotics**: the coordinate maximum
   expectation `gaussMaxMean q`, the symmetry identity $E(q) = 2\,\mathbb{E}[\max_l Z_l]$, the
   non-asymptotic upper bound $\mathbb{E}[\max_l Z_l] \le \sqrt{2 \log q}$, the sharp limits
   $\mathbb{E}[\max_l Z_l] / \sqrt{\log q} \to \sqrt{2}$ and
   $E(q) / \sqrt{\log q} \to 2\sqrt{2}$ as $q \to \infty$, and the uniform $1 / 8 - \delta$ lower
   bound on the stochastic safety threshold `gaussSafetyThreshold η n q`.

## Main declarations

* `Papers.arxiv_2505_09584.stdGaussianPi`, `Papers.arxiv_2505_09584.isotropicGaussianPi`,
  `Papers.arxiv_2505_09584.sampleGaussianPi`: isotropic Gaussian perturbation laws on `ι → ℝ` and
  `κ → ι → ℝ`.
* `Papers.arxiv_2505_09584.gaussTropMeanOf`, `Papers.arxiv_2505_09584.gaussTropMean`,
  `Papers.arxiv_2505_09584.gaussTropVarOf`, `Papers.arxiv_2505_09584.gaussTropVar`: mean and
  variance of the tropical seminorm of a standard Gaussian vector.
* `Papers.arxiv_2505_09584.gaussTropMean_pos`, `Papers.arxiv_2505_09584.gaussTropVar_pos`,
  `Papers.arxiv_2505_09584.gaussTropVar_le_four`: strict positivity for $q \ge 2$ and
  dimension-free Gaussian Poincaré variance bound $V(q) \le 4$.
* `Papers.arxiv_2505_09584.measureReal_sum_tropNorm_le_ge`,
  `Papers.arxiv_2505_09584.measureReal_sum_tropNorm_lt_ge`,
  `Papers.arxiv_2505_09584.measureReal_sum_tropNorm_le_ge_of_iIndepFun`,
  `Papers.arxiv_2505_09584.measureReal_sum_tropNorm_lt_ge_of_iIndepFun`: Chebyshev tail bounds
  for the sum of tropical norms of isotropic Gaussian perturbations.
* `Papers.arxiv_2505_09584.coordMax`, `Papers.arxiv_2505_09584.gaussMaxMeanOf`,
  `Papers.arxiv_2505_09584.gaussMaxMean`,
  `Papers.arxiv_2505_09584.gaussTropMean_eq_two_mul_gaussMaxMean`,
  `Papers.arxiv_2505_09584.tendsto_gaussMaxMean_div_sqrt_log`,
  `Papers.arxiv_2505_09584.tendsto_gaussTropMean_div_sqrt_log`: Gaussian coordinate-maximum mean,
  duality $E(q) = 2\,\mathbb{E}[\max_l Z_l]$, and $\sqrt{\log q}$ asymptotics.
* `Papers.arxiv_2505_09584.gaussSafetyThreshold`,
  `Papers.arxiv_2505_09584.gaussSafetyThreshold_pos`,
  `Papers.arxiv_2505_09584.tendsto_gaussSafetyThreshold_atTop`,
  `Papers.arxiv_2505_09584.exists_one_div_eight_sub_lt_gaussSafetyThreshold`: explicit Chebyshev
  safety-radius threshold and its uniform $1 / 8$ asymptotic limit.

## Source correspondence

* `subsec:stochastic safety radius` (`prototype.tex`, lines 914–955):
  - Gaussian perturbation laws $\varepsilon_1, \dots, \varepsilon_n \sim N(0, \sigma^2 I_q)$:
    `stdGaussianPi`, `isotropicGaussianPi`, `sampleGaussianPi`,
    `hasLaw_sampleGaussianPi_of_iIndepFun`.
  - Moments $E(q) = \mathbb{E}\|Z\|_{\mathrm{tr}}$ and $V(q) = \mathrm{Var}(\|Z\|_{\mathrm{tr}})$
    with $E(q) > 0$, $V(q) > 0$ (lines 934, 952) and $V(q) \le 4$:
    `gaussTropMean`, `gaussTropVar`, `gaussTropMean_pos`, `gaussTropVar_pos`,
    `gaussTropVar_le_four`.
  - Chebyshev derivation (lines 935–947): `measureReal_sum_tropNorm_le_ge`,
    `measureReal_sum_tropNorm_lt_ge`.
  - Asymptotic scaling $E(q) / \sqrt{\log q} = 2\,\mathbb{E}[\max_l Z_l] / \sqrt{\log q} \to
    2\sqrt{2}$ and safety threshold $> 1 / 8 - \delta$ (lines 948–955):
    `gaussTropMean_eq_two_mul_gaussMaxMean`, `tendsto_gaussMaxMean_div_sqrt_log`,
    `tendsto_gaussTropMean_div_sqrt_log`, `gaussSafetyThreshold`,
    `exists_one_div_eight_sub_lt_gaussSafetyThreshold`.

## Formalization Notes

None. For $q \le 1$, the ambient tropical projective torus $\mathbb{R}^q / \mathbb{R}\mathbf{1}$ is
a singleton, $\log q = 0$, and $E(q) = V(q) = 0$; strict positivity $E(q) > 0$, $V(q) > 0$, and
$\sqrt{\log q} > 0$ hold in their nontrivial ambient dimension range $q \ge 2$
(`gaussTropMean_pos_iff`, `gaussTropVar_pos_iff`).
-/

public section

namespace Papers.arxiv_2505_09584

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Isotropic Gaussian product measures and symmetries -/

section GaussianProductMeasures

/-- Standard isotropic Gaussian product measure $N(0, I)$ on `ι → ℝ`, with independent
`gaussianReal 0 1` coordinates. -/
noncomputable def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- Defining product-measure formula for `stdGaussianPi`. -/
lemma stdGaussianPi_def (ι : Type*) [Fintype ι] :
    stdGaussianPi ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianPi ι) := by
  rw [stdGaussianPi_def]; infer_instance

instance instIsOpenPosMeasureStdGaussianPi (ι : Type*) [Fintype ι] :
    (stdGaussianPi ι).IsOpenPosMeasure := by
  rw [stdGaussianPi_def]
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact Measure.pi.isOpenPosMeasure _

/-- Isotropic centered Gaussian product measure $N(0, \sigma^2 I)$ on `ι → ℝ`, with independent
`gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))` coordinates (reducing to `Measure.dirac 0` at
`σ = 0`). -/
noncomputable def isotropicGaussianPi (ι : Type*) [Fintype ι] (σ : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))

/-- Defining product-measure formula for `isotropicGaussianPi`. -/
lemma isotropicGaussianPi_def (ι : Type*) [Fintype ι] (σ : ℝ) :
    isotropicGaussianPi ι σ =
      Measure.pi fun _ : ι ↦ gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

instance instIsProbabilityMeasureIsotropicGaussianPi (ι : Type*) [Fintype ι] (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussianPi ι σ) := by
  rw [isotropicGaussianPi_def]; infer_instance

/-- Joint law on `κ → ι → ℝ` of an independent sample of `κ`-indexed perturbations each drawn from
`isotropicGaussianPi ι σ`. -/
noncomputable def sampleGaussianPi (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) :
    Measure (κ → ι → ℝ) :=
  Measure.pi fun _ : κ ↦ isotropicGaussianPi ι σ

/-- Defining product-measure formula for `sampleGaussianPi`. -/
lemma sampleGaussianPi_def (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) :
    sampleGaussianPi κ ι σ = Measure.pi fun _ : κ ↦ isotropicGaussianPi ι σ := by rfl

instance instIsProbabilityMeasureSampleGaussianPi (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) :
    IsProbabilityMeasure (sampleGaussianPi κ ι σ) := by
  rw [sampleGaussianPi_def]; infer_instance

private lemma pi_dirac_zero {α : Type*} [Fintype α] {E : Type*} [Zero E] [MeasurableSpace E] :
    Measure.pi (fun _ : α ↦ Measure.dirac (0 : E)) = Measure.dirac 0 := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  by_cases h0 : ∀ a : α, (0 : E) ∈ s a
  · have hmem : (0 : α → E) ∈ Set.univ.pi s := fun a _ ↦ h0 a
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem hmem, Pi.one_apply]
    exact (Finset.prod_eq_one fun a _ ↦ by
      rw [Measure.dirac_apply' _ (hs a), Set.indicator_of_mem (h0 a), Pi.one_apply]).symm
  · push Not at h0
    obtain ⟨a₀, ha₀⟩ := h0
    have hmem : (0 : α → E) ∉ Set.univ.pi s := fun h ↦ ha₀ (h a₀ (Set.mem_univ a₀))
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hmem]
    exact (Finset.prod_eq_zero (Finset.mem_univ a₀) <| by
      rw [Measure.dirac_apply' _ (hs a₀), Set.indicator_of_notMem ha₀]).symm

/-- At zero noise scale `σ = 0`, `isotropicGaussianPi ι 0` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem isotropicGaussianPi_zero (ι : Type*) [Fintype ι] :
    isotropicGaussianPi ι 0 = Measure.dirac 0 := by
  have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; norm_num
  simp only [isotropicGaussianPi_def, h0, gaussianReal_zero_var]
  exact pi_dirac_zero

/-- At unit noise scale `σ = 1`, `isotropicGaussianPi ι 1` equals `stdGaussianPi ι`. -/
@[simp, grind =]
theorem isotropicGaussianPi_one (ι : Type*) [Fintype ι] :
    isotropicGaussianPi ι 1 = stdGaussianPi ι := by
  have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
  simp only [isotropicGaussianPi_def, stdGaussianPi_def, h1]

/-- `isotropicGaussianPi ι σ` depends on `σ` only through `σ ^ 2`, so it is even in `σ`. -/
@[simp, grind =]
theorem isotropicGaussianPi_neg (ι : Type*) [Fintype ι] (σ : ℝ) :
    isotropicGaussianPi ι (-σ) = isotropicGaussianPi ι σ := by
  have hneg : NNReal.mk ((-σ) ^ 2) (sq_nonneg (-σ)) = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
    ext; dsimp; ring
  simp only [isotropicGaussianPi_def, hneg]

/-- At zero noise scale `σ = 0`, `sampleGaussianPi κ ι 0` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem sampleGaussianPi_zero (κ ι : Type*) [Fintype κ] [Fintype ι] :
    sampleGaussianPi κ ι 0 = Measure.dirac 0 := by
  simp only [sampleGaussianPi_def, isotropicGaussianPi_zero]
  exact pi_dirac_zero

/-- At unit noise scale `σ = 1`, `sampleGaussianPi κ ι 1` is the product of `stdGaussianPi ι`. -/
theorem sampleGaussianPi_one (κ ι : Type*) [Fintype κ] [Fintype ι] :
    sampleGaussianPi κ ι 1 = Measure.pi fun _ : κ ↦ stdGaussianPi ι := by
  simp only [sampleGaussianPi_def, isotropicGaussianPi_one]

/-- Coordinate evaluation at `i : ι` preserves measure from `stdGaussianPi ι` to
`gaussianReal 0 1`. -/
theorem measurePreserving_eval_stdGaussianPi {ι : Type*} [Fintype ι] (i : ι) :
    MeasurePreserving (Function.eval i) (stdGaussianPi ι) (gaussianReal 0 1) := by
  rw [stdGaussianPi_def]; exact measurePreserving_eval _ i

/-- Coordinate evaluation at `i : ι` preserves measure from `isotropicGaussianPi ι σ` to
`gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem measurePreserving_eval_isotropicGaussianPi {ι : Type*} [Fintype ι] (σ : ℝ) (i : ι) :
    MeasurePreserving (Function.eval i) (isotropicGaussianPi ι σ)
      (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) := by
  rw [isotropicGaussianPi_def]; exact measurePreserving_eval _ i

/-- Sample evaluation at `j : κ` preserves measure from `sampleGaussianPi κ ι σ` to
`isotropicGaussianPi ι σ`. -/
theorem measurePreserving_eval_sampleGaussianPi {κ ι : Type*} [Fintype κ] [Fintype ι] (σ : ℝ)
    (j : κ) :
    MeasurePreserving (Function.eval j) (sampleGaussianPi κ ι σ) (isotropicGaussianPi ι σ) := by
  rw [sampleGaussianPi_def]; exact measurePreserving_eval _ j

/-- Scalar multiplication `z ↦ σ • z` pushes `stdGaussianPi ι` forward to
`isotropicGaussianPi ι σ` for every `σ : ℝ` (including `σ = 0`). -/
theorem measurePreserving_smul_stdGaussianPi (ι : Type*) [Fintype ι] (σ : ℝ) :
    MeasurePreserving (fun z : ι → ℝ ↦ σ • z) (stdGaussianPi ι) (isotropicGaussianPi ι σ) := by
  rw [stdGaussianPi_def, isotropicGaussianPi_def]
  have h1 : MeasurePreserving (fun x : ℝ ↦ σ * x) (gaussianReal 0 1)
      (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))) :=
    ⟨by fun_prop, by simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) σ⟩
  exact measurePreserving_pi _ _ fun _ ↦ h1

/-- Pushforward identity `(stdGaussianPi ι).map (σ • ·) = isotropicGaussianPi ι σ`. -/
theorem map_smul_stdGaussianPi (ι : Type*) [Fintype ι] (σ : ℝ) :
    (stdGaussianPi ι).map (fun z : ι → ℝ ↦ σ • z) = isotropicGaussianPi ι σ :=
  (measurePreserving_smul_stdGaussianPi ι σ).map_eq

/-- Negation `z ↦ -z` preserves `stdGaussianPi ι`. -/
theorem measurePreserving_neg_stdGaussianPi (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun z : ι → ℝ ↦ -z) (stdGaussianPi ι) (stdGaussianPi ι) := by
  have h := measurePreserving_smul_stdGaussianPi ι (-1)
  rw [isotropicGaussianPi_neg, isotropicGaussianPi_one] at h
  simpa [neg_one_smul] using h

/-- Scalar multiplication `z ↦ σ • z` pushes `sampleGaussianPi κ ι 1` forward to
`sampleGaussianPi κ ι σ` for every `σ : ℝ`. -/
theorem measurePreserving_smul_sampleGaussianPi (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) :
    MeasurePreserving (fun z : κ → ι → ℝ ↦ σ • z) (sampleGaussianPi κ ι 1)
      (sampleGaussianPi κ ι σ) := by
  rw [sampleGaussianPi_one, sampleGaussianPi_def]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_smul_stdGaussianPi ι σ

/-- Reindexing along a bijection `e : ι₁ ≃ ι₂` via `z ↦ z ∘ e` preserves `stdGaussianPi`. -/
theorem measurePreserving_comp_equiv_stdGaussianPi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) :
    MeasurePreserving (fun z : ι₂ → ℝ ↦ z ∘ e) (stdGaussianPi ι₂) (stdGaussianPi ι₁) := by
  rw [stdGaussianPi_def, stdGaussianPi_def]
  convert measurePreserving_piCongrLeft (α := fun _ : ι₁ ↦ ℝ)
    (fun _ : ι₁ ↦ gaussianReal 0 1) e.symm using 1
  ext z i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Under `sampleGaussianPi κ ι σ`, the `κ` perturbation vectors are mutually independent. -/
theorem iIndepFun_eval_sampleGaussianPi (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) :
    iIndepFun (fun (j : κ) (ε : κ → ι → ℝ) ↦ ε j) (sampleGaussianPi κ ι σ) := by
  rw [sampleGaussianPi_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Under `sampleGaussianPi κ ι σ`, each coordinate vector `ε ↦ ε j` has law
`isotropicGaussianPi ι σ`. -/
theorem hasLaw_eval_sampleGaussianPi (κ ι : Type*) [Fintype κ] [Fintype ι] (σ : ℝ) (j : κ) :
    HasLaw (fun ε : κ → ι → ℝ ↦ ε j) (isotropicGaussianPi ι σ) (sampleGaussianPi κ ι σ) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval_sampleGaussianPi σ j).map_eq⟩

/-- Any family of mutually independent random vectors `ε : κ → Ω → ι → ℝ` on `(Ω, P)` with
marginal laws `isotropicGaussianPi ι σ` has joint law `sampleGaussianPi κ ι σ`. -/
theorem hasLaw_sampleGaussianPi_of_iIndepFun {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Fintype ι] {P : Measure Ω} {ε : κ → Ω → ι → ℝ} {σ : ℝ}
    (hindep : iIndepFun ε P) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) P) :
    HasLaw (fun ω j ↦ ε j ω) (sampleGaussianPi κ ι σ) P where
  aemeasurable := AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable
  map_eq := by
    rw [hindep.map_fun_eq_pi_map fun j ↦ (hlaw j).aemeasurable, sampleGaussianPi_def]
    exact congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq)

end GaussianProductMeasures

/-! ### 2. Regularity, moments, positivity, and Poincaré bound for the Gaussian tropical norm -/

section GaussianTropMoments

/-- Reindexing coordinates along a bijection preserves `tropNorm`. -/
theorem tropNorm_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (x : ι₂ → ℝ) : tropNorm (x ∘ e) = tropNorm x := by
  refine le_antisymm ((tropNorm_le_iff (tropNorm_nonneg x)).2 fun i j ↦
    sub_le_tropNorm x (e i) (e j))
    ((tropNorm_le_iff (tropNorm_nonneg (x ∘ e))).2 fun i j ↦ by
      simpa [Function.comp_apply] using sub_le_tropNorm (x ∘ e) (e.symm i) (e.symm j))

/-- When `ι` has at most one element, `tropNorm` vanishes identically. -/
@[simp]
theorem tropNorm_eq_zero_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (x : ι → ℝ) :
    tropNorm x = 0 :=
  (tropNorm_eq_zero_iff x).2 fun i j ↦ congrArg x (Subsingleton.elim i j)

/-- Bound `tropNorm x ≤ 2 * ‖x‖` in terms of the `L^∞` norm on `ι → ℝ`. -/
theorem tropNorm_le_two_mul_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    tropNorm x ≤ 2 * ‖x‖ :=
  (tropNorm_le_iff (by positivity)).2 fun i j ↦ by
    linarith [(abs_le.1 (norm_le_pi_norm x i)).2, (abs_le.1 (norm_le_pi_norm x j)).1]

/-- Bound `tropNorm x ≤ 2 * ∑ i, |x i|` in terms of the `L^1` coordinate sum. -/
theorem tropNorm_le_two_mul_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    tropNorm x ≤ 2 * ∑ i : ι, |x i| := by
  have hsum_nonneg : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (tropNorm_le_iff (by positivity)).2 fun i j ↦ ?_
  have hi := Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)
  linarith [le_abs_self (x i), neg_abs_le (x j)]

/-- `tropNorm` is `2`-Lipschitz with respect to the `L^∞` metric on `ι → ℝ`. -/
theorem lipschitzWith_two_tropNorm (ι : Type*) [Fintype ι] :
    LipschitzWith 2 (tropNorm : (ι → ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  exact (tropNorm_sub_tropNorm_le x y).trans (tropNorm_le_two_mul_norm (x - y))

/-- Continuity of `tropNorm` on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_tropNorm {ι : Type*} [Fintype ι] : Continuous (tropNorm : (ι → ℝ) → ℝ) :=
  (lipschitzWith_two_tropNorm ι).continuous

/-- Borel measurability of `tropNorm` on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_tropNorm {ι : Type*} [Fintype ι] : Measurable (tropNorm : (ι → ℝ) → ℝ) :=
  continuous_tropNorm.measurable

/-- `tropNorm` belongs to $L^p$ of `isotropicGaussianPi ι σ` for every finite exponent `p`. -/
theorem memLp_tropNorm_isotropicGaussianPi (ι : Type*) [Fintype ι] (σ : ℝ) (p : ℝ≥0) :
    MemLp (tropNorm : (ι → ℝ) → ℝ) p (isotropicGaussianPi ι σ) := by
  have hcoord : ∀ i : ι, MemLp (fun z : ι → ℝ ↦ |z i|) p (isotropicGaussianPi ι σ) := fun i ↦
    ((memLp_id_gaussianReal (μ := 0) (v := .mk (σ ^ 2) (sq_nonneg σ)) p).comp_measurePreserving
      (measurePreserving_eval_isotropicGaussianPi σ i)).abs
  have hsum : MemLp (fun z : ι → ℝ ↦ 2 * ∑ i : ι, |z i|) p (isotropicGaussianPi ι σ) :=
    (memLp_finsetSum (Finset.univ : Finset ι) fun i _ ↦ hcoord i).const_mul 2
  refine hsum.mono' continuous_tropNorm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (tropNorm_nonneg z)]
  exact tropNorm_le_two_mul_sum_abs z

/-- `tropNorm` is square-integrable under `stdGaussianPi ι`. -/
theorem memLp_two_tropNorm_stdGaussianPi (ι : Type*) [Fintype ι] :
    MemLp (tropNorm : (ι → ℝ) → ℝ) 2 (stdGaussianPi ι) := by
  rw [← isotropicGaussianPi_one]; exact memLp_tropNorm_isotropicGaussianPi ι 1 2

/-- `tropNorm` is integrable under `stdGaussianPi ι`. -/
theorem integrable_tropNorm_stdGaussianPi (ι : Type*) [Fintype ι] :
    Integrable (tropNorm : (ι → ℝ) → ℝ) (stdGaussianPi ι) :=
  (memLp_two_tropNorm_stdGaussianPi ι).integrable one_le_two

/-- Expected tropical seminorm $\mathbb{E}\|Z\|_{\mathrm{tr}}$ for $Z \sim N(0, I)$ indexed by a
finite type `ι`. -/
noncomputable def gaussTropMeanOf (ι : Type*) [Fintype ι] : ℝ :=
  ∫ z, tropNorm z ∂stdGaussianPi ι

/-- Defining integral formula for `gaussTropMeanOf`. -/
lemma gaussTropMeanOf_def (ι : Type*) [Fintype ι] :
    gaussTropMeanOf ι = ∫ z, tropNorm z ∂stdGaussianPi ι := by rfl

/-- Variance $\mathrm{Var}(\|Z\|_{\mathrm{tr}})$ of the tropical seminorm for $Z \sim N(0, I)$
indexed by a finite type `ι`. -/
noncomputable def gaussTropVarOf (ι : Type*) [Fintype ι] : ℝ :=
  variance tropNorm (stdGaussianPi ι)

/-- Defining variance formula for `gaussTropVarOf`. -/
lemma gaussTropVarOf_def (ι : Type*) [Fintype ι] :
    gaussTropVarOf ι = variance tropNorm (stdGaussianPi ι) := by rfl

/-- Expected tropical seminorm $E(q) = \mathbb{E}\|Z\|_{\mathrm{tr}}$ for $Z \sim N(0, I_q)$ on
`Fin q → ℝ`. -/
noncomputable def gaussTropMean (q : ℕ) : ℝ := gaussTropMeanOf (Fin q)

/-- Defining integral formula for `gaussTropMean`. -/
lemma gaussTropMean_def (q : ℕ) :
    gaussTropMean q = ∫ z, tropNorm z ∂stdGaussianPi (Fin q) := by rfl

/-- Variance $V(q) = \mathrm{Var}(\|Z\|_{\mathrm{tr}})$ for $Z \sim N(0, I_q)$ on `Fin q → ℝ`. -/
noncomputable def gaussTropVar (q : ℕ) : ℝ := gaussTropVarOf (Fin q)

/-- Defining variance formula for `gaussTropVar`. -/
lemma gaussTropVar_def (q : ℕ) :
    gaussTropVar q = variance tropNorm (stdGaussianPi (Fin q)) := by rfl

/-- Invariance of `gaussTropMeanOf` under bijective reindexing of coordinates. -/
theorem gaussTropMeanOf_congr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    gaussTropMeanOf ι₁ = gaussTropMeanOf ι₂ := by
  have hmp := measurePreserving_comp_equiv_stdGaussianPi e
  rw [gaussTropMeanOf_def, ← hmp.map_eq,
    integral_map hmp.aemeasurable continuous_tropNorm.aestronglyMeasurable, gaussTropMeanOf_def]
  exact integral_congr_ae (.of_forall (tropNorm_comp_equiv e))

/-- Invariance of `gaussTropVarOf` under bijective reindexing of coordinates. -/
theorem gaussTropVarOf_congr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    gaussTropVarOf ι₁ = gaussTropVarOf ι₂ := by
  have hmp := measurePreserving_comp_equiv_stdGaussianPi e
  rw [gaussTropVarOf_def, ← hmp.variance_fun_comp measurable_tropNorm.aemeasurable,
    gaussTropVarOf_def]
  exact variance_congr (.of_forall (tropNorm_comp_equiv e))

/-- `gaussTropMeanOf ι` depends only on the cardinality `Fintype.card ι`. -/
@[simp, grind =]
theorem gaussTropMeanOf_eq_gaussTropMean (ι : Type*) [Fintype ι] :
    gaussTropMeanOf ι = gaussTropMean (Fintype.card ι) := gaussTropMeanOf_congr (Fintype.equivFin ι)

/-- `gaussTropVarOf ι` depends only on the cardinality `Fintype.card ι`. -/
@[simp, grind =]
theorem gaussTropVarOf_eq_gaussTropVar (ι : Type*) [Fintype ι] :
    gaussTropVarOf ι = gaussTropVar (Fintype.card ι) := gaussTropVarOf_congr (Fintype.equivFin ι)

/-- Nonnegativity of `gaussTropMeanOf ι`. -/
theorem gaussTropMeanOf_nonneg (ι : Type*) [Fintype ι] : 0 ≤ gaussTropMeanOf ι :=
  integral_nonneg fun z ↦ tropNorm_nonneg z

/-- Nonnegativity of `gaussTropMean q`. -/
theorem gaussTropMean_nonneg (q : ℕ) : 0 ≤ gaussTropMean q := gaussTropMeanOf_nonneg (Fin q)

/-- Nonnegativity of `gaussTropVarOf ι`. -/
theorem gaussTropVarOf_nonneg (ι : Type*) [Fintype ι] : 0 ≤ gaussTropVarOf ι := variance_nonneg _ _

/-- Nonnegativity of `gaussTropVar q`. -/
theorem gaussTropVar_nonneg (q : ℕ) : 0 ≤ gaussTropVar q := gaussTropVarOf_nonneg (Fin q)

/-- When `ι` has at most one element, `gaussTropMeanOf ι = 0`. -/
theorem gaussTropMeanOf_eq_zero_of_subsingleton (ι : Type*) [Fintype ι] [Subsingleton ι] :
    gaussTropMeanOf ι = 0 := by rw [gaussTropMeanOf_def]; simp

/-- When `ι` has at most one element, `gaussTropVarOf ι = 0`. -/
theorem gaussTropVarOf_eq_zero_of_subsingleton (ι : Type*) [Fintype ι] [Subsingleton ι] :
    gaussTropVarOf ι = 0 := by
  rw [gaussTropVarOf_def, show (tropNorm : (ι → ℝ) → ℝ) = 0 from
    funext tropNorm_eq_zero_of_subsingleton, variance_zero]

@[simp, grind =] theorem gaussTropMean_zero : gaussTropMean 0 = 0 :=
  gaussTropMeanOf_eq_zero_of_subsingleton (Fin 0)

@[simp, grind =] theorem gaussTropMean_one : gaussTropMean 1 = 0 :=
  gaussTropMeanOf_eq_zero_of_subsingleton (Fin 1)

@[simp, grind =] theorem gaussTropVar_zero : gaussTropVar 0 = 0 :=
  gaussTropVarOf_eq_zero_of_subsingleton (Fin 0)

@[simp, grind =] theorem gaussTropVar_one : gaussTropVar 1 = 0 :=
  gaussTropVarOf_eq_zero_of_subsingleton (Fin 1)

private lemma exists_tropNorm_eq_one (ι : Type*) [Fintype ι] [Nontrivial ι] :
    ∃ z : ι → ℝ, tropNorm z = 1 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨Pi.single i 1, le_antisymm ((tropNorm_le_iff zero_le_one).2 fun a b ↦ ?_) ?_⟩
  · have ha : (Pi.single i (1 : ℝ) : ι → ℝ) a ≤ 1 := by by_cases hai : a = i <;> simp [hai]
    have hb : 0 ≤ (Pi.single i (1 : ℝ) : ι → ℝ) b := by by_cases hbi : b = i <;> simp [hbi]
    linarith
  · simpa [hij.symm] using sub_le_tropNorm (Pi.single i (1 : ℝ)) i j

/-- Strict positivity of `gaussTropMeanOf ι` whenever `ι` has at least two elements. -/
theorem gaussTropMeanOf_pos (ι : Type*) [Fintype ι] [Nontrivial ι] :
    0 < gaussTropMeanOf ι := by
  refine lt_of_le_of_ne (gaussTropMeanOf_nonneg ι) fun h0 ↦ ?_
  have hae : (tropNorm : (ι → ℝ) → ℝ) =ᵐ[stdGaussianPi ι] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ tropNorm_nonneg z)
      (integrable_tropNorm_stdGaussianPi ι)).1 h0.symm
  have heq : (tropNorm : (ι → ℝ) → ℝ) = 0 :=
    Measure.eq_of_ae_eq hae continuous_tropNorm continuous_const
  obtain ⟨z, hz⟩ := exists_tropNorm_eq_one ι
  linarith [show tropNorm z = 0 from congrFun heq z]

/-- Strict positivity $E(q) > 0$ for all ambient dimensions $q \ge 2$. -/
theorem gaussTropMean_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gaussTropMean q := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  exact gaussTropMeanOf_pos (Fin q)

/-- Exact characterization: `0 < gaussTropMean q` if and only if `2 ≤ q`. -/
theorem gaussTropMean_pos_iff {q : ℕ} : 0 < gaussTropMean q ↔ 2 ≤ q := by
  refine ⟨fun h ↦ ?_, gaussTropMean_pos⟩
  by_contra hlt
  interval_cases q <;> simp at h

/-- Strict positivity of `gaussTropVarOf ι` whenever `ι` has at least two elements. -/
theorem gaussTropVarOf_pos (ι : Type*) [Fintype ι] [Nontrivial ι] :
    0 < gaussTropVarOf ι := by
  refine lt_of_le_of_ne (gaussTropVarOf_nonneg ι) fun h0 ↦ ?_
  have hae : ∀ᵐ z ∂stdGaussianPi ι, tropNorm z = (stdGaussianPi ι)[tropNorm] :=
    ae_eq_integral_of_variance_eq_zero (memLp_two_tropNorm_stdGaussianPi ι) h0.symm
  have heq : (tropNorm : (ι → ℝ) → ℝ) = fun _ ↦ (stdGaussianPi ι)[tropNorm] :=
    Measure.eq_of_ae_eq hae continuous_tropNorm continuous_const
  have hc0 : (stdGaussianPi ι)[tropNorm] = 0 := by simpa using (congrFun heq 0).symm
  obtain ⟨z, hz⟩ := exists_tropNorm_eq_one ι
  linarith [congrFun heq z]

/-- Strict positivity $V(q) > 0$ for all ambient dimensions $q \ge 2$. -/
theorem gaussTropVar_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gaussTropVar q := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  exact gaussTropVarOf_pos (Fin q)

/-- Exact characterization: `0 < gaussTropVar q` if and only if `2 ≤ q`. -/
theorem gaussTropVar_pos_iff {q : ℕ} : 0 < gaussTropVar q ↔ 2 ≤ q := by
  refine ⟨fun h ↦ ?_, gaussTropVar_pos⟩
  by_contra hlt
  interval_cases q <;> simp at h

/-- **Dimension-free Gaussian Poincaré variance bound**: for every finite index type `ι`,
$\mathrm{Var}(\|Z\|_{\mathrm{tr}}) \le 4$ for $Z \sim N(0, I)$. -/
theorem gaussTropVarOf_le_four (ι : Type*) [Fintype ι] : gaussTropVarOf ι ≤ 4 := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ tropNorm (WithLp.ofLp x)
  have hg_lip : LipschitzWith 2 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := (lipschitzWith_two_tropNorm ι).dist_le_mul x.ofLp y.ofLp
    have h2 := (PiLp.lipschitzWith_ofLp (p := 2) (β := fun _ : ι ↦ ℝ)).dist_le_mul x y
    rw [NNReal.coe_ofNat] at h1 ⊢
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have hmap : (stdGaussianPi ι).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := by
    rw [stdGaussianPi_def, map_pi_eq_stdGaussian]
  have hmp : MeasurePreserving (WithLp.toLp 2) (stdGaussianPi ι)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable, hmap⟩
  have hg_mem : MemLp g 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hmp.map_eq, memLp_map_measure_iff hg_lip.continuous.aestronglyMeasurable hmp.aemeasurable]
    exact memLp_two_tropNorm_stdGaussianPi ι
  have hvar : gaussTropVarOf ι = variance g (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hmp.variance_fun_comp hg_lip.continuous.measurable.aemeasurable]; rfl
  rw [hvar]
  have hpoinc :=
    (TauCeti.Probability.poincareInequality_stdGaussian
      (EuclideanSpace ℝ ι)).variance_le_of_lipschitzWith zero_le_one hg_lip hg_mem
  norm_num at hpoinc
  exact hpoinc

/-- **Dimension-free Gaussian Poincaré variance bound**: $V(q) \le 4$ for every
$q \in \mathbb{N}$. -/
theorem gaussTropVar_le_four (q : ℕ) : gaussTropVar q ≤ 4 :=
  gaussTropVarOf_le_four (Fin q)

end GaussianTropMoments

/-! ### 3. Chebyshev concentration for sums of Gaussian tropical norms -/

section ChebyshevSumTropNorm

private lemma memLp_two_sum_tropNorm (κ ι : Type*) [Fintype κ] [Fintype ι] :
    MemLp (fun z : κ → ι → ℝ ↦ ∑ j : κ, tropNorm (z j)) 2 (sampleGaussianPi κ ι 1) := by
  rw [sampleGaussianPi_one]
  exact memLp_finsetSum (Finset.univ : Finset κ) fun j _ ↦
    (memLp_two_tropNorm_stdGaussianPi ι).comp_measurePreserving (measurePreserving_eval _ j)

private lemma integral_sum_tropNorm_sampleGaussianPi_one (κ ι : Type*) [Fintype κ] [Fintype ι] :
    ∫ z, (∑ j : κ, tropNorm (z j)) ∂sampleGaussianPi κ ι 1 =
      (Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) := by
  rw [sampleGaussianPi_one, integral_finsetSum (Finset.univ : Finset κ)]
  · have hterm : ∀ j : κ,
        ∫ z : κ → ι → ℝ, tropNorm (z j) ∂Measure.pi (fun _ : κ ↦ stdGaussianPi ι) =
          gaussTropMean (Fintype.card ι) := fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : κ ↦ stdGaussianPi ι) j
      have hint := integral_map (μ := Measure.pi fun _ : κ ↦ stdGaussianPi ι) (φ := Function.eval j)
        hmp.aemeasurable (f := tropNorm) continuous_tropNorm.aestronglyMeasurable
      rw [hmp.map_eq] at hint
      rw [← hint, ← gaussTropMeanOf_def, gaussTropMeanOf_eq_gaussTropMean]
    simp [hterm]
  · intro j _
    exact ((memLp_two_tropNorm_stdGaussianPi ι).comp_measurePreserving
      (measurePreserving_eval _ j)).integrable one_le_two

private lemma variance_sum_tropNorm_sampleGaussianPi_one (κ ι : Type*) [Fintype κ] [Fintype ι] :
    variance (fun z : κ → ι → ℝ ↦ ∑ j : κ, tropNorm (z j)) (sampleGaussianPi κ ι 1) =
      (Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) := by
  rw [sampleGaussianPi_one]
  have hsum : (fun z : κ → ι → ℝ ↦ ∑ j : κ, tropNorm (z j)) =
      ∑ j : κ, fun z : κ → ι → ℝ ↦ tropNorm (z j) := by ext z; simp
  rw [hsum, variance_sum_pi fun _ ↦ memLp_two_tropNorm_stdGaussianPi ι]
  simp [← gaussTropVarOf_def, gaussTropVarOf_eq_gaussTropVar]

private lemma measureReal_chebyshev_sum_tropNorm_compl (κ ι : Type*) [Fintype κ] [Fintype ι]
    {c : ℝ} (hc : 0 < c) :
    (sampleGaussianPi κ ι 1).real
      {z : κ → ι → ℝ |
        c ≤ |(∑ j : κ, tropNorm (z j)) -
          (Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι)|} ≤
      (Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / c ^ 2 := by
  let S : (κ → ι → ℝ) → ℝ := fun z ↦ ∑ j : κ, tropNorm (z j)
  have hcheb := meas_ge_le_variance_div_sq (memLp_two_sum_tropNorm κ ι) hc
  have hmean : (sampleGaussianPi κ ι 1)[S] =
      (Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) :=
    integral_sum_tropNorm_sampleGaussianPi_one κ ι
  have hvar : variance S (sampleGaussianPi κ ι 1) =
      (Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) :=
    variance_sum_tropNorm_sampleGaussianPi_one κ ι
  rw [hmean, hvar] at hcheb
  have hnonneg : 0 ≤ (Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / c ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (gaussTropVar_nonneg _)) (sq_nonneg c)
  rw [measureReal_def, ← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

/-- **Chebyshev tail bound for the sum of tropical norms (strict event `< R`)**: for an independent
sample `ε` drawn from `sampleGaussianPi κ ι σ` (`0 ≤ σ`) and confidence parameter `0 < η`, if
$\sigma(n E(q) + \sqrt{n V(q) / \eta}) < R$ where $n = |\kappa|$ and $q = |\iota|$, then
$\mathbb{P}(\sum_{j \in \kappa} \|\varepsilon_j\|_{\mathrm{tr}} < R) \ge 1 - \eta$. -/
theorem measureReal_sum_tropNorm_lt_ge (κ ι : Type*) [Fintype κ] [Fintype ι]
    {η σ R : ℝ} (hη : 0 < η) (hσ : 0 ≤ σ)
    (hR : σ * ((Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) +
      Real.sqrt ((Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / η)) < R) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) < R} := by
  let n : ℝ := Fintype.card κ
  let E : ℝ := gaussTropMean (Fintype.card ι)
  let V : ℝ := gaussTropVar (Fintype.card ι)
  have hmp := measurePreserving_smul_sampleGaussianPi κ ι σ
  have hmeas_sum : Measurable (fun ε : κ → ι → ℝ ↦ ∑ j : κ, tropNorm (ε j)) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_tropNorm.comp (measurable_pi_apply j)
  have hset_meas : MeasurableSet {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) < R} :=
    measurableSet_Iio.preimage hmeas_sum
  have hpull : (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) < R} =
      (sampleGaussianPi κ ι 1).real {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) < R} := by
    rw [measureReal_def, measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hset_meas]
    congr 2; ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.smul_apply, tropNorm_smul, abs_of_nonneg hσ,
      ← Finset.mul_sum]
  rw [hpull]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp only [zero_mul] at hR ⊢
    have huniv : {z : κ → ι → ℝ | (0 : ℝ) < R} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hR
    rw [huniv, probReal_univ]; linarith
  · set c : ℝ := R / σ - n * E
    have hrad_nonneg : 0 ≤ n * V / η :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (gaussTropVar_nonneg _)) hη.le
    have hsqrt_lt_c : Real.sqrt (n * V / η) < c := by
      have hdiv : n * E + Real.sqrt (n * V / η) < R / σ :=
        (lt_div_iff₀ hσ_pos).2 (by simpa [mul_comm σ, n, E, V] using hR)
      linarith
    have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hsqrt_lt_c
    have hE_Meas : MeasurableSet {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) < R} :=
      measurableSet_Iio.preimage (measurable_const.mul hmeas_sum)
    have hcompl_eq := probReal_compl_eq_one_sub (μ := sampleGaussianPi κ ι 1) hE_Meas
    have hsub : {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) < R}ᶜ ⊆
        {z : κ → ι → ℝ | c ≤ |(∑ j : κ, tropNorm (z j)) - n * E|} := fun z hz ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hz ⊢
      have hdiv : R / σ ≤ ∑ j : κ, tropNorm (z j) := (div_le_iff₀ hσ_pos).2 (by linarith)
      exact (show c ≤ (∑ j : κ, tropNorm (z j)) - n * E by linarith).trans (le_abs_self _)
    have hcompl_le : (sampleGaussianPi κ ι 1).real
        {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) < R}ᶜ ≤ n * V / c ^ 2 :=
      (measureReal_mono hsub).trans (measureReal_chebyshev_sum_tropNorm_compl κ ι hc_pos)
    have hsq : n * V / η < c ^ 2 := by
      have h := (sq_lt_sq₀ (Real.sqrt_nonneg _) hc_pos.le).2 hsqrt_lt_c
      rwa [Real.sq_sqrt hrad_nonneg] at h
    have hv_le_η : n * V / c ^ 2 ≤ η := by
      rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
      exact ((div_lt_iff₀ hη).1 hsq).le.trans_eq (mul_comm _ _)
    linarith

/-- **Chebyshev tail bound for the sum of tropical norms (closed event `≤ R`)**: for an independent
sample `ε` drawn from `sampleGaussianPi κ ι σ` (`0 ≤ σ`) and confidence parameter `0 < η`, if
$\sigma(n E(q) + \sqrt{n V(q) / \eta}) \le R$ where $n = |\kappa|$ and $q = |\iota|$, then
$\mathbb{P}(\sum_{j \in \kappa} \|\varepsilon_j\|_{\mathrm{tr}} \le R) \ge 1 - \eta$. -/
theorem measureReal_sum_tropNorm_le_ge (κ ι : Type*) [Fintype κ] [Fintype ι]
    {η σ R : ℝ} (hη : 0 < η) (hσ : 0 ≤ σ)
    (hR : σ * ((Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) +
      Real.sqrt ((Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / η)) ≤ R) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) ≤ R} := by
  have hR_nonneg : 0 ≤ R := (mul_nonneg hσ (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (gaussTropMean_nonneg _)) (Real.sqrt_nonneg _))).trans hR
  by_cases hdeg : Fintype.card κ = 0 ∨ Fintype.card ι ≤ 1
  · have hzero : ∀ ε : κ → ι → ℝ, ∑ j : κ, tropNorm (ε j) = 0 := fun ε ↦ by
      rcases hdeg with hκ | hι
      · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hκ; simp
      · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hι; simp
    have huniv : {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) ≤ R} = Set.univ :=
      Set.eq_univ_of_forall fun ε ↦ by rw [Set.mem_ofPred_eq, hzero ε]; exact hR_nonneg
    rw [huniv, probReal_univ]; linarith
  · push Not at hdeg
    obtain ⟨hκ_pos, hι_gt⟩ := hdeg
    have hκ1 : 1 ≤ Fintype.card κ := by omega
    have hι2 : 2 ≤ Fintype.card ι := by omega
    let n : ℝ := Fintype.card κ
    let E : ℝ := gaussTropMean (Fintype.card ι)
    let V : ℝ := gaussTropVar (Fintype.card ι)
    have hmp := measurePreserving_smul_sampleGaussianPi κ ι σ
    have hmeas_sum : Measurable (fun ε : κ → ι → ℝ ↦ ∑ j : κ, tropNorm (ε j)) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_tropNorm.comp (measurable_pi_apply j)
    have hset_meas : MeasurableSet {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) ≤ R} :=
      measurableSet_Iic.preimage hmeas_sum
    have hpull : (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) ≤ R} =
        (sampleGaussianPi κ ι 1).real {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) ≤ R} := by
      rw [measureReal_def, measureReal_def, ← hmp.map_eq,
        Measure.map_apply hmp.measurable hset_meas]
      congr 2; ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.smul_apply, tropNorm_smul,
        abs_of_nonneg hσ, ← Finset.mul_sum]
    rw [hpull]
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp only [zero_mul]
      have huniv : {z : κ → ι → ℝ | (0 : ℝ) ≤ R} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ hR_nonneg
      rw [huniv, probReal_univ]; linarith
    · set c : ℝ := R / σ - n * E
      have hn_pos : 0 < n := Nat.cast_pos.2 hκ1
      have hV_pos : 0 < V := gaussTropVar_pos hι2
      have hrad_pos : 0 < n * V / η := div_pos (mul_pos hn_pos hV_pos) hη
      have hsqrt_pos : 0 < Real.sqrt (n * V / η) := Real.sqrt_pos.2 hrad_pos
      have hsqrt_le_c : Real.sqrt (n * V / η) ≤ c := by
        have hdiv : n * E + Real.sqrt (n * V / η) ≤ R / σ :=
          (le_div_iff₀ hσ_pos).2 (by simpa [mul_comm σ, n, E, V] using hR)
        linarith
      have hc_pos : 0 < c := hsqrt_pos.trans_le hsqrt_le_c
      have hE_Meas : MeasurableSet {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) ≤ R} :=
        measurableSet_Iic.preimage (measurable_const.mul hmeas_sum)
      have hcompl_eq := probReal_compl_eq_one_sub (μ := sampleGaussianPi κ ι 1) hE_Meas
      have hsub : {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) ≤ R}ᶜ ⊆
          {z : κ → ι → ℝ | c ≤ |(∑ j : κ, tropNorm (z j)) - n * E|} := fun z hz ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
        have hdiv : R / σ < ∑ j : κ, tropNorm (z j) := (div_lt_iff₀ hσ_pos).2 (by linarith)
        exact (show c ≤ (∑ j : κ, tropNorm (z j)) - n * E by linarith).trans (le_abs_self _)
      have hcompl_le : (sampleGaussianPi κ ι 1).real
          {z : κ → ι → ℝ | σ * (∑ j : κ, tropNorm (z j)) ≤ R}ᶜ ≤ n * V / c ^ 2 :=
        (measureReal_mono hsub).trans (measureReal_chebyshev_sum_tropNorm_compl κ ι hc_pos)
      have hsq : n * V / η ≤ c ^ 2 := by
        have h := (sq_le_sq₀ hsqrt_pos.le hc_pos.le).2 hsqrt_le_c
        rwa [Real.sq_sqrt hrad_pos.le] at h
      have hv_le_η : n * V / c ^ 2 ≤ η := by
        rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
        exact ((div_le_iff₀ hη).1 hsq).trans_eq (mul_comm _ _)
      linarith

private lemma measureReal_of_hasLaw_sampleGaussianPi {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] {P : Measure Ω} {ε : κ → Ω → ι → ℝ} {σ : ℝ}
    (hindep : iIndepFun ε P) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) P)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω : Ω | (∑ j : κ, tropNorm (ε j ω)) ∈ B} =
      (sampleGaussianPi κ ι σ).real {z : κ → ι → ℝ | (∑ j : κ, tropNorm (z j)) ∈ B} := by
  have hjoint := hasLaw_sampleGaussianPi_of_iIndepFun hindep hlaw
  have hset : MeasurableSet {z : κ → ι → ℝ | (∑ j : κ, tropNorm (z j)) ∈ B} :=
    hB.preimage (Finset.measurable_sum _ fun j _ ↦ measurable_tropNorm.comp (measurable_pi_apply j))
  rw [measureReal_def, measureReal_def, ← hjoint.map_eq,
    Measure.map_apply_of_aemeasurable hjoint.aemeasurable hset]; rfl

/-- General probability-space version of `measureReal_sum_tropNorm_lt_ge` for any mutually
independent family `ε : κ → Ω → ι → ℝ` with marginal laws `isotropicGaussianPi ι σ`. -/
theorem measureReal_sum_tropNorm_lt_ge_of_iIndepFun {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] {P : Measure Ω} {ε : κ → Ω → ι → ℝ} {η σ R : ℝ}
    (hindep : iIndepFun ε P) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) P)
    (hη : 0 < η) (hσ : 0 ≤ σ)
    (hR : σ * ((Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) +
      Real.sqrt ((Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / η)) < R) :
    1 - η ≤ P.real {ω : Ω | ∑ j : κ, tropNorm (ε j ω) < R} := by
  change 1 - η ≤ P.real {ω : Ω | (∑ j : κ, tropNorm (ε j ω)) ∈ Set.Iio R}
  rw [measureReal_of_hasLaw_sampleGaussianPi hindep hlaw measurableSet_Iio]
  exact measureReal_sum_tropNorm_lt_ge κ ι hη hσ hR

/-- General probability-space version of `measureReal_sum_tropNorm_le_ge` for any mutually
independent family `ε : κ → Ω → ι → ℝ` with marginal laws `isotropicGaussianPi ι σ`. -/
theorem measureReal_sum_tropNorm_le_ge_of_iIndepFun {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] {P : Measure Ω} {ε : κ → Ω → ι → ℝ} {η σ R : ℝ}
    (hindep : iIndepFun ε P) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) P)
    (hη : 0 < η) (hσ : 0 ≤ σ)
    (hR : σ * ((Fintype.card κ : ℝ) * gaussTropMean (Fintype.card ι) +
      Real.sqrt ((Fintype.card κ : ℝ) * gaussTropVar (Fintype.card ι) / η)) ≤ R) :
    1 - η ≤ P.real {ω : Ω | ∑ j : κ, tropNorm (ε j ω) ≤ R} := by
  change 1 - η ≤ P.real {ω : Ω | (∑ j : κ, tropNorm (ε j ω)) ∈ Set.Iic R}
  rw [measureReal_of_hasLaw_sampleGaussianPi hindep hlaw measurableSet_Iic]
  exact measureReal_sum_tropNorm_le_ge κ ι hη hσ hR

end ChebyshevSumTropNorm

/-! ### 4. Gaussian coordinate maximum and $\sqrt{\log q}$ extreme-value asymptotics -/

section GaussianMaximumAsymptotics

/-- Maximum coordinate $\max_{i \in \iota} x_i$ on `ι → ℝ`, taking value `0` when `ι` is empty. -/
noncomputable def coordMax {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h x else 0

/-- Defining `sup'` formula for `coordMax`. -/
lemma coordMax_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    coordMax x =
      if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h x else 0 := by rfl

/-- On a nonempty finite index type, `coordMax x` equals
`Finset.univ.sup' Finset.univ_nonempty x`. -/
theorem coordMax_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    coordMax x = Finset.univ.sup' Finset.univ_nonempty x := by simp [coordMax, Finset.univ_nonempty]

@[simp]
theorem coordMax_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (x : ι → ℝ) : coordMax x = 0 := by
  simp [coordMax]

/-- Every coordinate `x i` is bounded above by `coordMax x`. -/
theorem le_coordMax {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : x i ≤ coordMax x := by
  have : Nonempty ι := ⟨i⟩
  rw [coordMax_of_nonempty]; exact Finset.le_sup' x (Finset.mem_univ i)

/-- Reindexing coordinates along a bijection preserves `coordMax`. -/
theorem coordMax_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (x : ι₂ → ℝ) : coordMax (x ∘ e) = coordMax x := by
  rcases isEmpty_or_nonempty ι₂ with _ | _
  · have : IsEmpty ι₁ := e.isEmpty; simp
  · have : Nonempty ι₁ := e.nonempty
    rw [coordMax_of_nonempty (ι := ι₁), coordMax_of_nonempty (ι := ι₂)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' x (Finset.mem_univ (e i)))
      (Finset.sup'_le _ _ fun j _ ↦ ?_)
    have hj := Finset.le_sup' (x ∘ e) (Finset.mem_univ (e.symm j))
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at hj

/-- Decomposition `tropNorm x = coordMax x + coordMax (-x)` on any finite index type `ι`. -/
theorem tropNorm_eq_coordMax_add_coordMax_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    tropNorm x = coordMax x + coordMax (-x) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · rw [tropNorm_of_nonempty, coordMax_of_nonempty, coordMax_of_nonempty]
    have hinf : Finset.univ.inf' Finset.univ_nonempty x =
        -Finset.univ.sup' Finset.univ_nonempty (-x) := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i hi ↦ by
        have hi' := Finset.le_sup' (-x) hi
        simp only [Pi.neg_apply] at hi'; linarith)
      obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (-x)
      rw [hsup]
      have hi' := Finset.inf'_le x hi
      simp only [Pi.neg_apply]; linarith
    rw [hinf]; ring

/-- `coordMax` is `1`-Lipschitz with respect to the `L^∞` norm on `ι → ℝ`. -/
theorem lipschitzWith_one_coordMax (ι : Type*) [Fintype ι] :
    LipschitzWith 1 (coordMax : (ι → ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · rw [coordMax_of_nonempty, coordMax_of_nonempty]
    refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (Finset.sup'_le _ _ fun i hi ↦ ?_),
      sub_le_iff_le_add.2 (Finset.sup'_le _ _ fun i hi ↦ ?_)⟩
    · have hxy : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
      linarith [(abs_le.1 hxy).2, Finset.le_sup' y hi]
    · have hxy : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
      linarith [(abs_le.1 hxy).1, Finset.le_sup' x hi]

/-- Continuity of `coordMax` on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_coordMax {ι : Type*} [Fintype ι] : Continuous (coordMax : (ι → ℝ) → ℝ) :=
  (lipschitzWith_one_coordMax ι).continuous

private lemma abs_coordMax_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    |coordMax x| ≤ ∑ i : ι, |x i| := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · rw [coordMax_of_nonempty]
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [hsup]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) hi

/-- `coordMax` belongs to $L^p$ of `stdGaussianPi ι` for every finite exponent `p`. -/
theorem memLp_coordMax_stdGaussianPi (ι : Type*) [Fintype ι] (p : ℝ≥0) :
    MemLp (coordMax : (ι → ℝ) → ℝ) p (stdGaussianPi ι) := by
  have hsum : MemLp (fun z : ι → ℝ ↦ ∑ i : ι, |z i|) p (stdGaussianPi ι) :=
    memLp_finsetSum (Finset.univ : Finset ι) fun i _ ↦
      ((memLp_id_gaussianReal (μ := 0) (v := 1) p).comp_measurePreserving
        (measurePreserving_eval_stdGaussianPi i)).abs
  refine hsum.mono' continuous_coordMax.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_coordMax_le_sum_abs z

/-- `coordMax` is integrable under `stdGaussianPi ι`. -/
theorem integrable_coordMax_stdGaussianPi (ι : Type*) [Fintype ι] :
    Integrable (coordMax : (ι → ℝ) → ℝ) (stdGaussianPi ι) :=
  (memLp_coordMax_stdGaussianPi ι 1).integrable le_rfl

/-- Expected coordinate maximum $\mathbb{E}[\max_{i \in \iota} Z_i]$ for $Z \sim N(0, I)$ indexed by
`ι`. -/
noncomputable def gaussMaxMeanOf (ι : Type*) [Fintype ι] : ℝ :=
  ∫ z, coordMax z ∂stdGaussianPi ι

/-- Defining integral formula for `gaussMaxMeanOf`. -/
lemma gaussMaxMeanOf_def (ι : Type*) [Fintype ι] :
    gaussMaxMeanOf ι = ∫ z, coordMax z ∂stdGaussianPi ι := by rfl

/-- Expected coordinate maximum $\mathbb{E}[\max_{l \in \mathrm{Fin}\,q} Z_l]$ for
$Z \sim N(0, I_q)$ (taking value `0` at $q = 0$). -/
noncomputable def gaussMaxMean (q : ℕ) : ℝ := gaussMaxMeanOf (Fin q)

/-- Defining integral formula for `gaussMaxMean`. -/
lemma gaussMaxMean_def (q : ℕ) :
    gaussMaxMean q = ∫ z, coordMax z ∂stdGaussianPi (Fin q) := by rfl

/-- Explicit `Finset.univ.sup'` integral representation of `gaussMaxMean q` for `1 ≤ q`. -/
theorem gaussMaxMean_eq_integral_sup' {q : ℕ} (hq : 1 ≤ q) :
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
    gaussMaxMean q =
      ∫ z, Finset.univ.sup' Finset.univ_nonempty z ∂stdGaussianPi (Fin q) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
  simp_rw [gaussMaxMean_def, coordMax_of_nonempty]

/-- Invariance of `gaussMaxMeanOf` under bijective reindexing. -/
theorem gaussMaxMeanOf_congr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    gaussMaxMeanOf ι₁ = gaussMaxMeanOf ι₂ := by
  have hmp := measurePreserving_comp_equiv_stdGaussianPi e
  rw [gaussMaxMeanOf_def, ← hmp.map_eq,
    integral_map hmp.aemeasurable continuous_coordMax.aestronglyMeasurable, gaussMaxMeanOf_def]
  exact integral_congr_ae (.of_forall (coordMax_comp_equiv e))

/-- `gaussMaxMeanOf ι` depends only on `Fintype.card ι`. -/
@[simp, grind =]
theorem gaussMaxMeanOf_eq_gaussMaxMean (ι : Type*) [Fintype ι] :
    gaussMaxMeanOf ι = gaussMaxMean (Fintype.card ι) :=
  gaussMaxMeanOf_congr (Fintype.equivFin ι)

/-- **Symmetry identity**: $\mathbb{E}\|Z\|_{\mathrm{tr}} = 2\,\mathbb{E}[\max_i Z_i]$ for every
finite index type `ι`. -/
theorem gaussTropMeanOf_eq_two_mul_gaussMaxMeanOf (ι : Type*) [Fintype ι] :
    gaussTropMeanOf ι = 2 * gaussMaxMeanOf ι := by
  have hmp := measurePreserving_neg_stdGaussianPi ι
  have hint_neg : Integrable (fun z : ι → ℝ ↦ coordMax (-z)) (stdGaussianPi ι) :=
    ((memLp_coordMax_stdGaussianPi ι 1).comp_measurePreserving hmp).integrable le_rfl
  have heq_neg : ∫ z : ι → ℝ, coordMax (-z) ∂stdGaussianPi ι = gaussMaxMeanOf ι := by
    have hint := integral_map (μ := stdGaussianPi ι) (φ := fun z : ι → ℝ ↦ -z)
      hmp.aemeasurable (f := coordMax) continuous_coordMax.aestronglyMeasurable
    rw [hmp.map_eq] at hint
    exact hint.symm.trans (gaussMaxMeanOf_def ι).symm
  rw [gaussTropMeanOf_def,
    show (tropNorm : (ι → ℝ) → ℝ) = fun z ↦ coordMax z + coordMax (-z) from
      funext tropNorm_eq_coordMax_add_coordMax_neg,
    integral_add (integrable_coordMax_stdGaussianPi ι) hint_neg, heq_neg, gaussMaxMeanOf_def]
  ring

/-- **Symmetry identity**: $E(q) = 2\,\mathbb{E}[\max_l Z_l]$ for every $q \in \mathbb{N}$. -/
theorem gaussTropMean_eq_two_mul_gaussMaxMean (q : ℕ) :
    gaussTropMean q = 2 * gaussMaxMean q :=
  gaussTropMeanOf_eq_two_mul_gaussMaxMeanOf (Fin q)

@[simp, grind =]
theorem gaussMaxMean_zero : gaussMaxMean 0 = 0 := by
  linarith [gaussTropMean_eq_two_mul_gaussMaxMean 0, gaussTropMean_zero]

@[simp, grind =]
theorem gaussMaxMean_one : gaussMaxMean 1 = 0 := by
  linarith [gaussTropMean_eq_two_mul_gaussMaxMean 1, gaussTropMean_one]

/-- Nonnegativity of `gaussMaxMean q`. -/
theorem gaussMaxMean_nonneg (q : ℕ) : 0 ≤ gaussMaxMean q := by
  linarith [gaussTropMean_eq_two_mul_gaussMaxMean q, gaussTropMean_nonneg q]

/-- **Non-asymptotic moment-generating-function upper bound**: for every $q \ge 1$,
$\mathbb{E}[\max_l Z_l] \le \sqrt{2 \log q}$. -/
theorem gaussMaxMean_le_sqrt_two_mul_log {q : ℕ} (hq : 1 ≤ q) :
    gaussMaxMean q ≤ Real.sqrt (2 * Real.log q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  · have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    have hq_gt_one : (1 : ℝ) < q := by exact_mod_cast hq2
    have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
    set t : ℝ := Real.sqrt (2 * Real.log (q : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log (q : ℝ) := Real.sq_sqrt (by positivity)
    set m : ℝ := t * gaussMaxMean q
    have hdom_pt : ∀ z : Fin q → ℝ, Real.exp (t * coordMax z) ≤ ∑ i : Fin q, Real.exp (t * z i) :=
      fun z ↦ by
        rw [coordMax_of_nonempty]
        obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
        rw [hsup]
        exact Finset.single_le_sum (f := fun i : Fin q ↦ Real.exp (t * z i))
          (fun _ _ ↦ (Real.exp_pos _).le) hi₀
    have hint_coord : ∀ i : Fin q,
        Integrable (fun z : Fin q → ℝ ↦ Real.exp (t * z i)) (stdGaussianPi (Fin q)) :=
      fun i ↦ by
        have hmp := measurePreserving_eval_stdGaussianPi (ι := Fin q) i
        have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
        rw [← hmp.map_eq, integrable_map_measure h.aestronglyMeasurable hmp.aemeasurable] at h
        exact h
    have hint_sum : Integrable (fun z : Fin q → ℝ ↦ ∑ i : Fin q, Real.exp (t * z i))
        (stdGaussianPi (Fin q)) :=
      memLp_one_iff_integrable.1
        (memLp_finsetSum (Finset.univ : Finset (Fin q)) fun i _ ↦
          memLp_one_iff_integrable.2 (hint_coord i))
    have hint_exp : Integrable (fun z : Fin q → ℝ ↦ Real.exp (t * coordMax z))
        (stdGaussianPi (Fin q)) := by
      have hcont : Continuous (fun z : Fin q → ℝ ↦ Real.exp (t * coordMax z)) := by fun_prop
      refine hint_sum.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hdom_pt z
    have hjensen : Real.exp m ≤ ∫ z, Real.exp (t * coordMax z) ∂stdGaussianPi (Fin q) := by
      have h1_int := (integrable_coordMax_stdGaussianPi (Fin q)).const_mul t
      have h2_int := h1_int.sub (integrable_const (μ := stdGaussianPi (Fin q)) m)
      have hlin_int := h2_int.add (integrable_const (μ := stdGaussianPi (Fin q)) 1)
      have hpt : ∀ z : Fin q → ℝ,
          (t * coordMax z - m) + 1 ≤ Real.exp (-m) * Real.exp (t * coordMax z) := fun z ↦
        (Real.add_one_le_exp _).trans_eq (by rw [← Real.exp_add]; ring_nf)
      have hint_le := integral_mono hlin_int (hint_exp.const_mul (Real.exp (-m))) hpt
      rw [integral_add' h2_int (integrable_const 1), integral_sub' h1_int (integrable_const m),
        integral_const_mul, integral_const, integral_const, ← gaussMaxMean_def] at hint_le
      simp only [probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
      rw [show t * gaussMaxMean q - m + 1 = 1 by dsimp [m]; ring] at hint_le
      have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos m).le
      rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have hsum_eq : ∫ z : Fin q → ℝ, (∑ i : Fin q, Real.exp (t * z i)) ∂stdGaussianPi (Fin q) =
        (q : ℝ) * Real.exp (t ^ 2 / 2) := by
      rw [integral_finsetSum _ fun i _ ↦ hint_coord i]
      have hterm : ∀ i : Fin q, ∫ z : Fin q → ℝ, Real.exp (t * z i) ∂stdGaussianPi (Fin q) =
          Real.exp (t ^ 2 / 2) := fun i ↦ by
        have hmp := measurePreserving_eval_stdGaussianPi (ι := Fin q) i
        have hint := integral_map (μ := stdGaussianPi (Fin q)) (φ := Function.eval i)
          hmp.aemeasurable (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
        rw [hmp.map_eq] at hint
        have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
        exact hint.symm.trans (by simpa [mgf] using hmgf)
      simp [hterm]
    have hexp_bound : Real.exp m ≤ (q : ℝ) * Real.exp (t ^ 2 / 2) :=
      hjensen.trans ((integral_mono hint_exp hint_sum hdom_pt).trans_eq hsum_eq)
    have hlog_le : m ≤ Real.log ((q : ℝ) * Real.exp (t ^ 2 / 2)) := by
      have h := Real.log_le_log (Real.exp_pos m) hexp_bound
      rwa [Real.log_exp] at h
    have hq_pos : (0 : ℝ) < q := by positivity
    rw [Real.log_mul hq_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ht_sq] at hlog_le
    have hmul_le : t * gaussMaxMean q ≤ t * t := by
      have : m ≤ 2 * Real.log (q : ℝ) := by linarith
      rwa [← sq, ht_sq]
    exact le_of_mul_le_mul_left hmul_le ht_pos

private lemma integral_sq_stdGaussian_coord {q : ℕ} (i₀ : Fin q) :
    ∫ z : Fin q → ℝ, (z i₀) ^ 2 ∂stdGaussianPi (Fin q) = 1 := by
  have hmp := measurePreserving_eval_stdGaussianPi i₀
  have hint := integral_map (μ := stdGaussianPi (Fin q)) (φ := Function.eval i₀) hmp.aemeasurable
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hmp.map_eq] at hint
  have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 1) measurable_id.aemeasurable
    (by simp)
  exact hint.symm.trans (by simpa using hvar.symm)

private lemma gaussMaxMean_ge_sub_sqrt_exp {q : ℕ} (hq : 2 ≤ q) (a : ℝ) :
    a - Real.sqrt ((2 * a ^ 2 + 2) * Real.exp (-(q : ℝ) * gaussianQ a)) ≤ gaussMaxMean q := by
  let i₀ : Fin q := ⟨0, by omega⟩
  let A : Set (Fin q → ℝ) := Set.univ.pi fun _ : Fin q ↦ Set.Iic a
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hIic_eq : (gaussianReal 0 1).real (Set.Iic a) = 1 - gaussianQ a := by
    have hc : (Set.Iic a)ᶜ = Set.Ioi a := Set.compl_Iic
    have hpr := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (s := Set.Iic a) measurableSet_Iic
    rw [hc, ← gaussianQ_eq_measureReal_Ioi] at hpr
    linarith
  have hμA_eq : (stdGaussianPi (Fin q)).real A = (1 - gaussianQ a) ^ q := by
    rw [measureReal_def, stdGaussianPi_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, hIic_eq]
  set p : ℝ := Real.exp (-(q : ℝ) * gaussianQ a)
  have hp_pos : 0 < p := Real.exp_pos _
  have hμA_le_p : (stdGaussianPi (Fin q)).real A ≤ p := by
    rw [hμA_eq]
    have h1Q : 0 ≤ 1 - gaussianQ a := sub_nonneg.2 (gaussianQ_lt_one a).le
    have hexp : 1 - gaussianQ a ≤ Real.exp (-gaussianQ a) := by
      linarith [Real.add_one_le_exp (-gaussianQ a)]
    refine (pow_le_pow_left₀ h1Q hexp q).trans_eq ?_
    dsimp only [p]; rw [← Real.exp_nat_mul]; ring_nf
  have hpt_lb : ∀ z : Fin q → ℝ,
      a - A.indicator (fun z ↦ a + |z i₀|) z ≤ coordMax z := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]; linarith [le_coordMax z i₀, neg_abs_le (z i₀)]
    · rw [Set.indicator_of_notMem hz, sub_zero]
      simp only [A, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left, not_forall,
        not_le] at hz
      obtain ⟨i, hi⟩ := hz; exact hi.le.trans (le_coordMax z i)
  set B : ℝ := 2 * a ^ 2 + 2
  have hB_pos : 0 < B := by positivity
  set r : ℝ := Real.sqrt (p / B)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hp_pos hB_pos)
  have hint_abs1 : Integrable (fun z : Fin q → ℝ ↦ |z i₀|) (stdGaussianPi (Fin q)) :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).comp_measurePreserving
      (measurePreserving_eval_stdGaussianPi i₀)).abs).integrable le_rfl
  have hint_ind : Integrable (A.indicator fun z : Fin q → ℝ ↦ a + |z i₀|)
      (stdGaussianPi (Fin q)) :=
    ((integrable_const (μ := stdGaussianPi (Fin q)) a).add hint_abs1).indicator hA_meas
  have hint_sq : Integrable (fun z : Fin q → ℝ ↦ (z i₀) ^ 2) (stdGaussianPi (Fin q)) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval_stdGaussianPi i₀)).integrable_sq
  have hint_q1 := (integrable_const (μ := stdGaussianPi (Fin q)) (2 * a ^ 2)).add
    (hint_sq.const_mul 2)
  have hint_q2 := ((integrable_const (μ := stdGaussianPi (Fin q)) (1 : ℝ)).indicator
    hA_meas).const_mul (1 / (2 * r))
  have hint_rhs := (hint_q1.const_mul (r / 2)).add hint_q2
  have hamgm : ∀ z : Fin q → ℝ,
      A.indicator (fun z ↦ a + |z i₀|) z ≤
        (r / 2) * (2 * a ^ 2 + 2 * (z i₀) ^ 2) + (1 / (2 * r)) * A.indicator 1 z := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.one_apply]
      have hquad : (a + |z i₀|) ^ 2 ≤ 2 * a ^ 2 + 2 * (z i₀) ^ 2 := by
        linarith [sq_nonneg (a - |z i₀|), sq_abs (z i₀)]
      have h1 : 2 * r * (a + |z i₀|) ≤ r ^ 2 * (2 * a ^ 2 + 2 * (z i₀) ^ 2) + 1 := by
        nlinarith [sq_nonneg (r * (a + |z i₀|) - 1), sq_nonneg r, hquad]
      have hdiv := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * r))
      field_simp [hr_pos.ne'] at hdiv ⊢; linarith
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; positivity
  have herr_int : ∫ z, A.indicator (fun z ↦ a + |z i₀|) z ∂stdGaussianPi (Fin q) ≤
      Real.sqrt (B * p) := by
    have h1 := integral_mono hint_ind hint_rhs hamgm
    rw [integral_add' (hint_q1.const_mul (r / 2)) hint_q2, integral_const_mul,
      integral_add' (integrable_const (2 * a ^ 2)) (hint_sq.const_mul 2),
      integral_const, integral_const_mul, integral_sq_stdGaussian_coord i₀,
      integral_const_mul, show A.indicator (fun _ : Fin q → ℝ ↦ (1 : ℝ)) = A.indicator 1 from rfl,
      integral_indicator_one hA_meas] at h1
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_one] at h1
    have h2 : (r / 2) * B + (1 / (2 * r)) * (stdGaussianPi (Fin q)).real A ≤
        (r / 2) * B + (1 / (2 * r)) * p := by gcongr
    have h3 : (r / 2) * B + (1 / (2 * r)) * p = Real.sqrt (B * p) := by
      dsimp only [r]
      rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul hB_pos.le]
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB_pos).ne'
      have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp_pos).ne'
      field_simp [hsB, hsp]
      rw [Real.sq_sqrt hB_pos.le, Real.sq_sqrt hp_pos.le]; ring
    exact (h1.trans h2).trans_eq h3
  have h := integral_mono ((integrable_const (μ := stdGaussianPi (Fin q)) a).sub hint_ind)
    (integrable_coordMax_stdGaussianPi (Fin q)) hpt_lb
  rw [integral_sub' (integrable_const a) hint_ind, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul, ← gaussMaxMean_def] at h
  linarith

private lemma sq_div_four_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : x / 2 ≤ Real.exp (x / 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x / 2))
  have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).2 h1
  have hexp : (Real.exp (x / 2)) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
  linarith

private lemma sqrt_err_le_two_div_sqrt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop,
      Real.sqrt ((2 * ((1 - ε) * Real.sqrt (2 * Real.log q)) ^ 2 + 2) *
        Real.exp (-(q : ℝ) * gaussianQ ((1 - ε) * Real.sqrt (2 * Real.log q)))) ≤
          2 / Real.sqrt q := by
  set η₀ : ℝ := 1 - (1 - ε) ^ 2
  have h1ε_pos : 0 < 1 - ε := sub_pos.2 hε1
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; nlinarith [sq_nonneg ε]
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (η₀ / 8)
  have hc₀_pos : 0 < c₀ := by positivity
  set K : ℝ := c₀ * (η₀ / 4) ^ 2
  have hK_pos : 0 < K := by positivity
  have hlog_top : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hlog_top.eventually (eventually_ge_atTop (1 : ℝ)),
    hlog_top.eventually (eventually_ge_atTop (1 / (2 * (1 - ε) ^ 2))),
    hlog_top.eventually (eventually_ge_atTop (2 / K))] with q hq2 hlog1 hlog_a hlog_K
  have hq_pos : (0 : ℝ) < q := by positivity
  set L : ℝ := Real.log (q : ℝ)
  have hL_pos : 0 < L := zero_lt_one.trans_le hlog1
  set a : ℝ := (1 - ε) * Real.sqrt (2 * L)
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 2 * (1 - ε) ^ 2 * L := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have ha_ge_one : 1 ≤ a := by
    have h1 : 1 ≤ a ^ 2 := by
      rw [ha_sq]
      have hmul := mul_le_mul_of_nonneg_left hlog_a (by positivity : 0 ≤ 2 * (1 - ε) ^ 2)
      field_simp [h1ε_pos.ne'] at hmul ⊢; linarith
    nlinarith [ha_pos]
  have ha_le_two_L : a ≤ 2 * L := by
    have hsq : (Real.sqrt (2 * L)) ^ 2 ≤ (2 * L) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [hlog1]
    have hsqrt : Real.sqrt (2 * L) ≤ 2 * L :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq
    calc
      a ≤ 1 * Real.sqrt (2 * L) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ 2 * L := by simpa using hsqrt
  have hmills : 1 / (4 * L) ≤ millsRatio a := by
    have h1 : 1 / (2 * a) ≤ a / (a ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [ha_ge_one]
    have h2 : 1 / (4 * L) ≤ 1 / (2 * a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (h2.trans h1).trans (div_add_one_lt_millsRatio a).le
  have hpdf : gaussianPDFReal 0 1 a =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 - ε) ^ 2 * L) := by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    congr 2; rw [ha_sq]; ring
  have hq_exp : (q : ℝ) * Real.exp (-(1 - ε) ^ 2 * L) =
      Real.exp ((η₀ / 2) * L) * Real.exp ((η₀ / 2) * L) := by
    have hexpL : Real.exp L = (q : ℝ) := Real.exp_log hq_pos
    rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [η₀]; ring
  have hexp1 : (η₀ / 2) * L ≤ Real.exp ((η₀ / 2) * L) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hexp2 : (η₀ / 4) ^ 2 * L ^ 2 ≤ Real.exp ((η₀ / 2) * L) := by
    simpa [show ((η₀ / 2) * L) ^ 2 / 4 = (η₀ / 4) ^ 2 * L ^ 2 by ring] using
      sq_div_four_le_exp (x := (η₀ / 2) * L) (by positivity)
  have hqQ_ge : 2 * L ≤ (q : ℝ) * gaussianQ a := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, hpdf]
    have hprod : ((η₀ / 2) * L) * ((η₀ / 4) ^ 2 * L ^ 2) ≤
        (q : ℝ) * Real.exp (-(1 - ε) ^ 2 * L) := by
      rw [hq_exp]; exact mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
    have hmul1 := mul_le_mul hmills hprod (by positivity) (le_trans (by positivity) hmills)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1
      (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)
    have hident : (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 / (4 * L) * (((η₀ / 2) * L) * ((η₀ / 4) ^ 2 * L ^ 2))) = K * L ^ 2 := by
      dsimp [K, c₀]; field_simp [hL_pos.ne']; ring
    rw [hident] at hmul2
    have hKL : 2 * L ≤ K * L ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_K hK_pos.le
      field_simp [hK_pos.ne'] at h; nlinarith [hL_pos]
    exact hKL.trans (hmul2.trans_eq (by ring))
  have hp_le : Real.exp (-(q : ℝ) * gaussianQ a) ≤ 1 / (q : ℝ) ^ 2 := by
    have h1 : Real.exp (-(q : ℝ) * gaussianQ a) ≤ Real.exp (-2 * L) :=
      Real.exp_le_exp.2 (by linarith)
    refine h1.trans_eq ?_
    rw [eq_div_iff (pow_ne_zero 2 hq_pos.ne')]
    have hexpL : Real.exp L = (q : ℝ) := Real.exp_log hq_pos
    rw [← hexpL, sq, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2; ring
  have hB_le : 2 * a ^ 2 + 2 ≤ 4 * (q : ℝ) := by
    have hL_le : L + 1 ≤ q := by
      have h := Real.add_one_le_exp L
      rwa [Real.exp_log hq_pos] at h
    have h1ε_sq : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
    rw [ha_sq]; nlinarith [hL_pos]
  have hBp : (2 * a ^ 2 + 2) * Real.exp (-(q : ℝ) * gaussianQ a) ≤ 4 / (q : ℝ) := by
    calc
      (2 * a ^ 2 + 2) * Real.exp (-(q : ℝ) * gaussianQ a) ≤
          (4 * (q : ℝ)) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul hB_le hp_le (Real.exp_pos _).le (by positivity)
      _ = 4 / (q : ℝ) := by field_simp [hq_pos.ne']
  calc
    Real.sqrt ((2 * a ^ 2 + 2) * Real.exp (-(q : ℝ) * gaussianQ a)) ≤
        Real.sqrt (4 / (q : ℝ)) := Real.sqrt_le_sqrt hBp
    _ = 2 / Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = (2 : ℝ) by norm_num]

/-- **Extreme-value asymptotic for the Gaussian coordinate maximum**:
$\mathbb{E}[\max_{l \in \mathrm{Fin}\,q} Z_l] / \sqrt{\log q} \to \sqrt{2}$ as $q \to \infty$. -/
theorem tendsto_gaussMaxMean_div_sqrt_log :
    Tendsto (fun q : ℕ ↦ gaussMaxMean q / Real.sqrt (Real.log q)) atTop (𝓝 (Real.sqrt 2)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (1 / 2) (δ / (3 * Real.sqrt 2))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_bound : ε * Real.sqrt 2 ≤ δ / 3 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (3 * Real.sqrt 2)))
      (Real.sqrt_nonneg 2)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    exact hmul.trans_eq (by field_simp [hs2])
  have hlog_top : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq_large : ∀ᶠ q : ℕ in atTop, (6 / δ) ^ 2 ≤ (q : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((6 / δ) ^ 2))
  have hev := (sqrt_err_le_two_div_sqrt hε0 hε1).and
    ((eventually_ge_atTop 2).and ((hlog_top.eventually (eventually_ge_atTop (1 : ℝ))).and hq_large))
  rw [eventually_atTop] at hev
  obtain ⟨Q₀, hQ₀⟩ := hev
  refine ⟨Q₀, fun q hq ↦ ?_⟩
  obtain ⟨herr_q, hq2, hlog1, hq_sq⟩ := hQ₀ q hq
  have hsqrt_log_ge_one : 1 ≤ Real.sqrt (Real.log (q : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (q : ℝ)) := zero_lt_one.trans_le hsqrt_log_ge_one
  have hub : gaussMaxMean q / Real.sqrt (Real.log (q : ℝ)) ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hsqrt_log_pos, ← Real.sqrt_mul zero_le_two]
    exact gaussMaxMean_le_sqrt_two_mul_log (by omega)
  have hlb_raw : (1 - ε) * Real.sqrt 2 * Real.sqrt (Real.log (q : ℝ)) - 2 / Real.sqrt (q : ℝ) ≤
      gaussMaxMean q := by
    have hbase := gaussMaxMean_ge_sub_sqrt_exp hq2 ((1 - ε) * Real.sqrt (2 * Real.log (q : ℝ)))
    have ha_eq : (1 - ε) * Real.sqrt (2 * Real.log (q : ℝ)) =
        (1 - ε) * Real.sqrt 2 * Real.sqrt (Real.log (q : ℝ)) := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc]
    linarith
  have hsqrt_q_ge : 6 / δ ≤ Real.sqrt (q : ℝ) := by
    have h := Real.sqrt_le_sqrt hq_sq
    rwa [Real.sqrt_sq (by positivity)] at h
  have herr_le : (2 / Real.sqrt (q : ℝ)) / Real.sqrt (Real.log (q : ℝ)) ≤ δ / 3 := by
    have h1 : (2 / Real.sqrt (q : ℝ)) / Real.sqrt (Real.log (q : ℝ)) ≤ 2 / Real.sqrt (q : ℝ) :=
      div_le_self (by positivity) hsqrt_log_ge_one
    have h2 : 2 / Real.sqrt (q : ℝ) ≤ 2 / (6 / δ) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrt_q_ge
    exact h1.trans (h2.trans_eq (by field_simp [hδ.ne']; ring))
  have hlb_div : (1 - ε) * Real.sqrt 2 - δ / 3 ≤
      gaussMaxMean q / Real.sqrt (Real.log (q : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hlb_raw hsqrt_log_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hsqrt_log_pos.ne'] at hdiv
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Extreme-value asymptotic for the Gaussian tropical seminorm**:
$E(q) / \sqrt{\log q} \to 2\sqrt{2}$ as $q \to \infty$. -/
theorem tendsto_gaussTropMean_div_sqrt_log :
    Tendsto (fun q : ℕ ↦ gaussTropMean q / Real.sqrt (Real.log q)) atTop
      (𝓝 (2 * Real.sqrt 2)) :=
  (tendsto_gaussMaxMean_div_sqrt_log.const_mul 2).congr fun q ↦ by
    rw [gaussTropMean_eq_two_mul_gaussMaxMean, mul_div_assoc]

end GaussianMaximumAsymptotics

/-! ### 5. Explicit Chebyshev safety-radius threshold and uniform $1 / 8$ limit -/

section SafetyThreshold

/-- Explicit Chebyshev stochastic-safety threshold
$\frac{\sqrt{\log q}}{2\sqrt{2}\,(E(q) + \sqrt{V(q) / (n\eta)})}$. -/
noncomputable def gaussSafetyThreshold (η : ℝ) (n q : ℕ) : ℝ :=
  Real.sqrt (Real.log q) /
    (2 * Real.sqrt 2 * (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η))))

/-- Defining quotient formula for `gaussSafetyThreshold`. -/
lemma gaussSafetyThreshold_def (η : ℝ) (n q : ℕ) :
    gaussSafetyThreshold η n q =
      Real.sqrt (Real.log q) /
        (2 * Real.sqrt 2 *
          (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η)))) := by rfl

/-- Strict positivity of `gaussSafetyThreshold η n q` for all `0 < η`, `1 ≤ n`, and `2 ≤ q`. -/
theorem gaussSafetyThreshold_pos {η : ℝ} (hη : 0 < η) {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    0 < gaussSafetyThreshold η n q := by
  rw [gaussSafetyThreshold_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hrad : 0 < gaussTropVar q / ((n : ℝ) * η) :=
    div_pos (gaussTropVar_pos hq) (mul_pos (Nat.cast_pos.2 hn) hη)
  have hsqrt_rad : 0 < Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) := Real.sqrt_pos.2 hrad
  have hden : 0 < gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) :=
    add_pos (gaussTropMean_pos hq) hsqrt_rad
  positivity

/-- Algebraic bridge from the stochastic-safety condition
$\sigma < s \frac{\sqrt{2}\,w}{n\sqrt{\log q}}$ (with
$s \le \mathrm{gaussSafetyThreshold}(\eta, n, q)$) to the strict Chebyshev hypothesis
$\sigma(n E(q) + \sqrt{n V(q) / \eta}) < w / 2$. -/
theorem mul_lt_half_of_le_gaussSafetyThreshold {η s σ w : ℝ} {n q : ℕ}
    (hη : 0 < η) (hn : 1 ≤ n) (hq : 2 ≤ q) (hw : 0 ≤ w)
    (hs : s ≤ gaussSafetyThreshold η n q)
    (hσ_lt : σ < s * (Real.sqrt 2 * w / ((n : ℝ) * Real.sqrt (Real.log q)))) :
    σ * ((n : ℝ) * gaussTropMean q + Real.sqrt ((n : ℝ) * gaussTropVar q / η)) < w / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (q : ℝ)) := Real.sqrt_pos.2 (Real.log_pos hq1)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hD_pos : 0 < gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) :=
    add_pos_of_pos_of_nonneg (gaussTropMean_pos hq) (Real.sqrt_nonneg _)
  have hrad_eq : (n : ℝ) * Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) =
      Real.sqrt ((n : ℝ) * gaussTropVar q / η) := by
    calc
      (n : ℝ) * Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) =
          Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) := by
        rw [Real.sqrt_sq hn_pos.le]
      _ = Real.sqrt ((n : ℝ) * gaussTropVar q / η) := by
        rw [← Real.sqrt_mul (sq_nonneg (n : ℝ))]
        congr 1; field_simp [hn_pos.ne', hη.ne']
  have hsum_eq : (n : ℝ) * (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η))) =
      (n : ℝ) * gaussTropMean q + Real.sqrt ((n : ℝ) * gaussTropVar q / η) := by
    rw [mul_add, hrad_eq]
  have hσ_lt2 : σ < gaussSafetyThreshold η n q *
      (Real.sqrt 2 * w / ((n : ℝ) * Real.sqrt (Real.log (q : ℝ)))) :=
    hσ_lt.trans_le (mul_le_mul_of_nonneg_right hs (by positivity))
  have hrhs_eq : gaussSafetyThreshold η n q *
      (Real.sqrt 2 * w / ((n : ℝ) * Real.sqrt (Real.log (q : ℝ)))) =
      (w / 2) / ((n : ℝ) * gaussTropMean q + Real.sqrt ((n : ℝ) * gaussTropVar q / η)) := by
    rw [gaussSafetyThreshold_def, ← hsum_eq]
    field_simp [hs2_pos.ne', hD_pos.ne', hn_pos.ne', hsqrt_log_pos.ne']
  rw [hrhs_eq] at hσ_lt2
  have hden2_pos : 0 < (n : ℝ) * gaussTropMean q + Real.sqrt ((n : ℝ) * gaussTropVar q / η) := by
    rw [← hsum_eq]; exact mul_pos hn_pos hD_pos
  exact (lt_div_iff₀ hden2_pos).1 hσ_lt2

/-- Direct stochastic-safety tail bound combining `mul_lt_half_of_le_gaussSafetyThreshold` with
Chebyshev's inequality on `sampleGaussianPi κ ι σ`. -/
theorem measureReal_sum_tropNorm_lt_half_ge_of_le_gaussSafetyThreshold (κ ι : Type*)
    [Fintype κ] [Fintype ι] {η s σ w : ℝ}
    (hη : 0 < η) (hκ : 1 ≤ Fintype.card κ) (hι : 2 ≤ Fintype.card ι)
    (hσ : 0 ≤ σ) (hw : 0 ≤ w)
    (hs : s ≤ gaussSafetyThreshold η (Fintype.card κ) (Fintype.card ι))
    (hσ_lt : σ < s *
      (Real.sqrt 2 * w / ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) < w / 2} :=
  measureReal_sum_tropNorm_lt_ge κ ι hη hσ
    (mul_lt_half_of_le_gaussSafetyThreshold hη hκ hι hw hs hσ_lt)

/-- Closed-event (`≤ w / 2`) stochastic-safety tail bound on `sampleGaussianPi κ ι σ`. -/
theorem measureReal_sum_tropNorm_le_half_ge_of_le_gaussSafetyThreshold (κ ι : Type*)
    [Fintype κ] [Fintype ι] {η s σ w : ℝ}
    (hη : 0 < η) (hκ : 1 ≤ Fintype.card κ) (hι : 2 ≤ Fintype.card ι)
    (hσ : 0 ≤ σ) (hw : 0 ≤ w)
    (hs : s ≤ gaussSafetyThreshold η (Fintype.card κ) (Fintype.card ι))
    (hσ_lt : σ < s *
      (Real.sqrt 2 * w / ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real {ε : κ → ι → ℝ | ∑ j : κ, tropNorm (ε j) ≤ w / 2} :=
  measureReal_sum_tropNorm_le_ge κ ι hη hσ
    (mul_lt_half_of_le_gaussSafetyThreshold hη hκ hι hw hs hσ_lt).le

/-- For any fixed confidence parameter `0 < η` and sample size `1 ≤ n`,
`gaussSafetyThreshold η n q → 1 / 8` as `q → ∞`. -/
theorem tendsto_gaussSafetyThreshold_atTop {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun q : ℕ ↦ gaussSafetyThreshold η n q) atTop (𝓝 (1 / 8)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog_top : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun q : ℕ ↦ Real.sqrt (Real.log (q : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_top
  have hvar_zero : Tendsto
      (fun q : ℕ ↦ Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) / Real.sqrt (Real.log (q : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := Real.sqrt (4 / ((n : ℝ) * η)))).div_atTop hsqrt_top)
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (1 : ℝ))] with q hlog1
    have hsqrt_pos : 0 < Real.sqrt (Real.log (q : ℝ)) :=
      Real.sqrt_pos.2 (zero_lt_one.trans_le hlog1)
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le)]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hsqrt_pos.le
    exact div_le_div_of_nonneg_right (gaussTropVar_le_four q) (by positivity)
  have hden : Tendsto
      (fun q : ℕ ↦ 2 * Real.sqrt 2 *
        (gaussTropMean q / Real.sqrt (Real.log (q : ℝ)) +
          Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) / Real.sqrt (Real.log (q : ℝ))))
      atTop (𝓝 8) := by
    have h8 : 2 * Real.sqrt 2 * (2 * Real.sqrt 2 + 0) = (8 : ℝ) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      linear_combination 4 * hs
    rw [← h8]
    exact (tendsto_gaussTropMean_div_sqrt_log.add hvar_zero).const_mul (2 * Real.sqrt 2)
  have hinv : Tendsto
      (fun q : ℕ ↦ 1 / (2 * Real.sqrt 2 *
        (gaussTropMean q / Real.sqrt (Real.log (q : ℝ)) +
          Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) / Real.sqrt (Real.log (q : ℝ)))))
      atTop (𝓝 (1 / 8)) :=
    tendsto_const_nhds.div hden (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hsqrt_ne : Real.sqrt (Real.log (q : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (Real.log_pos hq1)).ne'
  rw [gaussSafetyThreshold_def, ← add_div, ← mul_div_assoc]
  field_simp [hsqrt_ne]

/-- **Uniform $1 / 8 - \delta$ asymptotic lower bound on `gaussSafetyThreshold`**: for every
confidence parameter `0 < η` and margin `0 < δ`, there exists `Q₀ ≥ 2` such that for all `q ≥ Q₀`
and **all** sample sizes `n ≥ 1`, `1 / 8 - δ < gaussSafetyThreshold η n q`. -/
theorem exists_one_div_eight_sub_lt_gaussSafetyThreshold {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ ⦃q : ℕ⦄, Q₀ ≤ q → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      1 / 8 - δ < gaussSafetyThreshold η n q := by
  have hlim1 := tendsto_gaussSafetyThreshold_atTop hη (n := 1) le_rfl
  have hev : ∀ᶠ q : ℕ in atTop, 1 / 8 - δ < gaussSafetyThreshold η 1 q :=
    hlim1.eventually (eventually_gt_nhds (by linarith))
  have hev2 := (eventually_ge_atTop 2).and hev
  rw [eventually_atTop] at hev2
  obtain ⟨Q₀, hQ₀⟩ := hev2
  refine ⟨Q₀, (hQ₀ Q₀ le_rfl).1, fun q hq n hn ↦ (hQ₀ q hq).2.trans_le ?_⟩
  have hq2 : 2 ≤ q := (hQ₀ q hq).1
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (q : ℝ)) := Real.sqrt_nonneg _
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmean_pos : 0 < gaussTropMean q := gaussTropMean_pos hq2
  have hrad_le : Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) ≤
      Real.sqrt (gaussTropVar q / ((1 : ℝ) * η)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (gaussTropVar_nonneg q) (by positivity)
      (by nlinarith))
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η))) := by
    have : 0 < gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η)) :=
      add_pos_of_pos_of_nonneg hmean_pos (Real.sqrt_nonneg _)
    positivity
  rw [gaussSafetyThreshold_def, gaussSafetyThreshold_def]
  exact div_le_div_of_nonneg_left hsqrt_nonneg hden_pos
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end SafetyThreshold

end Papers.arxiv_2505_09584
