module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.KhmaladzeTransform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2508_01973.ScoreSelection

import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Khmaladze-2 Unitary Operators, Mean-Centering Reflection, and Score-Frame Alignment

Density-ratio multiplication isometry, mean-centering Householder reflection $K$, counterexample
to the reversed inner-product subscript in `\eqref{eqn:Kop}`, iterated score-alignment unitary
operator $\boldsymbol{U}_p$, and the $L^2$ score-residual bridge (Section 4.1 and Appendix of
Xiangyu Zhang and Sara Algeri, *A New Class of Asymptotically Distribution-Free Smooth Tests*,
`arXiv:2508.01973`).

## Main declarations

- `Papers.arxiv_2508_01973.densityRatioRoot`,
  `Papers.arxiv_2508_01973.rnSqrtIso_ae_eq_densityRatioRoot_mul`,
  `Papers.arxiv_2508_01973.integral_densityRatioRoot_mul`,
  `Papers.arxiv_2508_01973.integral_densityRatioRoot_mul_self`: square-root density ratio
  $l_{f, g}(x) = \sqrt{f(x)/g(x)}$, almost-everywhere bridge to `MeasureTheory.rnSqrtIso`, and
  $L^2$ inner-product preservation.
- `Papers.arxiv_2508_01973.khmaladze_center_operator_properties`,
  `Papers.arxiv_2508_01973.kopPrintedRaw`,
  `Papers.arxiv_2508_01973.kopPrintedRaw_counterexample_gaussian`: unitarity, self-adjointness,
  involutivity, vector swap, fixed-point, reflection, and zero-mean covariance properties of $K$,
  paired with a Gaussian counterexample to the printed subscript in `\eqref{eqn:Kop}`.
- `Papers.arxiv_2508_01973.k2MappedScore`, `Papers.arxiv_2508_01973.k2AlignedScore`,
  `Papers.arxiv_2508_01973.k2ScoreAlignOp`,
  `Papers.arxiv_2508_01973.k2ScoreAlignOp_properties`,
  `Papers.arxiv_2508_01973.toLp_scoreResidualFun_eq_orthResidual`: mapped and aligned score
  vectors, iterated Householder score-alignment operator $\boldsymbol{U}_p$, score-residual
  intertwining, and `Lp` bridge to `scoreResidualFun`.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:4.1}`, `\eqref{eqn:isometry}`: `densityRatioRoot`, `densityRatioRoot_def`,
  `densityRatioRoot_self_of_pos`, `rnSqrtIso_ae_eq_densityRatioRoot_mul`,
  `memLp_densityRatioRoot_mul`, `integral_densityRatioRoot_mul`,
  `integral_densityRatioRoot_mul_self`, `integral_densityRatioRoot_mul_self_eq_zero`.
- `\eqref{eqn:zeromean}`, `\eqref{eqn:Kop}`,
  `\eqref{eqn:c1c2}`: `khmaladze_center_operator_properties`, `kopPrintedRaw`,
  `kopPrintedRaw_def`, `memLp_densityRatioRoot_gaussian_shift`,
  `kopPrintedRaw_counterexample_gaussian`.
- `\eqref{eqn:au_bh}`, `\eqref{eqn:U_meanvar}`, `\eqref{eqn:tildec}`, `\eqref{eqn:Ud}`,
  `\label{App:orthor}`: `k2MappedScore`, `k2MappedScore_def`,
  `k2AlignedScore`, `k2AlignedScore_def`, `k2AlignedScore_zero`, `norm_k2AlignedScore`,
  `inner_k2AlignedScore_constOneL2`, `k2AlignedScore_mem_zeroMeanL2`,
  `inner_k2AlignedScore_score_of_lt`, `k2ScoreAlignOp`, `k2ScoreAlignOp_def`,
  `k2ScoreAlignOp_zero`, `k2ScoreAlignOp_khmaladzeMeanZeroIso`, `k2ScoreAlignOp_properties`,
  `inner_score_k2ScoreAlignOp_center_rnSqrt`, `k2ScoreAlignOp_center_rnSqrt_mean_and_inner`,
  `k2ScoreAlignOp_center_rnSqrt_orthResidual`, `toLp_scoreResidualFun_eq_orthResidual`,
  `orthResidual_ae_eq_scoreResidualFun`.

## Formalization Notes

1. **Inner-product subscript in `\eqref{eqn:Kop}` (`main.tex`, lines 540–541)**: Equation
   `\eqref{eqn:Kop}` writes $\langle l_{\boldsymbol{\beta}, \boldsymbol{\gamma}} - \mathbf{1},
   \cdot \rangle_{G_{\boldsymbol{\beta}}}$ instead of
   $\langle l_{\boldsymbol{\gamma}, \boldsymbol{\beta}} - \mathbf{1},
   \cdot \rangle_{G_{\boldsymbol{\beta}}}$ (used in Appendix `\label{App:unitary}`, lines 837 and
   855–866). On $F = \mathcal{N}(1, 1)$ and $G = \mathcal{N}(0, 1)$,
   `kopPrintedRaw_counterexample_gaussian` shows $1 - \int l_{f, g}\,\mathrm{d}G > 0$ while
   refuting both $K\mathbf{1} = l_{f, g}$ ($G$-a.e.) and $\int (K\mathbf{1})^2\,\mathrm{d}G = 1$;
   `khmaladze_center_operator_properties` proves the intended reflection formula.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Section 4.1: Density-Ratio Multiplication Isometry -/

section DensityRatioIsometry

/-- Pointwise square-root density ratio $l_{f, g}(x) = \sqrt{f(x) / g(x)}$. -/
noncomputable def densityRatioRoot {𝒳 : Type*} (f g : 𝒳 → ℝ) (x : 𝒳) : ℝ := Real.sqrt (f x / g x)

lemma densityRatioRoot_def {𝒳 : Type*} (f g : 𝒳 → ℝ) (x : 𝒳) :
    densityRatioRoot f g x = Real.sqrt (f x / g x) := rfl

@[simp, grind =] theorem densityRatioRoot_self_of_pos {𝒳 : Type*} {f : 𝒳 → ℝ} {x : 𝒳}
    (hx : 0 < f x) : densityRatioRoot f f x = 1 := by
  rw [densityRatioRoot_def, div_self hx.ne', Real.sqrt_one]

section MeasureBridge
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} [SigmaFinite ν] {f g : 𝒳 → ℝ}

/-- Under $\sigma$-finite measure $\nu$ and measurable $\nu$-almost-everywhere positive densities
$f, g$, `MeasureTheory.rnSqrtIso` acts $G$-almost everywhere as multiplication by
`densityRatioRoot f g`. -/
theorem rnSqrtIso_ae_eq_densityRatioRoot_mul (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x)
    (φ : Lp ℝ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (rnSqrtIso (withDensity_ofReal_absolutelyContinuous hg hg_pos)
        (withDensity_ofReal_absolutelyContinuous hf hf_pos) φ : 𝒳 → ℝ)
      =ᵐ[ν.withDensity (fun x ↦ ENNReal.ofReal (g x))] fun x ↦ densityRatioRoot f g x * φ x :=
  coeFn_rnSqrtIso_withDensity_ofReal hf hg hf_pos hg_pos φ

/-- Multiplication by `densityRatioRoot f g` maps `MemLp · 2 F` into `MemLp · 2 G` for dominated
measures $F = f\,\nu$ and $G = g\,\nu$ with measurable $\nu$-a.e. positive densities. -/
theorem memLp_densityRatioRoot_mul (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x) {φ : 𝒳 → ℝ}
    (hφ : MemLp φ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    MemLp (fun x ↦ densityRatioRoot f g x * φ x) 2
      (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  let F := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let G := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hFG : F ≪ G := withDensity_ofReal_absolutelyContinuous hg hg_pos
  have hGF : G ≪ F := withDensity_ofReal_absolutelyContinuous hf hf_pos
  have hae : (rnSqrtIso hFG hGF (hφ.toLp φ) : 𝒳 → ℝ) =ᵐ[G]
      fun x ↦ densityRatioRoot f g x * φ x := by
    filter_upwards [rnSqrtIso_ae_eq_densityRatioRoot_mul hf hg hf_pos hg_pos (hφ.toLp φ),
      hGF.ae_eq hφ.coeFn_toLp] with x hx hφx
    rw [hx, hφx]
  exact (Lp.memLp (rnSqrtIso hFG hGF (hφ.toLp φ))).ae_eq hae

/-- Pointwise $L^2$ inner-product preservation under multiplication by `densityRatioRoot f g`
between $F = f\,\nu$ and $G = g\,\nu$. -/
theorem integral_densityRatioRoot_mul (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x) {φ₁ φ₂ : 𝒳 → ℝ}
    (hφ₁ : MemLp φ₁ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hφ₂ : MemLp φ₂ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    ∫ x, (densityRatioRoot f g x * φ₁ x) * (densityRatioRoot f g x * φ₂ x)
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫ x, φ₁ x * φ₂ x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  let F := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let G := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hFG : F ≪ G := withDensity_ofReal_absolutelyContinuous hg hg_pos
  have hGF : G ≪ F := withDensity_ofReal_absolutelyContinuous hf hf_pos
  have h_iso := inner_rnSqrtIso hFG hGF (hφ₁.toLp φ₁) (hφ₂.toLp φ₂)
  rw [L2.inner_def, L2.inner_def] at h_iso
  have hae_G : (fun x ↦ ⟪(rnSqrtIso hFG hGF (hφ₁.toLp φ₁) : Lp ℝ 2 G) x,
        (rnSqrtIso hFG hGF (hφ₂.toLp φ₂) : Lp ℝ 2 G) x⟫_ℝ) =ᵐ[G]
      fun x ↦ (densityRatioRoot f g x * φ₁ x) * (densityRatioRoot f g x * φ₂ x) := by
    filter_upwards [rnSqrtIso_ae_eq_densityRatioRoot_mul hf hg hf_pos hg_pos (hφ₁.toLp φ₁),
      rnSqrtIso_ae_eq_densityRatioRoot_mul hf hg hf_pos hg_pos (hφ₂.toLp φ₂),
      hGF.ae_eq hφ₁.coeFn_toLp, hGF.ae_eq hφ₂.coeFn_toLp] with x hx₁ hx₂ h₁ h₂
    simp [hx₁, hx₂, h₁, h₂, mul_comm]
  have hae_F : (fun x ↦ ⟪(hφ₁.toLp φ₁ : Lp ℝ 2 F) x, (hφ₂.toLp φ₂ : Lp ℝ 2 F) x⟫_ℝ) =ᵐ[F]
      fun x ↦ φ₁ x * φ₂ x := by
    filter_upwards [hφ₁.coeFn_toLp, hφ₂.coeFn_toLp] with x h₁ h₂
    simp [h₁, h₂, mul_comm]
  rw [← integral_congr_ae hae_G, h_iso, integral_congr_ae hae_F]

/-- Pairing `densityRatioRoot f g * φ` against `densityRatioRoot f g` under $G = g\,\nu$ recovers
the $F$-expectation $\int \varphi\,\mathrm{d}F$ when $F = f\,\nu$ is a finite measure. -/
theorem integral_densityRatioRoot_mul_self (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x)
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))] {φ : 𝒳 → ℝ}
    (hφ : MemLp φ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    ∫ x, (densityRatioRoot f g x * φ x) * densityRatioRoot f g x
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫ x, φ x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  simpa only [mul_one] using
    integral_densityRatioRoot_mul hf hg hf_pos hg_pos hφ (memLp_const (1 : ℝ))

/-- When $\int \varphi\,\mathrm{d}F = 0$, `densityRatioRoot f g * φ` is orthogonal in $L^2(G)$ to
`densityRatioRoot f g`. -/
theorem integral_densityRatioRoot_mul_self_eq_zero (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x)
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))] {φ : 𝒳 → ℝ}
    (hφ : MemLp φ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hφ_zero : ∫ x, φ x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) = 0) :
    ∫ x, (densityRatioRoot f g x * φ x) * densityRatioRoot f g x
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) = 0 := by
  rw [integral_densityRatioRoot_mul_self hf hg hf_pos hg_pos hφ, hφ_zero]

end MeasureBridge
end DensityRatioIsometry

/-! ### Section 4.1 & Appendix: Mean-Centering Reflection $K$ and Subscript Counterexample -/

section CenterOperatorAndErratum

section CenterOperator
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳}
  [IsProbabilityMeasure F] [IsProbabilityMeasure G]

/-- Structural properties of the mean-centering Khmaladze reflection operator
$K = \mathrm{khmaladzeCenterOp}\,h_{FG}\,h_{GF}$ on $L^2(G)$: unitarity (surjectivity and
inner-product preservation), self-adjointness, involutivity, interchange of $l_{F, G}$ and
$\mathbf{1}_G$, point-wise fixation of $\{\zeta \in L^2(G) : \zeta \perp l_{F, G},\,\mathbf{1}_G\}$,
explicit Householder reflection formula when $l_{F, G} \ne \mathbf{1}_G$, and mean-zero covariance
preservation after `MeasureTheory.rnSqrtIso`. -/
theorem khmaladze_center_operator_properties (hFG : F ≪ G) (hGF : G ≪ F) :
    let K := khmaladzeCenterOp hFG hGF
    let l := likelihoodRootLp hFG hGF
    (Function.Surjective K ∧ ∀ φ₁ φ₂ : Lp ℝ 2 G, ⟪K φ₁, K φ₂⟫_ℝ = ⟪φ₁, φ₂⟫_ℝ) ∧
      (∀ φ₁ φ₂ : Lp ℝ 2 G, ⟪K φ₁, φ₂⟫_ℝ = ⟪φ₁, K φ₂⟫_ℝ) ∧ (∀ φ : Lp ℝ 2 G, K (K φ) = φ) ∧
      (K l = constOneL2 G ∧ K (constOneL2 G) = l) ∧
      (∀ ζ : Lp ℝ 2 G, ⟪ζ, l⟫_ℝ = 0 → ⟪ζ, constOneL2 G⟫_ℝ = 0 → K ζ = ζ) ∧
      (l ≠ constOneL2 G → 0 < 1 - ⟪l, constOneL2 G⟫_ℝ ∧
        ∀ φ : Lp ℝ 2 G, K φ = φ - (⟪l - constOneL2 G, φ⟫_ℝ /
          (1 - ⟪l, constOneL2 G⟫_ℝ)) • (l - constOneL2 G)) ∧
      ((∀ φ ∈ zeroMeanL2 F, ⟪K (rnSqrtIso hFG hGF φ), constOneL2 G⟫_ℝ = 0) ∧
        ∀ φ₁ φ₂ : Lp ℝ 2 F,
          ⟪K (rnSqrtIso hFG hGF φ₁), K (rnSqrtIso hFG hGF φ₂)⟫_ℝ = ⟪φ₁, φ₂⟫_ℝ) := by
  refine ⟨⟨(khmaladzeCenterOp hFG hGF).surjective,
      fun φ₁ φ₂ ↦ (khmaladzeCenterOp hFG hGF).inner_map_map φ₁ φ₂⟩,
    inner_khmaladzeCenterOp_left hFG hGF, khmaladzeCenterOp_involutive hFG hGF,
    ⟨khmaladzeCenterOp_likelihoodRootLp hFG hGF, khmaladzeCenterOp_constOneL2 hFG hGF⟩,
    fun ζ hζl hζ1 ↦ khmaladzeCenterOp_apply_of_orthogonal hFG hGF
      (by rwa [real_inner_comm]) (by rwa [real_inner_comm]),
    fun hne ↦ ⟨Statistics.one_sub_inner_pos_of_norm_one_of_ne (norm_likelihoodRootLp hFG hGF)
        (norm_constOneL2_of_isProbabilityMeasure G) hne, fun φ ↦ ?_⟩,
    ⟨fun φ hφ ↦ ?_, fun φ₁ φ₂ ↦ ?_⟩⟩
  · rw [khmaladzeCenterOp_def]
    exact Statistics.unitarySwap_apply_eq_sub_of_norm_one (norm_likelihoodRootLp hFG hGF)
      (norm_constOneL2_of_isProbabilityMeasure G) hne φ
  · rw [← khmaladzeCenterOp_likelihoodRootLp hFG hGF, (khmaladzeCenterOp hFG hGF).inner_map_map,
      likelihoodRootLp_def, inner_rnSqrtIso]
    exact mem_zeroMeanL2_iff_inner_constOneL2.mp hφ
  · rw [(khmaladzeCenterOp hFG hGF).inner_map_map, inner_rnSqrtIso]

end CenterOperator

section KopPrintedCounterexample

/-- Pointwise operator matching the literally printed formula
$\varphi - \frac{\int (l_{g, f} - 1)\varphi\,\mathrm{d}G}{1 - \int l_{f, g}\,\mathrm{d}G}
(l_{f, g} - 1)$ with reversed density-ratio subscript inside the inner product. -/
noncomputable def kopPrintedRaw {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f g : 𝒳 → ℝ) (G : Measure 𝒳) (φ : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  φ x - ((∫ z, (densityRatioRoot g f z - 1) * φ z ∂G) /
    (1 - ∫ z, densityRatioRoot f g z ∂G)) * (densityRatioRoot f g x - 1)

lemma kopPrintedRaw_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f g : 𝒳 → ℝ) (G : Measure 𝒳) (φ : 𝒳 → ℝ) (x : 𝒳) :
    kopPrintedRaw f g G φ x = φ x - ((∫ z, (densityRatioRoot g f z - 1) * φ z ∂G) /
      (1 - ∫ z, densityRatioRoot f g z ∂G)) * (densityRatioRoot f g x - 1) := rfl

private lemma densityRatioRoot_gaussianPDFReal_unit (μ₁ μ₂ x : ℝ) :
    densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1) x =
      Real.exp ((μ₂ ^ 2 - μ₁ ^ 2) / 4) * Real.exp (((μ₁ - μ₂) / 2) * x) := by
  have hc : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≠ 0 := by positivity
  let u : ℝ := (μ₂ ^ 2 - μ₁ ^ 2) / 4 + ((μ₁ - μ₂) / 2) * x
  have hdiv : gaussianPDFReal μ₁ 1 x / gaussianPDFReal μ₂ 1 x = (Real.exp u) ^ 2 := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
    rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, sq (Real.exp u), ← Real.exp_add]
    congr 1; push_cast; dsimp only [u]; ring
  rw [densityRatioRoot_def, hdiv, Real.sqrt_sq (Real.exp_nonneg u), Real.exp_add]

private lemma sq_densityRatioRoot_gaussianPDFReal_unit (μ₁ μ₂ x : ℝ) :
    (densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1) x) ^ 2 =
      Real.exp ((μ₂ ^ 2 - μ₁ ^ 2) / 2) * Real.exp ((μ₁ - μ₂) * x) := by
  rw [densityRatioRoot_gaussianPDFReal_unit, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add,
    ← Real.exp_add]
  congr 1; ring

private lemma integrable_and_integral_gaussian_unit_ratio (μ₁ μ₂ : ℝ) :
    Integrable (densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1))
        (gaussianReal 0 1) ∧
      ∫ z, densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1) z ∂(gaussianReal 0 1) =
        Real.exp ((μ₂ ^ 2 - μ₁ ^ 2) / 4 + ((μ₁ - μ₂) / 2) ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · change Integrable (fun x ↦ densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1) x) _
    simp_rw [densityRatioRoot_gaussianPDFReal_unit]
    exact (integrable_exp_mul_gaussianReal ((μ₁ - μ₂) / 2)).const_mul _
  · simp_rw [densityRatioRoot_gaussianPDFReal_unit]
    rw [integral_const_mul, TauCeti.Probability.gaussian_exp_integral ((μ₁ - μ₂) / 2),
      ← Real.exp_add]

/-- Both forward and reverse square-root density ratios between $\mathcal{N}(1, 1)$ and
$\mathcal{N}(0, 1)$ belong to $L^2(\mathcal{N}(0, 1))$. -/
theorem memLp_densityRatioRoot_gaussian_shift :
    MemLp (densityRatioRoot (gaussianPDFReal 1 1) (gaussianPDFReal 0 1)) 2 (gaussianReal 0 1) ∧
      MemLp (densityRatioRoot (gaussianPDFReal 0 1) (gaussianPDFReal 1 1)) 2
        (gaussianReal 0 1) := by
  have hm (μ₁ μ₂ : ℝ) :
      Measurable (fun x ↦ densityRatioRoot (gaussianPDFReal μ₁ 1) (gaussianPDFReal μ₂ 1) x) := by
    simp_rw [densityRatioRoot_gaussianPDFReal_unit]; fun_prop
  refine ⟨(memLp_two_iff_integrable_sq (hm 1 0).aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq (hm 0 1).aestronglyMeasurable).mpr ?_⟩
  · simp_rw [sq_densityRatioRoot_gaussianPDFReal_unit]
    exact (integrable_exp_mul_gaussianReal (1 - 0)).const_mul _
  · simp_rw [sq_densityRatioRoot_gaussianPDFReal_unit]
    exact (integrable_exp_mul_gaussianReal (0 - 1)).const_mul _

/-- On shifted standard Gaussian laws $F = \mathcal{N}(1, 1)$ ($f = \mathrm{gaussianPDFReal}\,1\,1$)
and $G = \mathcal{N}(0, 1)$ ($g = \mathrm{gaussianPDFReal}\,0\,1$), the denominator
$1 - \int l_{f, g}\,\mathrm{d}G$ is strictly positive, yet `kopPrintedRaw` with the reversed
inner-product subscript fails both $K_{\mathrm{raw}}(\mathbf{1}) = l_{f, g}$ almost everywhere
under $G$ and $\int (K_{\mathrm{raw}}(\mathbf{1}))^2\,\mathrm{d}G = 1$. -/
theorem kopPrintedRaw_counterexample_gaussian :
    let f := gaussianPDFReal 1 1
    let g := gaussianPDFReal 0 1
    let G := gaussianReal 0 1
    (0 < 1 - ∫ z, densityRatioRoot f g z ∂G) ∧
      ¬ (kopPrintedRaw f g G (fun _ ↦ 1) =ᵐ[G] densityRatioRoot f g) ∧
      ∫ x, (kopPrintedRaw f g G (fun _ ↦ 1) x) ^ 2 ∂G ≠ 1 := by
  set f := gaussianPDFReal 1 1; set g := gaussianPDFReal 0 1; set G := gaussianReal 0 1
  obtain ⟨hl_int, hl_raw⟩ := integrable_and_integral_gaussian_unit_ratio 1 0
  obtain ⟨hlinv_int, hlinv_raw⟩ := integrable_and_integral_gaussian_unit_ratio 0 1
  have hl_val : ∫ z, densityRatioRoot f g z ∂G = Real.exp (-1 / 8) :=
    hl_raw.trans (congrArg Real.exp (by norm_num))
  have hlinv_val : ∫ z, densityRatioRoot g f z ∂G = Real.exp (3 / 8) :=
    hlinv_raw.trans (congrArg Real.exp (by norm_num))
  have hl_sq_int : Integrable (fun x ↦ (densityRatioRoot f g x) ^ 2) G :=
    memLp_densityRatioRoot_gaussian_shift.1.integrable_sq
  have hl_sq_val : ∫ x, (densityRatioRoot f g x) ^ 2 ∂G = 1 := by
    change ∫ x, (densityRatioRoot (gaussianPDFReal 1 1) (gaussianPDFReal 0 1) x) ^ 2
      ∂(gaussianReal 0 1) = 1
    simp_rw [sq_densityRatioRoot_gaussianPDFReal_unit]
    rw [integral_const_mul, TauCeti.Probability.gaussian_exp_integral (1 - 0), ← Real.exp_add]
    norm_num
  have hden_pos : 0 < 1 - ∫ z, densityRatioRoot f g z ∂G := by
    rw [hl_val, sub_pos, Real.exp_lt_one_iff]; norm_num
  have hnum_val : ∫ z, (densityRatioRoot g f z - 1) * 1 ∂G = Real.exp (3 / 8) - 1 := by
    simp only [mul_one]
    rw [integral_sub hlinv_int (integrable_const 1), hlinv_val, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  set c : ℝ := (∫ z, (densityRatioRoot g f z - 1) * 1 ∂G) / (1 - ∫ z, densityRatioRoot f g z ∂G)
  have hc_pos : 0 < c :=
    div_pos (by rw [hnum_val, sub_pos, Real.one_lt_exp_iff]; norm_num) hden_pos
  have hkop_eq (x : ℝ) :
      kopPrintedRaw f g G (fun _ ↦ 1) x = 1 - c * (densityRatioRoot f g x - 1) := rfl
  have hsub_int : Integrable (fun x ↦ densityRatioRoot f g x - 1) G :=
    hl_int.sub (integrable_const 1)
  have hkop_int_val : ∫ x, kopPrintedRaw f g G (fun _ ↦ 1) x ∂G = Real.exp (3 / 8) := by
    simp_rw [hkop_eq]
    rw [integral_sub (integrable_const 1) (hsub_int.const_mul c), integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul, integral_sub hl_int (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hmul : c * (1 - ∫ z, densityRatioRoot f g z ∂G) = Real.exp (3 / 8) - 1 := by
      dsimp only [c]; rw [div_mul_cancel₀ _ hden_pos.ne', hnum_val]
    linarith
  refine ⟨hden_pos, fun hae ↦ ?_, ?_⟩
  · have heq_int := integral_congr_ae hae
    rw [hkop_int_val, hl_val] at heq_int
    have hexp_inj := Real.exp_injective heq_int; norm_num at hexp_inj
  · have hlin_part : Integrable (fun x ↦ (densityRatioRoot f g x) ^ 2 -
        2 * densityRatioRoot f g x) G := hl_sq_int.sub (hl_int.const_mul 2)
    have hexp_sq : (fun x ↦ (densityRatioRoot f g x - 1) ^ 2) =
        fun x ↦ ((densityRatioRoot f g x) ^ 2 - 2 * densityRatioRoot f g x) + 1 := by ext x; ring
    have hsub_sq_int : Integrable (fun x ↦ (densityRatioRoot f g x - 1) ^ 2) G := by
      rw [hexp_sq]; exact hlin_part.add (integrable_const 1)
    have hsub_sq_val :
        ∫ x, (densityRatioRoot f g x - 1) ^ 2 ∂G = 2 * (1 - Real.exp (-1 / 8)) := by
      rw [hexp_sq, integral_add hlin_part (integrable_const 1),
        integral_sub hl_sq_int (hl_int.const_mul 2), hl_sq_val, integral_const_mul, hl_val,
        integral_const, probReal_univ, smul_eq_mul, mul_one]; ring
    have hfirst_int : Integrable (fun x ↦ 1 - 2 * c * (densityRatioRoot f g x - 1)) G :=
      (integrable_const 1).sub (hsub_int.const_mul (2 * c))
    have hkop_sq : (fun x ↦ (kopPrintedRaw f g G (fun _ ↦ 1) x) ^ 2) =
        fun x ↦ (1 - 2 * c * (densityRatioRoot f g x - 1)) +
          c ^ 2 * (densityRatioRoot f g x - 1) ^ 2 := by ext x; rw [hkop_eq]; ring
    rw [hkop_sq, integral_add hfirst_int (hsub_sq_int.const_mul (c ^ 2)),
      integral_sub (integrable_const 1) (hsub_int.const_mul (2 * c)), integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul, integral_const_mul,
      integral_sub hl_int (integrable_const 1), hl_val, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hsub_sq_val]
    have hd : 0 < 1 - Real.exp (-1 / 8) := by rwa [hl_val] at hden_pos
    have hpos_term : 0 < 2 * c * (c + 1) * (1 - Real.exp (-1 / 8)) := by positivity
    linarith

end KopPrintedCounterexample
end CenterOperatorAndErratum

/-! ### Section 4.1 & Appendix: Iterated Score Alignment $\boldsymbol{U}_p$ and Residual Bridge -/

section ScoreAlignment

section K2ScoreOperators
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳}
  [IsProbabilityMeasure F] [IsProbabilityMeasure G] {p : ℕ}

/-- Mapped reference score component $c_{\lambda_k} = K_{F, G} M_{F, G} a_k \in L^2(G)$ obtained by
transporting the $k$-th reference score $a_k \in L^2(F)$ via `MeasureTheory.khmaladzeMeanZeroIso`.
-/
noncomputable def k2MappedScore (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (k : Fin p) : Lp ℝ 2 G := khmaladzeMeanZeroIso hFG hGF (a k)

lemma k2MappedScore_def (hFG : F ≪ G) (hGF : G ≪ F) (a : Fin p → Lp ℝ 2 F) (k : Fin p) :
    k2MappedScore hFG hGF a k = khmaladzeMeanZeroIso hFG hGF (a k) := rfl

private lemma orthonormal_k2MappedScore (hFG : F ≪ G) (hGF : G ≪ F) {a : Fin p → Lp ℝ 2 F}
    (ha : Orthonormal ℝ a) : Orthonormal ℝ (k2MappedScore hFG hGF a) :=
  (khmaladzeMeanZeroIso hFG hGF).toLinearIsometry.orthonormal_comp_iff.mpr ha

private lemma k2MappedScore_mem_zeroMeanL2 (hFG : F ≪ G) (hGF : G ≪ F) {a : Fin p → Lp ℝ 2 F}
    {k : Fin p} (hak : a k ∈ zeroMeanL2 F) : k2MappedScore hFG hGF a k ∈ zeroMeanL2 G :=
  (mem_zeroMeanL2_khmaladzeMeanZeroIso_iff hFG hGF (a k)).mpr hak

/-- Intermediate aligned score vector $\widetilde{c}_{\lambda_k} \in L^2(G)$ produced after the
first $k$ Householder reflections aligning `k2MappedScore hFG hGF a` to $b$. -/
noncomputable def k2AlignedScore (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (k : Fin p) : Lp ℝ 2 G :=
  Statistics.alignedSourceVec b (k2MappedScore hFG hGF a) k

lemma k2AlignedScore_def (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (k : Fin p) :
    k2AlignedScore hFG hGF a b k = Statistics.alignedSourceVec b (k2MappedScore hFG hGF a) k := rfl

@[simp, grind =] theorem k2AlignedScore_zero {q : ℕ} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin (q + 1) → Lp ℝ 2 F) (b : Fin (q + 1) → Lp ℝ 2 G) :
    k2AlignedScore hFG hGF a b 0 = k2MappedScore hFG hGF a 0 :=
  Statistics.alignedSourceVec_zero b (k2MappedScore hFG hGF a)

@[simp, grind =] theorem norm_k2AlignedScore (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (k : Fin p) :
    ‖k2AlignedScore hFG hGF a b k‖ = ‖a k‖ := by
  rw [k2AlignedScore_def, Statistics.norm_alignedSourceVec, k2MappedScore_def,
    LinearIsometryEquiv.norm_map]

/-- Every intermediate aligned score vector $\widetilde{c}_{\lambda_k}$ is orthogonal to
$\mathbf{1}_G$ when all components of $a$ and $b$ have zero expectation. -/
theorem inner_k2AlignedScore_constOneL2 (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha0 : ∀ i, a i ∈ zeroMeanL2 F) (hb0 : ∀ i, b i ∈ zeroMeanL2 G) (k : Fin p) :
    ⟪k2AlignedScore hFG hGF a b k, constOneL2 G⟫_ℝ = 0 :=
  Statistics.inner_alignedSourceVec_of_orthogonal
    (fun i ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp (hb0 i))
    (fun i ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp
      (k2MappedScore_mem_zeroMeanL2 hFG hGF (ha0 i))) k

/-- Membership of every intermediate aligned score vector $\widetilde{c}_{\lambda_k}$ in
`MeasureTheory.zeroMeanL2 G` when all components of $a$ and $b$ have zero expectation. -/
theorem k2AlignedScore_mem_zeroMeanL2 (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha0 : ∀ i, a i ∈ zeroMeanL2 F) (hb0 : ∀ i, b i ∈ zeroMeanL2 G) (k : Fin p) :
    k2AlignedScore hFG hGF a b k ∈ zeroMeanL2 G :=
  mem_zeroMeanL2_iff_inner_constOneL2.mpr (inner_k2AlignedScore_constOneL2 hFG hGF ha0 hb0 k)

/-- Orthogonality $\langle \widetilde{c}_{\lambda_k}, b_j\rangle_{L^2(G)} = 0$ for every strictly
preceding index $j < k$ when $a$ and $b$ are orthonormal score frames. -/
theorem inner_k2AlignedScore_score_of_lt (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) {j k : Fin p} (hjk : j < k) :
    ⟪k2AlignedScore hFG hGF a b k, b j⟫_ℝ = 0 :=
  Statistics.inner_alignedSourceVec_target_of_lt hb (orthonormal_k2MappedScore hFG hGF ha) hjk

/-- Iterated Householder score-alignment unitary operator
$\boldsymbol{U}_p : L^2(G) \simeq_{\ell_i} L^2(G)$ aligning `k2MappedScore hFG hGF a` with $b$. -/
noncomputable def k2ScoreAlignOp (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) : Lp ℝ 2 G ≃ₗᵢ[ℝ] Lp ℝ 2 G :=
  Statistics.frameAlign b (k2MappedScore hFG hGF a)

lemma k2ScoreAlignOp_def (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) :
    k2ScoreAlignOp hFG hGF a b = Statistics.frameAlign b (k2MappedScore hFG hGF a) := rfl

@[simp, grind =] theorem k2ScoreAlignOp_zero (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin 0 → Lp ℝ 2 F) (b : Fin 0 → Lp ℝ 2 G) :
    k2ScoreAlignOp hFG hGF a b = LinearIsometryEquiv.refl ℝ (Lp ℝ 2 G) := rfl

@[simp, grind =] theorem k2ScoreAlignOp_khmaladzeMeanZeroIso (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (φ : Lp ℝ 2 F) :
    k2ScoreAlignOp hFG hGF a b (khmaladzeMeanZeroIso hFG hGF φ) = khmaladze2Iso hFG hGF a b φ := by
  rw [khmaladze2Iso_def, LinearIsometryEquiv.trans_apply]; rfl

private lemma k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (φ : Lp ℝ 2 F) :
    k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ)) =
      khmaladze2Iso hFG hGF a b φ := by
  rw [← k2ScoreAlignOp_khmaladzeMeanZeroIso, khmaladzeMeanZeroIso_def,
    LinearIsometryEquiv.trans_apply]

/-- Structural properties of the score-alignment unitary operator
$\boldsymbol{U}_p = \mathrm{k2ScoreAlignOp}\,h_{FG}\,h_{GF}\,a\,b$: unitarity on $L^2(G)$,
fixation $\boldsymbol{U}_p \mathbf{1}_G = \mathbf{1}_G$, and exact score alignment
$\boldsymbol{U}_p c_{\lambda_k} = b_k$ for all $k \in \mathrm{Fin}\,p$. -/
theorem k2ScoreAlignOp_properties (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) :
    let U := k2ScoreAlignOp hFG hGF a b
    (Function.Surjective U ∧ ∀ ψ₁ ψ₂ : Lp ℝ 2 G, ⟪U ψ₁, U ψ₂⟫_ℝ = ⟪ψ₁, ψ₂⟫_ℝ) ∧
      U (constOneL2 G) = constOneL2 G ∧ ∀ k : Fin p, U (k2MappedScore hFG hGF a k) = b k :=
  ⟨⟨(k2ScoreAlignOp hFG hGF a b).surjective,
      fun ψ₁ ψ₂ ↦ (k2ScoreAlignOp hFG hGF a b).inner_map_map ψ₁ ψ₂⟩,
    Statistics.frameAlign_apply_of_orthogonal
      (fun k ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp (hb0 k))
      (fun k ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp
        (k2MappedScore_mem_zeroMeanL2 hFG hGF (ha0 k))),
    Statistics.frameAlign_apply_source hb (orthonormal_k2MappedScore hFG hGF ha)⟩

/-- Score inner-product preservation
$\langle b_k, \boldsymbol{U}_p K M_{F, G}\varphi\rangle_{L^2(G)} = \langle a_k, \varphi\rangle$
for orthonormal score frames $a$ and $b$. -/
theorem inner_score_k2ScoreAlignOp_center_rnSqrt (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (k : Fin p) (φ : Lp ℝ 2 F) :
    ⟪b k, k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ))⟫_ℝ =
      ⟪a k, φ⟫_ℝ := by
  rw [k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso, inner_score_khmaladze2Iso hFG hGF ha hb k φ]

/-- Mean-zero and inner-product preservation of $\varphi \mapsto \boldsymbol{U}_p K M_{F, G}\varphi$
when all score functions $a_k \in L^2_0(F)$ and $b_k \in L^2_0(G)$ have zero expectation. -/
theorem k2ScoreAlignOp_center_rnSqrt_mean_and_inner (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) :
    (∀ φ ∈ zeroMeanL2 F,
      ⟪k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ)),
        constOneL2 G⟫_ℝ = 0) ∧
    ∀ φ₁ φ₂ : Lp ℝ 2 F,
      ⟪k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ₁)),
        k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ₂))⟫_ℝ =
        ⟪φ₁, φ₂⟫_ℝ := by
  refine ⟨fun φ hφ ↦ ?_, fun φ₁ φ₂ ↦ ?_⟩
  · rw [k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso, ← mem_zeroMeanL2_iff_inner_constOneL2]
    exact (mem_zeroMeanL2_khmaladze2Iso_iff hFG hGF ha0 hb0 φ).mpr hφ
  · rw [k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso, k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso,
      (khmaladze2Iso hFG hGF a b).inner_map_map]

/-- Score-residual intertwining $\boldsymbol{U}_p K M_{F, G}(\Pi_a^\perp \varphi) =
\Pi_b^\perp(\boldsymbol{U}_p K M_{F, G}\varphi)$ for orthonormal score frames $a$ and $b$. -/
theorem k2ScoreAlignOp_center_rnSqrt_orthResidual (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (φ : Lp ℝ 2 F) :
    k2ScoreAlignOp hFG hGF a b (khmaladzeCenterOp hFG hGF
        (rnSqrtIso hFG hGF (Statistics.orthResidual a φ))) =
      Statistics.orthResidual b (k2ScoreAlignOp hFG hGF a b
        (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF φ))) ∧
    khmaladze2Iso hFG hGF a b (Statistics.orthResidual a φ) =
      Statistics.orthResidual b (khmaladze2Iso hFG hGF a b φ) := by
  simp_rw [k2ScoreAlignOp_khmaladzeCenterOp_rnSqrtIso]
  exact ⟨khmaladze2Iso_orthResidual hFG hGF ha hb φ, khmaladze2Iso_orthResidual hFG hGF ha hb φ⟩

end K2ScoreOperators

section ScoreResidualBridge
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ} {μ : Measure 𝒳}

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : 𝒳 → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd htail
    rw [hadd, Pi.add_apply, htail]

/-- Identification of the $L^2(\mu)$ equivalence class of pointwise `scoreResidualFun` with
Hilbert-space `Statistics.orthResidual`. -/
theorem toLp_scoreResidualFun_eq_orthResidual {b : Fin p → 𝒳 → ℝ} {h : 𝒳 → ℝ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hh : MemLp h 2 μ) :
    (memLp_scoreResidualFun hb hh).toLp (scoreResidualFun μ b h) =
      Statistics.orthResidual (fun k ↦ (hb k).toLp (b k)) (hh.toLp h) := by
  rw [Lp.ext_iff, Statistics.orthResidual_def]
  have hinner (k : Fin p) : ⟪(hb k).toLp (b k), hh.toLp h⟫_ℝ = ∫ z, h z * b k z ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hb k).coeFn_toLp, hh.coeFn_toLp] with z hbz hhz; simp [hbz, hhz, mul_comm]
  have hsum_ae := coeFn_finset_sum_lp (μ := μ) Finset.univ
    (fun k : Fin p ↦ ⟪(hb k).toLp (b k), hh.toLp h⟫_ℝ • (hb k).toLp (b k))
  filter_upwards [(memLp_scoreResidualFun hb hh).coeFn_toLp,
    Lp.coeFn_sub (hh.toLp h)
      (∑ k : Fin p, ⟪(hb k).toLp (b k), hh.toLp h⟫_ℝ • (hb k).toLp (b k)),
    hh.coeFn_toLp, hsum_ae,
    eventually_all.mpr fun k : Fin p ↦
      Lp.coeFn_smul ⟪(hb k).toLp (b k), hh.toLp h⟫_ℝ ((hb k).toLp (b k)),
    eventually_all.mpr fun k : Fin p ↦ (hb k).coeFn_toLp] with x hres hsub hhx hsum hsmul hbx
  rw [hres, scoreResidualFun_def, hsub, Pi.sub_apply, hhx, hsum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmul k, Pi.smul_apply, smul_eq_mul, hbx k, hinner k]

/-- Almost-everywhere evaluation of Hilbert-space `Statistics.orthResidual` as pointwise
`scoreResidualFun`. -/
theorem orthResidual_ae_eq_scoreResidualFun (b : Fin p → Lp ℝ 2 μ) (h : Lp ℝ 2 μ) :
    (⇑(Statistics.orthResidual b h) : 𝒳 → ℝ) =ᵐ[μ]
      scoreResidualFun μ (fun k ↦ (b k : 𝒳 → ℝ)) (h : 𝒳 → ℝ) := by
  have hb_lp : ∀ k, MemLp (b k : 𝒳 → ℝ) 2 μ := fun k ↦ Lp.memLp (b k)
  have hh_lp : MemLp (h : 𝒳 → ℝ) 2 μ := Lp.memLp h
  have htoLp_b : (fun k ↦ (hb_lp k).toLp (b k : 𝒳 → ℝ)) = b := by
    ext1 k; exact Lp.toLp_coeFn (b k) (hb_lp k)
  have htoLp_h : hh_lp.toLp (h : 𝒳 → ℝ) = h := Lp.toLp_coeFn h hh_lp
  conv_lhs => rw [← htoLp_b, ← htoLp_h, ← toLp_scoreResidualFun_eq_orthResidual hb_lp hh_lp]
  exact (memLp_scoreResidualFun hb_lp hh_lp).coeFn_toLp

end ScoreResidualBridge
end ScoreAlignment

end Papers.arxiv_2508_01973
