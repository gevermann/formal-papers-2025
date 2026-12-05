module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12028.KLDivergence

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bivariate Power Integrals and Amari's $\alpha$-Divergence Information Geometry

This module formalizes the bivariate power integral `I_{a,b}(θ, θ') = ∫ p_θ(y)^a p_{θ'}(y)^b ∂μ`
and Amari's $\alpha$-divergence `D_\alpha[θ : θ']` on regular parametric statistical models
`RegularStatisticalModel n Y μ`, derives its Eguchi metric tensor
(`{}^{(\alpha)} g = {}^{\mathrm{F}} g`) and dual affine connections
(`{}^{(\alpha)}\nabla` and `{}^{(\alpha^*)}\nabla = {}^{(-\alpha)}\nabla`), proves the
Levi-Civita specialization at $\alpha = 0$, and establishes the asymptotic limits $\alpha \to -1$
(forward KL divergence and `{}^{(m)}\nabla` / `{}^{(e)}\nabla`) and $\alpha \to 1$ (reverse KL
divergence and `{}^{(e)}\nabla` / `{}^{(m)}\nabla`).

## Main declarations

- `Papers.arxiv_2506_12028.powerIntegral`,
  `Papers.arxiv_2506_12028.powerIntegral_diag_partials`: Bivariate power integral and its
  first-, second-, and third-order mixed diagonal partial derivatives when `a + b = 1`.
- `Papers.arxiv_2506_12028.amariDivergence`,
  `Papers.arxiv_2506_12028.amariDivergence_neg_param`,
  `Papers.arxiv_2506_12028.amariDivergence_nonneg`: Amari's $\alpha$-divergence, parameter
  negation duality `D_{-\alpha}[θ : θ'] = D_\alpha[θ' : θ]`, and nonnegativity for `|\alpha| < 1`.
- `Papers.arxiv_2506_12028.eguchiMetricMatrix_amariDivergence`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel1_amariDivergence`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel1_amariDivergence`,
  `Papers.arxiv_2506_12028.amariPrimalConnection_eq`,
  `Papers.arxiv_2506_12028.amariDualConnection_eq_neg`,
  `Papers.arxiv_2506_12028.amariPrimalConnection_zero_eq_leviCivita`: Eguchi metric and
  connection identities for Amari's $\alpha$-geometry.
- `Papers.arxiv_2506_12028.tendsto_amariDivergence_neg_one`,
  `Papers.arxiv_2506_12028.tendsto_amariDivergence_one`,
  `Papers.arxiv_2506_12028.tendsto_amariPrimalChristoffel1_neg_one`,
  `Papers.arxiv_2506_12028.tendsto_amariDualChristoffel1_neg_one`,
  `Papers.arxiv_2506_12028.tendsto_amariPrimalChristoffel1_one`,
  `Papers.arxiv_2506_12028.tendsto_amariDualChristoffel1_one`: Limits as `\alpha \to -1` and
  `\alpha \to 1`.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 2.4: `powerIntegral`,
    `powerIntegral_diag_partials`, `amariDivergence`, `amariDivergence_neg_param`,
    `amariDivergence_nonneg`, `eguchiMetricMatrix_amariDivergence`,
    `eguchiPrimalChristoffel1_amariDivergence`, `eguchiDualChristoffel1_amariDivergence`,
    `amariPrimalConnection_eq`, `amariDualConnection_eq_neg`,
    `amariPrimalConnection_zero_eq_leviCivita`, `tendsto_amariDivergence_neg_one`,
    `tendsto_amariDivergence_one`, `tendsto_amariPrimalChristoffel1_neg_one`,
    `tendsto_amariDualChristoffel1_neg_one`.

## Formalization Notes

- Section 2.4 (`\label{sect: Amari's alpha geometry}`, lines 641–645) and Section 4.3 (line 949)
  of `renyi_volume_forms.tex` print
  `\lim_{\alpha \to -1} {}^{(\alpha^*)}\nabla = {}^{\mathrm{KL}}\nabla`
  (duplicating the `*` superscript) and state that `\alpha \to 1` recovers KL divergence
  `D_{\mathrm{KL}}[\theta : \theta']`. Here `eguchiPrimalChristoffel1_amariDivergence`,
  `eguchiDualChristoffel1_amariDivergence`, `tendsto_amariDivergence_neg_one`,
  `tendsto_amariDivergence_one`, `tendsto_amariPrimalChristoffel1_neg_one`, and
  `tendsto_amariDualChristoffel1_neg_one` formalize the mathematically exact limits: as
  `\alpha \to -1`, `D_\alpha[\theta : \theta'] \to D_{\mathrm{KL}}[\theta : \theta']`,
  `{}^{(\alpha)}\nabla \to {}^{(m)}\nabla = {}^{\mathrm{KL}}\nabla`, and
  `{}^{(\alpha^*)}\nabla \to {}^{(e)}\nabla = {}^{\mathrm{KL}^*}\nabla`; as `\alpha \to 1`,
  `D_\alpha[\theta : \theta'] \to D_{\mathrm{KL}}[\theta' : \theta]`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2506_12028

/-! ### Bivariate Power Integral `I_{a,b}(θ, θ') = ∫ p_θ(y)^a p_{θ'}(y)^b ∂μ` -/

section PowerIntegral

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (M : RegularStatisticalModel n Y μ)

/-- Bivariate power integral `I_{a,b}(θ, θ') = ∫ y, p_θ(y)^a * p_{θ'}(y)^b ∂μ`. -/
@[expose] def powerIntegral (a b : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, M.density θ y ^ a * M.density θ' y ^ b ∂μ

theorem powerIntegral_def (a b : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    powerIntegral M a b θ θ' = ∫ y, M.density θ y ^ a * M.density θ' y ^ b ∂μ :=
  rfl

/-- Parameter-swap symmetry `I_{a,b}(θ, θ') = I_{b,a}(θ', θ)`. -/
theorem powerIntegral_symm (a b : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    powerIntegral M a b θ θ' = powerIntegral M b a θ' θ := by
  rw [powerIntegral_def, powerIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)

/-- Along the diagonal `θ' = θ`, `I_{a,b}(θ, θ) = 1` whenever `a + b = 1` and `θ ∈ M.domain`. -/
theorem powerIntegral_diag_eq_one {a b : ℝ} (hab : a + b = 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    powerIntegral M a b θ θ = 1 := by
  rw [powerIntegral_def]
  have hpt : ∀ y, M.density θ y ^ a * M.density θ y ^ b = M.density θ y := by
    intro y
    rw [← Real.rpow_add (M.density_pos θ hθ y), hab, Real.rpow_one]
  rw [integral_congr_ae (ae_of_all _ hpt), M.integral_density θ hθ]

private lemma aesm_rpow_mul_rpow {a b : ℝ} {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    AEStronglyMeasurable (fun y ↦ M.density θ y ^ a * M.density θ' y ^ b) μ := by
  have h1 : AEStronglyMeasurable (fun y ↦ M.density θ y ^ a) μ := by
    have heq : (fun y ↦ M.density θ y ^ a) = fun y ↦ Real.exp (a * Real.log (M.density θ y)) := by
      ext y; rw [Real.rpow_def_of_pos (M.density_pos θ hθ y), mul_comm]
    rw [heq]; exact ((M.aesm_density θ hθ).aemeasurable.log.const_mul a).exp.aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun y ↦ M.density θ' y ^ b) μ := by
    have heq : (fun y ↦ M.density θ' y ^ b) =
        fun y ↦ Real.exp (b * Real.log (M.density θ' y)) := by
      ext y; rw [Real.rpow_def_of_pos (M.density_pos θ' hθ' y), mul_comm]
    rw [heq]; exact ((M.aesm_density θ' hθ').aemeasurable.log.const_mul b).exp.aestronglyMeasurable
  exact h1.mul h2

private lemma contDiffOn_rpow_mul_rpow (a b : ℝ) (y : Y) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density q.1 y ^ a * M.density q.2 y ^ b)
      ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hc1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density q.1 y) U2 :=
    (M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.1
  have hc2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density q.2 y) U2 :=
    (M.contDiffOn_density y).comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.2
  exact (hc1.rpow_const_of_ne fun q hq ↦ (M.density_pos q.1 hq.1 y).ne').mul
    (hc2.rpow_const_of_ne fun q hq ↦ (M.density_pos q.2 hq.2 y).ne')

private lemma differentiableAt_rpow_density {a : ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (y : Y) :
    DifferentiableAt ℝ (fun x ↦ M.density x y ^ a) θ :=
  (((M.contDiffOn_density y).rpow_const_of_ne fun x hx ↦
    (M.density_pos x hx y).ne').differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)

private lemma differentiableAt_prod_mul {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (q : E₁ × E₂) (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hf : DifferentiableAt ℝ f q.1) (hg : DifferentiableAt ℝ g q.2) :
    DifferentiableAt ℝ (fun r : E₁ × E₂ ↦ f r.1 * g r.2) q :=
  (hf.comp q (differentiableAt_fst (𝕜 := ℝ))).mul (hg.comp q (differentiableAt_snd (𝕜 := ℝ)))

lemma fderiv_const_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → ℝ} {q v : H} (hg : DifferentiableAt ℝ g q) (c : ℝ) :
    fderiv ℝ (fun y ↦ c * g y) q v = c * fderiv ℝ g q v :=
  DFunLike.congr_fun (hg.hasFDerivAt.const_mul c).fderiv v

private lemma fderiv_rpow_density_coord {a : ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (i : Fin n) (y : Y) :
    fderiv ℝ (fun x ↦ M.density x y ^ a) θ (coordVec i) =
      a * M.density θ y ^ a * M.score i θ y := by
  have hp : 0 < M.density θ y := M.density_pos θ hθ y
  have hd := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
    (M.domain.isOpen.mem_nhds hθ)
  have hfd := ((Real.hasStrictDerivAt_rpow_const (p := a)
    (Or.inl hp.ne')).hasDerivAt).comp_hasFDerivAt θ hd.hasFDerivAt
  change (fderiv ℝ ((fun z : ℝ ↦ z ^ a) ∘ fun x ↦ M.density x y) θ) (coordVec i) = _
  rw [hfd.fderiv, smul_apply, smul_eq_mul]
  have hsc : fderiv ℝ (fun x ↦ M.density x y) θ (coordVec i) = M.density θ y * M.score i θ y := by
    rw [coordVec_def]; exact (M.density_mul_score hθ i y).symm
  rw [hsc, Real.rpow_sub hp, Real.rpow_one]
  field_simp [hp.ne']

private lemma bivPartialLeft_powerIntegral {a b : ℝ} (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) (i : Fin n) :
    bivPartialLeft i (fun q ↦ powerIntegral M a b q.1 q.2) (θ, θ') =
      a * ∫ y, M.density θ y ^ a * M.density θ' y ^ b * M.score i θ y ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 1 (by norm_num)
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ aesm_rpow_mul_rpow M hq.1 hq.2)
    (contDiffOn_rpow_mul_rpow M a b) ⟨hθ, hθ'⟩ hε_pos hball_sub
    (M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ') hB_int
    (fun y q hq ↦ by
      rw [← ball_prod_same] at hq
      simpa [norm_iteratedFDeriv_one] using hB_le y q.1 hq.1 q.2 hq.2)
    (coordVec i, 0)
  have hpt : ∀ y, fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density r.1 y ^ a * M.density r.2 y ^ b) (θ, θ') (coordVec i, 0) =
      a * (M.density θ y ^ a * M.density θ' y ^ b * M.score i θ y) := by
    intro y
    rw [fderiv_prod_mul_apply (θ, θ') (differentiableAt_rpow_density M hθ y)
      (differentiableAt_rpow_density M hθ' y) (coordVec i, 0),
      fderiv_rpow_density_coord M hθ i y]
    simp only [map_zero]
    ring
  rw [bivPartialLeft_def]
  change (fderiv ℝ (fun x ↦ ∫ y, M.density x.1 y ^ a * M.density x.2 y ^ b ∂μ) (θ, θ'))
    (coordVec i, 0) = _
  rw [hfd, integral_congr_ae (ae_of_all _ hpt), integral_const_mul]

private lemma bivPartialRight_powerIntegral {a b : ℝ} (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) (k : Fin n) :
    bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2) (θ, θ') =
      b * ∫ y, M.density θ y ^ a * M.density θ' y ^ b * M.score k θ' y ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 1 (by norm_num)
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ aesm_rpow_mul_rpow M hq.1 hq.2)
    (contDiffOn_rpow_mul_rpow M a b) ⟨hθ, hθ'⟩ hε_pos hball_sub
    (M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ') hB_int
    (fun y q hq ↦ by
      rw [← ball_prod_same] at hq
      simpa [norm_iteratedFDeriv_one] using hB_le y q.1 hq.1 q.2 hq.2)
    (0, coordVec k)
  have hpt : ∀ y, fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density r.1 y ^ a * M.density r.2 y ^ b) (θ, θ') (0, coordVec k) =
      b * (M.density θ y ^ a * M.density θ' y ^ b * M.score k θ' y) := by
    intro y
    rw [fderiv_prod_mul_apply (θ, θ') (differentiableAt_rpow_density M hθ y)
      (differentiableAt_rpow_density M hθ' y) (0, coordVec k),
      fderiv_rpow_density_coord M hθ' k y]
    simp only [map_zero]
    ring
  rw [bivPartialRight_def]
  change (fderiv ℝ (fun x ↦ ∫ y, M.density x.1 y ^ a * M.density x.2 y ^ b ∂μ) (θ, θ'))
    (0, coordVec k) = _
  rw [hfd, integral_congr_ae (ae_of_all _ hpt), integral_const_mul]

private lemma bivPartialLeft_bivPartialRight_powerIntegral {a b : ℝ}
    (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) (j k : Fin n) :
    bivPartialLeft j (bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2)) (θ, θ') =
      a * b * ∫ y, M.density θ y ^ a * M.density θ' y ^ b *
        (M.score j θ y * M.score k θ' y) ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hev : bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2) =ᶠ[𝓝 (θ, θ')]
      fun q ↦ ∫ y, fderiv ℝ (fun r ↦ M.density r.1 y ^ a * M.density r.2 y ^ b) q
        (0, coordVec k) ∂μ := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with q hq
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ :=
      hdom q.1 hq.1 q.2 hq.2 1 (by norm_num)
    have hball1 : Metric.ball q ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    rw [bivPartialRight_def]
    exact (fderiv_integral_biv_apply hU2 (fun r hr ↦ aesm_rpow_mul_rpow M hr.1 hr.2)
      (contDiffOn_rpow_mul_rpow M a b) hq hε₁_pos hball1
      (M.integrable_power_of_hasLocalPowerDominant hdom hq.1 hq.2) hB₁_int
      (fun y r hr ↦ by
        rw [← ball_prod_same] at hr
        simpa [norm_iteratedFDeriv_one] using hB₁_le y r.1 hr.1 r.2 hr.2)
      (0, coordVec k)).2
  let F0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y ^ a * M.density q.2 y ^ b
  let G : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ fderiv ℝ (fun r ↦ F0 r y) q (0, coordVec k)
  have hsm0 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F0 q y) U2 := contDiffOn_rpow_mul_rpow M a b
  have hsmG : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G q y) U2 :=
    fun y ↦ contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec k)
  have hG_eq : ∀ y, EqOn (fun q ↦ G q y)
      (fun q ↦ b * (M.density q.1 y ^ a * M.density q.2 y ^ b * M.score k q.2 y)) U2 := by
    intro y q hq
    change fderiv ℝ (fun r ↦ M.density r.1 y ^ a * M.density r.2 y ^ b) q (0, coordVec k) = _
    rw [fderiv_prod_mul_apply q (differentiableAt_rpow_density M hq.1 y)
      (differentiableAt_rpow_density M hq.2 y) (0, coordVec k),
      fderiv_rpow_density_coord M hq.2 k y]
    simp only [map_zero]
    ring
  have hG_int : Integrable (G (θ, θ')) μ := by
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ := hdom θ hθ θ' hθ' 1 (by norm_num)
    have hball1 : Metric.ball (θ, θ') ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    exact (fderiv_integral_biv_apply hU2 (fun r hr ↦ aesm_rpow_mul_rpow M hr.1 hr.2)
      hsm0 ⟨hθ, hθ'⟩ hε₁_pos hball1
      (M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ') hB₁_int
      (fun y r hr ↦ by
        rw [← ball_prod_same] at hr
        simpa [norm_iteratedFDeriv_one] using hB₁_le y r.1 hr.1 r.2 hr.2)
      (0, coordVec k)).1
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 2 (by norm_num)
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ (((aesm_rpow_mul_rpow M hq.1 hq.2).mul (M.aesm_score hq.2 k)).const_mul b).congr
      (ae_of_all _ fun y ↦ (hG_eq y hq).symm))
    hsmG ⟨hθ, hθ'⟩ hε_pos hball_sub hG_int
    (hB_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec k)‖)
    (fun y q hq ↦ by
      refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) (hball_sub hq) _).trans ?_
      rw [← ball_prod_same] at hq
      exact mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _))
    (coordVec j, 0)
  have hpt : ∀ y, fderiv ℝ (fun r ↦ G r y) (θ, θ') (coordVec j, 0) =
      a * b * (M.density θ y ^ a * M.density θ' y ^ b * (M.score j θ y * M.score k θ' y)) := by
    intro y
    have hfeq : fderiv ℝ (fun r ↦ G r y) (θ, θ') =
        fderiv ℝ (fun r ↦ b * (M.density r.1 y ^ a * (M.density r.2 y ^ b * M.score k r.2 y)))
          (θ, θ') := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with r hr
      exact (hG_eq y hr).trans (by ring)
    have hd2 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ b * M.score k x y) θ' :=
      (differentiableAt_rpow_density M hθ' y).mul
        (((M.contDiffOn_score k y).differentiableOn (by simp) θ' hθ').differentiableAt
          (M.domain.isOpen.mem_nhds hθ'))
    have hd_prod := differentiableAt_prod_mul (θ, θ') (fun x ↦ M.density x y ^ a)
      (fun x ↦ M.density x y ^ b * M.score k x y) (differentiableAt_rpow_density M hθ y) hd2
    rw [hfeq, fderiv_const_mul_apply hd_prod b,
      fderiv_prod_mul_apply (θ, θ') (differentiableAt_rpow_density M hθ y) hd2 (coordVec j, 0),
      fderiv_rpow_density_coord M hθ j y]
    simp only [map_zero]
    ring
  rw [bivPartialLeft_def, hev.fderiv_eq, hfd, integral_congr_ae (ae_of_all _ hpt),
    integral_const_mul]

private lemma bivPartialLeft_bivPartialLeft_bivPartialRight_powerIntegral {a b : ℝ}
    (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain)
    (i j k : Fin n) :
    bivPartialLeft i (bivPartialLeft j
      (bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2))) (θ, θ') =
      a * b * ∫ y, M.density θ y ^ a * M.density θ' y ^ b *
        (M.logLikHess i j θ y + a * M.score i θ y * M.score j θ y) * M.score k θ' y ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  let F0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y ^ a * M.density q.2 y ^ b
  let G2 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec k)) q (coordVec j, 0)
  have hsm0 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F0 q y) U2 := contDiffOn_rpow_mul_rpow M a b
  have hsmG2 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G2 q y) U2 :=
    fun y ↦ contDiffOn_biv_fderiv hU2 (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec k))
      (coordVec j, 0)
  have hG2_eq : ∀ y, EqOn (fun q ↦ G2 q y)
      (fun q ↦ a * b * (M.density q.1 y ^ a * M.density q.2 y ^ b *
        (M.score j q.1 y * M.score k q.2 y))) U2 := by
    intro y q hq
    have h1 : EqOn (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec k))
        (fun s ↦ b * (M.density s.1 y ^ a * (M.density s.2 y ^ b * M.score k s.2 y))) U2 := by
      intro s hs
      change fderiv ℝ (fun r ↦ M.density r.1 y ^ a * M.density r.2 y ^ b) s (0, coordVec k) = _
      rw [fderiv_prod_mul_apply s (differentiableAt_rpow_density M hs.1 y)
        (differentiableAt_rpow_density M hs.2 y) (0, coordVec k),
        fderiv_rpow_density_coord M hs.2 k y]
      simp only [map_zero]
      ring
    have hfeq : fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec k)) q =
        fderiv ℝ (fun s ↦
          b * (M.density s.1 y ^ a * (M.density s.2 y ^ b * M.score k s.2 y))) q := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds hq] with s hs; exact h1 hs
    have hd2 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ b * M.score k x y) q.2 :=
      (differentiableAt_rpow_density M hq.2 y).mul
        (((M.contDiffOn_score k y).differentiableOn (by simp) q.2 hq.2).differentiableAt
          (M.domain.isOpen.mem_nhds hq.2))
    change fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec k)) q (coordVec j, 0) = _
    have hd_prod_q := differentiableAt_prod_mul q (fun x ↦ M.density x y ^ a)
      (fun x ↦ M.density x y ^ b * M.score k x y) (differentiableAt_rpow_density M hq.1 y) hd2
    rw [hfeq, fderiv_const_mul_apply hd_prod_q b,
      fderiv_prod_mul_apply q (differentiableAt_rpow_density M hq.1 y) hd2 (coordVec j, 0),
      fderiv_rpow_density_coord M hq.1 j y]
    simp only [map_zero]
    ring
  have hev : bivPartialLeft j (bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2)) =ᶠ[
      𝓝 (θ, θ')] fun q ↦ ∫ y, G2 q y ∂μ := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with q hq
    rw [bivPartialLeft_bivPartialRight_powerIntegral M hdom hq.1 hq.2 j k, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hG2_eq y hq).symm)
  have hG2_int : Integrable (G2 (θ, θ')) μ := by
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ := hdom θ hθ θ' hθ' 2 (by norm_num)
    have hball1 : Metric.ball (θ, θ') ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    have hG1_int : Integrable
        (fun y ↦ fderiv ℝ (fun r ↦ F0 r y) (θ, θ') (0, coordVec k)) μ := by
      obtain ⟨ε₀, hε₀_pos, hε₀_1, hε₀_2, B₀, hB₀_int, hB₀_le⟩ := hdom θ hθ θ' hθ' 1 (by norm_num)
      have hball0 : Metric.ball (θ, θ') ε₀ ⊆ U2 := by
        intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₀_1 hr.1, hε₀_2 hr.2⟩
      exact (fderiv_integral_biv_apply hU2 (fun r hr ↦ aesm_rpow_mul_rpow M hr.1 hr.2)
        hsm0 ⟨hθ, hθ'⟩ hε₀_pos hball0
        (M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ') hB₀_int
        (fun y r hr ↦ by
          rw [← ball_prod_same] at hr
          simpa [norm_iteratedFDeriv_one] using hB₀_le y r.1 hr.1 r.2 hr.2)
        (0, coordVec k)).1
    exact (fderiv_integral_biv_apply hU2
      (fun r hr ↦ aesm_fderiv_biv_apply hU2 (fun s hs ↦ aesm_rpow_mul_rpow M hs.1 hs.2)
        (fun y ↦ (hsm0 y).differentiableOn (by simp)) hr (0, coordVec k))
      (fun y ↦ contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec k)) ⟨hθ, hθ'⟩ hε₁_pos hball1
      hG1_int (hB₁_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec k)‖)
      (fun y r hr ↦ by
        refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) (hball1 hr) _).trans ?_
        rw [← ball_prod_same] at hr
        exact mul_le_mul_of_nonneg_left (hB₁_le y r.1 hr.1 r.2 hr.2) (norm_nonneg _))
      (coordVec j, 0)).1
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 3 le_rfl
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ ((((aesm_rpow_mul_rpow M hq.1 hq.2).mul
      ((M.aesm_score hq.1 j).mul (M.aesm_score hq.2 k)))).const_mul (a * b)).congr
      (ae_of_all _ fun y ↦ (hG2_eq y hq).symm))
    hsmG2 ⟨hθ, hθ'⟩ hε_pos hball_sub hG2_int
    (hB_int.const_mul (‖(coordVec j, (0 : EuclideanSpace ℝ (Fin n)))‖ *
      ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec k)‖))
    (fun y q hq ↦ by
      refine (norm_fderiv_biv_fderiv2_le hU2 (hsm0 y) (hball_sub hq) _ _).trans ?_
      rw [← ball_prod_same] at hq
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _)) (norm_nonneg _))
    (coordVec i, 0)
  have hpt : ∀ y, fderiv ℝ (fun r ↦ G2 r y) (θ, θ') (coordVec i, 0) =
      a * b * (M.density θ y ^ a * M.density θ' y ^ b *
        (M.logLikHess i j θ y + a * M.score i θ y * M.score j θ y) * M.score k θ' y) := by
    intro y
    have hfeq : fderiv ℝ (fun r ↦ G2 r y) (θ, θ') =
        fderiv ℝ (fun r ↦ a * b * ((M.density r.1 y ^ a * M.score j r.1 y) *
          (M.density r.2 y ^ b * M.score k r.2 y))) (θ, θ') := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with r hr
      exact (hG2_eq y hr).trans (by ring)
    have hd1 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ a * M.score j x y) θ :=
      (differentiableAt_rpow_density M hθ y).mul
        (((M.contDiffOn_score j y).differentiableOn (by simp) θ hθ).differentiableAt
          (M.domain.isOpen.mem_nhds hθ))
    have hd2 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ b * M.score k x y) θ' :=
      (differentiableAt_rpow_density M hθ' y).mul
        (((M.contDiffOn_score k y).differentiableOn (by simp) θ' hθ').differentiableAt
          (M.domain.isOpen.mem_nhds hθ'))
    have hd_prod := differentiableAt_prod_mul (θ, θ') (fun x ↦ M.density x y ^ a * M.score j x y)
      (fun x ↦ M.density x y ^ b * M.score k x y) hd1 hd2
    rw [hfeq, fderiv_const_mul_apply hd_prod (a * b),
      fderiv_prod_mul_apply (θ, θ') hd1 hd2 (coordVec i, 0)]
    simp only [map_zero, mul_zero, zero_add]
    have hd_prod1 : fderiv ℝ (fun x ↦ M.density x y ^ a * M.score j x y) θ (coordVec i) =
        M.density θ y ^ a * (M.logLikHess i j θ y + a * M.score i θ y * M.score j θ y) := by
      have hsc_d := ((M.contDiffOn_score j y).differentiableOn (by simp) θ hθ).differentiableAt
        (M.domain.isOpen.mem_nhds hθ)
      have hmul := (differentiableAt_rpow_density M (a := a) hθ y).hasFDerivAt.mul hsc_d.hasFDerivAt
      change fderiv ℝ ((fun x ↦ M.density x y ^ a) * fun θ ↦ M.score j θ y) θ (coordVec i) = _
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, RegularStatisticalModel.logLikHess_apply,
        coordVec_def]
      rw [← coordVec_def, fderiv_rpow_density_coord M hθ i y]
      ring
    rw [hd_prod1]; ring
  rw [bivPartialLeft_def, hev.fderiv_eq, hfd, integral_congr_ae (ae_of_all _ hpt),
    integral_const_mul]

private lemma bivPartialLeft_bivPartialRight_bivPartialRight_powerIntegral {a b : ℝ}
    (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain)
    (i j k : Fin n) :
    bivPartialLeft k (bivPartialRight i
      (bivPartialRight j (fun q ↦ powerIntegral M a b q.1 q.2))) (θ, θ') =
      a * b * ∫ y, M.density θ y ^ a * M.density θ' y ^ b * M.score k θ y *
        (M.logLikHess i j θ' y + b * M.score i θ' y * M.score j θ' y) ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  let F0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y ^ a * M.density q.2 y ^ b
  let G2 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q (0, coordVec i)
  have hsm0 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F0 q y) U2 := contDiffOn_rpow_mul_rpow M a b
  have hsmG2 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G2 q y) U2 :=
    fun y ↦ contDiffOn_biv_fderiv hU2 (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j))
      (0, coordVec i)
  have hG2_eq : ∀ y, EqOn (fun q ↦ G2 q y)
      (fun q ↦ b * (M.density q.1 y ^ a * (M.density q.2 y ^ b *
        (M.logLikHess i j q.2 y + b * M.score i q.2 y * M.score j q.2 y)))) U2 := by
    intro y q hq
    have h1 : EqOn (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j))
        (fun s ↦ b * (M.density s.1 y ^ a * (M.density s.2 y ^ b * M.score j s.2 y))) U2 := by
      intro s hs
      change fderiv ℝ (fun r ↦ M.density r.1 y ^ a * M.density r.2 y ^ b) s (0, coordVec j) = _
      rw [fderiv_prod_mul_apply s (differentiableAt_rpow_density M hs.1 y)
        (differentiableAt_rpow_density M hs.2 y) (0, coordVec j),
        fderiv_rpow_density_coord M hs.2 j y]
      simp only [map_zero]
      ring
    have hfeq : fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q =
        fderiv ℝ (fun s ↦
          b * (M.density s.1 y ^ a * (M.density s.2 y ^ b * M.score j s.2 y))) q := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds hq] with s hs; exact h1 hs
    have hd2 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ b * M.score j x y) q.2 :=
      (differentiableAt_rpow_density M hq.2 y).mul
        (((M.contDiffOn_score j y).differentiableOn (by simp) q.2 hq.2).differentiableAt
          (M.domain.isOpen.mem_nhds hq.2))
    change fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q (0, coordVec i) = _
    have hd_prod_q := differentiableAt_prod_mul q (fun x ↦ M.density x y ^ a)
      (fun x ↦ M.density x y ^ b * M.score j x y) (differentiableAt_rpow_density M hq.1 y) hd2
    rw [hfeq, fderiv_const_mul_apply hd_prod_q b,
      fderiv_prod_mul_apply q (differentiableAt_rpow_density M hq.1 y) hd2 (0, coordVec i)]
    simp only [map_zero, mul_zero, add_zero]
    have hd_prod2 : fderiv ℝ (fun x ↦ M.density x y ^ b * M.score j x y) q.2 (coordVec i) =
        M.density q.2 y ^ b * (M.logLikHess i j q.2 y + b * M.score i q.2 y * M.score j q.2 y) := by
      have hsc_d := ((M.contDiffOn_score j y).differentiableOn (by simp) q.2 hq.2).differentiableAt
        (M.domain.isOpen.mem_nhds hq.2)
      have hmul :=
        (differentiableAt_rpow_density M (a := b) hq.2 y).hasFDerivAt.mul hsc_d.hasFDerivAt
      change fderiv ℝ ((fun x ↦ M.density x y ^ b) * fun θ ↦ M.score j θ y) q.2 (coordVec i) = _
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, RegularStatisticalModel.logLikHess_apply,
        coordVec_def]
      rw [← coordVec_def, fderiv_rpow_density_coord M hq.2 i y]
      ring
    rw [hd_prod2]
  have hev : bivPartialRight i (bivPartialRight j (fun q ↦ powerIntegral M a b q.1 q.2)) =ᶠ[
      𝓝 (θ, θ')] fun q ↦ ∫ y, G2 q y ∂μ := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with q hq
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ :=
      hdom q.1 hq.1 q.2 hq.2 2 (by norm_num)
    have hball1 : Metric.ball q ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    have hG1_int : Integrable (fun y ↦ fderiv ℝ (fun r ↦ F0 r y) q (0, coordVec j)) μ := by
      obtain ⟨ε₀, hε₀_pos, hε₀_1, hε₀_2, B₀, hB₀_int, hB₀_le⟩ :=
        hdom q.1 hq.1 q.2 hq.2 1 (by norm_num)
      have hball0 : Metric.ball q ε₀ ⊆ U2 := by
        intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₀_1 hr.1, hε₀_2 hr.2⟩
      exact (fderiv_integral_biv_apply hU2 (fun r hr ↦ aesm_rpow_mul_rpow M hr.1 hr.2)
        hsm0 hq hε₀_pos hball0
        (M.integrable_power_of_hasLocalPowerDominant hdom hq.1 hq.2) hB₀_int
        (fun y r hr ↦ by
          rw [← ball_prod_same] at hr
          simpa [norm_iteratedFDeriv_one] using hB₀_le y r.1 hr.1 r.2 hr.2)
        (0, coordVec j)).1
    obtain ⟨_, hfd2⟩ := fderiv_integral_biv_apply hU2
      (fun r hr ↦ aesm_fderiv_biv_apply hU2 (fun s hs ↦ aesm_rpow_mul_rpow M hs.1 hs.2)
        (fun y ↦ (hsm0 y).differentiableOn (by simp)) hr (0, coordVec j))
      (fun y ↦ contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j)) hq hε₁_pos hball1
      hG1_int (hB₁_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖)
      (fun y r hr ↦ by
        refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) (hball1 hr) _).trans ?_
        rw [← ball_prod_same] at hr
        exact mul_le_mul_of_nonneg_left (hB₁_le y r.1 hr.1 r.2 hr.2) (norm_nonneg _))
      (0, coordVec i)
    have hev_q : bivPartialRight j (fun r ↦ powerIntegral M a b r.1 r.2) =ᶠ[𝓝 q]
        fun r ↦ ∫ y, fderiv ℝ (fun s ↦ F0 s y) r (0, coordVec j) ∂μ := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      obtain ⟨ε₀, hε₀_pos, hε₀_1, hε₀_2, B₀, hB₀_int, hB₀_le⟩ :=
        hdom r.1 hr.1 r.2 hr.2 1 (by norm_num)
      have hball0 : Metric.ball r ε₀ ⊆ U2 := by
        intro s hs; rw [← ball_prod_same] at hs; exact ⟨hε₀_1 hs.1, hε₀_2 hs.2⟩
      rw [bivPartialRight_def]
      exact (fderiv_integral_biv_apply hU2 (fun s hs ↦ aesm_rpow_mul_rpow M hs.1 hs.2)
        hsm0 hr hε₀_pos hball0
        (M.integrable_power_of_hasLocalPowerDominant hdom hr.1 hr.2) hB₀_int
        (fun y s hs ↦ by
          rw [← ball_prod_same] at hs
          simpa [norm_iteratedFDeriv_one] using hB₀_le y s.1 hs.1 s.2 hs.2)
        (0, coordVec j)).2
    rw [bivPartialRight_def, hev_q.fderiv_eq, hfd2]
  have hG2_int : Integrable (G2 (θ, θ')) μ := by
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ := hdom θ hθ θ' hθ' 2 (by norm_num)
    have hball1 : Metric.ball (θ, θ') ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    have hG1_int : Integrable (fun y ↦ fderiv ℝ (fun r ↦ F0 r y) (θ, θ') (0, coordVec j)) μ := by
      obtain ⟨ε₀, hε₀_pos, hε₀_1, hε₀_2, B₀, hB₀_int, hB₀_le⟩ := hdom θ hθ θ' hθ' 1 (by norm_num)
      have hball0 : Metric.ball (θ, θ') ε₀ ⊆ U2 := by
        intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₀_1 hr.1, hε₀_2 hr.2⟩
      exact (fderiv_integral_biv_apply hU2 (fun r hr ↦ aesm_rpow_mul_rpow M hr.1 hr.2)
        hsm0 ⟨hθ, hθ'⟩ hε₀_pos hball0
        (M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ') hB₀_int
        (fun y r hr ↦ by
          rw [← ball_prod_same] at hr
          simpa [norm_iteratedFDeriv_one] using hB₀_le y r.1 hr.1 r.2 hr.2)
        (0, coordVec j)).1
    exact (fderiv_integral_biv_apply hU2
      (fun r hr ↦ aesm_fderiv_biv_apply hU2 (fun s hs ↦ aesm_rpow_mul_rpow M hs.1 hs.2)
        (fun y ↦ (hsm0 y).differentiableOn (by simp)) hr (0, coordVec j))
      (fun y ↦ contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j)) ⟨hθ, hθ'⟩ hε₁_pos hball1
      hG1_int (hB₁_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖)
      (fun y r hr ↦ by
        refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) (hball1 hr) _).trans ?_
        rw [← ball_prod_same] at hr
        exact mul_le_mul_of_nonneg_left (hB₁_le y r.1 hr.1 r.2 hr.2) (norm_nonneg _))
      (0, coordVec i)).1
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 3 le_rfl
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ (((aesm_rpow_mul_rpow M (a := a) (b := b) hq.1 hq.2).mul
      ((M.aesm_logLikHess hq.2 i j).add
        (((M.aesm_score hq.2 i).mul (M.aesm_score hq.2 j)).const_mul b))).const_mul b).congr
      (ae_of_all _ fun y ↦ by
        have h := hG2_eq y hq
        dsimp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
        rw [h]; ring))
    hsmG2 ⟨hθ, hθ'⟩ hε_pos hball_sub hG2_int
    (hB_int.const_mul (‖((0 : EuclideanSpace ℝ (Fin n)), coordVec i)‖ *
      ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖))
    (fun y q hq ↦ by
      refine (norm_fderiv_biv_fderiv2_le hU2 (hsm0 y) (hball_sub hq) _ _).trans ?_
      rw [← ball_prod_same] at hq
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _)) (norm_nonneg _))
    (coordVec k, 0)
  have hpt : ∀ y, fderiv ℝ (fun r ↦ G2 r y) (θ, θ') (coordVec k, 0) =
      a * b * (M.density θ y ^ a * M.density θ' y ^ b * M.score k θ y *
        (M.logLikHess i j θ' y + b * M.score i θ' y * M.score j θ' y)) := by
    intro y
    have hfeq : fderiv ℝ (fun r ↦ G2 r y) (θ, θ') =
        fderiv ℝ (fun r ↦ b * (M.density r.1 y ^ a * (M.density r.2 y ^ b *
          (M.logLikHess i j r.2 y + b * M.score i r.2 y * M.score j r.2 y)))) (θ, θ') := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with r hr; exact hG2_eq y hr
    have hsc_mul : DifferentiableAt ℝ (fun x ↦ b * M.score i x y * M.score j x y) θ' :=
      ((((M.contDiffOn_score i y).differentiableOn (by simp) θ' hθ').differentiableAt
        (M.domain.isOpen.mem_nhds hθ')).const_mul b).mul
        (((M.contDiffOn_score j y).differentiableOn (by simp) θ' hθ').differentiableAt
          (M.domain.isOpen.mem_nhds hθ'))
    have hd2 : DifferentiableAt ℝ (fun x ↦ M.density x y ^ b *
        (M.logLikHess i j x y + b * M.score i x y * M.score j x y)) θ' :=
      (differentiableAt_rpow_density M hθ' y).mul
        ((((M.contDiffOn_logLikHess i j y).differentiableOn (by simp) θ' hθ').differentiableAt
          (M.domain.isOpen.mem_nhds hθ')).add hsc_mul)
    have hd_prod := differentiableAt_prod_mul (θ, θ') (fun x ↦ M.density x y ^ a)
      (fun x ↦ M.density x y ^ b * (M.logLikHess i j x y + b * M.score i x y * M.score j x y))
      (differentiableAt_rpow_density M hθ y) hd2
    rw [hfeq, fderiv_const_mul_apply hd_prod b,
      fderiv_prod_mul_apply (θ, θ') (differentiableAt_rpow_density M hθ y) hd2 (coordVec k, 0),
      fderiv_rpow_density_coord M hθ k y]
    simp only [map_zero]
    ring
  rw [bivPartialLeft_def, hev.fderiv_eq, hfd, integral_congr_ae (ae_of_all _ hpt),
    integral_const_mul]

/-- **Diagonal mixed derivatives of `I_{a,b}(θ, θ')` when `a + b = 1`**:
1. `∂_i I_{a,b}(θ, θ) = 0` and `∂_{k'} I_{a,b}(θ, θ) = 0`;
2. `∂_j ∂_{k'} I_{a,b}(θ, θ) = a * b * {}^{\mathrm{F}} g_{jk}(θ)`;
3. `∂_i ∂_j ∂_{k'} I_{a,b}(θ, θ) = a * b * {}^{(e)}\Gamma_{ijk}(θ) + a^2 * b * C_{ijk}(θ)`;
4. `∂_k ∂_{i'} ∂_{j'} I_{a,b}(θ, θ) = a * b * {}^{(e)}\Gamma_{ijk}(θ) + a * b^2 * C_{ijk}(θ)`.
-/
theorem powerIntegral_diag_partials {a b : ℝ} (hab : a + b = 1)
    (hdom : HasLocalPowerDominant M a b)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    bivPartialLeft i (fun q ↦ powerIntegral M a b q.1 q.2) (θ, θ) = 0 ∧
    bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2) (θ, θ) = 0 ∧
    bivPartialLeft j (bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2)) (θ, θ) =
      a * b * M.fisherMatrix θ j k ∧
    bivPartialLeft i (bivPartialLeft j
      (bivPartialRight k (fun q ↦ powerIntegral M a b q.1 q.2))) (θ, θ) =
      a * b * M.expChristoffel1 θ i j k + a ^ 2 * b * M.amariChentsov1 θ i j k ∧
    bivPartialLeft k (bivPartialRight i
      (bivPartialRight j (fun q ↦ powerIntegral M a b q.1 q.2))) (θ, θ) =
      a * b * M.expChristoffel1 θ i j k + a * b ^ 2 * M.amariChentsov1 θ i j k := by
  have hpow : ∀ y, M.density θ y ^ a * M.density θ y ^ b = M.density θ y := fun y ↦ by
    rw [← Real.rpow_add (M.density_pos θ hθ y), hab, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bivPartialLeft_powerIntegral M hdom hθ hθ i]
    have heq : (∫ y, M.density θ y ^ a * M.density θ y ^ b * M.score i θ y ∂μ) =
        M.expect θ (M.score i θ) := by
      rw [RegularStatisticalModel.expect_apply]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hpow])
    rw [heq, M.expect_score_eq_zero hθ i, mul_zero]
  · rw [bivPartialRight_powerIntegral M hdom hθ hθ k]
    have heq : (∫ y, M.density θ y ^ a * M.density θ y ^ b * M.score k θ y ∂μ) =
        M.expect θ (M.score k θ) := by
      rw [RegularStatisticalModel.expect_apply]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hpow])
    rw [heq, M.expect_score_eq_zero hθ k, mul_zero]
  · rw [bivPartialLeft_bivPartialRight_powerIntegral M hdom hθ hθ j k,
      RegularStatisticalModel.fisherMatrix_apply, RegularStatisticalModel.expect_apply]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hpow])
  · rw [bivPartialLeft_bivPartialLeft_bivPartialRight_powerIntegral M hdom hθ hθ i j k]
    have hsplit : (∫ y, M.density θ y ^ a * M.density θ y ^ b *
        (M.logLikHess i j θ y + a * M.score i θ y * M.score j θ y) * M.score k θ y ∂μ) =
        M.expChristoffel1 θ i j k + a * M.amariChentsov1 θ i j k := by
      rw [RegularStatisticalModel.expChristoffel1_apply,
        RegularStatisticalModel.amariChentsov1_apply,
        RegularStatisticalModel.expect_apply, RegularStatisticalModel.expect_apply,
        ← integral_const_mul,
        ← integral_add (M.integrable_expChristoffel1 hθ i j k)
          ((M.integrable_amariChentsov1 hθ i j k).const_mul a)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.add_apply]; rw [hpow]; ring
    rw [hsplit]; ring
  · rw [bivPartialLeft_bivPartialRight_bivPartialRight_powerIntegral M hdom hθ hθ i j k]
    have hsplit : (∫ y, M.density θ y ^ a * M.density θ y ^ b * M.score k θ y *
        (M.logLikHess i j θ y + b * M.score i θ y * M.score j θ y) ∂μ) =
        M.expChristoffel1 θ i j k + b * M.amariChentsov1 θ i j k := by
      rw [RegularStatisticalModel.expChristoffel1_apply,
        RegularStatisticalModel.amariChentsov1_apply,
        RegularStatisticalModel.expect_apply, RegularStatisticalModel.expect_apply,
        ← integral_const_mul,
        ← integral_add (M.integrable_expChristoffel1 hθ i j k)
          ((M.integrable_amariChentsov1 hθ i j k).const_mul b)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.add_apply]; rw [hpow]; ring
    rw [hsplit]; ring

end PowerIntegral

/-! ### Section 2.4: Amari's $\alpha$-Geometry -/

section AmariGeometry

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (M : RegularStatisticalModel n Y μ)

/-- Amari's $\alpha$-divergence:
`D_\alpha[θ : θ'] = (4/(1 - \alpha^2)) (1 - ∫ y, p_θ(y)^{(1-\alpha)/2} p_{θ'}(y)^{(1+\alpha)/2} ∂μ)`
for `\alpha ∈ ℝ \ {-1, 1}`. -/
@[expose] def amariDivergence (α : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 / (1 - α ^ 2)) * (1 - powerIntegral M ((1 - α) / 2) ((1 + α) / 2) θ θ')

theorem amariDivergence_def (α : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    amariDivergence M α θ θ' =
      (4 / (1 - α ^ 2)) * (1 - powerIntegral M ((1 - α) / 2) ((1 + α) / 2) θ θ') :=
  rfl

/-- Diagonal vanishing `D_\alpha[θ : θ] = 0` for `θ ∈ M.domain`. -/
@[simp]
theorem amariDivergence_self (α : ℝ) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    amariDivergence M α θ θ = 0 := by
  rw [amariDivergence_def, powerIntegral_diag_eq_one M (by ring) hθ, sub_self, mul_zero]

/-- Parameter negation symmetry `D_{-\alpha}[θ : θ'] = D_\alpha[θ' : θ]`. -/
theorem amariDivergence_neg_param (α : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    amariDivergence M (-α) θ θ' = amariDivergence M α θ' θ := by
  rw [amariDivergence_def, amariDivergence_def, powerIntegral_symm]
  have h1 : (1 - -α) / 2 = (1 + α) / 2 := by ring
  have h2 : (1 + -α) / 2 = (1 - α) / 2 := by ring
  have hsq : (-α) ^ 2 = α ^ 2 := neg_sq α
  rw [h1, h2, hsq]

/-- Smoothness (`C^3`) of `(θ, θ') ↦ amariDivergence M α θ θ'` on `M.domain ×ˢ M.domain`. -/
theorem contDiffOn_amariDivergence {α : ℝ}
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2)) :
    ContDiffOn ℝ (3 : ℕ) (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      amariDivergence M α q.1 q.2) ((M.domain : Set _) ×ˢ (M.domain : Set _)) :=
  contDiffOn_const.mul (contDiffOn_const.sub (M.contDiffOn_integral_power hdom))

/-- Nonnegativity of Amari's $\alpha$-divergence (`0 ≤ D_\alpha[θ : θ']`) for `|\alpha| < 1`
under `HasLocalPowerDominant`. -/
theorem amariDivergence_nonneg {α : ℝ} (hα1 : -1 < α) (hα2 : α < 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    0 ≤ amariDivergence M α θ θ' := by
  let w₁ : ℝ := (1 - α) / 2
  let w₂ : ℝ := (1 + α) / 2
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; linarith
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have hint_lhs : Integrable (fun y ↦ M.density θ y ^ w₁ * M.density θ' y ^ w₂) μ :=
    M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ'
  have hint_rhs : Integrable (fun y ↦ w₁ * M.density θ y + w₂ * M.density θ' y) μ :=
    ((M.integrable_density θ hθ).const_mul w₁).add ((M.integrable_density θ' hθ').const_mul w₂)
  have hle : powerIntegral M w₁ w₂ θ θ' ≤ 1 := by
    rw [powerIntegral_def]
    calc ∫ y, M.density θ y ^ w₁ * M.density θ' y ^ w₂ ∂μ
      _ ≤ ∫ y, (w₁ * M.density θ y + w₂ * M.density θ' y) ∂μ :=
        integral_mono hint_lhs hint_rhs fun y ↦
          Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
            (M.density_pos θ hθ y).le (M.density_pos θ' hθ' y).le hw_sum
      _ = w₁ * ∫ y, M.density θ y ∂μ + w₂ * ∫ y, M.density θ' y ∂μ := by
        rw [integral_add ((M.integrable_density θ hθ).const_mul w₁)
          ((M.integrable_density θ' hθ').const_mul w₂), integral_const_mul, integral_const_mul]
      _ = 1 := by rw [M.integral_density θ hθ, M.integral_density θ' hθ']; linarith
  have hden : 0 < 1 - α ^ 2 := by nlinarith
  rw [amariDivergence_def]
  exact mul_nonneg (div_nonneg (by norm_num) hden.le) (sub_nonneg.mpr hle)

private lemma one_sub_sq_ne_zero {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1) :
    1 - α ^ 2 ≠ 0 := by
  intro h0
  have hsq : (α - 1) * (α + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h | h
  · exact hα2 (sub_eq_zero.mp h)
  · exact hα1 (add_eq_zero_iff_eq_neg.mp h)

private abbrev amariDomainSq :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (M.domain : Set _) ×ˢ (M.domain : Set _)

private lemma bivPartialRight_amariDivergence {α : ℝ}
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ amariDomainSq M) (j : Fin n) :
    bivPartialRight j (fun r ↦ amariDivergence M α r.1 r.2) q =
      -(4 / (1 - α ^ 2)) *
        bivPartialRight j (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) q := by
  let U2 := amariDomainSq M
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hcd := M.contDiffOn_integral_power hdom
  have hd : DifferentiableAt ℝ
      (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) q :=
    ((hcd.differentiableOn (by simp)) q hq).differentiableAt (hU2.mem_nhds hq)
  rw [bivPartialRight_def, bivPartialRight_def]
  change (fderiv ℝ (fun y ↦ (4 / (1 - α ^ 2)) *
    (1 - powerIntegral M ((1 - α) / 2) ((1 + α) / 2) y.1 y.2)) q) (0, coordVec j) = _
  have hsub := DFunLike.congr_fun ((hasFDerivAt_const (1 : ℝ) q).sub hd.hasFDerivAt).fderiv
    (0, coordVec j)
  rw [fderiv_const_mul_apply (hd.const_sub 1) (4 / (1 - α ^ 2))]
  change (4 / (1 - α ^ 2)) *
    (fderiv ℝ ((fun _ ↦ (1 : ℝ)) -
      fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) q) (0, coordVec j) = _
  rw [hsub]
  change (4 / (1 - α ^ 2)) *
    (0 - fderiv ℝ (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) q
      (0, coordVec j)) = _
  ring

/-- **Eguchi metric of Amari's $\alpha$-divergence**:
`({}^{(\alpha)} g)_{ij}(θ) = {}^{\mathrm{F}} g_{ij}(θ)` for all `\alpha ∉ {-1, 1}`. -/
theorem eguchiMetricMatrix_amariDivergence {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    eguchiMetricMatrix (fun q ↦ amariDivergence M α q.1 q.2) θ = M.fisherMatrix θ := by
  let U2 := amariDomainSq M
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hcd := M.contDiffOn_integral_power hdom
  have hden := one_sub_sq_ne_zero hα1 hα2
  ext i j
  have hev_r : bivPartialRight j (fun q ↦ amariDivergence M α q.1 q.2) =ᶠ[𝓝 (θ, θ)]
      fun q ↦ -(4 / (1 - α ^ 2)) *
        bivPartialRight j (fun r ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) r.1 r.2) q := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    exact bivPartialRight_amariDivergence M hdom hq j
  have hd_r : DifferentiableAt ℝ
      (bivPartialRight j (fun r ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) r.1 r.2)) (θ, θ) := by
    have hcr := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd j
    exact ((hcr.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiMetricMatrix_apply, bivPartialLeft_def, hev_r.fderiv_eq,
    fderiv_const_mul_apply hd_r (-(4 / (1 - α ^ 2))), ← bivPartialLeft_def,
    (powerIntegral_diag_partials M (by ring) hdom hθ i i j).2.2.1]
  field_simp [hden]
  ring

/-- **Eguchi primal connection of Amari's $\alpha$-divergence**:
`({}^{(\alpha)} Γ)_{ijk}(θ) = {}^{(e)}Γ_{ijk}(θ) + \frac{1 - \alpha}{2} C_{ijk}(θ)`. -/
theorem eguchiPrimalChristoffel1_amariDivergence {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiPrimalChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k =
      M.expChristoffel1 θ i j k + ((1 - α) / 2) * M.amariChentsov1 θ i j k := by
  let U2 := amariDomainSq M
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hcd := M.contDiffOn_integral_power hdom
  have hden := one_sub_sq_ne_zero hα1 hα2
  have hev_lr : bivPartialLeft j (bivPartialRight k (fun q ↦ amariDivergence M α q.1 q.2)) =ᶠ[
      𝓝 (θ, θ)] fun q ↦ -(4 / (1 - α ^ 2)) *
        bivPartialLeft j (bivPartialRight k
          (fun r ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) r.1 r.2)) q := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hev_r : bivPartialRight k (fun r ↦ amariDivergence M α r.1 r.2) =ᶠ[𝓝 q]
        fun r ↦ -(4 / (1 - α ^ 2)) *
          bivPartialRight k (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) r := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      exact bivPartialRight_amariDivergence M hdom hr k
    have hcr := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd k
    have hd_r : DifferentiableAt ℝ
        (bivPartialRight k (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2)) q :=
      ((hcr.differentiableOn (by simp)) q hq).differentiableAt (hU2.mem_nhds hq)
    rw [bivPartialLeft_def, hev_r.fderiv_eq,
      fderiv_const_mul_apply hd_r (-(4 / (1 - α ^ 2))), bivPartialLeft_def]
  have hclr : ContDiffOn ℝ (1 : ℕ)
      (bivPartialLeft j (bivPartialRight k
        (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2))) U2 :=
    contDiffOn_bivPartialLeft (m := (1 : ℕ)) hU2
      (contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd k) j
  have hd_lr : DifferentiableAt ℝ
      (bivPartialLeft j (bivPartialRight k
        (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2))) (θ, θ) :=
    ((hclr.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiPrimalChristoffel1_def, bivPartialLeft_def, hev_lr.fderiv_eq,
    fderiv_const_mul_apply hd_lr (-(4 / (1 - α ^ 2))), ← bivPartialLeft_def,
    (powerIntegral_diag_partials M (by ring) hdom hθ i j k).2.2.2.1]
  field_simp [hden]
  ring

/-- **Eguchi dual connection of Amari's $\alpha$-divergence**:
`({}^{(\alpha^*)} Γ)_{ijk}(θ) = {}^{(e)}Γ_{ijk}(θ) + \frac{1 + \alpha}{2} C_{ijk}(θ)`. -/
theorem eguchiDualChristoffel1_amariDivergence {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k =
      M.expChristoffel1 θ i j k + ((1 + α) / 2) * M.amariChentsov1 θ i j k := by
  let U2 := amariDomainSq M
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hcd := M.contDiffOn_integral_power hdom
  have hden := one_sub_sq_ne_zero hα1 hα2
  have hev_rr : bivPartialRight i (bivPartialRight j (fun q ↦ amariDivergence M α q.1 q.2)) =ᶠ[
      𝓝 (θ, θ)] fun q ↦ -(4 / (1 - α ^ 2)) *
        bivPartialRight i (bivPartialRight j
          (fun r ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) r.1 r.2)) q := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hev_r : bivPartialRight j (fun r ↦ amariDivergence M α r.1 r.2) =ᶠ[𝓝 q]
        fun r ↦ -(4 / (1 - α ^ 2)) *
          bivPartialRight j (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2) r := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      exact bivPartialRight_amariDivergence M hdom hr j
    have hcr := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd j
    have hd_r : DifferentiableAt ℝ
        (bivPartialRight j (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2)) q :=
      ((hcr.differentiableOn (by simp)) q hq).differentiableAt (hU2.mem_nhds hq)
    rw [bivPartialRight_def, hev_r.fderiv_eq,
      fderiv_const_mul_apply hd_r (-(4 / (1 - α ^ 2))), bivPartialRight_def]
  have hcrr : ContDiffOn ℝ (1 : ℕ)
      (bivPartialRight i (bivPartialRight j
        (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2))) U2 :=
    contDiffOn_bivPartialRight (m := (1 : ℕ)) hU2
      (contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd j) i
  have hd_rr : DifferentiableAt ℝ
      (bivPartialRight i (bivPartialRight j
        (fun s ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) s.1 s.2))) (θ, θ) :=
    ((hcrr.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiDualChristoffel1_def, bivPartialLeft_def, hev_rr.fderiv_eq,
    fderiv_const_mul_apply hd_rr (-(4 / (1 - α ^ 2))), ← bivPartialLeft_def,
    (powerIntegral_diag_partials M (by ring) hdom hθ i j k).2.2.2.2]
  field_simp [hden]
  ring

/-- Second-kind Eguchi primal Christoffel symbols of Amari's $\alpha$-divergence:
`({}^{(\alpha)} \Gamma)^k_{ij}(θ) = {}^{(e)}\Gamma^k_{ij}(θ) + \frac{1 - \alpha}{2} C^k_{ij}(θ)`. -/
theorem eguchiPrimalChristoffel2_amariDivergence {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiPrimalChristoffel2 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k =
      M.expChristoffel2 θ k i j + ((1 - α) / 2) * M.amariChentsov2 θ k i j := by
  simp only [eguchiPrimalChristoffel2_def, RegularStatisticalModel.expChristoffel2_apply,
    RegularStatisticalModel.amariChentsov2_apply, raiseChristoffel_def,
    eguchiMetricMatrix_amariDivergence M hα1 hα2 hdom hθ,
    eguchiPrimalChristoffel1_amariDivergence M hα1 hα2 hdom hθ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Second-kind Eguchi dual Christoffel symbols of Amari's $\alpha$-divergence:
`({}^{(\alpha^*)} \Gamma)^k_{ij}(θ) = {}^{(e)}\Gamma^k_{ij}(θ) + \frac{1 + \alpha}{2} C^k_{ij}(θ)`.
-/
theorem eguchiDualChristoffel2_amariDivergence {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiDualChristoffel2 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k =
      M.expChristoffel2 θ k i j + ((1 + α) / 2) * M.amariChentsov2 θ k i j := by
  simp only [eguchiDualChristoffel2_def, RegularStatisticalModel.expChristoffel2_apply,
    RegularStatisticalModel.amariChentsov2_apply, raiseChristoffel_def,
    eguchiMetricMatrix_amariDivergence M hα1 hα2 hdom hθ,
    eguchiDualChristoffel1_amariDivergence M hα1 hα2 hdom hθ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Connection-level $\alpha$-connection decomposition: `{}^{(\alpha)}\nabla` has Christoffel
symbols `{}^{(e)}\Gamma^k_{ij} +
\frac{1-\alpha}{2} C^k_{ij}` on `M.domain`. -/
theorem amariPrimalConnection_eq {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2)) :
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ amariDivergence M α q.1 q.2)) =
      openChristoffelConnection M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ((1 - α) / 2) * M.amariChentsov2 θ k i j) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiPrimalChristoffel2_amariDivergence M hα1 hα2 hdom x.2]

/-- Parameter-negation duality of $\alpha$-connections:
`{}^{(\alpha^*)}\nabla = {}^{(-\alpha)}\nabla` on `M.domain`. -/
theorem amariDualConnection_eq_neg {α : ℝ} (hα1 : α ≠ -1) (hα2 : α ≠ 1)
    (hdom1 : HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    (hdom2 : HasLocalPowerDominant M ((1 - (-α)) / 2) ((1 + (-α)) / 2)) :
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ amariDivergence M α q.1 q.2)) =
      openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ amariDivergence M (-α) q.1 q.2)) := by
  have hneg1 : -α ≠ -1 := fun h ↦ hα2 (neg_inj.mp h)
  have hneg2 : -α ≠ 1 := fun h ↦ hα1 (neg_eq_iff_eq_neg.mp h)
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiDualChristoffel2_amariDivergence M hα1 hα2 hdom1 x.2,
    eguchiPrimalChristoffel2_amariDivergence M hneg1 hneg2 hdom2 x.2]
  have hhalf : (1 - -α) / 2 = (1 + α) / 2 := by ring
  rw [hhalf]

/-- At `\alpha = 0` (Hellinger / Bhattacharyya divergence), both `{}^{(0)}\nabla` and
`{}^{(0^*)}\nabla` coincide with the Levi-Civita connection of the Fisher metric. -/
theorem amariPrimalConnection_zero_eq_leviCivita
    (hdom : HasLocalPowerDominant M ((1 - 0) / 2) ((1 + 0) / 2)) :
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ amariDivergence M 0 q.1 q.2)) =
      openChristoffelConnection M.domain (leviCivitaChristoffel2 M.fisherMatrix) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiPrimalChristoffel2_amariDivergence M (by norm_num) (by norm_num) hdom x.2,
    leviCivitaChristoffel2_def, raiseChristoffel_def,
    RegularStatisticalModel.expChristoffel2_apply,
    RegularStatisticalModel.amariChentsov2_apply]
  congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlc := (kl_leviCivita_midpoint M x.2 i' j' l).2.2
  rw [hlc]; ring

/-! ### Asymptotic Limits of Amari's $\alpha$-Geometry as $\alpha \to \pm 1$ -/

/-- Limit of Amari's $\alpha$-divergence as `\alpha \to -1` (`\alpha \neq -1, 1`) equals the
forward Kullback–Leibler divergence `D_{KL}[θ : θ']`. -/
theorem tendsto_amariDivergence_neg_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
      HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    Tendsto (fun α : ℝ ↦ amariDivergence M α θ θ') (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ))
      (𝓝 (klDivergence M θ θ')) := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdom
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hdom
  let c : ℝ := min r₀ 1 / 8
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt_r₀ : 4 * c < r₀ := by
    have : min r₀ 1 ≤ r₀ := min_le_left r₀ 1
    dsimp only [c]; linarith
  have hc_lt_one : 2 * c < 1 := by
    have : min r₀ 1 ≤ 1 := min_le_right r₀ 1
    dsimp only [c]; linarith
  let α₁ : ℝ := -1 - 4 * c
  have hα₁_mem : α₁ ∈ Metric.ball (-1) r₀ ∩ ({-1, 1} : Set ℝ)ᶜ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [α₁]; rw [abs_of_neg (by linarith)]; linarith
    · intro hmem
      rcases hmem with h | h
      · dsimp only [α₁] at h; linarith
      · rw [Set.mem_singleton_iff] at h; dsimp only [α₁] at h; linarith
  have hint_g1 : Integrable
      (fun y ↦ M.density θ y ^ ((1 - α₁) / 2) * M.density θ' y ^ ((1 + α₁) / 2)) μ :=
    M.integrable_power_of_hasLocalPowerDominant (hr₀ hα₁_mem.1 hα₁_mem.2) hθ hθ'
  have hint_g2 : Integrable (fun y ↦ M.density θ y + M.density θ' y) μ :=
    (M.integrable_density θ hθ).add (M.integrable_density θ' hθ')
  let B : Y → ℝ := fun y ↦
    (1 / c) * (M.density θ y ^ ((1 - α₁) / 2) * M.density θ' y ^ ((1 + α₁) / 2) +
      (M.density θ y + M.density θ' y))
  have hB_int : Integrable B μ := (hint_g1.add hint_g2).const_mul (1 / c)
  let f : ℝ → ℝ := fun α ↦ powerIntegral M ((1 - α) / 2) ((1 + α) / 2) θ θ'
  have hf_neg1 : f (-1) = 1 := by
    dsimp only [f]
    rw [powerIntegral_def]
    have hpt : ∀ y, M.density θ y ^ ((1 - (-1 : ℝ)) / 2) *
        M.density θ' y ^ ((1 + (-1 : ℝ)) / 2) = M.density θ y := fun y ↦ by
      norm_num
    rw [integral_congr_ae (ae_of_all _ hpt), M.integral_density θ hθ]
  have h1 : Tendsto (fun α : ℝ ↦ -(4 / (1 - α)) * ((f α - f (-1)) / (α - (-1))))
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (klDivergence M θ θ')) := by
    have hscale : Tendsto (fun α : ℝ ↦ -(4 / (1 - α)))
        (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (-2 : ℝ)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : ContinuousAt (fun α : ℝ ↦ -(4 / (1 - α))) (-1 : ℝ) := by
        refine ContinuousAt.neg (ContinuousAt.div continuousAt_const
          (continuousAt_const.sub continuousAt_id) (by norm_num))
      convert hc.tendsto
      norm_num
    have hderiv : HasDerivAt f (-(1 / 2 : ℝ) * klDivergence M θ θ') (-1 : ℝ) := by
      have hhas : HasDerivAt (fun α : ℝ ↦ ∫ y, M.density θ y ^ ((1 - α) / 2) *
          M.density θ' y ^ ((1 + α) / 2) ∂μ)
          (∫ y, -(1 / 2 : ℝ) * (M.density θ y *
            Real.log (M.density θ y / M.density θ' y)) ∂μ) (-1 : ℝ) := by
        have hint_kl : Integrable
            (fun y ↦ M.density θ y * Real.log (M.density θ y / M.density θ' y)) μ := by
          obtain ⟨ε₁, hε₁_pos, _, _, B₁, hB₁_int, hB₁_le⟩ :=
            M.local_density_mul_log_dom θ hθ θ hθ 0
          obtain ⟨ε₂, hε₂_pos, _, _, B₂, hB₂_int, hB₂_le⟩ :=
            M.local_density_mul_log_dom θ hθ θ' hθ' 0
          have hint1 : Integrable (fun y ↦ M.density θ y * M.logLik θ y) μ :=
            hB₁_int.mono' ((M.aesm_density θ hθ).mul
              (M.aesm_density θ hθ).aemeasurable.log.aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                simpa using hB₁_le y θ (Metric.mem_ball_self hε₁_pos) θ
                  (Metric.mem_ball_self hε₁_pos))
          have hint2 : Integrable (fun y ↦ M.density θ y * M.logLik θ' y) μ :=
            hB₂_int.mono' ((M.aesm_density θ hθ).mul
              (M.aesm_density θ' hθ').aemeasurable.log.aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                simpa using hB₂_le y θ (Metric.mem_ball_self hε₂_pos) θ'
                  (Metric.mem_ball_self hε₂_pos))
          refine (hint1.sub hint2).congr (ae_of_all _ fun y ↦ ?_)
          dsimp only [Pi.sub_apply]
          rw [RegularStatisticalModel.logLik_apply, RegularStatisticalModel.logLik_apply,
            Real.log_div (M.density_pos θ hθ y).ne' (M.density_pos θ' hθ' y).ne']
          ring
        refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun (α : ℝ) y ↦
            M.density θ y ^ ((1 - α) / 2) * M.density θ' y ^ ((1 + α) / 2))
          (F' := fun (α : ℝ) y ↦ -(1 / 2 : ℝ) *
            (M.density θ y ^ ((1 - α) / 2) * M.density θ' y ^ ((1 + α) / 2) *
              Real.log (M.density θ y / M.density θ' y)))
          (x₀ := (-1 : ℝ)) (Metric.ball_mem_nhds (-1 : ℝ) hc_pos)
          ?_ ?_ ?_ (ae_of_all _ fun y α hα ↦ ?_) hB_int ?_).2).congr_deriv
          (integral_congr_ae (ae_of_all _ fun y ↦ by norm_num))
        · filter_upwards [Metric.ball_mem_nhds (-1 : ℝ) hc_pos] with α _
          exact aesm_rpow_mul_rpow M hθ hθ'
        · have heq : (fun y ↦ M.density θ y ^ ((1 - (-1 : ℝ)) / 2) *
              M.density θ' y ^ ((1 + (-1 : ℝ)) / 2)) = M.density θ := by
            ext y; norm_num
          rw [heq]; exact M.integrable_density θ hθ
        · exact (hint_kl.const_mul (-(1 / 2 : ℝ))).aestronglyMeasurable.congr
            (ae_of_all _ fun y ↦ by norm_num)
        · have hp : 0 < M.density θ y := M.density_pos θ hθ y
          have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
          have hdist : |α + 1| < c := by simpa [Real.dist_eq, sub_neg_eq_add] using hα
          let t : ℝ := (α + 1) / 2
          have ht_abs : |t| < c / 2 := by
            dsimp only [t]
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            linarith
          have ht_le_c : t ≤ c := by linarith [(abs_lt.mp ht_abs).2]
          have hneg_t_le_c : -t ≤ c := by linarith [(abs_lt.mp ht_abs).1]
          rw [Real.norm_eq_abs, abs_mul]
          norm_num
          rw [abs_of_pos (Real.rpow_pos_of_pos hp _), abs_of_pos (Real.rpow_pos_of_pos hq _)]
          have hpow_rewrite : M.density θ y ^ ((1 - α) / 2) * M.density θ' y ^ ((1 + α) / 2) =
              M.density θ y * (M.density θ' y / M.density θ y) ^ t := by
            have h1 : (1 - α) / 2 = 1 - t := by dsimp only [t]; ring
            have h2 : (1 + α) / 2 = t := by dsimp only [t]; ring
            rw [h1, h2, Real.rpow_sub hp, Real.rpow_one, Real.div_rpow hq.le hp.le]
            ring
          rw [hpow_rewrite, mul_assoc]
          have hcore : (M.density θ' y / M.density θ y) ^ t *
              |Real.log (M.density θ' y / M.density θ y)| ≤
              (1 / c) * ((M.density θ y / M.density θ' y) ^ (2 * c) +
                (M.density θ' y / M.density θ y) ^ (2 * c)) := by
            let u : ℝ := M.density θ' y / M.density θ y
            have hu : 0 < u := div_pos hq hp
            by_cases hu1 : 1 ≤ u
            · have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
              rw [abs_of_nonneg hlog_nonneg]
              have hrpow_le : u ^ t ≤ u ^ c := Real.rpow_le_rpow_of_exponent_le hu1 ht_le_c
              have hlog_le : Real.log u ≤ (1 / c) * u ^ c := by
                have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu c)
                rw [Real.log_rpow hu] at hl
                have hc_ne : c ≠ 0 := hc_pos.ne'
                calc Real.log u = (1 / c) * (c * Real.log u) := by field_simp [hc_ne]
                  _ ≤ (1 / c) * u ^ c :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hc_pos.le)
              calc u ^ t * Real.log u
                _ ≤ u ^ c * ((1 / c) * u ^ c) :=
                  mul_le_mul hrpow_le hlog_le hlog_nonneg (Real.rpow_nonneg hu.le c)
                _ = (1 / c) * (u ^ c * u ^ c) := by ring
                _ = (1 / c) * u ^ (2 * c) := by
                  rw [← Real.rpow_add hu]; congr 2; ring
                _ ≤ (1 / c) * ((M.density θ y / M.density θ' y) ^ (2 * c) + u ^ (2 * c)) :=
                  mul_le_mul_of_nonneg_left
                    (le_add_of_nonneg_left (Real.rpow_nonneg (div_nonneg hp.le hq.le) _))
                    (div_nonneg zero_le_one hc_pos.le)
            · push Not at hu1
              let v : ℝ := M.density θ y / M.density θ' y
              have hv : 1 ≤ v := (one_le_div hq).mpr ((div_lt_one hp).mp hu1).le
              have hv_pos : 0 < v := div_pos hp hq
              have huv : u = v⁻¹ := by dsimp only [u, v]; rw [inv_div]
              have hlog_eq : |Real.log u| = Real.log v := by
                rw [huv, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hv)]
              have hrpow_eq : u ^ t = v ^ (-t) := by
                rw [huv, Real.inv_rpow hv_pos.le, Real.rpow_neg hv_pos.le]
              rw [hlog_eq, hrpow_eq]
              have hrpow_le : v ^ (-t) ≤ v ^ c := Real.rpow_le_rpow_of_exponent_le hv hneg_t_le_c
              have hlog_le : Real.log v ≤ (1 / c) * v ^ c := by
                have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv_pos c)
                rw [Real.log_rpow hv_pos] at hl
                have hc_ne : c ≠ 0 := hc_pos.ne'
                calc Real.log v = (1 / c) * (c * Real.log v) := by field_simp [hc_ne]
                  _ ≤ (1 / c) * v ^ c :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hc_pos.le)
              calc v ^ (-t) * Real.log v
                _ ≤ v ^ c * ((1 / c) * v ^ c) :=
                  mul_le_mul hrpow_le hlog_le (Real.log_nonneg hv) (Real.rpow_nonneg hv_pos.le c)
                _ = (1 / c) * (v ^ c * v ^ c) := by ring
                _ = (1 / c) * v ^ (2 * c) := by
                  rw [← Real.rpow_add hv_pos]; congr 2; ring
                _ ≤ (1 / c) * (v ^ (2 * c) + (M.density θ' y / M.density θ y) ^ (2 * c)) :=
                  mul_le_mul_of_nonneg_left
                    (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hq.le hp.le) _))
                    (div_nonneg zero_le_one hc_pos.le)
          have hterm1 : M.density θ y * (M.density θ y / M.density θ' y) ^ (2 * c) =
              M.density θ y ^ ((1 - α₁) / 2) * M.density θ' y ^ ((1 + α₁) / 2) := by
            have ha1 : (1 - α₁) / 2 = 1 + 2 * c := by dsimp only [α₁]; ring
            have hb1 : (1 + α₁) / 2 = -(2 * c) := by dsimp only [α₁]; ring
            rw [ha1, hb1, Real.div_rpow hp.le hq.le, Real.rpow_add hp, Real.rpow_one,
              Real.rpow_neg hq.le, div_eq_mul_inv, mul_assoc]
          have hterm2 : M.density θ y * (M.density θ' y / M.density θ y) ^ (2 * c) ≤
              M.density θ y + M.density θ' y := by
            have heq_gm : M.density θ y * (M.density θ' y / M.density θ y) ^ (2 * c) =
                M.density θ y ^ (1 - 2 * c) * M.density θ' y ^ (2 * c) := by
              rw [Real.div_rpow hq.le hp.le, Real.rpow_sub hp, Real.rpow_one]
              ring
            rw [heq_gm]
            have hyoung := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - 2 * c)
              (by linarith : 0 ≤ 2 * c) hp.le hq.le (by ring)
            have hw1_le : (1 - 2 * c) * M.density θ y ≤ M.density θ y := by nlinarith
            have hw2_le : (2 * c) * M.density θ' y ≤ M.density θ' y := by nlinarith
            linarith
          have hlog_symm : |Real.log (M.density θ y / M.density θ' y)| =
              |Real.log (M.density θ' y / M.density θ y)| := by
            rw [← inv_div, Real.log_inv, abs_neg]
          rw [hlog_symm]
          have hmul_core := mul_le_mul_of_nonneg_left hcore hp.le
          have hdistr : M.density θ y * ((1 / c) *
              ((M.density θ y / M.density θ' y) ^ (2 * c) +
                (M.density θ' y / M.density θ y) ^ (2 * c))) =
              (1 / c) * (M.density θ y * (M.density θ y / M.density θ' y) ^ (2 * c) +
                M.density θ y * (M.density θ' y / M.density θ y) ^ (2 * c)) := by ring
          rw [hdistr] at hmul_core
          have hpos_lhs : 0 ≤ M.density θ y *
              ((M.density θ' y / M.density θ y) ^ t *
                |Real.log (M.density θ' y / M.density θ y)|) :=
            mul_nonneg hp.le (mul_nonneg (Real.rpow_nonneg (div_nonneg hq.le hp.le) _)
              (abs_nonneg _))
          dsimp only [B]
          have h1 : (1 / c) * (M.density θ y * (M.density θ y / M.density θ' y) ^ (2 * c) +
              M.density θ y * (M.density θ' y / M.density θ y) ^ (2 * c)) ≤
              (1 / c) * (M.density θ y ^ ((1 - α₁) / 2) * M.density θ' y ^ ((1 + α₁) / 2) +
                (M.density θ y + M.density θ' y)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hc_pos.le)
          linarith
        · refine ae_of_all _ fun y α hα ↦ ?_
          have hp : 0 < M.density θ y := M.density_pos θ hθ y
          have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
          have he1 : (fun t : ℝ ↦ M.density θ y ^ ((1 - t) / 2)) =
              fun t ↦ Real.exp (((1 - t) / 2) * Real.log (M.density θ y)) := by
            ext t; rw [Real.rpow_def_of_pos hp, mul_comm]
          have he2 : (fun t : ℝ ↦ M.density θ' y ^ ((1 + t) / 2)) =
              fun t ↦ Real.exp (((1 + t) / 2) * Real.log (M.density θ' y)) := by
            ext t; rw [Real.rpow_def_of_pos hq, mul_comm]
          have hlin1 : HasDerivAt (fun t : ℝ ↦ ((1 - t) / 2) * Real.log (M.density θ y))
              (-(1 / 2 : ℝ) * Real.log (M.density θ y)) α :=
            ((((hasDerivAt_id α).const_sub 1).div_const 2).mul_const
              (Real.log (M.density θ y))).congr_deriv (by ring)
          have hlin2 : HasDerivAt (fun t : ℝ ↦ ((1 + t) / 2) * Real.log (M.density θ' y))
              ((1 / 2 : ℝ) * Real.log (M.density θ' y)) α :=
            ((((hasDerivAt_id α).const_add 1).div_const 2).mul_const
              (Real.log (M.density θ' y))).congr_deriv (by ring)
          have hmul := (hlin1.exp.mul hlin2.exp).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by
              change M.density θ y ^ ((1 - t) / 2) * M.density θ' y ^ ((1 + t) / 2) =
                Real.exp (((1 - t) / 2) * Real.log (M.density θ y)) *
                  Real.exp (((1 + t) / 2) * Real.log (M.density θ' y))
              rw [congrFun he1 t, congrFun he2 t])
          refine hmul.congr_deriv ?_
          rw [← congrFun he1 α, ← congrFun he2 α, Real.log_div hp.ne' hq.ne']
          ring
      refine hhas.congr_deriv ?_
      rw [integral_const_mul, ← klDivergence_def]
    have hsl : Tendsto (fun α : ℝ ↦ (f α - f (-1)) / (α - (-1)))
        (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (-(1 / 2 : ℝ) * klDivergence M θ θ')) := by
      have hsl0 := (hderiv.tendsto_slope_zero).comp
        (f := fun α : ℝ ↦ α - (-1 : ℝ)) (x := 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) ?_
      · simpa only [Function.comp_def, add_sub_cancel, smul_eq_mul, div_eq_inv_mul] using hsl0
      · rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun α : ℝ ↦ α - (-1 : ℝ)) (𝓝 (-1 : ℝ))
              (𝓝 ((-1 : ℝ) - (-1 : ℝ))) :=
            (continuous_id.sub continuous_const).tendsto (-1 : ℝ)
          rw [sub_self] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · rw [eventually_nhdsWithin_iff]
          refine Eventually.of_forall fun α hα _ ↦ ?_
          have hne : α ≠ -1 := fun h ↦ hα (Or.inl h)
          exact sub_ne_zero.mpr hne ‹_›
    have hprod := hscale.mul hsl
    have hval : (-2 : ℝ) * (-(1 / 2 : ℝ) * klDivergence M θ θ') = klDivergence M θ θ' := by ring
    exact hval ▸ hprod
  refine h1.congr' ?_
  change ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
    -(4 / (1 - α)) * ((f α - f (-1)) / (α - -1)) = amariDivergence M α θ θ'
  rw [eventually_nhdsWithin_iff]
  refine Eventually.of_forall fun α hα ↦ ?_
  have hne1 : α ≠ -1 := fun h ↦ hα (Or.inl h)
  have hne2 : α ≠ 1 := fun h ↦ hα (Or.inr h)
  have h1m : 1 - α ≠ 0 := sub_ne_zero.mpr hne2.symm
  have h1p : α - (-1) ≠ 0 := sub_ne_zero.mpr hne1
  have hden : 1 - α ^ 2 ≠ 0 := one_sub_sq_ne_zero hne1 hne2
  rw [hf_neg1]
  dsimp only [f]
  rw [amariDivergence_def]
  field_simp [h1m, h1p, hden]
  ring

/-- Limit of Amari's $\alpha$-divergence as `\alpha \to 1` (`\alpha \neq -1, 1`) equals the
reverse Kullback–Leibler divergence `D_{KL}[θ' : θ]`. -/
theorem tendsto_amariDivergence_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ),
      HasLocalPowerDominant M ((1 + α) / 2) ((1 - α) / 2))
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    Tendsto (fun α : ℝ ↦ amariDivergence M α θ θ') (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ))
      (𝓝 (klDivergence M θ' θ)) := by
  have hneg_tend : Tendsto (fun α : ℝ ↦ -α) (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ))
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_neg.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun α hα hmem ↦ ?_
    rcases hmem with h | h
    · exact hα (Or.inr (neg_inj.mp h))
    · exact hα (Or.inl (neg_eq_iff_eq_neg.mp h))
  have hneg_tend_rev : Tendsto (fun β : ℝ ↦ -β) (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ))
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc := (continuous_neg.tendsto (-1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({-1, 1} : Set ℝ)ᶜ))
      convert hc
      norm_num
    · rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun β hβ hmem ↦ ?_
      rcases hmem with h | h
      · exact hβ (Or.inr (neg_inj.mp h))
      · exact hβ (Or.inl (neg_eq_iff_eq_neg.mp h))
  have hdom' : ∀ᶠ β in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
      HasLocalPowerDominant M ((1 - β) / 2) ((1 + β) / 2) := by
    filter_upwards [hneg_tend_rev.eventually hdom] with β hβ
    have h1 : (1 + -β) / 2 = (1 - β) / 2 := by ring
    have h2 : (1 - -β) / 2 = (1 + β) / 2 := by ring
    rw [h2, h1] at hβ
    exact hβ
  have hlim := (tendsto_amariDivergence_neg_one M hdom' hθ' hθ).comp hneg_tend
  exact hlim.congr fun α ↦ amariDivergence_neg_param M α θ' θ

/-- Connection limit as `\alpha \to -1`:
`({}^{(\alpha)} \Gamma)_{ijk}(θ) \to {}^{(m)}\Gamma_{ijk}(θ)`. -/
theorem tendsto_amariPrimalChristoffel1_neg_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
      HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun α : ℝ ↦ eguchiPrimalChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 - α) / 2) * M.amariChentsov1 θ i j k)
      (-1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 - α) / 2) * M.amariChentsov1 θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
    have hval : M.expChristoffel1 θ i j k + ((1 - (-1 : ℝ)) / 2) * M.amariChentsov1 θ i j k =
        M.mixChristoffel1 θ i j k := by
      rw [M.mixChristoffel1_apply]; ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
    M.expChristoffel1 θ i j k + (1 - α) / 2 * M.amariChentsov1 θ i j k =
      eguchiPrimalChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with α hα hmem
  exact (eguchiPrimalChristoffel1_amariDivergence M
    (fun h ↦ hmem (Or.inl h)) (fun h ↦ hmem (Or.inr h)) (hα hmem) hθ i j k).symm

/-- Dual connection limit as `\alpha \to -1`:
`({}^{(\alpha^*)} \Gamma)_{ijk}(θ) \to {}^{(e)}\Gamma_{ijk}(θ)`. -/
theorem tendsto_amariDualChristoffel1_neg_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
      HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun α : ℝ ↦ eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 + α) / 2) * M.amariChentsov1 θ i j k)
      (-1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 + α) / 2) * M.amariChentsov1 θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
    have hval : M.expChristoffel1 θ i j k + ((1 + (-1 : ℝ)) / 2) * M.amariChentsov1 θ i j k =
        M.expChristoffel1 θ i j k := by ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (-1 : ℝ),
    M.expChristoffel1 θ i j k + (1 + α) / 2 * M.amariChentsov1 θ i j k =
      eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with α hα hmem
  exact (eguchiDualChristoffel1_amariDivergence M
    (fun h ↦ hmem (Or.inl h)) (fun h ↦ hmem (Or.inr h)) (hα hmem) hθ i j k).symm

/-- Connection limit as `\alpha \to 1`:
`({}^{(\alpha)} \Gamma)_{ijk}(θ) \to {}^{(e)}\Gamma_{ijk}(θ)`. -/
theorem tendsto_amariPrimalChristoffel1_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ),
      HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun α : ℝ ↦ eguchiPrimalChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 - α) / 2) * M.amariChentsov1 θ i j k)
      (1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 - α) / 2) * M.amariChentsov1 θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
    have hval : M.expChristoffel1 θ i j k + ((1 - (1 : ℝ)) / 2) * M.amariChentsov1 θ i j k =
        M.expChristoffel1 θ i j k := by ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ),
    M.expChristoffel1 θ i j k + (1 - α) / 2 * M.amariChentsov1 θ i j k =
      eguchiPrimalChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with α hα hmem
  exact (eguchiPrimalChristoffel1_amariDivergence M
    (fun h ↦ hmem (Or.inl h)) (fun h ↦ hmem (Or.inr h)) (hα hmem) hθ i j k).symm

/-- Dual connection limit as `\alpha \to 1`:
`({}^{(\alpha^*)} \Gamma)_{ijk}(θ) \to {}^{(m)}\Gamma_{ijk}(θ)`. -/
theorem tendsto_amariDualChristoffel1_one
    (hdom : ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ),
      HasLocalPowerDominant M ((1 - α) / 2) ((1 + α) / 2))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun α : ℝ ↦ eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 + α) / 2) * M.amariChentsov1 θ i j k)
      (1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun α : ℝ ↦ M.expChristoffel1 θ i j k + ((1 + α) / 2) * M.amariChentsov1 θ i j k)
      (𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
    have hval : M.expChristoffel1 θ i j k + ((1 + (1 : ℝ)) / 2) * M.amariChentsov1 θ i j k =
        M.mixChristoffel1 θ i j k := by
      rw [M.mixChristoffel1_apply]; ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ α in 𝓝[({-1, 1} : Set ℝ)ᶜ] (1 : ℝ),
    M.expChristoffel1 θ i j k + (1 + α) / 2 * M.amariChentsov1 θ i j k =
      eguchiDualChristoffel1 (fun q ↦ amariDivergence M α q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with α hα hmem
  exact (eguchiDualChristoffel1_amariDivergence M
    (fun h ↦ hmem (Or.inl h)) (fun h ↦ hmem (Or.inr h)) (hα hmem) hθ i j k).symm

end AmariGeometry

end Papers.arxiv_2506_12028
