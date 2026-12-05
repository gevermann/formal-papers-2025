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

public import Papers.arxiv_2506_12028.AlphaDivergence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rényi's $\rho$-Divergence, Rényi Information Geometry, and Bhattacharyya Specialization

This module formalizes Rényi's $\rho$-divergence `renyiDivergence` on regular parametric
statistical models `RegularStatisticalModel n Y μ`, establishes nonnegativity for all
`ρ ∈ (0, 1) ∪ (1, ∞)` and `C^3` smoothness, derives its Eguchi metric tensor
`{}^{(\rho)} g = \rho {}^{\mathrm{F}} g` and dual affine connections `{}^{(\rho)}\nabla` and
`{}^{(\rho^*)}\nabla` together with all equivalent representations in terms of `{}^{(e)}\nabla`,
`{}^{(m)}\nabla`, `{}^{\mathrm{LC}}\nabla`, and the Amari–Chentsov tensor `C`, proves dual metric
compatibility with respect to `{}^{(\rho)} g`, establishes the Kullback–Leibler limit as
`\rho \to 1`, proves parameter-negation asymmetry `{}^{(\rho^*)}\nabla \neq {}^{(-\rho)}\nabla`,
analyzes the coordinate rescaling `\theta^{i'} = \sqrt{\rho}\,\theta^i`, and derives the
self-dual Bhattacharyya geometry at `\rho = 1/2`.

## Main declarations

- `Papers.arxiv_2506_12028.renyiDivergence`,
  `Papers.arxiv_2506_12028.renyiDivergence_self`,
  `Papers.arxiv_2506_12028.renyiDivergence_nonneg`: Rényi's $\rho$-divergence and nonnegativity
  for `0 < ρ`, `ρ ≠ 1`.
- `Papers.arxiv_2506_12028.eguchiMetricMatrix_renyiDivergence`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel1_renyiDivergence`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel1_renyiDivergence`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel2_renyiDivergence`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel2_renyiDivergence`: Eguchi metric and first- and
  second-kind Christoffel symbols of Rényi's $\rho$-geometry.
- `Papers.arxiv_2506_12028.renyiPrimalConnection_eq`,
  `Papers.arxiv_2506_12028.renyiDualConnection_eq`,
  `Papers.arxiv_2506_12028.renyiPrimalConnection_alt_forms`,
  `Papers.arxiv_2506_12028.renyiDualConnection_alt_forms`,
  `Papers.arxiv_2506_12028.areConjugateConnections_renyiConnections`: Connection identities and
  dual metric compatibility with respect to `\rho {}^{\mathrm{F}} g`.
- `Papers.arxiv_2506_12028.tendsto_renyiDivergence_one`,
  `Papers.arxiv_2506_12028.tendsto_renyiPrimalChristoffel1_one`,
  `Papers.arxiv_2506_12028.tendsto_renyiDualChristoffel1_one`,
  `Papers.arxiv_2506_12028.renyiDualConnection_ne_neg_param`,
  `Papers.arxiv_2506_12028.bhattacharyyaDistance`,
  `Papers.arxiv_2506_12028.bhattacharyyaConnection_eq_leviCivita`: KL limit `\rho \to 1`,
  parameter-negation non-symmetry, coordinate rescaling, and Bhattacharyya specialization.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 2.5: `renyiDivergence`,
    `eguchiMetricMatrix_renyiDivergence`, `eguchiPrimalChristoffel1_renyiDivergence`,
    `eguchiDualChristoffel1_renyiDivergence`, `eguchiPrimalChristoffel2_renyiDivergence`,
    `eguchiDualChristoffel2_renyiDivergence`, `renyiPrimalConnection_eq`,
    `renyiDualConnection_eq`, `renyiPrimalConnection_alt_forms`, `renyiDualConnection_alt_forms`.
  - Section 2.6: `tendsto_renyiDivergence_one`,
    `tendsto_renyiPrimalChristoffel1_one`, `tendsto_renyiDualChristoffel1_one`,
    `areConjugateConnections_renyiConnections`, `renyiDualConnection_ne_neg_param`,
    `coordRescaleMetric_renyi`, `coordRescaleChristoffel1_renyi`, `bhattacharyyaDistance`,
    `bhattacharyyaConnection_eq_leviCivita`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Matrix

namespace Papers.arxiv_2506_12028

section RenyiGeometry

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable (M : RegularStatisticalModel n Y μ)

/-! ### Rényi $\rho$-Divergence and Nonnegativity -/

/-- Rényi's $\rho$-divergence:
`D_\rho[\theta : \theta'] = \frac{1}{\rho - 1} \log \int p_\theta(y)^\rho p_{\theta'}(y)^{1-\rho}
\partial\mu(y)` for `\rho \in \mathbb{R}_+ \setminus \{1\}`. -/
@[expose] def renyiDivergence (ρ : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (ρ - 1)) * Real.log (powerIntegral M ρ (1 - ρ) θ θ')

theorem renyiDivergence_def (ρ : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    renyiDivergence M ρ θ θ' =
      (1 / (ρ - 1)) * Real.log (powerIntegral M ρ (1 - ρ) θ θ') :=
  rfl

/-- Diagonal vanishing `D_\rho[\theta : \theta] = 0` for `\theta \in M.domain`. -/
@[simp]
theorem renyiDivergence_self (ρ : ℝ) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    renyiDivergence M ρ θ θ = 0 := by
  rw [renyiDivergence_def, powerIntegral_diag_eq_one M (by ring) hθ, Real.log_one, mul_zero]

/-- Strict positivity of the bivariate power integral `I_{a, b}(\theta, \theta') > 0` for
`\theta, \theta' \in M.domain` under `HasLocalPowerDominant M a b`. -/
theorem powerIntegral_pos {a b : ℝ} (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    0 < powerIntegral M a b θ θ' := by
  have hint : Integrable (fun y ↦ M.density θ y ^ a * M.density θ' y ^ b) μ :=
    M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ'
  have hnonneg : ∀ y, 0 ≤ M.density θ y ^ a * M.density θ' y ^ b := fun y ↦
    mul_nonneg (Real.rpow_nonneg (M.density_pos θ hθ y).le _)
      (Real.rpow_nonneg (M.density_pos θ' hθ' y).le _)
  have hpos_pt : ∀ y, 0 < M.density θ y ^ a * M.density θ' y ^ b := fun y ↦
    mul_pos (Real.rpow_pos_of_pos (M.density_pos θ hθ y) _)
      (Real.rpow_pos_of_pos (M.density_pos θ' hθ' y) _)
  rw [powerIntegral_def]
  by_contra hle
  push Not at hle
  have h0 : ∫ y, M.density θ y ^ a * M.density θ' y ^ b ∂μ = 0 :=
    le_antisymm hle (integral_nonneg hnonneg)
  have hae : (fun y ↦ M.density θ y ^ a * M.density θ' y ^ b) =ᶠ[ae μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).mp h0
  have hae_false : ∀ᵐ y ∂μ, False := by
    filter_upwards [hae] with y hy
    exact (hpos_pt y).ne' hy
  have h1 : ∫ y, M.density θ y ∂μ = 0 :=
    integral_eq_zero_of_ae (hae_false.mono fun _ hf ↦ False.elim hf)
  linarith [M.integral_density θ hθ]

/-- Nonnegativity of Rényi's $\rho$-divergence (`0 \le D_\rho[\theta : \theta']`) for all
`\rho \in (0, 1) \cup (1, \infty)`. -/
theorem renyiDivergence_nonneg {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    0 ≤ renyiDivergence M ρ θ θ' := by
  have hint_pow : Integrable (fun y ↦ M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) μ :=
    M.integrable_power_of_hasLocalPowerDominant hdom hθ hθ'
  have hI_pos : 0 < powerIntegral M ρ (1 - ρ) θ θ' := powerIntegral_pos M hdom hθ hθ'
  rw [renyiDivergence_def]
  rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
  · have hle : powerIntegral M ρ (1 - ρ) θ θ' ≤ 1 := by
      have hint_rhs : Integrable (fun y ↦ ρ * M.density θ y + (1 - ρ) * M.density θ' y) μ :=
        ((M.integrable_density θ hθ).const_mul ρ).add
          ((M.integrable_density θ' hθ').const_mul (1 - ρ))
      rw [powerIntegral_def]
      calc ∫ y, M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ) ∂μ
        _ ≤ ∫ y, (ρ * M.density θ y + (1 - ρ) * M.density θ' y) ∂μ :=
          integral_mono hint_pow hint_rhs fun y ↦
            Real.geom_mean_le_arith_mean2_weighted hρ_pos.le (by linarith)
              (M.density_pos θ hθ y).le (M.density_pos θ' hθ' y).le (by ring)
        _ = ρ * ∫ y, M.density θ y ∂μ + (1 - ρ) * ∫ y, M.density θ' y ∂μ := by
          rw [integral_add ((M.integrable_density θ hθ).const_mul ρ)
            ((M.integrable_density θ' hθ').const_mul (1 - ρ)),
            integral_const_mul, integral_const_mul]
        _ = 1 := by rw [M.integral_density θ hθ, M.integral_density θ' hθ']; ring
    have hlog : Real.log (powerIntegral M ρ (1 - ρ) θ θ') ≤ 0 :=
      Real.log_nonpos hI_pos.le hle
    exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
      hlog
  · have hge : 1 ≤ powerIntegral M ρ (1 - ρ) θ θ' := by
      have hw1 : 0 ≤ 1 / ρ := div_nonneg zero_le_one hρ_pos.le
      have hw2 : 0 ≤ (ρ - 1) / ρ := div_nonneg (by linarith) hρ_pos.le
      have hw_sum : 1 / ρ + (ρ - 1) / ρ = 1 := by field_simp [hρ_pos.ne']; ring
      have hint_rhs : Integrable
          (fun y ↦ (1 / ρ) * (M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) +
            ((ρ - 1) / ρ) * M.density θ' y) μ :=
        (hint_pow.const_mul (1 / ρ)).add ((M.integrable_density θ' hθ').const_mul ((ρ - 1) / ρ))
      have hpt : ∀ y, M.density θ y ≤
          (1 / ρ) * (M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) +
            ((ρ - 1) / ρ) * M.density θ' y := by
        intro y
        have hp := M.density_pos θ hθ y
        have hq := M.density_pos θ' hθ' y
        have hgm : (M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) ^ (1 / ρ) *
            M.density θ' y ^ ((ρ - 1) / ρ) = M.density θ y := by
          rw [Real.mul_rpow (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hq.le _),
            ← Real.rpow_mul hp.le, ← Real.rpow_mul hq.le, mul_one_div_cancel hρ_pos.ne',
            Real.rpow_one, mul_assoc, ← Real.rpow_add hq]
          have hexp : (1 - ρ) * (1 / ρ) + (ρ - 1) / ρ = 0 := by field_simp [hρ_pos.ne']; ring
          rw [hexp, Real.rpow_zero, mul_one]
        calc M.density θ y
          _ = (M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) ^ (1 / ρ) *
              M.density θ' y ^ ((ρ - 1) / ρ) := hgm.symm
          _ ≤ (1 / ρ) * (M.density θ y ^ ρ * M.density θ' y ^ (1 - ρ)) +
              ((ρ - 1) / ρ) * M.density θ' y :=
            Real.geom_mean_le_arith_mean2_weighted hw1 hw2
              (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hq.le _)) hq.le hw_sum
      have hmono := integral_mono (M.integrable_density θ hθ) hint_rhs hpt
      rw [M.integral_density θ hθ,
        integral_add (hint_pow.const_mul (1 / ρ))
          ((M.integrable_density θ' hθ').const_mul ((ρ - 1) / ρ)),
        integral_const_mul, integral_const_mul, M.integral_density θ' hθ',
        ← powerIntegral_def] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hρ_pos.le
      have hrhs_simp : ρ * ((1 / ρ) * powerIntegral M ρ (1 - ρ) θ θ' + (ρ - 1) / ρ * 1) =
          powerIntegral M ρ (1 - ρ) θ θ' + (ρ - 1) := by
        field_simp [hρ_pos.ne']
      linarith
    have hlog : 0 ≤ Real.log (powerIntegral M ρ (1 - ρ) θ θ') := Real.log_nonneg hge
    exact mul_nonneg (div_nonneg zero_le_one (by linarith)) hlog

/-- Smoothness (`C^3`) of `(θ, θ') ↦ renyiDivergence M ρ θ θ'` on `M.domain ×ˢ M.domain`. -/
theorem contDiffOn_renyiDivergence {ρ : ℝ} (hdom : HasLocalPowerDominant M ρ (1 - ρ)) :
    ContDiffOn ℝ (3 : ℕ) (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      renyiDivergence M ρ q.1 q.2) ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  refine contDiffOn_const.mul ((M.contDiffOn_integral_power hdom).log ?_)
  intro q hq
  exact (powerIntegral_pos M hdom hq.1 hq.2).ne'

/-! ### Eguchi Metric and Dual Connections of Rényi's $\rho$-Geometry -/

private lemma bivPartialRight_renyiDivergence {ρ : ℝ}
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ (M.domain : Set _) ×ˢ (M.domain : Set _)) (j : Fin n) :
    bivPartialRight j (fun r ↦ renyiDivergence M ρ r.1 r.2) q =
      (1 / (ρ - 1)) * (bivPartialRight j (fun r ↦ powerIntegral M ρ (1 - ρ) r.1 r.2) q /
        powerIntegral M ρ (1 - ρ) q.1 q.2) := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hcd := M.contDiffOn_integral_power hdom
  have hd : DifferentiableAt ℝ
      (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        powerIntegral M ρ (1 - ρ) r.1 r.2) q :=
    ((hcd.differentiableOn (by simp)) q hq).differentiableAt (hU2.mem_nhds hq)
  have hpos : powerIntegral M ρ (1 - ρ) q.1 q.2 ≠ 0 :=
    (powerIntegral_pos M hdom hq.1 hq.2).ne'
  rw [bivPartialRight_def, bivPartialRight_def]
  change (fderiv ℝ (fun r ↦ (1 / (ρ - 1)) *
    Real.log (powerIntegral M ρ (1 - ρ) r.1 r.2)) q) (0, coordVec j) = _
  rw [fderiv_const_mul_apply (hd.log hpos) (1 / (ρ - 1)),
    DFunLike.congr_fun (hd.hasFDerivAt.log hpos).fderiv (0, coordVec j),
    smul_apply, smul_eq_mul, inv_mul_eq_div]

private lemma deriv_div_self_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g U) (hg0 : ∀ x ∈ U, g x ≠ 0)
    {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun y ↦ f y / g y) x v =
      (fderiv ℝ f x v * g x - f x * fderiv ℝ g x v) / (g x) ^ 2 := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by ext y; exact div_eq_mul_inv _ _
  have hfx : DifferentiableAt ℝ f x := (hf x hx).differentiableAt (hU.mem_nhds hx)
  have hgx : DifferentiableAt ℝ g x := (hg x hx).differentiableAt (hU.mem_nhds hx)
  have hinv := (hasFDerivAt_inv (hg0 x hx)).comp x hgx.hasFDerivAt
  have hfd := hfx.hasFDerivAt.mul hinv
  have hval := DFunLike.congr_fun hfd.fderiv v
  rw [heq]
  change fderiv ℝ (f * (Inv.inv ∘ g)) x v = _
  rw [hval]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  field_simp [hg0 x hx]
  ring

private lemma diffOn_div_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (_hU : IsOpen U) {f g : E → ℝ}
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g U) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    DifferentiableOn ℝ (fun y ↦ f y / g y) U := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by ext y; exact div_eq_mul_inv _ _
  rw [heq]
  exact hf.mul (hg.inv hg0)

private abbrev renyiDomainSq :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (M.domain : Set _) ×ˢ (M.domain : Set _)

private lemma bivPowerIntegral_props {ρ : ℝ} (hdom : HasLocalPowerDominant M ρ (1 - ρ)) :
    let U2 := renyiDomainSq M
    let I : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun r ↦ powerIntegral M ρ (1 - ρ) r.1 r.2
    IsOpen U2 ∧ ContDiffOn ℝ (2 + 1 : ℕ) I U2 ∧ DifferentiableOn ℝ I U2 ∧
      ∀ r ∈ U2, I r ≠ 0 := by
  refine ⟨M.domain.isOpen.prod M.domain.isOpen, M.contDiffOn_integral_power hdom,
    (M.contDiffOn_integral_power hdom).differentiableOn (by simp),
    fun r hr ↦ (powerIntegral_pos M hdom hr.1 hr.2).ne'⟩

/-- **Eguchi metric of Rényi's $\rho$-divergence**:
`{}^{(\rho)} g_{ij}(\theta) = \rho \cdot {}^{\mathrm{F}} g_{ij}(\theta)`. -/
theorem eguchiMetricMatrix_renyiDivergence {ρ : ℝ} (hρ : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    eguchiMetricMatrix (fun q ↦ renyiDivergence M ρ q.1 q.2) θ = ρ • M.fisherMatrix θ := by
  let U2 := renyiDomainSq M
  let I : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r ↦ powerIntegral M ρ (1 - ρ) r.1 r.2
  obtain ⟨hU2, hcd, hI_diff, hI_ne⟩ := bivPowerIntegral_props M hdom
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  let dRj := bivPartialRight j I
  have hdRj_cd : ContDiffOn ℝ (2 : ℕ) dRj U2 := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd j
  have hdRj_diff : DifferentiableOn ℝ dRj U2 := hdRj_cd.differentiableOn (by simp)
  have hev : bivPartialRight j (fun q ↦ renyiDivergence M ρ q.1 q.2) =ᶠ[𝓝 (θ, θ)]
      fun q ↦ (1 / (ρ - 1)) * (dRj q / I q) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    exact bivPartialRight_renyiDivergence M hdom hq j
  have hdiv_diff : DifferentiableAt ℝ (fun q ↦ dRj q / I q) (θ, θ) :=
    (diffOn_div_on_open hU2 hdRj_diff hI_diff hI_ne (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiMetricMatrix_apply, bivPartialLeft_def, hev.fderiv_eq,
    fderiv_const_mul_apply hdiv_diff (1 / (ρ - 1)),
    deriv_div_self_on_open hU2 hdRj_diff hI_diff hI_ne ⟨hθ, hθ⟩ (coordVec i, 0)]
  have hdiag := powerIntegral_diag_partials M (by ring) hdom hθ i i j
  have hI0 : I (θ, θ) = 1 := powerIntegral_diag_eq_one M (by ring) hθ
  have hL0 : fderiv ℝ I (θ, θ) (coordVec i, 0) = 0 := by
    rw [← bivPartialLeft_def]; exact hdiag.1
  have hR0 : dRj (θ, θ) = 0 := hdiag.2.1
  have hLR : fderiv ℝ dRj (θ, θ) (coordVec i, 0) =
      ρ * (1 - ρ) * M.fisherMatrix θ i j := by
    rw [← bivPartialLeft_def]; exact hdiag.2.2.1
  change -(1 / (ρ - 1) *
    ((fderiv ℝ dRj (θ, θ) (coordVec i, 0) * I (θ, θ) -
      dRj (θ, θ) * fderiv ℝ I (θ, θ) (coordVec i, 0)) / I (θ, θ) ^ 2)) = _
  rw [hI0, hL0, hR0, hLR]
  have hden : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  field_simp [hden]
  ring

/-- **Eguchi primal connection of Rényi's $\rho$-divergence**:
`{}^{(\rho)} \Gamma_{ijk}(\theta) = \rho \cdot {}^{(e)}\Gamma_{ijk}(\theta) + \rho^2 \cdot
C_{ijk}(\theta)`. -/
theorem eguchiPrimalChristoffel1_renyiDivergence {ρ : ℝ} (hρ : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k =
      ρ * M.expChristoffel1 θ i j k + ρ ^ 2 * M.amariChentsov1 θ i j k := by
  let U2 := renyiDomainSq M
  let I : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r ↦ powerIntegral M ρ (1 - ρ) r.1 r.2
  obtain ⟨hU2, hcd, hI_diff, hI_ne⟩ := bivPowerIntegral_props M hdom
  let dRk := bivPartialRight k I
  have hdRk_cd : ContDiffOn ℝ (2 : ℕ) dRk U2 := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd k
  have hdRk_diff : DifferentiableOn ℝ dRk U2 := hdRk_cd.differentiableOn (by simp)
  let N1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ bivPartialLeft j dRk q * I q - dRk q * bivPartialLeft j I q
  let D1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (I q) ^ 2
  have hdLdRk_cd : ContDiffOn ℝ (1 : ℕ) (bivPartialLeft j dRk) U2 :=
    contDiffOn_bivPartialLeft (m := (1 : ℕ)) hU2 hdRk_cd j
  have hdLI_cd : ContDiffOn ℝ (2 : ℕ) (bivPartialLeft j I) U2 :=
    contDiffOn_bivPartialLeft (m := (2 : ℕ)) hU2 hcd j
  have hN1_diff : DifferentiableOn ℝ N1 U2 :=
    ((hdLdRk_cd.differentiableOn (by simp)).mul hI_diff).sub
      (hdRk_diff.mul (hdLI_cd.differentiableOn (by simp)))
  have hD1_diff : DifferentiableOn ℝ D1 U2 := hI_diff.pow 2
  have hD1_ne : ∀ r ∈ U2, D1 r ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hI_ne r hr)
  have hev_lr : bivPartialLeft j (bivPartialRight k (fun q ↦ renyiDivergence M ρ q.1 q.2)) =ᶠ[
      𝓝 (θ, θ)] fun q ↦ (1 / (ρ - 1)) * (N1 q / D1 q) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hev_r : bivPartialRight k (fun r ↦ renyiDivergence M ρ r.1 r.2) =ᶠ[𝓝 q]
        fun r ↦ (1 / (ρ - 1)) * (dRk r / I r) := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      exact bivPartialRight_renyiDivergence M hdom hr k
    have hdiv_diff : DifferentiableAt ℝ (fun r ↦ dRk r / I r) q :=
      (diffOn_div_on_open hU2 hdRk_diff hI_diff hI_ne q hq).differentiableAt (hU2.mem_nhds hq)
    rw [bivPartialLeft_def, hev_r.fderiv_eq, fderiv_const_mul_apply hdiv_diff (1 / (ρ - 1)),
      deriv_div_self_on_open hU2 hdRk_diff hI_diff hI_ne hq (coordVec j, 0)]
    dsimp only [N1, D1]
    rw [bivPartialLeft_def, bivPartialLeft_def]
  have hq_diff : DifferentiableAt ℝ (fun q ↦ N1 q / D1 q) (θ, θ) :=
    (diffOn_div_on_open hU2 hN1_diff hD1_diff hD1_ne (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiPrimalChristoffel1_def, bivPartialLeft_def, hev_lr.fderiv_eq,
    fderiv_const_mul_apply hq_diff (1 / (ρ - 1)),
    deriv_div_self_on_open hU2 hN1_diff hD1_diff hD1_ne ⟨hθ, hθ⟩ (coordVec i, 0)]
  have hdiag := powerIntegral_diag_partials M (by ring) hdom hθ i j k
  have hI0 : I (θ, θ) = 1 := powerIntegral_diag_eq_one M (by ring) hθ
  have hD0 : D1 (θ, θ) = 1 := by dsimp only [D1]; rw [hI0, one_pow]
  have hRk0 : dRk (θ, θ) = 0 := hdiag.2.1
  have hLj0 : bivPartialLeft j I (θ, θ) = 0 :=
    (powerIntegral_diag_partials M (by ring) hdom hθ j j k).1
  have hLi0 : fderiv ℝ I (θ, θ) (coordVec i, 0) = 0 := by
    rw [← bivPartialLeft_def]; exact hdiag.1
  have hfd_D1 : fderiv ℝ D1 (θ, θ) (coordVec i, 0) = 0 := by
    have hfd :=
      ((hI_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt.pow 2
    have hval := DFunLike.congr_fun hfd.fderiv (coordVec i, 0)
    change fderiv ℝ (fun x ↦ I x ^ 2) (θ, θ) (coordVec i, 0) = _
    rw [hval, smul_apply, smul_eq_mul, hLi0, mul_zero]
  have hfd_N1 : fderiv ℝ N1 (θ, θ) (coordVec i, 0) =
      fderiv ℝ (bivPartialLeft j dRk) (θ, θ) (coordVec i, 0) := by
    have hfd1 := ((hdLdRk_cd.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩) |>.hasFDerivAt.mul
      ((hI_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt
    have hfd2 := ((hdRk_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt.mul
      (((hdLI_cd.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
        (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt
    have hval := DFunLike.congr_fun (hfd1.sub hfd2).fderiv (coordVec i, 0)
    change fderiv ℝ ((bivPartialLeft j dRk * I) - (dRk * bivPartialLeft j I)) (θ, θ)
      (coordVec i, 0) = _
    rw [hval]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    change bivPartialLeft j dRk (θ, θ) * _ + I (θ, θ) * _ -
      (dRk (θ, θ) * _ + bivPartialLeft j I (θ, θ) * _) = _
    rw [hI0, hRk0, hLj0, hLi0]
    ring
  rw [hD0, hfd_D1, hfd_N1, ← bivPartialLeft_def, hdiag.2.2.2.1]
  have hden : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  field_simp [hden]
  ring

/-- **Eguchi dual connection of Rényi's $\rho$-divergence**:
`{}^{(\rho^*)} \Gamma_{ijk}(\theta) = \rho \cdot {}^{(e)}\Gamma_{ijk}(\theta) + \rho(1 - \rho)
\cdot C_{ijk}(\theta)`. -/
theorem eguchiDualChristoffel1_renyiDivergence {ρ : ℝ} (hρ : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiDualChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k =
      ρ * M.expChristoffel1 θ i j k + ρ * (1 - ρ) * M.amariChentsov1 θ i j k := by
  let U2 := renyiDomainSq M
  let I : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r ↦ powerIntegral M ρ (1 - ρ) r.1 r.2
  obtain ⟨hU2, hcd, hI_diff, hI_ne⟩ := bivPowerIntegral_props M hdom
  let dRj := bivPartialRight j I
  have hdRj_cd : ContDiffOn ℝ (2 : ℕ) dRj U2 := contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd j
  have hdRj_diff : DifferentiableOn ℝ dRj U2 := hdRj_cd.differentiableOn (by simp)
  let N2 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ bivPartialRight i dRj q * I q - dRj q * bivPartialRight i I q
  let D2 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (I q) ^ 2
  have hdRdRj_cd : ContDiffOn ℝ (1 : ℕ) (bivPartialRight i dRj) U2 :=
    contDiffOn_bivPartialRight (m := (1 : ℕ)) hU2 hdRj_cd i
  have hdRI_cd : ContDiffOn ℝ (2 : ℕ) (bivPartialRight i I) U2 :=
    contDiffOn_bivPartialRight (m := (2 : ℕ)) hU2 hcd i
  have hN2_diff : DifferentiableOn ℝ N2 U2 :=
    ((hdRdRj_cd.differentiableOn (by simp)).mul hI_diff).sub
      (hdRj_diff.mul (hdRI_cd.differentiableOn (by simp)))
  have hD2_diff : DifferentiableOn ℝ D2 U2 := hI_diff.pow 2
  have hD2_ne : ∀ r ∈ U2, D2 r ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hI_ne r hr)
  have hev_rr : bivPartialRight i (bivPartialRight j (fun q ↦ renyiDivergence M ρ q.1 q.2)) =ᶠ[
      𝓝 (θ, θ)] fun q ↦ (1 / (ρ - 1)) * (N2 q / D2 q) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hev_r : bivPartialRight j (fun r ↦ renyiDivergence M ρ r.1 r.2) =ᶠ[𝓝 q]
        fun r ↦ (1 / (ρ - 1)) * (dRj r / I r) := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      exact bivPartialRight_renyiDivergence M hdom hr j
    have hdiv_diff : DifferentiableAt ℝ (fun r ↦ dRj r / I r) q :=
      (diffOn_div_on_open hU2 hdRj_diff hI_diff hI_ne q hq).differentiableAt (hU2.mem_nhds hq)
    rw [bivPartialRight_def, hev_r.fderiv_eq, fderiv_const_mul_apply hdiv_diff (1 / (ρ - 1)),
      deriv_div_self_on_open hU2 hdRj_diff hI_diff hI_ne hq (0, coordVec i)]
    dsimp only [N2, D2]
    rw [bivPartialRight_def, bivPartialRight_def]
  have hq_diff : DifferentiableAt ℝ (fun q ↦ N2 q / D2 q) (θ, θ) :=
    (diffOn_div_on_open hU2 hN2_diff hD2_diff hD2_ne (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  rw [eguchiDualChristoffel1_def, bivPartialLeft_def, hev_rr.fderiv_eq,
    fderiv_const_mul_apply hq_diff (1 / (ρ - 1)),
    deriv_div_self_on_open hU2 hN2_diff hD2_diff hD2_ne ⟨hθ, hθ⟩ (coordVec k, 0)]
  have hdiag := powerIntegral_diag_partials M (by ring) hdom hθ i j k
  have hI0 : I (θ, θ) = 1 := powerIntegral_diag_eq_one M (by ring) hθ
  have hD0 : D2 (θ, θ) = 1 := by dsimp only [D2]; rw [hI0, one_pow]
  have hRj0 : dRj (θ, θ) = 0 :=
    (powerIntegral_diag_partials M (by ring) hdom hθ i j j).2.1
  have hRi0 : bivPartialRight i I (θ, θ) = 0 :=
    (powerIntegral_diag_partials M (by ring) hdom hθ i j i).2.1
  have hLk0 : fderiv ℝ I (θ, θ) (coordVec k, 0) = 0 := by
    rw [← bivPartialLeft_def]; exact (powerIntegral_diag_partials M (by ring) hdom hθ k j i).1
  have hfd_D2 : fderiv ℝ D2 (θ, θ) (coordVec k, 0) = 0 := by
    have hfd :=
      ((hI_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt.pow 2
    have hval := DFunLike.congr_fun hfd.fderiv (coordVec k, 0)
    change fderiv ℝ (fun x ↦ I x ^ 2) (θ, θ) (coordVec k, 0) = _
    rw [hval, smul_apply, smul_eq_mul, hLk0, mul_zero]
  have hfd_N2 : fderiv ℝ N2 (θ, θ) (coordVec k, 0) =
      fderiv ℝ (bivPartialRight i dRj) (θ, θ) (coordVec k, 0) := by
    have hfd1 := ((hdRdRj_cd.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩) |>.hasFDerivAt.mul
      ((hI_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt
    have hfd2 := ((hdRj_diff (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt.mul
      (((hdRI_cd.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
        (hU2.mem_nhds ⟨hθ, hθ⟩)).hasFDerivAt
    have hval := DFunLike.congr_fun (hfd1.sub hfd2).fderiv (coordVec k, 0)
    change fderiv ℝ ((bivPartialRight i dRj * I) - (dRj * bivPartialRight i I)) (θ, θ)
      (coordVec k, 0) = _
    rw [hval]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    change bivPartialRight i dRj (θ, θ) * _ + I (θ, θ) * _ -
      (dRj (θ, θ) * _ + bivPartialRight i I (θ, θ) * _) = _
    rw [hI0, hRj0, hRi0, hLk0]
    ring
  rw [hD0, hfd_D2, hfd_N2, ← bivPartialLeft_def, hdiag.2.2.2.2]
  have hden : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  field_simp [hden]
  ring

private lemma inv_smul_fisherMatrix {ρ : ℝ} (hρ0 : ρ ≠ 0)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    (ρ • M.fisherMatrix θ)⁻¹ = ρ⁻¹ • (M.fisherMatrix θ)⁻¹ := by
  have hpos := M.fisherMatrix_posDef hθ
  have hunit : IsUnit (M.fisherMatrix θ).det := hpos.det_pos.ne'.isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ0, one_smul,
    Matrix.mul_nonsing_inv _ hunit]

/-- Second-kind Eguchi primal Christoffel symbols of Rényi's $\rho$-divergence:
`{}^{(\rho)} \Gamma^k_{ij}(\theta) = {}^{(e)}\Gamma^k_{ij}(\theta) + \rho \cdot C^k_{ij}(\theta)`.
-/
theorem eguchiPrimalChristoffel2_renyiDivergence {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k =
      M.expChristoffel2 θ k i j + ρ * M.amariChentsov2 θ k i j := by
  simp only [eguchiPrimalChristoffel2_def, RegularStatisticalModel.expChristoffel2_apply,
    RegularStatisticalModel.amariChentsov2_apply, raiseChristoffel_def,
    eguchiMetricMatrix_renyiDivergence M hρ1 hdom hθ,
    eguchiPrimalChristoffel1_renyiDivergence M hρ1 hdom hθ,
    inv_smul_fisherMatrix M hρ0 hθ, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp [hρ0]

/-- Second-kind Eguchi dual Christoffel symbols of Rényi's $\rho$-divergence:
`{}^{(\rho^*)} \Gamma^k_{ij}(\theta) = {}^{(e)}\Gamma^k_{ij}(\theta) + (1 - \rho) \cdot
C^k_{ij}(\theta)`. -/
theorem eguchiDualChristoffel2_renyiDivergence {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k =
      M.expChristoffel2 θ k i j + (1 - ρ) * M.amariChentsov2 θ k i j := by
  simp only [eguchiDualChristoffel2_def, RegularStatisticalModel.expChristoffel2_apply,
    RegularStatisticalModel.amariChentsov2_apply, raiseChristoffel_def,
    eguchiMetricMatrix_renyiDivergence M hρ1 hdom hθ,
    eguchiDualChristoffel1_renyiDivergence M hρ1 hdom hθ,
    inv_smul_fisherMatrix M hρ0 hθ, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp [hρ0]

/-- Connection-level Rényi primal connection: `{}^{(\rho)}\nabla = {}^{(e)}\nabla + \rho C`. -/
theorem renyiPrimalConnection_eq {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ)) :
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) =
      openChristoffelConnection M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + ρ * M.amariChentsov2 θ k i j) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiPrimalChristoffel2_renyiDivergence M hρ0 hρ1 hdom x.2]

/-- Connection-level Rényi dual connection: `{}^{(\rho^*)}\nabla = {}^{(e)}\nabla + (1 - \rho)
C`. -/
theorem renyiDualConnection_eq {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ)) :
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) =
      openChristoffelConnection M.domain
        (fun θ i j k ↦ M.expChristoffel2 θ k i j + (1 - ρ) * M.amariChentsov2 θ k i j) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiDualChristoffel2_renyiDivergence M hρ0 hρ1 hdom x.2]

private lemma leviCivitaChristoffel2_fisherMatrix_eq
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    leviCivitaChristoffel2 M.fisherMatrix θ i j k =
      M.expChristoffel2 θ k i j + (1 / 2 : ℝ) * M.amariChentsov2 θ k i j := by
  simp only [leviCivitaChristoffel2_def, raiseChristoffel_def,
    RegularStatisticalModel.expChristoffel2_apply, RegularStatisticalModel.amariChentsov2_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(kl_leviCivita_midpoint M hθ i j l).2.2]; ring

private lemma renyi_openChristoffelConnection_affine (U : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ Γ₁ Γ₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (a b : ℝ) (hab : a + b = 1)
    (hΓ : ∀ θ ∈ U, ∀ i j k, Γ θ i j k = a * Γ₁ θ i j k + b * Γ₂ θ i j k)
    (Y : Π x : U, TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x)
    (x : U) (v : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x) :
    openChristoffelConnection U Γ Y x v =
      a • openChristoffelConnection U Γ₁ Y x v + b • openChristoffelConnection U Γ₂ Y x v := by
  apply (openTangentEquiv x).injective
  ext k
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, openTangentEquiv_openChristoffelConnection,
    openTangentEquiv_openChristoffelConnection, openTangentEquiv_openChristoffelConnection]
  have hsum : ∑ i', ∑ j', ((openTangentEquiv x) v).ofLp i' * ((openTangentEquiv x) (Y x)).ofLp j' *
        Γ x i' j' k =
      a * ∑ i', ∑ j', ((openTangentEquiv x) v).ofLp i' * ((openTangentEquiv x) (Y x)).ofLp j' *
        Γ₁ x i' j' k +
      b * ∑ i', ∑ j', ((openTangentEquiv x) v).ofLp i' * ((openTangentEquiv x) (Y x)).ofLp j' *
        Γ₂ x i' j' k := by
    simp only [hΓ x x.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
  linear_combination
    (fderiv ℝ (fun z ↦ (extendOpenVecField Y z).ofLp k) ↑x) ((openTangentEquiv x) v) * hab.symm +
    hsum

/-- Alternative formulations of `{}^{(\rho)}\nabla`:
`{}^{(\rho)}\nabla = (1 - \rho){}^{(e)}\nabla + \rho{}^{(m)}\nabla = 2\rho{}^{\mathrm{LC}}\nabla +
(1 - 2\rho){}^{(e)}\nabla = 2(1 - \rho){}^{\mathrm{LC}}\nabla - (1 - 2\rho){}^{(m)}\nabla`. -/
theorem renyiPrimalConnection_alt_forms {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    (Y : Π x : M.domain,
      TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x)
    (x : M.domain)
    (v : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x) :
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      (1 - ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.expChristoffel2 θ k i j) Y x v +
        ρ • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.mixChristoffel2 θ k i j) Y x v ∧
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      (2 * ρ) • openChristoffelConnection M.domain
          (leviCivitaChristoffel2 M.fisherMatrix) Y x v +
        (1 - 2 * ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.expChristoffel2 θ k i j) Y x v ∧
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      (2 * (1 - ρ)) • openChristoffelConnection M.domain
          (leviCivitaChristoffel2 M.fisherMatrix) Y x v -
        (1 - 2 * ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.mixChristoffel2 θ k i j) Y x v := by
  have hmix : ∀ (z : EuclideanSpace ℝ (Fin n)) (a b c : Fin n),
      M.mixChristoffel2 z a b c = M.expChristoffel2 z a b c + M.amariChentsov2 z a b c :=
    fun z a b c ↦ by linarith [M.mixChristoffel2_sub_expChristoffel2 z a b c]
  refine ⟨?_, ?_, ?_⟩
  · exact renyi_openChristoffelConnection_affine M.domain _ _ _ (1 - ρ) ρ (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiPrimalChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ, hmix]; ring) Y x v
  · exact renyi_openChristoffelConnection_affine M.domain _ _ _ (2 * ρ) (1 - 2 * ρ) (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiPrimalChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ,
          leviCivitaChristoffel2_fisherMatrix_eq M hθ]; ring) Y x v
  · rw [sub_eq_add_neg, ← neg_smul]
    exact renyi_openChristoffelConnection_affine M.domain _ _ _
      (2 * (1 - ρ)) (-(1 - 2 * ρ)) (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiPrimalChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ,
          leviCivitaChristoffel2_fisherMatrix_eq M hθ, hmix]; ring) Y x v

/-- Alternative formulations of `{}^{(\rho^*)}\nabla`:
`{}^{(\rho^*)}\nabla = \rho{}^{(e)}\nabla + (1 - \rho){}^{(m)}\nabla = 2\rho{}^{\mathrm{LC}}\nabla
+ (1 - 2\rho){}^{(m)}\nabla = 2(1 - \rho){}^{\mathrm{LC}}\nabla - (1 - 2\rho){}^{(e)}\nabla`. -/
theorem renyiDualConnection_alt_forms {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    (Y : Π x : M.domain,
      TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x)
    (x : M.domain)
    (v : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x) :
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      ρ • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.expChristoffel2 θ k i j) Y x v +
        (1 - ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.mixChristoffel2 θ k i j) Y x v ∧
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      (2 * ρ) • openChristoffelConnection M.domain
          (leviCivitaChristoffel2 M.fisherMatrix) Y x v +
        (1 - 2 * ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.mixChristoffel2 θ k i j) Y x v ∧
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) Y x v =
      (2 * (1 - ρ)) • openChristoffelConnection M.domain
          (leviCivitaChristoffel2 M.fisherMatrix) Y x v -
        (1 - 2 * ρ) • openChristoffelConnection M.domain
          (fun θ i j k ↦ M.expChristoffel2 θ k i j) Y x v := by
  have hmix : ∀ (z : EuclideanSpace ℝ (Fin n)) (a b c : Fin n),
      M.mixChristoffel2 z a b c = M.expChristoffel2 z a b c + M.amariChentsov2 z a b c :=
    fun z a b c ↦ by linarith [M.mixChristoffel2_sub_expChristoffel2 z a b c]
  refine ⟨?_, ?_, ?_⟩
  · exact renyi_openChristoffelConnection_affine M.domain _ _ _ ρ (1 - ρ) (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiDualChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ, hmix]; ring) Y x v
  · exact renyi_openChristoffelConnection_affine M.domain _ _ _ (2 * ρ) (1 - 2 * ρ) (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiDualChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ,
          leviCivitaChristoffel2_fisherMatrix_eq M hθ, hmix]; ring) Y x v
  · rw [sub_eq_add_neg, ← neg_smul]
    exact renyi_openChristoffelConnection_affine M.domain _ _ _
      (2 * (1 - ρ)) (-(1 - 2 * ρ)) (by ring)
      (fun θ hθ i' j' k ↦ by
        rw [eguchiDualChristoffel2_renyiDivergence M hρ0 hρ1 hdom hθ,
          leviCivitaChristoffel2_fisherMatrix_eq M hθ]; ring) Y x v

/-- **Dual metric compatibility of the Rényi connections**: `{}^{(\rho)}\nabla` and
`{}^{(\rho^*)}\nabla` are
conjugate connections with respect to the Rényi metric `{}^{(\rho)} g = \rho {}^{\mathrm{F}} g`
for every `\rho > 0`, `\rho \neq 1`. -/
theorem areConjugateConnections_renyiConnections {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ)) :
    let gRho := openMatrixRiemannianMetric M.domain (fun θ ↦ ρ • M.fisherMatrix θ)
      (fun i j ↦ contDiffOn_const.mul
        (contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix i) j))
      (fun _ hθ ↦ (M.fisherMatrix_posDef hθ).smul hρ_pos)
    gRho.toNondegenerateMetric.AreConjugateConnections
      (openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)))
      (openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2))) := by
  intro gRho
  have h1 : openChristoffelConnection M.domain
      (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) =
      openChristoffelConnection M.domain
        (raiseChristoffel (fun θ ↦ ρ • M.fisherMatrix θ)
          (eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2))) := by
    ext Y x v
    apply (openTangentEquiv x).injective
    ext k
    simp only [openTangentEquiv_openChristoffelConnection,
      eguchiPrimalChristoffel2_renyiDivergence M hρ_pos.ne' hρ1 hdom x.2,
      raiseChristoffel_def, eguchiPrimalChristoffel1_renyiDivergence M hρ1 hdom x.2,
      inv_smul_fisherMatrix M hρ_pos.ne' x.2, Matrix.smul_apply, smul_eq_mul,
      RegularStatisticalModel.expChristoffel2_apply, RegularStatisticalModel.amariChentsov2_apply]
    congr 1
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by field_simp [hρ_pos.ne']
  have h2 : openChristoffelConnection M.domain
      (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) =
      openChristoffelConnection M.domain
        (raiseChristoffel (fun θ ↦ ρ • M.fisherMatrix θ)
          (eguchiDualChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2))) := by
    ext Y x v
    apply (openTangentEquiv x).injective
    ext k
    simp only [openTangentEquiv_openChristoffelConnection,
      eguchiDualChristoffel2_renyiDivergence M hρ_pos.ne' hρ1 hdom x.2,
      raiseChristoffel_def, eguchiDualChristoffel1_renyiDivergence M hρ1 hdom x.2,
      inv_smul_fisherMatrix M hρ_pos.ne' x.2, Matrix.smul_apply, smul_eq_mul,
      RegularStatisticalModel.expChristoffel2_apply, RegularStatisticalModel.amariChentsov2_apply]
    congr 1
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by field_simp [hρ_pos.ne']
  rw [h1, h2, areConjugateConnections_openChristoffelConnection_iff]
  intro x hx i j k
  simp only [Matrix.smul_apply, smul_eq_mul,
    eguchiPrimalChristoffel1_renyiDivergence M hρ1 hdom hx,
    eguchiDualChristoffel1_renyiDivergence M hρ1 hdom hx]
  have hf := M.fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1 hx i j k
  rw [← coordVec_def, ← coordPartial_def] at hf
  have hm := M.mixChristoffel1_apply x i j k
  have hc := M.amariChentsov1_swap23 x i j k
  have hcd_jk : ContDiffOn ℝ ∞ (fun z ↦ M.fisherMatrix z j k) M.domain :=
    contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix j) k
  rw [coordPartial_def, fderiv_const_mul_apply
    ((hcd_jk.differentiableOn (by simp) x hx).differentiableAt
      (M.domain.isOpen.mem_nhds hx)) ρ, ← coordPartial_def, hf, hm, hc]
  ring

/-! ### KL Limit $\rho \to 1$, Parameter Asymmetry, Coordinate Rescaling, and Bhattacharyya -/

/-- **Kullback–Leibler limit as `\rho \to 1`**:
`\lim_{\rho \to 1} D_\rho[\theta : \theta'] = D_{\mathrm{KL}}[\theta : \theta']`. -/
theorem tendsto_renyiDivergence_one
    (hdom : ∀ᶠ ρ in 𝓝[≠] (1 : ℝ), HasLocalPowerDominant M ρ (1 - ρ))
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    Tendsto (fun ρ : ℝ ↦ renyiDivergence M ρ θ θ') (𝓝[≠] (1 : ℝ))
      (𝓝 (klDivergence M θ θ')) := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdom
  obtain ⟨δ, hδ, hdom_punct⟩ := hdom
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let c : ℝ := r / 2
  have hc_pos : 0 < c := half_pos hr
  have hsub : Metric.ball (1 : ℝ) c ⊆ Metric.ball (1 : ℝ) δ :=
    Metric.ball_subset_ball (by dsimp only [c, r]; linarith)
  let t₁ : ℝ := 1 - r
  let t₂ : ℝ := 1 + r
  have ht₁_ne : t₁ ≠ 1 := by dsimp only [t₁]; linarith
  have ht₂_ne : t₂ ≠ 1 := by dsimp only [t₂]; linarith
  have ht₁_mem : t₁ ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : t₁ - 1 = -r := by dsimp only [t₁]; ring
    rw [this, abs_neg, abs_of_pos hr]; dsimp only [r]; linarith
  have ht₂_mem : t₂ ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : t₂ - 1 = r := by dsimp only [t₂]; ring
    rw [this, abs_of_pos hr]; dsimp only [r]; linarith
  let B : Y → ℝ := fun y ↦
    (2 / c) * (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
      M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂))
  have hB_int : Integrable B μ := by
    refine ((M.integrable_power_of_hasLocalPowerDominant (hdom_punct ht₁_mem ht₁_ne) hθ hθ').add
      (M.integrable_power_of_hasLocalPowerDominant (hdom_punct ht₂_mem ht₂_ne) hθ hθ')).const_mul
      (2 / c)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t y ↦ M.density θ y ^ t * M.density θ' y ^ (1 - t))
    (F' := fun t y ↦ (M.density θ y ^ t * M.density θ' y ^ (1 - t)) *
      Real.log (M.density θ y / M.density θ' y))
    (bound := B)
    (x₀ := (1 : ℝ)) (s := Metric.ball (1 : ℝ) c) (Metric.ball_mem_nhds 1 hc_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds 1 hc_pos] with t ht
      by_cases ht1 : t = 1
      · subst ht1
        have heq : (fun y ↦ M.density θ y ^ (1 : ℝ) * M.density θ' y ^ ((1 : ℝ) - 1)) =
            M.density θ := by
          ext y; rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
        rw [heq]
        exact M.aesm_density θ hθ
      · exact (M.integrable_power_of_hasLocalPowerDominant (hdom_punct (hsub ht) ht1)
          hθ hθ').aestronglyMeasurable)
    ?h_int ?h_meas ?h_bound hB_int ?h_pt
  · have hI1 : powerIntegral M 1 (1 - 1) θ θ' = 1 := by
      rw [powerIntegral_def]
      have heq : (fun y ↦ M.density θ y ^ (1 : ℝ) * M.density θ' y ^ ((1 : ℝ) - 1)) =
          M.density θ := by
        ext y; rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
      rw [heq, M.integral_density θ hθ]
    have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (powerIntegral M t (1 - t) θ θ'))
        (klDivergence M θ θ') 1 := by
      have h1' : HasDerivAt (fun t : ℝ ↦ powerIntegral M t (1 - t) θ θ')
          (klDivergence M θ θ') 1 := by
        have hfun : (fun t : ℝ ↦ powerIntegral M t (1 - t) θ θ') =
            fun t ↦ ∫ y, M.density θ y ^ t * M.density θ' y ^ (1 - t) ∂μ := rfl
        rw [hfun]
        convert hderiv.2 using 1
        rw [klDivergence_def]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
      have hpos1 : powerIntegral M 1 (1 - 1) θ θ' ≠ 0 := by rw [hI1]; exact one_ne_zero
      have hlog1 := h1'.log hpos1
      have hval1 : klDivergence M θ θ' / powerIntegral M 1 (1 - 1) θ θ' =
          klDivergence M θ θ' := by rw [hI1, div_one]
      rw [hval1] at hlog1
      exact hlog1
    have hsl := hlog_deriv.tendsto_slope_zero
    have hsub_tendsto : Tendsto (fun ρ : ℝ ↦ ρ - 1) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hρ ↦ sub_ne_zero.mpr hρ⟩
      have hc : ContinuousAt (fun ρ : ℝ ↦ ρ - 1) (1 : ℝ) := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun ρ : ℝ ↦ Real.log (powerIntegral M ρ (1 - ρ) θ θ') / (ρ - 1))
        (𝓝[≠] (1 : ℝ)) (𝓝 (klDivergence M θ θ')) := by
      have hcomp := hsl.comp hsub_tendsto
      refine hcomp.congr fun ρ ↦ ?_
      simp only [Function.comp_apply, hI1, Real.log_one, sub_zero, add_sub_cancel,
        smul_eq_mul, inv_mul_eq_div]
    refine hlim.congr fun ρ ↦ ?_
    rw [renyiDivergence_def, one_div_mul_eq_div]
  case h_int =>
    have heq : (fun y ↦ M.density θ y ^ (1 : ℝ) * M.density θ' y ^ ((1 : ℝ) - 1)) =
        M.density θ := by
      ext y; rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
    rw [heq]
    exact M.integrable_density θ hθ
  case h_meas =>
    have heq : (fun y ↦ M.density θ y ^ (1 : ℝ) * M.density θ' y ^ ((1 : ℝ) - 1) *
        Real.log (M.density θ y / M.density θ' y)) =
        fun y ↦ M.density θ y * M.logLik θ y - M.density θ y * M.logLik θ' y := by
      ext y
      rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one,
        RegularStatisticalModel.logLik_apply, RegularStatisticalModel.logLik_apply,
        Real.log_div (M.density_pos θ hθ y).ne' (M.density_pos θ' hθ' y).ne']
      ring
    rw [heq]
    obtain ⟨ε₁, hε₁, _, _, B₁, hB₁_int, hB₁_le⟩ := M.local_density_mul_log_dom θ hθ θ hθ 0
    obtain ⟨ε₂, hε₂, _, _, B₂, hB₂_int, hB₂_le⟩ := M.local_density_mul_log_dom θ hθ θ' hθ' 0
    have hint1 : Integrable (fun y ↦ M.density θ y * M.logLik θ y) μ := by
      refine hB₁_int.mono' ((M.aesm_density θ hθ).mul
        (M.aesm_density θ hθ).aemeasurable.log.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      simpa using hB₁_le y θ (Metric.mem_ball_self hε₁) θ (Metric.mem_ball_self hε₁)
    have hint2 : Integrable (fun y ↦ M.density θ y * M.logLik θ' y) μ := by
      refine hB₂_int.mono' ((M.aesm_density θ hθ).mul
        (M.aesm_density θ' hθ').aemeasurable.log.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      simpa using hB₂_le y θ (Metric.mem_ball_self hε₂) θ' (Metric.mem_ball_self hε₂)
    exact (hint1.sub hint2).aestronglyMeasurable
  case h_bound =>
    refine ae_of_all _ fun y t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : -(r / 2) < t - 1 ∧ t - 1 < r / 2 := abs_lt.mp ht
    have ht_lo : t₁ < t - c := by dsimp only [t₁, c]; linarith
    have ht_hi : t + c < t₂ := by dsimp only [t₂, c]; linarith
    have hdt : t₂ - t₁ ≠ 0 := by dsimp only [t₁, t₂]; linarith
    have hp : 0 < M.density θ y := M.density_pos θ hθ y
    have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
    have hlog_bound : |Real.log (M.density θ y / M.density θ' y)| ≤
        (1 / c) * ((M.density θ y / M.density θ' y) ^ c +
          (M.density θ' y / M.density θ y) ^ c) := by
      have hpos_r : 0 < M.density θ y / M.density θ' y := div_pos hp hq
      have hpos_inv : 0 < M.density θ' y / M.density θ y := div_pos hq hp
      rcases le_total 1 (M.density θ y / M.density θ' y) with hge1 | hle1
      · have hlog_nn : 0 ≤ Real.log (M.density θ y / M.density θ' y) := Real.log_nonneg hge1
        rw [abs_of_nonneg hlog_nn]
        have h1' : c * Real.log (M.density θ y / M.density θ' y) ≤
            (M.density θ y / M.density θ' y) ^ c := by
          have hexp := Real.add_one_le_exp (c * Real.log (M.density θ y / M.density θ' y))
          rw [mul_comm, ← Real.rpow_def_of_pos hpos_r] at hexp
          linarith
        have h2 : (1 / c) * (c * Real.log (M.density θ y / M.density θ' y)) ≤
            (1 / c) * ((M.density θ y / M.density θ' y) ^ c +
              (M.density θ' y / M.density θ y) ^ c) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hpos_inv.le c])
            (div_nonneg zero_le_one hc_pos.le)
        have hcancel : (1 / c) * (c * Real.log (M.density θ y / M.density θ' y)) =
            Real.log (M.density θ y / M.density θ' y) := by field_simp [hc_pos.ne']
        linarith
      · have hge1_inv : 1 ≤ M.density θ' y / M.density θ y := by
          rw [← inv_div]; exact (one_le_inv₀ hpos_r).mpr hle1
        have hlog_nn : 0 ≤ Real.log (M.density θ' y / M.density θ y) := Real.log_nonneg hge1_inv
        have hlog_eq : |Real.log (M.density θ y / M.density θ' y)| =
            Real.log (M.density θ' y / M.density θ y) := by
          rw [← inv_div, Real.log_inv, abs_neg, abs_of_nonneg hlog_nn]
        rw [hlog_eq]
        have h1' : c * Real.log (M.density θ' y / M.density θ y) ≤
            (M.density θ' y / M.density θ y) ^ c := by
          have hexp := Real.add_one_le_exp (c * Real.log (M.density θ' y / M.density θ y))
          rw [mul_comm, ← Real.rpow_def_of_pos hpos_inv] at hexp
          linarith
        have h2 : (1 / c) * (c * Real.log (M.density θ' y / M.density θ y)) ≤
            (1 / c) * ((M.density θ y / M.density θ' y) ^ c +
              (M.density θ' y / M.density θ y) ^ c) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hpos_r.le c])
            (div_nonneg zero_le_one hc_pos.le)
        have hcancel : (1 / c) * (c * Real.log (M.density θ' y / M.density θ y)) =
            Real.log (M.density θ' y / M.density θ y) := by field_simp [hc_pos.ne']
        linarith
    have hnorm : ‖M.density θ y ^ t * M.density θ' y ^ (1 - t) *
        Real.log (M.density θ y / M.density θ' y)‖ =
        M.density θ y ^ t * M.density θ' y ^ (1 - t) *
          |Real.log (M.density θ y / M.density θ' y)| := by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le t) (Real.rpow_nonneg hq.le (1 - t)))]
    rw [hnorm]
    have hmul_le := mul_le_mul_of_nonneg_left hlog_bound
      (mul_nonneg (Real.rpow_nonneg hp.le t) (Real.rpow_nonneg hq.le (1 - t)))
    have hinterp : ∀ s : ℝ, t₁ < s → s < t₂ →
        M.density θ y ^ s * M.density θ' y ^ (1 - s) ≤
          M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
            M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂) := by
      intro s hs_lo hs_hi
      let w : ℝ := (t₂ - s) / (t₂ - t₁)
      have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
      have hw1 : 0 ≤ 1 - w := by
        have : 1 - w = (s - t₁) / (t₂ - t₁) := by dsimp only [w]; field_simp [hdt]; ring
        rw [this]; exact div_nonneg (by linarith) (by linarith)
      have hw_comb : w * t₁ + (1 - w) * t₂ = s := by
        dsimp only [w]; field_simp [hdt]; ring
      have heq_gm : M.density θ y ^ s * M.density θ' y ^ (1 - s) =
          (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁)) ^ w *
            (M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂)) ^ (1 - w) := by
        simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq,
          ← Real.exp_mul, ← Real.exp_add]
        congr 1
        rw [← hw_comb]
        ring
      rw [heq_gm]
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hw0 hw1
        (mul_nonneg (Real.rpow_nonneg hp.le t₁) (Real.rpow_nonneg hq.le (1 - t₁)))
        (mul_nonneg (Real.rpow_nonneg hp.le t₂) (Real.rpow_nonneg hq.le (1 - t₂))) (by ring)
      have hw1_le : w * (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁)) ≤
          M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hp.le t₁) (Real.rpow_nonneg hq.le (1 - t₁))]
      have hw2_le : (1 - w) * (M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂)) ≤
          M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂) := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hp.le t₂) (Real.rpow_nonneg hq.le (1 - t₂))]
      linarith
    have hterm1 : M.density θ y ^ t * M.density θ' y ^ (1 - t) *
        (M.density θ y / M.density θ' y) ^ c ≤
        M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
          M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂) := by
      have heq1 : M.density θ y ^ t * M.density θ' y ^ (1 - t) *
          (M.density θ y / M.density θ' y) ^ c =
          M.density θ y ^ (t + c) * M.density θ' y ^ (1 - (t + c)) := by
        rw [Real.div_rpow hp.le hq.le, div_eq_mul_inv, ← Real.rpow_neg hq.le]
        simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
        congr 1; ring
      rw [heq1]
      exact hinterp (t + c) (by dsimp only [t₁, c] at ht_lo ⊢; linarith) ht_hi
    have hterm2 : M.density θ y ^ t * M.density θ' y ^ (1 - t) *
        (M.density θ' y / M.density θ y) ^ c ≤
        M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
          M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂) := by
      have heq2 : M.density θ y ^ t * M.density θ' y ^ (1 - t) *
          (M.density θ' y / M.density θ y) ^ c =
          M.density θ y ^ (t - c) * M.density θ' y ^ (1 - (t - c)) := by
        rw [Real.div_rpow hq.le hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le]
        simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
        congr 1; ring
      rw [heq2]
      exact hinterp (t - c) ht_lo (by dsimp only [t₂, c] at ht_hi ⊢; linarith)
    dsimp only [B]
    have hdistr : M.density θ y ^ t * M.density θ' y ^ (1 - t) *
        ((1 / c) * ((M.density θ y / M.density θ' y) ^ c +
          (M.density θ' y / M.density θ y) ^ c)) =
        (1 / c) * (M.density θ y ^ t * M.density θ' y ^ (1 - t) *
          (M.density θ y / M.density θ' y) ^ c +
          M.density θ y ^ t * M.density θ' y ^ (1 - t) *
            (M.density θ' y / M.density θ y) ^ c) := by ring
    rw [hdistr] at hmul_le
    have h1_c := mul_le_mul_of_nonneg_left (by linarith :
      M.density θ y ^ t * M.density θ' y ^ (1 - t) *
        (M.density θ y / M.density θ' y) ^ c +
        M.density θ y ^ t * M.density θ' y ^ (1 - t) *
          (M.density θ' y / M.density θ y) ^ c ≤
        2 * (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
          M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂))) (div_nonneg zero_le_one hc_pos.le)
    have htwo : (1 / c) * (2 * (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
        M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂))) =
        (2 / c) * (M.density θ y ^ t₁ * M.density θ' y ^ (1 - t₁) +
          M.density θ y ^ t₂ * M.density θ' y ^ (1 - t₂)) := by ring
    linarith
  case h_pt =>
    refine ae_of_all _ fun y t ht ↦ ?_
    have hp : 0 < M.density θ y := M.density_pos θ hθ y
    have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
    have he1 : (fun s : ℝ ↦ M.density θ y ^ s) =
        fun s ↦ Real.exp (s * Real.log (M.density θ y)) := by
      ext s; rw [Real.rpow_def_of_pos hp, mul_comm]
    have he2 : (fun s : ℝ ↦ M.density θ' y ^ (1 - s)) =
        fun s ↦ Real.exp ((1 - s) * Real.log (M.density θ' y)) := by
      ext s; rw [Real.rpow_def_of_pos hq, mul_comm]
    have hd1 : HasDerivAt (fun s : ℝ ↦ M.density θ y ^ s)
        (M.density θ y ^ t * Real.log (M.density θ y)) t := by
      rw [he1]
      simpa [Real.rpow_def_of_pos hp, mul_comm, mul_assoc] using
        ((hasDerivAt_id t).mul_const (Real.log (M.density θ y))).exp
    have hd2 : HasDerivAt (fun s : ℝ ↦ M.density θ' y ^ (1 - s))
        (-(M.density θ' y ^ (1 - t) * Real.log (M.density θ' y))) t := by
      rw [he2]
      simpa [Real.rpow_def_of_pos hq, mul_comm, mul_assoc] using
        (((hasDerivAt_id t).const_sub 1).mul_const (Real.log (M.density θ' y))).exp
    convert hd1.mul hd2 using 1
    rw [Real.log_div hp.ne' hq.ne']
    ring

/-- Connection limit as `\rho \to 1`:
`{}^{(\rho)}\Gamma_{ijk}(\theta) \to {}^{(e)}\Gamma_{ijk}(\theta) + C_{ijk}(\theta) =
{}^{(m)}\Gamma_{ijk}(\theta)`. -/
theorem tendsto_renyiPrimalChristoffel1_one
    (hdom : ∀ᶠ ρ in 𝓝[≠] (1 : ℝ), HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun ρ : ℝ ↦ eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k)
      (𝓝[≠] (1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun ρ : ℝ ↦ ρ * M.expChristoffel1 θ i j k + ρ ^ 2 * M.amariChentsov1 θ i j k)
      (1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun ρ : ℝ ↦ ρ * M.expChristoffel1 θ i j k + ρ ^ 2 * M.amariChentsov1 θ i j k)
      (𝓝[≠] (1 : ℝ)) (𝓝 (M.mixChristoffel1 θ i j k)) := by
    have hval : (1 : ℝ) * M.expChristoffel1 θ i j k + (1 : ℝ) ^ 2 * M.amariChentsov1 θ i j k =
        M.mixChristoffel1 θ i j k := by
      rw [M.mixChristoffel1_apply]; ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ ρ in 𝓝[≠] (1 : ℝ),
    ρ * M.expChristoffel1 θ i j k + ρ ^ 2 * M.amariChentsov1 θ i j k =
      eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with ρ hρ hmem
  exact (eguchiPrimalChristoffel1_renyiDivergence M hmem (hρ hmem) hθ i j k).symm

/-- Dual connection limit as `\rho \to 1`:
`{}^{(\rho^*)}\Gamma_{ijk}(\theta) \to {}^{(e)}\Gamma_{ijk}(\theta)`. -/
theorem tendsto_renyiDualChristoffel1_one
    (hdom : ∀ᶠ ρ in 𝓝[≠] (1 : ℝ), HasLocalPowerDominant M ρ (1 - ρ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    Tendsto (fun ρ : ℝ ↦ eguchiDualChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k)
      (𝓝[≠] (1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
  have hcont : ContinuousAt
      (fun ρ : ℝ ↦ ρ * M.expChristoffel1 θ i j k + ρ * (1 - ρ) * M.amariChentsov1 θ i j k)
      (1 : ℝ) := by fun_prop
  have hlim : Tendsto
      (fun ρ : ℝ ↦ ρ * M.expChristoffel1 θ i j k + ρ * (1 - ρ) * M.amariChentsov1 θ i j k)
      (𝓝[≠] (1 : ℝ)) (𝓝 (M.expChristoffel1 θ i j k)) := by
    have hval : (1 : ℝ) * M.expChristoffel1 θ i j k +
        (1 : ℝ) * (1 - (1 : ℝ)) * M.amariChentsov1 θ i j k = M.expChristoffel1 θ i j k := by ring
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hval.symm
  refine hlim.congr' ?_
  change ∀ᶠ ρ in 𝓝[≠] (1 : ℝ),
    ρ * M.expChristoffel1 θ i j k + ρ * (1 - ρ) * M.amariChentsov1 θ i j k =
      eguchiDualChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2) θ i j k
  rw [eventually_nhdsWithin_iff] at hdom ⊢
  filter_upwards [hdom] with ρ hρ hmem
  exact (eguchiDualChristoffel1_renyiDivergence M hmem (hρ hmem) hθ i j k).symm

/-- **Parameter-negation non-symmetry of the Rényi connections**: unlike Amari's
`\alpha`-connections
(`{}^{(\alpha^*)}\nabla = {}^{(-\alpha)}\nabla`), `{}^{(\rho^*)}\nabla \neq {}^{(-\rho)}\nabla`
whenever the Amari–Chentsov tensor `C_{ijk}(\theta)` is nonzero at some `\theta \in M.domain`. -/
theorem renyiDualConnection_ne_neg_param {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρ_neg1 : ρ ≠ -1)
    (hdom1 : HasLocalPowerDominant M ρ (1 - ρ))
    (hdom2 : HasLocalPowerDominant M (-ρ) (1 - (-ρ)))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) {i j k : Fin n}
    (hC : M.amariChentsov1 θ i j k ≠ 0) :
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ renyiDivergence M ρ q.1 q.2)) ≠
      openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ renyiDivergence M (-ρ) q.1 q.2)) := by
  intro heq
  have hneg0 : -ρ ≠ 0 := neg_ne_zero.mpr hρ0
  have hneg1 : -ρ ≠ 1 := fun h ↦ hρ_neg1 (neg_eq_iff_eq_neg.mp h)
  have hall : ∀ l : Fin n, M.amariChentsov2 θ l i j = 0 := by
    intro l
    let xθ : M.domain := ⟨θ, hθ⟩
    have hpt_l := congrArg
      (fun D ↦ D (openCoordVecField M.domain j) xθ (openCoordVecField M.domain i xθ)) heq
    have hl := congrArg (fun v ↦ (openTangentEquiv xθ v).ofLp l) hpt_l
    simp only [openChristoffelConnection_coordVec, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
      map_smul, PiLp.smul_apply, smul_eq_mul, openTangentEquiv_openCoordVecField, coordVec_ofLp,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      xθ, eguchiDualChristoffel2_renyiDivergence M hρ0 hρ1 hdom1 hθ,
      eguchiPrimalChristoffel2_renyiDivergence M hneg0 hneg1 hdom2 hθ] at hl
    linarith
  have hinv : M.fisherMatrix θ * (M.fisherMatrix θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (M.fisherMatrix_posDef hθ).det_pos.ne'.isUnit
  have hrec : ∑ l : Fin n, M.fisherMatrix θ k l * M.amariChentsov2 θ l i j =
      M.amariChentsov1 θ i j k := by
    simp only [RegularStatisticalModel.amariChentsov2_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ m : Fin n,
        (∑ l : Fin n, M.fisherMatrix θ k l * ((M.fisherMatrix θ)⁻¹ l m *
          M.amariChentsov1 θ i j m)) =
        (∑ l : Fin n, M.fisherMatrix θ k l * (M.fisherMatrix θ)⁻¹ l m) *
          M.amariChentsov1 θ i j m := fun m ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hterm]
    have hentry : ∀ m : Fin n,
        (∑ l : Fin n, M.fisherMatrix θ k l * (M.fisherMatrix θ)⁻¹ l m) =
          (1 : Matrix (Fin n) (Fin n) ℝ) k m := fun m ↦
      congrFun (congrFun hinv k) m
    simp_rw [hentry, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hzero : ∑ l : Fin n, M.fisherMatrix θ k l * M.amariChentsov2 θ l i j = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [hall l, mul_zero]
  exact hC (hrec.symm.trans hzero)

/-- Coordinate rescaling `\theta^{i'} = \sqrt{\rho}\,\theta^i` on a matrix metric:
`g_{i'j'}(\theta') = \rho^{-1} g_{ij}(\rho^{-1/2}\theta')`. -/
@[expose] def coordRescaleMetric (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ) (θ' : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / ρ) • g ((1 / Real.sqrt ρ) • θ')

/-- Coordinate rescaling `\theta^{i'} = \sqrt{\rho}\,\theta^i` on first-kind Christoffel symbols:
`\Gamma_{i'j'k'}(\theta') = \rho^{-3/2} \Gamma_{ijk}(\rho^{-1/2}\theta')`. -/
@[expose] def coordRescaleChristoffel1
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (ρ : ℝ) (θ' : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  (1 / ρ ^ ((3 : ℝ) / 2)) * Γ ((1 / Real.sqrt ρ) • θ') i j k

/-- Under `\theta^{i'} = \sqrt{\rho}\,\theta^i` (`\rho > 0`, `\rho \neq 1`), the rescaled Rényi
metric `{}^{(\rho)} g_{i'j'}(\theta') = \rho^{-1} {}^{(\rho)} g_{ij}(\rho^{-1/2}\theta')` undoes
the conformal factor `\rho` to equal `{}^{\mathrm{F}} g_{ij}(\rho^{-1/2}\theta')`, while the
rescaled Rényi primal Christoffel symbol
becomes `\rho^{-1/2} {}^{(e)}\Gamma_{ijk} + \sqrt{\rho}\,C_{ijk}` (differing from the
`\alpha`-geometry form unless `C_{ijk} = 0`). -/
theorem coordRescale_renyi {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ ≠ 1)
    (hdom : HasLocalPowerDominant M ρ (1 - ρ))
    {θ' : EuclideanSpace ℝ (Fin n)} (hθ : (1 / Real.sqrt ρ) • θ' ∈ M.domain)
    (i j k : Fin n) :
    coordRescaleMetric
        (eguchiMetricMatrix (fun q ↦ renyiDivergence M ρ q.1 q.2)) ρ θ' =
      M.fisherMatrix ((1 / Real.sqrt ρ) • θ') ∧
    coordRescaleChristoffel1
        (eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M ρ q.1 q.2)) ρ θ' i j k =
      (1 / Real.sqrt ρ) * M.expChristoffel1 ((1 / Real.sqrt ρ) • θ') i j k +
        Real.sqrt ρ * M.amariChentsov1 ((1 / Real.sqrt ρ) • θ') i j k := by
  refine ⟨?_, ?_⟩
  · simp only [coordRescaleMetric, eguchiMetricMatrix_renyiDivergence M hρ1 hdom hθ,
      smul_smul, one_div_mul_cancel hρ_pos.ne', one_smul]
  · simp only [coordRescaleChristoffel1,
      eguchiPrimalChristoffel1_renyiDivergence M hρ1 hdom hθ]
    have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
    have hpow : ρ ^ ((3 : ℝ) / 2) = ρ * Real.sqrt ρ := by
      have hexp : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [hexp, Real.rpow_add hρ_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    field_simp [hρ_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hρ_pos.le]

/-! ### Bhattacharyya Distance and Self-Dual Geometry at $\rho = 1/2$ -/

/-- Bhattacharyya distance:
`D_{\mathrm{B}}[\theta : \theta'] := D_{(\rho = 1/2)}[\theta : \theta'] =
-2 \log \int \sqrt{p_\theta p_{\theta'}} \, \partial\mu`. -/
@[expose] def bhattacharyyaDistance (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  renyiDivergence M (1 / 2) θ θ'

theorem bhattacharyyaDistance_eq {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    bhattacharyyaDistance M θ θ' =
      -2 * Real.log (∫ y, Real.sqrt (M.density θ y * M.density θ' y) ∂μ) := by
  have h1 : (1 : ℝ) / (1 / 2 - 1) = -2 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsq_rpow : ∀ x : ℝ, x ^ ((1 : ℝ) / 2) = Real.sqrt x := fun x ↦ (Real.sqrt_eq_rpow x).symm
  rw [bhattacharyyaDistance, renyiDivergence_def, h1, h2, powerIntegral_def]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [hsq_rpow, hsq_rpow, Real.sqrt_mul (M.density_pos θ hθ y).le]

theorem bhattacharyyaDistance_symm (θ θ' : EuclideanSpace ℝ (Fin n)) :
    bhattacharyyaDistance M θ θ' = bhattacharyyaDistance M θ' θ := by
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [bhattacharyyaDistance, bhattacharyyaDistance, renyiDivergence_def, renyiDivergence_def,
    h2, powerIntegral_symm]

/-- **Bhattacharyya information geometry (`\rho = 1/2`)**:
`{}^{\mathrm{B}} g = {}^{(\rho = 1/2)} g = \frac{1}{2} {}^{\mathrm{F}} g`,
`{}^{\mathrm{B}}\Gamma_{ijk} = {}^{\mathrm{B}^*}\Gamma_{ijk} = \frac{1}{2} {}^{(e)}\Gamma_{ijk} +
\frac{1}{4} C_{ijk}`, and
`{}^{\mathrm{B}}\nabla = {}^{\mathrm{B}^*}\nabla = {}^{\mathrm{LC}}\nabla`. -/
theorem bhattacharyyaGeometry_eq
    (hdom : HasLocalPowerDominant M (1 / 2) (1 - 1 / 2)) :
    (∀ {θ : EuclideanSpace ℝ (Fin n)}, θ ∈ M.domain →
      eguchiMetricMatrix (fun q ↦ bhattacharyyaDistance M q.1 q.2) θ =
        (1 / 2 : ℝ) • M.fisherMatrix θ) ∧
    (∀ {θ : EuclideanSpace ℝ (Fin n)}, θ ∈ M.domain → ∀ i j k : Fin n,
      eguchiPrimalChristoffel1 (fun q ↦ bhattacharyyaDistance M q.1 q.2) θ i j k =
        (1 / 2 : ℝ) * M.expChristoffel1 θ i j k + (1 / 4 : ℝ) * M.amariChentsov1 θ i j k ∧
      eguchiDualChristoffel1 (fun q ↦ bhattacharyyaDistance M q.1 q.2) θ i j k =
        (1 / 2 : ℝ) * M.expChristoffel1 θ i j k + (1 / 4 : ℝ) * M.amariChentsov1 θ i j k) ∧
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ bhattacharyyaDistance M q.1 q.2)) =
      openChristoffelConnection M.domain (leviCivitaChristoffel2 M.fisherMatrix) ∧
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ bhattacharyyaDistance M q.1 q.2)) =
      openChristoffelConnection M.domain (leviCivitaChristoffel2 M.fisherMatrix) := by
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h12' : (1 / 2 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun hθ ↦ eguchiMetricMatrix_renyiDivergence M h12' hdom hθ,
    fun {θ} hθ i j k ↦ ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hp := eguchiPrimalChristoffel1_renyiDivergence M h12' hdom hθ i j k
      change eguchiPrimalChristoffel1 (fun q ↦ renyiDivergence M (1 / 2) q.1 q.2) θ i j k = _
      rw [hp]
      ring
    · have hd := eguchiDualChristoffel1_renyiDivergence M h12' hdom hθ i j k
      change eguchiDualChristoffel1 (fun q ↦ renyiDivergence M (1 / 2) q.1 q.2) θ i j k = _
      rw [hd]
      ring
  · ext Y x v
    apply (openTangentEquiv x).injective
    ext k
    simp only [bhattacharyyaDistance, openTangentEquiv_openChristoffelConnection,
      eguchiPrimalChristoffel2_renyiDivergence M h12 h12' hdom x.2,
      leviCivitaChristoffel2_fisherMatrix_eq M x.2]
  · ext Y x v
    apply (openTangentEquiv x).injective
    ext k
    simp only [bhattacharyyaDistance, openTangentEquiv_openChristoffelConnection,
      eguchiDualChristoffel2_renyiDivergence M h12 h12' hdom x.2,
      leviCivitaChristoffel2_fisherMatrix_eq M x.2]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]

end RenyiGeometry

end Papers.arxiv_2506_12028
