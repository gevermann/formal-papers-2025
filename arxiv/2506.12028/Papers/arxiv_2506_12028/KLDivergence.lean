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

public import Papers.arxiv_2506_12028.EguchiGeometry
public import Papers.arxiv_2506_12028.StatisticalModels

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kullback–Leibler Divergence and Its Induced Information Geometry

This module formalizes the Kullback–Leibler divergence `klDivergence` on regular parametric
statistical models `RegularStatisticalModel n Y μ`, establishes nonnegativity (Gibbs' inequality),
identity of indiscernibles, `C^∞` smoothness, and `IsStatisticalDivergenceOn`, derives its Eguchi
metric tensor (`{}^{\mathrm{KL}} g = {}^{\mathrm{F}} g`) and dual affine connections
(`{}^{\mathrm{KL}}\nabla = {}^{(m)}\nabla` and `{}^{\mathrm{KL}^*}\nabla = {}^{(e)}\nabla`)
under standard Lean axioms, and proves the Levi-Civita midpoint decomposition.

## Main declarations

- `Papers.arxiv_2506_12028.klDivergence`: Kullback–Leibler divergence
  `D_{KL}[θ : θ'] = ∫ y, p_θ(y) * log (p_θ(y) / p_{θ'}(y)) ∂μ`.
- `Papers.arxiv_2506_12028.klDivergence_nonneg`,
  `Papers.arxiv_2506_12028.klDivergence_eq_zero_iff_ae_eq`,
  `Papers.arxiv_2506_12028.isStatisticalDivergenceOn_klDivergence`: Gibbs' inequality,
  identity of indiscernibles, and statistical divergence axioms on `M.domain`.
- `Papers.arxiv_2506_12028.eguchiMetricMatrix_klDivergence`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel1_klDivergence`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel1_klDivergence`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel2_klDivergence`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel2_klDivergence`,
  `Papers.arxiv_2506_12028.klPrimalConnection_eq`,
  `Papers.arxiv_2506_12028.klDualConnection_eq`,
  `Papers.arxiv_2506_12028.kl_leviCivita_midpoint`: Eguchi derivation of the Fisher metric,
  mixture connection `{}^{\mathrm{KL}}\nabla = {}^{(m)}\nabla`, exponential dual connection
  `{}^{\mathrm{KL}^*}\nabla = {}^{(e)}\nabla`, and Levi-Civita midpoint identities.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 2.3: `klDivergence`,
    `eguchiMetricMatrix_klDivergence`, `eguchiPrimalChristoffel1_klDivergence`,
    `eguchiDualChristoffel1_klDivergence`, `eguchiPrimalChristoffel2_klDivergence`,
    `eguchiDualChristoffel2_klDivergence`, `klPrimalConnection_eq`, `klDualConnection_eq`,
    `kl_leviCivita_midpoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2506_12028

/-! ### Private Parametric Differentiation Helpers -/

theorem fderiv_prod_mul_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → ℝ} {g : E₂ → ℝ}
    (q : E₁ × E₂) (hf : DifferentiableAt ℝ f q.1) (hg : DifferentiableAt ℝ g q.2)
    (v : E₁ × E₂) :
    fderiv ℝ (fun r : E₁ × E₂ ↦ f r.1 * g r.2) q v =
      f q.1 * fderiv ℝ g q.2 v.2 + g q.2 * fderiv ℝ f q.1 v.1 := by
  have hfull : HasFDerivAt (fun r : E₁ × E₂ ↦ f r.1 * g r.2)
      (f q.1 • (fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂) +
        g q.2 • (fderiv ℝ f q.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂)) q :=
    (hf.hasFDerivAt.comp q hasFDerivAt_fst).mul (hg.hasFDerivAt.comp q hasFDerivAt_snd)
  rw [hfull.fderiv]
  simp [smul_eq_mul]

theorem aesm_fderiv_biv_apply {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace Y] {μ : Measure Y} {U : Set H} (hU : IsOpen U) {F : H → Y → ℝ}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun x ↦ F x y) U)
    {x : H} (hx : x ∈ U) (v : H) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x v) μ := by
  classical
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ inv_ne_zero (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem : ∀ᶠ m : ℕ in atTop, x + ((m : ℝ) + 1)⁻¹ • v ∈ U := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      htend.mono_right nhdsWithin_le_nhds
    have hx0 : x + (0 : ℝ) • v ∈ U := by simpa using hx
    exact (hcont.tendsto 0).comp h0 (hU.mem_nhds hx0)
  let seq : ℕ → Y → ℝ := fun m y ↦
    if x + ((m : ℝ) + 1)⁻¹ • v ∈ U then
      ((m : ℝ) + 1) * (F (x + ((m : ℝ) + 1)⁻¹ • v) y - F x y)
    else 0
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun m ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · dsimp only [seq]
    split_ifs with hm
    · exact ((hmeas _ hm).sub (hmeas x hx)).const_mul ((m : ℝ) + 1)
    · exact aestronglyMeasurable_const
  · have hfd : HasFDerivAt (fun z ↦ F z y) (fderiv ℝ (fun z ↦ F z y) x) (x + (0 : ℝ) • v) := by
      simpa using ((hdiff y x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • v) y) (fderiv ℝ (fun z ↦ F z y) x v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact hfd.comp_hasDerivAt (0 : ℝ) hline
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) y - F x y)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fun z ↦ F z y) x v)) := by
      simpa [slope_def_field] using hd.tendsto_slope_zero
    refine (hsl.comp htend).congr' ?_
    filter_upwards [hmem] with m hm
    simp [seq, hm, inv_inv]

theorem aesm_fderiv_biv {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y} {U : Set H} (hU : IsOpen U)
    {F : H → Y → ℝ} (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun x ↦ F x y) U) {x : H} (hx : x ∈ U) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) μ := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ H
  have hrepr : ∀ L : H →L[ℝ] ℝ,
      L = ∑ i, (b.coord i).toContinuousLinearMap.smulRight (L (b i)) := by
    intro L; ext w
    have hw : w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
    calc L w = L (∑ i, b.repr w i • b i) := congrArg L hw
      _ = ∑ i, b.repr w i • L (b i) := by rw [map_sum]; simp_rw [map_smul]
      _ = (∑ i, (b.coord i).toContinuousLinearMap.smulRight (L (b i))) w := by
        simp [sum_apply, Module.Basis.coord_apply]
  have hterm : ∀ i, AEStronglyMeasurable
      (fun y ↦ (b.coord i).toContinuousLinearMap.smulRight
        (fderiv ℝ (fun z ↦ F z y) x (b i))) μ := fun i ↦ by
    let Φ : ℝ →L[ℝ] (H →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ H ℝ (b.coord i).toContinuousLinearMap
    exact Φ.continuous.comp_aestronglyMeasurable
      (aesm_fderiv_biv_apply hU hmeas hdiff hx (b i))
  have hsum : AEStronglyMeasurable
      (fun y ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight
        (fderiv ℝ (fun z ↦ F z y) x (b i))) μ := by
    induction (Finset.univ : Finset (Module.Basis.ofVectorSpaceIndex ℝ H)) using
        Finset.induction_on with
    | empty =>
      simpa using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Y ↦ (0 : H →L[ℝ] ℝ)) μ)
    | insert i s hi ih =>
      refine ((hterm i).add ih).congr (ae_of_all _ fun y ↦ ?_)
      simp [Finset.sum_insert hi]
  exact hsum.congr (ae_of_all _ fun y ↦ (hrepr _).symm)

theorem fderiv_integral_biv_apply {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y} {U : Set H} (hU : IsOpen U)
    {F : H → Y → ℝ} (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun x ↦ F x y) U)
    {x₀ : H} (hx₀ : x₀ ∈ U) {ε : ℝ} (hε_pos : 0 < ε) (hε_sub : Metric.ball x₀ ε ⊆ U)
    (hF_int : Integrable (F x₀) μ) {B : Y → ℝ} (hB_int : Integrable B μ)
    (hB_le : ∀ y, ∀ x ∈ Metric.ball x₀ ε, ‖fderiv ℝ (fun z ↦ F z y) x‖ ≤ B y) (v : H) :
    Integrable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀ v) μ ∧
      fderiv ℝ (fun x ↦ ∫ y, F x y ∂μ) x₀ v = ∫ y, fderiv ℝ (fun z ↦ F z y) x₀ v ∂μ := by
  have hdiff_all : ∀ y, DifferentiableOn ℝ (fun z ↦ F z y) U :=
    fun y ↦ (hsmooth y).differentiableOn (by simp)
  have hF'_meas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀) μ :=
    aesm_fderiv_biv hU hmeas hdiff_all hx₀
  have hhas : HasFDerivAt (fun x ↦ ∫ y, F x y ∂μ) (∫ y, fderiv ℝ (fun z ↦ F z y) x₀ ∂μ) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x y ↦ fderiv ℝ (fun z ↦ F z y) x)
      (Metric.ball_mem_nhds x₀ hε_pos) ?_ hF_int hF'_meas
      (ae_of_all _ hB_le) hB_int ?_
    · filter_upwards [Metric.ball_mem_nhds x₀ hε_pos] with x hx
      exact hmeas x (hε_sub hx)
    · exact ae_of_all _ fun y x hx ↦
        ((hdiff_all y x (hε_sub hx)).differentiableAt (hU.mem_nhds (hε_sub hx))).hasFDerivAt
  have hF'_int : Integrable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀) μ :=
    hB_int.mono' hF'_meas (ae_of_all _ fun y ↦ hB_le y x₀ (Metric.mem_ball_self hε_pos))
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hF'_int, by
    rw [hhas.fderiv, ← ContinuousLinearMap.integral_apply hF'_int v]⟩

theorem contDiffOn_biv_fderiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U) (v : H) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x v) U :=
  ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp))).congr fun x hx ↦ by
    simp [fderivWithin_of_isOpen hU hx]

theorem norm_fderiv_biv_fderiv_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : H} (hx : x ∈ U) (v : H) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ f z v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hcd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
    have h1 := hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    exact (h1.congr fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm).contDiffAt (hU.mem_nhds hx)
  calc ‖fderiv ℝ (fun z ↦ fderiv ℝ f z v) x‖
    _ = ‖iteratedFDeriv ℝ 1 (fun z ↦ fderiv ℝ f z v) x‖ := (norm_iteratedFDeriv_one _).symm
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ :=
      norm_iteratedFDeriv_clm_apply_const hcd (by exact_mod_cast le_top)
    _ = ‖v‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by rw [norm_iteratedFDeriv_fderiv]

theorem norm_fderiv_biv_fderiv2_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : H} (hx : x ∈ U) (v₁ v₂ : H) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v₁) z v₂) x‖ ≤
      ‖v₂‖ * (‖v₁‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
  have hcd1 : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ f z v₁) U := contDiffOn_biv_fderiv hU hf v₁
  have hcd2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun z ↦ fderiv ℝ f z v₁)) x := by
    have h1 := hcd1.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    exact (h1.congr fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm).contDiffAt (hU.mem_nhds hx)
  have hcdF : ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
    have h1 := hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    exact (h1.congr fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm).contDiffAt (hU.mem_nhds hx)
  calc ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v₁) z v₂) x‖
    _ = ‖iteratedFDeriv ℝ 1 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v₁) z v₂) x‖ :=
      (norm_iteratedFDeriv_one _).symm
    _ ≤ ‖v₂‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fun z ↦ fderiv ℝ f z v₁)) x‖ :=
      norm_iteratedFDeriv_clm_apply_const hcd2 (by exact_mod_cast le_top)
    _ = ‖v₂‖ * ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ f z v₁) x‖ := by
      rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖v₂‖ * (‖v₁‖ * ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) x‖) :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_clm_apply_const hcdF (by simp)) (norm_nonneg v₂)
    _ = ‖v₂‖ * (‖v₁‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by rw [norm_iteratedFDeriv_fderiv]

/-! ### Section 2.3: Kullback–Leibler Divergence and Its Induced Geometry -/

section KLDivergence

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (M : RegularStatisticalModel n Y μ)

/-- Kullback–Leibler divergence:
`D_{KL}[θ : θ'] = ∫ y, p_θ(y) * log (p_θ(y) / p_{θ'}(y)) ∂μ`. -/
@[expose] def klDivergence (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, M.density θ y * Real.log (M.density θ y / M.density θ' y) ∂μ

theorem klDivergence_def (θ θ' : EuclideanSpace ℝ (Fin n)) :
    klDivergence M θ θ' = ∫ y, M.density θ y * Real.log (M.density θ y / M.density θ' y) ∂μ :=
  rfl

/-- Diagonal vanishing `D_{KL}[θ : θ] = 0`. -/
@[simp]
theorem klDivergence_self (θ : EuclideanSpace ℝ (Fin n)) :
    klDivergence M θ θ = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  by_cases h0 : M.density θ y = 0
  · simp [h0]
  · simp [div_self h0]

private lemma integrable_density_mul_logLik {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    Integrable (fun y ↦ M.density θ y * M.logLik θ' y) μ := by
  obtain ⟨ε, hε_pos, _, _, B, hB_int, hB_le⟩ := M.local_density_mul_log_dom θ hθ θ' hθ' 0
  refine hB_int.mono' ((M.aesm_density θ hθ).mul
    (M.aesm_density θ' hθ').aemeasurable.log.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos) θ' (Metric.mem_ball_self hε_pos)

/-- Cross-entropy decomposition `D_{KL}[θ : θ'] = \mathbb{P}_θ[\log p_θ] - \mathbb{P}_θ[\log
p_{θ'}]` on `M.domain`. -/
theorem klDivergence_eq_sub_expect_logLik {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    klDivergence M θ θ' = M.expect θ (M.logLik θ) - M.expect θ (M.logLik θ') := by
  have hint1 := integrable_density_mul_logLik M hθ hθ
  have hint2 := integrable_density_mul_logLik M hθ hθ'
  rw [klDivergence_def, RegularStatisticalModel.expect_apply, RegularStatisticalModel.expect_apply,
    ← integral_sub hint1 hint2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [RegularStatisticalModel.logLik_apply, RegularStatisticalModel.logLik_apply,
    Real.log_div (M.density_pos θ hθ y).ne' (M.density_pos θ' hθ' y).ne']
  ring

/-- Nonnegativity of Kullback–Leibler divergence (`0 ≤ D_{KL}[θ : θ']`, Gibbs' inequality) on
`M.domain`. -/
theorem klDivergence_nonneg {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    0 ≤ klDivergence M θ θ' := by
  have hint1 := integrable_density_mul_logLik M hθ hθ
  have hint2 := integrable_density_mul_logLik M hθ hθ'
  have hkl_int : Integrable
      (fun y ↦ M.density θ y * Real.log (M.density θ y / M.density θ' y)) μ := by
    refine (hint1.sub hint2).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [RegularStatisticalModel.logLik_apply, RegularStatisticalModel.logLik_apply,
      Real.log_div (M.density_pos θ hθ y).ne' (M.density_pos θ' hθ' y).ne']
    ring
  have hpt : ∀ y, M.density θ y - M.density θ' y ≤
      M.density θ y * Real.log (M.density θ y / M.density θ' y) := by
    intro y
    have hp : 0 < M.density θ y := M.density_pos θ hθ y
    have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have hmul := mul_le_mul_of_nonneg_left hlog hp.le
    have hinv : Real.log (M.density θ' y / M.density θ y) =
        -Real.log (M.density θ y / M.density θ' y) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hmul
    linarith
  have hint_diff : Integrable (fun y ↦ M.density θ y - M.density θ' y) μ :=
    (M.integrable_density θ hθ).sub (M.integrable_density θ' hθ')
  have hle := integral_mono hint_diff hkl_int hpt
  rw [integral_sub (M.integrable_density θ hθ) (M.integrable_density θ' hθ'),
    M.integral_density θ hθ, M.integral_density θ' hθ', sub_self] at hle
  exact hle.trans_eq (klDivergence_def M θ θ').symm

/-- Identity of indiscernibles for `klDivergence`: `D_{KL}[θ : θ'] = 0` if and only if
`p_θ =ᵐ[μ] p_{θ'}`. -/
theorem klDivergence_eq_zero_iff_ae_eq {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    klDivergence M θ θ' = 0 ↔ M.density θ =ᵐ[μ] M.density θ' := by
  constructor
  · intro h0
    have hint1 := integrable_density_mul_logLik M hθ hθ
    have hint2 := integrable_density_mul_logLik M hθ hθ'
    have hkl_int : Integrable
        (fun y ↦ M.density θ y * Real.log (M.density θ y / M.density θ' y)) μ := by
      refine (hint1.sub hint2).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [RegularStatisticalModel.logLik_apply, RegularStatisticalModel.logLik_apply,
        Real.log_div (M.density_pos θ hθ y).ne' (M.density_pos θ' hθ' y).ne']
      ring
    let g : Y → ℝ := fun y ↦
      M.density θ y * Real.log (M.density θ y / M.density θ' y) -
        (M.density θ y - M.density θ' y)
    have hg_int : Integrable g μ :=
      hkl_int.sub ((M.integrable_density θ hθ).sub (M.integrable_density θ' hθ'))
    have hg_nonneg : 0 ≤ᶠ[ae μ] g := ae_of_all _ fun y ↦ by
      have hp : 0 < M.density θ y := M.density_pos θ hθ y
      have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hinv : Real.log (M.density θ' y / M.density θ y) =
          -Real.log (M.density θ y / M.density θ' y) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hmul
      dsimp only [g, Pi.zero_apply]; linarith
    have hg_zero : ∫ y, g y ∂μ = 0 := by
      change ∫ y, M.density θ y * Real.log (M.density θ y / M.density θ' y) -
        (M.density θ - M.density θ') y ∂μ = 0
      rw [integral_sub hkl_int ((M.integrable_density θ hθ).sub (M.integrable_density θ' hθ'))]
      dsimp only [Pi.sub_apply]
      rw [integral_sub (M.integrable_density θ hθ) (M.integrable_density θ' hθ'),
        M.integral_density θ hθ, M.integral_density θ' hθ', sub_self, sub_zero,
        ← klDivergence_def, h0]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
    filter_upwards [hae] with y hy
    have hp : 0 < M.density θ y := M.density_pos θ hθ y
    have hq : 0 < M.density θ' y := M.density_pos θ' hθ' y
    by_contra hne
    have hdiv_ne : M.density θ' y / M.density θ y ≠ 1 := by
      intro hdiv
      exact hne ((div_eq_one_iff_eq hp.ne').mp hdiv).symm
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos hq hp) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hstrict hp
    have hinv : Real.log (M.density θ' y / M.density θ y) =
        -Real.log (M.density θ y / M.density θ' y) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hmul
    dsimp only [g, Pi.zero_apply] at hy
    linarith
  · intro hae
    have hae' : (fun y ↦ M.density θ y * Real.log (M.density θ y / M.density θ' y)) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with y hy
      rw [hy]
      by_cases h0 : M.density θ' y = 0
      · simp [h0]
      · simp [div_self h0]
    rw [klDivergence_def, integral_congr_ae hae', integral_zero]

/-- Smoothness (`C^∞`) of `(θ, θ') ↦ klDivergence M θ θ'` on `M.domain ×ˢ M.domain`. -/
theorem contDiffOn_klDivergence :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      klDivergence M q.1 q.2) ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.expect q.1 (M.logLik q.1)) U2 := by
    have hdiag : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (q.1, q.1)) U2 := contDiff_fst.contDiffOn.prodMk contDiff_fst.contDiffOn
    exact M.contDiffOn_integral_density_mul_logLik.comp hdiag fun _ (hq : _ ∈ U2) ↦ ⟨hq.1, hq.1⟩
  have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.expect q.1 (M.logLik q.2)) U2 := M.contDiffOn_integral_density_mul_logLik
  exact (h1.sub h2).congr fun q (hq : _ ∈ U2) ↦ klDivergence_eq_sub_expect_logLik M hq.1 hq.2

private lemma bivPartialRight_klDivergence {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) (j : Fin n) :
    bivPartialRight j (fun q ↦ klDivergence M q.1 q.2) (θ, θ') =
      -∫ y, M.density θ y * M.score j θ' y ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hev : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      klDivergence M q.1 q.2) =ᶠ[𝓝 (θ, θ')]
      fun q ↦ M.expect q.1 (M.logLik q.1) - M.expect q.1 (M.logLik q.2) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with q hq
    exact klDivergence_eq_sub_expect_logLik M hq.1 hq.2
  have hconst : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.expect q.1 (M.logLik q.1)) (θ, θ') (0, coordVec j) = 0 := by
    have hdiag : ContDiffOn ℝ ∞ (fun x ↦ M.expect x (M.logLik x)) (M.domain : Set _) :=
      M.contDiffOn_integral_density_mul_logLik.comp (contDiff_id.prodMk contDiff_id).contDiffOn
        fun _ hx ↦ ⟨hx, hx⟩
    have hd1 := ((hdiag.differentiableOn (by simp)) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    change fderiv ℝ ((fun x ↦ M.expect x (M.logLik x)) ∘ Prod.fst) (θ, θ') (0, coordVec j) = 0
    rw [(hd1.hasFDerivAt.comp (θ, θ') hasFDerivAt_fst).fderiv]
    simp
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := M.local_density_mul_log_dom θ hθ θ' hθ' 1
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  have hsm : ∀ y, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        M.density q.1 y * M.logLik q.2 y) U2 := fun y ↦
    ((M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.1).mul
      ((M.contDiffOn_logLik y).comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.2)
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ (M.aesm_density q.1 hq.1).mul
      (M.aesm_density q.2 hq.2).aemeasurable.log.aestronglyMeasurable)
    hsm ⟨hθ, hθ'⟩ hε_pos hball_sub (integrable_density_mul_logLik M hθ hθ') hB_int
    (fun y q hq ↦ by
      rw [← ball_prod_same] at hq
      simpa [norm_iteratedFDeriv_one] using hB_le y q.1 hq.1 q.2 hq.2)
    (0, coordVec j)
  have hpt : ∀ y, fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density r.1 y * M.logLik r.2 y) (θ, θ') (0, coordVec j) =
      M.density θ y * M.score j θ' y := by
    intro y
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    have hd2 := ((M.contDiffOn_logLik y).differentiableOn (by simp) θ' hθ').differentiableAt
      (M.domain.isOpen.mem_nhds hθ')
    rw [fderiv_prod_mul_apply (θ, θ') hd1 hd2 (0, coordVec j)]
    simp only [map_zero, mul_zero, add_zero, RegularStatisticalModel.score_apply, coordVec_def]
  have hd_left : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.expect q.1 (M.logLik q.1)) (θ, θ') := by
    have hdiag : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        M.expect q.1 (M.logLik q.1)) U2 :=
      M.contDiffOn_integral_density_mul_logLik.comp
        (contDiff_fst.contDiffOn.prodMk contDiff_fst.contDiffOn) fun _ (hq : _ ∈ U2) ↦ ⟨hq.1, hq.1⟩
    exact ((hdiag.differentiableOn (by simp)) (θ, θ') ⟨hθ, hθ'⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ'⟩)
  have hd_right : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.expect q.1 (M.logLik q.2)) (θ, θ') :=
    ((M.contDiffOn_integral_density_mul_logLik.differentiableOn (by simp)) (θ, θ')
      ⟨hθ, hθ'⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ'⟩)
  rw [bivPartialRight_def, hev.fderiv_eq]
  change (fderiv ℝ ((fun q ↦ M.expect q.1 (M.logLik q.1)) -
    fun q ↦ M.expect q.1 (M.logLik q.2)) (θ, θ')) (0, coordVec j) = _
  rw [fderiv_sub hd_left hd_right, sub_apply, hconst, zero_sub]
  congr 1
  exact hfd.trans (integral_congr_ae (ae_of_all _ hpt))

private lemma bivPartialLeft_bivPartialRight_klDivergence {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) (i j : Fin n) :
    bivPartialLeft i (bivPartialRight j (fun q ↦ klDivergence M q.1 q.2)) (θ, θ') =
      -∫ y, M.density θ y * (M.score i θ y * M.score j θ' y) ∂μ := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hev : bivPartialRight j (fun q ↦ klDivergence M q.1 q.2) =ᶠ[𝓝 (θ, θ')]
      fun q ↦ -∫ y, M.density q.1 y * M.score j q.2 y ∂μ := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ'⟩] with q hq
    exact bivPartialRight_klDivergence M hq.1 hq.2 j
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := M.local_density_mul_log_dom θ hθ θ' hθ' 2
  have hball_sub : Metric.ball (θ, θ') ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  let G : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y * M.score j q.2 y
  let F0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y * M.logLik q.2 y
  have hsm0 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F0 q y) U2 := fun y ↦
    ((M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.1).mul
      ((M.contDiffOn_logLik y).comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.2)
  have hG_eq : ∀ y, EqOn (fun q ↦ G q y)
      (fun q ↦ fderiv ℝ (fun r ↦ F0 r y) q (0, coordVec j)) U2 := by
    intro y q hq
    change M.density q.1 y * M.score j q.2 y =
      fderiv ℝ (fun r ↦ M.density r.1 y * M.logLik r.2 y) q (0, coordVec j)
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
      (M.domain.isOpen.mem_nhds hq.1)
    have hd2 := ((M.contDiffOn_logLik y).differentiableOn (by simp) q.2 hq.2).differentiableAt
      (M.domain.isOpen.mem_nhds hq.2)
    rw [fderiv_prod_mul_apply q hd1 hd2 (0, coordVec j)]
    simp only [map_zero, mul_zero, add_zero, RegularStatisticalModel.score_apply, coordVec_def]
  have hsmG : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G q y) U2 := fun y ↦
    (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j)).congr (hG_eq y)
  have hG_int : Integrable (G (θ, θ')) μ := by
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ :=
      M.local_density_mul_log_dom θ hθ θ' hθ' 1
    have hball1 : Metric.ball (θ, θ') ε₁ ⊆ U2 := by
      intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε₁_1 hq.1, hε₁_2 hq.2⟩
    obtain ⟨hint, _⟩ := fderiv_integral_biv_apply hU2
      (fun q hq ↦ (M.aesm_density q.1 hq.1).mul
        (M.aesm_density q.2 hq.2).aemeasurable.log.aestronglyMeasurable)
      hsm0 ⟨hθ, hθ'⟩ hε₁_pos hball1 (integrable_density_mul_logLik M hθ hθ') hB₁_int
      (fun y q hq ↦ by
        rw [← ball_prod_same] at hq
        simpa [norm_iteratedFDeriv_one] using hB₁_le y q.1 hq.1 q.2 hq.2)
      (0, coordVec j)
    exact hint.congr (ae_of_all _ fun y ↦ (hG_eq y ⟨hθ, hθ'⟩).symm)
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2
    (fun q hq ↦ (M.aesm_density q.1 hq.1).mul (M.aesm_score hq.2 j))
    hsmG ⟨hθ, hθ'⟩ hε_pos hball_sub hG_int
    (hB_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖)
    (fun y q hq ↦ by
      have hqU : q ∈ U2 := hball_sub hq
      have hfeq : fderiv ℝ (fun r ↦ G r y) q =
          fderiv ℝ (fun r ↦ fderiv ℝ (fun s ↦ F0 s y) r (0, coordVec j)) q := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU2.mem_nhds hqU] with r hr
        exact hG_eq y hr
      have hnorm : ‖fderiv ℝ (fun r ↦ G r y) q‖ ≤
          ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖ * B y := by
        rw [hfeq]
        refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) hqU _).trans ?_
        rw [← ball_prod_same] at hq
        exact mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _)
      exact hnorm)
    (coordVec i, 0)
  have hpt : ∀ y, fderiv ℝ (fun r ↦ G r y) (θ, θ') (coordVec i, 0) =
      M.density θ y * (M.score i θ y * M.score j θ' y) := by
    intro y
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    have hd2 := ((M.contDiffOn_score j y).differentiableOn (by simp) θ' hθ').differentiableAt
      (M.domain.isOpen.mem_nhds hθ')
    change fderiv ℝ (fun r ↦ M.density r.1 y * M.score j r.2 y) (θ, θ') (coordVec i, 0) = _
    rw [fderiv_prod_mul_apply (θ, θ') hd1 hd2 (coordVec i, 0)]
    simp only [map_zero, mul_zero, zero_add]
    have hsc : fderiv ℝ (fun x ↦ M.density x y) θ (coordVec i) =
        M.density θ y * M.score i θ y := by
      rw [coordVec_def]; exact (M.density_mul_score hθ i y).symm
    rw [hsc]; ring
  rw [bivPartialLeft_def, hev.fderiv_eq]
  change (fderiv ℝ (-(fun q ↦ ∫ y, G q y ∂μ)) (θ, θ')) (coordVec i, 0) = _
  rw [fderiv_neg, neg_apply]
  congr 1
  exact hfd.trans (integral_congr_ae (ae_of_all _ hpt))

/-- **Eguchi metric of Kullback–Leibler divergence**:
`({}^{KL} g)_{ij}(θ) = {}^{\mathrm{F}} g_{ij}(θ)` for all `θ ∈ M.domain`. -/
theorem eguchiMetricMatrix_klDivergence {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    eguchiMetricMatrix (fun q ↦ klDivergence M q.1 q.2) θ = M.fisherMatrix θ := by
  ext i j
  rw [eguchiMetricMatrix_apply, bivPartialLeft_bivPartialRight_klDivergence M hθ hθ i j,
    neg_neg, RegularStatisticalModel.fisherMatrix_apply, RegularStatisticalModel.expect_apply]

/-- **Eguchi primal connection of Kullback–Leibler divergence**:
`({}^{KL} Γ)_{ijk}(θ) = {}^{(e)}Γ_{ijk}(θ) + C_{ijk}(θ) = {}^{(m)}Γ_{ijk}(θ)` on `M.domain`. -/
theorem eguchiPrimalChristoffel1_klDivergence {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    eguchiPrimalChristoffel1 (fun q ↦ klDivergence M q.1 q.2) θ i j k =
      M.mixChristoffel1 θ i j k := by
  let U2 := (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hev : bivPartialLeft j (bivPartialRight k (fun q ↦ klDivergence M q.1 q.2)) =ᶠ[𝓝 (θ, θ)]
      -(fun q ↦ ∫ y, fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y ∂μ) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    rw [bivPartialLeft_bivPartialRight_klDivergence M hq.1 hq.2 j k]
    dsimp only [Pi.neg_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsc : fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) =
        M.density q.1 y * M.score j q.1 y := by
      rw [coordVec_def]; exact (M.density_mul_score hq.1 j y).symm
    rw [hsc]; ring
  have hsm0 : ∀ y, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        M.density q.1 y * M.logLik q.2 y) U2 := fun y ↦
    ((M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.1).mul
      ((M.contDiffOn_logLik y).comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.2)
  have hG_eq : ∀ y, EqOn
      (fun q ↦ fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y)
      (fun q ↦ fderiv ℝ (fun s ↦ fderiv ℝ
        (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          M.density r.1 y * M.logLik r.2 y) s (0, coordVec k)) q (coordVec j, 0))
      U2 := by
    intro y q hq
    have h1 : EqOn (fun s ↦ fderiv ℝ
        (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          M.density r.1 y * M.logLik r.2 y) s (0, coordVec k))
        (fun s ↦ M.density s.1 y * M.score k s.2 y) U2 := by
      intro s hs
      have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) s.1 hs.1).differentiableAt
        (M.domain.isOpen.mem_nhds hs.1)
      have hd2 := ((M.contDiffOn_logLik y).differentiableOn (by simp) s.2 hs.2).differentiableAt
        (M.domain.isOpen.mem_nhds hs.2)
      change fderiv ℝ (fun r ↦ M.density r.1 y * M.logLik r.2 y) s (0, coordVec k) =
        M.density s.1 y * M.score k s.2 y
      rw [fderiv_prod_mul_apply s hd1 hd2 (0, coordVec k)]
      simp only [map_zero, mul_zero, add_zero, RegularStatisticalModel.score_apply, coordVec_def]
    have hfeq : fderiv ℝ (fun s ↦ fderiv ℝ
        (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          M.density r.1 y * M.logLik r.2 y) s (0, coordVec k)) q =
        fderiv ℝ (fun s ↦ M.density s.1 y * M.score k s.2 y) q := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds hq] with s hs; exact h1 hs
    change fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y =
      fderiv ℝ (fun s ↦ fderiv ℝ
        (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          M.density r.1 y * M.logLik r.2 y) s (0, coordVec k)) q (coordVec j, 0)
    rw [hfeq]
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
      (M.domain.isOpen.mem_nhds hq.1)
    have hd2 := ((M.contDiffOn_score k y).differentiableOn (by simp) q.2 hq.2).differentiableAt
      (M.domain.isOpen.mem_nhds hq.2)
    rw [fderiv_prod_mul_apply q hd1 hd2 (coordVec j, 0)]
    simp only [map_zero]
    ring
  have hsmG : ∀ y, ContDiffOn ℝ ∞
      (fun q ↦ fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y) U2 :=
    fun y ↦ (contDiffOn_biv_fderiv hU2 (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec k))
      (coordVec j, 0)).congr (hG_eq y)
  have hmeasG : ∀ q ∈ U2, AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y) μ :=
    fun q hq ↦ by
      have heq : (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) * M.score k q.2 y) =
          fun y ↦ M.density q.1 y * (M.score j q.1 y * M.score k q.2 y) := by
        ext y
        have hsc : fderiv ℝ (fun z ↦ M.density z y) q.1 (coordVec j) =
            M.density q.1 y * M.score j q.1 y := by
          rw [coordVec_def]; exact (M.density_mul_score hq.1 j y).symm
        rw [hsc]; ring
      rw [heq]
      exact (M.aesm_density q.1 hq.1).mul ((M.aesm_score hq.1 j).mul (M.aesm_score hq.2 k))
  have hG_int : Integrable
      (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) θ (coordVec j) * M.score k θ y) μ := by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) θ (coordVec j) * M.score k θ y) =
        fun y ↦ M.density θ y * (M.score j θ y * M.score k θ y) := by
      ext y
      have hsc : fderiv ℝ (fun z ↦ M.density z y) θ (coordVec j) =
          M.density θ y * M.score j θ y := by
        rw [coordVec_def]; exact (M.density_mul_score hθ j y).symm
      rw [hsc]; ring
    rw [heq]; exact M.integrable_density_mul_score_mul_score hθ j k
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := M.local_density_mul_log_dom θ hθ θ hθ 3
  have hball_sub : Metric.ball (θ, θ) ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2 hmeasG hsmG ⟨hθ, hθ⟩ hε_pos hball_sub
    hG_int (hB_int.const_mul (‖(coordVec j, (0 : EuclideanSpace ℝ (Fin n)))‖ *
      ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec k)‖))
    (fun y q hq ↦ by
      have hqU : q ∈ U2 := hball_sub hq
      have hfeq : fderiv ℝ
          (fun r ↦ fderiv ℝ (fun z ↦ M.density z y) r.1 (coordVec j) * M.score k r.2 y) q =
          fderiv ℝ (fun r ↦ fderiv ℝ (fun s ↦ fderiv ℝ
            (fun t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              M.density t.1 y * M.logLik t.2 y) s (0, coordVec k)) r
            (coordVec j, 0)) q := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU2.mem_nhds hqU] with r hr; exact hG_eq y hr
      rw [hfeq]
      refine (norm_fderiv_biv_fderiv2_le hU2 (hsm0 y) hqU _ _).trans ?_
      rw [← ball_prod_same] at hq
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _)) (norm_nonneg _))
    (coordVec i, 0)
  have hpt : ∀ y, fderiv ℝ
      (fun r ↦ fderiv ℝ (fun z ↦ M.density z y) r.1 (coordVec j) * M.score k r.2 y)
      (θ, θ) (coordVec i, 0) =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) * M.score k θ y := by
    intro y
    have hsm_d := contDiffOn_biv_fderiv M.domain.isOpen (M.contDiffOn_density y) (coordVec j)
    have hd1 := ((hsm_d.differentiableOn (by simp)) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    have hd2 := ((M.contDiffOn_score k y).differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    rw [fderiv_prod_mul_apply (θ, θ) hd1 hd2 (coordVec i, 0)]
    simp only [map_zero, coordVec_def]
    ring
  rw [eguchiPrimalChristoffel1_def, bivPartialLeft_def, hev.fderiv_eq, fderiv_neg, neg_apply,
    neg_neg, hfd, integral_congr_ae (ae_of_all _ hpt),
    ← M.mixChristoffel1_eq_integral_fderiv2_density hθ i j k]

/-- **Eguchi dual connection of Kullback–Leibler divergence**:
`({}^{KL*} Γ)_{ijk}(θ) = {}^{(e)}Γ_{ijk}(θ)` on `M.domain`. -/
theorem eguchiDualChristoffel1_klDivergence {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    eguchiDualChristoffel1 (fun q ↦ klDivergence M q.1 q.2) θ i j k =
      M.expChristoffel1 θ i j k := by
  let U2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  let F0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y * M.logLik q.2 y
  let G1 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y * M.score j q.2 y
  let G2 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Y → ℝ :=
    fun q y ↦ M.density q.1 y * M.logLikHess i j q.2 y
  have hsm0 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ F0 q y) U2 := fun y ↦
    ((M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.1).mul
      ((M.contDiffOn_logLik y).comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ U2) ↦ hq.2)
  have hmeasG1 : ∀ q ∈ U2, AEStronglyMeasurable (G1 q) μ :=
    fun q hq ↦ (M.aesm_density q.1 hq.1).mul (M.aesm_score hq.2 j)
  have hmeasG2 : ∀ q ∈ U2, AEStronglyMeasurable (G2 q) μ :=
    fun q hq ↦ (M.aesm_density q.1 hq.1).mul (M.aesm_logLikHess hq.2 i j)
  have hG1_eq : ∀ y, EqOn (fun q ↦ G1 q y)
      (fun q ↦ fderiv ℝ (fun r ↦ F0 r y) q (0, coordVec j)) U2 := by
    intro y q hq
    change M.density q.1 y * M.score j q.2 y =
      fderiv ℝ (fun r ↦ M.density r.1 y * M.logLik r.2 y) q (0, coordVec j)
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
      (M.domain.isOpen.mem_nhds hq.1)
    have hd2 := ((M.contDiffOn_logLik y).differentiableOn (by simp) q.2 hq.2).differentiableAt
      (M.domain.isOpen.mem_nhds hq.2)
    rw [fderiv_prod_mul_apply q hd1 hd2 (0, coordVec j)]
    simp only [map_zero, mul_zero, add_zero, RegularStatisticalModel.score_apply, coordVec_def]
  have hsmG1 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G1 q y) U2 := fun y ↦
    (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j)).congr (hG1_eq y)
  have hG2_eq : ∀ y, EqOn (fun q ↦ G2 q y)
      (fun q ↦ fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q (0, coordVec i))
      U2 := by
    intro y q hq
    have hfeq : fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q =
        fderiv ℝ (fun s ↦ G1 s y) q := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hU2.mem_nhds hq] with s hs; exact (hG1_eq y hs).symm
    change M.density q.1 y * M.logLikHess i j q.2 y =
      fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q (0, coordVec i)
    rw [hfeq]
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
      (M.domain.isOpen.mem_nhds hq.1)
    have hd2 := ((M.contDiffOn_score j y).differentiableOn (by simp) q.2 hq.2).differentiableAt
      (M.domain.isOpen.mem_nhds hq.2)
    change M.density q.1 y * M.logLikHess i j q.2 y =
      fderiv ℝ (fun s ↦ M.density s.1 y * M.score j s.2 y) q (0, coordVec i)
    rw [fderiv_prod_mul_apply q hd1 hd2 (0, coordVec i)]
    simp only [map_zero, mul_zero, add_zero, RegularStatisticalModel.logLikHess_apply, coordVec_def]
  have hsmG2 : ∀ y, ContDiffOn ℝ ∞ (fun q ↦ G2 q y) U2 := fun y ↦
    (contDiffOn_biv_fderiv hU2 (contDiffOn_biv_fderiv hU2 (hsm0 y) (0, coordVec j))
      (0, coordVec i)).congr (hG2_eq y)
  have hev_rr : bivPartialRight i (bivPartialRight j (fun q ↦ klDivergence M q.1 q.2)) =ᶠ[𝓝 (θ, θ)]
      -(fun q ↦ ∫ y, G2 q y ∂μ) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    obtain ⟨ε₁, hε₁_pos, hε₁_1, hε₁_2, B₁, hB₁_int, hB₁_le⟩ :=
      M.local_density_mul_log_dom q.1 hq.1 q.2 hq.2 2
    have hball1 : Metric.ball q ε₁ ⊆ U2 := by
      intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₁_1 hr.1, hε₁_2 hr.2⟩
    have hG1_int : Integrable (G1 q) μ := by
      obtain ⟨ε₀, hε₀_pos, hε₀_1, hε₀_2, B₀, hB₀_int, hB₀_le⟩ :=
        M.local_density_mul_log_dom q.1 hq.1 q.2 hq.2 1
      have hball0 : Metric.ball q ε₀ ⊆ U2 := by
        intro r hr; rw [← ball_prod_same] at hr; exact ⟨hε₀_1 hr.1, hε₀_2 hr.2⟩
      obtain ⟨hint, _⟩ := fderiv_integral_biv_apply hU2
        (fun r hr ↦ (M.aesm_density r.1 hr.1).mul
          (M.aesm_density r.2 hr.2).aemeasurable.log.aestronglyMeasurable)
        hsm0 hq hε₀_pos hball0 (integrable_density_mul_logLik M hq.1 hq.2) hB₀_int
        (fun y r hr ↦ by
          rw [← ball_prod_same] at hr
          simpa [norm_iteratedFDeriv_one] using hB₀_le y r.1 hr.1 r.2 hr.2)
        (0, coordVec j)
      exact hint.congr (ae_of_all _ fun y ↦ (hG1_eq y hq).symm)
    obtain ⟨_, hfd1⟩ := fderiv_integral_biv_apply hU2 hmeasG1
      hsmG1 hq hε₁_pos hball1 hG1_int
      (hB₁_int.const_mul ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖)
      (fun y r hr ↦ by
        have hrU : r ∈ U2 := hball1 hr
        have hfeq : fderiv ℝ (fun s ↦ G1 s y) r =
            fderiv ℝ (fun s ↦ fderiv ℝ (fun t ↦ F0 t y) s (0, coordVec j)) r := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hU2.mem_nhds hrU] with s hs; exact hG1_eq y hs
        rw [hfeq]
        refine (norm_fderiv_biv_fderiv_le hU2 (hsm0 y) hrU _).trans ?_
        rw [← ball_prod_same] at hr
        exact mul_le_mul_of_nonneg_left (hB₁_le y r.1 hr.1 r.2 hr.2) (norm_nonneg _))
      (0, coordVec i)
    have hev_q : bivPartialRight j (fun r ↦ klDivergence M r.1 r.2) =ᶠ[𝓝 q]
        -(fun r ↦ ∫ y, G1 r y ∂μ) := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      exact bivPartialRight_klDivergence M hr.1 hr.2 j
    rw [bivPartialRight_def, hev_q.fderiv_eq, fderiv_neg, neg_apply, hfd1]
    dsimp only [Pi.neg_apply]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      have hfeq : fderiv ℝ (fun s ↦ G1 s y) q =
          fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F0 r y) s (0, coordVec j)) q := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU2.mem_nhds hq] with s hs; exact hG1_eq y hs
      have h := (hG2_eq y hq).symm
      dsimp only at h ⊢
      rw [hfeq]
      exact h)
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := M.local_density_mul_log_dom θ hθ θ hθ 3
  have hball_sub : Metric.ball (θ, θ) ε ⊆ U2 := by
    intro q hq; rw [← ball_prod_same] at hq; exact ⟨hε1 hq.1, hε2 hq.2⟩
  obtain ⟨_, hfd⟩ := fderiv_integral_biv_apply hU2 hmeasG2
    hsmG2 ⟨hθ, hθ⟩ hε_pos hball_sub (M.integrable_density_mul_logLikHess hθ i j)
    (hB_int.const_mul (‖((0 : EuclideanSpace ℝ (Fin n)), coordVec i)‖ *
      ‖((0 : EuclideanSpace ℝ (Fin n)), coordVec j)‖))
    (fun y q hq ↦ by
      have hqU : q ∈ U2 := hball_sub hq
      have hfeq : fderiv ℝ (fun r ↦ G2 r y) q =
          fderiv ℝ (fun r ↦ fderiv ℝ (fun s ↦ fderiv ℝ (fun t ↦ F0 t y) s (0, coordVec j)) r
            (0, coordVec i)) q := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU2.mem_nhds hqU] with r hr; exact hG2_eq y hr
      rw [hfeq]
      refine (norm_fderiv_biv_fderiv2_le hU2 (hsm0 y) hqU _ _).trans ?_
      rw [← ball_prod_same] at hq
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB_le y q.1 hq.1 q.2 hq.2) (norm_nonneg _)) (norm_nonneg _))
    (coordVec k, 0)
  have hpt : ∀ y, fderiv ℝ (fun r ↦ G2 r y) (θ, θ) (coordVec k, 0) =
      M.density θ y * (M.logLikHess i j θ y * M.score k θ y) := by
    intro y
    change fderiv ℝ (fun r ↦ M.density r.1 y * M.logLikHess i j r.2 y) (θ, θ) (coordVec k, 0) = _
    have hd1 := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    have hd2 := ((M.contDiffOn_logLikHess i j y).differentiableOn (by simp) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
    rw [fderiv_prod_mul_apply (θ, θ) hd1 hd2 (coordVec k, 0)]
    simp only [map_zero, mul_zero, zero_add]
    have hsc : fderiv ℝ (fun x ↦ M.density x y) θ (coordVec k) =
        M.density θ y * M.score k θ y := by
      rw [coordVec_def]; exact (M.density_mul_score hθ k y).symm
    rw [hsc]; ring
  rw [eguchiDualChristoffel1_def, bivPartialLeft_def, hev_rr.fderiv_eq, fderiv_neg, neg_apply,
    neg_neg, hfd, integral_congr_ae (ae_of_all _ hpt),
    RegularStatisticalModel.expChristoffel1_apply, RegularStatisticalModel.expect_apply]

/-- `IsStatisticalDivergenceOn M.domain (fun q ↦ klDivergence M q.1 q.2)` whenever the density map
`θ ↦ M.density θ` separates distinct points of `M.domain` up to `μ`-a.e. equality. -/
theorem isStatisticalDivergenceOn_klDivergence
    (hinj : ∀ θ ∈ M.domain, ∀ θ' ∈ M.domain, M.density θ =ᵐ[μ] M.density θ' → θ = θ') :
    IsStatisticalDivergenceOn M.domain (fun q ↦ klDivergence M q.1 q.2) where
  nonneg _ hθ _ hθ' := klDivergence_nonneg M hθ hθ'
  eq_zero_iff θ hθ θ' hθ' :=
    ⟨fun h0 ↦ hinj θ hθ θ' hθ' ((klDivergence_eq_zero_iff_ae_eq M hθ hθ').mp h0),
      fun heq ↦ heq ▸ klDivergence_self M θ⟩
  contDiffOn := contDiffOn_klDivergence M
  posDef_eguchiMetric θ hθ := by
    rw [eguchiMetricMatrix_klDivergence M hθ]; exact M.fisherMatrix_posDef hθ

end KLDivergence

section KLConnections

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (M : RegularStatisticalModel n Y μ)

/-- Second-kind Eguchi primal Christoffel symbols of Kullback–Leibler divergence equal the
mixture connection coefficients: `({}^{KL} Γ)^k_{ij}(θ) = {}^{(m)}Γ^k_{ij}(θ)`. -/
theorem eguchiPrimalChristoffel2_klDivergence {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    eguchiPrimalChristoffel2 (fun q ↦ klDivergence M q.1 q.2) θ i j k =
      M.mixChristoffel2 θ k i j := by
  simp only [eguchiPrimalChristoffel2_def, RegularStatisticalModel.mixChristoffel2_apply,
    raiseChristoffel_def, eguchiMetricMatrix_klDivergence M hθ,
    eguchiPrimalChristoffel1_klDivergence M hθ]

/-- Second-kind Eguchi dual Christoffel symbols of Kullback–Leibler divergence equal the
exponential connection coefficients: `({}^{KL*} Γ)^k_{ij}(θ) = {}^{(e)}Γ^k_{ij}(θ)`. -/
theorem eguchiDualChristoffel2_klDivergence {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    eguchiDualChristoffel2 (fun q ↦ klDivergence M q.1 q.2) θ i j k =
      M.expChristoffel2 θ k i j := by
  simp only [eguchiDualChristoffel2_def, RegularStatisticalModel.expChristoffel2_apply,
    raiseChristoffel_def, eguchiMetricMatrix_klDivergence M hθ,
    eguchiDualChristoffel1_klDivergence M hθ]

/-- Connection-level KL primal identification:
`{}^{\mathrm{KL}}\nabla = {}^{(m)}\nabla` on `M.domain`. -/
theorem klPrimalConnection_eq :
    openChristoffelConnection M.domain
        (eguchiPrimalChristoffel2 (fun q ↦ klDivergence M q.1 q.2)) =
      openChristoffelConnection M.domain (fun θ i j k ↦ M.mixChristoffel2 θ k i j) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiPrimalChristoffel2_klDivergence M x.2]

/-- Connection-level KL dual identification:
`{}^{\mathrm{KL}^*}\nabla = {}^{(e)}\nabla` on `M.domain`. -/
theorem klDualConnection_eq :
    openChristoffelConnection M.domain
        (eguchiDualChristoffel2 (fun q ↦ klDivergence M q.1 q.2)) =
      openChristoffelConnection M.domain (fun θ i j k ↦ M.expChristoffel2 θ k i j) := by
  ext Y x v
  apply (openTangentEquiv x).injective
  ext k
  simp only [openTangentEquiv_openChristoffelConnection,
    eguchiDualChristoffel2_klDivergence M x.2]

/-- Levi-Civita connection decomposition:
`Γ^{LC}_{ijk} = (1 / 2) * ({}^{(m)}Γ_{ijk} + {}^{(e)}Γ_{ijk}) = {}^{(m)}Γ_{ijk} - (1 / 2) C_{ijk}
= {}^{(e)}Γ_{ijk} + (1 / 2) C_{ijk}`. -/
theorem kl_leviCivita_midpoint {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    leviCivitaChristoffel1 M.fisherMatrix θ i j k =
        (1 / 2 : ℝ) * (M.mixChristoffel1 θ i j k + M.expChristoffel1 θ i j k) ∧
      leviCivitaChristoffel1 M.fisherMatrix θ i j k =
        M.mixChristoffel1 θ i j k - (1 / 2 : ℝ) * M.amariChentsov1 θ i j k ∧
      leviCivitaChristoffel1 M.fisherMatrix θ i j k =
        M.expChristoffel1 θ i j k + (1 / 2 : ℝ) * M.amariChentsov1 θ i j k := by
  have hmix : ∀ a b c, M.mixChristoffel1 θ a b c =
      M.expChristoffel1 θ a b c + M.amariChentsov1 θ a b c :=
    fun a b c ↦ M.mixChristoffel1_apply θ a b c
  have h1 : leviCivitaChristoffel1 M.fisherMatrix θ i j k =
      (1 / 2 : ℝ) * (M.mixChristoffel1 θ i j k + M.expChristoffel1 θ i j k) := by
    simp only [leviCivitaChristoffel1_def, coordPartial_def, coordVec_def]
    have hd1 := M.fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1 hθ i j k
    have hd2 := M.fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1 hθ j i k
    have hd3 := M.fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1 hθ k i j
    rw [M.mixChristoffel1_symm hθ j i k, M.expChristoffel1_symm hθ j k i, hmix i j k] at hd2
    rw [M.mixChristoffel1_symm hθ k i j, hmix i k j, M.amariChentsov1_swap23 θ i k j] at hd3
    rw [hmix i j k] at hd1 ⊢
    linarith
  have hmix0 := hmix i j k
  refine ⟨h1, ?_, ?_⟩ <;> linarith

end KLConnections

end Papers.arxiv_2506_12028
