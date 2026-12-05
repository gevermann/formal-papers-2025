module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03347.AveragingMosco

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Effective 1D Dirichlet Form and Isometric Projection Agreement

This module formalizes the limiting effective 1D weighted Sobolev Dirichlet form $(E, D(E))$ on
$L^2(\mathbb{R}, \mu_\infty)$, its completeness and density, and the exact projection agreement
$E_n(\Phi_n f) = E(f)$ from Section 4.3 of Ayala, Dirr, Pavliotis,
and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03347.effectiveDirichletForm`, `mem_effectiveDirichletForm_domain_iff`,
  `effectiveDirichletForm_bilinear_eq`, `dense_effectiveDirichletForm_domain`.
* `Papers.arxiv_2511_03347.locallyIntegrable_comp_fst`,
  `Papers.arxiv_2511_03347.hasWeakLineDerivOn_comp_fst`,
  `Papers.arxiv_2511_03347.eLpNorm_gibbs2D_mul_fst_eq`,
  `Papers.arxiv_2511_03347.hasWeakLineDerivOn_zero_snd_implies_lift`.
* `Papers.arxiv_2511_03347.liftEmbedding_mem_slowFast_iff`,
  `Papers.arxiv_2511_03347.projDirformagrees_bilinear`,
  `Papers.arxiv_2511_03347.projDirformagrees_eval`,
  `Papers.arxiv_2511_03347.liftFormEmbedding`.

## Source correspondence

Corresponds to `main.tex` lines `813-858` (§4.3).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 4.3.3: Effective 1D Dirichlet Form `(E, D(E))` -/

/-- Positivity of `effectiveSigma V σ₁ x` under confining $V$, positive continuous $\sigma_1$, and
slice integrability of $\sigma_1^2 e^{-V}$. -/
theorem effectiveSigma_pos {V σ₁ : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (x : ℝ) : 0 < effectiveSigma V σ₁ x := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  have hcont : Continuous (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) :=
    ((hσ₁_cont.comp (continuous_const.prodMk continuous_id)).pow 2).mul
      (Real.continuous_exp.comp (hV_cont.comp (continuous_const.prodMk continuous_id)).neg)
  rw [effectiveSigma_apply]
  exact Real.sqrt_pos.mpr
    (effectiveSigmaSq_pos (hV.marginalPartitionZ_pos x) hcont (hσ₁_int x)
      (fun y ↦ (hσ₁_pos x y).ne'))

private lemma iSup_ball_nat_eq_top_real :
    (⨆ R : ℕ, (⟨Metric.ball (0 : ℝ) ((R : ℝ) + 1), Metric.isOpen_ball⟩ : Opens ℝ)) = ⊤ := by
  apply SetLike.coe_injective
  rw [Opens.coe_iSup, Opens.coe_top, eq_univ_iff_forall]
  intro x
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨R, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩

private lemma measure_restrict_ball_le_smul_withDensity_1D {w : ℝ → ℝ≥0∞} {B : Set ℝ}
    (hBm : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x) :
    volume.restrict B ≤ (ENNReal.ofReal c)⁻¹ • (volume.withDensity w) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'),
    ← lintegral_indicator_one (hs.inter hBm), ← lintegral_indicator hs]
  refine lintegral_mono_ae ?_
  have hw' := ae_imp_of_ae_restrict hw
  filter_upwards [hw'] with x hx
  by_cases hxs : x ∈ s
  · by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem (Set.mem_inter hxs hxB),
        Set.indicator_of_mem hxs, Pi.one_apply]
      rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hx hxB) _
    · simp [hxs, hxB]
  · simp [hxs]

private lemma memLp_restrict_and_tendsto_lintegral_enorm_sub_1D {w : ℝ → ℝ≥0∞} {B : Set ℝ}
    (hBm : MeasurableSet B) (hBfin : volume B < ⊤) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x) :
    (∀ u : ℝ → ℝ, MemLp u 2 (volume.withDensity w) →
      IntegrableOn u B volume ∧
      ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤
        ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w)) := by
  intro u hu
  have hmeas_le := measure_restrict_ball_le_smul_withDensity_1D hBm hc hw
  have hc_ne_top : (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hu2 : MemLp u 2 (volume.restrict B) := (hu.smul_measure hc_ne_top).mono_measure hmeas_le
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin⟩
  have hu1 : MemLp u 1 (volume.restrict B) := hu2.mono_exponent one_le_two
  refine ⟨memLp_one_iff_integrable.mp hu1, ?_⟩
  have h1 : ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤ eLpNorm u 1 (volume.restrict B) :=
    lintegral_eNorm_le_eLpNorm_one
  have h2 : eLpNorm u 1 (volume.restrict B) ≤
      eLpNorm u 2 (volume.restrict B) * (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hu2.aestronglyMeasurable
  have h3 : (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) = (volume B) ^ (1 / 2 : ℝ) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; norm_num
  rw [h3] at h2
  have h4 : eLpNorm u 2 (volume.restrict B) ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w) := by
    have hm := eLpNorm_mono_measure u hmeas_le (p := 2)
    have hs := eLpNorm_smul_measure_le (ENNReal.ofReal c)⁻¹ u 2 (volume.withDensity w)
    have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, smul_eq_mul] at hs
    exact hm.trans hs
  calc ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤ eLpNorm u 1 (volume.restrict B) := h1
    _ ≤ eLpNorm u 2 (volume.restrict B) * (volume B) ^ (1 / 2 : ℝ) := h2
    _ ≤ (((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w)) *
          (volume B) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w) := by ring

private lemma tendsto_lintegral_enorm_sub_of_tendsto_lp_1D {w : ℝ → ℝ≥0∞} {B : Set ℝ}
    (hBm : MeasurableSet B) (hBfin : volume B < ⊤) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x)
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} (hu : ∀ k, MemLp (u k - u₀) 2 (volume.withDensity w))
    (hlim : Tendsto (fun k ↦ eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in B, ‖u k x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
  let K : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)
  have hle : ∀ k, ∫⁻ x in B, ‖u k x - u₀ x‖ₑ ∂volume ≤
      K * eLpNorm (u k - u₀) 2 (volume.withDensity w) := fun k ↦
    (memLp_restrict_and_tendsto_lintegral_enorm_sub_1D hBm hBfin hc hw (u k - u₀) (hu k)).2
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne)
  have hK0 : Tendsto (fun k ↦ K * eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK0 (fun _ ↦ by positivity) hle

private lemma isLocallyFiniteMeasure_marginalGibbsMeasure {V : ℝ → ℝ → ℝ} (Z_V : ℝ)
    (hZ_cont : Continuous (marginalPartitionZ V)) :
    IsLocallyFiniteMeasure (marginalGibbsMeasure V Z_V) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, _, hymax⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_const.mul hZ_cont).continuousOn
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  rw [marginalGibbsMeasure_def, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  have hle : ∫⁻ z in Metric.ball x 1,
      ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V z) ∂volume ≤
      ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V y) ∂volume :=
    setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
      (ae_of_all _ fun z hz ↦ ENNReal.ofReal_le_ofReal (hymax (Metric.ball_subset_closedBall hz)))
  rw [setLIntegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

private lemma hasWeakLineDerivOn_of_contDiff_1D {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    HasWeakLineDerivOn volume ⊤ φ (fun x ↦ lineDeriv ℝ φ x 1) 1 := by
  have hdiff : ∀ x ∈ ((⊤ : Opens ℝ) : Set ℝ), HasLineDerivAt ℝ φ (lineDeriv ℝ φ x 1) x 1 :=
    fun x _ ↦ ((hφ.differentiable (by simp) x).lineDifferentiableAt).hasLineDerivAt
  have hcont : Continuous (fun x ↦ lineDeriv ℝ φ x 1) := by
    have heq : (fun x ↦ lineDeriv ℝ φ x 1) = fun x ↦ fderiv ℝ φ x 1 :=
      funext fun x ↦ (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hφ.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hcont.locallyIntegrable.locallyIntegrableOn _) hdiff

private lemma hasCompactSupport_lineDeriv_1D {φ : ℝ → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ φ x 1) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦ ?_
  by_contra hnot
  exact hx (TauCeti.lineDeriv_of_notMem_tsupport hnot 1)

private noncomputable def effectiveSubmodule (V σ₁ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) :
    Submodule ℝ (Lp ℝ 2 (marginalGibbsMeasure V Z_V)) where
  carrier := {f : Lp ℝ 2 (marginalGibbsMeasure V Z_V) | ∃ df : ℝ → ℝ,
    HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) df 1 ∧
    MemLp (fun x ↦ effectiveSigma V σ₁ x * df x) 2 (marginalGibbsMeasure V Z_V)}
  zero_mem' := by
    refine ⟨0, ?_, by simp⟩
    exact hasWeakLineDerivOn_zero.congr_ae (ae_restrict_of_ae
      ((volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq
        (Lp.coeFn_zero ℝ 2 (marginalGibbsMeasure V Z_V)).symm))
  add_mem' := by
    rintro f g ⟨df, hfw, hfm⟩ ⟨dg, hgw, hgm⟩
    have hae : (f : ℝ → ℝ) + (g : ℝ → ℝ) =ᵐ[volume] ((f + g : Lp ℝ 2 _) : ℝ → ℝ) :=
      (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq (Lp.coeFn_add f g).symm
    refine ⟨df + dg, (hfw.add hgw).congr_ae (ae_restrict_of_ae hae), ?_⟩
    have heq : (fun x : ℝ ↦ effectiveSigma V σ₁ x * (df + dg) x) =
        (fun x ↦ effectiveSigma V σ₁ x * df x) + (fun x ↦ effectiveSigma V σ₁ x * dg x) :=
      funext fun x ↦ by simp [mul_add]
    rw [heq]; exact hfm.add hgm
  smul_mem' := by
    rintro c f ⟨df, hfw, hfm⟩
    have hae : c • (f : ℝ → ℝ) =ᵐ[volume] ((c • f : Lp ℝ 2 _) : ℝ → ℝ) :=
      (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq (Lp.coeFn_smul c f).symm
    refine ⟨c • df, (hfw.const_smul c).congr_ae (ae_restrict_of_ae hae), ?_⟩
    have heq : (fun x : ℝ ↦ effectiveSigma V σ₁ x * (c • df) x) =
        c • (fun x ↦ effectiveSigma V σ₁ x * df x) :=
      funext fun x ↦ by simp [smul_eq_mul]; ring
    rw [heq]; exact hfm.const_smul c

private noncomputable def effectiveGradFun (V σ₁ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (f : effectiveSubmodule V σ₁ Z_V hV hZ) :
    Lp ℝ 2 (marginalGibbsMeasure V Z_V) :=
  f.2.choose_spec.2.toLp _

private lemma effectiveGradFun_ae {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ} {hV : IsSlowFastConfining V}
    {hZ : 0 < Z_V} (f : effectiveSubmodule V σ₁ Z_V hV hZ) {df : ℝ → ℝ}
    (hf : HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) df 1) :
    (effectiveGradFun V σ₁ Z_V hV hZ f : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ effectiveSigma V σ₁ x * df x := by
  have huniq := f.2.choose_spec.1.ae_eq hf
  simp only [Opens.coe_top, Measure.restrict_univ] at huniq
  have hcoe := (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq
    f.2.choose_spec.2.coeFn_toLp
  filter_upwards [hcoe, huniq] with x hx hdx
  change (f.2.choose_spec.2.toLp _ : ℝ → ℝ) x = _ at hx
  rw [effectiveGradFun, hx, hdx]

private noncomputable def effectiveGrad (V σ₁ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) :
    effectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ] Lp ℝ 2 (marginalGibbsMeasure V Z_V) where
  toFun := effectiveGradFun V σ₁ Z_V hV hZ
  map_add' f g := by
    have hfw := f.2.choose_spec.1
    have hgw := g.2.choose_spec.1
    have hae0 : (f.1 : ℝ → ℝ) + (g.1 : ℝ → ℝ) =ᵐ[volume]
        ((f.1 + g.1 : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) : ℝ → ℝ) :=
      (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq (Lp.coeFn_add f.1 g.1).symm
    have hae : (f : ℝ → ℝ) + (g : ℝ → ℝ) =ᵐ[volume]
        ((f + g : effectiveSubmodule V σ₁ Z_V hV hZ) : ℝ → ℝ) := by
      simpa only [Submodule.coe_add] using hae0
    have hadd := (hfw.add hgw).congr_ae (ae_restrict_of_ae hae)
    have hfg := (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae (f + g) hadd)
    have hf := (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae f hfw)
    have hg := (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae g hgw)
    apply Lp.ext
    filter_upwards [hfg,
      Lp.coeFn_add (effectiveGradFun V σ₁ Z_V hV hZ f) (effectiveGradFun V σ₁ Z_V hV hZ g),
      hf, hg] with x hpfg haddLp hpf hpg
    rw [hpfg, haddLp]
    simp only [Pi.add_apply, hpf, hpg, mul_add]
  map_smul' c f := by
    have hfw := f.2.choose_spec.1
    have hae0 : c • (f.1 : ℝ → ℝ) =ᵐ[volume]
        ((c • f.1 : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) : ℝ → ℝ) :=
      (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq (Lp.coeFn_smul c f.1).symm
    have hae : c • (f : ℝ → ℝ) =ᵐ[volume]
        ((c • f : effectiveSubmodule V σ₁ Z_V hV hZ) : ℝ → ℝ) := by
      simpa only [Submodule.coe_smul] using hae0
    have hsm := (hfw.const_smul c).congr_ae (ae_restrict_of_ae hae)
    have hcf := (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae (c • f) hsm)
    have hf := (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae f hfw)
    apply Lp.ext
    filter_upwards [hcf, Lp.coeFn_smul c (effectiveGradFun V σ₁ Z_V hV hZ f),
      hf] with x hpcf hsmLp hpf
    rw [RingHom.id_apply, hpcf, hsmLp]
    simp only [Pi.smul_apply, smul_eq_mul, hpf]
    ring

private noncomputable def effectiveBilin (V σ₁ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) :
    effectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ]
      effectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g ↦
      ⟪effectiveGrad V σ₁ Z_V hV hZ f, effectiveGrad V σ₁ Z_V hV hZ g⟫_ℝ)
    (fun f₁ f₂ g ↦ by simp only [map_add, inner_add_left])
    (fun c f g ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun f g₁ g₂ ↦ by simp only [map_add, inner_add_right])
    (fun c f g ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul])

private lemma effective_weakLineDeriv_limit {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x)
    {u : ℕ → Lp ℝ 2 (marginalGibbsMeasure V Z_V)} {f₀ : Lp ℝ 2 (marginalGibbsMeasure V Z_V)}
    (hu : Tendsto u atTop (𝓝 f₀)) {du : ℕ → ℝ → ℝ}
    (hdu_weak : ∀ m, HasWeakLineDerivOn volume ⊤ (u m : ℝ → ℝ) (du m) 1)
    {gSeq : ℕ → Lp ℝ 2 (marginalGibbsMeasure V Z_V)} {g₀ : Lp ℝ 2 (marginalGibbsMeasure V Z_V)}
    (hg : Tendsto gSeq atTop (𝓝 g₀))
    (hg_eq : ∀ m, (gSeq m : ℝ → ℝ) =ᵐ[volume] fun x ↦ effectiveSigma V σ₁ x * du m x) :
    HasWeakLineDerivOn volume ⊤ (f₀ : ℝ → ℝ)
      (fun x ↦ g₀ x * (effectiveSigma V σ₁ x)⁻¹) 1 := by
  let d₀ : ℝ → ℝ := fun x ↦ g₀ x * (effectiveSigma V σ₁ x)⁻¹
  have hd_meas : AEStronglyMeasurable d₀ volume :=
    ((Lp.aestronglyMeasurable g₀).mono_ac
      (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ)).mul
        (hσeff_cont.inv₀ fun x ↦ (hσeff_pos x).ne').aestronglyMeasurable
  have hball : ∀ R : ℕ,
      HasWeakLineDerivOn volume ⟨Metric.ball 0 ((R : ℝ) + 1), Metric.isOpen_ball⟩
        (f₀ : ℝ → ℝ) d₀ 1 := fun R ↦ by
    have hK := isCompact_closedBall (0 : ℝ) ((R : ℝ) + 1)
    have hne : (Metric.closedBall (0 : ℝ) ((R : ℝ) + 1)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨pZ, _, hpZmin⟩ := hK.exists_isMinOn hne (continuous_const.mul hZ_cont).continuousOn
    obtain ⟨pw, _, hpwmin⟩ := hK.exists_isMinOn hne hσeff_cont.continuousOn
    let cV : ℝ := Z_V⁻¹ * marginalPartitionZ V pZ
    let cw : ℝ := effectiveSigma V σ₁ pw
    have hcV : 0 < cV := mul_pos (inv_pos.mpr hZ) (hV.marginalPartitionZ_pos pZ)
    have hcw : 0 < cw := hσeff_pos pw
    let B : Set ℝ := Metric.ball 0 ((R : ℝ) + 1)
    have hw_meas : ∀ᵐ x ∂(volume.restrict B),
        ENNReal.ofReal cV ≤ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦
        ENNReal.ofReal_le_ofReal (hpZmin (Metric.ball_subset_closedBall hx))
    have hBfin : volume B < ⊤ := measure_ball_lt_top
    have hf₀_mem_wd : MemLp (f₀ : ℝ → ℝ) 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x)) := by
      rw [← marginalGibbsMeasure_def]; exact Lp.memLp f₀
    have hf₀_loc : LocallyIntegrableOn (f₀ : ℝ → ℝ)
        (⟨B, Metric.isOpen_ball⟩ : Opens ℝ) volume :=
      ((memLp_restrict_and_tendsto_lintegral_enorm_sub_1D Metric.isOpen_ball.measurableSet hBfin hcV
        hw_meas f₀ hf₀_mem_wd).1).locallyIntegrableOn
    have hd_mem : MemLp d₀ 2 (volume.restrict B) := by
      have hg2 : MemLp g₀ 2 (volume.restrict B) := by
        have hle := measure_restrict_ball_le_smul_withDensity_1D Metric.isOpen_ball.measurableSet
          hcV hw_meas
        exact ((Lp.memLp g₀).smul_measure
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne')).mono_measure
          (by simpa [marginalGibbsMeasure_def] using hle)
      refine ((hg2.const_mul cw⁻¹).mono hd_meas.restrict ?_)
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hpw_le : cw ≤ effectiveSigma V σ₁ x := hpwmin (Metric.ball_subset_closedBall hx)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hσeff_pos x), mul_comm,
        Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hcw)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcw hpw_le) (abs_nonneg _)
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin⟩
    have hd_loc : LocallyIntegrableOn d₀ (⟨B, Metric.isOpen_ball⟩ : Opens ℝ) volume :=
      IntegrableOn.locallyIntegrableOn
        (memLp_one_iff_integrable.mp (hd_mem.mono_exponent one_le_two))
    have hlim_f : Tendsto (fun m ↦ ∫⁻ x in B, ‖(u m : ℝ → ℝ) x - f₀ x‖ₑ ∂volume)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun m ↦ eLpNorm ((u m : ℝ → ℝ) - (f₀ : ℝ → ℝ)) 2
          (marginalGibbsMeasure V Z_V)) atTop (𝓝 0) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu
        simpa using hu
      refine tendsto_lintegral_enorm_sub_of_tendsto_lp_1D Metric.isOpen_ball.measurableSet hBfin hcV
        hw_meas (fun m ↦ by
          rw [← marginalGibbsMeasure_def]; exact (Lp.memLp (u m)).sub (Lp.memLp f₀)) ?_
      simpa [marginalGibbsMeasure_def] using ht
    have hlim_d : Tendsto (fun m ↦ ∫⁻ x in B, ‖du m x - d₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
      have ht_g : Tendsto (fun m ↦ eLpNorm ((gSeq m : ℝ → ℝ) - (g₀ : ℝ → ℝ)) 2
          (marginalGibbsMeasure V Z_V)) atTop (𝓝 0) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
        simpa using hg
      have ht_B := tendsto_lintegral_enorm_sub_of_tendsto_lp_1D Metric.isOpen_ball.measurableSet
        hBfin hcV hw_meas
        (fun m ↦ by rw [← marginalGibbsMeasure_def]; exact (Lp.memLp (gSeq m)).sub (Lp.memLp g₀))
        (by simpa [marginalGibbsMeasure_def] using ht_g)
      have hmono : ∀ m, ∫⁻ x in B, ‖du m x - d₀ x‖ₑ ∂volume ≤
          ENNReal.ofReal cw⁻¹ * ∫⁻ x in B, ‖(gSeq m : ℝ → ℝ) x - g₀ x‖ₑ ∂volume := fun m ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet ?_
        filter_upwards [hg_eq m] with x hcp hxB
        have hpw_le : cw ≤ effectiveSigma V σ₁ x := hpwmin (Metric.ball_subset_closedBall hxB)
        have heq : du m x - d₀ x =
            (effectiveSigma V σ₁ x)⁻¹ * ((gSeq m : ℝ → ℝ) x - g₀ x) := by
          dsimp [d₀]
          rw [hcp, mul_sub, ← mul_assoc, inv_mul_cancel₀ (hσeff_pos x).ne', one_mul, mul_comm]
        rw [heq, eNorm_mul, ← ofReal_norm ((effectiveSigma V σ₁ x)⁻¹), Real.norm_eq_abs, abs_inv,
          abs_of_pos (hσeff_pos x)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hcw hpw_le)) _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ by positivity) hmono
      simpa [mul_zero] using ENNReal.Tendsto.const_mul ht_B (Or.inr ENNReal.ofReal_ne_top)
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hf₀_loc hd_loc
      (fun m ↦ (hdu_weak m).mono (le_top)) hlim_f hlim_d
  rw [← iSup_ball_nat_eq_top_real, TauCeti.hasWeakLineDerivOn_iSup_iff]
  exact hball

private lemma effective_complete_aux {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x)
    (u : ℕ → effectiveSubmodule V σ₁ Z_V hV hZ)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      ‖(u m : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) -
          (u k : Lp ℝ 2 (marginalGibbsMeasure V Z_V))‖ ^ 2 +
        effectiveBilin V σ₁ Z_V hV hZ (u m - u k) (u m - u k) < ε) :
    ∃ u₀ : effectiveSubmodule V σ₁ Z_V hV hZ,
      Tendsto (fun m ↦ (u m : Lp ℝ 2 (marginalGibbsMeasure V Z_V))) atTop
        (𝓝 (u₀ : Lp ℝ 2 (marginalGibbsMeasure V Z_V))) ∧
      Tendsto (fun m ↦ effectiveBilin V σ₁ Z_V hV hZ (u m - u₀) (u m - u₀))
        atTop (𝓝 0) := by
  let gSeq : ℕ → Lp ℝ 2 (marginalGibbsMeasure V Z_V) := fun m ↦
    effectiveGrad V σ₁ Z_V hV hZ (u m)
  have hbilin_sq : ∀ f : effectiveSubmodule V σ₁ Z_V hV hZ,
      effectiveBilin V σ₁ Z_V hV hZ f f = ‖effectiveGrad V σ₁ Z_V hV hZ f‖ ^ 2 := fun f ↦ by
    change ⟪effectiveGrad V σ₁ Z_V hV hZ f, effectiveGrad V σ₁ Z_V hV hZ f⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
  have hcu : CauchySeq (fun m ↦ (u m : Lp ℝ 2 (marginalGibbsMeasure V Z_V))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    have hnn := sq_nonneg ‖effectiveGrad V σ₁ Z_V hV hZ (u m - u k)‖
    rw [hbilin_sq] at hlt
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by linarith)
  have hcg : CauchySeq gSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt := hN m hm k hk
    rw [hbilin_sq, map_sub] at hlt
    rw [dist_eq_norm]
    have h1 := sq_nonneg ‖(u m : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) - (u k : Lp ℝ 2 _)‖
    exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by dsimp [gSeq]; linarith)
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcu
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcg
  let df₀ : ℝ → ℝ := fun x ↦ g₀ x * (effectiveSigma V σ₁ x)⁻¹
  have hweak : HasWeakLineDerivOn volume ⊤ (f₀ : ℝ → ℝ) df₀ 1 :=
    effective_weakLineDeriv_limit hV hZ hZ_cont hσeff_cont hσeff_pos
      hf₀ (fun m ↦ (u m).2.choose_spec.1) hg₀
      (fun m ↦ effectiveGradFun_ae (u m) (u m).2.choose_spec.1)
  have hmem : MemLp (fun x ↦ effectiveSigma V σ₁ x * df₀ x) 2
      (marginalGibbsMeasure V Z_V) := by
    refine (Lp.memLp g₀).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [df₀]
    rw [mul_left_comm, mul_inv_cancel₀ (hσeff_pos x).ne', mul_one]
  let u₀ : effectiveSubmodule V σ₁ Z_V hV hZ := ⟨f₀, ⟨df₀, hweak, hmem⟩⟩
  refine ⟨u₀, hf₀, ?_⟩
  have hg_u₀ : effectiveGrad V σ₁ Z_V hV hZ u₀ = g₀ := by
    apply Lp.ext
    filter_upwards [(marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae u₀ hweak)] with x hx
    change (effectiveGradFun V σ₁ Z_V hV hZ u₀ : ℝ → ℝ) x = (g₀ : ℝ → ℝ) x
    rw [hx]
    dsimp [df₀]
    rw [mul_left_comm, mul_inv_cancel₀ (hσeff_pos x).ne', mul_one]
  have h1 : Tendsto (fun m ↦ ‖effectiveGrad V σ₁ Z_V hV hZ (u m - u₀)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [map_sub, hg_u₀]
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hg₀).pow 2)
  exact h1.congr fun m ↦ Eq.symm (by rw [hbilin_sq])

/-- Weighted effective 1D Dirichlet form $(E, D(E))$ on $L^2(\mathbb{R}, \mu_\infty)$ with
diffusion weight $\bar{\sigma}_1^2(x)$. -/
noncomputable def effectiveDirichletForm (V σ₁ : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x) :
    Variational.ClosedQuadraticForm (Lp ℝ 2 (marginalGibbsMeasure V Z_V)) where
  domain := effectiveSubmodule V σ₁ Z_V hV hZ
  bilinear := effectiveBilin V σ₁ Z_V hV hZ
  symm f g := by
    change ⟪effectiveGrad V σ₁ Z_V hV hZ f, effectiveGrad V σ₁ Z_V hV hZ g⟫_ℝ =
      ⟪effectiveGrad V σ₁ Z_V hV hZ g, effectiveGrad V σ₁ Z_V hV hZ f⟫_ℝ
    exact real_inner_comm _ _
  nonneg f := by
    change 0 ≤ ⟪effectiveGrad V σ₁ Z_V hV hZ f, effectiveGrad V σ₁ Z_V hV hZ f⟫_ℝ
    exact real_inner_self_nonneg
  complete := effective_complete_aux hV hZ hZ_cont hσeff_cont hσeff_pos

/-- Membership characterization for `(effectiveDirichletForm ...).domain`. -/
theorem mem_effectiveDirichletForm_domain_iff {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV : IsSlowFastConfining V} {hZ : 0 < Z_V} {hZ_cont : Continuous (marginalPartitionZ V)}
    {hσeff_cont : Continuous (effectiveSigma V σ₁)}
    {hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x}
    (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :
    f ∈ (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).domain ↔
      ∃ df : ℝ → ℝ, HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) df 1 ∧
        MemLp (fun x ↦ effectiveSigma V σ₁ x * df x) 2 (marginalGibbsMeasure V Z_V) := by
  rfl

/-- Explicit integral representation of the bilinear form of `effectiveDirichletForm`:
$E(f, g) = \int_{\mathbb{R}} \bar{\sigma}_1^2(x)\,df(x)\,dg(x)\,\mu_\infty(dx)$. -/
theorem effectiveDirichletForm_bilinear_eq {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    {hV : IsSlowFastConfining V} {hZ : 0 < Z_V} {hZ_cont : Continuous (marginalPartitionZ V)}
    {hσeff_cont : Continuous (effectiveSigma V σ₁)}
    {hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x}
    {f g : (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).domain}
    {df dg : ℝ → ℝ}
    (hf : HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) df 1)
    (hg : HasWeakLineDerivOn volume ⊤ (g : ℝ → ℝ) dg 1) :
    (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).bilinear f g =
      ∫ x : ℝ, effectiveSigmaSq V σ₁ x * (df x * dg x) ∂(marginalGibbsMeasure V Z_V) := by
  let f' : effectiveSubmodule V σ₁ Z_V hV hZ := f
  let g' : effectiveSubmodule V σ₁ Z_V hV hZ := g
  change ⟪effectiveGrad V σ₁ Z_V hV hZ f', effectiveGrad V σ₁ Z_V hV hZ g'⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae f' hf),
    (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (effectiveGradFun_ae g' hg)] with x h1x h2x
  simp only [RCLike.inner_apply, conj_trivial]
  change (effectiveGradFun V σ₁ Z_V hV hZ g' : ℝ → ℝ) x *
    (effectiveGradFun V σ₁ Z_V hV hZ f' : ℝ → ℝ) x = _
  rw [h1x, h2x]
  calc (effectiveSigma V σ₁ x * dg x) * (effectiveSigma V σ₁ x * df x)
      = effectiveSigma V σ₁ x ^ 2 * (df x * dg x) := by ring
    _ = effectiveSigmaSq V σ₁ x * (df x * dg x) := by rw [effectiveSigma_sq]

/-- Every compactly supported smooth function on $\mathbb{R}$ belongs to
`(effectiveDirichletForm ...).domain`. -/
theorem contDiff_hasCompactSupport_mem_effectiveDirichletForm_domain {V σ₁ : ℝ → ℝ → ℝ}
    {Z_V : ℝ} {hV : IsSlowFastConfining V} {hZ : 0 < Z_V}
    {hZ_cont : Continuous (marginalPartitionZ V)}
    {hσeff_cont : Continuous (effectiveSigma V σ₁)}
    {hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x}
    {f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)} {g : ℝ → ℝ}
    (hg : f =ᵐ[marginalGibbsMeasure V Z_V] g) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ∞ g) :
    f ∈ (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).domain := by
  rw [mem_effectiveDirichletForm_domain_iff]
  have : IsLocallyFiniteMeasure (marginalGibbsMeasure V Z_V) :=
    isLocallyFiniteMeasure_marginalGibbsMeasure Z_V hZ_cont
  have hae : g =ᵐ[volume] (f : ℝ → ℝ) :=
    (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq hg.symm
  have hdx : HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) (fun x ↦ lineDeriv ℝ g x 1) 1 :=
    (hasWeakLineDerivOn_of_contDiff_1D hgd).congr_ae (ae_restrict_of_ae hae)
  have hcont_d : Continuous (fun x ↦ lineDeriv ℝ g x 1) := by
    have heq : (fun x ↦ lineDeriv ℝ g x 1) = fun x ↦ fderiv ℝ g x 1 :=
      funext fun x ↦ (hgd.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]; exact (hgd.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨_, hdx, ?_⟩
  exact (hσeff_cont.mul hcont_d).memLp_of_hasCompactSupport
    ((hasCompactSupport_lineDeriv_1D hgc).mul_left)

/-- The domain of `effectiveDirichletForm` is dense in $L^2(\mathbb{R}, \mu_\infty)$. -/
theorem dense_effectiveDirichletForm_domain {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x) :
    Dense ((effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).domain :
      Set (Lp ℝ 2 (marginalGibbsMeasure V Z_V))) := by
  have := isFiniteMeasure_marginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top).mono ?_
  rintro f ⟨g, hg, hgc, hgd⟩
  exact contDiff_hasCompactSupport_mem_effectiveDirichletForm_domain hg hgc hgd

/-! ### Section 4.3.4: Projection Agreement -/

/-- Pulling back a locally integrable 1D function along `Prod.fst` preserves local
integrability on $\mathbb{R}^2$. -/
theorem locallyIntegrable_comp_fst {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ u p.1) (volume : Measure (ℝ × ℝ)) := by
  intro p
  obtain ⟨s₁, hs₁, hint₁⟩ := hu p.1
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs₁
  let B : Set (ℝ × ℝ) := Metric.ball p.1 δ ×ˢ Metric.ball p.2 1
  have hB_nhds : B ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hδ) (Metric.ball_mem_nhds p.2 zero_lt_one)
  refine ⟨B, hB_nhds, ?_⟩
  have h1 : IntegrableOn u (Metric.ball p.1 δ) volume := hint₁.mono_set hsub
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Metric.ball p.2 1) volume :=
    integrableOn_const (by simp)
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [IntegrableOn, hvol, ← Measure.prod_restrict]
  simpa using h1.mul_prod h2

private lemma lineDeriv_fst_eq_deriv_slice {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    lineDeriv ℝ φ (x, y) (1, 0) = deriv (fun t ↦ φ (t, y)) x := by
  have hxy : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
    HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)
  have hd := (hφ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x hxy
  rw [(hφ.differentiable one_ne_zero (x, y)).lineDeriv_eq_fderiv]
  exact hd.deriv.symm

private lemma lineDeriv_snd_eq_deriv_slice {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    lineDeriv ℝ φ (x, y) (0, 1) = deriv (fun s ↦ φ (x, s)) y := by
  have hxy : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
    HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)
  have hd := (hφ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y hxy
  rw [(hφ.differentiable one_ne_zero (x, y)).lineDeriv_eq_fderiv]
  exact hd.deriv.symm

private lemma hasCompactSupport_slice_fst {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (fun x ↦ φ (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image continuous_fst)
    fun x hx ↦ ⟨(x, y), subset_closure hx, rfl⟩

private lemma hasCompactSupport_slice_snd {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport (fun y ↦ φ (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image continuous_snd)
    fun y hy ↦ ⟨(x, y), subset_closure hy, rfl⟩

/-- Lifting a 1D function `u` with weak derivative `u'` along `Prod.fst` yields weak partial
derivatives `u' ∘ Prod.fst` in direction `(1, 0)` and `0` in direction `(0, 1)`. -/
theorem hasWeakLineDerivOn_comp_fst {u u' : ℝ → ℝ}
    (hu : HasWeakLineDerivOn volume ⊤ u u' 1) :
    HasWeakLineDerivOn volume ⊤ (fun p : ℝ × ℝ ↦ u p.1) (fun p ↦ u' p.1) (1, 0) ∧
      HasWeakLineDerivOn volume ⊤ (fun p : ℝ × ℝ ↦ u p.1) 0 (0, 1) := by
  have hu_loc : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1) (⊤ : Opens (ℝ × ℝ)) volume :=
    (locallyIntegrable_comp_fst fun x ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using
        hu.locallyIntegrableOn x (by simp)).locallyIntegrableOn _
  have hu'_loc : LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u' p.1) (⊤ : Opens (ℝ × ℝ)) volume :=
    (locallyIntegrable_comp_fst fun x ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using
        hu.locallyIntegrableOn_deriv x (by simp)).locallyIntegrableOn _
  refine ⟨?_, ?_⟩
  · rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu_loc, hu'_loc, fun φ ↦ ?_⟩
    have hL_int : Integrable (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p (1, 0) • u p.1)
        volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ (1, 0)
    have hR_int : Integrable (fun p : ℝ × ℝ ↦ (φ : ℝ × ℝ → ℝ) p • u' p.1) volume :=
      TestFunction.integrable_smul φ hu'_loc
    rw [Measure.volume_eq_prod] at hL_int hR_int
    rw [Measure.volume_eq_prod, integral_prod_symm _ hL_int, integral_prod_symm _ hR_int,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun x ↦ (φ : ℝ × ℝ → ℝ) (x, y),
        φ.contDiff.comp (contDiff_id.prodMk contDiff_const),
        hasCompactSupport_slice_fst φ.hasCompactSupport y, by simp⟩
    have h_line : ∀ x : ℝ, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, y) (1, 0) =
        lineDeriv ℝ (ψ : ℝ → ℝ) x 1 := fun x ↦ by
      rw [lineDeriv_fst_eq_deriv_slice (φ.contDiff.of_le (by simp)) x y,
        TauCeti.lineDeriv_one (f := (ψ : ℝ → ℝ)) (x := x)]
      rfl
    have heqL : (fun x ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, y) (1, 0) • u x) =
        fun x ↦ lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • u x := funext fun x ↦ by rw [h_line x]
    dsimp only
    rw [heqL, hu.integral_lineDeriv_smul_eq_neg_integral_smul ψ]
    rfl
  · rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu_loc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    have hL_int : Integrable (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p (0, 1) • u p.1)
        volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ (0, 1)
    rw [Measure.volume_eq_prod] at hL_int
    rw [Measure.volume_eq_prod, integral_prod _ hL_int]
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
    let R : ℝ := max R₀ 1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hR : tsupport (φ : ℝ × ℝ → ℝ) ⊆ Metric.ball (0 : ℝ × ℝ) R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have heq : (fun y : ℝ ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, y) (0, 1) • u x) =
        fun y ↦ deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) y * u x := funext fun y ↦ by
      rw [lineDeriv_snd_eq_deriv_slice (φ.contDiff.of_le (by simp)) x y, smul_eq_mul]
    dsimp only
    rw [heq, integral_mul_const]
    have hzero_out : ∀ y : ℝ, R ≤ |y| → deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) y = 0 := by
      intro y hy
      have hd0 : HasDerivAt (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) 0 y := by
        have hnot : (x, y) ∉ tsupport (φ : ℝ × ℝ → ℝ) := by
          intro hmem
          have hball := Metric.mem_ball.mp (hR hmem)
          rw [dist_zero_right, Prod.norm_def] at hball
          have : R ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using hy
          linarith [le_max_right ‖x‖ ‖y‖]
        have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hev_slice : (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) =ᶠ[𝓝 y] 0 := by
          have hcont : ContinuousAt (fun s : ℝ ↦ (x, s)) y :=
            (continuous_const.prodMk continuous_id).continuousAt
          exact hcont.eventually hev
        exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev_slice
      exact hd0.deriv
    have hsupp : Function.support (fun s ↦ deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) s) ⊆
        Set.Icc (-R) R := by
      intro y hy
      by_contra hnot
      have hge : R ≤ |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hy (hzero_out y hge)
    have hφ_slice : ContDiff ℝ ∞ (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) :=
      φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hcont_d : Continuous (fun s ↦ deriv (fun t ↦ (φ : ℝ × ℝ → ℝ) (x, t)) s) := by
      have hderiv_eq : (fun s ↦ deriv (fun t ↦ (φ : ℝ × ℝ → ℝ) (x, t)) s) =
          fun s ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, s) (0, 1) :=
        funext fun s ↦ (lineDeriv_snd_eq_deriv_slice (φ.contDiff.of_le (by simp)) x s).symm
      rw [hderiv_eq]
      have hfderiv : (fun s ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, s) (0, 1)) =
          fun s ↦ fderiv ℝ (φ : ℝ × ℝ → ℝ) (x, s) (0, 1) :=
        funext fun s ↦ (φ.contDiff.differentiable (by simp) (x, s)).lineDeriv_eq_fderiv
      rw [hfderiv]
      exact ((φ.contDiff.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hi : ∫ y : ℝ, deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) y =
        ∫ y in (-R)..R, deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (x, s)) y := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ))]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      by_contra hne; exact hy (hsupp hne)
    rw [hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hφ_slice.differentiable (by simp) s).hasDerivAt)
        (hcont_d.intervalIntegrable (-R) R)]
    have hzero_pt : ∀ s, R ≤ |s| → (φ : ℝ × ℝ → ℝ) (x, s) = 0 := fun s hs ↦ by
      by_contra hne
      have hball := Metric.mem_ball.mp (hR (subset_closure hne))
      rw [dist_zero_right, Prod.norm_def] at hball
      have : R ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using hs
      linarith [le_max_right ‖x‖ ‖s‖]
    rw [hzero_pt R (by simp [abs_of_pos hRpos]),
      hzero_pt (-R) (by simp [abs_neg, abs_of_pos hRpos]), sub_self, zero_mul]
    rfl

/-- Pulling back along `Prod.fst` preserves weighted $L^2$-norms with $\sigma_1$ averaged to
`effectiveSigma V σ₁`. -/
theorem eLpNorm_gibbs2D_mul_fst_eq {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2))
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (marginalGibbsMeasure V Z_V)) :
    eLpNorm (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * g p.1) 2 (gibbs2DMeasure V Z_V) =
      eLpNorm (fun x : ℝ ↦ effectiveSigma V σ₁ x * g x) 2 (marginalGibbsMeasure V Z_V) := by
  let g₀ := hg.mk g
  have hg₀_m : Measurable g₀ := hg.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[marginalGibbsMeasure V Z_V] g₀ := hg.ae_eq_mk
  have hg_ae2 : (fun p : ℝ × ℝ ↦ g p.1) =ᵐ[gibbs2DMeasure V Z_V] fun p ↦ g₀ p.1 :=
    (measurePreserving_fst_gibbs2D hV Z_V).quasiMeasurePreserving.ae_eq_comp hg_ae
  have hcongr1 : (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * g p.1) =ᵐ[gibbs2DMeasure V Z_V]
      fun p ↦ σ₁ p.1 p.2 * g₀ p.1 := hg_ae2.mono fun p hp ↦ congrArg (σ₁ p.1 p.2 * ·) hp
  have hcongr2 : (fun x : ℝ ↦ effectiveSigma V σ₁ x * g x) =ᵐ[marginalGibbsMeasure V Z_V]
      fun x ↦ effectiveSigma V σ₁ x * g₀ x :=
    hg_ae.mono fun x hx ↦ congrArg (effectiveSigma V σ₁ x * ·) hx
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  have hZ_meas : Measurable (marginalPartitionZ V) := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-V p.1 p.2)) :=
      (Real.continuous_exp.comp hV_cont.neg).stronglyMeasurable
    simpa [marginalPartitionZ_def] using
      (hsm.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hσeff_meas : Measurable (effectiveSigma V σ₁) := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 ^ 2 * Real.exp (-V p.1 p.2)) :=
      ((hσ₁_cont.pow 2).mul (Real.continuous_exp.comp hV_cont.neg)).stronglyMeasurable
    have hI : Measurable (fun x : ℝ ↦ ∫ y : ℝ, σ₁ x y ^ 2 * Real.exp (-V x y)) := by
      simpa using (hsm.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    rw [effectiveSigma_def, effectiveSigmaSq_def]
    exact ((hZ_meas.inv).mul hI).sqrt
  have hae1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * g₀ p.1)
      (gibbs2DMeasure V Z_V) :=
    (hσ₁_cont.measurable.mul (hg₀_m.comp measurable_fst)).aestronglyMeasurable
  have hae2 : AEStronglyMeasurable (fun x : ℝ ↦ effectiveSigma V σ₁ x * g₀ x)
      (marginalGibbsMeasure V Z_V) :=
    (hσeff_meas.mul hg₀_m).aestronglyMeasurable
  rw [eLpNorm_congr_ae hcongr1, eLpNorm_congr_ae hcongr2,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hae1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hae2]
  congr 1
  have hw2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).measurable
  have hw1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * marginalPartitionZ V x)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul hZ_meas)
  have hf2 : Measurable (fun p : ℝ × ℝ ↦ ‖σ₁ p.1 p.2 * g₀ p.1‖ₑ ^ (2 : ℝ)) :=
    ((hσ₁_cont.measurable.mul (hg₀_m.comp measurable_fst)).eNorm).pow_const _
  have hf1 : Measurable (fun x : ℝ ↦ ‖effectiveSigma V σ₁ x * g₀ x‖ₑ ^ (2 : ℝ)) :=
    ((hσeff_meas.mul hg₀_m).eNorm).pow_const _
  rw [gibbs2DMeasure_def, marginalGibbsMeasure_def, ENNReal.toReal_ofNat,
    lintegral_withDensity_eq_lintegral_mul _ hw2 hf2,
    lintegral_withDensity_eq_lintegral_mul _ hw1 hf1]
  have hrpow2 : ∀ r : ℝ, ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hprod : (fun p : ℝ × ℝ ↦
      (ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) * ‖σ₁ p.1 p.2 * g₀ p.1‖ₑ ^ (2 : ℝ))) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * g₀ p.1 ^ 2) *
        ENNReal.ofReal (σ₁ p.1 p.2 ^ 2 * Real.exp (-V p.1 p.2)) := by
    ext p
    simp only [hrpow2]
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hZ).le (sq_nonneg _))]
    congr 1; ring
  have hmprod : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * g₀ p.1 ^ 2) *
      ENNReal.ofReal (σ₁ p.1 p.2 ^ 2 * Real.exp (-V p.1 p.2))) :=
    (ENNReal.continuous_ofReal.measurable.comp ((measurable_const.mul (hg₀_m.pow_const 2)).comp
      measurable_fst)).mul
      (ENNReal.continuous_ofReal.measurable.comp ((hσ₁_cont.pow 2).mul
        (Real.continuous_exp.comp hV_cont.neg)).measurable)
  have hprod' : (fun a : ℝ × ℝ ↦
      ((fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) *
        fun p : ℝ × ℝ ↦ ‖σ₁ p.1 p.2 * g₀ p.1‖ₑ ^ (2 : ℝ)) a) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * g₀ p.1 ^ 2) *
        ENNReal.ofReal (σ₁ p.1 p.2 ^ 2 * Real.exp (-V p.1 p.2)) := by
    simpa only [Pi.mul_apply] using hprod
  rw [hprod']
  rw [Measure.volume_eq_prod, lintegral_prod _ hmprod.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  have hm_slice : Measurable (fun y : ℝ ↦ ENNReal.ofReal (σ₁ x y ^ 2 * Real.exp (-V x y))) :=
    (ENNReal.continuous_ofReal.comp
      (((hσ₁_cont.comp (continuous_const.prodMk continuous_id)).pow 2).mul
      (Real.continuous_exp.comp
        (hV_cont.comp (continuous_const.prodMk continuous_id)).neg))).measurable
  rw [lintegral_const_mul _ hm_slice]
  rw [← ofReal_integral_eq_lintegral_ofReal (hσ₁_int x)
    (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  simp only [Pi.mul_apply, hrpow2]
  rw [← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hZ).le (sq_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hZ).le (marginalPartitionZ_nonneg V x))]
  congr 1
  have hZx := (hV.marginalPartitionZ_pos x).ne'
  rw [mul_pow, effectiveSigma_sq, effectiveSigmaSq_apply]
  field_simp [hZx]

/-- Any $g \in L^2(\mathbb{R}^2, \mu)$ whose weak $(0, 1)$-derivative vanishes on
$\mathbb{R}^2$ lies in the range of the isometric lift `liftEmbedding V Z_V hV`. -/
theorem hasWeakLineDerivOn_zero_snd_implies_lift {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (g : Lp ℝ 2 (gibbs2DMeasure V Z_V))
    (hg : HasWeakLineDerivOn volume ⊤ (g : ℝ × ℝ → ℝ) 0 (0, 1)) :
    ∃ h : Lp ℝ 2 (marginalGibbsMeasure V Z_V), liftEmbedding V Z_V hV h = g := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η₀ : ℝ → ℝ := b.normed volume
  have hη₀_cd : ContDiff ℝ ∞ η₀ := b.contDiff_normed
  have hη₀_supp : HasCompactSupport η₀ := b.hasCompactSupport_normed
  have hη₀_tsupp : tsupport η₀ = Metric.closedBall 0 2 := b.tsupport_normed_eq
  have hη₀_int1 : ∫ y : ℝ, η₀ y = 1 := b.integral_normed
  have hη₀_bound : ∀ y : ℝ, ‖η₀ y‖ ≤ (∫ s : ℝ, b s)⁻¹ := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
    dsimp [η₀, ContDiffBump.normed]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (integral_nonneg b.nonneg')) b.le_one
  let h₀ : ℝ → ℝ := fun x ↦ ∫ y : ℝ, η₀ y * (g : ℝ × ℝ → ℝ) (x, y) ∂volume
  have hg_loc : LocallyIntegrable (g : ℝ × ℝ → ℝ) volume := fun p ↦ by
    simpa only [Opens.coe_top, nhdsWithin_univ] using hg.locallyIntegrableOn p (by simp)
  have hh₀_loc : LocallyIntegrable h₀ volume := by
    intro x₀
    let K : Set (ℝ × ℝ) := Metric.closedBall x₀ 1 ×ˢ Metric.closedBall (0 : ℝ) 2
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall x₀ 1).prod (isCompact_closedBall (0 : ℝ) 2)
    have hg_K : IntegrableOn (g : ℝ × ℝ → ℝ) K volume := hg_loc.integrableOn_isCompact hK_cpt
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    have hg_prod : Integrable (g : ℝ × ℝ → ℝ)
        ((volume.restrict (Metric.closedBall x₀ 1)).prod
          (volume.restrict (Metric.closedBall (0 : ℝ) 2))) := by
      rw [Measure.prod_restrict, ← hvol]
      exact hg_K
    have hmul_prod : Integrable (fun p : ℝ × ℝ ↦ η₀ p.2 * (g : ℝ × ℝ → ℝ) p)
        ((volume.restrict (Metric.closedBall x₀ 1)).prod
          (volume.restrict (Metric.closedBall (0 : ℝ) 2))) :=
      hg_prod.bdd_mul ((b.continuous_normed.comp continuous_snd).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ hη₀_bound p.2)
    have hint_left : IntegrableOn
        (fun x : ℝ ↦ ∫ y in Metric.closedBall (0 : ℝ) 2, η₀ y * (g : ℝ × ℝ → ℝ) (x, y))
        (Metric.closedBall x₀ 1) volume :=
      hmul_prod.integral_prod_left
    have heq_on : (fun x : ℝ ↦ ∫ y in Metric.closedBall (0 : ℝ) 2, η₀ y * (g : ℝ × ℝ → ℝ) (x, y)) =
        h₀ := by
      ext x
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have h0 : η₀ y = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hη₀_tsupp])
      simp [h0]
    rw [heq_on] at hint_left
    exact ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, hint_left⟩
  have hdiff_loc : LocallyIntegrable (fun p : ℝ × ℝ ↦ (g : ℝ × ℝ → ℝ) p - h₀ p.1) volume :=
    hg_loc.sub (locallyIntegrable_comp_fst hh₀_loc)
  have hae_vol : (g : ℝ × ℝ → ℝ) =ᵐ[volume] fun p : ℝ × ℝ ↦ h₀ p.1 := by
    have hsub0 : ∀ᵐ p : ℝ × ℝ ∂volume, (g : ℝ × ℝ → ℝ) p - h₀ p.1 = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ hφc ↦ ?_
      obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
      let R : ℝ := max R₀ 3
      have hR_le : (3 : ℝ) ≤ R := le_max_right R₀ 3
      have hR : tsupport φ ⊆ Metric.ball (0 : ℝ × ℝ) R :=
        hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 3))
      have hφ_out : ∀ x y : ℝ, (R ≤ |x| ∨ R ≤ |y|) → φ (x, y) = 0 := by
        intro x y hxy
        by_contra hne
        have hball := Metric.mem_ball.mp (hR (subset_closure hne))
        rw [dist_zero_right, Prod.norm_def] at hball
        rcases hxy with hx | hy
        · have : R ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using hx
          linarith [le_max_left ‖x‖ ‖y‖]
        · have : R ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using hy
          linarith [le_max_right ‖x‖ ‖y‖]
      have hη_out : ∀ y : ℝ, R ≤ |y| → η₀ y = 0 := fun y hy ↦ by
        refine image_eq_zero_of_notMem_tsupport ?_
        rw [hη₀_tsupp, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        linarith
      let Φint : ℝ → ℝ := fun x ↦ ∫ s in Set.Ioc (-R) R, φ (x, s) ∂volume
      have hΦint_cd : ContDiff ℝ ∞ Φint := by
        have hunc : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ φ (p.1, p.2)) := hφ
        exact hunc.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
          (by simp [Real.volume_Ioc])
      have hΦint_eq : ∀ x : ℝ, Φint x = ∫ s : ℝ, φ (x, s) ∂volume := fun x ↦ by
        dsimp [Φint]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
        refine hφ_out x s (Or.inr ?_)
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      let ξ : ℝ × ℝ → ℝ := fun p ↦ φ p - Φint p.1 * η₀ p.2
      have hξ_cd : ContDiff ℝ ∞ ξ :=
        hφ.sub ((hΦint_cd.comp contDiff_fst).mul (hη₀_cd.comp contDiff_snd))
      have hξ_out : ∀ x y : ℝ, (R ≤ |x| ∨ R ≤ |y|) → ξ (x, y) = 0 := by
        intro x y hxy
        dsimp [ξ]
        rcases hxy with hx | hy
        · have h0 : ∀ s : ℝ, φ (x, s) = 0 := fun s ↦ hφ_out x s (Or.inl hx)
          simp [hφ_out x y (Or.inl hx), hΦint_eq x, h0]
        · simp [hφ_out x y (Or.inr hy), hη_out y hy]
      have hξ_int0 : ∀ x : ℝ, ∫ s : ℝ, ξ (x, s) ∂volume = 0 := fun x ↦ by
        have hc_s : Continuous (fun s : ℝ ↦ φ (x, s)) :=
          hφ.continuous.comp (continuous_const.prodMk continuous_id)
        have hi1 : Integrable (fun s : ℝ ↦ φ (x, s)) volume :=
          hc_s.integrable_of_hasCompactSupport (hasCompactSupport_slice_snd hφc x)
        have hi2 : Integrable (fun s : ℝ ↦ Φint x * η₀ s) volume :=
          (b.integrable_normed).const_mul (Φint x)
        have heq : (fun s : ℝ ↦ ξ (x, s)) = fun s ↦ φ (x, s) - Φint x * η₀ s := rfl
        rw [heq, integral_sub hi1 hi2, integral_const_mul, hη₀_int1, hΦint_eq x]; ring
      let Ψ : ℝ × ℝ → ℝ := fun p ↦
        (p.2 + R) * ∫ t in Set.Ioc (0 : ℝ) 1, ξ (p.1, -R + (p.2 + R) * t) ∂volume
      have hΨ_cd : ContDiff ℝ ∞ Ψ := by
        have hpar : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
            ∫ t in Set.Ioc (0 : ℝ) 1, ξ (p.1, -R + (p.2 + R) * t) ∂volume) := by
          refine ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
            (by simp [Real.volume_Ioc]) ?_
          exact hξ_cd.comp (contDiff_fst.fst.prodMk
            (contDiff_const.add ((contDiff_fst.snd.add contDiff_const).mul contDiff_snd)))
        exact (contDiff_snd.add contDiff_const).mul hpar
      have hΨ_eq : ∀ p : ℝ × ℝ, Ψ p = ∫ s in (-R)..p.2, ξ (p.1, s) := fun p ↦ by
        dsimp [Ψ]
        rw [← intervalIntegral.integral_of_le zero_le_one]
        simpa [smul_eq_mul] using
          intervalIntegral.smul_integral_comp_add_mul (f := fun s ↦ ξ (p.1, s))
            (a := (0 : ℝ)) (b := 1) (p.2 + R) (-R)
      have hΨ_supp_sub : Function.support Ψ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
        intro p hp
        by_contra hnot
        refine hp ?_
        rw [Set.mem_prod, not_and_or] at hnot
        rcases hnot with hx | hy
        · have hx_abs : R ≤ |p.1| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hΨ_eq p]
          have h0 : ∀ s : ℝ, ξ (p.1, s) = 0 := fun s ↦ hξ_out p.1 s (Or.inl hx_abs)
          simp [h0]
        · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with hy1 | hy2
          · rw [hΨ_eq p, intervalIntegral.integral_symm]
            have heq0 : ∀ s ∈ Set.uIcc p.2 (-R), ξ (p.1, s) = 0 := fun s hs ↦ by
              rw [Set.uIcc_of_le hy1.le] at hs
              exact hξ_out p.1 s
                (Or.inr (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]))
            rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero, neg_zero]
          · have h_Ioc : ∫ s in (-R)..p.2, ξ (p.1, s) = ∫ s : ℝ, ξ (p.1, s) ∂volume := by
              rw [intervalIntegral.integral_of_le (by linarith)]
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
              refine hξ_out p.1 s (Or.inr ?_)
              rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
              rcases hs with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith [h2]
            rw [hΨ_eq p, h_Ioc, hξ_int0 p.1]
      have hΨ_supp : HasCompactSupport Ψ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hΨ_supp_sub
      have hΨ_deriv : ∀ p : ℝ × ℝ, lineDeriv ℝ Ψ p (0, 1) = ξ p := fun p ↦ by
        rw [lineDeriv_snd_eq_deriv_slice (hΨ_cd.of_le (by simp)) p.1 p.2]
        have hslice : (fun y : ℝ ↦ Ψ (p.1, y)) = fun y ↦ ∫ s in (-R)..y, ξ (p.1, s) :=
          funext fun y ↦ hΨ_eq (p.1, y)
        rw [hslice]
        have hcont_ξ : Continuous (fun s : ℝ ↦ ξ (p.1, s)) :=
          hξ_cd.continuous.comp (continuous_const.prodMk continuous_id)
        exact (intervalIntegral.integral_hasDerivAt_right (hcont_ξ.intervalIntegrable (-R) p.2)
          hcont_ξ.stronglyMeasurable.stronglyMeasurableAtFilter hcont_ξ.continuousAt).deriv
      have hweak_Ψ := ((TauCeti.hasWeakLineDerivOn_iff hg.locallyIntegrableOn
        locallyIntegrableOn_zero).mp hg) Ψ hΨ_cd hΨ_supp (by simp)
      have hξg_zero : ∫ p : ℝ × ℝ, ξ p * (g : ℝ × ℝ → ℝ) p ∂volume = 0 := by
        simpa [hΨ_deriv, smul_eq_mul] using hweak_Ψ
      have hΦint_cs : HasCompactSupport Φint := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ ?_
        by_contra hnot
        refine hx ?_
        have h0 : ∀ s : ℝ, φ (x, s) = 0 := fun s ↦ by
          refine hφ_out x s (Or.inl ?_)
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hΦint_eq x, h0]
      let φ₂ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
        ⟨fun p : ℝ × ℝ ↦ Φint p.1 * η₀ p.2,
          (hΦint_cd.comp contDiff_fst).mul (hη₀_cd.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact
            (hΦint_cs.isCompact.prod hη₀_supp.isCompact) fun p hp ↦ by
              simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
              exact ⟨subset_closure hp.1, subset_closure hp.2⟩,
          by simp⟩
      let φ₁ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := ⟨φ, hφ, hφc, by simp⟩
      have hi_1_vol : Integrable (fun p : ℝ × ℝ ↦ φ p * (g : ℝ × ℝ → ℝ) p) volume := by
        simpa [φ₁, smul_eq_mul] using TestFunction.integrable_smul φ₁ hg.locallyIntegrableOn
      have hi_2_vol : Integrable (fun p : ℝ × ℝ ↦ (Φint p.1 * η₀ p.2) * (g : ℝ × ℝ → ℝ) p)
          volume := by
        simpa [φ₂, smul_eq_mul] using TestFunction.integrable_smul φ₂ hg.locallyIntegrableOn
      have hi_sub : (fun p : ℝ × ℝ ↦ ξ p * (g : ℝ × ℝ → ℝ) p) =
          fun p ↦ φ p * (g : ℝ × ℝ → ℝ) p - (Φint p.1 * η₀ p.2) * (g : ℝ × ℝ → ℝ) p := by
        ext p; dsimp [ξ]; ring
      have hint_eq : ∫ p : ℝ × ℝ, φ p * (g : ℝ × ℝ → ℝ) p ∂volume =
          ∫ p : ℝ × ℝ, Φint p.1 * (η₀ p.2 * (g : ℝ × ℝ → ℝ) p) ∂volume := by
        rw [hi_sub, integral_sub hi_1_vol hi_2_vol, sub_eq_zero] at hξg_zero
        simpa [mul_assoc] using hξg_zero
      have hi_2' : Integrable (fun p : ℝ × ℝ ↦ Φint p.1 * (η₀ p.2 * (g : ℝ × ℝ → ℝ) p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        simpa [mul_assoc] using hi_2_vol
      have h_fst_vol : Integrable (fun p : ℝ × ℝ ↦ φ p * h₀ p.1) volume := by
        simpa [φ₁, smul_eq_mul] using TestFunction.integrable_smul φ₁
          ((locallyIntegrable_comp_fst hh₀_loc).locallyIntegrableOn _)
      have h_fst : Integrable (fun p : ℝ × ℝ ↦ φ p * h₀ p.1) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      have h_lhs : ∫ p : ℝ × ℝ, φ p * (g : ℝ × ℝ → ℝ) p ∂volume =
          ∫ x : ℝ, Φint x * h₀ x ∂volume := by
        rw [hint_eq, Measure.volume_eq_prod, integral_prod _ hi_2']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_const_mul]
      have h_rhs : ∫ p : ℝ × ℝ, φ p * h₀ p.1 ∂volume =
          ∫ x : ℝ, Φint x * h₀ x ∂volume := by
        rw [Measure.volume_eq_prod, integral_prod _ h_fst]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_mul_const, hΦint_eq x]
      have h_sub_int : ∫ p : ℝ × ℝ, φ p • ((g : ℝ × ℝ → ℝ) p - h₀ p.1) ∂volume =
          ∫ p : ℝ × ℝ, φ p * (g : ℝ × ℝ → ℝ) p ∂volume -
            ∫ p : ℝ × ℝ, φ p * h₀ p.1 ∂volume := by
        have heq : (fun p : ℝ × ℝ ↦ φ p • ((g : ℝ × ℝ → ℝ) p - h₀ p.1)) =
            fun p ↦ φ p * (g : ℝ × ℝ → ℝ) p - φ p * h₀ p.1 := by
          ext p; simp [smul_eq_mul, mul_sub]
        rw [heq, integral_sub hi_1_vol h_fst_vol]
      rw [h_sub_int, h_lhs, h_rhs, sub_self]
    filter_upwards [hsub0] with p hp
    exact sub_eq_zero.mp hp
  have hae_mu : (g : ℝ × ℝ → ℝ) =ᵐ[gibbs2DMeasure V Z_V] fun p : ℝ × ℝ ↦ h₀ p.1 :=
    (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq hae_vol
  have hmem2 : MemLp (fun p : ℝ × ℝ ↦ h₀ p.1) 2 (gibbs2DMeasure V Z_V) :=
    (Lp.memLp g).ae_eq hae_mu
  have hh₀_aem : AEStronglyMeasurable h₀ (marginalGibbsMeasure V Z_V) :=
    hh₀_loc.aestronglyMeasurable.mono_ac (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
  have heLp_eq : eLpNorm (h₀ ∘ Prod.fst) 2 (gibbs2DMeasure V Z_V) =
      eLpNorm h₀ 2 (marginalGibbsMeasure V Z_V) :=
    eLpNorm_comp_measurePreserving hh₀_aem (measurePreserving_fst_gibbs2D hV Z_V)
  have hh₀_mem : MemLp h₀ 2 (marginalGibbsMeasure V Z_V) := by
    rw [memLp_iff, ← heLp_eq]
    exact hmem2.eLpNorm_lt_top
  refine ⟨hh₀_mem.toLp h₀, ?_⟩
  apply Lp.ext
  filter_upwards [liftEmbedding_ae_eq V Z_V hV (hh₀_mem.toLp h₀),
    (measurePreserving_fst_gibbs2D hV Z_V).quasiMeasurePreserving.ae_eq_comp hh₀_mem.coeFn_toLp,
    hae_mu] with p h1p h2p h3p
  dsimp only [Function.comp_def] at h2p
  rw [h1p, h2p, h3p]

/-- Equivalence of form domains under isometric lift $\Phi_n$:
`liftEmbedding V Z_V hV f ∈ D(E_n) ↔ f ∈ D(E)`. -/
theorem liftEmbedding_mem_slowFast_iff {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :
    liftEmbedding V Z_V hV f ∈
        (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
          hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).domain ↔
      f ∈ (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).domain := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  rw [mem_slowFastDirichletForm_domain_iff, mem_effectiveDirichletForm_domain_iff]
  constructor
  · rintro ⟨dxF, _, hFx, _, hmx, _⟩
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η₀ : ℝ → ℝ := b.normed volume
    have hη₀_cd : ContDiff ℝ ∞ η₀ := b.contDiff_normed
    have hη₀_supp : HasCompactSupport η₀ := b.hasCompactSupport_normed
    have hη₀_tsupp : tsupport η₀ = Metric.closedBall 0 2 := b.tsupport_normed_eq
    have hη₀_int1 : ∫ y : ℝ, η₀ y = 1 := b.integral_normed
    have hη₀_bound : ∀ y : ℝ, ‖η₀ y‖ ≤ (∫ s : ℝ, b s)⁻¹ := fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
      dsimp [η₀, ContDiffBump.normed]
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (integral_nonneg b.nonneg')) b.le_one
    let df : ℝ → ℝ := fun x ↦ ∫ y : ℝ, η₀ y * dxF (x, y) ∂volume
    have hdx_loc : LocallyIntegrable dxF volume := fun p ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using
        hFx.locallyIntegrableOn_deriv p (by simp)
    have hdf_loc : LocallyIntegrable df volume := by
      intro x₀
      let K : Set (ℝ × ℝ) := Metric.closedBall x₀ 1 ×ˢ Metric.closedBall (0 : ℝ) 2
      have hK_cpt : IsCompact K :=
        (isCompact_closedBall x₀ 1).prod (isCompact_closedBall (0 : ℝ) 2)
      have hdx_K : IntegrableOn dxF K volume := hdx_loc.integrableOn_isCompact hK_cpt
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
      have hdx_prod : Integrable dxF
          ((volume.restrict (Metric.closedBall x₀ 1)).prod
            (volume.restrict (Metric.closedBall (0 : ℝ) 2))) := by
        rw [Measure.prod_restrict, ← hvol]
        exact hdx_K
      have hmul_prod : Integrable (fun p : ℝ × ℝ ↦ η₀ p.2 * dxF p)
          ((volume.restrict (Metric.closedBall x₀ 1)).prod
            (volume.restrict (Metric.closedBall (0 : ℝ) 2))) :=
        hdx_prod.bdd_mul ((b.continuous_normed.comp continuous_snd).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ hη₀_bound p.2)
      have hint_left : IntegrableOn
          (fun x : ℝ ↦ ∫ y in Metric.closedBall (0 : ℝ) 2, η₀ y * dxF (x, y))
          (Metric.closedBall x₀ 1) volume :=
        hmul_prod.integral_prod_left
      have heq_on : (fun x : ℝ ↦ ∫ y in Metric.closedBall (0 : ℝ) 2, η₀ y * dxF (x, y)) = df := by
        ext x
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        have h0 : η₀ y = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hη₀_tsupp])
        simp [h0]
      rw [heq_on] at hint_left
      exact ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, hint_left⟩
    have hf_loc : LocallyIntegrableOn (f : ℝ → ℝ) (⊤ : Opens ℝ) volume := by
      have : IsFiniteMeasure (marginalGibbsMeasure V Z_V) :=
        isFiniteMeasure_marginalGibbsMeasure hV Z_V
      have hf_int_m : Integrable (f : ℝ → ℝ) (marginalGibbsMeasure V Z_V) :=
        memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
      have hae_vol : LocallyIntegrable (f : ℝ → ℝ) volume := by
        intro x₀
        obtain ⟨pz, _, hpz_min⟩ := (isCompact_closedBall x₀ 1).exists_isMinOn
          ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
          (continuous_const.mul hZ_cont).continuousOn
        let cw := Z_V⁻¹ * marginalPartitionZ V pz
        have hcw : 0 < cw := mul_pos (inv_pos.mpr hZ) (hV.marginalPartitionZ_pos pz)
        have hle := measure_restrict_ball_le_smul_withDensity_1D
          (Metric.isClosed_closedBall (x := x₀) (ε := 1)).measurableSet hcw
          ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx ↦
            ENNReal.ofReal_le_ofReal (hpz_min hx))
        have hfin : IntegrableOn (f : ℝ → ℝ) (Metric.closedBall x₀ 1) volume := by
          rw [IntegrableOn]
          exact (hf_int_m.smul_measure
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcw).ne')).mono_measure
            (by simpa [marginalGibbsMeasure_def] using hle)
        exact ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, hfin⟩
      exact hae_vol.locallyIntegrableOn _
    have hweak_f : HasWeakLineDerivOn volume ⊤ (f : ℝ → ℝ) df 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hf_loc, hdf_loc.locallyIntegrableOn _, fun ψ ↦ ?_⟩
      let φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
        ⟨fun p : ℝ × ℝ ↦ (ψ : ℝ → ℝ) p.1 * η₀ p.2,
          (ψ.contDiff.comp contDiff_fst).mul (hη₀_cd.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact
            (ψ.hasCompactSupport.isCompact.prod hη₀_supp.isCompact) fun p hp ↦ by
              simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
              exact ⟨subset_closure hp.1, subset_closure hp.2⟩,
          by simp⟩
      have hφ_line : ∀ p : ℝ × ℝ, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p (1, 0) =
          lineDeriv ℝ (ψ : ℝ → ℝ) p.1 1 * η₀ p.2 := fun p ↦ by
        rw [lineDeriv_fst_eq_deriv_slice (φ.contDiff.of_le (by simp)) p.1 p.2,
          TauCeti.lineDeriv_one (f := (ψ : ℝ → ℝ)) (x := p.1)]
        have hd_mul : HasDerivAt (fun t ↦ (ψ : ℝ → ℝ) t * η₀ p.2)
            (deriv (ψ : ℝ → ℝ) p.1 * η₀ p.2) p.1 :=
          (ψ.contDiff.differentiable (by simp) p.1).hasDerivAt.mul_const (η₀ p.2)
        exact hd_mul.deriv
      have hae_lift : (liftEmbedding V Z_V hV f : ℝ × ℝ → ℝ) =ᵐ[volume] fun p ↦ (f : ℝ → ℝ) p.1 :=
        liftEmbedding_ae_eq_volume hV hZ f
      have hFx' : HasWeakLineDerivOn volume ⊤ (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.1) dxF (1, 0) :=
        hFx.congr_ae (ae_restrict_of_ae hae_lift)
      have hweak_φ := hFx'.integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hf_loc2 : LocallyIntegrable (f : ℝ → ℝ) volume := fun x ↦ by
        simpa only [Opens.coe_top, nhdsWithin_univ] using hf_loc x (by simp)
      have hL_int : Integrable (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p (1, 0) •
          (f : ℝ → ℝ) p.1) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          ((locallyIntegrable_comp_fst hf_loc2).locallyIntegrableOn _) φ (1, 0)
      have hR_int : Integrable (fun p : ℝ × ℝ ↦ (φ : ℝ × ℝ → ℝ) p • dxF p) volume :=
        TestFunction.integrable_smul φ hFx'.locallyIntegrableOn_deriv
      rw [Measure.volume_eq_prod] at hweak_φ hL_int hR_int
      rw [integral_prod _ hL_int, integral_prod _ hR_int] at hweak_φ
      have hL_eq : (∫ x : ℝ, ∫ y : ℝ, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, y) (1, 0) • (f : ℝ → ℝ) x
          ∂volume ∂volume) = ∫ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • (f : ℝ → ℝ) x ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have heq : (fun y : ℝ ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, y) (1, 0) • (f : ℝ → ℝ) x) =
            fun y ↦ η₀ y * (lineDeriv ℝ (ψ : ℝ → ℝ) x 1 * (f : ℝ → ℝ) x) := funext fun y ↦ by
          rw [hφ_line (x, y), smul_eq_mul]; ring
        dsimp only
        rw [heq, integral_mul_const, hη₀_int1, one_mul, smul_eq_mul]
      have hR_eq : (∫ x : ℝ, ∫ y : ℝ, (φ : ℝ × ℝ → ℝ) (x, y) • dxF (x, y) ∂volume ∂volume) =
          ∫ x : ℝ, (ψ : ℝ → ℝ) x • df x ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have heq : (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (x, y) • dxF (x, y)) =
            fun y ↦ (ψ : ℝ → ℝ) x * (η₀ y * dxF (x, y)) := funext fun y ↦ by
          change ((ψ : ℝ → ℝ) x * η₀ y) • dxF (x, y) = _
          rw [smul_eq_mul, mul_assoc]
        dsimp only
        rw [heq, integral_const_mul, smul_eq_mul]
      rwa [hL_eq, hR_eq] at hweak_φ
    have hweak_lift := (hasWeakLineDerivOn_comp_fst hweak_f).1.congr_ae
      (ae_restrict_of_ae (liftEmbedding_ae_eq_volume hV hZ f).symm)
    have hdx_eq_vol : dxF =ᵐ[volume] fun p : ℝ × ℝ ↦ df p.1 := by
      have h0 := hFx.ae_eq hweak_lift
      simpa only [Opens.coe_top, Measure.restrict_univ] using h0
    have hdx_eq_mu : dxF =ᵐ[gibbs2DMeasure V Z_V] fun p : ℝ × ℝ ↦ df p.1 :=
      (gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq hdx_eq_vol
    have hmem_fst : MemLp (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * df p.1) 2 (gibbs2DMeasure V Z_V) :=
      hmx.ae_eq (hdx_eq_mu.mono fun p hp ↦ by rw [hp])
    have hdf_aem : AEStronglyMeasurable df (marginalGibbsMeasure V Z_V) :=
      hdf_loc.aestronglyMeasurable.mono_ac (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    refine ⟨df, hweak_f, ?_⟩
    rw [memLp_iff, ← eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdf_aem]
    exact hmem_fst.eLpNorm_lt_top
  · rintro ⟨df, hwf, hmf⟩
    have hcomp := hasWeakLineDerivOn_comp_fst hwf
    have hlift_ae := ae_restrict_of_ae (s := (⊤ : Opens (ℝ × ℝ)))
      (liftEmbedding_ae_eq_volume hV hZ f).symm
    have hdf_loc : LocallyIntegrable df volume := fun x ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using hwf.locallyIntegrableOn_deriv x (by simp)
    have hdf_aem : AEStronglyMeasurable df (marginalGibbsMeasure V Z_V) :=
      hdf_loc.aestronglyMeasurable.mono_ac (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    have hmx : MemLp (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * df p.1) 2 (gibbs2DMeasure V Z_V) := by
      rw [memLp_iff, eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdf_aem]
      exact hmf.eLpNorm_lt_top
    exact ⟨fun p ↦ df p.1, 0, hcomp.1.congr_ae hlift_ae, hcomp.2.congr_ae hlift_ae, hmx, by simp⟩

/-- Exact projection agreement of diagonal Dirichlet forms:
$E_n(\Phi_n f, \Phi_n f) = E(f, f)$ for all $f \in D(E)$. -/
theorem projDirformagrees_bilinear_self {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (f : (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).domain) :
    (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).bilinear
        ⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
          (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
            hZ_cont hσeff_cont f).mpr f.2⟩
        ⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
          (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
            hZ_cont hσeff_cont f).mpr f.2⟩ =
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).bilinear f f := by
  have hf2 := f.2
  rw [mem_effectiveDirichletForm_domain_iff] at hf2
  obtain ⟨df, hwf, hmf⟩ := hf2
  have hcomp := hasWeakLineDerivOn_comp_fst hwf
  let Φf : (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
      hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).domain :=
    ⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
      (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
        hZ_cont hσeff_cont f).mpr f.2⟩
  have hlift_ae := ae_restrict_of_ae (s := ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (liftEmbedding_ae_eq_volume hV hZ f).symm
  have hdf_loc : LocallyIntegrable df volume := fun x ↦ by
    simpa only [Opens.coe_top, nhdsWithin_univ] using hwf.locallyIntegrableOn_deriv x (by simp)
  have hdf_aem : AEStronglyMeasurable df (marginalGibbsMeasure V Z_V) :=
    hdf_loc.aestronglyMeasurable.mono_ac (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
  have hmx : MemLp (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * df p.1) 2 (gibbs2DMeasure V Z_V) := by
    rw [memLp_iff, eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdf_aem]
    exact hmf.eLpNorm_lt_top
  change (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
      hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).bilinear Φf Φf = _
  rw [slowFastDirichletForm_bilinear_eq (F := Φf) (G := Φf) (hcomp.1.congr_ae hlift_ae)
      (hcomp.2.congr_ae hlift_ae) (hcomp.1.congr_ae hlift_ae) (hcomp.2.congr_ae hlift_ae),
    effectiveDirichletForm_bilinear_eq hwf hwf]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  let G2 : Lp ℝ 2 (gibbs2DMeasure V Z_V) := hmx.toLp _
  let G1 : Lp ℝ 2 (marginalGibbsMeasure V Z_V) := hmf.toLp _
  have hL : (∫ p : ℝ × ℝ, σ₁ p.1 p.2 ^ 2 * (df p.1 * df p.1) ∂(gibbs2DMeasure V Z_V)) =
      ‖G2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmx.coeFn_toLp] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    change _ = (G2 : ℝ × ℝ → ℝ) p * (G2 : ℝ × ℝ → ℝ) p
    rw [hp]; ring
  have hR : (∫ x : ℝ, effectiveSigmaSq V σ₁ x * (df x * df x) ∂(marginalGibbsMeasure V Z_V)) =
      ‖G1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    change _ = (G1 : ℝ → ℝ) x * (G1 : ℝ → ℝ) x
    rw [hx, ← effectiveSigma_sq]; ring
  rw [hL, hR, Lp.norm_def, Lp.norm_def]
  have hL2 : eLpNorm (G2 : ℝ × ℝ → ℝ) 2 (gibbs2DMeasure V Z_V) =
      eLpNorm (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * df p.1) 2 (gibbs2DMeasure V Z_V) :=
    eLpNorm_congr_ae hmx.coeFn_toLp
  have hR2 : eLpNorm (G1 : ℝ → ℝ) 2 (marginalGibbsMeasure V Z_V) =
      eLpNorm (fun x : ℝ ↦ effectiveSigma V σ₁ x * df x) 2 (marginalGibbsMeasure V Z_V) :=
    eLpNorm_congr_ae hmf.coeFn_toLp
  rw [hL2, hR2, eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdf_aem]

/-- Exact projection agreement of Dirichlet bilinear forms:
$E_n(\Phi_n f, \Phi_n g) = E(f, g)$ for all $f, g \in D(E)$. -/
theorem projDirformagrees_bilinear {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (f g : (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).domain) :
    (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).bilinear
        ⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
          (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
            hZ_cont hσeff_cont f).mpr f.2⟩
        ⟨liftEmbedding V Z_V hV (g : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
          (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
            hZ_cont hσeff_cont g).mpr g.2⟩ =
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).bilinear f g := by
  let Qn := slowFastDirichletForm n hn V σ₁ σ₂ Z_V
    ((isSlowFastConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos
  let Q := effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
    (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)
  let Φf : Qn.domain := ⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 _),
    (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont f).mpr f.2⟩
  let Φg : Qn.domain := ⟨liftEmbedding V Z_V hV (g : Lp ℝ 2 _),
    (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont g).mpr g.2⟩
  have hsum : Φf + Φg = ⟨liftEmbedding V Z_V hV ((f + g : Q.domain) : Lp ℝ 2 _),
      (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
        hZ_cont hσeff_cont (f + g : Q.domain)).mpr (f + g).2⟩ := by
    apply Subtype.ext; change _ + _ = liftEmbedding V Z_V hV (f + g); rw [map_add]
  have h1 : Qn.bilinear (Φf + Φg) (Φf + Φg) = Q.bilinear (f + g) (f + g) := by
    rw [hsum]
    exact projDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
      hσ₂_cont hσ₂_pos hZ_cont hσeff_cont (f + g)
  have h2 := projDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
    hσ₂_cont hσ₂_pos hZ_cont hσeff_cont f
  have h3 := projDirformagrees_bilinear_self (n := n) (hn := hn) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
    hσ₂_cont hσ₂_pos hZ_cont hσeff_cont g
  have hpoln : Qn.bilinear Φf Φg = (1 / 2 : ℝ) *
      (Qn.bilinear (Φf + Φg) (Φf + Φg) - Qn.bilinear Φf Φf - Qn.bilinear Φg Φg) := by
    have hs : Qn.bilinear Φg Φf = Qn.bilinear Φf Φg := Qn.symm Φg Φf
    simp only [map_add, LinearMap.add_apply, hs]; ring
  have hpol : Q.bilinear f g = (1 / 2 : ℝ) *
      (Q.bilinear (f + g) (f + g) - Q.bilinear f f - Q.bilinear g g) := by
    have hs : Q.bilinear g f = Q.bilinear f g := Q.symm g f
    simp only [map_add, LinearMap.add_apply, hs]; ring
  change Qn.bilinear Φf Φg = Q.bilinear f g
  rw [hpoln, hpol, h1, h2, h3]

/-- Extended-real projection agreement for all $f \in L^2(\mathbb{R}, \mu_\infty)$:
`E_n.eval (Φ_n f) = E.eval f`. -/
theorem projDirformagrees_eval {n : ℕ} {hn : 0 < n} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :
    (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).eval (liftEmbedding V Z_V hV f) =
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).eval f := by
  by_cases hf : f ∈ (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).domain
  · have hΦf := (liftEmbedding_mem_slowFast_iff (n := n) (hn := hn) hV hZ hσ₁_cont hσ₁_pos
      hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont f).mpr hf
    rw [Variational.ClosedQuadraticForm.eval_of_mem _ hΦf,
      Variational.ClosedQuadraticForm.eval_of_mem _ hf]
    congr 1
    exact projDirformagrees_bilinear_self hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont ⟨f, hf⟩
  · have hΦf : liftEmbedding V Z_V hV f ∉ (slowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isSlowFastConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₁_pos
        hσ₂_cont hσ₂_pos).domain := fun h ↦ hf ((liftEmbedding_mem_slowFast_iff (n := n)
      (hn := hn) hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont f).mp h)
    rw [Variational.ClosedQuadraticForm.eval_of_not_mem _ hΦf,
      Variational.ClosedQuadraticForm.eval_of_not_mem _ hf]

/-- Isometric form-space lift $\Phi_n^1 \colon H^1(\mu_\infty) \to H_n^1(\mu)$ between the
Hilbert form spaces of `effectiveDirichletForm` and `slowFastDirichletForm`. -/
noncomputable def liftFormEmbedding {n : ℕ} (hn : 0 < n) {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).FormSpace →ₗᵢ[ℝ]
      (slowFastDirichletForm n hn V σ₁ σ₂ Z_V ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).FormSpace where
  toFun f := ⟨⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
    (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont (f : Lp ℝ 2 _)).mpr f.val.2⟩⟩
  map_add' f g := Variational.ClosedQuadraticForm.FormSpace.ext <| by
    change liftEmbedding V Z_V hV ((f : Lp ℝ 2 _) + (g : Lp ℝ 2 _)) = _
    rw [map_add]; rfl
  map_smul' c f := Variational.ClosedQuadraticForm.FormSpace.ext <| by
    change liftEmbedding V Z_V hV (c • (f : Lp ℝ 2 _)) = _
    rw [map_smul]; rfl
  norm_map' f := by
    have hsq : ‖(⟨⟨liftEmbedding V Z_V hV (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)),
        (liftEmbedding_mem_slowFast_iff hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
          hZ_cont hσeff_cont (f : Lp ℝ 2 _)).mpr f.val.2⟩⟩ :
        (slowFastDirichletForm n hn V σ₁ σ₂ Z_V
          ((isSlowFastConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₁_pos
          hσ₂_cont hσ₂_pos).FormSpace)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
        Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
        Variational.ClosedQuadraticForm.FormSpace.coe_mk]
      rw [LinearIsometry.norm_map]
      congr 1
      exact projDirformagrees_bilinear_self hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
        hZ_cont hσeff_cont f.val
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
    exact congrArg Real.sqrt hsq

end Papers.arxiv_2511_03347
end
