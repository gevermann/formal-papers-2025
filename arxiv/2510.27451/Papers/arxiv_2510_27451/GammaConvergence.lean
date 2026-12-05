module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.RecoverySequence

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.Order.LiminfLimsup

/-!
# $\Gamma$-Convergence of Penalized Bi-Martingale Optimal Transport

This module completes Section 6.3 (Lemma 2 weak convergence of the glued recovery sequence and the
quantitative $\Gamma$-$\limsup$ inequality), proves Section 6.1 (`thm:Gamma`, `cor:approx_MOT`),
and establishes Section 1.4 (`thm:approx_MOT_intro`, Proposition `\eqref{eq:Gamma_limit}`) of
Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.quarter_integral_recoveryGlueKernel_norm_sub_sq_le`: conditional
  $L^1_\gamma$ squared-displacement bound (`L1866–1870`).
* `Papers.arxiv_2510_27451.tendsto_snd_recoveryGlueMeasure`,
  `Papers.arxiv_2510_27451.tendsto_recoveryPair`: Section 6.3 Lemma 2 (`L1856–1892`).
* `Papers.arxiv_2510_27451.m2otApproxFunctional_recoveryPair_le`,
  `Papers.arxiv_2510_27451.tendsto_integral_cost_recoveryGlueMeasure`,
  `Papers.arxiv_2510_27451.limsup_m2otApproxFunctional_recoveryPair_le`,
  `Papers.arxiv_2510_27451.exists_tendsto_limsup_m2otApproxFunctional_le`: quantitative recovery
  bound, cost integral convergence, and $\Gamma$-$\limsup$ (`L1898–1954`).
* `Papers.arxiv_2510_27451.tendstoGamma_m2otApproxFunctional`: `thm:Gamma` (`L1544–1554`).
* `Papers.arxiv_2510_27451.iInf_m2otLimitFunctional_eq_iInf_ovGamma`,
  `Papers.arxiv_2510_27451.tendsto_iInf_m2otApproxFunctional`,
  `Papers.arxiv_2510_27451.exists_subseq_tendsto_isMinOn_m2otLimitFunctional`: `cor:approx_MOT`
  (`L1572–1578`) and Proposition `\eqref{eq:Gamma_limit}` (`L718–724`).
* `Papers.arxiv_2510_27451.exists_subseq_tendsto_isMinOn_martingale_of_convexOrder`,
  `Papers.arxiv_2510_27451.exists_subseq_tendsto_isMinOn_martingale_of_wasserstein`:
  `thm:approx_MOT_intro` (`L679–703`) under $Z_2$ and $W_2$ marginal convergence.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section RecoveryWeakConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma quarter_norm_sub_sq_le_symQuad (a b c : E) :
    ‖a - b‖ ^ 2 / 4 ≤ (‖c - a‖ ^ 2 + ‖c - b‖ ^ 2) / 2 := by
  have htri : ‖a - b‖ ≤ ‖c - a‖ + ‖c - b‖ := by
    rw [show a - b = (c - b) - (c - a) by abel]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖c - a‖ - ‖c - b‖)]

private lemma memLp_fst_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    (hc : TauCeti.IsCoupling γ μ ν) {p : ℝ≥0∞} (hμ : MemLp (id : E → E) p μ) :
    MemLp (Prod.fst : E × E → E) p γ :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rw [← Measure.fst, hc.fst_eq]; exact hμ)

private lemma memLp_snd_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    (hc : TauCeti.IsCoupling γ μ ν) {p : ℝ≥0∞} (hν : MemLp (id : E → E) p ν) :
    MemLp (Prod.snd : E × E → E) p γ :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
    (by rw [← Measure.snd, hc.snd_eq]; exact hν)

omit [BorelSpace E] in
/-- First component of any pair in `optBimartingalePairs μ ν` is a finite measure when `μ` is. -/
lemma isFiniteMeasure_of_opt {μ ν : Measure E} [IsFiniteMeasure μ]
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    (h : (γ, q) ∈ optBimartingalePairs μ ν) : IsFiniteMeasure γ :=
  (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp h).1).1.isFiniteMeasure

private lemma quarter_integral_norm_sub_sq_le_zolotarev2Dist {μ μ' : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hμ2 : MemLp id 2 μ) (hμ'2 : MemLp id 2 μ')
    (hmean : measureMean μ = measureMean μ')
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    (hopt : (γHat, qHat) ∈ optBimartingalePairs μ μ') :
    (1 / 4 : ℝ) * ∫ xξ, ‖xξ.1 - xξ.2‖ ^ 2 ∂γHat ≤ zolotarev2Dist μ μ' ∧
      Integrable (fun xξ : E × E ↦ ‖xξ.1 - xξ.2‖ ^ 2) γHat := by
  have hcoup := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1
  have := hcoup.isProbabilityMeasure
  obtain ⟨hζ2, _, hZ_int⟩ := memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hμ'2 hmean hopt
  dsimp only at hζ2 hZ_int
  have h1_lp := memLp_fst_of_isCoupling hcoup hμ2
  have h2_lp := memLp_snd_of_isCoupling hcoup hμ'2
  have hdiff_int : Integrable (fun xξ : E × E ↦ ‖xξ.1 - xξ.2‖ ^ 2) γHat :=
    (h1_lp.sub h2_lp).integrable_norm_pow two_ne_zero
  set ζHat := vecRnDeriv qHat γHat
  have hsym_int : Integrable (fun xξ : E × E ↦ (‖ζHat xξ - xξ.1‖ ^ 2 + ‖ζHat xξ - xξ.2‖ ^ 2) / 2)
      γHat := (((hζ2.sub h1_lp).integrable_norm_pow two_ne_zero).add
        ((hζ2.sub h2_lp).integrable_norm_pow two_ne_zero)).div_const 2
  refine ⟨?_, hdiff_int⟩
  rw [one_div, inv_mul_eq_div, ← integral_div]
  exact (integral_mono (hdiff_int.div_const 4) hsym_int fun xξ ↦
    quarter_norm_sub_sq_le_symQuad xξ.1 xξ.2 (ζHat xξ)).trans_eq hZ_int

private lemma integral_rnDeriv_sub_fst_sq_le_two_zolotarev2Dist {μ μ' : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hμ2 : MemLp id 2 μ) (hμ'2 : MemLp id 2 μ')
    (hmean : measureMean μ = measureMean μ')
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    (hopt : (γHat, qHat) ∈ optBimartingalePairs μ μ') :
    Integrable (fun xξ : E × E ↦ ‖vecRnDeriv qHat γHat xξ - xξ.1‖ ^ 2) γHat ∧
      ∫ xξ, ‖vecRnDeriv qHat γHat xξ - xξ.1‖ ^ 2 ∂γHat ≤ 2 * zolotarev2Dist μ μ' := by
  have hcoup := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1
  have := hcoup.isProbabilityMeasure
  obtain ⟨hζ2, _, hZ_eq⟩ := memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hμ'2 hmean hopt
  dsimp only at hζ2 hZ_eq
  set ζHat := vecRnDeriv qHat γHat
  have h1 : Integrable (fun xξ : E × E ↦ ‖ζHat xξ - xξ.1‖ ^ 2) γHat :=
    (hζ2.sub (memLp_fst_of_isCoupling hcoup hμ2)).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun xξ : E × E ↦ ‖ζHat xξ - xξ.2‖ ^ 2) γHat :=
    (hζ2.sub (memLp_snd_of_isCoupling hcoup hμ'2)).integrable_norm_pow two_ne_zero
  have hle : ∫ xξ, ‖ζHat xξ - xξ.1‖ ^ 2 ∂γHat ≤
      ∫ xξ, (‖ζHat xξ - xξ.1‖ ^ 2 + ‖ζHat xξ - xξ.2‖ ^ 2) ∂γHat :=
    integral_mono h1 (h1.add h2) fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  rw [integral_div] at hZ_eq; exact ⟨h1, by linarith⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma integrable_comp_of_map_eq {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} {π : α → β} {g : β → F}
    (hπ : Measurable π) (hmap : μ.map π = ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ g (π x)) μ := by
  have hg' : Integrable g (μ.map π) := by rwa [hmap]
  simpa only [Function.comp_def] using (integrable_map_measure hg'.1 hπ.aemeasurable).mp hg'

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma integral_comp_of_map_eq {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {ν : Measure β} {π : α → β}
    {g : β → F} (hπ : Measurable π) (hmap : μ.map π = ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (π x) ∂μ = ∫ y, g y ∂ν := by
  subst hmap; exact (integral_map hπ.aemeasurable hg).symm

/-- Four-variable squared-displacement bound for `recoveryGlueMeasure`:
$\frac{1}{4}\iiiint (\|x - \xi\|^2 + \|y - \eta\|^2)\,\mathrm{d}\lambda \le
Z_2(\mu, \mu') + Z_2(\nu, \nu')$. -/
theorem quarter_integral_recoveryGlueMeasure_norm_sub_sq_le
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ'2 : MemLp id 2 μ') (hν'2 : MemLp id 2 ν')
    (hmμ : measureMean μ = measureMean μ') (hmν : measureMean ν = measureMean ν')
    {γ γHat γCheck : Measure (E × E)} {qHat qCheck : VectorMeasure (E × E) E}
    (hcoup : TauCeti.IsCoupling γ μ ν) (hoptHat : (γHat, qHat) ∈ optBimartingalePairs μ μ')
    (hoptCheck : (γCheck, qCheck) ∈ optBimartingalePairs ν ν') :
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have : IsFiniteMeasure γHat := isFiniteMeasure_of_opt hoptHat
    have : IsFiniteMeasure γCheck := isFiniteMeasure_of_opt hoptCheck
    Integrable (fun p : (E × E) × (E × E) ↦ ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
        (recoveryGlueMeasure γ γHat γCheck) ∧
      (1 / 4 : ℝ) * ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
          ∂(recoveryGlueMeasure γ γHat γCheck) ≤ zolotarev2Dist μ μ' + zolotarev2Dist ν ν' := by
  dsimp only
  have hcoupHat := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hoptHat).1).1
  have hcoupCheck := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hoptCheck).1).1
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γHat := hcoupHat.isFiniteMeasure
  have : IsFiniteMeasure γCheck := hcoupCheck.isFiniteMeasure
  obtain ⟨hZ1, hint1⟩ := quarter_integral_norm_sub_sq_le_zolotarev2Dist hμ2 hμ'2 hmμ hoptHat
  obtain ⟨hZ2, hint2⟩ := quarter_integral_norm_sub_sq_le_zolotarev2Dist hν2 hν'2 hmν hoptCheck
  have hm12 : Measurable (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hm34 : Measurable (fun p : (E × E) × (E × E) ↦ (p.1.2, p.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  have h12 := map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat
  have h34 := map_snd_snd_recoveryGlueMeasure γHat hcoup hcoupCheck
  have hl1 := integrable_comp_of_map_eq hm12 h12 hint1
  have hl2 := integrable_comp_of_map_eq hm34 h34 hint2
  have hsum : Integrable (fun p : (E × E) × (E × E) ↦ ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
      (recoveryGlueMeasure γ γHat γCheck) := hl1.add hl2
  refine ⟨hsum, ?_⟩
  rw [integral_add hl1 hl2, integral_comp_of_map_eq hm12 h12 hint1.1,
    integral_comp_of_map_eq hm34 h34 hint2.1, mul_add]
  exact add_le_add hZ1 hZ2

/-- Conditional $L^1_\gamma$ squared-displacement bound for `recoveryGlueKernel`:
$\frac{1}{4}\iint \bigl(\iint (\|x - \xi\|^2 + \|y - \eta\|^2)\,
(\hat{\gamma}_x \otimes \check{\gamma}_y)(\mathrm{d}\xi\mathrm{d}\eta)\bigr)\,
\gamma(\mathrm{d}x\mathrm{d}y) \le Z_2(\mu, \mu') + Z_2(\nu, \nu')$. -/
theorem quarter_integral_recoveryGlueKernel_norm_sub_sq_le
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ'2 : MemLp id 2 μ') (hν'2 : MemLp id 2 ν')
    (hmμ : measureMean μ = measureMean μ') (hmν : measureMean ν = measureMean ν')
    {γ γHat γCheck : Measure (E × E)} {qHat qCheck : VectorMeasure (E × E) E}
    (hcoup : TauCeti.IsCoupling γ μ ν) (hoptHat : (γHat, qHat) ∈ optBimartingalePairs μ μ')
    (hoptCheck : (γCheck, qCheck) ∈ optBimartingalePairs ν ν') :
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have : IsFiniteMeasure γHat := isFiniteMeasure_of_opt hoptHat
    have : IsFiniteMeasure γCheck := isFiniteMeasure_of_opt hoptCheck
    Integrable (fun xy : E × E ↦
        ∫ ξη, (‖xy.1 - ξη.1‖ ^ 2 + ‖xy.2 - ξη.2‖ ^ 2) ∂(recoveryGlueKernel γHat γCheck xy)) γ ∧
      (1 / 4 : ℝ) * ∫ xy, (∫ ξη, (‖xy.1 - ξη.1‖ ^ 2 + ‖xy.2 - ξη.2‖ ^ 2)
          ∂(recoveryGlueKernel γHat γCheck xy)) ∂γ ≤ zolotarev2Dist μ μ' + zolotarev2Dist ν ν' := by
  dsimp only
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γHat := isFiniteMeasure_of_opt hoptHat
  have : IsFiniteMeasure γCheck := isFiniteMeasure_of_opt hoptCheck
  obtain ⟨hint, hle⟩ := quarter_integral_recoveryGlueMeasure_norm_sub_sq_le
    hμ2 hν2 hμ'2 hν'2 hmμ hmν hcoup hoptHat hoptCheck
  rw [recoveryGlueMeasure_def] at hint hle
  exact ⟨hint.integral_compProd, by rwa [← Measure.integral_compProd hint]⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma norm_bcf_sub_le_two_norm {α F : Type*} [TopologicalSpace α] [NormedAddCommGroup F]
    (Ψ : α →ᵇ F) (a b : α) : ‖Ψ b - Ψ a‖ ≤ 2 * ‖Ψ‖ :=
  (norm_sub_le _ _).trans
    ((add_le_add (Ψ.norm_coe_le_norm b) (Ψ.norm_coe_le_norm a)).trans_eq (two_mul ‖Ψ‖).symm)

private lemma integrable_norm_bcf_sub {F : Type*} [NormedAddCommGroup F]
    (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam] (Ψ : (E × E) →ᵇ F) :
    Integrable (fun p ↦ ‖Ψ p.2 - Ψ p.1‖) lam :=
  Integrable.of_bound
    (((Ψ.continuous.comp continuous_snd).sub (Ψ.continuous.comp continuous_fst)).norm
      |>.aestronglyMeasurable)
    (2 * ‖Ψ‖) (ae_of_all _ fun p ↦
      (Real.norm_of_nonneg (norm_nonneg _)).trans_le (norm_bcf_sub_le_two_norm Ψ p.1 p.2))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_bcf_sub_le_of_closedBall {F : Type*} [NormedAddCommGroup F]
    (Ψ : (E × E) →ᵇ F) {R δ ω : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hω : 0 ≤ ω)
    (huc : ∀ a ∈ Metric.closedBall (0 : E × E) (R + 1),
      ∀ b ∈ Metric.closedBall (0 : E × E) (R + 1), dist a b < δ → ‖Ψ b - Ψ a‖ ≤ ω)
    (p : (E × E) × (E × E)) :
    ‖Ψ p.2 - Ψ p.1‖ ≤ ω + (2 * ‖Ψ‖ / R ^ 2) * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2) +
        (2 * ‖Ψ‖ / δ ^ 2) * (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) := by
  have h2Ψ := norm_bcf_sub_le_two_norm Ψ p.1 p.2
  have ht2_nn : 0 ≤ (2 * ‖Ψ‖ / R ^ 2) * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2) := by positivity
  have ht3_nn : 0 ≤ (2 * ‖Ψ‖ / δ ^ 2) * (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) := by
    positivity
  by_cases hp1 : R < ‖p.1‖
  · have hsq1 : R ^ 2 ≤ ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := by
      have hm : R ≤ max ‖p.1.1‖ ‖p.1.2‖ := hp1.le
      rcases max_cases ‖p.1.1‖ ‖p.1.2‖ with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact (pow_le_pow_left₀ hR.le (heq ▸ hm) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
      · exact (pow_le_pow_left₀ hR.le (heq ▸ hm) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hmid : 2 * ‖Ψ‖ ≤ (2 * ‖Ψ‖ / R ^ 2) * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR)]
      exact mul_le_mul_of_nonneg_left hsq1 (by positivity)
    linarith
  · by_cases hp2 : δ ≤ dist p.1 p.2
    · have hsq2 : δ ^ 2 ≤ ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2 := by
        have hm : δ ≤ max ‖p.1.1 - p.2.1‖ ‖p.1.2 - p.2.2‖ := by
          rwa [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hp2
        rcases max_cases ‖p.1.1 - p.2.1‖ ‖p.1.2 - p.2.2‖ with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact (pow_le_pow_left₀ hδ0.le (heq ▸ hm) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
        · exact (pow_le_pow_left₀ hδ0.le (heq ▸ hm) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      have hright : 2 * ‖Ψ‖ ≤
          (2 * ‖Ψ‖ / δ ^ 2) * (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ0)]
        exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
      linarith
    · push Not at hp1 hp2
      have ha : p.1 ∈ Metric.closedBall (0 : E × E) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hb : p.2 ∈ Metric.closedBall (0 : E × E) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖p.2‖ ≤ ‖p.1‖ + dist p.1 p.2 := by
          rw [← dist_zero_right, ← dist_zero_right, dist_comm p.1 p.2]
          exact (dist_triangle p.2 p.1 0).trans_eq (add_comm _ _)
        linarith
      linarith [huc p.1 ha p.2 hb hp2]

private lemma tendsto_integral_norm_bcf_sub_zero {F : Type*} [NormedAddCommGroup F]
    {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {γ : Measure (E × E)} (hcoup : TauCeti.IsCoupling γ μ ν)
    {lams : ℕ → Measure ((E × E) × (E × E))} (hprob : ∀ n, IsProbabilityMeasure (lams n))
    (hfst : ∀ n, (lams n).fst = γ)
    (hdisp_int : ∀ n, Integrable (fun p ↦ ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) (lams n))
    (hdisp : Tendsto (fun n ↦ ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) ∂(lams n))
      atTop (𝓝 0)) (Ψ : (E × E) →ᵇ F) :
    Tendsto (fun n ↦ ∫ p, ‖Ψ p.2 - Ψ p.1‖ ∂(lams n)) atTop (𝓝 0) := by
  have := hcoup.isProbabilityMeasure
  have hsq_γ : Integrable (fun xy : E × E ↦ ‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2) γ :=
    ((memLp_fst_of_isCoupling hcoup hμ2).integrable_norm_pow two_ne_zero).add
      ((memLp_snd_of_isCoupling hcoup hν2).integrable_norm_pow two_ne_zero)
  set M : ℝ := ∫ xy, (‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2) ∂γ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let R : ℝ := Real.sqrt (6 * (‖Ψ‖ + 1) * (M + 1) / ε) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : 6 * (‖Ψ‖ + 1) * (M + 1) / ε ≤ R ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
  have hmid_le : (2 * ‖Ψ‖ / R ^ 2) * M < ε / 3 := by
    have hnum : (2 * ‖Ψ‖) * M < ε / 3 * R ^ 2 := by
      have h1 : (2 * ‖Ψ‖) * M < 2 * (‖Ψ‖ + 1) * (M + 1) := by nlinarith [norm_nonneg Ψ, hM_nn]
      linarith [(div_le_iff₀ hε).mp hR_sq]
    exact (div_mul_eq_mul_div _ _ _).trans_lt ((div_lt_iff₀ (sq_pos_of_pos hR_pos)).mpr hnum)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E × E) (R + 1)).uniformContinuousOn_of_continuous
      Ψ.continuous.continuousOn) (ε / 3) (by positivity)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have huc : ∀ a ∈ Metric.closedBall (0 : E × E) (R + 1),
      ∀ b ∈ Metric.closedBall (0 : E × E) (R + 1), dist a b < δ → ‖Ψ b - Ψ a‖ ≤ ε / 3 :=
    fun a ha b hb hab ↦ by
      rw [← dist_eq_norm, dist_comm]; exact (hδ₀_uc a ha b hb (hab.trans_le (min_le_left _ _))).le
  have ht : Tendsto (fun n ↦ (2 * ‖Ψ‖ / δ ^ 2) *
      ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) ∂(lams n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdisp.const_mul (2 * ‖Ψ‖ / δ ^ 2)
  filter_upwards [ht.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))] with n hn
  have := hprob n
  have h1_int := integrable_comp_of_map_eq measurable_fst (hfst n) hsq_γ
  have h1_eq : ∫ p, (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2) ∂(lams n) = M :=
    integral_comp_of_map_eq (g := fun xy : E × E ↦ ‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2)
      measurable_fst (hfst n) hsq_γ.1
  have hrhs12_int : Integrable (fun p : (E × E) × (E × E) ↦
      ε / 3 + (2 * ‖Ψ‖ / R ^ 2) * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2)) (lams n) :=
    (integrable_const (ε / 3)).add (h1_int.const_mul _)
  have hrhs_int : Integrable (fun p : (E × E) × (E × E) ↦
      (ε / 3 + (2 * ‖Ψ‖ / R ^ 2) * (‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2)) +
        (2 * ‖Ψ‖ / δ ^ 2) * (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)) (lams n) :=
    hrhs12_int.add ((hdisp_int n).const_mul _)
  have hle := integral_mono (integrable_norm_bcf_sub (lams n) Ψ) hrhs_int fun p ↦
    norm_bcf_sub_le_of_closedBall Ψ hR_pos hδ_pos (min_le_right _ _) (by positivity) huc p
  rw [integral_add hrhs12_int ((hdisp_int n).const_mul _),
    integral_add (integrable_const (ε / 3)) (h1_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, h1_eq] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; linarith

private lemma integral_inner_recoveryCondDrift_eq
    (lam : Measure ((E × E) × (E × E))) [IsFiniteMeasure lam]
    {z : (E × E) × (E × E) → E} (hz_meas : Measurable z) (hz_int : Integrable z lam)
    (Φ : (E × E) →ᵇ E) :
    ∫ᵛ ξη, Φ ξη ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ);
        lam.snd.withDensityᵥ (recoveryCondDrift lam z)] = ∫ p, ⟪Φ p.2, z p⟫ ∂lam := by
  let lam' : Measure ((E × E) × (E × E)) := lam.map Prod.swap
  have hfst_lam' : lam'.fst = lam.snd := Measure.fst_map_swap
  let z' : (E × E) × (E × E) → E := z ∘ Prod.swap
  have hz'_int : Integrable z' lam' :=
    (integrable_map_measure (hz_meas.comp measurable_swap).aestronglyMeasurable
      measurable_swap.aemeasurable).mpr (by simpa [z', Function.comp_def] using hz_int)
  have hcond_int : Integrable (recoveryCondDrift lam z) lam.snd := by
    rw [← hfst_lam']; exact hz'_int.integral_condKernel
  rw [integral_inner_withDensityᵥ hcond_int (vectorMeasure_integrable_of_bounded _
    Φ.continuous.aestronglyMeasurable fun ξη ↦ Φ.norm_coe_le_norm ξη)]
  have hf_int : Integrable (fun q : (E × E) × (E × E) ↦ ⟪Φ q.1, z' q⟫) lam' :=
    (hz'_int.norm.const_mul ‖Φ‖).mono'
      ((Φ.continuous.comp continuous_fst).aestronglyMeasurable.inner (𝕜 := ℝ) hz'_int.1)
      (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le <| (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm q.1) (norm_nonneg _)))
  have hae_comm : ∀ᵐ ξη ∂lam'.fst,
      ⟪Φ ξη, recoveryCondDrift lam z ξη⟫ = ∫ xy, ⟪Φ ξη, z' (ξη, xy)⟫ ∂(lam'.condKernel ξη) := by
    filter_upwards [hz'_int.condKernel_ae] with ξη hξη
    simpa only [recoveryCondDrift_apply, z', Function.comp_apply, Prod.swap_prod_mk,
      innerSL_apply_apply] using ((innerSL ℝ (Φ ξη)).integral_comp_comm hξη).symm
  rw [← hfst_lam', integral_congr_ae hae_comm, Measure.integral_condKernel hf_int,
    integral_map measurable_swap.aemeasurable hf_int.1]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_inner_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ g : α → E} {C : ℝ} (hψ : AEStronglyMeasurable ψ μ) (hψ_bd : ∀ p, ‖ψ p‖ ≤ C)
    (hg : Integrable g μ) : Integrable (fun p ↦ ⟪ψ p, g p⟫) μ :=
  (hg.norm.const_mul C).mono' (hψ.inner (𝕜 := ℝ) hg.1) (ae_of_all _ fun p ↦
    (Real.norm_eq_abs _).trans_le <|
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hψ_bd p) (norm_nonneg _)))

private lemma tendsto_integral_inner_bcf_rnDeriv_sub_zero
    {α : Measure E} {αs : ℕ → Measure E} [IsProbabilityMeasure α]
    (hprob_α : ∀ n, IsProbabilityMeasure (αs n)) (hα2 : MemLp id 2 α)
    (hαs2 : ∀ n, MemLp id 2 (αs n)) (hmean_α : ∀ n, measureMean (αs n) = measureMean α)
    (hZα : Tendsto (fun n ↦ zolotarev2Dist α (αs n)) atTop (𝓝 0))
    {γs : ℕ → Measure (E × E)} {qs : ℕ → VectorMeasure (E × E) E}
    (hopt : ∀ n, (γs n, qs n) ∈ optBimartingalePairs α (αs n))
    {lams : ℕ → Measure ((E × E) × (E × E))} (hprob_lam : ∀ n, IsProbabilityMeasure (lams n))
    {π : (E × E) × (E × E) → E × E} (hπ : Measurable π) (hmap : ∀ n, (lams n).map π = γs n)
    (Φ : (E × E) →ᵇ E) :
    Tendsto (fun n ↦ ∫ p, ⟪Φ p.2, vecRnDeriv (qs n) (γs n) (π p) - (π p).1⟫ ∂(lams n))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * (‖Φ‖ + 1))
  have hη : 0 < η := by positivity
  have ht : Tendsto (fun n ↦ (‖Φ‖ / (2 * η)) * zolotarev2Dist α (αs n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hZα.const_mul (‖Φ‖ / (2 * η))
  filter_upwards [ht.eventually (Iio_mem_nhds (half_pos hε))] with n hn
  have := hprob_α n; have := hprob_lam n
  have hcoup := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hopt n)).1).1
  have : IsProbabilityMeasure (γs n) := hcoup.isProbabilityMeasure
  have hζ2 :=
    (memLp_and_integrals_of_mem_optBimartingalePairs hα2 (hαs2 n) (hmean_α n).symm (hopt n)).1
  dsimp only at hζ2
  obtain ⟨hsub_sq_g, hsub_sq_le⟩ := integral_rnDeriv_sub_fst_sq_le_two_zolotarev2Dist
    hα2 (hαs2 n) (hmean_α n).symm (hopt n)
  have hsub_lam := integrable_comp_of_map_eq hπ (hmap n) hsub_sq_g
  have hsub_lam_eq := integral_comp_of_map_eq
    (g := fun xξ : E × E ↦ ‖vecRnDeriv (qs n) (γs n) xξ - xξ.1‖ ^ 2) hπ (hmap n) hsub_sq_g.1
  have hv1 := integrable_comp_of_map_eq
    (g := fun xξ : E × E ↦ vecRnDeriv (qs n) (γs n) xξ - xξ.1) hπ (hmap n)
    ((hζ2.sub (memLp_fst_of_isCoupling hcoup hα2)).integrable one_le_two)
  have habs_int := (integrable_inner_of_bounded (ψ := fun p ↦ Φ p.2)
    (Φ.continuous.comp continuous_snd).aestronglyMeasurable
    (fun p ↦ Φ.norm_coe_le_norm p.2) hv1).abs
  have hpt : ∀ p : (E × E) × (E × E),
      |⟪Φ p.2, vecRnDeriv (qs n) (γs n) (π p) - (π p).1⟫| ≤
        ‖Φ‖ * η + (‖Φ‖ / (4 * η)) * ‖vecRnDeriv (qs n) (γs n) (π p) - (π p).1‖ ^ 2 := fun p ↦ by
    set v := vecRnDeriv (qs n) (γs n) (π p) - (π p).1
    have hv : ‖v‖ ≤ η + ‖v‖ ^ 2 / (4 * η) := by
      have hexp : (‖v‖ - 2 * η) ^ 2 / (4 * η) = η + ‖v‖ ^ 2 / (4 * η) - ‖v‖ := by
        field_simp [hη.ne']; ring
      linarith [div_nonneg (sq_nonneg (‖v‖ - 2 * η)) (by positivity : (0 : ℝ) ≤ 4 * η)]
    calc |⟪Φ p.2, v⟫| ≤ ‖Φ p.2‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Φ‖ * (η + ‖v‖ ^ 2 / (4 * η)) :=
          mul_le_mul (Φ.norm_coe_le_norm p.2) hv (norm_nonneg _) (norm_nonneg Φ)
      _ = ‖Φ‖ * η + (‖Φ‖ / (4 * η)) * ‖v‖ ^ 2 := by ring
  have hrhs : Integrable (fun p ↦
      ‖Φ‖ * η + (‖Φ‖ / (4 * η)) * ‖vecRnDeriv (qs n) (γs n) (π p) - (π p).1‖ ^ 2) (lams n) :=
    (integrable_const (‖Φ‖ * η)).add (hsub_lam.const_mul _)
  have hmono := integral_mono habs_int hrhs hpt
  rw [integral_add (integrable_const _) (hsub_lam.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hsub_lam_eq] at hmono
  have hΦη : ‖Φ‖ * η < ε / 2 := by
    have h1 : (‖Φ‖ + 1) * η = ε / 2 := by dsimp only [η]; field_simp
    linarith
  have hmul_le : (‖Φ‖ / (4 * η)) * ∫ xξ, ‖vecRnDeriv (qs n) (γs n) xξ - xξ.1‖ ^ 2 ∂(γs n) ≤
      (‖Φ‖ / (2 * η)) * zolotarev2Dist α (αs n) :=
    (mul_le_mul_of_nonneg_left hsub_sq_le (by positivity)).trans_eq (by ring)
  rw [Real.dist_eq, sub_zero]
  exact (abs_integral_le_integral_abs.trans hmono).trans_lt (by linarith)

private lemma tendsto_integral_inner_bcf_sub_fst_zero
    {γ : Measure (E × E)} [IsProbabilityMeasure γ]
    {ζ : E × E → E} (hζ_meas : Measurable ζ) (hζ2 : MemLp ζ 2 γ)
    {lams : ℕ → Measure ((E × E) × (E × E))} (hprob_lam : ∀ n, IsProbabilityMeasure (lams n))
    (hfst : ∀ n, (lams n).map Prod.fst = γ) (Φ : (E × E) →ᵇ E)
    (hΦ_diff : Tendsto (fun n ↦ ∫ p, ‖Φ p.2 - Φ p.1‖ ∂(lams n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, ⟪Φ p.2 - Φ p.1, ζ p.1⟫ ∂(lams n)) atTop (𝓝 0) := by
  have hζ_sq := hζ2.integrable_norm_pow two_ne_zero
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η : ℝ := ε / (∫ xy, ‖ζ xy‖ ^ 2 ∂γ + 1)
  have hη : 0 < η := div_pos hε
    (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one)
  have hη_mul : (η / 2) * ∫ xy, ‖ζ xy‖ ^ 2 ∂γ < ε / 2 := by
    have h1 : η * (∫ xy, ‖ζ xy‖ ^ 2 ∂γ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [hη]
  have hsq_tend : Tendsto
      (fun n ↦ ((2 * η)⁻¹ * (2 * ‖Φ‖)) * ∫ p, ‖Φ p.2 - Φ p.1‖ ∂(lams n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hΦ_diff.const_mul ((2 * η)⁻¹ * (2 * ‖Φ‖))
  filter_upwards [hsq_tend.eventually (Iio_mem_nhds (half_pos hε))] with n hn
  have := hprob_lam n
  have hζ_lam := integrable_comp_of_map_eq measurable_fst (hfst n) hζ_sq
  have hζ_lam_eq := integral_comp_of_map_eq (g := fun xy : E × E ↦ ‖ζ xy‖ ^ 2)
    measurable_fst (hfst n) (hζ_meas.norm.pow_const 2).aestronglyMeasurable
  have hd_int := integrable_norm_bcf_sub (lams n) Φ
  have hζ1_lam := integrable_comp_of_map_eq measurable_fst (hfst n) (hζ2.integrable one_le_two)
  have habs_int := (integrable_inner_of_bounded (ψ := fun p ↦ Φ p.2 - Φ p.1)
    (((Φ.continuous.comp continuous_snd).sub (Φ.continuous.comp continuous_fst))
      |>.aestronglyMeasurable)
    (fun p ↦ norm_bcf_sub_le_two_norm Φ p.1 p.2) hζ1_lam).abs
  have hpt : ∀ p : (E × E) × (E × E), |⟪Φ p.2 - Φ p.1, ζ p.1⟫| ≤
      ((2 * η)⁻¹ * (2 * ‖Φ‖)) * ‖Φ p.2 - Φ p.1‖ + (η / 2) * ‖ζ p.1‖ ^ 2 := fun p ↦ by
    have hcs := abs_real_inner_le_norm (Φ p.2 - Φ p.1) (ζ p.1)
    have hyoung : ‖Φ p.2 - Φ p.1‖ * ‖ζ p.1‖ ≤
        (2 * η)⁻¹ * ‖Φ p.2 - Φ p.1‖ ^ 2 + (η / 2) * ‖ζ p.1‖ ^ 2 := by
      have hexp : (2 * η)⁻¹ * (‖Φ p.2 - Φ p.1‖ - η * ‖ζ p.1‖) ^ 2 =
          (2 * η)⁻¹ * ‖Φ p.2 - Φ p.1‖ ^ 2 + (η / 2) * ‖ζ p.1‖ ^ 2 -
            ‖Φ p.2 - Φ p.1‖ * ‖ζ p.1‖ := by field_simp [hη.ne']; ring
      linarith [mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * η))
        (sq_nonneg (‖Φ p.2 - Φ p.1‖ - η * ‖ζ p.1‖))]
    have hsq_bd : ‖Φ p.2 - Φ p.1‖ ^ 2 ≤ (2 * ‖Φ‖) * ‖Φ p.2 - Φ p.1‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (norm_bcf_sub_le_two_norm Φ p.1 p.2) (norm_nonneg _)
    have h1 : (2 * η)⁻¹ * ‖Φ p.2 - Φ p.1‖ ^ 2 ≤ ((2 * η)⁻¹ * (2 * ‖Φ‖)) * ‖Φ p.2 - Φ p.1‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_bd (by positivity)
    linarith
  have hrhs_y : Integrable (fun p ↦
      ((2 * η)⁻¹ * (2 * ‖Φ‖)) * ‖Φ p.2 - Φ p.1‖ + (η / 2) * ‖ζ p.1‖ ^ 2) (lams n) :=
    (hd_int.const_mul _).add (hζ_lam.const_mul _)
  have hmono := integral_mono habs_int hrhs_y hpt
  rw [integral_add (hd_int.const_mul _) (hζ_lam.const_mul _), integral_const_mul,
    integral_const_mul, hζ_lam_eq] at hmono
  rw [Real.dist_eq, sub_zero]
  exact (abs_integral_le_integral_abs.trans hmono).trans_lt (by linarith)

private lemma disp_tendsto_zero_of_opt_seqs
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμs2 : ∀ n, MemLp id 2 (μs n))
    (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {γ : Measure (E × E)} (hcoup : TauCeti.IsCoupling γ μ ν)
    {γHat γCheck : ℕ → Measure (E × E)} [∀ n, IsFiniteMeasure (γHat n)]
    [∀ n, IsFiniteMeasure (γCheck n)] {qHat qCheck : ℕ → VectorMeasure (E × E) E}
    (hoptHat : ∀ n, (γHat n, qHat n) ∈ optBimartingalePairs μ (μs n))
    (hoptCheck : ∀ n, (γCheck n, qCheck n) ∈ optBimartingalePairs ν (νs n)) :
    (∀ n, Integrable (fun p : (E × E) × (E × E) ↦ ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
        (recoveryGlueMeasure γ (γHat n) (γCheck n)) ∧
      (1 / 4 : ℝ) * ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
          ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)) ≤
        zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) ∧
    Tendsto (fun n ↦ ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
        ∂(recoveryGlueMeasure γ (γHat n) (γCheck n))) atTop (𝓝 0) := by
  have hbd : ∀ n, Integrable (fun p : (E × E) × (E × E) ↦
        ‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) (recoveryGlueMeasure γ (γHat n) (γCheck n)) ∧
      (1 / 4 : ℝ) * ∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2)
          ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)) ≤
        zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n) := fun n ↦ by
    have := hprob_μ n; have := hprob_ν n
    exact quarter_integral_recoveryGlueMeasure_norm_sub_sq_le hμ2 hν2 (hμs2 n) (hνs2 n)
      (hmμ n).symm (hmν n).symm hcoup (hoptHat n) (hoptCheck n)
  exact ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hZμ.add hZν).const_mul 4)
    (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ by linarith [(hbd n).2])⟩

/-- Glued marginals `(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd` converge narrowly to `γ` in
`FiniteMeasure (E × E)` when $Z_2(\mu, \mu_n) \to 0$ and $Z_2(\nu, \nu_n) \to 0$. -/
theorem tendsto_snd_recoveryGlueMeasure
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμs2 : ∀ n, MemLp id 2 (μs n))
    (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {γ : Measure (E × E)} (hcoup : TauCeti.IsCoupling γ μ ν)
    {γHat γCheck : ℕ → Measure (E × E)} {qHat qCheck : ℕ → VectorMeasure (E × E) E}
    (hoptHat : ∀ n, (γHat n, qHat n) ∈ optBimartingalePairs μ (μs n))
    (hoptCheck : ∀ n, (γCheck n, qCheck n) ∈ optBimartingalePairs ν (νs n)) :
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have : ∀ n, IsFiniteMeasure (γHat n) := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
    have : ∀ n, IsFiniteMeasure (γCheck n) := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
    Tendsto (fun n ↦ (⟨(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd, inferInstance⟩ :
        FiniteMeasure (E × E)))
      atTop (@nhds (FiniteMeasure (E × E)) _ ⟨γ, hcoup.isFiniteMeasure⟩) := by
  dsimp only
  have : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  have := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
  have := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
  let lams := fun n ↦ recoveryGlueMeasure γ (γHat n) (γCheck n)
  obtain ⟨hdisp_bd, hdisp⟩ := disp_tendsto_zero_of_opt_seqs hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
    hmμ hmν hZμ hZν hcoup hoptHat hoptCheck
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ ?_
  have hnorm := tendsto_integral_norm_bcf_sub_zero hμ2 hν2 hcoup
    (fun n ↦ inferInstance) (fun n ↦ fst_recoveryGlueMeasure γ (γHat n) (γCheck n))
    (fun n ↦ (hdisp_bd n).1) hdisp φ
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hnorm.eventually (Iio_mem_nhds hε)] with n hn
  have h2 : ∫ ξη, φ ξη ∂(lams n).snd = ∫ p, φ p.2 ∂(lams n) :=
    integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable
  have h1 : ∫ xy, φ xy ∂γ = ∫ p, φ p.1 ∂(lams n) :=
    (integral_comp_of_map_eq measurable_fst
      (fst_recoveryGlueMeasure γ (γHat n) (γCheck n)) φ.continuous.aestronglyMeasurable).symm
  have hp2_int : Integrable (fun p : (E × E) × (E × E) ↦ φ p.2) (lams n) :=
    Integrable.of_bound (φ.continuous.comp continuous_snd).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p ↦ φ.norm_coe_le_norm p.2)
  have hp1_int : Integrable (fun p : (E × E) × (E × E) ↦ φ p.1) (lams n) :=
    Integrable.of_bound (φ.continuous.comp continuous_fst).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p ↦ φ.norm_coe_le_norm p.1)
  change dist (∫ ξη, φ ξη ∂(lams n).snd) (∫ xy, φ xy ∂γ) < ε
  rw [Real.dist_eq, h2, h1, ← integral_sub hp2_int hp1_int, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_lt hn

/-- Weak convergence of `recoveryPair γ q (γHat n) (qHat n) (γCheck n) (qCheck n)` to
`⟨γ.toSignedMeasure, q⟩` in `BimartingaleMeasurePair E` when $Z_2(\mu, \mu_n) \to 0$ and
$Z_2(\nu, \nu_n) \to 0$ in $\mathcal{P}_2^b(E)$. -/
theorem tendsto_recoveryPair
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμs2 : ∀ n, MemLp id 2 (μs n))
    (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E} (hopt : (γ, q) ∈ optBimartingalePairs μ ν)
    {γHat γCheck : ℕ → Measure (E × E)} {qHat qCheck : ℕ → VectorMeasure (E × E) E}
    (hoptHat : ∀ n, (γHat n, qHat n) ∈ optBimartingalePairs μ (μs n))
    (hoptCheck : ∀ n, (γCheck n, qCheck n) ∈ optBimartingalePairs ν (νs n)) :
    have : IsFiniteMeasure γ := isFiniteMeasure_of_opt hopt
    have : ∀ n, IsFiniteMeasure (γHat n) := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
    have : ∀ n, IsFiniteMeasure (γCheck n) := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
    Tendsto (fun n ↦ recoveryPair γ q (γHat n) (qHat n) (γCheck n) (qCheck n))
      atTop (𝓝 ⟨γ.toSignedMeasure, q⟩) := by
  dsimp only
  have hp_mem := (mem_optBimartingalePairs_iff.mp hopt).1
  have hcoup := (mem_bimartingalePairs_iff.mp hp_mem).1
  have : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  have := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
  have := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
  have hζ2 := (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hopt).1
  dsimp only at hζ2 hcoup
  set ζ := vecRnDeriv q γ
  have hq_wd : γ.withDensityᵥ ζ = q :=
    (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq q γ).mp
      (mem_bimartingalePairs_iff.mp hp_mem).2.2
  have hγ_tend := tendsto_snd_recoveryGlueMeasure hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
    hmμ hmν hZμ hZν hcoup hoptHat hoptCheck
  let lams := fun n ↦ recoveryGlueMeasure γ (γHat n) (γCheck n)
  obtain ⟨hdisp_bd, hdisp⟩ := disp_tendsto_zero_of_opt_seqs hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
    hmμ hmν hZμ hZν hcoup hoptHat hoptCheck
  rw [tendsto_bimartingaleMeasurePair_iff]
  refine ⟨fun φ ↦ ?_, fun Φ ↦ ?_⟩
  · simp_rw [recoveryPair_def, VectorMeasure.integral_mul_toSignedMeasure]
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hγ_tend) φ
  · have hΦ_diff := tendsto_integral_norm_bcf_sub_zero hμ2 hν2 hcoup
      (fun n ↦ inferInstance) (fun n ↦ fst_recoveryGlueMeasure γ (γHat n) (γCheck n))
      (fun n ↦ (hdisp_bd n).1) hdisp Φ
    have hq_lim : ∫ᵛ xy, Φ xy ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] = ∫ xy, ⟪Φ xy, ζ xy⟫ ∂γ := by
      rw [← hq_wd]
      exact integral_inner_withDensityᵥ (hζ2.integrable one_le_two)
        (vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
          fun xy ↦ Φ.norm_coe_le_norm xy)
    dsimp only; rw [hq_lim]
    have hqn_eq : ∀ n,
        ∫ᵛ ξη, Φ ξη ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ);
            (recoveryPair γ q (γHat n) (qHat n) (γCheck n) (qCheck n)).q] =
          ∫ p, ⟪Φ p.2, recoveryDrift ζ (vecRnDeriv (qHat n) (γHat n))
            (vecRnDeriv (qCheck n) (γCheck n)) p⟫ ∂(lams n) := fun n ↦ by
      have := hprob_μ n; have := hprob_ν n
      have hcHat := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptHat n)).1).1
      have hcChk :=
        (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptCheck n)).1).1
      have hζHat2 :=
        (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 (hμs2 n) (hmμ n).symm (hoptHat n)).1
      have hζChk2 :=
        (memLp_and_integrals_of_mem_optBimartingalePairs hν2 (hνs2 n) (hmν n).symm (hoptCheck n)).1
      exact integral_inner_recoveryCondDrift_eq (lams n)
        (measurable_recoveryDrift (measurable_vecRnDeriv q γ)
          (measurable_vecRnDeriv (qHat n) (γHat n)) (measurable_vecRnDeriv (qCheck n) (γCheck n)))
        ((memLp_two_recoveryDrift hμ2 hν2 hcoup hcHat hcChk hζ2 hζHat2 hζChk2).integrable
          one_le_two) Φ
    simp_rw [hqn_eq]
    have ht1 := tendsto_integral_inner_bcf_sub_fst_zero (measurable_vecRnDeriv q γ) hζ2
      (fun n ↦ inferInstance) (fun n ↦ fst_recoveryGlueMeasure γ (γHat n) (γCheck n)) Φ hΦ_diff
    have ht2 := tendsto_integral_inner_bcf_rnDeriv_sub_zero hprob_μ hμ2 hμs2 hmμ hZμ
      hoptHat (lams := lams) (fun n ↦ inferInstance) (measurable_fst.fst.prodMk measurable_snd.fst)
      (fun n ↦ map_fst_fst_recoveryGlueMeasure (γCheck n) hcoup
        (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptHat n)).1).1) Φ
    have ht3 := tendsto_integral_inner_bcf_rnDeriv_sub_zero hprob_ν hν2 hνs2 hmν hZν
      hoptCheck (lams := lams) (fun n ↦ inferInstance)
      (measurable_fst.snd.prodMk measurable_snd.snd)
      (fun n ↦ map_snd_snd_recoveryGlueMeasure (γHat n) hcoup
        (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptCheck n)).1).1) Φ
    have hcomb : Tendsto (fun n ↦ ∫ xy, ⟪Φ xy, ζ xy⟫ ∂γ +
        ∫ p, ⟪Φ p.2 - Φ p.1, ζ p.1⟫ ∂(lams n) +
        ∫ p, ⟪Φ p.2, vecRnDeriv (qHat n) (γHat n) (p.1.1, p.2.1) - p.1.1⟫ ∂(lams n) +
        ∫ p, ⟪Φ p.2, vecRnDeriv (qCheck n) (γCheck n) (p.1.2, p.2.2) - p.1.2⟫ ∂(lams n))
        atTop (𝓝 (∫ xy, ⟪Φ xy, ζ xy⟫ ∂γ)) := by
      simpa only [add_zero] using ((tendsto_const_nhds.add ht1).add ht2).add ht3
    refine hcomb.congr fun n ↦ ?_
    have := hprob_μ n; have := hprob_ν n
    have hcHat := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptHat n)).1).1
    have hcChk := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp (hoptCheck n)).1).1
    dsimp only at hcHat hcChk ⊢
    have := hcHat.isProbabilityMeasure; have := hcChk.isProbabilityMeasure
    have hζHat2 :=
      (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 (hμs2 n) (hmμ n).symm (hoptHat n)).1
    have hζChk2 :=
      (memLp_and_integrals_of_mem_optBimartingalePairs hν2 (hνs2 n) (hmν n).symm (hoptCheck n)).1
    dsimp only at hζHat2 hζChk2
    have hfst := fst_recoveryGlueMeasure γ (γHat n) (γCheck n)
    have hbase := (integral_comp_of_map_eq (g := fun xy : E × E ↦ ⟪Φ xy, ζ xy⟫) measurable_fst hfst
      (Φ.continuous.aestronglyMeasurable.inner (𝕜 := ℝ)
        (measurable_vecRnDeriv q γ).aestronglyMeasurable)).symm
    have hζ_lam := integrable_comp_of_map_eq measurable_fst hfst (hζ2.integrable one_le_two)
    have hvHat : Integrable (fun p : (E × E) × (E × E) ↦
        vecRnDeriv (qHat n) (γHat n) (p.1.1, p.2.1) - p.1.1) (lams n) :=
      integrable_comp_of_map_eq (g := fun xξ : E × E ↦ vecRnDeriv (qHat n) (γHat n) xξ - xξ.1)
        (measurable_fst.fst.prodMk measurable_snd.fst)
        (map_fst_fst_recoveryGlueMeasure (γCheck n) hcoup hcHat)
        ((hζHat2.sub (memLp_fst_of_isCoupling hcHat hμ2)).integrable one_le_two)
    have hvChk : Integrable (fun p : (E × E) × (E × E) ↦
        vecRnDeriv (qCheck n) (γCheck n) (p.1.2, p.2.2) - p.1.2) (lams n) :=
      integrable_comp_of_map_eq (g := fun yη : E × E ↦ vecRnDeriv (qCheck n) (γCheck n) yη - yη.1)
        (measurable_fst.snd.prodMk measurable_snd.snd)
        (map_snd_snd_recoveryGlueMeasure (γHat n) hcoup hcChk)
        ((hζChk2.sub (memLp_fst_of_isCoupling hcChk hν2)).integrable one_le_two)
    have hi0 := integrable_inner_of_bounded (ψ := fun p ↦ Φ p.1)
      (Φ.continuous.comp continuous_fst).aestronglyMeasurable
      (fun p ↦ Φ.norm_coe_le_norm p.1) hζ_lam
    have hi1 := integrable_inner_of_bounded (ψ := fun p ↦ Φ p.2 - Φ p.1)
      (((Φ.continuous.comp continuous_snd).sub (Φ.continuous.comp continuous_fst))
        |>.aestronglyMeasurable) (fun p ↦ norm_bcf_sub_le_two_norm Φ p.1 p.2) hζ_lam
    have hi2 := integrable_inner_of_bounded (ψ := fun p ↦ Φ p.2)
      (Φ.continuous.comp continuous_snd).aestronglyMeasurable (fun p ↦ Φ.norm_coe_le_norm p.2) hvHat
    have hi3 := integrable_inner_of_bounded (ψ := fun p ↦ Φ p.2)
      (Φ.continuous.comp continuous_snd).aestronglyMeasurable (fun p ↦ Φ.norm_coe_le_norm p.2) hvChk
    have hi01 : Integrable (fun p ↦ ⟪Φ p.1, ζ p.1⟫ + ⟪Φ p.2 - Φ p.1, ζ p.1⟫) (lams n) :=
      hi0.add hi1
    have hi012 : Integrable (fun p ↦ (⟪Φ p.1, ζ p.1⟫ + ⟪Φ p.2 - Φ p.1, ζ p.1⟫) +
        ⟪Φ p.2, vecRnDeriv (qHat n) (γHat n) (p.1.1, p.2.1) - p.1.1⟫) (lams n) := hi01.add hi2
    rw [hbase, ← integral_add hi0 hi1, ← integral_add hi01 hi2, ← integral_add hi012 hi3]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [recoveryDrift_eq_add_sub, inner_add_right, inner_add_right, inner_sub_left]
    ring

/-! ### Section 6.3: Quantitative recovery bound and $\Gamma$-$\limsup$ inequality -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_add_three_sq_le (a b d : E) :
    ‖a + b + d‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + 2 * ‖d‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, d⟫ := by
  have h1 : ‖a + b + d‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, d⟫ + 2 * ⟪b, d⟫ := by
    rw [norm_add_sq_real (a + b) d, norm_add_sq_real a b, inner_add_left]; ring
  have h2 : 0 ≤ ‖b - d‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h2; linarith

private lemma integral_inner_fst_rnDeriv_sub_fst_eq_zero
    {μ ν μ' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ2 : MemLp id 2 μ) (hμ'2 : MemLp id 2 μ')
    {γ γHat : Measure (E × E)} (γCheck : Measure (E × E)) [IsFiniteMeasure γCheck]
    (hcoup : TauCeti.IsCoupling γ μ ν) {qHat : VectorMeasure (E × E) E}
    (hpHat : (γHat, qHat) ∈ bimartingalePairs μ μ') (hζHat2 : MemLp (vecRnDeriv qHat γHat) 2 γHat)
    {ζ : E × E → E} (hζ_meas : Measurable ζ) (hζ2 : MemLp ζ 2 γ) :
    have := hcoup.isFiniteMeasure
    have := (mem_bimartingalePairs_iff.mp hpHat).1.isFiniteMeasure
    Integrable (fun p : (E × E) × (E × E) ↦ ⟪ζ p.1, vecRnDeriv qHat γHat (p.1.1, p.2.1) - p.1.1⟫)
        (recoveryGlueMeasure γ γHat γCheck) ∧
      ∫ p, ⟪ζ p.1, vecRnDeriv qHat γHat (p.1.1, p.2.1) - p.1.1⟫
          ∂(recoveryGlueMeasure γ γHat γCheck) = 0 := by
  dsimp only
  have hcoupHat := (mem_bimartingalePairs_iff.mp hpHat).1
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γHat := hcoupHat.isFiniteMeasure
  have hμ_ffm := hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hμ'_ffm := hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ'2.integrable one_le_two⟩
  set ζHat := vecRnDeriv qHat γHat
  set lam := recoveryGlueMeasure γ γHat γCheck with hlam_def
  have hx_lp := memLp_fst_of_isCoupling hcoupHat hμ2
  have ha_sq := integrable_comp_of_map_eq measurable_fst
    (fst_recoveryGlueMeasure γ γHat γCheck) (hζ2.integrable_norm_pow two_ne_zero)
  have hb_sq := integrable_comp_of_map_eq (g := fun xξ : E × E ↦ ‖ζHat xξ - xξ.1‖ ^ 2)
    (measurable_fst.fst.prodMk measurable_snd.fst)
    (map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat)
    ((hζHat2.sub hx_lp).integrable_norm_pow two_ne_zero)
  have hint : Integrable (fun p : (E × E) × (E × E) ↦ ⟪ζ p.1, ζHat (p.1.1, p.2.1) - p.1.1⟫) lam :=
    (ha_sq.add hb_sq).mono'
      ((hζ_meas.comp measurable_fst).aestronglyMeasurable.inner (𝕜 := ℝ)
        (((measurable_vecRnDeriv qHat γHat).comp
          (measurable_fst.fst.prodMk measurable_snd.fst)).sub
            measurable_fst.fst).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        nlinarith [abs_real_inner_le_norm (ζ p.1) (ζHat (p.1.1, p.2.1) - p.1.1),
          sq_nonneg (‖ζ p.1‖ - ‖ζHat (p.1.1, p.2.1) - p.1.1‖)])
  refine ⟨hint, ?_⟩
  have hqHat_wd : γHat.withDensityᵥ ζHat = qHat :=
    (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq qHat γHat).mp
      (mem_bimartingalePairs_iff.mp hpHat).2.2
  have hbmHat : IsBimartingale γHat ζHat μ μ' :=
    (isBimartingale_iff_mem_bimartingalePairs hμ_ffm hμ'_ffm
      (measurable_vecRnDeriv qHat γHat) (integrable_vecRnDeriv qHat γHat)).mpr (by rwa [hqHat_wd])
  have hdisHat := ((isBimartingale_iff_disintegration hμ_ffm hμ'_ffm).mp hbmHat).2.2.2.1
  have hsub : Integrable (fun xξ : E × E ↦ ζHat xξ - xξ.1) γHat :=
    (hζHat2.sub hx_lp).integrable one_le_two
  have hξ_int_μ : ∀ᵐ x ∂μ, Integrable (fun ξ : E ↦ ζHat (x, ξ) - x) (γHat.condKernel x) := by
    simpa only [hcoupHat.fst_eq] using hsub.condKernel_ae
  have hae_γ := hcoup.measurePreserving_fst.quasiMeasurePreserving.ae (hdisHat.and hξ_int_μ)
  rw [hlam_def, recoveryGlueMeasure_def] at hint ⊢
  rw [Measure.integral_compProd hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_γ] with xy ⟨hx_mean, hx_int⟩
  have := IsMarkovKernel.isProbabilityMeasure (κ := γHat.condKernel) xy.1
  have := IsMarkovKernel.isProbabilityMeasure (κ := γCheck.condKernel) xy.2
  have hprod_int : Integrable (fun ξη : E × E ↦ ⟪ζ xy, ζHat (xy.1, ξη.1) - xy.1⟫)
      ((γHat.condKernel xy.1).prod (γCheck.condKernel xy.2)) :=
    ((innerSL ℝ (ζ xy)).integrable_comp hx_int).comp_fst (γCheck.condKernel xy.2)
  have hx_zero : ∫ ξ, (ζHat (xy.1, ξ) - xy.1) ∂(γHat.condKernel xy.1) = 0 := by
    have h1 : Integrable (fun ξ : E ↦ ζHat (xy.1, ξ)) (γHat.condKernel xy.1) :=
      (hx_int.add (integrable_const xy.1)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
    rw [integral_sub h1 (integrable_const xy.1), integral_const, probReal_univ, one_smul,
      hx_mean, sub_self]
  dsimp only [Pi.zero_apply]; rw [recoveryGlueKernel_apply, integral_prod _ hprod_int]
  simp_rw [integral_const, probReal_univ, one_smul]
  rw [show (fun ξ : E ↦ ⟪ζ xy, ζHat (xy.1, ξ) - xy.1⟫) =
      fun ξ ↦ innerSL ℝ (ζ xy) (ζHat (xy.1, ξ) - xy.1) from rfl,
    ContinuousLinearMap.integral_comp_comm _ hx_int, innerSL_apply_apply, hx_zero,
    inner_zero_right]

private lemma integral_inner_fst_rnDeriv_sub_snd_eq_zero
    {μ ν ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν2 : MemLp id 2 ν) (hν'2 : MemLp id 2 ν')
    {γ γCheck : Measure (E × E)} (γHat : Measure (E × E)) [IsFiniteMeasure γHat]
    (hcoup : TauCeti.IsCoupling γ μ ν) {qCheck : VectorMeasure (E × E) E}
    (hpCheck : (γCheck, qCheck) ∈ bimartingalePairs ν ν')
    (hζCheck2 : MemLp (vecRnDeriv qCheck γCheck) 2 γCheck)
    {ζ : E × E → E} (hζ_meas : Measurable ζ) (hζ2 : MemLp ζ 2 γ) :
    have := hcoup.isFiniteMeasure
    have := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
    Integrable (fun p : (E × E) × (E × E) ↦
        ⟪ζ p.1, vecRnDeriv qCheck γCheck (p.1.2, p.2.2) - p.1.2⟫)
        (recoveryGlueMeasure γ γHat γCheck) ∧
      ∫ p, ⟪ζ p.1, vecRnDeriv qCheck γCheck (p.1.2, p.2.2) - p.1.2⟫
          ∂(recoveryGlueMeasure γ γHat γCheck) = 0 := by
  dsimp only
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have : IsFiniteMeasure γCheck := (mem_bimartingalePairs_iff.mp hpCheck).1.isFiniteMeasure
  let sw4 : (E × E) × (E × E) → (E × E) × (E × E) := Prod.map Prod.swap Prod.swap
  have hsw4 : Measurable sw4 := measurable_swap.prodMap measurable_swap
  let ζSw : E × E → E := ζ ∘ Prod.swap
  have hζSw_meas : Measurable ζSw := hζ_meas.comp measurable_swap
  have hζSw2 : MemLp ζSw 2 (γ.map Prod.swap) :=
    (memLp_map_measure_iff hζSw_meas.aestronglyMeasurable measurable_swap.aemeasurable).mpr
      (by simpa [ζSw, Function.comp_def] using hζ2)
  obtain ⟨hintSw, hzeroSw⟩ := integral_inner_fst_rnDeriv_sub_fst_eq_zero hν2 hν'2 γHat
    hcoup.swap hpCheck hζCheck2 hζSw_meas hζSw2
  have hlam_sw := map_swap_prodMap_recoveryGlueMeasure γ γHat γCheck
  have hcomp_int := integrable_comp_of_map_eq hsw4 hlam_sw hintSw
  have hcomp_eq := integral_comp_of_map_eq hsw4 hlam_sw hintSw.1
  have hfun : (fun p : (E × E) × (E × E) ↦
        ⟪ζSw (sw4 p).1, vecRnDeriv qCheck γCheck ((sw4 p).1.1, (sw4 p).2.1) - (sw4 p).1.1⟫) =
      fun p ↦ ⟪ζ p.1, vecRnDeriv qCheck γCheck (p.1.2, p.2.2) - p.1.2⟫ := by
    ext p; simp [ζSw, sw4, Prod.map]
  rw [hfun] at hcomp_int hcomp_eq; exact ⟨hcomp_int, hcomp_eq.trans hzeroSw⟩

private lemma integral_recoveryDrift_norm_sq_sub_minDomQuadCost_le
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ'2 : MemLp id 2 μ') (hν'2 : MemLp id 2 ν')
    (hmean : measureMean μ = measureMean ν)
    (hmμ : measureMean μ' = measureMean μ) (hmν : measureMean ν' = measureMean ν)
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E} (hopt : (γ, q) ∈ optBimartingalePairs μ ν)
    {γHat : Measure (E × E)} {qHat : VectorMeasure (E × E) E}
    (hoptHat : (γHat, qHat) ∈ optBimartingalePairs μ μ')
    {γCheck : Measure (E × E)} {qCheck : VectorMeasure (E × E) E}
    (hoptCheck : (γCheck, qCheck) ∈ optBimartingalePairs ν ν') :
    have := isFiniteMeasure_of_opt hopt
    have := isFiniteMeasure_of_opt hoptHat
    have := isFiniteMeasure_of_opt hoptCheck
    (∫ p, ‖recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck) p‖ ^ 2
        ∂(recoveryGlueMeasure γ γHat γCheck)) - minDomQuadCost μ' ν' ≤
      4 * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν') := by
  dsimp only
  have hp := (mem_optBimartingalePairs_iff.mp hopt).1
  have hpHat := (mem_optBimartingalePairs_iff.mp hoptHat).1
  have hpCheck := (mem_optBimartingalePairs_iff.mp hoptCheck).1
  have hcoup := (mem_bimartingalePairs_iff.mp hp).1
  have hcoupHat := (mem_bimartingalePairs_iff.mp hpHat).1
  have hcoupCheck := (mem_bimartingalePairs_iff.mp hpCheck).1
  have := hcoup.isProbabilityMeasure
  have := hcoupHat.isProbabilityMeasure; have := hcoupCheck.isProbabilityMeasure
  obtain ⟨hζ2, hC_int, _⟩ := memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hopt
  obtain ⟨hζHat2, hCHat_int, _⟩ :=
    memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hμ'2 hmμ.symm hoptHat
  obtain ⟨hζCheck2, hCCheck_int, _⟩ :=
    memLp_and_integrals_of_mem_optBimartingalePairs hν2 hν'2 hmν.symm hoptCheck
  dsimp only at hζ2 hC_int hζHat2 hCHat_int hζCheck2 hCCheck_int
  obtain ⟨hb_g, hb_le⟩ :=
    integral_rnDeriv_sub_fst_sq_le_two_zolotarev2Dist hμ2 hμ'2 hmμ.symm hoptHat
  obtain ⟨hd_g, hd_le⟩ :=
    integral_rnDeriv_sub_fst_sq_le_two_zolotarev2Dist hν2 hν'2 hmν.symm hoptCheck
  obtain ⟨hin1_lam, hin1_zero⟩ := integral_inner_fst_rnDeriv_sub_fst_eq_zero hμ2 hμ'2 γCheck
    hcoup hpHat hζHat2 (measurable_vecRnDeriv q γ) hζ2
  obtain ⟨hin2_lam, hin2_zero⟩ := integral_inner_fst_rnDeriv_sub_snd_eq_zero hν2 hν'2 γHat
    hcoup hpCheck hζCheck2 (measurable_vecRnDeriv q γ) hζ2
  set ζ := vecRnDeriv q γ; set ζHat := vecRnDeriv qHat γHat; set ζCheck := vecRnDeriv qCheck γCheck
  set lam := recoveryGlueMeasure γ γHat γCheck; set z := recoveryDrift ζ ζHat ζCheck
  have hz2 := memLp_two_recoveryDrift hμ2 hν2 hcoup hcoupHat hcoupCheck hζ2 hζHat2 hζCheck2
  have hfst := fst_recoveryGlueMeasure γ γHat γCheck
  have h12 := map_fst_fst_recoveryGlueMeasure γCheck hcoup hcoupHat
  have h34 := map_snd_snd_recoveryGlueMeasure γHat hcoup hcoupCheck
  have ha_lam := integrable_comp_of_map_eq measurable_fst hfst (hζ2.integrable_norm_pow two_ne_zero)
  have hb_lam := integrable_comp_of_map_eq (measurable_fst.fst.prodMk measurable_snd.fst) h12 hb_g
  have hd_lam := integrable_comp_of_map_eq (measurable_fst.snd.prodMk measurable_snd.snd) h34 hd_g
  have ha_eq : ∫ p, ‖ζ p.1‖ ^ 2 ∂lam = minDomQuadCost μ ν :=
    (integral_comp_of_map_eq (g := fun xy : E × E ↦ ‖ζ xy‖ ^ 2) measurable_fst hfst
      ((measurable_vecRnDeriv q γ).norm.pow_const 2).aestronglyMeasurable).trans hC_int
  have hb_eq := integral_comp_of_map_eq (g := fun xξ : E × E ↦ ‖ζHat xξ - xξ.1‖ ^ 2)
    (measurable_fst.fst.prodMk measurable_snd.fst) h12 hb_g.1
  have hd_eq := integral_comp_of_map_eq (g := fun yη : E × E ↦ ‖ζCheck yη - yη.1‖ ^ 2)
    (measurable_fst.snd.prodMk measurable_snd.snd) h34 hd_g.1
  have hb_val : ∫ xξ, ‖ζHat xξ - xξ.1‖ ^ 2 ∂γHat =
      zolotarev2Dist μ μ' + (probMoment μ' 2 - probMoment μ 2) / 2 := by
    have hm := (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hμ'2 hpHat hζHat2).1
    dsimp only at hm; rw [integral_div, integral_div, hCHat_int] at hm
    linarith [zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hμ'2 hmμ.symm]
  have hd_val : ∫ yη, ‖ζCheck yη - yη.1‖ ^ 2 ∂γCheck =
      zolotarev2Dist ν ν' + (probMoment ν' 2 - probMoment ν 2) / 2 := by
    have hm := (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hν2 hν'2 hpCheck hζCheck2).1
    dsimp only at hm; rw [integral_div, integral_div, hCCheck_int] at hm
    linarith [zolotarev2Dist_eq_minDomQuadCost_sub hν2 hν'2 hmν.symm]
  have hs1 : Integrable (fun p : (E × E) × (E × E) ↦
      ‖ζ p.1‖ ^ 2 + 2 * ‖ζHat (p.1.1, p.2.1) - p.1.1‖ ^ 2) lam := ha_lam.add (hb_lam.const_mul 2)
  have hs2 : Integrable (fun p : (E × E) × (E × E) ↦
      (‖ζ p.1‖ ^ 2 + 2 * ‖ζHat (p.1.1, p.2.1) - p.1.1‖ ^ 2) +
        2 * ‖ζCheck (p.1.2, p.2.2) - p.1.2‖ ^ 2) lam := hs1.add (hd_lam.const_mul 2)
  have hs3 : Integrable (fun p : (E × E) × (E × E) ↦
      ((‖ζ p.1‖ ^ 2 + 2 * ‖ζHat (p.1.1, p.2.1) - p.1.1‖ ^ 2) +
        2 * ‖ζCheck (p.1.2, p.2.2) - p.1.2‖ ^ 2) +
        2 * ⟪ζ p.1, ζHat (p.1.1, p.2.1) - p.1.1⟫) lam := hs2.add (hin1_lam.const_mul 2)
  have hrhs : Integrable (fun p : (E × E) × (E × E) ↦
      (((‖ζ p.1‖ ^ 2 + 2 * ‖ζHat (p.1.1, p.2.1) - p.1.1‖ ^ 2) +
        2 * ‖ζCheck (p.1.2, p.2.2) - p.1.2‖ ^ 2) +
        2 * ⟪ζ p.1, ζHat (p.1.1, p.2.1) - p.1.1⟫) +
        2 * ⟪ζ p.1, ζCheck (p.1.2, p.2.2) - p.1.2⟫) lam := hs3.add (hin2_lam.const_mul 2)
  have hmono : ∫ p, ‖z p‖ ^ 2 ∂lam ≤
      minDomQuadCost μ ν + 2 * ∫ xξ, ‖ζHat xξ - xξ.1‖ ^ 2 ∂γHat +
        2 * ∫ yη, ‖ζCheck yη - yη.1‖ ^ 2 ∂γCheck := by
    have h := integral_mono (hz2.integrable_norm_pow two_ne_zero) hrhs fun p ↦ by
      dsimp only [z]; rw [recoveryDrift_eq_add_sub]; exact norm_add_three_sq_le _ _ _
    rw [integral_add hs3 (hin2_lam.const_mul 2), integral_add hs2 (hin1_lam.const_mul 2),
      integral_add hs1 (hd_lam.const_mul 2), integral_add ha_lam (hb_lam.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ha_eq, hb_eq, hd_eq, hin1_zero, hin2_zero] at h
    linarith
  have hmean' : measureMean μ' = measureMean ν' := hmμ.trans (hmean.trans hmν.symm)
  have hC' := zolotarev2Dist_eq_minDomQuadCost_sub hμ'2 hν'2 hmean'
  have hC := zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hν2 hmean
  have ht1 := zolotarev2Dist_triangle_of_measureMean_eq hμ2 hμ'2 hν2 hmμ.symm (hmμ.trans hmean)
  have ht2 := zolotarev2Dist_triangle_of_measureMean_eq hμ'2 hν'2 hν2 hmean' hmν
  rw [zolotarev2Dist_comm ν' ν] at ht2; linarith

/-- Quantitative upper bound for `m2otApproxFunctional` evaluated at `recoveryPair`:
$F_\varepsilon(\gamma_\varepsilon, q_\varepsilon) \le \iint c\,\mathrm{d}\gamma_\varepsilon +
\frac{2}{\varepsilon}\bigl(Z_2(\mu, \mu') + Z_2(\nu, \nu')\bigr)$. -/
theorem m2otApproxFunctional_recoveryPair_le
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν μ' ν' : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ'2 : MemLp id 2 μ') (hν'2 : MemLp id 2 ν')
    (hmean : measureMean μ = measureMean ν) (hmμ : measureMean μ' = measureMean μ)
    (hmν : measureMean ν' = measureMean ν) {γ γHat γCheck : Measure (E × E)}
    {q qHat qCheck : VectorMeasure (E × E) E} (hopt : (γ, q) ∈ optBimartingalePairs μ ν)
    (hoptHat : (γHat, qHat) ∈ optBimartingalePairs μ μ')
    (hoptCheck : (γCheck, qCheck) ∈ optBimartingalePairs ν ν') {ε : ℝ} (hε : 0 < ε) :
    have : IsFiniteMeasure γ := isFiniteMeasure_of_opt hopt
    have : IsFiniteMeasure γHat := isFiniteMeasure_of_opt hoptHat
    have : IsFiniteMeasure γCheck := isFiniteMeasure_of_opt hoptCheck
    m2otApproxFunctional c μ' ν' ε (recoveryPair γ q γHat qHat γCheck qCheck) ≤
      ((∫ z, c z ∂(recoveryGlueMeasure γ γHat γCheck).snd +
        2 / ε * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν') : ℝ) : EReal) := by
  dsimp only
  have hp := (mem_optBimartingalePairs_iff.mp hopt).1
  have hpHat := (mem_optBimartingalePairs_iff.mp hoptHat).1
  have hpCheck := (mem_optBimartingalePairs_iff.mp hoptCheck).1
  have hcoup := (mem_bimartingalePairs_iff.mp hp).1
  have hcoupHat := (mem_bimartingalePairs_iff.mp hpHat).1
  have hcoupCheck := (mem_bimartingalePairs_iff.mp hpCheck).1
  have := hcoup.isFiniteMeasure; have := hcoupHat.isFiniteMeasure
  have := hcoupCheck.isFiniteMeasure
  have hζ2 := (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hopt).1
  have hζHat2 := (memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hμ'2 hmμ.symm hoptHat).1
  have hζCheck2 := (memLp_and_integrals_of_mem_optBimartingalePairs hν2 hν'2 hmν.symm hoptCheck).1
  dsimp only at hζ2 hζHat2 hζCheck2
  set lam := recoveryGlueMeasure γ γHat γCheck
  let z := recoveryDrift (vecRnDeriv q γ) (vecRnDeriv qHat γHat) (vecRnDeriv qCheck γCheck)
  have hz_meas := measurable_recoveryDrift (measurable_vecRnDeriv q γ)
    (measurable_vecRnDeriv qHat γHat) (measurable_vecRnDeriv qCheck γCheck)
  have hz2 := memLp_two_recoveryDrift hμ2 hν2 hcoup hcoupHat hcoupCheck hζ2 hζHat2 hζCheck2
  obtain ⟨hcond2, hjensen⟩ := memLp_two_and_integral_norm_sq_recoveryCondDrift_le lam hz_meas hz2
  let γn_fm : FiniteMeasure (E × E) := ⟨lam.snd, inferInstance⟩
  set recP := recoveryPair γ q γHat qHat γCheck qCheck
  have hrec_mem : ((γn_fm : Measure (E × E)), recP.q) ∈ bimartingalePairs μ' ν' :=
    recoveryPair_mem_bimartingalePairs hμ2 hν2 hμ'2 hν'2 hp hpHat hpCheck hζ2 hζHat2 hζCheck2
  have hae_rn : recoveryCondDrift lam z =ᵐ[lam.snd] vecRnDeriv recP.q lam.snd :=
    ae_eq_vecRnDeriv_of_withDensityᵥ_eq (hcond2.integrable one_le_two) rfl
  have hrn_sq : ∫ w, ‖vecRnDeriv recP.q lam.snd w‖ ^ 2 ∂lam.snd =
      ∫ w, ‖recoveryCondDrift lam z w‖ ^ 2 ∂lam.snd :=
    integral_congr_ae (hae_rn.symm.mono fun w hw ↦ by dsimp only at *; rw [hw])
  rw [m2otApproxFunctional_eq_m2otPairCost c ε (p := recP) (γ := γn_fm) rfl hrec_mem,
    m2otPairCost_approxPenaltyCost_eq_of_memLp hc hcg hμ'2 hν'2 ε
      (minDomQuadCost μ' ν') hrec_mem (hcond2.ae_eq hae_rn), EReal.coe_le_coe_iff]
  change ∫ w, c w ∂lam.snd +
      ((∫ w, ‖vecRnDeriv recP.q lam.snd w‖ ^ 2 ∂lam.snd) - minDomQuadCost μ' ν') / (2 * ε) ≤
    ∫ w, c w ∂lam.snd + 2 / ε * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν')
  rw [hrn_sq]
  have hcore := integral_recoveryDrift_norm_sq_sub_minDomQuadCost_le hμ2 hν2 hμ'2 hν'2
    hmean hmμ hmν hopt hoptHat hoptCheck
  dsimp only at hcore
  have hdiv : ((∫ w, ‖recoveryCondDrift lam z w‖ ^ 2 ∂lam.snd) - minDomQuadCost μ' ν') / (2 * ε) ≤
      (4 * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν')) / (2 * ε) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hrew : (4 * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν')) / (2 * ε) =
      2 / ε * (zolotarev2Dist μ μ' + zolotarev2Dist ν ν') := by field_simp [hε.ne']; ring
  linarith

/-- Convergence of the cost integral $\iint c\,\mathrm{d}\gamma_n \to \iint c\,\mathrm{d}\gamma$
along the glued marginals $\gamma_n = \pi_{2,4}\#\lambda_n$. -/
theorem tendsto_integral_cost_recoveryGlueMeasure
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {γ : Measure (E × E)} (hcoup : TauCeti.IsCoupling γ μ ν)
    {γHat γCheck : ℕ → Measure (E × E)} {qHat qCheck : ℕ → VectorMeasure (E × E) E}
    (hoptHat : ∀ n, (γHat n, qHat n) ∈ optBimartingalePairs μ (μs n))
    (hoptCheck : ∀ n, (γCheck n, qCheck n) ∈ optBimartingalePairs ν (νs n)) :
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have : ∀ n, IsFiniteMeasure (γHat n) := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
    have : ∀ n, IsFiniteMeasure (γCheck n) := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
    Tendsto (fun n ↦ ∫ z, c z ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd)
      atTop (𝓝 (∫ z, c z ∂γ)) := by
  dsimp only
  have := hcoup.isProbabilityMeasure
  have := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
  have := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
  let lams := fun n ↦ recoveryGlueMeasure γ (γHat n) (γCheck n)
  obtain ⟨hdisp_bd, _⟩ := disp_tendsto_zero_of_opt_seqs hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
    hmμ hmν hZμ hZν hcoup hoptHat hoptCheck
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (4 * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)))
  have hs_tend : Tendsto (fun n ↦ ENNReal.ofReal (s n)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n ↦ 4 * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)))
        atTop (𝓝 0) := by simpa using (hZμ.add hZν).const_mul 4
    have hsq : Tendsto s atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h4
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsq
  have hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist 2 (lams n).snd γ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_tend
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hW_rpow := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top (⟨fst_recoveryGlueMeasure γ (γHat n) (γCheck n), rfl⟩ :
        TauCeti.IsCoupling (lams n) γ (lams n).snd)
    simp only [ENNReal.toReal_ofNat] at hW_rpow
    have hpt_ed : ∀ p : (E × E) × (E × E),
        edist p.1 p.2 ^ (2 : ℝ) ≤ ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) :=
      fun p ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
        refine ENNReal.ofReal_le_ofReal ?_; rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        rcases max_cases ‖p.1.1 - p.2.1‖ ‖p.1.2 - p.2.2‖ with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [heq]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hs_nn : 0 ≤ 4 * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) := by
      have := zolotarev2Dist_nonneg μ (μs n); have := zolotarev2Dist_nonneg ν (νs n); positivity
    have hlin : TauCeti.wassersteinEDist 2 γ (lams n).snd ^ (2 : ℝ) ≤
        (ENNReal.ofReal (s n)) ^ (2 : ℝ) :=
      calc TauCeti.wassersteinEDist 2 γ (lams n).snd ^ (2 : ℝ)
          ≤ ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂(lams n) := hW_rpow
        _ ≤ ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) ∂(lams n) :=
            lintegral_mono hpt_ed
        _ = ENNReal.ofReal (∫ p, (‖p.1.1 - p.2.1‖ ^ 2 + ‖p.1.2 - p.2.2‖ ^ 2) ∂(lams n)) :=
            (ofReal_integral_eq_lintegral_ofReal (hdisp_bd n).1
              (ae_of_all _ fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (4 * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n))) :=
            ENNReal.ofReal_le_ofReal (by linarith [(hdisp_bd n).2])
        _ = (ENNReal.ofReal (s n)) ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ s n) zero_le_two,
              Real.rpow_two, Real.sq_sqrt hs_nn]
    have hhalf := ENNReal.rpow_le_rpow hlin (by positivity : (0 : ℝ) ≤ 2⁻¹)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
      ENNReal.rpow_one, ENNReal.rpow_one] at hhalf
    rwa [TauCeti.wassersteinEDist_comm measurable_edist]
  have hid_γ : MemLp (id : E × E → E × E) 2 γ :=
    ((memLp_fst_of_isCoupling hcoup hμ2).norm.add
      (memLp_snd_of_isCoupling hcoup hν2).norm).mono aestronglyMeasurable_id (ae_of_all γ fun z ↦ by
      dsimp only [Pi.add_apply, id_eq]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg z.1) (norm_nonneg z.2))]
      exact max_le (le_add_of_nonneg_right (norm_nonneg z.2))
        (le_add_of_nonneg_left (norm_nonneg z.1)))
  have hγ_mom : TauCeti.HasFiniteMoment 2 γ :=
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E × E))
      measurable_edist_right.aestronglyMeasurable).mpr <|
      (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
        (ae_of_all γ fun z ↦ by simp [eDist_eq_eNorm_sub])).1 hid_γ
  rcases hcg with ⟨hr0, hr2, hD₁, hD₂, hbd⟩
  refine tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
    (Eventually.of_forall fun _ ↦ inferInstance) hγ_mom hW (0 : E × E)
    (q := r) (C := D₁ + 2 * D₂) hr0 (by simp [hr2.le]) hc fun z ↦ ?_
  have hz1 : ‖z.1‖ ^ r ≤ dist z (0 : E × E) ^ r := Real.rpow_le_rpow (norm_nonneg z.1)
    ((le_max_left ‖z.1‖ ‖z.2‖).trans_eq (dist_zero_right z).symm) hr0
  have hz2' : ‖z.2‖ ^ r ≤ dist z (0 : E × E) ^ r := Real.rpow_le_rpow (norm_nonneg z.2)
    ((le_max_right ‖z.1‖ ‖z.2‖).trans_eq (dist_zero_right z).symm) hr0
  have hrpow_nn : 0 ≤ dist z (0 : E × E) ^ r := Real.rpow_nonneg dist_nonneg r
  have hcz := hbd z.1 z.2; rw [Real.norm_eq_abs, abs_le]; exact ⟨by nlinarith, by nlinarith⟩

/-- Upper limit inequality $\limsup_{n\to\infty} F_n(\gamma_n, q_n) \le F(\gamma, q)$ along the
glued recovery sequence when $(Z_2(\mu, \mu_n) + Z_2(\nu, \nu_n)) / \varepsilon_n \to 0$. -/
theorem limsup_m2otApproxFunctional_recoveryPair_le
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμs2 : ∀ n, MemLp id 2 (μs n))
    (hνs2 : ∀ n, MemLp id 2 (νs n)) (hmμ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmν : ∀ n, measureMean (νs n) = measureMean ν) (hmean : measureMean μ = measureMean ν)
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0))
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E} (hopt : (γ, q) ∈ optBimartingalePairs μ ν)
    {γHat γCheck : ℕ → Measure (E × E)} {qHat qCheck : ℕ → VectorMeasure (E × E) E}
    (hoptHat : ∀ n, (γHat n, qHat n) ∈ optBimartingalePairs μ (μs n))
    (hoptCheck : ∀ n, (γCheck n, qCheck n) ∈ optBimartingalePairs ν (νs n)) :
    have : IsFiniteMeasure γ := isFiniteMeasure_of_opt hopt
    have : ∀ n, IsFiniteMeasure (γHat n) := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
    have : ∀ n, IsFiniteMeasure (γCheck n) := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
    Filter.limsup (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n)
        (recoveryPair γ q (γHat n) (qHat n) (γCheck n) (qCheck n))) atTop ≤
      m2otLimitFunctional c μ ν ⟨γ.toSignedMeasure, q⟩ := by
  dsimp only
  have hcoup := (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1
  have := hcoup.isFiniteMeasure; have := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
  have := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
  have hc_tend := tendsto_integral_cost_recoveryGlueMeasure hc hcg hprob_μ hprob_ν
    hμ2 hν2 hμs2 hνs2 hmμ hmν hZμ hZν hcoup hoptHat hoptCheck
  have hpen0 : Tendsto (fun n ↦ 2 * ((zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n))
      atTop (𝓝 0) := by simpa only [mul_zero] using hrate.const_mul 2
  have hpen : Tendsto (fun n ↦ 2 / εs n * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)))
      atTop (𝓝 0) := hpen0.congr fun _ ↦ by ring
  have hrhs_real : Tendsto (fun n ↦ ∫ z, c z ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd +
      2 / εs n * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n))) atTop (𝓝 (∫ z, c z ∂γ)) := by
    simpa only [add_zero] using hc_tend.add hpen
  have hrhs_ereal : Tendsto (fun n ↦ ((∫ z, c z ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd +
      2 / εs n * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) : ℝ) : EReal))
      atTop (𝓝 ((∫ z, c z ∂γ : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto _).comp hrhs_real
  have hbd : ∀ n, m2otApproxFunctional c (μs n) (νs n) (εs n)
        (recoveryPair γ q (γHat n) (qHat n) (γCheck n) (qCheck n)) ≤
      ((∫ z, c z ∂(recoveryGlueMeasure γ (γHat n) (γCheck n)).snd +
        2 / εs n * (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) : ℝ) : EReal) := fun n ↦ by
    have := hprob_μ n; have := hprob_ν n
    exact m2otApproxFunctional_recoveryPair_le hc hcg hμ2 hν2 (hμs2 n) (hνs2 n)
      hmean (hmμ n) (hmν n) hopt (hoptHat n) (hoptCheck n) (hε_pos n)
  rw [m2otLimitFunctional_eq_integral hc hcg hμ2 hν2
    (p := ⟨γ.toSignedMeasure, q⟩) (γ := ⟨γ, hcoup.isFiniteMeasure⟩) rfl hopt]
  exact (limsup_le_limsup (Eventually.of_forall hbd)).trans_eq hrhs_ereal.limsup_eq

/-- Existence of a recovery sequence `ps n → p` satisfying
`limsup F_n(ps n) ≤ m2otLimitFunctional c μ ν p` for every `p : BimartingaleMeasurePair E`. -/
theorem exists_tendsto_limsup_m2otApproxFunctional_le
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμs2 : ∀ n, MemLp id 2 (μs n))
    (hνs2 : ∀ n, MemLp id 2 (νs n)) (hmμ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmν : ∀ n, measureMean (νs n) = measureMean ν) (hmean : measureMean μ = measureMean ν)
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) (p : BimartingaleMeasurePair E) :
    ∃ ps : ℕ → BimartingaleMeasurePair E, Tendsto ps atTop (𝓝 p) ∧
      Filter.limsup (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n)) atTop ≤
        m2otLimitFunctional c μ ν p := by
  by_cases hopt_ex : ∃ γf : FiniteMeasure (E × E),
      p.gamma = (γf : Measure (E × E)).toSignedMeasure ∧
        ((γf : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν
  · rcases hopt_ex with ⟨γf, hγf, hopt⟩
    have hp_eq : p = ⟨(γf : Measure (E × E)).toSignedMeasure, p.q⟩ :=
      BimartingaleMeasurePair.ext hγf rfl
    have hexHat : ∀ n, ∃ r, r ∈ optBimartingalePairs μ (μs n) := fun n ↦ by
      have := hprob_μ n; exact nonempty_optBimartingalePairs hμ2 (hμs2 n) (hmμ n).symm
    have hexCheck : ∀ n, ∃ r, r ∈ optBimartingalePairs ν (νs n) := fun n ↦ by
      have := hprob_ν n; exact nonempty_optBimartingalePairs hν2 (hνs2 n) (hmν n).symm
    choose pHat hoptHat using hexHat; choose pCheck hoptCheck using hexCheck
    have := fun n ↦ isFiniteMeasure_of_opt (hoptHat n)
    have := fun n ↦ isFiniteMeasure_of_opt (hoptCheck n)
    refine ⟨fun n ↦ recoveryPair (γf : Measure (E × E)) p.q
      (pHat n).1 (pHat n).2 (pCheck n).1 (pCheck n).2, ?_, ?_⟩
    · rw [hp_eq]; exact tendsto_recoveryPair hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2 hmμ hmν hmean
        hZμ hZν hopt hoptHat hoptCheck
    · rw [hp_eq]; exact limsup_m2otApproxFunctional_recoveryPair_le hc hcg hprob_μ hprob_ν
        hμ2 hν2 hμs2 hνs2 hmμ hmν hmean hε_pos hZμ hZν hrate hopt hoptHat hoptCheck
  · rw [m2otLimitFunctional_eq_top_of_not_opt c hopt_ex]
    exact ⟨fun _ ↦ p, tendsto_const_nhds, le_top⟩

/-! ### Main $\Gamma$-convergence and martingale optimal transport approximation theorems -/

/-- $\Gamma$-convergence of `m2otApproxFunctional c (μs n) (νs n) (εs n)` to
`m2otLimitFunctional c μ ν` on `BimartingaleMeasurePair E`. -/
theorem tendstoGamma_m2otApproxFunctional
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n))
      (m2otLimitFunctional c μ ν) :=
  ⟨fun _ _ hu ↦ m2otLimitFunctional_le_liminf hc hcg hprob_μ hprob_ν hμ2 hν2
      hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hu,
    exists_tendsto_limsup_m2otApproxFunctional_le hc hcg hprob_μ hprob_ν hμ2 hν2
      hμs2 hνs2 hmμ hmν hmean hε_pos hZμ hZν hrate⟩

/-- Equivalence between minimizing `m2otLimitFunctional c μ ν` over `BimartingaleMeasurePair E`
and minimizing $\iint c\,\mathrm{d}\gamma$ over `ovGamma u μ ν` for any optimal `HasOneLipGrad`
potential `u` attaining `zolotarev2Dist μ ν`. -/
theorem iInf_m2otLimitFunctional_eq_iInf_ovGamma
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    (⨅ p, m2otLimitFunctional c μ ν p = ⨅ γ ∈ ovGamma u μ ν, ((∫ z, c z ∂γ : ℝ) : EReal)) ∧
      ∀ {p₀ : BimartingaleMeasurePair E} {γ₀ : FiniteMeasure (E × E)},
        p₀.gamma = (γ₀ : Measure (E × E)).toSignedMeasure →
        ((γ₀ : Measure (E × E)), p₀.q) ∈ optBimartingalePairs μ ν →
          (γ₀ : Measure (E × E)) ∈ ovGamma u μ ν ∧
            p₀.q = (γ₀ : Measure (E × E)).withDensityᵥ (fun z : E × E ↦ ovZeta u z.1 z.2) ∧
            (IsMinOn (m2otLimitFunctional c μ ν) Set.univ p₀ ↔
              IsMinOn (fun γ : Measure (E × E) ↦ ∫ z, c z ∂γ) (ovGamma u μ ν)
                (γ₀ : Measure (E × E))) := by
  have heq_inf : ⨅ p, m2otLimitFunctional c μ ν p =
      ⨅ γ ∈ ovGamma u μ ν, ((∫ z, c z ∂γ : ℝ) : EReal) := by
    refine le_antisymm (le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_) (le_iInf fun p ↦ ?_)
    · have : IsFiniteMeasure γ := (mem_ovGamma_iff.mp hγ).1.isFiniteMeasure
      let γf : FiniteMeasure (E × E) := ⟨γ, inferInstance⟩
      let q_γ := γ.withDensityᵥ (fun z : E × E ↦ ovZeta u z.1 z.2)
      have hopt_γ : (γ, q_γ) ∈ optBimartingalePairs μ ν := by
        rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu hu_opt]; exact ⟨γ, hγ, rfl⟩
      exact (iInf_le _ ⟨γ.toSignedMeasure, q_γ⟩).trans_eq
        (m2otLimitFunctional_eq_integral hc hcg hμ2 hν2
          (p := ⟨γ.toSignedMeasure, q_γ⟩) (γ := γf) rfl hopt_γ)
    · by_cases hopt_ex : ∃ γf : FiniteMeasure (E × E),
          p.gamma = (γf : Measure (E × E)).toSignedMeasure ∧
            ((γf : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν
      · rcases hopt_ex with ⟨γf, hγf, hopt⟩
        rw [m2otLimitFunctional_eq_integral hc hcg hμ2 hν2 hγf hopt]
        exact iInf₂_le (γf : Measure (E × E))
          (ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hopt).2.1
      · rw [m2otLimitFunctional_eq_top_of_not_opt c hopt_ex]; exact le_top
  refine ⟨heq_inf, fun {p₀ γ₀} hγ₀ hopt₀ ↦ ?_⟩
  obtain ⟨_, hγ₀_ov, hq₀⟩ := ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hopt₀
  have hval₀ := m2otLimitFunctional_eq_integral hc hcg hμ2 hν2 hγ₀ hopt₀
  refine ⟨hγ₀_ov, hq₀, ⟨fun hmin γ hγ ↦ ?_, fun hmin p _ ↦ ?_⟩⟩
  · change ∫ z, c z ∂(γ₀ : Measure (E × E)) ≤ ∫ z, c z ∂γ
    have hle : m2otLimitFunctional c μ ν p₀ ≤ ⨅ r, m2otLimitFunctional c μ ν r :=
      le_iInf fun r ↦ hmin (mem_univ r)
    rw [hval₀, heq_inf] at hle; exact EReal.coe_le_coe_iff.mp (hle.trans (iInf₂_le γ hγ))
  · change m2otLimitFunctional c μ ν p₀ ≤ m2otLimitFunctional c μ ν p
    have hle : ((∫ z, c z ∂(γ₀ : Measure (E × E)) : ℝ) : EReal) ≤
        ⨅ γ ∈ ovGamma u μ ν, ((∫ z, c z ∂γ : ℝ) : EReal) :=
      le_iInf fun γ ↦ le_iInf fun hγ ↦ EReal.coe_le_coe_iff.mpr (hmin hγ)
    rw [← hval₀, ← heq_inf] at hle; exact hle.trans (iInf_le _ p)

/-- Convergence of the minimal values $\inf F_n \to \inf F$ as $n \to \infty$. -/
theorem tendsto_iInf_m2otApproxFunctional
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p)
      atTop (𝓝 (⨅ p, m2otLimitFunctional c μ ν p)) := by
  have hGamma := tendstoGamma_m2otApproxFunctional hc hcg hprob_μ hprob_ν hμ2 hν2
    hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hrate
  refine tendsto_of_le_liminf_of_limsup_le ?_ hGamma.limsup_iInf_le
  have hex_min : ∀ n, ∃ p₀, IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ p₀ :=
    fun n ↦ by
      have := hprob_μ n; have := hprob_ν n
      obtain ⟨p₀, _, _, _, _, _, hmin, _, _⟩ := exists_isMinOn_m2otApproxFunctional hc hcg
        (hμs2 n) (hνs2 n) ((hmμ n).trans (hmean.trans (hmν n).symm)) (hε_pos n)
      exact ⟨p₀, hmin⟩
  choose ps hps_min using hex_min
  have hiInf_eq : (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p) =
      fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n) := funext fun n ↦
    le_antisymm (iInf_le _ (ps n)) (le_iInf fun p ↦ hps_min n (mem_univ p))
  rw [hiInf_eq]; by_contra! hlt
  obtain ⟨t, hlt_t, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨φ, hφ_mono, hφ_lt⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_t)
  obtain ⟨p₀, _, ψ, hψ_mono, _, _, hψ_tend⟩ := exists_subseq_tendsto_of_minimizers
    hc hcg (fun k ↦ hprob_μ (φ k)) (fun k ↦ hprob_ν (φ k)) hμ2 hν2
    (fun k ↦ hμs2 (φ k)) (fun k ↦ hνs2 (φ k)) (fun k ↦ hmμ (φ k)) (fun k ↦ hmν (φ k))
    hmean (hZμ.comp hφ_mono.tendsto_atTop) (hZν.comp hφ_mono.tendsto_atTop)
    (fun k ↦ hε_pos (φ k)) (hε_tend.comp hφ_mono.tendsto_atTop) (fun k ↦ hps_min (φ k))
  have hli := m2otLimitFunctional_le_liminf hc hcg
    (fun j ↦ hprob_μ (φ (ψ j))) (fun j ↦ hprob_ν (φ (ψ j))) hμ2 hν2
    (fun j ↦ hμs2 (φ (ψ j))) (fun j ↦ hνs2 (φ (ψ j))) (fun j ↦ hmμ (φ (ψ j)))
    (fun j ↦ hmν (φ (ψ j))) hmean (hZμ.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    (hZν.comp (hφ_mono.comp hψ_mono).tendsto_atTop) (fun j ↦ hε_pos (φ (ψ j)))
    (hε_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hψ_tend
  have hf_le : m2otLimitFunctional c μ ν p₀ ≤ (t : EReal) := hli.trans <|
    (liminf_le_liminf (Eventually.of_forall fun j ↦ (hφ_lt (ψ j)).le)).trans_eq (liminf_const _)
  exact ht_lt.not_ge ((iInf_le _ p₀).trans hf_le)

/-- Generalized-MOT $\Gamma$-approximation theorem (without convex order): existence of
minimizers for $(\mathrm{M^2OT}_n)$, subsequential weak convergence to a global minimizer whose
first component solves $\min_{\gamma \in \overline{\Gamma}(\mu, \nu)} \iint c\,\mathrm{d}\gamma$,
and convergence of minimal values. -/
theorem exists_subseq_tendsto_isMinOn_m2otLimitFunctional
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) :
    (∃ (ps : ℕ → BimartingaleMeasurePair E) (γs : ℕ → FiniteMeasure (E × E)), ∀ n,
      (ps n).gamma = (γs n : Measure (E × E)).toSignedMeasure ∧
        ((γs n : Measure (E × E)), (ps n).q) ∈ bimartingalePairs (μs n) (νs n) ∧
        m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n) < ⊤ ∧
        IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ (ps n)) ∧
    (∀ ps : ℕ → BimartingaleMeasurePair E,
      (∀ n, IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ (ps n)) →
        ∃ (p₀ : BimartingaleMeasurePair E) (γ₀ : FiniteMeasure (E × E)) (φ : ℕ → ℕ),
          StrictMono φ ∧ p₀.gamma = (γ₀ : Measure (E × E)).toSignedMeasure ∧
            ((γ₀ : Measure (E × E)), p₀.q) ∈ optBimartingalePairs μ ν ∧
            Tendsto (ps ∘ φ) atTop (𝓝 p₀) ∧ IsMinOn (m2otLimitFunctional c μ ν) Set.univ p₀ ∧
            ((∫ z, c z ∂(γ₀ : Measure (E × E)) : ℝ) : EReal) =
              ⨅ p, m2otLimitFunctional c μ ν p ∧
            ∀ u : E → ℝ, HasOneLipGrad u →
              ((∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) →
                (γ₀ : Measure (E × E)) ∈ ovGamma u μ ν ∧
                  IsMinOn (fun γ : Measure (E × E) ↦ ∫ z, c z ∂γ) (ovGamma u μ ν)
                    (γ₀ : Measure (E × E))) ∧
    Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p)
      atTop (𝓝 (⨅ p, m2otLimitFunctional c μ ν p)) ∧
    (∀ u : E → ℝ, HasOneLipGrad u → ((∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) →
      ⨅ p, m2otLimitFunctional c μ ν p = ⨅ γ ∈ ovGamma u μ ν, ((∫ z, c z ∂γ : ℝ) : EReal)) := by
  have hGamma := tendstoGamma_m2otApproxFunctional hc hcg hprob_μ hprob_ν hμ2 hν2
    hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hrate
  refine ⟨?_, ?_, tendsto_iInf_m2otApproxFunctional hc hcg hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
      hmμ hmν hmean hZμ hZν hε_pos hε_tend hrate,
    fun u hu hu_opt ↦ (iInf_m2otLimitFunctional_eq_iInf_ovGamma hc hcg hμ2 hν2 hmean hu hu_opt).1⟩
  · have hex : ∀ n, ∃ (p₀ : BimartingaleMeasurePair E) (γ₀ : FiniteMeasure (E × E)),
        p₀.gamma = (γ₀ : Measure (E × E)).toSignedMeasure ∧
          ((γ₀ : Measure (E × E)), p₀.q) ∈ bimartingalePairs (μs n) (νs n) ∧
          m2otApproxFunctional c (μs n) (νs n) (εs n) p₀ < ⊤ ∧
          IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ p₀ := fun n ↦ by
      have := hprob_μ n; have := hprob_ν n
      obtain ⟨p₀, γ₀, h1, h2, _, h3, h4, _, _⟩ := exists_isMinOn_m2otApproxFunctional hc hcg
        (hμs2 n) (hνs2 n) ((hmμ n).trans (hmean.trans (hmν n).symm)) (hε_pos n)
      exact ⟨p₀, γ₀, h1, h2, h3, h4⟩
    choose ps γs hspec using hex; exact ⟨ps, γs, hspec⟩
  · intro ps hps_min
    obtain ⟨p₀, γ₀, φ, hφ_mono, hγ₀, hopt₀, hps_φ⟩ := exists_subseq_tendsto_of_minimizers
      hc hcg hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hps_min
    have hmin₀ := hGamma.isMinOn_of_tendsto hps_min hφ_mono.tendsto_atTop hps_φ
    have hval₀ : ((∫ z, c z ∂(γ₀ : Measure (E × E)) : ℝ) : EReal) =
        ⨅ p, m2otLimitFunctional c μ ν p := by
      rw [← m2otLimitFunctional_eq_integral hc hcg hμ2 hν2 hγ₀ hopt₀]
      exact le_antisymm (le_iInf fun p ↦ hmin₀ (mem_univ p)) (iInf_le _ p₀)
    refine ⟨p₀, γ₀, φ, hφ_mono, hγ₀, hopt₀, hps_φ, hmin₀, hval₀, fun u hu hu_opt ↦ ?_⟩
    obtain ⟨hγ₀_ov, _, hiff⟩ :=
      (iInf_m2otLimitFunctional_eq_iInf_ovGamma hc hcg hμ2 hν2 hmean hu hu_opt).2 hγ₀ hopt₀
    exact ⟨hγ₀_ov, hiff.mp hmin₀⟩

/-- Classical martingale optimal transport $\Gamma$-approximation under `ConvexOrder μ ν` and
$Z_2$-convergence of the equal-barycentre marginals: well-posedness of $(\mathrm{M^2OT}_n)$,
`TendstoGamma`, subsequential narrow convergence of minimizers to a classical martingale optimal
transport solution `γ₀`, and convergence of minimal values. -/
theorem exists_subseq_tendsto_isMinOn_martingale_of_convexOrder
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ConvexOrder μ ν)
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) :
    (∃ (γs : ℕ → FiniteMeasure (E × E)) (qs : ℕ → VectorMeasure (E × E) E), ∀ n,
      ((γs n : Measure (E × E)), qs n) ∈ bimartingalePairs (μs n) (νs n) ∧
        m2otApproxFunctional c (μs n) (νs n) (εs n)
          ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩ < ⊤ ∧
        IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ
          ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩) ∧
    TauCeti.TendstoGamma (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n))
      (m2otLimitFunctional c μ ν) ∧
    (∀ (γs : ℕ → FiniteMeasure (E × E)) (qs : ℕ → VectorMeasure (E × E) E),
      (∀ n, IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ
        ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩) →
        ∃ (γ₀ : FiniteMeasure (E × E)) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (γs ∘ φ) atTop (@nhds (FiniteMeasure (E × E)) _ γ₀) ∧
          Tendsto (fun k ↦ (⟨(γs (φ k) : Measure (E × E)).toSignedMeasure, qs (φ k)⟩ :
            BimartingaleMeasurePair E)) atTop
            (𝓝 ⟨(γ₀ : Measure (E × E)).toSignedMeasure,
              (γ₀ : Measure (E × E)).withDensityᵥ Prod.snd⟩) ∧
          IsMartingaleCouplingMeasure (γ₀ : Measure (E × E)) μ ν ∧
          IsMinOn (fun γ : Measure (E × E) ↦ ∫ z, c z ∂γ)
            {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν} (γ₀ : Measure (E × E)) ∧
          Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p)
            atTop (𝓝 ((∫ z, c z ∂(γ₀ : Measure (E × E)) : ℝ) : EReal))) ∧
    Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p) atTop
      (𝓝 (⨅ γ ∈ {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν},
        ((∫ z, c z ∂γ : ℝ) : EReal))) := by
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def]; exact hcx.integral_id_eq
  let v : E → ℝ := fun z ↦ -(‖z‖ ^ 2 / 2)
  have hv : HasOneLipGrad v := hasOneLipGrad_half_norm_sq.neg
  have hv_opt := (convexOrder_iff_zolotarev2Dist_eq hμ2 hν2 hmean).mp hcx
  have hov_eq := (convexOrder_iff_ovGamma_eq_martingale hμ2 hν2 hmean hv hv_opt).mp hcx
  have hopt_eq := (convexOrder_iff_optBimartingalePairs_eq hμ2 hν2 hmean).mp hcx
  obtain ⟨⟨ps_ex, γs_ex, hex_spec⟩, hsubseq, htiInf, hinf_ov⟩ :=
    exists_subseq_tendsto_isMinOn_m2otLimitFunctional hc hcg hprob_μ hprob_ν
      hμ2 hν2 hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hrate
  have hGamma := tendstoGamma_m2otApproxFunctional hc hcg hprob_μ hprob_ν
    hμ2 hν2 hμs2 hνs2 hmμ hmν hmean hZμ hZν hε_pos hε_tend hrate
  refine ⟨⟨γs_ex, fun n ↦ (ps_ex n).q, fun n ↦ ?_⟩, hGamma, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hex_spec n
    have hp_eq : ps_ex n = ⟨(γs_ex n : Measure (E × E)).toSignedMeasure, (ps_ex n).q⟩ :=
      BimartingaleMeasurePair.ext h1 rfl
    exact ⟨h2, hp_eq ▸ h3, hp_eq ▸ h4⟩
  · intro γs qs hmin_seq
    let ps : ℕ → BimartingaleMeasurePair E :=
      fun n ↦ ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩
    obtain ⟨p₀, γ₀, φ, hφ_mono, hγ₀, hopt₀, hps_φ, _, hval₀, hov_min⟩ := hsubseq ps hmin_seq
    obtain ⟨hγ₀_ov, hγ₀_min⟩ := hov_min v hv hv_opt
    rw [hov_eq] at hγ₀_ov hγ₀_min
    have hopt₀' : IsMartingaleCouplingMeasure (γ₀ : Measure (E × E)) μ ν ∧
        p₀.q = (γ₀ : Measure (E × E)).withDensityᵥ Prod.snd := by rwa [hopt_eq] at hopt₀
    have hp₀_eq : p₀ = ⟨(γ₀ : Measure (E × E)).toSignedMeasure,
        (γ₀ : Measure (E × E)).withDensityᵥ Prod.snd⟩ := BimartingaleMeasurePair.ext hγ₀ hopt₀'.2
    have hγ_narrow : Tendsto (γs ∘ φ) atTop (@nhds (FiniteMeasure (E × E)) _ γ₀) :=
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun ψ ↦ by
        simpa only [ps, Function.comp_apply, hγ₀, VectorMeasure.integral_mul_toSignedMeasure]
          using (tendsto_bimartingaleMeasurePair_iff.mp hps_φ).1 ψ
    exact ⟨γ₀, φ, hφ_mono, hγ_narrow, hp₀_eq ▸ hps_φ, hγ₀_ov, hγ₀_min, hval₀ ▸ htiInf⟩
  · rw [← hov_eq, ← hinf_ov v hv hv_opt]; exact htiInf

/-- Wasserstein-$2$ formulation of the classical martingale optimal transport
$\Gamma$-approximation under `ConvexOrder μ ν`, replacing $Z_2$-convergence of the marginals by
`TauCeti.wassersteinEDist 2 (μs n) μ → 0` and `TauCeti.wassersteinEDist 2 (νs n) ν → 0`. -/
theorem exists_subseq_tendsto_isMinOn_martingale_of_wasserstein
    {c : E × E → ℝ} {r D₁ D₂ : ℝ} (hc : Continuous c) (hcg : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ConvexOrder μ ν)
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n)) (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμs2 : ∀ n, MemLp id 2 (μs n)) (hνs2 : ∀ n, MemLp id 2 (νs n))
    (hmμ : ∀ n, measureMean (μs n) = measureMean μ) (hmν : ∀ n, measureMean (νs n) = measureMean ν)
    (hWμ : Tendsto (fun n ↦ TauCeti.wassersteinEDist 2 (μs n) μ) atTop (𝓝 0))
    (hWν : Tendsto (fun n ↦ TauCeti.wassersteinEDist 2 (νs n) ν) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    (hrate : Tendsto (fun n ↦ (zolotarev2Dist μ (μs n) + zolotarev2Dist ν (νs n)) / εs n)
      atTop (𝓝 0)) :
    (∃ (γs : ℕ → FiniteMeasure (E × E)) (qs : ℕ → VectorMeasure (E × E) E), ∀ n,
      ((γs n : Measure (E × E)), qs n) ∈ bimartingalePairs (μs n) (νs n) ∧
        m2otApproxFunctional c (μs n) (νs n) (εs n)
          ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩ < ⊤ ∧
        IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ
          ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩) ∧
    TauCeti.TendstoGamma (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n))
      (m2otLimitFunctional c μ ν) ∧
    (∀ (γs : ℕ → FiniteMeasure (E × E)) (qs : ℕ → VectorMeasure (E × E) E),
      (∀ n, IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ
        ⟨(γs n : Measure (E × E)).toSignedMeasure, qs n⟩) →
        ∃ (γ₀ : FiniteMeasure (E × E)) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (γs ∘ φ) atTop (@nhds (FiniteMeasure (E × E)) _ γ₀) ∧
          Tendsto (fun k ↦ (⟨(γs (φ k) : Measure (E × E)).toSignedMeasure, qs (φ k)⟩ :
            BimartingaleMeasurePair E)) atTop
            (𝓝 ⟨(γ₀ : Measure (E × E)).toSignedMeasure,
              (γ₀ : Measure (E × E)).withDensityᵥ Prod.snd⟩) ∧
          IsMartingaleCouplingMeasure (γ₀ : Measure (E × E)) μ ν ∧
          IsMinOn (fun γ : Measure (E × E) ↦ ∫ z, c z ∂γ)
            {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν} (γ₀ : Measure (E × E)) ∧
          Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p)
            atTop (𝓝 ((∫ z, c z ∂(γ₀ : Measure (E × E)) : ℝ) : EReal))) ∧
    Tendsto (fun n ↦ ⨅ p, m2otApproxFunctional c (μs n) (νs n) (εs n) p) atTop
      (𝓝 (⨅ γ ∈ {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν},
        ((∫ z, c z ∂γ : ℝ) : EReal))) :=
  exists_subseq_tendsto_isMinOn_martingale_of_convexOrder hc hcg hcx hprob_μ hprob_ν
    hμ2 hν2 hμs2 hνs2 hmμ hmν
    (tendsto_zolotarev2Dist_of_tendsto_wassersteinEDist_two hprob_μ hμ2 hμs2 hmμ hWμ)
    (tendsto_zolotarev2Dist_of_tendsto_wassersteinEDist_two hprob_ν hν2 hνs2 hmν hWν)
    hε_pos hε_tend hrate

end RecoveryWeakConvergence
end Papers.arxiv_2510_27451
