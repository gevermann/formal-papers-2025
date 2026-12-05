module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.InterventionsSampled

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.LiminfLimsup

/-!
# Sampled Network Interventions: Sampled Heterogeneity (Remark 3.6) and Witnesses

This module formalizes the second half of Remark 3.6 (sampled heterogeneity processes in the sense
of Remark 2.21, `rem:sampling-option`) and concrete non-vacuity witnesses for Corollary 3.5
(`cor:intervention-convergence-sampled`) and Remark 3.6 (`eq:int-convergence3`) from Neuman and
Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), completely under
standard Lean axioms without `sorry`:

1. **Sampled heterogeneity processes (Remark 3.6 & Remark 2.21, `rem:sampling-option`)**:
   `sampledHeterogeneity`, `seqSampledHeterogeneity`, deterministic order-statistic profile bounds
   (`norm_sub_stepProfile_of_uniform_dev_le`, `norm_sub_stepProfile_sampledHeterogeneity_le`),
   almost-sure $L^2$ convergence (`ae_tendsto_norm_sub_stepProfile_seqSampledHeterogeneity`), and
   `cor_intervention_convergence_sampled_heterogeneity` /
   `cor_intervention_convergence_sampled_sparse_heterogeneity` showing the suboptimality rates of
   Corollary 3.5 and Remark 3.6 reduce to their graphon/Bernstein terms with uniform-in-`δ`
   constants and almost-sure convergence to `0`.
2. **Concrete non-vacuity witnesses**: `witness_cor_intervention_convergence_sampled` and
   `witness_cor_intervention_convergence_sampled_sparse` on
   `ActionSpace boolConstFiltration boolUniformMeasure 1` with nontrivial coupling
   (`ℓ_U = 1 / 4 > 0`, `ℓ_θ = 1 / 4 > 0`), asymmetric ball Lipschitzness
   `IsJointlyLipschitzUtilityOnBalls 1 2 U 5`, and genuinely decaying density
   `κ_N = (N + 1)^(-1/2) → 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator Topology unitInterval

/-! ### 1. Concentration, order-statistic, and asymptotic helpers -/

section RemarkHelpers

private lemma one_sub_le_measureReal_compl' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : Set α) :
    1 - μ.real E ≤ μ.real Eᶜ := by
  have h : (1 : ℝ) ≤ μ.real Eᶜ + μ.real E := by
    rw [← probReal_univ (μ := μ), ← Set.compl_union_self E]; exact measureReal_union_le Eᶜ E
  linarith

private lemma one_lt_log_div_of_lt_exp_neg_one'' {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) : 1 < Real.log ((N : ℝ) / δ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hδ0).mpr ?_)
  have h1 := mul_lt_mul_of_pos_left hδ1 (Real.exp_pos 1)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith

private lemma inv_sqrt_le_log_div_rpow_quarter' {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1
  calc (N : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = ((N : ℝ)⁻¹) ^ (1 / 4 : ℝ) := by rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le]
    _ ≤ (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hNpos.le)
          (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog1.le hNpos.le) (by norm_num)

private lemma rpow_half_le_rpow_quarter_of_le_one' {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
  by_cases h0 : u = 0
  · subst h0; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hu0 (Ne.symm h0)) hu1 (by norm_num)

private lemma sqrt_avellaDN_le_two_rpow_quarter {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    Real.sqrt (avellaDN N δ) ≤ 2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1
  have hu0 : 0 ≤ Real.log ((N : ℝ) / δ) / (N : ℝ) := by positivity
  calc Real.sqrt (avellaDN N δ)
      ≤ Real.sqrt (4 * Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ))) :=
        Real.sqrt_le_sqrt (avellaDN_le_four_mul_sqrt hδ0 hδ1)
    _ = 2 * Real.sqrt (Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ))) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
        congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0]; norm_num

private lemma contr_of_lt'' {α_U ℓ_U : ℝ} (hℓ0 : 0 ≤ ℓ_U) (hℓα : ℓ_U < α_U) (W : GraphonSpace) :
    ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := by
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
  exact (mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_graphon_le_one W) hℓ0).trans_lt
    (by linarith)

private lemma nonneg_of_assumptionAx'' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S₀ : Set H} {U : H → H → H → ℝ} {M : ℝ}
    (hG : AssumptionGraphon (fun _ ↦ S₀) U) (hAx : AssumptionAx (fun _ ↦ S₀) M) : 0 ≤ M := by
  obtain ⟨v, hv⟩ := (((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0).1
  exact (norm_nonneg v).trans
    (mem_boundedActionBall_iff.mp (((assumptionAx_iff (fun _ ↦ S₀) M).mp hAx) 0 hv))

private lemma cInt_nonneg' {α_U ℓ_U ℓ_θ M L_U : ℝ} {W : GraphonSpace}
    (hℓ0 : 0 ≤ ℓ_U) (hM : 0 ≤ M) (hLU : 0 ≤ L_U)
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U) :
    let d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
    let C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
    let C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
    0 ≤ 2 * L_U * (C₀ + C₁ + 1) := by
  intro d C₀ C₁
  have hlam : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]; exact norm_nonneg _
  have hC₀ : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg hℓ0 hM) (sub_pos.mpr hcontr).le)
    (le_max_left _ _)
  have hC₁ : 0 ≤ C₁ := add_nonneg hM (mul_nonneg hlam hC₀)
  positivity

private lemma tendsto_log_div_nat' {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / δ) / (N : ℝ)) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ (by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (Real.log δ⁻¹)).add tendsto_log_nat_div_nat)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show (N : ℝ) / δ = (N : ℝ) * δ⁻¹ by ring, Real.log_mul hNpos.ne' (inv_pos.mpr hδ0).ne',
    Real.log_inv]
  change -(Real.log δ * (N : ℝ)⁻¹) + Real.log (N : ℝ) / (N : ℝ) = _
  ring

private lemma norm_sampled_sub_le_rpow_neg_half' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N K_θ : ℕ} [NeZero N] {L_θ θMax : ℝ}
    {θBar : Lp H 2 (volume : Measure unitInterval)} {f : unitInterval → H}
    (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f) :
    ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
      Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hsq := norm_stepProfile_sampledIntervention_sub_sq_le (N := N) hf_ae hf_bdd hf_lip
  have hsq2 : L_θ ^ 2 / (N : ℝ) ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2 / (N : ℝ) ≤
      (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2) / (N : ℝ) := by
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    rw [add_div]; gcongr
  have hrpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; exact Real.rpow_neg_one (N : ℝ)
  exact le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt (by positivity), hrpow, ← div_eq_mul_inv]; exact hsq.trans hsq2)
    (by positivity)

private lemma norm_sampled_sub_tendsto_zero' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K_θ : ℕ} {L_θ θMax : ℝ}
    {θBar : Lp H 2 (volume : Measure unitInterval)} {f : unitInterval → H}
    (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f) :
    Tendsto (fun k : ℕ ↦ ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
    norm_sampled_sub_le_rpow_neg_half' (N := k + 1) hf_ae hf_bdd hf_lip) ?_
  simpa only [mul_zero] using hrpow.const_mul (Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2))

private lemma simpleGraph_eigenvalue_lt_of_bernstein' (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ α_U ℓ_U r : ℝ} (hκ0 : 0 < κ) (hℓ0 : 0 ≤ ℓ_U) (ω : SampleOmega N)
    (h2 : (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ ≤ r)
    (hcontr_N : ℓ_U * (1 + r) < α_U) :
    ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_sampledSimpleGraphMatrix W κ ω).smul κ⁻¹)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
      α_U * (N : ℝ) := by
  have hGsym := (isSymm_sampledSimpleGraphMatrix W κ ω).smul κ⁻¹
  have hGnn : ∀ i j, 0 ≤ (κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hκ0.le) (sampledSimpleGraphMatrix_mem_Icc W κ ω i j).1
  have hnn : ∀ x y : unitInterval,
      0 ≤ (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) x y := fun x y ↦ by
    rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, stepKernel_def,
      symmKernelOfSymmMatrix_apply]
    exact mul_nonneg (inv_nonneg.mpr hκ0.le) (sampledSimpleGraphMatrix_mem_Icc W κ ω _ _).1
  have hlam_le : graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
      (isSymm_sampledSimpleGraphMatrix W κ ω)) ≤ 1 + r := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_eq_norm_of_nonneg _ hnn,
      show kernelIntegralCLM (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
          (isSymm_sampledSimpleGraphMatrix W κ ω)) =
        kernelIntegralCLM ((stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) +
        kernelIntegralCLM (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
            (isSymm_sampledSimpleGraphMatrix W κ ω) -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) by
        rw [← kernelIntegralCLM_add]; congr 1; ext x y; simp]
    have h1 := norm_kernelIntegralCLM_graphon_le_one
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω))
    have heq2 := opNorm_simple_sub_weighted_eq W κ ω; rw [graphonOp_def] at heq2
    exact (norm_add_le _ _).trans (by linarith)
  have hlt := (mul_le_mul_of_nonneg_left hlam_le hℓ0).trans_lt hcontr_N
  have heq : graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
      (isSymm_sampledSimpleGraphMatrix W κ ω)) =
      (N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hGsym).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [graphonLargestEigenvalue_def, stepKernel_def, ← symmKernelOfSymmMatrix_smul]
    exact kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg _ hGsym hGnn
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [heq, ← mul_assoc, mul_comm ℓ_U (N : ℝ)⁻¹, mul_assoc, inv_mul_lt_iff₀ hNpos] at hlt; linarith

private lemma measurableSet_orderStatistic_dev_bad' {N : ℕ} [NeZero N] (δ : ℝ) :
    MeasurableSet {u : Fin N → unitInterval |
      ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} := by
  let V : Fin N → Set unitInterval := fun i ↦
    ⋃ (x : unitInterval) (_ : cellFin N x = i),
      {v : unitInterval | avellaDN N δ < |(x : ℝ) - (v : ℝ)|}
  have hV_open : ∀ i : Fin N, IsOpen (V i) := fun i ↦
    isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
      isOpen_lt continuous_const (continuous_const.sub continuous_subtype_val).abs
  have heq : {u : Fin N → unitInterval | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} =
      ⋃ i : Fin N, (TauCeti.orderStatistic i) ⁻¹' (V i) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, V]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨cellFin N x, x, rfl, hx⟩, fun ⟨_, x, rfl, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (hV_open i).measurableSet.preimage (TauCeti.measurable_orderStatistic i)

private lemma measurableSet_sampleOrderStatBad {N : ℕ} [NeZero N] (δ : ℝ) :
    MeasurableSet {ω : SampleOmega N |
      ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|} := by
  have heq : {ω : SampleOmega N | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|} =
      Prod.fst ⁻¹' {u : Fin N → unitInterval | ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} := by
    ext ω; simp [orderedSamplePoints_apply]
  rw [heq]
  exact (measurableSet_orderStatistic_dev_bad' δ).preimage measurable_fst

private lemma probReal_sampleOrderStatBad_le {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    (sampleMeasure N).real {ω : SampleOmega N |
      ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|} ≤ δ := by
  have heq : {ω : SampleOmega N | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|} =
      Prod.fst ⁻¹' {u : Fin N → unitInterval | ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} := by
    ext ω; simp [orderedSamplePoints_apply]
  have hmp : MeasurePreserving Prod.fst (sampleMeasure N)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)) := by
    rw [sampleMeasure_def]; exact MeasureTheory.measurePreserving_fst
  rw [heq, Measure.real,
    hmp.measure_preimage (measurableSet_orderStatistic_dev_bad' δ).nullMeasurableSet]
  exact probReal_orderStatistic_uniform_dev_le hδ0 hδ1

private lemma opNorm_weighted_le_avellaRho_of_dev_le (W : GraphonSpace) {L δ : ℝ} {K N : ℕ}
    [NeZero N] (hLipW : AssumptionLipschitzGraphon L K W)
    (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1) (ω : SampleOmega N)
    (hv : ∀ x : unitInterval,
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ avellaDN N δ) :
    ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ := by
  obtain ⟨P, hP, hW_lip⟩ := (isBlockwiseLipschitzKernel_iff L K _).mp
    ((assumptionLipschitzGraphon_iff L K W).mp hLipW)
  rcases (isIntervalPartition_iff K P).mp hP with ⟨hP_ord, hP_disj, hP_union⟩
  have hle := norm_kernelIntegralCLM_sub_weightedSample_le W (avellaDN_nonneg N δ) hKd
    P hP_ord hP_union hP_disj hW_lip (orderedSamplePoints ω) hv
  have hmat : sampledWeightedGraph W ω =
      Matrix.of fun i j ↦ W (orderedSamplePoints ω i) (orderedSamplePoints ω j) := by
    ext i j; simp [sampledWeightedGraph_apply]
  have heq : (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel =
      symmKernelOfSymmMatrix (Matrix.of fun i j ↦ W (orderedSamplePoints ω i)
        (orderedSamplePoints ω j)) (by ext i j; exact W.symm _ _) := by
    ext x y
    rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, symmKernelOfSymmMatrix_apply, hmat]
    exact (symmKernelOfSymmMatrix_apply _ _ x y).symm
  rw [heq, graphonOp_def, avellaRho_def]
  exact hle

end RemarkHelpers

/-! ### 2. Remark 3.6 (second half) & Remark 2.21 (`rem:sampling-option`): sampled heterogeneity -/

/-- Sampled heterogeneity vector $\theta^N(\omega) = (g(x_i(\omega)))_{i=1}^N$ evaluated at the
ordered uniform sample points (`rem:sampling-option`, Remark 3.6). -/
def sampledHeterogeneity {H : Type*} (g : unitInterval → H) {N : ℕ} (ω : SampleOmega N) :
    Fin N → H :=
  fun i ↦ g (orderedSamplePoints ω i)

/-- Unapplied definitional formula for `sampledHeterogeneity`. -/
theorem sampledHeterogeneity_def {H : Type*} (g : unitInterval → H) {N : ℕ}
    (ω : SampleOmega N) :
    sampledHeterogeneity g ω = fun i ↦ g (orderedSamplePoints ω i) := by
  rfl

/-- Coordinate evaluation formula for `sampledHeterogeneity`. -/
@[simp]
theorem sampledHeterogeneity_apply {H : Type*} (g : unitInterval → H) {N : ℕ}
    (ω : SampleOmega N) (i : Fin N) :
    sampledHeterogeneity g ω i = g (orderedSamplePoints ω i) := by
  rfl

/-- Sequence-level sampled heterogeneity vector $\theta^N(\omega')$ on `SeqSampleOmega`. -/
def seqSampledHeterogeneity {H : Type*} (g : unitInterval → H) (N : ℕ) (ω' : SeqSampleOmega) :
    Fin N → H :=
  sampledHeterogeneity g (ω' N)

/-- Unapplied definitional formula for `seqSampledHeterogeneity`. -/
theorem seqSampledHeterogeneity_def {H : Type*} (g : unitInterval → H) (N : ℕ)
    (ω' : SeqSampleOmega) :
    seqSampledHeterogeneity g N ω' = sampledHeterogeneity g (ω' N) := by
  rfl

/-- Coordinate evaluation formula for `seqSampledHeterogeneity`. -/
@[simp]
theorem seqSampledHeterogeneity_apply {H : Type*} (g : unitInterval → H) (N : ℕ)
    (ω' : SeqSampleOmega) (i : Fin N) :
    seqSampledHeterogeneity g N ω' i = g (orderedSamplePoints (ω' N) i) := by
  rfl

section SampledHeterogeneity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lt_of_ordConnected_disjoint' {A B : Set unitInterval}
    (hA : Set.OrdConnected A) (hB : Set.OrdConnected B) (hAB : Disjoint A B)
    {x₀ y₀ : unitInterval} (hx₀ : x₀ ∈ A) (hy₀ : y₀ ∈ B) (hxy : x₀ < y₀) :
    ∀ x ∈ A, ∀ y ∈ B, x < y := by
  intro x hx y hy; by_contra h; push Not at h
  rcases le_or_gt x₀ y with h1 | h1
  · exact Set.disjoint_left.mp hAB (hA.out hx₀ hx ⟨h1, h⟩) hy
  · exact Set.disjoint_left.mp hAB hx₀ (hB.out hy hy₀ ⟨h1.le, hxy.le⟩)

private lemma volume_real_abs_sub_le' (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (volume : Measure unitInterval).real {x : unitInterval | |(x : ℝ) - c| ≤ d} ≤ 2 * d := by
  by_cases hne : ({x : unitInterval | |(x : ℝ) - c| ≤ d}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : |(x₀ : ℝ) - c| ≤ d := hx₀
    let a : unitInterval := ⟨max 0 (c - d), le_max_left _ _,
      max_le zero_le_one ((by linarith [(abs_le.mp hx₀').1] : c - d ≤ (x₀ : ℝ)).trans x₀.2.2)⟩
    let b : unitInterval := ⟨min 1 (c + d),
      le_min zero_le_one (x₀.2.1.trans (by linarith [(abs_le.mp hx₀').2] : (x₀ : ℝ) ≤ c + d)),
      min_le_left _ _⟩
    have hset : {x : unitInterval | |(x : ℝ) - c| ≤ d} = Set.Icc a b := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      change -d ≤ (x : ℝ) - c ∧ (x : ℝ) - c ≤ d ↔ (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)
      dsimp only [a, b]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨max_le x.2.1 (by linarith), le_min x.2.2 (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [le_trans (le_max_right 0 (c - d)) h1],
          by linarith [le_trans h2 (min_le_right 1 (c + d))]⟩⟩
    rw [hset, Measure.real, unitInterval.volume_Icc]
    have hsub : (b : ℝ) - (a : ℝ) ≤ 2 * d := by
      linarith [min_le_right (1 : ℝ) (c + d), le_max_right (0 : ℝ) (c - d)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.ofReal_le_ofReal hsub)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]; positivity

private lemma exists_boundary_finset_cover' {K N : ℕ} [NeZero N] {d : ℝ}
    (P : Fin (K + 1) → Set unitInterval)
    (hP_ord : ∀ k, Set.OrdConnected (P k)) (hP_union : ⋃ k, P k = Set.univ)
    (hP_disj : Pairwise (Function.onFun Disjoint P)) (v : Fin N → unitInterval)
    (hv : ∀ x : unitInterval, |(x : ℝ) - (v (cellFin N x) : ℝ)| ≤ d) :
    ∃ S : Finset ℝ, S.card ≤ K ∧
      ∀ x : unitInterval, ∀ k : Fin (K + 1),
        x ∈ P k → v (cellFin N x) ∉ P k → ∃ c ∈ S, |(x : ℝ) - c| ≤ d := by
  classical
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ (0 : unitInterval))
  let nonemptyIdx : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ (P k).Nonempty
  have hk₀_mem : k₀ ∈ nonemptyIdx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨(0 : unitInterval), hk₀⟩⟩
  let a : Fin (K + 1) → ℝ := fun k ↦ sInf (Subtype.val '' P k)
  let S : Finset ℝ := (nonemptyIdx.erase k₀).image a
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ (nonemptyIdx.erase k₀).card := Finset.card_image_le
      _ = nonemptyIdx.card - 1 := Finset.card_erase_of_mem hk₀_mem
      _ ≤ (Finset.univ : Finset (Fin (K + 1))).card - 1 :=
          Nat.sub_le_sub_right (Finset.card_le_card (Finset.filter_subset _ _)) 1
      _ = K := by simp
  · intro x k hx hvk
    set v' : unitInterval := v (cellFin N x)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ v')
    have hjk : j ≠ k := fun h ↦ hvk (h ▸ hj)
    have hbdd : ∀ m, BddBelow (Subtype.val '' P m) :=
      fun m ↦ ⟨0, by rintro _ ⟨z, _, rfl⟩; exact z.2.1⟩
    rcases lt_or_gt_of_ne (fun h : x = v' ↦ hvk (h ▸ hx)) with hlt | hgt
    · have hall := lt_of_ordConnected_disjoint' (hP_ord k) (hP_ord j) (hP_disj hjk.symm) hx hj hlt
      have hj_ne : j ≠ k₀ := fun heq ↦ not_lt_of_ge x.2.1 (hall x hx 0 (heq ▸ hk₀))
      have hj_mem : j ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v', hj⟩⟩
      have hxa : (x : ℝ) ≤ a j := le_csInf ⟨(v' : ℝ), ⟨v', hj, rfl⟩⟩ fun r ⟨w, hw, hr⟩ ↦ by
        rw [← hr]; exact (hall x hx w hw).le
      have hav' : a j ≤ (v' : ℝ) := csInf_le (hbdd j) ⟨v', hj, rfl⟩
      refine ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hj_mem⟩, rfl⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hxa)]
      have := hv x
      have hltR : (x : ℝ) ≤ (v' : ℝ) := hlt.le
      rw [abs_of_nonpos (sub_nonpos.mpr hltR)] at this; linarith
    · have hall := lt_of_ordConnected_disjoint' (hP_ord j) (hP_ord k) (hP_disj hjk) hj hx hgt
      have hk_ne : k ≠ k₀ := fun heq ↦ not_lt_of_ge v'.2.1 (hall v' hj 0 (heq ▸ hk₀))
      have hk_mem : k ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hx⟩⟩
      have hv'a : (v' : ℝ) ≤ a k := le_csInf ⟨(x : ℝ), ⟨x, hx, rfl⟩⟩ fun r ⟨z, hz, hr⟩ ↦ by
        rw [← hr]; exact (hall v' hj z hz).le
      have hax : a k ≤ (x : ℝ) := csInf_le (hbdd k) ⟨x, hx, rfl⟩
      refine ⟨a k, Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk_ne, hk_mem⟩, rfl⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hax)]
      have := hv x
      have hgtR : (v' : ℝ) ≤ (x : ℝ) := hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hgtR)] at this; linarith

/-- Deterministic $L^2$ approximation bound for a bounded blockwise-Lipschitz heterogeneity
profile `g` sampled at any tuple `v : Fin N → unitInterval` with uniform cell deviation `≤ d`. -/
theorem norm_sub_stepProfile_of_uniform_dev_le {N K_g : ℕ} [NeZero N] {L_g gMax d : ℝ}
    (hd : 0 ≤ d) {θ : Lp H 2 (volume : Measure unitInterval)} {g : unitInterval → H}
    (hg_ae : (θ : unitInterval → H) =ᵐ[volume] g)
    (hg_bdd : ∀ x, g x ∈ boundedActionBall gMax)
    (hg_lip : IsBlockwiseLipschitzProfile L_g K_g g)
    (v : Fin N → unitInterval)
    (hv : ∀ x : unitInterval, |(x : ℝ) - (v (cellFin N x) : ℝ)| ≤ d) :
    ‖θ - stepProfile (fun i ↦ g (v i))‖ ≤
      Real.sqrt (L_g ^ 2 * d ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2 * d) := by
  have hLg : 0 ≤ L_g := hg_lip.nonneg_L
  have hgMax : 0 ≤ gMax := (norm_nonneg (g 0)).trans (mem_boundedActionBall_iff.mp (hg_bdd 0))
  obtain ⟨P, hP, hPlip⟩ := (isBlockwiseLipschitzProfile_iff L_g K_g g).mp hg_lip
  rcases (isIntervalPartition_iff K_g P).mp hP with ⟨hP_ord, hP_disj, hP_union⟩
  obtain ⟨S, hScard, hScover⟩ := exists_boundary_finset_cover' P hP_ord hP_union hP_disj v hv
  let E : Set unitInterval := ⋃ c ∈ S, {x : unitInterval | |(x : ℝ) - c| ≤ d}
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion S fun c _ ↦
    measurableSet_le (continuous_subtype_val.sub continuous_const).abs.measurable measurable_const
  have hE_vol : (volume : Measure unitInterval).real E ≤ 2 * (K_g : ℝ) * d :=
    calc (volume : Measure unitInterval).real E
        ≤ ∑ c ∈ S, (volume : Measure unitInterval).real {x : unitInterval | |(x : ℝ) - c| ≤ d} :=
          measureReal_biUnion_finset_le S _
      _ ≤ ∑ _c ∈ S, (2 * d) := Finset.sum_le_sum fun c _ ↦ volume_real_abs_sub_le' c hd
      _ = (S.card : ℝ) * (2 * d) := by simp
      _ ≤ (K_g : ℝ) * (2 * d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
      _ = 2 * (K_g : ℝ) * d := by ring
  let dom : unitInterval → ℝ := fun x ↦
    L_g ^ 2 * d ^ 2 + E.indicator (fun _ ↦ 4 * gMax ^ 2) x
  have hdom_int : Integrable dom volume :=
    (integrable_const _).add ((integrable_const _).indicator hE_meas)
  set diff : Lp H 2 (volume : Measure unitInterval) := θ - stepProfile (fun i ↦ g (v i))
  have hsq_eq : ‖diff‖ ^ 2 = ∫ x : unitInterval, ‖diff x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (diff x))
  have hsq_int : Integrable (fun x : unitInterval ↦ ‖diff x‖ ^ 2) volume :=
    ((Lp.memLp diff).norm.integrable_mul (Lp.memLp diff).norm).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsq_le : ‖diff‖ ^ 2 ≤ L_g ^ 2 * d ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2 * d := by
    rw [hsq_eq]
    calc ∫ x : unitInterval, ‖diff x‖ ^ 2 ∂volume
        ≤ ∫ x : unitInterval, dom x ∂volume := by
          refine integral_mono_ae hsq_int hdom_int ?_
          filter_upwards [Lp.coeFn_sub θ (stepProfile (fun i ↦ g (v i))),
            coeFn_stepProfile (fun i ↦ g (v i)), hg_ae] with x hsub hstep hgx
          change ‖(θ - stepProfile (fun i ↦ g (v i))) x‖ ^ 2 ≤ dom x
          rw [hsub, Pi.sub_apply, hstep, hgx]
          dsimp only [dom]
          by_cases hxE : x ∈ E
          · rw [Set.indicator_of_mem hxE]
            have hnorm : ‖g x - g (v (cellFin N x))‖ ≤ 2 * gMax := by
              have h1 := mem_boundedActionBall_iff.mp (hg_bdd x)
              have h2 := mem_boundedActionBall_iff.mp (hg_bdd (v (cellFin N x)))
              exact (norm_sub_le _ _).trans (by linarith)
            have hsq' : ‖g x - g (v (cellFin N x))‖ ^ 2 ≤ 4 * gMax ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
            nlinarith [sq_nonneg (L_g * d)]
          · rw [Set.indicator_of_notMem hxE, add_zero]
            obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ x)
            have hvk : v (cellFin N x) ∈ P k := by
              by_contra hnot
              obtain ⟨c, hcS, hxc⟩ := hScover x k hxk hnot
              exact hxE (Set.mem_iUnion₂.mpr ⟨c, hcS, hxc⟩)
            have hnorm : ‖g x - g (v (cellFin N x))‖ ≤ L_g * d :=
              (hPlip k x hxk _ hvk).trans (mul_le_mul_of_nonneg_left (hv x) hLg)
            exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
      _ = L_g ^ 2 * d ^ 2 + 4 * gMax ^ 2 * (volume : Measure unitInterval).real E := by
          dsimp only [dom]
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas),
            integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
            smul_eq_mul]
          ring
      _ ≤ L_g ^ 2 * d ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2 * d := by
          have h4 : 4 * gMax ^ 2 * (volume : Measure unitInterval).real E ≤
              4 * gMax ^ 2 * (2 * (K_g : ℝ) * d) :=
            mul_le_mul_of_nonneg_left hE_vol (by positivity)
          linarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Deterministic order-statistic $L^2$ error bound for `sampledHeterogeneity g ω`:
if every ordered sample point satisfies `|x_(i) - (i + 1) / (N + 1)| ≤ d`, then
`‖θ - stepProfile (sampledHeterogeneity g ω)‖` is bounded by
`√(L_g² (d + N⁻¹)² + 8 K_g gMax² (d + N⁻¹))`. -/
theorem norm_sub_stepProfile_sampledHeterogeneity_le {N K_g : ℕ} [NeZero N] {L_g gMax d : ℝ}
    (hd : 0 ≤ d) {θ : Lp H 2 (volume : Measure unitInterval)} {g : unitInterval → H}
    (hg_ae : (θ : unitInterval → H) =ᵐ[volume] g)
    (hg_bdd : ∀ x, g x ∈ boundedActionBall gMax)
    (hg_lip : IsBlockwiseLipschitzProfile L_g K_g g)
    (ω : SampleOmega N)
    (hord : ∀ i : Fin N,
      |(orderedSamplePoints ω i : ℝ) - ((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ)| ≤ d) :
    ‖θ - stepProfile (sampledHeterogeneity g ω)‖ ≤
      Real.sqrt (L_g ^ 2 * (d + (N : ℝ)⁻¹) ^ 2 +
        8 * (K_g : ℝ) * gMax ^ 2 * (d + (N : ℝ)⁻¹)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hv : ∀ x : unitInterval,
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ d + (N : ℝ)⁻¹ := by
    intro x
    set i : Fin N := cellFin N x
    have hlow : ((i : ℕ) : ℝ) / (N : ℝ) ≤ (x : ℝ) := by
      simpa [i, coe_cellFin] using cellIdx_div_le N x
    have hhi : (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / (N : ℝ) := by
      simpa [i, coe_cellFin] using le_cellIdx_add_one_div (NeZero.pos N) x
    have hmid_lo : ((i : ℕ) : ℝ) / (N : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ) := by
      rw [div_le_div_iff₀ hNpos hN1pos]
      have hiN : ((i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
      nlinarith
    have hmid_hi : ((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hN1pos hNpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have hcell : |(x : ℝ) - ((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ)| ≤ (N : ℝ)⁻¹ := by
      have hdiff : ((i : ℕ) + 1 : ℝ) / (N : ℝ) - ((i : ℕ) : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
        field_simp [hNpos.ne']; ring
      rw [abs_le]
      constructor <;> linarith
    have htri := abs_sub_le (x : ℝ) (((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ))
      (orderedSamplePoints ω i : ℝ)
    rw [abs_sub_comm (((i : ℕ) + 1 : ℝ) / ((N : ℕ) + 1 : ℝ))] at htri
    linarith [hord i]
  rw [sampledHeterogeneity_def]
  exact norm_sub_stepProfile_of_uniform_dev_le (by positivity) hg_ae hg_bdd hg_lip
    (orderedSamplePoints ω) hv

private lemma bcDelta_pos' (k : ℕ) : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity

private lemma bcDelta_lt_exp_neg_one' {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ < Real.exp (-1) := by
  have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
  rw [Real.exp_neg]
  have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact inv_strictAnti₀ (Real.exp_pos 1) (lt_of_lt_of_le he4 (by nlinarith))

private lemma tendsto_avellaDN_bcDelta' :
    Tendsto (fun k : ℕ ↦ avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
  have hlog3 : Tendsto (fun k : ℕ ↦
      Real.log (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦
        Real.log (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ)) =
        fun k : ℕ ↦ 3 * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      ext k; rw [div_inv_eq_mul, show ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) by ring, Real.log_pow]; push_cast; ring
    rw [heq]
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_log_nat_div_nat.comp (tendsto_add_atTop_nat 1)).const_mul (3 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ avellaDN_nonneg _ _) ?_
    (by simpa only [Real.sqrt_zero, mul_zero] using (hlog3.sqrt).const_mul (4 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact avellaDN_le_four_mul_sqrt (bcDelta_pos' k) (bcDelta_lt_exp_neg_one' hk)

/-- Almost-sure $L^2$ convergence of `stepProfile (seqSampledHeterogeneity g (N + 1) ω')` to `θ`
on `(SeqSampleOmega, seqSampleMeasure)` for any bounded blockwise-Lipschitz representative `g` of
`θ`. -/
theorem ae_tendsto_norm_sub_stepProfile_seqSampledHeterogeneity {K_g : ℕ} {L_g gMax : ℝ}
    {θ : Lp H 2 (volume : Measure unitInterval)} {g : unitInterval → H}
    (hg_ae : (θ : unitInterval → H) =ᵐ[volume] g)
    (hg_bdd : ∀ x, g x ∈ boundedActionBall gMax)
    (hg_lip : IsBlockwiseLipschitzProfile L_g K_g g) :
    ∀ᵐ ω' ∂seqSampleMeasure,
      Tendsto (fun k : ℕ ↦ ‖θ - stepProfile (seqSampledHeterogeneity g (k + 1) ω')‖)
        atTop (𝓝 0) := by
  let B : (k : ℕ) → Set (SampleOmega (k + 1)) := fun k ↦
    {ω | ∃ x : unitInterval, avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin (k + 1) x) : ℝ)|}
  let E : ℕ → Set SeqSampleOmega := fun k ↦
    if 1 ≤ k then Function.eval (k + 1) ⁻¹' (B k) else ∅
  have hsum : (∑' k : ℕ, seqSampleMeasure (E k)) ≠ ⊤ := by
    have hE_le : ∀ k : ℕ, seqSampleMeasure (E k) ≤
        ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun k ↦ by
      by_cases hk : 1 ≤ k
      · simp only [E, hk, ↓reduceIte]
        rw [(measurePreserving_eval_seqSampleMeasure (k + 1)).measure_preimage
          (measurableSet_sampleOrderStatBad _).nullMeasurableSet,
          ← ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure (k + 1)) (B k))]
        exact ENNReal.ofReal_le_ofReal
          (probReal_sampleOrderStatBad_le (bcDelta_pos' k) (bcDelta_lt_exp_neg_one' hk))
      · simp [E, hk]
    have hsumm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
        (by norm_num : 1 < 2))).congr fun k ↦ by simp [one_div]
    exact ((tsum_le_tsum hE_le).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_lt_top)).ne
  have hae : ∀ᵐ ω' ∂seqSampleMeasure, ∀ᶠ k : ℕ in atTop, ω' ∉ E k := by
    rw [ae_iff, show {ω' : SeqSampleOmega | ¬ ∀ᶠ k : ℕ in atTop, ω' ∉ E k} = limsup E atTop by
      ext ω'; simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_not,
        Filter.mem_limsup_iff_frequently_mem]]
    exact MeasureTheory.measure_limsup_atTop_eq_zero hsum
  have hrate : Tendsto (fun k : ℕ ↦
      Real.sqrt (L_g ^ 2 * (avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ^ 2 +
        8 * (K_g : ℝ) * gMax ^ 2 * avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)))
      atTop (𝓝 0) := by
    have hinner : Tendsto (fun k : ℕ ↦
        L_g ^ 2 * (avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ^ 2 +
          8 * (K_g : ℝ) * gMax ^ 2 * avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹))
        atTop (𝓝 0) := by
      simpa using ((tendsto_avellaDN_bcDelta'.pow 2).const_mul (L_g ^ 2)).add
        (tendsto_avellaDN_bcDelta'.const_mul (8 * (K_g : ℝ) * gMax ^ 2))
    simpa only [Real.sqrt_zero] using hinner.sqrt
  filter_upwards [hae] with ω' hω'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate
  filter_upwards [hω', eventually_ge_atTop 1] with k hk_not hk_ge
  simp only [E, hk_ge, ↓reduceIte, Set.mem_preimage, B, Set.mem_ofPred_eq, not_exists,
    not_lt] at hk_not
  rw [seqSampledHeterogeneity_def, sampledHeterogeneity_def]
  exact norm_sub_stepProfile_of_uniform_dev_le (avellaDN_nonneg _ _) hg_ae hg_bdd hg_lip
    (orderedSamplePoints (ω' (k + 1))) hk_not

/-- **Remark 3.6 (sampled heterogeneity, `rem:sampling-option`,
`eq:int-convergence1`–`eq:int-convergence2`)**: for sampled heterogeneity processes
`θ^N(ω) = sampledHeterogeneity g ω` drawn from a bounded blockwise-Lipschitz representative `g` of
`θ`, the suboptimality bounds of Corollary 3.5 reduce to the single rate
`O((log(N / δ) / N)^(1/4))` (with uniform-in-`δ` constants and probabilities `≥ 1 - δ` for `(P1)`
and `≥ 1 - 2 * δ` for `(P2)`), and converge almost surely to `0`. -/
theorem cor_intervention_convergence_sampled_heterogeneity [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B L_θ θMax L_g gMax L : ℝ}
    {K_θ K_g K : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    (W : GraphonSpace) (hLipW : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H) (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f)
    (g : unitInterval → H) (hg_ae : (θ : unitInterval → H) =ᵐ[volume] g)
    (hg_bdd : ∀ x, g x ∈ boundedActionBall gMax)
    (hg_lip : IsBlockwiseLipschitzProfile L_g K_g g) :
    (∀ (N : ℕ) [NeZero N] (ω : SampleOmega N) (θHatN : Fin N → H),
      ∃! aBarN : Fin N → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (sampledHeterogeneity g ω + θHatN)
          (sampledWeightedGraph W ω) aBarN) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        1 - δ ≤ (sampleMeasure N).real
          {ω | ∀ aBarN : Fin N → H,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U
              (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f)
              (sampledWeightedGraph W ω) aBarN →
              0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                    (sampledWeightedGraph W ω) C_B -
                  networkWelfare U (sampledWeightedGraph W ω)
                    (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) aBarN ∧
              optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                    (sampledWeightedGraph W ω) C_B -
                  networkWelfare U (sampledWeightedGraph W ω)
                    (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) aBarN ≤
                C * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure, ∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
      (∀ᶠ N in atTop,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U
          (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
          (seqWeightedGraph W (N + 1) ω') (aBarSeq N)) →
      Tendsto (fun N : ℕ ↦
        optimalNetworkWelfare (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω')
            (seqWeightedGraph W (N + 1) ω') C_B -
          networkWelfare U (seqWeightedGraph W (N + 1) ω')
            (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
            (aBarSeq N))
        atTop (𝓝 0)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | (∀ θHatN : Fin N → H,
              ∃! bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (sampledHeterogeneity g ω + θHatN)
                  (sampledSimpleGraphMatrix W 1 ω) bBarN) ∧
            ∀ bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U
                (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f)
                (sampledSimpleGraphMatrix W 1 ω) bBarN →
                0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                      (sampledSimpleGraphMatrix W 1 ω) C_B -
                    networkWelfare U (sampledSimpleGraphMatrix W 1 ω)
                      (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) bBarN ∧
                optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                      (sampledSimpleGraphMatrix W 1 ω) C_B -
                    networkWelfare U (sampledSimpleGraphMatrix W 1 ω)
                      (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) bBarN ≤
                  C * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
        ∃! bBarN : Fin (N + 1) → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω' + θHatN)
            (seqSimpleGraphMatrix W (N + 1) 1 ω') bBarN) ∧
      ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
            (seqSimpleGraphMatrix W (N + 1) 1 ω') (bBarSeq N)) →
        Tendsto (fun N : ℕ ↦
          optimalNetworkWelfare (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω')
              (seqSimpleGraphMatrix W (N + 1) 1 ω') C_B -
            networkWelfare U (seqSimpleGraphMatrix W (N + 1) 1 ω')
              (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
              (bBarSeq N))
          atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx'' hG hAx
  have hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := contr_of_lt'' hℓ0 hℓα W
  set d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
  set C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
  set C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
  set C_int := 2 * L_U * (C₀ + C₁ + 1)
  set C_grid : ℝ := Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2)
  set C_het : ℝ := 2 * Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2)
  have hC_int_nn : 0 ≤ C_int :=
    cInt_nonneg' (ℓ_θ := ℓ_θ) hℓ0 hM ((isJointlyLipschitzUtilityOn_iff _ _ _).mp hLip).1 hcontr
  have hhet_of_dev : ∀ {N : ℕ} [NeZero N] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
      (hd1 : avellaDN N δ ≤ 1) (ω : SampleOmega N),
      (∀ x : unitInterval, |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ avellaDN N δ) →
      ‖θ - stepProfile (sampledHeterogeneity g ω)‖ ≤
        C_het * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
    intro N _ δ hδ0 hδ1 hd1 ω hv
    have hd0 : 0 ≤ avellaDN N δ := avellaDN_nonneg N δ
    have hsq : (avellaDN N δ) ^ 2 ≤ avellaDN N δ := by nlinarith
    have h1 := norm_sub_stepProfile_of_uniform_dev_le hd0 hg_ae hg_bdd hg_lip
      (orderedSamplePoints ω) hv
    rw [← sampledHeterogeneity_def] at h1
    have h2 : L_g ^ 2 * (avellaDN N δ) ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2 * avellaDN N δ ≤
        (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * avellaDN N δ := by nlinarith [sq_nonneg L_g]
    calc ‖θ - stepProfile (sampledHeterogeneity g ω)‖
        ≤ Real.sqrt ((L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * avellaDN N δ) :=
          h1.trans (Real.sqrt_le_sqrt h2)
      _ = Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * Real.sqrt (avellaDN N δ) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) *
            (2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sqrt_avellaDN_le_two_rpow_quarter hδ0 hδ1) (Real.sqrt_nonneg _)
      _ = C_het * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by dsimp only [C_het]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N _ ω θHatN
    exact (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
      (sampledHeterogeneity g ω + θHatN)).2 hℓα
      (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + C_het + C_grid) + 1
    refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
    have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
    refine ⟨max M₀ 1, le_max_right _ _, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    let Bo : Set (SampleOmega N) := {ω | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|}
    have hcompl_ge : 1 - δ ≤ (sampleMeasure N).real Boᶜ := by
      linarith [probReal_sampleOrderStatBad_le (N := N) hδ0 hδ1,
        one_sub_le_measureReal_compl' (sampleMeasure N) Bo]
    refine hcompl_ge.trans (measureReal_mono fun ω hω aBarN haBarN ↦ ?_)
    have hv : ∀ x : unitInterval,
        |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ avellaDN N δ := fun x ↦
      not_lt.mp fun hx ↦ hω ⟨x, hx⟩
    have hsub := intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr
      θBar hopt f (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω) (sampledHeterogeneity g ω) aBarN haBarN
    refine ⟨hsub.1, ?_⟩
    have hop : ‖kernelIntegralCLM (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ := by
      simpa only [graphonOp_def] using opNorm_weighted_le_avellaRho_of_dev_le W hLipW hKd ω hv
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hhet := hhet_of_dev hδ0 hδ1 hd1 ω hv
    have hgrid := norm_sampled_sub_le_rpow_neg_half' (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter' (N := N) hδ0 hδ1
    set r : ℝ := (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (div_nonneg
      (zero_lt_one.trans (one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1)).le (Nat.cast_nonneg N)) _
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ +
        ‖θ - stepProfile (sampledHeterogeneity g ω)‖ +
        ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + C_het + C_grid) * r := by
      have hb : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * r := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqWeightedGraph W hLipW,
        ae_tendsto_norm_sub_stepProfile_seqSampledHeterogeneity hg_ae hg_bdd hg_lip]
      with ω' hω' hθ_conv aBarSeq hseq
    have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
        (stepGraphon (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω')).toSymmKernel)‖ +
        ‖θ - stepProfile (seqSampledHeterogeneity g (k + 1) ω')‖ +
        ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
      have hgrid_tend := norm_sampled_sub_tendsto_zero' hf_ae hf_bdd hf_lip
      simpa only [add_zero, mul_zero] using ((hω'.add hθ_conv).add hgrid_tend).const_mul C_int
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [hseq] with k hk
      exact (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
        (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
        (seqWeightedGraph_mem_Icc W (k + 1) ω') (seqSampledHeterogeneity g (k + 1) ω')
        (aBarSeq k) hk).1
    · filter_upwards [hseq] with k hk
      simpa only [graphonOp_def] using
        (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
          (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω') (seqSampledHeterogeneity g (k + 1) ω')
          (aBarSeq k) hk).2
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8 + C_het + C_grid) + 1
    refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
    have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    have htContr : Tendsto (fun N : ℕ ↦
        ℓ_U * (1 + Real.sqrt (4 * (1 : ℝ)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))))
        atTop (𝓝 ℓ_U) := by
      simpa only [add_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_simple_bernstein_rate densityDecayCondition_const_one hδ0)).const_mul ℓ_U
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      (((tendsto_log_two_div_density densityDecayCondition_const_one hδ0).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le).and <|
      (((tendsto_log_div_nat' hδ0).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      (htContr.eventually (gt_mem_nhds hℓα))
    refine ⟨max M₀ 2, by omega, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd, hsmall, hlog1, hcontr_N⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    let Bo : Set (SampleOmega N) := {ω | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|}
    let Bs := {ω : SampleOmega N |
      Real.sqrt (4 * (1 : ℝ)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖(1 : ℝ)⁻¹ • sampledSimpleGraphMatrix W 1 ω - sampledWeightedGraph W ω‖}
    have hcompl_ge : 1 - 2 * δ ≤ (sampleMeasure N).real (Bo ∪ Bs)ᶜ := by
      have hbad := (measureReal_union_le (μ := sampleMeasure N) Bo Bs).trans (add_le_add
        (probReal_sampleOrderStatBad_le (N := N) hδ0 hδ1)
        (probReal_simpleGraph_sub_weighted_bad_le W zero_lt_one le_rfl hδ0 hδ1
          (le_trans (le_max_right _ _) hN) hsmall))
      linarith [one_sub_le_measureReal_compl' (sampleMeasure N) (Bo ∪ Bs)]
    refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
    have hv : ∀ x : unitInterval,
        |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ avellaDN N δ := fun x ↦
      not_lt.mp fun hx ↦ hω (Or.inl ⟨x, hx⟩)
    have h1 := opNorm_weighted_le_avellaRho_of_dev_le W hLipW hKd ω hv
    have h2 : (N : ℝ)⁻¹ * ‖(1 : ℝ)⁻¹ • sampledSimpleGraphMatrix W 1 ω - sampledWeightedGraph W ω‖ ≤
        Real.sqrt (4 * (1 : ℝ)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) :=
      not_lt.mp fun h ↦ hω (Or.inr h)
    have hlam_lt : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_sampledSimpleGraphMatrix W 1 ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
        α_U * (N : ℝ) := by
      simpa only [inv_one, one_smul] using
        simpleGraph_eigenvalue_lt_of_bernstein' W zero_lt_one hℓ0 ω h2 hcontr_N
    refine ⟨fun θHatN ↦ (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (sampledHeterogeneity g ω + θHatN)).1 (sampledSimpleGraphMatrix W 1 ω)
        (isSymm_sampledSimpleGraphMatrix W 1 ω) (sampledSimpleGraphMatrix_mem_Icc W 1 ω) hlam_lt,
      fun bBarN hbBarN ↦ ?_⟩
    have hsub := intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr
      θBar hopt f (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
      (sampledSimpleGraphMatrix_mem_Icc W 1 ω) (sampledHeterogeneity g ω) bBarN hbBarN
    refine ⟨hsub.1, ?_⟩
    have hstep_eq : (stepGraphon (sampledSimpleGraphMatrix W 1 ω)
        (isSymm_sampledSimpleGraphMatrix W 1 ω)
        (sampledSimpleGraphMatrix_mem_Icc W 1 ω)).toSymmKernel =
        (1 : ℝ)⁻¹ • stepKernel (sampledSimpleGraphMatrix W 1 ω)
          (isSymm_sampledSimpleGraphMatrix W 1 ω) := by
      rw [inv_one, one_smul, stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, stepKernel_def]
    have hop_le : ‖kernelIntegralCLM (W.toSymmKernel -
        (stepGraphon (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
          (sampledSimpleGraphMatrix_mem_Icc W 1 ω)).toSymmKernel)‖ ≤ avellaRhoPrime L K N 1 δ := by
      rw [hstep_eq, ← graphonOp_def, avellaRhoPrime_def]
      exact (opNorm_W_sub_simple_le W 1 ω).trans (by linarith)
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hsqrt := sqrt_simpleGraph_rate_le_rpow_half (N := N) zero_lt_one hδ0 hδ1
    rw [one_mul] at hsqrt
    have hhalf_le := rpow_half_le_rpow_quarter_of_le_one'
      (div_nonneg (zero_lt_one.trans (one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1)).le
        (Nat.cast_nonneg N)) hlog1
    have hhet := hhet_of_dev hδ0 hδ1 hd1 ω hv
    have hgrid := norm_sampled_sub_le_rpow_neg_half' (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter' (N := N) hδ0 hδ1
    set r : ℝ := (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (div_nonneg
      (zero_lt_one.trans (one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1)).le (Nat.cast_nonneg N)) _
    have hs := hsqrt.trans (mul_le_mul_of_nonneg_left hhalf_le (Real.sqrt_nonneg _))
    have hrhoP : avellaRhoPrime L K N 1 δ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8) * r := by rw [avellaRhoPrime_def]; linarith
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          (stepGraphon (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
            (sampledSimpleGraphMatrix_mem_Icc W 1 ω)).toSymmKernel)‖ +
        ‖θ - stepProfile (sampledHeterogeneity g ω)‖ +
        ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8 + C_het + C_grid) * r := by
      have hb : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * r := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqSimpleGraph W hLipW hℓ0 hℓα
        densityDecayCondition_const_one,
        ae_tendsto_norm_sub_stepProfile_seqSampledHeterogeneity hg_ae hg_bdd hg_lip]
      with ω' ⟨hlam_ev, hop_tend⟩ hθ_conv
    refine ⟨?_, fun bBarSeq hseq ↦ ?_⟩
    · filter_upwards [hlam_ev] with k hk θHatN
      have hk' : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
          α_U * ((k + 1 : ℕ) : ℝ) := by simpa only [inv_one, one_smul] using hk
      exact (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (seqSampledHeterogeneity g (k + 1) ω' + θHatN)).1 (seqSimpleGraphMatrix W (k + 1) 1 ω')
        (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
        (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') hk'
    · have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
          (1 : ℝ)⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) 1 ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω'))‖ +
          ‖θ - stepProfile (seqSampledHeterogeneity g (k + 1) ω')‖ +
          ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
        have hgrid_tend := norm_sampled_sub_tendsto_zero' hf_ae hf_bdd hf_lip
        simpa only [add_zero,
          mul_zero] using ((hop_tend.add hθ_conv).add hgrid_tend).const_mul C_int
      refine squeeze_zero' ?_ ?_ hrhs
      · filter_upwards [hseq] with k hk
        exact (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
          (seqSimpleGraphMatrix W (k + 1) 1 ω') (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
          (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') (seqSampledHeterogeneity g (k + 1) ω')
          (bBarSeq k) hk).1
      · filter_upwards [hseq] with k hk
        have hstep_eq : (stepGraphon (seqSimpleGraphMatrix W (k + 1) 1 ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
            (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω')).toSymmKernel =
            (1 : ℝ)⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) 1 ω')
              (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω') := by
          rw [inv_one, one_smul, stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, stepKernel_def]
        simpa only [graphonOp_def, hstep_eq] using
          (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
            (seqSimpleGraphMatrix W (k + 1) 1 ω') (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
            (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') (seqSampledHeterogeneity g (k + 1) ω')
            (bBarSeq k) hk).2

/-- **Remark 3.6 (second half, sparse `(P2)`, `eq:int-convergence3`)**: for sparse rescaled simple
graphs `(κ N)⁻¹ • G_s^N(W)` and sampled heterogeneity processes `θ^N(ω) = sampledHeterogeneity g ω`
drawn from a bounded blockwise-Lipschitz representative `g` of `θ`, the suboptimality bound reduces
to its first two terms `O((log(N / δ) / N)^(1/4) ∨ (log(N / δ) / (κ_N N))^(1/2))` (with
uniform-in-`δ` constant and probability `≥ 1 - 2 * δ`) and converges almost surely to `0`. -/
theorem cor_intervention_convergence_sampled_sparse_heterogeneity [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B L_θ θMax L_g gMax L : ℝ}
    {K_θ K_g K : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M)
    (hLip : IsJointlyLipschitzUtilityOnBalls M (2 * M) U L_U)
    (W : GraphonSpace) (hLipW : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H) (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f)
    (g : unitInterval → H) (hg_ae : (θ : unitInterval → H) =ᵐ[volume] g)
    (hg_bdd : ∀ x, g x ∈ boundedActionBall gMax)
    (hg_lip : IsBlockwiseLipschitzProfile L_g K_g g)
    (κ : ℕ → ℝ) (hκ : DensityDecayCondition κ) :
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | (∀ θHatN : Fin N → H,
              ∃! bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (sampledHeterogeneity g ω + θHatN)
                  ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN) ∧
            ∀ bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U
                (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f)
                ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN →
                0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                      ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) C_B -
                    networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                      (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) bBarN ∧
                optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                      ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) C_B -
                    networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                      (sampledHeterogeneity g ω + approxNetworkIntervention N θBar f) bBarN ≤
                  C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                    ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ))}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
        ∃! bBarN : Fin (N + 1) → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω' + θHatN)
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') bBarN) ∧
      ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') (bBarSeq N)) →
        Tendsto (fun N : ℕ ↦
          optimalNetworkWelfare (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω')
              ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') C_B -
            networkWelfare U ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω')
              (seqSampledHeterogeneity g (N + 1) ω' + approxNetworkIntervention (N + 1) θBar f)
              (bBarSeq N))
          atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx'' hG hAx
  have hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := contr_of_lt'' hℓ0 hℓα W
  have hκ' := (densityDecayCondition_iff κ).mp hκ
  set d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
  set C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
  set C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
  set C_int := 2 * L_U * (C₀ + C₁ + 1)
  set C_grid : ℝ := Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2)
  set C_het : ℝ := 2 * Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2)
  have hC_int_nn : 0 ≤ C_int :=
    cInt_nonneg' (ℓ_θ := ℓ_θ) hℓ0 hM
      ((isJointlyLipschitzUtilityOnBalls_iff M (2 * M) U L_U).mp hLip).1 hcontr
  refine ⟨?_, ?_⟩
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 12 + C_het + C_grid) + 1
    refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
    have hδh0 : 0 < δ / 2 := half_pos hδ0
    have hδh1 : δ / 2 < Real.exp (-1) := by linarith
    have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    have htContr : Tendsto (fun N : ℕ ↦
        ℓ_U * (1 + Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ))))
        atTop (𝓝 ℓ_U) := by
      simpa only [add_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_simple_bernstein_rate hκ hδh0)).const_mul ℓ_U
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      (((tendsto_log_two_div_density hκ hδh0).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le).and <|
      (((tendsto_log_two_div_density hκ hδ0).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le).and <|
      (htContr.eventually (gt_mem_nhds hℓα))
    refine ⟨max M₀ 2, by omega, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd, hsmall_half, hsmall_row, hcontr_N⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    have hκN := hκ'.1 N
    let Bo : Set (SampleOmega N) := {ω | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)|}
    let Bs := {ω : SampleOmega N |
      Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖(κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω - sampledWeightedGraph W ω‖}
    let Br := {ω : SampleOmega N | ∃ i : Fin N,
      2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) i j|}
    have hcompl_ge : 1 - 2 * δ ≤ (sampleMeasure N).real (Bo ∪ (Bs ∪ Br))ᶜ := by
      have h1 := measureReal_union_le (μ := sampleMeasure N) Bo (Bs ∪ Br)
      have h2 := measureReal_union_le (μ := sampleMeasure N) Bs Br
      have ho : (sampleMeasure N).real Bo ≤ δ := probReal_sampleOrderStatBad_le (N := N) hδ0 hδ1
      have hs : (sampleMeasure N).real Bs ≤ δ / 2 := probReal_simpleGraph_sub_weighted_bad_le W
        hκN.1 hκN.2 hδh0 hδh1 (le_trans (le_max_right _ _) hN) hsmall_half
      have hr : (sampleMeasure N).real Br ≤ δ / 2 :=
        probReal_simpleGraph_rowSum_bad_le W hκN.1 hκN.2 hδ0 hsmall_row
      linarith [one_sub_le_measureReal_compl' (sampleMeasure N) (Bo ∪ (Bs ∪ Br))]
    refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
    have hv : ∀ x : unitInterval,
        |(x : ℝ) - (orderedSamplePoints ω (cellFin N x) : ℝ)| ≤ avellaDN N δ := fun x ↦
      not_lt.mp fun hx ↦ hω (Or.inl ⟨x, hx⟩)
    have h1 := opNorm_weighted_le_avellaRho_of_dev_le W hLipW hKd ω hv
    have h2 : (N : ℝ)⁻¹ * ‖(κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω -
        sampledWeightedGraph W ω‖ ≤
        Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ)) :=
      not_lt.mp fun h ↦ hω (Or.inr (Or.inl h))
    have hrow : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N,
        |((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) i j| ≤ 2 := fun i ↦
      not_lt.mp fun h ↦ hω (Or.inr (Or.inr ⟨i, h⟩))
    have hGsym := (isSymm_sampledSimpleGraphMatrix W (κ N) ω).smul (κ N)⁻¹
    have hGnn : ∀ i j, 0 ≤ ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) i j := fun i j ↦
      mul_nonneg (inv_nonneg.mpr hκN.1.le) (sampledSimpleGraphMatrix_mem_Icc W (κ N) ω i j).1
    have hlam_lt := simpleGraph_eigenvalue_lt_of_bernstein' W hκN.1 hℓ0 ω h2 hcontr_N
    refine ⟨fun θHatN ↦ cor_ne_network_of_nonneg hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (sampledHeterogeneity g ω + θHatN) _ hGsym hGnn hlam_lt, fun bBarN hbBarN ↦ ?_⟩
    have hsub := intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
      W θ hcontr θBar hopt f ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym hrow
      (sampledHeterogeneity g ω) bBarN hbBarN
    refine ⟨hsub.1, ?_⟩
    have hstep_eq : stepKernel ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym =
        (κ N)⁻¹ • stepKernel (sampledSimpleGraphMatrix W (κ N) ω)
          (isSymm_sampledSimpleGraphMatrix W (κ N) ω) := by
      rw [stepKernel_def, stepKernel_def, symmKernelOfSymmMatrix_smul]
    have hop_le : ‖kernelIntegralCLM (W.toSymmKernel -
        stepKernel ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym)‖ ≤
        avellaRho L K N δ +
          Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ)) := by
      rw [hstep_eq, ← graphonOp_def]; exact (opNorm_W_sub_simple_le W (κ N) ω).trans (by linarith)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one'' hδ0 hδ1
    have hlog4 : Real.log (2 * (N : ℝ) / (δ / 2)) ≤ 3 * Real.log ((N : ℝ) / δ) := by
      have hlog2_le : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
      rw [show 2 * (N : ℝ) / (δ / 2) = 4 * ((N : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (div_pos hNpos hδ0).ne',
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have hsqrt12 : Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ)) ≤
        Real.sqrt 12 * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
      refine Real.sqrt_le_sqrt ?_
      rw [show 4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ) =
          4 * Real.log (2 * (N : ℝ) / (δ / 2)) / (κ N * (N : ℝ)) by
          field_simp [hκN.1.ne', hNpos.ne'],
        mul_div_assoc', div_le_div_iff₀ (mul_pos hκN.1 hNpos) (mul_pos hκN.1 hNpos)]
      nlinarith [mul_pos hκN.1 hNpos]
    have hhet : ‖θ - stepProfile (sampledHeterogeneity g ω)‖ ≤
        C_het * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
      have hd0 : 0 ≤ avellaDN N δ := avellaDN_nonneg N δ
      have hsq : (avellaDN N δ) ^ 2 ≤ avellaDN N δ := by nlinarith
      have h1' := norm_sub_stepProfile_of_uniform_dev_le hd0 hg_ae hg_bdd hg_lip
        (orderedSamplePoints ω) hv
      rw [← sampledHeterogeneity_def] at h1'
      have h2' : L_g ^ 2 * (avellaDN N δ) ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2 * avellaDN N δ ≤
          (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * avellaDN N δ := by nlinarith [sq_nonneg L_g]
      calc ‖θ - stepProfile (sampledHeterogeneity g ω)‖
          ≤ Real.sqrt ((L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * avellaDN N δ) :=
            h1'.trans (Real.sqrt_le_sqrt h2')
        _ = Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) * Real.sqrt (avellaDN N δ) :=
            Real.sqrt_mul (by positivity) _
        _ ≤ Real.sqrt (L_g ^ 2 + 8 * (K_g : ℝ) * gMax ^ 2) *
              (2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sqrt_avellaDN_le_two_rpow_quarter hδ0 hδ1)
              (Real.sqrt_nonneg _)
        _ = C_het * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by dsimp only [C_het]; ring
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hgrid := norm_sampled_sub_le_rpow_neg_half' (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter' (N := N) hδ0 hδ1
    set m : ℝ := max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
      ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ))
    have hm0 : 0 ≤ m := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    have hle1 : (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ m := le_max_left _ _
    have hle2 : (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) ≤ m := le_max_right _ _
    have hle4 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ m := hdom.trans hle1
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          stepKernel ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym)‖ +
        ‖θ - stepProfile (sampledHeterogeneity g ω)‖ +
        ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 12 + C_het + C_grid) * m := by
      have ha : 4 * Real.sqrt (L ^ 2 + (K : ℝ)) *
          (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤
          4 * Real.sqrt (L ^ 2 + (K : ℝ)) * m := by gcongr
      have hb : Real.sqrt 12 * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 12 * m := by gcongr
      have hc : C_het * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ C_het * m := by gcongr
      have hd : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * m := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqSimpleGraph W hLipW hℓ0 hℓα hκ,
        ae_eventually_rowSum_le_two W hκ,
        ae_tendsto_norm_sub_stepProfile_seqSampledHeterogeneity hg_ae hg_bdd hg_lip]
      with ω' ⟨hlam_ev, hop_tend⟩ hrow_ev hθ_conv
    refine ⟨?_, fun bBarSeq hseq ↦ ?_⟩
    · filter_upwards [hlam_ev] with k hk θHatN
      have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
      have hGnn : ∀ i j, 0 ≤ ((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') i j :=
        fun i j ↦ mul_nonneg (inv_nonneg.mpr (hκ'.1 (k + 1)).1.le)
          (seqSimpleGraphMatrix_mem_Icc W (k + 1) (κ (k + 1)) ω' i j).1
      exact cor_ne_network_of_nonneg hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (seqSampledHeterogeneity g (k + 1) ω' + θHatN) _ hGsym hGnn hk
    · have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
          (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω'))‖ +
          ‖θ - stepProfile (seqSampledHeterogeneity g (k + 1) ω')‖ +
          ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
        have hgrid_tend := norm_sampled_sub_tendsto_zero' hf_ae hf_bdd hf_lip
        simpa only [add_zero,
          mul_zero] using ((hop_tend.add hθ_conv).add hgrid_tend).const_mul C_int
      refine squeeze_zero' ?_ ?_ hrhs
      · filter_upwards [hseq, hrow_ev] with k hk hrowk
        have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
        exact (intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
          W θ hcontr θBar hopt f _ hGsym hrowk (seqSampledHeterogeneity g (k + 1) ω')
          (bBarSeq k) hk).1
      · filter_upwards [hseq, hrow_ev] with k hk hrowk
        have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
        have hstep_eq : stepKernel ((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            hGsym = (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
              (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') := by
          rw [stepKernel_def, stepKernel_def, symmKernelOfSymmMatrix_smul]
        simpa only [graphonOp_def, hstep_eq] using
          (intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
            W θ hcontr θBar hopt f _ hGsym hrowk (seqSampledHeterogeneity g (k + 1) ω')
            (bBarSeq k) hk).2

end SampledHeterogeneity

/-! ### 3. Concrete non-vacuity witnesses -/

private lemma densityDecayCondition_rpow_neg_half :
    DensityDecayCondition (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have hκ_eq : (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) =
      fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ := by
    ext N
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; push_cast; rfl
  rw [hκ_eq]
  have hsqrt_tend : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hκ_tend : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_tend
  refine ⟨(densityDecayCondition_iff _).mpr ⟨fun N ↦ ?_, ?_⟩, hκ_tend⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num
    exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩
  · have hhalf : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hhalf.const_mul (Real.sqrt 2))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact div_nonneg (Real.log_nonneg hN1) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hsqrt_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      rw [← Real.sqrt_eq_rpow, div_mul_eq_div_div, div_inv_eq_mul, mul_div_assoc]
      have hrew : Real.log (N : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ) / (N : ℝ)) =
          (Real.sqrt ((N + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) *
            (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
        field_simp [(Real.sqrt_pos.mpr hNpos).ne', hNpos.ne']
        rw [Real.sq_sqrt hNpos.le]
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg hN1) (Real.sqrt_nonneg _))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]; exact hsqrt_le

/-- Non-vacuity witness for Corollary 3.5 (`cor_intervention_convergence_sampled`) on the
nontrivial progressive action space `ActionSpace boolConstFiltration boolUniformMeasure 1`,
instantiating all standing and local hypotheses with nontrivial coupling (`ℓ_U = 1 / 4 > 0`,
`ℓ_θ = 1 / 4 > 0`) and deriving the sampled intervention convergence conclusions. -/
theorem witness_cor_intervention_convergence_sampled :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let u₀ : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
    let S₀ : Set H := boundedActionBall 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, z⟫_ℝ +
        (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ) + 2 * ⟪u₀, θ'⟫_ℝ
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let θBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval) u₀
    let θN : (N : ℕ) → Fin N → H := fun _ _ ↦ 0
    Nontrivial H ∧
      AssumptionU U 1 (1 / 4) (1 / 4) ∧
      AssumptionGraphon (fun _ ↦ S₀) U ∧
      AssumptionAx (fun _ ↦ S₀) 1 ∧
      IsJointlyLipschitzUtilityOn 1 U 5 ∧
      AssumptionLipschitzGraphon 0 0 W ∧
      (1 / 4 : ℝ) < 1 ∧
      θBar ≠ 0 ∧
      IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θBar ∧
      (∀ (N : ℕ) [NeZero N] (ω : SampleOmega N) (θHatN : Fin N → H),
        ∃! aBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN)
            (sampledWeightedGraph W ω) aBarN) ∧
      (∀ᵐ ω' ∂seqSampleMeasure, ∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (θN (N + 1) + approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀))
            (seqWeightedGraph W (N + 1) ω') (aBarSeq N)) →
        Tendsto (fun N : ℕ ↦
          optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1)) (seqWeightedGraph W (N + 1) ω') 1 -
            networkWelfare U (seqWeightedGraph W (N + 1) ω')
              (θN (N + 1) + approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀)) (aBarSeq N))
          atTop (𝓝 0)) ∧
      (∀ᵐ ω' ∂seqSampleMeasure,
        (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
          ∃! bBarN : Fin (N + 1) → H,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1) + θHatN)
              (seqSimpleGraphMatrix W (N + 1) 1 ω') bBarN) ∧
        ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
          (∀ᶠ N in atTop,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U
              (θN (N + 1) + approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀))
              (seqSimpleGraphMatrix W (N + 1) 1 ω') (bBarSeq N)) →
          Tendsto (fun N : ℕ ↦
            optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1))
                (seqSimpleGraphMatrix W (N + 1) 1 ω') 1 -
              networkWelfare U (seqSimpleGraphMatrix W (N + 1) 1 ω')
                (θN (N + 1) + approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀)) (bBarSeq N))
            atTop (𝓝 0)) := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let θN : (N : ℕ) → Fin N → H := fun _ _ ↦ 0
  obtain ⟨hnt, hU, hG, hAx, _, hLip, _, hθBar_ne, hopt, hf_ae, hf_bdd, hf_lip⟩ :=
    witness_thm_intervention_convergence
  have hLipW : AssumptionLipschitzGraphon 0 0 W :=
    IsBlockwiseLipschitzKernel.of_lipschitz fun _ _ _ _ ↦ by simp [W]
  have hθ_eq : ∀ N : ℕ, stepProfile (θN (N + 1)) = 0 := fun N ↦ by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_stepProfile (θN (N + 1)),
      Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hθ_conv : Tendsto (fun N : ℕ ↦ ‖(0 : Lp H 2 (volume : Measure unitInterval)) -
      stepProfile (θN (N + 1))‖) atTop (𝓝 0) := by
    simp_rw [hθ_eq, sub_self, norm_zero]; exact tendsto_const_nhds
  have hcor := cor_intervention_convergence_sampled hU hG hAx hLip
    W hLipW (by norm_num) 0 _ hopt _ hf_ae hf_bdd hf_lip θN hθ_conv
  exact ⟨hnt, hU, hG, hAx, hLip, hLipW, by norm_num, hθBar_ne, hopt,
    hcor.1, hcor.2.2.1, hcor.2.2.2.2⟩

/-- Non-vacuity witness for Remark 3.6 (`cor_intervention_convergence_sampled_sparse` and
`cor_intervention_convergence_sampled_sparse_heterogeneity`) on the nontrivial progressive action
space `ActionSpace boolConstFiltration boolUniformMeasure 1`, with genuinely decaying density
`κ N = (N + 1)^(-1/2) → 0` and asymmetric ball Lipschitzness
`IsJointlyLipschitzUtilityOnBalls 1 2 U 5`. -/
theorem witness_cor_intervention_convergence_sampled_sparse :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let u₀ : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
    let S₀ : Set H := boundedActionBall 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, z⟫_ℝ +
        (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ) + 2 * ⟪u₀, θ'⟫_ℝ
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let θBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval) u₀
    let κ : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    let g : unitInterval → H := fun _ ↦ 0
    Nontrivial H ∧
      AssumptionU U 1 (1 / 4) (1 / 4) ∧
      AssumptionGraphon (fun _ ↦ S₀) U ∧
      AssumptionAx (fun _ ↦ S₀) 1 ∧
      IsJointlyLipschitzUtilityOnBalls 1 2 U 5 ∧
      AssumptionLipschitzGraphon 0 0 W ∧
      (1 / 4 : ℝ) < 1 ∧
      θBar ≠ 0 ∧
      IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θBar ∧
      DensityDecayCondition κ ∧
      Tendsto κ atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
        ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
          1 - 2 * δ ≤ (sampleMeasure N).real
            {ω | (∀ θHatN : Fin N → H,
                ∃! bBarN : Fin N → H,
                  IsNetworkNashEquilibrium (fun _ ↦ S₀) U (sampledHeterogeneity g ω + θHatN)
                    ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN) ∧
              ∀ bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U
                  (sampledHeterogeneity g ω + approxNetworkIntervention N θBar (fun _ ↦ u₀))
                  ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN →
                  0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                        ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) 1 -
                      networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                        (sampledHeterogeneity g ω + approxNetworkIntervention N θBar (fun _ ↦ u₀))
                        bBarN ∧
                  optimalNetworkWelfare (fun _ ↦ S₀) U (sampledHeterogeneity g ω)
                        ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) 1 -
                      networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                        (sampledHeterogeneity g ω + approxNetworkIntervention N θBar (fun _ ↦ u₀))
                        bBarN ≤
                    C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                      ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ))}) ∧
      (∀ᵐ ω' ∂seqSampleMeasure,
        (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
          ∃! bBarN : Fin (N + 1) → H,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω' + θHatN)
              ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') bBarN) ∧
        ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
          (∀ᶠ N in atTop,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U
              (seqSampledHeterogeneity g (N + 1) ω' +
                approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀))
              ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') (bBarSeq N)) →
          Tendsto (fun N : ℕ ↦
            optimalNetworkWelfare (fun _ ↦ S₀) U (seqSampledHeterogeneity g (N + 1) ω')
                ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') 1 -
              networkWelfare U ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω')
                (seqSampledHeterogeneity g (N + 1) ω' +
                  approxNetworkIntervention (N + 1) θBar (fun _ ↦ u₀)) (bBarSeq N))
            atTop (𝓝 0)) := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let u₀ : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
  let U : H → H → H → ℝ := fun a z θ' ↦
    -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, z⟫_ℝ +
      (1 / 4 : ℝ) * ⟪a, u₀⟫_ℝ * max (-1 : ℝ) (min 1 ⟪u₀, θ'⟫_ℝ) + 2 * ⟪u₀, θ'⟫_ℝ
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let κ : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  let g : unitInterval → H := fun _ ↦ 0
  obtain ⟨hnt, hU, hG, hAx, hLipBalls, _, _, hθBar_ne, hopt, hf_ae, hf_bdd, hf_lip⟩ :=
    witness_thm_intervention_convergence
  have hLipW : AssumptionLipschitzGraphon 0 0 W :=
    IsBlockwiseLipschitzKernel.of_lipschitz fun _ _ _ _ ↦ by simp [W]
  obtain ⟨hκ_dec, hκ_tend⟩ := densityDecayCondition_rpow_neg_half
  have hLipBalls' : IsJointlyLipschitzUtilityOnBalls 1 (2 * 1) U 5 := by
    simpa only [mul_one] using hLipBalls
  have hg_ae : ((0 : Lp H 2 (volume : Measure unitInterval)) : unitInterval → H) =ᵐ[volume] g :=
    Lp.coeFn_zero H 2 (volume : Measure unitInterval)
  have hg_bdd : ∀ x : unitInterval, g x ∈ boundedActionBall 0 := fun _ ↦
    zero_mem_boundedActionBall le_rfl
  have hg_lip : IsBlockwiseLipschitzProfile 0 0 g :=
    IsBlockwiseLipschitzProfile.of_lipschitz fun _ _ ↦ by simp [g]
  have hsparse := cor_intervention_convergence_sampled_sparse_heterogeneity hU hG hAx hLipBalls'
    W hLipW (by norm_num) 0 _ hopt _ hf_ae hf_bdd hf_lip g hg_ae hg_bdd hg_lip κ hκ_dec
  exact ⟨hnt, hU, hG, hAx, hLipBalls, hLipW, by norm_num, hθBar_ne, hopt, hκ_dec, hκ_tend,
    hsparse.1, hsparse.2⟩

end Papers.arxiv_2507_00561

end
