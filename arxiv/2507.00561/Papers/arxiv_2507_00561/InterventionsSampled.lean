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

public import Papers.arxiv_2507_00561.SampledConvergence
public import Papers.arxiv_2507_00561.InterventionsConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Independence.Integration

/-!
# Sampled Network Interventions: Corollary 3.5 and Sparse Remark 3.6

This module formalizes the general-kernel suboptimality estimate, Corollary 3.5
(`cor:intervention-convergence-sampled`, `eq:int-convergence1`, `eq:int-convergence2`), and the
sparse-graph extension of Remark 3.6 (`eq:int-convergence3`) from Neuman and Tuschmann,
*Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), completely under standard Lean
axioms without `sorry`:

1. **General-kernel suboptimality bound**: `intervention_suboptimality_le_of_opNorm_kernel` extends
   `intervention_suboptimality_le_of_opNorm` to arbitrary symmetric matrices `G` with bounded
   row-absolute-sum average `≤ B` (`B ≥ 1`), under asymmetric ball Lipschitzness
   `IsJointlyLipschitzUtilityOnBalls M (B * M) U L_U`, needed for sparse rescaled simple graphs
   `κ_N⁻¹ • G_s^N(W)` in Remark 3.6.
2. **Corollary 3.5 (`cor:intervention-convergence-sampled`)**:
   `cor_intervention_convergence_sampled` establishes unique Nash equilibria, high-probability
   `O((log(N / δ) / N)^(1/4) ∨ ‖θ - θ_step^N‖)` suboptimality rates with uniform-in-`δ` constants,
   and almost-sure convergence to `0` for weighted `(P1)` and simple `(P2)` (`κ_N ≡ 1`) sampled
   graphs (building on Theorem 2.20, `thm:convergence-sampled`, and Theorem 3.4,
   `thm:intervention-convergence`).
3. **Remark 3.6 (`eq:int-convergence3`, sparse graphs)**:
   `probReal_simpleGraph_rowSum_bad_le`, `ae_eventually_rowSum_le_two`, and
   `cor_intervention_convergence_sampled_sparse` establish high-probability unique Nash equilibria,
   `O((log(N / δ) / N)^(1/4) ∨ (log(N / δ) / (κ_N N))^(1/2) ∨ ‖θ - θ_step^N‖)` suboptimality rates
   with uniform-in-`δ` constants and almost-sure convergence to `0` under `DensityDecayCondition κ`.

The sampled-heterogeneity extension of Remark 3.6 (Remark 2.21, `rem:sampling-option`) and concrete
non-vacuity witnesses are formalized in `Papers.arxiv_2507_00561.InterventionsSampledRemark`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator Topology unitInterval

/-! ### 1. Asymptotic, outer-measure, and eigenvalue helpers -/

section Helpers

private lemma one_sub_le_measureReal_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : Set α) :
    1 - μ.real E ≤ μ.real Eᶜ := by
  have h : (1 : ℝ) ≤ μ.real Eᶜ + μ.real E := by
    rw [← probReal_univ (μ := μ), ← Set.compl_union_self E]; exact measureReal_union_le Eᶜ E
  linarith

private lemma one_lt_log_div_of_lt_exp_neg_one' {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) : 1 < Real.log ((N : ℝ) / δ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hδ0).mpr ?_)
  have h1 := mul_lt_mul_of_pos_left hδ1 (Real.exp_pos 1)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith

private lemma inv_sqrt_le_log_div_rpow_quarter {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one' hδ0 hδ1
  calc (N : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = ((N : ℝ)⁻¹) ^ (1 / 4 : ℝ) := by rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le]
    _ ≤ (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hNpos.le)
          (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog1.le hNpos.le) (by norm_num)

private lemma rpow_half_le_rpow_quarter_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
  by_cases h0 : u = 0
  · subst h0; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hu0 (Ne.symm h0)) hu1 (by norm_num)

private lemma contr_of_lt' {α_U ℓ_U : ℝ} (hℓ0 : 0 ≤ ℓ_U) (hℓα : ℓ_U < α_U) (W : GraphonSpace) :
    ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := by
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
  exact (mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_graphon_le_one W) hℓ0).trans_lt
    (by linarith)

private lemma nonneg_of_assumptionAx' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S₀ : Set H} {U : H → H → H → ℝ} {M : ℝ}
    (hG : AssumptionGraphon (fun _ ↦ S₀) U) (hAx : AssumptionAx (fun _ ↦ S₀) M) : 0 ≤ M := by
  obtain ⟨v, hv⟩ := (((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0).1
  exact (norm_nonneg v).trans
    (mem_boundedActionBall_iff.mp (((assumptionAx_iff (fun _ ↦ S₀) M).mp hAx) 0 hv))

private lemma cInt_nonneg {α_U ℓ_U ℓ_θ M L_U : ℝ} {W : GraphonSpace}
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

private lemma tendsto_log_div_nat {δ : ℝ} (hδ0 : 0 < δ) :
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

private lemma norm_sampled_sub_le_rpow_neg_half {H : Type*} [NormedAddCommGroup H]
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

private lemma norm_sampled_sub_tendsto_zero {H : Type*} [NormedAddCommGroup H]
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
    norm_sampled_sub_le_rpow_neg_half (N := k + 1) hf_ae hf_bdd hf_lip) ?_
  simpa only [mul_zero] using hrpow.const_mul (Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2))

private lemma simpleGraph_eigenvalue_lt_of_bernstein (W : GraphonSpace) {N : ℕ} [NeZero N]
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

end Helpers

/-! ### 2. General-kernel suboptimality bound (for sparse rescaled simple graphs) -/

section GeneralKernelSuboptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma ae_mem_boundedActionBall_stepKernel_of_rowSum_le
    {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG_symm : G.IsSymm)
    {M B : ℝ} (hM : 0 ≤ M) (hrow : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, |G i j| ≤ B)
    (a : Fin N → H) (ha : ∀ j : Fin N, a j ∈ boundedActionBall M) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a) x ∈ boundedActionBall (B * M) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [stepKernel_def, kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile G hG_symm a]
  filter_upwards [coeFn_stepProfile (networkAggregate G a)] with x hx
  rw [hx, mem_boundedActionBall_iff, networkAggregate_apply]
  set i := cellFin N x
  calc ‖(N : ℝ)⁻¹ • ∑ j : Fin N, G i j • a j‖
      = (N : ℝ)⁻¹ * ‖∑ j : Fin N, G i j • a j‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖G i j • a j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |G i j| * M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (mem_boundedActionBall_iff.mp (ha j)) (abs_nonneg _))
          (inv_nonneg.mpr hNpos.le)
    _ = ((N : ℝ)⁻¹ * ∑ j : Fin N, |G i j|) * M := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ B * M := mul_le_mul_of_nonneg_right (hrow i) hM

private lemma welfare_diff_le_of_opNorm_kernel
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M B L_U : ℝ}
    (hSconv : Convex ℝ S₀) (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hLip : IsJointlyLipschitzUtilityOnBalls M (B * M) U L_U)
    {W : GraphonSpace} {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG_symm : G.IsSymm)
    (hG_row : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, |G i j| ≤ B)
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    {θ θHat₂ a₂ : Lp H 2 (volume : Measure unitInterval)} {θN θHatN a₁N : Fin N → H}
    (ha₁ : IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN + θHatN) G a₁N)
    (ha₂ : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (θ + θHat₂) W.toSymmKernel a₂) :
    let d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
    let C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
    let C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
    |networkWelfare U G (θN + θHatN) a₁N - graphonWelfare U W.toSymmKernel (θ + θHat₂) a₂| ≤
      L_U * (C₀ + C₁ + 1) *
        (‖kernelIntegralCLM (W.toSymmKernel - stepKernel G hG_symm)‖ +
          ‖θ - stepProfile θN‖ + ‖stepProfile θHatN - θHat₂‖) := by
  intro d C₀ C₁
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, hℓθ, _⟩
  have hLU : 0 ≤ L_U := ((isJointlyLipschitzUtilityOnBalls_iff M (B * M) U L_U).mp hLip).1
  have hAx' := (assumptionAx_iff (fun _ ↦ S₀) M).mp hAx
  have hBM : M ≤ B * M := by nlinarith
  have hd : 0 < d := sub_pos.mpr hcontr
  have hlam_nn : 0 ≤ graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]; exact norm_nonneg _
  have hC₀_nn : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg hℓU hM) hd.le) (le_max_left _ _)
  have ha₁_g : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile θN + stepProfile θHatN)
      (stepKernel G hG_symm) (stepProfile a₁N) := by
    rw [← stepProfile_add]
    exact (prop_correspondence (fun _ ↦ S₀) U (θN + θHatN) G hG_symm a₁N).mp ha₁
  have ha₁N_ball : ∀ j : Fin N, a₁N j ∈ boundedActionBall M := fun j ↦
    hAx' 0 (((isNetworkNashEquilibrium_iff _ _ _ _ _).mp ha₁).1 j)
  have ha₁_ball : ∀ᵐ x ∂(volume : Measure unitInterval),
      stepProfile a₁N x ∈ boundedActionBall M := by
    filter_upwards [coeFn_stepProfile a₁N] with x hx
    rw [hx]
    exact ha₁N_ball (cellFin N x)
  have ha₂_ball : ∀ᵐ x ∂(volume : Measure unitInterval), a₂ x ∈ boundedActionBall M := by
    filter_upwards [((isGraphonNashEquilibrium_iff _ _ _ _ _).mp ha₂).1] with x hx; exact hAx' x hx
  have hz₁_ballB := ae_mem_boundedActionBall_stepKernel_of_rowSum_le G hG_symm hM hG_row a₁N
    ha₁N_ball
  have hz₂_ballB : ∀ᵐ x ∂(volume : Measure unitInterval),
      kernelVectorL2CLM H W.toSymmKernel a₂ x ∈ boundedActionBall (B * M) := by
    filter_upwards [show ∀ᵐ x ∂(volume : Measure unitInterval),
        kernelVectorL2CLM H W.toSymmKernel a₂ x ∈ boundedActionBall M by
      simpa only [graphonActionOp_def] using ae_mem_boundedActionBall_graphonActionOp W ha₂_ball]
      with x hx; rw [mem_boundedActionBall_iff] at hx ⊢; exact hx.trans hBM
  have ha₁_norm : ‖stepProfile a₁N‖ ≤ M := by
    refine le_of_sq_le_sq ?_ hM; rw [norm_stepProfile_sq]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (mem_boundedActionBall_iff.mp (ha₁N_ball i)) 2) (inv_nonneg.mpr hNpos.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hNpos.ne'])
  set ΔW : ℝ := ‖kernelIntegralCLM (W.toSymmKernel - stepKernel G hG_symm)‖
  set Δθ : ℝ := ‖θ - stepProfile θN‖
  set Δh : ℝ := ‖stepProfile θHatN - θHat₂‖
  have hθ_diff : ‖(θ + θHat₂) - (stepProfile θN + stepProfile θHatN)‖ ≤ Δθ + Δh := by
    rw [show (θ + θHat₂) - (stepProfile θN + stepProfile θHatN) =
      (θ - stepProfile θN) - (stepProfile θHatN - θHat₂) by abel]; exact norm_sub_le _ _
  have hcontr_op : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ < α_U := by
    rwa [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm] at hcontr
  have ha_diff : ‖stepProfile a₁N - a₂‖ ≤ C₀ * (ΔW + Δθ + Δh) := by
    have hpc := prop_continuity_kernel (fun _ ↦ hSconv) hU hAx hcontr_op ha₂ ha₁_g
    rw [norm_sub_rev (stepProfile a₁N) a₂]
    have hdeq : α_U - ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ = d := by
      dsimp only [d]; rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
    rw [hdeq] at hpc
    have h1 : ℓ_U * M / d ≤ C₀ := le_max_left _ _; have h2 : ℓ_θ / d ≤ C₀ := le_max_right _ _
    calc ‖a₂ - stepProfile a₁N‖
        ≤ d⁻¹ * (ℓ_U * M * ΔW + ℓ_θ * ‖(θ + θHat₂) - (stepProfile θN + stepProfile θHatN)‖) := hpc
      _ = (ℓ_U * M / d) * ΔW +
            (ℓ_θ / d) * ‖(θ + θHat₂) - (stepProfile θN + stepProfile θHatN)‖ := by
          field_simp [hd.ne']
      _ ≤ C₀ * ΔW + C₀ * (Δθ + Δh) := by gcongr
      _ = C₀ * (ΔW + Δθ + Δh) := by ring
  have hz_diff : ‖kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a₁N) -
      kernelVectorL2CLM H W.toSymmKernel a₂‖ ≤ C₁ * (ΔW + Δθ + Δh) := by
    rw [show kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a₁N) -
        kernelVectorL2CLM H W.toSymmKernel a₂ =
        kernelVectorL2CLM H W.toSymmKernel (stepProfile a₁N - a₂) -
          kernelVectorL2CLM H (W.toSymmKernel - stepKernel G hG_symm) (stepProfile a₁N) by
      rw [map_sub, kernelVectorL2CLM_sub, FunLike.coe_sub, Pi.sub_apply]; abel]
    calc _ ≤ ‖kernelVectorL2CLM H W.toSymmKernel (stepProfile a₁N - a₂)‖ +
            ‖kernelVectorL2CLM H (W.toSymmKernel - stepKernel G hG_symm) (stepProfile a₁N)‖ :=
          norm_sub_le _ _
      _ ≤ ‖kernelIntegralCLM W.toSymmKernel‖ * ‖stepProfile a₁N - a₂‖ + ΔW * ‖stepProfile a₁N‖ :=
          add_le_add (norm_kernelVectorL2CLM_apply_le _ _) (norm_kernelVectorL2CLM_apply_le _ _)
      _ = graphonLargestEigenvalue W.toSymmKernel * ‖stepProfile a₁N - a₂‖ +
            ΔW * ‖stepProfile a₁N‖ := by
          rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
      _ ≤ graphonLargestEigenvalue W.toSymmKernel * (C₀ * (ΔW + Δθ + Δh)) +
            (ΔW + Δθ + Δh) * M := by
          gcongr; linarith [norm_nonneg (θ - stepProfile θN), norm_nonneg (stepProfile θHatN -
            θHat₂)]
      _ = C₁ * (ΔW + Δθ + Δh) := by dsimp only [C₁]; ring
  rw [show networkWelfare U G (θN + θHatN) a₁N =
      graphonWelfare U (stepKernel G hG_symm) (stepProfile θN + stepProfile θHatN)
        (stepProfile a₁N) by rw [← stepProfile_add, stepKernel_def, graphonWelfare_stepProfile],
    graphonWelfare_def, graphonWelfare_def]
  have hlip_int := lemma_U_lipschitz_on_balls hM (by positivity) hLip ha₁_ball ha₂_ball
    hz₁_ballB hz₂_ballB (stepProfile θN + stepProfile θHatN) (θ + θHat₂)
  have hsqrt_le : Real.sqrt (‖stepProfile a₁N - a₂‖ ^ 2 +
      ‖kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a₁N) -
        kernelVectorL2CLM H W.toSymmKernel a₂‖ ^ 2 +
      ‖(stepProfile θN + stepProfile θHatN) - (θ + θHat₂)‖ ^ 2) ≤
      (C₀ + C₁ + 1) * (ΔW + Δθ + Δh) := by
    have hθ' : ‖(stepProfile θN + stepProfile θHatN) - (θ + θHat₂)‖ ≤ Δθ + Δh := by
      rw [norm_sub_rev]; exact hθ_diff
    have hΔW : 0 ≤ ΔW := norm_nonneg _
    have hsum : ‖stepProfile a₁N - a₂‖ +
        ‖kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a₁N) -
          kernelVectorL2CLM H W.toSymmKernel a₂‖ +
        ‖(stepProfile θN + stepProfile θHatN) - (θ + θHat₂)‖ ≤
        (C₀ + C₁ + 1) * (ΔW + Δθ + Δh) := by
      calc _ ≤ C₀ * (ΔW + Δθ + Δh) + C₁ * (ΔW + Δθ + Δh) + (ΔW + Δθ + Δh) := by linarith
        _ = (C₀ + C₁ + 1) * (ΔW + Δθ + Δh) := by ring
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [norm_nonneg (stepProfile a₁N - a₂),
        norm_nonneg (kernelVectorL2CLM H (stepKernel G hG_symm) (stepProfile a₁N) -
          kernelVectorL2CLM H W.toSymmKernel a₂),
        norm_nonneg ((stepProfile θN + stepProfile θHatN) - (θ + θHat₂))]⟩).trans hsum
  exact (hlip_int.trans (mul_le_mul_of_nonneg_left hsqrt_le hLU)).trans_eq (by ring)

/-- General-kernel single-network operator-norm suboptimality bound extending
`intervention_suboptimality_le_of_opNorm` to arbitrary symmetric matrices `G` with row-absolute-sum
average bounded by `B ≥ 1` under `IsJointlyLipschitzUtilityOnBalls M (B * M) U L_U` (used for
sparse rescaled simple graphs `κ_N⁻¹ • G_s^N(W)` in Remark 3.6). -/
theorem intervention_suboptimality_le_of_opNorm_kernel
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M B L_U C_B : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hB : 1 ≤ B)
    (hLip : IsJointlyLipschitzUtilityOnBalls M (B * M) U L_U)
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval))
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H)
    {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG_symm : G.IsSymm)
    (hG_row : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, |G i j| ≤ B) (θN : Fin N → H)
    (aBarN : Fin N → H)
    (haBarN : IsNetworkNashEquilibrium (fun _ ↦ S₀) U
      (θN + approxNetworkIntervention N θBar f) G aBarN) :
    let d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
    let C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
    let C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
    let C_int := 2 * L_U * (C₀ + C₁ + 1)
    0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U θN G C_B -
          networkWelfare U G (θN + approxNetworkIntervention N θBar f) aBarN ∧
      optimalNetworkWelfare (fun _ ↦ S₀) U θN G C_B -
          networkWelfare U G (θN + approxNetworkIntervention N θBar f) aBarN ≤
        C_int * (‖kernelIntegralCLM (W.toSymmKernel - stepKernel G hG_symm)‖ +
          ‖θ - stepProfile θN‖ + ‖stepProfile (sampledIntervention N f) - θBar‖) := by
  intro d C₀ C₁ C_int
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx' hG hAx
  have hLU : 0 ≤ L_U := ((isJointlyLipschitzUtilityOnBalls_iff M (B * M) U L_U).mp hLip).1
  have hC₀_nn : 0 ≤ C₀ := le_trans (div_nonneg (mul_nonneg ((assumptionU_iff _ _ _ _).mp hU).2.1 hM)
    (sub_pos.mpr hcontr).le) (le_max_left _ _)
  have hC₁_nn : 0 ≤ C₁ := add_nonneg hM (mul_nonneg (by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]; exact norm_nonneg _)
    hC₀_nn)
  set θBarW : Fin N → H := approxNetworkIntervention N θBar f
  rcases (isOptimalGraphonIntervention_iff _ _ _ _ _ _).mp hopt with
    ⟨hθBar_bud, aBar, haBar, hθBar_max⟩
  have hθBarW_bud : (N : ℝ)⁻¹ * ∑ i, ‖θBarW i‖ ^ 2 ≤ C_B := by
    rw [← norm_stepProfile_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_stepProfile_approxNetworkIntervention_le N θBar f) 2).trans hθBar_bud
  set ΔW : ℝ := ‖kernelIntegralCLM (W.toSymmKernel - stepKernel G hG_symm)‖
  set Δθ : ℝ := ‖θ - stepProfile θN‖
  set Δs : ℝ := ‖stepProfile (sampledIntervention N f) - θBar‖
  have hstep_sub : ‖stepProfile θBarW - θBar‖ ≤ 2 * Δs :=
    norm_stepProfile_approxNetworkIntervention_sub_le N θBar f
  have hT1 : |networkWelfare U G (θN + θBarW) aBarN -
      graphonWelfare U W.toSymmKernel (θ + θBar) aBar| ≤
      L_U * (C₀ + C₁ + 1) * (ΔW + Δθ + 2 * Δs) :=
    (welfare_diff_le_of_opNorm_kernel hS0.2.1 hU hAx hM hB hLip G hG_symm hG_row
      hcontr haBarN haBar).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hfeas : ∀ (θHatN aHatN : Fin N → H), (N : ℝ)⁻¹ * ∑ i, ‖θHatN i‖ ^ 2 ≤ C_B →
      IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN + θHatN) G aHatN →
      networkWelfare U G (θN + θHatN) aHatN ≤
        networkWelfare U G (θN + θBarW) aBarN + C_int * (ΔW + Δθ + Δs) := by
    intro θHatN aHatN hbud haHatN
    obtain ⟨aHatG, haHatG, _⟩ :=
      (thm_ne_homogeneous hS0.1 hS0.2.2 hS0.2.1 hU (θ + stepProfile θHatN)).1 W hcontr
    have hT2 := welfare_diff_le_of_opNorm_kernel hS0.2.1 hU hAx hM hB hLip G hG_symm hG_row
      hcontr haHatN haHatG
    rw [sub_self, norm_zero, add_zero] at hT2
    have hopt_le := hθBar_max (stepProfile θHatN) (by rw [norm_stepProfile_sq]; exact hbud)
      aHatG haHatG
    have h1 := (abs_le.mp hT1).1; have h2 := (abs_le.mp hT2).2; dsimp only [C_int]; linarith
  set Sset : Set ℝ := {v : ℝ | ∃ (θHat aHat : Fin N → H),
    (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B ∧
    IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN + θHat) G aHat ∧
    v = networkWelfare U G (θN + θHat) aHat}
  have hS_mem : networkWelfare U G (θN + θBarW) aBarN ∈ Sset :=
    ⟨θBarW, aBarN, hθBarW_bud, haBarN, rfl⟩
  have hS_bdd : BddAbove Sset :=
    ⟨networkWelfare U G (θN + θBarW) aBarN + C_int * (ΔW + Δθ + Δs), by
      rintro v ⟨θHatN, aHatN, hbud, haHatN, rfl⟩; exact hfeas θHatN aHatN hbud haHatN⟩
  rw [optimalNetworkWelfare_def]
  exact ⟨sub_nonneg.mpr (le_csSup hS_bdd hS_mem), by
    have hle := csSup_le ⟨_, hS_mem⟩ fun v ⟨θHatN, aHatN, hbud, haHatN, hv⟩ ↦
      hv ▸ hfeas θHatN aHatN hbud haHatN
    linarith⟩

end GeneralKernelSuboptimality

/-! ### 3. Corollary 3.5 (`cor:intervention-convergence-sampled`) -/

section CorollaryInterventionSampled

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Corollary 3.5 (`cor:intervention-convergence-sampled`, `eq:int-convergence1`,
`eq:int-convergence2`)**: existence, uniqueness, high-probability suboptimality rates (with
uniform-in-`δ` constants), and almost-sure convergence to `0` of approximate network interventions
for weighted sampled graphs `(P1)` and simple sampled graphs `(P2)` (with `κ_N ≡ 1`), under
`IsJointlyLipschitzUtilityOn`. -/
theorem cor_intervention_convergence_sampled
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B L_θ θMax L : ℝ} {K_θ K : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (hLip : IsJointlyLipschitzUtilityOn M U L_U)
    (W : GraphonSpace) (hLipW : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H) (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f)
    (θN : (N : ℕ) → Fin N → H)
    (hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0)) :
    (∀ (N : ℕ) [NeZero N] (ω : SampleOmega N) (θHatN : Fin N → H),
      ∃! aBarN : Fin N → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN)
          (sampledWeightedGraph W ω) aBarN) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        1 - δ ≤ (sampleMeasure N).real
          {ω | ∀ aBarN : Fin N → H,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U
              (θN N + approxNetworkIntervention N θBar f) (sampledWeightedGraph W ω) aBarN →
              0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) C_B -
                    networkWelfare U (sampledWeightedGraph W ω)
                      (θN N + approxNetworkIntervention N θBar f) aBarN ∧
              optimalNetworkWelfare (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) C_B -
                  networkWelfare U (sampledWeightedGraph W ω)
                    (θN N + approxNetworkIntervention N θBar f) aBarN ≤
                C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                  ‖θ - stepProfile (θN N)‖}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure, ∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
      (∀ᶠ N in atTop,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U
          (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f)
          (seqWeightedGraph W (N + 1) ω') (aBarSeq N)) →
      Tendsto (fun N : ℕ ↦
        optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1)) (seqWeightedGraph W (N + 1) ω') C_B -
          networkWelfare U (seqWeightedGraph W (N + 1) ω')
            (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f) (aBarSeq N))
        atTop (𝓝 0)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | (∀ θHatN : Fin N → H,
              ∃! bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN)
                  (sampledSimpleGraphMatrix W 1 ω) bBarN) ∧
            ∀ bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U
                (θN N + approxNetworkIntervention N θBar f)
                (sampledSimpleGraphMatrix W 1 ω) bBarN →
                0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (θN N)
                      (sampledSimpleGraphMatrix W 1 ω) C_B -
                    networkWelfare U (sampledSimpleGraphMatrix W 1 ω)
                      (θN N + approxNetworkIntervention N θBar f) bBarN ∧
                optimalNetworkWelfare (fun _ ↦ S₀) U (θN N)
                      (sampledSimpleGraphMatrix W 1 ω) C_B -
                    networkWelfare U (sampledSimpleGraphMatrix W 1 ω)
                      (θN N + approxNetworkIntervention N θBar f) bBarN ≤
                  C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                    ‖θ - stepProfile (θN N)‖}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
        ∃! bBarN : Fin (N + 1) → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1) + θHatN)
            (seqSimpleGraphMatrix W (N + 1) 1 ω') bBarN) ∧
      ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f)
            (seqSimpleGraphMatrix W (N + 1) 1 ω') (bBarSeq N)) →
        Tendsto (fun N : ℕ ↦
          optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1))
              (seqSimpleGraphMatrix W (N + 1) 1 ω') C_B -
            networkWelfare U (seqSimpleGraphMatrix W (N + 1) 1 ω')
              (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f) (bBarSeq N))
          atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx' hG hAx
  have hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := contr_of_lt' hℓ0 hℓα W
  set d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
  set C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
  set C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
  set C_int := 2 * L_U * (C₀ + C₁ + 1)
  set C_grid : ℝ := Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2)
  have hC_int_nn : 0 ≤ C_int :=
    cInt_nonneg (ℓ_θ := ℓ_θ) hℓ0 hM ((isJointlyLipschitzUtilityOn_iff _ _ _).mp hLip).1 hcontr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N _ ω θHatN
    exact (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0) (θN N + θHatN)).2 hℓα
      (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + 1 + C_grid) + 1
    refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
    have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
    refine ⟨max M₀ 1, le_max_right _ _, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    refine (lemma_avella_weighted W hLipW hδ0 hδ1 hKd).trans
      (measureReal_mono fun ω hω aBarN haBarN ↦ ?_)
    have hsub := intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr
      θBar hopt f (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω) (θN N) aBarN haBarN
    refine ⟨hsub.1, ?_⟩
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hgrid := norm_sampled_sub_le_rpow_neg_half (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter (N := N) hδ0 hδ1
    set m : ℝ := max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) ‖θ - stepProfile (θN N)‖
    have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
    have h1 : (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ m := le_max_left _ _
    have h2 : ‖θ - stepProfile (θN N)‖ ≤ m := le_max_right _ _
    have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ m := hdom.trans h1
    have hω' : ‖kernelIntegralCLM (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ := hω
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ +
        ‖θ - stepProfile (θN N)‖ + ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + 1 + C_grid) * m := by
      have ha : 4 * Real.sqrt (L ^ 2 + (K : ℝ)) *
          (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤
          4 * Real.sqrt (L ^ 2 + (K : ℝ)) * m := by gcongr
      have hb : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * m := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqWeightedGraph W hLipW] with ω' hω' aBarSeq hseq
    have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
        (stepGraphon (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω')).toSymmKernel)‖ +
        ‖θ - stepProfile (θN (k + 1))‖ +
        ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
      have hgrid_tend := norm_sampled_sub_tendsto_zero hf_ae hf_bdd hf_lip
      simpa only [add_zero, mul_zero] using ((hω'.add hθ_conv).add hgrid_tend).const_mul C_int
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [hseq] with k hk
      exact (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
        (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
        (seqWeightedGraph_mem_Icc W (k + 1) ω') (θN (k + 1)) (aBarSeq k) hk).1
    · filter_upwards [hseq] with k hk
      simpa only [graphonOp_def] using
        (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
          (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω') (θN (k + 1)) (aBarSeq k) hk).2
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8 + 1 + C_grid) + 1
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
      (((tendsto_log_div_nat hδ0).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      (htContr.eventually (gt_mem_nhds hℓα))
    refine ⟨max M₀ 2, by omega, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd, hsmall, hlog1, hcontr_N⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    let Bw := {ω : SampleOmega N | avellaRho L K N δ < ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
    let Bs := {ω : SampleOmega N |
      Real.sqrt (4 * (1 : ℝ)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖(1 : ℝ)⁻¹ • sampledSimpleGraphMatrix W 1 ω - sampledWeightedGraph W ω‖}
    have hcompl_ge : 1 - 2 * δ ≤ (sampleMeasure N).real (Bw ∪ Bs)ᶜ := by
      have hbad := (measureReal_union_le (μ := sampleMeasure N) Bw Bs).trans (add_le_add
        (lemma_avella_weighted_bad_le W hLipW hδ0 hδ1 hKd)
        (probReal_simpleGraph_sub_weighted_bad_le W zero_lt_one le_rfl hδ0 hδ1
          (le_trans (le_max_right _ _) hN) hsmall))
      linarith [one_sub_le_measureReal_compl (sampleMeasure N) (Bw ∪ Bs)]
    refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
    have h1 : ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ :=
      not_lt.mp fun h ↦ hω (Or.inl h)
    have h2 : (N : ℝ)⁻¹ * ‖(1 : ℝ)⁻¹ • sampledSimpleGraphMatrix W 1 ω - sampledWeightedGraph W ω‖ ≤
        Real.sqrt (4 * (1 : ℝ)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) :=
      not_lt.mp fun h ↦ hω (Or.inr h)
    have hlam_lt : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_sampledSimpleGraphMatrix W 1 ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
        α_U * (N : ℝ) := by
      simpa only [inv_one, one_smul] using
        simpleGraph_eigenvalue_lt_of_bernstein W zero_lt_one hℓ0 ω h2 hcontr_N
    refine ⟨fun θHatN ↦ (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (θN N + θHatN)).1 (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
        (sampledSimpleGraphMatrix_mem_Icc W 1 ω) hlam_lt, fun bBarN hbBarN ↦ ?_⟩
    have hsub := intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr
      θBar hopt f (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
      (sampledSimpleGraphMatrix_mem_Icc W 1 ω) (θN N) bBarN hbBarN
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
    have hhalf_le := rpow_half_le_rpow_quarter_of_le_one
      (div_nonneg (zero_lt_one.trans (one_lt_log_div_of_lt_exp_neg_one' hδ0 hδ1)).le
        (Nat.cast_nonneg N)) hlog1
    have hgrid := norm_sampled_sub_le_rpow_neg_half (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter (N := N) hδ0 hδ1
    set m : ℝ := max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) ‖θ - stepProfile (θN N)‖
    have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
    have hle1 : (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ m := le_max_left _ _
    have hle2 : ‖θ - stepProfile (θN N)‖ ≤ m := le_max_right _ _
    have hle3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ m := hdom.trans hle1
    have hs := hsqrt.trans (mul_le_mul_of_nonneg_left hhalf_le (Real.sqrt_nonneg _))
    have hrhoP : avellaRhoPrime L K N 1 δ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8) *
          (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by rw [avellaRhoPrime_def]; linarith
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          (stepGraphon (sampledSimpleGraphMatrix W 1 ω) (isSymm_sampledSimpleGraphMatrix W 1 ω)
            (sampledSimpleGraphMatrix_mem_Icc W 1 ω)).toSymmKernel)‖ +
        ‖θ - stepProfile (θN N)‖ + ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8 + 1 + C_grid) * m := by
      have ha : (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8) *
          (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤
          (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 8) * m := by gcongr
      have hb : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * m := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqSimpleGraph W hLipW hℓ0 hℓα
        densityDecayCondition_const_one] with ω' ⟨hlam_ev, hop_tend⟩
    refine ⟨?_, fun bBarSeq hseq ↦ ?_⟩
    · filter_upwards [hlam_ev] with k hk θHatN
      have hk' : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
          α_U * ((k + 1 : ℕ) : ℝ) := by simpa only [inv_one, one_smul] using hk
      exact (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (θN (k + 1) + θHatN)).1 (seqSimpleGraphMatrix W (k + 1) 1 ω')
        (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
        (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') hk'
    · have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
          (1 : ℝ)⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) 1 ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω'))‖ +
          ‖θ - stepProfile (θN (k + 1))‖ +
          ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
        have hgrid_tend := norm_sampled_sub_tendsto_zero hf_ae hf_bdd hf_lip
        simpa only [add_zero,
          mul_zero] using ((hop_tend.add hθ_conv).add hgrid_tend).const_mul C_int
      refine squeeze_zero' ?_ ?_ hrhs
      · filter_upwards [hseq] with k hk
        exact (intervention_suboptimality_le_of_opNorm hU hG hAx hLip W θ hcontr θBar hopt f
          (seqSimpleGraphMatrix W (k + 1) 1 ω') (isSymm_seqSimpleGraphMatrix W (k + 1) 1 ω')
          (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') (θN (k + 1)) (bBarSeq k) hk).1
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
            (seqSimpleGraphMatrix_mem_Icc W (k + 1) 1 ω') (θN (k + 1)) (bBarSeq k) hk).2

end CorollaryInterventionSampled

/-! ### 4. Remark 3.6 (`eq:int-convergence3`): sparse density sequence `κ_N` -/

section SparseRemark

private lemma measurableSet_simpleRowSumBad (W : GraphonSpace) {N : ℕ} (κ : ℝ) :
    MeasurableSet {ω : SampleOmega N | ∃ i : Fin N,
      2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j|} := by
  have hmeas_S : Measurable (sampledSimpleGraphMatrix W (N := N) κ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    rw [show (fun ω : SampleOmega N ↦ sampledSimpleGraphMatrix W κ ω i j) =
        fun ω ↦ if i ≠ j ∧ (ω.2 s(i, j) : ℝ) <
            κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j) then (1 : ℝ) else 0 by
      ext ω; rw [sampledSimpleGraphMatrix_apply]; split_ifs with h1 h2 h2
      · rfl
      · exact (h2 ((sampledSimpleGraph_adj W κ ω i j).mp h1)).elim
      · exact (h1 ((sampledSimpleGraph_adj W κ ω i j).mpr h2)).elim
      · rfl]
    by_cases hij : i = j
    · simp [hij]
    · have hcoin : Measurable (fun ω : SampleOmega N ↦ (ω.2 s(i, j) : ℝ)) :=
        continuous_subtype_val.measurable.comp ((measurable_pi_apply s(i, j)).comp measurable_snd)
      have hval : Measurable (fun ω : SampleOmega N ↦
          κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) := by
        rw [show (fun ω : SampleOmega N ↦
            κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) =
            fun ω ↦ κ * sampledWeightedGraph W ω i j by ext ω; rw [sampledWeightedGraph_apply]]
        exact measurable_const.mul (measurable_sampledWeightedGraph_entry W i j)
      exact Measurable.ite (by simpa [hij] using measurableSet_lt hcoin hval)
        measurable_const measurable_const
  rw [show {ω : SampleOmega N | ∃ i : Fin N,
      2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j|} =
      ⋃ i : Fin N, {ω : SampleOmega N |
        2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j|} by ext ω; simp]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const <|
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (hmeas_S.const_smul κ⁻¹)))

/-- Exponential Chernoff bound on the maximum rescaled row-sum average of the sparse simple sampled
graph `κ⁻¹ • G_s^N(W)` exceeding `2`, used in Remark 3.6 (`eq:int-convergence3`). -/
theorem probReal_simpleGraph_rowSum_bad_le (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 4) :
    (sampleMeasure N).real {ω : SampleOmega N | ∃ i : Fin N,
      2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j|} ≤ δ / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Real.exp_nat_mul]; have h1 := Real.exp_one_lt_d9; norm_num at h1 ⊢; linarith
  set μE := Measure.pi fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval)
  let S : Set (SampleOmega N) := {ω | ∃ i : Fin N,
    2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j|}
  have hslice : ∀ u : Fin N → unitInterval, μE (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (δ / 2) := by
    intro u
    let p : Fin N → Fin N → ℝ := fun i j ↦
      κ * W (TauCeti.orderStatistic i u) (TauCeti.orderStatistic j u)
    have hp_Icc : ∀ i j, p i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦
      ⟨mul_nonneg hκ0.le (W.mem_Icc _ _).1,
        ((mul_le_mul_of_nonneg_left (W.mem_Icc _ _).2 hκ0.le).trans_eq (mul_one κ)).trans hκ1⟩
    have hp_le : ∀ i j, p i j ≤ κ := fun i j ↦
      (mul_le_mul_of_nonneg_left (W.mem_Icc _ _).2 hκ0.le).trans_eq (mul_one κ)
    let Si : Fin N → Set (Sym2 (Fin N) → unitInterval) := fun i ↦
      {ωE | 2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ (u, ωE)) i j|}
    have hSi_le : ∀ i : Fin N, μE.real (Si i) ≤ Real.exp (-(1 / 4 : ℝ) * (κ * (N : ℝ))) := by
      intro i
      let Z : {j : Fin N // j ≠ i} → (Sym2 (Fin N) → unitInterval) → ℝ := fun j ωE ↦
        Real.exp ((1 / 2 : ℝ) * (if (ωE s(i, j.1) : ℝ) < p i j.1 then (1 : ℝ) else 0))
      have hZ_meas : ∀ j : {j : Fin N // j ≠ i}, Measurable (Z j) := fun j ↦
        Real.continuous_exp.measurable.comp (measurable_const.mul (Measurable.ite
          (measurableSet_lt (continuous_subtype_val.measurable.comp
            (measurable_pi_apply s(i, j.1))) measurable_const) measurable_const measurable_const))
      have hembed : Function.Injective (fun j : {j : Fin N // j ≠ i} ↦ s(i, j.1)) := by
        intro j₁ j₂ h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1.symm j₂.2
      have hZ_indep : iIndepFun Z μE := by
        have hpi : iIndepFun (fun (e : Sym2 (Fin N)) (ωE : Sym2 (Fin N) → unitInterval) ↦ ωE e)
            μE := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
        exact (hpi.precomp hembed).comp
          (fun j (v : unitInterval) ↦ Real.exp ((1 / 2 : ℝ) *
            (if (v : ℝ) < p i j.1 then (1 : ℝ) else 0))) fun j ↦
          Real.continuous_exp.measurable.comp (measurable_const.mul (Measurable.ite
            (measurableSet_lt continuous_subtype_val.measurable measurable_const)
            measurable_const measurable_const))
      have hZ_factor : ∀ j : {j : Fin N // j ≠ i}, ∫ ωE, Z j ωE ∂μE ≤ Real.exp ((3 / 4 : ℝ) * κ) :=
        fun j ↦ by
        have hmp := measurePreserving_eval (fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval))
          s(i, j.1)
        let g : unitInterval → ℝ := fun v ↦
          Real.exp ((1 / 2 : ℝ) * (if (v : ℝ) < p i j.1 then (1 : ℝ) else 0))
        have hg_meas : Measurable g := Real.continuous_exp.measurable.comp
          (measurable_const.mul (Measurable.ite (measurableSet_lt
            continuous_subtype_val.measurable measurable_const)
            measurable_const measurable_const))
        have hint_eq : ∫ ωE, Z j ωE ∂μE = ∫ v : unitInterval, g v ∂volume :=
          (integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm.trans
            (by rw [hmp.map_eq])
        have hg_eq : g = fun v : unitInterval ↦
            1 + Set.indicator (Set.Iio (⟨p i j.1, hp_Icc i j.1⟩ : unitInterval))
              (fun _ ↦ Real.exp (1 / 2 : ℝ) - 1) v := by
          ext v; dsimp only [g]; by_cases hv : (v : ℝ) < p i j.1
          · have hv' : v ∈ Set.Iio (⟨p i j.1, hp_Icc i j.1⟩ : unitInterval) := hv
            simp only [hv, ↓reduceIte, mul_one, Set.indicator_of_mem hv']; ring
          · have hv' : v ∉ Set.Iio (⟨p i j.1, hp_Icc i j.1⟩ : unitInterval) := hv
            simp only [hv, ↓reduceIte, mul_zero, Real.exp_zero, Set.indicator_of_notMem hv',
              add_zero]
        rw [hint_eq, hg_eq, integral_add (integrable_const _)
            ((integrable_const _).indicator measurableSet_Iio),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ measurableSet_Iio,
          Measure.real, unitInterval.volume_Iio, ENNReal.toReal_ofReal (hp_Icc i j.1).1,
            smul_eq_mul]
        have h2 : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 := by
          linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (by nlinarith [hp_le i j.1, (hp_Icc i j.1).1] :
          1 + p i j.1 * (Real.exp (1 / 2 : ℝ) - 1) ≤ (3 / 4 : ℝ) * κ + 1).trans
          (Real.add_one_le_exp ((3 / 4 : ℝ) * κ))
      have hprod_int : ∫ ωE, (∏ j : {j : Fin N // j ≠ i}, Z j ωE) ∂μE ≤
          Real.exp ((3 / 4 : ℝ) * (κ * (N : ℝ))) := by
        rw [hZ_indep.integral_fun_prod_eq_prod_integral fun j ↦ (hZ_meas j).aestronglyMeasurable]
        calc ∏ j : {j : Fin N // j ≠ i}, ∫ ωE, Z j ωE ∂μE
            ≤ ∏ _j : {j : Fin N // j ≠ i}, Real.exp ((3 / 4 : ℝ) * κ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
                fun j _ ↦ hZ_factor j
          _ = Real.exp ((Fintype.card {j : Fin N // j ≠ i} : ℝ) * ((3 / 4 : ℝ) * κ)) := by
              rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          _ ≤ Real.exp ((3 / 4 : ℝ) * (κ * (N : ℝ))) := Real.exp_le_exp.mpr (by
              have hcard : (Fintype.card {j : Fin N // j ≠ i} : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
              nlinarith)
      have hSi_sub : Si i ⊆ {ωE | Real.exp (κ * (N : ℝ)) ≤
          ∏ j : {j : Fin N // j ≠ i}, Z j ωE} := by
        intro ωE hωE
        change 2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ (u, ωE)) i j|
          at hωE
        have hsum_eq : ∑ j : Fin N, |(κ⁻¹ • sampledSimpleGraphMatrix W κ (u, ωE)) i j| =
            κ⁻¹ * ∑ j : {j : Fin N // j ≠ i},
              (if (ωE s(i, j.1) : ℝ) < p i j.1 then (1 : ℝ) else 0) := by
          have hterm : ∀ j : Fin N,
              |(κ⁻¹ • sampledSimpleGraphMatrix W κ (u, ωE)) i j| =
              κ⁻¹ * (if i ≠ j ∧ (ωE s(i, j) : ℝ) < p i j then (1 : ℝ) else 0) := fun j ↦ by
            rw [Matrix.smul_apply, smul_eq_mul, sampledSimpleGraphMatrix_apply, abs_mul,
              abs_of_pos (inv_pos.mpr hκ0)]
            congr 1; split_ifs with h1 h2 h2
            · simp
            · exact (h2 (by simpa only [orderedSamplePoints_apply, p] using
                (sampledSimpleGraph_adj W κ (u, ωE) i j).mp h1)).elim
            · exact (h1 ((sampledSimpleGraph_adj W κ (u, ωE) i j).mpr (by
                simpa only [orderedSamplePoints_apply, p] using h2))).elim
            · simp
          simp_rw [hterm, ← Finset.mul_sum]; congr 1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          exact (Finset.sum_nbij (fun j : {j : Fin N // j ≠ i} ↦ j.1)
            (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ ↦ by simp [j.2.symm])).symm
        rw [hsum_eq, ← mul_assoc, ← mul_inv_rev,
          inv_mul_eq_div, lt_div_iff₀ (mul_pos hκ0 hNpos)] at hωE
        change Real.exp (κ * (N : ℝ)) ≤ ∏ j : {j : Fin N // j ≠ i}, Z j ωE
        rw [show ∏ j : {j : Fin N // j ≠ i}, Z j ωE =
            Real.exp ((1 / 2 : ℝ) * ∑ j : {j : Fin N // j ≠ i},
              (if (ωE s(i, j.1) : ℝ) < p i j.1 then (1 : ℝ) else 0)) by
          simp only [Z, ← Real.exp_sum, Finset.mul_sum]]
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod_able : Integrable (fun ωE ↦ ∏ j : {j : Fin N // j ≠ i}, Z j ωE) μE :=
        Integrable.of_bound
          (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦ (hZ_meas j).aestronglyMeasurable)
          (Real.exp (1 / 2 : ℝ) ^ Fintype.card {j : Fin N // j ≠ i}) (.of_forall fun ωE ↦ by
            rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ by
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]; exact Real.exp_le_exp.mpr (by norm_num)).trans_eq
              (by rw [Finset.prod_const, Finset.card_univ]))
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        hprod_able (Real.exp (κ * (N : ℝ)))
      have h2 := (le_div_iff₀' (Real.exp_pos _)).mpr
        ((mul_le_mul_of_nonneg_left (measureReal_mono hSi_sub) (Real.exp_pos _).le).trans
          (hmarkov.trans hprod_int))
      rw [← Real.exp_sub] at h2; exact h2.trans_eq (by congr 1; ring)
    have hunion : μE.real (Prod.mk u ⁻¹' S) ≤ δ / 2 := by
      rw [show Prod.mk u ⁻¹' S = ⋃ i : Fin N, Si i by ext ωE; simp [S, Si]]
      have h1 : μE.real (⋃ i : Fin N, Si i) ≤ ∑ i : Fin N, μE.real (Si i) :=
        measureReal_iUnion_fintype_le Si
      have h2 : ∑ i : Fin N, μE.real (Si i) ≤
          (N : ℝ) * Real.exp (-(1 / 4 : ℝ) * (κ * (N : ℝ))) :=
        (Finset.sum_le_sum fun i _ ↦ hSi_le i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hexp_le : Real.exp (-(1 / 4 : ℝ) * (κ * (N : ℝ))) ≤ δ / (2 * (N : ℝ)) := by
        have hlog_le := (div_le_iff₀ (mul_pos hκ0 hNpos)).mp hsmall
        calc Real.exp (-(1 / 4 : ℝ) * (κ * (N : ℝ)))
            ≤ Real.exp (-Real.log (2 * (N : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (2 * (N : ℝ) / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0)]
          _ = δ / (2 * (N : ℝ)) := by field_simp [hNpos.ne', hδ0.ne']
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hexp_le hNpos.le).trans_eq
        (by field_simp [hNpos.ne']))
    rw [Measure.real] at hunion
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μE _) (by positivity)).mpr hunion
  change (sampleMeasure N).real S ≤ δ / 2
  rw [sampleMeasure_def, Measure.real, Measure.prod_apply (measurableSet_simpleRowSumBad W κ)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))

/-- Almost-sure eventual bound `≤ 2` on all rescaled row-sum averages of the sparse simple sampled
graph sequence `(κ (k + 1))⁻¹ • G_s^{k + 1}(W)` on `(SeqSampleOmega, seqSampleMeasure)`. -/
theorem ae_eventually_rowSum_le_two (W : GraphonSpace) {κ : ℕ → ℝ}
    (hκ : DensityDecayCondition κ) :
    ∀ᵐ ω' ∂seqSampleMeasure, ∀ᶠ k : ℕ in atTop, ∀ i : Fin (k + 1),
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
        |((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') i j| ≤ 2 := by
  have hκ' := (densityDecayCondition_iff κ).mp hκ
  have hlog : Tendsto (fun k : ℕ ↦
      Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) /
        (κ (k + 1) * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (by simpa only [mul_zero] using (hκ'.2.comp (tendsto_add_atTop_nat 1)).const_mul (4 : ℝ))
    · filter_upwards [eventually_ge_atTop 1] with k _
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact div_nonneg (Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith))
        (mul_nonneg (hκ'.1 (k + 1)).1.le (Nat.cast_nonneg _))
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hden : 0 < κ (k + 1) * ((k + 1 : ℕ) : ℝ) := mul_pos (hκ'.1 (k + 1)).1 (by linarith)
      have hlog_eq : Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
          Real.log 2 + 3 * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [div_inv_eq_mul, show 2 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 =
            2 * ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) by ring,
          Real.log_mul two_ne_zero (by positivity), Real.log_pow]; push_cast; ring
      have hlog2_le : Real.log 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log two_pos hk2
      dsimp only [Function.comp_apply]
      rw [hlog_eq, mul_div_assoc', div_le_div_iff₀ hden hden]; nlinarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
    (hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  let B : (k : ℕ) → Set (SampleOmega (k + 1)) := fun k ↦
    {ω | ∃ i : Fin (k + 1), 2 < ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
      |((κ (k + 1))⁻¹ • sampledSimpleGraphMatrix W (κ (k + 1)) ω) i j|}
  let E : ℕ → Set SeqSampleOmega := fun k ↦
    if M₀ ≤ k then Function.eval (k + 1) ⁻¹' (B k) else ∅
  have hsum : (∑' k : ℕ, seqSampleMeasure (E k)) ≠ ⊤ := by
    have hE_le : ∀ k : ℕ, seqSampleMeasure (E k) ≤
        ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ / 2) := fun k ↦ by
      by_cases hk : M₀ ≤ k
      · simp only [E, hk, ↓reduceIte]
        rw [(measurePreserving_eval_seqSampleMeasure (k + 1)).measure_preimage
          (measurableSet_simpleRowSumBad W (κ (k + 1))).nullMeasurableSet,
          ← ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure (k + 1)) (B k))]
        exact ENNReal.ofReal_le_ofReal (probReal_simpleGraph_rowSum_bad_le W
          (hκ'.1 (k + 1)).1 (hκ'.1 (k + 1)).2 (by positivity) (hM₀ k hk))
      · simp [E, hk]
    have hsumm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ / 2) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
        (by norm_num : 1 < 2))).congr fun k ↦ by simp [one_div]).div_const 2
    exact ((tsum_le_tsum hE_le).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_lt_top)).ne
  have hae : ∀ᵐ ω' ∂seqSampleMeasure, ∀ᶠ k : ℕ in atTop, ω' ∉ E k := by
    rw [ae_iff, show {ω' : SeqSampleOmega | ¬ ∀ᶠ k : ℕ in atTop, ω' ∉ E k} = limsup E atTop by
      ext ω'; simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_not,
        Filter.mem_limsup_iff_frequently_mem]]
    exact MeasureTheory.measure_limsup_atTop_eq_zero hsum
  filter_upwards [hae] with ω' hω'
  filter_upwards [hω', eventually_ge_atTop M₀] with k hk_not hk_ge i
  simp only [E, hk_ge, ↓reduceIte, Set.mem_preimage, B, Set.mem_ofPred_eq, not_exists,
    not_lt] at hk_not
  simpa only [seqSimpleGraphMatrix_def] using hk_not i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Remark 3.6 (`eq:int-convergence3`)**: high-probability suboptimality rate (with uniform-in-`δ`
constant) and almost-sure convergence to `0` for approximate network interventions on sparse
rescaled simple graphs `(κ N)⁻¹ • G_s^N(W)` under `DensityDecayCondition κ` and asymmetric ball
Lipschitzness `IsJointlyLipschitzUtilityOnBalls M (2 * M) U L_U`. -/
theorem cor_intervention_convergence_sampled_sparse
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L_U C_B L_θ θMax L : ℝ} {K_θ K : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M)
    (hLip : IsJointlyLipschitzUtilityOnBalls M (2 * M) U L_U)
    (W : GraphonSpace) (hLipW : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ θBar : Lp H 2 (volume : Measure unitInterval))
    (hopt : IsOptimalGraphonIntervention (fun _ ↦ S₀) U θ W.toSymmKernel C_B θBar)
    (f : unitInterval → H) (hf_ae : (θBar : unitInterval → H) =ᵐ[volume] f)
    (hf_bdd : ∀ x, f x ∈ boundedActionBall θMax)
    (hf_lip : IsBlockwiseLipschitzProfile L_θ K_θ f)
    (κ : ℕ → ℝ) (hκ : DensityDecayCondition κ)
    (θN : (N : ℕ) → Fin N → H)
    (hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0)) :
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | (∀ θHatN : Fin N → H,
              ∃! bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N + θHatN)
                  ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN) ∧
            ∀ bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U
                (θN N + approxNetworkIntervention N θBar f)
                ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN →
                0 ≤ optimalNetworkWelfare (fun _ ↦ S₀) U (θN N)
                      ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) C_B -
                    networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                      (θN N + approxNetworkIntervention N θBar f) bBarN ∧
                optimalNetworkWelfare (fun _ ↦ S₀) U (θN N)
                      ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) C_B -
                    networkWelfare U ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω)
                      (θN N + approxNetworkIntervention N θBar f) bBarN ≤
                  C * max (max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                    ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ)))
                    ‖θ - stepProfile (θN N)‖}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ N : ℕ in atTop, ∀ θHatN : Fin (N + 1) → H,
        ∃! bBarN : Fin (N + 1) → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1) + θHatN)
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') bBarN) ∧
      ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U
            (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f)
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') (bBarSeq N)) →
        Tendsto (fun N : ℕ ↦
          optimalNetworkWelfare (fun _ ↦ S₀) U (θN (N + 1))
              ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') C_B -
            networkWelfare U ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω')
              (θN (N + 1) + approxNetworkIntervention (N + 1) θBar f) (bBarSeq N))
          atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx' hG hAx
  have hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U := contr_of_lt' hℓ0 hℓα W
  have hκ' := (densityDecayCondition_iff κ).mp hκ
  set d := α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel
  set C₀ := max (ℓ_U * M / d) (ℓ_θ / d)
  set C₁ := M + graphonLargestEigenvalue W.toSymmKernel * C₀
  set C_int := 2 * L_U * (C₀ + C₁ + 1)
  set C_grid : ℝ := Real.sqrt (L_θ ^ 2 + 4 * (K_θ : ℝ) * θMax ^ 2)
  have hC_int_nn : 0 ≤ C_int :=
    cInt_nonneg (ℓ_θ := ℓ_θ) hℓ0 hM
      ((isJointlyLipschitzUtilityOnBalls_iff M (2 * M) U L_U).mp hLip).1 hcontr
  refine ⟨?_, ?_⟩
  · let C : ℝ := C_int * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 12 + 1 + C_grid) + 1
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
    let Bw := {ω : SampleOmega N | avellaRho L K N δ < ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
    let Bs := {ω : SampleOmega N |
      Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / (δ / 2)) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖(κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω - sampledWeightedGraph W ω‖}
    let Br := {ω : SampleOmega N | ∃ i : Fin N,
      2 < (N : ℝ)⁻¹ * ∑ j : Fin N, |((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) i j|}
    have hcompl_ge : 1 - 2 * δ ≤ (sampleMeasure N).real (Bw ∪ (Bs ∪ Br))ᶜ := by
      have h1 := measureReal_union_le (μ := sampleMeasure N) Bw (Bs ∪ Br)
      have h2 := measureReal_union_le (μ := sampleMeasure N) Bs Br
      have hw : (sampleMeasure N).real Bw ≤ δ := lemma_avella_weighted_bad_le W hLipW hδ0 hδ1 hKd
      have hs : (sampleMeasure N).real Bs ≤ δ / 2 := probReal_simpleGraph_sub_weighted_bad_le W
        hκN.1 hκN.2 hδh0 hδh1 (le_trans (le_max_right _ _) hN) hsmall_half
      have hr : (sampleMeasure N).real Br ≤ δ / 2 :=
        probReal_simpleGraph_rowSum_bad_le W hκN.1 hκN.2 hδ0 hsmall_row
      linarith [one_sub_le_measureReal_compl (sampleMeasure N) (Bw ∪ (Bs ∪ Br))]
    refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
    have h1 : ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ :=
      not_lt.mp fun h ↦ hω (Or.inl h)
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
    have hlam_lt := simpleGraph_eigenvalue_lt_of_bernstein W hκN.1 hℓ0 ω h2 hcontr_N
    refine ⟨fun θHatN ↦ cor_ne_network_of_nonneg hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (θN N + θHatN) _ hGsym hGnn hlam_lt, fun bBarN hbBarN ↦ ?_⟩
    have hsub := intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
      W θ hcontr θBar hopt f ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym hrow
      (θN N) bBarN hbBarN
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
    have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one' hδ0 hδ1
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
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hgrid := norm_sampled_sub_le_rpow_neg_half (N := N) hf_ae hf_bdd hf_lip
    have hdom := inv_sqrt_le_log_div_rpow_quarter (N := N) hδ0 hδ1
    set m : ℝ := max (max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
      ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ))) ‖θ - stepProfile (θN N)‖
    have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
    have hle1 : (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ m :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hle2 : (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) ≤ m :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hle3 : ‖θ - stepProfile (θN N)‖ ≤ m := le_max_right _ _
    have hle4 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ m := hdom.trans hle1
    have hsum : ‖kernelIntegralCLM (W.toSymmKernel -
          stepKernel ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) hGsym)‖ +
        ‖θ - stepProfile (θN N)‖ + ‖stepProfile (sampledIntervention N f) - θBar‖ ≤
        (4 * Real.sqrt (L ^ 2 + (K : ℝ)) + Real.sqrt 12 + 1 + C_grid) * m := by
      have ha : 4 * Real.sqrt (L ^ 2 + (K : ℝ)) *
          (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤
          4 * Real.sqrt (L ^ 2 + (K : ℝ)) * m := by gcongr
      have hb : Real.sqrt 12 * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 12 * m := by gcongr
      have hc : C_grid * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_grid * m := by gcongr
      linarith
    exact (hsub.2.trans (mul_le_mul_of_nonneg_left hsum hC_int_nn)).trans
      (by dsimp only [C]; nlinarith)
  · filter_upwards [ae_tendsto_opNorm_sub_seqSimpleGraph W hLipW hℓ0 hℓα hκ,
        ae_eventually_rowSum_le_two W hκ] with ω' ⟨hlam_ev, hop_tend⟩ hrow_ev
    refine ⟨?_, fun bBarSeq hseq ↦ ?_⟩
    · filter_upwards [hlam_ev] with k hk θHatN
      have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
      have hGnn : ∀ i j, 0 ≤ ((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') i j :=
        fun i j ↦ mul_nonneg (inv_nonneg.mpr (hκ'.1 (k + 1)).1.le)
          (seqSimpleGraphMatrix_mem_Icc W (k + 1) (κ (k + 1)) ω' i j).1
      exact cor_ne_network_of_nonneg hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0)
        (θN (k + 1) + θHatN) _ hGsym hGnn hk
    · have hrhs : Tendsto (fun k : ℕ ↦ C_int * (‖graphonOp (W.toSymmKernel -
          (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω'))‖ +
          ‖θ - stepProfile (θN (k + 1))‖ +
          ‖stepProfile (sampledIntervention (k + 1) f) - θBar‖)) atTop (𝓝 0) := by
        have hgrid_tend := norm_sampled_sub_tendsto_zero hf_ae hf_bdd hf_lip
        simpa only [add_zero,
          mul_zero] using ((hop_tend.add hθ_conv).add hgrid_tend).const_mul C_int
      refine squeeze_zero' ?_ ?_ hrhs
      · filter_upwards [hseq, hrow_ev] with k hk hrowk
        have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
        exact (intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
          W θ hcontr θBar hopt f _ hGsym hrowk (θN (k + 1)) (bBarSeq k) hk).1
      · filter_upwards [hseq, hrow_ev] with k hk hrowk
        have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
        have hstep_eq : stepKernel ((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            hGsym = (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
              (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') := by
          rw [stepKernel_def, stepKernel_def, symmKernelOfSymmMatrix_smul]
        simpa only [graphonOp_def, hstep_eq] using
          (intervention_suboptimality_le_of_opNorm_kernel hU hG hAx (by norm_num) hLip
            W θ hcontr θBar hopt f _ hGsym hrowk (θN (k + 1)) (bBarSeq k) hk).2

end SparseRemark

end Papers.arxiv_2507_00561

end
