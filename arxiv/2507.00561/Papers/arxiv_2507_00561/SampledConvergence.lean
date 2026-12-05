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

public import Papers.arxiv_2507_00561.SampledAvella

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.LiminfLimsup

/-!
# Sampled Network Game Convergence: Lemma 5.6 and Theorem 2.20

This module formalizes Lemma 5.6 (`lemma:aux-eigenvalues`) and Theorem 2.20
(`thm:convergence-sampled`, `eq:sampled-convergence-1`, `eq:sampled-convergence-2`) from Sections 2
and 5 of Neuman and Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`),
completely under standard Lean axioms without `sorry`:

1. **Sampled simple-graph largest-eigenvalue contraction (Lemma 5.6, `lemma:aux-eigenvalues`)**:
   `probReal_simpleGraph_contraction_bad_le` and `lemma_aux_eigenvalues` in both graphon-operator
   and matrix-eigenvalue formulations.
2. **Sampled network game convergence (Theorem 2.20, `thm:convergence-sampled`)**: deterministic
   unique weighted equilibria, high-probability convergence rates with uniform-in-`δ` constants
   (`probReal_weighted_ne_rate_avellaRho`, `probReal_simple_ne_rate_avellaRhoPrime`),
   Borel–Cantelli almost-sure operator-norm and equilibrium convergence on
   `(SeqSampleOmega, seqSampleMeasure)`, and `thm_convergence_sampled`.
3. **Non-vacuity witness**: `witness_thm_convergence_sampled` on `ActionSpace boolConstFiltration
   boolUniformMeasure 1` with a non-constant two-block Lipschitz graphon, genuinely decaying
   density sequence `κ_N = (N + 1)^(-1/2)`, and non-constant heterogeneity profile.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal Matrix.Norms.L2Operator Topology unitInterval

/-! ### 3. Lemma 5.6 (`lemma:aux-eigenvalues`) -/

private lemma graphonLargestEigenvalue_smul_stepKernel_eq {N : ℕ} [NeZero N] {κ : ℝ} (hκ0 : 0 < κ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (hG_nn : ∀ i j, 0 ≤ G i j) :
    graphonLargestEigenvalue (κ⁻¹ • stepKernel G hG) =
      (N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr (hG.smul κ⁻¹)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ∧
    graphonLargestEigenvalue (κ⁻¹ • stepKernel G hG) =
      (κ * (N : ℝ))⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  refine ⟨?_, ?_⟩
  · rw [graphonLargestEigenvalue_def, stepKernel_def, ← symmKernelOfSymmMatrix_smul]
    exact kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg (κ⁻¹ • G) (hG.smul κ⁻¹)
      fun i j ↦ mul_nonneg (inv_nonneg.mpr hκ0.le) (hG_nn i j)
  · rw [graphonLargestEigenvalue_def,
      kernelLargestEigenvalue_eq_norm_of_nonneg _ (fun x y ↦ by
        rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, stepKernel_def,
          symmKernelOfSymmMatrix_apply]
        exact mul_nonneg (inv_nonneg.mpr hκ0.le) (hG_nn _ _)),
      kernelIntegralCLM_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ0.le),
      ← kernelLargestEigenvalue_eq_norm_of_nonneg _ (fun x y ↦ by
        rw [stepKernel_def, symmKernelOfSymmMatrix_apply]; exact hG_nn _ _),
      stepKernel_def, kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg G hG hG_nn,
      ← mul_assoc, ← mul_inv_rev, mul_comm (N : ℝ) κ]

private lemma graphonLargestEigenvalue_simpleGraph_le (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ : ℝ} (hκ0 : 0 < κ) (ω : SampleOmega N) :
    graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) ≤
      1 + (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ := by
  have hnn : ∀ x y : unitInterval,
      0 ≤ (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) x y := fun x y ↦ by
    rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, stepKernel_def,
      symmKernelOfSymmMatrix_apply]
    exact mul_nonneg (inv_nonneg.mpr hκ0.le) (sampledSimpleGraphMatrix_mem_Icc W κ ω _ _).1
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_eq_norm_of_nonneg _ hnn]
  have hsplit : kernelIntegralCLM (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) =
      kernelIntegralCLM ((stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) +
      kernelIntegralCLM (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
          (isSymm_sampledSimpleGraphMatrix W κ ω) -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) := by
    rw [← kernelIntegralCLM_add]; congr 1; ext x y; simp
  rw [hsplit]
  have h1 := norm_kernelIntegralCLM_graphon_le_one
    (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω))
  have h2 := opNorm_simple_sub_weighted_eq W κ ω
  rw [graphonOp_def] at h2
  exact (norm_add_le _ _).trans (by linarith)

/-- Fixed-`N` bad-event bound for the simple-graph largest-eigenvalue contraction condition
(`lemma:aux-eigenvalues`), reusable across `thm_convergence_sampled` and sampled interventions. -/
theorem probReal_simpleGraph_contraction_bad_le (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ δ α_U ℓ_U : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64)
    (hℓ0 : 0 ≤ ℓ_U)
    (hcontr_N : ℓ_U * (1 + Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))) < α_U) :
    (sampleMeasure N).real
      {ω | α_U ≤ ℓ_U * graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))} ≤ δ := by
  have hsub : {ω : SampleOmega N |
      α_U ≤ ℓ_U * graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))} ⊆
      {ω : SampleOmega N | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖} := by
    intro ω hω; by_contra hnot
    have hle : (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ ≤
        Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) := not_lt.mp hnot
    have hlam : graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) ≤
        1 + Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) :=
      (graphonLargestEigenvalue_simpleGraph_le W hκ0 ω).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hlam hℓ0, show α_U ≤ _ from hω]
  exact (measureReal_mono hsub).trans
    (probReal_simpleGraph_sub_weighted_bad_le W hκ0 hκ1 hδ0 hδ1 hN hsmall)

private lemma simpleGraph_eigenvalues_lt_of_bernstein (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ r α_U ℓ_U : ℝ} (hκ0 : 0 < κ) (hℓ0 : 0 ≤ ℓ_U) (ω : SampleOmega N)
    (hle : (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ ≤ r)
    (hcontr : ℓ_U * (1 + r) < α_U) :
    ℓ_U * graphonLargestEigenvalue (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
      (isSymm_sampledSimpleGraphMatrix W κ ω)) < α_U ∧
    ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_sampledSimpleGraphMatrix W κ ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
        α_U * (κ * (N : ℝ)) ∧
    ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_sampledSimpleGraphMatrix W κ ω).smul κ⁻¹)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ < α_U * (N : ℝ) := by
  have hlam_lt : ℓ_U * graphonLargestEigenvalue (κ⁻¹ • stepKernel
      (sampledSimpleGraphMatrix W κ ω) (isSymm_sampledSimpleGraphMatrix W κ ω)) < α_U :=
    (mul_le_mul_of_nonneg_left ((graphonLargestEigenvalue_simpleGraph_le W hκ0 ω).trans
      (by linarith)) hℓ0).trans_lt hcontr
  obtain ⟨heq1, heq2⟩ := graphonLargestEigenvalue_smul_stepKernel_eq hκ0
    (sampledSimpleGraphMatrix W κ ω) (isSymm_sampledSimpleGraphMatrix W κ ω)
    fun i j ↦ (sampledSimpleGraphMatrix_mem_Icc W κ ω i j).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨hlam_lt, ?_, ?_⟩
  · rw [heq2, ← mul_assoc, mul_comm ℓ_U (κ * (N : ℝ))⁻¹, mul_assoc,
      inv_mul_lt_iff₀ (mul_pos hκ0 hNpos)] at hlam_lt; linarith
  · rw [heq1, ← mul_assoc, mul_comm ℓ_U (N : ℝ)⁻¹, mul_assoc, inv_mul_lt_iff₀ hNpos] at hlam_lt
    linarith

/-- **Lemma 5.6 (`lemma:aux-eigenvalues`)**: under `0 ≤ ℓ_U < α_U` and `DensityDecayCondition κ`,
for every `0 < δ < exp (-1)` there exists `N_δ ≥ 1` such that for all `N ≥ N_δ`, the contraction
condition `ℓ_U * λ₁(κ_N⁻¹ G_s^N(W)) < α_U * N` holds with probability at least `1 - 2 * δ`
(in fact bad-event measure `≤ δ`). -/
theorem lemma_aux_eigenvalues (W : GraphonSpace) {α_U ℓ_U δ : ℝ}
    (hℓ0 : 0 ≤ ℓ_U) (hℓα : ℓ_U < α_U) {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
      (sampleMeasure N).real
        {ω | α_U ≤ ℓ_U * graphonLargestEigenvalue
          ((κ N)⁻¹ • stepKernel (sampledSimpleGraphMatrix W (κ N) ω)
            (isSymm_sampledSimpleGraphMatrix W (κ N) ω))} ≤ δ ∧
      1 - 2 * δ ≤ (sampleMeasure N).real
        {ω | ℓ_U * graphonLargestEigenvalue
            ((κ N)⁻¹ • stepKernel (sampledSimpleGraphMatrix W (κ N) ω)
              (isSymm_sampledSimpleGraphMatrix W (κ N) ω)) < α_U ∧
          ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_sampledSimpleGraphMatrix W (κ N) ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
              α_U * (κ N * (N : ℝ)) ∧
          ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
            ((isSymm_sampledSimpleGraphMatrix W (κ N) ω).smul (κ N)⁻¹)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩ < α_U * (N : ℝ)} := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    ((tendsto_log_two_div_density hκ hδ0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le
  have htContr : Tendsto (fun N : ℕ ↦
      ℓ_U * (1 + Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))))
      atTop (𝓝 ℓ_U) := by
    simpa only [add_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_simple_bernstein_rate hκ hδ0)).const_mul ℓ_U
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htContr.eventually (gt_mem_nhds hℓα))
  refine ⟨max (max M₁ M₂) 2, by omega, fun N _ hN ↦ ?_⟩
  have hκN := ((densityDecayCondition_iff κ).mp hκ).1 N
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hsmallN := hM₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hcontrN := hM₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  refine ⟨probReal_simpleGraph_contraction_bad_le W hκN.1 hκN.2 hδ0 hδ1 hN2 hsmallN hℓ0 hcontrN, ?_⟩
  let Bs := {ω : SampleOmega N | Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
    (N : ℝ)⁻¹ * ‖(κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω - sampledWeightedGraph W ω‖}
  have h1 : 1 - δ ≤ (sampleMeasure N).real Bsᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_simpleBernsteinBad W (κ N) _)]
    linarith [probReal_simpleGraph_sub_weighted_bad_le W hκN.1 hκN.2 hδ0 hδ1 hN2 hsmallN]
  exact (by linarith : 1 - 2 * δ ≤ 1 - δ).trans
    (h1.trans (measureReal_mono fun ω hω ↦
      simpleGraph_eigenvalues_lt_of_bernstein W hκN.1 hℓ0 ω (not_lt.mp hω) hcontrN))

/-! ### 4. Explicit sampled equilibrium bounds -/

section SampledEquilibriumRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma contr_of_lt {α_U ℓ_U : ℝ} (hℓ0 : 0 ≤ ℓ_U) (hℓα : ℓ_U < α_U) (W : GraphonSpace) :
    ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ < α_U :=
  (mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_graphon_le_one W) hℓ0).trans_lt (by linarith)

omit [CompleteSpace H] in
private lemma nonneg_of_assumptionAx {S₀ : Set H} {U : H → H → H → ℝ} {M : ℝ}
    (hG : AssumptionGraphon (fun _ ↦ S₀) U) (hAx : AssumptionAx (fun _ ↦ S₀) M) : 0 ≤ M := by
  obtain ⟨v, hv⟩ := (((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0).1
  exact (norm_nonneg v).trans
    (mem_boundedActionBall_iff.mp (((assumptionAx_iff (fun _ ↦ S₀) M).mp hAx) 0 hv))

/-- Fixed-`N` explicit `avellaRho`-based equilibrium approximation rate for weighted sampled graphs
(`eq:convergence-weighted`), reusable in sampled intervention analysis. -/
theorem probReal_weighted_ne_rate_avellaRho {S₀ : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ M L δ : ℝ} {K N : ℕ} [NeZero N]
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (W : GraphonSpace)
    (hLip : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ aBar : Lp H 2 (volume : Measure unitInterval))
    (haBar : IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar)
    (θN : Fin N → H) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
    (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1) :
    1 - δ ≤ (sampleMeasure N).real
      {ω | ∀ aBarN : Fin N → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U θN (sampledWeightedGraph W ω) aBarN →
          ‖aBar - stepProfile aBarN‖ ≤
            (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹ *
              (ℓ_U * M * avellaRho L K N δ + ℓ_θ * ‖θ - stepProfile θN‖)} := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx hG hAx
  have hcontr : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ < α_U := contr_of_lt hℓ0 hℓα W
  refine (lemma_avella_weighted W hLip hδ0 hδ1 hKd).trans
    (measureReal_mono fun ω hω aBarN haBarN ↦ ?_)
  have hne : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile θN)
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel (stepProfile aBarN) := by
    rw [stepGraphon_sampledWeightedGraph_toSymmKernel]
    exact (prop_correspondence (fun _ ↦ S₀) U θN (sampledWeightedGraph W ω)
      (isSymm_sampledWeightedGraph W ω) aBarN).mp haBarN
  have hcont := prop_continuity_kernel (fun _ ↦ hS0.2.1) hU hAx hcontr haBar hne
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
  have hden : 0 < α_U - ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ := sub_pos.mpr hcontr
  have hω' : ‖kernelIntegralCLM (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ := hω
  exact hcont.trans (by gcongr)

/-- Fixed-`N` explicit `avellaRhoPrime`-based unique existence and equilibrium approximation rate
for rescaled simple sampled graphs (`eq:convergence-sampled`), reusable in sampled intervention
analysis. -/
theorem probReal_simple_ne_rate_avellaRhoPrime {S₀ : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ M L κ δ : ℝ} {K N : ℕ} [NeZero N]
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (W : GraphonSpace)
    (hLip : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ aBar : Lp H 2 (volume : Measure unitInterval))
    (haBar : IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar)
    (θN : Fin N → H) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64)
    (hcontr_N : ℓ_U * (1 + Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))) < α_U) :
    1 - 2 * δ ≤ (sampleMeasure N).real
      {ω | (∃! bBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U θN
            (κ⁻¹ • sampledSimpleGraphMatrix W κ ω) bBarN) ∧
        ∀ bBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U θN
            (κ⁻¹ • sampledSimpleGraphMatrix W κ ω) bBarN →
            ‖aBar - stepProfile bBarN‖ ≤
              (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹ *
                (ℓ_U * M * avellaRhoPrime L K N κ δ + ℓ_θ * ‖θ - stepProfile θN‖)} := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, _, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hSnet : AssumptionNetwork (fun _ : Fin N ↦ S₀) := (assumptionNetwork_iff _).mpr fun _ ↦ hS0
  have hM : 0 ≤ M := nonneg_of_assumptionAx hG hAx
  have hcontr : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ < α_U := contr_of_lt hℓ0 hℓα W
  let Bw := {ω : SampleOmega N | avellaRho L K N δ < ‖graphonOp (W.toSymmKernel -
    (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
  let Bs := {ω : SampleOmega N | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
    (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖}
  have hbad_le : (sampleMeasure N).real (Bw ∪ Bs) ≤ 2 * δ :=
    (measureReal_union_le _ _).trans <| by
      linarith [lemma_avella_weighted_bad_le W hLip hδ0 hδ1 hKd,
        probReal_simpleGraph_sub_weighted_bad_le W hκ0 hκ1 hδ0 hδ1 hN hsmall]
  have hcompl_ge : 1 - 2 * δ ≤ (sampleMeasure N).real (Bw ∪ Bs)ᶜ := by
    rw [probReal_compl_eq_one_sub
      ((measurableSet_weightedBad W _).union (measurableSet_simpleBernsteinBad W κ _))]; linarith
  refine hcompl_ge.trans (measureReal_mono fun ω hω ↦ ?_)
  have h1 : ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ :=
    not_lt.mp fun h ↦ hω (Or.inl h)
  have h2 : (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ ≤
      Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) :=
    not_lt.mp fun h ↦ hω (Or.inr h)
  have hGsym : (κ⁻¹ • sampledSimpleGraphMatrix W κ ω).IsSymm :=
    (isSymm_sampledSimpleGraphMatrix W κ ω).smul κ⁻¹
  have hGnn : ∀ i j, 0 ≤ (κ⁻¹ • sampledSimpleGraphMatrix W κ ω) i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hκ0.le) (sampledSimpleGraphMatrix_mem_Icc W κ ω i j).1
  have hlam_lt := (simpleGraph_eigenvalues_lt_of_bernstein W hκ0 hℓ0 ω h2 hcontr_N).2.2
  refine ⟨cor_ne_network_of_nonneg hU hSnet θN _ hGsym hGnn hlam_lt, fun bBarN hbBarN ↦ ?_⟩
  have hne : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile θN)
      (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) (stepProfile bBarN) := by
    rw [stepKernel_def, ← symmKernelOfSymmMatrix_smul, ← stepKernel_def]
    exact (prop_correspondence (fun _ ↦ S₀) U θN _ hGsym bBarN).mp hbBarN
  have hcont := prop_continuity_kernel (fun _ ↦ hS0.2.1) hU hAx hcontr haBar hne
  have hop_le : ‖kernelIntegralCLM (W.toSymmKernel -
      κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤ avellaRhoPrime L K N κ δ := by
    rw [← graphonOp_def,
      avellaRhoPrime_def]; exact (opNorm_W_sub_simple_le W κ ω).trans (by linarith)
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
  have hden : 0 < α_U - ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ := sub_pos.mpr hcontr
  exact hcont.trans (by gcongr)

end SampledEquilibriumRates

/-! ### 5. Borel–Cantelli almost-sure operator-norm convergence on `SeqSampleOmega` -/

section BorelCantelli

private lemma bcDelta_pos (k : ℕ) : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity

private lemma bcDelta_lt_exp_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ < Real.exp (-1) := by
  have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
  rw [Real.exp_neg]
  have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact inv_strictAnti₀ (Real.exp_pos 1) (lt_of_lt_of_le he4 (by nlinarith))

private lemma summable_bcDelta : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun k ↦ by simp [one_div]

private lemma tendsto_avellaDN_bcDelta :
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
  exact avellaDN_le_four_mul_sqrt (bcDelta_pos k) (bcDelta_lt_exp_neg_one hk)

private lemma tendsto_avellaRho_bcDelta (L : ℝ) (K : ℕ) :
    Tendsto (fun k : ℕ ↦ avellaRho L K (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
  have hd := tendsto_avellaDN_bcDelta
  have hinner : Tendsto (fun k : ℕ ↦
      (L ^ 2 - (K : ℝ) ^ 2) * (avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ^ 2 +
        (K : ℝ) * avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul (L ^ 2 - (K : ℝ) ^ 2)).add (hd.const_mul (K : ℝ))
  simpa only [avellaRho_def, Real.sqrt_zero, mul_zero] using (hinner.sqrt).const_mul (2 : ℝ)

private lemma tendsto_simpleLog_bcDelta {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ) :
    Tendsto (fun k : ℕ ↦
      Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) /
        (κ (k + 1) * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hκ' := (densityDecayCondition_iff κ).mp hκ
  have h4 : Tendsto (fun k : ℕ ↦
      4 * (Real.log ((k + 1 : ℕ) : ℝ) / (κ (k + 1) * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hκ'.2.comp (tendsto_add_atTop_nat 1)).const_mul (4 : ℝ)
  refine squeeze_zero' ?_ ?_ h4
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
    rw [hlog_eq, mul_div_assoc', div_le_div_iff₀ hden hden]; nlinarith

private lemma ae_eventually_not_mem_of_tsum_le {E : ℕ → Set SeqSampleOmega}
    {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ k : ℕ, seqSampleMeasure (E k) ≤ ENNReal.ofReal (c * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :
    ∀ᵐ ω' ∂seqSampleMeasure, ∀ᶠ k : ℕ in atTop, ω' ∉ E k := by
  have hsum : (∑' k : ℕ, seqSampleMeasure (E k)) ≠ ⊤ := by
    have hfin : (∑' k : ℕ, ENNReal.ofReal (c * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hc (bcDelta_pos k).le)
        (summable_bcDelta.mul_left c)]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hE).trans_lt hfin).ne
  rw [ae_iff]
  have hset : {ω' : SeqSampleOmega | ¬ ∀ᶠ k : ℕ in atTop, ω' ∉ E k} = limsup E atTop := by
    ext ω'; simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_not,
      Filter.mem_limsup_iff_frequently_mem]
  rw [hset]; exact MeasureTheory.measure_limsup_atTop_eq_zero hsum

/-- Symmetry of the sequence weighted sampled graph `seqWeightedGraph W N ω'`. -/
theorem isSymm_seqWeightedGraph (W : GraphonSpace) (N : ℕ) (ω' : SeqSampleOmega) :
    (seqWeightedGraph W N ω').IsSymm := by
  rw [seqWeightedGraph_def]; exact isSymm_sampledWeightedGraph W (ω' N)

/-- Entrywise `[0, 1]` bounds for `seqWeightedGraph W N ω'`. -/
theorem seqWeightedGraph_mem_Icc (W : GraphonSpace) (N : ℕ) (ω' : SeqSampleOmega) (i j : Fin N) :
    seqWeightedGraph W N ω' i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [seqWeightedGraph_def]; exact sampledWeightedGraph_mem_Icc W (ω' N) i j

/-- Symmetry of the sequence simple sampled graph matrix `seqSimpleGraphMatrix W N κ ω'`. -/
theorem isSymm_seqSimpleGraphMatrix (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega) :
    (seqSimpleGraphMatrix W N κ ω').IsSymm := by
  rw [seqSimpleGraphMatrix_def]; exact isSymm_sampledSimpleGraphMatrix W κ (ω' N)

/-- Entrywise `[0, 1]` bounds for `seqSimpleGraphMatrix W N κ ω'`. -/
theorem seqSimpleGraphMatrix_mem_Icc (W : GraphonSpace) (N : ℕ) (κ : ℝ) (ω' : SeqSampleOmega)
    (i j : Fin N) : seqSimpleGraphMatrix W N κ ω' i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [seqSimpleGraphMatrix_def]; exact sampledSimpleGraphMatrix_mem_Icc W κ (ω' N) i j

/-- Almost-sure $L^2$ operator-norm convergence of the weighted sampled graphs on
`(SeqSampleOmega, seqSampleMeasure)`. -/
theorem ae_tendsto_opNorm_sub_seqWeightedGraph (W : GraphonSpace) {L : ℝ} {K : ℕ}
    (hLip : AssumptionLipschitzGraphon L K W) :
    ∀ᵐ ω' ∂seqSampleMeasure,
      Tendsto (fun k : ℕ ↦
        ‖graphonOp (W.toSymmKernel -
          (stepGraphon (seqWeightedGraph W (k + 1) ω')
            (isSymm_seqWeightedGraph W (k + 1) ω')
            (seqWeightedGraph_mem_Icc W (k + 1) ω')).toSymmKernel)‖)
        atTop (𝓝 0) := by
  have htKd : Tendsto (fun k : ℕ ↦
      2 * (K : ℝ) * avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_avellaDN_bcDelta.const_mul (2 * (K : ℝ))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  set M₀ : ℕ := max K₀ 1
  let B : (k : ℕ) → Set (SampleOmega (k + 1)) := fun k ↦
    {ω | avellaRho L K (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) <
      ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
  let E : ℕ → Set SeqSampleOmega := fun k ↦ if M₀ ≤ k then Function.eval (k + 1) ⁻¹' (B k) else ∅
  have hE_le : ∀ k : ℕ,
      seqSampleMeasure (E k) ≤ ENNReal.ofReal (1 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun k ↦ by
    by_cases hk : M₀ ≤ k
    · simp only [E, hk, ↓reduceIte, one_mul]
      rw [(measurePreserving_eval_seqSampleMeasure (k + 1)).measure_preimage
        (measurableSet_weightedBad W _).nullMeasurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure (k + 1)) (B k))]
      exact ENNReal.ofReal_le_ofReal (lemma_avella_weighted_bad_le W hLip (bcDelta_pos k)
        (bcDelta_lt_exp_neg_one (le_trans (le_max_right _ _) hk))
        (hK₀ k (le_trans (le_max_left _ _) hk)))
    · simp [E, hk]
  filter_upwards [ae_eventually_not_mem_of_tsum_le zero_le_one hE_le] with ω' hω'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_avellaRho_bcDelta L K)
  filter_upwards [hω', eventually_ge_atTop M₀] with k hk_not hk_ge
  simp only [E, hk_ge, ↓reduceIte, Set.mem_preimage, B, Set.mem_ofPred_eq, not_lt] at hk_not
  simpa only [seqWeightedGraph_def] using hk_not

/-- Almost-sure $L^2$ operator-norm convergence and eventual largest-eigenvalue contraction for
rescaled simple sampled graphs on `(SeqSampleOmega, seqSampleMeasure)`. -/
theorem ae_tendsto_opNorm_sub_seqSimpleGraph (W : GraphonSpace) {L α_U ℓ_U : ℝ} {K : ℕ}
    (hLip : AssumptionLipschitzGraphon L K W)
    (hℓ0 : 0 ≤ ℓ_U) (hℓα : ℓ_U < α_U) {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ) :
    ∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ k : ℕ in atTop,
        ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr
          ((isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul
            (κ (k + 1))⁻¹)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
          α_U * ((k + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun k : ℕ ↦
        ‖graphonOp (W.toSymmKernel -
          (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω'))‖)
        atTop (𝓝 0) := by
  have hκ' := (densityDecayCondition_iff κ).mp hκ
  have hlog := tendsto_simpleLog_bcDelta hκ
  have hrate_tend : Tendsto (fun k : ℕ ↦ Real.sqrt (4 * (κ (k + 1))⁻¹ *
      Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ ↦ 4 * (κ (k + 1))⁻¹ *
        Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (by simpa only [mul_zero] using hlog.const_mul (4 : ℝ))
      filter_upwards with k
      have hκ0 : 0 < κ (k + 1) := (hκ'.1 (k + 1)).1
      have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      field_simp [hκ0.ne', hNpos.ne']
    simpa only [Real.sqrt_zero] using h4.sqrt
  have htKd : Tendsto (fun k : ℕ ↦
      2 * (K : ℝ) * avellaDN (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_avellaDN_bcDelta.const_mul (2 * (K : ℝ))
  have htContr : Tendsto (fun k : ℕ ↦ ℓ_U * (1 + Real.sqrt (4 * (κ (k + 1))⁻¹ *
      Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ))))
      atTop (𝓝 ℓ_U) := by
    simpa only [add_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hrate_tend).const_mul ℓ_U
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp <|
    (htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp <|
    (hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (htContr.eventually (gt_mem_nhds hℓα))
  set M₀ : ℕ := max (max K₁ K₂) (max K₃ 1)
  let Bw : (k : ℕ) → Set (SampleOmega (k + 1)) := fun k ↦
    {ω | avellaRho L K (k + 1) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) <
      ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
  let Bs : (k : ℕ) → Set (SampleOmega (k + 1)) := fun k ↦
    {ω | Real.sqrt (4 * (κ (k + 1))⁻¹ *
        Real.log (2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) / ((k + 1 : ℕ) : ℝ)) <
      ((k + 1 : ℕ) : ℝ)⁻¹ *
        ‖(κ (k + 1))⁻¹ • sampledSimpleGraphMatrix W (κ (k + 1)) ω - sampledWeightedGraph W ω‖}
  let E : ℕ → Set SeqSampleOmega := fun k ↦
    if M₀ ≤ k then Function.eval (k + 1) ⁻¹' (Bw k ∪ Bs k) else ∅
  have hE_le : ∀ k : ℕ,
      seqSampleMeasure (E k) ≤ ENNReal.ofReal (2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun k ↦ by
    by_cases hk : M₀ ≤ k
    · simp only [E, hk, ↓reduceIte]
      rw [(measurePreserving_eval_seqSampleMeasure (k + 1)).measure_preimage
        ((measurableSet_weightedBad W _).union
          (measurableSet_simpleBernsteinBad W (κ (k + 1)) _)).nullMeasurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure (k + 1)) (Bw k ∪ Bs k))]
      refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
      have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      have hκk := hκ'.1 (k + 1)
      have hle1 := lemma_avella_weighted_bad_le W hLip (bcDelta_pos k) (bcDelta_lt_exp_neg_one hk1)
        (hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk))
      have hle2 := probReal_simpleGraph_sub_weighted_bad_le W hκk.1 hκk.2 (bcDelta_pos k)
        (bcDelta_lt_exp_neg_one hk1) (by omega)
        (hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk))
      linarith
    · simp [E, hk]
  have hrhoP_tend : Tendsto (fun k : ℕ ↦
      avellaRhoPrime L K (k + 1) (κ (k + 1)) ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [avellaRhoPrime_def, add_zero] using hrate_tend.add (tendsto_avellaRho_bcDelta L K)
  filter_upwards [ae_eventually_not_mem_of_tsum_le (by norm_num : (0 : ℝ) ≤ 2) hE_le] with ω' hω'
  refine ⟨?_, squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhoP_tend⟩
  · filter_upwards [hω', eventually_ge_atTop M₀] with k hk_not hk_ge
    simp only [E, hk_ge, ↓reduceIte, Set.mem_preimage] at hk_not
    have h2 : ((k + 1 : ℕ) : ℝ)⁻¹ *
        ‖(κ (k + 1))⁻¹ • sampledSimpleGraphMatrix W (κ (k + 1)) (ω' (k + 1)) -
          sampledWeightedGraph W (ω' (k + 1))‖ ≤ _ := not_lt.mp fun h ↦ hk_not (Or.inr h)
    have hlt := (simpleGraph_eigenvalues_lt_of_bernstein W (hκ'.1 (k + 1)).1 hℓ0 (ω' (k + 1)) h2
      (hK₃ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge))).2.2
    simpa only [seqSimpleGraphMatrix_def] using hlt
  · filter_upwards [hω', eventually_ge_atTop M₀] with k hk_not hk_ge
    simp only [E, hk_ge, ↓reduceIte, Set.mem_preimage] at hk_not
    have h1 : ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W (ω' (k + 1)))
          (isSymm_sampledWeightedGraph W (ω' (k + 1)))
          (sampledWeightedGraph_mem_Icc W (ω' (k + 1)))).toSymmKernel)‖ ≤ _ :=
      not_lt.mp fun h ↦ hk_not (Or.inl h)
    have h2 : ((k + 1 : ℕ) : ℝ)⁻¹ *
        ‖(κ (k + 1))⁻¹ • sampledSimpleGraphMatrix W (κ (k + 1)) (ω' (k + 1)) -
          sampledWeightedGraph W (ω' (k + 1))‖ ≤ _ := not_lt.mp fun h ↦ hk_not (Or.inr h)
    simp only [seqSimpleGraphMatrix_def, avellaRhoPrime_def]
    exact (opNorm_W_sub_simple_le W (κ (k + 1)) (ω' (k + 1))).trans (by linarith)

end BorelCantelli

/-! ### 6. Theorem 2.20 (`thm:convergence-sampled`, `eq:sampled-convergence-1`,
`eq:sampled-convergence-2`) -/

section TheoremConvergenceSampled

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 2.20 (`thm:convergence-sampled`, `eq:sampled-convergence-1`,
`eq:sampled-convergence-2`)**: existence, uniqueness, high-probability convergence rates with
uniform-in-`δ` constants, and almost-sure convergence of Nash equilibria of weighted (`P1`) and
rescaled simple (`P2`) sampled network games toward the unique graphon Nash equilibrium. -/
theorem thm_convergence_sampled {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M L : ℝ} {K : ℕ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M) (W : GraphonSpace)
    (hLip : AssumptionLipschitzGraphon L K W) (hℓα : ℓ_U < α_U)
    (θ aBar : Lp H 2 (volume : Measure unitInterval))
    (haBar : IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar)
    (κ : ℕ → ℝ) (hκ : DensityDecayCondition κ)
    (θN : (N : ℕ) → Fin N → H)
    (hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0)) :
    (∀ (N : ℕ) [NeZero N] (ω : SampleOmega N),
      ∃! aBarN : Fin N → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) aBarN) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        1 - δ ≤ (sampleMeasure N).real
          {ω | ∀ aBarN : Fin N → H,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) aBarN →
              ‖aBar - stepProfile aBarN‖ ≤
                C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                  ‖θ - stepProfile (θN N)‖}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure, ∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
      (∀ᶠ N in atTop,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
          (seqWeightedGraph W (N + 1) ω') (aBarSeq N)) →
      Tendsto (fun N : ℕ ↦ ‖aBar - stepProfile (aBarSeq N)‖) atTop (𝓝 0)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | (∃! bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N)
                ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN) ∧
            ∀ bBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N)
                ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN →
                ‖aBar - stepProfile bBarN‖ ≤
                  C * max (max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                    ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ)))
                    ‖θ - stepProfile (θN N)‖}) ∧
    (∀ᵐ ω' ∂seqSampleMeasure,
      (∀ᶠ N : ℕ in atTop, ∃! bBarN : Fin (N + 1) → H,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
          ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') bBarN) ∧
      ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') (bBarSeq N)) →
        Tendsto (fun N : ℕ ↦ ‖aBar - stepProfile (bBarSeq N)‖) atTop (𝓝 0)) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓ0, hℓθ, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := nonneg_of_assumptionAx hG hAx
  have hcontr : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ < α_U := contr_of_lt hℓ0 hℓα W
  have hden : 0 < α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm]
    exact sub_pos.mpr hcontr
  set invD : ℝ := (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹
  have hinvD : 0 < invD := inv_pos.mpr hden
  let C₁ : ℝ := invD * (ℓ_U * M * (4 * Real.sqrt (L ^ 2 + (K : ℝ))))
  let C₂ : ℝ := invD * (ℓ_U * M * Real.sqrt 8)
  let C₃ : ℝ := invD * ℓ_θ
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  have hC3 : 0 ≤ C₃ := by positivity
  refine ⟨?_, ⟨C₁ + C₃ + 1, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩, ?_,
    ⟨C₁ + C₂ + C₃ + 1, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩, ?_⟩
  · intro N _ ω
    exact (cor_ne_network hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0) (θN N)).2 hℓα
      (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)
  · have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
    refine ⟨max M₀ 1, le_max_right _ _, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    refine (probReal_weighted_ne_rate_avellaRho hU hG hAx W hLip hℓα θ aBar haBar
      (θN N) hδ0 hδ1 hKd).trans (measureReal_mono fun ω hω aBarN haBarN ↦ ?_)
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    set m : ℝ := max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) ‖θ - stepProfile (θN N)‖
    have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
    have hstep := (hω aBarN haBarN).trans (by gcongr : invD * (ℓ_U * M * avellaRho L K N δ +
      ℓ_θ * ‖θ - stepProfile (θN N)‖) ≤ invD * (ℓ_U * M * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) *
      (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) + ℓ_θ * ‖θ - stepProfile (θN N)‖))
    have hlin : invD * (ℓ_U * M * (4 * Real.sqrt (L ^ 2 + (K : ℝ)) *
        (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) + ℓ_θ * ‖θ - stepProfile (θN N)‖) =
        C₁ * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) + C₃ * ‖θ - stepProfile (θN N)‖ := by
      dsimp only [C₁, C₃]; ring
    nlinarith [le_max_left ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
      ‖θ - stepProfile (θN N)‖, le_max_right ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
      ‖θ - stepProfile (θN N)‖]
  · filter_upwards [ae_tendsto_opNorm_sub_seqWeightedGraph W hLip] with ω' hω' aBarSeq hseq
    have hrhs : Tendsto (fun k : ℕ ↦ invD * (ℓ_U * M * ‖graphonOp (W.toSymmKernel -
        (stepGraphon (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω')).toSymmKernel)‖ +
        ℓ_θ * ‖θ - stepProfile (θN (k + 1))‖)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hω'.const_mul (ℓ_U * M)).add (hθ_conv.const_mul ℓ_θ)).const_mul invD
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [hseq] with k hk
    have hne : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile (θN (k + 1)))
        (stepGraphon (seqWeightedGraph W (k + 1) ω') (isSymm_seqWeightedGraph W (k + 1) ω')
          (seqWeightedGraph_mem_Icc W (k + 1) ω')).toSymmKernel
        (stepProfile (aBarSeq k)) := by
      rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, ← stepKernel_def]
      exact (prop_correspondence (fun _ ↦ S₀) U (θN (k + 1)) (seqWeightedGraph W (k + 1) ω')
        (isSymm_seqWeightedGraph W (k + 1) ω') (aBarSeq k)).mp hk
    simpa only [invD, graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm,
      graphonOp_def] using prop_continuity_kernel (fun _ ↦ hS0.2.1) hU hAx hcontr haBar hne
  · have hκ' := (densityDecayCondition_iff κ).mp hκ
    have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
    have htContr : Tendsto (fun N : ℕ ↦
        ℓ_U * (1 + Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))))
        atTop (𝓝 ℓ_U) := by
      simpa only [add_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_simple_bernstein_rate hκ hδ0)).const_mul ℓ_U
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (((tendsto_avellaDN hδ0 hδ1).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      ((htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and <|
      (((tendsto_log_two_div_density hκ hδ0).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le).and <|
      (htContr.eventually (gt_mem_nhds hℓα))
    refine ⟨max M₀ 2, by omega, fun N _ hN ↦ ?_⟩
    obtain ⟨hd1, hKd, hsmall, hcontr_N⟩ := hM₀ N (le_trans (le_max_left _ _) hN)
    have hκN := hκ'.1 N
    refine (probReal_simple_ne_rate_avellaRhoPrime hU hG hAx W hLip hℓα θ aBar haBar
      (θN N) hκN.1 hκN.2 hδ0 hδ1 (le_trans (le_max_right _ _) hN) hKd hsmall hcontr_N).trans
      (measureReal_mono fun ω ⟨huniq, hrate⟩ ↦ ⟨huniq, fun bBarN hbBarN ↦ ?_⟩)
    have hrho := avellaRho_le_rpow_quarter (L := L) (K := K) (N := N) hδ0 hδ1 hd1
    have hsqrt := sqrt_simpleGraph_rate_le_rpow_half (N := N) hκN.1 hδ0 hδ1
    set m : ℝ := max (max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
      ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ))) ‖θ - stepProfile (θN N)‖
    have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
    have hle1 : (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) ≤ m :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hle2 : (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) ≤ m :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hle3 : ‖θ - stepProfile (θN N)‖ ≤ m := le_max_right _ _
    have hrhoP : avellaRhoPrime L K N (κ N) δ ≤
        Real.sqrt 8 * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) +
        4 * Real.sqrt (L ^ 2 + (K : ℝ)) * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [avellaRhoPrime_def]; linarith
    have hstep := (hrate bBarN hbBarN).trans (by gcongr : invD * (ℓ_U * M *
      avellaRhoPrime L K N (κ N) δ + ℓ_θ * ‖θ - stepProfile (θN N)‖) ≤ invD * (ℓ_U * M *
      (Real.sqrt 8 * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) +
        4 * Real.sqrt (L ^ 2 + (K : ℝ)) * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) +
      ℓ_θ * ‖θ - stepProfile (θN N)‖))
    have hlin : invD * (ℓ_U * M * (Real.sqrt 8 *
        (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) +
        4 * Real.sqrt (L ^ 2 + (K : ℝ)) * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) +
        ℓ_θ * ‖θ - stepProfile (θN N)‖) =
        C₁ * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) +
        C₂ * (Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ) +
        C₃ * ‖θ - stepProfile (θN N)‖ := by dsimp only [C₁, C₂, C₃]; ring
    nlinarith
  · filter_upwards [ae_tendsto_opNorm_sub_seqSimpleGraph W hLip hℓ0 hℓα hκ]
      with ω' ⟨hlam_ev, hop_tend⟩
    have hκ' := (densityDecayCondition_iff κ).mp hκ
    refine ⟨?_, fun bBarSeq hseq ↦ ?_⟩
    · filter_upwards [hlam_ev] with k hk
      have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
      have hGnn : ∀ i j, 0 ≤ ((κ (k + 1))⁻¹ • seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω') i j :=
        fun i j ↦ mul_nonneg (inv_nonneg.mpr (hκ'.1 (k + 1)).1.le)
          (seqSimpleGraphMatrix_mem_Icc W (k + 1) (κ (k + 1)) ω' i j).1
      exact cor_ne_network_of_nonneg hU ((assumptionNetwork_iff _).mpr fun _ ↦ hS0) (θN (k + 1)) _
        hGsym hGnn hk
    · have hrhs : Tendsto (fun k : ℕ ↦ invD * (ℓ_U * M * ‖graphonOp (W.toSymmKernel -
          (κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω'))‖ +
          ℓ_θ * ‖θ - stepProfile (θN (k + 1))‖)) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ((hop_tend.const_mul (ℓ_U * M)).add (hθ_conv.const_mul ℓ_θ)).const_mul invD
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
      filter_upwards [hseq] with k hk
      have hGsym := (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω').smul (κ (k + 1))⁻¹
      have hne : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile (θN (k + 1)))
          ((κ (k + 1))⁻¹ • stepKernel (seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω')
            (isSymm_seqSimpleGraphMatrix W (k + 1) (κ (k + 1)) ω'))
          (stepProfile (bBarSeq k)) := by
        rw [stepKernel_def, ← symmKernelOfSymmMatrix_smul, ← stepKernel_def]
        exact (prop_correspondence (fun _ ↦ S₀) U (θN (k + 1)) _ hGsym (bBarSeq k)).mp hk
      simpa only [invD, graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm,
        graphonOp_def] using prop_continuity_kernel (fun _ ↦ hS0.2.1) hU hAx hcontr haBar hne

end TheoremConvergenceSampled

/-! ### 7. Concrete non-vacuity witness -/

private lemma densityDecayCondition_inv_sqrt :
    DensityDecayCondition (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) ∧
      Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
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

/-- Non-vacuity witness for Theorem 2.20 (`thm_convergence_sampled`) on `ActionSpace
boolConstFiltration boolUniformMeasure 1` with a non-constant two-block blockwise-Lipschitz
graphon (`L = 1, K = 1`), genuinely decaying sparse density sequence `κ_N = (N + 1)^(-1/2) → 0`,
and non-constant heterogeneity profile `θ(x) = x • u` approximated by `θ_N(i) = (i / N) • u`. -/
theorem witness_thm_convergence_sampled :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 2
    let U : H → H → H → ℝ := lqUtility (1 / 2) (fun _ _ ↦ 0)
    let κ : ℕ → ℝ := fun N ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹
    ∃ (W : GraphonSpace) (θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1)
      (θN : (N : ℕ) → Fin N → H)
      (aBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1),
      Nontrivial H ∧ AssumptionU U 1 (1 / 2) 1 ∧ AssumptionGraphon (fun _ ↦ S₀) U ∧
      AssumptionAx (fun _ ↦ S₀) 2 ∧ AssumptionLipschitzGraphon 1 1 W ∧ W 0 0 ≠ W 1 1 ∧
      (1 / 2 : ℝ) < 1 ∧ DensityDecayCondition κ ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0) ∧
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar ∧
      (∀ (N : ℕ) [NeZero N] (ω : SampleOmega N),
        ∃! aBarN : Fin N → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) aBarN) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
          1 - δ ≤ (sampleMeasure N).real
            {ω | ∀ aBarN : Fin N → H,
              IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (sampledWeightedGraph W ω) aBarN →
                ‖aBar - stepProfile aBarN‖ ≤
                  C * max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                    ‖θ - stepProfile (θN N)‖}) ∧
      (∀ᵐ ω' ∂seqSampleMeasure, ∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
        (∀ᶠ N in atTop,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
            (seqWeightedGraph W (N + 1) ω') (aBarSeq N)) →
        Tendsto (fun N : ℕ ↦ ‖aBar - stepProfile (aBarSeq N)‖) atTop (𝓝 0)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
        ∃ N_δ : ℕ, 1 ≤ N_δ ∧ ∀ (N : ℕ) [NeZero N], N_δ ≤ N →
          1 - 2 * δ ≤ (sampleMeasure N).real
            {ω | (∃! bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N)
                  ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN) ∧
              ∀ bBarN : Fin N → H,
                IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N)
                  ((κ N)⁻¹ • sampledSimpleGraphMatrix W (κ N) ω) bBarN →
                  ‖aBar - stepProfile bBarN‖ ≤
                    C * max (max ((Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ))
                      ((Real.log ((N : ℝ) / δ) / (κ N * (N : ℝ))) ^ (1 / 2 : ℝ)))
                      ‖θ - stepProfile (θN N)‖}) ∧
      (∀ᵐ ω' ∂seqSampleMeasure,
        (∀ᶠ N : ℕ in atTop, ∃! bBarN : Fin (N + 1) → H,
          IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
            ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') bBarN) ∧
        ∀ bBarSeq : (N : ℕ) → Fin (N + 1) → H,
          (∀ᶠ N in atTop,
            IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1))
              ((κ (N + 1))⁻¹ • seqSimpleGraphMatrix W (N + 1) (κ (N + 1)) ω') (bBarSeq N)) →
          Tendsto (fun N : ℕ ↦ ‖aBar - stepProfile (bBarSeq N)‖) atTop (𝓝 0)) := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let κ : ℕ → ℝ := fun N ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹
  let W : GraphonSpace :=
    { toFun := fun x y ↦ if (x : ℝ) < 1 / 2 ∧
      (y : ℝ) < 1 / 2 then (1 + (x : ℝ) * (y : ℝ)) / 2 else 0
      meas' := Measurable.ite
        ((measurableSet_lt (continuous_subtype_val.measurable.comp measurable_fst)
          measurable_const).inter
          (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd)
            measurable_const))
        ((measurable_const.add ((continuous_subtype_val.measurable.comp measurable_fst).mul
          (continuous_subtype_val.measurable.comp measurable_snd))).div_const 2)
        measurable_const
      symm' := fun x y ↦ by simp only [and_comm, mul_comm (x : ℝ)]
      bdd' := ⟨1, fun x y ↦ by
        split_ifs
        · rw [abs_of_nonneg (by nlinarith [x.2.1, y.2.1])]; nlinarith [x.2.1, y.2.1, x.2.2, y.2.2]
        · norm_num⟩
      mem01' := fun x y ↦ by
        split_ifs
        · exact ⟨by nlinarith [x.2.1, y.2.1], by nlinarith [x.2.1, y.2.1, x.2.2, y.2.2]⟩
        · norm_num }
  have hLip : AssumptionLipschitzGraphon 1 1 W := by
    rw [assumptionLipschitzGraphon_iff, isBlockwiseLipschitzKernel_iff]
    refine ⟨_, isIntervalPartition_half, fun k l x hx x' hx' y hy y' hy' ↦ ?_⟩
    fin_cases k <;> fin_cases l
    · change (x : ℝ) < 1 / 2 at hx; change (x' : ℝ) < 1 / 2 at hx'
      change (y : ℝ) < 1 / 2 at hy; change (y' : ℝ) < 1 / 2 at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 + (x : ℝ) * (y : ℝ)) / 2 else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then (1 + (x' : ℝ) * (y' : ℝ)) / 2 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · have hrew : (1 + (x : ℝ) * (y : ℝ)) / 2 - (1 + (x' : ℝ) * (y' : ℝ)) / 2 =
            (((x : ℝ) - (x' : ℝ)) * (y : ℝ) + (x' : ℝ) * ((y : ℝ) - (y' : ℝ))) / 2 := by ring
        rw [hrew, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        have htri := abs_add_le (((x : ℝ) - (x' : ℝ)) * (y : ℝ))
          ((x' : ℝ) * ((y : ℝ) - (y' : ℝ)))
        rw [abs_mul, abs_mul, abs_of_nonneg y.2.1, abs_of_nonneg x'.2.1] at htri
        nlinarith [y.2.2, x'.2.2, abs_nonneg ((x : ℝ) - (x' : ℝ)),
          abs_nonneg ((y : ℝ) - (y' : ℝ))]
      · exact (h2 ⟨hx', hy'⟩).elim
      · exact (h1 ⟨hx, hy⟩).elim
      · exact (h1 ⟨hx, hy⟩).elim
    · change (x : ℝ) < 1 / 2 at hx; change (x' : ℝ) < 1 / 2 at hx'
      change 1 / 2 ≤ (y : ℝ) at hy; change 1 / 2 ≤ (y' : ℝ) at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 + (x : ℝ) * (y : ℝ)) / 2 else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then (1 + (x' : ℝ) * (y' : ℝ)) / 2 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · linarith [h1.2]
      · linarith [h1.2]
      · linarith [h3.2]
      · norm_num; positivity
    · change 1 / 2 ≤ (x : ℝ) at hx; change 1 / 2 ≤ (x' : ℝ) at hx'
      change (y : ℝ) < 1 / 2 at hy; change (y' : ℝ) < 1 / 2 at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 + (x : ℝ) * (y : ℝ)) / 2 else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then (1 + (x' : ℝ) * (y' : ℝ)) / 2 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · linarith [h1.1]
      · linarith [h1.1]
      · linarith [h3.1]
      · norm_num; positivity
    · change 1 / 2 ≤ (x : ℝ) at hx; change 1 / 2 ≤ (x' : ℝ) at hx'
      change 1 / 2 ≤ (y : ℝ) at hy; change 1 / 2 ≤ (y' : ℝ) at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 + (x : ℝ) * (y : ℝ)) / 2 else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then (1 + (x' : ℝ) * (y' : ℝ)) / 2 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · linarith [h1.1]
      · linarith [h1.1]
      · linarith [h3.1]
      · norm_num; positivity
  have hW_ne : W 0 0 ≠ W 1 1 := by
    change (if ((0 : unitInterval) : ℝ) < 1 / 2 ∧ ((0 : unitInterval) : ℝ) < 1 / 2
      then (1 + ((0 : unitInterval) : ℝ) * ((0 : unitInterval) : ℝ)) / 2 else 0) ≠
      (if ((1 : unitInterval) : ℝ) < 1 / 2 ∧ ((1 : unitInterval) : ℝ) < 1 / 2
        then (1 + ((1 : unitInterval) : ℝ) * ((1 : unitInterval) : ℝ)) / 2 else 0)
    norm_num
  let u : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
  let fθ : unitInterval → H := fun x ↦ (x : ℝ) • u
  have hfθ_mem : MemLp fθ 2 (volume : Measure unitInterval) :=
    MemLp.of_bound (continuous_subtype_val.smul continuous_const).aestronglyMeasurable ‖u‖
      (.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg x.2.1]
        exact (mul_le_mul_of_nonneg_right x.2.2 (norm_nonneg u)).trans_eq (one_mul _))
  let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 := hfθ_mem.toLp fθ
  let θN : (N : ℕ) → Fin N → H := fun N i ↦ ((i : ℝ) / (N : ℝ)) • u
  have hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ‖u‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 1))).mul_const ‖u‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards with N
    have hbound : ∀ᵐ x ∂(volume : Measure unitInterval),
        ‖(θ - stepProfile (θN (N + 1))) x‖ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ‖u‖ := by
      filter_upwards [Lp.coeFn_sub θ (stepProfile (θN (N + 1))), hfθ_mem.coeFn_toLp,
        coeFn_stepProfile (θN (N + 1))] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      dsimp only [fθ, θN]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, coe_cellFin]
      have hlo := cellIdx_div_le (N + 1) x
      have hhi := le_cellIdx_add_one_div (Nat.succ_pos N) x
      have habs : |(x : ℝ) - (cellIdx (N + 1) x : ℝ) / ((N + 1 : ℕ) : ℝ)| ≤
          ((N + 1 : ℕ) : ℝ)⁻¹ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hdiff : ((cellIdx (N + 1) x : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) -
            (cellIdx (N + 1) x : ℝ) / ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ)⁻¹ := by
          field_simp [hNpos.ne']; ring
        linarith
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg u)
    simpa [Measure.real, measure_univ, measureUnivNNReal] using
      MeasureTheory.Lp.norm_le_of_ae_bound (by positivity) hbound
  have hw := witness_assumptionU_graphon_ax (H := H)
  obtain ⟨hκ_dec, hκ_tend⟩ := densityDecayCondition_inv_sqrt
  obtain ⟨aBar, haBar, _⟩ := (thm_ne_homogeneous (nonempty_boundedActionBall (by norm_num))
    (isClosed_boundedActionBall 2) (convex_boundedActionBall 2) hw.1 θ).2 (by norm_num) W
  have hconv := thm_convergence_sampled hw.1 hw.2.1 hw.2.2 W hLip (by norm_num)
    θ aBar haBar κ hκ_dec θN hθ_conv
  exact ⟨W, θ, θN, aBar, nontrivial_actionSpace_bool, hw.1, hw.2.1, hw.2.2, hLip, hW_ne,
    by norm_num, hκ_dec, hκ_tend, hθ_conv, haBar, hconv.1, hconv.2.1, hconv.2.2.1,
    hconv.2.2.2.1, hconv.2.2.2.2⟩

end Papers.arxiv_2507_00561

end
