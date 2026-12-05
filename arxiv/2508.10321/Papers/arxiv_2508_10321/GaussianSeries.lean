module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2508_10321.GaussianProduct
public import Papers.arxiv_2508_10321.RandomKernels

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# `L^2`-Convergent Orthogonal Gaussian Series

This module constructs the `L^2`-convergent orthogonal series `∑_i Z_i v_i` on
`(ι → ℝ, stdGaussianProduct ι)` when `Summable fun i ↦ ‖v i‖ ^ 2` and proves its cross-covariance
identity and `ProbabilityTheory.IsGaussianProcess` law, used in Theorem 2 and Corollary 3 of
James Tian, *Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`).

## Main declarations

* `Papers.arxiv_2508_10321.gaussianSeriesLp`: `L^2` limit of `∑_{i ∈ F} Z_i v_i` when
  `Summable fun i ↦ ‖v i‖ ^ 2`.
* `Papers.arxiv_2508_10321.tendsto_gaussianSeriesLp`: unconditional net convergence in `L^2`.
* `Papers.arxiv_2508_10321.integral_inner_gaussianSeriesLp`: cross-covariance formula
  `𝔼[⟨a, U⟩ ⟨V, b⟩] = ∑'_i ⟨a, u_i⟩ ⟨v_i, b⟩`.
* `Papers.arxiv_2508_10321.isGaussianProcess_gaussianSeries`: proof that an `L^2`-convergent
  real-Gaussian-coefficient series defines a `ProbabilityTheory.IsGaussianProcess`.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

section GaussianMeasureHelpers

private lemma eLpNorm_sq_finsetSum_coord {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Finset ι) (v : ι → E) :
    ‖(memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i)‖ ^ 2 =
      ∑ i ∈ F, ‖v i‖ ^ 2 := by
  let fLp := (memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i)
  have h1 : ‖fLp‖ ^ 2 = (⟪fLp, fLp⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) fLp
  have h2 : ⟪fLp, fLp⟫_ℂ = ∫ ω : ι → ℝ, ⟪fLp ω, fLp ω⟫_ℂ ∂stdGaussianProduct ι :=
    L2.inner_def fLp fLp
  have hae : (fun ω : ι → ℝ ↦ ⟪fLp ω, fLp ω⟫_ℂ) =ᵐ[stdGaussianProduct ι]
      fun ω : ι → ℝ ↦ ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [(memLp_finsetSum_coord F v).coeFn_toLp] with ω hω
    rw [hω]
    simp [inner_self_eq_norm_sq_to_K]
  have hint_sq : Integrable (fun ω : ι → ℝ ↦ ‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2)
      (stdGaussianProduct ι) :=
    (memLp_two_iff_integrable_sq_norm (memLp_finsetSum_coord F v).aestronglyMeasurable).1
      (memLp_finsetSum_coord F v)
  have hre_comm :
      (∫ ω : ι → ℝ, ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) ∂stdGaussianProduct ι).re =
        ∫ ω : ι → ℝ, ‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 ∂stdGaussianProduct ι := by
    have h0 := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_sq)
    simpa [sq] using h0.symm
  rw [h1, h2, integral_congr_ae hae, hre_comm]
  exact integral_norm_sq_finsetSum_coord F v

private lemma exists_tendsto_gaussianSeriesLp {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v : ι → E} (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ L : Lp E 2 (stdGaussianProduct ι),
      Tendsto
        (fun F : Finset ι ↦
          (memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i))
        atTop (𝓝 L) := by
  classical
  let S : Finset ι → Lp E 2 (stdGaussianProduct ι) := fun F ↦
    (memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i)
  have hCauchy : CauchySeq S := by
    refine Metric.cauchy_iff.2 ⟨atTop_neBot.map S, fun ε hε ↦ ?_⟩
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    have ht : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, ‖v i‖ ^ 2) atTop (𝓝 (∑' i, ‖v i‖ ^ 2)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hv.hasSum
    obtain ⟨F₁, hF₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (ε ^ 2 / 2) hε2)
    refine ⟨S '' {F : Finset ι | F₁ ⊆ F}, Filter.image_mem_map (Ici_mem_atTop F₁), ?_⟩
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    change F₁ ⊆ F at hF
    change F₁ ⊆ G at hG
    let D : Finset ι := symmDiff F G
    let w : ι → E := fun i ↦ if i ∈ F then v i else -v i
    have hdiff_ae :
        ((S F - S G : Lp E 2 (stdGaussianProduct ι)) : (ι → ℝ) → E) =ᵐ[stdGaussianProduct ι]
          fun ω : ι → ℝ ↦ ∑ i ∈ D, (ω i : ℂ) • w i := by
      filter_upwards [Lp.coeFn_sub (S F) (S G),
        (memLp_finsetSum_coord F v).coeFn_toLp,
        (memLp_finsetSum_coord G v).coeFn_toLp] with ω hsub hFω hGω
      rw [hsub, Pi.sub_apply, hFω, hGω]
      have hsplitF :
          (∑ i ∈ F, (ω i : ℂ) • v i) =
            (∑ i ∈ F \ G, (ω i : ℂ) • v i) + ∑ i ∈ F ∩ G, (ω i : ℂ) • v i := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (s := F) (t := G)),
          Finset.sdiff_union_inter]
      have hsplitG :
          (∑ i ∈ G, (ω i : ℂ) • v i) =
            (∑ i ∈ G \ F, (ω i : ℂ) • v i) + ∑ i ∈ F ∩ G, (ω i : ℂ) • v i := by
        rw [Finset.inter_comm F G,
          ← Finset.sum_union (Finset.disjoint_sdiff_inter (s := G) (t := F)),
          Finset.sdiff_union_inter]
      rw [hsplitF, hsplitG, add_sub_add_right_eq_sub, sub_eq_add_neg]
      dsimp [D]
      rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [w, (Finset.mem_sdiff.1 hi).1]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [w, (Finset.mem_sdiff.1 hi).2]
    have hnorm_eq : ‖S F - S G‖ ^ 2 = ∑ i ∈ D, ‖w i‖ ^ 2 := by
      have hLp_eq : S F - S G = (memLp_finsetSum_coord D w).toLp
          (fun ω : ι → ℝ ↦ ∑ i ∈ D, (ω i : ℂ) • w i) := by
        rw [Lp.ext_iff]
        exact hdiff_ae.trans (memLp_finsetSum_coord D w).coeFn_toLp.symm
      rw [hLp_eq, eLpNorm_sq_finsetSum_coord]
    have hw_norm (i : ι) : ‖w i‖ ^ 2 = ‖v i‖ ^ 2 := by
      dsimp [w]
      split_ifs <;> simp
    have hD_disj : Disjoint F₁ D := by
      rw [Finset.disjoint_left]
      intro i hiF₁ hiD
      rcases Finset.mem_symmDiff.1 hiD with ⟨_, hiG⟩ | ⟨_, hiF⟩
      · exact hiG (hG hiF₁)
      · exact hiF (hF hiF₁)
    have hsum_le : ∑ i ∈ D, ‖v i‖ ^ 2 ≤ (∑' i, ‖v i‖ ^ 2) - ∑ i ∈ F₁, ‖v i‖ ^ 2 := by
      have hunion : ∑ i ∈ F₁ ∪ D, ‖v i‖ ^ 2 ≤ ∑' i, ‖v i‖ ^ 2 :=
        hv.sum_le_tsum (F₁ ∪ D) (fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_union hD_disj] at hunion
      linarith
    have hF₁_dist := hF₁ F₁ le_rfl
    rw [Real.dist_eq, abs_of_nonpos
      (sub_nonpos.2 (hv.sum_le_tsum F₁ fun _ _ ↦ sq_nonneg _)), neg_sub] at hF₁_dist
    have hsq_lt : ‖S F - S G‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_eq]
      simp_rw [hw_norm]
      linarith
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hsq_lt
  exact cauchySeq_tendsto_of_complete hCauchy

/-- `L^2(stdGaussianProduct ι; E)` limit of `F ↦ ∑ i ∈ F, (ω i : ℂ) • v i` when
`Summable fun i ↦ ‖v i‖ ^ 2`. -/
noncomputable def gaussianSeriesLp {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v : ι → E} (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    Lp E 2 (stdGaussianProduct ι) :=
  Classical.choose (exists_tendsto_gaussianSeriesLp hv)

/-- Net convergence of finite partial sums to `gaussianSeriesLp hv` in `L^2`. -/
theorem tendsto_gaussianSeriesLp {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v : ι → E} (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    Tendsto
      (fun F : Finset ι ↦
        (memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i))
      atTop (𝓝 (gaussianSeriesLp hv)) :=
  Classical.choose_spec (exists_tendsto_gaussianSeriesLp hv)

private lemma memLp_inner_right_L2 {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : Lp E 2 (stdGaussianProduct ι)) (a : E) :
    MemLp (fun ω : ι → ℝ ↦ ⟪X ω, a⟫_ℂ) 2 (stdGaussianProduct ι) := by
  have h := (Complex.conjCLE.toContinuousLinearMap).comp_memLp' ((Lp.memLp X).const_inner a)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    inner_conj_symm] using h

private lemma integrable_inner_pair_L2 {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X Y : Lp E 2 (stdGaussianProduct ι)) (a b : E) :
    Integrable (fun ω : ι → ℝ ↦ ⟪a, X ω⟫_ℂ * ⟪Y ω, b⟫_ℂ) (stdGaussianProduct ι) := by
  let fLp : Lp ℂ 2 (stdGaussianProduct ι) :=
    (memLp_inner_right_L2 X a).toLp (fun ω : ι → ℝ ↦ ⟪X ω, a⟫_ℂ)
  let gLp : Lp ℂ 2 (stdGaussianProduct ι) :=
    (memLp_inner_right_L2 Y b).toLp (fun ω : ι → ℝ ↦ ⟪Y ω, b⟫_ℂ)
  have hint : Integrable (fun ω : ι → ℝ ↦ ⟪fLp ω, gLp ω⟫_ℂ) (stdGaussianProduct ι) :=
    L2.integrable_inner (𝕜 := ℂ) fLp gLp
  refine hint.congr ?_
  filter_upwards [(memLp_inner_right_L2 X a).coeFn_toLp,
    (memLp_inner_right_L2 Y b).coeFn_toLp] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, inner_conj_symm a, mul_comm]

/-- Cross-covariance of two `L^2` Gaussian series:
`𝔼[⟨a, ∑_i Z_i u_i⟩ ⟨∑_j Z_j v_j, b⟩] = ∑'_i ⟨a, u_i⟩ ⟨v_i, b⟩`. -/
theorem integral_inner_gaussianSeriesLp {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {u v : ι → E} (hu : Summable fun i ↦ ‖u i‖ ^ 2) (hv : Summable fun i ↦ ‖v i‖ ^ 2)
    (a b : E) :
    (∫ ω : ι → ℝ, ⟪a, gaussianSeriesLp hu ω⟫_ℂ * ⟪gaussianSeriesLp hv ω, b⟫_ℂ
      ∂stdGaussianProduct ι) =
      ∑' i : ι, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ := by
  classical
  let U := gaussianSeriesLp hu
  let V := gaussianSeriesLp hv
  let SF : Finset ι → Lp E 2 (stdGaussianProduct ι) := fun F ↦
    (memLp_finsetSum_coord F u).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • u i)
  let TF : Finset ι → Lp E 2 (stdGaussianProduct ι) := fun F ↦
    (memLp_finsetSum_coord F v).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i)
  have hSF : Tendsto SF atTop (𝓝 U) := tendsto_gaussianSeriesLp hu
  have hTF : Tendsto TF atTop (𝓝 V) := tendsto_gaussianSeriesLp hv
  have hsumm : Summable fun i : ι ↦ ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ := by
    refine Summable.of_norm ?_
    have hmaj (i : ι) : ‖⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ‖ ≤
        (‖a‖ * ‖b‖) * ((‖u i‖ ^ 2 + ‖v i‖ ^ 2) / 2) := by
      rw [norm_mul]
      calc ‖⟪a, u i⟫_ℂ‖ * ‖⟪v i, b⟫_ℂ‖
        _ ≤ (‖a‖ * ‖u i‖) * (‖v i‖ * ‖b‖) :=
          mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
            (norm_nonneg _) (by positivity)
        _ = (‖a‖ * ‖b‖) * (‖u i‖ * ‖v i‖) := by ring
        _ ≤ (‖a‖ * ‖b‖) * ((‖u i‖ ^ 2 + ‖v i‖ ^ 2) / 2) := by
          gcongr
          linarith [two_mul_le_add_sq ‖u i‖ ‖v i‖]
    exact ((hu.add hv).div_const 2 |>.mul_left (‖a‖ * ‖b‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hmaj
  have hlim_rhs :
      Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ) atTop
        (𝓝 (∑' i : ι, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hsumm.hasSum
  have hlim_lhs :
      Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ) atTop
        (𝓝 (∫ ω : ι → ℝ, ⟪a, U ω⟫_ℂ * ⟪V ω, b⟫_ℂ ∂stdGaussianProduct ι)) := by
    have hrew (F : Finset ι) :
        (∑ i ∈ F, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ) =
          ∫ ω : ι → ℝ, ⟪a, SF F ω⟫_ℂ * ⟪TF F ω, b⟫_ℂ ∂stdGaussianProduct ι := by
      rw [← integral_inner_finsetSum_coord F u v a b]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_finsetSum_coord F u).coeFn_toLp,
        (memLp_finsetSum_coord F v).coeFn_toLp] with ω h1 h2
      rw [h1, h2]
    simp_rw [hrew]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atTop]
    let δ₁ : ℝ := min 1 (ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖V‖ + 1)))
    let δ₂ : ℝ := min 1 (ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖U‖ + 1)))
    have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
    have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (by positivity)
    obtain ⟨F₁, hF₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hSF δ₁ hδ₁_pos)
    obtain ⟨F₂, hF₂⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hTF δ₂ hδ₂_pos)
    refine ⟨F₁ ∪ F₂, fun F hF ↦ ?_⟩
    have h1 := hF₁ F (Finset.union_subset_left hF)
    have h2 := hF₂ F (Finset.union_subset_right hF)
    rw [dist_eq_norm] at h1 h2 ⊢
    rw [← integral_sub (integrable_inner_pair_L2 (SF F) (TF F) a b)
      (integrable_inner_pair_L2 U V a b)]
    have hcs (X Y : Lp E 2 (stdGaussianProduct ι)) :
        ‖∫ ω : ι → ℝ, ⟪a, X ω⟫_ℂ * ⟪Y ω, b⟫_ℂ ∂stdGaussianProduct ι‖ ≤
          ‖a‖ * ‖b‖ * (‖X‖ * ‖Y‖) := by
      let fLp : Lp ℂ 2 (stdGaussianProduct ι) :=
        (memLp_inner_right_L2 X a).toLp (fun ω : ι → ℝ ↦ ⟪X ω, a⟫_ℂ)
      let gLp : Lp ℂ 2 (stdGaussianProduct ι) :=
        (memLp_inner_right_L2 Y b).toLp (fun ω : ι → ℝ ↦ ⟪Y ω, b⟫_ℂ)
      have hlin :
          (∫ ω : ι → ℝ, ⟪a, X ω⟫_ℂ * ⟪Y ω, b⟫_ℂ ∂stdGaussianProduct ι) =
            ⟪fLp, gLp⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_inner_right_L2 X a).coeFn_toLp,
          (memLp_inner_right_L2 Y b).coeFn_toLp] with ω hx hy
        change ⟪a, X ω⟫_ℂ * ⟪Y ω, b⟫_ℂ = ⟪fLp ω, gLp ω⟫_ℂ
        rw [hx, hy, RCLike.inner_apply, inner_conj_symm a, mul_comm]
      rw [hlin]
      have hnormX : ‖fLp‖ ≤ ‖a‖ * ‖X‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(memLp_inner_right_L2 X a).coeFn_toLp] with ω hx
        change ‖fLp ω‖ ≤ ‖a‖ * ‖X ω‖
        rw [hx, mul_comm]
        exact norm_inner_le_norm (X ω) a
      have hnormY : ‖gLp‖ ≤ ‖b‖ * ‖Y‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(memLp_inner_right_L2 Y b).coeFn_toLp] with ω hy
        change ‖gLp ω‖ ≤ ‖b‖ * ‖Y ω‖
        rw [hy, mul_comm]
        exact norm_inner_le_norm (Y ω) b
      calc ‖⟪fLp, gLp⟫_ℂ‖
        _ ≤ ‖fLp‖ * ‖gLp‖ := norm_inner_le_norm fLp gLp
        _ ≤ (‖a‖ * ‖X‖) * (‖b‖ * ‖Y‖) :=
          mul_le_mul hnormX hnormY (norm_nonneg _) (by positivity)
        _ = ‖a‖ * ‖b‖ * (‖X‖ * ‖Y‖) := by ring
    have hsplit :
        (∫ ω : ι → ℝ, ⟪a, SF F ω⟫_ℂ * ⟪TF F ω, b⟫_ℂ - ⟪a, U ω⟫_ℂ * ⟪V ω, b⟫_ℂ
          ∂stdGaussianProduct ι) =
          (∫ ω : ι → ℝ, ⟪a, (SF F - U) ω⟫_ℂ * ⟪V ω, b⟫_ℂ ∂stdGaussianProduct ι) +
          (∫ ω : ι → ℝ, ⟪a, SF F ω⟫_ℂ * ⟪(TF F - V) ω, b⟫_ℂ ∂stdGaussianProduct ι) := by
      rw [← integral_add (integrable_inner_pair_L2 (SF F - U) V a b)
        (integrable_inner_pair_L2 (SF F) (TF F - V) a b)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (SF F) U, Lp.coeFn_sub (TF F) V] with ω hd1 hd2
      simp only [hd1, hd2, Pi.sub_apply, inner_sub_right, inner_sub_left]
      ring
    have hSF_norm_le : ‖SF F‖ ≤ ‖U‖ + 1 := by
      have := norm_sub_norm_le (SF F) U
      have h1_le_one : ‖SF F - U‖ ≤ 1 := h1.le.trans (min_le_left _ _)
      linarith
    have h1_lt : ‖SF F - U‖ < ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖V‖ + 1)) :=
      lt_of_lt_of_le h1 (min_le_right _ _)
    have h2_lt : ‖TF F - V‖ < ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖U‖ + 1)) :=
      lt_of_lt_of_le h2 (min_le_right _ _)
    rw [hsplit]
    calc ‖(∫ ω : ι → ℝ, ⟪a, (SF F - U) ω⟫_ℂ * ⟪V ω, b⟫_ℂ ∂stdGaussianProduct ι) +
            (∫ ω : ι → ℝ, ⟪a, SF F ω⟫_ℂ * ⟪(TF F - V) ω, b⟫_ℂ ∂stdGaussianProduct ι)‖
      _ ≤ ‖∫ ω : ι → ℝ, ⟪a, (SF F - U) ω⟫_ℂ * ⟪V ω, b⟫_ℂ ∂stdGaussianProduct ι‖ +
          ‖∫ ω : ι → ℝ, ⟪a, SF F ω⟫_ℂ * ⟪(TF F - V) ω, b⟫_ℂ ∂stdGaussianProduct ι‖ :=
        norm_add_le _ _
      _ ≤ ‖a‖ * ‖b‖ * (‖SF F - U‖ * ‖V‖) + ‖a‖ * ‖b‖ * (‖SF F‖ * ‖TF F - V‖) :=
        add_le_add (hcs (SF F - U) V) (hcs (SF F) (TF F - V))
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ ?_
        · calc ‖a‖ * ‖b‖ * (‖SF F - U‖ * ‖V‖)
            _ ≤ (‖a‖ * ‖b‖ + 1) * (‖SF F - U‖ * (‖V‖ + 1)) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one)
                (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
                (by positivity) (by positivity)
            _ = (‖a‖ * ‖b‖ + 1) * (‖V‖ + 1) * ‖SF F - U‖ := by ring
            _ < (‖a‖ * ‖b‖ + 1) * (‖V‖ + 1) *
                  (ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖V‖ + 1))) :=
              mul_lt_mul_of_pos_left h1_lt (by positivity)
            _ = ε / 2 := by field_simp
        · calc ‖a‖ * ‖b‖ * (‖SF F‖ * ‖TF F - V‖)
            _ ≤ (‖a‖ * ‖b‖ + 1) * ((‖U‖ + 1) * ‖TF F - V‖) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one)
                (mul_le_mul_of_nonneg_right hSF_norm_le (norm_nonneg _))
                (by positivity) (by positivity)
            _ = (‖a‖ * ‖b‖ + 1) * (‖U‖ + 1) * ‖TF F - V‖ := by ring
            _ < (‖a‖ * ‖b‖ + 1) * (‖U‖ + 1) *
                  (ε / (2 * (‖a‖ * ‖b‖ + 1) * (‖U‖ + 1))) :=
              mul_lt_mul_of_pos_left h2_lt (by positivity)
            _ = ε / 2 := by field_simp
      _ = ε := add_halves ε
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac :
      Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp ((b : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [hfac, norm_mul]
  have hexp_norm : ‖Complex.exp ((b : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  rw [hexp_norm, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma hasGaussianLaw_real_of_tendsto_L2 {ι : Type*}
    {Φ : Finset ι → (ι → ℝ) → ℝ} {Ψ : (ι → ℝ) → ℝ}
    (hΨ_meas : Measurable Ψ)
    (hΦ_gauss : ∀ F : Finset ι, HasGaussianLaw (Φ F) (stdGaussianProduct ι))
    (hΦ_mem : ∀ F : Finset ι, MemLp (Φ F) 2 (stdGaussianProduct ι))
    (hΨ_mem : MemLp Ψ 2 (stdGaussianProduct ι))
    (h_tendsto : Tendsto (fun F : Finset ι ↦ ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ‖)
      atTop (𝓝 0)) :
    HasGaussianLaw Ψ (stdGaussianProduct ι) := by
  classical
  rw [hasGaussianLaw_iff_charFun_map_eq hΨ_meas.aemeasurable]
  intro u
  have hchar_F (F : Finset ι) :
      charFun ((stdGaussianProduct ι).map (Φ F)) u =
        Complex.exp (((stdGaussianProduct ι)[fun ω ↦ u * Φ F ω] : ℝ) * Complex.I -
          Var[fun ω ↦ u * Φ F ω; stdGaussianProduct ι] / 2) := by
    simpa [RCLike.inner_apply, mul_comm] using (hΦ_gauss F).charFun_map_eq u
  have hL1_bound (F : Finset ι) :
      (∫ ω : ι → ℝ, |Φ F ω - Ψ ω| ∂stdGaussianProduct ι) ≤
        ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ‖ := by
    let diffLp : Lp ℝ 2 (stdGaussianProduct ι) := (hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ
    have h1 :
        (∫ ω : ι → ℝ, |Φ F ω - Ψ ω| ∂stdGaussianProduct ι) =
          ∫ ω : ι → ℝ, ‖diffLp ω‖ ∂stdGaussianProduct ι := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hΦ_mem F).toLp (Φ F)) (hΨ_mem.toLp Ψ),
        (hΦ_mem F).coeFn_toLp, hΨ_mem.coeFn_toLp] with ω hsub h1' h2'
      rw [hsub, Pi.sub_apply, h1', h2', Real.norm_eq_abs]
    have h1_eLp :
        ENNReal.ofReal (∫ ω : ι → ℝ, ‖diffLp ω‖ ∂stdGaussianProduct ι) =
          eLpNorm (diffLp : (ι → ℝ) → ℝ) 1 (stdGaussianProduct ι) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable diffLp),
        ofReal_integral_eq_lintegral_ofReal
          (MeasureTheory.Integrable.norm ((Lp.memLp diffLp).integrable one_le_two))
          (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (diffLp ω))]
      refine lintegral_congr fun ω ↦ ?_
      rw [ofReal_norm]
    have hle_eLp :
        eLpNorm (diffLp : (ι → ℝ) → ℝ) 1 (stdGaussianProduct ι) ≤
          eLpNorm (diffLp : (ι → ℝ) → ℝ) 2 (stdGaussianProduct ι) :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [h1, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), h1_eLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top diffLp) hle_eLp
  have hmean_tendsto (v : ℝ) :
      Tendsto (fun F : Finset ι ↦ (stdGaussianProduct ι)[fun ω ↦ v * Φ F ω])
        atTop (𝓝 ((stdGaussianProduct ι)[fun ω ↦ v * Ψ ω])) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atTop]
    obtain ⟨F₀, hF₀⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 h_tendsto (ε / (|v| + 1)) (by positivity))
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have hd := hF₀ F hF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    rw [Real.dist_eq]
    have hintF : Integrable (fun ω : ι → ℝ ↦ v * Φ F ω) (stdGaussianProduct ι) :=
      (memLp_one_iff_integrable.1 ((hΦ_mem F).mono_exponent (by norm_num))).const_mul v
    have hintΨ : Integrable (fun ω : ι → ℝ ↦ v * Ψ ω) (stdGaussianProduct ι) :=
      (memLp_one_iff_integrable.1 (hΨ_mem.mono_exponent (by norm_num))).const_mul v
    rw [← integral_sub hintF hintΨ]
    calc |∫ ω : ι → ℝ, (v * Φ F ω - v * Ψ ω) ∂stdGaussianProduct ι|
      _ ≤ ∫ ω : ι → ℝ, |v * Φ F ω - v * Ψ ω| ∂stdGaussianProduct ι :=
        abs_integral_le_integral_abs
      _ = |v| * ∫ ω : ι → ℝ, |Φ F ω - Ψ ω| ∂stdGaussianProduct ι := by
        have hrew : (fun ω : ι → ℝ ↦ |v * Φ F ω - v * Ψ ω|) =
            fun ω : ι → ℝ ↦ |v| * |Φ F ω - Ψ ω| := by
          ext ω
          rw [← mul_sub, abs_mul]
        rw [hrew, integral_const_mul]
      _ ≤ |v| * ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ‖ :=
        mul_le_mul_of_nonneg_left (hL1_bound F) (abs_nonneg _)
      _ ≤ (|v| + 1) * ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ‖ := by
        nlinarith [norm_nonneg ((hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ)]
      _ < (|v| + 1) * (ε / (|v| + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := by field_simp
  have hsq_tendsto :
      Tendsto (fun F : Finset ι ↦ ∫ ω : ι → ℝ, (Φ F ω) ^ 2 ∂stdGaussianProduct ι)
        atTop (𝓝 (∫ ω : ι → ℝ, (Ψ ω) ^ 2 ∂stdGaussianProduct ι)) := by
    have hnormF (F : Finset ι) :
        ‖(hΦ_mem F).toLp (Φ F)‖ ^ 2 = ∫ ω : ι → ℝ, (Φ F ω) ^ 2 ∂stdGaussianProduct ι := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
      have hae : (fun ω : ι → ℝ ↦ ⟪((hΦ_mem F).toLp (Φ F)) ω, ((hΦ_mem F).toLp (Φ F)) ω⟫_ℝ) =ᵐ[
          stdGaussianProduct ι] fun ω : ι → ℝ ↦ (Φ F ω) ^ 2 := by
        filter_upwards [(hΦ_mem F).coeFn_toLp] with ω hω
        rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      rfl
    have hnormΨ :
        ‖hΨ_mem.toLp Ψ‖ ^ 2 = ∫ ω : ι → ℝ, (Ψ ω) ^ 2 ∂stdGaussianProduct ι := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
      have hae : (fun ω : ι → ℝ ↦ ⟪(hΨ_mem.toLp Ψ) ω, (hΨ_mem.toLp Ψ) ω⟫_ℝ) =ᵐ[
          stdGaussianProduct ι] fun ω : ι → ℝ ↦ (Ψ ω) ^ 2 := by
        filter_upwards [hΨ_mem.coeFn_toLp] with ω hω
        rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      rfl
    simp_rw [← hnormF, ← hnormΨ]
    have hto : Tendsto (fun F : Finset ι ↦ (hΦ_mem F).toLp (Φ F)) atTop (𝓝 (hΨ_mem.toLp Ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact h_tendsto
    exact (hto.norm).pow 2
  have hvar_tendsto :
      Tendsto (fun F : Finset ι ↦ Var[fun ω ↦ u * Φ F ω; stdGaussianProduct ι])
        atTop (𝓝 (Var[fun ω ↦ u * Ψ ω; stdGaussianProduct ι])) := by
    have hvarF (F : Finset ι) :
        Var[fun ω ↦ u * Φ F ω; stdGaussianProduct ι] =
          u ^ 2 * ((∫ ω : ι → ℝ, (Φ F ω) ^ 2 ∂stdGaussianProduct ι) -
            ((stdGaussianProduct ι)[Φ F]) ^ 2) := by
      rw [variance_const_mul, variance_eq_sub (hΦ_mem F)]
      rfl
    have hvarΨ :
        Var[fun ω ↦ u * Ψ ω; stdGaussianProduct ι] =
          u ^ 2 * ((∫ ω : ι → ℝ, (Ψ ω) ^ 2 ∂stdGaussianProduct ι) -
            ((stdGaussianProduct ι)[Ψ]) ^ 2) := by
      rw [variance_const_mul, variance_eq_sub hΨ_mem]
      rfl
    have hmean1 :
        Tendsto (fun F : Finset ι ↦ (stdGaussianProduct ι)[Φ F])
          atTop (𝓝 ((stdGaussianProduct ι)[Ψ])) := by
      simpa only [one_mul] using hmean_tendsto 1
    rw [hvarΨ]
    simp_rw [hvarF]
    exact (hsq_tendsto.sub (hmean1.pow 2)).const_mul (u ^ 2)
  have hchar_tendsto :
      Tendsto (fun F : Finset ι ↦ charFun ((stdGaussianProduct ι).map (Φ F)) u)
        atTop (𝓝 (charFun ((stdGaussianProduct ι).map Ψ) u)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atTop]
    obtain ⟨F₀, hF₀⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 h_tendsto (ε / (|u| + 1)) (by positivity))
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have hd := hF₀ F hF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    have haesF : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
        ((stdGaussianProduct ι).map (Φ F)) := by fun_prop
    have haesΨ : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
        ((stdGaussianProduct ι).map Ψ) := by fun_prop
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (hΦ_gauss F).aemeasurable haesF,
      integral_map hΨ_meas.aemeasurable haesΨ]
    have hrew_exp (g : (ι → ℝ) → ℝ) :
        (fun ω : ι → ℝ ↦ Complex.exp ((u : ℂ) * (g ω : ℂ) * Complex.I)) =
          fun ω : ι → ℝ ↦ Complex.exp (((u * g ω : ℝ) : ℂ) * Complex.I) := by
      ext ω
      push_cast
      rfl
    simp_rw [hrew_exp]
    have hintF : Integrable (fun ω : ι → ℝ ↦ Complex.exp (((u * Φ F ω : ℝ) : ℂ) * Complex.I))
        (stdGaussianProduct ι) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ by
        simp [Complex.norm_exp])
      have hm_exp : Measurable (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact (hm_exp.comp_aemeasurable (hΦ_mem F).aemeasurable).aestronglyMeasurable
    have hintΨ : Integrable (fun ω : ι → ℝ ↦ Complex.exp (((u * Ψ ω : ℝ) : ℂ) * Complex.I))
        (stdGaussianProduct ι) :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦ by
        simp [Complex.norm_exp])
    have hint_diff : Integrable (fun ω : ι → ℝ ↦ |u * Φ F ω - u * Ψ ω|) (stdGaussianProduct ι) := by
      have h1 : Integrable (fun ω : ι → ℝ ↦ |u * (Φ F ω - Ψ ω)|) (stdGaussianProduct ι) :=
        (((memLp_one_iff_integrable.1 ((hΦ_mem F).mono_exponent (by norm_num))).sub
          (memLp_one_iff_integrable.1 (hΨ_mem.mono_exponent (by norm_num)))).const_mul u).abs
      simpa only [mul_sub] using h1
    rw [dist_eq_norm, ← integral_sub hintF hintΨ]
    calc ‖∫ ω : ι → ℝ,
            (Complex.exp (((u * Φ F ω : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((u * Ψ ω : ℝ) : ℂ) * Complex.I)) ∂stdGaussianProduct ι‖
      _ ≤ ∫ ω : ι → ℝ,
            ‖Complex.exp (((u * Φ F ω : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((u * Ψ ω : ℝ) : ℂ) * Complex.I)‖ ∂stdGaussianProduct ι :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ω : ι → ℝ, |u * Φ F ω - u * Ψ ω| ∂stdGaussianProduct ι :=
        integral_mono (hintF.sub hintΨ).norm hint_diff
          fun ω ↦ norm_cexp_ofReal_mul_I_sub_le (u * Φ F ω) (u * Ψ ω)
      _ = |u| * ∫ ω : ι → ℝ, |Φ F ω - Ψ ω| ∂stdGaussianProduct ι := by
        have hrew : (fun ω : ι → ℝ ↦ |u * Φ F ω - u * Ψ ω|) =
            fun ω : ι → ℝ ↦ |u| * |Φ F ω - Ψ ω| := by
          ext ω
          rw [← mul_sub, abs_mul]
        rw [hrew, integral_const_mul]
      _ ≤ (|u| + 1) * ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ‖ := by
        nlinarith [hL1_bound F, abs_nonneg u, norm_nonneg ((hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp Ψ)]
      _ < (|u| + 1) * (ε / (|u| + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := by field_simp
  have hrhs_tendsto :
      Tendsto
        (fun F : Finset ι ↦
          Complex.exp (((stdGaussianProduct ι)[fun ω ↦ u * Φ F ω] : ℝ) * Complex.I -
            Var[fun ω ↦ u * Φ F ω; stdGaussianProduct ι] / 2))
        atTop
        (𝓝 (Complex.exp (((stdGaussianProduct ι)[fun ω ↦ u * Ψ ω] : ℝ) * Complex.I -
          Var[fun ω ↦ u * Ψ ω; stdGaussianProduct ι] / 2))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hmean_tendsto u)).mul_const
      Complex.I).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_tendsto).div_const 2)
  have hchar_tendsto' :
      Tendsto
        (fun F : Finset ι ↦
          Complex.exp (((stdGaussianProduct ι)[fun ω ↦ u * Φ F ω] : ℝ) * Complex.I -
            Var[fun ω ↦ u * Φ F ω; stdGaussianProduct ι] / 2))
        atTop (𝓝 (charFun ((stdGaussianProduct ι).map Ψ) u)) := by
    simpa only [hchar_F] using hchar_tendsto
  have heq := tendsto_nhds_unique hchar_tendsto' hrhs_tendsto
  simpa [RCLike.inner_apply, mul_comm] using heq

private lemma tendsto_finset_sum_zero {α β : Type*} (s : Finset α)
    {g : α → Finset β → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun F ↦ ∑ i ∈ s, g i F) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    rw [zero_add] at h1
    simpa only [Finset.sum_insert hi] using h1

private lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    {κ : Type*} (s : Finset κ) (f : κ → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

/-- Any family `W : X → (ι → ℝ) → H` whose components `W s` agree almost surely with the `L^2`
Gaussian series `gaussianSeriesLp (hv s)` forms a `ProbabilityTheory.IsGaussianProcess`. -/
theorem isGaussianProcess_gaussianSeries {X H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (v : X → ι → H) (hv : ∀ s : X, Summable fun i : ι ↦ ‖v s i‖ ^ 2)
    (W : X → (ι → ℝ) → H)
    (hW_meas : ∀ s : X, Measurable (W s))
    (hW_ae : ∀ s : X, W s =ᵐ[stdGaussianProduct ι] gaussianSeriesLp (hv s)) :
    ProbabilityTheory.IsGaussianProcess W (stdGaussianProduct ι) where
  hasGaussianLaw I := by
    classical
    let Y : (ι → ℝ) → (I → H) := fun ω s ↦ W s ω
    have hY_meas : Measurable Y :=
      Measurable.of_eval fun s ↦ hW_meas s.1
    refine ⟨hY_meas.aemeasurable, ⟨fun L ↦ ?_⟩⟩
    have hL_meas : Measurable L := by
      have hdecomp : (L : (I → H) → ℝ) = fun f : I → H ↦
          ∑ s : I, (L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)) (f s) := by
        ext f
        have hf : f = ∑ s : I, ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s (f s) := by
          ext t
          simp
        conv_lhs => rw [hf]
        rw [map_sum]
        rfl
      rw [hdecomp]
      exact Finset.measurable_sum Finset.univ fun s _ ↦
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)).continuous.measurable.comp
          (measurable_pi_apply s)
    have hmap_eq : ((stdGaussianProduct ι).map Y).map L = (stdGaussianProduct ι).map (L ∘ Y) :=
      Measure.map_map hL_meas hY_meas
    let Ls : I → (H →L[ℝ] ℝ) := fun s ↦ L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s)
    have hLY_eq (ω : ι → ℝ) : L (Y ω) = ∑ s : I, Ls s (W s ω) := by
      have hf : Y ω = ∑ s : I, ContinuousLinearMap.single ℝ (fun _ : I ↦ H) s (W s ω) := by
        ext t
        simp [Y]
      conv_lhs => rw [hf]
      rw [map_sum]
      rfl
    let c : ι → ℝ := fun i ↦ ∑ s : I, Ls s ((1 : ℂ) • v s i)
    let Φ : Finset ι → (ι → ℝ) → ℝ := fun F ω ↦ ∑ i ∈ F, c i * ω i
    have hΦ_eq (F : Finset ι) (ω : ι → ℝ) :
        Φ F ω = ∑ s : I, Ls s (∑ i ∈ F, (ω i : ℂ) • v s i) := by
      dsimp [Φ, c]
      simp_rw [Finset.sum_mul, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_smul, map_smul, smul_eq_mul, mul_comm]
    have hΦ_gauss (F : Finset ι) : HasGaussianLaw (Φ F) (stdGaussianProduct ι) :=
      hasGaussianLaw_finsetSum_real_coord F c
    have hΦ_mem (F : Finset ι) : MemLp (Φ F) 2 (stdGaussianProduct ι) := by
      have hΦ_fun : Φ F = fun ω : ι → ℝ ↦ ∑ s : I, Ls s (∑ i ∈ F, (ω i : ℂ) • v s i) :=
        funext (hΦ_eq F)
      rw [hΦ_fun]
      refine MeasureTheory.memLp_finsetSum Finset.univ fun s _ ↦ ?_
      exact (Ls s).comp_memLp' (memLp_finsetSum_coord F (v s))
    have hΨ_mem : MemLp (L ∘ Y) 2 (stdGaussianProduct ι) := by
      have hrew : L ∘ Y = fun ω : ι → ℝ ↦ ∑ s : I, Ls s (W s ω) := funext hLY_eq
      rw [hrew]
      refine MeasureTheory.memLp_finsetSum Finset.univ fun s _ ↦ ?_
      have hWs_mem : MemLp (W s.1) 2 (stdGaussianProduct ι) :=
        (Lp.memLp (gaussianSeriesLp (hv s.1))).ae_eq (hW_ae s.1).symm
      exact (Ls s).comp_memLp' hWs_mem
    have h_tendsto :
        Tendsto (fun F : Finset ι ↦ ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp (L ∘ Y)‖)
          atTop (𝓝 0) := by
      have hbound (F : Finset ι) :
          ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp (L ∘ Y)‖ ≤
            ∑ s : I, ‖Ls s‖ *
              ‖(memLp_finsetSum_coord F (v s.1)).toLp
                (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v s.1 i) -
                gaussianSeriesLp (hv s.1)‖ := by
        have hae :
            (((hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp (L ∘ Y) :
              Lp ℝ 2 (stdGaussianProduct ι)) : (ι → ℝ) → ℝ) =ᵐ[stdGaussianProduct ι]
              fun ω : ι → ℝ ↦
                ∑ s : I, Ls s
                  (((memLp_finsetSum_coord F (v s.1)).toLp
                      (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                    gaussianSeriesLp (hv s.1)) ω) := by
          have hall := ae_all_iff.2 fun s : I ↦
            (Lp.coeFn_sub
              ((memLp_finsetSum_coord F (v s.1)).toLp
                (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i))
              (gaussianSeriesLp (hv s.1))).and
              (((memLp_finsetSum_coord F (v s.1)).coeFn_toLp).and (hW_ae s.1))
          filter_upwards [(hΦ_mem F).coeFn_toLp, hΨ_mem.coeFn_toLp,
            Lp.coeFn_sub ((hΦ_mem F).toLp (Φ F)) (hΨ_mem.toLp (L ∘ Y)), hall] with
            ω h1 h2 hsub hs_all
          rw [hsub, Pi.sub_apply, h1, h2, hΦ_eq F ω, Function.comp_apply, hLY_eq ω,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          obtain ⟨hsub_s, hF_s, hW_s⟩ := hs_all s
          rw [hsub_s, Pi.sub_apply, hF_s, ← hW_s, map_sub]
        have htri :
            ‖(hΦ_mem F).toLp (Φ F) - hΨ_mem.toLp (L ∘ Y)‖ ≤
              ‖∑ s : I, (Ls s).compLp
                ((memLp_finsetSum_coord F (v s.1)).toLp
                    (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                  gaussianSeriesLp (hv s.1))‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          have hsum_ae := lp_coeFn_finset_sum Finset.univ fun s : I ↦
            (Ls s).compLp
              ((memLp_finsetSum_coord F (v s.1)).toLp
                  (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                gaussianSeriesLp (hv s.1))
          have hcomp_ae := ae_all_iff.2 fun s : I ↦
            (Ls s).coeFn_compLp
              ((memLp_finsetSum_coord F (v s.1)).toLp
                  (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                gaussianSeriesLp (hv s.1))
          filter_upwards [hae, hsum_ae, hcomp_ae] with ω hL hS hC
          rw [hL, hS]
          have heq :
              (∑ s : I, Ls s
                (((memLp_finsetSum_coord F (v s.1)).toLp
                    (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                  gaussianSeriesLp (hv s.1)) ω)) =
                ∑ s : I, (Ls s).compLp
                  ((memLp_finsetSum_coord F (v s.1)).toLp
                      (fun ω' : ι → ℝ ↦ ∑ i ∈ F, (ω' i : ℂ) • v s.1 i) -
                    gaussianSeriesLp (hv s.1)) ω := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            exact (hC s).symm
          rw [heq]
        refine htri.trans ((norm_sum_le _ _).trans ?_)
        refine Finset.sum_le_sum fun s _ ↦ ?_
        exact (Ls s).norm_compLp_le _
      have hrhs_tendsto :
          Tendsto
            (fun F : Finset ι ↦
              ∑ s : I, ‖Ls s‖ *
                ‖(memLp_finsetSum_coord F (v s.1)).toLp
                    (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v s.1 i) -
                  gaussianSeriesLp (hv s.1)‖)
            atTop (𝓝 0) := by
        refine tendsto_finset_sum_zero Finset.univ fun s _ ↦ ?_
        simpa only [mul_zero] using Tendsto.const_mul ‖Ls s‖
          (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_gaussianSeriesLp (hv s.1)))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_tendsto
    have hgauss_LY : HasGaussianLaw (L ∘ Y) (stdGaussianProduct ι) :=
      hasGaussianLaw_real_of_tendsto_L2 (hL_meas.comp hY_meas) hΦ_gauss hΦ_mem hΨ_mem h_tendsto
    have hgauss_eq := hgauss_LY.map_eq_gaussianReal
    change Measure.map L (Measure.map Y (stdGaussianProduct ι)) =
      gaussianReal (∫ x, L x ∂Measure.map Y (stdGaussianProduct ι))
        Var[L; Measure.map Y (stdGaussianProduct ι)].toNNReal
    rw [hmap_eq, integral_map hY_meas.aemeasurable hL_meas.aestronglyMeasurable,
      variance_map hL_meas.aemeasurable hY_meas.aemeasurable]
    exact hgauss_eq

end GaussianMeasureHelpers

end Papers.arxiv_2508_10321
