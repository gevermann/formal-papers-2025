module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18201.BahadurRepresentation
public import Papers.arxiv_2508_18201.QuantileCovariance

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Unconditional General-$n$ First-Stage Quantile Vector Central Limit Theorems

This module formalizes the unconditional $n$-dimensional first-stage quantile vector central limit
theorems from Section 3.3 (`\label{eq: Asdist of quantiles}`, `\label{eq:Ascov matrix quantiles}`,
lines 1188–1198) and Appendix A.4 (`\label{eq: asdist test sample quantiles}`, lines 1641–1650) of
Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage
Approach: Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean
axioms:

1. **Unconditional General-$n$ Shared-Sample First-Stage Quantile Vector CLT**:
   `tendsto_measureReal_firstStageCompression_bahadur_remainder`,
   `tendstoInDistribution_firstStageCompression`,
   `tendstoInDistribution_firstStageCompression_of_continuous_cdf`, and single-quantile ($n = 1$)
   `tendstoInDistribution_firstStageCompression_fin_one` where
   `tsFullQuantileCov 1 f_q = tsDiagonalQuantileCov 1 f_q`.
2. **Independent-Subsamples General-$n$ Diagonal-Covariance First-Stage Quantile Vector CLT**:
   `indepSubsampleFirstStageCompression` and
   `tendstoInDistribution_indepSubsampleFirstStageCompression`, realizing `tsDiagonalQuantileCov`
   for arbitrary $n \in \mathbb{N}$ when the $n$ quantiles are computed on mutually independent
   i.i.d. subsamples.

## Main declarations

- `Papers.«arxiv-2508.18201».tendsto_measureReal_firstStageCompression_bahadur_remainder`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_firstStageCompression`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_firstStageCompression_of_continuous_cdf`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_firstStageCompression_fin_one`
- `Papers.«arxiv-2508.18201».indepSubsampleFirstStageCompression`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_indepSubsampleFirstStageCompression`

## Source correspondence

- Section 3.3 (`\label{eq: Asdist of quantiles}`, `\label{eq:Ascov matrix quantiles}`,
  `main_rough.tex` lines 1188–1198) and Appendix A.4 (`\label{eq: asdist test sample quantiles}`,
  `main_rough.tex` lines 1641–1650).

## Formalization notes

See `README.md#formalization-notes` (Item 2): on a single shared i.i.d. sample, the joint
asymptotic covariance of `firstStageCompression n` is `tsFullQuantileCov n f_q`
(`tendstoInDistribution_firstStageCompression`), which coincides with `tsDiagonalQuantileCov n f_q`
for $n = 1$ (`tendstoInDistribution_firstStageCompression_fin_one`) or on $n$ independent
subsamples (`tendstoInDistribution_indepSubsampleFirstStageCompression`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### 1. Unconditional General-$n$ Shared-Sample First-Stage Quantile Vector CLT -/

section SharedSampleFirstStageClt

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem abs_sub_indicator_le_one {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (s : Set ℝ) (u : ℝ) :
    |γ - s.indicator (1 : ℝ → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · simp only [Set.indicator_of_mem hu, Pi.one_apply, abs_le]
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  · simp only [Set.indicator_of_notMem hu, sub_zero, abs_le]
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

private theorem integrable_indicator_Iic_comp (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    Integrable (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) P :=
  Integrable.of_mem_Icc 0 1 ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable hY)
    (ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y ω)⟩)

private theorem integral_indicator_Iic_eq_cdf_map (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    (∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = cdf (P.map Y) x := by
  have h_meas : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]⟩
  rw [← integral_map hY h_meas.aestronglyMeasurable]
  change (∫ u, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) u ∂(P.map Y)) = cdf (P.map Y) x
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

private theorem inv_sqrt_mul_sub_eq_sqrt_mul {N : ℕ} (S c : ℝ) :
    (√(N : ℝ))⁻¹ * (S - (N : ℝ) * c) = √(N : ℝ) * ((N : ℝ)⁻¹ * S - c) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [hsqrt_ne, hN_pos.ne']; ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring

private theorem eval_finsetSum_euclideanSpace {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.cons_induction <;> simp [*]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    simpa only [add_zero] using
      (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem measureReal_subset_biUnion_le {α : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} {s : Finset α} {B : α → Set Ω} (hsub : E ⊆ ⋃ k ∈ s, B k) :
    P.real E ≤ ∑ k ∈ s, P.real (B k) := by
  have hle : P E ≤ ∑ k ∈ s, P (B k) := (measure_mono hsub).trans (measure_biUnion_finset_le s B)
  have hsum_ne_top : (∑ k ∈ s, P (B k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top P (B k)
  refine (ENNReal.toReal_mono hsum_ne_top hle).trans_eq ?_
  rw [ENNReal.toReal_sum fun k _ ↦ measure_ne_top P (B k)]; rfl

private theorem strictMono_quantile_of_cdf_eq {n : ℕ} {μ : Measure ℝ} {q : Fin n → ℝ}
    (hq_cdf : ∀ k : Fin n, cdf μ (q k) = quantileLevel n k) : StrictMono q := fun j k hjk ↦ by
  by_contra hnot
  have hle : cdf μ (q k) ≤ cdf μ (q j) := monotone_cdf μ (le_of_not_gt hnot)
  rw [hq_cdf k, hq_cdf j] at hle
  exact not_lt_of_ge hle (strictMono_quantileLevel n hjk)

private theorem tendstoInDistribution_shared_bahadur_vec (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) {Y₀ : ℕ → Ω → ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) {q f_q : Fin n → ℝ}
    (hf_q : ∀ k, 0 < f_q k) (hq_cdf : ∀ k, cdf (P.map (Y₀ 0)) (q k) = quantileLevel n k) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun k : Fin n ↦
      Real.sqrt (N : ℝ) * (quantileLevel n k -
        tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω) (q k)) / f_q k))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)) := by
  have hq_mono : Monotone q := (strictMono_quantile_of_cdf_eq hq_cdf).monotone
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ WithLp.toLp 2 (fun k : Fin n ↦
    (quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) u) / f_q k)
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦
        (measurable_const.sub (measurable_const.indicator measurableSet_Iic)).div_const (f_q k))
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦ φ (Y₀ i ω)
  let C : ℝ := ∑ k : Fin n, (1 / f_q k) ^ 2
  have hX_Lp : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hφ_meas.comp_aemeasurable
      (h_ident 0).aemeasurable_fst).aestronglyMeasurable (Real.sqrt C) (ae_of_all _ fun ω ↦ ?_)
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have h_ind := abs_sub_indicator_le_one (quantileLevel_mem_Ioo n k) (Set.Iic (q k)) (Y₀ 0 ω)
    change ‖(quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y₀ 0 ω)) / f_q k‖ ^ 2 ≤
      (1 / f_q k) ^ 2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hf_q k)]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hf_q k).le)
      ((div_le_div_iff_of_pos_right (hf_q k)).mpr h_ind) 2
  have hcoord_Lp (r : Fin n) : MemLp (fun ω ↦ X 0 ω r) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hX_Lp
  have hcoord_mean (r : Fin n) : ∫ ω, X 0 ω r ∂P = 0 := by
    change ∫ ω, (quantileLevel n r - (Set.Iic (q r)).indicator (1 : ℝ → ℝ) (Y₀ 0 ω)) / f_q r ∂P = 0
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (integrable_const _)
      (integrable_indicator_Iic_comp P (h_ident 0).aemeasurable_fst (q r)),
      integral_const, probReal_univ, one_smul,
      integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst (q r), hq_cdf r,
      sub_self, zero_mul]
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := by
    ext r
    have h_proj := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      (hX_Lp.integrable one_le_two)
    change ∫ ω, X 0 ω r ∂P = (∫ ω, X 0 ω ∂P) r at h_proj
    simpa [← h_proj] using hcoord_mean r
  have hX_cov : TauCeti.covMatrix (P.map (X 0)) = tsFullQuantileCov n f_q := by
    ext j k
    rw [covMatrix_map_apply hX_Lp j k, covariance_eq_sub (hcoord_Lp j) (hcoord_Lp k)]
    change (∫ ω, X 0 ω j * X 0 ω k ∂P) - (∫ ω, X 0 ω j ∂P) * (∫ ω, X 0 ω k ∂P) = _
    rw [hcoord_mean j, hcoord_mean k, mul_zero, sub_zero]
    let I_ind : Fin n → Ω → ℝ := fun r ω ↦ (Set.Iic (q r)).indicator (1 : ℝ → ℝ) (Y₀ 0 ω)
    have hI_int (r : Fin n) : Integrable (I_ind r) P :=
      integrable_indicator_Iic_comp P (h_ident 0).aemeasurable_fst (q r)
    have hI_mean (r : Fin n) : ∫ ω, I_ind r ω ∂P = quantileLevel n r :=
      (integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst (q r)).trans (hq_cdf r)
    have hprod_eq : (fun ω ↦ X 0 ω j * X 0 ω k) = fun ω ↦ (f_q j * f_q k)⁻¹ *
        (quantileLevel n j * quantileLevel n k - quantileLevel n j * I_ind k ω -
          quantileLevel n k * I_ind j ω + I_ind (min j k) ω) := by
      ext ω
      have hI_mul : I_ind j ω * I_ind k ω = I_ind (min j k) ω := by
        dsimp only [I_ind]; rw [hq_mono.map_min]
        by_cases hj : Y₀ 0 ω ≤ q j <;> by_cases hk : Y₀ 0 ω ≤ q k <;>
          simp [Set.indicator, hj, hk]
      change ((quantileLevel n j - I_ind j ω) / f_q j) *
        ((quantileLevel n k - I_ind k ω) / f_q k) = _
      have hsub_mul : (quantileLevel n j - I_ind j ω) * (quantileLevel n k - I_ind k ω) =
          quantileLevel n j * quantileLevel n k - quantileLevel n j * I_ind k ω -
            quantileLevel n k * I_ind j ω + I_ind j ω * I_ind k ω := by ring
      rw [div_mul_div_comm, div_eq_inv_mul, hsub_mul, hI_mul]
    rw [hprod_eq, integral_const_mul]
    have hint1 : Integrable (fun ω ↦ quantileLevel n j * quantileLevel n k -
        quantileLevel n j * I_ind k ω) P :=
      (integrable_const _).sub ((hI_int k).const_mul _)
    have hint2 : Integrable (fun ω ↦ quantileLevel n j * quantileLevel n k -
        quantileLevel n j * I_ind k ω - quantileLevel n k * I_ind j ω) P :=
      hint1.sub ((hI_int j).const_mul _)
    rw [integral_add hint2 (hI_int (min j k)), integral_sub hint1 ((hI_int j).const_mul _),
      integral_sub (integrable_const _) ((hI_int k).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, hI_mean k, hI_mean j, hI_mean (min j k),
      (strictMono_quantileLevel n).monotone.map_min, tsFullQuantileCov_apply, div_eq_inv_mul]
    ring
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (tsFullQuantileCov n f_q)) (Z := id)
    (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)) (fun i ↦ (h_ident i).comp hφ_meas)
    hX_Lp (hX_cov ▸ HasLaw.id)
  dsimp only [Function.comp_def] at hclt
  have h_eq : (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ •
        (∑ i ∈ Finset.range N, X i ω - (N : ℝ) • ∫ ω', X 0 ω' ∂P)) =
      fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun k : Fin n ↦
        √(N : ℝ) * (quantileLevel n k -
          tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω) (q k)) / f_q k) := by
    ext N ω k; rw [hX_mean, smul_zero, sub_zero]
    simp only [PiLp.smul_apply, smul_eq_mul, tsEmpiricalCdf_apply]
    rw [eval_finsetSum_euclideanSpace (Finset.range N) (fun i ↦ X i ω) k,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω k) N]
    change (√(N : ℝ))⁻¹ * ∑ i : Fin N,
        (quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y₀ i ω)) / f_q k =
      √(N : ℝ) * (quantileLevel n k -
        (N : ℝ)⁻¹ * ∑ j : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y₀ j ω)) / f_q k
    simp_rw [div_eq_mul_inv (a := quantileLevel n k - _)]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have h_neg : (N : ℝ) * quantileLevel n k -
        ∑ x : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y₀ x ω) =
        -(∑ x : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y₀ x ω) -
          (N : ℝ) * quantileLevel n k) := by ring
    rw [h_neg, mul_neg, inv_sqrt_mul_sub_eq_sqrt_mul]
    ring
  rwa [← h_eq]

/-- **Multivariate Ghosh–Bahadur Weak Linear Representation**: for any `n : ℕ` and i.i.d.
observations `Y₀ : ℕ → Ω → ℝ`, the Euclidean norm of the $\sqrt{N}$-scaled difference between
`firstStageCompression n` and its Bahadur linear approximation converges to $0$ in probability. -/
theorem tendsto_measureReal_firstStageCompression_bahadur_remainder
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {Y₀ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    {f_q : Fin n → ℝ} (hf_q : ∀ k, 0 < f_q k)
    (hq_cdf : ∀ k, cdf (P.map (Y₀ 0))
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k)) = quantileLevel n k)
    (hderiv : ∀ k, HasDerivAt (cdf (P.map (Y₀ 0))) (f_q k)
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
      dist (Real.sqrt (N : ℝ) • (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) -
          targetQuantileVec n (P.map (Y₀ 0))))
        (WithLp.toLp 2 (fun k : Fin n ↦ Real.sqrt (N : ℝ) *
          (quantileLevel n k - tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω)
            (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k))) / f_q k))}) atTop (𝓝 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp (N : ℕ) : {ω | ε ≤
        dist (Real.sqrt (N : ℝ) • (firstStageCompression 0 (fun j : Fin N ↦ Y₀ j ω) -
            targetQuantileVec 0 (P.map (Y₀ 0))))
          (WithLp.toLp 2 (fun k : Fin 0 ↦ Real.sqrt (N : ℝ) *
            (quantileLevel 0 k - tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω)
              (populationQuantile (P.map (Y₀ 0)) (quantileLevel 0 k))) / f_q k))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Subsingleton.elim (Real.sqrt (N : ℝ) • _) (WithLp.toLp 2 _), dist_self]; exact hε
    simp only [hemp, measureReal_empty, tendsto_const_nhds]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let δ : ℝ := ε / Real.sqrt (n : ℝ)
    have hδ : 0 < δ := div_pos hε hsqrt_n_pos
    let q : Fin n → ℝ := fun k ↦ populationQuantile (P.map (Y₀ 0)) (quantileLevel n k)
    have h_sum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
        P.real {ω | δ ≤ |Real.sqrt (N : ℝ) *
          (sampleQuantile (fun j : Fin N ↦ Y₀ j ω) (quantileLevel n k) - q k) -
          Real.sqrt (N : ℝ) * (quantileLevel n k -
            tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω) (q k)) / f_q k|}) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun k _ ↦
        tendsto_measureReal_bahadur_remainder P h_indep h_ident
          (quantileLevel_mem_Ioo n k) (hf_q k) (hq_cdf k) (hderiv k) hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) h_sum_zero
    refine measureReal_subset_biUnion_le P fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, dist_eq_norm] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsq_le : ‖Real.sqrt (N : ℝ) • (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) -
          targetQuantileVec n (P.map (Y₀ 0))) -
        WithLp.toLp 2 (fun k : Fin n ↦ Real.sqrt (N : ℝ) *
          (quantileLevel n k - tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω) (q k)) / f_q k)‖ ^ 2 <
        ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (k : Fin n) (_ : k ∈ (Finset.univ : Finset (Fin n))) :
          ‖(Real.sqrt (N : ℝ) • (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) -
              targetQuantileVec n (P.map (Y₀ 0))) -
            WithLp.toLp 2 (fun k : Fin n ↦ Real.sqrt (N : ℝ) *
              (quantileLevel n k - tsEmpiricalCdf (fun j : Fin N ↦ Y₀ j ω) (q k)) / f_q k))
            k‖ ^ 2 < δ ^ 2 := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, firstStageCompression_apply,
          targetQuantileVec_apply, Real.norm_eq_abs]
        have hk_lt := hnot k (Finset.mem_univ k)
        dsimp only [q] at hk_lt
        exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hδ]; exact hk_lt)
      have hsum_lt := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) hterm
      refine hsum_lt.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    exact not_lt_of_ge (pow_le_pow_left₀ hε.le hω 2) hsq_le

/-- **Unconditional General-$n$ Shared-Sample First-Stage Quantile Vector Central Limit Theorem**:
for any $n \in \mathbb{N}$ and i.i.d. observations `Y₀ : ℕ → Ω → ℝ` under `P` with positive CDF
derivatives `f_q k > 0` at the population quantiles `q_k`,
$\sqrt{N}(\boldsymbol{h}_N(\boldsymbol{y}_N^{(0)}) - \boldsymbol{h}^{(0)}(\boldsymbol{\gamma}_n))
\xrightarrow{d} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathrm{full}})$. -/
theorem tendstoInDistribution_firstStageCompression (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) {Y₀ : ℕ → Ω → ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) {f_q : Fin n → ℝ}
    (hf_q : ∀ k, 0 < f_q k)
    (hq_cdf : ∀ k, cdf (P.map (Y₀ 0))
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k)) = quantileLevel n k)
    (hderiv : ∀ k, HasDerivAt (cdf (P.map (Y₀ 0))) (f_q k)
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)) := by
  have hW := tendstoInDistribution_shared_bahadur_vec P n h_indep h_ident hf_q hq_cdf
  have hV_aem (N : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0)))) P :=
    (measurable_const_smul _).comp_aemeasurable
      (((measurable_firstStageCompression n).sub measurable_const).comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ (h_ident j).aemeasurable_fst))
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hW hV_aem fun ε hε ↦
    tendsto_measureReal_firstStageCompression_bahadur_remainder P n h_indep h_ident
      hf_q hq_cdf hderiv hε

/-- Specialization of `tendstoInDistribution_firstStageCompression` under continuous CDF
(`Continuous (cdf (P.map (Y₀ 0)))`), discharging `hq_cdf` automatically. -/
theorem tendstoInDistribution_firstStageCompression_of_continuous_cdf
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {Y₀ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_cont : Continuous (cdf (P.map (Y₀ 0)))) {f_q : Fin n → ℝ} (hf_q : ∀ k, 0 < f_q k)
    (hderiv : ∀ k, HasDerivAt (cdf (P.map (Y₀ 0))) (f_q k)
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel n k))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)) := by
  have : IsProbabilityMeasure (P.map (Y₀ 0)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable (h_ident 0).aemeasurable_fst MeasurableSet.univ]⟩
  exact tendstoInDistribution_firstStageCompression P n h_indep h_ident hf_q
    (fun k ↦ cdf_populationQuantile (P.map (Y₀ 0)) h_cont
      (quantileLevel_pos n k) (quantileLevel_lt_one n k)) hderiv

/-- **Unconditional Single-Quantile ($n = 1$) First-Stage Central Limit Theorem** (where
`tsFullQuantileCov 1 f_q = tsDiagonalQuantileCov 1 f_q`). -/
theorem tendstoInDistribution_firstStageCompression_fin_one
    (P : Measure Ω) [IsProbabilityMeasure P] {Y₀ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    {f_q : Fin 1 → ℝ} (hf_q : 0 < f_q 0)
    (hq : cdf (P.map (Y₀ 0)) (populationQuantile (P.map (Y₀ 0)) (quantileLevel 1 0)) =
      quantileLevel 1 0)
    (hderiv : HasDerivAt (cdf (P.map (Y₀ 0))) (f_q 0)
      (populationQuantile (P.map (Y₀ 0)) (quantileLevel 1 0))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression 1 (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec 1 (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsDiagonalQuantileCov 1 f_q)) := by
  rw [← tsFullQuantileCov_fin_one_eq_tsDiagonalQuantileCov f_q]
  exact tendstoInDistribution_firstStageCompression P 1 h_indep h_ident
    (fun k ↦ Subsingleton.elim k 0 ▸ hf_q)
    (fun k ↦ Subsingleton.elim k 0 ▸ hq)
    (fun k ↦ Subsingleton.elim k 0 ▸ hderiv)

end SharedSampleFirstStageClt

/-! ### 2. Independent-Subsamples General-$n$ Diagonal-Covariance First-Stage CLT -/

section IndepSubsamplesFirstStageClt

variable {Ω : Type*} [MeasurableSpace Ω]

/-- First-stage quantile compression vector computed from $n$ separate subsample vectors
`y_sub : Fin n → Fin N → ℝ`, evaluating the $k$-th quantile on the $k$-th subsample. -/
def indepSubsampleFirstStageCompression (n : ℕ) {N : ℕ} (y_sub : Fin n → Fin N → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ sampleQuantile (y_sub k) (quantileLevel n k))
/-- Unfolding of `indepSubsampleFirstStageCompression`. -/
theorem indepSubsampleFirstStageCompression_def (n : ℕ) {N : ℕ} (y_sub : Fin n → Fin N → ℝ) :
    indepSubsampleFirstStageCompression n y_sub =
      WithLp.toLp 2 (fun k : Fin n ↦ sampleQuantile (y_sub k) (quantileLevel n k)) := by rfl
/-- Coordinate evaluation of `indepSubsampleFirstStageCompression`. -/
@[simp, grind =]
theorem indepSubsampleFirstStageCompression_apply (n : ℕ) {N : ℕ} (y_sub : Fin n → Fin N → ℝ)
    (k : Fin n) :
    indepSubsampleFirstStageCompression n y_sub k =
      sampleQuantile (y_sub k) (quantileLevel n k) := by rfl
/-- Measurability of `indepSubsampleFirstStageCompression n`. -/
@[fun_prop]
theorem measurable_indepSubsampleFirstStageCompression (n : ℕ) {N : ℕ} :
    Measurable (indepSubsampleFirstStageCompression n (N := N)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun k ↦ (measurable_sampleQuantile (quantileLevel n k)).comp
      (measurable_pi_apply k))

/-- **Independent-Subsamples First-Stage Quantile Vector Central Limit Theorem**: when the $n$
sample quantiles are computed on $n$ mutually independent i.i.d. subsamples `Y_sub : Fin n → ℕ →
Ω → ℝ` sharing a common marginal law `μ`, the joint asymptotic covariance is the diagonal matrix
`tsDiagonalQuantileCov n f_q` of Eq. (28). -/
theorem tendstoInDistribution_indepSubsampleFirstStageCompression
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {Y_sub : Fin n → ℕ → Ω → ℝ} {μ : Measure ℝ}
    (h_step_indep : iIndepFun (fun (i : ℕ) ω (k : Fin n) ↦ Y_sub k i ω) P)
    (h_coord_indep : iIndepFun (fun k : Fin n ↦ Y_sub k 0) P)
    (h_step_ident : ∀ i, IdentDistrib (fun ω (k : Fin n) ↦ Y_sub k i ω)
      (fun ω (k : Fin n) ↦ Y_sub k 0 ω) P P)
    (h_law : ∀ k : Fin n, P.map (Y_sub k 0) = μ)
    {f_q : Fin n → ℝ} (hf_q : ∀ k, 0 < f_q k)
    (hq_cdf : ∀ k, cdf μ (populationQuantile μ (quantileLevel n k)) = quantileLevel n k)
    (hderiv : ∀ k, HasDerivAt (cdf μ) (f_q k) (populationQuantile μ (quantileLevel n k))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω) -
        targetQuantileVec n μ))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsDiagonalQuantileCov n f_q)) := by
  let q : Fin n → ℝ := fun k ↦ populationQuantile μ (quantileLevel n k)
  let ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ WithLp.toLp 2 (fun k : Fin n ↦
    (quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (u k)) / f_q k)
  have hψ_meas : Measurable ψ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦
        ((measurable_const.sub ((measurable_const.indicator measurableSet_Iic).comp
          (measurable_pi_apply k))).div_const (f_q k)))
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦ ψ (fun k ↦ Y_sub k i ω)
  have hY0_aem (k : Fin n) : AEMeasurable (Y_sub k 0) P :=
    ((measurable_pi_apply k).comp_aemeasurable (h_step_ident 0).aemeasurable_fst)
  let C : ℝ := ∑ k : Fin n, (1 / f_q k) ^ 2
  have hX_Lp : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hψ_meas.comp_aemeasurable
      (h_step_ident 0).aemeasurable_fst).aestronglyMeasurable (Real.sqrt C) (ae_of_all _ fun ω ↦ ?_)
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have h_ind := abs_sub_indicator_le_one (quantileLevel_mem_Ioo n k) (Set.Iic (q k)) (Y_sub k 0 ω)
    change ‖(quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y_sub k 0 ω)) / f_q k‖ ^ 2
      ≤ (1 / f_q k) ^ 2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hf_q k)]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hf_q k).le)
      ((div_le_div_iff_of_pos_right (hf_q k)).mpr h_ind) 2
  have hcoord_Lp (r : Fin n) : MemLp (fun ω ↦ X 0 ω r) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hX_Lp
  have hcoord_mean (r : Fin n) : ∫ ω, X 0 ω r ∂P = 0 := by
    change ∫ ω,
      (quantileLevel n r - (Set.Iic (q r)).indicator (1 : ℝ → ℝ) (Y_sub r 0 ω)) / f_q r ∂P = 0
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (integrable_const _)
      (integrable_indicator_Iic_comp P (hY0_aem r) (q r)),
      integral_const, probReal_univ, one_smul,
      integral_indicator_Iic_eq_cdf_map P (hY0_aem r) (q r), h_law r, hq_cdf r,
      sub_self, zero_mul]
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := by
    ext r
    have h_proj := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      (hX_Lp.integrable one_le_two)
    change ∫ ω, X 0 ω r ∂P = (∫ ω, X 0 ω ∂P) r at h_proj
    simpa [← h_proj] using hcoord_mean r
  have hX_cov : TauCeti.covMatrix (P.map (X 0)) = tsDiagonalQuantileCov n f_q := by
    ext j k
    rw [covMatrix_map_apply hX_Lp j k]
    by_cases hjk : j = k
    · subst hjk
      rw [tsDiagonalQuantileCov_apply_self, covariance_self (hcoord_Lp j).aemeasurable,
        variance_eq_sub (hcoord_Lp j)]
      simp only [Pi.pow_apply, hcoord_mean j, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]
      let g : ℝ → ℝ := fun u ↦
        (quantileLevel n j - (Set.Iic (q j)).indicator (1 : ℝ → ℝ) u) / f_q j
      have hsq_pt (ω : Ω) : (g (Y_sub j 0 ω)) ^ 2 = (f_q j)⁻¹ ^ 2 *
          ((quantileLevel n j) ^ 2 - 2 * quantileLevel n j *
            (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y_sub j 0 ω) +
            (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y_sub j 0 ω)) := by
        dsimp only [g]
        by_cases h : Y_sub j 0 ω ≤ q j <;> simp [Set.indicator, h, div_eq_mul_inv] <;> ring
      change (∫ ω, (g (Y_sub j 0 ω)) ^ 2 ∂P) = quantileAsymptoticVar (quantileLevel n j) (f_q j)
      simp_rw [hsq_pt]
      have hI := integrable_indicator_Iic_comp P (hY0_aem j) (q j)
      have hint1 : Integrable (fun ω ↦ (quantileLevel n j) ^ 2 - 2 * quantileLevel n j *
          (Set.Iic (q j)).indicator (1 : ℝ → ℝ) (Y_sub j 0 ω)) P :=
        (integrable_const _).sub (hI.const_mul _)
      rw [integral_const_mul, integral_add hint1 hI, integral_sub (integrable_const _)
        (hI.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_Iic_eq_cdf_map P (hY0_aem j) (q j), h_law j, hq_cdf j,
        quantileAsymptoticVar_apply, div_eq_inv_mul, inv_pow]
      ring
    · rw [tsDiagonalQuantileCov_apply_of_ne n f_q hjk]
      let gj : ℝ → ℝ := fun u ↦
        (quantileLevel n j - (Set.Iic (q j)).indicator (1 : ℝ → ℝ) u) / f_q j
      let gk : ℝ → ℝ := fun u ↦
        (quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) u) / f_q k
      have hgj : Measurable gj :=
        (measurable_const.sub (measurable_const.indicator measurableSet_Iic)).div_const (f_q j)
      have hgk : Measurable gk :=
        (measurable_const.sub (measurable_const.indicator measurableSet_Iic)).div_const (f_q k)
      exact ((h_coord_indep.indepFun hjk).comp hgj hgk).covariance_eq_zero
        (hcoord_Lp j) (hcoord_Lp k)
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (tsDiagonalQuantileCov n f_q)) (Z := id)
    (h_step_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)) (fun i ↦ (h_step_ident i).comp hψ_meas)
    hX_Lp (hX_cov ▸ HasLaw.id)
  dsimp only [Function.comp_def] at hclt
  have h_eq : (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ •
        (∑ i ∈ Finset.range N, X i ω - (N : ℝ) • ∫ ω', X 0 ω' ∂P)) =
      fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun k : Fin n ↦
        √(N : ℝ) * (quantileLevel n k -
          tsEmpiricalCdf (fun j : Fin N ↦ Y_sub k j ω) (q k)) / f_q k) := by
    ext N ω k; rw [hX_mean, smul_zero, sub_zero]
    simp only [PiLp.smul_apply, smul_eq_mul, tsEmpiricalCdf_apply]
    rw [eval_finsetSum_euclideanSpace (Finset.range N) (fun i ↦ X i ω) k,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω k) N]
    change (√(N : ℝ))⁻¹ * ∑ i : Fin N,
        (quantileLevel n k - (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y_sub k i ω)) / f_q k =
      √(N : ℝ) * (quantileLevel n k -
        (N : ℝ)⁻¹ * ∑ j : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y_sub k j ω)) / f_q k
    simp_rw [div_eq_mul_inv (a := quantileLevel n k - _)]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have h_neg : (N : ℝ) * quantileLevel n k -
        ∑ x : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y_sub k x ω) =
        -(∑ x : Fin N, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (Y_sub k x ω) -
          (N : ℝ) * quantileLevel n k) := by ring
    rw [h_neg, mul_neg, inv_sqrt_mul_sub_eq_sqrt_mul]
    ring
  rw [h_eq] at hclt
  have hV_aem (N : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt (N : ℝ) •
      (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω) -
        targetQuantileVec n μ)) P :=
    (measurable_const_smul _).comp_aemeasurable
      (((measurable_indepSubsampleFirstStageCompression n).sub measurable_const).comp_aemeasurable
        (AEMeasurable.of_eval fun k ↦ AEMeasurable.of_eval fun j ↦
          ((measurable_pi_apply k).comp_aemeasurable (h_step_ident j).aemeasurable_fst)))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hV_aem fun ε hε ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp (N : ℕ) : {ω | ε ≤
        dist (Real.sqrt (N : ℝ) •
            (indepSubsampleFirstStageCompression 0 (fun k (j : Fin N) ↦ Y_sub k j ω) -
               targetQuantileVec 0 μ))
          (WithLp.toLp 2 (fun k : Fin 0 ↦ Real.sqrt (N : ℝ) *
            (quantileLevel 0 k - tsEmpiricalCdf (fun j : Fin N ↦ Y_sub k j ω) (q k)) / f_q k))} =
        ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Subsingleton.elim (Real.sqrt (N : ℝ) • _) (WithLp.toLp 2 _), dist_self]; exact hε
    simp only [hemp, measureReal_empty, tendsto_const_nhds]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let δ : ℝ := ε / Real.sqrt (n : ℝ)
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hn_pos)
    have hk_indep (k : Fin n) : iIndepFun (Y_sub k) P :=
      h_step_indep.comp (fun _ u ↦ u k) (fun _ ↦ measurable_pi_apply k)
    have hk_ident (k : Fin n) (j : ℕ) : IdentDistrib (Y_sub k j) (Y_sub k 0) P P :=
      (h_step_ident j).comp (measurable_pi_apply k)
    have h_sum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
        P.real {ω | δ ≤ |Real.sqrt (N : ℝ) *
          (sampleQuantile (fun j : Fin N ↦ Y_sub k j ω) (quantileLevel n k) - q k) -
          Real.sqrt (N : ℝ) * (quantileLevel n k -
            tsEmpiricalCdf (fun j : Fin N ↦ Y_sub k j ω) (q k)) / f_q k|}) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun k _ ↦
        tendsto_measureReal_bahadur_remainder P (hk_indep k) (hk_ident k)
          (quantileLevel_mem_Ioo n k) (hf_q k) (by rw [h_law k]; exact hq_cdf k)
          (by rw [h_law k]; exact hderiv k) hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) h_sum_zero
    refine measureReal_subset_biUnion_le P fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, dist_eq_norm] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsq_le : ‖Real.sqrt (N : ℝ) •
          (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω) -
            targetQuantileVec n μ) -
        WithLp.toLp 2 (fun k : Fin n ↦ Real.sqrt (N : ℝ) *
          (quantileLevel n k - tsEmpiricalCdf (fun j : Fin N ↦ Y_sub k j ω) (q k)) / f_q k)‖ ^ 2 <
        ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (k : Fin n) (_ : k ∈ (Finset.univ : Finset (Fin n))) :
          ‖(Real.sqrt (N : ℝ) •
              (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω) -
                targetQuantileVec n μ) -
            WithLp.toLp 2 (fun k : Fin n ↦ Real.sqrt (N : ℝ) *
              (quantileLevel n k - tsEmpiricalCdf (fun j : Fin N ↦ Y_sub k j ω) (q k)) / f_q k))
            k‖ ^ 2 < δ ^ 2 := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          indepSubsampleFirstStageCompression_apply, targetQuantileVec_apply, Real.norm_eq_abs]
        have hk_lt := hnot k (Finset.mem_univ k)
        dsimp only [q] at hk_lt
        exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hδ]; exact hk_lt)
      have hsum_lt := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) hterm
      refine hsum_lt.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    exact not_lt_of_ge (pow_le_pow_left₀ hε.le hω 2) hsq_le

end IndepSubsamplesFirstStageClt

end Papers.arxiv_2508_18201

end
