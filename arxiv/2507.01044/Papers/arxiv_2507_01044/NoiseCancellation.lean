module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2507_01044.CesaroEpigraph
public import Papers.arxiv_2507_01044.Equicontinuity
public import Papers.arxiv_2507_01044.ExponentialKernel
public import Papers.arxiv_2507_01044.LMSDecomposition
public import Papers.arxiv_2507_01044.Notation

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Sided Exponential Abelian Theorem and SLLN Noise Cancellation

This module formalizes the two-sided Abelian theorem for the exponential averaging kernel and the
almost-sure asymptotic noise cancellation from Section V ("The Least Mean Square criterion", lines
284–288) of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural
networks"* (`arXiv:2507.01044v1`), under standard Lean axioms:

1. **Symmetric partial-sum and finite-to-infinite kernel convergence**:
   `tendsto_symmIcc_atTop`, `tendsto_sum_symmIcc_atTop`, `tendsto_sum_kernelFinite_smul_atTop`,
   `tendsto_sum_sq_kernelFinite_atTop`, and `tendsto_integral_norm_sq_sum_kernelFinite_noise_atTop`.
2. **Two-sided vector Abelian theorem for `K_∞^α`**:
   `hasSum_two_mul_add_one_mul_pow`, `tendsto_tsum_kernelInfinite_of_tendsto_cesaro`,
   `summable_kernelInfinite_smul_of_bdd`, and `summable_kernelInfinite_smul_of_oneSided_cesaro`.
3. **SLLN-driven almost-sure asymptotic noise cancellation**:
   `ae_tendsto_symmCesaroMean_zero_of_iid`, `tendsto_tsum_kernelInfinite_noise_signal`,
   `tendsto_tsum_kernelInfinite_noise_signal_of_cesaro`, and the two-limit theorem
   `ae_tendsto_tsum_kernelInfinite_noise_signal_of_iid` establishing both the inner width limit
   `N → ∞` for every `α ∈ [0, 1)` and the outer Abelian limit `α ↑ 1⁻`.

## Source correspondence

* Section V, lines 280–288: `tendsto_symmIcc_atTop`, `tendsto_sum_symmIcc_atTop`,
  `tendsto_sum_kernelFinite_smul_atTop`, `tendsto_sum_sq_kernelFinite_atTop`,
  `tendsto_integral_norm_sq_sum_kernelFinite_noise_atTop`,
  `tendsto_tsum_kernelInfinite_of_tendsto_cesaro`, `ae_tendsto_symmCesaroMean_zero_of_iid`,
  `tendsto_tsum_kernelInfinite_noise_signal`, `tendsto_tsum_kernelInfinite_noise_signal_of_cesaro`,
  `ae_tendsto_tsum_kernelInfinite_noise_signal_of_iid`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset MeasureTheory ProbabilityTheory Function
open scoped RealInnerProductSpace

variable {p d s : ℕ}

theorem tendsto_symmIcc_atTop : Tendsto symmIcc atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN i hi ↦ ?_⟩
  rw [mem_symmIcc_iff_natAbs_le]
  exact (Finset.le_sup hi).trans hN

theorem tendsto_sum_symmIcc_atTop {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, f i) atTop (𝓝 (∑' i : ℤ, f i)) :=
  hf.hasSum.comp tendsto_symmIcc_atTop

/-- For `α ∈ [0, 1)` and `u : ℤ → E` such that `i ↦ K_∞^α(i) • u i` is summable, the finite
exponential-kernel averages `∑_{i=-N}^N K_N^α(i) • u i` converge as `N → ∞` to the infinite
exponential-kernel series `∑_{i ∈ ℤ} K_∞^α(i) • u i`. -/
theorem tendsto_sum_kernelFinite_smul_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {u : ℤ → E}
    (hsum : Summable (fun i : ℤ ↦ kernelInfinite α i • u i)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, kernelFinite α N i • u i)
      atTop (𝓝 (∑' i : ℤ, kernelInfinite α i • u i)) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · have hinf0 : kernelInfNormConst 0 = 1 := by norm_num [kernelInfNormConst_def]
    have htsum : (∑' i : ℤ, kernelInfinite 0 i • u i) = u 0 := by
      rw [tsum_eq_single (0 : ℤ)]
      · rw [kernelInfinite_zero, hinf0, one_smul]
      · intro i hi
        rw [kernelInfinite_def, zero_pow (Int.natAbs_ne_zero.mpr hi), mul_zero, zero_smul]
    have hfin (N : ℕ) : (∑ i ∈ symmIcc N, kernelFinite 0 N i • u i) = u 0 := by
      have hden : kernelDenominator 0 N = 1 := by
        rw [kernelDenominator_eq]
        have hzero : ∑ m ∈ Finset.Icc 1 N, (0 : ℝ) ^ m = 0 :=
          Finset.sum_eq_zero fun m hm ↦ zero_pow (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [hzero, mul_zero, add_zero]
      have hnorm : kernelNormConst 0 N = 1 := by rw [kernelNormConst_def, hden, inv_one]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [kernelFinite_zero, hnorm, one_smul]
      · intro i hi hne
        rw [kernelFinite_of_mem hi, zero_pow (Int.natAbs_ne_zero.mpr hne), mul_zero, zero_smul]
      · intro h0
        exact absurd (zero_mem_symmIcc N) h0
    rw [htsum]
    exact tendsto_const_nhds.congr fun N ↦ (hfin N).symm
  · have hc_pos : 0 < kernelInfNormConst α := kernelInfNormConst_pos hα0 hα1
    have hrew (N : ℕ) :
        (∑ i ∈ symmIcc N, kernelFinite α N i • u i) =
          (kernelNormConst α N / kernelInfNormConst α) •
            ∑ i ∈ symmIcc N, kernelInfinite α i • u i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [kernelFinite_of_mem hi, kernelInfinite_def, smul_smul]
      congr 1
      have hc_ne : kernelInfNormConst α ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]
    have hconst :
        Tendsto (fun N : ℕ ↦ kernelNormConst α N / kernelInfNormConst α) atTop (𝓝 1) := by
      have hdiv := (tendsto_kernelNormConst_atTop hα0 hα1).div_const (kernelInfNormConst α)
      rwa [div_self hc_pos.ne'] at hdiv
    have hsmul := hconst.smul (tendsto_sum_symmIcc_atTop hsum)
    rw [one_smul] at hsmul
    exact hsmul.congr fun N ↦ (hrew N).symm

/-- For `α ∈ [0, 1)`, the finite-width exponential kernel square sum `∑_{i=-N}^N K_N^α(i)²`
converges as `N → ∞` to `∑_{i ∈ ℤ} K_∞^α(i)² = (1 - α)(1 + α²) / (1 + α)³`. -/
theorem tendsto_sum_sq_kernelFinite_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2)
      atTop (𝓝 ((1 - α) * (1 + α ^ 2) / (1 + α) ^ 3)) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · have hfin (N : ℕ) : (∑ i ∈ symmIcc N, (kernelFinite 0 N i) ^ 2) = 1 := by
      have hden : kernelDenominator 0 N = 1 := by
        rw [kernelDenominator_closed_form (by norm_num : (0 : ℝ) ≠ 1) N]
        simp [zero_pow (Nat.succ_ne_zero N)]
      have hnorm : kernelNormConst 0 N = 1 := by rw [kernelNormConst_def, hden, inv_one]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [kernelFinite_zero, hnorm, one_pow]
      · intro i hi hne
        rw [kernelFinite_of_mem hi, zero_pow (Int.natAbs_ne_zero.mpr hne), mul_zero, sq, mul_zero]
      · intro h0
        exact absurd (zero_mem_symmIcc N) h0
    norm_num
    exact tendsto_const_nhds.congr fun N ↦ (hfin N).symm
  · have hc_pos : 0 < kernelInfNormConst α := kernelInfNormConst_pos hα0 hα1
    have hrew (N : ℕ) :
        (∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2) =
          (kernelNormConst α N / kernelInfNormConst α) ^ 2 *
            ∑ i ∈ symmIcc N, (kernelInfinite α i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [kernelFinite_of_mem hi, kernelInfinite_def]
      have hc_ne : kernelInfNormConst α ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]
    have hconst :
        Tendsto (fun N : ℕ ↦ (kernelNormConst α N / kernelInfNormConst α) ^ 2) atTop (𝓝 1) := by
      have hdiv := ((tendsto_kernelNormConst_atTop hα0 hα1).div_const (kernelInfNormConst α)).pow 2
      rwa [div_self hc_pos.ne', one_pow] at hdiv
    have hmul := hconst.mul (tendsto_sum_symmIcc_atTop (summable_sq_kernelInfinite hα0 hα1))
    rw [one_mul, tsum_sq_kernelInfinite hα0 hα1] at hmul
    exact hmul.congr fun N ↦ (hrew N).symm

/-- For pairwise independent identically distributed zero-mean `L²` noise `ξ : ℤ → Ω → ℝ^s` and
`α ∈ [0, 1)`, the expected squared norm of the finite-width exponential-kernel noise average
converges as `N → ∞` to `((1 - α)(1 + α²) / (1 + α)³) * E[‖ξ_0‖²]`. -/
theorem tendsto_integral_norm_sq_sum_kernelFinite_noise_atTop
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hind : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hInt : ∀ i, Integrable (ξ i) μ)
    (hIntSq : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ)
    (hident : ∀ i : ℤ, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hmean : ∀ i, (∫ ω, ξ i ω ∂μ) = 0) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 ∂μ)
      atTop (𝓝 (((1 - α) * (1 + α ^ 2) / (1 + α) ^ 3) * ∫ ω, ‖ξ 0 ω‖ ^ 2 ∂μ)) := by
  have hsq_eq (i : ℤ) : (∫ ω, ‖ξ i ω‖ ^ 2 ∂μ) = ∫ ω, ‖ξ 0 ω‖ ^ 2 ∂μ :=
    ((hident i).comp (continuous_norm.pow 2).measurable).integral_eq
  have hrew (N : ℕ) :
      (∫ ω, ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 ∂μ) =
        (∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2) * ∫ ω, ‖ξ 0 ω‖ ^ 2 ∂μ := by
    rw [integral_norm_sq_sum_kernelFinite_noise_of_indep μ α N ξ hind
      (fun i _ ↦ hInt i) (fun i _ ↦ hIntSq i) (fun i _ ↦ hmean i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsq_eq i]
  exact ((tendsto_sum_sq_kernelFinite_atTop hα0 hα1).mul_const _).congr fun N ↦ (hrew N).symm

private lemma sum_pow_natAbs_smul_symmIcc_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (u : ℤ → E) (N : ℕ) :
    (∑ i ∈ symmIcc N, (α ^ i.natAbs) • u i) =
      (1 - α) • (∑ m ∈ Finset.range N, (α ^ m) • ∑ i ∈ symmIcc m, u i) +
        (α ^ N) • ∑ i ∈ symmIcc N, u i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (symmIcc N) := by
      simp only [Finset.mem_insert, mem_symmIcc_iff]; omega
    have hnot2 : (N : ℤ) + 1 ∉ symmIcc N := by simp only [mem_symmIcc_iff]; omega
    have hneg_abs : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    have hpos_abs : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    have hS_succ :
        (∑ i ∈ symmIcc (N + 1), u i) =
          (∑ i ∈ symmIcc N, u i) + (u (-((N : ℤ) + 1)) + u ((N : ℤ) + 1)) := by
      rw [symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2]; abel
    have hstep :
        (1 - α) • ((α ^ N) • ∑ i ∈ symmIcc N, u i) =
          (α ^ N) • (∑ i ∈ symmIcc N, u i) - (α ^ (N + 1)) • (∑ i ∈ symmIcc N, u i) := by
      rw [sub_smul, one_smul, smul_smul, ← pow_succ']
    rw [hS_succ, symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      hneg_abs, hpos_abs, ih, Finset.sum_range_succ, smul_add, hstep, smul_add, smul_add]
    abel

private lemma sum_kernelInfinite_smul_symmIcc_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (u : ℤ → E) (N : ℕ) :
    (∑ i ∈ symmIcc N, kernelInfinite α i • u i) =
      (kernelInfNormConst α * (1 - α)) •
        (∑ m ∈ Finset.range N, (α ^ m) • ∑ i ∈ symmIcc m, u i) +
        kernelInfNormConst α • ((α ^ N) • ∑ i ∈ symmIcc N, u i) := by
  have hlhs :
      (∑ i ∈ symmIcc N, kernelInfinite α i • u i) =
        kernelInfNormConst α • ∑ i ∈ symmIcc N, (α ^ i.natAbs) • u i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [kernelInfinite_def, mul_smul]
  rw [hlhs, sum_pow_natAbs_smul_symmIcc_eq, smul_add, smul_smul]

theorem hasSum_two_mul_add_one_mul_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) * α ^ m) ((1 + α) / (1 - α) ^ 2) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hc_pos : 0 < kernelInfNormConst α * (1 - α) :=
    mul_pos (kernelInfNormConst_pos hα0 hα1) h1
  have hsum_u1 (N : ℕ) : (∑ i ∈ symmIcc N, (1 : ℝ)) = ((2 * N + 1 : ℕ) : ℝ) := by
    simp [card_symmIcc]
  have hid (N : ℕ) :
      (∑ i ∈ symmIcc N, kernelInfinite α i) =
        (kernelInfNormConst α * (1 - α)) *
          (∑ m ∈ Finset.range N, ((2 * m + 1 : ℕ) : ℝ) * α ^ m) +
          kernelInfNormConst α * (((2 * N + 1 : ℕ) : ℝ) * α ^ N) := by
    simpa [hsum_u1, mul_comm] using sum_kernelInfinite_smul_symmIcc_eq α (fun _ : ℤ ↦ (1 : ℝ)) N
  have hsummable : Summable (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) * α ^ m) := by
    refine summable_of_sum_range_le (c := (1 + α) / (1 - α) ^ 2)
      (fun m ↦ by positivity) (fun N ↦ ?_)
    have hle1 : (∑ i ∈ symmIcc N, kernelInfinite α i) ≤ 1 := by
      rw [sum_kernelInfinite_symmIcc hα0 hα1 N]
      have : 0 ≤ 2 * α ^ (N + 1) / (1 + α) := by positivity
      linarith
    have htail_nn : 0 ≤ kernelInfNormConst α * (((2 * N + 1 : ℕ) : ℝ) * α ^ N) := by
      have := kernelInfNormConst_nonneg hα0 hα1.le; positivity
    have hmul_le :
        (∑ m ∈ Finset.range N, ((2 * m + 1 : ℕ) : ℝ) * α ^ m) *
          (kernelInfNormConst α * (1 - α)) ≤ 1 := by
      linarith [hid N, hle1, htail_nn]
    rw [← le_div_iff₀ hc_pos] at hmul_le
    refine hmul_le.trans_eq ?_
    rw [kernelInfNormConst_def]; field_simp [h1.ne', h2.ne']
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, kernelInfinite α i) atTop (𝓝 1) := by
    simpa [tsum_kernelInfinite hα0 hα1] using
      tendsto_sum_symmIcc_atTop (summable_kernelInfinite hα0 hα1)
  have hlim_tail :
      Tendsto (fun N : ℕ ↦ kernelInfNormConst α * (((2 * N + 1 : ℕ) : ℝ) * α ^ N))
        atTop (𝓝 0) := by
    simpa using hsummable.tendsto_atTop_zero.const_mul (kernelInfNormConst α)
  have hlim_part :
      Tendsto (fun N : ℕ ↦
        (kernelInfNormConst α * (1 - α)) *
          (∑ m ∈ Finset.range N, ((2 * m + 1 : ℕ) : ℝ) * α ^ m))
        atTop (𝓝 1) := by
    have hsub := hlim_lhs.sub hlim_tail
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ by linarith [hid N]
  have hlim_sum :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((2 * m + 1 : ℕ) : ℝ) * α ^ m)
        atTop (𝓝 ((1 + α) / (1 - α) ^ 2)) := by
    have hdiv := hlim_part.div_const (kernelInfNormConst α * (1 - α))
    have hval : 1 / (kernelInfNormConst α * (1 - α)) = (1 + α) / (1 - α) ^ 2 := by
      rw [kernelInfNormConst_def]; field_simp [h1.ne', h2.ne']
    rw [hval] at hdiv
    exact hdiv.congr fun N ↦ mul_div_cancel_left₀ _ hc_pos.ne'
  exact hsummable.hasSum_iff_tendsto_nat.mpr hlim_sum

private lemma exists_norm_le_of_tendsto_atTop {E : Type*} [NormedAddCommGroup E]
    {v : ℕ → E} {L : E} (hv : Tendsto v atTop (𝓝 L)) :
    ∃ M ≥ 0, ∀ N : ℕ, ‖v N‖ ≤ M := by
  rcases (Metric.tendsto_atTop.mp hv) 1 zero_lt_one with ⟨N₀, hN₀⟩
  let B : ℝ := ∑ k ∈ Finset.range N₀, ‖v k‖ + (‖L‖ + 1)
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  refine ⟨B, hB0, fun N ↦ ?_⟩
  by_cases hN : N < N₀
  · have hle : ‖v N‖ ≤ ∑ k ∈ Finset.range N₀, ‖v k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hN)
    have : 0 ≤ ‖L‖ + 1 := by positivity
    linarith
  · push Not at hN
    have hdist : dist (v N) L < 1 := hN₀ N hN
    have hnorm : ‖v N‖ ≤ ‖L‖ + 1 := by
      calc
        ‖v N‖ = ‖(v N - L) + L‖ := by rw [sub_add_cancel]
        _ ≤ ‖v N - L‖ + ‖L‖ := norm_add_le _ _
        _ ≤ 1 + ‖L‖ := by rw [← dist_eq_norm]; linarith
        _ = ‖L‖ + 1 := add_comm _ _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖v k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith

private lemma tsum_kernelInfinite_eq_tsum_cesaro {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u : ℤ → E} {L : E}
    (hsum : Summable (fun i : ℤ ↦ kernelInfinite α i • u i))
    (hces : Tendsto (symmCesaroMean u) atTop (𝓝 L)) :
    Summable (fun m : ℕ ↦ ‖(α ^ m) • ∑ i ∈ symmIcc m, u i‖) ∧
      (∑' i : ℤ, kernelInfinite α i • u i) =
        (kernelInfNormConst α * (1 - α)) •
          ∑' m : ℕ, (α ^ m) • ∑ i ∈ symmIcc m, u i := by
  obtain ⟨M, _hM0, hM⟩ := exists_norm_le_of_tendsto_atTop hces
  have hS_bound (m : ℕ) : ‖∑ i ∈ symmIcc m, u i‖ ≤ ((2 * m + 1 : ℕ) : ℝ) * M := by
    have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : (∑ i ∈ symmIcc m, u i) = ((2 * m + 1 : ℕ) : ℝ) • symmCesaroMean u m := by
      rw [symmCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM m) (Nat.cast_nonneg _)
  have hweight_sum : Summable (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) * α ^ m) * M) :=
    (hasSum_two_mul_add_one_mul_pow hα0 hα1).summable.mul_right M
  have hterm_bound (m : ℕ) :
      ‖(α ^ m) • ∑ i ∈ symmIcc m, u i‖ ≤ (((2 * m + 1 : ℕ) : ℝ) * α ^ m) * M := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hα0 m)]
    calc
      α ^ m * ‖∑ i ∈ symmIcc m, u i‖ ≤ α ^ m * (((2 * m + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (hS_bound m) (pow_nonneg hα0 m)
      _ = (((2 * m + 1 : ℕ) : ℝ) * α ^ m) * M := by ring
  have hsummable_norm : Summable (fun m : ℕ ↦ ‖(α ^ m) • ∑ i ∈ symmIcc m, u i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hweight_sum
  have hsummable_S : Summable (fun m : ℕ ↦ (α ^ m) • ∑ i ∈ symmIcc m, u i) :=
    hsummable_norm.of_norm
  refine ⟨hsummable_norm, ?_⟩
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, kernelInfinite α i • u i)
        atTop (𝓝 (∑' i : ℤ, kernelInfinite α i • u i)) :=
    tendsto_sum_symmIcc_atTop hsum
  have hlim_tail :
      Tendsto (fun N : ℕ ↦ kernelInfNormConst α • ((α ^ N) • ∑ i ∈ symmIcc N, u i))
        atTop (𝓝 0) := by
    simpa using hsummable_S.tendsto_atTop_zero.const_smul (kernelInfNormConst α)
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦
        (kernelInfNormConst α * (1 - α)) •
          (∑ m ∈ Finset.range N, (α ^ m) • ∑ i ∈ symmIcc m, u i) +
          kernelInfNormConst α • ((α ^ N) • ∑ i ∈ symmIcc N, u i))
        atTop (𝓝 ((kernelInfNormConst α * (1 - α)) •
          ∑' m : ℕ, (α ^ m) • ∑ i ∈ symmIcc m, u i)) := by
    simpa using
      (hsummable_S.hasSum.tendsto_sum_nat.const_smul (kernelInfNormConst α * (1 - α))).add
        hlim_tail
  have hlim_rhs' :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ symmIcc N, kernelInfinite α i • u i)
        atTop (𝓝 ((kernelInfNormConst α * (1 - α)) •
          ∑' m : ℕ, (α ^ m) • ∑ i ∈ symmIcc m, u i)) :=
    hlim_rhs.congr fun N ↦ (sum_kernelInfinite_smul_symmIcc_eq α u N).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs'

private lemma eventually_nonneg_and_lt_one_nhdsWithin :
    ∀ᶠ α : ℝ in 𝓝[<] 1, 0 ≤ α ∧ α < 1 := by
  have hpos : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 ≤ α :=
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds zero_lt_one).mono fun _ h ↦ h.le)
  exact hpos.and self_mem_nhdsWithin

private lemma tendsto_tsum_kernelInfinite_zero_of_tendsto_cesaro_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℤ → E}
    (hsum : ∀ α : ℝ, 0 ≤ α → α < 1 → Summable (fun i : ℤ ↦ kernelInfinite α i • u i))
    (hces : Tendsto (symmCesaroMean u) atTop (𝓝 0)) :
    Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • u i) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases (Metric.tendsto_atTop.mp hces) (ε / 2) hε2 with ⟨N₀, hN₀⟩
  let C₀ : ℝ := ∑ m ∈ Finset.range N₀, ‖∑ i ∈ symmIcc m, u i‖
  have hfin_lim :
      Tendsto (fun α : ℝ ↦ (kernelInfNormConst α * (1 - α)) * C₀) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ ((1 - α) / (1 + α) * (1 - α)) * C₀) 1 := by
      refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) continuousAt_const
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hlim : Tendsto (fun α : ℝ ↦ (kernelInfNormConst α * (1 - α)) * C₀) (𝓝 1) (𝓝 0) := by
      simpa [kernelInfNormConst_def] using hcont.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  have hev_fin : ∀ᶠ α : ℝ in 𝓝[<] 1, |(kernelInfNormConst α * (1 - α)) * C₀| < ε / 2 := by
    exact ((Metric.tendsto_nhds.mp hfin_lim) (ε / 2) hε2).mono fun α hα ↦
      by simpa [Real.dist_eq] using hα
  filter_upwards [eventually_nonneg_and_lt_one_nhdsWithin, hev_fin] with α ⟨hα0, hα1⟩ hα_fin
  have h1 : 0 < 1 - α := by linarith
  have hc_nn : 0 ≤ kernelInfNormConst α * (1 - α) :=
    mul_nonneg (kernelInfNormConst_nonneg hα0 hα1.le) h1.le
  obtain ⟨hg_norm_sum, hrep_u⟩ :=
    tsum_kernelInfinite_eq_tsum_cesaro hα0 hα1 (hsum α hα0 hα1) hces
  let g : ℕ → E := fun m ↦ (α ^ m) • ∑ i ∈ symmIcc m, u i
  let w : ℕ → ℝ := fun m ↦ ((2 * m + 1 : ℕ) : ℝ) * α ^ m
  have hw_sum : Summable w := (hasSum_two_mul_add_one_mul_pow hα0 hα1).summable
  have hw_tsum : (kernelInfNormConst α * (1 - α)) * (∑' m : ℕ, w m) = 1 := by
    rw [(hasSum_two_mul_add_one_mul_pow hα0 hα1).tsum_eq, kernelInfNormConst_def]
    have h2 : 1 + α ≠ 0 := by linarith
    field_simp [h1.ne', h2]
  rw [dist_zero_right, hrep_u, norm_smul, Real.norm_of_nonneg hc_nn]
  have hsplit := hg_norm_sum.sum_add_tsum_compl (s := Finset.range N₀)
  change (∑ m ∈ Finset.range N₀, ‖g m‖) +
      (∑' m : {m : ℕ // m ∉ Finset.range N₀}, ‖g m.1‖) = ∑' m : ℕ, ‖g m‖ at hsplit
  have hfin_eq : (∑ m ∈ Finset.range N₀, ‖g m‖) ≤ C₀ := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hα0 m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hα0 hα1.le) (norm_nonneg _)).trans_eq (one_mul _)
  have htail_le :
      (∑' m : {m : ℕ // m ∉ Finset.range N₀}, ‖g m.1‖) ≤ (∑' m : ℕ, w m) * (ε / 2) := by
    have hsub_w : Summable (fun m : {m : ℕ // m ∉ Finset.range N₀} ↦ w m.1 * (ε / 2)) :=
      (hw_sum.subtype _).mul_right (ε / 2)
    calc
      (∑' m : {m : ℕ // m ∉ Finset.range N₀}, ‖g m.1‖)
          ≤ ∑' m : {m : ℕ // m ∉ Finset.range N₀}, w m.1 * (ε / 2) := by
        refine (hg_norm_sum.subtype _).tsum_le_tsum (fun m ↦ ?_) hsub_w
        have hm : N₀ ≤ m.1 := by have := m.2; rw [Finset.mem_range, not_lt] at this; exact this
        have hAm : ‖symmCesaroMean u m.1‖ ≤ ε / 2 := by
          simpa [dist_zero_right] using (hN₀ m.1 hm).le
        have hne : ((2 * m.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hSm : (∑ i ∈ symmIcc m.1, u i) =
            ((2 * m.1 + 1 : ℕ) : ℝ) • symmCesaroMean u m.1 := by
          rw [symmCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
        dsimp only [g, w]
        rw [hSm, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm (α ^ m.1)]
        exact mul_le_mul_of_nonneg_left hAm (by positivity)
      _ = (∑' m : {m : ℕ // m ∉ Finset.range N₀}, w m.1) * (ε / 2) := tsum_mul_right
      _ ≤ (∑' m : ℕ, w m) * (ε / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hε2.le
        have hsplit_w := hw_sum.sum_add_tsum_compl (s := Finset.range N₀)
        change (∑ m ∈ Finset.range N₀, w m) +
            (∑' m : {m : ℕ // m ∉ Finset.range N₀}, w m.1) = ∑' m : ℕ, w m at hsplit_w
        have hsum_w_nn : 0 ≤ ∑ m ∈ Finset.range N₀, w m :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp only [w]; positivity
        linarith
  have htsum_norm : ‖∑' m : ℕ, g m‖ ≤ C₀ + (∑' m : ℕ, w m) * (ε / 2) := by
    calc
      ‖∑' m : ℕ, g m‖ ≤ ∑' m : ℕ, ‖g m‖ := norm_tsum_le_tsum_norm hg_norm_sum
      _ = (∑ m ∈ Finset.range N₀, ‖g m‖) +
            ∑' m : {m : ℕ // m ∉ Finset.range N₀}, ‖g m.1‖ := hsplit.symm
      _ ≤ C₀ + (∑' m : ℕ, w m) * (ε / 2) := add_le_add hfin_eq htail_le
  have hfin_lt : (kernelInfNormConst α * (1 - α)) * C₀ < ε / 2 :=
    (le_abs_self _).trans_lt hα_fin
  have hstep1 :
      (kernelInfNormConst α * (1 - α)) * ‖∑' m : ℕ, g m‖ ≤
        (kernelInfNormConst α * (1 - α)) * C₀ + ε / 2 := by
    calc
      (kernelInfNormConst α * (1 - α)) * ‖∑' m : ℕ, g m‖
          ≤ (kernelInfNormConst α * (1 - α)) * (C₀ + (∑' m : ℕ, w m) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left htsum_norm hc_nn
      _ = (kernelInfNormConst α * (1 - α)) * C₀ +
            ((kernelInfNormConst α * (1 - α)) * ∑' m : ℕ, w m) * (ε / 2) := by ring
      _ = (kernelInfNormConst α * (1 - α)) * C₀ + ε / 2 := by rw [hw_tsum, one_mul]
  linarith

/-- **Two-Sided Vector Abelian Theorem for the Exponential Kernel `K_∞^α`**. -/
theorem tendsto_tsum_kernelInfinite_of_tendsto_cesaro
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℤ → E} {L : E}
    (hsum : ∀ α : ℝ, 0 ≤ α → α < 1 → Summable (fun i : ℤ ↦ kernelInfinite α i • u i))
    (hces : Tendsto (symmCesaroMean u) atTop (𝓝 L)) :
    Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • u i) (𝓝[<] 1) (𝓝 L) := by
  have hsum_sub :
      ∀ α : ℝ, 0 ≤ α → α < 1 → Summable (fun i : ℤ ↦ kernelInfinite α i • (u i - L)) :=
    fun α hα0 hα1 ↦
      ((hsum α hα0 hα1).sub ((summable_kernelInfinite hα0 hα1).smul_const L)).congr
        fun _ ↦ (smul_sub _ _ _).symm
  have hces_sub : Tendsto (symmCesaroMean (fun i ↦ u i - L)) atTop (𝓝 0) := by
    have hsub := hces.sub (tendsto_const_nhds (x := L))
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [symmCesaroMean_sub, symmCesaroMean_const]
  have hadd := (tendsto_tsum_kernelInfinite_zero_of_tendsto_cesaro_zero hsum_sub hces_sub).add
    (tendsto_const_nhds (x := L))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_nonneg_and_lt_one_nhdsWithin] with α ⟨hα0, hα1⟩
  have hL : HasSum (fun i : ℤ ↦ kernelInfinite α i • L) L := by
    simpa using (hasSum_kernelInfinite hα0 hα1).smul_const L
  have hdiff_eq :
      (fun i : ℤ ↦ kernelInfinite α i • (u i - L)) =
        fun i : ℤ ↦ kernelInfinite α i • u i - kernelInfinite α i • L := by
    ext i; exact smul_sub _ _ _
  rw [hdiff_eq, (hsum α hα0 hα1).tsum_sub hL.summable, hL.tsum_eq, sub_add_cancel]

theorem summable_kernelInfinite_smul_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {u : ℤ → E}
    (hM : ∀ i : ℤ, ‖u i‖ ≤ M) :
    Summable (fun i : ℤ ↦ kernelInfinite α i • u i) := by
  refine Summable.of_norm_bounded ((summable_kernelInfinite hα0 hα1).mul_right M) fun i ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i)]
  exact mul_le_mul_of_nonneg_left (hM i) (kernelInfinite_nonneg hα0 hα1.le i)

/-- **Automatic `K_∞^α`-Summability from One-Sided Cesàro Convergence**:
if both `n ↦ u (n + 1)` and `n ↦ u (-(n + 1))` have convergent one-sided Cesàro averages (in
particular, under the strong law of large numbers for i.i.d. integrable noise), then
`i ↦ kernelInfinite α i • u i` is summable for every `α ∈ [0, 1)`. -/
theorem summable_kernelInfinite_smul_of_oneSided_cesaro
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℤ → E} {Lpos Lneg : E}
    (hpos : Tendsto (oneSidedCesaroMean fun n : ℕ ↦ u ((n + 1 : ℕ) : ℤ)) atTop (𝓝 Lpos))
    (hneg : Tendsto (oneSidedCesaroMean fun n : ℕ ↦ u (-((n + 1 : ℕ) : ℤ))) atTop (𝓝 Lneg))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun i : ℤ ↦ kernelInfinite α i • u i) := by
  obtain ⟨M₁, _hM₁0, hM₁⟩ := exists_norm_le_of_tendsto_atTop hpos
  obtain ⟨M₂, _hM₂0, hM₂⟩ := exists_norm_le_of_tendsto_atTop hneg
  let M : ℝ := max (max M₁ M₂) ‖u 0‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_right _ _)
  have hbound_pos (n : ℕ) : ‖u ((n + 1 : ℕ) : ℤ)‖ ≤ (2 * (n + 1 : ℕ) : ℝ) * M := by
    let v : ℕ → E := fun k ↦ u ((k + 1 : ℕ) : ℤ)
    have hdiff : v n = (∑ k ∈ Finset.range (n + 1), v k) - ∑ k ∈ Finset.range n, v k := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have h1 : ‖∑ k ∈ Finset.range (n + 1), v k‖ ≤ ((n + 1 : ℕ) : ℝ) * M₁ := by
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ∑ k ∈ Finset.range (n + 1), v k =
          ((n + 1 : ℕ) : ℝ) • oneSidedCesaroMean v (n + 1) := by
        rw [oneSidedCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM₁ (n + 1)) (Nat.cast_nonneg _)
    have h2 : ‖∑ k ∈ Finset.range n, v k‖ ≤ (n : ℝ) * M₁ := by
      cases n with
      | zero => simp
      | succ m =>
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have heq : ∑ k ∈ Finset.range (m + 1), v k =
            ((m + 1 : ℕ) : ℝ) • oneSidedCesaroMean v (m + 1) := by
          rw [oneSidedCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hM₁ (m + 1)) (Nat.cast_nonneg _)
    have hM1M : M₁ ≤ M := (le_max_left M₁ M₂).trans (le_max_left _ _)
    calc
      ‖v n‖ ≤ ‖∑ k ∈ Finset.range (n + 1), v k‖ + ‖∑ k ∈ Finset.range n, v k‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * M₁ + (n : ℝ) * M₁ := add_le_add h1 h2
      _ ≤ (2 * (n + 1 : ℕ) : ℝ) * M := by push_cast; nlinarith
  have hbound_neg (n : ℕ) : ‖u (-((n + 1 : ℕ) : ℤ))‖ ≤ (2 * (n + 1 : ℕ) : ℝ) * M := by
    let v : ℕ → E := fun k ↦ u (-((k + 1 : ℕ) : ℤ))
    have hdiff : v n = (∑ k ∈ Finset.range (n + 1), v k) - ∑ k ∈ Finset.range n, v k := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have h1 : ‖∑ k ∈ Finset.range (n + 1), v k‖ ≤ ((n + 1 : ℕ) : ℝ) * M₂ := by
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ∑ k ∈ Finset.range (n + 1), v k =
          ((n + 1 : ℕ) : ℝ) • oneSidedCesaroMean v (n + 1) := by
        rw [oneSidedCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM₂ (n + 1)) (Nat.cast_nonneg _)
    have h2 : ‖∑ k ∈ Finset.range n, v k‖ ≤ (n : ℝ) * M₂ := by
      cases n with
      | zero => simp
      | succ m =>
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have heq : ∑ k ∈ Finset.range (m + 1), v k =
            ((m + 1 : ℕ) : ℝ) • oneSidedCesaroMean v (m + 1) := by
          rw [oneSidedCesaroMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hM₂ (m + 1)) (Nat.cast_nonneg _)
    have hM2M : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_left _ _)
    calc
      ‖v n‖ ≤ ‖∑ k ∈ Finset.range (n + 1), v k‖ + ‖∑ k ∈ Finset.range n, v k‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * M₂ + (n : ℝ) * M₂ := add_le_add h1 h2
      _ ≤ (2 * (n + 1 : ℕ) : ℝ) * M := by push_cast; nlinarith
  have hmaj_nat :
      Summable (fun m : ℕ ↦ kernelInfNormConst α * (((2 * m + 1 : ℕ) : ℝ) * α ^ m) * M) :=
    ((hasSum_two_mul_add_one_mul_pow hα0 hα1).summable.mul_left (kernelInfNormConst α)).mul_right M
  have hmaj_int :
      Summable (fun i : ℤ ↦
        kernelInfNormConst α * (((2 * i.natAbs + 1 : ℕ) : ℝ) * α ^ i.natAbs) * M) :=
    (HasSum.of_nat_of_neg (by simpa using hmaj_nat.hasSum)
      (by simpa using hmaj_nat.hasSum)).summable
  refine Summable.of_norm_bounded hmaj_int fun i ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i), kernelInfinite_def]
  have hu_le : ‖u i‖ ≤ ((2 * i.natAbs + 1 : ℕ) : ℝ) * M := by
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · cases n with
      | zero =>
        have h0 : ‖u 0‖ ≤ M := le_max_right (max M₁ M₂) ‖u 0‖
        simpa using h0
      | succ k =>
        refine (hbound_pos k).trans (mul_le_mul_of_nonneg_right ?_ hM0)
        simp only [Int.natAbs_natCast]; push_cast; linarith
    · cases n with
      | zero =>
        have h0 : ‖u 0‖ ≤ M := le_max_right (max M₁ M₂) ‖u 0‖
        simpa using h0
      | succ k =>
        refine (hbound_neg k).trans (mul_le_mul_of_nonneg_right ?_ hM0)
        simp only [Int.natAbs_neg, Int.natAbs_natCast]; push_cast; linarith
  calc
    kernelInfNormConst α * α ^ i.natAbs * ‖u i‖
      ≤ kernelInfNormConst α * α ^ i.natAbs * (((2 * i.natAbs + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hu_le
          (mul_nonneg (kernelInfNormConst_nonneg hα0 hα1.le) (pow_nonneg hα0 _))
    _ = kernelInfNormConst α * (((2 * i.natAbs + 1 : ℕ) : ℝ) * α ^ i.natAbs) * M := by ring

/-- **Almost-Sure Two-Sided Strong Law for i.i.d. Zero-Mean Noise**:
if `ξ : ℤ → Ω → ℝ^s` is pairwise independent, identically distributed, integrable, and zero-mean on
a probability space `(Ω, μ)`, then `∀ᵐ ω ∂μ`, both the symmetric Cesàro average
`symmCesaroMean (fun i ↦ ξ i ω) N` converges to `0` as `N → ∞`, and `i ↦ K_∞^α(i) • ξ i ω` is
summable for every `α ∈ [0, 1)`. -/
theorem ae_tendsto_symmCesaroMean_zero_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hInt : Integrable (ξ 0) μ)
    (hind : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hident : ∀ i : ℤ, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hmean : (∫ ω, ξ 0 ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ,
      Tendsto (symmCesaroMean fun i ↦ ξ i ω) atTop (𝓝 0) ∧
        ∀ α : ℝ, 0 ≤ α → α < 1 → Summable (fun i : ℤ ↦ kernelInfinite α i • ξ i ω) := by
  let ξPos : ℕ → Ω → EuclideanSpace ℝ (Fin s) := fun n ↦ ξ ((n + 1 : ℕ) : ℤ)
  let ξNeg : ℕ → Ω → EuclideanSpace ℝ (Fin s) := fun n ↦ ξ (-((n + 1 : ℕ) : ℤ))
  have hInt_pos : Integrable (ξPos 0) μ := (hident 1).integrable_iff.mpr hInt
  have hInt_neg : Integrable (ξNeg 0) μ := (hident (-1)).integrable_iff.mpr hInt
  have hind_pos : Pairwise ((· ⟂ᵢ[μ] ·) on ξPos) := fun m n hmn ↦
    hind (by intro heq; exact hmn (by omega))
  have hind_neg : Pairwise ((· ⟂ᵢ[μ] ·) on ξNeg) := fun m n hmn ↦
    hind (by intro heq; exact hmn (by omega))
  have hident_pos : ∀ n : ℕ, IdentDistrib (ξPos n) (ξPos 0) μ μ := fun n ↦
    (hident ((n + 1 : ℕ) : ℤ)).trans (hident 1).symm
  have hident_neg : ∀ n : ℕ, IdentDistrib (ξNeg n) (ξNeg 0) μ μ := fun n ↦
    (hident (-((n + 1 : ℕ) : ℤ))).trans (hident (-1)).symm
  have hmean_pos : (∫ ω, ξPos 0 ω ∂μ) = 0 := by
    change (∫ ω, ξ 1 ω ∂μ) = 0; rw [(hident 1).integral_eq, hmean]
  have hmean_neg : (∫ ω, ξNeg 0 ω ∂μ) = 0 := by
    change (∫ ω, ξ (-1) ω ∂μ) = 0; rw [(hident (-1)).integral_eq, hmean]
  have hlaw_pos := ProbabilityTheory.strong_law_ae ξPos hInt_pos hind_pos hident_pos
  have hlaw_neg := ProbabilityTheory.strong_law_ae ξNeg hInt_neg hind_neg hident_neg
  have hsplit (u : ℤ → EuclideanSpace ℝ (Fin s)) (N : ℕ) :
      ∑ i ∈ symmIcc N, u i =
        u 0 + (∑ k ∈ Finset.range N, u ((k + 1 : ℕ) : ℤ)) +
          ∑ k ∈ Finset.range N, u (-((k + 1 : ℕ) : ℤ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hnot1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (symmIcc N) := by
        simp only [Finset.mem_insert, mem_symmIcc_iff]; omega
      have hnot2 : ((N : ℤ) + 1) ∉ symmIcc N := by simp only [mem_symmIcc_iff]; omega
      rw [symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      abel
  have hinv : Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id))
  have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h1 :
        Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 - ((2 * N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
      simpa using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    refine h1.congr fun N ↦ ?_
    have hpos : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; push_cast; ring
  filter_upwards [hlaw_pos, hlaw_neg] with ω hpos hneg
  rw [hmean_pos] at hpos; rw [hmean_neg] at hneg
  have hpos' : Tendsto (oneSidedCesaroMean fun n : ℕ ↦ ξ ((n + 1 : ℕ) : ℤ) ω) atTop (𝓝 0) :=
    hpos.congr fun n ↦ by simp [oneSidedCesaroMean_def, ξPos]
  have hneg' :
      Tendsto (oneSidedCesaroMean fun n : ℕ ↦ ξ (-((n + 1 : ℕ) : ℤ)) ω) atTop (𝓝 0) :=
    hneg.congr fun n ↦ by simp [oneSidedCesaroMean_def, ξNeg]
  refine ⟨?_, fun α hα0 hα1 ↦
    summable_kernelInfinite_smul_of_oneSided_cesaro hpos' hneg' hα0 hα1⟩
  have hlim :
      Tendsto (fun N : ℕ ↦
        ((2 * N + 1 : ℕ) : ℝ)⁻¹ • ξ 0 ω +
          ((N : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) •
            oneSidedCesaroMean (fun n : ℕ ↦ ξ ((n + 1 : ℕ) : ℤ) ω) N +
          ((N : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) •
            oneSidedCesaroMean (fun n : ℕ ↦ ξ (-((n + 1 : ℕ) : ℤ)) ω) N)
        atTop (𝓝 0) := by
    simpa using ((hinv.smul_const (ξ 0 ω)).add (hratio.smul hpos')).add (hratio.smul hneg')
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symmCesaroMean_def, hsplit (fun i ↦ ξ i ω) N, smul_add, smul_add,
    oneSidedCesaroMean_def, oneSidedCesaroMean_def, smul_smul, smul_smul]
  have hc : (N : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ = ((2 * N + 1 : ℕ) : ℝ)⁻¹ := by
    field_simp [hN0]
  rw [hc]

theorem tendsto_tsum_kernelInfinite_noise_signal
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → EuclideanSpace ℝ (Fin s))
    (L : EuclideanSpace ℝ (Fin s))
    (hsum_ξ : ∀ α : ℝ, 0 ≤ α → α < 1 →
      Summable (fun i : ℤ ↦ kernelInfinite α i • ξ i))
    (hsum_sig : ∀ α : ℝ, 0 ≤ α → α < 1 →
      Summable (fun i : ℤ ↦ kernelInfinite α i • (f βStar X - f (B i) X)))
    (hξ : Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • ξ i) (𝓝[<] 1) (𝓝 0))
    (hces : Tendsto (symmCesaroMean fun i ↦ f βStar X - f (B i) X) atTop (𝓝 L)) :
    Tendsto
      (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • (ξ i + (f βStar X - f (B i) X)))
      (𝓝[<] 1) (𝓝 L) := by
  have hsig :
      Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • (f βStar X - f (B i) X))
        (𝓝[<] 1) (𝓝 L) :=
    tendsto_tsum_kernelInfinite_of_tendsto_cesaro hsum_sig hces
  have hadd := hξ.add hsig
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_nonneg_and_lt_one_nhdsWithin] with α ⟨hα0, hα1⟩
  rw [← (hsum_ξ α hα0 hα1).tsum_add (hsum_sig α hα0 hα1)]
  exact tsum_congr fun i ↦ (smul_add _ _ _).symm

theorem tendsto_tsum_kernelInfinite_noise_signal_of_cesaro
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → EuclideanSpace ℝ (Fin s))
    (L : EuclideanSpace ℝ (Fin s))
    (hsum_ξ : ∀ α : ℝ, 0 ≤ α → α < 1 →
      Summable (fun i : ℤ ↦ kernelInfinite α i • ξ i))
    (hsum_sig : ∀ α : ℝ, 0 ≤ α → α < 1 →
      Summable (fun i : ℤ ↦ kernelInfinite α i • (f βStar X - f (B i) X)))
    (hξ_ces : Tendsto (symmCesaroMean ξ) atTop (𝓝 0))
    (hces : Tendsto (symmCesaroMean fun i ↦ f βStar X - f (B i) X) atTop (𝓝 L)) :
    Tendsto
      (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i • (ξ i + (f βStar X - f (B i) X)))
      (𝓝[<] 1) (𝓝 L) :=
  tendsto_tsum_kernelInfinite_noise_signal f X βStar B ξ L hsum_ξ hsum_sig
    (tendsto_tsum_kernelInfinite_of_tendsto_cesaro hsum_ξ hξ_ces) hces

/-- **Almost-Sure Two-Limit Asymptotic Noise-Cancellation Identity for i.i.d. Zero-Mean Noise**
(Section V, lines 284–288):
for pairwise independent identically distributed integrable zero-mean noise `ξ : ℤ → Ω → ℝ^s` on a
probability space `(Ω, μ)`, bounded parameter family on compact `D` with
`HasUniformParameterModulus`, and parameter sequence `B ∈ D^ℤ` whose signal residuals have
symmetric Cesàro limit `L ω`, almost surely:
1. for every `α ∈ [0, 1)`, the finite-width kernel-weighted average
   `∑_{i=-N}^N K_N^α(i) (ξ_i(ω) + f_{β^*}(X(ω)) - f_{β_i}(X(ω)))` converges as `N → ∞` to
   `∑_{i ∈ ℤ} K_∞^α(i) (ξ_i(ω) + f_{β^*}(X(ω)) - f_{β_i}(X(ω)))`, and
2. as `α ↑ 1⁻`, that infinite-kernel series converges to `L ω`. -/
theorem ae_tendsto_tsum_kernelInfinite_noise_signal_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsParamConfigOn D B)
    (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hInt : Integrable (ξ 0) μ)
    (hind : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hident : ∀ i : ℤ, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hmean : (∫ ω, ξ 0 ω ∂μ) = 0)
    (L : Ω → EuclideanSpace ℝ (Fin s))
    (hces : ∀ᵐ ω ∂μ,
      Tendsto (symmCesaroMean fun i ↦ f βStar (X ω) - f (B i) (X ω)) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂μ,
      (∀ α : ℝ, 0 ≤ α → α < 1 →
        Tendsto
          (fun N : ℕ ↦
            ∑ i ∈ symmIcc N,
              kernelFinite α N i • (ξ i ω + (f βStar (X ω) - f (B i) (X ω))))
          atTop
          (𝓝 (∑' i : ℤ,
            kernelInfinite α i • (ξ i ω + (f βStar (X ω) - f (B i) (X ω)))))) ∧
      Tendsto
        (fun α : ℝ ↦
          ∑' i : ℤ, kernelInfinite α i • (ξ i ω + (f βStar (X ω) - f (B i) (X ω))))
        (𝓝[<] 1) (𝓝 (L ω)) := by
  filter_upwards [ae_tendsto_symmCesaroMean_zero_of_iid ξ hInt hind hident hmean, hces] with
    ω ⟨hξ_ces, hξ_sum⟩ hcesω
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le hD (X ω)
  have hsum_sig : ∀ α : ℝ, 0 ≤ α → α < 1 →
      Summable (fun i : ℤ ↦ kernelInfinite α i • (f βStar (X ω) - f (B i) (X ω))) :=
    fun α hα0 hα1 ↦
      summable_kernelInfinite_smul_of_bdd hα0 hα1 (M := ‖f βStar (X ω)‖ + M) fun i ↦
        (norm_sub_le _ _).trans
          (add_le_add_right (hM (B i) (isParamConfigOn_iff.mp hB i)) _)
  refine ⟨fun α hα0 hα1 ↦ ?_,
    tendsto_tsum_kernelInfinite_noise_signal_of_cesaro f (X ω) βStar B (fun i ↦ ξ i ω) (L ω)
      hξ_sum hsum_sig hξ_ces hcesω⟩
  have hsum_tot :
      Summable (fun i : ℤ ↦
        kernelInfinite α i • (ξ i ω + (f βStar (X ω) - f (B i) (X ω)))) :=
    ((hξ_sum α hα0 hα1).add (hsum_sig α hα0 hα1)).congr fun i ↦ (smul_add _ _ _).symm
  exact tendsto_sum_kernelFinite_smul_atTop hα0 hα1 hsum_tot

end Papers.arxiv_2507_01044
