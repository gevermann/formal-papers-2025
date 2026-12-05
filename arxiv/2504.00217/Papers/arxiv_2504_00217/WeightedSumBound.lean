module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.LMixingBridge

import Papers.arxiv_2504_00217.WeightedSumHelpers
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complex-Weighted $L^{2q}$ Sum Bound for Hilbert-Space $L$-Mixing Processes

Proves Theorem 1 (`thm:L_mixing_sum`) of Zheng and Lamperski (`arXiv:2504.00217v2`) unconditionally
under standard Lean axioms for any finite-dimensional complex inner product space, together with
the Frobenius-norm complex matrix corollary `theorem_L_mixing_sum_matrix`.

## Main declarations

- `Papers.arxiv_2504_00217.theorem_L_mixing_sum`: $L^{2q}$ bound for complex-weighted partial
  sums of a zero-mean discrete-time $L$-mixing process in a finite-dimensional complex inner
  product space.
- `Papers.arxiv_2504_00217.theorem_L_mixing_sum_matrix`: Frobenius-norm corollary for complex
  square matrix-valued discrete-time $L$-mixing processes.
-/

public section

namespace Papers.arxiv_2504_00217

open MeasureTheory ProbabilityTheory Filter WeightedSumInternal
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius Topology

section Helpers

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma phiSeg_nonneg {μ : Measure Ω} (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (k : ℕ) (r : ℝ) : 0 ≤ phiSeg μ w Y q k r := by
  rw [phiSeg_def]
  exact integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _

omit [MeasurableSpace Ω] in
private lemma continuous_polyGDeriv_segSum (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    {q : ℝ≥0} (hq : 1 ≤ q) (j : ℕ) (ω : Ω) :
    Continuous (fun t : ℝ ↦ polyGDeriv q (segSum w Y j t ω) (w j • Y j ω)) := by
  classical
  have hsc : Continuous (fun t : ℝ ↦ segSum w Y j t ω) := by
    simp_rw [segSum_def]
    exact continuous_const.add (continuous_id.smul continuous_const)
  by_cases hq1 : q ≤ 1
  · simp only [polyGDeriv_def, hq1, ↓reduceIte]; exact continuous_const
  · have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge hq1
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hx0 : segSum w Y j t₀ ω = 0
    · have hval0 : polyGDeriv q (segSum w Y j t₀ ω) (w j • Y j ω) = 0 := by
        simp only [polyGDeriv_def, hq1, ↓reduceIte]
        rw [hx0, norm_zero, zero_pow two_ne_zero,
          Real.zero_rpow (by linarith : (q : ℝ) - 1 ≠ 0), zero_smul, smul_zero, add_zero]
      rw [ContinuousAt, hval0]
      have hcont_b : Continuous (fun t : ℝ ↦
          (2 * (q : ℝ) - 1) * ‖segSum w Y j t ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖) :=
        (continuous_const.mul (hsc.norm.rpow_const fun _ ↦ Or.inr (by linarith))).mul
          continuous_const
      have htend : Tendsto (fun t : ℝ ↦
          (2 * (q : ℝ) - 1) * ‖segSum w Y j t ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖)
          (𝓝 t₀) (𝓝 0) := by
        simpa [hx0, Real.zero_rpow (by linarith : 2 * (q : ℝ) - 2 ≠ 0)] using hcont_b.tendsto t₀
      exact squeeze_zero_norm (fun t ↦ norm_polyGDeriv_le q hq _ _) htend
    · let g : ℝ → E := fun t ↦
        (‖segSum w Y j t ω‖ ^ 2) ^ ((q : ℝ) - 1) • (w j • Y j ω) +
          (2 * ((q : ℝ) - 1) * (‖segSum w Y j t ω‖ ^ 2) ^ ((q : ℝ) - 2) *
            reInner (segSum w Y j t ω) (w j • Y j ω)) • segSum w Y j t ω
      have hsq_ne : ‖segSum w Y j t₀ ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
      have hre : ContinuousAt (fun t : ℝ ↦ reInner (segSum w Y j t ω) (w j • Y j ω)) t₀ := by
        simp_rw [reInner_def]
        exact (Complex.continuous_re.comp (hsc.inner continuous_const)).continuousAt
      have hg_cont : ContinuousAt g t₀ :=
        (((hsc.continuousAt.norm.pow 2).rpow_const (Or.inl hsq_ne)).smul continuousAt_const).add
          (((continuousAt_const.mul ((hsc.continuousAt.norm.pow 2).rpow_const (Or.inl hsq_ne))).mul
            hre).smul hsc.continuousAt)
      have hEv : g =ᶠ[𝓝 t₀] fun t ↦ polyGDeriv q (segSum w Y j t ω) (w j • Y j ω) :=
        Eventually.of_forall fun t ↦ by simp only [polyGDeriv_def, hq1, ↓reduceIte, g]
      exact hg_cont.congr hEv

private lemma seg_reInner_polyG_diff_le [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) {j k : ℕ} (hjk : j ≤ k) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ ω, reInner (polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω)) (w k • Y k ω) ∂μ ≤
      (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * ‖w j‖ * ‖w k‖ *
        mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
        ∫ u in (0 : ℝ)..b, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
  have := FiniteDimensional.completeSpace ℂ E
  have h2q : (1 : ℝ≥0) ≤ 2 * q := one_le_two_mul_nnreal hq
  have h2q' : (1 : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h2q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2qm1 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by linarith
  let F : ℝ → Ω → ℝ := fun u ω ↦
    reInner (polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)) (w k • Y k ω)
  have hSj_m := stronglyMeasurable_segSum_prod hY w j
  have hYj_m : StronglyMeasurable (fun p : ℝ × Ω ↦ w j • Y j p.2) :=
    (((hY.stronglyMeasurable j).mono (hY.pastFuture.past_le j)).const_smul (w j)).comp_measurable
      measurable_snd
  have hYk_m : StronglyMeasurable (fun p : ℝ × Ω ↦ w k • Y k p.2) :=
    (((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).const_smul (w k)).comp_measurable
      measurable_snd
  have hGD_m : StronglyMeasurable (fun p : ℝ × Ω ↦
      polyGDeriv q (segSum w Y j p.1 p.2) (w j • Y j p.2)) :=
    stronglyMeasurable_polyGDeriv q hSj_m hYj_m
  have hF_m : StronglyMeasurable (Function.uncurry F) := by
    have hEq : Function.uncurry F =
        fun p : ℝ × Ω ↦ (inner ℂ (polyGDeriv q (segSum w Y j p.1 p.2) (w j • Y j p.2))
          (w k • Y k p.2)).re :=
      funext fun p ↦ reInner_def _ _
    rw [hEq]
    exact Complex.continuous_re.comp_stronglyMeasurable (hGD_m.inner hYk_m)
  let Bdom : Ω → ℝ := fun ω ↦
    ‖partialSum w Y j ω‖ + ‖w j • Y j ω‖ + ‖w j • Y j ω‖ + ‖w k • Y k ω‖
  have hBdom_int : Integrable (fun ω ↦ (2 * (q : ℝ) - 1) * Bdom ω ^ (2 * (q : ℝ))) μ := by
    have hmem : MemLp Bdom ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      ((((memLp_partialSum hY w hq j).norm.add ((hY.memLp h2q j).const_smul (w j)).norm).add
        ((hY.memLp h2q j).const_smul (w j)).norm)).add ((hY.memLp h2q k).const_smul (w k)).norm
    exact ((integrable_norm_rpow_two_mul hq hmem).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Bdom]; rw [Real.norm_of_nonneg (by positivity)])).const_mul _
  have hF_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ω,
      ‖F u ω‖ ≤ (2 * (q : ℝ) - 1) * Bdom ω ^ (2 * (q : ℝ)) := fun u hu ω ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs]
    have h1 : ‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖ * ‖w k • Y k ω‖ ≤
        Bdom ω ^ (2 * (q : ℝ)) := by
      have hmp := mul_pow_le_add_pow (norm_nonneg (segSum w Y j u ω))
        (norm_nonneg (w j • Y j ω)) (norm_nonneg (w k • Y k ω)) hq
      have hsum_le : ‖segSum w Y j u ω‖ + ‖w j • Y j ω‖ + ‖w k • Y k ω‖ ≤ Bdom ω := by
        dsimp only [Bdom]
        exact add_le_add_left (add_le_add_left (norm_segSum_le_dom w Y j hu ω) _) _
      exact hmp.trans (Real.rpow_le_rpow (by positivity) hsum_le (by positivity))
    calc |reInner (polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)) (w k • Y k ω)|
        ≤ ‖polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)‖ * ‖w k • Y k ω‖ := abs_reInner_le _ _
      _ ≤ ((2 * (q : ℝ) - 1) * ‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖) *
            ‖w k • Y k ω‖ :=
          mul_le_mul_of_nonneg_right (norm_polyGDeriv_le q hq _ _) (norm_nonneg _)
      _ = (2 * (q : ℝ) - 1) * (‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) *
            ‖w j • Y j ω‖ * ‖w k • Y k ω‖) := by ring
      _ ≤ (2 * (q : ℝ) - 1) * Bdom ω ^ (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left h1 h2qm1
  have hprod := integrable_prod_uIoc_of_bound hb0 hb1 hF_m hF_bound hBdom_int
  have hftc : ∀ ω, reInner (polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω)) (w k • Y k ω) =
      ∫ u in (0 : ℝ)..b, F u ω := fun ω ↦ by
    let L : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (w k • Y k ω)).restrictScalars ℝ)
    have hL : ∀ x : E, L x = reInner x (w k • Y k ω) := fun x ↦ by
      change (inner ℂ (w k • Y k ω) x).re = reInner x (w k • Y k ω); rw [reInner_symm, reInner_def]
    have hG_int : IntervalIntegrable
        (fun u : ℝ ↦ polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)) volume 0 b :=
      (continuous_polyGDeriv_segSum w Y hq j ω).intervalIntegrable 0 b
    have hG_ftc : ∫ u in (0 : ℝ)..b, polyGDeriv q (segSum w Y j u ω) (w j • Y j ω) =
        polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω) := by
      simp_rw [segSum_def] at hG_int ⊢
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_polyG (partialSum w Y j ω) (w j • Y j ω) q hq t) hG_int
    calc reInner (polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω)) (w k • Y k ω)
        = L (polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω)) := (hL _).symm
      _ = L (∫ u in (0 : ℝ)..b, polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)) := by rw [hG_ftc]
      _ = ∫ u in (0 : ℝ)..b, L (polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)) :=
          (L.intervalIntegral_comp_comm hG_int).symm
      _ = ∫ u in (0 : ℝ)..b, F u ω := intervalIntegral.integral_congr fun u _ ↦ hL _
  simp_rw [hftc]
  rw [← intervalIntegral_integral_swap hprod]
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) b, ∫ ω, F u ω ∂μ ≤
      (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * ‖w j‖ * ‖w k‖ *
        mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
        (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) := fun u hu ↦ by
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hb1⟩
    let U : Ω → E := fun ω ↦ polyGDeriv q (segSum w Y j u ω) (w j • Y j ω)
    let Z : Ω → E := fun ω ↦ w k • (μ[Y k | 𝒢 j]) ω
    have hU_m : StronglyMeasurable[ℱ j] U :=
      stronglyMeasurable_polyGDeriv q (stronglyMeasurable_segSum hY w j u)
        ((hY.stronglyMeasurable j).const_smul (w j))
    have hZ_m : StronglyMeasurable[𝒢 j] Z := stronglyMeasurable_condExp.const_smul (w k)
    have hZ_mem : MemLp Z ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      ((hY.memLp h2q k).condExp h2q').const_smul (w k)
    have hUZ_int : Integrable (fun ω ↦ ‖U ω‖ * ‖Z ω‖) μ :=
      ((integrable_triple_norm_pow hq (memLp_segSum hY w hq j u)
        ((hY.memLp h2q j).const_smul (w j)) hZ_mem).const_mul (2 * (q : ℝ) - 1)).mono'
        ((hU_m.mono (hY.pastFuture.past_le j)).norm.mul
          (hZ_m.mono (hY.pastFuture.future_le j)).norm).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          calc ‖U ω‖ * ‖Z ω‖
              ≤ ((2 * (q : ℝ) - 1) * ‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖) *
                  ‖Z ω‖ := mul_le_mul_of_nonneg_right (norm_polyGDeriv_le q hq _ _) (norm_nonneg _)
            _ = (2 * (q : ℝ) - 1) * (‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) *
                  ‖w j • Y j ω‖ * ‖Z ω‖) := by ring)
    have horth : ∫ ω, reInner (U ω) (Z ω) ∂μ = 0 :=
      integral_reInner_eq_zero_of_indep (hY.pastFuture.past_le j) (hY.pastFuture.future_le j)
        (hY.pastFuture.indep j) hU_m hZ_m (integrable_condExp.smul (w k)) hUZ_int
        (by dsimp only [Z]; rw [integral_smul, integral_condExp (hY.pastFuture.future_le j),
          hzero k, smul_zero])
    have hFu_int : Integrable (F u) μ :=
      hBdom_int.mono'
        (hF_m.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall (hF_bound u hu01))
    have hreZ_int : Integrable (fun ω ↦ reInner (U ω) (Z ω)) μ :=
      hUZ_int.mono' (by
        simp_rw [reInner_def]
        exact (Complex.continuous_re.comp_stronglyMeasurable
          ((hU_m.mono (hY.pastFuture.past_le j)).inner
            (hZ_m.mono (hY.pastFuture.future_le j)))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_reInner_le _ _)
    have hsub_int : Integrable (fun ω ↦ reInner (U ω) (w k • (Y k ω - (μ[Y k | 𝒢 j]) ω))) μ :=
      (hFu_int.sub hreZ_int).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [F, U, Z, Pi.sub_apply]; rw [← reInner_sub_right, ← smul_sub])
    have hsub_eq : ∫ ω, F u ω ∂μ = ∫ ω, reInner (U ω) (w k • (Y k ω - (μ[Y k | 𝒢 j]) ω)) ∂μ := by
      rw [show ∫ ω, F u ω ∂μ = ∫ ω, (F u ω - reInner (U ω) (Z ω)) ∂μ by
        rw [integral_sub hFu_int hreZ_int, horth, sub_zero]]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [F, U, Z]; rw [← reInner_sub_right, ← smul_sub])
    rw [hsub_eq]
    have hdiff_mem : MemLp (fun ω ↦ Y k ω - (μ[Y k | 𝒢 j]) ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (hY.memLp h2q k).sub ((hY.memLp h2q k).condExp h2q')
    have hmaj_int := (integrable_triple_norm_pow hq (memLp_segSum hY w hq j u)
      (hY.memLp h2q j) hdiff_mem).const_mul ((2 * (q : ℝ) - 1) * ‖w j‖ * ‖w k‖)
    have h1 := integral_mono hsub_int hmaj_int fun ω ↦ by
      calc reInner (U ω) (w k • (Y k ω - (μ[Y k | 𝒢 j]) ω))
          ≤ ‖U ω‖ * ‖w k • (Y k ω - (μ[Y k | 𝒢 j]) ω)‖ := (le_abs_self _).trans (abs_reInner_le _ _)
        _ ≤ ((2 * (q : ℝ) - 1) * ‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) * ‖w j • Y j ω‖) *
              ‖w k • (Y k ω - (μ[Y k | 𝒢 j]) ω)‖ := by gcongr; exact norm_polyGDeriv_le q hq _ _
        _ = ((2 * (q : ℝ) - 1) * ‖w j‖ * ‖w k‖) *
              (‖segSum w Y j u ω‖ ^ (2 * (q : ℝ) - 2) * ‖Y j ω‖ *
                ‖Y k ω - (μ[Y k | 𝒢 j]) ω‖) := by
            rw [norm_smul, norm_smul]; ring
    rw [integral_const_mul] at h1
    have h2 := holder_triple_bound hq (memLp_segSum hY w hq j u) (hY.memLp h2q j) hdiff_mem
    rw [← phiSeg_def] at h2
    have hM : (eLpNorm (Y j) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ momentBound μ Y (2 * q) :=
      hY.eLpNorm_le_momentBound h2q j
    have hG : (eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 j]) ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        mixingCoeff μ 𝒢 Y (2 * q) (k - j) := by
      have hkj : k - (k - j) = j := by omega
      have hG0 := hY.eLpNorm_sub_condExp_le_mixingCoeff h2q (Nat.sub_le k j)
      rwa [hkj] at hG0
    have hphi_nn : 0 ≤ (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) :=
      Real.rpow_nonneg (phiSeg_nonneg w Y q j u) _
    have hstep1 :
        ((phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) *
          (eLpNorm (Y j) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
          (eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 j]) ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ≤
        ((phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) *
          momentBound μ Y (2 * q) * mixingCoeff μ 𝒢 Y (2 * q) (k - j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM hphi_nn) hG ENNReal.toReal_nonneg
        (mul_nonneg hphi_nn (momentBound_nonneg μ Y _))
    calc ∫ ω, reInner (U ω) (w k • (Y k ω - (μ[Y k | 𝒢 j]) ω)) ∂μ
        ≤ ((2 * (q : ℝ) - 1) * ‖w j‖ * ‖w k‖) *
            ((phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) *
              (eLpNorm (Y j) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
              (eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 j]) ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ((2 * (q : ℝ) - 1) * ‖w j‖ * ‖w k‖) *
            ((phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) *
              momentBound μ Y (2 * q) * mixingCoeff μ 𝒢 Y (2 * q) (k - j)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = _ := by ring
  have hF_int_u : IntervalIntegrable (fun u ↦ ∫ ω, F u ω ∂μ) volume 0 b := by
    have h1 := hprod.integral_prod_left
    rw [Set.uIoc_of_le hb0] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mpr h1
  have hphi_int : IntervalIntegrable
      (fun u ↦ (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))) volume 0 b :=
    intervalIntegrable_of_continuousOn_Icc
      ((continuousOn_phiSeg hY w hq j).rpow_const fun _ _ ↦
        Or.inr (div_nonneg (by linarith) (by linarith))) le_rfl hb0 hb1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hb0 hF_int_u
    (hphi_int.const_mul ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * ‖w j‖ * ‖w k‖ *
      mixingCoeff μ 𝒢 Y (2 * q) (k - j))) hpoint

private lemma dSeg_le_sum [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    dSeg μ w Y q k r ≤
      (2 * (q : ℝ)) * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        ((∑ j ∈ Finset.range k, ‖w j‖ * ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
            ∫ u in (0 : ℝ)..1, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))) +
          ‖w k‖ ^ 2 * mixingCoeff μ 𝒢 Y (2 * q) 0 *
            ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ))) := by
  have h2q : (1 : ℝ≥0) ≤ 2 * q := one_le_two_mul_nnreal hq
  have htel : ∀ ω, polyG q (segSum w Y k r ω) =
      (∑ j ∈ Finset.range k, (polyG q (segSum w Y j 1 ω) - polyG q (segSum w Y j 0 ω))) +
        (polyG q (segSum w Y k r ω) - polyG q (segSum w Y k 0 ω)) := fun ω ↦ by
    have hstep : ∀ j, segSum w Y j 1 ω = segSum w Y (j + 1) 0 ω := fun j ↦ by
      simp [segSum_def, partialSum_def, Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range k, (polyG q (segSum w Y j 1 ω) - polyG q (segSum w Y j 0 ω)) =
        polyG q (segSum w Y k 0 ω) := by
      simp_rw [hstep, Finset.sum_range_sub (fun j ↦ polyG q (segSum w Y j 0 ω)) k]
      have h0 : polyG q (segSum w Y 0 0 ω) = 0 := by
        by_cases hq1 : q ≤ 1 <;> simp [polyG_def, hq1, segSum_def, partialSum_def]
      rw [h0, sub_zero]
    rw [hsum]; abel
  have hint_diff : ∀ j (b : ℝ),
      Integrable (fun ω ↦ reInner (polyG q (segSum w Y j b ω) - polyG q (segSum w Y j 0 ω))
        (w k • Y k ω)) μ := fun j b ↦ by
    have hterm : ∀ t : ℝ,
        Integrable (fun ω ↦ reInner (polyG q (segSum w Y j t ω)) (w k • Y k ω)) μ := fun t ↦ by
      have hS_m := (stronglyMeasurable_segSum hY w j t).mono (hY.pastFuture.past_le j)
      have hYk_m := ((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).const_smul (w k)
      refine (integrable_triple_norm_pow hq (memLp_segSum hY w hq j t)
        (memLp_segSum hY w hq j t) ((hY.memLp h2q k).const_smul (w k))).mono' (by
          simp_rw [reInner_def]
          exact (Complex.continuous_re.comp_stronglyMeasurable
            ((stronglyMeasurable_polyG q hS_m).inner hYk_m)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hnormG : ‖polyG q (segSum w Y j t ω)‖ =
          ‖segSum w Y j t ω‖ ^ (2 * (q : ℝ) - 2) * ‖segSum w Y j t ω‖ := by
        by_cases hq1 : q ≤ 1
        · obtain rfl : q = 1 := le_antisymm hq1 hq
          simp [polyG_def]
        · simp only [polyG_def, hq1, ↓reduceIte, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
          rw [← Real.rpow_two ‖segSum w Y j t ω‖, ← Real.rpow_mul (norm_nonneg _)]
          congr 2; ring
      exact (abs_reInner_le _ _).trans_eq (by rw [hnormG]; rfl)
    exact ((hterm b).sub (hterm 0)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; rw [← reInner_sub_left])
  have hre_sum : ∀ (s : Finset ℕ) (f : ℕ → E) (z : E),
      reInner (∑ j ∈ s, f j) z = ∑ j ∈ s, reInner (f j) z := fun s f z ↦ by
    induction s using Finset.induction_on with
    | empty => simp [reInner_def]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reInner_add_left, ih]
  have hrewrite : ∀ ω, (‖segSum w Y k r ω‖ ^ 2) ^ ((q : ℝ) - 1) *
      reInner (segSum w Y k r ω) (w k • Y k ω) =
      (∑ j ∈ Finset.range k, reInner (polyG q (segSum w Y j 1 ω) - polyG q (segSum w Y j 0 ω))
        (w k • Y k ω)) +
      reInner (polyG q (segSum w Y k r ω) - polyG q (segSum w Y k 0 ω)) (w k • Y k ω) := fun ω ↦ by
    have hpoly : (‖segSum w Y k r ω‖ ^ 2) ^ ((q : ℝ) - 1) *
        reInner (segSum w Y k r ω) (w k • Y k ω) =
        reInner (polyG q (segSum w Y k r ω)) (w k • Y k ω) := by
      by_cases hq1 : q ≤ 1
      · obtain rfl : q = 1 := le_antisymm hq1 hq
        simp [polyG_def]
      · simp only [polyG_def, hq1, ↓reduceIte, reInner_smul_real_left]
    rw [hpoly]
    conv_lhs => rw [htel ω]
    rw [reInner_add_left, hre_sum]
  rw [dSeg_def]
  simp_rw [hrewrite]
  rw [integral_add (integrable_finsetSum (Finset.range k) fun j _ ↦ hint_diff j 1) (hint_diff k r),
    integral_finsetSum (Finset.range k) fun j _ ↦ hint_diff j 1]
  have hsum_le := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) ↦
    seg_reInner_polyG_diff_le hY hzero w hq (le_of_lt (Finset.mem_range.mp hj)) zero_le_one le_rfl
  have hlast_le := seg_reInner_polyG_diff_le hY hzero w hq (le_refl k) hr0 hr1
  rw [Nat.sub_self] at hlast_le
  have hcomb := add_le_add hsum_le hlast_le
  have hfactor : (∑ j ∈ Finset.range k, (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * ‖w j‖ *
        ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
        ∫ u in (0 : ℝ)..1, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))) +
      (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * ‖w k‖ * ‖w k‖ *
        mixingCoeff μ 𝒢 Y (2 * q) 0 *
        ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ)) =
      (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        ((∑ j ∈ Finset.range k, ‖w j‖ * ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
            ∫ u in (0 : ℝ)..1, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))) +
          ‖w k‖ ^ 2 * mixingCoeff μ 𝒢 Y (2 * q) 0 *
            ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ))) := by
    rw [mul_add, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  rw [hfactor] at hcomb
  calc (2 * (q : ℝ)) * _ ≤ (2 * (q : ℝ)) * _ := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring

private noncomputable def hBase (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | k + 1 => hBase μ w Y q ε k + ∫ u in (0 : ℝ)..1, max (dSeg μ w Y q k u) 0

private noncomputable def hSeg (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (ε : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  hBase μ w Y q ε k + ∫ u in (0 : ℝ)..r, max (dSeg μ w Y q k u) 0

private lemma hBase_ge_eps (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E)
    (q : ℝ≥0) (ε : ℝ) (k : ℕ) : ε ≤ hBase μ w Y q ε k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
        (f := fun u ↦ max (dSeg μ w Y q k u) 0) fun _ _ ↦ le_max_right _ _
      simp only [hBase]; linarith

private lemma hBase_mono (μ : Measure Ω) (w : ℕ → ℂ) (Y : ℕ → Ω → E) (q : ℝ≥0) (ε : ℝ) :
    Monotone (hBase μ w Y q ε) :=
  monotone_nat_of_le_succ fun k ↦ by
    have := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      (f := fun u ↦ max (dSeg μ w Y q k u) 0) fun _ _ ↦ le_max_right _ _
    simp only [hBase]; linarith

private lemma hSeg_mono {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q)
    (ε : ℝ) (k : ℕ) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ 1) :
    hSeg μ w Y q ε k r₁ ≤ hSeg μ w Y q ε k r₂ := by
  have hc : ContinuousOn (fun u ↦ max (dSeg μ w Y q k u) 0) (Set.Icc 0 1) :=
    (continuousOn_dSeg hY w hq k).sup (continuousOn_const (c := (0 : ℝ)))
  dsimp only [hSeg]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hc le_rfl h0 (h12.trans h2))
    (intervalIntegrable_of_continuousOn_Icc hc h0 h12 h2)]
  have := intervalIntegral.integral_nonneg (μ := volume) h12
    (f := fun u ↦ max (dSeg μ w Y q k u) 0) fun _ _ ↦ le_max_right _ _
  linarith

private lemma phiSeg_le_hSeg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, phiSeg μ w Y q k 0 ≤ hBase μ w Y q ε k ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, phiSeg μ w Y q k r ≤ hSeg μ w Y q ε k r := by
  have hseg_step : ∀ k, phiSeg μ w Y q k 0 ≤ hBase μ w Y q ε k →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, phiSeg μ w Y q k r ≤ hSeg μ w Y q ε k r := fun k h0 r hr ↦ by
    have hftc := phiSeg_sub_eq_integral_dSeg hY w hq k hr.1 hr.2
    have hc := continuousOn_dSeg hY w hq k
    have hcmax : ContinuousOn (fun u ↦ max (dSeg μ w Y q k u) 0) (Set.Icc 0 1) :=
      hc.sup (continuousOn_const (c := (0 : ℝ)))
    have hle := intervalIntegral.integral_mono_on hr.1
      (intervalIntegrable_of_continuousOn_Icc hc le_rfl hr.1 hr.2)
      (intervalIntegrable_of_continuousOn_Icc hcmax le_rfl hr.1 hr.2)
      fun u _ ↦ le_max_left _ _
    dsimp only [hSeg]; linarith
  intro k
  induction k with
  | zero =>
      have h0 : phiSeg μ w Y q 0 0 ≤ hBase μ w Y q ε 0 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hz : phiSeg μ w Y q 0 0 = 0 := by
          simp [phiSeg_def, segSum_def, partialSum_def,
            Real.zero_rpow (by linarith : 2 * (q : ℝ) ≠ 0)]
        rw [hz, hBase]; exact hε.le
      exact ⟨h0, hseg_step 0 h0⟩
  | succ k ih =>
      have h0 : phiSeg μ w Y q (k + 1) 0 ≤ hBase μ w Y q ε (k + 1) := by
        have hlink : phiSeg μ w Y q (k + 1) 0 = phiSeg μ w Y q k 1 := by
          simp only [phiSeg_def, segSum_def, partialSum_def, Finset.sum_range_succ, zero_smul,
            add_zero, one_smul]
        rw [hlink]
        exact ih.2 1 ⟨zero_le_one, le_rfl⟩
      exact ⟨h0, hseg_step (k + 1) h0⟩

private lemma hBase_rpow_step [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) {q : ℝ≥0} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (hBase μ w Y q ε (k + 1)) ^ ((1 : ℝ) / q) - (hBase μ w Y q ε k) ^ ((1 : ℝ) / q) ≤
      2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        ((∑ j ∈ Finset.range k, ‖w j‖ * ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j)) +
          (1 / 2 : ℝ) * ‖w k‖ ^ 2 * mixingCoeff μ 𝒢 Y (2 * q) 0) := by
  let h : ℝ → ℝ := hSeg μ w Y q ε k
  let g : ℝ → ℝ := fun u ↦ max (dSeg μ w Y q k u) 0
  let A : ℝ := ∑ j ∈ Finset.range k, ‖w j‖ * ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j)
  let B : ℝ := ‖w k‖ ^ 2 * mixingCoeff μ 𝒢 Y (2 * q) 0
  let C0 : ℝ := (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hexp_nn : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := div_nonneg (by linarith) hq_pos.le
  have hC0 : 0 ≤ C0 := mul_nonneg (by linarith) (momentBound_nonneg μ Y (2 * q))
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mixingCoeff_nonneg μ 𝒢 Y (2 * q) _)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (mixingCoeff_nonneg μ 𝒢 Y (2 * q) 0)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_dSeg hY w hq k).sup (continuousOn_const (c := (0 : ℝ)))
  have hh_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < h r := fun r hr ↦ by
    have h1 := hBase_ge_eps μ w Y q ε k
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hr.1 (f := g)
      fun _ _ ↦ le_max_right _ _
    dsimp only [h, hSeg]; linarith
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    have hion : IntegrableOn g (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hion
    rw [Set.uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.add hprim
  have hg_le : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      g r ≤ (2 * (q : ℝ)) * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) * (C0 * (A + r * B)) :=
    fun r hr ↦ by
      refine max_le ?_ (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (hh_pos r hr).le _))
        (mul_nonneg hC0 (add_nonneg hA (mul_nonneg hr.1 hB))))
      have hsum_le : ∑ j ∈ Finset.range k, ‖w j‖ * ‖w k‖ * mixingCoeff μ 𝒢 Y (2 * q) (k - j) *
          ∫ u in (0 : ℝ)..1, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ)) ≤
          A * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mixingCoeff_nonneg μ 𝒢 Y (2 * q) _))
        have hint_j : IntervalIntegrable
            (fun u ↦ (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))) volume 0 1 :=
          intervalIntegrable_of_continuousOn_Icc
            ((continuousOn_phiSeg hY w hq j).rpow_const fun _ _ ↦ Or.inr hexp_nn)
            le_rfl zero_le_one le_rfl
        calc ∫ u in (0 : ℝ)..1, (phiSeg μ w Y q j u) ^ (((q : ℝ) - 1) / (q : ℝ))
            ≤ ∫ _ in (0 : ℝ)..1, (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) :=
              intervalIntegral.integral_mono_on zero_le_one hint_j intervalIntegrable_const
                fun u hu ↦ by
                  have hkr : hBase μ w Y q ε k ≤ h r := by
                    have hnn := intervalIntegral.integral_nonneg (μ := volume) hr.1 (f := g)
                      fun _ _ ↦ le_max_right _ _
                    dsimp only [h, hSeg]; linarith
                  exact Real.rpow_le_rpow
                    (phiSeg_nonneg w Y q j u)
                    (((phiSeg_le_hSeg hY w hq hε j).2 u hu).trans
                      ((hSeg_mono hY w hq ε j hu.1 hu.2 le_rfl).trans
                        ((hBase_mono μ w Y q ε (Finset.mem_range.mp hj)).trans hkr))) hexp_nn
          _ = (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) := by simp
      have hlast_le : B * ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ)) ≤
          r * B * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
        have hint_k : IntervalIntegrable
            (fun u ↦ (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ))) volume 0 r :=
          intervalIntegrable_of_continuousOn_Icc
            ((continuousOn_phiSeg hY w hq k).rpow_const fun _ _ ↦ Or.inr hexp_nn)
            le_rfl hr.1 hr.2
        have hle : ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ)) ≤
            r * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
          calc ∫ u in (0 : ℝ)..r, (phiSeg μ w Y q k u) ^ (((q : ℝ) - 1) / (q : ℝ))
              ≤ ∫ _ in (0 : ℝ)..r, (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) :=
                intervalIntegral.integral_mono_on hr.1 hint_k intervalIntegrable_const
                  fun u hu ↦ Real.rpow_le_rpow
                    (phiSeg_nonneg w Y q k u)
                    (((phiSeg_le_hSeg hY w hq hε k).2 u ⟨hu.1, hu.2.trans hr.2⟩).trans
                      (hSeg_mono hY w hq ε k hu.1 hu.2 hr.2)) hexp_nn
            _ = r * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) := by simp
        calc B * _ ≤ B * (r * (h r) ^ (((q : ℝ) - 1) / (q : ℝ))) := mul_le_mul_of_nonneg_left hle hB
          _ = _ := by ring
      calc dSeg μ w Y q k r
          ≤ (2 * (q : ℝ)) * C0 *
              (A * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) +
                r * B * (h r) ^ (((q : ℝ) - 1) / (q : ℝ))) :=
            (dSeg_le_sum hY hzero w hq k hr.1 hr.2).trans (by
              have hfac : (2 * (q : ℝ)) * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) =
                  (2 * (q : ℝ)) * C0 := by dsimp only [C0]; ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_left (add_le_add hsum_le hlast_le) (by positivity))
        _ = _ := by ring
  let u : ℝ → ℝ := fun r ↦ (h r) ^ ((1 : ℝ) / q)
  let u' : ℝ → ℝ := fun r ↦ ((1 : ℝ) / q) * (h r) ^ ((1 : ℝ) / q - 1) * g r
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    hh_cont.rpow_const fun r hr ↦ Or.inl (hh_pos r hr).ne'
  have hu'_cont : ContinuousOn u' (Set.Icc 0 1) :=
    (continuousOn_const.mul (hh_cont.rpow_const fun r hr ↦ Or.inl (hh_pos r hr).ne')).mul hg_cont
  have hu_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' r) r := fun r hr ↦ by
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hh_deriv : HasDerivAt h (g r) r :=
      (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_continuousOn_Icc hg_cont le_rfl hr.1.le hr.2.le)
        hg_meas (hg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))).const_add _
    exact (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / q)
      (Or.inl (hh_pos r ⟨hr.1.le, hr.2.le⟩).ne')).comp r hh_deriv
  have hu'_int := intervalIntegrable_of_continuousOn_Icc hu'_cont le_rfl zero_le_one le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hu_cont hu_deriv
    hu'_int
  have hu'_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, u' r ≤ 2 * (C0 * (A + r * B)) := fun r hr ↦ by
    have hpos := hh_pos r hr
    have hexp_sum : ((1 : ℝ) / q - 1) + ((q : ℝ) - 1) / (q : ℝ) = 0 := by
      field_simp [hq_pos.ne']; ring
    have hrpow_cancel : (h r) ^ ((1 : ℝ) / q - 1) * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) = 1 := by
      rw [← Real.rpow_add hpos, hexp_sum, Real.rpow_zero]
    calc u' r ≤ ((1 : ℝ) / q) * (h r) ^ ((1 : ℝ) / q - 1) *
            ((2 * (q : ℝ)) * (h r) ^ (((q : ℝ) - 1) / (q : ℝ)) * (C0 * (A + r * B))) :=
          mul_le_mul_of_nonneg_left (hg_le r hr)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))
      _ = (((1 : ℝ) / q) * (2 * (q : ℝ))) *
            ((h r) ^ ((1 : ℝ) / q - 1) * (h r) ^ (((q : ℝ) - 1) / (q : ℝ))) *
            (C0 * (A + r * B)) := by ring
      _ = 2 * (C0 * (A + r * B)) := by
          rw [hrpow_cancel, mul_one, show (1 : ℝ) / (q : ℝ) * (2 * (q : ℝ)) = 2 by
            field_simp [hq_pos.ne']]
  have hlin_int : IntervalIntegrable (fun r : ℝ ↦ 2 * (C0 * (A + r * B))) volume 0 1 :=
    (continuous_const.mul (continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
  have hint_rhs : ∫ r in (0 : ℝ)..1, 2 * (C0 * (A + r * B)) = 2 * C0 * (A + (1 / 2 : ℝ) * B) := by
    have h1 : ∫ r in (0 : ℝ)..1, 2 * (C0 * (A + r * B)) =
        ∫ r in (0 : ℝ)..1, ((2 * C0 * A) + (2 * C0 * B) * r) :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    have h2 : IntervalIntegrable (fun r : ℝ ↦ (2 * C0 * B) * r) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [h1, intervalIntegral.integral_add intervalIntegrable_const h2,
      intervalIntegral.integral_const,
      show (∫ r in (0 : ℝ)..1, (2 * C0 * B) * r) = (2 * C0 * B) * ∫ r in (0 : ℝ)..1, r from
        intervalIntegral.integral_const_mul (2 * C0 * B) id,
      integral_id]
    norm_num; ring
  have hu0 : u 0 = (hBase μ w Y q ε k) ^ ((1 : ℝ) / q) := by
    change (hBase μ w Y q ε k + ∫ x in (0 : ℝ)..0, g x) ^ ((1 : ℝ) / q) = _; simp
  have hu1 : u 1 = (hBase μ w Y q ε (k + 1)) ^ ((1 : ℝ) / q) := rfl
  rw [← hu1, ← hu0, ← hftc]
  calc ∫ r in (0 : ℝ)..1, u' r ≤ 2 * C0 * (A + (1 / 2 : ℝ) * B) :=
        (intervalIntegral.integral_mono_on zero_le_one hu'_int hlin_int hu'_le).trans_eq hint_rhs
    _ = _ := by dsimp only [C0, A, B]; ring

private lemma sum_range_sum_range_swap (f : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, f j k =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ico (j + 1) M, f j k := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty,
        add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub : Finset.Ico (j + 1) (M + 1) = insert M (Finset.Ico (j + 1) M) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; have := Finset.mem_range.mp hj; omega
      rw [hsub, Finset.sum_insert (by simp)]; ring

private lemma lag_double_sum_le {γ : ℕ → ℝ} (hγ_nn : ∀ τ, 0 ≤ γ τ) (hγ_sum : Summable γ)
    (a : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M,
        ((∑ j ∈ Finset.range k, a j * a k * γ (k - j)) + (1 / 2 : ℝ) * a k ^ 2 * γ 0) ≤
      (∑' τ, γ τ) * ∑ k ∈ Finset.range M, a k ^ 2 := by
  have h1 : ∀ k, ∑ j ∈ Finset.range k, γ (k - j) ≤ (∑' τ, γ τ) - γ 0 := fun k ↦ by
    let S := (Finset.range k).image (fun j ↦ k - j)
    have hsum_eq : ∑ j ∈ Finset.range k, γ (k - j) = ∑ τ ∈ S, γ τ :=
      (Finset.sum_image (f := γ) fun x hx y hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy; omega).symm
    have h0_not : (0 : ℕ) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_range]; rintro ⟨j, hjk, h0⟩; omega
    have hle := hγ_sum.sum_le_tsum (insert 0 S) fun τ _ ↦ hγ_nn τ
    rw [Finset.sum_insert h0_not, ← hsum_eq] at hle; linarith
  have h2 : ∀ j, ∑ k ∈ Finset.Ico (j + 1) M, γ (k - j) ≤ (∑' τ, γ τ) - γ 0 := fun j ↦ by
    let S := (Finset.Ico (j + 1) M).image (fun k ↦ k - j)
    have hsum_eq : ∑ k ∈ Finset.Ico (j + 1) M, γ (k - j) = ∑ τ ∈ S, γ τ :=
      (Finset.sum_image (f := γ) fun x hx y hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy; omega).symm
    have h0_not : (0 : ℕ) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_Ico]; rintro ⟨k, hjk, h0⟩; omega
    have hle := hγ_sum.sum_le_tsum (insert 0 S) fun τ _ ↦ hγ_nn τ
    rw [Finset.sum_insert h0_not, ← hsum_eq] at hle; linarith
  have ham : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, a j * a k * γ (k - j) ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, a k ^ 2 * γ (k - j) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, a j ^ 2 * γ (k - j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (a j - a k), hγ_nn (k - j)]
  have hpart1 : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, a k ^ 2 * γ (k - j) ≤
      ((∑' τ, γ τ) - γ 0) * ∑ k ∈ Finset.range M, a k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [← Finset.mul_sum, mul_comm ((∑' τ, γ τ) - γ 0)]
      exact mul_le_mul_of_nonneg_left (h1 k) (sq_nonneg _)
  have hpart2 : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, a j ^ 2 * γ (k - j) ≤
      ((∑' τ, γ τ) - γ 0) * ∑ j ∈ Finset.range M, a j ^ 2 := by
    rw [sum_range_sum_range_swap, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← Finset.mul_sum, mul_comm ((∑' τ, γ τ) - γ 0)]
      exact mul_le_mul_of_nonneg_left (h2 j) (sq_nonneg _)
  have hdiag : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * a k ^ 2 * γ 0 =
      (1 / 2 : ℝ) * γ 0 * ∑ k ∈ Finset.range M, a k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_add_distrib, hdiag]
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range M) ↦ sq_nonneg (a k), hγ_nn 0]

end Helpers

/-- Theorem 1 (`thm:L_mixing_sum`, `arXiv:2504.00217v2`): for a zero-mean discrete-time $L$-mixing
process in a finite-dimensional complex inner product space $E$, any complex weights
$(w_k)_{k=0}^{M-1}$, and any real $q \ge 1$,
$$\left\|\sum_{k=0}^{M-1} w_k Y_k\right\|_{L_{2q}} \le
2 \sqrt{2(2q-1) M_{2q}(Y) \Gamma_{d,2q}(Y) \sum_{k=0}^{M-1} |w_k|^2}.$$ -/
theorem theorem_L_mixing_sum {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) (M : ℕ) (q : ℝ≥0) (hq : 1 ≤ q) :
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        mixingSum μ 𝒢 Y (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let C : ℝ := 2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
    mixingSum μ 𝒢 Y (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2
  have hphi_nn : 0 ≤ phiSeg μ w Y q M 0 := by
    rw [phiSeg_def]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hphi_le_C : (phiSeg μ w Y q M 0) ^ ((1 : ℝ) / q) ≤ C := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ ^ (q : ℝ)
    have hε : 0 < ε := Real.rpow_pos_of_pos hδ (q : ℝ)
    have hstep_sum : (hBase μ w Y q ε M) ^ ((1 : ℝ) / q) - ε ^ ((1 : ℝ) / q) ≤ C := by
      have htel := (Finset.sum_range_sub (fun k ↦ (hBase μ w Y q ε k) ^ ((1 : ℝ) / q)) M).symm
      change (hBase μ w Y q ε M) ^ ((1 : ℝ) / q) - ε ^ ((1 : ℝ) / q) = _ at htel
      rw [htel]
      have hle1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) ↦
        hBase_rpow_step hY hzero w hq hε k
      rw [← Finset.mul_sum] at hle1
      have hlag := lag_double_sum_le (fun τ ↦ mixingCoeff_nonneg μ 𝒢 Y (2 * q) τ)
        (hY.summable_mixingCoeff (one_le_two_mul_nnreal hq)) (fun k ↦ ‖w k‖) M
      rw [← mixingSum_def] at hlag
      have hfac_nn : 0 ≤ 2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (momentBound_nonneg μ Y (2 * q))
      exact hle1.trans ((mul_le_mul_of_nonneg_left hlag hfac_nn).trans_eq (by dsimp only [C]; ring))
    have hphi_h : (phiSeg μ w Y q M 0) ^ ((1 : ℝ) / q) ≤ (hBase μ w Y q ε M) ^ ((1 : ℝ) / q) :=
      Real.rpow_le_rpow hphi_nn (phiSeg_le_hSeg hY w hq hε M).1 (by positivity)
    have heps_rpow : ε ^ ((1 : ℝ) / q) = δ := by
      dsimp only [ε]
      rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    linarith
  have hnorm_eq : (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal =
      Real.sqrt ((phiSeg μ w Y q M 0) ^ ((1 : ℝ) / q)) := by
    have hfun : (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) = partialSum w Y M :=
      funext fun ω ↦ (partialSum_def w Y M ω).symm
    rw [hfun, eLpNorm_toReal_eq_integral_rpow hq (memLp_partialSum hY w hq M), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hphi_nn]
    have hphi_eq : phiSeg μ w Y q M 0 = ∫ ω, ‖partialSum w Y M ω‖ ^ (2 * (q : ℝ)) ∂μ := by
      simp only [phiSeg_def, segSum_def, zero_smul, add_zero]
    rw [hphi_eq]; congr 1; field_simp [hq_pos.ne']
  rw [hnorm_eq]
  have hsqrt := Real.sqrt_le_sqrt hphi_le_C
  have hsqrt_nn := Real.sqrt_nonneg C
  dsimp only [C] at hsqrt hsqrt_nn ⊢
  linarith

private noncomputable def matrixToEuclidean (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin n × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v (i, j))
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

private lemma eLpNorm_comp_matrixToEuclidean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {f : Ω → Matrix (Fin n) (Fin n) ℂ} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ matrixToEuclidean n (f ω)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae ((matrixToEuclidean n).continuous.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun ω ↦ (matrixToEuclidean n).norm_map (f ω))

/-- Frobenius-norm complex matrix corollary of Theorem 1 (`thm:L_mixing_sum`,
`arXiv:2504.00217v2`) for real $q \ge 1$. -/
theorem theorem_L_mixing_sum_matrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) (M : ℕ) (q : ℝ≥0) (hq : 1 ≤ q) :
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        mixingSum μ 𝒢 Y (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2) := by
  let e := matrixToEuclidean n
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
    e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun k ω ↦ e (Y k ω)
  have hY_ae : ∀ k, AEStronglyMeasurable (Y k) μ := fun k ↦
    ((hY.stronglyMeasurable k).mono (hY.pastFuture.past_le k)).aestronglyMeasurable
  have heLp_Y : ∀ k (p : ℝ≥0∞), eLpNorm (Z k) p μ = eLpNorm (Y k) p μ := fun k p ↦
    eLpNorm_comp_matrixToEuclidean (hY_ae k) p
  have hcond : ∀ k τ, (fun ω ↦ Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) =ᵐ[μ]
      fun ω ↦ e (Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) := fun k τ ↦ by
    have hcomm : T ∘ μ[Y k | 𝒢 (k - τ)] =ᵐ[μ] μ[T ∘ Y k | 𝒢 (k - τ)] :=
      T.comp_condExp_comm (hY.integrable k)
    filter_upwards [hcomm] with ω hω
    have hTe : ∀ A, T A = e A := fun _ ↦ rfl
    have hTZ : T ∘ Y k = Z k := rfl
    rw [hTZ] at hω; rw [← hω, Function.comp_apply, hTe, map_sub]
  have heLp_diff : ∀ k τ (p : ℝ≥0),
      eLpNorm (fun ω ↦ Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) p μ =
        eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) p μ := fun k τ p ↦ by
    have hd_ae : AEStronglyMeasurable (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) μ :=
      (hY_ae k).sub
        (stronglyMeasurable_condExp.mono (hY.pastFuture.future_le (k - τ))).aestronglyMeasurable
    rw [eLpNorm_congr_ae (hcond k τ), eLpNorm_comp_matrixToEuclidean hd_ae]
  have hZ_mix : IsDiscreteLMixing μ ℱ 𝒢 Z := by
    rw [isDiscreteLMixing_def]
    refine ⟨hY.pastFuture, fun k ↦ e.continuous.comp_stronglyMeasurable (hY.stronglyMeasurable k),
      fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · simp_rw [heLp_Y]; exact hY.moment_lt_top hp
    · simp_rw [heLp_diff]; exact hY.mixingSum_lt_top hp
  have hZ_zero : ∀ k : ℕ, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    have h1 : ∫ ω, T (Y k ω) ∂μ = T (∫ ω, Y k ω ∂μ) := T.integral_comp_comm (hY.integrable k)
    have h2 : (fun ω ↦ Z k ω) = fun ω ↦ T (Y k ω) := rfl
    rw [h2, h1, hzero k, map_zero]
  have hM_eq : momentBound μ Z (2 * q) = momentBound μ Y (2 * q) := by
    rw [momentBound_def, momentBound_def]; congr 2; ext k; exact heLp_Y k _
  have hG_eq : mixingSum μ 𝒢 Z (2 * q) = mixingSum μ 𝒢 Y (2 * q) := by
    rw [mixingSum_def, mixingSum_def]; congr 1; ext τ
    rw [mixingCoeff_def, mixingCoeff_def]; congr 2; ext k; congr 1; ext _; exact heLp_diff k τ _
  have hsum_eq : eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Z k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hfun : (fun ω ↦ ∑ k ∈ Finset.range M, w k • Z k ω) =
        fun ω ↦ e (∑ k ∈ Finset.range M, w k • Y k ω) := by
      ext ω; simp only [Z, map_sum, map_smul]
    have hs_ae : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) μ :=
      (memLp_finsetSum _ fun k (_ : k ∈ Finset.range M) ↦
        (hY.memLp (one_le_two_mul_nnreal hq) k).const_smul (w k)).aestronglyMeasurable
    rw [hfun, eLpNorm_comp_matrixToEuclidean hs_ae]
  have hmain := theorem_L_mixing_sum hZ_mix hZ_zero w M q hq
  rwa [hsum_eq, hM_eq, hG_eq] at hmain

end Papers.arxiv_2504_00217
