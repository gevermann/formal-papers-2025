module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.EuclideanFourierDimension
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2510_09818.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Kahane Reduction for the Fourier Dimension of Process Graphs

This module proves the dyadic-grid Borel–Cantelli reduction (`arXiv:2510.09818v1`,
`fourier-dim-4.tex`, Proposition `pr:Fdim`) yielding almost sure lower bounds on
`MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω))` from Fourier moment estimates:

* `ae_euclideanFourierDim_graph_ge_of_moment_bounds`: for a generic continuous process `B` with
  polynomial `2q`-th moment decay for `graphFourier (B · ω)` along horizontal (`|ξ₁|^(-q γ₁)`)
  and vertical-cone (`|ξ₂|^(-q γ₂)` for `|ξ₁| ≤ |ξ₂|`) directions,
  `min γ₁ γ₂ ≤ euclideanFourierDim (pathGraphSet (B · ω))` almost surely (no `0 < γ₁, γ₂` needed).
* `ae_euclideanFourierDim_graph_eq_one_of_moment_bounds`: when `1 ≤ γ₁, γ₂`, combining with
  `MeasureTheory.euclideanFourierDim_graph_le_one` yields `euclideanFourierDim = 1` almost surely.
* `ae_euclideanFourierDim_graph_ge_of_gaussian_moment_bounds` and
  `ae_euclideanFourierDim_graph_eq_one_of_gaussian_moment_bounds`: for any
  centered Gaussian process `B` (the Section 2.1 standing context of `fourier-dim-4.tex:321-326`),
  vertical `2q`-th moment decay of `imageFourier (B · ω) ξ₂` (`\hat{\nu}(\xi_2)`) implies the
  same bound for `graphFourier (B · ω) ξ₁ ξ₂` via Fubini and positivity of the Gaussian
  characteristic function, yielding `min γ₁ γ₂ ≤ euclideanFourierDim (pathGraphSet (B · ω))` a.s.
* `not_graphFourier_moment_le_imageFourier_of_non_gaussian` and
  `not_graphFourier_moment_le_imageFourier_of_non_centered_gaussian`: explicit counterexamples
  showing that the vertical-cone domination `E[‖graphFourier‖^(2q)] ≤ E[‖imageFourier‖^(2q)]`
  fails whenever either Gaussianity or zero mean is dropped.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

/-! ### 1. Measurability and Lipschitz Approximation of `graphFourier` -/

theorem aemeasurable_graphFourier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω)) (ξ₁ ξ₂ : ℝ) :
    AEMeasurable (fun ω ↦ graphFourier (B · ω) ξ₁ ξ₂) P := by
  let integrand : Ω → ℝ → ℂ := fun ω t ↦
    Complex.exp (-((2 * Real.pi * (ξ₁ * t + ξ₂ * B t.toNNReal ω) : ℝ) : ℂ) * Complex.I)
  let riemannSum : ℕ → Ω → ℂ := fun n ω ↦
    ∑ k : Fin (n + 1), (((n : ℝ) + 1)⁻¹ : ℝ) • integrand ω ((k : ℝ) / ((n : ℝ) + 1))
  have hR_meas : ∀ n : ℕ, AEMeasurable (riemannSum n) P := fun n ↦ by
    refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (-((2 * Real.pi *
        (ξ₁ * ((k : ℝ) / ((n : ℝ) + 1)) + ξ₂ * y) : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact (hcont.measurable.comp_aemeasurable
      (hB_meas ((k : ℝ) / ((n : ℝ) + 1)).toNNReal)).const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ riemannSum n ω) atTop (𝓝 (graphFourier (B · ω) ξ₁ ξ₂)) := by
    filter_upwards [hB_cont] with ω hω
    have hω_cont : Continuous (fun t : ℝ ↦ B t.toNNReal ω) := hω.comp continuous_real_toNNReal
    rw [graphFourier_eq_integral hω_cont.aemeasurable ξ₁ ξ₂]
    let stepFn : ℕ → ℝ → ℂ := fun n t ↦ ∑ k : Fin (n + 1),
      (Set.Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))).indicator
        (fun _ ↦ integrand ω ((k : ℝ) / ((n : ℝ) + 1))) t
    have hstep_at : ∀ (n : ℕ) (k : Fin (n + 1)) (t : ℝ),
        t ∈ Set.Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) →
        stepFn n t = integrand ω ((k : ℝ) / ((n : ℝ) + 1)) := fun n k t hk ↦ by
      dsimp only [stepFn]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hj ↦ hjk ?_) _)
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      · exact Set.indicator_of_mem hk _
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · have : ((j : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) := by
            gcongr; exact_mod_cast hlt
          linarith [hj.2, hk.1]
        · have : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ (j : ℝ) / ((n : ℝ) + 1) := by
            gcongr; exact_mod_cast hgt
          linarith [hk.2, hj.1]
    have hstep_int : ∀ n : ℕ, (∫ t in Set.Icc (0 : ℝ) 1, stepFn n t) = riemannSum n ω :=
      fun n ↦ by
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        dsimp only [stepFn]
        rw [integral_finsetSum Finset.univ
          fun k _ ↦ (integrable_const _).indicator measurableSet_Ico]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [setIntegral_indicator measurableSet_Ico]
        have hsub : Set.Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) ⊆
            Set.Icc (0 : ℝ) 1 := fun t ht ↦
          ⟨le_trans (by positivity) ht.1,
            ht.2.le.trans ((div_le_one hden).mpr (by exact_mod_cast k.2))⟩
        have hlen : ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) =
            ((n : ℝ) + 1)⁻¹ := by field_simp [hden.ne']; ring
        rw [Set.inter_eq_right.mpr hsub, setIntegral_const, Measure.real, Real.volume_Ico,
          hlen, ENNReal.toReal_ofReal (by positivity)]
    simp_rw [← hstep_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        aestronglyMeasurable_const.indicator measurableSet_Ico)
      (integrable_const (1 : ℝ)) (fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_) ?_
    · by_cases hmem : ∃ k : Fin (n + 1),
          t ∈ Set.Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
      · obtain ⟨k, hk⟩ := hmem
        rw [hstep_at n k t hk]
        dsimp only [integrand]
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      · have hsum0 : stepFn n t = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hj ↦ hmem ⟨j, hj⟩) _
        rw [hsum0, norm_zero]; exact zero_le_one
    · have hae_ico : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (fun t ⟨ht1, ht2⟩ ↦ ?_) (measure_singleton 1)
        simp only [Set.mem_ofPred_eq, Set.mem_Ico, not_and_or, not_le, not_lt] at ht1
        rcases ht1 with h0 | h1
        · linarith [ht2.1]
        · exact Set.mem_singleton_iff.mpr (le_antisymm ht2.2 h1)
      filter_upwards [hae_ico] with t ht
      have hcont_int : Continuous (integrand ω) := by dsimp only [integrand]; fun_prop
      let pts : ℕ → ℝ := fun n ↦ (⌊((n : ℝ) + 1) * t⌋₊ : ℝ) / ((n : ℝ) + 1)
      have hstep_eq : ∀ n : ℕ, stepFn n t = integrand ω (pts n) := fun n ↦ by
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hk₀_lt : ⌊((n : ℝ) + 1) * t⌋₊ < n + 1 :=
          (Nat.floor_lt (mul_nonneg hden.le ht.1)).mpr (by push_cast; nlinarith [ht.2])
        exact hstep_at n ⟨⌊((n : ℝ) + 1) * t⌋₊, hk₀_lt⟩ t ⟨(div_le_iff₀ hden).mpr
          ((Nat.floor_le (mul_nonneg hden.le ht.1)).trans_eq (mul_comm _ _)),
          (lt_div_iff₀ hden).mpr ((mul_comm t _).symm ▸ Nat.lt_floor_add_one _)⟩
      have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr (fun n ↦ one_div _)
      have hpts_tend : Tendsto pts atTop (𝓝 t) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hinv_tend
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlo : pts n ≤ t := (div_le_iff₀ hden).mpr
          ((Nat.floor_le (mul_nonneg hden.le ht.1)).trans_eq (mul_comm _ _))
        have hhi : t < pts n + ((n : ℝ) + 1)⁻¹ := by
          have h1 : t < ((⌊((n : ℝ) + 1) * t⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) :=
            (lt_div_iff₀ hden).mpr ((mul_comm t _).symm ▸ Nat.lt_floor_add_one _)
          simpa [pts, add_div, one_div] using h1
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
      rw [show (fun n ↦ stepFn n t) = integrand ω ∘ pts from funext hstep_eq]
      exact (hcont_int.tendsto t).comp hpts_tend
  exact aemeasurable_of_tendsto_metrizable_ae' hR_meas hlim

private lemma graphFourier_sub_norm_le {Bω : ℝ≥0 → ℝ} (hBω : Continuous Bω)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Bω t.toNNReal| ≤ M) (ξ₁ ξ₂ m₁ m₂ : ℝ) :
    ‖graphFourier Bω ξ₁ ξ₂ - graphFourier Bω m₁ m₂‖ ≤
      2 * Real.pi * (|ξ₁ - m₁| + M * |ξ₂ - m₂|) := by
  have hBω_cont : Continuous (fun t : ℝ ↦ Bω t.toNNReal) := hBω.comp continuous_real_toNNReal
  rw [graphFourier_eq_integral hBω_cont.aemeasurable,
    graphFourier_eq_integral hBω_cont.aemeasurable]
  let g₁ : ℝ → ℂ := fun t ↦
    Complex.exp (-((2 * Real.pi * (ξ₁ * t + ξ₂ * Bω t.toNNReal) : ℝ) : ℂ) * Complex.I)
  let g₂ : ℝ → ℂ := fun t ↦
    Complex.exp (-((2 * Real.pi * (m₁ * t + m₂ * Bω t.toNNReal) : ℝ) : ℂ) * Complex.I)
  have hg_int : ∀ a b : ℝ, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-((2 * Real.pi * (a * t + b * Bω t.toNNReal) : ℝ) : ℂ) * Complex.I))
      (Set.Icc (0 : ℝ) 1) := fun a b ↦
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hg₁_int : IntegrableOn g₁ (Set.Icc (0 : ℝ) 1) := hg_int ξ₁ ξ₂
  have hg₂_int : IntegrableOn g₂ (Set.Icc (0 : ℝ) 1) := hg_int m₁ m₂
  rw [← integral_sub (f := g₁) (g := g₂) hg₁_int hg₂_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g₁ t - g₂ t‖ ≤ 2 * Real.pi * (|ξ₁ - m₁| + M * |ξ₂ - m₂|) := fun t ht ↦ by
    let u₁ : ℝ := 2 * Real.pi * (ξ₁ * t + ξ₂ * Bω t.toNNReal)
    let u₂ : ℝ := 2 * Real.pi * (m₁ * t + m₂ * Bω t.toNNReal)
    have hfac : g₁ t - g₂ t = Complex.exp (-((u₂ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((u₂ - u₁ : ℝ) : ℂ)) - 1) := by
      dsimp only [g₁, g₂, u₁, u₂]; rw [mul_sub_left_distrib, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnorm : ‖g₁ t - g₂ t‖ ≤ |u₁ - u₂| := by
      rw [hfac, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa only [Real.norm_eq_abs, abs_sub_comm] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := u₂ - u₁)
    have hdiff : |u₁ - u₂| ≤ 2 * Real.pi * (|ξ₁ - m₁| + M * |ξ₂ - m₂|) := by
      have hu : u₁ - u₂ = 2 * Real.pi * ((ξ₁ - m₁) * t + (ξ₂ - m₂) * Bω t.toNNReal) := by
        dsimp only [u₁, u₂]; ring
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      rw [hu, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |(ξ₁ - m₁) * t + (ξ₂ - m₂) * Bω t.toNNReal|
          ≤ |ξ₁ - m₁| * |t| + |ξ₂ - m₂| * |Bω t.toNNReal| := by
            simpa only [abs_mul] using abs_add_le ((ξ₁ - m₁) * t) ((ξ₂ - m₂) * Bω t.toNNReal)
        _ ≤ |ξ₁ - m₁| * 1 + |ξ₂ - m₂| * M := by gcongr; exact hM t ht
        _ = |ξ₁ - m₁| + M * |ξ₂ - m₂| := by ring
    exact hnorm.trans hdiff
  calc ∫ t in Set.Icc (0 : ℝ) 1, ‖g₁ t - g₂ t‖
      ≤ ∫ _ in Set.Icc (0 : ℝ) 1, 2 * Real.pi * (|ξ₁ - m₁| + M * |ξ₂ - m₂|) :=
        setIntegral_mono_on (hg₁_int.sub hg₂_int).norm (integrableOn_const (hs := by simp))
          measurableSet_Icc hpt
    _ = 2 * Real.pi * (|ξ₁ - m₁| + M * |ξ₂ - m₂|) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]

/-! ### 2. Dyadic Lattice Grid and Borel–Cantelli Decay Estimate -/

private def dyadicGrid (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 ^ (2 * n + 2) : ℤ)) (2 ^ (2 * n + 2))) ×ˢ
    (Finset.Icc (-(2 ^ (2 * n + 2) : ℤ)) (2 ^ (2 * n + 2)))).filter
    fun k ↦ 2 ^ (2 * n - 1) ≤ max k.1.natAbs k.2.natAbs

private lemma mem_dyadicGrid_iff {n : ℕ} {k : ℤ × ℤ} :
    k ∈ dyadicGrid n ↔
      k.1.natAbs ≤ 2 ^ (2 * n + 2) ∧ k.2.natAbs ≤ 2 ^ (2 * n + 2) ∧
        2 ^ (2 * n - 1) ≤ max k.1.natAbs k.2.natAbs := by
  simp only [dyadicGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hbound : ∀ z : ℤ,
      (-(2 ^ (2 * n + 2) : ℤ) ≤ z ∧ z ≤ (2 ^ (2 * n + 2) : ℤ)) ↔
        z.natAbs ≤ 2 ^ (2 * n + 2) := fun z ↦ by
    have hpow : (2 ^ (2 * n + 2) : ℤ) = ((2 ^ (2 * n + 2) : ℕ) : ℤ) := by norm_cast
    rw [hpow]; omega
  simp only [hbound]; tauto

private lemma card_dyadicGrid_le (n : ℕ) :
    ((dyadicGrid n).card : ℝ) ≤ 81 * (2 : ℝ) ^ (4 * (n : ℝ)) := by
  have hsub : (dyadicGrid n).card ≤
      (Finset.Icc (-(2 ^ (2 * n + 2) : ℤ)) (2 ^ (2 * n + 2))).card ^ 2 :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, sq])
  have hle : (-(2 ^ (2 * n + 2) : ℤ)) ≤ (2 ^ (2 * n + 2) : ℤ) + 1 := by
    have : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * n + 2) := pow_nonneg (by norm_num) _
    omega
  have hcast : ((dyadicGrid n).card : ℝ) ≤ ((2 * (2 ^ (2 * n + 2) : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
    have h1 : ((dyadicGrid n).card : ℝ) ≤
        (((Finset.Icc (-(2 ^ (2 * n + 2) : ℤ)) (2 ^ (2 * n + 2))).card : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast hsub
    rwa [Int.card_Icc_of_le _ _ hle, show (2 ^ (2 * n + 2) : ℤ) + 1 - -(2 ^ (2 * n + 2) : ℤ) =
      2 * (2 ^ (2 * n + 2) : ℤ) + 1 by ring] at h1
  have hlin : ((2 * (2 ^ (2 * n + 2) : ℤ) + 1 : ℤ) : ℝ) ≤ 9 * (2 : ℝ) ^ (2 * n) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
    linarith [show (2 : ℝ) ^ (2 * n + 2) = 4 * (2 : ℝ) ^ (2 * n) by ring]
  calc ((dyadicGrid n).card : ℝ)
      ≤ ((2 * (2 ^ (2 * n + 2) : ℤ) + 1 : ℤ) : ℝ) ^ 2 := hcast
    _ ≤ (9 * (2 : ℝ) ^ (2 * n)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
    _ = 81 * (2 : ℝ) ^ (4 * n) := by ring
    _ = 81 * (2 : ℝ) ^ (4 * (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (4 * n), Nat.cast_mul, Nat.cast_ofNat]

private lemma cast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma tsum_badEvent_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₂ ≠ 0 → |ξ₁| ≤ |ξ₂| →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂))
    {α : ℚ} (hα_lt : (α : ℝ) < min 2 (min γ₁ γ₂)) :
    ∑' n : ℕ, P (if n = 0 then ∅ else ⋃ k ∈ dyadicGrid n, {ω : Ω |
      ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) ≤
        ‖graphFourier (B · ω) ((k.1 : ℝ) / (2 : ℝ) ^ n) ((k.2 : ℝ) / (2 : ℝ) ^ n)‖}) ≠ ∞ := by
  let γ : ℝ := min γ₁ γ₂
  have hγ_pos : 0 < γ := lt_min hγ₁ hγ₂
  have hgap : 0 < γ - (α : ℝ) := sub_pos.mpr (hα_lt.trans_le (min_le_right _ _))
  let q : ℕ := Nat.ceil (6 / (γ - (α : ℝ))) + 1
  have hq : 1 ≤ q := Nat.le_add_left 1 _
  have hq_gap : 5 < (γ - (α : ℝ)) * (q : ℝ) := by
    have hceil : 6 / (γ - (α : ℝ)) < (q : ℝ) := by
      dsimp only [q]; push_cast; linarith [Nat.le_ceil (6 / (γ - (α : ℝ)))]
    linarith [(div_lt_iff₀' hgap).mp hceil]
  obtain ⟨C₁, hC₁, hhor⟩ := h_hor q hq
  obtain ⟨C₂, hC₂, hvert⟩ := h_vert q hq
  let C_max : ℝ := max C₁ C₂
  have hC_max : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let C' : ℝ := C_max * (2 : ℝ) ^ ((q : ℝ) * γ)
  have hbad_single : ∀ {n : ℕ}, 1 ≤ n → ∀ k ∈ dyadicGrid n,
      P {ω : Ω | ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) ≤
        ‖graphFourier (B · ω) ((k.1 : ℝ) / (2 : ℝ) ^ n) ((k.2 : ℝ) / (2 : ℝ) ^ n)‖} ≤
        ENNReal.ofReal (C' * (2 : ℝ) ^ (-(n : ℝ) * ((γ - (α : ℝ)) * (q : ℝ)))) := by
    intro n hn k hk
    let m₁ : ℝ := (k.1 : ℝ) / (2 : ℝ) ^ n
    let m₂ : ℝ := (k.2 : ℝ) / (2 : ℝ) ^ n
    have hm_low : (2 : ℝ) ^ (n - 1 : ℕ) ≤ max |m₁| |m₂| := by
      have hpow_eq : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hk_nat : ((2 ^ (2 * n - 1) : ℕ) : ℝ) ≤ ((max k.1.natAbs k.2.natAbs : ℕ) : ℝ) := by
        exact_mod_cast (mem_dyadicGrid_iff.mp hk).2.2
      rw [hpow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hk_nat
      refine ((le_div_iff₀' h2n).mpr hk_nat).trans_eq ?_
      simp only [m₁, m₂, abs_div, abs_of_pos h2n, ← cast_natAbs_eq_abs]
      rcases le_total k.1.natAbs k.2.natAbs with h12 | h21
      · rw [max_eq_right h12, max_eq_right (by gcongr : (k.1.natAbs : ℝ) / (2 : ℝ) ^ n ≤ _)]
      · rw [max_eq_left h21, max_eq_left (by gcongr : (k.2.natAbs : ℝ) / (2 : ℝ) ^ n ≤ _)]
    have hm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1 : ℕ) := one_le_pow₀ (by norm_num)
    have hpow_split : ((2 : ℝ) ^ (n - 1 : ℕ)) ^ (-(q : ℝ) * γ) =
        (2 : ℝ) ^ ((q : ℝ) * γ) * (2 : ℝ) ^ (-(n : ℝ) * ((q : ℝ) * γ)) := by
      have h2eq : (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub hn, Nat.cast_one]
      rw [h2eq, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
    have hmom_bd : ∫ ω, ‖graphFourier (B · ω) m₁ m₂‖ ^ (2 * q) ∂P ≤
        C' * (2 : ℝ) ^ (-(n : ℝ) * ((q : ℝ) * γ)) := by
      have hsub_bd : ∀ {ξ γ₀ C₀ : ℝ}, C₀ ≤ C_max → γ ≤ γ₀ → (2 : ℝ) ^ (n - 1 : ℕ) ≤ |ξ| →
          C₀ * |ξ| ^ (-(q : ℝ) * γ₀) ≤ C' * (2 : ℝ) ^ (-(n : ℝ) * ((q : ℝ) * γ)) := by
        intro ξ γ₀ C₀ hC₀ hγγ₀ hξ
        have hexp : |ξ| ^ (-(q : ℝ) * γ₀) ≤ ((2 : ℝ) ^ (n - 1 : ℕ)) ^ (-(q : ℝ) * γ) :=
          (Real.rpow_le_rpow_of_exponent_le (hm_ge1.trans hξ) (by nlinarith)).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) hξ (by nlinarith [hγ_pos]))
        calc C₀ * |ξ| ^ (-(q : ℝ) * γ₀)
            ≤ C_max * ((2 : ℝ) ^ (n - 1 : ℕ)) ^ (-(q : ℝ) * γ) :=
              mul_le_mul hC₀ hexp (Real.rpow_nonneg (abs_nonneg _) _) hC_max.le
          _ = C' * (2 : ℝ) ^ (-(n : ℝ) * ((q : ℝ) * γ)) := by
              rw [hpow_split]; dsimp only [C']; ring
      rcases le_total |m₂| |m₁| with h12 | h21
      · have hm₁_ge : (2 : ℝ) ^ (n - 1 : ℕ) ≤ |m₁| := by rwa [max_eq_left h12] at hm_low
        exact (hhor m₁ m₂ (abs_pos.mp (lt_of_lt_of_le (by positivity) hm₁_ge))).trans
          (hsub_bd (le_max_left _ _) (min_le_left _ _) hm₁_ge)
      · have hm₂_ge : (2 : ℝ) ^ (n - 1 : ℕ) ≤ |m₂| := by rwa [max_eq_right h21] at hm_low
        exact (hvert m₁ m₂ (abs_pos.mp (lt_of_lt_of_le (by positivity) hm₂_ge)) h21).trans
          (hsub_bd (le_max_right _ _) (min_le_right _ _) hm₂_ge)
    let ε : ℝ := (2 : ℝ) ^ (-(n : ℝ) * ((α : ℝ) * (q : ℝ)))
    let E₁ : Set Ω :=
      {ω : Ω | ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) ≤ ‖graphFourier (B · ω) m₁ m₂‖}
    let E₂ : Set Ω := {ω : Ω | ε ≤ ‖graphFourier (B · ω) m₁ m₂‖ ^ (2 * q)}
    have hE_sub : E₁ ⊆ E₂ := fun ω hω ↦ by
      have hpow_le := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hω (2 * q)
      have hε_eq : (((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2)) ^ (2 * q) = ε := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2)) (2 * q),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring
      change ε ≤ ‖graphFourier (B · ω) m₁ m₂‖ ^ (2 * q)
      rwa [hε_eq] at hpow_le
    have hae_gf := ((aemeasurable_graphFourier hB_meas hB_cont m₁ m₂).norm.pow_const (2 * q))
    have hf_int : Integrable (fun ω ↦ ‖graphFourier (B · ω) m₁ m₂‖ ^ (2 * q)) P :=
      Integrable.of_bound hae_gf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_one₀ (norm_nonneg _) (norm_graphFourier_le_one (B · ω) m₁ m₂))
    have hmarkov : ε * P.real E₂ ≤ ∫ ω, ‖graphFourier (B · ω) m₁ m₂‖ ^ (2 * q) ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
        hf_int ε
    have hE₁_real : P.real E₁ ≤ C' * (2 : ℝ) ^ (-(n : ℝ) * ((γ - (α : ℝ)) * (q : ℝ))) := by
      have hdiv : P.real E₂ ≤ (C' * (2 : ℝ) ^ (-(n : ℝ) * ((q : ℝ) * γ))) / ε :=
        (le_div_iff₀' (Real.rpow_pos_of_pos two_pos _)).mpr (hmarkov.trans hmom_bd)
      refine (measureReal_mono hE_sub).trans (hdiv.trans_eq ?_)
      dsimp only [ε]
      rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_assoc, ← Real.rpow_add two_pos]
      congr 2; ring
    rw [show P E₁ = ENNReal.ofReal (P.real E₁) by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P E₁)]]
    exact ENNReal.ofReal_le_ofReal hE₁_real
  let r : ℝ := (2 : ℝ) ^ (-((γ - (α : ℝ)) * (q : ℝ) - 4))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hbad_le : ∀ n : ℕ, P (if n = 0 then ∅ else ⋃ k ∈ dyadicGrid n, {ω : Ω |
        ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) ≤
          ‖graphFourier (B · ω) ((k.1 : ℝ) / (2 : ℝ) ^ n) ((k.2 : ℝ) / (2 : ℝ) ^ n)‖}) ≤
      ENNReal.ofReal (81 * C') * (ENNReal.ofReal r) ^ n := fun n ↦ by
    rcases n with _ | n
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hsum_bd : (∑ k ∈ dyadicGrid (n + 1), P {ω : Ω |
            ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ)) ^ (-(α : ℝ) / 2) ≤
              ‖graphFourier (B · ω) ((k.1 : ℝ) / (2 : ℝ) ^ (n + 1))
                ((k.2 : ℝ) / (2 : ℝ) ^ (n + 1))‖}) ≤
          ((dyadicGrid (n + 1)).card : ℝ≥0∞) * ENNReal.ofReal
            (C' * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * ((γ - (α : ℝ)) * (q : ℝ)))) :=
        (Finset.sum_le_sum fun k hk ↦ hbad_single (Nat.le_add_left 1 n) k hk).trans_eq (by simp)
      refine hsum_bd.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_eq : (2 : ℝ) ^ (4 * ((n + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * ((γ - (α : ℝ)) * (q : ℝ))) = r ^ (n + 1) := by
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((γ - (α : ℝ)) * (q : ℝ) - 4))) (n + 1),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; ring
      calc ((dyadicGrid (n + 1)).card : ℝ) *
            (C' * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * ((γ - (α : ℝ)) * (q : ℝ))))
          ≤ (81 * (2 : ℝ) ^ (4 * ((n + 1 : ℕ) : ℝ))) *
              (C' * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * ((γ - (α : ℝ)) * (q : ℝ)))) := by
            gcongr; exact card_dyadicGrid_le (n + 1)
        _ = (81 * C') * r ^ (n + 1) := by rw [← hpow_eq]; ring
  have htsum_lt : ∑' n : ℕ, ENNReal.ofReal (81 * C') * (ENNReal.ofReal r) ^ n < ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hr_lt))
  exact ne_top_of_le_ne_top htsum_lt.ne (tsum_le_tsum hbad_le)

private lemma fourierDim_le_of_dyadic_good {Bω : ℝ≥0 → ℝ} (hBω : Continuous Bω)
    {α : ℚ} (hα_pos : 0 < (α : ℝ)) (hα2 : (α : ℝ) < 2) {N₀ : ℕ} (hN₀_ge1 : 1 ≤ N₀)
    (hω_good : ∀ {n : ℕ}, N₀ ≤ n → ∀ k ∈ dyadicGrid n,
      ‖graphFourier Bω ((k.1 : ℝ) / (2 : ℝ) ^ n) ((k.2 : ℝ) / (2 : ℝ) ^ n)‖ <
        ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2)) :
    (α : ℝ) ≤ MeasureTheory.euclideanFourierDim (pathGraphSet Bω) := by
  have hBω_cont : ContinuousOn (fun t : ℝ ↦ Bω t.toNNReal) (Set.Icc (0 : ℝ) 1) :=
    (hBω.comp continuous_real_toNNReal).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hBω_cont
  let M_ω : ℝ := max 0 M₀
  have hM_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Bω t.toNNReal| ≤ M_ω := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_right _ _)
  let μ_ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨graphMeasure Bω, isProbabilityMeasure_graphMeasure_of_continuousOn hBω_cont⟩
  have hcompl : (μ_ω : Measure (EuclideanSpace ℝ (Fin 2))) (pathGraphSet Bω)ᶜ = 0 :=
    graphMeasure_compl_pathGraphSet_eq_zero hBω_cont
  let C_hi : ℝ := (1 + 2 * Real.pi * (1 + M_ω)) * (2 * Real.sqrt 2) ^ ((α : ℝ) / 2)
  let C_lo : ℝ := ((2 : ℝ) ^ (N₀ + 1)) ^ ((α : ℝ) / 2)
  refine le_euclideanFourierDim_of_norm_decay hα_pos.le (by simpa using hα2.le) hcompl
    (C := max C_hi C_lo) fun ξ hξ ↦ ?_
  have hfour_eq : fourierMeasure (μ_ω : Measure (EuclideanSpace ℝ (Fin 2))) ξ =
      graphFourier Bω (ξ 0) (ξ 1) := by
    have hξ_eq : WithLp.toLp 2 ![ξ 0, ξ 1] = ξ := by ext i; fin_cases i <;> rfl
    change fourierMeasure (graphMeasure Bω) ξ = _
    rw [graphFourier_apply, hξ_eq]
  rw [hfour_eq]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  by_cases hsmall : ‖ξ‖ < (2 : ℝ) ^ (N₀ + 1)
  · have h2 : (1 : ℝ) ≤ C_lo * ‖ξ‖ ^ (-(α : ℝ) / 2) := by
      have hrpow : ((2 : ℝ) ^ (N₀ + 1)) ^ (-(α : ℝ) / 2) ≤ ‖ξ‖ ^ (-(α : ℝ) / 2) := by
        rw [show (-(α : ℝ) / 2 : ℝ) = -((α : ℝ) / 2) by ring,
          Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hξ_pos.le hsmall.le (by positivity))
      calc (1 : ℝ) = C_lo * ((2 : ℝ) ^ (N₀ + 1)) ^ (-(α : ℝ) / 2) := by
            dsimp only [C_lo]
            rw [← Real.rpow_add (by positivity), show (α : ℝ) / 2 + -(α : ℝ) / 2 = 0 by ring,
              Real.rpow_zero]
        _ ≤ C_lo * ‖ξ‖ ^ (-(α : ℝ) / 2) := by gcongr
    exact (norm_graphFourier_le_one Bω _ _).trans
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ_pos.le _)))
  · push Not at hsmall
    let M_ξ : ℝ := max |ξ 0| |ξ 1|
    have hMξ_ge : ‖ξ‖ / Real.sqrt 2 ≤ M_ξ := by
      have hsq : ‖ξ‖ ^ 2 ≤ 2 * M_ξ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        linarith [pow_le_pow_left₀ (abs_nonneg _) (le_max_left |ξ 0| |ξ 1|) 2,
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right |ξ 0| |ξ 1|) 2]
      refine (div_le_iff₀' (Real.sqrt_pos.mpr two_pos)).mpr
        ((Real.sqrt_sq hξ_pos.le).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq ?_))
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (le_trans (abs_nonneg _) (le_max_left _ _))]
    have hMξ_pow : (2 : ℝ) ^ N₀ ≤ M_ξ := by
      have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      calc (2 : ℝ) ^ N₀ = (2 : ℝ) ^ (N₀ + 1) / 2 := by ring
        _ ≤ (2 : ℝ) ^ (N₀ + 1) / Real.sqrt 2 := by gcongr
        _ ≤ ‖ξ‖ / Real.sqrt 2 := by gcongr
        _ ≤ M_ξ := hMξ_ge
    let n : ℕ := Nat.log 2 ⌊M_ξ⌋₊
    have hn_ge : N₀ ≤ n := Nat.le_log_of_pow_le one_lt_two (Nat.le_floor (by simpa using hMξ_pow))
    have hn_ge1 : 1 ≤ n := hN₀_ge1.trans hn_ge
    have hfl_pos : ⌊M_ξ⌋₊ ≠ 0 := by
      have : 1 ≤ 2 ^ N₀ := Nat.one_le_pow N₀ 2 two_pos
      have : 2 ^ N₀ ≤ ⌊M_ξ⌋₊ := Nat.le_floor (by simpa using hMξ_pow)
      omega
    have hn_hi : M_ξ < (2 : ℝ) ^ (n + 1) := (Nat.lt_floor_add_one M_ξ).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊M_ξ⌋₊)
    let k₁ : ℤ := ⌊(2 : ℝ) ^ n * ξ 0⌋
    let k₂ : ℤ := ⌊(2 : ℝ) ^ n * ξ 1⌋
    let m₁ : ℝ := (k₁ : ℝ) / (2 : ℝ) ^ n
    let m₂ : ℝ := (k₂ : ℝ) / (2 : ℝ) ^ n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hround : ∀ x : ℝ, |x - (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
      fun x ↦ by
        have hlo : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n ≤ x :=
          (div_le_iff₀' h2n_pos).mpr (Int.floor_le _)
        have hhi : x < (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n + (2 : ℝ) ^ (-(n : ℝ)) := by
          have h1 : x < ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n :=
            (lt_div_iff₀ h2n_pos).mpr ((mul_comm x _).symm ▸ Int.lt_floor_add_one _)
          have h2 : ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n =
              (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n + (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [add_div, one_div, Real.rpow_neg two_pos.le, Real.rpow_natCast]
          exact h1.trans_eq h2
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hd₁ : |ξ 0 - m₁| ≤ (2 : ℝ) ^ (-(n : ℝ)) := hround (ξ 0)
    have hd₂ : |ξ 1 - m₂| ≤ (2 : ℝ) ^ (-(n : ℝ)) := hround (ξ 1)
    have hmem_grid : (k₁, k₂) ∈ dyadicGrid n := by
      have hrpow_le1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg two_pos.le]
        exact inv_le_one_of_one_le₀ (by rw [Real.rpow_natCast]; exact one_le_pow₀ (by norm_num))
      have hk_eq : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ) / (2 : ℝ) ^ n| * (2 : ℝ) ^ n := fun z ↦ by
        rw [abs_div, abs_of_pos h2n_pos, div_mul_cancel₀ _ h2n_pos.ne', cast_natAbs_eq_abs]
      have hk_up : ∀ {x : ℝ} {k : ℤ}, |x| ≤ M_ξ →
          |x - (k : ℝ) / (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (-(n : ℝ)) → k.natAbs ≤ 2 ^ (2 * n + 2) :=
        fun {x k} hx hdx ↦ by
          have hm_le : |(k : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (n + 2) := by
            have hsub := abs_sub_le ((k : ℝ) / (2 : ℝ) ^ n) x 0
            rw [sub_zero, sub_zero, abs_sub_comm] at hsub
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
            linarith [add_le_add hx (hdx.trans hrpow_le1),
              show (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) by ring]
          have hnat_lt : (k.natAbs : ℝ) < ((2 ^ (2 * n + 2) : ℕ) : ℝ) := by
            rw [hk_eq k, Nat.cast_pow, Nat.cast_ofNat]
            exact (mul_lt_mul_of_pos_right hm_le h2n_pos).trans_eq (by ring)
          exact le_of_lt (Nat.cast_lt.mp hnat_lt)
      have hk_lo : 2 ^ (2 * n - 1) ≤ max k₁.natAbs k₂.natAbs := by
        have hpow_eq : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
        have hn_lo : (2 : ℝ) ^ n ≤ M_ξ :=
          (show (2 ^ n : ℝ) ≤ (⌊M_ξ⌋₊ : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hfl_pos).trans
            (Nat.floor_le (le_trans (by positivity) hMξ_pow))
        have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1 : ℕ) := one_le_pow₀ (by norm_num)
        have h2n_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
          rw [← pow_succ', Nat.sub_add_cancel hn_ge1]
        have hsub_ge : (2 : ℝ) ^ (n - 1 : ℕ) ≤ M_ξ - (2 : ℝ) ^ (-(n : ℝ)) := by linarith
        have hpair : ∀ {x : ℝ} {k : ℤ}, M_ξ ≤ |x| →
            |x - (k : ℝ) / (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (-(n : ℝ)) → 2 ^ (2 * n - 1) ≤ k.natAbs :=
          fun {x k} hx hdx ↦ by
            have hm_ge : (2 : ℝ) ^ (n - 1 : ℕ) ≤ |(k : ℝ) / (2 : ℝ) ^ n| := by
              linarith [abs_sub_abs_le_abs_sub x ((k : ℝ) / (2 : ℝ) ^ n), sub_le_sub hx hdx]
            have hnat_le : ((2 ^ (2 * n - 1) : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := by
              rw [hpow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hk_eq k,
                mul_comm |(k : ℝ) / (2 : ℝ) ^ n|]
              exact mul_le_mul_of_nonneg_left hm_ge h2n_pos.le
            exact Nat.cast_le.mp hnat_le
        rcases le_total |ξ 1| |ξ 0| with h10 | h01
        · exact le_trans (hpair (by dsimp only [M_ξ]; rw [max_eq_left h10]) hd₁) (le_max_left _ _)
        · exact le_trans (hpair (by dsimp only [M_ξ]; rw [max_eq_right h01]) hd₂) (le_max_right _ _)
      exact mem_dyadicGrid_iff.mpr
        ⟨hk_up (le_max_left _ _) hd₁, hk_up (le_max_right _ _) hd₂, hk_lo⟩
    have hlat_bd : ‖graphFourier Bω m₁ m₂‖ < ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) :=
      hω_good hn_ge (k₁, k₂) hmem_grid
    have hdiff_bd : ‖graphFourier Bω (ξ 0) (ξ 1) - graphFourier Bω m₁ m₂‖ ≤
        2 * Real.pi * (1 + M_ω) * (2 : ℝ) ^ (-(n : ℝ)) := by
      refine (graphFourier_sub_norm_le hBω hM_bd (ξ 0) (ξ 1) m₁ m₂).trans ?_
      calc 2 * Real.pi * (|ξ 0 - m₁| + M_ω * |ξ 1 - m₂|)
          ≤ 2 * Real.pi * ((2 : ℝ) ^ (-(n : ℝ)) + M_ω * (2 : ℝ) ^ (-(n : ℝ))) := by gcongr
        _ = 2 * Real.pi * (1 + M_ω) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
    have hrpow_comp : (2 : ℝ) ^ (-(n : ℝ)) ≤ ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) := by
      rw [← Real.rpow_mul two_pos.le]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hα2])
    have hpow_ξ : ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) ≤
        (2 * Real.sqrt 2) ^ ((α : ℝ) / 2) * ‖ξ‖ ^ (-(α : ℝ) / 2) := by
      have h2n_ge : ‖ξ‖ / (2 * Real.sqrt 2) ≤ (2 : ℝ) ^ (n : ℝ) := by
        have hlt : ‖ξ‖ / Real.sqrt 2 < 2 * (2 : ℝ) ^ n :=
          (hMξ_ge.trans_lt hn_hi).trans_eq (by ring)
        rw [Real.rpow_natCast]
        have hlt2 : ‖ξ‖ ≤ 2 * (2 : ℝ) ^ n * Real.sqrt 2 :=
          (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hlt.le
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2)
          ≤ (‖ξ‖ / (2 * Real.sqrt 2)) ^ (-(α : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2n_ge (by linarith)
        _ = (2 * Real.sqrt 2) ^ ((α : ℝ) / 2) * ‖ξ‖ ^ (-(α : ℝ) / 2) := by
            rw [div_eq_mul_inv, Real.mul_rpow hξ_pos.le (by positivity),
              show (-(α : ℝ) / 2 : ℝ) = -((α : ℝ) / 2) by ring,
              Real.rpow_neg hξ_pos.le, Real.rpow_neg (by positivity),
              Real.inv_rpow (by positivity), inv_inv, mul_comm]
    calc ‖graphFourier Bω (ξ 0) (ξ 1)‖
        = ‖(graphFourier Bω (ξ 0) (ξ 1) - graphFourier Bω m₁ m₂) + graphFourier Bω m₁ m₂‖ := by
            ring_nf
      _ ≤ ‖graphFourier Bω (ξ 0) (ξ 1) - graphFourier Bω m₁ m₂‖ +
            ‖graphFourier Bω m₁ m₂‖ := norm_add_le _ _
      _ ≤ 2 * Real.pi * (1 + M_ω) * (2 : ℝ) ^ (-(n : ℝ)) +
            ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) := add_le_add hdiff_bd hlat_bd.le
      _ ≤ 2 * Real.pi * (1 + M_ω) * ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) +
            ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) := by gcongr
      _ = (1 + 2 * Real.pi * (1 + M_ω)) * ((2 : ℝ) ^ (n : ℝ)) ^ (-(α : ℝ) / 2) := by ring
      _ ≤ (1 + 2 * Real.pi * (1 + M_ω)) *
            ((2 * Real.sqrt 2) ^ ((α : ℝ) / 2) * ‖ξ‖ ^ (-(α : ℝ) / 2)) := by gcongr
      _ = C_hi * ‖ξ‖ ^ (-(α : ℝ) / 2) := by dsimp only [C_hi]; ring
      _ ≤ max C_hi C_lo * ‖ξ‖ ^ (-(α : ℝ) / 2) := by gcongr; exact le_max_left _ _

/-! ### 3. Public Kahane Reduction Theorems -/

private lemma ae_euclideanFourierDim_graph_ge_min_two_of_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₂ ≠ 0 → |ξ₁| ≤ |ξ₂| →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂)) :
    ∀ᵐ ω ∂P, min 2 (min γ₁ γ₂) ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) := by
  have hae_rat : ∀ᵐ ω ∂P, ∀ α : {α : ℚ // 0 < (α : ℝ) ∧ (α : ℝ) < min 2 (min γ₁ γ₂)},
      (α.1 : ℝ) ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) := by
    refine ae_all_iff.mpr fun ⟨α, hα_pos, hα_lt⟩ ↦ ?_
    have hsum := tsum_badEvent_ne_top hγ₁ hγ₂ hB_meas hB_cont h_hor h_vert hα_lt
    filter_upwards [ae_eventually_notMem hsum, hB_cont] with ω hω_ev hω_cont
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω_ev
    refine fourierDim_le_of_dyadic_good hω_cont hα_pos (hα_lt.trans_le (min_le_left _ _))
      (le_max_right N₁ 1) fun {n} hn k hk ↦ ?_
    have hn_ne : n ≠ 0 := by omega
    have hnot := hN₁ n (le_trans (le_max_left N₁ 1) hn)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_ne)] at hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact hnot k hk
  filter_upwards [hae_rat] with ω hω
  by_contra! hlt
  obtain ⟨α, hα_lo, hα_hi⟩ := exists_rat_btwn hlt
  have hα_pos : 0 < (α : ℝ) := (MeasureTheory.euclideanFourierDim_nonneg _).trans_lt hα_lo
  linarith [hω ⟨α, hα_pos, hα_hi⟩]

private lemma integral_graphFourier_pow_le_imageFourier_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB_gauss : IsGaussianProcess B P)
    (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (q : ℕ) (ξ₁ ξ₂ : ℝ) :
    ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤
      ∫ ω, ‖imageFourier (B · ω) ξ₂‖ ^ (2 * q) ∂P := by
  classical
  let B_cont : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (B · ω) then B t ω else 0
  have hB_cont_all : ∀ ω : Ω, Continuous (B_cont · ω) := fun ω ↦ by
    by_cases hc : Continuous (B · ω)
    · rw [show (fun t ↦ B_cont t ω) = (fun t ↦ B t ω) by funext t; simp [B_cont, hc]]; exact hc
    · rw [show (fun t ↦ B_cont t ω) = fun _ ↦ 0 by funext t; simp [B_cont, hc]]
      exact continuous_const
  have hB_eq_ae : ∀ᵐ ω ∂P, (fun t ↦ B_cont t ω) = (fun t ↦ B t ω) := by
    filter_upwards [hB_cont] with ω hc; funext t; simp [B_cont, hc]
  have hBc_meas : ∀ t : ℝ≥0, AEMeasurable (B_cont t) P := fun t ↦
    (hB_meas t).congr (by filter_upwards [hB_eq_ae] with ω hω; exact (congrFun hω t).symm)
  have hgf_ae : (fun ω ↦ ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q)) =ᵐ[P]
      fun ω ↦ ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) := by
    filter_upwards [hB_eq_ae] with ω hω; rw [hω]
  have hif_ae : (fun ω ↦ ‖imageFourier (B · ω) ξ₂‖ ^ (2 * q)) =ᵐ[P]
      fun ω ↦ ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) := by
    filter_upwards [hB_eq_ae] with ω hω; rw [hω]
  rw [integral_congr_ae hgf_ae, integral_congr_ae hif_ae]
  let ε₀ : Fin (2 * q) → ℤ := fun i ↦ if i.1 < q then 1 else -1
  let e_split : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨q + j.1, by omega⟩
      invFun := fun k ↦ if hk : k.1 < q then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - q, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · dsimp only; split_ifs with h
          · exact False.elim (by omega)
          · congr 1; ext; dsimp; omega
      right_inv := fun k ↦ by
        dsimp only; split_ifs with h
        · rfl
        · ext; dsimp; omega }
  let S : Set (Fin (2 * q) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS_fin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hvol : volume S = 1 := by dsimp only [S]; rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp
    rw [hvol]; exact ENNReal.one_lt_top
  let F : ℝ → (Fin (2 * q) → ℝ) → Ω → ℂ := fun ξ₁' u ω ↦
    Complex.exp (-((2 * Real.pi * ∑ j : Fin (2 * q),
      (ε₀ j : ℝ) * (ξ₁' * u j + ξ₂ * B_cont (u j).toNNReal ω) : ℝ) : ℂ) * Complex.I)
  have hF_repr : ∀ (ξ₁' : ℝ) (ω : Ω),
      ((‖graphFourier (B_cont · ω) ξ₁' ξ₂‖ ^ (2 * q) : ℝ) : ℂ) = ∫ u in S, F ξ₁' u ω := by
    intro ξ₁' ω
    have hB_ae : AEMeasurable (fun t : ℝ ↦ B_cont t.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ((hB_cont_all ω).comp continuous_real_toNNReal).aemeasurable
    set z : ℂ := graphFourier (B_cont · ω) ξ₁' ξ₂
    have hz_eq : z = ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * (ξ₁' * t + ξ₂ * B_cont t.toNNReal ω) : ℝ) : ℂ) *
          Complex.I) :=
      graphFourier_eq_integral hB_ae ξ₁' ξ₂
    have hz_conj : starRingEnd ℂ z = ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * (-1 : ℝ) * (ξ₁' * t + ξ₂ * B_cont t.toNNReal ω) : ℝ) : ℂ) *
          Complex.I) := by
      rw [hz_eq, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change starRingEnd ℂ (Complex.exp _) = _
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    let g : Fin (2 * q) → ℝ → ℂ := fun j t ↦
      Complex.exp (-((2 * Real.pi * (ε₀ j : ℝ) * (ξ₁' * t + ξ₂ * B_cont t.toNNReal ω) : ℝ) : ℂ) *
        Complex.I)
    have hnorm_pow : ((‖z‖ ^ (2 * q) : ℝ) : ℂ) = z ^ q * (starRingEnd ℂ z) ^ q := by
      rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow]
    have hprod_eq : ∏ j : Fin (2 * q), (∫ t in Set.Icc (0 : ℝ) 1, g j t) =
        z ^ q * (starRingEnd ℂ z) ^ q := by
      rw [← Equiv.prod_comp e_split, Fintype.prod_sum_type]
      have h1 : ∏ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (e_split (Sum.inl i)) t) = z ^ q := by
        have ht : ∀ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (e_split (Sum.inl i)) t) = z :=
          fun i ↦ by
            rw [hz_eq]
            exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
              simp [g, ε₀, e_split, i.2])
        simp [ht]
      have h2 : ∏ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (e_split (Sum.inr i)) t) =
          (starRingEnd ℂ z) ^ q := by
        have ht : ∀ i : Fin q,
            (∫ t in Set.Icc (0 : ℝ) 1, g (e_split (Sum.inr i)) t) = starRingEnd ℂ z := fun i ↦ by
          rw [hz_conj]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            simp [g, ε₀, e_split])
        simp [ht]
      rw [h1, h2]
    have hpi : (volume.restrict S : Measure (Fin (2 * q) → ℝ)) =
        Measure.pi (fun _ : Fin (2 * q) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      dsimp only [S]; rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hfub : (∫ u in S, ∏ j : Fin (2 * q), g j (u j)) =
        ∏ j : Fin (2 * q), (∫ t in Set.Icc (0 : ℝ) 1, g j t) := by
      rw [hpi]; exact integral_fintype_prod_eq_prod (fun j t ↦ g j t)
    have hF_prod : ∀ u : Fin (2 * q) → ℝ, ∏ j : Fin (2 * q), g j (u j) = F ξ₁' u ω := fun u ↦ by
      dsimp only [g, F]
      rw [← Complex.exp_sum]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      congr 3; rw [← Complex.ofReal_sum]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnorm_pow, ← hprod_eq, ← hfub]
    exact integral_congr_ae (Filter.Eventually.of_forall hF_prod)
  have hF_int : ∀ ξ₁' : ℝ, Integrable (Function.uncurry (F ξ₁')) ((volume.restrict S).prod P) :=
    fun ξ₁' ↦ by
    have hsum_m : AEStronglyMeasurable
        (fun p : (Fin (2 * q) → ℝ) × Ω ↦
          ∑ j : Fin (2 * q), (ε₀ j : ℝ) * (ξ₁' * p.1 j + ξ₂ * B_cont (p.1 j).toNNReal p.2))
        ((volume.restrict S).prod P) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
        have hca : Continuous fun u : Fin (2 * q) → ℝ ↦ u j := continuous_apply j
        have hu_t : AEStronglyMeasurable (fun p : (Fin (2 * q) → ℝ) × Ω ↦ (p.1 j).toNNReal)
            ((volume.restrict S).prod P) :=
          (continuous_real_toNNReal.measurable.comp
            (hca.measurable.comp measurable_fst)).aestronglyMeasurable
        have hB_m : AEStronglyMeasurable
            (fun p : (Fin (2 * q) → ℝ) × Ω ↦ B_cont (p.1 j).toNNReal p.2)
            ((volume.restrict S).prod P) :=
          AEStronglyMeasurable.apply_of_forall_of_continuousAt hu_t
            (fun t ↦ (hBc_meas t).aestronglyMeasurable.comp_snd)
            (Filter.Eventually.of_forall fun p ↦ (hB_cont_all p.2).continuousAt)
        have hu_m : AEStronglyMeasurable (fun p : (Fin (2 * q) → ℝ) × Ω ↦ p.1 j)
            ((volume.restrict S).prod P) :=
          (hca.measurable.comp measurable_fst).aestronglyMeasurable
        exact ((hu_m.const_mul ξ₁').add (hB_m.const_mul ξ₂)).const_mul (ε₀ j : ℝ)
    have hF_m : AEStronglyMeasurable (Function.uncurry (F ξ₁')) ((volume.restrict S).prod P) :=
      (by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (-((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)).comp_aestronglyMeasurable hsum_m
    refine Integrable.of_bound hF_m 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖Complex.exp (-((2 * Real.pi * ∑ j : Fin (2 * q),
      (ε₀ j : ℝ) * (ξ₁' * p.1 j + ξ₂ * B_cont (p.1 j).toNNReal p.2) : ℝ) : ℂ) *
        Complex.I)‖ ≤ 1
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let w : (Fin (2 * q) → ℝ) → ℝ := fun u ↦
    let Z : Ω → ℝ := fun ω ↦ ∑ j : Fin (2 * q), (ε₀ j : ℝ) * B (u j).toNNReal ω
    Real.exp (-(2 * Real.pi * ξ₂) ^ 2 * Var[Z; P] / 2)
  have hinner : ∀ (ξ₁' : ℝ) (u : Fin (2 * q) → ℝ),
      ∫ ω, F ξ₁' u ω ∂P =
        Complex.exp (-((2 * Real.pi * ξ₁' * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I) *
          ((w u : ℝ) : ℂ) := fun ξ₁' u ↦ by
    let Z : Ω → ℝ := fun ω ↦ ∑ j : Fin (2 * q), (ε₀ j : ℝ) * B (u j).toNNReal ω
    let Z_c : Ω → ℝ := fun ω ↦ ∑ j : Fin (2 * q), (ε₀ j : ℝ) * B_cont (u j).toNNReal ω
    have hZ_ae : Z_c =ᵐ[P] Z := by
      filter_upwards [hB_eq_ae] with ω hω
      dsimp only [Z_c, Z]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hω (u j).toNNReal]
    have hF_fac : (fun ω ↦ F ξ₁' u ω) =ᵐ[P] fun ω ↦
        Complex.exp (-((2 * Real.pi * ξ₁' * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * Real.pi * ξ₂) * Z ω : ℝ) : ℂ) * Complex.I) := by
      filter_upwards [hZ_ae] with ω hZω
      have hsplit_u : ∑ j : Fin (2 * q),
            (ε₀ j : ℝ) * (ξ₁' * u j + ξ₂ * B_cont (u j).toNNReal ω) =
          ξ₁' * (∑ j, (ε₀ j : ℝ) * u j) + ξ₂ * Z_c ω := by
        dsimp only [Z_c]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [F]
      rw [hsplit_u, hZω, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
        ← Complex.ofReal_add]
      congr 2; push_cast; ring
    rw [integral_congr_ae hF_fac]
    simp_rw [integral_const_mul]
    congr 1
    let I_fin : Finset ℝ≥0 := Finset.univ.image (fun j : Fin (2 * q) ↦ (u j).toNNReal)
    let L : (I_fin → ℝ) →L[ℝ] ℝ := ∑ j : Fin (2 * q),
      (ε₀ j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I_fin ↦ ℝ)
        ⟨(u j).toNNReal, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hZ_eq : Z = L ∘ (fun ω ↦ I_fin.restrict (B · ω)) := by
      ext ω; simp [Z, L, sum_apply, Finset.restrict_def]
    have hZ_gauss : HasGaussianLaw Z P := by
      rw [hZ_eq]; exact (hB_gauss.hasGaussianLaw I_fin).map L
    let t : ℝ := -(2 * Real.pi * ξ₂)
    have hchar : (∫ ω, Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) ∂P) =
        charFun (P.map Z) t := by
      rw [charFun_apply_real, integral_map hZ_gauss.aemeasurable (by fun_prop)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by push_cast; rfl)
    have hB_int_eval : ∀ s : ℝ≥0, Integrable (B s) P := fun s ↦ by
      let L₁ : (({s} : Finset ℝ≥0) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({s} : Finset ℝ≥0) ↦ ℝ)
          ⟨s, Finset.mem_singleton_self s⟩
      have hG₁ : HasGaussianLaw (B s) P := by
        rw [show B s = L₁ ∘ (fun ω ↦ ({s} : Finset ℝ≥0).restrict (B · ω)) by ext; rfl]
        exact (hB_gauss.hasGaussianLaw {s}).map L₁
      exact hG₁.integrable
    have hmean : ∫ ω, inner ℝ t (Z ω) ∂P = 0 := by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (fun ω ↦ Z ω * t) = fun ω ↦ t * Z ω from funext fun _ ↦ mul_comm _ _,
        integral_const_mul]
      have hEz : ∫ ω, Z ω ∂P = 0 := by
        dsimp only [Z]
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hB_int_eval _).const_mul _]
        simp [integral_const_mul, hB_mean]
      rw [hEz, mul_zero]
    have hvar : Var[fun ω ↦ inner ℝ t (Z ω); P] = t ^ 2 * Var[Z; P] := by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (fun ω ↦ Z ω * t) = fun ω ↦ t * Z ω from funext fun _ ↦ mul_comm _ _,
        variance_const_mul]
    rw [hchar, hZ_gauss.charFun_map_eq t, hmean, hvar, Complex.ofReal_zero, zero_mul,
      zero_sub, Complex.ofReal_exp]
    dsimp only [w, t]
    congr 1; push_cast; ring
  have hLHS : ((∫ ω, ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P : ℝ) : ℂ) =
      ∫ u in S, ∫ ω, F ξ₁ u ω ∂P := by
    rw [← integral_complex_ofReal]; simp_rw [hF_repr ξ₁]
    exact (MeasureTheory.integral_integral_swap (hF_int ξ₁)).symm
  have hRHS : ((∫ ω, ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) ∂P : ℝ) : ℂ) =
      ∫ u in S, ((w u : ℝ) : ℂ) := by
    have hif_gf : ∀ ω : Ω, imageFourier (B_cont · ω) ξ₂ = graphFourier (B_cont · ω) 0 ξ₂ :=
      fun ω ↦ imageFourier_eq_graphFourier_zero
        ((hB_cont_all ω).comp continuous_real_toNNReal).aemeasurable ξ₂
    rw [← integral_complex_ofReal]; simp_rw [hif_gf, hF_repr 0]
    rw [(MeasureTheory.integral_integral_swap (hF_int 0)).symm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hinner 0 u]
    simp
  have hnorm_inner : ∀ u : Fin (2 * q) → ℝ, ‖∫ ω, F ξ₁ u ω ∂P‖ = w u := fun u ↦ by
    rw [hinner ξ₁ u, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h_w_int : Integrable w (volume.restrict S) := by
    have h_int_left := (hF_int ξ₁).integral_prod_left
    exact (h_int_left.norm).congr (Filter.Eventually.of_forall hnorm_inner)
  have hRHS_real : ∫ ω, ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) ∂P = ∫ u in S, w u := by
    have hre := congrArg Complex.re hRHS
    simpa [integral_complex_ofReal] using hre
  calc ∫ ω, ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P
      = ‖((∫ ω, ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    _ = ‖∫ u in S, ∫ ω, F ξ₁ u ω ∂P‖ := by rw [hLHS]
    _ ≤ ∫ u in S, ‖∫ ω, F ξ₁ u ω ∂P‖ := norm_integral_le_integral_norm _
    _ = ∫ u in S, w u := integral_congr_ae (Filter.Eventually.of_forall hnorm_inner)
    _ = ∫ ω, ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) ∂P := hRHS_real.symm

/-- **Kahane Fourier dimension reduction**: if a stochastic process `B : ℝ≥0 → Ω → ℝ` has
`P`-a.e. measurable marginals, `P`-a.e. continuous paths, and polynomial `2q`-th moment decay for
`graphFourier (B · ω)` along horizontal (`|ξ₁|^(-q γ₁)`) and vertical-cone (`|ξ₂|^(-q γ₂)` for
`|ξ₁| ≤ |ξ₂|`) directions for all `q ≥ 1`, then almost surely
`min γ₁ γ₂ ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω))`. -/
theorem ae_euclideanFourierDim_graph_ge_of_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₂ ≠ 0 → |ξ₁| ≤ |ξ₂| →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂)) :
    ∀ᵐ ω ∂P, min γ₁ γ₂ ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) := by
  by_cases hγ : 0 < γ₁ ∧ 0 < γ₂
  · have hge2 := ae_euclideanFourierDim_graph_ge_min_two_of_moment_bounds
      hγ.1 hγ.2 hB_meas hB_cont h_hor h_vert
    have hmin_le : min γ₁ γ₂ ≤ 1 := by
      by_contra! hgt
      have hne : ∀ᵐ ω ∂P, False := by
        filter_upwards [hge2, hB_cont] with ω hω hc
        have hle1 : MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) ≤ 1 := by
          rw [pathGraphSet_def]
          exact MeasureTheory.euclideanFourierDim_graph_le_one zero_le_one
            ((hc.comp continuous_real_toNNReal).continuousOn)
        exact absurd (lt_of_lt_of_le (lt_min (by norm_num) hgt) (hω.trans hle1)) (lt_irrefl 1)
      exact absurd (ae_iff.mp hne) (by simp)
    filter_upwards [hge2] with ω hω
    exact (le_min (hmin_le.trans (by norm_num)) le_rfl).trans hω
  · have hmin_nonpos : min γ₁ γ₂ ≤ 0 := by
      rcases not_and_or.mp hγ with h1 | h2
      · exact (min_le_left γ₁ γ₂).trans (not_lt.mp h1)
      · exact (min_le_right γ₁ γ₂).trans (not_lt.mp h2)
    exact Filter.Eventually.of_forall fun ω ↦
      hmin_nonpos.trans (MeasureTheory.euclideanFourierDim_nonneg _)

/-- Combining `ae_euclideanFourierDim_graph_ge_of_moment_bounds` (with `1 ≤ γ₁` and `1 ≤ γ₂`) and
the Fraser–Orponen–Sahlsten upper bound `MeasureTheory.euclideanFourierDim_graph_le_one` yields
`MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1` almost surely. -/
theorem ae_euclideanFourierDim_graph_eq_one_of_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₂ : 1 ≤ γ₂)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₂ ≠ 0 → |ξ₁| ≤ |ξ₂| →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂)) :
    ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1 := by
  have hge := ae_euclideanFourierDim_graph_ge_of_moment_bounds hB_meas hB_cont h_hor h_vert
  filter_upwards [hge, hB_cont] with ω hω_ge hω_cont
  have h1_le : (1 : ℝ) ≤ min γ₁ γ₂ := le_min hγ₁ hγ₂
  have hle : MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) ≤ 1 := by
    rw [pathGraphSet_def]
    exact MeasureTheory.euclideanFourierDim_graph_le_one zero_le_one
      ((hω_cont.comp continuous_real_toNNReal).continuousOn)
  exact le_antisymm hle (h1_le.trans hω_ge)

/-- **Proposition (`pr:Fdim`, centered Gaussian setting of Section 2.1)**: if `B` is a centered
Gaussian process with `P`-a.e. continuous paths satisfying the vertical `2q`-th moment bound on
`imageFourier (B · ω) ξ₂` (`\hat{\nu}(\xi_2)`) and the horizontal `2q`-th moment bound on
`graphFourier (B · ω) ξ₁ ξ₂`, then almost surely
`min γ₁ γ₂ ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω))`. -/
theorem ae_euclideanFourierDim_graph_ge_of_gaussian_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hB_gauss : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ ξ₂ : ℝ, ξ₂ ≠ 0 →
      ∫ ω, ‖imageFourier (B · ω) ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁)) :
    ∀ᵐ ω ∂P, min γ₁ γ₂ ≤ MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) := by
  refine ae_euclideanFourierDim_graph_ge_of_moment_bounds hB_meas hB_cont h_hor ?_
  intro q hq
  obtain ⟨C, hC_pos, hbd⟩ := h_vert q hq
  exact ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₂ _ ↦
    (integral_graphFourier_pow_le_imageFourier_pow hB_gauss hB_mean hB_meas hB_cont q ξ₁ ξ₂).trans
      (hbd ξ₂ hξ₂)⟩

/-- Combining `ae_euclideanFourierDim_graph_ge_of_gaussian_moment_bounds` (`1 ≤ γ₁, γ₂`) with
`MeasureTheory.euclideanFourierDim_graph_le_one` yields `euclideanFourierDim = 1` a.s. -/
theorem ae_euclideanFourierDim_graph_eq_one_of_gaussian_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₂ : 1 ≤ γ₂)
    (hB_gauss : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ ξ₂ : ℝ, ξ₂ ≠ 0 →
      ∫ ω, ‖imageFourier (B · ω) ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * γ₂))
    (h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * γ₁)) :
    ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1 := by
  have hge := ae_euclideanFourierDim_graph_ge_of_gaussian_moment_bounds
    hB_gauss hB_mean hB_meas hB_cont h_vert h_hor
  filter_upwards [hge, hB_cont] with ω hω_ge hω_cont
  have h1_le : (1 : ℝ) ≤ min γ₁ γ₂ := le_min hγ₁ hγ₂
  have hle : MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) ≤ 1 := by
    rw [pathGraphSet_def]
    exact MeasureTheory.euclideanFourierDim_graph_le_one zero_le_one
      ((hω_cont.comp continuous_real_toNNReal).continuousOn)
  exact le_antisymm hle (h1_le.trans hω_ge)

private lemma imageFourier_linear_eq_zero (c : ℝ) (hc : c = 1 ∨ c = -1) :
    imageFourier (fun t : ℝ≥0 ↦ c * (t : ℝ)) 1 = 0 := by
  have hcont : Continuous (fun t : ℝ ↦ c * (t.toNNReal : ℝ)) := by fun_prop
  rw [imageFourier_eq_graphFourier_zero hcont.aemeasurable,
    graphFourier_eq_integral hcont.aemeasurable]
  have hcongr : (∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp
        (-((2 * Real.pi * (0 * t + 1 * (c * (t.toNNReal : ℝ))) : ℝ) : ℂ) * Complex.I)) =
      ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp ((-((2 * Real.pi * c : ℝ) : ℂ) * Complex.I) * t) := by
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [Real.coe_toNNReal t ht.1]
    congr 1; push_cast; ring
  rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one]
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hne : -((2 * Real.pi * c : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hc_ne)))
      Complex.I_ne_zero
  rw [integral_exp_mul_complex hne]
  rcases hc with rfl | rfl
  · simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
  · simp [Complex.exp_two_pi_mul_I]

private lemma graphFourier_id_neg_one_one :
    graphFourier (fun t : ℝ≥0 ↦ (t : ℝ)) (-1) 1 = 1 := by
  have hcont : Continuous (fun t : ℝ ↦ (t.toNNReal : ℝ)) := by fun_prop
  rw [graphFourier_eq_integral hcont.aemeasurable]
  have hcongr : (∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (-((2 * Real.pi * ((-1) * t + 1 * (t.toNNReal : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [Real.coe_toNNReal t ht.1]
    simp
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul]

/-- **Necessity of Gaussianity for vertical-cone domination**: there exists a centered, continuous,
measurable non-Gaussian process `B : ℝ≥0 → Bool → ℝ` (`B t b = ±t`) for which
`E[‖imageFourier (B · b) 1‖^2] = 0 < 1/2 ≤ E[‖graphFourier (B · b) (-1) 1‖^2]`, showing that
the domination lemma `integral_graphFourier_pow_le_imageFourier_pow` used in `pr:Fdim` fails
without `IsGaussianProcess B P`. -/
theorem not_graphFourier_moment_le_imageFourier_of_non_gaussian :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Bool → ℝ),
      (∀ t : ℝ≥0, ∫ b, B t b ∂P = 0) ∧
      (∀ b : Bool, Continuous (B · b)) ∧
      (∀ t : ℝ≥0, AEMeasurable (B t) P) ∧
      ∫ b, ‖imageFourier (B · b) 1‖ ^ 2 ∂P < ∫ b, ‖graphFourier (B · b) (-1) 1‖ ^ 2 ∂P := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    dsimp only [P]
    simp [ENNReal.inv_two_add_inv_two]⟩
  let B : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then (t : ℝ) else -(t : ℝ)
  have hmean : ∀ t : ℝ≥0, ∫ b, B t b ∂P = 0 := fun t ↦ by
    have : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
      ⟨by simp⟩
    dsimp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure]
    simp [B]
  have hcont : ∀ b : Bool, Continuous (B · b) := fun b ↦ by
    cases b <;> dsimp only [B]
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact NNReal.continuous_coe.neg
    · simp only [↓reduceIte]; exact NNReal.continuous_coe
  have hmeas : ∀ t : ℝ≥0, AEMeasurable (B t) P := fun _ ↦ (measurable_of_finite _).aemeasurable
  have him_zero : ∀ b : Bool, imageFourier (B · b) 1 = 0 := fun b ↦ by
    cases b
    · simpa [B, neg_one_mul] using imageFourier_linear_eq_zero (-1) (Or.inr rfl)
    · simpa [B, one_mul] using imageFourier_linear_eq_zero 1 (Or.inl rfl)
  have hLHS : ∫ b, ‖imageFourier (B · b) 1‖ ^ 2 ∂P = 0 := by
    simp [him_zero]
  have hRHS : (1 / 2 : ℝ) ≤ ∫ b, ‖graphFourier (B · b) (-1) 1‖ ^ 2 ∂P := by
    have : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
      ⟨by simp⟩
    dsimp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure]
    have htrue : ‖graphFourier (B · true) (-1) 1‖ ^ 2 = 1 := by
      have hBeq : (fun t : ℝ≥0 ↦ B t true) = (fun t : ℝ≥0 ↦ (t : ℝ)) := funext fun _ ↦ rfl
      rw [hBeq, graphFourier_id_neg_one_one, norm_one, one_pow]
    have hfalse_nn : 0 ≤ ‖graphFourier (B · false) (-1) 1‖ ^ 2 := by positivity
    simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    rw [htrue]
    nlinarith
  exact ⟨P, hP, B, hmean, hcont, hmeas, by linarith⟩

/-- **Necessity of centeredness for vertical-cone domination**: the deterministic (zero-variance
Gaussian) continuous process `B t _ = t` under `Measure.dirac ()` satisfies `IsGaussianProcess B P`
yet has `E[‖imageFourier (B · u) 1‖^2] = 0 < 1 = E[‖graphFourier (B · u) (-1) 1‖^2]`. -/
theorem not_graphFourier_moment_le_imageFourier_of_non_centered_gaussian :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Unit → ℝ),
      IsGaussianProcess B P ∧
      (∀ u : Unit, Continuous (B · u)) ∧
      (∀ t : ℝ≥0, AEMeasurable (B t) P) ∧
      ∫ u, ‖imageFourier (B · u) 1‖ ^ 2 ∂P < ∫ u, ‖graphFourier (B · u) (-1) 1‖ ^ 2 ∂P := by
  let P : Measure Unit := Measure.dirac ()
  let B : ℝ≥0 → Unit → ℝ := fun t _ ↦ (t : ℝ)
  have hG : IsGaussianProcess B P :=
    { hasGaussianLaw := fun I ↦
        ⟨(measurable_const : Measurable (fun _ : Unit ↦ fun i : I ↦ (i.1 : ℝ))).aemeasurable,
          by
            change IsGaussian (P.map (fun _ : Unit ↦ fun i : I ↦ (i.1 : ℝ)))
            rw [Measure.map_const, measure_univ, one_smul]
            infer_instance⟩ }
  have him : imageFourier (fun t : ℝ≥0 ↦ (t : ℝ)) 1 = 0 := by
    simpa [one_mul] using imageFourier_linear_eq_zero 1 (Or.inl rfl)
  refine ⟨P, inferInstance, B, hG, fun _ ↦ NNReal.continuous_coe, fun _ ↦ aemeasurable_const, ?_⟩
  simp [P, B, him, graphFourier_id_neg_one_one]

end Papers.arxiv_2510_09818
