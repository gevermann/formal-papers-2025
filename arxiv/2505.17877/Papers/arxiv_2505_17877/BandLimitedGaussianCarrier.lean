module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_17877.BandLimitedFilters
public import Papers.arxiv_2505_17877.UnifiedBound
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stationary Ergodic Bivariate Gaussian Carrier and Half-Band Fejér Spectral Helpers

This module provides internal carrier and spectral helpers on the stationary ergodic i.i.d.
bivariate Gaussian process $\mu = \bigotimes_{k \in \mathbb{Z}} (\mathcal{N}(0, v_1) \otimes
\mathcal{N}(0, v_2))$ and scaled / delayed Fejér half-band low-pass filters for
`Papers.arxiv_2505_17877.BandLimitedWitness` and
`Papers.arxiv_2505_17877.BandLimitedCounterexamples` under standard Lean axioms.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

section GaussianPairCarrier

/-- Unit-impulse filter $p(k) = \delta_{k, 0}$ for band-limited witness and counterexample
constructions. -/
@[expose] noncomputable def blUnitImpulseFilter (k : ℤ) : ℝ :=
  if k = 0 then 1 else 0

lemma blUnitImpulseFilter_def (k : ℤ) :
    blUnitImpulseFilter k = if k = 0 then 1 else 0 := by
  rw [blUnitImpulseFilter]

@[simp]
lemma blUnitImpulseFilter_apply (k : ℤ) :
    blUnitImpulseFilter k = if k = 0 then 1 else 0 := by
  rw [blUnitImpulseFilter]

lemma summable_abs_blUnitImpulseFilter : Summable (fun k : ℤ ↦ |blUnitImpulseFilter k|) :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    simp [blUnitImpulseFilter, show k ≠ 0 from fun h ↦ hk (Finset.mem_singleton.mpr h)]

lemma freqSupport_blUnitImpulseFilter :
    freqSupport blUnitImpulseFilter = Set.Icc (-Real.pi) Real.pi := by
  have hresp : ∀ ω : ℝ, freqResponse blUnitImpulseFilter ω = 1 := fun ω ↦ by
    rw [freqResponse_apply, dtft_apply, tsum_eq_single 0]
    · simp [blUnitImpulseFilter]
    · intro k hk; simp [blUnitImpulseFilter, hk]
  ext ω
  rw [mem_freqSupport_iff, hresp]
  simp

lemma isWhiteNoise_coordComp_blPairProd (v₁ v₂ v : ℝ≥0) (g : ℝ × ℝ → ℝ) (hg : Measurable g)
    (hmap : ∀ t : ℤ,
      (Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
        (fun ω ↦ g (ω t)) = gaussianReal 0 v) :
    ProbabilityTheory.IsWhiteNoise (fun t (ω : ℤ → ℝ × ℝ) ↦ g (ω t)) (v : ℝ)
      (Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) := by
  let μ := Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
  have hm : ∀ t : ℤ, Measurable (fun ω : ℤ → ℝ × ℝ ↦ g (ω t)) :=
    fun t ↦ hg.comp (measurable_pi_apply t)
  have hL2 : ∀ t : ℤ, MemLp (fun ω ↦ g (ω t)) 2 μ :=
    fun t ↦ memLp_of_map_eq_gaussianReal (d := fun t (ω : ℤ → ℝ × ℝ) ↦ g (ω t)) (hm t) (hmap t)
  have hmean : ∀ t : ℤ, ∫ ω, g (ω t) ∂μ = 0 := fun t ↦ by
    have h1 : ∫ x : ℝ, x ∂(μ.map (fun ω ↦ g (ω t))) = ∫ ω, g (ω t) ∂μ :=
      integral_map (hm t).aemeasurable aestronglyMeasurable_id
    rw [← h1, hmap t, integral_id_gaussianReal]
  have hvar : ∀ t : ℤ, Var[fun ω ↦ g (ω t); μ] = (v : ℝ) := fun t ↦ by
    rw [← variance_id_map (hm t).aemeasurable, hmap t, variance_id_gaussianReal]
  have hind : iIndepFun (fun t (ω : ℤ → ℝ × ℝ) ↦ g (ω t)) μ :=
    iIndepFun_infinitePi
      (P := fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
      (X := fun _ : ℤ ↦ g) (fun _ ↦ hg)
  exact ⟨hL2, hmean, hvar, fun t s hts ↦ (hind.indepFun hts).covariance_eq_zero (hL2 t) (hL2 s)⟩

/-- Stationary ergodic i.i.d. bivariate Gaussian product measure
$\bigotimes_{k \in \mathbb{Z}} (\mathcal{N}(0, v_1) \otimes \mathcal{N}(0, v_2))$. -/
noncomputable abbrev blPairProd (v₁ v₂ : ℝ≥0) : Measure (ℤ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)

/-- First coordinate process $y(n, \omega) = (\omega_n)_1$. -/
abbrev blCoordFst : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
lemma blCoordFst_def : blCoordFst = fun n ω ↦ (ω n).1 := rfl
@[simp] lemma blCoordFst_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) : blCoordFst n ω = (ω n).1 := rfl

/-- Second coordinate process $z(n, \omega) = (\omega_n)_2$. -/
abbrev blCoordSnd : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).2
lemma blCoordSnd_def : blCoordSnd = fun n ω ↦ (ω n).2 := rfl
@[simp] lemma blCoordSnd_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) : blCoordSnd n ω = (ω n).2 := rfl

/-- Sum disturbance process $d(n, \omega) = (\omega_n)_1 + (\omega_n)_2$. -/
abbrev blCoordSum : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
lemma blCoordSum_def : blCoordSum = fun n ω ↦ (ω n).1 + (ω n).2 := rfl
@[simp] lemma blCoordSum_apply (n : ℤ) (ω : ℤ → ℝ × ℝ) :
    blCoordSum n ω = (ω n).1 + (ω n).2 := rfl

@[fun_prop]
lemma measurable_blCoordFst (n : ℤ) : Measurable (blCoordFst n) :=
  measurable_fst.comp (measurable_pi_apply n)

@[fun_prop]
lemma measurable_blCoordSnd (n : ℤ) : Measurable (blCoordSnd n) :=
  measurable_snd.comp (measurable_pi_apply n)

@[fun_prop]
lemma measurable_blCoordSum (n : ℤ) : Measurable (blCoordSum n) :=
  (measurable_blCoordFst n).add (measurable_blCoordSnd n)

lemma map_blCoordFst (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (blPairProd v₁ v₂).map (blCoordFst n) = gaussianReal 0 v₁ := by
  rw [show blCoordFst n = Prod.fst ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω n) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply n),
    Measure.infinitePi_map_eval _ n, Measure.map_fst_prod, measure_univ, one_smul]

lemma map_blCoordSnd (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (blPairProd v₁ v₂).map (blCoordSnd n) = gaussianReal 0 v₂ := by
  rw [show blCoordSnd n = Prod.snd ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω n) from rfl,
    ← Measure.map_map measurable_snd (measurable_pi_apply n),
    Measure.infinitePi_map_eval _ n, Measure.map_snd_prod, measure_univ, one_smul]

lemma map_blCoordSum (v₁ v₂ : ℝ≥0) (n : ℤ) :
    (blPairProd v₁ v₂).map (blCoordSum n) = gaussianReal 0 (v₁ + v₂) := by
  rw [show blCoordSum n = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω n) from rfl,
    ← Measure.map_map measurable_add (measurable_pi_apply n), Measure.infinitePi_map_eval _ n]
  simpa only [Measure.conv, zero_add] using
    (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₁) (v₂ := v₂))

lemma indepFun_blCoord_ne {v₁ v₂ : ℝ≥0} {n m : ℤ} (hnm : n ≠ m)
    {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (fun ω : ℤ → ℝ × ℝ ↦ f (ω n)) ⟂ᵢ[blPairProd v₁ v₂] (fun ω ↦ g (ω m)) :=
  ((iIndepFun_infinitePi (P := fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
    (X := fun _ ↦ id) fun _ ↦ measurable_id).indepFun hnm).comp hf hg

lemma indepFun_blCoordFst_blCoordSnd (v₁ v₂ : ℝ≥0) (n m : ℤ) :
    blCoordFst n ⟂ᵢ[blPairProd v₁ v₂] blCoordSnd m := by
  by_cases hnm : n = m
  · subst hnm
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_blCoordFst n).aemeasurable
      (measurable_blCoordSnd n).aemeasurable, map_blCoordFst, map_blCoordSnd]
    exact Measure.infinitePi_map_eval _ n
  · exact indepFun_blCoord_ne hnm measurable_fst measurable_snd

lemma isWhiteNoise_blCoordFst (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise blCoordFst (v₁ : ℝ) (blPairProd v₁ v₂) :=
  isWhiteNoise_coordComp_blPairProd v₁ v₂ v₁ Prod.fst measurable_fst (map_blCoordFst v₁ v₂)

lemma isWhiteNoise_blCoordSnd (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise blCoordSnd (v₂ : ℝ) (blPairProd v₁ v₂) :=
  isWhiteNoise_coordComp_blPairProd v₁ v₂ v₂ Prod.snd measurable_snd (map_blCoordSnd v₁ v₂)

lemma isWhiteNoise_blCoordSum (v₁ v₂ : ℝ≥0) :
    ProbabilityTheory.IsWhiteNoise blCoordSum ((v₁ : ℝ) + v₂) (blPairProd v₁ v₂) := by
  rw [← NNReal.coe_add]
  exact isWhiteNoise_coordComp_blPairProd v₁ v₂ (v₁ + v₂) (fun q ↦ q.1 + q.2) measurable_add
    (map_blCoordSum v₁ v₂)

lemma integral_blCoordSum_mul_blCoordFst (v₁ v₂ : ℝ≥0) (a b : ℤ) :
    ∫ ω, blCoordSum a ω * blCoordFst b ω ∂(blPairProd v₁ v₂) =
      ∫ ω, blCoordFst a ω * blCoordFst b ω ∂(blPairProd v₁ v₂) := by
  have h1 := isWhiteNoise_blCoordFst v₁ v₂
  have h2 := isWhiteNoise_blCoordSnd v₁ v₂
  have hcov := covariance_eq_sub (h1.memLp b) (h2.memLp a)
  rw [(indepFun_blCoordFst_blCoordSnd v₁ v₂ b a).covariance_eq_zero (h1.memLp b) (h2.memLp a),
    h1.integral_eq_zero b, zero_mul, sub_zero] at hcov
  have h0 : ∫ ω, blCoordFst b ω * blCoordSnd a ω ∂(blPairProd v₁ v₂) = 0 := by
    simpa only [Pi.mul_apply] using hcov.symm
  simp_rw [show ∀ ω, blCoordSum a ω * blCoordFst b ω =
    blCoordFst a ω * blCoordFst b ω + blCoordFst b ω * blCoordSnd a ω from fun ω ↦ by
      dsimp only [blCoordSum, blCoordFst, blCoordSnd]; ring]
  rw [integral_add (f := fun ω ↦ blCoordFst a ω * blCoordFst b ω)
      (g := fun ω ↦ blCoordFst b ω * blCoordSnd a ω)
      (show Integrable (fun ω ↦ blCoordFst a ω * blCoordFst b ω) (blPairProd v₁ v₂) from
        (h1.memLp a).integrable_mul (h1.memLp b))
      (show Integrable (fun ω ↦ blCoordFst b ω * blCoordSnd a ω) (blPairProd v₁ v₂) from
        (h1.memLp b).integrable_mul (h2.memLp a)),
    h0, add_zero]

lemma isJointlyZeroMeanWSS_blCoordSum_blCoordFst (v₁ v₂ : ℝ≥0) :
    IsJointlyZeroMeanWSS blCoordSum blCoordFst (blPairProd v₁ v₂) := by
  have h1 := isWhiteNoise_blCoordFst v₁ v₂
  refine ⟨IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_blCoordSum v₁ v₂),
    IsWhiteNoise.isZeroMeanWSS h1, fun n m ↦ ?_⟩
  rw [integral_blCoordSum_mul_blCoordFst, integral_blCoordSum_mul_blCoordFst]
  exact (IsWhiteNoise.isZeroMeanWSS h1).isJointlyZeroMeanWSS_self.2.2 n m

lemma crossCorr_blCoordSum_blCoordFst (v₁ v₂ : ℝ≥0) (τ : ℤ) :
    crossCorr blCoordSum blCoordFst (blPairProd v₁ v₂) τ = if τ = 0 then (v₁ : ℝ) else 0 := by
  have h1 := isWhiteNoise_blCoordFst v₁ v₂
  rw [crossCorr_apply, integral_blCoordSum_mul_blCoordFst, ← autoCorr_apply,
    (IsWhiteNoise.isZeroMeanWSS h1).autoCorr_eq_autocovariance τ]
  by_cases hτ : τ = 0
  · subst hτ; simpa using h1.autocovariance_zero
  · simpa [hτ] using h1.autocovariance_of_ne_zero hτ

lemma summable_abs_crossCorr_blCoordSum_blCoordFst (v₁ v₂ : ℝ≥0) :
    Summable (fun τ : ℤ ↦ |crossCorr blCoordSum blCoordFst (blPairProd v₁ v₂) τ|) :=
  summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ by
    rw [crossCorr_blCoordSum_blCoordFst v₁ v₂ τ,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hτ), abs_zero]

lemma trajectoryMutualInfo_blCoordFst_blCoordSum_facts (v₁ : ℝ≥0) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) :
    trajectoryMutualInfo blCoordFst blCoordSum (blPairProd v₁ v₂) 0 =
        cancellationMutualInfo blCoordFst blCoordSum (blPairProd v₁ v₂) 0 ∧
      trajectoryMutualInfo blCoordFst blCoordSum (blPairProd v₁ v₂) 0 ≠ ⊤ ∧
      trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₁ v₂) 0 =
        2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) := by
  let μ := blPairProd v₁ v₂
  have hres_eq : residualError blCoordSum blCoordFst id = blCoordSnd := by ext n ω; simp
  have hid := disturbanceEntropy_sub_cancellationMutualInfo_eq (measurable_blCoordSum 0)
    (measurable_blCoordFst 0) measurable_id
    (memLp_of_map_eq_gaussianReal (measurable_blCoordSum 0) (map_blCoordSum v₁ v₂ 0))
    (hres_eq ▸ memLp_of_map_eq_gaussianReal (measurable_blCoordSnd 0) (map_blCoordSnd v₁ v₂ 0))
  rw [hres_eq, (cancellationMutualInfo_eq_zero_iff_indepFun (measurable_blCoordFst 0).aemeasurable
      (measurable_blCoordSnd 0).aemeasurable).mpr (indepFun_blCoordFst_blCoordSnd v₁ v₂ 0 0),
    EReal.coe_ennreal_zero, sub_zero,
    disturbanceEntropy_of_map_eq_gaussianReal (map_blCoordSum v₁ v₂ 0)
      (add_ne_zero.mpr (Or.inr hv₂)),
    disturbanceEntropy_of_map_eq_gaussianReal (map_blCoordSnd v₁ v₂ 0) hv₂] at hid
  have hI_top : cancellationMutualInfo blCoordFst blCoordSum μ 0 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hid; exact EReal.coe_ne_bot _ hid.symm
  rw [← EReal.coe_ennreal_toReal hI_top, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hid
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hlog : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((v₁ + v₂ : ℝ≥0) : ℝ)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v₂ : ℝ)) =
        2⁻¹ * Real.log (1 + (v₁ : ℝ) / v₂) := by
    rw [NNReal.coe_add, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp; ring
  have htraj := trajectoryMutualInfo_eq_cancellationMutualInfo_of_indep_offZero
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) (g := fun q : ℝ × ℝ ↦ q.1 + q.2) measurable_add
  exact ⟨htraj, htraj ▸ hI_top, by rw [trajectoryMutualInfoReal_apply, htraj]; linarith⟩

lemma quarterInvPi_blInfo_facts (v₀ : ℝ≥0) (hv₀ : (v₀ : ℝ) = (4 * Real.pi)⁻¹) :
    0 < v₀ ∧ v₀ + v₀ ≠ 0 ∧ disturbanceEntropyReal blCoordSum (blPairProd v₀ v₀) 0 = 1 / 2 ∧
      trajectoryMutualInfo blCoordFst blCoordSum (blPairProd v₀ v₀) 0 =
        cancellationMutualInfo blCoordFst blCoordSum (blPairProd v₀ v₀) 0 ∧
      trajectoryMutualInfo blCoordFst blCoordSum (blPairProd v₀ v₀) 0 ≠ ⊤ ∧
      trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₀ v₀) 0 = 2⁻¹ * Real.log 2 ∧
      0 < trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₀ v₀) 0 ∧
      trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₀ v₀) 0 <
        disturbanceEntropyReal blCoordSum (blPairProd v₀ v₀) 0 := by
  have hv₀_pos : 0 < v₀ :=
    NNReal.coe_pos.mp (hv₀ ▸ inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  have hv : v₀ + v₀ ≠ 0 := add_ne_zero.mpr (Or.inr hv₀_pos.ne')
  have hv_coe : ((v₀ + v₀ : ℝ≥0) : ℝ) = (2 * Real.pi)⁻¹ := by rw [NNReal.coe_add, hv₀]; ring
  have hH_eq : disturbanceEntropyReal blCoordSum (blPairProd v₀ v₀) 0 = 1 / 2 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal (map_blCoordSum v₀ v₀ 0) hv, hv_coe,
      show 2 * Real.pi * Real.exp 1 * (2 * Real.pi)⁻¹ = Real.exp 1 by field_simp, Real.log_exp]
    norm_num
  obtain ⟨htraj, htop, hreal⟩ := trajectoryMutualInfo_blCoordFst_blCoordSum_facts v₀ hv₀_pos.ne'
  have hI_eq : trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₀ v₀) 0 =
      2⁻¹ * Real.log 2 := by
    rw [hreal, div_self (NNReal.coe_ne_zero.mpr hv₀_pos.ne')]; norm_num
  have hI_pos : 0 < trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₀ v₀) 0 := by
    rw [hI_eq]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_eq (by norm_num)
  exact ⟨hv₀_pos, hv, hH_eq, htraj, htop, hI_eq, hI_pos, by linarith⟩

lemma primaryDisturbance_blUnitImpulseFilter {Ω : Type*} (x : ℤ → Ω → ℝ) :
    primaryDisturbance blUnitImpulseFilter x = x := by
  ext n ω; rw [primaryDisturbance_apply, ltiFilter_apply, tsum_eq_single 0]
  · simp [blUnitImpulseFilter]
  · intro b' hb'; simp [blUnitImpulseFilter, hb']

lemma uncancelablePower_blUnitImpulseFilter_pos {v₁ v₂ : ℝ≥0} (hv : v₁ + v₂ ≠ 0)
    {s : ℤ → ℝ} (hs_supp : freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < uncancelablePower blUnitImpulseFilter s blCoordSum (blPairProd v₁ v₂) := by
  have hv_pos : (0 : ℝ) < (v₁ : ℝ) + v₂ := by
    rw [← NNReal.coe_add]; exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [uncancelablePower_apply]
  refine mul_pos (by positivity) ?_
  simp_rw [IsWhiteNoise.realPSD_eq (isWhiteNoise_blCoordSum v₁ v₂)]
  have hsub := setIntegral_mono_set
    (((continuous_const (X := ℝ) (y := (v₁ : ℝ) + v₂)).integrableOn_Icc (μ := volume)).mono_set
      (uncancelableFreqSet_subset_Icc blUnitImpulseFilter s))
    (ae_of_all _ fun _ ↦ hv_pos.le) (Eventually.of_forall (show Set.Icc (Real.pi / 2) Real.pi ⊆
      uncancelableFreqSet blUnitImpulseFilter s from fun ω hω ↦ by
        rw [mem_uncancelableFreqSet_iff, freqSupport_blUnitImpulseFilter, hs_supp, Set.mem_Icc,
          Set.mem_Ioo, not_and_or]
        exact ⟨⟨by linarith [Real.pi_pos, hω.1], hω.2⟩, Or.inr (not_lt.mpr hω.1)⟩))
  have hval : (∫ _ in Set.Icc (Real.pi / 2) Real.pi, ((v₁ : ℝ) + v₂)) =
      (Real.pi / 2) * ((v₁ : ℝ) + v₂) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]; ring
  linarith [hsub, hval, mul_pos (by positivity : 0 < Real.pi / 2) hv_pos]

end GaussianPairCarrier

section ScaledFejerHelpers

/-- Scaled Fejér half-band secondary filter $s(k) = \frac{3}{2} \mathrm{fejerHalfBandFilter}(k)$. -/
@[expose] noncomputable def scaledFejerFilter (k : ℤ) : ℝ := (3 / 2 : ℝ) * fejerHalfBandFilter k

/-- Delayed scaled Fejér half-band filter
$s(k) = \frac{3}{2} \mathrm{fejerHalfBandFilter}(k - 1)$. -/
@[expose] noncomputable def delayedScaledFejerFilter (k : ℤ) : ℝ :=
  (3 / 2 : ℝ) * fejerHalfBandFilter (k - 1)

lemma summable_abs_scaledFejerFilter : Summable (fun k : ℤ ↦ |scaledFejerFilter k|) := by
  simp_rw [scaledFejerFilter, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact summable_abs_fejerHalfBandFilter.mul_left (3 / 2)

lemma summable_abs_delayedScaledFejerFilter :
    Summable (fun k : ℤ ↦ |delayedScaledFejerFilter k|) := by
  simp_rw [delayedScaledFejerFilter, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact ((Equiv.subRight 1).summable_iff.mpr summable_abs_fejerHalfBandFilter).mul_left (3 / 2)

lemma freqResponse_scaledFejerFilter (ω : ℝ) :
    freqResponse scaledFejerFilter ω = (3 / 2 : ℂ) * freqResponse fejerHalfBandFilter ω := by
  rw [freqResponse_apply, dtft_apply, freqResponse_apply, dtft_apply, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by dsimp only [scaledFejerFilter]; push_cast; ring

lemma freqSupport_scaledFejerFilter :
    freqSupport scaledFejerFilter = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  ext ω; rw [mem_freqSupport_iff, freqResponse_scaledFejerFilter,
    mul_ne_zero_iff, and_iff_right (by norm_num : (3 / 2 : ℂ) ≠ 0), ← mem_freqSupport_iff,
    freqSupport_fejerHalfBandFilter]

lemma freqResponse_delayedScaledFejerFilter (ω : ℝ) :
    freqResponse delayedScaledFejerFilter ω =
      (3 / 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ)) * freqResponse fejerHalfBandFilter ω := by
  rw [freqResponse_apply, dtft_apply, ← (Equiv.addRight 1).tsum_eq, freqResponse_apply, dtft_apply,
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  change (((3 / 2 : ℝ) * fejerHalfBandFilter (m + 1 - 1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * ((m + 1 : ℤ) : ℂ)) =
    (3 / 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ)) *
      ((fejerHalfBandFilter m : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (m : ℂ)))
  rw [add_sub_cancel_right, show Complex.exp (-Complex.I * (ω : ℂ) * ((m + 1 : ℤ) : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (m : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  push_cast; ring

lemma freqSupport_delayedScaledFejerFilter :
    freqSupport delayedScaledFejerFilter = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  ext ω; rw [mem_freqSupport_iff, freqResponse_delayedScaledFejerFilter,
    mul_ne_zero_iff, and_iff_right (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)),
    ← mem_freqSupport_iff, freqSupport_fejerHalfBandFilter]

lemma antiNoiseLTI_delayedScaledFejerFilter_shift {Ω : Type*} (y : ℤ → Ω → ℝ) :
    antiNoiseLTI delayedScaledFejerFilter (fun n ω ↦ y (n + 1) ω) =
      antiNoiseLTI scaledFejerFilter y := by
  ext n ω; rw [antiNoiseLTI_apply, ltiFilter_apply, antiNoiseLTI_apply, ltiFilter_apply,
    ← (Equiv.addRight 1).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  change delayedScaledFejerFilter (m + 1) * y (n - (m + 1) + 1) ω =
    scaledFejerFilter m * y (n - m) ω
  dsimp only [delayedScaledFejerFilter, scaledFejerFilter]
  rw [add_sub_cancel_right, show n - (m + 1) + 1 = n - m by ring]

lemma processPower_residualErrorLTI_scaledFejer_le (v₁ v₂ : ℝ≥0) :
    processPower (residualErrorLTI blCoordSum (antiNoiseLTI scaledFejerFilter blCoordFst))
        (blPairProd v₁ v₂) ≤
      (v₂ : ℝ) + (7 / 8) * (v₁ : ℝ) := by
  let μ := blPairProd v₁ v₂
  let e := residualErrorLTI blCoordSum (antiNoiseLTI scaledFejerFilter blCoordFst)
  have hxy := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₁ v₂
  have hd_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₁ v₂)
  have hy_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst v₁ v₂)
  have hdy_sum := summable_abs_crossCorr_blCoordSum_blCoordFst v₁ v₂
  have he_sum := summable_abs_autoCorr_residualErrorLTI hxy hd_sum hy_sum hdy_sum
    summable_abs_scaledFejerFilter
  have hpsd_e : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      realPSD e μ ω = (v₂ : ℝ) + (v₁ : ℝ) * (1 - 3 / 2 * fejerTriangle ω) ^ 2 := fun ω hω ↦ by
    have hcross : dtft (crossCorr blCoordSum blCoordFst μ) ω = ((v₁ : ℝ) : ℂ) := by
      rw [dtft_apply]
      dsimp only [μ]
      simp_rw [crossCorr_blCoordSum_blCoordFst]
      rw [tsum_eq_single 0]
      · simp
      · intro τ hτ; simp [hτ]
    have hs : freqResponse scaledFejerFilter ω = ((3 / 2 * fejerTriangle ω : ℝ) : ℂ) := by
      rw [freqResponse_scaledFejerFilter, freqResponse_fejerHalfBandFilter_eq hω]
      change (3 / 2 : ℂ) * ((fejerTriangle ω : ℝ) : ℂ) = _; push_cast; rfl
    have hconj : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
    have hcomp : powerSpectralDensity e μ ω =
        (((v₂ : ℝ) + (v₁ : ℝ) * (1 - 3 / 2 * fejerTriangle ω) ^ 2 : ℝ) : ℂ) := by
      rw [powerSpectralDensity_residualErrorLTI hxy hd_sum hy_sum hdy_sum
          summable_abs_scaledFejerFilter ω,
        hxy.1.powerSpectralDensity_eq_ofReal_realPSD hd_sum ω,
        IsWhiteNoise.realPSD_eq (isWhiteNoise_blCoordSum v₁ v₂) ω,
        hxy.2.1.powerSpectralDensity_eq_ofReal_realPSD hy_sum ω,
        IsWhiteNoise.realPSD_eq (isWhiteNoise_blCoordFst v₁ v₂) ω,
        hcross, hs, hconj _, hconj _, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_pow, sq_abs]
      push_cast; ring
    rw [realPSD_apply, hcomp, Complex.ofReal_re]
  let g : ℝ → ℝ := fun ω ↦ (1 - 3 / 2 * fejerTriangle ω) ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_const.mul continuous_fejerTriangle)).pow 2
  have htri_le1 : ∀ ω : ℝ, fejerTriangle ω ≤ 1 := fun ω ↦ by
    rw [fejerTriangle_apply]; exact max_le (by norm_num) (sub_le_self 1 (by positivity))
  have hg_le1 : ∀ ω : ℝ, g ω ≤ 1 := fun ω ↦ by
    have h0 : 0 ≤ fejerTriangle ω := by rw [fejerTriangle_apply]; exact le_max_left _ _
    have h1 := htri_le1 ω
    dsimp only [g]; nlinarith
  have hg_le4 : ∀ ω ∈ Set.Icc 0 (Real.pi / 3), g ω ≤ 1 / 4 := by
    rintro ω ⟨h0, hpi3⟩
    have htri : fejerTriangle ω = 1 - 2 * ω / Real.pi := by
      rw [fejerTriangle_apply, abs_of_nonneg h0,
        max_eq_right (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith)))]
    have : 2 * ω / Real.pi ≤ 2 / 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have h1 := htri_le1 ω; dsimp only [g]; nlinarith
  have hint_g : (∫ ω in -Real.pi..Real.pi, g ω) ≤ 7 / 4 * Real.pi := by
    have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hg_cont.intervalIntegrable a b
    have ha := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hi (-Real.pi) 0)
      intervalIntegrable_const fun ω _ ↦ hg_le1 ω
    have hb := intervalIntegral.integral_mono_on (by positivity) (hi 0 (Real.pi / 3))
      intervalIntegrable_const hg_le4
    have hc := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hi (Real.pi / 3) Real.pi) intervalIntegrable_const fun ω _ ↦ hg_le1 ω
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, sub_neg_eq_add] at ha hb hc
    linarith [(intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0)
        (hi 0 Real.pi)).symm,
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 3))
        (hi (Real.pi / 3) Real.pi)).symm]
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_e :
      (∫ ω in -Real.pi..Real.pi, realPSD e μ ω) =
        ∫ ω in -Real.pi..Real.pi, ((v₂ : ℝ) + (v₁ : ℝ) * g ω) :=
    intervalIntegral.integral_congr fun ω hω ↦ by
      rw [Set.uIcc_of_le hle_pi] at hω
      exact hpsd_e ω hω
  change processPower e μ ≤ (v₂ : ℝ) + (7 / 8) * (v₁ : ℝ)
  rw [wiener_khinchin_processPower (hxy.residualErrorLTI summable_abs_scaledFejerFilter) he_sum,
    hint_e, intervalIntegral.integral_add (f := fun _ : ℝ ↦ (v₂ : ℝ))
      (g := fun ω : ℝ ↦ (v₁ : ℝ) * g ω) intervalIntegrable_const
      ((continuous_const.mul hg_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hint_le :
      (1 / (2 * Real.pi)) *
          ((Real.pi - -Real.pi) * (v₂ : ℝ) + (v₁ : ℝ) * ∫ ω in -Real.pi..Real.pi, g ω) ≤
        (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) * (v₂ : ℝ) + (v₁ : ℝ) * (7 / 4 * Real.pi)) := by
    have hpi_pos := Real.pi_pos
    gcongr
  have hmul : (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) * (v₂ : ℝ) +
      (v₁ : ℝ) * (7 / 4 * Real.pi)) = (v₂ : ℝ) + (7 / 8) * (v₁ : ℝ) := by
    field_simp [Real.pi_pos.ne']; ring
  linarith [hint_le, hmul]

lemma cancellationMutualInfoReal_scaledFejer_facts (v₁ : ℝ≥0) (hv₁ : v₁ ≠ 0)
    {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) :
    cancellationMutualInfo (antiNoiseLTI scaledFejerFilter blCoordFst) blCoordSum
        (blPairProd v₁ v₂) 0 ≠ ⊤ ∧
      0 < cancellationMutualInfoReal (antiNoiseLTI scaledFejerFilter blCoordFst) blCoordSum
        (blPairProd v₁ v₂) 0 ∧
      cancellationMutualInfoReal (antiNoiseLTI scaledFejerFilter blCoordFst) blCoordSum
          (blPairProd v₁ v₂) 0 ≤
        trajectoryMutualInfoReal blCoordFst blCoordSum (blPairProd v₁ v₂) 0 := by
  let a := antiNoiseLTI scaledFejerFilter blCoordFst
  obtain ⟨_, hI_top, _⟩ := trajectoryMutualInfo_blCoordFst_blCoordSum_facts v₁ hv₂
  obtain ⟨hIa_top, hIa_le⟩ := cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal
    scaledFejerFilter measurable_blCoordFst (measurable_blCoordSum 0) hI_top
  refine ⟨hIa_top, ?_, hIa_le⟩
  rcases (cancellationMutualInfoReal_nonneg a blCoordSum (blPairProd v₁ v₂) 0).eq_or_lt with
    h0 | hpos
  · exfalso
    have hind := (cancellationMutualInfo_eq_zero_iff_indepFun
      (measurable_antiNoiseLTI scaledFejerFilter measurable_blCoordFst 0).aemeasurable
      (measurable_blCoordSum 0).aemeasurable).mp (by
        rw [← ENNReal.ofReal_toReal hIa_top, ← cancellationMutualInfoReal_apply, ← h0,
          ENNReal.ofReal_zero])
    have hda := (isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₁ v₂).ltiFilter_right
      summable_abs_scaledFejerFilter
    have hcov := covariance_eq_sub (hda.1.memLp 0) (hda.2.1.memLp 0)
    rw [antiNoiseLTI_def] at hind
    rw [hind.symm.covariance_eq_zero (hda.1.memLp 0) (hda.2.1.memLp 0),
      hda.1.integral_eq_zero 0, hda.2.1.integral_eq_zero 0, zero_mul, sub_zero,
      ← antiNoiseLTI_def] at hcov
    have hcc : crossCorr blCoordSum a (blPairProd v₁ v₂) 0 = 0 := by
      rw [crossCorr_apply, neg_zero]; simpa only [Pi.mul_apply, a] using hcov.symm
    rw [show a = antiNoiseLTI scaledFejerFilter blCoordFst from rfl, antiNoiseLTI_def,
      crossCorr_ltiFilter_right (isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₁ v₂)
        summable_abs_scaledFejerFilter 0, tsum_eq_single 0] at hcc
    · rw [zero_add, crossCorr_blCoordSum_blCoordFst] at hcc
      simp only [ite_true] at hcc
      exact absurd hcc (mul_ne_zero (by simp [scaledFejerFilter, fejerHalfBandFilter_apply])
        (NNReal.coe_ne_zero.mpr hv₁))
    · intro m hm
      exact mul_eq_zero.mpr (Or.inr (by simpa [hm] using crossCorr_blCoordSum_blCoordFst v₁ v₂ m))
  · exact hpos

end ScaledFejerHelpers

end Papers.arxiv_2505_17877
