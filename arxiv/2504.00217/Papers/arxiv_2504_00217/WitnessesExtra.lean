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

public import Papers.arxiv_2504_00217.KnownMean
public import Papers.arxiv_2504_00217.SubgaussianLMixing
public import Papers.arxiv_2504_00217.ContinuousLMixingIntegral
public import Papers.arxiv_2504_00217.Witnesses

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-! # Additional Non-Vacuity Witnesses for `arXiv:2504.00217v2`
Unconditional non-vacuity witnesses `nonvacuity_knownMean_and_zeroMean` and
`nonvacuity_proposition_comparison`. -/
public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius
namespace Papers.arxiv_2504_00217

private instance instIsProb_extraCoin : IsProbabilityMeasure counterexampleCoinMeasure :=
  ⟨by rw [counterexampleCoinMeasure_def]; simp [ENNReal.inv_two_add_inv_two]⟩
private instance instIsProb_extraCnt : IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

/-- Zero-mean $1$-dependent $\mathbb{R}^2$ Rademacher vector process. -/
def witnessZeroMeanRealVec (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![counterexampleEps k ω, counterexampleEps (k + 1) ω]
lemma witnessZeroMeanRealVec_def (k : ℕ) (ω : ℕ → Bool) : witnessZeroMeanRealVec k ω =
    WithLp.toLp 2 ![counterexampleEps k ω, counterexampleEps (k + 1) ω] := by rfl
/-- Exposed past $\sigma$-algebra on `ℕ → Bool`. -/
@[instance_reducible] def witnessPastExtra (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
lemma witnessPastExtra_def (k : ℕ) : witnessPastExtra k =
    ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by rfl
/-- Exposed future $\sigma$-algebra on `ℕ → Bool`. -/
@[instance_reducible] def witnessFutureExtra (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
lemma witnessFutureExtra_def (k : ℕ) : witnessFutureExtra k =
    ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by rfl
/-- Product probability measure $\mathrm{Bern}(1/2)^{\otimes (\mathbb{Z} \times \{0, 1\})}$. -/
noncomputable def witnessSubgMeasure : Measure ((ℤ × Fin 2) → Bool) :=
  Measure.infinitePi fun _ : ℤ × Fin 2 ↦ counterexampleCoinMeasure
lemma witnessSubgMeasure_def : witnessSubgMeasure =
    Measure.infinitePi fun _ : ℤ × Fin 2 ↦ counterexampleCoinMeasure := by rfl
private instance instIsProb_witnessSubg : IsProbabilityMeasure witnessSubgMeasure := by
  rw [witnessSubgMeasure_def]; infer_instance
/-- Independent $\mathbb{R}^2$-valued $\pm 1$ Rademacher innovation sequence. -/
def witnessSubgInnov (j : ℤ) (ω : (ℤ × Fin 2) → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if ω (j, 0) then (1 : ℝ) else -1, if ω (j, 1) then (1 : ℝ) else -1]
lemma witnessSubgInnov_def (j : ℤ) (ω : (ℤ × Fin 2) → Bool) : witnessSubgInnov j ω =
    WithLp.toLp 2 ![if ω (j, 0) then (1 : ℝ) else -1, if ω (j, 1) then (1 : ℝ) else -1] := by rfl
/-- Causal $2 \times 2$ linear filter $h[0] = I_2$, $h[1] = \frac{1}{2} I_2$, $h[\ell] = 0$. -/
noncomputable def witnessSubgFilter (l : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else if l = 1 then (1 / 2 : ℝ) • 1 else 0
lemma witnessSubgFilter_def (l : ℤ) : witnessSubgFilter l = if l = 0 then
    (1 : Matrix (Fin 2) (Fin 2) ℝ) else if l = 1 then (1 / 2 : ℝ) • 1 else 0 := by rfl
/-- Causal filter output $y[k] = \zeta[k] + \frac{1}{2}\zeta[k-1]$. -/
noncomputable def witnessSubgProcess (k : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessSubgInnov k ω + (1 / 2 : ℝ) • witnessSubgInnov ((k : ℤ) - 1) ω
lemma witnessSubgProcess_def (k : ℕ) (ω : (ℤ × Fin 2) → Bool) : witnessSubgProcess k ω =
    witnessSubgInnov k ω + (1 / 2 : ℝ) • witnessSubgInnov ((k : ℤ) - 1) ω := by rfl

private lemma witnessZeroMeanRealVec_eq_sub (k : ℕ) (ω : ℕ → Bool) :
    witnessZeroMeanRealVec k ω = witnessStatProcess k ω - WithLp.toLp 2 ![(1 : ℝ), 1] := by
  ext i; fin_cases i <;> simp [witnessZeroMeanRealVec_def, witnessStatProcess_def]
private lemma integral_witnessZeroMeanRealVec_zero (k : ℕ) :
    ∫ ω, witnessZeroMeanRealVec k ω ∂counterexampleMeasure = 0 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hf : ∀ j, counterexampleEps j = fun ω ↦ f (ω j) := fun j ↦ funext (counterexampleEps_def j)
  have h0 : ∀ j, ∫ ω, counterexampleEps j ω ∂counterexampleMeasure = 0 := fun j ↦ by
    rw [hf j, ← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_finite
        f).aestronglyMeasurable, counterexampleMeasure_def, Measure.infinitePi_map_eval,
      counterexampleCoinMeasure_def, integral_add_measure (.of_finite) (.of_finite),
      integral_smul_measure, integral_smul_measure]; simp [f]
  have hint : ∀ j, Integrable (counterexampleEps j) counterexampleMeasure := fun j ↦ by
    rw [hf j]; exact Integrable.of_bound ((measurable_of_finite f).comp
      (measurable_pi_apply j)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        simp only [f, Real.norm_eq_abs]; split_ifs <;> norm_num)
  rw [show witnessZeroMeanRealVec k = fun ω ↦ counterexampleEps k ω • WithLp.toLp 2 ![(1 : ℝ), 0] +
      counterexampleEps (k + 1) ω • WithLp.toLp 2 ![0, (1 : ℝ)] from funext fun ω ↦ by
        ext i; fin_cases i <;> simp [witnessZeroMeanRealVec_def], integral_add
      ((hint k).smul_const _) ((hint (k + 1)).smul_const _), integral_smul_const,
    integral_smul_const, h0 k, h0 (k + 1), zero_smul, zero_smul, add_zero]
private lemma isDiscreteLMixing_witnessZeroMeanRealVec :
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture witnessZeroMeanRealVec := by
  rw [show witnessZeroMeanRealVec = fun k ω ↦ witnessStatProcess k ω - WithLp.toLp 2 ![(1 : ℝ), 1]
    from funext fun k ↦ funext fun ω ↦ witnessZeroMeanRealVec_eq_sub k ω]
  exact nonvacuity_estimators_and_bias.1.sub_const (WithLp.toLp 2 ![(1 : ℝ), 1])
private lemma isSecondOrderStationary_witnessZeroMeanRealVec :
    IsSecondOrderStationary counterexampleMeasure witnessZeroMeanRealVec := by
  have hpm0 : processMean counterexampleMeasure witnessZeroMeanRealVec = 0 := by
    rw [processMean_def]; exact integral_witnessZeroMeanRealVec_zero 0
  have hpm_s : processMean counterexampleMeasure witnessStatProcess =
      WithLp.toLp 2 ![(1 : ℝ), 1] := by
    rw [processMean_def, show witnessStatProcess 0 = fun ω ↦ WithLp.toLp 2 ![(1 : ℝ), 1] +
        witnessZeroMeanRealVec 0 ω from funext fun ω ↦ by ext i; fin_cases i <;>
          simp [witnessStatProcess_def, witnessZeroMeanRealVec_def], integral_add
      (integrable_const _) (isDiscreteLMixing_witnessZeroMeanRealVec.integrable 0), integral_const,
      probReal_univ, one_smul, integral_witnessZeroMeanRealVec_zero 0, add_zero]
  have hstat := (isSecondOrderStationary_def _ _).mp nonvacuity_estimators_and_bias.2.1
  rw [isSecondOrderStationary_def]
  refine ⟨fun i ↦ (integral_witnessZeroMeanRealVec_zero i).trans hpm0.symm, fun i j k hik hjk ↦ ?_⟩
  simp_rw [show ∀ t ω, witnessZeroMeanRealVec t ω - processMean counterexampleMeasure
      witnessZeroMeanRealVec = witnessStatProcess t ω - processMean counterexampleMeasure
      witnessStatProcess from fun t ω ↦ by
        rw [hpm0, hpm_s, sub_zero, witnessZeroMeanRealVec_eq_sub]]; exact hstat.2 i j k hik hjk
private lemma witness_extra_bounds :
    IsDiscreteLMixing counterexampleMeasure witnessPastExtra witnessFutureExtra
      witnessStatProcess ∧
    IsDiscreteLMixing counterexampleMeasure witnessPastExtra witnessFutureExtra
      witnessZeroMeanRealVec ∧
    (∀ p : ℝ≥0, 1 ≤ p → momentBound counterexampleMeasure witnessStatProcess p ≤ 5) ∧
    (∀ p : ℝ≥0, 1 ≤ p →
      mixingSum counterexampleMeasure witnessFutureExtra witnessStatProcess p ≤ 12) ∧
    (∀ p : ℝ≥0, 1 ≤ p → momentBound counterexampleMeasure witnessZeroMeanRealVec p ≤ 5) ∧
    (∀ p : ℝ≥0, 1 ≤ p →
      mixingSum counterexampleMeasure witnessFutureExtra witnessZeroMeanRealVec p ≤ 12) := by
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → Bool) ↦ ω j) counterexampleMeasure := by
    rw [counterexampleMeasure_def]
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  let cs j := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
  have hpf :
      IsDiscretePastFuturePair counterexampleMeasure witnessPastExtra witnessFutureExtra := by
    rw [isDiscretePastFuturePair_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
    · rw [witnessPastExtra_def]; exact iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le
    · rw [witnessFutureExtra_def]; exact iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le
    · rw [witnessPastExtra_def, witnessPastExtra_def]; exact iSup₂_le fun j hj ↦
        le_biSup cs (Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hj) (by omega)))
    · rw [witnessFutureExtra_def, witnessFutureExtra_def]; exact iSup₂_le fun j hj ↦
        le_biSup cs (Set.mem_Ioi.mpr (lt_of_le_of_lt (by omega) (Set.mem_Ioi.mp hj)))
    · rw [witnessPastExtra_def, witnessFutureExtra_def]
      exact indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le) hind
        (Set.Iic_disjoint_Ioi le_rfl)
  have hsm_c : ∀ j, StronglyMeasurable[cs j] (counterexampleEps j) := fun j ↦ by
    rw [show counterexampleEps j = fun ω ↦ (if ω j then (1 : ℝ) else -1) from
      funext (counterexampleEps_def j)]
    exact ((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable (fun ω : ℕ → Bool ↦ ω j))).stronglyMeasurable
  have hstat_dec : ∀ k, witnessStatProcess k = fun ω ↦ WithLp.toLp 2 ![(1 : ℝ), 1] +
      counterexampleEps k ω • WithLp.toLp 2 ![(1 : ℝ), 0] +
      counterexampleEps (k + 1) ω • WithLp.toLp 2 ![0, (1 : ℝ)] := fun k ↦ by
    funext ω; ext i; fin_cases i <;> simp [witnessStatProcess_def]
  have hsm_past : ∀ k, StronglyMeasurable[witnessPastExtra k] (witnessStatProcess k) := fun k ↦ by
    have hm : ∀ {j}, j ≤ k + 1 → StronglyMeasurable[witnessPastExtra k] (counterexampleEps j) :=
      fun {j} hj ↦ (hsm_c j).mono (by
        rw [witnessPastExtra_def]; exact le_biSup cs (Set.mem_Iic.mpr hj))
    rw [hstat_dec k]; exact (stronglyMeasurable_const.add ((hm (by omega)).smul_const _)).add
      ((hm le_rfl).smul_const _)
  have heLp_s : ∀ {p : ℝ≥0}, 1 ≤ p → ∀ k,
      eLpNorm (witnessStatProcess k) p counterexampleMeasure ≤ ENNReal.ofReal 3 := fun {p} hp k ↦ by
    have hbd : ∀ ω, ‖witnessStatProcess k ω‖ ≤ 3 := fun ω ↦ by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      simp only [witnessStatProcess_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, counterexampleEps_def]; split_ifs <;> norm_num
    refine (eLpNorm_mono_ae_real (nonvacuity_estimators_and_bias.1.memLp le_rfl
      k).aestronglyMeasurable (Eventually.of_forall hbd)).trans ?_
    rw [eLpNorm_const (3 : ℝ) (by exact_mod_cast (zero_lt_one.trans_le hp).ne')
      (IsProbabilityMeasure.ne_zero counterexampleMeasure), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal (by norm_num)]
  have htail : ∀ (p : ℝ≥0) (τ : ℕ), 2 ≤ τ → (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦
      witnessStatProcess k ω - (counterexampleMeasure[witnessStatProcess k |
        witnessFutureExtra (k - τ)]) ω) p counterexampleMeasure) = 0 := fun p τ hτ ↦
    le_antisymm (iSup₂_le fun k hk ↦ by
      have hm : ∀ {j}, k - τ + 1 < j → StronglyMeasurable[witnessFutureExtra (k - τ)]
          (counterexampleEps j) := fun {j} hj ↦ (hsm_c j).mono (by
        rw [witnessFutureExtra_def]; exact le_biSup cs (Set.mem_Ioi.mpr hj))
      have hce := condExp_of_stronglyMeasurable (hpf.future_le (k - τ)) (by
        rw [hstat_dec k]; exact (stronglyMeasurable_const.add ((hm (by omega)).smul_const _)).add
          ((hm (by omega)).smul_const _)) (nonvacuity_estimators_and_bias.1.integrable k)
      rw [show (fun ω ↦ witnessStatProcess k ω - (counterexampleMeasure[witnessStatProcess k |
        witnessFutureExtra (k - τ)]) ω) = 0 from funext fun ω ↦ by rw [hce]; exact sub_self _,
        eLpNorm_zero]) bot_le
  have hmix_s : IsDiscreteLMixing counterexampleMeasure witnessPastExtra witnessFutureExtra
      witnessStatProcess := by
    rw [isDiscreteLMixing_def]
    refine ⟨hpf, hsm_past, fun p hp ↦ (iSup_le (heLp_s hp)).trans_lt ENNReal.ofReal_lt_top, fun p
      hp ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range 2) (fun τ hτ ↦ htail p τ (by simp at hτ; omega))]
    exact ENNReal.sum_lt_top.mpr fun τ _ ↦ (iSup₂_le fun k _ ↦ (eLpNorm_sub_condExp_le_two_mul
      hp).trans (mul_le_mul_of_nonneg_left (heLp_s hp k) zero_le_two)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top 2).lt_top ENNReal.ofReal_lt_top)
  have heq : (fun k ω ↦ witnessStatProcess k ω - WithLp.toLp 2 ![(1 : ℝ), 1]) =
      witnessZeroMeanRealVec :=
    funext fun k ↦ funext fun ω ↦ (witnessZeroMeanRealVec_eq_sub k ω).symm
  have hM_s : ∀ p : ℝ≥0, 1 ≤ p → momentBound counterexampleMeasure witnessStatProcess p ≤ 3 :=
    fun p hp ↦ momentBound_le_of_bound (by norm_num) (fun k ↦ (ENNReal.toReal_mono
      ENNReal.ofReal_ne_top (heLp_s hp k)).trans_eq (ENNReal.toReal_ofReal (by norm_num)))
      (fun k ↦ hmix_s.eLpNorm_ne_top hp k)
  have hG_s : ∀ p : ℝ≥0, 1 ≤ p →
      mixingSum counterexampleMeasure witnessFutureExtra witnessStatProcess p ≤ 12 := fun p hp ↦ by
    have hc : ∀ τ,
        mixingCoeff counterexampleMeasure witnessFutureExtra witnessStatProcess p τ ≤ 6 :=
      fun τ ↦ mixingCoeff_le_of_bound (by norm_num) (fun k _ ↦ (ENNReal.toReal_mono
        ENNReal.ofReal_ne_top ((eLpNorm_sub_condExp_le_two_mul hp).trans ((mul_le_mul_of_nonneg_left
          (heLp_s hp k) zero_le_two).trans_eq (by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num)))).trans_eq (ENNReal.toReal_ofReal (by norm_num)))
        (fun k _ ↦ hmix_s.eLpNorm_sub_condExp_ne_top hp τ k)
    rw [mixingSum_def, tsum_eq_sum (s := Finset.range 2) (fun τ hτ ↦ by
      rw [mixingCoeff_def, htail p τ (by simp at hτ; omega), ENNReal.toReal_zero]),
      Finset.sum_range_succ, Finset.sum_range_one]; linarith [hc 0, hc 1]
  have hnc : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ ≤ 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩
  refine ⟨hmix_s, by rw [← heq]; exact hmix_s.sub_const _,
    fun p hp ↦ (hM_s p hp).trans (by norm_num), hG_s, fun p hp ↦ by
      rw [← heq]; linarith [momentBound_sub_const_le hmix_s (WithLp.toLp 2 ![(1 : ℝ), 1]) hp,
        hM_s p hp, hnc],
    fun p hp ↦ by
      rw [show mixingSum counterexampleMeasure witnessFutureExtra witnessZeroMeanRealVec p =
        mixingSum counterexampleMeasure witnessFutureExtra witnessStatProcess p by
          rw [← heq]; exact mixingSum_sub_const hmix_s _ p]; exact hG_s p hp⟩
private lemma poly_bound_of_moments_mixing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (𝒢 : ℕ → MeasurableSpace Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hM : ∀ p : ℝ≥0, 1 ≤ p → momentBound μ Y p ≤ 5)
    (hG : ∀ p : ℝ≥0, 1 ≤ p → mixingSum μ 𝒢 Y p ≤ 12) {q : ℝ≥0} (hq : 1 ≤ q) :
    (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
        constC2 μ 𝒢 Y 2 1 (2 * q)) + 2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y 2 1 (2 * q) +
      (constMeanC μ 𝒢 Y 2 1 (2 * q)) ^ 2 ≤ 300000 * (q : ℝ) ^ (2 : ℝ)) ∧
    (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
        constC2 μ 𝒢 Y 2 1 (2 * q)) ≤ 300000 * (q : ℝ) ^ (2 : ℝ)) ∧
    (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 3 *
        constC2ZeroMean μ 𝒢 Y 2 1 (2 * q)) ≤ 300000 * (q : ℝ) ^ (2 : ℝ)) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hge1 : (1 : ℝ≥0) ≤ 4 * q := by exact_mod_cast (by linarith : (1 : ℝ) ≤ 4 * q)
  have h4q : 2 * (2 * q) = 4 * q := by ring
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt q.coe_nonneg
  have hc1 : constC1 μ 𝒢 Y (2 * q) ≤ 64 * Real.sqrt q := by
    have hrad : (2 * ((2 * q : ℝ≥0) : ℝ) - 1) * momentBound μ Y (4 * q) * mixingSum μ 𝒢 Y
        (4 * q) ≤ (16 * Real.sqrt q) ^ 2 := by
      calc _ ≤ (4 * (q : ℝ)) * 5 * 12 := mul_le_mul (mul_le_mul (by push_cast; linarith)
            (hM _ hge1) (momentBound_nonneg _ _ _) (by positivity)) (hG _ hge1)
            (mixingSum_nonneg _ _ _ _) (by positivity)
        _ ≤ (16 * Real.sqrt q) ^ 2 := by rw [mul_pow, hsqq]; linarith
    rw [constC1_def, h4q]; exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad)
      (by norm_num)).trans_eq (by rw [Real.sqrt_sq (by positivity)]; ring)
  have hc1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hc2 : constC2 μ 𝒢 Y 2 1 (2 * q) ≤ 280 * Real.sqrt q := by
    have := Real.one_le_sqrt.mpr hqR; have := hG _ hge1
    rw [constC2_def, h4q, show (((2 - 1) / 1 : ℕ) + 1 : ℝ) = 2 by norm_num]; linarith
  have hc2_nn : 0 ≤ constC2 μ 𝒢 Y 2 1 (2 * q) := by
    rw [constC2_def]; exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (mixingSum_nonneg _ _ _ _))
  have hcmean : constMeanC μ 𝒢 Y 2 1 (2 * q) ≤ 128 * Real.sqrt q := by
    rw [constMeanC_def, show (((2 - 1) / 1 : ℕ) + 1 : ℝ) = 2 by norm_num]; linarith
  have hcm_nn : 0 ≤ constMeanC μ 𝒢 Y 2 1 (2 * q) := by rw [constMeanC_def]; positivity
  have hsqrt : 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
      constC2 μ 𝒢 Y 2 1 (2 * q)) ≤ 120000 * (q : ℝ) ^ 2 := by
    have hq34 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by nlinarith [pow_nonneg q.coe_nonneg 3]
    have hprod : 6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
        constC2 μ 𝒢 Y 2 1 (2 * q) ≤ (30000 * (q : ℝ) ^ 2) ^ 2 := by
      calc _ ≤ (12 * (q : ℝ)) * (64 * Real.sqrt q) ^ 3 * (280 * Real.sqrt q) :=
            mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ hc1_nn hc1 3)
              (pow_nonneg hc1_nn 3) (by positivity)) hc2 hc2_nn (by positivity)
        _ = (12 * 64 ^ 3 * 280) * ((q : ℝ) * (Real.sqrt q ^ 2) ^ 2) := by ring
        _ ≤ 900000000 * (q : ℝ) ^ 4 := by rw [hsqq]; nlinarith [pow_nonneg q.coe_nonneg 3]
        _ = (30000 * (q : ℝ) ^ 2) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)).trans_eq (by
      rw [Real.sqrt_sq (by positivity)]; ring)
  have hc1m :
      2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y 2 1 (2 * q) ≤ 16384 * (q : ℝ) ^ 2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hc1 zero_le_two) hcmean hcm_nn (by positivity)
    rw [show 2 * (64 * Real.sqrt q) * (128 * Real.sqrt q) = 16384 * Real.sqrt q ^ 2 by ring,
      hsqq] at h; nlinarith
  have hcm2 : (constMeanC μ 𝒢 Y 2 1 (2 * q)) ^ 2 ≤ 16384 * (q : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ hcm_nn hcmean 2; rw [mul_pow, hsqq] at h; nlinarith
  have hc1_le : constC1ZeroMean μ 𝒢 Y (2 * q) ≤ constC1 μ 𝒢 Y (2 * q) := by
    rw [constC1ZeroMean_def, constC1_def, h4q, show 2 * (2 * ((2 * q : ℝ≥0) : ℝ) - 1) *
        momentBound μ Y (4 * q) * mixingSum μ 𝒢 Y (4 * q) = 2 * ((2 * ((2 * q : ℝ≥0) : ℝ) - 1) *
        momentBound μ Y (4 * q) * mixingSum μ 𝒢 Y (4 * q)) by ring, Real.sqrt_mul zero_le_two]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2, Real.sqrt_nonneg
      ((2 * ((2 * q : ℝ≥0) : ℝ) - 1) * momentBound μ Y (4 * q) * mixingSum μ 𝒢 Y (4 * q))]
  have hc2_le : constC2ZeroMean μ 𝒢 Y 2 1 (2 * q) ≤ constC2 μ 𝒢 Y 2 1 (2 * q) := by
    rw [constC2ZeroMean_def, constC2_def, h4q]; gcongr
  have hc1z_nn : 0 ≤ constC1ZeroMean μ 𝒢 Y (2 * q) := by rw [constC1ZeroMean_def]; positivity
  have hc2z_nn : 0 ≤ constC2ZeroMean μ 𝒢 Y 2 1 (2 * q) := by
    rw [constC2ZeroMean_def]; exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (mixingSum_nonneg _ _ _ _))
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc1z_nn hc1_le 3)
    (by linarith : (0 : ℝ) ≤ 6 * (2 * (q : ℝ) - 1))) hc2_le hc2z_nn
    (mul_nonneg (by linarith) (pow_nonneg hc1_nn 3))
  rw [Real.rpow_two]; exact ⟨by linarith [sq_nonneg (q : ℝ)], by linarith [sq_nonneg (q : ℝ)],
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)).trans hsqrt).trans
      (by linarith [sq_nonneg (q : ℝ)])⟩
private lemma witnessSubgInnov_apply (j : ℤ) (ω : (ℤ × Fin 2) → Bool) (i : Fin 2) :
    witnessSubgInnov j ω i = if ω (j, i) then (1 : ℝ) else -1 := by fin_cases i <;> rfl
private lemma measurable_witnessSubgInnov (j : ℤ) : Measurable (witnessSubgInnov j) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  rw [show witnessSubgInnov j = fun ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦ f (ω (j, i)) from
    funext fun ω ↦ by ext i; exact witnessSubgInnov_apply j ω i]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_of_finite f).comp (measurable_pi_apply (j, i)))
private lemma iIndepFun_witnessSubgInnov :
    iIndepFun (fun p : ℤ × Fin 2 ↦ fun ω ↦ witnessSubgInnov p.1 ω p.2) witnessSubgMeasure := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  rw [show (fun (p : ℤ × Fin 2) (ω : (ℤ × Fin 2) → Bool) ↦ witnessSubgInnov p.1 ω p.2) =
      fun p ω ↦ f (ω p) from funext fun p ↦ funext fun ω ↦ witnessSubgInnov_apply p.1 ω p.2,
    witnessSubgMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℤ × Fin 2) ↦ f) (fun _ ↦ measurable_of_finite f)
private lemma hasSubgaussianMGF_witnessSubgInnov (j : ℤ) (i : Fin 2) :
    HasSubgaussianMGF (fun ω ↦ witnessSubgInnov j ω i) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
      witnessSubgMeasure := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hfun : (fun ω ↦ witnessSubgInnov j ω i) = fun ω ↦ f (ω (j, i)) :=
    funext fun ω ↦ witnessSubgInnov_apply j ω i
  have hint : witnessSubgMeasure[fun ω ↦ witnessSubgInnov j ω i] = 0 := by
    rw [hfun, ← integral_map (measurable_pi_apply (j, i)).aemeasurable (measurable_of_finite
        f).aestronglyMeasurable, witnessSubgMeasure_def, Measure.infinitePi_map_eval,
      counterexampleCoinMeasure_def, integral_add_measure (.of_finite) (.of_finite),
      integral_smul_measure, integral_smul_measure]; simp [f]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1) (by
      rw [hfun]; exact ((measurable_of_finite f).comp (measurable_pi_apply (j, i))).aemeasurable)
    (Eventually.of_forall fun ω ↦ by rw [witnessSubgInnov_apply]; split_ifs <;> norm_num) hint
  rwa [show ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ by
    apply NNReal.coe_injective; simp; norm_num; rfl] at hsub
private lemma witnessSubgFilter_causal (l : ℤ) (hl : l < 0) : witnessSubgFilter l = 0 := by
  rw [witnessSubgFilter_def]; simp [show l ≠ 0 by omega, show l ≠ 1 by omega]
private lemma summable_witnessSubgFilter :
    Summable (fun l : ℕ ↦ matOpNorm (witnessSubgFilter l) * ((l : ℝ) + 1)) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun l hl ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rw [show witnessSubgFilter (l : ℤ) = 0 by rw [witnessSubgFilter_def]; simp [hl.1, hl.2],
    matOpNorm_def, map_zero, show (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap = 0 from ContinuousLinearMap.ext fun _ ↦
      rfl, norm_zero, zero_mul]
private lemma witnessSubgFilter_opNorm_ne_zero :
    matOpNorm (witnessSubgFilter 0) ≠ 0 ∧ matOpNorm (witnessSubgFilter 1) ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_eq_of_L2]
  have h0 : 1 ≤ matOpNorm (witnessSubgFilter 0) := by
    have hb := norm_toEuclideanLin_le_matOpNorm (witnessSubgFilter 0) e₀
    rwa [show Matrix.toEuclideanLin (witnessSubgFilter 0) e₀ = e₀ from by
      ext i; fin_cases i <;> simp [witnessSubgFilter_def, e₀], he₀, mul_one] at hb
  have h1 : 1 / 2 ≤ matOpNorm (witnessSubgFilter 1) := by
    have hb := norm_toEuclideanLin_le_matOpNorm (witnessSubgFilter 1) e₀
    rwa [show Matrix.toEuclideanLin (witnessSubgFilter 1) e₀ = (1 / 2 : ℝ) • e₀ from by
      ext i; fin_cases i <;> simp [witnessSubgFilter_def, e₀], norm_smul, he₀, mul_one, mul_one,
      Real.norm_of_nonneg (by norm_num)] at hb
  exact ⟨by linarith, by linarith⟩
private lemma witnessSubgProcess_eq_tsum (k : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    witnessSubgProcess k ω =
      ∑' l : ℤ, Matrix.toEuclideanLin (witnessSubgFilter ((k : ℤ) - l)) (witnessSubgInnov l ω) := by
  have hsupp : ∀ l ∉ ({(k : ℤ), (k : ℤ) - 1} : Finset ℤ),
      Matrix.toEuclideanLin (witnessSubgFilter ((k : ℤ) - l)) (witnessSubgInnov l ω) = 0 := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [show witnessSubgFilter ((k : ℤ) - l) = 0 by rw [witnessSubgFilter_def]; simp
      [show (k : ℤ) - l ≠ 0 by omega, show (k : ℤ) - l ≠ 1 by omega], map_zero]; rfl
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega : (k : ℤ) ≠ (k : ℤ) - 1), sub_self,
    show (k : ℤ) - ((k : ℤ) - 1) = 1 by ring, witnessSubgProcess_def, show Matrix.toEuclideanLin
      (witnessSubgFilter 0) (witnessSubgInnov k ω) = witnessSubgInnov k ω from by
      ext i; fin_cases i <;> simp [witnessSubgFilter_def], show Matrix.toEuclideanLin
      (witnessSubgFilter 1) (witnessSubgInnov ((k : ℤ) - 1) ω) = (1 / 2 : ℝ) • witnessSubgInnov
      ((k : ℤ) - 1) ω from by ext i; fin_cases i <;> simp [witnessSubgFilter_def]]

/-- Unconditional joint-hypothesis non-vacuity witness (`M = 2`, `K = 1`, `k = 2`, `q = 2`, `s = 0`,
$\nu = 1/2$) instantiating `KnownMean.lean`: zero-mean Lemma 1, known-mean batch/online Corollary 1
for `witnessStatProcess` and `witnessZeroMeanRealVec`, Theorem 4 high-probability companions, and
exact $M_2(\mathbf{y})$ Proposition 2 bias bounds. -/
theorem nonvacuity_knownMean_and_zeroMean :
    witnessZeroMeanRealVec 0 ≠ 0 ∧
    IsSecondOrderStationary counterexampleMeasure witnessZeroMeanRealVec ∧
    processMean counterexampleMeasure witnessZeroMeanRealVec = 0 ∧
    IsDiscreteLMixing counterexampleMeasure witnessPast witnessFuture witnessZeroMeanRealVec ∧
    processMean counterexampleMeasure witnessStatProcess ≠ 0 ∧
    IsValidWindow 2 1 (welchWindow 2 witnessWelchTaper) ∧ IsValidWindow 2 2 (bartlettWindow 2) ∧
    (momentBound counterexampleMeasure (fun i ω ↦ centeredSegmentFourier counterexampleMeasure 2 1
      (welchWindow 2 witnessWelchTaper) witnessZeroMeanRealVec i 0 ω) (2 * 2) ≤
      constC1ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec 2 ∧
    mixingSum counterexampleMeasure (segmentFuture witnessFuture 2 1) (fun i ω ↦
      centeredSegmentFourier counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
        witnessZeroMeanRealVec i 0 ω) (2 * 2) ≤
      constC2ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec 2 1 2 ∧
    momentBound counterexampleMeasure (fun i ω ↦ outerComplex (centeredSegmentFourier
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessZeroMeanRealVec i 0 ω)
      (centeredSegmentFourier counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
        witnessZeroMeanRealVec i 0 ω)) (2 * 2) ≤
      (constC1ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec (2 * 2)) ^ 2 ∧
    mixingSum counterexampleMeasure (segmentFuture witnessFuture 2 1) (fun i ω ↦ outerComplex
      (centeredSegmentFourier counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
        witnessZeroMeanRealVec i 0 ω) (centeredSegmentFourier counterexampleMeasure 2 1
        (welchWindow 2 witnessWelchTaper) witnessZeroMeanRealVec i 0 ω)) (2 * 2) ≤
      6 * constC1ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec (2 * 2) *
        constC2ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec 2 1 (2 * 2)) ∧
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper)
      counterexampleMeasure witnessStatProcess 2 0 ω - expectedSegmentSpectrum
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) (2 : ℝ≥0∞)
      counterexampleMeasure).toReal ≤ 4 * Real.sqrt (6 * (2 * (2 : ℝ) - 1) * (constC1
      counterexampleMeasure witnessFuture witnessStatProcess (2 * 2)) ^ 3 * constC2
      counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * 2)) / Real.sqrt 2 ∧
    (eLpNorm (fun ω ↦ knownMeanOnlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper)
      counterexampleMeasure witnessStatProcess 2 0 ω - expectedSegmentSpectrum
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 0) (2 : ℝ≥0∞)
      counterexampleMeasure).toReal ≤ 4 * Real.sqrt (6 * (2 * (2 : ℝ) - 1) * (constC1
      counterexampleMeasure witnessFuture witnessStatProcess (2 * 2)) ^ 3 * constC2
      counterexampleMeasure witnessFuture witnessStatProcess 2 1 (2 * 2)) / Real.sqrt 2 ∧
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper)
      counterexampleMeasure witnessZeroMeanRealVec 2 0 ω - expectedSegmentSpectrum
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessZeroMeanRealVec 0)
      (2 : ℝ≥0∞) counterexampleMeasure).toReal ≤ 4 * Real.sqrt (6 * (2 * (2 : ℝ) - 1) *
      (constC1ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec (2 * 2)) ^ 3 *
      constC2ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec 2 1 (2 * 2)) /
      Real.sqrt 2 ∧
    (eLpNorm (fun ω ↦ knownMeanOnlineSpectrumEst 2 1 (welchWindow 2 witnessWelchTaper)
      counterexampleMeasure witnessZeroMeanRealVec 2 0 ω - expectedSegmentSpectrum
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessZeroMeanRealVec 0)
      (2 : ℝ≥0∞) counterexampleMeasure).toReal ≤ 4 * Real.sqrt (6 * (2 * (2 : ℝ) - 1) *
      (constC1ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec (2 * 2)) ^ 3 *
      constC2ZeroMean counterexampleMeasure witnessFuture witnessZeroMeanRealVec 2 1 (2 * 2)) /
      Real.sqrt 2 ∧
    (∃ a₁ : ℝ, 0 < a₁ ∧ (∀ q : ℝ≥0, 1 ≤ q → 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1
        counterexampleMeasure witnessFutureExtra witnessStatProcess (2 * q)) ^ 3 * constC2
        counterexampleMeasure witnessFutureExtra witnessStatProcess 2 1 (2 * q)) + 2 * constC1
        counterexampleMeasure witnessFutureExtra witnessStatProcess (2 * q) * constMeanC
        counterexampleMeasure witnessFutureExtra witnessStatProcess 2 1 (2 * q) + (constMeanC
        counterexampleMeasure witnessFutureExtra witnessStatProcess 2 1 (2 * q)) ^ 2 ≤
        a₁ * (q : ℝ) ^ (2 : ℝ)) ∧
      counterexampleMeasure.real {ω | (a₁ / Real.sqrt 2) * Real.exp 2 * max 1 ((Real.log
        ((1 / 2 : ℝ)⁻¹)) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) < ‖batchSpectrumEst 2 1 (welchWindow 2
        witnessWelchTaper) witnessStatProcess 2 0 ω - expectedSegmentSpectrum
        counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖} ≤ 1 / 2 ∧
      counterexampleMeasure.real {ω | (a₁ / Real.sqrt 2) * Real.exp 2 * max 1 ((Real.log
        ((1 / 2 : ℝ)⁻¹)) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) < ‖knownMeanSpectrumEst 2 1 (welchWindow 2
        witnessWelchTaper) counterexampleMeasure witnessStatProcess 2 0 ω -
        expectedSegmentSpectrum counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
        witnessStatProcess 0‖} ≤ 1 / 2) ∧
    (∃ a₀ : ℝ, 0 < a₀ ∧ (∀ q : ℝ≥0, 1 ≤ q → 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1ZeroMean counterexampleMeasure witnessFutureExtra witnessZeroMeanRealVec (2 * q)) ^
        3 * constC2ZeroMean counterexampleMeasure witnessFutureExtra witnessZeroMeanRealVec 2 1
        (2 * q)) ≤ a₀ * (q : ℝ) ^ (2 : ℝ)) ∧
      counterexampleMeasure.real {ω | (a₀ / Real.sqrt 2) * Real.exp 2 * max 1 ((Real.log
        ((1 / 2 : ℝ)⁻¹)) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) < ‖knownMeanSpectrumEst 2 1 (welchWindow 2
        witnessWelchTaper) counterexampleMeasure witnessZeroMeanRealVec 2 0 ω -
        expectedSegmentSpectrum counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
        witnessZeroMeanRealVec 0‖} ≤ 1 / 2) ∧
    ‖powerSpectralDensity counterexampleMeasure witnessStatProcess 0 - expectedSegmentSpectrum
      counterexampleMeasure 2 2 (bartlettWindow 2) witnessStatProcess 0‖ ≤ 2 * momentBound
      counterexampleMeasure witnessStatProcess 2 * (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 k.natAbs else 0) +
      (2 * momentBound counterexampleMeasure witnessStatProcess 2 / 2) * ∑ k ∈ Finset.Ioo (-(2 : ℤ))
      (2 : ℤ), (k.natAbs : ℝ) * mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess
      2 k.natAbs ∧
    ‖(Matrix.toEuclideanLin (powerSpectralDensity counterexampleMeasure witnessStatProcess 0 -
      expectedSegmentSpectrum counterexampleMeasure 2 2 (bartlettWindow 2) witnessStatProcess
      0)).toContinuousLinearMap‖ ≤ 2 * momentBound counterexampleMeasure witnessStatProcess 2 *
      (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then mixingCoeff counterexampleMeasure witnessFuture
      witnessStatProcess 2 k.natAbs else 0) + (2 * momentBound counterexampleMeasure
      witnessStatProcess 2 / 2) * ∑ k ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ), (k.natAbs : ℝ) *
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 k.natAbs ∧
    ‖powerSpectralDensity counterexampleMeasure witnessStatProcess 0 - expectedSegmentSpectrum
      counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper) witnessStatProcess 0‖ ≤ 2 *
      momentBound counterexampleMeasure witnessStatProcess 2 * (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 k.natAbs else 0) + 2 *
      momentBound counterexampleMeasure witnessStatProcess 2 * ∑ k ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ),
      mixingCoeff counterexampleMeasure witnessFuture witnessStatProcess 2 k.natAbs * (1 - ∑ i ∈
      Finset.Ico k.natAbs 2, (if h1 : i - k.natAbs < 2 then witnessWelchTaper ⟨i - k.natAbs, h1⟩
      else 0) * (if h2 : i < 2 then witnessWelchTaper ⟨i, h2⟩ else 0) / ‖witnessWelchTaper‖ ^ 2) ∧
    ‖(Matrix.toEuclideanLin (powerSpectralDensity counterexampleMeasure witnessStatProcess 0 -
      expectedSegmentSpectrum counterexampleMeasure 2 1 (welchWindow 2 witnessWelchTaper)
      witnessStatProcess 0)).toContinuousLinearMap‖ ≤ 2 * momentBound counterexampleMeasure
      witnessStatProcess 2 * (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then mixingCoeff counterexampleMeasure
      witnessFuture witnessStatProcess 2 k.natAbs else 0) + 2 * momentBound counterexampleMeasure
      witnessStatProcess 2 * ∑ k ∈ Finset.Ioo (-(2 : ℤ)) (2 : ℤ), mixingCoeff counterexampleMeasure
      witnessFuture witnessStatProcess 2 k.natAbs * (1 - ∑ i ∈ Finset.Ico k.natAbs 2, (if h1 :
      i - k.natAbs < 2 then witnessWelchTaper ⟨i - k.natAbs, h1⟩ else 0) * (if h2 : i < 2 then
      witnessWelchTaper ⟨i, h2⟩ else 0) / ‖witnessWelchTaper‖ ^ 2) := by
  have hnw := nonvacuity_estimators_and_bias
  have hmix_z := isDiscreteLMixing_witnessZeroMeanRealVec
  have hstat_z := isSecondOrderStationary_witnessZeroMeanRealVec
  have hpm_z : processMean counterexampleMeasure witnessZeroMeanRealVec = 0 := by
    rw [processMean_def]; exact integral_witnessZeroMeanRealVec_zero 0
  have hne_z : witnessZeroMeanRealVec 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) ↦ f (fun _ ↦ true) 0) h
    simp [witnessZeroMeanRealVec_def, counterexampleEps_def] at h0
  have hcb := corollary_known_mean_batch hnw.1 hnw.2.1 hnw.2.2.2.1 (k := 2) (q := 2)
    (by norm_num) (by norm_num) 0
  have hco := corollary_known_mean_online hnw.1 hnw.2.1 hnw.2.2.2.1 (k := 2) (q := 2)
    (by norm_num) (by norm_num) 0
  have hcb0 := corollary_known_mean_batch_zeroMean hmix_z hstat_z hpm_z hnw.2.2.2.1 (k := 2)
    (q := 2) (by norm_num) (by norm_num) 0
  have hco0 := corollary_known_mean_online_zeroMean hmix_z hstat_z hpm_z hnw.2.2.2.1 (k := 2)
    (q := 2) (by norm_num) (by norm_num) 0
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hcb hco hcb0 hco0
  have hb := witness_extra_bounds
  have hps := fun (q : ℝ≥0) (hq : 1 ≤ q) ↦ (poly_bound_of_moments_mixing witnessFutureExtra
    witnessStatProcess hb.2.2.1 hb.2.2.2.1 hq).1
  have hpz := fun (q : ℝ≥0) (hq : 1 ≤ q) ↦ (poly_bound_of_moments_mixing witnessFutureExtra
    witnessZeroMeanRealVec hb.2.2.2.2.1 hb.2.2.2.2.2 hq).2.2
  refine ⟨hne_z, hstat_z, hpm_z, hmix_z, hnw.2.2.1, hnw.2.2.2.1, hnw.2.2.2.2.1,
    lemma_L_mixing_constant_collection_zeroMean hmix_z hstat_z hpm_z hnw.2.2.2.1 (q := 2)
      (by norm_num) 0, hcb, hco, hcb0, hco0, ⟨300000, by norm_num, hps,
    theorem_highProb_of_theorem_main_batch hb.1 hnw.2.1 hnw.2.2.2.1 (k := 2) (by norm_num) 0
      (a₁ := 300000) (r := 2) (by norm_num) hps (ν := 1 / 2) (by norm_num) (by norm_num),
    theorem_highProb_of_corollary_known_mean hb.1 hnw.2.1 hnw.2.2.2.1 (k := 2) (by norm_num) 0
      (a₁ := 300000) (r := 2) (by norm_num) (fun q hq ↦ (poly_bound_of_moments_mixing
        witnessFutureExtra witnessStatProcess hb.2.2.1 hb.2.2.2.1 hq).2.1) (ν := 1 / 2)
      (by norm_num) (by norm_num)⟩, ⟨300000, by norm_num, hpz,
    theorem_highProb_of_corollary_known_mean_zeroMean hb.2.1 hstat_z hpm_z hnw.2.2.2.1 (k := 2)
      (by norm_num) 0 (a₁ := 300000) (r := 2) (by norm_num) hpz (ν := 1 / 2) (by norm_num)
      (by norm_num)⟩, proposition_bias_bartlett_m2 hnw.1 hnw.2.1 (M := 2) (by norm_num) 0,
    proposition_bias_bartlett_m2_opNorm hnw.1 hnw.2.1 (M := 2) (by norm_num) 0,
    proposition_bias_welch_m2 hnw.1 hnw.2.1 (K := 1) witnessWelchTaper hnw.2.2.2.2.2.1 0,
    proposition_bias_welch_m2_opNorm hnw.1 hnw.2.1 (K := 1) witnessWelchTaper hnw.2.2.2.2.2.1 0⟩

/-- Unconditional joint-hypothesis non-vacuity witness (`n = 2`, `m = 2`, $\sigma = 1 > 0$,
$h[0] = I_2$, $h[1] = \frac{1}{2} I_2$) instantiating `proposition_comparison(_exists)`. -/
theorem nonvacuity_proposition_comparison :
    (0 : ℝ) < 1 ∧ witnessSubgProcess 0 ≠ 0 ∧ matOpNorm (witnessSubgFilter 0) ≠ 0 ∧
    matOpNorm (witnessSubgFilter 1) ≠ 0 ∧
    Summable (fun l : ℕ ↦ matOpNorm (witnessSubgFilter l) * ((l : ℝ) + 1)) ∧
    (IsDiscreteLMixing witnessSubgMeasure (subgaussianPast witnessSubgInnov)
      (subgaussianFuture witnessSubgInnov) witnessSubgProcess ∧
    (∀ q : ℝ≥0, 1 ≤ q → momentBound witnessSubgMeasure witnessSubgProcess q ≤
      8 * (2 : ℝ) * 1 * Real.sqrt q * ∑' l : ℕ, matOpNorm (witnessSubgFilter l)) ∧
    (∀ q : ℝ≥0, 1 ≤ q → mixingSum witnessSubgMeasure (subgaussianFuture witnessSubgInnov)
      witnessSubgProcess q ≤ 8 * (2 : ℝ) * 1 * Real.sqrt q *
      ∑' l : ℕ, matOpNorm (witnessSubgFilter l) * ((l : ℝ) + 1))) ∧
    (∃ ℱ 𝒢 : ℕ → MeasurableSpace ((ℤ × Fin 2) → Bool),
      IsDiscreteLMixing witnessSubgMeasure ℱ 𝒢 witnessSubgProcess ∧
      (∀ q : ℝ≥0, 1 ≤ q → momentBound witnessSubgMeasure witnessSubgProcess q ≤
        8 * (2 : ℝ) * 1 * Real.sqrt q * ∑' l : ℕ, matOpNorm (witnessSubgFilter l)) ∧
      (∀ q : ℝ≥0, 1 ≤ q → mixingSum witnessSubgMeasure 𝒢 witnessSubgProcess q ≤ 8 * (2 : ℝ) * 1 *
        Real.sqrt q * ∑' l : ℕ, matOpNorm (witnessSubgFilter l) * ((l : ℝ) + 1))) := by
  have hne : witnessSubgProcess 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : ((ℤ × Fin 2) → Bool) → EuclideanSpace ℝ (Fin 2) ↦
      f (fun _ ↦ true) 0) h
    simp [witnessSubgProcess_def, witnessSubgInnov_def] at h0; norm_num at h0
  refine ⟨by norm_num, hne, witnessSubgFilter_opNorm_ne_zero.1, witnessSubgFilter_opNorm_ne_zero.2,
    summable_witnessSubgFilter, proposition_comparison measurable_witnessSubgInnov
      iIndepFun_witnessSubgInnov (by norm_num) hasSubgaussianMGF_witnessSubgInnov
      witnessSubgFilter_causal summable_witnessSubgFilter witnessSubgProcess_eq_tsum,
    proposition_comparison_exists measurable_witnessSubgInnov iIndepFun_witnessSubgInnov
      (by norm_num) hasSubgaussianMGF_witnessSubgInnov witnessSubgFilter_causal
      summable_witnessSubgFilter witnessSubgProcess_eq_tsum⟩

/-- Unconditional joint-hypothesis non-vacuity witness instantiating Section 2.3 and Section 4
continuous-time $L$-mixing results (`isContinuousLMixing_stepProcess_iff`,
`contMixingSum_stepProcess_bounds`, `lemma_innerProd`, `lemma_support_innerProd`,
`lemma_integral`, and `lemma_integral_stepProcess_bound`) on the nonzero $1$-dependent
$\mathbb{C}^2$ process `witnessZeroMeanVec` over `counterexampleMeasure`. -/
theorem nonvacuity_continuous_lmixing :
    witnessZeroMeanVec 0 ≠ 0 ∧
    IsContinuousLMixing counterexampleMeasure (stepPast witnessPast) (stepFuture witnessFuture)
      (stepProcess witnessZeroMeanVec) ∧
    IsProgStronglyMeasurable (stepPast witnessPast) (stepProcess witnessZeroMeanVec) ∧
    (mixingSum counterexampleMeasure witnessFuture witnessZeroMeanVec 4 ≤
      contMixingSum counterexampleMeasure (stepFuture witnessFuture)
        (stepProcess witnessZeroMeanVec) 4 ∧
      contMixingSum counterexampleMeasure (stepFuture witnessFuture)
        (stepProcess witnessZeroMeanVec) 4 ≤
        2 * mixingSum counterexampleMeasure witnessFuture witnessZeroMeanVec 4) ∧
    ‖∫ ω, inner ℂ (stepProcess witnessZeroMeanVec (3 / 2) ω)
        (stepProcess witnessZeroMeanVec (1 / 2) ω) ∂counterexampleMeasure‖ ≤
      2 * contMixingCoeff counterexampleMeasure (stepFuture witnessFuture)
        (stepProcess witnessZeroMeanVec) 2 (3 / 2 - 1 / 2) *
        (eLpNorm (stepProcess witnessZeroMeanVec (1 / 2)) 2 counterexampleMeasure).toReal ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 2, (t ^ 2 / 4 : ℝ) ≤ ((1 / 2 : ℝ) * ∫ _s in (0 : ℝ)..t, (1 : ℝ)) ^ 2) ∧
    (eLpNorm (fun ω ↦ ∫ t in (0 : ℝ)..(2 : ℝ),
        (if t < 1 then (1 : ℂ) else Complex.I) • stepProcess witnessZeroMeanVec t ω)
      ((2 * 2 : ℝ≥0) : ℝ≥0∞) counterexampleMeasure).toReal ≤
      2 * Real.sqrt ((2 * (2 : ℝ) - 1) *
        contMomentBound counterexampleMeasure (stepProcess witnessZeroMeanVec) (2 * 2) *
        contMixingSum counterexampleMeasure (stepFuture witnessFuture)
          (stepProcess witnessZeroMeanVec) (2 * 2) *
        ∫ t in (0 : ℝ)..(2 : ℝ), ‖if t < 1 then (1 : ℂ) else Complex.I‖ ^ 2) ∧
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range 2,
        (if k = 0 then (1 : ℂ) else Complex.I) • witnessZeroMeanVec k ω)
      ((2 * 2 : ℝ≥0) : ℝ≥0∞) counterexampleMeasure).toReal ≤
      2 * Real.sqrt (2 * (2 * (2 : ℝ) - 1) *
        momentBound counterexampleMeasure witnessZeroMeanVec (2 * 2) *
        mixingSum counterexampleMeasure witnessFuture witnessZeroMeanVec (2 * 2) *
        ∑ k ∈ Finset.range 2, ‖if k = 0 then (1 : ℂ) else Complex.I‖ ^ 2) := by
  have hnw := nonvacuity_theorem_L_mixing_sum
  have hmix := hnw.1
  have hzero := hnw.2.1
  have hcmix := isContinuousLMixing_stepProcess_iff.mpr hmix
  have hprog := isProgStronglyMeasurable_stepProcess hmix
  have hczero : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, stepProcess witnessZeroMeanVec t ω ∂counterexampleMeasure = 0 := fun t _ ↦ by
    simpa only [stepProcess_def] using hzero (Int.toNat ⌊t⌋)
  have hz_meas : StronglyMeasurable[stepPast witnessPast (1 / 2)]
      (stepProcess witnessZeroMeanVec (1 / 2)) := hcmix.stronglyMeasurable (by norm_num)
  have hz_mem : MemLp (stepProcess witnessZeroMeanVec (1 / 2)) (2 : ℝ≥0) counterexampleMeasure :=
    hcmix.memLp (by norm_num) (by norm_num)
  have hconj : (2 : ℝ≥0).HolderConjugate 2 := by
    rw [NNReal.holderConjugate_iff]; refine ⟨by norm_num, by norm_num⟩
  have hinner := lemma_innerProd (𝕜 := ℂ) hcmix hczero (s := 1 / 2) (t := 3 / 2)
    (by norm_num) (by norm_num) hz_meas hconj hz_mem
  have hbounds := contMixingSum_stepProcess_bounds hmix (q := 4) (by norm_num)
  let g0 : ℝ → ℝ := fun t ↦ (t ^ 2 / 4 : ℝ)
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Set.Icc 0 2)) :=
    ((continuous_id.pow 2).div_const 4).aestronglyMeasurable
  have hgle : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      g0 t ≤ ∫ s in (0 : ℝ)..t, g0 s ^ (1 - 1 / (2 : ℝ)) * (1 : ℝ) := fun t ht ↦ by
    have hfun : Set.EqOn (fun s ↦ g0 s ^ (1 - 1 / (2 : ℝ)) * (1 : ℝ)) (fun s ↦ s / 2)
        (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      dsimp only [g0]
      rw [mul_one, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.1,
        show (Real.sqrt 4 : ℝ) = 2 by rw [show (4 : ℝ) =
          2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_div,
      integral_id, zero_pow two_ne_zero, sub_zero]
    exact le_of_eq (by dsimp [g0]; ring)
  have hsupp := lemma_support_innerProd (g := g0) (k := fun _ ↦ (1 : ℝ)) (T := 2) (m := 2)
    (by norm_num) (by norm_num) hg0_meas (fun _ _ ↦ by dsimp [g0]; positivity)
    ⟨1, fun _ ht ↦ by dsimp [g0]; nlinarith [ht.1, ht.2]⟩
    (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (fun _ _ ↦ zero_le_one) hgle
  have hf_meas : Measurable (fun t : ℝ ↦ if t < 1 then (1 : ℂ) else Complex.I) :=
    measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hf_mem : MemLp (fun t : ℝ ↦ if t < 1 then (1 : ℂ) else Complex.I) 2
      (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
    MemLp.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by split_ifs <;> simp)
  have hint := lemma_integral hcmix hczero hprog (T := 2) (by norm_num) hf_mem (q :=
    2) (by norm_num)
  have hstep := lemma_integral_stepProcess_bound hmix hzero (fun k ↦ if k = 0 then 1 else Complex.I)
    2 (q := 2) (by norm_num)
  simp only [NNReal.coe_ofNat] at hinner hbounds hint hstep ⊢
  refine ⟨hnw.2.2.1, hcmix, hprog, hbounds, hinner, fun t ht ↦ ?_, hint, hstep⟩
  have ht' := hsupp t ht
  dsimp only [g0] at ht'
  rwa [show ((1 / 2 : ℝ) * ∫ _s in (0 : ℝ)..t, (1 : ℝ)) ^ (2 : ℝ) =
      ((1 / 2 : ℝ) * ∫ _s in (0 : ℝ)..t, (1 : ℝ)) ^ (2 : ℕ) from by
    exact Real.rpow_two _] at ht'
end Papers.arxiv_2504_00217
