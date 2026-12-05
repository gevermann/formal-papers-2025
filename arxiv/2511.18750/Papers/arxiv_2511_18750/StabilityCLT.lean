module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BanditProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Stability Implies Asymptotic Normality (Lemma 1 and MDS Variance Stabilization)

This module formalizes Section 3 (`sec-stab-mab`, `main.tex:450-541`) of `arXiv:2511.18750v1`:

* The martingale difference decomposition `banditMDS`, `sum_banditMDS_eq_tapeSum_sub`, and
  `eq_stab_mds_decomp` (`eq:stab-mds-decomp`, `main.tex:513-522`).
* The conditional mean-zero property `condExp_banditMDS_eq_zero` and conditional variance
  stabilization identity `condExp_sq_banditMDS_eq` / `sum_condExp_sq_banditMDS`
  (`eqn-condvar-mds`, `main.tex:529-536`).
* General positive-variance joint random-index central limit theorems
  `tendstoInDistribution_empMean_div_sqrt_nStar` and
  `tendstoInDistribution_empMean_of_stable_general`, together with the unit-variance sub-Gaussian
  specialization `lemma_stab_norm` (`lemma-stab-norm`, `eqn-stab-norm`, `main.tex:467-477`).

## Main declarations

* `Papers.«arxiv-2511.18750».banditMDS`: per-round arm-`a` martingale difference term.
* `Papers.«arxiv-2511.18750».eq_stab_mds_decomp`: standardized estimation error decomposition
  (`eq:stab-mds-decomp`).
* `Papers.«arxiv-2511.18750».condExp_banditMDS_eq_zero`,
  `Papers.«arxiv-2511.18750».sum_condExp_sq_banditMDS`: conditional zero mean and conditional
  variance stabilization (`eqn-condvar-mds`).
* `Papers.«arxiv-2511.18750».tendstoInDistribution_empMean_div_sqrt_nStar`,
  `Papers.«arxiv-2511.18750».tendstoInDistribution_empMean_of_stable_general`,
  `Papers.«arxiv-2511.18750».lemma_stab_norm`: asymptotic normality under Lai--Wei stability
  (`lemma-stab-norm`).

## Source correspondence

* `eq:stab-mds-decomp` (`main.tex:513-522`): `banditMDS`, `sum_banditMDS_eq_tapeSum_sub`,
  `eq_stab_mds_decomp`
* `eqn-condvar-mds` (`main.tex:529-536`): `condExp_banditMDS_eq_zero`, `condExp_sq_banditMDS_eq`,
  `sum_condExp_sq_banditMDS`
* `lemma-stab-norm`, `eqn-stab-norm` (`main.tex:467-477`): `lemma_stab_norm`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section MartingaleDecomposition

variable {K : ℕ} {Ω : Type*}

/-- Martingale difference increment `(X_t - μ_a) · I{A_t = a}` at round `t` for arm `a`
(`eq:stab-mds-decomp`, `main.tex:513-522`). -/
def banditMDS (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (μ : Fin K → ℝ)
    (a : Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  if act t ω = a then obsReward tape act t ω - μ a else 0

theorem banditMDS_def (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (μ : Fin K → ℝ)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    banditMDS tape act μ a t ω =
      if act t ω = a then obsReward tape act t ω - μ a else 0 := by rfl

@[simp]
theorem banditMDS_apply (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (μ : Fin K → ℝ)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    banditMDS tape act μ a t ω =
      if act t ω = a then obsReward tape act t ω - μ a else 0 := by rfl

/-- Partial sum of the martingale difference increments equals the centered tape sum up to
`pullCount act a T ω`. -/
theorem sum_banditMDS_eq_tapeSum_sub (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (μ : Fin K → ℝ) (a : Fin K) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, banditMDS tape act μ a t ω =
      tapeSum tape a (pullCount act a T ω) ω - (pullCount act a T ω : ℝ) * μ a := by
  classical
  have hsplit : ∑ t ∈ Finset.range T, banditMDS tape act μ a t ω =
      (∑ t ∈ Finset.range T, if act t ω = a then obsReward tape act t ω else 0) -
        ∑ t ∈ Finset.range T, if act t ω = a then μ a else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : act t ω = a <;> simp [h]
  rw [hsplit, sum_obsReward_eq_tapeSum]
  congr 1
  simp [pullCount_def, Finset.sum_ite]

/-- Martingale difference decomposition of the standardized sample-mean error (`eq:stab-mds-decomp`,
`main.tex:513-522`). -/
theorem eq_stab_mds_decomp (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (μ : Fin K → ℝ)
    (a : Fin K) (T : ℕ) (ω : Ω) (hpull : 0 < pullCount act a T ω) {nStar : ℝ}
    (hnStar : 0 < nStar) :
    √(pullCount act a T ω : ℝ) * (empMean tape act a T ω - μ a) =
      √(nStar / (pullCount act a T ω : ℝ)) *
        ((√nStar)⁻¹ * ∑ t ∈ Finset.range T, banditMDS tape act μ a t ω) := by
  have hn_pos : (0 : ℝ) < (pullCount act a T ω : ℝ) := Nat.cast_pos.mpr hpull
  have hsqrt_n : √(pullCount act a T ω : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqrt_star : √nStar ≠ 0 := (Real.sqrt_pos.mpr hnStar).ne'
  have hsq : √(pullCount act a T ω : ℝ) ^ 2 = (pullCount act a T ω : ℝ) :=
    Real.sq_sqrt hn_pos.le
  rw [sum_banditMDS_eq_tapeSum_sub, empMean_def, tapeMean_of_pos _ _ hpull,
    Real.sqrt_div hnStar.le]
  calc √(pullCount act a T ω : ℝ) *
        ((pullCount act a T ω : ℝ)⁻¹ * tapeSum tape a (pullCount act a T ω) ω - μ a)
      = (√(pullCount act a T ω : ℝ))⁻¹ *
          (tapeSum tape a (pullCount act a T ω) ω - (pullCount act a T ω : ℝ) * μ a) := by
          field_simp [hn_pos.ne', hsqrt_n]; rw [hsq]
    _ = (√nStar / √(pullCount act a T ω : ℝ)) *
          ((√nStar)⁻¹ *
            (tapeSum tape a (pullCount act a T ω) ω - (pullCount act a T ω : ℝ) * μ a)) := by
          field_simp [hsqrt_n, hsqrt_star]

end MartingaleDecomposition

section ConditionalVariance

variable {K : ℕ} {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]

private theorem measurable_banditMDS
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (μ : Fin K → ℝ) (a : Fin K) (t : ℕ) :
    Measurable[mΩ] (banditMDS tape act μ a t) := by
  have hact_top : ∀ s, Measurable[mΩ] (act s) := fun s ↦
    (hcausal s).mono (histFiltration_le _ _ _ s) le_rfl
  exact Measurable.ite ((measurableSet_singleton a).preimage (hact_top t))
    ((measurable_obsReward htape t fun s _ ↦ hact_top s).sub measurable_const) measurable_const

private theorem integrable_banditMDS_pow_or_id {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_memLp : ∀ b j, MemLp (tape b j) 2 P) (μ : Fin K → ℝ) (a : Fin K) (t : ℕ) :
    Integrable (fun ω ↦ (banditMDS tape act μ a t ω) ^ 2) P := by
  classical
  refine Integrable.mono' (integrable_finsetSum (Finset.range (t + 1)) fun j _ ↦
      ((htape_memLp a j).sub (memLp_const (μ a))).integrable_sq)
    ((measurable_banditMDS htape hcausal μ a t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), banditMDS_def]
  by_cases ha : act t ω = a
  · simp only [ha, ↓reduceIte, obsReward_def]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (tape a j ω - μ a))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le act a t ω)))
  · simp only [ha, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private theorem integrable_banditMDS {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_int : ∀ b j, Integrable (tape b j) P) (μ : Fin K → ℝ) (a : Fin K) (t : ℕ) :
    Integrable (banditMDS tape act μ a t) P := by
  classical
  refine Integrable.mono' (integrable_finsetSum (Finset.range (t + 1)) fun j _ ↦
      ((htape_int a j).sub (integrable_const (μ a))).norm)
    (measurable_banditMDS htape hcausal μ a t).aestronglyMeasurable ?_
  filter_upwards with ω
  simp only [Real.norm_eq_abs, banditMDS_def]
  by_cases ha : act t ω = a
  · simp only [ha, ↓reduceIte, obsReward_def]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (tape a j ω - μ a))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le act a t ω)))
  · simp only [ha, ↓reduceIte, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _

private lemma setIntegral_inter_act_partition {P : Measure Ω}
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    {t : ℕ} {B : Set Ω}
    (hB : MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] B)
    (a : Fin K) {f : Ω → ℝ} (hf : Integrable f P)
    (hzero : ∀ ω, act t ω ≠ a → f ω = 0) :
    ∫ ω in B, f ω ∂P =
      ∑ k ∈ Finset.range (t + 1),
        ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, f ω ∂P := by
  have hm := histFiltration_le (mΩ := mΩ) tie act (obsReward tape act) t
  have hact_top : ∀ s, Measurable[mΩ] (act s) := fun s ↦
    (hcausal s).mono (histFiltration_le _ _ _ s) le_rfl
  let E : ℕ → Set Ω := fun k ↦ B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}
  have hE_meas : ∀ k, MeasurableSet[mΩ] (E k) := fun k ↦
    ((hm B hB).inter ((measurableSet_singleton a).preimage (hact_top t))).inter
      ((measurableSet_singleton k).preimage (measurable_pullCount act t (fun s _ ↦ hact_top s) a))
  have h_part : B ∩ {ω | act t ω = a} = ⋃ k ∈ Finset.range (t + 1), E k := by
    ext ω; simp only [E, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hBω, hact⟩ ↦ ⟨_, Nat.lt_succ_of_le (pullCount_le act a t ω), ⟨hBω, hact⟩, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have h_disj : Pairwise (fun j k ↦ Disjoint (E j) (E k)) := fun j k hjk ↦
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hjk (h1.symm.trans h2)
  have hsplit := integral_inter_add_sdiff
    ((measurableSet_singleton a).preimage (hact_top t)) hf.integrableOn (s := B)
  have hdiff_zero : ∫ ω in B \ act t ⁻¹' {a}, f ω ∂P = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hzero ω hω.2
  rw [hdiff_zero, add_zero] at hsplit
  have hlhs : ∫ ω in B ∩ {ω | act t ω = a}, f ω ∂P =
      ∫ ω in ⋃ k ∈ Finset.range (t + 1), E k, f ω ∂P := by rw [h_part]
  rw [← hsplit]; change ∫ ω in B ∩ {ω | act t ω = a}, f ω ∂P = _; rw [hlhs]
  exact integral_biUnion_finset (Finset.range (t + 1)) (fun k _ ↦ hE_meas k)
    (fun j _ k _ hjk ↦ h_disj hjk) (fun k _ ↦ hf.integrableOn)

/-- Zero conditional expectation of `banditMDS` given `histFiltration t`. -/
theorem condExp_banditMDS_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (htape_int : ∀ b j, Integrable (tape b j) P) {μ : Fin K → ℝ}
    (hmean : ∀ b j, ∫ ω, tape b j ω ∂P = μ b) (a : Fin K) (t : ℕ) :
    P[banditMDS tape act μ a t | histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      =ᵐ[P] 0 := by
  let ℱ := histFiltration (mΩ := mΩ) tie act (obsReward tape act)
  have hm : ℱ t ≤ mΩ := histFiltration_le tie act (obsReward tape act) t
  have hact_top : ∀ s, Measurable[mΩ] (act s) := fun s ↦
    (hcausal s).mono (histFiltration_le _ _ _ s) le_rfl
  have hint := integrable_banditMDS htape hcausal htape_int μ a t
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun s _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
    (@stronglyMeasurable_zero Ω ℝ (ℱ t) _ _).aestronglyMeasurable).symm
  intro B hB _
  simp only [Pi.zero_apply, integral_zero]
  rw [setIntegral_inter_act_partition hcausal hB a hint fun ω hne ↦ by simp [hne]]
  symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hE_meas : MeasurableSet[mΩ]
      (B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}) :=
    ((hm B hB).inter ((measurableSet_singleton a).preimage (hact_top t))).inter
      ((measurableSet_singleton k).preimage (measurable_pullCount act t (fun s _ ↦ hact_top s) a))
  have hcongr : ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k},
      banditMDS tape act μ a t ω ∂P =
      ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, (tape a k ω - μ a) ∂P :=
    setIntegral_congr_fun hE_meas fun ω ⟨⟨_, hact⟩, hpc⟩ ↦ by
      simp only [Set.mem_ofPred_eq] at hact hpc; simp [obsReward_def, hact, hpc]
  rw [hcongr, setIntegral_comp_tape_of_mem_histFiltration htie htape hcausal htape_indep htie_indep
    hB a k (f := fun x ↦ x - μ a) (measurable_id.sub_const _)
    ((htape_int a k).sub (integrable_const _))]
  have hzero : ∫ ω, (tape a k ω - μ a) ∂P = 0 := by
    rw [integral_sub (htape_int a k) (integrable_const _), integral_const, probReal_univ,
      one_smul, hmean a k, sub_self]
  rw [hzero, mul_zero]

/-- Conditional second moment of normalized `banditMDS` (`eqn-condvar-mds`, `main.tex:529-536`). -/
theorem condExp_sq_banditMDS_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (htape_memLp : ∀ b j, MemLp (tape b j) 2 P) {μ σ : Fin K → ℝ}
    (hmean : ∀ b j, ∫ ω, tape b j ω ∂P = μ b)
    (hvar : ∀ b j, variance (tape b j) P = σ b ^ 2)
    {nStar : ℝ} (hnStar : 0 < nStar) (a : Fin K) (t : ℕ) :
    P[fun ω ↦ ((√nStar)⁻¹ * banditMDS tape act μ a t ω) ^ 2 |
        histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      =ᵐ[P] fun ω ↦ if act t ω = a then σ a ^ 2 / nStar else 0 := by
  classical
  let ℱ := histFiltration (mΩ := mΩ) tie act (obsReward tape act)
  have hm : ℱ t ≤ mΩ := histFiltration_le tie act (obsReward tape act) t
  have hact_top : ∀ s, Measurable[mΩ] (act s) := fun s ↦
    (hcausal s).mono (histFiltration_le _ _ _ s) le_rfl
  have hsq_int := integrable_banditMDS_pow_or_id htape hcausal htape_memLp μ a t
  have hf_int : Integrable (fun ω ↦ ((√nStar)⁻¹ * banditMDS tape act μ a t ω) ^ 2) P := by
    have heq : (fun ω ↦ ((√nStar)⁻¹ * banditMDS tape act μ a t ω) ^ 2) =
        fun ω ↦ nStar⁻¹ * (banditMDS tape act μ a t ω) ^ 2 := by
      ext ω; rw [mul_pow, inv_pow, Real.sq_sqrt hnStar.le]
    exact heq ▸ hsq_int.const_mul _
  let g : Ω → ℝ := fun ω ↦ if act t ω = a then σ a ^ 2 / nStar else 0
  have hg_meas : StronglyMeasurable[ℱ t] g :=
    (@stronglyMeasurable_const Ω ℝ (ℱ t) _ (σ a ^ 2 / nStar)).ite
      ((measurableSet_singleton a).preimage (hcausal t)) (@stronglyMeasurable_zero Ω ℝ (ℱ t) _ _)
  have hg_int : Integrable g P := by
    refine Integrable.of_bound (hg_meas.mono hm).aestronglyMeasurable |σ a ^ 2 / nStar| ?_
    filter_upwards with ω; simp only [g, Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro B hB _
  rw [setIntegral_inter_act_partition hcausal hB a hg_int fun ω hne ↦ by simp [g, hne],
    setIntegral_inter_act_partition hcausal hB a hf_int fun ω hne ↦ by simp [hne]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hE_meas : MeasurableSet[mΩ]
      (B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}) :=
    ((hm B hB).inter ((measurableSet_singleton a).preimage (hact_top t))).inter
      ((measurableSet_singleton k).preimage (measurable_pullCount act t (fun s _ ↦ hact_top s) a))
  have hg_Ek : ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, g ω ∂P =
      P.real (B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}) * (σ a ^ 2 / nStar) := by
    have hcongr : ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, g ω ∂P =
        ∫ _ in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, (σ a ^ 2 / nStar) ∂P := by
      refine setIntegral_congr_fun hE_meas fun ω hω ↦ ?_
      have hact : act t ω = a := hω.1.2
      simp only [g, hact, ↓reduceIte]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have hf_Ek : ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k},
      ((√nStar)⁻¹ * banditMDS tape act μ a t ω) ^ 2 ∂P =
      ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k},
        ((√nStar)⁻¹ * (tape a k ω - μ a)) ^ 2 ∂P :=
    setIntegral_congr_fun hE_meas fun ω ⟨⟨_, hact⟩, hpc⟩ ↦ by
      simp only [Set.mem_ofPred_eq] at hact hpc; simp [obsReward_def, hact, hpc]
  have hpow : (fun ω ↦ ((√nStar)⁻¹ * (tape a k ω - μ a)) ^ 2) =
      fun ω ↦ nStar⁻¹ * (tape a k ω - μ a) ^ 2 := by
    ext ω; rw [mul_pow, inv_pow, Real.sq_sqrt hnStar.le]
  have hfact := setIntegral_comp_tape_of_mem_histFiltration htie htape hcausal htape_indep
    htie_indep hB a k (f := fun x ↦ ((√nStar)⁻¹ * (x - μ a)) ^ 2)
    (((measurable_id.sub_const _).const_mul _).pow_const 2)
    (hpow ▸ (((htape_memLp a k).sub (memLp_const (μ a))).integrable_sq).const_mul nStar⁻¹)
  rw [hg_Ek, hf_Ek, hfact]; congr 1
  have hvar_eq : ∫ ω, (tape a k ω - μ a) ^ 2 ∂P = σ a ^ 2 := by
    rw [← hmean a k, ← variance_eq_integral (htape_memLp a k).aemeasurable, hvar a k]
  rw [hpow, integral_const_mul, hvar_eq, div_eq_inv_mul]

/-- Sum of conditional variances of the normalized MDS equals `σ a ^ 2 * n_{a,T} / n*`
(`eqn-condvar-mds`, `main.tex:529-536`). -/
theorem sum_condExp_sq_banditMDS {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (htape_memLp : ∀ b j, MemLp (tape b j) 2 P) {μ σ : Fin K → ℝ}
    (hmean : ∀ b j, ∫ ω, tape b j ω ∂P = μ b)
    (hvar : ∀ b j, variance (tape b j) P = σ b ^ 2)
    {nStar : ℝ} (hnStar : 0 < nStar) (a : Fin K) (T : ℕ) :
    (fun ω ↦ ∑ t ∈ Finset.range T,
        P[fun ω' ↦ ((√nStar)⁻¹ * banditMDS tape act μ a t ω') ^ 2 |
          histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] ω)
      =ᵐ[P] fun ω ↦ σ a ^ 2 * (pullCount act a T ω : ℝ) / nStar := by
  classical
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T,
      P[fun ω' ↦ ((√nStar)⁻¹ * banditMDS tape act μ a t ω') ^ 2 |
          histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] ω =
        if act t ω = a then σ a ^ 2 / nStar else 0 :=
    (ae_ball_iff (Finset.range T).countable_toSet).mpr fun t _ ↦
      condExp_sq_banditMDS_eq htie htape hcausal htape_indep htie_indep htape_memLp
        hmean hvar hnStar a t
  filter_upwards [hae] with ω hω
  rw [Finset.sum_congr rfl fun t ht ↦ hω t ht]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  rw [pullCount_def]; ring

end ConditionalVariance

section JointStabilityCLT

variable {K : ℕ} {Ω : Type*}

private noncomputable def armNormSum (tape : Fin K → ℕ → Ω → ℝ) (μ σ : Fin K → ℝ)
    (m : Fin K → ℕ) (a : Fin K) (ω : Ω) : ℝ :=
  (√(m a : ℝ))⁻¹ * ∑ j ∈ Finset.range (m a), (tape a j ω - μ a) / σ a

private theorem aemeasurable_armNormSum [MeasurableSpace Ω] {P : Measure Ω}
    {tape : Fin K → ℕ → Ω → ℝ} (htape : ∀ b j, AEMeasurable (tape b j) P)
    (μ σ : Fin K → ℝ) (m : Fin K → ℕ) (a : Fin K) :
    AEMeasurable (armNormSum tape μ σ m a) P :=
  ((Finset.aemeasurable_fun_sum _ fun j _ ↦
    ((htape a j).sub_const _).div_const _)).const_mul _

private theorem iIndepFun_arm_blocks [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ}
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htape_aem : ∀ b j, AEMeasurable (tape b j) P) (m : Fin K → ℕ) :
    iIndepFun (fun (a : Fin K) (ω : Ω) (j : Fin (m a)) ↦ tape a j.1 ω) P := by
  let tape' : Fin K → ℕ → Ω → ℝ := fun b j ↦ (htape_aem b j).mk (tape b j)
  have htape'_meas : ∀ b j, Measurable (tape' b j) := fun b j ↦ (htape_aem b j).measurable_mk
  have htape'_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape' p.1 p.2) P :=
    htape_indep.congr fun p ↦ (htape_aem p.1 p.2).ae_eq_mk
  have hind_blocks' : iIndepFun (fun (a : Fin K) (ω : Ω) (j : Fin (m a)) ↦ tape' a j.1 ω) P := by
    rw [iIndepFun_iff_iIndep]
    let mArm : Fin K → MeasurableSpace Ω := fun a ↦
      ⨆ j : Fin (m a), MeasurableSpace.comap (tape' a j.1) inferInstance
    let π : Fin K → Set (Set Ω) := fun a ↦ {s : Set Ω | MeasurableSet[mArm a] s}
    have hπ_pi : ∀ a, IsPiSystem (π a) := fun a _ hs _ ht _ ↦
      @MeasurableSet.inter Ω (mArm a) _ _ hs ht
    have hm_le : ∀ a : Fin K, MeasurableSpace.comap
        (fun (ω : Ω) (j : Fin (m a)) ↦ tape' a j.1 ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
      fun a ↦ measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun j ↦ htape'_meas a j.1)
    have hgen : ∀ a : Fin K,
        MeasurableSpace.comap (fun (ω : Ω) (j : Fin (m a)) ↦ tape' a j.1 ω) inferInstance =
          mArm a := fun a ↦ le_antisymm
      (by rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom]
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨_, ⟨j, S, hS, rfl⟩, rfl⟩
          exact le_iSup (fun k : Fin (m a) ↦ MeasurableSpace.comap (tape' a k.1) inferInstance) j _
            ⟨S, hS, rfl⟩)
      (iSup_le fun j ↦ measurable_iff_comap_le.mp <|
        (measurable_pi_apply j).comp (comap_measurable fun ω (k : Fin (m a)) ↦ tape' a k.1 ω))
    have hind_sets : iIndepSets π P := by
      rw [iIndepSets_iff]; intro S f hf
      have hg : Function.Injective (fun q : (Σ a : Fin K, Fin (m a)) ↦ (q.1, q.2.1)) := by
        rintro ⟨a₁, ⟨j₁, h₁⟩⟩ ⟨a₂, ⟨j₂, h₂⟩⟩ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2⟩; subst h1; congr 1; exact Fin.ext h2
      have hind_sig : iIndep (fun q : (Σ a : Fin K, Fin (m a)) ↦
          MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance) P :=
        (htape'_indep.iIndep).precomp hg
      have hm_sig_le : ∀ q : (Σ a : Fin K, Fin (m a)),
          MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance ≤ ‹MeasurableSpace Ω› :=
        fun q ↦ measurable_iff_comap_le.mp (htape'_meas q.1 q.2.1)
      have h_eq : ∀ a : Fin K, mArm a = ⨆ q ∈ {q : Σ b : Fin K, Fin (m b) | q.1 = a},
          MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance := fun a ↦ le_antisymm
        (iSup_le fun j ↦ le_iSup₂ (f := fun q (_ : q ∈ {q : Σ b : Fin K, Fin (m b) | q.1 = a}) ↦
            MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance) ⟨a, j⟩ rfl)
        (iSup₂_le fun ⟨b, j⟩ hq ↦ by
          dsimp only [Set.mem_ofPred_eq] at hq; subst hq
          exact le_iSup (fun k : Fin (m b) ↦
            MeasurableSpace.comap (tape' b k.1) inferInstance) j)
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have hbi : (⋂ b ∈ insert a S, f b) = f a ∩ ⋂ b ∈ S, f b := by
          ext ω; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
            fun ⟨ha', hS'⟩ b hb ↦ hb.elim (fun hba ↦ hba ▸ ha') (hS' b)⟩
        rw [hbi, Finset.prod_insert ha]
        have hdisj : Disjoint {q : Σ b : Fin K, Fin (m b) | q.1 = a}
            {q : Σ b : Fin K, Fin (m b) | q.1 ∈ S} :=
          Set.disjoint_left.mpr fun ⟨b, _⟩ hba hbS ↦ ha (hba ▸ hbS)
        have hS_meas : MeasurableSet[⨆ q ∈ {q : Σ b : Fin K, Fin (m b) | q.1 ∈ S},
            MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance] (⋂ b ∈ S, f b) :=
          MeasurableSet.biInter S.countable_toSet fun b hb ↦
            (iSup_le fun j ↦ le_iSup₂ (f := fun q (_ : q ∈ {q : Σ c : Fin K, Fin (m c) |
                q.1 ∈ S}) ↦ MeasurableSpace.comap (tape' q.1 q.2.1) inferInstance) ⟨b, j⟩ hb) _
              (hf b (Finset.mem_insert_of_mem hb))
        rw [(Indep_iff _ _ _).mp (indep_iSup_of_disjoint hm_sig_le hind_sig hdisj) (f a)
          (⋂ b ∈ S, f b) ((h_eq a) ▸ hf a (Finset.mem_insert_self a S)) hS_meas,
          ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]
    exact iIndepSets.iIndep hm_le π hπ_pi
      (fun a ↦ hgen a ▸ (@MeasurableSpace.generateFrom_measurableSet Ω (mArm a)).symm) hind_sets
  refine hind_blocks'.congr fun a ↦ ?_
  filter_upwards [ae_all_iff.mpr fun (j : Fin (m a)) ↦ (htape_aem a j.1).ae_eq_mk.symm] with ω hω
  exact funext hω

private theorem tendstoInDistribution_armNormSum_vec [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {tape : Fin K → ℕ → Ω → ℝ} {ν : Fin K → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)] (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {μ σ : Fin K → ℝ} (hσ : ∀ a, 0 < σ a)
    (hmemLp : ∀ a, MemLp id 2 (ν a)) (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2) {m : Fin K → ℕ → ℕ}
    (hm : ∀ a, Tendsto (m a) atTop atTop) :
    TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (fun a : Fin K ↦ armNormSum tape μ σ (fun b ↦ m b T) a ω))
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  have htape_aem : ∀ b j, AEMeasurable (tape b j) P := fun b j ↦ (htape_law b j).aemeasurable
  have hvec_aem : ∀ T, AEMeasurable
      (fun ω ↦ WithLp.toLp 2 (fun a : Fin K ↦ armNormSum tape μ σ (fun b ↦ m b T) a ω)) P :=
    fun T ↦ (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦ aemeasurable_armNormSum htape_aem μ σ (fun b ↦ m b T) a)
  refine TendstoInDistribution.of_tendsto_charFun hvec_aem aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_stdGaussian]
  have hind_vec (T : ℕ) : iIndepFun (fun a ↦ armNormSum tape μ σ (fun b ↦ m b T) a) P := by
    let g : (a : Fin K) → (Fin (m a T) → ℝ) → ℝ := fun a x ↦
      (√(m a T : ℝ))⁻¹ * ∑ j : Fin (m a T), (x j - μ a) / σ a
    refine ((iIndepFun_arm_blocks htape_indep htape_aem (fun b ↦ m b T)).comp g fun a ↦
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).sub_const _).div_const _).const_mul _).congr fun a ↦
      Eventually.of_forall fun ω ↦ ?_
    simp only [Function.comp_apply, g, armNormSum]
    exact congrArg _ (Fin.sum_univ_eq_sum_range (fun j ↦ (tape a j ω - μ a) / σ a) (m a T))
  have hcf_prod : ∀ T, charFun (P.map (fun ω ↦
      WithLp.toLp 2 (fun a : Fin K ↦ armNormSum tape μ σ (fun b ↦ m b T) a ω))) t =
      ∏ a : Fin K, charFun (P.map (armNormSum tape μ σ (fun b ↦ m b T) a)) (t a) := fun T ↦
    (iIndepFun_iff_charFun_pi (fun a ↦ aemeasurable_armNormSum htape_aem μ σ _ a)).mp
      (hind_vec T) t
  simp_rw [hcf_prod]
  have hcoord (a : Fin K) :
      TendstoInDistribution (fun T ↦ armNormSum tape μ σ (fun b ↦ m b T) a) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    let Z : ℕ → Ω → ℝ := fun j ω ↦ (tape a j ω - μ a) / σ a
    have hZ_law (j : ℕ) : HasLaw (Z j) ((ν a).map fun x ↦ (x - μ a) / σ a) P :=
      ⟨((htape_law a j).aemeasurable.sub_const _).div_const _, by
        rw [← (htape_law a j).map_eq, AEMeasurable.map_map_of_aemeasurable
          (by fun_prop) (htape_law a j).aemeasurable]; rfl⟩
    have hZ_div : Z 0 = fun ω ↦ (σ a)⁻¹ * (tape a 0 ω - μ a) := by ext ω; simp [Z, div_eq_inv_mul]
    have hZ_memLp : MemLp (Z 0) 2 P :=
      hZ_div ▸ (((htape_law a 0).memLp (hmemLp a)).sub (memLp_const _)).const_mul _
    have hZ_mean : P[Z 0] = 0 := by
      dsimp [Z]; rw [integral_div, integral_sub ((htape_law a 0).integrable
        ((hmemLp a).integrable one_le_two)) (integrable_const _), integral_const, probReal_univ,
        one_smul, (htape_law a 0).integral_eq, hmean a, sub_self, zero_div]
    have hZ_var : Var[Z 0; P] = 1 := by
      rw [hZ_div, variance_const_mul,
        variance_sub_const (htape_law a 0).aemeasurable.aestronglyMeasurable,
        (htape_law a 0).variance_eq, hvar a, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos (hσ a)).ne']
    have hZ_indep : iIndepFun Z P :=
      (htape_indep.precomp (g := fun j ↦ (a, j)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun _ x ↦ (x - μ a) / σ a) fun _ ↦ (measurable_id.sub_const _).div_const _
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := (id : ℝ → ℝ))
      (P' := gaussianReal 0 1) (by simp [hZ_var]) hZ_memLp hZ_indep
      (fun j ↦ (hZ_law j).identDistrib (hZ_law 0))
    have hclt_sub : TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Z j ω) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
      hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ by rw [hZ_mean, mul_zero, sub_zero])
        (Eventually.of_forall fun _ ↦ rfl)
    exact ⟨fun T ↦ hclt_sub.forall_aemeasurable (m a T), hclt_sub.aemeasurable_limit,
      hclt_sub.tendsto.comp (hm a)⟩
  have hprod_lim : Tendsto
      (fun T ↦ ∏ a : Fin K, charFun (P.map (armNormSum tape μ σ (fun b ↦ m b T) a)) (t a))
      atTop (𝓝 (∏ a : Fin K, Complex.exp (-((t a : ℝ) ^ 2 : ℂ) / 2))) :=
    tendsto_finsetProd Finset.univ fun a _ ↦ by
      simpa [Measure.map_id, charFun_gaussianReal, neg_div, mul_comm] using
        (hcoord a).tendsto_charFun (t a)
  have heq : (∏ a : Fin K, Complex.exp (-((t a : ℝ) ^ 2 : ℂ) / 2)) =
      Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_sum, EuclideanSpace.real_norm_sq_eq]
    push_cast; simp [Finset.sum_neg_distrib, ← Finset.sum_div]
  simpa [heq] using hprod_lim

private theorem tendsto_natFloor_max_one_div_self {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ((max 1 ⌊b n⌋₊ : ℕ) : ℝ) / b n) atTop (𝓝 1) := by
  have hfl : Tendsto (fun n ↦ (⌊b n⌋₊ : ℝ) / b n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / ε))
    have hM_pos : (0 : ℝ) < (M : ℝ) :=
      lt_of_lt_of_le (by positivity) ((le_max_left 1 (1 / ε)).trans hM.le)
    have hMε : 1 / ε < M := (le_max_right 1 (1 / ε)).trans_lt hM
    filter_upwards [hb.eventually (eventually_ge_atTop (M : ℝ))] with n hn
    have hb_pos : 0 < b n := lt_of_lt_of_le hM_pos hn
    have h1 : (⌊b n⌋₊ : ℝ) / b n ≤ 1 := (div_le_one hb_pos).mpr (Nat.floor_le hb_pos.le)
    have h2 : 1 - 1 / b n < (⌊b n⌋₊ : ℝ) / b n := by
      rw [sub_div' hb_pos.ne', one_mul]
      exact div_lt_div_of_pos_right (by linarith [Nat.lt_floor_add_one (b n)]) hb_pos
    have hinv : 1 / b n < ε :=
      (div_lt_iff₀ hb_pos).mpr (by linarith [(div_lt_iff₀ hε).mp (hMε.trans_le hn)])
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
  refine hfl.congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  rw [max_eq_right (Nat.le_floor (by norm_num; exact hn))]

private theorem tendsto_measureReal_armStopped_diff [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {tape : Fin K → ℕ → Ω → ℝ} {ν : Fin K → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)] (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {μ σ : Fin K → ℝ} (hσ : ∀ a, 0 < σ a)
    (hmemLp : ∀ a, MemLp id 2 (ν a)) (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    {nPull : ℕ → Fin K → Ω → ℕ} {nStar : Fin K → ℕ → ℝ}
    (hnStar : ∀ a, Tendsto (nStar a) atTop atTop)
    (hconv : ∀ a ε, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar a T - 1|}) atTop (𝓝 0))
    (a : Fin K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
      |(√((max 1 ⌊nStar a T⌋₊ : ℕ) : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a -
        (√((max 1 ⌊nStar a T⌋₊ : ℕ) : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (max 1 ⌊nStar a T⌋₊), (tape a j ω - μ a) / σ a|})
      atTop (𝓝 0) := by
  let mStar : ℕ → ℕ := fun T ↦ max 1 ⌊nStar a T⌋₊
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ (tape a j ω - μ a) / σ a
  have hind_ξ : iIndepFun ξ P :=
    (htape_indep.precomp (g := fun j ↦ (a, j)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
      (fun _ x ↦ (x - μ a) / σ a) fun _ ↦ (measurable_id.sub_const _).div_const _
  have hξ_div (j : ℕ) : ξ j = fun ω ↦ (σ a)⁻¹ * (tape a j ω - μ a) := by
    ext ω; simp [ξ, div_eq_inv_mul]
  have hLp_ξ (j : ℕ) : MemLp (ξ j) 2 P :=
    hξ_div j ▸ (((htape_law a j).memLp (hmemLp a)).sub (memLp_const _)).const_mul _
  have hmean_ξ (j : ℕ) : ∫ ω, ξ j ω ∂P = 0 := by
    dsimp [ξ]; rw [integral_div, integral_sub ((htape_law a j).integrable
      ((hmemLp a).integrable one_le_two)) (integrable_const _), integral_const, probReal_univ,
      one_smul, (htape_law a j).integral_eq, hmean a, sub_self, zero_div]
  have hsq_ξ (j : ℕ) : ∫ ω, (ξ j ω) ^ 2 ∂P = 1 := by
    have hvar_j : Var[ξ j; P] = 1 := by
      rw [hξ_div j, variance_const_mul,
        variance_sub_const (htape_law a j).aemeasurable.aestronglyMeasurable,
        (htape_law a j).variance_eq, hvar a, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos (hσ a)).ne']
    rw [← variance_of_integral_eq_zero (hLp_ξ j).aemeasurable (hmean_ξ j), hvar_j]
  have hkol_scalar (m₀ N : ℕ) {c : ℝ} (hc : 0 < c) :
      P.real {ω : Ω | ∃ u ≤ N, c ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} ≤ c⁻¹ ^ 2 * (N : ℝ) := by
    let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hv₀ : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
    let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
    have he_norm (x : ℝ) : ‖e x‖ = |x| := by simp [e, norm_smul, hv₀, Real.norm_eq_abs]
    have hmean_e (i : ℕ) : ∫ ω, (e ∘ ξ (m₀ + i)) ω ∂P = 0 := by
      change ∫ ω, e (ξ (m₀ + i) ω) ∂P = 0
      rw [e.integral_comp_comm ((hLp_ξ (m₀ + i)).integrable one_le_two), hmean_ξ (m₀ + i), map_zero]
    have hkol := measureReal_exists_le_norm_sum_range_le
      ((hind_ξ.precomp (add_right_injective m₀)).comp (fun _ ↦ e) (fun _ ↦ e.measurable))
      (fun i ↦ e.comp_memLp' (hLp_ξ (m₀ + i))) hmean_e N hc
    have hset : {ω : Ω | ∃ u ≤ N, c ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} =
        {ω : Ω | ∃ u ≤ N, c ≤ ‖∑ i ∈ Finset.range u, (e ∘ ξ (m₀ + i)) ω‖} := by
      ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, ← map_sum e, he_norm]
    have hsum : (∑ i ∈ Finset.range N, ∫ ω, ‖(e ∘ ξ (m₀ + i)) ω‖ ^ 2 ∂P) = (N : ℝ) := by
      calc (∑ i ∈ Finset.range N, ∫ ω, ‖(e ∘ ξ (m₀ + i)) ω‖ ^ 2 ∂P)
          = ∑ i ∈ Finset.range N, ∫ ω, (ξ (m₀ + i) ω) ^ 2 ∂P :=
            Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
              dsimp only [Function.comp_apply]; rw [he_norm, sq_abs])
        _ = (N : ℝ) := by simp [hsq_ξ]
    rwa [← hset, hsum] at hkol
  rw [Metric.tendsto_nhds]; intro η hη
  let δ : ℝ := min (1 / 4) (η * ε ^ 2 / 48)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_bound : 8 * δ / ε ^ 2 ≤ η / 3 := by
    have h1 : 8 * δ ≤ 8 * (η * ε ^ 2 / 48) := by
      nlinarith [min_le_right (1 / 4 : ℝ) (η * ε ^ 2 / 48)]
    rw [div_le_iff₀ (sq_pos_of_pos hε)]; linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 2 (4 / δ))
  have hM₀_ge2 : (2 : ℝ) ≤ M₀ := (le_max_left 2 (4 / δ)).trans hM₀.le
  filter_upwards [(hnStar a).eventually (eventually_ge_atTop ((M₀ : ℝ) + 1)),
    (tendsto_natFloor_max_one_div_self (hnStar a)).eventually
      (Metric.ball_mem_nhds 1 (by positivity : 0 < δ / 4)),
    (hconv a (δ / 4) (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < η / 3))]
    with T hnT hm_close hnPull_close
  have hmTR_ge : (M₀ : ℝ) ≤ (mStar T : ℝ) := by
    exact_mod_cast le_trans (Nat.le_floor (by linarith : (M₀ : ℝ) ≤ nStar a T)) (le_max_right 1 _)
  have hmT_pos : 0 < (mStar T : ℝ) := by linarith
  have hsqrt_pos : 0 < √(mStar T : ℝ) := Real.sqrt_pos.mpr hmT_pos
  have hnT_pos : 0 < nStar a T := by linarith
  let r : ℕ := ⌊δ * (mStar T : ℝ)⌋₊
  have hr_le : r ≤ mStar T :=
    Nat.cast_le (α := ℝ).mp ((Nat.floor_le (by positivity)).trans (by nlinarith))
  let m₀ : ℕ := mStar T - r
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, ξ j ω
  have h_event_sub :
      {ω | ε ≤ |(√(mStar T : ℝ))⁻¹ * S (nPull T a ω) ω - (√(mStar T : ℝ))⁻¹ * S (mStar T) ω|} ⊆
        {ω | δ / 4 ≤ |(nPull T a ω : ℝ) / nStar a T - 1|} ∪
          {ω | ∃ u ≤ 2 * r, (ε / 2) * √(mStar T : ℝ) ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← mul_sub, abs_mul, abs_inv,
      abs_of_pos hsqrt_pos] at hω ⊢
    have hS_ge : ε * √(mStar T : ℝ) ≤ |S (nPull T a ω) ω - S (mStar T) ω| := by
      linarith [(le_inv_mul_iff₀ hsqrt_pos).mp hω]
    rcases lt_or_ge (δ * (mStar T : ℝ)) |(nPull T a ω : ℝ) - (mStar T : ℝ)| with hfar | hnear
    · refine Or.inl (by_contra fun h_close ↦ ?_)
      have h_close' : |(nPull T a ω : ℝ) / nStar a T - 1| < δ / 4 := lt_of_not_ge h_close
      rw [Real.dist_eq] at hm_close
      have hdiff_id : (nPull T a ω : ℝ) - (mStar T : ℝ) =
          nStar a T * ((nPull T a ω : ℝ) / nStar a T - 1) -
            nStar a T * ((mStar T : ℝ) / nStar a T - 1) := by field_simp [hnT_pos.ne']; ring
      have hn_le_2m : nStar a T ≤ 2 * (mStar T : ℝ) := by
        have hhalf : (1 / 2 : ℝ) < (mStar T : ℝ) / nStar a T := by
          linarith [(abs_lt.mp hm_close).1]
        linarith [(lt_div_iff₀ hnT_pos).mp hhalf]
      have htri : |(nPull T a ω : ℝ) - (mStar T : ℝ)| ≤
          nStar a T * |(nPull T a ω : ℝ) / nStar a T - 1| +
            nStar a T * |(mStar T : ℝ) / nStar a T - 1| :=
        hdiff_id ▸ (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hnT_pos])
      have h1 : nStar a T * |(nPull T a ω : ℝ) / nStar a T - 1| ≤
          (2 * (mStar T : ℝ)) * (δ / 4) :=
        mul_le_mul hn_le_2m h_close'.le (abs_nonneg _) (by positivity)
      have h2 : nStar a T * |(mStar T : ℝ) / nStar a T - 1| <
          (2 * (mStar T : ℝ)) * (δ / 4) := by
        have := mul_lt_mul_of_pos_left hm_close hnT_pos
        linarith [mul_le_mul_of_nonneg_right hn_le_2m (by positivity : 0 ≤ δ / 4)]
      linarith
    · refine Or.inr ?_; let j : ℕ := nPull T a ω
      have hj_bounds : m₀ ≤ j ∧ j ≤ m₀ + 2 * r := by
        rcases lt_or_ge j (mStar T) with hlt | hge
        · have hsub_le : mStar T - j ≤ r := Nat.le_floor <| (Nat.cast_sub hlt.le).trans_le <|
            (le_abs_self _).trans (abs_sub_comm (j : ℝ) (mStar T : ℝ) ▸ hnear)
          exact ⟨by omega, by omega⟩
        · have hsub_le : j - mStar T ≤ r := Nat.le_floor <|
            (Nat.cast_sub hge).trans_le ((le_abs_self _).trans hnear)
          exact ⟨by omega, by omega⟩
      have hSj : S j ω - S m₀ ω = ∑ i ∈ Finset.range (j - m₀), ξ (m₀ + i) ω := by
        have hadd := Finset.sum_range_add (fun i ↦ ξ i ω) m₀ (j - m₀)
        rw [Nat.add_sub_of_le hj_bounds.1] at hadd; dsimp [S]; linarith
      have hSk : S (mStar T) ω - S m₀ ω = ∑ i ∈ Finset.range r, ξ (m₀ + i) ω := by
        have hadd := Finset.sum_range_add (fun i ↦ ξ i ω) m₀ r
        rw [show m₀ + r = mStar T by omega] at hadd; dsimp [S]; linarith
      have htri : |S j ω - S (mStar T) ω| ≤
          |∑ i ∈ Finset.range (j - m₀), ξ (m₀ + i) ω| + |∑ i ∈ Finset.range r, ξ (m₀ + i) ω| := by
        rw [← hSj, ← hSk, show S j ω - S (mStar T) ω =
          (S j ω - S m₀ ω) - (S (mStar T) ω - S m₀ ω) by ring]
        exact abs_sub _ _
      by_contra! hall; linarith [hall (j - m₀) (by omega), hall r (by omega)]
  have hkol_bound : P.real
      {ω | ∃ u ≤ 2 * r, (ε / 2) * √(mStar T : ℝ) ≤ |∑ i ∈ Finset.range u, ξ (m₀ + i) ω|} ≤
      η / 3 := by
    refine (hkol_scalar m₀ (2 * r) (by positivity)).trans ?_
    have hr_cast : (r : ℝ) ≤ δ * (mStar T : ℝ) := Nat.floor_le (by positivity)
    rw [inv_pow, mul_pow, Real.sq_sqrt hmT_pos.le, Nat.cast_mul, Nat.cast_ofNat]
    refine ((mul_le_mul_of_nonneg_left
      (show 2 * (r : ℝ) ≤ 2 * (δ * (mStar T : ℝ)) by nlinarith)
      (by positivity)).trans_eq ?_).trans hδ_bound
    field_simp [hε.ne', hmT_pos.ne']; ring
  have htot : P.real {ω | ε ≤ |(√(mStar T : ℝ))⁻¹ * S (nPull T a ω) ω -
      (√(mStar T : ℝ))⁻¹ * S (mStar T) ω|} ≤ η / 3 + η / 3 :=
    (measureReal_mono h_event_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add (le_of_lt hnPull_close) hkol_bound))
  have hlt : P.real {ω | ε ≤ |(√(mStar T : ℝ))⁻¹ * S (nPull T a ω) ω -
      (√(mStar T : ℝ))⁻¹ * S (mStar T) ω|} < η := htot.trans_lt (by linarith)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

private theorem tendstoInDistribution_coordScale [NeZero K] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    {q : Fin K → ℕ → Ω → ℝ}
    (hS : TendstoInDistribution S atTop
      (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))))
    (hq_aem : ∀ a T, AEMeasurable (q a T) P)
    (hq_lim : ∀ a ε, 0 < ε → Tendsto (fun T ↦ P.real {ω | ε ≤ |q a T ω - 1|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦ q a T ω * S T ω a)
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  let Q : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦
    WithLp.toLp 2 fun a : Fin K ↦ q a T ω * S T ω a
  have hQ_aem (T : ℕ) : AEMeasurable (Q T) P :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦
        (hq_aem a T).mul (((PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp_aemeasurable
          (hS.forall_aemeasurable T)).eval a))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS hQ_aem fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]; intro η hη
  have htight : Tendsto (fun n : ℕ ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin K))) {x | (n : ℝ) ≤ ‖x‖}).toReal) atTop (𝓝 0) := by
    have h_ae : Tendsto (fun n : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin K))) {x | (n : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
      have h_inter : (⋂ n : ℕ, {x : EuclideanSpace ℝ (Fin K) | (n : ℝ) ≤ ‖x‖}) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_le]
        exact exists_nat_gt ‖x‖
      rw [← measure_empty (μ := stdGaussian (EuclideanSpace ℝ (Fin K))), ← h_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet)
        (fun m n hmn x hx ↦ (Nat.cast_le (α := ℝ).mpr hmn).trans hx) ⟨0, measure_ne_top _ _⟩
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_ae
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  obtain ⟨N, hN_prob, hN_pos⟩ :=
    ((htight.eventually (gt_mem_nhds (by positivity : 0 < η / 3))).and
      (eventually_ge_atTop 1)).exists
  let M : ℝ := (N : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let F : Set (EuclideanSpace ℝ (Fin K)) := {x | M ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hlimsup_F : Filter.limsup (fun T ↦ (P.map (S T)) F) atTop ≤
      (stdGaussian (EuclideanSpace ℝ (Fin K))) F := by
    simpa [Measure.map_id] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hS.tendsto hF_closed
  have hF_lt : (stdGaussian (EuclideanSpace ℝ (Fin K))) F < ENNReal.ofReal (η / 3) := by
    rw [← ofReal_measureReal (s := F)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η / 3)).mpr hN_prob
  have hev_S : ∀ᶠ T in atTop, P.real (S T ⁻¹' F) < η / 3 := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ (P.map (S T)) F) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun T ↦ by
        rw [Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable T) hF_closed.measurableSet]
        exact prob_le_one)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlimsup_F.trans_lt hF_lt) hbdd] with T hT
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable T)
      hF_closed.measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let δ : ℝ := ε / (M * √(K : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hsum_q : Tendsto (fun T ↦ ∑ a : Fin K, P.real {ω | δ ≤ |q a T ω - 1|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ ↦ hq_lim a δ hδ_pos
  filter_upwards [hev_S, hsum_q.eventually (gt_mem_nhds (by positivity : 0 < η / 3))]
    with T hSF hqT
  have hsub : {ω | ε ≤ dist (Q T ω) (S T ω)} ⊆
      (S T ⁻¹' F) ∪ ⋃ a : Fin K, {ω | δ ≤ |q a T ω - 1|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, F,
      not_or, not_exists, not_le] at hnot
    have hdist_sq : dist (Q T ω) (S T ω) ^ 2 ≤ δ ^ 2 * ‖S T ω‖ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      calc ∑ a : Fin K, ((Q T ω - S T ω).ofLp a) ^ 2
          = ∑ a : Fin K, (q a T ω - 1) ^ 2 * (S T ω).ofLp a ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ by simp only [Q, PiLp.sub_apply]; ring
        _ ≤ ∑ a : Fin K, δ ^ 2 * (S T ω).ofLp a ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [hnot.2 a, abs_nonneg (q a T ω - 1)]) (hnot.2 a).le
        _ = δ ^ 2 * ∑ a : Fin K, (S T ω).ofLp a ^ 2 := by rw [← Finset.mul_sum]
    have hdist_lt : dist (Q T ω) (S T ω) < ε := by
      have hsq_lt : dist (Q T ω) (S T ω) ^ 2 < (δ * M) ^ 2 :=
        hdist_sq.trans_lt (by
          have hsq : ‖S T ω‖ ^ 2 < M ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (S T ω)]) hnot.1
          linarith [mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hδ_pos)])
      have hδM : δ * M ≤ ε := by
        dsimp [δ]
        have hK1 : 1 ≤ √(K : ℝ) := by
          simpa using Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos K : (1 : ℝ) ≤ K)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg hε.le hM_pos.le) hK1
      exact (by nlinarith [dist_nonneg (x := Q T ω) (y := S T ω), mul_pos hδ_pos hM_pos] :
        dist (Q T ω) (S T ω) < δ * M).trans_le hδM
    exact not_le_of_gt hdist_lt hω
  have htot : P.real {ω | ε ≤ dist (Q T ω) (S T ω)} ≤
      P.real (S T ⁻¹' F) + ∑ a : Fin K, P.real {ω | δ ≤ |q a T ω - 1|} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private theorem aemeasurable_tapeMean_randomIndex [MeasurableSpace Ω] {P : Measure Ω}
    {tape : Fin K → ℕ → Ω → ℝ} {ν : Fin K → Measure ℝ}
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    {nPull : ℕ → Ω → ℕ} (hnPull : ∀ T, Measurable (nPull T)) (a : Fin K) (T : ℕ) :
    AEMeasurable (fun ω ↦ tapeMean tape a (nPull T ω) ω) P :=
  aemeasurable_eval_randomIndex
    (fun m ↦ by
      by_cases hm0 : m = 0
      · subst hm0; rw [show tapeMean tape a 0 = fun _ ↦ 0 from funext (tapeMean_zero tape a)]
        exact aemeasurable_const
      · rw [show tapeMean tape a m = fun ω ↦ (m : ℝ)⁻¹ * tapeSum tape a m ω from
          funext (tapeMean_of_pos tape a (Nat.pos_of_ne_zero hm0)),
          show tapeSum tape a m = fun ω ↦ ∑ j ∈ Finset.range m, tape a j ω from
          funext (tapeSum_def tape a m)]
        exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ (htape_law a j).aemeasurable).const_mul _)
    (hnPull T).aemeasurable

/-- Deterministic-denominator multivariate CLT for stopped arm averages under Lai--Wei stability
ratios (`nPull T a / nStar a T →^P 1`). -/
theorem tendstoInDistribution_empMean_div_sqrt_nStar [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ} {nPull : ℕ → Fin K → Ω → ℕ}
    {μ σ : Fin K → ℝ} (hσ : ∀ a, 0 < σ a) {ν : Fin K → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hnPull_meas : ∀ T a, Measurable (nPull T a))
    {nStar : Fin K → ℕ → ℝ} (hnStar : ∀ a, Tendsto (nStar a) atTop atTop)
    (hconv : ∀ a ε, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar a T - 1|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
        √(nStar a T) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a)
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  classical
  let mStar : Fin K → ℕ → ℕ := fun a T ↦ max 1 ⌊nStar a T⌋₊
  have hmStar : ∀ a, Tendsto (mStar a) atTop atTop := fun a ↦ by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨T₀, hT₀⟩ := (tendsto_atTop_atTop.mp (tendsto_nat_floor_atTop.comp (hnStar a))) N
    exact ⟨T₀, fun T hT ↦ (hT₀ T hT).trans (le_max_right 1 _)⟩
  have hY := tendstoInDistribution_armNormSum_vec htape_law htape_indep hσ hmemLp hmean hvar hmStar
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
    (√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a
  have hS_aem (T : ℕ) : AEMeasurable (S T) P :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦ aemeasurable_eval_randomIndex
        (fun m ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦
          (((htape_law a j).aemeasurable).sub_const _).div_const _).const_mul _)
        (hnPull_meas T a).aemeasurable)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hdist_YS (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun T ↦ P.real {ω | ε ≤ dist (S T ω)
          (WithLp.toLp 2 fun a : Fin K ↦ armNormSum tape μ σ (fun b ↦ mStar b T) a ω)})
        atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun T ↦ ∑ a : Fin K, P.real {ω | ε / √(K : ℝ) ≤
        |(√((max 1 ⌊nStar a T⌋₊ : ℕ) : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a -
          (√((max 1 ⌊nStar a T⌋₊ : ℕ) : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (max 1 ⌊nStar a T⌋₊), (tape a j ω - μ a) / σ a|})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_measureReal_armStopped_diff htape_law htape_indep hσ hmemLp hmean hvar hnStar hconv
          a (div_pos hε (Real.sqrt_pos.mpr hK_pos))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_zero
    let E : Fin K → Set Ω := fun a ↦ {ω | ε / √(K : ℝ) ≤
      |(√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a -
        (√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (mStar a T), (tape a j ω - μ a) / σ a|}
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_iUnion_fintype_le E)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E] at hω ⊢
    by_contra! hlt
    have hsq_sum : dist (S T ω) (WithLp.toLp 2 fun a : Fin K ↦
        armNormSum tape μ σ (fun b ↦ mStar b T) a ω) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      calc ∑ a : Fin K, ((S T ω - WithLp.toLp 2 fun b : Fin K ↦
            armNormSum tape μ σ (fun c ↦ mStar c T) b ω).ofLp a) ^ 2
          = ∑ a : Fin K,
            ((√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a -
              (√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (mStar a T),
                (tape a j ω - μ a) / σ a) ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ by simp [S, armNormSum]
        _ < ∑ _a : Fin K, (ε / √(K : ℝ)) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ by
              have ha := hlt a; rw [← sq_abs]
              exact sq_lt_sq' (by linarith [abs_nonneg ((√(mStar a T : ℝ))⁻¹ *
                ∑ j ∈ Finset.range (nPull T a ω), (tape a j ω - μ a) / σ a -
                  (√(mStar a T : ℝ))⁻¹ * ∑ j ∈ Finset.range (mStar a T),
                    (tape a j ω - μ a) / σ a), div_pos hε (Real.sqrt_pos.mpr hK_pos)]) ha
        _ = ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow, Real.sq_sqrt hK_pos.le]
            field_simp [hK_pos.ne']
    exact not_le_of_gt (by nlinarith [dist_nonneg (x := S T ω) (y := WithLp.toLp 2 fun a : Fin K ↦
      armNormSum tape μ σ (fun b ↦ mStar b T) a ω)]) hω
  have hS_dist := tendstoInDistribution_of_tendsto_measure_dist_ge hY hS_aem hdist_YS
  let q : Fin K → ℕ → Ω → ℝ := fun a T ω ↦
    √((mStar a T : ℝ) / nStar a T) * (nStar a T / (nPull T a ω : ℝ))
  have hq_aem (a : Fin K) (T : ℕ) : AEMeasurable (q a T) P :=
    (AEMeasurable.div aemeasurable_const
      (measurable_from_top.comp (hnPull_meas T a)).aemeasurable).const_mul _
  have hq_lim (a : Fin K) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun T ↦ P.real {ω | ε ≤ |q a T ω - 1|}) atTop (𝓝 0) := by
    have hm_ratio : Tendsto (fun T ↦ √((mStar a T : ℝ) / nStar a T)) atTop (𝓝 1) := by
      have h0 := (Real.continuous_sqrt.tendsto 1).comp
        (tendsto_natFloor_max_one_div_self (hnStar a))
      simpa only [Function.comp_def, Real.sqrt_one] using h0
    have h_ratio_lim (δ : ℝ) (hδ : 0 < δ) :
        Tendsto (fun T ↦ P.real {ω | δ ≤ |nStar a T / (nPull T a ω : ℝ) - 1|}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
        (hconv a (min (1 / 2) (δ / 2)) (lt_min (by norm_num) (half_pos hδ)))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra! hlt
      have hpos_r : (1 / 2 : ℝ) < (nPull T a ω : ℝ) / nStar a T := by
        linarith [(abs_lt.mp hlt).1, min_le_left (1 / 2 : ℝ) (δ / 2)]
      have hpos_div : 0 < (nPull T a ω : ℝ) / nStar a T := by linarith
      obtain ⟨hnP_ne, hnS_ne⟩ := div_ne_zero_iff.mp hpos_div.ne'
      have hid : nStar a T / (nPull T a ω : ℝ) - 1 =
          -((nPull T a ω : ℝ) / nStar a T - 1) / ((nPull T a ω : ℝ) / nStar a T) := by
        field_simp [hnP_ne, hnS_ne]; ring
      rw [hid, abs_div, abs_neg] at hω
      have hbd : |(nPull T a ω : ℝ) / nStar a T - 1| / |(nPull T a ω : ℝ) / nStar a T| < δ := by
        rw [abs_of_pos hpos_div, div_lt_iff₀ hpos_div]
        have hlt2 : |(nPull T a ω : ℝ) / nStar a T - 1| < δ / 2 :=
          lt_of_lt_of_le hlt (min_le_right _ _)
        nlinarith [mul_lt_mul_of_pos_left hpos_r hδ]
      exact not_le_of_gt hbd hω
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards
      [hm_ratio.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < min (1 / 2) (ε / 2))),
        (h_ratio_lim (min (1 / 2) (ε / 4)) (by positivity)).eventually (gt_mem_nhds hη)]
      with T hT h_rat
    have hsub : P.real {ω | ε ≤ |q a T ω - 1|} ≤
        P.real {ω | min (1 / 2) (ε / 4) ≤ |nStar a T / (nPull T a ω : ℝ) - 1|} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra! hlt
      rw [Real.dist_eq] at hT
      have hT1 : |√((mStar a T : ℝ) / nStar a T) - 1| < ε / 2 :=
        lt_of_lt_of_le hT (min_le_right _ _)
      have hT2 : √((mStar a T : ℝ) / nStar a T) ≤ 3 / 2 := by
        linarith [(abs_lt.mp hT).2, min_le_left (1 / 2 : ℝ) (ε / 2)]
      have hlt1 : |nStar a T / (nPull T a ω : ℝ) - 1| < ε / 4 :=
        lt_of_lt_of_le hlt (min_le_right _ _)
      have hid : q a T ω - 1 =
          √((mStar a T : ℝ) / nStar a T) * (nStar a T / (nPull T a ω : ℝ) - 1) +
            (√((mStar a T : ℝ) / nStar a T) - 1) := by dsimp [q]; ring
      have hbd : |q a T ω - 1| < ε := by
        rw [hid]; refine (abs_add_le _ _).trans_lt ?_
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hmul_lt : √((mStar a T : ℝ) / nStar a T) * |nStar a T / (nPull T a ω : ℝ) - 1| <
            (3 / 2) * (ε / 4) := by
          rcases eq_or_lt_of_le (abs_nonneg (nStar a T / (nPull T a ω : ℝ) - 1)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' hT2 hlt1 (le_of_lt hpos) (by positivity)
        linarith
      exact not_le_of_gt hbd hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hsub.trans_lt h_rat
  have hQ_dist := tendstoInDistribution_coordScale hS_dist hq_aem hq_lim
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
    √(nStar a T) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a
  have hW_aem (T : ℕ) : AEMeasurable (W T) P :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦
        (((aemeasurable_tapeMean_randomIndex htape_law
          (fun T ↦ hnPull_meas T a) a T).sub_const _).const_mul _).div_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_dist hW_aem fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]; intro η hη
  have hev_a (a : Fin K) :
      ∀ᶠ T in atTop, P.real {ω | nPull T a ω = 0} < η / (2 * (K : ℝ)) ∧ 0 < nStar a T := by
    have h0 := (hconv a (1 / 2) (by norm_num)).eventually
      (gt_mem_nhds (by positivity : 0 < η / (2 * (K : ℝ))))
    filter_upwards [(hnStar a).eventually (eventually_gt_atTop (0 : ℝ)), h0] with T hnT_pos hP0
    refine ⟨(measureReal_mono fun ω hω ↦ ?_).trans_lt hP0, hnT_pos⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢; simp [hω]; norm_num
  filter_upwards [eventually_all.mpr hev_a] with T hT
  have hsub : {ω | ε ≤ dist (W T ω) (WithLp.toLp 2 fun a : Fin K ↦ q a T ω * S T ω a)} ⊆
      ⋃ a : Fin K, {ω | nPull T a ω = 0} := by
    intro ω hω
    by_contra hpos
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hpos
    have h_eq : W T ω = WithLp.toLp 2 fun a : Fin K ↦ q a T ω * S T ω a := by
      ext a
      have ha_pos : 0 < nPull T a ω := Nat.pos_of_ne_zero (hpos a)
      have hn_pos : 0 < (nPull T a ω : ℝ) := Nat.cast_pos.mpr ha_pos
      have hnStar_pos : 0 < nStar a T := (hT a).2
      have hm_pos : 0 < (mStar a T : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      simp only [W, q, S, tapeMean_of_pos _ _ ha_pos, ← Finset.sum_div]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← tapeSum_def, Real.sqrt_div hm_pos.le]
      field_simp [hn_pos.ne', hnStar_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
        (Real.sqrt_pos.mpr hnStar_pos).ne']
      rw [Real.sq_sqrt hnStar_pos.le]; ring
    simp only [Set.mem_ofPred_eq, h_eq, dist_self] at hω; exact not_le_of_gt hε hω
  have hle : P.real {ω | ε ≤ dist (W T ω) (WithLp.toLp 2 fun a : Fin K ↦ q a T ω * S T ω a)} ≤
      ∑ a : Fin K, P.real {ω | nPull T a ω = 0} :=
    (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hsum_lt : ∑ a : Fin K, P.real {ω | nPull T a ω = 0} < ∑ _a : Fin K, η / (2 * (K : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ (hT a).1
  have hsum_eq : ∑ _a : Fin K, η / (2 * (K : ℝ)) = η / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- General positive-variance multivariate CLT under Lai--Wei stability (`IsStableBandit`). -/
theorem tendstoInDistribution_empMean_of_stable_general [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ} {nPull : ℕ → Fin K → Ω → ℕ}
    {μ σ : Fin K → ℝ} (hσ : ∀ a, 0 < σ a) {ν : Fin K → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hnPull_meas : ∀ T a, Measurable (nPull T a))
    (hstab : IsStableBandit P nPull) :
    TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
        √(nPull T a ω : ℝ) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a)
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  classical
  rcases (isStableBandit_iff P nPull).mp hstab with ⟨nStar, hnStar, hconv⟩
  have hdet := tendstoInDistribution_empMean_div_sqrt_nStar hσ htape_law htape_indep
    hmemLp hmean hvar hnPull_meas hnStar hconv
  let q : Fin K → ℕ → Ω → ℝ := fun a T ω ↦ √((nPull T a ω : ℝ) / nStar a T)
  have hq_aem (a : Fin K) (T : ℕ) : AEMeasurable (q a T) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((measurable_from_top.comp (hnPull_meas T a)).aemeasurable.div_const _)
  have hq_lim (a : Fin K) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun T ↦ P.real {ω | ε ≤ |q a T ω - 1|}) atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_sqrt.continuousAt (x := 1)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
      (hconv a δ hδ_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    have hlt_sq := hδ hlt; rw [Real.dist_eq, Real.sqrt_one] at hlt_sq
    exact not_lt_of_ge hω hlt_sq
  have hscaled := tendstoInDistribution_coordScale hdet hq_aem hq_lim
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
    √(nPull T a ω : ℝ) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a
  have hW_aem (T : ℕ) : AEMeasurable (W T) P :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦
        (((Real.continuous_sqrt.measurable.comp_aemeasurable
          (measurable_from_top.comp (hnPull_meas T a)).aemeasurable).mul
            ((aemeasurable_tapeMean_randomIndex htape_law
              (fun T ↦ hnPull_meas T a) a T).sub_const _)).div_const _))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hscaled hW_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ T in atTop, ∀ a : Fin K, 0 < nStar a T :=
    eventually_all.mpr fun a ↦ (hnStar a).eventually (eventually_gt_atTop 0)
  filter_upwards [hev] with T hT
  have hset : {ω | ε ≤ dist (W T ω) (WithLp.toLp 2 fun a : Fin K ↦
      q a T ω * (√(nStar a T) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a))} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hpt : W T ω = WithLp.toLp 2 fun a : Fin K ↦
        q a T ω * (√(nStar a T) * (tapeMean tape a (nPull T a ω) ω - μ a) / σ a) := by
      ext a; simp only [W, q]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr (hT a)).ne']
    rw [hpt, dist_self]; exact hε
  rw [hset, measureReal_empty]

private lemma integrable_of_hasSubgaussianMGF_sub [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ} {c : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun ω ↦ X ω - μ) c P) : MemLp X 2 P := by
  have hmem : MemLp (fun ω ↦ X ω - μ) 2 P := by simpa using hsub.memLp (2 : ℝ≥0)
  have heq : X = fun ω ↦ (X ω - μ) + μ := by ext ω; ring
  exact heq ▸ hmem.add (memLp_const μ)

private lemma integral_sub_eq_zero_of_hasSubgaussianMGF {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μ : ℝ} {c : ℝ≥0} (hsub : HasSubgaussianMGF (fun x ↦ x - μ) c ν) :
    ∫ x, x ∂ν = μ := by
  let Y : ℝ → ℝ := fun x ↦ x - μ
  have hm : (0 : ℝ) ∈ interior (integrableExpSet Y ν) := by
    dsimp only [Y]; rw [hsub.integrableExpSet_eq_univ]; simp
  let g : ℝ → ℝ := (fun t ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) - mgf Y ν
  have hg0 : g 0 = 0 := by simp [g, probReal_univ]
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t ↦ by rw [hg0]; exact sub_nonneg.mpr (hsub.mgf_le t)
  have hd : HasDerivAt g (-ν[Y]) 0 := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) 0 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (c : ℝ)).div_const 2 |>.exp
        using 1 <;> simp
    simpa only [g, zero_sub] using he.sub (by simpa using hasDerivAt_mgf hm)
  have hY0 : ν[Y] = 0 := neg_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)
  have hY_int : Integrable (fun x : ℝ ↦ x) ν :=
    (integrable_of_hasSubgaussianMGF_sub hsub).integrable one_le_two
  change ∫ x, (x - μ) ∂ν = 0 at hY0
  rw [integral_sub hY_int (integrable_const μ), integral_const, probReal_univ, one_smul] at hY0
  linarith

/-- **Asymptotic normality under stability (`lemma-stab-norm`, `eqn-stab-norm`,
`main.tex:467-477`)**: for any stable sequential `K`-armed bandit policy with `c`-sub-Gaussian arm
reward distributions of unit variance, `(√n_{a,T} * (μ̂_{a,T} - μ_a))_{a=1}^K →^d N(0, I_K)`. -/
theorem lemma_stab_norm [NeZero K] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → ℕ → Ω → Fin K} {μ : Fin K → ℝ}
    {ν : Fin K → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (hsub : ∃ c : Fin K → ℝ≥0, ∀ a, HasSubgaussianMGF (fun x ↦ x - μ a) (c a) (ν a))
    (hvar : ∀ a, variance id (ν a) = 1)
    (hact_meas : ∀ T s, Measurable (act T s))
    (hstab : IsStableBandit P (fun T a ω ↦ pullCount (act T) a T ω)) :
    TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
        √(pullCount (act T) a T ω : ℝ) * (empMean tape (act T) a T ω - μ a))
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
  rcases hsub with ⟨c, hc⟩
  have hgen := tendstoInDistribution_empMean_of_stable_general
    (σ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) htape_law htape_indep
    (fun a ↦ integrable_of_hasSubgaussianMGF_sub (hc a))
    (fun a ↦ integral_sub_eq_zero_of_hasSubgaussianMGF (hc a))
    (fun a ↦ by simpa using hvar a)
    (fun T a ↦ measurable_pullCount (act T) T (fun s _ ↦ hact_meas T s) a) hstab
  rw [show (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
      √(pullCount (act T) a T ω : ℝ) * (empMean tape (act T) a T ω - μ a)) =
      (fun T ω ↦ WithLp.toLp 2 fun a : Fin K ↦
        √(pullCount (act T) a T ω : ℝ) * (tapeMean tape a (pullCount (act T) a T ω) ω - μ a) /
          1) from by ext T ω a; simp [empMean_def]]
  exact hgen

end JointStabilityCLT

end Papers.arxiv_2511_18750
