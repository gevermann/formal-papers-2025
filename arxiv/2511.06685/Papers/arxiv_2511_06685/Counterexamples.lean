module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2511_06685.Examples

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source-Errata Counterexamples on Canonical Carriers

Compiling counterexamples on genuine `InterferenceModel` and `VerticalDesign` carriers satisfying
all standing paper assumptions, documenting each statement discrepancy recorded in
`README.md#formalization-notes` for Su Jia, Peter Frazier, Nathan Kallus, and Christina Lee Yu,
*"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.exists_rapidMixing_unhalved_l1_counterexample`: counterexample to
  `\label{prop:TVdecay}` under the unhalved $L^1$ right-hand side printed in
  `\label{assu:rapid_mixing}`.
* `Papers.arxiv_2511_06685.exists_ate_initial_state_counterexample`: counterexample to the
  $(1 / (NT)) \sum_{t=1}^T e^{-t / t_{\mathrm{mix}}}$ scaling and indexing in Section 2's
  initial-state proposition.
* `Papers.arxiv_2511_06685.exists_htEstimator_mad_and_bias_counterexample`: counterexamples for
  mean absolute deviation vs. bias, zero exposure probability on arbitrary designs, and the sharp
  factor $2$ in $|\mathbb{E}[\widehat{\Delta}^r] - \Delta| \le 2 e^{-r / t_{\mathrm{mix}}}$ on
  vertical designs.
* `Papers.arxiv_2511_06685.exists_cov_lit_exponent_counterexample`: universal-constant
  counterexample to the exponent $-|t' - \tau^\star(i, i'; t')| / t_{\mathrm{mix}}$ in
  `\label{prop:cov_LIT}`.
* `Papers.arxiv_2511_06685.exists_cov_outcomes_counterexample`: diagonal and strict off-diagonal
  counterexample to $\exp(-|t - \tau^\star(i, i'; t)| / t_{\mathrm{mix}})$ in
  `\label{lem:cov_outcomes}`.
* `Papers.arxiv_2511_06685.exists_cond_cov_reversed_hyp_counterexample`: strict off-diagonal
  counterexample to the reversed inequality $t \le t'$, $t \le \tau^\star + r$ in
  `\label{prop:red_dot}`.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Counterexample witnesses accompanying `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context on each statement
discrepancy.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2511_06685

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-! ### Section 1: Rapid Mixing Normalization and Initial-State ATE Bounds -/

private def unhalvedL1Model : InterferenceModel 1 3 Bool where
  graph _ := ⊥
  transition i t u :=
    if t.val = 0 then
      resetMixtureKernel 1 (Measure.dirac (u ⟨i, mem_neighborhood_self _ t i⟩))
    else Kernel.id
  isMarkov_transition _ t _ := by
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]; exact isMarkovKernel_resetMixtureKernel zero_le_one le_rfl _
    · simp only [ht, ↓reduceIte]; infer_instance
  outcomeMean _ _ s _ := if s then 1 else 0
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc _ _ s _ := by cases s <;> exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

/-- Counterexample showing that if rapid mixing only bounds the normalized total-variation distance
`(1 / 2) * tvDist` by `exp(-1 / tMix) * tvDist` (with an unhalved `L¹` factor on the right-hand
side), then even a non-mixing identity transition kernel satisfies the assumption for `tMix = 2`,
while the conditional outcome total-variation distance at `r = 1` equals `1 > exp(-1 / 2)`. -/
theorem exists_rapidMixing_unhalved_l1_counterexample :
    ∃ (M : InterferenceModel 1 3 Bool),
      (∀ (i : Fin 1) (t : Fin 3) (u : neighborhood M.graph t i → Bool)
        (μ₁ μ₂ : Measure Bool) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        (1 / 2 : ℝ) * tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂) ≤
          Real.exp (-1 / 2) * tvDist μ₁ μ₂) ∧
      ∃ (w₁ w₂ : TreatmentMatrix 1 3),
        (∀ p ∈ stNeighborhood M.graph 1 0 2, w₁ p.1 p.2 = w₂ p.1 p.2) ∧
        Real.exp (-(1 : ℝ) / 2) <
          (1 / 2 : ℝ) *
            tvDist ((M.jointMeasure (Measure.dirac false) (Measure.dirac w₁)).map (M.outcome 0 2))
              ((M.jointMeasure (Measure.dirac false) (Measure.dirac w₂)).map (M.outcome 0 2)) := by
  let M := unhalvedL1Model
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num; exact hexp1
    have hlt2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hlt2.le
  refine ⟨M, ?_, ?_⟩
  · intro i t u μ₁ μ₂ _ _
    have _ : IsMarkovKernel (M.transition i t u) := M.isMarkov_transition i t u
    have hbind : tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂) ≤
        tvDist μ₁ μ₂ := tvDist_bind_le (M.transition i t u) μ₁ μ₂
    calc (1 / 2 : ℝ) * tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂)
      _ ≤ (1 / 2 : ℝ) * tvDist μ₁ μ₂ := mul_le_mul_of_nonneg_left hbind (by norm_num)
      _ ≤ Real.exp (-1 / 2) * tvDist μ₁ μ₂ := mul_le_mul_of_nonneg_right hexp_half tvDist_nonneg
  · let w₁ : TreatmentMatrix 1 3 := fun _ τ ↦ decide (τ.val = 0)
    let w₂ : TreatmentMatrix 1 3 := allTreatmentMatrix 1 3 false
    refine ⟨w₁, w₂, ?_, ?_⟩
    · intro p hp
      have hτ : 1 ≤ p.2.val := (mem_stNeighborhood_iff.mp hp).1
      have hne : p.2.val ≠ 0 := by omega
      simp only [w₁, w₂, allTreatmentMatrix_apply, decide_eq_false_iff_not]
      exact hne
    · have hstep_eval (w : TreatmentMatrix 1 3) :
          (M.unitTransitionFromTo w 0 0 2) ∘ₘ Measure.dirac false = Measure.dirac (w 0 0) := by
        have h1 := M.unitTransitionFromTo_succ_of_le w 0 (Nat.zero_le 0) (by decide : 0 < 3)
        have h2 := M.unitTransitionFromTo_succ_of_le w 0 (Nat.zero_le 1) (by decide : 1 < 3)
        rw [h2, ← Measure.comp_assoc, h1, M.unitTransitionFromTo_self, Kernel.comp_id]
        have ht1 : M.transition 0 ⟨1, by decide⟩ (localTreatment M.graph w ⟨1, by decide⟩ 0) =
            Kernel.id := rfl
        have ht0 : M.transition 0 ⟨0, by decide⟩ (localTreatment M.graph w ⟨0, by decide⟩ 0) =
            resetMixtureKernel 1 (Measure.dirac (w 0 0)) := rfl
        rw [ht1, Measure.id_comp, ht0, resetMixtureKernel_comp]; simp
      let g : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
      have hg_meas : Measurable g :=
        measurable_const.max (measurable_const.min measurable_id)
      have hg_Icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
      let L₁ := (M.jointMeasure (Measure.dirac false) (Measure.dirac w₁)).map (M.outcome 0 2)
      let L₂ := (M.jointMeasure (Measure.dirac false) (Measure.dirac w₂)).map (M.outcome 0 2)
      have hL_eq (w : TreatmentMatrix 1 3) :
          (M.jointMeasure (Measure.dirac false) (Measure.dirac w)).map (M.outcome 0 2) =
            Measure.dirac (if w 0 0 then (1 : ℝ) else 0) := by
        rw [M.map_outcome_jointMeasure_dirac]
        simp only [Fin.val_two]
        rw [hstep_eval w]
        have hnoise : M.noiseLaw 0 2 = Measure.dirac 0 := rfl
        have hm_fn : Measurable (fun p : Bool × ℝ ↦
            M.outcomeMean 0 2 p.1 (localTreatment M.graph w 2 0) + p.2) :=
          ((M.measurable_outcomeMean 0 2 _).comp measurable_fst).add measurable_snd
        rw [hnoise, Measure.dirac_prod_dirac]
        ext B hB
        rw [Measure.map_apply hm_fn hB, Measure.dirac_apply' _ hB,
          Measure.dirac_apply' _ (hm_fn hB)]
        by_cases hmem : (if w 0 0 then (1 : ℝ) else 0) ∈ B <;>
          simp [M, unhalvedL1Model, hmem]
      have hdiam := abs_integral_sub_le_half_diam_mul_tvDist (μ₁ := L₁) (μ₂ := L₂)
        (by simp [L₁, L₂]) hg_meas hg_Icc
      have hg₁ : ∫ x, g x ∂L₁ = 1 := by simp [L₁, hL_eq w₁, w₁, g]
      have hg₂ : ∫ x, g x ∂L₂ = 0 := by simp [L₂, hL_eq w₂, w₂, g]
      rw [hg₁, hg₂] at hdiam
      have hexp_lt : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith

private def initialStateCounterModel : InterferenceModel 2 1 Bool where
  graph _ := ⊥
  transition _ _ _ := resetMixtureKernel 1 (Measure.dirac false)
  isMarkov_transition _ _ _ := isMarkovKernel_resetMixtureKernel zero_le_one le_rfl _
  outcomeMean i t s u :=
    if u ⟨i, mem_neighborhood_self _ t i⟩ then (if s then 1 else 0)
    else (if s then 0 else 1)
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc i t s u := by
    cases s <;> cases u ⟨i, mem_neighborhood_self _ t i⟩ <;> exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

/-- Counterexample showing that under `M.IsRapidMixing 1` on `N = 2`, `T = 1`, the difference
`|M.ate f₁ - M.ate f₂|` attains `2`, strictly exceeding `(1 / (N * T)) * ∑_{t=0}^{T-1} exp(-t)`,
`(1 / T) * ∑_{t=0}^{T-1} exp(-t)`, and `(2 / T) * ∑_{t=1}^T exp(-t)`. -/
theorem exists_ate_initial_state_counterexample :
    ∃ (M : InterferenceModel 2 1 Bool) (f₁ f₂ : Measure Bool)
      (_ : IsProbabilityMeasure f₁) (_ : IsProbabilityMeasure f₂),
      M.IsRapidMixing 1 ∧
        (1 / ((2 : ℝ) * (1 : ℝ))) * ∑ t : Fin 1, Real.exp (-(t.val : ℝ) / 1) <
          |M.ate f₁ - M.ate f₂| ∧
        (1 / (1 : ℝ)) * ∑ t : Fin 1, Real.exp (-(t.val : ℝ) / 1) < |M.ate f₁ - M.ate f₂| ∧
        (2 / (1 : ℝ)) * ∑ t : Fin 1, Real.exp (-((t.val + 1 : ℕ) : ℝ) / 1) <
          |M.ate f₁ - M.ate f₂| := by
  let M := initialStateCounterModel
  have hm : M.IsRapidMixing 1 := by
    refine M.isRapidMixing_of_dobrushinCoeff_le zero_lt_one fun _ _ _ ↦ ?_
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1) zero_le_one le_rfl
      (Measure.dirac false)
    exact hdob.le.trans (by simp [(Real.exp_pos _).le])
  refine ⟨M, Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, hm, ?_⟩
  have hate_eval (b : Bool) : M.ate (Measure.dirac b) = if b then 1 else -1 := by
    rw [InterferenceModel.ate_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    repeat rw [M.integral_outcome_dirac]
    simp only [Fin.val_zero, M.unitTransitionFromTo_self, Measure.id_comp, integral_dirac]
    cases b <;> simp [M, initialStateCounterModel, localTreatment_apply] <;> norm_num
  rw [hate_eval true, hate_eval false]
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨by simp; norm_num, by simp; norm_num, ?_⟩
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.cast_one, div_one,
    Bool.false_eq_true, ↓reduceIte]
  have habs2 : |(1 : ℝ) - -1| = 2 := by norm_num
  rw [habs2]; linarith

/-! ### Section 2: Horvitz--Thompson Mean Absolute Deviation and Bias Factor 2 -/

private def madCounterModel : InterferenceModel 1 2 Bool where
  graph _ := ⊥
  transition _ _ _ := resetMixtureKernel 1 (Measure.dirac false)
  isMarkov_transition _ _ _ := isMarkovKernel_resetMixtureKernel zero_le_one le_rfl _
  outcomeMean _ _ _ _ := 1
  measurable_outcomeMean _ _ _ := measurable_const
  outcomeMean_mem_Icc _ _ _ _ := ⟨zero_le_one, le_rfl⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

private lemma exists_htEstimator_mad_and_zero_prob :
    ∃ (M : InterferenceModel 1 2 Bool) (V : VerticalDesign 1 2 2),
      M.IsRapidMixing 1 ∧
        2 * Real.exp (-(1 : ℝ) / 1) <
          ∫ ω, |htEstimator M V.design 1 ω - M.ate (Measure.dirac false)|
            ∂(M.jointMeasure (Measure.dirac false) V.design) ∧
        ∃ (D : Measure (TreatmentMatrix 1 2)) (_ : IsProbabilityMeasure D),
          2 * Real.exp (-(2 : ℝ) / 1) <
            |∫ ω, htEstimator M D 2 ω ∂(M.jointMeasure (Measure.dirac false) D) -
              M.ate (Measure.dirac false)| := by
  let M := madCounterModel
  let V : VerticalDesign 1 2 2 :=
    { blockLen_pos := by decide
      blockLen_dvd := ⟨1, rfl⟩
      partition := fun _ ↦ ⊤ }
  have hm : M.IsRapidMixing 1 := by
    refine M.isRapidMixing_of_dobrushinCoeff_le zero_lt_one fun _ _ _ ↦ ?_
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1) zero_le_one le_rfl
      (Measure.dirac false)
    exact hdob.le.trans (by simp [(Real.exp_pos _).le])
  have hate : M.ate (Measure.dirac false) = 0 := by
    rw [InterferenceModel.ate_def, Fin.sum_univ_one, Fin.sum_univ_two]
    repeat rw [M.integral_outcome_dirac]
    have hmean (t : Fin 2) (w : TreatmentMatrix 1 2) :
        ∫ s, M.outcomeMean 0 t s (localTreatment M.graph w t 0)
          ∂((M.unitTransitionFromTo w 0 0 t.val) ∘ₘ Measure.dirac false) = 1 := by
      change ∫ _, (1 : ℝ) ∂_ = 1
      rw [integral_const, probReal_univ, one_smul]
    simp only [hmean, sub_self, add_zero, mul_zero]
  have hae_out (w : TreatmentMatrix 1 2) (t : Fin 2) :
      M.outcome 0 t =ᵐ[M.jointMeasure (Measure.dirac false) (Measure.dirac w)] fun _ ↦ 1 := by
    have hmap : (M.jointMeasure (Measure.dirac false) (Measure.dirac w)).map (M.outcome 0 t) =
        Measure.dirac 1 := by
      rw [M.map_outcome_jointMeasure_dirac]
      ext s hs
      have hm_fn : Measurable (fun p : Bool × ℝ ↦
          M.outcomeMean 0 t p.1 (localTreatment M.graph w t 0) + p.2) :=
        ((M.measurable_outcomeMean 0 t _).comp measurable_fst).add measurable_snd
      rw [Measure.map_apply hm_fn hs]
      have hpre : ((fun p : Bool × ℝ ↦ M.outcomeMean 0 t p.1
          (localTreatment M.graph w t 0) + p.2) ⁻¹' s) = Set.univ ×ˢ ((1 + ·) ⁻¹' s) := by
        ext ⟨b, x⟩; simp [M, madCounterModel]
      have hn : M.noiseLaw 0 t = Measure.dirac 0 := rfl
      rw [hpre, Measure.prod_prod, measure_univ, one_mul, hn, Measure.dirac_apply' _
        (measurable_const_add 1 hs), Measure.dirac_apply' _ hs]
      by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
    rw [Filter.EventuallyEq, ae_iff]
    change (M.jointMeasure (Measure.dirac false) (Measure.dirac w))
      ((M.outcome 0 t) ⁻¹' ({1} : Set ℝ)ᶜ) = 0
    rw [← Measure.map_apply (M.measurable_outcome 0 t) (measurableSet_singleton 1).compl, hmap]
    simp
  have hprob (t : Fin 2) (a : Bool) : exposureProb M.graph V.design 1 0 t a = 1 / 2 := by
    rw [V.exposureProb_eq_half_pow]
    have hcard : ((stNeighborhood M.graph 1 0 t).image fun p ↦ V.clusterOf p.1 p.2).card = 1 := by
      refine le_antisymm ?_ (Finset.card_pos.mpr
        (Finset.Nonempty.image ⟨(0, t), self_mem_stNeighborhood M.graph 1 0 t⟩ _))
      have hu : Fintype.card V.Cluster = 1 := by
        rw [Fintype.card_sigma, Fin.sum_univ_one]
        change Fintype.card (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts = 1
        decide
      exact (Finset.card_le_univ _).trans_eq hu
    rw [hcard]; norm_num
  have hmad_int : Integrable (fun ω ↦ |htEstimator M V.design 1 ω - 0|)
      (M.jointMeasure (Measure.dirac false) V.design) :=
    (((memLp_two_htEstimator M (Measure.dirac false) V.design 1).integrable one_le_two).sub
      (integrable_const _)).abs
  have hmad : ∫ ω, |htEstimator M V.design 1 ω - M.ate (Measure.dirac false)|
      ∂(M.jointMeasure (Measure.dirac false) V.design) = 2 := by
    rw [hate, M.integral_jointMeasure_eq_sum (Measure.dirac false) V.design hmad_int]
    have hV_sum : ∀ w : TreatmentMatrix 1 2,
        V.design.real {w} * ∫ ω, |htEstimator M V.design 1 ω - 0|
          ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) =
        2 * V.design.real {w} := fun w ↦ by
      by_cases hVw : V.design.real {w} = 0
      · simp [hVw]
      · have hw_const : w 0 0 = w 0 1 := by
          have hne0 : V.design {w} ≠ 0 := fun h0 ↦ hVw (by simp [Measure.real, h0])
          rw [V.design_def, Measure.map_apply (measurable_of_countable _)
            (measurableSet_singleton w)] at hne0
          have hne_pre : (V.clusterAssign ⁻¹' {w}).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun he ↦ hne0 (by rw [he, measure_empty])
          obtain ⟨z, hz⟩ := hne_pre
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
          have h00 : w 0 0 = z (V.clusterOf 0 0) := by rw [← hz, V.clusterAssign_apply]
          have h01 : w 0 1 = z (V.clusterOf 0 1) := by rw [← hz, V.clusterAssign_apply]
          have htb : V.timeBlockIndex 0 = V.timeBlockIndex 1 := Fin.ext (by simp)
          have hcl : V.clusterOf 0 0 = V.clusterOf 0 1 := by
            rw [V.clusterOf_def, V.clusterOf_def]
            exact congrArg (fun k ↦ (⟨k, ⟨V.spatialBlockOf k 0,
              V.spatialBlockOf_mem_parts k 0⟩⟩ : V.Cluster)) htb
          rw [h00, h01, hcl]
        have hae_est : (fun ω ↦ |htEstimator M V.design 1 ω - 0|) =ᵐ[M.jointMeasure
            (Measure.dirac false) (Measure.dirac w)] fun _ ↦ (2 : ℝ) := by
          filter_upwards [M.ae_fst_jointMeasure_dirac (Measure.dirac false) w,
            hae_out w 0, hae_out w 1] with ω hfst ho0 ho1
          simp only [sub_zero, htEstimator_apply, Fin.sum_univ_one, Fin.sum_univ_two,
            htTerm_apply, htUnitOutcome_apply, hfst, ho0, ho1, hprob]
          have hex0 (a : Bool) : w ∈ exposureEvent M.graph 1 0 0 a ↔ w 0 0 = a := by
            simp only [mem_exposureEvent_iff]
            refine ⟨fun h ↦ h (0, 0) (self_mem_stNeighborhood _ _ _ _), fun ha p hp ↦ ?_⟩
            have hp1 : p.1 = 0 := Subsingleton.elim _ _
            have hp2 : p.2 = 0 :=
              Fin.ext (Nat.eq_zero_of_le_zero (mem_stNeighborhood_iff.mp hp).2.1)
            rw [hp1, hp2, ha]
          have hex1 (a : Bool) : w ∈ exposureEvent M.graph 1 0 1 a ↔ w 0 0 = a := by
            simp only [mem_exposureEvent_iff]
            refine ⟨fun h ↦ h (0, 0) (mem_stNeighborhood_iff.mpr ⟨by decide, by decide,
              mem_neighborhood_self _ _ _⟩), fun ha ⟨p1, p2⟩ _ ↦ ?_⟩
            rw [Subsingleton.elim p1 0]
            fin_cases p2 <;> simp [ha, hw_const.symm]
          cases hb : w 0 0
          · have ht0 : w ∉ exposureEvent M.graph 1 0 0 true := by rw [hex0]; simp [hb]
            have hf0 : w ∈ exposureEvent M.graph 1 0 0 false := (hex0 false).mpr hb
            have ht1 : w ∉ exposureEvent M.graph 1 0 1 true := by rw [hex1]; simp [hb]
            have hf1 : w ∈ exposureEvent M.graph 1 0 1 false := (hex1 false).mpr hb
            simp [exposureIndicator_of_notMem ht0, exposureIndicator_of_mem hf0,
              exposureIndicator_of_notMem ht1, exposureIndicator_of_mem hf1]
            norm_num
          · have ht0 : w ∈ exposureEvent M.graph 1 0 0 true := (hex0 true).mpr hb
            have hf0 : w ∉ exposureEvent M.graph 1 0 0 false := by rw [hex0]; simp [hb]
            have ht1 : w ∈ exposureEvent M.graph 1 0 1 true := (hex1 true).mpr hb
            have hf1 : w ∉ exposureEvent M.graph 1 0 1 false := by rw [hex1]; simp [hb]
            simp [exposureIndicator_of_mem ht0, exposureIndicator_of_notMem hf0,
              exposureIndicator_of_mem ht1, exposureIndicator_of_notMem hf1]
            norm_num
        rw [integral_congr_ae hae_est, integral_const, probReal_univ]; ring
    simp_rw [hV_sum, ← Finset.mul_sum, sum_measureReal_singleton univ, coe_univ, probReal_univ,
      mul_one]
  refine ⟨M, V, hm, ?_, ?_⟩
  · rw [hmad]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 : ℝ) / 1 < 0)]
  · let D : Measure (TreatmentMatrix 1 2) := Measure.dirac (allTreatmentMatrix 1 2 true)
    refine ⟨D, inferInstance, ?_⟩
    have hp_true (t : Fin 2) : exposureProb M.graph D 2 0 t true = 1 := by
      rw [exposureProb_def]
      have hmem : allTreatmentMatrix 1 2 true ∈ exposureEvent M.graph 2 0 t true :=
        mem_exposureEvent_iff.mpr fun _ _ ↦ rfl
      rw [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_mem hmem]
      simp
    have hp_false (t : Fin 2) : exposureProb M.graph D 2 0 t false = 0 := by
      rw [exposureProb_def]
      have hnot : allTreatmentMatrix 1 2 true ∉ exposureEvent M.graph 2 0 t false := by
        intro hmem
        have := mem_exposureEvent_iff.mp hmem (0, t) (self_mem_stNeighborhood _ _ _ _)
        cases this
      rw [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem hnot]
      simp
    have hint_D : ∫ ω, htEstimator M D 2 ω ∂(M.jointMeasure (Measure.dirac false) D) = 1 := by
      have hae : htEstimator M D 2 =ᵐ[M.jointMeasure (Measure.dirac false) D]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [M.ae_fst_jointMeasure_dirac (Measure.dirac false)
          (allTreatmentMatrix 1 2 true), hae_out (allTreatmentMatrix 1 2 true) 0,
          hae_out (allTreatmentMatrix 1 2 true) 1] with ω hfst ho0 ho1
        have ht0 : allTreatmentMatrix 1 2 true ∈ exposureEvent M.graph 2 0 0 true :=
          mem_exposureEvent_iff.mpr fun _ _ ↦ rfl
        have ht1 : allTreatmentMatrix 1 2 true ∈ exposureEvent M.graph 2 0 1 true :=
          mem_exposureEvent_iff.mpr fun _ _ ↦ rfl
        simp only [htEstimator_apply, Fin.sum_univ_one, Fin.sum_univ_two, htTerm_apply,
          htUnitOutcome_apply, hfst, ho0, ho1, hp_true, hp_false,
          exposureIndicator_of_mem ht0, exposureIndicator_of_mem ht1, div_zero, zero_mul, sub_zero]
        norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [hint_D, hate, sub_zero, abs_one]
    have hexp2 : 2 < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexp_neg2 : Real.exp (-(2 : ℝ) / 1) < 1 / 2 := by
      have hneg : (-(2 : ℝ) / 1) = -(2 : ℝ) := by ring
      rw [hneg, Real.exp_neg, inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hexp2
    linarith

private def threeAgree (w : TreatmentMatrix 3 4) (τ : Fin 4) : Bool :=
  (w 0 τ == w 1 τ) && (w 1 τ == w 2 τ)

private lemma mem_neighborhood_top {N T : ℕ} (t : Fin T) (i j : Fin N) :
    j ∈ neighborhood (fun _ ↦ ⊤) t i := by
  by_cases h : j = i
  · subst h; exact mem_neighborhood_self _ _ _
  · exact mem_neighborhood_iff.mpr (Or.inr (Ne.symm h))

private def biasFactorModel : InterferenceModel 3 4 Bool where
  graph _ := ⊤
  transition _ t u :=
    resetMixtureKernel 1 (Measure.dirac
      ((u ⟨0, mem_neighborhood_top t _ 0⟩ == u ⟨1, mem_neighborhood_top t _ 1⟩) &&
       (u ⟨1, mem_neighborhood_top t _ 1⟩ == u ⟨2, mem_neighborhood_top t _ 2⟩)))
  isMarkov_transition _ _ _ := isMarkovKernel_resetMixtureKernel zero_le_one le_rfl _
  outcomeMean i t s u :=
    if s then (if u ⟨i, mem_neighborhood_self _ t i⟩ then 0 else 1)
    else (if u ⟨i, mem_neighborhood_self _ t i⟩ then 1 else 0)
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc i t s u := by
    cases s <;> cases u ⟨i, mem_neighborhood_self _ t i⟩ <;> exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

private def biasFactorDesign : VerticalDesign 3 4 1 where
  blockLen_pos := by decide
  blockLen_dvd := ⟨4, by ring⟩
  partition _ := ⊥

private lemma biasFactor_stNeighborhood (i : Fin 3) (t : Fin 4) :
    stNeighborhood biasFactorModel.graph 0 i t = univ ×ˢ {t} := by
  ext ⟨j, τ⟩
  simp only [mem_stNeighborhood_iff, mem_product, mem_univ, true_and, mem_singleton]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ Fin.ext (by omega), fun h ↦ ?_⟩
  subst h
  exact ⟨Nat.sub_le _ _, le_rfl, mem_neighborhood_top τ i j⟩

private lemma biasFactor_exposureProb (i : Fin 3) (t : Fin 4) (a : Bool) :
    exposureProb biasFactorModel.graph biasFactorDesign.design 0 i t a = 1 / 8 := by
  rw [biasFactorDesign.exposureProb_eq_half_pow, biasFactor_stNeighborhood]
  have himg : ((univ : Finset (Fin 3)) ×ˢ ({t} : Finset (Fin 4))).image
      (fun p ↦ biasFactorDesign.clusterOf p.1 p.2) =
      (univ : Finset (Fin 3)).image (fun j ↦ biasFactorDesign.clusterOf j t) := by
    ext c; simp
  rw [himg, Finset.card_image_of_injective]
  · norm_num
  · intro j₁ j₂ hcl
    let P := biasFactorDesign.partition (biasFactorDesign.timeBlockIndex t)
    have hP : P = ⊥ := rfl
    have hpart : P.part j₁ = P.part j₂ := by
      dsimp only at hcl
      have h := congrArg (fun c : biasFactorDesign.Cluster ↦ c.2.1) hcl
      rw [VerticalDesign.clusterOf_def, VerticalDesign.clusterOf_def] at h
      dsimp only at h
      rwa [VerticalDesign.spatialBlockOf_def, VerticalDesign.spatialBlockOf_def] at h
    have hj₁ : j₁ ∈ P.part j₂ := hpart ▸ P.mem_part (mem_univ j₁)
    have hj₂ : j₂ ∈ P.part j₂ := P.mem_part (mem_univ j₂)
    have hmemP : P.part j₂ ∈ (⊥ : Finpartition (univ : Finset (Fin 3))).parts :=
      hP ▸ P.part_mem.mpr (mem_univ j₂)
    rcases Finpartition.mem_bot_iff.mp hmemP with ⟨u, _, hu⟩
    rw [← hu, mem_singleton] at hj₁ hj₂
    exact hj₁.trans hj₂.symm

private lemma biasFactor_state_eval (w : TreatmentMatrix 3 4) (i : Fin 3) (t : Fin 4) :
    (biasFactorModel.unitTransitionFromTo w i 0 t.val) ∘ₘ Measure.dirac true =
      if t.val = 0 then Measure.dirac true
      else Measure.dirac (threeAgree w ⟨t.val - 1, by omega⟩) := by
  split_ifs with h0
  · rw [h0, biasFactorModel.unitTransitionFromTo_self, Measure.id_comp]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hklt : k < 4 := by omega
    have hsub : (⟨t.val - 1, by omega⟩ : Fin 4) = ⟨k, hklt⟩ := by ext; simp [hk]
    rw [hsub, hk, biasFactorModel.unitTransitionFromTo_succ_of_le w i (Nat.zero_le k) hklt,
      ← Measure.comp_assoc]
    have htr : biasFactorModel.transition i ⟨k, hklt⟩
        (localTreatment biasFactorModel.graph w ⟨k, hklt⟩ i) =
        resetMixtureKernel 1 (Measure.dirac (threeAgree w ⟨k, hklt⟩)) := rfl
    rw [htr, resetMixtureKernel_comp]
    simp only [sub_self, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one,
      one_mul, measure_univ, one_smul]

private lemma biasFactor_outcome_integral_zero (w : TreatmentMatrix 3 4) (i : Fin 3) :
    ∫ ω, biasFactorModel.outcome i 0 ω
        ∂(biasFactorModel.jointMeasure (Measure.dirac true) (Measure.dirac w)) =
      if w i 0 then 0 else 1 := by
  rw [biasFactorModel.integral_outcome_dirac, biasFactor_state_eval w i 0]
  cases hw : w i 0 <;> simp [biasFactorModel, localTreatment_apply, hw]

private lemma biasFactor_outcome_integral_pos (w : TreatmentMatrix 3 4) (i : Fin 3)
    {t : Fin 4} (ht0 : t.val ≠ 0) :
    ∫ ω, biasFactorModel.outcome i t ω
        ∂(biasFactorModel.jointMeasure (Measure.dirac true) (Measure.dirac w)) =
      if threeAgree w ⟨t.val - 1, by omega⟩ then (if w i t then 0 else 1)
      else (if w i t then 1 else 0) := by
  rw [biasFactorModel.integral_outcome_dirac, biasFactor_state_eval w i t]
  simp only [ht0, ↓reduceIte, integral_dirac]
  cases hagg : threeAgree w ⟨t.val - 1, by omega⟩ <;> cases hw : w i t <;>
    simp [biasFactorModel, localTreatment_apply, hw]

private lemma biasFactor_threeAgree_iff (τ : Fin 4) (w : TreatmentMatrix 3 4) :
    threeAgree w τ = true ↔
      w ∈ exposureEvent biasFactorModel.graph 0 0 τ true ∨
        w ∈ exposureEvent biasFactorModel.graph 0 0 τ false := by
  have hex (b : Bool) : w ∈ exposureEvent biasFactorModel.graph 0 0 τ b ↔
      ∀ j : Fin 3, w j τ = b := by
    rw [mem_exposureEvent_iff, biasFactor_stNeighborhood 0 τ]; simp
  have hall (b : Bool) : (∀ j : Fin 3, w j τ = b) ↔
      (w 0 τ = b ∧ w 1 τ = b ∧ w 2 τ = b) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩
  rw [hex, hex, hall true, hall false, threeAgree]
  cases w 0 τ <;> cases w 1 τ <;> cases w 2 τ <;> decide

private lemma biasFactor_htTerm_integral (i : Fin 3) (t : Fin 4) :
    ∫ ω, htUnitOutcome biasFactorModel biasFactorDesign.design 0 i t true ω
        ∂(biasFactorModel.jointMeasure (Measure.dirac true) biasFactorDesign.design) -
      ∫ ω, htUnitOutcome biasFactorModel biasFactorDesign.design 0 i t false ω
        ∂(biasFactorModel.jointMeasure (Measure.dirac true) biasFactorDesign.design) =
      if t.val = 0 then -1 else 1 / 2 := by
  let M₃ := biasFactorModel
  let V₃ := biasFactorDesign
  rw [integral_htUnitOutcome_eq_cond_sum, integral_htUnitOutcome_eq_cond_sum]
  split_ifs with ht0
  · have ht_eq : t = 0 := Fin.ext ht0
    subst ht_eq
    have htrue_zero : ∑ w : TreatmentMatrix 3 4,
        exposureIndicator M₃.graph 0 i 0 true w *
          (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i 0 true) *
          ∫ ω, M₃.outcome i 0 ω ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ exposureEvent M₃.graph 0 i 0 true
      · have hwi : w i 0 = true :=
          mem_exposureEvent_iff.mp hw (i, 0) (self_mem_stNeighborhood _ _ _ _)
        rw [biasFactor_outcome_integral_zero w i]; simp [hwi]
      · simp [exposureIndicator_of_notMem hw]
    have hfalse_one : ∑ w : TreatmentMatrix 3 4,
        exposureIndicator M₃.graph 0 i 0 false w *
          (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i 0 false) *
          ∫ ω, M₃.outcome i 0 ω ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w)) = 1 := by
      have hcongr (w : TreatmentMatrix 3 4) :
          exposureIndicator M₃.graph 0 i 0 false w *
            (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i 0 false) *
            ∫ ω, M₃.outcome i 0 ω ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w)) =
          exposureIndicator M₃.graph 0 i 0 false w * V₃.design.real {w} / (1 / 8) := by
        rw [biasFactor_exposureProb]
        by_cases hw : w ∈ exposureEvent M₃.graph 0 i 0 false
        · have hwi : w i 0 = false :=
            mem_exposureEvent_iff.mp hw (i, 0) (self_mem_stNeighborhood _ _ _ _)
          rw [biasFactor_outcome_integral_zero w i]; simp [hwi]; ring
        · simp [exposureIndicator_of_notMem hw]
      simp_rw [hcongr, ← Finset.sum_div]
      classical
      let s := (univ : Finset (TreatmentMatrix 3 4)).filter
        fun w ↦ w ∈ exposureEvent M₃.graph 0 i 0 false
      have h1 : (∑ w : TreatmentMatrix 3 4,
          exposureIndicator M₃.graph 0 i 0 false w * V₃.design.real {w}) =
          ∑ w ∈ s, V₃.design.real {w} := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun w _ ↦ by
          by_cases hw : w ∈ exposureEvent M₃.graph 0 i 0 false <;> simp [hw]
      have h2 : (s : Set (TreatmentMatrix 3 4)) = exposureEvent M₃.graph 0 i 0 false := by
        ext w; simp [s]
      rw [h1, sum_measureReal_singleton s, h2, ← exposureProb_def, biasFactor_exposureProb]
      norm_num
    rw [htrue_zero, hfalse_one]; norm_num
  · let tprev : Fin 4 := ⟨t.val - 1, by omega⟩
    have htprev_eq : tprev.val + 1 = t.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
    have hlit : lastInteractionTime V₃ M₃.graph i 0 tprev + 0 ≤ t.val := by
      have hle := lastInteractionTime_le_add_blockLen V₃ M₃.graph i 0 tprev
      omega
    let Pt := exposureEvent M₃.graph 0 0 tprev true
    let Pf := exposureEvent M₃.graph 0 0 tprev false
    have harm_calc (a : Bool) :
        ∑ w : TreatmentMatrix 3 4,
          exposureIndicator M₃.graph 0 i t a w *
            (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i t a) *
            ∫ ω, M₃.outcome i t ω ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w)) =
          if a then 3 / 4 else 1 / 4 := by
      classical
      let Ea := exposureEvent M₃.graph 0 i t a
      have hdisj_P : Disjoint (Ea ∩ Pt) (Ea ∩ Pf) := by
        rw [Set.disjoint_iff]
        rintro w ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
        have ht_w := mem_exposureEvent_iff.mp h1 (0, tprev) (self_mem_stNeighborhood _ _ _ _)
        have hf_w := mem_exposureEvent_iff.mp h2 (0, tprev) (self_mem_stNeighborhood _ _ _ _)
        rw [ht_w] at hf_w; cases hf_w
      have hmeas_union : V₃.design.real ((Ea ∩ Pt) ∪ (Ea ∩ Pf)) = 1 / 32 := by
        rw [measureReal_union hdisj_P MeasurableSet.of_discrete,
          verticalDesign_real_inter_exposureEvent_eq V₃ M₃.graph 0 hlit a true,
          verticalDesign_real_inter_exposureEvent_eq V₃ M₃.graph 0 hlit a false,
          biasFactor_exposureProb, biasFactor_exposureProb, biasFactor_exposureProb]
        norm_num
      have hmeas_Ea : V₃.design.real Ea = 1 / 8 := by
        rw [← exposureProb_def, biasFactor_exposureProb]
      have hmeas_diff : V₃.design.real (Ea \ (Pt ∪ Pf)) = 3 / 32 := by
        have heq_sub : Ea \ (Pt ∪ Pf) = Ea \ ((Ea ∩ Pt) ∪ (Ea ∩ Pf)) := by
          ext w; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
        have hsub_u : (Ea ∩ Pt) ∪ (Ea ∩ Pf) ⊆ Ea := fun w hw ↦ by
          rcases hw with h | h <;> exact h.1
        rw [heq_sub, measureReal_sdiff hsub_u MeasurableSet.of_discrete, hmeas_Ea, hmeas_union]
        norm_num
      cases a
      · let U : Set (TreatmentMatrix 3 4) := (Ea ∩ Pt) ∪ (Ea ∩ Pf)
        let sFin := (univ : Finset (TreatmentMatrix 3 4)).filter (· ∈ U)
        have hsum_eq : (∑ w : TreatmentMatrix 3 4,
            exposureIndicator M₃.graph 0 i t false w *
              (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i t false) *
              ∫ ω, M₃.outcome i t ω
                ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w))) =
            8 * ∑ w ∈ sFin, V₃.design.real {w} := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [biasFactor_exposureProb, biasFactor_outcome_integral_pos w i ht0]
          change _ = if w ∈ U then 8 * V₃.design.real {w} else 0
          by_cases hwEa : w ∈ Ea
          · have hwi : w i t = false :=
              mem_exposureEvent_iff.mp hwEa (i, t) (self_mem_stNeighborhood _ _ _ _)
            rw [exposureIndicator_of_mem hwEa, hwi]
            cases hagg : threeAgree w tprev
            · have hnotU : w ∉ U := fun hU ↦ by
                have htrue := (biasFactor_threeAgree_iff tprev w).mpr (hU.imp And.right And.right)
                rw [hagg] at htrue; cases htrue
              simp [hnotU]
            · have hmemU : w ∈ U := by
                rcases (biasFactor_threeAgree_iff tprev w).mp hagg with h1 | h2
                · exact Or.inl ⟨hwEa, h1⟩
                · exact Or.inr ⟨hwEa, h2⟩
              simp [hmemU]; ring
          · have hnotU : w ∉ U := fun hU ↦ hwEa <| by
              rcases hU with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
            simp [hnotU, exposureIndicator_of_notMem hwEa]
        have hsFin_coe : (sFin : Set (TreatmentMatrix 3 4)) = U := by
          ext w; simp [sFin]
        rw [hsum_eq, sum_measureReal_singleton sFin, hsFin_coe, hmeas_union]; norm_num
      · let Dset : Set (TreatmentMatrix 3 4) := Ea \ (Pt ∪ Pf)
        let sFin := (univ : Finset (TreatmentMatrix 3 4)).filter (· ∈ Dset)
        have hsum_eq : (∑ w : TreatmentMatrix 3 4,
            exposureIndicator M₃.graph 0 i t true w *
              (V₃.design.real {w} / exposureProb M₃.graph V₃.design 0 i t true) *
              ∫ ω, M₃.outcome i t ω
                ∂(M₃.jointMeasure (Measure.dirac true) (Measure.dirac w))) =
            8 * ∑ w ∈ sFin, V₃.design.real {w} := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [biasFactor_exposureProb, biasFactor_outcome_integral_pos w i ht0]
          change _ = if w ∈ Dset then 8 * V₃.design.real {w} else 0
          by_cases hwEa : w ∈ Ea
          · have hwi : w i t = true :=
              mem_exposureEvent_iff.mp hwEa (i, t) (self_mem_stNeighborhood _ _ _ _)
            rw [exposureIndicator_of_mem hwEa, hwi]
            cases hagg : threeAgree w tprev
            · have hmemD : w ∈ Dset := ⟨hwEa, fun hp ↦ by
                have htrue := (biasFactor_threeAgree_iff tprev w).mpr hp
                rw [hagg] at htrue; cases htrue⟩
              simp [hmemD]; ring
            · have hnotD : w ∉ Dset := fun hd ↦ hd.2 ((biasFactor_threeAgree_iff tprev w).mp hagg)
              simp [hnotD]
          · have hnotD : w ∉ Dset := fun hd ↦ hwEa hd.1
            simp [hnotD, exposureIndicator_of_notMem hwEa]
        have hsFin_coe : (sFin : Set (TreatmentMatrix 3 4)) = Dset := by
          ext w; simp [sFin]
        rw [hsum_eq, sum_measureReal_singleton sFin, hsFin_coe, hmeas_diff]; norm_num
    rw [harm_calc true, harm_calc false]; norm_num

/-- Counterexample showing three sharp aspects of the Horvitz--Thompson bias proposition:
(1) on a vertical design `V : VerticalDesign 1 2 2` under `IsRapidMixing 1`, the mean absolute
deviation `∫ |htEstimator - ate|` equals `2 > 2 * exp(-1 / 1) > exp(-1 / 1)`;
(2) on an arbitrary design `D` with zero exposure probability on one arm, `|∫ htEstimator - ate|`
equals `1 > 2 * exp(-2 / 1)`; and
(3) on a vertical design `V₃ : VerticalDesign 3 4 1` under `IsRapidMixing 1` at `r = 0`,
`|∫ htEstimator - ate| = 9 / 8 > exp(-0 / 1)`, showing the factor `2` in `2 * exp(-r / tMix)` is
strictly required even for vertical designs. -/
theorem exists_htEstimator_mad_and_bias_counterexample :
    (∃ (M : InterferenceModel 1 2 Bool) (V : VerticalDesign 1 2 2),
      M.IsRapidMixing 1 ∧
        2 * Real.exp (-(1 : ℝ) / 1) <
          ∫ ω, |htEstimator M V.design 1 ω - M.ate (Measure.dirac false)|
            ∂(M.jointMeasure (Measure.dirac false) V.design) ∧
        ∃ (D : Measure (TreatmentMatrix 1 2)) (_ : IsProbabilityMeasure D),
          2 * Real.exp (-(2 : ℝ) / 1) <
            |∫ ω, htEstimator M D 2 ω ∂(M.jointMeasure (Measure.dirac false) D) -
              M.ate (Measure.dirac false)|) ∧
    (∃ (M₃ : InterferenceModel 3 4 Bool) (V₃ : VerticalDesign 3 4 1),
      M₃.IsRapidMixing 1 ∧
        Real.exp (-(0 : ℝ) / 1) <
          |∫ ω, htEstimator M₃ V₃.design 0 ω ∂(M₃.jointMeasure (Measure.dirac true) V₃.design) -
            M₃.ate (Measure.dirac true)|) := by
  refine ⟨exists_htEstimator_mad_and_zero_prob, ?_⟩
  have hm₃ : biasFactorModel.IsRapidMixing 1 := by
    refine biasFactorModel.isRapidMixing_of_dobrushinCoeff_le zero_lt_one fun i t u ↦ ?_
    let b := (u ⟨0, mem_neighborhood_top t i 0⟩ == u ⟨1, mem_neighborhood_top t i 1⟩) &&
      (u ⟨1, mem_neighborhood_top t i 1⟩ == u ⟨2, mem_neighborhood_top t i 2⟩)
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1) zero_le_one le_rfl
      (Measure.dirac b)
    exact hdob.le.trans (by simp [(Real.exp_pos _).le])
  refine ⟨biasFactorModel, biasFactorDesign, hm₃, ?_⟩
  have hate₃ : biasFactorModel.ate (Measure.dirac true) = -1 := by
    rw [InterferenceModel.ate_def]
    have hterm (i : Fin 3) (t : Fin 4) :
        ∫ ω, biasFactorModel.outcome i t ω ∂(biasFactorModel.jointMeasure (Measure.dirac true)
            (Measure.dirac (allTreatmentMatrix 3 4 true))) -
          ∫ ω, biasFactorModel.outcome i t ω ∂(biasFactorModel.jointMeasure (Measure.dirac true)
            (Measure.dirac (allTreatmentMatrix 3 4 false))) = -1 := by
      by_cases ht0 : t.val = 0
      · have hteq : t = 0 := Fin.ext ht0
        subst hteq
        rw [biasFactor_outcome_integral_zero, biasFactor_outcome_integral_zero]
        simp
      · rw [biasFactor_outcome_integral_pos _ i ht0, biasFactor_outcome_integral_pos _ i ht0]
        simp [threeAgree]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hint_est : ∫ ω, htEstimator biasFactorModel biasFactorDesign.design 0 ω
      ∂(biasFactorModel.jointMeasure (Measure.dirac true) biasFactorDesign.design) = 1 / 8 := by
    rw [htEstimator_def, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (memLp_finsetSum univ fun t _ ↦
        memLp_two_htTerm biasFactorModel (Measure.dirac true)
          biasFactorDesign.design 0 i t).integrable one_le_two]
    have hi_sum (i : Fin 3) :
        ∫ a, (∑ t : Fin 4, htTerm biasFactorModel biasFactorDesign.design 0 i t a)
          ∂(biasFactorModel.jointMeasure (Measure.dirac true) biasFactorDesign.design) = 1 / 2 := by
      rw [integral_finsetSum _ fun t _ ↦
        (memLp_two_htTerm biasFactorModel (Measure.dirac true)
          biasFactorDesign.design 0 i t).integrable one_le_two]
      have ht_rw (t : Fin 4) :
          ∫ a, htTerm biasFactorModel biasFactorDesign.design 0 i t a
              ∂(biasFactorModel.jointMeasure (Measure.dirac true) biasFactorDesign.design) =
            if t.val = 0 then -1 else 1 / 2 := by
        rw [htTerm_def, integral_sub
          ((memLp_two_htUnitOutcome biasFactorModel (Measure.dirac true)
            biasFactorDesign.design 0 i t true).integrable one_le_two)
          ((memLp_two_htUnitOutcome biasFactorModel (Measure.dirac true)
            biasFactorDesign.design 0 i t false).integrable one_le_two),
          biasFactor_htTerm_integral i t]
      simp_rw [ht_rw]
      rw [Fin.sum_univ_four]; norm_num
    simp_rw [hi_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hint_est, hate₃]; simp; norm_num

/-! ### Section 3: Last-Interaction-Time Exponent and Conditional Covariance Bounds -/

private def litCounterModel : InterferenceModel 1 4 Bool where
  graph _ := ⊥
  transition i τ u := resetMixtureKernel 1 (Measure.dirac (u ⟨i, mem_neighborhood_self _ τ i⟩))
  isMarkov_transition _ _ _ := isMarkovKernel_resetMixtureKernel zero_le_one le_rfl _
  outcomeMean i τ s u :=
    if τ.val = 0 then (if u ⟨i, mem_neighborhood_self _ τ i⟩ then 1 else 0)
    else (if s && u ⟨i, mem_neighborhood_self _ τ i⟩ then 1 else 0)
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc _ _ _ _ := by split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

private def litCounterDesign : VerticalDesign 1 4 2 where
  blockLen_pos := by decide
  blockLen_dvd := ⟨2, rfl⟩
  partition _ := ⊤

private lemma litCounter_stNeighborhood (τ : Fin 4) :
    stNeighborhood litCounterModel.graph 0 0 τ = {(0, τ)} := by
  ext ⟨j, s⟩
  simp only [mem_stNeighborhood_iff, mem_singleton, Prod.ext_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨Subsingleton.elim _ _, Fin.ext (by omega)⟩, fun ⟨hj, hs⟩ ↦ ?_⟩
  subst hj; subst hs; exact ⟨Nat.sub_le _ _, le_rfl, mem_neighborhood_self _ _ _⟩

private lemma litCounter_exposureProb (τ : Fin 4) (a : Bool) :
    exposureProb litCounterModel.graph litCounterDesign.design 0 0 τ a = 1 / 2 := by
  rw [litCounterDesign.exposureProb_eq_half_pow, litCounter_stNeighborhood τ]; simp

private lemma litCounter_cov_eq_half :
    cov[htTerm litCounterModel litCounterDesign.design 0 0 2,
        htTerm litCounterModel litCounterDesign.design 0 0 0;
        litCounterModel.jointMeasure (Measure.dirac false) litCounterDesign.design] = 1 / 2 := by
  let M := litCounterModel
  let V := litCounterDesign
  let t' : Fin 4 := 0
  let t : Fin 4 := 2
  have hex_iff (τ : Fin 4) (a : Bool) (w : TreatmentMatrix 1 4) :
      w ∈ exposureEvent M.graph 0 0 τ a ↔ w 0 τ = a := by
    rw [mem_exposureEvent_iff, litCounter_stNeighborhood τ]; simp
  have hstate2 (w : TreatmentMatrix 1 4) :
      (M.unitTransitionFromTo w 0 0 2) ∘ₘ Measure.dirac false = Measure.dirac (w 0 1) := by
    rw [M.unitTransitionFromTo_succ_of_le w 0 (Nat.zero_le 1) (by decide : 1 < 4),
      ← Measure.comp_assoc]
    have htr : M.transition 0 ⟨1, by decide⟩ (localTreatment M.graph w ⟨1, by decide⟩ 0) =
        resetMixtureKernel 1 (Measure.dirac (w 0 1)) := rfl
    rw [htr, resetMixtureKernel_comp]
    simp only [sub_self, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one,
      one_mul, measure_univ, one_smul]
  have hae_out (w : TreatmentMatrix 1 4) (τ : Fin 4) :
      M.outcome 0 τ =ᵐ[M.jointMeasure (Measure.dirac false) (Measure.dirac w)]
        fun _ ↦ ∫ ω, M.outcome 0 τ ω ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) := by
    have hdet : ∃ s₀ : Bool,
        (M.unitTransitionFromTo w 0 0 τ.val) ∘ₘ Measure.dirac false = Measure.dirac s₀ := by
      rcases hk : τ.val with _ | k
      · exact ⟨false, by simp⟩
      · have hklt : k < 4 := by omega
        refine ⟨w 0 ⟨k, hklt⟩, ?_⟩
        rw [M.unitTransitionFromTo_succ_of_le w 0 (Nat.zero_le k) hklt, ← Measure.comp_assoc]
        have htr : M.transition 0 ⟨k, hklt⟩ (localTreatment M.graph w ⟨k, hklt⟩ 0) =
            resetMixtureKernel 1 (Measure.dirac (w 0 ⟨k, hklt⟩)) := rfl
        rw [htr, resetMixtureKernel_comp]
        simp only [sub_self, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one,
          one_mul, measure_univ, one_smul]
    obtain ⟨s₀, hs₀⟩ := hdet
    let val : ℝ := M.outcomeMean 0 τ s₀ (localTreatment M.graph w τ 0)
    have hint_v : ∫ ω, M.outcome 0 τ ω
        ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) = val := by
      rw [M.integral_outcome_dirac, hs₀]; simp [val]
    rw [hint_v]
    have hmap : (M.jointMeasure (Measure.dirac false) (Measure.dirac w)).map (M.outcome 0 τ) =
        Measure.dirac val := by
      rw [M.map_outcome_jointMeasure_dirac, hs₀]
      have hn : M.noiseLaw 0 τ = Measure.dirac 0 := rfl
      have hm_fn : Measurable (fun p : Bool × ℝ ↦
          M.outcomeMean 0 τ p.1 (localTreatment M.graph w τ 0) + p.2) :=
        ((M.measurable_outcomeMean 0 τ _).comp measurable_fst).add measurable_snd
      rw [hn, Measure.dirac_prod_dirac]
      ext B hB
      rw [Measure.map_apply hm_fn hB, Measure.dirac_apply' _ hB,
        Measure.dirac_apply' _ (hm_fn hB)]
      by_cases hmem : val ∈ B <;> simp [val, hmem]
    rw [Filter.EventuallyEq, ae_iff]
    change (M.jointMeasure (Measure.dirac false) (Measure.dirac w))
      ((M.outcome 0 τ) ⁻¹' ({val} : Set ℝ)ᶜ) = 0
    rw [← Measure.map_apply (M.measurable_outcome 0 τ) (measurableSet_singleton val).compl, hmap]
    simp
  rw [lotc_fst_jointMeasure M (Measure.dirac false) V.design
    (memLp_two_htTerm M (Measure.dirac false) V.design 0 0 t)
    (memLp_two_htTerm M (Measure.dirac false) V.design 0 0 t')]
  have hdirac_cov (w : TreatmentMatrix 1 4) :
      cov[htTerm M V.design 0 0 t, htTerm M V.design 0 0 t';
        M.jointMeasure (Measure.dirac false) (Measure.dirac w)] = 0 := by
    have hc1 : htTerm M V.design 0 0 t =ᵐ[M.jointMeasure (Measure.dirac false) (Measure.dirac w)]
        fun _ ↦ (exposureIndicator M.graph 0 0 t true w / (1 / 2) -
          exposureIndicator M.graph 0 0 t false w / (1 / 2)) *
          ∫ ω, M.outcome 0 t ω ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) := by
      filter_upwards [M.ae_fst_jointMeasure_dirac (Measure.dirac false) w, hae_out w t]
        with ω hfst ho
      simp only [htTerm_apply, htUnitOutcome_apply, hfst]
      rw [ho, litCounter_exposureProb t true, litCounter_exposureProb t false]
      ring
    rw [covariance_congr_ae hc1 EventuallyEq.rfl, covariance_const_left]
  simp_rw [hdirac_cov, mul_zero, Finset.sum_const_zero, zero_add]
  let g₂ : TreatmentMatrix 1 4 → ℝ := fun w ↦
    ∫ ω, htTerm M V.design 0 0 t ω ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w))
  let g₀ : TreatmentMatrix 1 4 → ℝ := fun w ↦
    ∫ ω, htTerm M V.design 0 0 t' ω ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w))
  have hg₂_eq (w : TreatmentMatrix 1 4) : g₂ w = if w 0 1 && w 0 2 then 2 else 0 := by
    simp only [g₂]
    have hint_t : ∫ ω, M.outcome 0 t ω
        ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) =
        if w 0 1 && w 0 2 then 1 else 0 := by
      rw [M.integral_outcome_dirac]
      simp only [t, Fin.val_two]
      rw [hstate2 w]
      cases w 0 1 <;> cases hw2 : w 0 2 <;>
        simp [M, litCounterModel, localTreatment_apply, hw2]
    have hc1 : htTerm M V.design 0 0 t =ᵐ[M.jointMeasure (Measure.dirac false) (Measure.dirac w)]
        fun _ ↦ (exposureIndicator M.graph 0 0 t true w / (1 / 2) -
          exposureIndicator M.graph 0 0 t false w / (1 / 2)) *
          (if w 0 1 && w 0 2 then (1 : ℝ) else 0) := by
      filter_upwards [M.ae_fst_jointMeasure_dirac (Measure.dirac false) w, hae_out w t]
        with ω hfst ho
      simp only [htTerm_apply, htUnitOutcome_apply, hfst]
      rw [ho, hint_t, litCounter_exposureProb t true, litCounter_exposureProb t false]
      ring
    rw [integral_congr_ae hc1, integral_const, probReal_univ, one_smul]
    cases h1 : w 0 1
    · simp
    · cases h2 : w 0 2
      · simp
      · have ht_mem : w ∈ exposureEvent M.graph 0 0 t true := (hex_iff t true w).mpr h2
        have hf_not : w ∉ exposureEvent M.graph 0 0 t false := by rw [hex_iff]; simp [t, h2]
        simp [exposureIndicator_of_mem ht_mem, exposureIndicator_of_notMem hf_not]
  have hg₀_eq (w : TreatmentMatrix 1 4) : g₀ w = if w 0 0 then 2 else 0 := by
    simp only [g₀]
    have hint_t' : ∫ ω, M.outcome 0 t' ω
        ∂(M.jointMeasure (Measure.dirac false) (Measure.dirac w)) =
        if w 0 0 then 1 else 0 := by
      rw [M.integral_outcome_dirac]
      simp only [t', Fin.val_zero, M.unitTransitionFromTo_self, Measure.id_comp, integral_dirac]
      cases hw0 : w 0 0 <;> simp [M, litCounterModel, localTreatment_apply, hw0]
    have hc0 : htTerm M V.design 0 0 t' =ᵐ[M.jointMeasure (Measure.dirac false) (Measure.dirac w)]
        fun _ ↦ (exposureIndicator M.graph 0 0 t' true w / (1 / 2) -
          exposureIndicator M.graph 0 0 t' false w / (1 / 2)) *
          (if w 0 0 then (1 : ℝ) else 0) := by
      filter_upwards [M.ae_fst_jointMeasure_dirac (Measure.dirac false) w, hae_out w t']
        with ω hfst ho
      simp only [htTerm_apply, htUnitOutcome_apply, hfst]
      rw [ho, hint_t', litCounter_exposureProb t' true, litCounter_exposureProb t' false]
      ring
    rw [integral_congr_ae hc0, integral_const, probReal_univ, one_smul]
    cases h0 : w 0 0
    · simp
    · have ht_mem : w ∈ exposureEvent M.graph 0 0 t' true := (hex_iff t' true w).mpr h0
      have hf_not : w ∉ exposureEvent M.graph 0 0 t' false := by rw [hex_iff]; simp [t', h0]
      simp [exposureIndicator_of_mem ht_mem, exposureIndicator_of_notMem hf_not]
  let μc := Measure.pi (fun _ : V.Cluster ↦ fairBernoulli)
  change cov[g₂, g₀; V.design] = 1 / 2
  rw [V.design_def, covariance_map (measurable_of_countable g₂).aestronglyMeasurable
    (measurable_of_countable g₀).aestronglyMeasurable
    (measurable_of_countable V.clusterAssign).aemeasurable,
    covariance_eq_sub
      (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Eventually.of_forall fun z ↦ by
          simp only [Function.comp_apply, hg₂_eq]; split_ifs <;> norm_num))
      (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Eventually.of_forall fun z ↦ by
          simp only [Function.comp_apply, hg₀_eq]; split_ifs <;> norm_num))]
  let c0 : V.Cluster := V.clusterOf 0 0
  let c1 : V.Cluster := V.clusterOf 0 2
  have hc01 : V.clusterOf 0 1 = c0 := by
    have htb : V.timeBlockIndex 1 = V.timeBlockIndex 0 := Fin.ext (by simp)
    rw [show c0 = V.clusterOf 0 0 from rfl, V.clusterOf_def, V.clusterOf_def]
    exact congrArg (fun k ↦ (⟨k, ⟨V.spatialBlockOf k 0,
      V.spatialBlockOf_mem_parts k 0⟩⟩ : V.Cluster)) htb
  have hc_ne : c0 ≠ c1 := by
    intro heq
    have h := congrArg (fun c : V.Cluster ↦ c.1.val) heq
    rw [show c0 = V.clusterOf 0 0 from rfl, show c1 = V.clusterOf 0 2 from rfl,
      V.clusterOf_def, V.clusterOf_def, V.val_timeBlockIndex, V.val_timeBlockIndex] at h
    norm_num at h
  have heqv : Fintype.card V.Cluster = 2 := by
    rw [Fintype.card_sigma, Fin.sum_univ_two]
    have htop_card (k : Fin 2) : Fintype.card (V.partition k).parts = 1 := by
      change Fintype.card (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts = 1
      decide
    rw [htop_card 0, htop_card 1]
  have huniv_c : (univ : Finset V.Cluster) = {c0, c1} := by
    symm
    refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
    rw [Finset.card_univ, heqv, Finset.card_pair hc_ne]
  have hμ_single (z : V.Cluster → Bool) : μc.real {z} = 1 / 4 := by
    have hset : ({z} : Set (V.Cluster → Bool)) = Set.univ.pi fun c ↦ {z c} := by
      ext z'; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi, huniv_c, Finset.prod_pair hc_ne,
      fairBernoulli_singleton, fairBernoulli_singleton, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hsum4 {f₀ : (V.Cluster → Bool) → ℝ} :
      ∫ z, f₀ z ∂μc = ∑ b0 : Bool, ∑ b1 : Bool,
        (1 / 4 : ℝ) * f₀ (fun c ↦ if c = c0 then b0 else b1) := by
    rw [integral_fintype (Integrable.of_finite)]
    simp_rw [smul_eq_mul, hμ_single]
    let e : Bool × Bool ≃ (V.Cluster → Bool) :=
      { toFun := fun p c ↦ if c = c0 then p.1 else p.2
        invFun := fun z ↦ (z c0, z c1)
        left_inv := fun ⟨b0, b1⟩ ↦ by simp [hc_ne.symm]
        right_inv := fun z ↦ by
          ext c
          have hc_mem : c ∈ ({c0, c1} : Finset V.Cluster) := huniv_c ▸ mem_univ c
          rcases mem_insert.mp hc_mem with rfl | hc1'
          · simp
          · rw [mem_singleton.mp hc1']; simp [hc_ne.symm] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
  rw [hsum4, hsum4, hsum4]
  simp only [Pi.mul_apply, Function.comp_apply, hg₂_eq, hg₀_eq, V.clusterAssign_apply, hc01, c0,
    c1, hc_ne.symm, ↓reduceIte, Fintype.sum_bool]
  norm_num

/-- Counterexample showing that on `N = 1`, `T = 4`, `ℓ = 2` (`r = 0`, `t' = 0`, `t = 2`,
`τ* = 2`), the covariance `cov[htTerm 0 2, htTerm 0 0]` equals `1 / 2`, so for **every** implied
constant `C : ℝ`, there exists `tMix > 0` satisfying `M.IsRapidMixing tMix` and
`max t'.val (τ* + r) ≤ t.val` for which the exponent `-|t' - τ*| / tMix` underpredicts
`|cov[htTerm 0 2, htTerm 0 0]|`. -/
theorem exists_cov_lit_exponent_counterexample :
    ∃ (M : InterferenceModel 1 4 Bool) (V : VerticalDesign 1 4 2),
      let t' : Fin 4 := 0
      let t : Fin 4 := 2
      max t'.val (lastInteractionTime V M.graph 0 0 t' + 0) ≤ t.val ∧
      ∀ C : ℝ, ∃ tMix : ℝ, M.IsRapidMixing tMix ∧
        C * (1 / (exposureProb M.graph V.design 0 0 t true *
            exposureProb M.graph V.design 0 0 t' true)) *
          Real.exp (-|(t'.val : ℝ) - (lastInteractionTime V M.graph 0 0 t' : ℝ)| / tMix) <
        |cov[htTerm M V.design 0 0 t, htTerm M V.design 0 0 t';
          M.jointMeasure (Measure.dirac false) V.design]| := by
  let M := litCounterModel
  let V := litCounterDesign
  let t' : Fin 4 := 0
  let t : Fin 4 := 2
  have hlit_val : lastInteractionTime V M.graph 0 0 t' = 2 := by
    rw [lastInteractionTime_self]; decide
  have hmax : max t'.val (lastInteractionTime V M.graph 0 0 t' + 0) ≤ t.val := by
    rw [hlit_val]; decide
  refine ⟨M, V, hmax, fun C ↦ ?_⟩
  let m : ℝ := max 4 (4 * |C|)
  let tMix : ℝ := 1 / (m + 1)
  have hm_ge : 4 ≤ m := le_max_left 4 (4 * |C|)
  have htMix_pos : 0 < tMix := by dsimp [tMix]; positivity
  have hm : M.IsRapidMixing tMix := by
    refine M.isRapidMixing_of_dobrushinCoeff_le htMix_pos fun i τ u ↦ ?_
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1) zero_le_one le_rfl
      (Measure.dirac (u ⟨i, mem_neighborhood_self _ τ i⟩))
    exact hdob.le.trans (by simp [(Real.exp_pos _).le])
  refine ⟨tMix, hm, ?_⟩
  rw [litCounter_cov_eq_half, hlit_val, litCounter_exposureProb t true,
    litCounter_exposureProb t' true]
  have habs_val : |(t'.val : ℝ) - (2 : ℕ)| = 2 := by simp [t']
  rw [habs_val]
  have hexp_inv : Real.exp (-2 / tMix) < 1 / (8 * m + 8) := by
    have hdiv : -2 / tMix = -(2 * (m + 1)) := by
      dsimp [tMix]; field_simp
    rw [hdiv, Real.exp_neg, inv_eq_one_div]
    refine div_lt_div_of_pos_left zero_lt_one (by linarith) ?_
    have hexp_x : 1 + 2 * (m + 1) + (2 * (m + 1)) ^ 2 / 2 ≤ Real.exp (2 * (m + 1)) := by
      have h1 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * (m + 1)) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    nlinarith
  by_cases hC : C ≤ 0
  · have hle0 : C * (1 / (1 / 2 * (1 / 2))) * Real.exp (-2 / tMix) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (by norm_num))
        (Real.exp_pos _).le
    norm_num; linarith
  · push Not at hC
    have hC_abs : |C| = C := abs_of_pos hC
    have h4C : 4 * C ≤ m := by dsimp [m]; rw [hC_abs]; exact le_max_right _ _
    have hprod : C * (1 / (1 / 2 * (1 / 2))) * Real.exp (-2 / tMix) <
        (4 * C) * (1 / (8 * m + 8)) := by
      have h1 : C * (1 / (1 / 2 * (1 / 2))) = 4 * C := by ring
      rw [h1]; exact mul_lt_mul_of_pos_left hexp_inv (by linarith)
    have hfrac : (4 * C) * (1 / (8 * m + 8)) < 1 / 2 := by
      rw [mul_one_div, div_lt_iff₀ (by linarith)]; linarith
    norm_num; linarith

private def resetOutcomeModel (T : ℕ) : InterferenceModel 1 T Bool where
  graph _ := ⊥
  transition _ _ _ := resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false)
  isMarkov_transition _ _ _ := by
    have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact isMarkovKernel_resetMixtureKernel (sub_nonneg.mpr hexp.le)
      (by linarith [Real.exp_pos (-2 : ℝ)]) _
  outcomeMean _ _ s _ := if s then 1 else 0
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc _ _ s _ := by cases s <;> exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

private lemma cov_resetOutcomeModel_zero_one {T : ℕ} (hT : 2 ≤ T) (w : TreatmentMatrix 1 T) :
    let M := resetOutcomeModel T
    M.IsRapidMixing (1 / 2) ∧
    cov[M.outcome 0 ⟨0, by omega⟩, M.outcome 0 ⟨0, by omega⟩;
        M.jointMeasure fairBernoulli (Measure.dirac w)] = 1 / 4 ∧
    cov[M.outcome 0 ⟨1, by omega⟩, M.outcome 0 ⟨0, by omega⟩;
        M.jointMeasure fairBernoulli (Measure.dirac w)] = (1 / 4 : ℝ) * Real.exp (-2) := by
  let M := resetOutcomeModel T
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hm : M.IsRapidMixing (1 / 2) := by
    refine M.isRapidMixing_of_dobrushinCoeff_le (by norm_num) fun _ _ _ ↦ ?_
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1 - Real.exp (-2))
      (sub_nonneg.mpr hexp_lt.le) (by linarith [Real.exp_pos (-2 : ℝ)]) (Measure.dirac false)
    change dobrushinCoeff (resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false)) ≤
      Real.exp (-1 / (1 / 2))
    rw [hdob]
    have h1 : 1 - (1 - Real.exp (-2)) = Real.exp (-2) := by ring
    have h2 : (-1 : ℝ) / (1 / 2) = -2 := by norm_num
    rw [h1, h2]
  let t0 : Fin T := ⟨0, by omega⟩
  let t1 : Fin T := ⟨1, by omega⟩
  let indState (τ : Fin T) (ω : SampleSpace 1 T Bool) : ℝ :=
    if ω.2.1 0 τ.castSucc then 1 else 0
  have hind_meas (τ : Fin T) : Measurable (indState τ) :=
    measurable_const.ite (measurableSet_eq_fun
      ((measurable_pi_apply τ.castSucc).comp ((measurable_pi_apply 0).comp
        (measurable_fst.comp measurable_snd))) measurable_const) measurable_const
  have hind_mem (τ : Fin T) : MemLp (indState τ) 2
      (M.jointMeasure fairBernoulli (Measure.dirac w)) :=
    MemLp.of_bound (hind_meas τ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [indState]; split_ifs <;> norm_num)
  have hae_out (τ : Fin T) :
      M.outcome 0 τ =ᵐ[M.jointMeasure fairBernoulli (Measure.dirac w)] indState τ := by
    have hnoise : (fun ω : SampleSpace 1 T Bool ↦ ω.2.2 0 τ) =ᵐ[M.jointMeasure fairBernoulli
        (Measure.dirac w)] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      change (M.jointMeasure fairBernoulli (Measure.dirac w))
        ((fun ω : SampleSpace 1 T Bool ↦ ω.2.2 0 τ) ⁻¹' ({0} : Set ℝ)ᶜ) = 0
      have hm_n : Measurable (fun ω : SampleSpace 1 T Bool ↦ ω.2.2 0 τ) :=
        (measurable_pi_apply τ).comp ((measurable_pi_apply (0 : Fin 1)).comp
          (measurable_snd.comp measurable_snd))
      have hmap_n := Measure.map_apply hm_n (measurableSet_singleton (0 : ℝ)).compl
        (μ := M.jointMeasure fairBernoulli (Measure.dirac w))
      rw [M.map_noise_jointMeasure] at hmap_n
      rw [← hmap_n]
      simp [M, resetOutcomeModel]
    filter_upwards [hnoise] with ω hω
    simp [InterferenceModel.outcome_apply, M, resetOutcomeModel, indState, hω]
  set P := M.jointMeasure fairBernoulli (Measure.dirac w)
  have htraj_proj {g : (Fin (T + 1) → Bool) → ℝ} (hg : Measurable g) :
      ∫ ω, g (ω.2.1 0) ∂P = ∫ x, g x ∂(M.unitTrajMeasure fairBernoulli w 0) := by
    have hmap : P.map (fun ω : SampleSpace 1 T Bool ↦ ω.2.1 0) =
        M.unitTrajMeasure fairBernoulli w 0 := by
      have hcomp : (fun ω : SampleSpace 1 T Bool ↦ ω.2.1 0) =
          (Function.eval 0) ∘ Prod.fst ∘ Prod.snd := rfl
      have h1 : P.map Prod.snd = (M.condTrajMeasure fairBernoulli w).prod M.condNoiseMeasure := by
        rw [← Measure.snd]; exact M.snd_jointMeasure_dirac fairBernoulli w
      have h2 : ((M.condTrajMeasure fairBernoulli w).prod M.condNoiseMeasure).map Prod.fst =
          M.condTrajMeasure fairBernoulli w := by rw [← Measure.fst, Measure.fst_prod]
      have h3 : (M.condTrajMeasure fairBernoulli w).map (Function.eval 0) =
          M.unitTrajMeasure fairBernoulli w 0 := by
        rw [M.condTrajMeasure_def]
        exact (measurePreserving_eval (fun j ↦ M.unitTrajMeasure fairBernoulli w j) 0).map_eq
      rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_fst.comp measurable_snd),
        ← Measure.map_map measurable_fst measurable_snd, h1, h2, h3]
    have hmeas_proj : Measurable (fun ω : SampleSpace 1 T Bool ↦ ω.2.1 0) :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    rw [← hmap, integral_map hmeas_proj.aemeasurable hg.aestronglyMeasurable]
  have hpair := M.map_pair_unitTrajMeasure fairBernoulli w 0 (t' := t0) (t := t1)
    (by change 0 ≤ 1; omega)
  have hstep01 : M.unitTransitionFromTo w 0 t0.val t1.val =
      resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false) := by
    change M.unitTransitionFromTo w 0 0 1 = _
    rw [M.unitTransitionFromTo_succ_of_le w 0 (Nat.zero_le 0) (by omega : 0 < T),
      M.unitTransitionFromTo_self, Kernel.comp_id]
    rfl
  have h00 : (M.unitTransitionFromTo w 0 0 t0.val) ∘ₘ fairBernoulli = fairBernoulli := by
    change (M.unitTransitionFromTo w 0 0 0) ∘ₘ fairBernoulli = fairBernoulli
    rw [M.unitTransitionFromTo_self, Measure.id_comp]
  rw [hstep01, h00] at hpair
  let κ := resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false)
  have : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel
    (sub_nonneg.mpr hexp_lt.le) (by linarith [Real.exp_pos (-2 : ℝ)]) _
  have hpair_eval (φ : Bool × Bool → ℝ) :
      ∫ x, φ (x t0.castSucc, x t1.castSucc) ∂(M.unitTrajMeasure fairBernoulli w 0) =
        (1 / 2 : ℝ) * (Real.exp (-2) * φ (true, true) + (1 - Real.exp (-2)) * φ (true, false)) +
          (1 / 2 : ℝ) * φ (false, false) := by
    have hmp : Measurable (fun x : Fin (T + 1) → Bool ↦ (x t0.castSucc, x t1.castSucc)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [← integral_map hmp.aemeasurable (measurable_of_countable φ).aestronglyMeasurable, hpair,
      Measure.integral_compProd (Integrable.of_finite)]
    have hinner_true : ∫ b, φ (true, b) ∂(κ true) =
        Real.exp (-2) * φ (true, true) + (1 - Real.exp (-2)) * φ (true, false) := by
      rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
      have hkt_t : (κ true).real {true} = Real.exp (-2) := by
        rw [Measure.real]
        change
          (resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false) true {true}).toReal = _
        rw [resetMixtureKernel_apply', Measure.dirac_apply' true (measurableSet_singleton true),
          Measure.dirac_apply' false (measurableSet_singleton true)]
        simp [ENNReal.toReal_ofReal (Real.exp_pos (-2)).le]
      have hkt_f : (κ true).real {false} = 1 - Real.exp (-2) := by
        rw [Measure.real]
        change
          (resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false) true {false}).toReal = _
        rw [resetMixtureKernel_apply', Measure.dirac_apply' true (measurableSet_singleton false),
          Measure.dirac_apply' false (measurableSet_singleton false)]
        simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_lt.le)]
      simp only [smul_eq_mul, hkt_t, hkt_f]
    have hinner_false : ∫ b, φ (false, b) ∂(κ false) = φ (false, false) := by
      rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
      have hkf_t : (κ false).real {true} = 0 := by
        rw [Measure.real]
        change
          (resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false) false {true}).toReal = 0
        rw [resetMixtureKernel_apply', Measure.dirac_apply' false (measurableSet_singleton true)]
        simp
      have hkf_f : (κ false).real {false} = 1 := by
        rw [Measure.real]
        change
          (resetMixtureKernel (1 - Real.exp (-2)) (Measure.dirac false) false {false}).toReal = 1
        rw [resetMixtureKernel_apply', Measure.dirac_apply' false (measurableSet_singleton false),
          ← add_mul, ← ENNReal.ofReal_add (by linarith [(Real.exp_pos (-2 : ℝ)).le])
            (sub_nonneg.mpr hexp_lt.le)]
        norm_num
      simp only [smul_eq_mul, hkf_t, hkf_f]; ring
    rw [fairBernoulli_def, integral_bernoulliMeasure]
    change (1 / 2 : ℝ) * (∫ y, φ (true, y) ∂(κ true)) +
      (1 - 1 / 2 : ℝ) * (∫ y, φ (false, y) ∂(κ false)) = _
    rw [hinner_true, hinner_false]; ring
  have hmean0 : P[indState t0] = 1 / 2 :=
    (htraj_proj (g := fun x : Fin (T + 1) → Bool ↦
      (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else 0) (x t0.castSucc, x t1.castSucc))
      (measurable_of_countable _)).trans
      ((hpair_eval (fun p ↦ if p.1 then (1 : ℝ) else 0)).trans (by norm_num))
  have hcov00 : cov[M.outcome 0 t0, M.outcome 0 t0; P] = 1 / 4 := by
    rw [covariance_congr_ae (hae_out t0) (hae_out t0),
      covariance_eq_sub (hind_mem t0) (hind_mem t0)]
    have hmul0 : P[indState t0 * indState t0] = 1 / 2 :=
      (htraj_proj (g := fun x : Fin (T + 1) → Bool ↦
        (fun p : Bool × Bool ↦ (if p.1 then (1 : ℝ) else 0) * (if p.1 then 1 else 0))
          (x t0.castSucc, x t1.castSucc)) (measurable_of_countable _)).trans
        ((hpair_eval (fun p ↦ (if p.1 then (1 : ℝ) else 0) * (if p.1 then 1 else 0))).trans
          (by norm_num))
    rw [hmul0, hmean0]; norm_num
  have hcov10 : cov[M.outcome 0 t1, M.outcome 0 t0; P] = (1 / 4 : ℝ) * Real.exp (-2) := by
    rw [covariance_congr_ae (hae_out t1) (hae_out t0),
      covariance_eq_sub (hind_mem t1) (hind_mem t0)]
    have hmul10 : P[indState t1 * indState t0] = (1 / 2 : ℝ) * Real.exp (-2) :=
      (htraj_proj (g := fun x : Fin (T + 1) → Bool ↦
        (fun p : Bool × Bool ↦ (if p.2 then (1 : ℝ) else 0) * (if p.1 then 1 else 0))
          (x t0.castSucc, x t1.castSucc)) (measurable_of_countable _)).trans
        ((hpair_eval (fun p ↦ (if p.2 then (1 : ℝ) else 0) * (if p.1 then 1 else 0))).trans
          (by norm_num))
    have hmean1 : P[indState t1] = (1 / 2 : ℝ) * Real.exp (-2) :=
      (htraj_proj (g := fun x : Fin (T + 1) → Bool ↦
        (fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0)
          (x t0.castSucc, x t1.castSucc)) (measurable_of_countable _)).trans
        ((hpair_eval (fun p ↦ if p.2 then (1 : ℝ) else 0)).trans (by norm_num))
    rw [hmul10, hmean1, hmean0]; ring
  exact ⟨hm, hcov00, hcov10⟩

/-- Counterexample showing that on `N = 1`, `T = 4`, `ℓ = 4`, `tMix = 1 / 2`, the conditional
outcome covariance `cov[Y_{0, t}, Y_{0, t'} | W = w]` exceeds `exp(-|t - τ*(0, 0; t)| / tMix)` both
on the diagonal (`t' = t = 0`, where `cov = 1 / 4 > exp(-8)`) and strictly off the diagonal
(`t' = 0 < t = 1`, where `cov = (1 / 4) * exp(-2) > exp(-6)`). -/
theorem exists_cov_outcomes_counterexample :
    ∃ (M : InterferenceModel 1 4 Bool) (V : VerticalDesign 1 4 4) (f : Measure Bool)
      (_ : IsProbabilityMeasure f) (w : TreatmentMatrix 1 4),
      M.IsRapidMixing (1 / 2) ∧
        Real.exp (-|((0 : Fin 4).val : ℝ) - (lastInteractionTime V M.graph 0 0 0 : ℝ)| / (1 / 2)) <
          cov[M.outcome 0 0, M.outcome 0 0; M.jointMeasure f (Measure.dirac w)] ∧
        Real.exp (-|((1 : Fin 4).val : ℝ) - (lastInteractionTime V M.graph 0 0 1 : ℝ)| / (1 / 2)) <
          cov[M.outcome 0 1, M.outcome 0 0; M.jointMeasure f (Measure.dirac w)] := by
  let M := resetOutcomeModel 4
  let V : VerticalDesign 1 4 4 :=
    { blockLen_pos := by decide
      blockLen_dvd := ⟨1, rfl⟩
      partition := fun _ ↦ ⊤ }
  let w := allTreatmentMatrix 1 4 true
  obtain ⟨hm, hcov00, hcov10⟩ := cov_resetOutcomeModel_zero_one (by decide : 2 ≤ 4) w
  refine ⟨M, V, fairBernoulli, inferInstance, w, hm, ?_, ?_⟩
  · have hlit0 : lastInteractionTime V M.graph 0 0 0 = 4 := by
      rw [lastInteractionTime_self]; decide
    have hc00 : cov[M.outcome 0 0, M.outcome 0 0; M.jointMeasure fairBernoulli (Measure.dirac w)] =
        1 / 4 := hcov00
    rw [hlit0, hc00]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, zero_sub, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp8 : 4 < Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hrew : (-4 : ℝ) / (1 / 2) = -8 := by norm_num
    rw [hrew, Real.exp_neg, inv_eq_one_div]
    exact div_lt_div_of_pos_left zero_lt_one (by norm_num) hexp8
  · have hlit1 : lastInteractionTime V M.graph 0 0 1 = 4 := by
      rw [lastInteractionTime_self]; decide
    have hc10 : cov[M.outcome 0 1, M.outcome 0 0; M.jointMeasure fairBernoulli (Measure.dirac w)] =
        (1 / 4 : ℝ) * Real.exp (-2) := hcov10
    rw [hlit1, hc10]
    have habs : |((1 : Fin 4).val : ℝ) - (4 : ℕ)| = 3 := by norm_num
    have hrew : -3 / (1 / 2 : ℝ) = -6 := by norm_num
    rw [habs, hrew]
    have hexp4 : 4 < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hmul : Real.exp (-6) * Real.exp 4 = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-6 : ℝ)]

/-- Counterexample showing that under `M.IsRapidMixing (1 / 2)` on `N = 1`, `T = 2`, `ℓ = 2` at
`r = 0`, for the strict pair `t = 0 < t' = 1` satisfying `t.val ≤ τ*(0, 0; t) + r`, the expected
conditional covariance `E[cov[htTerm 0 0, htTerm 0 1 | W]]` equals `exp(-2) > exp(-4) =
exp(-|t - τ*(0, 0; t')| / (1 / 2))`. -/
theorem exists_cond_cov_reversed_hyp_counterexample :
    ∃ (M : InterferenceModel 1 2 Bool) (V : VerticalDesign 1 2 2) (f : Measure Bool)
      (_ : IsProbabilityMeasure f),
      let t : Fin 2 := 0
      let t' : Fin 2 := 1
      M.IsRapidMixing (1 / 2) ∧
        t.val < t'.val ∧
        t.val ≤ lastInteractionTime V M.graph 0 0 t + 0 ∧
        Real.exp (-|(t.val : ℝ) - (lastInteractionTime V M.graph 0 0 t' : ℝ)| / (1 / 2)) <
          ∫ ω, condCovGiven (Prod.fst : SampleSpace 1 2 Bool → TreatmentMatrix 1 2)
            (htTerm M V.design 0 0 t) (htTerm M V.design 0 0 t')
            (M.jointMeasure f V.design) ω ∂(M.jointMeasure f V.design) := by
  let M := resetOutcomeModel 2
  let V : VerticalDesign 1 2 2 :=
    { blockLen_pos := by decide
      blockLen_dvd := ⟨1, rfl⟩
      partition := fun _ ↦ ⊤ }
  let t : Fin 2 := 0
  let t' : Fin 2 := 1
  obtain ⟨hm, _, _⟩ :=
    cov_resetOutcomeModel_zero_one (by decide : 2 ≤ 2) (allTreatmentMatrix 1 2 true)
  refine ⟨M, V, fairBernoulli, inferInstance, hm, by decide, ?_, ?_⟩
  · rw [lastInteractionTime_self]; decide
  · have hst (τ : Fin 2) : stNeighborhood M.graph 0 0 τ = {(0, τ)} := by
      ext ⟨j, s⟩
      simp only [mem_stNeighborhood_iff, mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨Subsingleton.elim _ _, Fin.ext (by omega)⟩, fun ⟨hj, hs⟩ ↦ ?_⟩
      subst hj; subst hs; exact ⟨Nat.sub_le _ _, le_rfl, mem_neighborhood_self _ _ _⟩
    have hp_eq (τ : Fin 2) (a : Bool) : exposureProb M.graph V.design 0 0 τ a = 1 / 2 := by
      rw [V.exposureProb_eq_half_pow, hst τ]; simp
    have hex_iff (τ : Fin 2) (a : Bool) (w : TreatmentMatrix 1 2) :
        w ∈ exposureEvent M.graph 0 0 τ a ↔ w 0 τ = a := by
      rw [mem_exposureEvent_iff, hst τ]; simp
    rw [integral_condCovGiven_fst_jointMeasure M fairBernoulli V.design
      (memLp_two_htTerm M fairBernoulli V.design 0 0 t)
      (memLp_two_htTerm M fairBernoulli V.design 0 0 t')]
    have hterm_w (w : TreatmentMatrix 1 2) :
        V.design.real {w} * cov[htTerm M V.design 0 0 t, htTerm M V.design 0 0 t';
          M.jointMeasure fairBernoulli (Measure.dirac w)] =
          V.design.real {w} * Real.exp (-2) := by
      by_cases hVw : V.design.real {w} = 0
      · simp [hVw]
      · have hw_const : w 0 0 = w 0 1 := by
          have hne0 : V.design {w} ≠ 0 := fun h0 ↦ hVw (by simp [Measure.real, h0])
          rw [V.design_def, Measure.map_apply (measurable_of_countable _)
            (measurableSet_singleton w)] at hne0
          have hne_pre : (V.clusterAssign ⁻¹' {w}).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun he ↦ hne0 (by rw [he, measure_empty])
          obtain ⟨z, hz⟩ := hne_pre
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
          have h00 : w 0 0 = z (V.clusterOf 0 0) := by rw [← hz, V.clusterAssign_apply]
          have h01 : w 0 1 = z (V.clusterOf 0 1) := by rw [← hz, V.clusterAssign_apply]
          have htb : V.timeBlockIndex 0 = V.timeBlockIndex 1 := Fin.ext (by simp)
          have hcl : V.clusterOf 0 0 = V.clusterOf 0 1 := by
            rw [V.clusterOf_def, V.clusterOf_def]
            exact congrArg (fun k ↦ (⟨k, ⟨V.spatialBlockOf k 0,
              V.spatialBlockOf_mem_parts k 0⟩⟩ : V.Cluster)) htb
          rw [h00, h01, hcl]
        let sgn : ℝ := if w 0 0 then 2 else -2
        have hae_τ (τ : Fin 2) :
            htTerm M V.design 0 0 τ =ᵐ[M.jointMeasure fairBernoulli (Measure.dirac w)]
              fun ω ↦ sgn * M.outcome 0 τ ω := by
          filter_upwards [M.ae_fst_jointMeasure_dirac fairBernoulli w] with ω hfst
          have hwτ : w 0 τ = w 0 0 := by fin_cases τ <;> simp [hw_const]
          simp only [htTerm_apply, htUnitOutcome_apply, hfst, hp_eq]
          cases hb : w 0 0
          · have ht_n : w ∉ exposureEvent M.graph 0 0 τ true := by rw [hex_iff, hwτ]; simp [hb]
            have hf_m : w ∈ exposureEvent M.graph 0 0 τ false := by rw [hex_iff, hwτ]; exact hb
            simp [sgn, hb, exposureIndicator_of_notMem ht_n, exposureIndicator_of_mem hf_m]
          · have ht_m : w ∈ exposureEvent M.graph 0 0 τ true := by rw [hex_iff, hwτ]; exact hb
            have hf_n : w ∉ exposureEvent M.graph 0 0 τ false := by rw [hex_iff, hwτ]; simp [hb]
            simp [sgn, hb, exposureIndicator_of_mem ht_m, exposureIndicator_of_notMem hf_n]
        have hsq_sgn : sgn * sgn = 4 := by dsimp [sgn]; split_ifs <;> norm_num
        obtain ⟨_, _, hcov10⟩ := cov_resetOutcomeModel_zero_one (by decide : 2 ≤ 2) w
        have hc10 : cov[M.outcome 0 t', M.outcome 0 t;
            M.jointMeasure fairBernoulli (Measure.dirac w)] = (1 / 4 : ℝ) * Real.exp (-2) := hcov10
        rw [covariance_congr_ae (hae_τ t) (hae_τ t'), covariance_const_mul_left,
          covariance_const_mul_right, covariance_comm, hc10]
        congr 1; rw [← mul_assoc, hsq_sgn]; ring
    simp_rw [hterm_w, ← Finset.sum_mul, sum_measureReal_singleton univ, coe_univ, probReal_univ,
      one_mul]
    have hlit1 : lastInteractionTime V M.graph 0 0 t' = 2 := by
      rw [lastInteractionTime_self]; decide
    rw [hlit1]
    have habs : |(t.val : ℝ) - (2 : ℕ)| = 2 := by simp [t]
    have hrew : -2 / (1 / 2 : ℝ) = -4 := by norm_num
    rw [habs, hrew]
    exact Real.exp_lt_exp.mpr (by norm_num)

end Papers.arxiv_2511_06685

end
end
