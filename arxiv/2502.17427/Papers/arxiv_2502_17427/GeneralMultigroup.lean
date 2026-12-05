module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.SleepingExperts
public import Papers.arxiv_2502_17427.AdaptiveDesigns
public import Papers.arxiv_2502_17427.MultigroupMetrics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Multigroup Meta-Design and Sleeping-Experts Reduction

This module formalizes the general multigroup meta-design reduction from Section 4 and Appendix C
of *Stronger Neyman Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arXiv:2502.17427`): the inverse-propensity estimated loss and gradient
(`multigroupEstimatedLoss`, `multigroupEstimatedGrad`), convex aggregation
(`multigroupEffectiveProb`, `neymanObjective_multigroupEffectiveProb_le`), and Theorem C.6 Part 1
(`\label{thm:multigroup_general}`, `generalMultigroupRegret_le`).

## Main declarations

- `Papers.arxiv_2502_17427.multigroupEstimatedLoss`,
  `Papers.arxiv_2502_17427.multigroupEstimatedGrad`: unbiased inverse-propensity estimated loss
  and gradient and their conditional moment bounds.
- `Papers.arxiv_2502_17427.multigroupEffectiveProb`,
  `Papers.arxiv_2502_17427.neymanObjective_multigroupEffectiveProb_le`: convex combination of
  active per-group propensities and Jensen's inequality for the Neyman objective.
- `Papers.arxiv_2502_17427.generalMultigroupProb`,
  `Papers.arxiv_2502_17427.generalMultigroup_groupConditionalRegret_le`,
  `Papers.arxiv_2502_17427.generalMultigroupRegret_le`: general multigroup meta-design
  (`Algorithm C.6`) and its per-group and max-over-groups regret decompositions into expected
  sleeping-experts regret plus per-group conditional Neyman regret.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 4) and
`appendix.tex` (Appendix C.3,
`\label{thm:multigroup_general}` Part 1).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

/-! ### Unbiased Estimated Loss and Gradient -/

section EstimatedLossAndGrad

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Unbiased inverse-propensity estimated loss $\widetilde{\ell}_{t, G}$. -/
noncomputable def multigroupEstimatedLoss (y : ℕ → Bool → ℝ) (pEff pGroup : ℝ)
    (Z : Bool) (t : ℕ) : ℝ :=
  if Z then y t true ^ 2 / (pEff * pGroup) else y t false ^ 2 / ((1 - pEff) * (1 - pGroup))

/-- Definitional unfolding of `multigroupEstimatedLoss`. -/
lemma multigroupEstimatedLoss_def (y : ℕ → Bool → ℝ) (pEff pGroup : ℝ) (Z : Bool) (t : ℕ) :
    multigroupEstimatedLoss y pEff pGroup Z t =
      if Z then y t true ^ 2 / (pEff * pGroup)
      else y t false ^ 2 / ((1 - pEff) * (1 - pGroup)) := by
  rfl

/-- Unbiased inverse-propensity estimated gradient $\widetilde{g}_{t, G}$. -/
noncomputable def multigroupEstimatedGrad (y : ℕ → Bool → ℝ) (pEff pGroup : ℝ)
    (Z : Bool) (t : ℕ) : ℝ :=
  if Z then -(y t true ^ 2 / (pEff * pGroup ^ 2))
  else y t false ^ 2 / ((1 - pEff) * (1 - pGroup) ^ 2)

/-- Definitional unfolding of `multigroupEstimatedGrad`. -/
lemma multigroupEstimatedGrad_def (y : ℕ → Bool → ℝ) (pEff pGroup : ℝ) (Z : Bool) (t : ℕ) :
    multigroupEstimatedGrad y pEff pGroup Z t =
      if Z then -(y t true ^ 2 / (pEff * pGroup ^ 2))
      else y t false ^ 2 / ((1 - pEff) * (1 - pGroup) ^ 2) := by
  rfl

private lemma sq_le_of_abs_le {x C : ℝ} (h : |x| ≤ C) : x ^ 2 ≤ C ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma abs_neymanObjective_le {y : ℕ → Bool → ℝ} {t : ℕ} {p C H : ℝ}
    (hy1 : |y t true| ≤ C) (hy0 : |y t false| ≤ C) (hH : 0 < H)
    (hp0 : 0 < p) (hp1 : 0 < 1 - p) (hlo : 1 / H ≤ p) (hhi : p ≤ 1 - 1 / H) :
    |neymanObjective y t p| ≤ 2 * C ^ 2 * H := by
  have hg := inv_le_of_clipped_bounds hp0 hp1 hH hlo hhi
  simp only [one_div] at hg
  rw [neymanObjective_def, abs_of_nonneg (by positivity), div_eq_mul_inv, div_eq_mul_inv]
  have h1 := mul_le_mul (sq_le_of_abs_le hy1) hg.1 (by positivity) (sq_nonneg C)
  have h0 := mul_le_mul (sq_le_of_abs_le hy0) hg.2 (by positivity) (sq_nonneg C)
  linarith

private lemma stronglyMeasurable_neymanObjective {m : MeasurableSpace Ω} (y : ℕ → Bool → ℝ)
    (t : ℕ) {q : Ω → ℝ} (hq : StronglyMeasurable[m] q) :
    StronglyMeasurable[m] (fun ω ↦ neymanObjective y t (q ω)) := by
  simp_rw [neymanObjective_def]
  exact (stronglyMeasurable_const.div hq).add
    (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hq))

private lemma integrable_finset_sum_fun {ι : Type*} {P : Measure Ω} (S : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ x ∈ S, Integrable (f x) P) :
    Integrable (fun ω ↦ ∑ x ∈ S, f x ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integral_finset_sum_fun {ι : Type*} {P : Measure Ω} (S : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ x ∈ S, Integrable (f x) P) :
    ∫ ω, ∑ x ∈ S, f x ω ∂P = ∑ x ∈ S, ∫ ω, f x ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a u))
        (integrable_finset_sum_fun u f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma inv_pair_bdd {y C a b A B : ℝ} (hy : |y| ≤ C)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : 1 / a ≤ A) (hb : 1 / b ≤ B) :
    |y ^ 2 / (a * b)| ≤ C ^ 2 * (A * B) := by
  have hA : 0 ≤ A := le_trans (by positivity) ha
  rw [abs_of_nonneg (by positivity),
    show y ^ 2 / (a * b) = y ^ 2 * ((1 / a) * (1 / b)) by
      field_simp [ne_of_gt ha0, ne_of_gt hb0]]
  exact mul_le_mul (sq_le_of_abs_le hy) (mul_le_mul ha hb (by positivity) hA)
    (by positivity) (sq_nonneg C)

private lemma inv_quad_bdd {y C a b A B : ℝ} (hy : |y| ≤ C)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : 1 / a ≤ A) (hb : 1 / b ≤ B) :
    |y ^ 2 / (a * b ^ 2)| ≤ C ^ 2 * A * B ^ 2 := by
  have hA : 0 ≤ A := le_trans (by positivity) ha
  rw [abs_of_nonneg (by positivity),
    show y ^ 2 / (a * b ^ 2) = y ^ 2 * (1 / a) * (1 / b) ^ 2 by
      field_simp [ne_of_gt ha0, ne_of_gt hb0]]
  exact mul_le_mul (mul_le_mul (sq_le_of_abs_le hy) ha (by positivity) (sq_nonneg C))
    (pow_le_pow_left₀ (by positivity) hb 2) (by positivity) (mul_nonneg (sq_nonneg C) hA)

/-- Uniform sup-norm bound $|\widetilde{\ell}_{t, G}| \le C^2 H^2$. -/
lemma abs_multigroupEstimatedLoss_le {y : ℕ → Bool → ℝ} {C H pEff pGroup : ℝ} {t : ℕ}
    (_hC : 0 ≤ C) (hy1 : |y t true| ≤ C) (hy0 : |y t false| ≤ C) (hH : 0 < H)
    (heff0 : 0 < pEff) (heff1 : 0 < 1 - pEff)
    (heff_lo : 1 / H ≤ pEff) (heff_hi : pEff ≤ 1 - 1 / H)
    (hg0 : 0 < pGroup) (hg1 : 0 < 1 - pGroup)
    (hg_lo : 1 / H ≤ pGroup) (hg_hi : pGroup ≤ 1 - 1 / H)
    (Z : Bool) : |multigroupEstimatedLoss y pEff pGroup Z t| ≤ C ^ 2 * H ^ 2 := by
  have he := inv_le_of_clipped_bounds heff0 heff1 hH heff_lo heff_hi
  have hg := inv_le_of_clipped_bounds hg0 hg1 hH hg_lo hg_hi
  rw [multigroupEstimatedLoss_def, show C ^ 2 * H ^ 2 = C ^ 2 * (H * H) by ring]
  split_ifs
  · exact inv_pair_bdd hy1 heff0 hg0 he.1 hg.1
  · exact inv_pair_bdd hy0 heff1 hg1 he.2 hg.2

/-- Conditional unbiasedness $\mathbb{E}[\widetilde{\ell}_{t, G} \mid \mathcal{F}_t] =
f_t(p_{t, G})$ $P$-a.e.. -/
theorem IsAdaptiveDesign.condExp_multigroupEstimatedLoss {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {pEff : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P pEff Z) (y : ℕ → Bool → ℝ) (t : ℕ)
    {pGroup : Ω → ℝ} (hp_meas : StronglyMeasurable[ℱ t] pGroup)
    (hp_pos : ∀ ω, 0 < pGroup ω) (hp_lt : ∀ ω, pGroup ω < 1) {H : ℝ} (hH : 0 < H)
    (heff_clip : ∀ ω, 1 / H ≤ pEff t ω ∧ pEff t ω ≤ 1 - 1 / H)
    (hg_clip : ∀ ω, 1 / H ≤ pGroup ω ∧ pGroup ω ≤ 1 - 1 / H) :
    P[(fun ω ↦ multigroupEstimatedLoss y (pEff t ω) (pGroup ω) (Z t ω) t) | ℱ t] =ᵐ[P]
      fun ω ↦ neymanObjective y t (pGroup ω) := by
  have heff_m := hD.prob_stronglyMeasurable t
  have ha_m : StronglyMeasurable[ℱ t] (fun ω ↦ y t true ^ 2 / (pEff t ω * pGroup ω)) :=
    stronglyMeasurable_const.div (heff_m.mul hp_meas)
  have hb_m : StronglyMeasurable[ℱ t]
      (fun ω ↦ y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω))) :=
    stronglyMeasurable_const.div
      ((stronglyMeasurable_const.sub heff_m).mul (stronglyMeasurable_const.sub hp_meas))
  have hinv_e := fun ω ↦ inv_le_of_clipped_bounds (hD.prob_pos t ω)
    (hD.one_sub_prob_pos t ω) hH (heff_clip ω).1 (heff_clip ω).2
  have hinv_g := fun ω ↦ inv_le_of_clipped_bounds (hp_pos ω)
    (sub_pos.mpr (hp_lt ω)) hH (hg_clip ω).1 (hg_clip ω).2
  have ha_bdd := fun ω ↦
    inv_pair_bdd (y := y t true) le_rfl (hD.prob_pos t ω) (hp_pos ω) (hinv_e ω).1 (hinv_g ω).1
  have hb_bdd := fun ω ↦ inv_pair_bdd (y := y t false) le_rfl (hD.one_sub_prob_pos t ω)
    (sub_pos.mpr (hp_lt ω)) (hinv_e ω).2 (hinv_g ω).2
  simp_rw [multigroupEstimatedLoss_def]
  filter_upwards [hD.condExp_ite_treatment ha_m hb_m ha_bdd hb_bdd] with ω hω
  rw [hω, neymanObjective_def]
  field_simp [ne_of_gt (hD.prob_pos t ω), ne_of_gt (hD.one_sub_prob_pos t ω),
    ne_of_gt (hp_pos ω), ne_of_gt (sub_pos.mpr (hp_lt ω))]

/-- Conditional unbiasedness and conditional first and second raw moment bounds for
$\widetilde{g}_{t, G}$. -/
theorem IsAdaptiveDesign.condExp_multigroupEstimatedGrad_moments {ℱ : Filtration ℕ m0}
    {P : Measure Ω} [IsProbabilityMeasure P] {pEff : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P pEff Z) {y : ℕ → Bool → ℝ} {C : ℝ} {t : ℕ}
    (_hC : 0 ≤ C) (hy1 : |y t true| ≤ C) (hy0 : |y t false| ≤ C)
    {pGroup : Ω → ℝ} (hp_meas : StronglyMeasurable[ℱ t] pGroup)
    (hp_pos : ∀ ω, 0 < pGroup ω) (hp_lt : ∀ ω, pGroup ω < 1)
    {HGrp HEff : ℝ} (hHGrp : 0 < HGrp) (hHEff : 0 < HEff) (hH_le : HGrp ≤ HEff)
    (heff_clip : ∀ ω, 1 / HEff ≤ pEff t ω ∧ pEff t ω ≤ 1 - 1 / HEff)
    (hg_clip : ∀ ω, 1 / HGrp ≤ pGroup ω ∧ pGroup ω ≤ 1 - 1 / HGrp) :
    (P[(fun ω ↦ multigroupEstimatedGrad y (pEff t ω) (pGroup ω) (Z t ω) t) | ℱ t] =ᵐ[P]
      fun ω ↦ neymanObjectiveDeriv y t (pGroup ω)) ∧
    (P[(fun ω ↦ |multigroupEstimatedGrad y (pEff t ω) (pGroup ω) (Z t ω) t|) | ℱ t] ≤ᵐ[P]
      fun _ ↦ 2 * C ^ 2 * HGrp * HEff) ∧
    (P[(fun ω ↦ multigroupEstimatedGrad y (pEff t ω) (pGroup ω) (Z t ω) t ^ 2) | ℱ t] ≤ᵐ[P]
      fun _ ↦ 2 * C ^ 4 * HGrp ^ 4 * HEff) := by
  have heff_m := hD.prob_stronglyMeasurable t
  have hinv_e : ∀ ω, 1 / pEff t ω ≤ HEff ∧ 1 / (1 - pEff t ω) ≤ HEff := fun ω ↦
    inv_le_of_clipped_bounds (hD.prob_pos t ω) (hD.one_sub_prob_pos t ω) hHEff
      (heff_clip ω).1 (heff_clip ω).2
  have hinv_g : ∀ ω, 1 / pGroup ω ≤ HGrp ∧ 1 / (1 - pGroup ω) ≤ HGrp := fun ω ↦
    inv_le_of_clipped_bounds (hp_pos ω) (sub_pos.mpr (hp_lt ω)) hHGrp
      (hg_clip ω).1 (hg_clip ω).2
  have ha_m : StronglyMeasurable[ℱ t] (fun ω ↦ y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)) :=
    stronglyMeasurable_const.div (heff_m.mul (hp_meas.pow 2))
  have hb_m : StronglyMeasurable[ℱ t]
      (fun ω ↦ y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)) :=
    stronglyMeasurable_const.div
      ((stronglyMeasurable_const.sub heff_m).mul ((stronglyMeasurable_const.sub hp_meas).pow 2))
  have ha_bdd : ∀ ω, |y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)| ≤ C ^ 2 * HEff * HGrp ^ 2 :=
    fun ω ↦ inv_quad_bdd hy1 (hD.prob_pos t ω) (hp_pos ω) (hinv_e ω).1 (hinv_g ω).1
  have hb_bdd : ∀ ω, |y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)| ≤
      C ^ 2 * HEff * HGrp ^ 2 :=
    fun ω ↦ inv_quad_bdd hy0 (hD.one_sub_prob_pos t ω) (sub_pos.mpr (hp_lt ω))
      (hinv_e ω).2 (hinv_g ω).2
  refine ⟨?_, ?_, ?_⟩
  · have ha_neg_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ -(y t true ^ 2 / (pEff t ω * pGroup ω ^ 2))) := ha_m.neg
    simp_rw [multigroupEstimatedGrad_def]
    filter_upwards [hD.condExp_ite_treatment ha_neg_m hb_m
      (fun ω ↦ by simpa [abs_neg] using ha_bdd ω) hb_bdd] with ω hω
    rw [hω, neymanObjectiveDeriv_def]
    field_simp [ne_of_gt (hD.prob_pos t ω), ne_of_gt (hD.one_sub_prob_pos t ω),
      ne_of_gt (hp_pos ω), ne_of_gt (sub_pos.mpr (hp_lt ω))]
  · have habs_eq : (fun ω ↦ |multigroupEstimatedGrad y (pEff t ω) (pGroup ω) (Z t ω) t|) =
        fun ω ↦ if Z t ω then y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)
          else y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2) := by
      ext ω; rw [multigroupEstimatedGrad_def]; split_ifs
      · have := hD.prob_pos t ω; have := hp_pos ω; rw [abs_neg, abs_of_nonneg (by positivity)]
      · have := hD.one_sub_prob_pos t ω; have := sub_pos.mpr (hp_lt ω)
        rw [abs_of_nonneg (by positivity)]
    have hterm : ∀ u v : ℝ, |u| ≤ C → 0 < v → 1 / v ≤ HGrp →
        u ^ 2 * (1 / v) ^ 2 ≤ C ^ 2 * HGrp * HEff := fun u v hu hv0 hv ↦
      (mul_le_mul (sq_le_of_abs_le hu) (pow_le_pow_left₀ (by positivity) hv 2)
        (by positivity) (sq_nonneg C)).trans
        (by rw [show C ^ 2 * HGrp ^ 2 = C ^ 2 * HGrp * HGrp by ring]
            exact mul_le_mul_of_nonneg_left hH_le (by positivity))
    rw [habs_eq]
    filter_upwards [hD.condExp_ite_treatment ha_m hb_m ha_bdd hb_bdd] with ω hω
    rw [hω, show pEff t ω * (y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)) +
        (1 - pEff t ω) * (y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)) =
        y t true ^ 2 * (1 / pGroup ω) ^ 2 + y t false ^ 2 * (1 / (1 - pGroup ω)) ^ 2 by
          field_simp [ne_of_gt (hD.prob_pos t ω), ne_of_gt (hD.one_sub_prob_pos t ω)]]
    linarith [hterm (y t true) (pGroup ω) hy1 (hp_pos ω) (hinv_g ω).1,
      hterm (y t false) (1 - pGroup ω) hy0 (sub_pos.mpr (hp_lt ω)) (hinv_g ω).2]
  · have hsq_eq : (fun ω ↦ multigroupEstimatedGrad y (pEff t ω) (pGroup ω) (Z t ω) t ^ 2) =
        fun ω ↦ if Z t ω then (y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)) ^ 2
          else (y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)) ^ 2 := by
      ext ω; rw [multigroupEstimatedGrad_def]; split_ifs <;> ring
    have ha_sq_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ (y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)) ^ 2) := ha_m.pow 2
    have hb_sq_m : StronglyMeasurable[ℱ t]
        (fun ω ↦ (y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)) ^ 2) := hb_m.pow 2
    have hterm4 : ∀ u a b : ℝ, |u| ≤ C → 0 < a → 0 < b → 1 / a ≤ HEff → 1 / b ≤ HGrp →
        (u ^ 2) ^ 2 * (1 / b) ^ 4 * (1 / a) ≤ C ^ 4 * HGrp ^ 4 * HEff :=
      fun u a b hu ha0 hb0 ha hb ↦
        have hu4 : (u ^ 2) ^ 2 ≤ C ^ 4 := by
          simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (sq_le_of_abs_le hu) 2
        mul_le_mul (mul_le_mul hu4 (pow_le_pow_left₀ (by positivity) hb 4)
          (by positivity) (by positivity)) ha (by positivity) (by positivity)
    rw [hsq_eq]
    filter_upwards [hD.condExp_ite_treatment ha_sq_m hb_sq_m
      (fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bdd ω) 2)
      (fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_bdd ω) 2)] with ω hω
    rw [hω, show pEff t ω * (y t true ^ 2 / (pEff t ω * pGroup ω ^ 2)) ^ 2 +
        (1 - pEff t ω) * (y t false ^ 2 / ((1 - pEff t ω) * (1 - pGroup ω) ^ 2)) ^ 2 =
        (y t true ^ 2) ^ 2 * (1 / pGroup ω) ^ 4 * (1 / pEff t ω) +
          (y t false ^ 2) ^ 2 * (1 / (1 - pGroup ω)) ^ 4 * (1 / (1 - pEff t ω)) by
          field_simp [ne_of_gt (hD.prob_pos t ω), ne_of_gt (hD.one_sub_prob_pos t ω)]]
    linarith [hterm4 (y t true) (pEff t ω) (pGroup ω) hy1 (hD.prob_pos t ω) (hp_pos ω)
        (hinv_e ω).1 (hinv_g ω).1,
      hterm4 (y t false) (1 - pEff t ω) (1 - pGroup ω) hy0 (hD.one_sub_prob_pos t ω)
        (sub_pos.mpr (hp_lt ω)) (hinv_e ω).2 (hinv_g ω).2]

end EstimatedLossAndGrad

/-! ### Convex Aggregation and General Meta-Design -/

section GeneralMultigroup

variable {𝒳 Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- Convex combination $p_{t, \mathrm{eff}} = \sum_{i : a_{t, i}} w_{t, i} p_{t, i}$. -/
def multigroupEffectiveProb (a : Fin d → Bool) (w pGroup : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, if a i then w i * pGroup i else 0

/-- Definitional unfolding of `multigroupEffectiveProb`. -/
lemma multigroupEffectiveProb_def (a : Fin d → Bool) (w pGroup : Fin d → ℝ) :
    multigroupEffectiveProb a w pGroup = ∑ i : Fin d, if a i then w i * pGroup i else 0 := by
  rfl

lemma multigroupEffectiveProb_clipped {a : Fin d → Bool} {w pGroup : Fin d → ℝ} {H : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : (∑ i : Fin d, if a i then w i else 0) = 1)
    (hp : ∀ i, a i = true → 1 / H ≤ pGroup i ∧ pGroup i ≤ 1 - 1 / H) :
    1 / H ≤ multigroupEffectiveProb a w pGroup ∧
      multigroupEffectiveProb a w pGroup ≤ 1 - 1 / H := by
  rw [multigroupEffectiveProb_def]
  have hmul : ∀ c : ℝ, c = ∑ i : Fin d, if a i then w i * c else 0 := fun c ↦ by
    conv_lhs => rw [← one_mul c, ← hw_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hmul (1 / H)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : a i = true
    · simpa [hi] using mul_le_mul_of_nonneg_left (hp i hi).1 (hw_nn i)
    · simp [hi]
  · conv_rhs => rw [hmul (1 - 1 / H)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : a i = true
    · simpa [hi] using mul_le_mul_of_nonneg_left (hp i hi).2 (hw_nn i)
    · simp [hi]

private lemma convexOn_sum_mem {ι : Type*} {S : Finset ι} {f : ℝ → ℝ} {D : Set ℝ}
    (hf : ConvexOn ℝ D f) :
    ∀ {w z : ι → ℝ}, (∀ i ∈ S, 0 ≤ w i) → (∑ i ∈ S, w i) = 1 → (∀ i ∈ S, z i ∈ D) →
      (∑ i ∈ S, w i * z i) ∈ D ∧ f (∑ i ∈ S, w i * z i) ≤ ∑ i ∈ S, w i * f (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro w z _ hsum _; simp at hsum
  | insert a u ha ih =>
      intro w z hw_nn hw_sum hz_D
      set W := ∑ i ∈ u, w i
      have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a u)
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
      have hw_split : w a + W = 1 := by simpa [W, Finset.sum_insert ha] using hw_sum
      have hza : z a ∈ D := hz_D a (Finset.mem_insert_self a u)
      rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
      · have hw_zero : ∀ i ∈ u, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            hw_nn i (Finset.mem_insert_of_mem hi)).mp hW0.symm
        have hwa1 : w a = 1 := by linarith
        have hid : ∀ φ : ι → ℝ, (∑ i ∈ insert a u, w i * φ i) = φ a := fun φ ↦ by
          rw [Finset.sum_insert ha, hwa1, one_mul,
            Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul], add_zero]
        rw [hid z, hid (fun i ↦ f (z i))]
        exact ⟨hza, le_rfl⟩
      · let w' : ι → ℝ := fun i ↦ w i / W
        have hw'_nn : ∀ i ∈ u, 0 ≤ w' i := fun i hi ↦
          div_nonneg (hw_nn i (Finset.mem_insert_of_mem hi)) hW_nn
        have hw'_sum : (∑ i ∈ u, w' i) = 1 := by
          simp only [w', ← Finset.sum_div]; exact div_self (ne_of_gt hW_pos)
        obtain ⟨hz_u, hle_u⟩ :=
          ih hw'_nn hw'_sum fun i hi ↦ hz_D i (Finset.mem_insert_of_mem hi)
        have hsplit : ∀ φ : ι → ℝ,
            (∑ i ∈ insert a u, w i * φ i) = w a • φ a + W • (∑ i ∈ u, w' i * φ i) := fun φ ↦ by
          rw [Finset.sum_insert ha]; simp only [smul_eq_mul, Finset.mul_sum, w']
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [ne_of_gt hW_pos]
        rw [hsplit z, hsplit (fun i ↦ f (z i))]
        exact ⟨hf.1 hza hz_u hwa hW_nn hw_split, (hf.2 hza hz_u hwa hW_nn hw_split).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hle_u hW_nn) _)⟩

/-- Convexity bound
$f_t(p_{t, \mathrm{eff}}) \le \sum_{G \in \mathcal{G}_t} w_{t, G} f_t(p_{t, G})$. -/
theorem neymanObjective_multigroupEffectiveProb_le (y : ℕ → Bool → ℝ) (t : ℕ)
    {a : Fin d → Bool} {w pGroup : Fin d → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : (∑ i : Fin d, if a i then w i else 0) = 1)
    (hp_Ioo : ∀ i, a i = true → pGroup i ∈ Set.Ioo (0 : ℝ) 1) :
    neymanObjective y t (multigroupEffectiveProb a w pGroup) ≤
      ∑ i : Fin d, if a i then w i * neymanObjective y t (pGroup i) else 0 := by
  set s := Finset.univ.filter fun i : Fin d ↦ a i = true
  have hconv := (convexOn_sum_mem (neymanObjective_convexOn y t)
    (fun i _ ↦ hw_nn i) (by rw [← hw_sum, Finset.sum_filter])
    (fun i hi ↦ hp_Ioo i (Finset.mem_filter.mp hi).2)).2
  simpa only [s, multigroupEffectiveProb_def, Finset.sum_filter] using hconv

/-- Effective treatment probability produced by the general multigroup meta-design
(`\label{alg:multigroup_general}`, Algorithm C.6), defaulting to $1/2$ if no group is active. -/
noncomputable def generalMultigroupProb (a : Fin d → Bool) (w pGroup : Fin d → ℝ) : ℝ :=
  if ∃ i, a i = true then multigroupEffectiveProb a w pGroup else 1 / 2

/-- Definitional unfolding of `generalMultigroupProb`. -/
lemma generalMultigroupProb_def (a : Fin d → Bool) (w pGroup : Fin d → ℝ) :
    generalMultigroupProb a w pGroup =
      if ∃ i, a i = true then multigroupEffectiveProb a w pGroup else 1 / 2 := by
  rfl

lemma generalMultigroupProb_clipped {a : Fin d → Bool} {w pGroup : Fin d → ℝ} {H : ℝ}
    (hH2 : 2 ≤ H) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : (∃ i, a i = true) → (∑ i : Fin d, if a i then w i else 0) = 1)
    (hp : ∀ i, a i = true → 1 / H ≤ pGroup i ∧ pGroup i ≤ 1 - 1 / H) :
    1 / H ≤ generalMultigroupProb a w pGroup ∧ generalMultigroupProb a w pGroup ≤ 1 - 1 / H := by
  rw [generalMultigroupProb_def]
  split_ifs with ha
  · exact multigroupEffectiveProb_clipped hw_nn (hw_sum ha) hp
  · have hH_pos : 0 < H := by linarith
    have hle : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH2
    constructor <;> linarith

private lemma continuousOn_finset_sum_fun {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {s : Set ℝ} (hf : ∀ x ∈ S, ContinuousOn (f x) s) :
    ContinuousOn (fun r ↦ ∑ x ∈ S, f x r) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integrable_groupSubsequenceRegret {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {pEff : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P pEff Z) (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    {C : ℝ} (hy_bdd : ∀ t b, |y t b| ≤ C)
    {H : ℕ → ℝ} (hH2 : ∀ t, 2 ≤ H t) {q : ℕ → Ω → ℝ}
    (hq_meas : ∀ t, StronglyMeasurable[ℱ t] (q t))
    (hq_clip : ∀ t ω, 1 / H t ≤ q t ω ∧ q t ω ≤ 1 - 1 / H t) (T : ℕ) :
    Integrable (fun ω ↦ groupSubsequenceRegret G x y (fun t ↦ q t ω) T) P := by
  have hH_pos : ∀ t, 0 < H t := fun t ↦ by linarith [hH2 t]
  have hq_pos : ∀ t ω, 0 < q t ω :=
    fun t ω ↦ lt_of_lt_of_le (one_div_pos.mpr (hH_pos t)) (hq_clip t ω).1
  have hq_one_sub : ∀ t ω, 0 < 1 - q t ω := fun t ω ↦ by
    have := one_div_pos.mpr (hH_pos t); linarith [(hq_clip t ω).2]
  let obj : Ω → ℝ → ℝ := fun ω r ↦ ∑ t ∈ Finset.range T,
    G.indicator (fun _ ↦ neymanObjective y t (q t ω) - neymanObjective y t r) (x t)
  have hmeas_r : ∀ r : ℝ, StronglyMeasurable[ℱ T] (fun ω ↦ obj ω r) := fun r ↦
    Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ by
      by_cases hx : x t ∈ G
      · simp only [Set.indicator_of_mem hx]
        exact ((stronglyMeasurable_neymanObjective y t (hq_meas t)).sub
          stronglyMeasurable_const).mono (ℱ.mono (le_of_lt (Finset.mem_range.mp ht)))
      · simp only [Set.indicator_of_notMem hx]; exact stronglyMeasurable_const
  have hmeas_sup : StronglyMeasurable[ℱ T]
      (fun ω ↦ groupSubsequenceRegret G x y (fun t ↦ q t ω) T) := by
    have hrat : (fun ω ↦ groupSubsequenceRegret G x y (fun t ↦ q t ω) T) =
        fun ω ↦ ⨆ r : ℚ, if (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then obj ω r else obj ω (1 / 2) := by
      ext ω; rw [groupSubsequenceRegret_def]; refine le_antisymm ?_ ?_
      · refine csSup_le (Set.Nonempty.image _ ⟨1 / 2, by norm_num, by norm_num⟩) ?_
        rintro _ ⟨pStar, hpStar, rfl⟩
        have hp0 := (Set.mem_Ioo.mp hpStar).1; have hp1 := (Set.mem_Ioo.mp hpStar).2
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hcont : ContinuousOn (obj ω) (Set.Ioo 0 1) := by
          refine continuousOn_finset_sum_fun _ _ fun t _ ↦ ?_
          by_cases hx : x t ∈ G
          · simp only [Set.indicator_of_mem hx, neymanObjective_def]
            exact continuousOn_const.sub ((continuousOn_const.div continuousOn_id
                fun r hr ↦ ne_of_gt (Set.mem_Ioo.mp hr).1).add
              (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
                fun r hr ↦ ne_of_gt (sub_pos.mpr (Set.mem_Ioo.mp hr).2)))
          · simp [Set.indicator_of_notMem hx, continuousOn_const]
        obtain ⟨δ, _, hdist⟩ := Metric.continuousOn_iff.mp hcont pStar hpStar ε hε
        obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn
          (show max 0 (pStar - δ / 2) < pStar by rw [max_lt_iff]; exact ⟨hp0, by linarith⟩)
        have hr_Ioo : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (le_max_left 0 _) hr_gt, lt_trans hr_lt hp1⟩
        have hle_r := hdist (r : ℝ) hr_Ioo (by
          rw [Real.dist_eq, abs_lt]
          have := lt_of_le_of_lt (le_max_right 0 (pStar - δ / 2)) hr_gt; constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at hle_r
        have hsum_bdd : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            obj ω s ≤ ∑ t ∈ Finset.range T, |neymanObjective y t (q t ω)| := fun s hs ↦
          Finset.sum_le_sum fun t _ ↦ by
            by_cases hx : x t ∈ G
            · rw [Set.indicator_of_mem hx]
              have h0 := (Set.mem_Ioo.mp hs).1; have h1 := sub_pos.mpr (Set.mem_Ioo.mp hs).2
              have hnn : 0 ≤ neymanObjective y t s := by rw [neymanObjective_def]; positivity
              linarith [le_abs_self (neymanObjective y t (q t ω))]
            · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
        let g : ℚ → ℝ := fun r' ↦ if (r' : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then obj ω r' else obj ω (1 / 2)
        have hci : g r ≤ ⨆ r' : ℚ, g r' :=
          le_ciSup ⟨∑ t ∈ Finset.range T, |neymanObjective y t (q t ω)|,
            by rintro _ ⟨r', rfl⟩; dsimp only [g]; split_ifs with hr'
               · exact hsum_bdd r' hr'
               · exact hsum_bdd (1 / 2) ⟨by norm_num, by norm_num⟩⟩ r
        have hgr : g r = obj ω r := ite_eq_left_iff.mpr fun h ↦ False.elim (h hr_Ioo)
        linarith
      · refine ciSup_le fun r' ↦ ?_; split_ifs with hr'
        · exact le_csSup (groupSubsequenceRegret_bddAbove G x y (fun t ↦ q t ω) T) ⟨r', hr', rfl⟩
        · exact le_csSup (groupSubsequenceRegret_bddAbove G x y (fun t ↦ q t ω) T)
            ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [hrat]; refine Measurable.stronglyMeasurable (Measurable.iSup fun r' ↦ ?_)
    split_ifs <;> exact (hmeas_r _).measurable
  refine hD.integrable_of_bounded hmeas_sup
    (B := ∑ t ∈ Finset.range T, (2 * C ^ 2 * H t + 4 * C ^ 2)) fun ω ↦ ?_
  have hq_bdd : ∀ t, |neymanObjective y t (q t ω)| ≤ 2 * C ^ 2 * H t := fun t ↦
    abs_neymanObjective_le (hy_bdd t true) (hy_bdd t false) (hH_pos t)
      (hq_pos t ω) (hq_one_sub t ω) (hq_clip t ω).1 (hq_clip t ω).2
  have hB_nn : ∀ t, 0 ≤ 2 * C ^ 2 * H t + 4 * C ^ 2 := fun t ↦ by have := hH_pos t; positivity
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have hhalf := le_groupSubsequenceRegret G x y (fun t ↦ q t ω) T
      (q := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hlb : -(∑ t ∈ Finset.range T, (2 * C ^ 2 * H t + 4 * C ^ 2)) ≤ obj ω (1 / 2) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hx : x t ∈ G
      · rw [Set.indicator_of_mem hx]
        have h1 := sq_le_of_abs_le (hy_bdd t true); have h0 := sq_le_of_abs_le (hy_bdd t false)
        have hhalf_eq : neymanObjective y t (1 / 2) = 2 * y t true ^ 2 + 2 * y t false ^ 2 := by
          rw [neymanObjective_def]; ring
        linarith [(abs_le.mp (hq_bdd t)).1]
      · rw [Set.indicator_of_notMem hx]; linarith [hB_nn t]
    linarith
  · refine groupSubsequenceRegret_le fun r hr ↦ Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hx : x t ∈ G
    · rw [Set.indicator_of_mem hx]
      have h0 := (Set.mem_Ioo.mp hr).1; have h1 := sub_pos.mpr (Set.mem_Ioo.mp hr).2
      have hnn : 0 ≤ neymanObjective y t r := by rw [neymanObjective_def]; positivity
      linarith [(abs_le.mp (hq_bdd t)).2, sq_nonneg C]
    · rw [Set.indicator_of_notMem hx]; exact hB_nn t

private lemma integrable_sleepingExpertsRegret {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero d] {pEff : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P pEff Z) (a : ℕ → Fin d → Bool) {ℓ w : ℕ → Ω → Fin d → ℝ}
    (hℓ_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ t ω i))
    (hw_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ w t ω i))
    {B : ℕ → ℝ} (hB_nn : ∀ t, 0 ≤ B t) (hℓ_bdd : ∀ t ω i, |ℓ t ω i| ≤ B t)
    (hw_nn : ∀ t ω i, 0 ≤ w t ω i) (hw_sum_le : ∀ t ω, ∑ i : Fin d, w t ω i ≤ 1) (T : ℕ) :
    Integrable (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) P := by
  have hmeas_i : ∀ i : Fin d, StronglyMeasurable[ℱ T] (fun ω ↦ ∑ t ∈ Finset.range T,
      if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0) := fun i ↦
    Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ by
      by_cases hai : a t i = true
      · simp only [hai, ↓reduceIte]
        have ht_le : t + 1 ≤ T := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
        exact ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          ((hℓ_meas t j).mono (ℱ.mono ht_le)).mul
            ((hw_meas t j).mono (ℱ.mono (le_trans (Nat.le_succ t) ht_le))))).sub
          ((hℓ_meas t i).mono (ℱ.mono ht_le))
      · simp only [hai]; exact stronglyMeasurable_const
  have hmeas_sup : StronglyMeasurable[ℱ T]
      (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) := by
    have heq : (fun ω ↦ sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T) =
        fun ω ↦ ⨆ i : Fin d, ∑ t ∈ Finset.range T,
          if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0 := by
      ext ω; rw [sleepingExpertsRegret_def]
      let f : Fin d → ℝ := fun i ↦ ∑ t ∈ Finset.range T,
        if a t i then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i) else 0
      exact le_antisymm
        (csSup_le (Set.range_nonempty _)
          (by rintro _ ⟨i, rfl⟩; exact le_ciSup (Finite.bddAbove_range f) i))
        (ciSup_le fun i ↦ le_csSup (Set.Finite.bddAbove (Set.finite_range f)) ⟨i, rfl⟩)
    rw [heq]; exact Measurable.stronglyMeasurable (Measurable.iSup fun i ↦ (hmeas_i i).measurable)
  have hdot_bdd : ∀ t ω, |∑ j : Fin d, ℓ t ω j * w t ω j| ≤ B t := fun t ω ↦ calc
    |∑ j : Fin d, ℓ t ω j * w t ω j|
      ≤ ∑ j : Fin d, |ℓ t ω j| * w t ω j := by
          simpa [abs_mul, abs_of_nonneg (hw_nn t ω _)] using
            Finset.abs_sum_le_sum_abs (fun j ↦ ℓ t ω j * w t ω j) Finset.univ
    _ ≤ ∑ j : Fin d, B t * w t ω j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hℓ_bdd t ω j) (hw_nn t ω j)
    _ ≤ B t := by
          rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left (hw_sum_le t ω) (hB_nn t)
  refine hD.integrable_of_bounded hmeas_sup (B := ∑ t ∈ Finset.range T, (2 * B t)) fun ω ↦ ?_
  rw [abs_le]; refine ⟨?_, ?_⟩
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero ‹NeZero d›.out⟩
    have hge : (∑ t ∈ Finset.range T,
        if a t i₀ then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i₀) else 0) ≤
        sleepingExpertsRegret a (fun t i ↦ ℓ t ω i) (fun t i ↦ w t ω i) T := by
      rw [sleepingExpertsRegret_def]
      exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i₀, rfl⟩
    have hlb : -(∑ t ∈ Finset.range T, (2 * B t)) ≤ ∑ t ∈ Finset.range T,
        if a t i₀ then ((∑ j : Fin d, ℓ t ω j * w t ω j) - ℓ t ω i₀) else 0 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
      · linarith [(abs_le.mp (hdot_bdd t ω)).1, (abs_le.mp (hℓ_bdd t ω i₀)).2]
      · linarith [hB_nn t]
    linarith
  · rw [sleepingExpertsRegret_le_iff]; intro i; refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
    · linarith [(abs_le.mp (hdot_bdd t ω)).2, (abs_le.mp (hℓ_bdd t ω i)).1]
    · linarith [hB_nn t]

/-- General multigroup regret decomposition, per-group bound (`\label{thm:multigroup_general}`,
Theorem C.4 Part 1): for each group $G_i \in \mathcal{G}$,
$\mathrm{RegVar}_T(\mathcal{A}; G_i) \le \mathbb{E}[\mathrm{RegSE}_T] +
\mathrm{RegVar}_T(\mathcal{A}_{\mathrm{ATE}}(G_i))$. -/
theorem generalMultigroup_groupConditionalRegret_le {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero d] {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {w pGroup : ℕ → Ω → Fin d → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ generalMultigroupProb (groupActiveIndicator G x t) (w t ω) (pGroup t ω)) Z)
    {C : ℝ} (hC : 0 ≤ C) (hy_bdd : ∀ t b, |y t b| ≤ C)
    {H : ℕ → ℝ} (hH2 : ∀ t, 2 ≤ H t)
    (hw_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ w t ω i))
    (hw_nn : ∀ t ω i, 0 ≤ w t ω i)
    (hw_inactive : ∀ t ω i, groupActiveIndicator G x t i = false → w t ω i = 0)
    (hw_sum : ∀ t ω, (∃ i, groupActiveIndicator G x t i = true) → ∑ i : Fin d, w t ω i = 1)
    (hp_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ pGroup t ω i))
    (hp_clip : ∀ t ω i, 1 / H t ≤ pGroup t ω i ∧ pGroup t ω i ≤ 1 - 1 / H t)
    (T : ℕ) (i : Fin d) :
    let a := groupActiveIndicator G x
    let pEff := fun t ω ↦ generalMultigroupProb (a t) (w t ω) (pGroup t ω)
    let ℓEst := fun t ω j ↦
      if a t j then multigroupEstimatedLoss y (pEff t ω) (pGroup t ω j) (Z t ω) t else 0
    groupConditionalNeymanRegret P (G i) x y pEff T ≤
      (∫ ω, sleepingExpertsRegret a (fun t j ↦ ℓEst t ω j) (fun t j ↦ w t ω j) T ∂P) +
        groupConditionalNeymanRegret P (G i) x y (fun t ω ↦ pGroup t ω i) T := by
  intro a pEff ℓEst
  have hH_pos : ∀ t, 0 < H t := fun t ↦ by linarith [hH2 t]
  have hp_pos : ∀ t ω i, 0 < pGroup t ω i :=
    fun t ω i ↦ lt_of_lt_of_le (one_div_pos.mpr (hH_pos t)) (hp_clip t ω i).1
  have hp_one_sub : ∀ t ω i, 0 < 1 - pGroup t ω i := fun t ω i ↦ by
    have := one_div_pos.mpr (hH_pos t); linarith [(hp_clip t ω i).2]
  have hw_act_sum :
      ∀ t ω, (∃ i, a t i = true) → (∑ i : Fin d, if a t i then w t ω i else 0) = 1 :=
    fun t ω ha ↦ by
      rw [← hw_sum t ω ha]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hai : a t i
      · simp [hw_inactive t ω i hai]
      · simp
  have heff_clip : ∀ t ω, 1 / H t ≤ pEff t ω ∧ pEff t ω ≤ 1 - 1 / H t := fun t ω ↦
    generalMultigroupProb_clipped (hH2 t) (hw_nn t ω) (hw_act_sum t ω)
      (fun i _ ↦ hp_clip t ω i)
  have hCH_nn : ∀ t, 0 ≤ C ^ 2 * H t ^ 2 := fun t ↦ by positivity
  have hℓ_bdd : ∀ t ω i, |ℓEst t ω i| ≤ C ^ 2 * H t ^ 2 := fun t ω i ↦ by
    dsimp only [ℓEst]; split_ifs with hai
    · exact abs_multigroupEstimatedLoss_le hC (hy_bdd t true) (hy_bdd t false) (hH_pos t)
        (hD.prob_pos t ω) (hD.one_sub_prob_pos t ω) (heff_clip t ω).1 (heff_clip t ω).2
        (hp_pos t ω i) (hp_one_sub t ω i) (hp_clip t ω i).1 (hp_clip t ω i).2 (Z t ω)
    · rw [abs_zero]; exact hCH_nn t
  have hℓ_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓEst t ω i) := fun t i ↦ by
    dsimp only [ℓEst]; by_cases hai : a t i = true
    · simp only [hai, ↓reduceIte, multigroupEstimatedLoss_def]
      have he_m := (hD.prob_stronglyMeasurable t).mono (ℱ.mono (Nat.le_succ t))
      have hg_m := (hp_meas t i).mono (ℱ.mono (Nat.le_succ t))
      let _ : MeasurableSpace Ω := ℱ (t + 1)
      exact StronglyMeasurable.ite (hD.treatment_measurable t (measurableSet_singleton true))
        (stronglyMeasurable_const.div (he_m.mul hg_m))
        (stronglyMeasurable_const.div ((stronglyMeasurable_const.sub he_m).mul
          (stronglyMeasurable_const.sub hg_m)))
    · simp only [hai]; exact stronglyMeasurable_const
  have hℓ_int : ∀ t i, Integrable (fun ω ↦ ℓEst t ω i) P := fun t i ↦
    hD.integrable_of_bounded (hℓ_meas t i) (hℓ_bdd t · i)
  have hw_le_one : ∀ t ω i, w t ω i ≤ 1 := fun t ω i ↦ by
    by_cases hai : a t i = true
    · rw [← hw_sum t ω ⟨i, hai⟩]
      exact Finset.single_le_sum (fun j _ ↦ hw_nn t ω j) (Finset.mem_univ i)
    · rw [hw_inactive t ω i (Bool.eq_false_iff.mpr hai)]; exact zero_le_one
  have hw_sum_le : ∀ t ω, ∑ i : Fin d, w t ω i ≤ 1 := fun t ω ↦ by
    by_cases ha : ∃ i, a t i = true
    · exact le_of_eq (hw_sum t ω ha)
    · push Not at ha
      have : ∀ i, w t ω i = 0 := fun i ↦ hw_inactive t ω i (Bool.eq_false_iff.mpr (ha i))
      simp [this]
  have hwℓ_int : ∀ t j, Integrable (fun ω ↦ ℓEst t ω j * w t ω j) P := fun t j ↦
    hD.integrable_of_bounded ((hℓ_meas t j).mul ((hw_meas t j).mono (ℱ.mono (Nat.le_succ t))))
      (B := C ^ 2 * H t ^ 2) fun ω ↦ by
        rw [abs_mul, abs_of_nonneg (hw_nn t ω j)]
        simpa using mul_le_mul (hℓ_bdd t ω j) (hw_le_one t ω j) (hw_nn t ω j) (hCH_nn t)
  have hney_bdd : ∀ t ω i, |neymanObjective y t (pGroup t ω i)| ≤ 2 * C ^ 2 * H t :=
    fun t ω i ↦ abs_neymanObjective_le (hy_bdd t true) (hy_bdd t false) (hH_pos t)
      (hp_pos t ω i) (hp_one_sub t ω i) (hp_clip t ω i).1 (hp_clip t ω i).2
  have hney_int := fun t i ↦
    hD.integrable_of_bounded (stronglyMeasurable_neymanObjective y t (hp_meas t i))
      (hney_bdd t · i)
  have hwney_int : ∀ t j, Integrable (fun ω ↦ neymanObjective y t (pGroup t ω j) * w t ω j) P :=
    fun t j ↦ hD.integrable_of_bounded
      ((stronglyMeasurable_neymanObjective y t (hp_meas t j)).mul (hw_meas t j))
      (B := 2 * C ^ 2 * H t) fun ω ↦ by
        have hHt := hH_pos t; rw [abs_mul, abs_of_nonneg (hw_nn t ω j)]
        simpa using mul_le_mul (hney_bdd t ω j) (hw_le_one t ω j) (hw_nn t ω j) (by positivity)
  have hce_i : ∀ t j, a t j = true →
      P[(fun ω ↦ ℓEst t ω j) | ℱ t] =ᵐ[P] fun ω ↦ neymanObjective y t (pGroup t ω j) :=
    fun t j haj ↦ by
      simpa [ℓEst, haj] using hD.condExp_multigroupEstimatedLoss y t (hp_meas t j)
        (hp_pos t · j) (fun ω ↦ sub_pos.mp (hp_one_sub t ω j)) (hH_pos t)
        (heff_clip t) (fun ω ↦ hp_clip t ω j)
  have hce_wℓ : ∀ t j, a t j = true →
      ∫ ω, ℓEst t ω j * w t ω j ∂P = ∫ ω, neymanObjective y t (pGroup t ω j) * w t ω j ∂P :=
    fun t j haj ↦ by
      have hcomm : (fun ω ↦ ℓEst t ω j * w t ω j) = (fun ω ↦ w t ω j) * (fun ω ↦ ℓEst t ω j) :=
        funext fun ω ↦ mul_comm _ _
      rw [hcomm, ← integral_condExp (ℱ.le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hw_meas t j)
        (hcomm ▸ hwℓ_int t j) (hℓ_int t j), hce_i t j haj] with ω h1 h2
      simp only [Pi.mul_apply] at h1; rw [h1, h2, mul_comm]
  have hce_ℓ : ∀ t i, a t i = true →
      ∫ ω, ℓEst t ω i ∂P = ∫ ω, neymanObjective y t (pGroup t ω i) ∂P := fun t i hai ↦ by
    rw [← integral_condExp (ℱ.le t)]; exact integral_congr_ae (hce_i t i hai)
  have hse_int :=
    integrable_sleepingExpertsRegret hD a hℓ_meas hw_meas hCH_nn hℓ_bdd hw_nn hw_sum_le T
  have hgrp_int := integrable_groupSubsequenceRegret hD (G i) x y hy_bdd hH2
    (fun t ↦ hp_meas t i) (fun t ω ↦ hp_clip t ω i) T
  have heff_int := integrable_groupSubsequenceRegret hD (G i) x y hy_bdd hH2
    hD.prob_stronglyMeasurable heff_clip T
  have hptwise : ∀ ω, groupSubsequenceRegret (G i) x y (fun t ↦ pEff t ω) T ≤
      (∑ t ∈ Finset.range T, if a t i then
        (∑ j : Fin d, neymanObjective y t (pGroup t ω j) * w t ω j) -
          neymanObjective y t (pGroup t ω i) else 0) +
      groupSubsequenceRegret (G i) x y (fun t ↦ pGroup t ω i) T := fun ω ↦
    groupSubsequenceRegret_le fun q hq ↦ by
      have hq_le := le_groupSubsequenceRegret (G i) x y (fun t ↦ pGroup t ω i) T hq
      have hterm : ∀ t, (G i).indicator (fun _ ↦ neymanObjective y t (pEff t ω) -
          neymanObjective y t q) (x t) ≤
          (if a t i then (∑ j : Fin d, neymanObjective y t (pGroup t ω j) * w t ω j) -
            neymanObjective y t (pGroup t ω i) else 0) +
          (G i).indicator (fun _ ↦ neymanObjective y t (pGroup t ω i) -
            neymanObjective y t q) (x t) := fun t ↦ by
        by_cases hx : x t ∈ G i
        · have hai : a t i = true := (groupActiveIndicator_eq_true G x t i).mpr hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            ite_eq_left_iff.mpr (by simp [hai])]
          have hpEff_eq : pEff t ω = multigroupEffectiveProb (a t) (w t ω) (pGroup t ω) := by
            dsimp only [pEff]
            rw [generalMultigroupProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨i, hai⟩)]
          have hconv := neymanObjective_multigroupEffectiveProb_le y t (hw_nn t ω)
            (hw_act_sum t ω ⟨i, hai⟩) (fun j _ ↦ ⟨hp_pos t ω j, sub_pos.mp (hp_one_sub t ω j)⟩)
          have hsum_comm : (∑ j : Fin d,
              if a t j then w t ω j * neymanObjective y t (pGroup t ω j) else 0) =
              ∑ j : Fin d, neymanObjective y t (pGroup t ω j) * w t ω j :=
            Finset.sum_congr rfl fun j _ ↦ by
              cases haj : a t j
              · simp [hw_inactive t ω j haj]
              · simp [mul_comm]
          rw [hpEff_eq]; linarith
        · have hai : a t i = false := (groupActiveIndicator_eq_false G x t i).mpr hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp [hai]
      have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hterm t
      rw [Finset.sum_add_distrib] at hsum; linarith
  have hpiece_int : ∀ (f : ℕ → Ω → Fin d → ℝ), (∀ t j, Integrable (fun ω ↦ f t ω j) P) →
      (∀ t j, Integrable (fun ω ↦ f t ω j * w t ω j) P) → ∀ t, Integrable (fun ω ↦
        if a t i then (∑ j : Fin d, f t ω j * w t ω j) - f t ω i else 0) P := fun f hf hfw t ↦ by
    by_cases hai : a t i = true
    · simp only [hai, ↓reduceIte]
      exact (integrable_finset_sum_fun Finset.univ _ fun j _ ↦ hfw t j).sub (hf t i)
    · simp only [hai]; exact integrable_zero _ _ _
  have hterm1_piece := hpiece_int (fun t ω j ↦ neymanObjective y t (pGroup t ω j))
    hney_int hwney_int
  have hterm2_piece := hpiece_int ℓEst hℓ_int hwℓ_int
  have hterm1_int := integrable_finset_sum_fun (Finset.range T) _ fun t _ ↦ hterm1_piece t
  have hterm1_eq : ∫ ω, (∑ t ∈ Finset.range T, if a t i then
      (∑ j : Fin d, neymanObjective y t (pGroup t ω j) * w t ω j) -
        neymanObjective y t (pGroup t ω i) else 0) ∂P =
      ∫ ω, (∑ t ∈ Finset.range T,
        if a t i then (∑ j : Fin d, ℓEst t ω j * w t ω j) - ℓEst t ω i else 0) ∂P := by
    rw [integral_finset_sum_fun (Finset.range T) _ fun t _ ↦ hterm1_piece t,
      integral_finset_sum_fun (Finset.range T) _ fun t _ ↦ hterm2_piece t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hai : a t i = true
    · simp only [hai, ↓reduceIte]
      rw [integral_sub (integrable_finset_sum_fun Finset.univ _ fun j _ ↦ hwney_int t j)
          (hney_int t i),
        integral_sub (integrable_finset_sum_fun Finset.univ _ fun j _ ↦ hwℓ_int t j)
          (hℓ_int t i),
        integral_finset_sum_fun Finset.univ _ fun j _ ↦ hwney_int t j,
        integral_finset_sum_fun Finset.univ _ fun j _ ↦ hwℓ_int t j, hce_ℓ t i hai]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases haj : a t j = true
      · exact (hce_wℓ t j haj).symm
      · simp_rw [hw_inactive t _ j (Bool.eq_false_iff.mpr haj), mul_zero]
    · simp only [hai]; rfl
  have hse_le : ∫ ω, (∑ t ∈ Finset.range T,
      if a t i then (∑ j : Fin d, ℓEst t ω j * w t ω j) - ℓEst t ω i else 0) ∂P ≤
      ∫ ω, sleepingExpertsRegret a (fun t j ↦ ℓEst t ω j) (fun t j ↦ w t ω j) T ∂P :=
    integral_mono (integrable_finset_sum_fun (Finset.range T) _ fun t _ ↦ hterm2_piece t)
      hse_int fun ω ↦ by
        rw [sleepingExpertsRegret_def]
        exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩
  have hmono := integral_mono heff_int (hterm1_int.add hgrp_int) hptwise
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hterm1_int hgrp_int] at hmono
  simp_rw [← groupConditionalNeymanRegret_def] at hmono
  linarith

/-- General multigroup regret decomposition (`\label{thm:multigroup_general}`, Theorem C.4
Part 1, max over groups): $\mathrm{RegVarMG}_T(\mathcal{A}; \mathcal{G}) \le
\mathbb{E}[\mathrm{RegSE}_T] + \max_{G \in \mathcal{G}}
\mathrm{RegVar}_T(\mathcal{A}_{\mathrm{ATE}}(G))$. -/
theorem generalMultigroupRegret_le {P : Measure Ω} [IsProbabilityMeasure P] [NeZero d]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {w pGroup : ℕ → Ω → Fin d → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P
      (fun t ω ↦ generalMultigroupProb (groupActiveIndicator G x t) (w t ω) (pGroup t ω)) Z)
    {C : ℝ} (hC : 0 ≤ C) (hy_bdd : ∀ t b, |y t b| ≤ C)
    {H : ℕ → ℝ} (hH2 : ∀ t, 2 ≤ H t)
    (hw_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ w t ω i))
    (hw_nn : ∀ t ω i, 0 ≤ w t ω i)
    (hw_inactive : ∀ t ω i, groupActiveIndicator G x t i = false → w t ω i = 0)
    (hw_sum : ∀ t ω, (∃ i, groupActiveIndicator G x t i = true) → ∑ i : Fin d, w t ω i = 1)
    (hp_meas : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ pGroup t ω i))
    (hp_clip : ∀ t ω i, 1 / H t ≤ pGroup t ω i ∧ pGroup t ω i ≤ 1 - 1 / H t)
    (T : ℕ) :
    let a := groupActiveIndicator G x
    let pEff := fun t ω ↦ generalMultigroupProb (a t) (w t ω) (pGroup t ω)
    let ℓEst := fun t ω i ↦
      if a t i then multigroupEstimatedLoss y (pEff t ω) (pGroup t ω i) (Z t ω) t else 0
    multigroupNeymanRegret P G x y pEff T ≤
      (∫ ω, sleepingExpertsRegret a (fun t i ↦ ℓEst t ω i) (fun t i ↦ w t ω i) T ∂P) +
        sSup (Set.range fun i : Fin d ↦
          groupConditionalNeymanRegret P (G i) x y (fun t ω ↦ pGroup t ω i) T) := by
  intro a pEff ℓEst
  rw [multigroupNeymanRegret_le_iff]
  intro i
  have hi := generalMultigroup_groupConditionalRegret_le hD hC hy_bdd hH2 hw_meas hw_nn
    hw_inactive hw_sum hp_meas hp_clip T i
  have hsup : groupConditionalNeymanRegret P (G i) x y (fun t ω ↦ pGroup t ω i) T ≤
      sSup (Set.range fun j : Fin d ↦
        groupConditionalNeymanRegret P (G j) x y (fun t ω ↦ pGroup t ω j) T) :=
    le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩
  exact hi.trans (add_le_add_right hsup _)

end GeneralMultigroup

end Papers.arxiv_2502_17427
