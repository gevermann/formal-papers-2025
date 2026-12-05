module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06765.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Tighter ERM Lower Bounds and Holdout Upper Bound

Formalization of Appendix A (`app:a-tighter-bound`) and the Section 5 holdout upper bound
(`sec:discussion`) of `main.tex` and `supp.tex`:

- **Chernoff parameter & empirical multiplicative Chernoff
  (`lemma:empirical_multiplicative_chernoff`)**:
  `chernoffDelta` solves `-\Delta - \log(1 - \Delta) = \log(1/\alpha)/S` on `(0, 1]` and satisfies
  `\P((1 - \Delta(\alpha, S)) S \le \E[S]) \ge 1 - \alpha`.
- **Tighter truncated & bounded ERM lower bounds (`thm:low_complexity_trunc_loss`,
  `thm:low_complexity_bounded_loss`)**: `ermTruncLowerBound`, `dfLowerBound_ermTruncLowerBound`,
  `ermTruncLowerBound_ge_sub_sqrt`,
  `ermBoundedLowerBound`, `dfLowerBound_ermBoundedLowerBound`, and
  `ermBoundedLowerBound_ge_sub_sqrt`.
- **Holdout upper bound (`sec:discussion`)**: `holdoutUpperBound` and
  `dfUpperBound_holdoutUpperBound` using sample splitting and Hoeffding's inequality.

## Main declarations

- `Papers.arxiv_2502_06765.chernoffDelta`
- `Papers.arxiv_2502_06765.empirical_multiplicative_chernoff`
- `Papers.arxiv_2502_06765.ermTruncLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_ermTruncLowerBound`
- `Papers.arxiv_2502_06765.ermTruncLowerBound_ge_sub_sqrt`
- `Papers.arxiv_2502_06765.ermBoundedLowerBound`,
  `Papers.arxiv_2502_06765.dfLowerBound_ermBoundedLowerBound`
- `Papers.arxiv_2502_06765.ermBoundedLowerBound_ge_sub_sqrt`
- `Papers.arxiv_2502_06765.holdoutUpperBound`,
  `Papers.arxiv_2502_06765.dfUpperBound_holdoutUpperBound`

## Source correspondence

Formalizes `supp.tex` (Appendix A, lines 14–116) and
`main.tex` (line 482).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06765

/-! ### 1. Chernoff Parameter and Empirical Multiplicative Chernoff -/

section ChernoffDelta

private def chernoffPhi (u : ℝ) : ℝ := -u - Real.log (1 - u)

private lemma chernoffPhi_zero : chernoffPhi 0 = 0 := by simp [chernoffPhi]

private lemma hasDerivAt_chernoffPhi {u : ℝ} (hu : u < 1) :
    HasDerivAt chernoffPhi (u / (1 - u)) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u :=
    ((hasDerivAt_id u).const_sub 1).log h1u.ne'
  refine (h1.sub h2).congr_deriv ?_
  field_simp [h1u.ne']
  ring

private lemma strictMonoOn_chernoffPhi : StrictMonoOn chernoffPhi (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.neg).sub
      ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hu.2).ne')
  · intro u hu
    rw [interior_Ico] at hu
    rw [(hasDerivAt_chernoffPhi hu.2).deriv]
    exact div_pos hu.1 (sub_pos.mpr hu.2)

private lemma sq_div_two_le_chernoffPhi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 ≤ chernoffPhi u := by
  let g : ℝ → ℝ := fun x ↦ chernoffPhi x - x ^ 2 / 2
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      exact ((continuousAt_id.neg).sub
        ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hx.2).ne')).sub
        ((continuousAt_id.pow 2).div_const 2)
    · intro x hx
      rw [interior_Ico] at hx
      have hd1 := hasDerivAt_chernoffPhi hx.2
      have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_id x).pow 2).div_const 2
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd1 := hasDerivAt_chernoffPhi hx.2
      have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_id x).pow 2).div_const 2
      have hd : HasDerivAt g (x / (1 - x) - x) x := hd1.sub hd2
      rw [hd.deriv]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have halg : x / (1 - x) - x = x ^ 2 / (1 - x) := by field_simp [h1x.ne']; ring
      rw [halg]
      positivity
  have hg0 : g 0 = 0 := by simp [g, chernoffPhi_zero]
  have hle := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private lemma exists_chernoffDelta_eq {c : ℝ} (hc : 0 < c) :
    ∃! u ∈ Set.Ioo (0 : ℝ) 1, chernoffPhi u = c := by
  let b : ℝ := 1 - Real.exp (-(c + 1))
  have hexp_lt : Real.exp (-(c + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(c + 1)) := Real.exp_pos _
  have hb0 : 0 < b := sub_pos.mpr hexp_lt
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hb_val : chernoffPhi b = c + Real.exp (-(c + 1)) := by
    dsimp only [chernoffPhi, b]
    rw [show 1 - (1 - Real.exp (-(c + 1))) = Real.exp (-(c + 1)) by ring, Real.log_exp]
    ring
  have hcont : ContinuousOn chernoffPhi (Set.Icc 0 b) := fun x hx ↦
    ContinuousAt.continuousWithinAt <|
      (continuousAt_id.neg).sub
        ((continuousAt_const.sub continuousAt_id).log (show (1 - x : ℝ) ≠ 0 by
          linarith [hx.2, hb1]))
  have hiv := intermediate_value_Icc hb0.le hcont
  have hmem : c ∈ Set.Icc (chernoffPhi 0) (chernoffPhi b) := by
    rw [chernoffPhi_zero, hb_val]
    exact ⟨hc.le, by linarith⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := hiv hmem
  have hu0 : 0 < u := by
    rcases hu_mem.1.eq_or_lt with rfl | hlt
    · rw [chernoffPhi_zero] at hu_eq; linarith
    · exact hlt
  have hu1 : u < 1 := hu_mem.2.trans_lt hb1
  refine ⟨u, ⟨⟨hu0, hu1⟩, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_chernoffPhi ⟨hv.1.le, hv.2⟩ ⟨hu0.le, hu1⟩ hlt).ne
      (hv_eq.trans hu_eq.symm)
  · exact (strictMonoOn_chernoffPhi ⟨hu0.le, hu1⟩ ⟨hv.1.le, hv.2⟩ hgt).ne
      (hu_eq.trans hv_eq.symm)

private def chernoffDeltaRaw (c : ℝ) : ℝ :=
  if hc : 0 < c then Classical.choose (exists_chernoffDelta_eq hc).exists else 0

private lemma chernoffDeltaRaw_mem {c : ℝ} (hc : 0 < c) :
    chernoffDeltaRaw c ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [chernoffDeltaRaw]
  rw [dite_eq_left hc]
  exact (Classical.choose_spec (exists_chernoffDelta_eq hc).exists).1

private lemma chernoffPhi_chernoffDeltaRaw {c : ℝ} (hc : 0 < c) :
    chernoffPhi (chernoffDeltaRaw c) = c := by
  dsimp only [chernoffDeltaRaw]
  rw [dite_eq_left hc]
  exact (Classical.choose_spec (exists_chernoffDelta_eq hc).exists).2

private lemma chernoffDeltaRaw_mono : Monotone chernoffDeltaRaw := by
  intro c₁ c₂ hc₁₂
  by_cases hc₁ : 0 < c₁
  · have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
    have hm₁ := chernoffDeltaRaw_mem hc₁
    have hm₂ := chernoffDeltaRaw_mem hc₂
    by_contra hlt
    rw [not_le] at hlt
    have hphi := strictMonoOn_chernoffPhi ⟨hm₂.1.le, hm₂.2⟩ ⟨hm₁.1.le, hm₁.2⟩ hlt
    rw [chernoffPhi_chernoffDeltaRaw hc₂, chernoffPhi_chernoffDeltaRaw hc₁] at hphi
    linarith
  · rw [chernoffDeltaRaw, dite_eq_right hc₁]
    by_cases hc₂ : 0 < c₂
    · exact (chernoffDeltaRaw_mem hc₂).1.le
    · rw [chernoffDeltaRaw, dite_eq_right hc₂]

/-- Parameter `\Delta(\alpha, S) \in (0, 1]` solving `-\Delta - \log(1 - \Delta) = \log(1/\alpha)/S`
when `S > 0`, and equal to `1` when `S ≤ 0`. -/
@[no_expose] def chernoffDelta (α S : ℝ) : ℝ :=
  if 0 < S then chernoffDeltaRaw (Real.log (1 / α) / S) else 1

/-- For `S ≤ 0`, `chernoffDelta α S = 1`. -/
theorem chernoffDelta_of_nonpos (α : ℝ) {S : ℝ} (hS : S ≤ 0) :
    chernoffDelta α S = 1 := by
  dsimp only [chernoffDelta]
  rw [ite_eq_right (not_lt.mpr hS)]

theorem chernoffDelta_mem_Ioc {α S : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    chernoffDelta α S ∈ Set.Ioc (0 : ℝ) 1 := by
  dsimp only [chernoffDelta]
  split_ifs with hS
  · have hc : 0 < Real.log (1 / α) / S :=
      div_pos (Real.log_pos ((one_lt_div hα.1).mpr hα.2)) hS
    have hm := chernoffDeltaRaw_mem hc
    exact ⟨hm.1, hm.2.le⟩
  · exact ⟨zero_lt_one, le_rfl⟩

theorem chernoffDelta_eq_iff {α S u : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hS : 0 < S)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    chernoffDelta α S = u ↔ -u - Real.log (1 - u) = Real.log (1 / α) / S := by
  have hc : 0 < Real.log (1 / α) / S :=
    div_pos (Real.log_pos ((one_lt_div hα.1).mpr hα.2)) hS
  dsimp only [chernoffDelta]
  rw [ite_eq_left hS]
  constructor
  · rintro rfl
    exact chernoffPhi_chernoffDeltaRaw hc
  · intro heq
    have huniq := exists_chernoffDelta_eq hc
    have hex : chernoffDeltaRaw (Real.log (1 / α) / S) = u :=
      huniq.unique ⟨chernoffDeltaRaw_mem hc, chernoffPhi_chernoffDeltaRaw hc⟩ ⟨hu, heq⟩
    exact hex

theorem chernoffDelta_antitoneOn {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AntitoneOn (chernoffDelta α) (Set.Ici 0) := by
  intro S₁ hS₁ S₂ hS₂ h₁₂
  by_cases h1 : 0 < S₁
  · have h2 : 0 < S₂ := h1.trans_le h₁₂
    dsimp only [chernoffDelta]
    rw [ite_eq_left h1, ite_eq_left h2]
    exact chernoffDeltaRaw_mono (div_le_div_of_nonneg_left
      (Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le)) h1 h₁₂)
  · have hS1_0 : S₁ = 0 := le_antisymm (not_lt.mp h1) hS₁
    rw [chernoffDelta_of_nonpos α (le_of_eq hS1_0)]
    exact (chernoffDelta_mem_Ioc hα).2

theorem measurable_chernoffDelta (α : ℝ) : Measurable (chernoffDelta α) := by
  have h1 : Measurable chernoffDeltaRaw := chernoffDeltaRaw_mono.measurable
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact h1.comp (measurable_const.div measurable_id)

theorem chernoffDelta_mul_ge_sub_sqrt {α S : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hS : 0 ≤ S) :
    S - Real.sqrt (S * (2 * Real.log (1 / α))) ≤ (1 - chernoffDelta α S) * S := by
  rcases hS.eq_or_lt with rfl | hS_pos
  · simp
  · have hc : 0 < Real.log (1 / α) / S :=
      div_pos (Real.log_pos ((one_lt_div hα.1).mpr hα.2)) hS_pos
    have hm := chernoffDeltaRaw_mem hc
    have hphi := chernoffPhi_chernoffDeltaRaw hc
    have hsq := sq_div_two_le_chernoffPhi hm.1.le hm.2
    rw [hphi] at hsq
    have hsq_le : chernoffDeltaRaw (Real.log (1 / α) / S) ^ 2 ≤
        2 * Real.log (1 / α) / S := by
      have hsq2 : chernoffDeltaRaw (Real.log (1 / α) / S) ^ 2 ≤ Real.log (1 / α) / S * 2 :=
        (div_le_iff₀ (two_pos : (0 : ℝ) < 2)).mp hsq
      linarith [show Real.log (1 / α) / S * 2 = 2 * Real.log (1 / α) / S by ring]
    have hd_le : chernoffDeltaRaw (Real.log (1 / α) / S) ≤
        Real.sqrt (2 * Real.log (1 / α) / S) := by
      rw [← Real.sqrt_sq hm.1.le]
      exact Real.sqrt_le_sqrt hsq_le
    dsimp only [chernoffDelta]
    rw [ite_eq_left hS_pos]
    have hmul : chernoffDeltaRaw (Real.log (1 / α) / S) * S ≤
        Real.sqrt (S * (2 * Real.log (1 / α))) := by
      have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le)
      have hrad_nn : 0 ≤ 2 * Real.log (1 / α) / S :=
        div_nonneg (mul_nonneg zero_le_two hlog_nn) hS_pos.le
      calc
        chernoffDeltaRaw (Real.log (1 / α) / S) * S
            ≤ Real.sqrt (2 * Real.log (1 / α) / S) * S :=
              mul_le_mul_of_nonneg_right hd_le hS_pos.le
        _ = Real.sqrt (2 * Real.log (1 / α) / S) * Real.sqrt (S ^ 2) := by
              rw [Real.sqrt_sq hS_pos.le]
        _ = Real.sqrt (2 * Real.log (1 / α) / S * S ^ 2) :=
              (Real.sqrt_mul hrad_nn _).symm
        _ = Real.sqrt (S * (2 * Real.log (1 / α))) := by
              congr 1; field_simp [hS_pos.ne']
    linarith

private lemma exists_bennettRate_eq {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, bennettRate δ = c := by
  let b : ℝ := Real.exp (c + 1)
  have hb_pos : 0 < b := Real.exp_pos _
  have hlog : c + 1 ≤ Real.log (1 + b) := by
    rw [← Real.log_exp (c + 1)]
    exact Real.log_le_log hb_pos (by linarith)
  have hben_b : c < bennettRate b := by
    rw [bennettRate_def]
    nlinarith
  have hcont_aux : ContinuousOn (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x) (Set.Icc 0 b) :=
    fun x hx ↦ ContinuousAt.continuousWithinAt <|
      (((continuousAt_const.add continuousAt_id).mul
        ((continuousAt_const.add continuousAt_id).log (show (1 + x : ℝ) ≠ 0 by
          linarith [hx.1])))).sub continuousAt_id
  have hcont : ContinuousOn bennettRate (Set.Icc 0 b) :=
    hcont_aux.congr fun x _ ↦ bennettRate_def x
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc hb_pos.le hcont
    ⟨by rw [bennettRate_zero]; exact hc.le, hben_b.le⟩
  have hδ_pos : 0 < δ := by
    rcases hδ_mem.1.eq_or_lt with rfl | hlt
    · rw [bennettRate_zero] at hδ_eq; linarith
    · exact hlt
  exact ⟨δ, hδ_pos, hδ_eq⟩

/-- **Empirical multiplicative Chernoff bound**: for independent `[0, 1]`-valued random variables
`Z_1, ..., Z_n` with sum `S` and mean `μ = E[S]`, and `α ∈ (0, 1)`,
`\P((1 - \Delta(\alpha, S)) S \le \mu) \ge 1 - \alpha`. -/
theorem empirical_multiplicative_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (h01 : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | (1 - chernoffDelta α (∑ i, Z i ω)) * (∑ i, Z i ω) ≤
      ∑ i, ∫ ω', Z i ω' ∂P} := by
  let S : Ω → ℝ := fun ω ↦ ∑ i, Z i ω
  let μ : ℝ := ∑ i, ∫ ω', Z i ω' ∂P
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((h01 i).mono fun _ hω ↦ hω.1)
  have hS_ae_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := by
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦ h01 i] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ (hω i (Finset.mem_univ i)).1
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hZ_ae0 : ∀ i, ∀ᵐ ω ∂P, Z i ω = 0 := fun i ↦ by
      have hint : Integrable (Z i) P := Integrable.of_mem_Icc 0 1 (hmeas i) (h01 i)
      have hi_nn : 0 ≤ ∫ ω', Z i ω' ∂P := integral_nonneg_of_ae ((h01 i).mono fun _ hω ↦ hω.1)
      have hi_le : ∫ ω', Z i ω' ∂P ≤ μ :=
        Finset.single_le_sum (fun j _ ↦ integral_nonneg_of_ae ((h01 j).mono fun _ hω ↦ hω.1))
          (Finset.mem_univ i)
      have hi0 : ∫ ω', Z i ω' ∂P = 0 := le_antisymm (hi_le.trans_eq hμ0.symm) hi_nn
      exact (integral_eq_zero_iff_of_nonneg_ae ((h01 i).mono fun _ hω ↦ hω.1) hint).mp hi0
    have hS_ae0 : ∀ᵐ ω ∂P, S ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦ hZ_ae0 i] with ω hω
      exact Finset.sum_eq_zero fun i _ ↦ hω i (Finset.mem_univ i)
    have hfull : P {ω | (1 - chernoffDelta α (S ω)) * S ω ≤ μ} = 1 := by
      have hS_null : P {ω | S ω ≠ 0} = 0 := ae_iff.mp hS_ae0
      have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i
      have hset_meas : NullMeasurableSet {ω | (1 - chernoffDelta α (S ω)) * S ω ≤ μ} P := by
        have hLHS : AEMeasurable (fun ω ↦ (1 - chernoffDelta α (S ω)) * S ω) P :=
          (aemeasurable_const.sub ((measurable_chernoffDelta α).comp_aemeasurable hS_meas)).mul
            hS_meas
        exact measurableSet_Iic.preimage hLHS.nullMeasurable
      rw [← prob_compl_eq_zero_iff₀ hset_meas]
      refine measure_mono_null (fun ω hω ↦ ?_) hS_null
      intro hS0
      apply hω
      simp [hS0, hμ_nn]
    rw [measureReal_def, hfull, ENNReal.toReal_one]
    linarith [hα.1]
  · have hc_pos : 0 < Real.log (1 / α) / μ :=
      div_pos (Real.log_pos ((one_lt_div hα.1).mpr hα.2)) hμ_pos
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := exists_bennettRate_eq hc_pos
    have htail := hindep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate (s := Finset.univ)
      (fun i _ ↦ hmeas i) (fun i _ ↦ h01 i) hδ_pos.le
    have hexp_eq : Real.exp (-μ * bennettRate δ) = α := by
      rw [hδ_eq, show -μ * (Real.log (1 / α) / μ) = -Real.log (1 / α) by
        field_simp [hμ_pos.ne'], one_div, Real.log_inv, neg_neg, Real.exp_log hα.1]
    rw [show ∑ i : Fin n, ∫ ω', Z i ω' ∂P = μ from rfl] at htail ⊢
    rw [hexp_eq] at htail
    let Δ' : ℝ := δ / (1 + δ)
    have hΔ'_pos : 0 < Δ' := div_pos hδ_pos (by linarith)
    have hΔ'_lt : Δ' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1Δ' : 1 - Δ' = 1 / (1 + δ) := by
      dsimp only [Δ']; field_simp [show 1 + δ ≠ 0 by linarith]; ring
    have hphi_Δ' : -Δ' - Real.log (1 - Δ') = (1 - Δ') * (Real.log (1 / α) / μ) := by
      rw [← hδ_eq, bennettRate_def, h1Δ', one_div, Real.log_inv, sub_neg_eq_add]
      dsimp only [Δ']
      field_simp [show 1 + δ ≠ 0 by linarith]
      ring
    have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i
    have hgood_sub : {ω | S ω ≤ (1 + δ) * μ} ∩ {ω | 0 ≤ S ω} ⊆
        {ω | (1 - chernoffDelta α (S ω)) * S ω ≤ μ} := by
      intro ω ⟨hS_le, hS_nn⟩
      dsimp only [Set.mem_ofPred_eq] at hS_le hS_nn ⊢
      rcases hS_nn.eq_or_lt with hS0 | hS_pos
      · simp [← hS0, hμ_nn]
      · have h1Δ'_le : (1 - Δ') * S ω ≤ μ := by
          rw [h1Δ', one_div_mul_eq_div, div_le_iff₀ (by linarith)]
          linarith
        have hc_S : Real.log (1 / α) / S ω = (Real.log (1 / α) / μ) * (μ / S ω) := by
          field_simp [hμ_pos.ne', hS_pos.ne']
        have hphi_le : -Δ' - Real.log (1 - Δ') ≤ Real.log (1 / α) / S ω := by
          rw [hphi_Δ']
          calc
            (1 - Δ') * (Real.log (1 / α) / μ)
                ≤ (μ / S ω) * (Real.log (1 / α) / μ) := by
                  gcongr
                  exact (le_div_iff₀ hS_pos).mpr h1Δ'_le
            _ = Real.log (1 / α) / S ω := by field_simp [hμ_pos.ne', hS_pos.ne']
        have hΔ_le : Δ' ≤ chernoffDelta α (S ω) := by
          have hc_S_pos : 0 < Real.log (1 / α) / S ω :=
            div_pos (Real.log_pos ((one_lt_div hα.1).mpr hα.2)) hS_pos
          dsimp only [chernoffDelta]
          rw [ite_eq_left hS_pos]
          by_contra hlt
          rw [not_le] at hlt
          have hm := chernoffDeltaRaw_mem hc_S_pos
          have hst := strictMonoOn_chernoffPhi ⟨hm.1.le, hm.2⟩ ⟨hΔ'_pos.le, hΔ'_lt⟩ hlt
          rw [chernoffPhi_chernoffDeltaRaw hc_S_pos] at hst
          dsimp only [chernoffPhi] at hst
          linarith
        have hmul_le : (1 - chernoffDelta α (S ω)) * S ω ≤ (1 - Δ') * S ω :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left hΔ_le 1) hS_pos.le
        exact hmul_le.trans h1Δ'_le
    have hlt_sub : {ω | (1 + δ) * μ < S ω}ᶜ ∩ {ω | 0 ≤ S ω} ⊆
        {ω | (1 - chernoffDelta α (S ω)) * S ω ≤ μ} := by
      intro ω ⟨h1, h2⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at h1
      exact hgood_sub ⟨h1, h2⟩
    have hcompl_lt : {ω | (1 + δ) * μ < S ω} ⊆ {ω | (1 + δ) * μ ≤ S ω} := fun _ h ↦ by
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      exact h.le
    have hmeas_gt : NullMeasurableSet {ω | (1 + δ) * μ < S ω} P :=
      measurableSet_Ioi.preimage hS_meas.nullMeasurable
    have h1 : 1 - P.real {ω | (1 + δ) * μ < S ω} ≤
        P.real {ω | (1 - chernoffDelta α (S ω)) * S ω ≤ μ} := by
      have hcompl_eq : P.real {ω | (1 + δ) * μ < S ω}ᶜ = 1 - P.real {ω | (1 + δ) * μ < S ω} := by
        rw [measureReal_def, measure_compl₀ hmeas_gt (measure_ne_top _ _), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          ← measureReal_def]
      rw [← hcompl_eq, measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hS_ae_nn] with ω hω_nn hω_c
      exact hlt_sub ⟨hω_c, hω_nn⟩
    have hgt_le : P.real {ω | (1 + δ) * μ < S ω} ≤ α :=
      (measureReal_mono hcompl_lt).trans htail
    linarith

end ChernoffDelta

/-! ### 2. Tighter Truncated & Bounded ERM Lower Bounds
(`thm:low_complexity_trunc_loss`, `thm:low_complexity_bounded_loss`) -/

section TighterERM

variable {M Z : Type*} [MeasurableSpace Z]

/-- Truncated-loss ERM lower bound
`ENNReal.ofReal ((1 - chernoffDelta α (n * R / B)) * R)` where
`R = (truncEmpiricalClassRisk F loss D B).toReal`. -/
@[no_expose] def ermTruncLowerBound {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α B : ℝ)
    (D : Fin n → Z) : ℝ≥0∞ :=
  let R := truncEmpiricalClassRisk F loss D B
  ENNReal.ofReal ((1 - chernoffDelta α ((n : ℝ) * R.toReal / B)) * R.toReal)

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `ermTruncLowerBound`. -/
theorem ermTruncLowerBound_def {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α B : ℝ)
    (D : Fin n → Z) :
    ermTruncLowerBound F loss α B D =
      ENNReal.ofReal
        ((1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
          (truncEmpiricalClassRisk F loss D B).toReal) := by
  rw [ermTruncLowerBound]

omit [MeasurableSpace Z] in
theorem ermTruncLowerBound_le_truncEmpiricalClassRisk {n : ℕ} (F : Set M) (loss : M → Z → ℝ)
    {α B : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (D : Fin n → Z) :
    ermTruncLowerBound F loss α B D ≤ truncEmpiricalClassRisk F loss D B := by
  rw [ermTruncLowerBound_def]
  have hd := chernoffDelta_mem_Ioc
    (S := (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B) hα
  have hmul : (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
      (truncEmpiricalClassRisk F loss D B).toReal ≤ (truncEmpiricalClassRisk F loss D B).toReal :=
    mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith [hd.1])
  exact (ENNReal.ofReal_le_ofReal hmul).trans ENNReal.ofReal_toReal_le

omit [MeasurableSpace Z] in
/-- Quantitative square-root relaxation of `ermTruncLowerBound` in terms of
`truncEmpiricalClassRisk F loss D B`. -/
theorem ermTruncLowerBound_ge_sub_sqrt {n : ℕ} {F : Set M} (hn : 1 ≤ n)
    (loss : M → Z → ℝ) {α B : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) (D : Fin n → Z) :
    (truncEmpiricalClassRisk F loss D B).toReal -
        Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal * (2 * B * Real.log (1 / α) / n)) ≤
      (ermTruncLowerBound F loss α B D).toReal := by
  have hd := chernoffDelta_mem_Ioc
    (S := (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B) hα
  have hR_nn : 0 ≤ (truncEmpiricalClassRisk F loss D B).toReal := ENNReal.toReal_nonneg
  have hL_nn : 0 ≤ (1 - chernoffDelta α
      ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
      (truncEmpiricalClassRisk F loss D B).toReal := mul_nonneg (by linarith [hd.2]) hR_nn
  rw [ermTruncLowerBound_def, ENNReal.toReal_ofReal hL_nn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_nn : 0 ≤ (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B := by positivity
  have hbase := chernoffDelta_mul_ge_sub_sqrt hα hS_nn
  have hmul := mul_le_mul_of_nonneg_left hbase (div_nonneg hB.le hn_pos.le)
  have hlhs : B / (n : ℝ) * ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B -
      Real.sqrt ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
        (2 * Real.log (1 / α)))) =
      (truncEmpiricalClassRisk F loss D B).toReal -
        Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal *
          (2 * B * Real.log (1 / α) / n)) := by
    have hsqrt : B / (n : ℝ) *
        Real.sqrt ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
          (2 * Real.log (1 / α))) =
        Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal *
          (2 * B * Real.log (1 / α) / n)) := by
      have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le)
      have hrad_nn : 0 ≤ (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
          (2 * Real.log (1 / α)) :=
        mul_nonneg hS_nn (mul_nonneg zero_le_two hlog_nn)
      calc
        B / (n : ℝ) * Real.sqrt ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
            (2 * Real.log (1 / α)))
            = Real.sqrt ((B / (n : ℝ)) ^ 2) *
                Real.sqrt ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
                  (2 * Real.log (1 / α))) := by rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt ((B / (n : ℝ)) ^ 2 *
              ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B *
                (2 * Real.log (1 / α)))) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal *
              (2 * B * Real.log (1 / α) / n)) := by
            congr 1; field_simp [hn_pos.ne', hB.ne']
    rw [mul_sub, hsqrt]
    congr 1
    field_simp [hn_pos.ne', hB.ne']
  have hrhs : B / (n : ℝ) * ((1 - chernoffDelta α
      ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
      ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) =
      (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
        (truncEmpiricalClassRisk F loss D B).toReal := by
    field_simp [hn_pos.ne', hB.ne']
  linarith

omit [MeasurableSpace Z] in
theorem truncEmpiricalClassRisk_sub_sqrt_le_ermTruncLowerBound {n : ℕ} {F : Set M}
    (hF : F.Nonempty) (hn : 1 ≤ n) (loss : M → Z → ℝ) {α B : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) (D : Fin n → Z) :
    (truncEmpiricalClassRisk F loss D B).toReal -
        Real.sqrt (2 * B ^ 2 * Real.log (1 / α) / n) ≤
      (ermTruncLowerBound F loss α B D).toReal := by
  have hle_B : (truncEmpiricalClassRisk F loss D B).toReal ≤ B := by
    refine ENNReal.toReal_le_of_le_ofReal hB.le ?_
    exact truncEmpiricalClassRisk_le_of_nonneg hF hn loss D B
  have hsqrt_le : Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal *
      (2 * B * Real.log (1 / α) / n)) ≤
      Real.sqrt (2 * B ^ 2 * Real.log (1 / α) / n) := by
    refine Real.sqrt_le_sqrt ?_
    have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le)
    have hmul : (truncEmpiricalClassRisk F loss D B).toReal * (2 * B * Real.log (1 / α) / n) ≤
        B * (2 * B * Real.log (1 / α) / n) :=
      mul_le_mul_of_nonneg_right hle_B (by positivity)
    exact hmul.trans_eq (by ring)
  exact (by linarith : (truncEmpiricalClassRisk F loss D B).toReal -
      Real.sqrt (2 * B ^ 2 * Real.log (1 / α) / n) ≤
      (truncEmpiricalClassRisk F loss D B).toReal -
        Real.sqrt ((truncEmpiricalClassRisk F loss D B).toReal *
          (2 * B * Real.log (1 / α) / n))).trans
    (ermTruncLowerBound_ge_sub_sqrt hn loss hα hB D)

/-- **Truncated ERM distribution-free lower bound**: for `α ∈ (0, 1)`, `n ≥ 1`, `B > 0`, and
nonnegative measurable losses with measurable `truncEmpiricalClassRisk F loss · B`,
`ermTruncLowerBound F loss α B` is a valid distribution-free `1 - α` lower bound on
`modelClassRisk F P loss`. -/
theorem dfLowerBound_ermTruncLowerBound (F : Set M) (loss : M → Z → ℝ) {α B : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) {n : ℕ} (hn : 1 ≤ n)
    (hloss_nn : ∀ f ∈ F, ∀ z, 0 ≤ loss f z) (hloss_meas : ∀ f ∈ F, Measurable (loss f))
    (hmeas : Measurable (fun D : Fin n → Z ↦ truncEmpiricalClassRisk F loss D B)) :
    DFLowerBound F loss α n (ermTruncLowerBound F loss α B) := by
  have hL_meas : Measurable (ermTruncLowerBound (n := n) F loss α B) := by
    have htoReal : Measurable (fun D : Fin n → Z ↦ (truncEmpiricalClassRisk F loss D B).toReal) :=
      ENNReal.measurable_toReal.comp hmeas
    have hfn : ermTruncLowerBound (n := n) F loss α B = fun D ↦
        ENNReal.ofReal
          ((1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
            (truncEmpiricalClassRisk F loss D B).toReal) := by
      ext D; exact ermTruncLowerBound_def F loss α B D
    rw [hfn]
    refine Measurable.ennreal_ofReal ?_
    refine (Measurable.const_sub ?_ 1).mul htoReal
    exact (measurable_chernoffDelta α).comp ((htoReal.const_mul (n : ℝ)).div_const B)
  refine ⟨hL_meas, fun P ↦ ?_⟩
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  have hprob : IsProbabilityMeasure μ := inferInstance
  rcases eq_or_ne (modelClassRisk F P loss) ⊤ with htop | hne_top
  · have huniv : {D : Fin n → Z | ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss} =
        Set.univ := by ext D; simp [htop]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
  · have h_add : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (1 - α) ≤
          μ {D : Fin n → Z |
            ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss + ENNReal.ofReal ε} := by
      intro ε hε
      have hlt : modelClassRisk F P loss < modelClassRisk F P loss + ENNReal.ofReal ε :=
        ENNReal.lt_add_right hne_top (ENNReal.ofReal_pos.mpr hε).ne'
      rw [modelClassRisk_def, iInf_lt_iff] at hlt
      obtain ⟨f, hf⟩ := hlt
      rw [iInf_lt_iff] at hf
      obtain ⟨hfF, hf_lt⟩ := hf
      have hfin_f : modelRisk P loss f ≠ ⊤ := ne_top_of_lt hf_lt
      have hF : F.Nonempty := ⟨f, hfF⟩
      let Y : Fin n → (Fin n → Z) → ℝ := fun i D ↦ min (loss f (D i)) B / B
      have hindep : iIndepFun Y μ :=
        iIndepFun_pi fun _ ↦
          (((hloss_meas f hfF).min measurable_const).div_const B).aemeasurable
      have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦
        ((((hloss_meas f hfF).min measurable_const).div_const B).comp
          (measurable_pi_apply i)).aemeasurable
      have hY_01 : ∀ i, ∀ᵐ D ∂μ, Y i D ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        Filter.Eventually.of_forall fun D ↦ ⟨div_nonneg
          (le_min (hloss_nn f hfF (D i)) hB.le) hB.le,
          (div_le_one hB).mpr (min_le_right _ _)⟩
      have hchernoff := empirical_multiplicative_chernoff hindep hY_meas hY_01 hα
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum_eval : ∀ D : Fin n → Z,
          ∑ i : Fin n, Y i D = (n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B := by
        intro D
        rw [truncEmpiricalRisk_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
        have hterm : ∀ i : Fin n,
            (ENNReal.ofReal (min (loss f (D i)) B)).toReal = min (loss f (D i)) B := fun i ↦
          ENNReal.toReal_ofReal (le_min (hloss_nn f hfF (D i)) hB.le)
        simp_rw [hterm, Y, ← Finset.sum_div]
        field_simp [hn_pos.ne', hB.ne']
      have hmean_eval : (∑ i : Fin n, ∫ D, Y i D ∂μ) ≤
          (modelRisk P loss f).toReal * (n : ℝ) / B := by
        have hi_le : ∀ i : Fin n, ∫ D, Y i D ∂μ ≤ (modelRisk P loss f).toReal / B := by
          intro i
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure Z)) i
          have hmap : ∫ D, Y i D ∂μ = ∫ z, min (loss f z) B / B ∂(P : Measure Z) := by
            rw [← hmp.map_eq]
            exact (integral_map (μ := μ) (φ := fun D : Fin n → Z ↦ D i)
              (f := fun z : Z ↦ min (loss f z) B / B)
              (measurable_pi_apply i).aemeasurable
              (((hloss_meas f hfF).min measurable_const).div_const B).aestronglyMeasurable).symm
          rw [hmap, integral_div]
          have hle_loss : ∫ z, min (loss f z) B ∂(P : Measure Z) ≤
              (modelRisk P loss f).toReal := by
            have hfin_int : ∫⁻ z, ENNReal.ofReal (loss f z) ∂(P : Measure Z) ≠ ⊤ := hfin_f
            have hint_loss : Integrable (fun z ↦ loss f z) (P : Measure Z) := by
              refine ⟨(hloss_meas f hfF).aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_eNorm]
              simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hloss_nn f hfF _)]
              exact hfin_int.lt_top
            have hint_min : Integrable (fun z ↦ min (loss f z) B) (P : Measure Z) :=
              Integrable.of_mem_Icc 0 B ((hloss_meas f hfF).min measurable_const).aemeasurable
                (Filter.Eventually.of_forall fun z ↦
                  ⟨le_min (hloss_nn f hfF z) hB.le, min_le_right _ _⟩)
            have h1 := integral_mono hint_min hint_loss (fun z ↦ min_le_left _ _)
            have h2 : ENNReal.ofReal (∫ z, loss f z ∂(P : Measure Z)) =
                modelRisk P loss f := by
              rw [modelRisk_def, ofReal_integral_eq_lintegral_ofReal hint_loss
                (Filter.Eventually.of_forall fun z ↦ hloss_nn f hfF z)]
            have h3 : ∫ z, loss f z ∂(P : Measure Z) = (modelRisk P loss f).toReal := by
              rw [← h2, ENNReal.toReal_ofReal (integral_nonneg (hloss_nn f hfF))]
            exact h1.trans_eq h3
          exact div_le_div_of_nonneg_right hle_loss hB.le
        calc
          ∑ i : Fin n, ∫ D, Y i D ∂μ ≤ ∑ _i : Fin n, ((modelRisk P loss f).toReal / B) :=
              Finset.sum_le_sum fun i _ ↦ hi_le i
          _ = (modelRisk P loss f).toReal * (n : ℝ) / B := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsub_ev :
          {D : Fin n → Z |
            (1 - chernoffDelta α (∑ i : Fin n, Y i D)) * (∑ i : Fin n, Y i D) ≤
              ∑ i : Fin n, ∫ D', Y i D' ∂μ} ⊆
          {D : Fin n → Z |
            ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss + ENNReal.ofReal ε} := by
        intro D hD
        dsimp only [Set.mem_ofPred_eq] at hD ⊢
        rw [hsum_eval] at hD
        have hS_le : (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B ≤
            (n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B := by
          have hfin_trunc : truncEmpiricalRisk loss D B f ≠ ⊤ :=
            truncEmpiricalRisk_ne_top hn loss D B f
          have hle_risk : (truncEmpiricalClassRisk F loss D B).toReal ≤
              (truncEmpiricalRisk loss D B f).toReal :=
            ENNReal.toReal_mono hfin_trunc (truncEmpiricalClassRisk_le hfF)
          gcongr
        have hS_F_nn : 0 ≤ (n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hB.le
        have hS_f_nn : 0 ≤ (n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hB.le
        have hΔ_le := chernoffDelta_antitoneOn hα hS_F_nn hS_f_nn hS_le
        have h1Δ_le :
            1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B) ≤
              1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B) :=
          sub_le_sub_left hΔ_le 1
        have hd_mem := chernoffDelta_mem_Ioc
          (S := (n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B) hα
        have hR_le : (truncEmpiricalClassRisk F loss D B).toReal ≤
            (truncEmpiricalRisk loss D B f).toReal :=
          ENNReal.toReal_mono (truncEmpiricalRisk_ne_top hn loss D B f)
            (truncEmpiricalClassRisk_le hfF)
        have hmul_F_le :
            (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
                (truncEmpiricalClassRisk F loss D B).toReal ≤
              (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) *
                (truncEmpiricalRisk loss D B f).toReal :=
          mul_le_mul h1Δ_le hR_le ENNReal.toReal_nonneg (by linarith [hd_mem.2])
        have hleft_real :
            (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) *
                (truncEmpiricalRisk loss D B f).toReal ≤
              (modelRisk P loss f).toReal := by
          have h1 : (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) *
              ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B) ≤
              (modelRisk P loss f).toReal * (n : ℝ) / B := hD.trans hmean_eval
          have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hB.le hn_pos.le)
          have hl : B / (n : ℝ) * ((1 - chernoffDelta α
              ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) *
              ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) =
              (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalRisk loss D B f).toReal / B)) *
                (truncEmpiricalRisk loss D B f).toReal := by
            field_simp [hn_pos.ne', hB.ne']
          have hr : B / (n : ℝ) * ((modelRisk P loss f).toReal * (n : ℝ) / B) =
              (modelRisk P loss f).toReal := by
            field_simp [hn_pos.ne', hB.ne']
          linarith
        have hfinal_real :
            (1 - chernoffDelta α ((n : ℝ) * (truncEmpiricalClassRisk F loss D B).toReal / B)) *
                (truncEmpiricalClassRisk F loss D B).toReal ≤
              (modelRisk P loss f).toReal :=
          hmul_F_le.trans hleft_real
        rw [ermTruncLowerBound_def]
        refine (ENNReal.ofReal_le_ofReal hfinal_real).trans ?_
        exact ENNReal.ofReal_toReal_le.trans hf_lt.le
      have hreal_bound : 1 - α ≤
          μ.real {D : Fin n → Z |
            ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss + ENNReal.ofReal ε} :=
        hchernoff.trans (measureReal_mono hsub_ev)
      rw [measureReal_def] at hreal_bound
      have hle_enn : ENNReal.ofReal (1 - α) ≤
          ENNReal.ofReal (μ {D : Fin n → Z |
            ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss + ENNReal.ofReal ε}).toReal :=
        ENNReal.ofReal_le_ofReal hreal_bound
      exact hle_enn.trans ENNReal.ofReal_toReal_le
    let S : ℕ → Set (Fin n → Z) := fun k ↦
      {D : Fin n → Z |
        ermTruncLowerBound F loss α B D ≤
          modelClassRisk F P loss + ENNReal.ofReal (1 / (k + 1 : ℝ))}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ hL_meas measurableSet_Iic
    have hS_anti : Antitone S := by
      intro k₁ k₂ hk D hD
      dsimp only [S, Set.mem_ofPred_eq] at hD ⊢
      refine hD.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    have hS_inter : (⋂ k : ℕ, S k) =
        {D : Fin n → Z | ermTruncLowerBound F loss α B D ≤ modelClassRisk F P loss} := by
      ext D
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hall
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hδ : (0 : ℝ) < δ)
        refine (hall k).trans (add_le_add le_rfl ?_)
        simpa [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hk.le
      · intro hD k
        exact hD.trans le_self_add
    have htend := tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top μ (S 0)⟩
    rw [hS_inter] at htend
    exact ge_of_tendsto' htend fun k ↦
      h_add (1 / ((k : ℝ) + 1)) (div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos k))

/-- Bounded-loss ERM lower bound `ENNReal.ofReal ((1 - chernoffDelta α (n * R / B)) * R)` where
`R = (empiricalClassRisk F loss D).toReal`. -/
@[no_expose] def ermBoundedLowerBound {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α B : ℝ)
    (D : Fin n → Z) : ℝ≥0∞ :=
  let R := empiricalClassRisk F loss D
  ENNReal.ofReal ((1 - chernoffDelta α ((n : ℝ) * R.toReal / B)) * R.toReal)

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `ermBoundedLowerBound`. -/
theorem ermBoundedLowerBound_def {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (α B : ℝ)
    (D : Fin n → Z) :
    ermBoundedLowerBound F loss α B D =
      ENNReal.ofReal
        ((1 - chernoffDelta α ((n : ℝ) * (empiricalClassRisk F loss D).toReal / B)) *
          (empiricalClassRisk F loss D).toReal) := by
  rw [ermBoundedLowerBound]

omit [MeasurableSpace Z] in
theorem ermBoundedLowerBound_eq_ermTruncLowerBound {n : ℕ} {F : Set M} {loss : M → Z → ℝ}
    {α B : ℝ} (h_le : ∀ f ∈ F, ∀ z, loss f z ≤ B) (D : Fin n → Z) :
    ermBoundedLowerBound F loss α B D = ermTruncLowerBound F loss α B D := by
  rw [ermBoundedLowerBound_def, ermTruncLowerBound_def,
    truncEmpiricalClassRisk_eq_empiricalClassRisk_of_le h_le]

/-- **Bounded ERM distribution-free lower bound**: for `α ∈ (0, 1)`, `0 < B`, `1 ≤ n`, and
measurable losses valued in `[0, B]` with measurable `empiricalClassRisk F loss`,
`ermBoundedLowerBound F loss α B` is a valid distribution-free `1 - α` lower bound on
`modelClassRisk F P loss`. -/
theorem dfLowerBound_ermBoundedLowerBound (F : Set M) (loss : M → Z → ℝ) {α B : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B) {n : ℕ} (hn : 1 ≤ n)
    (hloss_0B : ∀ f ∈ F, ∀ z, loss f z ∈ Set.Icc (0 : ℝ) B)
    (hloss_meas : ∀ f ∈ F, Measurable (loss f))
    (hmeas : Measurable (empiricalClassRisk (n := n) F loss)) :
    DFLowerBound F loss α n (ermBoundedLowerBound F loss α B) := by
  have heq : ermBoundedLowerBound (n := n) F loss α B = ermTruncLowerBound F loss α B := by
    ext D
    exact ermBoundedLowerBound_eq_ermTruncLowerBound (fun f hf z ↦ (hloss_0B f hf z).2) D
  rw [heq]
  have hmeas_trunc : Measurable (fun D : Fin n → Z ↦ truncEmpiricalClassRisk F loss D B) := by
    simpa only [truncEmpiricalClassRisk_eq_empiricalClassRisk_of_le
      (fun f hf z ↦ (hloss_0B f hf z).2)] using hmeas
  exact dfLowerBound_ermTruncLowerBound F loss hα hB hn
    (fun f hf z ↦ (hloss_0B f hf z).1) hloss_meas hmeas_trunc

omit [MeasurableSpace Z] in
/-- Quantitative square-root relaxation of `ermBoundedLowerBound` when `loss f z ≤ B` for all
`f ∈ F` and `z`. -/
theorem ermBoundedLowerBound_ge_sub_sqrt {n : ℕ} {F : Set M} (hn : 1 ≤ n)
    {loss : M → Z → ℝ} {α B : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 < B)
    (h_le : ∀ f ∈ F, ∀ z, loss f z ≤ B) (D : Fin n → Z) :
    (empiricalClassRisk F loss D).toReal -
        Real.sqrt ((empiricalClassRisk F loss D).toReal * (2 * B * Real.log (1 / α) / n)) ≤
      (ermBoundedLowerBound F loss α B D).toReal := by
  rw [ermBoundedLowerBound_eq_ermTruncLowerBound h_le,
    ← truncEmpiricalClassRisk_eq_empiricalClassRisk_of_le h_le D]
  exact ermTruncLowerBound_ge_sub_sqrt hn loss hα hB D

end TighterERM

/-! ### 3. Holdout Upper Bound (`sec:discussion`) -/

section HoldoutUpperBound

variable {M Z : Type*} [MeasurableSpace Z]

/-- Holdout upper bound: given an estimator `fHat : (Fin ((n + 1) / 2) → Z) → M` trained on the
first `⌈n / 2⌉` observations and evaluated on the remaining `⌊n / 2⌋` holdout observations, returns
`empiricalRisk loss Dhold (fHat Dtrain) + ENNReal.ofReal (B * √(log(1 / α) / (2 * ⌊n / 2⌋)))`. -/
def holdoutUpperBound {n : ℕ} (fHat : (Fin ((n + 1) / 2) → Z) → M)
    (loss : M → Z → ℝ) (α B : ℝ) (D : Fin n → Z) : ℝ≥0∞ :=
  let m₁ := (n + 1) / 2
  let m₂ := n / 2
  let Dtrain : Fin m₁ → Z := fun i ↦ D ⟨i.1, by omega⟩
  let Dhold : Fin m₂ → Z := fun i ↦ D ⟨m₁ + i.1, by omega⟩
  empiricalRisk loss Dhold (fHat Dtrain) +
    ENNReal.ofReal (B * Real.sqrt (Real.log (1 / α) / (2 * (m₂ : ℝ))))

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `holdoutUpperBound`. -/
theorem holdoutUpperBound_def {n : ℕ} (fHat : (Fin ((n + 1) / 2) → Z) → M)
    (loss : M → Z → ℝ) (α B : ℝ) (D : Fin n → Z) :
    holdoutUpperBound fHat loss α B D =
      empiricalRisk loss (fun i : Fin (n / 2) ↦ D ⟨(n + 1) / 2 + i.1, by omega⟩)
          (fHat fun i : Fin ((n + 1) / 2) ↦ D ⟨i.1, by omega⟩) +
        ENNReal.ofReal (B * Real.sqrt (Real.log (1 / α) / (2 * ((n / 2 : ℕ) : ℝ)))) := rfl

private lemma measurePreserving_split_fin {n : ℕ} (P : ProbabilityMeasure Z) :
    MeasurePreserving
      (fun D : Fin n → Z ↦
        (fun i : Fin ((n + 1) / 2) ↦ D ⟨i.1, by omega⟩,
         fun i : Fin (n / 2) ↦ D ⟨(n + 1) / 2 + i.1, by omega⟩))
      (Measure.pi fun _ : Fin n ↦ (P : Measure Z))
      ((Measure.pi fun _ : Fin ((n + 1) / 2) ↦ (P : Measure Z)).prod
        (Measure.pi fun _ : Fin (n / 2) ↦ (P : Measure Z))) := by
  let m₁ := (n + 1) / 2
  let m₂ := n / 2
  let p : Fin n → Prop := fun j ↦ j.1 < m₁
  have hsplit := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n ↦ (P : Measure Z)) p
  let e₁ : Fin m₁ ≃ {j : Fin n // p j} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
  let e₂ : Fin m₂ ≃ {j : Fin n // ¬ p j} :=
    { toFun := fun i ↦ ⟨⟨m₁ + i.1, by omega⟩, by dsimp [p]; omega⟩
      invFun := fun j ↦ ⟨j.1.1 - m₁, by have := j.2; dsimp [p] at this; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (Fin.ext (by
        rcases j with ⟨⟨j, hjn⟩, hj⟩
        dsimp only [m₁, m₂, p] at hj ⊢
        omega)) }
  have h1 := (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {j : Fin n // p j} ↦ (P : Measure Z)) e₁).symm
  have h2 := (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {j : Fin n // ¬ p j} ↦ (P : Measure Z)) e₂).symm
  have hprod := (h1.prod h2).comp hsplit
  have hfun : (fun D : Fin n → Z ↦
      (fun i : Fin m₁ ↦ D ⟨i.1, by omega⟩,
       fun i : Fin m₂ ↦ D ⟨m₁ + i.1, by omega⟩)) =
      (fun q ↦ (⇑(MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // p j} ↦ Z) e₁).symm q.1,
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // ¬ p j} ↦ Z) e₂).symm q.2)) ∘
        ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Z) p) := by
    ext D i
    · change D ⟨i.1, by omega⟩ = (Equiv.piCongrLeft (fun _ : {j : Fin n // p j} ↦ Z) e₁).symm
        (fun x ↦ D x.1) i
      simp [Equiv.piCongrLeft_symm_apply, e₁]
    · change D ⟨m₁ + i.1, by omega⟩ =
        (Equiv.piCongrLeft (fun _ : {j : Fin n // ¬ p j} ↦ Z) e₂).symm (fun x ↦ D x.1) i
      simp [Equiv.piCongrLeft_symm_apply, e₂]
  rw [hfun]
  exact hprod

/-- **Holdout distribution-free upper bound**: for any measurable training rule `fHat` valued in
`F`, loss bounded in `[0, B]` (`0 ≤ B`), `α ∈ (0, 1)`, and sample size `n ≥ 2`,
`holdoutUpperBound fHat loss α B` is a valid distribution-free `1 - α` upper bound on
`modelClassRisk F P loss`. -/
theorem dfUpperBound_holdoutUpperBound (F : Set M) (loss : M → Z → ℝ) {α B : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n)
    {fHat : (Fin ((n + 1) / 2) → Z) → M} (hfHat_mem : ∀ D₁, fHat D₁ ∈ F)
    (hloss_0B : ∀ f ∈ F, ∀ z, loss f z ∈ Set.Icc (0 : ℝ) B)
    (hloss_meas : ∀ f ∈ F, Measurable (loss f))
    (hjoint_meas : Measurable (fun p : (Fin ((n + 1) / 2) → Z) × Z ↦ loss (fHat p.1) p.2)) :
    DFUpperBound F loss α n (holdoutUpperBound fHat loss α B) := by
  let m₁ := (n + 1) / 2
  let m₂ := n / 2
  have hm2_pos : 0 < m₂ := by omega
  have hU_meas : Measurable (holdoutUpperBound (n := n) fHat loss α B) := by
    have hterm : ∀ i : Fin m₂, Measurable fun D : Fin n → Z ↦
        ENNReal.ofReal
          (loss (fHat fun j : Fin m₁ ↦ D ⟨j.1, by omega⟩) (D ⟨m₁ + i.1, by omega⟩)) := by
      intro i
      have harg : Measurable (fun D : Fin n → Z ↦
          ((fun j : Fin m₁ ↦ D ⟨j.1, by omega⟩), D ⟨m₁ + i.1, by omega⟩)) :=
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact (hjoint_meas.comp harg).ennreal_ofReal
    have hrhs : Measurable (fun D : Fin n → Z ↦
        (m₂ : ℝ≥0∞)⁻¹ * ∑ i : Fin m₂,
          ENNReal.ofReal
            (loss (fHat fun j : Fin m₁ ↦ D ⟨j.1, by omega⟩) (D ⟨m₁ + i.1, by omega⟩))) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hterm i).const_mul _
    have hfun : holdoutUpperBound (n := n) fHat loss α B = fun D : Fin n → Z ↦
        (m₂ : ℝ≥0∞)⁻¹ * ∑ i : Fin m₂,
          ENNReal.ofReal
            (loss (fHat fun j : Fin m₁ ↦ D ⟨j.1, by omega⟩) (D ⟨m₁ + i.1, by omega⟩)) +
          ENNReal.ofReal (B * Real.sqrt (Real.log (1 / α) / (2 * ((n / 2 : ℕ) : ℝ)))) := by
      ext D
      rw [holdoutUpperBound_def, empiricalRisk_def]
    rw [hfun]
    exact hrhs.add measurable_const
  refine ⟨hU_meas, fun P ↦ ?_⟩
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  let μ₁ : Measure (Fin m₁ → Z) := Measure.pi fun _ : Fin m₁ ↦ (P : Measure Z)
  let μ₂ : Measure (Fin m₂ → Z) := Measure.pi fun _ : Fin m₂ ↦ (P : Measure Z)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hprob₁ : IsProbabilityMeasure μ₁ := inferInstance
  have hprob₂ : IsProbabilityMeasure μ₂ := inferInstance
  have hmp := measurePreserving_split_fin (n := n) P
  let t : ℝ := B * Real.sqrt (Real.log (1 / α) / (2 * (m₂ : ℝ)))
  have ht_nn : 0 ≤ t := mul_nonneg hB (Real.sqrt_nonneg _)
  let E : Set ((Fin m₁ → Z) × (Fin m₂ → Z)) :=
    {p | modelClassRisk F P loss ≤ empiricalRisk loss p.2 (fHat p.1) + ENNReal.ofReal t}
  have hE_meas : MeasurableSet E := by
    have hterm : ∀ i : Fin m₂, Measurable fun p : (Fin m₁ → Z) × (Fin m₂ → Z) ↦
        ENNReal.ofReal (loss (fHat p.1) (p.2 i)) := fun i ↦
      (hjoint_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal
    have hrhs : Measurable fun p : (Fin m₁ → Z) × (Fin m₂ → Z) ↦
        empiricalRisk loss p.2 (fHat p.1) + ENNReal.ofReal t :=
      ((Finset.measurable_sum Finset.univ fun i _ ↦ hterm i).const_mul _).add measurable_const
    exact measurableSet_le measurable_const hrhs
  have hpre_eq : {D : Fin n → Z | modelClassRisk F P loss ≤ holdoutUpperBound fHat loss α B D} =
      (fun D : Fin n → Z ↦
        (fun i : Fin m₁ ↦ D ⟨i.1, by omega⟩, fun i : Fin m₂ ↦ D ⟨m₁ + i.1, by omega⟩)) ⁻¹' E := by
    ext D
    rfl
  rw [hpre_eq, hmp.measure_preimage hE_meas.nullMeasurableSet, Measure.prod_apply hE_meas]
  have hslice_ge : ∀ D₁ : Fin m₁ → Z, ENNReal.ofReal (1 - α) ≤ μ₂ {D₂ | (D₁, D₂) ∈ E} := by
    intro D₁
    let f : M := fHat D₁
    have hfF : f ∈ F := hfHat_mem D₁
    let X : Fin m₂ → (Fin m₂ → Z) → ℝ := fun i D₂ ↦ (modelRisk P loss f).toReal - loss f (D₂ i)
    have hint_loss : Integrable (loss f) (P : Measure Z) :=
      Integrable.of_mem_Icc 0 B (hloss_meas f hfF).aemeasurable
        (Filter.Eventually.of_forall fun z ↦ hloss_0B f hfF z)
    have hR_eq : (modelRisk P loss f).toReal = ∫ z, loss f z ∂(P : Measure Z) := by
      have h1 : ENNReal.ofReal (∫ z, loss f z ∂(P : Measure Z)) = modelRisk P loss f :=
        (ofReal_integral_eq_lintegral_ofReal hint_loss
          (Filter.Eventually.of_forall fun z ↦ (hloss_0B f hfF z).1)).symm ▸ rfl
      rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ (hloss_0B f hfF z).1)]
    have hsubG : ∀ i : Fin m₂, HasSubgaussianMGF (X i) ((‖B‖₊ / 2) ^ 2) μ₂ := by
      intro i
      have hi_meas : Measurable (fun D₂ : Fin m₂ → Z ↦ -loss f (D₂ i)) :=
        ((hloss_meas f hfF).comp (measurable_pi_apply i)).neg
      have hmp_i := measurePreserving_eval (fun _ : Fin m₂ ↦ (P : Measure Z)) i
      have hi_int : ∫ D₂, (-loss f (D₂ i)) ∂μ₂ = -((modelRisk P loss f).toReal) := by
        rw [integral_neg, hR_eq]
        congr 1
        rw [← hmp_i.map_eq]
        exact (integral_map (μ := μ₂) (φ := fun D₂ : Fin m₂ → Z ↦ D₂ i)
          (f := fun z : Z ↦ loss f z) (measurable_pi_apply i).aemeasurable
          (hloss_meas f hfF).aestronglyMeasurable).symm
      have hi_01 : ∀ᵐ D₂ ∂μ₂, (-loss f (D₂ i)) ∈ Set.Icc (-B) 0 :=
        Filter.Eventually.of_forall fun D₂ ↦ by
          have h := hloss_0B f hfF (D₂ i)
          exact ⟨neg_le_neg h.2, neg_nonpos.mpr h.1⟩
      have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ₂) hi_meas.aemeasurable hi_01
      have hX_eq : (fun ω ↦ (-loss f (ω i)) - ∫ D₂', (-loss f (D₂' i)) ∂μ₂) = X i := by
        ext D₂
        simp only [X, hi_int, sub_neg_eq_add]
        ring
      rw [hX_eq, show (0 : ℝ) - (-B) = B by ring] at hsg
      exact hsg
    have hindep : iIndepFun X μ₂ :=
      iIndepFun_pi fun i ↦ (measurable_const.sub (hloss_meas f hfF)).aemeasurable
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (s := Finset.univ) (fun i _ ↦ hsubG i) (ε := (m₂ : ℝ) * t)
      (mul_nonneg (Nat.cast_nonneg _) ht_nn)
    have hsum_c : ∑ _i ∈ (Finset.univ : Finset (Fin m₂)), ((‖B‖₊ / 2) ^ 2 : ℝ≥0) =
        (m₂ : ℝ≥0) * (‖B‖₊ / 2) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hB0 : B = 0
    · have hloss0 : ∀ z, loss f z = 0 := fun z ↦
        le_antisymm ((hloss_0B f hfF z).2.trans_eq hB0) (hloss_0B f hfF z).1
      have hR0 : modelRisk P loss f = 0 := by
        rw [modelRisk_def]
        simp [hloss0]
      have hCR0 : modelClassRisk F P loss = 0 :=
        le_antisymm ((modelClassRisk_le hfF).trans_eq hR0) bot_le
      have huniv : {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E} = Set.univ := by
        ext D₂
        simp [E, hCR0]
      rw [huniv, measure_univ]
      exact ENNReal.ofReal_le_one.mpr (by linarith [hα.1])
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hnormB : (‖B‖₊ : ℝ) = B := by simp [abs_of_nonneg hB]
      have hexp_val : Real.exp (-((m₂ : ℝ) * t) ^ 2 /
          (2 * ↑(∑ i ∈ (Finset.univ : Finset (Fin m₂)), ((‖B‖₊ / 2) ^ 2 : ℝ≥0)))) = α := by
        have hsum_coe : (↑(∑ _i ∈ (Finset.univ : Finset (Fin m₂)),
            ((‖B‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = (m₂ : ℝ) * (B / 2) ^ 2 := by
          rw [hsum_c]
          simp [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, hnormB]
        rw [hsum_coe]
        have hm2_r : (0 : ℝ) < m₂ := by exact_mod_cast hm2_pos
        have hlog_nn : 0 ≤ Real.log (1 / α) / (2 * (m₂ : ℝ)) := by
          have := Real.log_nonneg ((one_le_div hα.1).mpr hα.2.le)
          positivity
        have halg : -((m₂ : ℝ) * (B * Real.sqrt (Real.log (1 / α) / (2 * (m₂ : ℝ))))) ^ 2 /
            (2 * ((m₂ : ℝ) * (B / 2) ^ 2)) = -Real.log (1 / α) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
          field_simp [hm2_r.ne', hB_pos.ne']
        dsimp only [t]
        rw [halg, one_div, Real.log_inv, neg_neg, Real.exp_log hα.1]
      have htail_le : μ₂.real {D₂ | (m₂ : ℝ) * t ≤ ∑ i : Fin m₂, X i D₂} ≤ α :=
        hhoeff.trans_eq hexp_val
      have hbad_sub : {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E}ᶜ ⊆
          {D₂ : Fin m₂ → Z | (m₂ : ℝ) * t ≤ ∑ i : Fin m₂, X i D₂} := by
        intro D₂ hD₂
        simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_le] at hD₂
        dsimp only [Set.mem_ofPred_eq]
        have hlt_f : empiricalRisk loss D₂ f + ENNReal.ofReal t < modelClassRisk F P loss := hD₂
        have hlt_real : (empiricalRisk loss D₂ f).toReal + t < (modelRisk P loss f).toReal := by
          have hmf : empiricalRisk loss D₂ f + ENNReal.ofReal t < modelRisk P loss f :=
            hlt_f.trans_le (modelClassRisk_le hfF)
          have hfin_emp : empiricalRisk loss D₂ f ≠ ⊤ :=
            empiricalRisk_ne_top hm2_pos loss D₂ f
          have hfin_mr : modelRisk P loss f ≠ ⊤ := by
            have h1 : ENNReal.ofReal (∫ z, loss f z ∂(P : Measure Z)) = modelRisk P loss f :=
              (ofReal_integral_eq_lintegral_ofReal hint_loss
                (Filter.Eventually.of_forall fun z ↦ (hloss_0B f hfF z).1)).symm ▸ rfl
            rw [← h1]
            exact ENNReal.ofReal_ne_top
          have hlt_toReal := ENNReal.toReal_strict_mono hfin_mr hmf
          rwa [ENNReal.toReal_add hfin_emp ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal ht_nn] at hlt_toReal
        have hemp_eval : (empiricalRisk loss D₂ f).toReal =
            ((m₂ : ℝ))⁻¹ * ∑ i : Fin m₂, loss f (D₂ i) := by
          rw [empiricalRisk_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact ENNReal.toReal_ofReal (hloss_0B f hfF (D₂ i)).1
        have hm2_r : (0 : ℝ) < m₂ := by exact_mod_cast hm2_pos
        rw [hemp_eval] at hlt_real
        have hsum_X : ∑ i : Fin m₂, X i D₂ =
            (m₂ : ℝ) * (modelRisk P loss f).toReal - ∑ i : Fin m₂, loss f (D₂ i) := by
          simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_X]
        have hmul_lt := mul_lt_mul_of_pos_left hlt_real hm2_r
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm2_r.ne', one_mul] at hmul_lt
        linarith
      have hc_le : μ₂ {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E}ᶜ ≤ ENNReal.ofReal α := by
        have hreal_c : μ₂.real {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E}ᶜ ≤ α :=
          (measureReal_mono hbad_sub).trans htail_le
        rw [measureReal_def] at hreal_c
        exact ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hα.1.le) |>.mpr hreal_c
      have hslice_meas : MeasurableSet {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E} :=
        measurable_prodMk_left hE_meas
      rw [← compl_compl {D₂ : Fin m₂ → Z | (D₁, D₂) ∈ E},
        prob_compl_eq_one_sub hslice_meas.compl]
      have h1α : ENNReal.ofReal (1 - α) = 1 - ENNReal.ofReal α := by
        rw [ENNReal.ofReal_sub 1 hα.1.le, ENNReal.ofReal_one]
      exact h1α ▸ tsub_le_tsub_left hc_le 1
  calc
    ENNReal.ofReal (1 - α) = ∫⁻ _D₁ : Fin m₁ → Z, ENNReal.ofReal (1 - α) ∂μ₁ := by simp
    _ ≤ ∫⁻ D₁ : Fin m₁ → Z, μ₂ (Prod.mk D₁ ⁻¹' E) ∂μ₁ := lintegral_mono hslice_ge

end HoldoutUpperBound

end Papers.arxiv_2502_06765
