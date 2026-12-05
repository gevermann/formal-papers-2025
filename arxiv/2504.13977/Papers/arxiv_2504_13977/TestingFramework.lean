module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Papers.arxiv_2504_13977.Model
public import TauCeti.Probability.Quantile

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Hypothesis Testing Framework and General Minimax Inequalities

Hypothesis testing formalism, quantile bounds, minimax risks, critical separations, and general
upper/lower minimax tools for Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan, *Testing
Random Effects for Binomial Data* (`arXiv:2504.13977`, Section 2, Section 5, Appendices C and D).

## Main declarations

* Quantile threshold and Chebyshev bound: `quantile`, `quantile_eq_measure_quantile`,
  `quantile_set_nonempty_bddBelow`, `prob_gt_quantile_le`, `quantile_le_expectation_add`.
* Tests, minimax risks, and critical separations: `ValidTest`, `testRisk`, `compositeRisk`,
  `localMinimaxRisk`, `globalMinimaxRisk`, `minimaxRisk`, `localCriticalSeparation`,
  `globalCriticalSeparation`, `compositeCriticalSeparation`.
* General minimax upper bound (Appendix C, `\label{mean_difference_dominates_std}`):
  `quantile_test_typeI`, `quantile_test_valid`, `prob_not_gt_le_of_lt_expectation_sub`,
  `mean_difference_dominates_std_of_threshold`, `mean_difference_dominates_std`.
* Total variation and $\chi^2$ product tools: `probTvDist_le_half_sqrt_chiSqDiv`,
  `probTvDist_iidMarginalMeasure_le`, `chiSqDiv_eq_ofReal_sum_of_support`,
  `chiSqDiv_toReal_add_one_eq_sum_of_support`, `chiSqDiv_iidMarginalMeasure_add_one`.
* General minimax lower bounds (Appendix D, `\label{lemma:general_lb}`, `\label{lemma:lecam_lb}`):
  `mixMarginalMeasure`, `general_lb_of_probTvDist`, `general_lb`, `lecam_lb_prod`, `lecam_lb`.

## Source correspondence

* Section 2 (`\label{sec:problem}`): Equations `(7)`–`(11)`.
* Section 5 (`\label{sec:homogeneity_testing_unkown}`): composite null tests, risk, and
  separation.
* Appendix C (`\label{mean_difference_dominates_std}`): `mean_difference_dominates_std`.
* Appendix D (`\label{lemma:general_lb}`, `\label{lemma:lecam_lb}`): `general_lb`, `lecam_lb`.

## Formalization notes

* `quantile` uses strict exceedance `T x > q_α(P, T)` (disclosed erratum for lines 295, 1016)
  and `mean_difference_dominates_std` uses strict `<` to cover zero-variance discrete laws.
* `general_lb` explicitly includes `α + β < 1` (stated in Section 2 line 278 as
  `β ∈ (0, 1 - α)`).
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Quantiles and Chebyshev Tail Control -/

section Quantiles

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper `1 - α` quantile `q_α(P, T) = inf {u : P(T > u) ≤ α}` (eq. 1014). -/
def quantile (P : Measure Ω) (T : Ω → ℝ) (α : ℝ) : ℝ :=
  sInf {u : ℝ | P.real {x | T x > u} ≤ α}

/-- Unfolding lemma for `quantile`. -/
theorem quantile_def (P : Measure Ω) (T : Ω → ℝ) (α : ℝ) :
    quantile P T α = sInf {u : ℝ | P.real {x | T x > u} ≤ α} := rfl

/-- Connection to `TauCeti`'s canonical quantile `MeasureTheory.Measure.quantile`: for a
measurable statistic `T` under a probability measure `P`, `quantile P T α = (P.map T).quantile
(1 - α)`. -/
theorem quantile_eq_measure_quantile {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : Measurable T) (α : ℝ) :
    quantile P T α = (P.map T).quantile (1 - α) := by
  rw [quantile_def, Measure.quantile_def]
  congr 1
  ext u
  dsimp only [Set.mem_ofPred_eq]
  have hprob : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hcompl : P.real {x | T x > u} = 1 - cdf (P.map T) u := by
    have heq : ({x | T x > u} : Set Ω) = {x | T x ≤ u}ᶜ := by ext x; simp
    have hm : MeasurableSet {x : Ω | T x ≤ u} := hT measurableSet_Iic
    rw [heq, probReal_compl_eq_one_sub hm, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply hT measurableSet_Iic]
    rfl
  rw [hcompl]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `0 < α < 1`, a probability measure `P`, and a measurable statistic `T`, the upper quantile
set `{u | P.real {x | T x > u} ≤ α}` is nonempty and bounded below. -/
theorem quantile_set_nonempty_bddBelow {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : Measurable T) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    {u : ℝ | P.real {x | T x > u} ≤ α}.Nonempty ∧
      BddBelow {u : ℝ | P.real {x | T x > u} ≤ α} := by
  have hzero : Tendsto (fun k : ℕ ↦ P {x | (k : ℝ) < T x}) atTop (𝓝 0) := by
    have heq : (⋂ k : ℕ, {x : Ω | (k : ℝ) < T x}) = ∅ := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge (T x)
    rw [← measure_empty (μ := P), ← heq]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (show MeasurableSet {x : Ω | (k : ℝ) < T x} from
        hT measurableSet_Ioi).nullMeasurableSet)
      (fun k l hkl x (hx : (l : ℝ) < T x) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hkl) hx)
      ⟨0, measure_ne_top P _⟩
  have hreal0 : Tendsto (fun k : ℕ ↦ P.real {x | (k : ℝ) < T x}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  obtain ⟨N, hN⟩ := (hreal0.eventually (eventually_lt_nhds hα₀)).exists
  have hnonempty : {u : ℝ | P.real {x | T x > u} ≤ α}.Nonempty :=
    ⟨(N : ℝ), hN.le⟩
  have hdec : Tendsto (fun k : ℕ ↦ P {x | T x ≤ -(k : ℝ)}) atTop (𝓝 0) := by
    have heq : (⋂ k : ℕ, {x : Ω | T x ≤ -(k : ℝ)}) = ∅ := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt (-T x)
      exact ⟨k, by linarith⟩
    rw [← measure_empty (μ := P), ← heq]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (show MeasurableSet {x : Ω | T x ≤ -(k : ℝ)} from
        hT measurableSet_Iic).nullMeasurableSet)
      (fun k l hkl x (hx : T x ≤ -(l : ℝ)) ↦ le_trans hx (neg_le_neg (Nat.cast_le.mpr hkl)))
      ⟨0, measure_ne_top P _⟩
  have hreal_dec : Tendsto (fun k : ℕ ↦ P.real {x | T x ≤ -(k : ℝ)}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdec
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  obtain ⟨M, hM⟩ := (hreal_dec.eventually (eventually_lt_nhds h1α)).exists
  have hbdd : BddBelow {u : ℝ | P.real {x | T x > u} ≤ α} := by
    refine ⟨-(M : ℝ), fun u hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {x : Ω | -(M : ℝ) < T x} ⊆ {x : Ω | u < T x} := fun x hx ↦ hlt.trans hx
    have hcomp : ({x : Ω | -(M : ℝ) < T x} : Set Ω) = {x : Ω | T x ≤ -(M : ℝ)}ᶜ := by
      ext x; simp
    have hm : MeasurableSet {x : Ω | T x ≤ -(M : ℝ)} := hT measurableSet_Iic
    have hPgt : P.real {x | -(M : ℝ) < T x} > α := by
      rw [hcomp, probReal_compl_eq_one_sub hm]
      linarith
    exact absurd ((measureReal_mono hsub).trans hu) (not_le.mpr hPgt)
  exact ⟨hnonempty, hbdd⟩

/-- Strict exceedance Type I property of the quantile: `P.real {x | T x > quantile P T α} ≤ α`
for any `0 < α` and measurable `T`. -/
theorem prob_gt_quantile_le {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : Measurable T) {α : ℝ} (hα₀ : 0 < α) :
    P.real {x | T x > quantile P T α} ≤ α := by
  by_cases hα₁ : 1 ≤ α
  · exact measureReal_le_one.trans hα₁
  · push Not at hα₁
    obtain ⟨hne, hbdd⟩ := quantile_set_nonempty_bddBelow (P := P) hT hα₀ hα₁
    set q := quantile P T α
    have hseq : ∀ k : ℕ, ∃ u ∈ {u : ℝ | P.real {x | T x > u} ≤ α},
        u < q + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact exists_lt_of_csInf_lt hne (by change quantile P T α < quantile P T α + _; linarith)
    choose u hu_mem hu_lt using hseq
    have hmono : ∀ k : ℕ, {x : Ω | T x > q + ((k : ℝ) + 1)⁻¹} ⊆ {x : Ω | T x > u k} :=
      fun k x hx ↦ lt_trans (hu_lt k) hx
    have hbound : ∀ k : ℕ, P.real {x | T x > q + ((k : ℝ) + 1)⁻¹} ≤ α :=
      fun k ↦ (measureReal_mono (hmono k)).trans (hu_mem k)
    have hunion : (⋃ k : ℕ, {x : Ω | q + ((k : ℝ) + 1)⁻¹ < T x}) = {x : Ω | q < T x} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        refine ⟨k, ?_⟩
        rw [one_div] at hk
        linarith
    have hlim : Tendsto (fun k : ℕ ↦ P {x | q + ((k : ℝ) + 1)⁻¹ < T x})
        atTop (𝓝 (P {x | q < T x})) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun k l hkl x (hx : q + ((k : ℝ) + 1)⁻¹ < T x) ↦ by
        have hinv : ((l : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by gcongr)
        exact lt_of_le_of_lt (add_le_add_right hinv q) hx
    have hlim_real : Tendsto (fun k : ℕ ↦ P.real {x | q + ((k : ℝ) + 1)⁻¹ < T x})
        atTop (𝓝 (P.real {x | q < T x})) :=
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
    exact le_of_tendsto hlim_real (Eventually.of_forall hbound)

/-- Upper bound `quantile P T α ≤ E_P[T] + √(Var_P[T] / α)` (line 1023) via Chebyshev's
inequality. -/
theorem quantile_le_expectation_add {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : Measurable T) (hL2 : MemLp T 2 P) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    quantile P T α ≤ ∫ x, T x ∂P + Real.sqrt (variance T P / α) := by
  obtain ⟨_, hbdd⟩ := quantile_set_nonempty_bddBelow (P := P) hT hα₀ hα₁
  set m := ∫ x, T x ∂P
  set R := Real.sqrt (variance T P / α)
  have hle_of_gt : ∀ ε > 0, quantile P T α ≤ m + R + ε := fun ε hε ↦ by
    refine csInf_le hbdd ?_
    change P.real {x | T x > m + R + ε} ≤ α
    rcases (variance_nonneg T P).eq_or_lt with hv0 | hvpos
    · have hae : T =ᵐ[P] fun _ ↦ m := ae_eq_integral_of_variance_eq_zero hL2 hv0.symm
      have hR0 : R = 0 := by simp [R, ← hv0]
      have hsub : {x : Ω | T x > m + R + ε} ⊆ {x : Ω | T x ≠ m} := fun x hx hxm ↦ by
        change m + R + ε < T x at hx
        rw [hxm, hR0, add_zero] at hx
        linarith
      have hnull : P {x | T x > m + R + ε} = 0 := measure_mono_null hsub (ae_iff.mp hae)
      simp [Measure.real, hnull, hα₀.le]
    · have hRnn : 0 ≤ R := Real.sqrt_nonneg _
      have hcpos : 0 < R + ε := add_pos_of_nonneg_of_pos hRnn hε
      have hsub : {x : Ω | m + R + ε < T x} ⊆ {x : Ω | R + ε ≤ |T x - m|} :=
        fun x (hx : m + R + ε < T x) ↦ (le_abs_self (T x - m)).trans' (by linarith)
      have hcheb : P.real {x | R + ε ≤ |T x - m|} ≤ variance T P / (R + ε) ^ 2 := by
        have hmeas := meas_ge_le_variance_div_sq hL2 hcpos
        exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hvpos.le (sq_nonneg _)) hmeas
      have hRsq : R ^ 2 = variance T P / α :=
        Real.sq_sqrt (div_nonneg hvpos.le hα₀.le)
      have hlt_sq : variance T P / α < (R + ε) ^ 2 := by
        rw [← hRsq]
        have hlt : R < R + ε := by linarith
        nlinarith [sq_nonneg ε]
      have hdiv : variance T P / (R + ε) ^ 2 ≤ α := by
        rw [div_le_iff₀ (sq_pos_of_pos hcpos)]
        have h1 : variance T P < (R + ε) ^ 2 * α := (div_lt_iff₀ hα₀).mp hlt_sq
        linarith
      exact (measureReal_mono hsub).trans (hcheb.trans hdiv)
  by_contra hlt
  push Not at hlt
  have hδ : 0 < (quantile P T α - (m + R)) / 2 := by linarith
  have hq := hle_of_gt ((quantile P T α - (m + R)) / 2) hδ
  linarith

end Quantiles

/-! ### Tests, Risks, and Critical Separations -/

section RiskAndSeparation

/-- A binary test `ψ : (Fin n → ℕ) → Bool` (`true` rejects, `false` accepts) has Type I error
at most `α` over a null class `D₀` (eq. 275 / eq. 529). -/
def ValidTest (n t : ℕ) (D₀ : Set MixingDist) (α : ℝ)
    (ψ : (Fin n → ℕ) → Bool) : Prop :=
  ∀ π₀ ∈ D₀, (iidMarginalMeasure n t π₀).real {x | ψ x = true} ≤ α

/-- Unfolding lemma for `ValidTest`. -/
theorem validTest_def (n t : ℕ) (D₀ : Set MixingDist) (α : ℝ)
    (ψ : (Fin n → ℕ) → Bool) :
    ValidTest n t D₀ α ψ ↔
      ∀ π₀ ∈ D₀, (iidMarginalMeasure n t π₀).real {x | ψ x = true} ≤ α := Iff.rfl

/-- Trivial always-accept test `fun _ ↦ false` is valid whenever `0 ≤ α`. -/
theorem validTest_false {n t : ℕ} (D₀ : Set MixingDist) {α : ℝ} (hα : 0 ≤ α) :
    ValidTest n t D₀ α (fun _ ↦ false) := fun _ _ ↦ by
  have : ({x : Fin n → ℕ | false = true} : Set (Fin n → ℕ)) = ∅ := by ext; simp
  simpa [this] using hα

/-- Maximum Type II error (risk) of test `ψ` at simple null `π₀` and `W_1`-separation `ε`
(eq. 277). -/
def testRisk (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
    r = (iidMarginalMeasure n t π).real {x | ψ x = false}}

/-- Unfolding lemma for `testRisk`. -/
theorem testRisk_def (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist) (ε : ℝ) :
    testRisk n t ψ π₀ ε = sSup {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} := rfl

/-- Boundedness above by `1` for any `testRisk` set. -/
theorem bddAbove_testRisk_set (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} :=
  ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one⟩

/-- Nonnegativity of `testRisk`. -/
theorem testRisk_nonneg (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist) (ε : ℝ) :
    0 ≤ testRisk n t ψ π₀ ε := by
  rw [testRisk_def]
  by_cases hne : {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}}.Nonempty
  · obtain ⟨r, π, _, rfl⟩ := hne
    exact measureReal_nonneg.trans
      (le_csSup (bddAbove_testRisk_set n t ψ π₀ ε) ⟨π, ‹_›, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Upper bound `testRisk n t ψ π₀ ε ≤ 1`. -/
theorem testRisk_le_one (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist) (ε : ℝ) :
    testRisk n t ψ π₀ ε ≤ 1 := by
  rw [testRisk_def]
  by_cases hne : {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}}.Nonempty
  · exact csSup_le hne fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- For any `ε > 1`, `testRisk n t ψ π₀ ε = 0`. -/
theorem testRisk_eq_zero_of_one_lt (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (π₀ : MixingDist)
    {ε : ℝ} (hε : 1 < ε) : testRisk n t ψ π₀ ε = 0 := by
  have hempty : {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro π hle _
    exact absurd (hle.trans (w1Dist_le_one π π₀)) (not_le.mpr hε)
  rw [testRisk_def, hempty, Real.sSup_empty]

/-- Pointwise bound: if every `π` with `ε ≤ w1Dist π π₀` satisfies `P_π^n(ψ = false) ≤ β`
and `0 ≤ β`, then `testRisk n t ψ π₀ ε ≤ β`. -/
theorem testRisk_le_of_forall {n t : ℕ} {ψ : (Fin n → ℕ) → Bool} {π₀ : MixingDist} {ε β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ π : MixingDist, ε ≤ w1Dist π π₀ →
      (iidMarginalMeasure n t π).real {x | ψ x = false} ≤ β) :
    testRisk n t ψ π₀ ε ≤ β := by
  rw [testRisk_def]
  by_cases hne : {r : ℝ | ∃ π : MixingDist, ε ≤ w1Dist π π₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}}.Nonempty
  · exact csSup_le hne fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ h π hπ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hβ

/-- Maximum Type II error (risk) of test `ψ` against a composite null class `D₀` at
`W_1`-separation `ε` (eq. 530 / eq. 1054). -/
def compositeRisk (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (D₀ : Set MixingDist) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
    r = (iidMarginalMeasure n t π).real {x | ψ x = false}}

/-- Unfolding lemma for `compositeRisk`. -/
theorem compositeRisk_def (n t : ℕ) (ψ : (Fin n → ℕ) → Bool) (D₀ : Set MixingDist) (ε : ℝ) :
    compositeRisk n t ψ D₀ ε = sSup {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} := rfl

/-- Boundedness above by `1` for any `compositeRisk` set. -/
theorem bddAbove_compositeRisk_set (n t : ℕ) (ψ : (Fin n → ℕ) → Bool)
    (D₀ : Set MixingDist) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} :=
  ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one⟩

/-- For a singleton null `{π₀}`, `compositeRisk` reduces to `testRisk`. -/
@[simp]
theorem compositeRisk_singleton (n t : ℕ) (ψ : (Fin n → ℕ) → Bool)
    (π₀ : MixingDist) (ε : ℝ) :
    compositeRisk n t ψ {π₀} ε = testRisk n t ψ π₀ ε := by
  rw [compositeRisk_def, testRisk_def]
  have hw (π : MixingDist) : w1DistToSet π {π₀} = w1Dist π π₀ := by
    rw [w1DistToSet_def]
    have heq : {r : ℝ | ∃ q ∈ ({π₀} : Set MixingDist), r = w1Dist π q} = {w1Dist π π₀} := by
      ext r; simp
    rw [heq, csInf_singleton]
  simp_rw [hw]

/-- For any nonempty null `D₀` and `ε > 1`, `compositeRisk n t ψ D₀ ε = 0`. -/
theorem compositeRisk_eq_zero_of_one_lt (n t : ℕ) (ψ : (Fin n → ℕ) → Bool)
    {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty) {ε : ℝ} (hε : 1 < ε) :
    compositeRisk n t ψ D₀ ε = 0 := by
  obtain ⟨π₀, hπ₀⟩ := hD₀
  have hempty : {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro π hle _
    have hle1 : w1DistToSet π D₀ ≤ 1 := (w1DistToSet_le π hπ₀).trans (w1Dist_le_one π π₀)
    exact absurd (hle.trans hle1) (not_le.mpr hε)
  rw [compositeRisk_def, hempty, Real.sSup_empty]

/-- Pointwise bound on `compositeRisk`. -/
theorem compositeRisk_le_of_forall {n t : ℕ} {ψ : (Fin n → ℕ) → Bool} {D₀ : Set MixingDist}
    {ε β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ π : MixingDist, ε ≤ w1DistToSet π D₀ →
      (iidMarginalMeasure n t π).real {x | ψ x = false} ≤ β) :
    compositeRisk n t ψ D₀ ε ≤ β := by
  rw [compositeRisk_def]
  by_cases hne : {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
      r = (iidMarginalMeasure n t π).real {x | ψ x = false}}.Nonempty
  · exact csSup_le hne fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ h π hπ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hβ

/-- Local minimax risk `R_*(ε, π₀) = inf_{ψ ∈ Ψ(π₀)} R(ψ, π₀, ε)` (eq. 279). -/
def localMinimaxRisk (n t : ℕ) (α : ℝ) (π₀ : MixingDist) (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool, ValidTest n t {π₀} α ψ ∧ r = testRisk n t ψ π₀ ε}

/-- Unfolding lemma for `localMinimaxRisk`. -/
theorem localMinimaxRisk_def (n t : ℕ) (α : ℝ) (π₀ : MixingDist) (ε : ℝ) :
    localMinimaxRisk n t α π₀ ε =
      sInf {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool, ValidTest n t {π₀} α ψ ∧ r = testRisk n t ψ π₀ ε} :=
  rfl

/-- Boundedness below by `0` for any `localMinimaxRisk` set. -/
theorem bddBelow_localMinimaxRisk_set (n t : ℕ) (α : ℝ) (π₀ : MixingDist) (ε : ℝ) :
    BddBelow {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool,
      ValidTest n t {π₀} α ψ ∧ r = testRisk n t ψ π₀ ε} :=
  ⟨0, fun _ ⟨ψ, _, hr⟩ ↦ hr ▸ testRisk_nonneg n t ψ π₀ ε⟩

/-- Any valid test `ψ` for `{π₀}` upper-bounds `localMinimaxRisk`. -/
theorem localMinimaxRisk_le_testRisk {n t : ℕ} {α : ℝ} {π₀ : MixingDist} {ε : ℝ}
    {ψ : (Fin n → ℕ) → Bool} (hψ : ValidTest n t {π₀} α ψ) :
    localMinimaxRisk n t α π₀ ε ≤ testRisk n t ψ π₀ ε :=
  csInf_le (bddBelow_localMinimaxRisk_set n t α π₀ ε) ⟨ψ, hψ, rfl⟩

/-- Nonnegativity of `localMinimaxRisk`. -/
theorem localMinimaxRisk_nonneg (n t : ℕ) (α : ℝ) (π₀ : MixingDist) (ε : ℝ) :
    0 ≤ localMinimaxRisk n t α π₀ ε := by
  rw [localMinimaxRisk_def]
  by_cases hne : {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool,
      ValidTest n t {π₀} α ψ ∧ r = testRisk n t ψ π₀ ε}.Nonempty
  · exact le_csInf hne fun _ ⟨ψ, _, hr⟩ ↦ hr ▸ testRisk_nonneg n t ψ π₀ ε
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Global minimax risk `R_*(ε) = sup_{π₀ ∈ D} R_*(ε, π₀)` (eq. 279). -/
def globalMinimaxRisk (n t : ℕ) (α ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π₀ : MixingDist, r = localMinimaxRisk n t α π₀ ε}

/-- Unfolding lemma for `globalMinimaxRisk`. -/
theorem globalMinimaxRisk_def (n t : ℕ) (α ε : ℝ) :
    globalMinimaxRisk n t α ε =
      sSup {r : ℝ | ∃ π₀ : MixingDist, r = localMinimaxRisk n t α π₀ ε} := rfl

/-- Upper bound `localMinimaxRisk n t α π₀ ε ≤ 1` when `0 ≤ α`. -/
theorem localMinimaxRisk_le_one {n t : ℕ} {α : ℝ} (hα : 0 ≤ α) (π₀ : MixingDist) (ε : ℝ) :
    localMinimaxRisk n t α π₀ ε ≤ 1 :=
  (localMinimaxRisk_le_testRisk (validTest_false {π₀} hα)).trans (testRisk_le_one _ _ _ _ _)

/-- Boundedness above of the `globalMinimaxRisk` set when `0 ≤ α`. -/
theorem bddAbove_globalMinimaxRisk_set {n t : ℕ} {α : ℝ} (hα : 0 ≤ α) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ π₀ : MixingDist, r = localMinimaxRisk n t α π₀ ε} :=
  ⟨1, fun _ ⟨π₀, hr⟩ ↦ hr ▸ localMinimaxRisk_le_one hα π₀ ε⟩

/-- Monotonicity: `localMinimaxRisk n t α π₀ ε ≤ globalMinimaxRisk n t α ε` when `0 ≤ α`. -/
theorem localMinimaxRisk_le_globalMinimaxRisk {n t : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (π₀ : MixingDist) (ε : ℝ) :
    localMinimaxRisk n t α π₀ ε ≤ globalMinimaxRisk n t α ε :=
  le_csSup (bddAbove_globalMinimaxRisk_set hα ε) ⟨π₀, rfl⟩

/-- Composite minimax risk `R_*(ε, D₀) = inf_{ψ ∈ Ψ_α(D₀)} compositeRisk n t ψ D₀ ε`
(eq. 530 / eq. 1054). -/
def minimaxRisk (n t : ℕ) (α : ℝ) (D₀ : Set MixingDist) (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool, ValidTest n t D₀ α ψ ∧ r = compositeRisk n t ψ D₀ ε}

/-- Unfolding lemma for `minimaxRisk`. -/
theorem minimaxRisk_def (n t : ℕ) (α : ℝ) (D₀ : Set MixingDist) (ε : ℝ) :
    minimaxRisk n t α D₀ ε = sInf {r : ℝ |
      ∃ ψ : (Fin n → ℕ) → Bool, ValidTest n t D₀ α ψ ∧ r = compositeRisk n t ψ D₀ ε} :=
  rfl

/-- Boundedness below by `0` for `minimaxRisk`. -/
theorem bddBelow_minimaxRisk_set (n t : ℕ) (α : ℝ) (D₀ : Set MixingDist) (ε : ℝ) :
    BddBelow {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool,
      ValidTest n t D₀ α ψ ∧ r = compositeRisk n t ψ D₀ ε} :=
  ⟨0, fun _ ⟨ψ, _, hr⟩ ↦ by
    rw [hr, compositeRisk_def]
    by_cases hne : {r : ℝ | ∃ π : MixingDist, ε ≤ w1DistToSet π D₀ ∧
        r = (iidMarginalMeasure n t π).real {x | ψ x = false}}.Nonempty
    · obtain ⟨_, π, _, rfl⟩ := hne
      exact measureReal_nonneg.trans
        (le_csSup (bddAbove_compositeRisk_set n t ψ D₀ ε) ⟨π, ‹_›, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]⟩

/-- Any valid test `ψ` for `D₀` upper-bounds `minimaxRisk`. -/
theorem minimaxRisk_le_compositeRisk {n t : ℕ} {α : ℝ} {D₀ : Set MixingDist} {ε : ℝ}
    {ψ : (Fin n → ℕ) → Bool} (hψ : ValidTest n t D₀ α ψ) :
    minimaxRisk n t α D₀ ε ≤ compositeRisk n t ψ D₀ ε :=
  csInf_le (bddBelow_minimaxRisk_set n t α D₀ ε) ⟨ψ, hψ, rfl⟩

/-- Singleton null specialization: `minimaxRisk n t α {π₀} ε = localMinimaxRisk n t α π₀ ε`. -/
@[simp]
theorem minimaxRisk_singleton (n t : ℕ) (α : ℝ) (π₀ : MixingDist) (ε : ℝ) :
    minimaxRisk n t α {π₀} ε = localMinimaxRisk n t α π₀ ε := by
  simp_rw [minimaxRisk_def, localMinimaxRisk_def, compositeRisk_singleton]

/-- Local critical separation `ε_*(n, t, π₀) = inf {ε : R_*(ε, π₀) ≤ β}` (eq. 452). -/
def localCriticalSeparation (n t : ℕ) (α β : ℝ) (π₀ : MixingDist) : ℝ :=
  sInf {ε : ℝ | localMinimaxRisk n t α π₀ ε ≤ β}

/-- Unfolding lemma for `localCriticalSeparation`. -/
theorem localCriticalSeparation_def (n t : ℕ) (α β : ℝ) (π₀ : MixingDist) :
    localCriticalSeparation n t α β π₀ = sInf {ε : ℝ | localMinimaxRisk n t α π₀ ε ≤ β} := rfl

/-- Global critical separation `ε_*(n, t) = inf {ε : R_*(ε) ≤ β}` (eq. 281). -/
def globalCriticalSeparation (n t : ℕ) (α β : ℝ) : ℝ :=
  sInf {ε : ℝ | globalMinimaxRisk n t α ε ≤ β}

/-- Unfolding lemma for `globalCriticalSeparation`. -/
theorem globalCriticalSeparation_def (n t : ℕ) (α β : ℝ) :
    globalCriticalSeparation n t α β = sInf {ε : ℝ | globalMinimaxRisk n t α ε ≤ β} := rfl

/-- Composite critical separation `ε_*(n, t, D₀) = inf {ε : R_*(ε, D₀) ≤ β}`
(eq. 531 / eq. 1060). -/
def compositeCriticalSeparation (n t : ℕ) (α β : ℝ) (D₀ : Set MixingDist) : ℝ :=
  sInf {ε : ℝ | minimaxRisk n t α D₀ ε ≤ β}

/-- Unfolding lemma for `compositeCriticalSeparation`. -/
theorem compositeCriticalSeparation_def (n t : ℕ) (α β : ℝ) (D₀ : Set MixingDist) :
    compositeCriticalSeparation n t α β D₀ = sInf {ε : ℝ | minimaxRisk n t α D₀ ε ≤ β} := rfl

/-- Singleton null specialization for critical separation. -/
@[simp]
theorem compositeCriticalSeparation_singleton (n t : ℕ) (α β : ℝ) (π₀ : MixingDist) :
    compositeCriticalSeparation n t α β {π₀} = localCriticalSeparation n t α β π₀ := by
  simp_rw [compositeCriticalSeparation_def, localCriticalSeparation_def, minimaxRisk_singleton]

/-- Under `0 ≤ α` and `α + β < 1`, every separation `ε` with `localMinimaxRisk n t α π₀ ε ≤ β`
is strictly positive. -/
theorem zero_lt_of_localMinimaxRisk_le {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    {π₀ : MixingDist} {ε : ℝ} (hε : localMinimaxRisk n t α π₀ ε ≤ β) : 0 < ε := by
  by_contra hle
  push Not at hle
  have hvalid : ∀ ψ : (Fin n → ℕ) → Bool, ValidTest n t {π₀} α ψ →
      1 - α ≤ testRisk n t ψ π₀ ε := fun ψ hψ ↦ by
    have hrej : (iidMarginalMeasure n t π₀).real {x | ψ x = true} ≤ α :=
      hψ π₀ (Set.mem_singleton π₀)
    have hacc : 1 - α ≤ (iidMarginalMeasure n t π₀).real {x | ψ x = false} := by
      have hcompl : ({x : Fin n → ℕ | ψ x = false} : Set (Fin n → ℕ)) =
          {x : Fin n → ℕ | ψ x = true}ᶜ := by
        ext x; cases ψ x <;> simp
      have hm : MeasurableSet {x : Fin n → ℕ | ψ x = true} :=
        {x : Fin n → ℕ | ψ x = true}.to_countable.measurableSet
      rw [hcompl, probReal_compl_eq_one_sub hm]
      linarith
    exact hacc.trans (le_csSup (bddAbove_testRisk_set n t ψ π₀ ε)
      ⟨π₀, by rw [w1Dist_self]; exact hle, rfl⟩)
  have hmin : 1 - α ≤ localMinimaxRisk n t α π₀ ε :=
    le_csInf ⟨testRisk n t (fun _ ↦ false) π₀ ε, (fun _ ↦ false), validTest_false {π₀} hα, rfl⟩
      fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ hvalid ψ hψ
  linarith

/-- Boundedness below by `0` of `{ε | localMinimaxRisk n t α π₀ ε ≤ β}`. -/
theorem bddBelow_localCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) (π₀ : MixingDist) :
    BddBelow {ε : ℝ | localMinimaxRisk n t α π₀ ε ≤ β} :=
  ⟨0, fun _ hε ↦ (zero_lt_of_localMinimaxRisk_le hα hαβ hε).le⟩

/-- Boundedness below by `0` of `{ε | globalMinimaxRisk n t α ε ≤ β}`. -/
theorem bddBelow_globalCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) :
    BddBelow {ε : ℝ | globalMinimaxRisk n t α ε ≤ β} :=
  ⟨0, fun _ hε ↦
    (zero_lt_of_localMinimaxRisk_le hα hαβ
      ((localMinimaxRisk_le_globalMinimaxRisk hα (diracMixing 0) _).trans hε)).le⟩

/-- Nonemptiness of `{ε | globalMinimaxRisk n t α ε ≤ β}` at `ε = 2` when `0 ≤ α` and `0 ≤ β`. -/
theorem two_mem_globalCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (2 : ℝ) ∈ {ε : ℝ | globalMinimaxRisk n t α ε ≤ β} := by
  change globalMinimaxRisk n t α 2 ≤ β
  rw [globalMinimaxRisk_def]
  refine csSup_le ⟨localMinimaxRisk n t α (diracMixing 0) 2, diracMixing 0, rfl⟩ ?_
  rintro _ ⟨π₀, rfl⟩
  calc localMinimaxRisk n t α π₀ 2
      ≤ testRisk n t (fun _ ↦ false) π₀ 2 := localMinimaxRisk_le_testRisk (validTest_false _ hα)
    _ = 0 := testRisk_eq_zero_of_one_lt n t _ π₀ one_lt_two
    _ ≤ β := hβ

/-- Nonemptiness of `{ε | minimaxRisk n t α D₀ ε ≤ β}` at `ε = 2` when `D₀.Nonempty`, `0 ≤ α`,
and `0 ≤ β`. -/
theorem two_mem_compositeCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty) :
    (2 : ℝ) ∈ {ε : ℝ | minimaxRisk n t α D₀ ε ≤ β} := by
  change minimaxRisk n t α D₀ 2 ≤ β
  calc minimaxRisk n t α D₀ 2
      ≤ compositeRisk n t (fun _ ↦ false) D₀ 2 :=
        minimaxRisk_le_compositeRisk (validTest_false D₀ hα)
    _ = 0 := compositeRisk_eq_zero_of_one_lt n t _ hD₀ one_lt_two
    _ ≤ β := hβ

/-- Boundedness below by `0` of `{ε | minimaxRisk n t α D₀ ε ≤ β}` when `D₀.Nonempty`, `0 ≤ α`,
and `α + β < 1`. -/
theorem bddBelow_compositeCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty) :
    BddBelow {ε : ℝ | minimaxRisk n t α D₀ ε ≤ β} := by
  obtain ⟨π₀, hπ₀⟩ := hD₀
  refine ⟨0, fun ε hε ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hvalid : ∀ ψ : (Fin n → ℕ) → Bool, ValidTest n t D₀ α ψ →
      1 - α ≤ compositeRisk n t ψ D₀ ε := fun ψ hψ ↦ by
    have hrej : (iidMarginalMeasure n t π₀).real {x | ψ x = true} ≤ α := hψ π₀ hπ₀
    have hacc : 1 - α ≤ (iidMarginalMeasure n t π₀).real {x | ψ x = false} := by
      have hcompl : ({x : Fin n → ℕ | ψ x = false} : Set (Fin n → ℕ)) =
          {x : Fin n → ℕ | ψ x = true}ᶜ := by
        ext x; cases ψ x <;> simp
      have hm : MeasurableSet {x : Fin n → ℕ | ψ x = true} :=
        {x : Fin n → ℕ | ψ x = true}.to_countable.measurableSet
      rw [hcompl, probReal_compl_eq_one_sub hm]
      linarith
    have hdist0 : ε ≤ w1DistToSet π₀ D₀ := by
      have hle0 : w1DistToSet π₀ D₀ ≤ 0 :=
        (w1DistToSet_le π₀ hπ₀).trans_eq (w1Dist_self π₀)
      have hge0 : 0 ≤ w1DistToSet π₀ D₀ := w1DistToSet_nonneg π₀ ⟨π₀, hπ₀⟩
      linarith [le_antisymm hle0 hge0]
    exact hacc.trans (le_csSup (bddAbove_compositeRisk_set n t ψ D₀ ε) ⟨π₀, hdist0, rfl⟩)
  have hmin : 1 - α ≤ minimaxRisk n t α D₀ ε :=
    le_csInf ⟨compositeRisk n t (fun _ ↦ false) D₀ ε, (fun _ ↦ false), validTest_false D₀ hα, rfl⟩
      fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ hvalid ψ hψ
  change minimaxRisk n t α D₀ ε ≤ β at hε
  linarith

/-- Upper bound on `localCriticalSeparation` from any valid test controlling risk at `ε₀`
(eq. 285). -/
theorem localCriticalSeparation_le_of_validTest {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) {π₀ : MixingDist} {ψ : (Fin n → ℕ) → Bool} {ε₀ : ℝ}
    (hψ : ValidTest n t {π₀} α ψ) (hrisk : testRisk n t ψ π₀ ε₀ ≤ β) :
    localCriticalSeparation n t α β π₀ ≤ ε₀ :=
  csInf_le (bddBelow_localCriticalSeparation_set hα hαβ π₀)
    ((localMinimaxRisk_le_testRisk hψ).trans hrisk)

/-- Upper bound on `globalCriticalSeparation` from a family of valid tests (eq. 285). -/
theorem globalCriticalSeparation_le_of_validTest {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) {ψ : MixingDist → (Fin n → ℕ) → Bool} {ε₀ : ℝ}
    (hψ : ∀ π₀ : MixingDist, ValidTest n t {π₀} α (ψ π₀))
    (hrisk : ∀ π₀ : MixingDist, testRisk n t (ψ π₀) π₀ ε₀ ≤ β) :
    globalCriticalSeparation n t α β ≤ ε₀ := by
  refine csInf_le (bddBelow_globalCriticalSeparation_set hα hαβ) ?_
  change globalMinimaxRisk n t α ε₀ ≤ β
  rw [globalMinimaxRisk_def]
  refine csSup_le ⟨localMinimaxRisk n t α (diracMixing 0) ε₀, diracMixing 0, rfl⟩ ?_
  rintro _ ⟨π₀, rfl⟩
  exact (localMinimaxRisk_le_testRisk (hψ π₀)).trans (hrisk π₀)

/-- Upper bound on `compositeCriticalSeparation` from any valid composite test. -/
theorem compositeCriticalSeparation_le_of_validTest {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty) {ψ : (Fin n → ℕ) → Bool} {ε₀ : ℝ}
    (hψ : ValidTest n t D₀ α ψ) (hrisk : compositeRisk n t ψ D₀ ε₀ ≤ β) :
    compositeCriticalSeparation n t α β D₀ ≤ ε₀ :=
  csInf_le (bddBelow_compositeCriticalSeparation_set hα hαβ hD₀)
    ((minimaxRisk_le_compositeRisk hψ).trans hrisk)

/-- Local critical separation is bounded above by global critical separation. -/
theorem localCriticalSeparation_le_globalCriticalSeparation {n t : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1) (π₀ : MixingDist) :
    localCriticalSeparation n t α β π₀ ≤ globalCriticalSeparation n t α β := by
  refine csInf_le_csInf (bddBelow_localCriticalSeparation_set hα hαβ π₀)
    ⟨2, two_mem_globalCriticalSeparation_set hα hβ⟩ ?_
  intro ε hε
  exact (localMinimaxRisk_le_globalMinimaxRisk hα π₀ ε).trans hε

end RiskAndSeparation

/-! ### General Minimax Upper Bound (`mean_difference_dominates_std`, Appendix C) -/

section UpperBoundTools

/-- Strict exceedance test `x ↦ decide (T x > q_α(P, T))` controls Type I error at level `α`
for any probability measure `P`, measurable `T`, and `0 < α`. -/
theorem quantile_test_typeI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) {α : ℝ} (hα₀ : 0 < α) :
    P.real {x | decide (T x > quantile P T α) = true} ≤ α := by
  simpa [decide_eq_true_iff] using prob_gt_quantile_le hT hα₀

/-- Composite threshold test `x ↦ decide (T x > sup_{π₀ ∈ D₀} q_α(P_{π₀}^n, T))` is a valid
`α`-level test over `D₀` whenever the supremum of null quantiles is bounded above (line 1016). -/
theorem quantile_test_valid {n t : ℕ} {D₀ : Set MixingDist} {T : (Fin n → ℕ) → ℝ} {α : ℝ}
    (hα₀ : 0 < α)
    (hbdd : BddAbove {q : ℝ | ∃ π₀ ∈ D₀, q = quantile (iidMarginalMeasure n t π₀) T α}) :
    ValidTest n t D₀ α
      (fun x ↦ decide (T x > sSup {q : ℝ | ∃ π₀ ∈ D₀,
        q = quantile (iidMarginalMeasure n t π₀) T α})) := by
  intro π₀ hπ₀
  have hT : Measurable T := measurable_of_countable T
  have hqle : quantile (iidMarginalMeasure n t π₀) T α ≤
      sSup {q : ℝ | ∃ π₁ ∈ D₀, q = quantile (iidMarginalMeasure n t π₁) T α} :=
    le_csSup hbdd ⟨π₀, hπ₀, rfl⟩
  have hsub : {x : Fin n → ℕ | decide (T x > sSup {q : ℝ | ∃ π₁ ∈ D₀,
      q = quantile (iidMarginalMeasure n t π₁) T α}) = true} ⊆
      {x : Fin n → ℕ | T x > quantile (iidMarginalMeasure n t π₀) T α} := fun x hx ↦ by
    simp only [mem_ofPred_eq, decide_eq_true_eq] at hx ⊢
    exact hqle.trans_lt hx
  exact (measureReal_mono hsub).trans (prob_gt_quantile_le hT hα₀)

/-- Chebyshev Type II bound at a single law `P`: if `t_crit < E_P[T] - √(Var_P[T] / β)`, then
`P.real {x | ¬ (T x > t_crit)} ≤ β` (lines 1038–1046, handling zero variance cleanly). -/
theorem prob_not_gt_le_of_lt_expectation_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hL2 : MemLp T 2 P) {β t_crit : ℝ}
    (hβ₀ : 0 < β) (hlt : t_crit < ∫ x, T x ∂P - Real.sqrt (variance T P / β)) :
    P.real {x | ¬ (T x > t_crit)} ≤ β := by
  set m := ∫ x, T x ∂P
  rcases (variance_nonneg T P).eq_or_lt with hv0 | hvpos
  · have hae : T =ᵐ[P] fun _ ↦ m := ae_eq_integral_of_variance_eq_zero hL2 hv0.symm
    have hlt' : t_crit < m := by simpa [← hv0] using hlt
    have hnull : P {x | ¬ (T x > t_crit)} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae] with x hx
      exact hlt'.trans_eq hx.symm
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hβ₀.le
  · set c := m - t_crit
    have hcpos : Real.sqrt (variance T P / β) < c := by
      change Real.sqrt (variance T P / β) < m - t_crit
      linarith
    have hcgt0 : 0 < c := (Real.sqrt_nonneg _).trans_lt hcpos
    have hsub : {x : Ω | ¬ (T x > t_crit)} ⊆ {x : Ω | c ≤ |T x - m|} := fun x hx ↦ by
      simp only [mem_ofPred_eq, not_lt] at hx
      have hle : c ≤ -(T x - m) := by change m - t_crit ≤ -(T x - m); linarith
      exact hle.trans (neg_le_abs _)
    have hcheb : P.real {x | c ≤ |T x - m|} ≤ variance T P / c ^ 2 := by
      have hmeas := meas_ge_le_variance_div_sq hL2 hcgt0
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hvpos.le (sq_nonneg c)) hmeas
    have hsq : variance T P / β < c ^ 2 := by
      have := Real.sq_sqrt (div_nonneg hvpos.le hβ₀.le)
      rw [← this]
      nlinarith [Real.sqrt_nonneg (variance T P / β)]
    have hdiv : variance T P / c ^ 2 ≤ β := by
      rw [div_le_iff₀ (sq_pos_of_pos hcgt0)]
      have h1 : variance T P < c ^ 2 * β := (div_lt_iff₀ hβ₀).mp hsq
      linarith
    exact (measureReal_mono hsub).trans (hcheb.trans hdiv)

/-- Appendix C (`\label{mean_difference_dominates_std}`), threshold form (eq. 1020): for strict
exceedance test `x ↦ decide (T x > t_crit)` with `t_crit := sup_{P ∈ D₀} q_α(P, T)`, if
`t_crit < inf_{P ∈ D₁} (E_P[T] - √(Var_P[T] / β))`, then Type I error is at most `α` over `D₀`
and Type II error is at most `β` over `D₁`. -/
theorem mean_difference_dominates_std_of_threshold {Ω : Type*} [MeasurableSpace Ω]
    {D₀ D₁ : Set (Measure Ω)}
    (hprob₀ : ∀ P ∈ D₀, IsProbabilityMeasure P) (hprob₁ : ∀ P ∈ D₁, IsProbabilityMeasure P)
    {T : Ω → ℝ} (hT : Measurable T) (hL2₁ : ∀ P ∈ D₁, MemLp T 2 P)
    {α β : ℝ} (hα₀ : 0 < α) (hβ₀ : 0 < β)
    (hbdd₀ : BddAbove {q : ℝ | ∃ P ∈ D₀, q = quantile P T α})
    (hbdd₁ : BddBelow {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)})
    (hsep : sSup {q : ℝ | ∃ P ∈ D₀, q = quantile P T α} <
      sInf {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)}) :
    let t_crit := sSup {q : ℝ | ∃ P ∈ D₀, q = quantile P T α}
    (∀ P ∈ D₀, P.real {x | decide (T x > t_crit) = true} ≤ α) ∧
      (∀ P ∈ D₁, P.real {x | decide (T x > t_crit) = false} ≤ β) := by
  intro t_crit
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · have _ : IsProbabilityMeasure P := hprob₀ P hP
    have hqle : quantile P T α ≤ t_crit := le_csSup hbdd₀ ⟨P, hP, rfl⟩
    have hsub : {x : Ω | decide (T x > t_crit) = true} ⊆ {x : Ω | T x > quantile P T α} := by
      intro x hx
      simp only [mem_ofPred_eq, decide_eq_true_eq] at hx ⊢
      exact hqle.trans_lt hx
    exact (measureReal_mono hsub).trans (prob_gt_quantile_le hT hα₀)
  · have _ : IsProbabilityMeasure P := hprob₁ P hP
    have hltP : t_crit < ∫ x, T x ∂P - Real.sqrt (variance T P / β) :=
      lt_of_lt_of_le hsep (csInf_le hbdd₁ ⟨P, hP, rfl⟩)
    simpa [decide_eq_false_iff_not] using
      prob_not_gt_le_of_lt_expectation_sub (hL2₁ P hP) hβ₀ hltP

/-- Appendix C (`\label{mean_difference_dominates_std}`), moment/standard-deviation form
(eq. 1024): if `sup_{P ∈ D₀} (E_P[T] + √(Var_P[T] / α)) < inf_{P ∈ D₁} (E_P[T] - √(Var_P[T] / β))`,
then the threshold test at `t_crit = sup_{P ∈ D₀} q_α(P, T)` satisfies both Type I error `≤ α` over
`D₀` and Type II error `≤ β` over `D₁`. -/
theorem mean_difference_dominates_std {Ω : Type*} [MeasurableSpace Ω]
    {D₀ D₁ : Set (Measure Ω)} (hD₀ : D₀.Nonempty)
    (hprob₀ : ∀ P ∈ D₀, IsProbabilityMeasure P) (hprob₁ : ∀ P ∈ D₁, IsProbabilityMeasure P)
    {T : Ω → ℝ} (hT : Measurable T)
    (hL2₀ : ∀ P ∈ D₀, MemLp T 2 P) (hL2₁ : ∀ P ∈ D₁, MemLp T 2 P)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β)
    (hbdd₀ : BddAbove {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)})
    (hbdd₁ : BddBelow {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)})
    (hsep : sSup {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} <
      sInf {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)}) :
    let t_crit := sSup {q : ℝ | ∃ P ∈ D₀, q = quantile P T α}
    (∀ P ∈ D₀, P.real {x | decide (T x > t_crit) = true} ≤ α) ∧
      (∀ P ∈ D₁, P.real {x | decide (T x > t_crit) = false} ≤ β) := by
  have hbdd_q : BddAbove {q : ℝ | ∃ P ∈ D₀, q = quantile P T α} := by
    obtain ⟨U, hU⟩ := hbdd₀
    refine ⟨U, ?_⟩
    rintro q ⟨P, hP, rfl⟩
    have _ : IsProbabilityMeasure P := hprob₀ P hP
    exact (quantile_le_expectation_add hT (hL2₀ P hP) hα₀ hα₁).trans (hU ⟨P, hP, rfl⟩)
  have hq_le_sSup : sSup {q : ℝ | ∃ P ∈ D₀, q = quantile P T α} ≤
      sSup {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} := by
    obtain ⟨P₀, hP₀⟩ := hD₀
    refine csSup_le ⟨quantile P₀ T α, P₀, hP₀, rfl⟩ ?_
    rintro q ⟨P, hP, rfl⟩
    have _ : IsProbabilityMeasure P := hprob₀ P hP
    exact (quantile_le_expectation_add hT (hL2₀ P hP) hα₀ hα₁).trans
      (le_csSup hbdd₀ ⟨P, hP, rfl⟩)
  exact mean_difference_dominates_std_of_threshold hprob₀ hprob₁ hT hL2₁ hα₀ hβ₀ hbdd_q hbdd₁
    (lt_of_le_of_lt hq_le_sSup hsep)

/-- Non-strict `≤` variant of `mean_difference_dominates_std` (eqs. 1020, 1024) when every
alternative law `P ∈ D₁` has strictly positive variance `0 < variance T P`. -/
theorem mean_difference_dominates_std_of_pos_variance {Ω : Type*} [MeasurableSpace Ω]
    {D₀ D₁ : Set (Measure Ω)} (hD₀ : D₀.Nonempty)
    (hprob₀ : ∀ P ∈ D₀, IsProbabilityMeasure P) (hprob₁ : ∀ P ∈ D₁, IsProbabilityMeasure P)
    {T : Ω → ℝ} (hT : Measurable T)
    (hL2₀ : ∀ P ∈ D₀, MemLp T 2 P) (hL2₁ : ∀ P ∈ D₁, MemLp T 2 P)
    (hvar₁ : ∀ P ∈ D₁, 0 < variance T P)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β)
    (hbdd₀ : BddAbove {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)})
    (hbdd₁ : BddBelow {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)})
    (hsep : sSup {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} ≤
      sInf {r : ℝ | ∃ P ∈ D₁, r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)}) :
    let t_crit := sSup {q : ℝ | ∃ P ∈ D₀, q = quantile P T α}
    (∀ P ∈ D₀, P.real {x | decide (T x > t_crit) = true} ≤ α) ∧
      (∀ P ∈ D₁, P.real {x | decide (T x > t_crit) = false} ≤ β) := by
  intro t_crit
  obtain ⟨U, hU⟩ := hbdd₀
  have hbdd_q : BddAbove {q : ℝ | ∃ P ∈ D₀, q = quantile P T α} := ⟨U, fun q ⟨P, hP, hq⟩ ↦ by
    have _ : IsProbabilityMeasure P := hprob₀ P hP
    exact hq ▸ (quantile_le_expectation_add hT (hL2₀ P hP) hα₀ hα₁).trans (hU ⟨P, hP, rfl⟩)⟩
  have hq_le_sSup : t_crit ≤
      sSup {u : ℝ | ∃ P ∈ D₀, u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} := by
    obtain ⟨P₀, hP₀⟩ := hD₀
    refine csSup_le ⟨quantile P₀ T α, P₀, hP₀, rfl⟩ ?_
    rintro q ⟨P, hP, rfl⟩
    have _ : IsProbabilityMeasure P := hprob₀ P hP
    exact (quantile_le_expectation_add hT (hL2₀ P hP) hα₀ hα₁).trans
      (le_csSup ⟨U, hU⟩ ⟨P, hP, rfl⟩)
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · have _ : IsProbabilityMeasure P := hprob₀ P hP
    have hqle : quantile P T α ≤ t_crit := le_csSup hbdd_q ⟨P, hP, rfl⟩
    have hsub : {x : Ω | decide (T x > t_crit) = true} ⊆ {x : Ω | T x > quantile P T α} := by
      intro x hx
      simp only [mem_ofPred_eq, decide_eq_true_eq] at hx ⊢
      exact hqle.trans_lt hx
    exact (measureReal_mono hsub).trans (prob_gt_quantile_le hT hα₀)
  · have _ : IsProbabilityMeasure P := hprob₁ P hP
    have hvpos : 0 < variance T P := hvar₁ P hP
    have hleP : t_crit ≤ ∫ x, T x ∂P - Real.sqrt (variance T P / β) :=
      (hq_le_sSup.trans hsep).trans (csInf_le hbdd₁ ⟨P, hP, rfl⟩)
    set m := ∫ x, T x ∂P
    set c := m - t_crit
    have hcge : Real.sqrt (variance T P / β) ≤ c := by
      change Real.sqrt (variance T P / β) ≤ m - t_crit; linarith
    have hcgt0 : 0 < c := (Real.sqrt_pos.mpr (div_pos hvpos hβ₀)).trans_le hcge
    have hsub : {x : Ω | decide (T x > t_crit) = false} ⊆ {x : Ω | c ≤ |T x - m|} := fun x hx ↦ by
      simp only [mem_ofPred_eq, decide_eq_false_iff_not, not_lt] at hx ⊢
      exact (show c ≤ -(T x - m) by change m - t_crit ≤ -(T x - m); linarith).trans (neg_le_abs _)
    have hcheb : P.real {x | c ≤ |T x - m|} ≤ variance T P / c ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg hvpos.le (sq_nonneg c))
        (meas_ge_le_variance_div_sq (hL2₁ P hP) hcgt0)
    have hsq : variance T P / β ≤ c ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hvpos.le hβ₀.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcge 2
    have hdiv : variance T P / c ^ 2 ≤ β := by
      rw [div_le_iff₀ (sq_pos_of_pos hcgt0), mul_comm]
      exact (div_le_iff₀ hβ₀).mp hsq
    exact (measureReal_mono hsub).trans (hcheb.trans hdiv)

end UpperBoundTools

/-! ### Total Variation and $\chi^2$ Divergence Product Tools -/

section ProductTools

/-- Cauchy–Schwarz / Le Cam bound `probTvDist μ ν ≤ (1 / 2) * √(chiSqDiv μ ν).toReal`
whenever `chiSqDiv μ ν ≠ ∞`. -/
theorem probTvDist_le_half_sqrt_chiSqDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) :
    probTvDist μ ν ≤ (1 / 2 : ℝ) * Real.sqrt (chiSqDiv μ ν).toReal := by
  have hetv : (etvDist μ ν).toReal ^ 2 ≤ (chiSqDiv μ ν).toReal := by
    have hpow := ENNReal.toReal_mono hχ (etvDist_sq_le_chiSqDiv (μ := μ) (ν := ν))
    simpa [ENNReal.toReal_pow] using hpow
  have hsqrt : (etvDist μ ν).toReal ≤ Real.sqrt (chiSqDiv μ ν).toReal := by
    calc (etvDist μ ν).toReal
        = Real.sqrt ((etvDist μ ν).toReal ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (chiSqDiv μ ν).toReal := Real.sqrt_le_sqrt hetv
  rw [probTvDist_def, tvDist]
  linarith

/-- Subadditivity of normalized total variation for `n`-fold i.i.d. binomial mixture laws:
`probTvDist (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀) ≤
  n * probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀)`. -/
theorem probTvDist_iidMarginalMeasure_le (n t : ℕ) (π₁ π₀ : MixingDist) :
    probTvDist (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀) ≤
      (n : ℝ) * probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) := by
  let clamp : ℕ → Fin (t + 1) := fun k ↦ ⟨min k t, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let toNat : (Fin n → Fin (t + 1)) → (Fin n → ℕ) := fun x i ↦ (x i : ℕ)
  let p₁ : Measure (Fin (t + 1)) := (marginalMeasure t π₁).map clamp
  let p₀ : Measure (Fin (t + 1)) := (marginalMeasure t π₀).map clamp
  have hp₁ : IsProbabilityMeasure p₁ :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hp₀ : IsProbabilityMeasure p₀ :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hback (π : MixingDist) :
      ((marginalMeasure t π).map clamp).map Fin.val = marginalMeasure t π := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hae : (Fin.val ∘ clamp) =ᵐ[marginalMeasure t π] id := by
      filter_upwards [ae_le_marginalMeasure t π] with k hk
      simp [clamp, min_eq_left hk]
    rw [Measure.map_congr hae, Measure.map_id]
  have hpi_map (π : MixingDist) :
      (Measure.pi fun _ : Fin n ↦ (marginalMeasure t π).map clamp).map toNat =
        iidMarginalMeasure n t π := by
    rw [iidMarginalMeasure_def, Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    congr 1; funext i; exact hback π
  have hsingle : probTvDist p₁ p₀ ≤ probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) :=
    probTvDist_map_le Measurable.of_discrete _ _
  calc probTvDist (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)
      = probTvDist ((Measure.pi fun _ : Fin n ↦ p₁).map toNat)
          ((Measure.pi fun _ : Fin n ↦ p₀).map toNat) := by
        rw [hpi_map π₁, hpi_map π₀]
    _ ≤ probTvDist (Measure.pi fun _ : Fin n ↦ p₁) (Measure.pi fun _ : Fin n ↦ p₀) :=
        probTvDist_map_le Measurable.of_discrete _ _
    _ ≤ (n : ℝ) * probTvDist p₁ p₀ := probTvDist_pi_le_mul p₁ p₀ n
    _ ≤ (n : ℝ) * probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) := by gcongr

private lemma setLIntegral_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) (S : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x in (S : Set α), f x ∂ν = ∑ x ∈ S, f x * ν {x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      lintegral_union S.measurableSet (disjoint_singleton_left.mpr ha),
      Finset.sum_insert ha, ih, lintegral_singleton, add_comm]

/-- Closed-form $\chi^2$-divergence for finite measures concentrated on a `Finset S`. -/
theorem chiSqDiv_eq_ofReal_sum_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Finset α} (hμS : μ (S : Set α)ᶜ = 0) (hνS : ν (S : Set α)ᶜ = 0)
    (hac : ∀ x ∈ S, ν {x} = 0 → μ {x} = 0) :
    chiSqDiv μ ν =
      ENNReal.ofReal (∑ x ∈ S, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  classical
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A _ hνA ↦ by
    have hsub : A ⊆ (A ∩ (S : Set α)) ∪ (S : Set α)ᶜ := fun x hx ↦ by
      by_cases hxs : x ∈ (S : Set α) <;> simp [hx, hxs]
    have hAS : A ∩ (S : Set α) = ⋃ x ∈ (S.filter (· ∈ A) : Set α), ({x} : Set α) := by
      ext x; simp [and_comm]
    have hnull_AS : μ (A ∩ (S : Set α)) = 0 := by
      rw [hAS, measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact hac x hx.1 (measure_mono_null (Set.singleton_subset_iff.mpr hx.2) hνA)
    exact measure_mono_null hsub (measure_union_null hnull_AS hμS)
  rw [chiSqDiv_of_ac hμν, ← lintegral_add_compl _ S.measurableSet,
    setLIntegral_measure_zero (S : Set α)ᶜ _ hνS, add_zero, setLIntegral_finset]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases eq_or_ne (ν {x}) 0 with hν0 | hν0
  · have hμ0 : μ {x} = 0 := hac x hx hν0
    rw [measureReal_def, measureReal_def, hμ0, hν0]
    simp
  · have hrn : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hν0 (measure_ne_top ν {x}),
        ENNReal.toReal_div, measureReal_def, measureReal_def]
    have hνr_pos : 0 < ν.real {x} :=
      ENNReal.toReal_pos hν0 (measure_ne_top ν {x})
    rw [hrn, ← ENNReal.ofReal_toReal (measure_ne_top ν {x}), ← measureReal_def,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hνr_pos.ne']

/-- For probability measures supported on a `Finset S` with `μ ≪ ν`,
`(chiSqDiv μ ν).toReal + 1 = ∑ x ∈ S, μ.real {x} ^ 2 / ν.real {x}`. -/
theorem chiSqDiv_toReal_add_one_eq_sum_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset α} (hμS : μ (S : Set α)ᶜ = 0) (hνS : ν (S : Set α)ᶜ = 0)
    (hac : ∀ x ∈ S, ν {x} = 0 → μ {x} = 0) :
    (chiSqDiv μ ν).toReal + 1 = ∑ x ∈ S, μ.real {x} ^ 2 / ν.real {x} := by
  rw [chiSqDiv_eq_ofReal_sum_of_support hμS hνS hac,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)]
  have hsum_eq (ρ : Measure α) [IsProbabilityMeasure ρ] (hρS : ρ (S : Set α)ᶜ = 0) :
      ∑ x ∈ S, ρ.real {x} = 1 := by
    have h1 : ρ.real (S : Set α) = 1 := by
      have hc : ρ.real (S : Set α)ᶜ = 1 - ρ.real (S : Set α) :=
        probReal_compl_eq_one_sub S.measurableSet
      have hsub : ρ.real (S : Set α)ᶜ = 0 := by simp [Measure.real, hρS]
      linarith
    have hdisj : ∑ x ∈ S, ρ.real {x} = ρ.real (⋃ x ∈ S, ({x} : Set α)) := by
      have hm : (∑ x ∈ S, ρ {x}) = ρ (⋃ x ∈ S, ({x} : Set α)) := by
        rw [measure_biUnion_finset]
        · intro a _ b _ hab; simp [hab]
        · intro a _; exact measurableSet_singleton a
      rw [measureReal_def, ← hm, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
      rfl
    have hunion : (⋃ x ∈ S, ({x} : Set α)) = (S : Set α) := by ext x; simp
    rw [hdisj, hunion, h1]
  have hpt (x : α) (hx : x ∈ S) :
      (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} =
        μ.real {x} ^ 2 / ν.real {x} - 2 * μ.real {x} + ν.real {x} := by
    rcases eq_or_ne (ν {x}) 0 with hν0 | hν0
    · have hμ0 := hac x hx hν0
      simp [Measure.real, hμ0, hν0]
    · have hνr : ν.real {x} ≠ 0 := (ENNReal.toReal_pos hν0 (measure_ne_top ν {x})).ne'
      field_simp [hνr]
      ring
  calc (∑ x ∈ S, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) + 1
      = (∑ x ∈ S, (μ.real {x} ^ 2 / ν.real {x} - 2 * μ.real {x} + ν.real {x})) + 1 := by
        rw [Finset.sum_congr rfl hpt]
    _ = (∑ x ∈ S, μ.real {x} ^ 2 / ν.real {x}) -
          2 * (∑ x ∈ S, μ.real {x}) + (∑ x ∈ S, ν.real {x}) + 1 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ x ∈ S, μ.real {x} ^ 2 / ν.real {x} := by
        rw [hsum_eq μ hμS, hsum_eq ν hνS]; ring

/-- Tensorization of $\chi^2$-divergence for i.i.d. binomial mixture product laws:
whenever `chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞`, the product divergence is
also finite and satisfies `chiSq(P_{π₁}^n ‖ P_{π₀}^n) + 1 = (chiSq(P_{π₁} ‖ P_{π₀}) + 1) ^ n`. -/
theorem chiSqDiv_iidMarginalMeasure_add_one {n t : ℕ} {π₁ π₀ : MixingDist}
    (hχ : chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞) :
    chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀) ≠ ∞ ∧
      (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal + 1 =
        ((chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal + 1) ^ n := by
  have h_ac_single : marginalMeasure t π₁ ≪ marginalMeasure t π₀ :=
    absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hS₁ (π : MixingDist) : marginalMeasure t π (Finset.Iic t : Set ℕ)ᶜ = 0 := by
    have hcompl : (Finset.Iic t : Set ℕ)ᶜ = {y : ℕ | ¬ (y ≤ t)} := by ext y; simp
    rw [hcompl, ← ae_iff]
    exact ae_le_marginalMeasure t π
  let S_n : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Iic t
  have hS_n (π : MixingDist) : iidMarginalMeasure n t π (S_n : Set (Fin n → ℕ))ᶜ = 0 := by
    have hsub : (S_n : Set (Fin n → ℕ))ᶜ ⊆ ⋃ i : Fin n, {x : Fin n → ℕ | ¬ (x i ≤ t)} := by
      intro x hx
      dsimp only [S_n] at hx
      simp only [mem_compl_iff, Finset.mem_coe, Fintype.mem_piFinset,
        Finset.mem_Iic, not_forall, mem_iUnion, mem_ofPred_eq] at hx ⊢
      exact hx
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [← ae_iff]
    exact ae_le_iidMarginalMeasure n t π i
  have hac_n : ∀ x ∈ S_n, iidMarginalMeasure n t π₀ {x} = 0 →
      iidMarginalMeasure n t π₁ {x} = 0 := by
    intro x _ h0
    rw [iidMarginalMeasure_def, Measure.pi_singleton] at h0 ⊢
    by_contra hne
    have hall : ∀ i : Fin n, marginalMeasure t π₁ {x i} ≠ 0 := by
      intro i hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hall₀ : ∀ i : Fin n, marginalMeasure t π₀ {x i} ≠ 0 :=
      fun i hi ↦ hall i (h_ac_single hi)
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall₀ i) h0
  have hfin : chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀) ≠ ∞ := by
    rw [chiSqDiv_eq_ofReal_sum_of_support (hS_n π₁) (hS_n π₀) hac_n]
    exact ENNReal.ofReal_ne_top
  refine ⟨hfin, ?_⟩
  have hac_1 : ∀ j ∈ Finset.Iic t,
      marginalMeasure t π₀ {j} = 0 → marginalMeasure t π₁ {j} = 0 :=
    fun _ _ h0 ↦ h_ac_single h0
  rw [chiSqDiv_toReal_add_one_eq_sum_of_support (hS_n π₁) (hS_n π₀) hac_n,
    chiSqDiv_toReal_add_one_eq_sum_of_support (hS₁ π₁) (hS₁ π₀) hac_1]
  have hpi_real (π : MixingDist) (x : Fin n → ℕ) :
      (iidMarginalMeasure n t π).real {x} = ∏ i : Fin n, (marginalMeasure t π).real {x i} := by
    rw [iidMarginalMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  calc ∑ x ∈ S_n, (iidMarginalMeasure n t π₁).real {x} ^ 2 /
        (iidMarginalMeasure n t π₀).real {x}
      = ∑ x ∈ S_n, ∏ i : Fin n,
          ((marginalMeasure t π₁).real {x i} ^ 2 / (marginalMeasure t π₀).real {x i}) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hpi_real π₁ x, hpi_real π₀ x, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    _ = (∑ j ∈ Finset.Iic t,
          ((marginalMeasure t π₁).real {j} ^ 2 / (marginalMeasure t π₀).real {j})) ^ n := by
        exact (Finset.sum_pow' (Finset.Iic t) (fun j : ℕ ↦
          (marginalMeasure t π₁).real {j} ^ 2 / (marginalMeasure t π₀).real {j}) n).symm

end ProductTools

/-! ### General Minimax Lower Bounds (Appendix D) -/

section LowerBounds

/-- Continuity of `π ↦ expectedFingerprint t π j` on `MixingDist := ProbabilityMeasure
unitInterval` endowed with the weak topology. -/
theorem continuous_expectedFingerprint (t j : ℕ) :
    Continuous (fun π : MixingDist ↦ expectedFingerprint t π j) := by
  let f : BoundedContinuousFunction unitInterval ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : unitInterval ↦ bernsteinBasis t j (p : ℝ),
        (bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val⟩
  have heq : (fun π : MixingDist ↦ expectedFingerprint t π j) =
      fun π : MixingDist ↦ ∫ p, f p ∂(π : Measure unitInterval) := by
    ext π
    simp [expectedFingerprint_def, f]
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- Giry measurability of `π ↦ expectedFingerprint t π j` on `MixingDist`. -/
theorem measurable_expectedFingerprint (t j : ℕ) :
    Measurable (fun π : MixingDist ↦ expectedFingerprint t π j) := by
  have hint (π : MixingDist) :
      Integrable (fun p : unitInterval ↦ bernsteinBasis t j (p : ℝ))
        (π : Measure unitInterval) :=
    integrable_continuous_mixing π
      ((bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val)
  have heq : (fun π : MixingDist ↦ expectedFingerprint t π j) = fun π : MixingDist ↦
      (∫⁻ p : unitInterval, ENNReal.ofReal (bernsteinBasis t j (p : ℝ))
        ∂(π : Measure unitInterval)).toReal := by
    ext π
    rw [← ENNReal.toReal_ofReal (expectedFingerprint_nonneg t π j), expectedFingerprint_def,
      ← ofReal_integral_eq_lintegral_ofReal (hint π)
        (ae_of_all _ fun p ↦ bernsteinBasis_nonneg t j p.2.1 p.2.2)]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp
        ((bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val).measurable)).comp
      measurable_subtype_coe)

/-- Every singleton `{π₀}` in `MixingDist` is Giry-measurable. -/
theorem measurableSet_singleton_mixingDist (π₀ : MixingDist) :
    MeasurableSet ({π₀} : Set MixingDist) := by
  have hclosed (q : ℚ) : MeasurableSet {p : unitInterval | (p : ℝ) ≤ (q : ℝ)} :=
    continuous_subtype_val.measurable measurableSet_Iic
  have heq : ({π₀} : Set MixingDist) =
      ⋂ q : ℚ, {π : MixingDist |
        (π : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (q : ℝ)} =
          (π₀ : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (q : ℝ)}} := by
    ext π
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl q; rfl
    · intro hq
      apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
      suffices (π : Measure unitInterval) = (π₀ : Measure unitInterval) by
        intro s _; rw [this]
      refine Measure.ext_of_Iic (π : Measure unitInterval) (π₀ : Measure unitInterval) fun r ↦ ?_
      have hseq : ∀ k : ℕ, ∃ q : ℚ,
          (r : ℝ) < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) + ((k : ℝ) + 1)⁻¹ := fun k ↦
        exists_rat_btwn (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
      choose q hqr hqlt using hseq
      have hne_range (k : ℕ) : (Finset.range (k + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      let Q : ℕ → ℚ := fun k ↦ (Finset.range (k + 1)).inf' (hne_range k) q
      have hQ_anti : Antitone Q := fun a b hab ↦
        Finset.le_inf' (hne_range a) _ fun j hj ↦
          Finset.inf'_le q (Finset.range_mono (Nat.succ_le_succ hab) hj)
      have hQ_gt : ∀ k : ℕ, (r : ℝ) < (Q k : ℝ) := fun k ↦ by
        obtain ⟨j, _, hmin⟩ := Finset.exists_mem_eq_inf' (hne_range k) q
        rw [show Q k = q j from hmin]
        exact hqr j
      have hQ_le : ∀ k : ℕ, (Q k : ℝ) ≤ (q k : ℝ) := fun k ↦ by
        exact_mod_cast Finset.inf'_le q (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hInter : Set.Iic r = ⋂ k : ℕ, {p : unitInterval | (p : ℝ) ≤ (Q k : ℝ)} := by
        ext p
        simp only [Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro hp k
          exact le_trans (Subtype.coe_le_coe.mpr hp) (hQ_gt k).le
        · intro hp
          rw [← Subtype.coe_le_coe]
          by_contra hlt
          push Not at hlt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          rw [one_div] at hk
          have hk1 := (hp k).trans (hQ_le k)
          have hk2 := hqlt k
          linarith
      have hlim (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
          Tendsto (fun k : ℕ ↦ μ {p : unitInterval | (p : ℝ) ≤ (Q k : ℝ)})
            atTop (𝓝 (μ (Set.Iic r))) := by
        rw [hInter]
        exact tendsto_measure_iInter_atTop
          (fun k ↦ (hclosed (Q k)).nullMeasurableSet)
          (fun a b hab p (hp : (p : ℝ) ≤ (Q b : ℝ)) ↦ hp.trans (by exact_mod_cast hQ_anti hab))
          ⟨0, measure_ne_top μ _⟩
      have hlim_eq :
          Tendsto
            (fun k : ℕ ↦ (π : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (Q k : ℝ)})
            atTop (𝓝 ((π₀ : Measure unitInterval) (Set.Iic r))) := by
        have hfun :
            (fun k : ℕ ↦ (π : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (Q k : ℝ)}) =
            fun k : ℕ ↦ (π₀ : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (Q k : ℝ)} :=
          funext fun k ↦ hq (Q k)
        rw [hfun]
        exact hlim (π₀ : Measure unitInterval)
      exact tendsto_nhds_unique (hlim (π : Measure unitInterval)) hlim_eq
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ ?_
  have hm : Measurable (fun π : MixingDist ↦
      (π : Measure unitInterval) {p : unitInterval | (p : ℝ) ≤ (q : ℝ)}) :=
    (Measure.measurable_coe (hclosed q)).comp measurable_subtype_coe
  exact hm (measurableSet_singleton _)

/-- Measurability of the product-law map `π ↦ iidMarginalMeasure n t π` as a map into
`Measure (Fin n → ℕ)`. -/
theorem measurable_iidMarginalMeasure (n t : ℕ) :
    Measurable (iidMarginalMeasure n t) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsingle (x : Fin n → ℕ) :
      Measurable (fun π : MixingDist ↦ iidMarginalMeasure n t π {x}) := by
    have heq : (fun π : MixingDist ↦ iidMarginalMeasure n t π {x}) =
        fun π : MixingDist ↦ ∏ i : Fin n, ENNReal.ofReal (expectedFingerprint t π (x i)) := by
      ext π
      rw [iidMarginalMeasure_def, Measure.pi_singleton]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t π) {x i}),
        ← measureReal_def, marginalMeasure_real_singleton]
    rw [heq]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.measurable_ofReal.comp (measurable_expectedFingerprint t (x i))
  have hsum : (fun π : MixingDist ↦ iidMarginalMeasure n t π s) =
      fun π : MixingDist ↦ ∑' x : s, iidMarginalMeasure n t π {(x : Fin n → ℕ)} := by
    ext π
    have hun : s = ⋃ x ∈ s, ({x} : Set (Fin n → ℕ)) := by ext y; simp
    have hdisj : s.PairwiseDisjoint (fun x : Fin n → ℕ ↦ ({x} : Set (Fin n → ℕ))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    calc iidMarginalMeasure n t π s
        = iidMarginalMeasure n t π (⋃ x ∈ s, ({x} : Set (Fin n → ℕ))) := by rw [← hun]
      _ = ∑' x : s, iidMarginalMeasure n t π {(x : Fin n → ℕ)} :=
          measure_biUnion s.to_countable hdisj fun _ _ ↦ measurableSet_singleton _
  rw [hsum]
  exact Measurable.tsum fun x ↦ hsingle x

/-- Mixture of `n`-sample product measures induced by a prior `Γ₀` on mixing distributions
(eq. 1058). -/
def mixMarginalMeasure (n t : ℕ) (Γ₀ : ProbabilityMeasure MixingDist) :
    Measure (Fin n → ℕ) :=
  (Γ₀ : Measure MixingDist).bind (iidMarginalMeasure n t)

/-- Unfolding lemma for `mixMarginalMeasure`. -/
theorem mixMarginalMeasure_def (n t : ℕ) (Γ₀ : ProbabilityMeasure MixingDist) :
    mixMarginalMeasure n t Γ₀ = (Γ₀ : Measure MixingDist).bind (iidMarginalMeasure n t) := rfl

instance instIsProbabilityMeasureMixMarginalMeasure (n t : ℕ)
    (Γ₀ : ProbabilityMeasure MixingDist) :
    IsProbabilityMeasure (mixMarginalMeasure n t Γ₀) := by
  refine ⟨?_⟩
  rw [mixMarginalMeasure_def,
    Measure.bind_apply MeasurableSet.univ (measurable_iidMarginalMeasure n t).aemeasurable]
  simp

/-- Event probabilities under `mixMarginalMeasure` equal the `Γ₀`-expectation of the event
probabilities under `iidMarginalMeasure`. -/
theorem mixMarginalMeasure_real_apply (n t : ℕ) (Γ₀ : ProbabilityMeasure MixingDist)
    (A : Set (Fin n → ℕ)) :
    (mixMarginalMeasure n t Γ₀).real A =
      ∫ π₀ : MixingDist, (iidMarginalMeasure n t π₀).real A ∂(Γ₀ : Measure MixingDist) := by
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hm : Measurable fun π₀ : MixingDist ↦ (iidMarginalMeasure n t π₀).real A :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp
      (measurable_iidMarginalMeasure n t))
  have hint : Integrable (fun π₀ : MixingDist ↦ (iidMarginalMeasure n t π₀).real A)
      (Γ₀ : Measure MixingDist) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun π₀ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hint_eq (π₀ : MixingDist) :
      (iidMarginalMeasure n t π₀) A = ENNReal.ofReal ((iidMarginalMeasure n t π₀).real A) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, mixMarginalMeasure_def,
    Measure.bind_apply hA (measurable_iidMarginalMeasure n t).aemeasurable]
  simp_rw [hint_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Total-variation version of the general lower bound (Appendix D, lines 1067–1083). -/
theorem general_lb_of_probTvDist {n t : ℕ} {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {π₁ : MixingDist} {Γ₀ : ProbabilityMeasure MixingDist}
    (hΓ₀ : ∀ᵐ π₀ ∂(Γ₀ : Measure MixingDist), π₀ ∈ D₀)
    (htv : probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) <
      1 - (α + β)) :
    w1DistToSet π₁ D₀ ≤ compositeCriticalSeparation n t α β D₀ := by
  have hαβ : α + β < 1 := by
    linarith [probTvDist_nonneg (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁)]
  have hrisk_ge : ∀ ε : ℝ, ε ≤ w1DistToSet π₁ D₀ →
      1 - probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) - α ≤
        minimaxRisk n t α D₀ ε := by
    intro ε hε
    have hpt : ∀ ψ : (Fin n → ℕ) → Bool, ValidTest n t D₀ α ψ →
        1 - probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) - α ≤
          compositeRisk n t ψ D₀ ε := by
      intro ψ hψ
      set B : Set (Fin n → ℕ) := {x | ψ x = true}
      have hB : MeasurableSet B := B.to_countable.measurableSet
      have hmix_le : (mixMarginalMeasure n t Γ₀).real B ≤ α := by
        rw [mixMarginalMeasure_real_apply]
        have hm : Measurable fun π₀ : MixingDist ↦ (iidMarginalMeasure n t π₀).real B :=
          ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp
            (measurable_iidMarginalMeasure n t))
        have hint : Integrable (fun π₀ : MixingDist ↦ (iidMarginalMeasure n t π₀).real B)
            (Γ₀ : Measure MixingDist) :=
          Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun π₀ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_le_one)
        calc ∫ π₀ : MixingDist, (iidMarginalMeasure n t π₀).real B ∂(Γ₀ : Measure MixingDist)
            ≤ ∫ _ : MixingDist, α ∂(Γ₀ : Measure MixingDist) := by
              refine integral_mono_ae hint (integrable_const α) ?_
              filter_upwards [hΓ₀] with π₀ hπ₀
              exact hψ π₀ hπ₀
          _ = α := by simp
      have htv_diff := abs_measureReal_sub_le_probTvDist
        (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) hB
      have hsub_le : (iidMarginalMeasure n t π₁).real B - (mixMarginalMeasure n t Γ₀).real B ≤
          probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) := by
        linarith [(abs_le.mp htv_diff).1]
      have hcompl : ({x : Fin n → ℕ | ψ x = false} : Set (Fin n → ℕ)) = Bᶜ := by
        ext x; cases ψ x <;> simp [B]
      have hacc : (iidMarginalMeasure n t π₁).real {x | ψ x = false} =
          1 - (iidMarginalMeasure n t π₁).real B := by
        rw [hcompl, probReal_compl_eq_one_sub hB]
      have hlow : 1 - probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) - α ≤
          (iidMarginalMeasure n t π₁).real {x | ψ x = false} := by
        linarith
      exact hlow.trans (le_csSup (bddAbove_compositeRisk_set n t ψ D₀ ε) ⟨π₁, hε, rfl⟩)
    exact le_csInf
      ⟨compositeRisk n t (fun _ ↦ false) D₀ ε, (fun _ ↦ false), validTest_false D₀ hα, rfl⟩
      fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ hpt ψ hψ
  refine le_csInf ⟨2, two_mem_compositeCriticalSeparation_set hα hβ hD₀⟩ ?_
  intro ε hε
  change minimaxRisk n t α D₀ ε ≤ β at hε
  by_contra hlt
  push Not at hlt
  have h1 := hrisk_ge ε hlt.le
  linarith

/-- General minimax lower bound (`\label{lemma:general_lb}`, eq. 1058–1062):
if `mixMarginalMeasure n t Γ₀` and `iidMarginalMeasure n t π₁` are close in either total
variation (`< 1 - (α + β)`) or $\chi^2$-divergence (`< (1 - (α + β)) ^ 2`), then the
composite critical separation is lower-bounded by `w1DistToSet π₁ D₀`. -/
theorem general_lb {n t : ℕ} {D₀ : Set MixingDist} (hD₀ : D₀.Nonempty)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    {π₁ : MixingDist} {Γ₀ : ProbabilityMeasure MixingDist}
    (hΓ₀ : ∀ᵐ π₀ ∂(Γ₀ : Measure MixingDist), π₀ ∈ D₀)
    (hclose : probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) <
        1 - (α + β) ∨
      (chiSqDiv (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) ≠ ∞ ∧
        (chiSqDiv (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁)).toReal <
          (1 - (α + β)) ^ 2)) :
    w1DistToSet π₁ D₀ ≤ compositeCriticalSeparation n t α β D₀ := by
  rcases hclose with htv | ⟨hχfin, hχlt⟩
  · exact general_lb_of_probTvDist hD₀ hα hβ hΓ₀ htv
  · have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
    have hsqrt : Real.sqrt (chiSqDiv (mixMarginalMeasure n t Γ₀)
        (iidMarginalMeasure n t π₁)).toReal < 1 - (α + β) := by
      rw [← Real.sqrt_sq hC.le]
      exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hχlt
    have htv : probTvDist (mixMarginalMeasure n t Γ₀) (iidMarginalMeasure n t π₁) <
        1 - (α + β) :=
      (probTvDist_le_half_sqrt_chiSqDiv hχfin).trans_lt (by linarith)
    exact general_lb_of_probTvDist hD₀ hα hβ hΓ₀ htv

/-- Product-law Le Cam two-point lower bound: if
`probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) < 1 - (α + β)`, then
`w1Dist π₁ π₀ ≤ localCriticalSeparation n t α β π₀`. -/
theorem lecam_lb_prod {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {π₀ π₁ : MixingDist}
    (htv : probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) <
      1 - (α + β)) :
    w1Dist π₁ π₀ ≤ localCriticalSeparation n t α β π₀ := by
  let Γ₀ : ProbabilityMeasure MixingDist := ⟨Measure.dirac π₀, inferInstance⟩
  have hΓ₀ : ∀ᵐ π ∂(Γ₀ : Measure MixingDist), π ∈ ({π₀} : Set MixingDist) := by
    have hmeas : MeasurableSet {π : MixingDist | π ∈ ({π₀} : Set MixingDist)} :=
      measurableSet_singleton_mixingDist π₀
    exact (ae_dirac_iff hmeas).mpr (Set.mem_singleton π₀)
  have hmix : mixMarginalMeasure n t Γ₀ = iidMarginalMeasure n t π₀ := by
    rw [mixMarginalMeasure_def]
    exact Measure.dirac_bind (measurable_iidMarginalMeasure n t) π₀
  have hw : w1DistToSet π₁ ({π₀} : Set MixingDist) = w1Dist π₁ π₀ := by
    rw [w1DistToSet_def]
    have heq : {r : ℝ | ∃ q ∈ ({π₀} : Set MixingDist), r = w1Dist π₁ q} = {w1Dist π₁ π₀} := by
      ext r; simp
    rw [heq, csInf_singleton]
  have hlb := general_lb_of_probTvDist ⟨π₀, Set.mem_singleton π₀⟩ hα hβ hΓ₀
    (hmix ▸ htv)
  simpa [hw] using hlb

/-- Le Cam two-point lower bound (`\label{lemma:lecam_lb}`, line 368 / eq. 1087):
for `π₀, π₁ : MixingDist`, if
`probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) < (1 - (α + β)) / (2 * n)` (or
`n = 0` or strictly `< (1 - (α + β)) / n`, since `V(P^n, Q^n) ≤ n * V(P, Q)`), then
`w1Dist π₁ π₀ ≤ localCriticalSeparation n t α β π₀` and
`w1Dist π₁ π₀ ≤ globalCriticalSeparation n t α β`. -/
theorem lecam_lb {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    {π₀ π₁ : MixingDist}
    (htv : probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) <
      (1 - (α + β)) / (2 * n)) :
    w1Dist π₁ π₀ ≤ localCriticalSeparation n t α β π₀ ∧
      w1Dist π₁ π₀ ≤ globalCriticalSeparation n t α β := by
  have htv_prod : probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) <
      1 - (α + β) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : probTvDist (iidMarginalMeasure 0 t π₀) (iidMarginalMeasure 0 t π₁) ≤ 0 := by
        simpa using probTvDist_iidMarginalMeasure_le 0 t π₀ π₁
      have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
      linarith
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul : (n : ℝ) * probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) <
          (1 - (α + β)) / 2 := by
        have := mul_lt_mul_of_pos_left htv hn_pos
        have hrhs : (n : ℝ) * ((1 - (α + β)) / (2 * (n : ℝ))) = (1 - (α + β)) / 2 := by
          field_simp [hn_pos.ne']
        exact hrhs ▸ this
      have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
      exact (probTvDist_iidMarginalMeasure_le n t π₀ π₁).trans_lt (by linarith)
  have hloc := lecam_lb_prod hα hβ htv_prod
  exact ⟨hloc, hloc.trans (localCriticalSeparation_le_globalCriticalSeparation hα hβ hαβ π₀)⟩

end LowerBounds

end

end Papers.arxiv_2504_13977
