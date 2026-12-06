module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05526.CredalEntropy
public import Papers.arxiv_2512_05526.IHDR

import Mathlib.Data.Nat.Choose.Sum

/-!
# Credal Decision Rules, Generalized Hartley Measure, and Unknown Class Count

This module formalizes Section 4.2 (Algorithm 1, `aoas-sample.tex:526-590`, and Remark 2),
Section 4.3, Appendix D (`aoas-sample.tex:1064-1073`), and Appendix F of Caprio, Manchingal,
and Cuzzolin, *Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), under
standard Lean axioms.

## Source correspondence and main declarations

* **Section 4.2 (Algorithm 1, Remark 2, `aoas-sample.tex:526-590`)**: `CredalDecision`, `cdecIHDR`,
  `isIHDR_cdecIHDR`, `cdecDecide`, `cdecDecide_eq_*_iff`, $(1-\gamma)$-coverage
  (`cdecDecide_predict_isIHDR`, `cdecDecide_predict_coverage`), abstention when $|Y| \le |\kappa|$
  (`cdecDecide_abstain_of_card_le`), and denominator positivity
  (`tuUpperBound_pos_of_pos_singleton`, `tuUpperBound_predictive_pos`,
  `aleatoric_div_tuUpperBound_ge_half_iff`).
* **Section 4.3 (`aoas-sample.tex:643-645`)**: `IsLeastImplausibleClass`,
  `leastImplausibleClasses`, `leastImplausibleClasses_nonempty`,
  `isLeastImplausibleClass_predictiveCredalSet_iff`, `cdecSingleDecide`,
  `cdecSingleDecide_some_spec`, `cdecSingleDecide_eq_none_iff`.
* **Appendix D (`aoas-sample.tex:1064-1073`)**: `mobiusInverse`,
  `sum_powerset_mobiusInverse`, `generalizedHartley`, `generalizedHartley_eq_sum_two_le`,
  `mobiusInverse_singleton_measure`, `generalizedHartley_singleton_eq_zero`,
  `generalizedHartley_boolDiracCredal`, `totalUncertainty_eq_gh_decomp`.
* **Appendix F (`aoas-sample.tex:1104-1125`)**: `extendedUniformPrior`, `extendedPosteriorParams`,
  `unknownKPredictiveSimplex`, `unknownKPredictiveMeasure`, `unknownKPredictiveCredalSet`,
  `unknownKPredictiveCredalSet_isFGCS`, `ncard_extremeMeasures_unknownKPredictiveCredalSet_le`,
  `upperProb_unknownKPredictiveCredalSet_singleton_eq_sup'`,
  `forall_mem_unknownK_singleton_le_iff*`, `upperProb_unknownK_singleton_le_iff_extreme`.

## Formalization Notes

None. (In `aoas-sample.tex:1122`, `\max_j` is a minor subscript slip where the maximum runs over
extreme elements `(m, s)` for each fixed class `j`; formalized in
`upperProb_unknownKPredictiveCredalSet_singleton_eq_sup'`.)
-/

public section

noncomputable section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section CDECAlgorithm

/-- Output of Credal Deep Evidential Classification (CDEC): abstain for excess aleatoric
uncertainty, abstain for excess epistemic uncertainty, or predict a $(1-\gamma)$-IHDR
`R : Finset Y`. -/
inductive CredalDecision (Y : Type*)
  /-- Abstain from producing an IHDR due to excess aleatoric uncertainty. -/
  | abstainAU
  /-- Abstain from producing an IHDR due to excess epistemic uncertainty. -/
  | abstainEU
  /-- Predict the $(1-\gamma)$-IHDR region `R`. -/
  | predict (R : Finset Y)

/-- When `0 < uTU`, `au / uTU ≥ 1 / 2` is equivalent to `2 * au ≥ uTU`. -/
theorem aleatoric_div_tuUpperBound_ge_half_iff {au uTU : ℝ} (huTU : 0 < uTU) :
    au / uTU ≥ 1 / 2 ↔ 2 * au ≥ uTU := by
  rw [ge_iff_le, ge_iff_le, le_div_iff₀ huTU]
  constructor <;> intro h <;> linarith

section CDECFunctions

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Canonical $(1-\gamma)$-IHDR selector for a nonempty finite-space credal set `𝓟` of
probability measures when `0 ≤ γ`. -/
noncomputable def cdecIHDR (𝓟 : Set (Measure Y)) (γ : ℝ) (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (hγ : 0 ≤ γ) : Finset Y :=
  (exists_isIHDR hne hprob hγ).choose

/-- `cdecIHDR 𝓟 γ hne hprob hγ` is a $(1-\gamma)$-IHDR of `𝓟`. -/
lemma isIHDR_cdecIHDR {𝓟 : Set (Measure Y)} {γ : ℝ} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (hγ : 0 ≤ γ) :
    IsIHDR 𝓟 γ (cdecIHDR 𝓟 γ hne hprob hγ) :=
  (exists_isIHDR hne hprob hγ).choose_spec

/-- Credal Deep Evidential Classification (CDEC) decision rule: returns `.predict (cdecIHDR ...)`
if $\log_2 |Y| - u[\mathrm{TU}(\mathcal{P})] \ge \varepsilon$, else `.abstainAU` if
$\mathrm{AU}(\mathcal{P}) / u[\mathrm{TU}(\mathcal{P})] \ge 1/2$, else `.abstainEU`. -/
noncomputable def cdecDecide {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y)) (P_ex : κ → Measure Y)
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (ε γ : ℝ) (hγ : 0 ≤ γ) :
    CredalDecision Y :=
  let uTU := tuUpperBound P_ex
  let au := aleatoricUncertainty 𝓟
  if Real.logb 2 (Fintype.card Y) - uTU ≥ ε then .predict (cdecIHDR 𝓟 γ hne hprob hγ)
  else if au / uTU ≥ 1 / 2 then .abstainAU
  else .abstainEU

/-- Definitional unfolding of `cdecDecide`. -/
lemma cdecDecide_def {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y)) (P_ex : κ → Measure Y)
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (ε γ : ℝ) (hγ : 0 ≤ γ) :
    cdecDecide 𝓟 P_ex hne hprob ε γ hγ =
      if Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex ≥ ε then
        .predict (cdecIHDR 𝓟 γ hne hprob hγ)
      else if aleatoricUncertainty 𝓟 / tuUpperBound P_ex ≥ 1 / 2 then .abstainAU
      else .abstainEU := by rfl

/-- Characterization of when `cdecDecide` returns `.predict R`. -/
theorem cdecDecide_eq_predict_iff {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y))
    (P_ex : κ → Measure Y) (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (ε γ : ℝ) (hγ : 0 ≤ γ) (R : Finset Y) :
    cdecDecide 𝓟 P_ex hne hprob ε γ hγ = .predict R ↔
      Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex ≥ ε ∧
        R = cdecIHDR 𝓟 γ hne hprob hγ := by
  rw [cdecDecide_def]; split_ifs with h1 h2 <;> simp [h1, eq_comm]

/-- Characterization of when `cdecDecide` returns `.abstainAU`. -/
theorem cdecDecide_eq_abstainAU_iff {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y))
    (P_ex : κ → Measure Y) (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (ε γ : ℝ) (hγ : 0 ≤ γ) :
    cdecDecide 𝓟 P_ex hne hprob ε γ hγ = .abstainAU ↔
      Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex < ε ∧
        aleatoricUncertainty 𝓟 / tuUpperBound P_ex ≥ 1 / 2 := by
  rw [cdecDecide_def]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h1 (not_le.mpr h.1)⟩
  · exact ⟨fun _ ↦ ⟨not_le.mp h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.2 h2⟩

/-- Characterization of when `cdecDecide` returns `.abstainEU`. -/
theorem cdecDecide_eq_abstainEU_iff {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y))
    (P_ex : κ → Measure Y) (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (ε γ : ℝ) (hγ : 0 ≤ γ) :
    cdecDecide 𝓟 P_ex hne hprob ε γ hγ = .abstainEU ↔
      Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex < ε ∧
        aleatoricUncertainty 𝓟 / tuUpperBound P_ex < 1 / 2 := by
  rw [cdecDecide_def]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h1 (not_le.mpr h.1)⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h2 (not_le.mpr h.2)⟩
  · exact ⟨fun _ ↦ ⟨not_le.mp h1, not_le.mp h2⟩, fun _ ↦ rfl⟩

/-- Whenever `cdecDecide` returns `.predict R`, `R` is a $(1-\gamma)$-IHDR of `𝓟`. -/
theorem cdecDecide_predict_isIHDR {κ : Type*} [Fintype κ] {𝓟 : Set (Measure Y)}
    {P_ex : κ → Measure Y} {hne : 𝓟.Nonempty} {hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P}
    {ε γ : ℝ} {hγ : 0 ≤ γ} {R : Finset Y}
    (hpred : cdecDecide 𝓟 P_ex hne hprob ε γ hγ = .predict R) : IsIHDR 𝓟 γ R := by
  rw [((cdecDecide_eq_predict_iff 𝓟 P_ex hne hprob ε γ hγ R).mp hpred).2]
  exact isIHDR_cdecIHDR hne hprob hγ

/-- Whenever `cdecDecide` returns `.predict R`, every `P ∈ 𝓟` gives `1 - γ ≤ P.real R`. -/
theorem cdecDecide_predict_coverage {κ : Type*} [Fintype κ] {𝓟 : Set (Measure Y)}
    {P_ex : κ → Measure Y} {hne : 𝓟.Nonempty} {hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P}
    {ε γ : ℝ} {hγ : 0 ≤ γ} {R : Finset Y}
    (hpred : cdecDecide 𝓟 P_ex hne hprob ε γ hγ = .predict R) {P : Measure Y} (hP : P ∈ 𝓟) :
    1 - γ ≤ P.real (R : Set Y) :=
  isIHDR_coverage (cdecDecide_predict_isIHDR hpred) hP

/-- If `|Y| ≤ |κ|` and `ε > 0`, then `tuUpperBound P_ex ≥ log₂ |Y|`, so `cdecDecide` always
abstains and never returns `.predict R`. -/
theorem cdecDecide_abstain_of_card_le [Nonempty Y] {κ : Type*} [Fintype κ] [Nonempty κ]
    (𝓟 : Set (Measure Y)) (P_ex : κ → Measure Y) (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {ε : ℝ} (hε : 0 < ε) (γ : ℝ) (hγ : 0 ≤ γ)
    (hP_ex : ∀ s, IsProbabilityMeasure (P_ex s)) (hle : Fintype.card Y ≤ Fintype.card κ)
    (R : Finset Y) : cdecDecide 𝓟 P_ex hne hprob ε γ hγ ≠ .predict R := by
  intro hpred
  have hcond := ((cdecDecide_eq_predict_iff 𝓟 P_ex hne hprob ε γ hγ R).mp hpred).1
  have hlog := logb_card_le_tuUpperBound_of_card_le P_ex hP_ex hle
  linarith

/-- Whenever `2 ≤ |Y|` and every `P_ex s` assigns positive probability to every singleton `{j}`,
`0 < tuUpperBound P_ex`, ensuring a strictly positive denominator in `AU / u[TU]`. -/
theorem tuUpperBound_pos_of_pos_singleton [MeasurableSingletonClass Y] {κ : Type*} [Fintype κ]
    [Nonempty κ] (hcard : 2 ≤ Fintype.card Y) (P_ex : κ → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) (hpos : ∀ s j, 0 < (P_ex s).real {j}) :
    0 < tuUpperBound P_ex := by
  classical
  let s₀ : κ := Classical.arbitrary κ; have _ : IsProbabilityMeasure (P_ex s₀) := hP s₀
  obtain ⟨j₁, _, j₂, _, hne⟩ :=
    Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Y).card)
  have hsum1 : ∑ j : Y, (P_ex s₀).real {j} = 1 := by simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)] at hsum1
  have hj2_le : (P_ex s₀).real {j₂} ≤ ∑ j ∈ Finset.univ.erase j₁, (P_ex s₀).real {j} :=
    Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)
  have hj1_lt : (P_ex s₀).real {j₁} < 1 := by linarith [hpos s₀ j₂]
  have hle1 : ∀ j : Y, (P_ex s₀).real {j} ≤ 1 := fun j ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hent_pos : 0 < shannonEntropyBase2 (P_ex s₀) := by
    rw [shannonEntropyBase2_eq_neg_sum_mul_logb, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
    · rw [Real.logb]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos s₀ j).le
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hpos s₀ j).le (hle1 j)) hlog2.le))
    · rw [Real.logb]; exact neg_pos.mpr (mul_neg_of_pos_of_neg (hpos s₀ j₁)
        (div_neg_of_neg_of_pos (Real.log_neg (hpos s₀ j₁) hj1_lt) hlog2))
  have hsup_pos : 0 < supConvexEntropy P_ex := by
    rw [supConvexEntropy_eq_sup']
    exact hent_pos.trans_le (Finset.le_sup' (fun s ↦ shannonEntropyBase2 (P_ex s))
      (Finset.mem_univ s₀))
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card κ) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2.le
  rw [tuUpperBound_def]; linarith

/-- On `nfPredictiveMeasure hn (hq s)`, `nfPredictiveSimplex_pos` guarantees `0 < tuUpperBound`
whenever `2 ≤ |Y|`. -/
theorem tuUpperBound_predictive_pos [Nonempty Y] [MeasurableSingletonClass Y] {ι : Type*}
    [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card Y) (n : Y → ℝ) (q : ι → Y → ℝ)
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    0 < tuUpperBound (fun s ↦ nfPredictiveMeasure hn (hq s)) := by
  refine tuUpperBound_pos_of_pos_singleton hcard _ (fun s ↦ by
    rw [nfPredictiveMeasure_def]; infer_instance) fun s j ↦ ?_
  rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton]
  exact nfPredictiveSimplex_pos hn (hq s) j

/-- On any finite enumeration `P_ex` of `ex 𝓟_pred`, `0 < tuUpperBound P_ex` when `2 ≤ |Y|`. -/
theorem tuUpperBound_extreme_predictive_pos [Nonempty Y] [MeasurableSingletonClass Y]
    {ι κ : Type*} [Fintype κ] [Nonempty κ] (hcard : 2 ≤ Fintype.card Y) (n : Y → ℝ)
    (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) {P_ex : κ → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures (predictiveCredalSet n q hn hq)) :
    0 < tuUpperBound P_ex := by
  have hmem : ∀ s, ∃ t : ι, P_ex s = nfPredictiveMeasure hn (hq t) := fun s ↦ by
    obtain ⟨t, ht⟩ := Set.mem_range.mp (extremeMeasures_predictiveCredalSet_subset n q hn hq
      (h_range ▸ Set.mem_range_self s))
    exact ⟨t, ht.symm⟩
  refine tuUpperBound_pos_of_pos_singleton hcard P_ex
    (fun s ↦ by obtain ⟨t, ht⟩ := hmem s; rw [ht, nfPredictiveMeasure_def]; infer_instance)
    (fun s j ↦ by
      obtain ⟨t, ht⟩ := hmem s
      rw [ht, nfPredictiveMeasure_def, categoricalMeasure_real_singleton]
      exact nfPredictiveSimplex_pos hn (hq t) j)

end CDECFunctions

end CDECAlgorithm

section LeastImplausibleSingleClass

variable {Y : Type*} [MeasurableSpace Y]

/-- A class `j : Y` is **least implausible** for `𝓟` if it maximizes `lowerProb 𝓟 {j}` across
all classes `y : Y`. -/
def IsLeastImplausibleClass (𝓟 : Set (Measure Y)) (j : Y) : Prop :=
  ∀ y : Y, lowerProb 𝓟 {y} ≤ lowerProb 𝓟 {j}

/-- Definitional unfolding of `IsLeastImplausibleClass`. -/
lemma isLeastImplausibleClass_def (𝓟 : Set (Measure Y)) (j : Y) :
    IsLeastImplausibleClass 𝓟 j = (∀ y : Y, lowerProb 𝓟 {y} ≤ lowerProb 𝓟 {j}) := by rfl

/-- Characterization of `IsLeastImplausibleClass`. -/
lemma isLeastImplausibleClass_iff {𝓟 : Set (Measure Y)} {j : Y} :
    IsLeastImplausibleClass 𝓟 j ↔ ∀ y : Y, lowerProb 𝓟 {y} ≤ lowerProb 𝓟 {j} := by rfl

/-- The finite set $\arg\max_{j \in Y} \underline{P}(\{j\})$ of least-implausible classes. -/
def leastImplausibleClasses [Fintype Y] (𝓟 : Set (Measure Y)) : Finset Y :=
  @Finset.filter Y (IsLeastImplausibleClass 𝓟) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `leastImplausibleClasses`. -/
lemma leastImplausibleClasses_def [Fintype Y] (𝓟 : Set (Measure Y)) :
    leastImplausibleClasses 𝓟 =
      @Finset.filter Y (IsLeastImplausibleClass 𝓟) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `leastImplausibleClasses`. -/
@[simp, grind =] lemma mem_leastImplausibleClasses_iff [Fintype Y] {𝓟 : Set (Measure Y)}
    {j : Y} : j ∈ leastImplausibleClasses 𝓟 ↔ IsLeastImplausibleClass 𝓟 j := by
  rw [leastImplausibleClasses_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩

/-- On any nonempty finite class set `Y`, at least one least-implausible class exists. -/
theorem leastImplausibleClasses_nonempty [Fintype Y] [Nonempty Y] (𝓟 : Set (Measure Y)) :
    (leastImplausibleClasses 𝓟).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun y : Y ↦ lowerProb 𝓟 {y})
    Finset.univ_nonempty
  exact ⟨j, mem_leastImplausibleClasses_iff.mpr fun y ↦ hj y (Finset.mem_univ y)⟩

private lemma lowerProb_range_eq_inf' {κ : Type*} [Fintype κ] [Nonempty κ] (P_ex : κ → Measure Y)
    (A : Set Y) :
    lowerProb (Set.range P_ex) A =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ (P_ex s).real A := by
  rw [lowerProb_apply]
  refine le_antisymm ?_ (le_csInf ((Set.range_nonempty P_ex).image _) ?_)
  · rw [Finset.le_inf'_iff]; intro s _
    exact csInf_le (bddBelow_image_measureReal _ _) ⟨P_ex s, ⟨s, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Finset.inf'_le (fun s ↦ (P_ex s).real A) (Finset.mem_univ s)

/-- On `predictiveCredalSet n q hn hq`, `j` is least implausible iff it maximizes
$\min_s P_s^{\mathrm{ex}}(\{j\})$ across any finite enumeration `P_ex` of `ex 𝓟_pred`. -/
theorem isLeastImplausibleClass_predictiveCredalSet_iff [Fintype Y] [Nonempty Y]
    [MeasurableSingletonClass Y] {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {P_ex : κ → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures (predictiveCredalSet n q hn hq)) (j : Y) :
    IsLeastImplausibleClass (predictiveCredalSet n q hn hq) j ↔
      ∀ y : Y,
        (Finset.univ.inf' Finset.univ_nonempty fun s ↦ (P_ex s).real {y}) ≤
          (Finset.univ.inf' Finset.univ_nonempty fun s ↦ (P_ex s).real {j}) := by
  have hfgcs := predictiveCredalSet_isFGCS n q hn hq
  have hne : (predictiveCredalSet n q hn hq).Nonempty :=
    let ⟨P, hP⟩ := extremeMeasures_predictiveCredalSet_nonempty n q hn hq
    ⟨P, extremeMeasures_subset _ hP⟩
  have hlow : ∀ y : Y, lowerProb (predictiveCredalSet n q hn hq) {y} =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ (P_ex s).real {y} := fun y ↦ by
    rw [lowerProb_eq_lowerProb_extremeMeasures hfgcs hne {y}, ← h_range]
    exact lowerProb_range_eq_inf' P_ex {y}
  simp only [isLeastImplausibleClass_iff, hlow]

/-- Single-class CDEC decision rule: returns `some j*` with `j* ∈ leastImplausibleClasses 𝓟` when
$\log_2 |Y| - u[\mathrm{TU}(\mathcal{P})] \ge \varepsilon$, and `none` otherwise. -/
noncomputable def cdecSingleDecide [Fintype Y] [Nonempty Y] {κ : Type*} [Fintype κ]
    (𝓟 : Set (Measure Y)) (P_ex : κ → Measure Y) (ε : ℝ) : Option Y :=
  if Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex ≥ ε then
    some (leastImplausibleClasses_nonempty 𝓟).choose
  else none

/-- Definitional unfolding of `cdecSingleDecide`. -/
lemma cdecSingleDecide_def [Fintype Y] [Nonempty Y] {κ : Type*} [Fintype κ] (𝓟 : Set (Measure Y))
    (P_ex : κ → Measure Y) (ε : ℝ) :
    cdecSingleDecide 𝓟 P_ex ε =
      if Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex ≥ ε then
        some (leastImplausibleClasses_nonempty 𝓟).choose
      else none := by rfl

/-- Soundness of `cdecSingleDecide`: `some j` implies the threshold passes and `j` is least
implausible for `𝓟`. -/
theorem cdecSingleDecide_some_spec [Fintype Y] [Nonempty Y] {κ : Type*} [Fintype κ]
    {𝓟 : Set (Measure Y)} {P_ex : κ → Measure Y} {ε : ℝ} {j : Y}
    (hj : cdecSingleDecide 𝓟 P_ex ε = some j) :
    Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex ≥ ε ∧ IsLeastImplausibleClass 𝓟 j := by
  rw [cdecSingleDecide_def] at hj; split_ifs at hj with hcond; cases hj
  exact ⟨hcond, mem_leastImplausibleClasses_iff.mp
    (leastImplausibleClasses_nonempty 𝓟).choose_spec⟩

/-- Characterization of when `cdecSingleDecide 𝓟 P_ex ε = none`. -/
theorem cdecSingleDecide_eq_none_iff [Fintype Y] [Nonempty Y] {κ : Type*} [Fintype κ]
    (𝓟 : Set (Measure Y)) (P_ex : κ → Measure Y) (ε : ℝ) :
    cdecSingleDecide 𝓟 P_ex ε = none ↔
      Real.logb 2 (Fintype.card Y) - tuUpperBound P_ex < ε := by
  rw [cdecSingleDecide_def]; split_ifs with hcond
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd hcond (not_le.mpr h)⟩
  · exact ⟨fun _ ↦ not_le.mp hcond, fun _ ↦ rfl⟩

end LeastImplausibleSingleClass

section GeneralizedHartley

variable {Y : Type*}

/-- Möbius inverse $m_v(A) = \sum_{B \subseteq A} (-1)^{|A \setminus B|} v(B)$ of `v`. -/
def mobiusInverse [DecidableEq Y] (v : Finset Y → ℝ) (A : Finset Y) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * v B

/-- Definitional unfolding of `mobiusInverse`. -/
lemma mobiusInverse_def [DecidableEq Y] (v : Finset Y → ℝ) (A : Finset Y) :
    mobiusInverse v A = ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * v B := by rfl

private lemma sum_powerset_neg_one_pow_real [DecidableEq Y] (S : Finset Y) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card) = if S = ∅ then 1 else 0 := by
  have hr := congrArg (Int.cast (R := ℝ)) (Finset.sum_powerset_neg_one_pow_card (x := S))
  push_cast at hr
  split_ifs at hr ⊢ <;> simpa using hr

/-- **Möbius inversion theorem on the Boolean lattice**: summing the Möbius inverse over
`A.powerset` recovers `v A`. -/
theorem sum_powerset_mobiusInverse [DecidableEq Y] (v : Finset Y → ℝ) (A : Finset Y) :
    ∑ B ∈ A.powerset, mobiusInverse v B = v A := by
  simp_rw [mobiusInverse_def]
  have h1 : ∀ B ∈ A.powerset, ∑ C ∈ B.powerset, (-1 : ℝ) ^ (B \ C).card * v C =
      ∑ C ∈ A.powerset, if C ⊆ B then (-1 : ℝ) ^ (B \ C).card * v C else 0 := fun B hB ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext C; simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hCB ↦ ⟨hCB.trans (Finset.mem_powerset.mp hB), hCB⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ C ∈ A.powerset,
      (∑ B ∈ A.powerset.filter (C ⊆ ·), (-1 : ℝ) ^ (B \ C).card) =
        if C = A then 1 else 0 := fun C hC ↦ by
    have hCA : C ⊆ A := Finset.mem_powerset.mp hC
    have hbij : ∑ B ∈ A.powerset.filter (C ⊆ ·), (-1 : ℝ) ^ (B \ C).card =
        ∑ D ∈ (A \ C).powerset, (-1 : ℝ) ^ D.card := by
      refine (Finset.sum_bij (fun D _ ↦ C ∪ D) ?_ ?_ ?_ ?_).symm
      · intro D hD; rw [Finset.mem_powerset, Finset.subset_sdiff] at hD
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hCA hD.1),
          Finset.subset_union_left⟩
      · intro D₁ hD₁ D₂ hD₂ heq; rw [Finset.mem_powerset, Finset.subset_sdiff] at hD₁ hD₂
        rw [← Finset.union_sdiff_cancel_left hD₁.2.symm,
          ← Finset.union_sdiff_cancel_left hD₂.2.symm, heq]
      · intro B hB; rw [Finset.mem_filter, Finset.mem_powerset] at hB
        exact ⟨B \ C, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hB.1 le_rfl),
          Finset.union_sdiff_of_subset hB.2⟩
      · intro D hD; rw [Finset.mem_powerset, Finset.subset_sdiff] at hD
        rw [Finset.union_sdiff_cancel_left hD.2.symm]
    rw [hbij, sum_powerset_neg_one_pow_real]
    have heq_iff : A \ C = ∅ ↔ C = A := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hAC ↦ Finset.Subset.antisymm hCA hAC, fun h ↦ h ▸ le_rfl⟩
    by_cases hCA_eq : C = A
    · subst hCA_eq; simp
    · simp [mt heq_iff.mp hCA_eq, hCA_eq]
  have hterm : ∑ C ∈ A.powerset, ∑ B ∈ A.powerset,
      (if C ⊆ B then (-1 : ℝ) ^ (B \ C).card * v C else 0) =
        ∑ C ∈ A.powerset, (if C = A then 1 else 0) * v C :=
    Finset.sum_congr rfl fun C hC ↦ by
      have hs : ∑ B ∈ A.powerset, (if C ⊆ B then (-1 : ℝ) ^ (B \ C).card * v C else 0) =
          (∑ B ∈ A.powerset.filter (C ⊆ ·), (-1 : ℝ) ^ (B \ C).card) * v C := by
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hs, hinner C hC]
  rw [hterm]; simp

/-- **Generalized Hartley measure**:
$GH(\mathcal{P}) := \sum_{A \in 2^Y} \log_2 |A| \sum_{B \in 2^A} (-1)^{|A \setminus B|}
\underline{P}(B)$. -/
def generalizedHartley [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] (𝓟 : Set (Measure Y)) :
    ℝ :=
  ∑ A : Finset Y, Real.logb 2 (A.card : ℝ) * mobiusInverse (fun B ↦ lowerProb 𝓟 (B : Set Y)) A

/-- Definitional unfolding of `generalizedHartley`. -/
lemma generalizedHartley_def [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    (𝓟 : Set (Measure Y)) :
    generalizedHartley 𝓟 =
      ∑ A : Finset Y,
        Real.logb 2 (A.card : ℝ) * mobiusInverse (fun B ↦ lowerProb 𝓟 (B : Set Y)) A := by rfl

/-- Since `log₂ 0 = 0` and `log₂ 1 = 0`, `generalizedHartley 𝓟` reduces to `2 ≤ A.card`. -/
lemma generalizedHartley_eq_sum_two_le [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    (𝓟 : Set (Measure Y)) :
    generalizedHartley 𝓟 =
      ∑ A ∈ Finset.univ.filter (fun A : Finset Y ↦ 2 ≤ A.card),
        Real.logb 2 (A.card : ℝ) * mobiusInverse (fun B ↦ lowerProb 𝓟 (B : Set Y)) A := by
  rw [generalizedHartley_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  split_ifs with hA
  · rfl
  · rcases (by omega : A.card = 0 ∨ A.card = 1) with h0 | h0 <;> simp [h0]

/-- On a singleton credal set `{P}`, the Möbius inverse of `B ↦ lowerProb {P} B` equals
`P.real A` when `A.card = 1` and `0` otherwise. -/
theorem mobiusInverse_singleton_measure [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] (A : Finset Y) :
    mobiusInverse (fun B ↦ lowerProb {P} (B : Set Y)) A =
      if A.card = 1 then P.real (A : Set Y) else 0 := by
  rw [mobiusInverse_def]; simp_rw [lowerProb_singleton]
  have hmeas : ∀ B : Finset Y, P.real (B : Set Y) = ∑ x ∈ B, P.real {x} := fun B ↦ by simp
  simp_rw [hmeas]
  have h1 : ∀ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * ∑ x ∈ B, P.real {x} =
      ∑ x ∈ A, if x ∈ B then (-1 : ℝ) ^ (A \ B).card * P.real {x} else 0 := fun B hB ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨Finset.mem_powerset.mp hB hx, hx⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ x ∈ A,
      (∑ B ∈ A.powerset.filter (x ∈ ·), (-1 : ℝ) ^ (A \ B).card) =
        if A.card = 1 then 1 else 0 := fun x hx ↦ by
    have hbij : ∑ B ∈ A.powerset.filter (x ∈ ·), (-1 : ℝ) ^ (A \ B).card =
        ∑ D ∈ (A.erase x).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun B _ ↦ A \ B) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro B hB; rw [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [Finset.mem_powerset, Finset.subset_erase]
        exact ⟨Finset.sdiff_subset, fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hB.2⟩
      · intro B₁ hB₁ B₂ hB₂ heq; rw [Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
        rw [← Finset.sdiff_sdiff_eq_self hB₁.1, ← Finset.sdiff_sdiff_eq_self hB₂.1, heq]
      · intro D hD; rw [Finset.mem_powerset, Finset.subset_erase] at hD
        exact ⟨A \ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.mem_sdiff.mpr ⟨hx, hD.2⟩⟩, Finset.sdiff_sdiff_eq_self hD.1⟩
    rw [hbij, sum_powerset_neg_one_pow_real]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
    have herase : A.erase x = ∅ ↔ A.card = 1 := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hx]; omega
    simp [herase]
  have hterm : ∀ x ∈ A, ∑ B ∈ A.powerset,
      (if x ∈ B then (-1 : ℝ) ^ (A \ B).card * P.real {x} else 0) =
        (if A.card = 1 then (1 : ℝ) else 0) * P.real {x} := fun x hx ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_mul, hinner x hx]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcard
  · simp [← hmeas A]
  · simp

/-- The generalized Hartley measure of a singleton credal set `{P}` vanishes identically. -/
theorem generalizedHartley_singleton_eq_zero [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] :
    generalizedHartley ({P} : Set (Measure Y)) = 0 := by
  rw [generalizedHartley_eq_sum_two_le]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  have h2 : 2 ≤ A.card := (Finset.mem_filter.mp hA).2
  rw [mobiusInverse_singleton_measure P A, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

/-- On `boolDiracCredal = {Measure.dirac false, Measure.dirac true}`, `generalizedHartley`
attains `1`. -/
theorem generalizedHartley_boolDiracCredal : generalizedHartley boolDiracCredal = 1 := by
  rw [generalizedHartley_eq_sum_two_le]
  have hfilt : (Finset.univ.filter fun A : Finset Bool ↦ 2 ≤ A.card) = {Finset.univ} := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h2 ↦ Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A)
      (by simpa using h2)), by rintro rfl; decide⟩
  have hcard2 : (Finset.univ : Finset Bool).card = 2 := by decide
  have hpow : (Finset.univ : Finset Bool).powerset = {∅, {false}, {true}, Finset.univ} := by
    decide
  have hlow_false : lowerProb boolDiracCredal ({false} : Set Bool) = 0 := by
    refine le_antisymm ?_ (lowerProb_nonneg boolDiracCredal _)
    have hle := lowerProb_le_of_mem (𝓟 := boolDiracCredal) (P := Measure.dirac true)
      (mem_boolDiracCredal_iff.mpr (Or.inr rfl)) ({false} : Set Bool)
    have h0 : (Measure.dirac true).real ({false} : Set Bool) = 0 := by simp [Measure.real]
    linarith
  have hlow_univ : lowerProb boolDiracCredal ((Finset.univ : Finset Bool) : Set Bool) = 1 := by
    rw [Finset.coe_univ]
    exact lowerProb_univ nonempty_boolDiracCredal
      fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP
  have h0 : lowerProb boolDiracCredal ((∅ : Finset Bool) : Set Bool) = 0 := by
    rw [Finset.coe_empty, lowerProb_empty]
  have hf : lowerProb boolDiracCredal (({false} : Finset Bool) : Set Bool) = 0 := by
    rw [Finset.coe_singleton]; exact hlow_false
  have ht : lowerProb boolDiracCredal (({true} : Finset Bool) : Set Bool) = 0 := by
    rw [Finset.coe_singleton]; exact lowerProb_boolDiracCredal_singleton_true
  rw [hfilt, Finset.sum_singleton, hcard2, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
    one_mul, mobiusInverse_def, hpow, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, hf, ht, hlow_univ, Finset.sdiff_self, Finset.card_empty]
  norm_num

/-- Additive decomposition of total uncertainty via the generalized Hartley measure:
$\mathrm{TU}(\mathcal{P}) = [\overline{H}(\mathcal{P}) - GH(\mathcal{P})] + GH(\mathcal{P})$. -/
theorem totalUncertainty_eq_gh_decomp [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    (𝓟 : Set (Measure Y)) :
    totalUncertainty 𝓟 = (upperEntropy 𝓟 - generalizedHartley 𝓟) + generalizedHartley 𝓟 := by
  rw [totalUncertainty_def]; ring

end GeneralizedHartley

section UnknownClassCount

section UnknownKHelpers

variable {Y : Type*} [MeasurableSpace Y]

private lemma upperProb_range_eq_sup' {κ : Type*} [Fintype κ] [Nonempty κ] (P_ex : κ → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) (A : Set Y) :
    upperProb (Set.range P_ex) A =
      Finset.univ.sup' Finset.univ_nonempty fun s ↦ (P_ex s).real A := by
  rw [upperProb_apply]
  refine le_antisymm (csSup_le ((Set.range_nonempty P_ex).image _) ?_) ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Finset.le_sup' (fun s ↦ (P_ex s).real A) (Finset.mem_univ s)
  · rw [Finset.sup'_le_iff]; intro s _
    exact le_csSup (bddAbove_image_measureReal (by rintro _ ⟨t, rfl⟩; exact hP t) A)
      ⟨P_ex s, ⟨s, rfl⟩, rfl⟩

private lemma forall_mem_le_iff_upperProb_le {𝓟 : Set (Measure Y)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (A : Set Y) (ε : ℝ) :
    (∀ P ∈ 𝓟, P.real A ≤ ε) ↔ upperProb 𝓟 A ≤ ε := by
  refine ⟨fun hle ↦ ?_, fun hup P hP ↦ (le_upperProb_of_mem hprob hP A).trans hup⟩
  rw [upperProb_apply]
  exact csSup_le (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hle P hP)

end UnknownKHelpers

section UnknownKDefs

variable {Y : Type*} [DecidableEq Y]

/-- Zero-padded uniform Dirichlet prior $\hat{\mathbf{1}}_S$ supported on `S : Finset Y`. -/
def extendedUniformPrior (S : Finset Y) (j : Y) : ℝ := if j ∈ S then 1 else 0

/-- Definitional unfolding of `extendedUniformPrior`. -/
lemma extendedUniformPrior_def (S : Finset Y) :
    extendedUniformPrior S = fun j ↦ if j ∈ S then 1 else 0 := by rfl

/-- Pointwise evaluation of `extendedUniformPrior`. -/
@[simp, grind =] lemma extendedUniformPrior_apply (S : Finset Y) (j : Y) :
    extendedUniformPrior S j = if j ∈ S then 1 else 0 := by rfl

/-- `extendedUniformPrior` is nonnegative everywhere. -/
lemma extendedUniformPrior_nonneg (S : Finset Y) (j : Y) : 0 ≤ extendedUniformPrior S j := by
  rw [extendedUniformPrior_apply]; split_ifs <;> norm_num

/-- Posterior Dirichlet parameters $\hat{\mathbf{1}}_S + c$ for unknown class counts. -/
def extendedPosteriorParams (S : Finset Y) (c : Y → ℝ) (j : Y) : ℝ :=
  extendedUniformPrior S j + c j

/-- Definitional unfolding of `extendedPosteriorParams`. -/
lemma extendedPosteriorParams_def (S : Finset Y) (c : Y → ℝ) :
    extendedPosteriorParams S c = fun j ↦ extendedUniformPrior S j + c j := by rfl

/-- Pointwise evaluation of `extendedPosteriorParams`. -/
@[simp, grind =] lemma extendedPosteriorParams_apply (S : Finset Y) (c : Y → ℝ) (j : Y) :
    extendedPosteriorParams S c j = extendedUniformPrior S j + c j := by rfl

/-- `extendedPosteriorParams S c j` is nonnegative whenever `c ≥ 0`. -/
lemma extendedPosteriorParams_nonneg (S : Finset Y) {c : Y → ℝ} (hc : ∀ j, 0 ≤ c j) (j : Y) :
    0 ≤ extendedPosteriorParams S c j :=
  add_nonneg (extendedUniformPrior_nonneg S j) (hc j)

/-- Whenever `S` is nonempty and `c ≥ 0`, $\sum_l (\hat{\mathbf{1}}_{S,l} + c_l) > 0$. -/
lemma sum_extendedPosteriorParams_pos [Fintype Y] {S : Finset Y} (hS : S.Nonempty) {c : Y → ℝ}
    (hc : ∀ j, 0 ≤ c j) : 0 < ∑ l : Y, extendedPosteriorParams S c l := by
  obtain ⟨j₀, hj₀⟩ := hS
  have h1 : (1 : ℝ) ≤ extendedPosteriorParams S c j₀ := by
    simp [extendedPosteriorParams_apply, extendedUniformPrior_apply, hj₀, hc j₀]
  have hle : extendedPosteriorParams S c j₀ ≤ ∑ l : Y, extendedPosteriorParams S c l :=
    Finset.single_le_sum (fun l _ ↦ extendedPosteriorParams_nonneg S hc l) (Finset.mem_univ j₀)
  linarith

/-- Posterior predictive categorical probability vector $\hat{\pi}^{m,s}$ supported on an active
subset `S : Finset Y`. -/
def unknownKPredictiveSimplex [Fintype Y] {S : Finset Y} (hS : S.Nonempty) (c : Y → ℝ)
    (hc : ∀ j, 0 ≤ c j) : StdSimplex ℝ≥0 Y where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    NNReal.mk (extendedPosteriorParams S c j / ∑ l, extendedPosteriorParams S c l)
      (div_nonneg (extendedPosteriorParams_nonneg S hc j)
        (sum_extendedPosteriorParams_pos hS hc).le)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    simp only [NNReal.coe_mk, ← Finset.sum_div]
    exact div_self (sum_extendedPosteriorParams_pos hS hc).ne'

/-- Pointwise coordinate of `unknownKPredictiveSimplex`. -/
@[simp] lemma unknownKPredictiveSimplex_weights [Fintype Y] {S : Finset Y} (hS : S.Nonempty)
    (c : Y → ℝ) (hc : ∀ j, 0 ≤ c j) (j : Y) :
    ((unknownKPredictiveSimplex hS c hc).weights j : ℝ) =
      ((if j ∈ S then (1 : ℝ) else 0) + c j) /
        ∑ l : Y, ((if l ∈ S then (1 : ℝ) else 0) + c l) := by rfl

end UnknownKDefs

section UnknownKCredal

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]

/-- Posterior predictive Categorical measure $\mathrm{Cat}(\hat{\pi}^{m,s})$ for an active class
subset `S : Finset Y`. -/
def unknownKPredictiveMeasure {S : Finset Y} (hS : S.Nonempty) (c : Y → ℝ)
    (hc : ∀ j, 0 ≤ c j) : Measure Y :=
  categoricalMeasure (unknownKPredictiveSimplex hS c hc)

/-- Definitional unfolding of `unknownKPredictiveMeasure`. -/
lemma unknownKPredictiveMeasure_def {S : Finset Y} (hS : S.Nonempty) (c : Y → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    unknownKPredictiveMeasure hS c hc = categoricalMeasure (unknownKPredictiveSimplex hS c hc) := by
  rfl

/-- `unknownKPredictiveMeasure` is a probability measure. -/
lemma isProbabilityMeasure_unknownKPredictiveMeasure {S : Finset Y} (hS : S.Nonempty) (c : Y → ℝ)
    (hc : ∀ j, 0 ≤ c j) : IsProbabilityMeasure (unknownKPredictiveMeasure hS c hc) := by
  rw [unknownKPredictiveMeasure_def]; infer_instance

/-- Singleton probability under `unknownKPredictiveMeasure`. -/
@[simp] lemma unknownKPredictiveMeasure_real_singleton [MeasurableSingletonClass Y] {S : Finset Y}
    (hS : S.Nonempty) (c : Y → ℝ) (hc : ∀ j, 0 ≤ c j) (j : Y) :
    (unknownKPredictiveMeasure hS c hc).real {j} =
      ((if j ∈ S then (1 : ℝ) else 0) + c j) /
        ∑ l : Y, ((if l ∈ S then (1 : ℝ) else 0) + c l) := by
  rw [unknownKPredictiveMeasure_def, categoricalMeasure_real_singleton,
    unknownKPredictiveSimplex_weights]

/-- Unknown-class-count predictive credal set $\mathcal{P}_{\mathrm{pred}} =
\mathrm{Conv}(\{\mathrm{Cat}(\hat{\pi}^{m,s})\})$. -/
def unknownKPredictiveCredalSet {ιM ιS : Type*} (S : ιM → Finset Y) (hS : ∀ m, (S m).Nonempty)
    (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) : Set (Measure Y) :=
  credalHull (Set.range fun p : ιM × ιS ↦
    unknownKPredictiveMeasure (hS p.1) (virtualCounts n (q p.2))
      (virtualCounts_nonneg hn (hq p.2)))

/-- Definitional unfolding of `unknownKPredictiveCredalSet`. -/
lemma unknownKPredictiveCredalSet_def {ιM ιS : Type*} (S : ιM → Finset Y)
    (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) :
    unknownKPredictiveCredalSet S hS n q hn hq =
      credalHull (Set.range fun p : ιM × ιS ↦
        unknownKPredictiveMeasure (hS p.1) (virtualCounts n (q p.2))
          (virtualCounts_nonneg hn (hq p.2))) := by rfl

/-- When `ιM` and `ιS` are finite, `unknownKPredictiveCredalSet` is an FGCS. -/
theorem unknownKPredictiveCredalSet_isFGCS [MeasurableSingletonClass Y] {ιM ιS : Type*}
    [Finite ιM] [Finite ιS] (S : ιM → Finset Y) (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ)
    (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    IsFGCS (unknownKPredictiveCredalSet S hS n q hn hq) := by
  refine isFGCS_credalHull (Set.finite_range _) ?_
  rintro _ ⟨p, rfl⟩
  exact isProbabilityMeasure_unknownKPredictiveMeasure (hS p.1) _ _

/-- Upper bound on the number of extreme elements of `unknownKPredictiveCredalSet`:
$|\mathrm{ex}\mathcal{P}_{\mathrm{pred}}| \le |\iota_M| \cdot |\iota_S|$. -/
theorem ncard_extremeMeasures_unknownKPredictiveCredalSet_le [MeasurableSingletonClass Y]
    {ιM ιS : Type*} [Fintype ιM] [Fintype ιS] (S : ιM → Finset Y) (hS : ∀ m, (S m).Nonempty)
    (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    (extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq)).ncard ≤
      Fintype.card ιM * Fintype.card ιS := by
  let f : ιM × ιS → Measure Y := fun p ↦
    unknownKPredictiveMeasure (hS p.1) (virtualCounts n (q p.2))
      (virtualCounts_nonneg hn (hq p.2))
  have hsub : extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq) ⊆ Set.range f := by
    rw [unknownKPredictiveCredalSet_def]
    refine extremeMeasures_credalHull_subset ?_
    rintro _ ⟨p, rfl⟩
    exact isProbabilityMeasure_unknownKPredictiveMeasure (hS p.1) _ _
  calc
    (extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq)).ncard
      ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
    _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (ιM × ιS)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Fintype.card ιM * Fintype.card ιS := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod]

/-- For any finite nonempty enumeration `P_ex` of `ex 𝓟_pred`, the upper predictive probability
$\overline{P}(\{j\})$ equals the maximum singleton probability across extreme elements. -/
theorem upperProb_unknownKPredictiveCredalSet_singleton_eq_sup' [MeasurableSingletonClass Y]
    {ιM ιS κ : Type*} [Finite ιM] [Finite ιS] [Fintype κ] [Nonempty κ] (S : ιM → Finset Y)
    (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) {P_ex : κ → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq))
    (j : Y) :
    upperProb (unknownKPredictiveCredalSet S hS n q hn hq) {j} =
      Finset.univ.sup' Finset.univ_nonempty fun s ↦ (P_ex s).real {j} := by
  have hfgcs := unknownKPredictiveCredalSet_isFGCS S hS n q hn hq
  have hne : (unknownKPredictiveCredalSet S hS n q hn hq).Nonempty := by
    let s₀ := Classical.arbitrary κ
    exact ⟨P_ex s₀, extremeMeasures_subset _ (h_range ▸ Set.mem_range_self s₀)⟩
  have hP_ex : ∀ s, IsProbabilityMeasure (P_ex s) := fun s ↦
    (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure
      (extremeMeasures_subset _ (h_range ▸ Set.mem_range_self s))
  rw [upperProb_eq_upperProb_extremeMeasures hfgcs hne {j}, ← h_range]
  exact upperProb_range_eq_sup' P_ex hP_ex {j}

private lemma unknownKPredictiveCredalSet_nonempty {ιM ιS : Type*} [Nonempty ιM] [Nonempty ιS]
    (S : ιM → Finset Y) (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ)
    (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    (unknownKPredictiveCredalSet S hS n q hn hq).Nonempty := by
  let m₀ := Classical.arbitrary ιM; let s₀ := Classical.arbitrary ιS
  refine ⟨unknownKPredictiveMeasure (hS m₀) (virtualCounts n (q s₀))
    (virtualCounts_nonneg hn (hq s₀)), ?_⟩
  rw [unknownKPredictiveCredalSet_def]
  exact subset_credalHull
    (by rintro _ ⟨p, rfl⟩; exact isProbabilityMeasure_unknownKPredictiveMeasure (hS p.1) _ _)
    ⟨(m₀, s₀), rfl⟩

/-- Every predictive distribution in `unknownKPredictiveCredalSet` assigns at most `ε` to class
`j` iff `upperProb ... {j} ≤ ε`. -/
theorem forall_mem_unknownK_singleton_le_iff [MeasurableSingletonClass Y] {ιM ιS : Type*}
    [Finite ιM] [Nonempty ιM] [Finite ιS] [Nonempty ιS] (S : ιM → Finset Y)
    (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) (j : Y) (ε : ℝ) :
    (∀ P ∈ unknownKPredictiveCredalSet S hS n q hn hq, P.real {j} ≤ ε) ↔
      upperProb (unknownKPredictiveCredalSet S hS n q hn hq) {j} ≤ ε :=
  forall_mem_le_iff_upperProb_le (unknownKPredictiveCredalSet_nonempty S hS n q hn hq)
    (fun _ hP ↦
      (isFGCS_iff.mp (unknownKPredictiveCredalSet_isFGCS S hS n q hn hq)).1.isProbabilityMeasure hP)
    {j} ε

/-- The upper singleton probability `upperProb ... {j} ≤ ε` holds iff every extreme predictive
measure assigns at most `ε` to class `j`. -/
theorem upperProb_unknownK_singleton_le_iff_extreme [MeasurableSingletonClass Y] {ιM ιS : Type*}
    [Finite ιM] [Nonempty ιM] [Finite ιS] [Nonempty ιS] (S : ιM → Finset Y)
    (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) (j : Y) (ε : ℝ) :
    upperProb (unknownKPredictiveCredalSet S hS n q hn hq) {j} ≤ ε ↔
      ∀ P ∈ extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq), P.real {j} ≤ ε := by
  have hfgcs := unknownKPredictiveCredalSet_isFGCS S hS n q hn hq
  have hne := unknownKPredictiveCredalSet_nonempty S hS n q hn hq
  rw [upperProb_eq_upperProb_extremeMeasures hfgcs hne {j}]
  exact (forall_mem_le_iff_upperProb_le ((isFGCS_iff.mp hfgcs).1.extremeMeasures_nonempty hne)
    (fun _ hP ↦ (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure (extremeMeasures_subset _ hP))
    {j} ε).symm

/-- Checking `P.real {j} ≤ ε` across all members of `unknownKPredictiveCredalSet` reduces to
checking its extreme elements. -/
theorem forall_mem_unknownK_singleton_le_iff_extreme [MeasurableSingletonClass Y] {ιM ιS : Type*}
    [Finite ιM] [Nonempty ιM] [Finite ιS] [Nonempty ιS] (S : ιM → Finset Y)
    (hS : ∀ m, (S m).Nonempty) (n : Y → ℝ) (q : ιS → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) (j : Y) (ε : ℝ) :
    (∀ P ∈ unknownKPredictiveCredalSet S hS n q hn hq, P.real {j} ≤ ε) ↔
      ∀ P ∈ extremeMeasures (unknownKPredictiveCredalSet S hS n q hn hq), P.real {j} ≤ ε :=
  (forall_mem_unknownK_singleton_le_iff S hS n q hn hq j ε).trans
    (upperProb_unknownK_singleton_le_iff_extreme S hS n q hn hq j ε)

end UnknownKCredal

end UnknownClassCount

end Papers.arxiv_2512_05526

end
