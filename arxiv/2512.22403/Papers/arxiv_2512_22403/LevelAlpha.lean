/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.Policy

import Mathlib.Tactic.Linarith

/-!
# Type-I Error Control (Level-α Property) and Oracle Test via Ville's Inequality

Formalizes Ville's inequality (`ville_inequality`), the test-martingale property of the active
betting-wealth process under the global null (`isTestMartingale_wealthProcess_of_globalNull`),
anytime-valid level-`α` type-I error control (`level_alpha_control`), and the oracle betting-wealth
process and stopping time (`oracleWealthProcess`, `oracleStoppingTime`,
`oracle_level_alpha_control`) from `arXiv:2512.22403` (`arXiv_v0.tex`, Section III, Section IV-B
Theorem 1 part 1, Section VI-D1, and Section VI-F Lemma 4).

## Main declarations

- `Papers.arxiv_2512_22403.ville_inequality`
- `Papers.arxiv_2512_22403.isTestMartingale_wealthProcess_of_globalNull`
- `Papers.arxiv_2512_22403.measureReal_exists_ge_one_div_le_of_globalNull`
- `Papers.arxiv_2512_22403.level_alpha_control`
- `Papers.arxiv_2512_22403.oracleWealthProcess`
- `Papers.arxiv_2512_22403.oracleStoppingTime`
- `Papers.arxiv_2512_22403.oracle_level_alpha_control`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Section III (`\label{sec:oracle_test}`), Lemma 4
  (`\label{le:ville_ineq}`), Theorem 1 part 1 (`\label{thm:main_thm}`), and Section VI-D1
  (`\label{a:level_alpha}`).

## Formalization notes

None. `level_alpha_control` drops the unused test-class symmetry hypothesis and holds for all
`0 < α` rather than only `α ∈ (0, 1)`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_22403

section LevelAlpha

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}

/-- Ville's maximal inequality: for any nonnegative `ℱ`-supermartingale `W` on a finite measure
space and any threshold `0 < a`,
`P.real {ω | ∃ t : ℕ, 1 ≤ t ∧ a ≤ W t ω} ≤ (∫ ω, W 0 ω ∂P) / a`. -/
theorem ville_inequality {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Ω → ℝ} (hW : Supermartingale W ℱ P) (hnn : ∀ t, 0 ≤ᵐ[P] W t)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | ∃ t : ℕ, 1 ≤ t ∧ a ≤ W t ω} ≤ (∫ ω, W 0 ω ∂P) / a := by
  have hsub : {ω | ∃ t : ℕ, 1 ≤ t ∧ a ≤ W t ω} ⊆ {ω | ∃ t : ℕ, a ≤ W t ω} :=
    fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans (hW.measureReal_exists_ge_le_div hnn ha)

private lemma condExp_sum_eq_zero {P : Measure Ω} {m : MeasurableSpace Ω}
    {s : Finset (Fin K)} {f : Fin K → Ω → ℝ}
    (hint : ∀ k ∈ s, Integrable (f k) P) (hzero : ∀ k ∈ s, P[f k | m] =ᵐ[P] 0) :
    P[∑ k ∈ s, f k | m] =ᵐ[P] 0 := by
  classical
  have hinter : ∀ t : Finset (Fin K), (∀ k ∈ t, Integrable (f k) P) →
      Integrable (∑ k ∈ t, f k) P := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ihu =>
      rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a u)).add
        (ihu fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hint_a : Integrable (f a) P := hint a (Finset.mem_insert_self a s)
    have hint_s : Integrable (∑ k ∈ s, f k) P :=
      hinter s fun k hk ↦ hint k (Finset.mem_insert_of_mem hk)
    have ih' := ih (fun k hk ↦ hint k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hzero k (Finset.mem_insert_of_mem hk))
    filter_upwards [condExp_add hint_a hint_s m, hzero a (Finset.mem_insert_self a s), ih']
      with ω hadd ha0 hs0
    simp only [Pi.add_apply, Pi.zero_apply] at hadd ha0 hs0 ⊢
    rw [hadd, ha0, hs0, add_zero]

/-- Under the global null `P₁ k = P₂ k` (`∀ k`), the active data-driven betting-wealth process
`wealthProcess δ pred bet X₁ X₂` is a test martingale (`IsTestMartingale`) with respect to `ℱ`,
for arbitrary predictable prediction strategies `pred`, predictable betting strategies `bet`, and
adaptive source selection policies `δ`. -/
theorem isTestMartingale_wealthProcess_of_globalNull {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {bet : ℕ → Ω → ℝ} (hbet : IsBetStrategy ℱ bet)
    (hNull : GlobalNull P₁ P₂) :
    IsTestMartingale (wealthProcess δ pred bet X₁ X₂) ℱ P := by
  have hP₂ : ∀ k, IsProbabilityMeasure (P₂ k) := fun k ↦ (hNull k) ▸ hP₁ k
  rw [wealthProcess_def]
  refine isTestMartingale_bettingWealthProcess (stronglyMeasurable_selectedDiff hSrc hpred)
    (fun s ↦ Integrable.of_bound
      ((stronglyMeasurable_selectedDiff hSrc hpred s).mono (ℱ.le (s + 1))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_selectedDiff_le_one h𝒢 δ hpred X₁ X₂ s ω))
    (fun s ↦ (hbet s).1) ?_ ?_
  · intro s
    refine ae_of_all _ fun ω ↦ ?_
    change 0 ≤ 1 + bet s ω * (selectedDiff δ pred X₁ X₂ s ω - 0)
    rw [sub_zero]
    have hb : |bet s ω| ≤ 1 := abs_le.mpr ⟨((hbet s).2 ω).1, ((hbet s).2 ω).2⟩
    have hv : |selectedDiff δ pred X₁ X₂ s ω| ≤ 1 :=
      abs_selectedDiff_le_one h𝒢 δ hpred X₁ X₂ s ω
    have hmul : |bet s ω * selectedDiff δ pred X₁ X₂ s ω| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (bet s ω), abs_nonneg (selectedDiff δ pred X₁ X₂ s ω)]
    linarith [(abs_le.mp hmul).1]
  · intro s
    let f : Fin K → Ω → ℝ := fun k ↦
      {ω | δ s ω = k}.indicator (roundDiff pred X₁ X₂ s k)
    have hsum_eq : selectedDiff δ pred X₁ X₂ s = ∑ k ∈ (Finset.univ : Finset (Fin K)), f k := by
      ext ω
      simp [f, selectedDiff_eq_sum_ite, Finset.sum_apply, Set.indicator_apply]
    have hf_int : ∀ k : Fin K, Integrable (f k) P := fun k ↦ by
      have hsel : MeasurableSet {ω | δ s ω = k} :=
        ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k)
      have hm : Measurable (f k) :=
        ((measurable_roundDiff hSrc hpred s k).mono (ℱ.le (s + 1)) le_rfl).indicator hsel
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [f]
      by_cases hω : δ s ω = k
      · rw [Set.indicator_of_mem hω]
        exact abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact zero_le_one
    have hf_zero : ∀ k : Fin K, P[f k | ℱ s] =ᵐ[P] 0 := fun k ↦ by
      let F : Ω → 𝒳 × 𝒳 → ℝ := fun ω p ↦ pred s k ω p.1 - pred s k ω p.2
      have hF_m : @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ F.uncurry := by
        have hm := (hpred s k).2
        have hπ₁ : @Measurable (Ω × (𝒳 × 𝒳)) (Ω × 𝒳) ((ℱ s).prod (m𝒳.prod m𝒳))
            ((ℱ s).prod m𝒳) (fun q ↦ (q.1, q.2.1)) :=
          @Measurable.prodMk (Ω × (𝒳 × 𝒳)) ((ℱ s).prod (m𝒳.prod m𝒳)) Ω 𝒳 (ℱ s) m𝒳
            Prod.fst (fun q ↦ q.2.1) measurable_fst (measurable_fst.comp measurable_snd)
        have hπ₂ : @Measurable (Ω × (𝒳 × 𝒳)) (Ω × 𝒳) ((ℱ s).prod (m𝒳.prod m𝒳))
            ((ℱ s).prod m𝒳) (fun q ↦ (q.1, q.2.2)) :=
          @Measurable.prodMk (Ω × (𝒳 × 𝒳)) ((ℱ s).prod (m𝒳.prod m𝒳)) Ω 𝒳 (ℱ s) m𝒳
            Prod.fst (fun q ↦ q.2.2) measurable_fst (measurable_snd.comp measurable_snd)
        exact (hm.comp hπ₁).sub (hm.comp hπ₂)
      have hF_bdd : ∀ ω p, |F ω p| ≤ 1 := fun ω p ↦
        h𝒢.abs_sub_le_one ((hpred s k).1 ω) p.1 p.2
      have hdis := hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ s k hF_m hF_bdd
      have hfk_eq : f k = {ω | δ s ω = k}.indicator (fun ω ↦ F ω (X₁ s k ω, X₂ s k ω)) := by
        ext ω; rfl
      rw [hfk_eq]
      filter_upwards [hdis] with ω hω
      rw [hω]
      have hmean : ∫ p : 𝒳 × 𝒳, F ω p ∂((P₁ k).prod (P₂ k)) = 0 := by
        calc ∫ p : 𝒳 × 𝒳, F ω p ∂((P₁ k).prod (P₂ k))
            = pairMean P₁ P₂ k (pred s k ω) :=
              (pairMean_eq_integral_prod hP₁ hP₂ h𝒢 ((hpred s k).1 ω) k).symm
          _ = 0 := by simp [pairMean_def, hNull k]
      rw [hmean, mul_zero]; rfl
    rw [hsum_eq]
    exact condExp_sum_eq_zero (fun k _ ↦ hf_int k) (fun k _ ↦ hf_zero k)

/-- Level-`α` error control (`∃ t ≥ 1` form): under the global null, the probability that
`wealthProcess δ pred bet X₁ X₂` ever reaches `1 / α` at some time `t ≥ 1` is at most `α`. -/
theorem measureReal_exists_ge_one_div_le_of_globalNull {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {bet : ℕ → Ω → ℝ} (hbet : IsBetStrategy ℱ bet)
    (hNull : GlobalNull P₁ P₂) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 ≤ t ∧ 1 / α ≤ wealthProcess δ pred bet X₁ X₂ t ω} ≤ α := by
  have htm := isTestMartingale_wealthProcess_of_globalNull hSrc hP₁ h𝒢 hpred hbet hNull
  have hville := ville_inequality htm.martingale.supermartingale htm.ae_nonneg (one_div_pos.mpr hα)
  have hinit : (∫ ω, wealthProcess δ pred bet X₁ X₂ 0 ω ∂P) / (1 / α) = α := by
    simp [probReal_univ]
  exact hville.trans_eq hinit

/-- Level-`α` type-I error control: under the global null, the probability that the ASN2T stopping
time `asn2tStoppingTime` is finite is at most `α`, both as real probability and in `ℝ≥0∞`. -/
theorem level_alpha_control {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {bet : ℕ → Ω → ℝ} (hbet : IsBetStrategy ℱ bet)
    (hNull : GlobalNull P₁ P₂) {α : ℝ} (hα : 0 < α) :
    P.real {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} ≤ α ∧
      P {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} ≤ ENNReal.ofReal α := by
  have hreal : P.real {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} ≤ α := by
    have heq : {ω | asn2tStoppingTime (wealthProcess δ pred bet X₁ X₂) α ω < ⊤} =
        {ω | ∃ t : ℕ, 1 ≤ t ∧ 1 / α ≤ wealthProcess δ pred bet X₁ X₂ t ω} := by
      ext ω; simp [asn2tStoppingTime_lt_top_iff_exists]
    rw [heq]
    exact measureReal_exists_ge_one_div_le_of_globalNull hSrc hP₁ h𝒢 hpred hbet hNull hα
  refine ⟨hreal, ?_⟩
  rw [← MeasureTheory.ofReal_measureReal (s := {ω | asn2tStoppingTime _ α ω < ⊤})]
  exact ENNReal.ofReal_le_ofReal hreal

end LevelAlpha

/-! ### Oracle Betting-Wealth Process and Stopping Time -/

section OracleTest

variable {Ω 𝒳 : Type*} {K : ℕ}

/-- Oracle betting-wealth process sampling the optimal source `aStar` at every round with witness
function `gStar` and constant log-optimal bet `lamStar`. -/
def oracleWealthProcess (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) : ℕ → Ω → ℝ :=
  wealthProcess (fun _ _ ↦ aStar) (fun _ _ _ ↦ gStar) (fun _ _ ↦ lamStar) X₁ X₂

lemma oracleWealthProcess_def (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) :
    oracleWealthProcess aStar gStar lamStar X₁ X₂ =
      wealthProcess (fun _ _ ↦ aStar) (fun _ _ _ ↦ gStar) (fun _ _ ↦ lamStar) X₁ X₂ :=
  rfl

@[simp, grind =]
lemma oracleWealthProcess_zero (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) :
    oracleWealthProcess aStar gStar lamStar X₁ X₂ 0 = 1 :=
  rfl

@[simp, grind =]
lemma oracleWealthProcess_succ (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (t : ℕ) (ω : Ω) :
    oracleWealthProcess aStar gStar lamStar X₁ X₂ (t + 1) ω =
      oracleWealthProcess aStar gStar lamStar X₁ X₂ t ω *
        (1 + lamStar * (gStar (X₁ t aStar ω) - gStar (X₂ t aStar ω))) := by
  simp [oracleWealthProcess_def, selectedDiff_def, roundDiff_def]

/-- Oracle stopping time `τ* = inf {t ≥ 1 : W*_t ≥ 1 / α}`. -/
noncomputable def oracleStoppingTime (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (α : ℝ) : Ω → WithTop ℕ :=
  asn2tStoppingTime (oracleWealthProcess aStar gStar lamStar X₁ X₂) α

lemma oracleStoppingTime_def (aStar : Fin K) (gStar : 𝒳 → ℝ) (lamStar : ℝ)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) (α : ℝ) :
    oracleStoppingTime aStar gStar lamStar X₁ X₂ α =
      asn2tStoppingTime (oracleWealthProcess aStar gStar lamStar X₁ X₂) α :=
  rfl

/-- Level-`α` error control for the oracle test under the global null whenever `gStar ∈ 𝒢` and
`lamStar ∈ [-1, 1]`. -/
theorem oracle_level_alpha_control {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {aStar : Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ (fun _ _ ↦ aStar) X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {gStar : 𝒳 → ℝ} (hgStar : gStar ∈ 𝒢) {lamStar : ℝ} (hlam : lamStar ∈ Set.Icc (-1 : ℝ) 1)
    (hNull : GlobalNull P₁ P₂) {α : ℝ} (hα : 0 < α) :
    P.real {ω | oracleStoppingTime aStar gStar lamStar X₁ X₂ α ω < ⊤} ≤ α ∧
      P {ω | oracleStoppingTime aStar gStar lamStar X₁ X₂ α ω < ⊤} ≤ ENNReal.ofReal α := by
  have hpred : IsPredStrategy ℱ 𝒢 (fun (_ : ℕ) (_ : Fin K) (_ : Ω) ↦ gStar) := fun _ _ ↦
    ⟨fun _ ↦ hgStar, (h𝒢.measurable_of_mem hgStar).comp measurable_snd⟩
  have hbet : IsBetStrategy ℱ (fun _ _ ↦ lamStar) := fun _ ↦
    ⟨stronglyMeasurable_const, fun _ ↦ hlam⟩
  simpa only [oracleStoppingTime_def, oracleWealthProcess_def] using
    level_alpha_control hSrc hP₁ h𝒢 hpred hbet hNull hα

end OracleTest

end Papers.arxiv_2512_22403

end
