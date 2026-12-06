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

public import PaperLib.Probability.SublinearExpectation.Capacity
public import Papers.arxiv_2512_05526.CredalSets

/-!
# Lower and Upper Probability Envelopes and Imprecise Highest Density Regions

This module formalizes Section 4.1 of Caprio, Manchingal, and Cuzzolin,
*Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), using
`PaperLib`'s `lowerProb` and `upperProb` envelopes (`Capacity`).

## Main declarations

* `Papers.arxiv_2512_05526.lowerProb_credalHull`,
  `Papers.arxiv_2512_05526.upperProb_credalHull`: reduction of lower and upper probability
  envelopes from `credalHull S` to its generating set `S`.
* `Papers.arxiv_2512_05526.lowerProb_eq_lowerProb_extremeMeasures`,
  `Papers.arxiv_2512_05526.upperProb_eq_upperProb_extremeMeasures`: envelope attainment on
  `extremeMeasures 𝓟` for any nonempty finitely generated credal set `𝓟`.
* `Papers.arxiv_2512_05526.lowerProb_credalHull_range_singleton`,
  `Papers.arxiv_2512_05526.lowerProb_predictiveCredalSet_singleton`: minimum singleton
  probability formula `min_s π'_{s,j}` on `predictiveCredalSet`.
* `Papers.arxiv_2512_05526.IsIHDR`, `Papers.arxiv_2512_05526.exists_isIHDR`,
  `Papers.arxiv_2512_05526.isIHDR_coverage`: $(1-\gamma)$-Imprecise Highest Density Region,
  existence on finite label sets, and uniform $1-\gamma$ coverage across all `P ∈ 𝓟`.
* `Papers.arxiv_2512_05526.lowerBound_ihdr`: superadditive singleton lower bound
  `∑ y ∈ R, min_s π'_{s,y} ≤ lowerProb (predictiveCredalSet n q hn hq) R`.
* `Papers.arxiv_2512_05526.tableExCredal`, `Papers.arxiv_2512_05526.tableEx_isIHDR`,
  `Papers.arxiv_2512_05526.tableEx_ihdr_unique`: complete verification and uniqueness of the
  three-extreme five-class Table 1 example at $\gamma = 0.1$.

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 4.1: `lowerProb_eq_lowerProb_extremeMeasures`,
  `upperProb_eq_upperProb_extremeMeasures`, `lowerProb_predictiveCredalSet_singleton`, `IsIHDR`,
  `exists_isIHDR`, `isIHDR_coverage`, `lowerBound_ihdr`, `tableExCredal`, `tableEx_isIHDR`,
  `tableEx_ihdr_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section EnvelopesAndIHDR

section FiniteEnvelopes

variable {Y : Type*} [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Lower probability envelope reduction**: for any nonempty set `S` of probability measures,
`lowerProb (credalHull S) A = lowerProb S A`. -/
theorem lowerProb_credalHull {S : Set (Measure Y)} (hne : S.Nonempty)
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) (A : Set Y) :
    lowerProb (credalHull S) A = lowerProb S A := by
  apply le_antisymm
  · exact lowerProb_anti_credal hne (subset_credalHull hprob) A
  · conv_rhs => rw [lowerProb_apply]
    refine le_csInf ((hne.mono (subset_credalHull hprob)).image fun P ↦ P.real A) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨_, w, Q, hw0, hw1, hQS, hcomb⟩ := exists_convex_comb_of_mem_credalHull hprob hP
    change lowerProb S A ≤ P.real A
    rw [hcomb A]
    calc
      lowerProb S A = ∑ i, w i * lowerProb S A := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * (Q i).real A :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (lowerProb_le_of_mem (hQS i) A) (hw0 i)

/-- **Upper probability envelope reduction**: for any nonempty set `S` of probability measures,
`upperProb (credalHull S) A = upperProb S A`. -/
theorem upperProb_credalHull {S : Set (Measure Y)} (hne : S.Nonempty)
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) (A : Set Y) :
    upperProb (credalHull S) A = upperProb S A := by
  let _ := Fintype.ofFinite Y
  have hprob_hull : ∀ P ∈ credalHull S, IsProbabilityMeasure P := fun _ hP ↦
    (mem_credalHull_iff.mp hP).1
  have hne_hull : (credalHull S).Nonempty := hne.mono (subset_credalHull hprob)
  rw [upperProb_eq_one_sub_lowerProb_compl hne_hull hprob_hull MeasurableSet.of_discrete,
    upperProb_eq_one_sub_lowerProb_compl hne hprob MeasurableSet.of_discrete,
    lowerProb_credalHull hne hprob]

/-- Lower probability of a nonempty FGCS equals the lower probability over its extreme elements. -/
theorem lowerProb_eq_lowerProb_extremeMeasures {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟)
    (hne : 𝓟.Nonempty) (A : Set Y) : lowerProb 𝓟 A = lowerProb (extremeMeasures 𝓟) A := by
  conv_lhs => rw [isFGCS_eq_credalHull_extremeMeasures h𝓟]
  exact lowerProb_credalHull ((isFGCS_iff.mp h𝓟).1.extremeMeasures_nonempty hne)
    (fun P hP ↦ (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure (extremeMeasures_subset 𝓟 hP)) A

/-- Upper probability of a nonempty FGCS equals the upper probability over its extreme elements. -/
theorem upperProb_eq_upperProb_extremeMeasures {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟)
    (hne : 𝓟.Nonempty) (A : Set Y) : upperProb 𝓟 A = upperProb (extremeMeasures 𝓟) A := by
  conv_lhs => rw [isFGCS_eq_credalHull_extremeMeasures h𝓟]
  exact upperProb_credalHull ((isFGCS_iff.mp h𝓟).1.extremeMeasures_nonempty hne)
    (fun P hP ↦ (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure (extremeMeasures_subset 𝓟 hP)) A

/-- For a finitely indexed family of probability measures `Q : ι → Measure Y`, the lower
probability of `{j}` over `credalHull (Set.range Q)` is the minimum singleton probability
`Finset.univ.inf' ... (fun s ↦ (Q s).real {j})`. -/
theorem lowerProb_credalHull_range_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → Measure Y) (hQ : ∀ s, IsProbabilityMeasure (Q s)) (j : Y) :
    lowerProb (credalHull (Set.range Q)) {j} =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ (Q s).real {j} := by
  have hne : (Set.range Q).Nonempty := ⟨Q (Classical.arbitrary ι), Classical.arbitrary ι, rfl⟩
  rw [lowerProb_credalHull hne (by rintro _ ⟨s, rfl⟩; exact hQ s) {j}, lowerProb_apply]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro s _
    exact csInf_le (bddBelow_image_measureReal _ _) ⟨Q s, ⟨s, rfl⟩, rfl⟩
  · refine le_csInf ((Set.range_nonempty Q).image _) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Finset.inf'_le (fun s ↦ (Q s).real {j}) (Finset.mem_univ s)

end FiniteEnvelopes

section PredictiveSingletonEnvelope

variable {Y : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- On `predictiveCredalSet n q hn hq`, the lower probability of a singleton `{j}` equals the
minimum predictive weight `min_s π'_{s,j}` across the ensemble. -/
theorem lowerProb_predictiveCredalSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) (j : Y) :
    lowerProb (predictiveCredalSet n q hn hq) {j} =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦
        ((nfPredictiveSimplex hn (hq s)).weights j : ℝ) := by
  rw [predictiveCredalSet_def, lowerProb_credalHull_range_singleton _
    (fun s ↦ by rw [nfPredictiveMeasure_def]; infer_instance) j]
  congr 1; ext s
  rw [nfPredictiveMeasure_def, categoricalMeasure_real_singleton]

end PredictiveSingletonEnvelope

section IHDRDefs

variable {Y : Type*} [MeasurableSpace Y]

/-- A subset `R : Finset Y` is a **$(1-\gamma)$-Imprecise Highest Density Region** (IHDR) for
`𝓟 : Set (Measure Y)` if `lowerProb 𝓟 R ≥ 1 - γ` and `R` has minimal cardinality among all subsets
satisfying `lowerProb 𝓟 T ≥ 1 - γ`. -/
def IsIHDR (𝓟 : Set (Measure Y)) (γ : ℝ) (R : Finset Y) : Prop :=
  1 - γ ≤ lowerProb 𝓟 (R : Set Y) ∧
    ∀ T : Finset Y, 1 - γ ≤ lowerProb 𝓟 (T : Set Y) → R.card ≤ T.card

/-- Definitional unfolding of `IsIHDR`. -/
lemma isIHDR_def (𝓟 : Set (Measure Y)) (γ : ℝ) (R : Finset Y) :
    IsIHDR 𝓟 γ R = (1 - γ ≤ lowerProb 𝓟 (R : Set Y) ∧
      ∀ T : Finset Y, 1 - γ ≤ lowerProb 𝓟 (T : Set Y) → R.card ≤ T.card) := by rfl

/-- Characterization of `IsIHDR`. -/
lemma isIHDR_iff {𝓟 : Set (Measure Y)} {γ : ℝ} {R : Finset Y} :
    IsIHDR 𝓟 γ R ↔ 1 - γ ≤ lowerProb 𝓟 (R : Set Y) ∧
      ∀ T : Finset Y, 1 - γ ≤ lowerProb 𝓟 (T : Set Y) → R.card ≤ T.card := by rfl

/-- Every $(1-\gamma)$-IHDR guarantees coverage probability at least $1-\gamma$ under every
distribution $P \in \mathcal{P}$. -/
theorem isIHDR_coverage {𝓟 : Set (Measure Y)} {γ : ℝ} {R : Finset Y} (hR : IsIHDR 𝓟 γ R)
    {P : Measure Y} (hP : P ∈ 𝓟) : 1 - γ ≤ P.real (R : Set Y) :=
  hR.1.trans (lowerProb_le_of_mem hP (R : Set Y))

/-- Existence of a $(1-\gamma)$-IHDR on a finite label set `Y` for any nonempty credal family
`𝓟` of probability measures and any `γ ≥ 0` (in particular any `γ ∈ [0, 1]`). -/
theorem exists_isIHDR [Finite Y] {𝓟 : Set (Measure Y)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ R : Finset Y, IsIHDR 𝓟 γ R := by
  classical
  let _ := Fintype.ofFinite Y
  let feasible : Finset (Finset Y) := Finset.univ.filter fun T : Finset Y ↦
    1 - γ ≤ lowerProb 𝓟 (T : Set Y)
  have huniv_mem : (Finset.univ : Finset Y) ∈ feasible := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_univ, lowerProb_univ hne hprob]
    linarith
  obtain ⟨R, hR_mem, hR_min⟩ := feasible.exists_min_image Finset.card ⟨Finset.univ, huniv_mem⟩
  rw [Finset.mem_filter] at hR_mem
  refine ⟨R, hR_mem.2, fun T hT ↦ hR_min T ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hT⟩

/-- Finite superadditivity of `lowerProb` over disjoint singletons in `R : Finset Y`. -/
theorem lowerProb_finset_sum_le [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (R : Finset Y) :
    ∑ y ∈ R, lowerProb 𝓟 {y} ≤ lowerProb 𝓟 (R : Set Y) := by
  classical
  induction R using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.coe_empty, lowerProb_empty]
  | @insert y s hys ih =>
    rw [Finset.sum_insert hys, Finset.coe_insert, Set.insert_eq]
    have hdisj : Disjoint ({y} : Set Y) (s : Set Y) := by
      simp [Set.disjoint_singleton_left, hys]
    exact (add_le_add le_rfl ih).trans
      (add_lowerProb_le_lowerProb_union hne hprob hdisj s.measurableSet)

/-- On `predictiveCredalSet n q hn hq`, the lower probability of any subset `R` (in particular an
IHDR) is bounded below by the sum of the minimum singleton predictive probabilities across the
ensemble. -/
theorem lowerBound_ihdr {ι : Type*} [Fintype ι] [Nonempty ι] [Fintype Y] [Nonempty Y]
    [MeasurableSingletonClass Y] (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j)
    (hq : ∀ s j, 0 ≤ q s j) (R : Finset Y) :
    ∑ y ∈ R, Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((nfPredictiveSimplex hn (hq s)).weights y : ℝ)) ≤
      lowerProb (predictiveCredalSet n q hn hq) (R : Set Y) := by
  have hne : (predictiveCredalSet n q hn hq).Nonempty := by
    let s₀ := Classical.arbitrary ι
    refine ⟨nfPredictiveMeasure hn (hq s₀), ?_⟩
    rw [predictiveCredalSet_def]
    exact subset_credalHull
      (by rintro _ ⟨s, rfl⟩; dsimp only; rw [nfPredictiveMeasure_def]; infer_instance)
      ⟨s₀, rfl⟩
  have hprob : ∀ P ∈ predictiveCredalSet n q hn hq, IsProbabilityMeasure P := fun _ hP ↦ by
    rw [predictiveCredalSet_def] at hP
    exact (mem_credalHull_iff.mp hP).1
  calc
    ∑ y ∈ R, Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((nfPredictiveSimplex hn (hq s)).weights y : ℝ))
      = ∑ y ∈ R, lowerProb (predictiveCredalSet n q hn hq) {y} := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact (lowerProb_predictiveCredalSet_singleton n q hn hq y).symm
    _ ≤ lowerProb (predictiveCredalSet n q hn hq) (R : Set Y) :=
        lowerProb_finset_sum_le hne hprob R

end IHDRDefs

section TableOneExample

/-- Probability weight matrix for three benchmark Categorical distributions $P_1, P_2, P_3$ on
`Fin 5`. -/
def tableExWeights : Fin 3 → Fin 5 → ℝ :=
  ![![7 / 10, 25 / 100, 3 / 100, 1 / 100, 1 / 100],
    ![6 / 10, 2 / 10, 1 / 10, 5 / 100, 5 / 100],
    ![5 / 10, 3 / 10, 15 / 100, 25 / 1000, 25 / 1000]]

/-- Every entry of `tableExWeights` is nonnegative. -/
lemma tableExWeights_nonneg (s : Fin 3) (j : Fin 5) : 0 ≤ tableExWeights s j := by
  fin_cases s <;> fin_cases j <;> norm_num [tableExWeights]

/-- Each row of `tableExWeights` sums to `1`. -/
lemma tableExWeights_sum (s : Fin 3) : ∑ j : Fin 5, tableExWeights s j = 1 := by
  fin_cases s <;> (rw [Fin.sum_univ_five]; norm_num [tableExWeights])

/-- The three Categorical distributions $P_1, P_2, P_3$ on `Fin 5` induced by `tableExWeights`. -/
def tableExMeasures (s : Fin 3) : Measure (Fin 5) :=
  categoricalMeasure (funToSimplex (tableExWeights s) (tableExWeights_nonneg s)
    (tableExWeights_sum s))

/-- Each `tableExMeasures s` is a probability measure. -/
lemma isProbabilityMeasure_tableExMeasures (s : Fin 3) :
    IsProbabilityMeasure (tableExMeasures s) := by
  rw [tableExMeasures]; infer_instance

/-- Finitely generated credal set `Conv({P_1, P_2, P_3})` on `Fin 5` spanned by
`tableExMeasures`. -/
def tableExCredal : Set (Measure (Fin 5)) :=
  credalHull (Set.range tableExMeasures)

/-- `tableExCredal` is a finitely generated credal set. -/
theorem tableExCredal_isFGCS : IsFGCS tableExCredal := by
  refine isFGCS_credalHull (Set.finite_range _) ?_
  rintro _ ⟨s, rfl⟩
  exact isProbabilityMeasure_tableExMeasures s

private lemma tableExMeasures_real (s : Fin 3) (A : Finset (Fin 5)) :
    (tableExMeasures s).real (A : Set (Fin 5)) = ∑ j ∈ A, tableExWeights s j := by
  have _ := isProbabilityMeasure_tableExMeasures s
  rw [measureReal_eq_sum_measureToFun]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tableExMeasures, measureToFun_categoricalMeasure, funToSimplex_weights]

private lemma lowerProb_tableExCredal (A : Finset (Fin 5)) :
    lowerProb tableExCredal (A : Set (Fin 5)) =
      Finset.univ.inf' Finset.univ_nonempty
        fun s : Fin 3 ↦ (tableExMeasures s).real (A : Set (Fin 5)) := by
  have hprob : ∀ P ∈ Set.range tableExMeasures, IsProbabilityMeasure P := by
    rintro _ ⟨s, rfl⟩; exact isProbabilityMeasure_tableExMeasures s
  have hne : (Set.range tableExMeasures).Nonempty := ⟨tableExMeasures 0, 0, rfl⟩
  rw [tableExCredal, lowerProb_credalHull hne hprob, lowerProb_apply]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro s _
    exact csInf_le (bddBelow_image_measureReal _ _) ⟨tableExMeasures s, ⟨s, rfl⟩, rfl⟩
  · refine le_csInf ((Set.range_nonempty tableExMeasures).image _) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Finset.inf'_le (fun s ↦ (tableExMeasures s).real (A : Set (Fin 5))) (Finset.mem_univ s)

/-- At $\gamma = 1 / 10$, `{0, 1, 2}` is a $(1-\gamma)$-IHDR of `tableExCredal`. -/
theorem tableEx_isIHDR : IsIHDR tableExCredal (1 / 10 : ℝ) ({0, 1, 2} : Finset (Fin 5)) := by
  have hpair (a b : Fin 5) (hab : a ≠ b) : tableExWeights 1 a + tableExWeights 1 b < 9 / 10 := by
    fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | norm_num [tableExWeights]
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [lowerProb_tableExCredal, Finset.le_inf'_iff]
    intro s _
    rw [tableExMeasures_real]
    have hsum012 : ∀ s : Fin 3,
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 5)), tableExWeights s j =
          tableExWeights s 0 + tableExWeights s 1 + tableExWeights s 2 := fun s ↦ by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum012 s]
    fin_cases s <;> norm_num [tableExWeights]
  · by_contra hlt
    push Not at hlt
    have hcard_lt : T.card < ({0, 1, 2} : Finset (Fin 5)).card := hlt
    have hcard012 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    rw [hcard012] at hcard_lt
    have hle_sum : (tableExMeasures 1).real (T : Set (Fin 5)) < 9 / 10 := by
      rw [tableExMeasures_real]
      rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1 | h2
      · obtain rfl := Finset.card_eq_zero.mp h0
        norm_num
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sum_singleton]
        fin_cases a <;> norm_num [tableExWeights]
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        rw [Finset.sum_pair hab]
        exact hpair a b hab
    have hlow_le : lowerProb tableExCredal (T : Set (Fin 5)) ≤
        (tableExMeasures 1).real (T : Set (Fin 5)) := by
      rw [lowerProb_tableExCredal]
      exact Finset.inf'_le (fun s ↦ (tableExMeasures s).real (T : Set (Fin 5))) (Finset.mem_univ 1)
    linarith

/-- The subset `{0, 1, 2}` is the unique $(1 - 1 / 10)$-IHDR of `tableExCredal`. -/
theorem tableEx_ihdr_unique {R : Finset (Fin 5)} (hR : IsIHDR tableExCredal (1 / 10 : ℝ) R) :
    R = ({0, 1, 2} : Finset (Fin 5)) := by
  have hcard_le : R.card ≤ ({0, 1, 2} : Finset (Fin 5)).card := hR.2 _ tableEx_isIHDR.1
  have hcard_ge : ({0, 1, 2} : Finset (Fin 5)).card ≤ R.card := tableEx_isIHDR.2 R hR.1
  have hcard_eq : R.card = 3 := by
    have : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    omega
  have hrow1_ge : 9 / 10 ≤ ∑ j ∈ R, tableExWeights 1 j := by
    have hm1 : tableExMeasures 1 ∈ tableExCredal := subset_credalHull
      (by rintro _ ⟨s, rfl⟩; exact isProbabilityMeasure_tableExMeasures s) ⟨1, rfl⟩
    have h := lowerProb_le_of_mem hm1 (R : Set (Fin 5))
    rw [tableExMeasures_real] at h
    linarith [hR.1]
  have hrow2_ge : 9 / 10 ≤ ∑ j ∈ R, tableExWeights 2 j := by
    have hm2 : tableExMeasures 2 ∈ tableExCredal := subset_credalHull
      (by rintro _ ⟨s, rfl⟩; exact isProbabilityMeasure_tableExMeasures s) ⟨2, rfl⟩
    have h := lowerProb_le_of_mem hm2 (R : Set (Fin 5))
    rw [tableExMeasures_real] at h
    linarith [hR.1]
  have h0_mem : (0 : Fin 5) ∈ R := by
    by_contra h0
    have hsub : R ⊆ Finset.univ.erase 0 := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxeq ↦ h0 (hxeq ▸ hx), Finset.mem_univ x⟩
    have hsum : ∑ j ∈ R, tableExWeights 1 j ≤ ∑ j ∈ Finset.univ.erase 0, tableExWeights 1 j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ tableExWeights_nonneg 1 j
    have hcomp : ∑ j ∈ Finset.univ.erase (0 : Fin 5), tableExWeights 1 j = 4 / 10 := by
      have htot := tableExWeights_sum 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))] at htot
      have h0v : tableExWeights 1 0 = 6 / 10 := by norm_num [tableExWeights]
      linarith
    linarith
  have h1_mem : (1 : Fin 5) ∈ R := by
    by_contra h1
    have hsub : R ⊆ Finset.univ.erase 1 := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxeq ↦ h1 (hxeq ▸ hx), Finset.mem_univ x⟩
    have hsum : ∑ j ∈ R, tableExWeights 2 j ≤ ∑ j ∈ Finset.univ.erase 1, tableExWeights 2 j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ tableExWeights_nonneg 2 j
    have hcomp : ∑ j ∈ Finset.univ.erase (1 : Fin 5), tableExWeights 2 j = 7 / 10 := by
      have htot := tableExWeights_sum 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 5))] at htot
      have h1v : tableExWeights 2 1 = 3 / 10 := by norm_num [tableExWeights]
      linarith
    linarith
  have h2_mem : (2 : Fin 5) ∈ R := by
    by_contra h2
    have hsub : R ⊆ Finset.univ.erase 2 := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxeq ↦ h2 (hxeq ▸ hx), Finset.mem_univ x⟩
    have hsum : ∑ j ∈ R, tableExWeights 2 j ≤ ∑ j ∈ Finset.univ.erase 2, tableExWeights 2 j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ tableExWeights_nonneg 2 j
    have hcomp : ∑ j ∈ Finset.univ.erase (2 : Fin 5), tableExWeights 2 j = 85 / 100 := by
      have htot := tableExWeights_sum 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (2 : Fin 5))] at htot
      have h2v : tableExWeights 2 2 = 15 / 100 := by norm_num [tableExWeights]
      linarith
    linarith
  have hsub012 : ({0, 1, 2} : Finset (Fin 5)) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub012 hcard_le).symm

end TableOneExample

end EnvelopesAndIHDR

end Papers.arxiv_2512_05526

end
