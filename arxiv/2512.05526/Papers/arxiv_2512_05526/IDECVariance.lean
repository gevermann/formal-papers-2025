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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_05526.CredalDecisions
public import Papers.arxiv_2512_05526.IntervalMeasures

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Ultrafilter
import PaperLib.Probability.PopoviciuVariance

/-!
# General Interval Credal Sets, Variance Decomposition, and IDEC Decision Rule

This module formalizes general-space credal-set closedness and convexity for intervals of measures,
Section 5.2 (Categorical variance uncertainty decomposition, Eqs. (10)–(11), and the §5.1 Example
entropy comparison at `aoas-sample.tex:805-817`), Section 5.3's sharp coverage theorem for the `d*`
equation (`aoas-sample.tex:851-857`), and Section 5.4 (uniform Categorical variance and Algorithm 2
at `aoas-sample.tex:879-925` together with its Popoviciu and boundary repairs) of Caprio,
Manchingal, and Cuzzolin, *Credal and Interval Deep Evidential Classifications*
(`arXiv:2512.05526v1`).

## Main declarations

* `Papers.arxiv_2512_05526.convex_intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.isClosed_eventFun_image_intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.isCredalSet_intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.prop_cred_int_intervalOfDensityMeasures`: credal-set closedness,
  convexity, and lower/upper probability envelope formulas for `intervalOfDensityMeasures μ ℓ u`
  on arbitrary measurable spaces.
* `Papers.arxiv_2512_05526.catIndex`, `Papers.arxiv_2512_05526.variance_catIndex_eq`,
  `Papers.arxiv_2512_05526.variance_catIndex_le_popoviciu`,
  `Papers.arxiv_2512_05526.variance_catIndex_eq_popoviciu_iff`: Categorical label variance
  (`aoas-sample.tex:811-813`) and sharp Popoviciu maximum `(k - 1)^2 / 4` via
  `PopoviciuVariance`.
* `Papers.arxiv_2512_05526.idecAU`, `Papers.arxiv_2512_05526.idecTU`,
  `Papers.arxiv_2512_05526.idecEU`, `Papers.arxiv_2512_05526.idecTU_eq_idecAU_add_idecEU`,
  `Papers.arxiv_2512_05526.exInt_entropy_gt_and_scaled_neg`: variance-based uncertainty
  decomposition (`aoas-sample.tex:806-808`) and scaled-density negative entropy verification.
* `Papers.arxiv_2512_05526.uniformSimplex`,
  `Papers.arxiv_2512_05526.variance_catIndex_uniformSimplex`,
  `Papers.arxiv_2512_05526.repairedDStar`, `Papers.arxiv_2512_05526.repairedHDR`,
  `Papers.arxiv_2512_05526.isIHDR_idecInterval_repairedDStar`,
  `Papers.arxiv_2512_05526.idecDecideNaive`, `Papers.arxiv_2512_05526.idecDecideRepaired`,
  `Papers.arxiv_2512_05526.idecDecideRepaired_predict_isIHDR`: Algorithm 2
  and its sharp Popoviciu / `cov = 1` / `γ ∈ {0, 1}` repairs.

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`): Proposition 5.2 (`aoas-sample.tex:730-734`),
  Section 5.2 (Eqs. (10)–(11), `aoas-sample.tex:805-817`), Section 5.3 (`aoas-sample.tex:851-857`),
  and Section 5.4 (Algorithm 2, `aoas-sample.tex:879-925`).

## Formalization Notes

Algorithm 2 (`aoas-sample.tex:907, 920-922`) assumes `Cat(1 / k)` maximizes variance,
the `d*` equation (`aoas-sample.tex:851-857`) is unsolvable when `cov = 1` (`0 < γ < 1`) or at
`γ = 1`, and the augmented HDR definition (`aoas-sample.tex:845-851`) fails at the boundary values
`γ ∈ {0, 1}` permitted by Definition 4.2 and Algorithm 2 (`γ ∈ [0, 1]`). These are repaired here
(`repairedDStar`, `repairedHDR`, `idecPopoviciuMaxVar`, `idecDecideRepaired`) and formally refuted
on normalizing-flow and boundary witnesses in `Papers/arxiv_2512_05526/ErrataAndWitnesses.lean`.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section GeneralIntervalCredal

variable {Y : Type*} [MeasurableSpace Y]

private lemma integrable_of_nonneg_le' {μ : Measure Y} {f u : Y → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfu : ∀ y, f y ≤ u y) (hf_m : Measurable f) (hu_int : Integrable u μ) :
    Integrable f μ := by
  refine hu_int.mono' hf_m.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (hf0 y)]
  exact hfu y

private lemma measureReal_withDensity_normalized' {μ : Measure Y} {h : Y → ℝ}
    (hh_nn : ∀ y, 0 ≤ h y) (hh_int : Integrable h μ) (hh_pos : 0 < ∫ z, h z ∂μ)
    {A : Set Y} (hA : MeasurableSet A) :
    (μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))).real A =
      (∫ y in A, h y ∂μ) / ∫ z, h z ∂μ := by
  let Z : ℝ := ∫ z, h z ∂μ
  let g : Y → ℝ := fun y ↦ h y / Z
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg (hh_nn y) hh_pos.le
  have hg_intOn : IntegrableOn g A μ := (hh_int.div_const Z).integrableOn
  rw [measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hg_intOn (Filter.Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ hg_nn y)]
  exact integral_div Z h

/-- For any measurable space `(Y, μ)` with `0 ≤ ℓ ≤ u` and `u` integrable,
`intervalOfDensityMeasures μ ℓ u` is closed under probability convex combinations
`ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂`, and the combination acts linearly on `P.real A`
for every subset `A : Set Y`. -/
theorem convex_intervalOfDensityMeasures {μ : Measure Y} {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hu_int : Integrable u μ) {P₁ P₂ : Measure Y}
    (hP₁ : P₁ ∈ intervalOfDensityMeasures μ ℓ u)
    (hP₂ : P₂ ∈ intervalOfDensityMeasures μ ℓ u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ intervalOfDensityMeasures μ ℓ u ∧
      ∀ A : Set Y,
        (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂).real A =
          a * P₁.real A + b * P₂.real A := by
  have hprob₁ := isProbabilityMeasure_of_mem_intervalOfDensityMeasures hℓ0 hP₁
  have hprob₂ := isProbabilityMeasure_of_mem_intervalOfDensityMeasures hℓ0 hP₂
  obtain ⟨h₁, hm₁, hint₁, hlu₁, hpos₁, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hP₁
  obtain ⟨h₂, hm₂, hint₂, hlu₂, hpos₂, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hP₂
  let Z₁ : ℝ := ∫ z, h₁ z ∂μ
  let Z₂ : ℝ := ∫ z, h₂ z ∂μ
  let D : ℝ := a / Z₁ + b / Z₂
  have hD_pos : 0 < D := by
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · exact add_pos_of_pos_of_nonneg (div_pos ha_pos hpos₁) (div_nonneg hb hpos₂.le)
    · exact add_pos_of_nonneg_of_pos (div_nonneg ha hpos₁.le) (div_pos (by linarith) hpos₂)
  let t : ℝ := (a / Z₁) / D
  let s : ℝ := (b / Z₂) / D
  have ht0 : 0 ≤ t := div_nonneg (div_nonneg ha hpos₁.le) hD_pos.le
  have hs0 : 0 ≤ s := div_nonneg (div_nonneg hb hpos₂.le) hD_pos.le
  have hts : t + s = 1 := by dsimp only [t, s]; rw [← add_div, div_self hD_pos.ne']
  let h : Y → ℝ := fun y ↦ t * h₁ y + s * h₂ y
  have hm_h : Measurable h := (hm₁.const_mul t).add (hm₂.const_mul s)
  have hlu_h : ∀ y, ℓ y ≤ h y ∧ h y ≤ u y := fun y ↦ ⟨by
    calc ℓ y = t * ℓ y + s * ℓ y := by rw [← add_mul, hts, one_mul]
      _ ≤ t * h₁ y + s * h₂ y := add_le_add
          (mul_le_mul_of_nonneg_left (hlu₁ y).1 ht0)
          (mul_le_mul_of_nonneg_left (hlu₂ y).1 hs0), by
    calc t * h₁ y + s * h₂ y ≤ t * u y + s * u y := add_le_add
          (mul_le_mul_of_nonneg_left (hlu₁ y).2 ht0)
          (mul_le_mul_of_nonneg_left (hlu₂ y).2 hs0)
      _ = u y := by rw [← add_mul, hts, one_mul]⟩
  have hint_h : Integrable h μ :=
    integrable_of_nonneg_le' (fun y ↦ (hℓ0 y).trans (hlu_h y).1) (fun y ↦ (hlu_h y).2) hm_h hu_int
  have hZ_h : ∫ z, h z ∂μ = 1 / D := by
    change ∫ z, t * h₁ z + s * h₂ z ∂μ = 1 / D
    rw [integral_add (hint₁.const_mul t) (hint₂.const_mul s), integral_const_mul,
      integral_const_mul]
    change t * Z₁ + s * Z₂ = 1 / D
    have h1 : t * Z₁ = a / D := by
      dsimp only [t]; rw [div_right_comm, div_mul_cancel₀ _ hpos₁.ne']
    have h2 : s * Z₂ = b / D := by
      dsimp only [s]; rw [div_right_comm, div_mul_cancel₀ _ hpos₂.ne']
    rw [h1, h2, ← add_div, hab]
  have hpos_h : 0 < ∫ z, h z ∂μ := hZ_h ▸ one_div_pos.mpr hD_pos
  let f₁ : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h₁ y / Z₁)
  let f₂ : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h₂ y / Z₂)
  have hmf₁ : Measurable f₁ := (hm₁.div_const Z₁).ennreal_ofReal
  have hmf₂ : Measurable f₂ := (hm₂.div_const Z₂).ennreal_ofReal
  have hdens :
      (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ)) =
        (ENNReal.ofReal a • f₁) + (ENNReal.ofReal b • f₂) := by
    ext y
    have hy₁ : 0 ≤ a * (h₁ y / Z₁) :=
      mul_nonneg ha (div_nonneg ((hℓ0 y).trans (hlu₁ y).1) hpos₁.le)
    have hy₂ : 0 ≤ b * (h₂ y / Z₂) :=
      mul_nonneg hb (div_nonneg ((hℓ0 y).trans (hlu₂ y).1) hpos₂.le)
    have hval : h y / ∫ z, h z ∂μ = a * (h₁ y / Z₁) + b * (h₂ y / Z₂) := by
      rw [hZ_h]
      dsimp only [h, t, s]
      field_simp [hpos₁.ne', hpos₂.ne', hD_pos.ne']
    rw [hval, ENNReal.ofReal_add hy₁ hy₂, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    rfl
  have hmeas_eq :
      ENNReal.ofReal a • μ.withDensity f₁ + ENNReal.ofReal b • μ.withDensity f₂ =
        μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ)) := by
    rw [hdens, withDensity_add_right _ (hmf₂.const_smul _),
      withDensity_smul _ hmf₁, withDensity_smul _ hmf₂]
  refine ⟨mem_intervalOfDensityMeasures_iff.mpr ⟨h, hm_h, hint_h, hlu_h, hpos_h, hmeas_eq⟩, ?_⟩
  intro A
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

/-- Convexity of the measurable-event evaluation image of `intervalOfDensityMeasures μ ℓ u` in
`{A : Set Y // MeasurableSet A} → ℝ`. -/
theorem convex_measureReal_image_intervalOfDensityMeasures {μ : Measure Y} {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hu_int : Integrable u μ) :
    Convex ℝ
      ((fun P : Measure Y ↦ fun A : {A : Set Y // MeasurableSet A} ↦ P.real A.1) ''
        intervalOfDensityMeasures μ ℓ u) := by
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
  obtain ⟨hmem, hreal⟩ := convex_intervalOfDensityMeasures hℓ0 hu_int hP₁ hP₂ ha hb hab
  refine ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂, hmem, ?_⟩
  ext A
  simpa using hreal A.1

/-- Convexity of the full event-probability image `eventFun '' intervalOfDensityMeasures μ ℓ u`
in `Set Y → ℝ` on any measurable space. -/
theorem convex_eventFun_image_intervalOfDensityMeasures {μ : Measure Y} {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hu_int : Integrable u μ) :
    Convex ℝ (eventFun '' intervalOfDensityMeasures μ ℓ u) := by
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
  obtain ⟨hmem, hreal⟩ := convex_intervalOfDensityMeasures hℓ0 hu_int hP₁ hP₂ ha hb hab
  refine ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂, hmem, ?_⟩
  ext A
  simpa using hreal A

private lemma measureReal_eq_toMeasurable_of_le_smul {μ₀ Q : Measure Y} [IsFiniteMeasure μ₀]
    {k : ℝ≥0∞} (hle : ∀ E, MeasurableSet E → Q E ≤ k * μ₀ E) (V : Set Y) :
    Q.real V = Q.real (toMeasurable μ₀ V) := by
  let B : Set Y := toMeasurable μ₀ V
  have hB : MeasurableSet B := measurableSet_toMeasurable μ₀ V
  have hVB : V ⊆ B := subset_toMeasurable μ₀ V
  let C : Set Y := toMeasurable Q V
  have hC : MeasurableSet C := measurableSet_toMeasurable Q V
  have hVC : V ⊆ C := subset_toMeasurable Q V
  have hμBC : μ₀ (B ∩ C) = μ₀ B := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    rw [measure_toMeasurable]
    exact measure_mono (Set.subset_inter hVB hVC)
  have hdisj : Disjoint (B ∩ C) (B \ C) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨_, hxC⟩, _, hnxC⟩ ↦ hnxC hxC
  have hunion : μ₀ B = μ₀ (B ∩ C) + μ₀ (B \ C) := by
    rw [← measure_union hdisj (hB.diff hC), Set.inter_union_sdiff]
  have hdiff0 : μ₀ (B \ C) = 0 := by
    have h0 : μ₀ (B ∩ C) + μ₀ (B \ C) = μ₀ (B ∩ C) + 0 := by
      rw [add_zero, ← hunion, hμBC]
    exact (ENNReal.add_right_inj (measure_ne_top μ₀ (B ∩ C))).mp h0
  have hQ_diff : Q (B \ C) = 0 :=
    nonpos_iff_eq_zero.mp ((hle (B \ C) (hB.diff hC)).trans (by rw [hdiff0, mul_zero]))
  have hQB : Q B = Q V := by
    refine le_antisymm ?_ (measure_mono hVB)
    calc
      Q B = Q (B ∩ C ∪ B \ C) := by rw [Set.inter_union_sdiff]
      _ ≤ Q (B ∩ C) + Q (B \ C) := measure_union_le _ _
      _ = Q (B ∩ C) := by rw [hQ_diff, add_zero]
      _ ≤ Q C := measure_mono Set.inter_subset_right
      _ = Q V := measure_toMeasurable V
  simp [B, measureReal_def, hQB]

private lemma finset_biUnion_finitelyAdditive {m : Set Y → ℝ} (hm0 : m ∅ = 0)
    (hm_add : ∀ {A B}, MeasurableSet A → MeasurableSet B → Disjoint A B → m (A ∪ B) = m A + m B)
    {f : ℕ → Set Y} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f))
    (s : Finset ℕ) :
    m (⋃ i ∈ s, f i) = ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hm0]
  | @insert k t hkt ih =>
    have ht_m : MeasurableSet (⋃ i ∈ t, f i) := Finset.measurableSet_biUnion t fun i _ ↦ hf i
    have hdisj : Disjoint (f k) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd (by rintro rfl; exact hkt hi)
    rw [Finset.set_biUnion_insert, hm_add (hf k) ht_m hdisj, Finset.sum_insert hkt, ih]

private lemma measure_of_finitelyAdditive_le_finiteMeasure {μ₀ : Measure Y} [IsFiniteMeasure μ₀]
    {m : Set Y → ℝ} (hm0 : m ∅ = 0) (hmnn : ∀ A, MeasurableSet A → 0 ≤ m A)
    (hm_le : ∀ A, MeasurableSet A → ENNReal.ofReal (m A) ≤ μ₀ A)
    (hm_add : ∀ {A B}, MeasurableSet A → MeasurableSet B → Disjoint A B → m (A ∪ B) = m A + m B) :
    ∃ ν₀ : Measure Y, ν₀ ≤ μ₀ ∧ ∀ A, MeasurableSet A → ν₀ A = ENNReal.ofReal (m A) := by
  have hmU : ∀ ⦃f : ℕ → Set Y⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
        ENNReal.ofReal (m (⋃ i, f i)) = ∑' i, ENNReal.ofReal (m (f i)) := by
    intro f hf hd
    let U : Set Y := ⋃ i, f i
    have hU_m : MeasurableSet U := MeasurableSet.iUnion hf
    let S : ℕ → Set Y := fun n ↦ ⋃ i ∈ Finset.range n, f i
    have hS_m : ∀ n, MeasurableSet (S n) :=
      fun n ↦ Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hS_sub : ∀ n, S n ⊆ U :=
      fun n ↦ Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i
    have hm_split : ∀ n, m U = (∑ i ∈ Finset.range n, m (f i)) + m (U \ S n) := fun n ↦ by
      have hdisj : Disjoint (S n) (U \ S n) := disjoint_sdiff_self_right
      have hu : S n ∪ (U \ S n) = U := Set.union_sdiff_cancel (hS_sub n)
      conv_lhs => rw [← hu]
      rw [hm_add (hS_m n) (hU_m.diff (hS_m n)) hdisj,
        finset_biUnion_finitelyAdditive hm0 hm_add hf hd]
    have hμ_split : ∀ n,
        (μ₀ U).toReal = (∑ i ∈ Finset.range n, (μ₀ (f i)).toReal) + (μ₀ (U \ S n)).toReal :=
      fun n ↦ by
        have hdisj : Disjoint (S n) (U \ S n) := disjoint_sdiff_self_right
        have hu : S n ∪ (U \ S n) = U := Set.union_sdiff_cancel (hS_sub n)
        have h1 : μ₀ U = μ₀ (S n) + μ₀ (U \ S n) := by
          conv_lhs => rw [← hu]
          exact measure_union hdisj (hU_m.diff (hS_m n))
        have h2 : μ₀ (S n) = ∑ i ∈ Finset.range n, μ₀ (f i) :=
          measure_biUnion_finset (fun i _ j _ hij ↦ hd hij) fun i _ ↦ hf i
        rw [h1, ENNReal.toReal_add (measure_ne_top μ₀ _) (measure_ne_top μ₀ _), h2,
          ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ₀ _]
    have hrem_le : ∀ n, 0 ≤ m (U \ S n) ∧ m (U \ S n) ≤ (μ₀ (U \ S n)).toReal := fun n ↦ by
      have hm_d := hU_m.diff (hS_m n)
      refine ⟨hmnn _ hm_d, ?_⟩
      have hle := ENNReal.toReal_mono (measure_ne_top μ₀ _) (hm_le _ hm_d)
      rwa [ENNReal.toReal_ofReal (hmnn _ hm_d)] at hle
    have htsum_ne : ∑' i, μ₀ (f i) ≠ ⊤ := by
      rw [← measure_iUnion hd hf]
      exact measure_ne_top μ₀ U
    have hsum_μ : Summable (fun i ↦ (μ₀ (f i)).toReal) := ENNReal.summable_toReal htsum_ne
    have htsum_eq : (μ₀ U).toReal = ∑' i, (μ₀ (f i)).toReal := by
      rw [measure_iUnion hd hf, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ₀ _]
    have htend_μ : Tendsto (fun n ↦ (μ₀ (U \ S n)).toReal) atTop (𝓝 0) := by
      have hsub_eq : (fun n ↦ (μ₀ (U \ S n)).toReal) =
          fun n ↦ (μ₀ U).toReal - ∑ i ∈ Finset.range n, (μ₀ (f i)).toReal := by
        ext n; linarith [hμ_split n]
      rw [hsub_eq, ← sub_self (μ₀ U).toReal]
      exact tendsto_const_nhds.sub (htsum_eq ▸ hsum_μ.hasSum.tendsto_sum_nat)
    have htend_rem : Tendsto (fun n ↦ m (U \ S n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_μ
        (fun n ↦ (hrem_le n).1) (fun n ↦ (hrem_le n).2)
    have htend_sum : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, m (f i)) atTop (𝓝 (m U)) := by
      have heq : (fun n ↦ ∑ i ∈ Finset.range n, m (f i)) = fun n ↦ m U - m (U \ S n) := by
        ext n; linarith [hm_split n]
      rw [heq]
      simpa using tendsto_const_nhds.sub htend_rem
    have htend_enn :
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ENNReal.ofReal (m (f i))) atTop
          (𝓝 (ENNReal.ofReal (m U))) := by
      have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp htend_sum
      refine hcomp.congr fun n ↦ ?_
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hmnn (f i) (hf i)
    exact tendsto_nhds_unique htend_enn (ENNReal.tendsto_nat_tsum _)
  let ν₀ : Measure Y := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (m A))
    (by simp [hm0]) hmU
  refine ⟨ν₀, Measure.le_iff.mpr fun A hA ↦ ?_, fun A hA ↦ Measure.ofMeasurable_apply A hA⟩
  rw [Measure.ofMeasurable_apply A hA]
  exact hm_le A hA

private lemma exists_density_of_le_withDensity (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) {F : Set Y → ℝ} {c : ℝ} (hc_pos : 0 < c) (hFuniv : F Set.univ = 1)
    (h_low : ∀ A, MeasurableSet A → ∫ y in A, ℓ y ∂μ ≤ c * F A)
    {ν₀ : Measure Y} (hν₀_le : ν₀ ≤ μ.withDensity (fun y ↦ ENNReal.ofReal (u y)))
    (hν₀_apply : ∀ A, MeasurableSet A → ν₀ A = ENNReal.ofReal (c * F A)) :
    ∃ h : Y → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧
      ∫ z, h z ∂μ = c ∧ 0 < ∫ z, h z ∂μ ∧
      ∀ A, MeasurableSet A →
        (μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))).real A = F A := by
  have hℓ_int : Integrable ℓ μ := integrable_of_nonneg_le' hℓ0 hlu hℓ_m hu_int
  have hu0 : ∀ y, 0 ≤ u y := fun y ↦ (hℓ0 y).trans (hlu y)
  let μ₀ : Measure Y := μ.withDensity (fun y ↦ ENNReal.ofReal (u y))
  have _ : IsFiniteMeasure μ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,
      ← ofReal_integral_eq_lintegral_ofReal hu_int.integrableOn (Filter.Eventually.of_forall hu0)]
    exact ENNReal.ofReal_lt_top⟩
  have _ : IsFiniteMeasure ν₀ :=
    ⟨lt_of_le_of_lt (hν₀_le Set.univ) (measure_lt_top μ₀ Set.univ)⟩
  have habs : ν₀ ≪ μ₀ := Measure.absolutelyContinuous_of_le hν₀_le
  have hrn_le : ν₀.rnDeriv μ₀ ≤ᵐ[μ₀] 1 := Measure.rnDeriv_le_one_of_le hν₀_le
  let r : Y → ℝ := fun y ↦ min 1 (ν₀.rnDeriv μ₀ y).toReal
  have hm_r : Measurable r :=
    measurable_const.min (Measure.measurable_rnDeriv ν₀ μ₀).ennreal_toReal
  have hr0 : ∀ y, 0 ≤ r y := fun y ↦ le_min zero_le_one ENNReal.toReal_nonneg
  have hr1 : ∀ y, r y ≤ 1 := fun y ↦ min_le_left 1 _
  have hr_ae : (fun y ↦ ENNReal.ofReal (r y)) =ᵐ[μ₀] ν₀.rnDeriv μ₀ := by
    filter_upwards [hrn_le] with y hy
    have hne : ν₀.rnDeriv μ₀ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
    have hle1 : (ν₀.rnDeriv μ₀ y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy
    dsimp only [r]
    rw [min_eq_right hle1, ENNReal.ofReal_toReal hne]
  let h₀ : Y → ℝ := fun y ↦ u y * r y
  have hm_h₀ : Measurable h₀ := hu_m.mul hm_r
  have hh₀_0 : ∀ y, 0 ≤ h₀ y := fun y ↦ mul_nonneg (hu0 y) (hr0 y)
  have hh₀_u : ∀ y, h₀ y ≤ u y := fun y ↦ mul_le_of_le_one_right (hu0 y) (hr1 y)
  have hh₀_int : Integrable h₀ μ := integrable_of_nonneg_le' hh₀_0 hh₀_u hm_h₀ hu_int
  have hν₀_eq : ν₀ = μ.withDensity (fun y ↦ ENNReal.ofReal (h₀ y)) := by
    calc
      ν₀ = μ₀.withDensity (ν₀.rnDeriv μ₀) := (Measure.withDensity_rnDeriv_eq ν₀ μ₀ habs).symm
      _ = μ₀.withDensity (fun y ↦ ENNReal.ofReal (r y)) := (withDensity_congr_ae hr_ae).symm
      _ = μ.withDensity ((fun y ↦ ENNReal.ofReal (u y)) * fun y ↦ ENNReal.ofReal (r y)) :=
        (withDensity_mul μ hu_m.ennreal_ofReal hm_r.ennreal_ofReal).symm
      _ = μ.withDensity (fun y ↦ ENNReal.ofReal (h₀ y)) := by
        congr 1; ext y; exact (ENNReal.ofReal_mul (hu0 y)).symm
  have h_nn : ∀ A, MeasurableSet A → 0 ≤ c * F A := fun A hA ↦
    (setIntegral_nonneg hA fun y _ ↦ hℓ0 y).trans (h_low A hA)
  have hh₀_setInt : ∀ A, MeasurableSet A → ∫ y in A, h₀ y ∂μ = c * F A := fun A hA ↦ by
    have henn : ENNReal.ofReal (∫ y in A, h₀ y ∂μ) = ENNReal.ofReal (c * F A) := by
      rw [ofReal_integral_eq_lintegral_ofReal hh₀_int.integrableOn
          (Filter.Eventually.of_forall hh₀_0),
        ← withDensity_apply _ hA, ← hν₀_eq, hν₀_apply A hA]
    have hto := congrArg ENNReal.toReal henn
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ hh₀_0 y),
      ENNReal.toReal_ofReal (h_nn A hA)] at hto
  have hℓ_le_ae : ℓ ≤ᵐ[μ] h₀ :=
    ae_le_of_forall_setIntegral_le hℓ_int hh₀_int fun s hs _ ↦
      (h_low s hs).trans_eq (hh₀_setInt s hs).symm
  let h : Y → ℝ := fun y ↦ max (ℓ y) (h₀ y)
  have hm_h : Measurable h := hℓ_m.max hm_h₀
  have hh_lu' : ∀ y, ℓ y ≤ h y ∧ h y ≤ u y :=
    fun y ↦ ⟨le_max_left _ _, max_le (hlu y) (hh₀_u y)⟩
  have hh_ae : h =ᵐ[μ] h₀ := hℓ_le_ae.mono fun y hy ↦ max_eq_right hy
  have hh_int' : Integrable h μ :=
    integrable_of_nonneg_le' (fun y ↦ (hℓ0 y).trans (hh_lu' y).1) (fun y ↦ (hh_lu' y).2)
      hm_h hu_int
  have hh_setInt : ∀ A, MeasurableSet A → ∫ y in A, h y ∂μ = c * F A := fun A hA ↦ by
    rw [integral_congr_ae (ae_restrict_of_ae hh_ae)]
    exact hh₀_setInt A hA
  have hZ_eq : ∫ z, h z ∂μ = c := by
    rw [← setIntegral_univ, hh_setInt Set.univ MeasurableSet.univ, hFuniv, mul_one]
  have hh_pos' : 0 < ∫ z, h z ∂μ := hZ_eq ▸ hc_pos
  refine ⟨h, hm_h, hh_int', hh_lu', hZ_eq, hh_pos', fun A hA ↦ ?_⟩
  rw [measureReal_withDensity_normalized' (fun y ↦ (hℓ0 y).trans (hh_lu' y).1) hh_int'
    hh_pos' hA, hh_setInt A hA, hZ_eq, mul_div_cancel_left₀ _ hc_pos.ne']

/-- On any measurable space `(Y, μ)` with `0 ≤ ℓ ≤ u`, `ℓ, u` measurable, `u` integrable, and
`0 < ∫ z, ℓ z ∂μ`, the event-probability image `eventFun '' intervalOfDensityMeasures μ ℓ u` is
closed in `Set Y → ℝ` under setwise probability convergence. -/
theorem isClosed_eventFun_image_intervalOfDensityMeasures (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) :
    IsClosed (eventFun '' intervalOfDensityMeasures μ ℓ u) := by
  classical
  let credSet : Set (Measure Y) := intervalOfDensityMeasures μ ℓ u
  have hℓ_int : Integrable ℓ μ := integrable_of_nonneg_le' hℓ0 hlu hℓ_m hu_int
  have hu0 : ∀ y, 0 ≤ u y := fun y ↦ (hℓ0 y).trans (hlu y)
  let μ₀ : Measure Y := μ.withDensity (fun y ↦ ENNReal.ofReal (u y))
  have hμ₀_apply : ∀ A, MeasurableSet A → μ₀ A = ENNReal.ofReal (∫ y in A, u y ∂μ) :=
    fun A hA ↦ by
      rw [withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal hu_int.integrableOn
          (Filter.Eventually.of_forall hu0)]
  have _ : IsFiniteMeasure μ₀ :=
    ⟨by rw [hμ₀_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hQ_toMeas : ∀ Q ∈ credSet, ∀ V : Set Y, Q.real V = Q.real (toMeasurable μ₀ V) := by
    intro Q hQ V
    obtain ⟨fQ, _, _, hfQ_lu, hfQ_pos, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hQ
    refine measureReal_eq_toMeasurable_of_le_smul (k := ENNReal.ofReal (∫ z, fQ z ∂μ)⁻¹)
      (fun E hE ↦ ?_) V
    rw [withDensity_apply _ hE, withDensity_apply _ hE,
      ← lintegral_const_mul _ hu_m.ennreal_ofReal]
    refine setLIntegral_mono' hE fun y _ ↦ ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hfQ_pos.le)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hfQ_lu y).2) bot_le
  rw [isClosed_iff_ultrafilter]
  intro F 𝒰 h𝒰_nhds h𝓟_mem
  let Feas : (Set Y → ℝ) → (Y → ℝ) → Prop := fun G h ↦
    Measurable h ∧ Integrable h μ ∧ (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∫ z, h z ∂μ ∧
      eventFun (μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))) = G
  let h_of : (Set Y → ℝ) → (Y → ℝ) :=
    fun G ↦ if hex : ∃ h, Feas G h then Classical.choose hex else ℓ
  have hh_spec : ∀ G, Measurable (h_of G) ∧ Integrable (h_of G) μ ∧
      (∀ y, ℓ y ≤ h_of G y ∧ h_of G y ≤ u y) ∧ 0 < ∫ z, h_of G z ∂μ := fun G ↦ by
    dsimp only [h_of]
    split_ifs with hex
    · obtain ⟨hm, hi, hlu', hp, _⟩ := Classical.choose_spec hex
      exact ⟨hm, hi, hlu', hp⟩
    · exact ⟨hℓ_m, hℓ_int, fun y ↦ ⟨le_rfl, hlu y⟩, hℓ_pos⟩
  let Z_of : (Set Y → ℝ) → ℝ := fun G ↦ ∫ z, h_of G z ∂μ
  let P_of : (Set Y → ℝ) → Measure Y :=
    fun G ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (h_of G y / Z_of G))
  have hP_of_mem : ∀ G, P_of G ∈ credSet := fun G ↦
    mem_intervalOfDensityMeasures_iff.mpr
      ⟨h_of G, (hh_spec G).1, (hh_spec G).2.1, (hh_spec G).2.2.1, (hh_spec G).2.2.2, rfl⟩
  have hP_of_prob : ∀ G, IsProbabilityMeasure (P_of G) :=
    fun G ↦ isProbabilityMeasure_of_mem_intervalOfDensityMeasures hℓ0 (hP_of_mem G)
  have h_ev : ∀ᶠ G in (𝒰 : Filter (Set Y → ℝ)), eventFun (P_of G) = G := by
    filter_upwards [h𝓟_mem] with G hG
    obtain ⟨Q, hQ, rfl⟩ := hG
    obtain ⟨fQ, hmQ, hiQ, hluQ, hpQ, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hQ
    have hex : ∃ h, Feas (eventFun (μ.withDensity (fun y ↦ ENNReal.ofReal (fQ y / ∫ z, fQ z ∂μ))))
        h := ⟨fQ, hmQ, hiQ, hluQ, hpQ, rfl⟩
    have h_eq : h_of (eventFun (μ.withDensity (fun y ↦ ENNReal.ofReal (fQ y / ∫ z, fQ z ∂μ)))) =
        Classical.choose hex := by dsimp only [h_of]; simp [hex]
    dsimp only [P_of, Z_of]
    rw [h_eq]
    exact (Classical.choose_spec hex).2.2.2.2
  have htend_V : ∀ V : Set Y,
      Tendsto (fun G ↦ (P_of G).real V) (𝒰 : Filter (Set Y → ℝ)) (𝓝 (F V)) := fun V ↦ by
    have hG_tend : Tendsto (fun G : Set Y → ℝ ↦ G V) (𝒰 : Filter (Set Y → ℝ)) (𝓝 (F V)) :=
      ((continuous_apply V).tendsto F).mono_left h𝒰_nhds
    exact hG_tend.congr' (h_ev.mono fun G hG ↦ by
      dsimp only
      conv_lhs => rw [← hG, eventFun_apply])
  let I : Set ℝ := Set.Icc (∫ z, ℓ z ∂μ) (∫ z, u z ∂μ)
  have hI_mem : I ∈ (𝒰.map Z_of : Ultrafilter ℝ) := by
    change Z_of ⁻¹' I ∈ (𝒰 : Filter (Set Y → ℝ))
    exact Filter.univ_mem' fun G ↦
      ⟨integral_mono hℓ_int (hh_spec G).2.1 fun y ↦ ((hh_spec G).2.2.1 y).1,
        integral_mono (hh_spec G).2.1 hu_int fun y ↦ ((hh_spec G).2.2.1 y).2⟩
  obtain ⟨c, hc_mem, hc_nhds⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc
    (𝒰.map Z_of) hI_mem
  have htend_Z : Tendsto Z_of (𝒰 : Filter (Set Y → ℝ)) (𝓝 c) := hc_nhds
  have hc_pos : 0 < c := lt_of_lt_of_le hℓ_pos hc_mem.1
  have htend_int : ∀ A, MeasurableSet A →
      Tendsto (fun G ↦ ∫ y in A, h_of G y ∂μ) (𝒰 : Filter (Set Y → ℝ)) (𝓝 (c * F A)) :=
    fun A hA ↦ by
      refine (htend_Z.mul (htend_V A)).congr fun G ↦ ?_
      dsimp only [P_of]
      rw [measureReal_withDensity_normalized'
        (fun y ↦ (hℓ0 y).trans ((hh_spec G).2.2.1 y).1) (hh_spec G).2.1 (hh_spec G).2.2.2 hA]
      exact mul_div_cancel₀ _ (hh_spec G).2.2.2.ne'
  have hF0 : F ∅ = 0 :=
    tendsto_nhds_unique (htend_V ∅) (by simp only [measureReal_empty, tendsto_const_nhds])
  have hFuniv : F Set.univ = 1 := by
    refine tendsto_nhds_unique (htend_V Set.univ) ?_
    have h1 : (fun G ↦ (P_of G).real Set.univ) = fun _ ↦ 1 := by
      ext G; have _ := hP_of_prob G; exact probReal_univ
    rw [h1]
    exact tendsto_const_nhds
  have h_low : ∀ A, MeasurableSet A → ∫ y in A, ℓ y ∂μ ≤ c * F A := fun A hA ↦
    ge_of_tendsto' (htend_int A hA) fun G ↦
      setIntegral_mono_on hℓ_int.integrableOn (hh_spec G).2.1.integrableOn hA
        fun y _ ↦ ((hh_spec G).2.2.1 y).1
  have h_up : ∀ A, MeasurableSet A → c * F A ≤ ∫ y in A, u y ∂μ := fun A hA ↦
    le_of_tendsto' (htend_int A hA) fun G ↦
      setIntegral_mono_on (hh_spec G).2.1.integrableOn hu_int.integrableOn hA
        fun y _ ↦ ((hh_spec G).2.2.1 y).2
  have h_nn : ∀ A, MeasurableSet A → 0 ≤ c * F A := fun A hA ↦
    (setIntegral_nonneg hA fun y _ ↦ hℓ0 y).trans (h_low A hA)
  have h_add : ∀ {A B}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      c * F (A ∪ B) = c * F A + c * F B := fun {A B} hA hB hd ↦ by
    have hF_u : F (A ∪ B) = F A + F B := by
      refine tendsto_nhds_unique (htend_V (A ∪ B)) ?_
      have heq : (fun G ↦ (P_of G).real (A ∪ B)) =
          fun G ↦ (P_of G).real A + (P_of G).real B := by
        ext G
        have _ := hP_of_prob G
        exact measureReal_union hd hB
      rw [heq]
      exact (htend_V A).add (htend_V B)
    rw [hF_u, mul_add]
  obtain ⟨ν₀, hν₀_le, hν₀_apply⟩ := measure_of_finitelyAdditive_le_finiteMeasure
    (μ₀ := μ₀) (m := fun A ↦ c * F A) (by rw [hF0, mul_zero]) h_nn
    (fun A hA ↦ by rw [hμ₀_apply A hA]; exact ENNReal.ofReal_le_ofReal (h_up A hA)) h_add
  obtain ⟨h, hm_h, hh_int', hh_lu', _, hh_pos', hP_apply⟩ :=
    exists_density_of_le_withDensity μ hℓ0 hlu hℓ_m hu_m hu_int hc_pos hFuniv h_low hν₀_le
      hν₀_apply
  let P : Measure Y := μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))
  have hP_mem : P ∈ credSet :=
    mem_intervalOfDensityMeasures_iff.mpr ⟨h, hm_h, hh_int', hh_lu', hh_pos', rfl⟩
  refine ⟨P, hP_mem, ?_⟩
  ext V
  let B : Set Y := toMeasurable μ₀ V
  have hFB : F V = F B := by
    refine tendsto_nhds_unique (htend_V V) ?_
    have heq : (fun G ↦ (P_of G).real V) = fun G ↦ (P_of G).real B := by
      ext G; exact hQ_toMeas (P_of G) (hP_of_mem G) V
    rw [heq]
    exact htend_V B
  rw [eventFun_apply, hQ_toMeas P hP_mem V, hP_apply B (measurableSet_toMeasurable μ₀ V), hFB]

/-- On any measurable space `(Y, μ)` with `0 ≤ ℓ ≤ u`, `ℓ, u` measurable, `u` integrable, and
`0 < ∫ z, ℓ z ∂μ`, `intervalOfDensityMeasures μ ℓ u` is a credal set (`IsCredalSet`). -/
theorem isCredalSet_intervalOfDensityMeasures (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) :
    IsCredalSet (intervalOfDensityMeasures μ ℓ u) :=
  isCredalSet_iff.mpr
    ⟨fun _ hP ↦ isProbabilityMeasure_of_mem_intervalOfDensityMeasures hℓ0 hP,
      isClosed_eventFun_image_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos,
      convex_eventFun_image_intervalOfDensityMeasures hℓ0 hu_int⟩

/-- On any measurable space `(Y, μ)` with `0 ≤ ℓ ≤ u`, `ℓ, u` measurable, `u` integrable, and
`0 < ∫ z, ℓ z ∂μ`, `intervalOfDensityMeasures μ ℓ u` forms a credal set whose lower and upper
probabilities on every measurable event `A` are given by the integral ratio formulas
`(∫_A ℓ ∂μ) / (∫_A ℓ ∂μ + ∫_{Aᶜ} u ∂μ)` and `(∫_A u ∂μ) / (∫_A u ∂μ + ∫_{Aᶜ} ℓ ∂μ)`. -/
theorem prop_cred_int_intervalOfDensityMeasures (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) :
    IsCredalSet (intervalOfDensityMeasures μ ℓ u) ∧
      (∀ {A : Set Y}, MeasurableSet A →
        lowerProb (intervalOfDensityMeasures μ ℓ u) A =
          (∫ y in A, ℓ y ∂μ) / ((∫ y in A, ℓ y ∂μ) + (∫ y in Aᶜ, u y ∂μ))) ∧
      (∀ {A : Set Y}, MeasurableSet A →
        upperProb (intervalOfDensityMeasures μ ℓ u) A =
          (∫ y in A, u y ∂μ) / ((∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ))) :=
  ⟨isCredalSet_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos,
    fun hA ↦ lowerProb_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos hA,
    fun hA ↦ upperProb_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos hA⟩

end GeneralIntervalCredal

section SectionFiveTwoVariance

section CategoricalVariance

/-- Numerical 1-based class index `catIndex j = (j : ℝ) + 1` mapping `Fin k` into `{1, ..., k}`. -/
def catIndex {k : ℕ} (j : Fin k) : ℝ := (j : ℝ) + 1

/-- Definitional unfolding of `catIndex`. -/
lemma catIndex_def {k : ℕ} (j : Fin k) : catIndex j = (j : ℝ) + 1 := by rfl

/-- Pointwise evaluation of `catIndex`. -/
@[simp, grind =] lemma catIndex_apply {k : ℕ} (j : Fin k) : catIndex j = (j : ℝ) + 1 := by rfl

/-- Every `catIndex j` (`j : Fin k`) lies in `[1, k]`. -/
lemma catIndex_mem_Icc {k : ℕ} (j : Fin k) :
    catIndex j ∈ Set.Icc (1 : ℝ) (k : ℝ) := by
  have hj_lt : (j : ℕ) + 1 ≤ k := j.isLt
  have hj_cast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_lt
  exact ⟨by simp [catIndex_apply], hj_cast⟩

/-- Finite-sum formula for the variance of `f : Y → ℝ` under `categoricalMeasure π`. -/
theorem variance_categoricalMeasure {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) (f : Y → ℝ) :
    Var[f; categoricalMeasure π] =
      ∑ y : Y, (π.weights y : ℝ) * (f y - ∑ z : Y, (π.weights z : ℝ) * f z) ^ 2 := by
  rw [variance_eq_integral (AEMeasurable.of_discrete)]
  simp_rw [integral_categoricalMeasure, smul_eq_mul]

/-- Second-moment expansion of `Var[f; categoricalMeasure π]`. -/
theorem variance_categoricalMeasure_eq_sub {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) (f : Y → ℝ) :
    Var[f; categoricalMeasure π] =
      ∑ y : Y, (f y) ^ 2 * (π.weights y : ℝ) - (∑ y : Y, f y * (π.weights y : ℝ)) ^ 2 := by
  rw [variance_categoricalMeasure]
  let m : ℝ := ∑ z : Y, (π.weights z : ℝ) * f z
  have hm_eq : (∑ z : Y, f z * (π.weights z : ℝ)) = m :=
    Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  rw [hm_eq]
  change (∑ y : Y, (π.weights y : ℝ) * (f y - m) ^ 2) =
    ∑ y : Y, (f y) ^ 2 * (π.weights y : ℝ) - m ^ 2
  have hexp : ∀ y : Y, (π.weights y : ℝ) * (f y - m) ^ 2 =
      (f y) ^ 2 * (π.weights y : ℝ) - 2 * m * ((π.weights y : ℝ) * f y) +
        m ^ 2 * (π.weights y : ℝ) := fun y ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [StdSimplex.sum_coe_weights]
  change (∑ y : Y, (f y) ^ 2 * (π.weights y : ℝ)) - 2 * m * m + m ^ 2 * 1 =
    (∑ y : Y, (f y) ^ 2 * (π.weights y : ℝ)) - m ^ 2
  ring

/-- Variance of a 1-indexed Categorical random variable on `{1, ..., k}` equals
$\sum_{j=1}^k j^2 \pi'_j - (\sum_{j=1}^k j \pi'_j)^2$. -/
theorem variance_catIndex_eq {k : ℕ} [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)]
    (π : StdSimplex ℝ≥0 (Fin k)) :
    Var[catIndex; categoricalMeasure π] =
      ∑ j : Fin k, (catIndex j) ^ 2 * (π.weights j : ℝ) -
        (∑ j : Fin k, catIndex j * (π.weights j : ℝ)) ^ 2 :=
  variance_categoricalMeasure_eq_sub π catIndex

/-- Variance is invariant under shifting between 0-based `Fin k` indices and 1-based `catIndex`. -/
theorem variance_finVal_eq_variance_catIndex {k : ℕ} [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] (π : StdSimplex ℝ≥0 (Fin k)) :
    Var[fun j : Fin k ↦ (j : ℝ); categoricalMeasure π] = Var[catIndex; categoricalMeasure π] := by
  have heq : (catIndex : Fin k → ℝ) = fun j : Fin k ↦ (j : ℝ) + 1 := rfl
  rw [heq, variance_add_const
    (Measurable.of_discrete (f := fun j : Fin k ↦ (j : ℝ))).aestronglyMeasurable 1]

/-- **Sharp Popoviciu upper bound on Categorical variance**: for every `k : ℕ` and every
`π : StdSimplex ℝ≥0 (Fin k)`, $\mathbb{V}[\tilde{Y}] \le (k - 1)^2 / 4$. -/
theorem variance_catIndex_le_popoviciu {k : ℕ} [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] (π : StdSimplex ℝ≥0 (Fin k)) :
    Var[catIndex; categoricalMeasure π] ≤ ((k : ℝ) - 1) ^ 2 / 4 := by
  rw [variance_categoricalMeasure]
  have hbd := finset_variance_le_sq_of_bounded (s := (Finset.univ : Finset (Fin k)))
    (p := fun j ↦ (π.weights j : ℝ)) (X := catIndex) (a := (1 : ℝ)) (b := (k : ℝ))
    (fun j _ ↦ (π.weights j).coe_nonneg) π.sum_coe_weights
    (fun j _ ↦ catIndex_mem_Icc j)
  have hr : ((k : ℝ) - 1) ^ 2 / 4 = (((k : ℝ) - 1) / 2) ^ 2 := by ring
  rwa [hr]

/-- **Popoviciu equality characterization for Categorical variance**: for `k ≥ 2`,
$\mathbb{V}[\tilde{Y}] = (k - 1)^2 / 4$ holds if and only if $\pi_0 = 1/2$ and $\pi_{k-1} = 1/2$. -/
theorem variance_catIndex_eq_popoviciu_iff {k : ℕ} (hk : 2 ≤ k) [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] (π : StdSimplex ℝ≥0 (Fin k)) :
    Var[catIndex; categoricalMeasure π] = ((k : ℝ) - 1) ^ 2 / 4 ↔
      (π.weights ⟨0, by omega⟩ : ℝ) = 1 / 2 ∧
        (π.weights ⟨k - 1, by omega⟩ : ℝ) = 1 / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hlt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  rw [variance_categoricalMeasure, show ((k : ℝ) - 1) ^ 2 / 4 = (((k : ℝ) - 1) / 2) ^ 2 by ring]
  have hiff := finset_variance_eq_sq_of_bounded_iff hlt (s := (Finset.univ : Finset (Fin k)))
    (p := fun j ↦ (π.weights j : ℝ)) (X := catIndex)
    (fun j _ ↦ (π.weights j).coe_nonneg) π.sum_coe_weights
    (fun j _ ↦ catIndex_mem_Icc j)
  have hsum0 :
      (∑ i : Fin k, Set.indicator {j | catIndex j = 1} (fun j ↦ (π.weights j : ℝ)) i) =
        (π.weights ⟨0, by omega⟩ : ℝ) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [catIndex_apply]
    · intro b _ hb
      refine Set.indicator_of_notMem ?_ _
      intro hmem
      have hcast : ((b : ℕ) : ℝ) = 0 := by
        have := hmem
        simp only [Set.mem_ofPred_eq, catIndex_apply] at this
        linarith
      exact hb (Fin.ext (Nat.cast_eq_zero.mp hcast))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsumk :
      (∑ i : Fin k, Set.indicator {j | catIndex j = (k : ℝ)} (fun j ↦ (π.weights j : ℝ)) i) =
        (π.weights ⟨k - 1, by omega⟩ : ℝ) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · refine Set.indicator_of_mem ?_ _
      simp only [Set.mem_ofPred_eq, catIndex_apply]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      exact hcast
    · intro b _ hb
      refine Set.indicator_of_notMem ?_ _
      intro hmem
      have hcast : ((b : ℕ) + 1 : ℝ) = (k : ℝ) := by simpa [catIndex_apply] using hmem
      have hnat : (b : ℕ) + 1 = k := by exact_mod_cast hcast
      have hne : (b : ℕ) ≠ k - 1 := by simpa [Fin.ext_iff] using hb
      exact absurd (by omega : (b : ℕ) = k - 1) hne
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum0, hsumk] at hiff
  exact hiff

end CategoricalVariance

section IDECUncertaintyDecomposition

variable {k : ℕ} [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)]

/-- Variance-based aleatoric uncertainty $\mathrm{AU}[\mathcal{I}(\ell, (1+d)\ell)] =
\mathbb{V}[\tilde{Y}]$ under `categoricalMeasure π`. -/
def idecAU (π : StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  Var[catIndex; categoricalMeasure π]

omit [MeasurableSingletonClass (Fin k)] in
/-- Definitional unfolding of `idecAU`. -/
lemma idecAU_def (π : StdSimplex ℝ≥0 (Fin k)) :
    idecAU π = Var[catIndex; categoricalMeasure π] := by rfl

/-- Variance-based total uncertainty $\mathrm{TU}[\mathcal{I}(\ell, (1+d)\ell)] =
\mathbb{V}[(1+d)\tilde{Y}]$ under `categoricalMeasure π`. -/
def idecTU (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) : ℝ :=
  Var[(1 + d) • (catIndex : Fin k → ℝ); categoricalMeasure π]

omit [MeasurableSingletonClass (Fin k)] in
/-- Definitional unfolding of `idecTU`. -/
lemma idecTU_def (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecTU π d = Var[(1 + d) • (catIndex : Fin k → ℝ); categoricalMeasure π] := by rfl

/-- Variance-based epistemic uncertainty $\mathrm{EU}[\mathcal{I}(\ell, (1+d)\ell)] =
\mathbb{V}[(1+d)\tilde{Y}] - \mathbb{V}[\tilde{Y}]$ under `categoricalMeasure π`. -/
def idecEU (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) : ℝ :=
  idecTU π d - idecAU π

omit [MeasurableSingletonClass (Fin k)] in
/-- Definitional unfolding of `idecEU`. -/
lemma idecEU_def (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecEU π d = idecTU π d - idecAU π := by rfl

omit [MeasurableSingletonClass (Fin k)] in
/-- Additive variance-based uncertainty decomposition `idecTU π d = idecAU π + idecEU π d`. -/
theorem idecTU_eq_idecAU_add_idecEU (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecTU π d = idecAU π + idecEU π d := by
  rw [idecEU_def]; ring

omit [MeasurableSingletonClass (Fin k)] in
/-- Quadratic scaling identity $\mathbb{V}[(1+d)\tilde{Y}] = (1+d)^2 \mathbb{V}[\tilde{Y}]$. -/
theorem idecTU_eq_sq_mul_idecAU (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecTU π d = (1 + d) ^ 2 * idecAU π := by
  rw [idecTU_def, idecAU_def, variance_smul]

omit [MeasurableSingletonClass (Fin k)] in
/-- Epistemic variance identity $\mathbb{V}[(1+d)\tilde{Y}] - \mathbb{V}[\tilde{Y}] =
(d^2 + 2d)\mathbb{V}[\tilde{Y}]$. -/
theorem idecEU_eq_mul_idecAU (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecEU π d = (d ^ 2 + 2 * d) * idecAU π := by
  rw [idecEU_def, idecTU_eq_sq_mul_idecAU]; ring

omit [MeasurableSingletonClass (Fin k)] in
/-- Nonnegativity of `idecAU`. -/
lemma idecAU_nonneg (π : StdSimplex ℝ≥0 (Fin k)) : 0 ≤ idecAU π :=
  variance_nonneg _ _

omit [MeasurableSingletonClass (Fin k)] in
/-- Nonnegativity of `idecTU`. -/
lemma idecTU_nonneg (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) : 0 ≤ idecTU π d :=
  variance_nonneg _ _

omit [MeasurableSingletonClass (Fin k)] in
/-- Nonnegativity of `idecEU` for `0 ≤ d`. -/
lemma idecEU_nonneg (π : StdSimplex ℝ≥0 (Fin k)) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ idecEU π d := by
  rw [idecEU_eq_mul_idecAU]
  exact mul_nonneg (by nlinarith) (idecAU_nonneg π)

omit [MeasurableSingletonClass (Fin k)] in
/-- When `0 ≤ d` and `0 < idecAU π`, the aleatoric-to-total variance ratio satisfies
`idecAU π / idecTU π d = ((1 + d) ^ 2)⁻¹`. -/
theorem idecAU_div_idecTU (π : StdSimplex ℝ≥0 (Fin k)) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < idecAU π) :
    idecAU π / idecTU π d = (1 + d) ^ (-2 : ℤ) := by
  rw [idecTU_eq_sq_mul_idecAU, zpow_neg, zpow_two]
  have h1d : 1 + d ≠ 0 := by linarith
  field_simp [hpos.ne', h1d]

/-- Popoviciu upper bound on `idecTU`. -/
theorem idecTU_le_popoviciu (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    idecTU π d ≤ (1 + d) ^ 2 * ((k : ℝ) - 1) ^ 2 / 4 := by
  rw [idecTU_eq_sq_mul_idecAU]
  have hbd := mul_le_mul_of_nonneg_left (variance_catIndex_le_popoviciu π) (sq_nonneg (1 + d))
  rw [idecAU_def]
  linarith

end IDECUncertaintyDecomposition

section ExampleEntropyComparison

private lemma logb_two_lt_div_of_pow_lt {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hpow : x ^ q * (2 : ℝ) ^ p < 1) :
    Real.logb 2 x < -((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx]
  have hinv : x ^ q < (1 : ℝ) / (2 : ℝ) ^ p := (lt_div_iff₀ (by positivity)).mpr hpow
  have hpow_lt : x ^ q < ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    rw [← Real.rpow_natCast (2 ^ (-((p : ℝ) / (q : ℝ)))), ← Real.rpow_mul (by norm_num)]
    have hexp : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) := by field_simp [hq0]
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simpa [one_div] using hinv
  exact (pow_lt_pow_iff_left₀ hx.le (by positivity) hq.ne').mp hpow_lt

private lemma div_lt_logb_two_of_pow_gt {x : ℝ} {p : ℤ} {q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hpow : (2 : ℝ) ^ p < x ^ q) :
    ((p : ℝ) / (q : ℝ)) < Real.logb 2 x := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx]
  have hpow_lt : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q < x ^ q := by
    rw [← Real.rpow_natCast (2 ^ ((p : ℝ) / (q : ℝ))), ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hq0, Real.rpow_intCast]
    exact hpow
  exact (pow_lt_pow_iff_left₀ (by positivity) hx.le hq.ne').mp hpow_lt

/-- For `exIntSimplex = (0.7, 0.2, 0.08, 0.02)` and `exIntD = 1.58`, the base-2 Shannon entropy
satisfies `1.22 < H(ℓ)`, whereas applying `-∑_j u_j log₂ u_j` to the unnormalized upper measure
`u = (1 + 1.58) ℓ` yields a strictly negative value `< -0.35`. -/
theorem exInt_entropy_gt_and_scaled_neg :
    122 / 100 < shannonEntropyBase2 (categoricalMeasure exIntSimplex) ∧
      -(∑ y : Fin 4, ((1 + exIntD) * (exIntSimplex.weights y : ℝ)) *
          Real.logb 2 ((1 + exIntD) * (exIntSimplex.weights y : ℝ))) < -(35 / 100) := by
  have hℓ0 : Real.logb 2 (7 / 10 : ℝ) < -(19 / 37 : ℝ) := by
    simpa using logb_two_lt_div_of_pow_lt (x := (7 / 10 : ℝ)) (p := 19) (q := 37)
      (by norm_num) (by norm_num) (by norm_num)
  have hℓ1 : Real.logb 2 (2 / 10 : ℝ) < -(30 / 13 : ℝ) := by
    simpa using logb_two_lt_div_of_pow_lt (x := (2 / 10 : ℝ)) (p := 30) (q := 13)
      (by norm_num) (by norm_num) (by norm_num)
  have hℓ2 : Real.logb 2 (8 / 100 : ℝ) < -(18 / 5 : ℝ) := by
    simpa using logb_two_lt_div_of_pow_lt (x := (8 / 100 : ℝ)) (p := 18) (q := 5)
      (by norm_num) (by norm_num) (by norm_num)
  have hℓ3 : Real.logb 2 (2 / 100 : ℝ) < -(28 / 5 : ℝ) := by
    simpa using logb_two_lt_div_of_pow_lt (x := (2 / 100 : ℝ)) (p := 28) (q := 5)
      (by norm_num) (by norm_num) (by norm_num)
  have hH_gt : 122 / 100 < shannonEntropyBase2 (categoricalMeasure exIntSimplex) := by
    rw [shannonEntropyBase2_categoricalMeasure, Fin.sum_univ_four]
    have hd_val : (1 + exIntD) = 258 / 100 := by
      have : exIntD = 158 / 100 := exIntD_def
      linarith
    have h0 : (exIntSimplex.weights 0 : ℝ) = 7 / 10 := by
      have h := exInt_upper_eq 0
      rw [hd_val] at h
      simp only [Matrix.cons_val_zero] at h
      linarith
    have h1 : (exIntSimplex.weights 1 : ℝ) = 2 / 10 := by
      have h := exInt_upper_eq 1
      rw [hd_val] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have h2 : (exIntSimplex.weights 2 : ℝ) = 8 / 100 := by
      have h := exInt_upper_eq 2
      rw [hd_val] at h
      simp only [Matrix.cons_val] at h
      linarith
    have h3 : (exIntSimplex.weights 3 : ℝ) = 2 / 100 := by
      have h := exInt_upper_eq 3
      rw [hd_val] at h
      simp only [Matrix.cons_val] at h
      linarith
    rw [h0, h1, h2, h3]
    nlinarith
  have hu0 : (23 / 27 : ℝ) < Real.logb 2 (1806 / 1000 : ℝ) := by
    simpa using div_lt_logb_two_of_pow_gt (x := (1806 / 1000 : ℝ)) (p := 23) (q := 27)
      (by norm_num) (by norm_num) (by norm_num)
  have hu1 : ((-22 : ℤ) : ℝ) / (23 : ℕ) < Real.logb 2 (516 / 1000 : ℝ) :=
    div_lt_logb_two_of_pow_gt (x := (516 / 1000 : ℝ)) (p := -22) (q := 23)
      (by norm_num) (by norm_num) (by norm_num)
  have hu2 : ((-41 : ℤ) : ℝ) / (18 : ℕ) < Real.logb 2 (2064 / 10000 : ℝ) :=
    div_lt_logb_two_of_pow_gt (x := (2064 / 10000 : ℝ)) (p := -41) (q := 18)
      (by norm_num) (by norm_num) (by norm_num)
  have hu3 : ((-43 : ℤ) : ℝ) / (10 : ℕ) < Real.logb 2 (516 / 10000 : ℝ) :=
    div_lt_logb_two_of_pow_gt (x := (516 / 10000 : ℝ)) (p := -43) (q := 10)
      (by norm_num) (by norm_num) (by norm_num)
  norm_num at hu1 hu2 hu3
  have hH_neg : -(∑ y : Fin 4, ((1 + exIntD) * (exIntSimplex.weights y : ℝ)) *
      Real.logb 2 ((1 + exIntD) * (exIntSimplex.weights y : ℝ))) < -(35 / 100) := by
    rw [Fin.sum_univ_four, exInt_upper_eq 0, exInt_upper_eq 1, exInt_upper_eq 2, exInt_upper_eq 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  exact ⟨hH_gt, hH_neg⟩

end ExampleEntropyComparison

end SectionFiveTwoVariance

section UniformVarianceAndAlgorithmTwo

section UniformCategoricalVariance

/-- Discrete uniform probability simplex point `1 / k` on `Fin k` for `k ≠ 0`. -/
def uniformSimplex (k : ℕ) [NeZero k] : StdSimplex ℝ≥0 (Fin k) :=
  funToSimplex (fun _ : Fin k ↦ (k : ℝ)⁻¹)
    (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k))
    (by
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      simp [hk])

/-- Every coordinate of `uniformSimplex k` equals `(k : ℝ)⁻¹`. -/
@[simp] lemma uniformSimplex_weights (k : ℕ) [NeZero k] (j : Fin k) :
    ((uniformSimplex k).weights j : ℝ) = (k : ℝ)⁻¹ :=
  funToSimplex_weights _ _ _ j

private lemma sum_range_add_one (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_range_add_one_sq (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Variance of `catIndex` under the discrete uniform Categorical distribution `Cat(1 / k)` on
`Fin k` equals `(k + 1) * (k - 1) / 12`. -/
theorem variance_catIndex_uniformSimplex (k : ℕ) [NeZero k] [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] :
    Var[catIndex; categoricalMeasure (uniformSimplex k)] =
      ((k : ℝ) + 1) * ((k : ℝ) - 1) / 12 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [variance_catIndex_eq]
  simp only [catIndex_apply, uniformSimplex_weights, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1) ^ 2), sum_range_add_one_sq,
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) + 1), sum_range_add_one]
  field_simp [hk]
  ring

/-- Scaled uniform Categorical variance `(1 + d)^2 * (k + 1) * (k - 1) / 12` on `Fin k`. -/
def idecUniformMaxVar (k : ℕ) (d : ℝ) : ℝ :=
  (1 + d) ^ 2 * ((k : ℝ) + 1) * ((k : ℝ) - 1) / 12

/-- Definitional unfolding of `idecUniformMaxVar`. -/
lemma idecUniformMaxVar_def (k : ℕ) (d : ℝ) :
    idecUniformMaxVar k d = (1 + d) ^ 2 * ((k : ℝ) + 1) * ((k : ℝ) - 1) / 12 := by rfl

/-- `idecUniformMaxVar k d` coincides with `idecTU (uniformSimplex k) d`. -/
theorem idecUniformMaxVar_eq_idecTU (k : ℕ) [NeZero k] [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] (d : ℝ) :
    idecUniformMaxVar k d = idecTU (uniformSimplex k) d := by
  rw [idecUniformMaxVar_def, idecTU_eq_sq_mul_idecAU, idecAU_def,
    variance_catIndex_uniformSimplex]
  ring

/-- Sharp Popoviciu upper bound `(1 + d)^2 * (k - 1)^2 / 4` on `idecTU π d`. -/
def idecPopoviciuMaxVar (k : ℕ) (d : ℝ) : ℝ :=
  (1 + d) ^ 2 * ((k : ℝ) - 1) ^ 2 / 4

/-- Definitional unfolding of `idecPopoviciuMaxVar`. -/
lemma idecPopoviciuMaxVar_def (k : ℕ) (d : ℝ) :
    idecPopoviciuMaxVar k d = (1 + d) ^ 2 * ((k : ℝ) - 1) ^ 2 / 4 := by rfl

end UniformCategoricalVariance

section SharpOptimalDStarRepair

private lemma isHDR_augHDR_of_lt_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) {γ : ℝ}
    (hγ0 : 0 < γ) :
    let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
    IsHDR (categoricalMeasure π) (1 - cov) (augHDR π γ) := by
  intro cov
  obtain ⟨R, hR_hdr, hbranch⟩ := (isAugmentedHDR_iff_exists_isHDR π γ (augHDR π γ)).mp
    (augHDR_isAugmentedHDR π hγ0.le)
  rw [isHDR_categoricalMeasure_iff] at hR_hdr ⊢
  refine ⟨by simp [cov], fun T hT ↦ ?_⟩
  rcases hbranch with ⟨_, heq⟩ | ⟨heq, hcomp⟩
  · rw [heq]
    have hcov_ge : 1 - γ ≤ cov := by simpa [cov, heq] using hR_hdr.1
    exact hR_hdr.2 T (hcov_ge.trans (by simpa [cov] using hT))
  · rcases hcomp with ⟨_, j₀, hj₀_mem, hj₀_max, hins⟩ | ⟨hempty, heqR⟩
    · rw [hins]
      by_contra hlt
      push Not at hlt
      have hcard_le : T.card ≤ R.card := by
        have hmem_ni : j₀ ∉ R := (Finset.mem_sdiff.mp hj₀_mem).2
        rw [Finset.card_insert_of_notMem hmem_ni] at hlt
        omega
      have hT_sub_or : T ⊆ R ∨ ∃ y ∈ T, y ∉ R := by
        by_cases hsub : T ⊆ R
        · exact Or.inl hsub
        · obtain ⟨y, hyT, hyR⟩ := Finset.not_subset.mp hsub
          exact Or.inr ⟨y, hyT, hyR⟩
      have hcov_eq : cov = (1 - γ) + (π.weights j₀ : ℝ) := by
        dsimp only [cov]
        rw [hins, Finset.sum_insert (Finset.mem_sdiff.mp hj₀_mem).2, heq]
        ring
      have hsum_compl : ∑ j ∈ Finset.univ \ R, (π.weights j : ℝ) = γ := by
        have hpart := Finset.sum_sdiff (Finset.subset_univ R) (f := fun j ↦ (π.weights j : ℝ))
        rw [StdSimplex.sum_coe_weights, heq] at hpart
        linarith
      have hj₀_pos : 0 < (π.weights j₀ : ℝ) := by
        by_contra hle
        push Not at hle
        have hnonpos : ∑ j ∈ Finset.univ \ R, (π.weights j : ℝ) ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ (hj₀_max j hj).trans hle
        linarith
      rcases hT_sub_or with hsub | ⟨y, hyT, hyR⟩
      · have hle : ∑ j ∈ T, (π.weights j : ℝ) ≤ ∑ j ∈ R, (π.weights j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (π.weights j).coe_nonneg
        have hT' : cov ≤ ∑ j ∈ T, (π.weights j : ℝ) := by simpa [cov] using hT
        linarith
      · have herase_lt : (T.erase y).card < R.card := by
          have := Finset.card_erase_lt_of_mem hyT
          omega
        have herase_sum_lt : ∑ j ∈ T.erase y, (π.weights j : ℝ) < 1 - γ := by
          by_contra hge
          push Not at hge
          exact absurd (hR_hdr.2 (T.erase y) hge) (not_le.mpr herase_lt)
        have hy_le : (π.weights y : ℝ) ≤ (π.weights j₀ : ℝ) :=
          hj₀_max y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyR⟩)
        have hsplit := Finset.add_sum_erase T (fun j ↦ (π.weights j : ℝ)) hyT
        have hT' : cov ≤ ∑ j ∈ T, (π.weights j : ℝ) := by simpa [cov] using hT
        linarith
    · rw [heqR]
      have hcov_ge : 1 - γ ≤ cov := by simpa [cov, heqR] using hR_hdr.1
      exact hR_hdr.2 T (hcov_ge.trans (by simpa [cov] using hT))

/-- Whenever `0 < γ < 1` and `cov := ∑ j ∈ augHDR π γ, π_j` satisfies `cov < 1`, setting
`d* = optimalDStar γ cov` yields `0 < d*` and `IsIHDR (idecInterval π d*) γ (augHDR π γ)`. -/
theorem isIHDR_idecInterval_optimalDStar_of_lt_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hcov_lt : ∑ j ∈ augHDR π γ, (π.weights j : ℝ) < 1) :
    0 < optimalDStar γ (∑ j ∈ augHDR π γ, (π.weights j : ℝ)) ∧
      IsIHDR (idecInterval π (optimalDStar γ (∑ j ∈ augHDR π γ, (π.weights j : ℝ)))) γ
        (augHDR π γ) := by
  let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
  have hcov_low : 1 - γ < cov := strict_coverage_augHDR π hγ0
  have hd_pos : 0 < optimalDStar γ cov := optimalDStar_pos hγ1 hcov_low hcov_lt
  refine ⟨hd_pos, ?_⟩
  rw [isIHDR_idecInterval_iff_isHDR π hγ1.le hd_pos.le,
    xiParam_optimalDStar_eq hγ0 hγ1 hcov_lt]
  exact isHDR_augHDR_of_lt_one π hγ0

/-- Maximum probability mass over all subsets `T : Finset Y` strictly smaller in cardinality than
`R_star`. -/
def maxSmallerSubsetMass {Y : Type*} [Fintype Y] (π : StdSimplex ℝ≥0 Y) (R_star : Finset Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun T : Finset Y ↦
    if T.card < R_star.card then ∑ j ∈ T, (π.weights j : ℝ) else 0

/-- Definitional unfolding of `maxSmallerSubsetMass`. -/
lemma maxSmallerSubsetMass_def {Y : Type*} [Fintype Y] (π : StdSimplex ℝ≥0 Y)
    (R_star : Finset Y) :
    maxSmallerSubsetMass π R_star =
      Finset.univ.sup' Finset.univ_nonempty fun T : Finset Y ↦
        if T.card < R_star.card then ∑ j ∈ T, (π.weights j : ℝ) else 0 := by rfl

private lemma maxSmallerSubsetMass_lt_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) {γ : ℝ}
    (hγ0 : 0 < γ) :
    maxSmallerSubsetMass π (augHDR π γ) < 1 ∧
      ∀ T : Finset Y, T.card < (augHDR π γ).card →
        ∑ j ∈ T, (π.weights j : ℝ) ≤ maxSmallerSubsetMass π (augHDR π γ) := by
  have hhdr := isHDR_augHDR_of_lt_one π hγ0
  rw [isHDR_categoricalMeasure_iff] at hhdr
  have hlt_one : ∀ T : Finset Y, T.card < (augHDR π γ).card →
      ∑ j ∈ T, (π.weights j : ℝ) < 1 := by
    intro T hT
    have hle1 : ∑ j ∈ T, (π.weights j : ℝ) ≤ 1 := by
      rw [← StdSimplex.sum_coe_weights π]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun j _ _ ↦ (π.weights j).coe_nonneg
    by_contra hnot
    have heq1 : ∑ j ∈ T, (π.weights j : ℝ) = 1 := le_antisymm hle1 (not_lt.mp hnot)
    have hcov_le1 : ∑ j ∈ augHDR π γ, (π.weights j : ℝ) ≤ 1 := by
      rw [← StdSimplex.sum_coe_weights π]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ (π.weights j).coe_nonneg
    have hcard_le := hhdr.2 T (by linarith)
    omega
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [maxSmallerSubsetMass_def, Finset.sup'_lt_iff]
    intro T _
    split_ifs with hT
    · exact hlt_one T hT
    · exact zero_lt_one
  · have hmem := Finset.le_sup' (fun S : Finset Y ↦
        if S.card < (augHDR π γ).card then ∑ j ∈ S, (π.weights j : ℝ) else 0)
      (Finset.mem_univ T)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hT h] at hmem
    exact hmem

/-- **Boundary-safe optimal imprecision parameter `d*`**: uses `optimalDStar γ cov` whenever
`0 < γ < 1` and `cov < 1`; uses `0` when `cov = 1` and `augHDR` is already minimal at level
`1 - γ`; uses `optimalDStar γ ((1 + maxSmallerSubsetMass π (augHDR π γ)) / 2)` in the remaining
`cov = 1` case; and defaults to `0` for `γ ≤ 0` or `1 ≤ γ`. -/
noncomputable def repairedDStar {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (γ : ℝ) : ℝ :=
  let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
  let m := maxSmallerSubsetMass π (augHDR π γ)
  if 0 < γ ∧ γ < 1 then
    if cov < 1 then optimalDStar γ cov
    else if m < 1 - γ then 0
    else optimalDStar γ ((1 + m) / 2)
  else 0

/-- Definitional unfolding of `repairedDStar`. -/
lemma repairedDStar_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (γ : ℝ) :
    repairedDStar π γ =
      let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
      let m := maxSmallerSubsetMass π (augHDR π γ)
      if 0 < γ ∧ γ < 1 then
        if cov < 1 then optimalDStar γ cov
        else if m < 1 - γ then 0
        else optimalDStar γ ((1 + m) / 2)
      else 0 := by rfl

/-- `repairedDStar π γ` agrees with `optimalDStar γ cov` whenever `0 < γ < 1` and `cov < 1`. -/
theorem repairedDStar_eq_optimalDStar {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcov_lt : ∑ j ∈ augHDR π γ, (π.weights j : ℝ) < 1) :
    repairedDStar π γ = optimalDStar γ (∑ j ∈ augHDR π γ, (π.weights j : ℝ)) := by
  dsimp only [repairedDStar]
  split_ifs with hγ
  · rfl
  · exact absurd ⟨hγ0, hγ1⟩ hγ

/-- `repairedDStar π γ` is always nonnegative. -/
theorem repairedDStar_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) (γ : ℝ) : 0 ≤ repairedDStar π γ := by
  dsimp only [repairedDStar]
  split_ifs with hγ hcov hm
  · exact optimalDStar_nonneg hγ.2 (strict_coverage_augHDR π hγ.1) hcov
  · exact le_rfl
  · obtain ⟨hm_lt, _⟩ := maxSmallerSubsetMass_lt_one π hγ.1
    have hlow : 1 - γ < (1 + maxSmallerSubsetMass π (augHDR π γ)) / 2 := by
      linarith [not_lt.mp hm]
    exact optimalDStar_nonneg hγ.2 hlow (by linarith)
  · exact le_rfl

/-- Outside `0 < γ` (`γ ≤ 0`), `repairedDStar π γ = 0`. -/
lemma repairedDStar_of_le_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ0 : γ ≤ 0) : repairedDStar π γ = 0 := by
  rw [repairedDStar_def]; dsimp only
  exact ite_eq_right_iff.mpr fun hγ ↦ absurd hγ.1 (not_lt.mpr hγ0)

/-- For `1 ≤ γ`, `repairedDStar π γ = 0`. -/
lemma repairedDStar_of_one_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ1 : 1 ≤ γ) : repairedDStar π γ = 0 := by
  rw [repairedDStar_def]; dsimp only
  exact ite_eq_right_iff.mpr fun hγ ↦ absurd hγ.2 (not_lt.mpr hγ1)

/-- **Boundary-safe augmented `(1 - γ)`-HDR**: agrees with `augHDR π γ` when `0 < γ < 1`;
returns `∅` when `1 ≤ γ`; and for `γ ≤ 0` selects a minimum-cardinality feasible subset from
`Finset.univ.filter fun T : Finset Y ↦ 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)` (or `Finset.univ` if
empty). -/
noncomputable def repairedHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (γ : ℝ) : Finset Y :=
  if 0 < γ ∧ γ < 1 then augHDR π γ
  else if 1 ≤ γ then ∅
  else
    let feasible : Finset (Finset Y) :=
      Finset.univ.filter fun T : Finset Y ↦ 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)
    if hfeas : feasible.Nonempty then
      (feasible.exists_min_image Finset.card hfeas).choose
    else Finset.univ

/-- Definitional unfolding of `repairedHDR`. -/
lemma repairedHDR_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (γ : ℝ) :
    repairedHDR π γ =
      if 0 < γ ∧ γ < 1 then augHDR π γ
      else if 1 ≤ γ then ∅
      else
        let feasible : Finset (Finset Y) :=
          Finset.univ.filter fun T : Finset Y ↦ 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)
        if hfeas : feasible.Nonempty then
          (feasible.exists_min_image Finset.card hfeas).choose
        else Finset.univ := by rfl

/-- `repairedHDR π γ` agrees with `augHDR π γ` whenever `0 < γ < 1`. -/
theorem repairedHDR_eq_augHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    repairedHDR π γ = augHDR π γ := by
  rw [repairedHDR_def]
  exact ite_eq_left_iff.mpr fun hγ ↦ absurd ⟨hγ0, hγ1⟩ hγ

/-- For `1 ≤ γ`, `repairedHDR π γ = ∅`. -/
theorem repairedHDR_of_one_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    repairedHDR π γ = ∅ := by
  rw [repairedHDR_def, ite_eq_right_iff.mpr fun hγ ↦ absurd hγ.2 (not_lt.mpr hγ1)]
  exact ite_eq_left_iff.mpr fun h1 ↦ absurd hγ1 h1

/-- At `γ = 0`, `repairedHDR π 0` is a `1`-HDR of `categoricalMeasure π`. -/
theorem isHDR_repairedHDR_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) :
    IsHDR (categoricalMeasure π) 0 (repairedHDR π 0) := by
  let feasible : Finset (Finset Y) :=
    Finset.univ.filter fun T : Finset Y ↦ 1 - (0 : ℝ) ≤ ∑ j ∈ T, (π.weights j : ℝ)
  have hfeas : feasible.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [StdSimplex.sum_coe_weights]
    norm_num
  have hspec := (feasible.exists_min_image Finset.card hfeas).choose_spec
  have hmem := Finset.mem_filter.mp hspec.1
  have hrep : repairedHDR π 0 = (feasible.exists_min_image Finset.card hfeas).choose := by
    rw [repairedHDR_def, ite_eq_right_iff.mpr (fun hγ ↦ by linarith [hγ.1]),
      ite_eq_right_iff.mpr (fun h1 ↦ by linarith)]
    dsimp only
    split_ifs with hfeas'
    · rfl
    · exact absurd hfeas hfeas'
  rw [hrep, isHDR_categoricalMeasure_iff]
  exact ⟨hmem.2, fun T hT ↦ hspec.2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩

/-- When every class probability is strictly positive, `repairedHDR π 0 = Finset.univ`. -/
theorem repairedHDR_zero_eq_univ_of_pos {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (hpos : ∀ j : Y, 0 < (π.weights j : ℝ)) :
    repairedHDR π 0 = Finset.univ := by
  let feasible : Finset (Finset Y) :=
    Finset.univ.filter fun T : Finset Y ↦ 1 - (0 : ℝ) ≤ ∑ j ∈ T, (π.weights j : ℝ)
  have hfeas : feasible.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [StdSimplex.sum_coe_weights]
    norm_num
  have hrep : repairedHDR π 0 = (feasible.exists_min_image Finset.card hfeas).choose := by
    rw [repairedHDR_def, ite_eq_right_iff.mpr (fun hγ ↦ by linarith [hγ.1]),
      ite_eq_right_iff.mpr (fun h1 ↦ by linarith)]
    dsimp only
    split_ifs with hfeas'
    · rfl
    · exact absurd hfeas hfeas'
  have hcov : 1 ≤ ∑ j ∈ repairedHDR π 0, (π.weights j : ℝ) := by
    rw [hrep]
    have hmem := Finset.mem_filter.mp
      (feasible.exists_min_image Finset.card hfeas).choose_spec.1
    linarith [hmem.2]
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Y, j₀ ∉ repairedHDR π 0 := by
    by_contra hno
    push Not at hno
    exact hne (Finset.eq_univ_iff_forall.mpr hno)
  have hsub : repairedHDR π 0 ⊆ Finset.univ.erase j₀ := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hj₀ (heq ▸ hx), Finset.mem_univ x⟩
  have hsum : ∑ j ∈ repairedHDR π 0, (π.weights j : ℝ) ≤ 1 - (π.weights j₀ : ℝ) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (π.weights j).coe_nonneg
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₀), StdSimplex.sum_coe_weights] at hle
    exact hle
  linarith [hpos j₀]

/-- **Universal IHDR soundness under `repairedDStar` and `repairedHDR`**: for ALL
`π : StdSimplex ℝ≥0 Y` and ALL `0 ≤ γ ≤ 1`, `repairedHDR π γ` is a `(1 - γ)`-IHDR of
`idecInterval π (repairedDStar π γ)`. -/
theorem isIHDR_idecInterval_repairedDStar {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsIHDR (idecInterval π (repairedDStar π γ)) γ (repairedHDR π γ) := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ0'
  · rw [repairedDStar_of_le_zero π le_rfl, isIHDR_idecInterval_iff_isHDR π hγ1 le_rfl,
      show xiParam 0 0 = 0 by simp [xiParam_apply]]
    exact isHDR_repairedHDR_zero π
  rcases eq_or_lt_of_le hγ1 with rfl | hγ1'
  · rw [repairedDStar_of_one_le π le_rfl, repairedHDR_of_one_le π le_rfl,
      isIHDR_idecInterval_iff_isHDR π le_rfl le_rfl,
      show xiParam 1 0 = 1 by simp [xiParam_apply], isHDR_categoricalMeasure_iff]
    exact ⟨by simp, fun _ _ ↦ Nat.zero_le _⟩
  rw [repairedHDR_eq_augHDR π hγ0' hγ1']
  let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
  let m := maxSmallerSubsetMass π (augHDR π γ)
  by_cases hcov : cov < 1
  · rw [repairedDStar_eq_optimalDStar π hγ0' hγ1' hcov]
    exact (isIHDR_idecInterval_optimalDStar_of_lt_one π hγ0' hγ1' hcov).2
  · have hcov_ge1 : 1 ≤ cov := not_lt.mp hcov
    have hcov_le1 : cov ≤ 1 := by
      dsimp only [cov]
      rw [← StdSimplex.sum_coe_weights π]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ (π.weights j).coe_nonneg
    have hcov1 : cov = 1 := le_antisymm hcov_le1 hcov_ge1
    obtain ⟨hm_lt, hm_bound⟩ := maxSmallerSubsetMass_lt_one π hγ0'
    by_cases hm : m < 1 - γ
    · have hd0 : repairedDStar π γ = 0 := by
        dsimp only [repairedDStar]
        split_ifs with hγ
        · rfl
        · exact absurd ⟨hγ0', hγ1'⟩ hγ
      rw [hd0, isIHDR_idecInterval_iff_isHDR π hγ1'.le le_rfl,
        show xiParam γ 0 = γ by simp [xiParam_apply], isHDR_categoricalMeasure_iff]
      refine ⟨by linarith [show ∑ j ∈ augHDR π γ, (π.weights j : ℝ) = 1 from hcov1],
        fun T hT ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hle := hm_bound T hlt
      dsimp only [m] at hm
      linarith
    · have hm_ge : 1 - γ ≤ m := not_lt.mp hm
      let target := (1 + m) / 2
      have htarget_low : 1 - γ < target := by dsimp only [target]; linarith
      have htarget_high : target < 1 := by dsimp only [target]; linarith
      have hd_eq : repairedDStar π γ = optimalDStar γ target := by
        dsimp only [repairedDStar]
        split_ifs with hγ
        · rfl
        · exact absurd ⟨hγ0', hγ1'⟩ hγ
      have hd_nn : 0 ≤ optimalDStar γ target :=
        optimalDStar_nonneg hγ1' htarget_low htarget_high
      rw [hd_eq, isIHDR_idecInterval_iff_isHDR π hγ1'.le hd_nn,
        xiParam_optimalDStar_eq hγ0' hγ1' htarget_high, isHDR_categoricalMeasure_iff]
      refine ⟨by linarith [show ∑ j ∈ augHDR π γ, (π.weights j : ℝ) = 1 from hcov1],
        fun T hT ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hle := hm_bound T hlt
      dsimp only [target, m] at hT hm_lt
      linarith

end SharpOptimalDStarRepair

section IDECDecisionRule

variable {k : ℕ} [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)]

/-- Unrepaired IDEC decision rule using the uniform variance baseline `idecUniformMaxVar k d*`
and `optimalDStar γ cov`. -/
noncomputable def idecDecideNaive (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) : CredalDecision (Fin k) :=
  let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
  let d := optimalDStar γ cov
  if idecUniformMaxVar k d - idecTU π d ≥ ε then .predict (augHDR π γ)
  else if (1 + d) ^ (-2 : ℤ) ≥ 1 / 2 then .abstainAU
  else .abstainEU

omit [MeasurableSingletonClass (Fin k)] in
/-- Definitional unfolding of `idecDecideNaive`. -/
lemma idecDecideNaive_def (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) :
    idecDecideNaive π ε γ =
      let cov := ∑ j ∈ augHDR π γ, (π.weights j : ℝ)
      let d := optimalDStar γ cov
      if idecUniformMaxVar k d - idecTU π d ≥ ε then .predict (augHDR π γ)
      else if (1 + d) ^ (-2 : ℤ) ≥ 1 / 2 then .abstainAU
      else .abstainEU := by rfl

/-- Repaired IDEC decision rule using the sharp Popoviciu variance bound
`idecPopoviciuMaxVar k d`, `repairedDStar π γ`, and `repairedHDR π γ`. -/
noncomputable def idecDecideRepaired (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) :
    CredalDecision (Fin k) :=
  let d := repairedDStar π γ
  if idecPopoviciuMaxVar k d - idecTU π d ≥ ε then .predict (repairedHDR π γ)
  else if (1 + d) ^ (-2 : ℤ) ≥ 1 / 2 then .abstainAU
  else .abstainEU

omit [MeasurableSingletonClass (Fin k)] in
/-- Definitional unfolding of `idecDecideRepaired`. -/
lemma idecDecideRepaired_def (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) :
    idecDecideRepaired π ε γ =
      let d := repairedDStar π γ
      if idecPopoviciuMaxVar k d - idecTU π d ≥ ε then .predict (repairedHDR π γ)
      else if (1 + d) ^ (-2 : ℤ) ≥ 1 / 2 then .abstainAU
      else .abstainEU := by rfl

/-- Nonnegativity of the Popoviciu variance gap `idecPopoviciuMaxVar k d - idecTU π d`
for every `π : StdSimplex ℝ≥0 (Fin k)` (which fails for `idecUniformMaxVar`). -/
theorem idecDecideRepaired_gap_nonneg (π : StdSimplex ℝ≥0 (Fin k)) (d : ℝ) :
    0 ≤ idecPopoviciuMaxVar k d - idecTU π d :=
  sub_nonneg.mpr (idecTU_le_popoviciu π d)

omit [MeasurableSingletonClass (Fin k)] in
/-- Characterization of when `idecDecideRepaired` returns `.predict R`. -/
theorem idecDecideRepaired_eq_predict_iff (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ)
    (R : Finset (Fin k)) :
    idecDecideRepaired π ε γ = .predict R ↔
      idecPopoviciuMaxVar k (repairedDStar π γ) - idecTU π (repairedDStar π γ) ≥ ε ∧
        R = repairedHDR π γ := by
  rw [idecDecideRepaired_def]; dsimp only
  split_ifs with h1 h2 <;> simp [h1, eq_comm]

omit [MeasurableSingletonClass (Fin k)] in
/-- Characterization of when `idecDecideRepaired` returns `.abstainAU`. -/
theorem idecDecideRepaired_eq_abstainAU_iff (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) :
    idecDecideRepaired π ε γ = .abstainAU ↔
      idecPopoviciuMaxVar k (repairedDStar π γ) - idecTU π (repairedDStar π γ) < ε ∧
        (1 + repairedDStar π γ) ^ (-2 : ℤ) ≥ 1 / 2 := by
  rw [idecDecideRepaired_def]; dsimp only
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h1 (not_le.mpr h.1)⟩
  · exact ⟨fun _ ↦ ⟨not_le.mp h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.2 h2⟩

omit [MeasurableSingletonClass (Fin k)] in
/-- Characterization of when `idecDecideRepaired` returns `.abstainEU`. -/
theorem idecDecideRepaired_eq_abstainEU_iff (π : StdSimplex ℝ≥0 (Fin k)) (ε γ : ℝ) :
    idecDecideRepaired π ε γ = .abstainEU ↔
      idecPopoviciuMaxVar k (repairedDStar π γ) - idecTU π (repairedDStar π γ) < ε ∧
        (1 + repairedDStar π γ) ^ (-2 : ℤ) < 1 / 2 := by
  rw [idecDecideRepaired_def]; dsimp only
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h1 (not_le.mpr h.1)⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h2 (not_le.mpr h.2)⟩
  · exact ⟨fun _ ↦ ⟨not_le.mp h1, not_le.mp h2⟩, fun _ ↦ rfl⟩

/-- Whenever `0 ≤ γ ≤ 1` and `idecDecideRepaired π ε γ = .predict R`, `R` is a `(1 - γ)`-IHDR
of `idecInterval π (repairedDStar π γ)`. -/
theorem idecDecideRepaired_predict_isIHDR (π : StdSimplex ℝ≥0 (Fin k)) {ε γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {R : Finset (Fin k)}
    (hpred : idecDecideRepaired π ε γ = .predict R) :
    IsIHDR (idecInterval π (repairedDStar π γ)) γ R := by
  rw [((idecDecideRepaired_eq_predict_iff π ε γ R).mp hpred).2]
  exact isIHDR_idecInterval_repairedDStar π hγ0 hγ1

/-- Whenever `0 ≤ γ ≤ 1` and `idecDecideRepaired π ε γ = .predict R`, every probability measure
`P ∈ idecInterval π (repairedDStar π γ)` assigns probability at least `1 - γ` to `R`. -/
theorem idecDecideRepaired_predict_coverage (π : StdSimplex ℝ≥0 (Fin k)) {ε γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {R : Finset (Fin k)}
    (hpred : idecDecideRepaired π ε γ = .predict R)
    {P : Measure (Fin k)} (hP : P ∈ idecInterval π (repairedDStar π γ)) :
    1 - γ ≤ P.real (R : Set (Fin k)) :=
  isIHDR_coverage (idecDecideRepaired_predict_isIHDR π hγ0 hγ1 hpred) hP

end IDECDecisionRule

end UniformVarianceAndAlgorithmTwo

end Papers.arxiv_2512_05526

end
