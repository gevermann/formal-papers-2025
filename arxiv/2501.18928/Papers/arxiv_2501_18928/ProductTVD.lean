module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18928.CayleyDensity
public import Papers.arxiv_2501_18928.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Variation Inequalities and Proposition 2 (`arXiv:2501.18928`)

This module proves:

* General total-variation inequalities: `statDist_map_le` (data processing),
  `abs_measureReal_sub_le_statDist`, `abs_integral_sub_integral_le_statDist`,
  `statDist_pi_withDensity_le_sum` (linear subadditivity), and
  `statDist_pi_withDensity_le_sqrt_exp` (chi-squared `O(√m ε)` tensorization).
* **Proposition 2** (`prop2_statistical_distance`, `thm:statistical-distance`, `main.tex:377-379`,
  Movassagh 2023 Lemma 2): `statDist (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A) ≤ O(m |δ|)`.
* Sharp chi-squared upper bound `statDist_cayleyLaw_haar_le_sqrt_exp` (`O(√m |δ|)`), used in
  `NoGo.lean` to disprove the literal `Ω(m Δ)` claim of Theorem 2 at `Δ = 1 / m`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

/-! ### General Total Variation Distance Inequalities -/

section GeneralTVD

/-- For any finite measures `μ, ν` and measurable set `A`,
`|μ.real A - ν.real A| + |μ.real Aᶜ - ν.real Aᶜ| ≤ tvDist μ ν`. -/
theorem abs_measureReal_add_compl_le_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| + |μ.real Aᶜ - ν.real Aᶜ| ≤ MeasureTheory.tvDist μ ν := by
  classical
  let topM : Subtype (MeasurableSet (α := α)) := ⟨Set.univ, MeasurableSet.univ⟩
  let aM : Subtype (MeasurableSet (α := α)) := ⟨A, hA⟩
  let acM : Subtype (MeasurableSet (α := α)) := ⟨Aᶜ, hA.compl⟩
  have hbdd : BddAbove (Set.range fun P : Finpartition topM ↦
      ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨P, rfl⟩
    calc ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)|
        ≤ ∑ p ∈ P.parts, (μ.real (p : Set α) + ν.real (p : Set α)) :=
          Finset.sum_le_sum fun p _ ↦ by
            have h1 : 0 ≤ μ.real (p : Set α) := measureReal_nonneg
            have h2 : 0 ≤ ν.real (p : Set α) := measureReal_nonneg
            rw [abs_le]; constructor <;> linarith
      _ = ∑ p ∈ P.parts, μ.real (p : Set α) + ∑ p ∈ P.parts, ν.real (p : Set α) :=
          Finset.sum_add_distrib
      _ ≤ μ.real Set.univ + ν.real Set.univ := by
          have hsum_le : ∀ (ξ : Measure α) [IsFiniteMeasure ξ],
              ∑ p ∈ P.parts, ξ.real (p : Set α) ≤ ξ.real Set.univ := by
            intro ξ _
            have hdisj : (P.parts : Set (Subtype (MeasurableSet (α := α)))).PairwiseDisjoint
                (fun p ↦ (p : Set α)) := by
              intro p hp q hq hpq
              exact Set.disjoint_iff_inter_eq_empty.mpr
                (congrArg Subtype.val (P.disjoint hp hq hpq).eq_bot)
            rw [← measureReal_biUnion_finset hdisj (fun p _ ↦ p.2)]
            exact measureReal_mono (Set.subset_univ _)
          exact add_le_add (hsum_le μ) (hsum_le ν)
  rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
  by_cases hA_empty : A = ∅
  · subst hA_empty
    simp only [measureReal_empty, sub_self, abs_zero, zero_add, Set.compl_empty]
    by_cases huniv : (Set.univ : Set α) = ∅
    · have hμ0 : μ.real Set.univ = 0 := by rw [huniv, measureReal_empty]
      have hν0 : ν.real Set.univ = 0 := by rw [huniv, measureReal_empty]
      rw [hμ0, hν0, sub_self, abs_zero]
      exact Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · have htop_ne : topM ≠ ⊥ := fun h0 ↦ huniv (congrArg Subtype.val h0)
      let P : Finpartition topM := Finpartition.indiscrete htop_ne
      calc |μ.real Set.univ - ν.real Set.univ|
          = ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| := by
            simp [P, Finpartition.indiscrete, topM]
        _ ≤ ⨆ P : Finpartition topM, ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| :=
            le_ciSup hbdd P
  · by_cases hAc_empty : Aᶜ = ∅
    · have hA_univ : A = Set.univ := Set.compl_empty_iff.mp hAc_empty
      subst hA_univ
      simp only [Set.compl_univ, measureReal_empty, sub_self, abs_zero, add_zero]
      have htop_ne : topM ≠ ⊥ := fun h0 ↦ hA_empty (congrArg Subtype.val h0)
      let P : Finpartition topM := Finpartition.indiscrete htop_ne
      calc |μ.real Set.univ - ν.real Set.univ|
          = ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| := by
            simp [P, Finpartition.indiscrete, topM]
        _ ≤ ⨆ P : Finpartition topM, ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| :=
            le_ciSup hbdd P
    · have ha_ne : aM ≠ ⊥ := fun h0 ↦ hA_empty (congrArg Subtype.val h0)
      have hac_ne : acM ≠ ⊥ := fun h0 ↦ hAc_empty (congrArg Subtype.val h0)
      have hne_pair : aM ≠ acM := by
        intro h0
        have hval : A = Aᶜ := congrArg Subtype.val h0
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hA_empty
        have : x ∈ Aᶜ := hval ▸ hx
        exact this hx
      let P : Finpartition topM :=
        { parts := {aM, acM}
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy
            · exact disjoint_iff.mpr (Subtype.ext (Set.inter_compl_self A))
            · exact disjoint_iff.mpr (Subtype.ext (Set.compl_inter_self A))
            · exact absurd rfl hxy
          sup_parts := by
            apply Subtype.ext
            simp [aM, acM, topM]
          bot_notMem := by
            simp [ha_ne.symm, hac_ne.symm] }
      calc |μ.real A - ν.real A| + |μ.real Aᶜ - ν.real Aᶜ|
          = ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| := by
            simp [P, Finset.sum_pair hne_pair, aM, acM]
        _ ≤ ⨆ P : Finpartition topM, ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)| :=
            le_ciSup hbdd P

/-- **Data-processing inequality for normalized total variation distance**: applying any measurable
map `g : α → β` cannot increase `statDist`. -/
theorem statDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : α → β} (hg : Measurable g) :
    statDist (μ.map g) (ν.map g) ≤ statDist μ ν := by
  classical
  have _ : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map μ g
  have _ : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  rw [statDist_eq_tvDist_div_two, statDist_eq_tvDist_div_two]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun P ↦ ?_
  let Spos : Finset (Subtype (MeasurableSet (α := β))) :=
    P.parts.filter fun p ↦ ν.real (g ⁻¹' p.1) ≤ μ.real (g ⁻¹' p.1)
  let Sneg : Finset (Subtype (MeasurableSet (α := β))) :=
    P.parts.filter fun p ↦ ¬(ν.real (g ⁻¹' p.1) ≤ μ.real (g ⁻¹' p.1))
  let A : Set α := ⋃ p ∈ Spos, g ⁻¹' p.1
  have hA_meas : MeasurableSet A :=
    MeasurableSet.biUnion (Finset.countable_toSet Spos) fun p _ ↦ hg p.2
  have hdisj_all : (P.parts : Set (Subtype (MeasurableSet (α := β)))).PairwiseDisjoint
      (fun p ↦ g ⁻¹' p.1) := by
    intro p hp q hq hpq
    exact (Set.disjoint_iff_inter_eq_empty.mpr
      (congrArg Subtype.val (P.disjoint hp hq hpq).eq_bot)).preimage g
  have hdisj_pos : (Spos : Set (Subtype (MeasurableSet (α := β)))).PairwiseDisjoint
      (fun p ↦ g ⁻¹' p.1) :=
    hdisj_all.subset (Finset.filter_subset _ _)
  have hdisj_neg : (Sneg : Set (Subtype (MeasurableSet (α := β)))).PairwiseDisjoint
      (fun p ↦ g ⁻¹' p.1) :=
    hdisj_all.subset (Finset.filter_subset _ _)
  have hAc_eq : Aᶜ = ⋃ p ∈ Sneg, g ⁻¹' p.1 := by
    ext x
    have hcov : g x ∈ (Set.univ : Set β) := Set.mem_univ _
    have hsup_val : ∀ s : Finset (Subtype (MeasurableSet (α := β))),
        ((s.sup id : Subtype (MeasurableSet (α := β))) : Set β) = ⋃ p ∈ s, p.1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sup_cons, id_eq]
        change a.1 ∪ ((s.sup id : Subtype (MeasurableSet (α := β))) : Set β) = _
        rw [ih]
        ext y; simp
    have hsup : (⋃ p ∈ P.parts, p.1) = Set.univ := by
      rw [← hsup_val P.parts]
      exact congrArg Subtype.val P.sup_parts
    rw [← hsup, Set.mem_iUnion₂] at hcov
    obtain ⟨p₀, hp₀, hgx⟩ := hcov
    constructor
    · intro hxA
      refine Set.mem_iUnion₂.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, ?_⟩, hgx⟩
      intro hpos
      exact hxA (Set.mem_iUnion₂.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hpos⟩, hgx⟩)
    · intro hxneg hxA
      obtain ⟨p₁, hp₁, hgx₁⟩ := Set.mem_iUnion₂.mp hxneg
      obtain ⟨p₂, hp₂, hgx₂⟩ := Set.mem_iUnion₂.mp hxA
      have hne : p₁ ≠ p₂ := by
        intro heq
        subst heq
        exact (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
      have hdisj : Disjoint p₁.1 p₂.1 := Set.disjoint_iff_inter_eq_empty.mpr
        (congrArg Subtype.val
          (P.disjoint (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 hne).eq_bot)
      exact Set.disjoint_left.mp hdisj hgx₁ hgx₂
  have hsum_pos : ∑ p ∈ Spos, |μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)| =
      μ.real A - ν.real A := by
    have h1 : ∑ p ∈ Spos, |μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)| =
        ∑ p ∈ Spos, (μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)) :=
      Finset.sum_congr rfl fun p hp ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hp).2)
    rw [h1, Finset.sum_sub_distrib, ← measureReal_biUnion_finset hdisj_pos (fun p _ ↦ hg p.2),
      ← measureReal_biUnion_finset hdisj_pos (fun p _ ↦ hg p.2)]
  have hsum_neg : ∑ p ∈ Sneg, |μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)| =
      ν.real Aᶜ - μ.real Aᶜ := by
    have h1 : ∑ p ∈ Sneg, |μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)| =
        ∑ p ∈ Sneg, (ν.real (g ⁻¹' p.1) - μ.real (g ⁻¹' p.1)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : μ.real (g ⁻¹' p.1) < ν.real (g ⁻¹' p.1) :=
        lt_of_not_ge (Finset.mem_filter.mp hp).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [h1, Finset.sum_sub_distrib, ← measureReal_biUnion_finset hdisj_neg (fun p _ ↦ hg p.2),
      ← measureReal_biUnion_finset hdisj_neg (fun p _ ↦ hg p.2), hAc_eq]
  have hsplit : ∑ p ∈ P.parts, |(μ.map g).real (p : Set β) - (ν.map g).real (p : Set β)| =
      (μ.real A - ν.real A) + (ν.real Aᶜ - μ.real Aᶜ) := by
    have hmap : ∀ p ∈ P.parts, |(μ.map g).real (p : Set β) - (ν.map g).real (p : Set β)| =
        |μ.real (g ⁻¹' p.1) - ν.real (g ⁻¹' p.1)| := fun p _ ↦ by
      rw [Measure.real, Measure.real, Measure.map_apply hg p.2, Measure.map_apply hg p.2]
      rfl
    rw [Finset.sum_congr rfl hmap, ← Finset.sum_filter_add_sum_filter_not P.parts
      (fun p ↦ ν.real (g ⁻¹' p.1) ≤ μ.real (g ⁻¹' p.1)), hsum_pos, hsum_neg]
  rw [hsplit]
  calc (μ.real A - ν.real A) + (ν.real Aᶜ - μ.real Aᶜ)
      ≤ |μ.real A - ν.real A| + |μ.real Aᶜ - ν.real Aᶜ| := by
        gcongr
        · exact le_abs_self _
        · rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ MeasureTheory.tvDist μ ν := abs_measureReal_add_compl_le_tvDist μ ν hA_meas

/-- For probability measures `μ, ν` and any measurable event `A`,
`|μ.real A - ν.real A| ≤ statDist μ ν`. -/
theorem abs_measureReal_sub_le_statDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ statDist μ ν := by
  have h := abs_measureReal_add_compl_le_tvDist μ ν hA
  have hcompl : μ.real Aᶜ - ν.real Aᶜ = -(μ.real A - ν.real A) := by
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  rw [hcompl, abs_neg] at h
  rw [statDist_eq_tvDist_div_two]
  linarith

/-- For probability measures `μ, ν` and any measurable `[0, 1]`-valued test function `f`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ statDist μ ν`. -/
theorem abs_integral_sub_integral_le_statDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ statDist μ ν := by
  let g : α → ℝ := fun x ↦ f x - 1 / 2
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hg_abs : ∀ x, |g x| ≤ 1 / 2 := fun x ↦ by
    rw [abs_le]; constructor <;> dsimp [g] <;> linarith [hf0 x, hf1 x]
  have hf_int_μ : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hf_int_ν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hg_int_ν : Integrable g ν := hf_int_ν.sub (integrable_const _)
  have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
    have h1 : ∫ x, g x ∂μ = ∫ x, f x ∂μ - 1 / 2 := by
      simp [g, integral_sub hf_int_μ (integrable_const _)]
    have h2 : ∫ x, g x ∂ν = ∫ x, f x ∂ν - 1 / 2 := by
      simp [g, integral_sub hf_int_ν (integrable_const _)]
    linarith
  rw [hshift]
  let μac : Measure α := ν.withDensity (μ.rnDeriv ν)
  let μs : Measure α := μ.singularPart ν
  have hdecomp : μ = μac + μs := (Measure.rnDeriv_add_singularPart μ ν).symm
  have _ : IsFiniteMeasure μac :=
    isFiniteMeasure_withDensity (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  have _ : IsFiniteMeasure μs := isFiniteMeasure_of_le μ (Measure.singularPart_le μ ν)
  have hg_int_ac : Integrable g μac :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_abs x)
  have hg_int_s : Integrable g μs :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_abs x)
  have hint_decomp : ∫ x, g x ∂μ = ∫ x, g x ∂μac + ∫ x, g x ∂μs := by
    conv_lhs => rw [hdecomp]
    exact integral_add_measure hg_int_ac hg_int_s
  have hrn_ae_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ⊤ := Measure.rnDeriv_lt_top μ ν
  have hrn_toReal : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ ν).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  have hint_ac : ∫ x, g x ∂μac = ∫ x, (μ.rnDeriv ν x).toReal * g x ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν) hrn_ae_lt]
    rfl
  have hint_prod : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * g x) ν := by
    refine Integrable.mono' (hrn_toReal.const_mul (1 / 2))
      (hrn_toReal.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc (μ.rnDeriv ν x).toReal * |g x| ≤ (μ.rnDeriv ν x).toReal * (1 / 2) := by
          gcongr; exact hg_abs x
      _ = 1 / 2 * (μ.rnDeriv ν x).toReal := mul_comm _ _
  have hdiff_eq : ∫ x, g x ∂μ - ∫ x, g x ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal - 1) * g x ∂ν + ∫ x, g x ∂μs := by
    rw [hint_decomp, hint_ac, add_sub_right_comm, ← integral_sub hint_prod hg_int_ν]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hdiff_eq, statDist_eq_tvDist_div_two,
    MeasureTheory.tvDist_eq_integral_abs_rnDeriv_add_singularPart]
  have h1 : |∫ x, ((μ.rnDeriv ν x).toReal - 1) * g x ∂ν| ≤
      (1 / 2) * ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν := by
    calc |∫ x, ((μ.rnDeriv ν x).toReal - 1) * g x ∂ν|
        ≤ ∫ x, |((μ.rnDeriv ν x).toReal - 1) * g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, (1 / 2) * |1 - (μ.rnDeriv ν x).toReal| ∂ν := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((Integrable.sub (integrable_const 1) hrn_toReal).abs.const_mul (1 / 2))
            (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [abs_mul, abs_sub_comm]
          calc |1 - (μ.rnDeriv ν x).toReal| * |g x|
              ≤ |1 - (μ.rnDeriv ν x).toReal| * (1 / 2) := by gcongr; exact hg_abs x
            _ = (1 / 2) * |1 - (μ.rnDeriv ν x).toReal| := mul_comm _ _
      _ = (1 / 2) * ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν := integral_const_mul _ _
  have h2 : |∫ x, g x ∂μs| ≤ (1 / 2) * μs.real Set.univ := by
    calc |∫ x, g x ∂μs| ≤ ∫ x, |g x| ∂μs := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 / 2 : ℝ) ∂μs :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hg_abs)
      _ = (1 / 2) * μs.real Set.univ := by simp [mul_comm]
  calc |∫ x, ((μ.rnDeriv ν x).toReal - 1) * g x ∂ν + ∫ x, g x ∂μs|
      ≤ |∫ x, ((μ.rnDeriv ν x).toReal - 1) * g x ∂ν| + |∫ x, g x ∂μs| := abs_add_le _ _
    _ ≤ (1 / 2) * ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν + (1 / 2) * μs.real Set.univ :=
        add_le_add h1 h2
    _ = (∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν + μs.real Set.univ) / 2 := by ring

/-- Exact `statDist` formula for a probability density `f` with respect to a probability measure. -/
theorem statDist_withDensity_self {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f ν) :
    statDist (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) ν =
      (∫ x, |1 - f x| ∂ν) / 2 := by
  rw [statDist_eq_tvDist_div_two]
  have hf_enn : Integrable (fun x ↦ ENNReal.ofReal (f x)) ν := by
    refine ⟨(ENNReal.measurable_ofReal.comp hf_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) = ENNReal.ofReal (∫ x, f x ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg)).symm
    have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂ν < ⊤ := by rw [heq]; exact ENNReal.ofReal_lt_top
    simpa [eNorm_eq_self] using hlt
  rw [MeasureTheory.tvDist_withDensity_self_eq_integral hf_enn]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg x)]

/-- Exact `statDist` formula for two probability densities `f, g` with respect to a common base
probability measure `ν`. -/
theorem statDist_withDensity_withDensity {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f g : α → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_pos : ∀ x, 0 < g x)
    (hf_bdd : ∃ C, ∀ x, f x ≤ C) (hg_bdd : ∃ C, ∀ x, g x ≤ C)
    (hg_lb : ∃ c, 0 < c ∧ ∀ x, c ≤ g x)
    (hg_one : ∫ x, g x ∂ν = 1) :
    statDist (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      (∫ x, |f x - g x| ∂ν) / 2 := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨cg, hcg_pos, hcg⟩ := hg_lb
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable Cg (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]; exact hCg x)
  let μg : Measure α := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have _ : IsProbabilityMeasure μg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
      hg_one, ENNReal.ofReal_one]
  have hwd : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      μg.withDensity (fun x ↦ ENNReal.ofReal (f x / g x)) := by
    ext E hE
    have hgm : Measurable (fun x ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
    have hrm : Measurable (fun x ↦ ENNReal.ofReal (f x / g x)) :=
      ENNReal.measurable_ofReal.comp (hf_meas.div hg_meas)
    rw [withDensity_apply _ hE, withDensity_apply _ hE,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hgm hrm hE]
    refine setLIntegral_congr_fun hE fun x _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hg_nonneg x), mul_div_cancel₀ _ (hg_pos x).ne']
  have hratio_int : Integrable (fun x ↦ f x / g x) μg := by
    refine Integrable.of_bound (hf_meas.div hg_meas).aestronglyMeasurable (Cf / cg)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf_nonneg x) (hg_nonneg x))]
    exact div_le_div₀ (le_trans (hf_nonneg x) (hCf x)) (hCf x) hcg_pos (hcg x)
  have hratio_meas : Measurable (fun x ↦ f x / g x) := hf_meas.div hg_meas
  rw [hwd]
  change statDist (μg.withDensity fun x ↦ ENNReal.ofReal (f x / g x)) μg = _
  rw [statDist_withDensity_self μg hratio_meas
    (fun x ↦ div_nonneg (hf_nonneg x) (hg_nonneg x)) hratio_int]
  congr 1
  have hgm : Measurable (fun x ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
  dsimp only [μg]
  rw [integral_withDensity_eq_integral_toReal_smul hgm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nonneg x), smul_eq_mul, abs_sub_comm]
  have hgx : g x ≠ 0 := (hg_pos x).ne'
  calc g x * |f x / g x - 1| = |g x| * |f x / g x - 1| := by rw [abs_of_nonneg (hg_nonneg x)]
    _ = |g x * (f x / g x - 1)| := (abs_mul _ _).symm
    _ = |f x - g x| := by congr 1; field_simp

/-- Product of `withDensity` probability measures with bounded densities equals `withDensity` of
the product density. -/
theorem measure_pi_withDensity_eq {m : ℕ} {α : Fin m → Type*}
    [∀ k, MeasurableSpace (α k)] (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (f : ∀ k, α k → ℝ) (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k x, 0 ≤ f k x) (hf_bdd : ∀ k, ∃ C, ∀ x, f k x ≤ C)
    (hf_one : ∀ k, ∫ x, f k x ∂(ν k) = 1) :
    Measure.pi (fun k ↦ (ν k).withDensity (fun x ↦ ENNReal.ofReal (f k x))) =
      (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (∏ k : Fin m, f k (x k))) := by
  choose C hC using hf_bdd
  have hC_nonneg : ∀ k, 0 ≤ max (C k) 0 := fun k ↦ le_max_right _ _
  have hC' : ∀ k x, f k x ≤ max (C k) 0 := fun k x ↦ le_trans (hC k x) (le_max_left _ _)
  have hf_int : ∀ k, Integrable (f k) (ν k) := fun k ↦
    Integrable.of_bound (hf_meas k).aestronglyMeasurable (max (C k) 0)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg k x)]; exact hC' k x)
  have _ : ∀ k, IsProbabilityMeasure ((ν k).withDensity (fun x ↦ ENNReal.ofReal (f k x))) := by
    intro k
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int k) (Filter.Eventually.of_forall (hf_nonneg k)),
      hf_one k, ENNReal.ofReal_one]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ k, Integrable (Set.indicator (s k) (f k)) (ν k) := fun k ↦
    (hf_int k).indicator (hs k)
  have hprod_ind : ∀ x : ∀ k, α k,
      Set.indicator (Set.univ.pi s) (fun y ↦ ENNReal.ofReal (∏ k, f k (y k))) x =
        ENNReal.ofReal (∏ k, Set.indicator (s k) (f k) (x k)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ (Set.indicator_of_mem (hx k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨k₀, hk₀⟩ := hx
      have hzero : ∏ k : Fin m, Set.indicator (s k) (f k) (x k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)
      rw [hzero, ENNReal.ofReal_zero]
  have hprod_int : Integrable (fun x : ∀ k, α k ↦ ∏ k : Fin m, Set.indicator (s k) (f k) (x k))
      (Measure.pi ν) := by
    have hmeas_prod : Measurable (fun x : ∀ k, α k ↦
        ∏ k : Fin m, Set.indicator (s k) (f k) (x k)) :=
      Finset.measurable_prod _ fun k _ ↦
        ((hf_meas k).indicator (hs k)).comp (measurable_pi_apply k)
    refine Integrable.of_bound hmeas_prod.aestronglyMeasurable (∏ k : Fin m, max (C k) 0)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hf_nonneg k _) _)]
    exact Finset.prod_le_prod₀
      (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg k _) _)
      (fun k _ ↦ by
        by_cases hx : x k ∈ s k
        · simp [hx, hC' k (x k)]
        · simp [hx, hC_nonneg k])
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_ind]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (Filter.Eventually.of_forall fun x ↦
    Finset.prod_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg k _) _),
    MeasureTheory.integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hf_nonneg k _) _)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [withDensity_apply _ (hs k), ← lintegral_indicator (hs k),
    ofReal_integral_eq_lintegral_ofReal (hind k)
      (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg k _) _)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s k <;> simp [hx]

/-- **Linear subadditivity of `statDist` for product densities**:
`statDist (∏ μ_k) (∏ ν_k) ≤ ∑ k, statDist (μ_k) (ν_k)`. -/
theorem statDist_pi_withDensity_le_sum {m : ℕ} {α : Fin m → Type*}
    [∀ k, MeasurableSpace (α k)] (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (f : ∀ k, α k → ℝ) (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k x, 0 ≤ f k x) (hf_bdd : ∀ k, ∃ C, ∀ x, f k x ≤ C)
    (hf_one : ∀ k, ∫ x, f k x ∂(ν k) = 1) :
    statDist (Measure.pi (fun k ↦ (ν k).withDensity (fun x ↦ ENNReal.ofReal (f k x))))
      (Measure.pi ν) ≤
      ∑ k : Fin m, statDist ((ν k).withDensity (fun x ↦ ENNReal.ofReal (f k x))) (ν k) := by
  choose C hC using hf_bdd
  have hC_nonneg : ∀ k, 0 ≤ max (C k) 0 := fun k ↦ le_max_right _ _
  have hC' : ∀ k x, f k x ≤ max (C k) 0 := fun k x ↦ le_trans (hC k x) (le_max_left _ _)
  have hf_int : ∀ k, Integrable (f k) (ν k) := fun k ↦
    Integrable.of_bound (hf_meas k).aestronglyMeasurable (max (C k) 0)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg k x)]; exact hC' k x)
  have hprod_meas : Measurable (fun x : ∀ k, α k ↦ ∏ k : Fin m, f k (x k)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k)
  have hprod_nonneg : ∀ x : ∀ k, α k, 0 ≤ ∏ k : Fin m, f k (x k) := fun x ↦
    Finset.prod_nonneg fun k _ ↦ hf_nonneg k _
  have hprod_int : Integrable (fun x : ∀ k, α k ↦ ∏ k : Fin m, f k (x k)) (Measure.pi ν) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable (∏ k : Fin m, max (C k) 0)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nonneg x)]
        exact Finset.prod_le_prod₀ (fun k _ ↦ hf_nonneg k _) (fun k _ ↦ hC' k _))
  rw [measure_pi_withDensity_eq ν f hf_meas hf_nonneg (fun k ↦ ⟨C k, hC k⟩) hf_one,
    statDist_withDensity_self (Measure.pi ν) hprod_meas hprod_nonneg hprod_int]
  simp_rw [statDist_withDensity_self (ν _) (hf_meas _) (hf_nonneg _) (hf_int _), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  -- Telescoping pointwise bound: `|1 - ∏_{k} f_k(x_k)| ≤ ∑_j (∏_{i < j} f_i(x_i)) * |1 -
  -- f_j(x_j)|`.
  have htelesc : ∀ x : ∀ k, α k,
      |1 - ∏ k : Fin m, f k (x k)| ≤
        ∑ j : Fin m, ∏ k : Fin m,
          (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1) := by
    intro x
    have haux : ∀ r : ℕ, (hr : r ≤ m) →
        |1 - ∏ k : Fin m, (if k.1 < r then f k (x k) else 1)| ≤
          ∑ j : Fin m, if j.1 < r then
            ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
          else 0 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        let j₀ : Fin m := ⟨r, hr⟩
        have hstep_prod : (∏ k : Fin m, if k.1 < r + 1 then f k (x k) else 1) =
            (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * f j₀ (x j₀) := by
          have hsplit : ∀ k : Fin m,
              (if k.1 < r + 1 then f k (x k) else 1) =
                (if k.1 < r then f k (x k) else 1) * (if k = j₀ then f k (x k) else 1) := by
            intro k
            by_cases hk1 : k.1 < r
            · have hne : k ≠ j₀ := fun h ↦ by
                have h' := congrArg Fin.val h; dsimp [j₀] at h'; omega
              have hk2 : k.1 < r + 1 := by omega
              simp [hk1, hk2, hne]
            · by_cases hkeq : k = j₀
              · subst hkeq; simp [j₀]
              · have hk2 : ¬(k.1 < r + 1) := by
                  intro hlt
                  apply hkeq
                  ext; dsimp [j₀]; omega
                simp [hk1, hk2, hkeq]
          simp_rw [hsplit, Finset.prod_mul_distrib]
          congr 1
          simp [Finset.prod_ite_eq']
        have hstep_sum :
            (∑ j : Fin m, if j.1 < r + 1 then
              ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
            else 0) =
            (∑ j : Fin m, if j.1 < r then
              ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
            else 0) +
            ∏ k : Fin m, (if k < j₀ then f k (x k) else if k = j₀ then |1 - f k (x k)| else 1) := by
          have hsplit : ∀ j : Fin m,
              (if j.1 < r + 1 then
                ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
              else 0) =
              (if j.1 < r then
                ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
              else 0) +
              (if j = j₀ then
                ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
              else 0) := by
            intro j
            by_cases hj1 : j.1 < r
            · have hne : j ≠ j₀ := fun h ↦ by
                have h' := congrArg Fin.val h; dsimp [j₀] at h'; omega
              have hj2 : j.1 < r + 1 := by omega
              simp [hj1, hj2, hne]
            · by_cases hjeq : j = j₀
              · subst hjeq; simp [j₀]
              · have hj2 : ¬(j.1 < r + 1) := by
                  intro hlt; apply hjeq; ext; dsimp [j₀]; omega
                simp [hj1, hj2, hjeq]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          simp [Finset.sum_ite_eq']
        have hterm_eq :
            ∏ k : Fin m, (if k < j₀ then f k (x k) else if k = j₀ then |1 - f k (x k)| else 1) =
              (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * |1 - f j₀ (x j₀)| := by
          have hsplit : ∀ k : Fin m,
              (if k < j₀ then f k (x k) else if k = j₀ then |1 - f k (x k)| else 1) =
                (if k.1 < r then f k (x k) else 1) * (if k = j₀ then |1 - f k (x k)| else 1) := by
            intro k
            by_cases hk1 : k.1 < r
            · have hlt : k < j₀ := hk1
              have hne : k ≠ j₀ := ne_of_lt hlt
              simp [hk1, hlt, hne]
            · have hnotlt : ¬(k < j₀) := hk1
              by_cases hkeq : k = j₀
              · subst hkeq; simp [j₀]
              · simp [hk1, hnotlt, hkeq]
          simp_rw [hsplit, Finset.prod_mul_distrib]
          congr 1
          simp [Finset.prod_ite_eq']
        rw [hstep_prod, hstep_sum, hterm_eq]
        have hP_nonneg : 0 ≤ ∏ k : Fin m, if k.1 < r then f k (x k) else 1 :=
          Finset.prod_nonneg fun k _ ↦ by
            split_ifs
            · exact hf_nonneg k _
            · exact zero_le_one
        have hid : 1 - (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * f j₀ (x j₀) =
            (1 - ∏ k : Fin m, if k.1 < r then f k (x k) else 1) +
            (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * (1 - f j₀ (x j₀)) := by ring
        rw [hid]
        calc |(1 - ∏ k : Fin m, if k.1 < r then f k (x k) else 1) +
                (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * (1 - f j₀ (x j₀))|
            ≤ |1 - ∏ k : Fin m, if k.1 < r then f k (x k) else 1| +
              |(∏ k : Fin m, if k.1 < r then f k (x k) else 1) * (1 - f j₀ (x j₀))| :=
                abs_add_le _ _
          _ = |1 - ∏ k : Fin m, if k.1 < r then f k (x k) else 1| +
              (∏ k : Fin m, if k.1 < r then f k (x k) else 1) * |1 - f j₀ (x j₀)| := by
              rw [abs_mul, abs_of_nonneg hP_nonneg]
          _ ≤ _ := by
              gcongr
              exact ih (Nat.le_of_succ_le hr)
    have hm := haux m le_rfl
    simpa [Fin.is_lt] using hm
  -- Integrate the telescoping bound term by term using `integral_fintype_prod_eq_prod`.
  let term : Fin m → (∀ k, α k) → ℝ := fun j x ↦
    ∏ k : Fin m, (if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1)
  have hterm_int : ∀ j : Fin m, Integrable (term j) (Measure.pi ν) := by
    intro j
    have hmeas_j : Measurable (term j) :=
      Finset.measurable_prod _ fun k _ ↦ by
        split_ifs
        · exact (hf_meas k).comp (measurable_pi_apply k)
        · exact (continuous_abs.measurable.comp (measurable_const.sub (hf_meas k))).comp
            (measurable_pi_apply k)
        · exact measurable_const
    refine Integrable.of_bound hmeas_j.aestronglyMeasurable
      (∏ k : Fin m, (1 + max (C k) 0)) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hterm_nn : ∀ k : Fin m,
        0 ≤ if k < j then f k (x k) else if k = j then |1 - f k (x k)| else 1 := fun k ↦ by
      split_ifs
      · exact hf_nonneg k _
      · exact abs_nonneg _
      · exact zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hterm_nn k)]
    refine Finset.prod_le_prod₀ (fun k _ ↦ hterm_nn k) fun k _ ↦ ?_
    split_ifs
    · linarith [hC' k (x k)]
    · rw [abs_le]; constructor <;> linarith [hf_nonneg k (x k), hC' k (x k)]
    · linarith [hC_nonneg k]
  calc ∫ x, |1 - ∏ k : Fin m, f k (x k)| ∂(Measure.pi ν)
      ≤ ∫ x, ∑ j : Fin m, term j x ∂(Measure.pi ν) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_finsetSum _ fun j _ ↦ hterm_int j)
          (Filter.Eventually.of_forall htelesc)
    _ = ∑ j : Fin m, ∫ x, term j x ∂(Measure.pi ν) :=
        integral_finsetSum _ fun j _ ↦ hterm_int j
    _ = ∑ j : Fin m, ∫ y, |1 - f j y| ∂(ν j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfac := MeasureTheory.integral_fintype_prod_eq_prod
          (μ := ν) (fun k y ↦ if k < j then f k y else if k = j then |1 - f k y| else 1)
        rw [show (∫ x, term j x ∂(Measure.pi ν)) =
          ∏ k : Fin m, ∫ y, (if k < j then f k y else if k = j then |1 - f k y| else 1) ∂(ν k)
          from hfac]
        have hprod_eval : ∀ k : Fin m,
            (∫ y, (if k < j then f k y else if k = j then |1 - f k y| else 1) ∂(ν k)) =
              if k = j then ∫ y, |1 - f k y| ∂(ν k) else 1 := by
          intro k
          split_ifs with hlt heq
          · exact absurd heq (ne_of_lt hlt)
          · exact hf_one k
          · rfl
          · simp
        simp_rw [hprod_eval]
        simp [Finset.prod_ite_eq']

/-- **Chi-squared / Cauchy–Schwarz product TVD upper bound**: if each coordinate density `f_k`
satisfies `|f_k - 1| ≤ ε` uniformly, then
`statDist (∏ μ_k) (∏ ν_k) ≤ (1 / 2) * √(exp (m * ε²) - 1)`. -/
theorem statDist_pi_withDensity_le_sqrt_exp {m : ℕ} {α : Fin m → Type*}
    [∀ k, MeasurableSpace (α k)] (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (f : ∀ k, α k → ℝ) (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k x, 0 ≤ f k x) (hf_one : ∀ k, ∫ x, f k x ∂(ν k) = 1)
    {ε : ℝ} (hclose : ∀ k x, |f k x - 1| ≤ ε) :
    statDist (Measure.pi (fun k ↦ (ν k).withDensity (fun x ↦ ENNReal.ofReal (f k x))))
      (Measure.pi ν) ≤
      (1 / 2) * Real.sqrt (Real.exp ((m : ℝ) * ε ^ 2) - 1) := by
  have hbdd : ∀ k, ∃ C, ∀ x, f k x ≤ C := fun k ↦
    ⟨1 + ε, fun x ↦ by linarith [(abs_le.mp (hclose k x)).2]⟩
  have hprod_meas : Measurable (fun x : ∀ k, α k ↦ ∏ k : Fin m, f k (x k)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k)
  have hprod_nonneg : ∀ x : ∀ k, α k, 0 ≤ ∏ k : Fin m, f k (x k) := fun x ↦
    Finset.prod_nonneg fun k _ ↦ hf_nonneg k _
  have hprod_le : ∀ x : ∀ k, α k, ∏ k : Fin m, f k (x k) ≤ (1 + ε) ^ m := fun x ↦ by
    calc ∏ k : Fin m, f k (x k) ≤ ∏ _k : Fin m, (1 + ε) :=
          Finset.prod_le_prod₀ (fun k _ ↦ hf_nonneg k _)
            (fun k _ ↦ by linarith [(abs_le.mp (hclose k (x k))).2])
      _ = (1 + ε) ^ m := by simp
  have hprod_int : Integrable (fun x : ∀ k, α k ↦ ∏ k : Fin m, f k (x k)) (Measure.pi ν) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable ((1 + ε) ^ m)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nonneg x)]; exact hprod_le x)
  have hprod_sq_int : Integrable (fun x : ∀ k, α k ↦ (∏ k : Fin m, f k (x k)) ^ 2) (Measure.pi ν) :=
    Integrable.of_bound (hprod_meas.pow_const 2).aestronglyMeasurable (((1 + ε) ^ m) ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hprod_nonneg x) (hprod_le x) 2)
  rw [measure_pi_withDensity_eq ν f hf_meas hf_nonneg hbdd hf_one,
    statDist_withDensity_self (Measure.pi ν) hprod_meas hprod_nonneg hprod_int,
    div_eq_mul_inv, mul_comm, one_div]
  gcongr
  -- Apply Cauchy–Schwarz `(∫ |1 - F|)^2 ≤ ∫ (1 - F)^2 = ∫ F^2 - 1`.
  let F : (∀ k, α k) → ℝ := fun x ↦ ∏ k : Fin m, f k (x k)
  have hF_one : ∫ x, F x ∂(Measure.pi ν) = 1 := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    simp [hf_one]
  have hF_sq : ∫ x, (F x) ^ 2 ∂(Measure.pi ν) ≤ Real.exp ((m : ℝ) * ε ^ 2) := by
    have hsq_eq : (fun x : ∀ k, α k ↦ (F x) ^ 2) = fun x ↦ ∏ k : Fin m, (f k (x k)) ^ 2 := by
      ext x; simp [F, Finset.prod_pow]
    rw [hsq_eq, MeasureTheory.integral_fintype_prod_eq_prod (f := fun k y ↦ (f k y) ^ 2)]
    have hcoord : ∀ k : Fin m, ∫ y, (f k y) ^ 2 ∂(ν k) ≤ 1 + ε ^ 2 := by
      intro k
      have hfk_int : Integrable (f k) (ν k) :=
        Integrable.of_bound (hf_meas k).aestronglyMeasurable (1 + ε)
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg k y)]
            linarith [(abs_le.mp (hclose k y)).2])
      have hfk_sq_int : Integrable (fun y ↦ (f k y) ^ 2) (ν k) :=
        Integrable.of_bound ((hf_meas k).pow_const 2).aestronglyMeasurable ((1 + ε) ^ 2)
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hf_nonneg k y) (by linarith [(abs_le.mp (hclose k y)).2]) 2)
      have hid : (fun y ↦ (f k y - 1) ^ 2) = fun y ↦ (f k y) ^ 2 - 2 * f k y + 1 := by
        ext y; ring
      have hsub_le : ∫ y, (f k y - 1) ^ 2 ∂(ν k) ≤ ε ^ 2 := by
        calc ∫ y, (f k y - 1) ^ 2 ∂(ν k)
            ≤ ∫ _y, ε ^ 2 ∂(ν k) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun y ↦ ?_)
              dsimp only
              rw [← sq_abs (f k y - 1)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hclose k y) 2
          _ = ε ^ 2 := by simp
      have hexp : ∫ y, (f k y - 1) ^ 2 ∂(ν k) = ∫ y, (f k y) ^ 2 ∂(ν k) - 1 := by
        have h2fk : Integrable (fun y ↦ 2 * f k y) (ν k) := hfk_int.const_mul 2
        have hsubk : Integrable (fun y ↦ (f k y) ^ 2 - 2 * f k y) (ν k) := hfk_sq_int.sub h2fk
        rw [hid, integral_add hsubk (integrable_const 1),
          integral_sub hfk_sq_int h2fk, integral_const_mul, hf_one k]
        simp; ring
      linarith
    calc ∏ k : Fin m, ∫ y, (f k y) ^ 2 ∂(ν k)
        ≤ ∏ _k : Fin m, (1 + ε ^ 2) :=
          Finset.prod_le_prod₀ (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (fun k _ ↦ hcoord k)
      _ = (1 + ε ^ 2) ^ m := by simp
      _ ≤ (Real.exp (ε ^ 2)) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε ^ 2)]) m
      _ = Real.exp ((m : ℝ) * ε ^ 2) := by rw [← Real.exp_nat_mul]
  have hL2 : ∫ x, (1 - F x) ^ 2 ∂(Measure.pi ν) = ∫ x, (F x) ^ 2 ∂(Measure.pi ν) - 1 := by
    have hid : (fun x ↦ (1 - F x) ^ 2) = fun x ↦ (F x) ^ 2 - 2 * F x + 1 := by ext x; ring
    have hF_sq_int : Integrable (fun x ↦ (F x) ^ 2) (Measure.pi ν) := hprod_sq_int
    have h2F_int : Integrable (fun x ↦ 2 * F x) (Measure.pi ν) := hprod_int.const_mul 2
    have hsub_int : Integrable (fun x ↦ (F x) ^ 2 - 2 * F x) (Measure.pi ν) :=
      hF_sq_int.sub h2F_int
    rw [hid, integral_add hsub_int (integrable_const 1),
      integral_sub hF_sq_int h2F_int, integral_const_mul, hF_one]
    simp; ring
  have hCS : (∫ x, |1 - F x| ∂(Measure.pi ν)) ^ 2 ≤ ∫ x, (1 - F x) ^ 2 ∂(Measure.pi ν) := by
    let μ := Measure.pi ν
    let c : ℝ := ∫ x, |1 - F x| ∂μ
    have hnonneg : 0 ≤ ∫ x, (|1 - F x| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have habs_int : Integrable (fun x ↦ |1 - F x|) μ := ((integrable_const 1).sub hprod_int).abs
    have hsq_eq : (fun x ↦ (|1 - F x| - c) ^ 2) =
        fun x ↦ (1 - F x) ^ 2 - 2 * c * |1 - F x| + c ^ 2 := by
      ext x; rw [sub_sq, sq_abs]; ring
    have h1F_sq : Integrable (fun x ↦ (1 - F x) ^ 2) μ := by
      have hid : (fun x ↦ (1 - F x) ^ 2) = fun x ↦ (F x) ^ 2 - 2 * F x + 1 := by ext x; ring
      rw [hid]
      exact (hprod_sq_int.sub (hprod_int.const_mul 2)).add (integrable_const 1)
    have h2c_int : Integrable (fun x ↦ 2 * c * |1 - F x|) μ := habs_int.const_mul (2 * c)
    have hsub2_int : Integrable (fun x ↦ (1 - F x) ^ 2 - 2 * c * |1 - F x|) μ :=
      h1F_sq.sub h2c_int
    rw [hsq_eq, integral_add hsub2_int (integrable_const _),
      integral_sub h1F_sq h2c_int, integral_const_mul] at hnonneg
    simp only [integral_const, probReal_univ, one_smul] at hnonneg
    change 0 ≤ ∫ x, (1 - F x) ^ 2 ∂μ - 2 * c * c + c ^ 2 at hnonneg
    nlinarith
  have hbound_sq : (∫ x, |1 - F x| ∂(Measure.pi ν)) ^ 2 ≤ Real.exp ((m : ℝ) * ε ^ 2) - 1 := by
    linarith
  have hnonneg_int : 0 ≤ ∫ x, |1 - F x| ∂(Measure.pi ν) := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg_int]
  exact Real.sqrt_le_sqrt hbound_sq

end GeneralTVD

/-! ### Proposition 2 (`thm:statistical-distance`, `main.tex:377-379`, Movassagh 2023 Lemma 2) -/

section Proposition2

/-- `C.cayleyLaw θ` is the product measure of the per-gate Cayley laws `cayleyGateLaw (C k) θ`. -/
theorem ArchCircuit.cayleyLaw_eq_pi {n m : ℕ} {A : CircuitArchitecture n m}
    (C : ArchCircuit A) (θ : ℝ) :
    C.cayleyLaw θ = Measure.pi (fun k : Fin m ↦ cayleyGateLaw (C k) θ) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [ArchCircuit.cayleyLaw_eq_map, ArchCircuit.haarMeasure_eq_pi,
    Measure.map_apply (ArchCircuit.measurable_cayleyPath C θ) (MeasurableSet.univ_pi hs)]
  have hpre : (fun H : ArchCircuit A ↦ C.cayleyPath H θ) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k ↦ (fun U ↦ cayleyGatePath (C k) U θ) ⁻¹' s k) := by
    ext H
    simp [ArchCircuit.cayleyPath_apply]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [cayleyGateLaw_eq_map, Measure.map_apply (measurable_cayleyGatePath (C k) θ) (hs k)]

/-- Exact product Radon–Nikodym density of `C.cayleyLaw θ` with respect to
`ArchCircuit.haarMeasure A` for any `θ > 0`. -/
theorem ArchCircuit.cayleyLaw_eq_withDensity {n m : ℕ} {A : CircuitArchitecture n m}
    (C : ArchCircuit A) {θ : ℝ} (hθ : 0 < θ) :
    C.cayleyLaw θ =
      (ArchCircuit.haarMeasure A).withDensity
        (fun X ↦ ENNReal.ofReal (∏ k : Fin m, cayleyDensity θ ((C k)⁻¹ * X k))) := by
  rw [ArchCircuit.cayleyLaw_eq_pi, ArchCircuit.haarMeasure_eq_pi]
  have hgate : ∀ k : Fin m, cayleyGateLaw (C k) θ =
      (haarUnitary (Fin (A k).arity → Bool)).withDensity
        (fun x ↦ ENNReal.ofReal (cayleyDensity θ ((C k)⁻¹ * x))) :=
    fun k ↦ cayleyGateLaw_eq_withDensity (C k) hθ
  simp_rw [hgate]
  have hbdd : ∀ k : Fin m, ∃ M, ∀ x : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ,
      cayleyDensity θ ((C k)⁻¹ * x) ≤ M := fun k ↦ by
    have hcont : Continuous (fun x : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ ↦
        cayleyDensity θ ((C k)⁻¹ * x)) :=
      (continuous_cayleyDensity hθ).comp (continuous_const_mul (C k)⁻¹)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun x ↦ le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ _))⟩
  exact measure_pi_withDensity_eq
    (fun k ↦ haarUnitary (Fin (A k).arity → Bool))
    (fun k x ↦ cayleyDensity θ ((C k)⁻¹ * x))
    (fun k ↦ ((continuous_cayleyDensity hθ).comp (continuous_const_mul (C k)⁻¹)).measurable)
    (fun k _ ↦ cayleyDensity_nonneg hθ _)
    hbdd
    (fun k ↦ integral_cayleyDensity (C k) hθ)

/-- Single-gate statistical distance upper bound: for `|δ| ≤ 1/2`,
`statDist (cayleyGateLaw G (1 - δ)) (haarUnitary ι) ≤ 2 * 12^(N²) * N² * |δ|`. -/
theorem statDist_cayleyGateLaw_haar_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.unitaryGroup ι ℂ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    statDist (cayleyGateLaw G (1 - δ)) (haarUnitary ι) ≤
      (2 * (12 : ℝ) ^ (Fintype.card ι ^ 2) * (Fintype.card ι ^ 2 : ℝ)) * |δ| := by
  have hθ : 0 < 1 - δ := by linarith [(abs_le.mp hδ).2]
  have hcont : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
      cayleyDensity (1 - δ) (G⁻¹ * x)) :=
    (continuous_cayleyDensity hθ).comp (continuous_const_mul G⁻¹)
  have hint : Integrable (fun x : Matrix.unitaryGroup ι ℂ ↦
      cayleyDensity (1 - δ) (G⁻¹ * x)) (haarUnitary ι) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [cayleyGateLaw_eq_withDensity G hθ,
    statDist_withDensity_self (haarUnitary ι) hcont.measurable (fun _ ↦ cayleyDensity_nonneg hθ _)
      hint]
  calc (∫ x, |1 - cayleyDensity (1 - δ) (G⁻¹ * x)| ∂(haarUnitary ι)) / 2
      ≤ (∫ _x, (4 * (12 : ℝ) ^ (Fintype.card ι ^ 2) * (Fintype.card ι ^ 2 : ℝ)) * |δ|
          ∂(haarUnitary ι)) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [abs_sub_comm]
        exact abs_cayleyDensity_sub_one_le (G⁻¹ * x) hδ
    _ = (2 * (12 : ℝ) ^ (Fintype.card ι ^ 2) * (Fintype.card ι ^ 2 : ℝ)) * |δ| := by
        simp; ring

/-- **Proposition 2 (`thm:statistical-distance`, `main.tex:377-379`; Movassagh 2023 Lemma 2)**:
for any fixed-architecture circuit `C : ArchCircuit A` and `|δ| ≤ 1/2`, the statistical distance
between the Cayley-deformed circuit distribution `C.cayleyLaw (1 - δ)` and the Haar circuit
distribution `ArchCircuit.haarMeasure A` is at most
`(∑ k, 2 * 12^(4^(arity k)) * 4^(arity k)) * |δ|`, which equals `O(m |δ|)` for bounded-arity
gates. -/
theorem prop2_statistical_distance {n m : ℕ} {A : CircuitArchitecture n m}
    (C : ArchCircuit A) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    statDist (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A) ≤
      (∑ k : Fin m, 2 * (12 : ℝ) ^ (4 ^ (A k).arity) * (4 ^ (A k).arity : ℝ)) * |δ| := by
  have hθ : 0 < 1 - δ := by linarith [(abs_le.mp hδ).2]
  rw [ArchCircuit.cayleyLaw_eq_pi, ArchCircuit.haarMeasure_eq_pi]
  have hgate : ∀ k : Fin m, cayleyGateLaw (C k) (1 - δ) =
      (haarUnitary (Fin (A k).arity → Bool)).withDensity
        (fun x ↦ ENNReal.ofReal (cayleyDensity (1 - δ) ((C k)⁻¹ * x))) :=
    fun k ↦ cayleyGateLaw_eq_withDensity (C k) hθ
  simp_rw [hgate]
  have hbdd : ∀ k : Fin m, ∃ M, ∀ x : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ,
      cayleyDensity (1 - δ) ((C k)⁻¹ * x) ≤ M := fun k ↦ by
    have hcont : Continuous (fun x : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ ↦
        cayleyDensity (1 - δ) ((C k)⁻¹ * x)) :=
      (continuous_cayleyDensity hθ).comp (continuous_const_mul (C k)⁻¹)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun x ↦ le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ _))⟩
  have hsum := statDist_pi_withDensity_le_sum
    (fun k ↦ haarUnitary (Fin (A k).arity → Bool))
    (fun k x ↦ cayleyDensity (1 - δ) ((C k)⁻¹ * x))
    (fun k ↦ ((continuous_cayleyDensity hθ).comp (continuous_const_mul (C k)⁻¹)).measurable)
    (fun k _ ↦ cayleyDensity_nonneg hθ _)
    hbdd
    (fun k ↦ integral_cayleyDensity (C k) hθ)
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← hgate k]
  have hcard : Fintype.card (Fin (A k).arity → Bool) ^ 2 = 4 ^ (A k).arity := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  have hcardR : (Fintype.card (Fin (A k).arity → Bool) : ℝ) ^ 2 = (4 ^ (A k).arity : ℝ) := by
    exact_mod_cast hcard
  have h1 := statDist_cayleyGateLaw_haar_le (C k) hδ
  rwa [hcard, hcardR] at h1

/-- Sharp `O(√m |δ|)` chi-squared statistical distance bound for bounded-arity architectures:
if every gate of `A` has arity at most `r`, then
`statDist (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A)` is at most
`(1 / 2) * √(exp (m * (K_r * |δ|)²) - 1)`. -/
theorem statDist_cayleyLaw_haar_le_sqrt_exp {n m r : ℕ} {A : CircuitArchitecture n m}
    (harity : ∀ k : Fin m, (A k).arity ≤ r) (C : ArchCircuit A) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    statDist (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A) ≤
      (1 / 2) * Real.sqrt (Real.exp ((m : ℝ) *
        ((4 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)) * |δ|) ^ 2) - 1) := by
  have hθ : 0 < 1 - δ := by linarith [(abs_le.mp hδ).2]
  rw [ArchCircuit.cayleyLaw_eq_pi, ArchCircuit.haarMeasure_eq_pi]
  have hgate : ∀ k : Fin m, cayleyGateLaw (C k) (1 - δ) =
      (haarUnitary (Fin (A k).arity → Bool)).withDensity
        (fun x ↦ ENNReal.ofReal (cayleyDensity (1 - δ) ((C k)⁻¹ * x))) :=
    fun k ↦ cayleyGateLaw_eq_withDensity (C k) hθ
  simp_rw [hgate]
  refine statDist_pi_withDensity_le_sqrt_exp
    (fun k ↦ haarUnitary (Fin (A k).arity → Bool))
    (fun k x ↦ cayleyDensity (1 - δ) ((C k)⁻¹ * x))
    (fun k ↦ ((continuous_cayleyDensity hθ).comp (continuous_const_mul (C k)⁻¹)).measurable)
    (fun k _ ↦ cayleyDensity_nonneg hθ _)
    (fun k ↦ integral_cayleyDensity (C k) hθ)
    fun k x ↦ ?_
  have hcard : Fintype.card (Fin (A k).arity → Bool) ^ 2 = 4 ^ (A k).arity := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  have hcardR : (Fintype.card (Fin (A k).arity → Bool) : ℝ) ^ 2 = (4 ^ (A k).arity : ℝ) := by
    exact_mod_cast hcard
  have hle : 4 ^ (A k).arity ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) (harity k)
  have h1 := abs_cayleyDensity_sub_one_le ((C k)⁻¹ * x) hδ
  rw [hcard, hcardR] at h1
  refine h1.trans ?_
  have h12 : (12 : ℝ) ^ (4 ^ (A k).arity) ≤ (12 : ℝ) ^ (4 ^ r) :=
    pow_le_pow_right₀ (by norm_num) hle
  have h4 : (4 ^ (A k).arity : ℝ) ≤ (4 ^ r : ℝ) := by exact_mod_cast hle
  gcongr

end Proposition2

end Papers.arxiv_2501_18928
