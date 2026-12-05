module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.MeanErgodic

import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Group.CountableAction

/-!
# Ergodicity of Besicovitch Limits of Generic Points (Theorem 2.6)

Formalization of Theorem 2.6 (`\label{thm:Besicovitch-quasi-genericity-and-ergodicity}`) of
`arXiv:2510.26572` (Babel, Łącka, Mroczek):

- If `(μ_p)_{p ∈ ℕ} ⊆ ErgodicProbMeasure G X` and `(x_p)_{p ∈ ℕ}` satisfy
  `x_p ∈ Gen G X F (μ_p)` and `besicovitchDist F (x_p) x → 0` along a left Følner sequence `F`,
  then there exists an ergodic measure `μ : ErgodicProbMeasure G X` such that `x ∈ Gen G X F μ`
  and `μ_p → μ` weak* (`exists_ergodicProbMeasure_mem_gen_of_tendsto_besicovitchDist`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

section ErgodicityPreservation

variable {G X : Type*} [Group G] [Countable G] [DecidableEq G] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Continuous `[0, 1]`-valued `L¹(μ)` approximation of the indicator of a Borel set `B` on a
compact metric space. -/
private lemma exists_continuous_approx_indicator {μ : Measure X} [IsProbabilityMeasure μ]
    {B : Set X} (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η) :
    ∃ f : ContinuousMap X ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      ∫ y, |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ∂μ < η := by
  classical
  obtain ⟨K, hKB, hK_comp, hK_meas⟩ := hB.exists_isCompact_lt_add (μ := μ)
    (measure_ne_top μ B) (ENNReal.ofReal_pos.mpr (half_pos hη)).ne'
  obtain ⟨U_compl, hUc_sub, hUc_comp, hUc_meas⟩ := hB.compl.exists_isCompact_lt_add (μ := μ)
    (measure_ne_top μ Bᶜ) (ENNReal.ofReal_pos.mpr (half_pos hη)).ne'
  let U : Set X := U_complᶜ
  have hU_open : IsOpen U := hUc_comp.isClosed.isOpen_compl
  have hBU : B ⊆ U := subset_compl_comm.mp hUc_sub
  have hKU_disj : Disjoint K Uᶜ := by
    rw [compl_compl]
    exact disjoint_of_subset hKB hUc_sub disjoint_compl_right
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hle : ∫ y, |(0 : ContinuousMap X ℝ) y - B.indicator (fun _ ↦ (1 : ℝ)) y| ∂μ ≤
        μ.real B := by
      have hae : (fun y ↦ |(0 : ContinuousMap X ℝ) y - B.indicator (fun _ ↦ (1 : ℝ)) y|) =
          B.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ B <;> simp [hy]
      rw [hae, integral_indicator hB]
      simp [Measure.real]
    have hB_lt : μ.real B < η := by
      have : μ B < ENNReal.ofReal (η / 2) := by simpa using hK_meas
      have hreal : μ.real B < η / 2 := ENNReal.toReal_lt_of_lt_ofReal this
      linarith
    exact hle.trans_lt hB_lt
  rcases U_compl.eq_empty_or_nonempty with hUc_emp | hUc_ne
  · refine ⟨ContinuousMap.const X 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hae : (fun y ↦ |(ContinuousMap.const X (1 : ℝ)) y - B.indicator (fun _ ↦ (1 : ℝ)) y|) =
        Bᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : y ∈ B <;> simp [hy]
    rw [hae, integral_indicator hB.compl]
    have hBc_lt : μ Bᶜ < ENNReal.ofReal (η / 2) := by
      rw [hUc_emp, measure_empty, zero_add] at hUc_meas
      exact hUc_meas
    have hreal : μ.real Bᶜ < η / 2 := ENNReal.toReal_lt_of_lt_ofReal hBc_lt
    simp [Measure.real] at hreal ⊢
    linarith
  · let g : X → ℝ := fun y ↦ Metric.infDist y K + Metric.infDist y U_compl
    have hg_cont : Continuous g :=
      (Metric.continuous_infDist_pt K).add (Metric.continuous_infDist_pt U_compl)
    have hg_pos : ∀ y, 0 < g y := by
      intro y
      by_cases hyK : y ∈ K
      · have hyUc : y ∉ U_compl := disjoint_left.mp (by simpa [U] using hKU_disj) hyK
        have hposUc : 0 < Metric.infDist y U_compl :=
          (Metric.infDist_pos_iff_notMem_closure hUc_ne).mp
            (by simpa [hUc_comp.isClosed.closure_eq] using hyUc)
        linarith [Metric.infDist_nonneg (x := y) (s := K)]
      · have hposK : 0 < Metric.infDist y K :=
          (Metric.infDist_pos_iff_notMem_closure hK_ne).mp
            (by simpa [hK_comp.isClosed.closure_eq] using hyK)
        linarith [Metric.infDist_nonneg (x := y) (s := U_compl)]
    let f : ContinuousMap X ℝ :=
      ⟨fun y ↦ Metric.infDist y U_compl / g y,
        (Metric.continuous_infDist_pt U_compl).div hg_cont fun y ↦ (hg_pos y).ne'⟩
    refine ⟨f, fun y ↦ ?_, ?_⟩
    · refine ⟨div_nonneg Metric.infDist_nonneg (hg_pos y).le, ?_⟩
      dsimp [f]
      rw [div_le_one (hg_pos y)]
      linarith [Metric.infDist_nonneg (x := y) (s := K)]
    · have hpoint : ∀ y, |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ≤
          (U \ K).indicator (fun _ ↦ (1 : ℝ)) y := by
        intro y
        by_cases hyK : y ∈ K
        · have hyU : y ∈ U := hBU (hKB hyK)
          have hyB : y ∈ B := hKB hyK
          have hdK : Metric.infDist y K = 0 := Metric.infDist_zero_of_mem hyK
          have hfy : f y = 1 := by
            dsimp [f, g]
            rw [hdK, zero_add, div_self]
            have hyUc : y ∉ U_compl := by simpa [U] using hyU
            exact ((Metric.infDist_pos_iff_notMem_closure hUc_ne).mp
              (by simpa [hUc_comp.isClosed.closure_eq] using hyUc)).ne'
          simp [hfy, hyB, hyU, hyK]
        · by_cases hyU : y ∈ U
          · have h01 : 0 ≤ f y ∧ f y ≤ 1 := ⟨div_nonneg Metric.infDist_nonneg (hg_pos y).le,
              (div_le_one (hg_pos y)).mpr
                (by dsimp [g]; linarith [Metric.infDist_nonneg (x := y) (s := K)])⟩
            have hdiff_le : |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
              by_cases hyB : y ∈ B
              · simp [hyB, abs_le]; constructor <;> linarith [h01.1, h01.2]
              · simp [hyB, abs_le]; constructor <;> linarith [h01.1, h01.2]
            simp [hyU, hyK, hdiff_le]
          · have hyB : y ∉ B := fun h ↦ hyU (hBU h)
            have hyUc : y ∈ U_compl := by simpa [U] using hyU
            have hfy : f y = 0 := by simp [f, Metric.infDist_zero_of_mem hyUc]
            simp [hfy, hyB, hyU]
      have hmeas_UK : MeasurableSet (U \ K) := hU_open.measurableSet.diff hK_comp.measurableSet
      have hint_le : ∫ y, |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ∂μ ≤ μ.real (U \ K) := by
        have hint_lhs : Integrable (fun y ↦ |f y - B.indicator (fun _ ↦ (1 : ℝ)) y|) μ :=
          Integrable.of_bound
            ((f.continuous.aestronglyMeasurable.sub
              (aestronglyMeasurable_const.indicator hB)).norm) 2
            (Eventually.of_forall fun y ↦ by
              have h01 : 0 ≤ f y ∧ f y ≤ 1 := ⟨div_nonneg Metric.infDist_nonneg (hg_pos y).le,
                (div_le_one (hg_pos y)).mpr
                  (by dsimp [g]; linarith [Metric.infDist_nonneg (x := y) (s := K)])⟩
              rw [Real.norm_eq_abs, abs_abs]
              by_cases hyB : y ∈ B
              · simp [hyB, abs_le]; constructor <;> linarith [h01.1, h01.2]
              · simp [hyB, abs_le]; constructor <;> linarith [h01.1, h01.2])
        calc ∫ y, |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ∂μ
            ≤ ∫ y, (U \ K).indicator (fun _ ↦ (1 : ℝ)) y ∂μ :=
              integral_mono hint_lhs ((integrable_const (1 : ℝ)).indicator hmeas_UK) hpoint
          _ = μ.real (U \ K) := by simp [integral_indicator hmeas_UK, Measure.real]
      have hUK_sub : U \ K ⊆ (B \ K) ∪ (Bᶜ \ U_compl) := by
        intro y ⟨hyU, hyK⟩
        by_cases hyB : y ∈ B
        · exact Or.inl ⟨hyB, hyK⟩
        · exact Or.inr ⟨hyB, by simpa [U] using hyU⟩
      have hμ_UK : μ (U \ K) < ENNReal.ofReal η := by
        have h1 : μ (B \ K) < ENNReal.ofReal (η / 2) :=
          (ENNReal.add_lt_add_iff_right (measure_ne_top μ K)).mp (by
            rw [measure_sdiff hKB hK_comp.measurableSet.nullMeasurableSet (measure_ne_top μ K),
              tsub_add_cancel_of_le (measure_mono hKB), add_comm]
            exact hK_meas)
        have h2 : μ (Bᶜ \ U_compl) < ENNReal.ofReal (η / 2) :=
          (ENNReal.add_lt_add_iff_right (measure_ne_top μ U_compl)).mp (by
            rw [measure_sdiff hUc_sub hUc_comp.measurableSet.nullMeasurableSet
              (measure_ne_top μ U_compl), tsub_add_cancel_of_le (measure_mono hUc_sub), add_comm]
            exact hUc_meas)
        calc μ (U \ K)
            ≤ μ ((B \ K) ∪ (Bᶜ \ U_compl)) := measure_mono hUK_sub
          _ ≤ μ (B \ K) + μ (Bᶜ \ U_compl) := measure_union_le _ _
          _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add h1 h2
          _ = ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
      exact hint_le.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hμ_UK)

private lemma filter_card_div_nonneg {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] (n : ℕ) :
    0 ≤ (((F n).filter P).card : ℝ) / ((F n).card : ℝ) := by
  positivity

private lemma filter_card_div_le_one {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] (n : ℕ) :
    (((F n).filter P).card : ℝ) / ((F n).card : ℝ) ≤ 1 := by
  by_cases h0 : (F n).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

private lemma filter_card_div_bddAbove {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (filter_card_div_le_one F P))⟩

private lemma filter_card_div_cobounded {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) :=
  isCoboundedUnder_le_of_le atTop (filter_card_div_nonneg F P)

private lemma upperAsympDensityF_eq_limsup_filter' {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    upperAsympDensityF F {g : G | P g} =
      Filter.limsup (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [upperAsympDensityF_def]
  congr 1
  ext n
  have heq : {g : G | P g} ∩ (F n : Set G) = (((F n).filter P : Finset G) : Set G) := by
    ext g; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

omit [Countable G] in
private lemma upperAsympDensityF_leftShift_le
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) (g : G) (S : Set G) :
    upperAsympDensityF F {h : G | g * h ∈ S} ≤ upperAsympDensityF F S := by
  classical
  have hS_eq : S = {u : G | u ∈ S} := rfl
  rw [upperAsympDensityF_eq_limsup_filter' F (fun h ↦ g * h ∈ S),
    hS_eq, upperAsympDensityF_eq_limsup_filter' F (fun u ↦ u ∈ S)]
  have hb_symm : IsBoundedUnder (· ≤ ·) atTop
      (fun M ↦ ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) := by
    refine ⟨2, eventually_map.mpr (Eventually.of_forall fun M ↦ ?_)⟩
    have hpos : (0 : ℝ) < (F M).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 M))
    have hcard2 : (symmDiff (g • F M) (F M)).card ≤ 2 * (F M).card := by
      calc (symmDiff (g • F M) (F M)).card
          ≤ ((g • F M) ∪ F M).card := Finset.card_le_card Finset.symmDiff_subset_union
        _ ≤ (g • F M).card + (F M).card := Finset.card_union_le _ _
        _ ≤ (F M).card + (F M).card := add_le_add Finset.card_image_le le_rfl
        _ = 2 * (F M).card := by ring
    exact (div_le_iff₀ hpos).mpr (by exact_mod_cast hcard2)
  have hb_sum : IsBoundedUnder (· ≤ ·) atTop (fun M ↦
      (((F M).filter fun u ↦ u ∈ S).card : ℝ) / ((F M).card : ℝ) +
        ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) := by
    obtain ⟨C₁, hC₁⟩ := filter_card_div_bddAbove F (fun u ↦ u ∈ S)
    obtain ⟨C₂, hC₂⟩ := hb_symm
    refine ⟨C₁ + C₂, eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hC₁, eventually_map.mp hC₂] with M h1 h2
    exact add_le_add h1 h2
  have hle1 : limsup (fun M ↦ (((F M).filter fun h ↦ g * h ∈ S).card : ℝ) /
      ((F M).card : ℝ)) atTop ≤
      limsup (fun M ↦ (((F M).filter fun u ↦ u ∈ S).card : ℝ) / ((F M).card : ℝ) +
        ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) atTop := by
    refine limsup_le_limsup ?_ (filter_card_div_cobounded F _) hb_sum
    filter_upwards with M
    have hcard_pos : (0 : ℝ) < (F M).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 M))
    have himg_sub : ((F M).filter fun h ↦ g * h ∈ S).image (fun h ↦ g * h) ⊆
        ((F M).filter fun u ↦ u ∈ S) ∪ symmDiff (g • F M) (F M) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
      obtain ⟨hhF, hhS⟩ := Finset.mem_filter.mp hh
      by_cases hmem : g * h ∈ F M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hhS⟩)
      · refine Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨?_, hmem⟩))
        exact Finset.mem_image.mpr ⟨h, hhF, rfl⟩
    have hcard_img : (((F M).filter fun h ↦ g * h ∈ S).card : ℝ) ≤
        (((F M).filter fun u ↦ u ∈ S).card : ℝ) +
          ((symmDiff (g • F M) (F M)).card : ℝ) := by
      have hinj : (((F M).filter fun h ↦ g * h ∈ S).image (fun h ↦ g * h)).card =
          ((F M).filter fun h ↦ g * h ∈ S).card :=
        Finset.card_image_of_injective _ (fun _ _ hab ↦ mul_left_cancel hab)
      rw [← hinj]
      exact_mod_cast (Finset.card_le_card himg_sub).trans (Finset.card_union_le _ _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard_img hcard_pos.le
  have hcob_symm : IsCoboundedUnder (· ≤ ·) atTop
      (fun M ↦ ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc limsup (fun M ↦ (((F M).filter fun h ↦ g * h ∈ S).card : ℝ) / ((F M).card : ℝ)) atTop
      ≤ limsup (fun M ↦ (((F M).filter fun u ↦ u ∈ S).card : ℝ) / ((F M).card : ℝ) +
          ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) atTop := hle1
    _ ≤ limsup (fun M ↦ (((F M).filter fun u ↦ u ∈ S).card : ℝ) / ((F M).card : ℝ)) atTop +
          limsup (fun M ↦ ((symmDiff (g • F M) (F M)).card : ℝ) / ((F M).card : ℝ)) atTop :=
        limsup_add_le
          ⟨0, eventually_map.mpr (Eventually.of_forall (filter_card_div_nonneg F _))⟩
          (filter_card_div_bddAbove F _)
          hcob_symm
          hb_symm
    _ = limsup (fun M ↦ (((F M).filter fun u ↦ u ∈ S).card : ℝ) / ((F M).card : ℝ)) atTop := by
        rw [(hF.2 g).limsup_eq, add_zero]

omit [CompactSpace X] [Countable G] in
private lemma exists_closed_measure_ge_of_small_bad_density
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {μp μ₀ : ProbabilityMeasure X} {xp x : X}
    (hxp_gen : xp ∈ Gen G X F μp) (hx_gen : x ∈ Gen G X F μ₀)
    {f : ContinuousMap X ℝ} (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    {r η : ℝ} (hη : 0 < η)
    (hr_uc : ∀ y₁ y₂ : X, dist y₁ y₂ < r → |f y₁ - f y₂| < η)
    {N : ℕ} {c_p c_0 : ℝ} (hc_diff : |c_p - c_0| < η)
    (hμp_Uc : ((μp : Measure X)
      {y : X | |((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y) - c_p| < η}ᶜ).toReal ≤ η)
    (hdens_bad : upperAsympDensityF F {g : G | r ≤ dist (g • xp) (g • x)} < η ^ 2) :
    1 - 3 * η ≤ ((μ₀ : Measure X)
      {y : X | |((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y) - c_0| ≤ 4 * η}).toReal := by
  classical
  have hsum_cont : Continuous (fun y ↦ ∑ h ∈ F N, f (h • y)) := by
    induction F N using Finset.induction_on with
    | empty =>
        have hempty : (fun _ : X ↦ ∑ h ∈ (∅ : Finset G), f (h • ‹_›)) = fun _ ↦ (0 : ℝ) := by
          ext; simp
        simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
    | insert a s ha ih =>
        have hstep : (fun y ↦ ∑ h ∈ insert a s, f (h • y)) =
            fun y ↦ f (a • y) + ∑ h ∈ s, f (h • y) := by
          ext y; exact Finset.sum_insert ha
        rw [hstep]
        exact (f.continuous.comp (continuous_const_smul a)).add ih
  let avgN : ContinuousMap X ℝ :=
    ⟨fun y ↦ ((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y), continuous_const.mul hsum_cont⟩
  let U : Set X := {y : X | |avgN y - c_p| < η}
  have hU_open : IsOpen U := isOpen_lt (avgN.continuous.sub continuous_const).abs continuous_const
  let W : Set X := {y : X | |avgN y - c_0| ≤ 4 * η}
  have hW_closed : IsClosed W :=
    isClosed_le (avgN.continuous.sub continuous_const).abs continuous_const
  let BadR : Set G := {g : G | r ≤ dist (g • xp) (g • x)}
  have hfreq_g : ∀ g ∈ F N, ∀ᶠ M in atTop,
      (((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) /
        ((F M).card : ℝ) < η ^ 2 := by
    intro g _
    have hd_g : upperAsympDensityF F {h : G | g * h ∈ BadR} < η ^ 2 :=
      (upperAsympDensityF_leftShift_le hF g BadR).trans_lt hdens_bad
    rw [upperAsympDensityF_eq_limsup_filter'] at hd_g
    have hev := eventually_lt_of_limsup_lt hd_g (filter_card_div_bddAbove F _)
    filter_upwards [hev] with M hM
    have hfilt_eq : ((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))) =
        ((F M).filter fun h ↦ g * h ∈ BadR) := by
      ext h
      simp [BadR, mul_smul]
    rwa [hfilt_eq]
  have hfreq_all_g : ∀ᶠ M in atTop, ∀ g ∈ F N,
      (((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) /
        ((F M).card : ℝ) < η ^ 2 :=
    (eventually_all_finset (F N)).mpr hfreq_g
  by_cases hη1 : 1 ≤ η
  · have hnonpos : 1 - 3 * η ≤ 0 := by linarith
    exact hnonpos.trans ENNReal.toReal_nonneg
  push Not at hη1
  have hU_liminf : ENNReal.ofReal (1 - η) ≤
      Filter.liminf
        (fun M ↦ (empiricalMeasure G X F M xp : Measure X) U) atTop := by
    have hμpU : ENNReal.ofReal (1 - η) ≤ (μp : Measure X) U := by
      have hsum :=
        prob_add_prob_compl (μ := (μp : Measure X)) hU_open.measurableSet
      have hUc_le : (μp : Measure X) Uᶜ ≤ ENNReal.ofReal η :=
        (ENNReal.ofReal_toReal (measure_ne_top _ Uᶜ)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hμp_Uc)
      rw [ENNReal.ofReal_sub 1 hη.le, ENNReal.ofReal_one, ← hsum]
      have hne : (μp : Measure X) Uᶜ ≠ ⊤ := measure_ne_top _ _
      calc (μp : Measure X) U + (μp : Measure X) Uᶜ - ENNReal.ofReal η
          ≤ (μp : Measure X) U + (μp : Measure X) Uᶜ - (μp : Measure X) Uᶜ :=
            tsub_le_tsub_left hUc_le _
        _ = (μp : Measure X) U := ENNReal.add_sub_cancel_right hne
    exact hμpU.trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hxp_gen hU_open)
  have hev_empU : ∀ᶠ M in atTop,
      ENNReal.ofReal (1 - 2 * η) < (empiricalMeasure G X F M xp : Measure X) U := by
    have hlt : ENNReal.ofReal (1 - 2 * η) < ENNReal.ofReal (1 - η) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact Filter.eventually_lt_of_lt_liminf (hlt.trans_le hU_liminf)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ by positivity)⟩
  have hev_W : ∀ᶠ M in atTop,
      ENNReal.ofReal (1 - 3 * η) ≤ (empiricalMeasure G X F M x : Measure X) W := by
    filter_upwards [hfreq_all_g, hev_empU] with M hM_g hM_U
    have hcardM_pos : (0 : ℝ) < (F M).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 M))
    have hcardN_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 N))
    let BadH := (F M).filter fun h ↦
      η * ((F N).card : ℝ) ≤
        (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ)
    have hBadH_le : (BadH.card : ℝ) ≤ η * ((F M).card : ℝ) := by
      have hdouble :
          ∑ h ∈ F M, (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) =
          ∑ g ∈ F N, (((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      have hlow : η * ((F N).card : ℝ) * (BadH.card : ℝ) ≤
          ∑ h ∈ F M, (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) := by
        calc η * ((F N).card : ℝ) * (BadH.card : ℝ)
            = ∑ _h ∈ BadH, η * ((F N).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ h ∈ BadH,
                (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) :=
                Finset.sum_le_sum fun h hh ↦ (Finset.mem_filter.mp hh).2
          _ ≤ ∑ h ∈ F M,
                (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ Nat.cast_nonneg _
      have hhigh :
          ∑ g ∈ F N, (((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) ≤
          ((F N).card : ℝ) * (η ^ 2 * ((F M).card : ℝ)) := by
        calc ∑ g ∈ F N, (((F M).filter fun h ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ)
            ≤ ∑ _g ∈ F N, η ^ 2 * ((F M).card : ℝ) := by
                refine Finset.sum_le_sum fun g hg ↦ ?_
                exact ((div_lt_iff₀ hcardM_pos).mp (hM_g g hg)).le
          _ = ((F N).card : ℝ) * (η ^ 2 * ((F M).card : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hprod : (η * ((F N).card : ℝ)) * (BadH.card : ℝ) ≤
          (η * ((F N).card : ℝ)) * (η * ((F M).card : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hprod (mul_pos hη hcardN_pos)
    have hgood_sub : (F M).filter (fun h ↦ h • xp ∈ U) ⊆
        (F M).filter (fun h ↦ h • x ∈ W) ∪ BadH := by
      intro h hh
      obtain ⟨hhF, hhU⟩ := Finset.mem_filter.mp hh
      by_cases hbad : h ∈ BadH
      · exact Finset.mem_union_right _ hbad
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hhF, ?_⟩)
        have hnot_bad : (((F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))).card : ℝ) <
            η * ((F N).card : ℝ) := by
          simp only [BadH, Finset.mem_filter, not_and, not_le] at hbad
          exact hbad hhF
        have havg_diff : |avgN (h • x) - avgN (h • xp)| ≤ 2 * η := by
          dsimp [avgN]
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcardN_pos), ← Finset.sum_sub_distrib]
          let S₁ := (F N).filter fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))
          let S₂ := (F N).filter fun g ↦ ¬ (r ≤ dist (g • (h • xp)) (g • (h • x)))
          have htri : |∑ g ∈ F N, (f (g • (h • x)) - f (g • (h • xp)))| ≤
              (∑ g ∈ S₁, |f (g • (h • x)) - f (g • (h • xp))|) +
                ∑ g ∈ S₂, |f (g • (h • x)) - f (g • (h • xp))| := by
            calc |∑ g ∈ F N, (f (g • (h • x)) - f (g • (h • xp)))|
                ≤ ∑ g ∈ F N, |f (g • (h • x)) - f (g • (h • xp))| := Finset.abs_sum_le_sum_abs _ _
              _ = (∑ g ∈ S₁, |f (g • (h • x)) - f (g • (h • xp))|) +
                    ∑ g ∈ S₂, |f (g • (h • x)) - f (g • (h • xp))| :=
                  (Finset.sum_filter_add_sum_filter_not (F N)
                    (fun g ↦ r ≤ dist (g • (h • xp)) (g • (h • x))) _).symm
          have hb₁ : ∑ g ∈ S₁, |f (g • (h • x)) - f (g • (h • xp))| ≤
              (S₁.card : ℝ) * 1 := by
            calc ∑ g ∈ S₁, |f (g • (h • x)) - f (g • (h • xp))|
                ≤ ∑ _g ∈ S₁, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun g _ ↦ ?_
                    rw [abs_le]; constructor <;> linarith [hf01 (g • (h • x)), hf01 (g • (h • xp))]
              _ = (S₁.card : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
          have hb₂ : ∑ g ∈ S₂, |f (g • (h • x)) - f (g • (h • xp))| ≤
              ((F N).card : ℝ) * η := by
            calc ∑ g ∈ S₂, |f (g • (h • x)) - f (g • (h • xp))|
                ≤ ∑ _g ∈ S₂, η := by
                    refine Finset.sum_le_sum fun g hg ↦ ?_
                    have hlt_r : dist (g • (h • xp)) (g • (h • x)) < r :=
                      lt_of_not_ge (Finset.mem_filter.mp hg).2
                    rw [abs_sub_comm]
                    exact (hr_uc _ _ hlt_r).le
              _ = (S₂.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((F N).card : ℝ) * η :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hη.le
          calc ((F N).card : ℝ)⁻¹ * |∑ g ∈ F N, (f (g • (h • x)) - f (g • (h • xp)))|
              ≤ ((F N).card : ℝ)⁻¹ * ((S₁.card : ℝ) * 1 + ((F N).card : ℝ) * η) := by
                  gcongr
                  linarith
            _ = ((S₁.card : ℝ) / ((F N).card : ℝ)) + η := by
                  field_simp [hcardN_pos.ne']
            _ ≤ η + η := by
                  gcongr
                  exact ((div_lt_iff₀ hcardN_pos).mpr (by simpa [S₁] using hnot_bad)).le
            _ = 2 * η := by ring
        simp only [U, mem_ofPred_eq] at hhU
        simp only [W, mem_ofPred_eq]
        have htri3 : |avgN (h • x) - c_0| ≤
            |avgN (h • x) - avgN (h • xp)| + |avgN (h • xp) - c_p| + |c_p - c_0| := by
          calc |avgN (h • x) - c_0|
              = |(avgN (h • x) - avgN (h • xp)) + ((avgN (h • xp) - c_p) + (c_p - c_0))| := by
                  ring_nf
            _ ≤ |avgN (h • x) - avgN (h • xp)| + |(avgN (h • xp) - c_p) + (c_p - c_0)| :=
                  abs_add_le _ _
            _ ≤ |avgN (h • x) - avgN (h • xp)| + (|avgN (h • xp) - c_p| + |c_p - c_0|) := by
                  gcongr; exact abs_add_le _ _
            _ = |avgN (h • x) - avgN (h • xp)| + |avgN (h • xp) - c_p| + |c_p - c_0| := by ring
        linarith
    have heval_emp : ∀ (y : X) (S : Set X), MeasurableSet S →
        (empiricalMeasure G X F M y : Measure X) S =
          ENNReal.ofReal ((((F M).filter fun h ↦ h • y ∈ S).card : ℝ) / ((F M).card : ℝ)) := by
      intro y S hS
      rw [toMeasure_empiricalMeasure_of_nonempty (hF.1 M), smul_apply, smul_eq_mul]
      have hsum_dirac : (∑ f ∈ F M, Measure.dirac (f • y)) S =
          (((F M).filter fun h ↦ h • y ∈ S).card : ℝ≥0∞) := by
        induction F M using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, add_apply, ih, Finset.filter_insert]
            by_cases haS : a • y ∈ S
            · have hnot : a ∉ s.filter (fun h ↦ h • y ∈ S) :=
                fun h ↦ ha (Finset.mem_filter.mp h).1
              simp [Measure.dirac_apply' _ hS, haS, Finset.card_insert_of_notMem hnot, add_comm]
            · simp [Measure.dirac_apply' _ hS, haS]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcardM_pos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, hsum_dirac]
    rw [heval_emp x W hW_closed.measurableSet]
    apply ENNReal.ofReal_le_ofReal
    have hU_real : 1 - 2 * η ≤
        (((F M).filter fun h ↦ h • xp ∈ U).card : ℝ) / ((F M).card : ℝ) := by
      rw [heval_emp xp U hU_open.measurableSet] at hM_U
      by_cases h2 : 1 - 2 * η ≤ 0
      · exact h2.trans (by positivity)
      · push Not at h2
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).mp hM_U).le
    have hcard_good : (((F M).filter fun h ↦ h • xp ∈ U).card : ℝ) ≤
        (((F M).filter fun h ↦ h • x ∈ W).card : ℝ) + (BadH.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hgood_sub).trans (Finset.card_union_le _ _)
    have hdiv_le : (((F M).filter fun h ↦ h • xp ∈ U).card : ℝ) / ((F M).card : ℝ) ≤
        (((F M).filter fun h ↦ h • x ∈ W).card : ℝ) / ((F M).card : ℝ) + η := by
      calc (((F M).filter fun h ↦ h • xp ∈ U).card : ℝ) / ((F M).card : ℝ)
          ≤ ((((F M).filter fun h ↦ h • x ∈ W).card : ℝ) + (BadH.card : ℝ)) /
              ((F M).card : ℝ) := div_le_div_of_nonneg_right hcard_good hcardM_pos.le
        _ = (((F M).filter fun h ↦ h • x ∈ W).card : ℝ) / ((F M).card : ℝ) +
              (BadH.card : ℝ) / ((F M).card : ℝ) := add_div _ _ _
        _ ≤ (((F M).filter fun h ↦ h • x ∈ W).card : ℝ) / ((F M).card : ℝ) + η := by
              gcongr
              exact (div_le_iff₀ hcardM_pos).mpr (by simpa [mul_comm] using hBadH_le)
    linarith
  have hW_limsup : Filter.limsup (fun M ↦ (empiricalMeasure G X F M x : Measure X) W) atTop ≤
      (μ₀ : Measure X) W :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hx_gen hW_closed
  have hW_ge : ENNReal.ofReal (1 - 3 * η) ≤ (μ₀ : Measure X) W :=
    (le_limsup_of_frequently_le hev_W.frequently
      ⟨1, eventually_map.mpr (Eventually.of_forall fun M ↦ prob_le_one)⟩).trans hW_limsup
  by_cases h3 : 1 - 3 * η ≤ 0
  · exact h3.trans ENNReal.toReal_nonneg
  · push Not at h3
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ W)).mp hW_ge

/-- **Theorem 2.6 (`\label{thm:Besicovitch-quasi-genericity-and-ergodicity}`)**: Let
`(μ_p)_{p ∈ ℕ} ⊆ ErgodicProbMeasure G X` and `(x_p)_{p ∈ ℕ}` satisfy `x_p ∈ Gen G X F (μ_p)` and
`besicovitchDist F (x_p) x → 0` along a left Følner sequence `F`. Then there exists an ergodic
measure `μ : ErgodicProbMeasure G X` such that `x ∈ Gen G X F μ` and `μ_p → μ` weak*. -/
theorem exists_ergodicProbMeasure_mem_gen_of_tendsto_besicovitchDist
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    (μs : ℕ → ErgodicProbMeasure G X) (xs : ℕ → X) (x : X)
    (hgen : ∀ p, xs p ∈ Gen G X F (μs p))
    (hlim : Tendsto (fun p ↦ besicovitchDist F (xs p) x) atTop (𝓝 0)) :
    ∃ μ : ErgodicProbMeasure G X, x ∈ Gen G X F μ ∧
      Tendsto (fun p ↦ (μs p : ProbabilityMeasure X)) atTop (𝓝 (μ : ProbabilityMeasure X)) := by
  classical
  have hdiam_zero : ∀ ν₁ ∈ omegaHat G X F x, ∀ ν₂ ∈ omegaHat G X F x, ν₁ = ν₂ := by
    intro ν₁ hν₁ ν₂ hν₂
    refine congr_arg LevyProkhorov.toMeasure (eq_of_dist_eq_zero ?_)
    apply le_antisymm _ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hHD⟩ := hausdorffDist_omegaHat_lt (G := G) (X := X) (ε / 2) (half_pos hε)
    obtain ⟨p, hp'⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    have hp := hp' p le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (besicovitchDist_nonneg F _ _)] at hp
    have hhd_p := hHD F hF.1 (xs p) x hp
    have hsing_p : LevyProkhorov.ofMeasure '' omegaHat G X F (xs p) =
        {LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)} := by
      rw [(isGeneric_iff_omegaHat_eq_singleton F _ _).mp (hgen p), Set.image_singleton]
    have hcomp_x : IsCompact (LevyProkhorov.ofMeasure '' omegaHat G X F x) :=
      (omegaHat_isCompact F x).image LevyProkhorov.continuous_ofMeasure_probabilityMeasure
    have hne_x : (LevyProkhorov.ofMeasure '' omegaHat G X F x).Nonempty :=
      (omegaHat_nonempty F x).image _
    have hd_all : ∀ ν ∈ LevyProkhorov.ofMeasure '' omegaHat G X F x,
        dist (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)) ν < ε / 2 := by
      intro ν hν
      calc dist (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)) ν
          = dist ν (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)) := dist_comm _ _
        _ = Metric.infDist ν {LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)} :=
            Metric.infDist_singleton.symm
        _ ≤ Metric.hausdorffDist (LevyProkhorov.ofMeasure '' omegaHat G X F x)
              {LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)} :=
            Metric.infDist_le_hausdorffDist_of_mem hν
              (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_x (singleton_nonempty _)
                hcomp_x.isBounded isCompact_singleton.isBounded)
        _ = Metric.hausdorffDist {LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)}
              (LevyProkhorov.ofMeasure '' omegaHat G X F x) :=
            Metric.hausdorffDist_comm
        _ < ε / 2 := by rw [← hsing_p]; exact hhd_p
    have d₁ := hd_all _ ⟨ν₁, hν₁, rfl⟩
    have d₂ := hd_all _ ⟨ν₂, hν₂, rfl⟩
    calc dist (LevyProkhorov.ofMeasure ν₁) (LevyProkhorov.ofMeasure ν₂)
        ≤ dist (LevyProkhorov.ofMeasure ν₁)
            (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)) +
            dist (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X))
              (LevyProkhorov.ofMeasure ν₂) :=
          dist_triangle _ _ _
      _ = dist (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X))
            (LevyProkhorov.ofMeasure ν₁) +
            dist (LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X))
              (LevyProkhorov.ofMeasure ν₂) := by
          rw [dist_comm]
      _ ≤ ε / 2 + ε / 2 := add_le_add d₁.le d₂.le
      _ = ε := add_halves ε
  obtain ⟨μ₀, hμ₀_mem⟩ := omegaHat_nonempty F x
  have hsing : omegaHat G X F x = {μ₀} := by
    ext ν
    simp only [mem_singleton_iff]
    exact ⟨fun hν ↦ hdiam_zero ν hν μ₀ hμ₀_mem, fun h ↦ h ▸ hμ₀_mem⟩
  have hx_gen : x ∈ Gen G X F μ₀ := (isGeneric_iff_omegaHat_eq_singleton F μ₀ x).mpr hsing
  have hinv₀ : SMulInvariantMeasure G X (μ₀ : Measure X) :=
    smulInvariantMeasure_of_mem_gen hF hx_gen
  have hμs_lim : Tendsto (fun p ↦ (μs p : ProbabilityMeasure X)) atTop (𝓝 μ₀) := by
    have hμs_lp : Tendsto (fun p ↦ LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X))
        atTop (𝓝 (LevyProkhorov.ofMeasure μ₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hHD⟩ := hausdorffDist_omegaHat_lt (G := G) (X := X) ε hε
      obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hlim δ hδ
      refine ⟨P, fun p hp ↦ ?_⟩
      have hp_lt := hP p hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (besicovitchDist_nonneg F _ _)] at hp_lt
      have hhd_p := hHD F hF.1 (xs p) x hp_lt
      have hsing_p : LevyProkhorov.ofMeasure '' omegaHat G X F (xs p) =
          {LevyProkhorov.ofMeasure (μs p : ProbabilityMeasure X)} := by
        rw [(isGeneric_iff_omegaHat_eq_singleton F _ _).mp (hgen p), Set.image_singleton]
      have hsing_x : LevyProkhorov.ofMeasure '' omegaHat G X F x =
          {LevyProkhorov.ofMeasure μ₀} := by
        rw [hsing, Set.image_singleton]
      rw [hsing_p, hsing_x, Metric.hausdorffDist_singleton] at hhd_p
      exact hhd_p
    exact ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)).symm.continuous.tendsto
      (LevyProkhorov.ofMeasure μ₀)).comp hμs_lp
  have herg₀ : ErgodicSMul G X (μ₀ : Measure X) := by
    rw [_root_.TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant]
    intro B hB hB_inv
    have hprod_zero :
        |(μ₀ : Measure X).real B - ((μ₀ : Measure X).real B) ^ 2| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let η : ℝ := ε / 15
      have hη : 0 < η := by positivity
      obtain ⟨f, hf01, hf_approx⟩ :=
        exists_continuous_approx_indicator (μ := (μ₀ : Measure X)) hB hη
      obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
      let r' : ℝ := min (r / 2) (η ^ 2 / 2)
      have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (by positivity)
      have hint_tendsto :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμs_lim)
          (BoundedContinuousFunction.mkOfCompact f)
      obtain ⟨p₁, hp₁⟩ := Metric.tendsto_atTop.mp hint_tendsto η hη
      obtain ⟨p₂, hp₂⟩ := Metric.tendsto_atTop.mp hlim (r' ^ 2) (by positivity)
      let p : ℕ := max p₁ p₂
      have hp_int : |∫ y, f y ∂((μs p : ProbabilityMeasure X) : Measure X) -
          ∫ y, f y ∂(μ₀ : Measure X)| < η := by
        simpa [Real.dist_eq] using hp₁ p (le_max_left _ _)
      have hp_bes : besicovitchDist F (xs p) x < r' ^ 2 := by
        have := hp₂ p (le_max_right _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (besicovitchDist_nonneg F _ _)] at this
      have hp_dens : besicovitchDensityDist F (fun g ↦ g • xs p) (fun g ↦ g • x) ≤ r' :=
        besicovitchDensityDist_le_of_besicovitchSeqDist_lt hF.1 hr'_pos hp_bes
      have hmean_p := tendsto_l1_folnerAverage_of_ergodicSMul
        (μ := ((μs p : ProbabilityMeasure X) : Measure X)) hF f
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmean_p (η ^ 2) (by positivity)
      have hN_l1 : ∫ y, |((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y) -
          ∫ z, f z ∂((μs p : ProbabilityMeasure X) : Measure X)|
          ∂((μs p : ProbabilityMeasure X) : Measure X) < η ^ 2 := by
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
      have hsum_cont : Continuous (fun y ↦ ∑ h ∈ F N, f (h • y)) := by
        induction F N using Finset.induction_on with
        | empty =>
            have hempty : (fun _ : X ↦ ∑ h ∈ (∅ : Finset G), f (h • ‹_›)) = fun _ ↦ (0 : ℝ) := by
              ext; simp
            simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
        | insert a s ha ih =>
            have hstep : (fun y ↦ ∑ h ∈ insert a s, f (h • y)) =
                fun y ↦ f (a • y) + ∑ h ∈ s, f (h • y) := by
              ext y; exact Finset.sum_insert ha
            rw [hstep]
            exact (f.continuous.comp (continuous_const_smul a)).add ih
      let avgN : ContinuousMap X ℝ :=
        ⟨fun y ↦ ((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y), continuous_const.mul hsum_cont⟩
      let c_p : ℝ := ∫ z, f z ∂((μs p : ProbabilityMeasure X) : Measure X)
      let c_0 : ℝ := ∫ z, f z ∂(μ₀ : Measure X)
      have h01_avg : ∀ y, 0 ≤ avgN y ∧ avgN y ≤ 1 := fun y ↦ by
        have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 N))
        refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun h _ ↦ (hf01 _).1), ?_⟩
        calc ((F N).card : ℝ)⁻¹ * ∑ h ∈ F N, f (h • y)
            ≤ ((F N).card : ℝ)⁻¹ * ∑ _h ∈ F N, (1 : ℝ) := by
              gcongr with h _; exact (hf01 _).2
          _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']
      let U : Set X := {y : X | |avgN y - c_p| < η}
      have hU_open : IsOpen U :=
        isOpen_lt (avgN.continuous.sub continuous_const).abs continuous_const
      have hμp_Uc : (((μs p : ProbabilityMeasure X) : Measure X) Uᶜ).toReal ≤ η := by
        have hmarkov : η * (((μs p : ProbabilityMeasure X) : Measure X) Uᶜ).toReal ≤
            ∫ y, |avgN y - c_p| ∂((μs p : ProbabilityMeasure X) : Measure X) := by
          have hint_avg : Integrable (fun y ↦ |avgN y - c_p|)
              ((μs p : ProbabilityMeasure X) : Measure X) :=
            Integrable.of_bound ((avgN.continuous.sub continuous_const).abs.aestronglyMeasurable) 2
              (Eventually.of_forall fun y ↦ by
                have h01_cp : 0 ≤ c_p ∧ c_p ≤ 1 := by
                  refine ⟨integral_nonneg fun y ↦ (hf01 y).1, ?_⟩
                  calc ∫ y, f y ∂((μs p : ProbabilityMeasure X) : Measure X)
                      ≤ ∫ _y : X, (1 : ℝ) ∂((μs p : ProbabilityMeasure X) : Measure X) :=
                        integral_mono (f.continuous.integrable_of_hasCompactSupport
                          (HasCompactSupport.of_compactSpace f)) (integrable_const 1)
                          fun y ↦ (hf01 y).2
                    _ = 1 := by simp
                rw [Real.norm_eq_abs, abs_abs, abs_le]
                constructor <;> linarith [h01_avg y])
          calc η * (((μs p : ProbabilityMeasure X) : Measure X) Uᶜ).toReal
              = ∫ _y in Uᶜ, η ∂((μs p : ProbabilityMeasure X) : Measure X) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∫ y in Uᶜ, |avgN y - c_p| ∂((μs p : ProbabilityMeasure X) : Measure X) := by
                refine setIntegral_mono_on (integrable_const η).integrableOn hint_avg.integrableOn
                  hU_open.isClosed_compl.measurableSet fun y hy ↦ ?_
                simp only [U, mem_compl_iff, mem_ofPred_eq, not_lt] at hy
                exact hy
            _ ≤ ∫ y, |avgN y - c_p| ∂((μs p : ProbabilityMeasure X) : Measure X) :=
                setIntegral_le_integral hint_avg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        calc (((μs p : ProbabilityMeasure X) : Measure X) Uᶜ).toReal
            = η⁻¹ * (η * (((μs p : ProbabilityMeasure X) : Measure X) Uᶜ).toReal) := by
              field_simp [hη.ne']
          _ ≤ η⁻¹ * ∫ y, |avgN y - c_p| ∂((μs p : ProbabilityMeasure X) : Measure X) := by
              gcongr
          _ ≤ η⁻¹ * (η ^ 2) := mul_le_mul_of_nonneg_left hN_l1.le (inv_nonneg.mpr hη.le)
          _ = η := by field_simp [hη.ne']
      let W : Set X := {y : X | |avgN y - c_0| ≤ 4 * η}
      have hW_closed : IsClosed W :=
        isClosed_le (avgN.continuous.sub continuous_const).abs continuous_const
      have hdens_bad : upperAsympDensityF F {g : G | r ≤ dist (g • xs p) (g • x)} < η ^ 2 := by
        have hp_dens_lt : besicovitchDensityDist F (fun g ↦ g • xs p) (fun g ↦ g • x) <
            min r (η ^ 2) := by
          refine hp_dens.trans_lt ?_
          rw [lt_min_iff]
          exact ⟨(min_le_left _ _).trans_lt (half_lt_self hr_pos),
            (min_le_right _ _).trans_lt (half_lt_self (by positivity))⟩
        have hnonempty_s : {s : ℝ | 0 < s ∧ upperAsympDensityF F
            {g : G | s ≤ dist (g • xs p) (g • x)} < s}.Nonempty :=
          ⟨2, two_pos, (upperAsympDensityF_le_one F _).trans_lt one_lt_two⟩
        obtain ⟨s, hs_mem, hs_lt⟩ :=
          (csInf_lt_iff ⟨0, by rintro _ ⟨hs0, _⟩; exact hs0.le⟩ hnonempty_s).mp hp_dens_lt
        have hs_dens := hs_mem.2
        have hs_lt_r : s < r := hs_lt.trans_le (min_le_left _ _)
        have hs_lt_eta2 : s < η ^ 2 := hs_lt.trans_le (min_le_right _ _)
        have hsub : {g : G | r ≤ dist (g • xs p) (g • x)} ⊆
            {g : G | s ≤ dist (g • xs p) (g • x)} := fun g hg ↦ hs_lt_r.le.trans hg
        exact (upperAsympDensityF_mono F hsub).trans_lt (hs_dens.trans hs_lt_eta2)
      have hW_ge : 1 - 3 * η ≤ ((μ₀ : Measure X) W).toReal :=
        exists_closed_measure_ge_of_small_bad_density hF (hgen p) hx_gen hf01 hη hr_uc
          hp_int hμp_Uc hdens_bad
      have hWc_le : ((μ₀ : Measure X) Wᶜ).toReal ≤ 3 * η := by
        have hsum := prob_add_prob_compl (μ := (μ₀ : Measure X)) hW_closed.measurableSet
        have hsum_real : ((μ₀ : Measure X) W).toReal + ((μ₀ : Measure X) Wᶜ).toReal = 1 := by
          have := congrArg ENNReal.toReal hsum
          simpa [ENNReal.toReal_add (measure_ne_top _ W) (measure_ne_top _ Wᶜ)] using this
        linarith
      have h01_c0 : 0 ≤ c_0 ∧ c_0 ≤ 1 := by
        refine ⟨integral_nonneg fun y ↦ (hf01 y).1, ?_⟩
        calc ∫ y, f y ∂(μ₀ : Measure X)
            ≤ ∫ _y : X, (1 : ℝ) ∂(μ₀ : Measure X) :=
              integral_mono (f.continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace f)) (integrable_const 1) fun y ↦ (hf01 y).2
          _ = 1 := by simp
      have hint_f : Integrable f (μ₀ : Measure X) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (μ₀ : Measure X) :=
        (integrable_const (1 : ℝ)).indicator hB
      have hint_avgN : Integrable avgN (μ₀ : Measure X) :=
        avgN.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace avgN)
      have h_ind_avg_eq : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) =
          ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X) := by
        have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 N))
        have hprod_eq : (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y) =
            fun y ↦ ∑ h ∈ F N,
              ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)) := by
          ext y
          dsimp [avgN]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          ring
        have hint_term : ∀ h : G, Integrable
            (fun y ↦ ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)))
            (μ₀ : Measure X) := fun h ↦ by
          refine Integrable.of_bound
            ((hint_ind.aestronglyMeasurable.mul
              (f.continuous.comp (continuous_const_smul h)).aestronglyMeasurable).const_mul _)
            ((F N).card : ℝ)⁻¹ (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), abs_mul]
          have h1 : |B.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
            by_cases hy : y ∈ B <;> simp [hy]
          have h2 : |f (h • y)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hf01 (h • y)]
          calc ((F N).card : ℝ)⁻¹ * (|B.indicator (fun _ ↦ (1 : ℝ)) y| * |f (h • y)|)
              ≤ ((F N).card : ℝ)⁻¹ * (1 * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (inv_nonneg.mpr hpos.le)
            _ = ((F N).card : ℝ)⁻¹ := by ring
        have hint_sum : ∀ S : Finset G,
            Integrable (fun y ↦ ∑ h ∈ S,
              ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)))
              (μ₀ : Measure X) ∧
            ∫ y, (∑ h ∈ S,
              ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)))
              ∂(μ₀ : Measure X) =
            ∑ h ∈ S, ∫ y,
              ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y))
              ∂(μ₀ : Measure X) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
              refine ⟨?_, ?_⟩
              · simp
              · simp
          | insert a s ha ih =>
              have hstep : (fun y ↦ ∑ h ∈ insert a s,
                  ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y))) =
                  fun y ↦ ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (a • y)) +
                    ∑ h ∈ s,
                      ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)) := by
                ext y; exact Finset.sum_insert ha
              refine ⟨?_, ?_⟩
              · rw [hstep]; exact (hint_term a).add ih.1
              · rw [hstep, integral_add (hint_term a) ih.1, ih.2, Finset.sum_insert ha]
        rw [hprod_eq, (hint_sum (F N)).2]
        have hterm : ∀ h ∈ F N,
            ∫ y, ((F N).card : ℝ)⁻¹ * (B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y))
              ∂(μ₀ : Measure X) =
            ((F N).card : ℝ)⁻¹ * ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X) := by
          intro h _
          rw [integral_const_mul]
          congr 1
          have heq_B : (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * f (h • y)) =
              fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (h • y) * f (h • y) := by
            ext y
            have hmem : y ∈ B ↔ h • y ∈ B := by
              change y ∈ B ↔ y ∈ (fun x ↦ h • x) ⁻¹' B
              rw [hB_inv h]
            by_cases hyB : y ∈ B
            · simp [hyB, hmem.mp hyB]
            · have hnot : h • y ∉ B := fun hh ↦ hyB (hmem.mpr hh)
              simp [hyB, hnot]
          rw [heq_B]
          exact ((measurePreserving_smul h (μ₀ : Measure X)).integral_comp
            (Homeomorph.smul h).measurableEmbedding
            (fun z ↦ B.indicator (fun _ ↦ (1 : ℝ)) z * f z))
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hpos.ne', one_mul]
      have hstep1 : |∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X) -
          (μ₀ : Measure X).real B| < η := by
        have hrew : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X) -
            (μ₀ : Measure X).real B =
            ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y *
              (f y - B.indicator (fun _ ↦ (1 : ℝ)) y) ∂(μ₀ : Measure X) := by
          have hint1 :
              Integrable (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * f y) (μ₀ : Measure X) :=
            (hint_f.indicator hB).congr (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ B <;> simp [hy])
          have hint2 : Integrable (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y *
              B.indicator (fun _ ↦ (1 : ℝ)) y) (μ₀ : Measure X) :=
            (hint_ind.indicator hB).congr (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ B <;> simp [hy])
          have hsq : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * B.indicator (fun _ ↦ (1 : ℝ)) y
              ∂(μ₀ : Measure X) = (μ₀ : Measure X).real B := by
            have heq :
                (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * B.indicator (fun _ ↦ (1 : ℝ)) y) =
                B.indicator (fun _ ↦ (1 : ℝ)) := by
              ext y; by_cases hy : y ∈ B <;> simp [hy]
            rw [heq, integral_indicator hB]; simp [Measure.real]
          rw [← hsq, ← integral_sub hint1 hint2]
          congr 1; ext y; ring
        rw [hrew]
        calc |∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y *
              (f y - B.indicator (fun _ ↦ (1 : ℝ)) y) ∂(μ₀ : Measure X)|
            ≤ ∫ y, |B.indicator (fun _ ↦ (1 : ℝ)) y *
                (f y - B.indicator (fun _ ↦ (1 : ℝ)) y)| ∂(μ₀ : Measure X) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, |f y - B.indicator (fun _ ↦ (1 : ℝ)) y| ∂(μ₀ : Measure X) := by
              refine integral_mono ?_ ?_ fun y ↦ ?_
              · exact (((hint_f.sub hint_ind).indicator hB).congr (Eventually.of_forall fun y ↦ by
                  by_cases hy : y ∈ B <;> simp [hy])).abs
              · exact (hint_f.sub hint_ind).abs
              · rw [abs_mul]
                have hle1 : |B.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
                  by_cases hy : y ∈ B <;> simp [hy]
                exact mul_le_of_le_one_left (abs_nonneg _) hle1
          _ < η := hf_approx
      have hstep2 : |∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) -
          (μ₀ : Measure X).real B * c_0| ≤ 7 * η := by
        have hrew : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) -
            (μ₀ : Measure X).real B * c_0 =
            ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * (avgN y - c_0) ∂(μ₀ : Measure X) := by
          have hint1 :
              Integrable (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y) (μ₀ : Measure X) :=
            (hint_avgN.indicator hB).congr (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ B <;> simp [hy])
          have hint2 :
              Integrable (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * c_0) (μ₀ : Measure X) :=
            hint_ind.mul_const c_0
          have hc0_eq : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * c_0 ∂(μ₀ : Measure X) =
              (μ₀ : Measure X).real B * c_0 := by
            rw [integral_mul_const, integral_indicator hB]; simp [Measure.real]
          rw [← hc0_eq, ← integral_sub hint1 hint2]
          congr 1; ext y; ring
        rw [hrew]
        have hint_diff : Integrable (fun y ↦ |avgN y - c_0|) (μ₀ : Measure X) :=
          (hint_avgN.sub (integrable_const c_0)).abs
        calc |∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * (avgN y - c_0) ∂(μ₀ : Measure X)|
            ≤ ∫ y, |B.indicator (fun _ ↦ (1 : ℝ)) y * (avgN y - c_0)| ∂(μ₀ : Measure X) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, |avgN y - c_0| ∂(μ₀ : Measure X) := by
              refine integral_mono ?_ hint_diff fun y ↦ ?_
              · exact ((((hint_avgN.sub (integrable_const c_0)).indicator hB)).congr
                  (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])).abs
              · rw [abs_mul]
                have hle1 : |B.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
                  by_cases hy : y ∈ B <;> simp [hy]
                exact mul_le_of_le_one_left (abs_nonneg _) hle1
          _ = (∫ y in W, |avgN y - c_0| ∂(μ₀ : Measure X)) +
                ∫ y in Wᶜ, |avgN y - c_0| ∂(μ₀ : Measure X) :=
              (MeasureTheory.integral_add_compl hW_closed.measurableSet hint_diff).symm
          _ ≤ (∫ _y in W, 4 * η ∂(μ₀ : Measure X)) +
                ∫ _y in Wᶜ, (1 : ℝ) ∂(μ₀ : Measure X) := by
              refine add_le_add ?_ ?_
              · refine setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
                  hW_closed.measurableSet fun y hy ↦ ?_
                exact hy
              · refine setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn
                  hW_closed.isOpen_compl.measurableSet fun y _ ↦ ?_
                rw [abs_le]; constructor <;> linarith [h01_avg y]
          _ = 4 * η * ((μ₀ : Measure X) W).toReal + ((μ₀ : Measure X) Wᶜ).toReal := by
              simp [Measure.real, mul_comm]
          _ ≤ 4 * η * 1 + 3 * η := by
              gcongr
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          _ = 7 * η := by ring
      have hstep3 : |(μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2| < η := by
        have hB_le1 : (μ₀ : Measure X).real B ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        have hB_nn : 0 ≤ (μ₀ : Measure X).real B := ENNReal.toReal_nonneg
        have hc0_diff : |c_0 - (μ₀ : Measure X).real B| < η := by
          have hrew : c_0 - (μ₀ : Measure X).real B =
              ∫ y, (f y - B.indicator (fun _ ↦ (1 : ℝ)) y) ∂(μ₀ : Measure X) := by
            rw [integral_sub hint_f hint_ind, integral_indicator hB]; simp [Measure.real, c_0]
          rw [hrew]
          exact abs_integral_le_integral_abs.trans_lt hf_approx
        calc |(μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2|
            = (μ₀ : Measure X).real B * |c_0 - (μ₀ : Measure X).real B| := by
                have hfac : (μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2 =
                    (μ₀ : Measure X).real B * (c_0 - (μ₀ : Measure X).real B) := by ring
                rw [hfac, abs_mul, abs_of_nonneg hB_nn]
          _ ≤ 1 * |c_0 - (μ₀ : Measure X).real B| :=
                mul_le_mul_of_nonneg_right hB_le1 (abs_nonneg _)
          _ = |c_0 - (μ₀ : Measure X).real B| := one_mul _
          _ < η := hc0_diff
      have htri_all : |(μ₀ : Measure X).real B - ((μ₀ : Measure X).real B) ^ 2| < 9 * η := by
        calc |(μ₀ : Measure X).real B - ((μ₀ : Measure X).real B) ^ 2|
            = |((μ₀ : Measure X).real B -
                  ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X)) +
                ((∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) -
                    (μ₀ : Measure X).real B * c_0) +
                  ((μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2))| := by
                rw [h_ind_avg_eq]; ring_nf
          _ ≤ |(μ₀ : Measure X).real B -
                  ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X)| +
                |(∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) -
                    (μ₀ : Measure X).real B * c_0) +
                  ((μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2)| :=
                abs_add_le _ _
          _ ≤ |(μ₀ : Measure X).real B -
                  ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂(μ₀ : Measure X)| +
                (|∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * avgN y ∂(μ₀ : Measure X) -
                    (μ₀ : Measure X).real B * c_0| +
                  |(μ₀ : Measure X).real B * c_0 - ((μ₀ : Measure X).real B) ^ 2|) := by
                gcongr; exact abs_add_le _ _
          _ < η + (7 * η + η) := by
                rw [abs_sub_comm]
                linarith
          _ = 9 * η := by ring
      have h9η : 9 * η < ε := by dsimp [η]; linarith
      exact htri_all.le.trans h9η.le
    have hprod_eq : (μ₀ : Measure X).real B - ((μ₀ : Measure X).real B) ^ 2 = 0 :=
      abs_nonpos_iff.mp hprod_zero
    have hfac : (μ₀ : Measure X).real B * (1 - (μ₀ : Measure X).real B) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (ae_iff.mpr (by simpa using h0.resolve_right (measure_ne_top _ B))))
    · have hreal1 : (μ₀ : Measure X).real B = 1 := by linarith
      have hB1 : (μ₀ : Measure X) B = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ B), ← Measure.real,
          hreal1, ENNReal.ofReal_one]
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inl (ae_iff.mpr (by
          have hc : {a : X | a ∉ B} = Bᶜ := rfl
          rw [hc, prob_compl_eq_one_sub hB, hB1, tsub_self 1])))
  exact ⟨⟨μ₀, herg₀⟩, hx_gen, hμs_lim⟩

end ErgodicityPreservation

end Papers.arxiv_2510_26572
