module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18367.CircleWassersteinConvexity

import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Rabin et al. (2011) `L^p` Circular Wasserstein Quantile Formula

Formalization of the Rabin et al. (2011) `L^p` circular Wasserstein quantile representation and
existence of an optimal quantile shift for `p ∈ [1, ∞)` from Section 2.1 of Otani and Matsuda,
*Wasserstein projection estimators for circular distributions* (`arXiv:2510.18367v2`, lines
149–152).

All statements are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main statements

* `Papers.arxiv_2510_18367.exists_optimal_shift_wassersteinEDist_addCircle_rpow` and
  `Papers.arxiv_2510_18367.wassersteinEDist_addCircle_rpow_eq_iInf_quantile`: `p`-th power
  Rabin et al. (2011) `L^p` circular Wasserstein formula and existence of an optimal shift.
* `Papers.arxiv_2510_18367.exists_optimal_shift_wassersteinEDist_addCircle` and
  `Papers.arxiv_2510_18367.wassersteinEDist_addCircle_eq_iInf_quantile_rpow`: literal `1/p`-power
  Rabin et al. (2011) `L^p` circular Wasserstein formula (`West_circle_arxiv_v2.tex`, line 150).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosFormulaQuantile : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Fundamental-interval quantiles and `L^p` circular Wasserstein formula -/

/-- Quantile formula for a probability measure on `ℝ` supported on `[c, c + 2 * π]` projecting to
`ν` on `AddCircle (2 * π)`. -/
private theorem quantile_eq_shiftedPeriodicQuantile_of_ae_mem_Icc
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν]
    (ν' : Measure ℝ) [IsProbabilityMeasure ν']
    (hproj : ν'.map ((↑) : ℝ → AddCircle (2 * π)) = ν)
    (c : ℝ) (hsupp : ∀ᵐ y ∂ν', y ∈ Icc c (c + 2 * π)) :
    ∀ u ∈ Ioo (0 : ℝ) 1,
      ν'.quantile u = shiftedPeriodicQuantile ν (periodicCdf ν c - ν'.real {c}) u := by
  set α : ℝ := periodicCdf ν c - ν'.real {c}
  have hnull_compl : ν' (Icc c (c + 2 * π))ᶜ = 0 := ae_iff.mp hsupp
  have hq_meas : Measurable ((↑) : ℝ → AddCircle (2 * π)) := AddCircle.measurable_mk'
  have hper_2pi : ∀ x : ℝ, ((x + 2 * π : ℝ) : AddCircle (2 * π)) = (x : AddCircle (2 * π)) :=
    fun x ↦ by rw [QuotientAddGroup.mk_add]; simp
  have hsub_meas : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioo c (c + 2 * π) →
      ν' E = ν (((↑) : ℝ → AddCircle (2 * π)) '' E) := by
    intro E hE hE_sub
    have hpre_inter : (((↑) : ℝ → AddCircle (2 * π)) ⁻¹'
        (((↑) : ℝ → AddCircle (2 * π)) '' E)) ∩ Icc c (c + 2 * π) = E := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨z, hzE, hzy⟩, hyc, hyc2⟩
        rcases eq_or_lt_of_le hyc with rfl | hyc_lt
        · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨(hE_sub hzE).1, (hE_sub hzE).2.le⟩
            ⟨by linarith [Real.two_pi_pos], le_rfl⟩).mp (hzy.trans (hper_2pi c).symm)
          linarith [(hE_sub hzE).2]
        · exact ((AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨(hE_sub hzE).1, (hE_sub hzE).2.le⟩
            ⟨hyc_lt, hyc2⟩).mp hzy) ▸ hzE
      · intro hyE; exact ⟨⟨y, hyE, rfl⟩, (hE_sub hyE).1.le, (hE_sub hyE).2.le⟩
    have himg_meas : MeasurableSet (((↑) : ℝ → AddCircle (2 * π)) '' E) := by
      have h_eq_ioc : (((↑) : ℝ → AddCircle (2 * π)) '' E) =
          (AddCircle.equivIoc (2 * π) c) ⁻¹' (Subtype.val ⁻¹' E) := by
        ext θ; simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨y, hyE, rfl⟩
          rw [AddCircle.equivIoc_coe_eq ⟨(hE_sub hyE).1, (hE_sub hyE).2.le⟩]; exact hyE
        · intro hθ; refine ⟨(AddCircle.equivIoc (2 * π) c θ : ℝ), hθ, AddCircle.coe_equivIoc⟩
      rw [h_eq_ioc]
      exact (AddCircle.measurableEquivIoc (2 * π) c).measurable (measurable_subtype_coe hE)
    have hnull1 : ν' ((((↑) : ℝ → AddCircle (2 * π)) ⁻¹'
        (((↑) : ℝ → AddCircle (2 * π)) '' E)) \ Icc c (c + 2 * π)) = 0 :=
      measure_mono_null (fun _ hy ↦ hy.2) hnull_compl
    rw [← hproj, Measure.map_apply hq_meas himg_meas,
      ← measure_inter_add_sdiff (((↑) : ℝ → AddCircle (2 * π)) ⁻¹'
        (((↑) : ℝ → AddCircle (2 * π)) '' E)) measurableSet_Icc,
      hnull1, add_zero, hpre_inter]
  have hnu_ioc_eq : ∀ a b : ℝ, a ∈ Ico (0 : ℝ) (2 * π) → b ∈ Ico (0 : ℝ) (2 * π) → a ≤ b →
      ν (((↑) : ℝ → AddCircle (2 * π)) '' Ioc a b) =
        ENNReal.ofReal (periodicCdf ν b - periodicCdf ν a) := by
    intro a b ha hb hab
    have himg_eq : (((↑) : ℝ → AddCircle (2 * π)) '' Ioc a b) =
        (AddCircle.equivIco (2 * π) 0) ⁻¹' (Subtype.val ⁻¹' Ioc a b) := by
      ext θ; simp only [mem_image, mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨y, ⟨hya, hyb⟩, rfl⟩
        have hy_ico : y ∈ Ico (0 : ℝ) (0 + 2 * π) := by
          rw [zero_add]; exact ⟨ha.1.trans hya.le, hyb.trans_lt hb.2⟩
        rw [AddCircle.equivIco_coe_eq hy_ico]; exact ⟨hya, hyb⟩
      · intro hθ; refine ⟨(AddCircle.equivIco (2 * π) 0 θ : ℝ), hθ, AddCircle.coe_equivIco⟩
    have hmap0 : (liftCircleMeasure ν) (Ioc a b) =
        ν (((↑) : ℝ → AddCircle (2 * π)) '' Ioc a b) := by
      rw [liftCircleMeasure_def, Measure.map_apply measurable_equivIco_addCircle measurableSet_Ioc,
        himg_eq]; rfl
    have hcdf_eq : (liftCircleMeasure ν) (Ioc a b) =
        ENNReal.ofReal (cdf (liftCircleMeasure ν) b - cdf (liftCircleMeasure ν) a) := by
      have hdisj_ab : Disjoint (Iic a) (Ioc a b) :=
        Set.disjoint_left.mpr fun y (hy1 : y ≤ a) (hy2 : a < y ∧ y ≤ b) ↦ not_lt.mpr hy1 hy2.1
      have hmeas_b : (liftCircleMeasure ν) (Iic b) =
          (liftCircleMeasure ν) (Iic a) + (liftCircleMeasure ν) (Ioc a b) := by
        rw [← Iic_union_Ioc_eq_Iic hab, measure_union hdisj_ab measurableSet_Ioc]
      rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def, hmeas_b,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_left,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← hmap0, hcdf_eq, periodicCdf_eq_cdf_of_mem_Ico ν ha.1 ha.2,
      periodicCdf_eq_cdf_of_mem_Ico ν hb.1 hb.2]
  have hmid_formula : ∀ x : ℝ, c ≤ x → x < c + 2 * π →
      cdf ν' x = periodicCdf ν x - α := by
    intro x hcx hxc2
    have hdecomp : Iic x ∩ Icc c (c + 2 * π) = {c} ∪ Ioc c x := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨hyx, hyc, _⟩
        rcases eq_or_lt_of_le hyc with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hyx⟩
      · rintro (rfl | ⟨hlt, hyx⟩)
        · exact ⟨hcx, le_rfl, by linarith [Real.two_pi_pos]⟩
        · exact ⟨hyx, hlt.le, hyx.trans hxc2.le⟩
    have hdisj : Disjoint ({c} : Set ℝ) (Ioc c x) := by
      rw [Set.disjoint_left]; rintro y rfl ⟨hlt, _⟩; exact lt_irrefl _ hlt
    have hnull2 : ν' (Iic x \ Icc c (c + 2 * π)) = 0 :=
      measure_mono_null (fun _ hy ↦ hy.2) hnull_compl
    have hmeas_iic : ν' (Iic x) = ν' {c} + ν' (Ioc c x) := by
      rw [← measure_inter_add_sdiff (Iic x) measurableSet_Icc,
        hnull2, add_zero, hdecomp, measure_union hdisj measurableSet_Ioc]
    have hioc_val : ν' (Ioc c x) = ENNReal.ofReal (periodicCdf ν x - periodicCdf ν c) := by
      rw [hsub_meas (Ioc c x) measurableSet_Ioc fun y hy ↦ ⟨hy.1, hy.2.trans_lt hxc2⟩]
      set k : ℤ := ⌊c / (2 * π)⌋
      have hk_le : (k : ℝ) * (2 * π) ≤ c := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
      have hk_lt : c < ((k : ℝ) + 1) * (2 * π) :=
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
      set c₀ : ℝ := c - (k : ℝ) * (2 * π)
      have hc₀_mem : c₀ ∈ Ico (0 : ℝ) (2 * π) := ⟨by linarith, by linarith⟩
      have hshift_img : ∀ (m : ℤ) (E : Set ℝ),
          (((↑) : ℝ → AddCircle (2 * π)) '' E) =
          (((↑) : ℝ → AddCircle (2 * π)) '' ((fun y ↦ y - (m : ℝ) * (2 * π)) '' E)) := by
        intro m E; ext θ; simp only [mem_image, exists_exists_and_eq_and]
        have hper : ((((-m : ℤ) • (2 * π) : ℝ) : AddCircle (2 * π))) = 0 :=
          (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨-m, rfl⟩
        have hcoe_m : ∀ y : ℝ, ((y - (m : ℝ) * (2 * π) : ℝ) : AddCircle (2 * π)) =
            (y : AddCircle (2 * π)) := fun y ↦ by
          have hrew : y - (m : ℝ) * (2 * π) = y + ((-m : ℤ) • (2 * π) : ℝ) := by
            rw [zsmul_eq_mul]; push_cast; ring
          rw [hrew, QuotientAddGroup.mk_add, hper, add_zero]
        simp_rw [hcoe_m]
      rcases lt_or_ge (x - (k : ℝ) * (2 * π)) (2 * π) with hx0_lt | hx0_ge
      · set x₀ : ℝ := x - (k : ℝ) * (2 * π)
        have hx₀_mem : x₀ ∈ Ico (0 : ℝ) (2 * π) := ⟨by linarith, hx0_lt⟩
        have himg_shift : (fun y ↦ y - (k : ℝ) * (2 * π)) '' Ioc c x = Ioc c₀ x₀ := by
          ext y; simp only [mem_image, mem_Ioc]
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            exact ⟨by dsimp only [c₀]; linarith, by dsimp only [x₀]; linarith⟩
          · rintro ⟨hy1, hy2⟩
            exact ⟨y + (k : ℝ) * (2 * π),
              ⟨by dsimp only [c₀] at hy1; linarith, by dsimp only [x₀] at hy2; linarith⟩, by ring⟩
        rw [hshift_img k (Ioc c x), himg_shift,
          hnu_ioc_eq c₀ x₀ hc₀_mem hx₀_mem (by dsimp only [c₀, x₀]; linarith)]
        have hc_eq : c = c₀ + (k : ℝ) * (2 * π) := by dsimp only [c₀]; ring
        have hx_eq : x = x₀ + (k : ℝ) * (2 * π) := by dsimp only [x₀]; ring
        rw [hc_eq, hx_eq, periodicCdf_add_int_mul_two_pi, periodicCdf_add_int_mul_two_pi]
        congr 1; ring
      · set x₀ : ℝ := x - ((k : ℝ) + 1) * (2 * π)
        have hx₀_mem : x₀ ∈ Ico (0 : ℝ) (2 * π) :=
          ⟨by linarith, by dsimp only [c₀] at hc₀_mem; linarith⟩
        have hx₀_lt_c₀ : x₀ < c₀ := by dsimp only [x₀, c₀]; linarith
        have hsplit : Ioc c x = Ioc c (((k : ℝ) + 1) * (2 * π)) ∪
            Ioc (((k : ℝ) + 1) * (2 * π)) x :=
          (Ioc_union_Ioc_eq_Ioc hk_lt.le (by linarith)).symm
        have himg1 : ((↑) : ℝ → AddCircle (2 * π)) '' Ioc c (((k : ℝ) + 1) * (2 * π)) =
            ((↑) : ℝ → AddCircle (2 * π)) '' Ioc c₀ (2 * π) := by
          rw [hshift_img k]; congr 1; ext y; simp only [mem_image, mem_Ioc]
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact ⟨by dsimp only [c₀]; linarith, by linarith⟩
          · rintro ⟨hy1, hy2⟩
            exact ⟨y + (k : ℝ) * (2 * π),
              ⟨by dsimp only [c₀] at hy1; linarith, by linarith⟩, by ring⟩
        have himg2 : ((↑) : ℝ → AddCircle (2 * π)) '' Ioc (((k : ℝ) + 1) * (2 * π)) x =
            ((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 x₀ := by
          rw [hshift_img (k + 1)]; congr 1; ext y; simp only [mem_image, mem_Ioc, Int.cast_add,
            Int.cast_one]
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by dsimp only [x₀]; linarith⟩
          · rintro ⟨hy1, hy2⟩
            exact ⟨y + ((k : ℝ) + 1) * (2 * π),
              ⟨by linarith, by dsimp only [x₀] at hy2; linarith⟩, by ring⟩
        have hcoe_inj : ∀ a b : ℝ, 0 < a → a ≤ 2 * π → 0 < b → b ≤ 2 * π →
            ((a : ℝ) : AddCircle (2 * π)) = (b : AddCircle (2 * π)) → a = b := by
          intro a b ha0 ha2 hb0 hb2 hab
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
            ⟨ha0, by linarith⟩ ⟨hb0, by linarith⟩).mp hab
        have hunion_circle : (((↑) : ℝ → AddCircle (2 * π)) '' Ioc c₀ (2 * π)) ∪
            (((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 x₀) =
            (((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 (2 * π)) \
            (((↑) : ℝ → AddCircle (2 * π)) '' Ioc x₀ c₀) := by
          ext θ; simp only [mem_union, mem_image, mem_Ioc, Set.mem_sdiff]
          constructor
          · rintro (⟨y, ⟨hy1, hy2⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
            · refine ⟨⟨y, ⟨hc₀_mem.1.trans_lt hy1, hy2⟩, rfl⟩, ?_⟩
              rintro ⟨w, ⟨hw1, hw2⟩, hwy⟩
              have := hcoe_inj w y (hx₀_mem.1.trans_lt hw1) (hw2.trans hc₀_mem.2.le)
                (hc₀_mem.1.trans_lt hy1) hy2 hwy
              linarith
            · refine ⟨⟨y, ⟨hy1, hy2.trans (hx₀_lt_c₀.le.trans hc₀_mem.2.le)⟩, rfl⟩, ?_⟩
              rintro ⟨w, ⟨hw1, hw2⟩, hwy⟩
              have := hcoe_inj w y (hx₀_mem.1.trans_lt hw1) (hw2.trans hc₀_mem.2.le)
                hy1 (hy2.trans (hx₀_lt_c₀.le.trans hc₀_mem.2.le)) hwy
              linarith
          · rintro ⟨⟨y, ⟨hy0, hy2pi⟩, rfl⟩, hnot⟩
            rcases le_or_gt y x₀ with hy_le | hy_gt
            · exact Or.inr ⟨y, ⟨hy0, hy_le⟩, rfl⟩
            · rcases le_or_gt y c₀ with hy_le_c | hy_gt_c
              · exact absurd ⟨y, ⟨hy_gt, hy_le_c⟩, rfl⟩ hnot
              · exact Or.inl ⟨y, ⟨hy_gt_c, hy2pi⟩, rfl⟩
        have hfull : ν (((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 (2 * π)) = 1 := by
          have heq_univ : (((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 (2 * π)) = univ := by
            ext θ; simp only [mem_image, mem_Ioc, mem_univ, iff_true]
            refine ⟨(AddCircle.equivIoc (2 * π) 0 θ : ℝ), ?_, AddCircle.coe_equivIoc⟩
            simpa [zero_add] using (AddCircle.equivIoc (2 * π) 0 θ).2
          rw [heq_univ, measure_univ]
        have hmeas_xc : MeasurableSet (((↑) : ℝ → AddCircle (2 * π)) '' Ioc x₀ c₀) := by
          have heq_pre : (((↑) : ℝ → AddCircle (2 * π)) '' Ioc x₀ c₀) =
              (AddCircle.equivIco (2 * π) 0) ⁻¹' (Subtype.val ⁻¹' Ioc x₀ c₀) := by
            ext θ; simp only [mem_image, mem_preimage, mem_Ioc]
            constructor
            · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
              have hy_ico : y ∈ Ico (0 : ℝ) (0 + 2 * π) := by
                rw [zero_add]; exact ⟨hx₀_mem.1.trans hy1.le, hy2.trans_lt hc₀_mem.2⟩
              rw [AddCircle.equivIco_coe_eq hy_ico]; exact ⟨hy1, hy2⟩
            · intro hθ; refine ⟨(AddCircle.equivIco (2 * π) 0 θ : ℝ), hθ, AddCircle.coe_equivIco⟩
          rw [heq_pre]
          exact (AddCircle.measurableEquivIco (2 * π) 0).measurable
            (measurable_subtype_coe measurableSet_Ioc)
        have hsub_xc : (((↑) : ℝ → AddCircle (2 * π)) '' Ioc x₀ c₀) ⊆
            (((↑) : ℝ → AddCircle (2 * π)) '' Ioc 0 (2 * π)) := by
          rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨y, ⟨hx₀_mem.1.trans_lt hy1, hy2.trans hc₀_mem.2.le⟩, rfl⟩
        rw [hsplit, image_union, himg1, himg2, hunion_circle,
          measure_sdiff hsub_xc hmeas_xc.nullMeasurableSet (measure_ne_top _ _), hfull,
          hnu_ioc_eq x₀ c₀ hx₀_mem hc₀_mem hx₀_lt_c₀.le]
        have hc_eq : c = c₀ + (k : ℝ) * (2 * π) := by dsimp only [c₀]; ring
        have hx_eq : x = x₀ + ((k + 1 : ℤ) : ℝ) * (2 * π) := by
          dsimp only [x₀]; push_cast; ring
        rw [hc_eq, hx_eq, periodicCdf_add_int_mul_two_pi, periodicCdf_add_int_mul_two_pi]
        push_cast
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
          (sub_nonneg.mpr (monotone_periodicCdf ν hx₀_lt_c₀.le))]
        congr 1; ring
    rw [cdf_eq_real, Measure.real_def, hmeas_iic,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hioc_val,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_periodicCdf ν hcx))]
    dsimp only [α, Measure.real]; ring
  intro u hu
  have hiff : ∀ x : ℝ, ν'.quantile u ≤ x ↔ shiftedPeriodicQuantile ν α u ≤ x := by
    intro x
    rw [Measure.quantile_le_iff ν' hu.1 hu.2, shiftedPeriodicQuantile_eq, periodicQuantile_le_iff,
      ← le_sub_iff_add_le]
    rcases lt_or_ge x c with hxc | hcx
    · have hsub_iio : Iio c ⊆ (Icc c (c + 2 * π))ᶜ :=
        fun y hy hy_mem ↦ not_lt.mpr hy_mem.1 hy
      have hcdf0 : cdf ν' x = 0 :=
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero ν'
          (measure_mono_null hsub_iio hnull_compl) hxc
      have hpa_le : periodicCdf ν x - α ≤ 0 := by
        have hjump : ν'.real {c} ≤ periodicCdf ν c - periodicCdf ν x := by
          rcases le_or_gt (c - 2 * π) x with hxc2 | hxc2
          · have hcdf_le1 : cdf ν' (x + 2 * π) ≤ 1 := cdf_le_one ν' _
            have hmid_z := hmid_formula (x + 2 * π) (by linarith) (by linarith)
            rw [periodicCdf_add_two_pi] at hmid_z
            dsimp only [α] at hmid_z; linarith
          · have h1 : 1 ≤ periodicCdf ν c - periodicCdf ν x := by
              have hmono := monotone_periodicCdf ν hxc2.le
              rw [periodicCdf_sub_two_pi] at hmono; linarith
            have hle1 : ν'.real {c} ≤ 1 := by
              have h := measure_mono (μ := ν') (subset_univ ({c} : Set ℝ))
              rw [measure_univ] at h
              exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one
            linarith
        dsimp only [α]; linarith
      rw [hcdf0]
      exact ⟨fun h ↦ absurd h (not_le.mpr hu.1), fun h ↦ absurd (h.trans hpa_le) (not_le.mpr hu.1)⟩
    · rcases lt_or_ge x (c + 2 * π) with hxc2 | hc2x
      · rw [hmid_formula x hcx hxc2]
      · have hcdf1 : cdf ν' x = 1 :=
          Measure.cdf_eq_one_of_ae_le ν'
            (by filter_upwards [hsupp] with y hy; exact hy.2.trans hc2x)
        have hpa_ge : 1 ≤ periodicCdf ν x - α := by
          have hmono := monotone_periodicCdf ν hc2x
          rw [periodicCdf_add_two_pi] at hmono
          have hnn : 0 ≤ ν'.real {c} := measureReal_nonneg
          dsimp only [α]; linarith
        rw [hcdf1]
        exact ⟨fun h ↦ h.trans hpa_ge, fun _ ↦ hu.2.le⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-! ### Rabin et al. (2011) `L^p` circular Wasserstein formula -/

/-- Finiteness of the `L^q` Wasserstein distance between probability measures on
`AddCircle (2 * π)` for `q ≠ 0`. -/
private theorem wassersteinEDist_addCircle_lt_top
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) :
    TauCeti.wassersteinEDist q μ ν < ⊤ := by
  refine lt_of_le_of_lt (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) q) ?_
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hq0 hq_top measurable_edist.aemeasurable]
  have hlint_le :
      (∫⁻ z, edist z.1 z.2 ^ q.toReal ∂μ.prod ν) ≤ ENNReal.ofReal Real.pi ^ q.toReal := by
    calc (∫⁻ z, edist z.1 z.2 ^ q.toReal ∂μ.prod ν)
        ≤ ∫⁻ _ : AddCircle (2 * π) × AddCircle (2 * π),
            ENNReal.ofReal Real.pi ^ q.toReal ∂μ.prod ν :=
          lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
            (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2))
            ENNReal.toReal_nonneg
      _ = ENNReal.ofReal Real.pi ^ q.toReal := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hlint_le (by positivity)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))

/-- Auxiliary optimal-shift theorem for `1 < p` producing an optimal shift in the compact
interval `[periodicCdf ν (-π) - 1, periodicCdf ν (3 * π)]`. -/
private theorem exists_optimal_shift_wassersteinEDist_addCircle_rpow_of_one_lt
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p) :
    ∃ α₀ ∈ Icc (periodicCdf ν (-π) - 1) (periodicCdf ν (3 * π)),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p =
        ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨γ, hγ, hγ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    hp_ne0 hp_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hγ_prob : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2 ^ p) γ μ ν := by
    have h := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist hp_ne0 hp_ne_top).mpr
      ⟨hγ, hγ_opt⟩
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hw_lt_top := wassersteinEDist_addCircle_lt_top μ ν hp_ne0 hp_ne_top
  have hfin_tc : TauCeti.transportCost
      (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2 ^ p) μ ν ≠ ∞ := by
    have htc := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp_ne0 hp_ne_top μ ν
    rw [ENNReal.toReal_ofReal hp0.le] at htc; rw [← htc]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le hw_lt_top.ne
  have hcont_cost : Continuous
      fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ dist z.1 z.2 ^ p :=
    (continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr hp0.le
  have hcost_eq : (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2 ^ p) =
      fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ p) := by
    funext z; rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
  rw [hcost_eq] at hopt hfin_tc
  have hcm : TauCeti.IsCyclicallyMonotone
      (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ dist z.1 z.2 ^ p) γ.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff
      (fun _ ↦ Real.rpow_nonneg dist_nonneg _)).mp
      (hopt.isCyclicallyMonotone_support (ENNReal.continuous_ofReal.comp hcont_cost) hfin_tc)
  set π' : Measure (ℝ × ℝ) := γ.map unfoldCirclePair
  set μ' : Measure ℝ := π'.fst
  set ν' : Measure ℝ := π'.snd
  have hπ' : TauCeti.IsCoupling π' μ' ν' := { fst_eq := rfl, snd_eq := rfl }
  have hμ'_eq : μ' = liftCircleMeasure μ := by
    have hcomp : ((Prod.fst ∘ unfoldCirclePair) :
        AddCircle (2 * π) × AddCircle (2 * π) → ℝ) =
        (fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) ∘ Prod.fst := by
      funext z; simp [unfoldCirclePair_def]
    change (γ.map unfoldCirclePair).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_unfoldCirclePair, hcomp,
      ← Measure.map_map measurable_equivIco_addCircle measurable_fst]
    change γ.fst.map _ = _
    rw [hγ.fst_eq, liftCircleMeasure_def]
  have hν'_proj : ν'.map ((↑) : ℝ → AddCircle (2 * π)) = ν := by
    have hcomp : (((↑) : ℝ → AddCircle (2 * π)) ∘ (Prod.snd ∘ unfoldCirclePair)) = Prod.snd := by
      funext z; exact (unfoldCirclePair_properties z).2.2.1
    change ((γ.map unfoldCirclePair).map Prod.snd).map ((↑) : ℝ → AddCircle (2 * π)) = ν
    rw [Measure.map_map measurable_snd measurable_unfoldCirclePair,
      Measure.map_map AddCircle.measurable_mk'
        (measurable_snd.comp measurable_unfoldCirclePair),
      hcomp]
    exact hγ.snd_eq
  have hsupp_ne : γ.support.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have h0 : γ univ = 0 := by simpa [hemp] using (Measure.measure_compl_support (μ := γ))
    simp at h0
  set Y₀ : Set ℝ := (Prod.snd ∘ unfoldCirclePair) '' γ.support
  have hY₀_ne : Y₀.Nonempty := hsupp_ne.image _
  have hY₀_bddBelow : BddBelow Y₀ :=
    ⟨-Real.pi, by rintro _ ⟨z, _, rfl⟩; exact (unfoldCirclePair_properties z).2.2.2.2.1⟩
  set c : ℝ := sInf Y₀
  have hc_mem : c ∈ Icc (-π) (3 * π) := by
    obtain ⟨z₀, hz₀⟩ := hsupp_ne
    refine ⟨le_csInf hY₀_ne ?_, (csInf_le hY₀_bddBelow ⟨z₀, hz₀, rfl⟩).trans
      (unfoldCirclePair_properties z₀).2.2.2.2.2⟩
    rintro _ ⟨z, _, rfl⟩; exact (unfoldCirclePair_properties z).2.2.2.2.1
  have hsupp_ν' : ∀ᵐ y ∂ν', y ∈ Icc c (c + 2 * π) := by
    have hsnd_meas : Measurable (Prod.snd ∘ unfoldCirclePair) :=
      measurable_snd.comp measurable_unfoldCirclePair
    have hIcc_meas : MeasurableSet {y : ℝ | y ∈ Icc c (c + 2 * π)} := measurableSet_Icc
    dsimp only [ν', Measure.snd, π']
    rw [Measure.map_map measurable_snd measurable_unfoldCirclePair,
      ae_map_iff hsnd_meas.aemeasurable hIcc_meas]
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := γ))] with z hz
    dsimp only [Function.comp_apply]
    refine ⟨csInf_le hY₀_bddBelow ⟨z, hz, rfl⟩, ?_⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf hY₀_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hspan := no_span_gt_two_pi_of_cyclicallyMonotone hp hcm hw hz
    change (unfoldCirclePair z).2 - 2 * π ≤ (unfoldCirclePair w).2
    linarith
  have hν'_prob : IsProbabilityMeasure ν' := hπ'.isProbabilityMeasure_right
  set α₀ : ℝ := periodicCdf ν c - ν'.real {c}
  have hα₀_mem : α₀ ∈ Icc (periodicCdf ν (-π) - 1) (periodicCdf ν (3 * π)) := by
    have h1 := monotone_periodicCdf ν hc_mem.1
    have h2 := monotone_periodicCdf ν hc_mem.2
    have hnn : 0 ≤ ν'.real {c} := measureReal_nonneg
    have hle1 : ν'.real {c} ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (μ := ν') (subset_univ ({c} : Set ℝ))).trans_eq measure_univ)
    dsimp only [α₀]; constructor <;> linarith
  refine ⟨α₀, hα₀_mem,
    le_antisymm (wassersteinEDist_addCircle_rpow_le_integral_quantile μ ν hp.le α₀) ?_⟩
  have hq_ae : (fun u ↦ ‖μ'.quantile u - ν'.quantile u‖ₑ ^ p) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u ↦ ENNReal.ofReal (|periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    dsimp only
    have hμ_u : μ'.quantile u = periodicQuantile μ u := by
      rw [hμ'_eq, periodicQuantile_eq_quantile_liftCircleMeasure μ hu.1 hu.2]
    have hν_u : ν'.quantile u = shiftedPeriodicQuantile ν α₀ u :=
      quantile_eq_shiftedPeriodicQuantile_of_ae_mem_Icc ν ν' hν'_proj c hsupp_ν' u hu
    rw [hμ_u, hν_u, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hlint_le : (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (|periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p)) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
    calc (∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p))
        = ∫⁻ u in Ioo (0 : ℝ) 1, ‖μ'.quantile u - ν'.quantile u‖ₑ ^ p :=
          lintegral_congr_ae hq_ae.symm
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂μ'.quantileCoupling ν' := by
          have hnorm := TauCeti.eLpNorm_edist_quantileCoupling (ENNReal.ofReal p) μ' ν'
          rw [TauCeti.eLpNorm_eq_lintegral_rpow hp_ne0 hp_ne_top measurable_edist.aemeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun t ↦ μ'.quantile t - ν'.quantile t)
              hp_ne0 hp_ne_top ((Measure.measurable_quantile μ').sub
                (Measure.measurable_quantile ν')).aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le] at hnorm
          have hrpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ p) hnorm
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
          exact hrpow.symm
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π' :=
          TauCeti.lintegral_edist_rpow_quantileCoupling_le hπ' hp.le
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂γ := by
          dsimp only [π']
          rw [lintegral_map (measurable_edist.pow_const p) measurable_unfoldCirclePair]
          exact lintegral_congr fun z ↦ by
            rw [edist_dist, edist_dist, Real.dist_eq, (unfoldCirclePair_properties z).2.2.2.1]
      _ = eLpNorm (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2)
            (ENNReal.ofReal p) γ ^ p := by
          rw [TauCeti.eLpNorm_eq_lintegral_rpow hp_ne0 hp_ne_top measurable_edist.aemeasurable,
            ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by rw [hγ_opt]
  have hint_bdd : IntegrableOn
      (fun u ↦ |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p) (Ioo (0 : ℝ) 1) := by
    simpa [shiftedPeriodicQuantile_eq] using
      integrableOn_abs_sub_periodicQuantile_shift_rpow μ ν hp0.le 0 α₀
  have hl_eq : (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (|periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p)) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1,
        |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p) := by
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal hint_bdd
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hl_eq] at hlint_le
  have hreal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le hw_lt_top.ne) hlint_le
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.toReal_rpow] at hreal
  exact hreal

/-- **Existence of an optimal quantile shift (`West_circle_arxiv_v2.tex`, line 150).**
For every `p ∈ [1, ∞)`, there exists a shift `α₀ ∈ ℝ` achieving
`(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p = ∫ u in (0 : ℝ)..1, ...`. -/
theorem exists_optimal_shift_wassersteinEDist_addCircle_rpow
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ α₀ : ℝ,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p =
        ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · let ps : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    have hps_gt1 : ∀ n : ℕ, 1 < ps n := fun n ↦ by
      dsimp only [ps]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    choose αs hαs_mem hαs using fun n : ℕ ↦
      exists_optimal_shift_wassersteinEDist_addCircle_rpow_of_one_lt μ ν (hps_gt1 n)
    obtain ⟨α₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hαs_mem
    have hps_lim : Tendsto (ps ∘ φ) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [ps, Function.comp_def] using
        (tendsto_const_nhds.add (h0.comp hφ_mono.tendsto_atTop))
    have hrhs_lim : Tendsto
        (fun n ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal (ps (φ n))) μ ν).toReal ^ ps (φ n))
        atTop
        (𝓝 (∫ u in (0 : ℝ)..1,
          |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ (1 : ℝ))) := by
      have h := tendsto_integral_rpow_periodicQuantile_sub μ ν hφ_lim hps_lim
        (fun n ↦ zero_le_one.trans (hps_gt1 (φ n)).le) zero_lt_one
      simp_rw [Function.comp_def, ← shiftedPeriodicQuantile_eq, ← hαs] at h
      exact h
    obtain ⟨γ₁, hγ₁, hγ₁_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      one_ne_zero ENNReal.one_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
    have hw1_lint : (∫⁻ z, edist z.1 z.2 ∂γ₁) = TauCeti.wassersteinEDist 1 μ ν := by
      have h := TauCeti.eLpNorm_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top
        measurable_edist.aemeasurable (μ := γ₁)
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at h
      exact h.symm.trans hγ₁_opt
    have hw1_lt_top := wassersteinEDist_addCircle_lt_top μ ν one_ne_zero ENNReal.one_ne_top
    have hub_le : ∀ n : ℕ,
        (TauCeti.wassersteinEDist (ENNReal.ofReal (ps (φ n))) μ ν).toReal ^ ps (φ n) ≤
        Real.pi ^ (ps (φ n) - 1) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      intro n
      set q := ps (φ n)
      have hq1 : 1 < q := hps_gt1 (φ n)
      have hq0 : 0 < q := zero_lt_one.trans hq1
      have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hlint : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν ^ q ≤
          (ENNReal.ofReal Real.pi) ^ (q - 1) * TauCeti.wassersteinEDist 1 μ ν := by
        calc TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν ^ q
            ≤ eLpNorm (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2)
                (ENNReal.ofReal q) γ₁ ^ q :=
              ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_le hγ₁ (ENNReal.ofReal q)) hq0.le
          _ = ∫⁻ z, edist z.1 z.2 ^ q ∂γ₁ := by
              rw [TauCeti.eLpNorm_eq_lintegral_rpow hq_ne0 ENNReal.ofReal_ne_top
                  measurable_edist.aemeasurable,
                ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          _ ≤ ∫⁻ z, (ENNReal.ofReal Real.pi) ^ (q - 1) * edist z.1 z.2 ∂γ₁ := by
              refine lintegral_mono fun z ↦ ?_
              have hq_split : q = (q - 1) + 1 := by ring
              conv_lhs => rw [hq_split, ENNReal.rpow_add_of_nonneg (q - 1) 1
                (sub_nonneg.mpr hq1.le) zero_le_one, ENNReal.rpow_one]
              refine mul_le_mul_of_nonneg_right
                (ENNReal.rpow_le_rpow ?_ (sub_nonneg.mpr hq1.le)) zero_le
              rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2)
          _ = (ENNReal.ofReal Real.pi) ^ (q - 1) * TauCeti.wassersteinEDist 1 μ ν := by
              rw [lintegral_const_mul _ measurable_edist, hw1_lint]
      have htop : (ENNReal.ofReal Real.pi) ^ (q - 1) * TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq1.le)
          ENNReal.ofReal_ne_top) hw1_lt_top.ne
      have hreal := ENNReal.toReal_mono htop hlint
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
      exact hreal
    have hub_lim : Tendsto
        (fun n ↦ Real.pi ^ (ps (φ n) - 1) * (TauCeti.wassersteinEDist 1 μ ν).toReal)
        atTop (𝓝 ((TauCeti.wassersteinEDist 1 μ ν).toReal ^ (1 : ℝ))) := by
      have h1 : Tendsto (fun n ↦ ps (φ n) - 1) atTop (𝓝 0) := by
        simpa using hps_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have h2 : Tendsto (fun n ↦ Real.pi ^ (ps (φ n) - 1)) atTop (𝓝 (Real.pi ^ (0 : ℝ))) :=
        tendsto_const_nhds.rpow h1 (Or.inl Real.pi_ne_zero)
      simpa using h2.mul tendsto_const_nhds
    have hge1 : ∫ u in (0 : ℝ)..1,
        |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ (1 : ℝ) ≤
        (TauCeti.wassersteinEDist 1 μ ν).toReal ^ (1 : ℝ) :=
      le_of_tendsto_of_tendsto hrhs_lim hub_lim (Filter.Eventually.of_forall hub_le)
    refine ⟨α₀, le_antisymm (wassersteinEDist_addCircle_rpow_le_integral_quantile μ ν le_rfl α₀) ?_⟩
    rw [ENNReal.ofReal_one]; exact hge1
  · obtain ⟨α₀, _, hα₀⟩ := exists_optimal_shift_wassersteinEDist_addCircle_rpow_of_one_lt μ ν hp1
    exact ⟨α₀, hα₀⟩

/-- **Rabin et al. (2011) `L^p` circular Wasserstein formula (`West_circle_arxiv_v2.tex`,
lines 149–152).** For every `p ∈ [1, ∞)` and probability measures `μ, ν` on `AddCircle (2 * π)`,
the `p`-th power of the circular `L^p` Wasserstein distance equals the infimum over shifts
`α ∈ ℝ` of `∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p`. -/
theorem wassersteinEDist_addCircle_rpow_eq_iInf_quantile
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p =
      ⨅ α : ℝ, ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p := by
  have hbdd : BddBelow (Set.range fun α : ℝ ↦
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) :=
    ⟨(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p, by
      rintro _ ⟨α, rfl⟩; exact wassersteinEDist_addCircle_rpow_le_integral_quantile μ ν hp α⟩
  obtain ⟨α₀, hα₀⟩ := exists_optimal_shift_wassersteinEDist_addCircle_rpow μ ν hp
  exact le_antisymm (le_ciInf (wassersteinEDist_addCircle_rpow_le_integral_quantile μ ν hp))
    ((ciInf_le hbdd α₀).trans_eq hα₀.symm)

/-- **Existence of an optimal quantile shift (`West_circle_arxiv_v2.tex`, line 150, `1/p`-power
form).** For every `p ∈ [1, ∞)`, there exists `α₀ : ℝ` achieving
`W_p(μ, ν) = (∫ u in (0 : ℝ)..1, |periodicQuantile μ u -
  shiftedPeriodicQuantile ν α₀ u| ^ p) ^ (1 / p)`. -/
theorem exists_optimal_shift_wassersteinEDist_addCircle
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ α₀ : ℝ,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal =
        (∫ u in (0 : ℝ)..1,
          |periodicQuantile μ u - shiftedPeriodicQuantile ν α₀ u| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨α₀, hα₀⟩ := exists_optimal_shift_wassersteinEDist_addCircle_rpow μ ν hp
  refine ⟨α₀, ?_⟩
  rw [← hα₀, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Rabin et al. (2011) `L^p` circular Wasserstein formula (`West_circle_arxiv_v2.tex`,
line 150, `1/p`-power form).** For every `p ∈ [1, ∞)` and probability measures `μ, ν` on
`AddCircle (2 * π)`,
`W_p(μ, ν) = (⨅ α : ℝ, ∫ u in (0 : ℝ)..1, |periodicQuantile μ u -
  shiftedPeriodicQuantile ν α u| ^ p) ^ (1 / p)`. -/
theorem wassersteinEDist_addCircle_eq_iInf_quantile_rpow
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal =
      (⨅ α : ℝ,
        ∫ u in (0 : ℝ)..1, |periodicQuantile μ u -
          shiftedPeriodicQuantile ν α u| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← wassersteinEDist_addCircle_rpow_eq_iInf_quantile μ ν hp,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end Papers.arxiv_2510_18367
