module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11595.ForwardCylinders

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Forward Gauss Map: Bounded Distortion, Exactness, and Ergodicity (`arXiv:2512.11595`)

Formalizes the exactness and ergodicity parts of Proposition 2.1(1) of Niels Langeveld and David
Ralston, *On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`),
proved under standard Lean axioms via bounded distortion on forward cylinders and compact
approximation.

## Main declarations

* `genGaussMeasure_real_forwardCylinder_inter_preimage`, `genGaussMeasure_real_forwardCylinder`,
  `genGaussMeasure_real_forwardCylinder_bounds`, `bounded_distortion_forwardCylinder`:
  Change-of-variables cylinder formula and bounded distortion
  `μ_x(C_u ∩ T_x⁻ⁿ E) ≥ c μ_x(C_u) μ_x(E)` for `x ≥ 1`.
* `genGaussMeasure_eq_zero_or_one_of_ae_tail`: Mod-0 tail triviality for `x ≥ 1`.
* `isExactEndomorphism_forwardGaussMap`, `ergodic_forwardGaussMap`: Exactness and ergodicity
  of `(forwardGaussMap x, GenContFract.genGaussMeasure x)` for `x ≥ 1` (Proposition 2.1(1)).
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Bounded distortion, exactness, and ergodicity for `x ≥ 1` -/

theorem genGaussMeasure_real_forwardCylinder_inter_preimage {x : ℝ} (hx : 0 < x) (n : ℕ)
    (u : Fin n → ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    (GenContFract.genGaussMeasure x).real
        (forwardCylinder x n u ∩ (forwardGaussMap x)^[n] ⁻¹' E) =
      ∫ y in Ioo 0 1 ∩ E,
        (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
  set S := forwardCylinder x n u ∩ (forwardGaussMap x)^[n] ⁻¹' E
  set T := forwardBranchIter x n u '' (Ioo 0 1 ∩ E)
  have hS_meas : MeasurableSet S :=
    (measurableSet_forwardCylinder x n u).inter ((measurable_forwardGaussMap x).iterate n hE)
  have hS_sub_Icc : S ⊆ Icc 0 1 :=
    inter_subset_left.trans ((forwardCylinder_subset_Ioc x n u).trans Ioc_subset_Icc_self)
  have hT_sub_S : T ⊆ S := by
    rintro _ ⟨y, ⟨hyI, hyE⟩, rfl⟩
    refine ⟨image_forwardBranchIter_Ioo_subset_forwardCylinder hx n u ⟨y, hyI, rfl⟩, ?_⟩
    rw [mem_preimage, iterate_forwardGaussMap_forwardBranchIter_self hx n u hyI]
    exact hyE
  have hS_sub_T : S ⊆ {forwardBranchIter x n u 0, forwardBranchIter x n u 1} ∪ T := by
    intro t ⟨htC, htE⟩
    by_cases htIoo : t ∈ forwardBranchIter x n u '' Ioo 0 1
    · right
      obtain ⟨y, hyI, rfl⟩ := htIoo
      refine ⟨y, ⟨hyI, ?_⟩, rfl⟩
      rwa [mem_preimage, iterate_forwardGaussMap_forwardBranchIter_self hx n u hyI] at htE
    · left
      exact forwardCylinder_sdiff_image_Ioo_subset hx n u ⟨htC, htIoo⟩
  have hvol_pair : volume ({forwardBranchIter x n u 0, forwardBranchIter x n u 1} : Set ℝ) = 0 :=
    measure_mono_null (subset_refl _)
      (measure_union_null Real.volume_singleton Real.volume_singleton)
  have hlint_eq : GenContFract.genGaussMeasure x S =
      ∫⁻ y in Ioo 0 1 ∩ E,
        ENNReal.ofReal ((x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y)) := by
    rw [GenContFract.genGaussMeasure_def, withDensity_apply _ hS_meas,
      Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS_sub_Icc]
    have hT_eq : (∫⁻ t in S, ENNReal.ofReal (GenContFract.genGaussDensity x t)) =
        ∫⁻ t in T, ENNReal.ofReal (GenContFract.genGaussDensity x t) := by
      refine le_antisymm ?_ (lintegral_mono_set hT_sub_S)
      calc
        ∫⁻ t in S, ENNReal.ofReal (GenContFract.genGaussDensity x t)
          ≤ ∫⁻ t in {forwardBranchIter x n u 0, forwardBranchIter x n u 1} ∪ T,
              ENNReal.ofReal (GenContFract.genGaussDensity x t) := lintegral_mono_set hS_sub_T
        _ ≤ (∫⁻ t in {forwardBranchIter x n u 0, forwardBranchIter x n u 1},
              ENNReal.ofReal (GenContFract.genGaussDensity x t)) +
            (∫⁻ t in T, ENNReal.ofReal (GenContFract.genGaussDensity x t)) :=
          lintegral_union_le _ _ _
        _ = ∫⁻ t in T, ENNReal.ofReal (GenContFract.genGaussDensity x t) := by
          rw [setLIntegral_measure_zero _ _ hvol_pair, zero_add]
    rw [hT_eq]
    have hs_meas : MeasurableSet (Ioo (0 : ℝ) 1 ∩ E) := measurableSet_Ioo.inter hE
    have hIoo_Ici : Ioo (0 : ℝ) 1 ⊆ Ici 0 := Ioo_subset_Icc_self.trans Icc_subset_Ici_self
    have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1 ∩ E,
        HasDerivWithinAt (forwardBranchIter x n u)
          ((-x) ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2)
          (Ioo 0 1 ∩ E) y :=
      fun y hy ↦ (hasDerivWithinAt_forwardBranchIter hx n u hy.1.1.le).mono
        (inter_subset_left.trans hIoo_Ici)
    have hinj : InjOn (forwardBranchIter x n u) (Ioo 0 1 ∩ E) :=
      (injOn_forwardBranchIter_Ici hx n u).mono (inter_subset_left.trans hIoo_Ici)
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hs_meas hderiv hinj]
    refine setLIntegral_congr_fun hs_meas fun y hy ↦ ?_
    have hq := forwardConvQ_pos hx n u
    have hqp := forwardConvQPrev_nonneg hx n u
    have hy0 : 0 ≤ y := hy.1.1.le
    have hden_pos : 0 < (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by positivity
    have habs : |(-x) ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2| =
        x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_of_pos hx, abs_of_pos hden_pos]
    have hψ_nn : 0 ≤ forwardBranchIter x n u y :=
      (forwardBranchIter_mem_unit_Ioo hx n u hy.1).1.le
    have hd_nn : 0 ≤ GenContFract.genGaussDensity x (forwardBranchIter x n u y) :=
      GenContFract.genGaussDensity_nonneg hx hψ_nn
    rw [habs, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hx.le n) hden_pos.le)]
  have hf_meas : Measurable fun y : ℝ ↦
      (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
    have h1 : Measurable fun y : ℝ ↦
        x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 :=
      measurable_const.div
        (((measurable_const.add (measurable_id.mul measurable_const))).pow_const 2)
    have hψ : Measurable (forwardBranchIter x n u) := measurable_forwardBranchIter x n u
    exact h1.mul ((GenContFract.measurable_genGaussDensity x).comp hψ)
  have hf_nn : ∀ y ∈ Ioo (0 : ℝ) 1 ∩ E,
      0 ≤ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x n u y) := fun y hy ↦ by
    have hq := forwardConvQ_pos hx n u
    have hqp := forwardConvQPrev_nonneg hx n u
    have hy0 : 0 ≤ y := hy.1.1.le
    have hψ_nn : 0 ≤ forwardBranchIter x n u y :=
      (forwardBranchIter_mem_unit_Ioo hx n u hy.1).1.le
    exact mul_nonneg (div_nonneg (pow_nonneg hx.le n) (by positivity))
      (GenContFract.genGaussDensity_nonneg hx hψ_nn)
  have hint : IntegrableOn
      (fun y : ℝ ↦ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x n u y)) (Ioo 0 1 ∩ E) volume := by
    refine IntegrableOn.mono_set ?_ inter_subset_left
    refine MeasureTheory.IntegrableOn.of_bound (by simp) hf_meas.aestronglyMeasurable
      ((x ^ n / (forwardConvQ x n u) ^ 2) * (GenContFract.genGaussNormConst x / x)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hq := forwardConvQ_pos hx n u
    have hqp := forwardConvQPrev_nonneg hx n u
    have hψ_nn : 0 ≤ forwardBranchIter x n u y :=
      (forwardBranchIter_mem_unit_Ioo hx n u hy).1.le
    have hnn : 0 ≤ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x n u y) :=
      mul_nonneg (div_nonneg (pow_nonneg hx.le n) (by positivity))
        (GenContFract.genGaussDensity_nonneg hx hψ_nn)
    rw [Real.norm_of_nonneg hnn]
    have hden_le : (forwardConvQ x n u) ^ 2 ≤
        (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by
      have hyqp : 0 ≤ y * forwardConvQPrev x n u := mul_nonneg hy.1.le hqp
      nlinarith
    have h1 : x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 ≤
        x ^ n / (forwardConvQ x n u) ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hx.le n) (sq_pos_of_pos hq) hden_le
    have h2 : GenContFract.genGaussDensity x (forwardBranchIter x n u y) ≤
        GenContFract.genGaussNormConst x / x := by
      rw [GenContFract.genGaussDensity_def]
      exact div_le_div_of_nonneg_left (GenContFract.genGaussNormConst_nonneg hx.le) hx
        (by linarith)
    exact mul_le_mul h1 h2 (GenContFract.genGaussDensity_nonneg hx hψ_nn)
      (div_nonneg (pow_nonneg hx.le n) (sq_nonneg _))
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem (measurableSet_Ioo.inter hE) hf_nn)
  rw [measureReal_def, hlint_eq, ← hofReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Ioo.inter hE) hf_nn)]

theorem genGaussMeasure_real_forwardCylinder {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) =
      ∫ y in Ioo 0 1,
        (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
  simpa using genGaussMeasure_real_forwardCylinder_inter_preimage hx n u MeasurableSet.univ

theorem genGaussMeasure_real_forwardCylinder_bounds {x : ℝ} (hx : 1 ≤ x) (n : ℕ)
    (u : Fin n → ℕ) :
    (GenContFract.genGaussNormConst x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2) ≤
        (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) ∧
      (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) ≤
        (GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2) := by
  have hx0 : 0 < x := by linarith
  rw [genGaussMeasure_real_forwardCylinder hx0 n u]
  have hq := forwardConvQ_pos hx0 n u
  have hqp := forwardConvQPrev_nonneg hx0 n u
  have hq_le := forwardConvQPrev_le_forwardConvQ hx n u
  have hvol : (volume.real (Ioo (0 : ℝ) 1)) = 1 := by simp [measureReal_def]
  have hint_const : ∀ c : ℝ, ∫ _ in Ioo (0 : ℝ) 1, c = c := fun c ↦ by
    simp [hvol]
  have hlow_mem : ∀ y ∈ Ioo (0 : ℝ) 1,
      (GenContFract.genGaussNormConst x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2) ≤
        (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y) := fun y hy ↦ by
    have hψ := forwardBranchIter_mem_unit_Ioo hx0 n u hy
    have h1 : (1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2) ≤
        x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by
      have hden : (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 ≤
          4 * (forwardConvQ x n u) ^ 2 := by
        have hsum : forwardConvQ x n u + y * forwardConvQPrev x n u ≤
            2 * forwardConvQ x n u := by nlinarith [hy.1, hy.2]
        nlinarith [show 0 ≤ forwardConvQ x n u + y * forwardConvQPrev x n u by nlinarith [hy.1]]
      have hsum_pos : 0 < forwardConvQ x n u + y * forwardConvQPrev x n u := by nlinarith [hy.1]
      have hpos : 0 < (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 :=
        sq_pos_of_pos hsum_pos
      rw [show (1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2) =
          x ^ n / (4 * (forwardConvQ x n u) ^ 2) by ring]
      exact div_le_div_of_nonneg_left (pow_nonneg hx0.le n) hpos hden
    have h2 : GenContFract.genGaussNormConst x / (x + 1) ≤
        GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
      rw [GenContFract.genGaussDensity_def]
      exact div_le_div_of_nonneg_left (GenContFract.genGaussNormConst_nonneg hx0.le)
        (by linarith [hψ.1]) (by linarith [hψ.2])
    have hprod := mul_le_mul h1 h2 (by positivity [GenContFract.genGaussNormConst_pos hx0])
      (by positivity)
    have heq : (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
        (x ^ n / (forwardConvQ x n u) ^ 2) =
        ((1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
          (GenContFract.genGaussNormConst x / (x + 1)) := by
      field_simp [(by linarith : x + 1 ≠ 0)]
    exact heq ▸ hprod
  have hup_mem : ∀ y ∈ Ioo (0 : ℝ) 1,
      (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y) ≤
        (GenContFract.genGaussNormConst x / x) *
          (x ^ n / (forwardConvQ x n u) ^ 2) := fun y hy ↦ by
    have hψ := forwardBranchIter_mem_unit_Ioo hx0 n u hy
    have h1 : x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 ≤
        x ^ n / (forwardConvQ x n u) ^ 2 := by
      have hyqp : 0 ≤ y * forwardConvQPrev x n u := mul_nonneg hy.1.le hqp
      have hden : (forwardConvQ x n u) ^ 2 ≤
          (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (pow_nonneg hx0.le n) (sq_pos_of_pos hq) hden
    have h2 : GenContFract.genGaussDensity x (forwardBranchIter x n u y) ≤
        GenContFract.genGaussNormConst x / x := by
      rw [GenContFract.genGaussDensity_def]
      exact div_le_div_of_nonneg_left (GenContFract.genGaussNormConst_nonneg hx0.le) hx0
        (by linarith [hψ.1])
    have hprod := mul_le_mul h1 h2 (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
      (by positivity)
    exact (mul_comm (GenContFract.genGaussNormConst x / x) _).symm ▸ hprod
  have hint_f : IntegrableOn
      (fun y : ℝ ↦ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x n u y)) (Ioo 0 1) volume := by
    refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_
      ((GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2)) ?_
    · refine AEMeasurable.aestronglyMeasurable ?_
      have h1 : Measurable fun y : ℝ ↦
          x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 :=
        measurable_const.div
          (((measurable_const.add (measurable_id.mul measurable_const))).pow_const 2)
      have hψ := measurable_forwardBranchIter x n u
      exact (h1.mul ((GenContFract.measurable_genGaussDensity x).comp hψ)).aemeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hψ := forwardBranchIter_mem_unit_Ioo hx0 n u hy
      have hnn : 0 ≤ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y) :=
        mul_nonneg (div_nonneg (pow_nonneg hx0.le n) (by nlinarith [hy.1]))
          (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
      rw [Real.norm_of_nonneg hnn]
      exact hup_mem y hy
  have hint_c : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) (Ioo 0 1) volume := fun c ↦
    integrableOn_const (by simp)
  refine ⟨?_, ?_⟩
  · calc
      (GenContFract.genGaussNormConst x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2)
        = ∫ _ in Ioo (0 : ℝ) 1,
            (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
              (x ^ n / (forwardConvQ x n u) ^ 2) := (hint_const _).symm
      _ ≤ ∫ y in Ioo (0 : ℝ) 1,
            (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
              GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
          refine setIntegral_mono_on (hint_c _) hint_f measurableSet_Ioo hlow_mem
  · calc
      ∫ y in Ioo (0 : ℝ) 1,
            (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
              GenContFract.genGaussDensity x (forwardBranchIter x n u y)
        ≤ ∫ _ in Ioo (0 : ℝ) 1,
            (GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2) := by
          refine setIntegral_mono_on hint_f (hint_c _) measurableSet_Ioo hup_mem
      _ = (GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2) :=
          hint_const _

/-- Bounded distortion on cylinders (`x ≥ 1`): there is `c > 0` such that for every `n`,
`u : Fin n → ℕ`, and measurable `E`,
`μ_x(C_u ∩ (T_x^[n])⁻¹' E) ≥ c · μ_x(C_u) · μ_x(E)`. -/
theorem bounded_distortion_forwardCylinder {x : ℝ} (hx : 1 ≤ x) :
    ∃ c > 0, ∀ (n : ℕ) (u : Fin n → ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
      c * (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) *
          (GenContFract.genGaussMeasure x).real E ≤
        (GenContFract.genGaussMeasure x).real
          (forwardCylinder x n u ∩ (forwardGaussMap x)^[n] ⁻¹' E) := by
  have hx0 : 0 < x := by linarith
  have hc_const_pos : 0 < GenContFract.genGaussNormConst x :=
    GenContFract.genGaussNormConst_pos hx0
  refine ⟨x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x), by positivity,
    fun n u E hE ↦ ?_⟩
  rw [genGaussMeasure_real_forwardCylinder_inter_preimage hx0 n u hE]
  have hq := forwardConvQ_pos hx0 n u
  have hqp := forwardConvQPrev_nonneg hx0 n u
  have hq_le := forwardConvQPrev_le_forwardConvQ hx n u
  have hE_eq : (GenContFract.genGaussMeasure x).real E =
      ∫ y in Ioo (0 : ℝ) 1 ∩ E, GenContFract.genGaussDensity x y := by
    rw [GenContFract.genGaussMeasure_real_apply hx0 hE]
    refine setIntegral_congr_set ?_
    have hdiff : (E ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1 ∩ E : Set ℝ) := by
      have hnull : (({0, 1} : Set ℝ) : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact measure_union_null Real.volume_singleton Real.volume_singleton
      filter_upwards [hnull] with y hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      simp only [mem_inter_iff, mem_Icc, mem_Ioo]
      exact ⟨fun ⟨hE', h0, h1⟩ ↦
          ⟨⟨lt_of_le_of_ne h0 (Ne.symm hy.1), lt_of_le_of_ne h1 hy.2⟩, hE'⟩,
        fun ⟨⟨h0, h1⟩, hE'⟩ ↦ ⟨hE', h0.le, h1.le⟩⟩
    exact hdiff
  have hE_le : (GenContFract.genGaussMeasure x).real E ≤
      (GenContFract.genGaussNormConst x / x) * volume.real (Ioo (0 : ℝ) 1 ∩ E) := by
    rw [hE_eq]
    have hvol_le : volume (Ioo (0 : ℝ) 1 ∩ E) ≤ volume (Ioo (0 : ℝ) 1) :=
      measure_mono inter_subset_left
    have hfin : volume (Ioo (0 : ℝ) 1 ∩ E) < ⊤ := lt_of_le_of_lt hvol_le (by simp)
    have hint_c : IntegrableOn (fun _ : ℝ ↦ GenContFract.genGaussNormConst x / x)
        (Ioo 0 1 ∩ E) volume := integrableOn_const hfin.ne
    have hint_d : IntegrableOn (GenContFract.genGaussDensity x) (Ioo 0 1 ∩ E) volume :=
      (GenContFract.integrableOn_genGaussDensity_unit hx0).mono_set
        (inter_subset_left.trans Ioo_subset_Icc_self)
    calc
      ∫ y in Ioo (0 : ℝ) 1 ∩ E, GenContFract.genGaussDensity x y
        ≤ ∫ _ in Ioo (0 : ℝ) 1 ∩ E, GenContFract.genGaussNormConst x / x := by
          refine setIntegral_mono_on hint_d hint_c (measurableSet_Ioo.inter hE) fun y hy ↦ ?_
          rw [GenContFract.genGaussDensity_def]
          exact div_le_div_of_nonneg_left hc_const_pos.le hx0 (by linarith [hy.1.1])
      _ = (GenContFract.genGaussNormConst x / x) * volume.real (Ioo (0 : ℝ) 1 ∩ E) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hlow_int :
      (GenContFract.genGaussNormConst x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2) *
          volume.real (Ioo (0 : ℝ) 1 ∩ E) ≤
        ∫ y in Ioo 0 1 ∩ E,
          (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
            GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
    have hvol_le : volume (Ioo (0 : ℝ) 1 ∩ E) ≤ volume (Ioo (0 : ℝ) 1) :=
      measure_mono inter_subset_left
    have hfin : volume (Ioo (0 : ℝ) 1 ∩ E) < ⊤ := lt_of_le_of_lt hvol_le (by simp)
    have hint_c : IntegrableOn
        (fun _ : ℝ ↦ (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
          (x ^ n / (forwardConvQ x n u) ^ 2)) (Ioo 0 1 ∩ E) volume :=
      integrableOn_const hfin.ne
    have hint_f : IntegrableOn
        (fun y : ℝ ↦ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x n u y))
        (Ioo 0 1 ∩ E) volume := by
      refine MeasureTheory.IntegrableOn.of_bound hfin ?_
        ((x ^ n / (forwardConvQ x n u) ^ 2) * (GenContFract.genGaussNormConst x / x)) ?_
      · have h1 : Measurable fun y : ℝ ↦
            x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 :=
          measurable_const.div
            (((measurable_const.add (measurable_id.mul measurable_const))).pow_const 2)
        have hψ := measurable_forwardBranchIter x n u
        exact (h1.mul ((GenContFract.measurable_genGaussDensity x).comp hψ)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter hE)] with y hy
        have hψ := forwardBranchIter_mem_unit_Ioo hx0 n u hy.1
        have hnn : 0 ≤ (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
            GenContFract.genGaussDensity x (forwardBranchIter x n u y) :=
          mul_nonneg (div_nonneg (pow_nonneg hx0.le n) (sq_nonneg _))
            (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
        rw [Real.norm_of_nonneg hnn]
        have hyqp : 0 ≤ y * forwardConvQPrev x n u := mul_nonneg hy.1.1.le hqp
        have h1 : x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 ≤
            x ^ n / (forwardConvQ x n u) ^ 2 :=
          div_le_div_of_nonneg_left (pow_nonneg hx0.le n) (sq_pos_of_pos hq) (by nlinarith)
        have h2 : GenContFract.genGaussDensity x (forwardBranchIter x n u y) ≤
            GenContFract.genGaussNormConst x / x := by
          rw [GenContFract.genGaussDensity_def]
          exact div_le_div_of_nonneg_left hc_const_pos.le hx0 (by linarith [hψ.1])
        have hprod := mul_le_mul h1 h2 (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
          (by positivity)
        exact (mul_comm (GenContFract.genGaussNormConst x / x) _).symm ▸ hprod
    calc
      (GenContFract.genGaussNormConst x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2) *
          volume.real (Ioo (0 : ℝ) 1 ∩ E)
        = ∫ _ in Ioo (0 : ℝ) 1 ∩ E,
            (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
              (x ^ n / (forwardConvQ x n u) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Ioo (0 : ℝ) 1 ∩ E,
            (x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) *
              GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
          refine setIntegral_mono_on hint_c hint_f (measurableSet_Ioo.inter hE) fun y hy ↦ ?_
          have hψ := forwardBranchIter_mem_unit_Ioo hx0 n u hy.1
          have h1 : (1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2) ≤
              x ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 := by
            have hden : (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 ≤
                4 * (forwardConvQ x n u) ^ 2 := by
              have hsum : forwardConvQ x n u + y * forwardConvQPrev x n u ≤
                  2 * forwardConvQ x n u := by nlinarith [hy.1.1, hy.1.2]
              nlinarith [show 0 ≤ forwardConvQ x n u + y * forwardConvQPrev x n u by
                nlinarith [hy.1.1]]
            have hsum_pos : 0 < forwardConvQ x n u + y * forwardConvQPrev x n u := by
              nlinarith [hy.1.1]
            have hpos : 0 < (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 :=
              sq_pos_of_pos hsum_pos
            rw [show (1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2) =
                x ^ n / (4 * (forwardConvQ x n u) ^ 2) by ring]
            exact div_le_div_of_nonneg_left (pow_nonneg hx0.le n) hpos hden
          have h2 : GenContFract.genGaussNormConst x / (x + 1) ≤
              GenContFract.genGaussDensity x (forwardBranchIter x n u y) := by
            rw [GenContFract.genGaussDensity_def]
            exact div_le_div_of_nonneg_left hc_const_pos.le (by linarith [hψ.1])
              (by linarith [hψ.2])
          have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
          have heq : (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
              (x ^ n / (forwardConvQ x n u) ^ 2) =
              ((1 / 4 : ℝ) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
                (GenContFract.genGaussNormConst x / (x + 1)) := by
            field_simp [(by linarith : x + 1 ≠ 0)]
          exact heq ▸ hprod
  have hcyl_ub := (genGaussMeasure_real_forwardCylinder_bounds hx n u).2
  have hcombine :
      (x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x)) *
          (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) *
          (GenContFract.genGaussMeasure x).real E ≤
        (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
          (x ^ n / (forwardConvQ x n u) ^ 2) * volume.real (Ioo (0 : ℝ) 1 ∩ E) := by
    have hmul1 :
        (x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x)) *
            (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) ≤
          (x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x)) *
            ((GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2)) := by
      gcongr
    have heq1 :
        (x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x)) *
            ((GenContFract.genGaussNormConst x / x) * (x ^ n / (forwardConvQ x n u) ^ 2)) =
          (x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2) := by
      field_simp [hx0.ne', hc_const_pos.ne']
    have hmul2 :
        ((x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
            (GenContFract.genGaussMeasure x).real E ≤
          ((x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
            ((GenContFract.genGaussNormConst x / x) * volume.real (Ioo (0 : ℝ) 1 ∩ E)) := by
      gcongr
    have heq2 :
        ((x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
            ((GenContFract.genGaussNormConst x / x) * volume.real (Ioo (0 : ℝ) 1 ∩ E)) =
          (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
            (x ^ n / (forwardConvQ x n u) ^ 2) * volume.real (Ioo (0 : ℝ) 1 ∩ E) := by
      field_simp [hx0.ne']
    calc
      (x ^ 2 / (4 * (x + 1) * GenContFract.genGaussNormConst x)) *
          (GenContFract.genGaussMeasure x).real (forwardCylinder x n u) *
          (GenContFract.genGaussMeasure x).real E
        ≤ ((x / (4 * (x + 1))) * (x ^ n / (forwardConvQ x n u) ^ 2)) *
            (GenContFract.genGaussMeasure x).real E :=
          mul_le_mul_of_nonneg_right (hmul1.trans_eq heq1) measureReal_nonneg
      _ ≤ (GenContFract.genGaussNormConst x / (4 * (x + 1))) *
            (x ^ n / (forwardConvQ x n u) ^ 2) * volume.real (Ioo (0 : ℝ) 1 ∩ E) :=
          hmul2.trans_eq heq2
  exact hcombine.trans hlow_int

/-- Mod-0 tail triviality for `forwardGaussMap x` (`x ≥ 1`): any measurable set `A` satisfying
`A =ᵐ[μ_x] (T_x^[n]) ⁻¹' B_n` for every `n` has measure `0` or `1`. -/
theorem genGaussMeasure_eq_zero_or_one_of_ae_tail {x : ℝ} (hx : 1 ≤ x) {A : Set ℝ}
    (hA : MeasurableSet A)
    (htail : ∀ n : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧
      A =ᵐ[GenContFract.genGaussMeasure x] (forwardGaussMap x)^[n] ⁻¹' B) :
    GenContFract.genGaussMeasure x A = 0 ∨ GenContFract.genGaussMeasure x A = 1 := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  have hprob : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  by_contra hneither
  push Not at hneither
  have hA_pos : 0 < μ.real A := by
    have h0 : μ A ≠ 0 := hneither.1
    have htop : μ A ≠ ⊤ := measure_ne_top μ A
    rw [measureReal_def]
    exact ENNReal.toReal_pos h0 htop
  have hAc_pos : 0 < μ.real Aᶜ := by
    have h1 : μ A ≠ 1 := hneither.2
    have h0 : μ Aᶜ ≠ 0 := by
      intro hc
      apply h1
      rwa [prob_compl_eq_zero_iff₀ hA.nullMeasurableSet] at hc
    rw [measureReal_def]
    exact ENNReal.toReal_pos h0 (measure_ne_top μ Aᶜ)
  obtain ⟨c, hc_pos, hbd⟩ := bounded_distortion_forwardCylinder hx
  set δ : ℝ := min (μ.real A / 2) (c * (μ.real A / 2) * μ.real Aᶜ)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hA_ne_top : μ A ≠ ⊤ := measure_ne_top μ A
  have hAc_ne_top : μ Aᶜ ≠ ⊤ := measure_ne_top μ Aᶜ
  have hrA : μ A - ENNReal.ofReal (δ / 2) < μ A :=
    ENNReal.sub_lt_self hA_ne_top (ENNReal.toReal_pos_iff.mp hA_pos |>.1).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨K, hKA, hK_comp, hK_lt⟩ :=
    MeasurableSet.exists_lt_isCompact_of_ne_top hA hA_ne_top hrA
  have hrAc : μ Aᶜ - ENNReal.ofReal (δ / 2) < μ Aᶜ :=
    ENNReal.sub_lt_self hAc_ne_top (ENNReal.toReal_pos_iff.mp hAc_pos |>.1).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨L, hLAc, hL_comp, hL_lt⟩ :=
    MeasurableSet.exists_lt_isCompact_of_ne_top hA.compl hAc_ne_top hrAc
  set U : Set ℝ := Lᶜ
  have hU_open : IsOpen U := hL_comp.isClosed.isOpen_compl
  have hAU : A ⊆ U := fun t htA htL ↦ hLAc htL htA
  have hKU : K ⊆ U := hKA.trans hAU
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_cthickening_subset_open hU_open hKU
  have hfib_ev : ∀ᶠ n in atTop, (1 : ℝ) / (Nat.fib (n + 1) : ℝ) ^ 2 < r :=
    tendsto_inv_fib_succ_sq (gt_mem_nhds hr_pos)
  obtain ⟨n, hn_diam⟩ := hfib_ev.exists
  obtain ⟨B, hB_meas, hA_ae⟩ := htail n
  let S : Set (Fin n → ℕ) := {u | (forwardCylinder x n u ∩ K).Nonempty}
  let V : Set ℝ := ⋃ u ∈ S, forwardCylinder x n u
  have hV_sub_U : V ⊆ U := by
    intro s hsV
    simp only [V, mem_iUnion] at hsV
    rcases hsV with ⟨u, huS, hsu⟩
    rcases huS with ⟨t, htC, htK⟩
    have hdist : dist s t ≤ r := by
      rw [Real.dist_eq]
      exact (forwardCylinder_diam_le hx n u hsu htC).trans hn_diam.le
    exact hr_sub (Metric.mem_cthickening_of_dist_le s t r K htK hdist)
  have hKV_null : μ (K \ V) = 0 := by
    have hsub : K \ V ⊆ (⋃ u : Fin n → ℕ, forwardCylinder x n u)ᶜ := by
      intro t ⟨htK, htV⟩ hu
      rcases mem_iUnion.mp hu with ⟨u, htu⟩
      exact htV (mem_biUnion ⟨t, htu, htK⟩ htu)
    exact measure_mono_null hsub (iUnion_forwardCylinder_compl_measure_zero hx0 n)
  have hAK_lt : μ (A \ K) ≤ ENNReal.ofReal (δ / 2) := by
    rw [measure_sdiff hKA hK_comp.measurableSet.nullMeasurableSet
      (measure_ne_top μ K)]
    have h1 : μ A - ENNReal.ofReal (δ / 2) ≤ μ K := hK_lt.le
    exact tsub_le_iff_left.mpr (add_comm (μ K) _ ▸ tsub_le_iff_left.mp h1)
  have hUA_lt : μ (U \ A) ≤ ENNReal.ofReal (δ / 2) := by
    have hUA_eq : U \ A = Aᶜ \ L := by
      ext t
      simp only [U, Set.mem_sdiff, Set.mem_compl_iff]
      tauto
    rw [hUA_eq, measure_sdiff hLAc hL_comp.measurableSet.nullMeasurableSet
      (measure_ne_top μ L)]
    have h1 : μ Aᶜ - ENNReal.ofReal (δ / 2) ≤ μ L := hL_lt.le
    exact tsub_le_iff_left.mpr (add_comm (μ L) _ ▸ tsub_le_iff_left.mp h1)
  have hAV_le : μ (A \ V) ≤ ENNReal.ofReal (δ / 2) := by
    have hsub : A \ V ⊆ (A \ K) ∪ (K \ V) := fun t ⟨htA, htV⟩ ↦ by
      by_cases htK : t ∈ K
      · exact Or.inr ⟨htK, htV⟩
      · exact Or.inl ⟨htA, htK⟩
    calc
      μ (A \ V) ≤ μ ((A \ K) ∪ (K \ V)) := measure_mono hsub
      _ ≤ μ (A \ K) + μ (K \ V) := measure_union_le _ _
      _ = μ (A \ K) := by rw [hKV_null, add_zero]
      _ ≤ ENNReal.ofReal (δ / 2) := hAK_lt
  have hVA_le : μ (V \ A) ≤ ENNReal.ofReal (δ / 2) :=
    (measure_mono (sdiff_subset_sdiff_left hV_sub_U)).trans hUA_lt
  have hV_lower : μ.real A - δ / 2 ≤ μ.real V := by
    have hAV_real : μ.real (A \ V) ≤ δ / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAV_le
      rwa [ENNReal.toReal_ofReal (by linarith), ← measureReal_def] at h
    have hsub : μ.real A ≤ μ.real V + μ.real (A \ V) := by
      have h1 : A ⊆ V ∪ (A \ V) := fun t ht ↦ by
        by_cases htv : t ∈ V <;> [exact Or.inl htv; exact Or.inr ⟨ht, htv⟩]
      exact (measureReal_mono h1).trans (measureReal_union_le _ _)
    linarith
  have hV_half : μ.real A / 2 ≤ μ.real V := by
    have hδ_le : δ ≤ μ.real A / 2 := min_le_left _ _
    linarith
  have hVAc_lt : μ.real (V ∩ Aᶜ) ≤ δ / 2 := by
    have heq : V ∩ Aᶜ = V \ A := rfl
    rw [heq]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVA_le
    rwa [ENNReal.toReal_ofReal (by linarith), ← measureReal_def] at h
  have hB_eq : μ.real Bᶜ = μ.real Aᶜ := by
    have h1 : μ.real Bᶜ = μ.real ((forwardGaussMap x)^[n] ⁻¹' Bᶜ) :=
      ((measurePreserving_iterate_forwardGaussMap hx0 n).measureReal_preimage
        hB_meas.compl.nullMeasurableSet).symm
    have h2 : (Aᶜ : Set ℝ) =ᵐ[μ] ((forwardGaussMap x)^[n] ⁻¹' Bᶜ) := by
      filter_upwards [hA_ae] with t ht
      simp only [mem_compl_iff, mem_preimage] at ht ⊢
      exact ht.not
    rw [h1, measureReal_congr h2.symm]
  have hV_sum : μ V = ∑' u : S, μ (forwardCylinder x n u.1) := by
    rw [show V = ⋃ u : S, forwardCylinder x n u.1 by ext t; simp [V]]
    exact measure_iUnion
      (fun u v huv ↦ pairwiseDisjoint_forwardCylinder x n (Subtype.coe_ne_coe.mpr huv))
      (fun u ↦ measurableSet_forwardCylinder x n u.1)
  have hVAc_eq : μ (V ∩ Aᶜ) = ∑' u : S, μ (forwardCylinder x n u.1 ∩ Aᶜ) := by
    rw [show V ∩ Aᶜ = ⋃ u : S, (forwardCylinder x n u.1 ∩ Aᶜ) by
      ext t
      simp only [V, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Subtype.exists]
      tauto]
    exact measure_iUnion (fun u v huv ↦
      (pairwiseDisjoint_forwardCylinder x n (Subtype.coe_ne_coe.mpr huv)).mono
        inter_subset_left inter_subset_left)
      (fun u ↦ (measurableSet_forwardCylinder x n u.1).inter hA.compl)
  have hbd_S : ∀ u : S, c * μ.real (forwardCylinder x n u.1) * μ.real Aᶜ ≤
      μ.real (forwardCylinder x n u.1 ∩ Aᶜ) := by
    intro u
    have hcongr : μ.real (forwardCylinder x n u.1 ∩ Aᶜ) =
        μ.real (forwardCylinder x n u.1 ∩ (forwardGaussMap x)^[n] ⁻¹' Bᶜ) := by
      refine measureReal_congr ?_
      filter_upwards [hA_ae] with t ht
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage] at ht ⊢
      exact and_congr_right fun _ ↦ ht.not
    rw [hcongr, ← hB_eq]
    exact hbd n u.1 hB_meas.compl
  have hsum_V : Summable (fun u : S ↦ μ.real (forwardCylinder x n u.1)) := by
    have h1 := ENNReal.summable_toReal (hV_sum ▸ measure_ne_top μ V)
    simpa [measureReal_def] using h1
  have hsum_VAc : Summable (fun u : S ↦ μ.real (forwardCylinder x n u.1 ∩ Aᶜ)) := by
    have h1 := ENNReal.summable_toReal (hVAc_eq ▸ measure_ne_top μ (V ∩ Aᶜ))
    simpa [measureReal_def] using h1
  have hV_real_sum : μ.real V = ∑' u : S, μ.real (forwardCylinder x n u.1) := by
    rw [measureReal_def, hV_sum, ENNReal.tsum_toReal_eq (fun u ↦ measure_ne_top μ _)]
    simp [measureReal_def]
  have hVAc_real_sum :
      μ.real (V ∩ Aᶜ) = ∑' u : S, μ.real (forwardCylinder x n u.1 ∩ Aᶜ) := by
    rw [measureReal_def, hVAc_eq, ENNReal.tsum_toReal_eq (fun u ↦ measure_ne_top μ _)]
    simp [measureReal_def]
  have hbd_sum : c * μ.real V * μ.real Aᶜ ≤ μ.real (V ∩ Aᶜ) := by
    rw [hV_real_sum, hVAc_real_sum]
    have hmul : c * (∑' u : S, μ.real (forwardCylinder x n u.1)) * μ.real Aᶜ =
        ∑' u : S, (c * μ.real (forwardCylinder x n u.1) * μ.real Aᶜ) := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    rw [hmul]
    exact (hsum_V.mul_left c |>.mul_right (μ.real Aᶜ)).tsum_le_tsum hbd_S hsum_VAc
  have hcontra1 : c * (μ.real A / 2) * μ.real Aᶜ ≤ δ / 2 := by
    calc
      c * (μ.real A / 2) * μ.real Aᶜ ≤ c * μ.real V * μ.real Aᶜ := by gcongr
      _ ≤ μ.real (V ∩ Aᶜ) := hbd_sum
      _ ≤ δ / 2 := hVAc_lt
  have hcontra2 : δ ≤ c * (μ.real A / 2) * μ.real Aᶜ := min_le_right _ _
  linarith

/-- **Proposition 2.1(1) (exactness for `x ≥ 1`).** `forwardGaussMap x` is an exact endomorphism
with respect to `GenContFract.genGaussMeasure x` for every `x ≥ 1`. -/
theorem isExactEndomorphism_forwardGaussMap {x : ℝ} (hx : 1 ≤ x) :
    IsExactEndomorphism (forwardGaussMap x) (GenContFract.genGaussMeasure x) := by
  have hx0 : 0 < x := by linarith
  rw [IsExactEndomorphism_iff]
  refine ⟨measurePreserving_forwardGaussMap hx0, fun A hA htail ↦ ?_⟩
  exact genGaussMeasure_eq_zero_or_one_of_ae_tail hx hA fun n ↦
    let ⟨B, hB, hEq⟩ := htail n
    ⟨B, hB, by filter_upwards with t; rw [hEq]⟩

/-- **Proposition 2.1(1) (ergodicity for `x ≥ 1`).** `forwardGaussMap x` is ergodic with respect
to `GenContFract.genGaussMeasure x` for every `x ≥ 1`. -/
theorem ergodic_forwardGaussMap {x : ℝ} (hx : 1 ≤ x) :
    Ergodic (forwardGaussMap x) (GenContFract.genGaussMeasure x) := by
  have hx0 : 0 < x := by linarith
  have : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  exact (isExactEndomorphism_forwardGaussMap hx).ergodic

end Papers.arxiv_2512_11595
