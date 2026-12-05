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

public import Papers.arxiv_2510_18367.CircleWassersteinQuantile

import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# `L^1` Circular Wasserstein CDF-Shift Formula

Formalization of the `L^1` circular Wasserstein vertical CDF-shift representation and optimal
vertical shift existence from Section 2.1 of Otani and Matsuda, *Wasserstein projection estimators
for circular distributions* (`arXiv:2510.18367v2`, lines 154–157).

All statements are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main statements

* `Papers.arxiv_2510_18367.integral_abs_periodicQuantile_sub_shifted_eq_integral_cdf`: layer-cake
  identity equating the `L^1(0, 1)` shifted quantile difference to the `L^1(0, 2π)` vertically
  shifted periodic CDF difference.
* `Papers.arxiv_2510_18367.exists_optimal_shift_wassersteinEDist_addCircle_one`: existence of an
  optimal vertical CDF shift `α₀ : ℝ` for `W_1(μ, ν)`.
* `Papers.arxiv_2510_18367.wassersteinEDist_addCircle_one_eq_iInf_cdf`: `W_1(μ, ν) = ⨅ α, ...`
  (`West_circle_arxiv_v2.tex`, line 156).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosFormulaL1 : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### `L^1` circular Wasserstein CDF-shift formula -/

/-- Finite-support bound on `ℤ` for the periodized hinge overlap
`max 0 (min 1 (a + k) - max 0 (y + k))`. -/
private theorem support_hingeTerm_subset_Icc (a y : ℝ) :
    ∃ M N : ℤ, (M : ℝ) ≤ -max a y - 1 ∧ -min a y + 1 ≤ (N : ℝ) ∧ M ≤ N ∧
      Function.support (fun k : ℤ ↦ max 0 (min 1 (a + k) - max 0 (y + k))) ⊆
        (Finset.Icc M N : Set ℤ) := by
  let M : ℤ := -⌈max a y⌉ - 1
  let N : ℤ := -⌊min a y⌋ + 1
  have hM_le : (M : ℝ) ≤ -max a y - 1 := by
    simp only [M, Int.cast_sub, Int.cast_neg, Int.cast_one]; linarith [Int.le_ceil (max a y)]
  have hN_ge : -min a y + 1 ≤ (N : ℝ) := by
    simp only [N, Int.cast_add, Int.cast_neg, Int.cast_one]; linarith [Int.floor_le (min a y)]
  have hMN : M ≤ N := by exact_mod_cast (by linarith [min_le_max (a := a) (b := y)] : (M : ℝ) ≤ N)
  refine ⟨M, N, hM_le, hN_ge, hMN, fun k hk ↦ ?_⟩
  simp only [Function.mem_support, ne_eq, Finset.coe_Icc, mem_Icc] at hk ⊢
  constructor
  · by_contra hlt; push Not at hlt
    have hk_le : (k : ℝ) ≤ M - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have ha0 : a + k ≤ 0 := by linarith [le_max_left a y]
    have hy0 : y + k ≤ 0 := by linarith [le_max_right a y]
    exact hk (by rw [min_eq_right (ha0.trans zero_le_one), max_eq_left hy0, sub_zero,
      max_eq_left ha0])
  · by_contra hgt; push Not at hgt
    have hk_ge : (N : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have ha1 : 1 ≤ a + k := by linarith [min_le_left a y]
    have hy1 : 1 ≤ y + k := by linarith [min_le_right a y]
    exact hk (by
      rw [min_eq_left ha1, max_eq_right (zero_le_one.trans hy1), max_eq_left (by linarith)])

/-- Telescoping sum over `ℤ` of the periodized hinge overlap
`max 0 (min 1 (a + k) - max 0 (y + k))`. -/
private theorem tsum_hingeTerm_eq_max_sub (a y : ℝ) :
    ∑' k : ℤ, max 0 (min 1 (a + k) - max 0 (y + k)) = max 0 (a - y) := by
  obtain ⟨M, N, hM_le, hN_ge, hMN, hsupp⟩ := support_hingeTerm_subset_Icc a y
  rw [tsum_eq_sum fun k hk ↦ by by_contra hne; exact hk (hsupp (Function.mem_support.mpr hne))]
  rcases le_total a y with hay | hya
  · rw [max_eq_left (sub_nonpos.mpr hay)]
    exact Finset.sum_eq_zero fun k _ ↦
      max_eq_left (by linarith [min_le_right (1 : ℝ) (a + k), le_max_right (0 : ℝ) (y + k)])
  · rw [max_eq_right (sub_nonneg.mpr hya)]
    have hmin_add : ∀ b x c : ℝ, min b x + c = min (b + c) (x + c) := fun b x c ↦ by
      rcases le_total b x with h | h
      · rw [min_eq_left h]; conv_rhs => rw [min_eq_left (by linarith)]
      · rw [min_eq_right h]; conv_rhs => rw [min_eq_right (by linarith)]
    have hterm : ∀ k : ℤ, max 0 (min 1 (a + k) - max 0 (y + k)) =
        (min (1 - (k : ℝ)) a - min (-(k : ℝ)) a) -
        (min (1 - (k : ℝ)) y - min (-(k : ℝ)) y) := by
      intro k
      have hmin_diff : ∀ z : ℝ,
          min 1 (z + k) - min 0 (z + k) = min (1 - (k : ℝ)) z - min (-(k : ℝ)) z := fun z ↦ by
        have h1 : min (1 - (k : ℝ)) z + k = min 1 (z + k) := by rw [hmin_add, sub_add_cancel]
        have h2 : min (-(k : ℝ)) z + k = min 0 (z + k) := by rw [hmin_add, neg_add_cancel]
        linarith
      rw [← hmin_diff a, ← hmin_diff y]
      rcases le_or_gt (a + k) 0 with ha0 | ha0
      · have hy0 : y + k ≤ 0 := by linarith
        rw [min_eq_right (ha0.trans zero_le_one), max_eq_left hy0, min_eq_right ha0,
          min_eq_right (hy0.trans zero_le_one), min_eq_right hy0, sub_zero, max_eq_left ha0]; ring
      · rcases le_or_gt (a + k) 1 with ha1 | ha1
        · rcases le_or_gt (y + k) 0 with hy0 | hy0
          · rw [min_eq_right ha1, max_eq_left hy0, min_eq_left ha0.le,
              min_eq_right (hy0.trans zero_le_one), min_eq_right hy0,
              max_eq_right (by linarith)]; ring
          · have hy1 : y + k ≤ 1 := by linarith
            rw [min_eq_right ha1, max_eq_right hy0.le, min_eq_left ha0.le,
              min_eq_right hy1, min_eq_left hy0.le, max_eq_right (by linarith)]; ring
        · rcases le_or_gt (y + k) 0 with hy0 | hy0
          · rw [min_eq_left ha1.le, max_eq_left hy0, min_eq_left (zero_le_one.trans ha1.le),
              min_eq_right (hy0.trans zero_le_one), min_eq_right hy0,
              max_eq_right (by norm_num)]; ring
          · rcases le_or_gt (y + k) 1 with hy1 | hy1
            · rw [min_eq_left ha1.le, max_eq_right hy0.le, min_eq_left (zero_le_one.trans ha1.le),
                min_eq_right hy1, min_eq_left hy0.le, max_eq_right (by linarith)]; ring
            · rw [min_eq_left ha1.le, max_eq_right (zero_le_one.trans hy1.le),
                min_eq_left (zero_le_one.trans ha1.le), min_eq_left hy1.le,
                min_eq_left (zero_le_one.trans hy1.le), max_eq_left (by linarith)]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have htele_nat : ∀ (g : ℤ → ℝ) (a : ℤ) (n : ℕ),
        (∑ k ∈ Finset.Icc a (a + (n : ℤ)), (g k - g (k + 1))) = g a - g (a + (n : ℤ) + 1) := by
      intro g a n
      induction n with
      | zero => rw [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      | succ n ih =>
        have hstep : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
        have hins : Finset.Icc a ((a + (n : ℤ)) + 1) =
            insert ((a + (n : ℤ)) + 1) (Finset.Icc a (a + (n : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, hins, Finset.sum_insert (by simp), ih]; ring
    have htele : ∀ z : ℝ, (∑ k ∈ Finset.Icc M N, (min (1 - (k : ℝ)) z - min (-(k : ℝ)) z)) =
        min (1 - (M : ℝ)) z - min (-(N : ℝ)) z := by
      intro z
      obtain ⟨n, hn⟩ := Int.exists_add_of_le hMN
      have hsucc : ∀ k : ℤ, min (1 - (k : ℝ)) z - min (-(k : ℝ)) z =
          min (1 - (k : ℝ)) z - min (1 - ((k + 1 : ℤ) : ℝ)) z := fun k ↦ by push_cast; ring_nf
      simp_rw [hsucc]; rw [hn, htele_nat (fun k : ℤ ↦ min (1 - (k : ℝ)) z) M n]
      push_cast; congr 2; ring
    rw [htele a, htele y, min_eq_right (by linarith [le_max_left a y]),
      min_eq_left (by linarith [min_le_left a y]),
      min_eq_right (by linarith [le_max_right a y]),
      min_eq_left (by linarith [min_le_right a y])]
    ring

/-- One-sided layer-cake identity between circular quantiles on `(0, 1)` and periodic CDFs on
`(0, 2 * π)`. -/
private theorem lintegral_ofReal_sub_periodicQuantile_zero
    (μ ν : Measure (AddCircle (2 * π)))
    (α : ℝ) :
    ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (shiftedPeriodicQuantile ν α u - periodicQuantile μ u) =
    ∫⁻ s in Ioo (0 : ℝ) (2 * π),
      ENNReal.ofReal (periodicCdf μ s - periodicCdf ν s + α) := by
  have hsq_eq : shiftedPeriodicQuantile ν α = fun u ↦ periodicQuantile ν (u + α) :=
    funext (shiftedPeriodicQuantile_eq ν α)
  have hsq_meas : Measurable (shiftedPeriodicQuantile ν α) := by
    rw [hsq_eq]; exact (measurable_periodicQuantile ν).comp (measurable_id'.add_const α)
  rw [TauCeti.lintegral_ofReal_sub_eq_lintegral_measure (volume.restrict (Ioo (0 : ℝ) 1))
    (measurable_periodicQuantile μ).aemeasurable hsq_meas.aemeasurable]
  have hlevel : ∀ s : ℝ,
      (volume.restrict (Ioo (0 : ℝ) 1))
        {u | periodicQuantile μ u ≤ s ∧ s < shiftedPeriodicQuantile ν α u} =
      ENNReal.ofReal (max 0 (min 1 (periodicCdf μ s) - max 0 (periodicCdf ν s - α))) := by
    intro s
    rw [Set.ofPred_and, Measure.restrict_apply ((measurableSet_le (measurable_periodicQuantile μ)
      measurable_const).inter (measurableSet_lt measurable_const hsq_meas))]
    have hset : ({u | periodicQuantile μ u ≤ s} ∩ {u | s < shiftedPeriodicQuantile ν α u}) ∩
        Ioo (0 : ℝ) 1 =
        Ioc (max 0 (periodicCdf ν s - α)) (min 1 (periodicCdf μ s)) \ {(1 : ℝ)} := by
      ext u
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo, Set.mem_sdiff, mem_Ioc,
        mem_singleton_iff, shiftedPeriodicQuantile_eq, periodicQuantile_le_iff,
        lt_periodicQuantile_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hu0, hu1⟩
        refine ⟨⟨max_lt hu0 (by linarith), le_min hu1.le h1⟩, hu1.ne⟩
      · rintro ⟨⟨h1, h2⟩, hu1⟩
        have hlt := (max_lt_iff.mp h1).2
        exact ⟨⟨h2.trans (min_le_right _ _), by linarith⟩, (le_max_left _ _).trans_lt h1,
          lt_of_le_of_ne (h2.trans (min_le_left _ _)) hu1⟩
    rw [hset, measure_sdiff_null (measure_singleton _), Real.volume_Ioc]
    rcases le_total (min 1 (periodicCdf μ s)) (max 0 (periodicCdf ν s - α)) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
    · rw [max_eq_right (sub_nonneg.mpr h)]
  simp_rw [hlevel]
  have hcover : (⋃ k : ℤ, Ico ((k : ℝ) * (2 * π)) (((k + 1 : ℤ) : ℝ) * (2 * π))) = univ := by
    ext s; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    refine ⟨⌊s / (2 * π)⌋, (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _), ?_⟩
    push_cast; exact (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Ico ((k : ℝ) * (2 * π)) (((k + 1 : ℤ) : ℝ) * (2 * π))) := by
    have hstep : ∀ i j : ℤ, i < j → Disjoint
        (Ico ((i : ℝ) * (2 * π)) (((i + 1 : ℤ) : ℝ) * (2 * π)))
        (Ico ((j : ℝ) * (2 * π)) (((j + 1 : ℤ) : ℝ) * (2 * π))) := by
      intro i j hlt
      rw [Set.disjoint_left]; rintro s ⟨_, hi2⟩ ⟨hj1, _⟩
      have hle : ((i + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [mul_le_mul_of_nonneg_right hle Real.two_pi_pos.le]
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hstep i j hlt
    · exact absurd rfl hij
    · exact (hstep j i hgt).symm
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  have hshift_int : ∀ k : ℤ,
      (∫⁻ s in Ico ((k : ℝ) * (2 * π)) (((k + 1 : ℤ) : ℝ) * (2 * π)),
        ENNReal.ofReal (max 0 (min 1 (periodicCdf μ s) - max 0 (periodicCdf ν s - α)))) =
      ∫⁻ s in Ioo (0 : ℝ) (2 * π),
        ENNReal.ofReal (max 0 (min 1 (periodicCdf μ s + k) -
          max 0 (periodicCdf ν s - α + k))) := by
    intro k
    have hmap : volume.restrict (Ico ((k : ℝ) * (2 * π)) (((k + 1 : ℤ) : ℝ) * (2 * π))) =
        (volume.restrict (Ioo (0 : ℝ) (2 * π))).map (fun s ↦ s + (k : ℝ) * (2 * π)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      have hpre : ((fun s ↦ s + (k : ℝ) * (2 * π)) ⁻¹'
          Ioo ((k : ℝ) * (2 * π)) (((k + 1 : ℤ) : ℝ) * (2 * π))) = Ioo (0 : ℝ) (2 * π) := by
        ext s; simp only [mem_preimage, mem_Ioo, Int.cast_add, Int.cast_one]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hrm := Measure.restrict_map (μ := volume)
        (measurable_id'.add_const ((k : ℝ) * (2 * π)))
        (measurableSet_Ioo (a := (k : ℝ) * (2 * π)) (b := ((k + 1 : ℤ) : ℝ) * (2 * π)))
      rw [(measurePreserving_add_right volume _).map_eq, hpre] at hrm; exact hrm
    rw [hmap, lintegral_map (by fun_prop) (measurable_id'.add_const _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [periodicCdf_add_int_mul_two_pi, periodicCdf_add_int_mul_two_pi]; congr 2; ring_nf
  simp_rw [hshift_int, ← lintegral_tsum fun k : ℤ ↦ (by fun_prop :
    AEMeasurable (fun s ↦ ENNReal.ofReal (max 0 (min 1 (periodicCdf μ s + k) -
      max 0 (periodicCdf ν s - α + k)))) (volume.restrict (Ioo (0 : ℝ) (2 * π))))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hsum : Summable (fun k : ℤ ↦
      max 0 (min 1 (periodicCdf μ s + k) - max 0 (periodicCdf ν s - α + k))) := by
    obtain ⟨M, N, _, _, _, hsupp⟩ :=
      support_hingeTerm_subset_Icc (periodicCdf μ s) (periodicCdf ν s - α)
    exact summable_of_ne_finset_zero (s := Finset.Icc M N) fun k hk ↦ by
      by_contra hne; exact hk (hsupp (Function.mem_support.mpr hne))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsum, tsum_hingeTerm_eq_max_sub]
  rcases le_total 0 (periodicCdf μ s - (periodicCdf ν s - α)) with h | h
  · rw [max_eq_right h]; congr 1; ring
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (by linarith)]

/-- **`L^1` circular quantile-vs-CDF layer-cake identity.** -/
theorem integral_abs_periodicQuantile_sub_shifted_eq_integral_cdf
    (μ ν : Measure (AddCircle (2 * π)))
    (α : ℝ) :
    ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| =
      ∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x + α| := by
  have hpos_part := lintegral_ofReal_sub_periodicQuantile_zero μ ν α
  have hneg_part : (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (periodicQuantile μ u - shiftedPeriodicQuantile ν α u)) =
      ∫⁻ s in Ioo (0 : ℝ) (2 * π),
        ENNReal.ofReal (periodicCdf ν s - α - periodicCdf μ s) := by
    have h0 := lintegral_ofReal_sub_periodicQuantile_zero ν μ (-α)
    have hlhs : (∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (shiftedPeriodicQuantile μ (-α) u - periodicQuantile ν u)) =
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (periodicQuantile μ u - shiftedPeriodicQuantile ν α u) := by
      have hmap : volume.restrict (Ioo (0 : ℝ) 1) =
          (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ Int.fract (u + α)) := by
        have hfact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        have h1 : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
            (volume.restrict (Ioo (0 : ℝ) 1)) volume := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          simpa using AddCircle.measurePreserving_mk (1 : ℝ) 0
        have h2 : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ θ + (α : AddCircle (1 : ℝ)))
            volume volume := measurePreserving_add_right volume (α : AddCircle (1 : ℝ))
        have h3 : MeasurePreserving
            (fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
            volume (volume.restrict (Ioo (0 : ℝ) 1)) := by
          refine ⟨measurable_subtype_coe.comp
            (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable, ?_⟩
          rw [AddCircle.map_coe_equivIco_volume (T := 1) 0, zero_add,
            Measure.restrict_congr_set Ioo_ae_eq_Ico]
        have hcomp : ((fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ∘
            (fun θ : AddCircle (1 : ℝ) ↦ θ + (α : AddCircle (1 : ℝ))) ∘
            ((↑) : ℝ → AddCircle (1 : ℝ))) = fun u : ℝ ↦ Int.fract (u + α) := by
          funext u; simp only [Function.comp_apply, ← QuotientAddGroup.mk_add]
          have hfl_coe : ((⌊u + α⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
            (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊u + α⌋, (zsmul_eq_mul _ _).trans (mul_one _)⟩
          have hcoe : ((Int.fract (u + α) : ℝ) : AddCircle (1 : ℝ)) =
              ((u + α : ℝ) : AddCircle (1 : ℝ)) := by
            rw [Int.fract, QuotientAddGroup.mk_sub, hfl_coe, sub_zero]
          rw [← hcoe, AddCircle.equivIco_coe_of_mem]
          rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        rw [← hcomp]; exact (h3.comp (h2.comp h1)).map_eq.symm
      have hmeas_lhs : Measurable fun u : ℝ ↦
          ENNReal.ofReal (shiftedPeriodicQuantile μ (-α) u - periodicQuantile ν u) := by
        simp only [shiftedPeriodicQuantile_eq]
        exact Measurable.ennreal_ofReal
          (((measurable_periodicQuantile μ).comp (measurable_id'.add_const (-α))).sub
            (measurable_periodicQuantile ν))
      have hmeas_fract : Measurable fun u : ℝ ↦ Int.fract (u + α) :=
        (measurable_id'.add_const α).sub (measurable_from_top.comp
          ((Monotone.measurable fun _ _ h ↦ Int.floor_mono h).comp (measurable_id'.add_const α)))
      nth_rw 1 [hmap]; rw [lintegral_map hmeas_lhs hmeas_fract]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      congr 1; rw [shiftedPeriodicQuantile_eq, shiftedPeriodicQuantile_eq]
      have hfl_eq : u + α = Int.fract (u + α) + (⌊u + α⌋ : ℤ) :=
        (Int.fract_add_floor (u + α)).symm
      have hq1 := periodicQuantile_add_int μ (Int.fract (u + α) + -α) ⌊u + α⌋
      have hq2 := periodicQuantile_add_int ν (Int.fract (u + α)) ⌊u + α⌋
      rw [show (Int.fract (u + α) + -α) + (⌊u + α⌋ : ℤ) = u by linarith] at hq1
      rw [← hfl_eq] at hq2
      linarith
    rw [← hlhs, h0]; refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_; congr 1; ring
  have habs_split : ∀ a b : ℝ,
      ENNReal.ofReal |a - b| = ENNReal.ofReal (b - a) + ENNReal.ofReal (a - b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero]
    · rw [abs_of_nonneg (sub_nonneg.mpr h),
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add]
  have hlint_eq : (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |periodicQuantile μ u - shiftedPeriodicQuantile ν α u|) =
      ∫⁻ s in Ioo (0 : ℝ) (2 * π),
        ENNReal.ofReal |periodicCdf μ s - periodicCdf ν s + α| := by
    have hmeas1 : Measurable fun u : ℝ ↦
        ENNReal.ofReal (shiftedPeriodicQuantile ν α u - periodicQuantile μ u) := by
      simp only [shiftedPeriodicQuantile_eq]
      exact Measurable.ennreal_ofReal
        (((measurable_periodicQuantile ν).comp (measurable_id'.add_const α)).sub
          (measurable_periodicQuantile μ))
    have hlhs_add : (∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal |periodicQuantile μ u - shiftedPeriodicQuantile ν α u|) =
        (∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (shiftedPeriodicQuantile ν α u - periodicQuantile μ u)) +
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (periodicQuantile μ u - shiftedPeriodicQuantile ν α u) := by
      rw [← lintegral_add_left hmeas1]; exact lintegral_congr fun u ↦ habs_split _ _
    have hrhs_add : (∫⁻ s in Ioo (0 : ℝ) (2 * π),
        ENNReal.ofReal |periodicCdf μ s - periodicCdf ν s + α|) =
        (∫⁻ s in Ioo (0 : ℝ) (2 * π),
          ENNReal.ofReal (periodicCdf μ s - periodicCdf ν s + α)) +
        ∫⁻ s in Ioo (0 : ℝ) (2 * π),
          ENNReal.ofReal (periodicCdf ν s - α - periodicCdf μ s) := by
      rw [← lintegral_add_left (by fun_prop)]; refine lintegral_congr fun s ↦ ?_
      rw [show periodicCdf μ s - periodicCdf ν s + α = (periodicCdf μ s + α) - periodicCdf ν s by
        ring,
        show periodicCdf ν s - α - periodicCdf μ s = periodicCdf ν s - (periodicCdf μ s + α) by
        ring, habs_split (periodicCdf μ s + α) (periodicCdf ν s), add_comm]
    rw [hlhs_add, hrhs_add, hpos_part, hneg_part]
  have hint_q : IntegrableOn
      (fun u : ℝ ↦ |periodicQuantile μ u - shiftedPeriodicQuantile ν α u|) (Ioo (0 : ℝ) 1) := by
    simpa [shiftedPeriodicQuantile_eq] using
      integrableOn_abs_sub_periodicQuantile_shift_rpow μ ν zero_le_one 0 α
  have hint_cdf : IntegrableOn
      (fun x : ℝ ↦ |periodicCdf μ x - periodicCdf ν x + α|) (Ioo (0 : ℝ) (2 * π)) := by
    refine Integrable.mono' (integrableOn_const (C := 2 + |α|) (hs := measure_Ioo_lt_top.ne))
      (by fun_prop : AEMeasurable _ _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (abs_nonneg _), periodicCdf_eq_cdf_of_mem_Ico μ hx.1.le hx.2,
      periodicCdf_eq_cdf_of_mem_Ico ν hx.1.le hx.2, abs_le]
    constructor <;> linarith [cdf_nonneg (liftCircleMeasure μ) x,
      cdf_le_one (liftCircleMeasure μ) x, cdf_nonneg (liftCircleMeasure ν) x,
      cdf_le_one (liftCircleMeasure ν) x, neg_abs_le α, le_abs_self α]
  have hofReal_eq : ENNReal.ofReal
      (∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u|) =
      ENNReal.ofReal
        (∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x + α|) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal hint_q (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_cdf
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact hlint_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _)).mp hofReal_eq

/-- **Existence of an optimal vertical CDF shift for `L^1` circular Wasserstein distance
(`West_circle_arxiv_v2.tex`, line 156).** -/
theorem exists_optimal_shift_wassersteinEDist_addCircle_one
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ α₀ : ℝ,
      (TauCeti.wassersteinEDist 1 μ ν).toReal =
        ∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x - α₀| := by
  obtain ⟨α₁, hα₁⟩ := exists_optimal_shift_wassersteinEDist_addCircle_rpow μ ν le_rfl
  rw [ENNReal.ofReal_one, Real.rpow_one] at hα₁
  simp_rw [Real.rpow_one] at hα₁
  refine ⟨-α₁, hα₁.trans ?_⟩
  rw [integral_abs_periodicQuantile_sub_shifted_eq_integral_cdf]; simp only [sub_neg_eq_add]

/-- **`L^1` circular Wasserstein CDF-shift formula (`West_circle_arxiv_v2.tex`, lines 154–157).**
For any probability measures `μ, ν` on `AddCircle (2 * π)`,
`(TauCeti.wassersteinEDist 1 μ ν).toReal` equals the infimum over `α ∈ ℝ` of
`∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x - α|`. -/
theorem wassersteinEDist_addCircle_one_eq_iInf_cdf
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ⨅ α : ℝ, ∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x - α| := by
  have hle : ∀ α : ℝ, (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      ∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x - α| := fun α ↦ by
    have h1 := wassersteinEDist_addCircle_rpow_le_integral_quantile μ ν le_rfl (-α)
    rw [ENNReal.ofReal_one, Real.rpow_one] at h1
    simp_rw [Real.rpow_one] at h1
    rw [integral_abs_periodicQuantile_sub_shifted_eq_integral_cdf] at h1
    simpa only [sub_eq_add_neg] using h1
  have hbdd : BddBelow (Set.range fun α : ℝ ↦
      ∫ x in (0 : ℝ)..(2 * π), |periodicCdf μ x - periodicCdf ν x - α|) :=
    ⟨(TauCeti.wassersteinEDist 1 μ ν).toReal, by rintro _ ⟨α, rfl⟩; exact hle α⟩
  obtain ⟨α₀, hα₀⟩ := exists_optimal_shift_wassersteinEDist_addCircle_one μ ν
  exact le_antisymm (le_ciInf hle) ((ciInf_le hbdd α₀).trans_eq hα₀.symm)

end Papers.arxiv_2510_18367
