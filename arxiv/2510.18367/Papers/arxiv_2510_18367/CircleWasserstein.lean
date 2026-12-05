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

public import Papers.arxiv_2510_18367.CircleMetric
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Periodic Quantiles and Circular Wasserstein Upper Bound

This module formalizes the periodic quantile function `periodicQuantile`, the shifted periodic
quantile `shiftedPeriodicQuantile`, the Rabin et al. (2011) `L^p` circular Wasserstein upper bound,
and rotational translation invariance from Section 2.1 of Otani and Matsuda,
*Wasserstein projection estimators for circular distributions* (`arXiv:2510.18367v2`).

All definitions and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_18367.periodicQuantile`: generalized inverse `P⁻¹(u) = sInf {x | u ≤ P(x)}`
  of `periodicCdf`.
* `Papers.arxiv_2510_18367.shiftedPeriodicQuantile`: generalized inverse of the shifted periodic
  CDF `x ↦ P(x) - α`.

## Main statements

* `Papers.arxiv_2510_18367.shiftedPeriodicQuantile_eq` and
  `Papers.arxiv_2510_18367.periodicQuantile_add_one`: shift and periodicity identities for
  `periodicQuantile`.
* `Papers.arxiv_2510_18367.periodicQuantile_le_iff` and
  `Papers.arxiv_2510_18367.periodicQuantile_haarAddCircle`: Galois characterization and explicit
  evaluation on normalized Haar measure `AddCircle.haarAddCircle`.
* `Papers.arxiv_2510_18367.wassersteinEDist_addCircle_rpow_le_integral_quantile`: Rabin et al.
  (2011) `L^p` Wasserstein upper bound on `AddCircle (2 * π)` for `p ∈ [1, ∞)`.
* `Papers.arxiv_2510_18367.wassersteinEDist_map_add_right_addCircle`: translation invariance of
  `TauCeti.wassersteinEDist` on `AddCircle (2 * π)`.

## Source correspondence

* Section 2.1 (`West_circle_arxiv_v2.tex`, lines 148–153): generalized inverse `P⁻¹`, shifted
  inverse `P_{2,α}⁻¹`, and `L^p` Wasserstein quantile bound.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosCW : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Generalized inverse and shifted inverse of the periodic CDF -/

/-- Generalized inverse `P⁻¹(u) = sInf {x | u ≤ periodicCdf μ x}` of the periodic CDF. -/
def periodicQuantile (μ : Measure (AddCircle (2 * π))) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ periodicCdf μ x}

/-- Defining formula for `periodicQuantile`. -/
theorem periodicQuantile_def (μ : Measure (AddCircle (2 * π))) (u : ℝ) :
    periodicQuantile μ u = sInf {x : ℝ | u ≤ periodicCdf μ x} := by
  rw [periodicQuantile]

/-- Generalized inverse of the vertically shifted periodic CDF `x ↦ periodicCdf μ x - α`. -/
def shiftedPeriodicQuantile (μ : Measure (AddCircle (2 * π))) (α u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ periodicCdf μ x - α}

/-- Defining formula for `shiftedPeriodicQuantile`. -/
theorem shiftedPeriodicQuantile_def (μ : Measure (AddCircle (2 * π))) (α u : ℝ) :
    shiftedPeriodicQuantile μ α u = sInf {x : ℝ | u ≤ periodicCdf μ x - α} := by
  rw [shiftedPeriodicQuantile]

/-- Shifting the periodic CDF downward by `α` shifts its generalized inverse input by `+ α`. -/
@[simp]
theorem shiftedPeriodicQuantile_eq (μ : Measure (AddCircle (2 * π))) (α u : ℝ) :
    shiftedPeriodicQuantile μ α u = periodicQuantile μ (u + α) := by
  rw [shiftedPeriodicQuantile_def, periodicQuantile_def]
  congr 1
  ext x
  exact le_sub_iff_add_le

/-- For any circular measure `μ` and any `u : ℝ`, the level set
`{x | u ≤ periodicCdf μ x}` is nonempty. -/
theorem nonempty_setOf_le_periodicCdf (μ : Measure (AddCircle (2 * π))) (u : ℝ) :
    {x : ℝ | u ≤ periodicCdf μ x}.Nonempty := by
  refine ⟨(⌈u⌉ : ℝ) * (2 * π), ?_⟩
  change u ≤ periodicCdf μ ((⌈u⌉ : ℝ) * (2 * π))
  have h0 : periodicCdf μ 0 = cdf (liftCircleMeasure μ) 0 :=
    periodicCdf_eq_cdf_of_mem_Ico μ le_rfl Real.two_pi_pos
  have h1 := periodicCdf_add_int_mul_two_pi μ 0 ⌈u⌉
  rw [zero_add, h0] at h1
  rw [h1]
  have hu : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
  have hcdf : 0 ≤ cdf (liftCircleMeasure μ) 0 := cdf_nonneg _ _
  linarith

/-- For any circular measure `μ` and any `u : ℝ`, the level set
`{x | u ≤ periodicCdf μ x}` is bounded below. -/
theorem bddBelow_setOf_le_periodicCdf (μ : Measure (AddCircle (2 * π))) (u : ℝ) :
    BddBelow {x : ℝ | u ≤ periodicCdf μ x} := by
  refine ⟨((⌊u⌋ - 2 : ℤ) : ℝ) * (2 * π), fun x hx ↦ ?_⟩
  change u ≤ periodicCdf μ x at hx
  by_contra hlt
  push Not at hlt
  have hmono := monotone_periodicCdf μ hlt.le
  have hval := periodicCdf_add_int_mul_two_pi μ 0 (⌊u⌋ - 2)
  rw [zero_add, periodicCdf_eq_cdf_of_mem_Ico μ le_rfl Real.two_pi_pos] at hval
  have hle1 : cdf (liftCircleMeasure μ) 0 ≤ 1 := cdf_le_one _ _
  have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  rw [hval, Int.cast_sub, Int.cast_ofNat] at hmono
  linarith

/-- Increasing the quantile level by `1` translates `periodicQuantile` by `2 * π`. -/
@[simp]
theorem periodicQuantile_add_one (μ : Measure (AddCircle (2 * π)))
    (u : ℝ) :
    periodicQuantile μ (u + 1) = periodicQuantile μ u + 2 * π := by
  have hset : {x : ℝ | u + 1 ≤ periodicCdf μ x} =
      (fun y ↦ y + 2 * π) '' {y : ℝ | u ≤ periodicCdf μ y} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      refine ⟨x - 2 * π, ?_, sub_add_cancel x (2 * π)⟩
      rw [periodicCdf_sub_two_pi]
      linarith
    · rintro ⟨y, hy, rfl⟩
      rw [periodicCdf_add_two_pi]
      linarith
  rw [periodicQuantile_def, periodicQuantile_def, hset]
  have hne := nonempty_setOf_le_periodicCdf μ u
  have hbdd := bddBelow_setOf_le_periodicCdf μ u
  rcases hbdd with ⟨b, hb⟩
  have hbdd' : BddBelow {y : ℝ | u ≤ periodicCdf μ y} := ⟨b, hb⟩
  have hbdd_im : BddBelow ((fun y ↦ y + 2 * π) '' {y : ℝ | u ≤ periodicCdf μ y}) :=
    ⟨b + 2 * π, by rintro _ ⟨y, hy, rfl⟩; dsimp only; linarith [hb hy]⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne fun y hy ↦ sub_le_iff_le_add.mpr ?_
    exact csInf_le hbdd_im ⟨y, hy, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    linarith [csInf_le hbdd' hy]

/-- Decreasing the quantile level by `1` translates `periodicQuantile` by `- 2 * π`. -/
@[simp]
theorem periodicQuantile_sub_one (μ : Measure (AddCircle (2 * π)))
    (u : ℝ) :
    periodicQuantile μ (u - 1) = periodicQuantile μ u - 2 * π := by
  have h := periodicQuantile_add_one μ (u - 1)
  rw [sub_add_cancel] at h
  linarith

/-- Shifting the quantile level by an integer `k` translates `periodicQuantile` by `k * (2 * π)`. -/
theorem periodicQuantile_add_int (μ : Measure (AddCircle (2 * π)))
    (u : ℝ) (k : ℤ) :
    periodicQuantile μ (u + k) = periodicQuantile μ u + k * (2 * π) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have ih' : periodicQuantile μ (u + (n : ℝ)) = periodicQuantile μ u + (n : ℝ) * (2 * π) := by
      simpa using ih
    have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + (n : ℝ)) + 1 := by push_cast; ring
    rw [h1, periodicQuantile_add_one, ih']
    push_cast
    ring
  | pred n ih =>
    have ih' : periodicQuantile μ (u + ((-n : ℤ) : ℝ)) =
        periodicQuantile μ u + ((-n : ℤ) : ℝ) * (2 * π) := by simpa using ih
    have h1 : u + ((-n - 1 : ℤ) : ℝ) = (u + ((-n : ℤ) : ℝ)) - 1 := by push_cast; ring
    rw [h1, periodicQuantile_sub_one, ih']
    push_cast
    ring

/-- Galois characterization of `periodicQuantile`: `periodicQuantile μ u ≤ x ↔ u ≤ periodicCdf μ x`
for all `u, x : ℝ`. -/
@[simp]
theorem periodicQuantile_le_iff (μ : Measure (AddCircle (2 * π)))
    (u x : ℝ) :
    periodicQuantile μ u ≤ x ↔ u ≤ periodicCdf μ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le (bddBelow_setOf_le_periodicCdf μ u) h⟩
  suffices hu : u ≤ periodicCdf μ (periodicQuantile μ u) from
    hu.trans (monotone_periodicCdf μ h)
  set q := periodicQuantile μ u
  have hne := nonempty_setOf_le_periodicCdf μ u
  have hrc : ContinuousWithinAt (periodicCdf μ) (Ioi q) q :=
    (right_continuous_periodicCdf μ q).mono Ioi_subset_Ici_self
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrc ?_
  change ∀ᶠ y in 𝓝[>] q, u ≤ periodicCdf μ y
  rw [eventually_nhdsWithin_iff]
  filter_upwards with y hy
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
  have hzu : u ≤ periodicCdf μ z := hz
  exact hzu.trans (monotone_periodicCdf μ hzy.le)

/-- Strict inequality characterization of `periodicQuantile`. -/
@[simp]
theorem lt_periodicQuantile_iff (μ : Measure (AddCircle (2 * π)))
    (u x : ℝ) :
    x < periodicQuantile μ u ↔ periodicCdf μ x < u := by
  simpa only [not_le] using (periodicQuantile_le_iff μ u x).not

/-- `periodicQuantile μ` is monotone non-decreasing on `ℝ`. -/
theorem monotone_periodicQuantile (μ : Measure (AddCircle (2 * π))) :
    Monotone (periodicQuantile μ) := by
  intro u v huv
  rw [periodicQuantile_le_iff]
  exact huv.trans ((periodicQuantile_le_iff μ v _).mp le_rfl)

/-- Measurability of `periodicQuantile μ`. -/
@[fun_prop]
theorem measurable_periodicQuantile (μ : Measure (AddCircle (2 * π))) :
    Measurable (periodicQuantile μ) :=
  (monotone_periodicQuantile μ).measurable

/-- For `0 < u`, `0 ≤ periodicQuantile μ u`. -/
theorem zero_le_periodicQuantile_of_pos (μ : Measure (AddCircle (2 * π)))
    {u : ℝ} (hu : 0 < u) : 0 ≤ periodicQuantile μ u := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨y, hy, hy0⟩ := exists_between hlt
  have hle := (periodicQuantile_le_iff μ u y).mp hy.le
  have hfl : ⌊y / (2 * π)⌋ ≤ -1 := by
    rw [Int.floor_le_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
    exact div_neg_of_neg_of_pos hy0 Real.two_pi_pos
  have hcast : (⌊y / (2 * π)⌋ : ℝ) ≤ -1 := by exact_mod_cast hfl
  rw [periodicCdf_def] at hle
  linarith [cdf_le_one (liftCircleMeasure μ) (y - 2 * π * ⌊y / (2 * π)⌋)]

/-- For `u ≤ 1`, `periodicQuantile μ u ≤ 2 * π`. -/
theorem periodicQuantile_le_two_pi_of_le_one (μ : Measure (AddCircle (2 * π)))
    {u : ℝ} (hu : u ≤ 1) : periodicQuantile μ u ≤ 2 * π := by
  rw [periodicQuantile_le_iff]
  have h0 := periodicCdf_two_pi μ
  linarith [periodicCdf_zero_nonneg μ]

/-- On `(0, 1)`, `periodicQuantile μ` agrees with `(liftCircleMeasure μ).quantile`. -/
theorem periodicQuantile_eq_quantile_liftCircleMeasure (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    periodicQuantile μ u = (liftCircleMeasure μ).quantile u := by
  have hiff : ∀ x : ℝ, periodicQuantile μ u ≤ x ↔ (liftCircleMeasure μ).quantile u ≤ x := by
    intro x
    rw [periodicQuantile_le_iff, Measure.quantile_le_iff (liftCircleMeasure μ) hu0 hu1]
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hfl : ⌊x / (2 * π)⌋ ≤ -1 := by
        rw [Int.floor_le_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
        exact div_neg_of_neg_of_pos hx0 Real.two_pi_pos
      have hcast : (⌊x / (2 * π)⌋ : ℝ) ≤ -1 := by exact_mod_cast hfl
      have hcdf1 : cdf (liftCircleMeasure μ) (x - 2 * π * ⌊x / (2 * π)⌋) ≤ 1 := cdf_le_one _ _
      have hp_le : periodicCdf μ x ≤ 0 := by rw [periodicCdf_def]; linarith
      rw [cdf_liftCircleMeasure_of_lt_zero μ hx0]
      exact ⟨fun h ↦ absurd (h.trans hp_le) (not_le.mpr hu0),
        fun h ↦ absurd h (not_le.mpr hu0)⟩
    · rcases lt_or_ge x (2 * π) with hx2 | hx2
      · rw [periodicCdf_eq_cdf_of_mem_Ico μ hx0 hx2]
      · have h2pi : 1 ≤ periodicCdf μ (2 * π) := by
          rw [periodicCdf_two_pi]
          linarith [periodicCdf_zero_nonneg μ]
        have hp_ge : 1 ≤ periodicCdf μ x := h2pi.trans (monotone_periodicCdf μ hx2)
        rw [cdf_liftCircleMeasure_of_two_pi_le μ hx2]
        exact ⟨fun _ ↦ hu1.le, fun _ ↦ hu1.le.trans hp_ge⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- For `u ∈ (0, 1)`, `periodicQuantile μ u` lies in `[0, 2 * π]`. -/
theorem periodicQuantile_mem_Icc_of_mem_Ioo (μ : Measure (AddCircle (2 * π)))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    periodicQuantile μ u ∈ Icc (0 : ℝ) (2 * π) :=
  ⟨zero_le_periodicQuantile_of_pos μ hu0, periodicQuantile_le_two_pi_of_le_one μ hu1.le⟩

/-- For normalized Haar measure `AddCircle.haarAddCircle`, `periodicQuantile` is linear on `ℝ`:
`periodicQuantile AddCircle.haarAddCircle u = 2 * π * u`. -/
theorem periodicQuantile_haarAddCircle (u : ℝ) :
    periodicQuantile AddCircle.haarAddCircle u = 2 * π * u := by
  have hcdf_all : ∀ x : ℝ, periodicCdf AddCircle.haarAddCircle x = x / (2 * π) := by
    intro x
    set k : ℤ := ⌊x / (2 * π)⌋
    have hk_le : (k : ℝ) ≤ x / (2 * π) := Int.floor_le _
    have hk_lt : x / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy0 : 0 ≤ x - (k : ℝ) * (2 * π) := by
      have h1 : (k : ℝ) * (2 * π) ≤ x := (le_div_iff₀ Real.two_pi_pos).mp hk_le
      linarith
    have hy2 : x - (k : ℝ) * (2 * π) ≤ 2 * π := by
      have h2 : x < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ Real.two_pi_pos).mp hk_lt
      linarith
    have hshift := periodicCdf_add_int_mul_two_pi AddCircle.haarAddCircle
      (x - (k : ℝ) * (2 * π)) k
    rw [sub_add_cancel, periodicCdf_haarAddCircle_of_mem_Icc hy0 hy2] at hshift
    rw [hshift]
    have h2pi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
    field_simp
    ring
  refine le_antisymm ?_ ?_
  · rw [periodicQuantile_le_iff, hcdf_all, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  · refine le_csInf (nonempty_setOf_le_periodicCdf AddCircle.haarAddCircle u) fun x hx ↦ ?_
    change u ≤ periodicCdf AddCircle.haarAddCircle x at hx
    rw [hcdf_all] at hx
    linarith [(le_div_iff₀ Real.two_pi_pos).mp hx]

/-! ### Upper bound for the circular `L^p` Wasserstein distance -/

/-- Fractional-part shift `u ↦ Int.fract (u + α)` preserves Lebesgue measure on `(0, 1)`. -/
private theorem measurePreserving_fract_add (α : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ Int.fract (u + α))
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) 1)) volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have h2 : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ θ + (α : AddCircle (1 : ℝ)))
      volume volume :=
    measurePreserving_add_right volume (α : AddCircle (1 : ℝ))
  have h3 : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
      volume (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ⟨measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable, ?_⟩
    rw [AddCircle.map_coe_equivIco_volume (T := 1) 0, zero_add,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have hcomp : ((fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ∘
      (fun θ : AddCircle (1 : ℝ) ↦ θ + (α : AddCircle (1 : ℝ))) ∘
      ((↑) : ℝ → AddCircle (1 : ℝ))) = fun u : ℝ ↦ Int.fract (u + α) := by
    funext u
    simp only [Function.comp_apply, ← QuotientAddGroup.mk_add]
    have hfl_coe : ((⌊u + α⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊u + α⌋, (zsmul_eq_mul _ _).trans (mul_one _)⟩
    have hcoe : ((Int.fract (u + α) : ℝ) : AddCircle (1 : ℝ)) =
        ((u + α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Int.fract, QuotientAddGroup.mk_sub, hfl_coe, sub_zero]
    rw [← hcoe, AddCircle.equivIco_coe_of_mem]
    rw [zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← hcomp]
  exact h3.comp (h2.comp h1)

/-- Pushing `volume.restrict (Ioo 0 1)` forward along
`u ↦ (shiftedPeriodicQuantile ν α u : AddCircle (2 * π))` yields `ν`. -/
private theorem map_coe_shiftedPeriodicQuantile (ν : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure ν] (α : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u : ℝ ↦ ((shiftedPeriodicQuantile ν α u : ℝ) : AddCircle (2 * π))) = ν := by
  have hae : (fun u : ℝ ↦ ((shiftedPeriodicQuantile ν α u : ℝ) : AddCircle (2 * π))) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun u : ℝ ↦ ((periodicQuantile ν (Int.fract (u + α)) : ℝ) : AddCircle (2 * π)) := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp only
    rw [shiftedPeriodicQuantile_eq]
    have hper : ((↑⌊u + α⌋ * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 :=
      (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨⌊u + α⌋, by simp [mul_comm]⟩
    calc ((periodicQuantile ν (u + α) : ℝ) : AddCircle (2 * π))
        = ((periodicQuantile ν (Int.fract (u + α) + (⌊u + α⌋ : ℤ)) : ℝ) :
            AddCircle (2 * π)) := by nth_rw 1 [← Int.fract_add_floor (u + α)]
      _ = ((periodicQuantile ν (Int.fract (u + α)) + (⌊u + α⌋ : ℤ) * (2 * π) : ℝ) :
            AddCircle (2 * π)) := by rw [periodicQuantile_add_int]
      _ = ((periodicQuantile ν (Int.fract (u + α)) : ℝ) : AddCircle (2 * π)) +
            ((↑⌊u + α⌋ * (2 * π) : ℝ) : AddCircle (2 * π)) := by
            rw [QuotientAddGroup.mk_add]
      _ = ((periodicQuantile ν (Int.fract (u + α)) : ℝ) : AddCircle (2 * π)) := by
            rw [hper, add_zero]
  have hcomp_map :
      (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u : ℝ ↦ ((periodicQuantile ν (Int.fract (u + α)) : ℝ) : AddCircle (2 * π))) =
      ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ Int.fract (u + α))).map
        (fun t : ℝ ↦ ((periodicQuantile ν t : ℝ) : AddCircle (2 * π))) :=
    (Measure.map_map (AddCircle.measurable_mk'.comp (measurable_periodicQuantile ν))
      (measurePreserving_fract_add α).measurable).symm
  rw [Measure.map_congr hae, hcomp_map, (measurePreserving_fract_add α).map_eq]
  have hae2 : periodicQuantile ν =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (liftCircleMeasure ν).quantile := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    exact periodicQuantile_eq_quantile_liftCircleMeasure ν hu.1 hu.2
  have hmap_comp :
      (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun t : ℝ ↦ ((periodicQuantile ν t : ℝ) : AddCircle (2 * π))) =
      ((volume.restrict (Ioo (0 : ℝ) 1)).map (periodicQuantile ν)).map
        ((↑) : ℝ → AddCircle (2 * π)) :=
    (Measure.map_map AddCircle.measurable_mk' (measurable_periodicQuantile ν)).symm
  rw [hmap_comp, Measure.map_congr hae2, (liftCircleMeasure ν).map_quantile_volume_Ioo,
    map_coe_liftCircleMeasure]

/-- **Upper bound in Rabin et al. (2011).** For every `p ∈ [1, ∞)` and every shift `α ∈ ℝ`, the
`p`-th power of the circular `L^p` Wasserstein distance is bounded above by the `L^p(0, 1)`
distance between `periodicQuantile μ` and `shiftedPeriodicQuantile ν α`. -/
theorem wassersteinEDist_addCircle_rpow_le_integral_quantile
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) (α : ℝ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  set f₁ : ℝ → AddCircle (2 * π) := fun u ↦ (periodicQuantile μ u : AddCircle (2 * π))
  set f₂ : ℝ → AddCircle (2 * π) := fun u ↦ (shiftedPeriodicQuantile ν α u : AddCircle (2 * π))
  have hsq_eq : shiftedPeriodicQuantile ν α = fun u ↦ periodicQuantile ν (u + α) := by
    funext u; exact shiftedPeriodicQuantile_eq ν α u
  have hsq_meas : Measurable (shiftedPeriodicQuantile ν α) := by
    rw [hsq_eq]
    exact (measurable_periodicQuantile ν).comp (measurable_id.add_const α)
  have hf₁ : Measurable f₁ := AddCircle.measurable_mk'.comp (measurable_periodicQuantile μ)
  have hf₂ : Measurable f₂ := AddCircle.measurable_mk'.comp hsq_meas
  have hmap₁ : (volume.restrict (Ioo (0 : ℝ) 1)).map f₁ = μ := by
    simpa [f₁, shiftedPeriodicQuantile_eq, add_zero] using map_coe_shiftedPeriodicQuantile μ 0
  have hmap₂ : (volume.restrict (Ioo (0 : ℝ) 1)).map f₂ = ν :=
    map_coe_shiftedPeriodicQuantile ν α
  set π₀ : Measure (AddCircle (2 * π) × AddCircle (2 * π)) :=
    (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦ (f₁ u, f₂ u) with hπ₀_def
  have hπ₀ : TauCeti.IsCoupling π₀ μ ν := {
    fst_eq := by
      rw [Measure.fst, hπ₀_def, Measure.map_map measurable_fst (hf₁.prodMk hf₂)]
      exact hmap₁
    snd_eq := by
      rw [Measure.snd, hπ₀_def, Measure.map_map measurable_snd (hf₁.prodMk hf₂)]
      exact hmap₂
  }
  have hdist_le : ∀ u : ℝ, edist (f₁ u) (f₂ u) ≤
      ENNReal.ofReal |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| := by
    intro u
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [f₁, f₂]
    have h := dist_coe_addCircle_le_abs_sub_int
      (periodicQuantile μ u) (shiftedPeriodicQuantile ν α u) 0
    simpa using h
  have hbound : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      eLpNorm (fun u ↦ edist (f₁ u) (f₂ u)) (ENNReal.ofReal p)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (TauCeti.wassersteinEDist_le hπ₀ _).trans_eq ?_
    rw [hπ₀_def, eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (hf₁.prodMk hf₂).aemeasurable]
    rfl
  have hint_bdd : IntegrableOn
      (fun u ↦ |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) (Ioo (0 : ℝ) 1) := by
    have hmeas : AEMeasurable
        (fun u ↦ |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      fun_prop
    set C : ℝ := (2 * π + (|periodicQuantile ν α| + |periodicQuantile ν (1 + α)|)) ^ p
    refine Integrable.mono' (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hq₁ := periodicQuantile_mem_Icc_of_mem_Ioo μ hu.1 hu.2
    have hq₂_lo : periodicQuantile ν α ≤ shiftedPeriodicQuantile ν α u := by
      rw [shiftedPeriodicQuantile_eq]
      exact monotone_periodicQuantile ν (by linarith [hu.1])
    have hq₂_hi : shiftedPeriodicQuantile ν α u ≤ periodicQuantile ν (1 + α) := by
      rw [shiftedPeriodicQuantile_eq]
      exact monotone_periodicQuantile ν (by linarith [hu.2])
    have habs_q₂ : |shiftedPeriodicQuantile ν α u| ≤
        |periodicQuantile ν α| + |periodicQuantile ν (1 + α)| := by
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le (periodicQuantile ν α), le_abs_self (periodicQuantile ν (1 + α)),
          abs_nonneg (periodicQuantile ν α), abs_nonneg (periodicQuantile ν (1 + α))]
    have hdiff : |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ≤
        2 * π + (|periodicQuantile ν α| + |periodicQuantile ν (1 + α)|) := by
      calc |periodicQuantile μ u - shiftedPeriodicQuantile ν α u|
          ≤ |periodicQuantile μ u| + |shiftedPeriodicQuantile ν α u| := abs_sub _ _
        _ ≤ 2 * π + (|periodicQuantile ν α| + |periodicQuantile ν (1 + α)|) := by
          rw [abs_of_nonneg hq₁.1]
          linarith [hq₁.2]
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
  have hl_eq : (∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1,
        |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) := by
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal hint_bdd
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun u ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hw_le : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (∫ u in (0 : ℝ)..1,
        |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) := by
    calc TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p
        ≤ eLpNorm (fun u ↦ edist (f₁ u) (f₂ u)) (ENNReal.ofReal p)
            (volume.restrict (Ioo (0 : ℝ) 1)) ^ (ENNReal.ofReal p).toReal := by
          rw [ENNReal.toReal_ofReal hp0.le]
          exact ENNReal.rpow_le_rpow hbound hp0.le
      _ = ∫⁻ u in Ioo (0 : ℝ) 1, edist (f₁ u) (f₂ u) ^ p := by
          rw [TauCeti.eLpNorm_rpow_eq_lintegral (f := fun u ↦ edist (f₁ u) (f₂ u))
            hp_ne0 hp_ne_top (measurable_edist.comp (hf₁.prodMk hf₂)).aemeasurable,
            ENNReal.toReal_ofReal hp0.le]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p :=
          lintegral_mono fun u ↦ ENNReal.rpow_le_rpow (hdist_le u) hp0.le
      _ = ENNReal.ofReal (∫ u in (0 : ℝ)..1,
            |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) := hl_eq
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_le
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hreal
  exact hreal

/-! ### Circular translation invariance of `L^p` Wasserstein distance -/

/-- Translation by `a` on `AddCircle (2 * π)` preserves `TauCeti.wassersteinEDist p` for every
`p : ℝ≥0∞`. -/
theorem wassersteinEDist_map_add_right_addCircle (p : ℝ≥0∞)
    (μ ν : Measure (AddCircle (2 * π))) (a : AddCircle (2 * π)) :
    TauCeti.wassersteinEDist p (μ.map (· + a)) (ν.map (· + a)) =
      TauCeti.wassersteinEDist p μ ν :=
  TauCeti.wassersteinEDist_map_eq (MeasurableEquiv.addRight a).measurableEmbedding
    (Isometry.of_dist_eq fun x y ↦ dist_add_right x y a) μ ν

end Papers.arxiv_2510_18367
