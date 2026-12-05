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

public import Papers.arxiv_2512_11595.ForwardErgodic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Forward Natural Extension (`arXiv:2512.11595`)

Formalizes Proposition 2.1(3) of Niels Langeveld and David Ralston, *On a tree of rational functions
related to continued fractions* (`arXiv:2512.11595v1`), proved under standard Lean axioms. The
bilateral extension isomorphism and ergodicity for `x ≥ 1` are established in
`Papers.arxiv_2512_11595.ForwardNaturalExtensionIsomorphism`.

## Main declarations

* `ForwardNatExtSpace`, `natExtDensity`, `natExtPlanarMeasure`, `natExtMeasure`: The planar
  carrier `[0, 1) × [0, 1]` and invariant probability measure `ρ_x` with density
  `(1 / log ((x + 1) / x)) * (x / (x + t * y)^2)`.
* `isProbabilityMeasure_natExtMeasure`, `map_fst_natExtMeasure_eq_genGaussMeasure`,
  `map_snd_natExtMeasure_eq_genGaussMeasure`: Normalization and marginal projections onto
  `GenContFract.genGaussMeasure x`.
* `natExtD1`, `forwardNatExtMap`, `backwardNatExtMap`, `measurePreserving_forwardNatExtMap`,
  `measurePreserving_backwardNatExtMap`: Forward and backward natural extension maps `𝒯_x`, `𝒮_x`,
  measure preservation, and almost-everywhere mutual inverse identities.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Planar carrier, density, probability measure, and marginals -/

/-- Canonical Borel subtype carrier `[0, 1) × [0, 1]` for the 2D natural extension. -/
abbrev ForwardNatExtSpace : Type :=
  ↑(Set.Ico (0 : ℝ) 1) × ↑(Set.Icc (0 : ℝ) 1)

private def natExtCoe (p : ForwardNatExtSpace) : ℝ × ℝ :=
  (p.1.1, p.2.1)

private lemma measurableEmbedding_natExtCoe :
    MeasurableEmbedding natExtCoe := by
  change MeasurableEmbedding
    (Prod.map (Subtype.val : ↑(Ico (0 : ℝ) 1) → ℝ) (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ))
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ico).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)

private lemma range_natExtCoe :
    Set.range natExtCoe = Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨t, y⟩
  simp [natExtCoe]

/-- Planar invariant density `(1 / log ((x + 1) / x)) * (x / (x + t * y)^2)` on
`[0, 1) × [0, 1]`. -/
noncomputable def natExtDensity (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  GenContFract.genGaussNormConst x * (x / (x + p.1 * p.2) ^ 2)

theorem natExtDensity_def (x : ℝ) :
    natExtDensity x = fun p ↦ GenContFract.genGaussNormConst x * (x / (x + p.1 * p.2) ^ 2) := by
  rfl

@[simp]
theorem natExtDensity_apply (x : ℝ) (p : ℝ × ℝ) :
    natExtDensity x p = GenContFract.genGaussNormConst x * (x / (x + p.1 * p.2) ^ 2) := by
  rfl

/-- Explicit logarithmic formula
`natExtDensity x p = (1 / log ((x + 1) / x)) * (x / (x + t * y)^2)`. -/
theorem natExtDensity_eq (x : ℝ) (p : ℝ × ℝ) :
    natExtDensity x p = (1 / Real.log ((x + 1) / x)) * (x / (x + p.1 * p.2) ^ 2) := by
  rw [natExtDensity_apply, GenContFract.genGaussNormConst_def, one_div]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have h1 : 1 + x⁻¹ = (x + 1) / x := by
      field_simp [hx0]
    rw [h1, ← one_div]

private lemma natExtDensity_swap (x t y : ℝ) :
    natExtDensity x (t, y) = natExtDensity x (y, t) := by
  simp only [natExtDensity_apply, mul_comm t y]

private lemma natExtDensity_nonneg {x : ℝ} (hx : 0 < x) (p : ℝ × ℝ) :
    0 ≤ natExtDensity x p := by
  rw [natExtDensity_apply]
  exact mul_nonneg (GenContFract.genGaussNormConst_nonneg hx.le)
    (div_nonneg hx.le (sq_nonneg _))

private lemma measurable_natExtDensity (x : ℝ) : Measurable (natExtDensity x) := by
  have heq : natExtDensity x =
      fun p : ℝ × ℝ ↦ GenContFract.genGaussNormConst x * (x / (x + p.1 * p.2) ^ 2) :=
    natExtDensity_def x
  rw [heq]
  exact measurable_const.mul
    (measurable_const.div ((measurable_const.add (measurable_fst.mul measurable_snd)).pow_const 2))

/-- Planar Borel measure on `ℝ × ℝ` supported on `[0, 1) × [0, 1]` with density
`natExtDensity x`. -/
noncomputable def natExtPlanarMeasure (x : ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).withDensity
    (fun p ↦ ENNReal.ofReal (natExtDensity x p))

theorem natExtPlanarMeasure_def (x : ℝ) :
    natExtPlanarMeasure x =
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))).withDensity
        (fun p ↦ ENNReal.ofReal (natExtDensity x p)) := by
  rfl

@[simp]
theorem natExtPlanarMeasure_apply (x : ℝ) (S : Set (ℝ × ℝ)) :
    natExtPlanarMeasure x S =
      (((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))).withDensity
        (fun p ↦ ENNReal.ofReal (natExtDensity x p))) S := by
  rfl

/-- Natural extension Borel measure `ρ_x` on `ForwardNatExtSpace`. -/
noncomputable def natExtMeasure (x : ℝ) : Measure ForwardNatExtSpace :=
  (natExtPlanarMeasure x).comap (fun p : ForwardNatExtSpace ↦ (p.1.1, p.2.1))

theorem natExtMeasure_def (x : ℝ) :
    natExtMeasure x =
      (natExtPlanarMeasure x).comap (fun p : ForwardNatExtSpace ↦ (p.1.1, p.2.1)) := by
  rfl

@[simp]
theorem natExtMeasure_apply (x : ℝ) (S : Set ForwardNatExtSpace) :
    natExtMeasure x S =
      (natExtPlanarMeasure x).comap (fun p : ForwardNatExtSpace ↦ (p.1.1, p.2.1)) S := by
  rfl

private lemma volume_restrict_Ico_eq_Icc :
    volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set ?_
  have hnull : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact Real.volume_singleton
  filter_upwards [hnull] with t ht
  simp only [mem_compl_iff, mem_singleton_iff] at ht
  simp only [mem_Ico, mem_Icc]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 ht⟩⟩

private lemma map_natExtCoe_natExtMeasure (x : ℝ) :
    (natExtMeasure x).map natExtCoe = natExtPlanarMeasure x := by
  ext B hB
  rw [Measure.map_apply measurableEmbedding_natExtCoe.measurable hB,
    natExtMeasure_apply]
  change (natExtPlanarMeasure x).comap natExtCoe (natExtCoe ⁻¹' B) = natExtPlanarMeasure x B
  rw [measurableEmbedding_natExtCoe.comap_apply,
    Set.image_preimage_eq_inter_range, range_natExtCoe,
    natExtPlanarMeasure_def, Measure.prod_restrict,
    withDensity_apply _ (hB.inter (measurableSet_Ico.prod measurableSet_Icc)),
    withDensity_apply _ hB,
    Measure.restrict_restrict (hB.inter (measurableSet_Ico.prod measurableSet_Icc)),
    Measure.restrict_restrict hB]
  congr 2
  ext p
  simp only [mem_inter_iff]
  tauto

private lemma integral_natExtDensity_Icc {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ∫ y in Icc (0 : ℝ) 1, natExtDensity x (t, y) = GenContFract.genGaussDensity x t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · have hconst : ∀ y : ℝ, natExtDensity x (0, y) = GenContFract.genGaussDensity x 0 := by
      intro y
      rw [natExtDensity_apply, GenContFract.genGaussDensity_def]
      simp only [zero_mul, add_zero]
      field_simp [hx.ne']
    simp_rw [hconst]
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    simp [measureReal_def]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let c : ℝ := GenContFract.genGaussNormConst x
    let F : ℝ → ℝ := fun y ↦ -c * x / (t * (x + t * y))
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (natExtDensity x (t, y)) y := by
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      have hden_pos : 0 < t * (x + t * y) := mul_pos ht0 (by nlinarith [hy.1])
      have hinner : HasDerivAt (fun z : ℝ ↦ t * (x + t * z)) (t * t) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ x + t * z) t y := by
          simpa using ((hasDerivAt_id y).const_mul t).const_add x
        simpa using h1.const_mul t
      have hinv := hinner.inv hden_pos.ne'
      have hmul := hinv.const_mul (-c * x)
      convert hmul using 1
      · funext z
        simp only [F, Pi.inv_apply, div_eq_mul_inv]
      · rw [natExtDensity_apply]
        have hxt : x + t * y ≠ 0 := by nlinarith [hy.1]
        dsimp only [c]
        field_simp [ht0.ne', hxt]
    have hint : IntervalIntegrable (fun y ↦ natExtDensity x (t, y)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine continuousOn_const.mul (continuousOn_const.div ?_ fun y hy ↦ ?_)
      · exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      · have hpos : 0 < x + t * y := by nlinarith [hy.1]
        exact pow_ne_zero 2 hpos.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F, c]
    rw [GenContFract.genGaussDensity_def]
    have hxt1 : x + t * 1 ≠ 0 := by linarith
    have hxt0 : x + t * 0 ≠ 0 := by linarith
    have hxt : x + t ≠ 0 := by linarith
    field_simp [ht0.ne', hx.ne', hxt1, hxt0, hxt]
    ring

private lemma lintegral_natExtDensity_Icc {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (natExtDensity x (t, y)) =
      ENNReal.ofReal (GenContFract.genGaussDensity x t) := by
  have hint : IntegrableOn (fun y : ℝ ↦ natExtDensity x (t, y)) (Icc 0 1) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun y hy ↦ ?_)
    · exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
    · have hpos : 0 < x + t * y := by nlinarith [hy.1]
      exact pow_ne_zero 2 hpos.ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun y : ℝ ↦ natExtDensity x (t, y)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ natExtDensity_nonneg hx _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_natExtDensity_Icc hx ht]

private lemma map_fst_natExtPlanarMeasure {x : ℝ} (hx : 0 < x) :
    (natExtPlanarMeasure x).map Prod.fst = GenContFract.genGaussMeasure x := by
  ext A hA
  have hfin1 : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [Measure.map_apply measurable_fst hA, natExtPlanarMeasure_def,
    withDensity_apply _ (measurable_fst hA)]
  have hind : ∫⁻ p in Prod.fst ⁻¹' A, ENNReal.ofReal (natExtDensity x p)
      ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫⁻ p, (Prod.fst ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) p
      ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (lintegral_indicator (measurable_fst hA) _).symm
  rw [hind]
  have hmeas_ind : Measurable
      ((Prod.fst ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p))) :=
    (ENNReal.measurable_ofReal.comp (measurable_natExtDensity x)).indicator (measurable_fst hA)
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ y in Icc (0 : ℝ) 1,
        (Prod.fst ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
      A.indicator (fun t ↦ ENNReal.ofReal (GenContFract.genGaussDensity x t)) t := by
    intro t ht
    by_cases htA : t ∈ A
    · have heq : (fun y : ℝ ↦ (Prod.fst ⁻¹' A).indicator
          (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
          fun y ↦ ENNReal.ofReal (natExtDensity x (t, y)) := by
        ext y
        simp [htA]
      rw [heq, lintegral_natExtDensity_Icc hx ht, indicator_of_mem htA]
    · have heq : (fun y : ℝ ↦ (Prod.fst ⁻¹' A).indicator
          (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) = fun _ ↦ 0 := by
        ext y
        simp [htA]
      rw [heq, lintegral_zero, indicator_of_notMem htA]
  rw [volume_restrict_Ico_eq_Icc]
  have hcongr : ∫⁻ t in Icc (0 : ℝ) 1,
      (∫⁻ y in Icc (0 : ℝ) 1,
        (Prod.fst ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
      ∫⁻ t in Icc (0 : ℝ) 1,
        A.indicator (fun t ↦ ENNReal.ofReal (GenContFract.genGaussDensity x t)) t := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ hinner t ht.1
  rw [hcongr, lintegral_indicator hA, Measure.restrict_restrict hA,
    GenContFract.genGaussMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]

private lemma map_snd_natExtPlanarMeasure {x : ℝ} (hx : 0 < x) :
    (natExtPlanarMeasure x).map Prod.snd = GenContFract.genGaussMeasure x := by
  ext A hA
  have hfin1 : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [Measure.map_apply measurable_snd hA, natExtPlanarMeasure_def,
    withDensity_apply _ (measurable_snd hA)]
  have hind : ∫⁻ p in Prod.snd ⁻¹' A, ENNReal.ofReal (natExtDensity x p)
      ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫⁻ p, (Prod.snd ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) p
      ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (lintegral_indicator (measurable_snd hA) _).symm
  rw [hind]
  have hmeas_ind : Measurable
      ((Prod.snd ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p))) :=
    (ENNReal.measurable_ofReal.comp (measurable_natExtDensity x)).indicator (measurable_snd hA)
  rw [lintegral_prod_symm _ hmeas_ind.aemeasurable, volume_restrict_Ico_eq_Icc]
  have hinner : ∀ y : ℝ, 0 ≤ y →
      (∫⁻ t in Icc (0 : ℝ) 1,
        (Prod.snd ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
      A.indicator (fun y ↦ ENNReal.ofReal (GenContFract.genGaussDensity x y)) y := by
    intro y hy
    by_cases hyA : y ∈ A
    · have heq : (fun t : ℝ ↦ (Prod.snd ⁻¹' A).indicator
          (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
          fun t ↦ ENNReal.ofReal (natExtDensity x (y, t)) := by
        ext t
        rw [indicator_of_mem (show (t, y) ∈ Prod.snd ⁻¹' A from hyA), natExtDensity_swap]
      rw [heq, lintegral_natExtDensity_Icc hx hy, indicator_of_mem hyA]
    · have heq : (fun t : ℝ ↦ (Prod.snd ⁻¹' A).indicator
          (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) = fun _ ↦ 0 := by
        ext t
        simp [hyA]
      rw [heq, lintegral_zero, indicator_of_notMem hyA]
  have hcongr : ∫⁻ y in Icc (0 : ℝ) 1,
      (∫⁻ t in Icc (0 : ℝ) 1,
        (Prod.snd ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (natExtDensity x p)) (t, y)) =
      ∫⁻ y in Icc (0 : ℝ) 1,
        A.indicator (fun y ↦ ENNReal.ofReal (GenContFract.genGaussDensity x y)) y := by
    refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ hinner y hy.1
  rw [hcongr, lintegral_indicator hA, Measure.restrict_restrict hA,
    GenContFract.genGaussMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- The first coordinate projection of `natExtMeasure x` equals
`GenContFract.genGaussMeasure x`. -/
theorem map_fst_natExtMeasure_eq_genGaussMeasure {x : ℝ} (hx : 0 < x) :
    (natExtMeasure x).map (fun p : ForwardNatExtSpace ↦ p.1.1) =
      GenContFract.genGaussMeasure x := by
  have hcomp : (fun p : ForwardNatExtSpace ↦ p.1.1) = Prod.fst ∘ natExtCoe := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurableEmbedding_natExtCoe.measurable,
    map_natExtCoe_natExtMeasure, map_fst_natExtPlanarMeasure hx]

/-- The second coordinate projection of `natExtMeasure x` equals
`GenContFract.genGaussMeasure x`. -/
theorem map_snd_natExtMeasure_eq_genGaussMeasure {x : ℝ} (hx : 0 < x) :
    (natExtMeasure x).map (fun p : ForwardNatExtSpace ↦ p.2.1) =
      GenContFract.genGaussMeasure x := by
  have hcomp : (fun p : ForwardNatExtSpace ↦ p.2.1) = Prod.snd ∘ natExtCoe := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurableEmbedding_natExtCoe.measurable,
    map_natExtCoe_natExtMeasure, map_snd_natExtPlanarMeasure hx]

/-- For every `x > 0`, `natExtMeasure x` is a probability measure on `ForwardNatExtSpace`. -/
theorem isProbabilityMeasure_natExtMeasure {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (natExtMeasure x) := by
  refine ⟨?_⟩
  have hprob := GenContFract.isProbabilityMeasure_genGaussMeasure hx
  have hmap := map_fst_natExtMeasure_eq_genGaussMeasure hx
  have huniv := congrArg (fun μ : Measure ℝ ↦ μ univ) hmap
  have hmeas : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_fst.comp measurableEmbedding_natExtCoe.measurable
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, hprob.measure_univ] at huniv
  exact huniv

/-! ### 2. Forward and backward natural extension maps and measure preservation -/

/-- Auxiliary denominator term `d₁(t) = x + a₁(t) - 1`. -/
noncomputable def natExtD1 (x t : ℝ) : ℝ :=
  x + (forwardDigit x t : ℝ) - 1

theorem natExtD1_def (x t : ℝ) :
    natExtD1 x t = x + (forwardDigit x t : ℝ) - 1 := by
  rfl

@[simp]
theorem natExtD1_apply (x t : ℝ) :
    natExtD1 x t = x + (forwardDigit x t : ℝ) - 1 := by
  rfl

private lemma measurable_natExtD1 (x : ℝ) : Measurable (natExtD1 x) := by
  have heq : natExtD1 x = fun t : ℝ ↦ x + (forwardDigit x t : ℝ) - 1 := funext (natExtD1_def x)
  rw [heq]
  exact (measurable_const.add (measurable_from_top.comp (measurable_forwardDigit x))).sub
    measurable_const

private lemma natExtD1_ge_of_ne_zero {x t : ℝ} (ht0 : 0 < t) :
    x ≤ natExtD1 x t := by
  rw [natExtD1_apply]
  have h1 : (1 : ℝ) ≤ (forwardDigit x t : ℝ) := by exact_mod_cast forwardDigit_pos ht0
  linarith

/-- For `x > 0` and `p.1.1 ≠ 0`, `x / (d₁(p.1.1) + p.2.1)` lies in `[0, 1]`. -/
theorem forwardNatExtMap_snd_mem_Icc {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p.1.1 ≠ 0) :
    x / (natExtD1 x p.1.1 + p.2.1) ∈ Icc (0 : ℝ) 1 := by
  have ht0 : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm hp)
  have hd : x ≤ natExtD1 x p.1.1 := natExtD1_ge_of_ne_zero ht0
  have hden_pos : 0 < natExtD1 x p.1.1 + p.2.1 := by linarith [p.2.2.1]
  refine ⟨div_nonneg hx.le hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
  linarith [p.2.2.1]

/-- Forward natural extension transformation `𝒯_x(t, y) = (T_x(t), x / (d₁(t) + y))`. -/
noncomputable def forwardNatExtMap (x : ℝ) (p : ForwardNatExtSpace) : ForwardNatExtSpace :=
  if h : 0 < x ∧ p.1.1 ≠ 0 then
    (⟨forwardGaussMap x p.1.1, forwardGaussMap_mem_Ico x p.1.1⟩,
      ⟨x / (natExtD1 x p.1.1 + p.2.1), forwardNatExtMap_snd_mem_Icc h.1 h.2⟩)
  else
    (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)

theorem forwardNatExtMap_def (x : ℝ) :
    forwardNatExtMap x = fun p ↦
      if h : 0 < x ∧ p.1.1 ≠ 0 then
        (⟨forwardGaussMap x p.1.1, forwardGaussMap_mem_Ico x p.1.1⟩,
          ⟨x / (natExtD1 x p.1.1 + p.2.1), forwardNatExtMap_snd_mem_Icc h.1 h.2⟩)
      else
        (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  rfl

@[simp]
theorem forwardNatExtMap_apply (x : ℝ) (p : ForwardNatExtSpace) :
    forwardNatExtMap x p =
      if h : 0 < x ∧ p.1.1 ≠ 0 then
        (⟨forwardGaussMap x p.1.1, forwardGaussMap_mem_Ico x p.1.1⟩,
          ⟨x / (natExtD1 x p.1.1 + p.2.1), forwardNatExtMap_snd_mem_Icc h.1 h.2⟩)
      else
        (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  rfl

/-- Backward natural extension transformation `𝒮_x(t, y) = (x / (d₁(y) + t), T_x(y))`. -/
noncomputable def backwardNatExtMap (x : ℝ) (p : ForwardNatExtSpace) : ForwardNatExtSpace :=
  if h : 0 < x ∧ p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1 then
    (⟨x / (natExtD1 x p.2.1 + p.1.1),
      ⟨(div_pos h.1 (lt_trans h.1 h.2.2)).le, (div_lt_one (lt_trans h.1 h.2.2)).mpr h.2.2⟩⟩,
     ⟨forwardGaussMap x p.2.1, Ico_subset_Icc_self (forwardGaussMap_mem_Ico x p.2.1)⟩)
  else
    (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)

theorem backwardNatExtMap_def (x : ℝ) :
    backwardNatExtMap x = fun p ↦
      if h : 0 < x ∧ p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1 then
        (⟨x / (natExtD1 x p.2.1 + p.1.1),
          ⟨(div_pos h.1 (lt_trans h.1 h.2.2)).le, (div_lt_one (lt_trans h.1 h.2.2)).mpr h.2.2⟩⟩,
         ⟨forwardGaussMap x p.2.1, Ico_subset_Icc_self (forwardGaussMap_mem_Ico x p.2.1)⟩)
      else
        (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  rfl

@[simp]
theorem backwardNatExtMap_apply (x : ℝ) (p : ForwardNatExtSpace) :
    backwardNatExtMap x p =
      if h : 0 < x ∧ p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1 then
        (⟨x / (natExtD1 x p.2.1 + p.1.1),
          ⟨(div_pos h.1 (lt_trans h.1 h.2.2)).le, (div_lt_one (lt_trans h.1 h.2.2)).mpr h.2.2⟩⟩,
         ⟨forwardGaussMap x p.2.1, Ico_subset_Icc_self (forwardGaussMap_mem_Ico x p.2.1)⟩)
      else
        (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  rfl

theorem measurable_forwardNatExtMap (x : ℝ) : Measurable (forwardNatExtMap x) := by
  rw [← measurableEmbedding_natExtCoe.measurable_comp_iff]
  have hcoe1 : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_fst.comp measurableEmbedding_natExtCoe.measurable
  have hcoe2 : Measurable (fun p : ForwardNatExtSpace ↦ p.2.1) :=
    measurable_snd.comp measurableEmbedding_natExtCoe.measurable
  by_cases hx : 0 < x
  · have hset : MeasurableSet {p : ForwardNatExtSpace | p.1.1 ≠ 0} :=
      (hcoe1 (measurableSet_singleton 0)).compl
    have heq : natExtCoe ∘ forwardNatExtMap x =
        fun p ↦ if p.1.1 ≠ 0 then
          (forwardGaussMap x p.1.1, x / (natExtD1 x p.1.1 + p.2.1))
        else (0, 0) := by
      ext p <;> simp only [Function.comp_apply, natExtCoe, forwardNatExtMap_apply, hx, true_and]
      · split_ifs with hp <;> simp [hp]
      · split_ifs with hp <;> simp
    rw [heq]
    refine Measurable.ite hset ?_ measurable_const
    exact ((measurable_forwardGaussMap x).comp hcoe1).prodMk
      (measurable_const.div (((measurable_natExtD1 x).comp hcoe1).add hcoe2))
  · have heq : natExtCoe ∘ forwardNatExtMap x = fun _ ↦ ((0 : ℝ), (0 : ℝ)) := by
      ext p <;> simp [natExtCoe, hx]
    rw [heq]
    exact measurable_const

theorem measurable_backwardNatExtMap (x : ℝ) : Measurable (backwardNatExtMap x) := by
  rw [← measurableEmbedding_natExtCoe.measurable_comp_iff]
  have hcoe1 : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_fst.comp measurableEmbedding_natExtCoe.measurable
  have hcoe2 : Measurable (fun p : ForwardNatExtSpace ↦ p.2.1) :=
    measurable_snd.comp measurableEmbedding_natExtCoe.measurable
  by_cases hx : 0 < x
  · have hset : MeasurableSet
        {p : ForwardNatExtSpace | p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1} := by
      have h1 : MeasurableSet ((fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' {0})ᶜ :=
        (hcoe2 (measurableSet_singleton 0)).compl
      have hlt : Measurable (fun p : ForwardNatExtSpace ↦ natExtD1 x p.2.1 + p.1.1) :=
        ((measurable_natExtD1 x).comp hcoe2).add hcoe1
      have heq : {p : ForwardNatExtSpace | p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1} =
          ((fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' {0})ᶜ ∩
            (fun p : ForwardNatExtSpace ↦ natExtD1 x p.2.1 + p.1.1) ⁻¹' Ioi x := by
        ext p
        simp
      rw [heq]
      exact h1.inter (hlt measurableSet_Ioi)
    have heq : natExtCoe ∘ backwardNatExtMap x =
        fun p ↦ if p.2.1 ≠ 0 ∧ x < natExtD1 x p.2.1 + p.1.1 then
          (x / (natExtD1 x p.2.1 + p.1.1), forwardGaussMap x p.2.1)
        else (0, 0) := by
      ext p <;> simp only [Function.comp_apply, natExtCoe, backwardNatExtMap_apply, hx, true_and]
      · split_ifs with hp <;> simp
      · split_ifs with hp <;> simp [hp]
    rw [heq]
    refine Measurable.ite hset ?_ measurable_const
    exact (measurable_const.div (((measurable_natExtD1 x).comp hcoe2).add hcoe1)).prodMk
      ((measurable_forwardGaussMap x).comp hcoe2)
  · have heq : natExtCoe ∘ backwardNatExtMap x = fun _ ↦ ((0 : ℝ), (0 : ℝ)) := by
      ext p <;> simp [natExtCoe, hx]
    rw [heq]
    exact measurable_const

private noncomputable def branchFwd (x : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  x / t - x - (j : ℝ)

private noncomputable def branchIoo (x : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))

private noncomputable def rectU (x : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  branchIoo x j ×ˢ Ioo (0 : ℝ) 1

private noncomputable def rectV (x : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ branchIoo x j

private lemma branchIoo_subset_Ioc {x : ℝ} (hx : 0 < x) (j : ℕ) :
    branchIoo x j ⊆ Ioc 0 1 := by
  intro t ht
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  refine ⟨lt_trans (div_pos hx hd1) ht.1, ht.2.le.trans ?_⟩
  rw [div_le_one hd0]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma branchIoo_subset_Ioo {x : ℝ} (hx : 0 < x) (j : ℕ) :
    branchIoo x j ⊆ Ioo 0 1 := by
  intro t ht
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  refine ⟨lt_trans (div_pos hx hd1) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  rw [div_le_one hd0]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma rectU_subset_dom {x : ℝ} (hx : 0 < x) (j : ℕ) :
    rectU x j ⊆ Ico 0 1 ×ˢ Icc 0 1 :=
  prod_mono ((branchIoo_subset_Ioo hx j).trans Ioo_subset_Ico_self) Ioo_subset_Icc_self

private lemma rectV_subset_dom {x : ℝ} (hx : 0 < x) (j : ℕ) :
    rectV x j ⊆ Ico 0 1 ×ˢ Icc 0 1 :=
  prod_mono Ioo_subset_Ico_self ((branchIoo_subset_Ioo hx j).trans Ioo_subset_Icc_self)

private lemma mem_Ioo_of_branchFwd {x : ℝ} (hx : 0 < x) {j : ℕ} {t : ℝ} (ht : t ∈ branchIoo x j) :
    branchFwd x j t ∈ Ioo (0 : ℝ) 1 := by
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (div_pos hx hd1) ht.1
  have h1 : t * (x + (j : ℝ)) < x := (lt_div_iff₀ hd0).mp ht.2
  have h2 : x < t * (x + (j : ℝ) + 1) := (div_lt_iff₀ hd1).mp ht.1
  have hd1' : x + (j : ℝ) < x / t := (lt_div_iff₀ ht0).mpr (by linarith)
  have hd2' : x / t < x + (j : ℝ) + 1 := (div_lt_iff₀ ht0).mpr (by linarith)
  exact ⟨by dsimp [branchFwd]; linarith, by dsimp [branchFwd]; linarith⟩

private lemma forwardBranch_branchFwd {x : ℝ} (hx : 0 < x) {j : ℕ} {t : ℝ}
    (ht : t ∈ branchIoo x j) :
    forwardBranch x j (branchFwd x j t) = t := by
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (div_pos hx hd1) ht.1
  rw [forwardBranch_apply, branchFwd]
  have hden : x + (j : ℝ) + (x / t - x - (j : ℝ)) = x / t := by ring
  rw [hden, div_div_cancel₀ hx.ne']

private lemma branchFwd_forwardBranch {x : ℝ} (hx : 0 < x) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    branchFwd x j (forwardBranch x j u) = u := by
  rw [branchFwd, forwardBranch_apply]
  have hden : x + (j : ℝ) + u ≠ 0 := by positivity
  field_simp [hx.ne', hden]
  ring

private lemma hasDerivAt_branchFwd (x : ℝ) (j : ℕ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (branchFwd x j) (-x / v ^ 2) v := by
  have hinv := (hasDerivAt_id v).inv hv
  have h1 := ((hinv.const_mul x).sub_const x).sub_const (j : ℝ)
  convert h1 using 1
  · funext z
    simp [branchFwd, div_eq_mul_inv]
  · simp only [id_eq]
    ring

private lemma injOn_branchFwd {x : ℝ} (hx : 0 < x) (j : ℕ) :
    InjOn (branchFwd x j) (branchIoo x j) := by
  intro v₁ hv₁ v₂ hv₂ h
  have hv1 : 0 < v₁ := (branchIoo_subset_Ioo hx j hv₁).1
  have hv2 : 0 < v₂ := (branchIoo_subset_Ioo hx j hv₂).1
  dsimp [branchFwd] at h
  have hdiv : x / v₁ = x / v₂ := by linarith
  have h1 := congrArg (· * (v₁ * v₂)) hdiv
  field_simp [hx.ne', hv1.ne', hv2.ne'] at h1
  exact h1.symm

private lemma natExtCoe_forwardNatExtMap_of_mem_rectU {x : ℝ} (hx : 0 < x) {j : ℕ}
    {p : ForwardNatExtSpace} (hp : natExtCoe p ∈ rectU x j) :
    natExtCoe (forwardNatExtMap x p) =
      (branchFwd x j p.1.1, forwardBranch x j p.2.1) := by
  have htIoc : p.1.1 ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) :=
    Ioo_subset_Ioc_self hp.1
  have ht0 : p.1.1 ≠ 0 := (branchIoo_subset_Ioo hx j hp.1).1.ne'
  have hdig : forwardDigit x p.1.1 = j + 1 :=
    (forwardDigit_eq_add_one_iff_mem_Ioc hx (branchIoo_subset_Ioc hx j hp.1) j).mpr htIoc
  have hd1 : natExtD1 x p.1.1 = x + (j : ℝ) := by
    rw [natExtD1_apply, hdig]
    push_cast
    ring
  have hgauss : forwardGaussMap x p.1.1 = branchFwd x j p.1.1 :=
    forwardGaussMap_eq_sub_on_Ioc hx htIoc
  apply Prod.ext
  · dsimp only [natExtCoe]
    rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, ht0⟩]
    exact hgauss
  · dsimp only [natExtCoe]
    rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, ht0⟩]
    dsimp only
    rw [hd1, forwardBranch_apply]

private lemma natExtCoe_backwardNatExtMap_of_mem_rectV {x : ℝ} (hx : 0 < x) {j : ℕ}
    {p : ForwardNatExtSpace} (hp : natExtCoe p ∈ rectV x j) :
    natExtCoe (backwardNatExtMap x p) =
      (forwardBranch x j p.1.1, branchFwd x j p.2.1) := by
  have hyIoc : p.2.1 ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) :=
    Ioo_subset_Ioc_self hp.2
  have hy0 : p.2.1 ≠ 0 := (branchIoo_subset_Ioo hx j hp.2).1.ne'
  have hdig : forwardDigit x p.2.1 = j + 1 :=
    (forwardDigit_eq_add_one_iff_mem_Ioc hx (branchIoo_subset_Ioc hx j hp.2) j).mpr hyIoc
  have hd1 : natExtD1 x p.2.1 = x + (j : ℝ) := by
    rw [natExtD1_apply, hdig]
    push_cast
    ring
  have hlt : x < natExtD1 x p.2.1 + p.1.1 := by
    have hp1 : 0 < p.1.1 := hp.1.1
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    rw [hd1]
    linarith
  have hgauss : forwardGaussMap x p.2.1 = branchFwd x j p.2.1 :=
    forwardGaussMap_eq_sub_on_Ioc hx hyIoc
  apply Prod.ext
  · dsimp only [natExtCoe]
    rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hy0, hlt⟩]
    dsimp only
    rw [hd1, forwardBranch_apply]
  · dsimp only [natExtCoe]
    rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hy0, hlt⟩]
    exact hgauss

private lemma jac_cancel_natExtDensity {x : ℝ} (hx : 0 < x) (j : ℕ) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ branchIoo x j) :
    ENNReal.ofReal |(-x / (x + (j : ℝ) + u) ^ 2)| *
        (ENNReal.ofReal |(-x / v ^ 2)| *
          ENNReal.ofReal (natExtDensity x (forwardBranch x j u, branchFwd x j v))) =
      ENNReal.ofReal (natExtDensity x (u, v)) := by
  have hv0 : 0 < v := (branchIoo_subset_Ioo hx j hv).1
  have hden1 : 0 < x + (j : ℝ) + u := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) j]
  have hden2 : 0 < v ^ 2 := sq_pos_of_pos hv0
  have ha1 : |(-x / (x + (j : ℝ) + u) ^ 2)| = x / (x + (j : ℝ) + u) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hx, abs_of_pos (sq_pos_of_pos hden1)]
  have ha2 : |(-x / v ^ 2)| = x / v ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hx, abs_of_pos hden2]
  rw [ha1, ha2, ← ENNReal.ofReal_mul (div_nonneg hx.le hden2.le),
    ← ENNReal.ofReal_mul (div_nonneg hx.le (sq_pos_of_pos hden1).le)]
  congr 1
  rw [natExtDensity_apply, natExtDensity_apply, forwardBranch_apply, branchFwd]
  have hxy : x + (x / (x + (j : ℝ) + u)) * (x / v - x - (j : ℝ)) =
      x * (x + u * v) / (v * (x + (j : ℝ) + u)) := by
    field_simp [hv0.ne', hden1.ne']
    ring
  have huv_pos : 0 < x + u * v := by nlinarith [hu.1]
  rw [hxy]
  field_simp [hx.ne', hv0.ne', hden1.ne', huv_pos.ne']

private lemma natExtPlanarMeasure_jacobian_step {x : ℝ} (hx : 0 < x) (j : ℕ)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEV : E ⊆ rectV x j) :
    natExtPlanarMeasure x
        {p : ℝ × ℝ | p ∈ rectU x j ∧ (branchFwd x j p.1, forwardBranch x j p.2) ∈ E} =
      natExtPlanarMeasure x E := by
  classical
  let F : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ rectU x j ∧ (branchFwd x j p.1, forwardBranch x j p.2) ∈ E}
  have hbranchFwd_meas : Measurable (branchFwd x j) :=
    ((measurable_const.div measurable_id).sub measurable_const).sub measurable_const
  have hU_meas : MeasurableSet (rectU x j) := measurableSet_Ioo.prod measurableSet_Ioo
  have hV_meas : MeasurableSet (rectV x j) := measurableSet_Ioo.prod measurableSet_Ioo
  have hF_meas : MeasurableSet F :=
    hU_meas.inter ((hbranchFwd_meas.comp measurable_fst).prodMk
      ((measurable_forwardBranch x j).comp measurable_snd) hE)
  have hFU : F ⊆ rectU x j := fun _ hp ↦ hp.1
  have hF_dom : F ⊆ Ico 0 1 ×ˢ Icc 0 1 := hFU.trans (rectU_subset_dom hx j)
  have hE_dom : E ⊆ Ico 0 1 ×ˢ Icc 0 1 := hEV.trans (rectV_subset_dom hx j)
  have hLHS : natExtPlanarMeasure x F =
      ∫⁻ p, F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) p ∂(volume.prod volume) := by
    rw [natExtPlanarMeasure_def, Measure.prod_restrict, withDensity_apply _ hF_meas,
      Measure.restrict_restrict hF_meas, inter_eq_left.mpr hF_dom, lintegral_indicator hF_meas]
  have hRHS : natExtPlanarMeasure x E =
      ∫⁻ p, E.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) p ∂(volume.prod volume) := by
    rw [natExtPlanarMeasure_def, Measure.prod_restrict, withDensity_apply _ hE,
      Measure.restrict_restrict hE, inter_eq_left.mpr hE_dom, lintegral_indicator hE]
  rw [hLHS, hRHS]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ branchIoo x j ∧ (branchFwd x j p.1, p.2) ∈ E then
      ENNReal.ofReal |(-x / p.2 ^ 2)| *
        ENNReal.ofReal (natExtDensity x (p.1, branchFwd x j p.2))
    else 0
  have hK_set : MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ branchIoo x j ∧ (branchFwd x j p.1, p.2) ∈ E} :=
    (measurable_fst measurableSet_Ioo).inter
      (((hbranchFwd_meas.comp measurable_fst).prodMk measurable_snd) hE)
  have hK_meas : Measurable K := by
    refine Measurable.ite hK_set ?_ measurable_const
    refine (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (measurable_const.div (measurable_snd.pow_const 2)))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_natExtDensity x).comp
        (measurable_fst.prodMk (hbranchFwd_meas.comp measurable_snd)))
  have hF_ind_meas : Measurable
      (F.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (natExtDensity x q)) :=
    (ENNReal.measurable_ofReal.comp (measurable_natExtDensity x)).indicator hF_meas
  have hE_ind_meas : Measurable
      (E.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (natExtDensity x q)) :=
    (ENNReal.measurable_ofReal.comp (measurable_natExtDensity x)).indicator hE
  have hstep1 : (∫⁻ t, ∫⁻ y, F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (t, y)) =
      ∫⁻ t, ∫⁻ v, K (t, v) := by
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ branchIoo x j
    · let S : Set ℝ := {v : ℝ | (branchFwd x j t, v) ∈ E}
      have hS_meas : MeasurableSet S := (measurable_const.prodMk measurable_id) hE
      have hS_sub : S ⊆ branchIoo x j := fun v hv ↦ (hEV hv).2
      have hIm : (fun y : ℝ ↦ F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (t, y)) =
          (branchFwd x j '' S).indicator (fun y ↦ ENNReal.ofReal (natExtDensity x (t, y))) := by
        ext y
        by_cases hy : y ∈ branchFwd x j '' S
        · rcases hy with ⟨v, hvS, rfl⟩
          have hvI : v ∈ branchIoo x j := hS_sub hvS
          have hmem : (t, branchFwd x j v) ∈ F := by
            refine ⟨⟨ht, mem_Ioo_of_branchFwd hx hvI⟩, ?_⟩
            rw [forwardBranch_branchFwd hx hvI]
            exact hvS
          rw [indicator_of_mem hmem, indicator_of_mem (mem_image_of_mem _ hvS)]
        · have hnot : (t, y) ∉ F := by
            rintro ⟨⟨_, hyI⟩, hE'⟩
            apply hy
            refine ⟨forwardBranch x j y, hE', branchFwd_forwardBranch hx j hyI.1.le⟩
          rw [indicator_of_notMem hnot, indicator_of_notMem hy]
      rw [hIm, lintegral_indicator (MeasurableSet.image_of_measurable_injOn hS_meas
        hbranchFwd_meas ((injOn_branchFwd hx j).mono hS_sub))]
      have hderiv : ∀ v ∈ S, HasDerivWithinAt (branchFwd x j) (-x / v ^ 2) S v := fun v hv ↦
        (hasDerivAt_branchFwd x j (branchIoo_subset_Ioo hx j (hS_sub hv)).1.ne').hasDerivWithinAt
      rw [lintegral_image_eq_lintegral_abs_deriv_mul hS_meas hderiv
        ((injOn_branchFwd hx j).mono hS_sub), ← lintegral_indicator hS_meas]
      refine lintegral_congr fun v ↦ ?_
      dsimp only [K]
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv, ite_eq_left ⟨ht, hv⟩]
      · rw [indicator_of_notMem hv, ite_eq_right (fun h ↦ hv h.2)]
    · have h0 : ∀ y : ℝ, F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (t, y) = 0 := by
        intro y
        have hnt : (t, y) ∉ F := fun h ↦ ht h.1.1
        exact indicator_of_notMem hnt _
      have hK0 : ∀ v : ℝ, K (t, v) = 0 := fun v ↦ by
        dsimp only [K]
        rw [ite_eq_right (fun h ↦ ht h.1)]
      simp_rw [h0, hK0]
  have hstep2 : (∫⁻ v, ∫⁻ t, K (t, v)) =
      ∫⁻ v, ∫⁻ u, E.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (u, v) := by
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ branchIoo x j
    · let T : Set ℝ := {u : ℝ | (u, v) ∈ E}
      have hT_meas : MeasurableSet T := (measurable_id.prodMk measurable_const) hE
      have hT_sub : T ⊆ Ioo 0 1 := fun u hu ↦ (hEV hu).1
      have hK_im : (fun t : ℝ ↦ K (t, v)) =
          (forwardBranch x j '' T).indicator
            (fun t ↦ ENNReal.ofReal |(-x / v ^ 2)| *
              ENNReal.ofReal (natExtDensity x (t, branchFwd x j v))) := by
        ext t
        by_cases ht : t ∈ forwardBranch x j '' T
        · rcases ht with ⟨u, huT, rfl⟩
          have huI : u ∈ Ioo (0 : ℝ) 1 := hT_sub huT
          have htB : forwardBranch x j u ∈ branchIoo x j := forwardBranch_mem_Ioo hx j huI
          have hfwd : branchFwd x j (forwardBranch x j u) = u :=
            branchFwd_forwardBranch hx j huI.1.le
          rw [indicator_of_mem (mem_image_of_mem _ huT)]
          dsimp only [K]
          rw [ite_eq_left ⟨htB, by rwa [hfwd]⟩]
        · have hnot : ¬ (t ∈ branchIoo x j ∧ (branchFwd x j t, v) ∈ E) := by
            rintro ⟨htB, hE'⟩
            exact ht ⟨branchFwd x j t, hE', forwardBranch_branchFwd hx htB⟩
          rw [indicator_of_notMem ht]
          dsimp only [K]
          rw [ite_eq_right hnot]
      have hIm_meas : MeasurableSet (forwardBranch x j '' T) :=
        MeasurableSet.image_of_measurable_injOn hT_meas (measurable_forwardBranch x j)
          ((strictAntiOn_forwardBranch hx j).injOn.mono
            (hT_sub.trans (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)))
      rw [hK_im, lintegral_indicator hIm_meas]
      have hderiv : ∀ u ∈ T,
          HasDerivWithinAt (forwardBranch x j) (-x / (x + (j : ℝ) + u) ^ 2) T u :=
        fun u hu ↦ (hasDerivWithinAt_forwardBranch hx j (hT_sub hu).1.le T)
      have hinj : InjOn (forwardBranch x j) T :=
        (strictAntiOn_forwardBranch hx j).injOn.mono
          (hT_sub.trans (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
      rw [lintegral_image_eq_lintegral_abs_deriv_mul hT_meas hderiv hinj,
        ← lintegral_indicator hT_meas]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ T
      · rw [indicator_of_mem hu, indicator_of_mem (show (u, v) ∈ E from hu)]
        exact jac_cancel_natExtDensity hx j (hT_sub hu) hv
      · have hnotE : (u, v) ∉ E := hu
        rw [indicator_of_notMem hu, indicator_of_notMem hnotE]
    · have hK0 : ∀ t : ℝ, K (t, v) = 0 := fun t ↦ by
        dsimp only [K]
        split_ifs with hc
        · exact absurd (hEV hc.2).2 hv
        · rfl
      have hE0 : ∀ u : ℝ, E.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (u, v) = 0 := by
        intro u
        have hnotE : (u, v) ∉ E := fun h ↦ hv (hEV h).2
        exact indicator_of_notMem hnotE _
      simp_rw [hK0, hE0]
  calc
    ∫⁻ p, F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) p ∂(volume.prod volume)
      = ∫⁻ t, ∫⁻ y, F.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (t, y) :=
          lintegral_prod _ hF_ind_meas.aemeasurable
    _ = ∫⁻ t, ∫⁻ v, K (t, v) := hstep1
    _ = ∫⁻ v, ∫⁻ t, K (t, v) :=
          (lintegral_prod _ hK_meas.aemeasurable).symm.trans
            (lintegral_prod_symm _ hK_meas.aemeasurable)
    _ = ∫⁻ v, ∫⁻ u, E.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) (u, v) := hstep2
    _ = ∫⁻ p, E.indicator (fun q ↦ ENNReal.ofReal (natExtDensity x q)) p ∂(volume.prod volume) :=
          (lintegral_prod_symm _ hE_ind_meas.aemeasurable).symm

private noncomputable def natExtBranchBadSet (x : ℝ) : Set ℝ :=
  {0, 1} ∪ ⋃ j : ℕ, {x / (x + (j : ℝ) + 1), x / (x + (j : ℝ))}

private lemma countable_natExtBranchBadSet (x : ℝ) : (natExtBranchBadSet x).Countable := by
  refine (Set.Countable.insert 0 (countable_singleton 1)).union (Set.countable_iUnion fun j ↦ ?_)
  exact Set.Countable.insert _ (countable_singleton _)

private lemma natExtPlanarMeasure_bad_strip {x : ℝ} (E : Set ℝ) (hE : E.Countable) :
    natExtPlanarMeasure x ((E ×ˢ univ) ∪ (univ ×ˢ E)) = 0 := by
  have hE_meas : MeasurableSet E := hE.measurableSet
  have hE_vol : volume E = 0 := hE.measure_zero volume
  have h1 : ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      (E ×ˢ univ) = 0 := by
    rw [Measure.prod_prod]
    have hE0 : volume.restrict (Ico (0 : ℝ) 1) E = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hE_vol)
    simp [hE0]
  have h2 : ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      (univ ×ˢ E) = 0 := by
    rw [Measure.prod_prod]
    have hE0 : volume.restrict (Icc (0 : ℝ) 1) E = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hE_vol)
    simp [hE0]
  have hbase : ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      ((E ×ˢ univ) ∪ (univ ×ˢ E)) = 0 :=
    measure_mono_null (subset_refl _) (measure_union_null h1 h2)
  rw [natExtPlanarMeasure_def, withDensity_apply _ ((hE_meas.prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod hE_meas))]
  exact setLIntegral_measure_zero _ _ hbase

private lemma iUnion_rectU_compl_null {x : ℝ} (hx : 0 < x) :
    natExtPlanarMeasure x (⋃ j : ℕ, rectU x j)ᶜ = 0 := by
  have hsub : (⋃ j : ℕ, rectU x j)ᶜ ⊆
      (Ico 0 1 ×ˢ Icc 0 1)ᶜ ∪
        ((natExtBranchBadSet x ×ˢ univ) ∪ (univ ×ˢ natExtBranchBadSet x)) := by
    intro ⟨t, y⟩ hty
    by_cases hdom : (t, y) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · right
      by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
      have ht0 : t ≠ 0 := fun h ↦ hnot.1 (Or.inl (Or.inl h))
      have hy0 : y ≠ 0 := fun h ↦ hnot.2 (Or.inl (Or.inl h))
      have hy1 : y ≠ 1 := fun h ↦ hnot.2 (Or.inl (Or.inr h))
      have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hdom.1.1 (Ne.symm ht0), hdom.1.2.le⟩
      have hyIoo : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hdom.2.1 (Ne.symm hy0), lt_of_le_of_ne hdom.2.2 hy1⟩
      rw [← iUnion_Ioc_forwardBranch_eq_Ioc hx, mem_iUnion] at htIoc
      rcases htIoc with ⟨j, hj⟩
      have htne : t ≠ x / (x + (j : ℝ)) := fun h ↦
        hnot.1 (Or.inr (mem_iUnion.mpr ⟨j, Or.inr h⟩))
      have htIoo : t ∈ branchIoo x j := ⟨hj.1, lt_of_le_of_ne hj.2 htne⟩
      exact hty (mem_iUnion.mpr ⟨j, ⟨htIoo, hyIoo⟩⟩)
    · exact Or.inl hdom
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [natExtPlanarMeasure_def,
      withDensity_apply _ (measurableSet_Ico.prod measurableSet_Icc).compl,
      Measure.prod_restrict,
      Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Icc).compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  · exact natExtPlanarMeasure_bad_strip _ (countable_natExtBranchBadSet x)

private lemma iUnion_rectV_compl_null {x : ℝ} (hx : 0 < x) :
    natExtPlanarMeasure x (⋃ j : ℕ, rectV x j)ᶜ = 0 := by
  have hsub : (⋃ j : ℕ, rectV x j)ᶜ ⊆
      (Ico 0 1 ×ˢ Icc 0 1)ᶜ ∪
        ((natExtBranchBadSet x ×ˢ univ) ∪ (univ ×ˢ natExtBranchBadSet x)) := by
    intro ⟨t, y⟩ hty
    by_cases hdom : (t, y) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · right
      by_contra hnot
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
      have ht0 : t ≠ 0 := fun h ↦ hnot.1 (Or.inl (Or.inl h))
      have hy0 : y ≠ 0 := fun h ↦ hnot.2 (Or.inl (Or.inl h))
      have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hdom.1.1 (Ne.symm ht0), hdom.1.2⟩
      have hyIoc : y ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hdom.2.1 (Ne.symm hy0), hdom.2.2⟩
      rw [← iUnion_Ioc_forwardBranch_eq_Ioc hx, mem_iUnion] at hyIoc
      rcases hyIoc with ⟨j, hj⟩
      have hyne : y ≠ x / (x + (j : ℝ)) := fun h ↦
        hnot.2 (Or.inr (mem_iUnion.mpr ⟨j, Or.inr h⟩))
      have hyIoo : y ∈ branchIoo x j := ⟨hj.1, lt_of_le_of_ne hj.2 hyne⟩
      exact hty (mem_iUnion.mpr ⟨j, ⟨htIoo, hyIoo⟩⟩)
    · exact Or.inl hdom
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [natExtPlanarMeasure_def,
      withDensity_apply _ (measurableSet_Ico.prod measurableSet_Icc).compl,
      Measure.prod_restrict,
      Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Icc).compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  · exact natExtPlanarMeasure_bad_strip _ (countable_natExtBranchBadSet x)

private lemma pairwiseDisjoint_rectU {x : ℝ} (hx : 0 < x) :
    Pairwise (Disjoint on rectU x) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro ⟨t, y⟩ ⟨hti, htj⟩
  exact Set.disjoint_iff.mp (pairwiseDisjoint_Ioc_forwardBranch hx hij)
    ⟨Ioo_subset_Ioc_self hti.1, Ioo_subset_Ioc_self htj.1⟩

private lemma pairwiseDisjoint_rectV {x : ℝ} (hx : 0 < x) :
    Pairwise (Disjoint on rectV x) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro ⟨t, y⟩ ⟨hti, htj⟩
  exact Set.disjoint_iff.mp (pairwiseDisjoint_Ioc_forwardBranch hx hij)
    ⟨Ioo_subset_Ioc_self hti.2, Ioo_subset_Ioc_self htj.2⟩

/-- **Proposition 2.1(3) (measure preservation of `𝒯_x`).** For every `x > 0`,
`forwardNatExtMap x` preserves `natExtMeasure x`. -/
theorem measurePreserving_forwardNatExtMap {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (forwardNatExtMap x) (natExtMeasure x) (natExtMeasure x) := by
  refine ⟨measurable_forwardNatExtMap x, ?_⟩
  symm
  ext S hS
  have hB_meas : MeasurableSet (natExtCoe '' S) :=
    measurableEmbedding_natExtCoe.measurableSet_image.mpr hS
  set B : Set (ℝ × ℝ) := natExtCoe '' S
  have hS_pre : S = natExtCoe ⁻¹' B :=
    (measurableEmbedding_natExtCoe.injective.preimage_image S).symm
  rw [Measure.map_apply (measurable_forwardNatExtMap x) hS]
  have hPre_meas : MeasurableSet (forwardNatExtMap x ⁻¹' S) := measurable_forwardNatExtMap x hS
  have hPre_coe_meas : MeasurableSet (natExtCoe '' (forwardNatExtMap x ⁻¹' S)) :=
    measurableEmbedding_natExtCoe.measurableSet_image.mpr hPre_meas
  have hLHS : natExtMeasure x S = natExtPlanarMeasure x B := by
    rw [natExtMeasure_apply]
    change (natExtPlanarMeasure x).comap natExtCoe S = natExtPlanarMeasure x B
    rw [measurableEmbedding_natExtCoe.comap_apply]
  have hRHS : natExtMeasure x (forwardNatExtMap x ⁻¹' S) =
      natExtPlanarMeasure x (natExtCoe '' (forwardNatExtMap x ⁻¹' S)) := by
    rw [natExtMeasure_apply]
    change (natExtPlanarMeasure x).comap natExtCoe (forwardNatExtMap x ⁻¹' S) = _
    rw [measurableEmbedding_natExtCoe.comap_apply]
  rw [hLHS, hRHS]
  have hB_ae : B =ᵐ[natExtPlanarMeasure x] ⋃ j : ℕ, (B ∩ rectV x j) := by
    have hV_ae : ∀ᵐ p ∂natExtPlanarMeasure x, p ∈ ⋃ j : ℕ, rectV x j := by
      rw [ae_iff]
      exact iUnion_rectV_compl_null hx
    filter_upwards [hV_ae] with p hp
    simp only [mem_iUnion, mem_inter_iff] at hp ⊢
    exact ⟨fun hpB ↦ let ⟨j, hj⟩ := hp; ⟨j, hpB, hj⟩, fun ⟨_, hpB, _⟩ ↦ hpB⟩
  have hPre_ae : natExtCoe '' (forwardNatExtMap x ⁻¹' S) =ᵐ[natExtPlanarMeasure x]
      ⋃ j : ℕ, ((natExtCoe '' (forwardNatExtMap x ⁻¹' S)) ∩ rectU x j) := by
    have hU_ae : ∀ᵐ p ∂natExtPlanarMeasure x, p ∈ ⋃ j : ℕ, rectU x j := by
      rw [ae_iff]
      exact iUnion_rectU_compl_null hx
    filter_upwards [hU_ae] with p hp
    simp only [mem_iUnion, mem_inter_iff] at hp ⊢
    exact ⟨fun hpB ↦ let ⟨j, hj⟩ := hp; ⟨j, hpB, hj⟩, fun ⟨_, hpB, _⟩ ↦ hpB⟩
  rw [measure_congr hB_ae, measure_congr hPre_ae,
    measure_iUnion (fun i j hij ↦ (pairwiseDisjoint_rectV hx hij).mono
      inter_subset_right inter_subset_right)
      (fun j ↦ hB_meas.inter (measurableSet_Ioo.prod measurableSet_Ioo)),
    measure_iUnion (fun i j hij ↦ (pairwiseDisjoint_rectU hx hij).mono
      inter_subset_right inter_subset_right)
      (fun j ↦ hPre_coe_meas.inter (measurableSet_Ioo.prod measurableSet_Ioo))]
  refine tsum_congr fun j ↦ ?_
  have hEq_set : natExtCoe '' (forwardNatExtMap x ⁻¹' S) ∩ rectU x j =
      {p : ℝ × ℝ | p ∈ rectU x j ∧ (branchFwd x j p.1, forwardBranch x j p.2) ∈ B ∩ rectV x j} := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨p, hpS, hpt⟩, htu⟩
      have hpU : natExtCoe p ∈ rectU x j := hpt ▸ htu
      have hmap := natExtCoe_forwardNatExtMap_of_mem_rectU hx hpU
      have hB' : natExtCoe (forwardNatExtMap x p) ∈ B := mem_image_of_mem _ hpS
      have hV' : natExtCoe (forwardNatExtMap x p) ∈ rectV x j := by
        rw [hmap]
        exact ⟨mem_Ioo_of_branchFwd hx hpU.1, forwardBranch_mem_Ioo hx j hpU.2⟩
      rw [hmap] at hB' hV'
      have hpt1 : p.1.1 = t := congrArg Prod.fst hpt
      have hpt2 : p.2.1 = y := congrArg Prod.snd hpt
      rw [hpt1, hpt2] at hB' hV'
      exact ⟨htu, hB', hV'⟩
    · rintro ⟨htu, hB', _⟩
      have hdom := rectU_subset_dom hx j htu
      let p : ForwardNatExtSpace := (⟨t, hdom.1⟩, ⟨y, hdom.2⟩)
      have hp_coe : natExtCoe p = (t, y) := rfl
      have hmap := natExtCoe_forwardNatExtMap_of_mem_rectU hx (hp_coe ▸ htu)
      have hB_map : natExtCoe (forwardNatExtMap x p) ∈ B := hmap ▸ hB'
      have hpS : p ∈ forwardNatExtMap x ⁻¹' S := by
        rw [mem_preimage, hS_pre, mem_preimage]
        exact hB_map
      exact ⟨⟨p, hpS, hp_coe⟩, htu⟩
  rw [hEq_set]
  exact (natExtPlanarMeasure_jacobian_step hx j
    (hB_meas.inter (measurableSet_Ioo.prod measurableSet_Ioo)) inter_subset_right).symm

/-- Almost-everywhere left inverse identity `𝒮_x ∘ 𝒯_x =ᵐ[ρ_x] id`. -/
theorem backwardNatExtMap_comp_forwardNatExtMap_ae {x : ℝ} (hx : 0 < x) :
    backwardNatExtMap x ∘ forwardNatExtMap x =ᵐ[natExtMeasure x] id := by
  have hU_null : natExtMeasure x (natExtCoe ⁻¹' (⋃ j : ℕ, rectU x j)ᶜ) = 0 := by
    rw [natExtMeasure_apply]
    change (natExtPlanarMeasure x).comap natExtCoe (natExtCoe ⁻¹' (⋃ j : ℕ, rectU x j)ᶜ) = 0
    rw [measurableEmbedding_natExtCoe.comap_apply, Set.image_preimage_eq_inter_range]
    exact measure_mono_null inter_subset_left (iUnion_rectU_compl_null hx)
  have hU_ae : ∀ᵐ p ∂natExtMeasure x, natExtCoe p ∈ ⋃ j : ℕ, rectU x j := by
    rw [ae_iff]
    exact hU_null
  filter_upwards [hU_ae] with p hp
  rw [mem_iUnion] at hp
  rcases hp with ⟨j, hj⟩
  have hp1 : natExtCoe (forwardNatExtMap x p) =
      (branchFwd x j p.1.1, forwardBranch x j p.2.1) :=
    natExtCoe_forwardNatExtMap_of_mem_rectU hx hj
  have hpV : natExtCoe (forwardNatExtMap x p) ∈ rectV x j := by
    rw [hp1]
    exact ⟨mem_Ioo_of_branchFwd hx hj.1, forwardBranch_mem_Ioo hx j hj.2⟩
  have hp2 : natExtCoe (backwardNatExtMap x (forwardNatExtMap x p)) =
      (forwardBranch x j (forwardNatExtMap x p).1.1,
        branchFwd x j (forwardNatExtMap x p).2.1) :=
    natExtCoe_backwardNatExtMap_of_mem_rectV hx hpV
  apply measurableEmbedding_natExtCoe.injective
  change natExtCoe (backwardNatExtMap x (forwardNatExtMap x p)) = natExtCoe p
  rw [hp2]
  have h1 : (forwardNatExtMap x p).1.1 = branchFwd x j p.1.1 := congrArg Prod.fst hp1
  have h2 : (forwardNatExtMap x p).2.1 = forwardBranch x j p.2.1 := congrArg Prod.snd hp1
  change p.1.1 ∈ branchIoo x j ∧ p.2.1 ∈ Ioo 0 1 at hj
  rw [h1, h2, forwardBranch_branchFwd hx hj.1, branchFwd_forwardBranch hx j hj.2.1.le]
  rfl

/-- Almost-everywhere right inverse identity `𝒯_x ∘ 𝒮_x =ᵐ[ρ_x] id`. -/
theorem forwardNatExtMap_comp_backwardNatExtMap_ae {x : ℝ} (hx : 0 < x) :
    forwardNatExtMap x ∘ backwardNatExtMap x =ᵐ[natExtMeasure x] id := by
  have hV_null : natExtMeasure x (natExtCoe ⁻¹' (⋃ j : ℕ, rectV x j)ᶜ) = 0 := by
    rw [natExtMeasure_apply]
    change (natExtPlanarMeasure x).comap natExtCoe (natExtCoe ⁻¹' (⋃ j : ℕ, rectV x j)ᶜ) = 0
    rw [measurableEmbedding_natExtCoe.comap_apply, Set.image_preimage_eq_inter_range]
    exact measure_mono_null inter_subset_left (iUnion_rectV_compl_null hx)
  have hV_ae : ∀ᵐ p ∂natExtMeasure x, natExtCoe p ∈ ⋃ j : ℕ, rectV x j := by
    rw [ae_iff]
    exact hV_null
  filter_upwards [hV_ae] with p hp
  rw [mem_iUnion] at hp
  rcases hp with ⟨j, hj⟩
  have hp1 : natExtCoe (backwardNatExtMap x p) =
      (forwardBranch x j p.1.1, branchFwd x j p.2.1) :=
    natExtCoe_backwardNatExtMap_of_mem_rectV hx hj
  have hpU : natExtCoe (backwardNatExtMap x p) ∈ rectU x j := by
    rw [hp1]
    exact ⟨forwardBranch_mem_Ioo hx j hj.1, mem_Ioo_of_branchFwd hx hj.2⟩
  have hp2 : natExtCoe (forwardNatExtMap x (backwardNatExtMap x p)) =
      (branchFwd x j (backwardNatExtMap x p).1.1,
        forwardBranch x j (backwardNatExtMap x p).2.1) :=
    natExtCoe_forwardNatExtMap_of_mem_rectU hx hpU
  apply measurableEmbedding_natExtCoe.injective
  change natExtCoe (forwardNatExtMap x (backwardNatExtMap x p)) = natExtCoe p
  rw [hp2]
  have h1 : (backwardNatExtMap x p).1.1 = forwardBranch x j p.1.1 := congrArg Prod.fst hp1
  have h2 : (backwardNatExtMap x p).2.1 = branchFwd x j p.2.1 := congrArg Prod.snd hp1
  change p.1.1 ∈ Ioo 0 1 ∧ p.2.1 ∈ branchIoo x j at hj
  rw [h1, h2, branchFwd_forwardBranch hx j hj.1.1.le, forwardBranch_branchFwd hx hj.2]
  rfl

/-- For every `x > 0`, the backward map `𝒮_x` preserves `natExtMeasure x`. -/
theorem measurePreserving_backwardNatExtMap {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (backwardNatExtMap x) (natExtMeasure x) (natExtMeasure x) := by
  refine ⟨measurable_backwardNatExtMap x, ?_⟩
  have hfwd := measurePreserving_forwardNatExtMap hx
  calc
    (natExtMeasure x).map (backwardNatExtMap x)
      = ((natExtMeasure x).map (forwardNatExtMap x)).map (backwardNatExtMap x) := by
          rw [hfwd.map_eq]
    _ = (natExtMeasure x).map (backwardNatExtMap x ∘ forwardNatExtMap x) :=
          Measure.map_map (measurable_backwardNatExtMap x) (measurable_forwardNatExtMap x)
    _ = (natExtMeasure x).map id :=
          Measure.map_congr (backwardNatExtMap_comp_forwardNatExtMap_ae hx)
    _ = natExtMeasure x := Measure.map_id

end Papers.arxiv_2512_11595
