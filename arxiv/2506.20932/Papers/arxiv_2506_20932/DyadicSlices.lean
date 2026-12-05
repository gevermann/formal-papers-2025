module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Moments.Basic

/-!
# Dyadic Boxes, Lattice Boxes, Slices, and Binomial Slice Concentration

This module formalizes the geometric dyadic/lattice decomposition, rounding approximation, and
binomial slice concentration estimates for two-sample thinning (Steps 1–4 of the main proof and
the Chernoff appendix of `arXiv:2506.20932`).

## Main declarations

### Dyadic boxes and boundary-avoiding `ℓ¹` count
* `Papers.«arxiv-2506.20932».DyadicIntervalIdx`,
  `Papers.«arxiv-2506.20932».DyadicBoxIdx`: index types for 1D dyadic intervals of resolution `L`
  and `d`-dimensional dyadic boxes, with exact counts `2 ^ L - 1` and `(2 ^ L - 1) ^ d`.
* `Papers.«arxiv-2506.20932».dyadicInterval`,
  `Papers.«arxiv-2506.20932».dyadicBox`: closed dyadic intervals and dyadic boxes in `Fin d → ℝ`.
* `Papers.«arxiv-2506.20932».IsDyadicGridPt`,
  `Papers.«arxiv-2506.20932».InUnitCubeOffDyadicGrid`: level-`(L - 1)` dyadic grid points and
  points in `[0, 1]^d` avoiding all grid coordinates, proved almost sure under uniform marginals
  (`ae_inUnitCubeOffDyadicGrid_of_uniformMarginals`).
* `Papers.«arxiv-2506.20932».existsUnique_dyadicInterval`,
  `Papers.«arxiv-2506.20932».sum_indicator_dyadicBox_eq_pow`: unique containment at each level and
  exact count `L ^ d` off dyadic grid points.
* `Papers.«arxiv-2506.20932».dyadicBoxIndicatorVec`,
  `Papers.«arxiv-2506.20932».measurable_dyadicBoxIndicatorVec`,
  `Papers.«arxiv-2506.20932».norm_toLp_dyadicBoxIndicatorVec_le`: boundary-guarded dyadic indicator
  vector with measurability and deterministic `ℓ¹` norm bound `≤ L ^ d`.

### Lattice boxes and dyadic partitioning
* `Papers.«arxiv-2506.20932».LatticeIntervalIdx`,
  `Papers.«arxiv-2506.20932».LatticeBoxIdx`,
  `Papers.«arxiv-2506.20932».latticeInterval`,
  `Papers.«arxiv-2506.20932».latticeBox`: anchored level-`(L - 1)` lattice intervals and boxes.
* `Papers.«arxiv-2506.20932».exists_finset_dyadicInterval_partition`,
  `Papers.«arxiv-2506.20932».abs_sum_mul_indicator_latticeBox_le`: binary partition of a lattice
  interval into at most `L` dyadic intervals off grid points, and the resulting `L ^ d` transfer
  bound from dyadic boxes to lattice boxes.

### Slices and anchored-box rounding
* `Papers.«arxiv-2506.20932».SliceIdx`,
  `Papers.«arxiv-2506.20932».unitSlice`,
  `Papers.«arxiv-2506.20932».slicePointCount`,
  `Papers.«arxiv-2506.20932».maxSlicePointCount`: index type, thin slab sets, slice point counts,
  and maximum slice occupancy with measurability and deterministic bounds.
* `Papers.«arxiv-2506.20932».exists_latticeBox_approx_bound`: rounding an anchored box
  `[0, b] ⊆ [0, 1]^d` up to a lattice box `B'` with error controlled by `d` slices.

### Binomial slice concentration and tail expectation
* `Papers.«arxiv-2506.20932».measureReal_unitSlice_eq`: exact probability `(1 / 2) ^ (L - 1)` of
  each slice under uniform marginals.
* `Papers.«arxiv-2506.20932».prob_slicePointCount_ge_le`,
  `Papers.«arxiv-2506.20932».prob_slicePointCount_gt_le`: Chernoff upper-tail estimate for a single
  slice (`≤ exp (-u) / (d * 2 ^ (L - 1))`).
* `Papers.«arxiv-2506.20932».prob_maxSlicePointCount_gt_le`: union bound over all
  `d * 2 ^ (L - 1)` slices (`≤ exp (-u)`).
* `Papers.«arxiv-2506.20932».integrable_maxSlicePointCount`,
  `Papers.«arxiv-2506.20932».integral_maxSlicePointCount_le`: integrability and expected maximum
  slice count bound `≤ 16 * n * (1 / 2) ^ (L - 1) + log (d * 2 ^ (L - 1)) + 2`.
* `Papers.«arxiv-2506.20932».exists_nontrivial_dyadicSlices_witness`: joint non-vacuity witness on
  the two-dimensional i.i.d. uniform product space `Fin 2 → Fin 2 → ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2506.20932`):
  - Remark (`Dyadic boxes`): `dyadicInterval`, `dyadicBox`, `sum_indicator_dyadicBox_eq_pow`.
  - Section 3, Step 1 (`\label{eq: discrepancy dyadic}` setup): `card_dyadicIntervalIdx`,
    `card_dyadicBoxIdx`, `ae_inUnitCubeOffDyadicGrid_of_uniformMarginals`,
    `dyadicBoxIndicatorVec`, `norm_toLp_dyadicBoxIndicatorVec_le`.
  - Section 3, Step 2 (`\label{eq: discrepancy lattice}` partition):
    `exists_finset_dyadicInterval_partition`, `abs_sum_mul_indicator_latticeBox_le`.
  - Section 3, Step 3 (`\label{eq: slices}`): `SliceIdx`, `unitSlice`, `slicePointCount`,
    `maxSlicePointCount`, `prob_maxSlicePointCount_gt_le`, `integral_maxSlicePointCount_le`.
  - Section 3, Step 4: `exists_latticeBox_approx_bound`.
  - Section 5 (`\label{chernoff_section}`, `\label{chernoff}`):
    `prob_slicePointCount_ge_le`, `prob_slicePointCount_gt_le`.
-/

public section

namespace Papers.arxiv_2506_20932

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Step 1: Dyadic intervals, dyadic boxes, and exact `L ^ d` count -/

/-- Index type for 1D dyadic intervals `[j / 2^ℓ, (j + 1) / 2^ℓ]` with `0 ≤ ℓ < L` and
`0 ≤ j < 2 ^ ℓ`. -/
abbrev DyadicIntervalIdx (L : ℕ) : Type := Σ ℓ : Fin L, Fin (2 ^ (ℓ : ℕ))

/-- Index type for `d`-dimensional dyadic boxes as `d`-tuples of 1D dyadic interval indices. -/
abbrev DyadicBoxIdx (d L : ℕ) : Type := Fin d → DyadicIntervalIdx L

/-- Unfolding identity for `DyadicIntervalIdx`. -/
theorem dyadicIntervalIdx_def (L : ℕ) :
    DyadicIntervalIdx L = (Σ ℓ : Fin L, Fin (2 ^ (ℓ : ℕ))) := rfl

/-- Unfolding identity for `DyadicBoxIdx`. -/
theorem dyadicBoxIdx_def (d L : ℕ) :
    DyadicBoxIdx d L = (Fin d → DyadicIntervalIdx L) := rfl

private lemma sum_range_two_pow {L : ℕ} (hL : 1 ≤ L) :
    ∑ k ∈ Finset.range L, 2 ^ k = 2 ^ L - 1 := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Finset.sum_range_succ, ih, pow_succ]
    omega

/-- For `1 ≤ L`, there are `2 ^ L - 1` 1D dyadic intervals up to level `L - 1`. -/
theorem card_dyadicIntervalIdx {L : ℕ} (hL : 1 ≤ L) :
    Fintype.card (DyadicIntervalIdx L) = 2 ^ L - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
  exact sum_range_two_pow hL

/-- For `1 ≤ L`, there are `(2 ^ L - 1) ^ d` `d`-dimensional dyadic boxes. -/
theorem card_dyadicBoxIdx {d L : ℕ} (hL : 1 ≤ L) :
    Fintype.card (DyadicBoxIdx d L) = (2 ^ L - 1) ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, card_dyadicIntervalIdx hL]

/-- The closed 1D dyadic interval `[j / 2^ℓ, (j + 1) / 2^ℓ]`. -/
noncomputable def dyadicInterval {L : ℕ} (I : DyadicIntervalIdx L) : Set ℝ :=
  Set.Icc ((I.2 : ℝ) / 2 ^ (I.1 : ℕ)) (((I.2 : ℝ) + 1) / 2 ^ (I.1 : ℕ))

/-- The closed `d`-dimensional dyadic box given by the product of `dyadicInterval (B r)`. -/
noncomputable def dyadicBox {d L : ℕ} (B : DyadicBoxIdx d L) : Set (Fin d → ℝ) :=
  Set.univ.pi fun r ↦ dyadicInterval (B r)

theorem dyadicInterval_def {L : ℕ} (I : DyadicIntervalIdx L) :
    dyadicInterval I =
      Set.Icc ((I.2 : ℝ) / 2 ^ (I.1 : ℕ)) (((I.2 : ℝ) + 1) / 2 ^ (I.1 : ℕ)) := by rfl

@[simp, grind =]
theorem mem_dyadicInterval {L : ℕ} {I : DyadicIntervalIdx L} {t : ℝ} :
    t ∈ dyadicInterval I ↔
      (I.2 : ℝ) / 2 ^ (I.1 : ℕ) ≤ t ∧ t ≤ ((I.2 : ℝ) + 1) / 2 ^ (I.1 : ℕ) :=
  Set.mem_Icc

theorem dyadicBox_def {d L : ℕ} (B : DyadicBoxIdx d L) :
    dyadicBox B = Set.univ.pi fun r ↦ dyadicInterval (B r) := by rfl

@[simp, grind =]
theorem mem_dyadicBox {d L : ℕ} {B : DyadicBoxIdx d L} {x : Fin d → ℝ} :
    x ∈ dyadicBox B ↔ ∀ r, x r ∈ dyadicInterval (B r) := by
  simp [dyadicBox]

@[measurability]
theorem measurableSet_dyadicInterval {L : ℕ} (I : DyadicIntervalIdx L) :
    MeasurableSet (dyadicInterval I) :=
  measurableSet_Icc

@[measurability]
theorem measurableSet_dyadicBox {d L : ℕ} (B : DyadicBoxIdx d L) :
    MeasurableSet (dyadicBox B) :=
  MeasurableSet.univ_pi fun r ↦ measurableSet_dyadicInterval (B r)

/-- Every 1D dyadic interval lies in `[0, 1]`. -/
theorem dyadicInterval_subset_Icc_zero_one {L : ℕ} (I : DyadicIntervalIdx L) :
    dyadicInterval I ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  rw [mem_dyadicInterval] at ht
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (I.1 : ℕ) := by positivity
  have hj : ((I.2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (I.1 : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt I.2.isLt
  refine ⟨le_trans (by positivity) ht.1, ht.2.trans ((div_le_one hpow).2 hj)⟩

/-- Predicate holding when `t` is a dyadic grid point `a / 2 ^ (L - 1)` with `a ≤ 2 ^ (L - 1)`. -/
def IsDyadicGridPt (L : ℕ) (t : ℝ) : Prop :=
  ∃ a : ℕ, a ≤ 2 ^ (L - 1) ∧ t = (a : ℝ) / 2 ^ (L - 1)

theorem isDyadicGridPt_def (L : ℕ) (t : ℝ) :
    IsDyadicGridPt L t ↔ ∃ a : ℕ, a ≤ 2 ^ (L - 1) ∧ t = (a : ℝ) / 2 ^ (L - 1) :=
  Iff.rfl

/-- `0` is a dyadic grid point at every level. -/
theorem isDyadicGridPt_zero (L : ℕ) : IsDyadicGridPt L 0 :=
  ⟨0, Nat.zero_le _, by simp⟩

/-- `1` is a dyadic grid point at every level. -/
theorem isDyadicGridPt_one (L : ℕ) : IsDyadicGridPt L 1 :=
  ⟨2 ^ (L - 1), le_rfl, by simp⟩

private lemma isDyadicGridPt_of_le {L ℓ a : ℕ} (hℓ : ℓ ≤ L - 1) (ha : a ≤ 2 ^ ℓ) :
    IsDyadicGridPt L ((a : ℝ) / 2 ^ ℓ) := by
  refine ⟨a * 2 ^ (L - 1 - ℓ), ?_, ?_⟩
  · calc
      a * 2 ^ (L - 1 - ℓ) ≤ 2 ^ ℓ * 2 ^ (L - 1 - ℓ) := Nat.mul_le_mul_right _ ha
      _ = 2 ^ (ℓ + (L - 1 - ℓ)) := (pow_add 2 _ _).symm
      _ = 2 ^ (L - 1) := by rw [Nat.add_sub_of_le hℓ]
  · have hpow : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (L - 1 - ℓ) := by
      rw [← pow_add, Nat.add_sub_of_le hℓ]
    push_cast
    rw [hpow, mul_div_mul_right _ _ (by positivity)]

/-- The set of level-`(L - 1)` dyadic grid points is finite. -/
theorem finite_isDyadicGridPt (L : ℕ) : Set.Finite {t : ℝ | IsDyadicGridPt L t} := by
  refine ((Finset.range (2 ^ (L - 1) + 1)).image
    (fun a : ℕ ↦ (a : ℝ) / 2 ^ (L - 1))).finite_toSet.subset ?_
  rintro t ⟨a, ha, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨a, Nat.lt_succ_of_le ha, rfl⟩

@[measurability]
theorem measurableSet_isDyadicGridPt (L : ℕ) : MeasurableSet {t : ℝ | IsDyadicGridPt L t} :=
  (finite_isDyadicGridPt L).measurableSet

/-- The set of dyadic grid points has Lebesgue measure zero. -/
theorem volume_isDyadicGridPt (L : ℕ) : volume {t : ℝ | IsDyadicGridPt L t} = 0 :=
  (finite_isDyadicGridPt L).measure_zero volume

/-- The uniform distribution on `[0, 1]` assigns probability zero to dyadic grid points. -/
theorem uniformMeasure_isDyadicGridPt (L : ℕ) :
    TauCeti.Probability.uniformMeasure 0 1 {t : ℝ | IsDyadicGridPt L t} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hvol : volume ({t : ℝ | IsDyadicGridPt L t} ∩ Set.Ioc 0 1) = 0 :=
    measure_mono_null Set.inter_subset_left (volume_isDyadicGridPt L)
  rw [hvol, mul_zero]

/-- Predicate asserting that `x ∈ [0, 1]^d` and none of its coordinates is a level-`(L - 1)`
dyadic grid point. -/
def InUnitCubeOffDyadicGrid (d L : ℕ) (x : Fin d → ℝ) : Prop :=
  (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, ¬ IsDyadicGridPt L (x r)

theorem inUnitCubeOffDyadicGrid_def (d L : ℕ) (x : Fin d → ℝ) :
    InUnitCubeOffDyadicGrid d L x ↔
      (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, ¬ IsDyadicGridPt L (x r) :=
  Iff.rfl

@[grind =]
theorem inUnitCubeOffDyadicGrid_iff (d L : ℕ) (x : Fin d → ℝ) :
    InUnitCubeOffDyadicGrid d L x ↔
      (∀ r, 0 ≤ x r ∧ x r ≤ 1) ∧ ∀ r, ¬ IsDyadicGridPt L (x r) :=
  Iff.rfl

@[measurability]
theorem measurableSet_inUnitCubeOffDyadicGrid (d L : ℕ) :
    MeasurableSet {x : Fin d → ℝ | InUnitCubeOffDyadicGrid d L x} := by
  have hset : {x : Fin d → ℝ | InUnitCubeOffDyadicGrid d L x} =
      (⋂ r : Fin d, (fun x : Fin d → ℝ ↦ x r) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        (⋂ r : Fin d, (fun x : Fin d → ℝ ↦ x r) ⁻¹' {t : ℝ | IsDyadicGridPt L t}ᶜ) := by
    ext x
    simp [InUnitCubeOffDyadicGrid]
  rw [hset]
  refine (MeasurableSet.iInter fun r ↦ measurableSet_Icc.preimage (measurable_pi_apply r)).inter
    (MeasurableSet.iInter fun r ↦
      (measurableSet_isDyadicGridPt L).compl.preimage (measurable_pi_apply r))

/-- Any measure on `Fin d → ℝ` with uniform marginals on `[0, 1]` is concentrated on
`InUnitCubeOffDyadicGrid d L`. -/
theorem ae_inUnitCubeOffDyadicGrid_of_uniformMarginals {d L : ℕ}
    {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun x : Fin d → ℝ ↦ x r) (TauCeti.Probability.uniformMeasure 0 1) μ) :
    ∀ᵐ x ∂μ, InUnitCubeOffDyadicGrid d L x := by
  have hcube : ∀ r : Fin d, ∀ᵐ x ∂μ, x r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    have hae : ∀ᵐ t ∂TauCeti.Probability.uniformMeasure 0 1, t ∈ Set.Icc (0 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
    rw [← (hmarginals r).map_eq] at hae
    exact ae_of_ae_map (hmarginals r).aemeasurable hae
  have hgrid : ∀ r : Fin d, ∀ᵐ x ∂μ, ¬ IsDyadicGridPt L (x r) := fun r ↦ by
    rw [ae_iff]
    simp only [not_not]
    have hpre : {x : Fin d → ℝ | IsDyadicGridPt L (x r)} =
        (fun x : Fin d → ℝ ↦ x r) ⁻¹' {t : ℝ | IsDyadicGridPt L t} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hmarginals r).aemeasurable
      (measurableSet_isDyadicGridPt L), (hmarginals r).map_eq]
    exact uniformMeasure_isDyadicGridPt L
  rw [← ae_all_iff] at hcube hgrid
  filter_upwards [hcube, hgrid] with x hc hg
  exact ⟨hc, hg⟩

/-- For `t ∈ [0, 1]` avoiding level-`(L - 1)` dyadic grid points, at each level `ℓ : Fin L`
there is a unique dyadic interval containing `t`. -/
theorem existsUnique_dyadicInterval {L : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgrid : ¬ IsDyadicGridPt L t) (ℓ : Fin L) :
    ∃! j : Fin (2 ^ (ℓ : ℕ)), t ∈ dyadicInterval ⟨ℓ, j⟩ := by
  have hℓ : (ℓ : ℕ) ≤ L - 1 := Nat.le_sub_one_of_lt ℓ.isLt
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (ℓ : ℕ) := by positivity
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun h1 ↦ hgrid ?_
    rw [h1]
    exact isDyadicGridPt_one L
  have hmul_nonneg : 0 ≤ t * (2 : ℝ) ^ (ℓ : ℕ) := mul_nonneg ht.1 hpow.le
  have hmul_lt : t * (2 : ℝ) ^ (ℓ : ℕ) < (2 : ℝ) ^ (ℓ : ℕ) := by
    nlinarith
  set k : ℕ := Nat.floor (t * (2 : ℝ) ^ (ℓ : ℕ))
  have hk_lt : k < 2 ^ (ℓ : ℕ) := by
    rw [Nat.floor_lt hmul_nonneg]
    exact_mod_cast hmul_lt
  have hk_le : (k : ℝ) ≤ t * (2 : ℝ) ^ (ℓ : ℕ) := Nat.floor_le hmul_nonneg
  have hlt_k1 : t * (2 : ℝ) ^ (ℓ : ℕ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · dsimp only
    rw [mem_dyadicInterval]
    exact ⟨(div_le_iff₀ hpow).2 hk_le, (le_div_iff₀ hpow).2 hlt_k1.le⟩
  · intro j hj
    rw [mem_dyadicInterval] at hj
    by_contra hne
    have hval : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hjk | hkj
    · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
      have h1 : t ≤ ((j : ℝ) + 1) / 2 ^ (ℓ : ℕ) := hj.2
      have h2 : (k : ℝ) / 2 ^ (ℓ : ℕ) ≤ t := (div_le_iff₀ hpow).2 hk_le
      have hdiv : ((j : ℝ) + 1) / 2 ^ (ℓ : ℕ) ≤ (k : ℝ) / 2 ^ (ℓ : ℕ) :=
        div_le_div_of_nonneg_right hj1 hpow.le
      have heq : t = (k : ℝ) / 2 ^ (ℓ : ℕ) := le_antisymm (h1.trans hdiv) h2
      exact hgrid (heq ▸ isDyadicGridPt_of_le hℓ hk_lt.le)
    · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
      have h1 : t ≤ ((k : ℝ) + 1) / 2 ^ (ℓ : ℕ) := (le_div_iff₀ hpow).2 hlt_k1.le
      have h2 : (j : ℝ) / 2 ^ (ℓ : ℕ) ≤ t := hj.1
      have hdiv : ((k : ℝ) + 1) / 2 ^ (ℓ : ℕ) ≤ (j : ℝ) / 2 ^ (ℓ : ℕ) :=
        div_le_div_of_nonneg_right hk1 hpow.le
      have heq : t = (j : ℝ) / 2 ^ (ℓ : ℕ) := le_antisymm (h1.trans hdiv) h2
      exact hgrid (heq ▸ isDyadicGridPt_of_le hℓ j.isLt.le)

/-- Off dyadic grid points, every `t ∈ [0, 1]` lies in exactly `L` 1D dyadic intervals. -/
theorem sum_indicator_dyadicInterval_eq {L : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgrid : ¬ IsDyadicGridPt L t) :
    ∑ I : DyadicIntervalIdx L, (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) t = (L : ℝ) := by
  rw [Fintype.sum_sigma]
  have hlevel : ∀ ℓ : Fin L,
      ∑ j : Fin (2 ^ (ℓ : ℕ)),
        (dyadicInterval ⟨ℓ, j⟩).indicator (fun _ ↦ (1 : ℝ)) t = 1 := by
    intro ℓ
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := existsUnique_dyadicInterval ht hgrid ℓ
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hjne
      have hnot : t ∉ dyadicInterval ⟨ℓ, j⟩ := fun hm ↦ hjne (hj₀_uniq j hm)
      simp [hnot]
    · simp
  simp only [hlevel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Off dyadic grid points, every `x ∈ [0, 1]^d` lies in exactly `L ^ d` dyadic boxes. -/
theorem sum_indicator_dyadicBox_eq_pow {d L : ℕ} {x : Fin d → ℝ}
    (hx : InUnitCubeOffDyadicGrid d L x) :
    ∑ B : DyadicBoxIdx d L, (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) x = (L : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : Unique (DyadicBoxIdx 0 0) := inferInstance
      simp
    · have hempty : IsEmpty (DyadicBoxIdx d 0) :=
        ⟨fun B ↦ Fin.elim0 (B ⟨0, hd⟩).1⟩
      rw [Fintype.sum_empty, Nat.cast_zero, zero_pow hd.ne']
  · have hind : ∀ B : DyadicBoxIdx d L,
        (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) x =
          ∏ r : Fin d, (dyadicInterval (B r)).indicator (fun _ ↦ (1 : ℝ)) (x r) := by
      intro B
      classical
      by_cases hB : x ∈ dyadicBox B
      · rw [Set.indicator_of_mem hB]
        rw [mem_dyadicBox] at hB
        exact (Finset.prod_eq_one fun r _ ↦ Set.indicator_of_mem (hB r) _).symm
      · rw [Set.indicator_of_notMem hB]
        rw [mem_dyadicBox, not_forall] at hB
        obtain ⟨r₀, hr₀⟩ := hB
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
    simp_rw [hind]
    rw [← Fintype.prod_sum fun r I ↦ (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) (x r)]
    have hcoord : ∀ r : Fin d,
        ∑ I : DyadicIntervalIdx L, (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) (x r) =
          (L : ℝ) :=
      fun r ↦ sum_indicator_dyadicInterval_eq (hx.1 r) (hx.2 r)
    simp [hcoord]

/-- Boundary-guarded dyadic box indicator vector: equals `1` if `x ∈ dyadicBox B` and
`InUnitCubeOffDyadicGrid d L x`, and `0` otherwise. -/
noncomputable def dyadicBoxIndicatorVec (d L : ℕ) (x : Fin d → ℝ) (B : DyadicBoxIdx d L) : ℝ :=
  ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y} ∩ dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) x

theorem dyadicBoxIndicatorVec_def (d L : ℕ) (x : Fin d → ℝ) (B : DyadicBoxIdx d L) :
    dyadicBoxIndicatorVec d L x B =
      ({y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y} ∩ dyadicBox B).indicator
        (fun _ ↦ (1 : ℝ)) x := by
  rfl

@[simp, grind =]
theorem dyadicBoxIndicatorVec_of_inUnitCubeOffDyadicGrid {d L : ℕ} {x : Fin d → ℝ}
    (hx : InUnitCubeOffDyadicGrid d L x) (B : DyadicBoxIdx d L) :
    dyadicBoxIndicatorVec d L x B = (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hB : x ∈ dyadicBox B
  · have hmem : x ∈ {y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y} ∩ dyadicBox B := ⟨hx, hB⟩
    rw [dyadicBoxIndicatorVec_def, Set.indicator_of_mem hmem, Set.indicator_of_mem hB]
  · have hnmem : x ∉ {y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y} ∩ dyadicBox B :=
      fun h ↦ hB h.2
    rw [dyadicBoxIndicatorVec_def, Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hB]

@[simp, grind =]
theorem dyadicBoxIndicatorVec_of_not_inUnitCubeOffDyadicGrid {d L : ℕ} {x : Fin d → ℝ}
    (hx : ¬ InUnitCubeOffDyadicGrid d L x) (B : DyadicBoxIdx d L) :
    dyadicBoxIndicatorVec d L x B = 0 := by
  have hnmem : x ∉ {y : Fin d → ℝ | InUnitCubeOffDyadicGrid d L y} ∩ dyadicBox B :=
    fun h ↦ hx h.1
  rw [dyadicBoxIndicatorVec_def, Set.indicator_of_notMem hnmem]

/-- Every coordinate of `dyadicBoxIndicatorVec d L x` is nonnegative. -/
theorem dyadicBoxIndicatorVec_nonneg (d L : ℕ) (x : Fin d → ℝ) (B : DyadicBoxIdx d L) :
    0 ≤ dyadicBoxIndicatorVec d L x B :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- `dyadicBoxIndicatorVec d L` is measurable. -/
@[fun_prop]
theorem measurable_dyadicBoxIndicatorVec (d L : ℕ) :
    Measurable (dyadicBoxIndicatorVec d L) :=
  Measurable.of_eval fun B ↦ measurable_const.indicator
    ((measurableSet_inUnitCubeOffDyadicGrid d L).inter (measurableSet_dyadicBox B))

/-- Exact `ℓ¹` norm of `dyadicBoxIndicatorVec d L x` for `x` off dyadic grid points. -/
theorem norm_toLp_dyadicBoxIndicatorVec_of_inUnitCubeOffDyadicGrid {d L : ℕ} {x : Fin d → ℝ}
    (hx : InUnitCubeOffDyadicGrid d L x) :
    ‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x)‖ = (L : ℝ) ^ d := by
  rw [PiLp.norm_eq_of_L1]
  have hterm : ∀ B : DyadicBoxIdx d L,
      ‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x) B‖ =
        (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro B
    rw [PiLp.toLp_apply, dyadicBoxIndicatorVec_of_inUnitCubeOffDyadicGrid hx, Real.norm_eq_abs,
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  simp_rw [hterm]
  exact sum_indicator_dyadicBox_eq_pow hx

/-- Outside `InUnitCubeOffDyadicGrid d L`, `dyadicBoxIndicatorVec d L x` has `ℓ¹` norm zero. -/
theorem norm_toLp_dyadicBoxIndicatorVec_of_not {d L : ℕ} {x : Fin d → ℝ}
    (hx : ¬ InUnitCubeOffDyadicGrid d L x) :
    ‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x)‖ = 0 := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [PiLp.toLp_apply, dyadicBoxIndicatorVec_of_not_inUnitCubeOffDyadicGrid hx, norm_zero]

/-- Deterministic `ℓ¹` bound `‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x)‖ ≤ L ^ d` for all `x`. -/
theorem norm_toLp_dyadicBoxIndicatorVec_le (d L : ℕ) (x : Fin d → ℝ) :
    ‖WithLp.toLp 1 (dyadicBoxIndicatorVec d L x)‖ ≤ (L : ℝ) ^ d := by
  classical
  by_cases hx : InUnitCubeOffDyadicGrid d L x
  · rw [norm_toLp_dyadicBoxIndicatorVec_of_inUnitCubeOffDyadicGrid hx]
  · rw [norm_toLp_dyadicBoxIndicatorVec_of_not hx]
    positivity

/-! ### Step 2: Lattice intervals, lattice boxes, and `≤ L ^ d` dyadic partition -/

/-- Index type for 1D lattice intervals `[0, (j + 1) / 2 ^ (L - 1)]`. -/
abbrev LatticeIntervalIdx (L : ℕ) : Type := Fin (2 ^ (L - 1))

/-- Index type for `d`-dimensional lattice boxes. -/
abbrev LatticeBoxIdx (d L : ℕ) : Type := Fin d → LatticeIntervalIdx L

theorem latticeIntervalIdx_def (L : ℕ) :
    LatticeIntervalIdx L = Fin (2 ^ (L - 1)) := rfl

theorem latticeBoxIdx_def (d L : ℕ) :
    LatticeBoxIdx d L = (Fin d → LatticeIntervalIdx L) := rfl

/-- The closed 1D lattice interval `[0, (j + 1) / 2 ^ (L - 1)]`. -/
noncomputable def latticeInterval {L : ℕ} (j : LatticeIntervalIdx L) : Set ℝ :=
  Set.Icc 0 (((j : ℝ) + 1) / 2 ^ (L - 1))

/-- The closed `d`-dimensional lattice box given by the product of `latticeInterval (B r)`. -/
noncomputable def latticeBox {d L : ℕ} (B : LatticeBoxIdx d L) : Set (Fin d → ℝ) :=
  Set.univ.pi fun r ↦ latticeInterval (B r)

theorem latticeInterval_def {L : ℕ} (j : LatticeIntervalIdx L) :
    latticeInterval j = Set.Icc 0 (((j : ℝ) + 1) / 2 ^ (L - 1)) := by rfl

@[simp, grind =]
theorem mem_latticeInterval {L : ℕ} {j : LatticeIntervalIdx L} {t : ℝ} :
    t ∈ latticeInterval j ↔ 0 ≤ t ∧ t ≤ ((j : ℝ) + 1) / 2 ^ (L - 1) :=
  Set.mem_Icc

theorem latticeBox_def {d L : ℕ} (B : LatticeBoxIdx d L) :
    latticeBox B = Set.univ.pi fun r ↦ latticeInterval (B r) := by rfl

@[simp, grind =]
theorem mem_latticeBox {d L : ℕ} {B : LatticeBoxIdx d L} {x : Fin d → ℝ} :
    x ∈ latticeBox B ↔ ∀ r, x r ∈ latticeInterval (B r) := by
  simp [latticeBox]

@[measurability]
theorem measurableSet_latticeInterval {L : ℕ} (j : LatticeIntervalIdx L) :
    MeasurableSet (latticeInterval j) :=
  measurableSet_Icc

@[measurability]
theorem measurableSet_latticeBox {d L : ℕ} (B : LatticeBoxIdx d L) :
    MeasurableSet (latticeBox B) :=
  MeasurableSet.univ_pi fun r ↦ measurableSet_latticeInterval (B r)

/-- Every 1D lattice interval is contained in `[0, 1]`. -/
theorem latticeInterval_subset_Icc_zero_one {L : ℕ} (j : LatticeIntervalIdx L) :
    latticeInterval j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  rw [mem_latticeInterval] at ht
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (L - 1) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  exact ⟨ht.1, ht.2.trans ((div_le_one hpow).2 hj)⟩

private lemma exists_finset_dyadicInterval_aux (L : ℕ) :
    ∀ r : ℕ, r < L → ∀ k : ℕ, k < 2 ^ r →
      ∃ S : Finset (DyadicIntervalIdx L),
        S.card ≤ r ∧ (∀ I ∈ S, (I.1 : ℕ) ≤ r) ∧
          ∀ t : ℝ, ¬ IsDyadicGridPt L t →
            (Set.Icc (0 : ℝ) ((k : ℝ) / 2 ^ r)).indicator (fun _ ↦ (1 : ℝ)) t =
              ∑ I ∈ S, (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) t := by
  intro r
  induction r with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    refine ⟨∅, le_rfl, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ isDyadicGridPt_zero L)
    have hnot : t ∉ Set.Icc (0 : ℝ) ((k : ℝ) / 2 ^ 0) := by
      rw [hk0]
      simp only [Nat.cast_zero, pow_zero, div_one, Set.mem_Icc]
      intro ⟨h0, hle⟩
      exact ht0 (le_antisymm hle h0)
    rw [Set.indicator_of_notMem hnot, Finset.sum_empty]
  | succ r ih =>
    intro hrL k hk
    have hrL' : r < L := Nat.lt_of_succ_lt hrL
    have hq_lt : k / 2 < 2 ^ r := by
      have : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      rw [pow_succ'] at hk
      omega
    obtain ⟨S', hS'_card, hS'_lvl, hS'_ind⟩ := ih hrL' (k / 2) hq_lt
    by_cases heven : k % 2 = 0
    · refine ⟨S', hS'_card.trans (Nat.le_succ r),
        fun I hI ↦ (hS'_lvl I hI).trans (Nat.le_succ r), fun t ht ↦ ?_⟩
      have hk_cast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k = 2 * (k / 2))
      have hkeq : (k : ℝ) / 2 ^ (r + 1) = ((k / 2 : ℕ) : ℝ) / 2 ^ r := by
        rw [hk_cast, pow_succ']
        ring
      rw [hkeq]
      exact hS'_ind t ht
    · have hk2 : k = 2 * (k / 2) + 1 := by omega
      have h2q_lt : 2 * (k / 2) < 2 ^ (r + 1) := by omega
      let I₀ : DyadicIntervalIdx L := ⟨⟨r + 1, hrL⟩, ⟨2 * (k / 2), h2q_lt⟩⟩
      have hI₀_notMem : I₀ ∉ S' := fun hmem ↦ by
        have hle := hS'_lvl I₀ hmem
        change r + 1 ≤ r at hle
        omega
      refine ⟨insert I₀ S', ?_, ?_, fun t ht ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hI₀_notMem]
        exact Nat.succ_le_succ hS'_card
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl | hI'
        · exact le_rfl
        · exact (hS'_lvl I hI').trans (Nat.le_succ r)
      · rw [Finset.sum_insert hI₀_notMem, ← hS'_ind t ht]
        have hmid_grid : IsDyadicGridPt L (((k / 2 : ℕ) : ℝ) / 2 ^ r) :=
          isDyadicGridPt_of_le (by omega : r ≤ L - 1) hq_lt.le
        have hne_mid : t ≠ ((k / 2 : ℕ) : ℝ) / 2 ^ r := fun h ↦ ht (h ▸ hmid_grid)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
        have hleft_eq : (2 * ((k / 2 : ℕ) : ℝ)) / 2 ^ (r + 1) =
            ((k / 2 : ℕ) : ℝ) / 2 ^ r := by
          rw [pow_succ']
          ring
        have hk_cast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast hk2
        have hright_eq : (2 * ((k / 2 : ℕ) : ℝ) + 1) / 2 ^ (r + 1) =
            (k : ℝ) / 2 ^ (r + 1) := by
          rw [hk_cast]
        have hI₀_eq : dyadicInterval I₀ =
            Set.Icc (((k / 2 : ℕ) : ℝ) / 2 ^ r) ((k : ℝ) / 2 ^ (r + 1)) := by
          change Set.Icc ((↑(2 * (k / 2)) : ℝ) / 2 ^ (r + 1))
            (((↑(2 * (k / 2)) : ℝ) + 1) / 2 ^ (r + 1)) = _
          push_cast
          rw [hleft_eq, hright_eq]
        rw [hI₀_eq]
        have hmid_lt_right : ((k / 2 : ℕ) : ℝ) / 2 ^ r < (k : ℝ) / 2 ^ (r + 1) := by
          rw [← hleft_eq, ← hright_eq]
          exact div_lt_div_of_pos_right (by linarith) hpow1_pos
        rcases lt_or_gt_of_ne hne_mid with hlt | hgt
        · have hnot_I₀ : t ∉ Set.Icc (((k / 2 : ℕ) : ℝ) / 2 ^ r) ((k : ℝ) / 2 ^ (r + 1)) := by
            simp [not_le.mpr hlt]
          have hiff : t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / 2 ^ (r + 1)) ↔
              t ∈ Set.Icc (0 : ℝ) (((k / 2 : ℕ) : ℝ) / 2 ^ r) := by
            simp only [Set.mem_Icc]
            exact ⟨fun ⟨h0, _⟩ ↦ ⟨h0, hlt.le⟩,
              fun ⟨h0, _⟩ ↦ ⟨h0, (hlt.trans hmid_lt_right).le⟩⟩
          rw [Set.indicator_of_notMem hnot_I₀, zero_add]
          by_cases hm : t ∈ Set.Icc (0 : ℝ) (((k / 2 : ℕ) : ℝ) / 2 ^ r)
          · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
        · have hnot_left : t ∉ Set.Icc (0 : ℝ) (((k / 2 : ℕ) : ℝ) / 2 ^ r) := by
            simp [not_le.mpr hgt]
          have hiff : t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / 2 ^ (r + 1)) ↔
              t ∈ Set.Icc (((k / 2 : ℕ) : ℝ) / 2 ^ r) ((k : ℝ) / 2 ^ (r + 1)) := by
            simp only [Set.mem_Icc]
            have hmid_nn : 0 ≤ ((k / 2 : ℕ) : ℝ) / 2 ^ r := by positivity
            exact ⟨fun ⟨_, hk'⟩ ↦ ⟨hgt.le, hk'⟩,
              fun ⟨_, hk'⟩ ↦ ⟨(hmid_nn.trans_lt hgt).le, hk'⟩⟩
          rw [Set.indicator_of_notMem hnot_left, add_zero]
          by_cases hm : t ∈ Set.Icc (((k / 2 : ℕ) : ℝ) / 2 ^ r) ((k : ℝ) / 2 ^ (r + 1))
          · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]

/-- For `1 ≤ L`, every 1D lattice interval can be partitioned off dyadic grid points into at most
`L` dyadic intervals. -/
theorem exists_finset_dyadicInterval_partition {L : ℕ} (hL : 1 ≤ L)
    (j : LatticeIntervalIdx L) :
    ∃ S : Finset (DyadicIntervalIdx L), S.card ≤ L ∧
      ∀ t : ℝ, ¬ IsDyadicGridPt L t →
        (latticeInterval j).indicator (fun _ ↦ (1 : ℝ)) t =
          ∑ I ∈ S, (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) t := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
  · obtain ⟨S, hcard, _, hind⟩ := exists_finset_dyadicInterval_aux L (L - 1)
      (Nat.sub_lt hL zero_lt_one) ((j : ℕ) + 1) hlt
    refine ⟨S, hcard.trans (Nat.sub_le L 1), fun t ht ↦ ?_⟩
    have hEq : latticeInterval j =
        Set.Icc (0 : ℝ) ((((j : ℕ) + 1 : ℕ) : ℝ) / 2 ^ (L - 1)) := by
      rw [latticeInterval_def]
      push_cast
      rfl
    rw [hEq]
    exact hind t ht
  · let I₀ : DyadicIntervalIdx L := ⟨⟨0, hL⟩, ⟨0, by norm_num⟩⟩
    refine ⟨{I₀}, by simpa using hL, fun t _ ↦ ?_⟩
    have hI₀ : dyadicInterval I₀ = latticeInterval j := by
      have hj1 : (((j : ℝ) + 1) / 2 ^ (L - 1)) = 1 := by
        have h : ((j : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (L - 1) := by exact_mod_cast heq
        rw [show (j : ℝ) + 1 = ((j : ℕ) + 1 : ℝ) by rfl, h, div_self (by positivity)]
      rw [dyadicInterval_def, latticeInterval_def, hj1]
      simp [I₀]
    rw [Finset.sum_singleton, hI₀]

/-- Bounding weighted sums over all dyadic boxes by `M` bounds weighted sums over every lattice
box by `L ^ d * M`, provided nonzero-weight points lie in `InUnitCubeOffDyadicGrid d L`. -/
theorem abs_sum_mul_indicator_latticeBox_le {d L m : ℕ} (hL : 1 ≤ L)
    {w : Fin m → ℝ} {x : Fin m → Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcube : ∀ i, w i ≠ 0 → InUnitCubeOffDyadicGrid d L (x i))
    (hbound : ∀ B : DyadicBoxIdx d L,
      |∑ i : Fin m, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤ M)
    (B' : LatticeBoxIdx d L) :
    |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤
      (L : ℝ) ^ d * M := by
  choose S hS_card hS_ind using fun r : Fin d ↦ exists_finset_dyadicInterval_partition hL (B' r)
  let boxFinset : Finset (DyadicBoxIdx d L) := Fintype.piFinset S
  have hcard : boxFinset.card ≤ L ^ d := by
    calc
      boxFinset.card = ∏ r : Fin d, (S r).card := Fintype.card_piFinset S
      _ ≤ ∏ _r : Fin d, L := by
          gcongr with r
          exact hS_card r
      _ = L ^ d := by simp
  have hpt : ∀ i : Fin m,
      w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i) =
        ∑ B ∈ boxFinset, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
    intro i
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hx : InUnitCubeOffDyadicGrid d L (x i) := hcube i hwi
      have hind_lat : (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i) =
          ∏ r : Fin d, (latticeInterval (B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i r) := by
        classical
        by_cases hm : x i ∈ latticeBox B'
        · rw [Set.indicator_of_mem hm]
          rw [mem_latticeBox] at hm
          exact (Finset.prod_eq_one fun r _ ↦ Set.indicator_of_mem (hm r) _).symm
        · rw [Set.indicator_of_notMem hm]
          rw [mem_latticeBox, not_forall] at hm
          obtain ⟨r₀, hr₀⟩ := hm
          exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
      have hind_dyad : ∀ B : DyadicBoxIdx d L,
          (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i) =
            ∏ r : Fin d, (dyadicInterval (B r)).indicator (fun _ ↦ (1 : ℝ)) (x i r) := by
        intro B
        classical
        by_cases hm : x i ∈ dyadicBox B
        · rw [Set.indicator_of_mem hm]
          rw [mem_dyadicBox] at hm
          exact (Finset.prod_eq_one fun r _ ↦ Set.indicator_of_mem (hm r) _).symm
        · rw [Set.indicator_of_notMem hm]
          rw [mem_dyadicBox, not_forall] at hm
          obtain ⟨r₀, hr₀⟩ := hm
          exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
      rw [hind_lat]
      have hcoord_eq :
          (∏ r : Fin d, (latticeInterval (B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i r)) =
            ∏ r : Fin d, ∑ I ∈ S r, (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) (x i r) :=
        Finset.prod_congr rfl fun r _ ↦ hS_ind r (x i r) (hx.2 r)
      rw [hcoord_eq, Finset.prod_univ_sum S
        (fun r I ↦ (dyadicInterval I).indicator (fun _ ↦ (1 : ℝ)) (x i r))]
      have hbox_sum :
          (∑ B ∈ boxFinset, ∏ r : Fin d,
            (dyadicInterval (B r)).indicator (fun _ ↦ (1 : ℝ)) (x i r)) =
            ∑ B ∈ boxFinset, (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
        Finset.sum_congr rfl fun B _ ↦ (hind_dyad B).symm
      rw [hbox_sum, Finset.mul_sum]
  calc
    |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)|
      = |∑ i : Fin m, ∑ B ∈ boxFinset, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)| := by
          refine congrArg abs (Finset.sum_congr rfl fun i _ ↦ hpt i)
    _ = |∑ B ∈ boxFinset, ∑ i : Fin m, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)| := by
          rw [Finset.sum_comm]
    _ ≤ ∑ B ∈ boxFinset, |∑ i : Fin m, w i * (dyadicBox B).indicator (fun _ ↦ (1 : ℝ)) (x i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ boxFinset, M := Finset.sum_le_sum fun B _ ↦ hbound B
    _ = (boxFinset.card : ℝ) * M := by simp
    _ ≤ ((L ^ d : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
    _ = (L : ℝ) ^ d * M := by push_cast; rfl

/-! ### Step 4: Slices and anchored-box rounding -/

/-- Index type for thin dyadic slices `(r, j)` where coordinate `r : Fin d` lies in
`[j / 2 ^ (L - 1), (j + 1) / 2 ^ (L - 1)]` and all other coordinates lie in `[0, 1]`. -/
abbrev SliceIdx (d L : ℕ) : Type := Fin d × Fin (2 ^ (L - 1))

theorem sliceIdx_def (d L : ℕ) : SliceIdx d L = (Fin d × Fin (2 ^ (L - 1))) := rfl

/-- The total number of slices is `d * 2 ^ (L - 1)`. -/
theorem card_sliceIdx (d L : ℕ) : Fintype.card (SliceIdx d L) = d * 2 ^ (L - 1) := by
  simp

/-- The slice set `[0, 1]^d ∩ {x | x S.1 ∈ [S.2 / 2^(L-1), (S.2 + 1) / 2^(L-1)]}`. -/
noncomputable def unitSlice {d L : ℕ} (S : SliceIdx d L) : Set (Fin d → ℝ) :=
  {x | (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) ∧
    x S.1 ∈ Set.Icc ((S.2 : ℝ) / 2 ^ (L - 1)) (((S.2 : ℝ) + 1) / 2 ^ (L - 1))}

theorem unitSlice_def {d L : ℕ} (S : SliceIdx d L) :
    unitSlice S =
      {x | (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) ∧
        x S.1 ∈ Set.Icc ((S.2 : ℝ) / 2 ^ (L - 1)) (((S.2 : ℝ) + 1) / 2 ^ (L - 1))} := by
  rfl

@[simp, grind =]
theorem mem_unitSlice {d L : ℕ} {S : SliceIdx d L} {x : Fin d → ℝ} :
    x ∈ unitSlice S ↔
      (∀ r, 0 ≤ x r ∧ x r ≤ 1) ∧
        (S.2 : ℝ) / 2 ^ (L - 1) ≤ x S.1 ∧ x S.1 ≤ ((S.2 : ℝ) + 1) / 2 ^ (L - 1) :=
  Iff.rfl

@[measurability]
theorem measurableSet_unitSlice {d L : ℕ} (S : SliceIdx d L) :
    MeasurableSet (unitSlice S) := by
  have hset : unitSlice S =
      (⋂ r : Fin d, (fun x : Fin d → ℝ ↦ x r) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        ((fun x : Fin d → ℝ ↦ x S.1) ⁻¹'
          Set.Icc ((S.2 : ℝ) / 2 ^ (L - 1)) (((S.2 : ℝ) + 1) / 2 ^ (L - 1))) := by
    ext x
    simp [unitSlice]
  rw [hset]
  exact (MeasurableSet.iInter fun r ↦ measurableSet_Icc.preimage (measurable_pi_apply r)).inter
    (measurableSet_Icc.preimage (measurable_pi_apply S.1))

/-- Number of points among `x 0, ..., x (m - 1)` falling in slice `S`. -/
noncomputable def slicePointCount {d L m : ℕ} (x : Fin m → Fin d → ℝ)
    (S : SliceIdx d L) : ℝ :=
  ∑ i : Fin m, (unitSlice S).indicator (fun _ ↦ (1 : ℝ)) (x i)

theorem slicePointCount_def {d L m : ℕ} (x : Fin m → Fin d → ℝ) (S : SliceIdx d L) :
    slicePointCount x S = ∑ i : Fin m, (unitSlice S).indicator (fun _ ↦ (1 : ℝ)) (x i) := by rfl

/-- Every slice point count is nonnegative. -/
theorem slicePointCount_nonneg {d L m : ℕ} (x : Fin m → Fin d → ℝ) (S : SliceIdx d L) :
    0 ≤ slicePointCount x S :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- At most `m` points fall in any slice `S`. -/
theorem slicePointCount_le_nat {d L m : ℕ} (x : Fin m → Fin d → ℝ) (S : SliceIdx d L) :
    slicePointCount x S ≤ m := by
  calc
    slicePointCount x S ≤ ∑ _i : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h : x i ∈ unitSlice S <;> simp [h]
    _ = m := by simp

/-- `slicePointCount` is measurable in the sample tuple `x`. -/
@[fun_prop]
theorem measurable_slicePointCount {d L m : ℕ} (S : SliceIdx d L) :
    Measurable (fun x : Fin m → Fin d → ℝ ↦ slicePointCount x S) := by
  unfold slicePointCount
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator (measurableSet_unitSlice S)).comp (measurable_pi_apply i)

/-- Maximum number of points among `x 0, ..., x (m - 1)` falling in any slice `S`. -/
noncomputable def maxSlicePointCount {d L m : ℕ} (x : Fin m → Fin d → ℝ) : ℝ :=
  ((Finset.univ : Finset (SliceIdx d L)).sup
    fun S ↦ (⟨slicePointCount x S, slicePointCount_nonneg x S⟩ : NNReal) : NNReal)

theorem maxSlicePointCount_def {d L m : ℕ} (x : Fin m → Fin d → ℝ) :
    maxSlicePointCount (L := L) x =
      ((Finset.univ : Finset (SliceIdx d L)).sup
        fun S ↦ (⟨slicePointCount x S, slicePointCount_nonneg x S⟩ : NNReal) : NNReal) := by
  rfl

/-- `maxSlicePointCount` is nonnegative. -/
theorem maxSlicePointCount_nonneg {d L m : ℕ} (x : Fin m → Fin d → ℝ) :
    0 ≤ maxSlicePointCount (L := L) x :=
  NNReal.coe_nonneg _

/-- Each slice point count is bounded above by `maxSlicePointCount`. -/
theorem slicePointCount_le_maxSlicePointCount {d L m : ℕ} (x : Fin m → Fin d → ℝ)
    (S : SliceIdx d L) :
    slicePointCount x S ≤ maxSlicePointCount (L := L) x := by
  exact_mod_cast Finset.le_sup
    (f := fun T : SliceIdx d L ↦ (⟨slicePointCount x T, slicePointCount_nonneg x T⟩ : NNReal))
    (Finset.mem_univ S)

/-- `maxSlicePointCount` is bounded above by `m`. -/
theorem maxSlicePointCount_le_nat {d L m : ℕ} (x : Fin m → Fin d → ℝ) :
    maxSlicePointCount (L := L) x ≤ m := by
  exact_mod_cast Finset.sup_le fun S _ ↦
    (by exact_mod_cast slicePointCount_le_nat x S :
      (⟨slicePointCount x S, slicePointCount_nonneg x S⟩ : NNReal) ≤ (m : NNReal))

/-- For `0 ≤ c`, `maxSlicePointCount (L := L) x ≤ c` iff every slice has count `≤ c`. -/
theorem maxSlicePointCount_le_iff {d L m : ℕ} {x : Fin m → Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxSlicePointCount (L := L) x ≤ c ↔ ∀ S : SliceIdx d L, slicePointCount x S ≤ c := by
  constructor
  · intro h S
    exact (slicePointCount_le_maxSlicePointCount x S).trans h
  · intro h
    lift c to NNReal using hc
    exact_mod_cast Finset.sup_le fun S _ ↦ (by exact_mod_cast h S :
      (⟨slicePointCount x S, slicePointCount_nonneg x S⟩ : NNReal) ≤ c)

private lemma measurable_finset_sup_slicePointCount {d L m : ℕ} (s : Finset (SliceIdx d L)) :
    Measurable (fun x : Fin m → Fin d → ℝ ↦
      ((s.sup (fun S ↦ (⟨slicePointCount x S, slicePointCount_nonneg x S⟩ : NNReal)) : NNReal) :
        ℝ)) := by
  classical
  let f : (Fin m → Fin d → ℝ) → SliceIdx d L → NNReal :=
    fun x T ↦ ⟨slicePointCount x T, slicePointCount_nonneg x T⟩
  change Measurable (fun x : Fin m → Fin d → ℝ ↦ ((s.sup (f x) : NNReal) : ℝ))
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, bot_eq_zero', NNReal.coe_zero]
    exact measurable_const
  | insert S s hS ih =>
    have hcoe : ∀ x : Fin m → Fin d → ℝ,
        ((insert S s |>.sup (f x) : NNReal) : ℝ) =
          max (slicePointCount x S) ((s.sup (f x) : NNReal) : ℝ) := fun x ↦ by
      rw [Finset.sup_insert]
      rfl
    simp_rw [hcoe]
    exact (measurable_slicePointCount S).max ih

/-- `maxSlicePointCount` is measurable in the sample tuple `x`. -/
@[fun_prop]
theorem measurable_maxSlicePointCount (d L m : ℕ) :
    Measurable (fun x : Fin m → Fin d → ℝ ↦ maxSlicePointCount (L := L) x) :=
  measurable_finset_sup_slicePointCount Finset.univ

private lemma exists_latticeInterval_round {L : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : LatticeIntervalIdx L,
      (j : ℝ) / 2 ^ (L - 1) ≤ t ∧ t ≤ ((j : ℝ) + 1) / 2 ^ (L - 1) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
  have hN : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨⟨2 ^ (L - 1) - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · dsimp only
      have hj : ((2 ^ (L - 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by
        exact_mod_cast Nat.sub_le (2 ^ (L - 1)) 1
      exact (div_le_one hpow).2 hj
    · dsimp only
      have hj : ((2 ^ (L - 1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (L - 1) := by
        exact_mod_cast Nat.sub_add_cancel hN
      rw [hj, div_self hpow.ne']
  · have hmul_nn : 0 ≤ t * (2 : ℝ) ^ (L - 1) := mul_nonneg ht.1 hpow.le
    have hmul_lt : t * (2 : ℝ) ^ (L - 1) < (2 : ℝ) ^ (L - 1) := by nlinarith
    set k : ℕ := Nat.floor (t * (2 : ℝ) ^ (L - 1))
    have hk_lt : k < 2 ^ (L - 1) := by
      rw [Nat.floor_lt hmul_nn]
      exact_mod_cast hmul_lt
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · exact (div_le_iff₀ hpow).2 (Nat.floor_le hmul_nn)
    · exact (le_div_iff₀ hpow).2 (Nat.lt_floor_add_one _).le

/-- Rounding an anchored box `[0, b] ⊆ [0, 1]^d` up to a lattice box `B'` encloses `[0, b]`,
covers `latticeBox B' \ [0, b]` by `d` slices, and bounds the weighted discrepancy on `[0, b]` by
that on `B'` plus `d * maxSlicePointCount (L := L) x`. -/
theorem exists_latticeBox_approx_bound {d L m : ℕ} (hL : 1 ≤ L)
    {w : Fin m → ℝ} (hw : ∀ i, |w i| ≤ 1) (x : Fin m → Fin d → ℝ)
    {b : Fin d → ℝ} (hb : ∀ r, b r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ B' : LatticeBoxIdx d L,
      Set.Icc 0 b ⊆ latticeBox B' ∧
      latticeBox B' \ Set.Icc 0 b ⊆ ⋃ r : Fin d, unitSlice (r, B' r) ∧
      |∑ i : Fin m, w i * (Set.Icc 0 b).indicator (fun _ ↦ (1 : ℝ)) (x i)| ≤
        |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)| +
          (d : ℝ) * maxSlicePointCount (L := L) x := by
  cases L with
  | zero => exact absurd hL (by decide)
  | succ L' =>
    choose B' hB'_lo hB'_hi using fun r : Fin d ↦
      exists_latticeInterval_round (L := L' + 1) (hb r)
    have hsub : Set.Icc 0 b ⊆ latticeBox B' := fun y hy ↦ by
      rw [mem_latticeBox]
      intro r
      rw [mem_latticeInterval]
      exact ⟨hy.1 r, (hy.2 r).trans (hB'_hi r)⟩
    have hsdiff : latticeBox B' \ Set.Icc 0 b ⊆ ⋃ r : Fin d, unitSlice (r, B' r) := by
      intro y ⟨hy_box, hy_not⟩
      rw [mem_latticeBox] at hy_box
      have hy_cube : ∀ s : Fin d, y s ∈ Set.Icc (0 : ℝ) 1 :=
        fun s ↦ latticeInterval_subset_Icc_zero_one (B' s) (hy_box s)
      have hnot_le : ¬ y ≤ b := fun hle ↦ hy_not ⟨fun s ↦ (hy_cube s).1, hle⟩
      rw [Pi.le_def, not_forall] at hnot_le
      obtain ⟨r, hr⟩ := hnot_le
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      rw [mem_unitSlice]
      exact ⟨hy_cube, (hB'_lo r).trans (lt_of_not_ge hr).le,
        (mem_latticeInterval.mp (hy_box r)).2⟩
    refine ⟨B', hsub, hsdiff, ?_⟩
    let diff : Fin m → ℝ := fun i ↦
      (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i) -
        (Set.Icc 0 b).indicator (fun _ ↦ (1 : ℝ)) (x i)
    have hdiff_nn : ∀ i, 0 ≤ diff i := fun i ↦ by
      dsimp only [diff]
      exact sub_nonneg.mpr (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) _)
    have hdiff_le : ∀ i,
        diff i ≤ ∑ r : Fin d, (unitSlice (r, B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
      intro i
      classical
      by_cases hm_box : x i ∈ latticeBox B'
      · by_cases hm_b : x i ∈ Set.Icc 0 b
        · simp only [diff, hm_box, hm_b, Set.indicator_of_mem, sub_self]
          exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        · have hm_u : x i ∈ ⋃ r : Fin d, unitSlice (r, B' r) := hsdiff ⟨hm_box, hm_b⟩
          obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hm_u
          simp only [diff, hm_box, Set.indicator_of_mem, hm_b, not_false_eq_true,
            Set.indicator_of_notMem, sub_zero]
          calc
            (1 : ℝ) = (unitSlice (r₀, B' r₀)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
                (Set.indicator_of_mem hr₀ (fun _ ↦ (1 : ℝ))).symm
            _ ≤ ∑ r : Fin d, (unitSlice (r, B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
                Finset.single_le_sum
                  (f := fun r : Fin d ↦ (unitSlice (r, B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i))
                  (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ r₀)
      · have hm_b : x i ∉ Set.Icc 0 b := fun h ↦ hm_box (hsub h)
        simp only [diff, hm_box, hm_b, not_false_eq_true, Set.indicator_of_notMem, sub_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hsplit :
        (∑ i : Fin m, w i * (Set.Icc 0 b).indicator (fun _ ↦ (1 : ℝ)) (x i)) =
          (∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)) -
            ∑ i : Fin m, w i * diff i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [diff]
      ring
    have hdiff_abs :
        |∑ i : Fin m, w i * diff i| ≤ (d : ℝ) * maxSlicePointCount (L := L' + 1) x := by
      calc
        |∑ i : Fin m, w i * diff i|
          ≤ ∑ i : Fin m, |w i * diff i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |w i| * diff i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hdiff_nn i)]
        _ ≤ ∑ i : Fin m, 1 * diff i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (hdiff_nn i)
        _ = ∑ i : Fin m, diff i := by simp
        _ ≤ ∑ i : Fin m, ∑ r : Fin d, (unitSlice (r, B' r)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
            Finset.sum_le_sum fun i _ ↦ hdiff_le i
        _ = ∑ r : Fin d, slicePointCount x (r, B' r) := by
            rw [Finset.sum_comm]
            rfl
        _ ≤ ∑ _r : Fin d, maxSlicePointCount (L := L' + 1) x :=
            Finset.sum_le_sum fun r _ ↦ slicePointCount_le_maxSlicePointCount x (r, B' r)
        _ = (d : ℝ) * maxSlicePointCount (L := L' + 1) x := by simp
    calc
      |∑ i : Fin m, w i * (Set.Icc 0 b).indicator (fun _ ↦ (1 : ℝ)) (x i)|
        = |(∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)) -
            ∑ i : Fin m, w i * diff i| := by rw [hsplit]
      _ ≤ |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)| +
            |∑ i : Fin m, w i * diff i| := abs_sub _ _
      _ ≤ |∑ i : Fin m, w i * (latticeBox B').indicator (fun _ ↦ (1 : ℝ)) (x i)| +
            (d : ℝ) * maxSlicePointCount (L := L' + 1) x := add_le_add le_rfl hdiff_abs

/-! ### Step 3 & Chernoff appendix: Binomial slice concentration and tail expectation -/

private lemma uniformMeasure_zero_one_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc a b) = b - a := by
  have hinter : volume (Set.Icc a b ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) := by
    refine le_antisymm ?_ ?_
    · exact (measure_mono Set.inter_subset_left).trans_eq Real.volume_Icc
    · rw [← Real.volume_Ioo]
      exact measure_mono fun t ht ↦
        ⟨⟨ht.1.le, ht.2.le⟩, ha.trans_lt ht.1, ht.2.le.trans hb⟩
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter]
  norm_num [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Under any measure on `Fin d → ℝ` with uniform marginals on `[0, 1]`, each slice has real
measure `(1 / 2) ^ (L - 1)`. -/
theorem measureReal_unitSlice_eq {d L : ℕ} {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (S : SliceIdx d L) :
    μ.real (unitSlice S) = (1 / 2 : ℝ) ^ (L - 1) := by
  have hcube : ∀ r : Fin d, ∀ᵐ z ∂μ, z r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    have hae : ∀ᵐ t ∂TauCeti.Probability.uniformMeasure 0 1, t ∈ Set.Icc (0 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
    rw [← (hmarginals r).map_eq] at hae
    exact ae_of_ae_map (hmarginals r).aemeasurable hae
  rw [← ae_all_iff] at hcube
  have hae_set :
      unitSlice S =ᵐ[μ]
        (fun z : Fin d → ℝ ↦ z S.1) ⁻¹'
          Set.Icc ((S.2 : ℝ) / 2 ^ (L - 1)) (((S.2 : ℝ) + 1) / 2 ^ (L - 1)) := by
    filter_upwards [hcube] with z hz
    have hz' : ∀ r, 0 ≤ z r ∧ z r ≤ 1 := fun r ↦ hz r
    simp [hz']
  rw [measureReal_congr hae_set, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hmarginals S.1).aemeasurable measurableSet_Icc,
    (hmarginals S.1).map_eq]
  change (TauCeti.Probability.uniformMeasure 0 1).real
    (Set.Icc ((S.2 : ℝ) / 2 ^ (L - 1)) (((S.2 : ℝ) + 1) / 2 ^ (L - 1))) = (1 / 2 : ℝ) ^ (L - 1)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
  have hj1 : ((S.2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (L - 1) := by
    exact_mod_cast Nat.succ_le_of_lt S.2.isLt
  rw [uniformMeasure_zero_one_Icc (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hpow.le) ((div_le_one hpow).2 hj1)]
  rw [← sub_div, add_sub_cancel_left, one_div_pow]

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half_le : exp (1 / 2 : ℝ) ≤ 2 := by
    rw [exp_neg] at hhalf
    have hpos : 0 < exp (1 / 2 : ℝ) := exp_pos _
    rw [le_inv_comm₀ (by positivity) hpos] at hhalf
    linarith
  have h1 : exp 1 = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := by
    rw [← exp_add]
    norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

private lemma sum_exp_neg_succ_le_one (m : ℕ) :
    ∑ k ∈ Finset.range m, exp (-((k : ℝ) + 1)) ≤ 1 := by
  have hexp_le_half : exp (-1) ≤ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ', pow_one]
      have hshift :
          ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1 + 1) =
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
      rw [hshift]
      linarith
  calc
    ∑ k ∈ Finset.range m, exp (-((k : ℝ) + 1))
      = ∑ k ∈ Finset.range m, (exp (-1)) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← exp_nat_mul]
          congr 1
          push_cast
          ring
    _ ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (exp_pos _).le hexp_le_half _
    _ ≤ 1 := hgeom m

/-- Chernoff upper-tail bound (`≤`) for a single slice point count `slicePointCount`. -/
theorem prob_slicePointCount_ge_le {d L m n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : m ≤ 2 * n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {x : Fin m → Ω → Fin d → ℝ}
    (hlaw : ∀ i, HasLaw (x i) μ P) (hindep : iIndepFun x P)
    (S : SliceIdx d L) (u : ℝ) :
    P.real {ω | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) +
      log ((d : ℝ) * 2 ^ (L - 1)) + u ≤ slicePointCount (fun i ↦ x i ω) S} ≤
        exp (-u) / ((d : ℝ) * 2 ^ (L - 1)) := by
  cases L with
  | zero => exact absurd hL (by decide)
  | succ L' =>
    let ind : (Fin d → ℝ) → ℝ := (unitSlice S).indicator (fun _ ↦ (1 : ℝ))
    let Y : Fin m → Ω → ℝ := fun i ω ↦ ind (x i ω)
    have hind_meas : Measurable ind := measurable_const.indicator (measurableSet_unitSlice S)
    have hY_aemeas : ∀ i, AEMeasurable (Y i) P :=
      fun i ↦ hind_meas.comp_aemeasurable (hlaw i).aemeasurable
    have hY_indep : iIndepFun Y P :=
      hindep.comp₀ (fun _ ↦ ind) (fun i ↦ (hlaw i).aemeasurable)
        (fun _ ↦ hind_meas.aemeasurable)
    have hY_01 : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦ by
      classical
      by_cases hx : x i ω ∈ unitSlice S
      · simp [Y, ind, hx]
      · simp [Y, ind, hx]
    have hY_int_exp : ∀ i, Integrable (fun ω ↦ exp (1 * Y i ω)) P := fun i ↦
      integrable_exp_mul_of_mem_Icc (hY_aemeas i) (ae_of_all P fun ω ↦ hY_01 i ω)
    have hsum_int_exp : Integrable (fun ω ↦ exp (1 * ∑ i : Fin m, Y i ω)) P :=
      hY_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ hY_aemeas i)
        (fun i _ ↦ hY_int_exp i)
    set p : ℝ := (1 / 2 : ℝ) ^ (L' + 1 - 1)
    have hY_integral : ∀ i, ∫ ω, Y i ω ∂P = p := fun i ↦ by
      calc
        ∫ ω, ind (x i ω) ∂P = ∫ z, ind z ∂(P.map (x i)) :=
            (integral_map (hlaw i).aemeasurable hind_meas.aestronglyMeasurable).symm
        _ = ∫ z, ind z ∂μ := by rw [(hlaw i).map_eq]
        _ = μ.real (unitSlice S) := integral_indicator_one (measurableSet_unitSlice S)
        _ = p := measureReal_unitSlice_eq hmarginals S
    have hY_mgf : ∀ i, mgf (Y i) P 1 ≤ exp (p * (exp 1 - 1)) := fun i ↦ by
      have hpt : ∀ ω, exp (1 * Y i ω) = 1 + Y i ω * (exp 1 - 1) := fun ω ↦ by
        classical
        by_cases hx : x i ω ∈ unitSlice S
        · simp [Y, ind, hx]
        · simp [Y, ind, hx]
      have hYi_int : Integrable (Y i) P :=
        Integrable.of_mem_Icc 0 1 (hY_aemeas i) (ae_of_all P fun ω ↦ hY_01 i ω)
      calc
        mgf (Y i) P 1 = ∫ ω, (1 + Y i ω * (exp 1 - 1)) ∂P := by
            simp_rw [mgf, hpt]
        _ = 1 + (∫ ω, Y i ω ∂P) * (exp 1 - 1) := by
            rw [integral_add (integrable_const 1) (hYi_int.mul_const _), integral_const,
              integral_mul_const, probReal_univ, one_smul]
        _ = 1 + p * (exp 1 - 1) := by rw [hY_integral i]
        _ ≤ exp (p * (exp 1 - 1)) := by linarith [Real.add_one_le_exp (p * (exp 1 - 1))]
    have hsum_mgf : mgf (fun ω ↦ ∑ i : Fin m, Y i ω) P 1 ≤
        exp ((m : ℝ) * (p * (exp 1 - 1))) := by
      rw [hY_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hY_aemeas i)]
      calc
        ∏ _i : Fin m, mgf (Y _i) P 1 ≤ ∏ _i : Fin m, exp (p * (exp 1 - 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ hY_mgf i
        _ = (exp (p * (exp 1 - 1))) ^ m := by simp
        _ = exp ((m : ℝ) * (p * (exp 1 - 1))) := by rw [← exp_nat_mul]
    set a : ℝ := 16 * (n : ℝ) * p + log ((d : ℝ) * 2 ^ (L' + 1 - 1)) + u
    have hchernoff : P.real {ω | a ≤ ∑ i : Fin m, Y i ω} ≤
        exp (-1 * a) * mgf (fun ω ↦ ∑ i : Fin m, Y i ω) P 1 :=
      measure_ge_le_exp_mul_mgf a zero_le_one hsum_int_exp
    have hZ_eq : ∀ ω, slicePointCount (fun i ↦ x i ω) S = ∑ i : Fin m, Y i ω :=
      fun _ ↦ rfl
    simp_rw [hZ_eq]
    have hd_pos : (0 : ℝ) < (d : ℝ) * 2 ^ (L' + 1 - 1) := by
      have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
    have hp_nn : 0 ≤ p := by positivity
    have hexp1_nn : 0 ≤ exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_bound : -1 * a + (m : ℝ) * (p * (exp 1 - 1)) ≤
        -log ((d : ℝ) * 2 ^ (L' + 1 - 1)) - u := by
      have hm1 : (m : ℝ) * (p * (exp 1 - 1)) ≤ 2 * (n : ℝ) * (p * (exp 1 - 1)) :=
        mul_le_mul_of_nonneg_right hm_le (mul_nonneg hp_nn hexp1_nn)
      have he9 : 2 * (n : ℝ) * p * (exp 1 - 9) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hp_nn)
          (by linarith [exp_one_le_four])
      dsimp only [a]
      linarith
    calc
      P.real {ω | 16 * (n : ℝ) * p + log ((d : ℝ) * 2 ^ (L' + 1 - 1)) + u ≤ ∑ i : Fin m, Y i ω}
        ≤ exp (-1 * a) * exp ((m : ℝ) * (p * (exp 1 - 1))) :=
            hchernoff.trans (mul_le_mul_of_nonneg_left hsum_mgf (exp_pos _).le)
      _ = exp (-1 * a + (m : ℝ) * (p * (exp 1 - 1))) := (exp_add _ _).symm
      _ ≤ exp (-log ((d : ℝ) * 2 ^ (L' + 1 - 1)) - u) := exp_le_exp.mpr hexp_bound
      _ = exp (-u) / ((d : ℝ) * 2 ^ (L' + 1 - 1)) := by
          rw [sub_eq_add_neg, exp_add, exp_neg, exp_log hd_pos, mul_comm, ← div_eq_mul_inv]

/-- Chernoff upper-tail bound (`<`) for a single slice point count `slicePointCount`. -/
theorem prob_slicePointCount_gt_le {d L m n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : m ≤ 2 * n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {x : Fin m → Ω → Fin d → ℝ}
    (hlaw : ∀ i, HasLaw (x i) μ P) (hindep : iIndepFun x P)
    (S : SliceIdx d L) (u : ℝ) :
    P.real {ω | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) +
      log ((d : ℝ) * 2 ^ (L - 1)) + u < slicePointCount (fun i ↦ x i ω) S} ≤
        exp (-u) / ((d : ℝ) * 2 ^ (L - 1)) := by
  have hsub :
      {ω | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) +
        log ((d : ℝ) * 2 ^ (L - 1)) + u < slicePointCount (fun i ↦ x i ω) S} ⊆
      {ω | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) +
        log ((d : ℝ) * 2 ^ (L - 1)) + u ≤ slicePointCount (fun i ↦ x i ω) S} :=
    Set.ofPred_subset_ofPred.mpr fun _ h ↦ le_of_lt h
  exact (measureReal_mono hsub).trans
    (prob_slicePointCount_ge_le hd hL hm P hmarginals hlaw hindep S u)

/-- Union bound over all `d * 2 ^ (L - 1)` slices for `maxSlicePointCount`. -/
theorem prob_maxSlicePointCount_gt_le {d L m n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : m ≤ 2 * n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {x : Fin m → Ω → Fin d → ℝ}
    (hlaw : ∀ i, HasLaw (x i) μ P) (hindep : iIndepFun x P) (u : ℝ) :
    P.real {ω | 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) +
      log ((d : ℝ) * 2 ^ (L - 1)) + u < maxSlicePointCount (L := L) (fun i ↦ x i ω)} ≤
      exp (-u) := by
  set A : ℝ := 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) + log ((d : ℝ) * 2 ^ (L - 1))
  have hne : (Finset.univ : Finset (SliceIdx d L)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, Nat.pow_pos zero_lt_two⟩), Finset.mem_univ _⟩
  have hsub :
      {ω | A + u < maxSlicePointCount (L := L) (fun i ↦ x i ω)} ⊆
        ⋃ S : SliceIdx d L, {ω | A + u < slicePointCount (fun i ↦ x i ω) S} := by
    intro ω hω
    let f : SliceIdx d L → NNReal :=
      fun T ↦ ⟨slicePointCount (fun i ↦ x i ω) T, slicePointCount_nonneg (fun i ↦ x i ω) T⟩
    obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup Finset.univ hne f
    have hmax : maxSlicePointCount (L := L) (fun i ↦ x i ω) =
        slicePointCount (fun i ↦ x i ω) S := by
      change ((Finset.univ.sup f : NNReal) : ℝ) = _
      rw [hS]
      rfl
    refine Set.mem_iUnion.mpr ⟨S, ?_⟩
    simpa [hmax] using hω
  have hden_ne : (d : ℝ) * 2 ^ (L - 1) ≠ 0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  calc
    P.real {ω | A + u < maxSlicePointCount (L := L) (fun i ↦ x i ω)}
      ≤ P.real (⋃ S : SliceIdx d L, {ω | A + u < slicePointCount (fun i ↦ x i ω) S}) :=
          measureReal_mono hsub
    _ ≤ ∑ S : SliceIdx d L, P.real {ω | A + u < slicePointCount (fun i ↦ x i ω) S} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _S : SliceIdx d L, exp (-u) / ((d : ℝ) * 2 ^ (L - 1)) :=
          Finset.sum_le_sum fun S _ ↦
            prob_slicePointCount_gt_le hd hL hm P hmarginals hlaw hindep S u
    _ = ((Fintype.card (SliceIdx d L) : ℕ) : ℝ) * (exp (-u) / ((d : ℝ) * 2 ^ (L - 1))) := by
          simp
    _ = ((d : ℝ) * 2 ^ (L - 1)) * (exp (-u) / ((d : ℝ) * 2 ^ (L - 1))) := by
          rw [card_sliceIdx]
          push_cast
          rfl
    _ = exp (-u) := mul_div_cancel₀ _ hden_ne

/-- `maxSlicePointCount` is integrable whenever the coordinate vectors `x i` are a.e. measurable
(in particular, when each `x i` has law `μ`). -/
theorem integrable_maxSlicePointCount {d L m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {μ : Measure (Fin d → ℝ)} {x : Fin m → Ω → Fin d → ℝ}
    (hlaw : ∀ i, HasLaw (x i) μ P) :
    Integrable (fun ω ↦ maxSlicePointCount (L := L) (fun i ↦ x i ω)) P := by
  have hpi : AEMeasurable (fun ω ↦ fun i : Fin m ↦ x i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hae : AEMeasurable (fun ω ↦ maxSlicePointCount (L := L) (fun i ↦ x i ω)) P :=
    (measurable_maxSlicePointCount d L m).comp_aemeasurable hpi
  exact Integrable.of_mem_Icc 0 (m : ℝ) hae
    (ae_of_all P fun ω ↦ ⟨maxSlicePointCount_nonneg _, maxSlicePointCount_le_nat _⟩)

/-- Expected maximum slice occupancy bound via elementary unit-step tail integration. -/
theorem integral_maxSlicePointCount_le {d L m n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : m ≤ 2 * n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure (Fin d → ℝ)}
    (hmarginals : ∀ r : Fin d,
      HasLaw (fun z : Fin d → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {x : Fin m → Ω → Fin d → ℝ}
    (hlaw : ∀ i, HasLaw (x i) μ P) (hindep : iIndepFun x P) :
    ∫ ω, maxSlicePointCount (L := L) (fun i ↦ x i ω) ∂P ≤
      16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) + log ((d : ℝ) * 2 ^ (L - 1)) + 2 := by
  let Z : Ω → ℝ := fun ω ↦ maxSlicePointCount (L := L) (fun i ↦ x i ω)
  have hZ_aemeas : AEMeasurable Z P :=
    (measurable_maxSlicePointCount d L m).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)
  let Z' : Ω → ℝ := fun ω ↦ min (max (hZ_aemeas.mk Z ω) 0) (m : ℝ)
  have hZ'_meas : Measurable Z' :=
    (hZ_aemeas.measurable_mk.max measurable_const).min measurable_const
  have hZ'_ae : Z =ᵐ[P] Z' := by
    filter_upwards [hZ_aemeas.ae_eq_mk] with ω hω
    have h0 : 0 ≤ Z ω := maxSlicePointCount_nonneg _
    have hm' : Z ω ≤ m := maxSlicePointCount_le_nat _
    dsimp only [Z']
    rw [← hω, max_eq_left h0, min_eq_left hm']
  set A : ℝ := 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) + log ((d : ℝ) * 2 ^ (L - 1))
  have hA_nn : 0 ≤ A := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L - 1) := one_le_pow₀ (by norm_num)
    have hlog : 0 ≤ log ((d : ℝ) * 2 ^ (L - 1)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 hpow1)
    have h16 : 0 ≤ 16 * (n : ℝ) * ((1 / 2 : ℝ) ^ (L - 1)) := by positivity
    exact add_nonneg h16 hlog
  let indk : ℕ → Ω → ℝ := fun k ↦
    ({ω : Ω | A + ((k : ℝ) + 1) < Z' ω}).indicator (fun _ ↦ (1 : ℝ))
  have hindk_meas : ∀ k : ℕ, MeasurableSet {ω : Ω | A + ((k : ℝ) + 1) < Z' ω} :=
    fun k ↦ measurableSet_lt measurable_const hZ'_meas
  have hZ'_pt : ∀ ω, Z' ω ≤ A + 1 + ∑ k ∈ Finset.range m, indk k ω := by
    intro ω
    have hZ'_nn : 0 ≤ Z' ω := le_min (le_max_right _ _) (Nat.cast_nonneg m)
    have hZ'_le : Z' ω ≤ m := min_le_right _ _
    by_cases hle : Z' ω ≤ A + 1
    · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, indk k ω :=
        Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith
    · have hgt : A + 1 < Z' ω := lt_of_not_ge hle
      set K : ℕ := Nat.ceil (Z' ω - A - 1)
      have hK_le_m : K ≤ m := Nat.ceil_le.mpr (by linarith)
      have hZ_le_K : Z' ω - A - 1 ≤ (K : ℝ) := Nat.le_ceil _
      have hK_le_sum : (K : ℝ) ≤ ∑ k ∈ Finset.range m, indk k ω := by
        calc
          (K : ℝ) = ∑ _k ∈ Finset.range K, (1 : ℝ) := by simp
          _ = ∑ k ∈ Finset.range K, indk k ω := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_lt : k < K := Finset.mem_range.mp hk
              have hk_real : (k : ℝ) < Z' ω - A - 1 := Nat.lt_ceil.mp hk_lt
              have hmem : ω ∈ {ω' : Ω | A + ((k : ℝ) + 1) < Z' ω'} := by
                change A + ((k : ℝ) + 1) < Z' ω
                linarith
              exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
          _ ≤ ∑ k ∈ Finset.range m, indk k ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_le_m)
                fun k _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith
  have hZ'_int : Integrable Z' P :=
    (integrable_maxSlicePointCount P hlaw).congr hZ'_ae
  have hindk_int : ∀ k : ℕ, Integrable (indk k) P := fun k ↦
    (integrable_const (1 : ℝ)).indicator (hindk_meas k)
  have hrhs_int : Integrable (fun ω ↦ A + 1 + ∑ k ∈ Finset.range m, indk k ω) P :=
    (integrable_const (A + 1)).add (integrable_finsetSum _ fun k _ ↦ hindk_int k)
  have htail_k : ∀ k : ℕ, ∫ ω, indk k ω ∂P ≤ exp (-((k : ℝ) + 1)) := fun k ↦ by
    have hset_ae :
        {ω : Ω | A + ((k : ℝ) + 1) < Z' ω} =ᵐ[P]
          {ω : Ω | A + ((k : ℝ) + 1) < Z ω} := by
      filter_upwards [hZ'_ae] with ω hω
      rw [hω]
    calc
      ∫ ω, indk k ω ∂P = P.real {ω : Ω | A + ((k : ℝ) + 1) < Z' ω} :=
          integral_indicator_one (hindk_meas k)
      _ = P.real {ω : Ω | A + ((k : ℝ) + 1) < Z ω} := measureReal_congr hset_ae
      _ ≤ exp (-((k : ℝ) + 1)) :=
          prob_maxSlicePointCount_gt_le hd hL hm P hmarginals hlaw hindep ((k : ℝ) + 1)
  calc
    ∫ ω, Z ω ∂P = ∫ ω, Z' ω ∂P := integral_congr_ae hZ'_ae
    _ ≤ ∫ ω, (A + 1 + ∑ k ∈ Finset.range m, indk k ω) ∂P :=
        integral_mono hZ'_int hrhs_int hZ'_pt
    _ = (A + 1) + ∑ k ∈ Finset.range m, ∫ ω, indk k ω ∂P := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hindk_int k),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun k _ ↦ hindk_int k]
    _ ≤ (A + 1) + ∑ k ∈ Finset.range m, exp (-((k : ℝ) + 1)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ htail_k k)
    _ ≤ (A + 1) + 1 := add_le_add le_rfl (sum_exp_neg_succ_le_one m)
    _ = A + 2 := by ring

/-- Joint intended-domain non-vacuity witness: on the `[0, 1]^2` i.i.d. uniform product space
`Fin 2 → Fin 2 → ℝ` (`d = 2`, `L = 2`, `n = 1`, `m = 2`), all marginal, law, independence,
almost-sure off-grid, slice concentration, and tail expectation hypotheses hold simultaneously. -/
theorem exists_nontrivial_dyadicSlices_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (P : Measure (Fin 2 → Fin 2 → ℝ)),
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure P ∧
      (∀ r : Fin 2,
        HasLaw (fun z : Fin 2 → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      (∀ i : Fin 2, HasLaw (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω i) μ P) ∧
      iIndepFun (fun i (ω : Fin 2 → Fin 2 → ℝ) ↦ ω i) P ∧
      (∀ᵐ z ∂μ, InUnitCubeOffDyadicGrid 2 2 z) ∧
      ∫ ω, maxSlicePointCount (L := 2) (fun i ↦ ω i) ∂P ≤
        16 * (1 : ℝ) * ((1 / 2 : ℝ) ^ (2 - 1)) + log ((2 : ℝ) * 2 ^ (2 - 1)) + 2 := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hm_marg : ∀ r : Fin 2,
      HasLaw (fun z : Fin 2 → ℝ ↦ z r) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    fun r ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) r).hasLaw
  have hm_law : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).hasLaw
  have hm_indep : iIndepFun (fun i (ω : Fin 2 → Fin 2 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  refine ⟨μ, P, hμ_prob, hP_prob, hm_marg, hm_law, hm_indep,
    ae_inUnitCubeOffDyadicGrid_of_uniformMarginals hm_marg, ?_⟩
  simpa using integral_maxSlicePointCount_le (d := 2) (L := 2) (m := 2) (n := 1)
    (by decide) (by decide) (by decide) P hm_marg hm_law hm_indep

end Papers.arxiv_2506_20932
