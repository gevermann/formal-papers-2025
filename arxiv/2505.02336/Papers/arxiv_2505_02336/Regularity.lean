module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CompactDimension
public import Papers.arxiv_2505_02336.OverlapBounds

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Papers.arxiv_2505_02336.ExtremeDimensions
import Papers.arxiv_2505_02336.GeneralDimension
import Papers.arxiv_2505_02336.PrimitiveProducts
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Ahlfors Regularity, Density-One Overlap Patterns, and Periodic Overlap Classes

Ahlfors--David regularity and six-dimension coincidence theorems for moving-hole survivor sets
`MovingHole.survivorSet b ω` (`arXiv:2505.02336`) across global, eventual, density-one, periodic
(`L_{p,q}`), and mixed overlap-distinctness hole sequences:

- **Global and eventual overlap/distinctness**: Globally or eventually progressively overlapping
  (resp. totally distinct) sequences yield Ahlfors--David regular survivor sets of dimension
  `log (poRoot b m) / log b` (resp. `log (tdRoot b m) / log b`) for Pisot roots in `(b - 1, b)`.
- **Density-one patterns and sharpness**: Maximal run bounds via `poPositionCount` and
  `tdPositionCount` evaluate five fractal dimensions under density `1`, while dyadic sparse-block
  sequences separate `lowerDim` or `assouadDim` so `survivorSet b ω` fails regularity.
- **Periodic class `L_{p,q}` and mixed pattern**: For `p, q ≥ 1`, `periodicOverlapSet b m p q` is
  uncountable with `(log λ_{p,q} / ((p + q) log b))`-Ahlfors--David regular survivor sets whose
  dimensions are dense in `[log (tdRoot b m) / log b, log (poRoot b m) / log b]`; `IsMixedPattern`
  yields `(log (mixRoot b m) / log b)`-Ahlfors--David regularity (`3 ≤ b`, `3 ≤ m`).

## Main declarations

* `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_isProgressivelyOverlapping`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_isTotallyDistinct`,
  `MovingHole.IsEventuallyProgressivelyOverlapping`, `MovingHole.IsEventuallyTotallyDistinct`.
* `MovingHole.poPositionSet`, `MovingHole.tdPositionSet`, `MovingHole.poPositionCount`,
  `MovingHole.tdPositionCount`, `MovingHole.exists_div_sum_wordCountVec_positionCount_bounds`,
  `MovingHole.dimensions_survivorSet_of_tendsto_poPositionCount`,
  `MovingHole.dimensions_survivorSet_of_tendsto_tdPositionCount`,
  `MovingHole.exists_tendsto_poPositionCount_and_lowerDim_lt_dimH`,
  `MovingHole.exists_tendsto_tdPositionCount_and_packingDim_lt_assouadDim`.
* `MovingHole.periodicOverlapSet`, `MovingHole.periodicOverlapRoot`,
  `MovingHole.uncountable_periodicOverlapSet`, `MovingHole.closure_periodicOverlapDim_eq_Icc`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_mem_periodicOverlapSet`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_isMixedPattern`.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - `\label{thm:H=P=B=AOP}`: `MovingHole.ahlforsRegular_and_isPisot_of_isProgressivelyOverlapping`,
    `MovingHole.ahlforsRegular_and_isPisot_of_isTotallyDistinct`.
  - `\label{rem:eventually-PO}`: `MovingHole.IsEventuallyProgressivelyOverlapping`,
    `MovingHole.IsEventuallyTotallyDistinct`,
    `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_isEventuallyProgressivelyOverlapping`,
    `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_isEventuallyTotallyDistinct`.
  - `\label{sec:regularity}`, `\label{eq:almost-PO}`: `MovingHole.poPositionCount`,
    `MovingHole.tdPositionCount`, `MovingHole.dimensions_survivorSet_of_tendsto_poPositionCount`,
    `MovingHole.dimensions_survivorSet_of_tendsto_tdPositionCount`,
    `MovingHole.exists_tendsto_poPositionCount_and_lowerDim_lt_dimH`,
    `MovingHole.exists_tendsto_tdPositionCount_and_packingDim_lt_assouadDim`.
  - `\label{thm:L-p-q}`, `\label{eq:mix}`: `MovingHole.periodicOverlapSet`,
    `MovingHole.uncountable_periodicOverlapSet`, `MovingHole.closure_periodicOverlapDim_eq_Icc`,
    `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_mem_periodicOverlapSet`,
    `MovingHole.ahlforsRegular_and_isPisot_of_isMixedPattern`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace MovingHole

/-! ### 1. Global and eventual progressive overlap and total distinctness -/
section GlobalAndEventualRegularity
variable {b m : ℕ}
/-- For `3 ≤ b` and `2 ≤ m`, every progressively overlapping hole sequence `ω` yields a
`(Real.log (poRoot b m) / Real.log b)`-Ahlfors--David regular survivor set `survivorSet b ω`. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_isProgressivelyOverlapping (hb : 3 ≤ b)
    (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} (hω : IsProgressivelyOverlapping ω) :
    IsAhlforsDavidRegularSet (Real.log (poRoot b m) / Real.log b) (survivorSet b ω) := by
  obtain ⟨C₂, hC₂, hpo, -⟩ := exists_card_survivorWords_bounds_po_td hb hm
  exact isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) (one_lt_poRoot hb hm)
    (zero_lt_one.trans hC₂) fun k _ ↦ hpo ω hω k
/-- For `3 ≤ b`, `2 ≤ m`, and `IsProgressivelyOverlapping ω`, all six fractal dimensions of
`survivorSet b ω` equal `ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem six_dimensions_survivorSet_of_isProgressivelyOverlapping (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : IsProgressivelyOverlapping ω) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_isProgressivelyOverlapping hb hm hω)
/-- For `3 ≤ b`, `2 ≤ m`, and `IsProgressivelyOverlapping ω`, `survivorSet b ω` is
`(Real.log (poRoot b m) / Real.log b)`-Ahlfors--David regular, where `poRoot b m` is the Pisot root
of `poPoly b m` in `(b - 1, b)`. -/
theorem ahlforsRegular_and_isPisot_of_isProgressivelyOverlapping (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : IsProgressivelyOverlapping ω) :
    IsAhlforsDavidRegularSet (Real.log (poRoot b m) / Real.log b) (survivorSet b ω) ∧
      TauCeti.IsPisot (poRoot b m) ∧ poRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      Polynomial.aeval (poRoot b m) (poPoly b m) = 0 :=
  ⟨isAhlforsDavidRegularSet_survivorSet_of_isProgressivelyOverlapping hb hm hω,
    isPisot_poRoot hb hm, poRoot_mem_Ioo hb hm, poRoot_aeval hb hm⟩
/-- For `3 ≤ b` and `2 ≤ m`, every totally distinct hole sequence `ω` yields a
`(Real.log (tdRoot b m) / Real.log b)`-Ahlfors--David regular survivor set `survivorSet b ω`. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_isTotallyDistinct (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : IsTotallyDistinct ω) :
    IsAhlforsDavidRegularSet (Real.log (tdRoot b m) / Real.log b) (survivorSet b ω) := by
  obtain ⟨C₂, hC₂, -, htd⟩ := exists_card_survivorWords_bounds_po_td hb hm
  exact isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) (one_lt_tdRoot hb hm)
    (zero_lt_one.trans hC₂) fun k _ ↦ htd ω hω k
/-- For `3 ≤ b`, `2 ≤ m`, and `IsTotallyDistinct ω`, all six fractal dimensions of
`survivorSet b ω` equal `ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)`. -/
theorem six_dimensions_survivorSet_of_isTotallyDistinct (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : IsTotallyDistinct ω) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_isTotallyDistinct hb hm hω)
/-- For `3 ≤ b`, `2 ≤ m`, and `IsTotallyDistinct ω`, `survivorSet b ω` is
`(Real.log (tdRoot b m) / Real.log b)`-Ahlfors--David regular, where `tdRoot b m` is the Pisot root
of `tdPoly b m` in `(b - 1, b)`. -/
theorem ahlforsRegular_and_isPisot_of_isTotallyDistinct (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : IsTotallyDistinct ω) :
    IsAhlforsDavidRegularSet (Real.log (tdRoot b m) / Real.log b) (survivorSet b ω) ∧
      TauCeti.IsPisot (tdRoot b m) ∧ tdRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      Polynomial.aeval (tdRoot b m) (tdPoly b m) = 0 :=
  ⟨isAhlforsDavidRegularSet_survivorSet_of_isTotallyDistinct hb hm hω,
    isPisot_tdRoot hb hm, tdRoot_mem_Ioo hb hm, tdRoot_aeval hb hm⟩
/-- A hole sequence `ω` is eventually progressively overlapping if there exists `k₀ ≥ 1` such that
`IsProgressivelyOverlappingAt ω k` holds for all `k ≥ k₀`. -/
def IsEventuallyProgressivelyOverlapping (ω : ℕ → Fin m → Fin b) : Prop :=
  ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsProgressivelyOverlappingAt ω k
theorem isEventuallyProgressivelyOverlapping_def (ω : ℕ → Fin m → Fin b) :
    IsEventuallyProgressivelyOverlapping ω =
      (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsProgressivelyOverlappingAt ω k) := rfl
@[simp, grind =] theorem isEventuallyProgressivelyOverlapping_iff (ω : ℕ → Fin m → Fin b) :
    IsEventuallyProgressivelyOverlapping ω ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsProgressivelyOverlappingAt ω k := Iff.rfl
/-- Every globally progressively overlapping sequence is eventually progressively overlapping. -/
theorem IsProgressivelyOverlapping.isEventuallyProgressivelyOverlapping
    {ω : ℕ → Fin m → Fin b} (hω : IsProgressivelyOverlapping ω) :
    IsEventuallyProgressivelyOverlapping ω := by
  rw [isProgressivelyOverlapping_def] at hω; exact ⟨1, le_rfl, fun k _ ↦ hω k⟩
/-- A hole sequence `ω` is eventually totally distinct if there exists `k₀ ≥ 1` such that
`IsTotallyDistinctAt ω k` holds for all `k ≥ k₀`. -/
def IsEventuallyTotallyDistinct (ω : ℕ → Fin m → Fin b) : Prop :=
  ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsTotallyDistinctAt ω k
theorem isEventuallyTotallyDistinct_def (ω : ℕ → Fin m → Fin b) : IsEventuallyTotallyDistinct ω =
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsTotallyDistinctAt ω k) := rfl
@[simp, grind =] theorem isEventuallyTotallyDistinct_iff (ω : ℕ → Fin m → Fin b) :
    IsEventuallyTotallyDistinct ω ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsTotallyDistinctAt ω k := Iff.rfl
/-- Every globally totally distinct sequence is eventually totally distinct. -/
theorem IsTotallyDistinct.isEventuallyTotallyDistinct {ω : ℕ → Fin m → Fin b}
    (hω : IsTotallyDistinct ω) : IsEventuallyTotallyDistinct ω := by
  rw [isTotallyDistinct_def] at hω; exact ⟨1, le_rfl, fun k _ ↦ hω k⟩
/-- Strict-implication witness (`2 ≤ b`, `2 ≤ m`) for `IsEventuallyProgressivelyOverlapping`. -/
theorem exists_isEventuallyProgressivelyOverlapping_and_not_isProgressivelyOverlapping
    (hb : 2 ≤ b) (hm : 2 ≤ m) : ∃ ω : ℕ → Fin m → Fin b,
      IsEventuallyProgressivelyOverlapping ω ∧ ¬ IsProgressivelyOverlapping ω := by
  let ω : ℕ → Fin m → Fin b := fun k _ ↦ if k = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  refine ⟨ω, ⟨m, by omega, fun k hk ↦ ?_⟩, fun hpo ↦ ?_⟩
  · rw [isProgressivelyOverlappingAt_iff]; intro j hj1 hj2 i _
    simp [ω, show k ≠ 0 by omega, show k - j ≠ 0 by omega]
  · simpa [ω] using congrArg Fin.val
      ((isProgressivelyOverlapping_iff ω).mp hpo 1 le_rfl 0 (by omega))
/-- Non-tautology witness (`2 ≤ b`, `2 ≤ m`) for `IsEventuallyProgressivelyOverlapping`. -/
theorem exists_not_isEventuallyProgressivelyOverlapping (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, ¬ IsEventuallyProgressivelyOverlapping ω := by
  let ω : ℕ → Fin m → Fin b := fun k _ ↦ if k % 2 = 0 then ⟨0, by omega⟩ else ⟨1, hb⟩
  refine ⟨ω, fun ⟨k₀, hk₀, h⟩ ↦ ?_⟩
  have hv := congrArg Fin.val ((isProgressivelyOverlappingAt_iff ω k₀).mp (h k₀ le_rfl) 1 le_rfl
    (le_min hk₀ (by omega)) 0 (by omega))
  by_cases hev : k₀ % 2 = 0
  · simp [ω, hev, show ¬ ((k₀ - 1) % 2 = 0) by omega] at hv
  · simp [ω, hev, show (k₀ - 1) % 2 = 0 by omega] at hv
/-- Strict-implication witness (`2 ≤ b`, `2 ≤ m`) for `IsEventuallyTotallyDistinct`. -/
theorem exists_isEventuallyTotallyDistinct_and_not_isTotallyDistinct (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, IsEventuallyTotallyDistinct ω ∧ ¬ IsTotallyDistinct ω := by
  let ω (k : ℕ) (p : Fin m) : Fin b :=
    if k ≤ 1 then ⟨0, by omega⟩ else if p.1 = 0 then ⟨0, by omega⟩ else ⟨1, hb⟩
  refine ⟨ω, ⟨m + 1, by omega, fun k hk ↦ ?_⟩, fun htd ↦ ?_⟩
  · rw [isTotallyDistinctAt_iff]; intro j hj1 hj2
    have hjm : j ≤ m - 1 := hj2.trans (min_le_right _ _)
    refine ⟨0, by omega, fun heq ↦ ?_⟩; have hv := congrArg Fin.val heq
    simp [ω, show ¬ (k ≤ 1) by omega, show ¬ (k - j ≤ 1) by omega, show j ≠ 0 by omega] at hv
  · rw [isTotallyDistinct_def] at htd; exact ((isTotallyDistinctAt_iff ω 1).mp (htd 1) 1 le_rfl
      (le_min le_rfl (by omega))).choose_spec.choose_spec (by simp [ω])
/-- Non-tautology witness (`2 ≤ b`, `2 ≤ m`) for `IsEventuallyTotallyDistinct`. -/
theorem exists_not_isEventuallyTotallyDistinct (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, ¬ IsEventuallyTotallyDistinct ω :=
  ⟨fun _ _ ↦ ⟨0, by omega⟩, fun ⟨k₀, hk₀, h⟩ ↦ ((isTotallyDistinctAt_iff _ k₀).mp (h k₀ le_rfl) 1
    le_rfl (le_min hk₀ (by omega))).choose_spec.choose_spec rfl⟩
/-- For `3 ≤ b`, `2 ≤ m`, and `IsEventuallyProgressivelyOverlapping ω`, `survivorSet b ω` is
`(Real.log (poRoot b m) / Real.log b)`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_isEventuallyProgressivelyOverlapping
    (hb : 3 ≤ b) (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b}
    (hω : IsEventuallyProgressivelyOverlapping ω) :
    IsAhlforsDavidRegularSet (Real.log (poRoot b m) / Real.log b) (survivorSet b ω) := by
  obtain ⟨k₀, _, hk₀⟩ := hω; obtain ⟨C, hC, hbnd⟩ :=
    exists_card_survivorWords_bounds_eventually_po hb hm ⟨k₀, hk₀⟩
  exact isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) (one_lt_poRoot hb hm)
    (zero_lt_one.trans hC) fun k _ ↦ hbnd k
/-- For `3 ≤ b`, `2 ≤ m`, and `IsEventuallyProgressivelyOverlapping ω`, all six fractal dimensions
of `survivorSet b ω` equal `ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem six_dimensions_survivorSet_of_isEventuallyProgressivelyOverlapping (hb : 3 ≤ b)
    (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} (hω : IsEventuallyProgressivelyOverlapping ω) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_isEventuallyProgressivelyOverlapping hb hm hω)
/-- For `3 ≤ b`, `2 ≤ m`, and `IsEventuallyTotallyDistinct ω`, `survivorSet b ω` is
`(Real.log (tdRoot b m) / Real.log b)`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_isEventuallyTotallyDistinct
    (hb : 3 ≤ b) (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} (hω : IsEventuallyTotallyDistinct ω) :
    IsAhlforsDavidRegularSet (Real.log (tdRoot b m) / Real.log b) (survivorSet b ω) := by
  obtain ⟨k₀, _, hk₀⟩ := hω; obtain ⟨C, hC, hbnd⟩ :=
    exists_card_survivorWords_bounds_eventually_td hb hm ⟨k₀, hk₀⟩
  exact isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) (one_lt_tdRoot hb hm)
    (zero_lt_one.trans hC) fun k _ ↦ hbnd k
/-- For `3 ≤ b`, `2 ≤ m`, and `IsEventuallyTotallyDistinct ω`, all six fractal dimensions of
`survivorSet b ω` equal `ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)`. -/
theorem six_dimensions_survivorSet_of_isEventuallyTotallyDistinct
    (hb : 3 ≤ b) (hm : 2 ≤ m) {ω : ℕ → Fin m → Fin b} (hω : IsEventuallyTotallyDistinct ω) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_isEventuallyTotallyDistinct hb hm hω)
end GlobalAndEventualRegularity

/-! ### 2. Density-one overlap/distinctness patterns and extremal sharpness -/
section DensityOneRegularity
variable {b m : ℕ}

/-- Constructive decidability of `IsProgressivelyOverlappingAt ω k`. -/
instance instDecidableIsProgressivelyOverlappingAt (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    Decidable (IsProgressivelyOverlappingAt ω k) :=
  decidable_of_iff (∀ j : Fin (min k (m - 1) + 1), 1 ≤ j.1 →
      ∀ i : Fin (m - j.1), ω k ⟨i.1, by omega⟩ = ω (k - j.1) ⟨j.1 + i.1, by omega⟩)
    (by rw [isProgressivelyOverlappingAt_iff]
        exact ⟨fun h j hj1 hj2 i hi ↦ h ⟨j, by omega⟩ hj1 ⟨i, hi⟩,
          fun h j hj1 i ↦ h j.1 hj1 (by omega) i.1 i.2⟩)
/-- Constructive decidability of `IsTotallyDistinctAt ω k`. -/
instance instDecidableIsTotallyDistinctAt (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    Decidable (IsTotallyDistinctAt ω k) :=
  decidable_of_iff (∀ j : Fin (min k (m - 1) + 1), 1 ≤ j.1 →
      ∃ i : Fin (m - j.1), ω k ⟨i.1, by omega⟩ ≠ ω (k - j.1) ⟨j.1 + i.1, by omega⟩)
    (by rw [isTotallyDistinctAt_iff]
        exact ⟨fun h j hj1 hj2 ↦ let ⟨i, hi⟩ := h ⟨j, by omega⟩ hj1; ⟨i.1, i.2, hi⟩,
          fun h j hj1 ↦ let ⟨i, hi, hne⟩ := h j.1 hj1 (by omega); ⟨⟨i, hi⟩, hne⟩⟩)
private lemma ncard_posFilterSet_inter_Ioc {P : ℕ → Prop} [DecidablePred P] (n : ℕ) :
    ({k : ℕ | 1 ≤ k ∧ P k} ∩ Set.Ioc 0 n).ncard = ((Finset.Icc 1 n).filter P).card := by
  have heq : {k : ℕ | 1 ≤ k ∧ P k} ∩ Set.Ioc 0 n = ↑((Finset.Icc 1 n).filter P) := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Ioc, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, hP⟩, _, hn⟩ ↦ ⟨⟨h1, hn⟩, hP⟩, fun ⟨⟨h1, hn⟩, hP⟩ ↦ ⟨⟨h1, hP⟩, by omega, hn⟩⟩
  rw [heq, Set.ncard_coe_finset]
/-- Set `\Lambda_{\mathrm{PO}}^\omega` of indices `k ≥ 1` where `ω` is progressively overlapping. -/
def poPositionSet (ω : ℕ → Fin m → Fin b) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ IsProgressivelyOverlappingAt ω k}
theorem poPositionSet_def (ω : ℕ → Fin m → Fin b) :
    poPositionSet ω = {k : ℕ | 1 ≤ k ∧ IsProgressivelyOverlappingAt ω k} := rfl
@[simp, grind =] theorem mem_poPositionSet_iff (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    k ∈ poPositionSet ω ↔ 1 ≤ k ∧ IsProgressivelyOverlappingAt ω k := Iff.rfl
/-- Set `\Lambda_{\mathrm{TD}}^\omega` of indices `k ≥ 1` where `ω` is totally distinct. -/
def tdPositionSet (ω : ℕ → Fin m → Fin b) : Set ℕ := {k : ℕ | 1 ≤ k ∧ IsTotallyDistinctAt ω k}
theorem tdPositionSet_def (ω : ℕ → Fin m → Fin b) :
    tdPositionSet ω = {k : ℕ | 1 ≤ k ∧ IsTotallyDistinctAt ω k} := rfl
@[simp, grind =] theorem mem_tdPositionSet_iff (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    k ∈ tdPositionSet ω ↔ 1 ≤ k ∧ IsTotallyDistinctAt ω k := Iff.rfl
/-- Counting function `#(\Lambda_{\mathrm{PO}}^\omega \cap (0, n])`. -/
def poPositionCount (ω : ℕ → Fin m → Fin b) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (IsProgressivelyOverlappingAt ω)).card
theorem poPositionCount_def (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    poPositionCount ω n = ((Finset.Icc 1 n).filter (IsProgressivelyOverlappingAt ω)).card := rfl
private lemma poPositionCount_le (ω : ℕ → Fin m → Fin b) (n : ℕ) : poPositionCount ω n ≤ n := by
  rw [poPositionCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)
/-- Set-cardinality bridge `(poPositionSet ω ∩ Set.Ioc 0 n).ncard = poPositionCount ω n`. -/
theorem ncard_poPositionSet_inter_Ioc (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    (poPositionSet ω ∩ Set.Ioc 0 n).ncard = poPositionCount ω n := ncard_posFilterSet_inter_Ioc n
/-- Counting function `#(\Lambda_{\mathrm{TD}}^\omega \cap (0, n])`. -/
def tdPositionCount (ω : ℕ → Fin m → Fin b) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (IsTotallyDistinctAt ω)).card
theorem tdPositionCount_def (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    tdPositionCount ω n = ((Finset.Icc 1 n).filter (IsTotallyDistinctAt ω)).card := rfl
private lemma tdPositionCount_le (ω : ℕ → Fin m → Fin b) (n : ℕ) : tdPositionCount ω n ≤ n := by
  rw [tdPositionCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)
/-- Set-cardinality bridge `(tdPositionSet ω ∩ Set.Ioc 0 n).ncard = tdPositionCount ω n`. -/
theorem ncard_tdPositionSet_inter_Ioc (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    (tdPositionSet ω ∩ Set.Ioc 0 n).ncard = tdPositionCount ω n := ncard_posFilterSet_inter_Ioc n
private lemma last_false_or_all_true (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((∀ j : ℕ, 1 ≤ j → j ≤ k → P j) ∧ ((Finset.Icc 1 k).filter P).card = k) ∨
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ∧ ¬ P n ∧ (∀ j : ℕ, n < j → j ≤ k → P j) ∧
        ((Finset.Icc 1 k).filter P).card = ((Finset.Icc 1 (n - 1)).filter P).card + (k - n) := by
  let Bad : Finset ℕ := (Finset.Icc 1 k).filter fun j ↦ ¬ P j
  by_cases hBad : Bad.Nonempty
  · right; let n : ℕ := Bad.max' hBad
    obtain ⟨⟨hn1, hnk⟩, hn_not⟩ :=
      Finset.mem_filter.mp (Finset.max'_mem Bad hBad) |>.imp_left Finset.mem_Icc.mp
    have htail : ∀ j : ℕ, n < j → j ≤ k → P j := fun j _ hjk ↦ by
      by_contra hj_not
      linarith [Finset.le_max' Bad j
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjk⟩, hj_not⟩)]
    refine ⟨n, hn1, hnk, hn_not, htail, ?_⟩
    have hpart : (Finset.Icc 1 k).filter P =
        (Finset.Icc 1 (n - 1)).filter P ∪ Finset.Icc (n + 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      refine ⟨fun ⟨⟨hj1, hjk⟩, hPj⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hjn : j < n
        · exact Or.inl ⟨⟨hj1, by omega⟩, hPj⟩
        · have hjne : j ≠ n := by rintro rfl; exact hn_not hPj
          exact Or.inr ⟨by omega, hjk⟩
      · rcases h with ⟨⟨hj1, _⟩, hPj⟩ | ⟨_, hjk⟩
        · exact ⟨⟨hj1, by omega⟩, hPj⟩
        · exact ⟨⟨by omega, hjk⟩, htail j (by omega) hjk⟩
    have hdisj : Disjoint ((Finset.Icc 1 (n - 1)).filter P) (Finset.Icc (n + 1) k) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj1 hj2; omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, Nat.card_Icc]; omega
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hBad
    have hall : ∀ j : ℕ, 1 ≤ j → j ≤ k → P j := fun j hj1 hjk ↦ by
      by_contra hj_not; exact Finset.notMem_empty j
        (hBad ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjk⟩, hj_not⟩)
    exact ⟨hall, by rw [Finset.filter_true_of_mem fun j hj ↦
      hall j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]; simp⟩
private lemma sum_wordCountVec_eq_mul_normalized (hb : 2 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {M : Matrix (Fin m) (Fin m) ℝ} {t p : ℕ}
    (hevol : wordCountVec ω (t + p) = wordCountVec ω t ᵥ* M ^ p) :
    ∃ v ∈ simplexCone b m, ∑ i : Fin m, wordCountVec ω (t + p) i =
      (∑ i : Fin m, wordCountVec ω t i) * ∑ i : Fin m, (v ᵥ* M ^ p) i := by
  let S : ℝ := ∑ i, wordCountVec ω t i; have hS_pos : 0 < S := sum_wordCountVec_pos hb hm ω t
  let v : Fin m → ℝ := fun i ↦ wordCountVec ω t i / S
  have hw : wordCountVec ω t = S • v := funext fun i ↦ by simp [v, mul_div_cancel₀ _ hS_pos.ne']
  refine ⟨v, wordCountVec_div_sum_mem_simplexCone hb hm ω t, ?_⟩
  rw [hevol]; nth_rw 1 [hw]; rw [Matrix.smul_vecMul]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rfl
private lemma le_div_sum_wordCountVec_of_poMatrix_bound (hb : 3 ≤ b) (hm : 2 ≤ m) {C₁ : ℝ}
    (hC₁ : 1 < C₁) (hpo_pow : ∀ v ∈ simplexCone b m, ∀ p : ℕ,
      C₁⁻¹ * (poRoot b m) ^ p ≤ ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ p) i)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (poRoot b m) ^ (poPositionCount ω k) / C₁ ^ (1 + (k - poPositionCount ω k)) ≤
      (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) := by
  have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁; have hlam_pos : 0 < poRoot b m := poRoot_pos hb hm
  let S : ℕ → ℝ := fun t ↦ ∑ i : Fin m, wordCountVec ω t i
  have hS_pos : ∀ t : ℕ, 0 < S t := fun t ↦ sum_wordCountVec_pos hb2 hm1 ω t
  have hrun : ∀ t p : ℕ, (∀ j : ℕ, t < j → j ≤ t + p → IsProgressivelyOverlappingAt ω j) →
      C₁⁻¹ * (poRoot b m) ^ p * S t ≤ S (t + p) := fun t p hp ↦ by
    obtain ⟨v, hv, hsum⟩ := sum_wordCountVec_eq_mul_normalized hb2 hm1
      (wordCountVec_add_eq_vecMul_poMatrix_pow hm1 hp)
    dsimp only [S]; rw [hsum, mul_comm _ (S t)]
    exact mul_le_mul_of_nonneg_left (hpo_pow v hv p) (hS_pos t).le
  induction k using Nat.strong_induction_on with | ind k ih => ?_
  rcases last_false_or_all_true (IsProgressivelyOverlappingAt ω) k with
    ⟨hall, hcard⟩ | ⟨n, hn1, hnk, _, htail, hcard⟩
  · rw [poPositionCount_def, hcard, Nat.sub_self, Nat.add_zero, pow_one, div_eq_inv_mul,
      le_div_iff₀ (hS_pos 0)]
    have hr := hrun 0 k fun j hj1 hj2 ↦ hall j (by omega) (by omega); rwa [Nat.zero_add] at hr
  · have hcount_eq : poPositionCount ω k = poPositionCount ω (n - 1) + (k - n) := hcard
    have hrem_le := poPositionCount_le ω (n - 1)
    have hbad_eq : k - poPositionCount ω k = 1 + (n - 1 - poPositionCount ω (n - 1)) := by omega
    have hih' := (le_div_iff₀ (hS_pos 0)).mp (ih (n - 1) (by omega))
    have hmono : S (n - 1) ≤ S n := by
      dsimp only [S]; have hm0 := sum_wordCountVec_le_add hb2 ω (n - 1) 1
      rwa [Nat.sub_add_cancel hn1] at hm0
    have htail_run : C₁⁻¹ * (poRoot b m) ^ (k - n) * S n ≤ S k := by
      have hr := hrun n (k - n) fun j hj1 _ ↦ htail j hj1 (by omega)
      rwa [Nat.add_sub_of_le hnk] at hr
    rw [le_div_iff₀ (hS_pos 0)]
    refine (?_ : _ = C₁⁻¹ * (poRoot b m) ^ (k - n) * ((poRoot b m) ^ poPositionCount ω (n - 1) /
        C₁ ^ (1 + (n - 1 - poPositionCount ω (n - 1))) * S 0)).trans_le
      ((mul_le_mul_of_nonneg_left (hih'.trans hmono) (by positivity)).trans htail_run)
    rw [hbad_eq, hcount_eq, pow_add (poRoot b m),
      show 1 + (1 + (n - 1 - poPositionCount ω (n - 1))) =
        1 + (n - 1 - poPositionCount ω (n - 1)) + 1 by omega, pow_succ C₁]; field_simp [hC₁_pos.ne']
private lemma div_sum_wordCountVec_le_of_tdMatrix_bound (hb : 3 ≤ b) (hm : 2 ≤ m) {C₁ : ℝ}
    (hC₁ : 1 < C₁) (htd_pow : ∀ v ∈ simplexCone b m, ∀ q : ℕ,
      ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ q) i ≤ C₁ * (tdRoot b m) ^ q)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ≤
      C₁ ^ (1 + (k - tdPositionCount ω k)) * (b : ℝ) ^ (k - tdPositionCount ω k) *
        (tdRoot b m) ^ (tdPositionCount ω k) := by
  have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁; have hη_pos : 0 < tdRoot b m := tdRoot_pos hb hm
  let S : ℕ → ℝ := fun t ↦ ∑ i : Fin m, wordCountVec ω t i
  have hS_pos : ∀ t : ℕ, 0 < S t := fun t ↦ sum_wordCountVec_pos hb2 hm1 ω t
  have hrun : ∀ t q : ℕ, (∀ j : ℕ, t < j → j ≤ t + q → IsTotallyDistinctAt ω j) →
      S (t + q) ≤ C₁ * (tdRoot b m) ^ q * S t := fun t q hq ↦ by
    obtain ⟨v, hv, hsum⟩ := sum_wordCountVec_eq_mul_normalized hb2 hm1
      (wordCountVec_add_eq_vecMul_tdMatrix_pow hm hq)
    dsimp only [S]; rw [hsum, mul_comm (C₁ * _) (S t)]
    exact mul_le_mul_of_nonneg_left (htd_pow v hv q) (hS_pos t).le
  induction k using Nat.strong_induction_on with | ind k ih => ?_
  rcases last_false_or_all_true (IsTotallyDistinctAt ω) k with
    ⟨hall, hcard⟩ | ⟨n, hn1, hnk, _, htail, hcard⟩
  · rw [tdPositionCount_def, hcard, Nat.sub_self, Nat.add_zero, pow_one, pow_zero, mul_one,
      div_le_iff₀ (hS_pos 0)]
    have hr := hrun 0 k fun j hj1 hj2 ↦ hall j (by omega) (by omega); rwa [Nat.zero_add] at hr
  · have hcount_eq : tdPositionCount ω k = tdPositionCount ω (n - 1) + (k - n) := hcard
    have hrem_le := tdPositionCount_le ω (n - 1)
    have hbad_eq : k - tdPositionCount ω k = 1 + (n - 1 - tdPositionCount ω (n - 1)) := by omega
    have hih := (div_le_iff₀ (hS_pos 0)).mp (ih (n - 1) (by omega))
    have hstep_b : S n ≤ (b : ℝ) * S (n - 1) := by
      dsimp only [S]; have hs0 := (sum_wordCountVec_succ_bounds hb2 ω (n - 1)).2
      rwa [Nat.sub_add_cancel hn1] at hs0
    have htail_run : S k ≤ C₁ * (tdRoot b m) ^ (k - n) * S n := by
      have hr := hrun n (k - n) fun j hj1 _ ↦ htail j hj1 (by omega)
      rwa [Nat.add_sub_of_le hnk] at hr
    rw [div_le_iff₀ (hS_pos 0)]
    have hstep2 := hstep_b.trans (mul_le_mul_of_nonneg_left hih (by positivity))
    refine (htail_run.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq ?_
    rw [hbad_eq, hcount_eq, pow_add (tdRoot b m),
      show 1 + (1 + (n - 1 - tdPositionCount ω (n - 1))) =
        (1 + (n - 1 - tdPositionCount ω (n - 1))) + 1 by omega, pow_succ C₁,
      show 1 + (n - 1 - tdPositionCount ω (n - 1)) =
        (n - 1 - tdPositionCount ω (n - 1)) + 1 by omega, pow_succ (b : ℝ)]; ring
/-- Run-decomposition growth inequalities (`3 ≤ b`, `2 ≤ m`) bounding the normalized `ℓ¹` sum of
`wordCountVec ω k` in terms of `poPositionCount ω k` and `tdPositionCount ω k`. -/
theorem exists_div_sum_wordCountVec_positionCount_bounds (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₁ : ℝ, 1 < C₁ ∧ ∀ (ω : ℕ → Fin m → Fin b) (k : ℕ),
      (poRoot b m) ^ (poPositionCount ω k) / C₁ ^ (1 + (k - poPositionCount ω k)) ≤
          (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ∧
        (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ≤
          C₁ ^ (1 + (k - tdPositionCount ω k)) * (b : ℝ) ^ (k - tdPositionCount ω k) *
            (tdRoot b m) ^ (tdPositionCount ω k) := by
  obtain ⟨C₁, hC₁, hpow⟩ := exists_bound_simplexCone_pow hb hm
  exact ⟨C₁, hC₁, fun ω k ↦
    ⟨le_div_sum_wordCountVec_of_poMatrix_bound hb hm hC₁ (fun v hv p ↦ (hpow v hv p).1) ω k,
     div_sum_wordCountVec_le_of_tdMatrix_bound hb hm hC₁ (fun v hv q ↦ (hpow v hv q).2.2.2) ω k⟩⟩
private lemma tendsto_linear_density_aux {f : ℕ → ℕ}
    (htend : Tendsto (fun k : ℕ ↦ (f k : ℝ) / k) atTop (𝓝 1)) (c₁ L c₂ : ℝ)
    (hlogb : 0 < Real.log b) : Tendsto (fun k : ℕ ↦ c₁ / ((k : ℝ) * Real.log b) +
      ((f k : ℝ) / k) * L + (1 - (f k : ℝ) / k) * c₂) atTop (𝓝 L) := by
  have ht1 : Tendsto (fun k : ℕ ↦ c₁ / ((k : ℝ) * Real.log b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hlogb tendsto_natCast_atTop_atTop)
  simpa using (ht1.add (htend.mul_const L)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub htend).mul_const c₂)
/-- If `3 ≤ b`, `2 ≤ m`, and `(poPositionCount ω n : ℝ) / n → 1` as `n → ∞`, then `dimH`,
`lowerBoxDim`, `packingDim`, `upperBoxDim`, and `assouadDim` of `survivorSet b ω` all equal
`ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem dimensions_survivorSet_of_tendsto_poPositionCount (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b}
    (htend : Tendsto (fun n : ℕ ↦ (poPositionCount ω n : ℝ) / n) atTop (𝓝 1)) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)
    dimH (survivorSet b ω) = s ∧ lowerBoxDim (survivorSet b ω) = s ∧
      packingDim (survivorSet b ω) = s ∧ upperBoxDim (survivorSet b ω) = s ∧
      assouadDim (survivorSet b ω) = s := by
  intro s; have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlam_pos : 0 < poRoot b m := poRoot_pos hb hm
  obtain ⟨C₁, hC₁, hrun⟩ := exists_div_sum_wordCountVec_positionCount_bounds hb hm
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  let S₀ : ℝ := ∑ i, wordCountVec ω 0 i; have hS₀ : 0 < S₀ := sum_wordCountVec_pos hb2 hm1 ω 0
  let c₀ : ℝ := S₀ / ((b : ℝ) ^ (m + 1) * C₁); have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let L : ℝ := Real.log (poRoot b m) / Real.log b
  let g : ℕ → ℝ := fun k ↦ Real.log c₀ / ((k : ℝ) * Real.log b) +
    ((poPositionCount ω k : ℝ) / k) * L +
    (1 - (poPositionCount ω k : ℝ) / k) * (-(Real.log C₁ / Real.log b))
  have hg_le : ∀ᶠ k : ℕ in atTop, g k ≤ wordGrowthSeq b ω k :=
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have h1 := ((le_div_iff₀ hS₀).mp (hrun ω k).1).trans
        (sum_wordCountVec_le_pow_mul_card_survivorWords hb2 ω k)
      have hcard_ge : c₀ * (poRoot b m) ^ poPositionCount ω k / C₁ ^ (k - poPositionCount ω k) ≤
          ((survivorWords ω k).card : ℝ) := by
        rw [div_le_iff₀ (pow_pos hC₁_pos _)]
        rw [pow_add C₁ 1, pow_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
        dsimp [c₀]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have hlog_ge := Real.log_le_log (by positivity) hcard_ge
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul hc₀.ne' (pow_ne_zero _ hlam_pos.ne'), Real.log_pow, Real.log_pow] at hlog_ge
      have hrew : (Real.log c₀ + (poPositionCount ω k : ℝ) * Real.log (poRoot b m) -
          ((k - poPositionCount ω k : ℕ) : ℝ) * Real.log C₁) / ((k : ℝ) * Real.log b) = g k := by
        dsimp only [g, L]; rw [Nat.cast_sub (poPositionCount_le ω k)]
        field_simp [hk_pos.ne', hlogb.ne']; ring
      rw [wordGrowthSeq_apply, ← hrew]
      exact div_le_div_of_nonneg_right hlog_ge (mul_pos hk_pos hlogb).le
  have hg_tend : Tendsto g atTop (𝓝 L) := tendsto_linear_density_aux htend _ L _ hlogb
  have hL_le : L ≤ liminf (wordGrowthSeq b ω) atTop :=
    le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le
      (isBoundedUnder_wordGrowthSeq hb2 hm1 ω).2.2.2
      (((hg_tend.eventually (lt_mem_nhds ha)).and hg_le).mono fun _ ⟨h1, h2⟩ ↦ h1.le.trans h2)
  have hs_le_H : s ≤ dimH (survivorSet b ω) :=
    dimH_survivorSet hb hm1 ω ▸ ENNReal.ofReal_le_ofReal hL_le
  obtain ⟨_, _, h2, h3, h4, h5, h6⟩ := survivorSet_six_dimension_bounds hb hm ω
  have hH : dimH (survivorSet b ω) = s :=
    le_antisymm ((h2.trans_le h3).trans ((h4.trans_le h5).trans h6)) hs_le_H
  have hP : packingDim (survivorSet b ω) = s :=
    le_antisymm ((h4.trans_le h5).trans h6) (hH ▸ h2.trans_le h3)
  exact ⟨hH, h2.symm.trans hH, hP, h4.symm.trans hP, le_antisymm h6 (hP ▸ h4.trans_le h5)⟩
/-- If `3 ≤ b`, `2 ≤ m`, and `(tdPositionCount ω n : ℝ) / n → 1` as `n → ∞`, then `lowerDim`,
`dimH`, `lowerBoxDim`, `packingDim`, and `upperBoxDim` of `survivorSet b ω` all equal
`ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)`. -/
theorem dimensions_survivorSet_of_tendsto_tdPositionCount (hb : 3 ≤ b) (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b}
    (htend : Tendsto (fun n : ℕ ↦ (tdPositionCount ω n : ℝ) / n) atTop (𝓝 1)) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s := by
  intro s; have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  obtain ⟨C₁, hC₁, hrun⟩ := exists_div_sum_wordCountVec_positionCount_bounds hb hm
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  let S₀ : ℝ := ∑ i : Fin m, wordCountVec ω 0 i
  have hS₀ : 0 < S₀ := sum_wordCountVec_pos hb2 hm1 ω 0
  let c₀ : ℝ := S₀ * C₁; have hc₀ : 0 < c₀ := mul_pos hS₀ hC₁_pos
  let L : ℝ := Real.log (tdRoot b m) / Real.log b
  let g : ℕ → ℝ := fun k ↦ Real.log c₀ / ((k : ℝ) * Real.log b) +
    ((tdPositionCount ω k : ℝ) / k) * L +
    (1 - (tdPositionCount ω k : ℝ) / k) * (Real.log (C₁ * b) / Real.log b)
  have hle_g : ∀ᶠ k : ℕ in atTop, wordGrowthSeq b ω k ≤ g k :=
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcard_le : ((survivorWords ω k).card : ℝ) ≤
          c₀ * (C₁ * (b : ℝ)) ^ (k - tdPositionCount ω k) * (tdRoot b m) ^ tdPositionCount ω k :=
        (card_survivorWords_le_sum_wordCountVec hb2 hm1 ω k).trans
          (((div_le_iff₀ hS₀).mp (hrun ω k).2).trans_eq
            (by dsimp [c₀]; rw [pow_add C₁ 1, pow_one, mul_pow]; ring))
      have hlog_le := Real.log_le_log
        (Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm1 ω k)) hcard_le
      rw [Real.log_mul (mul_ne_zero hc₀.ne' (pow_ne_zero _ (mul_pos hC₁_pos hb_pos).ne'))
          (pow_ne_zero _ (tdRoot_pos hb hm).ne'),
        Real.log_mul hc₀.ne' (pow_ne_zero _ (mul_pos hC₁_pos hb_pos).ne'),
        Real.log_pow, Real.log_pow] at hlog_le
      rw [wordGrowthSeq_apply]
      refine (div_le_div_of_nonneg_right hlog_le (mul_pos hk_pos hlogb).le).trans_eq ?_
      dsimp only [g, L]; rw [Nat.cast_sub (tdPositionCount_le ω k)]
      field_simp [hk_pos.ne', hlogb.ne']; ring
  have hg_tend : Tendsto g atTop (𝓝 L) := tendsto_linear_density_aux htend _ L _ hlogb
  have hlimsup_le : limsup (wordGrowthSeq b ω) atTop ≤ L :=
    le_of_forall_gt_imp_ge_of_dense fun a ha ↦ limsup_le_of_le
      (isBoundedUnder_wordGrowthSeq hb2 hm1 ω).2.2.1
      ((hle_g.and (hg_tend.eventually (gt_mem_nhds ha))).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.le)
  have hP_le_s : packingDim (survivorSet b ω) ≤ s :=
    packingDim_survivorSet hb hm1 ω ▸ ENNReal.ofReal_le_ofReal hlimsup_le
  obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := survivorSet_six_dimension_bounds hb hm ω
  have hlow : lowerDim (survivorSet b ω) = s :=
    le_antisymm (h1.trans ((h2.trans_le h3).trans hP_le_s)) h0
  have hH : dimH (survivorSet b ω) = s := le_antisymm ((h2.trans_le h3).trans hP_le_s) (hlow ▸ h1)
  have hP : packingDim (survivorSet b ω) = s := le_antisymm hP_le_s (hH ▸ h2.trans_le h3)
  exact ⟨hlow, hH, h2.symm.trans hH, hP, h4.symm.trans hP⟩
private def inSparseDyadicBlock (m k : ℕ) : Prop := 1 ≤ k ∧ k ≤ 2 ^ Nat.log 2 k + Nat.log 2 k + m
private instance instDecidableInSparseDyadicBlock (m k : ℕ) :
    Decidable (inSparseDyadicBlock m k) := by unfold inSparseDyadicBlock; infer_instance
private lemma two_mul_le_two_pow : ∀ {r : ℕ}, 2 ≤ r → 2 * r ≤ 2 ^ r
  | 0, hr | 1, hr => by omega
  | 2, _ => by norm_num
  | r + 3, _ => by
    have ih := two_mul_le_two_pow (r := r + 2) (by omega)
    have h2 : 2 ≤ 2 ^ (r + 2) := le_trans (by norm_num : 2 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by omega) (by omega))
    calc 2 * (r + 3) = 2 * (r + 2) + 2 := by ring
      _ ≤ 2 ^ (r + 2) + 2 ^ (r + 2) := Nat.add_le_add ih h2
      _ = 2 ^ (r + 3) := by rw [show r + 3 = (r + 2) + 1 by omega, Nat.pow_succ]; ring
private lemma inSparseDyadicBlock_on_stretch (m L : ℕ) :
    ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L →
      ∀ u : ℕ, j - (m - 1) ≤ u → u ≤ j → inSparseDyadicBlock m u := by
  let r : ℕ := L + m + 2; refine ⟨2 ^ r + m - 1, fun j hj1 hj2 u hu1 hu2 ↦ ?_⟩
  have h2r := two_mul_le_two_pow (r := r) (by omega); have h2r_pos := Nat.one_le_pow r 2 (by omega)
  have hlog : Nat.log 2 u = r := Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr
    ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  exact ⟨by omega, by rw [hlog]; omega⟩
private lemma tendsto_density_one_of_avoid_sparseDyadicBlock {P : ℕ → Prop} [DecidablePred P]
    (m : ℕ) (hgood : ∀ j : ℕ, 1 ≤ j →
      (∀ u : ℕ, j - (m - 1) ≤ u → u ≤ j → ¬ inSparseDyadicBlock m u) → P j) :
    Tendsto (fun n : ℕ ↦ (((Finset.Icc 1 n).filter P).card : ℝ) / n) atTop (𝓝 1) := by
  have hbad_card : ∀ n : ℕ, 1 ≤ n → n - ((Finset.Icc 1 n).filter P).card ≤
      (Nat.log 2 n + 1) * (Nat.log 2 n + 2 * m + 1) := by
    intro n hn; let Bad : Finset ℕ := (Finset.Icc 1 n).filter fun j ↦ ¬ P j
    have hunion : Finset.Icc 1 n ⊆ (Finset.Icc 1 n).filter P ∪ Bad := fun j hj ↦
      if hPj : P j then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hPj⟩)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hPj⟩)
    have hpart : n ≤ ((Finset.Icc 1 n).filter P).card + Bad.card := by
      have h1 := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
      rwa [Nat.card_Icc, show n + 1 - 1 = n by omega] at h1
    let Cover : Finset ℕ := (Finset.range (Nat.log 2 n + 1)).biUnion fun r ↦
      Finset.Icc (2 ^ r) (2 ^ r + Nat.log 2 n + 2 * m)
    have hsub : Bad ⊆ Cover := fun j hj ↦ by
      obtain ⟨⟨hj1, hjn⟩, hj_not⟩ := Finset.mem_filter.mp hj |>.imp_left Finset.mem_Icc.mp
      obtain ⟨u, hu1, hu2, hu_pos, hu_hi⟩ :
          ∃ u, j - (m - 1) ≤ u ∧ u ≤ j ∧ inSparseDyadicBlock m u := by
        by_contra! hall; exact hj_not (hgood j hj1 hall)
      have hr_le := Nat.log_mono_right (b := 2) (hu2.trans hjn)
      have h2r_le_u := Nat.pow_log_le_self 2 (show u ≠ 0 by omega)
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 u, Finset.mem_range.mpr (by omega),
        Finset.mem_Icc.mpr ⟨h2r_le_u.trans hu2, by omega⟩⟩
    have hcov_card : Cover.card ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 2 * m + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ Nat.log 2 n + 2 * m + 1) fun _ _ ↦ ?_).trans_eq
        (by simp)
      rw [Nat.card_Icc]; omega
    have hbad_le := (Finset.card_le_card hsub).trans hcov_card; omega
  have hlog_tend : Tendsto (Nat.log 2) atTop atTop := tendsto_atTop.mpr fun B ↦
    eventually_atTop.mpr ⟨2 ^ B, fun n hn ↦ Nat.le_log_of_pow_le (by norm_num) hn⟩
  have hseq_zero : Tendsto
      (fun r : ℕ ↦ ((r : ℝ) + 1) * ((r : ℝ) + 2 * m + 1) / (2 : ℝ) ^ r) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
    have hlin := (h2.add (h1.const_mul (2 * (m : ℝ) + 2))).add (h0.const_mul (2 * (m : ℝ) + 1))
    rw [show (0 : ℝ) + (2 * (m : ℝ) + 2) * 0 + (2 * (m : ℝ) + 1) * 0 = 0 by ring] at hlin
    exact hlin.congr fun r ↦ by field_simp; ring
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ 1 - (((Finset.Icc 1 n).filter P).card : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hseq_zero.comp hlog_tend) ((eventually_ge_atTop 1).mono fun n hn ↦ sub_nonneg.mpr
        ((div_le_one (Nat.cast_pos.mpr hn)).mpr <| by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hc_le : ((Finset.Icc 1 n).filter P).card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    rw [show 1 - (((Finset.Icc 1 n).filter P).card : ℝ) / n =
        ((n - ((Finset.Icc 1 n).filter P).card : ℕ) : ℝ) / n by
      rw [Nat.cast_sub hc_le]; field_simp [hn_pos.ne']]
    exact div_le_div₀ (by positivity) (by exact_mod_cast hbad_card n hn) (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_zero
  rw [sub_zero] at hsub; exact hsub.congr fun n ↦ by ring
private lemma isProgressivelyOverlappingAt_of_const_window (hb : 1 ≤ b)
    {ω : ℕ → Fin m → Fin b} {j : ℕ}
    (hwin : ∀ u : ℕ, j - (m - 1) ≤ u → u ≤ j → ω u = fun _ ↦ ⟨0, hb⟩) :
    IsProgressivelyOverlappingAt ω j := by
  rw [isProgressivelyOverlappingAt_iff]; intro t _ _ _ _
  rw [hwin j (by omega) le_rfl, hwin (j - t) (by omega) (by omega)]
private lemma isTotallyDistinctAt_of_td_window (hb : 2 ≤ b)
    {ω : ℕ → Fin m → Fin b} {j : ℕ} (hwin : ∀ u : ℕ, j - (m - 1) ≤ u → u ≤ j →
      ω u = fun p ↦ if p.1 = 0 then ⟨0, by omega⟩ else ⟨1, hb⟩) :
    IsTotallyDistinctAt ω j := by
  rw [isTotallyDistinctAt_iff]; intro t ht1 ht2
  have htm : t ≤ m - 1 := ht2.trans (min_le_right _ _)
  refine ⟨0, by omega, fun heq ↦ ?_⟩
  rw [hwin j (by omega) le_rfl, hwin (j - t) (by omega) (by omega)] at heq
  have hv := congrArg Fin.val heq; simp [show t ≠ 0 by omega] at hv
/-- For `3 ≤ b` and `2 ≤ m`, there exists a hole sequence `ω` with `(poPositionCount ω n : ℝ) / n
→ 1` whose survivor set satisfies `lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log
(tdRoot b m) / Real.log b) < dimH (survivorSet b ω)` and fails Ahlfors--David regularity. -/
theorem exists_tendsto_poPositionCount_and_lowerDim_lt_dimH (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, Tendsto (fun n : ℕ ↦ (poPositionCount ω n : ℝ) / n) atTop (𝓝 1) ∧
      lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ∧
      lowerDim (survivorSet b ω) < dimH (survivorSet b ω) ∧
      ∀ s : ℝ, ¬ IsAhlforsDavidRegularSet s (survivorSet b ω) := by
  let wZero : Fin m → Fin b := fun _ ↦ ⟨0, by omega⟩
  let wTD : Fin m → Fin b := fun p ↦ if p.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let ω : ℕ → Fin m → Fin b := fun u ↦ if inSparseDyadicBlock m u then wTD else wZero
  have htend : Tendsto (fun n : ℕ ↦ (poPositionCount ω n : ℝ) / n) atTop (𝓝 1) := by
    simpa only [poPositionCount_def] using tendsto_density_one_of_avoid_sparseDyadicBlock m
      fun j _ havoid ↦ isProgressivelyOverlappingAt_of_const_window (by omega) fun u hu1 hu2 ↦ by
        simp [ω, havoid u hu1 hu2, wZero]
  have hunb_td : ∀ L : ℕ, ∃ k : ℕ, ∀ j : ℕ, k < j → j ≤ k + L → IsTotallyDistinctAt ω j := by
    intro L; obtain ⟨k, hk⟩ := inSparseDyadicBlock_on_stretch m L
    exact ⟨k, fun j hj1 hj2 ↦ isTotallyDistinctAt_of_td_window (by omega) fun u hu1 hu2 ↦ by
      simp [ω, hk j hj1 hj2 u hu1 hu2, wTD]⟩
  have hlow := lowerDim_survivorSet_eq_of_unbounded_td hb hm hunb_td
  have hH := (dimensions_survivorSet_of_tendsto_poPositionCount hb hm htend).1
  have hlt : lowerDim (survivorSet b ω) < dimH (survivorSet b ω) := hlow ▸ hH ▸
    (ENNReal.ofReal_lt_ofReal_iff ((div_log_tdRoot_pos hb hm).trans
      (div_log_tdRoot_lt_div_log_poRoot hb hm))).mpr (div_log_tdRoot_lt_div_log_poRoot hb hm)
  refine ⟨ω, htend, hlow, hlt, fun s hreg ↦ hlt.ne ?_⟩
  have heq := survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega) hreg
  exact heq.1.trans heq.2.1.symm
/-- For `3 ≤ b` and `2 ≤ m`, there exists a hole sequence `ω` with `(tdPositionCount ω n : ℝ) / n
→ 1` whose survivor set satisfies `packingDim (survivorSet b ω) < assouadDim (survivorSet b ω) =
ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)` and fails Ahlfors--David regularity. -/
theorem exists_tendsto_tdPositionCount_and_packingDim_lt_assouadDim (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, Tendsto (fun n : ℕ ↦ (tdPositionCount ω n : ℝ) / n) atTop (𝓝 1) ∧
      assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) ∧
      packingDim (survivorSet b ω) < assouadDim (survivorSet b ω) ∧
      ∀ s : ℝ, ¬ IsAhlforsDavidRegularSet s (survivorSet b ω) := by
  let wZero : Fin m → Fin b := fun _ ↦ ⟨0, by omega⟩
  let wTD : Fin m → Fin b := fun p ↦ if p.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let ω : ℕ → Fin m → Fin b := fun u ↦ if inSparseDyadicBlock m u then wZero else wTD
  have htend : Tendsto (fun n : ℕ ↦ (tdPositionCount ω n : ℝ) / n) atTop (𝓝 1) := by
    simpa only [tdPositionCount_def] using tendsto_density_one_of_avoid_sparseDyadicBlock m
      fun j _ havoid ↦ isTotallyDistinctAt_of_td_window (by omega) fun u hu1 hu2 ↦ by
        simp [ω, havoid u hu1 hu2, wTD]
  have hunb_po : ∀ L, ∃ k, ∀ j, k < j → j ≤ k + L → IsProgressivelyOverlappingAt ω j := by
    intro L; obtain ⟨k, hk⟩ := inSparseDyadicBlock_on_stretch m L
    exact ⟨k, fun j hj1 hj2 ↦ isProgressivelyOverlappingAt_of_const_window (by omega)
      fun u hu1 hu2 ↦ by simp [ω, hk j hj1 hj2 u hu1 hu2, wZero]⟩
  have hA := assouadDim_survivorSet_eq_of_unbounded_po hb hm hunb_po
  have hP := (dimensions_survivorSet_of_tendsto_tdPositionCount hb hm htend).2.2.2.1
  have hlt : packingDim (survivorSet b ω) < assouadDim (survivorSet b ω) := hP ▸ hA ▸
    (ENNReal.ofReal_lt_ofReal_iff ((div_log_tdRoot_pos hb hm).trans
      (div_log_tdRoot_lt_div_log_poRoot hb hm))).mpr (div_log_tdRoot_lt_div_log_poRoot hb hm)
  refine ⟨ω, htend, hA, hlt, fun s hreg ↦ hlt.ne ?_⟩
  have heq := survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega) hreg
  exact heq.2.2.2.1.trans heq.2.2.2.2.2.symm
end DensityOneRegularity

/-! ### 3. Periodic overlap-distinctness class `L_{p,q}` and dense regular dimensions -/
section PeriodicOverlapClass

/-- Periodic overlap-distinctness class `L_{p,q}` of hole sequences that are progressively
overlapping on `(ℓ(p + q), ℓ(p + q) + p]` and totally distinct on
`(ℓ(p + q) + p, (ℓ + 1)(p + q)]` for every `ℓ : ℕ`. -/
def periodicOverlapSet (b m p q : ℕ) : Set (ℕ → Fin m → Fin b) := {ω | ∀ ℓ k : ℕ,
  (ℓ * (p + q) < k → k ≤ ℓ * (p + q) + p → IsProgressivelyOverlappingAt ω k) ∧
  (ℓ * (p + q) + p < k → k ≤ (ℓ + 1) * (p + q) → IsTotallyDistinctAt ω k)}
theorem periodicOverlapSet_def (b m p q : ℕ) :
    periodicOverlapSet b m p q = {ω | ∀ ℓ k : ℕ,
      (ℓ * (p + q) < k → k ≤ ℓ * (p + q) + p → IsProgressivelyOverlappingAt ω k) ∧
      (ℓ * (p + q) + p < k → k ≤ (ℓ + 1) * (p + q) → IsTotallyDistinctAt ω k)} := rfl
@[simp, grind =] theorem mem_periodicOverlapSet_iff {b m p q : ℕ} (ω : ℕ → Fin m → Fin b) :
    ω ∈ periodicOverlapSet b m p q ↔ ∀ ℓ k : ℕ,
      (ℓ * (p + q) < k → k ≤ ℓ * (p + q) + p → IsProgressivelyOverlappingAt ω k) ∧
      (ℓ * (p + q) + p < k → k ≤ (ℓ + 1) * (p + q) → IsTotallyDistinctAt ω k) := Iff.rfl
/-- Sufficient one-step shift criterion for `ω ∈ periodicOverlapSet b m p q` (`2 ≤ m`,
`1 ≤ p + q`). -/
theorem mem_periodicOverlapSet_of_shift_cond {b m p q : ℕ} (hm : 2 ≤ m) (hpq : 1 ≤ p + q)
    {ω : ℕ → Fin m → Fin b} (hshift : ∀ ℓ k : ℕ,
      (ℓ * (p + q) < k → k ≤ ℓ * (p + q) + p →
        ∀ (i : ℕ) (_ : i < m - 1), ω k ⟨i, by omega⟩ = ω (k - 1) ⟨i + 1, by omega⟩) ∧
      (ℓ * (p + q) + p < k → k ≤ (ℓ + 1) * (p + q) → ω k ⟨0, by omega⟩ ≠ ω (k - 1) ⟨1, by omega⟩ ∧
        ∀ (i : ℕ), 1 ≤ i → (hi : i < m - 1) → ω k ⟨i, by omega⟩ = ω (k - 1) ⟨i + 1, by omega⟩)) :
    ω ∈ periodicOverlapSet b m p q := by
  have hstep_pos : ∀ t : ℕ, 1 ≤ t → ∀ (i : ℕ), 1 ≤ i → (hi : i < m - 1) →
      ω t ⟨i, by omega⟩ = ω (t - 1) ⟨i + 1, by omega⟩ := fun t ht i hi1 him ↦ by
    have hdiv : (t - 1) / (p + q) * (p + q) + (t - 1) % (p + q) = t - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (t - 1) (p + q)
    have hmod_lt : (t - 1) % (p + q) < p + q := Nat.mod_lt (t - 1) (by omega)
    have ht_hi : t ≤ ((t - 1) / (p + q) + 1) * (p + q) := by rw [Nat.add_mul, Nat.one_mul]; omega
    by_cases htp : t ≤ (t - 1) / (p + q) * (p + q) + p
    · exact (hshift ((t - 1) / (p + q)) t).1 (by omega) htp i him
    · exact ((hshift ((t - 1) / (p + q)) t).2 (by omega) ht_hi).2 i hi1 him
  have hchain_add : ∀ s k i : ℕ, 1 + s ≤ min k (m - 1) → (hi : i < m - (1 + s)) →
      ω (k - 1) ⟨i + 1, by omega⟩ = ω (k - (1 + s)) ⟨(1 + s) + i, by omega⟩ := by
    intro s; induction s with
    | zero => intro k i _ _; exact congrArg (ω (k - 1)) (Fin.ext (by simp; omega))
    | succ s ih =>
      intro k i hmin hi; have hle_k := hmin.trans (min_le_left _ _)
      have hle_m := hmin.trans (min_le_right _ _)
      rw [hstep_pos (k - 1) (by omega) (i + 1) (by omega) (by omega)]
      convert ih (k - 1) (i + 1) (le_min (by omega) (by omega)) (by omega) using 2
      · omega
      · exact Fin.ext (by simp; omega)
  rw [mem_periodicOverlapSet_iff]; refine fun ℓ k ↦ ⟨fun hk1 hk2 ↦ ?_, fun hk1 hk2 ↦ ?_⟩
  · rw [isProgressivelyOverlappingAt_iff]; intro j hj1 hj2 i hi
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj1
    rw [(hshift ℓ k).1 hk1 hk2 i (by omega)]; exact hchain_add s k i hj2 hi
  · rw [isTotallyDistinctAt_iff]; intro j hj1 hj2; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj1
    have hsm : 1 + s ≤ m - 1 := hj2.trans (min_le_right _ _)
    have hch := hchain_add s k 0 hj2 (by omega); simp only [Nat.zero_add] at hch
    exact ⟨0, by omega, by rw [← hch]; exact ((hshift ℓ k).2 hk1 hk2).1⟩
/-- For `m = 2` and `1 ≤ p + q`, membership in `periodicOverlapSet b 2 p q` is equivalent to the
one-step shift condition on coordinates `0` and `1`. -/
theorem mem_periodicOverlapSet_iff_shift_cond_two {b p q : ℕ} (hpq : 1 ≤ p + q)
    (ω : ℕ → Fin 2 → Fin b) : ω ∈ periodicOverlapSet b 2 p q ↔ ∀ ℓ k : ℕ,
      (ℓ * (p + q) < k → k ≤ ℓ * (p + q) + p → ω k 0 = ω (k - 1) 1) ∧
      (ℓ * (p + q) + p < k → k ≤ (ℓ + 1) * (p + q) → ω k 0 ≠ ω (k - 1) 1) := by
  refine ⟨fun hω ℓ k ↦ ?_, fun h ↦ mem_periodicOverlapSet_of_shift_cond le_rfl hpq fun ℓ k ↦
    ⟨fun hk1 hk2 i hi ↦ ?_, fun hk1 hk2 ↦ ⟨(h ℓ k).2 hk1 hk2, fun _ _ _ ↦ by omega⟩⟩⟩
  · rw [mem_periodicOverlapSet_iff] at hω; refine ⟨fun hk1 hk2 ↦ ?_, fun hk1 hk2 ↦ ?_⟩
    · simpa using (isProgressivelyOverlappingAt_iff ω k).mp ((hω ℓ k).1 hk1 hk2) 1 le_rfl
        (le_min (by omega) le_rfl) 0 (by omega)
    · obtain ⟨i, hi, hne⟩ := (isTotallyDistinctAt_iff ω k).mp ((hω ℓ k).2 hk1 hk2) 1 le_rfl
        (le_min (by omega) le_rfl)
      obtain rfl : i = 0 := (by omega)
      simpa using hne
  · obtain rfl : i = 0 := (by omega)
    simpa using (h ℓ k).1 hk1 hk2
private lemma exists_injective_periodicOverlapSet {b m p q : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : ∃ f : (ℕ → Fin b) → (ℕ → Fin m → Fin b),
      Function.Injective f ∧ Set.range f ⊆ periodicOverlapSet b m p q := by
  let pad (d : ℕ → Fin b) (n : ℕ) : Fin b := if n < m - 1 then ⟨0, by omega⟩ else d (n - (m - 1))
  let f (d : ℕ → Fin b) (k : ℕ) (i : Fin m) : Fin b :=
    if i.1 = 0 ∧ 1 ≤ k ∧ p ≤ (k - 1) % (p + q) then
      if (pad d k).1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩ else pad d (k + i.1)
  have hf_inj : Function.Injective f := fun d₁ d₂ heq ↦ funext fun k ↦ by
    have hk := congr_fun (congr_fun heq k) ⟨m - 1, by omega⟩
    have hm_ne : (⟨m - 1, by omega⟩ : Fin m).1 ≠ 0 := by simp; omega
    simpa only [f, hm_ne, false_and, ↓reduceIte, pad,
      show ¬ (k + (m - 1) < m - 1) by omega, Nat.add_sub_cancel] using hk
  have hmod_blk : ∀ ℓ k : ℕ, ℓ * (p + q) < k → k ≤ ℓ * (p + q) + (p + q) →
      (k - 1) % (p + q) = k - 1 - ℓ * (p + q) := fun ℓ k hk1 hk2 ↦ by
    have hdiv_eq : k - 1 = (k - 1 - ℓ * (p + q)) + ℓ * (p + q) := by omega
    nth_rw 1 [hdiv_eq]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨f, hf_inj, ?_⟩; rintro _ ⟨d, rfl⟩
  have hprev : ∀ k i : ℕ, 1 ≤ k → (hi : i < m - 1) →
      f d (k - 1) ⟨i + 1, by omega⟩ = pad d (k + i) := fun k i _ _ ↦ by
    have hne : (⟨i + 1, by omega⟩ : Fin m).1 ≠ 0 := by simp
    simp only [f, hne, false_and, ↓reduceIte]; exact congrArg (pad d) (by omega)
  refine mem_periodicOverlapSet_of_shift_cond hm (by omega) fun ℓ k ↦ ⟨?_, ?_⟩
  · intro hk1 hk2 i hi; rw [hprev k i (by omega) hi]
    by_cases hi0 : i = 0
    · subst hi0; have hm_eq := hmod_blk ℓ k hk1 (by omega)
      simp [f, show ¬ (p ≤ (k - 1) % (p + q)) by omega]
    · simp [f, hi0]
  · intro hk1 hk2
    have hk2' : k ≤ ℓ * (p + q) + (p + q) := by simpa [Nat.add_mul, Nat.one_mul] using hk2
    refine ⟨?_, fun i hi1 hi2 ↦ by rw [hprev k i (by omega) hi2]; simp [f, show i ≠ 0 by omega]⟩
    have hprev0 : f d (k - 1) ⟨1, by omega⟩ = pad d k := by
      simpa using hprev k 0 (by omega) (by omega)
    have hm_eq := hmod_blk ℓ k (by omega) hk2'
    rw [hprev0]; simp only [f, true_and, show 1 ≤ k by omega,
      show p ≤ (k - 1) % (p + q) by omega, ↓reduceIte]
    intro heq; have hv := congrArg Fin.val heq
    by_cases h0 : (pad d k).1 = 0 <;> simp [h0] at hv; exact h0 hv.symm
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and `1 ≤ q`, `periodicOverlapSet b m p q` is uncountable. -/
theorem uncountable_periodicOverlapSet {b m p q : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ (periodicOverlapSet b m p q).Countable := fun hcnt ↦ by
  obtain ⟨f, hf_inj, hf_range⟩ := exists_injective_periodicOverlapSet (b := b) (by omega) hm hp hq
  have hcnt_S : Countable (periodicOverlapSet b m p q) := hcnt.to_subtype
  let g : (ℕ → Fin b) → periodicOverlapSet b m p q := fun d ↦ ⟨f d, hf_range ⟨d, rfl⟩⟩
  have hcnt_seq : Countable (ℕ → Fin b) :=
    Function.Injective.countable (f := g) fun _ _ h ↦ hf_inj (congrArg Subtype.val h)
  have hne_seq : Nonempty (ℕ → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Fin b)
  let d_diag : ℕ → Fin b := fun n ↦ if (e n n).1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨n₀, hn₀⟩ := he d_diag; have hv := congrArg (fun u : ℕ → Fin b ↦ (u n₀).1) hn₀
  by_cases h0 : (e n₀ n₀).1 = 0 <;> simp [d_diag, h0] at hv
/-- Perron root `λ_{p,q}` of the periodic block matrix product
`(poMatrix b m) ^ p * (tdMatrix b m) ^ q`. -/
noncomputable def periodicOverlapRoot (b m p q : ℕ) : ℝ :=
  Matrix.perronRoot ((poMatrix b m) ^ p * (tdMatrix b m) ^ q)
theorem periodicOverlapRoot_def (b m p q : ℕ) : periodicOverlapRoot b m p q =
    Matrix.perronRoot ((poMatrix b m) ^ p * (tdMatrix b m) ^ q) := rfl
private lemma wordCountVec_mul_eq_vecMul_pow_of_mem_periodicOverlapSet {b m p q : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ periodicOverlapSet b m p q) (k : ℕ) :
    wordCountVec ω (k * (p + q)) =
      wordCountVec ω 0 ᵥ* ((poMatrix b m) ^ p * (tdMatrix b m) ^ q) ^ k := by
  rw [mem_periodicOverlapSet_iff] at hω; induction k with
  | zero => simp
  | succ k ih =>
    have hpo := wordCountVec_add_eq_vecMul_poMatrix_pow (by omega)
      (k := k * (p + q)) (p := p) fun j hj1 hj2 ↦ (hω k j).1 hj1 hj2
    have htd := wordCountVec_add_eq_vecMul_tdMatrix_pow hm
      (k := k * (p + q) + p) (q := q) fun j hj1 hj2 ↦ (hω k j).2 hj1 (by nlinarith)
    rw [show (k + 1) * (p + q) = k * (p + q) + p + q by ring,
      htd, hpo, ih, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
private lemma exists_sum_wordCountVec_mul_bounds_periodic {b m p q : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) {ω : ℕ → Fin m → Fin b} (hω : ω ∈ periodicOverlapSet b m p q) :
    0 < periodicOverlapRoot b m p q ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ,
      c₁ * (periodicOverlapRoot b m p q) ^ k ≤ ∑ i : Fin m, wordCountVec ω (k * (p + q)) i ∧
        ∑ i : Fin m, wordCountVec ω (k * (p + q)) i ≤ c₂ * (periodicOverlapRoot b m p q) ^ k := by
  have hirr := (isPrimitive_pow_mul_pow hb hm hp q).isIrreducible
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq : periodicOverlapRoot b m p q = r := by
    rw [periodicOverlapRoot_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hu_pos hMu
  rw [hr_eq]; let umin := Finset.univ.inf' Finset.univ_nonempty u
  let umax := Finset.univ.sup' Finset.univ_nonempty u
  have humin_pos : 0 < umin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu_pos i
  have humax_pos : 0 < umax :=
    lt_of_lt_of_le (hu_pos ⟨0, by omega⟩) (Finset.le_sup' u (Finset.mem_univ _))
  let D : ℝ := wordCountVec ω 0 ⬝ᵥ u
  have hD_pos : 0 < D := Finset.sum_pos
    (fun i _ ↦ mul_pos (wordCountVec_pos (by omega) ω 0 i) (hu_pos i)) Finset.univ_nonempty
  refine ⟨hr_pos, D / umax, D / umin, div_pos hD_pos humax_pos,
    div_pos hD_pos humin_pos, fun k ↦ ?_⟩
  have hdot : wordCountVec ω (k * (p + q)) ⬝ᵥ u = r ^ k * D := by
    rw [wordCountVec_mul_eq_vecMul_pow_of_mem_periodicOverlapSet hm hω k,
      ← Matrix.dotProduct_mulVec, Matrix.pow_mulVec_eq_pow_smul hMu k, dotProduct_smul, smul_eq_mul]
  exact ⟨by
      rw [div_mul_eq_mul_div, div_le_iff₀ humax_pos, mul_comm D, ← hdot]
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' u (Finset.mem_univ i)) (wordCountVec_nonneg ω _ i)).trans_eq
        (Finset.sum_mul Finset.univ (wordCountVec ω (k * (p + q))) umax).symm,
    by
      rw [div_mul_eq_mul_div, le_div_iff₀ humin_pos, mul_comm D, ← hdot]
      exact (Finset.sum_mul Finset.univ (wordCountVec ω (k * (p + q))) umin).trans_le
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le u (Finset.mem_univ i)) (wordCountVec_nonneg ω _ i))⟩
private lemma base_le_of_forall_pow_le {x y c₁ c₂ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : ∀ k : ℕ, c₁ * x ^ k ≤ c₂ * y ^ k) : x ≤ y := by
  by_contra! hgt
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy.le hx.le)
    ((div_lt_one hx).mpr hgt)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (div_pos hc₁ hc₂))).exists
  have hdiv : c₁ / c₂ ≤ (y / x) ^ K := by
    rw [div_pow, div_le_div_iff₀ hc₂ (pow_pos hx K)]; linarith [h K]
  linarith
private lemma periodicOverlapRoot_bounds {b m p q : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : (tdRoot b m) ^ (p + q) ≤ periodicOverlapRoot b m p q ∧
      periodicOverlapRoot b m p q ≤ (poRoot b m) ^ (p + q) := by
  obtain ⟨f, _, hf_range⟩ := exists_injective_periodicOverlapSet (b := b) (by omega) hm hp hq
  let ω := f (fun _ ↦ ⟨0, by omega⟩)
  obtain ⟨hρ_pos, c₁, c₂, hc₁_pos, hc₂_pos, hsum_bnd⟩ :=
    exists_sum_wordCountVec_mul_bounds_periodic hb hm hp (hf_range ⟨_, rfl⟩ : ω ∈ _)
  obtain ⟨C₂, hC₂, huniv⟩ := exists_card_survivorWords_universal_bounds hb hm
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans hC₂
  refine ⟨base_le_of_forall_pow_le (pow_pos (tdRoot_pos hb hm) _) hρ_pos
    (inv_pos.mpr hC₂_pos) hc₂_pos fun k ↦ ?_,
    base_le_of_forall_pow_le (c₂ := (b : ℝ) ^ (m + 1) * C₂) hρ_pos
      (pow_pos (poRoot_pos hb hm) _) hc₁_pos (by positivity) fun k ↦ ?_⟩
  · have hpow_eq : C₂⁻¹ * ((tdRoot b m) ^ (p + q)) ^ k = C₂⁻¹ * (tdRoot b m) ^ (k * (p + q)) := by
      rw [← pow_mul, mul_comm (p + q) k]
    exact hpow_eq.trans_le <| (huniv ω (k * (p + q))).1.trans <|
      (card_survivorWords_le_sum_wordCountVec (by omega) (by omega) ω _).trans (hsum_bnd k).2
  · exact (hsum_bnd k).1.trans <|
      (sum_wordCountVec_le_pow_mul_card_survivorWords (by omega) ω _).trans <|
        (mul_le_mul_of_nonneg_left (huniv ω (k * (p + q))).2 (by positivity)).trans_eq
          (by rw [← pow_mul, mul_comm (p + q) k]; ring)
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and `1 ≤ q`, `1 < periodicOverlapRoot b m p q`. -/
theorem one_lt_periodicOverlapRoot {b m p q : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : 1 < periodicOverlapRoot b m p q :=
  (one_lt_pow₀ (one_lt_tdRoot hb hm) (by omega : p + q ≠ 0)).trans_le
    (periodicOverlapRoot_bounds hb hm hp hq).1
private lemma exists_card_survivorWords_bounds_of_mem_periodicOverlapSet {b m p q : ℕ}
    (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ periodicOverlapSet b m p q) : ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ,
      C⁻¹ * (periodicOverlapRoot b m p q) ^ (k / (p + q)) ≤ ((survivorWords ω k).card : ℝ) ∧
        ((survivorWords ω k).card : ℝ) ≤ C * (periodicOverlapRoot b m p q) ^ (k / (p + q)) := by
  have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  obtain ⟨hρ_pos, c₁, c₂, hc₁_pos, _, hsum_bnd⟩ :=
    exists_sum_wordCountVec_mul_bounds_periodic hb hm hp hω
  let C : ℝ := max 2 (max ((b : ℝ) ^ (m + 1) / c₁) ((b : ℝ) ^ (p + q) * c₂))
  have hC_gt1 : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨C, hC_gt1, fun k ↦ ?_⟩
  let d : ℕ := k / (p + q); let r : ℕ := k % (p + q)
  have hk_eq : d * (p + q) + r = k := by simpa [d, r, mul_comm] using Nat.div_add_mod k (p + q)
  have hr_le : r ≤ p + q := (Nat.mod_lt k (by omega)).le
  have hshift := sum_wordCountVec_add_bounds hb2 ω (d * (p + q)) r; rw [hk_eq] at hshift
  have hcard := sum_wordCountVec_card_bounds hb2 hm1 ω k; constructor
  · have hcinv : C⁻¹ ≤ c₁ / (b : ℝ) ^ (m + 1) :=
      (inv_le_comm₀ (zero_lt_one.trans hC_gt1) (div_pos hc₁_pos (by positivity))).mpr
        (by rw [inv_div]; exact (le_max_left _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hcinv (pow_nonneg hρ_pos.le d)).trans <|
      (div_mul_eq_mul_div _ _ _).trans_le <|
        (div_le_div_of_nonneg_right ((hsum_bnd d).1.trans hshift.1) (by positivity)).trans
          ((div_le_iff₀' (by positivity)).mpr hcard.2)
  · have hchi : (b : ℝ) ^ (p + q) * c₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hbr : (b : ℝ) ^ r ≤ (b : ℝ) ^ (p + q) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hr_le
    exact hcard.1.trans <| hshift.2.trans <|
      (mul_le_mul hbr (hsum_bnd d).2 (sum_wordCountVec_pos hb2 hm1 ω _).le (by positivity)).trans <|
        (by ring : (b : ℝ) ^ (p + q) * (c₂ * _) = _).trans_le
          (mul_le_mul_of_nonneg_right hchi (pow_nonneg hρ_pos.le d))
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, `1 ≤ q`, and `ω ∈ periodicOverlapSet b m p q`, `survivorSet b ω`
is `(Real.log (periodicOverlapRoot b m p q) / ((p + q) * Real.log b))`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_mem_periodicOverlapSet {b m p q : ℕ}
    (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ periodicOverlapSet b m p q) : IsAhlforsDavidRegularSet
      (Real.log (periodicOverlapRoot b m p q) / ((p + q : ℝ) * Real.log b)) (survivorSet b ω) := by
  let ρ : ℝ := periodicOverlapRoot b m p q
  have hρ1 : 1 < ρ := one_lt_periodicOverlapRoot hb hm hp hq; have hρ_pos : 0 < ρ := by linarith
  let P : ℝ := (p : ℝ) + q; have hP_pos : 0 < P := by dsimp [P]; positivity
  let β : ℝ := ρ ^ P⁻¹; have hβ1 : 1 < β := Real.one_lt_rpow hρ1 (inv_pos.mpr hP_pos)
  rw [← show Real.log β / Real.log b = Real.log ρ / (P * Real.log b) by
    dsimp [β]; rw [Real.log_rpow hρ_pos]; field_simp [hP_pos.ne']]
  obtain ⟨C, hC, hcard⟩ := exists_card_survivorWords_bounds_of_mem_periodicOverlapSet hb hm hp hq hω
  let C' : ℝ := C * ρ; refine isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) hβ1
    (mul_pos (zero_lt_one.trans hC) hρ_pos) fun k _ ↦ ?_
  let d : ℕ := k / (p + q); let r : ℕ := k % (p + q)
  have hk_nat : d * (p + q) + r = k := by simpa [d, r, mul_comm] using Nat.div_add_mod k (p + q)
  have hk_real : (k : ℝ) = (d : ℝ) * P + (r : ℝ) := by
    have hcast : ((d * (p + q) + r : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_nat
    have hexp : ((d * (p + q) + r : ℕ) : ℝ) = (d : ℝ) * ((p : ℝ) + q) + r := by push_cast; ring
    dsimp [P]; linarith
  have hβ_pow : β ^ k = ρ ^ d * ρ ^ ((r : ℝ) / P) := by
    dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, hk_real,
      show P⁻¹ * ((d : ℝ) * P + (r : ℝ)) = (d : ℝ) + (r : ℝ) / P by field_simp [hP_pos.ne'],
      Real.rpow_add hρ_pos, Real.rpow_natCast]
  have hr_lt : (r : ℝ) ≤ P := by dsimp [P]; exact_mod_cast (Nat.mod_lt k (by omega)).le
  have hrpow_ge1 : 1 ≤ ρ ^ ((r : ℝ) / P) :=
    Real.one_le_rpow hρ1.le (div_nonneg (Nat.cast_nonneg r) hP_pos.le)
  have hrpow_le : ρ ^ ((r : ℝ) / P) ≤ ρ := (Real.rpow_le_rpow_of_exponent_le hρ1.le
    ((div_le_one hP_pos).mpr hr_lt)).trans_eq (Real.rpow_one ρ)
  refine ⟨?_, ?_⟩
  · calc C'⁻¹ * β ^ k = C⁻¹ * (ρ⁻¹ * (ρ ^ d * ρ ^ ((r : ℝ) / P))) := by
          rw [hβ_pow]; dsimp [C']; rw [mul_inv]; ring
      _ ≤ C⁻¹ * ρ ^ d := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hρ_pos.le d))
            (inv_nonneg.mpr hρ_pos.le)) (inv_nonneg.mpr (zero_lt_one.trans hC).le)).trans_eq
          (by field_simp [hρ_pos.ne'])
      _ ≤ ((survivorWords ω k).card : ℝ) := (hcard k).1
  · calc ((survivorWords ω k).card : ℝ) ≤ C * (ρ ^ d * 1) := by simpa using (hcard k).2
      _ ≤ C * (ρ ^ d * ρ ^ ((r : ℝ) / P)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow_ge1 (pow_nonneg hρ_pos.le d)) (zero_lt_one.trans hC).le
      _ ≤ C' * β ^ k := by
          rw [hβ_pow]; exact mul_le_mul_of_nonneg_right ((mul_one C).symm.trans_le
            (mul_le_mul_of_nonneg_left hρ1.le (zero_lt_one.trans hC).le)) (by positivity)
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, `1 ≤ q`, and `ω ∈ periodicOverlapSet b m p q`, all six fractal
dimensions of `survivorSet b ω` equal
`ENNReal.ofReal (Real.log (periodicOverlapRoot b m p q) / ((p + q) * Real.log b))`. -/
theorem six_dimensions_survivorSet_of_mem_periodicOverlapSet {b m p q : ℕ}
    (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ periodicOverlapSet b m p q) :
    let s : ℝ≥0∞ := ENNReal.ofReal
      (Real.log (periodicOverlapRoot b m p q) / ((p + q : ℝ) * Real.log b))
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_mem_periodicOverlapSet hb hm hp hq hω)
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and `1 ≤ q`, the periodic overlap dimension
`Real.log (periodicOverlapRoot b m p q) / ((p + q) * Real.log b)` belongs to
`[Real.log (tdRoot b m) / Real.log b, Real.log (poRoot b m) / Real.log b]`. -/
theorem periodicOverlapDim_mem_Icc {b m p q : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : Real.log (periodicOverlapRoot b m p q) / ((p + q : ℝ) * Real.log b) ∈
      Set.Icc (Real.log (tdRoot b m) / Real.log b) (Real.log (poRoot b m) / Real.log b) := by
  obtain ⟨hlo, hhi⟩ := periodicOverlapRoot_bounds hb hm hp hq
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hpq_pos : (0 : ℝ) < (p : ℝ) + q := by positivity
  have hlog_lo := Real.log_le_log (pow_pos (tdRoot_pos hb hm) _) hlo
  have hlog_hi := Real.log_le_log (zero_lt_one.trans (one_lt_periodicOverlapRoot hb hm hp hq)) hhi
  rw [Real.log_pow, Nat.cast_add] at hlog_lo hlog_hi
  exact ⟨by rw [div_le_div_iff₀ hlogb (mul_pos hpq_pos hlogb)]; nlinarith,
    by rw [div_le_div_iff₀ (mul_pos hpq_pos hlogb) hlogb]; nlinarith⟩
/-- For `3 ≤ b` and `2 ≤ m`, the closure of `{Real.log (periodicOverlapRoot b m p q) /
((p + q) * Real.log b) | p ≥ 1, q ≥ 1}` equals
`[Real.log (tdRoot b m) / Real.log b, Real.log (poRoot b m) / Real.log b]`. -/
theorem closure_periodicOverlapDim_eq_Icc {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    closure {s : ℝ | ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧
      s = Real.log (periodicOverlapRoot b m p q) / ((p + q : ℝ) * Real.log b)} =
      Set.Icc (Real.log (tdRoot b m) / Real.log b) (Real.log (poRoot b m) / Real.log b) := by
  let a : ℝ := Real.log (tdRoot b m) / Real.log b; let c : ℝ := Real.log (poRoot b m) / Real.log b
  have ha_lt_c : a < c := div_log_tdRoot_lt_div_log_poRoot hb hm
  have hca : 0 < c - a := sub_pos.mpr ha_lt_c
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  refine Subset.antisymm (closure_minimal (fun _ ⟨p, q, hp, hq, h⟩ ↦
    h ▸ periodicOverlapDim_mem_Icc hb hm hp hq) isClosed_Icc) (closure_Ioo ha_lt_c.ne ▸
      closure_minimal (fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) isClosed_closure)
  let M : ℕ := Nat.ceil (2 * (c - a) / ε) + Nat.ceil (2 * (c - a) / (x - a)) +
    Nat.ceil (2 * (c - a) / (c - x)) + 3
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
  have hM_eps : 2 * (c - a) / ε < M :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by dsimp [M]; omega : _ < M))
  have hM_lo : 2 * (c - a) / (x - a) ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [M]; omega : _ ≤ M))
  have hM_hi : 2 * (c - a) / (c - x) ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [M]; omega : _ ≤ M))
  let u : ℝ := (x - a) / (c - a) * M
  have hu_ge2 : 2 ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left hM_lo (div_pos (sub_pos.mpr hx.1) hca).le
    rwa [show (x - a) / (c - a) * (2 * (c - a) / (x - a)) = 2 by
      field_simp [hca.ne', (sub_pos.mpr hx.1).ne']] at h1
  have hu_leM : u ≤ (M : ℝ) - 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM_hi (div_pos (sub_pos.mpr hx.2) hca).le
    rw [show (c - x) / (c - a) * (2 * (c - a) / (c - x)) = 2 by
        field_simp [hca.ne', (sub_pos.mpr hx.2).ne'],
      show (c - x) / (c - a) * (M : ℝ) = (M : ℝ) - u by
        dsimp [u]; field_simp [hca.ne']; ring] at h1; linarith
  let p : ℕ := Nat.floor u; let q : ℕ := M - p
  have hp_hi : (p : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hp_lo : u - 1 < (p : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hp1 : 1 ≤ p := by
    have : 1 < p + 1 := by exact_mod_cast (show (1 : ℝ) < (p : ℝ) + 1 by linarith)
    omega
  have hpM : p + 2 ≤ M := by exact_mod_cast (show ((p + 2 : ℕ) : ℝ) ≤ M by push_cast; linarith)
  have hq1 : 1 ≤ q := by omega
  have hpq_r : (p : ℝ) + q = M := by exact_mod_cast (by omega : p + q = M)
  let y : ℝ := ((p : ℝ) * c + (q : ℝ) * a) / ((p : ℝ) + q)
  have hxy : |y - x| < ε / 2 := by
    rw [show y - x = ((p : ℝ) - u) * (c - a) / M by
      dsimp [y, u]; rw [hpq_r, show (q : ℝ) = (M : ℝ) - p by linarith [hpq_r]]
      field_simp [hM_pos.ne', hca.ne']; ring,
      abs_div, abs_mul, abs_of_pos hca, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
    have habs : |(p : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [div_lt_iff₀ hε] at hM_eps; linarith [mul_le_mul_of_nonneg_right habs hca.le]
  have htend_seq : Tendsto (fun n : ℕ ↦ Real.log (periodicOverlapRoot b m (n * p) (n * q)) /
      ((((n * p : ℕ) : ℝ) + (n * q : ℕ)) * Real.log b)) atTop (𝓝 y) := by
    have hlim := (tendsto_log_perronRoot_pow_mul_pow hb hm hp1 q).div_const (Real.log b)
    rw [show (((p : ℝ) * Real.log (poRoot b m) + (q : ℝ) * Real.log (tdRoot b m)) /
        ((p : ℝ) + q)) / Real.log b = y by
      dsimp [y, a, c]; field_simp [hlogb.ne', (show (0 : ℝ) < (p : ℝ) + q by positivity).ne']]
      at hlim
    refine hlim.congr fun n ↦ ?_
    rw [periodicOverlapRoot_def, div_div, Nat.cast_mul, Nat.cast_mul]; ring_nf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_seq (ε / 2) (half_pos hε)
  let n : ℕ := max N 1
  let sn : ℝ := Real.log (periodicOverlapRoot b m (n * p) (n * q)) /
    ((((n * p : ℕ) : ℝ) + (n * q : ℕ)) * Real.log b)
  refine ⟨sn, ⟨n * p, n * q, Nat.mul_pos (le_max_right N 1) hp1,
    Nat.mul_pos (le_max_right N 1) hq1, rfl⟩, ?_⟩
  calc dist x sn ≤ dist x y + dist y sn := dist_triangle x y sn
    _ = |y - x| + dist sn y := by rw [Real.dist_eq, abs_sub_comm, dist_comm y sn]
    _ < ε / 2 + ε / 2 := add_lt_add hxy (hN n (le_max_left N 1))
    _ = ε := add_halves ε
end PeriodicOverlapClass

/-! ### 4. Mixed overlap-distinctness pattern regularity -/
section MixedPatternRegularity
variable {b m : ℕ}
/-- For `3 ≤ b`, `3 ≤ m`, and `IsMixedPattern ω`, `survivorSet b ω` is
`(Real.log (mixRoot b m) / Real.log b)`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hmix : IsMixedPattern ω) :
    IsAhlforsDavidRegularSet (Real.log (mixRoot b m) / Real.log b) (survivorSet b ω) := by
  obtain ⟨C, hC, hbnd⟩ := exists_card_survivorWords_bounds_of_isMixedPattern hb hm hmix
  exact isAhlforsDavidRegularSet_survivorSet_of_bounds hb (by omega) (one_lt_mixRoot hb hm)
    (zero_lt_one.trans hC) fun k _ ↦ hbnd k
/-- For `3 ≤ b`, `3 ≤ m`, and `IsMixedPattern ω`, all six fractal dimensions of `survivorSet b ω`
equal `ENNReal.ofReal (Real.log (mixRoot b m) / Real.log b)`. -/
theorem six_dimensions_survivorSet_of_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hmix : IsMixedPattern ω) :
    let s : ℝ≥0∞ := ENNReal.ofReal (Real.log (mixRoot b m) / Real.log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_of_isMixedPattern hb hm hmix)
/-- For `3 ≤ b`, `3 ≤ m`, and `IsMixedPattern ω`, `survivorSet b ω` is
`(Real.log (mixRoot b m) / Real.log b)`-Ahlfors--David regular, where `mixRoot b m` is the Pisot
root of `mixPoly b m` in `(b - 1, b)` satisfying `tdRoot b m < mixRoot b m < poRoot b m`. -/
theorem ahlforsRegular_and_isPisot_of_isMixedPattern (hb : 3 ≤ b) (hm : 3 ≤ m)
    {ω : ℕ → Fin m → Fin b} (hmix : IsMixedPattern ω) :
    IsAhlforsDavidRegularSet (Real.log (mixRoot b m) / Real.log b) (survivorSet b ω) ∧
      TauCeti.IsPisot (mixRoot b m) ∧ mixRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      Polynomial.aeval (mixRoot b m) (mixPoly b m) = 0 ∧
      tdRoot b m < mixRoot b m ∧ mixRoot b m < poRoot b m :=
  ⟨isAhlforsDavidRegularSet_survivorSet_of_isMixedPattern hb hm hmix, isPisot_mixRoot hb hm,
    mixRoot_mem_Ioo hb hm, mixRoot_aeval hb hm, tdRoot_lt_mixRoot hb hm, mixRoot_lt_poRoot hb hm⟩
end MixedPatternRegularity
end MovingHole
