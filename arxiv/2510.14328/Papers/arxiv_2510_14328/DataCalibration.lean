/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14328.Defs

/-!
# Nearest-Neighbor Calibration, Empirical Measures, and 20%-Enlarged Support Polyhedra

Data-driven calibration pipeline of `arXiv:2510.14328v1` (Sections 4.1, 4.2, and 4.4):

1. **Nearest-neighbor selection and distance-decay weights**: `neighborCount α N := ⌈α N⌉`,
   `forecastNeighbors` (`Optimization.nearestSubset` on `|f - histForecast i|`), maximum neighbor
   distance `maxNeighborDist`, and probability weights `neighborWeight` (`w_i ∝ (1 - |f - f_i| /
   d_max)^β` with uniform fallback when all selected neighbors have equal distance to `f`).
2. **4D and 6D empirical reference distributions**: `empiricalMarketMeasure4D` and
   `empiricalMarketMeasure6D` supported on the selected neighbor subtype `{i // i ∈ I}`, with
   exact pushforward equality along `marketLiftLp p ∘ MarketOutcome.ofLp p`.
3. **20% box enlargement and `12 × 6` polyhedral support**: sign-preserving enlargement margins
   `enlargeLower` / `enlargeUpper`, explicit `Matrix (Fin 12) (Fin 6) ℝ` constraint matrix
   `calibratedBoxMatrix` and right-hand side `calibratedBoxRhs`, polyhedron `calibratedSupport6D :=
   Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs lo hi)`, nonemptiness,
   convexity, closedness, compactness, empirical sample containment, and bounded-box Lipschitzness
   of the lifting map `\Phi`.

## Main declarations

- `Papers.arxiv_2510_14328.neighborCount`,
  `Papers.arxiv_2510_14328.one_le_neighborCount`,
  `Papers.arxiv_2510_14328.neighborCount_le`,
  `Papers.arxiv_2510_14328.forecastNeighbors`,
  `Papers.arxiv_2510_14328.card_forecastNeighbors`,
  `Papers.arxiv_2510_14328.maxNeighborDist`,
  `Papers.arxiv_2510_14328.rawNeighborWeight`,
  `Papers.arxiv_2510_14328.neighborWeight`,
  `Papers.arxiv_2510_14328.isWeightVec_neighborWeight`,
  `Papers.arxiv_2510_14328.neighborWeight_eq_normalized`,
  `Papers.arxiv_2510_14328.neighborWeight_anti_dist`.
- `Papers.arxiv_2510_14328.empiricalMarketMeasure4D`,
  `Papers.arxiv_2510_14328.empiricalMarketMeasure6D`,
  `Papers.arxiv_2510_14328.map_empiricalMarketMeasure4D_eq`.
- `Papers.arxiv_2510_14328.enlargeLower`, `Papers.arxiv_2510_14328.enlargeUpper`,
  `Papers.arxiv_2510_14328.calibratedBoxMatrix`,
  `Papers.arxiv_2510_14328.calibratedBoxRhs`,
  `Papers.arxiv_2510_14328.calibratedSupport6D`,
  `Papers.arxiv_2510_14328.mem_calibratedSupport6D_iff`,
  `Papers.arxiv_2510_14328.convex_calibratedSupport6D`,
  `Papers.arxiv_2510_14328.isClosed_calibratedSupport6D`,
  `Papers.arxiv_2510_14328.isCompact_calibratedSupport6D`,
  `Papers.arxiv_2510_14328.calibratedBounds6D`,
  `Papers.arxiv_2510_14328.marketLiftVec_mem_calibratedSupport6D`,
  `Papers.arxiv_2510_14328.lipschitzOnWith_marketLiftLp_of_box`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Nearest-neighbor reference distribution (`main.tex:264-272`):
  `neighborCount`, `forecastNeighbors`, `maxNeighborDist`, `neighborWeight`,
  `isWeightVec_neighborWeight`, `neighborWeight_eq_normalized`, `neighborWeight_anti_dist`.
- Lifting of empirical measures (`main.tex:335-336`):
  `empiricalMarketMeasure4D`, `empiricalMarketMeasure6D`, `map_empiricalMarketMeasure4D_eq`.
- 20% enlarged box and `C \in ℝ^{12×6}, d \in ℝ^{12}` polyhedron (`main.tex:297, 340-345`):
  `enlargeLower`, `enlargeUpper`, `calibratedBoxMatrix`, `calibratedBoxRhs`, `calibratedSupport6D`,
  `mem_calibratedSupport6D_iff`, `calibratedBounds6D`, `marketLiftVec_mem_calibratedSupport6D`.
- Bounded-set Lipschitz property of `\Phi` (`main.tex:352`):
  `lipschitzOnWith_marketLiftLp_of_box`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### 1. Nearest-neighbor selection and distance-decay probability weights -/

section NearestNeighborCalibration

/-- Number `⌈α * N⌉` of nearest historical neighbors selected at fraction `α` out of `N` samples.
-/
def neighborCount (α : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (α * (N : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2510_14328.neighborCount`. -/
theorem neighborCount_def (α : ℝ) (N : ℕ) :
    neighborCount α N = Nat.ceil (α * (N : ℝ)) :=
  rfl

/-- Whenever `0 < α` and `0 < N`, at least one neighbor is selected. -/
theorem one_le_neighborCount {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N) :
    1 ≤ neighborCount α N := by
  rw [neighborCount_def]
  exact Nat.ceil_pos.mpr (mul_pos hα (Nat.cast_pos.mpr hN))

/-- Whenever `α ≤ 1`, `neighborCount α N ≤ N`. -/
theorem neighborCount_le {α : ℝ} (hα : α ≤ 1) (N : ℕ) :
    neighborCount α N ≤ N := by
  rw [neighborCount_def]
  exact Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

/-- Deterministic `⌈α * |ι|⌉` historical indices whose forecasts `histForecast i` are closest
to `f` (`main.tex:264`). -/
def forecastNeighbors {ι : Type*} [Fintype ι] [LinearOrder ι] (histForecast : ι → ℝ)
    (f α : ℝ) : Finset ι :=
  Optimization.nearestSubset (fun i ↦ |f - histForecast i|) (neighborCount α (Fintype.card ι))

/-- Definitional unfolding of `Papers.arxiv_2510_14328.forecastNeighbors`. -/
theorem forecastNeighbors_def {ι : Type*} [Fintype ι] [LinearOrder ι] (histForecast : ι → ℝ)
    (f α : ℝ) :
    forecastNeighbors histForecast f α =
      Optimization.nearestSubset
        (fun i ↦ |f - histForecast i|) (neighborCount α (Fintype.card ι)) :=
  rfl

/-- Exact cardinality of `forecastNeighbors` when `α ≤ 1`: `⌈α * |ι|⌉`. -/
theorem card_forecastNeighbors {ι : Type*} [Fintype ι] [LinearOrder ι] (histForecast : ι → ℝ)
    (f : ℝ) {α : ℝ} (hα : α ≤ 1) :
    (forecastNeighbors histForecast f α).card = neighborCount α (Fintype.card ι) := by
  rw [forecastNeighbors_def, Optimization.card_nearestSubset]
  exact min_eq_left (neighborCount_le hα _)

/-- Nonemptiness of `forecastNeighbors` when `Nonempty ι` and `0 < α`. -/
theorem forecastNeighbors_nonempty {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) :
    (forecastNeighbors histForecast f α).Nonempty :=
  Optimization.nearestSubset_nonempty _ (one_le_neighborCount hα Fintype.card_pos)

/-- Every selected neighbor has forecast distance at most every unselected index. -/
theorem abs_forecast_le_of_mem_of_notMem {ι : Type*} [Fintype ι] [LinearOrder ι]
    (histForecast : ι → ℝ) (f α : ℝ) {i j : ι}
    (hi : i ∈ forecastNeighbors histForecast f α)
    (hj : j ∉ forecastNeighbors histForecast f α) :
    |f - histForecast i| ≤ |f - histForecast j| :=
  Optimization.score_le_of_mem_of_notMem_nearestSubset
    (fun k ↦ |f - histForecast k|) (neighborCount α (Fintype.card ι)) hi hj

/-- Maximum forecast distance `d_max` among the selected neighbor subset `I`. -/
def maxNeighborDist {ι : Type*} (histForecast : ι → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (f : ℝ) : ℝ :=
  I.sup' hI fun i ↦ |f - histForecast i|

/-- Definitional unfolding of `Papers.arxiv_2510_14328.maxNeighborDist`. -/
theorem maxNeighborDist_def {ι : Type*} (histForecast : ι → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (f : ℝ) :
    maxNeighborDist histForecast I hI f = I.sup' hI fun i ↦ |f - histForecast i| :=
  rfl

/-- Every selected index has forecast distance in `[0, maxNeighborDist ...]`. -/
theorem abs_sub_le_maxNeighborDist {ι : Type*} (histForecast : ι → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (f : ℝ) {i : ι} (hi : i ∈ I) :
    |f - histForecast i| ≤ maxNeighborDist histForecast I hI f :=
  Finset.le_sup' (fun j ↦ |f - histForecast j|) hi

/-- `0 ≤ maxNeighborDist`. -/
theorem maxNeighborDist_nonneg {ι : Type*} (histForecast : ι → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (f : ℝ) :
    0 ≤ maxNeighborDist histForecast I hI f := by
  have ⟨i, hi⟩ := hI
  exact (abs_nonneg _).trans (abs_sub_le_maxNeighborDist histForecast I hI f hi)

/-- Unnormalized decay weight `(1 - |f - histForecast i| / dMax) ^ β` (`main.tex:270`). -/
def rawNeighborWeight {ι : Type*} (histForecast : ι → ℝ) (f dMax β : ℝ) (i : ι) : ℝ :=
  (1 - |f - histForecast i| / dMax) ^ β

/-- Definitional unfolding of `Papers.arxiv_2510_14328.rawNeighborWeight`. -/
theorem rawNeighborWeight_def {ι : Type*} (histForecast : ι → ℝ) (f dMax β : ℝ) (i : ι) :
    rawNeighborWeight histForecast f dMax β i = (1 - |f - histForecast i| / dMax) ^ β :=
  rfl

/-- Nonnegativity of `rawNeighborWeight` whenever `|f - histForecast i| ≤ dMax`. -/
theorem rawNeighborWeight_nonneg {ι : Type*} (histForecast : ι → ℝ) (f dMax β : ℝ) (i : ι)
    (hd : 0 ≤ dMax) (hle : |f - histForecast i| ≤ dMax) :
    0 ≤ rawNeighborWeight histForecast f dMax β i := by
  rw [rawNeighborWeight_def]
  refine Real.rpow_nonneg (sub_nonneg.mpr ?_) β
  rcases eq_or_lt_of_le hd with rfl | hpos
  · simp
  · exact (div_le_one hpos).mpr hle

/-- Normalized distance-decay weight vector over the selected neighbor index type
`{i : ι // i ∈ forecastNeighbors histForecast f α}` (`0 < α`, `Nonempty ι`), falling back to
uniform weights when all selected neighbors are equidistant from `f` (`∑ raw = 0`). -/
def neighborWeight {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    {i : ι // i ∈ forecastNeighbors histForecast f α} → ℝ :=
  let I := forecastNeighbors histForecast f α
  let hI : I.Nonempty := forecastNeighbors_nonempty histForecast f hα
  let dMax := maxNeighborDist histForecast I hI f
  let total : ℝ := ∑ i : I, rawNeighborWeight histForecast f dMax β i.1
  fun i ↦ if 0 < total then rawNeighborWeight histForecast f dMax β i.1 / total else (I.card : ℝ)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2510_14328.neighborWeight`. -/
theorem neighborWeight_def {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    neighborWeight histForecast f hα β =
      let I := forecastNeighbors histForecast f α
      let hI : I.Nonempty := forecastNeighbors_nonempty histForecast f hα
      let dMax := maxNeighborDist histForecast I hI f
      let total : ℝ := ∑ i : I, rawNeighborWeight histForecast f dMax β i.1
      fun i ↦
        if 0 < total then rawNeighborWeight histForecast f dMax β i.1 / total else (I.card : ℝ)⁻¹ :=
  rfl

/-- `neighborWeight` always forms a valid probability weight vector (`MeasureTheory.IsWeightVec`).
-/
theorem isWeightVec_neighborWeight {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsWeightVec (neighborWeight histForecast f hα β) := by
  classical
  let I := forecastNeighbors histForecast f α
  let hI : I.Nonempty := forecastNeighbors_nonempty histForecast f hα
  let dMax := maxNeighborDist histForecast I hI f
  let total : ℝ := ∑ i : I, rawNeighborWeight histForecast f dMax β i.1
  have hraw : ∀ i : I, 0 ≤ rawNeighborWeight histForecast f dMax β i.1 := fun i ↦
    rawNeighborWeight_nonneg histForecast f dMax β i.1
      (maxNeighborDist_nonneg histForecast I hI f)
      (abs_sub_le_maxNeighborDist histForecast I hI f i.2)
  rw [isWeightVec_iff, neighborWeight_def]
  change (∀ i : I, 0 ≤ if 0 < total then rawNeighborWeight histForecast f dMax β i.1 / total
      else (I.card : ℝ)⁻¹) ∧
    ∑ i : I, (if 0 < total then rawNeighborWeight histForecast f dMax β i.1 / total
      else (I.card : ℝ)⁻¹) = 1
  split_ifs with htot
  · refine ⟨fun i ↦ div_nonneg (hraw i) htot.le, ?_⟩
    rw [← Finset.sum_div]
    exact div_self htot.ne'
  · refine ⟨fun _ ↦ by positivity, ?_⟩
    have hcard_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'

/-- Whenever at least one selected neighbor is strictly closer to `f` than `d_max`,
the sum of raw weights is strictly positive and `neighborWeight` equals the exact normalized ratio
`(1 - |f - f_i| / d_max)^β / ∑_j (1 - |f - f_j| / d_max)^β` (`main.tex:270`). -/
theorem neighborWeight_eq_normalized {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {i₀ : ι} (hi₀ : i₀ ∈ forecastNeighbors histForecast f α)
    (hstrict : |f - histForecast i₀| <
      maxNeighborDist histForecast (forecastNeighbors histForecast f α)
        (forecastNeighbors_nonempty histForecast f hα) f)
    (i : {j : ι // j ∈ forecastNeighbors histForecast f α}) :
    let I := forecastNeighbors histForecast f α
    let hI := forecastNeighbors_nonempty histForecast f hα
    let dMax := maxNeighborDist histForecast I hI f
    neighborWeight histForecast f hα β i =
      rawNeighborWeight histForecast f dMax β i.1 /
        ∑ j : I, rawNeighborWeight histForecast f dMax β j.1 := by
  classical
  intro I hI dMax
  have hd_pos : 0 < dMax := (abs_nonneg _).trans_lt hstrict
  have hraw0_pos : 0 < rawNeighborWeight histForecast f dMax β i₀ := by
    rw [rawNeighborWeight_def]
    exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hd_pos).mpr hstrict)) β
  have hraw_nonneg : ∀ j : I, 0 ≤ rawNeighborWeight histForecast f dMax β j.1 := fun j ↦
    rawNeighborWeight_nonneg histForecast f dMax β j.1 hd_pos.le
      (abs_sub_le_maxNeighborDist histForecast I hI f j.2)
  have htot_pos : 0 < ∑ j : I, rawNeighborWeight histForecast f dMax β j.1 := by
    refine lt_of_lt_of_le hraw0_pos ?_
    exact Finset.single_le_sum (fun j _ ↦ hraw_nonneg j) (Finset.mem_univ (⟨i₀, hi₀⟩ : I))
  rw [neighborWeight_def]
  change (if 0 < ∑ j : I, rawNeighborWeight histForecast f dMax β j.1 then
      rawNeighborWeight histForecast f dMax β i.1 /
        ∑ j : I, rawNeighborWeight histForecast f dMax β j.1
    else (I.card : ℝ)⁻¹) =
    rawNeighborWeight histForecast f dMax β i.1 /
      ∑ j : I, rawNeighborWeight histForecast f dMax β j.1
  split_ifs
  rfl

/-- Monotonicity of `neighborWeight`: for `0 ≤ β`, closer selected neighbors receive at least as
much weight as farther ones (`|f - f_i| ≤ |f - f_j| → w_j ≤ w_i`). -/
theorem neighborWeight_anti_dist {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (f : ℝ) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β)
    {i j : {k : ι // k ∈ forecastNeighbors histForecast f α}}
    (hij : |f - histForecast i.1| ≤ |f - histForecast j.1|) :
    neighborWeight histForecast f hα β j ≤ neighborWeight histForecast f hα β i := by
  classical
  let I := forecastNeighbors histForecast f α
  let hI := forecastNeighbors_nonempty histForecast f hα
  let dMax := maxNeighborDist histForecast I hI f
  let total : ℝ := ∑ k : I, rawNeighborWeight histForecast f dMax β k.1
  rw [neighborWeight_def]
  change (if 0 < total then
        rawNeighborWeight histForecast f dMax β j.1 / total else (I.card : ℝ)⁻¹) ≤
    if 0 < total then rawNeighborWeight histForecast f dMax β i.1 / total else (I.card : ℝ)⁻¹
  split_ifs with htot
  · refine div_le_div_of_nonneg_right ?_ htot.le
    rw [rawNeighborWeight_def, rawNeighborWeight_def]
    have hd : 0 ≤ dMax := maxNeighborDist_nonneg histForecast I hI f
    have hj_le : |f - histForecast j.1| ≤ dMax :=
      abs_sub_le_maxNeighborDist histForecast I hI f j.2
    have hbase_j : 0 ≤ 1 - |f - histForecast j.1| / dMax := by
      rcases eq_or_lt_of_le hd with hd0 | hdpos
      · have hzero : |f - histForecast j.1| = 0 :=
          le_antisymm (hd0 ▸ hj_le) (abs_nonneg _)
        rw [hzero, ← hd0]
        norm_num
      · exact sub_nonneg.mpr ((div_le_one hdpos).mpr hj_le)
    have hbase_le : 1 - |f - histForecast j.1| / dMax ≤ 1 - |f - histForecast i.1| / dMax :=
      sub_le_sub_left (div_le_div_of_nonneg_right hij hd) 1
    exact Real.rpow_le_rpow hbase_j hbase_le hβ
  · exact le_rfl

end NearestNeighborCalibration

/-! ### 2. Empirical 4D and 6D reference distributions -/

section EmpiricalMeasures

/-- The 4D weighted empirical market measure `\widehat{\mathbb{P}}_x` on `PiLp p (Fin 4)`
supported on the `⌈α |ι|⌉` nearest historical outcomes (`main.tex:266`). -/
def empiricalMarketMeasure4D {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)) :=
  finiteProbMeasure (fun i : {i : ι // i ∈ forecastNeighbors histForecast f α} ↦
      (histOutcome i.1).toLp p)
    (neighborWeight histForecast f hα β)

/-- Definitional unfolding of `Papers.arxiv_2510_14328.empiricalMarketMeasure4D`. -/
theorem empiricalMarketMeasure4D_def {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    empiricalMarketMeasure4D p histForecast histOutcome f hα β =
      finiteProbMeasure
        (fun i : {i : ι // i ∈ forecastNeighbors histForecast f α} ↦ (histOutcome i.1).toLp p)
        (neighborWeight histForecast f hα β) :=
  rfl

/-- The 6D lifted empirical measure `\widehat{\mathbb{P}}_ξ` on `PiLp p (Fin 6)` supported on
`\Phi(g_i, s_i, r_i^-, r_i^+)` with identical weights `w_i` (`main.tex:336`). -/
def empiricalMarketMeasure6D {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)) :=
  finiteProbMeasure (fun i : {i : ι // i ∈ forecastNeighbors histForecast f α} ↦
      marketLiftLp p (histOutcome i.1))
    (neighborWeight histForecast f hα β)

/-- Definitional unfolding of `Papers.arxiv_2510_14328.empiricalMarketMeasure6D`. -/
theorem empiricalMarketMeasure6D_def {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    empiricalMarketMeasure6D p histForecast histOutcome f hα β =
      finiteProbMeasure
        (fun i : {i : ι // i ∈ forecastNeighbors histForecast f α} ↦
          marketLiftLp p (histOutcome i.1))
        (neighborWeight histForecast f hα β) :=
  rfl

/-- `empiricalMarketMeasure4D` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMarketMeasure4D {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsProbabilityMeasure (empiricalMarketMeasure4D p histForecast histOutcome f hα β) :=
  isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_neighborWeight histForecast f hα β)

/-- `empiricalMarketMeasure6D` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMarketMeasure6D {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsProbabilityMeasure (empiricalMarketMeasure6D p histForecast histOutcome f hα β) :=
  isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_neighborWeight histForecast f hα β)

/-- Exact lifting pushforward (`main.tex:336`): pushing `empiricalMarketMeasure4D` forward along
`marketLiftLp p ∘ MarketOutcome.ofLp p` produces `empiricalMarketMeasure6D`. -/
theorem map_empiricalMarketMeasure4D_eq {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (p : ℝ≥0∞) (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome)
    (f : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (empiricalMarketMeasure4D p histForecast histOutcome f hα β).map
        (fun v ↦ marketLiftLp p (MarketOutcome.ofLp p v)) =
      empiricalMarketMeasure6D p histForecast histOutcome f hα β := by
  have hm : Measurable
      (fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ marketLiftLp p (MarketOutcome.ofLp p v)) := by
    refine Continuous.measurable ((PiLp.continuous_toLp p _).comp (continuous_pi fun c ↦ ?_))
    have hcoord : ∀ k : Fin 4,
        Continuous (fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ WithLp.ofLp v k) :=
      fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp p _)
    fin_cases c <;> first | exact hcoord _ | exact (hcoord _).mul (hcoord _)
  rw [empiricalMarketMeasure4D_def, map_finiteProbMeasure _ _ hm, empiricalMarketMeasure6D_def]
  simp only [Function.comp_def, MarketOutcome.ofLp_toLp]

end EmpiricalMeasures

/-! ### 3. 20%-enlarged box support polyhedron `C ξ ≤ d` -/

section BoxSupport

/-- Lower 20% enlargement margin (`main.tex:297`): `0.8 * m` when `m ≥ 0` and `1.2 * m` when
`m < 0`. -/
def enlargeLower (m : ℝ) : ℝ :=
  if 0 ≤ m then (4 / 5 : ℝ) * m else (6 / 5 : ℝ) * m

/-- Definitional unfolding of `Papers.arxiv_2510_14328.enlargeLower`. -/
theorem enlargeLower_def (m : ℝ) :
    enlargeLower m = if 0 ≤ m then (4 / 5 : ℝ) * m else (6 / 5 : ℝ) * m :=
  rfl

/-- Upper 20% enlargement margin (`main.tex:297`): `1.2 * M` when `M ≥ 0` and `0.8 * M` when
`M < 0`. -/
def enlargeUpper (M : ℝ) : ℝ :=
  if 0 ≤ M then (6 / 5 : ℝ) * M else (4 / 5 : ℝ) * M

/-- Definitional unfolding of `Papers.arxiv_2510_14328.enlargeUpper`. -/
theorem enlargeUpper_def (M : ℝ) :
    enlargeUpper M = if 0 ≤ M then (6 / 5 : ℝ) * M else (4 / 5 : ℝ) * M :=
  rfl

@[simp]
theorem enlargeLower_of_nonneg {m : ℝ} (hm : 0 ≤ m) : enlargeLower m = (4 / 5 : ℝ) * m := by
  simp [enlargeLower, hm]

@[simp]
theorem enlargeLower_of_neg {m : ℝ} (hm : m < 0) : enlargeLower m = (6 / 5 : ℝ) * m := by
  simp [enlargeLower, not_le.mpr hm]

@[simp]
theorem enlargeUpper_of_nonneg {M : ℝ} (hM : 0 ≤ M) : enlargeUpper M = (6 / 5 : ℝ) * M := by
  simp [enlargeUpper, hM]

@[simp]
theorem enlargeUpper_of_neg {M : ℝ} (hM : M < 0) : enlargeUpper M = (4 / 5 : ℝ) * M := by
  simp [enlargeUpper, not_le.mpr hM]

/-- Sign-independent lower enlargement `enlargeLower m ≤ m`. -/
theorem enlargeLower_le (m : ℝ) : enlargeLower m ≤ m := by
  rw [enlargeLower]
  split_ifs with hm <;> linarith

/-- Sign-independent upper enlargement `M ≤ enlargeUpper M`. -/
theorem le_enlargeUpper (M : ℝ) : M ≤ enlargeUpper M := by
  rw [enlargeUpper]
  split_ifs with hM <;> linarith

/-- The `12 × 6` polyhedral support matrix `C ∈ ℝ^{12×6}` (`main.tex:345`) encoding upper-bound
rows `0..5` (`+e_c`) and lower-bound rows `6..11` (`-e_c`). -/
def calibratedBoxMatrix : Matrix (Fin 12) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    if r.val < 6 then (if r.val = c.val then 1 else 0)
    else (if r.val - 6 = c.val then -1 else 0)

/-- The 12-vector right-hand side `d ∈ ℝ^{12}` (`main.tex:345`) storing `hi c` in rows `0..5`
and `-lo c` in rows `6..11`. -/
def calibratedBoxRhs (lo hi : Fin 6 → ℝ) : Fin 12 → ℝ :=
  fun r ↦ if h : r.val < 6 then hi ⟨r.val, h⟩ else -lo ⟨r.val - 6, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2510_14328.calibratedBoxRhs`. -/
theorem calibratedBoxRhs_def (lo hi : Fin 6 → ℝ) :
    calibratedBoxRhs lo hi =
      fun r ↦ if h : r.val < 6 then hi ⟨r.val, h⟩ else -lo ⟨r.val - 6, by omega⟩ :=
  rfl

@[simp, grind =]
theorem calibratedBoxRhs_apply (lo hi : Fin 6 → ℝ) (r : Fin 12) :
    calibratedBoxRhs lo hi r =
      if h : r.val < 6 then hi ⟨r.val, h⟩ else -lo ⟨r.val - 6, by omega⟩ :=
  rfl

/-- The polyhedral 6D support set `Ξ = {ξ ∈ ℝ⁶ : C ξ ≤ d}` (`main.tex:343`). -/
def calibratedSupport6D (lo hi : Fin 6 → ℝ) : Set (Fin 6 → ℝ) :=
  Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs lo hi)

/-- Definitional unfolding of `Papers.arxiv_2510_14328.calibratedSupport6D`. -/
theorem calibratedSupport6D_def (lo hi : Fin 6 → ℝ) :
    calibratedSupport6D lo hi =
      Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs lo hi) :=
  rfl

private lemma calibratedBoxMatrix_mulVec_lt (c : Fin 6) (ξ : Fin 6 → ℝ) :
    (calibratedBoxMatrix *ᵥ ξ) ⟨c.val, by omega⟩ = ξ c := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
  · simp [calibratedBoxMatrix, c.isLt]
  · intro c' _ hc'
    have hne : c.val ≠ c'.val := fun h ↦ hc' (Fin.ext h).symm
    simp [calibratedBoxMatrix, c.isLt, hne]
  · intro hc_not
    exact (hc_not (Finset.mem_univ c)).elim

private lemma calibratedBoxMatrix_mulVec_ge (c : Fin 6) (ξ : Fin 6 → ℝ) :
    (calibratedBoxMatrix *ᵥ ξ) ⟨c.val + 6, by omega⟩ = -ξ c := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
  · simp [calibratedBoxMatrix]
  · intro c' _ hc'
    have hne : c.val ≠ c'.val := fun h ↦ hc' (Fin.ext h).symm
    simp [calibratedBoxMatrix, hne]
  · intro hc_not
    exact (hc_not (Finset.mem_univ c)).elim

@[simp, grind =]
theorem calibratedBoxMatrix_mulVec_apply (ξ : Fin 6 → ℝ) (r : Fin 12) :
    (calibratedBoxMatrix *ᵥ ξ) r =
      if h : r.val < 6 then ξ ⟨r.val, h⟩ else -ξ ⟨r.val - 6, by omega⟩ := by
  split_ifs with hr
  · have heq : (⟨r.val, by omega⟩ : Fin 12) = r := by ext; rfl
    simpa only [heq] using calibratedBoxMatrix_mulVec_lt ⟨r.val, hr⟩ ξ
  · have heq : (⟨r.val - 6 + 6, by omega⟩ : Fin 12) = r := by ext; simp; omega
    simpa only [heq] using calibratedBoxMatrix_mulVec_ge ⟨r.val - 6, by omega⟩ ξ

@[simp, grind =]
theorem calibratedBoxMatrix_transpose_mulVec (γ : Fin 12 → ℝ) (c : Fin 6) :
    (calibratedBoxMatrixᵀ *ᵥ γ) c = γ ⟨c.val, by omega⟩ - γ ⟨c.val + 6, by omega⟩ := by
  let r₁ : Fin 12 := ⟨c.val, by omega⟩
  let r₂ : Fin 12 := ⟨c.val + 6, by omega⟩
  have hne : r₁ ≠ r₂ := by
    intro h
    have hv := congrArg Fin.val h
    simp [r₁, r₂] at hv
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase (Finset.univ.erase r₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
  have hrest :
      ∑ r ∈ (Finset.univ.erase r₁).erase r₂, calibratedBoxMatrixᵀ c r * γ r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
    have hr1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp only [Matrix.transpose_apply, calibratedBoxMatrix, Matrix.of_apply]
    split_ifs with hlt heq1 heq2
    · exfalso
      exact hr1 (Fin.ext heq1)
    · simp
    · exfalso
      apply hr2
      ext
      dsimp [r₂]
      omega
    · simp
  rw [hrest, add_zero]
  simp only [Matrix.transpose_apply, calibratedBoxMatrix, Matrix.of_apply, r₁, r₂, c.isLt,
    ↓reduceIte, not_lt.mpr (by omega : 6 ≤ c.val + 6), Nat.add_sub_cancel]
  ring

/-- Coordinatewise evaluation formula for `calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ`. -/
theorem calibratedBoxRhs_sub_mulVec_apply (lo hi ξ : Fin 6 → ℝ) (r : Fin 12) :
    (calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ) r =
      if h : r.val < 6 then hi ⟨r.val, h⟩ - ξ ⟨r.val, h⟩
      else ξ ⟨r.val - 6, by omega⟩ - lo ⟨r.val - 6, by omega⟩ := by
  simp only [Pi.sub_apply, calibratedBoxRhs_apply, calibratedBoxMatrix_mulVec_apply]
  split_ifs <;> ring

/-- Explicit 6-coordinate expansion of the dual slack pairing
`γ ⬝ᵥ (calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ)`. -/
theorem calibratedBoxRhs_sub_mulVec_dotProduct (lo hi ξ : Fin 6 → ℝ) (γ : Fin 12 → ℝ) :
    γ ⬝ᵥ (calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ) =
      ∑ c : Fin 6,
        (γ ⟨c.val, by omega⟩ * (hi c - ξ c) + γ ⟨c.val + 6, by omega⟩ * (ξ c - lo c)) := by
  rw [dotProduct]
  have heq : ∑ r : Fin 12, γ r * (calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ) r =
      (∑ c : Fin 6, γ ⟨c.val, by omega⟩ * (hi c - ξ c)) +
        ∑ c : Fin 6, γ ⟨c.val + 6, by omega⟩ * (ξ c - lo c) := by
    change ∑ r : Fin (6 + 6), γ r * (calibratedBoxRhs lo hi - calibratedBoxMatrix *ᵥ ξ) r = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hfin : (Fin.castAdd 6 c : Fin 12) = ⟨c.val, by omega⟩ := Fin.ext rfl
      rw [hfin, calibratedBoxRhs_sub_mulVec_apply]
      simp [c.isLt]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hfin : (Fin.natAdd 6 c : Fin 12) = ⟨c.val + 6, by omega⟩ :=
        Fin.ext (by simp)
      rw [hfin, calibratedBoxRhs_sub_mulVec_apply]
      simp [not_lt.mpr (by omega : 6 ≤ c.val + 6)]
  rw [heq, Finset.sum_add_distrib]

/-- Exact coordinatewise characterization: `ξ ∈ calibratedSupport6D lo hi` iff
`lo c ≤ ξ c ≤ hi c` for all `c : Fin 6`. -/
@[simp, grind =]
theorem mem_calibratedSupport6D_iff {lo hi ξ : Fin 6 → ℝ} :
    ξ ∈ calibratedSupport6D lo hi ↔ ∀ c : Fin 6, lo c ≤ ξ c ∧ ξ c ≤ hi c := by
  rw [calibratedSupport6D_def, Matrix.mem_matrixPolyhedron_iff]
  constructor
  · intro h c
    have hup := h ⟨c.val, by omega⟩
    have hlo := h ⟨c.val + 6, by omega⟩
    rw [calibratedBoxMatrix_mulVec_lt] at hup
    rw [calibratedBoxMatrix_mulVec_ge] at hlo
    simp only [calibratedBoxRhs, c.isLt, ↓reduceDIte, not_lt.mpr (by omega : 6 ≤ c.val + 6),
      Nat.add_sub_cancel] at hup hlo
    exact ⟨by linarith, hup⟩
  · intro h r
    rw [calibratedBoxMatrix_mulVec_apply, calibratedBoxRhs_apply]
    split_ifs with hr
    · exact (h ⟨r.val, hr⟩).2
    · exact neg_le_neg (h ⟨r.val - 6, by omega⟩).1

/-- `calibratedSupport6D lo hi` equals the coordinate product box
`Set.univ.pi fun c ↦ Set.Icc (lo c) (hi c)`. -/
theorem calibratedSupport6D_eq_pi (lo hi : Fin 6 → ℝ) :
    calibratedSupport6D lo hi = Set.univ.pi fun c : Fin 6 ↦ Set.Icc (lo c) (hi c) := by
  ext ξ
  simp only [mem_calibratedSupport6D_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- Nonemptiness of `calibratedSupport6D lo hi` iff `∀ c, lo c ≤ hi c`. -/
theorem calibratedSupport6D_nonempty_iff {lo hi : Fin 6 → ℝ} :
    (calibratedSupport6D lo hi).Nonempty ↔ ∀ c : Fin 6, lo c ≤ hi c := by
  rw [calibratedSupport6D_eq_pi]
  constructor
  · rintro ⟨ξ, hξ⟩ c
    exact (hξ c (by simp)).1.trans (hξ c (by simp)).2
  · intro h
    exact ⟨lo, fun c _ ↦ ⟨le_rfl, h c⟩⟩

/-- Convexity of `calibratedSupport6D lo hi`. -/
theorem convex_calibratedSupport6D (lo hi : Fin 6 → ℝ) :
    Convex ℝ (calibratedSupport6D lo hi) :=
  Matrix.convex_matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs lo hi)

/-- Closedness of `calibratedSupport6D lo hi` in `Fin 6 → ℝ`. -/
theorem isClosed_calibratedSupport6D (lo hi : Fin 6 → ℝ) :
    IsClosed (calibratedSupport6D lo hi) :=
  Matrix.isClosed_matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs lo hi)

/-- Compactness of `calibratedSupport6D lo hi` in `Fin 6 → ℝ`. -/
theorem isCompact_calibratedSupport6D (lo hi : Fin 6 → ℝ) :
    IsCompact (calibratedSupport6D lo hi) := by
  rw [calibratedSupport6D_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Compactness of the embedded polyhedron `WithLp.toLp p '' calibratedSupport6D lo hi` in
`PiLp p (fun _ : Fin 6 ↦ ℝ)`. -/
theorem isCompact_toLp_calibratedSupport6D (p : ℝ≥0∞) (lo hi : Fin 6 → ℝ) :
    IsCompact (WithLp.toLp p '' calibratedSupport6D lo hi) :=
  (isCompact_calibratedSupport6D lo hi).image (PiLp.continuous_toLp p _)

/-- Empirical 20%-enlarged 6D coordinate bounds `(lo, hi)` derived from a nonempty historical
dataset `histOutcome : ι → MarketOutcome` (`main.tex:341`). -/
def calibratedBounds6D {ι : Type*} [Fintype ι] [Nonempty ι] (histOutcome : ι → MarketOutcome) :
    (Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  (fun c ↦
      enlargeLower (Finset.univ.inf' Finset.univ_nonempty fun i ↦ marketLiftVec (histOutcome i) c),
   fun c ↦
      enlargeUpper (Finset.univ.sup' Finset.univ_nonempty fun i ↦ marketLiftVec (histOutcome i) c))

/-- Definitional unfolding of `Papers.arxiv_2510_14328.calibratedBounds6D`. -/
theorem calibratedBounds6D_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (histOutcome : ι → MarketOutcome) :
    calibratedBounds6D histOutcome =
      (fun c ↦
          enlargeLower
            (Finset.univ.inf' Finset.univ_nonempty fun i ↦ marketLiftVec (histOutcome i) c),
       fun c ↦
          enlargeUpper
            (Finset.univ.sup' Finset.univ_nonempty fun i ↦ marketLiftVec (histOutcome i) c)) :=
  rfl

/-- Every lifted historical training outcome lies in the calibrated 6D support box
`calibratedSupport6D (calibratedBounds6D histOutcome).1 (calibratedBounds6D histOutcome).2`. -/
theorem marketLiftVec_mem_calibratedSupport6D {ι : Type*} [Fintype ι] [Nonempty ι]
    (histOutcome : ι → MarketOutcome) (i : ι) :
    let bounds := calibratedBounds6D histOutcome
    marketLiftVec (histOutcome i) ∈ calibratedSupport6D bounds.1 bounds.2 := by
  intro bounds
  rw [mem_calibratedSupport6D_iff]
  intro c
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ marketLiftVec (histOutcome j) c) ≤
      marketLiftVec (histOutcome i) c :=
    Finset.inf'_le (fun j ↦ marketLiftVec (histOutcome j) c) (Finset.mem_univ i)
  have hmax : marketLiftVec (histOutcome i) c ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ marketLiftVec (histOutcome j) c) :=
    Finset.le_sup' (fun j ↦ marketLiftVec (histOutcome j) c) (Finset.mem_univ i)
  exact ⟨(enlargeLower_le _).trans hmin, hmax.trans (le_enlargeUpper _)⟩

/-- `calibratedSupport6D` built from any nonempty dataset is nonempty. -/
theorem calibratedSupport6D_calibratedBounds6D_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (histOutcome : ι → MarketOutcome) :
    let bounds := calibratedBounds6D histOutcome
    (calibratedSupport6D bounds.1 bounds.2).Nonempty :=
  ⟨marketLiftVec (histOutcome (Classical.arbitrary ι)),
    marketLiftVec_mem_calibratedSupport6D histOutcome _⟩

/-- Whenever product bounds `(lo 4, hi 4)` and `(lo 5, hi 5)` cover `g * r^-` and `g * r^+` over
the 4D coordinate box `[lo4, hi4]`, the lifted image lies inside `calibratedSupport6D`. -/
theorem marketLiftVec_image_subset_calibratedSupport6D {lo hi : Fin 6 → ℝ}
    (hprod : ∀ x : MarketOutcome,
      (∀ c : Fin 4, lo ⟨c.val, by omega⟩ ≤ x.toFin4 c ∧ x.toFin4 c ≤ hi ⟨c.val, by omega⟩) →
      lo 4 ≤ x.g * x.rMinus ∧ x.g * x.rMinus ≤ hi 4 ∧
      lo 5 ≤ x.g * x.rPlus ∧ x.g * x.rPlus ≤ hi 5) :
    marketLiftVec '' {x : MarketOutcome |
        ∀ c : Fin 4, lo ⟨c.val, by omega⟩ ≤ x.toFin4 c ∧ x.toFin4 c ≤ hi ⟨c.val, by omega⟩} ⊆
      calibratedSupport6D lo hi := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_calibratedSupport6D_iff]
  intro c
  fin_cases c
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hx 3
  · exact ⟨(hprod x hx).1, (hprod x hx).2.1⟩
  · exact ⟨(hprod x hx).2.2.1, (hprod x hx).2.2.2⟩

/-- Explicit global Lipschitzness on a bounded 4D box (`main.tex:352`): for any box `|g| ≤ B_g`,
`|r^-| ≤ B_r, |r^+| ≤ B_r` on `PiLp 1 (fun _ : Fin 4 ↦ ℝ)`, the 6D lifting `\Phi` is
`(1 + 2 * B_g + 2 * B_r)`-Lipschitz in `ℓ₁` norm. -/
theorem lipschitzOnWith_marketLiftLp_of_box (Bg Br : ℝ) (hBg : 0 ≤ Bg) (hBr : 0 ≤ Br) :
    LipschitzOnWith (⟨1 + 2 * Bg + 2 * Br, by positivity⟩ : NNReal)
      (fun v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v))
      {v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) |
        |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
        |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
        |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br} := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub, ← WithLp.toLp_sub,
    PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  have hu_g : |WithLp.ofLp u 0| ≤ Bg := hu.1
  have hu_rm : |WithLp.ofLp u 2| ≤ Br := hu.2.1
  have hv_g : |WithLp.ofLp v 0| ≤ Bg := hv.1
  have hv_rp : |WithLp.ofLp v 3| ≤ Br := hv.2.2
  have hrm_prod : |WithLp.ofLp u 0 * WithLp.ofLp u 2 - WithLp.ofLp v 0 * WithLp.ofLp v 2| ≤
      Br * |WithLp.ofLp u 0 - WithLp.ofLp v 0| + Bg * |WithLp.ofLp u 2 - WithLp.ofLp v 2| := by
    have hsplit : WithLp.ofLp u 0 * WithLp.ofLp u 2 - WithLp.ofLp v 0 * WithLp.ofLp v 2 =
        (WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp u 2 +
          WithLp.ofLp v 0 * (WithLp.ofLp u 2 - WithLp.ofLp v 2) := by ring
    rw [hsplit]
    calc
      |(WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp u 2 +
          WithLp.ofLp v 0 * (WithLp.ofLp u 2 - WithLp.ofLp v 2)|
          ≤ |(WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp u 2| +
              |WithLp.ofLp v 0 * (WithLp.ofLp u 2 - WithLp.ofLp v 2)| := abs_add_le _ _
      _ = |WithLp.ofLp u 0 - WithLp.ofLp v 0| * |WithLp.ofLp u 2| +
            |WithLp.ofLp v 0| * |WithLp.ofLp u 2 - WithLp.ofLp v 2| := by rw [abs_mul, abs_mul]
      _ ≤ |WithLp.ofLp u 0 - WithLp.ofLp v 0| * Br + Bg * |WithLp.ofLp u 2 - WithLp.ofLp v 2| := by
            gcongr
      _ = Br * |WithLp.ofLp u 0 - WithLp.ofLp v 0| + Bg * |WithLp.ofLp u 2 - WithLp.ofLp v 2| := by
            ring
  have hrp_prod : |WithLp.ofLp u 0 * WithLp.ofLp u 3 - WithLp.ofLp v 0 * WithLp.ofLp v 3| ≤
      Br * |WithLp.ofLp u 0 - WithLp.ofLp v 0| + Bg * |WithLp.ofLp u 3 - WithLp.ofLp v 3| := by
    have hsplit : WithLp.ofLp u 0 * WithLp.ofLp u 3 - WithLp.ofLp v 0 * WithLp.ofLp v 3 =
        (WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp v 3 +
          WithLp.ofLp u 0 * (WithLp.ofLp u 3 - WithLp.ofLp v 3) := by ring
    rw [hsplit]
    calc
      |(WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp v 3 +
          WithLp.ofLp u 0 * (WithLp.ofLp u 3 - WithLp.ofLp v 3)|
          ≤ |(WithLp.ofLp u 0 - WithLp.ofLp v 0) * WithLp.ofLp v 3| +
              |WithLp.ofLp u 0 * (WithLp.ofLp u 3 - WithLp.ofLp v 3)| := abs_add_le _ _
      _ = |WithLp.ofLp u 0 - WithLp.ofLp v 0| * |WithLp.ofLp v 3| +
            |WithLp.ofLp u 0| * |WithLp.ofLp u 3 - WithLp.ofLp v 3| := by rw [abs_mul, abs_mul]
      _ ≤ |WithLp.ofLp u 0 - WithLp.ofLp v 0| * Br + Bg * |WithLp.ofLp u 3 - WithLp.ofLp v 3| := by
            gcongr
      _ = Br * |WithLp.ofLp u 0 - WithLp.ofLp v 0| + Bg * |WithLp.ofLp u 3 - WithLp.ofLp v 3| := by
            ring
  have hsum6 :
      ∑ i : Fin 6, ‖(WithLp.ofLp (marketLiftLp 1 (MarketOutcome.ofLp 1 u)) -
          WithLp.ofLp (marketLiftLp 1 (MarketOutcome.ofLp 1 v))) i‖ =
        |WithLp.ofLp u 0 - WithLp.ofLp v 0| + |WithLp.ofLp u 1 - WithLp.ofLp v 1| +
          |WithLp.ofLp u 2 - WithLp.ofLp v 2| + |WithLp.ofLp u 3 - WithLp.ofLp v 3| +
          |WithLp.ofLp u 0 * WithLp.ofLp u 2 - WithLp.ofLp v 0 * WithLp.ofLp v 2| +
          |WithLp.ofLp u 0 * WithLp.ofLp u 3 - WithLp.ofLp v 0 * WithLp.ofLp v 3| := by
    rw [Fin.sum_univ_six]
    simp only [Pi.sub_apply, Real.norm_eq_abs, ofLp_marketLiftLp, marketLiftVec_zero,
      marketLiftVec_one, marketLiftVec_two, marketLiftVec_three, marketLiftVec_four,
      marketLiftVec_five, MarketOutcome.ofLp_g, MarketOutcome.ofLp_s,
      MarketOutcome.ofLp_rMinus, MarketOutcome.ofLp_rPlus]
  have hsum4 :
      ∑ i : Fin 4, ‖(WithLp.ofLp u - WithLp.ofLp v) i‖ =
        |WithLp.ofLp u 0 - WithLp.ofLp v 0| + |WithLp.ofLp u 1 - WithLp.ofLp v 1| +
          |WithLp.ofLp u 2 - WithLp.ofLp v 2| + |WithLp.ofLp u 3 - WithLp.ofLp v 3| := by
    rw [Fin.sum_univ_four]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [hsum6, hsum4]
  change _ ≤ (1 + 2 * Bg + 2 * Br) * _
  have h0 : 0 ≤ |WithLp.ofLp u 0 - WithLp.ofLp v 0| := abs_nonneg _
  have h1 : 0 ≤ |WithLp.ofLp u 1 - WithLp.ofLp v 1| := abs_nonneg _
  have h2 : 0 ≤ |WithLp.ofLp u 2 - WithLp.ofLp v 2| := abs_nonneg _
  have h3 : 0 ≤ |WithLp.ofLp u 3 - WithLp.ofLp v 3| := abs_nonneg _
  nlinarith [mul_nonneg hBg h1, mul_nonneg hBg h0, mul_nonneg hBr h1, mul_nonneg hBr h2,
    mul_nonneg hBr h3]

end BoxSupport

end Papers.arxiv_2510_14328
