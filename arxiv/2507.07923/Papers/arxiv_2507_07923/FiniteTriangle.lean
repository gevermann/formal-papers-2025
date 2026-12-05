module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# General 7-Point Discrete Measure and Semicircular Arc Quantization (`arXiv:2507.07923v2`)

This module formalizes:
1. computable rational moments and partition enumerators for 7-point discrete probability
   distributions supported on `{-3, -2, -1, 0, 1, 2, 3}` with positive rational weights;
2. general measure and Voronoi properties of `sevenPointMeasure w`, including non-existence of
   constrained optimal `n`-point sets for `n ≥ 8`; and
3. complete optimal sets and quantization errors for `sevenPointMeasure w` constrained to the
   upper semicircular arc `semicircleSet 0 3` of radius `3` centered at the origin.

The equilateral triangle boundary optimization results (`triSet3`) are formalized in
`Papers/arxiv_2507_07923/FiniteTriangleOpt.lean`.

## Main declarations

- **Computable rational definitions**:
  `Papers.arxiv_2507_07923.sevenPointXQ`,
  `Papers.arxiv_2507_07923.moment1Q`,
  `Papers.arxiv_2507_07923.moment2Q`,
  `Papers.arxiv_2507_07923.posMomentQ`,
  `Papers.arxiv_2507_07923.negMomentQ`,
  `Papers.arxiv_2507_07923.triBlockWeightQ`,
  `Papers.arxiv_2507_07923.triBlockSum1Q`,
  `Papers.arxiv_2507_07923.triBlockSum2Q`,
  `Papers.arxiv_2507_07923.triBlockMeanQ`,
  `Papers.arxiv_2507_07923.triBlockErrQ`,
  `Papers.arxiv_2507_07923.triEnumPartitionsAux`,
  `Papers.arxiv_2507_07923.triPartitionsQ`,
  `Papers.arxiv_2507_07923.triMinErrQ`,
  `Papers.arxiv_2507_07923.triOptimalTuplesQ`,
  `Papers.arxiv_2507_07923.triPairLtQ`.
- **General 7-point discrete measure**:
  `Papers.arxiv_2507_07923.sevenPointX`,
  `Papers.arxiv_2507_07923.sevenPointMeasure`,
  `Papers.arxiv_2507_07923.isProbabilityMeasure_sevenPointMeasure`,
  `Papers.arxiv_2507_07923.integral_sevenPointMeasure`,
  `Papers.arxiv_2507_07923.sevenPointMeasure_compl_toPlane_eq_zero`,
  `Papers.arxiv_2507_07923.sevenPointMeasure_compl_support_eq_zero`,
  `Papers.arxiv_2507_07923.distortionError_sevenPointMeasure`,
  `Papers.arxiv_2507_07923.openVoronoiCell_empty_support_measure_zero`,
  `Papers.arxiv_2507_07923.not_exists_isConstrainedOptimalSet_sevenPointMeasure_ge8`.
- **Semicircular arc constraint**:
  `Papers.arxiv_2507_07923.distortionError_sevenPointMeasure_semicircle_singleton`,
  `Papers.arxiv_2507_07923.constrainedQuantizationError_sevenPointMeasure_semicircle_two`,
  `Papers.arxiv_2507_07923.isConstrainedOptimalSet_sevenPointMeasure_semicircle_two`,
  `Papers.arxiv_2507_07923.not_exists_isConstrainedOptimalSet_sevenPointMeasure_semicircle_ge3`.

## Source correspondence

- `Pbt.tex` (Sections 3 and 4):
  - Semicircular arc constraint: `\label{sub11}` (Propositions 3.1.1, 3.1.2, 4.1.1, 4.1.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_07923

section

/-! ### 1. Computable rational moments and triangle partition enumerator -/

/-- Rational support coordinate `i - 3` in `{-3, -2, -1, 0, 1, 2, 3}` for `i : Fin 7`. -/
def sevenPointXQ (i : Fin 7) : ℚ :=
  (i : ℚ) - 3

/-- Definitional equation for `sevenPointXQ`. -/
theorem sevenPointXQ_def (i : Fin 7) : sevenPointXQ i = (i : ℚ) - 3 :=
  rfl

/-- Strict monotonicity of `sevenPointXQ`. -/
theorem strictMono_sevenPointXQ : StrictMono sevenPointXQ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sevenPointXQ_def] <;> norm_num

/-- Every `sevenPointXQ i` lies in `[-3, 3]`. -/
theorem sevenPointXQ_mem_Icc (i : Fin 7) : sevenPointXQ i ∈ Set.Icc (-3) 3 := by
  fin_cases i <;> simp [sevenPointXQ_def] <;> norm_num

/-- First rational moment `∑ i, w i * sevenPointXQ i` of the 7-point distribution. -/
def moment1Q (w : Fin 7 → ℚ) : ℚ :=
  ∑ i : Fin 7, w i * sevenPointXQ i

/-- Definitional equation for `moment1Q`. -/
theorem moment1Q_def (w : Fin 7 → ℚ) : moment1Q w = ∑ i : Fin 7, w i * sevenPointXQ i :=
  rfl

/-- Second rational moment `∑ i, w i * sevenPointXQ i ^ 2` of the 7-point distribution. -/
def moment2Q (w : Fin 7 → ℚ) : ℚ :=
  ∑ i : Fin 7, w i * sevenPointXQ i ^ 2

/-- Definitional equation for `moment2Q`. -/
theorem moment2Q_def (w : Fin 7 → ℚ) : moment2Q w = ∑ i : Fin 7, w i * sevenPointXQ i ^ 2 :=
  rfl

/-- Positive-support partial first moment `∑_{i : x_i > 0} w i * x_i`. -/
def posMomentQ (w : Fin 7 → ℚ) : ℚ :=
  ∑ i ∈ Finset.filter (fun i : Fin 7 ↦ 0 < sevenPointXQ i) Finset.univ,
    w i * sevenPointXQ i

/-- Definitional equation for `posMomentQ`. -/
theorem posMomentQ_def (w : Fin 7 → ℚ) :
    posMomentQ w =
      ∑ i ∈ Finset.filter (fun i : Fin 7 ↦ 0 < sevenPointXQ i) Finset.univ,
        w i * sevenPointXQ i :=
  rfl

/-- Negative-support partial first moment `∑_{i : x_i < 0} w i * (-x_i)`. -/
def negMomentQ (w : Fin 7 → ℚ) : ℚ :=
  ∑ i ∈ Finset.filter (fun i : Fin 7 ↦ sevenPointXQ i < 0) Finset.univ,
    w i * (-sevenPointXQ i)

/-- Definitional equation for `negMomentQ`. -/
theorem negMomentQ_def (w : Fin 7 → ℚ) :
    negMomentQ w =
      ∑ i ∈ Finset.filter (fun i : Fin 7 ↦ sevenPointXQ i < 0) Finset.univ,
        w i * (-sevenPointXQ i) :=
  rfl

/-- Decomposition `moment1Q w = posMomentQ w - negMomentQ w`. -/
theorem moment1Q_eq_posMomentQ_sub_negMomentQ (w : Fin 7 → ℚ) :
    moment1Q w = posMomentQ w - negMomentQ w := by
  rw [moment1Q_def, posMomentQ_def, negMomentQ_def]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i <;> simp [sevenPointXQ] <;> norm_num

/-- Total rational weight of the contiguous index block `Ico lo (lo + len)` in `Fin 7`. -/
def triBlockWeightQ (w : Fin 7 → ℚ) (lo len : ℕ) : ℚ :=
  ∑ m ∈ Finset.Ico lo (lo + len), if h : m < 7 then w ⟨m, h⟩ else 0

/-- Definitional equation for `triBlockWeightQ`. -/
theorem triBlockWeightQ_def (w : Fin 7 → ℚ) (lo len : ℕ) :
    triBlockWeightQ w lo len =
      ∑ m ∈ Finset.Ico lo (lo + len), if h : m < 7 then w ⟨m, h⟩ else 0 :=
  rfl

/-- First rational moment of the contiguous index block `Ico lo (lo + len)` in `Fin 7`. -/
def triBlockSum1Q (w : Fin 7 → ℚ) (lo len : ℕ) : ℚ :=
  ∑ m ∈ Finset.Ico lo (lo + len), if h : m < 7 then w ⟨m, h⟩ * sevenPointXQ ⟨m, h⟩ else 0

/-- Definitional equation for `triBlockSum1Q`. -/
theorem triBlockSum1Q_def (w : Fin 7 → ℚ) (lo len : ℕ) :
    triBlockSum1Q w lo len =
      ∑ m ∈ Finset.Ico lo (lo + len), if h : m < 7 then w ⟨m, h⟩ * sevenPointXQ ⟨m, h⟩ else 0 :=
  rfl

/-- Second rational moment of the contiguous index block `Ico lo (lo + len)` in `Fin 7`. -/
def triBlockSum2Q (w : Fin 7 → ℚ) (lo len : ℕ) : ℚ :=
  ∑ m ∈ Finset.Ico lo (lo + len),
    if h : m < 7 then w ⟨m, h⟩ * sevenPointXQ ⟨m, h⟩ ^ 2 else 0

/-- Definitional equation for `triBlockSum2Q`. -/
theorem triBlockSum2Q_def (w : Fin 7 → ℚ) (lo len : ℕ) :
    triBlockSum2Q w lo len =
      ∑ m ∈ Finset.Ico lo (lo + len),
        if h : m < 7 then w ⟨m, h⟩ * sevenPointXQ ⟨m, h⟩ ^ 2 else 0 :=
  rfl

/-- Rational cluster mean `S1 / W` of the contiguous index block `Ico lo (lo + len)`. -/
def triBlockMeanQ (w : Fin 7 → ℚ) (lo len : ℕ) : ℚ :=
  triBlockSum1Q w lo len / triBlockWeightQ w lo len

/-- Definitional equation for `triBlockMeanQ`. -/
theorem triBlockMeanQ_def (w : Fin 7 → ℚ) (lo len : ℕ) :
    triBlockMeanQ w lo len = triBlockSum1Q w lo len / triBlockWeightQ w lo len :=
  rfl

/-- Exact rational distortion contribution of the contiguous block `Ico lo (lo + len)`
assigned to side `s` (`false` = left side `AC`, `true` = right side `BC`). -/
def triBlockErrQ (w : Fin 7 → ℚ) (lo len : ℕ) (s : Bool) : ℚ :=
  let W := triBlockWeightQ w lo len
  let S1 := triBlockSum1Q w lo len
  let S2 := triBlockSum2Q w lo len
  if s then
    S2 - (9 / 2) * S1 + (27 / 4) * W - S1 ^ 2 / (4 * W)
  else
    S2 + (9 / 2) * S1 + (27 / 4) * W - S1 ^ 2 / (4 * W)

/-- Definitional equation for `triBlockErrQ`. -/
theorem triBlockErrQ_def (w : Fin 7 → ℚ) (lo len : ℕ) (s : Bool) :
    triBlockErrQ w lo len s =
      if s then
        triBlockSum2Q w lo len - (9 / 2) * triBlockSum1Q w lo len +
          (27 / 4) * triBlockWeightQ w lo len -
          triBlockSum1Q w lo len ^ 2 / (4 * triBlockWeightQ w lo len)
      else
        triBlockSum2Q w lo len + (9 / 2) * triBlockSum1Q w lo len +
          (27 / 4) * triBlockWeightQ w lo len -
          triBlockSum1Q w lo len ^ 2 / (4 * triBlockWeightQ w lo len) :=
  rfl

/-- Recursive enumerator of all `(err, tuple)` pairs partitioning `[lo, total)` into `k`
nonempty contiguous intervals with monotone `Bool` sides bounded below by `minSide`. -/
def triEnumPartitionsAux (w : Fin 7 → ℚ) :
    ℕ → ℕ → ℕ → Bool → List (ℚ × List (Bool × ℚ))
  | 0, lo, total, _ =>
    if lo == total then [(0, [])] else []
  | k + 1, lo, total, minSide =>
    let sides : List Bool := if minSide then [true] else [false, true]
    sides.flatMap fun s ↦
      (List.range' 1 (total - lo)).flatMap fun len ↦
        (triEnumPartitionsAux w k (lo + len) total s).map fun p ↦
          (triBlockErrQ w lo len s + p.1, (s, triBlockMeanQ w lo len) :: p.2)

/-- Equation lemma for `triEnumPartitionsAux` at `k = 0`. -/
@[simp]
theorem triEnumPartitionsAux_zero (w : Fin 7 → ℚ) (lo total : ℕ) (minSide : Bool) :
    triEnumPartitionsAux w 0 lo total minSide = if lo == total then [(0, [])] else [] :=
  rfl

/-- Equation lemma for `triEnumPartitionsAux` at `k + 1`. -/
theorem triEnumPartitionsAux_succ (w : Fin 7 → ℚ) (k lo total : ℕ) (minSide : Bool) :
    triEnumPartitionsAux w (k + 1) lo total minSide =
      (if minSide then [true] else [false, true]).flatMap fun s ↦
        (List.range' 1 (total - lo)).flatMap fun len ↦
          (triEnumPartitionsAux w k (lo + len) total s).map fun p ↦
            (triBlockErrQ w lo len s + p.1, (s, triBlockMeanQ w lo len) :: p.2) :=
  rfl

/-- All `(err, tuple)` pairs for valid `n`-partitions of `Fin 7` with monotone side
assignments. -/
def triPartitionsQ (w : Fin 7 → ℚ) (n : ℕ) : List (ℚ × List (Bool × ℚ)) :=
  triEnumPartitionsAux w n 0 7 false

/-- Definitional equation for `triPartitionsQ`. -/
theorem triPartitionsQ_def (w : Fin 7 → ℚ) (n : ℕ) :
    triPartitionsQ w n = triEnumPartitionsAux w n 0 7 false :=
  rfl

/-- Minimum rational quantization error on `triSet3` over all valid `n`-partitions. -/
def triMinErrQ (w : Fin 7 → ℚ) (n : ℕ) : ℚ :=
  match triPartitionsQ w n with
  | [] => 0
  | p :: ps => ps.foldl (fun acc q ↦ min acc q.1) p.1

/-- Definitional equation for `triMinErrQ`. -/
theorem triMinErrQ_def (w : Fin 7 → ℚ) (n : ℕ) :
    triMinErrQ w n = match triPartitionsQ w n with
      | [] => 0
      | p :: ps => ps.foldl (fun acc q ↦ min acc q.1) p.1 :=
  rfl

/-- Deduplicated list of distinct optimal `n`-tuples `(side, mean)` achieving `triMinErrQ w n`. -/
def triOptimalTuplesQ (w : Fin 7 → ℚ) (n : ℕ) : List (List (Bool × ℚ)) :=
  (((triPartitionsQ w n).filter (fun p ↦ p.1 == triMinErrQ w n)).map Prod.snd).dedup

/-- Definitional equation for `triOptimalTuplesQ`. -/
theorem triOptimalTuplesQ_def (w : Fin 7 → ℚ) (n : ℕ) :
    triOptimalTuplesQ w n =
      (((triPartitionsQ w n).filter (fun p ↦ p.1 == triMinErrQ w n)).map Prod.snd).dedup :=
  rfl

/-- Strict lexicographic order on side-mean pairs `Bool × ℚ`. -/
def triPairLtQ (a b : Bool × ℚ) : Prop :=
  (a.1 = false ∧ b.1 = true) ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Definitional equation for `triPairLtQ`. -/
theorem triPairLtQ_def (a b : Bool × ℚ) :
    triPairLtQ a b = ((a.1 = false ∧ b.1 = true) ∨ (a.1 = b.1 ∧ a.2 < b.2)) :=
  rfl

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 2. General 7-point discrete measure on `{-3, -2, -1, 0, 1, 2, 3}` -/

/-- Real support coordinate `i - 3` in `{-3, -2, -1, 0, 1, 2, 3}` for `i : Fin 7`. -/
def sevenPointX (i : Fin 7) : ℝ :=
  (i : ℝ) - 3

/-- Definitional equation for `sevenPointX`. -/
theorem sevenPointX_def (i : Fin 7) : sevenPointX i = (i : ℝ) - 3 :=
  rfl

@[simp, grind =]
theorem ratCast_sevenPointXQ (i : Fin 7) : (sevenPointXQ i : ℝ) = sevenPointX i := by
  simp [sevenPointXQ_def, sevenPointX_def]

/-- Strict monotonicity of `sevenPointX`. -/
theorem strictMono_sevenPointX : StrictMono sevenPointX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sevenPointX_def] <;> norm_num

/-- Every `sevenPointX i` lies in `[-3, 3]`. -/
theorem sevenPointX_mem_Icc (i : Fin 7) : sevenPointX i ∈ Set.Icc (-3) 3 := by
  fin_cases i <;> simp [sevenPointX_def] <;> norm_num

/-- Discrete measure supported on `{toPlane (-3), ..., toPlane 3}` with rational weights `w`. -/
def sevenPointMeasure (w : Fin 7 → ℚ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun i : Fin 7 ↦ ENNReal.ofReal (w i : ℝ) • Measure.dirac (toPlane (sevenPointX i))

/-- Definitional equation for `sevenPointMeasure`. -/
theorem sevenPointMeasure_def (w : Fin 7 → ℚ) :
    sevenPointMeasure w =
      Measure.sum fun i : Fin 7 ↦
        ENNReal.ofReal (w i : ℝ) • Measure.dirac (toPlane (sevenPointX i)) :=
  rfl

/-- For positive rational weights summing to `1`, `sevenPointMeasure w` is a probability
measure. -/
theorem isProbabilityMeasure_sevenPointMeasure (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (sevenPointMeasure w) := by
  refine ⟨?_⟩
  rw [sevenPointMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Rat.cast_nonneg.2 (hw_pos i).le]
  norm_cast
  simp [hw_sum]

/-- Integration against `sevenPointMeasure w` reduces to the weighted 7-point finite sum. -/
theorem integral_sevenPointMeasure (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂(sevenPointMeasure w) =
      ∑ i : Fin 7, (w i : ℝ) * f (toPlane (sevenPointX i)) := by
  rw [sevenPointMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.2 (hw_pos i).le), smul_eq_mul]

/-- The complement of the finite support `{toPlane (-3), ..., toPlane 3}` has
`sevenPointMeasure w`-measure zero. -/
theorem sevenPointMeasure_compl_support_eq_zero (w : Fin 7 → ℚ) :
    sevenPointMeasure w
      ((Finset.univ.image (fun i : Fin 7 ↦ toPlane (sevenPointX i)) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 := by
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.image (fun i : Fin 7 ↦ toPlane (sevenPointX i))
  rw [sevenPointMeasure_def, Measure.sum_apply _ S.finite_toSet.measurableSet.compl, tsum_fintype]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : toPlane (sevenPointX i) ∉ (S : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by simp [S]
  rw [smul_apply, Measure.dirac_apply' _ S.finite_toSet.measurableSet.compl,
    Set.indicator_of_notMem hnot, smul_zero]

/-- The complement of the horizontal axis `Set.range toPlane` has `sevenPointMeasure w`-measure
zero. -/
theorem sevenPointMeasure_compl_toPlane_eq_zero (w : Fin 7 → ℚ) :
    sevenPointMeasure w (Set.range toPlane)ᶜ = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (sevenPointMeasure_compl_support_eq_zero w)
  simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists] at hx ⊢
  rintro i rfl
  exact hx ⟨sevenPointX i, rfl⟩

/-- Exact formula for `distortionError (sevenPointMeasure w) β` on any finite codebook `β`. -/
theorem distortionError_sevenPointMeasure (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    distortionError (sevenPointMeasure w) (β : Set (EuclideanSpace ℝ (Fin 2))) =
      ∑ i : Fin 7,
        (w i : ℝ) *
          pointSqDistToSet (toPlane (sevenPointX i)) (β : Set (EuclideanSpace ℝ (Fin 2))) :=
  integral_sevenPointMeasure w hw_pos _

/-- Any generator whose open Voronoi cell avoids all 7 support points has `sevenPointMeasure`
zero. -/
theorem openVoronoiCell_empty_support_measure_zero (w : Fin 7 → ℚ)
    {β : Set (EuclideanSpace ℝ (Fin 2))} {b : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i : Fin 7, toPlane (sevenPointX i) ∉ Metric.openVoronoiCell β b) :
    sevenPointMeasure w (Metric.openVoronoiCell β b) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (sevenPointMeasure_compl_support_eq_zero w)
  simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists]
  rintro i rfl
  exact h i hx

/-- No constrained optimal `n`-point set exists for `sevenPointMeasure w` when `n ≥ 8`. -/
theorem not_exists_isConstrainedOptimalSet_sevenPointMeasure_ge8 (w : Fin 7 → ℚ)
    (R : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 8 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet (sevenPointMeasure w) R n β := by
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.image (fun i : Fin 7 ↦ toPlane (sevenPointX i))
  have hcard : S.card < n :=
    (Finset.card_image_le.trans_eq (Finset.card_fin 7)).trans_lt (by omega)
  exact not_exists_isConstrainedOptimalSet_of_finite_support
    (sevenPointMeasure_compl_support_eq_zero w) hcard

/-! ### 3. Semicircular arc constraint `semicircleSet 0 3` -/

/-- Exact singleton distortion error on `semicircleSet 0 3` for `sevenPointMeasure w`. -/
theorem distortionError_sevenPointMeasure_semicircle_singleton (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ semicircleSet 0 3) :
    distortionError (sevenPointMeasure w) ({b} : Finset (EuclideanSpace ℝ (Fin 2))) =
      (moment2Q w : ℝ) + 9 - 2 * (moment1Q w : ℝ) * b.ofLp 0 := by
  rw [distortionError_sevenPointMeasure w hw_pos {b}]
  have hterm : ∀ i : Fin 7,
      (w i : ℝ) * pointSqDistToSet (toPlane (sevenPointX i))
        (({b} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      (w i : ℝ) * (sevenPointX i) ^ 2 + 9 * (w i : ℝ) -
        2 * b.ofLp 0 * ((w i : ℝ) * sevenPointX i) := by
    intro i
    rw [pointSqDistToSet_finset_eq_inf' _ (Finset.singleton_nonempty b), Finset.inf'_singleton,
      ← sqDistReal_def, sqDistReal_mem_semicircleSet hb]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsumR : ∑ i : Fin 7, (w i : ℝ) = 1 := by exact_mod_cast hw_sum
  have hm1 : ∑ i : Fin 7, (w i : ℝ) * sevenPointX i = (moment1Q w : ℝ) := by
    simp [moment1Q_def]
  have hm2 : ∑ i : Fin 7, (w i : ℝ) * (sevenPointX i) ^ 2 = (moment2Q w : ℝ) := by
    simp [moment2Q_def]
  rw [hsumR, hm1, hm2]
  ring

private theorem sum_semicircle_pair_eq (w : Fin 7 → ℚ) (hw_sum : ∑ i, w i = 1)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb₁ : b₁ ∈ semicircleSet 0 3)
    (hb₂ : b₂ ∈ semicircleSet 0 3) (hle : b₁.ofLp 0 ≤ b₂.ofLp 0) :
    ∑ i : Fin 7, (w i : ℝ) * min (sqDistReal (sevenPointX i) b₁) (sqDistReal (sevenPointX i) b₂) =
      (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) +
        2 * (3 - b₂.ofLp 0) * (posMomentQ w : ℝ) + 2 * (b₁.ofLp 0 + 3) * (negMomentQ w : ℝ) := by
  have hsumR : ∑ i : Fin 7, (w i : ℝ) = 1 := by exact_mod_cast hw_sum
  have hm2 : ∑ i : Fin 7, (w i : ℝ) * (sevenPointX i) ^ 2 = (moment2Q w : ℝ) := by
    simp [moment2Q_def]
  have hposR : (posMomentQ w : ℝ) =
      ∑ i : Fin 7, if (0 : ℚ) < sevenPointXQ i then (w i : ℝ) * sevenPointX i else 0 := by
    rw [posMomentQ_def, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hnegR : (negMomentQ w : ℝ) =
      ∑ i : Fin 7, if sevenPointXQ i < (0 : ℚ) then (w i : ℝ) * (-sevenPointX i) else 0 := by
    rw [negMomentQ_def, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have h9 : (9 : ℝ) = ∑ i : Fin 7, 9 * (w i : ℝ) := by
    rw [← Finset.mul_sum, hsumR, mul_one]
  rw [← hm2, h9, hposR, hnegR]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sqDistReal_mem_semicircleSet hb₁, sqDistReal_mem_semicircleSet hb₂]
  rcases le_total (sevenPointX i) 0 with hxn | hxp
  · have hmin : min ((sevenPointX i - 0) ^ 2 + 3 ^ 2 - 2 * (b₁.ofLp 0 - 0) * (sevenPointX i - 0))
        ((sevenPointX i - 0) ^ 2 + 3 ^ 2 - 2 * (b₂.ofLp 0 - 0) * (sevenPointX i - 0)) =
        sevenPointX i ^ 2 + 9 - 2 * b₁.ofLp 0 * sevenPointX i := by
      rw [min_eq_left (by nlinarith)]; ring
    rw [hmin]
    fin_cases i <;> simp [sevenPointX_def, sevenPointXQ_def] at hxn ⊢ <;> norm_num at * <;> ring
  · have hmin : min ((sevenPointX i - 0) ^ 2 + 3 ^ 2 - 2 * (b₁.ofLp 0 - 0) * (sevenPointX i - 0))
        ((sevenPointX i - 0) ^ 2 + 3 ^ 2 - 2 * (b₂.ofLp 0 - 0) * (sevenPointX i - 0)) =
        sevenPointX i ^ 2 + 9 - 2 * b₂.ofLp 0 * sevenPointX i := by
      rw [min_eq_right (by nlinarith)]; ring
    rw [hmin]
    fin_cases i <;> simp [sevenPointX_def, sevenPointXQ_def] at hxp ⊢ <;> norm_num at * <;> ring

private theorem mem_semicircleSet_coord_bounds {b : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ semicircleSet 0 3) : -3 ≤ b.ofLp 0 ∧ b.ofLp 0 ≤ 3 :=
  ⟨by nlinarith [hb.1, sq_nonneg (b.ofLp 1), sq_nonneg (b.ofLp 0 + 3)],
   by nlinarith [hb.1, sq_nonneg (b.ofLp 1), sq_nonneg (b.ofLp 0 - 3)]⟩

/-- Second constrained quantization error on `semicircleSet 0 3` for `sevenPointMeasure w`. -/
theorem constrainedQuantizationError_sevenPointMeasure_semicircle_two (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hpos : 0 < posMomentQ w) (hneg : 0 < negMomentQ w) :
    constrainedQuantizationError (sevenPointMeasure w) (semicircleSet 0 3) 2 =
      (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) := by
  let a₀ := mkPlane (-3) 0
  let c₀ := mkPlane 3 0
  have ha₀ : a₀ ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp [a₀]
  have hc₀ : c₀ ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp [c₀]
  have hsub₀ : (({a₀, c₀} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ semicircleSet 0 3 := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> assumption
  have hupper : constrainedQuantizationError (sevenPointMeasure w) (semicircleSet 0 3) 2 ≤
      (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) := by
    refine (constrainedQuantizationError_le (μ := sevenPointMeasure w) hsub₀
      (Finset.card_pos.2 ⟨a₀, Finset.mem_insert_self _ _⟩) Finset.card_le_two).trans_eq ?_
    rw [distortionError_sevenPointMeasure w hw_pos {a₀, c₀}]
    have hpt : ∀ x : ℝ, pointSqDistToSet (toPlane x)
        (({a₀, c₀} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        min (sqDistReal x a₀) (sqDistReal x c₀) := fun x ↦ by
      rw [pointSqDistToSet_finset_eq_inf' _ ⟨a₀, Finset.mem_insert_self _ _⟩]
      simp [sqDistReal_def]
    simp_rw [hpt]
    rw [sum_semicircle_pair_eq w hw_sum ha₀ hc₀ (by simp [a₀, c₀])]
    simp only [a₀, c₀, mkPlane_ofLp_zero]
    ring
  have hlower : (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) ≤
      constrainedQuantizationError (sevenPointMeasure w) (semicircleSet 0 3) 2 := by
    refine le_constrainedQuantizationError ⟨a₀, ha₀⟩ (by norm_num) fun β hsub h1 _ ↦ ?_
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨bMin, hbMin, bMax, hbMax, hpt⟩ := pointSqDistToSet_semicircleSet_eq_min hβ hsub
    rw [distortionError_sevenPointMeasure w hw_pos β]
    simp_rw [hpt]
    have hposR : (0 : ℝ) < posMomentQ w := by exact_mod_cast hpos
    have hnegR : (0 : ℝ) < negMomentQ w := by exact_mod_cast hneg
    rcases le_total (bMin.ofLp 0) (bMax.ofLp 0) with hord | hord
    · rw [sum_semicircle_pair_eq w hw_sum (hsub hbMin) (hsub hbMax) hord]
      have hbd1 := mem_semicircleSet_coord_bounds (hsub hbMin)
      have hbd2 := mem_semicircleSet_coord_bounds (hsub hbMax)
      nlinarith
    · simp_rw [min_comm (sqDistReal _ bMin) (sqDistReal _ bMax)]
      rw [sum_semicircle_pair_eq w hw_sum (hsub hbMax) (hsub hbMin) hord]
      have hbd1 := mem_semicircleSet_coord_bounds (hsub hbMin)
      have hbd2 := mem_semicircleSet_coord_bounds (hsub hbMax)
      nlinarith
  exact le_antisymm hupper hlower

/-- Characterization of the unique 2-point constrained optimal set `{(-3, 0), (3, 0)}` on
`semicircleSet 0 3` for `sevenPointMeasure w`. -/
theorem isConstrainedOptimalSet_sevenPointMeasure_semicircle_two (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hpos : 0 < posMomentQ w) (hneg : 0 < negMomentQ w)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet (sevenPointMeasure w) (semicircleSet 0 3) 2 β ↔
      β = {mkPlane (-3) 0, mkPlane 3 0} := by
  set a₀ := mkPlane (-3) 0
  set c₀ := mkPlane 3 0
  have ha₀ : a₀ ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp [a₀]
  have hc₀ : c₀ ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp [c₀]
  have hq2 := constrainedQuantizationError_sevenPointMeasure_semicircle_two
    w hw_pos hw_sum hpos hneg
  have hposR : (0 : ℝ) < posMomentQ w := by exact_mod_cast hpos
  have hnegR : (0 : ℝ) < negMomentQ w := by exact_mod_cast hneg
  constructor
  · rintro ⟨hsub, _, hcard, hdist, _⟩
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨bMin, hbMin, bMax, hbMax, hpt⟩ := pointSqDistToSet_semicircleSet_eq_min hβ hsub
    rw [distortionError_sevenPointMeasure w hw_pos β] at hdist
    simp_rw [hpt] at hdist
    have hboth : a₀ ∈ β ∧ c₀ ∈ β := by
      rcases le_total (bMin.ofLp 0) (bMax.ofLp 0) with hord | hord
      · rw [sum_semicircle_pair_eq w hw_sum (hsub hbMin) (hsub hbMax) hord, hq2] at hdist
        have hbd1 := mem_semicircleSet_coord_bounds (hsub hbMin)
        have hbd2 := mem_semicircleSet_coord_bounds (hsub hbMax)
        have h1 : 0 ≤ 2 * (3 - bMax.ofLp 0) * (posMomentQ w : ℝ) := by nlinarith
        have h2 : 0 ≤ 2 * (bMin.ofLp 0 + 3) * (negMomentQ w : ℝ) := by nlinarith
        have hx1 : bMin.ofLp 0 = -3 := by nlinarith
        have hx2 : bMax.ofLp 0 = 3 := by nlinarith
        exact ⟨mem_semicircleSet_inj_ofLp_zero (hsub hbMin) ha₀ (by simpa [a₀]) ▸ hbMin,
          mem_semicircleSet_inj_ofLp_zero (hsub hbMax) hc₀ (by simpa [c₀]) ▸ hbMax⟩
      · simp_rw [min_comm (sqDistReal _ bMin) (sqDistReal _ bMax)] at hdist
        rw [sum_semicircle_pair_eq w hw_sum (hsub hbMax) (hsub hbMin) hord, hq2] at hdist
        have hbd1 := mem_semicircleSet_coord_bounds (hsub hbMin)
        have hbd2 := mem_semicircleSet_coord_bounds (hsub hbMax)
        have h1 : 0 ≤ 2 * (3 - bMin.ofLp 0) * (posMomentQ w : ℝ) := by nlinarith
        have h2 : 0 ≤ 2 * (bMax.ofLp 0 + 3) * (negMomentQ w : ℝ) := by nlinarith
        have hx1 : bMax.ofLp 0 = -3 := by nlinarith
        have hx2 : bMin.ofLp 0 = 3 := by nlinarith
        exact ⟨mem_semicircleSet_inj_ofLp_zero (hsub hbMax) ha₀ (by simpa [a₀]) ▸ hbMax,
          mem_semicircleSet_inj_ofLp_zero (hsub hbMin) hc₀ (by simpa [c₀]) ▸ hbMin⟩
    have hsub_pair : ({a₀, c₀} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ β := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    have hne : a₀ ≠ c₀ := by
      intro h
      have h0 : a₀.ofLp 0 = c₀.ofLp 0 := congrArg (fun u ↦ u.ofLp 0) h
      simp [a₀, c₀] at h0
      norm_num at h0
    have hcard_pair := Finset.card_pair hne
    exact (Finset.eq_of_subset_of_card_le hsub_pair (by omega)).symm
  · rintro rfl
    have hsub₀ : (({a₀, c₀} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ semicircleSet 0 3 := by
      intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> assumption
    have hq1_lt : constrainedQuantizationError (sevenPointMeasure w) (semicircleSet 0 3) 2 <
        constrainedQuantizationError (sevenPointMeasure w) (semicircleSet 0 3) 1 := by
      have hm1_eq : (moment1Q w : ℝ) = (posMomentQ w : ℝ) - (negMomentQ w : ℝ) := by
        exact_mod_cast moment1Q_eq_posMomentQ_sub_negMomentQ w
      have hmin_pos : 0 < min (posMomentQ w : ℝ) (negMomentQ w : ℝ) := lt_min hposR hnegR
      have hlt_bound : (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) <
          (moment2Q w : ℝ) + 9 - 6 * (posMomentQ w : ℝ) - 6 * (negMomentQ w : ℝ) +
            2 * min (posMomentQ w : ℝ) (negMomentQ w : ℝ) := by linarith
      refine lt_of_lt_of_le (hq2 ▸ hlt_bound)
        (le_constrainedQuantizationError ⟨a₀, ha₀⟩ le_rfl fun γ hγ h1 hle1 ↦ ?_)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (by omega : γ.card = 1)
      have hb : b ∈ semicircleSet 0 3 := hγ (Finset.mem_singleton_self b)
      rw [distortionError_sevenPointMeasure_semicircle_singleton w hw_pos hw_sum hb, hm1_eq]
      have hbd := mem_semicircleSet_coord_bounds hb
      have hmin1 : min (posMomentQ w : ℝ) (negMomentQ w : ℝ) ≤ (posMomentQ w : ℝ) :=
        min_le_left _ _
      have hmin2 : min (posMomentQ w : ℝ) (negMomentQ w : ℝ) ≤ (negMomentQ w : ℝ) :=
        min_le_right _ _
      nlinarith
    refine isConstrainedOptimalSet_of_lt_prev (by norm_num) hq1_lt hsub₀
      (Finset.card_pos.2 ⟨a₀, Finset.mem_insert_self _ _⟩) Finset.card_le_two ?_
    rw [hq2, distortionError_sevenPointMeasure w hw_pos {a₀, c₀}]
    have hpt : ∀ x : ℝ, pointSqDistToSet (toPlane x)
        (({a₀, c₀} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        min (sqDistReal x a₀) (sqDistReal x c₀) := fun x ↦ by
      rw [pointSqDistToSet_finset_eq_inf' _ ⟨a₀, Finset.mem_insert_self _ _⟩]
      simp [sqDistReal_def]
    have hsum_pt : (∑ i : Fin 7, (w i : ℝ) * pointSqDistToSet (toPlane (sevenPointX i))
        (({a₀, c₀} : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) =
        ∑ i : Fin 7, (w i : ℝ) * min (sqDistReal (sevenPointX i) a₀)
          (sqDistReal (sevenPointX i) c₀) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hpt (sevenPointX i)]
    rw [hsum_pt, sum_semicircle_pair_eq w hw_sum ha₀ hc₀ (by simp [a₀, c₀])]
    simp only [a₀, c₀, mkPlane_ofLp_zero]
    ring

/-- Non-existence of constrained optimal `n`-point sets on `semicircleSet 0 3` for `n ≥ 3`. -/
theorem not_exists_isConstrainedOptimalSet_sevenPointMeasure_semicircle_ge3 (w : Fin 7 → ℚ)
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet (sevenPointMeasure w) (semicircleSet 0 3) n β :=
  not_exists_isConstrainedOptimalSet_semicircleSet
    (sevenPointMeasure_compl_toPlane_eq_zero w) 0 3 hn

end

end Papers.arxiv_2507_07923
