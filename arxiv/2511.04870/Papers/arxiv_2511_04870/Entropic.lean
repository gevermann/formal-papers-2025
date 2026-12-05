/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04870.Characterization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Entropic Distance, Case-1 Counterexamples, and Axis-Separated Repairs

Formalization of Section 3, Example 3 (`\label{bsp::entropic}`, `\label{eqn::I}`,
`\label{eqn::II}`, `\label{eqn::k=1}`, lines 703--776) of `arXiv:2511.04870`, together with the
three counterexamples exposing flaws in the source's claimed `t < x / 2` ball inclusions
and global volume regularity on `ℝ^k_{>0}`, and the sharp repairs on `0 < t ≤ x / 16` and
axis-separated domains `TruncPosVec k a`.

## Main declarations

- `Papers.«arxiv-2511.04870».PosVec`, `Papers.«arxiv-2511.04870».posMeasure`,
  `Papers.«arxiv-2511.04870».TruncPosVec`, `Papers.«arxiv-2511.04870».truncPosMeasure`:
  carriers and Lebesgue subspace measures for `ℝ^k_{>0}` and `[a, ∞)^k`.
- `Papers.«arxiv-2511.04870».entropic1D`, `Papers.«arxiv-2511.04870».entropicDist`,
  `Papers.«arxiv-2511.04870».entropicDistTrunc`, `Papers.«arxiv-2511.04870».entropicDelta`:
  entropic distance functions and asymptotic volume ratio.
- `Papers.«arxiv-2511.04870».entropic1D_Ioo_subset_ball`,
  `Papers.«arxiv-2511.04870».entropic1D_ball_subset_Ioo`,
  `Papers.«arxiv-2511.04870».entropic1D_ball_volume_bounds`,
  `Papers.«arxiv-2511.04870».entropicDist_hBallVolume_ge`,
  `Papers.«arxiv-2511.04870».entropicDist_hBallVolume_le`: sharp 1D and `k`-dimensional ball
  inclusion and volume bounds for `0 < t ≤ x_i / 16`.
- `Papers.«arxiv-2511.04870».entropic1D_claimed_lower_inclusion_false`,
  `Papers.«arxiv-2511.04870».entropic1D_claimed_upper_inclusion_false`,
  `Papers.«arxiv-2511.04870».entropicDist_not_isVolumeRegular`: counterexamples to the
  source's `t < x / 2` inclusions (`\label{eqn::k=1}`) and global `IsVolumeRegular` on `ℝ^k_{>0}`.
- `Papers.«arxiv-2511.04870».isVolumeRegular_entropicDist_trunc`,
  `Papers.«arxiv-2511.04870».ae_isHLebesgueDiffAt_entropicDist_trunc`,
  `Papers.«arxiv-2511.04870».entropic_trunc_characterization`: repairs on `TruncPosVec k a`
  (`0 < a`, `1 ≤ k`).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - Section 3, Example 3 (`\label{bsp::entropic}`, `\label{eqn::I}`, `\label{eqn::II}`,
    `\label{eqn::k=1}`, lines 703--776).

## Formalization notes

Two mathematical discrepancies in Example 3 (`\label{bsp::entropic}`):
1. The claimed 1D inclusions `(x - √((11/6) x t), x + √((11/6) x t)) ⊆ B_t(x) ⊆ ...` for
   `t < x / 2` (`\label{eqn::k=1}`) both fail (`entropic1D_claimed_lower_inclusion_false`,
   `entropic1D_claimed_upper_inclusion_false`); they hold for `0 < t ≤ x / 16` with `6 / 11`.
2. Global `IsVolumeRegular` fails on `ℝ^k_{>0}` because `Φ(x, t)` does not vanish uniformly near
   the coordinate axes (`entropicDist_not_isVolumeRegular`); it holds on `TruncPosVec k a` for
   every `a > 0` (`isVolumeRegular_entropicDist_trunc`, `entropic_trunc_characterization`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section EntropicCarriers

/-- Positive orthant `ℝ^k_{>0}` as a subtype of `Fin k → ℝ` (Section 3, Example 3). -/
@[expose] def PosVec (k : ℕ) : Type := {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i}

instance (k : ℕ) : MeasurableSpace (PosVec k) := Subtype.instMeasurableSpace

private lemma measurableSet_posVec (k : ℕ) :
    MeasurableSet {x : Fin k → ℝ | ∀ i : Fin k, 0 < x i} := by
  have hpi : {x : Fin k → ℝ | ∀ i : Fin k, 0 < x i} = Set.univ.pi (fun _ ↦ Ioi (0 : ℝ)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]
  exact hpi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- The subtype inclusion `PosVec k → (Fin k → ℝ)` is a measurable embedding. -/
theorem posVec_measurableEmbedding (k : ℕ) :
    MeasurableEmbedding (Subtype.val : PosVec k → Fin k → ℝ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_posVec k)

/-- Restricted Lebesgue measure on `PosVec k`. -/
@[expose] noncomputable def posMeasure (k : ℕ) : Measure (PosVec k) :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `posMeasure`. -/
theorem posMeasure_def (k : ℕ) :
    posMeasure k = Measure.comap (Subtype.val : PosVec k → Fin k → ℝ) volume := rfl

/-- Evaluation of `posMeasure` via `Subtype.val` image volume. -/
@[simp, grind =]
theorem posMeasure_apply (k : ℕ) (S : Set (PosVec k)) :
    posMeasure k S = volume (Subtype.val '' S) :=
  (posVec_measurableEmbedding k).comap_apply volume S

instance (k : ℕ) : SigmaFinite (posMeasure k) := by
  rw [sigmaFinite_iff]
  refine ⟨⟨fun n ↦ {x : PosVec k | x.1 ∈ Metric.ball (0 : Fin k → ℝ) n},
    fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩
  · rw [posMeasure_apply]
    have hsub : Subtype.val '' {x : PosVec k | x.1 ∈ Metric.ball (0 : Fin k → ℝ) n} ⊆
        Metric.ball (0 : Fin k → ℝ) n := by rintro _ ⟨(x : PosVec k), hx, rfl⟩; exact hx
    exact lt_of_le_of_lt (measure_mono hsub) Metric.isBounded_ball.measure_lt_top
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp ((Metric.iUnion_ball_nat (0 : Fin k → ℝ)).symm ▸ Set.mem_univ x.1)

/-- Axis-separated positive orthant `[a, ∞)^k` as a subtype of `Fin k → ℝ`. -/
@[expose] def TruncPosVec (k : ℕ) (a : ℝ) : Type := {x : Fin k → ℝ // ∀ i : Fin k, a ≤ x i}

instance (k : ℕ) (a : ℝ) : MeasurableSpace (TruncPosVec k a) := Subtype.instMeasurableSpace

private lemma measurableSet_truncPosVec (k : ℕ) (a : ℝ) :
    MeasurableSet {x : Fin k → ℝ | ∀ i : Fin k, a ≤ x i} := by
  have hpi : {x : Fin k → ℝ | ∀ i : Fin k, a ≤ x i} = Set.univ.pi (fun _ ↦ Ici a) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]
  exact hpi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

/-- The subtype inclusion `TruncPosVec k a → (Fin k → ℝ)` is a measurable embedding. -/
theorem truncPosVec_measurableEmbedding (k : ℕ) (a : ℝ) :
    MeasurableEmbedding (Subtype.val : TruncPosVec k a → Fin k → ℝ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_truncPosVec k a)

/-- Restricted Lebesgue measure on `TruncPosVec k a`. -/
@[expose] noncomputable def truncPosMeasure (k : ℕ) (a : ℝ) : Measure (TruncPosVec k a) :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `truncPosMeasure`. -/
theorem truncPosMeasure_def (k : ℕ) (a : ℝ) :
    truncPosMeasure k a = Measure.comap (Subtype.val : TruncPosVec k a → Fin k → ℝ) volume := rfl

/-- Evaluation of `truncPosMeasure` via `Subtype.val` image volume. -/
@[simp, grind =]
theorem truncPosMeasure_apply (k : ℕ) (a : ℝ) (S : Set (TruncPosVec k a)) :
    truncPosMeasure k a S = volume (Subtype.val '' S) :=
  (truncPosVec_measurableEmbedding k a).comap_apply volume S

instance (k : ℕ) (a : ℝ) : SigmaFinite (truncPosMeasure k a) := by
  rw [sigmaFinite_iff]
  refine ⟨⟨fun n ↦ {x : TruncPosVec k a | x.1 ∈ Metric.ball (0 : Fin k → ℝ) n},
    fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩
  · rw [truncPosMeasure_apply]
    have hsub : Subtype.val '' {x : TruncPosVec k a | x.1 ∈ Metric.ball (0 : Fin k → ℝ) n} ⊆
        Metric.ball (0 : Fin k → ℝ) n := by
      rintro _ ⟨(x : TruncPosVec k a), hx, rfl⟩; exact hx
    exact lt_of_le_of_lt (measure_mono hsub) Metric.isBounded_ball.measure_lt_top
  · ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp ((Metric.iUnion_ball_nat (0 : Fin k → ℝ)).symm ▸ Set.mem_univ x.1)

/-- One-dimensional entropic distance `|x * log (x / y) - x + y|` (Section 3, Example 3). -/
@[expose] noncomputable def entropic1D (x y : ℝ) : ℝ := |x * Real.log (x / y) - x + y|

/-- Definitional unfolding of `entropic1D`. -/
theorem entropic1D_def : entropic1D = fun x y ↦ |x * Real.log (x / y) - x + y| := rfl

/-- Evaluation of `entropic1D`. -/
@[simp, grind =]
theorem entropic1D_apply (x y : ℝ) : entropic1D x y = |x * Real.log (x / y) - x + y| := rfl

/-- Multivariate entropic distance on `PosVec k` (Section 3, Example 3,
`\label{bsp::entropic}`). -/
@[expose] noncomputable def entropicDist (k : ℕ) (x y : PosVec k) : ℝ :=
  ∑ i : Fin k, entropic1D (x.1 i) (y.1 i)

/-- Definitional unfolding of `entropicDist`. -/
theorem entropicDist_def (k : ℕ) :
    entropicDist k = fun x y ↦ ∑ i : Fin k, entropic1D (x.1 i) (y.1 i) := rfl

/-- Evaluation of `entropicDist`. -/
@[simp, grind =]
theorem entropicDist_apply (k : ℕ) (x y : PosVec k) :
    entropicDist k x y = ∑ i : Fin k, entropic1D (x.1 i) (y.1 i) := rfl

/-- Multivariate entropic distance restricted to `TruncPosVec k a`. -/
@[expose] noncomputable def entropicDistTrunc (k : ℕ) (a : ℝ) (x y : TruncPosVec k a) : ℝ :=
  ∑ i : Fin k, entropic1D (x.1 i) (y.1 i)

/-- Definitional unfolding of `entropicDistTrunc`. -/
theorem entropicDistTrunc_def (k : ℕ) (a : ℝ) :
    entropicDistTrunc k a = fun x y ↦ ∑ i : Fin k, entropic1D (x.1 i) (y.1 i) := rfl

/-- Evaluation of `entropicDistTrunc`. -/
@[simp, grind =]
theorem entropicDistTrunc_apply (k : ℕ) (a : ℝ) (x y : TruncPosVec k a) :
    entropicDistTrunc k a x y = ∑ i : Fin k, entropic1D (x.1 i) (y.1 i) := rfl

/-- Asymptotic volume ratio `δ(x, y) = ∏ i, √(x_i / y_i)` for the entropic distance. -/
@[expose] noncomputable def entropicDelta (k : ℕ) (x y : PosVec k) : ℝ :=
  ∏ i : Fin k, Real.sqrt (x.1 i / y.1 i)

/-- Definitional unfolding of `entropicDelta`. -/
theorem entropicDelta_def (k : ℕ) :
    entropicDelta k = fun x y ↦ ∏ i : Fin k, Real.sqrt (x.1 i / y.1 i) := rfl

/-- Evaluation of `entropicDelta`. -/
@[simp, grind =]
theorem entropicDelta_apply (k : ℕ) (x y : PosVec k) :
    entropicDelta k x y = ∏ i : Fin k, Real.sqrt (x.1 i / y.1 i) := rfl

private lemma entropicKernel_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  have hmul : x * Real.log (y / x) ≤ x * (y / x - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', ← neg_sub (Real.log x) (Real.log y),
    ← Real.log_div hx.ne' hy.ne', mul_neg, show x * (y / x - 1) = y - x by field_simp [hx.ne']]
    at hmul
  linarith

/-- For `x, y > 0`, `entropic1D x y = x * log (x / y) - x + y` without absolute value. -/
theorem entropic1D_eq_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropic1D x y = x * Real.log (x / y) - x + y := by
  rw [entropic1D_apply, abs_of_nonneg (entropicKernel_nonneg hx hy)]

/-- Nonnegativity of `entropic1D`. -/
theorem entropic1D_nonneg (x y : ℝ) : 0 ≤ entropic1D x y := by
  rw [entropic1D_apply]; exact abs_nonneg _

/-- Identity of indiscernibles for `entropic1D` on positive reals. -/
theorem entropic1D_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropic1D x y = 0 ↔ x = y := by
  rw [entropic1D_eq_of_pos hx hy]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [div_self hx.ne']⟩
  by_contra hne
  have hne1 : y / x ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hx.ne').mp hd).symm
  have hmul : x * Real.log (y / x) < x * (y / x - 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hy hx) hne1) hx
  rw [Real.log_div hy.ne' hx.ne', ← neg_sub (Real.log x) (Real.log y),
    ← Real.log_div hx.ne' hy.ne', mul_neg, show x * (y / x - 1) = y - x by field_simp [hx.ne']]
    at hmul
  linarith

/-- Generalized distance property for `entropicDist k` on `PosVec k`. -/
theorem entropicDist_isGenDist (k : ℕ) : IsGenDist (entropicDist k) := by
  refine ⟨fun x y ↦ Finset.sum_nonneg fun i _ ↦ entropic1D_nonneg _ _, fun x y ↦ ?_⟩
  rw [entropicDist_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ entropic1D_nonneg _ _]
  exact ⟨fun h ↦ Subtype.ext (funext fun i ↦
      (entropic1D_eq_zero_iff (x.2 i) (y.2 i)).mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [h]; exact (entropic1D_eq_zero_iff (y.2 i) (y.2 i)).mpr rfl⟩

private lemma measurable_entropic1D : Measurable (Function.uncurry entropic1D) := by
  have heq : Function.uncurry entropic1D =
      fun p : ℝ × ℝ ↦ |p.1 * Real.log (p.1 / p.2) - p.1 + p.2| := by
    ext ⟨x, y⟩; simp [entropic1D_apply]
  rw [heq]
  exact continuous_abs.measurable.comp (((measurable_fst.mul (Real.measurable_log.comp
    (measurable_fst.div measurable_snd))).sub measurable_fst).add measurable_snd)

/-- Joint measurability of `entropicDist k` on `PosVec k × PosVec k`. -/
theorem measurable_entropicDist (k : ℕ) : Measurable (Function.uncurry (entropicDist k)) := by
  have heq : Function.uncurry (entropicDist k) =
      fun p : PosVec k × PosVec k ↦ ∑ i : Fin k, entropic1D (p.1.1 i) (p.2.1 i) := by
    ext ⟨x, y⟩; simp [entropicDist_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  change Measurable (Function.uncurry entropic1D ∘
    fun p : PosVec k × PosVec k ↦ (p.1.1 i, p.2.1 i))
  exact measurable_entropic1D.comp
    (((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)))

/-- `entropicDistTrunc k a` is a generalized distance on `TruncPosVec k a` whenever `0 < a`. -/
theorem entropicDistTrunc_isGenDist (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IsGenDist (entropicDistTrunc k a) := by
  refine ⟨fun x y ↦ Finset.sum_nonneg fun i _ ↦ entropic1D_nonneg _ _, fun x y ↦ ?_⟩
  rw [entropicDistTrunc_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ entropic1D_nonneg _ _]
  exact ⟨fun h ↦ Subtype.ext (funext fun i ↦
      (entropic1D_eq_zero_iff (lt_of_lt_of_le ha (x.2 i)) (lt_of_lt_of_le ha (y.2 i))).mp
        (h i (Finset.mem_univ i))),
    fun h i _ ↦ by
      rw [h]
      exact (entropic1D_eq_zero_iff (lt_of_lt_of_le ha (y.2 i))
        (lt_of_lt_of_le ha (y.2 i))).mpr rfl⟩

/-- Joint measurability of `entropicDistTrunc k a` on `TruncPosVec k a × TruncPosVec k a`. -/
theorem measurable_entropicDistTrunc (k : ℕ) (a : ℝ) :
    Measurable (Function.uncurry (entropicDistTrunc k a)) := by
  have heq : Function.uncurry (entropicDistTrunc k a) =
      fun p : TruncPosVec k a × TruncPosVec k a ↦
        ∑ i : Fin k, entropic1D (p.1.1 i) (p.2.1 i) := by
    ext ⟨x, y⟩; simp [entropicDistTrunc_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  change Measurable (Function.uncurry entropic1D ∘
    fun p : TruncPosVec k a × TruncPosVec k a ↦ (p.1.1 i, p.2.1 i))
  exact measurable_entropic1D.comp
    (((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)))

end EntropicCarriers

section EntropicVolumeBounds

private lemma hasDerivAt_entropicKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ x * Real.log (x / u) - x + u) (1 - x / y) y := by
  have heq : (fun u : ℝ ↦ x * Real.log x - x * Real.log u - x + u) =ᶠ[𝓝 y]
      fun u ↦ x * Real.log (x / u) - x + u := by
    filter_upwards [lt_mem_nhds hy] with u hu
    rw [Real.log_div hx.ne' hu.ne', mul_sub]
  have hder : HasDerivAt (fun u : ℝ ↦ x * Real.log x - x * Real.log u - x + u)
      (0 - x * y⁻¹ - 0 + 1) y :=
    (((hasDerivAt_const y (x * Real.log x)).sub
      ((Real.hasDerivAt_log hy.ne').const_mul x)).sub (hasDerivAt_const y x)).add
      (hasDerivAt_id y)
  exact (hder.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

private lemma hasDerivAt_entropicLowerDiff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ x * Real.log (x / u) - x + u - (1 / (3 * x)) * (u - x) ^ 2)
      ((y - x) * (1 / y - 2 / (3 * x))) y := by
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 / (3 * x)) * (u - x) ^ 2)
      ((1 / (3 * x)) * (2 * (y - x))) y := by
    simpa [mul_assoc] using (((hasDerivAt_id y).sub_const x).pow 2).const_mul (1 / (3 * x))
  refine ((hasDerivAt_entropicKernel hx hy).sub hsq).congr_deriv ?_
  field_simp [hx.ne', hy.ne']

private lemma hasDerivAt_entropicUpperDiff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ (1 / x) * (u - x) ^ 2 - (x * Real.log (x / u) - x + u))
      ((y - x) * (2 / x - 1 / y)) y := by
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 / x) * (u - x) ^ 2) ((1 / x) * (2 * (y - x))) y := by
    simpa [mul_assoc] using (((hasDerivAt_id y).sub_const x).pow 2).const_mul (1 / x)
  refine (hsq.sub (hasDerivAt_entropicKernel hx hy)).congr_deriv ?_
  field_simp [hx.ne', hy.ne']

private lemma half_sub_log_three_halves_gt : (1 / 16 : ℝ) < 1 / 2 - Real.log (3 / 2) := by
  have hexp : ((3 / 2 : ℝ) ^ 7) < Real.exp 3 := by
    have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    have hpow : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (3 / 2 : ℝ) ^ 7 < (2.7 : ℝ) ^ 3 by norm_num, h3, hpow]
  have hlog : Real.log ((3 / 2 : ℝ) ^ 7) < 3 :=
    (Real.log_lt_log (by norm_num) hexp).trans_eq (Real.log_exp 3)
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Containment in `(x / 2, 3 * x / 2)` for `entropic1D x y < t ≤ x / 16` (`x, y > 0`). -/
theorem entropic1D_mem_Ioo_of_lt {x t y : ℝ} (hx : 0 < x) (ht_pos : 0 < t)
    (ht : t ≤ x / 16) (hy : 0 < y) (hlt : entropic1D x y < t) :
    y ∈ Ioo (x / 2) (3 * x / 2) := by
  rw [entropic1D_eq_of_pos hx hy] at hlt
  have hcont : ContinuousOn (fun u : ℝ ↦ x * Real.log (x / u) - x + u) (Ioi 0) :=
    fun u hu ↦ (hasDerivAt_entropicKernel hx hu).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun u : ℝ ↦ x * Real.log (x / u) - x + u) (Ioc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 x) (hcont.mono fun u hu ↦ hu.1)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ioc] at hu
      exact (hasDerivAt_entropicKernel hx hu.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hu; rw [(hasDerivAt_entropicKernel hx hu.1).deriv]
      exact sub_nonpos.mpr ((one_le_div hu.1).mpr hu.2.le)
  have hmono : MonotoneOn (fun u : ℝ ↦ x * Real.log (x / u) - x + u) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      (hcont.mono fun u hu ↦ lt_of_lt_of_le hx hu) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ici] at hu
      exact (hasDerivAt_entropicKernel hx (lt_trans hx hu)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hu; rw [(hasDerivAt_entropicKernel hx (lt_trans hx hu)).deriv]
      exact sub_nonneg.mpr ((div_le_one (lt_trans hx hu)).mpr hu.le)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hval := hanti ⟨hy, hle.trans (by linarith)⟩ ⟨half_pos hx, by linarith⟩ hle
    dsimp only at hval
    have hhalf : x * Real.log (x / (x / 2)) - x + x / 2 = x * (Real.log 2 - 1 / 2) := by
      rw [show x / (x / 2) = 2 by field_simp [hx.ne']]; ring
    have hgt : x / 16 < x * (Real.log 2 - 1 / 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [ht_pos]
  · by_contra hle; push Not at hle
    have hval := hmono (by linarith : x ≤ 3 * x / 2) (le_trans (by linarith) hle) hle
    dsimp only at hval
    have hthree : x * Real.log (x / (3 * x / 2)) - x + 3 * x / 2 =
        x * (1 / 2 - Real.log (3 / 2)) := by
      rw [show x / (3 * x / 2) = (3 / 2 : ℝ)⁻¹ by field_simp [hx.ne'], Real.log_inv]; ring
    have hgt : x / 16 < x * (1 / 2 - Real.log (3 / 2)) := by
      nlinarith [half_sub_log_three_halves_gt]
    linarith

/-- Sharp quadratic lower bound `(1 / (3 * x)) * (y - x) ^ 2 ≤ entropic1D x y` for
`0 < y ≤ 3 * x / 2`. -/
theorem entropic1D_lower_quadratic {x y : ℝ} (hx : 0 < x) (hy_lo : 0 < y)
    (hy_hi : y ≤ 3 * x / 2) : (1 / (3 * x)) * (y - x) ^ 2 ≤ entropic1D x y := by
  rw [entropic1D_eq_of_pos hx hy_lo]
  let g : ℝ → ℝ := fun u ↦ x * Real.log (x / u) - x + u - (1 / (3 * x)) * (u - x) ^ 2
  have hg_cont : ContinuousOn g (Ioc 0 (3 * x / 2)) :=
    fun u hu ↦ (hasDerivAt_entropicLowerDiff hx hu.1).continuousAt.continuousWithinAt
  have hgx : g x = 0 := by simp [g, div_self hx.ne']
  suffices h : 0 ≤ g y by dsimp only [g] at h; linarith
  rw [← hgx]
  rcases le_or_gt y x with hyx | hxy
  · refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 x)
      (hg_cont.mono fun u hu ↦ ⟨hu.1, hu.2.trans (by linarith)⟩)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_) ⟨hy_lo, hyx⟩ ⟨hx, le_rfl⟩ hyx
    · rw [interior_Ioc] at hu
      exact (hasDerivAt_entropicLowerDiff hx hu.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hu; rw [(hasDerivAt_entropicLowerDiff hx hu.1).deriv]
      have h2 : 0 ≤ 1 / u - 2 / (3 * x) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) hu.1]; nlinarith [hu.2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) h2
  · refine monotoneOn_of_deriv_nonneg (convex_Icc x (3 * x / 2))
      (hg_cont.mono fun u hu ↦ ⟨lt_of_lt_of_le hx hu.1, hu.2⟩)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_) ⟨le_rfl, by linarith⟩ ⟨hxy.le, hy_hi⟩ hxy.le
    · rw [interior_Icc] at hu
      exact (hasDerivAt_entropicLowerDiff hx
        (lt_trans hx hu.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu; rw [(hasDerivAt_entropicLowerDiff hx (lt_trans hx hu.1)).deriv]
      have h2 : 0 ≤ 1 / u - 2 / (3 * x) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (lt_trans hx hu.1)]; nlinarith [hu.2]
      exact mul_nonneg (by linarith [hu.1]) h2

/-- Sharp quadratic upper bound `entropic1D x y ≤ (11 / (6 * x)) * (y - x) ^ 2` for
`x / 2 ≤ y`. -/
theorem entropic1D_upper_quadratic {x y : ℝ} (hx : 0 < x) (hy_lo : x / 2 ≤ y) :
    entropic1D x y ≤ (11 / (6 * x)) * (y - x) ^ 2 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hx) hy_lo
  rw [entropic1D_eq_of_pos hx hy_pos]
  let k : ℝ → ℝ := fun u ↦ (1 / x) * (u - x) ^ 2 - (x * Real.log (x / u) - x + u)
  have hk_cont : ContinuousOn k (Ici (x / 2)) := fun u hu ↦
    (hasDerivAt_entropicUpperDiff hx
      (lt_of_lt_of_le (half_pos hx) hu)).continuousAt.continuousWithinAt
  have hkx : k x = 0 := by simp [k, div_self hx.ne']
  have hk_nonneg : 0 ≤ k y := by
    rw [← hkx]
    rcases le_or_gt y x with hyx | hxy
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (x / 2) x)
        (hk_cont.mono fun u hu ↦ hu.1) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        ⟨hy_lo, hyx⟩ ⟨by linarith, le_rfl⟩ hyx
      · rw [interior_Icc] at hu
        exact (hasDerivAt_entropicUpperDiff hx
          (lt_trans (half_pos hx) hu.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hu
        rw [(hasDerivAt_entropicUpperDiff hx (lt_trans (half_pos hx) hu.1)).deriv]
        have h2 : 0 ≤ 2 / x - 1 / u := by
          rw [sub_nonneg, div_le_div_iff₀ (lt_trans (half_pos hx) hu.1) hx]; nlinarith [hu.1]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) h2
    · refine monotoneOn_of_deriv_nonneg (convex_Ici x)
        (hk_cont.mono fun u hu ↦ le_trans (by linarith) hu)
        (fun u hu ↦ ?_) (fun u hu ↦ ?_) le_rfl hxy.le hxy.le
      · rw [interior_Ici] at hu
        exact (hasDerivAt_entropicUpperDiff hx
          (lt_trans hx hu)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hu; rw [(hasDerivAt_entropicUpperDiff hx (lt_trans hx hu)).deriv]
        have hxu : x < u := mem_Ioi.mp hu
        have h2 : 0 ≤ 2 / x - 1 / u := by
          rw [sub_nonneg, div_le_div_iff₀ (lt_trans hx hxu) hx]; nlinarith
        exact mul_nonneg (sub_nonneg.mpr hxu.le) h2
  have h1x : x * Real.log (x / y) - x + y ≤ (1 / x) * (y - x) ^ 2 := by
    dsimp only [k] at hk_nonneg; linarith
  exact h1x.trans (mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ hx (by positivity)).mpr (by linarith)) (sq_nonneg _))

/-- Sharp 1D inner ball inclusion for `0 < t ≤ x / 16`. -/
theorem entropic1D_Ioo_subset_ball {x t : ℝ} (hx : 0 < x) (ht_pos : 0 < t) (ht : t ≤ x / 16) :
    Ioo (x - Real.sqrt ((6 / 11) * x * t)) (x + Real.sqrt ((6 / 11) * x * t)) ⊆
      {y | 0 < y ∧ entropic1D x y < t} := by
  intro y hy
  have hrad_lt : Real.sqrt ((6 / 11) * x * t) < x / 2 :=
    (Real.sqrt_lt' (half_pos hx)).mpr (by nlinarith)
  have hy_half : x / 2 < y := by linarith [hy.1, hrad_lt]
  have habs : |y - x| < Real.sqrt ((6 / 11) * x * t) :=
    abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hsq : (y - x) ^ 2 < (6 / 11) * x * t := by
    rw [← sq_abs (y - x)]
    calc |y - x| ^ 2 < (Real.sqrt ((6 / 11) * x * t)) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (y - x)]) habs
      _ = (6 / 11) * x * t := Real.sq_sqrt (by positivity)
  have hmul : (11 / (6 * x)) * (y - x) ^ 2 < (11 / (6 * x)) * ((6 / 11) * x * t) :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  rw [show (11 / (6 * x)) * ((6 / 11) * x * t) = t by field_simp [hx.ne']] at hmul
  exact ⟨lt_trans (half_pos hx) hy_half, (entropic1D_upper_quadratic hx hy_half.le).trans_lt hmul⟩

/-- Sharp 1D outer ball inclusion for `0 < t ≤ x / 16`. -/
theorem entropic1D_ball_subset_Ioo {x t : ℝ} (hx : 0 < x) (ht_pos : 0 < t) (ht : t ≤ x / 16) :
    {y | 0 < y ∧ entropic1D x y < t} ⊆
      Ioo (x - Real.sqrt (3 * x * t)) (x + Real.sqrt (3 * x * t)) := by
  intro y hy
  have hy_Ioo := entropic1D_mem_Ioo_of_lt hx ht_pos ht hy.1 hy.2
  have hlo := entropic1D_lower_quadratic hx hy.1 hy_Ioo.2.le
  have hmul : (3 * x) * ((1 / (3 * x)) * (y - x) ^ 2) < (3 * x) * t :=
    mul_lt_mul_of_pos_left (hlo.trans_lt hy.2) (by positivity)
  rw [show (3 * x) * ((1 / (3 * x)) * (y - x) ^ 2) = (y - x) ^ 2 by field_simp [hx.ne']] at hmul
  have habs : |y - x| < Real.sqrt (3 * x * t) :=
    (Real.sqrt_sq_eq_abs (y - x)) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hmul
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Sharp 1D entropic ball volume bounds for `0 < t ≤ x / 16`. -/
theorem entropic1D_ball_volume_bounds {x t : ℝ} (hx : 0 < x) (ht_pos : 0 < t)
    (ht : t ≤ x / 16) :
    2 * Real.sqrt ((6 / 11) * x * t) ≤ (volume {y | 0 < y ∧ entropic1D x y < t}).toReal ∧
      (volume {y | 0 < y ∧ entropic1D x y < t}).toReal ≤ 2 * Real.sqrt (3 * x * t) := by
  have hsub := entropic1D_Ioo_subset_ball hx ht_pos ht
  have hsup := entropic1D_ball_subset_Ioo hx ht_pos ht
  have hvol_lo : volume (Ioo (x - Real.sqrt ((6 / 11) * x * t))
      (x + Real.sqrt ((6 / 11) * x * t))) = ENNReal.ofReal (2 * Real.sqrt ((6 / 11) * x * t)) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hvol_hi : volume (Ioo (x - Real.sqrt (3 * x * t)) (x + Real.sqrt (3 * x * t))) =
      ENNReal.ofReal (2 * Real.sqrt (3 * x * t)) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hfin : volume {y | 0 < y ∧ entropic1D x y < t} ≠ ⊤ :=
    ((measure_mono hsup).trans_eq hvol_hi).trans_lt ENNReal.ofReal_lt_top |>.ne
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).mp (hvol_lo ▸ measure_mono hsub),
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsup).trans_eq hvol_hi)⟩

private lemma sqrt_pow_natCast {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Real.sqrt t ^ k = t ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; ring_nf

private lemma volume_pi_Ioo_sqrt {k : ℕ} (x : Fin k → ℝ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    volume (Set.univ.pi fun i : Fin k ↦
        Ioo (x i - Real.sqrt (c * x i * t)) (x i + Real.sqrt (c * x i * t))) =
      ENNReal.ofReal ((2 * Real.sqrt c) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x i)) := by
  rw [Real.volume_pi_Ioo]
  have hfac : ∀ i : Fin k,
      ENNReal.ofReal ((x i + Real.sqrt (c * x i * t)) - (x i - Real.sqrt (c * x i * t))) =
        ENNReal.ofReal ((2 * Real.sqrt c) * Real.sqrt t * Real.sqrt (x i)) := fun i ↦ by
    congr 1
    rw [show c * x i * t = c * t * x i by ring, Real.sqrt_mul (mul_nonneg hc ht), Real.sqrt_mul hc]
    ring
  rw [Finset.prod_congr rfl (fun i _ ↦ hfac i),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  congr 1; simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [sqrt_pow_natCast ht k]; ring

private lemma volume_pi_Ico_sqrt {k : ℕ} (x : Fin k → ℝ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    volume (Set.univ.pi fun i : Fin k ↦ Ico (x i) (x i + Real.sqrt (c * x i * t))) =
      ENNReal.ofReal ((Real.sqrt c) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x i)) := by
  rw [Real.volume_pi_Ico]
  have hfac : ∀ i : Fin k,
      ENNReal.ofReal ((x i + Real.sqrt (c * x i * t)) - x i) =
        ENNReal.ofReal (Real.sqrt c * Real.sqrt t * Real.sqrt (x i)) := fun i ↦ by
    congr 1
    rw [show c * x i * t = c * t * x i by ring, Real.sqrt_mul (mul_nonneg hc ht), Real.sqrt_mul hc]
    ring
  rw [Finset.prod_congr rfl (fun i _ ↦ hfac i),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  congr 1; simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [sqrt_pow_natCast ht k]

private lemma entropic1D_lt_of_sum_lt {k : ℕ} {x y : Fin k → ℝ} {t : ℝ}
    (hsum : ∑ j : Fin k, entropic1D (x j) (y j) < t) (i : Fin k) :
    entropic1D (x i) (y i) < t :=
  (Finset.single_le_sum (fun _ _ ↦ entropic1D_nonneg _ _) (Finset.mem_univ i)).trans_lt hsum

private lemma mem_posVec_image_hBall {k : ℕ} {x : PosVec k} {t : ℝ} {z : Fin k → ℝ} :
    z ∈ Subtype.val '' hBall (entropicDist k) x t ↔
      (∀ i, 0 < z i) ∧ ∑ i : Fin k, entropic1D (x.1 i) (z i) < t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let y' : PosVec k := ⟨y.1, y.2⟩
    have hy' : entropicDist k x y' < t := hy
    rw [entropicDist_apply] at hy'
    exact ⟨y.2, hy'⟩
  · intro ⟨hz, hsum⟩
    let y : PosVec k := ⟨z, hz⟩
    refine ⟨y, ?_, rfl⟩
    change entropicDist k x y < t
    rw [entropicDist_apply]; exact hsum

/-- Sharp `k`-dimensional lower volume bound on `posMeasure k` for `16 * t ≤ x_i`. -/
theorem entropicDist_hBallVolume_ge {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht_pos : 0 < t) (ht : ∀ i : Fin k, 16 * t ≤ x.1 i) :
    (2 * Real.sqrt ((6 / 11) / k)) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x.1 i) ≤
      hBallVolume (posMeasure k) (entropicDist k) x t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have htk_pos : 0 < t / k := div_pos ht_pos hk_pos
  let B : Set (Fin k → ℝ) := Set.univ.pi fun i ↦
    Ioo (x.1 i - Real.sqrt (((6 / 11) / k) * x.1 i * t))
      (x.1 i + Real.sqrt (((6 / 11) / k) * x.1 i * t))
  have hsub_1d : ∀ i : Fin k,
      Ioo (x.1 i - Real.sqrt (((6 / 11) / k) * x.1 i * t))
        (x.1 i + Real.sqrt (((6 / 11) / k) * x.1 i * t)) ⊆
        {y | 0 < y ∧ entropic1D (x.1 i) y < t / k} := fun i ↦ by
    rw [show ((6 / 11) / (k : ℝ)) * x.1 i * t = (6 / 11) * x.1 i * (t / k) by ring]
    exact entropic1D_Ioo_subset_ball (x.2 i) htk_pos
      ((div_le_self ht_pos.le (by exact_mod_cast hk)).trans (by linarith [ht i]))
  have hbox_sub : B ⊆ Subtype.val '' hBall (entropicDist k) x t := by
    intro z hz
    rw [mem_posVec_image_hBall]
    refine ⟨fun i ↦ (hsub_1d i (hz i (Set.mem_univ i))).1, ?_⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine (Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      (hsub_1d i (hz i (Set.mem_univ i))).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
  have hB_vol := volume_pi_Ioo_sqrt x.1 (by positivity : (0 : ℝ) ≤ (6 / 11) / k) ht_pos.le
  have hub : Subtype.val '' hBall (entropicDist k) x t ⊆
      Set.univ.pi fun i ↦ Ioo (x.1 i - Real.sqrt (3 * x.1 i * t))
        (x.1 i + Real.sqrt (3 * x.1 i * t)) := by
    intro z hz i _
    rcases mem_posVec_image_hBall.mp hz with ⟨hz_pos, hsum⟩
    exact entropic1D_ball_subset_Ioo (x.2 i) ht_pos (by linarith [ht i])
      ⟨hz_pos i, entropic1D_lt_of_sum_lt hsum i⟩
  have hfin : volume (Subtype.val '' hBall (entropicDist k) x t) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hub) ?_)
    rw [volume_pi_Ioo_sqrt x.1 (by norm_num) ht_pos.le]
    exact ENNReal.ofReal_lt_top
  rw [hBallVolume_def, posMeasure_apply]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (hB_vol ▸ measure_mono hbox_sub)

/-- Sharp `k`-dimensional upper volume bound on `posMeasure k` for `16 * t ≤ x_i`. -/
theorem entropicDist_hBallVolume_le {k : ℕ} (x : PosVec k) {t : ℝ} (ht_pos : 0 < t)
    (ht : ∀ i : Fin k, 16 * t ≤ x.1 i) :
    hBallVolume (posMeasure k) (entropicDist k) x t ≤
      (2 * Real.sqrt 3) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x.1 i) := by
  have hub : Subtype.val '' hBall (entropicDist k) x t ⊆
      Set.univ.pi fun i ↦ Ioo (x.1 i - Real.sqrt (3 * x.1 i * t))
        (x.1 i + Real.sqrt (3 * x.1 i * t)) := by
    intro z hz i _
    rcases mem_posVec_image_hBall.mp hz with ⟨hz_pos, hsum⟩
    exact entropic1D_ball_subset_Ioo (x.2 i) ht_pos (by linarith [ht i])
      ⟨hz_pos i, entropic1D_lt_of_sum_lt hsum i⟩
  have hB_vol := volume_pi_Ioo_sqrt x.1 (by norm_num : (0 : ℝ) ≤ 3) ht_pos.le
  rw [hBallVolume_def, posMeasure_apply]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hub).trans_eq hB_vol)

end EntropicVolumeBounds

section EntropicCounterexamples

/-- **Counterexample 1** (`\label{eqn::k=1}`, lines 741--746): The claimed lower ball
inclusion `(x - √((11/6) x t), x + √((11/6) x t)) ⊆ B_t(x)` for `t < x / 2` is false (`x = 1`,
`t = 9 / 50`, `y = 1 / 2`). -/
theorem entropic1D_claimed_lower_inclusion_false :
    ∃ x t y : ℝ, 0 < x ∧ 0 < t ∧ t < x / 2 ∧ 0 < y ∧
      y ∈ Ioo (x - Real.sqrt ((11 / 6) * x * t)) (x + Real.sqrt ((11 / 6) * x * t)) ∧
      ¬ entropic1D x y < t := by
  refine ⟨1, 9 / 50, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hsq : (1 / 2 : ℝ) < Real.sqrt ((11 / 6) * 1 * (9 / 50)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((11 / 6) * 1 * (9 / 50))]⟩
  · rw [entropic1D_eq_of_pos (by norm_num) (by norm_num),
      show (1 : ℝ) / (1 / 2) = 2 by norm_num, one_mul]
    linarith [Real.log_two_gt_d9]

/-- **Counterexample 2** (`\label{eqn::k=1}`, lines 741--746): The claimed upper ball
inclusion `B_t(x) ⊆ (x - √(3 x t), x + √(3 x t))` for `t < x / 2` is false (`x = 1`,
`t = 9 / 20`, `y = exp (4 / 5)`). -/
theorem entropic1D_claimed_upper_inclusion_false :
    ∃ x t y : ℝ, 0 < x ∧ 0 < t ∧ t < x / 2 ∧ 0 < y ∧
      entropic1D x y < t ∧
      y ∉ Ioo (x - Real.sqrt (3 * x * t)) (x + Real.sqrt (3 * x * t)) := by
  refine ⟨1, 9 / 20, Real.exp (4 / 5), by norm_num, by norm_num, by norm_num,
    Real.exp_pos _, ?_, ?_⟩
  · have hexp_lt : Real.exp (4 / 5) < 9 / 4 := by
      have h5 : (Real.exp (4 / 5)) ^ 5 < (9 / 4 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (4 / 5) = ((4 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]
        have h4 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        linarith [show (2.7182818286 : ℝ) ^ 4 < (9 / 4 : ℝ) ^ 5 by norm_num]
      exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h5
    rw [entropic1D_eq_of_pos (by norm_num) (Real.exp_pos _), one_div, Real.log_inv, Real.log_exp]
    linarith
  · have hexp_gt : (217 / 100 : ℝ) < Real.exp (4 / 5) := by
      have h5 : (217 / 100 : ℝ) ^ 5 < (Real.exp (4 / 5)) ^ 5 := by
        rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (4 / 5) = ((4 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]
        have h4 : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
          pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
        linarith [show (217 / 100 : ℝ) ^ 5 < (2.7182818283 : ℝ) ^ 4 by norm_num]
      exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp h5
    have hsqrt_lt : Real.sqrt (3 * 1 * (9 / 20)) < 117 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    intro hmem; linarith [hmem.2, hexp_gt, hsqrt_lt]

/-- **Counterexample 3** (lines 749--755, 763--774): Global `IsVolumeRegular` on `PosVec k`
(`ℝ^k_{>0}`) fails for every `k ≥ 1`, because `hBallVolume` remains bounded below by `(t/(2k))^k`
near the boundary `x → 0⁺` whereas `volumeRatio` at smaller scales `s → 0⁺` forces
`δ x ξ ≤ K ∏ √(x_i / ξ_i) → 0`. -/
theorem entropicDist_not_isVolumeRegular (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ (δ : PosVec k → PosVec k → ℝ) (ξ : PosVec k),
      IsVolumeRegular (posMeasure k) (entropicDist k) δ ξ := by
  rintro ⟨δ, ξ, hreg⟩
  obtain ⟨ε, c, C, hε, hc, hC, _, hξ_vol, hae⟩ := hreg.exists_bounds
  let t : ℝ := ε / 2
  have ht_mem : t ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  have hΦξ_pos : 0 < hBallVolume (posMeasure k) (entropicDist k) ξ t :=
    ENNReal.toReal_pos (hξ_vol t ht_mem).1.ne' (hξ_vol t ht_mem).2.ne
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  let Mξ : ℝ := ∏ i : Fin k, Real.sqrt (ξ.1 i)
  have hMξ_pos : 0 < Mξ := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (ξ.2 i)
  let K : ℝ := ((2 * Real.sqrt 3) / (2 * Real.sqrt ((6 / 11) / k))) ^ k
  let A : ℝ := (t / (2 * k)) ^ k / hBallVolume (posMeasure k) (entropicDist k) ξ t
  let B : ℝ := (C * K / c) / Mξ
  have hK_pos : 0 < K := by positivity
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  let η : ℝ := min (t / (4 * k)) (min (1 / 2) ((A / (2 * B)) ^ 2))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hη_t : η < t / (2 * k) :=
    (min_le_left _ _).trans_lt (div_lt_div_of_pos_left ht_mem.1 (by positivity) (by linarith))
  have hη_one : η < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hη_bound : Real.sqrt η ≤ A / (2 * B) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩
  let U : Set (PosVec k) := {x : PosVec k | ∀ i : Fin k, x.1 i < η}
  have hU_ne_zero : posMeasure k U ≠ 0 := by
    have himg : Subtype.val '' U = Set.univ.pi fun _ : Fin k ↦ Ioo (0 : ℝ) η := by
      ext z; refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨(x : PosVec k), hx, rfl⟩ i _; exact ⟨x.2 i, hx i⟩
      · let x : PosVec k := ⟨z, fun i ↦ (hz i (Set.mem_univ i)).1⟩
        exact ⟨x, fun i ↦ (hz i (Set.mem_univ i)).2, rfl⟩
    rw [posMeasure_apply, himg, Real.volume_pi_Ioo]
    simp only [sub_zero, Finset.prod_const, Finset.card_fin]
    exact pow_ne_zero k (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hx_exists : ∃ x ∈ U,
      Tendsto (fun s ↦ hBallVolume (posMeasure k) (entropicDist k) x s) (𝓝[>] 0) (𝓝 0) ∧
      0 < δ x ξ ∧
      ∀ s ∈ Ioo (0 : ℝ) ε,
        0 < posMeasure k (hBall (entropicDist k) x s) ∧
        posMeasure k (hBall (entropicDist k) x s) < ⊤ ∧
        c * δ x ξ ≤ volumeRatio (posMeasure k) (entropicDist k) x ξ s ∧
        volumeRatio (posMeasure k) (entropicDist k) x ξ s ≤ C * δ x ξ := by
    by_contra hno
    have hsub : U ⊆ {x : PosVec k | ¬ (Tendsto (fun s ↦ hBallVolume (posMeasure k)
        (entropicDist k) x s) (𝓝[>] 0) (𝓝 0) ∧ 0 < δ x ξ ∧
        ∀ s ∈ Ioo (0 : ℝ) ε,
          0 < posMeasure k (hBall (entropicDist k) x s) ∧
          posMeasure k (hBall (entropicDist k) x s) < ⊤ ∧
          c * δ x ξ ≤ volumeRatio (posMeasure k) (entropicDist k) x ξ s ∧
          volumeRatio (posMeasure k) (entropicDist k) x ξ s ≤ C * δ x ξ)} :=
      fun x hx hp ↦ hno ⟨x, hx, hp⟩
    exact hU_ne_zero (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le)
  obtain ⟨x, hxU, _, _, hx_vol⟩ := hx_exists
  have hbox_sub : Set.univ.pi (fun i : Fin k ↦ Ioo (x.1 i) (t / k)) ⊆
      Subtype.val '' hBall (entropicDist k) x t := by
    intro z hz
    rw [mem_posVec_image_hBall]
    have hz_pos : ∀ i : Fin k, 0 < z i := fun i ↦ lt_trans (x.2 i) (hz i (Set.mem_univ i)).1
    refine ⟨hz_pos, ?_⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin k, entropic1D (x.1 i) (z i)
        < ∑ _i : Fin k, (t / k) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
          have hzi := hz i (Set.mem_univ i)
          rw [entropic1D_eq_of_pos (x.2 i) (hz_pos i)]
          have hlog : Real.log (x.1 i / z i) < 0 :=
            Real.log_neg (div_pos (x.2 i) (hz_pos i)) ((div_lt_one (hz_pos i)).mpr hzi.1)
          nlinarith [x.2 i, hzi.2]
      _ = t := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
  have hΦx_lo : (t / (2 * k)) ^ k ≤ hBallVolume (posMeasure k) (entropicDist k) x t := by
    have hfin_x : posMeasure k (hBall (entropicDist k) x t) ≠ ⊤ := (hx_vol t ht_mem).2.1.ne
    have hle : volume (Set.univ.pi fun i : Fin k ↦ Ioo (x.1 i) (t / k)) ≤
        posMeasure k (hBall (entropicDist k) x t) := by
      rw [posMeasure_apply]; exact measure_mono hbox_sub
    rw [Real.volume_pi_Ioo] at hle
    have hto := ENNReal.toReal_mono hfin_x hle
    rw [ENNReal.toReal_prod, ← hBallVolume_def] at hto
    have hprod : (t / (2 * k)) ^ k = ∏ _i : Fin k, (t / (2 * k)) := by
      rw [Finset.prod_const, Finset.card_fin]
    have hfac : (t / (2 * k)) ^ k ≤ ∏ i : Fin k, (ENNReal.ofReal (t / k - x.1 i)).toReal := by
      rw [hprod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      have hx_lt : x.1 i < t / (2 * k) := lt_trans (hxU i) hη_t
      have hhalf : t / k = 2 * (t / (2 * k)) := by ring
      rw [ENNReal.toReal_ofReal (by linarith [hhalf, hx_lt])]; linarith [hhalf, hx_lt]
    exact hfac.trans hto
  have hA_le : A ≤ C * δ x ξ :=
    (div_le_div_of_nonneg_right hΦx_lo hΦξ_pos.le).trans (hx_vol t ht_mem).2.2.2
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne fun i ↦ min (x.1 i) (ξ.1 i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ lt_min (x.2 i) (ξ.2 i)
  let s : ℝ := min (ε / 2) (m / 16)
  have hs_pos : 0 < s := lt_min (half_pos hε) (by positivity)
  have hs_mem : s ∈ Ioo 0 ε := ⟨hs_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
  have hsx : ∀ i : Fin k, 16 * s ≤ x.1 i := fun i ↦
    (show 16 * s ≤ m by linarith [min_le_right (ε / 2) (m / 16)]).trans
      ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _))
  have hsξ : ∀ i : Fin k, 16 * s ≤ ξ.1 i := fun i ↦
    (show 16 * s ≤ m by linarith [min_le_right (ε / 2) (m / 16)]).trans
      ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _))
  have hden_pos : 0 < (2 * Real.sqrt ((6 / 11) / k)) ^ k * s ^ ((k : ℝ) / 2) * Mξ := by
    positivity
  have hrat_s : volumeRatio (posMeasure k) (entropicDist k) x ξ s ≤
      K * (∏ i, Real.sqrt (x.1 i)) / Mξ := by
    rw [volumeRatio_def]
    calc hBallVolume (posMeasure k) (entropicDist k) x s /
            hBallVolume (posMeasure k) (entropicDist k) ξ s
        ≤ ((2 * Real.sqrt 3) ^ k * s ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x.1 i)) /
            ((2 * Real.sqrt ((6 / 11) / k)) ^ k * s ^ ((k : ℝ) / 2) * Mξ) :=
          div_le_div₀ (by positivity) (entropicDist_hBallVolume_le x hs_pos hsx)
            hden_pos (entropicDist_hBallVolume_ge hk ξ hs_pos hsξ)
      _ = K * (∏ i, Real.sqrt (x.1 i)) / Mξ := by
          have hspow : s ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
          dsimp only [K]; rw [div_pow]; field_simp [hspow, hMξ_pos.ne']
  have hprod_x : ∏ i : Fin k, Real.sqrt (x.1 i) ≤ Real.sqrt η ^ k :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
      fun i _ ↦ Real.sqrt_le_sqrt (hxU i).le).trans_eq (by simp [Finset.prod_const])
  have hpow_le : Real.sqrt η ^ k ≤ Real.sqrt η :=
    pow_le_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hη_one.le) (by omega)
  have hδ_le : c * δ x ξ ≤ K * Real.sqrt η / Mξ := by
    have h2 : K * (∏ i, Real.sqrt (x.1 i)) / Mξ ≤ K * Real.sqrt η / Mξ := by
      gcongr; exact hprod_x.trans hpow_le
    exact (hx_vol s hs_mem).2.2.1.trans (hrat_s.trans h2)
  have hA_lt : A ≤ B * Real.sqrt η := by
    have h1 : C * δ x ξ ≤ C * (K * Real.sqrt η / Mξ / c) := by
      gcongr; exact (le_div_iff₀' hc).mpr hδ_le
    have h2 : C * (K * Real.sqrt η / Mξ / c) = B * Real.sqrt η := by dsimp only [B]; ring
    linarith [hA_le, h1, h2]
  have hB_lt : B * Real.sqrt η ≤ A / 2 :=
    (mul_le_mul_of_nonneg_left hη_bound hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  linarith

end EntropicCounterexamples

section EntropicTruncatedRepair

private lemma sqrt_div_prod {k : ℕ} {a : ℝ} (x ξ : TruncPosVec k a) (ha : 0 < a) :
    (∏ i : Fin k, Real.sqrt (x.1 i)) / (∏ i : Fin k, Real.sqrt (ξ.1 i)) =
      ∏ i : Fin k, Real.sqrt (x.1 i / ξ.1 i) := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (Real.sqrt_div (lt_of_lt_of_le ha (x.2 i)).le (ξ.1 i)).symm

private lemma mem_truncPosVec_image_hBall {k : ℕ} {a : ℝ} {x : TruncPosVec k a} {t : ℝ}
    {z : Fin k → ℝ} :
    z ∈ Subtype.val '' hBall (entropicDistTrunc k a) x t ↔
      (∀ i, a ≤ z i) ∧ ∑ i : Fin k, entropic1D (x.1 i) (z i) < t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let y' : TruncPosVec k a := ⟨y.1, y.2⟩
    have hy' : entropicDistTrunc k a x y' < t := hy
    rw [entropicDistTrunc_apply] at hy'
    exact ⟨y.2, hy'⟩
  · intro ⟨hz, hsum⟩
    let y : TruncPosVec k a := ⟨z, hz⟩
    refine ⟨y, ?_, rfl⟩
    change entropicDistTrunc k a x y < t
    rw [entropicDistTrunc_apply]; exact hsum

private lemma truncPosMeasure_map_val (k : ℕ) (a : ℝ) :
    (truncPosMeasure k a).map Subtype.val =
      volume.restrict {z : Fin k → ℝ | ∀ i : Fin k, a ≤ z i} := by
  rw [truncPosMeasure_def]
  exact map_comap_subtype_coe (measurableSet_truncPosVec k a) volume

private lemma ae_truncPosMeasure_of_ae_volume {k : ℕ} {a : ℝ} {P : (Fin k → ℝ) → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure (Fin k → ℝ)), P z) :
    ∀ᵐ x : TruncPosVec k a ∂(truncPosMeasure k a), P x.1 := by
  have h1 : ∀ᵐ x ∂((truncPosMeasure k a).map Subtype.val), P x := by
    rw [truncPosMeasure_map_val]; exact ae_restrict_of_ae hP
  exact (truncPosVec_measurableEmbedding k a).ae_map_iff.mp h1

private lemma truncPosMeasure_setIntegral_image {k : ℕ} {a : ℝ}
    (s : Set (TruncPosVec k a)) (hs : MeasurableSet s) (φ : (Fin k → ℝ) → ℝ) :
    ∫ y in s, φ y.1 ∂(truncPosMeasure k a) = ∫ z in Subtype.val '' s, φ z ∂volume := by
  have himg_meas : MeasurableSet (Subtype.val '' s) :=
    (truncPosVec_measurableEmbedding k a).measurableSet_image.mpr hs
  have hsub : Subtype.val '' s ⊆ {z : Fin k → ℝ | ∀ i : Fin k, a ≤ z i} := by
    rintro _ ⟨(y : TruncPosVec k a), _, rfl⟩; exact y.2
  have h1 : ∫ z in Subtype.val '' s, φ z ∂((truncPosMeasure k a).map Subtype.val) =
      ∫ y in s, φ y.1 ∂(truncPosMeasure k a) := by
    have hmap := (truncPosVec_measurableEmbedding k a).setIntegral_map
      (μ := truncPosMeasure k a) φ (Subtype.val '' s)
    exact hmap.trans (congrArg (fun t : Set (TruncPosVec k a) ↦
      ∫ y in t, φ y.1 ∂(truncPosMeasure k a)) (Subtype.val_injective.preimage_image s))
  rw [← h1, truncPosMeasure_map_val, Measure.restrict_restrict himg_meas, inter_eq_left.mpr hsub]

private lemma trunc_hBallVolume_bounds {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    (x : TruncPosVec k a) {t : ℝ} (ht_pos : 0 < t) (ht : t < a / 16) :
    (Real.sqrt ((6 / 11) / k)) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x.1 i) ≤
      hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) x t ∧
    hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) x t ≤
      (2 * Real.sqrt 3) ^ k * t ^ ((k : ℝ) / 2) * ∏ i, Real.sqrt (x.1 i) ∧
    0 < truncPosMeasure k a (hBall (entropicDistTrunc k a) x t) ∧
    truncPosMeasure k a (hBall (entropicDistTrunc k a) x t) < ⊤ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have htk_pos : 0 < t / k := div_pos ht_pos hk_pos
  have htx : ∀ i : Fin k, t ≤ x.1 i / 16 := fun i ↦
    ht.le.trans (div_le_div_of_nonneg_right (x.2 i) (by norm_num))
  let B_lo : Set (Fin k → ℝ) := Set.univ.pi fun i ↦
    Ico (x.1 i) (x.1 i + Real.sqrt (((6 / 11) / k) * x.1 i * t))
  have hlo_sub : B_lo ⊆ Subtype.val '' hBall (entropicDistTrunc k a) x t := by
    intro z hz
    rw [mem_truncPosVec_image_hBall]
    refine ⟨fun i ↦ (x.2 i).trans (hz i (Set.mem_univ i)).1, ?_⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin k, entropic1D (x.1 i) (z i)
        < ∑ _i : Fin k, (t / k) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
          have hzi := hz i (Set.mem_univ i)
          have hsub1 := entropic1D_Ioo_subset_ball (lt_of_lt_of_le ha (x.2 i)) htk_pos
            ((div_le_self ht_pos.le (by exact_mod_cast hk)).trans (htx i))
          have hzi' : z i < x.1 i + Real.sqrt ((6 / 11) * x.1 i * (t / k)) := by
            convert hzi.2 using 3; ring
          have hr_pos : 0 < Real.sqrt ((6 / 11) * x.1 i * (t / k)) :=
            Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le ha (x.2 i))) htk_pos)
          exact (hsub1 ⟨by linarith [hzi.1, hr_pos], hzi'⟩).2
      _ = t := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
  have hhi_sup : Subtype.val '' hBall (entropicDistTrunc k a) x t ⊆
      Set.univ.pi fun i ↦ Ioo (x.1 i - Real.sqrt (3 * x.1 i * t))
        (x.1 i + Real.sqrt (3 * x.1 i * t)) := by
    intro z hz i _
    rcases mem_truncPosVec_image_hBall.mp hz with ⟨hz_ge, hsum⟩
    exact entropic1D_ball_subset_Ioo (lt_of_lt_of_le ha (x.2 i)) ht_pos (htx i)
      ⟨lt_of_lt_of_le ha (hz_ge i), entropic1D_lt_of_sum_lt hsum i⟩
  have hBlo_vol := volume_pi_Ico_sqrt x.1 (by positivity : (0 : ℝ) ≤ (6 / 11) / k) ht_pos.le
  have hBhi_vol := volume_pi_Ioo_sqrt x.1 (by norm_num : (0 : ℝ) ≤ 3) ht_pos.le
  have hmeas_pos : 0 < truncPosMeasure k a (hBall (entropicDistTrunc k a) x t) := by
    rw [truncPosMeasure_apply]
    have hprod_pos : 0 < (Real.sqrt ((6 / 11) / k)) ^ k * t ^ ((k : ℝ) / 2) *
        ∏ i, Real.sqrt (x.1 i) :=
      mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos ht_pos _))
        (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le ha (x.2 i)))
    exact lt_of_lt_of_le (hBlo_vol ▸ ENNReal.ofReal_pos.mpr hprod_pos) (measure_mono hlo_sub)
  have hmeas_lt_top : truncPosMeasure k a (hBall (entropicDistTrunc k a) x t) < ⊤ := by
    rw [truncPosMeasure_apply]
    exact lt_of_le_of_lt ((measure_mono hhi_sup).trans_eq hBhi_vol) ENNReal.ofReal_lt_top
  refine ⟨?_, ?_, hmeas_pos, hmeas_lt_top⟩
  · rw [hBallVolume_def, truncPosMeasure_apply]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (by simpa [truncPosMeasure_apply] using hmeas_lt_top.ne)).mp
      (hBlo_vol ▸ measure_mono hlo_sub)
  · rw [hBallVolume_def, truncPosMeasure_apply]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hhi_sup).trans_eq hBhi_vol)

/-- **Sharp Repair 1**: On any axis-separated domain `TruncPosVec k a` (`a > 0`, `k ≥ 1`),
`entropicDistTrunc k a` is volume-regular with `δ(x, ξ) = ∏ i, √(x_i / ξ_i)` and uniform
threshold `ε = a / 16`. -/
theorem isVolumeRegular_entropicDist_trunc {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    (ξ : TruncPosVec k a) :
    IsVolumeRegular (truncPosMeasure k a) (entropicDistTrunc k a)
      (fun x y ↦ ∏ i, Real.sqrt (x.1 i / y.1 i)) ξ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  let c₀ : ℝ := (Real.sqrt ((6 / 11) / k)) ^ k
  let C₀ : ℝ := (2 * Real.sqrt 3) ^ k
  have hc₀_pos : 0 < c₀ := by positivity
  have hC₀_pos : 0 < C₀ := by positivity
  rw [isVolumeRegular_iff]
  refine ⟨entropicDistTrunc_isGenDist k ha, a / 16, c₀ / C₀, C₀ / c₀,
    by positivity, div_pos hc₀_pos hC₀_pos, div_pos hC₀_pos hc₀_pos, ?_, ?_, ?_⟩
  · intro x t _
    exact ((measurable_entropicDistTrunc k a).comp
      (measurable_const.prodMk measurable_id)) measurableSet_Iio
  · intro t ht
    exact ⟨(trunc_hBallVolume_bounds hk ha ξ ht.1 ht.2).2.2.1,
      (trunc_hBallVolume_bounds hk ha ξ ht.1 ht.2).2.2.2⟩
  · filter_upwards with x
    let Mx : ℝ := ∏ i : Fin k, Real.sqrt (x.1 i)
    let Mξ : ℝ := ∏ i : Fin k, Real.sqrt (ξ.1 i)
    have hMx_pos : 0 < Mx := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le ha (x.2 i))
    have hMξ_pos : 0 < Mξ := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le ha (ξ.2 i))
    have hδ_pos : 0 < ∏ i : Fin k, Real.sqrt (x.1 i / ξ.1 i) :=
      Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr
        (div_pos (lt_of_lt_of_le ha (x.2 i)) (lt_of_lt_of_le ha (ξ.2 i)))
    refine ⟨?_, hδ_pos, fun t ht ↦ ?_⟩
    · have hk0 : k ≠ 0 := by omega
      have hcont : Continuous (fun t : ℝ ↦ C₀ * Real.sqrt t ^ k * Mx) :=
        (continuous_const.mul (Real.continuous_sqrt.pow k)).mul continuous_const
      have hval : C₀ * Real.sqrt 0 ^ k * Mx = 0 := by simp [Real.sqrt_zero, zero_pow hk0]
      have h0 : Tendsto (fun t : ℝ ↦ C₀ * Real.sqrt t ^ k * Mx) (𝓝[>] 0) (𝓝 0) :=
        ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact hBallVolume_nonneg _ _ _ _
      · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < a / 16)] with t ht
        have hhi := (trunc_hBallVolume_bounds hk ha x ht.1 ht.2).2.1
        rwa [← sqrt_pow_natCast ht.1.le k] at hhi
    · obtain ⟨hx_lo, hx_hi, hx_pos, hx_fin⟩ := trunc_hBallVolume_bounds hk ha x ht.1 ht.2
      obtain ⟨hξ_lo, hξ_hi, hξ_pos, hξ_fin⟩ := trunc_hBallVolume_bounds hk ha ξ ht.1 ht.2
      have hΦξ_pos : 0 < hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) ξ t :=
        ENNReal.toReal_pos hξ_pos.ne' hξ_fin.ne
      have ht_pow : 0 < t ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos ht.1 _
      refine ⟨hx_pos, hx_fin, ?_, ?_⟩
      · rw [volumeRatio_def, ← sqrt_div_prod x ξ ha]
        calc (c₀ / C₀) * (Mx / Mξ)
            = (c₀ * t ^ ((k : ℝ) / 2) * Mx) / (C₀ * t ^ ((k : ℝ) / 2) * Mξ) := by
              field_simp [ht_pow.ne', hC₀_pos.ne', hMξ_pos.ne']
          _ ≤ hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) x t /
                hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) ξ t :=
              div_le_div₀ (hBallVolume_nonneg _ _ _ _) hx_lo hΦξ_pos hξ_hi
      · rw [volumeRatio_def, ← sqrt_div_prod x ξ ha]
        calc hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) x t /
                hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) ξ t
            ≤ (C₀ * t ^ ((k : ℝ) / 2) * Mx) / (c₀ * t ^ ((k : ℝ) / 2) * Mξ) :=
              div_le_div₀ (mul_nonneg (mul_nonneg hC₀_pos.le ht_pow.le) hMx_pos.le)
                hx_hi (mul_pos (mul_pos hc₀_pos ht_pow) hMξ_pos) hξ_lo
          _ = (C₀ / c₀) * (Mx / Mξ) := by
              field_simp [ht_pow.ne', hc₀_pos.ne', hMξ_pos.ne']

/-- **Sharp Repair 2**: Every `f ∈ L¹(truncPosMeasure k a)` (`a > 0`, `k ≥ 1`) is
Lebesgue differentiable almost everywhere with respect to `entropicDistTrunc k a`. -/
theorem ae_isHLebesgueDiffAt_entropicDist_trunc {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    {f : TruncPosVec k a → ℝ} (hf : Integrable f (truncPosMeasure k a)) :
    ∀ᵐ x ∂(truncPosMeasure k a),
      IsHLebesgueDiffAt (truncPosMeasure k a) (entropicDistTrunc k a) f x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  let T : Set (Fin k → ℝ) := {z : Fin k → ℝ | ∀ i : Fin k, a ≤ z i}
  have hT_meas : MeasurableSet T := measurableSet_truncPosVec k a
  let F : (Fin k → ℝ) → ℝ := fun z ↦ if hz : z ∈ T then f ⟨z, hz⟩ else 0
  have hFy : ∀ u : TruncPosVec k a, F u.1 = f u := fun u ↦ by
    dsimp [F]; split_ifs with h
    · exact congrArg f (Subtype.ext rfl)
    · exact absurd u.2 h
  have hF_comp : F ∘ Subtype.val = f := funext hFy
  have hF_on : IntegrableOn F T volume := by
    have hmap : Integrable F ((truncPosMeasure k a).map Subtype.val) :=
      (truncPosVec_measurableEmbedding k a).integrable_map_iff.mpr (by rw [hF_comp]; exact hf)
    rwa [truncPosMeasure_map_val] at hmap
  have hF_ind : T.indicator F = F := by ext z; by_cases hz : z ∈ T <;> simp [F, hz]
  have hF_int : Integrable F volume := hF_ind ▸ hF_on.integrable_indicator hT_meas
  have hdiff_ae := ae_truncPosMeasure_of_ae_volume (k := k) (a := a)
    (lebesgue_diff_of_doubling_metric hF_int.locallyIntegrable)
  filter_upwards [hdiff_ae] with x hx_diff
  rw [isHLebesgueDiffAt_iff] at hx_diff ⊢
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let xMax : ℝ := Finset.univ.sup' hne fun i ↦ x.1 i
  have hxMax_pos : 0 < xMax := lt_of_lt_of_le (lt_of_lt_of_le ha (x.2 ⟨0, hk⟩))
    (Finset.le_sup' (fun i ↦ x.1 i) (Finset.mem_univ ⟨0, hk⟩))
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (3 * xMax * t)
  have hR_tend : Tendsto R (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous R := Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (by simp [R]))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hxMax_pos) ht)
  let c₀ : ℝ := (Real.sqrt ((6 / 11) / k)) ^ k
  let Mx : ℝ := ∏ i : Fin k, Real.sqrt (x.1 i)
  have hc₀_pos : 0 < c₀ := by positivity
  have hMx_pos : 0 < Mx := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le ha (x.2 i))
  let C_x : ℝ := (2 * Real.sqrt (3 * xMax)) ^ k / (c₀ * Mx)
  have hlim : Tendsto (fun t ↦ C_x *
      ((∫ z in hBall (fun u v ↦ dist u v) x.1 (R t), |F z - F x.1| ∂volume) /
        hBallVolume volume (fun u v ↦ dist u v) x.1 (R t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hx_diff.comp hR_tend).const_mul C_x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hBallVolume_nonneg _ _ _ _)
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < a / 16)] with t ht
    have hR_pos : 0 < R t := Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hxMax_pos) ht.1)
    let S : Set (Fin k → ℝ) := Subtype.val '' hBall (entropicDistTrunc k a) x t
    have hS_sub_ball : S ⊆ Metric.ball x.1 (R t) := by
      intro z hz
      rw [Metric.mem_ball, dist_pi_lt_iff hR_pos]
      intro i
      rcases mem_truncPosVec_image_hBall.mp hz with ⟨hz_ge, hsum⟩
      have htx : t ≤ x.1 i / 16 :=
        ht.2.le.trans (div_le_div_of_nonneg_right (x.2 i) (by norm_num))
      have hy_Ioo := entropic1D_ball_subset_Ioo (lt_of_lt_of_le ha (x.2 i)) ht.1 htx
        ⟨lt_of_lt_of_le ha (hz_ge i), entropic1D_lt_of_sum_lt hsum i⟩
      have habs : |z i - x.1 i| < Real.sqrt (3 * x.1 i * t) :=
        abs_sub_lt_iff.mpr ⟨by linarith [hy_Ioo.2], by linarith [hy_Ioo.1]⟩
      have hle_R : Real.sqrt (3 * x.1 i * t) ≤ R t := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ x.1 j) (Finset.mem_univ i)) (by norm_num)) ht.1.le)
      simpa [Real.dist_eq] using lt_of_lt_of_le habs hle_R
    have hball_meas : MeasurableSet (hBall (entropicDistTrunc k a) x t) :=
      ((measurable_entropicDistTrunc k a).comp
        (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have hint_eq : ∫ y in hBall (entropicDistTrunc k a) x t, |f y - f x| ∂(truncPosMeasure k a) =
        ∫ z in S, |F z - F x.1| ∂volume := by
      have hfun : (fun y : TruncPosVec k a ↦ |f y - f x|) = fun y ↦ |F y.1 - F x.1| :=
        funext fun y ↦ by rw [hFy y, hFy x]
      rw [hfun]
      exact truncPosMeasure_setIntegral_image _ hball_meas (fun z ↦ |F z - F x.1|)
    have hint_le : ∫ y in hBall (entropicDistTrunc k a) x t, |f y - f x| ∂(truncPosMeasure k a) ≤
        ∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume := by
      rw [hint_eq]
      have hball_int : IntegrableOn (fun z ↦ |F z - F x.1|) (Metric.ball x.1 (R t)) volume :=
        (hF_int.integrableOn.sub (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)).abs
      exact setIntegral_mono_set hball_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hS_sub_ball h)
    have hball_eq : hBall (fun u v ↦ dist u v) x.1 (R t) = Metric.ball x.1 (R t) := by
      ext z; simp [mem_hBall, Metric.mem_ball, dist_comm]
    have hvol_ball : hBallVolume volume (fun u v ↦ dist u v) x.1 (R t) =
        (2 * Real.sqrt (3 * xMax)) ^ k * t ^ ((k : ℝ) / 2) := by
      rw [hBallVolume_def, hball_eq, Real.volume_pi_ball x.1 hR_pos,
        ENNReal.toReal_ofReal (by positivity), Fintype.card_fin,
        show 2 * R t = (2 * Real.sqrt (3 * xMax)) * Real.sqrt t by
          dsimp only [R]; rw [Real.sqrt_mul (by positivity)]; ring,
        mul_pow, sqrt_pow_natCast ht.1.le k]
    have hΦx_lo := (trunc_hBallVolume_bounds hk ha x ht.1 ht.2).1
    have hden_pos : 0 < c₀ * t ^ ((k : ℝ) / 2) * Mx :=
      mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos ht.1 _)) hMx_pos
    rw [hball_eq]
    calc (∫ y in hBall (entropicDistTrunc k a) x t, |f y - f x| ∂(truncPosMeasure k a)) /
            hBallVolume (truncPosMeasure k a) (entropicDistTrunc k a) x t
        ≤ (∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume) /
            (c₀ * t ^ ((k : ℝ) / 2) * Mx) :=
          div_le_div₀ (integral_nonneg fun _ ↦ abs_nonneg _) hint_le hden_pos hΦx_lo
      _ = C_x * ((∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume) /
            hBallVolume volume (fun u v ↦ dist u v) x.1 (R t)) := by
          rw [hvol_ball]
          have ht_pow : t ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
          dsimp only [C_x]; field_simp [ht_pow, hc₀_pos.ne', hMx_pos.ne']

/-- **Sharp Repair 3**: Theorem 3 (`main_characterization`) for the entropic distance on
any axis-separated domain `TruncPosVec k a` (`a > 0`, `k ≥ 1`). -/
theorem entropic_trunc_characterization {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → TruncPosVec k a} {f g : TruncPosVec k a → ℝ}
    (hX₁ : HasDensityLaw P (truncPosMeasure k a) X₁ f)
    (hX₂ : HasDensityLaw P (truncPosMeasure k a) X₂ f)
    (hX₃ : HasDensityLaw P (truncPosMeasure k a) X₃ f)
    (hY₁ : HasDensityLaw P (truncPosMeasure k a) Y₁ g)
    (hY₂ : HasDensityLaw P (truncPosMeasure k a) Y₂ g)
    (hY₃ : HasDensityLaw P (truncPosMeasure k a) Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf_osc : HasUnifBoundedCenteredOsc (truncPosMeasure k a) (entropicDistTrunc k a) f)
    (hg_osc : HasUnifBoundedCenteredOsc (truncPosMeasure k a) (entropicDistTrunc k a) g)
    (hfδ : Integrable (fun x ↦ f x * ∏ i, Real.sqrt (x.1 i)) (truncPosMeasure k a))
    (hgδ : Integrable (fun x ↦ g x * ∏ i, Real.sqrt (x.1 i)) (truncPosMeasure k a))
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * ∏ i, Real.sqrt (x.1 i)) (truncPosMeasure k a))
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * ∏ i, Real.sqrt (x.1 i)) (truncPosMeasure k a)) :
    f =ᵐ[truncPosMeasure k a] g ↔
      (IdentDistrib (fun ω ↦ entropicDistTrunc k a (X₁ ω) (X₂ ω))
        (fun ω ↦ entropicDistTrunc k a (Y₁ ω) (Y₂ ω)) P P ∧
      IdentDistrib (fun ω ↦ entropicDistTrunc k a (Y₁ ω) (Y₂ ω))
        (fun ω ↦ entropicDistTrunc k a (X₃ ω) (Y₃ ω)) P P) := by
  let ξ : TruncPosVec k a := ⟨fun _ ↦ a, fun _ ↦ le_rfl⟩
  let cξ : ℝ := (∏ i : Fin k, Real.sqrt (ξ.1 i))⁻¹
  have hscale : ∀ x : TruncPosVec k a,
      (∏ i : Fin k, Real.sqrt (x.1 i / ξ.1 i)) = cξ * ∏ i : Fin k, Real.sqrt (x.1 i) := by
    intro x; rw [← sqrt_div_prod x ξ ha]; dsimp only [cξ]; ring
  have hmul : ∀ φ : TruncPosVec k a → ℝ,
      Integrable (fun x ↦ φ x * ∏ i, Real.sqrt (x.1 i)) (truncPosMeasure k a) →
      Integrable (fun x ↦ φ x * ∏ i, Real.sqrt (x.1 i / ξ.1 i)) (truncPosMeasure k a) :=
    fun φ hφ ↦ by simpa [hscale, mul_left_comm, mul_assoc] using hφ.const_mul cξ
  exact main_characterization (measurable_entropicDistTrunc k a)
    (isVolumeRegular_entropicDist_trunc hk ha ξ)
    hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
    (ae_isHLebesgueDiffAt_entropicDist_trunc hk ha hX₁.1.2.2.1)
    (ae_isHLebesgueDiffAt_entropicDist_trunc hk ha hY₁.1.2.2.1)
    hf_osc hg_osc (hmul f hfδ) (hmul g hgδ)
    (hmul (fun x ↦ f x ^ 2) hf2δ) (hmul (fun x ↦ g x ^ 2) hg2δ)

end EntropicTruncatedRepair

end Papers.arxiv_2511_04870
