module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Metric Measure Spaces, Iterated Doubling, and Scaled Annuli

This module formalizes the standing metric measure framework for limits at infinity of
Hajłasz–Sobolev functions in unbounded metric spaces. A metric measure space `(X, d, μ)` satisfies
the standing assumptions (`IsStandingMetricMeasure c_μ c_R κ μ`) when `X` has infinite diameter,
`μ` is a complete Borel measure assigning positive finite measure to every open ball of positive
radius, `μ` satisfies the global doubling inequality with constant `c_μ ≥ 1`, and `μ` satisfies the
reverse doubling inequality with constants `0 < c_R < 1` and `κ > 1`.

From these standing assumptions we deduce strict positivity `1 < c_μ`, vanishing of singletons
`μ {x} = 0`, infinite total mass `μ Set.univ = ⊤`, separability, second countability, open
positivity, local finiteness, and $\sigma$-finiteness. We also formalize iterated doubling and
reverse doubling predicates (`IteratedDoublingWith` and `IteratedReverseDoublingWith`), establish
them with the explicit logarithmic exponents $Q = \log_2 c_\mu$ and
$\sigma = -\log_\kappa c_R$, prove the universal exponent bound $\sigma \le Q$, analyze the
$\kappa$-scaled annuli $A_r(O)$ and $\Lambda A_r(O)$ (measure comparison, positivity, diameter
bounds including the preconnected lower bound, and bounded overlap at dyadic scales $\kappa^j$), and
equip `NullMeasurableSpace X ν` with scoped metric and Borel structures to verify the standing
assumptions on completed Lebesgue measure on $\mathbb{R}$ and $\mathbb{R}^n$ ($n \ge 1$).

## Main declarations

* `IsStandingMetricMeasure`, `isStandingMetricMeasure_iff`: standing metric measure space
  assumptions and logical characterization, with accessors and bridges to
  `MeasureTheory.IsDoublingMeasureWith` and `MeasureTheory.IsDoublingMetricMeasureWith`.
* `IsStandingMetricMeasure.one_lt_doublingConst`,
  `IsStandingMetricMeasure.measure_singleton_eq_zero`,
  `IsStandingMetricMeasure.measure_univ_eq_top`, `IsStandingMetricMeasure.separableSpace`,
  `IsStandingMetricMeasure.secondCountableTopology`,
  `IsStandingMetricMeasure.isOpenPosMeasure`,
  `IsStandingMetricMeasure.isLocallyFiniteMeasure`, `IsStandingMetricMeasure.sigmaFinite`:
  structural consequences of the standing assumptions.
* `IteratedDoublingWith`, `IteratedReverseDoublingWith`,
  `IsStandingMetricMeasure.iteratedDoublingWith`,
  `IsStandingMetricMeasure.exists_iteratedDoubling`,
  `IsStandingMetricMeasure.iteratedReverseDoublingWith`,
  `IsStandingMetricMeasure.exists_iteratedReverseDoubling`, `sigma_le_Q`: quantitative iterated
  doubling and reverse doubling bounds and the inequality $\sigma \le Q$.
* `annulus`, `scaledAnnulus`, `IsStandingMetricMeasure.annuli_ball_comparison`,
  `IsStandingMetricMeasure.measure_scaledAnnulus_pos`,
  `IsStandingMetricMeasure.diam_scaledAnnulus_pos`, `diam_scaledAnnulus_le`,
  `IsStandingMetricMeasure.diam_scaledAnnulus_ge`, `annulus_diam_ge_of_preconnected`,
  `scaledAnnulusOverlapBound`, `scaledAnnulus_overlap_le`: $\kappa$-scaled annuli, measure and
  diameter bounds, and bounded overlap across dyadic scales.
* `instMetricSpaceNullMeasurableSpace`, `instOpensMeasurableSpaceNullMeasurableSpace`,
  `isStandingMetricMeasure_completion_of_isAddHaarMeasure`,
  `isStandingMetricMeasure_real_completion`, `isStandingMetricMeasure_euclidean_completion`:
  scoped completed-space instances and concrete witnesses on $\mathbb{R}$ and
  $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 2 (`e.preliminaries`):
  standing assumptions `(doubling)` and `(reverse doubling)`, iterated bounds
  `(iteration doubling)` and `(iteration reverse)`, $\sigma \le Q$, annuli $A_r(O)$ and
  $\Lambda A_r(O)$ with `(annuli ball comparison)`, preconnected diameter lower bound, and bounded
  annular overlap.
-/

@[expose] public section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_05037

/-! ### 1. Standing Metric Measure Assumptions -/

section StandingAssumptions

/-- Standing assumptions of a metric measure space with infinite diameter, positive finite open
balls, complete Borel measure `μ`, doubling constant `c_μ ≥ 1`, and reverse doubling constants
`0 < c_R < 1` and `κ > 1`. -/
class IsStandingMetricMeasure (c_μ c_R κ : ℝ) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) : Prop where
  /-- The measure `μ` is complete. -/
  isComplete : μ.IsComplete
  /-- The ambient metric space has infinite extended diameter. -/
  infinite_diam : Metric.ediam (Set.univ : Set X) = ⊤
  /-- Every open ball of positive radius has strictly positive finite measure. -/
  ball_pos_lt_top :
    ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤
  /-- The doubling constant satisfies `1 ≤ c_μ`. -/
  one_le_c_μ : 1 ≤ c_μ
  /-- Open-ball doubling with constant `c_μ`. -/
  doubling : ∀ (x : X) {r : ℝ}, 0 < r →
    μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r)
  /-- The reverse doubling constant `c_R` is strictly positive. -/
  c_R_pos : 0 < c_R
  /-- The reverse doubling constant `c_R` is strictly less than `1`. -/
  c_R_lt_one : c_R < 1
  /-- The reverse doubling scaling factor `κ` exceeds `1`. -/
  one_lt_κ : 1 < κ
  /-- Open-ball reverse doubling with constants `c_R` and `κ`. -/
  reverse_doubling : ∀ (x : X) {r : ℝ}, 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal c_R * μ (Metric.ball x (κ * r))

/-- Logical characterization of `IsStandingMetricMeasure`. -/
theorem isStandingMetricMeasure_iff {c_μ c_R κ : ℝ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} :
    IsStandingMetricMeasure c_μ c_R κ μ ↔
      μ.IsComplete ∧
      Metric.ediam (Set.univ : Set X) = ⊤ ∧
      (∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      1 ≤ c_μ ∧
      (∀ (x : X) {r : ℝ}, 0 < r →
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r)) ∧
      0 < c_R ∧ c_R < 1 ∧ 1 < κ ∧
      (∀ (x : X) {r : ℝ}, 0 < r →
        μ (Metric.ball x r) ≤ ENNReal.ofReal c_R * μ (Metric.ball x (κ * r))) :=
  ⟨fun h ↦ ⟨h.isComplete, h.infinite_diam, h.ball_pos_lt_top, h.one_le_c_μ, h.doubling,
      h.c_R_pos, h.c_R_lt_one, h.one_lt_κ, h.reverse_doubling⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

namespace IsStandingMetricMeasure

variable {c_μ c_R κ : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X}

/-- Any metric space with infinite diameter is nonempty. -/
lemma nonempty (h : IsStandingMetricMeasure c_μ c_R κ μ) : Nonempty X := by
  by_contra hempty
  have hsub : IsEmpty X := not_nonempty_iff.mp hempty
  have huniv : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
  have hdiam := h.infinite_diam
  simp [huniv] at hdiam

/-- Infinite diameter yields pairs of points at arbitrarily large finite distance. -/
lemma exists_dist_gt (h : IsStandingMetricMeasure c_μ c_R κ μ) (R : ℝ) :
    ∃ x y : X, R < dist x y := by
  by_contra! hle
  have hed : Metric.ediam (Set.univ : Set X) ≤ ENNReal.ofReal (max R 0) :=
    Metric.ediam_le_of_forall_dist_le fun x _ y _ ↦ (hle x y).trans (le_max_left R 0)
  rw [h.infinite_diam] at hed
  exact absurd (top_le_iff.mp hed) ENNReal.ofReal_ne_top

/-- Infinite diameter yields points arbitrarily far from any given basepoint `O`. -/
lemma exists_dist_gt_point (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) (R : ℝ) :
    ∃ x : X, R < dist x O := by
  obtain ⟨a, b, hab⟩ := h.exists_dist_gt (2 * max R 0)
  by_cases ha : max R 0 < dist a O
  · exact ⟨a, (le_max_left R 0).trans_lt ha⟩
  · have hbo : max R 0 < dist b O := by
      have htri := dist_triangle a O b
      rw [dist_comm O b] at htri
      linarith [not_lt.mp ha]
    exact ⟨b, (le_max_left R 0).trans_lt hbo⟩

/-- The doubling constant satisfies `0 < c_μ`. -/
lemma c_μ_pos (h : IsStandingMetricMeasure c_μ c_R κ μ) : 0 < c_μ :=
  zero_lt_one.trans_le h.one_le_c_μ

/-- The reverse doubling scaling factor satisfies `0 < κ`. -/
lemma κ_pos (h : IsStandingMetricMeasure c_μ c_R κ μ) : 0 < κ :=
  zero_lt_one.trans h.one_lt_κ

/-- Every open ball of positive radius has strictly positive measure. -/
lemma measure_ball_pos (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball x r) :=
  (h.ball_pos_lt_top x hr).1

/-- Every open ball of positive radius has finite measure. -/
lemma measure_ball_lt_top (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) < ⊤ :=
  (h.ball_pos_lt_top x hr).2

/-- Every open ball of positive radius has nonzero measure. -/
lemma measure_ball_ne_zero (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≠ 0 :=
  (h.measure_ball_pos x hr).ne'

/-- Every open ball of positive radius has non-infinite measure. -/
lemma measure_ball_ne_top (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≠ ⊤ :=
  (h.measure_ball_lt_top x hr).ne

/-- Every closed ball of positive radius has strictly positive measure. -/
lemma measure_closedBall_pos (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (Metric.closedBall x r) :=
  (h.measure_ball_pos x hr).trans_le (measure_mono Metric.ball_subset_closedBall)

/-- Every closed ball of positive radius has finite measure. -/
lemma measure_closedBall_lt_top (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) < ⊤ :=
  (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans_lt
    (h.measure_ball_lt_top x (by linarith : 0 < 2 * r))

/-- Every closed ball of positive radius has nonzero measure. -/
lemma measure_closedBall_ne_zero (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ 0 :=
  (h.measure_closedBall_pos x hr).ne'

/-- Every closed ball of positive radius has non-infinite measure. -/
lemma measure_closedBall_ne_top (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≠ ⊤ :=
  (h.measure_closedBall_lt_top x hr).ne

/-- Open-ball doubling inequality. -/
lemma measure_ball_two_mul_le (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r) :=
  h.doubling x hr

/-- Iterated dyadic open-ball doubling inequality. -/
theorem measure_ball_two_pow_mul_le (h : IsStandingMetricMeasure c_μ c_R κ μ) (k : ℕ) (x : X)
    {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x ((2 : ℝ) ^ k * r)) ≤ ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrad : (2 : ℝ) ^ (k + 1) * r = 2 * ((2 : ℝ) ^ k * r) := by ring
    calc μ (Metric.ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (Metric.ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [hrad]
      _ ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ((2 : ℝ) ^ k * r)) :=
          h.doubling x (by positivity)
      _ ≤ ENNReal.ofReal c_μ * (ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r)) :=
          mul_le_mul_right ih _
      _ = (ENNReal.ofReal c_μ * ENNReal.ofReal (c_μ ^ k)) * μ (Metric.ball x r) := by ring
      _ = ENNReal.ofReal (c_μ ^ (k + 1)) * μ (Metric.ball x r) := by
          rw [← ENNReal.ofReal_mul h.c_μ_pos.le, ← pow_succ']

/-- Open-ball reverse doubling inequality. -/
lemma measure_ball_le_reverse (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) ≤ ENNReal.ofReal c_R * μ (Metric.ball x (κ * r)) :=
  h.reverse_doubling x hr

/-- Iterated `κ`-adic reverse doubling inequality. -/
theorem measure_ball_le_reverse_pow (h : IsStandingMetricMeasure c_μ c_R κ μ) (k : ℕ) (x : X)
    {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (c_R ^ k) * μ (Metric.ball x (κ ^ k * r)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hκ : 0 < κ := h.κ_pos
    have hrad : κ ^ (k + 1) * r = κ ^ k * (κ * r) := by ring
    calc μ (Metric.ball x r)
      _ ≤ ENNReal.ofReal c_R * μ (Metric.ball x (κ * r)) := h.reverse_doubling x hr
      _ ≤ ENNReal.ofReal c_R * (ENNReal.ofReal (c_R ^ k) * μ (Metric.ball x (κ ^ k * (κ * r)))) :=
          mul_le_mul_right (ih (by positivity)) _
      _ = (ENNReal.ofReal c_R * ENNReal.ofReal (c_R ^ k)) *
            μ (Metric.ball x (κ ^ (k + 1) * r)) := by
          rw [hrad]; ring
      _ = ENNReal.ofReal (c_R ^ (k + 1)) * μ (Metric.ball x (κ ^ (k + 1) * r)) := by
          rw [← ENNReal.ofReal_mul h.c_R_pos.le, ← pow_succ']

/-- Bridge to Layer 3 `MeasureTheory.IsDoublingMeasureWith` with constant `c_μ ^ 2`. -/
theorem isDoublingMeasureWith (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    MeasureTheory.IsDoublingMeasureWith (⟨c_μ ^ 2, sq_nonneg c_μ⟩ : ℝ≥0) μ := by
  let K : ℝ≥0 := ⟨c_μ, h.c_μ_pos.le⟩
  have hK : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ (K : ℝ≥0∞) * μ (Metric.ball x r) := fun x _ hr ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact h.doubling x hr
  have hsq : K ^ 2 = (⟨c_μ ^ 2, sq_nonneg c_μ⟩ : ℝ≥0) := Subtype.ext (NNReal.coe_pow K 2)
  rw [← hsq]
  exact MeasureTheory.isDoublingMeasureWith_of_ball_two_mul_le hK

/-- Bridge to Layer 3 `MeasureTheory.IsDoublingMeasure`. -/
theorem isDoublingMeasure (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    MeasureTheory.IsDoublingMeasure μ :=
  h.isDoublingMeasureWith.isDoublingMeasure

/-- Bridge to Layer 3 `MeasureTheory.IsDoublingMetricMeasureWith` with constant `c_μ ^ 2`. -/
theorem isDoublingMetricMeasureWith (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    MeasureTheory.IsDoublingMetricMeasureWith (c_μ ^ 2) μ := by
  refine ⟨one_le_pow₀ h.one_le_c_μ, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact h.measure_closedBall_pos x (by positivity)
  · have hsub1 : Metric.closedBall x (2 * r) ⊆ Metric.ball x (2 * (2 * r)) :=
      Metric.closedBall_subset_ball (by linarith)
    have hsub2 : Metric.ball x r ⊆ Metric.closedBall x r := Metric.ball_subset_closedBall
    calc μ (Metric.closedBall x (2 * r))
      _ ≤ μ (Metric.ball x (2 * (2 * r))) := measure_mono hsub1
      _ ≤ ENNReal.ofReal c_μ * μ (Metric.ball x (2 * r)) := h.doubling x (by positivity)
      _ ≤ ENNReal.ofReal c_μ * (ENNReal.ofReal c_μ * μ (Metric.ball x r)) :=
          mul_le_mul_right (h.doubling x hr) _
      _ ≤ ENNReal.ofReal c_μ * (ENNReal.ofReal c_μ * μ (Metric.closedBall x r)) :=
          mul_le_mul_right (mul_le_mul_right (measure_mono hsub2) _) _
      _ = ENNReal.ofReal (c_μ ^ 2) * μ (Metric.closedBall x r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h.c_μ_pos.le, sq]
  · exact h.measure_closedBall_lt_top x hr

/-- Bridge to Layer 3 `MeasureTheory.IsDoublingMetricMeasure`. -/
theorem isDoublingMetricMeasure (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    MeasureTheory.IsDoublingMetricMeasure μ :=
  h.isDoublingMetricMeasureWith.isDoublingMetricMeasure

/-! ### 2. Consequences of Standing Assumptions -/

/-- Under the standing assumptions, the doubling constant must satisfy `1 < c_μ`. -/
theorem one_lt_doublingConst (h : IsStandingMetricMeasure c_μ c_R κ μ) : 1 < c_μ := by
  rcases h.one_le_c_μ.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨x⟩ := h.nonempty
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt κ one_lt_two
    have hsub : Metric.ball x (κ * 1) ⊆ Metric.ball x ((2 : ℝ) ^ m * 1) :=
      Metric.ball_subset_ball (by nlinarith)
    have hdoub := h.measure_ball_two_pow_mul_le m x zero_lt_one
    rw [← heq, one_pow, ENNReal.ofReal_one, one_mul] at hdoub
    have hle : μ (Metric.ball x 1) ≤ ENNReal.ofReal c_R * μ (Metric.ball x 1) := calc
      μ (Metric.ball x 1) ≤ ENNReal.ofReal c_R * μ (Metric.ball x (κ * 1)) :=
          h.reverse_doubling x zero_lt_one
      _ ≤ ENNReal.ofReal c_R * μ (Metric.ball x ((2 : ℝ) ^ m * 1)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal c_R * μ (Metric.ball x 1) := mul_le_mul_right hdoub _
    have hcR : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c_R := by
      have h1 : (1 : ℝ≥0∞) * μ (Metric.ball x 1) ≤ ENNReal.ofReal c_R * μ (Metric.ball x 1) := by
        simpa [one_mul] using hle
      exact (ENNReal.mul_le_mul_iff_left (h.measure_ball_ne_zero x zero_lt_one)
        (h.measure_ball_ne_top x zero_lt_one)).mp h1
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff h.c_R_pos.le] at hcR
    linarith [h.c_R_lt_one]

/-- Every singleton has measure zero under the standing assumptions. -/
theorem measure_singleton_eq_zero (h : IsStandingMetricMeasure c_μ c_R κ μ) (x : X) :
    μ {x} = 0 := by
  have hκ_pos : 0 < κ := h.κ_pos
  have hbound : ∀ k : ℕ, μ {x} ≤ (ENNReal.ofReal c_R) ^ k * μ (Metric.ball x 1) := by
    intro k
    have hκk : 0 < κ ^ k := pow_pos hκ_pos k
    have hinv_pos : 0 < (κ ^ k)⁻¹ := inv_pos.mpr hκk
    have hsub : ({x} : Set X) ⊆ Metric.ball x (κ ^ k)⁻¹ := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, Metric.mem_ball, dist_self]
      exact hinv_pos
    have hrev := h.measure_ball_le_reverse_pow k x hinv_pos
    rw [mul_inv_cancel₀ hκk.ne'] at hrev
    have hpow : ENNReal.ofReal (c_R ^ k) = (ENNReal.ofReal c_R) ^ k :=
      ENNReal.ofReal_pow h.c_R_pos.le k
    rw [hpow] at hrev
    exact (measure_mono hsub).trans hrev
  have htend_pow : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal c_R) ^ k) atTop (𝓝 0) := by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.c_R_pos.le |>.mpr h.c_R_lt_one
  have htend : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal c_R) ^ k * μ (Metric.ball x 1))
      atTop (𝓝 (0 * μ (Metric.ball x 1))) :=
    ENNReal.Tendsto.mul_const htend_pow (Or.inr (h.measure_ball_ne_top x zero_lt_one))
  rw [zero_mul] at htend
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound) bot_le

/-- The ambient space has infinite total measure under the standing assumptions. -/
theorem measure_univ_eq_top (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    μ (Set.univ : Set X) = ⊤ := by
  obtain ⟨x⟩ := h.nonempty
  by_contra hne
  have hbound : ∀ k : ℕ,
      μ (Metric.ball x 1) ≤ (ENNReal.ofReal c_R) ^ k * μ (Set.univ : Set X) := by
    intro k
    have hrev := h.measure_ball_le_reverse_pow k x zero_lt_one
    rw [mul_one, ENNReal.ofReal_pow h.c_R_pos.le k] at hrev
    exact hrev.trans (mul_le_mul_right (measure_mono (Set.subset_univ _)) _)
  have htend_pow : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal c_R) ^ k) atTop (𝓝 0) := by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.c_R_pos.le |>.mpr h.c_R_lt_one
  have htend : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal c_R) ^ k * μ (Set.univ : Set X))
      atTop (𝓝 (0 * μ (Set.univ : Set X))) :=
    ENNReal.Tendsto.mul_const htend_pow (Or.inr hne)
  rw [zero_mul] at htend
  have hle : μ (Metric.ball x 1) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
  exact (h.measure_ball_pos x zero_lt_one).not_ge hle

/-- A metric space satisfying the standing assumptions is metric doubling. -/
theorem metric_isDoubling (h : IsStandingMetricMeasure c_μ c_R κ μ) : Metric.IsDoubling X := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toMetricIsDoubling μ

/-- A metric space satisfying the standing assumptions is separable. -/
theorem separableSpace (h : IsStandingMetricMeasure c_μ c_R κ μ) : SeparableSpace X := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toSeparableSpace μ

/-- A metric space satisfying the standing assumptions is second countable. -/
theorem secondCountableTopology (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    SecondCountableTopology X := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toSecondCountableTopology μ

/-- Under the standing assumptions, `μ` is positive on nonempty open sets. -/
theorem isOpenPosMeasure (h : IsStandingMetricMeasure c_μ c_R κ μ) : μ.IsOpenPosMeasure := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toIsOpenPosMeasure μ

/-- Under the standing assumptions, `μ` is locally finite. -/
theorem isLocallyFiniteMeasure (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    IsLocallyFiniteMeasure μ := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toIsLocallyFiniteMeasure μ

/-- Under the standing assumptions, `μ` is $\sigma$-finite. -/
theorem sigmaFinite (h : IsStandingMetricMeasure c_μ c_R κ μ) : SigmaFinite μ := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toSigmaFinite μ

/-- Under the standing assumptions, if `X` is metrically complete then it is proper. -/
theorem properSpace [CompleteSpace X] (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    ProperSpace X := by
  have : MeasureTheory.IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact MeasureTheory.IsDoublingMetricMeasure.toProperSpace μ

end IsStandingMetricMeasure

end StandingAssumptions

/-! ### 3. Iterated Doubling and Reverse Doubling -/

section IteratedBounds

/-- Quantitative iterated doubling condition: `0 < c_Q`, `0 < Q`, and
`ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) * μ (ball x r₀) ≤ μ (ball y r)` whenever
`0 < r < r₀` and `y ∈ ball x r₀`. -/
def IteratedDoublingWith (c_Q Q : ℝ) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  0 < c_Q ∧ 0 < Q ∧
    ∀ (x y : X) {r r₀ : ℝ}, 0 < r → r < r₀ → y ∈ Metric.ball x r₀ →
      ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) * μ (Metric.ball x r₀) ≤
        μ (Metric.ball y r)

/-- Definitional unfolding of `IteratedDoublingWith`. -/
lemma iteratedDoublingWith_def (c_Q Q : ℝ) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IteratedDoublingWith c_Q Q μ =
      (0 < c_Q ∧ 0 < Q ∧
        ∀ (x y : X) {r r₀ : ℝ}, 0 < r → r < r₀ → y ∈ Metric.ball x r₀ →
          ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) * μ (Metric.ball x r₀) ≤
            μ (Metric.ball y r)) :=
  rfl

/-- Logical characterization of `IteratedDoublingWith`. -/
@[simp, grind =]
lemma iteratedDoublingWith_iff {c_Q Q : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    IteratedDoublingWith c_Q Q μ ↔
      0 < c_Q ∧ 0 < Q ∧
        ∀ (x y : X) {r r₀ : ℝ}, 0 < r → r < r₀ → y ∈ Metric.ball x r₀ →
          ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) * μ (Metric.ball x r₀) ≤
            μ (Metric.ball y r) :=
  Iff.rfl

namespace IteratedDoublingWith

variable {c_Q Q : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Positivity of the iterated doubling prefactor `c_Q`. -/
lemma c_Q_pos (h : IteratedDoublingWith c_Q Q μ) : 0 < c_Q := h.1

/-- Positivity of the iterated doubling exponent `Q`. -/
lemma Q_pos (h : IteratedDoublingWith c_Q Q μ) : 0 < Q := h.2.1

/-- Quantitative ball-volume lower bound from `IteratedDoublingWith`. -/
lemma le_measure_ball (h : IteratedDoublingWith c_Q Q μ) (x y : X) {r r₀ : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hy : y ∈ Metric.ball x r₀) :
    ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) * μ (Metric.ball x r₀) ≤
      μ (Metric.ball y r) :=
  h.2.2 x y hr hrr₀ hy

/-- Rearranged upper bound on `μ (ball x r₀)` in terms of `μ (ball y r)` from
`IteratedDoublingWith`. -/
theorem measure_ball_le (h : IteratedDoublingWith c_Q Q μ) (x y : X) {r r₀ : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hy : y ∈ Metric.ball x r₀) :
    μ (Metric.ball x r₀) ≤
      ENNReal.ofReal c_Q⁻¹ * ENNReal.ofReal ((r₀ / r) ^ Q) * μ (Metric.ball y r) := by
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  have hratio_pos : 0 < r / r₀ := div_pos hr hr₀
  have hpow_pos : 0 < (r / r₀) ^ Q := Real.rpow_pos_of_pos hratio_pos Q
  have hc_pos : 0 < c_Q := h.c_Q_pos
  let a : ℝ≥0∞ := ENNReal.ofReal (c_Q * (r / r₀) ^ Q)
  let ainv : ℝ≥0∞ := ENNReal.ofReal (c_Q⁻¹ * (r₀ / r) ^ Q)
  have ha_mul : ainv * a = 1 := by
    dsimp only [a, ainv]
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hreal : c_Q⁻¹ * (r₀ / r) ^ Q * (c_Q * (r / r₀) ^ Q) = 1 := by
      have hinv : (r₀ / r) ^ Q = ((r / r₀) ^ Q)⁻¹ := by
        rw [← Real.inv_rpow hratio_pos.le, inv_div]
      rw [hinv]
      field_simp [hc_pos.ne', hpow_pos.ne']
    rw [hreal, ENNReal.ofReal_one]
  have ha_eq : ENNReal.ofReal c_Q * ENNReal.ofReal ((r / r₀) ^ Q) = a := by
    rw [← ENNReal.ofReal_mul hc_pos.le]
  have hainv_eq : ENNReal.ofReal c_Q⁻¹ * ENNReal.ofReal ((r₀ / r) ^ Q) = ainv := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
  have hle := h.le_measure_ball x y hr hrr₀ hy
  rw [ha_eq] at hle
  calc μ (Metric.ball x r₀)
    _ = (ainv * a) * μ (Metric.ball x r₀) := by rw [ha_mul, one_mul]
    _ = ainv * (a * μ (Metric.ball x r₀)) := mul_assoc _ _ _
    _ ≤ ainv * μ (Metric.ball y r) := mul_le_mul_right hle ainv
    _ = ENNReal.ofReal c_Q⁻¹ * ENNReal.ofReal ((r₀ / r) ^ Q) * μ (Metric.ball y r) := by
        rw [hainv_eq]

end IteratedDoublingWith

/-- Quantitative iterated reverse doubling condition: `0 < c_σ`, `0 < σ`, and
`μ (ball x r) ≤ ENNReal.ofReal c_σ * ENNReal.ofReal ((r / r₀) ^ σ) * μ (ball x r₀)` whenever
`0 < r < r₀`. -/
def IteratedReverseDoublingWith (c_σ σ : ℝ) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  0 < c_σ ∧ 0 < σ ∧
    ∀ (x : X) {r r₀ : ℝ}, 0 < r → r < r₀ →
      μ (Metric.ball x r) ≤
        ENNReal.ofReal c_σ * ENNReal.ofReal ((r / r₀) ^ σ) * μ (Metric.ball x r₀)

/-- Definitional unfolding of `IteratedReverseDoublingWith`. -/
lemma iteratedReverseDoublingWith_def (c_σ σ : ℝ) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    IteratedReverseDoublingWith c_σ σ μ =
      (0 < c_σ ∧ 0 < σ ∧
        ∀ (x : X) {r r₀ : ℝ}, 0 < r → r < r₀ →
          μ (Metric.ball x r) ≤
            ENNReal.ofReal c_σ * ENNReal.ofReal ((r / r₀) ^ σ) * μ (Metric.ball x r₀)) :=
  rfl

/-- Logical characterization of `IteratedReverseDoublingWith`. -/
@[simp, grind =]
lemma iteratedReverseDoublingWith_iff {c_σ σ : ℝ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} :
    IteratedReverseDoublingWith c_σ σ μ ↔
      0 < c_σ ∧ 0 < σ ∧
        ∀ (x : X) {r r₀ : ℝ}, 0 < r → r < r₀ →
          μ (Metric.ball x r) ≤
            ENNReal.ofReal c_σ * ENNReal.ofReal ((r / r₀) ^ σ) * μ (Metric.ball x r₀) :=
  Iff.rfl

namespace IteratedReverseDoublingWith

variable {c_σ σ : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Positivity of the iterated reverse doubling constant `c_σ`. -/
lemma c_σ_pos (h : IteratedReverseDoublingWith c_σ σ μ) : 0 < c_σ := h.1

/-- Positivity of the iterated reverse doubling exponent `σ`. -/
lemma σ_pos (h : IteratedReverseDoublingWith c_σ σ μ) : 0 < σ := h.2.1

/-- Quantitative ball-volume upper bound from `IteratedReverseDoublingWith`. -/
lemma measure_ball_le (h : IteratedReverseDoublingWith c_σ σ μ) (x : X) {r r₀ : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) :
    μ (Metric.ball x r) ≤
      ENNReal.ofReal c_σ * ENNReal.ofReal ((r / r₀) ^ σ) * μ (Metric.ball x r₀) :=
  h.2.2 x hr hrr₀

end IteratedReverseDoublingWith

namespace IsStandingMetricMeasure

variable {c_μ c_R κ : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X}

/-- Explicit iterated doubling condition with exponent `Q = Real.logb 2 c_μ` and constant
`c_Q = (c_μ ^ 2)⁻¹`. -/
theorem iteratedDoublingWith (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    IteratedDoublingWith (c_μ ^ 2)⁻¹ (Real.logb 2 c_μ) μ := by
  have hc_lt : 1 < c_μ := h.one_lt_doublingConst
  have hc_pos : 0 < c_μ := h.c_μ_pos
  have hQ_pos : 0 < Real.logb 2 c_μ := Real.logb_pos one_lt_two hc_lt
  refine ⟨by positivity, hQ_pos, fun x y {r r₀} hr hrr₀ hy ↦ ?_⟩
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  have hratio_gt : 1 < r₀ / r := (one_lt_div hr).mpr hrr₀
  have hlog_pos : 0 < Real.logb 2 (r₀ / r) := Real.logb_pos one_lt_two hratio_gt
  let m : ℕ := ⌊Real.logb 2 (r₀ / r)⌋₊
  have hm_le : (m : ℝ) ≤ Real.logb 2 (r₀ / r) := Nat.floor_le hlog_pos.le
  have hlt_m1 : Real.logb 2 (r₀ / r) < ((m : ℝ) + 1) := Nat.lt_floor_add_one _
  have h2m_le : (2 : ℝ) ^ m ≤ r₀ / r := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp hm_le
  have hlt_2m1 : r₀ / r < (2 : ℝ) ^ (m + 1) := by
    have hrpow : r₀ / r < (2 : ℝ) ^ ((m : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mp hlt_m1
    simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using hrpow
  have hr0_lt : 2 * r₀ < (2 : ℝ) ^ (m + 2) * r := by
    have hmul : (r₀ / r) * (2 * r) < (2 : ℝ) ^ (m + 1) * (2 * r) :=
      mul_lt_mul_of_pos_right hlt_2m1 (by positivity)
    have hpow : (2 : ℝ) ^ (m + 1) * (2 * r) = (2 : ℝ) ^ (m + 2) * r := by
      rw [pow_succ]; ring
    rw [mul_comm 2 r, ← mul_assoc, div_mul_cancel₀ _ hr.ne', mul_comm r₀ 2] at hmul
    linarith [hpow]
  have hsub : Metric.ball x r₀ ⊆ Metric.ball y ((2 : ℝ) ^ (m + 2) * r) := by
    intro z hz
    rw [Metric.mem_ball] at hz hy ⊢
    have htri : dist z y ≤ dist z x + dist x y := dist_triangle z x y
    rw [dist_comm x y] at htri
    linarith
  have hdoub : μ (Metric.ball x r₀) ≤
      ENNReal.ofReal (c_μ ^ (m + 2)) * μ (Metric.ball y r) :=
    (measure_mono hsub).trans (h.measure_ball_two_pow_mul_le (m + 2) y hr)
  have h2Q : (2 : ℝ) ^ Real.logb 2 c_μ = c_μ :=
    Real.rpow_logb zero_lt_two (by norm_num) hc_pos
  have hcm_le : c_μ ^ m ≤ (r₀ / r) ^ Real.logb 2 c_μ := by
    calc c_μ ^ m
      _ = ((2 : ℝ) ^ Real.logb 2 c_μ) ^ m := by rw [h2Q]
      _ = ((2 : ℝ) ^ m) ^ Real.logb 2 c_μ := by
          rw [← Real.rpow_natCast _ m, ← Real.rpow_natCast _ m,
            ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two]
      _ ≤ (r₀ / r) ^ Real.logb 2 c_μ := Real.rpow_le_rpow (by positivity) h2m_le hQ_pos.le
  have hfactor : ENNReal.ofReal ((c_μ ^ 2)⁻¹ * (r / r₀) ^ Real.logb 2 c_μ) *
      ENNReal.ofReal (c_μ ^ (m + 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv_pow : (r / r₀) ^ Real.logb 2 c_μ = ((r₀ / r) ^ Real.logb 2 c_μ)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hinv_pow, show c_μ ^ (m + 2) = c_μ ^ 2 * c_μ ^ m by ring]
    have hdiv : ((r₀ / r) ^ Real.logb 2 c_μ)⁻¹ * c_μ ^ m ≤ 1 := by
      rw [inv_mul_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
      exact hcm_le
    calc (c_μ ^ 2)⁻¹ * ((r₀ / r) ^ Real.logb 2 c_μ)⁻¹ * (c_μ ^ 2 * c_μ ^ m)
      _ = ((c_μ ^ 2)⁻¹ * c_μ ^ 2) * (((r₀ / r) ^ Real.logb 2 c_μ)⁻¹ * c_μ ^ m) := by ring
      _ = 1 * (((r₀ / r) ^ Real.logb 2 c_μ)⁻¹ * c_μ ^ m) := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')]
      _ ≤ 1 := by linarith
  calc ENNReal.ofReal (c_μ ^ 2)⁻¹ * ENNReal.ofReal ((r / r₀) ^ Real.logb 2 c_μ) *
        μ (Metric.ball x r₀)
    _ = ENNReal.ofReal ((c_μ ^ 2)⁻¹ * (r / r₀) ^ Real.logb 2 c_μ) * μ (Metric.ball x r₀) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((c_μ ^ 2)⁻¹ * (r / r₀) ^ Real.logb 2 c_μ) *
          (ENNReal.ofReal (c_μ ^ (m + 2)) * μ (Metric.ball y r)) := mul_le_mul_right hdoub _
    _ = (ENNReal.ofReal ((c_μ ^ 2)⁻¹ * (r / r₀) ^ Real.logb 2 c_μ) *
          ENNReal.ofReal (c_μ ^ (m + 2))) * μ (Metric.ball y r) := by ring
    _ ≤ 1 * μ (Metric.ball y r) := mul_le_mul_left hfactor _
    _ = μ (Metric.ball y r) := one_mul _

/-- Existence of quantitative iterated doubling constants under the standing assumptions. -/
theorem exists_iteratedDoubling (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    ∃ c_Q Q : ℝ, IteratedDoublingWith c_Q Q μ :=
  ⟨(c_μ ^ 2)⁻¹, Real.logb 2 c_μ, h.iteratedDoublingWith⟩

/-- Explicit iterated reverse doubling condition with exponent `σ = -Real.logb κ c_R` and constant
`c_σ = c_R⁻¹`. -/
theorem iteratedReverseDoublingWith (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    IteratedReverseDoublingWith c_R⁻¹ (-Real.logb κ c_R) μ := by
  have hκ : 1 < κ := h.one_lt_κ
  have hcR_pos : 0 < c_R := h.c_R_pos
  have hcR_lt : c_R < 1 := h.c_R_lt_one
  have hσ_pos : 0 < -Real.logb κ c_R := neg_pos.mpr (Real.logb_neg hκ hcR_pos hcR_lt)
  refine ⟨inv_pos.mpr hcR_pos, hσ_pos, fun x {r r₀} hr hrr₀ ↦ ?_⟩
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  have hratio_gt : 1 < r₀ / r := (one_lt_div hr).mpr hrr₀
  have hlog_pos : 0 < Real.logb κ (r₀ / r) := Real.logb_pos hκ hratio_gt
  let k : ℕ := ⌊Real.logb κ (r₀ / r)⌋₊
  have hk_le : (k : ℝ) ≤ Real.logb κ (r₀ / r) := Nat.floor_le hlog_pos.le
  have hlt_k1 : Real.logb κ (r₀ / r) < ((k : ℝ) + 1) := Nat.lt_floor_add_one _
  have hκk_le : κ ^ k ≤ r₀ / r := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le hκ (by positivity)).mp hk_le
  have hlt_κk1 : r₀ / r < κ ^ (k + 1) := by
    have hrpow : r₀ / r < κ ^ ((k : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow hκ (by positivity)).mp hlt_k1
    simpa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using hrpow
  have hκk_r_le : κ ^ k * r ≤ r₀ := (le_div_iff₀ hr).mp hκk_le
  have hsub : Metric.ball x (κ ^ k * r) ⊆ Metric.ball x r₀ := Metric.ball_subset_ball hκk_r_le
  have hrev := (h.measure_ball_le_reverse_pow k x hr).trans
    (mul_le_mul_right (measure_mono hsub) _)
  have hκσ : κ ^ (-Real.logb κ c_R) = c_R⁻¹ := by
    rw [Real.rpow_neg h.κ_pos.le, Real.rpow_logb h.κ_pos hκ.ne' hcR_pos]
  have hpow_le : c_R ^ (k + 1) ≤ (r / r₀) ^ (-Real.logb κ c_R) := by
    have hinv_lt : (κ ^ (k + 1))⁻¹ ≤ r / r₀ := by
      have h1 : (κ ^ (k + 1))⁻¹ < (r₀ / r)⁻¹ :=
        inv_strictAnti₀ (by positivity) hlt_κk1
      rw [inv_div] at h1
      exact h1.le
    calc c_R ^ (k + 1)
      _ = (c_R⁻¹)⁻¹ ^ (k + 1) := by rw [inv_inv]
      _ = ((κ ^ (-Real.logb κ c_R))⁻¹) ^ (k + 1) := by rw [hκσ]
      _ = ((κ ^ (-Real.logb κ c_R)) ^ ((k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast, Real.inv_rpow (Real.rpow_nonneg h.κ_pos.le _)]
      _ = (κ ^ (-Real.logb κ c_R * ((k + 1 : ℕ) : ℝ)))⁻¹ := by
          rw [← Real.rpow_mul h.κ_pos.le]
      _ = (κ ^ (((k + 1 : ℕ) : ℝ) * (-Real.logb κ c_R)))⁻¹ := by rw [mul_comm]
      _ = ((κ ^ (k + 1)) ^ (-Real.logb κ c_R))⁻¹ := by
          rw [Real.rpow_mul h.κ_pos.le, Real.rpow_natCast]
      _ = ((κ ^ (k + 1))⁻¹) ^ (-Real.logb κ c_R) := by
          rw [Real.inv_rpow (pow_nonneg h.κ_pos.le _)]
      _ ≤ (r / r₀) ^ (-Real.logb κ c_R) :=
          Real.rpow_le_rpow (by positivity) hinv_lt hσ_pos.le
  have hcRk_le : ENNReal.ofReal (c_R ^ k) ≤ ENNReal.ofReal c_R⁻¹ *
      ENNReal.ofReal ((r / r₀) ^ (-Real.logb κ c_R)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcR_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hcR_pos.le)
    have hcancel : c_R⁻¹ * c_R ^ (k + 1) = c_R ^ k := by
      rw [pow_succ']; field_simp [hcR_pos.ne']
    rwa [hcancel] at hmul
  exact hrev.trans (mul_le_mul_left hcRk_le _)

/-- Existence of quantitative iterated reverse doubling constants under the standing assumptions. -/
theorem exists_iteratedReverseDoubling (h : IsStandingMetricMeasure c_μ c_R κ μ) :
    ∃ c_σ σ : ℝ, IteratedReverseDoublingWith c_σ σ μ :=
  ⟨c_R⁻¹, -Real.logb κ c_R, h.iteratedReverseDoublingWith⟩

end IsStandingMetricMeasure

/-- For any metric measure space with a ball `ball x 1` of positive finite measure, any iterated
reverse doubling exponent `σ` is bounded above by any iterated doubling exponent `Q`. -/
theorem sigma_le_Q {c_Q Q c_σ σ : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hQ : IteratedDoublingWith c_Q Q μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) (x : X) (hpos : 0 < μ (Metric.ball x 1))
    (hfin : μ (Metric.ball x 1) < ⊤) : σ ≤ Q := by
  by_contra! hlt
  have hr_bound : ∀ n : ℕ, c_Q / c_σ ≤ ((n + 2 : ℝ)) ^ (-(σ - Q)) := by
    intro n
    let r : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hr_pos : 0 < r := inv_pos.mpr hn2_pos
    have hr_lt_one : r < 1 := by
      dsimp only [r]
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast (by omega : 1 < n + 2)
    have hlow := hQ.le_measure_ball x x hr_pos hr_lt_one (Metric.mem_ball_self zero_lt_one)
    have hup := hσ.measure_ball_le x hr_pos hr_lt_one
    have hcomb := hlow.trans hup
    rw [div_one, ← ENNReal.ofReal_mul hQ.c_Q_pos.le,
      ← ENNReal.ofReal_mul hσ.c_σ_pos.le] at hcomb
    have henn := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin.ne).mp hcomb
    have hcσ_nonneg : 0 ≤ c_σ := hσ.c_σ_pos.le
    have hr_nonneg : 0 ≤ r := hr_pos.le
    have hreal : c_Q * r ^ Q ≤ c_σ * r ^ σ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
    have hdiv : c_Q / c_σ ≤ r ^ σ / r ^ Q := by
      rw [div_le_div_iff₀ hσ.c_σ_pos (Real.rpow_pos_of_pos hr_pos Q)]
      linarith
    have hpow_eq : r ^ σ / r ^ Q = ((n + 2 : ℝ)) ^ (-(σ - Q)) := by
      rw [← Real.rpow_sub hr_pos]
      dsimp only [r]
      push_cast
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact hdiv.trans_eq hpow_eq
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)) ^ (-(σ - Q))) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp h1
  have hle0 : c_Q / c_σ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hr_bound
  exact (div_pos hQ.c_Q_pos hσ.c_σ_pos).not_ge hle0

/-- Under the standing assumptions, every iterated reverse doubling exponent `σ` satisfies `σ ≤ Q`
for every iterated doubling exponent `Q`. -/
theorem IsStandingMetricMeasure.sigma_le_Q {c_μ c_R κ c_Q Q c_σ σ : ℝ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (hQ : IteratedDoublingWith c_Q Q μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) : σ ≤ Q := by
  obtain ⟨x⟩ := h.nonempty
  exact Papers.arxiv_2506_05037.sigma_le_Q hQ hσ x (h.measure_ball_pos x zero_lt_one)
    (h.measure_ball_lt_top x zero_lt_one)

end IteratedBounds

/-! ### 4. Annuli and Their Properties -/

section Annuli

/-- Unscaled `κ`-annulus centered at `O` of inner radius `r` and outer radius `κ * r`. -/
noncomputable def annulus {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) : Set X :=
  Metric.ball O (κ * r) \ Metric.ball O r

/-- `Λ`-scaled `κ`-annulus centered at `O` of inner radius `r / Λ` and outer radius `Λ * κ * r`. -/
noncomputable def scaledAnnulus {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) : Set X :=
  Metric.ball O (Λ * κ * r) \ Metric.ball O (r / Λ)

/-- Definitional unfolding of `annulus`. -/
lemma annulus_def {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    annulus κ O r = Metric.ball O (κ * r) \ Metric.ball O r :=
  rfl

/-- Definitional unfolding of `scaledAnnulus`. -/
lemma scaledAnnulus_def {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    scaledAnnulus κ Λ O r = Metric.ball O (Λ * κ * r) \ Metric.ball O (r / Λ) :=
  rfl

/-- Membership characterization for `annulus`. -/
@[simp, grind =]
lemma mem_annulus_iff {X : Type*} [MetricSpace X] {κ : ℝ} {O x : X} {r : ℝ} :
    x ∈ annulus κ O r ↔ dist x O < κ * r ∧ r ≤ dist x O := by
  simp [annulus]

/-- Membership characterization for `scaledAnnulus`. -/
@[simp, grind =]
lemma mem_scaledAnnulus_iff {X : Type*} [MetricSpace X] {κ Λ : ℝ} {O x : X} {r : ℝ} :
    x ∈ scaledAnnulus κ Λ O r ↔ dist x O < Λ * κ * r ∧ r / Λ ≤ dist x O := by
  simp [scaledAnnulus]

/-- The unscaled annulus coincides with `scaledAnnulus κ 1 O r`. -/
lemma annulus_eq_scaledAnnulus_one {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    annulus κ O r = scaledAnnulus κ 1 O r := by
  simp [annulus, scaledAnnulus]

/-- Containment `annulus κ O r ⊆ scaledAnnulus κ Λ O r` when `0 ≤ κ`, `0 ≤ r`, and `1 ≤ Λ`. -/
lemma annulus_subset_scaledAnnulus {X : Type*} [MetricSpace X] {κ Λ r : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 ≤ r) (hΛ : 1 ≤ Λ) (O : X) :
    annulus κ O r ⊆ scaledAnnulus κ Λ O r := by
  intro x hx
  rw [mem_annulus_iff] at hx
  rw [mem_scaledAnnulus_iff]
  refine ⟨hx.1.trans_le ?_, (div_le_self hr hΛ).trans hx.2⟩
  have h1 : κ * r ≤ Λ * (κ * r) := le_mul_of_one_le_left (mul_nonneg hκ hr) hΛ
  linarith [mul_assoc Λ κ r]

/-- Monotonicity of `scaledAnnulus` in `Λ` for `0 < Λ₁ ≤ Λ₂`, `0 ≤ κ`, and `0 ≤ r`. -/
lemma scaledAnnulus_mono {X : Type*} [MetricSpace X] {κ Λ₁ Λ₂ r : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 ≤ r) (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ ≤ Λ₂) (O : X) :
    scaledAnnulus κ Λ₁ O r ⊆ scaledAnnulus κ Λ₂ O r := by
  intro x hx
  rw [mem_scaledAnnulus_iff] at hx ⊢
  refine ⟨hx.1.trans_le ?_, (div_le_div_of_nonneg_left hr hΛ₁ hΛ).trans hx.2⟩
  have hkr : 0 ≤ κ * r := mul_nonneg hκ hr
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hΛ hkr

/-- `annulus κ O r` is contained in the outer ball `Metric.ball O (κ * r)`. -/
lemma annulus_subset_ball {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    annulus κ O r ⊆ Metric.ball O (κ * r) :=
  Set.sdiff_subset

/-- `scaledAnnulus κ Λ O r` is contained in the outer ball `Metric.ball O (Λ * κ * r)`. -/
lemma scaledAnnulus_subset_ball {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    scaledAnnulus κ Λ O r ⊆ Metric.ball O (Λ * κ * r) :=
  Set.sdiff_subset

/-- Every unscaled annulus is measurable when open sets are measurable. -/
lemma measurableSet_annulus {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    MeasurableSet (annulus κ O r) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- Every scaled annulus is measurable when open sets are measurable. -/
lemma measurableSet_scaledAnnulus {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    MeasurableSet (scaledAnnulus κ Λ O r) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- Every scaled annulus is bounded. -/
lemma isBounded_scaledAnnulus {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    Bornology.IsBounded (scaledAnnulus κ Λ O r) :=
  Metric.isBounded_ball.subset (scaledAnnulus_subset_ball κ Λ O r)

/-- Every unscaled annulus is bounded. -/
lemma isBounded_annulus {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    Bornology.IsBounded (annulus κ O r) :=
  Metric.isBounded_ball.subset (annulus_subset_ball κ O r)

/-- Every scaled annulus has extended diameter different from `⊤`. -/
lemma ediam_scaledAnnulus_ne_top {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    Metric.ediam (scaledAnnulus κ Λ O r) ≠ ⊤ :=
  Metric.isBounded_iff_ediam_ne_top.mp (isBounded_scaledAnnulus κ Λ O r)

/-- Every scaled annulus has finite extended diameter. -/
lemma ediam_scaledAnnulus_lt_top {X : Type*} [MetricSpace X] (κ Λ : ℝ) (O : X) (r : ℝ) :
    Metric.ediam (scaledAnnulus κ Λ O r) < ⊤ :=
  lt_top_iff_ne_top.mpr (ediam_scaledAnnulus_ne_top κ Λ O r)

/-- Every unscaled annulus has extended diameter different from `⊤`. -/
lemma ediam_annulus_ne_top {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    Metric.ediam (annulus κ O r) ≠ ⊤ :=
  Metric.isBounded_iff_ediam_ne_top.mp (isBounded_annulus κ O r)

/-- Every unscaled annulus has finite extended diameter. -/
lemma ediam_annulus_lt_top {X : Type*} [MetricSpace X] (κ : ℝ) (O : X) (r : ℝ) :
    Metric.ediam (annulus κ O r) < ⊤ :=
  lt_top_iff_ne_top.mpr (ediam_annulus_ne_top κ O r)

/-- Diameter upper bound `Metric.diam (scaledAnnulus κ Λ O r) ≤ 2 * Λ * κ * r`. -/
theorem diam_scaledAnnulus_le {X : Type*} [MetricSpace X] {κ Λ r : ℝ} (hκ : 0 ≤ κ)
    (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (O : X) :
    Metric.diam (scaledAnnulus κ Λ O r) ≤ 2 * Λ * κ * r := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hxb : x ∈ Metric.ball O (Λ * κ * r) := scaledAnnulus_subset_ball κ Λ O r hx
  have hyb : y ∈ Metric.ball O (Λ * κ * r) := scaledAnnulus_subset_ball κ Λ O r hy
  rw [Metric.mem_ball] at hxb hyb
  have htri : dist x y ≤ dist x O + dist y O := dist_triangle_right x y O
  linarith

/-- Diameter upper bound `Metric.diam (annulus κ O r) ≤ 2 * κ * r`. -/
theorem diam_annulus_le {X : Type*} [MetricSpace X] {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (O : X) : Metric.diam (annulus κ O r) ≤ 2 * κ * r := by
  simpa [annulus_eq_scaledAnnulus_one] using diam_scaledAnnulus_le hκ zero_le_one hr O

section StandingAnnuli

variable {c_μ c_R κ : ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X}

/-- Annulus-to-ball measure comparison:
`(1 - ENNReal.ofReal c_R) * μ (ball O (Λ * κ * r)) ≤ μ (scaledAnnulus κ Λ O r)` and
`μ (scaledAnnulus κ Λ O r) ≤ μ (ball O (Λ * κ * r))` for `0 < r` and `1 ≤ Λ`. -/
theorem IsStandingMetricMeasure.annuli_ball_comparison (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    (1 - ENNReal.ofReal c_R) * μ (Metric.ball O (Λ * κ * r)) ≤ μ (scaledAnnulus κ Λ O r) ∧
      μ (scaledAnnulus κ Λ O r) ≤ μ (Metric.ball O (Λ * κ * r)) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hrΛ_pos : 0 < r / Λ := div_pos hr hΛ_pos
  have hκ_pos : 0 < κ := h.κ_pos
  have hle_rad : r / Λ ≤ Λ * κ * r := by
    have h1 : r / Λ ≤ r := div_le_self hr.le hΛ
    have h2 : r ≤ Λ * r := le_mul_of_one_le_left hr.le hΛ
    have h3 : Λ * r ≤ Λ * κ * r := by
      rw [mul_assoc, mul_comm κ r, ← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hΛ_pos.le hr.le) h.one_lt_κ.le
    exact h1.trans (h2.trans h3)
  have hsub : Metric.ball O (r / Λ) ⊆ Metric.ball O (Λ * κ * r) :=
    Metric.ball_subset_ball hle_rad
  have hκ_rad : κ * (r / Λ) ≤ Λ * κ * r := by
    have h1 : r / Λ ≤ Λ * r := (div_le_self hr.le hΛ).trans (le_mul_of_one_le_left hr.le hΛ)
    calc κ * (r / Λ) ≤ κ * (Λ * r) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = Λ * κ * r := by ring
  have hrev : μ (Metric.ball O (r / Λ)) ≤
      ENNReal.ofReal c_R * μ (Metric.ball O (Λ * κ * r)) :=
    (h.reverse_doubling O hrΛ_pos).trans
      (mul_le_mul_right (measure_mono (Metric.ball_subset_ball hκ_rad)) _)
  have hsplit : μ (Metric.ball O (Λ * κ * r)) =
      μ (scaledAnnulus κ Λ O r) + μ (Metric.ball O (r / Λ)) := by
    rw [add_comm, scaledAnnulus,
      ← measure_union disjoint_sdiff_self_right
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet),
      Set.union_sdiff_cancel hsub]
  have hcR_le1 : ENNReal.ofReal c_R ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h.c_R_lt_one.le
  have hsum_id : (1 - ENNReal.ofReal c_R) * μ (Metric.ball O (Λ * κ * r)) +
      ENNReal.ofReal c_R * μ (Metric.ball O (Λ * κ * r)) = μ (Metric.ball O (Λ * κ * r)) := by
    rw [← add_mul, tsub_add_cancel_of_le hcR_le1, one_mul]
  have hadd_le : (1 - ENNReal.ofReal c_R) * μ (Metric.ball O (Λ * κ * r)) +
      ENNReal.ofReal c_R * μ (Metric.ball O (Λ * κ * r)) ≤
      μ (scaledAnnulus κ Λ O r) + ENNReal.ofReal c_R * μ (Metric.ball O (Λ * κ * r)) := by
    rw [hsum_id]
    nth_rw 1 [hsplit]
    exact add_le_add le_rfl hrev
  have hfin : ENNReal.ofReal c_R * μ (Metric.ball O (Λ * κ * r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.measure_ball_ne_top O (by positivity))
  exact ⟨(ENNReal.add_le_add_iff_right hfin).mp hadd_le, measure_mono Set.sdiff_subset⟩

/-- Real-prefactor form of `annuli_ball_comparison`. -/
theorem IsStandingMetricMeasure.annuli_ball_comparison_ofReal
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal (1 - c_R) * μ (Metric.ball O (Λ * κ * r)) ≤ μ (scaledAnnulus κ Λ O r) := by
  rw [ENNReal.ofReal_sub _ h.c_R_pos.le, ENNReal.ofReal_one]
  exact (h.annuli_ball_comparison O hr hΛ).1

/-- Unscaled annulus-to-ball measure comparison (`Λ = 1`). -/
theorem IsStandingMetricMeasure.annulus_ball_comparison (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) :
    (1 - ENNReal.ofReal c_R) * μ (Metric.ball O (κ * r)) ≤ μ (annulus κ O r) ∧
      μ (annulus κ O r) ≤ μ (Metric.ball O (κ * r)) := by
  simpa [← annulus_eq_scaledAnnulus_one] using h.annuli_ball_comparison O hr le_rfl

/-- Every scaled annulus of positive radius and `Λ ≥ 1` has strictly positive measure. -/
theorem IsStandingMetricMeasure.measure_scaledAnnulus_pos
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    0 < μ (scaledAnnulus κ Λ O r) := by
  have hc_pos : 0 < 1 - ENNReal.ofReal c_R := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h.c_R_pos.le]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h.c_R_lt_one)
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hκ_pos : 0 < κ := h.κ_pos
  have hball_pos := h.measure_ball_pos O (by positivity : 0 < Λ * κ * r)
  exact (ENNReal.mul_pos hc_pos.ne' hball_pos.ne').trans_le
    (h.annuli_ball_comparison O hr hΛ).1

/-- Every scaled annulus of positive radius and `Λ ≥ 1` has finite measure. -/
theorem IsStandingMetricMeasure.measure_scaledAnnulus_lt_top
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    μ (scaledAnnulus κ Λ O r) < ⊤ := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hκ_pos : 0 < κ := h.κ_pos
  exact (h.annuli_ball_comparison O hr hΛ).2.trans_lt
    (h.measure_ball_lt_top O (by positivity : 0 < Λ * κ * r))

/-- Every scaled annulus of positive radius and `Λ ≥ 1` has nonzero measure. -/
lemma IsStandingMetricMeasure.measure_scaledAnnulus_ne_zero
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    μ (scaledAnnulus κ Λ O r) ≠ 0 :=
  (h.measure_scaledAnnulus_pos O hr hΛ).ne'

/-- Every scaled annulus of positive radius and `Λ ≥ 1` has non-infinite measure. -/
lemma IsStandingMetricMeasure.measure_scaledAnnulus_ne_top
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    μ (scaledAnnulus κ Λ O r) ≠ ⊤ :=
  (h.measure_scaledAnnulus_lt_top O hr hΛ).ne

/-- Every unscaled annulus of positive radius has strictly positive measure. -/
lemma IsStandingMetricMeasure.measure_annulus_pos (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) : 0 < μ (annulus κ O r) := by
  simpa [← annulus_eq_scaledAnnulus_one] using h.measure_scaledAnnulus_pos O hr le_rfl

/-- Every unscaled annulus of positive radius has finite measure. -/
lemma IsStandingMetricMeasure.measure_annulus_lt_top (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) : μ (annulus κ O r) < ⊤ := by
  simpa [← annulus_eq_scaledAnnulus_one] using h.measure_scaledAnnulus_lt_top O hr le_rfl

/-- Every unscaled annulus of positive radius has nonzero measure. -/
lemma IsStandingMetricMeasure.measure_annulus_ne_zero (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) : μ (annulus κ O r) ≠ 0 :=
  (h.measure_annulus_pos O hr).ne'

/-- Every unscaled annulus of positive radius has non-infinite measure. -/
lemma IsStandingMetricMeasure.measure_annulus_ne_top (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) : μ (annulus κ O r) ≠ ⊤ :=
  (h.measure_annulus_lt_top O hr).ne

/-- Every scaled annulus of positive radius and `Λ ≥ 1` has strictly positive diameter, without
requiring connectedness. -/
theorem IsStandingMetricMeasure.diam_scaledAnnulus_pos
    (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    0 < Metric.diam (scaledAnnulus κ Λ O r) := by
  have hpos := h.measure_scaledAnnulus_pos O hr hΛ
  have hnontriv : (scaledAnnulus κ Λ O r).Nontrivial := by
    by_contra hnot
    rw [Set.not_nontrivial_iff] at hnot
    rcases hnot.eq_empty_or_singleton with hem | ⟨x, hx⟩
    · rw [hem, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    · rw [hx, h.measure_singleton_eq_zero x] at hpos
      exact lt_irrefl 0 hpos
  obtain ⟨x, hx, y, hy, hxy⟩ := hnontriv
  exact (dist_pos.mpr hxy).trans_le
    (Metric.dist_le_diam_of_mem (isBounded_scaledAnnulus κ Λ O r) hx hy)

/-- Every unscaled annulus of positive radius has strictly positive diameter. -/
lemma IsStandingMetricMeasure.diam_annulus_pos (h : IsStandingMetricMeasure c_μ c_R κ μ)
    (O : X) {r : ℝ} (hr : 0 < r) : 0 < Metric.diam (annulus κ O r) := by
  simpa [← annulus_eq_scaledAnnulus_one] using h.diam_scaledAnnulus_pos O hr le_rfl

end StandingAnnuli

/-- In a preconnected metric space of infinite diameter, every scaled annulus
`scaledAnnulus κ Λ O r` with `1 < κ`, `1 ≤ Λ`, and `0 < r` satisfies
`(κ - 1) * r ≤ Metric.diam (scaledAnnulus κ Λ O r)`. -/
theorem annulus_diam_ge_of_preconnected {X : Type*} [MetricSpace X] [PreconnectedSpace X]
    {κ Λ r : ℝ} (hκ : 1 < κ) (hΛ : 1 ≤ Λ) (hr : 0 < r) (O : X)
    (hdiam : Metric.ediam (Set.univ : Set X) = ⊤) :
    (κ - 1) * r ≤ Metric.diam (scaledAnnulus κ Λ O r) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hex_far : ∃ z : X, κ * r < dist z O := by
    by_contra! hle
    have hed : Metric.ediam (Set.univ : Set X) ≤ ENNReal.ofReal (2 * (κ * r)) :=
      Metric.ediam_le_of_forall_dist_le fun a _ b _ ↦ by
        have htri : dist a b ≤ dist a O + dist b O := dist_triangle_right a b O
        linarith [hle a, hle b]
    rw [hdiam] at hed
    exact absurd (top_le_iff.mp hed) ENNReal.ofReal_ne_top
  obtain ⟨z, hz⟩ := hex_far
  have hord : Set.OrdConnected ((fun y : X ↦ dist y O) '' Set.univ) :=
    (isPreconnected_univ.image _ (continuous_id.dist continuous_const).continuousOn).ordConnected
  have hy1_ex : ∃ y₁ : X, dist y₁ O = r := by
    have hr_mem : r ∈ Set.Icc (0 : ℝ) (dist z O) := ⟨hr.le, (by nlinarith : r ≤ κ * r).trans hz.le⟩
    rcases hord.out ⟨O, Set.mem_univ O, dist_self O⟩ ⟨z, Set.mem_univ z, rfl⟩ hr_mem with
      ⟨y₁, -, hy₁⟩
    exact ⟨y₁, hy₁⟩
  obtain ⟨y₁, hy₁⟩ := hy1_ex
  have hy1_mem : y₁ ∈ scaledAnnulus κ Λ O r := by
    rw [mem_scaledAnnulus_iff, hy₁]
    refine ⟨?_, div_le_self hr.le hΛ⟩
    calc r < κ * r := lt_mul_of_one_lt_left hr hκ
      _ ≤ Λ * (κ * r) := le_mul_of_one_le_left (mul_pos hκ_pos hr).le hΛ
      _ = Λ * κ * r := (mul_assoc Λ κ r).symm
  by_contra! hlt_diam
  let D : ℝ := Metric.diam (scaledAnnulus κ Λ O r)
  let ε : ℝ := ((κ - 1) * r - D) / 2
  have hkr_pos : 0 < (κ - 1) * r := mul_pos (sub_pos.mpr hκ) hr
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < (κ - 1) * r := by dsimp only [ε]; linarith
  have hy2_ex : ∃ y₂ : X, dist y₂ O = κ * r - ε := by
    have ht_mem : κ * r - ε ∈ Set.Icc (0 : ℝ) (dist z O) := by
      constructor
      · have h1 : r < κ * r - ε := by
          have : κ * r - (κ - 1) * r = r := by ring
          linarith
        linarith
      · linarith
    rcases hord.out ⟨O, Set.mem_univ O, dist_self O⟩ ⟨z, Set.mem_univ z, rfl⟩ ht_mem with
      ⟨y₂, -, hy₂⟩
    exact ⟨y₂, hy₂⟩
  obtain ⟨y₂, hy₂⟩ := hy2_ex
  have hy2_mem : y₂ ∈ scaledAnnulus κ Λ O r := by
    rw [mem_scaledAnnulus_iff, hy₂]
    refine ⟨?_, ?_⟩
    · have h1 : κ * r - ε < κ * r := sub_lt_self _ hε_pos
      have h2 : κ * r ≤ Λ * (κ * r) := le_mul_of_one_le_left (mul_pos hκ_pos hr).le hΛ
      linarith [mul_assoc Λ κ r]
    · have h1 : r < κ * r - ε := by
        have : κ * r - (κ - 1) * r = r := by ring
        linarith
      exact (div_le_self hr.le hΛ).trans h1.le
  have hdist_le : dist y₁ y₂ ≤ D :=
    Metric.dist_le_diam_of_mem (isBounded_scaledAnnulus κ Λ O r) hy1_mem hy2_mem
  have hdist_ge : (κ - 1) * r - ε ≤ dist y₁ y₂ := by
    have htri := dist_triangle y₂ y₁ O
    rw [dist_comm y₂ y₁] at htri
    linarith
  dsimp only [ε] at hdist_ge
  linarith

/-- Under the standing assumptions on a preconnected space,
`(κ - 1) * r ≤ Metric.diam (scaledAnnulus κ Λ O r)`. -/
theorem IsStandingMetricMeasure.diam_scaledAnnulus_ge {c_μ c_R κ : ℝ} {X : Type*}
    [MetricSpace X] [PreconnectedSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (h : IsStandingMetricMeasure c_μ c_R κ μ) (O : X) {r Λ : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) :
    (κ - 1) * r ≤ Metric.diam (scaledAnnulus κ Λ O r) :=
  annulus_diam_ge_of_preconnected h.one_lt_κ hΛ hr O h.infinite_diam

/-- Explicit uniform overlap bound on `{j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}`, depending only
on `κ` and `Λ`. -/
noncomputable def scaledAnnulusOverlapBound (κ Λ : ℝ) : ℕ :=
  ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊ + 1

/-- Definitional unfolding of `scaledAnnulusOverlapBound`. -/
lemma scaledAnnulusOverlapBound_def (κ Λ : ℝ) :
    scaledAnnulusOverlapBound κ Λ = ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊ + 1 :=
  rfl

/-- The overlap bound `scaledAnnulusOverlapBound κ Λ` is strictly positive. -/
lemma scaledAnnulusOverlapBound_pos (κ Λ : ℝ) : 0 < scaledAnnulusOverlapBound κ Λ :=
  Nat.succ_pos _

/-- Helper bounding index gaps inside `{j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}`. -/
private lemma scaledAnnulus_index_sub_le {X : Type*} [MetricSpace X] {κ Λ : ℝ} (hκ : 1 < κ)
    (hΛ : 1 ≤ Λ) {O x : X} {j₀ j : ℕ} (hj₀_le : j₀ ≤ j)
    (hj₀ : x ∈ scaledAnnulus κ Λ O (κ ^ j₀)) (hj : x ∈ scaledAnnulus κ Λ O (κ ^ j)) :
    j - j₀ ≤ ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [mem_scaledAnnulus_iff] at hj₀ hj
  have hlt1 : κ ^ j / Λ < Λ * κ * κ ^ j₀ := hj.2.trans_lt hj₀.1
  have hpow_eq : κ ^ j = κ ^ (j - j₀) * κ ^ j₀ := by
    rw [← pow_add, Nat.sub_add_cancel hj₀_le]
  have hmul : κ ^ (j - j₀) * κ ^ j₀ < (Λ ^ 2 * κ) * κ ^ j₀ := by
    have h1 := mul_lt_mul_of_pos_left hlt1 hΛ_pos
    rw [mul_div_cancel₀ _ hΛ_pos.ne'] at h1
    calc κ ^ (j - j₀) * κ ^ j₀ = κ ^ j := hpow_eq.symm
      _ < Λ * (Λ * κ * κ ^ j₀) := h1
      _ = (Λ ^ 2 * κ) * κ ^ j₀ := by ring
  have hpow_lt : κ ^ (j - j₀) < Λ ^ 2 * κ :=
    lt_of_mul_lt_mul_right hmul (pow_pos hκ_pos j₀).le
  have hlog : ((j - j₀ : ℕ) : ℝ) < Real.logb κ (Λ ^ 2 * κ) := by
    have hlog_lt := Real.logb_lt_logb hκ (pow_pos hκ_pos (j - j₀)) hpow_lt
    rwa [Real.logb_pow, Real.logb_self_eq_one hκ, mul_one] at hlog_lt
  by_contra! hlt
  have hfloor : Real.logb κ (Λ ^ 2 * κ) < ((j - j₀ : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt)
  linarith

/-- For `1 < κ` and `1 ≤ Λ`, only finitely many scales `j : ℕ` satisfy
`x ∈ scaledAnnulus κ Λ O (κ ^ j)`. -/
theorem finite_mem_scaledAnnulus {X : Type*} [MetricSpace X] {κ Λ : ℝ} (hκ : 1 < κ)
    (hΛ : 1 ≤ Λ) (O x : X) :
    {j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}.Finite := by
  classical
  let S : Set ℕ := {j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}
  by_cases hne : S.Nonempty
  · let j₀ : ℕ := Nat.find hne
    have hj₀_mem : x ∈ scaledAnnulus κ Λ O (κ ^ j₀) := Nat.find_spec hne
    have hsub : S ⊆ ↑(Finset.Icc j₀ (j₀ + ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊)) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Nat.find_min' hne hj
      have hdiff := scaledAnnulus_index_sub_le hκ hΛ hj₀_le hj₀_mem hj
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hj₀_le, by omega⟩
    exact (Finset.finite_toSet _).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change S.Finite
    rw [hne]
    exact Set.finite_empty

/-- Uniform cardinality bound on `{j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}`. -/
theorem encard_mem_scaledAnnulus_le {X : Type*} [MetricSpace X] {κ Λ : ℝ} (hκ : 1 < κ)
    (hΛ : 1 ≤ Λ) (O x : X) :
    {j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}.encard ≤ scaledAnnulusOverlapBound κ Λ := by
  classical
  let S : Set ℕ := {j : ℕ | x ∈ scaledAnnulus κ Λ O (κ ^ j)}
  by_cases hne : S.Nonempty
  · let j₀ : ℕ := Nat.find hne
    have hj₀_mem : x ∈ scaledAnnulus κ Λ O (κ ^ j₀) := Nat.find_spec hne
    have hsub : S ⊆ ↑(Finset.Icc j₀ (j₀ + ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊)) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Nat.find_min' hne hj
      have hdiff := scaledAnnulus_index_sub_le hκ hΛ hj₀_le hj₀_mem hj
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hj₀_le, by omega⟩
    calc S.encard
      _ ≤ (↑(Finset.Icc j₀ (j₀ + ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊)) : Set ℕ).encard :=
          Set.encard_mono hsub
      _ = ((Finset.Icc j₀ (j₀ + ⌊Real.logb κ (Λ ^ 2 * κ)⌋₊)).card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ = (scaledAnnulusOverlapBound κ Λ : ℕ∞) := by
          rw [Nat.card_Icc, scaledAnnulusOverlapBound]
          congr 1
          omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change S.encard ≤ _
    rw [hne, Set.encard_empty]
    exact bot_le

/-- Uniform bounded-overlap sum bound for the dyadic scaled annuli in `Set.indicator` form. -/
theorem scaledAnnulus_overlap_indicator_le {X : Type*} [MetricSpace X] {κ Λ : ℝ} (hκ : 1 < κ)
    (hΛ : 1 ≤ Λ) (O x : X) :
    (∑' j : ℕ, (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤
      scaledAnnulusOverlapBound κ Λ := by
  classical
  have hfin := finite_mem_scaledAnnulus hκ hΛ O x
  have hsum_eq :
      (∑' j : ℕ, (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
        ∑ j ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := hfin.toFinset)
      (f := fun j : ℕ ↦ (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
      fun j hj ↦ Set.indicator_of_notMem (a := x) (s := scaledAnnulus κ Λ O (κ ^ j))
        (fun hmem ↦ hj (hfin.mem_toFinset.mpr hmem)) _]
    exact Finset.sum_congr rfl fun j hj ↦
      Set.indicator_of_mem (a := x) (s := scaledAnnulus κ Λ O (κ ^ j)) (hfin.mem_toFinset.mp hj) _
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : hfin.toFinset.card ≤ scaledAnnulusOverlapBound κ Λ := by
    exact_mod_cast (hfin.encard_eq_coe_toFinset_card ▸ encard_mem_scaledAnnulus_le hκ hΛ O x)
  exact_mod_cast hcard

/-- Uniform bounded-overlap sum bound for the dyadic scaled annuli `scaledAnnulus κ Λ O (κ ^ j)`. -/
theorem scaledAnnulus_overlap_le {X : Type*} [MetricSpace X] {κ Λ : ℝ} (hκ : 1 < κ)
    (hΛ : 1 ≤ Λ) (O x : X) [∀ j : ℕ, Decidable (x ∈ scaledAnnulus κ Λ O (κ ^ j))] :
    (∑' j : ℕ, if x ∈ scaledAnnulus κ Λ O (κ ^ j) then (1 : ℝ≥0∞) else 0) ≤
      scaledAnnulusOverlapBound κ Λ := by
  have hcongr :
      (fun j : ℕ ↦ if x ∈ scaledAnnulus κ Λ O (κ ^ j) then (1 : ℝ≥0∞) else 0) =
        fun j : ℕ ↦ (scaledAnnulus κ Λ O (κ ^ j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext j
    by_cases hj : x ∈ scaledAnnulus κ Λ O (κ ^ j)
    · simp [hj]
    · simp [hj]
  rw [hcongr]
  exact scaledAnnulus_overlap_indicator_le hκ hΛ O x

end Annuli

/-! ### 5. Completed Space Instances and Concrete Witnesses -/

section CompletedInstances

/-- Scoped metric space structure on `NullMeasurableSpace X ν` inherited from `X`. -/
scoped instance instMetricSpaceNullMeasurableSpace {X : Type*} [MeasurableSpace X]
    [MetricSpace X] (ν : Measure X) : MetricSpace (NullMeasurableSpace X ν) :=
  ‹MetricSpace X›

/-- Scoped `OpensMeasurableSpace` instance on `NullMeasurableSpace X ν` when open sets of `X`
are measurable. -/
scoped instance instOpensMeasurableSpaceNullMeasurableSpace {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) :
    OpensMeasurableSpace (NullMeasurableSpace X ν) where
  borel_le := MeasurableSpace.generateFrom_le fun _ hs ↦
    (IsOpen.measurableSet (α := X) hs).nullMeasurableSet

/-- Scoped `Nonempty` instance on `NullMeasurableSpace X ν`. -/
scoped instance instNonemptyNullMeasurableSpace {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ν : Measure X) : Nonempty (NullMeasurableSpace X ν) :=
  ‹Nonempty X›

/-- Scoped `CompleteSpace` instance on `NullMeasurableSpace X ν`. -/
scoped instance instCompleteSpaceNullMeasurableSpace {X : Type*} [MeasurableSpace X]
    [MetricSpace X] [CompleteSpace X] (ν : Measure X) :
    CompleteSpace (NullMeasurableSpace X ν) :=
  ‹CompleteSpace X›

/-- Scoped `PreconnectedSpace` instance on `NullMeasurableSpace X ν`. -/
scoped instance instPreconnectedSpaceNullMeasurableSpace {X : Type*} [MeasurableSpace X]
    [MetricSpace X] [PreconnectedSpace X] (ν : Measure X) :
    PreconnectedSpace (NullMeasurableSpace X ν) :=
  ‹PreconnectedSpace X›

/-- Scoped `ConnectedSpace` instance on `NullMeasurableSpace X ν`. -/
scoped instance instConnectedSpaceNullMeasurableSpace {X : Type*} [MeasurableSpace X]
    [MetricSpace X] [ConnectedSpace X] (ν : Measure X) :
    ConnectedSpace (NullMeasurableSpace X ν) :=
  ‹ConnectedSpace X›

/-- The completion of any additive Haar measure on a nontrivial finite-dimensional real normed
space `E` satisfies the standing metric measure assumptions with `c_μ = 2 ^ dim E`,
`c_R = (2⁻¹) ^ dim E`, and `κ = 2`. -/
theorem isStandingMetricMeasure_completion_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν] :
    IsStandingMetricMeasure ((2 : ℝ) ^ Module.finrank ℝ E) ((2 : ℝ)⁻¹ ^ Module.finrank ℝ E) 2
      (ν.completion : Measure (NullMeasurableSpace E ν)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos (R := ℝ) (M := E)
  refine ⟨Measure.completion.isComplete ν, ?_, ?_, ?_, ?_, ?_, ?_, one_lt_two, ?_⟩
  · by_contra hne
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he
    let D : ℝ := Metric.diam (Set.univ : Set (NullMeasurableSpace E ν))
    let t : ℝ := (max D 0 + 1) / ‖e‖
    have ht_pos : 0 < t := div_pos (by positivity) he_norm
    let x₁ : NullMeasurableSpace E ν := t • e
    let x₀ : NullMeasurableSpace E ν := (0 : E)
    have hdist_le : dist x₁ x₀ ≤ D :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne)
        (Set.mem_univ x₁) (Set.mem_univ x₀)
    have hdist_eq : dist x₁ x₀ = max D 0 + 1 := by
      change dist (t • e) (0 : E) = max D 0 + 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      rw [div_mul_cancel₀ _ he_norm.ne']
    linarith [le_max_left D 0]
  · intro x r hr
    let xe : E := x
    change 0 < ν (Metric.ball xe r) ∧ ν (Metric.ball xe r) < ⊤
    refine ⟨Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr hr), ?_⟩
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall xe r).measure_lt_top
  · exact one_le_pow₀ (by norm_num)
  · intro x r hr
    let xe : E := x
    change ν (Metric.ball xe (2 * r)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) * ν (Metric.ball xe r)
    rw [Measure.addHaar_ball_mul_of_pos ν xe zero_lt_two r,
      Measure.addHaar_ball_center ν xe r]
  · positivity
  · exact pow_lt_one₀ (by positivity) (by norm_num) hd_pos.ne'
  · intro x r hr
    let xe : E := x
    change ν (Metric.ball xe r) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) * ν (Metric.ball xe (2 * r))
    have hmul : r = (2 : ℝ)⁻¹ * (2 * r) := by ring
    nth_rw 1 [hmul]
    rw [Measure.addHaar_ball_mul_of_pos ν xe (by norm_num : (0 : ℝ) < 2⁻¹) (2 * r),
      Measure.addHaar_ball_center ν xe (2 * r)]

/-- Completed one-dimensional Lebesgue measure on `NullMeasurableSpace ℝ volume` satisfies the
standing metric measure assumptions with `c_μ = 2`, `c_R = 1 / 2`, and `κ = 2`. -/
theorem isStandingMetricMeasure_real_completion :
    IsStandingMetricMeasure 2 (1 / 2) 2
      (volume.completion : Measure (NullMeasurableSpace ℝ volume)) := by
  simpa [Module.finrank_self, one_div] using
    isStandingMetricMeasure_completion_of_isAddHaarMeasure (volume : Measure ℝ)

/-- Completed `n`-dimensional Lebesgue measure on
`NullMeasurableSpace (EuclideanSpace ℝ (Fin n)) volume` for `n ≥ 1` satisfies the standing metric
measure assumptions with `c_μ = 2 ^ n`, `c_R = (2⁻¹) ^ n`, and `κ = 2`. -/
theorem isStandingMetricMeasure_euclidean_completion (n : ℕ) [NeZero n] :
    IsStandingMetricMeasure ((2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) 2
      (volume.completion : Measure (NullMeasurableSpace (EuclideanSpace ℝ (Fin n)) volume)) := by
  simpa [finrank_euclideanSpace_fin] using
    isStandingMetricMeasure_completion_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n)))

end CompletedInstances

end Papers.arxiv_2506_05037
