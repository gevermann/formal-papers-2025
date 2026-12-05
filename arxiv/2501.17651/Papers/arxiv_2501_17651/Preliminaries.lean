module

/-
Source paper attribution (adapted work):
Adapted from Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang,
"Self-improving properties of weighted norm inequalities on metric measure spaces",
arXiv:2501.17651 (v1), https://arxiv.org/abs/2501.17651 (Copyright © 2025 the authors),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties
per Section 5). Lean 4 formalization adapted by AI; no endorsement by the authors is implied.
See Papers/arxiv_2501_17651/README.md.
-/

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average

/-!
# Preliminaries on Doubling Metric Measure Spaces

This module formalizes the metric-measure preliminaries of Kinnunen, Lehrbäck, Vähäkangas, and
Yang (`arXiv:2501.17651v1`), establishing the open-ball doubling condition, bounded-support test
functions, the sharp constant-$1$ open-ball Lebesgue differentiation bound by the uncentered
Hardy–Littlewood maximal operator, and concrete non-degenerate metric-measure benchmarks on
$\mathbb{R}$ and $\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2501_17651.IsOpenBallDoubling`, `Papers.arxiv_2501_17651.isOpenBallDoubling_def`,
  `Papers.arxiv_2501_17651.isOpenBallDoubling_iff`: open-ball doubling predicate
  $\mu(B(x, 2r)) \le c_\mu\,\mu(B(x, r))$ with $c_\mu > 1$.
- `Papers.arxiv_2501_17651.IsOpenBallDoubling.one_lt`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.pos`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.one_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.mono`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measure_ball_two_mul_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measure_ball_two_pow_mul_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measureReal_ball_two_mul_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measureReal_ball_two_pow_mul_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measure_closedBall_le_mul_ball`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.measureReal_closedBall_le_mul_ball`: single-step and
  iterated dyadic open-ball scaling in $\mathbb{R}_{\ge 0}\cup\{\infty\}$ and $\mu.\mathrm{real}$,
  plus closed-to-open ball volume comparison with constant $c_\mu$.
- `Papers.arxiv_2501_17651.IsOpenBallDoubling.isDoublingMeasureWith`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.isDoublingMetricMeasureWith`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.isDoublingMetricMeasure`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.separableSpace`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.secondCountableTopology`: bridges to closed-ball
  doubling classes, separability, and second countability.
- `Papers.arxiv_2501_17651.HasBoundedSupport`, `Papers.arxiv_2501_17651.hasBoundedSupport_def`,
  `Papers.arxiv_2501_17651.hasBoundedSupport_iff`, `Papers.arxiv_2501_17651.HasBoundedSupport.zero`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.indicator_ball`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.mono`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.abs`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.rpow`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.memLp_of_memLp_top`,
  `Papers.arxiv_2501_17651.HasBoundedSupport.integrable_of_memLp_top`: functions whose support lies
  in an open ball, algebraic stability, and $L^\infty$-to-$L^p$ / integrability embeddings under
  finite ball measures.
- `Papers.arxiv_2501_17651.uncenteredMaximalFunction_le_eLpNormEssSup`,
  `Papers.arxiv_2501_17651.uncenteredMaximalFunction_lt_top_of_memLp_top`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_tendsto_average_ball_norm_sub`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_enorm_le_uncenteredMaximalFunction`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_ofReal_le_uncenteredMaximalFunction`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_le_toReal_uncenteredMaximalFunction`: $L^\infty$
  bound for `TauCeti.uncenteredMaximalFunction`, concentric open-ball Lebesgue points, and
  almost-everywhere pointwise domination of $f$ by the uncentered maximal function with exact
  constant $1$.
- `Papers.arxiv_2501_17651.isOpenBallDoubling_two_real_volume`,
  `Papers.arxiv_2501_17651.isBorelRegularMetricMeasure_int_count`,
  `Papers.arxiv_2501_17651.isComplete_int_count`,
  `Papers.arxiv_2501_17651.isOpenBallDoubling_four_int_count`: concrete continuous and discrete
  benchmarks on $(\mathbb{R}, \mathrm{volume})$ and $(\mathbb{Z}, \mathrm{count})$.

## Source correspondence

- `arXiv:2501.17651v1`, Section 2 (`\label{s.prelim}`):
  - Line 398 (separability of $X$): `Papers.arxiv_2501_17651.IsOpenBallDoubling.separableSpace`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.secondCountableTopology`.
  - Lines 401–408 (`\eqref{e.doubling}`, open-ball doubling with $c_\mu > 1$):
    `Papers.arxiv_2501_17651.IsOpenBallDoubling` and its scaling and closed-ball bridge API.
  - Lines 414–415 (functions with bounded support): `Papers.arxiv_2501_17651.HasBoundedSupport`
    and its stability and `MemLp` / `Integrable` API.
  - Lebesgue differentiation bound $f(x) \le \mathcal{M}f(x)$ almost everywhere with constant $1$
    (invoked in Section 5, `\label{l.curious_dom}` line 823 and `\label{l.max_impro}` line 940):
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_enorm_le_uncenteredMaximalFunction`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_ofReal_le_uncenteredMaximalFunction`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_le_toReal_uncenteredMaximalFunction`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17651

private lemma measureReal_le_mul_of_subset_and_measure_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {c : ℝ} (hc : 0 ≤ c) (hsub : t ⊆ s)
    (hle : μ s ≤ ENNReal.ofReal c * μ t) :
    μ.real s ≤ c * μ.real t := by
  by_cases ht : μ t = ∞
  · have hs : μ s = ∞ := top_unique (ht ▸ measure_mono hsub)
    simp [Measure.real, ht, hs]
  · have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htoReal

/-! ### 1. Open-Ball Doubling Measures -/

section OpenBallDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *open-ball doubling* with constant `cμ` if
`1 < cμ` and `μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r)` for every
center `x : X` and radius `0 < r`. -/
def IsOpenBallDoubling (cμ : ℝ) (μ : Measure X) : Prop :=
  1 < cμ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r)

/-- Definitional unfolding of `MeasureTheory.IsOpenBallDoubling`. -/
theorem isOpenBallDoubling_def (cμ : ℝ) (μ : Measure X) :
    IsOpenBallDoubling cμ μ =
      (1 < cμ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsOpenBallDoubling`. -/
@[simp, grind =]
theorem isOpenBallDoubling_iff {cμ : ℝ} {μ : Measure X} :
    IsOpenBallDoubling cμ μ ↔
      1 < cμ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r) :=
  Iff.rfl

namespace IsOpenBallDoubling

variable {cμ c₁ c₂ : ℝ} {μ : Measure X}

/-- The open-ball doubling constant satisfies `1 < cμ`. -/
theorem one_lt (h : IsOpenBallDoubling cμ μ) : 1 < cμ :=
  h.1

/-- The open-ball doubling constant is strictly positive (`0 < cμ`). -/
theorem pos (h : IsOpenBallDoubling cμ μ) : 0 < cμ :=
  zero_lt_one.trans h.1

/-- The open-ball doubling constant satisfies `1 ≤ cμ`. -/
theorem one_le (h : IsOpenBallDoubling cμ μ) : 1 ≤ cμ :=
  h.1.le

/-- Monotonicity of `IsOpenBallDoubling` in the doubling constant (`c₁ ≤ c₂`). -/
theorem mono (h : IsOpenBallDoubling c₁ μ) (hc : c₁ ≤ c₂) :
    IsOpenBallDoubling c₂ μ :=
  ⟨h.1.trans_le hc, fun x {_} hr ↦
    (h.2 x hr).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)⟩

/-- Single-step open-ball doubling inequality in `ℝ≥0∞`. -/
theorem measure_ball_two_mul_le (h : IsOpenBallDoubling cμ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r) :=
  h.2 x hr

/-- Iterated `k`-fold dyadic open-ball doubling inequality in `ℝ≥0∞`:
`μ (Metric.ball x (2 ^ k * r)) ≤ ENNReal.ofReal (cμ ^ k) * μ (Metric.ball x r)` for `0 < r`. -/
theorem measure_ball_two_pow_mul_le (h : IsOpenBallDoubling cμ μ) (k : ℕ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ (Metric.ball x (2 ^ k * r)) ≤ ENNReal.ofReal (cμ ^ k) * μ (Metric.ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrad : (2 : ℝ) ^ (k + 1) * r = 2 * ((2 : ℝ) ^ k * r) := by ring
    have hrk : 0 < (2 : ℝ) ^ k * r := by positivity
    calc μ (Metric.ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (Metric.ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [hrad]
      _ ≤ ENNReal.ofReal cμ * μ (Metric.ball x ((2 : ℝ) ^ k * r)) :=
          h.measure_ball_two_mul_le x hrk
      _ ≤ ENNReal.ofReal cμ * (ENNReal.ofReal (cμ ^ k) * μ (Metric.ball x r)) :=
          mul_le_mul_right ih _
      _ = (ENNReal.ofReal cμ * ENNReal.ofReal (cμ ^ k)) * μ (Metric.ball x r) := by ring
      _ = ENNReal.ofReal (cμ ^ (k + 1)) * μ (Metric.ball x r) := by
          rw [← ENNReal.ofReal_mul h.pos.le, ← pow_succ']

/-- Iterated `k`-fold dyadic open-ball doubling inequality in real-valued measure `μ.real`:
`μ.real (Metric.ball x (2 ^ k * r)) ≤ cμ ^ k * μ.real (Metric.ball x r)` for `0 < r`. Since
`Metric.ball x r ⊆ Metric.ball x (2 ^ k * r)`, this holds unconditionally even before assuming
finiteness of ball measures. -/
theorem measureReal_ball_two_pow_mul_le (h : IsOpenBallDoubling cμ μ) (k : ℕ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ.real (Metric.ball x (2 ^ k * r)) ≤ cμ ^ k * μ.real (Metric.ball x r) := by
  have hk : r ≤ (2 : ℝ) ^ k * r :=
    le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact measureReal_le_mul_of_subset_and_measure_le (pow_nonneg h.pos.le k)
    (Metric.ball_subset_ball hk) (h.measure_ball_two_pow_mul_le k x hr)

/-- Single-step open-ball doubling inequality in real-valued measure `μ.real`:
`μ.real (Metric.ball x (2 * r)) ≤ cμ * μ.real (Metric.ball x r)` for `0 < r`. -/
theorem measureReal_ball_two_mul_le (h : IsOpenBallDoubling cμ μ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball x (2 * r)) ≤ cμ * μ.real (Metric.ball x r) := by
  simpa using h.measureReal_ball_two_pow_mul_le 1 x hr

/-- Closed-to-open ball volume comparison in `ℝ≥0∞`:
`μ (Metric.closedBall x r) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r)` for `0 < r`. -/
theorem measure_closedBall_le_mul_ball (h : IsOpenBallDoubling cμ μ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal cμ * μ (Metric.ball x r) :=
  (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans
    (h.measure_ball_two_mul_le x hr)

/-- Closed-to-open ball volume comparison in real-valued measure `μ.real`:
`μ.real (Metric.closedBall x r) ≤ cμ * μ.real (Metric.ball x r)` for `0 < r`. -/
theorem measureReal_closedBall_le_mul_ball (h : IsOpenBallDoubling cμ μ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    μ.real (Metric.closedBall x r) ≤ cμ * μ.real (Metric.ball x r) :=
  measureReal_le_mul_of_subset_and_measure_le h.pos.le Metric.ball_subset_closedBall
    (h.measure_closedBall_le_mul_ball x hr)

/-- Every open-ball doubling measure with constant `cμ` is globally closed-ball doubling with
`ℝ≥0` constant `Real.toNNReal cμ ^ 2`. -/
theorem isDoublingMeasureWith (h : IsOpenBallDoubling cμ μ) :
    IsDoublingMeasureWith (Real.toNNReal cμ ^ 2) μ :=
  isDoublingMeasureWith_of_ball_two_mul_le fun x {_} hr ↦ h.measure_ball_two_mul_le x hr

/-- Every open-ball doubling Borel-regular metric measure (with open sets measurable) satisfies
`IsDoublingMetricMeasureWith (cμ ^ 2) μ`. -/
theorem isDoublingMetricMeasureWith [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (h : IsOpenBallDoubling cμ μ) :
    IsDoublingMetricMeasureWith (cμ ^ 2) μ := by
  refine isDoublingMetricMeasureWith_iff.mpr ⟨one_le_pow₀ h.one_le, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact IsBorelRegularMetricMeasure.measure_closedBall_pos μ x (by positivity)
  · calc μ (Metric.closedBall x (2 * r))
      _ ≤ μ (Metric.ball x ((2 : ℝ) ^ 2 * r)) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal (cμ ^ 2) * μ (Metric.ball x r) :=
          h.measure_ball_two_pow_mul_le 2 x hr
      _ ≤ ENNReal.ofReal (cμ ^ 2) * μ (Metric.closedBall x r) :=
          mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _
  · exact IsBorelRegularMetricMeasure.measure_closedBall_lt_top μ x hr

/-- Every open-ball doubling Borel-regular metric measure (with open sets measurable) is a
globally doubling metric measure (`IsDoublingMetricMeasure μ`). -/
theorem isDoublingMetricMeasure [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (h : IsOpenBallDoubling cμ μ) :
    IsDoublingMetricMeasure μ :=
  h.isDoublingMetricMeasureWith.isDoublingMetricMeasure

/-- Every pseudometric space carrying an open-ball doubling Borel-regular metric measure (with open
sets measurable) is separable. -/
theorem separableSpace [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (h : IsOpenBallDoubling cμ μ) :
    TopologicalSpace.SeparableSpace X := by
  have : IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact IsDoublingMetricMeasure.toSeparableSpace μ

/-- Every pseudometric space carrying an open-ball doubling Borel-regular metric measure (with open
sets measurable) has a second-countable topology. -/
theorem secondCountableTopology [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (h : IsOpenBallDoubling cμ μ) :
    SecondCountableTopology X := by
  have : IsDoublingMetricMeasure μ := h.isDoublingMetricMeasure
  exact IsDoublingMetricMeasure.toSecondCountableTopology μ

end IsOpenBallDoubling

end OpenBallDoubling

/-! ### 2. Functions with Bounded Support -/

section BoundedSupport

/-- A function `f : X → α` on a pseudometric space `X` has *bounded support* if its support
`{x | f x ≠ 0}` is contained in some open ball `Metric.ball x₀ r` of positive radius `0 < r`. -/
def HasBoundedSupport {X : Type*} [PseudoMetricSpace X] {α : Type*} [Zero α] (f : X → α) : Prop :=
  ∃ (x₀ : X) (r : ℝ), 0 < r ∧ Function.support f ⊆ Metric.ball x₀ r

/-- Definitional unfolding of `MeasureTheory.HasBoundedSupport`. -/
theorem hasBoundedSupport_def {X : Type*} [PseudoMetricSpace X] {α : Type*} [Zero α] (f : X → α) :
    HasBoundedSupport f = (∃ (x₀ : X) (r : ℝ), 0 < r ∧ Function.support f ⊆ Metric.ball x₀ r) :=
  rfl

/-- Logical characterization of `MeasureTheory.HasBoundedSupport`. -/
@[simp, grind =]
theorem hasBoundedSupport_iff {X : Type*} [PseudoMetricSpace X] {α : Type*} [Zero α]
    {f : X → α} :
    HasBoundedSupport f ↔ ∃ (x₀ : X) (r : ℝ), 0 < r ∧ Function.support f ⊆ Metric.ball x₀ r :=
  Iff.rfl

namespace HasBoundedSupport

/-- On any nonempty pseudometric space, the zero function has bounded support. -/
theorem zero {X : Type*} [PseudoMetricSpace X] [Nonempty X] {α : Type*} [Zero α] :
    HasBoundedSupport (0 : X → α) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨x₀, 1, zero_lt_one, by simp⟩

/-- Any indicator function supported on an open ball of positive radius has bounded support. -/
theorem indicator_ball {X : Type*} [PseudoMetricSpace X] {α : Type*} [Zero α]
    {x₀ : X} {r : ℝ} {g : X → α} (hr : 0 < r) :
    HasBoundedSupport ((Metric.ball x₀ r).indicator g) :=
  ⟨x₀, r, hr, Set.support_indicator_subset⟩

/-- Monotonicity of `HasBoundedSupport` under support inclusion. -/
theorem mono {X : Type*} [PseudoMetricSpace X] {α β : Type*} [Zero α] [Zero β]
    {f : X → α} {g : X → β} (hf : HasBoundedSupport f)
    (hsub : Function.support g ⊆ Function.support f) :
    HasBoundedSupport g := by
  obtain ⟨x₀, r, hr, hball⟩ := hf
  exact ⟨x₀, r, hr, hsub.trans hball⟩

/-- Pointwise absolute value preserves `HasBoundedSupport` for real-valued functions. -/
theorem abs {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : HasBoundedSupport f) :
    HasBoundedSupport (fun x ↦ |f x|) :=
  hf.mono fun _ hx ↦ abs_ne_zero.mp hx

/-- Raising `|f x|` to a strictly positive real power `0 < p` preserves `HasBoundedSupport`. -/
theorem rpow {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : HasBoundedSupport f)
    {p : ℝ} (hp : 0 < p) :
    HasBoundedSupport (fun x ↦ |f x| ^ p) :=
  hf.mono fun x hx hx0 ↦ hx (by simp [hx0, Real.zero_rpow hp.ne'])

/-- Every essentially bounded function with bounded support belongs to `MemLp f p ν` for every
exponent `p : ℝ≥0∞` whenever open sets are measurable and all open balls of positive radius have
finite `ν`-measure. -/
theorem memLp_of_memLp_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Type*} [NormedAddCommGroup E] {ν : Measure X} {f : X → E}
    (hf_supp : HasBoundedSupport f) (hf_bdd : MemLp f ⊤ ν)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → ν (Metric.ball x r) < ∞) (p : ℝ≥0∞) :
    MemLp f p ν := by
  obtain ⟨x₀, r, hr, hsub⟩ := hf_supp
  have hfin : IsFiniteMeasure (ν.restrict (Metric.ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr (hball x₀ hr).ne
  have hrest : MemLp f p (ν.restrict (Metric.ball x₀ r)) :=
    (hf_bdd.restrict (Metric.ball x₀ r)).mono_exponent le_top
  have hind : MemLp ((Metric.ball x₀ r).indicator f) p ν :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr hrest
  rwa [Set.indicator_eq_self.mpr hsub] at hind

/-- Every essentially bounded function with bounded support is Bochner integrable whenever open
sets are measurable and all open balls of positive radius have finite `ν`-measure. -/
theorem integrable_of_memLp_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Type*} [NormedAddCommGroup E] {ν : Measure X} {f : X → E}
    (hf_supp : HasBoundedSupport f) (hf_bdd : MemLp f ⊤ ν)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → ν (Metric.ball x r) < ∞) :
    Integrable f ν :=
  memLp_one_iff_integrable.mp (hf_supp.memLp_of_memLp_top hf_bdd hball 1)

end HasBoundedSupport

end BoundedSupport

/-! ### 3. Open-Ball Lebesgue Differentiation Bound with Constant `1` -/

section LebesgueDifferentiation

/-- The uncentered Hardy–Littlewood maximal function is bounded everywhere by the essential
supremum `eLpNormEssSup f μ`. -/
theorem uncenteredMaximalFunction_le_eLpNormEssSup {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    TauCeti.uncenteredMaximalFunction μ f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact TauCeti.uncenteredMaximalFunction_le fun _ _ _ ↦ setLAverage_le_essSup _ _

/-- For any `f` in `MemLp f ⊤ μ`, the uncentered Hardy–Littlewood maximal function is strictly
finite everywhere (`< ∞`). -/
theorem uncenteredMaximalFunction_lt_top_of_memLp_top {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [TopologicalSpace F] [ENorm F] {μ : Measure X} {f : X → F}
    (hf : MemLp f ⊤ μ) (x : X) :
    TauCeti.uncenteredMaximalFunction μ f x < ∞ :=
  ((uncenteredMaximalFunction_le_eLpNormEssSup μ f x).trans eLpNormEssSup_le_eLpNorm_top).trans_lt
    hf

private lemma exists_borel_measurable_ennreal_ae_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ]
    [SigmaFinite μ] {u : X → ℝ≥0∞} (hu : Measurable u) :
    ∃ v : X → ℝ≥0∞, Measurable[borel X] v ∧ u =ᵐ[μ] v := by
  classical
  let s : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox u
  have hstep : ∀ n : ℕ, ∃ gn : X → ℝ≥0∞, Measurable[borel X] gn ∧ s n =ᵐ[μ] gn := fun n ↦ by
    have hset : ∀ a ∈ (s n).range,
        ∃ B : Set X, MeasurableSet[borel X] B ∧ (s n) ⁻¹' {a} =ᵐ[μ] B := fun a _ ↦
      IsBorelRegularMetricMeasure.exists_borel_ae_eq μ ((s n).measurableSet_fiber a)
    choose B hB_meas hB_ae using fun a : (s n).range ↦ hset a.1 a.2
    refine ⟨fun x ↦ ∑ a : (s n).range, (B a).indicator (fun _ ↦ a.1) x, ?_, ?_⟩
    · let _ : MeasurableSpace X := borel X
      exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.indicator (hB_meas a)
    · have hall : ∀ᵐ x ∂μ, ∀ a : (s n).range, (x ∈ (s n) ⁻¹' {a.1} ↔ x ∈ B a) :=
        ae_all_iff.mpr fun a ↦ (hB_ae a).mono fun _ hx ↦ hx
      filter_upwards [hall] with x hx
      have hdecomp : s n x = ∑ a : (s n).range, ((s n) ⁻¹' {a.1}).indicator (fun _ ↦ a.1) x := by
        rw [Finset.sum_eq_single ⟨s n x, (s n).mem_range_self x⟩]
        · simp
        · intro a _ hne
          have ha : s n x ≠ a.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [Set.indicator, ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hxa : x ∈ (s n) ⁻¹' {a.1}
      · rw [indicator_of_mem hxa, indicator_of_mem ((hx a).mp hxa)]
      · rw [indicator_of_notMem hxa, indicator_of_notMem (mt (hx a).mpr hxa)]
  choose g hg_meas hg_ae using hstep
  refine ⟨fun x ↦ ⨆ n : ℕ, g n x, ?_, ?_⟩
  · let _ : MeasurableSpace X := borel X
    exact Measurable.isLUB hg_meas fun x ↦ by
      simpa [Set.range] using isLUB_ciSup (f := fun n : ℕ ↦ g n x)
  · filter_upwards [ae_all_iff.mpr hg_ae] with x hx
    rw [← SimpleFunc.iSup_eapprox_apply hu]
    exact iSup_congr fun n ↦ hx n

private lemma exists_borel_stronglyMeasurable_real_ae_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ]
    [SigmaFinite μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∃ g : X → ℝ, StronglyMeasurable[borel X] g ∧ f =ᵐ[μ] g := by
  let f₀ : X → ℝ := hf.aemeasurable.mk f
  have hf₀ : Measurable f₀ := hf.aemeasurable.measurable_mk
  obtain ⟨vPos, hvPos_meas, hvPos_ae⟩ :=
    exists_borel_measurable_ennreal_ae_eq (μ := μ) hf₀.ennreal_ofReal
  obtain ⟨vNeg, hvNeg_meas, hvNeg_ae⟩ :=
    exists_borel_measurable_ennreal_ae_eq (μ := μ) hf₀.neg.ennreal_ofReal
  refine ⟨fun x ↦ (vPos x).toReal - (vNeg x).toReal, ?_, ?_⟩
  · let _ : MeasurableSpace X := borel X
    exact (hvPos_meas.ennreal_toReal.sub hvNeg_meas.ennreal_toReal).stronglyMeasurable
  · filter_upwards [hf.aemeasurable.ae_eq_mk, hvPos_ae, hvNeg_ae] with x hfx hxPos hxNeg
    rw [hfx, show hf.aemeasurable.mk f x = f₀ x from rfl, ← hxPos, ← hxNeg]
    simp only [Pi.neg_apply]
    rcases le_total 0 (f₀ x) with hnonneg | hnonpos
    · rw [ENNReal.toReal_ofReal hnonneg, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hnonneg),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_of_nonpos hnonpos, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hnonpos), zero_sub, neg_neg]

private lemma ae_tendsto_average_closedBall_norm_sub_of_borelSpace {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsDoublingMetricMeasure μ] {g : X → ℝ} (hg : MemLp g 1 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
  IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ (hg.locallyIntegrable le_rfl)

namespace IsOpenBallDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {cμ : ℝ} {μ : Measure X}

/-- **Concentric open-ball Lebesgue differentiation theorem**: on an open-ball doubling,
Borel-regular metric measure space (with open sets measurable), almost every `x : X` is an
open-ball Lebesgue point of any `MemLp f 1 μ`, in the sense that
`⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average_ball_norm_sub [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ} (hf : MemLp f 1 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hdm : IsDoublingMetricMeasure μ := hdoub.isDoublingMetricMeasure
  have hsc : SecondCountableTopology X := hdoub.secondCountableTopology
  obtain ⟨g, hg_meas, hfg⟩ := exists_borel_stronglyMeasurable_real_ae_eq hf.aestronglyMeasurable
  have hm : borel X ≤ ‹MeasurableSpace X› := OpensMeasurableSpace.borel_le
  let μB : @Measure X (borel X) := μ.trim hm
  have hcb_meas : ∀ (x : X) (s : ℝ), MeasurableSet[borel X] (Metric.closedBall x s) := fun _ _ ↦
    MeasurableSet.of_compl (m := borel X)
      (MeasurableSpace.measurableSet_generateFrom Metric.isClosed_closedBall.isOpen_compl)
  have hcb_eq : ∀ (x : X) (s : ℝ),
      μB (Metric.closedBall x s) = μ (Metric.closedBall x s) := fun x s ↦
    trim_measurableSet_eq hm (hcb_meas x s)
  have hdmB : @IsDoublingMetricMeasure X _ (borel X) μB := by
    obtain ⟨γ, hγ⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
    exact @IsDoublingMetricMeasure.mk X _ (borel X) μB
      ⟨γ, (@isDoublingMetricMeasureWith_iff X _ (borel X) γ μB).mpr ⟨hγ.one_le, fun x {r} hr ↦ by
        simpa only [hcb_eq] using (isDoublingMetricMeasureWith_iff.mp hγ).2 x hr⟩⟩
  have hg_int : Integrable g μ := (memLp_one_iff_integrable.mp hf).congr hfg
  have hg_memLpB : MemLp (m0 := borel X) g 1 μB := by
    change eLpNorm g 1 μB < ∞
    rw [eLpNorm_one_eq_lintegral_eNorm (m0 := borel X) hg_meas.aestronglyMeasurable,
      lintegral_trim hm hg_meas.eNorm,
      ← eLpNorm_one_eq_lintegral_eNorm (hg_meas.mono hm).aestronglyMeasurable,
      ← eLpNorm_congr_ae hfg]
    exact hf.eLpNorm_lt_top
  have hoscB := @ae_tendsto_average_closedBall_norm_sub_of_borelSpace X _ hsc (borel X)
    (@BorelSpace.mk X _ (borel X) rfl) μB hdmB g hg_memLpB
  filter_upwards [ae_of_ae_trim hm hoscB, hfg] with x hx hfx
  have hosc_cb :
      Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine hx.congr fun r ↦ ?_
    have hsub_meas : StronglyMeasurable[borel X] (fun y ↦ ‖g y - g x‖) := by
      let _ : MeasurableSpace X := borel X
      exact (hg_meas.sub stronglyMeasurable_const).norm
    rw [@setAverage_eq X ℝ (borel X) _ _, setAverage_eq, @measureReal_def X (borel X),
      measureReal_def, hcb_eq x r]
    congr 1
    rw [restrict_trim hm μ (hcb_meas x r), integral_trim hm hsub_meas]
  have hosc_ball_g : Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖g y - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (eventually_nhdsWithin_iff.mpr <| .of_forall fun r _ ↦ ?_)
      (eventually_nhdsWithin_iff.mpr <| .of_forall fun r (hr : 0 < r) ↦ ?_)
      (by simpa using hosc_cb.const_mul cμ)
    · rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _)
    · have hcμ_pos : 0 < cμ := hdoub.pos
      have hcb_pos : 0 < μ.real (Metric.closedBall x r) :=
        ENNReal.toReal_pos (IsBorelRegularMetricMeasure.measure_closedBall_ne_zero μ x hr)
          (IsBorelRegularMetricMeasure.measure_closedBall_ne_top μ x hr)
      have hb_pos : 0 < μ.real (Metric.ball x r) :=
        ENNReal.toReal_pos (IsBorelRegularMetricMeasure.measure_ball_ne_zero μ x hr)
          (IsBorelRegularMetricMeasure.measure_ball_ne_top μ x hr)
      have hinv_le : (μ.real (Metric.ball x r))⁻¹ ≤ cμ * (μ.real (Metric.closedBall x r))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀' hb_pos, ← mul_assoc, ← div_eq_mul_inv,
          one_le_div hcb_pos, mul_comm]
        exact hdoub.measureReal_closedBall_le_mul_ball x hr
      have hint_cb : IntegrableOn (fun y ↦ ‖g y - g x‖) (Metric.closedBall x r) μ :=
        (hg_int.integrableOn.sub
          (integrableOn_const (IsBorelRegularMetricMeasure.measure_closedBall_ne_top μ x hr))).norm
      have hint_le : ∫ y in Metric.ball x r, ‖g y - g x‖ ∂μ ≤
          ∫ y in Metric.closedBall x r, ‖g y - g x‖ ∂μ :=
        setIntegral_mono_set hint_cb (.of_forall fun _ ↦ norm_nonneg _)
          (.of_forall fun _ hy ↦ Metric.ball_subset_closedBall hy)
      have hint_nonneg : 0 ≤ ∫ y in Metric.ball x r, ‖g y - g x‖ ∂μ :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact mul_le_mul hinv_le hint_le hint_nonneg (by positivity)
  refine hosc_ball_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  refine setAverage_congr_fun Metric.isOpen_ball.measurableSet ?_
  filter_upwards [hfg] with y hfy _
  rw [hfy, hfx]

/-- **Open-ball Lebesgue differentiation bound with exact constant `1`**: on an open-ball doubling,
Borel-regular metric measure space (with open sets measurable), every `MemLp f 1 μ` satisfies
`‖f x‖ₑ ≤ TauCeti.uncenteredMaximalFunction μ f x` for `μ`-almost every `x`. -/
theorem ae_enorm_le_uncenteredMaximalFunction [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf : MemLp f 1 μ) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ TauCeti.uncenteredMaximalFunction μ f x := by
  have hf_int : Integrable f μ := memLp_one_iff_integrable.mp hf
  filter_upwards [hdoub.ae_tendsto_average_ball_norm_sub hf] with x hx
  have htend : Tendsto (fun r ↦ ENNReal.ofReal (‖f x‖ - ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ))
      (𝓝[>] 0) (𝓝 ‖f x‖ₑ) := by
    have hreal : Tendsto (fun r ↦ ‖f x‖ - ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ)
        (𝓝[>] 0) (𝓝 ‖f x‖) := by
      simpa using tendsto_const_nhds.sub hx
    rw [← ofReal_norm]
    exact (ENNReal.continuous_ofReal.tendsto ‖f x‖).comp hreal
  refine le_of_tendsto htend (eventually_nhdsWithin_iff.mpr <| .of_forall fun r (hr : 0 < r) ↦ ?_)
  have hb_ne_zero : μ (Metric.ball x r) ≠ 0 :=
    IsBorelRegularMetricMeasure.measure_ball_ne_zero μ x hr
  have hb_ne_top : μ (Metric.ball x r) ≠ ∞ :=
    IsBorelRegularMetricMeasure.measure_ball_ne_top μ x hr
  have hf_on : IntegrableOn f (Metric.ball x r) μ := hf_int.integrableOn
  have hconst_on : IntegrableOn (fun _ : X ↦ ‖f x‖) (Metric.ball x r) μ :=
    integrableOn_const hb_ne_top
  have hsub_on : IntegrableOn (fun y ↦ ‖f y - f x‖) (Metric.ball x r) μ :=
    (hf_on.sub (integrableOn_const hb_ne_top)).norm
  have hdiff_le : ‖f x‖ - ⨍ y in Metric.ball x r, ‖f y‖ ∂μ ≤
      ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ := by
    calc ‖f x‖ - ⨍ y in Metric.ball x r, ‖f y‖ ∂μ
      _ = (⨍ _ in Metric.ball x r, ‖f x‖ ∂μ) - ⨍ y in Metric.ball x r, ‖f y‖ ∂μ := by
          rw [setAverage_const hb_ne_zero hb_ne_top]
      _ = ⨍ y in Metric.ball x r, (‖f x‖ - ‖f y‖) ∂μ :=
          (setAverage_fun_sub hconst_on hf_on.norm).symm
      _ ≤ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left
            (integral_mono (hconst_on.sub hf_on.norm) hsub_on fun y ↦ ?_) (by positivity)
          exact (norm_sub_norm_le (f x) (f y)).trans_eq (norm_sub_rev (f x) (f y))
  have havg_ge : ‖f x‖ - ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ ≤
      ⨍ y in Metric.ball x r, ‖f y‖ ∂μ :=
    sub_le_comm.mp hdiff_le
  calc ENNReal.ofReal (‖f x‖ - ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ)
    _ ≤ ENNReal.ofReal (⨍ y in Metric.ball x r, ‖f y‖ ∂μ) := ENNReal.ofReal_le_ofReal havg_ge
    _ = ⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ :=
        (TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hf_on).symm
    _ ≤ TauCeti.uncenteredMaximalFunction μ f x :=
        TauCeti.setLAverage_le_uncenteredMaximalFunction μ f (Metric.mem_ball_self hr)

/-- Nonnegative `ℝ≥0∞` form of the open-ball Lebesgue differentiation bound: for any nonnegative
`f : X → ℝ` in `MemLp f 1 μ`, `ENNReal.ofReal (f x) ≤ TauCeti.uncenteredMaximalFunction μ f x`
for `μ`-almost every `x`. -/
theorem ae_ofReal_le_uncenteredMaximalFunction [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf : MemLp f 1 μ) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ TauCeti.uncenteredMaximalFunction μ f x := by
  filter_upwards [hdoub.ae_enorm_le_uncenteredMaximalFunction hf] with x hx
  rwa [Real.eNorm_eq_ofReal (hf_nonneg x)] at hx

/-- Real-valued form of the open-ball Lebesgue differentiation bound for nonnegative essentially
bounded functions with bounded support: `f x ≤ (TauCeti.uncenteredMaximalFunction μ f x).toReal`
for `μ`-almost every `x`. -/
theorem ae_le_toReal_uncenteredMaximalFunction [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf_bdd : MemLp f ⊤ μ) (hf_supp : HasBoundedSupport f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, f x ≤ (TauCeti.uncenteredMaximalFunction μ f x).toReal := by
  have hf_one : MemLp f 1 μ :=
    hf_supp.memLp_of_memLp_top hf_bdd (IsBorelRegularMetricMeasure.measure_ball_lt_top μ) 1
  filter_upwards [hdoub.ae_ofReal_le_uncenteredMaximalFunction hf_one hf_nonneg] with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal
    (uncenteredMaximalFunction_lt_top_of_memLp_top hf_bdd x).ne).mp hx

end IsOpenBallDoubling

end LebesgueDifferentiation

/-! ### 4. Concrete Non-Degenerate Metric-Measure Benchmarks -/

section Benchmarks

/-- One-dimensional Lebesgue measure on `ℝ` is open-ball doubling with constant `2`. -/
theorem isOpenBallDoubling_two_real_volume : IsOpenBallDoubling 2 (volume : Measure ℝ) := by
  refine ⟨one_lt_two, fun x {r} hr ↦ ?_⟩
  rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul zero_le_two]

private lemma ball_int_subset_Icc (x : ℤ) {s : ℝ} (hs : 0 < s) :
    Metric.ball x s ⊆ (Finset.Icc (x - (⌈s⌉₊ - 1 : ℕ)) (x + (⌈s⌉₊ - 1 : ℕ)) : Set ℤ) := by
  intro y hy
  have hceil_pos : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  have hlt : dist y x < (⌈s⌉₊ : ℝ) := (Metric.mem_ball.mp hy).trans_le (Nat.le_ceil s)
  rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_lt] at hlt
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hlt
  rw [Finset.coe_Icc, Set.mem_Icc]
  omega

/-- Counting measure on `ℤ` (equipped with the standard Euclidean restriction metric) is a
Borel-regular metric measure. -/
theorem isBorelRegularMetricMeasure_int_count :
    IsBorelRegularMetricMeasure (Measure.count : Measure ℤ) where
  exists_borel_superset s :=
    ⟨s, MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s), Subset.rfl, rfl⟩
  ball_pos_and_lt_top x {r} hr := by
    refine ⟨?_, ?_⟩
    · have hmem : ({x} : Set ℤ) ⊆ Metric.ball x r :=
        Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)
      exact zero_lt_one.trans_le ((Measure.count_singleton x).symm.trans_le (measure_mono hmem))
    · have hfin : (Metric.ball x r).Finite :=
        (Finset.finite_toSet _).subset (ball_int_subset_Icc x hr)
      rw [Measure.count_apply_finite _ hfin]
      exact ENNReal.coe_lt_top

/-- Counting measure on `ℤ` is a complete measure (`Measure.IsComplete`). -/
theorem isComplete_int_count : (Measure.count : Measure ℤ).IsComplete :=
  ⟨fun _ _ ↦ trivial⟩

/-- Counting measure on `ℤ` is open-ball doubling with constant `4`. -/
theorem isOpenBallDoubling_four_int_count :
    IsOpenBallDoubling 4 (Measure.count : Measure ℤ) := by
  refine ⟨by norm_num, fun x {r} hr ↦ ?_⟩
  let m : ℕ := ⌈r⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have hm_lt : (m : ℝ) < r := by
    by_contra hge
    have hle : ⌈r⌉₊ ≤ m := Nat.ceil_le.mpr (le_of_not_gt hge)
    omega
  have hr_le : r ≤ (m : ℝ) + 1 := by
    have hcast : (m : ℝ) + 1 = (⌈r⌉₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hceil_pos
    rw [hcast]
    exact Nat.le_ceil r
  let S_in : Finset ℤ := Finset.Icc (x - (m : ℤ)) (x + (m : ℤ))
  let S_out : Finset ℤ := Finset.Icc (x - (2 * (m : ℤ) + 1)) (x + (2 * (m : ℤ) + 1))
  have hin_sub : (S_in : Set ℤ) ⊆ Metric.ball x r := by
    intro y hy
    rw [Finset.coe_Icc, Set.mem_Icc] at hy
    rw [Metric.mem_ball, Int.dist_eq]
    have habs : |(y : ℝ) - (x : ℝ)| ≤ (m : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast (by omega : -(m : ℤ) ≤ y - x),
        by exact_mod_cast (by omega : y - x ≤ (m : ℤ))⟩
    exact habs.trans_lt hm_lt
  have hout_sub : Metric.ball x (2 * r) ⊆ (S_out : Set ℤ) := by
    intro y hy
    have hlt : dist y x < ((2 * (m : ℤ) + 2 : ℤ) : ℝ) := by
      have h2r : 2 * r ≤ ((2 * (m : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact (Metric.mem_ball.mp hy).trans_le h2r
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, Int.cast_lt] at hlt
    obtain ⟨hlow, hhigh⟩ := abs_lt.mp hlt
    rw [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hcard_in : S_in.card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard_out : S_out.card = 4 * m + 3 := by
    rw [Int.card_Icc]
    omega
  calc Measure.count (Metric.ball x (2 * r))
    _ ≤ Measure.count (S_out : Set ℤ) := measure_mono hout_sub
    _ = (S_out.card : ℝ≥0∞) := Measure.count_apply_finset S_out
    _ ≤ ENNReal.ofReal 4 * (S_in.card : ℝ≥0∞) := by
        rw [hcard_out, hcard_in, show ENNReal.ofReal 4 = ((4 : ℕ) : ℝ≥0∞) by norm_num,
          ← Nat.cast_mul]
        exact Nat.cast_le.mpr (by omega)
    _ = ENNReal.ofReal 4 * Measure.count (S_in : Set ℤ) := by rw [Measure.count_apply_finset S_in]
    _ ≤ ENNReal.ofReal 4 * Measure.count (Metric.ball x r) :=
        mul_le_mul_right (measure_mono hin_sub) _

end Benchmarks

end Papers.arxiv_2501_17651
