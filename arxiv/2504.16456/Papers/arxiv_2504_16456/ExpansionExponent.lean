module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Morales, "A measure-theoretic
   expansion exponent", arXiv:2504.16456, https://arxiv.org/abs/2504.16456. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.ExpandingMap
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Measure-Theoretic and Metric Expansion Exponents

This module introduces the metric expansion exponent `Papers.arxiv_2504_16456.expansionExponent`
of a self-map $T : X \to X$ on a pseudometric space, its measure-theoretic counterpart
`Papers.arxiv_2504_16456.expansionExponentMeasure` with respect to a measure $\mu$, and the
auxiliary dynamical and measure-theoretic predicates needed throughout `arXiv:2504.16456`:

- `expansionExponent`: Schreiber's expansion exponent $E(T) \in [-\infty, +\infty]$, the supremum
  of real $\lambda$ admitting $\varepsilon > 0$ such that
  $e^{\lambda} d(x, y) \le d(T(x), T(y))$ whenever $d(x, y) < \varepsilon$, with
  $\sup \emptyset = -\infty$.
- `expansionExponentMeasure`: the measure-theoretic expansion exponent
  $E_{\mu}(T) \in [-\infty, +\infty]$, the supremum of real $\lambda$ admitting $\varepsilon > 0$
  such that $\mu(\{y \in B(x, \varepsilon) \mid d(T(x), T(y)) < e^{\lambda} d(x, y)\}) = 0$ for
  every $x \in X$.
- `ExpandsSmallDistances`: Reddy's condition that $T$ expands small distances, together with bridges
  to `Dynamics.IsDistanceExpandingAtScale` and `0 < expansionExponent T`.
- `IsLocallyExpandingPt`: local expansion at a point $p \in X$.
- `IsUniformlyMeasureDiscrete`: uniform $\mu$-discreteness of $(X, \mu)$.
- `IsCountableConvexCombDirac`: countable convex combinations of Dirac point masses, together with
  the induced `MeasureTheory.IsProbabilityMeasure` instance constructor.

## Main declarations

- `Papers.arxiv_2504_16456.expansionExponent`, `expansionExponent_def`,
  `lt_expansionExponent_iff`, `expansionExponent_le_iff`, `le_expansionExponent`,
  `expansionExponent_ne_bot_iff`, `expansionExponent_eq_top_of_forall`,
  `log_le_expansionExponent`, `zero_lt_expansionExponent_iff`
- `Papers.arxiv_2504_16456.expansionExponentMeasure`, `expansionExponentMeasure_def`,
  `lt_expansionExponentMeasure_iff`, `expansionExponentMeasure_le_iff`,
  `le_expansionExponentMeasure`, `expansionExponentMeasure_ne_bot_iff`,
  `expansionExponentMeasure_eq_top_of_forall`, `log_le_expansionExponentMeasure`,
  `zero_lt_expansionExponentMeasure_iff`, `exists_one_lt_of_coe_lt_expansionExponentMeasure`,
  `expansionExponentMeasure_anti`, `expansionExponent_le_expansionExponentMeasure`
- `Papers.arxiv_2504_16456.ExpandsSmallDistances`, `expandsSmallDistances_def`,
  `expandsSmallDistances_iff`, `expandsSmallDistances_iff_exists_isDistanceExpandingAtScale`,
  `expandsSmallDistances_iff_zero_lt_expansionExponent`
- `Papers.arxiv_2504_16456.IsLocallyExpandingPt`, `isLocallyExpandingPt_def`,
  `isLocallyExpandingPt_iff`, `ExpandsSmallDistances.isLocallyExpandingPt`
- `Papers.arxiv_2504_16456.IsUniformlyMeasureDiscrete`, `isUniformlyMeasureDiscrete_def`,
  `isUniformlyMeasureDiscrete_iff`
- `Papers.arxiv_2504_16456.IsCountableConvexCombDirac`, `isCountableConvexCombDirac_def`,
  `isCountableConvexCombDirac_iff`, `IsCountableConvexCombDirac.isProbabilityMeasure`,
  `isCountableConvexCombDirac_dirac`

## Source correspondence

- `main.tex` (`arXiv:2504.16456`):
  - Section 1 (lines 119–134): `expansionExponent`, `expansionExponentMeasure`.
  - Example 1 (`\label{point}`, lines 151–153): `IsLocallyExpandingPt`.
  - Section 1 (lines 156–160): `IsCountableConvexCombDirac`.
  - Example 2 (lines 164–165): `IsUniformlyMeasureDiscrete`.
  - Section 1 (lines 213–217): `ExpandsSmallDistances`.
  - Section 2 (`\eqref{pito}`, lines 426–430): `zero_lt_expansionExponentMeasure_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_16456

open Dynamics MeasureTheory

/-! ### Metric expansion exponent -/

section ExpansionExponent

variable {X : Type*} [PseudoMetricSpace X]

/-- Schreiber's expansion exponent $E(T) \in [-\infty, +\infty]$ of a map $T : X \to X$ on a
pseudometric space, defined as the supremum of all $\lambda \in \mathbb{R}$ for which there exists
$\varepsilon > 0$ such that $e^{\lambda} d(x, y) \le d(T(x), T(y))$ whenever $d(x, y) <
\varepsilon$. -/
noncomputable def expansionExponent (T : X → X) : EReal :=
  ⨆ (lam : ℝ) (_ : ∃ ε : ℝ, 0 < ε ∧
    ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y)), (lam : EReal)

/-- Definitional unfolding of `expansionExponent`. -/
theorem expansionExponent_def (T : X → X) :
    expansionExponent T =
      ⨆ (lam : ℝ) (_ : ∃ ε : ℝ, 0 < ε ∧
        ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y)), (lam : EReal) :=
  rfl

/-- Strict lower-bound characterization for `expansionExponent`. -/
theorem lt_expansionExponent_iff {T : X → X} {a : EReal} :
    a < expansionExponent T ↔
      ∃ lam : ℝ, a < (lam : EReal) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y) := by
  rw [expansionExponent_def, lt_iSup_iff]
  refine exists_congr fun lam ↦ ?_
  rw [lt_iSup_iff]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨hlt, h⟩, fun ⟨hlt, h⟩ ↦ ⟨h, hlt⟩⟩

/-- Upper-bound characterization for `expansionExponent`. -/
theorem expansionExponent_le_iff {T : X → X} {a : EReal} :
    expansionExponent T ≤ a ↔
      ∀ lam : ℝ, (∃ ε : ℝ, 0 < ε ∧
        ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y)) →
        (lam : EReal) ≤ a := by
  rw [expansionExponent_def, iSup_le_iff]
  exact forall_congr' fun _ ↦ iSup_le_iff

/-- Any exponential expansion rate $\lambda \in \mathbb{R}$ witnessed at some scale
$\varepsilon > 0$ bounds `expansionExponent T` from below. -/
theorem le_expansionExponent {T : X → X} {lam ε : ℝ} (hε : 0 < ε)
    (h : ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y)) :
    (lam : EReal) ≤ expansionExponent T :=
  le_iSup_of_le lam (le_iSup_of_le ⟨ε, hε, h⟩ le_rfl)

/-- Any multiplicative expansion rate $k > 0$ witnessed at some scale $\varepsilon > 0$ gives the
lower bound $(\log k : \mathrm{EReal}) \le \mathrm{expansionExponent}\ T$. -/
theorem log_le_expansionExponent {T : X → X} {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (h : ∀ x y : X, dist x y < ε → k * dist x y ≤ dist (T x) (T y)) :
    (Real.log k : EReal) ≤ expansionExponent T :=
  le_expansionExponent hε (by simpa [Real.exp_log hk] using h)

/-- Characterization of `expansionExponent T ≠ ⊥` by existence of a finite expansion
rate $\lambda \in \mathbb{R}$ and scale $\varepsilon > 0$. -/
theorem expansionExponent_ne_bot_iff {T : X → X} :
    expansionExponent T ≠ ⊥ ↔
      ∃ lam : ℝ, ∃ ε : ℝ, 0 < ε ∧
        ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y) := by
  rw [← bot_lt_iff_ne_bot, lt_expansionExponent_iff]
  simp only [EReal.bot_lt_coe, true_and]

/-- If every $\lambda \in \mathbb{R}$ is a witnessed expansion rate for $T$, then
`expansionExponent T = ⊤`. -/
theorem expansionExponent_eq_top_of_forall {T : X → X}
    (h : ∀ lam : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ x y : X, dist x y < ε → Real.exp lam * dist x y ≤ dist (T x) (T y)) :
    expansionExponent T = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_
  obtain ⟨ε, hε, hexp⟩ := h (y + 1)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one y))
    (le_expansionExponent hε hexp)

/-- Positivity of `expansionExponent T` is equivalent to uniform local metric expansion
with some factor $k > 1$ at some scale $\varepsilon > 0$. -/
theorem zero_lt_expansionExponent_iff {T : X → X} :
    0 < expansionExponent T ↔
      ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x y : X, dist x y < ε → k * dist x y ≤ dist (T x) (T y) := by
  rw [lt_expansionExponent_iff]
  refine ⟨fun ⟨lam, hlam, ε, hε, hexp⟩ ↦ ?_, fun ⟨k, hk, ε, hε, hexp⟩ ↦ ?_⟩
  · have hlam_pos : 0 < lam := EReal.coe_lt_coe_iff.mp (by simpa [EReal.coe_zero] using hlam)
    exact ⟨Real.exp lam, Real.one_lt_exp_iff.mpr hlam_pos, ε, hε, hexp⟩
  · refine ⟨Real.log k, ?_, ε, hε, ?_⟩
    · simpa [EReal.coe_zero] using EReal.coe_lt_coe_iff.mpr (Real.log_pos hk)
    · simpa [Real.exp_log (zero_lt_one.trans hk)] using hexp

end ExpansionExponent

/-! ### Measure-theoretic expansion exponent -/

section ExpansionExponentMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The measure-theoretic expansion exponent $E_{\mu}(T) \in [-\infty, +\infty]$ of a map
$T : X \to X$ with respect to a measure $\mu$, defined as the supremum of all $\lambda \in
\mathbb{R}$ for which there exists $\varepsilon > 0$ such that for every $x \in X$, the failure set
$\{y \in B(x, \varepsilon) \mid d(T(x), T(y)) < e^{\lambda} d(x, y)\}$ has $\mu$-measure zero.
-/
noncomputable def expansionExponentMeasure (T : X → X) (μ : Measure X) : EReal :=
  ⨆ (lam : ℝ) (_ : ∃ ε : ℝ, 0 < ε ∧
    ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0),
    (lam : EReal)

/-- Definitional unfolding of `expansionExponentMeasure`. -/
theorem expansionExponentMeasure_def (T : X → X) (μ : Measure X) :
    expansionExponentMeasure T μ =
      ⨆ (lam : ℝ) (_ : ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0),
        (lam : EReal) :=
  rfl

/-- Strict lower-bound characterization for `expansionExponentMeasure`. -/
theorem lt_expansionExponentMeasure_iff {T : X → X} {μ : Measure X} {a : EReal} :
    a < expansionExponentMeasure T μ ↔
      ∃ lam : ℝ, a < (lam : EReal) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0 := by
  rw [expansionExponentMeasure_def, lt_iSup_iff]
  refine exists_congr fun lam ↦ ?_
  rw [lt_iSup_iff]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨hlt, h⟩, fun ⟨hlt, h⟩ ↦ ⟨h, hlt⟩⟩

/-- Upper-bound characterization for `expansionExponentMeasure`. -/
theorem expansionExponentMeasure_le_iff {T : X → X} {μ : Measure X} {a : EReal} :
    expansionExponentMeasure T μ ≤ a ↔
      ∀ lam : ℝ, (∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0) →
        (lam : EReal) ≤ a := by
  rw [expansionExponentMeasure_def, iSup_le_iff]
  exact forall_congr' fun _ ↦ iSup_le_iff

/-- Any exponential expansion rate $\lambda \in \mathbb{R}$ witnessed $\mu$-almost everywhere on
every $\varepsilon$-ball bounds `expansionExponentMeasure T μ` from below. -/
theorem le_expansionExponentMeasure {T : X → X} {μ : Measure X} {lam ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0) :
    (lam : EReal) ≤ expansionExponentMeasure T μ :=
  le_iSup_of_le lam (le_iSup_of_le ⟨ε, hε, h⟩ le_rfl)

/-- Any multiplicative expansion rate $k > 0$ witnessed $\mu$-almost everywhere on every
$\varepsilon$-ball gives the lower bound
$(\log k : \mathrm{EReal}) \le \mathrm{expansionExponentMeasure}\ T\ \mu$. -/
theorem log_le_expansionExponentMeasure {T : X → X} {μ : Measure X} {k ε : ℝ} (hk : 0 < k)
    (hε : 0 < ε)
    (h : ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0) :
    (Real.log k : EReal) ≤ expansionExponentMeasure T μ :=
  le_expansionExponentMeasure hε (by simpa [Real.exp_log hk] using h)

/-- Characterization of `expansionExponentMeasure T μ ≠ ⊥` by existence of a finite
expansion rate $\lambda \in \mathbb{R}$ and scale $\varepsilon > 0$. -/
theorem expansionExponentMeasure_ne_bot_iff {T : X → X} {μ : Measure X} :
    expansionExponentMeasure T μ ≠ ⊥ ↔
      ∃ lam : ℝ, ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0 := by
  rw [← bot_lt_iff_ne_bot, lt_expansionExponentMeasure_iff]
  simp only [EReal.bot_lt_coe, true_and]

/-- If every $\lambda \in \mathbb{R}$ is a witnessed $\mu$-expansion rate for $T$, then
`expansionExponentMeasure T μ = ⊤`. -/
theorem expansionExponentMeasure_eq_top_of_forall {T : X → X} {μ : Measure X}
    (h : ∀ lam : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = 0) :
    expansionExponentMeasure T μ = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_
  obtain ⟨ε, hε, hexp⟩ := h (y + 1)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one y))
    (le_expansionExponentMeasure hε hexp)

/-- Extracting an explicit multiplicative expansion rate $k > 1$ with $s < \log k$ and scale
$\varepsilon > 0$ from a nonnegative real strict lower bound $(s : \mathrm{EReal}) <
\mathrm{expansionExponentMeasure}\ T\ \mu$. -/
theorem exists_one_lt_of_coe_lt_expansionExponentMeasure {T : X → X} {μ : Measure X} {s : ℝ}
    (hs : 0 ≤ s) (hlt : (s : EReal) < expansionExponentMeasure T μ) :
    ∃ k : ℝ, 1 < k ∧ s < Real.log k ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0 := by
  obtain ⟨lam, hlam, ε, hε, hexp⟩ := lt_expansionExponentMeasure_iff.mp hlt
  have hslam : s < lam := EReal.coe_lt_coe_iff.mp hlam
  refine ⟨Real.exp lam, Real.one_lt_exp_iff.mpr (hs.trans_lt hslam), ?_, ε, hε, hexp⟩
  simpa [Real.log_exp] using hslam

/-- Positivity of `expansionExponentMeasure T μ` is equivalent to the existence of
$k > 1$ and $\varepsilon > 0$ such that for all $x \in X$,
$\mu(\{y \in B(x, \varepsilon) \mid d(T(x), T(y)) < k\, d(x, y)\}) = 0$. -/
theorem zero_lt_expansionExponentMeasure_iff {T : X → X} {μ : Measure X} :
    0 < expansionExponentMeasure T μ ↔
      ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨k, hk, ε, hε, hexp⟩ ↦ ?_⟩
  · obtain ⟨k, hk, _, ε, hε, hexp⟩ := exists_one_lt_of_coe_lt_expansionExponentMeasure le_rfl
      (by simpa [EReal.coe_zero] using hpos)
    exact ⟨k, hk, ε, hε, hexp⟩
  · refine lt_expansionExponentMeasure_iff.mpr ⟨Real.log k, ?_, ε, hε, ?_⟩
    · simpa [EReal.coe_zero] using EReal.coe_lt_coe_iff.mpr (Real.log_pos hk)
    · simpa [Real.exp_log (zero_lt_one.trans hk)] using hexp

/-- `expansionExponentMeasure T` is antitone with respect to the measure $\mu$. -/
theorem expansionExponentMeasure_anti {T : X → X} {μ ν : Measure X} (hμν : μ ≤ ν) :
    expansionExponentMeasure T ν ≤ expansionExponentMeasure T μ := by
  rw [expansionExponentMeasure_le_iff]
  rintro lam ⟨ε, hε, h⟩
  exact le_expansionExponentMeasure hε fun x ↦
    nonpos_iff_eq_zero.mp ((Measure.le_iff'.mp hμν _).trans_eq (h x))

/-- For every measure $\mu$, the metric expansion exponent bounds the measure-theoretic expansion
exponent from below: `expansionExponent T ≤ expansionExponentMeasure T μ`. -/
theorem expansionExponent_le_expansionExponentMeasure (T : X → X) (μ : Measure X) :
    expansionExponent T ≤ expansionExponentMeasure T μ := by
  rw [expansionExponent_le_iff]
  rintro lam ⟨ε, hε, h⟩
  refine le_expansionExponentMeasure hε fun x ↦ ?_
  have hempty : {y ∈ Metric.ball x ε | dist (T x) (T y) < Real.exp lam * dist x y} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy, hlt⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact hlt.not_ge (h x y hy)
  rw [hempty, measure_empty]

end ExpansionExponentMeasure

/-! ### Expansion of small distances and local expansion points -/

section SmallDistancesAndLocalPoints

variable {X : Type*} [PseudoMetricSpace X]

/-- A map $T : X \to X$ expands small distances (in the sense of Reddy) if there exist $k > 1$
and $\varepsilon > 0$ such that $k \, d(x, y) \le d(T(x), T(y))$ for all $x \in X$ and
$y \in B(x, \varepsilon)$. -/
def ExpandsSmallDistances (T : X → X) : Prop :=
  ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ y ∈ Metric.ball x ε, k * dist x y ≤ dist (T x) (T y)

/-- Definitional unfolding of `ExpandsSmallDistances`. -/
theorem expandsSmallDistances_def (T : X → X) :
    ExpandsSmallDistances T =
      (∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, ∀ y ∈ Metric.ball x ε, k * dist x y ≤ dist (T x) (T y)) :=
  rfl

/-- Characterization of `ExpandsSmallDistances`. -/
@[simp, grind =]
theorem expandsSmallDistances_iff {T : X → X} :
    ExpandsSmallDistances T ↔
      ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : X, ∀ y ∈ Metric.ball x ε, k * dist x y ≤ dist (T x) (T y) :=
  Iff.rfl

/-- Expanding small distances is equivalent to `Dynamics.IsDistanceExpandingAtScale` at some
scale $\xi > 0$ and factor $k > 1$. -/
theorem expandsSmallDistances_iff_exists_isDistanceExpandingAtScale {T : X → X} :
    ExpandsSmallDistances T ↔ ∃ k ξ : ℝ, IsDistanceExpandingAtScale T ξ k := by
  rw [expandsSmallDistances_iff]
  refine ⟨fun ⟨k, hk, ε, hε, hexp⟩ ↦ ?_, fun ⟨k, ξ, h⟩ ↦ ?_⟩
  · refine ⟨k, ε / 2, isDistanceExpandingAtScale_iff.mpr ⟨half_pos hε, hk, fun x y hxy ↦ ?_⟩⟩
    refine hexp x y (Metric.mem_ball.mpr ?_)
    rw [dist_comm]
    linarith
  · obtain ⟨hξ, hk, hexp⟩ := isDistanceExpandingAtScale_iff.mp h
    refine ⟨k, hk, 2 * ξ, mul_pos two_pos hξ, fun x y hy ↦ hexp x y ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact hy

/-- A map $T : X \to X$ expands small distances if and only if
`0 < Dynamics.expansionExponent T`. -/
theorem expandsSmallDistances_iff_zero_lt_expansionExponent {T : X → X} :
    ExpandsSmallDistances T ↔ 0 < expansionExponent T := by
  rw [expandsSmallDistances_iff, zero_lt_expansionExponent_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ exists_congr fun ε ↦
    and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y hxy ↦ h x y (Metric.mem_ball.mpr (by simpa only [dist_comm] using hxy)),
    fun h x y hy ↦ h x y (by simpa only [Metric.mem_ball, dist_comm] using hy)⟩

/-- A point $p \in X$ is locally expanding for $T : X \to X$ if there exist $k > 1$ and
$\varepsilon > 0$ such that $k \, d(p, x) \le d(T(p), T(x))$ for all $x \in B(p, \varepsilon)$. -/
def IsLocallyExpandingPt (T : X → X) (p : X) : Prop :=
  ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball p ε, k * dist p x ≤ dist (T p) (T x)

/-- Definitional unfolding of `IsLocallyExpandingPt`. -/
theorem isLocallyExpandingPt_def (T : X → X) (p : X) :
    IsLocallyExpandingPt T p =
      (∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball p ε, k * dist p x ≤ dist (T p) (T x)) :=
  rfl

/-- Characterization of `IsLocallyExpandingPt`. -/
@[simp, grind =]
theorem isLocallyExpandingPt_iff {T : X → X} {p : X} :
    IsLocallyExpandingPt T p ↔
      ∃ k : ℝ, 1 < k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball p ε, k * dist p x ≤ dist (T p) (T x) :=
  Iff.rfl

/-- Every point of a space is locally expanding when $T$ expands small distances. -/
theorem ExpandsSmallDistances.isLocallyExpandingPt {T : X → X} (h : ExpandsSmallDistances T)
    (p : X) : IsLocallyExpandingPt T p := by
  obtain ⟨k, hk, ε, hε, hexp⟩ := expandsSmallDistances_iff.mp h
  exact isLocallyExpandingPt_iff.mpr ⟨k, hk, ε, hε, hexp p⟩

end SmallDistancesAndLocalPoints

/-! ### Uniform measure-discreteness and countable convex combinations of Diracs -/

section MeasureDiscretenessAndConvexDirac

/-- A pseudometric measure space $(X, \mu)$ is uniformly $\mu$-discrete if there exists
$\varepsilon > 0$ such that $\mu(B(x, \varepsilon)) = \mu(\{x\})$ for all $x \in X$. -/
def IsUniformlyMeasureDiscrete {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, μ (Metric.ball x ε) = μ {x}

/-- Definitional unfolding of `IsUniformlyMeasureDiscrete`. -/
theorem isUniformlyMeasureDiscrete_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IsUniformlyMeasureDiscrete μ =
      (∃ ε : ℝ, 0 < ε ∧ ∀ x : X, μ (Metric.ball x ε) = μ {x}) :=
  rfl

/-- Characterization of `IsUniformlyMeasureDiscrete`. -/
@[simp, grind =]
theorem isUniformlyMeasureDiscrete_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    IsUniformlyMeasureDiscrete μ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, μ (Metric.ball x ε) = μ {x} :=
  Iff.rfl

/-- A measure $\mu$ is a countable convex combination of Dirac measures if there exist sequences
$(x_i)_{i \in \mathbb{N}}$ in $X$ and $(t_i)_{i \in \mathbb{N}}$ in $\mathbb{R}_{\ge 0}$ with
$\sum_{i \in \mathbb{N}} t_i = 1$ such that $\mu = \sum_{i \in \mathbb{N}} t_i \delta_{x_i}$. -/
def IsCountableConvexCombDirac {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ (x : ℕ → X) (t : ℕ → ℝ), (∀ i : ℕ, 0 ≤ t i) ∧ HasSum t 1 ∧
    μ = Measure.sum fun i : ℕ ↦ ENNReal.ofReal (t i) • Measure.dirac (x i)

/-- Definitional unfolding of `IsCountableConvexCombDirac`. -/
theorem isCountableConvexCombDirac_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsCountableConvexCombDirac μ =
      (∃ (x : ℕ → X) (t : ℕ → ℝ), (∀ i : ℕ, 0 ≤ t i) ∧ HasSum t 1 ∧
        μ = Measure.sum fun i : ℕ ↦ ENNReal.ofReal (t i) • Measure.dirac (x i)) :=
  rfl

/-- Characterization of `IsCountableConvexCombDirac`. -/
@[simp, grind =]
theorem isCountableConvexCombDirac_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    IsCountableConvexCombDirac μ ↔
      ∃ (x : ℕ → X) (t : ℕ → ℝ), (∀ i : ℕ, 0 ≤ t i) ∧ HasSum t 1 ∧
        μ = Measure.sum fun i : ℕ ↦ ENNReal.ofReal (t i) • Measure.dirac (x i) :=
  Iff.rfl

/-- Every countable convex combination of Dirac measures is a probability measure. -/
theorem IsCountableConvexCombDirac.isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (h : IsCountableConvexCombDirac μ) : IsProbabilityMeasure μ := by
  obtain ⟨x, t, ht_nonneg, ht_sum, rfl⟩ := isCountableConvexCombDirac_iff.mp h
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg ht_nonneg ht_sum.summable, ht_sum.tsum_eq, ENNReal.ofReal_one]

/-- Every Dirac measure `Measure.dirac p` is a countable convex combination of Dirac measures. -/
theorem isCountableConvexCombDirac_dirac {X : Type*} [MeasurableSpace X] (p : X) :
    IsCountableConvexCombDirac (Measure.dirac p) := by
  refine isCountableConvexCombDirac_iff.mpr
    ⟨fun _ ↦ p, fun i ↦ if i = 0 then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> norm_num,
      hasSum_ite_eq 0 1, ?_⟩
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
  have hfun : (fun i : ℕ ↦ ENNReal.ofReal (if i = 0 then (1 : ℝ) else 0) * Measure.dirac p s) =
      fun i : ℕ ↦ if i = 0 then Measure.dirac p s else 0 := by
    ext i
    split_ifs <;> simp
  rw [hfun, tsum_ite_eq]

end MeasureDiscretenessAndConvexDirac

end Papers.arxiv_2504_16456
