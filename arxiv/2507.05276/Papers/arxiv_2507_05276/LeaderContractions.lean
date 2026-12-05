module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "A Study of Kirk's
   Asymptotic Contractions via Leader Contractions", arXiv:2507.05276,
   https://arxiv.org/abs/2507.05276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.InducedTopology
public import PaperLib.Topology.FixedPoint.MeirKeeler
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Leader Contractions, Boyd–Wong Contractions, and Right-Semicontinuity

This module formalizes under standard Lean axioms the foundational definitions, fixed-point
theorems, and sharpness counterexamples from Hassan Khandani, *A Study of Kirk's Asymptotic
Contractions via Leader Contractions* (`arXiv:2507.05276`), covering the preliminaries on
Picard orbits, Leader contractions, Meir–Keeler–Leader contractions, complete graphs, right-upper
and right-lower semicontinuity, the Boyd–Wong fixed-point theorem, Leader's convergence and
fixed-point theorem, the relationship between Meir–Keeler–Leader and Leader contractions, and
positive-infimum criteria on compact intervals.

## Main declarations

- **Preliminaries and graph completeness**:
  `Papers.arxiv_2507_05276.picardOrbit`,
  `Papers.arxiv_2507_05276.HasBoundedOrbit`,
  `Papers.arxiv_2507_05276.IsNonExpansive`,
  `Papers.arxiv_2507_05276.IsMKLeaderContraction`,
  `Papers.arxiv_2507_05276.IsLeaderContraction`,
  `Papers.arxiv_2507_05276.IsBMetricMeirKeelerContraction`,
  `Papers.arxiv_2507_05276.IsContractiveFixedPt`,
  `Papers.arxiv_2507_05276.HasClosedGraph`,
  `Papers.arxiv_2507_05276.HasCompleteGraph`.
- **Right-upper and right-lower semicontinuity**:
  `Papers.arxiv_2507_05276.IsRightUSCOn`,
  `Papers.arxiv_2507_05276.IsRightLSCOn`,
  `Papers.arxiv_2507_05276.IsRightUSCOn.isRightLSCOn_sub_id`,
  `Papers.arxiv_2507_05276.lowerSemicontinuousOn_sub_id_of_upperSemicontinuousOn`.
- **Leader's convergence and fixed-point theorem**:
  `IsLeaderContraction.iterate`, `IsLeaderContraction.tendsto_dist_iterate_zero`,
  `IsLeaderContraction.eq_of_isFixedPt`, `IsLeaderContraction.convergesTo_of_convergesTo_orbit`,
  `IsLeaderContraction.cauchySeq_iterate`, `IsLeaderContraction.hasBoundedOrbit`,
  `IsLeaderContraction.exists_tendsto_iterate`, `IsLeaderContraction.existsUnique_limit_iterate`,
  `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph`,
  `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasClosedGraph`,
  `IsLeaderContraction.existsUnique_contractiveFixedPt_of_continuous`.
- **Boyd–Wong fixed-point theorem**:
  `Papers.arxiv_2507_05276.IsBoydWongContraction`,
  `Papers.arxiv_2507_05276.isBoydWongContraction_halfIocMap`,
  `Papers.arxiv_2507_05276.IsBoydWongContraction.existsUnique_fixedPt`,
  `Papers.arxiv_2507_05276.IsBoydWongContraction.existsUnique_contractiveFixedPt`.
- **Meir–Keeler–Leader vs. Leader contractions (repaired implication and compact counterexample)**:
  `Papers.arxiv_2507_05276.IsMKLeaderContraction.exists_dist_iterate_lt_of_ne`,
  `Papers.arxiv_2507_05276.IsMKLeaderContraction.isLeaderContraction_of_isNonExpansive`,
  `Papers.arxiv_2507_05276.DyadicShiftSpace`,
  `Papers.arxiv_2507_05276.dyadicShiftMap`,
  `Papers.arxiv_2507_05276.isMKLeaderContraction_dyadicShiftMap`,
  `Papers.arxiv_2507_05276.not_isLeaderContraction_dyadicShiftMap`.
- **Compact-interval positive infimum (repaired LSC theorem and right-LSC counterexample)**:
  `Papers.arxiv_2507_05276.pos_sInf_image_Icc_of_lowerSemicontinuousOn`,
  `Papers.arxiv_2507_05276.exists_pos_le_sub_Icc_of_upperSemicontinuousOn`,
  `Papers.arxiv_2507_05276.rightLSCCounterexampleFun`,
  `Papers.arxiv_2507_05276.isRightLSCOn_rightLSCCounterexampleFun`,
  `Papers.arxiv_2507_05276.sInf_image_Icc_rightLSCCounterexampleFun`.

## Source correspondence

- `manuscript.tex` (`arXiv:2507.05276`):
  - `\label{thm:boyd-wong}` (lines 119–125): `IsBoydWongContraction`,
    `isBoydWongContraction_halfIocMap`, `IsBoydWongContraction.existsUnique_fixedPt`,
    `IsBoydWongContraction.existsUnique_contractiveFixedPt`.
  - Preliminaries definitions (lines 169–206): `picardOrbit`, `HasBoundedOrbit`,
    `IsNonExpansive`, `IsMKLeaderContraction`, `IsLeaderContraction`,
    `IsBMetricMeirKeelerContraction`, `IsContractiveFixedPt`, `HasClosedGraph`,
    `HasCompleteGraph`.
  - `\label{leader_fixed}` (lines 208–210): `IsLeaderContraction.cauchySeq_iterate`,
    `IsLeaderContraction.exists_tendsto_iterate`,
    `IsLeaderContraction.existsUnique_limit_iterate`,
    `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph`,
    `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasClosedGraph`,
    `not_exists_tendsto_iterate_halfIocMap`.
  - `\label{mk_leader_is_leader}` and `\label{l_0}` (lines 218–244):
    `IsMKLeaderContraction.exists_dist_iterate_lt_of_ne`,
    `IsMKLeaderContraction.isLeaderContraction_of_isNonExpansive`,
    `isMKLeaderContraction_dyadicShiftMap`, `not_isLeaderContraction_dyadicShiftMap`.
  - `\label{lem:rusc}` (lines 427–464): `pos_sInf_image_Icc_of_lowerSemicontinuousOn`,
    `pos_sInf_image_Icc_of_pos_of_lowerSemicontinuousOn`,
    `exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn`,
    `isRightLSCOn_rightLSCCounterexampleFun`, `sInf_image_Icc_rightLSCCounterexampleFun`.

## Formalization Notes

- In `\label{thm:boyd-wong}` (`manuscript.tex:119–125`), line 120 omits completeness of the metric
  space $(X, \Delta)$ (`isBoydWongContraction_halfIocMap`, `not_completeSpace_Ioc_zero_one`,
  `not_isFixedPt_halfIocMap`). Adding `[CompleteSpace X]` yields the unique fixed point
  (`IsBoydWongContraction.existsUnique_fixedPt`).
- In `\label{leader_fixed}` (`manuscript.tex:208–210`), Picard orbits of a Leader contraction on a
  metric space are Cauchy (`IsLeaderContraction.cauchySeq_iterate`), require completeness of $X$
  to converge (`not_exists_tendsto_iterate_halfIocMap` on $(0, 1]$), and require completeness of
  the graph (`HasCompleteGraph`, or `HasClosedGraph` on a complete space, as noted in Remark 3.3
  and Example 4.1) for the limit to be a fixed point
  (`IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph`).
- In `\label{mk_leader_is_leader}` (`manuscript.tex:218–244`), step 2 of the proof applies the
  pointwise inequality $\Delta(T^r x, T^r y) < \Delta(x, y)$ with the exponent $r$ fixed by
  $\varepsilon$, whereas $r$ in `\label{l_0}` depends on $(x, y)$. Without non-expansiveness, an
  MK-Leader contraction on the nonempty compact metric space
  $X = \{0\} \cup \{2^{-k} : k \in \mathbb{N}\} \subseteq [0, 1]$ can fail to be a Leader
  contraction (`isMKLeaderContraction_dyadicShiftMap`, `not_isLeaderContraction_dyadicShiftMap`).
  Adding `IsNonExpansive d T` (or non-expansiveness of positive iterates) restores the implication
  on every $b$-metric space (`IsMKLeaderContraction.isLeaderContraction_of_isNonExpansive`).
- In `\label{lem:rusc}` (`manuscript.tex:427–464`), the half-open intervals
  $[t, t + \delta_t) \cap [a, b]$ are open in the Sorgenfrey topology rather than the Euclidean
  topology on $[a, b]$. The right-continuous strictly positive function $f(t) = 2 - t$ for $t < 2$
  and $f(t) = 1$ for $t \ge 2$ satisfies all hypotheses on $[1, 2]$ yet has
  $\inf_{t \in [1, 2]} f(t) = 0$ (`isRightLSCOn_rightLSCCounterexampleFun`,
  `sInf_image_Icc_rightLSCCounterexampleFun`). Strengthening right-lower semicontinuity to full
  lower semicontinuity on $[a, b]$ yields the positive infimum
  (`pos_sInf_image_Icc_of_lowerSemicontinuousOn`).
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal

namespace Papers.arxiv_2507_05276

/-! ### Preliminaries: Picard Orbits, Contraction Classes, and Complete Graphs -/

section Preliminaries

variable {X : Type*}

/-- The Picard orbit $\mathcal{O}(x) = \{T^{[n]} x : n \in \mathbb{N}\}$ of a self-mapping
$T : X \to X$ starting at $x \in X$. -/
def picardOrbit (T : X → X) (x : X) : Set X :=
  Set.range (fun n : ℕ ↦ T^[n] x)

/-- Definitional unfolding of `picardOrbit`. -/
lemma picardOrbit_def (T : X → X) (x : X) :
    picardOrbit T x = Set.range (fun n : ℕ ↦ T^[n] x) := rfl

@[simp, grind =]
lemma mem_picardOrbit_iff {T : X → X} {x y : X} :
    y ∈ picardOrbit T x ↔ ∃ n : ℕ, T^[n] x = y := Iff.rfl

/-- Every iterate $T^{[n]} x$ belongs to `picardOrbit T x`. -/
lemma iterate_mem_picardOrbit (T : X → X) (x : X) (n : ℕ) :
    T^[n] x ∈ picardOrbit T x := ⟨n, rfl⟩

/-- The initial point $x = T^{[0]} x$ belongs to `picardOrbit T x`. -/
lemma self_mem_picardOrbit (T : X → X) (x : X) :
    x ∈ picardOrbit T x := ⟨0, rfl⟩

/-- A self-mapping $T : X \to X$ has a bounded orbit with respect to $d : X \to X \to \mathbb{R}$
if there exists $x_0 \in X$ whose Picard orbit $\mathcal{O}(x_0)$ satisfies
`BMetric.IsBoundedSet d`. -/
def HasBoundedOrbit (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ x₀ : X, BMetric.IsBoundedSet d (picardOrbit T x₀)

/-- Definitional unfolding of `HasBoundedOrbit`. -/
lemma hasBoundedOrbit_def (d : X → X → ℝ) (T : X → X) :
    HasBoundedOrbit d T = ∃ x₀ : X, BMetric.IsBoundedSet d (picardOrbit T x₀) := rfl

@[simp, grind =]
lemma hasBoundedOrbit_iff {d : X → X → ℝ} {T : X → X} :
    HasBoundedOrbit d T ↔ ∃ x₀ : X, BMetric.IsBoundedSet d (picardOrbit T x₀) := Iff.rfl

/-- On a metric space, `BMetric.IsBoundedSet dist A` agrees with `Bornology.IsBounded A`. -/
theorem bMetric_isBoundedSet_dist_iff [MetricSpace X] {A : Set X} :
    BMetric.IsBoundedSet (dist : X → X → ℝ) A ↔ Bornology.IsBounded A := by
  rw [BMetric.isBoundedSet_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, fun x hx y hy ↦ hM x hx y hy⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x hx y hy ↦ (hC hx hy).trans (le_max_left C 0)⟩

/-- On a metric space, `HasBoundedOrbit dist T` agrees with the existence of a `Bornology.IsBounded`
Picard orbit. -/
theorem hasBoundedOrbit_dist_iff [MetricSpace X] {T : X → X} :
    HasBoundedOrbit (dist : X → X → ℝ) T ↔ ∃ x₀ : X, Bornology.IsBounded (picardOrbit T x₀) := by
  simp only [hasBoundedOrbit_iff, bMetric_isBoundedSet_dist_iff]

/-- A self-mapping $T : X \to X$ is *non-expansive* with respect to $d : X \to X \to \mathbb{R}$
if $d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$. -/
def IsNonExpansive (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, d (T x) (T y) ≤ d x y

/-- Definitional unfolding of `IsNonExpansive`. -/
lemma isNonExpansive_def (d : X → X → ℝ) (T : X → X) :
    IsNonExpansive d T = ∀ x y : X, d (T x) (T y) ≤ d x y := rfl

@[simp, grind =]
lemma isNonExpansive_iff {d : X → X → ℝ} {T : X → X} :
    IsNonExpansive d T ↔ ∀ x y : X, d (T x) (T y) ≤ d x y := Iff.rfl

/-- Every iterate $T^{[n]}$ of a $d$-non-expansive mapping is $d$-non-expansive. -/
theorem IsNonExpansive.iterate {d : X → X → ℝ} {T : X → X} (hT : IsNonExpansive d T) (n : ℕ) :
    IsNonExpansive d (T^[n]) := by
  induction n with
  | zero => intro _ _; exact le_rfl
  | succ k ih =>
    intro x y
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (hT _ _).trans (ih x y)

/-- On a metric space, `IsNonExpansive dist T` is equivalent to `LipschitzWith 1 T`. -/
theorem isNonExpansive_dist_iff [MetricSpace X] {T : X → X} :
    IsNonExpansive (dist : X → X → ℝ) T ↔ LipschitzWith 1 T := by
  constructor
  · intro hT
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using hT x y
  · intro hT x y
    simpa using hT.dist_le_mul x y

/-- A self-mapping $T : X \to X$ is a *Meir–Keeler–Leader (MK-Leader) contraction* with respect to
$d : X \to X \to \mathbb{R}$ if for every $\varepsilon > 0$ there exist $\delta > 0$ and a positive
integer $r \ge 1$ such that $\varepsilon \le d(x, y) < \varepsilon + \delta$ implies
$d(T^{[r]} x, T^{[r]} y) < \varepsilon$. -/
def IsMKLeaderContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
    ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε

/-- Definitional unfolding of `IsMKLeaderContraction`. -/
lemma isMKLeaderContraction_def (d : X → X → ℝ) (T : X → X) :
    IsMKLeaderContraction d T =
      (∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε) := rfl

@[grind =]
lemma isMKLeaderContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsMKLeaderContraction d T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε := Iff.rfl

/-- A self-mapping $T : X \to X$ is a *Leader contraction* with respect to
$d : X \to X \to \mathbb{R}$ if for every $\varepsilon > 0$ there exist $\delta > 0$ and a positive
integer $r \ge 1$ such that $d(x, y) < \varepsilon + \delta$ implies
$d(T^{[r]} x, T^{[r]} y) < \varepsilon$. -/
def IsLeaderContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
    ∀ x y : X, d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε

/-- Definitional unfolding of `IsLeaderContraction`. -/
lemma isLeaderContraction_def (d : X → X → ℝ) (T : X → X) :
    IsLeaderContraction d T =
      (∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε) := rfl

@[grind =]
lemma isLeaderContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsLeaderContraction d T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε := Iff.rfl

/-- Every Leader contraction is a Meir–Keeler–Leader contraction. -/
theorem IsLeaderContraction.isMKLeaderContraction {d : X → X → ℝ} {T : X → X}
    (hT : IsLeaderContraction d T) : IsMKLeaderContraction d T := by
  intro ε hε
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT ε hε
  exact ⟨δ, hδ, r, hr1, fun x y _ hlt ↦ hr x y hlt⟩

/-- A self-mapping $T : X \to X$ is a *Meir–Keeler contraction* with respect to
$d : X \to X \to \mathbb{R}$ if for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\varepsilon \le d(x, y) < \varepsilon + \delta$ implies $d(Tx, Ty) < \varepsilon$. -/
def IsBMetricMeirKeelerContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε

/-- Definitional unfolding of `IsBMetricMeirKeelerContraction`. -/
lemma isBMetricMeirKeelerContraction_def (d : X → X → ℝ) (T : X → X) :
    IsBMetricMeirKeelerContraction d T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε) := rfl

@[grind =]
lemma isBMetricMeirKeelerContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsBMetricMeirKeelerContraction d T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε := Iff.rfl

/-- On a pseudometric space, `IsBMetricMeirKeelerContraction dist T` coincides with
`IsMeirKeelerContraction T`. -/
@[simp]
theorem isBMetricMeirKeelerContraction_dist_iff [PseudoMetricSpace X] {T : X → X} :
    IsBMetricMeirKeelerContraction (dist : X → X → ℝ) T ↔ IsMeirKeelerContraction T := Iff.rfl

/-- Every $b$-metric Meir–Keeler contraction is a Meir–Keeler–Leader contraction (with $r = 1$). -/
theorem IsBMetricMeirKeelerContraction.isMKLeaderContraction {d : X → X → ℝ} {T : X → X}
    (hT : IsBMetricMeirKeelerContraction d T) : IsMKLeaderContraction d T := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hT ε hε
  exact ⟨δ, hδ, 1, le_rfl, fun x y hge hlt ↦ h x y hge hlt⟩

/-- A point $z \in X$ is a *contractive fixed point* of $T : X \to X$ with respect to $d$ if
$Tz = z$ and every Picard sequence $(T^{[n]} x)_{n \in \mathbb{N}}$ converges to $z$ in $(X, d)$. -/
def IsContractiveFixedPt (d : X → X → ℝ) (T : X → X) (z : X) : Prop :=
  IsFixedPt T z ∧ ∀ x : X, BMetric.ConvergesTo d (fun n ↦ T^[n] x) z

/-- Definitional unfolding of `IsContractiveFixedPt`. -/
lemma isContractiveFixedPt_def (d : X → X → ℝ) (T : X → X) (z : X) :
    IsContractiveFixedPt d T z =
      (IsFixedPt T z ∧ ∀ x : X, BMetric.ConvergesTo d (fun n ↦ T^[n] x) z) := rfl

@[simp, grind =]
lemma isContractiveFixedPt_iff {d : X → X → ℝ} {T : X → X} {z : X} :
    IsContractiveFixedPt d T z ↔
      IsFixedPt T z ∧ ∀ x : X, BMetric.ConvergesTo d (fun n ↦ T^[n] x) z := Iff.rfl

/-- On a metric space, `IsContractiveFixedPt dist T z` is equivalent to $Tz = z$ together with
topological convergence $T^{[n]} x \to z$ for every $x \in X$. -/
theorem isContractiveFixedPt_dist_iff [MetricSpace X] {T : X → X} {z : X} :
    IsContractiveFixedPt (dist : X → X → ℝ) T z ↔
      IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  simp only [isContractiveFixedPt_iff, BMetric.convergesTo_dist_iff]

/-- A self-mapping on a $b$-metric space admits at most one contractive fixed point. -/
theorem IsContractiveFixedPt.unique {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {T : X → X} {z₁ z₂ : X} (hz₁ : IsContractiveFixedPt d T z₁)
    (hz₂ : IsContractiveFixedPt d T z₂) : z₁ = z₂ :=
  hd.convergesTo_unique (hz₁.2 z₁) (hz₂.2 z₁)

/-- A self-mapping $T : X \to X$ has a *sequentially closed graph* with respect to $d$ if whenever
$x_n \to z$ and $T(x_n) \to w$ in $(X, d)$, one has $w = Tz$. -/
def HasClosedGraph (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ (x : ℕ → X) (z w : X), BMetric.ConvergesTo d x z →
    BMetric.ConvergesTo d (fun n ↦ T (x n)) w → w = T z

/-- Definitional unfolding of `HasClosedGraph`. -/
lemma hasClosedGraph_def (d : X → X → ℝ) (T : X → X) :
    HasClosedGraph d T =
      ∀ (x : ℕ → X) (z w : X), BMetric.ConvergesTo d x z →
        BMetric.ConvergesTo d (fun n ↦ T (x n)) w → w = T z := rfl

@[grind =]
lemma hasClosedGraph_iff {d : X → X → ℝ} {T : X → X} :
    HasClosedGraph d T ↔
      ∀ (x : ℕ → X) (z w : X), BMetric.ConvergesTo d x z →
        BMetric.ConvergesTo d (fun n ↦ T (x n)) w → w = T z := Iff.rfl

/-- If $T$ satisfies `HasClosedGraph d T` and a Picard orbit $T^{[n]} x_0$ converges to $z$, then
$z$ is a fixed point of $T$. -/
theorem HasClosedGraph.isFixedPt_of_convergesTo_iterate {d : X → X → ℝ} {T : X → X}
    (hG : HasClosedGraph d T) {x₀ z : X} (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) :
    IsFixedPt T z := by
  have hshift : BMetric.ConvergesTo d (fun n ↦ T (T^[n] x₀)) z := by
    have h1 : (fun n ↦ T (T^[n] x₀)) = fun n ↦ T^[n + 1] x₀ :=
      funext fun n ↦ (iterate_succ_apply' T n x₀).symm
    rw [h1]
    exact hz.shift 1
  exact (hG (fun n ↦ T^[n] x₀) z z hz hshift).symm

/-- Every mapping $T : X \to X$ that is continuous with respect to `BMetric.inducedTopology d` on a
$b$-metric space $(X, d)$ has a sequentially closed graph (`HasClosedGraph d T`). -/
theorem hasClosedGraph_of_continuous_inducedTopology {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → X}
    (hT : @Continuous X X (BMetric.inducedTopology d) (BMetric.inducedTopology d) T) :
    HasClosedGraph d T := by
  let _ : TopologicalSpace X := BMetric.inducedTopology d
  intro x z w hx hTx
  have hxt : Tendsto x atTop (nhds z) := hd.tendsto_inducedTopology_iff_convergesTo.mpr hx
  have hTzt : Tendsto (fun n ↦ T (x n)) atTop (nhds (T z)) := (hT.tendsto z).comp hxt
  have hTzc : BMetric.ConvergesTo d (fun n ↦ T (x n)) (T z) :=
    hd.tendsto_inducedTopology_iff_convergesTo.mp hTzt
  exact hd.convergesTo_unique hTx hTzc

/-- On a metric space, `HasClosedGraph dist T` is equivalent to topological closedness of the
graph $\{(x, y) \in X \times X : y = Tx\}$. -/
theorem hasClosedGraph_dist_iff_isClosed [MetricSpace X] {T : X → X} :
    HasClosedGraph (dist : X → X → ℝ) T ↔ IsClosed {p : X × X | p.2 = T p.1} := by
  constructor
  · intro hG
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    obtain ⟨u, huS, hut⟩ := mem_closure_iff_seq_limit.mp hp
    have hx : BMetric.ConvergesTo dist (fun n ↦ (u n).1) p.1 :=
      BMetric.convergesTo_dist_iff.mpr ((continuous_fst.tendsto p).comp hut)
    have hTx : BMetric.ConvergesTo dist (fun n ↦ T (u n).1) p.2 := by
      have heq : (fun n ↦ T (u n).1) = fun n ↦ (u n).2 := funext fun n ↦ (huS n).symm
      rw [heq]
      exact BMetric.convergesTo_dist_iff.mpr ((continuous_snd.tendsto p).comp hut)
    exact hG (fun n ↦ (u n).1) p.1 p.2 hx hTx
  · intro hclosed x z w hx hTx
    have hxt : Tendsto x atTop (nhds z) := BMetric.convergesTo_dist_iff.mp hx
    have hTxt : Tendsto (fun n ↦ T (x n)) atTop (nhds w) := BMetric.convergesTo_dist_iff.mp hTx
    exact hclosed.mem_of_tendsto (hxt.prodMk_nhds hTxt) (Eventually.of_forall fun _ ↦ rfl)

/-- Every continuous self-map on a metric space satisfies `HasClosedGraph dist T`. -/
theorem hasClosedGraph_of_continuous [MetricSpace X] {T : X → X} (hT : Continuous T) :
    HasClosedGraph (dist : X → X → ℝ) T := by
  intro x z w hx hTx
  have hxt : Tendsto x atTop (nhds z) := BMetric.convergesTo_dist_iff.mp hx
  have hTxt : Tendsto (fun n ↦ T (x n)) atTop (nhds w) := BMetric.convergesTo_dist_iff.mp hTx
  exact tendsto_nhds_unique hTxt ((hT.tendsto z).comp hxt)

/-- A self-mapping $T : X \to X$ has a *complete graph* with respect to $d$ (Leader 1983,
Corollary 4) if whenever $(x_n)$ and $(T(x_n))$ are both $d$-Cauchy sequences, there exists
$z \in X$ such that $x_n \to z$ and $T(x_n) \to Tz$. On a metric space this is equivalent to
completeness of the graph $\{(x, Tx) : x \in X\} \subseteq X \times X$ (`IsComplete`). -/
def HasCompleteGraph (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x : ℕ → X, BMetric.IsCauchySeq d x → BMetric.IsCauchySeq d (fun n ↦ T (x n)) →
    ∃ z : X, BMetric.ConvergesTo d x z ∧ BMetric.ConvergesTo d (fun n ↦ T (x n)) (T z)

/-- Definitional unfolding of `HasCompleteGraph`. -/
lemma hasCompleteGraph_def (d : X → X → ℝ) (T : X → X) :
    HasCompleteGraph d T =
      ∀ x : ℕ → X, BMetric.IsCauchySeq d x → BMetric.IsCauchySeq d (fun n ↦ T (x n)) →
        ∃ z : X, BMetric.ConvergesTo d x z ∧ BMetric.ConvergesTo d (fun n ↦ T (x n)) (T z) :=
  rfl

@[grind =]
lemma hasCompleteGraph_iff {d : X → X → ℝ} {T : X → X} :
    HasCompleteGraph d T ↔
      ∀ x : ℕ → X, BMetric.IsCauchySeq d x → BMetric.IsCauchySeq d (fun n ↦ T (x n)) →
        ∃ z : X, BMetric.ConvergesTo d x z ∧ BMetric.ConvergesTo d (fun n ↦ T (x n)) (T z) :=
  Iff.rfl

/-- Every mapping with a complete graph on a $b$-metric space also has a sequentially closed
graph (`HasClosedGraph d T`). -/
theorem HasCompleteGraph.hasClosedGraph {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {T : X → X} (hG : HasCompleteGraph d T) : HasClosedGraph d T := by
  intro x z w hx hTx
  obtain ⟨z', hz', hTz'⟩ :=
    hG x (hd.isCauchySeq_of_convergesTo hx) (hd.isCauchySeq_of_convergesTo hTx)
  have hzeq : z = z' := hd.convergesTo_unique hx hz'
  subst hzeq
  exact hd.convergesTo_unique hTx hTz'

/-- On a complete $b$-metric space, every mapping with a sequentially closed graph has a complete
graph. -/
theorem HasClosedGraph.hasCompleteGraph_of_isComplete {d : X → X → ℝ}
    (hc : BMetric.IsComplete d) {T : X → X} (hG : HasClosedGraph d T) :
    HasCompleteGraph d T := by
  intro x hx hTx
  obtain ⟨z, hz⟩ := hc x hx
  obtain ⟨w, hw⟩ := hc (fun n ↦ T (x n)) hTx
  exact ⟨z, hz, hG x z w hz hw ▸ hw⟩

/-- On a complete metric space, `HasClosedGraph dist T` implies `HasCompleteGraph dist T`. -/
theorem HasClosedGraph.hasCompleteGraph [MetricSpace X] [CompleteSpace X] {T : X → X}
    (hG : HasClosedGraph (dist : X → X → ℝ) T) : HasCompleteGraph (dist : X → X → ℝ) T :=
  hG.hasCompleteGraph_of_isComplete (BMetric.isComplete_dist_iff.mpr inferInstance)

/-- On a metric space, `HasCompleteGraph dist T` is equivalent to completeness of the graph
$\{(x, y) \in X \times X : y = Tx\}$. -/
theorem hasCompleteGraph_dist_iff_isComplete [MetricSpace X] {T : X → X} :
    HasCompleteGraph (dist : X → X → ℝ) T ↔ IsComplete {p : X × X | p.2 = T p.1} := by
  let S : Set (X × X) := {p : X × X | p.2 = T p.1}
  constructor
  · intro hG f hf hf_le
    rw [Metric.cauchy_iff] at hf
    have hf_choose : ∀ n : ℕ, ∃ t ∈ f.sets, t ⊆ S ∧ ∀ a ∈ t, ∀ b ∈ t,
        dist a b < (1 / 2 : ℝ) ^ n := fun n ↦ by
      obtain ⟨t, ht_f, ht_diam⟩ := hf.2 ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨t ∩ S, f.inter_sets ht_f (hf_le (mem_principal_self S)),
        Set.inter_subset_right, fun a ha b hb ↦ ht_diam a ha.1 b hb.1⟩
    choose t ht_f ht_S ht_diam using hf_choose
    let a : ℕ → Set (X × X) := Nat.rec (t 0) fun n s ↦ s ∩ t (n + 1)
    have ha_f : ∀ n, a n ∈ f.sets := fun n ↦ by
      induction n with
      | zero => exact ht_f 0
      | succ n ih => exact f.inter_sets ih (ht_f (n + 1))
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
    have ha_sub : ∀ n, a n ⊆ t n := fun n ↦ by
      cases n <;> [exact Subset.rfl; exact Set.inter_subset_right]
    choose u hu using fun n ↦ hf.1.nonempty_of_mem (ha_f n)
    have hu_cau : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨N, fun m hm n hn ↦
        (ht_diam N _ (ha_sub N (ha_anti hm (hu m))) _ (ha_sub N (ha_anti hn (hu n)))).trans hN⟩
    have huS : ∀ n, (u n).2 = T (u n).1 := fun n ↦ ht_S n (ha_sub n (hu n))
    have hTx_cau : CauchySeq (fun n ↦ T (u n).1) := by
      have heq : (fun n ↦ T (u n).1) = fun n ↦ (u n).2 := funext fun n ↦ (huS n).symm
      exact heq ▸ uniformContinuous_snd.comp_cauchySeq hu_cau
    obtain ⟨z, hz, hTz⟩ := hG (fun n ↦ (u n).1)
      (BMetric.isCauchySeq_dist_iff.mpr (uniformContinuous_fst.comp_cauchySeq hu_cau))
      (BMetric.isCauchySeq_dist_iff.mpr hTx_cau)
    have hTz_snd : Tendsto (fun n ↦ (u n).2) atTop (nhds (T z)) := by
      have heq : (fun n ↦ (u n).2) = fun n ↦ T (u n).1 := funext huS
      exact heq ▸ BMetric.convergesTo_dist_iff.mp hTz
    have hu_lim : Tendsto u atTop (nhds (z, T z)) :=
      (BMetric.convergesTo_dist_iff.mp hz).prodMk_nhds hTz_snd
    refine ⟨(z, T z), rfl, fun W hW ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 2) (half_pos hε)
    refine f.mem_of_superset (ha_f (max N M)) fun q hq ↦ hball ?_
    have h1 : dist q (u (max N M)) < (1 / 2 : ℝ) ^ (max N M) :=
      ht_diam (max N M) q (ha_sub (max N M) hq) (u (max N M)) (ha_sub (max N M) (hu (max N M)))
    have h2 : (1 / 2 : ℝ) ^ (max N M) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N M)
    have h3 : dist (u (max N M)) (z, T z) < ε / 2 := hM (max N M) (le_max_right N M)
    rw [Metric.mem_ball]; linarith [dist_triangle q (u (max N M)) (z, T z)]
  · intro hcomp x hx hTx
    have hpair_cau : CauchySeq (fun n ↦ (x n, T (x n))) :=
      (BMetric.isCauchySeq_dist_iff.mp hx).prodMk (BMetric.isCauchySeq_dist_iff.mp hTx)
    obtain ⟨⟨z, w⟩, (hzw_mem : w = T z), hzw⟩ :=
      cauchySeq_tendsto_of_isComplete hcomp (fun _ ↦ rfl) hpair_cau
    subst hzw_mem
    exact ⟨z, BMetric.convergesTo_dist_iff.mpr ((continuous_fst.tendsto (z, T z)).comp hzw),
      BMetric.convergesTo_dist_iff.mpr ((continuous_snd.tendsto (z, T z)).comp hzw)⟩

/-- Every continuous self-map on a complete metric space satisfies `HasCompleteGraph dist T`. -/
theorem hasCompleteGraph_of_continuous [MetricSpace X] [CompleteSpace X] {T : X → X}
    (hT : Continuous T) : HasCompleteGraph (dist : X → X → ℝ) T :=
  (hasClosedGraph_of_continuous hT).hasCompleteGraph

/-- If $T$ satisfies `HasCompleteGraph dist T` on a metric space and $(T^{[n]} x_0)$ is Cauchy, then
$(T^{[n]} x_0)$ converges to a fixed point of $T$. -/
theorem HasCompleteGraph.exists_tendsto_and_isFixedPt_of_cauchySeq_iterate [MetricSpace X]
    {T : X → X} (hG : HasCompleteGraph (dist : X → X → ℝ) T) {x₀ : X}
    (hcau : CauchySeq (fun n ↦ T^[n] x₀)) :
    ∃ z : X, IsFixedPt T z ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z) := by
  have hcau_shift : CauchySeq (fun n ↦ T (T^[n] x₀)) := by
    have heq : (fun n ↦ T (T^[n] x₀)) = fun n ↦ T^[n + 1] x₀ :=
      funext fun n ↦ (iterate_succ_apply' T n x₀).symm
    rw [heq]
    exact hcau.comp_tendsto (tendsto_add_atTop_nat 1)
  obtain ⟨z, hz, hTz⟩ :=
    hG (fun n ↦ T^[n] x₀) (BMetric.isCauchySeq_dist_iff.mpr hcau)
      (BMetric.isCauchySeq_dist_iff.mpr hcau_shift)
  have hz' : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z) := BMetric.convergesTo_dist_iff.mp hz
  have hTz' : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds (T z)) := by
    have heq : (fun n ↦ T^[n + 1] x₀) = fun n ↦ T (T^[n] x₀) :=
      funext fun n ↦ iterate_succ_apply' T n x₀
    rw [heq]
    exact BMetric.convergesTo_dist_iff.mp hTz
  have hfix : IsFixedPt T z :=
    tendsto_nhds_unique hTz' ((tendsto_add_atTop_iff_nat 1).mpr hz')
  exact ⟨z, hfix, hz'⟩

end Preliminaries

/-! ### Right-Upper and Right-Lower Semicontinuity -/

section RightSemicontinuity

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is *upper semicontinuous from the right* on
$S \subseteq \mathbb{R}$ if for every $t \in S$ and every $a > \varphi(t)$, one has
$\varphi(s) < a$ for all $s \ge t$ sufficiently close to $t$. -/
def IsRightUSCOn (φ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ a : ℝ, φ t < a → ∀ᶠ s in nhdsWithin t (Set.Ici t), φ s < a

/-- Definitional unfolding of `IsRightUSCOn`. -/
lemma isRightUSCOn_def (φ : ℝ → ℝ) (S : Set ℝ) :
    IsRightUSCOn φ S =
      (∀ t ∈ S, ∀ a : ℝ, φ t < a → ∀ᶠ s in nhdsWithin t (Set.Ici t), φ s < a) := rfl

@[grind =]
lemma isRightUSCOn_iff {φ : ℝ → ℝ} {S : Set ℝ} :
    IsRightUSCOn φ S ↔
      ∀ t ∈ S, ∀ a : ℝ, φ t < a → ∀ᶠ s in nhdsWithin t (Set.Ici t), φ s < a := Iff.rfl

/-- `IsRightUSCOn φ S` coincides pointwise on $S$ with Mathlib's
`UpperSemicontinuousWithinAt φ (Set.Ici t) t`. -/
theorem isRightUSCOn_iff_upperSemicontinuousWithinAt {φ : ℝ → ℝ} {S : Set ℝ} :
    IsRightUSCOn φ S ↔ ∀ t ∈ S, UpperSemicontinuousWithinAt φ (Set.Ici t) t := Iff.rfl

/-- Explicit $\delta$-characterization of right-upper semicontinuity on $S$. -/
theorem isRightUSCOn_iff_exists_delta {φ : ℝ → ℝ} {S : Set ℝ} :
    IsRightUSCOn φ S ↔
      ∀ t ∈ S, ∀ a : ℝ, φ t < a → ∃ δ > 0, ∀ s : ℝ, t ≤ s → s < t + δ → φ s < a := by
  refine forall₂_congr fun t _ ↦ forall₂_congr fun a _ ↦ ?_
  change {s : ℝ | φ s < a} ∈ nhdsWithin t (Set.Ici t) ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hts hlt ↦ h ⟨?_, hts⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hs ↦ h s hs.2 ?_⟩
    have hdist : dist s t < δ := hs.1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hdist
    linarith

/-- Right-upper semicontinuity formulated via strict right-hand neighborhoods `Set.Ioi t` is
equivalent to `IsRightUSCOn`. -/
theorem isRightUSCOn_iff_Ioi {φ : ℝ → ℝ} {S : Set ℝ} :
    IsRightUSCOn φ S ↔
      ∀ t ∈ S, ∀ a : ℝ, φ t < a → ∀ᶠ s in nhdsWithin t (Set.Ioi t), φ s < a := by
  rw [isRightUSCOn_iff_exists_delta]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun a ha ↦ ?_
  change _ ↔ {s : ℝ | φ s < a} ∈ nhdsWithin t (Set.Ioi t)
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hs ↦ h s (le_of_lt hs.2) ?_⟩
    have hdist : dist s t < δ := hs.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.2)] at hdist
    linarith
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hts hlt ↦ ?_⟩
    rcases eq_or_lt_of_le hts with rfl | hgt
    · exact ha
    · refine h ⟨?_, hgt⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith

/-- Pointwise $\delta$-witness extraction for `IsRightUSCOn`. -/
theorem IsRightUSCOn.exists_delta {φ : ℝ → ℝ} {S : Set ℝ} (hφ : IsRightUSCOn φ S) {t : ℝ}
    (ht : t ∈ S) {a : ℝ} (ha : φ t < a) :
    ∃ δ > 0, ∀ s : ℝ, t ≤ s → s < t + δ → φ s < a :=
  isRightUSCOn_iff_exists_delta.mp hφ t ht a ha

/-- Monotonicity of `IsRightUSCOn` with respect to the domain set. -/
theorem IsRightUSCOn.mono {φ : ℝ → ℝ} {S T : Set ℝ} (h : IsRightUSCOn φ T) (hST : S ⊆ T) :
    IsRightUSCOn φ S :=
  fun t ht ↦ h t (hST ht)

/-- Every globally upper semicontinuous function on $\mathbb{R}$ is right-upper semicontinuous on
any subset $S$. -/
theorem isRightUSCOn_of_upperSemicontinuous {φ : ℝ → ℝ} (hφ : UpperSemicontinuous φ)
    (S : Set ℝ) : IsRightUSCOn φ S :=
  fun t _ ↦ hφ.upperSemicontinuousWithinAt (Set.Ici t) t

/-- Upper semicontinuity on $(0, \infty)$ implies right-upper semicontinuity on $(0, \infty)$. -/
theorem isRightUSCOn_Ioi_of_upperSemicontinuousOn {φ : ℝ → ℝ}
    (hφ : UpperSemicontinuousOn φ (Set.Ioi 0)) : IsRightUSCOn φ (Set.Ioi 0) :=
  fun t ht ↦ (hφ t ht).mono fun _ hs ↦ lt_of_lt_of_le ht hs

/-- Upper semicontinuity on $[0, \infty)$ implies right-upper semicontinuity on $[0, \infty)$. -/
theorem isRightUSCOn_Ici_of_upperSemicontinuousOn {φ : ℝ → ℝ}
    (hφ : UpperSemicontinuousOn φ (Set.Ici 0)) : IsRightUSCOn φ (Set.Ici 0) :=
  fun t ht ↦ (hφ t ht).mono fun _ hs ↦ le_trans ht hs

/-- Every continuous function on $\mathbb{R}$ is right-upper semicontinuous on any subset $S$. -/
theorem isRightUSCOn_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) (S : Set ℝ) :
    IsRightUSCOn φ S :=
  fun _ _ _ ha ↦ ((hφ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds) (Iio_mem_nhds ha)

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is *lower semicontinuous from the right* on
$S \subseteq \mathbb{R}$ if for every $t \in S$ and every $a < f(t)$, one has $a < f(s)$ for all
$s \ge t$ sufficiently close to $t$. -/
def IsRightLSCOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ a : ℝ, a < f t → ∀ᶠ s in nhdsWithin t (Set.Ici t), a < f s

/-- Definitional unfolding of `IsRightLSCOn`. -/
lemma isRightLSCOn_def (f : ℝ → ℝ) (S : Set ℝ) :
    IsRightLSCOn f S =
      (∀ t ∈ S, ∀ a : ℝ, a < f t → ∀ᶠ s in nhdsWithin t (Set.Ici t), a < f s) := rfl

@[grind =]
lemma isRightLSCOn_iff {f : ℝ → ℝ} {S : Set ℝ} :
    IsRightLSCOn f S ↔
      ∀ t ∈ S, ∀ a : ℝ, a < f t → ∀ᶠ s in nhdsWithin t (Set.Ici t), a < f s := Iff.rfl

/-- `IsRightLSCOn f S` coincides pointwise on $S$ with Mathlib's
`LowerSemicontinuousWithinAt f (Set.Ici t) t`. -/
theorem isRightLSCOn_iff_lowerSemicontinuousWithinAt {f : ℝ → ℝ} {S : Set ℝ} :
    IsRightLSCOn f S ↔ ∀ t ∈ S, LowerSemicontinuousWithinAt f (Set.Ici t) t := Iff.rfl

/-- Explicit $\delta$-characterization of right-lower semicontinuity on $S$. -/
theorem isRightLSCOn_iff_exists_delta {f : ℝ → ℝ} {S : Set ℝ} :
    IsRightLSCOn f S ↔
      ∀ t ∈ S, ∀ a : ℝ, a < f t → ∃ δ > 0, ∀ s : ℝ, t ≤ s → s < t + δ → a < f s := by
  refine forall₂_congr fun t _ ↦ forall₂_congr fun a _ ↦ ?_
  change {s : ℝ | a < f s} ∈ nhdsWithin t (Set.Ici t) ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hts hlt ↦ h ⟨?_, hts⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s hs ↦ h s hs.2 ?_⟩
    have hdist : dist s t < δ := hs.1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hdist
    linarith

/-- Pointwise $\delta$-witness extraction for `IsRightLSCOn`. -/
theorem IsRightLSCOn.exists_delta {f : ℝ → ℝ} {S : Set ℝ} (hf : IsRightLSCOn f S) {t : ℝ}
    (ht : t ∈ S) {a : ℝ} (ha : a < f t) :
    ∃ δ > 0, ∀ s : ℝ, t ≤ s → s < t + δ → a < f s :=
  isRightLSCOn_iff_exists_delta.mp hf t ht a ha

/-- Monotonicity of `IsRightLSCOn` with respect to the domain set. -/
theorem IsRightLSCOn.mono {f : ℝ → ℝ} {S T : Set ℝ} (h : IsRightLSCOn f T) (hST : S ⊆ T) :
    IsRightLSCOn f S :=
  fun t ht ↦ h t (hST ht)

/-- Every globally lower semicontinuous function on $\mathbb{R}$ is right-lower semicontinuous on
any subset $S$. -/
theorem isRightLSCOn_of_lowerSemicontinuous {f : ℝ → ℝ} (hf : LowerSemicontinuous f)
    (S : Set ℝ) : IsRightLSCOn f S :=
  fun t _ ↦ hf.lowerSemicontinuousWithinAt (Set.Ici t) t

/-- If $\varphi$ is right-upper semicontinuous on $S$, then $t \mapsto t - \varphi(t)$ is
right-lower semicontinuous on $S$. -/
theorem IsRightUSCOn.isRightLSCOn_sub_id {φ : ℝ → ℝ} {S : Set ℝ} (hφ : IsRightUSCOn φ S) :
    IsRightLSCOn (fun t ↦ t - φ t) S := by
  rw [isRightLSCOn_iff_exists_delta]
  intro t ht a ha
  let ε : ℝ := (t - φ t) - a
  have hε : 0 < ε := sub_pos.mpr ha
  obtain ⟨δ, hδ, hδφ⟩ := hφ.exists_delta ht (show φ t < φ t + ε / 2 by linarith)
  refine ⟨δ, hδ, fun s hts hlt ↦ ?_⟩
  have hφs : φ s < φ t + ε / 2 := hδφ s hts hlt
  have hε_def : ε = (t - φ t) - a := rfl
  linarith

/-- If $\varphi$ is upper semicontinuous on $S$, then $t \mapsto t - \varphi(t)$ is lower
semicontinuous on $S$. -/
theorem lowerSemicontinuousOn_sub_id_of_upperSemicontinuousOn {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : UpperSemicontinuousOn φ S) : LowerSemicontinuousOn (fun t ↦ t - φ t) S := by
  intro t ht a ha
  change a < t - φ t at ha
  let ε : ℝ := (t - φ t) - a
  have hε : 0 < ε := sub_pos.mpr ha
  have h1 : ∀ᶠ s in nhdsWithin t S, φ s < φ t + ε / 2 :=
    hφ t ht (φ t + ε / 2) (by linarith)
  have h2 : ∀ᶠ s in nhdsWithin t S, t - ε / 2 < s :=
    ((continuous_id.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (Ioi_mem_nhds (show t - ε / 2 < t by linarith))
  filter_upwards [h1, h2] with s hs1 hs2
  change a < s - φ s
  have hε_def : ε = (t - φ t) - a := rfl
  linarith

/-- If $\varphi$ is globally upper semicontinuous on $\mathbb{R}$, then $t \mapsto t - \varphi(t)$
is globally lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_sub_id_of_upperSemicontinuous {φ : ℝ → ℝ}
    (hφ : UpperSemicontinuous φ) : LowerSemicontinuous (fun t ↦ t - φ t) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact lowerSemicontinuousOn_sub_id_of_upperSemicontinuousOn (hφ.upperSemicontinuousOn Set.univ)

end RightSemicontinuity

/-! ### Compact-Interval Positive Infimum: Counterexample and Repaired LSC Theorem -/

section PositiveInfimum

/-- Right-continuous strictly positive function on $[1, 2]$ whose infimum on $[1, 2]$ vanishes:
$f(t) = 2 - t$ for $t < 2$ and $f(t) = 1$ for $t \ge 2$. -/
noncomputable def rightLSCCounterexampleFun (t : ℝ) : ℝ :=
  if t < 2 then 2 - t else 1

/-- Definitional unfolding of `rightLSCCounterexampleFun`. -/
lemma rightLSCCounterexampleFun_def (t : ℝ) :
    rightLSCCounterexampleFun t = if t < 2 then 2 - t else 1 := rfl

private lemma rightLSCCounterexampleFun_of_lt {t : ℝ} (ht : t < 2) :
    rightLSCCounterexampleFun t = 2 - t := by rw [rightLSCCounterexampleFun_def]; split_ifs; rfl

private lemma rightLSCCounterexampleFun_of_ge {t : ℝ} (ht : 2 ≤ t) :
    rightLSCCounterexampleFun t = 1 := by
  rw [rightLSCCounterexampleFun_def]; split_ifs with hlt <;> [linarith; rfl]

/-- `rightLSCCounterexampleFun` is right-continuous at every real number $t \in \mathbb{R}$. -/
theorem continuousWithinAt_Ici_rightLSCCounterexampleFun (t : ℝ) :
    ContinuousWithinAt rightLSCCounterexampleFun (Set.Ici t) t := by
  rcases lt_or_ge t 2 with ht | ht
  · have hcont : ContinuousWithinAt (fun s : ℝ ↦ 2 - s) (Set.Ici t) t :=
      (continuous_const.sub continuous_id).continuousWithinAt
    refine hcont.congr_of_eventuallyEq ?_ (rightLSCCounterexampleFun_of_lt ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
    exact rightLSCCounterexampleFun_of_lt hs
  · have hconst : ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici t) t :=
      continuousWithinAt_const
    refine hconst.congr_of_eventuallyEq ?_ (rightLSCCounterexampleFun_of_ge ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact rightLSCCounterexampleFun_of_ge (ht.trans hs)

/-- `rightLSCCounterexampleFun` is lower semicontinuous from the right on $[1, 2]$. -/
theorem isRightLSCOn_rightLSCCounterexampleFun :
    IsRightLSCOn rightLSCCounterexampleFun (Set.Icc 1 2) :=
  fun t _ _ ha ↦ (continuousWithinAt_Ici_rightLSCCounterexampleFun t) (Ioi_mem_nhds ha)

/-- `rightLSCCounterexampleFun` is also lower semicontinuous within
$[t, 2] = [t, \infty) \cap [1, 2]$ at every $t \in [1, 2]$. -/
theorem lowerSemicontinuousWithinAt_Icc_rightLSCCounterexampleFun :
    ∀ t ∈ Set.Icc (1 : ℝ) 2,
      LowerSemicontinuousWithinAt rightLSCCounterexampleFun (Set.Icc t 2) t :=
  fun t ht ↦ LowerSemicontinuousWithinAt.mono
    (isRightLSCOn_rightLSCCounterexampleFun t ht) Set.Icc_subset_Ici_self

/-- `rightLSCCounterexampleFun` is strictly positive at every point of $[1, 2]$. -/
theorem pos_on_Icc_rightLSCCounterexampleFun :
    ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < rightLSCCounterexampleFun t := fun t ht ↦ by
  rw [rightLSCCounterexampleFun_def]; split_ifs <;> linarith [ht.2]

/-- Despite $0 < 1 < 2$, strict positivity on $[1, 2]$, and right-continuity everywhere, the
infimum $\inf_{t \in [1, 2]} f(t)$ of `rightLSCCounterexampleFun` equals $0$. -/
theorem sInf_image_Icc_rightLSCCounterexampleFun :
    sInf (rightLSCCounterexampleFun '' Set.Icc 1 2) = 0 := by
  have hne : (rightLSCCounterexampleFun '' Set.Icc (1 : ℝ) 2).Nonempty :=
    (Set.nonempty_Icc.mpr (by norm_num)).image rightLSCCounterexampleFun
  have h0 : ∀ y ∈ rightLSCCounterexampleFun '' Set.Icc (1 : ℝ) 2, 0 ≤ y := by
    rintro _ ⟨t, ht, rfl⟩; exact (pos_on_Icc_rightLSCCounterexampleFun t ht).le
  have hbdd : BddBelow (rightLSCCounterexampleFun '' Set.Icc (1 : ℝ) 2) := ⟨0, h0⟩
  refine le_antisymm ?_ (le_csInf hne h0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε) zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_le_half : η ≤ ε / 2 := min_le_left _ _
  have ht_mem : (2 - η) ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hval : rightLSCCounterexampleFun (2 - η) = η := by
    rw [rightLSCCounterexampleFun_of_lt (by linarith)]; ring
  have hle : sInf (rightLSCCounterexampleFun '' Set.Icc 1 2) ≤
      rightLSCCounterexampleFun (2 - η) := csInf_le hbdd ⟨2 - η, ht_mem, rfl⟩
  linarith

/-- Indexed infimum formulation of `sInf_image_Icc_rightLSCCounterexampleFun`. -/
theorem iInf_Icc_rightLSCCounterexampleFun :
    (⨅ t : Set.Icc (1 : ℝ) 2, rightLSCCounterexampleFun t) = 0 := by
  rw [← sInf_image', sInf_image_Icc_rightLSCCounterexampleFun]

/-- **Positive Infimum of Lower Semicontinuous Functions on Compact Intervals**: if $a \le b$ and
$f : \mathbb{R} \to \mathbb{R}$ is strictly positive and lower semicontinuous on $[a, b]$, then
$\inf_{t \in [a, b]} f(t) > 0$. -/
theorem pos_sInf_image_Icc_of_lowerSemicontinuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Icc a b, 0 < f t) (hf : LowerSemicontinuousOn f (Set.Icc a b)) :
    0 < sInf (f '' Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨w, hw, hmin⟩ := hf.exists_isMinOn hne isCompact_Icc
  refine lt_of_lt_of_le (hpos w hw) (le_csInf (hne.image f) ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact isMinOn_iff.mp hmin t ht

/-- Positive-ray specialization of `pos_sInf_image_Icc_of_lowerSemicontinuousOn`: if $0 < a \le b$,
$f(t) > 0$ for all $t > 0$, and $f$ is lower semicontinuous on $[a, b]$, then
$\inf_{t \in [a, b]} f(t) > 0$. -/
theorem pos_sInf_image_Icc_of_pos_of_lowerSemicontinuousOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hpos : ∀ t > 0, 0 < f t) (hf : LowerSemicontinuousOn f (Set.Icc a b)) :
    0 < sInf (f '' Set.Icc a b) :=
  pos_sInf_image_Icc_of_lowerSemicontinuousOn hab (fun t ht ↦ hpos t (lt_of_lt_of_le ha ht.1)) hf

/-- Lower-bound witness form: if $a \le b$ and $f$ is strictly positive and lower semicontinuous on
$[a, b]$, there exists $c > 0$ such that $c \le f(t)$ for all $t \in [a, b]$. -/
theorem exists_pos_le_Icc_of_lowerSemicontinuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Icc a b, 0 < f t) (hf : LowerSemicontinuousOn f (Set.Icc a b)) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ f t := by
  have hbdd : BddBelow (f '' Set.Icc a b) := hf.bddBelow_of_isCompact isCompact_Icc
  exact ⟨sInf (f '' Set.Icc a b), pos_sInf_image_Icc_of_lowerSemicontinuousOn hab hpos hf,
    fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩⟩

/-- Gap witness for upper semicontinuous control functions: if $a \le b$, $\varphi(t) < t$ for all
$t \in [a, b]$, and $\varphi$ is upper semicontinuous on $[a, b]$, there exists $c > 0$ such that
$c \le t - \varphi(t)$ for all $t \in [a, b]$. -/
theorem exists_pos_le_sub_Icc_of_upperSemicontinuousOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hlt : ∀ t ∈ Set.Icc a b, φ t < t) (hφ : UpperSemicontinuousOn φ (Set.Icc a b)) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ t - φ t :=
  exists_pos_le_Icc_of_lowerSemicontinuousOn hab (fun t ht ↦ sub_pos.mpr (hlt t ht))
    (lowerSemicontinuousOn_sub_id_of_upperSemicontinuousOn hφ)

/-- Positive-ray gap witness for upper semicontinuous control functions: if $0 < a \le b$,
$\varphi(t) < t$ for all $t > 0$, and $\varphi$ is upper semicontinuous on $[a, b]$, there exists
$c > 0$ such that $c \le t - \varphi(t)$ for all $t \in [a, b]$. -/
theorem exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hlt : ∀ t > 0, φ t < t) (hφ : UpperSemicontinuousOn φ (Set.Icc a b)) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ t - φ t :=
  exists_pos_le_sub_Icc_of_upperSemicontinuousOn hab (fun t ht ↦ hlt t (lt_of_lt_of_le ha ht.1)) hφ

end PositiveInfimum

/-! ### Leader's Convergence and Fixed-Point Theorem -/

section LeaderFixedPoint

variable {X : Type*}

private lemma dist_iterate_mul_lt {d : X → X → ℝ} {T : X → X} {ε δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : ∀ x y : X, d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε) {m : ℕ} (hm : 1 ≤ m)
    {u v : X} (huv : d u v < ε + δ) :
    d (T^[m * r] u) (T^[m * r] v) < ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    simpa only [Nat.zero_add, Nat.one_mul] using hr u v huv
  | succ k ih =>
    have hstep : d (T^[(k + 1) * r] u) (T^[(k + 1) * r] v) < ε + δ :=
      lt_trans ih (lt_add_of_pos_right ε hδ)
    have hrew : (k + 1 + 1) * r = r + (k + 1) * r := by ring
    rw [hrew, iterate_add_apply, iterate_add_apply]
    exact hr _ _ hstep

/-- Every positive iterate $T^{[k]}$ ($k \ge 1$) of a Leader contraction is again a Leader
contraction. -/
theorem IsLeaderContraction.iterate {d : X → X → ℝ} {T : X → X} (hT : IsLeaderContraction d T)
    {k : ℕ} (hk : 1 ≤ k) : IsLeaderContraction d (T^[k]) := by
  intro ε hε
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT ε hε
  refine ⟨δ, hδ, r, hr1, fun x y hxy ↦ ?_⟩
  rw [← iterate_mul]
  exact dist_iterate_mul_lt hδ hr hk hxy

private lemma exists_dist_iterate_lt {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {S : X → X} (hS : IsLeaderContraction d S) (u v : X) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, d (S^[k] u) (S^[k] v) < η := by
  let a : ℕ → ℝ := fun k ↦ d (S^[k] u) (S^[k] v)
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hd.nonneg _ _⟩
  have hL_nonneg : 0 ≤ ⨅ k, a k := le_ciInf fun k ↦ hd.nonneg _ _
  have hL_zero : (⨅ k, a k) = 0 := by
    refine le_antisymm ?_ hL_nonneg
    by_contra hnot
    have hL_pos : 0 < ⨅ k, a k := lt_of_not_ge hnot
    obtain ⟨δ, hδ, q, _, hq⟩ := hS (⨅ k, a k) hL_pos
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ m, a m) hδ)
    have hnext : a (q + k) < ⨅ m, a m := by
      change d (S^[q + k] u) (S^[q + k] v) < ⨅ m, a m
      rw [iterate_add_apply, iterate_add_apply]
      exact hq (S^[k] u) (S^[k] v) hk
    exact not_lt_of_ge (ciInf_le hbdd (q + k)) hnext
  exact exists_lt_of_ciInf_lt (hL_zero.symm ▸ hη)

/-- **Asymptotic Equivalence of Picard Orbits**: for any Leader contraction $T$ on any $b$-metric
space $(X, d)$, $\lim_{n \to \infty} d(T^{[n]} x, T^{[n]} y) = 0$ for all $x, y \in X$. -/
theorem IsLeaderContraction.tendsto_dist_iterate_zero {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → X} (hT : IsLeaderContraction d T) (x y : X) :
    Tendsto (fun n ↦ d (T^[n] x) (T^[n] y)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT ε hε
  have hS : IsLeaderContraction d (T^[r]) := hT.iterate hr1
  have hex : ∀ c : Fin r, ∃ k : ℕ,
      d ((T^[r])^[k] (T^[c.1] x)) ((T^[r])^[k] (T^[c.1] y)) < ε + δ :=
    fun c ↦ exists_dist_iterate_lt hd hS (T^[c.1] x) (T^[c.1] y) (add_pos hε hδ)
  choose k hk using hex
  let K : ℕ := Finset.univ.sup k + 1
  refine ⟨K * r, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  let c : Fin r := ⟨n % r, Nat.mod_lt n hr1⟩
  let q : ℕ := n / r
  have hq_ge : K ≤ q := by
    have hdiv := Nat.div_add_mod n r
    have hmod : n % r < r := Nat.mod_lt n hr1
    by_contra hlt
    have hq1 : q + 1 ≤ K := Nat.succ_le_of_lt (lt_of_not_ge hlt)
    have hmul : r * (q + 1) ≤ r * K := Nat.mul_le_mul_left r hq1
    have hn_lt : n < K * r := by
      calc n = r * q + n % r := hdiv.symm
        _ < r * q + r := Nat.add_lt_add_left hmod (r * q)
        _ = r * (q + 1) := by ring
        _ ≤ r * K := hmul
        _ = K * r := mul_comm r K
    exact not_lt_of_ge hn hn_lt
  have hkc_le : k c + 1 ≤ K := Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ c))
  have hm_ge : 1 ≤ q - k c := by omega
  have hdecomp : n = (q - k c) * r + (k c * r + c.1) := by
    have hdiv : n = r * q + c.1 := (Nat.div_add_mod n r).symm
    have hq_sub : (q - k c) + k c = q := Nat.sub_add_cancel (by omega : k c ≤ q)
    calc n = r * q + c.1 := hdiv
      _ = r * ((q - k c) + k c) + c.1 := by congr 2; exact hq_sub.symm
      _ = (q - k c) * r + (k c * r + c.1) := by ring
  have hnx : T^[n] x = T^[(q - k c) * r] ((T^[r])^[k c] (T^[c.1] x)) := by
    rw [hdecomp, iterate_add_apply T ((q - k c) * r) (k c * r + c.1) x,
      iterate_add_apply T (k c * r) c.1 x, ← iterate_mul T r (k c), mul_comm (k c) r]
  have hny : T^[n] y = T^[(q - k c) * r] ((T^[r])^[k c] (T^[c.1] y)) := by
    rw [hdecomp, iterate_add_apply T ((q - k c) * r) (k c * r + c.1) y,
      iterate_add_apply T (k c * r) c.1 y, ← iterate_mul T r (k c), mul_comm (k c) r]
  rw [hnx, hny]
  exact dist_iterate_mul_lt hδ hr hm_ge (hk c)

/-- Fixed points of a Leader contraction on any $b$-metric space are unique. -/
theorem IsLeaderContraction.eq_of_isFixedPt {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {T : X → X} (hT : IsLeaderContraction d T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y := by
  have htend := hT.tendsto_dist_iterate_zero hd x y
  have hconst : (fun n ↦ d (T^[n] x) (T^[n] y)) = fun _ ↦ d x y :=
    funext fun n ↦ by rw [hx.iterate n, hy.iterate n]
  rw [hconst] at htend
  exact hd.eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds htend)

/-- On any $b$-metric space, if one Picard orbit $T^{[n]} x_0$ of a Leader contraction converges to
$z$, then every Picard orbit $T^{[n]} x$ converges to $z$. -/
theorem IsLeaderContraction.convergesTo_of_convergesTo_orbit {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → X} (hT : IsLeaderContraction d T) {x₀ z : X}
    (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) (x : X) :
    BMetric.ConvergesTo d (fun n ↦ T^[n] x) z := by
  rw [hd.convergesTo_iff_eps]
  intro ε hε
  have hη : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hT.tendsto_dist_iterate_zero hd x x₀) _ hη
  obtain ⟨N₂, hN₂⟩ := (hd.convergesTo_iff_eps.mp hz) _ hη
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : d (T^[n] x) (T^[n] x₀) < ε / (2 * s) := by
    simpa [Real.dist_eq, abs_of_nonneg (hd.nonneg _ _)] using hN₁ n ((le_max_left _ _).trans hn)
  have h2 : d (T^[n] x₀) z < ε / (2 * s) := hN₂ n ((le_max_right _ _).trans hn)
  have htri : d (T^[n] x) z ≤ s * (d (T^[n] x) (T^[n] x₀) + d (T^[n] x₀) z) :=
    hd.triangle (T^[n] x) z (T^[n] x₀)
  have hmul : s * (d (T^[n] x) (T^[n] x₀) + d (T^[n] x₀) z) < s * (2 * (ε / (2 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) hd.pos
  have hsne : s ≠ 0 := hd.pos.ne'
  have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
  linarith

/-- Any fixed point $z$ of a Leader contraction on a $b$-metric space is automatically a
contractive fixed point. -/
theorem IsLeaderContraction.isContractiveFixedPt_of_isFixedPt {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → X} (hT : IsLeaderContraction d T) {z : X}
    (hz : IsFixedPt T z) : IsContractiveFixedPt d T z := by
  have hz_conv : BMetric.ConvergesTo d (fun n ↦ T^[n] z) z := by
    have hconst : (fun n ↦ T^[n] z) = fun _ ↦ z := funext fun n ↦ hz.iterate n
    rw [hconst]
    exact hd.convergesTo_const z
  exact ⟨hz, fun x ↦ hT.convergesTo_of_convergesTo_orbit hd hz_conv x⟩

/-- **Leader's Cauchy Orbit Theorem (Leader 1983)**: on a metric space, every Picard orbit
$(T^{[n]} x)_{n \in \mathbb{N}}$ of a Leader contraction is a Cauchy sequence. -/
theorem IsLeaderContraction.cauchySeq_iterate [MetricSpace X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (x : X) :
    CauchySeq (fun n ↦ T^[n] x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, r, hr1, hr⟩ := hT (ε / 4) (by positivity)
  let δ : ℝ := min δ₀ (ε / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_q : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist x (T^[r] x))
      δ hδ_pos
  have hstep_r : ∀ n ≥ N₁, dist (T^[n] x) (T^[n + r] x) < δ := fun n hn ↦ by
    have hlt := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← iterate_add_apply] at hlt
    exact hlt
  have hmult_r : ∀ (k n : ℕ), N₁ ≤ n → dist (T^[n] x) (T^[n + k * r] x) < ε / 4 + δ := by
    intro k
    induction k with
    | zero =>
      intro n _
      simp only [Nat.zero_mul, Nat.add_zero, dist_self]
      positivity
    | succ k ih =>
      intro n hn
      have hih : dist (T^[n] x) (T^[n + k * r] x) < ε / 4 + δ₀ :=
        lt_of_lt_of_le (ih n hn) (by linarith)
      have hcontr : dist (T^[n + r] x) (T^[n + (k + 1) * r] x) < ε / 4 := by
        have h1 : T^[n + r] x = T^[r] (T^[n] x) := by
          rw [Nat.add_comm n r, iterate_add_apply]
        have h2 : T^[n + (k + 1) * r] x = T^[r] (T^[n + k * r] x) := by
          rw [show n + (k + 1) * r = r + (n + k * r) by ring, iterate_add_apply]
        rw [h1, h2]
        exact hr _ _ hih
      have htri := dist_triangle (T^[n] x) (T^[n + r] x) (T^[n + (k + 1) * r] x)
      have hrn := hstep_r n hn
      linarith
  have hex_rem : ∀ c : Fin r, ∃ M : ℕ, ∀ n ≥ M, dist (T^[n] x) (T^[n + c.1] x) < ε / 2 := by
    intro c
    obtain ⟨M, hM⟩ :=
      Metric.tendsto_atTop.mp (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist x (T^[c.1] x))
        (ε / 2) (half_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hlt := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← iterate_add_apply] at hlt
    exact hlt
  choose N₂ hN₂ using hex_rem
  let N : ℕ := max N₁ (Finset.univ.sup N₂)
  have hle_case : ∀ n m : ℕ, N ≤ n → n ≤ m → dist (T^[n] x) (T^[m] x) < ε := by
    intro n m hn hnm
    let q : ℕ := (m - n) / r
    let c : Fin r := ⟨(m - n) % r, Nat.mod_lt _ hr1⟩
    have hm_eq : m = (n + q * r) + c.1 := by
      have hdiv := (Nat.div_add_mod (m - n) r).symm
      have hsub : n + (m - n) = m := Nat.add_sub_of_le hnm
      calc m = n + (m - n) := hsub.symm
        _ = n + (r * q + c.1) := by rw [hdiv]
        _ = (n + q * r) + c.1 := by ring
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ c ≤ n + q * r := by
      have hsup : N₂ c ≤ Finset.univ.sup N₂ := Finset.le_sup (Finset.mem_univ c)
      exact (hsup.trans ((le_max_right _ _).trans hn)).trans (Nat.le_add_right n (q * r))
    have h1 : dist (T^[n] x) (T^[n + q * r] x) < ε / 4 + δ := hmult_r q n hn1
    have h2 : dist (T^[n + q * r] x) (T^[(n + q * r) + c.1] x) < ε / 2 := hN₂ c (n + q * r) hn2
    rw [hm_eq]
    have htri := dist_triangle (T^[n] x) (T^[n + q * r] x) (T^[(n + q * r) + c.1] x)
    linarith
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hle_case m n hm hmn
  · rw [dist_comm]
    exact hle_case n m hn hnm

/-- Every Picard orbit of a Leader contraction on a metric space is bounded. -/
theorem IsLeaderContraction.isBounded_picardOrbit [MetricSpace X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (x : X) :
    Bornology.IsBounded (picardOrbit T x) :=
  (hT.cauchySeq_iterate x).isBounded_range

/-- Every Leader contraction on a nonempty metric space automatically has a bounded orbit. -/
theorem IsLeaderContraction.hasBoundedOrbit [MetricSpace X] [Nonempty X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) :
    HasBoundedOrbit (dist : X → X → ℝ) T := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact hasBoundedOrbit_dist_iff.mpr ⟨x₀, hT.isBounded_picardOrbit x₀⟩

/-- **Leader's Convergence Theorem**: on a complete metric space, every Picard sequence
$(T^{[n]} x)_{n \in \mathbb{N}}$ of a Leader contraction converges to some point $z \in X$. -/
theorem IsLeaderContraction.exists_tendsto_iterate [MetricSpace X] [CompleteSpace X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (x : X) :
    ∃ z : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) :=
  cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x)

/-- On a nonempty complete metric space, there exists a unique common limit $z \in X$ toward which
every Picard sequence $(T^{[n]} x)_{n \in \mathbb{N}}$ of a Leader contraction converges. -/
theorem IsLeaderContraction.existsUnique_limit_iterate [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (hT : IsLeaderContraction (dist : X → X → ℝ) T) :
    ∃! z : X, ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz₀⟩ := hT.exists_tendsto_iterate x₀
  refine ⟨z, fun x ↦ BMetric.convergesTo_dist_iff.mp
    (hT.convergesTo_of_convergesTo_orbit BMetric.isBMetric_dist
      (BMetric.convergesTo_dist_iff.mpr hz₀) x),
    fun w hw ↦ tendsto_nhds_unique (hw x₀) hz₀⟩

/-- **Leader's Fixed-Point Theorem (Leader 1983, Corollary 4)**: on any nonempty metric space, every
Leader contraction with a complete graph admits a unique contractive fixed point (without assuming
completeness of the ambient space $X$). -/
theorem IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph [MetricSpace X]
    [Nonempty X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (hG : HasCompleteGraph dist T) :
    ∃! z : X, IsContractiveFixedPt dist T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hfix, hz₀⟩ :=
    hG.exists_tendsto_and_isFixedPt_of_cauchySeq_iterate (hT.cauchySeq_iterate x₀)
  have hz : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := fun x ↦
    BMetric.convergesTo_dist_iff.mp
      (hT.convergesTo_of_convergesTo_orbit BMetric.isBMetric_dist
        (BMetric.convergesTo_dist_iff.mpr hz₀) x)
  have hcfp : IsContractiveFixedPt dist T z := isContractiveFixedPt_dist_iff.mpr ⟨hfix, hz⟩
  exact ⟨z, hcfp, fun w hw ↦ hw.unique BMetric.isBMetric_dist hcfp⟩

/-- On a nonempty complete metric space, every Leader contraction with a sequentially closed graph
admits a unique contractive fixed point. -/
theorem IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasClosedGraph [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (hG : HasClosedGraph dist T) :
    ∃! z : X, IsContractiveFixedPt dist T z :=
  hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph hG.hasCompleteGraph

/-- Every continuous Leader contraction on a nonempty complete metric space admits a unique
contractive fixed point. -/
theorem IsLeaderContraction.existsUnique_contractiveFixedPt_of_continuous [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X}
    (hT : IsLeaderContraction (dist : X → X → ℝ) T) (hc : Continuous T) :
    ∃! z : X, IsContractiveFixedPt dist T z :=
  hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph (hasCompleteGraph_of_continuous hc)

end LeaderFixedPoint

/-! ### Meir–Keeler–Leader vs. Leader Contractions: Repaired Lemma and Compact Counterexample -/

section MKLeaderVsLeader

variable {X : Type*}

/-- Pointwise strict contraction of some positive iterate: for any MK-Leader contraction $T$ on a
$b$-metric space $(X, d)$ and any distinct points $x \ne y$, there exists $r \ge 1$ such that
$d(T^{[r]} x, T^{[r]} y) < d(x, y)$. -/
theorem IsMKLeaderContraction.exists_dist_iterate_lt_of_ne {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {T : X → X} (hT : IsMKLeaderContraction d T) {x y : X}
    (hxy : x ≠ y) :
    ∃ r : ℕ, 1 ≤ r ∧ d (T^[r] x) (T^[r] y) < d x y := by
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT (d x y) (hd.pos_of_ne hxy)
  exact ⟨r, hr1, hr x y le_rfl (lt_add_of_pos_right _ hδ)⟩

/-- If $T$ is an MK-Leader contraction and every positive iterate $T^{[r]}$ ($r \ge 1$) is
$d$-non-expansive, then $T$ is a Leader contraction. -/
theorem IsMKLeaderContraction.isLeaderContraction_of_iterate_nonExpansive {d : X → X → ℝ}
    {T : X → X} (hT : IsMKLeaderContraction d T)
    (hne : ∀ r : ℕ, 1 ≤ r → IsNonExpansive d (T^[r])) :
    IsLeaderContraction d T := by
  intro ε hε
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT ε hε
  refine ⟨δ, hδ, r, hr1, fun x y hlt ↦ ?_⟩
  rcases le_or_gt ε (d x y) with hge | hlt'
  · exact hr x y hge hlt
  · exact (hne r hr1 x y).trans_lt hlt'

/-- **Repaired MK-Leader to Leader Implication**: every non-expansive MK-Leader contraction with
respect to $d : X \to X \to \mathbb{R}$ is a Leader contraction. -/
theorem IsMKLeaderContraction.isLeaderContraction_of_isNonExpansive {d : X → X → ℝ} {T : X → X}
    (hT : IsMKLeaderContraction d T) (hne : IsNonExpansive d T) :
    IsLeaderContraction d T :=
  hT.isLeaderContraction_of_iterate_nonExpansive fun r _ ↦ hne.iterate r

/-- Every Meir–Keeler contraction on a metric space is a Leader contraction. -/
theorem isLeaderContraction_of_isMeirKeelerContraction [MetricSpace X] {T : X → X}
    (hT : IsMeirKeelerContraction T) : IsLeaderContraction (dist : X → X → ℝ) T :=
  (isBMetricMeirKeelerContraction_dist_iff.mpr hT).isMKLeaderContraction
    |>.isLeaderContraction_of_isNonExpansive hT.dist_le

/-- Incomplete-space sharpness witness: `halfIocMap` ($x \mapsto x / 2$ on $(0, 1]$) is a Leader
contraction on a nonempty metric space. -/
theorem isLeaderContraction_halfIocMap :
    IsLeaderContraction (dist : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1 → ℝ) halfIocMap :=
  isLeaderContraction_of_isMeirKeelerContraction isMeirKeelerContraction_halfIocMap

/-- Completeness is required for Picard orbit convergence of a Leader contraction: no Picard orbit
of `halfIocMap` converges in the incomplete metric space $(0, 1]$. -/
theorem not_exists_tendsto_iterate_halfIocMap (x : Set.Ioc (0 : ℝ) 1) :
    ¬ ∃ z : Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ halfIocMap^[n] x) atTop (nhds z) := by
  rintro ⟨z, hz⟩
  exact not_isFixedPt_halfIocMap z
    (isFixedPt_of_tendsto_iterate hz isMeirKeelerContraction_halfIocMap.continuous.continuousAt)

/-- The compact dyadic subset $X = \{0\} \cup \{2^{-k} : k \in \mathbb{N}\} \subseteq [0, 1]$. -/
def dyadicShiftSet : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ k : ℕ, x = (1 / 2 : ℝ) ^ k}

/-- Definitional unfolding of `dyadicShiftSet`. -/
lemma dyadicShiftSet_def :
    dyadicShiftSet = {x : ℝ | x = 0 ∨ ∃ k : ℕ, x = (1 / 2 : ℝ) ^ k} := rfl

/-- The compact metric subspace $X = \{0\} \cup \{2^{-k} : k \in \mathbb{N}\} \subseteq \mathbb{R}$
serving as the carrier for the MK-Leader vs. Leader counterexample. -/
abbrev DyadicShiftSpace : Type := {x : ℝ // x ∈ dyadicShiftSet}

/-- `dyadicShiftSet` is a compact subset of $\mathbb{R}$. -/
theorem isCompact_dyadicShiftSet : IsCompact dyadicShiftSet := by
  have heq : dyadicShiftSet = insert (0 : ℝ) (Set.range fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
    ext x
    simp [dyadicShiftSet, eq_comm]
  rw [heq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).isCompact_insert_range

/-- `DyadicShiftSpace` is a compact topological space. -/
instance instCompactSpaceDyadicShiftSpace : CompactSpace DyadicShiftSpace :=
  isCompact_iff_compactSpace.mp isCompact_dyadicShiftSet

/-- `DyadicShiftSpace` is a complete metric space. -/
theorem completeSpace_dyadicShiftSpace : CompleteSpace DyadicShiftSpace := inferInstance

/-- `DyadicShiftSpace` has at least two distinct elements ($0$ and $1$). -/
instance instNontrivialDyadicShiftSpace : Nontrivial DyadicShiftSpace :=
  ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr ⟨0, by norm_num⟩⟩,
    fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

private lemma dyadicShiftSet_nonneg {x : ℝ} (hx : x ∈ dyadicShiftSet) : 0 ≤ x := by
  rcases hx with rfl | ⟨k, rfl⟩ <;> positivity

private lemma half_pow_antitone : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [pow_succ]; linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)]

private lemma dyadicShiftAux_mem {x : ℝ} (hx : x ∈ dyadicShiftSet) :
    (if x = 0 ∨ x = 1 then (0 : ℝ) else 2 * x) ∈ dyadicShiftSet := by
  split_ifs with h01
  · exact Or.inl rfl
  · push Not at h01
    rcases hx with rfl | ⟨k, rfl⟩
    · exact absurd rfl h01.1
    · cases k with
      | zero => exact absurd (by norm_num) h01.2
      | succ m => exact Or.inr ⟨m, by rw [pow_succ]; ring⟩

/-- The truncated dyadic left-shift $T : \mathrm{DyadicShiftSpace} \to \mathrm{DyadicShiftSpace}$
defined by $T(0) = 0$, $T(1) = 0$, and $T(2^{-(k+1)}) = 2^{-k}$ for $k \in \mathbb{N}$. -/
noncomputable def dyadicShiftMap (x : DyadicShiftSpace) : DyadicShiftSpace :=
  ⟨if (x : ℝ) = 0 ∨ (x : ℝ) = 1 then 0 else 2 * (x : ℝ), by exact dyadicShiftAux_mem x.2⟩

/-- Definitional unfolding of the real value of `dyadicShiftMap`. -/
lemma coe_dyadicShiftMap (x : DyadicShiftSpace) :
    (dyadicShiftMap x : ℝ) = if (x : ℝ) = 0 ∨ (x : ℝ) = 1 then 0 else 2 * (x : ℝ) := rfl

private noncomputable def dyadicZero : DyadicShiftSpace := ⟨0, Or.inl rfl⟩

private noncomputable def dyadicPt (k : ℕ) : DyadicShiftSpace :=
  ⟨(1 / 2 : ℝ) ^ k, Or.inr ⟨k, rfl⟩⟩

private lemma dyadicShiftMap_zero : dyadicShiftMap dyadicZero = dyadicZero := by
  ext; simp [dyadicZero, coe_dyadicShiftMap]

private lemma iterate_dyadicShiftMap_zero (r : ℕ) :
    dyadicShiftMap^[r] dyadicZero = dyadicZero :=
  (IsFixedPt.iterate (by exact dyadicShiftMap_zero) r).eq

private lemma dyadicShiftMap_pt_zero : dyadicShiftMap (dyadicPt 0) = dyadicZero := by
  ext; simp [dyadicPt, dyadicZero, coe_dyadicShiftMap]

private lemma dyadicShiftMap_pt_succ (k : ℕ) :
    dyadicShiftMap (dyadicPt (k + 1)) = dyadicPt k := by
  ext
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
    (half_pow_antitone (Nat.succ_le_succ (Nat.zero_le k))).trans_lt (by norm_num)
  rw [coe_dyadicShiftMap]
  change (if (1 / 2 : ℝ) ^ (k + 1) = 0 ∨ (1 / 2 : ℝ) ^ (k + 1) = 1 then 0
    else 2 * (1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ k
  split_ifs with h
  · rcases h with h0 | h1
    · exact absurd h0 hpos.ne'
    · exact absurd h1 hlt1.ne
  · rw [pow_succ]; ring

private lemma iterate_dyadicShiftMap_pt_eq_zero {r k : ℕ} (hkr : k < r) :
    dyadicShiftMap^[r] (dyadicPt k) = dyadicZero := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [iterate_succ_apply]
    cases k with
    | zero => rw [dyadicShiftMap_pt_zero, iterate_dyadicShiftMap_zero]
    | succ m => rw [dyadicShiftMap_pt_succ]; exact ih (Nat.lt_of_succ_lt_succ hkr)

private lemma iterate_dyadicShiftMap_pt_diag (r : ℕ) :
    dyadicShiftMap^[r] (dyadicPt r) = dyadicPt 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply, dyadicShiftMap_pt_succ, ih]

/-- `dyadicShiftMap` is a Meir–Keeler–Leader contraction on the nonempty compact metric space
`DyadicShiftSpace`. -/
theorem isMKLeaderContraction_dyadicShiftMap :
    IsMKLeaderContraction (dist : DyadicShiftSpace → DyadicShiftSpace → ℝ) dyadicShiftMap := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let S : Finset ℕ := (Finset.range N).filter fun j ↦ ε < (1 / 2 : ℝ) ^ j
  let m : ℝ := if hS : S.Nonempty then S.inf' hS (fun j ↦ (1 / 2 : ℝ) ^ j - ε) else 1
  have hm_pos : 0 < m := by
    dsimp only [m]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro j hj
      exact sub_pos.mpr (Finset.mem_filter.mp hj).2
    · exact zero_lt_one
  let δ : ℝ := m / 2
  have hδ : 0 < δ := half_pos hm_pos
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (lt_min hε hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  let r : ℕ := max M N + 1
  have hr_kill : ∀ (x y : DyadicShiftSpace), (y : ℝ) ≤ (x : ℝ) →
      ε ≤ dist x y → dist x y < ε + δ →
      dyadicShiftMap^[r] x = dyadicZero ∧ dyadicShiftMap^[r] y = dyadicZero := by
    intro x y hyx hge hlt
    have hy_nn : 0 ≤ (y : ℝ) := dyadicShiftSet_nonneg y.2
    have hdist : dist x y = (x : ℝ) - (y : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [hdist] at hge hlt
    have hx_ge : ε ≤ (x : ℝ) := by linarith
    have hx_pos : 0 < (x : ℝ) := lt_of_lt_of_le hε hx_ge
    obtain ⟨j, hjx⟩ : ∃ j : ℕ, x = dyadicPt j := by
      rcases x with ⟨xv, rfl | ⟨j, rfl⟩⟩
      · exact absurd rfl hx_pos.ne'
      · exact ⟨j, rfl⟩
    have hj_val : (x : ℝ) = (1 / 2 : ℝ) ^ j := by rw [hjx]; rfl
    have hj_lt_N : j < N := by
      by_contra hnot
      have hle : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ N := half_pow_antitone (not_lt.mp hnot)
      linarith
    have hx_zero : dyadicShiftMap^[r] x = dyadicZero := by
      rw [hjx]
      exact iterate_dyadicShiftMap_pt_eq_zero
        (lt_of_lt_of_le hj_lt_N (Nat.le_succ_of_le (le_max_right M N)))
    refine ⟨hx_zero, ?_⟩
    rcases y with ⟨yv, rfl | ⟨k, rfl⟩⟩
    · exact iterate_dyadicShiftMap_zero r
    · have hk_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
      have hj_gt : ε < (1 / 2 : ℝ) ^ j := by
        change ε ≤ (x : ℝ) - (1 / 2 : ℝ) ^ k at hge
        linarith
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_N, hj_gt⟩
      have hm_le : m ≤ (1 / 2 : ℝ) ^ j - ε := by
        have hS_ne : S.Nonempty := ⟨j, hjS⟩
        dsimp only [m]
        split_ifs
        exact Finset.inf'_le (fun i ↦ (1 / 2 : ℝ) ^ i - ε) hjS
      have hk_gt_δ : δ < (1 / 2 : ℝ) ^ k := by
        change (x : ℝ) - (1 / 2 : ℝ) ^ k < ε + δ at hlt
        have hδ_def : δ = m / 2 := rfl
        linarith
      have hk_lt_M : k < M := by
        by_contra hnot
        have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ M := half_pow_antitone (not_lt.mp hnot)
        have hM_δ : (1 / 2 : ℝ) ^ M < δ := hM.trans_le (min_le_right ε δ)
        linarith
      exact iterate_dyadicShiftMap_pt_eq_zero
        (lt_of_lt_of_le hk_lt_M (Nat.le_succ_of_le (le_max_left M N)))
  refine ⟨δ, hδ, r, Nat.le_add_left 1 (max M N), fun x y hge hlt ↦ ?_⟩
  rcases le_total (y : ℝ) (x : ℝ) with hyx | hxy
  · obtain ⟨hx0, hy0⟩ := hr_kill x y hyx hge hlt; simpa [hx0, hy0] using hε
  · rw [dist_comm] at hge hlt
    obtain ⟨hy0, hx0⟩ := hr_kill y x hxy hge hlt; simpa [hx0, hy0] using hε

/-- `dyadicShiftMap` is *not* a Leader contraction on `DyadicShiftSpace`, refuting the unamended
implication from MK-Leader contractions to Leader contractions. -/
theorem not_isLeaderContraction_dyadicShiftMap :
    ¬ IsLeaderContraction (dist : DyadicShiftSpace → DyadicShiftSpace → ℝ) dyadicShiftMap := by
  intro hL
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hL 1 zero_lt_one
  have hr_le : (1 / 2 : ℝ) ^ r ≤ 1 / 2 := by simpa using half_pow_antitone hr1
  have hdist_in : dist (dyadicPt r) dyadicZero < 1 + δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(1 / 2 : ℝ) ^ r - 0| < 1 + δ
    rw [sub_zero, abs_of_nonneg (by positivity)]; linarith
  have hlt := hr (dyadicPt r) dyadicZero hdist_in
  rw [iterate_dyadicShiftMap_pt_diag r, iterate_dyadicShiftMap_zero r, Subtype.dist_eq,
    Real.dist_eq] at hlt
  change |(1 / 2 : ℝ) ^ 0 - 0| < 1 at hlt; norm_num at hlt

end MKLeaderVsLeader

/-! ### Boyd–Wong Fixed-Point Theorem -/

section BoydWong

variable {X : Type*} [MetricSpace X]

/-- A self-mapping $T : X \to X$ on a metric space is a *Boyd–Wong $\varphi$-contraction* if
$\varphi$ maps $[0, \infty)$ into $[0, \infty)$, satisfies $\varphi(t) < t$ for all $t > 0$, is
upper semicontinuous from the right on $(0, \infty)$, and satisfies
$d(Tx, Ty) \le \varphi(d(x, y))$ for all $x, y \in X$. -/
def IsBoydWongContraction (φ : ℝ → ℝ) (T : X → X) : Prop :=
  Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ (∀ t > 0, φ t < t) ∧
    IsRightUSCOn φ (Set.Ioi 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)

/-- Definitional unfolding of `IsBoydWongContraction`. -/
lemma isBoydWongContraction_def (φ : ℝ → ℝ) (T : X → X) :
    IsBoydWongContraction φ T =
      (Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ (∀ t > 0, φ t < t) ∧
        IsRightUSCOn φ (Set.Ioi 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)) := rfl

@[simp, grind =]
lemma isBoydWongContraction_iff {φ : ℝ → ℝ} {T : X → X} :
    IsBoydWongContraction φ T ↔
      Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ (∀ t > 0, φ t < t) ∧
        IsRightUSCOn φ (Set.Ioi 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y) := Iff.rfl

/-- Every Boyd–Wong $\varphi$-contraction is non-expansive. -/
theorem IsBoydWongContraction.isNonExpansive {φ : ℝ → ℝ} {T : X → X}
    (hT : IsBoydWongContraction φ T) : IsNonExpansive (dist : X → X → ℝ) T := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hT.2.2.2 x y).trans (hT.2.1 (dist x y) (dist_pos.mpr hxy)).le

/-- Every Boyd–Wong $\varphi$-contraction is $1$-Lipschitz. -/
theorem IsBoydWongContraction.lipschitzWith_one {φ : ℝ → ℝ} {T : X → X}
    (hT : IsBoydWongContraction φ T) : LipschitzWith 1 T :=
  isNonExpansive_dist_iff.mp hT.isNonExpansive

/-- Every Boyd–Wong $\varphi$-contraction is continuous. -/
theorem IsBoydWongContraction.continuous {φ : ℝ → ℝ} {T : X → X}
    (hT : IsBoydWongContraction φ T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- Every Boyd–Wong $\varphi$-contraction is a Meir–Keeler contraction. -/
theorem IsBoydWongContraction.isMeirKeelerContraction {φ : ℝ → ℝ} {T : X → X}
    (hT : IsBoydWongContraction φ T) : IsMeirKeelerContraction T := by
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ :=
    hT.2.2.1.exists_delta hε (show φ ε < (φ ε + ε) / 2 by linarith [hT.2.1 ε hε])
  exact ⟨δ, hδ, fun x y hge hlt_d ↦
    (hT.2.2.2 x y).trans_lt ((hδφ (dist x y) hge hlt_d).trans_le (by linarith [hT.2.1 ε hε]))⟩

/-- Every Boyd–Wong $\varphi$-contraction is a Leader contraction. -/
theorem IsBoydWongContraction.isLeaderContraction {φ : ℝ → ℝ} {T : X → X}
    (hT : IsBoydWongContraction φ T) : IsLeaderContraction (dist : X → X → ℝ) T :=
  isLeaderContraction_of_isMeirKeelerContraction hT.isMeirKeelerContraction

/-- **Boyd–Wong Fixed-Point Theorem (Contractive Fixed-Point Form)**: every Boyd–Wong
$\varphi$-contraction on a nonempty complete metric space admits a unique contractive fixed
point. -/
theorem IsBoydWongContraction.existsUnique_contractiveFixedPt [CompleteSpace X] [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsBoydWongContraction φ T) :
    ∃! z : X, IsContractiveFixedPt dist T z :=
  hT.isLeaderContraction.existsUnique_contractiveFixedPt_of_continuous hT.continuous

/-- **Boyd–Wong Fixed-Point Theorem (Boyd–Wong 1969)**: every Boyd–Wong $\varphi$-contraction on a
nonempty complete metric space admits a unique fixed point. -/
theorem IsBoydWongContraction.existsUnique_fixedPt [CompleteSpace X] [Nonempty X] {φ : ℝ → ℝ}
    {T : X → X} (hT : IsBoydWongContraction φ T) :
    ∃! z : X, IsFixedPt T z :=
  hT.isMeirKeelerContraction.existsUnique_fixedPt

/-- Incomplete-space sharpness witness: `halfIocMap` on $(0, 1]$ is a Boyd–Wong
$\varphi$-contraction with $\varphi(t) = \max(t, 0) / 2$, yet has no fixed point. -/
theorem isBoydWongContraction_halfIocMap :
    IsBoydWongContraction (fun t : ℝ ↦ max t 0 / 2) halfIocMap := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ ?_, fun t ht ↦ ?_,
    isRightUSCOn_of_continuous (by fun_prop) _, fun x y ↦ ?_⟩
  · change 0 ≤ max t 0 / 2; rw [max_eq_left ht]; linarith
  · change max t 0 / 2 < t; rw [max_eq_left ht.le]; linarith
  · change dist (halfIocMap x) (halfIocMap y) ≤ max (dist x y) 0 / 2
    rw [max_eq_left dist_nonneg]
    simpa [div_eq_inv_mul] using contractingWith_halfIocMap.2.dist_le_mul x y
end BoydWong
end Papers.arxiv_2507_05276
