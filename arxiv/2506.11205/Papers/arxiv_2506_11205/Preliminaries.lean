module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Interpolative Metrics Are
   Not New: A Study of Generalized Contractions in b-Suprametric Spaces", arXiv:2506.11205,
   https://arxiv.org/abs/2506.11205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SuprametricSpace.Contraction

import Mathlib.Tactic

/-!
# Preliminary Definitions and Berzig's Matkowski Fixed-Point Theorem

This module formalizes the preliminary definitions, comparison-function properties, and Berzig's
Matkowski fixed-point theorem from Hassan Khandani, *Interpolative Metrics Are Not New: A Study of
Generalized Contractions in $b$-Suprametric Spaces* (`arXiv:2506.11205v1`), Section 1.1:

1. **Generalized metric hierarchy (Definition 1)**: embedding relations between
   semimetrics (`BMetric.IsSemiMetric`), $b$-metrics (`BMetric.IsBMetric`), strong $b$-metrics
   (`BMetric.IsStrongBMetric`), suprametrics (`BMetric.IsSuprametric`), $b$-suprametrics
   (`BMetric.IsBSuprametric`), strong $b$-suprametrics (`BMetric.IsStrongBSuprametric`), and
   $(\alpha, c)$-interpolative metrics (`BMetric.IsInterpolativeMetric`).
2. **Picard orbits and boundedness (Definition 2)**: recursive definition of Picard sequences
   $\mathcal{O}(x) = \{T^n x\}_{n=0}^\infty$ (`BMetric.picardOrbit`) and orbit boundedness
   (`BMetric.HasBoundedOrbit`, `BMetric.HasBoundedOrbits`).
3. **Separate and joint sequential continuity (Definition 3)**:
   characterization of `BMetric.IsSeqSeparatelyContinuous` and `BMetric.IsSeqJointlyContinuous`.
4. **Comparison functions $\Theta_1$ and $\Theta_2$ (Definition 4)**: exact characterization of
   $\Theta_2$ (`isCComparisonFunction_iff_pos`), strict sub-identity $\theta(t) < t$ for $t > 0$
   (`theta1_apply_lt_self`), and inclusion $\Theta_2 \subseteq \Theta_1$ (`theta2_subset_theta1`).
5. **Berzig's Matkowski fixed-point theorem (Theorem 1)**: unique fixed
   point and global Picard orbit convergence for Matkowski contractions on complete $b$-suprametric
   spaces (`theorem1_berzig_matkowski`).

## Main declarations

- `Papers.arxiv_2506_11205.isSuprametric_iff_isBSuprametric_one`,
  `Papers.arxiv_2506_11205.isBMetric_implies_isBSuprametric`,
  `Papers.arxiv_2506_11205.isStrongBSuprametric_implies_isBSuprametric`.
- `Papers.arxiv_2506_11205.picardOrbit_zero_eq`,
  `Papers.arxiv_2506_11205.picardOrbit_succ_eq`,
  `Papers.arxiv_2506_11205.picardOrbit_bounded_iff`.
- `Papers.arxiv_2506_11205.separatelyContinuous_iff`,
  `Papers.arxiv_2506_11205.jointlyContinuous_iff`.
- `Papers.arxiv_2506_11205.isCComparisonFunction_iff_pos`,
  `Papers.arxiv_2506_11205.theta1_apply_lt_self`,
  `Papers.arxiv_2506_11205.theta2_subset_theta1`.
- `Papers.arxiv_2506_11205.theorem1_berzig_matkowski`.

## Source correspondence

- `manuscript.tex` (`arXiv:2506.11205v1`), Section 1.1:
  - Definition 1 (`\label{metrics}`, lines 161--196): `BMetric.IsSemiMetric`, `BMetric.IsBMetric`,
    `BMetric.IsStrongBMetric`, `BMetric.IsBSuprametric`, `BMetric.IsSuprametric`,
    `BMetric.IsStrongBSuprametric`, `BMetric.IsInterpolativeMetric`, `BMetric.ConvergesTo`,
    `BMetric.IsCauchySeq`, `BMetric.IsComplete`, `BMetric.IsBoundedSet`,
    `isSuprametric_iff_isBSuprametric_one`, `isBMetric_implies_isBSuprametric`,
    `isStrongBSuprametric_implies_isBSuprametric`.
  - Definition 2 (lines 197--205): `BMetric.picardOrbit`, `BMetric.HasBoundedOrbit`,
    `BMetric.HasBoundedOrbits`, `picardOrbit_zero_eq`, `picardOrbit_succ_eq`,
    `picardOrbit_bounded_iff`.
  - Definition 3 (`\label{continuity}`, lines 206--216): `BMetric.IsSeqSeparatelyContinuous`,
    `BMetric.IsSeqJointlyContinuous`, `separatelyContinuous_iff`, `jointlyContinuous_iff`.
  - Definition 4 & properties (lines 218--227): `IsComparisonFunction`, `IsCComparisonFunction`,
    `isCComparisonFunction_iff_pos`, `theta1_apply_lt_self`, `theta2_subset_theta1`.
  - Theorem 1 (`\label{berzic-matko}`, lines 229--235): `theorem1_berzig_matkowski`.
-/

public section

namespace Papers.arxiv_2506_11205

open Filter BMetric PaperLib.BMetric
open scoped Topology

/-! ### Generalized Metric Hierarchy (Definition 1) -/

section MetricHierarchy

variable {X : Type*} {s c : ℝ} {Δ : X → X → ℝ}

/-- A $c$-suprametric is precisely a $(1, c)$-$b$-suprametric. -/
theorem isSuprametric_iff_isBSuprametric_one :
    IsSuprametric c Δ ↔ IsBSuprametric 1 c Δ :=
  ⟨fun h ↦ h.isBSuprametric_one, fun h ↦ by
    refine isSuprametric_iff.mpr ⟨h.c_nonneg, h.isSemiMetric, fun x y z ↦ ?_⟩
    simpa only [one_mul] using h.triangle x y z⟩

/-- Every $s$-$b$-metric is an $(s, 0)$-$b$-suprametric. -/
theorem isBMetric_implies_isBSuprametric (hΔ : IsBMetric s Δ) :
    IsBSuprametric s 0 Δ :=
  isBSuprametric_iff.mpr
    ⟨hΔ.1, le_rfl, isSemiMetric_iff.mpr ⟨hΔ.2.1, hΔ.2.2.1, hΔ.2.2.2.1⟩, fun x y z ↦ by
      simpa using hΔ.2.2.2.2 x y z⟩

/-- Every strong $(s, c)$-$b$-suprametric is an $(s, c)$-$b$-suprametric. -/
theorem isStrongBSuprametric_implies_isBSuprametric (hΔ : IsStrongBSuprametric s c Δ) :
    IsBSuprametric s c Δ :=
  hΔ.isBSuprametric

end MetricHierarchy

/-! ### Picard Orbits and Continuity Definitions (Definitions 2 and 3) -/

section OrbitsAndContinuity

variable {X : Type*}

/-- Base case $T^0 x = x$ of the Picard sequence. -/
lemma picardOrbit_zero_eq (T : X → X) (x : X) : (T^[0]) x = x := rfl

/-- Recursive step $T^{n+1} x = T(T^n x)$ of the Picard sequence. -/
lemma picardOrbit_succ_eq (T : X → X) (n : ℕ) (x : X) :
    (T^[n + 1]) x = T ((T^[n]) x) :=
  Function.iterate_succ_apply' T n x

/-- Boundedness of the Picard orbit $\mathcal{O}(x) = \{T^n x\}_{n=0}^\infty$ in the sense of
Definition 1. -/
theorem picardOrbit_bounded_iff {Δ : X → X → ℝ} {T : X → X} {x : X} :
    HasBoundedOrbit Δ T x ↔ ∃ M > 0, ∀ m n : ℕ, Δ ((T^[m]) x) ((T^[n]) x) ≤ M :=
  hasBoundedOrbit_iff

/-- Separate sequential continuity of $\Delta$ (Definition 3, Cobzas et al.):
$\Delta(y_n, y) \to 0 \implies \Delta(x, y_n) \to \Delta(x, y)$. -/
theorem separatelyContinuous_iff {Δ : X → X → ℝ} :
    IsSeqSeparatelyContinuous Δ ↔
      ∀ (x y : X) (yn : ℕ → X),
        ConvergesTo Δ yn y → Tendsto (fun n : ℕ ↦ Δ x (yn n)) atTop (nhds (Δ x y)) :=
  isSeqSeparatelyContinuous_iff

/-- Joint sequential continuity of $\Delta$ (Definition 3, Cobzas et al.):
$\Delta(x_n, x) \to 0 \text{ and } \Delta(y_n, y) \to 0 \implies
\Delta(x_n, y_n) \to \Delta(x, y)$. -/
theorem jointlyContinuous_iff {Δ : X → X → ℝ} :
    IsSeqJointlyContinuous Δ ↔
      ∀ (x y : X) (xn yn : ℕ → X),
        ConvergesTo Δ xn x → ConvergesTo Δ yn y →
          Tendsto (fun n : ℕ ↦ Δ (xn n) (yn n)) atTop (nhds (Δ x y)) :=
  isSeqJointlyContinuous_iff

end OrbitsAndContinuity

/-! ### Comparison Functions $\Theta_1$ and $\Theta_2$ (Definition 4) -/

section ComparisonFunctions

/-- Characterization of $\Theta_2$ matching Definition 4 (`manuscript.tex`, lines 218--225):
a non-decreasing self-map $\theta : [0, \infty) \to [0, \infty)$ is a $c$-comparison function
(`IsCComparisonFunction θ`) if and only if $\sum_{n=0}^\infty \theta^n(t) < +\infty$ for every
strictly positive $t > 0$. -/
theorem isCComparisonFunction_iff_pos {θ : ℝ → ℝ} :
    IsCComparisonFunction θ ↔
      Set.MapsTo θ (Set.Ici 0) (Set.Ici 0) ∧
        MonotoneOn θ (Set.Ici 0) ∧
        ∀ t > 0, Summable (fun n : ℕ ↦ (θ^[n]) t) := by
  rw [isCComparisonFunction_iff_map_zero_pos]
  refine ⟨fun ⟨hmaps, hmono, _, hsum⟩ ↦ ⟨hmaps, hmono, hsum⟩,
    fun ⟨hmaps, hmono, hsum⟩ ↦ ⟨hmaps, hmono, ?_, hsum⟩⟩
  have h0 : 0 ≤ θ 0 := hmaps le_rfl
  have hiter0 : ∀ n : ℕ, 0 ≤ (θ^[n]) 0 := fun n ↦ hmaps.iterate n le_rfl
  have hle0 : ∀ n : ℕ, θ 0 ≤ (θ^[n + 1]) 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hmono le_rfl h0 h0) (hmono h0 (hiter0 (k + 1)) ih)
  have hle01 : ∀ n : ℕ, (θ^[n]) 0 ≤ (θ^[n]) 1 := fun n ↦ by
    induction n with
    | zero => exact zero_le_one
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hmono (hiter0 k) (hmaps.iterate k zero_le_one) ih
  have htend : Tendsto (fun n : ℕ ↦ (θ^[n + 1]) 1) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hsum 1 zero_lt_one).tendsto_atTop_zero
  exact le_antisymm
    (ge_of_tendsto htend (Eventually.of_forall fun n ↦ le_trans (hle0 n) (hle01 (n + 1)))) h0

/-- If $\theta \in \Theta_1$ (`IsComparisonFunction θ`), then $\theta(t) < t$ for every
$t > 0$. -/
theorem theta1_apply_lt_self {θ : ℝ → ℝ} (hθ : IsComparisonFunction θ) {t : ℝ} (ht : 0 < t) :
    θ t < t :=
  hθ.apply_lt_self ht

/-- Every $c$-comparison function belongs to $\Theta_1$, i.e., $\Theta_2 \subseteq \Theta_1$. -/
theorem theta2_subset_theta1 {θ : ℝ → ℝ} (hθ : IsCComparisonFunction θ) :
    IsComparisonFunction θ :=
  hθ.isComparisonFunction

end ComparisonFunctions

/-! ### Berzig's Matkowski Fixed-Point Theorem (Theorem 1) -/

section BerzigTheorem

variable {X : Type*}

/-- **Theorem 1 (`\label{berzic-matko}`, Berzig, 2024)**: Let $(X, \Delta)$ be a nonempty complete
$b$-suprametric space and let $T : X \to X$ satisfy $\Delta(Tx, Ty) \le \theta(\Delta(x, y))$ for
all $x, y \in X$, where $\theta \in \Theta_1$. Then $T$ has a unique fixed point $\xi \in X$, and
for every $x \in X$ the Picard sequence $\{T^n x\}_{n=0}^\infty$ converges to $\xi$. -/
theorem theorem1_berzig_matkowski [Nonempty X] {s c : ℝ} {Δ : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hΔ : IsBSuprametric s c Δ) (hc : IsComplete Δ)
    (hθ : IsComparisonFunction θ) (hcontr : ∀ x y : X, Δ (T x) (T y) ≤ θ (Δ x y)) :
    (∃! ξ : X, Function.IsFixedPt T ξ) ∧
      ∀ (ξ : X), Function.IsFixedPt T ξ →
        ∀ x : X, ConvergesTo Δ (fun n : ℕ ↦ (T^[n]) x) ξ := by
  have hT : IsBSuprametricMatkowskiContraction Δ θ T := ⟨hθ, hcontr⟩
  refine ⟨hT.existsUnique_fixedPt hΔ hc, fun ξ hξ x ↦ ?_⟩
  rw [hT.eq_fixedPoint_of_isFixedPt hΔ hc hξ]
  exact hT.tendsto_iterate hΔ hc x

end BerzigTheorem

end Papers.arxiv_2506_11205
