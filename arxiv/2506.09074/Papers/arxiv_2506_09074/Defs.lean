module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Fixed Points of
   Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces",
   arXiv:2506.09074, https://arxiv.org/abs/2506.09074. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BoydWong
public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.BMetricSpace.Contraction
public import PaperLib.Topology.BMetricSpace.Lipschitz
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.FixedPoint.Geraghty
public import PaperLib.Topology.FixedPoint.MeirKeeler
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Contraction Classes and Picard Orbits in $b$-Metric Spaces

This module formalizes the preliminary definitions of Section 1.1 of
Hassan Khandani, *"Fixed Points of Meir-Keeler and Leader Contractions with bounded orbits in
b-Metric Spaces"* (`arXiv:2506.09074`), built directly on the canonical $b$-metric and
contraction-control carriers `BMetric.IsBMetric`, `BMetric.ConvergesTo`, `BMetric.IsCauchySeq`,
`BMetric.IsComplete`, `BMetric.IsBoundedSet` from `PaperLib.Topology.BMetricSpace.Basic`,
`Metric.IsBoydWongGauge` from `PaperLib.Analysis.FixedPoint.BoydWong`, `IsComparisonFunction`
from `PaperLib.Topology.FixedPoint.ComparisonFunction`, and `IsGeraghtyFunction` from
`PaperLib.Topology.FixedPoint.Geraghty`.

## Main declarations

- `picardOrbit`, `HasBoundedOrbits`: Picard iterate sequence
  $\mathcal{O}_T(x) = \{T^n x\}_{n=0}^\infty$ and the bounded-orbits property.
- `IsNonexpansive`: non-expansive self-maps $d(Tx, Ty) \le d(x, y)$ on $(X, d)$.
- `IsBoydWongContraction`: Boyd–Wong $\phi$-contractions controlled by a nonnegative
  `Metric.IsBoydWongGauge φ`.
- `IsMatkowskiContraction`: Matkowski $\phi$-contractions controlled by a comparison function
  `IsComparisonFunction φ`.
- `IsGeraghtyTypeIContraction`, `IsGeraghtyTypeIIContraction`: $\alpha$-Geraghty type-I (using
  `IsGeraghtyFunction α`) and type-II contractions on $(X, d)$.
- `IsLeaderContraction`, `IsMeirKeelerContractionB`, `IsNonexpansiveLeaderContraction`:
  Leader contractions (with positive iterate index $r \ge 1$, matching Section 1.1's convention
  $\mathbb{Z}^+ = \{0, 1, \dots\}$, $\mathbb{N} = \{1, 2, \dots\}$), Meir–Keeler contractions on
  $b$-metric spaces, and the main class of non-expansive Leader contractions.

## Source correspondence

- `Bounded_orbits.tex`, Section 1.1:
  - Definition 1.1: `BMetric.IsBMetric`, `BMetric.ConvergesTo`,
    `BMetric.IsCauchySeq`, `BMetric.IsComplete`, `BMetric.IsBoundedSet`.
  - Definition 1.2: `IsBoydWongContraction`.
  - Definition 1.3: `IsMatkowskiContraction`.
  - Definition 1.4: `IsGeraghtyTypeIContraction`,
    `IsGeraghtyTypeIIContraction`.
  - Definition 1.5 (Picard Sequence): `picardOrbit`, `HasBoundedOrbits`.
  - Definition 1.6 (Non-expansive): `IsNonexpansive`.
  - Definition 1.7 (Leader and Meir–Keeler contractions): `IsLeaderContraction`,
    `IsMeirKeelerContractionB`, `IsNonexpansiveLeaderContraction`.

## Formalization Notes

- Definition 1.1 (`\label{metrics}`, line 143) writes "for all $x, y \in X$" in place of
  "for all $x, y \in A$" when defining boundedness of $A \subset X$; we use the canonical
  `BMetric.IsBoundedSet d A`.
- Definition 1.6 (line 180) states non-expansiveness for a "metric space", whereas Section 2
  applies it to general $b$-metric spaces $(X, d)$; we define `IsNonexpansive d T` for any
  distance function `d : X → X → ℝ`.
-/

public section

namespace Papers.arxiv_2506_09074

open Filter Set
open scoped Topology

section Definitions

variable {X : Type*}

/-- The Picard sequence (or orbit) $\mathcal{O}_T(x) = \{T^n x \mid n \in \mathbb{N}\}$ of a
self-mapping $T : X \to X$ based at $x \in X$. -/
@[expose] def picardOrbit (T : X → X) (x : X) : Set X :=
  Set.range fun n : ℕ ↦ (T^[n]) x

/-- Explicit unfolding of `picardOrbit`. -/
lemma picardOrbit_def (T : X → X) (x : X) :
    picardOrbit T x = Set.range fun n : ℕ ↦ (T^[n]) x := rfl

/-- Membership characterization for `picardOrbit`. -/
@[simp, grind =]
lemma mem_picardOrbit_iff {T : X → X} {x y : X} :
    y ∈ picardOrbit T x ↔ ∃ n : ℕ, (T^[n]) x = y := Iff.rfl

/-- Every iterate $T^n x$ belongs to `picardOrbit T x`. -/
lemma iterate_mem_picardOrbit (T : X → X) (x : X) (n : ℕ) :
    (T^[n]) x ∈ picardOrbit T x :=
  ⟨n, rfl⟩

/-- A self-mapping $T : X \to X$ has *bounded orbits* with respect to $d$ if $\mathcal{O}_T(x)$
is a $d$-bounded subset for every $x \in X$. -/
@[expose] def HasBoundedOrbits (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x : X, BMetric.IsBoundedSet d (picardOrbit T x)

/-- Explicit unfolding of `HasBoundedOrbits`. -/
lemma hasBoundedOrbits_def (d : X → X → ℝ) (T : X → X) :
    HasBoundedOrbits d T = ∀ x : X, BMetric.IsBoundedSet d (picardOrbit T x) := rfl

/-- Unfolding characterization of `HasBoundedOrbits`. -/
@[simp, grind =]
lemma hasBoundedOrbits_iff {d : X → X → ℝ} {T : X → X} :
    HasBoundedOrbits d T ↔ ∀ x : X, BMetric.IsBoundedSet d (picardOrbit T x) := Iff.rfl

/-- A self-mapping $T : X \to X$ is *non-expansive* with respect to $d$ if
$d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$. -/
@[expose] def IsNonexpansive (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, d (T x) (T y) ≤ d x y

/-- Explicit unfolding of `IsNonexpansive`. -/
lemma isNonexpansive_def (d : X → X → ℝ) (T : X → X) :
    IsNonexpansive d T = ∀ x y : X, d (T x) (T y) ≤ d x y := rfl

/-- Unfolding characterization of `IsNonexpansive`. -/
@[simp, grind =]
lemma isNonexpansive_iff {d : X → X → ℝ} {T : X → X} :
    IsNonexpansive d T ↔ ∀ x y : X, d (T x) (T y) ≤ d x y := Iff.rfl

/-- Equivalence between `IsNonexpansive d T` and `BMetric.IsLipschitzWith d d 1 T`. -/
theorem isNonexpansive_iff_isLipschitzWith_one {d : X → X → ℝ} {T : X → X} :
    IsNonexpansive d T ↔ BMetric.IsLipschitzWith d d 1 T := by
  simp [isNonexpansive_iff, BMetric.isLipschitzWith_iff]

/-- Iterates of a non-expansive mapping remain non-expansive. -/
theorem IsNonexpansive.iterate {d : X → X → ℝ} {T : X → X} (hT : IsNonexpansive d T) (n : ℕ) :
    IsNonexpansive d (T^[n]) := by
  intro x y
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (hT _ _).trans ih

/-- A self-mapping $T : X \to X$ is a *Boyd–Wong $\phi$-contraction* with respect to $d$ if there
exists $\phi : \mathbb{R} \to \mathbb{R}$ mapping $[0, \infty)$ into $[0, \infty)$ that is a
Boyd–Wong gauge (`Metric.IsBoydWongGauge φ`: $\phi(t) < t$ and right upper semicontinuous at every
$t > 0$) such that $d(Tx, Ty) \le \phi(d(x, y))$ for all $x, y \in X$. -/
@[expose] def IsBoydWongContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ Metric.IsBoydWongGauge φ ∧
    ∀ x y : X, d (T x) (T y) ≤ φ (d x y)

/-- Explicit unfolding of `IsBoydWongContraction`. -/
lemma isBoydWongContraction_def (d : X → X → ℝ) (T : X → X) :
    IsBoydWongContraction d T =
      (∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ Metric.IsBoydWongGauge φ ∧
        ∀ x y : X, d (T x) (T y) ≤ φ (d x y)) := rfl

/-- Unfolding characterization of `IsBoydWongContraction`. -/
@[simp, grind =]
lemma isBoydWongContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsBoydWongContraction d T ↔
      ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ Metric.IsBoydWongGauge φ ∧
        ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := Iff.rfl

/-- Equivalence of `IsBoydWongContraction` with the expanded Definition 1.2 formulation. -/
theorem isBoydWongContraction_iff_expanded {d : X → X → ℝ} {T : X → X} :
    IsBoydWongContraction d T ↔
      ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ (∀ t > 0, φ t < t) ∧
        (∀ t > 0, UpperSemicontinuousWithinAt φ (Ici t) t) ∧
        ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := by
  simp only [isBoydWongContraction_iff, Metric.isBoydWongGauge_iff]
  constructor
  · rintro ⟨φ, hmaps, hgauge, hle⟩
    exact ⟨φ, hmaps, fun t ht ↦ (hgauge t ht).1, fun t ht ↦ (hgauge t ht).2, hle⟩
  · rintro ⟨φ, hmaps, hlt, husc, hle⟩
    exact ⟨φ, hmaps, fun t ht ↦ ⟨hlt t ht, husc t ht⟩, hle⟩

/-- A self-mapping $T : X \to X$ is a *Matkowski $\phi$-contraction* with respect to $d$ if there
exists a Matkowski–Rus comparison function $\phi$ (`IsComparisonFunction φ`) such that
$d(Tx, Ty) \le \phi(d(x, y))$ for all $x, y \in X$. -/
@[expose] def IsMatkowskiContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ φ : ℝ → ℝ, IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y)

/-- Explicit unfolding of `IsMatkowskiContraction`. -/
lemma isMatkowskiContraction_def (d : X → X → ℝ) (T : X → X) :
    IsMatkowskiContraction d T =
      (∃ φ : ℝ → ℝ, IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y)) := rfl

/-- Unfolding characterization of `IsMatkowskiContraction`. -/
@[simp, grind =]
lemma isMatkowskiContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsMatkowskiContraction d T ↔
      ∃ φ : ℝ → ℝ, IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := Iff.rfl

/-- Equivalence of `IsMatkowskiContraction` with the expanded Definition 1.3 formulation. -/
theorem isMatkowskiContraction_iff_expanded {d : X → X → ℝ} {T : X → X} :
    IsMatkowskiContraction d T ↔
      ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ (∀ t > 0, φ t < t) ∧ MonotoneOn φ (Ici 0) ∧
        (∀ t > 0, Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0)) ∧
        ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := by
  constructor
  · rintro ⟨φ, hφ, hle⟩
    exact ⟨φ, hφ.mapsTo, fun _ ht ↦ hφ.apply_lt_self ht, hφ.monotoneOn,
      fun _ ht ↦ hφ.tendsto_iterate_of_pos ht, hle⟩
  · rintro ⟨φ, hmaps, _, hmono, htend, hle⟩
    exact ⟨φ, ⟨hmaps, hmono, htend⟩, hle⟩

/-- A self-mapping $T : X \to X$ is an *$\alpha$-Geraghty type-I contraction* with respect to $d$
if $\alpha$ is a Geraghty function (`IsGeraghtyFunction α`) and
$d(Tx, Ty) \le \alpha(d(x, y)) d(x, y)$ for all $x, y \in X$. -/
@[expose] def IsGeraghtyTypeIContraction (d : X → X → ℝ) (α : ℝ → ℝ) (T : X → X) : Prop :=
  IsGeraghtyFunction α ∧ ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y

/-- Explicit unfolding of `IsGeraghtyTypeIContraction`. -/
lemma isGeraghtyTypeIContraction_def (d : X → X → ℝ) (α : ℝ → ℝ) (T : X → X) :
    IsGeraghtyTypeIContraction d α T =
      (IsGeraghtyFunction α ∧ ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y) := rfl

/-- Unfolding characterization of `IsGeraghtyTypeIContraction`. -/
@[simp, grind =]
lemma isGeraghtyTypeIContraction_iff {d : X → X → ℝ} {α : ℝ → ℝ} {T : X → X} :
    IsGeraghtyTypeIContraction d α T ↔
      IsGeraghtyFunction α ∧ ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y := Iff.rfl

/-- Equivalence of `IsGeraghtyTypeIContraction` with the expanded Definition 1.4(1)
formulation. -/
theorem isGeraghtyTypeIContraction_iff_expanded {d : X → X → ℝ} {α : ℝ → ℝ} {T : X → X} :
    IsGeraghtyTypeIContraction d α T ↔
      (∀ t ≥ 0, 0 ≤ α t ∧ α t < 1) ∧
        (∀ s : ℕ → ℝ, (∀ n, 0 ≤ s n) → Tendsto (fun n ↦ α (s n)) atTop (nhds 1) →
          Tendsto s atTop (nhds 0)) ∧
        ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y := by
  simp only [isGeraghtyTypeIContraction_iff, isGeraghtyFunction_iff, and_assoc]

/-- A self-mapping $T : X \to X$ is an *$\alpha$-Geraghty type-II contraction* with respect to $d$
if $\alpha : \mathbb{R} \to \mathbb{R}$ maps $[0, \infty)$ into $[0, 1)$,
$d(Tx, Ty) \le \alpha(d(x, y)) d(x, y)$ for all $x, y \in X$, and $\alpha(s_n) \to 1$ implies
$s_n \to 0$ for every antitone (non-increasing) sequence $(s_n)$ in $[0, \infty)$. -/
@[expose] def IsGeraghtyTypeIIContraction (d : X → X → ℝ) (α : ℝ → ℝ) (T : X → X) : Prop :=
  (∀ t ≥ 0, 0 ≤ α t ∧ α t < 1) ∧
    (∀ s : ℕ → ℝ, (∀ n, 0 ≤ s n) → Antitone s → Tendsto (fun n ↦ α (s n)) atTop (nhds 1) →
      Tendsto s atTop (nhds 0)) ∧
    ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y

/-- Explicit unfolding of `IsGeraghtyTypeIIContraction`. -/
lemma isGeraghtyTypeIIContraction_def (d : X → X → ℝ) (α : ℝ → ℝ) (T : X → X) :
    IsGeraghtyTypeIIContraction d α T =
      ((∀ t ≥ 0, 0 ≤ α t ∧ α t < 1) ∧
        (∀ s : ℕ → ℝ, (∀ n, 0 ≤ s n) → Antitone s → Tendsto (fun n ↦ α (s n)) atTop (nhds 1) →
          Tendsto s atTop (nhds 0)) ∧
        ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y) := rfl

/-- Unfolding characterization of `IsGeraghtyTypeIIContraction`. -/
@[simp, grind =]
lemma isGeraghtyTypeIIContraction_iff {d : X → X → ℝ} {α : ℝ → ℝ} {T : X → X} :
    IsGeraghtyTypeIIContraction d α T ↔
      (∀ t ≥ 0, 0 ≤ α t ∧ α t < 1) ∧
        (∀ s : ℕ → ℝ, (∀ n, 0 ≤ s n) → Antitone s → Tendsto (fun n ↦ α (s n)) atTop (nhds 1) →
          Tendsto s atTop (nhds 0)) ∧
        ∀ x y : X, d (T x) (T y) ≤ α (d x y) * d x y := Iff.rfl

/-- Every $\alpha$-Geraghty type-I contraction is an $\alpha$-Geraghty type-II contraction. -/
theorem IsGeraghtyTypeIContraction.isGeraghtyTypeIIContraction {d : X → X → ℝ} {α : ℝ → ℝ}
    {T : X → X} (hT : IsGeraghtyTypeIContraction d α T) :
    IsGeraghtyTypeIIContraction d α T := by
  rw [isGeraghtyTypeIContraction_iff_expanded] at hT
  exact ⟨hT.1, fun s hs _ hlim ↦ hT.2.1 s hs hlim, hT.2.2⟩

/-- A self-mapping $T : X \to X$ is a *Leader contraction* with respect to $d$ if for every
$\varepsilon > 0$ there exist $\delta > 0$ and a positive natural number $r \ge 1$ such that
$d(x, y) < \varepsilon + \delta$ implies $d(T^r x, T^r y) < \varepsilon$ for all $x, y \in X$. -/
@[expose] def IsLeaderContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
    ∀ x y : X, d x y < ε + δ → d ((T^[r]) x) ((T^[r]) y) < ε

/-- Explicit unfolding of `IsLeaderContraction`. -/
lemma isLeaderContraction_def (d : X → X → ℝ) (T : X → X) :
    IsLeaderContraction d T =
      (∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, d x y < ε + δ → d ((T^[r]) x) ((T^[r]) y) < ε) :=
  rfl

/-- Unfolding characterization of `IsLeaderContraction`. -/
@[simp, grind =]
lemma isLeaderContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsLeaderContraction d T ↔
      ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
        ∀ x y : X, d x y < ε + δ → d ((T^[r]) x) ((T^[r]) y) < ε :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is a *Meir–Keeler contraction* with respect to $d$ if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that
$\varepsilon \le d(x, y) < \varepsilon + \delta$ implies $d(Tx, Ty) < \varepsilon$ for all
$x, y \in X$. -/
@[expose] def IsMeirKeelerContractionB (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε

/-- Explicit unfolding of `IsMeirKeelerContractionB`. -/
lemma isMeirKeelerContractionB_def (d : X → X → ℝ) (T : X → X) :
    IsMeirKeelerContractionB d T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε) := rfl

/-- Unfolding characterization of `IsMeirKeelerContractionB`. -/
@[simp, grind =]
lemma isMeirKeelerContractionB_iff {d : X → X → ℝ} {T : X → X} :
    IsMeirKeelerContractionB d T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T x) (T y) < ε := Iff.rfl

/-- On a pseudometric space, `IsMeirKeelerContractionB dist T` agrees with
`IsMeirKeelerContraction T`. -/
theorem isMeirKeelerContractionB_dist_iff [PseudoMetricSpace X] {T : X → X} :
    IsMeirKeelerContractionB (dist : X → X → ℝ) T ↔ IsMeirKeelerContraction T := by
  simp [isMeirKeelerContractionB_iff, isMeirKeelerContraction_iff]

/-- A self-mapping $T : X \to X$ is a *non-expansive Leader contraction* with respect to $d$ if it
is both non-expansive (`IsNonexpansive d T`) and a Leader contraction
(`IsLeaderContraction d T`). -/
@[expose] def IsNonexpansiveLeaderContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  IsNonexpansive d T ∧ IsLeaderContraction d T

/-- Explicit unfolding of `IsNonexpansiveLeaderContraction`. -/
lemma isNonexpansiveLeaderContraction_def (d : X → X → ℝ) (T : X → X) :
    IsNonexpansiveLeaderContraction d T = (IsNonexpansive d T ∧ IsLeaderContraction d T) := rfl

/-- Unfolding characterization of `IsNonexpansiveLeaderContraction`. -/
@[simp, grind =]
lemma isNonexpansiveLeaderContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsNonexpansiveLeaderContraction d T ↔ IsNonexpansive d T ∧ IsLeaderContraction d T := Iff.rfl

/-- For a non-expansive mapping, allowing $r \in \mathbb{Z}^+$ (`r : ℕ`) in the Leader condition
is equivalent to requiring $r \in \mathbb{N}$ (`1 ≤ r`). -/
theorem isNonexpansiveLeaderContraction_iff_exists_nat {d : X → X → ℝ} {T : X → X} :
    IsNonexpansiveLeaderContraction d T ↔
      IsNonexpansive d T ∧
        ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, ∀ x y : X, d x y < ε + δ → d ((T^[r]) x) ((T^[r]) y) < ε := by
  constructor
  · rintro ⟨hne, hle⟩
    refine ⟨hne, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, r, _, hr⟩ := hle ε hε
    exact ⟨δ, hδ, r, hr⟩
  · rintro ⟨hne, hle⟩
    refine ⟨hne, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, r, hr⟩ := hle ε hε
    refine ⟨δ, hδ, r + 1, Nat.succ_pos r, fun x y hxy ↦ ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hne _ _).trans_lt (hr x y hxy)

end Definitions

end Papers.arxiv_2506_09074
