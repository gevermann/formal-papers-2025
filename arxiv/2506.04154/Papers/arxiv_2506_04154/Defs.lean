module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Metric functionals and weak convergence", arXiv:2506.04154 (v1),
   https://arxiv.org/abs/2506.04154, DOI: https://doi.org/10.4171/zaa/1828. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Metric Functionals and $d$-Weak Convergence

Shared definitions and `@[simp]` APIs for the formalization of Armando W. Gutiérrez and
Olavi Nevanlinna, *Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Main declarations

- **$d$-weak convergence, limit sets, metric hulls, and $\Delta$-convergence**:
  `Papers.arxiv_2506_04154.DWeakTendstoAt`, `Papers.arxiv_2506_04154.DWeakTendsto`,
  `Papers.arxiv_2506_04154.dWeakLimits`, `Papers.arxiv_2506_04154.metricHull`,
  `Papers.arxiv_2506_04154.DeltaTendsto`.
- **Takahashi $W$-convexity**:
  `Papers.arxiv_2506_04154.IsTakahashiConvex`, `Papers.arxiv_2506_04154.IsWConvex`,
  `Papers.arxiv_2506_04154.IsTakahashiConvexFun`,
  `Papers.arxiv_2506_04154.IsTakahashiConvexSet`, `Papers.arxiv_2506_04154.convexCombo`.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Definition 1.1: `DWeakTendstoAt`, `DWeakTendsto`.
- Definition 2.7 and inline convexity definitions:
  `IsTakahashiConvex`, `IsWConvex`, `IsTakahashiConvexFun`, `IsTakahashiConvexSet`,
  `convexCombo`.
- Remark 3.8 (Metric hull, lines 684--688): `metricHull`.
- Definition 3.15 (Set of $d$-weak limits, lines 839--845): `dWeakLimits`.
- Section 3 ($\Delta$-convergence, lines 886--888): `DeltaTendsto`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped unitInterval

namespace Papers.arxiv_2506_04154

/-! ### $d$-weak convergence, metric hulls, and $\Delta$-convergence -/

section DWeakConvergenceDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- $d$-weak convergence of a sequence `(x n)` to `z` tested against all metric functionals in the
pointwise metric compactification `closure (Set.range (Metric.metricInternalMap o))` based at `o`.
The `liminf` is evaluated in `EReal` (`[-∞, +∞]`) to avoid `ℝ`-lattice junk defaults on unbounded
sequences. -/
def DWeakTendstoAt (o : X) (x : ℕ → X) (z : X) : Prop :=
  ∀ h ∈ closure (Set.range (Metric.metricInternalMap o)),
    (h z : EReal) ≤ Filter.liminf (fun n ↦ (h (x n) : EReal)) Filter.atTop

/-- Definitional unfolding of `DWeakTendstoAt`. -/
theorem dWeakTendstoAt_def (o : X) (x : ℕ → X) (z : X) :
    DWeakTendstoAt o x z =
      (∀ h ∈ closure (Set.range (Metric.metricInternalMap o)),
        (h z : EReal) ≤ Filter.liminf (fun n ↦ (h (x n) : EReal)) Filter.atTop) :=
  (rfl)

/-- Logical characterization of `DWeakTendstoAt`. -/
@[simp, grind =]
theorem dWeakTendstoAt_iff {o : X} {x : ℕ → X} {z : X} :
    DWeakTendstoAt o x z ↔
      ∀ h ∈ closure (Set.range (Metric.metricInternalMap o)),
        (h z : EReal) ≤ Filter.liminf (fun n ↦ (h (x n) : EReal)) Filter.atTop :=
  Iff.rfl

/-- $d$-weak convergence of `(x n)` to `z`: for every basepoint `o`, `DWeakTendstoAt o x z` holds
(equivalently, for any single basepoint `o`, by basepoint invariance). -/
def DWeakTendsto (x : ℕ → X) (z : X) : Prop :=
  ∀ o : X, DWeakTendstoAt o x z

/-- Definitional unfolding of `DWeakTendsto`. -/
theorem dWeakTendsto_def (x : ℕ → X) (z : X) :
    DWeakTendsto x z = (∀ o : X, DWeakTendstoAt o x z) :=
  (rfl)

/-- Logical characterization of `DWeakTendsto`. -/
@[simp, grind =]
theorem dWeakTendsto_iff {x : ℕ → X} {z : X} :
    DWeakTendsto x z ↔ ∀ o : X, DWeakTendstoAt o x z :=
  Iff.rfl

/-- The set $\Lambda_d(x_n) = \{z \in X \mid x_n \xrightharpoonup{d} z\}$ of all $d$-weak limits of
a sequence `(x n)`. -/
def dWeakLimits (x : ℕ → X) : Set X :=
  {z : X | DWeakTendsto x z}

/-- Definitional unfolding of `dWeakLimits`. -/
theorem dWeakLimits_def (x : ℕ → X) :
    dWeakLimits x = {z : X | DWeakTendsto x z} :=
  (rfl)

/-- Membership characterization for `dWeakLimits`. -/
@[simp, grind =]
theorem mem_dWeakLimits_iff {x : ℕ → X} {z : X} :
    z ∈ dWeakLimits x ↔ DWeakTendsto x z :=
  Iff.rfl

/-- The metric hull `metricHull A` of a subset `A ⊆ X`: the intersection of all closed metric
balls `Metric.closedBall q r` containing `A`. -/
def metricHull (A : Set X) : Set X :=
  ⋂₀ {B : Set X | (∃ q r, B = Metric.closedBall q r) ∧ A ⊆ B}

/-- Definitional unfolding of `metricHull`. -/
theorem metricHull_def (A : Set X) :
    metricHull A = ⋂₀ {B : Set X | (∃ q r, B = Metric.closedBall q r) ∧ A ⊆ B} :=
  (rfl)

/-- Membership characterization for `metricHull`. -/
@[simp, grind =]
theorem mem_metricHull_iff {A : Set X} {x : X} :
    x ∈ metricHull A ↔ ∀ q : X, ∀ r : ℝ, A ⊆ Metric.closedBall q r → x ∈ Metric.closedBall q r := by
  simp only [metricHull_def, Set.mem_sInter, Set.mem_ofPred_eq, and_imp, forall_exists_index]
  constructor
  · intro hx q r hsub
    exact hx (Metric.closedBall q r) q r rfl hsub
  · rintro hx B q r rfl hsub
    exact hx q r hsub

/-- Every set is contained in its metric hull. -/
theorem subset_metricHull (A : Set X) : A ⊆ metricHull A := by
  intro x hx
  exact mem_metricHull_iff.mpr fun _ _ hsub ↦ hsub hx

/-- $\Delta$-convergence in a pseudometric space: `(x n)` $\Delta$-converges to `z` if for every
`y : X`, `dist z (x n) ≤ dist y (x n) + o(1)` as `n → ∞`. -/
def DeltaTendsto (x : ℕ → X) (z : X) : Prop :=
  ∀ y : X, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, dist z (x n) ≤ dist y (x n) + ε

/-- Definitional unfolding of `DeltaTendsto`. -/
theorem deltaTendsto_def (x : ℕ → X) (z : X) :
    DeltaTendsto x z =
      (∀ y : X, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, dist z (x n) ≤ dist y (x n) + ε) :=
  (rfl)

/-- Logical characterization of `DeltaTendsto`. -/
@[simp, grind =]
theorem deltaTendsto_iff {x : ℕ → X} {z : X} :
    DeltaTendsto x z ↔
      ∀ y : X, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, dist z (x n) ≤ dist y (x n) + ε :=
  Iff.rfl

end DWeakConvergenceDefs

/-! ### Takahashi $W$-convexity -/

section TakahashiConvexityDefs

/-- Takahashi $W$-convexity of a mapping $W : X \times X \times [0, 1] \to X$ on a pseudometric
space $X$: $d(z, W(x, y, t)) \le (1 - t) d(z, x) + t d(z, y)$ for all $x, y, z \in X$ and
$t \in [0, 1]$, with no continuity assumption on $W$. -/
def IsTakahashiConvex {X : Type*} [PseudoMetricSpace X] (W : X → X → unitInterval → X) : Prop :=
  ∀ x y z : X, ∀ t : unitInterval,
    dist z (W x y t) ≤ (1 - (t : ℝ)) * dist z x + (t : ℝ) * dist z y

/-- Definitional unfolding of `IsTakahashiConvex`. -/
theorem isTakahashiConvex_def {X : Type*} [PseudoMetricSpace X] (W : X → X → unitInterval → X) :
    IsTakahashiConvex W =
      (∀ x y z : X, ∀ t : unitInterval,
        dist z (W x y t) ≤ (1 - (t : ℝ)) * dist z x + (t : ℝ) * dist z y) :=
  (rfl)

/-- Logical characterization of `IsTakahashiConvex`. -/
@[simp, grind =]
theorem isTakahashiConvex_iff {X : Type*} [PseudoMetricSpace X]
    {W : X → X → unitInterval → X} :
    IsTakahashiConvex W ↔
      ∀ x y z : X, ∀ t : unitInterval,
        dist z (W x y t) ≤ (1 - (t : ℝ)) * dist z x + (t : ℝ) * dist z y :=
  Iff.rfl

/-- A pseudometric space $X$ is $W$-convex if it admits a Takahashi convex combination map $W$. -/
def IsWConvex (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ W : X → X → unitInterval → X, IsTakahashiConvex W

/-- Definitional unfolding of `IsWConvex`. -/
theorem isWConvex_def (X : Type*) [PseudoMetricSpace X] :
    IsWConvex X = (∃ W : X → X → unitInterval → X, IsTakahashiConvex W) :=
  (rfl)

/-- Logical characterization of `IsWConvex`. -/
@[simp, grind =]
theorem isWConvex_iff {X : Type*} [PseudoMetricSpace X] :
    IsWConvex X ↔ ∃ W : X → X → unitInterval → X, IsTakahashiConvex W :=
  Iff.rfl

/-- A real-valued functional $f : X \to \mathbb{R}$ is $W$-convex with respect to $W$ if
$f(W(x, y, t)) \le (1 - t) f(x) + t f(y)$ for all $x, y \in X$ and $t \in [0, 1]$. -/
def IsTakahashiConvexFun {X : Type*} (W : X → X → unitInterval → X) (f : X → ℝ) : Prop :=
  ∀ x y : X, ∀ t : unitInterval, f (W x y t) ≤ (1 - (t : ℝ)) * f x + (t : ℝ) * f y

/-- Definitional unfolding of `IsTakahashiConvexFun`. -/
theorem isTakahashiConvexFun_def {X : Type*} (W : X → X → unitInterval → X) (f : X → ℝ) :
    IsTakahashiConvexFun W f =
      (∀ x y : X, ∀ t : unitInterval, f (W x y t) ≤ (1 - (t : ℝ)) * f x + (t : ℝ) * f y) :=
  (rfl)

/-- Logical characterization of `IsTakahashiConvexFun`. -/
@[simp, grind =]
theorem isTakahashiConvexFun_iff {X : Type*} {W : X → X → unitInterval → X} {f : X → ℝ} :
    IsTakahashiConvexFun W f ↔
      ∀ x y : X, ∀ t : unitInterval, f (W x y t) ≤ (1 - (t : ℝ)) * f x + (t : ℝ) * f y :=
  Iff.rfl

/-- A subset $s \subseteq X$ is $W$-convex with respect to $W$ if $W(x, y, t) \in s$ whenever
$x, y \in s$ and $t \in [0, 1]$. -/
def IsTakahashiConvexSet {X : Type*} (W : X → X → unitInterval → X) (s : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ s → ∀ ⦃y : X⦄, y ∈ s → ∀ t : unitInterval, W x y t ∈ s

/-- Definitional unfolding of `IsTakahashiConvexSet`. -/
theorem isTakahashiConvexSet_def {X : Type*} (W : X → X → unitInterval → X) (s : Set X) :
    IsTakahashiConvexSet W s =
      (∀ ⦃x : X⦄, x ∈ s → ∀ ⦃y : X⦄, y ∈ s → ∀ t : unitInterval, W x y t ∈ s) :=
  (rfl)

/-- Logical characterization of `IsTakahashiConvexSet`. -/
@[simp, grind =]
theorem isTakahashiConvexSet_iff {X : Type*} {W : X → X → unitInterval → X} {s : Set X} :
    IsTakahashiConvexSet W s ↔
      ∀ ⦃x : X⦄, x ∈ s → ∀ ⦃y : X⦄, y ∈ s → ∀ t : unitInterval, W x y t ∈ s :=
  Iff.rfl

/-- The affine convex combination map `(x, y, t) ↦ (1 - t) • x + t • y` restricted to a convex
subset `s` of a real vector space. -/
def convexCombo {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (x y : s) (t : unitInterval) : s :=
  ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1,
    hs x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩

/-- Definitional unfolding of `convexCombo`. -/
theorem convexCombo_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (x y : s) (t : unitInterval) :
    convexCombo hs x y t =
      ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1,
        hs x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩ :=
  (rfl)

@[simp, grind =]
theorem convexCombo_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (x y : s) (t : unitInterval) :
    (convexCombo hs x y t).1 = (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 :=
  (rfl)

end TakahashiConvexityDefs

end Papers.arxiv_2506_04154
