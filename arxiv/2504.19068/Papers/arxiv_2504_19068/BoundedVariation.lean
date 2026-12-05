module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osmin Ferrer, Kandy Ferrer, Jaffeth Cure,
   "Functions of bounded variation arising from a generalized two-normed space",
   arXiv:2504.19068 (v1), https://arxiv.org/abs/2504.19068v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Papers.arxiv_2504_19068.Preliminaries

/-!
# Functions of Bounded Generalized 2-Variation

This module formalizes the general definitions, remarks, propositions, and theorems of Section 4
(Main results) of Osmin Ferrer, Kandy Ferrer, and Jaffeth Cure, *Functions of bounded variation
arising from a generalized two-normed space* (`arXiv:2504.19068v1`), under standard Lean axioms.
Concrete examples and counterexamples on `ℂ² × ℂ` appear in
`Papers/arxiv_2504_19068/Examples.lean`.

Given `N : GeneralizedTwoNorm W` on `W ⊆ A × B`, `k : B`, and `g : Set.Icc a b → N.leftSlice k`, we
define the partition `2`-variation `partitionTwoVariation`, extended `2`-variation `eTwoVariation`
in `ℝ≥0∞`, real `2`-variation `twoVariation`, and bounded generalized `2`-variation
`HasBoundedTwoVariation`. We establish scalar homogeneity, curve subadditivity, repaired
second-slot subadditivity along `W^k ⊓ W^l ≤ W^{k + l}`, bridges to Gähler `(2, k)`-variation and
classical seminormed bounded variation (`eVariationOn` / `BoundedVariationOn`), oscillation and
`(2, k)`-boundedness estimates, the `ℂ`-submodule `bvSubmodule` (`BoundedTwoVariationFun`),
subinterval restriction and additivity, and the generalized symmetric two-norm
`bvSymmetricTwoNorm`.

## Main declarations

* `GeneralizedTwoNorm.partitionTwoVariation`, `GeneralizedTwoNorm.partitionTwoVariationSet`,
  `GeneralizedTwoNorm.eTwoVariation`, `GeneralizedTwoNorm.twoVariation`,
  `GeneralizedTwoNorm.HasBoundedTwoVariation`: partition `2`-variation $V_a^b[g, \mathbb{W}^k; P]$,
  extended `2`-variation in `ℝ≥0∞`, real `2`-variation $V_a^b(g, \mathbb{W}^k)$, and bounded
  generalized `2`-variation.
* `GeneralizedTwoNorm.eTwoVariation_smul`, `GeneralizedTwoNorm.twoVariation_smul`,
  `GeneralizedTwoNorm.eTwoVariation_add_le`, `GeneralizedTwoNorm.twoVariation_add_le`,
  `GeneralizedTwoNorm.inlLeftSlice`, `GeneralizedTwoNorm.inrLeftSlice`,
  `GeneralizedTwoNorm.addLeftSlice`, `GeneralizedTwoNorm.eTwoVariation_add_direction_le`,
  `GeneralizedTwoNorm.twoVariation_add_direction_le`: scalar homogeneity, curve subadditivity, and
  repaired second-slot subadditivity on `W^k ⊓ W^l`.
* `gahlerPartitionTwoKVariation`, `gahlerTwoKVariation`, `HasBoundedGahlerTwoKVariation`,
  `ofGahlerTwoNormedSpace_twoVariation`, `seminormedSelfCurve`,
  `eTwoVariation_seminormedSelfCurve`, `hasBoundedTwoVariation_of_boundedVariationOn`,
  `twoVariation_seminormedSelfCurve`: bridges to Gähler `(2, k)`-variation and classical seminormed
  bounded variation.
* `GeneralizedTwoNorm.sliceNorm_sub_le_twoVariation_of_lt`,
  `GeneralizedTwoNorm.sliceNorm_sub_le_twoVariation`,
  `GeneralizedTwoNorm.sliceNorm_le_add_twoVariation`,
  `GeneralizedTwoNorm.HasBoundedTwoVariation.isTwoKBounded`: oscillation bound and
  `(2, k)`-boundedness.
* `GeneralizedTwoNorm.bvSubmodule`, `GeneralizedTwoNorm.BoundedTwoVariationFun`, `restrictIcc`,
  `GeneralizedTwoNorm.twoVariation_restrict_add_le`,
  `GeneralizedTwoNorm.twoVariation_restrict_add_eq`, `GeneralizedTwoNorm.bvSymmetricTwoNorm`:
  `ℂ`-vector space $BV([a, b], \mathbb{W}^k)$, interval additivity, and generalized symmetric
  two-norm $\|f, h\|_{2G}$.

## Source correspondence

* `main.tex`, Section 4 (lines 222–502):
  - Subsection 4.1 Definition & Remark (lines 227–242): `partitionTwoVariation`,
    `partitionTwoVariationSet`, `eTwoVariation`, `twoVariation`, `partitionTwoVariation_nonneg`,
    `twoVariation_nonneg`, `sub_mem_leftSlice`.
  - Theorem `\label{ass}` (lines 260–279): `eTwoVariation_smul`, `twoVariation_smul`,
    `eTwoVariation_add_le`, `twoVariation_add_le`, `inlLeftSlice`, `inrLeftSlice`, `addLeftSlice`,
    `eTwoVariation_add_direction_le`, `hasBoundedTwoVariation_add_direction`,
    `twoVariation_add_direction_le`.
  - Subsection 4.2 Definition `\label{vaacotada}` & Remark (lines 284–291):
    `HasBoundedTwoVariation`, `hasBoundedTwoVariation_iff`,
    `hasBoundedTwoVariation_iff_eTwoVariation_lt_top`, `twoVariation_eq_toReal_eTwoVariation`,
    `ofReal_twoVariation`.
  - Remark `\label{2kvar2var}` (lines 293–295) & Proposition `\label{varseminorm}` (lines 298–312):
    `gahlerTwoKVariation`, `HasBoundedGahlerTwoKVariation`, `ofGahlerTwoNormedSpace_twoVariation`,
    `seminormedSelfCurve`, `eTwoVariation_seminormedSelfCurve`,
    `hasBoundedTwoVariation_of_boundedVariationOn`, `twoVariation_seminormedSelfCurve`,
    `seminormedSelfIccCurve`, `eTwoVariation_seminormedSelfIccCurve`,
    `hasBoundedTwoVariation_seminormedSelfIccCurve_of_boundedVariationOn`,
    `twoVariation_seminormedSelfIccCurve`.
  - Proposition `\label{st}` (lines 314–332) & Theorem `\label{varimplica2kacotada}` (lines
    335–361): `sliceNorm_sub_le_twoVariation_of_lt`, `sliceNorm_sub_le_twoVariation`,
    `sliceNorm_le_add_twoVariation`, `HasBoundedTwoVariation.isTwoKBounded`.
  - Subsection 4.3 Theorems `\label{sum prod}`, `\label{two-norma}` (lines
    427–502): `HasBoundedTwoVariation.smul`, `HasBoundedTwoVariation.add`, `bvSubmodule`,
    `BoundedTwoVariationFun`, `restrictIcc`, `HasBoundedTwoVariation.restrictIcc`,
    `twoVariation_restrict_add_le`, `twoVariation_restrict_add_eq`, `bvSymmetricTwoNorm`,
    `bvSymmetricTwoNorm_rightSlice`, `bvSymmetricTwoNorm_eval`.

## Formalization Notes

* `arXiv:2504.19068v1`, Section 4.1, Theorem 4.4(iii) (`\label{ass}`, lines 265, 272–278): the
  compiled statement writes $V_a^b(g, \mathbb{W}^k \cap \mathbb{W}^l) \le V_a^b(g, \mathbb{W}^k) +
  V_a^b(g, \mathbb{W}^l)$ for $g \colon [a, b] \to \mathbb{W}^k \cap \mathbb{W}^l$, and its proof
  evaluates $\|g(t_i) - g(t_{i - 1}), p\|$ over $p \in \mathbb{W}^k \cap \mathbb{W}^l \subseteq A$.
  In general $A$ and $B$ are distinct spaces so elements of $\mathbb{W}^k \cap \mathbb{W}^l$ do not
  lie in $B$, and even when $A = B$ taking a supremum over arbitrary vectors $p$ in a nontrivial
  subspace is unbounded by homogeneity `(G1)`. Using Lewandowska's second-slot subadditivity `(G2)`
  and `GeneralizedTwoNorm.inf_leftSlice_le_add` ($\mathbb{W}^k \cap \mathbb{W}^l \subseteq
  \mathbb{W}^{k + l}$), the repaired second-slot subadditivity is
  $V_a^b(g, \mathbb{W}^{k + l}) \le V_a^b(g, \mathbb{W}^k) + V_a^b(g, \mathbb{W}^l)$, proved in
  `eTwoVariation_add_direction_le` and `twoVariation_add_direction_le` (with counterexamples to
  alternative literal readings formalized in `Examples.lean`).
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace Papers.arxiv_2504_19068

/-! ### Auxiliary finite-subdivision constructions on `[a, b]` -/

private theorem isEmpty_intervalSubdivision_of_not_le {a b : ℝ} (hab : ¬ a ≤ b) :
    IsEmpty (IntervalSubdivision a b) :=
  ⟨fun P ↦ hab P.hab⟩

private def singleSubdivision {a b : ℝ} (hab : a ≤ b) : IntervalSubdivision a b where
  n := 1
  hn := Nat.one_pos
  pts := ![a, b]
  monotone := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hab
  pts_zero := rfl
  pts_last := rfl

private def threeSubdivision {a s m b : ℝ} (has : a ≤ s) (hsm : s ≤ m) (hmb : m ≤ b) :
    IntervalSubdivision a b where
  n := 3
  hn := by decide
  pts := ![a, s, m, b]
  monotone := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exacts [has, hsm, hmb]
  pts_zero := rfl
  pts_last := rfl

private def appendSubdivision {α r β : ℝ} (P₁ : IntervalSubdivision α r)
    (P₂ : IntervalSubdivision r β) : IntervalSubdivision α β where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts i :=
    if h : i.1 ≤ P₁.n then P₁.pts ⟨i.1, Nat.lt_succ_of_le h⟩
    else P₂.pts ⟨i.1 - P₁.n, by omega⟩
  monotone i j hij := by
    have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    dsimp only
    split_ifs with hi hj hj
    · exact P₁.monotone (Fin.mk_le_mk.mpr hij')
    · exact (P₁.pts_mem_Icc _).2.trans (P₂.pts_mem_Icc _).1
    · omega
    · exact P₂.monotone (Fin.mk_le_mk.mpr (by omega))
  pts_zero := by simp
  pts_last := by
    split_ifs with h
    · rw [Fin.val_last] at h
      have := P₂.hn; omega
    · exact (congrArg P₂.pts (Fin.ext (by simp))).trans P₂.pts_last

private lemma appendSubdivision_pts_left {α r β : ℝ} (P₁ : IntervalSubdivision α r)
    (P₂ : IntervalSubdivision r β) (i : Fin (P₁.n + 1)) :
    (appendSubdivision P₁ P₂).pts ⟨i.1, by dsimp [appendSubdivision]; omega⟩ = P₁.pts i := by
  simp [appendSubdivision, Nat.lt_succ_iff.mp i.2]

private lemma appendSubdivision_pts_right {α r β : ℝ} (P₁ : IntervalSubdivision α r)
    (P₂ : IntervalSubdivision r β) (j : Fin (P₂.n + 1)) :
    (appendSubdivision P₁ P₂).pts ⟨P₁.n + j.1, by dsimp [appendSubdivision]; omega⟩ = P₂.pts j := by
  dsimp only [appendSubdivision]
  split_ifs with h
  · have hj0 : j.1 = 0 := by omega
    have hj_eq : j = 0 := Fin.ext hj0
    have hp1 : (⟨P₁.n + j.1, Nat.lt_succ_of_le h⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n :=
      Fin.ext (by simp [hj0])
    rw [hp1, P₁.pts_last, hj_eq, P₂.pts_zero]
  · exact congrArg P₂.pts (Fin.ext (by simp))

private def clampLeftSubdivision {α β r : ℝ} (P : IntervalSubdivision α β)
    (hr : r ∈ Set.Icc α β) : IntervalSubdivision α r where
  n := P.n
  hn := P.hn
  pts i := min (P.pts i) r
  monotone _ _ hij := min_le_min_right r (P.monotone hij)
  pts_zero := by simp [min_eq_left hr.1]
  pts_last := by simp [min_eq_right hr.2]

private def clampRightSubdivision {α β r : ℝ} (P : IntervalSubdivision α β)
    (hr : r ∈ Set.Icc α β) : IntervalSubdivision r β where
  n := P.n
  hn := P.hn
  pts i := max (P.pts i) r
  monotone _ _ hij := max_le_max_right r (P.monotone hij)
  pts_zero := by simp [max_eq_right hr.1]
  pts_last := by simp [max_eq_left hr.2]

/-! ### Subsection 4.1: Partition 2-variation and total 2-variation -/

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

/-- The **partition `2`-variation** $V_a^b[g, \mathbb{W}^k; P]$ of `g : Set.Icc a b → N.leftSlice k`
along `P : IntervalSubdivision a b`, defined as $\sum_{i=0}^{n-1} \|g(t_{i+1}) - g(t_i), k\|$. -/
def partitionTwoVariation (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n,
    N.sliceNorm k
      (g ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ - g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩)

/-- Definitional unfolding of `partitionTwoVariation`. -/
theorem partitionTwoVariation_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k g P =
      ∑ i : Fin P.n,
        N.sliceNorm k
          (g ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
            g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩) := rfl

/-- The set $\{V_a^b[g, \mathbb{W}^k; P] \mid P \in \mathcal{P}([a, b])\} \subseteq \mathbb{R}$ of
all partition `2`-variations of `g` on `[a, b]`. -/
def partitionTwoVariationSet (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) : Set ℝ :=
  Set.range (N.partitionTwoVariation k g)

/-- Definitional unfolding of `partitionTwoVariationSet`. -/
theorem partitionTwoVariationSet_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.partitionTwoVariationSet k g = Set.range (N.partitionTwoVariation k g) := rfl

/-- Membership in `partitionTwoVariationSet k g` means arising as `partitionTwoVariation k g P`. -/
@[simp, grind =]
theorem mem_partitionTwoVariationSet_iff (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) {v : ℝ} :
    v ∈ N.partitionTwoVariationSet k g ↔
      ∃ P : IntervalSubdivision a b, N.partitionTwoVariation k g P = v := Iff.rfl

/-- When `a ≤ b`, `partitionTwoVariationSet k g` is nonempty. -/
theorem partitionTwoVariationSet_nonempty (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (hab : a ≤ b) (g : Set.Icc a b → N.leftSlice k) :
    (N.partitionTwoVariationSet k g).Nonempty :=
  ⟨N.partitionTwoVariation k g (singleSubdivision hab), singleSubdivision hab, rfl⟩

/-- Totalization-free **extended `2`-variation** of `g : Set.Icc a b → N.leftSlice k` in `ℝ≥0∞`. -/
noncomputable def eTwoVariation (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) : ℝ≥0∞ :=
  ⨆ P : IntervalSubdivision a b, ENNReal.ofReal (N.partitionTwoVariation k g P)

/-- Definitional unfolding of `eTwoVariation`. -/
theorem eTwoVariation_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.eTwoVariation k g =
      ⨆ P : IntervalSubdivision a b, ENNReal.ofReal (N.partitionTwoVariation k g P) := rfl

/-- The real-valued **`2`-variation** $V_a^b(g, \mathbb{W}^k)$ of `g : Set.Icc a b → N.leftSlice k`,
defined as `sSup (N.partitionTwoVariationSet k g)` in `ℝ`. -/
noncomputable def twoVariation (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) : ℝ :=
  sSup (N.partitionTwoVariationSet k g)

/-- Definitional unfolding of `twoVariation`. -/
theorem twoVariation_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.twoVariation k g = sSup (N.partitionTwoVariationSet k g) := rfl

/-- Because the left slice `W^k` is a `ℂ`-subspace of `A`, every difference `g(s) - g(t)` belongs
to `W^k`. -/
theorem sub_mem_leftSlice (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) (s t : Set.Icc a b) :
    (g s : A) - (g t : A) ∈ N.leftSlice k :=
  (N.leftSlice k).sub_mem (g s).2 (g t).2

/-- Every partition `2`-variation is nonnegative. -/
theorem partitionTwoVariation_nonneg (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) (P : IntervalSubdivision a b) :
    0 ≤ N.partitionTwoVariation k g P :=
  Finset.sum_nonneg fun _ _ ↦ N.sliceNorm_nonneg k _

/-- The `2`-variation $V_a^b(g, \mathbb{W}^k)$ is always nonnegative. -/
theorem twoVariation_nonneg (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    0 ≤ N.twoVariation k g :=
  Real.sSup_nonneg fun _ ⟨P, hP⟩ ↦ hP ▸ N.partitionTwoVariation_nonneg k g P

/-- When `¬ a ≤ b`, `eTwoVariation k g = 0`. -/
theorem eTwoVariation_of_not_le (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : ¬ a ≤ b)
    (g : Set.Icc a b → N.leftSlice k) :
    N.eTwoVariation k g = 0 := by
  have : IsEmpty (IntervalSubdivision a b) := isEmpty_intervalSubdivision_of_not_le hab
  simp [eTwoVariation_def]

/-- When `¬ a ≤ b`, `twoVariation k g = 0`. -/
theorem twoVariation_of_not_le (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : ¬ a ≤ b)
    (g : Set.Icc a b → N.leftSlice k) :
    N.twoVariation k g = 0 := by
  have : IsEmpty (IntervalSubdivision a b) := isEmpty_intervalSubdivision_of_not_le hab
  rw [twoVariation_def, partitionTwoVariationSet_def, Set.range_eq_empty_iff.mpr this,
    Real.sSup_empty]

/-- Constant curves have zero partition `2`-variation along every subdivision. -/
@[simp]
theorem partitionTwoVariation_const (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (c : N.leftSlice k) (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k (fun _ ↦ c) P = 0 := by
  simp [partitionTwoVariation_def]

/-- The zero curve has zero partition `2`-variation along every subdivision. -/
@[simp, grind =]
theorem partitionTwoVariation_zero (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k (0 : Set.Icc a b → N.leftSlice k) P = 0 :=
  N.partitionTwoVariation_const k 0 P

/-- Constant curves have zero `eTwoVariation`. -/
@[simp]
theorem eTwoVariation_const (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (c : N.leftSlice k) :
    N.eTwoVariation k (fun _ : Set.Icc a b ↦ c) = 0 := by
  simp [eTwoVariation_def]

/-- The zero curve has zero `eTwoVariation`. -/
@[simp, grind =]
theorem eTwoVariation_zero (N : GeneralizedTwoNorm W) (k : B) (a b : ℝ) :
    N.eTwoVariation k (0 : Set.Icc a b → N.leftSlice k) = 0 :=
  N.eTwoVariation_const k 0

/-- Constant curves have zero `twoVariation`. -/
@[simp]
theorem twoVariation_const (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (c : N.leftSlice k) :
    N.twoVariation k (fun _ : Set.Icc a b ↦ c) = 0 := by
  by_cases hab : a ≤ b
  · have hset : N.partitionTwoVariationSet k (fun _ : Set.Icc a b ↦ c) = {0} := by
      ext v
      simp only [mem_partitionTwoVariationSet_iff, partitionTwoVariation_const,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨singleSubdivision hab, hv.symm⟩⟩
    rw [twoVariation_def, hset, csSup_singleton]
  · exact N.twoVariation_of_not_le k hab _

/-- The zero curve has zero `twoVariation`. -/
@[simp, grind =]
theorem twoVariation_zero (N : GeneralizedTwoNorm W) (k : B) (a b : ℝ) :
    N.twoVariation k (0 : Set.Icc a b → N.leftSlice k) = 0 :=
  N.twoVariation_const k 0

/-! ### Subsection 4.2 (Core Predicate): Bounded generalized 2-variation -/

/-- A mapping `g : Set.Icc a b → N.leftSlice k` has **bounded generalized `2`-variation** if the
set of its partition `2`-variations over all subdivisions of `[a, b]` is bounded above in `ℝ`. -/
def HasBoundedTwoVariation (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) : Prop :=
  BddAbove (N.partitionTwoVariationSet k g)

/-- Definitional unfolding of `HasBoundedTwoVariation`. -/
theorem hasBoundedTwoVariation_def (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.HasBoundedTwoVariation k g = BddAbove (N.partitionTwoVariationSet k g) := rfl

/-- Explicit upper-bound characterization of `HasBoundedTwoVariation`. -/
theorem hasBoundedTwoVariation_iff (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.HasBoundedTwoVariation k g ↔
      ∃ C : ℝ, ∀ P : IntervalSubdivision a b, N.partitionTwoVariation k g P ≤ C := by
  rw [hasBoundedTwoVariation_def, bddAbove_def]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun P ↦ hC _ ⟨P, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨P, rfl⟩; exact hC P⟩⟩

/-- `HasBoundedTwoVariation k g` holds if and only if the extended `2`-variation satisfies
`N.eTwoVariation k g < ⊤` ($V_a^b(g, \mathbb{W}^k) < \infty$). -/
theorem hasBoundedTwoVariation_iff_eTwoVariation_lt_top (N : GeneralizedTwoNorm W) (k : B)
    {a b : ℝ} (g : Set.Icc a b → N.leftSlice k) :
    N.HasBoundedTwoVariation k g ↔ N.eTwoVariation k g < ⊤ := by
  rw [hasBoundedTwoVariation_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact lt_of_le_of_lt (b := ENNReal.ofReal C)
      (iSup_le fun P ↦ ENNReal.ofReal_le_ofReal (hC P)) ENNReal.ofReal_lt_top
  · intro hlt
    refine ⟨(N.eTwoVariation k g).toReal, fun P ↦ ?_⟩
    have hle : ENNReal.ofReal (N.partitionTwoVariation k g P) ≤ N.eTwoVariation k g :=
      le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k g Q)) P
    have hreal := ENNReal.toReal_mono hlt.ne hle
    rwa [ENNReal.toReal_ofReal (N.partitionTwoVariation_nonneg k g P)] at hreal

/-- If `g` has bounded generalized `2`-variation, its extended `2`-variation is finite (`< ⊤`). -/
theorem HasBoundedTwoVariation.eTwoVariation_lt_top {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) :
    N.eTwoVariation k g < ⊤ :=
  (N.hasBoundedTwoVariation_iff_eTwoVariation_lt_top k g).mp hg

/-- Every partition `2`-variation of a mapping with bounded generalized `2`-variation is bounded
above by `twoVariation k g`. -/
theorem partitionTwoVariation_le_twoVariation {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k g P ≤ N.twoVariation k g :=
  le_csSup hg ⟨P, rfl⟩

/-- Least-upper-bound characterization of `twoVariation k g ≤ C` when `a ≤ b` and `g` has bounded
generalized `2`-variation. -/
theorem twoVariation_le_iff {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ} (hab : a ≤ b)
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) {C : ℝ} :
    N.twoVariation k g ≤ C ↔
      ∀ P : IntervalSubdivision a b, N.partitionTwoVariation k g P ≤ C := by
  rw [twoVariation_def, csSup_le_iff hg (N.partitionTwoVariationSet_nonempty k hab g)]
  exact ⟨fun h P ↦ h _ ⟨P, rfl⟩, by rintro h _ ⟨P, rfl⟩; exact h P⟩

/-- When `g` has bounded generalized `2`-variation, `twoVariation k g` agrees with
`(N.eTwoVariation k g).toReal`. -/
theorem twoVariation_eq_toReal_eTwoVariation {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) :
    N.twoVariation k g = (N.eTwoVariation k g).toReal := by
  by_cases hab : a ≤ b
  · apply le_antisymm
    · refine (N.twoVariation_le_iff hab hg).mpr fun P ↦ ?_
      have hle : ENNReal.ofReal (N.partitionTwoVariation k g P) ≤ N.eTwoVariation k g :=
        le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k g Q)) P
      have hreal := ENNReal.toReal_mono hg.eTwoVariation_lt_top.ne hle
      rwa [ENNReal.toReal_ofReal (N.partitionTwoVariation_nonneg k g P)] at hreal
    · refine ENNReal.toReal_le_of_le_ofReal (N.twoVariation_nonneg k g) ?_
      exact iSup_le fun P ↦ ENNReal.ofReal_le_ofReal (N.partitionTwoVariation_le_twoVariation hg P)
  · rw [N.twoVariation_of_not_le k hab g, N.eTwoVariation_of_not_le k hab g, ENNReal.toReal_zero]

/-- When `g` has bounded generalized `2`-variation, `ENNReal.ofReal (N.twoVariation k g)` recovers
`N.eTwoVariation k g`. -/
theorem ofReal_twoVariation {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) :
    ENNReal.ofReal (N.twoVariation k g) = N.eTwoVariation k g := by
  rw [N.twoVariation_eq_toReal_eTwoVariation hg, ENNReal.ofReal_toReal hg.eTwoVariation_lt_top.ne]

/-- If every partition `2`-variation of `g` equals `c`, then `g` has bounded generalized
`2`-variation. -/
theorem hasBoundedTwoVariation_of_partitionTwoVariation_eq {N : GeneralizedTwoNorm W} {k : B}
    {a b c : ℝ} {g : Set.Icc a b → N.leftSlice k}
    (h : ∀ P : IntervalSubdivision a b, N.partitionTwoVariation k g P = c) :
    N.HasBoundedTwoVariation k g :=
  (N.hasBoundedTwoVariation_iff k g).mpr ⟨c, fun P ↦ (h P).le⟩

/-- If `a ≤ b` and every partition `2`-variation of `g` equals `c`, then `twoVariation k g = c`. -/
theorem twoVariation_of_partitionTwoVariation_eq {N : GeneralizedTwoNorm W} {k : B} {a b c : ℝ}
    (hab : a ≤ b) {g : Set.Icc a b → N.leftSlice k}
    (h : ∀ P : IntervalSubdivision a b, N.partitionTwoVariation k g P = c) :
    N.twoVariation k g = c := by
  have hset : N.partitionTwoVariationSet k g = {c} := by
    ext v
    simp only [mem_partitionTwoVariationSet_iff, h, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨singleSubdivision hab, hv.symm⟩⟩
  rw [twoVariation_def, hset, csSup_singleton]

/-! ### Homogeneity, curve subadditivity, and repaired directional subadditivity -/

/-- Partition `2`-variation scales homogeneously by `‖α‖` under scalar multiplication of `g`. -/
@[simp, grind =]
theorem partitionTwoVariation_smul (N : GeneralizedTwoNorm W) (k : B) (α : ℂ) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k (α • g) P = ‖α‖ * N.partitionTwoVariation k g P := by
  simp only [partitionTwoVariation_def, Pi.smul_apply, ← smul_sub, sliceNorm_smul, Finset.mul_sum]

/-- Scalar homogeneity of extended `2`-variation:
`N.eTwoVariation k (α • g) = ENNReal.ofReal ‖α‖ * N.eTwoVariation k g`. -/
theorem eTwoVariation_smul (N : GeneralizedTwoNorm W) (k : B) (α : ℂ) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.eTwoVariation k (α • g) = ENNReal.ofReal ‖α‖ * N.eTwoVariation k g := by
  simp only [eTwoVariation_def, partitionTwoVariation_smul]
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ ENNReal.ofReal_mul (norm_nonneg α)

/-- Scalar multiple closure of `HasBoundedTwoVariation`. -/
theorem HasBoundedTwoVariation.smul {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) (α : ℂ) :
    N.HasBoundedTwoVariation k (α • g) := by
  rw [hasBoundedTwoVariation_iff_eTwoVariation_lt_top, eTwoVariation_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eTwoVariation_lt_top

/-- Scalar homogeneity of real `2`-variation:
$V_a^b(\alpha g, \mathbb{W}^k) = |\alpha| V_a^b(g, \mathbb{W}^k)$. -/
theorem twoVariation_smul (N : GeneralizedTwoNorm W) (k : B) (α : ℂ) {a b : ℝ}
    (g : Set.Icc a b → N.leftSlice k) :
    N.twoVariation k (α • g) = ‖α‖ * N.twoVariation k g := by
  by_cases hα : α = 0
  · subst hα; simp [zero_smul]
  · by_cases hg : N.HasBoundedTwoVariation k g
    · rw [N.twoVariation_eq_toReal_eTwoVariation (hg.smul α),
        N.twoVariation_eq_toReal_eTwoVariation hg, N.eTwoVariation_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (norm_nonneg α)]
    · have hnot : ¬ N.HasBoundedTwoVariation k (α • g) := fun hαg ↦ by
        have hback := hαg.smul α⁻¹
        rw [inv_smul_smul₀ hα] at hback
        exact hg hback
      rw [twoVariation_def, twoVariation_def, Real.sSup_of_not_bddAbove hnot,
        Real.sSup_of_not_bddAbove hg, mul_zero]

/-- Subadditivity of partition `2`-variation in the curve argument. -/
theorem partitionTwoVariation_add_le (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g h : Set.Icc a b → N.leftSlice k) (P : IntervalSubdivision a b) :
    N.partitionTwoVariation k (g + h) P ≤
      N.partitionTwoVariation k g P + N.partitionTwoVariation k h P := by
  rw [partitionTwoVariation_def, partitionTwoVariation_def, partitionTwoVariation_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.add_apply, add_sub_add_comm]
  exact N.sliceNorm_add_le k _ _

/-- Subadditivity of extended `2`-variation in the curve argument:
`N.eTwoVariation k (g + h) ≤ N.eTwoVariation k g + N.eTwoVariation k h`. -/
theorem eTwoVariation_add_le (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (g h : Set.Icc a b → N.leftSlice k) :
    N.eTwoVariation k (g + h) ≤ N.eTwoVariation k g + N.eTwoVariation k h := by
  refine iSup_le fun P ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (N.partitionTwoVariation_add_le k g h P)).trans ?_
  rw [ENNReal.ofReal_add (N.partitionTwoVariation_nonneg k g P)
    (N.partitionTwoVariation_nonneg k h P)]
  exact add_le_add (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k g Q)) P)
    (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k h Q)) P)

/-- Additive closure of `HasBoundedTwoVariation`. -/
theorem HasBoundedTwoVariation.add {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g h : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    (hh : N.HasBoundedTwoVariation k h) :
    N.HasBoundedTwoVariation k (g + h) := by
  rw [hasBoundedTwoVariation_iff_eTwoVariation_lt_top]
  exact lt_of_le_of_lt (N.eTwoVariation_add_le k g h)
    (ENNReal.add_lt_top.mpr ⟨hg.eTwoVariation_lt_top, hh.eTwoVariation_lt_top⟩)

/-- Subadditivity of real `2`-variation on mappings of bounded generalized `2`-variation:
$V_a^b(g + h, \mathbb{W}^k) \le V_a^b(g, \mathbb{W}^k) + V_a^b(h, \mathbb{W}^k)$. -/
theorem twoVariation_add_le {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g h : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    (hh : N.HasBoundedTwoVariation k h) :
    N.twoVariation k (g + h) ≤ N.twoVariation k g + N.twoVariation k h := by
  rw [N.twoVariation_eq_toReal_eTwoVariation (hg.add hh),
    N.twoVariation_eq_toReal_eTwoVariation hg, N.twoVariation_eq_toReal_eTwoVariation hh,
    ← ENNReal.toReal_add hg.eTwoVariation_lt_top.ne hh.eTwoVariation_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hg.eTwoVariation_lt_top.ne, hh.eTwoVariation_lt_top.ne⟩)
    (N.eTwoVariation_add_le k g h)

/-- Canonical inclusion of a curve valued in `W^k ⊓ W^l` into the first left slice `W^k`. -/
def inlLeftSlice (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) : Set.Icc a b → N.leftSlice k :=
  fun t ↦ ⟨(g t).1, (g t).2.1⟩

/-- Definitional unfolding of `inlLeftSlice`. -/
theorem inlLeftSlice_def (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) :
    N.inlLeftSlice k l g = fun t ↦ ⟨(g t).1, (g t).2.1⟩ := rfl

/-- Canonical inclusion of a curve valued in `W^k ⊓ W^l` into the second left slice `W^l`. -/
def inrLeftSlice (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) : Set.Icc a b → N.leftSlice l :=
  fun t ↦ ⟨(g t).1, (g t).2.2⟩

/-- Definitional unfolding of `inrLeftSlice`. -/
theorem inrLeftSlice_def (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) :
    N.inrLeftSlice k l g = fun t ↦ ⟨(g t).1, (g t).2.2⟩ := rfl

/-- Canonical inclusion of a curve valued in `W^k ⊓ W^l` into the sum slice `W^{k + l}` via
`N.inf_leftSlice_le_add k l`. -/
def addLeftSlice (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) : Set.Icc a b → N.leftSlice (k + l) :=
  fun t ↦ ⟨(g t).1, N.inf_leftSlice_le_add k l (g t).2⟩

/-- Definitional unfolding of `addLeftSlice`. -/
theorem addLeftSlice_def (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) :
    N.addLeftSlice k l g = fun t ↦ ⟨(g t).1, N.inf_leftSlice_le_add k l (g t).2⟩ := rfl

/-- Second-slot subadditivity of partition `2`-variation on `W^k ⊓ W^l` via Lewandowska's axiom
`(G2)`: $V_a^b[g, \mathbb{W}^{k + l}; P] \le V_a^b[g, \mathbb{W}^k; P] + V_a^b[g, \mathbb{W}^l; P]$.
-/
theorem partitionTwoVariation_add_direction_le (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) (P : IntervalSubdivision a b) :
    N.partitionTwoVariation (k + l) (N.addLeftSlice k l g) P ≤
      N.partitionTwoVariation k (N.inlLeftSlice k l g) P +
        N.partitionTwoVariation l (N.inrLeftSlice k l g) P := by
  rw [partitionTwoVariation_def, partitionTwoVariation_def, partitionTwoVariation_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let d := g ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ - g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩
  exact N.sliceNorm_inf_add_le k l d.2.1 d.2.2

/-- Second-slot subadditivity of extended `2`-variation on `W^k ⊓ W^l`:
`eTwoVariation (k + l) (addLeftSlice k l g) ≤ eTwoVariation k (inlLeftSlice k l g) +
eTwoVariation l (inrLeftSlice k l g)`. -/
theorem eTwoVariation_add_direction_le (N : GeneralizedTwoNorm W) (k l : B) {a b : ℝ}
    (g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)) :
    N.eTwoVariation (k + l) (N.addLeftSlice k l g) ≤
      N.eTwoVariation k (N.inlLeftSlice k l g) + N.eTwoVariation l (N.inrLeftSlice k l g) := by
  refine iSup_le fun P ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (N.partitionTwoVariation_add_direction_le k l g P)).trans ?_
  rw [ENNReal.ofReal_add (N.partitionTwoVariation_nonneg k _ P)
    (N.partitionTwoVariation_nonneg l _ P)]
  exact add_le_add
    (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k (N.inlLeftSlice k l g) Q)) P)
    (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation l (N.inrLeftSlice k l g) Q)) P)

/-- If `g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)` has bounded generalized `2`-variation
along both `k` and `l`, then it has bounded generalized `2`-variation along `k + l`. -/
theorem hasBoundedTwoVariation_add_direction {N : GeneralizedTwoNorm W} {k l : B} {a b : ℝ}
    {g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)}
    (hgk : N.HasBoundedTwoVariation k (N.inlLeftSlice k l g))
    (hgl : N.HasBoundedTwoVariation l (N.inrLeftSlice k l g)) :
    N.HasBoundedTwoVariation (k + l) (N.addLeftSlice k l g) := by
  rw [hasBoundedTwoVariation_iff_eTwoVariation_lt_top]
  exact lt_of_le_of_lt (N.eTwoVariation_add_direction_le k l g)
    (ENNReal.add_lt_top.mpr ⟨hgk.eTwoVariation_lt_top, hgl.eTwoVariation_lt_top⟩)

/-- Repaired second-slot subadditivity of real `2`-variation on `W^k ⊓ W^l`:
$V_a^b(g, \mathbb{W}^{k + l}) \le V_a^b(g, \mathbb{W}^k) + V_a^b(g, \mathbb{W}^l)$. -/
theorem twoVariation_add_direction_le {N : GeneralizedTwoNorm W} {k l : B} {a b : ℝ}
    {g : Set.Icc a b → ↥(N.leftSlice k ⊓ N.leftSlice l)}
    (hgk : N.HasBoundedTwoVariation k (N.inlLeftSlice k l g))
    (hgl : N.HasBoundedTwoVariation l (N.inrLeftSlice k l g)) :
    N.twoVariation (k + l) (N.addLeftSlice k l g) ≤
      N.twoVariation k (N.inlLeftSlice k l g) + N.twoVariation l (N.inrLeftSlice k l g) := by
  rw [N.twoVariation_eq_toReal_eTwoVariation (N.hasBoundedTwoVariation_add_direction hgk hgl),
    N.twoVariation_eq_toReal_eTwoVariation hgk, N.twoVariation_eq_toReal_eTwoVariation hgl,
    ← ENNReal.toReal_add hgk.eTwoVariation_lt_top.ne hgl.eTwoVariation_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hgk.eTwoVariation_lt_top.ne, hgl.eTwoVariation_lt_top.ne⟩)
    (N.eTwoVariation_add_direction_le k l g)

end GeneralizedTwoNorm

/-! ### Subsection 4.2 (Bridges): Gähler `(2, k)`-variation and classical seminormed variation -/

/-- Cure–Ferrer–Ferrer's partition `(2, k)`-variation
$\sum_{i=0}^{n-1} \|g(t_{i+1}) - g(t_i), k\|$ of `g : Set.Icc a b → X` in a Gähler `2`-normed space
`X` over `ℂ`. -/
noncomputable def gahlerPartitionTwoKVariation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X)
    (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n,
    PaperLib.NormedSpace.twoNorm ℂ
      (g ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ - g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩) k

/-- Definitional unfolding of `gahlerPartitionTwoKVariation`. -/
theorem gahlerPartitionTwoKVariation_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X)
    (P : IntervalSubdivision a b) :
    gahlerPartitionTwoKVariation k g P =
      ∑ i : Fin P.n,
        PaperLib.NormedSpace.twoNorm ℂ
          (g ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
            g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩) k := rfl

/-- Cure–Ferrer–Ferrer's total `(2, k)`-variation $V_a^b(g, X, k)$ of `g : Set.Icc a b → X` in a
Gähler `2`-normed space `X` over `ℂ`. -/
noncomputable def gahlerTwoKVariation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) : ℝ :=
  sSup (Set.range (gahlerPartitionTwoKVariation k g))

/-- Definitional unfolding of `gahlerTwoKVariation`. -/
theorem gahlerTwoKVariation_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) :
    gahlerTwoKVariation k g = sSup (Set.range (gahlerPartitionTwoKVariation k g)) := rfl

/-- Bounded `(2, k)`-variation predicate of Cure–Ferrer–Ferrer for `g : Set.Icc a b → X` in a
Gähler `2`-normed space `X` over `ℂ`. -/
def HasBoundedGahlerTwoKVariation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) : Prop :=
  BddAbove (Set.range (gahlerPartitionTwoKVariation k g))

/-- Definitional unfolding of `HasBoundedGahlerTwoKVariation`. -/
theorem hasBoundedGahlerTwoKVariation_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) :
    HasBoundedGahlerTwoKVariation k g =
      BddAbove (Set.range (gahlerPartitionTwoKVariation k g)) := rfl

/-- Partition `2`-variation on `(ofGahlerTwoNormedSpace X).toGeneralizedTwoNorm` coincides with
`gahlerPartitionTwoKVariation`. -/
theorem ofGahlerTwoNormedSpace_partitionTwoVariation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X)
    (P : IntervalSubdivision a b) :
    (ofGahlerTwoNormedSpace X).toGeneralizedTwoNorm.partitionTwoVariation k
        (fun t ↦ ⟨g t, trivial⟩) P =
      gahlerPartitionTwoKVariation k g P := rfl

/-- Viewing a Gähler `2`-normed space `X` as `ofGahlerTwoNormedSpace X`, generalized `2`-variation
$V_a^b(g, \mathbb{W}^k)$ equals Gähler `(2, k)`-variation $V_a^b(g, X, k)$. -/
theorem ofGahlerTwoNormedSpace_twoVariation {X : Type*} [AddCommGroup X] [Module ℂ X]
    [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) :
    (ofGahlerTwoNormedSpace X).toGeneralizedTwoNorm.twoVariation k (fun t ↦ ⟨g t, trivial⟩) =
      gahlerTwoKVariation k g := rfl

/-- Bounded generalized `2`-variation in `ofGahlerTwoNormedSpace X` is equivalent to Gähler bounded
`(2, k)`-variation `HasBoundedGahlerTwoKVariation k g`. -/
theorem ofGahlerTwoNormedSpace_hasBoundedTwoVariation_iff {X : Type*} [AddCommGroup X]
    [Module ℂ X] [PaperLib.NormedSpace.TwoNormedSpace ℂ X] (k : X) {a b : ℝ}
    (g : Set.Icc a b → X) :
    (ofGahlerTwoNormedSpace X).toGeneralizedTwoNorm.HasBoundedTwoVariation k
        (fun t ↦ ⟨g t, trivial⟩) ↔
      HasBoundedGahlerTwoKVariation k g := Iff.rfl

/-- Canonical restriction of a curve `g : ℝ → X` in a complex seminormed space `X` to the `k`-slice
of `(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm` on `Set.Icc a b`. -/
def seminormedSelfCurve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] (k : X)
    {a b : ℝ} (g : ℝ → X) :
    Set.Icc a b → (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.leftSlice k :=
  fun t ↦ ⟨g t.1, trivial⟩

/-- Definitional unfolding of `seminormedSelfCurve`. -/
theorem seminormedSelfCurve_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] (k : X)
    {a b : ℝ} (g : ℝ → X) :
    seminormedSelfCurve k (a := a) (b := b) g = fun t ↦ ⟨g t.1, trivial⟩ := rfl

/-- Canonical embedding of an interval mapping `g : Set.Icc a b → X` in a complex seminormed space
`X` into the `k`-slice of `(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm`. -/
def seminormedSelfIccCurve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] (k : X)
    {a b : ℝ} (g : Set.Icc a b → X) :
    Set.Icc a b → (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.leftSlice k :=
  fun t ↦ ⟨g t, trivial⟩

/-- Definitional unfolding of `seminormedSelfIccCurve`. -/
theorem seminormedSelfIccCurve_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (k : X) {a b : ℝ} (g : Set.Icc a b → X) :
    seminormedSelfIccCurve k g = fun t ↦ ⟨g t, trivial⟩ := rfl

private theorem iSup_sum_edist_intervalSubdivision {X : Type*} [PseudoEMetricSpace X] {a b : ℝ}
    (g : ℝ → X) :
    (⨆ P : IntervalSubdivision a b,
        ∑ i : Fin P.n, edist (g (P.pts i.succ)) (g (P.pts i.castSucc))) =
      eVariationOn g (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · apply le_antisymm
    · refine iSup_le fun P ↦ ?_
      let u : ℕ → ℝ := fun i ↦
        if hi : i ≤ P.n then P.pts ⟨i, Nat.lt_succ_of_le hi⟩ else b
      have hu : Monotone u := fun i j hij ↦ by
        dsimp only [u]; split_ifs with hi hj hj
        · exact P.monotone (Fin.mk_le_mk.mpr hij)
        · exact (P.pts_mem_Icc _).2
        · omega
        · exact le_rfl
      have hus : ∀ i : ℕ, u i ∈ Set.Icc a b := fun i ↦ by
        dsimp only [u]; split_ifs with hi
        · exact P.pts_mem_Icc _
        · exact ⟨hab, le_rfl⟩
      have hsum :
          (∑ i : Fin P.n, edist (g (P.pts i.succ)) (g (P.pts i.castSucc))) =
            ∑ i ∈ Finset.range P.n, edist (g (u (i + 1))) (g (u i)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u]
        split_ifs with h1 h0 h0
        · rfl
        · omega
        · omega
        · omega
      exact hsum ▸ eVariationOn.sum_le hu hus
    · refine iSup_le fun ⟨m, ⟨u, hu, hus⟩⟩ ↦ ?_
      let P : IntervalSubdivision a b :=
        { n := m + 2
          hn := by omega
          pts := fun j ↦ if j.1 = 0 then a else if j.1 ≤ m + 1 then u (j.1 - 1) else b
          monotone := fun i j hij ↦ by
            have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
            dsimp only; split_ifs with hi0 hi1 hj0 hj1 hj0 hj1 hj0
            · exact le_rfl
            · exact (hus _).1
            · exact hab
            · omega
            · exact hu (by omega)
            · exact (hus _).2
            · omega
            · omega
            · exact le_rfl
          pts_zero := by simp
          pts_last := by simp [Fin.val_last, show ¬ m + 2 ≤ m + 1 by omega] }
      let emb : Fin m ↪ Fin P.n :=
        ⟨fun k ↦ ⟨k.1 + 1, by dsimp [P]; omega⟩, fun k₁ k₂ hk ↦
          Fin.ext (by have hv := congrArg Fin.val hk; dsimp at hv; omega)⟩
      have hle :
          (∑ k ∈ Finset.range m, edist (g (u (k + 1))) (g (u k))) ≤
            ∑ i : Fin P.n, edist (g (P.pts i.succ)) (g (P.pts i.castSucc)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        calc
          (∑ k : Fin m, edist (g (u (k.1 + 1))) (g (u k.1)))
              = ∑ k : Fin m, edist (g (P.pts (emb k).succ)) (g (P.pts (emb k).castSucc)) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hc0 : k.1 + 1 ≠ 0 := by omega
                have hc1 : k.1 + 1 ≤ m + 1 := by omega
                have hs0 : k.1 + 1 + 1 ≠ 0 := by omega
                have hs1 : k.1 + 1 + 1 ≤ m + 1 := by omega
                have hcs : P.pts (emb k).castSucc = u k.1 := by
                  change (if k.1 + 1 = 0 then a else if k.1 + 1 ≤ m + 1 then u (k.1 + 1 - 1)
                    else b) = u k.1
                  rw [ite_eq_right hc0, ite_eq_left hc1, Nat.add_sub_cancel]
                have hsc : P.pts (emb k).succ = u (k.1 + 1) := by
                  change (if k.1 + 1 + 1 = 0 then a else if k.1 + 1 + 1 ≤ m + 1 then
                    u (k.1 + 1 + 1 - 1) else b) = u (k.1 + 1)
                  rw [ite_eq_right hs0, ite_eq_left hs1, Nat.add_sub_cancel]
                rw [hcs, hsc]
          _ = ∑ i ∈ Finset.univ.map emb, edist (g (P.pts i.succ)) (g (P.pts i.castSucc)) :=
                (Finset.sum_map Finset.univ emb
                  (fun i : Fin P.n ↦ edist (g (P.pts i.succ)) (g (P.pts i.castSucc)))).symm
          _ ≤ ∑ i : Fin P.n, edist (g (P.pts i.succ)) (g (P.pts i.castSucc)) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
      exact hle.trans
        (le_iSup (fun Q : IntervalSubdivision a b ↦
          ∑ i : Fin Q.n, edist (g (Q.pts i.succ)) (g (Q.pts i.castSucc))) P)
  · have : IsEmpty (IntervalSubdivision a b) := isEmpty_intervalSubdivision_of_not_le hab
    rw [Set.Icc_eq_empty hab, eVariationOn.subsingleton g Set.subsingleton_empty]
    simp

/-- Quantitative bridge for `seminormedSelfCurve`: the extended `2`-variation of `g : ℝ → X` in
`(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm` along `k : X` equals
`ENNReal.ofReal ‖k‖ * eVariationOn g (Set.Icc a b)`. -/
theorem eTwoVariation_seminormedSelfCurve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (k : X) {a b : ℝ} (g : ℝ → X) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.eTwoVariation k
        (seminormedSelfCurve k (a := a) (b := b) g) =
      ENNReal.ofReal ‖k‖ * eVariationOn g (Set.Icc a b) := by
  rw [GeneralizedTwoNorm.eTwoVariation_def, ← iSup_sum_edist_intervalSubdivision g,
    ENNReal.mul_iSup]
  refine iSup_congr fun P ↦ ?_
  have hpart :
      (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.partitionTwoVariation k
          (seminormedSelfCurve k (a := a) (b := b) g) P =
        ‖k‖ * ∑ i : Fin P.n, ‖g (P.pts i.succ) - g (P.pts i.castSucc)‖ := by
    rw [GeneralizedTwoNorm.partitionTwoVariation_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofSeminormedSpaceSelf_sliceNorm]
    exact mul_comm _ ‖k‖
  rw [hpart, ENNReal.ofReal_mul (norm_nonneg k),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]

/-- Every curve `g : ℝ → X` of bounded variation on `Set.Icc a b` in a complex seminormed space
`X` has bounded generalized `2`-variation in `(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm` along
every `k : X`. -/
theorem hasBoundedTwoVariation_of_boundedVariationOn {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (k : X) {a b : ℝ} {g : ℝ → X}
    (hg : BoundedVariationOn g (Set.Icc a b)) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.HasBoundedTwoVariation k
      (seminormedSelfCurve k (a := a) (b := b) g) := by
  rw [GeneralizedTwoNorm.hasBoundedTwoVariation_iff_eTwoVariation_lt_top,
    eTwoVariation_seminormedSelfCurve]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.lt_top

/-- Quantitative real `2`-variation formula for `g : ℝ → X` of bounded variation on `[a, b]`:
$V_a^b(g, \mathbb{W}^k) = \|k\| V_a^b(g, X)$. -/
theorem twoVariation_seminormedSelfCurve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (k : X) {a b : ℝ} {g : ℝ → X} (hg : BoundedVariationOn g (Set.Icc a b)) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.twoVariation k
        (seminormedSelfCurve k (a := a) (b := b) g) =
      ‖k‖ * (eVariationOn g (Set.Icc a b)).toReal := by
  rw [(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.twoVariation_eq_toReal_eTwoVariation
      (hasBoundedTwoVariation_of_boundedVariationOn k hg),
    eTwoVariation_seminormedSelfCurve, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg k)]

/-- Quantitative extended `2`-variation bridge for mappings `g : Set.Icc a b → X` directly defined
on the closed interval `Set.Icc a b`. -/
theorem eTwoVariation_seminormedSelfIccCurve {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (k : X) {a b : ℝ} (g : Set.Icc a b → X) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.eTwoVariation k
        (seminormedSelfIccCurve k g) =
      ENNReal.ofReal ‖k‖ * eVariationOn g Set.univ := by
  by_cases hab : a ≤ b
  · let gExt : ℝ → X := fun t ↦ g (Set.projIcc a b hab t)
    have hcurve : seminormedSelfIccCurve k g = seminormedSelfCurve k (a := a) (b := b) gExt := by
      funext t; ext; simp [seminormedSelfIccCurve, seminormedSelfCurve, gExt, Set.projIcc_val]
    have hcomp : g = gExt ∘ (Subtype.val : Set.Icc a b → ℝ) := by
      funext t; simp [gExt, Set.projIcc_val]
    have hvar : eVariationOn g Set.univ = eVariationOn gExt (Set.Icc a b) := by
      conv_lhs => rw [hcomp]
      rw [eVariationOn.comp_eq_of_monotoneOn gExt Subtype.val (fun _ _ _ _ h ↦ h),
        Subtype.coe_image_univ (Set.Icc a b)]
    rw [hcurve, hvar, eTwoVariation_seminormedSelfCurve]
  · have : IsEmpty (Set.Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
    rw [(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.eTwoVariation_of_not_le k hab _,
      eVariationOn.subsingleton g Set.subsingleton_of_subsingleton, mul_zero]

/-- Companion bounded-variation bridge for interval mappings `g : Set.Icc a b → X` satisfying
`BoundedVariationOn g Set.univ`. -/
theorem hasBoundedTwoVariation_seminormedSelfIccCurve_of_boundedVariationOn {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] (k : X) {a b : ℝ} {g : Set.Icc a b → X}
    (hg : BoundedVariationOn g Set.univ) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.HasBoundedTwoVariation k
      (seminormedSelfIccCurve k g) := by
  rw [GeneralizedTwoNorm.hasBoundedTwoVariation_iff_eTwoVariation_lt_top,
    eTwoVariation_seminormedSelfIccCurve]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.lt_top

/-- Companion real `2`-variation identity for `g : Set.Icc a b → X` satisfying
`BoundedVariationOn g Set.univ`. -/
theorem twoVariation_seminormedSelfIccCurve {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (k : X) {a b : ℝ} {g : Set.Icc a b → X}
    (hg : BoundedVariationOn g Set.univ) :
    (ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.twoVariation k
        (seminormedSelfIccCurve k g) =
      ‖k‖ * (eVariationOn g Set.univ).toReal := by
  rw [(ofSeminormedSpaceSelf X).toGeneralizedTwoNorm.twoVariation_eq_toReal_eTwoVariation
      (hasBoundedTwoVariation_seminormedSelfIccCurve_of_boundedVariationOn k hg),
    eTwoVariation_seminormedSelfIccCurve, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg k)]

/-! ### Subsection 4.2 (Oscillation & Boundedness): Pairwise distance bound and `(2, k)`-boundedness
-/

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

/-- If `g : Set.Icc a b → N.leftSlice k` has bounded generalized `2`-variation and
`a ≤ s < m ≤ b`, then $\|g(s) - g(m), k\| \le V_a^b(g, \mathbb{W}^k)$. -/
theorem sliceNorm_sub_le_twoVariation_of_lt {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    {s m : ℝ} (has : a ≤ s) (hsm : s < m) (hmb : m ≤ b) :
    N.sliceNorm k
        (g ⟨s, has, hsm.le.trans hmb⟩ - g ⟨m, has.trans hsm.le, hmb⟩) ≤
      N.twoVariation k g := by
  let P₀ : IntervalSubdivision a b := threeSubdivision has hsm.le hmb
  let a₀ : Set.Icc a b := ⟨a, le_rfl, has.trans (hsm.le.trans hmb)⟩
  let s₀ : Set.Icc a b := ⟨s, has, hsm.le.trans hmb⟩
  let m₀ : Set.Icc a b := ⟨m, has.trans hsm.le, hmb⟩
  let b₀ : Set.Icc a b := ⟨b, (has.trans hsm.le).trans hmb, le_rfl⟩
  have hP₀ : N.partitionTwoVariation k g P₀ ≤ N.twoVariation k g :=
    N.partitionTwoVariation_le_twoVariation hg P₀
  have hsum : N.partitionTwoVariation k g P₀ =
      N.sliceNorm k (g s₀ - g a₀) + N.sliceNorm k (g m₀ - g s₀) + N.sliceNorm k (g b₀ - g m₀) := by
    rw [partitionTwoVariation_def]
    change ∑ i : Fin 3,
        N.sliceNorm k (g ⟨P₀.pts i.succ, P₀.pts_mem_Icc i.succ⟩ -
          g ⟨P₀.pts i.castSucc, P₀.pts_mem_Icc i.castSucc⟩) = _
    rw [Fin.sum_univ_three]
    rfl
  linarith [N.sliceNorm_nonneg k (g s₀ - g a₀), N.sliceNorm_nonneg k (g b₀ - g m₀),
    N.sliceNorm_sub_rev k (g s₀) (g m₀)]

/-- General oscillation bound for any two points `s, m ∈ Set.Icc a b`:
$\|g(s) - g(m), k\| \le V_a^b(g, \mathbb{W}^k)$ whenever `g` has bounded generalized `2`-variation.
-/
theorem sliceNorm_sub_le_twoVariation {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    (s m : Set.Icc a b) :
    N.sliceNorm k (g s - g m) ≤ N.twoVariation k g := by
  rcases lt_trichotomy s.1 m.1 with hlt | heq | hgt
  · exact N.sliceNorm_sub_le_twoVariation_of_lt hg s.2.1 hlt m.2.2
  · rw [Subtype.ext heq, sub_self, N.sliceNorm_zero]
    exact N.twoVariation_nonneg k g
  · rw [N.sliceNorm_sub_rev]
    exact N.sliceNorm_sub_le_twoVariation_of_lt hg m.2.1 hgt s.2.2

/-- Pointwise directional norm bound $\|g(x), k\| \le \|g(a), k\| + V_a^b(g, \mathbb{W}^k)$ on
`[a, b]` (`a ≤ b`) for any mapping `g` of bounded generalized `2`-variation. -/
theorem sliceNorm_le_add_twoVariation {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ} (hab : a ≤ b)
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) (x : Set.Icc a b) :
    N.sliceNorm k (g x) ≤
      N.sliceNorm k (g ⟨a, Set.left_mem_Icc.mpr hab⟩) + N.twoVariation k g := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hrev : N.sliceNorm k (g x) - N.sliceNorm k (g a₀) ≤ N.sliceNorm k (g x - g a₀) :=
    (le_abs_self _).trans (N.abs_sliceNorm_sub_sliceNorm_le k (g x) (g a₀))
  linarith [N.sliceNorm_sub_le_twoVariation hg x a₀]

/-- Every mapping `g : Set.Icc a b → N.leftSlice k` with bounded generalized `2`-variation is
`(2, k)`-bounded on `[a, b]`. -/
theorem HasBoundedTwoVariation.isTwoKBounded {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) :
    N.IsTwoKBounded k g := by
  rw [N.isTwoKBounded_iff]
  by_cases hab : a ≤ b
  · exact ⟨N.sliceNorm k (g ⟨a, Set.left_mem_Icc.mpr hab⟩) + N.twoVariation k g,
      N.sliceNorm_le_add_twoVariation hab hg⟩
  · exact ⟨0, fun x ↦ (hab (x.2.1.trans x.2.2)).elim⟩

/-! ### Subsection 4.3: Vector space $BV([a, b], \mathbb{W}^k)$, interval additivity, and symmetric
two-norm -/

/-- Constant mappings have bounded generalized `2`-variation. -/
theorem HasBoundedTwoVariation.const (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    (c : N.leftSlice k) :
    N.HasBoundedTwoVariation k (fun _ : Set.Icc a b ↦ c) := by
  rw [hasBoundedTwoVariation_iff_eTwoVariation_lt_top, eTwoVariation_const]
  exact ENNReal.zero_lt_top

/-- The zero mapping has bounded generalized `2`-variation. -/
theorem HasBoundedTwoVariation.zero (N : GeneralizedTwoNorm W) (k : B) (a b : ℝ) :
    N.HasBoundedTwoVariation k (0 : Set.Icc a b → N.leftSlice k) :=
  HasBoundedTwoVariation.const N k 0

/-- Negation closure of `HasBoundedTwoVariation`. -/
theorem HasBoundedTwoVariation.neg {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g) :
    N.HasBoundedTwoVariation k (-g) := by
  simpa using hg.smul (-1 : ℂ)

/-- Subtraction closure of `HasBoundedTwoVariation`. -/
theorem HasBoundedTwoVariation.sub {N : GeneralizedTwoNorm W} {k : B} {a b : ℝ}
    {g h : Set.Icc a b → N.leftSlice k} (hg : N.HasBoundedTwoVariation k g)
    (hh : N.HasBoundedTwoVariation k h) :
    N.HasBoundedTwoVariation k (g - h) := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

/-- The `ℂ`-submodule $BV([a, b], \mathbb{W}^k) \le ([a, b] \to \mathbb{W}^k)$ of mappings
possessing bounded generalized `2`-variation. -/
def bvSubmodule (N : GeneralizedTwoNorm W) (k : B) (a b : ℝ) :
    Submodule ℂ (Set.Icc a b → N.leftSlice k) where
  carrier := {g | N.HasBoundedTwoVariation k g}
  zero_mem' := HasBoundedTwoVariation.zero N k a b
  add_mem' hg hh := hg.add hh
  smul_mem' α _ hg := hg.smul α

/-- Membership in `N.bvSubmodule k a b` is `N.HasBoundedTwoVariation k g`. -/
@[simp, grind =]
theorem mem_bvSubmodule_iff (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ}
    {g : Set.Icc a b → N.leftSlice k} :
    g ∈ N.bvSubmodule k a b ↔ N.HasBoundedTwoVariation k g := Iff.rfl

/-- The `ℂ`-vector space $BV([a, b], \mathbb{W}^k)$ of mappings on `[a, b]` with bounded generalized
`2`-variation. -/
abbrev BoundedTwoVariationFun (N : GeneralizedTwoNorm W) (k : B) (a b : ℝ) : Type _ :=
  ↥(N.bvSubmodule k a b)

end GeneralizedTwoNorm

/-- Restriction of `g : Set.Icc α β → E` to a subinterval `Set.Icc γ δ` (`α ≤ γ`, `δ ≤ β`). -/
def restrictIcc {E : Type*} {α β γ δ : ℝ} (hαγ : α ≤ γ) (hδβ : δ ≤ β)
    (g : Set.Icc α β → E) : Set.Icc γ δ → E :=
  fun t ↦ g ⟨t.1, hαγ.trans t.2.1, t.2.2.trans hδβ⟩

/-- Definitional unfolding of `restrictIcc`. -/
theorem restrictIcc_def {E : Type*} {α β γ δ : ℝ} (hαγ : α ≤ γ) (hδβ : δ ≤ β)
    (g : Set.Icc α β → E) :
    restrictIcc hαγ hδβ g = fun t ↦ g ⟨t.1, hαγ.trans t.2.1, t.2.2.trans hδβ⟩ := rfl

/-- Pointwise evaluation of `restrictIcc`. -/
@[simp, grind =]
theorem restrictIcc_apply {E : Type*} {α β γ δ : ℝ} (hαγ : α ≤ γ) (hδβ : δ ≤ β)
    (g : Set.Icc α β → E) (t : Set.Icc γ δ) :
    restrictIcc hαγ hδβ g t = g ⟨t.1, hαγ.trans t.2.1, t.2.2.trans hδβ⟩ := rfl

namespace GeneralizedTwoNorm

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {W : Set (A × B)}

private lemma sliceNorm_sub_congr {N : GeneralizedTwoNorm W} {k : B} {α β : ℝ}
    (g : Set.Icc α β → N.leftSlice k) {x₁ x₂ y₁ y₂ : Set.Icc α β}
    (h₁ : x₁.1 = y₁.1) (h₂ : x₂.1 = y₂.1) :
    N.sliceNorm k (g x₁ - g x₂) = N.sliceNorm k (g y₁ - g y₂) := by
  rw [Subtype.ext h₁, Subtype.ext h₂]

private theorem partitionTwoVariation_appendSubdivision (N : GeneralizedTwoNorm W) (k : B)
    {α r β : ℝ} (hr : r ∈ Set.Icc α β) (g : Set.Icc α β → N.leftSlice k)
    (P₁ : IntervalSubdivision α r) (P₂ : IntervalSubdivision r β) :
    N.partitionTwoVariation k g (appendSubdivision P₁ P₂) =
      N.partitionTwoVariation k (restrictIcc le_rfl hr.2 g) P₁ +
        N.partitionTwoVariation k (restrictIcc hr.1 le_rfl g) P₂ := by
  let P := appendSubdivision P₁ P₂
  rw [partitionTwoVariation_def, partitionTwoVariation_def, partitionTwoVariation_def]
  change (∑ idx : Fin (P₁.n + P₂.n),
      N.sliceNorm k (g ⟨P.pts idx.succ, P.pts_mem_Icc idx.succ⟩ -
        g ⟨P.pts idx.castSucc, P.pts_mem_Icc idx.castSucc⟩)) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [restrictIcc_apply, restrictIcc_apply]
    exact sliceNorm_sub_congr g (appendSubdivision_pts_left P₁ P₂ i.succ)
      (appendSubdivision_pts_left P₁ P₂ i.castSucc)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [restrictIcc_apply, restrictIcc_apply]
    exact sliceNorm_sub_congr g (appendSubdivision_pts_right P₁ P₂ j.succ)
      (appendSubdivision_pts_right P₁ P₂ j.castSucc)

private theorem partitionTwoVariation_le_clamp_add (N : GeneralizedTwoNorm W) (k : B)
    {α r β : ℝ} (hr : r ∈ Set.Icc α β) (g : Set.Icc α β → N.leftSlice k)
    (P : IntervalSubdivision α β) :
    N.partitionTwoVariation k g P ≤
      N.partitionTwoVariation k (restrictIcc le_rfl hr.2 g) (clampLeftSubdivision P hr) +
        N.partitionTwoVariation k (restrictIcc hr.1 le_rfl g) (clampRightSubdivision P hr) := by
  let P₁ := clampLeftSubdivision P hr
  let P₂ := clampRightSubdivision P hr
  rw [partitionTwoVariation_def, partitionTwoVariation_def, partitionTwoVariation_def]
  change (∑ i : Fin P.n, _) ≤ (∑ i : Fin P.n, _) + ∑ i : Fin P.n, _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [restrictIcc_apply, restrictIcc_apply, restrictIcc_apply, restrictIcc_apply]
  let u : Set.Icc α β := ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩
  let v : Set.Icc α β := ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩
  let r₀ : Set.Icc α β := ⟨r, hr⟩
  let u₁ : Set.Icc α β :=
    ⟨P₁.pts i.castSucc, (P₁.pts_mem_Icc i.castSucc).1, (P₁.pts_mem_Icc i.castSucc).2.trans hr.2⟩
  let v₁ : Set.Icc α β :=
    ⟨P₁.pts i.succ, (P₁.pts_mem_Icc i.succ).1, (P₁.pts_mem_Icc i.succ).2.trans hr.2⟩
  let u₂ : Set.Icc α β :=
    ⟨P₂.pts i.castSucc, hr.1.trans (P₂.pts_mem_Icc i.castSucc).1, (P₂.pts_mem_Icc i.castSucc).2⟩
  let v₂ : Set.Icc α β :=
    ⟨P₂.pts i.succ, hr.1.trans (P₂.pts_mem_Icc i.succ).1, (P₂.pts_mem_Icc i.succ).2⟩
  change N.sliceNorm k (g v - g u) ≤ N.sliceNorm k (g v₁ - g u₁) + N.sliceNorm k (g v₂ - g u₂)
  have huv : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
  by_cases hvr : P.pts i.succ ≤ r
  · have hur : P.pts i.castSucc ≤ r := huv.trans hvr
    rw [sliceNorm_sub_congr g (x₁ := v₁) (x₂ := u₁) (y₁ := v) (y₂ := u)
        (min_eq_left hvr) (min_eq_left hur),
      sliceNorm_sub_congr g (x₁ := v₂) (x₂ := u₂) (y₁ := r₀) (y₂ := r₀)
        (max_eq_right hvr) (max_eq_right hur),
      sub_self, N.sliceNorm_zero, add_zero]
  · by_cases hru : r ≤ P.pts i.castSucc
    · have hrv : r ≤ P.pts i.succ := hru.trans huv
      rw [sliceNorm_sub_congr g (x₁ := v₁) (x₂ := u₁) (y₁ := r₀) (y₂ := r₀)
          (min_eq_right hrv) (min_eq_right hru),
        sliceNorm_sub_congr g (x₁ := v₂) (x₂ := u₂) (y₁ := v) (y₂ := u)
          (max_eq_left hrv) (max_eq_left hru),
        sub_self, N.sliceNorm_zero, zero_add]
    · have hur : P.pts i.castSucc ≤ r := (not_le.mp hru).le
      have hrv : r ≤ P.pts i.succ := (not_le.mp hvr).le
      rw [sliceNorm_sub_congr g (x₁ := v₁) (x₂ := u₁) (y₁ := r₀) (y₂ := u)
          (min_eq_right hrv) (min_eq_left hur),
        sliceNorm_sub_congr g (x₁ := v₂) (x₂ := u₂) (y₁ := v) (y₂ := r₀)
          (max_eq_left hrv) (max_eq_right hur)]
      linarith [N.sliceNorm_sub_triangle k (g v) (g r₀) (g u)]

/-- Monotonicity of extended `2`-variation under restriction to `[γ, δ] ⊆ [α, β]`. -/
theorem eTwoVariation_restrictIcc_le (N : GeneralizedTwoNorm W) (k : B) {α β γ δ : ℝ}
    (hαγ : α ≤ γ) (hδβ : δ ≤ β) (g : Set.Icc α β → N.leftSlice k) :
    N.eTwoVariation k (restrictIcc hαγ hδβ g) ≤ N.eTwoVariation k g := by
  refine iSup_le fun P ↦ ?_
  have hγδ : γ ≤ δ := P.hab
  have hγ : γ ∈ Set.Icc α δ := ⟨hαγ, hγδ⟩
  have hδ : δ ∈ Set.Icc α β := ⟨hαγ.trans hγδ, hδβ⟩
  let Q₁ : IntervalSubdivision α δ := appendSubdivision (singleSubdivision hαγ) P
  let Q : IntervalSubdivision α β := appendSubdivision Q₁ (singleSubdivision hδβ)
  have hQ :
      N.partitionTwoVariation k g Q =
        N.partitionTwoVariation k (restrictIcc le_rfl (hγδ.trans hδβ) g) (singleSubdivision hαγ) +
          N.partitionTwoVariation k (restrictIcc hαγ hδβ g) P +
          N.partitionTwoVariation k (restrictIcc (hαγ.trans hγδ) le_rfl g)
            (singleSubdivision hδβ) := by
    have hstep1 := N.partitionTwoVariation_appendSubdivision k hδ g Q₁ (singleSubdivision hδβ)
    have hstep2 := N.partitionTwoVariation_appendSubdivision k hγ (restrictIcc le_rfl hδ.2 g)
      (singleSubdivision hαγ) P
    rw [hstep1, hstep2]; rfl
  have hnn1 := N.partitionTwoVariation_nonneg k (restrictIcc le_rfl (hγδ.trans hδβ) g)
    (singleSubdivision hαγ)
  have hnn2 := N.partitionTwoVariation_nonneg k (restrictIcc (hαγ.trans hγδ) le_rfl g)
    (singleSubdivision hδβ)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (le_iSup (fun R ↦ ENNReal.ofReal (N.partitionTwoVariation k g R)) Q)

/-- Restriction of a mapping with bounded generalized `2`-variation on `[α, β]` to `[γ, δ]`
(`α ≤ γ`, `δ ≤ β`) also has bounded generalized `2`-variation. -/
theorem HasBoundedTwoVariation.restrictIcc {N : GeneralizedTwoNorm W} {k : B} {α β γ δ : ℝ}
    (hαγ : α ≤ γ) (hδβ : δ ≤ β) {g : Set.Icc α β → N.leftSlice k}
    (hg : N.HasBoundedTwoVariation k g) :
    N.HasBoundedTwoVariation k (Papers.arxiv_2504_19068.restrictIcc hαγ hδβ g) := by
  rw [hasBoundedTwoVariation_iff_eTwoVariation_lt_top]
  exact lt_of_le_of_lt (N.eTwoVariation_restrictIcc_le k hαγ hδβ g) hg.eTwoVariation_lt_top

/-- Exact interval additivity of extended `2`-variation across `r ∈ Set.Icc α β`. -/
theorem eTwoVariation_restrict_add_eq (N : GeneralizedTwoNorm W) (k : B) {α β r : ℝ}
    (hr : r ∈ Set.Icc α β) (g : Set.Icc α β → N.leftSlice k) :
    N.eTwoVariation k (restrictIcc le_rfl hr.2 g) +
        N.eTwoVariation k (restrictIcc hr.1 le_rfl g) =
      N.eTwoVariation k g := by
  apply le_antisymm
  · have : Nonempty (IntervalSubdivision α r) := ⟨singleSubdivision hr.1⟩
    have : Nonempty (IntervalSubdivision r β) := ⟨singleSubdivision hr.2⟩
    refine ENNReal.iSup_add_iSup_le fun P₁ P₂ ↦ ?_
    rw [← ENNReal.ofReal_add (N.partitionTwoVariation_nonneg k _ P₁)
      (N.partitionTwoVariation_nonneg k _ P₂),
      ← N.partitionTwoVariation_appendSubdivision k hr g P₁ P₂]
    exact le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k g Q))
      (appendSubdivision P₁ P₂)
  · refine iSup_le fun P ↦ ?_
    let P₁ := clampLeftSubdivision P hr
    let P₂ := clampRightSubdivision P hr
    refine (ENNReal.ofReal_le_ofReal (N.partitionTwoVariation_le_clamp_add k hr g P)).trans ?_
    rw [ENNReal.ofReal_add (N.partitionTwoVariation_nonneg k _ P₁)
      (N.partitionTwoVariation_nonneg k _ P₂)]
    exact add_le_add
      (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k (restrictIcc le_rfl hr.2 g) Q))
        P₁)
      (le_iSup (fun Q ↦ ENNReal.ofReal (N.partitionTwoVariation k (restrictIcc hr.1 le_rfl g) Q))
        P₂)

/-- Exact interval additivity of real `2`-variation on $BV([\alpha, \beta], \mathbb{W}^k)$:
$V_\alpha^r(g, \mathbb{W}^k) + V_r^\beta(g, \mathbb{W}^k) = V_\alpha^\beta(g, \mathbb{W}^k)$ for
every `r ∈ Set.Icc α β`. -/
theorem twoVariation_restrict_add_eq (N : GeneralizedTwoNorm W) (k : B) {α β : ℝ}
    (g : N.BoundedTwoVariationFun k α β) {r : ℝ} (hr : r ∈ Set.Icc α β) :
    N.twoVariation k (restrictIcc le_rfl hr.2 g.1) +
        N.twoVariation k (restrictIcc hr.1 le_rfl g.1) =
      N.twoVariation k g.1 := by
  have hg₁ : N.HasBoundedTwoVariation k (restrictIcc le_rfl hr.2 g.1) :=
    g.2.restrictIcc le_rfl hr.2
  have hg₂ : N.HasBoundedTwoVariation k (restrictIcc hr.1 le_rfl g.1) :=
    g.2.restrictIcc hr.1 le_rfl
  rw [N.twoVariation_eq_toReal_eTwoVariation hg₁, N.twoVariation_eq_toReal_eTwoVariation hg₂,
    N.twoVariation_eq_toReal_eTwoVariation g.2,
    ← ENNReal.toReal_add hg₁.eTwoVariation_lt_top.ne hg₂.eTwoVariation_lt_top.ne,
    N.eTwoVariation_restrict_add_eq k hr g.1]

/-- Subinterval superadditivity $V_\alpha^r(g, \mathbb{W}^k) + V_r^\beta(g, \mathbb{W}^k) \le
V_\alpha^\beta(g, \mathbb{W}^k)$ for `g : N.BoundedTwoVariationFun k α β` and `r ∈ Set.Icc α β`. -/
theorem twoVariation_restrict_add_le (N : GeneralizedTwoNorm W) (k : B) {α β : ℝ}
    (g : N.BoundedTwoVariationFun k α β) {r : ℝ} (hr : r ∈ Set.Icc α β) :
    N.twoVariation k (restrictIcc le_rfl hr.2 g.1) +
        N.twoVariation k (restrictIcc hr.1 le_rfl g.1) ≤
      N.twoVariation k g.1 :=
  (N.twoVariation_restrict_add_eq k g hr).le

/-- The canonical **generalized symmetric two-norm** $\|\cdot, \cdot\|_{2G}$ on the space
$BV([a, b], \mathbb{W}^k)$ (`BoundedTwoVariationFun`) for `a ≤ b`, defined by
$\|f, h\|_{2G} = V_a^b(f, \mathbb{W}^k)\|h(a), k\| + V_a^b(h, \mathbb{W}^k)\|f(a), k\|$. -/
noncomputable def bvSymmetricTwoNorm (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : a ≤ b) :
    GeneralizedSymmetricTwoNorm
      (Set.univ : Set (N.BoundedTwoVariationFun k a b × N.BoundedTwoVariationFun k a b)) where
  symm_mem _ _ _ := trivial
  rightSlice _ := ⊤
  mem_rightSlice_iff _ _ := by simp
  toFun p :=
    N.twoVariation k p.1.1.1 * N.sliceNorm k (p.1.2.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) +
      N.twoVariation k p.1.2.1 * N.sliceNorm k (p.1.1.1 ⟨a, Set.left_mem_Icc.mpr hab⟩)
  nonneg' p :=
    add_nonneg
      (mul_nonneg (N.twoVariation_nonneg k p.1.1.1) (N.sliceNorm_nonneg k _))
      (mul_nonneg (N.twoVariation_nonneg k p.1.2.1) (N.sliceNorm_nonneg k _))
  symm' _ _ _ := add_comm _ _
  smul_right' α f h _ := by
    change N.twoVariation k f.1 * N.sliceNorm k (α • h.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) +
        N.twoVariation k (α • h.1) * N.sliceNorm k (f.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) =
      ‖α‖ * (N.twoVariation k f.1 * N.sliceNorm k (h.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) +
        N.twoVariation k h.1 * N.sliceNorm k (f.1 ⟨a, Set.left_mem_Icc.mpr hab⟩))
    rw [N.sliceNorm_smul, N.twoVariation_smul]
    ring
  add_right_le' x y z _ _ := by
    let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
    change N.twoVariation k x.1 * N.sliceNorm k (y.1 a₀ + z.1 a₀) +
        N.twoVariation k (y.1 + z.1) * N.sliceNorm k (x.1 a₀) ≤
      (N.twoVariation k x.1 * N.sliceNorm k (y.1 a₀) +
          N.twoVariation k y.1 * N.sliceNorm k (x.1 a₀)) +
        (N.twoVariation k x.1 * N.sliceNorm k (z.1 a₀) +
          N.twoVariation k z.1 * N.sliceNorm k (x.1 a₀))
    have h1 := mul_le_mul_of_nonneg_left (N.sliceNorm_add_le k (y.1 a₀) (z.1 a₀))
      (N.twoVariation_nonneg k x.1)
    have h2 := mul_le_mul_of_nonneg_right (N.twoVariation_add_le y.2 z.2)
      (N.sliceNorm_nonneg k (x.1 a₀))
    linarith

/-- Right slices of `bvSymmetricTwoNorm` are all `⊤`. -/
@[simp, grind =]
theorem bvSymmetricTwoNorm_rightSlice (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : a ≤ b)
    (f : N.BoundedTwoVariationFun k a b) :
    (N.bvSymmetricTwoNorm k hab).rightSlice f = ⊤ := rfl

/-- Pointwise evaluation formula for `bvSymmetricTwoNorm`:
$\|f, h\|_{2G} = V_a^b(f, \mathbb{W}^k)\|h(a), k\| + V_a^b(h, \mathbb{W}^k)\|f(a), k\|$. -/
@[simp, grind =]
theorem bvSymmetricTwoNorm_eval (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : a ≤ b)
    (f h : N.BoundedTwoVariationFun k a b)
    (hm : (f, h) ∈
      (Set.univ : Set (N.BoundedTwoVariationFun k a b × N.BoundedTwoVariationFun k a b)) :=
      trivial) :
    (N.bvSymmetricTwoNorm k hab).eval f h hm =
      N.twoVariation k f.1 * N.sliceNorm k (h.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) +
        N.twoVariation k h.1 * N.sliceNorm k (f.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) := rfl

/-- Diagonal evaluation identity $\|f, f\|_{2G} = 2 V_a^b(f, \mathbb{W}^k) \|f(a), k\|$. -/
theorem bvSymmetricTwoNorm_self (N : GeneralizedTwoNorm W) (k : B) {a b : ℝ} (hab : a ≤ b)
    (f : N.BoundedTwoVariationFun k a b) :
    (N.bvSymmetricTwoNorm k hab).eval f f trivial =
      2 * N.twoVariation k f.1 * N.sliceNorm k (f.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) := by
  rw [bvSymmetricTwoNorm_eval]
  ring

end GeneralizedTwoNorm

end Papers.arxiv_2504_19068
