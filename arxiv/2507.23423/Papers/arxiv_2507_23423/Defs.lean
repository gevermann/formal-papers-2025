module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Satoru Iwata, Itsuki
   Nakagawa, "Biobjective optimization with M-convex functions", arXiv:2507.23423v2,
   https://arxiv.org/abs/2507.23423v2, DOI: https://doi.org/10.1007/s10107-026-02393-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DiscreteConvex
public import PaperLib.Optimization.Multiobjective.LexicographicCone

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Biobjective Optimization with M-Convex and M$^\natural$-Convex Functions

This module defines the paper-specific objects, partitions, transitions, transition costs,
supported Pareto optimality, and lexicographic category-count slices for Ellen H. Fukuda, Satoru
Iwata, and Itsuki Nakagawa, *"Biobjective optimization with M-convex functions"*
(`arXiv:2507.23423v2`), built directly on `DiscreteConvex` and `Multiobjective`:

- **Binary index partition and level slices**: `IsBinaryWeight`, `zeroIndexSet` ($E_0$),
  `oneIndexSet` ($E_1$), level slices `sliceSet` ($\mathcal{P}_i$ / $\mathcal{Q}_i$), slice
  optimal sets `optSliceSet` ($\mathcal{T}_i$ / $\mathcal{S}_i$), and slice-index bounds
  `IsSliceIndexBounds` ($\underline{k}, \bar{k}$).
- **Transitions and transition costs**: `transVec` ($\chi_v$ for $v \in E_0 \cup \{z\}$, modeled
  via `Option E`), `IsTransition` (Definition 3.1), `transCost` ($g(x; u, v)$), and
  `IsMinTransition` (Definition 3.2).
- **Supported biobjective efficiency**: `IsSupportedBiobjEfficient` (positive-weight scalarization
  minimality) and its implication of `Multiobjective.IsBiobjEfficient`.
- **Lexicographic category-count slices**: `lexCountVec` ($\eta(X) \in \mathbb{Z}^m$),
  `lexCylZero` ($\mathcal{L}_0$), `lexCylSlice` ($\mathcal{L}_k$), and interval box bounds
  `lexSliceLo` ($\lambda$) and `lexSliceHi` ($\xi$).

## Main declarations

- `Papers.arxiv_2507_23423.IsBinaryWeight`, `Papers.arxiv_2507_23423.zeroIndexSet`,
  `Papers.arxiv_2507_23423.oneIndexSet`, `Papers.arxiv_2507_23423.sliceSet`,
  `Papers.arxiv_2507_23423.optSliceSet`, `Papers.arxiv_2507_23423.IsSliceIndexBounds`.
- `Papers.arxiv_2507_23423.transVec`, `Papers.arxiv_2507_23423.IsTransition`,
  `Papers.arxiv_2507_23423.transCost`, `Papers.arxiv_2507_23423.IsMinTransition`,
  `Papers.arxiv_2507_23423.exists_isMinTransition`.
- `Papers.arxiv_2507_23423.IsSupportedBiobjEfficient`,
  `Papers.arxiv_2507_23423.IsSupportedBiobjEfficient.isBiobjEfficient`.
- `Papers.arxiv_2507_23423.lexCountVec`, `Papers.arxiv_2507_23423.lexCylZero`,
  `Papers.arxiv_2507_23423.lexCylSlice`, `Papers.arxiv_2507_23423.lexSliceLo`,
  `Papers.arxiv_2507_23423.lexSliceHi`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2507.23423v2`):

- Section 2: binary weights, supported Pareto optimality.
- Section 3 (Equation (3.1), Definition 3.1, Definition 3.2):
  $E_0, E_1$, $\mathcal{P}_i$, $\mathcal{T}_i$, $\underline{k}, \bar{k}$, transitions, and
  minimum transitions.
- Section 5: ordinal count vector $\eta(X)$, $\mathcal{L}_0$,
  $\mathcal{L}_k$, and box bounds $(\lambda, \xi)$.
-/

public section

namespace Papers.arxiv_2507_23423

open DiscreteConvex Multiobjective

/-! ### Binary index partition and level slices -/

section BinaryPartition

variable {E : Type*}

/-- A weight vector `b : E → ℤ` is binary if every coordinate equals `0` or `1`. -/
def IsBinaryWeight (b : E → ℤ) : Prop :=
  ∀ e : E, b e = 0 ∨ b e = 1

/-- Definitional equality for `IsBinaryWeight`. -/
theorem isBinaryWeight_def (b : E → ℤ) :
    IsBinaryWeight b ↔ ∀ e : E, b e = 0 ∨ b e = 1 := by
  rfl

/-- Characterization of `IsBinaryWeight b`. -/
@[simp, grind =]
theorem isBinaryWeight_iff {b : E → ℤ} :
    IsBinaryWeight b ↔ ∀ e : E, b e = 0 ∨ b e = 1 := by
  rfl

/-- Every coordinate of a binary weight vector lies in `{0, 1}`. -/
theorem IsBinaryWeight.eq_zero_or_one {b : E → ℤ} (hb : IsBinaryWeight b) (e : E) :
    b e = 0 ∨ b e = 1 :=
  hb e

/-- Every coordinate of a binary weight vector is nonnegative. -/
theorem IsBinaryWeight.nonneg {b : E → ℤ} (hb : IsBinaryWeight b) (e : E) : 0 ≤ b e := by
  rcases hb e with h | h <;> omega

/-- Every coordinate of a binary weight vector is at most `1`. -/
theorem IsBinaryWeight.le_one {b : E → ℤ} (hb : IsBinaryWeight b) (e : E) : b e ≤ 1 := by
  rcases hb e with h | h <;> omega

/-- For a binary weight vector, `b e ≠ 1` is equivalent to `b e = 0`. -/
theorem IsBinaryWeight.ne_one_iff_eq_zero {b : E → ℤ} (hb : IsBinaryWeight b) (e : E) :
    b e ≠ 1 ↔ b e = 0 := by
  rcases hb e with h | h <;> omega

/-- For a binary weight vector, `b e ≠ 0` is equivalent to `b e = 1`. -/
theorem IsBinaryWeight.ne_zero_iff_eq_one {b : E → ℤ} (hb : IsBinaryWeight b) (e : E) :
    b e ≠ 0 ↔ b e = 1 := by
  rcases hb e with h | h <;> omega

/-- The zero-weight index set `E₀ := {e ∈ E | b(e) = 0}`. -/
def zeroIndexSet (b : E → ℤ) : Set E := {e | b e = 0}

/-- Definitional equality for `zeroIndexSet`. -/
theorem zeroIndexSet_def (b : E → ℤ) : zeroIndexSet b = {e | b e = 0} := by
  rfl

/-- Membership characterization for `zeroIndexSet b`. -/
@[simp, grind =]
theorem mem_zeroIndexSet_iff {b : E → ℤ} {e : E} : e ∈ zeroIndexSet b ↔ b e = 0 := by
  rfl

/-- The unit-weight index set `E₁ := {e ∈ E | b(e) = 1}`. -/
def oneIndexSet (b : E → ℤ) : Set E := {e | b e = 1}

/-- Definitional equality for `oneIndexSet`. -/
theorem oneIndexSet_def (b : E → ℤ) : oneIndexSet b = {e | b e = 1} := by
  rfl

/-- Membership characterization for `oneIndexSet b`. -/
@[simp, grind =]
theorem mem_oneIndexSet_iff {b : E → ℤ} {e : E} : e ∈ oneIndexSet b ↔ b e = 1 := by
  rfl

/-- The sets `zeroIndexSet b` and `oneIndexSet b` are disjoint. -/
theorem disjoint_zeroIndexSet_oneIndexSet (b : E → ℤ) :
    Disjoint (zeroIndexSet b) (oneIndexSet b) := by
  rw [Set.disjoint_left]
  intro e h0 h1
  rw [mem_zeroIndexSet_iff] at h0
  rw [mem_oneIndexSet_iff] at h1
  omega

/-- The `i`-th level slice `𝒫_i := {x ∈ effDom g | intDot b x = i}`. -/
def sliceSet [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) : Set (E → ℤ) :=
  {x ∈ effDom g | intDot b x = i}

/-- Definitional equality for `sliceSet`. -/
theorem sliceSet_def [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) :
    sliceSet g b i = {x ∈ effDom g | intDot b x = i} := by
  rfl

/-- Membership characterization for `sliceSet g b i`. -/
@[simp, grind =]
theorem mem_sliceSet_iff [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {i : ℤ} {x : E → ℤ} :
    x ∈ sliceSet g b i ↔ x ∈ effDom g ∧ intDot b x = i := by
  rfl

/-- Every element of `sliceSet g b i` lies in `effDom g`. -/
theorem sliceSet_subset_effDom [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) :
    sliceSet g b i ⊆ effDom g :=
  fun _ hx ↦ hx.1

/-- Distinct slices `sliceSet g b i` and `sliceSet g b j` are disjoint. -/
theorem sliceSet_pairwiseDisjoint [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) :
    Pairwise (Function.onFun Disjoint (sliceSet g b)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.2.symm.trans hxj.2)

/-- Subtracting `singleVec u` with `u ∈ oneIndexSet b` lowers the slice level by `1`. -/
theorem mem_sliceSet_sub_singleVec_of_mem_oneIndexSet [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {k : ℤ} {x : E → ℤ} {u : E}
    (hx : x ∈ sliceSet g b k) (hu : u ∈ oneIndexSet b)
    (hdom : x - singleVec u ∈ effDom g) :
    x - singleVec u ∈ sliceSet g b (k - 1) := by
  refine ⟨hdom, ?_⟩
  rw [intDot_sub_right, intDot_singleVec, hx.2, hu]

/-- Adding `singleVec u` with `u ∈ oneIndexSet b` raises the slice level by `1`. -/
theorem mem_sliceSet_add_singleVec_of_mem_oneIndexSet [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {k : ℤ} {x : E → ℤ} {u : E}
    (hx : x ∈ sliceSet g b (k - 1)) (hu : u ∈ oneIndexSet b)
    (hdom : x + singleVec u ∈ effDom g) :
    x + singleVec u ∈ sliceSet g b k := by
  refine ⟨hdom, ?_⟩
  rw [intDot_add_right, intDot_singleVec, hx.2, hu]
  ring

/-- Swapping `u ∈ oneIndexSet b` out and `v ∈ zeroIndexSet b` in lowers the slice level by `1`. -/
theorem mem_sliceSet_sub_add_of_zero_one [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {k : ℤ} {x : E → ℤ} {u v : E}
    (hx : x ∈ sliceSet g b k) (hu : u ∈ oneIndexSet b) (hv : v ∈ zeroIndexSet b)
    (hdom : x - singleVec u + singleVec v ∈ effDom g) :
    x - singleVec u + singleVec v ∈ sliceSet g b (k - 1) := by
  refine ⟨hdom, ?_⟩
  rw [intDot_add_right, intDot_sub_right, intDot_singleVec, intDot_singleVec, hx.2, hu, hv]
  ring

/-- Swapping `u ∈ oneIndexSet b` in and `v ∈ zeroIndexSet b` out raises the slice level by `1`. -/
theorem mem_sliceSet_add_sub_of_zero_one [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {k : ℤ} {y : E → ℤ} {u v : E}
    (hy : y ∈ sliceSet g b (k - 1)) (hu : u ∈ oneIndexSet b) (hv : v ∈ zeroIndexSet b)
    (hdom : y + singleVec u - singleVec v ∈ effDom g) :
    y + singleVec u - singleVec v ∈ sliceSet g b k := by
  refine ⟨hdom, ?_⟩
  rw [intDot_sub_right, intDot_add_right, intDot_singleVec, intDot_singleVec, hy.2, hu, hv]
  ring

/-- Swapping `u ∈ oneIndexSet b` and `v ∈ oneIndexSet b` preserves the slice level `k`. -/
theorem mem_sliceSet_sub_add_of_one_one [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {k : ℤ} {x : E → ℤ} {u v : E}
    (hx : x ∈ sliceSet g b k) (hu : u ∈ oneIndexSet b) (hv : v ∈ oneIndexSet b)
    (hdom : x - singleVec u + singleVec v ∈ effDom g) :
    x - singleVec u + singleVec v ∈ sliceSet g b k := by
  refine ⟨hdom, ?_⟩
  rw [intDot_add_right, intDot_sub_right, intDot_singleVec, intDot_singleVec, hx.2, hu, hv]
  ring

/-- The optimal solution set `𝒯_i := {x ∈ sliceSet g b i | ∀ y ∈ sliceSet g b i, g x ≤ g y}`
on the `i`-th slice. -/
def optSliceSet [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) : Set (E → ℤ) :=
  {x ∈ sliceSet g b i | ∀ y ∈ sliceSet g b i, g x ≤ g y}

/-- Definitional equality for `optSliceSet`. -/
theorem optSliceSet_def [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) :
    optSliceSet g b i = {x ∈ sliceSet g b i | ∀ y ∈ sliceSet g b i, g x ≤ g y} := by
  rfl

/-- Membership characterization for `optSliceSet g b i`. -/
@[simp, grind =]
theorem mem_optSliceSet_iff [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {i : ℤ}
    {x : E → ℤ} :
    x ∈ optSliceSet g b i ↔ x ∈ sliceSet g b i ∧ ∀ y ∈ sliceSet g b i, g x ≤ g y := by
  rfl

/-- Every element of `optSliceSet g b i` lies in `sliceSet g b i`. -/
theorem optSliceSet_subset_sliceSet [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) :
    optSliceSet g b i ⊆ sliceSet g b i :=
  fun _ hx ↦ hx.1

/-- Every element of `optSliceSet g b i` lies in `effDom g`. -/
theorem optSliceSet_subset_effDom [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (i : ℤ) :
    optSliceSet g b i ⊆ effDom g :=
  fun _ hx ↦ hx.1.1

/-- Any two points in `optSliceSet g b i` have equal objective values. -/
theorem optSliceSet_eq_val [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {i : ℤ}
    {x y : E → ℤ} (hx : x ∈ optSliceSet g b i) (hy : y ∈ optSliceSet g b i) :
    g x = g y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Any point `x ∈ sliceSet g b i` with `g x ≤ g y` for some `y ∈ optSliceSet g b i` belongs
to `optSliceSet g b i`. -/
theorem mem_optSliceSet_of_mem_sliceSet_of_le [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {i : ℤ} {x y : E → ℤ} (hy : y ∈ optSliceSet g b i) (hx : x ∈ sliceSet g b i)
    (hle : g x ≤ g y) :
    x ∈ optSliceSet g b i :=
  ⟨hx, fun z hz ↦ hle.trans (hy.2 z hz)⟩

/-- `IsSliceIndexBounds g b kUnder kOver` states that `kUnder` and `kOver` are the minimum and
maximum slice indices `k` for which `optSliceSet g b k` is nonempty. -/
def IsSliceIndexBounds [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (kUnder kOver : ℤ) : Prop :=
  (optSliceSet g b kUnder).Nonempty ∧ (optSliceSet g b kOver).Nonempty ∧
    ∀ k : ℤ, (optSliceSet g b k).Nonempty → kUnder ≤ k ∧ k ≤ kOver

/-- Definitional equality for `IsSliceIndexBounds`. -/
theorem isSliceIndexBounds_def [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (kUnder kOver : ℤ) :
    IsSliceIndexBounds g b kUnder kOver ↔
      (optSliceSet g b kUnder).Nonempty ∧ (optSliceSet g b kOver).Nonempty ∧
        ∀ k : ℤ, (optSliceSet g b k).Nonempty → kUnder ≤ k ∧ k ≤ kOver := by
  rfl

/-- Characterization of `IsSliceIndexBounds g b kUnder kOver`. -/
@[simp, grind =]
theorem isSliceIndexBounds_iff [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {kUnder kOver : ℤ} :
    IsSliceIndexBounds g b kUnder kOver ↔
      (optSliceSet g b kUnder).Nonempty ∧ (optSliceSet g b kOver).Nonempty ∧
        ∀ k : ℤ, (optSliceSet g b k).Nonempty → kUnder ≤ k ∧ k ≤ kOver := by
  rfl

/-- When `effDom g` is nonempty and finite, every nonempty slice attains its minimum and the
minimum and maximum nonempty slice indices `kUnder` and `kOver` exist. -/
theorem exists_isSliceIndexBounds_of_finite [Fintype E] {g : (E → ℤ) → WithTop ℝ} (b : E → ℤ)
    (hne : (effDom g).Nonempty) (hfin : (effDom g).Finite) :
    (∀ k : ℤ, (sliceSet g b k).Nonempty → (optSliceSet g b k).Nonempty) ∧
      ∃ kUnder kOver : ℤ, IsSliceIndexBounds g b kUnder kOver := by
  have hatt : ∀ k : ℤ, (sliceSet g b k).Nonempty → (optSliceSet g b k).Nonempty := by
    intro k hk
    have hkfin : (sliceSet g b k).Finite := hfin.subset (sliceSet_subset_effDom g b k)
    obtain ⟨x, hx, hmin⟩ := hkfin.exists_minimalFor g (sliceSet g b k) hk
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    by_contra hnot
    have hlt : g y < g x := lt_of_not_ge hnot
    exact not_le_of_gt hlt (hmin hy hlt.le)
  refine ⟨hatt, ?_⟩
  let S : Finset ℤ := hfin.toFinset.image (intDot b)
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨intDot b x₀, Finset.mem_image.mpr ⟨x₀, hfin.mem_toFinset.mpr hx₀, rfl⟩⟩
  let kUnder := S.min' hSne
  let kOver := S.max' hSne
  have hkUnder_mem : kUnder ∈ S := Finset.min'_mem S hSne
  have hkOver_mem : kOver ∈ S := Finset.max'_mem S hSne
  obtain ⟨xUnder, hxUnder_fin, hxUnder_eq⟩ := Finset.mem_image.mp hkUnder_mem
  obtain ⟨xOver, hxOver_fin, hxOver_eq⟩ := Finset.mem_image.mp hkOver_mem
  refine ⟨kUnder, kOver,
    hatt kUnder ⟨xUnder, hfin.mem_toFinset.mp hxUnder_fin, hxUnder_eq⟩,
    hatt kOver ⟨xOver, hfin.mem_toFinset.mp hxOver_fin, hxOver_eq⟩,
    fun k ⟨x, hx, _⟩ ↦ ?_⟩
  have hkS : k ∈ S := Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx.1, hx.2⟩
  exact ⟨Finset.min'_le S k hkS, Finset.le_max' S k hkS⟩

end BinaryPartition

/-! ### Transitions and transition costs -/

section Transitions

variable {E : Type*}

/-- The step vector `χ_v` associated with `v : Option E`: `0` when `v = none` (representing the
dummy symbol `z`), and `singleVec e` when `v = some e`. -/
def transVec [DecidableEq E] (v : Option E) : E → ℤ :=
  Option.elim v 0 singleVec

/-- Definitional equality for `transVec`. -/
theorem transVec_def [DecidableEq E] (v : Option E) :
    transVec v = Option.elim v 0 singleVec := by
  rfl

/-- Evaluating `transVec` at `none` (dummy symbol `z`) yields `0`. -/
@[simp]
theorem transVec_none [DecidableEq E] : transVec (none : Option E) = 0 := by
  rfl

/-- Evaluating `transVec` at `some e` yields `singleVec e`. -/
@[simp]
theorem transVec_some [DecidableEq E] (e : E) : transVec (some e) = singleVec e := by
  rfl

/-- Inner product of `b` with `transVec v`. -/
theorem intDot_transVec [Fintype E] [DecidableEq E] (b : E → ℤ) (v : Option E) :
    intDot b (transVec v) = Option.elim v 0 b := by
  cases v with
  | none => rw [transVec_none, intDot_zero_right]; rfl
  | some e => rw [transVec_some, intDot_singleVec]; rfl

/-- Definition 3.1: `(u, v)` with `u : E` and `v : Option E` (modeling `E₀ ∪ {z}`) is a
*transition* with respect to `x` if `u ∈ oneIndexSet b`, `v` is either `none` or `some e` with
`e ∈ zeroIndexSet b`, and `x - singleVec u + transVec v ∈ effDom g`. -/
def IsTransition [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x : E → ℤ)
    (u : E) (v : Option E) : Prop :=
  u ∈ oneIndexSet b ∧ (∀ e : E, v = some e → e ∈ zeroIndexSet b) ∧
    x - singleVec u + transVec v ∈ effDom g

/-- Definitional equality for `IsTransition`. -/
theorem isTransition_def [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x : E → ℤ)
    (u : E) (v : Option E) :
    IsTransition g b x u v ↔
      u ∈ oneIndexSet b ∧ (∀ e : E, v = some e → e ∈ zeroIndexSet b) ∧
        x - singleVec u + transVec v ∈ effDom g := by
  rfl

/-- Characterization of `IsTransition g b x u v`. -/
@[simp, grind =]
theorem isTransition_iff [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x : E → ℤ}
    {u : E} {v : Option E} :
    IsTransition g b x u v ↔
      u ∈ oneIndexSet b ∧ (∀ e : E, v = some e → e ∈ zeroIndexSet b) ∧
        x - singleVec u + transVec v ∈ effDom g := by
  rfl

/-- If `(u, v)` is a transition from `x`, then `u ∈ oneIndexSet b`. -/
theorem IsTransition.mem_oneIndexSet [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x : E → ℤ} {u : E} {v : Option E} (h : IsTransition g b x u v) :
    u ∈ oneIndexSet b :=
  h.1

/-- If `(u, some e)` is a transition from `x`, then `e ∈ zeroIndexSet b`. -/
theorem IsTransition.mem_zeroIndexSet [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x : E → ℤ} {u e : E} (h : IsTransition g b x u (some e)) :
    e ∈ zeroIndexSet b :=
  h.2.1 e rfl

/-- If `(u, v)` is a transition from `x`, then `x - singleVec u + transVec v ∈ effDom g`. -/
theorem IsTransition.mem_effDom [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x : E → ℤ} {u : E} {v : Option E} (h : IsTransition g b x u v) :
    x - singleVec u + transVec v ∈ effDom g :=
  h.2.2

/-- If `(u, some e)` is a transition from `x`, then `u ≠ e`. -/
theorem IsTransition.ne_of_some [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x : E → ℤ} {u e : E} (h : IsTransition g b x u (some e)) :
    u ≠ e := by
  intro heq
  subst heq
  have h1 : b u = 1 := h.mem_oneIndexSet
  have h0 : b u = 0 := h.mem_zeroIndexSet
  omega

/-- Applying a transition `(u, v)` from `x ∈ sliceSet g b k` lands in `sliceSet g b (k - 1)`. -/
theorem IsTransition.mem_sliceSet [Fintype E] [DecidableEq E] {g : (E → ℤ) → WithTop ℝ}
    {b : E → ℤ} {k : ℤ} {x : E → ℤ} {u : E} {v : Option E}
    (hx : x ∈ sliceSet g b k) (ht : IsTransition g b x u v) :
    x - singleVec u + transVec v ∈ sliceSet g b (k - 1) := by
  cases v with
  | none =>
    simpa only [transVec_none, add_zero] using
      mem_sliceSet_sub_singleVec_of_mem_oneIndexSet hx ht.mem_oneIndexSet
        (by simpa only [transVec_none, add_zero] using ht.mem_effDom)
  | some e =>
    simpa only [transVec_some] using
      mem_sliceSet_sub_add_of_zero_one hx ht.mem_oneIndexSet ht.mem_zeroIndexSet
        (by simpa only [transVec_some] using ht.mem_effDom)

/-- Definition 3.2 (cost): the transition cost `g(x; u, v) := g(x - χ_u + χ_v) - g(x)` in `ℝ`,
extracted via `WithTop.untopD 0`. -/
noncomputable def transCost [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (x : E → ℤ)
    (u : E) (v : Option E) : ℝ :=
  (g (x - singleVec u + transVec v)).untopD 0 - (g x).untopD 0

/-- Definitional equality for `transCost`. -/
theorem transCost_def [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (x : E → ℤ)
    (u : E) (v : Option E) :
    transCost g x u v = (g (x - singleVec u + transVec v)).untopD 0 - (g x).untopD 0 := by
  rfl

/-- When `x ∈ effDom g` and `y = x - singleVec u + transVec v ∈ effDom g`, adding `g x` to
`(transCost g x u v : WithTop ℝ)` recovers `g y`. -/
theorem coe_transCost_add [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {x : E → ℤ}
    {u : E} {v : Option E} (hx : x ∈ effDom g)
    (hy : x - singleVec u + transVec v ∈ effDom g) :
    ((transCost g x u v : ℝ) : WithTop ℝ) + g x = g (x - singleVec u + transVec v) := by
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  simp only [transCost_def, hrx, hry, WithTop.untopD_coe, ← WithTop.coe_add]
  congr 1
  ring

/-- Comparing transition costs from `x ∈ effDom g` to two points in `effDom g` is equivalent to
comparing the values of `g` at the two target points. -/
theorem transCost_le_transCost_iff [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {x : E → ℤ}
    {u₁ u₂ : E} {v₁ v₂ : Option E} (hx : x ∈ effDom g)
    (hy₁ : x - singleVec u₁ + transVec v₁ ∈ effDom g)
    (hy₂ : x - singleVec u₂ + transVec v₂ ∈ effDom g) :
    transCost g x u₁ v₁ ≤ transCost g x u₂ v₂ ↔
      g (x - singleVec u₁ + transVec v₁) ≤ g (x - singleVec u₂ + transVec v₂) := by
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx
  obtain ⟨r₁, hr₁⟩ := exists_coe_of_mem_effDom hy₁
  obtain ⟨r₂, hr₂⟩ := exists_coe_of_mem_effDom hy₂
  simp only [transCost_def, hrx, hr₁, hr₂, WithTop.untopD_coe, WithTop.coe_le_coe]
  constructor <;> intro h <;> linarith

/-- Strict positivity of `transCost g x u v` for points in `effDom g` is equivalent to
`g x < g (x - singleVec u + transVec v)`. -/
theorem transCost_pos_iff [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {x : E → ℤ}
    {u : E} {v : Option E} (hx : x ∈ effDom g)
    (hy : x - singleVec u + transVec v ∈ effDom g) :
    0 < transCost g x u v ↔ g x < g (x - singleVec u + transVec v) := by
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  simp only [transCost_def, hrx, hry, WithTop.untopD_coe, WithTop.coe_lt_coe]
  constructor <;> intro h <;> linarith

/-- Vanishing of `transCost g x u v` for points in `effDom g` is equivalent to
`g (x - singleVec u + transVec v) = g x`. -/
theorem transCost_eq_zero_iff [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {x : E → ℤ}
    {u : E} {v : Option E} (hx : x ∈ effDom g)
    (hy : x - singleVec u + transVec v ∈ effDom g) :
    transCost g x u v = 0 ↔ g (x - singleVec u + transVec v) = g x := by
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  simp only [transCost_def, hrx, hry, WithTop.untopD_coe, WithTop.coe_inj]
  constructor <;> intro h <;> linarith

/-- Definition 3.2 (minimum transition): `(u, v)` is a *minimum transition* with respect to `x`
if it is a transition from `x` and `transCost g x u v ≤ transCost g x u' v'` for every transition
`(u', v')` from `x`. -/
def IsMinTransition [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x : E → ℤ)
    (u : E) (v : Option E) : Prop :=
  IsTransition g b x u v ∧
    ∀ u' : E, ∀ v' : Option E, IsTransition g b x u' v' → transCost g x u v ≤ transCost g x u' v'

/-- Definitional equality for `IsMinTransition`. -/
theorem isMinTransition_def [DecidableEq E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x : E → ℤ)
    (u : E) (v : Option E) :
    IsMinTransition g b x u v ↔
      IsTransition g b x u v ∧
        ∀ u' : E, ∀ v' : Option E, IsTransition g b x u' v' →
          transCost g x u v ≤ transCost g x u' v' := by
  rfl

/-- Characterization of `IsMinTransition g b x u v`. -/
@[simp, grind =]
theorem isMinTransition_iff [DecidableEq E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x : E → ℤ}
    {u : E} {v : Option E} :
    IsMinTransition g b x u v ↔
      IsTransition g b x u v ∧
        ∀ u' : E, ∀ v' : Option E, IsTransition g b x u' v' →
          transCost g x u v ≤ transCost g x u' v' := by
  rfl

/-- On a finite ground set `E`, whenever at least one transition from `x` exists, there exists a
minimum transition from `x`. -/
theorem exists_isMinTransition [Finite E] [DecidableEq E] (g : (E → ℤ) → WithTop ℝ)
    (b : E → ℤ) (x : E → ℤ) (hex : ∃ u : E, ∃ v : Option E, IsTransition g b x u v) :
    ∃ u : E, ∃ v : Option E, IsMinTransition g b x u v := by
  classical
  cases nonempty_fintype E
  let T : Finset (E × Option E) :=
    Finset.univ.filter (fun p : E × Option E ↦ IsTransition g b x p.1 p.2)
  have hTne : T.Nonempty := by
    obtain ⟨u, v, huv⟩ := hex
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  obtain ⟨⟨u, v⟩, huvT, hmin⟩ :=
    Finset.exists_min_image T (fun p : E × Option E ↦ transCost g x p.1 p.2) hTne
  refine ⟨u, v, (Finset.mem_filter.mp huvT).2, fun u' v' huv' ↦ ?_⟩
  exact hmin (u', v') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩)

end Transitions

/-! ### Supported biobjective efficiency -/

section SupportedPareto

variable {E : Type*}

/-- A feasible point `xStar ∈ effDom g` is *supported Pareto optimal* for the biobjective problem
`min (g(x), ⟨b, x⟩)` if there exist strictly positive weights `w₁, w₂ > 0` such that `xStar`
minimizes the weighted sum `w₁ * g(x) + w₂ * ⟨b, x⟩` over all `x ∈ effDom g`. -/
def IsSupportedBiobjEfficient [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (xStar : E → ℤ) : Prop :=
  xStar ∈ effDom g ∧
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧
      ∀ y ∈ effDom g,
        w₁ * (g xStar).untopD 0 + w₂ * (intDot b xStar : ℝ) ≤
          w₁ * (g y).untopD 0 + w₂ * (intDot b y : ℝ)

/-- Definitional equality for `IsSupportedBiobjEfficient`. -/
theorem isSupportedBiobjEfficient_def [Fintype E] (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (xStar : E → ℤ) :
    IsSupportedBiobjEfficient g b xStar ↔
      xStar ∈ effDom g ∧
        ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧
          ∀ y ∈ effDom g,
            w₁ * (g xStar).untopD 0 + w₂ * (intDot b xStar : ℝ) ≤
              w₁ * (g y).untopD 0 + w₂ * (intDot b y : ℝ) := by
  rfl

/-- Characterization of `IsSupportedBiobjEfficient g b xStar`. -/
@[simp, grind =]
theorem isSupportedBiobjEfficient_iff [Fintype E] {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {xStar : E → ℤ} :
    IsSupportedBiobjEfficient g b xStar ↔
      xStar ∈ effDom g ∧
        ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧
          ∀ y ∈ effDom g,
            w₁ * (g xStar).untopD 0 + w₂ * (intDot b xStar : ℝ) ≤
              w₁ * (g y).untopD 0 + w₂ * (intDot b y : ℝ) := by
  rfl

/-- Every supported Pareto optimal point is Pareto optimal (`IsBiobjEfficient`). -/
theorem IsSupportedBiobjEfficient.isBiobjEfficient [Fintype E] {g : (E → ℤ) → WithTop ℝ}
    {b : E → ℤ} {xStar : E → ℤ} (h : IsSupportedBiobjEfficient g b xStar) :
    IsBiobjEfficient (effDom g) g (fun x ↦ intDot b x) xStar := by
  obtain ⟨hxStar, w₁, w₂, hw₁, hw₂, hmin⟩ := h
  refine ⟨hxStar, fun y hy hg hb ↦ ?_⟩
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hxStar
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  have hle_real : ry ≤ rx := by
    rw [hry, hrx, WithTop.coe_le_coe] at hg
    exact hg
  have hmin' := hmin y hy
  simp only [hrx, hry, WithTop.untopD_coe] at hmin'
  have hb_real : (intDot b y : ℝ) ≤ (intDot b xStar : ℝ) := Int.cast_le.mpr hb
  have h1 : w₁ * ry ≤ w₁ * rx := mul_le_mul_of_nonneg_left hle_real hw₁.le
  have h2 : w₂ * (intDot b y : ℝ) ≤ w₂ * (intDot b xStar : ℝ) :=
    mul_le_mul_of_nonneg_left hb_real hw₂.le
  have heq1 : w₁ * ry = w₁ * rx := by linarith
  have heq2 : w₂ * (intDot b y : ℝ) = w₂ * (intDot b xStar : ℝ) := by linarith
  have hreq : ry = rx := mul_left_cancel₀ hw₁.ne' heq1
  have hbeq : (intDot b y : ℝ) = (intDot b xStar : ℝ) := mul_left_cancel₀ hw₂.ne' heq2
  exact ⟨by rw [hry, hrx, hreq], Int.cast_inj.mp hbeq⟩

end SupportedPareto

/-! ### Lexicographic category-count slices -/

section LexSlices

variable {α : Type*} {m : ℕ}

/-- The ordinal category-count vector `η(X) ∈ ℤ^m` defined by `η(X)_i = |E_i ∩ X|`. -/
def lexCountVec (cat : α → Fin m) (X : Finset α) : Fin m → ℤ :=
  fun i ↦ ((X.filter (fun e ↦ cat e = i)).card : ℤ)

/-- Definitional equality for `lexCountVec`. -/
theorem lexCountVec_def (cat : α → Fin m) (X : Finset α) :
    lexCountVec cat X = fun i ↦ ((X.filter (fun e ↦ cat e = i)).card : ℤ) := by
  rfl

/-- Evaluation of `lexCountVec cat X` at category `i`. -/
@[simp, grind =]
theorem lexCountVec_apply (cat : α → Fin m) (X : Finset α) (i : Fin m) :
    lexCountVec cat X i = ((X.filter (fun e ↦ cat e = i)).card : ℤ) := by
  rfl

/-- Every coordinate of `lexCountVec cat X` is nonnegative. -/
theorem lexCountVec_nonneg (cat : α → Fin m) (X : Finset α) (i : Fin m) :
    0 ≤ lexCountVec cat X i :=
  Nat.cast_nonneg _

/-- Every coordinate of `lexCountVec cat X` is at most `(X.card : ℤ)`. -/
theorem lexCountVec_le_card (cat : α → Fin m) (X : Finset α) (i : Fin m) :
    lexCountVec cat X i ≤ (X.card : ℤ) :=
  Int.ofNat_le.mpr (Finset.card_filter_le X _)

/-- For `X ⊆ E`, every coordinate of `lexCountVec cat X` is at most `(E.card : ℤ)`. -/
theorem lexCountVec_le_card_of_subset (cat : α → Fin m) {X E : Finset α}
    (hXE : X ⊆ E) (i : Fin m) :
    lexCountVec cat X i ≤ (E.card : ℤ) :=
  (lexCountVec_le_card cat X i).trans (Int.ofNat_le.mpr (Finset.card_le_card hXE))

/-- The equality slice `ℒ_0 := {X | η(X) = μ}`. -/
def lexCylZero (cat : α → Fin m) (μ : Fin m → ℤ) : Set (Finset α) :=
  {X | lexCountVec cat X = μ}

/-- Definitional equality for `lexCylZero`. -/
theorem lexCylZero_def (cat : α → Fin m) (μ : Fin m → ℤ) :
    lexCylZero cat μ = {X | lexCountVec cat X = μ} := by
  rfl

/-- Membership characterization for `lexCylZero cat μ`. -/
@[simp, grind =]
theorem mem_lexCylZero_iff {cat : α → Fin m} {μ : Fin m → ℤ} {X : Finset α} :
    X ∈ lexCylZero cat μ ↔ lexCountVec cat X = μ := by
  rfl

/-- The `k`-th strict lexicographic slice `ℒ_k := {X | η(X) ∈ lexCylinderLt μ k}`. -/
def lexCylSlice (cat : α → Fin m) (μ : Fin m → ℤ) (k : Fin m) :
    Set (Finset α) :=
  {X | lexCountVec cat X ∈ lexCylinderLt μ k}

/-- Definitional equality for `lexCylSlice`. -/
theorem lexCylSlice_def (cat : α → Fin m) (μ : Fin m → ℤ) (k : Fin m) :
    lexCylSlice cat μ k = {X | lexCountVec cat X ∈ lexCylinderLt μ k} := by
  rfl

/-- Membership characterization for `lexCylSlice cat μ k`. -/
@[simp, grind =]
theorem mem_lexCylSlice_iff {cat : α → Fin m} {μ : Fin m → ℤ} {k : Fin m}
    {X : Finset α} :
    X ∈ lexCylSlice cat μ k ↔ lexCountVec cat X ∈ lexCylinderLt μ k := by
  rfl

/-- Lower box bound `λ^{(k)}` for the `k`-th strict lexicographic slice: `μ_i` for `i < k`, and
`0` for `i ≥ k`. -/
def lexSliceLo (μ : Fin m → ℤ) (k i : Fin m) : ℤ :=
  if i < k then μ i else 0

/-- Definitional equality for `lexSliceLo`. -/
theorem lexSliceLo_def (μ : Fin m → ℤ) (k i : Fin m) :
    lexSliceLo μ k i = if i < k then μ i else 0 := by
  rfl

/-- Upper box bound `ξ^{(k)}` for the `k`-th strict lexicographic slice: `μ_i` for `i < k`,
`μ_k - 1` for `i = k`, and `n` for `i > k`. -/
def lexSliceHi (n : ℤ) (μ : Fin m → ℤ) (k i : Fin m) : ℤ :=
  if i < k then μ i else if i = k then μ k - 1 else n

/-- Definitional equality for `lexSliceHi`. -/
theorem lexSliceHi_def (n : ℤ) (μ : Fin m → ℤ) (k i : Fin m) :
    lexSliceHi n μ k i = if i < k then μ i else if i = k then μ k - 1 else n := by
  rfl

end LexSlices

end Papers.arxiv_2507_23423
