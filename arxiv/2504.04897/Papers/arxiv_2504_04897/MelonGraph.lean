module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import Papers.arxiv_2504_04897.SeriesParallel

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Melon Graphs and Structural Properties

This module formalizes $k$-melon graphs (parallel compositions of $k$ internally vertex-disjoint
paths between source $s$ and sink $t$), their connectivity, biconnectedness (`k ≥ 2`),
series-parallel decomposition, and parity partition into even and odd paths, following
T. Calamoneri, F. Corò, and G. Paesani (`arXiv:2504.04897`).

## Main definitions

* `Papers.arxiv_2504_04897.MelonVert`: canonical vertex type of a $k$-melon graph with path
  lengths `len : Fin k → ℕ`.
* `Papers.arxiv_2504_04897.melonGraph`: canonical `SimpleGraph (MelonVert len)`.
* `Papers.arxiv_2504_04897.IsSimpleMelonLengths`: validity of path lengths for a simple
  $k$-melon graph (all lengths `≥ 1`, at most one path of length `1`).
* `Papers.arxiv_2504_04897.IsKMelonGraph`: a general simple graph `(G, s, t)` is a $k$-melon
  graph if it is isomorphic to `melonGraph len` preserving `source ↦ s` and `sink ↦ t`.

## Main results

* `Papers.arxiv_2504_04897.melonGraph_connected`: every $k$-melon graph ($k \ge 1$) is
  connected.
* `Papers.arxiv_2504_04897.melonGraph_isBiconnected`: every $k$-melon graph ($k \ge 2$) is
  biconnected (`SimpleGraph.IsBiconnected`).
* `Papers.arxiv_2504_04897.melonGraph_isTwoTerminalSeriesParallel`: every $k$-melon graph
  ($k \ge 1$) is two-terminal series-parallel (`IsTwoTerminalSeriesParallel`).
-/

namespace Papers.arxiv_2504_04897

public section

open SimpleGraph Finset

section MelonDef

/-- Canonical vertex type of a `k`-melon graph with path lengths `len : Fin k → ℕ`.
`source` represents `s`, `sink` represents `t`, and `inner i j` represents the `(j + 1)`-th
vertex along the `i`-th path oriented from `sink` (`v_0 = t`) to `source` (`v_{len i} = s`). -/
inductive MelonVert {k : ℕ} (len : Fin k → ℕ) : Type
  | source : MelonVert len
  | sink : MelonVert len
  | inner (i : Fin k) (j : Fin (len i - 1)) : MelonVert len
  deriving DecidableEq

/-- Equivalence between `MelonVert len` and `Bool ⊕ Σ i : Fin k, Fin (len i - 1)`. -/
def melonVertEquiv {k : ℕ} (len : Fin k → ℕ) :
    MelonVert len ≃ Bool ⊕ (Σ i : Fin k, Fin (len i - 1)) where
  toFun
    | .source => Sum.inl true
    | .sink => Sum.inl false
    | .inner i j => Sum.inr ⟨i, j⟩
  invFun
    | Sum.inl true => .source
    | Sum.inl false => .sink
    | Sum.inr ⟨i, j⟩ => .inner i j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with (b | ⟨i, j⟩)
    · cases b <;> rfl
    · rfl

instance instFintypeMelonVert {k : ℕ} (len : Fin k → ℕ) : Fintype (MelonVert len) :=
  Fintype.ofEquiv _ (melonVertEquiv len).symm

/-- Number of vertices of a `k`-melon graph with lengths `len`. -/
theorem card_melonVert {k : ℕ} (len : Fin k → ℕ) :
    Fintype.card (MelonVert len) = 2 + ∑ i : Fin k, (len i - 1) := by
  rw [Fintype.card_congr (melonVertEquiv len), Fintype.card_sum, Fintype.card_bool,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- The `r`-th vertex along path `i` of length `len i`, with `r = 0` at `sink` (`t`) and
`r = len i` at `source` (`s`). -/
def pathVert {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (r : ℕ) (hr : r ≤ len i) : MelonVert len :=
  if _ : r = 0 then .sink
  else if _ : r = len i then .source
  else .inner i ⟨r - 1, by omega⟩

@[simp]
theorem pathVert_zero {k : ℕ} (len : Fin k → ℕ) (i : Fin k) :
    pathVert len i 0 (Nat.zero_le _) = .sink := by
  simp [pathVert]

@[simp]
theorem pathVert_last {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (hpos : 1 ≤ len i) :
    pathVert len i (len i) le_rfl = .source := by
  have hne : len i ≠ 0 := by omega
  simp [pathVert, hne]

/-- Characterization of `pathVert` at strictly interior indices `0 < r < len i`. -/
theorem pathVert_inner {k : ℕ} (len : Fin k → ℕ) (i : Fin k) {r : ℕ} (h0 : 0 < r)
    (hL : r < len i) :
    pathVert len i r (le_of_lt hL) = .inner i ⟨r - 1, by omega⟩ := by
  have hne0 : r ≠ 0 := by omega
  have hneL : r ≠ len i := by omega
  simp [pathVert, hne0, hneL]

/-- `pathVert len i` is injective on `0 ≤ r ≤ len i` whenever `1 ≤ len i`. -/
theorem pathVert_injective {k : ℕ} {len : Fin k → ℕ} {i : Fin k} (hpos : 1 ≤ len i)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ len i) (hr₂ : r₂ ≤ len i)
    (heq : pathVert len i r₁ hr₁ = pathVert len i r₂ hr₂) : r₁ = r₂ := by
  by_cases h1 : r₁ = 0
  · subst h1
    by_cases h2 : r₂ = 0
    · exact h2.symm
    · by_cases h2L : r₂ = len i
      · subst h2L; simp [pathVert, show len i ≠ 0 by omega] at heq
      · rw [pathVert_zero, pathVert_inner len i (by omega) (by omega)] at heq; cases heq
  · by_cases h1L : r₁ = len i
    · subst h1L
      by_cases h2 : r₂ = 0
      · subst h2; simp [pathVert, show len i ≠ 0 by omega] at heq
      · by_cases h2L : r₂ = len i
        · exact h2L.symm
        · rw [pathVert_last len i hpos, pathVert_inner len i (by omega) (by omega)] at heq
          cases heq
    · rw [pathVert_inner len i (by omega) (by omega)] at heq
      by_cases h2 : r₂ = 0
      · subst h2; rw [pathVert_zero] at heq; cases heq
      · by_cases h2L : r₂ = len i
        · subst h2L; rw [pathVert_last len i hpos] at heq; cases heq
        · rw [pathVert_inner len i (by omega) (by omega)] at heq
          have hj : (⟨r₁ - 1, by omega⟩ : Fin (len i - 1)) = ⟨r₂ - 1, by omega⟩ :=
            eq_of_heq (MelonVert.inner.inj heq).2
          have hval : r₁ - 1 = r₂ - 1 := congrArg Fin.val hj
          omega

/-- The canonical `k`-melon simple graph on `MelonVert len`. -/
def melonGraph {k : ℕ} (len : Fin k → ℕ) : SimpleGraph (MelonVert len) where
  Adj u v := ∃ (i : Fin k) (r : ℕ) (hr : r < len i),
    (u = pathVert len i r (by omega) ∧ v = pathVert len i (r + 1) (by omega)) ∨
    (u = pathVert len i (r + 1) (by omega) ∧ v = pathVert len i r (by omega))
  symm := ⟨fun _ _ h ↦ by
    obtain ⟨i, r, hr, h | h⟩ := h
    · exact ⟨i, r, hr, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, r, hr, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨i, r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := pathVert_injective (by omega : 1 ≤ len i) (by omega) (by omega) (h1.symm.trans h2)
      omega
    · have := pathVert_injective (by omega : 1 ≤ len i) (by omega) (by omega) (h2.symm.trans h1)
      omega⟩

/-- Path adjacency constructor along path `i` from step `r` to `r + 1`. -/
theorem melonGraph_adj_pathVert {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (r : ℕ)
    (hr : r < len i) :
    (melonGraph len).Adj (pathVert len i r (by omega)) (pathVert len i (r + 1) (by omega)) :=
  ⟨i, r, hr, Or.inl ⟨rfl, rfl⟩⟩

/-- Adjacency between `sink` and `source`: iff some path has length `1`. -/
theorem melonGraph_adj_sink_source {k : ℕ} (len : Fin k → ℕ) :
    (melonGraph len).Adj .sink .source ↔ ∃ i : Fin k, len i = 1 := by
  constructor
  · rintro ⟨i, r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hr0 : r = 0 := by
        by_contra hne
        rw [pathVert_inner len i (by omega) hr] at h1
        cases h1
      subst hr0
      by_cases hlen : len i = 1
      · exact ⟨i, hlen⟩
      · rw [pathVert_inner len i (by omega) (by omega)] at h2
        cases h2
    · have hr0 : r = 0 := by
        by_contra hne
        rw [pathVert_inner len i (by omega) hr] at h2
        cases h2
      subst hr0
      by_cases hlen : len i = 1
      · exact ⟨i, hlen⟩
      · rw [pathVert_inner len i (by omega) (by omega)] at h1
        cases h1
  · rintro ⟨i, hi⟩
    refine ⟨i, 0, by omega, Or.inl ⟨by simp, ?_⟩⟩
    simp [pathVert, hi]

/-- Adjacency between `sink` and an inner vertex `inner i j`: iff `j.1 = 0`. -/
theorem melonGraph_adj_sink_inner {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (j : Fin (len i - 1)) :
    (melonGraph len).Adj .sink (.inner i j) ↔ j.1 = 0 := by
  constructor
  · rintro ⟨i', r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hr0 : r = 0 := by
        by_contra hne
        rw [pathVert_inner len i' (by omega) hr] at h1
        cases h1
      subst hr0
      by_cases hlen : len i' = 1
      · have : pathVert len i' 1 (by omega) = .source := by simp [pathVert, hlen]
        rw [this] at h2; cases h2
      · rw [pathVert_inner len i' (by omega) (by omega)] at h2
        obtain ⟨rfl, hj⟩ := MelonVert.inner.inj h2
        exact (congrArg Fin.val (eq_of_heq hj))
    · by_cases hL : r + 1 = len i'
      · have hne : len i' ≠ 0 := by omega
        have : pathVert len i' (r + 1) (by omega) = .source := by simp [pathVert, hL, hne]
        rw [this] at h1; cases h1
      · rw [pathVert_inner len i' (by omega) (by omega)] at h1
        cases h1
  · intro hj
    refine ⟨i, 0, by omega, Or.inl ⟨by simp, ?_⟩⟩
    rw [pathVert_inner len i (by omega) (by omega)]
    exact congrArg (MelonVert.inner i) (Fin.ext hj)

/-- Adjacency between `source` and an inner vertex `inner i j`: iff `j.1 + 2 = len i`. -/
theorem melonGraph_adj_source_inner {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (j : Fin (len i - 1)) :
    (melonGraph len).Adj .source (.inner i j) ↔ j.1 + 2 = len i := by
  constructor
  · rintro ⟨i', r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · by_cases hr0 : r = 0
      · subst hr0; simp at h1
      · rw [pathVert_inner len i' (by omega) hr] at h1; cases h1
    · have hL : r + 1 = len i' := by
        by_contra hne
        rw [pathVert_inner len i' (by omega) (by omega)] at h1
        cases h1
      by_cases hr0 : r = 0
      · subst hr0; simp at h2
      · rw [pathVert_inner len i' (by omega) hr] at h2
        obtain ⟨rfl, hj⟩ := MelonVert.inner.inj h2
        have hv : j.1 = r - 1 := congrArg Fin.val (eq_of_heq hj)
        omega
  · intro hj
    refine ⟨i, len i - 1, by omega, Or.inr ⟨?_, ?_⟩⟩
    · have h1 : len i - 1 + 1 = len i := by omega
      simp [pathVert, h1, show len i ≠ 0 by omega]
    · rw [pathVert_inner len i (by omega) (by omega)]
      exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))

/-- Adjacency between two inner vertices: iff they lie on the same path at consecutive
positions. -/
theorem melonGraph_adj_inner_inner {k : ℕ} (len : Fin k → ℕ) (i₁ i₂ : Fin k)
    (j₁ : Fin (len i₁ - 1)) (j₂ : Fin (len i₂ - 1)) :
    (melonGraph len).Adj (.inner i₁ j₁) (.inner i₂ j₂) ↔
      i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by
  constructor
  · rintro ⟨i, r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hr0 : r ≠ 0 := by intro h; subst h; simp at h1
      have hL : r + 1 ≠ len i := by
        intro h
        have : pathVert len i (r + 1) (by omega) = .source := by
          simp [pathVert, h, show len i ≠ 0 by omega]
        rw [this] at h2; cases h2
      rw [pathVert_inner len i (by omega) hr] at h1
      rw [pathVert_inner len i (by omega) (by omega)] at h2
      obtain ⟨rfl, hj1⟩ := MelonVert.inner.inj h1
      obtain ⟨rfl, hj2⟩ := MelonVert.inner.inj h2
      have hv1 : j₁.1 = r - 1 := congrArg Fin.val (eq_of_heq hj1)
      have hv2 : j₂.1 = r := congrArg Fin.val (eq_of_heq hj2)
      exact ⟨rfl, Or.inl (by omega)⟩
    · have hr0 : r ≠ 0 := by intro h; subst h; simp at h2
      have hL : r + 1 ≠ len i := by
        intro h
        have : pathVert len i (r + 1) (by omega) = .source := by
          simp [pathVert, h, show len i ≠ 0 by omega]
        rw [this] at h1; cases h1
      rw [pathVert_inner len i (by omega) (by omega)] at h1
      rw [pathVert_inner len i (by omega) hr] at h2
      obtain ⟨rfl, hj1⟩ := MelonVert.inner.inj h1
      obtain ⟨rfl, hj2⟩ := MelonVert.inner.inj h2
      have hv1 : j₁.1 = r := congrArg Fin.val (eq_of_heq hj1)
      have hv2 : j₂.1 = r - 1 := congrArg Fin.val (eq_of_heq hj2)
      exact ⟨rfl, Or.inr (by omega)⟩
  · rintro ⟨rfl, h | h⟩
    · refine ⟨i₁, j₁.1 + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [pathVert_inner len i₁ (by omega) (by omega)]
        exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp))
      · rw [pathVert_inner len i₁ (by omega) (by omega)]
        exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
    · refine ⟨i₁, j₂.1 + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [pathVert_inner len i₁ (by omega) (by omega)]
        exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
      · rw [pathVert_inner len i₁ (by omega) (by omega)]
        exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp))

/-- Validity predicate for path lengths of a simple `k`-melon graph: every path has length at
least `1`, and at most one path has length `1` (so no parallel multi-edges collapse). -/
abbrev IsSimpleMelonLengths {k : ℕ} (len : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, 1 ≤ len i) ∧ ∀ i j : Fin k, len i = 1 → len j = 1 → i = j

/-- A two-terminal simple graph `(G, s, t)` is a *`k`-melon graph* if `k ≥ 1` and `(G, s, t)` is
isomorphic to `melonGraph len` (sending `source ↦ s` and `sink ↦ t`) for some valid simple melon
path-length vector `len : Fin k → ℕ`. -/
abbrev IsKMelonGraph {V : Type*} (G : SimpleGraph V) (s t : V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ (len : Fin k → ℕ), IsSimpleMelonLengths len ∧
    ∃ e : melonGraph len ≃g G, e .source = s ∧ e .sink = t

/-- A two-terminal simple graph `(G, s, t)` is a *melon graph* if it is a `k`-melon graph for
some `k ≥ 1`. -/
abbrev IsMelonGraph {V : Type*} (G : SimpleGraph V) (s t : V) : Prop :=
  ∃ k : ℕ, IsKMelonGraph G s t k

/-- The finset of even-length paths of a melon graph. -/
def evenPathSet {k : ℕ} (len : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ Even (len i)

/-- Membership characterization of `evenPathSet`. -/
@[simp]
theorem mem_evenPathSet {k : ℕ} {len : Fin k → ℕ} {i : Fin k} :
    i ∈ evenPathSet len ↔ Even (len i) := by
  simp [evenPathSet]

/-- The finset of odd-length paths of a melon graph. -/
def oddPathSet {k : ℕ} (len : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ Odd (len i)

/-- Membership characterization of `oddPathSet`. -/
@[simp]
theorem mem_oddPathSet {k : ℕ} {len : Fin k → ℕ} {i : Fin k} :
    i ∈ oddPathSet len ↔ Odd (len i) := by
  simp [oddPathSet]

/-- The sets of even-length and odd-length paths are disjoint. -/
theorem evenPathSet_disjoint_oddPathSet {k : ℕ} (len : Fin k → ℕ) :
    Disjoint (evenPathSet len) (oddPathSet len) := by
  rw [Finset.disjoint_left]
  intro i he ho
  rw [evenPathSet, Finset.mem_filter] at he
  rw [oddPathSet, Finset.mem_filter] at ho
  exact Nat.not_even_iff_odd.mpr ho.2 he.2

/-- The sets of even-length and odd-length paths partition `Fin k`. -/
theorem evenPathSet_union_oddPathSet {k : ℕ} (len : Fin k → ℕ) :
    evenPathSet len ∪ oddPathSet len = Finset.univ := by
  ext i
  simp only [evenPathSet, oddPathSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  exact Nat.even_or_odd (len i)

/-- The cardinalities of even-length and odd-length paths sum to `k`. -/
theorem card_evenPathSet_add_oddPathSet {k : ℕ} (len : Fin k → ℕ) :
    (evenPathSet len).card + (oddPathSet len).card = k := by
  rw [← Finset.card_union_of_disjoint (evenPathSet_disjoint_oddPathSet len),
    evenPathSet_union_oddPathSet, Finset.card_univ, Fintype.card_fin]

/-- A melon graph is *even* if every path has even length (`oddPathSet = ∅`). -/
abbrev IsEvenMelonLengths {k : ℕ} (len : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, Even (len i)

/-- A melon graph is *odd* if every path has odd length (`evenPathSet = ∅`). -/
abbrev IsOddMelonLengths {k : ℕ} (len : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, Odd (len i)

/-- A melon graph is *mixed* if it has at least one even path and at least one odd path. -/
abbrev IsMixedMelonLengths {k : ℕ} (len : Fin k → ℕ) : Prop :=
  (evenPathSet len).Nonempty ∧ (oddPathSet len).Nonempty

end MelonDef

section ConnectivityAndSeriesParallel

/-- Along path `i`, every vertex `pathVert len i r hr` is reachable from `sink` (`r = 0`) using
only vertices on path `i` with index `≤ r`. -/
private lemma reachable_sink_pathVert {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (r : ℕ)
    (hr : r ≤ len i) :
    (melonGraph len).Reachable .sink (pathVert len i r hr) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hadj := melonGraph_adj_pathVert len i r (by omega)
    exact hprev.trans hadj.reachable

/-- Every `k`-melon graph (`k ≥ 1`, all path lengths `≥ 1`) is connected. -/
theorem melonGraph_connected {k : ℕ} (hk : 1 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) : (melonGraph len).Connected := by
  refine Connected.mk (fun a b ↦ ?_) (nonempty := ⟨.sink⟩)
  have hreach (v : MelonVert len) : (melonGraph len).Reachable .sink v := by
    cases v with
    | sink => exact Reachable.refl _
    | source =>
      let i0 : Fin k := ⟨0, by omega⟩
      have h := reachable_sink_pathVert len i0 (len i0) le_rfl
      rwa [pathVert_last len i0 (hpos i0)] at h
    | inner i j =>
      have h := reachable_sink_pathVert len i (j.1 + 1) (by omega)
      rwa [pathVert_inner len i (by omega) (by omega)] at h
  exact (hreach a).symm.trans (hreach b)

/-- Reachability along path `i` from `pathVert len i a _` to `pathVert len i b _` inside an induced
subgraph avoiding a forbidden vertex `v`. -/
private lemma reachable_induce_segment {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (v : MelonVert len)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ len i)
    (havoid : ∀ r (hr : r ≤ len i), a ≤ r → r ≤ b → pathVert len i r hr ≠ v) :
    ((melonGraph len).induce {v}ᶜ).Reachable
      ⟨pathVert len i a (by omega), havoid a (by omega) le_rfl hab⟩
      ⟨pathVert len i b hb, havoid b hb hab le_rfl⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Reachable.refl _
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have h1 := ih hlt (by omega) (fun r hr h1 h2 ↦ havoid r hr h1 (by omega))
      have hadj : ((melonGraph len).induce {v}ᶜ).Adj
          ⟨pathVert len i b (by omega), havoid b (by omega) hlt (by omega)⟩
          ⟨pathVert len i (b + 1) hb, havoid (b + 1) hb hab le_rfl⟩ :=
        melonGraph_adj_pathVert len i b (by omega)
      exact h1.trans hadj.reachable
    · have ha : a = b + 1 := by omega
      subst ha
      exact Reachable.refl _

/-- Every `k`-melon graph with `k ≥ 2` is biconnected (`SimpleGraph.IsBiconnected`). -/
theorem melonGraph_isBiconnected {k : ℕ} (hk : 2 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) : (melonGraph len).IsBiconnected := by
  have hconn : (melonGraph len).Connected := melonGraph_connected (by omega) hpos
  refine ⟨hconn, fun v hv ↦ ?_⟩
  rw [hconn.isCutVertex_iff_not_preconnected] at hv
  apply hv
  let H := (melonGraph len).induce ({v}ᶜ : Set (MelonVert len))
  cases v with
  | source =>
    have hsink_mem : MelonVert.sink (len := len) ∈ ({MelonVert.source}ᶜ : Set _) :=
      fun h ↦ by cases h
    have hreach : ∀ x : ({MelonVert.source}ᶜ : Set (MelonVert len)),
        H.Reachable ⟨.sink, hsink_mem⟩ x := by
      rintro ⟨x, hx⟩
      cases x with
      | source => exact (hx rfl).elim
      | sink => exact Reachable.refl _
      | inner i j =>
        have hseg := reachable_induce_segment len i .source (a := 0) (b := j.1 + 1)
          (Nat.zero_le _) (by omega) (fun r hr _ hrb heq ↦ by
            have hlast := pathVert_last len i (hpos i)
            have := pathVert_injective (hpos i) hr le_rfl (heq.trans hlast.symm)
            omega)
        convert hseg using 1
        · exact Subtype.ext (pathVert_zero len i).symm
        · apply Eq.symm; apply Subtype.ext; dsimp
          rw [pathVert_inner len i (by omega) (by omega)]
          exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
    intro a b
    exact (hreach a).symm.trans (hreach b)
  | sink =>
    have hsrc_mem : MelonVert.source (len := len) ∈ ({MelonVert.sink}ᶜ : Set _) :=
      fun h ↦ by cases h
    have hreach : ∀ x : ({MelonVert.sink}ᶜ : Set (MelonVert len)),
        H.Reachable x ⟨.source, hsrc_mem⟩ := by
      rintro ⟨x, hx⟩
      cases x with
      | sink => exact (hx rfl).elim
      | source => exact Reachable.refl _
      | inner i j =>
        have hseg := reachable_induce_segment len i .sink (a := j.1 + 1) (b := len i)
          (by omega) le_rfl (fun r hr hra _ heq ↦ by
            have := pathVert_injective (hpos i) hr (Nat.zero_le _)
              (heq.trans (pathVert_zero len i).symm)
            omega)
        convert hseg using 1
        · apply Eq.symm; apply Subtype.ext; dsimp
          rw [pathVert_inner len i (by omega) (by omega)]
          exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
        · exact Subtype.ext (pathVert_last len i (hpos i)).symm
    intro a b
    exact (hreach a).trans (hreach b).symm
  | inner i₀ j₀ =>
    have hsink_mem : MelonVert.sink (len := len) ∈ ({MelonVert.inner i₀ j₀}ᶜ : Set _) :=
      fun h ↦ by cases h
    have hsrc_mem : MelonVert.source (len := len) ∈ ({MelonVert.inner i₀ j₀}ᶜ : Set _) :=
      fun h ↦ by cases h
    let i₁ : Fin k := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi₁_ne : i₁ ≠ i₀ := by
      intro heq
      dsimp [i₁] at heq
      split_ifs at heq with h0
      · have hv := congrArg Fin.val heq; simp at hv; omega
      · have hv := congrArg Fin.val heq; simp at hv; exact h0 hv.symm
    have hst : H.Reachable ⟨.sink, hsink_mem⟩ ⟨.source, hsrc_mem⟩ := by
      have hseg := reachable_induce_segment len i₁ (.inner i₀ j₀) (a := 0) (b := len i₁)
        (Nat.zero_le _) le_rfl (fun r hr _ _ heq ↦ by
          by_cases hr0 : r = 0
          · subst hr0; simp at heq
          · by_cases hrL : r = len i₁
            · subst hrL; rw [pathVert_last len i₁ (hpos i₁)] at heq; cases heq
            · rw [pathVert_inner len i₁ (by omega) (by omega)] at heq
              exact hi₁_ne (MelonVert.inner.inj heq).1)
      convert hseg using 1
      · exact Subtype.ext (pathVert_zero len i₁).symm
      · exact Subtype.ext (pathVert_last len i₁ (hpos i₁)).symm
    have hreach : ∀ x : ({MelonVert.inner i₀ j₀}ᶜ : Set (MelonVert len)),
        H.Reachable ⟨.sink, hsink_mem⟩ x := by
      rintro ⟨x, hx⟩
      cases x with
      | sink => exact Reachable.refl _
      | source => exact hst
      | inner i j =>
        by_cases hi : i = i₀
        · subst hi
          have hjne : j.1 ≠ j₀.1 := fun h ↦ hx (congrArg (MelonVert.inner i) (Fin.ext h))
          by_cases hlt : j.1 < j₀.1
          · have hseg := reachable_induce_segment len i (.inner i j₀) (a := 0) (b := j.1 + 1)
              (Nat.zero_le _) (by omega) (fun r hr _ hrb heq ↦ by
                by_cases hr0 : r = 0
                · subst hr0; simp at heq
                · rw [pathVert_inner len i (by omega) (by omega)] at heq
                  have hj_eq : (⟨r - 1, by omega⟩ : Fin (len i - 1)) = j₀ :=
                    eq_of_heq (MelonVert.inner.inj heq).2
                  have hv := congrArg Fin.val hj_eq
                  dsimp at hv; omega)
            convert hseg using 1
            · exact Subtype.ext (pathVert_zero len i).symm
            · apply Eq.symm; apply Subtype.ext; dsimp
              rw [pathVert_inner len i (by omega) (by omega)]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
          · have hseg := reachable_induce_segment len i (.inner i j₀) (a := j.1 + 1) (b := len i)
              (by omega) le_rfl (fun r hr hra _ heq ↦ by
                by_cases hrL : r = len i
                · subst hrL; rw [pathVert_last len i (hpos i)] at heq; cases heq
                · rw [pathVert_inner len i (by omega) (by omega)] at heq
                  have hj_eq : (⟨r - 1, by omega⟩ : Fin (len i - 1)) = j₀ :=
                    eq_of_heq (MelonVert.inner.inj heq).2
                  have hv := congrArg Fin.val hj_eq
                  dsimp at hv; omega)
            have hseg' : H.Reachable ⟨.inner i j, hx⟩ ⟨.source, hsrc_mem⟩ := by
              convert hseg using 1
              · apply Eq.symm; apply Subtype.ext; dsimp
                rw [pathVert_inner len i (by omega) (by omega)]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · exact Subtype.ext (pathVert_last len i (hpos i)).symm
            exact hst.trans hseg'.symm
        · have hseg := reachable_induce_segment len i (.inner i₀ j₀) (a := 0) (b := j.1 + 1)
            (Nat.zero_le _) (by omega) (fun r hr _ hrb heq ↦ by
              by_cases hr0 : r = 0
              · subst hr0; simp at heq
              · rw [pathVert_inner len i (by omega) (by omega)] at heq
                exact hi (MelonVert.inner.inj heq).1)
          convert hseg using 1
          · exact Subtype.ext (pathVert_zero len i).symm
          · apply Eq.symm; apply Subtype.ext; dsimp
            rw [pathVert_inner len i (by omega) (by omega)]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
    intro a b
    exact (hreach a).symm.trans (hreach b)

/-- A `1`-melon graph of length `ℓ ≥ 1` is isomorphic to `pathGraph (ℓ + 1)` with `sink ↦ 0` and
`source ↦ ℓ`. -/
def oneMelonIsoPathGraph (len : Fin 1 → ℕ) (hpos : 1 ≤ len 0) :
    melonGraph len ≃g pathGraph (len 0 + 1) where
  toEquiv :=
    { toFun
        | .sink => ⟨0, by omega⟩
        | .source => ⟨len 0, by omega⟩
        | .inner i j =>
          ⟨j.1 + 1, by
            have hi : i = 0 := Fin.ext (by omega)
            subst hi; omega⟩
      invFun r := pathVert len 0 r.1 (by omega)
      left_inv v := by
        cases v with
        | sink => simp
        | source => simp [hpos]
        | inner i j =>
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          dsimp
          rw [pathVert_inner len 0 (by omega) (by omega)]
          exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp))
      right_inv r := by
        by_cases h0 : r.1 = 0
        · apply Fin.ext; simp [pathVert, h0]
        · by_cases hL : r.1 = len 0
          · apply Fin.ext
            have hne : len 0 ≠ 0 := by omega
            simp [pathVert, hL, hne]
          · apply Fin.ext
            dsimp
            rw [pathVert_inner len 0 (by omega) (by omega)]
            dsimp; omega }
  map_rel_iff' := by
    intro a b
    cases a with
    | sink =>
      cases b with
      | sink => simp
      | source =>
        rw [melonGraph_adj_sink_source]
        simp only [Equiv.coe_fn_mk, pathGraph_adj, zero_add]
        constructor
        · rintro (h | h)
          · exact ⟨0, h.symm⟩
          · omega
        · rintro ⟨i, hi⟩
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; exact Or.inl hi.symm
      | inner i j =>
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        rw [melonGraph_adj_sink_inner]
        simp only [Equiv.coe_fn_mk, pathGraph_adj, zero_add]
        omega
    | source =>
      cases b with
      | sink =>
        rw [adj_comm (G := melonGraph len), melonGraph_adj_sink_source]
        simp only [Equiv.coe_fn_mk, pathGraph_adj, zero_add]
        constructor
        · rintro (h | h)
          · omega
          · exact ⟨0, h.symm⟩
        · rintro ⟨i, hi⟩
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; exact Or.inr hi.symm
      | source => simp
      | inner i j =>
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        rw [melonGraph_adj_source_inner]
        simp only [Equiv.coe_fn_mk, pathGraph_adj]
        omega
    | inner i₁ j₁ =>
      have hi1 : i₁ = 0 := Fin.ext (by omega)
      subst hi1
      cases b with
      | sink =>
        rw [adj_comm (G := melonGraph len), melonGraph_adj_sink_inner]
        simp only [Equiv.coe_fn_mk, pathGraph_adj, zero_add]
        omega
      | source =>
        rw [adj_comm (G := melonGraph len), melonGraph_adj_source_inner]
        simp only [Equiv.coe_fn_mk, pathGraph_adj]
        omega
      | inner i₂ j₂ =>
        have hi2 : i₂ = 0 := Fin.ext (by omega)
        subst hi2
        rw [melonGraph_adj_inner_inner]
        simp only [Equiv.coe_fn_mk, pathGraph_adj, true_and]
        omega

@[simp]
theorem oneMelonIsoPathGraph_sink (len : Fin 1 → ℕ) (hpos : 1 ≤ len 0) :
    oneMelonIsoPathGraph len hpos .sink = ⟨0, by omega⟩ := by rfl

@[simp]
theorem oneMelonIsoPathGraph_source (len : Fin 1 → ℕ) (hpos : 1 ≤ len 0) :
    oneMelonIsoPathGraph len hpos .source = ⟨len 0, by omega⟩ := by rfl

/-- Every `k`-melon graph (`k ≥ 1`, all lengths `≥ 1`) is two-terminal series-parallel between
`source` and `sink`. -/
theorem melonGraph_isTwoTerminalSeriesParallel {k : ℕ} (hk : 1 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) :
    IsTwoTerminalSeriesParallel (melonGraph len) .source .sink := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    have hpath := isTwoTerminalSeriesParallel_pathGraph (n := len 0 + 1) (by have := hpos 0; omega)
    have hsym := hpath.symm
    let hiso := oneMelonIsoPathGraph len (hpos 0)
    refine IsTwoTerminalSeriesParallel.iso hiso.symm ?_ ?_ hsym
    · apply hiso.injective
      rw [RelIso.apply_symm_apply, oneMelonIsoPathGraph_source]
      exact Fin.ext (by dsimp)
    · apply hiso.injective
      rw [RelIso.apply_symm_apply, oneMelonIsoPathGraph_sink]
  | succ m ih =>
    let len₁ : Fin (m + 1) → ℕ := fun i ↦ len i.castSucc
    let len₂ : Fin 1 → ℕ := fun _ ↦ len (Fin.last (m + 1))
    have h₁ : IsTwoTerminalSeriesParallel (melonGraph len₁) .source .sink :=
      ih (by omega) (fun i ↦ hpos i.castSucc)
    have h₂ : IsTwoTerminalSeriesParallel (melonGraph len₂) .source .sink := by
      have hpos2 : 1 ≤ len₂ 0 := hpos (Fin.last (m + 1))
      have hpath := isTwoTerminalSeriesParallel_pathGraph (n := len₂ 0 + 1) (by omega)
      let hiso := oneMelonIsoPathGraph len₂ hpos2
      refine IsTwoTerminalSeriesParallel.iso hiso.symm ?_ ?_ hpath.symm
      · apply hiso.injective
        rw [RelIso.apply_symm_apply, oneMelonIsoPathGraph_source]
        exact Fin.ext (by dsimp)
      · apply hiso.injective
        rw [RelIso.apply_symm_apply, oneMelonIsoPathGraph_sink]
    have hpar := IsTwoTerminalSeriesParallel.parallel h₁ h₂
    let f : MelonVert len₁ ⊕ {y : MelonVert len₂ // y ≠ .source ∧ y ≠ .sink} → MelonVert len
      | Sum.inl .source => .source
      | Sum.inl .sink => .sink
      | Sum.inl (.inner i j) => .inner i.castSucc j
      | Sum.inr ⟨.source, hne, _⟩ => (hne rfl).elim
      | Sum.inr ⟨.sink, _, hne⟩ => (hne rfl).elim
      | Sum.inr ⟨.inner _ j, _, _⟩ => .inner (Fin.last (m + 1)) j
    let g : MelonVert len → MelonVert len₁ ⊕ {y : MelonVert len₂ // y ≠ .source ∧ y ≠ .sink}
      | .source => Sum.inl .source
      | .sink => Sum.inl .sink
      | .inner i j =>
        if hi : i.1 < m + 1 then Sum.inl (.inner ⟨i.1, hi⟩ j)
        else Sum.inr ⟨.inner 0 (cast (by
          have : i = Fin.last (m + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [this]) j), ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
    let eqv : MelonVert len₁ ⊕ {y : MelonVert len₂ // y ≠ .source ∧ y ≠ .sink} ≃ MelonVert len :=
      { toFun := f
        invFun := g
        left_inv := by
          rintro (x | ⟨y, hy1, hy2⟩)
          · cases x with
            | source => rfl
            | sink => rfl
            | inner i j =>
              have hi : i.castSucc.1 < m + 1 := i.isLt
              simp only [f, g, hi, ↓reduceDIte]
              rfl
          · cases y with
            | source => exact (hy1 rfl).elim
            | sink => exact (hy2 rfl).elim
            | inner i j =>
              have hi0 : i = 0 := Fin.ext (by omega)
              subst hi0
              have hnot : ¬ (Fin.last (m + 1)).1 < m + 1 := by simp [Fin.val_last]
              simp only [f, g, hnot, ↓reduceDIte]
              rfl
        right_inv := by
          intro v
          cases v with
          | source => rfl
          | sink => rfl
          | inner i j =>
            by_cases hi : i.1 < m + 1
            · simp only [g, hi, ↓reduceDIte, f]
              rfl
            · have hlast : i = Fin.last (m + 1) := Fin.ext (by dsimp [Fin.last]; omega)
              subst hlast
              have hnot : ¬ (Fin.last (m + 1)).1 < m + 1 := by simp [Fin.val_last]
              simp only [g, hnot, ↓reduceDIte, f]
              rfl }
    have hmap : ∀ a b,
        (melonGraph len).Adj (f a) (f b) ↔
          (parallelCompose (melonGraph len₁) .source .sink (melonGraph len₂) .source .sink).Adj
            a b := by
      have hss : (melonGraph len).Adj .sink .source ↔
          (melonGraph len₁).Adj .sink .source ∨ (melonGraph len₂).Adj .sink .source := by
        rw [melonGraph_adj_sink_source, melonGraph_adj_sink_source, melonGraph_adj_sink_source]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlt : i.1 < m + 1
          · exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
          · have hlast : i = Fin.last (m + 1) := Fin.ext (by dsimp [Fin.last]; omega)
            subst hlast
            exact Or.inr ⟨0, hi⟩
        · rintro (⟨i, hi⟩ | ⟨_, hi⟩)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last (m + 1), hi⟩
      rintro (a | ⟨a, ha1, ha2⟩) (b | ⟨b, hb1, hb2⟩)
      · rw [parallelCompose_adj_inl_inl]
        cases a with
        | source =>
          cases b with
          | source => exact ⟨fun h ↦ (h.ne rfl).elim, fun h ↦ by
              rcases h with h | ⟨hne, _⟩
              · exact (h.ne rfl).elim
              · exact (hne rfl).elim⟩
          | sink =>
            dsimp only [f]
            rw [adj_comm (G := melonGraph len), adj_comm (G := melonGraph len₁)]
            constructor
            · intro h
              rcases hss.mp h with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨(fun h ↦ by cases h), Or.inl ⟨rfl, rfl⟩, h2.symm⟩
            · rintro (h1 | ⟨_, _, h2⟩)
              · exact hss.mpr (Or.inl h1)
              · exact hss.mpr (Or.inr h2.symm)
          | inner i j =>
            dsimp only [f]
            rw [melonGraph_adj_source_inner, melonGraph_adj_source_inner]
            refine ⟨Or.inl, fun h ↦ ?_⟩
            rcases h with h | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩, _⟩
            · exact h
            · cases h2
            · cases h1
        | sink =>
          cases b with
          | source =>
            dsimp only [f]
            constructor
            · intro h
              rcases hss.mp h with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨(fun h ↦ by cases h), Or.inr ⟨rfl, rfl⟩, h2.symm⟩
            · rintro (h1 | ⟨_, _, h2⟩)
              · exact hss.mpr (Or.inl h1)
              · exact hss.mpr (Or.inr h2.symm)
          | sink => exact ⟨fun h ↦ (h.ne rfl).elim, fun h ↦ by
              rcases h with h | ⟨hne, _⟩
              · exact (h.ne rfl).elim
              · exact (hne rfl).elim⟩
          | inner i j =>
            dsimp only [f]
            rw [melonGraph_adj_sink_inner, melonGraph_adj_sink_inner]
            refine ⟨Or.inl, fun h ↦ ?_⟩
            rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩, _⟩
            · exact h
            · cases h1
            · cases h2
        | inner i₁ j₁ =>
          cases b with
          | source =>
            dsimp only [f]
            rw [adj_comm, adj_comm (G := melonGraph len₁), melonGraph_adj_source_inner,
              melonGraph_adj_source_inner]
            refine ⟨Or.inl, fun h ↦ ?_⟩
            rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩, _⟩
            · exact h
            · cases h1
            · cases h1
          | sink =>
            dsimp only [f]
            rw [adj_comm, adj_comm (G := melonGraph len₁), melonGraph_adj_sink_inner,
              melonGraph_adj_sink_inner]
            refine ⟨Or.inl, fun h ↦ ?_⟩
            rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩, _⟩
            · exact h
            · cases h1
            · cases h1
          | inner i₂ j₂ =>
            dsimp only [f]
            rw [melonGraph_adj_inner_inner, melonGraph_adj_inner_inner, Fin.castSucc_inj]
            refine ⟨Or.inl, fun h ↦ ?_⟩
            rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩, _⟩
            · exact h
            · cases h1
            · cases h1
      · rw [parallelCompose_adj_inl_inr]
        cases b with
        | source => exact (hb1 rfl).elim
        | sink => exact (hb2 rfl).elim
        | inner ib jb =>
          have hib : ib = 0 := Fin.ext (by omega)
          subst hib
          cases a with
          | source =>
            dsimp only [f]
            rw [melonGraph_adj_source_inner, melonGraph_adj_source_inner]
            exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim (·.2) (fun h1 ↦ by cases h1.1)⟩
          | sink =>
            dsimp only [f]
            rw [melonGraph_adj_sink_inner, melonGraph_adj_sink_inner]
            exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ h.elim (fun h1 ↦ by cases h1.1) (·.2)⟩
          | inner ia ja =>
            dsimp only [f]
            rw [melonGraph_adj_inner_inner]
            have hne : ia.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last ia
            exact ⟨fun h ↦ (hne h.1).elim, fun h ↦ h.elim (fun h1 ↦ by cases h1.1)
              (fun h1 ↦ by cases h1.1)⟩
      · rw [parallelCompose_adj_inr_inl]
        cases a with
        | source => exact (ha1 rfl).elim
        | sink => exact (ha2 rfl).elim
        | inner ia ja =>
          have hia : ia = 0 := Fin.ext (by omega)
          subst hia
          cases b with
          | source =>
            dsimp only [f]
            rw [adj_comm, adj_comm (G := melonGraph len₂), melonGraph_adj_source_inner,
              melonGraph_adj_source_inner]
            exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim (·.2) (fun h1 ↦ by cases h1.1)⟩
          | sink =>
            dsimp only [f]
            rw [adj_comm (G := melonGraph len), melonGraph_adj_sink_inner,
              adj_comm (G := melonGraph len₂) (u := .inner 0 ja) (v := .sink),
              melonGraph_adj_sink_inner]
            exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ h.elim (fun h1 ↦ by cases h1.1) (·.2)⟩
          | inner ib jb =>
            dsimp only [f]
            rw [melonGraph_adj_inner_inner]
            have hne : Fin.last (m + 1) ≠ ib.castSucc := (Fin.castSucc_ne_last ib).symm
            exact ⟨fun h ↦ (hne h.1).elim, fun h ↦ h.elim (fun h1 ↦ by cases h1.1)
              (fun h1 ↦ by cases h1.1)⟩
      · rw [parallelCompose_adj_inr_inr]
        cases a with
        | source => exact (ha1 rfl).elim
        | sink => exact (ha2 rfl).elim
        | inner ia ja =>
          cases b with
          | source => exact (hb1 rfl).elim
          | sink => exact (hb2 rfl).elim
          | inner ib jb =>
            have hia : ia = 0 := Fin.ext (by omega)
            have hib : ib = 0 := Fin.ext (by omega)
            subst hia hib
            dsimp only [f]
            rw [melonGraph_adj_inner_inner, melonGraph_adj_inner_inner]
            simp
    let iso : parallelCompose (melonGraph len₁) .source .sink
        (melonGraph len₂) .source .sink ≃g melonGraph len :=
      { toEquiv := eqv, map_rel_iff' := @hmap }
    exact IsTwoTerminalSeriesParallel.iso iso rfl rfl hpar

/-- Every `k`-melon graph is a series-parallel graph (`IsSeriesParallel`). -/
theorem IsKMelonGraph.isSeriesParallel {V : Type} {G : SimpleGraph V} {s t : V} {k : ℕ}
    (h : IsKMelonGraph G s t k) : IsSeriesParallel G := by
  obtain ⟨hk, len, hlen, e, hs, ht⟩ := h
  exact (IsTwoTerminalSeriesParallel.iso e hs ht
    (melonGraph_isTwoTerminalSeriesParallel hk hlen.1)).isSeriesParallel

end ConnectivityAndSeriesParallel

end

end Papers.arxiv_2504_04897
