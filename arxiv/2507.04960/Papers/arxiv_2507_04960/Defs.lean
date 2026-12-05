module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, and Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960v1, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 Marthe Bonamy, Cyril Gavoille, Timothé Picavet, and Alexandra Wesolek,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Distributed Minimum Dominating Set in Locally Nice Graphs

This module formalizes Section 2 (`sec:prelim`) and Fact 1 (`fact:dom`) of Bonamy, Gavoille,
Picavet, and Wesolek (`arXiv:2507.04960`):

- Radius-`r` balls (`closedBall`, `closedBallSet`), closed/open neighborhoods, and weak diameter
  (`HasWeakDiamLe`) using Mathlib's `SimpleGraph.edist` so disconnected graphs are handled without
  totalized-distance artifacts.
- Set domination (`Dominates`, bridged to `CslibFrontier`'s `SimpleGraph.IsDominatingSet`),
  partial minimum dominating set size (`mds`), total minimum dominating set size (`mdsGraph`),
  and Fact 1 (`fact_dom`, `main.tex:435-437`).
- Isomorphism-invariant graph classes (`GraphClass`), hereditary classes (`IsHereditary`),
  `T`-locally-`C` classes (`IsLocallyIn`), and `T`-error sets (`errorSet`).
- Graph powers (`graphPower`), `k`-colorable `δ`-bounded colorings (`IsColorableBounded`),
  `d`-dimensional control functions (`IsControlFunction`), Gromov asymptotic dimension
  (`HasAsdimLe`), Proposition `prop:asdim_def` (`prop_asdim_def`, `main.tex:311-313`), and the
  path-graph example (`isControlFunction_pathClass`, `main.tex:317`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph

/-! ### 1. Balls, Neighborhoods, and Weak Diameter -/

section BallsAndDiameter

variable {V : Type*} (G : SimpleGraph V)

/-- The closed radius-`r` ball `N^r[v]` centered at `v` in `G`, defined via `SimpleGraph.edist`
so unreachable vertices (at `edist = ⊤`) are excluded. -/
def closedBall (r : ℕ) (v : V) : Set V :=
  {u : V | G.edist v u ≤ (r : ℕ∞)}

/-- The closed radius-`r` neighborhood `N^r[S] = ⋃ v ∈ S, N^r[v]` of a vertex set `S`. -/
def closedBallSet (r : ℕ) (S : Set V) : Set V :=
  ⋃ v ∈ S, closedBall G r v

/-- The closed `1`-neighborhood `N[v] = N^1[v]` of a vertex `v` in `G`. -/
def closedNbhd (v : V) : Set V :=
  closedBall G 1 v

/-- `closedNbhd G v` equals `closedBall G 1 v`. -/
theorem closedNbhd_eq (v : V) : closedNbhd G v = closedBall G 1 v := by
  rfl

/-- The closed `1`-neighborhood `N[S] = N^1[S]` of a vertex set `S` in `G`. -/
def closedNbhdSet (S : Set V) : Set V :=
  closedBallSet G 1 S

/-- `closedNbhdSet G S` equals `closedBallSet G 1 S`. -/
theorem closedNbhdSet_eq (S : Set V) : closedNbhdSet G S = closedBallSet G 1 S := by
  rfl

/-- The open neighborhood `N(v) = N[v] \ {v}` of a vertex `v` in `G`. -/
def openNbhd (v : V) : Set V :=
  G.neighborSet v

/-- A vertex subset `S` has weak diameter at most `δ` in `G` if every pair of vertices in `S` lies
at extended distance at most `δ` in `G`. -/
def HasWeakDiamLe (S : Set V) (δ : ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≤ (δ : ℕ∞)

/-- Characterization of `HasWeakDiamLe`. -/
theorem hasWeakDiamLe_iff {S : Set V} {δ : ℕ} :
    HasWeakDiamLe G S δ ↔ ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≤ (δ : ℕ∞) := by
  rfl

variable {G}

/-- Membership in `closedBall G r v`. -/
theorem mem_closedBall_iff {r : ℕ} {v u : V} :
    u ∈ closedBall G r v ↔ G.edist v u ≤ (r : ℕ∞) :=
  Iff.rfl

/-- Membership in `closedBallSet G r S`. -/
theorem mem_closedBallSet_iff {r : ℕ} {S : Set V} {u : V} :
    u ∈ closedBallSet G r S ↔ ∃ v ∈ S, G.edist v u ≤ (r : ℕ∞) := by
  simp only [closedBallSet, Set.mem_iUnion, exists_prop, mem_closedBall_iff]

/-- Symmetry of membership in closed balls. -/
theorem mem_closedBall_comm {r : ℕ} {u v : V} :
    u ∈ closedBall G r v ↔ v ∈ closedBall G r u := by
  simp only [mem_closedBall_iff, edist_comm]

/-- Every vertex belongs to its own closed ball of any radius. -/
@[simp]
theorem self_mem_closedBall (G : SimpleGraph V) (r : ℕ) (v : V) :
    v ∈ closedBall G r v := by
  simp [mem_closedBall_iff]

/-- The radius-`0` closed ball around `v` is `{v}`. -/
@[simp]
theorem closedBall_zero (G : SimpleGraph V) (v : V) :
    closedBall G 0 v = {v} := by
  ext u
  simp only [mem_closedBall_iff, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Set.mem_singleton_iff]
  exact eq_comm

/-- The radius-`0` closed ball of a set `S` is `S`. -/
@[simp]
theorem closedBallSet_zero (G : SimpleGraph V) (S : Set V) :
    closedBallSet G 0 S = S := by
  ext u
  simp only [mem_closedBallSet_iff, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    exists_eq_right]

/-- Membership in `closedNbhd G v` is equality or adjacency. -/
theorem mem_closedNbhd_iff {v u : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp only [closedNbhd, mem_closedBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, or_comm,
    eq_comm]

/-- Membership in `closedNbhdSet G S`. -/
theorem mem_closedNbhdSet_iff {S : Set V} {u : V} :
    u ∈ closedNbhdSet G S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp only [closedNbhdSet, mem_closedBallSet_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq]
  constructor
  · rintro ⟨v, hv, hadj | rfl⟩
    · exact Or.inr ⟨v, hv, hadj⟩
    · exact Or.inl hv
  · rintro (hu | ⟨v, hv, hadj⟩)
    · exact ⟨u, hu, Or.inr rfl⟩
    · exact ⟨v, hv, Or.inl hadj⟩

/-- Closed balls are monotone in the radius. -/
@[gcongr]
theorem closedBall_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (v : V) :
    closedBall G r₁ v ⊆ closedBall G r₂ v := fun _ hu =>
  le_trans (mem_closedBall_iff.mp hu) (Nat.cast_le.mpr h)

/-- Closed ball neighborhoods are monotone in both radius and base set. -/
@[gcongr]
theorem closedBallSet_mono {r₁ r₂ : ℕ} {S₁ S₂ : Set V} (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) :
    closedBallSet G r₁ S₁ ⊆ closedBallSet G r₂ S₂ := by
  intro u hu
  obtain ⟨v, hv, hvu⟩ := mem_closedBallSet_iff.mp hu
  exact mem_closedBallSet_iff.mpr ⟨v, hS hv, le_trans hvu (Nat.cast_le.mpr hr)⟩

/-- Every set is contained in its radius-`r` closed ball neighborhood. -/
theorem subset_closedBallSet (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    S ⊆ closedBallSet G r S := fun v hv =>
  mem_closedBallSet_iff.mpr ⟨v, hv, by simp⟩

/-- Triangle inequality for iterated closed ball neighborhoods. -/
theorem closedBallSet_closedBallSet_subset (G : SimpleGraph V) (r₁ r₂ : ℕ) (S : Set V) :
    closedBallSet G r₁ (closedBallSet G r₂ S) ⊆ closedBallSet G (r₁ + r₂) S := by
  intro u hu
  obtain ⟨w, hw, hwu⟩ := mem_closedBallSet_iff.mp hu
  obtain ⟨v, hv, hvw⟩ := mem_closedBallSet_iff.mp hw
  refine mem_closedBallSet_iff.mpr ⟨v, hv, ?_⟩
  calc
    G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
    _ ≤ (r₂ : ℕ∞) + (r₁ : ℕ∞) := add_le_add hvw hwu
    _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by rw [Nat.cast_add, add_comm]

/-- If `w ∈ closedBall G r₁ v` and `u ∈ closedBall G r₂ w`, then `u ∈ closedBall G (r₁ + r₂) v`. -/
theorem mem_closedBall_add {r₁ r₂ : ℕ} {v w u : V}
    (hvw : w ∈ closedBall G r₁ v) (hwu : u ∈ closedBall G r₂ w) :
    u ∈ closedBall G (r₁ + r₂) v := by
  rw [mem_closedBall_iff] at hvw hwu ⊢
  calc
    G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
    _ ≤ (r₁ : ℕ∞) + (r₂ : ℕ∞) := add_le_add hvw hwu
    _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by rw [Nat.cast_add]

/-- Every vertex on a walk of length `≤ r` starting at `v` lies in `closedBall G r v`. -/
theorem mem_closedBall_of_mem_support {v u w : V} {p : G.Walk v u}
    (hw : w ∈ p.support) : w ∈ closedBall G p.length v := by
  classical
  rw [mem_closedBall_iff]
  calc
    G.edist v w ≤ ((p.takeUntil w hw).length : ℕ∞) := G.edist_le (p.takeUntil w hw)
    _ ≤ (p.length : ℕ∞) := Nat.cast_le.mpr (p.length_takeUntil_le_length hw)

/-- Any walk in `G` of length `≤ r` from `v` lifts to a walk in `G.induce s` whenever
`closedBall G r v ⊆ s`. -/
theorem edist_induce_eq_of_closedBall_subset {s : Set V} {r : ℕ} {v : V}
    (hs : closedBall G r v ⊆ s) {u : V} (hu : u ∈ closedBall G r v) :
    (G.induce s).edist ⟨v, hs (self_mem_closedBall G r v)⟩ ⟨u, hs hu⟩ = G.edist v u := by
  apply le_antisymm
  · have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hu
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ r := by
      have : (p.length : ℕ∞) ≤ (r : ℕ∞) := hp.symm ▸ hu
      exact Nat.cast_le.mp this
    have hsupp : ∀ w ∈ p.support, w ∈ s := fun w hw =>
      hs (closedBall_mono hplen v (mem_closedBall_of_mem_support hw))
    let q : (G.induce s).Walk ⟨v, hs (self_mem_closedBall G r v)⟩ ⟨u, hs hu⟩ :=
      p.induce s hsupp
    calc
      (G.induce s).edist ⟨v, hs (self_mem_closedBall G r v)⟩ ⟨u, hs hu⟩ ≤ (q.length : ℕ∞) :=
        (G.induce s).edist_le q
      _ = (p.length : ℕ∞) := by simp [q]
      _ = G.edist v u := hp
  · exact (Embedding.induce (G := G) s).toHom.edist_le
      ⟨v, hs (self_mem_closedBall G r v)⟩ ⟨u, hs hu⟩

/-- When `closedBall G r v ⊆ s`, the radius-`r` ball of `v` in `G.induce s` has the exact same
underlying vertices as `closedBall G r v`. -/
theorem mem_closedBall_induce_iff {s : Set V} {r : ℕ} {v : V}
    (hs : closedBall G r v ⊆ s) (x : s) :
    x ∈ closedBall (G.induce s) r ⟨v, hs (self_mem_closedBall G r v)⟩ ↔
      x.1 ∈ closedBall G r v := by
  constructor
  · intro hx
    have hle : G.edist v x.1 ≤ (G.induce s).edist ⟨v, hs (self_mem_closedBall G r v)⟩ x :=
      (Embedding.induce (G := G) s).toHom.edist_le ⟨v, hs (self_mem_closedBall G r v)⟩ x
    exact le_trans hle hx
  · intro hx
    rw [mem_closedBall_iff, edist_induce_eq_of_closedBall_subset hs hx]
    exact hx

/-- Weak diameter is downward closed under subsets. -/
theorem HasWeakDiamLe.subset {S₁ S₂ : Set V} {δ : ℕ}
    (h : HasWeakDiamLe G S₂ δ) (hsub : S₁ ⊆ S₂) : HasWeakDiamLe G S₁ δ :=
  fun u hu v hv => h u (hsub hu) v (hsub hv)

/-- Weak diameter is monotone in the bound `δ`. -/
theorem HasWeakDiamLe.mono {S : Set V} {δ₁ δ₂ : ℕ}
    (h : HasWeakDiamLe G S δ₁) (hδ : δ₁ ≤ δ₂) : HasWeakDiamLe G S δ₂ :=
  fun u hu v hv => le_trans (h u hu v hv) (Nat.cast_le.mpr hδ)

/-- Graph isomorphisms preserve `closedBall`. -/
theorem iso_mem_closedBall_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} {v u : V} :
    e u ∈ closedBall H r (e v) ↔ u ∈ closedBall G r v := by
  simp only [mem_closedBall_iff, e.edist_eq]

/-- Graph isomorphisms preserve `HasWeakDiamLe`. -/
theorem iso_hasWeakDiamLe_image_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} {δ : ℕ} :
    HasWeakDiamLe H (e '' S) δ ↔ HasWeakDiamLe G S δ := by
  constructor
  · intro h u hu v hv
    simpa only [e.edist_eq] using h (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simpa only [e.edist_eq] using h u hu v hv

end BallsAndDiameter

/-! ### 2. Domination, `MDS(G, S)`, and Fact 1 (`fact:dom`) -/

section Domination

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex set `X` dominates `S` in `G` if `S ⊆ N_G[X]`. -/
def Dominates (X S : Set V) : Prop :=
  S ⊆ closedNbhdSet G X

/-- Characterization of `Dominates`. -/
theorem dominates_iff {X S : Set V} :
    Dominates G X S ↔ S ⊆ closedNbhdSet G X := by
  rfl

/-- Bridge to `CslibFrontier`'s `SimpleGraph.IsDominatingSet`: dominating `Set.univ` is equivalent
to `G.IsDominatingSet`. -/
theorem dominates_univ_iff_isDominatingSet {X : Set V} :
    Dominates G X Set.univ ↔ G.IsDominatingSet X := by
  rw [Dominates, SimpleGraph.isDominatingSet_iff]
  constructor
  · intro h v
    rcases mem_closedNbhdSet_iff.mp (h (Set.mem_univ v)) with hv | ⟨x, hx, hxv⟩
    · exact Or.inl hv
    · exact Or.inr ⟨x, hx, hxv.symm⟩
  · intro h v _
    rcases h v with hv | ⟨x, hx, hvx⟩
    · exact mem_closedNbhdSet_iff.mpr (Or.inl hv)
    · exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨x, hx, hvx.symm⟩)

/-- `Dominates` is monotone in the dominating set and antitone in the target set. -/
theorem Dominates.mono {X₁ X₂ S₁ S₂ : Set V} (h : Dominates G X₁ S₂)
    (hX : X₁ ⊆ X₂) (hS : S₁ ⊆ S₂) : Dominates G X₂ S₁ :=
  Set.Subset.trans hS (Set.Subset.trans h (closedBallSet_mono le_rfl hX))

/-- `Set.univ` dominates every subset of `V`. -/
theorem dominates_univ_left (S : Set V) : Dominates G Set.univ S :=
  fun v _ => mem_closedNbhdSet_iff.mpr (Or.inl (Set.mem_univ v))

/-- The empty set is dominated by the empty set. -/
theorem dominates_empty_right (X : Set V) : Dominates G X ∅ :=
  Set.empty_subset _

/-- `Fact 1` (`fact:dom`, `main.tex:435-437`): to dominate `W` in `G`, it suffices to restrict any
dominating set `X` to `X ∩ N_G[W]`. -/
theorem fact_dom {X W : Set V} (h : Dominates G X W) :
    Dominates G (X ∩ closedNbhdSet G W) W := by
  intro w hw
  rcases mem_closedNbhdSet_iff.mp (h hw) with hwX | ⟨x, hx, hxw⟩
  · exact mem_closedNbhdSet_iff.mpr (Or.inl ⟨hwX, subset_closedBallSet G 1 W hw⟩)
  · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨x, ⟨hx, ?_⟩, hxw⟩)
    exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨w, hw, hxw.symm⟩)

/-- Minimum size `MDS(G, S)` of a subset of `V` dominating `S` in a finite graph `G`. -/
noncomputable def mds (S : Set V) : ℕ :=
  sInf {n : ℕ | ∃ X : Finset V, Dominates G (X : Set V) S ∧ X.card = n}

/-- Minimum dominating set size `MDS(G) = MDS(G, V(G))` of a finite graph `G`. -/
noncomputable def mdsGraph : ℕ :=
  mds G Set.univ

/-- `mdsGraph G` equals `mds G Set.univ`. -/
theorem mdsGraph_eq : mdsGraph G = mds G Set.univ := by
  rfl

variable {G}

/-- Every finite set dominating `S` has cardinality at least `mds G S`. -/
theorem mds_le_card {S : Set V} {X : Finset V} (hX : Dominates G (X : Set V) S) :
    mds G S ≤ X.card :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- Every set dominating `S` has `Set.ncard` at least `mds G S`. -/
theorem mds_le_ncard [Finite V] {S X : Set V} (hX : Dominates G X S) :
    mds G S ≤ X.ncard := by
  classical
  let Xf : Finset V := X.toFinite.toFinset
  have hcoe : (Xf : Set V) = X := Set.Finite.coe_toFinset _
  have hcard : Xf.card = X.ncard := by
    rw [← Set.ncard_coe_finset, hcoe]
  rw [← hcard]
  exact mds_le_card (hcoe.symm ▸ hX)

/-- There exists a finite dominating set of `S` attaining `mds G S`. -/
theorem exists_dominates_card_eq_mds [Finite V] (G : SimpleGraph V) (S : Set V) :
    ∃ X : Finset V, Dominates G (X : Set V) S ∧ X.card = mds G S := by
  have := Fintype.ofFinite V
  have hne : {n : ℕ | ∃ X : Finset V, Dominates G (X : Set V) S ∧ X.card = n}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, by simpa using dominates_univ_left G S, rfl⟩
  exact Nat.sInf_mem hne

/-- Sharp corollary of Fact 1 (`fact:dom`): there exists a minimum dominating set of `W` contained
in `N_G[W]`. -/
theorem exists_min_dominates_subset_closedNbhdSet [Finite V] (G : SimpleGraph V) (W : Set V) :
    ∃ X : Finset V, (X : Set V) ⊆ closedNbhdSet G W ∧ Dominates G (X : Set V) W ∧
      X.card = mds G W := by
  classical
  obtain ⟨X, hdom, hcard⟩ := exists_dominates_card_eq_mds G W
  let Y : Finset V := X.filter (fun v => v ∈ closedNbhdSet G W)
  have hYcoe : (Y : Set V) = (X : Set V) ∩ closedNbhdSet G W := by
    ext v
    simp [Y]
  have hYdom : Dominates G (Y : Set V) W := hYcoe ▸ fact_dom G hdom
  have hYle : Y.card ≤ X.card := Finset.card_filter_le _ _
  have hYge : mds G W ≤ Y.card := mds_le_card hYdom
  refine ⟨Y, fun v hv => (hYcoe ▸ hv).2, hYdom, by omega⟩

/-- `mds G S` is monotone in the target set `S`. -/
@[gcongr]
theorem mds_mono [Finite V] (G : SimpleGraph V) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    mds G S₁ ≤ mds G S₂ := by
  obtain ⟨X, hdom, hcard⟩ := exists_dominates_card_eq_mds G S₂
  rw [← hcard]
  exact mds_le_card (Dominates.mono G hdom Set.Subset.rfl hS)

/-- `mds G ∅ = 0`. -/
@[simp]
theorem mds_empty (G : SimpleGraph V) : mds G ∅ = 0 := by
  have h0 : mds G ∅ ≤ (∅ : Finset V).card :=
    mds_le_card (by simpa using dominates_empty_right G ∅)
  simpa using h0

/-- Any nonempty target set has `1 ≤ mds G S`. -/
theorem one_le_mds_of_nonempty [Finite V] (G : SimpleGraph V) {S : Set V} (hS : S.Nonempty) :
    1 ≤ mds G S := by
  obtain ⟨X, hdom, hcard⟩ := exists_dominates_card_eq_mds G S
  obtain ⟨v, hv⟩ := hS
  have hXne : X.Nonempty := by
    rcases mem_closedNbhdSet_iff.mp (hdom hv) with hvX | ⟨x, hx, _⟩
    · exact ⟨v, hvX⟩
    · exact ⟨x, hx⟩
  rw [← hcard]
  exact Finset.one_le_card.mpr hXne

/-- Graph isomorphisms preserve `mds`. -/
theorem iso_mds_eq {W : Type*} [Finite V] [Finite W] {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    mds H (e '' S) = mds G S := by
  classical
  apply le_antisymm
  · obtain ⟨X, hdom, hcard⟩ := exists_dominates_card_eq_mds G S
    have hdom' : Dominates H ((X.map e.toEquiv.toEmbedding : Finset W) : Set W) (e '' S) := by
      rintro _ ⟨v, hv, rfl⟩
      rcases mem_closedNbhdSet_iff.mp (hdom hv) with hvX | ⟨x, hx, hxv⟩
      · exact mem_closedNbhdSet_iff.mpr (Or.inl (by simpa using hvX))
      · exact mem_closedNbhdSet_iff.mpr
          (Or.inr ⟨e x, by simpa using hx, e.map_rel_iff.mpr hxv⟩)
    calc
      mds H (e '' S) ≤ (X.map e.toEquiv.toEmbedding).card := mds_le_card hdom'
      _ = X.card := Finset.card_map _
      _ = mds G S := hcard
  · obtain ⟨Y, hdom, hcard⟩ := exists_dominates_card_eq_mds H (e '' S)
    have hdom' : Dominates G ((Y.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) S := by
      intro v hv
      rcases mem_closedNbhdSet_iff.mp (hdom ⟨v, hv, rfl⟩) with hvY | ⟨y, hy, hyv⟩
      · refine mem_closedNbhdSet_iff.mpr (Or.inl ?_)
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image]
        exact ⟨e v, hvY, e.symm_apply_apply v⟩
      · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨e.symm y, ?_, ?_⟩)
        · simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image]
          exact ⟨y, hy, rfl⟩
        · exact e.map_rel_iff.mp (by simpa using hyv)
    calc
      mds G S ≤ (Y.map e.symm.toEquiv.toEmbedding).card := mds_le_card hdom'
      _ = Y.card := Finset.card_map _
      _ = mds H (e '' S) := hcard

/-- If `N_G[W] ⊆ s`, then `mds (G.induce s) (Subtype.val ⁻¹' W) = mds G W`. -/
theorem mds_induce_eq_of_closedNbhdSet_subset [Finite V] {s W : Set V}
    (hs : closedNbhdSet G W ⊆ s) :
    mds (G.induce s) (Subtype.val ⁻¹' W) = mds G W := by
  classical
  have := Fintype.ofFinite s
  apply le_antisymm
  · obtain ⟨X, hXsub, hdom, hcard⟩ := exists_min_dominates_subset_closedNbhdSet G W
    let Xs : Finset s := Finset.univ.filter (fun x : s => x.1 ∈ X)
    have hcard_le : Xs.card ≤ X.card := by
      have hinj : Set.InjOn (fun x : s => x.1) (Xs : Set s) := fun _ _ _ _ h => Subtype.ext h
      calc
        Xs.card = (Xs.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ X.card := Finset.card_le_card (fun v hv => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hx).2)
    have hdom' : Dominates (G.induce s) (Xs : Set s) (Subtype.val ⁻¹' W) := by
      intro w hw
      rcases mem_closedNbhdSet_iff.mp (hdom hw) with hwX | ⟨x, hx, hxw⟩
      · exact mem_closedNbhdSet_iff.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX⟩))
      · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨⟨x, hs (hXsub hx)⟩, ?_, hxw⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    calc
      mds (G.induce s) (Subtype.val ⁻¹' W) ≤ Xs.card := mds_le_card hdom'
      _ ≤ X.card := hcard_le
      _ = mds G W := hcard
  · obtain ⟨Xs, hdom, hcard⟩ := exists_dominates_card_eq_mds (G.induce s) (Subtype.val ⁻¹' W)
    let X : Finset V := Xs.image Subtype.val
    have hdom' : Dominates G (X : Set V) W := by
      intro w hw
      have hws : w ∈ s := hs (subset_closedBallSet G 1 W hw)
      rcases mem_closedNbhdSet_iff.mp (hdom (show (⟨w, hws⟩ : s) ∈ Subtype.val ⁻¹' W from hw)) with
        hwX | ⟨x, hx, hxw⟩
      · exact mem_closedNbhdSet_iff.mpr
          (Or.inl (Finset.mem_image.mpr ⟨⟨w, hws⟩, hwX, rfl⟩))
      · exact mem_closedNbhdSet_iff.mpr
          (Or.inr ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hxw⟩)
    calc
      mds G W ≤ X.card := mds_le_card hdom'
      _ ≤ Xs.card := Finset.card_image_le
      _ = mds (G.induce s) (Subtype.val ⁻¹' W) := hcard

end Domination

/-! ### 3. Graph Classes, Hereditariness, and Locally Nice Graphs -/

section GraphClasses

/-- An isomorphism-invariant class of finite simple graphs, represented canonically as a set of
graphs on `Fin n` and lifted universe-polymorphically to any finite vertex type via
`GraphClass.Contains`. -/
@[ext]
structure GraphClass where
  /-- The underlying set of finite simple graphs on `Fin n` belonging to the class. -/
  carrier : Set (Σ n : ℕ, SimpleGraph (Fin n))
  /-- Membership is invariant under graph isomorphism. -/
  iso_closed : ∀ {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)},
    (G ≃g H) → (⟨n, G⟩ ∈ carrier ↔ ⟨m, H⟩ ∈ carrier)

namespace GraphClass

/-- Membership of a graph on `Fin n` in a `GraphClass`. -/
def mem (C : GraphClass) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ⟨n, G⟩ ∈ C.carrier

/-- Characterization of `GraphClass.mem`. -/
theorem mem_iff (C : GraphClass) {n : ℕ} {G : SimpleGraph (Fin n)} :
    C.mem n G ↔ ⟨n, G⟩ ∈ C.carrier := by
  rfl

/-- Membership is preserved by graph isomorphism. -/
theorem mem_iff_of_iso (C : GraphClass) {n m : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (e : G ≃g H) :
    C.mem n G ↔ C.mem m H :=
  C.iso_closed e

/-- Universe-polymorphic membership of a finite simple graph `G` in a `GraphClass`. -/
def Contains (C : GraphClass) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (e : V ≃ Fin n), C.mem n (G.comap e.symm)

/-- Characterization of `GraphClass.Contains`. -/
theorem contains_iff (C : GraphClass) {V : Type*} (G : SimpleGraph V) :
    C.Contains G ↔ ∃ (n : ℕ) (e : V ≃ Fin n), C.mem n (G.comap e.symm) := by
  rfl

/-- Membership in `C` holds for any chosen enumeration `V ≃ Fin n` iff it holds for some. -/
theorem contains_iff_forall (C : GraphClass) {V : Type*} [Finite V] (G : SimpleGraph V) :
    C.Contains G ↔ ∀ (n : ℕ) (e : V ≃ Fin n), C.mem n (G.comap e.symm) := by
  constructor
  · rintro ⟨n, e, hmem⟩ m f
    let iso : G.comap e.symm ≃g G.comap f.symm :=
      { toEquiv := e.symm.trans f
        map_rel_iff' := by
          intro a b
          simp only [Equiv.trans_apply, comap_adj, Equiv.symm_apply_apply] }
    exact (C.iso_closed iso).mp hmem
  · intro h
    classical
    have := Fintype.ofFinite V
    let e := Fintype.equivFin V
    exact ⟨Fintype.card V, e, h _ e⟩

/-- Direct characterization of `C.Contains` on `Fin n`. -/
theorem contains_fin_iff (C : GraphClass) {n : ℕ} (G : SimpleGraph (Fin n)) :
    C.Contains G ↔ C.mem n G := by
  rw [contains_iff_forall]
  constructor
  · intro h
    simpa using h n (Equiv.refl (Fin n))
  · intro h m e
    let iso : G ≃g G.comap e.symm :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [comap_adj, Equiv.symm_apply_apply] }
    exact (C.iso_closed iso).mp h

/-- `GraphClass.Contains` is invariant under graph isomorphism across arbitrary universes. -/
theorem iso_contains_iff (C : GraphClass) {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    C.Contains G ↔ C.Contains H := by
  constructor
  · rintro ⟨n, e, hmem⟩
    refine ⟨n, φ.symm.toEquiv.trans e, ?_⟩
    let iso : G.comap e.symm ≃g H.comap (φ.symm.toEquiv.trans e).symm :=
      { toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := by
          intro a b
          simp only [Equiv.refl_apply, comap_adj, Equiv.symm_trans_apply]
          exact φ.map_rel_iff }
    exact (C.iso_closed iso).mp hmem
  · rintro ⟨n, e, hmem⟩
    refine ⟨n, φ.toEquiv.trans e, ?_⟩
    let iso : H.comap e.symm ≃g G.comap (φ.toEquiv.trans e).symm :=
      { toEquiv := Equiv.refl (Fin n)
        map_rel_iff' := by
          intro a b
          simp only [Equiv.refl_apply, comap_adj, Equiv.symm_trans_apply]
          exact φ.symm.map_rel_iff }
    exact (C.iso_closed iso).mp hmem

end GraphClass

/-- A graph class `C` is hereditary if it is closed under taking induced subgraphs. -/
def IsHereditary (C : GraphClass) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (s : Finset (Fin n)),
    C.mem n G → C.Contains (G.induce (s : Set (Fin n)))

/-- Characterization of `IsHereditary`. -/
theorem isHereditary_iff {C : GraphClass} :
    IsHereditary C ↔ ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (s : Finset (Fin n)),
      C.mem n G → C.Contains (G.induce (s : Set (Fin n))) := by
  rfl

/-- Hereditary classes are closed under induced subgraphs in any universe. -/
theorem IsHereditary.induce {C : GraphClass} (hC : IsHereditary C) {V : Type*}
    {G : SimpleGraph V} (hG : C.Contains G) (s : Set V) :
    C.Contains (G.induce s) := by
  classical
  obtain ⟨n, e, hmem⟩ := hG
  let sf : Finset (Fin n) := Finset.univ.filter (fun i => e.symm i ∈ s)
  have hsub := hC sf hmem
  let φ : G.induce s ≃g (G.comap e.symm).induce (sf : Set (Fin n)) :=
    { toEquiv :=
        { toFun := fun x => ⟨e x.1, by simp [sf, x.2]⟩
          invFun := fun y => ⟨e.symm y.1, by
            have hy : y.1 ∈ sf := y.2
            exact (Finset.mem_filter.mp hy).2⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a.1)) (e.symm (e b.1)) ↔ G.Adj a.1 b.1
        simp only [Equiv.symm_apply_apply] }
  exact (GraphClass.iso_contains_iff C φ).mpr hsub

/-- `D` is `T`-locally-`C` if for every `G ∈ D` and `u ∈ V(G)`, `G[N^T[u]] ∈ C`. -/
def IsLocallyIn (D C : GraphClass) (T : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), D.mem n G →
    ∀ u : Fin n, C.Contains (G.induce (closedBall G T u))

/-- Characterization of `IsLocallyIn`. -/
theorem isLocallyIn_iff {D C : GraphClass} {T : ℕ} :
    IsLocallyIn D C T ↔ ∀ {n : ℕ} (G : SimpleGraph (Fin n)), D.mem n G →
      ∀ u : Fin n, C.Contains (G.induce (closedBall G T u)) := by
  rfl

/-- The `T`-error set of `G` with respect to `C`: vertices `u` for which `G[N^T[u]] ∉ C`. -/
def errorSet (C : GraphClass) (T : ℕ) {V : Type*} (G : SimpleGraph V) : Set V :=
  {u : V | ¬ C.Contains (G.induce (closedBall G T u))}

/-- Membership characterization of `errorSet`. -/
theorem mem_errorSet_iff (C : GraphClass) (T : ℕ) {V : Type*} (G : SimpleGraph V) (u : V) :
    u ∈ errorSet C T G ↔ ¬ C.Contains (G.induce (closedBall G T u)) := by
  rfl

/-- A graph class `D` is `T`-locally-`C` iff every graph in `D` has empty `T`-error set. -/
theorem isLocallyIn_iff_errorSet_empty {D C : GraphClass} {T : ℕ} :
    IsLocallyIn D C T ↔ ∀ {n : ℕ} (G : SimpleGraph (Fin n)), D.mem n G → errorSet C T G = ∅ := by
  constructor
  · intro h n G hG
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [mem_errorSet_iff, not_not]
    exact h G hG u
  · intro h n G hG u
    have hempty := h G hG
    have hnot : u ∉ errorSet C T G := by rw [hempty]; exact Set.notMem_empty u
    rwa [mem_errorSet_iff, not_not] at hnot

/-- `IsLocallyIn` transfers to any universe. -/
theorem IsLocallyIn.errorSet_empty {D C : GraphClass} {T : ℕ} (h : IsLocallyIn D C T)
    {V : Type*} {G : SimpleGraph V} (hG : D.Contains G) :
    errorSet C T G = ∅ := by
  obtain ⟨n, e, hmem⟩ := hG
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_errorSet_iff, not_not]
  have hball := h (G.comap e.symm) hmem (e u)
  let φ : G.induce (closedBall G T u) ≃g
      (G.comap e.symm).induce (closedBall (G.comap e.symm) T (e u)) :=
    { toEquiv :=
        { toFun := fun x => ⟨e x.1, by
            let iso : G ≃g G.comap e.symm :=
              { toEquiv := e, map_rel_iff' := by intro a b; simp }
            exact (iso_mem_closedBall_iff iso).mpr x.2⟩
          invFun := fun y => ⟨e.symm y.1, by
            let iso : G ≃g G.comap e.symm :=
              { toEquiv := e, map_rel_iff' := by intro a b; simp }
            have hy : iso (e.symm y.1) ∈ closedBall (G.comap e.symm) T (iso u) := by
              simp [iso]
            exact (iso_mem_closedBall_iff iso).mp hy⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a.1)) (e.symm (e b.1)) ↔ G.Adj a.1 b.1
        simp only [Equiv.symm_apply_apply] }
  exact (GraphClass.iso_contains_iff C φ).mpr hball

/-- If `T₁ ≤ T₂` and `C` is hereditary, then `T₂`-locally-`C` implies `T₁`-locally-`C`. -/
theorem IsLocallyIn.anti {D C : GraphClass} {T₁ T₂ : ℕ} (hC : IsHereditary C)
    (hT : T₁ ≤ T₂) (h : IsLocallyIn D C T₂) : IsLocallyIn D C T₁ := by
  intro n G hG u
  have h2 := h G hG u
  let s : Set (closedBall G T₂ u) := {x | x.1 ∈ closedBall G T₁ u}
  have hsub := hC.induce h2 s
  let φ : G.induce (closedBall G T₁ u) ≃g (G.induce (closedBall G T₂ u)).induce s :=
    { toEquiv :=
        { toFun := fun x => ⟨⟨x.1, closedBall_mono hT u x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := by intro a b; rfl }
  exact (GraphClass.iso_contains_iff C φ).mpr hsub

end GraphClasses

/-! ### 4. Graph Powers, Bounded Colorings, Control Functions, and `prop:asdim_def` -/

section AsymptoticDimension

/-- The `r`-th power `G^r` of `G`: two distinct vertices are adjacent iff their extended distance
in `G` is at most `r`. -/
def graphPower {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ (r : ℕ∞)
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.edist_comm ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in `graphPower G r`. -/
theorem graphPower_adj {V : Type*} {G : SimpleGraph V} {r : ℕ} {u v : V} :
    (graphPower G r).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ (r : ℕ∞) :=
  Iff.rfl

/-- Graph isomorphisms induce isomorphisms of `r`-th powers. -/
def iso_graphPower {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : graphPower G r ≃g graphPower H r where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change e a ≠ e b ∧ H.edist (e a) (e b) ≤ (r : ℕ∞) ↔ a ≠ b ∧ G.edist a b ≤ (r : ℕ∞)
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, e.edist_eq]

/-- A graph `G` is `k`-colorable `δ`-bounded in `H` if there is a coloring `c : V → Fin k` such
that every monochromatic connected component of `G` has weak diameter at most `δ` in `H`
(equivalently, any two vertices joined by a monochromatic walk in `G` have `H.edist u v ≤ δ`). -/
def IsColorableBounded {V : Type*} (G H : SimpleGraph V) (k δ : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ (i : Fin k) (u v : {x : V // c x = i}),
    (G.induce {x : V | c x = i}).Reachable u v → H.edist u.1 v.1 ≤ (δ : ℕ∞)

/-- Characterization of `IsColorableBounded`. -/
theorem isColorableBounded_iff {V : Type*} {G H : SimpleGraph V} {k δ : ℕ} :
    IsColorableBounded G H k δ ↔
      ∃ c : V → Fin k, ∀ (i : Fin k) (u v : {x : V // c x = i}),
        (G.induce {x : V | c x = i}).Reachable u v → H.edist u.1 v.1 ≤ (δ : ℕ∞) := by
  rfl

/-- Monotonicity of `IsColorableBounded` in both the number of colors and diameter bound. -/
theorem IsColorableBounded.mono {V : Type*} {G H : SimpleGraph V} {k₁ k₂ δ₁ δ₂ : ℕ}
    (h : IsColorableBounded G H k₁ δ₁) (hk : k₁ ≤ k₂) (hδ : δ₁ ≤ δ₂) :
    IsColorableBounded G H k₂ δ₂ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => Fin.castLE hk (c v), fun i u v hreach => ?_⟩
  have hiu : c u.1 = c v.1 := by
    have hu : Fin.castLE hk (c u.1) = i := u.2
    have hv : Fin.castLE hk (c v.1) = i := v.2
    exact Fin.ext (by simpa [Fin.ext_iff] using hu.trans hv.symm)
  let c₀ : Fin k₁ := c u.1
  let f : G.induce {x : V | Fin.castLE hk (c x) = i} →g G.induce {x : V | c x = c₀} :=
    { toFun := fun x => ⟨x.1, Fin.ext (by
        have hx : Fin.castLE hk (c x.1) = i := x.2
        have hu : Fin.castLE hk c₀ = i := u.2
        simpa [Fin.ext_iff] using hx.trans hu.symm)⟩
      map_rel' := fun h => h }
  have hreach' : (G.induce {x : V | c x = c₀}).Reachable ⟨u.1, rfl⟩ ⟨v.1, hiu.symm⟩ :=
    hreach.map f
  exact le_trans (hc c₀ ⟨u.1, rfl⟩ ⟨v.1, hiu.symm⟩ hreach') (Nat.cast_le.mpr hδ)

private theorem isColorableBounded_power_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : GA ≃g GB) (r k δ : ℕ)
    (h : IsColorableBounded (graphPower GA r) GA k δ) :
    IsColorableBounded (graphPower GB r) GB k δ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun b => c (φ.symm b), fun i u v hreach => ?_⟩
  let f : (graphPower GB r).induce {x | c (φ.symm x) = i} →g
      (graphPower GA r).induce {x | c x = i} :=
    { toFun := fun x => ⟨φ.symm x.1, x.2⟩
      map_rel' := fun {a b} hab => by
        simpa [graphPower_adj, φ.symm.edist_eq] using hab }
  have hreachA := hreach.map f
  have hd := hc i ⟨φ.symm u.1, u.2⟩ ⟨φ.symm v.1, v.2⟩ hreachA
  simpa [φ.symm.edist_eq] using hd

/-- Graph isomorphisms preserve `IsColorableBounded` on powers. -/
theorem iso_isColorableBounded_power_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r k δ : ℕ) :
    IsColorableBounded (graphPower G r) G k δ ↔ IsColorableBounded (graphPower H r) H k δ :=
  ⟨isColorableBounded_power_of_iso e r k δ, isColorableBounded_power_of_iso e.symm r k δ⟩

/-- A function `f : ℕ → ℕ` is a `d`-dimensional control function of a graph class `C` if for every
`G ∈ C` and every integer `r ≥ 1`, `G^r` is `(d + 1)`-colorable `f r`-bounded in `G`. -/
def IsControlFunction (C : GraphClass) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G → ∀ r : ℕ, 1 ≤ r →
    IsColorableBounded (graphPower G r) G (d + 1) (f r)

/-- Characterization of `IsControlFunction`. -/
theorem isControlFunction_iff {C : GraphClass} {d : ℕ} {f : ℕ → ℕ} :
    IsControlFunction C d f ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G → ∀ r : ℕ, 1 ≤ r →
        IsColorableBounded (graphPower G r) G (d + 1) (f r) := by
  rfl

/-- A `d`-dimensional control function transfers to any graph `G` in `C` in any universe. -/
theorem IsControlFunction.colorableBounded {C : GraphClass} {d : ℕ} {f : ℕ → ℕ}
    (hf : IsControlFunction C d f) {V : Type*} {G : SimpleGraph V}
    (hG : C.Contains G) {r : ℕ} (hr : 1 ≤ r) :
    IsColorableBounded (graphPower G r) G (d + 1) (f r) := by
  obtain ⟨n, e, hmem⟩ := hG
  let iso : G ≃g G.comap e.symm :=
    { toEquiv := e, map_rel_iff' := by intro a b; simp }
  exact (iso_isColorableBounded_power_iff iso r (d + 1) (f r)).mpr (hf _ hmem r hr)

/-- Standard Gromov cover definition of asymptotic dimension `asdim(C) ≤ d` for a graph class `C`:
for every scale `r ≥ 1`, there exists `D : ℕ` such that every `G ∈ C` admits `d + 1` families of
vertex sets whose union covers `V(G)`, where each family consists of `D`-bounded sets pairwise at
distance strictly greater than `r` in `G`. -/
def HasAsdimLe (C : GraphClass) (d : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ D : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
    ∃ (ι : Fin (d + 1) → Type) (U : (i : Fin (d + 1)) → ι i → Set (Fin n)),
      (∀ v : Fin n, ∃ (i : Fin (d + 1)) (a : ι i), v ∈ U i a) ∧
      (∀ (i : Fin (d + 1)) (a : ι i), HasWeakDiamLe G (U i a) D) ∧
      (∀ (i : Fin (d + 1)) (a b : ι i), a ≠ b →
        ∀ u ∈ U i a, ∀ v ∈ U i b, (r : ℕ∞) < G.edist u v)

/-- **Proposition `prop:asdim_def`** (`[BBEGx24, Proposition 1.17]`, `main.tex:311-313`):
for every graph class `C` and integer `d : ℕ`, `asdim(C) ≤ d` if and only if there exists a
`d`-dimensional control function `f : ℕ → ℕ` for `C`. -/
theorem prop_asdim_def (C : GraphClass) (d : ℕ) :
    HasAsdimLe C d ↔ ∃ f : ℕ → ℕ, IsControlFunction C d f := by
  classical
  constructor
  · intro hasdim
    have hD : ∀ r : ℕ, ∃ D : ℕ, 1 ≤ r → ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
        ∃ (ι : Fin (d + 1) → Type) (U : (i : Fin (d + 1)) → ι i → Set (Fin n)),
          (∀ v : Fin n, ∃ (i : Fin (d + 1)) (a : ι i), v ∈ U i a) ∧
          (∀ (i : Fin (d + 1)) (a : ι i), HasWeakDiamLe G (U i a) D) ∧
          (∀ (i : Fin (d + 1)) (a b : ι i), a ≠ b →
            ∀ u ∈ U i a, ∀ v ∈ U i b, (r : ℕ∞) < G.edist u v) := by
      intro r
      by_cases hr : 1 ≤ r
      · obtain ⟨D, hD⟩ := hasdim r hr
        exact ⟨D, fun _ => hD⟩
      · exact ⟨0, fun h => absurd h hr⟩
    choose f hf using hD
    refine ⟨f, fun {n} G hG r hr => ?_⟩
    obtain ⟨ι, U, hcov, hdiam, hsep⟩ := hf r hr G hG
    choose col idx hmem using hcov
    refine ⟨col, fun i u v hreach => ?_⟩
    let idxOf : {x : Fin n // col x = i} → ι i := fun x => x.2 ▸ idx x.1
    have hmemOf : ∀ x : {x : Fin n // col x = i}, x.1 ∈ U i (idxOf x) := by
      rintro ⟨x, hx⟩
      dsimp [idxOf]
      cases hx
      exact hmem x
    suffices hidx : idxOf u = idxOf v by
      have hu := hmemOf u
      have hv : v.1 ∈ U i (idxOf u) := hidx ▸ hmemOf v
      exact hdiam i (idxOf u) u.1 hu v.1 hv
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hsame : idxOf x = idxOf y := by
        by_contra hne
        have hlt := hsep i (idxOf x) (idxOf y) hne x.1 (hmemOf x) y.1 (hmemOf y)
        exact not_lt_of_ge hxy.2 hlt
      exact hsame.trans ih
  · rintro ⟨f, hf⟩ r hr
    refine ⟨f r, fun {n} G hG => ?_⟩
    obtain ⟨c, hc⟩ := hf G hG r hr
    let ι : Fin (d + 1) → Type :=
      fun i => ((graphPower G r).induce {x | c x = i}).ConnectedComponent
    let U : (i : Fin (d + 1)) → ι i → Set (Fin n) :=
      fun i comp => {v : Fin n | ∃ hv : c v = i,
        ((graphPower G r).induce {x | c x = i}).connectedComponentMk ⟨v, hv⟩ = comp}
    refine ⟨ι, U, ?_, ?_, ?_⟩
    · intro v
      exact ⟨c v, ((graphPower G r).induce {x | c x = c v}).connectedComponentMk ⟨v, rfl⟩,
        ⟨rfl, rfl⟩⟩
    · rintro i comp u ⟨hu, rfl⟩ v ⟨hv, hvEq⟩
      have hreach : ((graphPower G r).induce {x | c x = i}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
        ConnectedComponent.exact hvEq.symm
      exact hc i ⟨u, hu⟩ ⟨v, hv⟩ hreach
    · rintro i a b hab u ⟨hu, rfl⟩ v ⟨hv, rfl⟩
      by_contra hle
      have hle' : G.edist u v ≤ (r : ℕ∞) := le_of_not_gt hle
      have hreach : ((graphPower G r).induce {x | c x = i}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        by_cases huv : u = v
        · subst huv; exact Reachable.refl _
        · exact Adj.reachable ⟨huv, hle'⟩
      exact hab (ConnectedComponent.eq.mpr hreach)

/-- The canonical class of finite path graphs (`main.tex:317`). -/
def pathClass : GraphClass where
  carrier := {p | ∃ m : ℕ, Nonempty (p.2 ≃g pathGraph m)}
  iso_closed := by
    intro n m G H e
    exact ⟨fun ⟨k, ⟨φ⟩⟩ => ⟨k, ⟨e.symm.trans φ⟩⟩, fun ⟨k, ⟨φ⟩⟩ => ⟨k, ⟨e.trans φ⟩⟩⟩

/-- Extended distance in `pathGraph m` is bounded below by the integer difference of indices. -/
private lemma natDist_le_edist_pathGraph {m : ℕ} {u v : Fin m} :
    ((Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) : ℕ) : ℕ∞) ≤ (pathGraph m).edist u v := by
  by_cases hreach : (pathGraph m).Reachable u v
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    rw [← hp, Nat.cast_le]
    clear hp hreach
    induction p with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hab' : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := (pathGraph_adj).mp hab
      simp only [Walk.length_cons]
      omega
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach]
    exact le_top

/-- Extended distance in `pathGraph m` is at most the integer difference of indices. -/
private lemma edist_pathGraph_le_natDist {m : ℕ} (u v : Fin m) :
    (pathGraph m).edist u v ≤ ((Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) : ℕ) : ℕ∞) := by
  suffices h : ∀ (d : ℕ) (a b : Fin m), a.1 + d = b.1 → (pathGraph m).edist a b ≤ (d : ℕ∞) by
    rcases le_total u.1 v.1 with huv | hvu
    · have := h (v.1 - u.1) u v (by omega)
      convert this using 2
      omega
    · have := h (u.1 - v.1) v u (by omega)
      rw [edist_comm]
      convert this using 2
      omega
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    intro a b hab
    let a' : Fin m := ⟨a.1 + 1, by omega⟩
    have hadj : (pathGraph m).Adj a a' := (pathGraph_adj).mpr (Or.inl rfl)
    have hstep : (pathGraph m).edist a a' ≤ 1 := by
      rw [edist_eq_one_iff_adj.mpr hadj]
    have hrest : (pathGraph m).edist a' b ≤ (d : ℕ∞) := ih a' b (by dsimp [a']; omega)
    calc
      (pathGraph m).edist a b ≤ (pathGraph m).edist a a' + (pathGraph m).edist a' b :=
        (pathGraph m).edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add hstep hrest
      _ = ((d + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Path-graph control function example (`main.tex:317`): the class of paths admits the
`1`-dimensional control function `f r = r - 1` (hence `HasAsdimLe pathClass 1`). -/
theorem isControlFunction_pathClass : IsControlFunction pathClass 1 (fun r => r - 1) := by
  intro n G ⟨m, ⟨φ⟩⟩ r hr
  rw [iso_isColorableBounded_power_iff φ r 2 (r - 1)]
  let c : Fin m → Fin 2 := fun v => ⟨(v.1 / r) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun i u v hreach => ?_⟩
  suffices hblk : u.1.1 / r = v.1.1 / r by
    have hdiff : Int.natAbs ((u.1.1 : ℤ) - (v.1.1 : ℤ)) ≤ r - 1 := by
      have hu1 : r * (u.1.1 / r) ≤ u.1.1 := Nat.mul_div_le u.1.1 r
      have hu2 : u.1.1 < r * (u.1.1 / r) + r := by
        have := Nat.div_add_mod u.1.1 r
        have := Nat.mod_lt u.1.1 (by omega : 0 < r)
        omega
      have hv1 : r * (v.1.1 / r) ≤ v.1.1 := Nat.mul_div_le v.1.1 r
      have hv2 : v.1.1 < r * (v.1.1 / r) + r := by
        have := Nat.div_add_mod v.1.1 r
        have := Nat.mod_lt v.1.1 (by omega : 0 < r)
        omega
      rw [hblk] at hu1 hu2
      omega
    exact le_trans (edist_pathGraph_le_natDist u.1 v.1) (Nat.cast_le.mpr hdiff)
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b d hab _ ih =>
    have hstep : a.1.1 / r = b.1.1 / r := by
      have hdist : Int.natAbs ((a.1.1 : ℤ) - (b.1.1 : ℤ)) ≤ r :=
        Nat.cast_le.mp (le_trans natDist_le_edist_pathGraph hab.2)
      have hcol : (a.1.1 / r) % 2 = (b.1.1 / r) % 2 := by
        have ha : c a.1 = i := a.2
        have hb : c b.1 = i := b.2
        simpa [c, Fin.ext_iff] using ha.trans hb.symm
      have ha1 := Nat.div_add_mod a.1.1 r
      have ha2 := Nat.mod_lt a.1.1 (by omega : 0 < r)
      have hb1 := Nat.div_add_mod b.1.1 r
      have hb2 := Nat.mod_lt b.1.1 (by omega : 0 < r)
      by_contra hne
      have hge2 : a.1.1 / r + 2 ≤ b.1.1 / r ∨ b.1.1 / r + 2 ≤ a.1.1 / r := by omega
      rcases hge2 with h1 | h2
      · have hmul : r * (a.1.1 / r) + 2 * r ≤ r * (b.1.1 / r) := by
          have := Nat.mul_le_mul_left r h1
          linarith
        omega
      · have hmul : r * (b.1.1 / r) + 2 * r ≤ r * (a.1.1 / r) := by
          have := Nat.mul_le_mul_left r h2
          linarith
        omega
    exact hstep.trans ih

/-- Paths have asymptotic dimension at most `1`. -/
theorem hasAsdimLe_pathClass : HasAsdimLe pathClass 1 :=
  (prop_asdim_def pathClass 1).mpr ⟨fun r => r - 1, isControlFunction_pathClass⟩

end AsymptoticDimension

end Papers.arxiv_2507_04960
