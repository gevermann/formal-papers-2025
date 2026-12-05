module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Floor

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Fin

/-!
# Core Definitions for Bandwidth vs BFS Width

This module defines the fundamental graph-width and linear-layout objects studied in
`arXiv:2505.10789` (*Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and
Graph Drawing*, David Eppstein, Michael T. Goodrich, and Songyu Liu):

* `IsLayering`, `layeringWidth`, `bfsLayer`, `bfsWidthFrom`, `bfsWidth`, `minBfsWidth`:
  BFS layers $L_i(v) = \{u \in V : d(v, u) = i\}$, width from a root $\mathbf{bfsw}(G, v)$,
  BFS width $\mathbf{bfsw}(G)$, and minimum BFS width $\mathbf{bfsw}_{\min}(G)$
  (Section 2, `main.tex:260-268`).
* `layoutBandwidth`, `HasBandwidthLe`, `bandwidth`: bandwidth of an explicit linear layout
  $\pi : V \simeq \mathrm{Fin}\,n$ and minimum bandwidth $\mathbf{bw}(G)$, together with
  order-preserving subset compression and induced-subgraph monotonicity.
* `closedBallExcl`, `localDensity`: excluded distance-$d$ neighborhoods $N(v, d)$ and the
  local density lower bound $D(G)$ (`main.tex:288-290`).
* `IsCaterpillarTree`: caterpillar trees (`main.tex:294-297`).
* `IsBfsLayeringLayout`, `IsReverseBfsLayeringLayout`: forward and reverse breadth-first
  layering vertex orderings (`main.tex:335-336`, `main.tex:825-827`).
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

section LayeringAndBfsWidth

variable {V W : Type*}

/-- A *layering* of a vertex set `V` is a partition of `V` into pairwise disjoint layers
`L 0, L 1, ...` whose union is `Set.univ` (`main.tex:260-261`). -/
def IsLayering (L : ℕ → Set V) : Prop :=
  (∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint (L i) (L j)) ∧ (⋃ i : ℕ, L i) = Set.univ

/-- The *width* of a layering `L` of a finite vertex set is the maximum cardinality of any
layer `L i` (`main.tex:261`). -/
noncomputable def layeringWidth (L : ℕ → Set V) : ℕ :=
  sSup (Set.range fun i : ℕ ↦ (L i).ncard)

/-- The `i`-th *BFS layer* of `G` from starting vertex `v` is the set of vertices at graph
distance `i` from `v`, defined via extended distance `G.edist v u = i` so unreachable vertices
are excluded (`main.tex:261`). -/
def bfsLayer (G : SimpleGraph V) (v : V) (i : ℕ) : Set V :=
  {u : V | G.edist v u = (i : ℕ∞)}

/-- Membership characterization of `bfsLayer`. -/
@[simp]
lemma mem_bfsLayer_iff {G : SimpleGraph V} {v u : V} {i : ℕ} :
    u ∈ bfsLayer G v i ↔ G.edist v u = (i : ℕ∞) :=
  Iff.rfl

/-- Layer `0` from `v` is the singleton `{v}`. -/
@[simp]
theorem bfsLayer_zero (G : SimpleGraph V) (v : V) : bfsLayer G v 0 = {v} := by
  ext u
  simp only [mem_bfsLayer_iff, Nat.cast_zero, Set.mem_singleton_iff, edist_eq_zero_iff]
  exact eq_comm

/-- Distinct BFS layers from the same root are disjoint. -/
theorem bfsLayer_disjoint (G : SimpleGraph V) (v : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLayer G v i) (bfsLayer G v j) := by
  rw [Set.disjoint_left]
  intro u hui huj
  rw [mem_bfsLayer_iff] at hui huj
  exact hij (Nat.cast_injective (hui.symm.trans huj))

/-- In a connected graph, the BFS layers from any vertex `v` cover the entire vertex set. -/
theorem iUnion_bfsLayer_eq_univ {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (⋃ i : ℕ, bfsLayer G v i) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, mem_bfsLayer_iff, Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr (hG v u))
  exact ⟨k, hk.symm⟩

/-- In a connected graph, `bfsLayer G v` is a layering of `V`. -/
theorem isLayering_bfsLayer {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    IsLayering (bfsLayer G v) :=
  ⟨fun _ _ h ↦ bfsLayer_disjoint G v h, iUnion_bfsLayer_eq_univ hG v⟩

/-- In a connected graph, `u ∈ bfsLayer G v i` iff `G.dist v u = i`. -/
theorem mem_bfsLayer_iff_dist {G : SimpleGraph V} (hG : G.Connected) {v u : V} {i : ℕ} :
    u ∈ bfsLayer G v i ↔ G.dist v u = i := by
  rw [mem_bfsLayer_iff]
  have hreach : G.Reachable v u := hG v u
  have hcoe : G.edist v u = (G.dist v u : ℕ∞) := by
    rw [← edist_ne_top_iff_reachable] at hreach
    simp [dist, ENat.natCast_toNat hreach]
  rw [hcoe, Nat.cast_inj]

/-- Adjacent vertices have BFS layer numbers differing by at most `1`. -/
theorem natAbs_sub_le_one_of_adj_bfsLayer {G : SimpleGraph V} {v u w : V} {i j : ℕ}
    (hadj : G.Adj u w) (hu : u ∈ bfsLayer G v i) (hw : w ∈ bfsLayer G v j) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1 := by
  rw [mem_bfsLayer_iff] at hu hw
  have h1 : G.edist v u ≤ G.edist v w + 1 := by
    rw [G.edist_comm (u := v) (v := u), G.edist_comm (u := v) (v := w)]
    exact hadj.edist_le_edist_add_one v
  have h2 : G.edist v w ≤ G.edist v u + 1 := by
    rw [G.edist_comm (u := v) (v := w), G.edist_comm (u := v) (v := u)]
    exact hadj.symm.edist_le_edist_add_one v
  rw [hu, hw] at h1 h2
  have h1' : i ≤ j + 1 := by exact_mod_cast h1
  have h2' : j ≤ i + 1 := by exact_mod_cast h2
  omega

/-- On a finite graph with `n` vertices, every reachable vertex lies at distance strictly
less than `n`, so `bfsLayer G v i` is empty whenever `Fintype.card V ≤ i`. -/
theorem bfsLayer_eq_empty_of_card_le [Fintype V] (G : SimpleGraph V) (v : V) {i : ℕ}
    (hi : Fintype.card V ≤ i) : bfsLayer G v i = ∅ := by
  classical
  ext u
  simp only [mem_bfsLayer_iff, Set.mem_empty_iff_false, iff_false]
  intro hed
  obtain ⟨p, _⟩ := G.exists_walk_of_edist_eq_coe hed
  have hpath : p.toPath.val.length < Fintype.card V := p.toPath.property.length_lt
  have hle : G.edist v u ≤ (p.toPath.val.length : ℕ∞) := G.edist_le p.toPath.val
  rw [hed, Nat.cast_le] at hle
  omega

/-- Graph isomorphisms transport BFS layers bijectively. -/
theorem image_bfsLayer_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) (i : ℕ) :
    e '' bfsLayer G v i = bfsLayer H (e v) i := by
  ext w
  simp only [Set.mem_image, mem_bfsLayer_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [e.edist_eq, hu]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have h := e.symm.edist_eq (u := e v) (v := w)
    simpa [hw] using h

/-- Graph isomorphisms preserve BFS layer cardinalities. -/
theorem ncard_bfsLayer_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (i : ℕ) : (bfsLayer G v i).ncard = (bfsLayer H (e v) i).ncard := by
  rw [← image_bfsLayer_iso e, Set.ncard_image_of_injective _ e.injective]

/-- The *BFS width of `G` from `v`*, denoted $\mathbf{bfsw}(G, v)$, is the maximum cardinality
of any BFS layer $L_i(v)$ (`main.tex:262`). -/
noncomputable def bfsWidthFrom [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.range (Fintype.card V)).sup fun i ↦ (bfsLayer G v i).ncard

/-- Every BFS layer from `v` has cardinality at most `bfsWidthFrom G v`. -/
theorem ncard_bfsLayer_le_bfsWidthFrom [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) :
    (bfsLayer G v i).ncard ≤ bfsWidthFrom G v := by
  by_cases hi : i < Fintype.card V
  · exact Finset.le_sup (f := fun j ↦ (bfsLayer G v j).ncard) (Finset.mem_range.mpr hi)
  · rw [bfsLayer_eq_empty_of_card_le G v (Nat.le_of_not_lt hi), Set.ncard_empty]
    exact Nat.zero_le _

/-- Characterization of upper bounds on `bfsWidthFrom G v`. -/
theorem bfsWidthFrom_le_iff [Fintype V] {G : SimpleGraph V} {v : V} {k : ℕ} :
    bfsWidthFrom G v ≤ k ↔ ∀ i : ℕ, (bfsLayer G v i).ncard ≤ k :=
  ⟨fun h i ↦ (ncard_bfsLayer_le_bfsWidthFrom G v i).trans h,
   fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

/-- `bfsWidthFrom G v` agrees with `layeringWidth (bfsLayer G v)`. -/
theorem bfsWidthFrom_eq_layeringWidth [Fintype V] (G : SimpleGraph V) (v : V) :
    bfsWidthFrom G v = layeringWidth (bfsLayer G v) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    refine le_csSup ?_ ⟨i, rfl⟩
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  · refine csSup_le ⟨(bfsLayer G v 0).ncard, 0, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact ncard_bfsLayer_le_bfsWidthFrom G v i

/-- Every root vertex `v` satisfies `1 ≤ bfsWidthFrom G v` since `v ∈ L_0(v)`. -/
theorem one_le_bfsWidthFrom [Fintype V] (G : SimpleGraph V) (v : V) :
    1 ≤ bfsWidthFrom G v := by
  have h0 : (bfsLayer G v 0).ncard = 1 := by rw [bfsLayer_zero, Set.ncard_singleton]
  exact h0 ▸ ncard_bfsLayer_le_bfsWidthFrom G v 0

/-- `bfsWidthFrom G v` is at most the number of vertices of `G`. -/
theorem bfsWidthFrom_le_card [Fintype V] (G : SimpleGraph V) (v : V) :
    bfsWidthFrom G v ≤ Fintype.card V :=
  bfsWidthFrom_le_iff.mpr fun i ↦
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Some layer `i < Fintype.card V` attains `bfsWidthFrom G v`. -/
theorem exists_ncard_bfsLayer_eq_bfsWidthFrom [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ i < Fintype.card V, (bfsLayer G v i).ncard = bfsWidthFrom G v := by
  have hne : (Finset.range (Fintype.card V)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun j ↦ (bfsLayer G v j).ncard)
  exact ⟨i, Finset.mem_range.mp hi, hmax.symm⟩

/-- In a connected graph on at least `2` vertices, some layer `i ≥ 1` attains `bfsWidthFrom G v`. -/
theorem exists_pos_ncard_bfsLayer_eq_bfsWidthFrom [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ∃ i : ℕ, 1 ≤ i ∧ (bfsLayer G v i).ncard = bfsWidthFrom G v := by
  obtain ⟨i, _, hi⟩ := exists_ncard_bfsLayer_eq_bfsWidthFrom G v
  by_cases hi0 : i = 0
  · subst hi0
    have hw1 : bfsWidthFrom G v = 1 := by
      rw [← hi, bfsLayer_zero, Set.ncard_singleton]
    have hne : ∃ w : V, w ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := by
        have hsub : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hwne⟩ := hne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr (hG v w))
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have : v = w := edist_eq_zero_iff.mp hk.symm
      exact hwne this.symm
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hk.symm
    have h1 : ∃ u : V, u ∈ bfsLayer G v 1 := by
      cases p with
      | nil => simp at hp; omega
      | @cons _ b _ hadj _ =>
        refine ⟨b, ?_⟩
        rw [mem_bfsLayer_iff, Nat.cast_one]
        have hle : G.edist v b ≤ 1 := by
          simpa using G.edist_le (Walk.cons hadj Walk.nil)
        have hne0 : G.edist v b ≠ 0 := fun h0 ↦ hadj.ne (edist_eq_zero_iff.mp h0)
        cases hed : G.edist v b with
        | top => rw [hed] at hle; exact absurd hle (by decide)
        | coe m =>
          rw [hed] at hle hne0
          have hm1 : m ≤ 1 := Nat.cast_le.mp hle
          have hm0 : m ≠ 0 := by intro h0; subst h0; exact hne0 rfl
          have : m = 1 := by omega
          subst this; rfl
    obtain ⟨u, hu⟩ := h1
    have hge1 : 1 ≤ (bfsLayer G v 1).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
    have hle1 : (bfsLayer G v 1).ncard ≤ 1 := hw1 ▸ ncard_bfsLayer_le_bfsWidthFrom G v 1
    exact ⟨1, le_rfl, by omega⟩
  · exact ⟨i, by omega, hi⟩

/-- Graph isomorphisms preserve `bfsWidthFrom`. -/
theorem bfsWidthFrom_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : bfsWidthFrom G v = bfsWidthFrom H (e v) := by
  apply le_antisymm
  · rw [bfsWidthFrom_le_iff]
    intro i
    rw [ncard_bfsLayer_iso e v i]
    exact ncard_bfsLayer_le_bfsWidthFrom H (e v) i
  · rw [bfsWidthFrom_le_iff]
    intro i
    rw [← ncard_bfsLayer_iso e v i]
    exact ncard_bfsLayer_le_bfsWidthFrom G v i

/-- The *BFS width* of `G`, denoted $\mathbf{bfsw}(G)$, is $\max_{v \in V} \mathbf{bfsw}(G, v)$
(`main.tex:263-264`). -/
noncomputable def bfsWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v : V ↦ bfsWidthFrom G v

/-- `bfsWidthFrom G v ≤ bfsWidth G` for every vertex `v`. -/
theorem bfsWidthFrom_le_bfsWidth [Fintype V] (G : SimpleGraph V) (v : V) :
    bfsWidthFrom G v ≤ bfsWidth G :=
  Finset.le_sup (f := fun u : V ↦ bfsWidthFrom G u) (Finset.mem_univ v)

/-- Every BFS layer from every root has size at most `bfsWidth G`. -/
theorem ncard_bfsLayer_le_bfsWidth [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) :
    (bfsLayer G v i).ncard ≤ bfsWidth G :=
  (ncard_bfsLayer_le_bfsWidthFrom G v i).trans (bfsWidthFrom_le_bfsWidth G v)

/-- Characterization of upper bounds on `bfsWidth G`. -/
theorem bfsWidth_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    bfsWidth G ≤ k ↔ ∀ (v : V) (i : ℕ), (bfsLayer G v i).ncard ≤ k := by
  constructor
  · intro h v i
    exact (ncard_bfsLayer_le_bfsWidth G v i).trans h
  · intro h
    exact Finset.sup_le fun v _ ↦ bfsWidthFrom_le_iff.mpr (h v)

/-- On a nonempty finite graph, some root `v` attains `bfsWidth G`. -/
theorem exists_bfsWidthFrom_eq_bfsWidth [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, bfsWidthFrom G v = bfsWidth G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun u : V ↦ bfsWidthFrom G u)
  exact ⟨v, hv.symm⟩

/-- On a nonempty finite graph, `1 ≤ bfsWidth G`. -/
theorem one_le_bfsWidth [Fintype V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ bfsWidth G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (one_le_bfsWidthFrom G v).trans (bfsWidthFrom_le_bfsWidth G v)

/-- `bfsWidth G ≤ Fintype.card V`. -/
theorem bfsWidth_le_card [Fintype V] (G : SimpleGraph V) : bfsWidth G ≤ Fintype.card V :=
  Finset.sup_le fun v _ ↦ bfsWidthFrom_le_card G v

/-- Graph isomorphisms preserve `bfsWidth`. -/
theorem bfsWidth_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : bfsWidth G = bfsWidth H := by
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [bfsWidthFrom_iso e v]
    exact bfsWidthFrom_le_bfsWidth H (e v)
  · refine Finset.sup_le fun w _ ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← bfsWidthFrom_iso e v]
    exact bfsWidthFrom_le_bfsWidth G v

/-- The *minimum BFS width* of `G`, denoted $\mathbf{bfsw}_{\min}(G)$, is
$\min_{v \in V} \mathbf{bfsw}(G, v)$ (`main.tex:267-268`). -/
noncomputable def minBfsWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (bfsWidthFrom G))

/-- `minBfsWidth G ≤ bfsWidthFrom G v` for every vertex `v`. -/
theorem minBfsWidth_le_bfsWidthFrom [Fintype V] (G : SimpleGraph V) (v : V) :
    minBfsWidth G ≤ bfsWidthFrom G v :=
  Nat.sInf_le ⟨v, rfl⟩

/-- On a nonempty finite graph, some root `v` attains `minBfsWidth G`. -/
theorem exists_bfsWidthFrom_eq_minBfsWidth [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, bfsWidthFrom G v = minBfsWidth G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Nat.sInf_mem (s := Set.range (bfsWidthFrom G)) ⟨bfsWidthFrom G v₀, v₀, rfl⟩

/-- Characterization of lower bounds on `minBfsWidth G` for nonempty finite graphs. -/
theorem le_minBfsWidth_iff [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ minBfsWidth G ↔ ∀ v : V, k ≤ bfsWidthFrom G v := by
  constructor
  · intro h v
    exact h.trans (minBfsWidth_le_bfsWidthFrom G v)
  · intro h
    obtain ⟨v, hv⟩ := exists_bfsWidthFrom_eq_minBfsWidth G
    exact hv ▸ h v

/-- `minBfsWidth G ≤ bfsWidth G` on every finite graph. -/
theorem minBfsWidth_le_bfsWidth [Fintype V] (G : SimpleGraph V) :
    minBfsWidth G ≤ bfsWidth G := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    exact (minBfsWidth_le_bfsWidthFrom G v).trans (bfsWidthFrom_le_bfsWidth G v)
  · have hEmpty : Set.range (bfsWidthFrom G) = ∅ := by
      ext k
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro v
      exact (hV ⟨v⟩).elim
    simp [minBfsWidth, hEmpty]

/-- On a nonempty finite graph, `1 ≤ minBfsWidth G`. -/
theorem one_le_minBfsWidth [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ minBfsWidth G :=
  le_minBfsWidth_iff.mpr fun v ↦ one_le_bfsWidthFrom G v

/-- Graph isomorphisms preserve `minBfsWidth`. -/
theorem minBfsWidth_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minBfsWidth G = minBfsWidth H := by
  have hr : Set.range (bfsWidthFrom G) = Set.range (bfsWidthFrom H) := by
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨e v, (bfsWidthFrom_iso e v).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨e.symm w, by simpa using bfsWidthFrom_iso e (e.symm w)⟩
  simp [minBfsWidth, hr]

end LayeringAndBfsWidth

section LinearLayoutAndBandwidth

variable {V W : Type*}

/-- The *bandwidth of a linear layout* `π : V ≃ Fin n` of a finite graph `G` is the maximum
value of `|π u - π v|` over all adjacent pairs `u, v` (`main.tex:142-144`). -/
noncomputable def layoutBandwidth [Fintype V] (G : SimpleGraph V) {n : ℕ} (π : V ≃ Fin n) : ℕ := by
  classical
  exact Finset.univ.sup fun p : V × V ↦
    if G.Adj p.1 p.2 then Int.natAbs (((π p.1).val : ℤ) - ((π p.2).val : ℤ)) else 0

/-- Upper-bound characterization of `layoutBandwidth`. -/
theorem layoutBandwidth_le_iff [Fintype V] {G : SimpleGraph V} {n : ℕ} {π : V ≃ Fin n} {k : ℕ} :
    layoutBandwidth G π ≤ k ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ k := by
  classical
  unfold layoutBandwidth
  rw [Finset.sup_le_iff]
  constructor
  · intro h u v hadj
    have hp := h (u, v) (Finset.mem_univ _)
    simpa [hadj] using hp
  · intro h p _
    by_cases hadj : G.Adj p.1 p.2
    · simpa [hadj] using h hadj
    · simp [hadj]

/-- Every edge has length at most `layoutBandwidth G π`. -/
theorem natAbs_sub_le_layoutBandwidth [Fintype V] {G : SimpleGraph V} {n : ℕ} (π : V ≃ Fin n)
    {u v : V} (hadj : G.Adj u v) :
    Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ layoutBandwidth G π :=
  layoutBandwidth_le_iff.mp le_rfl hadj

/-- Lower-bound witness for `layoutBandwidth`. -/
theorem le_layoutBandwidth_of_adj [Fintype V] {G : SimpleGraph V} {n : ℕ} (π : V ≃ Fin n)
    {u v : V} (hadj : G.Adj u v) {k : ℕ}
    (hk : k ≤ Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ))) :
    k ≤ layoutBandwidth G π :=
  hk.trans (natAbs_sub_le_layoutBandwidth π hadj)

/-- Along any walk `w : G.Walk u v`, the layout separation of `u` and `v` is at most
`w.length * layoutBandwidth G π`. -/
theorem natAbs_sub_le_length_mul_layoutBandwidth [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (π : V ≃ Fin n) {u v : V} (w : G.Walk u v) :
    Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ w.length * layoutBandwidth G π := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep : Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) ≤ layoutBandwidth G π :=
      natAbs_sub_le_layoutBandwidth π hadj
    have htri : Int.natAbs (((π a).val : ℤ) - ((π c).val : ℤ)) ≤
        Int.natAbs (((π a).val : ℤ) - ((π b).val : ℤ)) +
          Int.natAbs (((π b).val : ℤ) - ((π c).val : ℤ)) := by
      have : ((π a).val : ℤ) - ((π c).val : ℤ) =
          (((π a).val : ℤ) - ((π b).val : ℤ)) + (((π b).val : ℤ) - ((π c).val : ℤ)) := by omega
      rw [this]
      exact Int.natAbs_add_le _ _
    rw [Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- If `G.edist u v ≤ d`, then `|π u - π v| ≤ d * layoutBandwidth G π`. -/
theorem natAbs_sub_le_mul_layoutBandwidth_of_edist_le [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (π : V ≃ Fin n) {u v : V} {d : ℕ} (hd : G.edist u v ≤ (d : ℕ∞)) :
    Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ d * layoutBandwidth G π := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hd
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hmd : m ≤ d := by
    rw [← hm] at hd
    exact Nat.cast_le.mp hd
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hm.symm
  exact (natAbs_sub_le_length_mul_layoutBandwidth π w).trans
    (by rw [hw]; exact Nat.mul_le_mul_right _ hmd)

/-- Reversing a linear layout preserves `layoutBandwidth`. -/
theorem layoutBandwidth_rev [Fintype V] (G : SimpleGraph V) {n : ℕ} (π : V ≃ Fin n) :
    layoutBandwidth G (π.trans Fin.revPerm) = layoutBandwidth G π := by
  apply le_antisymm
  · rw [layoutBandwidth_le_iff]
    intro u v hadj
    have h := natAbs_sub_le_layoutBandwidth π hadj
    have hu : (π u).val < n := (π u).isLt
    have hv : (π v).val < n := (π v).isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · rw [layoutBandwidth_le_iff]
    intro u v hadj
    have h := natAbs_sub_le_layoutBandwidth (π.trans Fin.revPerm) hadj
    have hu : (π u).val < n := (π u).isLt
    have hv : (π v).val < n := (π v).isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at h
    omega

/-- A simple graph `G` has *bandwidth at most `k`* if there exists a linear layout
`π : V ≃ Fin n` such that every edge has length at most `k` (`main.tex:142-146`). -/
def HasBandwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (π : V ≃ Fin n),
    ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs (((π u).val : ℤ) - ((π v).val : ℤ)) ≤ k

/-- Monotonicity of `HasBandwidthLe` in the bound `k`. -/
theorem HasBandwidthLe.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasBandwidthLe G k₁) : HasBandwidthLe G k₂ :=
  let ⟨n, π, hπ⟩ := h; ⟨n, π, fun _ _ hadj ↦ (hπ hadj).trans hk⟩

/-- Antitonicity of `HasBandwidthLe` under spanning subgraphs. -/
theorem HasBandwidthLe.anti_left {G G' : SimpleGraph V} {k : ℕ} (hGG' : G ≤ G')
    (h : HasBandwidthLe G' k) : HasBandwidthLe G k :=
  let ⟨n, π, hπ⟩ := h; ⟨n, π, fun _ _ hadj ↦ hπ (hGG' hadj)⟩

/-- Every finite graph has bandwidth at most `Fintype.card V`. -/
theorem hasBandwidthLe_card [Fintype V] (G : SimpleGraph V) :
    HasBandwidthLe G (Fintype.card V) :=
  ⟨Fintype.card V, Fintype.equivFin V, fun u v _ ↦ by
    have hu : (Fintype.equivFin V u).val < Fintype.card V := (Fintype.equivFin V u).isLt
    have hv : (Fintype.equivFin V v).val < Fintype.card V := (Fintype.equivFin V v).isLt
    omega⟩

/-- The *bandwidth* $\mathbf{bw}(G)$ of a finite graph `G` is the minimum bandwidth of any of
its linear layouts (`main.tex:145-146`). -/
noncomputable def bandwidth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasBandwidthLe G k}

/-- `bandwidth G ≤ k` if and only if `HasBandwidthLe G k`. -/
theorem bandwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    bandwidth G ≤ k ↔ HasBandwidthLe G k := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨fun h ↦ (Nat.sInf_mem (s := {k : ℕ | HasBandwidthLe G k})
    ⟨Fintype.card V, hasBandwidthLe_card G⟩).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Every finite graph achieves its own bandwidth. -/
theorem hasBandwidthLe_bandwidth [Finite V] (G : SimpleGraph V) :
    HasBandwidthLe G (bandwidth G) :=
  bandwidth_le_iff.mp le_rfl

/-- Lower-bound characterization of `bandwidth G`. -/
theorem le_bandwidth_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ bandwidth G ↔ ∀ m, HasBandwidthLe G m → k ≤ m := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨fun h _ hm ↦ h.trans (bandwidth_le_iff.mpr hm),
    fun h ↦ le_csInf ⟨Fintype.card V, hasBandwidthLe_card G⟩ h⟩

/-- Monotonicity of `bandwidth` under spanning subgraphs. -/
theorem bandwidth_mono [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    bandwidth G ≤ bandwidth G' :=
  bandwidth_le_iff.mpr ((hasBandwidthLe_bandwidth G').anti_left h)

/-- Graph isomorphisms preserve `HasBandwidthLe`. -/
theorem hasBandwidthLe_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    HasBandwidthLe G k ↔ HasBandwidthLe H k := by
  refine ⟨fun ⟨n, π, hπ⟩ ↦ ⟨n, e.symm.toEquiv.trans π, fun u v hadj ↦ ?_⟩,
    fun ⟨n, π, hπ⟩ ↦ ⟨n, e.toEquiv.trans π, fun u v hadj ↦ ?_⟩⟩
  · exact hπ (e.symm.map_adj_iff.mpr hadj)
  · exact hπ (e.map_adj_iff.mpr hadj)

/-- Graph isomorphisms preserve `bandwidth`. -/
theorem bandwidth_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : bandwidth G = bandwidth H :=
  le_antisymm (bandwidth_le_iff.mpr ((hasBandwidthLe_iso e).mpr (hasBandwidthLe_bandwidth H)))
    (bandwidth_le_iff.mpr ((hasBandwidthLe_iso e).mp (hasBandwidthLe_bandwidth G)))

/-- Any linear layout bounds the graph bandwidth `bandwidth G` from above. -/
theorem bandwidth_le_layoutBandwidth [Fintype V] (G : SimpleGraph V) {n : ℕ} (π : V ≃ Fin n) :
    bandwidth G ≤ layoutBandwidth G π :=
  bandwidth_le_iff.mpr ⟨n, π, fun _ _ hadj ↦ natAbs_sub_le_layoutBandwidth π hadj⟩

/-- `HasBandwidthLe G k` holds iff there is a layout `π : V ≃ Fin (Fintype.card V)` of
layout bandwidth at most `k`. -/
theorem hasBandwidthLe_iff_exists_layoutBandwidth_le [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    HasBandwidthLe G k ↔ ∃ π : V ≃ Fin (Fintype.card V), layoutBandwidth G π ≤ k := by
  constructor
  · rintro ⟨n, π, hπ⟩
    have hn : n = Fintype.card V := by
      simpa using (Fintype.card_congr π).symm
    subst hn
    exact ⟨π, layoutBandwidth_le_iff.mpr hπ⟩
  · rintro ⟨π, hπ⟩
    exact bandwidth_le_iff.mp ((bandwidth_le_layoutBandwidth G π).trans hπ)

/-- Every finite graph admits a linear layout achieving its exact bandwidth `bandwidth G`. -/
theorem exists_layoutBandwidth_eq_bandwidth [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), layoutBandwidth G π = bandwidth G := by
  obtain ⟨π, hπ⟩ := hasBandwidthLe_iff_exists_layoutBandwidth_le.mp (hasBandwidthLe_bandwidth G)
  exact ⟨π, le_antisymm hπ (bandwidth_le_layoutBandwidth G π)⟩

/-- Order-preserving compression of a subset of `Fin n`: for any `S : Finset (Fin n)` and
`x, y ∈ S`, their compressed indices differ by at most `|x - y|`. -/
theorem orderIsoOfFin_sub_le {n : ℕ} (S : Finset (Fin n)) (a b : Fin S.card) :
    Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤
      Int.natAbs (((S.orderIsoOfFin rfl a).val.val : ℤ) -
        ((S.orderIsoOfFin rfl b).val.val : ℤ)) := by
  let f := S.orderIsoOfFin rfl
  have hmono : ∀ i j : Fin S.card, i ≤ j → j.val - i.val ≤ (f j).val.val - (f i).val.val := by
    intro i j hij
    have hcard : (Finset.Ioc i j).card ≤ (Finset.Ioc (f i).val (f j).val).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (f x).val) (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_Ioc] at hx ⊢
        exact ⟨f.strictMono hx.1, f.monotone hx.2⟩
      · exact f.injective (Subtype.ext hxy)
    have h1 : (Finset.Ioc i j).card = j.val - i.val := by rw [Fin.card_Ioc]
    have h2 : (Finset.Ioc (f i).val (f j).val).card = (f j).val.val - (f i).val.val := by
      rw [Fin.card_Ioc]
    omega
  rcases le_total a b with hab | hba
  · have h := hmono a b hab
    have hfa : (f a).val ≤ (f b).val := f.monotone hab
    have hle1 : a.val ≤ b.val := hab
    have hle2 : (f a).val.val ≤ (f b).val.val := hfa
    dsimp only [f] at h hle2
    omega
  · have h := hmono b a hba
    have hfa : (f b).val ≤ (f a).val := f.monotone hba
    have hle1 : b.val ≤ a.val := hba
    have hle2 : (f b).val.val ≤ (f a).val.val := hfa
    dsimp only [f] at h hle2
    omega

/-- Strict compression lemma: if `z ∉ S` lies strictly between `f a` and `f b` in `Fin n`,
then `(b - a) + 1 ≤ f b - f a`. -/
theorem orderIsoOfFin_sub_add_one_le_of_notMem_between {n : ℕ} (S : Finset (Fin n))
    {a b : Fin S.card} {z : Fin n} (hz : z ∉ S)
    (hlo : (S.orderIsoOfFin rfl a).val < z) (hhi : z < (S.orderIsoOfFin rfl b).val) :
    (b.val - a.val) + 1 ≤ (S.orderIsoOfFin rfl b).val.val - (S.orderIsoOfFin rfl a).val.val := by
  let f := S.orderIsoOfFin rfl
  have hmemz : z ∈ Finset.Ioc (f a).val (f b).val := Finset.mem_Ioc.mpr ⟨hlo, hhi.le⟩
  have hsub : (Finset.Ioc a b).image (fun x ↦ (f x).val) ⊆
      (Finset.Ioc (f a).val (f b).val).erase z := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_erase, Finset.mem_Ioc]
    rw [Finset.mem_Ioc] at hx
    exact ⟨fun heq ↦ hz (heq ▸ (f x).property), f.strictMono hx.1, f.monotone hx.2⟩
  have hcard1 : ((Finset.Ioc a b).image (fun x ↦ (f x).val)).card = b.val - a.val := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ f.injective (Subtype.ext h)), Fin.card_Ioc]
  have hcard2 : ((Finset.Ioc (f a).val (f b).val).erase z).card =
      ((f b).val.val - (f a).val.val) - 1 := by
    rw [Finset.card_erase_of_mem hmemz, Fin.card_Ioc]
  have hle := Finset.card_le_card hsub
  have hlt_val : (f a).val.val < (f b).val.val := lt_trans hlo hhi
  dsimp only [f] at hcard1 hcard2 hle hlt_val
  omega

/-- Induced subgraphs have bandwidth at most that of the ambient graph. -/
theorem bandwidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    bandwidth (G.induce S) ≤ bandwidth G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨π, hπ⟩ := exists_layoutBandwidth_eq_bandwidth G
  let T : Finset (Fin (Fintype.card V)) := Finset.univ.image (fun x : S ↦ π x.val)
  let e1 : S ≃ T :=
    { toFun := fun x ↦ ⟨π x.val, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ x : S, π x.val = y.val := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
          exact ⟨x, hx⟩
        hy.choose
      left_inv := fun x ↦ by
        have hy : ∃ x' : S, π x'.val = π x.val := ⟨x, rfl⟩
        exact Subtype.ext (π.injective hy.choose_spec)
      right_inv := fun y ↦ by
        have hy : ∃ x : S, π x.val = y.val := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
          exact ⟨x, hx⟩
        exact Subtype.ext hy.choose_spec }
  let πS : S ≃ Fin T.card := e1.trans (T.orderIsoOfFin rfl).symm.toEquiv
  have hle : layoutBandwidth (G.induce S) πS ≤ layoutBandwidth G π := by
    rw [layoutBandwidth_le_iff]
    intro x y hadj
    have hcomp := orderIsoOfFin_sub_le T (πS x) (πS y)
    have hx : (T.orderIsoOfFin rfl (πS x)).val = π x.val := by
      simp [πS, e1]
    have hy : (T.orderIsoOfFin rfl (πS y)).val = π y.val := by
      simp [πS, e1]
    rw [hx, hy] at hcomp
    exact hcomp.trans (natAbs_sub_le_layoutBandwidth π hadj)
  exact (bandwidth_le_layoutBandwidth (G.induce S) πS).trans (hle.trans hπ.le)

end LinearLayoutAndBandwidth

section LocalDensityAndCaterpillar

variable {V : Type*}

/-- The *excluded distance-`d` neighborhood* $N(v, d)$ of `v` in `G` is the set of vertices
distinct from `v` at graph distance at most `d` from `v` (`main.tex:289`). -/
def closedBallExcl (G : SimpleGraph V) (v : V) (d : ℕ) : Set V :=
  {u : V | u ≠ v ∧ G.edist v u ≤ (d : ℕ∞)}

/-- Membership characterization of `closedBallExcl`. -/
@[simp]
lemma mem_closedBallExcl_iff {G : SimpleGraph V} {v u : V} {d : ℕ} :
    u ∈ closedBallExcl G v d ↔ u ≠ v ∧ G.edist v u ≤ (d : ℕ∞) :=
  Iff.rfl

/-- At radius `d = 1`, `closedBallExcl G v 1` is precisely the open neighborhood of `v`. -/
theorem closedBallExcl_one (G : SimpleGraph V) (v : V) :
    closedBallExcl G v 1 = G.neighborSet v := by
  ext u
  simp only [mem_closedBallExcl_iff, mem_neighborSet, Nat.cast_one]
  constructor
  · rintro ⟨hne, hle⟩
    have hne0 : G.edist v u ≠ 0 := fun h0 ↦ hne (edist_eq_zero_iff.mp h0).symm
    cases hed : G.edist v u with
    | top => rw [hed] at hle; exact absurd hle (by decide)
    | coe m =>
      rw [hed] at hle hne0
      have hm1 : m ≤ 1 := Nat.cast_le.mp hle
      have hm0 : m ≠ 0 := by intro h; subst h; exact hne0 rfl
      have hm : m = 1 := by omega
      subst hm
      exact edist_eq_one_iff_adj.mp hed
  · intro hadj
    exact ⟨hadj.ne.symm, by simpa using G.edist_le (Walk.cons hadj Walk.nil)⟩

/-- The *local density* $D(G) = \max_{v \in V, d \ge 1} \lceil |N(v, d)| / (2d) \rceil$
(`main.tex:288-290`). -/
noncomputable def localDensity [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v : V ↦
    (Finset.Icc 1 (Fintype.card V)).sup fun d : ℕ ↦
      ⌈((closedBallExcl G v d).ncard : ℚ) / (2 * (d : ℚ))⌉₊

/-- Every pair `(v, d)` with `1 ≤ d` has `⌈|N(v, d)| / (2d)⌉ ≤ localDensity G`. -/
theorem ceil_closedBallExcl_le_localDensity [Fintype V] (G : SimpleGraph V) (v : V) {d : ℕ}
    (hd : 1 ≤ d) :
    ⌈((closedBallExcl G v d).ncard : ℚ) / (2 * (d : ℚ))⌉₊ ≤ localDensity G := by
  classical
  by_cases hdn : d ≤ Fintype.card V
  · refine le_trans ?_ (Finset.le_sup (f := fun u : V ↦
      (Finset.Icc 1 (Fintype.card V)).sup fun r : ℕ ↦
        ⌈((closedBallExcl G u r).ncard : ℚ) / (2 * (r : ℚ))⌉₊) (Finset.mem_univ v))
    exact Finset.le_sup (f := fun r : ℕ ↦
      ⌈((closedBallExcl G v r).ncard : ℚ) / (2 * (r : ℚ))⌉₊) (Finset.mem_Icc.mpr ⟨hd, hdn⟩)
  · have hcardpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hsub : closedBallExcl G v d ⊆ closedBallExcl G v (Fintype.card V) := by
      intro u ⟨hne, hed⟩
      refine ⟨hne, ?_⟩
      have hne_top : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
      obtain ⟨p, _⟩ := G.exists_walk_of_edist_eq_coe hm.symm
      have hlt : p.toPath.val.length < Fintype.card V := p.toPath.property.length_lt
      exact (G.edist_le p.toPath.val).trans (Nat.cast_le.mpr hlt.le)
    have hnc : (closedBallExcl G v d).ncard ≤ (closedBallExcl G v (Fintype.card V)).ncard :=
      Set.ncard_le_ncard hsub
    have hdiv : ((closedBallExcl G v d).ncard : ℚ) / (2 * (d : ℚ)) ≤
        ((closedBallExcl G v (Fintype.card V)).ncard : ℚ) / (2 * (Fintype.card V : ℚ)) := by
      have hdq : (0 : ℚ) < 2 * (Fintype.card V : ℚ) := by positivity
      have hle_d : (2 * (Fintype.card V : ℚ)) ≤ 2 * (d : ℚ) := by
        have hnat : Fintype.card V ≤ d := Nat.le_of_not_ge hdn
        have : (Fintype.card V : ℚ) ≤ (d : ℚ) := by exact_mod_cast hnat
        linarith
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hnc) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hdq hle_d)
    refine (Nat.ceil_mono hdiv).trans ?_
    refine le_trans ?_ (Finset.le_sup (f := fun u : V ↦
      (Finset.Icc 1 (Fintype.card V)).sup fun r : ℕ ↦
        ⌈((closedBallExcl G u r).ncard : ℚ) / (2 * (r : ℚ))⌉₊) (Finset.mem_univ v))
    exact Finset.le_sup (f := fun r : ℕ ↦
      ⌈((closedBallExcl G v r).ncard : ℚ) / (2 * (r : ℚ))⌉₊)
      (Finset.mem_Icc.mpr ⟨hcardpos, le_rfl⟩)

/-- Upper-bound characterization of `localDensity G`. -/
theorem localDensity_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    localDensity G ≤ k ↔
      ∀ (v : V) (d : ℕ), 1 ≤ d → ⌈((closedBallExcl G v d).ncard : ℚ) / (2 * (d : ℚ))⌉₊ ≤ k := by
  constructor
  · intro h v d hd
    exact (ceil_closedBallExcl_le_localDensity G v hd).trans h
  · intro h
    refine Finset.sup_le fun v _ ↦ Finset.sup_le fun d hd ↦ h v d (Finset.mem_Icc.mp hd).1

/-- A *caterpillar tree* is a tree in which every vertex lies within distance `1` of a central
simple path (`main.tex:294-297`). -/
def IsCaterpillarTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧
      ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y

/-- Characterization of `IsCaterpillarTree`. -/
theorem isCaterpillarTree_iff {G : SimpleGraph V} :
    IsCaterpillarTree G ↔
      G.IsTree ∧
        ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧
          ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y :=
  Iff.rfl

/-- In a tree, the extended distance between the endpoints of any simple path equals the path's
length. -/
theorem edist_eq_length_of_isPath_of_isTree {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : G.edist u v = (p.length : ℕ∞) := by
  classical
  apply le_antisymm
  · exact G.edist_le p
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (edist_ne_top_iff_reachable.mpr (hT.1 u v))
    obtain ⟨r, hr⟩ := G.exists_walk_of_edist_eq_coe hm.symm
    have heq : r.toPath.val = p := (hT.existsUnique_path u v).unique r.toPath.property hp
    have hcard : r.toPath.val.support.toFinset.card ≤ r.support.toFinset.card :=
      Finset.card_le_card fun x hx ↦
        List.mem_toFinset.mpr (Walk.support_toPath_subset_support r (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup r.toPath.property.support_nodup, heq] at hcard
    have h2 := List.toFinset_card_le r.support
    have h3 := Walk.length_support p
    have h4 := Walk.length_support r
    rw [← hm, Nat.cast_le]
    omega

/-- In a caterpillar tree, every vertex of degree at least `2` lies on any dominating walk
(in particular on any central path). -/
theorem mem_central_path_of_two_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {u w : V} {p : G.Walk u w}
    (hcov : ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y)
    {x : V} (hdeg : 2 ≤ G.degree x) : x ∈ p.support := by
  classical
  by_contra hx
  have h1 : ∃ y ∈ p.support, G.Adj x y := (hcov x).resolve_left hx
  obtain ⟨y, hy, hxy⟩ := h1
  have hcard : 2 ≤ (G.neighborFinset x).card := by rwa [card_neighborFinset_eq_degree]
  have hy_mem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
  have hother : ∃ z ∈ G.neighborFinset x, z ≠ y := by
    have : 1 ≤ ((G.neighborFinset x).erase y).card := by
      rw [Finset.card_erase_of_mem hy_mem]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
    exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
  obtain ⟨z, hz_mem, hzy⟩ := hother
  have hxz : G.Adj x z := (mem_neighborFinset G x z).mp hz_mem
  have hcycle : ∀ (t : V) (ht : t ∈ p.support) (q : G.Walk x t),
      q.IsPath → (∀ v ∈ q.support, v = t ∨ v ∉ p.support) → y ≠ t → False := by
    intro t ht q hq hq_out hyt
    obtain ⟨r, hr_path, _⟩ := hT.existsUnique_path y t
    have hr_sub : ∀ v ∈ r.support, v ∈ p.support := by
      let w0 : G.Walk y t := (p.takeUntil y hy).reverse.append (p.takeUntil t ht)
      have hw0_supp : ∀ v ∈ w0.support, v ∈ p.support := by
        intro v hv
        rw [Walk.mem_support_append_iff] at hv
        rcases hv with hv1 | hv2
        · rw [Walk.support_reverse, List.mem_reverse] at hv1
          exact Walk.support_takeUntil_subset_support p hy hv1
        · exact Walk.support_takeUntil_subset_support p ht hv2
      have hreq : r = w0.toPath.val :=
        (hT.existsUnique_path y t).unique hr_path w0.toPath.property
      intro v hv
      rw [hreq] at hv
      exact hw0_supp v (Walk.support_toPath_subset_support w0 hv)
    have hx_not_r : x ∉ r.support := fun hxr ↦ hx (hr_sub x hxr)
    have hpath1 : (Walk.cons hxy r).IsPath := hr_path.cons hx_not_r
    have heq : Walk.cons hxy r = q := (hT.existsUnique_path x t).unique hpath1 hq
    have hy_in_q : y ∈ q.support := by
      rw [← heq, Walk.support_cons]
      exact List.mem_cons_of_mem x r.start_mem_support
    rcases hq_out y hy_in_q with rfl | hny
    · exact hyt rfl
    · exact hny hy
  by_cases hzp : z ∈ p.support
  · exact hcycle z hzp (Walk.cons hxz Walk.nil) (Walk.IsPath.cons Walk.IsPath.nil
      (by simp [hxz.ne]))
      (by
        intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl <;> tauto)
      hzy.symm
  · obtain ⟨y', hy', hzy'⟩ := (hcov z).resolve_left hzp
    by_cases hy'x : y' = x
    · exact hx (hy'x ▸ hy')
    · by_cases hy'y : y' = y
      · rw [hy'y] at hzy'
        have hp1 : (Walk.cons hxy Walk.nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne])
        have hp2 : (Walk.cons hxz (Walk.cons hzy' Walk.nil)).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hzy'.ne])) ?_
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨hxz.ne, hxy.ne⟩
        have heq := (hT.existsUnique_path x y).unique hp1 hp2
        have hlen := congrArg Walk.length heq
        simp at hlen
      · have hq : (Walk.cons hxz (Walk.cons hzy' Walk.nil)).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hzy'.ne])) ?_
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨hxz.ne, fun h ↦ hy'x h.symm⟩
        refine hcycle y' hy' _ hq ?_ (Ne.symm hy'y)
        intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inr hx
        · exact Or.inr hzp
        · exact Or.inl rfl

end LocalDensityAndCaterpillar

section BfsLayeringLayouts

variable {V : Type*}

/-- A linear layout `π : V ≃ Fin n` is a *BFS-layering layout* from `v` if vertices in earlier
BFS layers precede vertices in later BFS layers (`main.tex:335-336`, `main.tex:825-827`). -/
def IsBfsLayeringLayout (G : SimpleGraph V) (v : V) {n : ℕ} (π : V ≃ Fin n) : Prop :=
  ∀ ⦃u w : V⦄, G.edist v u < G.edist v w → π u < π w

/-- A linear layout `π : V ≃ Fin n` is a *reverse BFS-layering layout* from `v` if vertices
in later BFS layers precede vertices in earlier BFS layers (`main.tex:825-827`). -/
def IsReverseBfsLayeringLayout (G : SimpleGraph V) (v : V) {n : ℕ} (π : V ≃ Fin n) : Prop :=
  ∀ ⦃u w : V⦄, G.edist v u < G.edist v w → π w < π u

/-- Characterization of `IsBfsLayeringLayout`. -/
theorem isBfsLayeringLayout_iff {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n} :
    IsBfsLayeringLayout G v π ↔ ∀ ⦃u w : V⦄, G.edist v u < G.edist v w → π u < π w :=
  Iff.rfl

/-- Characterization of `IsReverseBfsLayeringLayout`. -/
theorem isReverseBfsLayeringLayout_iff {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n} :
    IsReverseBfsLayeringLayout G v π ↔ ∀ ⦃u w : V⦄, G.edist v u < G.edist v w → π w < π u :=
  Iff.rfl

/-- Elimination rule for `IsBfsLayeringLayout`. -/
theorem IsBfsLayeringLayout.lt_of_edist_lt {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsBfsLayeringLayout G v π) {u w : V} (hlt : G.edist v u < G.edist v w) :
    π u < π w :=
  hπ hlt

/-- Reversing a BFS-layering layout yields a reverse BFS-layering layout. -/
theorem IsBfsLayeringLayout.rev {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsBfsLayeringLayout G v π) : IsReverseBfsLayeringLayout G v (π.trans Fin.revPerm) := by
  intro u w hlt
  simp only [Equiv.trans_apply, Fin.revPerm_apply]
  exact Fin.rev_lt_rev.mpr (hπ hlt)

/-- Reversing a reverse BFS-layering layout yields a forward BFS-layering layout. -/
theorem IsReverseBfsLayeringLayout.rev {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsReverseBfsLayeringLayout G v π) : IsBfsLayeringLayout G v (π.trans Fin.revPerm) := by
  intro u w hlt
  simp only [Equiv.trans_apply, Fin.revPerm_apply]
  exact Fin.rev_lt_rev.mpr (hπ hlt)

/-- In a BFS-layering layout, the extended distance from `v` is monotone in layout position. -/
theorem IsBfsLayeringLayout.edist_le_of_le {G : SimpleGraph V} {v : V} {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsBfsLayeringLayout G v π) {u w : V} (hle : π u ≤ π w) :
    G.edist v u ≤ G.edist v w := by
  by_contra h
  exact not_lt.mpr hle (hπ (lt_of_not_ge h))

/-- Every finite graph admits a BFS-layering layout from any vertex `v`. -/
theorem exists_isBfsLayeringLayout [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ π : V ≃ Fin (Fintype.card V), IsBfsLayeringLayout G v π := by
  classical
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → ℕ∞ ×ₗ Fin (Fintype.card V) := fun u ↦ toLex (G.edist v u, e0 u)
  have hkey_inj : Function.Injective key := fun a b hab ↦ by
    have h2 : e0 a = e0 b := congrArg (fun p ↦ (ofLex p).2) hab
    exact e0.injective h2
  let S : Finset (ℕ∞ ×ₗ Fin (Fintype.card V)) := Finset.univ.image key
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let e1 : V ≃ S :=
    { toFun := fun u ↦ ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ u : V, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property
          exact ⟨u, hu⟩
        hy.choose
      left_inv := fun u ↦ by
        have hy : ∃ u' : V, key u' = key u := ⟨u, rfl⟩
        exact hkey_inj hy.choose_spec
      right_inv := fun y ↦ by
        have hy : ∃ u : V, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property
          exact ⟨u, hu⟩
        exact Subtype.ext hy.choose_spec }
  let π : V ≃ Fin (Fintype.card V) := e1.trans (S.orderIsoOfFin hScard).symm.toEquiv
  refine ⟨π, fun u w hlt ↦ ?_⟩
  have hk : key u < key w := Prod.Lex.left _ _ hlt
  have hltS : e1 u < e1 w := hk
  exact (S.orderIsoOfFin hScard).symm.strictMono hltS

end BfsLayeringLayouts

end Papers.arxiv_2505_10789
