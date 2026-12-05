module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.TuranBounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex Clique Weight and Extremal Graphs X and Y

This module formalizes the vertex clique weight `c(v)`, the two non-Turán extremal graphs `X`
(the paraglider graph `\overline{P_2 \cup P_3}`) and `Y` (`\overline{P_3}`), and the
sufficiency ("if") direction of the main theorem from *Vertex-Based Localization of Turán's
Theorem* (`arXiv:2504.02806`), proved under standard Lean axioms.

## Main declarations

- `vertexCliqueWeight`: the maximum order `c(v)` of a clique of `G` containing `v`, together
  with basic bounds, clique-number characterization, isomorphism invariance, induced-subgraph
  monotonicity, evaluation on `turanGraph n r`, and monotonicity of `(a - 1) / a`.
- `paragliderGraph`, `IsParagliderGraph`: the 5-vertex paraglider graph
  `X = \overline{P_2 \cup P_3}`, its edge count `7`, clique number `3`, vertex clique weights
  `(3, 3, 3, 2, 3)`, and proof that `X` does not belong to `IsFloorTuranGraph`.
- `pathThreeComplGraph`, `IsPathThreeComplGraph`: the 3-vertex graph `Y = \overline{P_3}`,
  its edge count `1`, clique number `2`, vertex clique weights `(2, 1, 2)`, and proof that `Y`
  does not belong to `IsFloorTuranGraph`.
- `vertexLocalizedBound`, `IsVertexLocalizedExtremal`, `if_extremal`: the vertex-localized
  Turán bound `\frac{n}{2} \sum_{v \in V(G)} \frac{c(v) - 1}{c(v)}` and proof that every graph in
  `IsFloorTuranGraph ∪ {X, Y}` attains equality in its integer floor.

## Source correspondence

- Section 2, Figure 1 & Notation (`c(v)`): `vertexCliqueWeight`, `paragliderGraph`,
  `pathThreeComplGraph`.
- Section 2.2.2: `if_extremal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Vertex Clique Weight `c(v)` -/

/-- The vertex clique weight `c(v)` of a vertex `v` in a finite simple graph `G`, defined as the
maximum number of vertices in a clique of `G` containing `v`. -/
noncomputable def vertexCliqueWeight {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {r : ℕ | ∃ s : Finset V, v ∈ s ∧ G.IsNClique r s}

theorem vertexCliqueWeight_def {V : Type*} (G : SimpleGraph V) (v : V) :
    vertexCliqueWeight G v = sSup {r : ℕ | ∃ s : Finset V, v ∈ s ∧ G.IsNClique r s} :=
  rfl

private lemma vertexCliqueWeight_set_nonempty {V : Type*} (G : SimpleGraph V) (v : V) :
    {r : ℕ | ∃ s : Finset V, v ∈ s ∧ G.IsNClique r s}.Nonempty :=
  ⟨1, {v}, Finset.mem_singleton_self v, isNClique_singleton.mpr rfl⟩

private lemma vertexCliqueWeight_set_bddAbove {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    BddAbove {r : ℕ | ∃ s : Finset V, v ∈ s ∧ G.IsNClique r s} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro r ⟨s, -, hs⟩
  rw [← hs.card_eq]
  exact s.card_le_univ

/-- Every vertex `v` lies in a clique of order `vertexCliqueWeight G v`. -/
theorem exists_isNClique_vertexCliqueWeight {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    ∃ s : Finset V, v ∈ s ∧ G.IsNClique (vertexCliqueWeight G v) s :=
  Nat.sSup_mem (vertexCliqueWeight_set_nonempty G v) (vertexCliqueWeight_set_bddAbove G v)

/-- The vertex clique weight of any vertex in a finite graph is at least `1`. -/
theorem one_le_vertexCliqueWeight {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    1 ≤ vertexCliqueWeight G v :=
  le_csSup (vertexCliqueWeight_set_bddAbove G v)
    ⟨{v}, Finset.mem_singleton_self v, isNClique_singleton.mpr rfl⟩

/-- The vertex clique weight of any vertex in a finite graph is positive. -/
theorem vertexCliqueWeight_pos {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    0 < vertexCliqueWeight G v :=
  one_le_vertexCliqueWeight G v

/-- Any `r`-clique containing `v` witnesses `r ≤ vertexCliqueWeight G v`. -/
theorem le_vertexCliqueWeight_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {s : Finset V} {r : ℕ} (hv : v ∈ s) (hs : G.IsNClique r s) :
    r ≤ vertexCliqueWeight G v :=
  le_csSup (vertexCliqueWeight_set_bddAbove G v) ⟨s, hv, hs⟩

/-- Any clique containing `v` has cardinality at most `vertexCliqueWeight G v`. -/
theorem card_le_vertexCliqueWeight_of_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {s : Finset V} (hv : v ∈ s) (hs : G.IsClique s) :
    #s ≤ vertexCliqueWeight G v :=
  le_vertexCliqueWeight_of_isNClique hv ⟨hs, rfl⟩

/-- The vertex clique weight is bounded above by the clique number `G.cliqueNum`. -/
theorem vertexCliqueWeight_le_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    vertexCliqueWeight G v ≤ G.cliqueNum := by
  refine csSup_le' ?_
  rintro r ⟨s, -, hs⟩
  rw [← hs.card_eq]
  exact hs.isClique.card_le_cliqueNum

/-- The vertex clique weight is bounded above by `Fintype.card V`. -/
theorem vertexCliqueWeight_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexCliqueWeight G v ≤ Fintype.card V :=
  (vertexCliqueWeight_le_cliqueNum G v).trans
    (G.cliqueNum_le_natCard.trans_eq Nat.card_eq_fintype_card)

/-- Every vertex belonging to a maximum clique `C` has weight equal to `G.cliqueNum`. -/
theorem vertexCliqueWeight_eq_cliqueNum_of_isNClique {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V} {v : V}
    (hC : G.IsNClique G.cliqueNum C) (hv : v ∈ C) :
    vertexCliqueWeight G v = G.cliqueNum :=
  le_antisymm (vertexCliqueWeight_le_cliqueNum G v) (le_vertexCliqueWeight_of_isNClique hv hC)

/-- `vertexCliqueWeight G v ≥ 2` if and only if `v` has at least one neighbor in `G`. -/
theorem two_le_vertexCliqueWeight_iff {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    2 ≤ vertexCliqueWeight G v ↔ ∃ w, G.Adj v w := by
  classical
  constructor
  · intro h
    obtain ⟨s, hv, hs⟩ := exists_isNClique_vertexCliqueWeight G v
    have hs1 : 1 < #s := by
      rw [hs.card_eq]
      exact lt_of_lt_of_le (by decide : 1 < 2) h
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hs1 v
    exact ⟨w, hs.isClique hv hw hwv.symm⟩
  · rintro ⟨w, hadj⟩
    have hv : v ∈ ({v, w} : Finset V) := by simp
    have hcl : G.IsNClique 2 ({v, w} : Finset V) := by
      refine ⟨?_, Finset.card_pair hadj.ne⟩
      push_cast
      exact isClique_pair.mpr fun _ ↦ hadj
    exact le_vertexCliqueWeight_of_isNClique hv hcl

/-- `vertexCliqueWeight G v = 1` if and only if `v` is an isolated vertex. -/
theorem vertexCliqueWeight_eq_one_iff {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    vertexCliqueWeight G v = 1 ↔ ∀ w, ¬ G.Adj v w := by
  have h1 : 1 ≤ vertexCliqueWeight G v := one_le_vertexCliqueWeight G v
  have hnot2 : vertexCliqueWeight G v = 1 ↔ ¬ 2 ≤ vertexCliqueWeight G v := by omega
  rw [hnot2, two_le_vertexCliqueWeight_iff]
  push Not
  rfl

/-- Every vertex in the edgeless graph `⊥` has vertex clique weight `1`. -/
@[simp]
theorem vertexCliqueWeight_bot {V : Type*} [Finite V] (v : V) :
    vertexCliqueWeight (⊥ : SimpleGraph V) v = 1 :=
  (vertexCliqueWeight_eq_one_iff ⊥ v).mpr fun _ ↦ not_false

/-- Every vertex in the complete graph `⊤` has vertex clique weight `Fintype.card V`. -/
@[simp]
theorem vertexCliqueWeight_top {V : Type*} [Fintype V] (v : V) :
    vertexCliqueWeight (⊤ : SimpleGraph V) v = Fintype.card V := by
  refine le_antisymm (vertexCliqueWeight_le_card ⊤ v) ?_
  refine le_vertexCliqueWeight_of_isNClique (Finset.mem_univ v) ⟨?_, Finset.card_univ⟩
  push_cast
  exact IsClique.top _

/-- Vertex clique weight is monotone with respect to the subgraph relation `G ≤ H`. -/
theorem vertexCliqueWeight_mono {V : Type*} [Finite V] {G H : SimpleGraph V}
    (hGH : G ≤ H) (v : V) :
    vertexCliqueWeight G v ≤ vertexCliqueWeight H v := by
  obtain ⟨s, hv, hs⟩ := exists_isNClique_vertexCliqueWeight G v
  exact le_vertexCliqueWeight_of_isNClique hv (hs.mono hGH)

private lemma vertexCliqueWeight_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    vertexCliqueWeight G v ≤ vertexCliqueWeight H (e v) := by
  obtain ⟨s, hv, hs⟩ := exists_isNClique_vertexCliqueWeight G v
  have hmap : H.IsNClique (vertexCliqueWeight G v) (s.map e.toEquiv.toEmbedding) := by
    refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    change H.Adj (e a') (e b')
    rw [e.map_adj_iff]
    exact hs.isClique ha' hb' fun h ↦ hab (congrArg e h)
  exact le_vertexCliqueWeight_of_isNClique (Finset.mem_map_of_mem _ hv) hmap

/-- Vertex clique weight is invariant under graph isomorphism. -/
theorem vertexCliqueWeight_congr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    vertexCliqueWeight H (e v) = vertexCliqueWeight G v := by
  refine le_antisymm ?_ (vertexCliqueWeight_le_of_iso e v)
  simpa using vertexCliqueWeight_le_of_iso e.symm (e v)

/-- Passing to an induced subgraph does not increase vertex clique weights. -/
theorem vertexCliqueWeight_induce_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (v : S) :
    vertexCliqueWeight (G.induce S) v ≤ vertexCliqueWeight G v.1 := by
  obtain ⟨s, hv, hs⟩ := exists_isNClique_vertexCliqueWeight (G.induce S) v
  rw [isNClique_induce_iff] at hs
  exact le_vertexCliqueWeight_of_isNClique (Finset.mem_map_of_mem _ hv) hs

/-- For `1 ≤ r ≤ n`, every vertex of `turanGraph n r` has vertex clique weight `r`. -/
theorem vertexCliqueWeight_turanGraph {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (v : Fin n) :
    vertexCliqueWeight (turanGraph n r) v = r := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum (turanGraph n r) v).trans_eq
      (turanGraph_cliqueNum_eq hr hrn)
  · obtain ⟨s, hv, hs⟩ := exists_isNClique_turanGraph_mem hr hrn v
    exact le_vertexCliqueWeight_of_isNClique hv hs

/-- For `1 ≤ a`, `((a : ℝ) - 1) / a` is nonnegative. -/
theorem sub_one_div_nonneg {a : ℕ} (ha : 1 ≤ a) :
    (0 : ℝ) ≤ ((a : ℝ) - 1) / a := by
  have ha_ge : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  positivity

/-- Monotonicity of `a ↦ (a - 1) / a` on positive natural numbers. -/
theorem sub_one_div_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) - 1) / a ≤ ((b : ℝ) - 1) / b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (ha.trans hab))
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ ha_pos hb_pos]
  nlinarith

/-- Strict monotonicity of `a ↦ (a - 1) / a` on positive natural numbers. -/
theorem sub_one_div_lt_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ((a : ℝ) - 1) / a < ((b : ℝ) - 1) / b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (ha.trans hab.le))
  have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  rw [div_lt_div_iff₀ ha_pos hb_pos]
  nlinarith

/-! ### 2. The Paraglider Graph `X = \overline{P_2 \cup P_3}` -/

/-- The 5-vertex paraglider graph `X = \overline{P_2 \cup P_3}`, defined as the complement of the
disjoint union of `pathGraph 2` and `pathGraph 3`. -/
def paragliderGraph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (pathGraph 2 ⊕g pathGraph 3)ᶜ

instance : DecidableRel paragliderGraph.Adj
  | .inl a, .inl b =>
    decidable_of_iff' (a ≠ b ∧ ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
      (by simp [paragliderGraph, pathGraph_adj])
  | .inl _, .inr _ => isTrue (by simp [paragliderGraph])
  | .inr _, .inl _ => isTrue (by simp [paragliderGraph])
  | .inr a, .inr b =>
    decidable_of_iff' (a ≠ b ∧ ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
      (by simp [paragliderGraph, pathGraph_adj])

theorem paragliderGraph_adj {u v : Fin 2 ⊕ Fin 3} :
    paragliderGraph.Adj u v ↔ u ≠ v ∧ ¬ (pathGraph 2 ⊕g pathGraph 3).Adj u v := by
  simp [paragliderGraph]

/-- `paragliderGraph` has `7` edges. -/
theorem card_edgeFinset_paragliderGraph :
    #paragliderGraph.edgeFinset = 7 := by
  decide

private lemma paragliderGraph_cliqueFree_four : paragliderGraph.CliqueFree 4 := by
  intro s hs
  revert s
  decide

/-- The clique number of `paragliderGraph` is `3`. -/
theorem paragliderGraph_cliqueNum :
    paragliderGraph.cliqueNum = 3 := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨s, hs⟩ := paragliderGraph.exists_isNClique_cliqueNum
    have hsub : 4 ≤ #s := hs.card_eq.symm ▸ hlt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsub
    exact paragliderGraph_cliqueFree_four t ⟨hs.isClique.subset ht_sub, ht_card⟩
  · have hcl : paragliderGraph.IsNClique 3 ({Sum.inl 0, Sum.inr 0, Sum.inr 2} : Finset _) := by
      decide
    simpa [hcl.card_eq] using hcl.isClique.card_le_cliqueNum

/-- Each vertex `Sum.inl i` of `paragliderGraph` has vertex clique weight `3`. -/
theorem vertexCliqueWeight_paragliderGraph_inl (i : Fin 2) :
    vertexCliqueWeight paragliderGraph (Sum.inl i) = 3 := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum paragliderGraph _).trans_eq paragliderGraph_cliqueNum
  · fin_cases i
    · have hcl : paragliderGraph.IsNClique 3
          ({Sum.inl 0, Sum.inr 0, Sum.inr 2} : Finset _) := by decide
      exact le_vertexCliqueWeight_of_isNClique (by simp) hcl
    · have hcl : paragliderGraph.IsNClique 3
          ({Sum.inl 1, Sum.inr 0, Sum.inr 2} : Finset _) := by decide
      exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- Vertex `Sum.inr 0` of `paragliderGraph` has vertex clique weight `3`. -/
theorem vertexCliqueWeight_paragliderGraph_inr_zero :
    vertexCliqueWeight paragliderGraph (Sum.inr 0) = 3 := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum paragliderGraph _).trans_eq paragliderGraph_cliqueNum
  · have hcl : paragliderGraph.IsNClique 3
        ({Sum.inl 0, Sum.inr 0, Sum.inr 2} : Finset _) := by decide
    exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- Vertex `Sum.inr 1` of `paragliderGraph` has vertex clique weight `2`. -/
theorem vertexCliqueWeight_paragliderGraph_inr_one :
    vertexCliqueWeight paragliderGraph (Sum.inr 1) = 2 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le' ?_
    rintro r ⟨s, hv, hcl, rfl⟩
    revert s
    decide
  · have hcl : paragliderGraph.IsNClique 2 ({Sum.inr 1, Sum.inl 0} : Finset _) := by decide
    exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- Vertex `Sum.inr 2` of `paragliderGraph` has vertex clique weight `3`. -/
theorem vertexCliqueWeight_paragliderGraph_inr_two :
    vertexCliqueWeight paragliderGraph (Sum.inr 2) = 3 := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum paragliderGraph _).trans_eq paragliderGraph_cliqueNum
  · have hcl : paragliderGraph.IsNClique 3
        ({Sum.inl 0, Sum.inr 0, Sum.inr 2} : Finset _) := by decide
    exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- A finite simple graph `G` is a paraglider graph if it is isomorphic to `paragliderGraph`. -/
def IsParagliderGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g paragliderGraph)

theorem isParagliderGraph_def {V : Type*} (G : SimpleGraph V) :
    IsParagliderGraph G ↔ Nonempty (G ≃g paragliderGraph) :=
  Iff.rfl

@[simp, grind =]
theorem isParagliderGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsParagliderGraph G ↔ Nonempty (G ≃g paragliderGraph) :=
  Iff.rfl

/-- `IsParagliderGraph` is preserved under graph isomorphism. -/
theorem IsParagliderGraph.congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsParagliderGraph G → IsParagliderGraph H := by
  rintro ⟨f⟩
  exact ⟨e.symm.trans f⟩

theorem Iso.isParagliderGraph_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsParagliderGraph G ↔ IsParagliderGraph H :=
  ⟨IsParagliderGraph.congr e, IsParagliderGraph.congr e.symm⟩

/-- Every graph isomorphic to `paragliderGraph` has `5` vertices. -/
theorem IsParagliderGraph.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsParagliderGraph G) : Fintype.card V = 5 := by
  rcases hG with ⟨e⟩
  simpa using e.card_eq

/-- Every graph isomorphic to `paragliderGraph` has `7` edges. -/
theorem IsParagliderGraph.card_edgeFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsParagliderGraph G) : #G.edgeFinset = 7 := by
  rcases hG with ⟨e⟩
  rw [e.card_edgeFinset_eq, card_edgeFinset_paragliderGraph]

/-- `paragliderGraph` does not belong to `IsFloorTuranGraph`. -/
theorem not_isFloorTuranGraph_paragliderGraph :
    ¬ IsFloorTuranGraph paragliderGraph := by
  intro hFTG
  obtain ⟨r, hr1, hr5, ⟨e⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
  have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
  rw [hcard] at hr5 e
  have hr_eq : r = 3 := by
    have hv := vertexCliqueWeight_congr e (Sum.inl 0)
    rw [vertexCliqueWeight_turanGraph hr1 hr5, vertexCliqueWeight_paragliderGraph_inl] at hv
    exact hv
  subst hr_eq
  have hedge := e.card_edgeFinset_eq
  rw [card_edgeFinset_paragliderGraph] at hedge
  have hturan_edges : #(turanGraph 5 3).edgeFinset = 8 := by decide
  omega

/-- No paraglider graph belongs to `IsFloorTuranGraph`. -/
theorem IsParagliderGraph.not_isFloorTuranGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsParagliderGraph G) : ¬ IsFloorTuranGraph G := by
  rcases hG with ⟨e⟩
  intro hFTG
  exact not_isFloorTuranGraph_paragliderGraph (hFTG.congr e)

/-! ### 3. The Graph `Y = \overline{P_3}` -/

/-- The 3-vertex graph `Y = \overline{P_3}`, defined as the complement of `pathGraph 3`. -/
def pathThreeComplGraph : SimpleGraph (Fin 3) :=
  (pathGraph 3)ᶜ

instance : DecidableRel pathThreeComplGraph.Adj :=
  fun a b ↦ decidable_of_iff' (a ≠ b ∧ ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
    (by simp [pathThreeComplGraph, pathGraph_adj])

theorem pathThreeComplGraph_adj {u v : Fin 3} :
    pathThreeComplGraph.Adj u v ↔ u ≠ v ∧ ¬ (pathGraph 3).Adj u v := by
  simp [pathThreeComplGraph]

/-- `pathThreeComplGraph` has `1` edge. -/
theorem card_edgeFinset_pathThreeComplGraph :
    #pathThreeComplGraph.edgeFinset = 1 := by
  decide

private lemma pathThreeComplGraph_cliqueFree_three : pathThreeComplGraph.CliqueFree 3 := by
  intro s hs
  revert s
  decide

/-- The clique number of `pathThreeComplGraph` is `2`. -/
theorem pathThreeComplGraph_cliqueNum :
    pathThreeComplGraph.cliqueNum = 2 := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨s, hs⟩ := pathThreeComplGraph.exists_isNClique_cliqueNum
    have hsub : 3 ≤ #s := hs.card_eq.symm ▸ hlt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsub
    exact pathThreeComplGraph_cliqueFree_three t ⟨hs.isClique.subset ht_sub, ht_card⟩
  · have hcl : pathThreeComplGraph.IsNClique 2 ({0, 2} : Finset (Fin 3)) := by decide
    simpa [hcl.card_eq] using hcl.isClique.card_le_cliqueNum

/-- Vertex `0` of `pathThreeComplGraph` has vertex clique weight `2`. -/
theorem vertexCliqueWeight_pathThreeComplGraph_zero :
    vertexCliqueWeight pathThreeComplGraph 0 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum pathThreeComplGraph 0).trans_eq
      pathThreeComplGraph_cliqueNum
  · have hcl : pathThreeComplGraph.IsNClique 2 ({0, 2} : Finset (Fin 3)) := by decide
    exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- Vertex `1` of `pathThreeComplGraph` has vertex clique weight `1`. -/
theorem vertexCliqueWeight_pathThreeComplGraph_one :
    vertexCliqueWeight pathThreeComplGraph 1 = 1 := by
  rw [vertexCliqueWeight_eq_one_iff]
  intro w
  fin_cases w <;> decide

/-- Vertex `2` of `pathThreeComplGraph` has vertex clique weight `2`. -/
theorem vertexCliqueWeight_pathThreeComplGraph_two :
    vertexCliqueWeight pathThreeComplGraph 2 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (vertexCliqueWeight_le_cliqueNum pathThreeComplGraph 2).trans_eq
      pathThreeComplGraph_cliqueNum
  · have hcl : pathThreeComplGraph.IsNClique 2 ({0, 2} : Finset (Fin 3)) := by decide
    exact le_vertexCliqueWeight_of_isNClique (by simp) hcl

/-- A finite simple graph `G` is isomorphic to `Y = \overline{P_3}` if
`G ≃g pathThreeComplGraph`. -/
def IsPathThreeComplGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g pathThreeComplGraph)

theorem isPathThreeComplGraph_def {V : Type*} (G : SimpleGraph V) :
    IsPathThreeComplGraph G ↔ Nonempty (G ≃g pathThreeComplGraph) :=
  Iff.rfl

@[simp, grind =]
theorem isPathThreeComplGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsPathThreeComplGraph G ↔ Nonempty (G ≃g pathThreeComplGraph) :=
  Iff.rfl

/-- `IsPathThreeComplGraph` is preserved under graph isomorphism. -/
theorem IsPathThreeComplGraph.congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsPathThreeComplGraph G → IsPathThreeComplGraph H := by
  rintro ⟨f⟩
  exact ⟨e.symm.trans f⟩

theorem Iso.isPathThreeComplGraph_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsPathThreeComplGraph G ↔ IsPathThreeComplGraph H :=
  ⟨IsPathThreeComplGraph.congr e, IsPathThreeComplGraph.congr e.symm⟩

/-- Every graph isomorphic to `pathThreeComplGraph` has `3` vertices. -/
theorem IsPathThreeComplGraph.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPathThreeComplGraph G) : Fintype.card V = 3 := by
  rcases hG with ⟨e⟩
  simpa using e.card_eq

/-- Every graph isomorphic to `pathThreeComplGraph` has `1` edge. -/
theorem IsPathThreeComplGraph.card_edgeFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsPathThreeComplGraph G) : #G.edgeFinset = 1 := by
  rcases hG with ⟨e⟩
  rw [e.card_edgeFinset_eq, card_edgeFinset_pathThreeComplGraph]

/-- `pathThreeComplGraph` does not belong to `IsFloorTuranGraph`. -/
theorem not_isFloorTuranGraph_pathThreeComplGraph :
    ¬ IsFloorTuranGraph pathThreeComplGraph := by
  intro hFTG
  obtain ⟨r, hr1, hr3, ⟨e⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hcard] at hr3 e
  have hr_eq : r = 2 := by
    have hv := vertexCliqueWeight_congr e 0
    rw [vertexCliqueWeight_turanGraph hr1 hr3, vertexCliqueWeight_pathThreeComplGraph_zero] at hv
    exact hv
  subst hr_eq
  have hedge := e.card_edgeFinset_eq
  rw [card_edgeFinset_pathThreeComplGraph] at hedge
  have hturan_edges : #(turanGraph 3 2).edgeFinset = 2 := by decide
  omega

/-- No graph isomorphic to `\overline{P_3}` belongs to `IsFloorTuranGraph`. -/
theorem IsPathThreeComplGraph.not_isFloorTuranGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPathThreeComplGraph G) : ¬ IsFloorTuranGraph G := by
  rcases hG with ⟨e⟩
  intro hFTG
  exact not_isFloorTuranGraph_pathThreeComplGraph (hFTG.congr e)

/-! ### 4. Vertex-Localized Bound and Sufficiency -/

/-- The vertex-localized Turán bound `\frac{n}{2} \sum_{v \in V(G)} \frac{c(v) - 1}{c(v)}`. -/
noncomputable def vertexLocalizedBound {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (Fintype.card V : ℝ) / 2 *
    ∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)

theorem vertexLocalizedBound_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    vertexLocalizedBound G =
      (Fintype.card V : ℝ) / 2 *
        ∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) :=
  rfl

/-- `vertexLocalizedBound G` is always nonnegative. -/
theorem vertexLocalizedBound_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ vertexLocalizedBound G := by
  rw [vertexLocalizedBound_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (N := ℝ) fun v _ ↦ ?_)
  exact sub_one_div_nonneg (one_le_vertexCliqueWeight G v)

/-- `vertexLocalizedBound` is invariant under graph isomorphism. -/
theorem vertexLocalizedBound_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    vertexLocalizedBound H = vertexLocalizedBound G := by
  simp only [vertexLocalizedBound_def, e.card_eq]
  congr 1
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  simp [vertexCliqueWeight_congr e v]

/-- Evaluation of `vertexLocalizedBound` on `turanGraph n r` for `1 ≤ r ≤ n`. -/
theorem vertexLocalizedBound_turanGraph {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    vertexLocalizedBound (turanGraph n r) =
      ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
  rw [vertexLocalizedBound_def, Fintype.card_fin]
  have hsum :
      (∑ v : Fin n,
        ((vertexCliqueWeight (turanGraph n r) v : ℝ) - 1) /
          (vertexCliqueWeight (turanGraph n r) v : ℝ)) =
      (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) := by
    simp [vertexCliqueWeight_turanGraph hr hrn]
  rw [hsum]
  ring

/-- Evaluation of `vertexLocalizedBound` on the paraglider graph `X`. -/
theorem vertexLocalizedBound_paragliderGraph :
    vertexLocalizedBound paragliderGraph = 95 / 12 := by
  rw [vertexLocalizedBound_def]
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) = 5 := by norm_num
  rw [hcard, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [vertexCliqueWeight_paragliderGraph_inl 0, vertexCliqueWeight_paragliderGraph_inl 1,
    vertexCliqueWeight_paragliderGraph_inr_zero, vertexCliqueWeight_paragliderGraph_inr_one,
    vertexCliqueWeight_paragliderGraph_inr_two]
  norm_num

/-- Evaluation of `vertexLocalizedBound` on `Y = \overline{P_3}`. -/
theorem vertexLocalizedBound_pathThreeComplGraph :
    vertexLocalizedBound pathThreeComplGraph = 3 / 2 := by
  rw [vertexLocalizedBound_def]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard, Fin.sum_univ_three]
  rw [vertexCliqueWeight_pathThreeComplGraph_zero, vertexCliqueWeight_pathThreeComplGraph_one,
    vertexCliqueWeight_pathThreeComplGraph_two]
  norm_num

/-- A finite simple graph `G` is extremal for the vertex-localized Turán bound when
`|E(G)| = \lfloor \frac{n}{2} \sum_{v \in V(G)} \frac{c(v) - 1}{c(v)} \rfloor`. -/
def IsVertexLocalizedExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (G.edgeFinset.card : ℤ) = Int.floor (vertexLocalizedBound G)

theorem isVertexLocalizedExtremal_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsVertexLocalizedExtremal G ↔
      (G.edgeFinset.card : ℤ) = Int.floor (vertexLocalizedBound G) :=
  Iff.rfl

@[simp, grind =]
theorem isVertexLocalizedExtremal_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsVertexLocalizedExtremal G ↔
      (G.edgeFinset.card : ℤ) = Int.floor (vertexLocalizedBound G) :=
  Iff.rfl

/-- `IsVertexLocalizedExtremal` is preserved under graph isomorphism. -/
theorem IsVertexLocalizedExtremal.congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsVertexLocalizedExtremal G → IsVertexLocalizedExtremal H := by
  rw [isVertexLocalizedExtremal_iff, isVertexLocalizedExtremal_iff,
    vertexLocalizedBound_congr e, ← e.card_edgeFinset_eq]
  exact id

theorem Iso.isVertexLocalizedExtremal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsVertexLocalizedExtremal G ↔ IsVertexLocalizedExtremal H :=
  ⟨IsVertexLocalizedExtremal.congr e, IsVertexLocalizedExtremal.congr e.symm⟩

/-- The paraglider graph `X = \overline{P_2 \cup P_3}` attains equality in the
vertex-localized Turán bound. -/
theorem isVertexLocalizedExtremal_paragliderGraph :
    IsVertexLocalizedExtremal paragliderGraph := by
  rw [isVertexLocalizedExtremal_iff, card_edgeFinset_paragliderGraph,
    vertexLocalizedBound_paragliderGraph]
  have hfloor : Int.floor ((95 : ℝ) / 12) = 7 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  simpa using hfloor.symm

/-- The graph `Y = \overline{P_3}` attains equality in the vertex-localized Turán bound. -/
theorem isVertexLocalizedExtremal_pathThreeComplGraph :
    IsVertexLocalizedExtremal pathThreeComplGraph := by
  rw [isVertexLocalizedExtremal_iff, card_edgeFinset_pathThreeComplGraph,
    vertexLocalizedBound_pathThreeComplGraph]
  have hfloor : Int.floor ((3 : ℝ) / 2) = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  simpa using hfloor.symm

/-- Every graph in the floor-Turán extremal class `IsFloorTuranGraph` attains equality in the
vertex-localized Turán bound. -/
theorem isVertexLocalizedExtremal_of_isFloorTuranGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsFloorTuranGraph G) :
    IsVertexLocalizedExtremal G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [isVertexLocalizedExtremal_iff, vertexLocalizedBound_def, Fintype.card_eq_zero]
    have hempty : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hempty]
  · obtain ⟨r, hr1, hrn, ⟨e⟩, hp⟩ := isFloorTuranGraph_iff_exists_le.mp hG
    refine IsVertexLocalizedExtremal.congr e.symm ?_
    rw [isVertexLocalizedExtremal_iff, vertexLocalizedBound_turanGraph hr1 hrn]
    have hr0 : 0 < r := Nat.zero_lt_of_lt hr1
    have hedge : #(turanGraph (Fintype.card V) r).edgeFinset =
        turanNumber (Fintype.card V) r := by
      simp
    rw [hedge, turanNumber_eq_intFloor_iff hr0]
    exact hp

/-- **Sufficiency ("if" direction) of the main theorem**: every finite simple graph
belonging to `𝒮 ∪ {X, Y}` (`IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G`)
attains equality in the vertex-localized Turán bound. -/
theorem if_extremal {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G) :
    IsVertexLocalizedExtremal G := by
  rcases h with hFTG | hX | hY
  · exact isVertexLocalizedExtremal_of_isFloorTuranGraph hFTG
  · rcases hX with ⟨e⟩
    exact isVertexLocalizedExtremal_paragliderGraph.congr e.symm
  · rcases hY with ⟨e⟩
    exact isVertexLocalizedExtremal_pathThreeComplGraph.congr e.symm

end Papers.arxiv_2504_02806
