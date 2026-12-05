module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Subhra Hazra, Frank den Hollander,
   Nelly Litvak, Azadeh Parvaneh, "The friendship paradox for trees", arXiv:2505.21774,
   https://arxiv.org/abs/2505.21774, DOI: https://doi.org/10.1214/26-ejp1575. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21774.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Friendship Paradox on Finite Trees

This module formalizes the finite-tree results of R. S. Hazra, F. den Hollander, N. Litvak,
and A. Parvaneh, *"The friendship paradox for trees"* (`arXiv:2505.21774`):

1. **Leaves**: in any finite tree on at least `3` vertices, every leaf (`degree = 1`) is positive
   (`leaf_isPositive_of_three_le_card`).
2. **Paths and trees of maximum degree at most `2`**: exact vertex-type classification for
   `pathGraph n` (`pathGraph_vertexType_le_two`, `pathGraph_vertexType_three`,
   `pathGraph_vertexType_four_le`, `pathGraph_posCount_sub_negCount`) and transfer via
   `SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two` to all finite trees with
   maximum degree at most `2` (`tree_of_degree_le_two_posCount_sub_negCount`).
3. **Counterexample to the source branching inequality**: the `6`-vertex double star
   `doubleStarGraph` (`0~1, 0~2, 0~3, 3~4, 3~5`) is a finite tree with `posCount = 4` and
   `negCount = 2` (`posCount - negCount = 2`), refuting the claimed lower bound
   `1 + ∑_{d_u ≥ 3} (d_u - 2) = 3` (`thm_finiteTrees_source_counterexample`).
4. **Repaired sharp branching lower bounds and universal significance**: every finite tree with a
   branching point satisfies `2 + ∑_{d_u ≥ 3} (d_u - 3) ≤ posCount - negCount`
   (`branchingTree_posCount_sub_negCount_ge`) and `1 + (d_r - 2) ≤ posCount - negCount`
   (`branchingTree_posCount_sub_negCount_ge_max`), hence is strictly significant
   (`isStrictlySignificantTree_of_exists_isBranchingPoint`); consequently every finite tree is
   significant (`finiteTree_isSignificant`).

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_21774

open Finset SimpleGraph

/-! ### 1. Isomorphism invariance of finite-graph vertex types and counts -/

section IsoTransfer

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Graph isomorphisms preserve `friendshipBias`. -/
theorem friendshipBias_iso (f : G ≃g G') (u : V) :
    friendshipBias G' (f u) = friendshipBias G u := by
  have hdeg : G'.degree (f u) = G.degree u := f.degree_eq u
  by_cases h0 : G.degree u = 0
  · have h0' : G'.degree (f u) = 0 := hdeg.trans h0
    rw [friendshipBias_of_degree_eq_zero G' h0', friendshipBias_of_degree_eq_zero G h0]
  · have hpos : 0 < G.degree u := Nat.pos_of_ne_zero h0
    have hpos' : 0 < G'.degree (f u) := by omega
    rw [friendshipBias_of_degree_pos G' hpos', friendshipBias_of_degree_pos G hpos, hdeg]
    have hsum : ∑ w ∈ G'.neighborFinset (f u), (G'.degree w : ℝ) =
        ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by
      symm
      refine Finset.sum_bij (fun v _ ↦ f v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_neighborFinset] at hv ⊢
        exact f.map_rel_iff.mpr hv
      · intro v₁ _ v₂ _ h
        exact f.injective h
      · intro w hw
        refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
        rw [mem_neighborFinset] at hw ⊢
        exact f.map_rel_iff.mp (by simpa using hw)
      · intro v _
        rw [f.degree_eq v]
    rw [hsum]

/-- Graph isomorphisms preserve `vertexType`. -/
theorem vertexType_iso (f : G ≃g G') (u : V) :
    vertexType G' (f u) = vertexType G u := by
  rw [vertexType_def, vertexType_def, friendshipBias_iso]

/-- Graph isomorphisms preserve `typeCount`. -/
theorem typeCount_iso (f : G ≃g G') (χ : VertexType) :
    typeCount G' χ = typeCount G χ := by
  rw [typeCount_def, typeCount_def]
  symm
  refine Finset.card_bij (fun u _ ↦ f u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [vertexType_iso]
  · intro u₁ _ u₂ _ h
    exact f.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← vertexType_iso f (f.symm w), f.apply_symm_apply]
    exact hw

/-- Graph isomorphisms preserve `posCount`. -/
theorem posCount_iso (f : G ≃g G') : posCount G' = posCount G := by
  simp [posCount_def, typeCount_iso f]

/-- Graph isomorphisms preserve `negCount`. -/
theorem negCount_iso (f : G ≃g G') : negCount G' = negCount G := by
  simp [negCount_def, typeCount_iso f]

/-- Graph isomorphisms preserve `neutralCount`. -/
theorem neutralCount_iso (f : G ≃g G') : neutralCount G' = neutralCount G := by
  simp [neutralCount_def, typeCount_iso f]

end IsoTransfer

/-! ### 2. Leaves in finite trees -/

section Leaves

private lemma degree_pos_of_isTree_of_two_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) (u : V) :
    1 ≤ G.degree u := by
  by_contra hlt
  have h0 : G.degree u = 0 := by omega
  have hne_exists : ∃ w : V, w ≠ u := by
    by_contra hno
    push Not at hno
    have hcard1 : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ, Finset.card_le_one]
      intro a _ b _
      rw [hno a, hno b]
    omega
  obtain ⟨w, hwu⟩ := hne_exists
  obtain ⟨p⟩ := hG.connected u w
  have hnot_nil : ¬p.Nil := Walk.not_nil_of_ne hwu.symm
  have hadj : G.Adj u p.snd := p.adj_snd hnot_nil
  have hmem : p.snd ∈ G.neighborFinset u := (mem_neighborFinset G u p.snd).mpr hadj
  have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨p.snd, hmem⟩
  rw [card_neighborFinset_eq_degree] at hpos
  omega

private lemma mem_pair_of_walk_of_closed {V : Type*} (G : SimpleGraph V) {u v : V}
    (hclosed : ∀ x y : V, (x = u ∨ x = v) → G.Adj x y → (y = u ∨ y = v))
    {a b : V} (p : G.Walk a b) (ha : a = u ∨ a = v) :
    b = u ∨ b = v := by
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)

/-- In any finite tree on at least three vertices, every leaf is positive. -/
theorem leaf_isPositive_of_three_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {u : V} (hu : G.degree u = 1) :
    vertexType G u = .pos := by
  classical
  have hcard_nb : (G.neighborFinset u).card = 1 := by
    rw [card_neighborFinset_eq_degree, hu]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_nb
  have hv_mem : v ∈ G.neighborFinset u := by rw [hv]; exact Finset.mem_singleton_self v
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv_mem
  have hv1 : 1 ≤ G.degree v := degree_pos_of_isTree_of_two_le G hG (by omega) v
  have hv2 : 2 ≤ G.degree v := by
    by_contra hlt
    have hv_eq : G.degree v = 1 := by omega
    have hcard_v : (G.neighborFinset v).card = 1 := by
      rw [card_neighborFinset_eq_degree, hv_eq]
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
    have hsing_v : G.neighborFinset v = {u} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_v
      rw [hw] at hu_mem
      rw [hw, Finset.mem_singleton.mp hu_mem]
    have hclosed : ∀ x y : V, (x = u ∨ x = v) → G.Adj x y → (y = u ∨ y = v) := by
      rintro x y (hx | hx) hxy
      · rw [hx] at hxy
        have hy : y ∈ G.neighborFinset u := (mem_neighborFinset G u y).mpr hxy
        rw [hv, Finset.mem_singleton] at hy
        exact Or.inr hy
      · rw [hx] at hxy
        have hy : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr hxy
        rw [hsing_v, Finset.mem_singleton] at hy
        exact Or.inl hy
    have hw_ex : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
        intro w _
        by_cases hwu : w = u
        · simp [hwu]
        · have hwv := hno w hwu
          simp [hwv]
      have hle : Fintype.card V ≤ ({u, v} : Finset V).card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card hsub
      have hle2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hwu, hwv⟩ := hw_ex
    obtain ⟨p⟩ := hG.connected u w
    rcases mem_pair_of_walk_of_closed G hclosed p (Or.inl rfl) with rfl | rfl
    · exact hwu rfl
    · exact hwv rfl
  exact vertexType_of_degree_eq_one_of_two_le G hu huv hv2

end Leaves

/-! ### 3. Path graphs and finite trees with maximum degree at most `2` -/

section Paths

private lemma pathGraph_neighborFinset_one (u : Fin 1) :
    (pathGraph 1).neighborFinset u = ∅ := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.notMem_empty, iff_false, not_or]
  omega

private lemma pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_interior {n : ℕ} (u : Fin n) (hu0 : 0 < u.val)
    (hun : u.val + 1 < n) :
    (pathGraph n).neighborFinset u = {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma pathGraph_degree_eq {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (pathGraph n).degree u = if u.val = 0 ∨ u.val + 1 = n then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h0 : u.val = 0
  · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [hu, pathGraph_neighborFinset_zero hn, Finset.card_singleton]
    simp
  · by_cases hlast : u.val + 1 = n
    · have hu : u = ⟨n - 1, by omega⟩ := Fin.ext (show u.val = n - 1 by omega)
      rw [hu, pathGraph_neighborFinset_last hn, Finset.card_singleton]
      simp [show n - 1 + 1 = n by omega]
    · have hu0 : 0 < u.val := Nat.pos_of_ne_zero h0
      have hun : u.val + 1 < n := by omega
      rw [pathGraph_neighborFinset_interior u hu0 hun, Finset.card_pair]
      · simp [h0, hlast]
      · intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega

/-- Every vertex of a path graph on at most two vertices is neutral. -/
theorem pathGraph_vertexType_le_two {n : ℕ} (hn : n ≤ 2) (u : Fin n) :
    vertexType (pathGraph n) u = .neutral := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · have : n = 0 := by omega
    subst this
    exact Fin.elim0 u
  · have hdeg : (pathGraph 1).degree u = 0 := by
      rw [← card_neighborFinset_eq_degree, pathGraph_neighborFinset_one u, Finset.card_empty]
    rw [vertexType_eq_neutral_iff]
    exact Or.inl hdeg
  · have hn2 : n = 2 := by omega
    subst hn2
    rw [vertexType_eq_neutral_iff]
    refine Or.inr ?_
    have hdeg_all : ∀ w : Fin 2, (pathGraph 2).degree w = 1 := fun w ↦ by
      rw [pathGraph_degree_eq (by omega) w]
      have hw : w.val = 0 ∨ w.val + 1 = 2 := by have := w.isLt; omega
      split_ifs; rfl
    rw [hdeg_all u]
    rcases Nat.eq_zero_or_pos u.val with hu0 | hu1
    · have hu : u = ⟨0, by decide⟩ := Fin.ext hu0
      rw [hu, pathGraph_neighborFinset_zero (by omega), Finset.sum_singleton, hdeg_all]
      norm_num
    · have hu_lt := u.isLt
      have hu : u = ⟨2 - 1, by decide⟩ := Fin.ext (show u.val = 2 - 1 by omega)
      rw [hu, pathGraph_neighborFinset_last (by omega), Finset.sum_singleton, hdeg_all]
      norm_num

/-- On the three-vertex path graph, the endpoints are positive and the middle vertex is
negative. -/
theorem pathGraph_vertexType_three :
    vertexType (pathGraph 3) 0 = .pos ∧
      vertexType (pathGraph 3) 1 = .neg ∧
      vertexType (pathGraph 3) 2 = .pos := by
  have hd0 : (pathGraph 3).degree 0 = 1 := by
    rw [pathGraph_degree_eq (by omega) 0]; simp
  have hd1 : (pathGraph 3).degree 1 = 2 := by
    rw [pathGraph_degree_eq (by omega) 1]; simp
  have hd2 : (pathGraph 3).degree 2 = 1 := by
    rw [pathGraph_degree_eq (by omega) 2]; simp
  refine ⟨?_, ?_, ?_⟩
  · have hadj : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    exact vertexType_of_degree_eq_one_of_two_le (pathGraph 3) hd0 hadj (by omega)
  · rw [vertexType_eq_neg_iff (pathGraph 3) (by omega)]
    rw [pathGraph_neighborFinset_interior 1 (by decide) (by decide), Finset.sum_pair (by decide)]
    have ha : (⟨(1 : Fin 3).val - 1, by omega⟩ : Fin 3) = 0 := rfl
    have hb : (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 3) = 2 := rfl
    rw [ha, hb, hd0, hd1, hd2]
    norm_num
  · have hadj : (pathGraph 3).Adj 2 1 := pathGraph_adj.mpr (Or.inr rfl)
    exact vertexType_of_degree_eq_one_of_two_le (pathGraph 3) hd2 hadj (by omega)

/-- Exact vertex-type classification for path graphs on at least four vertices: the two
endpoints are positive, their two neighbors are negative, and all interior vertices are
neutral. -/
theorem pathGraph_vertexType_four_le {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    (vertexType (pathGraph n) u = .pos ↔ u.val = 0 ∨ u.val = n - 1) ∧
      (vertexType (pathGraph n) u = .neg ↔ u.val = 1 ∨ u.val = n - 2) ∧
      (vertexType (pathGraph n) u = .neutral ↔ 2 ≤ u.val ∧ u.val + 2 < n) := by
  have htype :
      (u.val = 0 ∨ u.val = n - 1 → vertexType (pathGraph n) u = .pos) ∧
      (u.val = 1 ∨ u.val = n - 2 → vertexType (pathGraph n) u = .neg) ∧
      (2 ≤ u.val ∧ u.val + 2 < n → vertexType (pathGraph n) u = .neutral) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (h0 | hlast)
      · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
        rw [hu]
        have hd0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
          rw [pathGraph_degree_eq (by omega)]; simp
        have hd1 : (pathGraph n).degree ⟨1, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]; simp [show (2 : ℕ) ≠ n by omega]
        have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          pathGraph_adj.mpr (Or.inl rfl)
        exact vertexType_of_degree_eq_one_of_two_le (pathGraph n) hd0 hadj (by omega)
      · have hu : u = ⟨n - 1, by omega⟩ := Fin.ext hlast
        rw [hu]
        have hdl : (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
          rw [pathGraph_degree_eq (by omega)]
          simp [show n - 1 + 1 = n by omega]
        have hdm : (pathGraph n).degree ⟨n - 2, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]
          have h1 : n - 2 ≠ 0 := by omega
          have h2 : n - 2 + 1 ≠ n := by omega
          simp [h1, h2]
        have hadj : (pathGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ :=
          pathGraph_adj.mpr (Or.inr (by dsimp; omega))
        exact vertexType_of_degree_eq_one_of_two_le (pathGraph n) hdl hadj (by omega)
    · rintro (h1 | hpen)
      · have hu : u = ⟨1, by omega⟩ := Fin.ext h1
        rw [hu]
        have hd1 : (pathGraph n).degree ⟨1, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]; simp [show (2 : ℕ) ≠ n by omega]
        rw [vertexType_eq_neg_iff (pathGraph n) (by omega),
          pathGraph_neighborFinset_interior ⟨1, by omega⟩ Nat.zero_lt_one (by omega),
          Finset.sum_pair (by intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega)]
        have hd0 : (pathGraph n).degree ⟨1 - 1, by omega⟩ = 1 := by
          rw [pathGraph_degree_eq (by omega)]; simp
        have hd2 : (pathGraph n).degree ⟨1 + 1, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]
          have h2 : (1 + 1 : ℕ) ≠ 0 := by omega
          have h2n : 1 + 1 + 1 ≠ n := by omega
          simp [h2, h2n]
        rw [hd0, hd2, hd1]
        norm_num
      · have hu : u = ⟨n - 2, by omega⟩ := Fin.ext hpen
        rw [hu]
        have hdm : (pathGraph n).degree ⟨n - 2, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]
          have h1 : n - 2 ≠ 0 := by omega
          have h2 : n - 2 + 1 ≠ n := by omega
          simp [h1, h2]
        rw [vertexType_eq_neg_iff (pathGraph n) (by omega),
          pathGraph_neighborFinset_interior ⟨n - 2, by omega⟩ (by omega) (by omega),
          Finset.sum_pair (by intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega)]
        have hda : (pathGraph n).degree ⟨n - 2 - 1, by omega⟩ = 2 := by
          rw [pathGraph_degree_eq (by omega)]
          have h1 : n - 2 - 1 ≠ 0 := by omega
          have h2 : n - 2 - 1 + 1 ≠ n := by omega
          simp [h1, h2]
        have hdb : (pathGraph n).degree ⟨n - 2 + 1, by omega⟩ = 1 := by
          rw [pathGraph_degree_eq (by omega)]
          simp [show n - 2 + 1 + 1 = n by omega]
        rw [hda, hdb, hdm]
        norm_num
    · rintro ⟨hu2, hun⟩
      have hdu : (pathGraph n).degree u = 2 := by
        rw [pathGraph_degree_eq (by omega)]
        have h1 : u.val ≠ 0 := by omega
        have h2 : u.val + 1 ≠ n := by omega
        simp [h1, h2]
      rw [vertexType_eq_neutral_iff]
      refine Or.inr ?_
      rw [pathGraph_neighborFinset_interior u (by omega) (by omega),
        Finset.sum_pair (by intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega)]
      have hda : (pathGraph n).degree ⟨u.val - 1, by omega⟩ = 2 := by
        rw [pathGraph_degree_eq (by omega)]
        have h1 : u.val - 1 ≠ 0 := by omega
        have h2 : u.val - 1 + 1 ≠ n := by omega
        simp [h1, h2]
      have hdb : (pathGraph n).degree ⟨u.val + 1, by omega⟩ = 2 := by
        rw [pathGraph_degree_eq (by omega)]
        have h2 : u.val + 1 + 1 ≠ n := by omega
        simp [h2]
      rw [hda, hdb, hdu]
      norm_num
  have htrich : (u.val = 0 ∨ u.val = n - 1) ∨ (u.val = 1 ∨ u.val = n - 2) ∨
      (2 ≤ u.val ∧ u.val + 2 < n) := by
    omega
  refine ⟨⟨fun hp ↦ ?_, htype.1⟩, ⟨fun hm ↦ ?_, htype.2.1⟩, ⟨fun hz ↦ ?_, htype.2.2⟩⟩
  · rcases htrich with h | h | h
    · exact h
    · rw [htype.2.1 h] at hp; cases hp
    · rw [htype.2.2 h] at hp; cases hp
  · rcases htrich with h | h | h
    · rw [htype.1 h] at hm; cases hm
    · exact h
    · rw [htype.2.2 h] at hm; cases hm
  · rcases htrich with h | h | h
    · rw [htype.1 h] at hz; cases hz
    · rw [htype.2.1 h] at hz; cases hz
    · exact h

/-- Exact count of positive vertices in `pathGraph n`. -/
theorem posCount_pathGraph (n : ℕ) : posCount (pathGraph n) = if n ≤ 2 then 0 else 2 := by
  by_cases hn2 : n ≤ 2
  · simp only [hn2, ↓reduceIte]
    rw [posCount_def, typeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rw [pathGraph_vertexType_le_two hn2 u]
    decide
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3
      rcases pathGraph_vertexType_three with ⟨h0, h1, h2⟩
      rw [posCount_def, typeCount_def]
      have hf : Finset.univ.filter (fun u : Fin 3 ↦ vertexType (pathGraph 3) u = .pos) =
          {0, 2} := by
        ext u
        fin_cases u <;> simp [h0, h1, h2]
      rw [hf, Finset.card_pair (by decide)]
    · have hn4 : 4 ≤ n := by omega
      rw [posCount_def, typeCount_def]
      have hf : Finset.univ.filter (fun u : Fin n ↦ vertexType (pathGraph n) u = .pos) =
          {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, (pathGraph_vertexType_four_le hn4 u).1]
      rw [hf, Finset.card_pair]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega

/-- Exact count of negative vertices in `pathGraph n`. -/
theorem negCount_pathGraph (n : ℕ) :
    negCount (pathGraph n) = if n ≤ 2 then 0 else if n = 3 then 1 else 2 := by
  by_cases hn2 : n ≤ 2
  · simp only [hn2, ↓reduceIte]
    rw [negCount_def, typeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rw [pathGraph_vertexType_le_two hn2 u]
    decide
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3
      rcases pathGraph_vertexType_three with ⟨h0, h1, h2⟩
      simp only [↓reduceIte]
      rw [negCount_def, typeCount_def]
      have hf : Finset.univ.filter (fun u : Fin 3 ↦ vertexType (pathGraph 3) u = .neg) = {1} := by
        ext u
        fin_cases u <;> simp [h0, h1, h2]
      rw [hf, Finset.card_singleton]
    · have hn4 : 4 ≤ n := by omega
      simp only [hn3, ↓reduceIte]
      rw [negCount_def, typeCount_def]
      have hf : Finset.univ.filter (fun u : Fin n ↦ vertexType (pathGraph n) u = .neg) =
          {⟨1, by omega⟩, ⟨n - 2, by omega⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, (pathGraph_vertexType_four_le hn4 u).2.1]
      rw [hf, Finset.card_pair]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega

/-- Exact count of neutral vertices in `pathGraph n`. -/
theorem neutralCount_pathGraph (n : ℕ) :
    neutralCount (pathGraph n) = if n ≤ 2 then n else if n = 3 then 0 else n - 4 := by
  have hsum := posCount_add_negCount_add_neutralCount (pathGraph n)
  rw [Fintype.card_fin, posCount_pathGraph, negCount_pathGraph] at hsum
  split_ifs at hsum ⊢ <;> omega

/-- Exact difference `posCount - negCount` on `pathGraph n`. -/
theorem pathGraph_posCount_sub_negCount (n : ℕ) :
    (posCount (pathGraph n) : ℤ) - negCount (pathGraph n) = if n = 3 then 1 else 0 := by
  rw [posCount_pathGraph, negCount_pathGraph]
  split_ifs <;> omega

/-- For any finite tree whose maximum degree is at most `2`, `posCount - negCount` equals `1`
if the tree has `3` vertices and `0` otherwise. -/
theorem tree_of_degree_le_two_posCount_sub_negCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hdeg : ∀ u : V, G.degree u ≤ 2) :
    (posCount G : ℤ) - negCount G = if Fintype.card V = 3 then 1 else 0 := by
  obtain ⟨f⟩ := hG.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rw [← posCount_iso f, ← negCount_iso f]
  exact pathGraph_posCount_sub_negCount (Fintype.card V)

/-- Every finite tree with maximum degree at most `2` is significant. -/
theorem isSignificantTree_of_degree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hdeg : ∀ u : V, G.degree u ≤ 2) :
    IsSignificantTree G := by
  rw [isSignificantTree_iff]
  have hdiff := tree_of_degree_le_two_posCount_sub_negCount G hG hdeg
  split_ifs at hdiff <;> omega

/-- A finite tree with maximum degree at most `2` is strictly significant iff it has `3`
vertices. -/
theorem isStrictlySignificantTree_iff_of_degree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (hdeg : ∀ u : V, G.degree u ≤ 2) :
    IsStrictlySignificantTree G ↔ Fintype.card V = 3 := by
  rw [isStrictlySignificantTree_iff]
  have hdiff := tree_of_degree_le_two_posCount_sub_negCount G hG hdeg
  split_ifs at hdiff with h3
  · simp only [h3, iff_true]; omega
  · simp only [h3, iff_false]; omega

end Paths

/-! ### 4. Counterexample to the source branching bound -/

section Counterexample

private def doubleStarEdge (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3)) ||
  (u == 3 && (v == 4 || v == 5)) ||
  (v == 3 && (u == 4 || u == 5))

/-- The `6`-vertex double-star graph on `Fin 6` with edges `0~1, 0~2, 0~3, 3~4, 3~5`. -/
def doubleStarGraph : SimpleGraph (Fin 6) where
  Adj u v := doubleStarEdge u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Explicit adjacency characterization for `doubleStarGraph`. -/
@[simp]
theorem doubleStarGraph_adj (u v : Fin 6) :
    doubleStarGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 3 ∧ (v = 4 ∨ v = 5)) ∨
      (v = 3 ∧ (u = 4 ∨ u = 5)) := by
  change doubleStarEdge u v = true ↔ _
  fin_cases u <;> fin_cases v <;> decide

instance : DecidableRel doubleStarGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (doubleStarGraph_adj u v)

/-- The double-star graph `doubleStarGraph` is a tree. -/
theorem isTree_doubleStarGraph : doubleStarGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ w : Fin 6, doubleStarGraph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact Reachable.refl 0
      · exact Adj.reachable (by simp)
      · exact Adj.reachable (by simp)
      · exact Adj.reachable (by simp)
      · exact (Adj.reachable (by simp : doubleStarGraph.Adj 0 3)).trans
          (Adj.reachable (by simp : doubleStarGraph.Adj 3 4))
      · exact (Adj.reachable (by simp : doubleStarGraph.Adj 0 3)).trans
          (Adj.reachable (by simp : doubleStarGraph.Adj 3 5))
    exact (hreach0 u).symm.trans (hreach0 v)
  · have hedge : doubleStarGraph.edgeFinset =
        {s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(3, 5)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff]
        fin_cases u <;> fin_cases v <;> simp
    have hcard_e : doubleStarGraph.edgeFinset.card = 5 := by
      rw [hedge]
      decide
    have hnat_e : Nat.card doubleStarGraph.edgeSet = doubleStarGraph.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    have hnat_v : Nat.card (Fin 6) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

private lemma doubleStarGraph_degree_vals :
    doubleStarGraph.degree 0 = 3 ∧ doubleStarGraph.degree 1 = 1 ∧
    doubleStarGraph.degree 2 = 1 ∧ doubleStarGraph.degree 3 = 3 ∧
    doubleStarGraph.degree 4 = 1 ∧ doubleStarGraph.degree 5 = 1 := by
  have hn0 : doubleStarGraph.neighborFinset 0 = {1, 2, 3} := by
    ext v; fin_cases v <;> simp
  have hn1 : doubleStarGraph.neighborFinset 1 = {0} := by
    ext v; fin_cases v <;> simp
  have hn2 : doubleStarGraph.neighborFinset 2 = {0} := by
    ext v; fin_cases v <;> simp
  have hn3 : doubleStarGraph.neighborFinset 3 = {0, 4, 5} := by
    ext v; fin_cases v <;> simp
  have hn4 : doubleStarGraph.neighborFinset 4 = {3} := by
    ext v; fin_cases v <;> simp
  have hn5 : doubleStarGraph.neighborFinset 5 = {3} := by
    ext v; fin_cases v <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← card_neighborFinset_eq_degree]
    simp [hn0, hn1, hn2, hn3, hn4, hn5]

private lemma doubleStarGraph_vertexTypes :
    vertexType doubleStarGraph 0 = .neg ∧ vertexType doubleStarGraph 1 = .pos ∧
    vertexType doubleStarGraph 2 = .pos ∧ vertexType doubleStarGraph 3 = .neg ∧
    vertexType doubleStarGraph 4 = .pos ∧ vertexType doubleStarGraph 5 = .pos := by
  rcases doubleStarGraph_degree_vals with ⟨d0, d1, d2, d3, d4, d5⟩
  have hn0 : doubleStarGraph.neighborFinset 0 = {1, 2, 3} := by
    ext v; fin_cases v <;> simp
  have hn3 : doubleStarGraph.neighborFinset 3 = {0, 4, 5} := by
    ext v; fin_cases v <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexType_eq_neg_iff doubleStarGraph (by omega), hn0]
    simp [d0, d1, d2, d3]
  · exact vertexType_of_degree_eq_one_of_two_le doubleStarGraph d1
      (by simp : doubleStarGraph.Adj 1 0) (by omega)
  · exact vertexType_of_degree_eq_one_of_two_le doubleStarGraph d2
      (by simp : doubleStarGraph.Adj 2 0) (by omega)
  · rw [vertexType_eq_neg_iff doubleStarGraph (by omega), hn3]
    simp [d0, d3, d4, d5]
  · exact vertexType_of_degree_eq_one_of_two_le doubleStarGraph d4
      (by simp : doubleStarGraph.Adj 4 3) (by omega)
  · exact vertexType_of_degree_eq_one_of_two_le doubleStarGraph d5
      (by simp : doubleStarGraph.Adj 5 3) (by omega)

/-- The double-star graph `doubleStarGraph` has `4` positive vertices. -/
theorem posCount_doubleStarGraph : posCount doubleStarGraph = 4 := by
  rcases doubleStarGraph_vertexTypes with ⟨t0, t1, t2, t3, t4, t5⟩
  rw [posCount_def, typeCount_def]
  have hf : Finset.univ.filter (fun u ↦ vertexType doubleStarGraph u = .pos) = {1, 2, 4, 5} := by
    ext u; fin_cases u <;> simp [t0, t1, t2, t3, t4, t5]
  rw [hf]
  decide

/-- The double-star graph `doubleStarGraph` has `2` negative vertices. -/
theorem negCount_doubleStarGraph : negCount doubleStarGraph = 2 := by
  rcases doubleStarGraph_vertexTypes with ⟨t0, t1, t2, t3, t4, t5⟩
  rw [negCount_def, typeCount_def]
  have hf : Finset.univ.filter (fun u ↦ vertexType doubleStarGraph u = .neg) = {0, 3} := by
    ext u; fin_cases u <;> simp [t0, t1, t2, t3, t4, t5]
  rw [hf]
  decide

/-- Vertex `0` of `doubleStarGraph` has degree `3`. -/
theorem doubleStarGraph_degree_zero : doubleStarGraph.degree 0 = 3 :=
  doubleStarGraph_degree_vals.1

/-- Vertex `3` of `doubleStarGraph` has degree `3`. -/
theorem doubleStarGraph_degree_three : doubleStarGraph.degree 3 = 3 :=
  doubleStarGraph_degree_vals.2.2.2.1

/-- Vertices `0` and `3` of `doubleStarGraph` are branching points of degree `3`. -/
theorem branchingPoints_doubleStarGraph :
    IsBranchingPoint doubleStarGraph 0 ∧ IsBranchingPoint doubleStarGraph 3 := by
  rw [isBranchingPoint_iff, isBranchingPoint_iff, doubleStarGraph_degree_zero,
    doubleStarGraph_degree_three]
  omega

/-- Counterexample to the source branching lower bound: on `doubleStarGraph`, both `0` and `3`
have degree `3`, so `1 + ∑_{d_u ≥ 3} (d_u - 2) = 3`, whereas `posCount - negCount = 4 - 2 = 2`. -/
theorem thm_finiteTrees_source_counterexample :
    ¬ (1 + ∑ u : Fin 6, (if 3 ≤ doubleStarGraph.degree u
        then (doubleStarGraph.degree u : ℤ) - 2 else 0) ≤
      (posCount doubleStarGraph : ℤ) - negCount doubleStarGraph) := by
  rcases doubleStarGraph_degree_vals with ⟨d0, d1, d2, d3, d4, d5⟩
  rw [Fin.sum_univ_six, d0, d1, d2, d3, d4, d5,
    posCount_doubleStarGraph, negCount_doubleStarGraph]
  norm_num

end Counterexample

/-! ### 5. Repaired branching lower bounds and significance of all finite trees -/

section RepairedBranching

section Helpers

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma four_le_card_of_three_le_degree {r : V} (hr : 3 ≤ G.degree r) :
    4 ≤ Fintype.card V := by
  classical
  have hnot : r ∉ G.neighborFinset r := G.notMem_neighborFinset_self r
  have hcard : 4 ≤ (insert r (G.neighborFinset r)).card := by
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree]
    omega
  rw [← Finset.card_univ]
  exact hcard.trans (Finset.card_le_card (Finset.subset_univ _))

private lemma leaf_count_identity (hG : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ((Finset.univ.filter fun u : V ↦ G.degree u = 1).card : ℤ) =
      2 + ((Finset.univ.filter fun u : V ↦ 3 ≤ G.degree u).card : ℤ) +
        ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) := by
  have hhand : (∑ u : V, (G.degree u : ℤ)) = 2 * (Fintype.card V : ℤ) - 2 := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := hG.card_edgeFinset
    zify at h1 h2
    linarith
  have hsub : (∑ u : V, ((2 : ℤ) - (G.degree u : ℤ))) = 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  let s1 := Finset.univ.filter fun u : V ↦ G.degree u = 1
  let s3 := Finset.univ.filter fun u : V ↦ 3 ≤ G.degree u
  have hsplit : ∀ u : V, ((2 : ℤ) - (G.degree u : ℤ)) =
      (if G.degree u = 1 then 1 else 0) -
        (if 3 ≤ G.degree u then (G.degree u : ℤ) - 2 else 0) := by
    intro u
    have hpos : 1 ≤ G.degree u := degree_pos_of_isTree_of_two_le G hG hcard u
    rcases lt_trichotomy (G.degree u) 2 with h1 | h2 | h3
    · have hu1 : G.degree u = 1 := by omega
      simp [hu1]
    · simp [h2]
    · have hu3 : 3 ≤ G.degree u := by omega
      simp [show G.degree u ≠ 1 by omega, hu3]
  have hsum_split : (∑ u : V, ((2 : ℤ) - (G.degree u : ℤ))) =
      (s1.card : ℤ) - ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 2 else 0) := by
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    simp [s1]
  have hbranch_split : (∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 2 else 0)) =
      (s3.card : ℤ) + ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) := by
    have hpt : ∀ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 2 else 0) =
        (if 3 ≤ G.degree u then (1 : ℤ) else 0) +
          (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) := by
      intro u
      by_cases hu : 3 ≤ G.degree u <;> simp [hu]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    simp [s3]
  linarith

omit [Fintype V] [DecidableRel G.Adj] in
private lemma isAncestor_linear_of_isAncestor (hG : G.IsTree) {r u x z : V}
    (hx : hG.IsAncestor r x u) (hz : hG.IsAncestor r z u) :
    hG.IsAncestor r x z ∨ hG.IsAncestor r z x := by
  classical
  suffices h : ∀ (n : ℕ) (w : V), G.vertexLength r w = n →
      hG.IsAncestor r x w → hG.IsAncestor r z w →
      hG.IsAncestor r x z ∨ hG.IsAncestor r z x from
    h (G.vertexLength r u) u rfl hx hz
  intro n
  induction n with
  | zero =>
    intro w hw hxw hzw
    have hwr : w = r := (hG.vertexLength_eq_zero_iff).mp hw
    rw [hwr] at hxw hzw
    rw [hG.isAncestor_root_iff.mp hxw, hG.isAncestor_root_iff.mp hzw]
    exact Or.inl (hG.isAncestor_refl r r)
  | succ n ih =>
    intro w hw hxw hzw
    have hwr : w ≠ r := fun h ↦ by
      rw [h, vertexLength_self] at hw
      omega
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp hxw with rfl | hxp
    · exact Or.inr hzw
    · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp hzw with rfl | hzp
      · exact Or.inl hxw
      · have hlen : G.vertexLength r (hG.treeParent r w) = n := by
          have h1 := hG.vertexLength_treeParent_add_one hwr
          omega
        exact ih (hG.treeParent r w) hlen hxp hzp

private lemma treeParent_eq_and_degree_of_neg_deg_two (hG : G.IsTree) {r u : V}
    (hr : 3 ≤ G.degree r) (hu : G.degree u = 2) (huneg : vertexType G u = .neg)
    (hcard : 2 ≤ Fintype.card V) :
    u ≠ r ∧ hG.treeParent r u ≠ r ∧ G.degree (hG.treeParent r u) = 2 := by
  classical
  have hur : u ≠ r := fun h ↦ by rw [h] at hu; omega
  have hnb_le : ∀ w ∈ G.neighborFinset u, G.degree w ≤ 2 := by
    intro w hw
    by_contra hlt
    have hw3 : 3 ≤ G.degree w := by omega
    have hcard_u : (G.neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree, hu]
    have herase : ((G.neighborFinset u).erase w).card = 1 := by
      rw [Finset.card_erase_of_mem hw, hcard_u]
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase w).card)
    rw [Finset.mem_erase] at hw'
    have hw'1 : 1 ≤ G.degree w' := degree_pos_of_isTree_of_two_le G hG hcard w'
    have hpair : {w, w'} ⊆ G.neighborFinset u := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy]; exact hw
      · rw [hy]; exact hw'.2
    have hsum : 4 ≤ ∑ y ∈ G.neighborFinset u, G.degree y := by
      have hsub := Finset.sum_le_sum_of_subset (f := fun y ↦ G.degree y) hpair
      rw [Finset.sum_pair hw'.1.symm] at hsub
      omega
    have hneg := (vertexType_eq_neg_iff G (by omega : 0 < G.degree u)).mp huneg
    rw [hu] at hneg
    omega
  have hpr : hG.treeParent r u ≠ r := by
    intro hp
    have hadj : G.Adj r u := by rw [← hp]; exact hG.adj_treeParent hur
    have hmem : r ∈ G.neighborFinset u := (mem_neighborFinset G u r).mpr hadj.symm
    have := hnb_le r hmem
    omega
  have hp_mem : hG.treeParent r u ∈ G.neighborFinset u :=
    (mem_neighborFinset G u (hG.treeParent r u)).mpr (hG.adj_treeParent hur).symm
  have hp_le : G.degree (hG.treeParent r u) ≤ 2 := hnb_le _ hp_mem
  have hp_ge : 2 ≤ G.degree (hG.treeParent r u) := by
    let p := hG.treeParent r u
    let q := hG.treeParent r p
    have hq_adj : G.Adj p q := (hG.adj_treeParent hpr).symm
    have hu_adj : G.Adj p u := hG.adj_treeParent hur
    have hne : q ≠ u := by
      intro heq
      have h1 := hG.vertexLength_treeParent_add_one hpr
      have h2 := hG.vertexLength_treeParent_add_one hur
      dsimp only [p, q] at heq h1 h2
      rw [heq] at h1
      omega
    have hpair : {q, u} ⊆ G.neighborFinset p := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy]; exact (mem_neighborFinset G p q).mpr hq_adj
      · rw [hy]; exact (mem_neighborFinset G p u).mpr hu_adj
    rw [← card_neighborFinset_eq_degree]
    have hcard_pair := Finset.card_le_card hpair
    rwa [Finset.card_pair hne] at hcard_pair
  exact ⟨hur, hpr, by omega⟩

private lemma exists_branchChild_of_chain (hG : G.IsTree) {r u : V}
    (hr : 3 ≤ G.degree r) (hu : G.degree u = 2) (huneg : vertexType G u = .neg)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, v ≠ r ∧ 3 ≤ G.degree (hG.treeParent r v) ∧
      hG.IsAncestor r v u ∧ v ≠ u ∧
      (∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u → G.degree z = 2) := by
  classical
  have hup := treeParent_eq_and_degree_of_neg_deg_two G hG hr hu huneg hcard
  have hstep : ∀ (n : ℕ) (x : V), G.vertexLength r x = n → x ≠ r →
      hG.IsAncestor r x u → x ≠ u →
      (∀ z : V, hG.IsAncestor r x z → hG.IsAncestor r z u → G.degree z = 2) →
      ∃ v : V, v ≠ r ∧ 3 ≤ G.degree (hG.treeParent r v) ∧
        hG.IsAncestor r v u ∧ v ≠ u ∧
        (∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u → G.degree z = 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxlen hxr hxu hxne hchain
      let p := hG.treeParent r x
      by_cases hp3 : 3 ≤ G.degree p
      · exact ⟨x, hxr, hp3, hxu, hxne, hchain⟩
      · have hpr : p ≠ r := fun h ↦ hp3 (h ▸ hr)
        have hpu : hG.IsAncestor r p u :=
          hG.isAncestor_trans (hG.treeParent_isAncestor hxr) hxu
        have hpne : p ≠ u := by
          intro h
          have h1 := hG.vertexLength_treeParent_add_one hxr
          have h2 := hG.vertexLength_lt_of_isAncestor_ne hxu hxne
          dsimp only [p] at h h1
          rw [h] at h1
          omega
        have hpdeg : G.degree p = 2 := by
          have hp_ge : 2 ≤ G.degree p := by
            let q := hG.treeParent r p
            have hq_adj : G.Adj p q := (hG.adj_treeParent hpr).symm
            have hx_adj : G.Adj p x := hG.adj_treeParent hxr
            have hne : q ≠ x := by
              intro h
              have h1 := hG.vertexLength_treeParent_add_one hpr
              have h2 := hG.vertexLength_treeParent_add_one hxr
              dsimp only [p, q] at h h1 h2
              rw [h] at h1
              omega
            have hpair : {q, x} ⊆ G.neighborFinset p := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy | hy
              · rw [hy]; exact (mem_neighborFinset G p q).mpr hq_adj
              · rw [hy]; exact (mem_neighborFinset G p x).mpr hx_adj
            rw [← card_neighborFinset_eq_degree]
            have hcard_pair := Finset.card_le_card hpair
            rwa [Finset.card_pair hne] at hcard_pair
          omega
        have hpchain : ∀ z : V, hG.IsAncestor r p z → hG.IsAncestor r z u → G.degree z = 2 := by
          intro z hpz hzu
          rcases isAncestor_linear_of_isAncestor G hG hxu hzu with hxz | hzx
          · exact hchain z hxz hzu
          · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hzx with rfl | hzp
            · exact hchain z (hG.isAncestor_refl r z) hxu
            · have heq : z = p := hG.isAncestor_antisymm hzp hpz
              rw [heq, hpdeg]
        have hlen_lt : G.vertexLength r p < n := by
          have h1 : G.vertexLength r p + 1 = G.vertexLength r x :=
            hG.vertexLength_treeParent_add_one hxr
          omega
        exact ih (G.vertexLength r p) hlen_lt p rfl hpr hpu hpne hpchain
  let p0 := hG.treeParent r u
  have hp0_anc : hG.IsAncestor r p0 u := hG.treeParent_isAncestor hup.1
  have hp0_ne : p0 ≠ u := (hG.isChild_treeParent hup.1).ne
  have hp0_chain : ∀ z : V, hG.IsAncestor r p0 z → hG.IsAncestor r z u → G.degree z = 2 := by
    intro z hp0z hzu
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hup.1).mp hzu with rfl | hzp0
    · exact hu
    · have heq : z = p0 := hG.isAncestor_antisymm hzp0 hp0z
      rw [heq]
      exact hup.2.2
  exact hstep (G.vertexLength r p0) p0 rfl hup.2.1 hp0_anc hp0_ne hp0_chain

private lemma branchChild_pos (hG : G.IsTree) {r u v : V}
    (hvr : v ≠ r) (hp3 : 3 ≤ G.degree (hG.treeParent r v))
    (hvu : hG.IsAncestor r v u) (hvne : v ≠ u)
    (hchain : ∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u → G.degree z = 2) :
    vertexType G v = .pos := by
  classical
  have hdv : G.degree v = 2 := hchain v (hG.isAncestor_refl r v) hvu
  have hmem_sec : u ∈ hG.sector r v ∧ u ≠ v := ⟨hvu, hvne.symm⟩
  obtain ⟨c, ⟨hvc, hcu⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := u)).mp hmem_sec
  have hdc : G.degree c = 2 := hchain c hvc.isAncestor hcu
  let p := hG.treeParent r v
  have hpc : p ≠ c := by
    intro h
    have h1 := hG.vertexLength_treeParent_add_one hvr
    have h2 := hvc.vertexLength_eq
    dsimp only [p] at h h1
    rw [h] at h1
    omega
  have hsub : {p, c} ⊆ G.neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · rw [hy]; exact (mem_neighborFinset G v p).mpr (hG.adj_treeParent hvr).symm
    · rw [hy]; exact (mem_neighborFinset G v c).mpr hvc.adj
  have hnb : G.neighborFinset v = {p, c} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_neighborFinset_eq_degree, hdv, Finset.card_pair hpc]
  rw [vertexType_eq_pos_iff G (by omega), hnb, Finset.sum_pair hpc, hdv, hdc]
  have hp3' : 3 ≤ G.degree p := hp3
  omega

private lemma linear_of_branchChild_chain (hG : G.IsTree) {r v w₁ w₂ : V}
    (hvr : v ≠ r)
    (h1 : hG.IsAncestor r v w₁)
    (hc1 : ∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z w₁ → G.degree z = 2)
    (h2 : hG.IsAncestor r v w₂)
    (hc2 : ∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z w₂ → G.degree z = 2) :
    hG.IsAncestor r w₁ w₂ ∨ hG.IsAncestor r w₂ w₁ := by
  classical
  suffices h : ∀ (d : ℕ) (a : V), G.dist a w₁ = d →
      a ≠ r → hG.IsAncestor r a w₁ →
      (∀ z : V, hG.IsAncestor r a z → hG.IsAncestor r z w₁ → G.degree z = 2) →
      hG.IsAncestor r a w₂ →
      (∀ z : V, hG.IsAncestor r a z → hG.IsAncestor r z w₂ → G.degree z = 2) →
      hG.IsAncestor r w₁ w₂ ∨ hG.IsAncestor r w₂ w₁ from
    h (G.dist v w₁) v rfl hvr h1 hc1 h2 hc2
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a hdist har ha1 hca1 ha2 hca2
    by_cases haw1 : w₁ = a
    · subst haw1; exact Or.inl ha2
    · by_cases haw2 : w₂ = a
      · subst haw2; exact Or.inr ha1
      · obtain ⟨c₁, ⟨hac₁, hc₁w₁⟩, -⟩ :=
          (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := w₁)).mp ⟨ha1, haw1⟩
        obtain ⟨c₂, ⟨hac₂, hc₂w₂⟩, -⟩ :=
          (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := w₂)).mp ⟨ha2, haw2⟩
        have hda : G.degree a = 2 := hca1 a (hG.isAncestor_refl r a) ha1
        let p := hG.treeParent r a
        have hpc1 : p ≠ c₁ := by
          intro h
          have hlen1 := hG.vertexLength_treeParent_add_one har
          have hlen2 := hac₁.vertexLength_eq
          dsimp only [p] at h hlen1
          rw [h] at hlen1
          omega
        have hpc2 : p ≠ c₂ := by
          intro h
          have hlen1 := hG.vertexLength_treeParent_add_one har
          have hlen2 := hac₂.vertexLength_eq
          dsimp only [p] at h hlen1
          rw [h] at hlen1
          omega
        have hc1_mem : c₁ ∈ (G.neighborFinset a).erase p :=
          Finset.mem_erase.mpr ⟨hpc1.symm, (mem_neighborFinset G a c₁).mpr hac₁.adj⟩
        have hc2_mem : c₂ ∈ (G.neighborFinset a).erase p :=
          Finset.mem_erase.mpr ⟨hpc2.symm, (mem_neighborFinset G a c₂).mpr hac₂.adj⟩
        have hp_mem : p ∈ G.neighborFinset a :=
          (mem_neighborFinset G a p).mpr (hG.adj_treeParent har).symm
        have herase_card : ((G.neighborFinset a).erase p).card = 1 := by
          rw [Finset.card_erase_of_mem hp_mem, card_neighborFinset_eq_degree, hda]
        obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp herase_card
        rw [hc0, Finset.mem_singleton] at hc1_mem hc2_mem
        have hc_eq : c₁ = c₂ := hc1_mem.trans hc2_mem.symm
        rw [← hc_eq] at hc₂w₂
        have hc1r : c₁ ≠ r := hac₁.ne_root
        have hd1 := hG.isAncestor_iff_dist_add_dist_eq.mp ha1
        have hd2 := hG.isAncestor_iff_dist_add_dist_eq.mp hc₁w₁
        have hlen_c : G.vertexLength r c₁ = G.vertexLength r a + 1 := hac₁.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at hlen_c
        have hlt : G.dist c₁ w₁ < d := by omega
        exact ih (G.dist c₁ w₁) hlt c₁ rfl hc1r hc₁w₁
          (fun z hcz hzw ↦ hca1 z (hG.isAncestor_trans hac₁.isAncestor hcz) hzw)
          hc₂w₂
          (fun z hcz hzw ↦ hca2 z (hG.isAncestor_trans hac₁.isAncestor hcz) hzw)

private lemma branchChild_inj (hG : G.IsTree) {r v u₁ u₂ : V}
    (hu₁_deg : G.degree u₁ = 2) (hu₁_neg : vertexType G u₁ = .neg)
    (hu₂_deg : G.degree u₂ = 2) (hu₂_neg : vertexType G u₂ = .neg)
    (hvr : v ≠ r)
    (h1 : hG.IsAncestor r v u₁) (hv1 : v ≠ u₁)
    (hc1 : ∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u₁ → G.degree z = 2)
    (h2 : hG.IsAncestor r v u₂) (hv2 : v ≠ u₂)
    (hc2 : ∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u₂ → G.degree z = 2) :
    u₁ = u₂ := by
  classical
  by_contra hne
  have step : ∀ {a b : V}, G.degree a = 2 → vertexType G a = .neg →
      hG.IsAncestor r v a → v ≠ a →
      hG.IsAncestor r a b → a ≠ b →
      (∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z b → G.degree z = 2) → False := by
    intro a b hadeg haneg hva hvan hab habne hcb
    have har : a ≠ r := fun h ↦ by
      rw [h] at hva
      exact hvan ((hG.isAncestor_root_iff.mp hva).trans h.symm)
    obtain ⟨c, ⟨hac, hcb'⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := b)).mp ⟨hab, habne.symm⟩
    have hdc : G.degree c = 2 := hcb c (hG.isAncestor_trans hva hac.isAncestor) hcb'
    let p := hG.treeParent r a
    have hvp : hG.IsAncestor r v p := by
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent har).mp hva with rfl | hvp
      · exact (hvan rfl).elim
      · exact hvp
    have hdp : G.degree p = 2 := by
      have hpb : hG.IsAncestor r p b := hG.isAncestor_trans (hG.treeParent_isAncestor har) hab
      exact hcb p hvp hpb
    have hpc : p ≠ c := by
      intro h
      have h1' := hG.vertexLength_treeParent_add_one har
      have h2' := hac.vertexLength_eq
      dsimp only [p] at h h1'
      rw [h] at h1'
      omega
    have hsub : {p, c} ⊆ G.neighborFinset a := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy]; exact (mem_neighborFinset G a p).mpr (hG.adj_treeParent har).symm
      · rw [hy]; exact (mem_neighborFinset G a c).mpr hac.adj
    have hnb : G.neighborFinset a = {p, c} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_neighborFinset_eq_degree, hadeg, Finset.card_pair hpc]
    have hneg := (vertexType_eq_neg_iff G (by omega : 0 < G.degree a)).mp haneg
    rw [hnb, Finset.sum_pair hpc, hdp, hdc, hadeg] at hneg
    omega
  rcases linear_of_branchChild_chain G hG hvr h1 hc1 h2 hc2 with h12 | h21
  · exact step hu₁_deg hu₁_neg h1 hv1 h12 hne hc2
  · exact step hu₂_deg hu₂_neg h2 hv2 h21 (Ne.symm hne) hc1

private lemma neg_deg_two_le_pos_deg_two (hG : G.IsTree) {r : V} (hr : 3 ≤ G.degree r) :
    (Finset.univ.filter fun u : V ↦ G.degree u = 2 ∧ vertexType G u = .neg).card ≤
      (Finset.univ.filter fun v : V ↦ G.degree v = 2 ∧ vertexType G v = .pos).card := by
  classical
  have hcard : 2 ≤ Fintype.card V := by
    have := four_le_card_of_three_le_degree G hr
    omega
  let sNeg := Finset.univ.filter fun u : V ↦ G.degree u = 2 ∧ vertexType G u = .neg
  let sPos := Finset.univ.filter fun v : V ↦ G.degree v = 2 ∧ vertexType G v = .pos
  have hex : ∀ u ∈ sNeg, ∃ v : V, v ∈ sPos ∧
      v ≠ r ∧ hG.IsAncestor r v u ∧ v ≠ u ∧
      (∀ z : V, hG.IsAncestor r v z → hG.IsAncestor r z u → G.degree z = 2) := by
    intro u hu
    simp only [sNeg, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨v, hvr, hp3, hvu, hvne, hchain⟩ :=
      exists_branchChild_of_chain G hG hr hu.1 hu.2 hcard
    have hdv : G.degree v = 2 := hchain v (hG.isAncestor_refl r v) hvu
    have hvpos : vertexType G v = .pos := branchChild_pos G hG hvr hp3 hvu hvne hchain
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdv, hvpos⟩, hvr, hvu, hvne, hchain⟩
  let Φ : V → V := fun u ↦ if hu : u ∈ sNeg then Classical.choose (hex u hu) else u
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro u hu
    dsimp only [Φ]
    split_ifs with h
    · exact (Classical.choose_spec (hex u h)).1
    · exact absurd hu h
  · intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : G.degree u₁ = 2 ∧ vertexType G u₁ = .neg := by
      simpa [sNeg] using hu₁
    have hu₂' : G.degree u₂ = 2 ∧ vertexType G u₂ = .neg := by
      simpa [sNeg] using hu₂
    dsimp only [Φ] at heq
    split_ifs at heq with h₁ h₂
    · have hs₁ := Classical.choose_spec (hex u₁ h₁)
      have hs₂ := Classical.choose_spec (hex u₂ h₂)
      rw [← heq] at hs₂
      exact branchChild_inj G hG hu₁'.1 hu₁'.2 hu₂'.1 hu₂'.2
        hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2.1 hs₁.2.2.2.2
        hs₂.2.2.1 hs₂.2.2.2.1 hs₂.2.2.2.2
    · exact absurd hu₂ h₂
    · exact absurd hu₁ h₁
    · exact absurd hu₁ h₁

end Helpers

/-- Sharp repaired branching lower bound for finite trees containing at least one branching point:
`2 + ∑_{d_u ≥ 3} (d_u - 3) ≤ posCount G - negCount G`. -/
theorem branchingTree_posCount_sub_negCount_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hbr : ∃ r : V, IsBranchingPoint G r) :
    2 + ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) ≤
      (posCount G : ℤ) - negCount G := by
  classical
  obtain ⟨r, hr⟩ := hbr
  rw [isBranchingPoint_iff] at hr
  have hcard4 : 4 ≤ Fintype.card V := four_le_card_of_three_le_degree G hr
  have hcard3 : 3 ≤ Fintype.card V := by omega
  have hcard2 : 2 ≤ Fintype.card V := by omega
  have hleaf_id := leaf_count_identity G hG hcard2
  have hm2_le_p2 := neg_deg_two_le_pos_deg_two G hG hr
  let sPos1 := Finset.univ.filter fun u : V ↦ G.degree u = 1 ∧ vertexType G u = .pos
  let sPos2 := Finset.univ.filter fun u : V ↦ G.degree u = 2 ∧ vertexType G u = .pos
  let sPos3 := Finset.univ.filter fun u : V ↦ 3 ≤ G.degree u ∧ vertexType G u = .pos
  let sNeg1 := Finset.univ.filter fun u : V ↦ G.degree u = 1 ∧ vertexType G u = .neg
  let sNeg2 := Finset.univ.filter fun u : V ↦ G.degree u = 2 ∧ vertexType G u = .neg
  let sNeg3 := Finset.univ.filter fun u : V ↦ 3 ≤ G.degree u ∧ vertexType G u = .neg
  let sLeaf := Finset.univ.filter fun u : V ↦ G.degree u = 1
  let sBr := Finset.univ.filter fun u : V ↦ 3 ≤ G.degree u
  have hPos1_eq : sPos1 = sLeaf := by
    ext u
    simp only [sPos1, sLeaf, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun hu ↦ leaf_isPositive_of_three_le_card G hG hcard3 hu
  have hNeg1_eq : sNeg1 = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u _ ⟨hu1, huneg⟩
    rw [leaf_isPositive_of_three_le_card G hG hcard3 hu1] at huneg
    cases huneg
  have hPos_part : posCount G = sPos1.card + sPos2.card + sPos3.card := by
    rw [posCount_def, typeCount_def]
    have hunion : (Finset.univ.filter fun u : V ↦ vertexType G u = .pos) =
        sPos1 ∪ sPos2 ∪ sPos3 := by
      ext u
      simp only [sPos1, sPos2, sPos3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hpos : 1 ≤ G.degree u := degree_pos_of_isTree_of_two_le G hG hcard2 u
      constructor
      · intro hp
        rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ 3 ≤ G.degree u) with h | h | h
        · exact Or.inl (Or.inl ⟨h, hp⟩)
        · exact Or.inl (Or.inr ⟨h, hp⟩)
        · exact Or.inr ⟨h, hp⟩
      · rintro ((⟨_, hp⟩ | ⟨_, hp⟩) | ⟨_, hp⟩) <;> exact hp
    have hd12 : Disjoint sPos1 sPos2 :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (sPos1 ∪ sPos2) sPos3 :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega,
         Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hNeg_part : negCount G = sNeg1.card + sNeg2.card + sNeg3.card := by
    rw [negCount_def, typeCount_def]
    have hunion : (Finset.univ.filter fun u : V ↦ vertexType G u = .neg) =
        sNeg1 ∪ sNeg2 ∪ sNeg3 := by
      ext u
      simp only [sNeg1, sNeg2, sNeg3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hpos : 1 ≤ G.degree u := degree_pos_of_isTree_of_two_le G hG hcard2 u
      constructor
      · intro hp
        rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ 3 ≤ G.degree u) with h | h | h
        · exact Or.inl (Or.inl ⟨h, hp⟩)
        · exact Or.inl (Or.inr ⟨h, hp⟩)
        · exact Or.inr ⟨h, hp⟩
      · rintro ((⟨_, hp⟩ | ⟨_, hp⟩) | ⟨_, hp⟩) <;> exact hp
    have hd12 : Disjoint sNeg1 sNeg2 :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (sNeg1 ∪ sNeg2) sNeg3 :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega,
         Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hsNeg3_le : sNeg3.card ≤ sBr.card := by
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [sNeg3, sBr, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hsNeg1_card : sNeg1.card = 0 := by rw [hNeg1_eq, Finset.card_empty]
  have hsPos1_card : sPos1.card = sLeaf.card := by rw [hPos1_eq]
  have hpos_int : (posCount G : ℤ) = (sLeaf.card : ℤ) + (sPos2.card : ℤ) + (sPos3.card : ℤ) := by
    omega
  have hneg_int : (negCount G : ℤ) = (sNeg2.card : ℤ) + (sNeg3.card : ℤ) := by
    omega
  have hm2_int : (sNeg2.card : ℤ) ≤ (sPos2.card : ℤ) := Int.ofNat_le.mpr hm2_le_p2
  have hs3_int : (sNeg3.card : ℤ) ≤ (sBr.card : ℤ) := Int.ofNat_le.mpr hsNeg3_le
  have hpos3_nonneg : (0 : ℤ) ≤ (sPos3.card : ℤ) := Int.natCast_nonneg _
  linarith [hleaf_id, hpos_int, hneg_int, hm2_int, hs3_int, hpos3_nonneg]

/-- Single-branching-vertex lower bound `1 + (d_r - 2) ≤ posCount G - negCount G` at any
branching vertex `r`. -/
theorem branchingTree_posCount_sub_negCount_ge_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) {r : V} (hr : 3 ≤ G.degree r) :
    1 + ((G.degree r : ℤ) - 2) ≤ (posCount G : ℤ) - negCount G := by
  have hge := branchingTree_posCount_sub_negCount_ge G hG ⟨r, (isBranchingPoint_iff G r).mpr hr⟩
  have hterm : (G.degree r : ℤ) - 3 ≤
      ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) := by
    have hnonneg : ∀ u ∈ (Finset.univ : Finset V),
        (0 : ℤ) ≤ if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0 := by
      intro u _
      by_cases hu : 3 ≤ G.degree u
      · simp only [hu, ↓reduceIte]; omega
      · simp [hu]
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ r)
    simpa [hr] using hsingle
  linarith

/-- Every finite tree with at least one branching point is strictly significant. -/
theorem isStrictlySignificantTree_of_exists_isBranchingPoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hbr : ∃ r : V, IsBranchingPoint G r) :
    IsStrictlySignificantTree G := by
  have hge := branchingTree_posCount_sub_negCount_ge G hG hbr
  have hsum_nonneg : 0 ≤ ∑ u : V, (if 3 ≤ G.degree u then (G.degree u : ℤ) - 3 else 0) := by
    refine Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hu : 3 ≤ G.degree u
    · simp only [hu, ↓reduceIte]; omega
    · simp [hu]
  rw [isStrictlySignificantTree_iff]
  omega

/-- Every finite tree is significant. -/
theorem finiteTree_isSignificant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    IsSignificantTree G := by
  by_cases hbr : ∃ r : V, IsBranchingPoint G r
  · exact (isStrictlySignificantTree_of_exists_isBranchingPoint G hG hbr).isSignificantTree
  · have hdeg : ∀ u : V, G.degree u ≤ 2 := by
      intro u
      by_contra hlt
      exact hbr ⟨u, (isBranchingPoint_iff G u).mpr (by omega)⟩
    exact isSignificantTree_of_degree_le_two G hG hdeg

/-- Concrete strict-significance witness: `pathGraph 3` is strictly significant. -/
theorem isStrictlySignificantTree_pathGraph_three :
    IsStrictlySignificantTree (pathGraph 3) := by
  rw [isStrictlySignificantTree_iff_of_degree_le_two (pathGraph 3)
    (isTree_pathGraph.mpr (by decide))]
  · decide
  · intro u
    rw [pathGraph_degree_eq (by omega) u]
    split_ifs <;> omega

/-- Concrete sharpness witness: `pathGraph 4` is significant but not strictly significant. -/
theorem isSignificantTree_not_strict_pathGraph_four :
    IsSignificantTree (pathGraph 4) ∧ ¬ IsStrictlySignificantTree (pathGraph 4) := by
  have hdeg : ∀ u : Fin 4, (pathGraph 4).degree u ≤ 2 := fun u ↦ by
    rw [pathGraph_degree_eq (by omega) u]
    split_ifs <;> omega
  refine ⟨isSignificantTree_of_degree_le_two (pathGraph 4)
      (isTree_pathGraph.mpr (by decide)) hdeg, ?_⟩
  rw [isStrictlySignificantTree_iff_of_degree_le_two (pathGraph 4)
    (isTree_pathGraph.mpr (by decide)) hdeg]
  decide

/-- Concrete equality witness for the repaired branching bound: `doubleStarGraph` achieves exact
equality in both `2 + ∑_{d_u ≥ 3} (d_u - 3)` and `1 + (d_r - 2)`, and is strictly
significant. -/
theorem isStrictlySignificantTree_doubleStarGraph_sharp :
    IsStrictlySignificantTree doubleStarGraph ∧
      (posCount doubleStarGraph : ℤ) - negCount doubleStarGraph =
        2 + ∑ u : Fin 6, (if 3 ≤ doubleStarGraph.degree u
          then (doubleStarGraph.degree u : ℤ) - 3 else 0) := by
  refine ⟨isStrictlySignificantTree_of_exists_isBranchingPoint doubleStarGraph
      isTree_doubleStarGraph ⟨0, branchingPoints_doubleStarGraph.1⟩, ?_⟩
  rcases doubleStarGraph_degree_vals with ⟨d0, d1, d2, d3, d4, d5⟩
  rw [Fin.sum_univ_six, d0, d1, d2, d3, d4, d5,
    posCount_doubleStarGraph, negCount_doubleStarGraph]
  norm_num

end RepairedBranching

end Papers.arxiv_2505_21774
