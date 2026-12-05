module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.Conjecture
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Source Mathematical Errata and Repairs (`arXiv:2508.12804`)

Compiling genuine-carrier counterexamples and sharp repairs for the three mathematical errata
identified in `d-distance-bipartite.tex` (`arXiv:2508.12804`):

1. **Corollary `cor:bipartite-graphs-upper-bound-gamma_d^1` (`L169–172`, missing `G.Connected`)**:
   the corollary omits the connectedness hypothesis of `thm:bipartite-graphs-gamma_d^1-partition`.
   `disconnected_bipartite_counterexample` constructs `pathGraph d ⊕g pathGraph 2` for every
   `d ≥ 1` (`n = d + 2 ≥ d + 1`, bipartite, disconnected, `γ_d^1 = 2 > (d + 2) / (d + 1)`).
   The sharp repaired bound is `indepDistDomNum_le_of_connected_isBipartite`.

2. **Theorem `thm:trees-upper-bound+leaves-gamma_d^1` Case 1 (`L631–638`, sign typo)**:
   the proof states `ℓ' ≤ ℓ - 2(p - 1) + 1 = ℓ - 2p - 1` instead of `ℓ - 2p + 3`, propagating
   `-2p - 1` to `L638`. `case1WitnessTree` gives a concrete `12`-vertex tree for `d = 2`
   satisfying every hypothesis of `thm:trees-upper-bound+leaves-gamma_d^1` and Case 1 (`L626`,
   no $P_3$-support vertex, no $(P_1, P_j)$-support vertex, all other children of `v_4` have
   degree `≥ 3`), for which `ℓ = 4`, `p = 2`, `ℓ' = 3 > ℓ - 2p - 1`, while equality holds in the
   repaired bound `ℓ' = ℓ - 2p + 3` (`case1_diam_reduction`).

3. **Corollary `cor:piecewise-function` Branch 3 (`L703, L706`, strictness in exact arithmetic)**:
   for `d ≥ 2`, `n ≥ d + ℓ`, and `(d + 1) * ℓ < n`, exact equality
   `γ_d^1(T) = (n + ℓ) / (d + 2)` in `ℚ` (or `ℝ`) is impossible
   (`piecewise_leaf_bounds_branch3_strict`); sharpness holds only for natural-number floor
   division `⌊(n + ℓ) / (d + 2)⌋` (`piecewise_leaf_bounds_sharp`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Disconnected Bipartite Counterexample (`cor:bipartite-graphs-upper-bound-gamma_d^1`) -/

section DisconnectedBipartiteErratum

/-- **Erratum 1 (`cor:bipartite-graphs-upper-bound-gamma_d^1`, `L169–172`)**:
for every `d ≥ 1`, the disjoint union `G := pathGraph d ⊕g pathGraph 2` is bipartite, has order
`d + 2 ≥ d + 1`, is disconnected, satisfies `G.indepDistDomNum d = 2`, and violates
`(d + 1) * G.indepDistDomNum d ≤ |V(G)|` (hence also violates `γ_d^1(G) ≤ n / (d + 1)` in `ℚ`).
The sharp connected repair is `indepDistDomNum_le_of_connected_isBipartite`. -/
theorem disconnected_bipartite_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let G : SimpleGraph (Fin d ⊕ Fin 2) := pathGraph d ⊕g pathGraph 2
    G.IsBipartite ∧ ¬ G.Connected ∧ d + 1 ≤ Fintype.card (Fin d ⊕ Fin 2) ∧
      G.indepDistDomNum d = 2 ∧
      Fintype.card (Fin d ⊕ Fin 2) < (d + 1) * G.indepDistDomNum d ∧
      ((Fintype.card (Fin d ⊕ Fin 2) : ℕ) : ℚ) / (d + 1 : ℚ) < (G.indepDistDomNum d : ℚ) := by
  classical
  dsimp only
  let G : SimpleGraph (Fin d ⊕ Fin 2) := pathGraph d ⊕g pathGraph 2
  have hbip : G.IsBipartite :=
    SimpleGraph.colorable_sum.mpr ⟨IsBipartite.pathGraph d, IsBipartite.pathGraph 2⟩
  have hnconn : ¬ G.Connected := fun hconn ↦
    SimpleGraph.not_reachable_sum_inl_inr (G := pathGraph d) (H := pathGraph 2)
      ⟨0, hd⟩ 0 (hconn (.inl ⟨0, hd⟩) (.inr 0))
  have hcard : Fintype.card (Fin d ⊕ Fin 2) = d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
  have hind_eq : G.indepDistDomNum d = 2 := by
    refine le_antisymm ?_ ?_
    · let a₀ : Fin d ⊕ Fin 2 := .inl ⟨0, hd⟩
      let a₁ : Fin d ⊕ Fin 2 := .inr 0
      let S : Finset (Fin d ⊕ Fin 2) := {a₀, a₁}
      have hne : a₀ ≠ a₁ := Sum.inl_ne_inr
      have hind : G.IsIndepSet (S : Set (Fin d ⊕ Fin 2)) := by
        rintro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, S] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj
        · exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm
        · exact hxy rfl
      have hdom : G.IsDistDominatingSet d (S : Set (Fin d ⊕ Fin 2)) := fun z ↦ by
        rcases z with i | j
        · refine ⟨a₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
          have hle := (SimpleGraph.Embedding.sumInl (G := pathGraph d)
            (H := pathGraph 2)).toHom.edist_le i ⟨0, hd⟩
          have hconn_p : (pathGraph d).Connected := isTree_pathGraph.mpr (by omega) |>.connected
          rw [← (hconn_p i ⟨0, hd⟩).coe_dist_eq_edist, pathGraph_dist] at hle
          have hi : i.val < d := i.isLt
          exact hle.trans (Nat.cast_le.mpr (by dsimp; omega))
        · refine ⟨a₁, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)), ?_⟩
          have hle := (SimpleGraph.Embedding.sumInr (G := pathGraph d)
            (H := pathGraph 2)).toHom.edist_le j 0
          have hconn_p : (pathGraph 2).Connected := isTree_pathGraph.mpr (by decide) |>.connected
          rw [← (hconn_p j 0).coe_dist_eq_edist, pathGraph_dist] at hle
          have hj : j.val < 2 := j.isLt
          exact hle.trans (Nat.cast_le.mpr (by dsimp; omega))
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
        (Finset.card_pair hne)
    · obtain ⟨D, hD, hDcard⟩ := G.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos hd
      obtain ⟨w₁, hw₁, hd₁⟩ := hD.isDistDominatingSet (.inl ⟨0, hd⟩)
      obtain ⟨w₂, hw₂, hd₂⟩ := hD.isDistDominatingSet (.inr 0)
      have hw₁_inl : ∃ i : Fin d, w₁ = .inl i := by
        rcases w₁ with i | j
        · exact ⟨i, rfl⟩
        · exfalso
          have htop : G.edist (.inl ⟨0, hd⟩) (.inr j) = ⊤ :=
            SimpleGraph.edist_eq_top_of_not_reachable
              (SimpleGraph.not_reachable_sum_inl_inr (G := pathGraph d) (H := pathGraph 2)
                ⟨0, hd⟩ j)
          rw [htop] at hd₁
          exact (lt_irrefl (⊤ : ℕ∞)) (lt_of_le_of_lt hd₁ (ENat.natCast_lt_top d))
      have hw₂_inr : ∃ j : Fin 2, w₂ = .inr j := by
        rcases w₂ with i | j
        · exfalso
          have htop : G.edist (.inr (0 : Fin 2)) (.inl i) = ⊤ :=
            SimpleGraph.edist_eq_top_of_not_reachable fun h ↦
              SimpleGraph.not_reachable_sum_inl_inr (G := pathGraph d) (H := pathGraph 2)
                i 0 h.symm
          rw [htop] at hd₂
          exact (lt_irrefl (⊤ : ℕ∞)) (lt_of_le_of_lt hd₂ (ENat.natCast_lt_top d))
        · exact ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := hw₁_inl
      obtain ⟨j, rfl⟩ := hw₂_inr
      have hne : (Sum.inl i : Fin d ⊕ Fin 2) ≠ Sum.inr j := Sum.inl_ne_inr
      have hsub : ({.inl i, .inr j} : Finset (Fin d ⊕ Fin 2)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      omega
  have hlt_nat : Fintype.card (Fin d ⊕ Fin 2) < (d + 1) * G.indepDistDomNum d := by
    rw [hcard, hind_eq]
    omega
  have hlt_rat :
      ((Fintype.card (Fin d ⊕ Fin 2) : ℕ) : ℚ) / (d + 1 : ℚ) < (G.indepDistDomNum d : ℚ) := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (show Fintype.card (Fin d ⊕ Fin 2) < G.indepDistDomNum d * (d + 1) by
      rw [mul_comm]; exact hlt_nat)
  exact ⟨hbip, hnconn, by omega, hind_eq, hlt_nat, hlt_rat⟩

end DisconnectedBipartiteErratum

/-! ### 2. Case 1 Leaf-Bound Sign Typo Witness (`thm:trees-upper-bound+leaves-gamma_d^1`) -/

section Case1LeafTypoErratum

/-- Decidable edge predicate for `case1WitnessTree`. -/
@[expose] def case1EdgeBool (a b : Fin 12) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 6 && b == 7) || (a == 2 && b == 8) || (a == 8 && b == 9) ||
  (a == 5 && b == 10) || (a == 10 && b == 11)

/-- Concrete `12`-vertex witness tree for `d = 2` having spine `0-1-2-3-4-5-6-7` and two
length-`2` pendant branches `2-8-9` and `5-10-11`. -/
@[expose] def case1WitnessTree : SimpleGraph (Fin 12) where
  Adj u v := (case1EdgeBool u v || case1EdgeBool v u) = true
  symm.symm _ _ h := by rw [Bool.or_comm]; exact h
  loopless.irrefl x h := by revert x h; decide

/-- Adjacency in `case1WitnessTree` is decidable. -/
scoped instance instDecidableRelCase1WitnessTreeAdj : DecidableRel case1WitnessTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((case1EdgeBool u v || case1EdgeBool v u) = true))

private lemma case1_reachable_zero : ∀ x : Fin 12, case1WitnessTree.Reachable x 0
  | 0 => .refl _
  | 1 => Adj.reachable (by decide)
  | 2 => (Adj.reachable (by decide : case1WitnessTree.Adj 2 1)).trans (case1_reachable_zero 1)
  | 3 => (Adj.reachable (by decide : case1WitnessTree.Adj 3 2)).trans (case1_reachable_zero 2)
  | 4 => (Adj.reachable (by decide : case1WitnessTree.Adj 4 3)).trans (case1_reachable_zero 3)
  | 5 => (Adj.reachable (by decide : case1WitnessTree.Adj 5 4)).trans (case1_reachable_zero 4)
  | 6 => (Adj.reachable (by decide : case1WitnessTree.Adj 6 5)).trans (case1_reachable_zero 5)
  | 7 => (Adj.reachable (by decide : case1WitnessTree.Adj 7 6)).trans (case1_reachable_zero 6)
  | 8 => (Adj.reachable (by decide : case1WitnessTree.Adj 8 2)).trans (case1_reachable_zero 2)
  | 9 => (Adj.reachable (by decide : case1WitnessTree.Adj 9 8)).trans (case1_reachable_zero 8)
  | 10 => (Adj.reachable (by decide : case1WitnessTree.Adj 10 5)).trans (case1_reachable_zero 5)
  | 11 => (Adj.reachable (by decide : case1WitnessTree.Adj 11 10)).trans (case1_reachable_zero 10)

/-- `case1WitnessTree` is a tree. -/
theorem isTree_case1WitnessTree : case1WitnessTree.IsTree := by
  have hconn : case1WitnessTree.Connected := ⟨fun u v ↦
    (case1_reachable_zero u).trans (case1_reachable_zero v).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let E : Finset (Sym2 (Fin 12)) :=
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7),
     s(2, 8), s(8, 9), s(5, 10), s(10, 11)}
  have hE_eq : (E : Set (Sym2 (Fin 12))) = case1WitnessTree.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
        rw [Finset.mem_coe, SimpleGraph.mem_edgeSet]
        revert a b
        decide
  have hE_card : E.card = 11 := by decide
  rw [← hE_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hE_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private def case1Height : Fin 12 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 3 | 9 => 4 | 10 => 6 | 11 => 7

private lemma case1Height_adj_le : ∀ {x y : Fin 12},
    case1WitnessTree.Adj x y → case1Height y ≤ case1Height x + 1 := by
  have hdec : ∀ x y : Fin 12,
      case1WitnessTree.Adj x y → case1Height y ≤ case1Height x + 1 := by decide
  intro x y hxy
  exact hdec x y hxy

private lemma case1Height_walk_le :
    ∀ {x y : Fin 12} (w : case1WitnessTree.Walk x y), case1Height y ≤ case1Height x + w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
      have ih := case1Height_walk_le q
      have hs := case1Height_adj_le hadj
      rw [Walk.length_cons]
      omega

private lemma case1_dist_le_two_of_left : ∀ u ∈ ({0, 1, 2, 3, 8, 9} : Finset (Fin 12)),
    case1WitnessTree.dist u 2 ≤ 2 := by
  intro u hu
  fin_cases u <;> simp at hu
  · exact (case1WitnessTree.dist_le
      (Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide) Walk.nil))).trans
      (by decide)
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 2) (by decide) Walk.nil)).trans (by decide)
  · simp
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 2) (by decide) Walk.nil)).trans (by decide)
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 2) (by decide) Walk.nil)).trans (by decide)
  · exact (case1WitnessTree.dist_le
      (Walk.cons (v := 8) (by decide) (Walk.cons (v := 2) (by decide) Walk.nil))).trans
      (by decide)

private lemma case1_dist_le_two_of_right : ∀ u ∈ ({4, 5, 6, 7, 10, 11} : Finset (Fin 12)),
    case1WitnessTree.dist u 5 ≤ 2 := by
  intro u hu
  fin_cases u <;> simp at hu
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 5) (by decide) Walk.nil)).trans (by decide)
  · simp
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 5) (by decide) Walk.nil)).trans (by decide)
  · exact (case1WitnessTree.dist_le
      (Walk.cons (v := 6) (by decide) (Walk.cons (v := 5) (by decide) Walk.nil))).trans
      (by decide)
  · exact (case1WitnessTree.dist_le (Walk.cons (v := 5) (by decide) Walk.nil)).trans (by decide)
  · exact (case1WitnessTree.dist_le
      (Walk.cons (v := 10) (by decide) (Walk.cons (v := 5) (by decide) Walk.nil))).trans
      (by decide)

private lemma case1_diam_eq_seven : case1WitnessTree.diam = 7 := by
  have hconn := isTree_case1WitnessTree.connected
  have hdist25 : case1WitnessTree.dist 2 5 ≤ 3 :=
    (case1WitnessTree.dist_le
      (Walk.cons (v := 3) (by decide)
        (Walk.cons (v := 4) (by decide) (Walk.cons (v := 5) (by decide) Walk.nil)))).trans
      (by decide)
  have hdist_le7 : ∀ u v : Fin 12, case1WitnessTree.dist u v ≤ 7 := fun u v ↦ by
    have hsplit : ∀ x : Fin 12,
        x ∈ ({0, 1, 2, 3, 8, 9} : Finset (Fin 12)) ∨
          x ∈ ({4, 5, 6, 7, 10, 11} : Finset (Fin 12)) := fun x ↦ by
      fin_cases x <;> simp
    rcases hsplit u with huL | huR <;> rcases hsplit v with hvL | hvR
    · have h1 := case1_dist_le_two_of_left u huL
      have h2 := case1_dist_le_two_of_left v hvL
      have htri := hconn.dist_triangle (u := u) (v := 2) (w := v)
      rw [SimpleGraph.dist_comm (u := 2) (v := v)] at htri
      omega
    · have h1 := case1_dist_le_two_of_left u huL
      have h2 := case1_dist_le_two_of_right v hvR
      have htri1 := hconn.dist_triangle (u := u) (v := 2) (w := v)
      have htri2 := hconn.dist_triangle (u := 2) (v := 5) (w := v)
      rw [SimpleGraph.dist_comm (u := 5) (v := v)] at htri2
      omega
    · have h1 := case1_dist_le_two_of_right u huR
      have h2 := case1_dist_le_two_of_left v hvL
      have htri1 := hconn.dist_triangle (u := u) (v := 5) (w := v)
      have htri2 := hconn.dist_triangle (u := 5) (v := 2) (w := v)
      rw [SimpleGraph.dist_comm (u := 5) (v := 2)] at htri2
      rw [SimpleGraph.dist_comm (u := 2) (v := v)] at htri2
      omega
    · have h1 := case1_dist_le_two_of_right u huR
      have h2 := case1_dist_le_two_of_right v hvR
      have htri := hconn.dist_triangle (u := u) (v := 5) (w := v)
      rw [SimpleGraph.dist_comm (u := 5) (v := v)] at htri
      omega
  have hdist07_ge : 7 ≤ case1WitnessTree.dist 0 7 := by
    obtain ⟨q, hq⟩ := (hconn 0 7).exists_walk_length_eq_dist
    have hl := case1Height_walk_le q
    rw [hq] at hl
    simpa [case1Height] using hl
  have hdiam_le : case1WitnessTree.diam ≤ 7 := by
    obtain ⟨a, b, hab⟩ := case1WitnessTree.exists_dist_eq_diam
    have := hdist_le7 a b
    omega
  have hdiam_ge : 7 ≤ case1WitnessTree.diam :=
    hdist07_ge.trans (case1WitnessTree.dist_le_diam
      (connected_iff_ediam_ne_top.mp hconn) (u := 0) (v := 7))
  omega

private lemma case1_degree_eq_card_filter (x : Fin 12) :
    case1WitnessTree.degree x =
      (Finset.univ.filter fun y : Fin 12 ↦ case1WitnessTree.Adj x y).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma pathGraph_degree_le_two {k : ℕ} (i : Fin k) : (pathGraph k).degree i ≤ 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (pathGraph k).neighborFinset i ⊆
      ({⟨i.val - 1, by have := i.isLt; omega⟩,
        ⟨min (i.val + 1) (k - 1), by have := i.isLt; omega⟩} : Finset (Fin k)) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hj with h | h
    · right; apply Fin.ext; dsimp; have := j.isLt; omega
    · left; apply Fin.ext; dsimp; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma case1_degree_induce_le_two_of_isAttachedPath {v u : Fin 12} {k : ℕ}
    (hp : IsAttachedPath case1WitnessTree v u k) :
    ∀ z ∈ case1WitnessTree.bridgeReachSet u v, case1WitnessTree.degree z ≤ 2 := by
  classical
  have hT := isTree_case1WitnessTree
  obtain ⟨hk1, hvu, e, he0⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  intro z hz
  by_cases hzu : z = u
  · subst hzu
    have hadd := degree_induce_bridgeReachSet_root_add_one hT hvu
    have hdeg_e : (pathGraph k).degree
        (e ⟨z, case1WitnessTree.self_mem_bridgeReachSet z v⟩) ≤ 1 := by
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
      · have h0 : (pathGraph 1).degree
            (e ⟨z, case1WitnessTree.self_mem_bridgeReachSet z v⟩) = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp [Fin.eq_zero w, Fin.eq_zero (e _)]
        omega
      · exact (pathGraph_degree_le_one_iff hk2 _).mpr (Or.inl he0)
    rw [e.degree_eq] at hdeg_e
    have hadd' : (case1WitnessTree.induce (case1WitnessTree.bridgeReachSet z v)).degree
        ⟨z, case1WitnessTree.self_mem_bridgeReachSet z v⟩ + 1 = case1WitnessTree.degree z := by
      convert hadd
    omega
  · have hdeg_le : (pathGraph k).degree (e ⟨z, hz⟩) ≤ 2 := pathGraph_degree_le_two _
    rw [e.degree_eq] at hdeg_le
    have hdeq : (case1WitnessTree.induce (case1WitnessTree.bridgeReachSet u v)).degree ⟨z, hz⟩ =
        case1WitnessTree.degree z := by
      convert degree_induce_bridgeReachSet_eq_of_ne hT hvu
        (show (⟨z, hz⟩ : case1WitnessTree.bridgeReachSet u v).1 ≠ u from hzu)
    omega

private def case1IsPendantEdge (v u : Fin 12) : Bool :=
  (v == 1 && u == 0) || (v == 8 && u == 9) || (v == 6 && u == 7) || (v == 10 && u == 11) ||
  (v == 2 && u == 1) || (v == 2 && u == 8) || (v == 5 && u == 6) || (v == 5 && u == 10)

private def case1WitnessPath : Fin 12 → Fin 12 → Fin 12 × Fin 12
  | 0, 1 => (2, 2) | 1, 2 => (2, 2) | 9, 8 => (2, 2) | 8, 2 => (2, 2)
  | 5, 4 => (3, 2) | 4, 3 => (2, 2) | 3, 2 => (2, 2)
  | 7, 6 => (5, 5) | 6, 5 => (5, 5) | 11, 10 => (5, 5) | 10, 5 => (5, 5)
  | 2, 3 => (4, 5) | 3, 4 => (5, 5) | 4, 5 => (5, 5)
  | _, _ => (0, 2)

private lemma reachable_deleteEdges_mem_two_or_five {v u : Fin 12}
    (hadj : case1WitnessTree.Adj v u) (hnot : case1IsPendantEdge v u = false) :
    (2 ∈ case1WitnessTree.bridgeReachSet u v) ∨ (5 ∈ case1WitnessTree.bridgeReachSet u v) := by
  have hdec : ∀ a b : Fin 12,
      case1WitnessTree.Adj a b → case1IsPendantEdge a b = false →
        let mt := case1WitnessPath a b
        (mt.2 = 2 ∨ mt.2 = 5) ∧
          (case1WitnessTree.Adj b mt.1 ∨ b = mt.1) ∧ s(b, mt.1) ≠ s(b, a) ∧
          (case1WitnessTree.Adj mt.1 mt.2 ∨ mt.1 = mt.2) ∧ s(mt.1, mt.2) ≠ s(b, a) := by
    decide
  obtain ⟨ht, h1, hn1, h2, hn2⟩ := hdec v u hadj hnot
  have hstep : ∀ {a b : Fin 12},
      (case1WitnessTree.Adj a b ∨ a = b) → s(a, b) ≠ s(u, v) →
        (case1WitnessTree.deleteEdges {s(u, v)}).Reachable a b := fun hab hne ↦ by
    rcases hab with h | rfl
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨h, by simpa [Set.mem_singleton_iff] using hne⟩)
    · exact .refl _
  have hr : (case1WitnessTree.deleteEdges {s(u, v)}).Reachable u (case1WitnessPath v u).2 :=
    (hstep h1 hn1).trans (hstep h2 hn2)
  rcases ht with h2eq | h5eq
  · left; exact mem_bridgeReachSet.mpr (h2eq ▸ hr)
  · right; exact mem_bridgeReachSet.mpr (h5eq ▸ hr)

private lemma bridgeReachSet_eq_of_cut {v u : Fin 12} {S : Finset (Fin 12)}
    (hu : u ∈ S)
    (hcut : ∀ a ∈ S, ∀ b ∉ S, case1WitnessTree.Adj a b → a = u ∧ b = v)
    (hreach : ∀ x ∈ S, x ∈ case1WitnessTree.bridgeReachSet u v) :
    case1WitnessTree.bridgeReachSet u v = (S : Set (Fin 12)) := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ hreach z hz⟩
  obtain ⟨q⟩ := mem_bridgeReachSet.mp hz
  suffices ∀ {x y : Fin 12},
      (case1WitnessTree.deleteEdges {s(u, v)}).Walk x y → x ∈ S → y ∈ S from this q hu
  intro x y w hx
  induction w with
  | nil => exact hx
  | @cons a b _ hstep _ ih =>
      obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hstep
      apply ih
      by_contra hb
      obtain ⟨rfl, rfl⟩ := hcut a hx b hb hab
      exact hne (Set.mem_singleton_iff.mpr rfl)

private lemma case1_attachedPath_imp {v u : Fin 12} {k : ℕ}
    (hp : IsAttachedPath case1WitnessTree v u k) :
    (v = 1 ∧ u = 0 ∧ k = 1) ∨ (v = 8 ∧ u = 9 ∧ k = 1) ∨
      (v = 6 ∧ u = 7 ∧ k = 1) ∨ (v = 10 ∧ u = 11 ∧ k = 1) ∨
      (v = 2 ∧ u = 1 ∧ k = 2) ∨ (v = 2 ∧ u = 8 ∧ k = 2) ∨
      (v = 5 ∧ u = 6 ∧ k = 2) ∨ (v = 5 ∧ u = 10 ∧ k = 2) := by
  have hdeg_le := case1_degree_induce_le_two_of_isAttachedPath hp
  obtain ⟨_, hvu, _, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  have hdeg2 : case1WitnessTree.degree 2 = 3 := by
    rw [case1_degree_eq_card_filter]; decide
  have hdeg5 : case1WitnessTree.degree 5 = 3 := by
    rw [case1_degree_eq_card_filter]; decide
  have hnot25 : ¬ ((2 ∈ case1WitnessTree.bridgeReachSet u v) ∨
      (5 ∈ case1WitnessTree.bridgeReachSet u v)) := by
    rintro (h2 | h5)
    · have := hdeg_le 2 h2; omega
    · have := hdeg_le 5 h5; omega
  have hpend : case1IsPendantEdge v u = true := by
    by_contra hno
    have hf : case1IsPendantEdge v u = false := Bool.eq_false_iff.mpr hno
    exact hnot25 (reachable_deleteEdges_mem_two_or_five hvu hf)
  have hcard : Nat.card (case1WitnessTree.bridgeReachSet u v) = k :=
    card_bridgeReachSet_of_isAttachedPath hp
  have hstep1 : ∀ {b : Fin 12}, case1WitnessTree.Adj u b → s(u, b) ≠ s(u, v) →
      b ∈ case1WitnessTree.bridgeReachSet u v := fun hab hne ↦
    mem_bridgeReachSet.mpr (Adj.reachable (deleteEdges_adj.mpr
      ⟨hab, by simpa [Set.mem_singleton_iff] using hne⟩))
  have hleaf_case : ∀ {v₀ u₀ : Fin 12}, v = v₀ → u = u₀ →
      (∀ w : Fin 12, case1WitnessTree.Adj u₀ w → w = v₀) → k = 1 := fun hv hu huniq ↦ by
    subst hv hu
    have hbr : case1WitnessTree.bridgeReachSet u v = ({u} : Finset (Fin 12)) := by
      refine bridgeReachSet_eq_of_cut (Finset.mem_singleton_self _) ?_ ?_
      · intro a ha b hb hab
        rw [Finset.mem_singleton] at ha
        subst ha
        exact ⟨rfl, huniq b hab⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact case1WitnessTree.self_mem_bridgeReachSet _ _
    rw [hbr, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_singleton] at hcard
    exact hcard.symm
  have hlen2_case : ∀ {v₀ u₀ l₀ : Fin 12}, v = v₀ → u = u₀ → u₀ ≠ l₀ →
      (∀ a ∈ ({u₀, l₀} : Finset (Fin 12)), ∀ b ∉ ({u₀, l₀} : Finset (Fin 12)),
        case1WitnessTree.Adj a b → a = u₀ ∧ b = v₀) →
      case1WitnessTree.Adj u₀ l₀ → s(u₀, l₀) ≠ s(u₀, v₀) → k = 2 := by
    intro v₀ u₀ l₀ hv hu hne hcut hadj hne_e
    subst hv hu
    have hbr : case1WitnessTree.bridgeReachSet u v = ({u, l₀} : Finset (Fin 12)) := by
      refine bridgeReachSet_eq_of_cut (Finset.mem_insert_self _ _) hcut ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact case1WitnessTree.self_mem_bridgeReachSet _ _
      · exact hstep1 hadj hne_e
    rw [hbr, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne] at hcard
    exact hcard.symm
  dsimp only [case1IsPendantEdge] at hpend
  fin_cases v <;> fin_cases u <;> simp at hpend
  · exact Or.inl ⟨rfl, rfl, hleaf_case rfl rfl (by decide)⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
      hlen2_case (l₀ := 0) rfl rfl (by decide) (by decide) (by decide) (by decide)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
      hlen2_case (l₀ := 9) rfl rfl (by decide) (by decide) (by decide) (by decide)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
      hlen2_case (l₀ := 7) rfl rfl (by decide) (by decide) (by decide) (by decide)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl,
      hlen2_case (l₀ := 11) rfl rfl (by decide) (by decide) (by decide) (by decide)⟩))))))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hleaf_case rfl rfl (by decide)⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl, hleaf_case rfl rfl (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hleaf_case rfl rfl (by decide)⟩)))

/-- **Erratum 2 (`thm:trees-upper-bound+leaves-gamma_d^1` Case 1, `L631–638`)**:
on `case1WitnessTree` (`12` vertices, `d = 2`), every hypothesis of
`thm:trees-upper-bound+leaves-gamma_d^1` and Case 1 (`case1_diam_reduction`) holds along the
diametrical path `p : 0-1-2-3-4-5-6-7`, with `ℓ = 4`, `p = deg(3) = 2`, and `ℓ' = 3`.
This falsifies the paper's printed intermediate leaf inequality `ℓ' ≤ ℓ - 2p - 1` (`L633`,
propagated to `L638`) in both `ℤ` and `ℕ`, while attaining exact equality in the repaired bound
`ℓ' + 2(p - 1) = ℓ + 1` (`ℓ' = ℓ - 2p + 3`, `case1_diam_reduction`). -/
theorem case1_leaf_typo_counterexample :
    ∃ (p : case1WitnessTree.Walk 0 7),
      case1WitnessTree.IsTree ∧
      p.length = case1WitnessTree.dist 0 7 ∧ p.length = case1WitnessTree.diam ∧
      2 * 2 + 2 ≤ case1WitnessTree.diam ∧
      (∀ w, ¬ IsPathSupportVertex case1WitnessTree 3 w) ∧
      (∀ z a b, 1 ≤ a → a ≤ 2 - 1 → 1 ≤ b → b ≤ 2 →
        ¬ IsDoublePathSupportVertex case1WitnessTree a b z) ∧
      p.getVert 3 = 3 ∧ p.getVert 4 = 4 ∧
      (∀ v, case1WitnessTree.Adj (p.getVert 3) v → v ≠ p.getVert 4 →
        3 ≤ case1WitnessTree.degree v) ∧
      (let l := case1WitnessTree.leafSet.ncard
       let pdeg := case1WitnessTree.degree (p.getVert 3)
       let l' := (case1WitnessTree.induce
         (case1WitnessTree.bridgeReachSet (p.getVert 4) (p.getVert 3))).leafSet.ncard
       l = 4 ∧ pdeg = 2 ∧ l' = 3 ∧
         (l : ℤ) - 2 * (pdeg : ℤ) - 1 < (l' : ℤ) ∧
         l - 2 * pdeg - 1 < l' ∧
         l' + 2 * (pdeg - 1) = l + 1 ∧
         (l' : ℤ) = (l : ℤ) - 2 * (pdeg : ℤ) + 3) := by
  classical
  have hT := isTree_case1WitnessTree
  have hdiam := case1_diam_eq_seven
  let p : case1WitnessTree.Walk 0 7 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
      (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
        (Walk.cons (v := 5) (by decide) (Walk.cons (v := 6) (by decide)
          (Walk.cons (v := 7) (by decide) Walk.nil))))))
  have hplen : p.length = 7 := rfl
  have hp : p.length = case1WitnessTree.dist 0 7 := by
    have hle := case1WitnessTree.dist_le p
    obtain ⟨q, hq⟩ := (hT.connected 0 7).exists_walk_length_eq_dist
    have hl := case1Height_walk_le q
    rw [hq] at hl
    have hge : 7 ≤ case1WitnessTree.dist 0 7 := by simpa [case1Height] using hl
    omega
  have hps : p.length = case1WitnessTree.diam := by omega
  have hno_pd1 : ∀ w, ¬ IsPathSupportVertex case1WitnessTree 3 w := by
    intro w hpv
    rw [isPathSupportVertex_iff] at hpv
    obtain ⟨u, hu⟩ := hpv
    rcases case1_attachedPath_imp hu with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ |
      ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega
  have hno_dbl : ∀ z a b, 1 ≤ a → a ≤ 2 - 1 → 1 ≤ b → b ≤ 2 →
      ¬ IsDoublePathSupportVertex case1WitnessTree a b z := by
    intro z a b ha1 had hb1 hbd hdbl
    rw [isDoublePathSupportVertex_iff] at hdbl
    obtain ⟨u₁, u₂, hne, hp₁, hp₂⟩ := hdbl
    have ha : a = 1 := by omega
    subst ha
    rcases case1_attachedPath_imp hp₁ with
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;>
      try omega
    all_goals
      rcases case1_attachedPath_imp hp₂ with
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
          ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      all_goals first | exact hne h2.symm | exact absurd h1 (by decide)
  have hcase1 : ∀ v, case1WitnessTree.Adj (p.getVert 3) v → v ≠ p.getVert 4 →
      3 ≤ case1WitnessTree.degree v := fun v hadj hne ↦ by
    change case1WitnessTree.Adj 3 v at hadj
    change v ≠ 4 at hne
    have hv2 : v = 2 := by revert v hadj hne; decide
    subst hv2
    rw [case1_degree_eq_card_filter]
    decide
  have hdeg_vert : ∀ x : Fin 12,
      case1WitnessTree.degree x = 1 ↔ x ∈ ({0, 7, 9, 11} : Finset (Fin 12)) := fun x ↦ by
    rw [case1_degree_eq_card_filter]
    revert x
    decide
  have hleaf_fin : case1WitnessTree.leafFinset = {0, 7, 9, 11} := by
    ext x
    rw [mem_leafFinset, isLeaf_iff_degree_eq_one, hdeg_vert]
  have hl : case1WitnessTree.leafSet.ncard = 4 := by
    rw [← case1WitnessTree.card_leafFinset_eq_ncard_leafSet, hleaf_fin]
    decide
  have hpdeg : case1WitnessTree.degree (p.getVert 3) = 2 := by
    change case1WitnessTree.degree 3 = 2
    rw [case1_degree_eq_card_filter]
    decide
  let S' := case1WitnessTree.bridgeReachSet 4 3
  have hS'_eq : S' = ({4, 5, 6, 7, 10, 11} : Finset (Fin 12)) := by
    refine bridgeReachSet_eq_of_cut (by decide) (by decide) fun x hx ↦ ?_
    have hstep : ∀ {a b : Fin 12}, case1WitnessTree.Adj a b → s(a, b) ≠ s(4, 3) →
        (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable a b := fun hab hne ↦
      Adj.reachable (deleteEdges_adj.mpr ⟨hab, by simpa [Set.mem_singleton_iff] using hne⟩)
    have h45 : (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable 4 5 :=
      hstep (by decide : case1WitnessTree.Adj 4 5) (by decide)
    have h56 : (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable 5 6 :=
      hstep (by decide : case1WitnessTree.Adj 5 6) (by decide)
    have h67 : (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable 6 7 :=
      hstep (by decide : case1WitnessTree.Adj 6 7) (by decide)
    have h510 : (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable 5 10 :=
      hstep (by decide : case1WitnessTree.Adj 5 10) (by decide)
    have h1011 : (case1WitnessTree.deleteEdges {s(4, 3)}).Reachable 10 11 :=
      hstep (by decide : case1WitnessTree.Adj 10 11) (by decide)
    fin_cases x <;> simp at hx
    · exact case1WitnessTree.self_mem_bridgeReachSet 4 3
    · exact mem_bridgeReachSet.mpr h45
    · exact mem_bridgeReachSet.mpr (h45.trans h56)
    · exact mem_bridgeReachSet.mpr ((h45.trans h56).trans h67)
    · exact mem_bridgeReachSet.mpr (h45.trans h510)
    · exact mem_bridgeReachSet.mpr ((h45.trans h510).trans h1011)
  have : Fintype S' := Fintype.ofFinite S'
  let T' := case1WitnessTree.induce S'
  have hdeg4 : case1WitnessTree.degree 4 = 2 := by
    rw [case1_degree_eq_card_filter]; decide
  have hadj34 : case1WitnessTree.Adj 3 4 := by decide
  have hleaf_T' : T'.leafFinset.image Subtype.val = {4, 7, 11} := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hw
      have hwS : w.1 ∈ ({4, 5, 6, 7, 10, 11} : Finset (Fin 12)) := by
        rw [← Finset.mem_coe, ← hS'_eq]
        exact w.2
      by_cases hw4 : w.1 = 4
      · simp [hw4]
      · have hdeq : T'.degree w = case1WitnessTree.degree w.1 := by
          convert degree_induce_bridgeReachSet_eq_of_ne hT hadj34 hw4
        rw [hdeq, hdeg_vert] at hw
        rcases w with ⟨y, _⟩
        fin_cases y <;> simp_all
    · intro hx
      have hxS : x ∈ S' := by
        rw [hS'_eq, Finset.mem_coe]
        fin_cases x <;> simp_all
      refine ⟨⟨x, hxS⟩, ?_, rfl⟩
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one]
      by_cases hx4 : x = 4
      · subst hx4
        have hadd : T'.degree ⟨4, hxS⟩ + 1 = case1WitnessTree.degree 4 := by
          convert degree_induce_bridgeReachSet_root_add_one hT hadj34
        omega
      · have hdeq : T'.degree ⟨x, hxS⟩ = case1WitnessTree.degree x := by
          convert degree_induce_bridgeReachSet_eq_of_ne hT hadj34
            (show (⟨x, hxS⟩ : S').1 ≠ 4 from hx4)
        rw [hdeq, hdeg_vert]
        fin_cases x <;> simp_all
  have hl' : T'.leafSet.ncard = 3 := by
    rw [← T'.card_leafFinset_eq_ncard_leafSet,
      ← Finset.card_image_of_injective _ Subtype.val_injective, hleaf_T']
    decide
  have hl'_get : (case1WitnessTree.induce
      (case1WitnessTree.bridgeReachSet (p.getVert 4) (p.getVert 3))).leafSet.ncard = 3 := hl'
  refine ⟨p, hT, hp, hps, by omega, hno_pd1, hno_dbl, rfl, rfl, hcase1, ?_⟩
  dsimp only
  rw [hl, hpdeg, hl'_get]
  decide

end Case1LeafTypoErratum

/-! ### 3. Branch 3 Exact-Arithmetic Strictness (`cor:piecewise-function`, `L703, L706`) -/

section Branch3StrictnessErratum

/-- **Erratum 3 (`cor:piecewise-function` Branch 3, `L703, L706`)**:
for any `d ≥ 2` and any finite tree `T` of order `n ≥ d + ℓ` in Branch 3 (`(d + 1) * ℓ < n`),
both `(d + 2) * γ_d(T) < n + ℓ` and `(d + 2) * γ_d^1(T) < n + ℓ` hold strictly — equality in
`ℚ` (or `ℝ`) is impossible because `mul_indepDistDomNum_eq_card_add_leafSet_iff` requires either
`T ≃g pathGraph d` (`n = d, ℓ = 2`, contradicting `n ≥ d + ℓ`) or `T ∈ 𝒯_d` (`n = (d + 1) * ℓ`,
contradicting `(d + 1) * ℓ < n`). Thus Branch 3 is sharp only under integer floor division
(`piecewise_leaf_bounds_sharp`). -/
theorem piecewise_leaf_bounds_branch3_strict.{u} {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d + T.leafSet.ncard ≤ Fintype.card V)
    (hbranch3 : (d + 1) * T.leafSet.ncard < Fintype.card V) :
    (d + 2) * T.distDomNum d < Fintype.card V + T.leafSet.ncard ∧
      (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard ∧
      (T.distDomNum d : ℚ) ≤ (T.indepDistDomNum d : ℚ) ∧
      (T.indepDistDomNum d : ℚ) <
        ((Fintype.card V + T.leafSet.ncard : ℕ) : ℚ) / (d + 2 : ℚ) := by
  have hle := mul_indepDistDomNum_le_card_add_leafSet hT hd (by omega)
  have hne : (d + 2) * T.indepDistDomNum d ≠ Fintype.card V + T.leafSet.ncard := by
    intro heq
    rcases (mul_indepDistDomNum_eq_card_add_leafSet_iff hT hd (by omega)).mp heq with
      hne | hpc
    · obtain ⟨e⟩ := hne
      have hcard : Fintype.card V = d := by simpa using Fintype.card_congr e.toEquiv
      have hleaf : T.leafSet.ncard = 2 := by
        rw [← Set.ncard_image_of_injective T.leafSet e.injective, e.image_leafSet,
          ncard_leafSet_pathGraph hd]
      omega
    · obtain ⟨_, _, _, _, heq_card, _⟩ := ncard_leafSet_of_isPathCoronaTree hpc
      omega
  have hind_lt : (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard := by omega
  have hdom_le := T.distDomNum_le_indepDistDomNum_of_pos (by omega : 0 < d)
  have hdom_mul_le : (d + 2) * T.distDomNum d ≤ (d + 2) * T.indepDistDomNum d :=
    Nat.mul_le_mul_left (d + 2) hdom_le
  have hdom_lt : (d + 2) * T.distDomNum d < Fintype.card V + T.leafSet.ncard := by omega
  have hrat_le : (T.distDomNum d : ℚ) ≤ (T.indepDistDomNum d : ℚ) := by exact_mod_cast hdom_le
  have hrat_lt :
      (T.indepDistDomNum d : ℚ) < ((Fintype.card V + T.leafSet.ncard : ℕ) : ℚ) / (d + 2 : ℚ) := by
    rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast (show T.indepDistDomNum d * (d + 2) < Fintype.card V + T.leafSet.ncard by
      rw [mul_comm]; exact hind_lt)
  exact ⟨hdom_lt, hind_lt, hrat_le, hrat_lt⟩

/-- Witness comparing `P_{2d+3}` (`piecewise_leaf_bounds_sharp`) in `ℕ` floor division vs exact
rational division: `γ_d(P_{2d+3}) = γ_d^1(P_{2d+3}) = 2 = (n + ℓ) / (d + 2)` in `ℕ`, while
`(γ_d^1(P_{2d+3}) : ℚ) < ((n + ℓ : ℕ) : ℚ) / (d + 2 : ℚ)` in `ℚ`. -/
theorem piecewise_leaf_bounds_branch3_witness_rational {d : ℕ} (hd : 2 ≤ d) :
    let T := pathGraph (2 * d + 3)
    T.IsTree ∧ d + T.leafSet.ncard ≤ Fintype.card (Fin (2 * d + 3)) ∧
      (d + 1) * T.leafSet.ncard < Fintype.card (Fin (2 * d + 3)) ∧
      T.distDomNum d = (Fintype.card (Fin (2 * d + 3)) + T.leafSet.ncard) / (d + 2) ∧
      T.indepDistDomNum d = (Fintype.card (Fin (2 * d + 3)) + T.leafSet.ncard) / (d + 2) ∧
      (T.indepDistDomNum d : ℚ) <
        ((Fintype.card (Fin (2 * d + 3)) + T.leafSet.ncard : ℕ) : ℚ) / (d + 2 : ℚ) := by
  obtain ⟨_, _, htree, hn, hbr, hdom, hind⟩ := piecewise_leaf_bounds_sharp hd
  have hstrict := piecewise_leaf_bounds_branch3_strict htree hd hn hbr
  exact ⟨htree, hn, hbr, hdom, hind, hstrict.2.2.2⟩

end Branch3StrictnessErratum

end Papers.arxiv_2508_12804
