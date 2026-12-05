module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2502_11522.ArakiEquivalence

/-!
# Sharpness Constructions for Fan-Type and Neighborhood Conditions for Two CISTs

This module formalizes the two sharpness families showing that both hypotheses $n \ge 7$ and
$\mu_2(G) \ge n$ in the Fan-type theorem for two completely independent spanning trees are best
possible, together with the $K_{3,3}$ counterexample for $n = 6$ to the Hong–Zhang neighborhood
condition, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_11522.mul_card_sub_one_le_card_edgeFinset_of_hasCISTs`,
  `Papers.arxiv_2502_11522.two_mul_card_sub_two_le_card_edgeFinset_of_hasCISTs_two`:
  edge-count necessary conditions $k(|V(G)| - 1) \le |E(G)|$ and $2(|V(G)| - 1) \le |E(G)|$ for
  finite graphs admitting $k$ (respectively $2$) completely independent spanning trees.
* `Papers.arxiv_2502_11522.connected_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.card_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.muTwo_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.not_hasCISTs_two_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.sharpness_order_seven_completeBipartiteGraph_fin_three`:
  the complete bipartite graph $K_{3,3}$ is connected of order $6$ with $\mu_2(K_{3,3}) = 6 \ge n$
  yet does not have two completely independent spanning trees, showing that $n \ge 7$ is necessary.
* `Papers.arxiv_2502_11522.hong_zhang_counterexample_completeBipartiteGraph_fin_three`:
  $K_{3,3}$ has order $6 \ge 5$ and satisfies $|N(x) \cup N(y)| \ge n / 2$ and
  $|N(x) \cap N(y)| \ge 3$ for every pair of distinct non-adjacent vertices $x, y$, yet has no two
  completely independent spanning trees.
* `Papers.arxiv_2502_11522.connected_wedgeComplete`,
  `Papers.arxiv_2502_11522.card_wedgeComplete`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_apex`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_left`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_right`,
  `Papers.arxiv_2502_11522.edist_wedgeComplete_eq_two_iff`,
  `Papers.arxiv_2502_11522.muTwo_wedgeComplete`,
  `Papers.arxiv_2502_11522.not_hasCISTs_two_wedgeComplete`,
  `Papers.arxiv_2502_11522.sharpness_muTwo_wedgeComplete`:
  the apex-over-disjoint-cliques graph $G = K_1 \vee (K_s \sqcup K_t)$ ($s, t \ge 1$) is connected
  of order $n = 1 + s + t$ with $\mu_2(G) = s + t = n - 1$, yet has no two completely independent
  spanning trees because the apex vertex is a cut-vertex separating $K_s$ and $K_t$.

## Source correspondence

* Remark 1.1(1) (`CIST.tex` line 145) of Jie Ma and Junqing Cai, *Fan's condition for completely
  independent spanning trees*, `arXiv:2502.11522v1`:
  `Papers.arxiv_2502_11522.connected_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.card_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.muTwo_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.not_hasCISTs_two_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2502_11522.sharpness_order_seven_completeBipartiteGraph_fin_three`.
* Note to Theorem 1.5 (`\label{th3}`, `CIST.tex` lines 122–124, citing Qin et al., 2020):
  `Papers.arxiv_2502_11522.hong_zhang_counterexample_completeBipartiteGraph_fin_three`.
* Remark 1.1(2) (`CIST.tex` lines 146–147):
  `Papers.arxiv_2502_11522.connected_wedgeComplete`,
  `Papers.arxiv_2502_11522.card_wedgeComplete`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_apex`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_left`,
  `Papers.arxiv_2502_11522.degree_wedgeComplete_right`,
  `Papers.arxiv_2502_11522.edist_wedgeComplete_eq_two_iff`,
  `Papers.arxiv_2502_11522.muTwo_wedgeComplete`,
  `Papers.arxiv_2502_11522.not_hasCISTs_two_wedgeComplete`,
  `Papers.arxiv_2502_11522.sharpness_muTwo_wedgeComplete`.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Edge-count necessary conditions for completely independent spanning trees -/

/-- Every finite graph admitting `k` completely independent spanning trees has at least
`k * (Fintype.card V - 1)` edges, since the `k` spanning trees are pairwise edge-disjoint and each
has `Fintype.card V - 1` edges. -/
theorem mul_card_sub_one_le_card_edgeFinset_of_hasCISTs {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : HasCISTs G k) :
    k * (Fintype.card V - 1) ≤ G.edgeFinset.card := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · obtain ⟨T, hT⟩ := h
    have htree_cards : ∀ i : Fin k, (T i).edgeFinset.card = Fintype.card V - 1 := by
      intro i
      have hcard := (hT.isTree i).card_edgeFinset
      omega
    have hdisj : Pairwise (Disjoint on fun i : Fin k => (T i).edgeFinset) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      rw [mem_edgeFinset] at hei hej
      exact Set.disjoint_left.mp (hT.pairwise_disjoint_edgeSet hij) hei hej
    have hsub :
        (Finset.univ : Finset (Fin k)).biUnion (fun i => (T i).edgeFinset) ⊆ G.edgeFinset := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨i, _, hei⟩ := he
      rw [mem_edgeFinset] at hei ⊢
      exact edgeSet_mono (hT.le i) hei
    have hsum_le : ∑ i : Fin k, (T i).edgeFinset.card ≤ G.edgeFinset.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
      exact Finset.card_le_card hsub
    simpa [htree_cards] using hsum_le

/-- Every finite graph admitting two completely independent spanning trees has at least
`2 * (Fintype.card V - 1)` edges. -/
theorem two_mul_card_sub_two_le_card_edgeFinset_of_hasCISTs_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasCISTs G 2) :
    2 * (Fintype.card V - 1) ≤ G.edgeFinset.card :=
  mul_card_sub_one_le_card_edgeFinset_of_hasCISTs h

/-! ### Complete bipartite graph $K_{3,3}$ and necessity of $n \ge 7$ -/

/-- Scoped decidability instance for adjacency in `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun u v => by
    rw [completeBipartiteGraph_adj]
    infer_instance

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is connected. -/
theorem connected_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl 0, fun v => ?_⟩
  rcases v with i | j
  · have h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
    have h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 0) (.inl i) := by simp
    exact h₁.reachable.trans h₂.reachable
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr j) := by simp
    exact h.reachable

/-- The vertex set `Fin 3 ⊕ Fin 3` of $K_{3,3}$ has cardinality `6`. -/
theorem card_completeBipartiteGraph_fin_three : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by
  decide

private lemma neighborFinset_completeBipartiteGraph_inl {m n : ℕ} (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
  ext v
  rcases v with a | b <;> simp

private lemma neighborFinset_completeBipartiteGraph_inr {m n : ℕ} (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl := by
  ext v
  rcases v with a | b <;> simp

private lemma degree_completeBipartiteGraph_fin_three (v : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := by
  rw [← card_neighborFinset_eq_degree]
  rcases v with i | j
  · rw [neighborFinset_completeBipartiteGraph_inl,
      Finset.card_image_of_injective _ Sum.inr_injective]
    simp
  · rw [neighborFinset_completeBipartiteGraph_inr,
      Finset.card_image_of_injective _ Sum.inl_injective]
    simp

private lemma card_edgeFinset_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset.card = 9 := by
  have hsum := (completeBipartiteGraph (Fin 3) (Fin 3)).sum_degrees_eq_twice_card_edges
  have hdeg :
      ∑ v : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 18 := by
    simp [degree_completeBipartiteGraph_fin_three]
  omega

/-- The distance-two minimum degree sum $\mu_2(K_{3,3})$ equals `6`. -/
theorem muTwo_completeBipartiteGraph_fin_three :
    muTwo (completeBipartiteGraph (Fin 3) (Fin 3)) = 6 := by
  apply le_antisymm
  · have hed : (completeBipartiteGraph (Fin 3) (Fin 3)).edist (.inl 0) (.inl 1) = 2 := by
      rw [edist_eq_two_iff_exists_common_neighbor]
      refine ⟨by decide, by simp, .inr 0, by simp, by simp⟩
    refine (iInf₂_le_of_le (.inl 0) (.inl 1) (iInf_le _ hed)).trans ?_
    simp [degree_completeBipartiteGraph_fin_three]
  · change ((6 : ℕ) : ℕ∞) ≤ muTwo (completeBipartiteGraph (Fin 3) (Fin 3))
    rw [le_muTwo_iff]
    intro u v _
    simp [degree_completeBipartiteGraph_fin_three]

/-- The complete bipartite graph $K_{3,3}$ satisfies the Fan-type degree-sum bound
$|V(K_{3,3})| \le \mu_2(K_{3,3})$. -/
theorem card_le_muTwo_completeBipartiteGraph_fin_three :
    (Fintype.card (Fin 3 ⊕ Fin 3) : ℕ∞) ≤ muTwo (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [card_completeBipartiteGraph_fin_three, muTwo_completeBipartiteGraph_fin_three]
  rfl

/-- The complete bipartite graph $K_{3,3}$ does not have two completely independent spanning trees,
because it has `9` edges whereas two edge-disjoint spanning trees on `6` vertices require at least
`10` edges. -/
theorem not_hasCISTs_two_completeBipartiteGraph_fin_three :
    ¬ HasCISTs (completeBipartiteGraph (Fin 3) (Fin 3)) 2 := by
  intro h
  have hle := two_mul_card_sub_two_le_card_edgeFinset_of_hasCISTs_two h
  rw [card_completeBipartiteGraph_fin_three,
    card_edgeFinset_completeBipartiteGraph_fin_three] at hle
  omega

/-- Combined sharpness witness for the order threshold $n \ge 7$: $K_{3,3}$ is a connected graph of
order `6` satisfying $\mu_2(K_{3,3}) = 6 \ge |V(K_{3,3})|$, yet has no two completely independent
spanning trees. -/
theorem sharpness_order_seven_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      Fintype.card (Fin 3 ⊕ Fin 3) = 6 ∧
      muTwo (completeBipartiteGraph (Fin 3) (Fin 3)) = 6 ∧
      ¬ HasCISTs (completeBipartiteGraph (Fin 3) (Fin 3)) 2 :=
  ⟨connected_completeBipartiteGraph_fin_three,
    card_completeBipartiteGraph_fin_three,
    muTwo_completeBipartiteGraph_fin_three,
    not_hasCISTs_two_completeBipartiteGraph_fin_three⟩

/-- For `n = 6`, the complete bipartite graph $K_{3,3}$ is connected and satisfies both the
neighborhood union bound $|V| \le 2 |N(u) \cup N(v)|$ and the common-neighborhood bound
$3 \le |N(u) \cap N(v)|$ for every pair of distinct non-adjacent vertices `u` and `v`, yet has no
two completely independent spanning trees. -/
theorem hong_zhang_counterexample_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      Fintype.card (Fin 3 ⊕ Fin 3) = 6 ∧
      (∀ u v : Fin 3 ⊕ Fin 3,
        u ≠ v → ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
          Fintype.card (Fin 3 ⊕ Fin 3) ≤
              2 * ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset u ∪
                (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset v).card ∧
            3 ≤ ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset u ∩
              (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset v).card) ∧
      ¬ HasCISTs (completeBipartiteGraph (Fin 3) (Fin 3)) 2 := by
  refine ⟨connected_completeBipartiteGraph_fin_three, card_completeBipartiteGraph_fin_three,
    fun u v _ hnadj => ?_, not_hasCISTs_two_completeBipartiteGraph_fin_three⟩
  rw [card_completeBipartiteGraph_fin_three]
  rcases u with i | j <;> rcases v with i' | j'
  · rw [neighborFinset_completeBipartiteGraph_inl, neighborFinset_completeBipartiteGraph_inl]
    simp [Finset.card_image_of_injective _ Sum.inr_injective]
  · exact (hnadj (by simp)).elim
  · exact (hnadj (by simp)).elim
  · rw [neighborFinset_completeBipartiteGraph_inr, neighborFinset_completeBipartiteGraph_inr]
    simp [Finset.card_image_of_injective _ Sum.inl_injective]

/-! ### Wedge of complete graphs (`wedgeComplete`) and sharpness of $\mu_2(G) \ge n$ -/

/-- For all `s, t : ℕ`, the graph `wedgeComplete s t` is connected via its apex `.inl ()`. -/
theorem connected_wedgeComplete (s t : ℕ) : (wedgeComplete s t).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl (), fun v => ?_⟩
  rcases v with ⟨⟩ | w
  · exact Reachable.refl _
  · exact (wedgeComplete_adj_inl_inr s t () w).reachable

/-- The vertex type `Unit ⊕ Fin s ⊕ Fin t` of `wedgeComplete s t` has cardinality `1 + s + t`. -/
theorem card_wedgeComplete (s t : ℕ) :
    Fintype.card (Unit ⊕ Fin s ⊕ Fin t) = 1 + s + t := by
  simp [Nat.add_assoc]

/-- In `wedgeComplete s t`, the apex vertex `.inl ()` has degree `s + t`. -/
theorem degree_wedgeComplete_apex (s t : ℕ) :
    (wedgeComplete s t).degree (.inl ()) = s + t := by
  rw [← card_neighborFinset_eq_degree]
  have hnb :
      (wedgeComplete s t).neighborFinset (.inl ()) = Finset.univ.image Sum.inr := by
    ext v
    rcases v with ⟨⟩ | w <;> simp
  rw [hnb, Finset.card_image_of_injective _ Sum.inr_injective]
  simp

/-- In `wedgeComplete s t`, every vertex `.inr (.inl i)` in the left clique $K_s$ has degree `s`
(`s - 1` neighbors in $K_s$ plus the apex `.inl ()`). -/
theorem degree_wedgeComplete_left (s t : ℕ) (i : Fin s) :
    (wedgeComplete s t).degree (.inr (.inl i)) = s := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let f : Fin s → Unit ⊕ Fin s ⊕ Fin t :=
    fun k => if k = i then .inl () else .inr (.inl k)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab <;> simp_all
  have hnb : (wedgeComplete s t).neighborFinset (.inr (.inl i)) = Finset.univ.image f := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, f]
    rcases v with ⟨⟩ | (k | k)
    · simp only [wedgeComplete_adj_inr_inl, true_iff]
      exact ⟨i, by simp⟩
    · simp only [wedgeComplete_adj_left_left]
      refine ⟨fun hik => ⟨k, ite_eq_right_iff.mpr fun hki => (hik hki.symm).elim⟩, ?_⟩
      rintro ⟨a, ha⟩
      split_ifs at ha with hai; simp_all [ne_comm]
    · simp only [wedgeComplete_adj_left_right, false_iff, not_exists]
      intro a
      split_ifs <;> simp
  rw [hnb, Finset.card_image_of_injective _ hf_inj]
  simp

/-- In `wedgeComplete s t`, every vertex `.inr (.inr j)` in the right clique $K_t$ has degree `t`
(`t - 1` neighbors in $K_t$ plus the apex `.inl ()`). -/
theorem degree_wedgeComplete_right (s t : ℕ) (j : Fin t) :
    (wedgeComplete s t).degree (.inr (.inr j)) = t := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let g : Fin t → Unit ⊕ Fin s ⊕ Fin t :=
    fun k => if k = j then .inl () else .inr (.inr k)
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split_ifs at hab <;> simp_all
  have hnb : (wedgeComplete s t).neighborFinset (.inr (.inr j)) = Finset.univ.image g := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, g]
    rcases v with ⟨⟩ | (k | k)
    · simp only [wedgeComplete_adj_inr_inl, true_iff]
      exact ⟨j, by simp⟩
    · simp only [wedgeComplete_adj_right_left, false_iff, not_exists]
      intro a
      split_ifs <;> simp
    · simp only [wedgeComplete_adj_right_right]
      refine ⟨fun hjk => ⟨k, ite_eq_right_iff.mpr fun hkj => (hjk hkj.symm).elim⟩, ?_⟩
      rintro ⟨a, ha⟩
      split_ifs at ha with haj; simp_all [ne_comm]
  rw [hnb, Finset.card_image_of_injective _ hg_inj]
  simp

/-- Two vertices in `wedgeComplete s t` lie at graph distance `2` if and only if one belongs to the
left clique $K_s$ and the other belongs to the right clique $K_t$. -/
theorem edist_wedgeComplete_eq_two_iff (s t : ℕ) (u v : Unit ⊕ Fin s ⊕ Fin t) :
    (wedgeComplete s t).edist u v = 2 ↔
      (∃ i j, u = .inr (.inl i) ∧ v = .inr (.inr j)) ∨
        (∃ j i, u = .inr (.inr j) ∧ v = .inr (.inl i)) := by
  rw [edist_eq_two_iff_exists_common_neighbor]
  rcases u with ⟨⟩ | (i | j) <;> rcases v with ⟨⟩ | (i' | j')
  · simp
  · simp
  · simp
  · simp
  · by_cases h : i = i'
    · subst h; simp
    · simp [h]
  · refine ⟨fun _ => .inl ⟨i, j', rfl, rfl⟩,
      fun _ => ⟨by simp, by simp, Sum.inl (), by simp, by simp⟩⟩
  · simp
  · refine ⟨fun _ => .inr ⟨j, i', rfl, rfl⟩,
      fun _ => ⟨by simp, by simp, Sum.inl (), by simp, by simp⟩⟩
  · by_cases h : j = j'
    · subst h; simp
    · simp [h]

/-- Whenever `1 ≤ s` and `1 ≤ t`, the distance-two minimum degree sum of `wedgeComplete s t` equals
`s + t` (which is `|V| - 1`). -/
theorem muTwo_wedgeComplete {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    muTwo (wedgeComplete s t) = ((s + t : ℕ) : ℕ∞) := by
  apply le_antisymm
  · let u : Unit ⊕ Fin s ⊕ Fin t := .inr (.inl ⟨0, hs⟩)
    let v : Unit ⊕ Fin s ⊕ Fin t := .inr (.inr ⟨0, ht⟩)
    have hed : (wedgeComplete s t).edist u v = 2 := by
      rw [edist_wedgeComplete_eq_two_iff]
      exact .inl ⟨⟨0, hs⟩, ⟨0, ht⟩, rfl, rfl⟩
    refine (iInf₂_le_of_le u v (iInf_le _ hed)).trans ?_
    simp [u, v, degree_wedgeComplete_left, degree_wedgeComplete_right]
  · rw [le_muTwo_iff]
    intro u v hed
    rw [edist_wedgeComplete_eq_two_iff] at hed
    rcases hed with ⟨i, j, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩
    · simp [degree_wedgeComplete_left, degree_wedgeComplete_right]
    · simp [degree_wedgeComplete_left, degree_wedgeComplete_right, Nat.add_comm]

private lemma apex_mem_support_of_walk_left_right {s t : ℕ}
    {u v : Unit ⊕ Fin s ⊕ Fin t} (w : (wedgeComplete s t).Walk u v)
    (hu : ∃ i : Fin s, u = .inr (.inl i)) (hv : ∃ j : Fin t, v = .inr (.inr j)) :
    Sum.inl () ∈ w.support := by
  induction w with
  | nil =>
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, h⟩ := hv
    simp at h
  | @cons a b c hadj rest ih =>
    obtain ⟨i, rfl⟩ := hu
    rcases b with ⟨⟩ | (i' | j')
    · exact List.mem_cons_of_mem _ rest.start_mem_support
    · exact List.mem_cons_of_mem _ (ih ⟨i', rfl⟩ hv)
    · simp at hadj

/-- Whenever `1 ≤ s` and `1 ≤ t`, `wedgeComplete s t` does not admit two completely independent
spanning trees, because every path between $K_s$ and $K_t$ must pass internally through the apex
vertex `.inl ()`. -/
theorem not_hasCISTs_two_wedgeComplete {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ¬ HasCISTs (wedgeComplete s t) 2 := by
  rintro ⟨T, hT⟩
  let u : Unit ⊕ Fin s ⊕ Fin t := .inr (.inl ⟨0, hs⟩)
  let v : Unit ⊕ Fin s ⊕ Fin t := .inr (.inr ⟨0, ht⟩)
  have huv : u ≠ v := by simp [u, v]
  obtain ⟨p, hp, _⟩ := (hT.isTree 0).existsUnique_path u v
  obtain ⟨q, hq, _⟩ := (hT.isTree 1).existsUnique_path u v
  have hp_mem : Sum.inl () ∈ p.support := by
    have hmem :=
      apex_mem_support_of_walk_left_right (p.mapLe (hT.le 0)) ⟨⟨0, hs⟩, rfl⟩ ⟨⟨0, ht⟩, rfl⟩
    rwa [Walk.support_mapLe_eq_support] at hmem
  have hq_mem : Sum.inl () ∈ q.support := by
    have hmem :=
      apex_mem_support_of_walk_left_right (q.mapLe (hT.le 1)) ⟨⟨0, hs⟩, rfl⟩ ⟨⟨0, ht⟩, rfl⟩
    rwa [Walk.support_mapLe_eq_support] at hmem
  have hdisj :=
    (areCISTs_iff.mp hT).2 huv (by decide : (0 : Fin 2) ≠ 1) p q hp hq |>.2
      (Sum.inl ()) hp_mem hq_mem
  rcases hdisj with h | h <;> simp [u, v] at h

/-- Combined sharpness theorem for the Fan-type degree-sum threshold $\mu_2(G) \ge |V(G)|$: for all
`1 ≤ s` and `1 ≤ t` (giving arbitrarily large order $n = 1 + s + t \ge 7$ when $s + t \ge 6$), the
graph `wedgeComplete s t` is connected with $\mu_2(G) = |V(G)| - 1$, yet has no two completely
independent spanning trees. -/
theorem sharpness_muTwo_wedgeComplete {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (wedgeComplete s t).Connected ∧
      Fintype.card (Unit ⊕ Fin s ⊕ Fin t) = 1 + s + t ∧
      muTwo (wedgeComplete s t) = ((Fintype.card (Unit ⊕ Fin s ⊕ Fin t) - 1 : ℕ) : ℕ∞) ∧
      ¬ HasCISTs (wedgeComplete s t) 2 := by
  refine ⟨connected_wedgeComplete s t, card_wedgeComplete s t, ?_,
    not_hasCISTs_two_wedgeComplete hs ht⟩
  rw [card_wedgeComplete, muTwo_wedgeComplete hs ht]
  congr 1
  omega

end Papers.arxiv_2502_11522
