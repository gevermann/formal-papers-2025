module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.SequentialSum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance Layers and Sharp Bipartite Edge-Count Bounds

This module formalizes distance layers `N_i(u)`, the distance degree sequence `X(u)`, and
Propositions 3.2 and 3.3 of Mafunda (`arXiv:2509.01825`), together with the equality
characterization `m(G) = f(X(u)) \implies G \cong G(X(u))`.

## Main declarations

- `Papers.arxiv_2509_01825.distLayer`, `Papers.arxiv_2509_01825.distDegreeSeq`:
  distance layers `N_i(u)` and distance degree sequence `X(u) = (n_0, \dots, n_d)`.
- `Papers.arxiv_2509_01825.coloring_walk_eq`,
  `Papers.arxiv_2509_01825.bipartite_adj_dist_eq_sub_or_add_one`: neighborhood confinement
  `N(x) \subseteq N_{i-1}(u) \cup N_{i+1}(u)` (`Proposition 3.2`).
- `Papers.arxiv_2509_01825.card_edgeFinset_le_seqF_distDegreeSeq`: size upper bound
  `m(G) \le f(X(u))` (`Proposition 3.3`).
- `Papers.arxiv_2509_01825.iso_seqGraph_of_card_edgeFinset_eq_seqF`: extremal isomorphism
  `G \cong G(X(u))` when equality holds in `Proposition 3.3`.

## Source correspondence

- Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Distance Layers and Distance Degree Sequence -/

/-- The `i`-th distance layer `N_i(u) = \{v \in V(G) \mid d_G(u, v) = i\}`. -/
noncomputable def distLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) :
    Finset V :=
  Finset.univ.filter fun v ↦ G.dist u v = i

lemma distLayer_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) :
    distLayer G u i = Finset.univ.filter fun v ↦ G.dist u v = i :=
  rfl

@[simp]
lemma mem_distLayer {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {i : ℕ} :
    v ∈ distLayer G u i ↔ G.dist u v = i := by
  simp [distLayer]

/-- The distance degree sequence `X(u) = (n_0, n_1, \dots, n_d)` where `n_i = |N_i(u)|`. -/
noncomputable def distDegreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (d : ℕ) :
    Fin (d + 1) → ℕ :=
  fun i ↦ #(distLayer G u i.val)

lemma distDegreeSeq_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (d : ℕ)
    (i : Fin (d + 1)) :
    distDegreeSeq G u d i = #(distLayer G u i.val) :=
  rfl

lemma distLayer_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u : V) :
    distLayer G u 0 = {u} := by
  classical
  ext v
  simp only [mem_distLayer, Finset.mem_singleton]
  rw [(hconn u v).dist_eq_zero_iff]
  exact eq_comm

lemma distDegreeSeq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u : V) (d : ℕ) :
    distDegreeSeq G u d 0 = 1 := by
  simp [distDegreeSeq, distLayer_zero hconn u]

lemma sum_distDegreeSeq_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {d : ℕ} (hd : ∀ v : V, G.dist u v ≤ d) :
    ∑ i : Fin (d + 1), distDegreeSeq G u d i = Fintype.card V := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin (d + 1))))
    (f := fun v : V ↦ (⟨G.dist u v, Nat.lt_succ_of_le (hd v)⟩ : Fin (d + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [distDegreeSeq, distLayer, Fin.ext_iff]

private lemma walk_drop_length_eq {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w) (i : ℕ), i ≤ p.length → (p.drop i).length = p.length - i
  | _, _, p, 0, _ => by simp
  | _, _, Walk.nil, i + 1, hi => by simp at hi
  | _, _, Walk.cons _ q, i + 1, hi => by
    simp only [Walk.drop, Walk.length_cons] at hi ⊢
    exact (walk_drop_length_eq q i (by omega)).trans (by omega)

lemma distLayer_nonempty_of_le_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u w : V} {i : ℕ} (hi : i ≤ G.dist u w) :
    (distLayer G u i).Nonempty := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  have hil : i ≤ p.length := hp ▸ hi
  let z := p.getVert i
  have hz_dist : G.dist u z = i := by
    apply le_antisymm
    · exact (dist_le (p.take i)).trans (by simp [Walk.take_length, hil])
    · have hdrop : G.dist z w ≤ p.length - i :=
        (dist_le (p.drop i)).trans (by rw [walk_drop_length_eq p i hil])
      obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist u z
      obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist z w
      have htri : G.dist u w ≤ G.dist u z + G.dist z w :=
        (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
      omega
  exact ⟨z, mem_distLayer.mpr hz_dist⟩

lemma dist_le_diam_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ G.diam := by
  have : Nonempty V := ⟨u⟩
  have he : G.ediam ≠ ⊤ := (G.connected_iff_ediam_ne_top).mp hconn
  exact SimpleGraph.dist_le_diam he

lemma exists_peripheral_vertex {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ u w : V, G.dist u w = G.diam := by
  have he : G.ediam ≠ ⊤ := (G.connected_iff_ediam_ne_top).mp hconn
  obtain ⟨u, w, huw⟩ := G.exists_edist_eq_ediam_of_ne_top he
  refine ⟨u, w, ?_⟩
  simp [SimpleGraph.dist, SimpleGraph.diam, huw]

/-! ### Proposition 3.2 and Proposition 3.3 -/

/-- Along any walk in a `2`-colored graph, the endpoints have the same color if and only if
the walk has even length. -/
lemma coloring_walk_eq {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    c u = c v ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hne : c u ≠ c w := c.valid hadj
    rw [Walk.length_cons]
    have h1 := c u
    have h2 := c w
    have h3 := c v
    fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega

/-- **Proposition 3.2**: In a connected bipartite graph, adjacent vertices have distances from `u`
differing by `1`, so `N(x) \subseteq N_{i-1}(u) \cup N_{i+1}(u)`. -/
theorem bipartite_adj_dist_eq_sub_or_add_one {V : Type*} {G : SimpleGraph V}
    (hBip : G.IsBipartite) (hconn : G.Connected) (u : V) {x y : V} (hadj : G.Adj x y) :
    G.dist u y + 1 = G.dist u x ∨ G.dist u x + 1 = G.dist u y := by
  obtain ⟨c⟩ := hBip
  obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
  obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist u y
  have hcx := coloring_walk_eq c px
  have hcy := coloring_walk_eq c py
  rw [hpx] at hcx
  rw [hpy] at hcy
  have hcne : c x ≠ c y := c.valid hadj
  have hne : G.dist u x ≠ G.dist u y := by
    intro heq
    have h1 := c u
    have h2 := c x
    have h3 := c y
    fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega
  have hle1 : G.dist u y ≤ G.dist u x + 1 := by
    calc
      G.dist u y ≤ (px.append (Walk.cons hadj Walk.nil)).length := dist_le _
      _ = G.dist u x + 1 := by simp [hpx]
  have hle2 : G.dist u x ≤ G.dist u y + 1 := by
    calc
      G.dist u x ≤ (py.append (Walk.cons hadj.symm Walk.nil)).length := dist_le _
      _ = G.dist u y + 1 := by simp [hpy]
  omega

lemma degree_le_seqPrev_add_seqNext {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hconn : G.Connected) (u : V)
    {d : ℕ} (hd : ∀ v : V, G.dist u v ≤ d) (i : Fin (d + 1))
    {x : V} (hx : x ∈ distLayer G u i.val) :
    G.degree x ≤ seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i := by
  classical
  rw [mem_distLayer] at hx
  let P : Finset V := if h : 0 < i.val then distLayer G u (i.val - 1) else ∅
  let Q : Finset V := if h : i.val + 1 < d + 1 then distLayer G u (i.val + 1) else ∅
  have hsub : G.neighborFinset x ⊆ P ∪ Q := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [Finset.mem_union]
    rcases bipartite_adj_dist_eq_sub_or_add_one hBip hconn u hy with h1 | h2
    · left
      have hi0 : 0 < i.val := by omega
      simp only [P, hi0, ↓reduceDIte, mem_distLayer]
      omega
    · right
      have hyd := hd y
      have hid : i.val + 1 < d + 1 := by omega
      simp only [Q, hid, ↓reduceDIte, mem_distLayer]
      omega
  have hP : #P = seqPrev (distDegreeSeq G u d) i := by
    rw [seqPrev_def]
    dsimp only [P, distDegreeSeq]
    split_ifs <;> simp
  have hQ : #Q = seqNext (distDegreeSeq G u d) i := by
    rw [seqNext_def]
    dsimp only [Q, distDegreeSeq]
    split_ifs <;> simp
  calc
    G.degree x = #(G.neighborFinset x) := (card_neighborFinset_eq_degree G x).symm
    _ ≤ #(P ∪ Q) := Finset.card_le_card hsub
    _ ≤ #P + #Q := Finset.card_union_le P Q
    _ = seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i := by rw [hP, hQ]

lemma sum_mul_seqPrev_add_seqNext {d : ℕ} (X : Fin (d + 1) → ℕ) :
    ∑ i : Fin (d + 1), X i * (seqPrev X i + seqNext X i) = 2 * seqF X := by
  have hprev : ∑ i : Fin (d + 1), X i * seqPrev X i = seqF X := by
    rw [Fin.sum_univ_succ, seqPrev_zero, mul_zero, zero_add, seqF_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [seqPrev_succ, Nat.mul_comm]
  have hnext : ∑ i : Fin (d + 1), X i * seqNext X i = seqF X := by
    rw [Fin.sum_univ_castSucc, seqNext_last, mul_zero, add_zero, seqF_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [seqNext_castSucc]
  calc
    ∑ i : Fin (d + 1), X i * (seqPrev X i + seqNext X i) =
        ∑ i : Fin (d + 1), (X i * seqPrev X i + X i * seqNext X i) := by
      refine Finset.sum_congr rfl fun i _ ↦ Nat.mul_add _ _ _
    _ = (∑ i : Fin (d + 1), X i * seqPrev X i) + (∑ i : Fin (d + 1), X i * seqNext X i) :=
      Finset.sum_add_distrib
    _ = seqF X + seqF X := by rw [hprev, hnext]
    _ = 2 * seqF X := (two_mul _).symm

/-- **Proposition 3.3**: For any connected bipartite graph `G` and vertex `u` with all distances
at most `d`, `m(G) \le f(X(u))`. -/
theorem card_edgeFinset_le_seqF_distDegreeSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hconn : G.Connected) (u : V)
    {d : ℕ} (hd : ∀ v : V, G.dist u v ≤ d) :
    #G.edgeFinset ≤ seqF (distDegreeSeq G u d) := by
  have hfib : ∑ v : V, G.degree v =
      ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Fin (d + 1))))
      (g := fun v : V ↦ (⟨G.dist u v, Nat.lt_succ_of_le (hd v)⟩ : Fin (d + 1)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [distLayer, Fin.ext_iff]
  have h2 : 2 * #G.edgeFinset ≤ 2 * seqF (distDegreeSeq G u d) := by
    calc
      2 * #G.edgeFinset = ∑ v : V, G.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
      _ = ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x := hfib
      _ ≤ ∑ i : Fin (d + 1),
            ∑ _x ∈ distLayer G u i.val,
              (seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦ ?_
        exact degree_le_seqPrev_add_seqNext hBip hconn u hd i hx
      _ = ∑ i : Fin (d + 1),
            distDegreeSeq G u d i *
              (seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [distDegreeSeq]
      _ = 2 * seqF (distDegreeSeq G u d) := sum_mul_seqPrev_add_seqNext _
  omega

/-- Equality in Proposition 3.3 implies `G \cong G(X(u))`. -/
theorem iso_seqGraph_of_card_edgeFinset_eq_seqF {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (hconn : G.Connected) (u : V)
    {d : ℕ} (hd : ∀ v : V, G.dist u v ≤ d)
    (heq : #G.edgeFinset = seqF (distDegreeSeq G u d)) :
    Nonempty (G ≃g SeqGraph (distDegreeSeq G u d)) := by
  classical
  have hfib : ∑ v : V, G.degree v =
      ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Fin (d + 1))))
      (g := fun v : V ↦ (⟨G.dist u v, Nat.lt_succ_of_le (hd v)⟩ : Fin (d + 1)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [distLayer, Fin.ext_iff]
  have hsum_eq :
      ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x =
      ∑ i : Fin (d + 1), ∑ _x ∈ distLayer G u i.val,
        (seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i) := by
    calc
      ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x =
          ∑ v : V, G.degree v := hfib.symm
      _ = 2 * #G.edgeFinset := SimpleGraph.sum_degrees_eq_twice_card_edges G
      _ = 2 * seqF (distDegreeSeq G u d) := by rw [heq]
      _ = ∑ i : Fin (d + 1), distDegreeSeq G u d i *
            (seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i) :=
          (sum_mul_seqPrev_add_seqNext _).symm
      _ = ∑ i : Fin (d + 1), ∑ _x ∈ distLayer G u i.val,
            (seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [distDegreeSeq]
  have hdeg_eq : ∀ (i : Fin (d + 1)) {x : V}, x ∈ distLayer G u i.val →
      G.degree x = seqPrev (distDegreeSeq G u d) i + seqNext (distDegreeSeq G u d) i := by
    have hall_i := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦
      Finset.sum_le_sum fun x hx ↦ degree_le_seqPrev_add_seqNext hBip hconn u hd i hx)).mp hsum_eq
    intro i x hx
    exact (Finset.sum_eq_sum_iff_of_le fun y hy ↦
      degree_le_seqPrev_add_seqNext hBip hconn u hd i hy).mp (hall_i i (Finset.mem_univ i)) x hx
  have hadj_iff : ∀ x y : V,
      G.Adj x y ↔ G.dist u x + 1 = G.dist u y ∨ G.dist u y + 1 = G.dist u x := by
    intro x y
    refine ⟨fun h ↦ (bipartite_adj_dist_eq_sub_or_add_one hBip hconn u h).symm, fun hdist ↦ ?_⟩
    let i : Fin (d + 1) := ⟨G.dist u x, Nat.lt_succ_of_le (hd x)⟩
    have hx : x ∈ distLayer G u i.val := mem_distLayer.mpr rfl
    let P : Finset V := if h : 0 < i.val then distLayer G u (i.val - 1) else ∅
    let Q : Finset V := if h : i.val + 1 < d + 1 then distLayer G u (i.val + 1) else ∅
    have hsub : G.neighborFinset x ⊆ P ∪ Q := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_union]
      rcases bipartite_adj_dist_eq_sub_or_add_one hBip hconn u hz with h1 | h2
      · left
        have hi0 : 0 < i.val := by dsimp [i]; omega
        simp only [P, hi0, ↓reduceDIte, mem_distLayer, i]
        omega
      · right
        have hzd := hd z
        have hid : i.val + 1 < d + 1 := by dsimp [i]; omega
        simp only [Q, hid, ↓reduceDIte, mem_distLayer, i]
        omega
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro z hzP hzQ
      dsimp only [P, Q] at hzP hzQ
      split_ifs at hzP hzQ with h1 h2
      · simp only [mem_distLayer] at hzP hzQ
        omega
      · simp at hzQ
      · simp at hzP
      · simp at hzP
    have hPQ_card : #(P ∪ Q) = G.degree x := by
      rw [Finset.card_union_of_disjoint hdisj, hdeg_eq i hx, seqPrev_def, seqNext_def]
      dsimp only [P, Q, distDegreeSeq]
      split_ifs <;> simp
    have heq_set : G.neighborFinset x = P ∪ Q :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hPQ_card, card_neighborFinset_eq_degree])
    have hyPQ : y ∈ P ∪ Q := by
      rw [Finset.mem_union]
      rcases hdist with h1 | h2
      · right
        have hyd := hd y
        have hid : i.val + 1 < d + 1 := by dsimp [i]; omega
        simp only [Q, hid, ↓reduceDIte, mem_distLayer, i]
        omega
      · left
        have hi0 : 0 < i.val := by dsimp [i]; omega
        simp only [P, hi0, ↓reduceDIte, mem_distLayer, i]
        omega
    rw [← heq_set, mem_neighborFinset] at hyPQ
    exact hyPQ
  let phi : ∀ i : Fin (d + 1), {v : V // v ∈ distLayer G u i.val} ≃ Fin (distDegreeSeq G u d i) :=
    fun i ↦ Fintype.equivFinOfCardEq (by simp [distDegreeSeq, distLayer, Fintype.card_subtype])
  let toFun : V → SeqVert (distDegreeSeq G u d) := fun v ↦
    let i : Fin (d + 1) := ⟨G.dist u v, Nat.lt_succ_of_le (hd v)⟩
    ⟨i, phi i ⟨v, mem_distLayer.mpr rfl⟩⟩
  let invFun : SeqVert (distDegreeSeq G u d) → V := fun p ↦
    ((phi p.1).symm p.2).1
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · intro v
    dsimp only [toFun, invFun]
    simp
  · rintro ⟨i, a⟩
    dsimp only [toFun, invFun]
    have hdist : G.dist u ((phi i).symm a).1 = i.val :=
      mem_distLayer.mp ((phi i).symm a).2
    have hi : (⟨G.dist u ((phi i).symm a).1, Nat.lt_succ_of_le (hd _)⟩ : Fin (d + 1)) = i :=
      Fin.ext hdist
    rcases hp : (phi i).symm a with ⟨v, hv⟩
    simp only [hp] at hi
    obtain ⟨rfl⟩ : Nonempty ((⟨G.dist u v, Nat.lt_succ_of_le (hd v)⟩ : Fin (d + 1)) = i) :=
      ⟨hi⟩
    congr 1
    exact (congrArg (phi _) hp.symm).trans (Equiv.apply_symm_apply _ a)
  · intro x y
    dsimp only [toFun]
    rw [seqGraph_adj, hadj_iff]
    rfl

end Papers.arxiv_2509_01825
