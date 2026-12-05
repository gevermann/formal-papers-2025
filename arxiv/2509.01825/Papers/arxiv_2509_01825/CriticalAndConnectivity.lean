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

public import Papers.arxiv_2509_01825.BipartiteBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Diameter Criticality and Connectivity Layer Constraints

This module formalizes `Definition 3.1` and `Proposition 3.1` (repaired) of Mafunda
(`arXiv:2509.01825`), together with the distance-layer constraint predicates `VertexConnLayerSeq`
(`Proposition 3.4`) and `EdgeConnLayerSeq` (`Proposition 4.4`) and the edge-maximal bipartite
supergraph reductions used in Sections 4 and 5.

## Main declarations

- `Papers.arxiv_2509_01825.IsDiameterCritical`,
  `Papers.arxiv_2509_01825.IsBipartiteDiameterCritical`: literal and repaired diameter-critical
  predicates (`Definition 3.1`).
- `Papers.arxiv_2509_01825.isBipartiteDiameterCritical_iff_exists_seqGraph`: characterization
  of bipartite diameter-critical graphs as sequential join graphs `G(X)` with `n_0 = n_d = 1`
  (`Proposition 3.1` repaired).
- `Papers.arxiv_2509_01825.VertexConnLayerSeq`, `Papers.arxiv_2509_01825.EdgeConnLayerSeq`:
  layer-sequence conditions `(A1)`–`(A5)` (`Proposition 3.4`) and `(B1)`–`(B6)`
  (`Proposition 4.4`).
- `Papers.arxiv_2509_01825.exists_seq_vertexConnLayerSeq_of_isVertexConnected`,
  `Papers.arxiv_2509_01825.exists_seq_edgeConnLayerSeq_of_isEdgeConnected`: edge-maximal
  supergraph reductions producing sequences satisfying `(A1)`–`(A5)` and `(B1)`–`(B6)`.

## Source correspondence

- Section 3.
- Section 4: `VertexConnLayerSeq` and
  `exists_seq_vertexConnLayerSeq_of_isVertexConnected`.
- Section 5: `EdgeConnLayerSeq` and
  `exists_seq_edgeConnLayerSeq_of_isEdgeConnected`.

## Formalization Notes

- `Proposition 3.1`: condition (i) must restrict to non-edges `e` for which
  `G + e` remains bipartite (see `ErrataCounterexamples.lean` for `G((1, 2, 1)) \cong C_4`).
- `Proposition 3.4` and `Proposition 4.4`: condition
  `n_d = 1` requires `u` to be peripheral and `G` to be edge-maximal among bipartite graphs of
  diameter `d`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Definition 3.1 and Proposition 3.1 (Bipartite Diameter Criticality) -/

/-- **Definition 3.1** (literal paper statement): adding any non-edge `e` leaves `G + e`
bipartite and strictly reduces the diameter. -/
def IsDiameterCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsBipartite ∧
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).diam < G.diam

/-- **Repaired Definition 3.1**: adding any non-edge `e` for which `G + e` remains bipartite
strictly reduces the diameter. -/
def IsBipartiteDiameterCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsBipartite →
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).diam < G.diam

private lemma edist_triangle_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (x y z : V) :
    G.edist x z ≤ G.edist x y + G.edist y z := by
  obtain ⟨p1, hp1⟩ := (hconn x y).exists_walk_length_eq_edist
  obtain ⟨p2, hp2⟩ := (hconn y z).exists_walk_length_eq_edist
  calc
    G.edist x z ≤ (p1.append p2).length := edist_le _
    _ = (p1.length : ℕ∞) + p2.length := by simp
    _ = G.edist x y + G.edist y z := by rw [hp1, hp2]

private lemma adj_sup_fromEdgeSet_self {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
  rw [sup_adj]
  right
  simp [fromEdgeSet_adj, huv]

/-- **Proposition 3.1** (repaired): A connected bipartite graph `G` of order `n` and diameter
`d ≥ 3` is bipartite diameter critical if and only if `G \cong G(X)` for some positive sequence
`X = (n_0, \dots, n_d)` with `n_0 = n_d = 1` and `\sum_{i=0}^d n_i = n`. -/
theorem isBipartiteDiameterCritical_iff_exists_seqGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hBip : G.IsBipartite) (hd : 3 ≤ G.diam) :
    IsBipartiteDiameterCritical G ↔
      ∃ X : Fin (G.diam + 1) → ℕ,
        X 0 = 1 ∧ X (Fin.last G.diam) = 1 ∧ (∀ i, 0 < X i) ∧
        ∑ i : Fin (G.diam + 1), X i = Fintype.card V ∧ Nonempty (G ≃g SeqGraph X) := by
  classical
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hcrit
    obtain ⟨u, w, huw⟩ := exists_peripheral_vertex hconn
    let d := G.diam
    let X := distDegreeSeq G u d
    have hle_d : ∀ v : V, G.dist u v ≤ d := fun v ↦ dist_le_diam_of_connected hconn u v
    have hX0 : X 0 = 1 := distDegreeSeq_zero hconn u d
    have hXpos : ∀ i : Fin (d + 1), 0 < X i := by
      intro i
      have hne := distLayer_nonempty_of_le_dist hconn (u := u) (w := w) (i := i.val)
        (by rw [huw]; exact Nat.lt_succ_iff.mp i.isLt)
      exact Finset.card_pos.mpr hne
    have hXd : X (Fin.last d) = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ #(distLayer G u d) := by
        have := hXpos (Fin.last d)
        rw [show X (Fin.last d) = #(distLayer G u d) from distDegreeSeq_apply G u d (Fin.last d)]
          at this hne1
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hge2
      rw [mem_distLayer] at hx hy
      obtain ⟨v, hv⟩ := distLayer_nonempty_of_le_dist hconn (u := u) (w := x) (i := d - 3)
        (by omega)
      rw [mem_distLayer] at hv
      have hvx_ne : v ≠ x := fun h ↦ by subst h; omega
      have hvx_nadj : ¬ G.Adj v x := by
        intro hadj
        rcases bipartite_adj_dist_eq_sub_or_add_one hBip hconn u hadj with h1 | h2 <;> omega
      let G' := G ⊔ SimpleGraph.fromEdgeSet {s(v, x)}
      have hG'_bip : G'.IsBipartite := by
        obtain ⟨c⟩ := hBip
        refine ⟨SimpleGraph.Coloring.mk c ?_⟩
        intro a b hab
        rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
        rcases hab with hab | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _⟩
        · exact c.valid hab
        · rw [ha, hb]
          obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist u v
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
          have hcv := coloring_walk_eq c pv
          have hcx := coloring_walk_eq c px
          rw [hpv, hv] at hcv
          rw [hpx, hx] at hcx
          intro hcol
          have h1 := c u; have h2 := c v; have h3 := c x
          fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega
        · rw [ha, hb]
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
          obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist u v
          have hcx := coloring_walk_eq c px
          have hcv := coloring_walk_eq c pv
          rw [hpx, hx] at hcx
          rw [hpv, hv] at hcv
          intro hcol
          have h1 := c u; have h2 := c x; have h3 := c v
          fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega
      have hG'_diam : G'.diam < d := hcrit v x hvx_ne hvx_nadj hG'_bip
      have hdist_uy : d ≤ G'.dist u y := by
        have hconn' : G'.Connected := hconn.mono le_sup_left
        obtain ⟨p, hp⟩ := hconn'.exists_walk_length_eq_dist u y
        rw [← hp]
        by_contra hlt
        push Not at hlt
        obtain ⟨c'⟩ := hG'_bip
        have hxy_nadj' : ¬ G'.Adj x y := by
          intro h
          have hcol := c'.valid h
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
          obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist u y
          have hcx := coloring_walk_eq c' (px.map (Hom.ofLE le_sup_left))
          have hcy := coloring_walk_eq c' (py.map (Hom.ofLE le_sup_left))
          rw [Walk.length_map, hpx, hx] at hcx
          rw [Walk.length_map, hpy, hy] at hcy
          have h1 : (c' u).val < 2 := (c' u).isLt
          have h2 : (c' x).val < 2 := (c' x).isLt
          have h3 : (c' y).val < 2 := (c' y).isLt
          change c' u = c' x ↔ d % 2 = 0 at hcx
          change c' u = c' y ↔ d % 2 = 0 at hcy
          simp only [ne_eq, Fin.ext_iff] at hcx hcy hcol
          omega
        have hkey : ∀ {a c : V} (q : G'.Walk a c),
            G.dist a c ≤ q.length ∨ G.dist a v + 1 + G'.dist x c ≤ q.length ∨
              G.dist a x + G'.dist x c ≤ q.length := by
          intro a c q
          induction q with
          | nil => left; simp
          | @cons a b c hab q' ih =>
            rw [Walk.length_cons]
            rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
            rcases hab with hab | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _⟩
            · rcases ih with hG | hV | hX
              · left
                have hab1 : G.dist a b ≤ 1 :=
                  (dist_le (Walk.cons hab Walk.nil)).trans (by simp)
                have htri : G.dist a c ≤ G.dist a b + G.dist b c := by
                  obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist a b
                  obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist b c
                  exact (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
                omega
              · right; left
                have hab1 : G.dist a b ≤ 1 :=
                  (dist_le (Walk.cons hab Walk.nil)).trans (by simp)
                have htri : G.dist a v ≤ G.dist a b + G.dist b v := by
                  obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist a b
                  obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist b v
                  exact (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
                omega
              · right; right
                have hab1 : G.dist a b ≤ 1 :=
                  (dist_le (Walk.cons hab Walk.nil)).trans (by simp)
                have htri : G.dist a x ≤ G.dist a b + G.dist b x := by
                  obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist a b
                  obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist b x
                  exact (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
                omega
            · subst a b
              right; left
              have hxc : G'.dist x c ≤ q'.length := dist_le q'
              simp only [dist_self]
              omega
            · subst a b
              right; right
              have hxv : G'.dist x v ≤ 1 :=
                (dist_le (Walk.cons (adj_sup_fromEdgeSet_self G hvx_ne).symm Walk.nil)).trans
                  (by simp)
              have hvc : G'.dist v c ≤ q'.length := dist_le q'
              have htri : G'.dist x c ≤ G'.dist x v + G'.dist v c := by
                obtain ⟨p1, hp1⟩ := hconn'.exists_walk_length_eq_dist x v
                obtain ⟨p2, hp2⟩ := hconn'.exists_walk_length_eq_dist v c
                exact (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
              simp only [dist_self]
              omega
        have hxy_ge2 : 2 ≤ G'.dist x y := by
          obtain ⟨pxy, hpxy⟩ := hconn'.exists_walk_length_eq_dist x y
          rw [← hpxy]
          match pxy with
          | Walk.nil => exact absurd rfl hxy
          | Walk.cons h1' Walk.nil => exact absurd h1' hxy_nadj'
          | Walk.cons _ (Walk.cons _ _) => simp
        rcases hkey p with h1 | h2 | h3 <;> omega
      have hdiam_ge : d ≤ G'.diam := by
        calc
          d ≤ G'.dist u y := hdist_uy
          _ ≤ G'.diam := dist_le_diam_of_connected (hconn.mono le_sup_left) u y
      omega
    have hadj_all : ∀ (i : Fin d) {x y : V},
        x ∈ distLayer G u i.castSucc.val → y ∈ distLayer G u i.succ.val → G.Adj x y := by
      intro i x y hx hy
      by_contra hnadj
      rw [mem_distLayer] at hx hy
      have hxy : x ≠ y := fun h ↦ by subst h; simp at hx hy; omega
      let G' := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      have hG'_bip : G'.IsBipartite := by
        obtain ⟨c⟩ := hBip
        refine ⟨SimpleGraph.Coloring.mk c ?_⟩
        intro a b hab
        rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
        rcases hab with hab | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _⟩
        · exact c.valid hab
        · rw [ha, hb]
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
          obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist u y
          have hcx := coloring_walk_eq c px
          have hcy := coloring_walk_eq c py
          rw [hpx, hx] at hcx
          rw [hpy, hy] at hcy
          intro hcol
          have h1 := c u; have h2 := c x; have h3 := c y
          fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega
        · rw [ha, hb]
          obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist u y
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u x
          have hcy := coloring_walk_eq c py
          have hcx := coloring_walk_eq c px
          rw [hpy, hy] at hcy
          rw [hpx, hx] at hcx
          intro hcol
          have h1 := c u; have h2 := c y; have h3 := c x
          fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> simp_all <;> omega
      have hG'_diam : G'.diam < d := hcrit x y hxy hnadj hG'_bip
      have hdist_uw : d ≤ G'.dist u w := by
        have hconn' : G'.Connected := hconn.mono le_sup_left
        obtain ⟨p, hp⟩ := hconn'.exists_walk_length_eq_dist u w
        rw [← hp]
        have hkey : ∀ {a c : V} (q : G'.Walk a c), G.dist u c ≤ G.dist u a + q.length := by
          intro a c q
          induction q with
          | nil => simp
          | @cons a b c hab q' ih =>
            rw [Walk.length_cons]
            rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
            rcases hab with hab | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _⟩
            · have hab1 : G.dist a b ≤ 1 :=
                (dist_le (Walk.cons hab Walk.nil)).trans (by simp)
              have htri : G.dist u b ≤ G.dist u a + G.dist a b := by
                obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist u a
                obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist a b
                exact (dist_le (p1.append p2)).trans (by simp [hp1, hp2])
              omega
            · subst ha hb
              have : i.castSucc.val + 1 = i.succ.val := rfl
              omega
            · subst ha hb
              have : i.castSucc.val + 1 = i.succ.val := rfl
              omega
        have hpw := hkey p
        simp only [dist_self, zero_add] at hpw
        omega
      have hdiam_ge : d ≤ G'.diam := by
        calc
          d ≤ G'.dist u w := hdist_uw
          _ ≤ G'.diam := dist_le_diam_of_connected (hconn.mono le_sup_left) u w
      omega
    have heq_edges : #G.edgeFinset = seqF X := by
      apply le_antisymm (card_edgeFinset_le_seqF_distDegreeSeq hBip hconn u hle_d)
      have hsum_deg :
          ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x = 2 * seqF X := by
        rw [← sum_mul_seqPrev_add_seqNext X]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner : ∀ x ∈ distLayer G u i.val,
            G.degree x = seqPrev X i + seqNext X i := by
          intro x hx
          apply le_antisymm (degree_le_seqPrev_add_seqNext hBip hconn u hle_d i hx)
          let P : Finset V := if h : 0 < i.val then distLayer G u (i.val - 1) else ∅
          let Q : Finset V := if h : i.val + 1 < d + 1 then distLayer G u (i.val + 1) else ∅
          have hsub : P ∪ Q ⊆ G.neighborFinset x := by
            intro z hz
            rw [mem_neighborFinset]
            rw [Finset.mem_union] at hz
            rcases hz with hzP | hzQ
            · dsimp only [P] at hzP
              split_ifs at hzP with hi0
              · let j : Fin d := ⟨i.val - 1, by omega⟩
                have hj1 : j.castSucc.val = i.val - 1 := rfl
                have hj2 : j.succ.val = i.val := by dsimp [j]; omega
                exact (hadj_all j (hj1 ▸ hzP) (hj2 ▸ hx)).symm
              · simp at hzP
            · dsimp only [Q] at hzQ
              split_ifs at hzQ with hid
              · let j : Fin d := ⟨i.val, by omega⟩
                have hj1 : j.castSucc.val = i.val := rfl
                have hj2 : j.succ.val = i.val + 1 := rfl
                exact hadj_all j (hj1 ▸ hx) (hj2 ▸ hzQ)
              · simp at hzQ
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
          have hPQ : #P + #Q = seqPrev X i + seqNext X i := by
            rw [seqPrev_def, seqNext_def]
            dsimp only [P, Q, X]
            simp_rw [distDegreeSeq_apply]
            split_ifs <;> simp
          calc
            seqPrev X i + seqNext X i = #(P ∪ Q) := by
              rw [Finset.card_union_of_disjoint hdisj, hPQ]
            _ ≤ #(G.neighborFinset x) := Finset.card_le_card hsub
            _ = G.degree x := card_neighborFinset_eq_degree G x
        calc
          ∑ x ∈ distLayer G u i.val, G.degree x =
              ∑ _x ∈ distLayer G u i.val, (seqPrev X i + seqNext X i) :=
            Finset.sum_congr rfl hinner
          _ = X i * (seqPrev X i + seqNext X i) := by
            rw [Finset.sum_const, smul_eq_mul]
            exact congrArg (· * _) (distDegreeSeq_apply G u d i).symm
      have hfib : ∑ v : V, G.degree v =
          ∑ i : Fin (d + 1), ∑ x ∈ distLayer G u i.val, G.degree x := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (Fin (d + 1))))
          (g := fun v : V ↦ (⟨G.dist u v, Nat.lt_succ_of_le (hle_d v)⟩ : Fin (d + 1)))
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [distLayer_def]
        refine Finset.sum_congr (Finset.filter_congr fun v _ ↦ Fin.ext_iff) fun _ _ ↦ rfl
      have htwice : 2 * #G.edgeFinset = 2 * seqF X := by
        calc
          2 * #G.edgeFinset = ∑ v : V, G.degree v :=
            (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
          _ = 2 * seqF X := hfib.trans hsum_deg
      exact (Nat.mul_left_cancel (by omega : 0 < 2) htwice).ge
    exact ⟨X, hX0, hXd, hXpos, sum_distDegreeSeq_eq_card hle_d,
      iso_seqGraph_of_card_edgeFinset_eq_seqF hBip hconn u hle_d heq_edges⟩
  · rintro ⟨X, hX0, hXd, hXpos, _, ⟨iso⟩⟩
    intro u v huv hnadj hG'_bip
    let d := G.diam
    let a := iso u
    let b := iso v
    have hab_ne : a ≠ b := iso.injective.ne huv
    have hab_nadj : ¬ (SeqGraph X).Adj a b := fun h ↦ hnadj (iso.map_rel_iff.mp h)
    have hlayer_ne : a.1 ≠ b.1 := by
      intro hlayer
      obtain ⟨c⟩ := hG'_bip
      have h0 : 0 < a.1.val ∨ a.1.val + 1 < d + 1 := by omega
      rcases h0 with hi0 | hid
      · let w0 : SeqVert X := ⟨⟨a.1.val - 1, by omega⟩, ⟨0, hXpos _⟩⟩
        have hwa : (SeqGraph X).Adj w0 a := Or.inl (by dsimp [w0]; omega)
        have hwb : (SeqGraph X).Adj w0 b := Or.inl (by dsimp [w0]; omega)
        let w := iso.symm w0
        have hw_u : G.Adj w u := by
          have : G.Adj (iso.symm w0) (iso.symm a) := iso.symm.map_rel_iff.mpr hwa
          simpa [w, a] using this
        have hw_v : G.Adj w v := by
          have : G.Adj (iso.symm w0) (iso.symm b) := iso.symm.map_rel_iff.mpr hwb
          simpa [w, b] using this
        have huv' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
          adj_sup_fromEdgeSet_self G huv
        have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
        have hc1 := c.valid (hle hw_u)
        have hc2 := c.valid (hle hw_v)
        have hc3 := c.valid huv'
        have h1 : (c w).val < 2 := (c w).isLt
        have h2 : (c u).val < 2 := (c u).isLt
        have h3 : (c v).val < 2 := (c v).isLt
        simp only [ne_eq, Fin.ext_iff] at hc1 hc2 hc3
        omega
      · let w0 : SeqVert X := ⟨⟨a.1.val + 1, hid⟩, ⟨0, hXpos _⟩⟩
        have hwa : (SeqGraph X).Adj w0 a := Or.inr rfl
        have hwb : (SeqGraph X).Adj w0 b := Or.inr (by dsimp [w0]; rw [← hlayer])
        let w := iso.symm w0
        have hw_u : G.Adj w u := by
          have : G.Adj (iso.symm w0) (iso.symm a) := iso.symm.map_rel_iff.mpr hwa
          simpa [w, a] using this
        have hw_v : G.Adj w v := by
          have : G.Adj (iso.symm w0) (iso.symm b) := iso.symm.map_rel_iff.mpr hwb
          simpa [w, b] using this
        have huv' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
          adj_sup_fromEdgeSet_self G huv
        have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
        have hc1 := c.valid (hle hw_u)
        have hc2 := c.valid (hle hw_v)
        have hc3 := c.valid huv'
        have h1 : (c w).val < 2 := (c w).isLt
        have h2 : (c u).val < 2 := (c u).isLt
        have h3 : (c v).val < 2 := (c v).isLt
        simp only [ne_eq, Fin.ext_iff] at hc1 hc2 hc3
        omega
    have hgap : 2 ≤ Int.natAbs ((a.1.val : ℤ) - (b.1.val : ℤ)) := by
      simp only [seqGraph_adj] at hab_nadj
      have hne_val : a.1.val ≠ b.1.val := Fin.val_ne_of_ne hlayer_ne
      omega
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hconn' : G'.Connected := hconn.mono le_sup_left
    have hdiam_le : ∀ x y : V, G'.edist x y ≤ (d - 1 : ℕ) := by
      intro x y
      let ix := (iso x).1.val
      let iy := (iso y).1.val
      have huv' : G'.edist u v ≤ 1 :=
        (edist_le (Walk.cons (adj_sup_fromEdgeSet_self G huv) Walk.nil)).trans (by simp)
      have hvu' : G'.edist v u ≤ 1 := edist_comm ▸ huv'
      by_cases h1 : Int.natAbs ((ix : ℤ) - (iy : ℤ)) ≤ d - 1
      · by_cases hl : (iso x).1 = (iso y).1
        · by_cases hxy : x = y
          · simp [hxy]
          · have ha_lt : a.1.val ≤ d := Nat.lt_succ_iff.mp a.1.isLt
            have hb_lt : b.1.val ≤ d := Nat.lt_succ_iff.mp b.1.isLt
            dsimp only [d] at ha_lt hb_lt
            have hd3 : 3 ≤ d := by dsimp only [d]; omega
            calc
              G'.edist x y ≤ G.edist x y := edist_anti le_sup_left
              _ = (SeqGraph X).edist (iso x) (iso y) := (iso.edist_eq x y).symm
              _ = 2 := edist_seqGraph_same_layer_of_ne (by omega) hXpos hl (iso.injective.ne hxy)
              _ ≤ (d - 1 : ℕ) := Nat.cast_le.mpr (by dsimp only [d]; omega)
        · calc
            G'.edist x y ≤ G.edist x y := edist_anti le_sup_left
            _ = (SeqGraph X).edist (iso x) (iso y) := (iso.edist_eq x y).symm
            _ = Int.natAbs ((ix : ℤ) - (iy : ℤ)) := edist_seqGraph_of_ne_layer hXpos hl
            _ ≤ (d - 1 : ℕ) := Nat.cast_le.mpr h1
      · have hix_lt : ix ≤ d := Nat.lt_succ_iff.mp (iso x).1.isLt
        have hiy_lt : iy ≤ d := Nat.lt_succ_iff.mp (iso y).1.isLt
        have ha_lt : a.1.val ≤ d := Nat.lt_succ_iff.mp a.1.isLt
        have hb_lt : b.1.val ≤ d := Nat.lt_succ_iff.mp b.1.isLt
        have hvia_uv : G'.edist x y ≤ G.edist x u + 1 + G.edist v y := by
          calc
            G'.edist x y ≤ G'.edist x u + G'.edist u y :=
              edist_triangle_of_connected hconn' x u y
            _ ≤ G'.edist x u + (G'.edist u v + G'.edist v y) := by
              gcongr
              exact edist_triangle_of_connected hconn' u v y
            _ = G'.edist x u + G'.edist u v + G'.edist v y := by ac_rfl
            _ ≤ G.edist x u + 1 + G.edist v y :=
              add_le_add (add_le_add (edist_anti le_sup_left) huv') (edist_anti le_sup_left)
        have hvia_vu : G'.edist x y ≤ G.edist x v + 1 + G.edist u y := by
          calc
            G'.edist x y ≤ G'.edist x v + G'.edist v y :=
              edist_triangle_of_connected hconn' x v y
            _ ≤ G'.edist x v + (G'.edist v u + G'.edist u y) := by
              gcongr
              exact edist_triangle_of_connected hconn' v u y
            _ = G'.edist x v + G'.edist v u + G'.edist u y := by ac_rfl
            _ ≤ G.edist x v + 1 + G.edist u y :=
              add_le_add (add_le_add (edist_anti le_sup_left) hvu') (edist_anti le_sup_left)
        have hlayer0_eq : ∀ p q : V, (iso p).1.val = 0 → (iso q).1.val = 0 → p = q := by
          intro p q hp hq
          apply iso.injective
          have h1 : (iso p).1 = 0 := Fin.ext hp
          have h2 : (iso q).1 = 0 := Fin.ext hq
          rcases ip : iso p with ⟨pi, pb⟩
          rcases iq : iso q with ⟨qi, qb⟩
          simp only [ip] at h1
          simp only [iq] at h2
          subst h1 h2
          have hpb : pb = ⟨0, by simp [hX0]⟩ :=
            Fin.ext (by have := pb.isLt; omega)
          have hqb : qb = ⟨0, by simp [hX0]⟩ :=
            Fin.ext (by have := qb.isLt; omega)
          rw [hpb, hqb]
        have hlayerd_eq : ∀ p q : V, (iso p).1.val = d → (iso q).1.val = d → p = q := by
          intro p q hp hq
          apply iso.injective
          have h1 : (iso p).1 = Fin.last d := Fin.ext hp
          have h2 : (iso q).1 = Fin.last d := Fin.ext hq
          rcases ip : iso p with ⟨pi, pb⟩
          rcases iq : iso q with ⟨qi, qb⟩
          simp only [ip] at h1
          simp only [iq] at h2
          subst h1 h2
          have hXd' : X (Fin.last d) = 1 := hXd
          have hpb : pb = ⟨0, by rw [hXd']; omega⟩ :=
            Fin.ext (by have := pb.isLt; linarith)
          have hqb : qb = ⟨0, by rw [hXd']; omega⟩ :=
            Fin.ext (by have := qb.isLt; linarith)
          rw [hpb, hqb]
        have hbound_0 : ∀ p q : V, (iso p).1.val = 0 → q ≠ p →
            G.edist p q ≤ ((iso q).1.val : ℕ) := by
          intro p q hp hne
          have hne_l : (iso p).1 ≠ (iso q).1 := fun h ↦ hne (hlayer0_eq q p (by rw [← h, hp]) hp)
          rw [← iso.edist_eq p q, edist_seqGraph_of_ne_layer hXpos hne_l]
          exact Nat.cast_le.mpr (by omega)
        have hbound_d : ∀ p q : V, (iso q).1.val = d → p ≠ q →
            G.edist p q ≤ ((d - (iso p).1.val : ℕ) : ℕ∞) := by
          intro p q hq hne
          have hne_l : (iso p).1 ≠ (iso q).1 := fun h ↦ hne (hlayerd_eq p q (by rw [h, hq]) hq)
          rw [← iso.edist_eq p q, edist_seqGraph_of_ne_layer hXpos hne_l]
          exact Nat.cast_le.mpr (by have := Nat.lt_succ_iff.mp (iso p).1.isLt; omega)
        dsimp only [a, b, ix, iy] at *
        have hu_le : (iso u).1.val ≤ G.diam := ha_lt
        have hv_le : (iso v).1.val ≤ G.diam := hb_lt
        rcases (by omega : ((iso x).1.val = 0 ∧ (iso y).1.val = d) ∨
            ((iso x).1.val = d ∧ (iso y).1.val = 0)) with ⟨hx0, hyd⟩ | ⟨hxd, hy0⟩
        · by_cases ha0 : (iso u).1.val = 0
          · have hxu : x = u := hlayer0_eq x u hx0 ha0
            have hvy : G.edist v y ≤ ((d - 2 : ℕ) : ℕ∞) := by
              by_cases hvb : (iso v).1.val = d
              · have : v = y := hlayerd_eq v y hvb hyd
                simp [this]
              · exact (hbound_d v y hyd (fun h ↦ by subst h; exact hvb hyd)).trans
                  (Nat.cast_le.mpr (by dsimp only [d]; omega))
            calc
              G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
              _ ≤ 0 + 1 + ((d - 2 : ℕ) : ℕ∞) := by rw [hxu, edist_self]; gcongr
              _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
          · by_cases hb0 : (iso v).1.val = 0
            · have hxv : x = v := hlayer0_eq x v hx0 hb0
              have huy : G.edist u y ≤ ((d - 2 : ℕ) : ℕ∞) := by
                by_cases hua : (iso u).1.val = d
                · have : u = y := hlayerd_eq u y hua hyd
                  simp [this]
                · exact (hbound_d u y hyd (fun h ↦ by subst h; exact hua hyd)).trans
                    (Nat.cast_le.mpr (by dsimp only [d]; omega))
              calc
                G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                _ ≤ 0 + 1 + ((d - 2 : ℕ) : ℕ∞) := by rw [hxv, edist_self]; gcongr
                _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
            · by_cases hbd : (iso v).1.val = d
              · have hvy : v = y := hlayerd_eq v y hbd hyd
                have hxu : G.edist x u ≤ ((d - 2 : ℕ) : ℕ∞) :=
                  (hbound_0 x u hx0 (fun h ↦ by subst h; exact ha0 hx0)).trans
                    (Nat.cast_le.mpr (by dsimp only [d]; omega))
                calc
                  G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
                  _ ≤ ((d - 2 : ℕ) : ℕ∞) + 1 + 0 := by rw [hvy, edist_self]; gcongr
                  _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
              · by_cases had : (iso u).1.val = d
                · have hxu : G.edist x v ≤ ((d - 2 : ℕ) : ℕ∞) :=
                    (hbound_0 x v hx0 (fun h ↦ by subst h; exact hb0 hx0)).trans
                      (Nat.cast_le.mpr (by dsimp only [d]; omega))
                  have huy : u = y := hlayerd_eq u y had hyd
                  calc
                    G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                    _ ≤ ((d - 2 : ℕ) : ℕ∞) + 1 + 0 := by rw [huy, edist_self]; gcongr
                    _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
                · rcases (by omega : (iso u).1.val + 2 ≤ (iso v).1.val ∨
                      (iso v).1.val + 2 ≤ (iso u).1.val) with huv_lt | hvu_lt
                  · have hxu : G.edist x u ≤ ((iso u).1.val : ℕ∞) :=
                      hbound_0 x u hx0 (fun h ↦ by subst h; exact ha0 hx0)
                    have hvy : G.edist v y ≤ ((d - (iso v).1.val : ℕ) : ℕ∞) :=
                      hbound_d v y hyd (fun h ↦ by subst h; exact hbd hyd)
                    calc
                      G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
                      _ ≤ ((iso u).1.val : ℕ∞) + 1 + ((d - (iso v).1.val : ℕ) : ℕ∞) := by gcongr
                      _ ≤ (d - 1 : ℕ) := by
                        change (((iso u).1.val + 1 + (d - (iso v).1.val) : ℕ) : ℕ∞) ≤
                          ((d - 1 : ℕ) : ℕ∞)
                        dsimp only [d]
                        exact Nat.cast_le.mpr (by omega)
                  · have hxv : G.edist x v ≤ ((iso v).1.val : ℕ∞) :=
                      hbound_0 x v hx0 (fun h ↦ by subst h; exact hb0 hx0)
                    have huy : G.edist u y ≤ ((d - (iso u).1.val : ℕ) : ℕ∞) :=
                      hbound_d u y hyd (fun h ↦ by subst h; exact had hyd)
                    calc
                      G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                      _ ≤ ((iso v).1.val : ℕ∞) + 1 + ((d - (iso u).1.val : ℕ) : ℕ∞) := by gcongr
                      _ ≤ (d - 1 : ℕ) := by
                        change (((iso v).1.val + 1 + (d - (iso u).1.val) : ℕ) : ℕ∞) ≤
                          ((d - 1 : ℕ) : ℕ∞)
                        dsimp only [d]
                        exact Nat.cast_le.mpr (by omega)
        · by_cases had : (iso u).1.val = d
          · have hxu : x = u := hlayerd_eq x u hxd had
            have hvy : G.edist v y ≤ ((d - 2 : ℕ) : ℕ∞) := by
              by_cases hvb : (iso v).1.val = 0
              · have : v = y := hlayer0_eq v y hvb hy0
                simp [this]
              · have hyb := hbound_0 y v hy0 (fun h ↦ by subst h; exact hvb hy0)
                rw [edist_comm] at hyb
                exact hyb.trans (Nat.cast_le.mpr (by dsimp only [d]; omega))
            calc
              G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
              _ ≤ 0 + 1 + ((d - 2 : ℕ) : ℕ∞) := by rw [hxu, edist_self]; gcongr
              _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
          · by_cases hbd : (iso v).1.val = d
            · have hxv : x = v := hlayerd_eq x v hxd hbd
              have huy : G.edist u y ≤ ((d - 2 : ℕ) : ℕ∞) := by
                by_cases hua : (iso u).1.val = 0
                · have : u = y := hlayer0_eq u y hua hy0
                  simp [this]
                · have hya := hbound_0 y u hy0 (fun h ↦ by subst h; exact hua hy0)
                  rw [edist_comm] at hya
                  exact hya.trans (Nat.cast_le.mpr (by dsimp only [d]; omega))
              calc
                G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                _ ≤ 0 + 1 + ((d - 2 : ℕ) : ℕ∞) := by rw [hxv, edist_self]; gcongr
                _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
            · by_cases hb0 : (iso v).1.val = 0
              · have hvy : v = y := hlayer0_eq v y hb0 hy0
                have hxu : G.edist x u ≤ ((d - 2 : ℕ) : ℕ∞) := by
                  have hux := hbound_d u x hxd (fun h ↦ by subst h; exact had hxd)
                  rw [edist_comm] at hux
                  exact hux.trans (Nat.cast_le.mpr (by dsimp only [d]; omega))
                calc
                  G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
                  _ ≤ ((d - 2 : ℕ) : ℕ∞) + 1 + 0 := by rw [hvy, edist_self]; gcongr
                  _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
              · by_cases ha0 : (iso u).1.val = 0
                · have hxv : G.edist x v ≤ ((d - 2 : ℕ) : ℕ∞) := by
                    have hvx := hbound_d v x hxd (fun h ↦ by subst h; exact hbd hxd)
                    rw [edist_comm] at hvx
                    exact hvx.trans (Nat.cast_le.mpr (by dsimp only [d]; omega))
                  have huy : u = y := hlayer0_eq u y ha0 hy0
                  calc
                    G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                    _ ≤ ((d - 2 : ℕ) : ℕ∞) + 1 + 0 := by rw [huy, edist_self]; gcongr
                    _ ≤ (d - 1 : ℕ) := by norm_cast; dsimp only [d]; omega
                · rcases (by omega : (iso v).1.val + 2 ≤ (iso u).1.val ∨
                      (iso u).1.val + 2 ≤ (iso v).1.val) with hvu_lt | huv_lt
                  · have hxu : G.edist x u ≤ ((d - (iso u).1.val : ℕ) : ℕ∞) := by
                      rw [edist_comm]
                      exact hbound_d u x hxd (fun h ↦ by subst h; exact had hxd)
                    have hvy : G.edist v y ≤ ((iso v).1.val : ℕ∞) := by
                      rw [edist_comm]
                      exact hbound_0 y v hy0 (fun h ↦ by subst h; exact hb0 hy0)
                    calc
                      G'.edist x y ≤ G.edist x u + 1 + G.edist v y := hvia_uv
                      _ ≤ ((d - (iso u).1.val : ℕ) : ℕ∞) + 1 + ((iso v).1.val : ℕ∞) := by gcongr
                      _ ≤ (d - 1 : ℕ) := by
                        change (((d - (iso u).1.val) + 1 + (iso v).1.val : ℕ) : ℕ∞) ≤
                          ((d - 1 : ℕ) : ℕ∞)
                        dsimp only [d]
                        exact Nat.cast_le.mpr (by omega)
                  · have hxv : G.edist x v ≤ ((d - (iso v).1.val : ℕ) : ℕ∞) := by
                      rw [edist_comm]
                      exact hbound_d v x hxd (fun h ↦ by subst h; exact hbd hxd)
                    have huy : G.edist u y ≤ ((iso u).1.val : ℕ∞) := by
                      rw [edist_comm]
                      exact hbound_0 y u hy0 (fun h ↦ by subst h; exact ha0 hy0)
                    calc
                      G'.edist x y ≤ G.edist x v + 1 + G.edist u y := hvia_vu
                      _ ≤ ((d - (iso v).1.val : ℕ) : ℕ∞) + 1 + ((iso u).1.val : ℕ∞) := by gcongr
                      _ ≤ (d - 1 : ℕ) := by
                        change (((d - (iso v).1.val) + 1 + (iso u).1.val : ℕ) : ℕ∞) ≤
                          ((d - 1 : ℕ) : ℕ∞)
                        dsimp only [d]
                        exact Nat.cast_le.mpr (by omega)
    have hediam' : G'.ediam ≤ (d - 1 : ℕ) := ediam_le_of_edist_le hdiam_le
    have hdiam' : G'.diam ≤ d - 1 :=
      ENat.toNat_le_toNat hediam' (ENat.natCast_ne_top _)
    change G'.diam < d
    omega

/-! ### Layer Constraints `(A1)`–`(A5)` and `(B1)`–`(B6)` (Propositions 3.4 and 4.4) -/

/-- Layer-degree conditions `(A1)`–`(A5)` of Proposition 3.4 for a `κ`-connected bipartite graph
of order `n` and diameter `d`. -/
structure VertexConnLayerSeq (n d kappa : ℕ) (X : Fin (d + 1) → ℕ) : Prop where
  a1 : X 0 = 1
  a2 : ∑ i : Fin (d + 1), X i = n
  a3 : ∀ i : Fin (d + 1), 0 < i.val → 0 < X i → ∀ j : Fin (d + 1), j.val < i.val → 0 < X j
  a4 : ∀ i : Fin (d + 1), 0 < i.val → i.val < d → kappa ≤ X i
  a5 : X (Fin.last d) = 1

/-- Layer-degree conditions `(B1)`–`(B6)` of Proposition 4.4 for a `λ`-edge-connected bipartite
graph of order `n` and diameter `d`. -/
structure EdgeConnLayerSeq (n d lam : ℕ) (X : Fin (d + 1) → ℕ) : Prop where
  b1 : X 0 = 1
  b2 : ∑ i : Fin (d + 1), X i = n
  b3 : ∀ i : Fin (d + 1), 0 < i.val → 0 < X i → ∀ j : Fin (d + 1), j.val < i.val → 0 < X j
  b4 : ∀ i : Fin d, lam ≤ X i.castSucc * X i.succ
  b5 : ∀ i : Fin (d + 1), lam ≤ seqPrev X i + seqNext X i
  b6 : X (Fin.last d) = 1

/-- Existence of an edge-maximal bipartite supergraph preserving diameter `d`. -/
private lemma exists_edgeMaximal_bipartite_supergraph {V : Type*} [Finite V]
    (G : SimpleGraph V) (hBip : G.IsBipartite) (hconn : G.Connected) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsBipartite ∧ H.diam = G.diam ∧
      IsBipartiteDiameterCritical H := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H ↦ G ≤ H ∧ H.IsBipartite ∧ H.diam = G.diam
  have hS : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hBip, rfl⟩⟩
  obtain ⟨H, hHS, hmax⟩ := Finset.exists_max_image S (fun H ↦ #H.edgeFinset) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hHS
  refine ⟨H, hHS.1, hHS.2.1, hHS.2.2, ?_⟩
  intro u v huv hnadj hBip'
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hlt_edge : #H.edgeFinset < #H'.edgeFinset := by
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro e he
      rw [mem_edgeFinset] at he ⊢
      exact edgeSet_mono le_sup_left he
    · intro hsub
      have he : s(u, v) ∈ H'.edgeFinset := by
        rw [mem_edgeFinset]
        exact adj_sup_fromEdgeSet_self H huv
      have heH := hsub he
      rw [mem_edgeFinset] at heH
      exact hnadj heH
  by_contra hnot
  change ¬ H'.diam < H.diam at hnot
  have : Nonempty V := ⟨u⟩
  have hHconn : H.Connected := hconn.mono hHS.1
  have hdiam_le : H'.diam ≤ H.diam :=
    SimpleGraph.diam_anti_of_ediam_ne_top le_sup_left ((H.connected_iff_ediam_ne_top).mp hHconn)
  have hdiam_eq : H'.diam = G.diam := by omega
  have hH'S : H' ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_trans hHS.1 le_sup_left, hBip', hdiam_eq⟩
  have hle_max : #H'.edgeFinset ≤ #H.edgeFinset := by
    convert hmax H' hH'S
  omega

/-- **Proposition 3.4** (combined with edge-maximal supergraph reduction): every `κ`-connected
bipartite graph `G` of order `n` and diameter `d ≥ 3` admits a sequence `X` satisfying
`(A1)`–`(A5)` with `m(G) \le f(X)`. -/
theorem exists_seq_vertexConnLayerSeq_of_isVertexConnected {V : Type*} [Fintype V]
    {kappa n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hκ : G.IsVertexConnected kappa)
    (hd : 3 ≤ G.diam) (hn : Fintype.card V = n) :
    ∃ X : Fin (G.diam + 1) → ℕ, VertexConnLayerSeq n G.diam kappa X ∧
      #G.edgeFinset ≤ seqF X := by
  classical
  obtain ⟨H, hGH, hHBip, hHdiam, hHcrit⟩ :=
    exists_edgeMaximal_bipartite_supergraph G hBip hconn
  have hHconn : H.Connected := hconn.mono hGH
  have hHκ : H.IsVertexConnected kappa := hκ.mono hGH
  rw [← hHdiam] at hd ⊢
  obtain ⟨X, hX0, hXd, hXpos, hXsum, ⟨iso⟩⟩ :=
    (isBipartiteDiameterCritical_iff_exists_seqGraph hHconn hHBip (by omega)).mp hHcrit
  refine ⟨X, ⟨hX0, hXsum.trans hn, fun _ _ _ _ _ ↦ hXpos _, ?_, hXd⟩, ?_⟩
  · intro i hi0 hid
    have hXκ : (SeqGraph X).IsVertexConnected kappa :=
      iso.isVertexConnected_iff.mpr hHκ
    let S : Set (SeqVert X) := {w : SeqVert X | w.1 = i}
    have hnot_pre : ¬ ((SeqGraph X).induce Sᶜ).Preconnected := by
      intro hpre
      let u0 : SeqVert X := ⟨0, ⟨0, hXpos 0⟩⟩
      let ud : SeqVert X := ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩
      have hu0 : u0 ∈ Sᶜ := by
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, u0]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hud : ud ∈ Sᶜ := by
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, ud]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      obtain ⟨p⟩ := hpre ⟨u0, hu0⟩ ⟨ud, hud⟩
      have hwalk_cross : ∀ (q : ((SeqGraph X).induce Sᶜ).Walk ⟨u0, hu0⟩ ⟨ud, hud⟩),
          False := by
        intro q
        have hstep : ∀ (w0 z : ↥Sᶜ) (r : ((SeqGraph X).induce Sᶜ).Walk w0 z),
            w0.1.1.val < i.val → z.1.1.val < i.val := by
          intro w0 z r
          induction r with
          | nil => exact id
          | @cons a b c hab _ ih =>
            intro ha
            apply ih
            rw [SimpleGraph.comap_adj, seqGraph_adj] at hab
            simp only [Function.Embedding.coe_subtype] at hab
            have hbS : b.1.1 ≠ i := b.2
            have hb_ne : b.1.1.val ≠ i.val := Fin.val_ne_of_ne hbS
            rcases hab with h1 | h2 <;> omega
        have := hstep ⟨u0, hu0⟩ ⟨ud, hud⟩ q (by simp [u0, hi0])
        simp [ud] at this
        omega
      exact hwalk_cross p
    have hle_encard : (kappa : ℕ∞) ≤ S.encard := by
      by_contra hlt
      push Not at hlt
      exact hnot_pre ((isVertexConnected_iff.mp hXκ).2 hlt)
    have hS_fin : S.Finite := Set.toFinite S
    have hS_ncard : S.ncard = X i := by
      let layerFin : Finset (SeqVert X) := Finset.univ.filter fun w : SeqVert X ↦ w.1 = i
      have hbij : #(Finset.univ : Finset (Fin (X i))) = #layerFin := by
        refine Finset.card_bij (fun (a : Fin (X i)) _ ↦ (⟨i, a⟩ : SeqVert X)) ?_ ?_ ?_
        · intro a _; simp [layerFin]
        · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        · intro w hw
          simp only [layerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases w with ⟨wi, wb⟩
          subst hw
          exact ⟨wb, Finset.mem_univ _, rfl⟩
      have hset : S = (layerFin : Set (SeqVert X)) := by
        ext w; simp [S, layerFin]
      rw [hset, Set.ncard_coe_finset, ← hbij, Finset.card_univ, Fintype.card_fin]
    rw [← hS_fin.cast_ncard_eq, hS_ncard] at hle_encard
    exact Nat.cast_le.mp hle_encard
  · calc
      #G.edgeFinset ≤ #H.edgeFinset := Finset.card_le_card fun e he ↦ by
        rw [mem_edgeFinset] at he ⊢
        exact edgeSet_mono hGH he
      _ = #(SeqGraph X).edgeFinset := iso.card_edgeFinset_eq
      _ = seqF X := card_edgeFinset_seqGraph X

/-- **Proposition 4.4** (combined with edge-maximal supergraph reduction): every
`λ`-edge-connected bipartite graph `G` of order `n` and diameter `d ≥ 3` admits a sequence `X`
satisfying `(B1)`–`(B6)` with `m(G) \le f(X)`. -/
theorem exists_seq_edgeConnLayerSeq_of_isEdgeConnected {V : Type*} [Fintype V]
    {lam n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hd : 3 ≤ G.diam) (hn : Fintype.card V = n) :
    ∃ X : Fin (G.diam + 1) → ℕ, EdgeConnLayerSeq n G.diam lam X ∧
      #G.edgeFinset ≤ seqF X := by
  classical
  obtain ⟨H, hGH, hHBip, hHdiam, hHcrit⟩ :=
    exists_edgeMaximal_bipartite_supergraph G hBip hconn
  have hHconn : H.Connected := hconn.mono hGH
  have hHlam : H.IsEdgeConnected lam :=
    fun hF v ↦ (hlam hF v).mono hGH
  rw [← hHdiam] at hd ⊢
  obtain ⟨X, hX0, hXd, hXpos, hXsum, ⟨iso⟩⟩ :=
    (isBipartiteDiameterCritical_iff_exists_seqGraph hHconn hHBip (by omega)).mp hHcrit
  have hXlam : (SeqGraph X).IsEdgeConnected lam := by
    intro u v F hF
    have hreach := hHlam (iso.symm u) (iso.symm v) (s := Sym2.map iso.symm '' F) (by
      calc
        (Sym2.map iso.symm '' F).encard ≤ F.encard := Set.encard_image_le _ _
        _ < lam := hF)
    obtain ⟨p⟩ := hreach
    have hmap : ∀ (a b : V) (q : (H.deleteEdges (Sym2.map iso.symm '' F)).Walk a b),
        ((SeqGraph X).deleteEdges F).Walk (iso a) (iso b) := by
      intro a b q
      induction q with
      | nil => exact Walk.nil
      | @cons a b c hab q ih =>
        rw [deleteEdges_adj] at hab
        have hab' : ((SeqGraph X).deleteEdges F).Adj (iso a) (iso b) := by
          rw [deleteEdges_adj]
          refine ⟨iso.map_rel_iff.mpr hab.1, fun hmem ↦ hab.2 ?_⟩
          refine ⟨s(iso a, iso b), hmem, ?_⟩
          simp
        exact Walk.cons hab' ih
    refine ⟨?_⟩
    simpa using hmap (iso.symm u) (iso.symm v) p
  refine ⟨X, ⟨hX0, hXsum.trans hn, fun _ _ _ _ _ ↦ hXpos _, ?_, ?_, hXd⟩, ?_⟩
  · intro i
    let F : Finset (Sym2 (SeqVert X)) :=
      Finset.univ.image fun p : Fin (X i.castSucc) × Fin (X i.succ) ↦
        s((⟨i.castSucc, p.1⟩ : SeqVert X), (⟨i.succ, p.2⟩ : SeqVert X))
    have hF_card : #F ≤ X i.castSucc * X i.succ :=
      (Finset.card_image_le).trans (by simp)
    have hnot_reach : ¬ ((SeqGraph X).deleteEdges (F : Set (Sym2 (SeqVert X)))).Reachable
        ⟨0, ⟨0, hXpos 0⟩⟩ ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩ := by
      rintro ⟨p⟩
      have hstep : ∀ (w0 z : SeqVert X)
          (r : ((SeqGraph X).deleteEdges (F : Set (Sym2 (SeqVert X)))).Walk w0 z),
          w0.1.val ≤ i.val → z.1.val ≤ i.val := by
        intro w0 z r
        induction r with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          apply ih
          rw [deleteEdges_adj, seqGraph_adj] at hab
          rcases hab.1 with h1 | h2
          · by_cases hai : a.1.val = i.val
            · exfalso
              apply hab.2
              rw [Finset.mem_coe]
              simp only [F, Finset.mem_image, Finset.mem_univ, true_and]
              have ha1 : a.1 = i.castSucc := Fin.ext hai
              have hb1 : b.1 = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
              rcases a with ⟨ai, ab⟩
              rcases b with ⟨bi, bb⟩
              dsimp only at ha1 hb1
              subst ha1 hb1
              exact ⟨(ab, bb), rfl⟩
            · omega
          · omega
      have := hstep ⟨0, ⟨0, hXpos 0⟩⟩ ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩ p (by simp)
      simp at this
      have := i.isLt
      omega
    have hle : (lam : ℕ∞) ≤ (F : Set (Sym2 (SeqVert X))).encard := by
      by_contra hlt
      push Not at hlt
      exact hnot_reach
        (hXlam ⟨0, ⟨0, hXpos 0⟩⟩ ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩
          (s := (F : Set (Sym2 (SeqVert X)))) hlt)
    rw [← (Finset.finite_toSet F).cast_ncard_eq, Set.ncard_coe_finset] at hle
    exact (Nat.cast_le.mp hle).trans hF_card
  · intro i
    let u0 : SeqVert X := ⟨i, ⟨0, hXpos i⟩⟩
    have hN : Nontrivial (SeqVert X) :=
      ⟨⟨⟨0, ⟨0, hXpos 0⟩⟩, ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩, fun h ↦ by
        have := congrArg (fun z : SeqVert X ↦ z.1.val) h
        simp at this
        omega⟩⟩
    have hdeg_le : (lam : ℕ∞) ≤ (SeqGraph X).degree u0 :=
      (isEdgeConnected_iff_le_edgeConnectivity.mp hXlam).trans
        (SimpleGraph.edgeConnectivity_le_degree u0)
    have hdeg_eq : (SeqGraph X).degree u0 = seqPrev X i + seqNext X i := by
      rw [← card_neighborFinset_eq_degree]
      let P : Finset (SeqVert X) := Finset.univ.filter fun z : SeqVert X ↦ z.1.val + 1 = i.val
      let Q : Finset (SeqVert X) := Finset.univ.filter fun z : SeqVert X ↦ i.val + 1 = z.1.val
      have hdisj : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        omega
      have hunion : (SeqGraph X).neighborFinset u0 = P ∪ Q := by
        ext z
        simp [P, Q, u0, or_comm]
      have hP : #P = seqPrev X i := by
        rw [seqPrev_def]
        split_ifs with hi0
        · have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val - 1, by omega⟩))) = #P := by
            refine Finset.card_bij
              (fun (a : Fin (X ⟨i.val - 1, by omega⟩)) _ ↦
                (⟨⟨i.val - 1, by omega⟩, a⟩ : SeqVert X))
              ?_ ?_ ?_
            · intro a _; simp [P]; omega
            · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
            · intro z hz
              rcases z with ⟨zi, zb⟩
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val - 1,
                  Nat.lt_trans (Nat.sub_lt hi0 Nat.one_pos) i.isLt⟩) :=
                ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
              exact ⟨zb, Finset.mem_univ _, rfl⟩
          rw [← hbij, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _; omega
      have hQ : #Q = seqNext X i := by
        rw [seqNext_def]
        split_ifs with hid
        · have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val + 1, hid⟩))) = #Q := by
            refine Finset.card_bij
              (fun (a : Fin (X ⟨i.val + 1, hid⟩)) _ ↦ (⟨⟨i.val + 1, hid⟩, a⟩ : SeqVert X))
              ?_ ?_ ?_
            · intro a _; simp [Q]
            · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
            · intro z hz
              rcases z with ⟨zi, zb⟩
              simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val + 1, hid⟩) :=
                ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
              exact ⟨zb, Finset.mem_univ _, rfl⟩
          rw [← hbij, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, hP, hQ]
    rw [hdeg_eq] at hdeg_le
    exact Nat.cast_le.mp hdeg_le
  · calc
      #G.edgeFinset ≤ #H.edgeFinset := Finset.card_le_card fun e he ↦ by
        rw [mem_edgeFinset] at he ⊢
        exact edgeSet_mono hGH he
      _ = #(SeqGraph X).edgeFinset := iso.card_edgeFinset_eq
      _ = seqF X := card_edgeFinset_seqGraph X

/-! ### Single-Unit Mass-Shift Lemma on Finite Sequences -/

/-- Shift `1` unit of mass from index `p` to index `q` in a sequence `X : Fin (d + 1) → ℕ`. -/
def shiftOne {d : ℕ} (X : Fin (d + 1) → ℕ) (p q : Fin (d + 1)) : Fin (d + 1) → ℕ :=
  fun i ↦ if i = p then X p - 1 else if i = q then X q + 1 else X i

lemma shiftOne_apply {d : ℕ} (X : Fin (d + 1) → ℕ) (p q i : Fin (d + 1)) :
    shiftOne X p q i = if i = p then X p - 1 else if i = q then X q + 1 else X i :=
  rfl

@[simp]
lemma shiftOne_apply_self {d : ℕ} (X : Fin (d + 1) → ℕ) (p q : Fin (d + 1)) :
    shiftOne X p q p = X p - 1 := by
  simp [shiftOne]

@[simp]
lemma shiftOne_apply_target {d : ℕ} (X : Fin (d + 1) → ℕ) {p q : Fin (d + 1)} (hpq : p ≠ q) :
    shiftOne X p q q = X q + 1 := by
  simp [shiftOne, hpq.symm]

lemma shiftOne_apply_ne {d : ℕ} (X : Fin (d + 1) → ℕ) {p q i : Fin (d + 1)}
    (hip : i ≠ p) (hiq : i ≠ q) :
    shiftOne X p q i = X i := by
  simp [shiftOne, hip, hiq]

lemma sum_shiftOne {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hpq : p ≠ q) (hp : 1 ≤ X p) :
    ∑ i : Fin (d + 1), shiftOne X p q i = ∑ i : Fin (d + 1), X i := by
  let T : Finset (Fin (d + 1)) := {p, q}
  rw [← Finset.sum_sdiff (Finset.subset_univ T), ← Finset.sum_sdiff (Finset.subset_univ T)]
  have hrest : ∑ i ∈ Finset.univ \ T, shiftOne X p q i = ∑ i ∈ Finset.univ \ T, X i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hi
    exact shiftOne_apply_ne X hi.1 hi.2
  rw [hrest]
  simp only [T]
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  rw [shiftOne_apply_self, shiftOne_apply_target X hpq]
  omega

lemma seqG_shiftOne {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hpq : p ≠ q) (hp : 1 ≤ X p) :
    seqG (shiftOne X p q) + p.val = seqG X + q.val := by
  rw [seqG_def, seqG_def]
  let T : Finset (Fin (d + 1)) := {p, q}
  rw [← Finset.sum_sdiff (Finset.subset_univ T), ← Finset.sum_sdiff (Finset.subset_univ T)]
  have hrest : ∑ i ∈ Finset.univ \ T, i.val * shiftOne X p q i =
      ∑ i ∈ Finset.univ \ T, i.val * X i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hi
    rw [shiftOne_apply_ne X hi.1 hi.2]
  rw [hrest]
  simp only [T]
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  rw [shiftOne_apply_self, shiftOne_apply_target X hpq]
  zify [hp]
  ring

private lemma sum_ite_castSucc_mul {d : ℕ} (r : Fin (d + 1)) (Y : Fin (d + 1) → ℕ) :
    ∑ k : Fin d, (if k.castSucc = r then (1 : ℤ) else 0) * (Y k.succ : ℤ) =
      (seqNext Y r : ℤ) := by
  rw [seqNext_def]
  split_ifs with hr
  · let k0 : Fin d := ⟨r.val, by omega⟩
    have hk0 : ∀ k : Fin d, k.castSucc = r ↔ k = k0 := by
      intro k
      simp [k0, Fin.ext_iff]
    calc
      ∑ k : Fin d, (if k.castSucc = r then (1 : ℤ) else 0) * (Y k.succ : ℤ) =
          ∑ k : Fin d, if k = k0 then (Y k.succ : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : k = k0
        · rw [ite_eq_left h, ite_eq_left ((hk0 k).mpr h), one_mul]
        · rw [ite_eq_right h, ite_eq_right (mt (hk0 k).mp h), zero_mul]
      _ = (Y k0.succ : ℤ) := by simp
      _ = (Y ⟨r.val + 1, hr⟩ : ℤ) := rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.castSucc ≠ r := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [hne]

private lemma sum_mul_ite_succ {d : ℕ} (r : Fin (d + 1)) (Y : Fin (d + 1) → ℕ) :
    ∑ k : Fin d, (Y k.castSucc : ℤ) * (if k.succ = r then (1 : ℤ) else 0) =
      (seqPrev Y r : ℤ) := by
  rw [seqPrev_def]
  split_ifs with hr
  · let k0 : Fin d := ⟨r.val - 1, by omega⟩
    have hk0 : ∀ k : Fin d, k.succ = r ↔ k = k0 := by
      intro k
      simp only [k0, Fin.ext_iff, Fin.val_succ]
      omega
    calc
      ∑ k : Fin d, (Y k.castSucc : ℤ) * (if k.succ = r then (1 : ℤ) else 0) =
          ∑ k : Fin d, if k = k0 then (Y k.castSucc : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : k = k0
        · rw [ite_eq_left h, ite_eq_left ((hk0 k).mpr h), mul_one]
        · rw [ite_eq_right h, ite_eq_right (mt (hk0 k).mp h), mul_zero]
      _ = (Y k0.castSucc : ℤ) := by simp
      _ = (Y ⟨r.val - 1, by omega⟩ : ℤ) := rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.succ ≠ r := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [hne]

lemma seqF_shiftOne {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hpq : p ≠ q) (hp : 1 ≤ X p) :
    seqF (shiftOne X p q) + seqPrev X p + seqNext X p =
      seqF X + seqPrev (shiftOne X p q) q + seqNext (shiftOne X p q) q := by
  let X' := shiftOne X p q
  let Δ : Fin (d + 1) → ℤ := fun i ↦ (X' i : ℤ) - (X i : ℤ)
  have hΔ : ∀ i : Fin (d + 1),
      Δ i = (if i = q then (1 : ℤ) else 0) - (if i = p then (1 : ℤ) else 0) := by
    intro i
    dsimp only [Δ, X']
    by_cases h1 : i = p
    · subst h1
      rw [shiftOne_apply_self, ite_eq_right hpq, ite_eq_left rfl]
      zify [hp]; ring
    · by_cases h2 : i = q
      · subst h2
        rw [shiftOne_apply_target X hpq, ite_eq_left rfl, ite_eq_right h1]
        push_cast; ring
      · rw [shiftOne_apply_ne X h1 h2, ite_eq_right h2, ite_eq_right h1]
        ring
  have hdiff : (seqF X' : ℤ) - (seqF X : ℤ) =
      ((seqNext X q : ℤ) - (seqNext X p : ℤ)) +
        ((seqPrev X' q : ℤ) - (seqPrev X' p : ℤ)) := by
    rw [seqF_def, seqF_def]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin d,
        (X' k.castSucc : ℤ) * (X' k.succ : ℤ) - (X k.castSucc : ℤ) * (X k.succ : ℤ) =
          Δ k.castSucc * (X k.succ : ℤ) + (X' k.castSucc : ℤ) * Δ k.succ := by
      intro k
      dsimp only [Δ]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, hΔ, sub_mul, mul_sub, Finset.sum_sub_distrib,
      sum_ite_castSucc_mul, sum_mul_ite_succ]
  have hnq : (seqNext X' q : ℤ) =
      (seqNext X q : ℤ) - if q.val + 1 = p.val then 1 else 0 := by
    rw [seqNext_def, seqNext_def]
    split_ifs with hq hp_eq
    · have hp_val : (⟨q.val + 1, hq⟩ : Fin (d + 1)) = p := Fin.ext hp_eq
      rw [hp_val]; dsimp only [X']; rw [shiftOne_apply_self]; zify [hp]
    · dsimp only [X']
      rw [shiftOne_apply_ne X (fun h ↦ hp_eq (congrArg Fin.val h))
        (fun h ↦ by have := congrArg Fin.val h; simp at this)]
      ring
    · exfalso; omega
    · simp
  have hpp : (seqPrev X' p : ℤ) =
      (seqPrev X p : ℤ) + if q.val + 1 = p.val then 1 else 0 := by
    rw [seqPrev_def, seqPrev_def]
    split_ifs with hp0 hp_eq
    · have hq_val : (⟨p.val - 1, by omega⟩ : Fin (d + 1)) = q := Fin.ext (by simp; omega)
      rw [hq_val]; dsimp only [X']; rw [shiftOne_apply_target X hpq]
      push_cast; ring
    · dsimp only [X']
      rw [shiftOne_apply_ne X (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
        (fun h ↦ hp_eq (by have := congrArg Fin.val h; simp at this; omega))]
      ring
    · exfalso; omega
    · simp
  zify
  linarith

lemma seqPrev_shiftOne_of_pos_of_ne {d : ℕ} (X : Fin (d + 1) → ℕ) {p q i : Fin (d + 1)}
    (hi : 0 < i.val) (hnp : i.val - 1 ≠ p.val) (hnq : i.val - 1 ≠ q.val) :
    seqPrev (shiftOne X p q) i = X ⟨i.val - 1, by omega⟩ := by
  rw [seqPrev_of_pos _ hi]
  exact shiftOne_apply_ne X (Fin.ne_of_val_ne hnp) (Fin.ne_of_val_ne hnq)

lemma seqPrev_shiftOne_succ {d : ℕ} (X : Fin (d + 1) → ℕ) {p q i : Fin (d + 1)}
    (hi : 0 < i.val) (hp : i.val = p.val + 1) :
    seqPrev (shiftOne X p q) i = X p - 1 := by
  rw [seqPrev_of_pos _ hi]
  have heq : (⟨i.val - 1, by omega⟩ : Fin (d + 1)) = p := Fin.ext (by simp [hp])
  rw [heq, shiftOne_apply_self]

lemma seqNext_shiftOne_of_lt_of_ne {d : ℕ} (X : Fin (d + 1) → ℕ) {p q i : Fin (d + 1)}
    (hi : i.val + 1 < d + 1) (hnp : i.val + 1 ≠ p.val) (hnq : i.val + 1 ≠ q.val) :
    seqNext (shiftOne X p q) i = X ⟨i.val + 1, hi⟩ := by
  rw [seqNext_of_lt _ hi]
  exact shiftOne_apply_ne X (Fin.ne_of_val_ne hnp) (Fin.ne_of_val_ne hnq)

lemma seqNext_shiftOne_pred {d : ℕ} (X : Fin (d + 1) → ℕ) {p q i : Fin (d + 1)}
    (hi : i.val + 1 < d + 1) (hp : i.val + 1 = p.val) :
    seqNext (shiftOne X p q) i = X p - 1 := by
  rw [seqNext_of_lt _ hi]
  have heq : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = p := Fin.ext hp
  rw [heq, shiftOne_apply_self]

end Papers.arxiv_2509_01825
