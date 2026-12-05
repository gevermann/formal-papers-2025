module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02246.EdgeSwitching
public import Papers.arxiv_2501_02246.HansenConditions
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Edge-Elimination Switching Lemmas (`V₁`–`V₄`)

Section 4 local edge-switching lemmas ruling out `(2, 2)`-, `(1, 2)`-, and `(1, 3)`-edges in
chemical graphs maximizing a topological index (`V₁`–`V₄`), together with the sharp repair and
counterexample for `\label{lem:V4}`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.edgeCounts_x22_eq_zero_of_maximizes`: a chemical graph maximizing `f`
  with `0 < f.valV1` has `x₂₂ = 0`.
- `Papers.arxiv_2501_02246.edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes`: if `0 < f.valV1`
  and `0 < f.valV2`, then `x₁₂ = 0` and `x₂₂ = 0`.
- `Papers.arxiv_2501_02246.edgeCounts_x13_eq_zero_of_maximizes`: if `0 < f.valV3`, then
  `x₁₃ = 0`.
- `Papers.arxiv_2501_02246.edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4` and
  `Papers.arxiv_2501_02246.iso_pathGraph_or_edgeCounts_x12_eq_zero_of_valV4_of_x13_eq_zero`:
  sharp repair of `\label{lem:V4}` under `0 < f.valV4` (and downstream form with `x₁₃ = 0`).
- `Papers.arxiv_2501_02246.erratumLemV4Index`, `erratumLemV4Graph`, `erratumLemV4_counterexample`:
  explicit `8`-vertex counterexample refuting the literal `\label{lem:V4}` disjunction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 4: `\label{lem:V1}`, and `\label{lem:V4}`.

## Formalization Notes

`\label{lem:V4}` (`main.tex:478-480`) claims `m = n - 1 ∧ G ≃g P_n` or `m ≥ n ∧ x₁₂ = 0` under
`0 < V₄`. This fails when `m = n - 1` and `x₁₂ = 0`: `erratumLemV4Index = ⟨3, 3, 0, -4, -4⟩` has
`V₄ = 1 > 0` and is maximized by the non-path `8`-vertex tree `erratumLemV4Graph` (`x₁₃ = 5`,
`x₃₃ = 2`). See `erratumLemV4_counterexample` and
`edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

private lemma dist_getVert_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    (r : G.Walk a b) (i : ℕ) : G.dist a (r.getVert i) ≤ i := by
  induction r generalizing i with
  | nil => simp
  | @cons x y z hxy t ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [SimpleGraph.Walk.getVert_cons _ _ (Nat.succ_ne_zero j)]
      simp only [Nat.succ_sub_one]
      have h1 := hconn.dist_triangle (u := x) (v := y) (w := t.getVert j)
      have h2 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
      have h3 := ih j; omega

/-- **Lemma 1 (`lem:V1`)**: if `0 < f.valV1` and `G` maximizes `f` over all chemical graphs of the
same order and size, then `(edgeCounts G).x22 = 0`. -/
theorem edgeCounts_x22_eq_zero_of_maximizes {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) {G : SimpleGraph V} (hmax : Maximizes f G) :
    (edgeCounts G).x22 = 0 := by
  classical
  by_contra hne
  have hx22_pos : 0 < (edgeCounts G).x22 := Nat.pos_of_ne_zero hne
  rw [edgeCounts_x22] at hx22_pos
  obtain ⟨u, v, huv, hu2, hv2⟩ := exists_adj_of_edgeTypeCount_pos hx22_pos
  obtain ⟨hG_chem, _⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hmax_deg : G.maxDegree ≤ 3 := hG_chem.maxDegree_le_three
  obtain ⟨x, hux, hxv, hu_nbr⟩ := exists_other_neighbor_of_deg_two huv.symm hu2
  obtain ⟨y, hvy, hyu, hv_nbr⟩ := exists_other_neighbor_of_deg_two huv hv2
  by_cases hxy : x = y
  · subst hxy; set w := x
    have hw3 : G.degree w = 3 := by
      rcases hG_chem.degree_eq_one_or_two_or_three w with hw1 | hw2 | hw3
      · exfalso
        have hpair : #({u, v} : Finset V) ≤ #(G.neighborFinset w) := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset w u).mpr hux.symm,
            Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset w v).mpr hvy.symm)⟩)
        rw [Finset.card_pair huv.ne, G.card_neighborFinset_eq_degree, hw1] at hpair; omega
      · exfalso
        have hw_set : G.neighborFinset w = {u, v} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset w u).mpr hux.symm,
              Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset w v).mpr hvy.symm)⟩)
            (by rw [G.card_neighborFinset_eq_degree, hw2, Finset.card_pair huv.ne])).symm
        refine card_lt_absurd_of_closed_four hconn hn7 u v w w fun a ha b hab ↦ ?_
        have hb := (G.mem_neighborFinset a b).mpr hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        · rw [hu_nbr, Finset.mem_insert, Finset.mem_singleton] at hb; dsimp only [w] at *; tauto
        · rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hb; dsimp only [w] at *; tauto
        · rw [hw_set, Finset.mem_insert, Finset.mem_singleton] at hb; tauto
        · rw [hw_set, Finset.mem_insert, Finset.mem_singleton] at hb; tauto
      · exact hw3
    obtain ⟨t, q, htq, htu, hqu, hwt, hwq, hw_nbr⟩ :=
      exists_two_other_neighbors_of_deg_three hux hw3
    have hv_in_w : v ∈ ({u, t, q} : Finset V) := by
      rw [← hw_nbr]; exact (G.mem_neighborFinset w v).mpr hvy.symm
    have hzw_ne : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ G.Adj w z ∧
        G.neighborFinset w = {u, v, z} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_w
      rcases hv_in_w with hvu | hvt | hvq
      · exact absurd hvu huv.symm.ne
      · exact ⟨q, hqu, by rw [hvt]; exact htq.symm, hwq.ne', hwq,
          by rw [← hvt] at hw_nbr; exact hw_nbr⟩
      · exact ⟨t, htu, by rw [hvq]; exact htq, hwt.ne', hwt,
          by rw [← hvq] at hw_nbr; rw [hw_nbr, Finset.pair_comm]⟩
    obtain ⟨z, hzu, hzv, hzw, hwz, hw_nbr'⟩ := hzw_ne
    have huz_not : ¬ G.Adj u z := fun h ↦ by
      have hm := (G.mem_neighborFinset u z).mpr h
      rw [hu_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
    have hvz_not : ¬ G.Adj v z := fun h ↦ by
      have hm := (G.mem_neighborFinset v z).mpr h
      rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> contradiction
    rcases hG_chem.degree_eq_one_or_two_or_three z with hz1 | hz2 | hz3
    · exfalso
      have hz_set := neighborFinset_eq_singleton_deg_one hwz hz1
      refine card_lt_absurd_of_closed_four hconn hn7 u v w z fun a ha b hab ↦ ?_
      have hb := (G.mem_neighborFinset a b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | haw | rfl
      · simp only [hu_nbr, Finset.mem_insert, Finset.mem_singleton] at hb
        dsimp only [w] at *; tauto
      · simp only [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hb
        dsimp only [w] at *; tauto
      · rw [haw] at hb
        simp only [hw_nbr', Finset.mem_insert, Finset.mem_singleton] at hb; tauto
      · simp only [hz_set, Finset.mem_singleton] at hb; tauto
    · obtain ⟨y₀, hzy₀, hy₀w, hz_nbr⟩ := exists_other_neighbor_of_deg_two hwz hz2
      have hy₀_ne_u : y₀ ≠ u := by rintro rfl; exact huz_not hzy₀.symm
      have hy₀_ne_v : y₀ ≠ v := by rintro rfl; exact hvz_not hzy₀.symm
      have hzv_not : ¬ G.Adj z v := fun h ↦ hvz_not h.symm
      have hconn' : (switchEdges G {s(u, v)} {s(z, v)}).Connected := by
        refine switchEdges_connected hconn fun e he ↦ ?_
        rw [Finset.mem_singleton.mp he]
        have huw' : (switchEdges G {s(u, v)} {s(z, v)}).Adj u w :=
          switchEdges_adj_old hux fun h ↦ sym2_ne_right hux.ne' hxv (Finset.mem_singleton.mp h)
        have hwz' : (switchEdges G {s(u, v)} {s(z, v)}).Adj w z :=
          switchEdges_adj_old hwz fun h ↦ sym2_ne_right hzu hzv (Finset.mem_singleton.mp h)
        have hzv' : (switchEdges G {s(u, v)} {s(z, v)}).Adj z v :=
          switchEdges_adj_new (Finset.mem_singleton_self _) hzv
        exact ⟨u, v, rfl, (huw'.reachable.trans hwz'.reachable).trans hzv'.reachable⟩
      let S : Finset (Sym2 V) := {s(u, v), s(u, w), s(w, z), s(z, y₀)}
      have hSsubG : S ⊆ G.edgeFinset := fun e he ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
      have hNu : ∀ a ∈ G.neighborFinset u, s(u, a) ∈ S := fun a ha ↦ by
        rw [hu_nbr, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha <;> simp [S, ha]
      have hNz : ∀ a ∈ G.neighborFinset z, s(z, a) ∈ S := fun a ha ↦ by
        rw [hz_nbr, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha <;> simp [S, Sym2.eq_swap, ha]
      refine contradiction_of_switchEdges_move hmax huv hzv_not hzu.symm hzv (by omega)
        hconn' S (by simp [S]) hSsubG hNu hNz ?_
      have hSD : (S \ {s(u, v)}) ∪ {s(z, v)} = {s(u, w), s(w, z), s(z, y₀), s(z, v)} :=
        sdiff_four_fst (sym2_ne_right hux.ne' hxv) (sym2_ne_right hzu hzv)
          (sym2_ne_left hzu hzv)
      rw [hSD,
        sum_four_edges s(u, w) s(w, z) s(z, y₀) s(z, v) (sym2_ne_left hux.ne hzu.symm)
          (sym2_ne_left hzu.symm hy₀_ne_u.symm) (sym2_ne_left hzu.symm huv.ne)
          (sym2_ne_left hzw.symm hy₀w.symm) (sym2_ne_left hzw.symm hxv)
          (sym2_ne_right hzy₀.ne' hy₀_ne_v),
        sum_four_edges s(u, v) s(u, w) s(w, z) s(z, y₀) (sym2_ne_right huv.ne' hxv.symm)
          (sym2_ne_left hux.ne hzu.symm) (sym2_ne_left hzu.symm hy₀_ne_u.symm)
          (sym2_ne_left hux.ne hzu.symm) (sym2_ne_left hzu.symm hy₀_ne_u.symm)
          (sym2_ne_left hzw.symm hy₀w.symm)]
      simp only [sym2_lift_moveDeg, sym2_lift_coeff_mk, moveDeg_left, moveDeg_right hzu.symm,
        moveDeg_ne hux.ne' hzw.symm, moveDeg_ne hy₀_ne_u hzy₀.ne',
        moveDeg_ne huv.ne' hzv.symm, hu2, hv2, hw3, hz2, Nat.reduceSub, Nat.reduceAdd]
      have hv1_le := f.valV1_le (degree_mem_one_two_three hG_chem y₀)
        (by simp : (3 : ℕ) ∈ ({2, 3} : Set ℕ))
      simp only [TopologicalIndex.coeff_13, TopologicalIndex.coeff_22, TopologicalIndex.coeff_23,
        TopologicalIndex.coeff_32, TopologicalIndex.coeff_33] at hv1_le ⊢
      linarith
    · obtain ⟨y₀, y₁, hy₀₁, hy₀w, hy₁w, hzy₀, hzy₁, hz_nbr⟩ :=
        exists_two_other_neighbors_of_deg_three hwz hz3
      have hy₀_ne_u : y₀ ≠ u := by rintro rfl; exact huz_not hzy₀.symm
      have hy₀_ne_v : y₀ ≠ v := by rintro rfl; exact hvz_not hzy₀.symm
      have hy₁_ne_u : y₁ ≠ u := by rintro rfl; exact huz_not hzy₁.symm
      have hy₁_ne_v : y₁ ≠ v := by rintro rfl; exact hvz_not hzy₁.symm
      have huy₀_not : ¬ G.Adj u y₀ := fun h ↦ by
        have hm := (G.mem_neighborFinset u y₀).mpr h
        rw [hu_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      have hvy₁_not : ¬ G.Adj v y₁ := fun h ↦ by
        have hm := (G.mem_neighborFinset v y₁).mpr h
        rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      let D : Finset (Sym2 V) := {s(z, y₀), s(z, y₁)}
      let A : Finset (Sym2 V) := {s(u, y₀), s(v, y₁)}
      let G' := switchEdges G D A
      have hDsub : D ⊆ G.edgeFinset := fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact G.mem_edgeFinset.mpr hzy₀
        · rw [Finset.mem_singleton.mp he]; exact G.mem_edgeFinset.mpr hzy₁
      have hAdisj : Disjoint A G.edgeFinset := Finset.disjoint_left.mpr fun e hA hG ↦ by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact huy₀_not (G.mem_edgeFinset.mp hG)
        · rw [Finset.mem_singleton.mp hA] at hG; exact hvy₁_not (G.mem_edgeFinset.mp hG)
      have hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag := fun e hA ↦ by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Sym2.mk_isDiag_iff.not.mpr hy₀_ne_u.symm
        · rw [Finset.mem_singleton.mp hA]; exact Sym2.mk_isDiag_iff.not.mpr hy₁_ne_v.symm
      have hDpair : s(z, y₀) ≠ s(z, y₁) := sym2_ne_right hzy₀.ne' hy₀₁
      have hApair : s(u, y₀) ≠ s(v, y₁) := sym2_ne_left huv.ne hy₁_ne_u.symm
      have hcard : #A = #D := by rw [Finset.card_pair hApair, Finset.card_pair hDpair]
      have hdeg_f : ∀ a : V, G'.degree a = G.degree a -
          ((if a ∈ s(z, y₀) then 1 else 0) + (if a ∈ s(z, y₁) then 1 else 0)) +
          ((if a ∈ s(u, y₀) then 1 else 0) + (if a ∈ s(v, y₁) then 1 else 0)) := fun a ↦ by
        rw [switchEdges_degree_eq_of_count hDsub hAdisj hAnoDiag a,
          card_filter_pair_mem a hDpair, card_filter_pair_mem a hApair]
      have hdz' : G'.degree z = 1 := by
        rw [hdeg_f z]; simp [Sym2.mem_iff, hzu, hzv, hzy₀.ne, hzy₁.ne, hz3]
      have hdu' : G'.degree u = 3 := by
        rw [hdeg_f u]; simp [Sym2.mem_iff, hzu.symm, hy₀_ne_u.symm, hy₁_ne_u.symm, huv.ne, hu2]
      have hdv' : G'.degree v = 3 := by
        rw [hdeg_f v]; simp [Sym2.mem_iff, hzv.symm, hy₀_ne_v.symm, hy₁_ne_v.symm, huv.ne', hv2]
      have hdeg_other : ∀ a : V, a ≠ z → a ≠ u → a ≠ v → G'.degree a = G.degree a := by
        intro a haz hau hav; rw [hdeg_f a]; simp only [Sym2.mem_iff]
        rcases eq_or_ne a y₀ with rfl | hay₀
        · have hp : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨z, hzy₀.symm⟩
          simp [haz, hau, hav, hy₀₁]; omega
        rcases eq_or_ne a y₁ with rfl | hay₁
        · have hp : 1 ≤ G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨z, hzy₁.symm⟩
          simp [haz, hau, hav, hy₀₁.symm]; omega
        simp [haz, hau, hav, hay₀, hay₁]
      have hmax' : ∀ a : V, G'.degree a ≤ 3 := fun a ↦ by
        rcases eq_or_ne a z with rfl | haz; · omega
        rcases eq_or_ne a u with rfl | hau; · omega
        rcases eq_or_ne a v with rfl | hav; · omega
        rw [hdeg_other a haz hau hav]; exact degree_le_three_of_isChemical hG_chem a
      have hconn' : G'.Connected := by
        refine switchEdges_connected hconn fun e he ↦ ?_
        have hzw' : G'.Adj z w := switchEdges_adj_old hwz.symm fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h
          · exact sym2_ne_right hzw.symm hy₀w.symm h
          · exact sym2_ne_right hzw.symm hy₁w.symm (Finset.mem_singleton.mp h)
        have hwu' : G'.Adj w u := switchEdges_adj_old hux.symm fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h
          · exact sym2_ne_right hzu.symm hy₀_ne_u.symm h
          · exact sym2_ne_right hzu.symm hy₁_ne_u.symm (Finset.mem_singleton.mp h)
        have hwv' : G'.Adj w v := switchEdges_adj_old hvy.symm fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h
          · exact sym2_ne_right hzv.symm hy₀_ne_v.symm h
          · exact sym2_ne_right hzv.symm hy₁_ne_v.symm (Finset.mem_singleton.mp h)
        have huy₀' : G'.Adj u y₀ := switchEdges_adj_new (by simp [A]) hy₀_ne_u.symm
        have hvy₁' : G'.Adj v y₁ := switchEdges_adj_new (by simp [A]) hy₁_ne_v.symm
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨z, y₀, rfl, (hzw'.reachable.trans hwu'.reachable).trans huy₀'.reachable⟩
        · rw [Finset.mem_singleton.mp he]
          exact ⟨z, y₁, rfl, (hzw'.reachable.trans hwv'.reachable).trans hvy₁'.reachable⟩
      let S₀ : Finset (Sym2 V) := {s(u, v), s(u, w), s(v, w), s(w, z)}
      let S : Finset (Sym2 V) := S₀ ∪ D
      have hS₀sub : S₀ ⊆ G.edgeFinset := fun e he ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
      have hy₀_not : ∀ e ∈ S₀, y₀ ∉ e := fun e he ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          simp [Sym2.mem_iff, hy₀_ne_u, hy₀_ne_v, hy₀w, hzy₀.ne']
      have hy₁_not : ∀ e ∈ S₀, y₁ ∉ e := fun e he ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          simp [Sym2.mem_iff, hy₁_ne_u, hy₁_ne_v, hy₁w, hzy₁.ne']
      have hS₀D : Disjoint S₀ D := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rcases Finset.mem_insert.mp h2 with rfl | h2
        · exact hy₀_not _ h1 (by simp)
        · exact hy₁_not _ h1 (by simp [Finset.mem_singleton.mp h2])
      have hS₀A : Disjoint S₀ A := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rcases Finset.mem_insert.mp h2 with rfl | h2
        · exact hy₀_not _ h1 (by simp)
        · exact hy₁_not _ h1 (by simp [Finset.mem_singleton.mp h2])
      have hfix : ∀ e ∈ G.edgeFinset \ S, ∀ a ∈ e, G'.degree a = G.degree a := fun e he a hae ↦ by
        refine hdeg_other a ?_ ?_ ?_
        · intro haz; rw [haz] at hae
          refine notMem_of_neighborFinset_subset (S := S) (c := z) (fun b hb ↦ ?_) he hae
          rw [hz_nbr] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          dsimp only [S, S₀, D]
          rcases hb with hb | hb | hb
          · rw [hb, Sym2.eq_swap]; simp
          · rw [hb]; simp
          · rw [hb]; simp
        · intro hau; rw [hau] at hae
          refine notMem_of_neighborFinset_subset (S := S) (c := u) (fun b hb ↦ ?_) he hae
          rw [hu_nbr] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          dsimp only [S, S₀]
          rcases hb with hb | hb <;> rw [hb] <;> simp
        · intro hav; rw [hav] at hae
          refine notMem_of_neighborFinset_subset (S := S) (c := v) (fun b hb ↦ ?_) he hae
          rw [hv_nbr] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          dsimp only [S, S₀]
          rcases hb with hb | hb
          · rw [hb, Sym2.eq_swap]; simp
          · rw [hb]; simp
      have hev := switchEdges_evalGraph_sub_of_subset hconn hn3 hmax_deg hAdisj hAnoDiag
        hconn' (G'.maxDegree_le_of_forall_degree_le 3 hmax') f S Finset.subset_union_right
        (Finset.union_subset hS₀sub hDsub) hfix
      rw [Finset.union_sdiff_cancel_right hS₀D, Finset.sum_union hS₀A, Finset.sum_union hS₀D]
        at hev
      dsimp only [S₀, D, A] at hev; dsimp only [G', D, A] at hdu' hdv' hdz' hdeg_other
      have hsum4 := sum_four_edges s(u, v) s(u, w) s(v, w) s(w, z)
        (sym2_ne_right huv.ne' hxv.symm) (sym2_ne_left huv.ne hux.ne)
        (sym2_ne_left hux.ne hzu.symm) (sym2_ne_left huv.ne hux.ne)
        (sym2_ne_left hux.ne hzu.symm) (sym2_ne_left hvy.ne hzv.symm)
      rw [hsum4, hsum4, sum_two_edges s(u, y₀) s(v, y₁) hApair,
        sum_two_edges s(z, y₀) s(z, y₁) hDpair] at hev
      simp only [sym2_lift_coeff_mk, hdu', hdv', hdeg_other w hzw.symm hux.ne' hvy.ne',
        hdz', hdeg_other y₀ hzy₀.ne' hy₀_ne_u hy₀_ne_v,
        hdeg_other y₁ hzy₁.ne' hy₁_ne_u hy₁_ne_v, hu2, hv2, hw3, hz3] at hev
      have hv1_2 := f.valV1_le (by simp : (3 : ℕ) ∈ ({1, 2, 3} : Set ℕ))
        (by simp : (3 : ℕ) ∈ ({2, 3} : Set ℕ))
      simp only [TopologicalIndex.coeff_33, TopologicalIndex.coeff_22, TopologicalIndex.coeff_23,
        TopologicalIndex.coeff_31] at hev
      simp only [TopologicalIndex.coeff_33, TopologicalIndex.coeff_23] at hv1_2
      exact contradiction_of_switchEdges hmax hDsub hAdisj hAnoDiag hcard hconn' hmax' (by linarith)
  · have hdeg_xy : 2 ≤ G.degree x ∨ 2 ≤ G.degree y := by
      rcases hG_chem.degree_eq_one_or_two_or_three x with hx1 | hx2 | hx3
      · rcases hG_chem.degree_eq_one_or_two_or_three y with hy1 | hy2 | hy3
        · exfalso
          have hx_set := neighborFinset_eq_singleton_deg_one hux hx1
          have hy_set := neighborFinset_eq_singleton_deg_one hvy hy1
          refine card_lt_absurd_of_closed_four hconn hn7 u v x y fun a ha b hab ↦ ?_
          have hb := (G.mem_neighborFinset a b).mpr hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl <;>
            simp only [hu_nbr, hv_nbr, hx_set, hy_set, Finset.mem_insert, Finset.mem_singleton]
              at hb <;> tauto
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have h_of_deg_ge_two : ∀ (u' v' x' y' : V), G.Adj u' v' → G.degree u' = 2 → G.degree v' = 2 →
        G.Adj u' x' → x' ≠ v' → G.neighborFinset u' = {v', x'} →
        G.Adj v' y' → y' ≠ u' → G.neighborFinset v' = {u', y'} →
        x' ≠ y' → 2 ≤ G.degree y' → False := by
      intro u' v' x' y' hu'v' hu'2 hv'2 hu'x' hx'v' hu'_nbr hv'y' hy'u' hv'_nbr hx'y' hy'2
      have hv'x'_not : ¬ G.Adj v' x' := fun h ↦ by
        have hm := (G.mem_neighborFinset v' x').mpr h
        rw [hv'_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact hu'x'.ne rfl; exact hx'y' rfl]
      have hconn' : (switchEdges G {s(u', x')} {s(v', x')}).Connected := by
        refine switchEdges_connected hconn fun e he ↦ ?_
        rw [Finset.mem_singleton.mp he]
        have hu'v'' : (switchEdges G {s(u', x')} {s(v', x')}).Adj u' v' :=
          switchEdges_adj_old hu'v' fun h ↦
            sym2_ne_right hu'v'.ne' hx'v'.symm (Finset.mem_singleton.mp h)
        have hv'x'' : (switchEdges G {s(u', x')} {s(v', x')}).Adj v' x' :=
          switchEdges_adj_new (Finset.mem_singleton_self _) hx'v'.symm
        exact ⟨u', x', rfl, hu'v''.reachable.trans hv'x''.reachable⟩
      let S : Finset (Sym2 V) := {s(u', x'), s(u', v'), s(v', y')}
      have hSsubG : S ⊆ G.edgeFinset := fun e he ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
      have hNu : ∀ a ∈ G.neighborFinset u', s(u', a) ∈ S := fun a ha ↦ by
        rw [hu'_nbr, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [S]
      have hNv : ∀ a ∈ G.neighborFinset v', s(v', a) ∈ S := fun a ha ↦ by
        rw [hv'_nbr, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [S, Sym2.eq_swap]
      refine contradiction_of_switchEdges_move hmax hu'x' hv'x'_not hu'v'.ne hx'v'.symm (by omega)
        hconn' S (by simp [S]) hSsubG hNu hNv ?_
      have hSD : (S \ {s(u', x')}) ∪ {s(v', x')} = {s(u', v'), s(v', y'), s(v', x')} :=
        sdiff_three_fst (sym2_ne_right hu'v'.ne' hx'v'.symm) (sym2_ne_left hu'v'.ne' hx'v'.symm)
      rw [hSD,
        sum_three_edges _ _ _ (sym2_ne_left hu'v'.ne hy'u'.symm)
          (sym2_ne_left hu'v'.ne hu'x'.ne) (sym2_ne_right hv'y'.ne' hx'y'.symm),
        sum_three_edges s(u', x') s(u', v') s(v', y') (sym2_ne_right hu'x'.ne' hx'v')
          (sym2_ne_right hx'v' hx'y') (sym2_ne_left hu'v'.ne hy'u'.symm)]
      simp only [sym2_lift_moveDeg, sym2_lift_coeff_mk, moveDeg_left, moveDeg_right hu'v'.ne,
        moveDeg_ne hy'u' hv'y'.ne', moveDeg_ne hu'x'.ne' hx'v', hu'2, hv'2,
        Nat.reduceSub, Nat.reduceAdd]
      have hy'_mem : G.degree y' ∈ ({2, 3} : Set ℕ) := by
        rcases hG_chem.degree_eq_one_or_two_or_three y' with h1 | h2 | h3 <;>
          [omega; simp [h2]; simp [h3]]
      have hv1_le := f.valV1_le (degree_mem_one_two_three hG_chem x') hy'_mem
      rw [TopologicalIndex.coeff_22, TopologicalIndex.coeff_13]; linarith
    rcases hdeg_xy with hx2 | hy2
    · exact h_of_deg_ge_two v u y x huv.symm hv2 hu2 hvy hyu hv_nbr hux hxv hu_nbr
        (Ne.symm hxy) hx2
    · exact h_of_deg_ge_two u v x y huv hu2 hv2 hux hxv hu_nbr hvy hyu hv_nbr hxy hy2

/-- **Lemma 2 (`lem:V2`)**: if `0 < f.valV1`, `0 < f.valV2`, and `G` maximizes `f` over all
chemical graphs of the same order and size, then `(edgeCounts G).x12 = 0` and
`(edgeCounts G).x22 = 0`. -/
theorem edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV1 : 0 < f.valV1) (hV2 : 0 < f.valV2)
    {G : SimpleGraph V} (hmax : Maximizes f G) :
    (edgeCounts G).x12 = 0 ∧ (edgeCounts G).x22 = 0 := by
  classical
  have hx22 : (edgeCounts G).x22 = 0 := edgeCounts_x22_eq_zero_of_maximizes hV1 hmax
  refine ⟨?_, hx22⟩
  by_contra hne
  have hx12_pos : 0 < edgeTypeCount G 1 2 := by rw [← edgeCounts_x12]; exact Nat.pos_of_ne_zero hne
  obtain ⟨u, v, huv, hu1, hv2⟩ := exists_adj_of_edgeTypeCount_pos hx12_pos
  obtain ⟨hG_chem, _⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hu_nbr := neighborFinset_eq_singleton_deg_one huv.symm hu1
  obtain ⟨w, hvw, hwu, hv_nbr⟩ := exists_other_neighbor_of_deg_two huv hv2
  have hw3 : G.degree w = 3 := by
    rcases hG_chem.degree_eq_one_or_two_or_three w with hw1 | hw2 | hw3
    · exfalso
      have hw_nbr := neighborFinset_eq_singleton_deg_one hvw hw1
      refine card_lt_absurd_of_closed_four hconn hn7 u v w w fun a ha b hab ↦ ?_
      have hb := (G.mem_neighborFinset a b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [hu_nbr, hv_nbr, hw_nbr, Finset.mem_insert, Finset.mem_singleton] at hb <;> tauto
    · exfalso
      have hpos : 0 < edgeTypeCount G 2 2 := by
        rw [edgeTypeCount_def, Set.ncard_pos]
        exact ⟨s(v, w), G.mem_edgeSet.mpr hvw,
          (isEdgeOfDegrees_mk_iff_degree G 2 2 v w).mpr (Or.inl ⟨hv2, hw2⟩)⟩
      rw [← edgeCounts_x22, hx22] at hpos; omega
    · exact hw3
  obtain ⟨x, y, _, hxv, hyv, hwx, hwy, hw_nbr⟩ := exists_two_other_neighbors_of_deg_three hvw hw3
  have hdeg_xy : 2 ≤ G.degree x ∨ 2 ≤ G.degree y := by
    rcases hG_chem.degree_eq_one_or_two_or_three x with hx1 | hx2 | hx3
    · rcases hG_chem.degree_eq_one_or_two_or_three y with hy1 | hy2 | hy3
      · exfalso
        have hx_nbr := neighborFinset_eq_singleton_deg_one hwx hx1
        have hy_nbr := neighborFinset_eq_singleton_deg_one hwy hy1
        refine card_lt_absurd_of_closed_five hconn hn7 u v w x y fun a ha b hab ↦ ?_
        have hb := (G.mem_neighborFinset a b).mpr hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          simp only [hu_nbr, hv_nbr, hw_nbr, hx_nbr, hy_nbr, Finset.mem_insert,
            Finset.mem_singleton] at hb <;> tauto
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  have h_switch : ∀ (x' : V), x' ≠ v → G.Adj w x' → 2 ≤ G.degree x' → False := by
    intro x' hx'v hwx' hx'2
    have huw_ne : u ≠ w := by intro h; rw [h] at hu1; omega
    have hx'u : x' ≠ u := fun h ↦ by
      have hm := (G.mem_neighborFinset u w).mpr (h ▸ hwx'.symm)
      rw [hu_nbr, Finset.mem_singleton] at hm; exact hvw.ne' hm
    have huw_not : ¬ G.Adj u w := fun h ↦ by
      have hm := (G.mem_neighborFinset u w).mpr h
      rw [hu_nbr, Finset.mem_singleton] at hm; exact hvw.ne' hm
    have hvx'_not : ¬ G.Adj v x' := fun h ↦ by
      have hm := (G.mem_neighborFinset v x').mpr h
      rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> [exact hx'u rfl; exact hwx'.ne' rfl]
    let D : Finset (Sym2 V) := {s(u, v), s(w, x')}
    let A : Finset (Sym2 V) := {s(u, w), s(v, x')}
    have hconn' : (switchEdges G D A).Connected := by
      refine switchEdges_connected hconn fun e he ↦ ?_
      have huw' : (switchEdges G D A).Adj u w := switchEdges_adj_new (by simp [A]) huw_ne
      have hwv' : (switchEdges G D A).Adj w v := switchEdges_adj_old hvw.symm fun h ↦ by
        rcases Finset.mem_insert.mp h with h | h
        · exact sym2_ne_left huw_ne.symm hvw.ne' h
        · exact sym2_ne_right hvw.ne hx'v.symm (Finset.mem_singleton.mp h)
      have hvx'' : (switchEdges G D A).Adj v x' := switchEdges_adj_new (by simp [A]) hx'v.symm
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨u, v, rfl, huw'.reachable.trans hwv'.reachable⟩
      · rw [Finset.mem_singleton.mp he]; exact ⟨w, x', rfl, hwv'.reachable.trans hvx''.reachable⟩
    have hx'_mem : G.degree x' ∈ ({2, 3} : Set ℕ) := by
      rcases hG_chem.degree_eq_one_or_two_or_three x' with h1 | h2 | h3 <;>
        [omega; simp [h2]; simp [h3]]
    have hv2_le := f.valV2_le hx'_mem
    refine contradiction_of_switchEdges_pair hmax huv hwx' huw_not hvx'_not huw_ne hx'u.symm
      hvw.ne hx'v.symm hconn' ?_
    rw [hu1, hv2, hw3, TopologicalIndex.coeff_13, TopologicalIndex.coeff_12]; linarith
  rcases hdeg_xy with hx2 | hy2
  · exact h_switch x hxv hwx hx2
  · exact h_switch y hyv hwy hy2

/-- **Lemma 3 (`lem:V3`)**: if `0 < f.valV3` and `G` maximizes `f` over all chemical graphs of
the same order and size, then `(edgeCounts G).x13 = 0`. -/
theorem edgeCounts_x13_eq_zero_of_maximizes {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV3 : 0 < f.valV3) {G : SimpleGraph V} (hmax : Maximizes f G) :
    (edgeCounts G).x13 = 0 := by
  classical
  by_contra hne
  have hx13_pos : 0 < edgeTypeCount G 1 3 := by rw [← edgeCounts_x13]; exact Nat.pos_of_ne_zero hne
  obtain ⟨u, v, huv, hu1, hv3⟩ := exists_adj_of_edgeTypeCount_pos hx13_pos
  obtain ⟨hG_chem, _⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hu_nbr := neighborFinset_eq_singleton_deg_one huv.symm hu1
  obtain ⟨x, y, hxy, hxu, hyu, hvx, hvy, hv_nbr⟩ :=
    exists_two_other_neighbors_of_deg_three huv hv3
  have hdeg_xy : 2 ≤ G.degree x ∨ 2 ≤ G.degree y := by
    rcases hG_chem.degree_eq_one_or_two_or_three x with hx1 | hx2 | hx3
    · rcases hG_chem.degree_eq_one_or_two_or_three y with hy1 | hy2 | hy3
      · exfalso
        have hx_nbr := neighborFinset_eq_singleton_deg_one hvx hx1
        have hy_nbr := neighborFinset_eq_singleton_deg_one hvy hy1
        refine card_lt_absurd_of_closed_four hconn hn7 u v x y fun a ha b hab ↦ ?_
        have hb := (G.mem_neighborFinset a b).mpr hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp only [hu_nbr, hv_nbr, hx_nbr, hy_nbr, Finset.mem_insert, Finset.mem_singleton]
            at hb <;> tauto
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  have h_switch : ∀ (x' y' : V), x' ≠ y' → x' ≠ u → y' ≠ u → G.Adj v x' → G.Adj v y' →
      G.neighborFinset v = {u, x', y'} → 2 ≤ G.degree y' → False := by
    intro x' y' hxy' hx'u hy'u hvx' hvy' hv_nbr' hy'2
    have huy'_not : ¬ G.Adj u y' := fun h ↦ by
      have hm := (G.mem_neighborFinset u y').mpr h
      rw [hu_nbr, Finset.mem_singleton] at hm; exact hvy'.ne' hm
    have hconn' : (switchEdges G {s(v, y')} {s(u, y')}).Connected := by
      refine switchEdges_connected hconn fun e he ↦ ?_
      rw [Finset.mem_singleton.mp he]
      have hvu' : (switchEdges G {s(v, y')} {s(u, y')}).Adj v u :=
        switchEdges_adj_old huv.symm fun h ↦
          sym2_ne_right huv.ne hy'u.symm (Finset.mem_singleton.mp h)
      have huy'' : (switchEdges G {s(v, y')} {s(u, y')}).Adj u y' :=
        switchEdges_adj_new (Finset.mem_singleton_self _) hy'u.symm
      exact ⟨v, y', rfl, hvu'.reachable.trans huy''.reachable⟩
    let S : Finset (Sym2 V) := {s(v, y'), s(u, v), s(v, x')}
    have hSsubG : S ⊆ G.edgeFinset := fun e he ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
    have hNv : ∀ a ∈ G.neighborFinset v, s(v, a) ∈ S := fun a ha ↦ by
      rw [hv_nbr', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [S, Sym2.eq_swap]
    have hNu : ∀ a ∈ G.neighborFinset u, s(u, a) ∈ S := fun a ha ↦ by
      rw [hu_nbr, Finset.mem_singleton] at ha; subst ha; simp [S]
    refine contradiction_of_switchEdges_move hmax hvy' huy'_not huv.symm.ne hy'u.symm (by omega)
      hconn' S (by simp [S]) hSsubG hNv hNu ?_
    have hSD : (S \ {s(v, y')}) ∪ {s(u, y')} = {s(u, v), s(v, x'), s(u, y')} :=
      sdiff_three_fst (sym2_ne_left huv.ne hy'u.symm) (sym2_ne_right hvx'.ne' hxy')
    rw [hSD,
      sum_three_edges _ _ _ (sym2_ne_left huv.ne hx'u.symm) (sym2_ne_right huv.ne' hvy'.ne)
        (sym2_ne_left huv.ne' hvy'.ne),
      sum_three_edges _ _ _ (sym2_ne_right hy'u hvy'.ne') (sym2_ne_right hvy'.ne' hxy'.symm)
        (sym2_ne_left huv.ne hx'u.symm)]
    simp only [sym2_lift_moveDeg, sym2_lift_coeff_mk, moveDeg_left, moveDeg_right huv.symm.ne,
      moveDeg_ne hvx'.ne' hx'u, moveDeg_ne hvy'.ne' hy'u, hu1, hv3, Nat.reduceSub, Nat.reduceAdd]
    have hy'_mem : G.degree y' ∈ ({2, 3} : Set ℕ) := by
      rcases hG_chem.degree_eq_one_or_two_or_three y' with h1 | h2 | h3 <;>
        [omega; simp [h2]; simp [h3]]
    have hv3_le := f.valV3_le (degree_mem_one_two_three hG_chem x') hy'_mem
    simp only [TopologicalIndex.coeff_22, TopologicalIndex.coeff_13]; linarith
  rcases hdeg_xy with hx2 | hy2
  · exact h_switch y x hxy.symm hyu hxu hvy hvx
      (hv_nbr.trans (congrArg (insert u) (Finset.pair_comm x y))) hx2
  · exact h_switch x y hxy hxu hyu hvx hvy hv_nbr hy2

/-- **Lemma 4 (`lem:V4`, sharp repair)**: if `0 < f.valV4` and `G` maximizes `f` over all
chemical graphs of the same order and size, then either `G` is a path (`m = n - 1` and
`G ≃g P_n`) or `(edgeCounts G).x12 = 0`. -/
theorem edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4 {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV4 : 0 < f.valV4) {G : SimpleGraph V} (hmax : Maximizes f G) :
    (G.edgeSet.ncard = Fintype.card V - 1 ∧
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) ∨
    (edgeCounts G).x12 = 0 := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnot_path, hx12_ne⟩ := hcon
  obtain ⟨hG_chem, _⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hnot_iso : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    rintro ⟨iso⟩
    exact hnot_path ⟨(Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega)), ⟨iso⟩⟩
  have hx12_pos : 0 < edgeTypeCount G 1 2 := by
    rw [← edgeCounts_x12]; exact Nat.pos_of_ne_zero hx12_ne
  obtain ⟨u₀, v₀, hu₀v₀, hu₀1, hv₀2⟩ := exists_adj_of_edgeTypeCount_pos hx12_pos
  have hu₀_nbr := neighborFinset_eq_singleton_deg_one hu₀v₀.symm hu₀1
  have hex3 : ∃ z : V, G.degree z = 3 := by
    by_contra! hall
    have hdeg3 : G.degreeCount 3 = 0 := by
      rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun z _ ↦ hall z
    have := hG_chem.three_mul_degreeCount_three_eq; have := hG_chem.six_mul_card_eq
    have := hG_chem.ncard_edgeSet_eq_sum; have := hG_chem.card_le_ncard_edgeSet_add_one
    exact hnot_iso (hG_chem.nonempty_iso_pathGraph_of_ncard_eq_sub_one_of_degreeCount_three_eq_zero
      (by omega) (by omega)).1
  let S3 : Finset V := Finset.univ.filter fun z : V ↦ G.degree z = 3
  have hS3_ne : S3.Nonempty := by
    obtain ⟨z, hz⟩ := hex3; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨w, hwS3, hw_min⟩ := Finset.exists_min_image S3 (G.dist v₀) hS3_ne
  have hw3 : G.degree w = 3 := (Finset.mem_filter.mp hwS3).2
  have hw_le : ∀ z : V, G.degree z = 3 → G.dist v₀ w ≤ G.dist v₀ z :=
    fun z hz ↦ hw_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hv₀w : v₀ ≠ w := by intro h; rw [h] at hv₀2; omega
  have hu₀w : u₀ ≠ w := by intro h; rw [h] at hu₀1; omega
  obtain ⟨q, hq_len⟩ := hconn.exists_walk_length_eq_dist v₀ w
  let p := q.bypass
  have hp_path : p.IsPath := q.bypass_isPath
  have hp_len : p.length = G.dist v₀ w :=
    le_antisymm (q.length_bypass_le_length.trans_eq hq_len) (G.dist_le p)
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hnil : ∀ {a b : V} (r : G.Walk a b), r.length = 0 → a = b := by
      rintro a b ⟨⟩ h <;> [rfl; simp at h]
    exact hv₀w (hnil p (by omega))
  let u_c := p.getVert (p.length - 1)
  have hu₀_not : u₀ ∉ p.support := not_mem_isPath_of_deg_one hp_path hu₀1 hu₀v₀.ne hu₀w
  have hu_c_ne_u₀ : u_c ≠ u₀ := fun h ↦
    hu₀_not (h ▸ SimpleGraph.Walk.getVert_mem_support p (p.length - 1))
  have hadj_uw : G.Adj u_c w := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h
  have hu_c_deg2 : G.degree u_c = 2 := by
    rcases Nat.eq_or_lt_of_le hp_pos with hp1 | hp1
    · have heq : u_c = v₀ := by dsimp only [u_c]; rw [← hp1]; exact p.getVert_zero
      rw [heq, hv₀2]
    · have h2 : 2 ≤ G.degree u_c :=
        two_le_degree_getVert_of_isPath hp_path (i := p.length - 1) (by omega) (by omega)
      have hdist : G.dist v₀ u_c ≤ p.length - 1 := dist_getVert_le hconn p (p.length - 1)
      rcases hG_chem.degree_eq_one_or_two_or_three u_c with h1 | h2' | h3
      · omega
      · exact h2'
      · have hdist_le : G.dist v₀ w ≤ G.dist v₀ u_c := hw_le u_c h3
        omega
  obtain ⟨x, y, hxy, hxu_c, hyu_c, hwx, hwy, hw_nbr⟩ :=
    exists_two_other_neighbors_of_deg_three hadj_uw hw3
  have h_not_v₀ : ∀ t : V, G.Adj w t → t ≠ u_c → t ≠ v₀ := fun t hwt htu htv ↦ by
    have hd : G.dist v₀ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (htv ▸ hwt.symm)
    have hp1 : p.length = 1 := by omega
    have heq : u_c = v₀ := by dsimp only [u_c]; rw [hp1]; exact p.getVert_zero
    exact htu (htv.trans heq.symm)
  have hxv₀ := h_not_v₀ x hwx hxu_c; have hyv₀ := h_not_v₀ y hwy hyu_c
  have h_not_u₀ : ∀ t : V, G.Adj w t → t ≠ u₀ := fun t hwt htu ↦ by
    have hm := (G.mem_neighborFinset u₀ w).mpr (htu ▸ hwt.symm)
    rw [hu₀_nbr, Finset.mem_singleton] at hm; exact hv₀w hm.symm
  have hxu₀ := h_not_u₀ x hwx; have hyu₀ := h_not_u₀ y hwy
  have hu₀x_not : ¬ G.Adj u₀ x := fun h ↦ by
    have hm := (G.mem_neighborFinset u₀ x).mpr h
    rw [hu₀_nbr, Finset.mem_singleton] at hm; exact hxv₀ hm
  have hconn' : (switchEdges G {s(w, x)} {s(u₀, x)}).Connected := by
    let G' := switchEdges G {s(w, x)} {s(u₀, x)}
    refine switchEdges_connected hconn fun e he ↦ ?_
    rw [Finset.mem_singleton.mp he]
    have hreach_p : ∀ i ≤ p.length, G'.Reachable v₀ (p.getVert i) := by
      intro i hi; induction i with
      | zero => simp [SimpleGraph.Walk.getVert_zero]
      | succ j ih =>
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        refine switchEdges_adj_old (p.adj_getVert_succ (by omega)) fun h ↦ ?_
        rw [Finset.mem_singleton] at h
        by_cases hlast : j + 1 = p.length
        · have hj_uc : p.getVert j = u_c := by
            dsimp only [u_c]; rw [show p.length - 1 = j by omega]
          have hj1_w : p.getVert (j + 1) = w := by rw [hlast, SimpleGraph.Walk.getVert_length]
          rw [hj_uc, hj1_w] at h; exact sym2_ne_left hadj_uw.ne hxu_c.symm h
        · have hne1 : p.getVert j ≠ w := fun heq ↦ by
            have := hp_path.getVert_injOn (by simp; omega) (by simp)
              (heq.trans p.getVert_length.symm); omega
          have hne2 : p.getVert (j + 1) ≠ w := fun heq ↦ by
            have := hp_path.getVert_injOn (by simp; omega) (by simp)
              (heq.trans p.getVert_length.symm); omega
          exact (sym2_ne_left hne1.symm hne2.symm).symm h
    have hv₀w_reach : G'.Reachable v₀ w := by
      have h := hreach_p p.length le_rfl; rwa [SimpleGraph.Walk.getVert_length] at h
    have hv₀u₀' : G'.Adj v₀ u₀ := switchEdges_adj_old hu₀v₀.symm fun h ↦
      sym2_ne_left hv₀w hxv₀.symm (Finset.mem_singleton.mp h)
    have hu₀x' : G'.Adj u₀ x := switchEdges_adj_new (Finset.mem_singleton_self _) hxu₀.symm
    exact ⟨w, x, rfl, (hv₀w_reach.symm.trans hv₀u₀'.reachable).trans hu₀x'.reachable⟩
  let S : Finset (Sym2 V) := {s(w, x), s(u₀, v₀), s(u_c, w), s(w, y)}
  have hSsubG : S ⊆ G.edgeFinset := fun e he ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hNw : ∀ a ∈ G.neighborFinset w, s(w, a) ∈ S := fun a ha ↦ by
    rw [hw_nbr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [S, Sym2.eq_swap]
  have hNu₀ : ∀ a ∈ G.neighborFinset u₀, s(u₀, a) ∈ S := fun a ha ↦ by
    rw [hu₀_nbr, Finset.mem_singleton] at ha; subst ha; simp [S]
  refine contradiction_of_switchEdges_move hmax hwx hu₀x_not hu₀w.symm hxu₀.symm (by omega)
    hconn' S (by simp [S]) hSsubG hNw hNu₀ ?_
  have hSD : (S \ {s(w, x)}) ∪ {s(u₀, x)} = {s(u₀, v₀), s(u_c, w), s(w, y), s(u₀, x)} :=
    sdiff_four_fst (sym2_ne_left hu₀w hxu₀.symm) (sym2_ne_left hadj_uw.ne hxu_c.symm)
      (sym2_ne_right hwy.ne' hxy.symm)
  rw [hSD,
    sum_four_edges _ _ _ _ (sym2_ne_left hu_c_ne_u₀.symm hu₀w) (sym2_ne_left hu₀w hyu₀.symm)
      (sym2_ne_right hu₀v₀.ne' hxv₀.symm) (sym2_ne_left hadj_uw.ne hyu_c.symm)
      (sym2_ne_left hu_c_ne_u₀ hxu_c.symm) (sym2_ne_left hu₀w.symm hwx.ne),
    sum_four_edges _ _ _ _ (sym2_ne_left hu₀w.symm hv₀w.symm) (sym2_ne_right hxu_c hwx.ne')
      (sym2_ne_right hwx.ne' hxy) (sym2_ne_left hu_c_ne_u₀.symm hu₀w)
      (sym2_ne_left hu₀w hyu₀.symm) (sym2_ne_left hadj_uw.ne hyu_c.symm)]
  simp only [sym2_lift_moveDeg, sym2_lift_coeff_mk, moveDeg_left, moveDeg_right hu₀w.symm,
    moveDeg_ne hv₀w hu₀v₀.ne', moveDeg_ne hadj_uw.ne hu_c_ne_u₀,
    moveDeg_ne hwy.ne' hyu₀, moveDeg_ne hwx.ne' hxu₀, hu₀1, hv₀2, hu_c_deg2, hw3,
    Nat.reduceSub, Nat.reduceAdd]
  have hv4_le := f.valV4_le (degree_mem_one_two_three hG_chem x)
    (degree_mem_one_two_three hG_chem y)
  simp only [TopologicalIndex.coeff_12, TopologicalIndex.coeff_22, TopologicalIndex.coeff_23]
  linarith

/-- Downstream corollary of `\label{lem:V4}` under `x_{13} = 0`: either `m = n - 1` and
`G ≃g P_n`, or `n ≤ m` and `x_{12} = 0`. -/
theorem iso_pathGraph_or_edgeCounts_x12_eq_zero_of_valV4_of_x13_eq_zero {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV4 : 0 < f.valV4) {G : SimpleGraph V} (hmax : Maximizes f G)
    (hx13 : (edgeCounts G).x13 = 0) :
    (G.edgeSet.ncard = Fintype.card V - 1 ∧
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) ∨
    (Fintype.card V ≤ G.edgeSet.ncard ∧ (edgeCounts G).x12 = 0) := by
  rcases edgeCounts_x12_eq_zero_or_iso_pathGraph_of_valV4 hV4 hmax with hpath | hx12
  · exact Or.inl hpath
  · refine Or.inr ⟨?_, hx12⟩
    have hG_chem := (maximizes_def f G).mp hmax |>.1
    have := hG_chem.six_mul_card_eq; have := hG_chem.ncard_edgeSet_eq_sum
    have := hG_chem.card_le_ncard_edgeSet_add_one; omega

/-- Topological index `⟨3, 3, 0, -4, -4⟩` with `valV4 = 1 > 0`, refuting the literal statement
of `\label{lem:V4}` when `m = n - 1` and `x_{12} = 0`. -/
@[expose] def erratumLemV4Index : TopologicalIndex := ⟨3, 3, 0, -4, -4⟩

theorem erratumLemV4Index_def : erratumLemV4Index = ⟨3, 3, 0, -4, -4⟩ := rfl
@[simp, grind =] theorem erratumLemV4Index_c12 : erratumLemV4Index.c12 = 3 := rfl
@[simp, grind =] theorem erratumLemV4Index_c13 : erratumLemV4Index.c13 = 3 := rfl
@[simp, grind =] theorem erratumLemV4Index_c22 : erratumLemV4Index.c22 = 0 := rfl
@[simp, grind =] theorem erratumLemV4Index_c23 : erratumLemV4Index.c23 = -4 := rfl
@[simp, grind =] theorem erratumLemV4Index_c33 : erratumLemV4Index.c33 = -4 := rfl

/-- Tree counterexample on `8` vertices (`0-1-2` backbone with leaves `3,4` at `0`, `5` at `1`,
and `6,7` at `2`) showing that `\label{lem:V4}` fails as literally stated when `m = n - 1` and
`x_{12} = 0`. -/
def erratumLemV4Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u == 0 && (v == 1 || v == 3 || v == 4)) || (u == 1 && (v == 0 || v == 2 || v == 5)) ||
     (u == 2 && (v == 1 || v == 6 || v == 7)) || ((u == 3 || u == 4) && v == 0) ||
     (u == 5 && v == 1) || ((u == 6 || u == 7) && v == 2)) = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

theorem erratumLemV4Graph_adj (u v : Fin 8) :
    erratumLemV4Graph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 1 ∨ v = 6 ∨ v = 7)) ∨ ((u = 3 ∨ u = 4) ∧ v = 0) ∨
      (u = 5 ∧ v = 1) ∨ ((u = 6 ∨ u = 7) ∧ v = 2) := by
  dsimp only [erratumLemV4Graph]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Counterexample to `\label{lem:V4}` as literally stated in `main.tex:478-480`:
`erratumLemV4Index` satisfies `0 < valV4`, `erratumLemV4Graph` maximizes `erratumLemV4Index`
among all chemical graphs of order `8` and size `7`, yet `erratumLemV4Graph` is neither
isomorphic to `P_8` nor of size `≥ 8`. -/
theorem erratumLemV4_counterexample :
    0 < erratumLemV4Index.valV4 ∧ Maximizes erratumLemV4Index erratumLemV4Graph ∧
      ¬ Nonempty (erratumLemV4Graph ≃g SimpleGraph.pathGraph 8) ∧
      erratumLemV4Graph.edgeSet.ncard < 8 := by
  have hval : 0 < erratumLemV4Index.valV4 := by rw [TopologicalIndex.valV4_def]; simp; norm_num
  let decAdj : DecidableRel erratumLemV4Graph.Adj := fun u v ↦
    decidable_of_iff ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 1 ∨ v = 6 ∨ v = 7)) ∨ ((u = 3 ∨ u = 4) ∧ v = 0) ∨
      (u = 5 ∧ v = 1) ∨ ((u = 6 ∨ u = 7) ∧ v = 2)) (erratumLemV4Graph_adj u v).symm
  have hconn : erratumLemV4Graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr0 : ∀ z : Fin 8, erratumLemV4Graph.Reachable 0 z := fun z ↦ by
      fin_cases z <;> first
        | exact SimpleGraph.Reachable.refl _
        | exact SimpleGraph.Adj.reachable (by decide)
        | exact (SimpleGraph.Adj.reachable (by decide : erratumLemV4Graph.Adj 0 1)).trans
            (SimpleGraph.Adj.reachable (by decide))
        | exact ((SimpleGraph.Adj.reachable (by decide : erratumLemV4Graph.Adj 0 1)).trans
            (SimpleGraph.Adj.reachable (by decide : erratumLemV4Graph.Adj 1 2))).trans
            (SimpleGraph.Adj.reachable (by decide))
    exact (hr0 u).symm.trans (hr0 v)
  have hm : erratumLemV4Graph.edgeSet.ncard = 7 := by
    rw [← erratumLemV4Graph.coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hchem : IsChemicalGraph erratumLemV4Graph := by
    rw [isChemicalGraph_iff_edgeFinset_nat, Fintype.card_fin]
    have hcard_e : #erratumLemV4Graph.edgeFinset = 7 := by decide
    exact ⟨hconn, by decide, by omega,
      erratumLemV4Graph.maxDegree_le_of_forall_degree_le 3 (by decide)⟩
  have hec : edgeCounts erratumLemV4Graph = ⟨0, 5, 0, 0, 2⟩ := by
    rw [edgeCounts_def]; simp only [edgeTypeCount_eq_card_filter]; ext <;> dsimp only <;> decide
  have heval : erratumLemV4Index.evalGraph erratumLemV4Graph = 7 := by
    rw [TopologicalIndex.evalGraph_def, hec, TopologicalIndex.evalCounts_mk]; simp; norm_num
  have hmax : Maximizes erratumLemV4Index erratumLemV4Graph := by
    refine (maximizes_def erratumLemV4Index erratumLemV4Graph).mpr ⟨hchem, fun H hH hmH ↦ ?_⟩
    have hH_hc := hH.meetsHansenConditions
    rw [Fintype.card_fin, hmH.trans hm] at hH_hc
    obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, _, hc2, _, hc4, _, _, _⟩ := hH_hc
    have hle_int : (3 : ℤ) * ((edgeCounts H).x12 + (edgeCounts H).x13) ≤
        7 + 4 * ((edgeCounts H).x23 + (edgeCounts H).x33) := by
      rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 ∨ n3 = 3) with rfl | rfl | rfl | rfl
      · omega
      · simp only [deltaIndicator_eq_min] at hc4; omega
      · have hn2_eq : n2 = 2 := by omega
        have h22 := hc2 (by simp [hn2_eq]); rw [hn2_eq] at h22; omega
      · omega
    have hle_real : (3 : ℝ) * (((edgeCounts H).x12 : ℝ) + (edgeCounts H).x13) ≤
        7 + 4 * (((edgeCounts H).x23 : ℝ) + (edgeCounts H).x33) := by exact_mod_cast hle_int
    rw [heval, TopologicalIndex.evalGraph_def, TopologicalIndex.evalCounts_def]
    simp only [erratumLemV4Index_c12, erratumLemV4Index_c13, erratumLemV4Index_c22,
      erratumLemV4Index_c23, erratumLemV4Index_c33]
    linarith
  have hnot_iso : ¬ Nonempty (erratumLemV4Graph ≃g SimpleGraph.pathGraph 8) := by
    rintro ⟨iso⟩
    have heq := (Iso.edgeCounts_eq iso).trans (edgeCounts_pathGraph (n := 8) (by omega))
    rw [hec] at heq; have h12 := congrArg EdgeCounts.x12 heq; dsimp at h12; omega
  exact ⟨hval, hmax, hnot_iso, by omega⟩

end Papers.arxiv_2501_02246
