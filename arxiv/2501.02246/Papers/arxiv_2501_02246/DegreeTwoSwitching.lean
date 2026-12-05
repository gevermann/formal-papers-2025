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

public import Papers.arxiv_2501_02246.SwitchingLemmas

/-!
# Degree-2 Elimination Switching Lemma for Family `F₃`

Degree-`2` switching reduction showing that any chemical graph maximizing a topological index with
`0 < V₁, V₆, V₇, V₈` contains at most one vertex of degree `2` (`G.degreeCount 2 ≤ 1`), used in
the characterization of family `F₃` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.degreeCount_two_le_one_of_maximizes_of_valV1_valV6_valV7_valV8`:
  if `0 < f.valV1`, `0 < f.valV6`, `0 < f.valV7`, and `0 < f.valV8`, then any chemical graph
  maximizing `f` has `G.degreeCount 2 ≤ 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 5.1 (`\label{thm_F3}`, `main.tex:548-571`): degree-`2` adjacency and switching argument
  proving `n₂ ≤ 1`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

private lemma adj_neighbors_of_deg_two_three {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV6 : 0 < f.valV6) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : Maximizes f G) {v w u₁ u₂ : V} (hvw : v ≠ w) (hv2 : G.degree v = 2)
    (hw2 : G.degree w = 2) (hu₁₂ : u₁ ≠ u₂) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂)
    (hu₁3 : G.degree u₁ = 3) (hu₂3 : G.degree u₂ = 3) : G.Adj u₁ u₂ := by
  let _ := Classical.decEq V
  by_contra hadj_not
  obtain ⟨hG_chem, _⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected
  have hn3 : 3 ≤ Fintype.card V := by have := hG_chem.seven_le_card; omega
  have hv_nbr : G.neighborFinset v = {u₁, u₂} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset v u₁).mpr hvu₁,
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v u₂).mpr hvu₂)⟩)
      (by rw [G.card_neighborFinset_eq_degree, hv2, Finset.card_pair hu₁₂])).symm
  have hvw_not : ¬ G.Adj v w := fun h ↦ by
    have hm := (G.mem_neighborFinset v w).mpr h
    rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact absurd hw2 (by omega)
  have hcase_adj : ∀ a b : V, a ≠ b → G.Adj v a → G.Adj v b → G.degree a = 3 →
      G.degree b = 3 → ¬ G.Adj a b → G.Adj w a → False := by
    intro a b hab_ne hva hvb ha3 hb3 hnot_ab hwa
    have hbw : b ≠ w := fun h ↦ by rw [h, hw2] at hb3; omega
    have hconn' : (switchEdges G {s(v, b), s(w, a)} {s(v, w), s(b, a)}).Connected := by
      refine switchEdges_connected hconn fun e he ↦ ?_
      have hva' : (switchEdges G {s(v, b), s(w, a)} {s(v, w), s(b, a)}).Adj v a :=
        switchEdges_adj_old hva fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h
          · exact sym2_ne_right hva.ne' hab_ne h
          · exact sym2_ne_left hvw hva.ne (Finset.mem_singleton.mp h)
      have hvw' : (switchEdges G {s(v, b), s(w, a)} {s(v, w), s(b, a)}).Adj v w :=
        switchEdges_adj_new (by simp) hvw
      have hba' : (switchEdges G {s(v, b), s(w, a)} {s(v, w), s(b, a)}).Adj b a :=
        switchEdges_adj_new (by simp) hab_ne.symm
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨v, b, rfl, hva'.reachable.trans hba'.symm.reachable⟩
      · rw [Finset.mem_singleton.mp he]
        exact ⟨w, a, rfl, hvw'.symm.reachable.trans hva'.reachable⟩
    refine contradiction_of_switchEdges_pair hmax hvb hwa hvw_not (fun h ↦ hnot_ab h.symm)
      hvw hva.ne hbw hab_ne.symm hconn' ?_
    rw [hv2, hw2, ha3, hb3, TopologicalIndex.coeff_22, TopologicalIndex.coeff_33,
      TopologicalIndex.coeff_23]
    rw [TopologicalIndex.valV6_def] at hV6; linarith
  by_cases hwu₁ : G.Adj w u₁
  · exact hcase_adj u₁ u₂ hu₁₂ hvu₁ hvu₂ hu₁3 hu₂3 hadj_not hwu₁
  by_cases hwu₂ : G.Adj w u₂
  · exact hcase_adj u₂ u₁ hu₁₂.symm hvu₂ hvu₁ hu₂3 hu₁3 (fun h ↦ hadj_not h.symm) hwu₂
  obtain ⟨u₃, hu₃_mem⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree, hw2]; omega : 0 < #(G.neighborFinset w))
  have hwu₃ : G.Adj w u₃ := (G.mem_neighborFinset w u₃).mp hu₃_mem
  have hu₃u₁ : u₃ ≠ u₁ := by rintro rfl; exact hwu₁ hwu₃
  have hu₃u₂ : u₃ ≠ u₂ := by rintro rfl; exact hwu₂ hwu₃
  have hu₃v : u₃ ≠ v := by rintro rfl; exact hvw_not hwu₃.symm
  have hvu₃_not : ¬ G.Adj v u₃ := fun h ↦ by
    have hm := (G.mem_neighborFinset v u₃).mpr h
    rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  let D : Finset (Sym2 V) := {s(v, u₁), s(v, u₂), s(w, u₃)}
  let A : Finset (Sym2 V) := {s(v, w), s(v, u₃), s(u₁, u₂)}
  let G' := switchEdges G D A
  have hD12 : s(v, u₁) ≠ s(v, u₂) := sym2_ne_right hvu₁.ne' hu₁₂
  have hD13 : s(v, u₁) ≠ s(w, u₃) := sym2_ne_left hvw hu₃v.symm
  have hD23 : s(v, u₂) ≠ s(w, u₃) := sym2_ne_left hvw hu₃v.symm
  have hA12 : s(v, w) ≠ s(v, u₃) := sym2_ne_right hvw.symm hwu₃.ne
  have hA13 : s(v, w) ≠ s(u₁, u₂) := sym2_ne_left hvu₁.ne hvu₂.ne
  have hA23 : s(v, u₃) ≠ s(u₁, u₂) := sym2_ne_left hvu₁.ne hvu₂.ne
  have hDsub : D ⊆ G.edgeFinset := fun e he ↦ by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hAdisj : Disjoint A G.edgeFinset := Finset.disjoint_left.mpr fun e hA hG ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> exact absurd (G.mem_edgeFinset.mp hG) (by assumption)
  have hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag := fun e hA ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;>
      exact Sym2.mk_isDiag_iff.not.mpr (by first | exact hvw | exact hu₃v.symm | exact hu₁₂)
  have hcard : #A = #D := by
    rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]), Finset.card_pair hA23,
      Finset.card_insert_of_notMem (by simp [hD12, hD13]), Finset.card_pair hD23]
  have hdeg_eq : ∀ z : V, G'.degree z = G.degree z := fun z ↦ by
    rw [switchEdges_degree_eq_of_count hDsub hAdisj hAnoDiag z,
      card_filter_triple_mem z hD12 hD13 hD23, card_filter_triple_mem z hA12 hA13 hA23]
    simp only [Sym2.mem_iff]
    have hu₃_pos : 1 ≤ G.degree u₃ := (G.degree_pos_iff_exists_adj u₃).mpr ⟨w, hwu₃.symm⟩
    have hwu₁_ne : w ≠ u₁ := fun h ↦ by rw [h] at hw2; omega
    have hwu₂_ne : w ≠ u₂ := fun h ↦ by rw [h] at hw2; omega
    rcases eq_or_ne z v with rfl | hzv
    · simp [hvw, hu₃v.symm, hvu₁.ne, hvu₂.ne]; omega
    rcases eq_or_ne z w with rfl | hzw
    · simp [hvw.symm, hwu₃.ne, hwu₁_ne, hwu₂_ne]; omega
    rcases eq_or_ne z u₁ with rfl | hzu₁
    · simp [hvu₁.ne', hwu₁_ne.symm, hu₁₂, hu₃u₁.symm]; omega
    rcases eq_or_ne z u₂ with rfl | hzu₂
    · simp [hvu₂.ne', hwu₂_ne.symm, hu₁₂.symm, hu₃u₂.symm]; omega
    rcases eq_or_ne z u₃ with rfl | hzu₃
    · simp [hu₃v, hwu₃.ne', hu₃u₁, hu₃u₂]; omega
    simp [hzv, hzw, hzu₁, hzu₂, hzu₃]
  have hv_w' : G'.Adj v w := switchEdges_adj_new (by simp [A]) hvw
  have hv_u₃' : G'.Adj v u₃ := switchEdges_adj_new (by simp [A]) hu₃v.symm
  have hu₁_u₂' : G'.Adj u₁ u₂ := switchEdges_adj_new (by simp [A]) hu₁₂
  have hw_u₃' : G'.Reachable w u₃ := hv_w'.symm.reachable.trans hv_u₃'.reachable
  have hwalk_reach : ∀ {a b : V} (r : G.Walk a b), v ∉ r.support → G'.Reachable a b :=
    reachable_of_walk_notMem fun x y hxy hxv hyv ↦ by
      by_cases hmem : s(x, y) ∈ D
      · rcases Finset.mem_insert.mp hmem with h | hmem
        · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
        · rcases Finset.mem_insert.mp hmem with h | hmem
          · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
          · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact hw_u₃'; exact hw_u₃'.symm]
      · exact (switchEdges_adj_old hxy hmem).reachable
  obtain ⟨p, hp⟩ := hconn.exists_isPath u₁ w
  have hvu₁_reach : G'.Reachable v u₁ := by
    by_cases hvp : v ∈ p.support
    · generalize hq_eq : p.dropUntil v hvp = q
      have hq : q.IsPath := hq_eq ▸ hp.dropUntil hvp
      cases q with
      | nil => exact absurd rfl hvw
      | @cons _ z _ hvz t =>
        have hvt : v ∉ t.support := by
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
        have hzw_reach := hwalk_reach t hvt
        have hz_mem := (G.mem_neighborFinset v z).mpr hvz
        rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl
        · exact hv_w'.reachable.trans hzw_reach.symm
        · exact (hv_w'.reachable.trans hzw_reach.symm).trans hu₁_u₂'.symm.reachable
    · exact hv_w'.reachable.trans (hwalk_reach p hvp).symm
  have hconn' : G'.Connected := by
    refine switchEdges_connected hconn fun e he ↦ ?_
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨v, u₁, rfl, hvu₁_reach⟩
    · exact ⟨v, u₂, rfl, hvu₁_reach.trans hu₁_u₂'.reachable⟩
    · exact ⟨w, u₃, rfl, hw_u₃'⟩
  have hmax' : ∀ z : V, G'.degree z ≤ 3 := fun z ↦ by
    rw [hdeg_eq z]; exact degree_le_three_of_isChemical hG_chem z
  have hev := switchEdges_evalGraph_sub_of_subset hconn hn3 hG_chem.maxDegree_le_three hAdisj
    hAnoDiag hconn' (G'.maxDegree_le_of_forall_degree_le 3 hmax') f D Finset.Subset.rfl hDsub
    fun _ _ z _ ↦ hdeg_eq z
  rw [Finset.sdiff_self, Finset.empty_union, sum_three_edges _ _ _ hA12 hA13 hA23,
    sum_three_edges _ _ _ hD12 hD13 hD23] at hev
  dsimp only [G'] at hdeg_eq
  simp only [sym2_lift_coeff_mk, hdeg_eq, hv2, hw2, hu₁3, hu₂3, TopologicalIndex.coeff_22,
    TopologicalIndex.coeff_33, TopologicalIndex.coeff_23] at hev
  rw [TopologicalIndex.valV6_def] at hV6
  exact contradiction_of_switchEdges hmax hDsub hAdisj hAnoDiag hcard hconn' hmax' (by linarith)

private lemma not_two_deg2_nbrs3 {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV6 : 0 < f.valV6) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : Maximizes f G) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (hv₁2 : G.degree v₁ = 2) (hv₁3 : ∀ u ∈ G.neighborFinset v₁, G.degree u = 3)
    (hv₂2 : G.degree v₂ = 2) (hv₂3 : ∀ u ∈ G.neighborFinset v₂, G.degree u = 3) : False := by
  let _ := Classical.decEq V
  obtain ⟨hG_chem, hG_opt⟩ := (maximizes_def f G).mp hmax
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hex_nbrs : ∀ v : V, G.degree v = 2 → (∀ u ∈ G.neighborFinset v, G.degree u = 3) →
      ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
        G.neighborFinset v = {a, b} := by
    intro v hv2 hv3
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hv2]; omega :
      0 < #(G.neighborFinset v))
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    obtain ⟨b, hvb, hba, hv_nbr⟩ := exists_other_neighbor_of_deg_two hva.symm hv2
    exact ⟨a, b, hba.symm, hva, hvb, hv3 a ha,
      hv3 b ((G.mem_neighborFinset v b).mpr hvb), hv_nbr⟩
  obtain ⟨u₁, w₁, hu₁w₁, hvu₁, hvw₁, hu₁3, hw₁3, hv₁_nbr⟩ := hex_nbrs v₁ hv₁2 hv₁3
  obtain ⟨a₂, b₂, ha₂b₂, hva₂, hvb₂, ha₂3, hb₂3, hv₂_nbr⟩ := hex_nbrs v₂ hv₂2 hv₂3
  have hadj₁ : G.Adj u₁ w₁ :=
    adj_neighbors_of_deg_two_three hV6 hmax hv₁₂ hv₁2 hv₂2 hu₁w₁ hvu₁ hvw₁ hu₁3 hw₁3
  have hadj₂ : G.Adj a₂ b₂ :=
    adj_neighbors_of_deg_two_three hV6 hmax hv₁₂.symm hv₂2 hv₁2 ha₂b₂ hva₂ hvb₂ ha₂3 hb₂3
  have hdisj : ∀ x ∈ ({u₁, w₁} : Finset V), ∀ y ∈ ({a₂, b₂} : Finset V), x ≠ y := by
    suffices haux : ∀ x y₁ y₂ : V, x ≠ y₁ → x ≠ y₂ →
        G.Adj v₁ x → G.Adj v₁ y₁ → G.Adj x y₁ → G.degree x = 3 → G.degree y₁ = 3 →
        G.Adj v₂ x → G.Adj v₂ y₂ → G.Adj x y₂ → G.degree y₂ = 3 →
        G.neighborFinset v₁ = {x, y₁} → G.neighborFinset v₂ = {x, y₂} → False by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · subst hxy; exact haux _ w₁ b₂ hu₁w₁ ha₂b₂ hvu₁ hvw₁ hadj₁ hu₁3 hw₁3 hva₂ hvb₂ hadj₂ hb₂3
          hv₁_nbr hv₂_nbr
      · subst hxy; exact haux _ w₁ a₂ hu₁w₁ ha₂b₂.symm hvu₁ hvw₁ hadj₁ hu₁3 hw₁3 hvb₂ hva₂
          hadj₂.symm ha₂3 hv₁_nbr (hv₂_nbr.trans (Finset.pair_comm _ _))
      · subst hxy; exact haux _ u₁ b₂ hu₁w₁.symm ha₂b₂ hvw₁ hvu₁ hadj₁.symm hw₁3 hu₁3 hva₂ hvb₂
          hadj₂ hb₂3 (hv₁_nbr.trans (Finset.pair_comm _ _)) hv₂_nbr
      · subst hxy; exact haux _ u₁ a₂ hu₁w₁.symm ha₂b₂.symm hvw₁ hvu₁ hadj₁.symm hw₁3 hu₁3 hvb₂ hva₂
          hadj₂.symm ha₂3 (hv₁_nbr.trans (Finset.pair_comm _ _))
          (hv₂_nbr.trans (Finset.pair_comm _ _))
    intro x y₁ y₂ hxy₁ hxy₂ hvx hvy₁ hxy₁_a hx3 hy₁3 hv₂x hv₂y₂ hxy₂_a hy₂3 hv₁_n hv₂_n
    by_cases hy₁₂ : y₁ = y₂
    · subst hy₁₂
      have hx_nbr : G.neighborFinset x = {v₁, v₂, y₁} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x v₁).mpr hvx.symm,
            Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x v₂).mpr hv₂x.symm,
              Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x y₁).mpr hxy₁_a)⟩⟩)
          (by rw [G.card_neighborFinset_eq_degree, hx3,
            Finset.card_insert_of_notMem (by simp [hv₁₂, hvy₁.ne]),
            Finset.card_pair hv₂y₂.ne])).symm
      have hy_nbr : G.neighborFinset y₁ = {v₁, v₂, x} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset y₁ v₁).mpr hvy₁.symm,
            Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset y₁ v₂).mpr hv₂y₂.symm,
              Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset y₁ x).mpr hxy₁_a.symm)⟩⟩)
          (by rw [G.card_neighborFinset_eq_degree, hy₁3,
            Finset.card_insert_of_notMem (by simp [hv₁₂, hvx.ne]),
            Finset.card_pair hv₂x.ne])).symm
      refine card_lt_absurd_of_closed_four hconn hn7 v₁ v₂ x y₁ fun a ha b hab ↦ ?_
      have hb := (G.mem_neighborFinset a b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [hv₁_n, hv₂_n, hx_nbr, hy_nbr, Finset.mem_insert, Finset.mem_singleton] at hb
        <;> tauto
    · have h4 : #({v₁, v₂, y₁, y₂} : Finset V) ≤ #(G.neighborFinset x) :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨(G.mem_neighborFinset x v₁).mpr hvx.symm, Finset.insert_subset_iff.mpr
            ⟨(G.mem_neighborFinset x v₂).mpr hv₂x.symm, Finset.insert_subset_iff.mpr
              ⟨(G.mem_neighborFinset x y₁).mpr hxy₁_a,
                Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x y₂).mpr hxy₂_a)⟩⟩⟩)
      have hv₁y₂ : v₁ ≠ y₂ := fun h ↦ by rw [h] at hv₁2; omega
      have hv₂y₁ : v₂ ≠ y₁ := fun h ↦ by rw [h] at hv₂2; omega
      rw [Finset.card_insert_of_notMem (by simp [hv₁₂, hvy₁.ne, hv₁y₂]),
        Finset.card_insert_of_notMem (by simp [hv₂y₁, hv₂y₂.ne]), Finset.card_pair hy₁₂,
        G.card_neighborFinset_eq_degree, hx3] at h4; omega
  have hu₁a₂ := hdisj u₁ (by simp) a₂ (by simp)
  have hu₁b₂ := hdisj u₁ (by simp) b₂ (by simp)
  have hw₁a₂ := hdisj w₁ (by simp) a₂ (by simp)
  have hw₁b₂ := hdisj w₁ (by simp) b₂ (by simp)
  have hex_nonadj : ∃ u₂ w₂ : V, u₂ ≠ w₂ ∧ G.Adj v₂ u₂ ∧ G.Adj v₂ w₂ ∧ G.Adj u₂ w₂ ∧
      G.degree u₂ = 3 ∧ G.degree w₂ = 3 ∧ G.neighborFinset v₂ = {u₂, w₂} ∧
      ¬ G.Adj u₁ u₂ ∧ u₂ ≠ u₁ ∧ u₂ ≠ w₁ ∧ w₂ ≠ u₁ ∧ w₂ ≠ w₁ := by
    by_cases h1 : G.Adj u₁ a₂
    · by_cases h2 : G.Adj u₁ b₂
      · exfalso
        have hv₁a₂ : v₁ ≠ a₂ := fun h ↦ by rw [h] at hv₁2; omega
        have hv₁b₂ : v₁ ≠ b₂ := fun h ↦ by rw [h] at hv₁2; omega
        have h4 : #({v₁, w₁, a₂, b₂} : Finset V) ≤ #(G.neighborFinset u₁) :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨(G.mem_neighborFinset u₁ v₁).mpr hvu₁.symm, Finset.insert_subset_iff.mpr
              ⟨(G.mem_neighborFinset u₁ w₁).mpr hadj₁, Finset.insert_subset_iff.mpr
                ⟨(G.mem_neighborFinset u₁ a₂).mpr h1,
                  Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u₁ b₂).mpr h2)⟩⟩⟩)
        rw [Finset.card_insert_of_notMem (by simp [hvw₁.ne, hv₁a₂, hv₁b₂]),
          Finset.card_insert_of_notMem (by simp [hw₁a₂, hw₁b₂]), Finset.card_pair ha₂b₂,
          G.card_neighborFinset_eq_degree, hu₁3] at h4; omega
      · exact ⟨b₂, a₂, ha₂b₂.symm, hvb₂, hva₂, hadj₂.symm, hb₂3, ha₂3,
          hv₂_nbr.trans (Finset.pair_comm _ _), h2, hu₁b₂.symm, hw₁b₂.symm,
          hu₁a₂.symm, hw₁a₂.symm⟩
    · exact ⟨a₂, b₂, ha₂b₂, hva₂, hvb₂, hadj₂, ha₂3, hb₂3, hv₂_nbr, h1, hu₁a₂.symm,
        hw₁a₂.symm, hu₁b₂.symm, hw₁b₂.symm⟩
  obtain ⟨u₂, w₂, hu₂w₂, hv₂u₂, hv₂w₂, hu₂w₂_a, hu₂3, hw₂3, hv₂_nbr', hu₁u₂_not,
    hu₂u₁, hu₂w₁, hw₂u₁, hw₂w₁⟩ := hex_nonadj
  have hv₁u₂ : v₁ ≠ u₂ := fun h ↦ by rw [h] at hv₁2; omega
  have hw₁v₂ : w₁ ≠ v₂ := fun h ↦ by rw [h] at hw₁3; omega
  have hv₁u₂_not : ¬ G.Adj v₁ u₂ := fun h ↦ by
    have hm := (G.mem_neighborFinset v₁ u₂).mpr h
    rw [hv₁_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  have hw₁v₂_not : ¬ G.Adj w₁ v₂ := fun h ↦ by
    have hm := (G.mem_neighborFinset v₂ w₁).mpr h.symm
    rw [hv₂_nbr', Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  let D : Finset (Sym2 V) := {s(v₁, w₁), s(u₂, v₂)}
  let A : Finset (Sym2 V) := {s(v₁, u₂), s(w₁, v₂)}
  let G' := switchEdges G D A
  have hDsub : D ⊆ G.edgeFinset := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact G.mem_edgeFinset.mpr hvw₁
    · rw [Finset.mem_singleton.mp he]; exact G.mem_edgeFinset.mpr hv₂u₂.symm
  have hAdisj : Disjoint A G.edgeFinset := Finset.disjoint_left.mpr fun e hA hG ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hv₁u₂_not (G.mem_edgeFinset.mp hG)
    · rw [Finset.mem_singleton.mp hA] at hG; exact hw₁v₂_not (G.mem_edgeFinset.mp hG)
  have hAnoDiag : ∀ e ∈ A, ¬ e.IsDiag := fun e hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Sym2.mk_isDiag_iff.not.mpr hv₁u₂
    · rw [Finset.mem_singleton.mp hA]; exact Sym2.mk_isDiag_iff.not.mpr hw₁v₂
  have hcard : #A = #D := by
    rw [Finset.card_pair (sym2_ne_left hvw₁.ne hv₁₂),
      Finset.card_pair (sym2_ne_left hv₁u₂ hv₁₂)]
  have hv₁u₁' : G'.Adj v₁ u₁ := switchEdges_adj_old hvu₁ fun h ↦ by
    rcases Finset.mem_insert.mp h with h | h
    · exact sym2_ne_right hvu₁.ne' hu₁w₁ h
    · exact sym2_ne_right hu₂u₁.symm (fun h' ↦ by rw [h', hv₂2] at hu₁3; omega)
        (Finset.mem_singleton.mp h)
  have hconn' : G'.Connected := by
    refine switchEdges_connected hconn fun e he ↦ ?_
    have hu₁w₁' : G'.Adj u₁ w₁ := switchEdges_adj_old hadj₁ fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      · exact sym2_ne_left hvu₁.ne' hu₁w₁ h
      · exact sym2_ne_left hu₂u₁.symm (fun h' ↦ by rw [h', hv₂2] at hu₁3; omega)
          (Finset.mem_singleton.mp h)
    have hv₂w₂' : G'.Adj v₂ w₂ := switchEdges_adj_old hv₂w₂ fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      · exact sym2_ne_right (fun h' ↦ by rw [h', hv₁2] at hw₂3; omega) hw₂w₁ h
      · exact sym2_ne_right hu₂w₂.symm hv₂w₂.ne' (Finset.mem_singleton.mp h)
    have hw₂u₂' : G'.Adj w₂ u₂ := switchEdges_adj_old hu₂w₂_a.symm fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      · exact sym2_ne_left (fun h' ↦ by rw [h', hv₁2] at hw₂3; omega) hw₂w₁ h
      · exact sym2_ne_left hu₂w₂.symm hv₂w₂.ne' (Finset.mem_singleton.mp h)
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨v₁, w₁, rfl, hv₁u₁'.reachable.trans hu₁w₁'.reachable⟩
    · rw [Finset.mem_singleton.mp he]
      exact ⟨u₂, v₂, rfl, hw₂u₂'.symm.reachable.trans hv₂w₂'.symm.reachable⟩
  have hdeg_eq : ∀ z : V, G'.degree z = G.degree z :=
    switchEdges_pair_degree_eq hvw₁ hv₂u₂.symm hv₁u₂_not hw₁v₂_not hv₁u₂ hv₁₂ hu₂w₁.symm hw₁v₂
  have hm_eq : G'.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← G'.coe_edgeFinset, ← G.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact card_switchEdges_edgeFinset G hDsub hAdisj hAnoDiag hcard
  have hG'_chem : IsChemicalGraph G' := by
    have hnat := (isChemicalGraph_iff_edgeFinset_nat G).mp hG_chem
    refine (isChemicalGraph_iff_edgeFinset_nat G').mpr
      ⟨hconn', hnat.2.1, ?_, G'.maxDegree_le_of_forall_degree_le 3 fun z ↦ ?_⟩
    · rw [card_switchEdges_edgeFinset G hDsub hAdisj hAnoDiag hcard]; exact hnat.2.2.1
    · rw [hdeg_eq z]; exact degree_le_three_of_isChemical hG_chem z
  have heval_sub := switchEdges_pair_evalGraph_sub hG_chem hvw₁ hv₂u₂.symm hv₁u₂_not hw₁v₂_not
    hv₁u₂ hv₁₂ hu₂w₁.symm hw₁v₂ hconn' f
  rw [hv₁2, hw₁3, hu₂3, hv₂2, TopologicalIndex.coeff_23, TopologicalIndex.coeff_32] at heval_sub
  have heval_eq : f.evalGraph G' = f.evalGraph G := by linarith
  have hmax' : Maximizes f G' := (maximizes_def f G').mpr
    ⟨hG'_chem, fun H hH hmH ↦ (hG_opt H hH (hmH.trans hm_eq)).trans_eq heval_eq.symm⟩
  have hv₁u₂' : G'.Adj v₁ u₂ := switchEdges_adj_new (by simp [A]) hv₁u₂
  have hadj' : G'.Adj u₁ u₂ := adj_neighbors_of_deg_two_three hV6 hmax' hv₁₂
    (by rw [hdeg_eq, hv₁2]) (by rw [hdeg_eq, hv₂2]) hu₂u₁.symm hv₁u₁' hv₁u₂'
    (by rw [hdeg_eq, hu₁3]) (by rw [hdeg_eq, hu₂3])
  rw [switchEdges_adj] at hadj'
  rcases hadj' with ⟨hadj, _⟩ | ⟨hmem, _⟩
  · exact hu₁u₂_not hadj
  · rcases Finset.mem_insert.mp hmem with h | h
    · exact sym2_ne_left (fun h' ↦ by rw [h', hv₁2] at hu₁3; omega) hu₂u₁.symm h
    · exact sym2_ne_left hu₁w₁ (fun h' ↦ by rw [h', hv₂2] at hu₁3; omega)
        (Finset.mem_singleton.mp h)

/-- **Degree-2 elimination switching lemma**: if `0 < f.valV1`, `0 < f.valV6`,
`0 < f.valV7`, and `0 < f.valV8`, then any chemical graph maximizing `f` has at most one vertex of
degree `2`. -/
theorem degreeCount_two_le_one_of_maximizes_of_valV1_valV6_valV7_valV8 {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV1 : 0 < f.valV1) (hV6 : 0 < f.valV6) (hV7 : 0 < f.valV7)
    (hV8 : 0 < f.valV8) {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : Maximizes f G) :
    G.degreeCount 2 ≤ 1 := by
  classical
  by_contra hgt
  have hx22 : (edgeCounts G).x22 = 0 := edgeCounts_x22_eq_zero_of_maximizes hV1 hmax
  have hG_chem := (maximizes_def f G).mp hmax |>.1
  have hconn := hG_chem.connected; have hn7 := hG_chem.seven_le_card
  have hno22 : ∀ {a b : V}, G.Adj a b → G.degree a = 2 → G.degree b ≠ 2 := by
    intro a b hab ha2 hb2
    have hpos : 0 < (edgeCounts G).x22 := by
      rw [edgeCounts_x22, edgeTypeCount_def, Set.ncard_pos]
      exact ⟨s(a, b), G.mem_edgeSet.mpr hab,
        (isEdgeOfDegrees_mk_iff_degree G 2 2 a b).mpr (Or.inl ⟨ha2, hb2⟩)⟩
    omega
  let S2 := Finset.univ.filter fun v : V ↦ G.degree v = 2
  have hS2_card : 1 < #S2 := by rw [← G.degreeCount_def 2]; omega
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ := Finset.one_lt_card_iff.mp hS2_card
  have hv₁2 : G.degree v₁ = 2 := (Finset.mem_filter.mp hv₁).2
  have hv₂2 : G.degree v₂ = 2 := (Finset.mem_filter.mp hv₂).2
  have hex_not3 : ∃ v : V, G.degree v = 2 ∧ ∃ w ∈ G.neighborFinset v, G.degree w ≠ 3 := by
    by_contra! hall
    exact not_two_deg2_nbrs3 hV6 hmax hv₁₂ hv₁2 (hall v₁ hv₁2) hv₂2 (hall v₂ hv₂2)
  obtain ⟨v, hv2, w, hw_nbr_v, hw_ne3⟩ := hex_not3
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw_nbr_v
  have hw1 : G.degree w = 1 := by
    rcases hG_chem.degree_eq_one_or_two_or_three w with h1 | h2 | h3
    · exact h1
    · exact absurd h2 (hno22 hvw hv2)
    · exact absurd h3 hw_ne3
  have hw_nbr : G.neighborFinset w = {v} := neighborFinset_eq_singleton_deg_one hvw hw1
  obtain ⟨z, hvz, hzw, hv_nbr⟩ := exists_other_neighbor_of_deg_two hvw.symm hv2
  have hz3 : G.degree z = 3 := by
    rcases hG_chem.degree_eq_one_or_two_or_three z with hz1 | hz2 | hz3
    · exfalso
      have hz_nbr := neighborFinset_eq_singleton_deg_one hvz hz1
      refine card_lt_absurd_of_closed_four hconn hn7 v w z z fun a ha b hab ↦ ?_
      have hb := (G.mem_neighborFinset a b).mpr hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [hv_nbr, hw_nbr, hz_nbr, Finset.mem_insert, Finset.mem_singleton] at hb <;> tauto
    · exact absurd hz2 (hno22 hvz hv2)
    · exact hz3
  obtain ⟨u, huS2, huv⟩ := Finset.exists_mem_ne hS2_card v
  have hu2 : G.degree u = 2 := (Finset.mem_filter.mp huS2).2
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree, hu2]; omega : 0 < #(G.neighborFinset u))
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp ha_mem
  obtain ⟨b, hub, hba, hu_nbr⟩ := exists_other_neighbor_of_deg_two hua.symm hu2
  have hswitch_u : ∀ p₁ p₂ : V, p₁ ≠ p₂ → G.Adj u p₁ → G.Adj u p₂ →
      G.neighborFinset u = {p₁, p₂} → G.degree p₂ = 3 → False := by
    intro p₁ p₂ hp₁₂ hup₁ hup₂ hu_nbr' hp₂3
    have huw_not : ¬ G.Adj u w := fun h ↦ by
      have hm := (G.mem_neighborFinset w u).mpr h.symm
      rw [hw_nbr, Finset.mem_singleton] at hm; exact huv hm
    have huw_ne : u ≠ w := fun h ↦ by rw [h, hw1] at hu2; omega
    have huv_not : ¬ G.Adj u v := fun h ↦ by
      have hm := (G.mem_neighborFinset v u).mpr h.symm
      rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact absurd hu2 (by omega)
    have hp₁v : p₁ ≠ v := fun h ↦ huv_not (h ▸ hup₁)
    have hp₂v : p₂ ≠ v := fun h ↦ huv_not (h ▸ hup₂)
    have hp₁w : p₁ ≠ w := fun h ↦ huw_not (h ▸ hup₁)
    have hp₂w : p₂ ≠ w := fun h ↦ huw_not (h ▸ hup₂)
    have hzu_ne : z ≠ u := fun h ↦ by rw [h, hu2] at hz3; omega
    have hconn' : (switchEdges G {s(v, w)} {s(u, w)}).Connected := by
      refine switchEdges_connected hconn fun e he ↦ ?_
      rw [Finset.mem_singleton] at he; subst he
      obtain ⟨q, hq⟩ := hconn.exists_isPath v u
      have hwq : w ∉ q.support := not_mem_isPath_of_deg_one hq hw1 hvw.ne' huw_ne.symm
      have hvu_reach := reachable_of_walk_notMem (G' := switchEdges G {s(v, w)} {s(u, w)})
        (fun x y hxy hxw hyw ↦ (switchEdges_adj_old hxy fun h ↦
          not_mem_pair_of_ne hxw.symm hyw.symm
            ((Finset.mem_singleton.mp h).symm ▸ Sym2.mem_mk_right v w)).reachable) q hwq
      have huw' : (switchEdges G {s(v, w)} {s(u, w)}).Adj u w :=
        switchEdges_adj_new (Finset.mem_singleton_self _) huw_ne
      exact ⟨v, w, rfl, hvu_reach.trans huw'.reachable⟩
    let S : Finset (Sym2 V) := {s(v, w), s(v, z), s(u, p₁), s(u, p₂)}
    have hSsubG : S ⊆ G.edgeFinset := fun e he ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
    have hNv : ∀ c ∈ G.neighborFinset v, s(v, c) ∈ S := fun c hc ↦ by
      rw [hv_nbr, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [S]
    have hNu : ∀ c ∈ G.neighborFinset u, s(u, c) ∈ S := fun c hc ↦ by
      rw [hu_nbr', Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [S]
    refine contradiction_of_switchEdges_move hmax hvw huw_not huv.symm huw_ne (by omega)
      hconn' S (by simp [S]) hSsubG hNv hNu ?_
    have hSD : (S \ {s(v, w)}) ∪ {s(u, w)} = {s(v, z), s(u, p₁), s(u, p₂), s(u, w)} :=
      sdiff_four_fst (sym2_ne_right hvz.ne' hzw) (sym2_ne_left huv huw_ne)
        (sym2_ne_left huv huw_ne)
    rw [hSD,
      sum_four_edges _ _ _ _ (sym2_ne_left huv.symm hp₁v.symm) (sym2_ne_left huv.symm hp₂v.symm)
        (sym2_ne_left huv.symm hvw.ne) (sym2_ne_right hup₁.ne' hp₁₂)
        (sym2_ne_right hup₁.ne' hp₁w) (sym2_ne_right hup₂.ne' hp₂w),
      sum_four_edges _ _ _ _ (sym2_ne_right hvw.ne' hzw.symm) (sym2_ne_left huv.symm hp₁v.symm)
        (sym2_ne_left huv.symm hp₂v.symm) (sym2_ne_left huv.symm hp₁v.symm)
        (sym2_ne_left huv.symm hp₂v.symm) (sym2_ne_right hup₁.ne' hp₁₂)]
    simp only [sym2_lift_moveDeg, sym2_lift_coeff_mk, moveDeg_left, moveDeg_right huv.symm,
      moveDeg_ne hvz.ne' hzu_ne, moveDeg_ne hp₁v hup₁.ne', moveDeg_ne hp₂v hup₂.ne',
      moveDeg_ne hvw.ne' huw_ne.symm, hv2, hu2, hw1, hz3, hp₂3, Nat.reduceSub, Nat.reduceAdd]
    rcases hG_chem.degree_eq_one_or_two_or_three p₁ with hp₁1 | hp₁2_eq | hp₁3
    · simp only [hp₁1, TopologicalIndex.coeff_13, TopologicalIndex.coeff_21,
        TopologicalIndex.coeff_23, TopologicalIndex.coeff_31, TopologicalIndex.coeff_33]
      rw [TopologicalIndex.valV8_def] at hV8; linarith
    · exact absurd hp₁2_eq (hno22 hup₁ hu2)
    · simp only [hp₁3, TopologicalIndex.coeff_13, TopologicalIndex.coeff_21,
        TopologicalIndex.coeff_23, TopologicalIndex.coeff_31, TopologicalIndex.coeff_33]
      rw [TopologicalIndex.valV7_def] at hV7; rw [TopologicalIndex.valV8_def] at hV8; linarith
  rcases hG_chem.degree_eq_one_or_two_or_three a with ha1 | ha2 | ha3
  · rcases hG_chem.degree_eq_one_or_two_or_three b with hb1 | hb2 | hb3
    · have ha_nbr := neighborFinset_eq_singleton_deg_one hua ha1
      have hb_nbr := neighborFinset_eq_singleton_deg_one hub hb1
      refine card_lt_absurd_of_closed_four hconn hn7 u a b b fun x hx y hxy ↦ ?_
      have hy := (G.mem_neighborFinset x y).mpr hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [hu_nbr, ha_nbr, hb_nbr, Finset.mem_insert, Finset.mem_singleton] at hy <;>
        tauto
    · exact absurd hb2 (hno22 hub hu2)
    · exact hswitch_u a b hba.symm hua hub hu_nbr hb3
  · exact absurd ha2 (hno22 hua hu2)
  · exact hswitch_u b a hba hub hua (hu_nbr.trans (Finset.pair_comm _ _)) ha3

end Papers.arxiv_2501_02246
