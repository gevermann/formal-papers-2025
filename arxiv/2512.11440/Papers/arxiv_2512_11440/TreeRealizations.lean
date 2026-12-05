module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.Star

import Papers.arxiv_2512_11440.Trees
import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Trees Realizing $S_{\Delta + 2}$: Lower Bound, Refutation, and Sharp Repair (`arXiv:2512.11440v1`)

Lean 4 formalization of the characterization and realization of trees whose restrained coalition
graph is the star graph $S_{\Delta + 2}$ in Section 3 of
Andrey A. Dobrynin, Aleksey N. Glebov, and H. Golmohammadi,
*On restrained coalitions in graphs: bounds and exact values* (`arXiv:2512.11440v1`).

## Main declarations

- **Necessary order lower bound**:
  `Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree`,
  `Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree_rc`.
- **Counterexamples at $(n, \Delta) = (13, 4)$**:
  `Papers.arxiv_2512_11440.exists_isTree_card_13_maxDegree_4`,
  `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rcg_star_6`,
  `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rc_eq_6`,
  `Papers.arxiv_2512_11440.not_tree1_literal`.
- **Sharp repaired realization family**:
  `Papers.arxiv_2512_11440.coalitionStarTreeParent`,
  `Papers.arxiv_2512_11440.coalitionStarTree`,
  `Papers.arxiv_2512_11440.isTree_coalitionStarTree`,
  `Papers.arxiv_2512_11440.maxDegree_coalitionStarTree`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_coalitionStarTree`,
  `Papers.arxiv_2512_11440.exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph`.

## Source correspondence

Corresponds to Section 3 (`\label{Tree1}`, lines 353–364) of
`Restrained_coalition.tex` (`arXiv:2512.11440v1`):
- Necessary lower bound $4\Delta(T) + 1 \le |V|$ and $(13, 4)$ refutation:
  `Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree`,
  `Papers.arxiv_2512_11440.exists_isTree_card_13_maxDegree_4`,
  `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rcg_star_6`,
  `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rc_eq_6`,
  `Papers.arxiv_2512_11440.not_tree1_literal`.
- Sharp existence under $4\Delta + 1 \le n$ (`\label{Tree1}` repaired):
  `Papers.arxiv_2512_11440.coalitionStarTree`,
  `Papers.arxiv_2512_11440.exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph`.

## Formalization notes

- Proposition `\label{Tree1}` (`arXiv:2512.11440v1`, lines 353–356) states that for every $n \ge 13$
  and every $\Delta \ge 3$, there exists a tree $T$ of order $n$ with $\Delta(T) = \Delta$ whose
  restrained coalition graph is $S_{\Delta + 2}$. However, any finite tree $T$ with
  $\Delta(T) \ge 3$ admitting an RD-partition of size $\Delta(T) + 2$ satisfies
  $|V(T)| \ge 4\Delta(T) + 1$
  (`Papers.arxiv_2512_11440.four_mul_maxDegree_add_one_le_card_of_isTree`). At $n = 13$ and
  $\Delta = 4$, `Papers.arxiv_2512_11440.exists_isTree_card_13_maxDegree_4` verifies the domain
  is nonempty while `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rcg_star_6`,
  `Papers.arxiv_2512_11440.not_exists_isTree_card_13_maxDegree_4_rc_eq_6`, and
  `Papers.arxiv_2512_11440.not_tree1_literal` prove impossibility.
  The sharp condition $n \ge 4\Delta + 1$ is proved via
  `Papers.arxiv_2512_11440.coalitionStarTree` in
  `Papers.arxiv_2512_11440.exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph`.
  See also `## Formalization Notes` in `Papers/arxiv_2512_11440/README.md`.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

/-! ### 1. Necessary Order Lower Bound and $(13, 4)$ Refutation -/

section Tree1LowerBoundAndRefutation

private lemma branchComp_card_ne_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {π : Finpartition (Finset.univ : Finset V)} {P_w Q₀ : Finset V} {S : Finset (Finset V)}
    (hPw_deg : ∀ v : V, T.degree v = 1 → v ∈ P_w)
    (hQ₀p : Q₀ ∈ π.parts) (hS_sub : S ⊆ (π.parts.erase P_w).erase Q₀)
    (hcoal_all : ∀ Q ∈ π.parts.erase P_w, T.IsRDCoalition (P_w : Set V) (Q : Set V))
    {z y u_y w_y : V} (hzPw : z ∉ P_w) (hzQ₀ : z ∈ Q₀)
    (hyS : π.part y ∈ S) (hyPw : y ∉ P_w) (hu_y_Pw : u_y ∉ P_w)
    (hadj_yu : T.Adj y u_y) (hu_y_y : u_y ≠ y) (hw_y_Pw : w_y ∈ P_w)
    (hScard_ge : 3 ≤ S.card) {Vy : Finset V}
    (hclosed : ∀ v ∈ Vy, ∀ w : V, T.Adj v w → w ≠ z → w ∈ Vy)
    (huniq_z : ∀ v ∈ Vy, T.Adj z v → v = y)
    (hy_mem : y ∈ Vy) (hu_y_V : u_y ∈ Vy)
    (hVeq3 : Vy = {y, u_y, w_y}) : False := by
  have hu_y_deg2 : 2 ≤ T.degree u_y := by
    have hne1 : T.degree u_y ≠ 1 := fun h ↦ hu_y_Pw (hPw_deg u_y h)
    have hpos : 0 < T.degree u_y := by
      rw [← T.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨y, (T.mem_neighborFinset u_y y).mpr hadj_yu.symm⟩
    omega
  have hu_y_Nsub : T.neighborFinset u_y ⊆ {y, w_y} := fun v hv ↦ by
    have hadj := (T.mem_neighborFinset u_y v).mp hv
    have hvV := hclosed u_y hu_y_V v hadj (fun h ↦ hu_y_y (huniq_z u_y hu_y_V (h ▸ hadj.symm)))
    rw [hVeq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvV
    rcases hvV with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact absurd hadj (T.loopless.irrefl v)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hadj_uw : T.Adj u_y w_y := by
    have hNeq := Finset.eq_of_subset_of_card_le hu_y_Nsub (by
      rw [T.card_neighborFinset_eq_degree]; have := Finset.card_le_two (a := y) (b := w_y); omega)
    rw [← T.mem_neighborFinset u_y w_y, hNeq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hnadj_yw : ¬ T.Adj y w_y := fun hyw ↦ hT.isAcyclic.cliqueFree_three {y, u_y, w_y}
    (is3Clique_triple_iff.mpr ⟨hadj_yu, hyw, hadj_uw⟩)
  have hy_Nsub : T.neighborFinset y ⊆ {z, u_y} := fun v hv ↦ by
    have hadj := (T.mem_neighborFinset y v).mp hv
    by_cases hvz : v = z
    · simp [hvz]
    · have hvV := hclosed y hy_mem v hadj hvz
      rw [hVeq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvV
      rcases hvV with rfl | rfl | rfl
      · exact absurd hadj (T.loopless.irrefl v)
      · simp
      · exact absurd hadj hnadj_yw
  obtain ⟨Q_j, hQ_j⟩ := Finset.card_pos.mp (by
    have hc1 : (S.erase (π.part y)).card = S.card - 1 := Finset.card_erase_of_mem hyS
    have hc2 := Finset.pred_card_le_card_erase (s := S.erase (π.part y)) (a := π.part u_y)
    omega : 0 < ((S.erase (π.part y)).erase (π.part u_y)).card)
  have hQ_j_er1 := Finset.erase_subset _ _ hQ_j
  have hQ_j_er := hS_sub (Finset.erase_subset _ _ hQ_j_er1)
  have hQ_j_erPw := Finset.erase_subset _ _ hQ_j_er
  have hQ_j_parts := Finset.erase_subset _ _ hQ_j_erPw
  have hy_not_Qj : y ∉ (P_w : Set V) ∪ (Q_j : Set V) := by
    rintro (h | h)
    · exact hyPw h
    · exact (Finset.mem_erase.mp hQ_j_er1).1 (π.part_eq_of_mem hQ_j_parts h).symm
  obtain ⟨v, hv, hadj_yv⟩ := (hcoal_all Q_j hQ_j_erPw).isRestrainedDominatingSet_union.1 y hy_not_Qj
  have hv_in := hy_Nsub ((T.mem_neighborFinset y v).mpr hadj_yv)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
  rcases hv_in with rfl | rfl <;> rcases hv with h | h
  · exact hzPw h
  · exact (Finset.mem_erase.mp hQ_j_er).1 (π.eq_of_mem_parts hQ_j_parts hQ₀p h hzQ₀)
  · exact hu_y_Pw h
  · exact (Finset.mem_erase.mp hQ_j).1 (π.part_eq_of_mem hQ_j_parts h).symm

private lemma card_branchComp_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : 3 ≤ T.maxDegree)
    {π : Finpartition (Finset.univ : Finset V)} {P_w Q₀ : Finset V} {S : Finset (Finset V)}
    (hPw : P_w ∈ π.parts) (hPw_deg : ∀ v : V, T.degree v = 1 → v ∈ P_w)
    (hQ₀p : Q₀ ∈ π.parts) (hQ₀er : Q₀ ∈ π.parts.erase P_w)
    (hS_sub : S ⊆ (π.parts.erase P_w).erase Q₀) (hScard : S.card = T.maxDegree)
    (hcoal_all : ∀ Q ∈ π.parts.erase P_w, T.IsRDCoalition (P_w : Set V) (Q : Set V))
    {z : V} (hzPw : z ∉ P_w) (hzQ₀ : z ∈ Q₀)
    (hpart_S : ∀ y ∈ T.neighborFinset z, π.part y ∈ S)
    {y : V} (hy : y ∈ T.neighborFinset z) (Vy : Finset V)
    (hVy : ∀ v : V, v ∈ Vy ↔ ∃ hv : v ≠ z,
      (T.induce ({z}ᶜ : Set V)).connectedComponentMk ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ =
        (T.induce ({z}ᶜ : Set V)).connectedComponentMk
          ⟨y, Set.mem_compl_singleton_iff.mpr
            (T.ne_of_adj ((T.mem_neighborFinset z y).mp hy)).symm⟩) :
    4 ≤ Vy.card := by
  classical
  let H := T.induce ({z}ᶜ : Set V)
  let compMk : ∀ {v : V}, v ≠ z → H.ConnectedComponent := fun {v} hv ↦
    H.connectedComponentMk ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
  have hy_adj : T.Adj z y := (T.mem_neighborFinset z y).mp hy
  have hyz : y ≠ z := hy_adj.ne.symm
  let cy : H.ConnectedComponent := compMk hyz
  have hy_mem : y ∈ Vy := (hVy y).mpr ⟨hyz, rfl⟩
  have hclosed : ∀ v ∈ Vy, ∀ w : V, T.Adj v w → w ≠ z → w ∈ Vy := fun v hv w hadj hwz ↦ by
    obtain ⟨hvz, hmk⟩ := (hVy v).mp hv
    have hadjH : H.Adj ⟨v, Set.mem_compl_singleton_iff.mpr hvz⟩
        ⟨w, Set.mem_compl_singleton_iff.mpr hwz⟩ := hadj
    exact (hVy w).mpr ⟨hwz, (ConnectedComponent.sound (Adj.reachable hadjH)).symm.trans hmk⟩
  have huniq_z : ∀ v ∈ Vy, T.Adj z v → v = y := fun v hv hadj ↦ by
    obtain ⟨_, hmk⟩ := (hVy v).mp hv
    have hmk' : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z) ⟨v, hadj⟩ =
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z) ⟨y, hy_adj⟩ := by
      simpa only [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] using hmk
    exact congrArg Subtype.val
      ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z).injective hmk')
  have hyS : π.part y ∈ S := hpart_S y hy
  have hy_er : π.part y ∈ (π.parts.erase P_w).erase Q₀ := hS_sub hyS
  have hyPw : y ∉ P_w := fun h ↦
    (Finset.mem_erase.mp (Finset.erase_subset _ _ hy_er)).1 (π.part_eq_of_mem hPw h)
  have hyQ₀ : y ∉ Q₀ := fun h ↦ (Finset.mem_erase.mp hy_er).1 (π.part_eq_of_mem hQ₀p h)
  have hge2 : 2 ≤ Vy.card := by
    by_contra hlt
    have hcard1 : Vy.card = 1 := by have := Finset.card_pos.mpr ⟨y, hy_mem⟩; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hVeq : Vy = {y} := (Finset.mem_singleton.mp (ha ▸ hy_mem)) ▸ ha
    have hdeg1 : T.degree y = 1 := by
      rw [degree_eq_one_iff_existsUnique_adj]
      refine ⟨z, hy_adj.symm, fun w hw ↦ ?_⟩
      by_contra hwz
      have hwV := hclosed y hy_mem w hw hwz
      rw [hVeq, Finset.mem_singleton] at hwV
      exact T.ne_of_adj hw hwV.symm
    exact hyPw (hPw_deg y hdeg1)
  let isoCy : T.induce (Vy : Set V) ≃g cy.toSimpleGraph :=
    { toFun := fun v ↦
        let h := (hVy v.1).mp (Finset.mem_coe.mp v.2)
        ⟨⟨v.1, Set.mem_compl_singleton_iff.mpr h.choose⟩, h.choose_spec⟩
      invFun := fun w ↦ ⟨w.1.1, Finset.mem_coe.mpr ((hVy w.1.1).mpr
        ⟨Set.mem_compl_singleton_iff.mp w.1.2, w.2⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hVy_tree : (T.induce (Vy : Set V)).IsTree :=
    isoCy.isTree_iff.mpr ((hT.isAcyclic.induce _).isTree_connectedComponent cy)
  obtain ⟨a_vy, ha_vy, b_vy, hb_vy, hab_vy⟩ := Finset.one_lt_card.mp hge2
  have hVy_nt : Nontrivial (Vy : Set V) :=
    ⟨⟨⟨a_vy, ha_vy⟩, ⟨b_vy, hb_vy⟩, fun h ↦ hab_vy (congrArg Subtype.val h)⟩⟩
  obtain ⟨l₁, l₂, hl12, hl1deg, hl2deg⟩ := hVy_tree.exists_ne_and_degree_eq_one
  obtain ⟨w_y, hw_y_mem, hw_y_ne, hw_y_deg1⟩ : ∃ (w : V) (hw : w ∈ Vy), w ≠ y ∧
      (T.induce (Vy : Set V)).degree ⟨w, Finset.mem_coe.mpr hw⟩ = 1 := by
    by_cases h1 : l₁.1 = y
    · exact ⟨l₂.1, l₂.2, fun h ↦ hl12 (Subtype.ext (h1.trans h.symm)), hl2deg⟩
    · exact ⟨l₁.1, l₁.2, h1, hl1deg⟩
  have hw_y_Tdeg1 : T.degree w_y = 1 := by
    obtain ⟨⟨u, hu⟩, hadju, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hw_y_deg1
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨u, hadju, fun v hv ↦ ?_⟩
    have hvz : v ≠ z := fun h ↦ hw_y_ne (huniq_z w_y hw_y_mem (h ▸ hv.symm))
    exact congrArg Subtype.val (huniq_u ⟨v, hclosed w_y hw_y_mem v hv hvz⟩ hv)
  have hw_y_Pw : w_y ∈ P_w := hPw_deg w_y hw_y_Tdeg1
  obtain ⟨u_y, hu_y_not, hadj_yu⟩ :=
    (hcoal_all Q₀ hQ₀er).isRestrainedDominatingSet_union.2 y (by simp [hyPw, hyQ₀])
  have hu_y_z : u_y ≠ z := fun h ↦ hu_y_not (Or.inr (h ▸ hzQ₀))
  have hu_y_V : u_y ∈ Vy := hclosed y hy_mem u_y hadj_yu hu_y_z
  have hu_y_y : u_y ≠ y := (T.ne_of_adj hadj_yu).symm
  have hu_y_w : u_y ≠ w_y := fun h ↦ hu_y_not (Or.inl (h ▸ hw_y_Pw))
  have hc3 : ({y, u_y, w_y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu_y_y.symm, hw_y_ne.symm]),
      Finset.card_pair hu_y_w]
  have hge3 : 3 ≤ Vy.card := hc3 ▸ Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  by_contra hlt4
  have hVeq3 : Vy = {y, u_y, w_y} := (Finset.eq_of_subset_of_card_le (fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption) (by omega)).symm
  exact branchComp_card_ne_three hT hPw_deg hQ₀p hS_sub hcoal_all hzPw hzQ₀ hyS hyPw
    (fun h ↦ hu_y_not (Or.inl h)) hadj_yu hu_y_y hw_y_Pw (by omega) hclosed huniq_z
    hy_mem hu_y_V hVeq3

/-- **Necessary order lower bound for `S_{Δ + 2}` trees**: any finite tree `T` with
$\Delta(T) \ge 3$ admitting an RD-partition `π` of size $\Delta(T) + 2$ satisfies
$4\Delta(T) + 1 \le |V|$. -/
theorem four_mul_maxDegree_add_one_le_card_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : 3 ≤ T.maxDegree)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsRDPartition π)
    (hcard : π.parts.card = T.maxDegree + 2) :
    4 * T.maxDegree + 1 ≤ Fintype.card V := by
  classical
  have h5 : 5 ≤ π.parts.card := by omega
  have hV5 : 5 ≤ Fintype.card V := h5.trans (π.card_parts_le_card.trans_eq Finset.card_univ)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨P_w, ⟨hPw, hPw_deg⟩, _⟩ :=
    exists_part_forall_degree_eq_one_mem_of_isTree hT hπ (by omega : 3 ≤ π.parts.card)
  have hcoal_all : ∀ Q ∈ π.parts.erase P_w, T.IsRDCoalition (P_w : Set V) (Q : Set V) :=
    fun Q hQ ↦ isRDCoalition_of_mem_degree_eq_one hu₀ hπ hPw (hPw_deg u₀ hu₀)
      (Finset.erase_subset _ _ hQ) (Finset.mem_erase.mp hQ).1
  have hndom := not_isDominatingSet_of_forall_isRDCoalition hPw (by omega) hcoal_all
  rw [isDominatingSet_iff] at hndom; push Not at hndom
  obtain ⟨z, hzPw, hzN⟩ := hndom
  let Q₀ := π.part z; have hQ₀p := π.part_mem.mpr (Finset.mem_univ z)
  have hzQ₀ := π.mem_part (Finset.mem_univ z)
  have hQ₀er : Q₀ ∈ π.parts.erase P_w := Finset.mem_erase.mpr ⟨fun h ↦ hzPw (h ▸ hzQ₀), hQ₀p⟩
  let S := (π.parts.erase P_w).erase Q₀
  have hScard : S.card = T.maxDegree := by
    have := Finset.card_erase_add_one hPw; have := Finset.card_erase_add_one hQ₀er
    dsimp only [S]; omega
  have hinj : ∀ Q ∈ S, ∃ y ∈ T.neighborFinset z, y ∈ Q := fun Q hQ ↦ by
    have hQer := Finset.erase_subset _ _ hQ
    have hzQ : z ∉ Q := fun h ↦
      (Finset.mem_erase.mp hQ).1 (π.eq_of_mem_parts (Finset.erase_subset _ _ hQer) hQ₀p h hzQ₀)
    obtain ⟨y, hy, hadj⟩ := (hcoal_all Q hQer).isRestrainedDominatingSet_union.1 z
      (by simp [hzPw, hzQ])
    exact ⟨y, (T.mem_neighborFinset z y).mpr hadj, hy.resolve_left fun h ↦ hzN y h hadj⟩
  choose f hfN hfQ using hinj
  let g : Finset V → V := fun Q ↦ if hQ : Q ∈ S then f Q hQ else z
  have hg_apply : ∀ {Q : Finset V} (hQ : Q ∈ S), g Q = f Q hQ := fun hQ ↦ by
    dsimp only [g]; split_ifs; rfl
  have hg_inj : Set.InjOn g (S : Set (Finset V)) := fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
    rw [hg_apply (Finset.mem_coe.mp hQ₁), hg_apply (Finset.mem_coe.mp hQ₂)] at heq
    exact π.eq_of_mem_parts (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ₁))
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ₂)) (hfQ Q₁ hQ₁) (heq ▸ hfQ Q₂ hQ₂)
  have himg_sub : S.image g ⊆ T.neighborFinset z := fun y hy ↦ by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hy; rw [hg_apply hQ]; exact hfN Q hQ
  have himg_card : (S.image g).card = S.card := Finset.card_image_of_injOn hg_inj
  have hdegz_le : (T.neighborFinset z).card ≤ T.maxDegree := by
    rw [T.card_neighborFinset_eq_degree]; exact T.degree_le_maxDegree z
  have himg_eq : S.image g = T.neighborFinset z :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hNcard : (T.neighborFinset z).card = T.maxDegree := by rw [← himg_eq, himg_card, hScard]
  have hpart_S : ∀ y ∈ T.neighborFinset z, π.part y ∈ S := fun y hy ↦ by
    rw [← himg_eq, Finset.mem_image] at hy
    obtain ⟨Q, hQ, hgy⟩ := hy; rw [hg_apply hQ] at hgy
    rwa [π.part_eq_of_mem (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ)) (hgy ▸ hfQ Q hQ)]
  let H := T.induce ({z}ᶜ : Set V)
  let Vcomp : V → Finset V := fun y ↦ if hyz : y = z then ∅ else
    Finset.univ.filter fun v : V ↦ ∃ hv : v ≠ z,
      H.connectedComponentMk ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ =
        H.connectedComponentMk ⟨y, Set.mem_compl_singleton_iff.mpr hyz⟩
  have hVcomp_eq : ∀ y (hy : y ∈ T.neighborFinset z) (v : V), v ∈ Vcomp y ↔ ∃ hv : v ≠ z,
      H.connectedComponentMk ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ =
        H.connectedComponentMk ⟨y, Set.mem_compl_singleton_iff.mpr
          (T.ne_of_adj ((T.mem_neighborFinset z y).mp hy)).symm⟩ := fun y hy v ↦ by
    simp [Vcomp, (T.ne_of_adj ((T.mem_neighborFinset z y).mp hy)).symm]
  have hVcomp_disj : (T.neighborFinset z : Set V).PairwiseDisjoint Vcomp := by
    intro y₁ hy₁ y₂ hy₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    obtain ⟨_, hmk₁⟩ := (hVcomp_eq y₁ (Finset.mem_coe.mp hy₁) v).mp hv₁
    obtain ⟨_, hmk₂⟩ := (hVcomp_eq y₂ (Finset.mem_coe.mp hy₂) v).mp hv₂
    have hmk_eq : (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z)
          ⟨y₁, (T.mem_neighborFinset z y₁).mp (Finset.mem_coe.mp hy₁)⟩ =
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z)
          ⟨y₂, (T.mem_neighborFinset z y₂).mp (Finset.mem_coe.mp hy₂)⟩ := by
      simpa only [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] using
        hmk₁.symm.trans hmk₂
    exact hne (congrArg Subtype.val
      ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT z).injective hmk_eq))
  have hVcomp_sub : ∀ y ∈ T.neighborFinset z, Vcomp y ⊆ Finset.univ.erase z := fun y hy v hv ↦
    Finset.mem_erase.mpr ⟨(hVcomp_eq y hy v).mp hv |>.choose, Finset.mem_univ v⟩
  have hsum_le : ∑ y ∈ T.neighborFinset z, (Vcomp y).card ≤ (Finset.univ.erase z).card := by
    rw [← Finset.card_biUnion (fun y₁ hy₁ y₂ hy₂ hne ↦ hVcomp_disj hy₁ hy₂ hne)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hVcomp_sub)
  have hsum_ge : 4 * T.maxDegree ≤ ∑ y ∈ T.neighborFinset z, (Vcomp y).card := by
    calc 4 * T.maxDegree = ∑ _ ∈ T.neighborFinset z, 4 := by
          rw [Finset.sum_const, smul_eq_mul, hNcard, Nat.mul_comm]
      _ ≤ ∑ y ∈ T.neighborFinset z, (Vcomp y).card := Finset.sum_le_sum fun y hy ↦
          card_branchComp_ge_four hT hΔ hPw hPw_deg hQ₀p hQ₀er Finset.Subset.rfl hScard
            hcoal_all hzPw hzQ₀ hpart_S hy (Vcomp y) (hVcomp_eq y hy)
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hsum_le; omega

/-- Lower bound corollary in terms of `T.restrainedCoalitionNumber`. -/
theorem four_mul_maxDegree_add_one_le_card_of_isTree_rc {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : 3 ≤ T.maxDegree)
    (hrc : T.restrainedCoalitionNumber = T.maxDegree + 2) :
    4 * T.maxDegree + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨π, hπ, hcard⟩ := T.exists_isRDPartition_card_eq_restrainedCoalitionNumber
  exact four_mul_maxDegree_add_one_le_card_of_isTree hT hΔ hπ (hcard.trans hrc)

/-- At $n = 13$ and $\Delta = 4$, no tree on `Fin 13` with $\Delta(T) = 4$ admits an RD-partition
whose restrained coalition graph is isomorphic to $S_6$. -/
theorem not_exists_isTree_card_13_maxDegree_4_rcg_star_6 :
    ∀ (T : SimpleGraph (Fin 13)) [DecidableRel T.Adj]
        (π : Finpartition (Finset.univ : Finset (Fin 13))),
      T.IsTree → T.maxDegree = 4 → T.IsRDPartition π →
        ¬ Nonempty (T.restrainedCoalitionGraph π ≃g starGraph (0 : Fin 6)) := by
  intro T _ π hT hΔ hπ ⟨e⟩
  have hcard : π.parts.card = T.maxDegree + 2 := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_coe, Fintype.card_fin] at h
    omega
  have hle := four_mul_maxDegree_add_one_le_card_of_isTree hT (by omega) hπ hcard
  rw [Fintype.card_fin] at hle
  omega

/-- At $n = 13$ and $\Delta = 4$, no tree on `Fin 13` with $\Delta(T) = 4$ has $RC(T) = 6$. -/
theorem not_exists_isTree_card_13_maxDegree_4_rc_eq_6 :
    ∀ (T : SimpleGraph (Fin 13)) [DecidableRel T.Adj],
      T.IsTree → T.maxDegree = 4 → T.restrainedCoalitionNumber ≠ 6 := by
  intro T _ hT hΔ hrc
  have hle := four_mul_maxDegree_add_one_le_card_of_isTree_rc hT (by omega) (by omega)
  rw [Fintype.card_fin] at hle
  omega

/-- Direct refutation of the literal universal statement of Proposition `\label{Tree1}`
(`arXiv:2512.11440v1`, lines 353–356): it is false that for all `n ≥ 13` and `Δ ≥ 3`,
there exists a finite tree `T` on `Fin n` with `T.maxDegree = Δ` admitting an RD-partition whose
restrained coalition graph is isomorphic to `starGraph (0 : Fin (Δ + 2))`. -/
theorem not_tree1_literal :
    ¬ ∀ (n Δ : ℕ), 13 ≤ n → 3 ≤ Δ →
      ∃ (T : SimpleGraph (Fin n)) (π : Finpartition (Finset.univ : Finset (Fin n))),
        T.IsTree ∧ (∀ [DecidableRel T.Adj], T.maxDegree = Δ) ∧
          T.IsRDPartition π ∧
            Nonempty (T.restrainedCoalitionGraph π ≃g starGraph (0 : Fin (Δ + 2))) := by
  intro h
  classical
  obtain ⟨T, π, hT, hΔ, hπ, he⟩ := h 13 4 (by omega) (by omega)
  exact not_exists_isTree_card_13_maxDegree_4_rcg_star_6 T π hT hΔ hπ he

private def starFourPathParent (x : ℕ) : ℕ :=
  if x ≤ 4 then 0 else x - 1

private def starFourPathTree : SimpleGraph (Fin 13) where
  Adj x y := (0 < x.val ∧ starFourPathParent x.val = y.val) ∨
    (0 < y.val ∧ starFourPathParent y.val = x.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    have hlt : ∀ {a : ℕ}, 0 < a → starFourPathParent a < a := fun {a} ha ↦ by
      unfold starFourPathParent; split_ifs <;> omega
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> have := hlt hx <;> omega⟩

/-- Concrete witness showing that finite trees on `13` vertices with maximum degree `4` exist. -/
theorem exists_isTree_card_13_maxDegree_4 :
    ∃ T : SimpleGraph (Fin 13), T.IsTree ∧ ∀ [DecidableRel T.Adj], T.maxDegree = 4 := by
  refine ⟨starFourPathTree, isTree_of_parent_lt (by omega) starFourPathParent
    (fun x hx ↦ by unfold starFourPathParent; split_ifs <;> omega) (fun _ _ ↦ Iff.rfl),
    fun {inst} ↦ ?_⟩
  have hadj0 : ∀ w : Fin 13, starFourPathTree.Adj 0 w ↔ w.val ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro w
    change (0 < 0 ∧ _) ∨ (0 < w.val ∧ starFourPathParent w.val = 0) ↔ _
    simp only [lt_self_iff_false, false_and, false_or, Finset.mem_insert, Finset.mem_singleton]
    unfold starFourPathParent
    split_ifs <;> omega
  have hdeg0 : starFourPathTree.degree 0 = 4 := by
    let S : Finset (Fin 13) := {1, 2, 3, 4}
    have hN : starFourPathTree.neighborFinset 0 = S := by
      ext w
      rw [mem_neighborFinset, hadj0 w]
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      rfl
    rw [← card_neighborFinset_eq_degree, hN]
    norm_num [S]
  refine le_antisymm ?_ (hdeg0 ▸ starFourPathTree.degree_le_maxDegree 0)
  refine maxDegree_le_of_forall_degree_le _ 4 fun x ↦ ?_
  by_cases hx0 : x.val = 0
  · exact (Fin.ext hx0 : x = 0) ▸ hdeg0.le
  · suffices h3 : starFourPathTree.degree x ≤ 3 by omega
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Fin.val_injective]
    refine (Finset.card_le_card (show (starFourPathTree.neighborFinset x).image Fin.val ⊆
        ({starFourPathParent x.val, x.val + 1, x.val + 2} : Finset ℕ) from fun a ha ↦ ?_)).trans
        Finset.card_le_three
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_neighborFinset] at hw
    rcases hw with ⟨_, hp⟩ | ⟨_, hp⟩
    · simp [hp]
    · unfold starFourPathParent at hp; split_ifs at hp <;> simp <;> omega

end Tree1LowerBoundAndRefutation

/-! ### 2. Sharp `coalitionStarTree` Family (`4 * Δ + 1 ≤ n`) -/

section Tree1SharpRepair

/-- Parent-index map defining the sharp `coalitionStarTree` family. -/
@[expose]
def coalitionStarTreeParent (Δ x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x ≤ 4 * Δ then
    if (x - 1) % 4 = 0 then 0
    else if (x - 1) % 4 = 2 then x - 2
    else x - 1
  else if x = 4 * Δ + 1 then if Δ = 0 then 0 else 2
  else x - 1

private lemma coalitionStarTreeParent_lt (Δ : ℕ) {x : ℕ} (hx : 0 < x) :
    coalitionStarTreeParent Δ x < x := by unfold coalitionStarTreeParent; split_ifs <;> omega

private lemma coalitionStarTreeParent_y {Δ x : ℕ} (hx0 : 0 < x) (hx : x ≤ 4 * Δ)
    (hm : (x - 1) % 4 = 0) : coalitionStarTreeParent Δ x = 0 := by
  unfold coalitionStarTreeParent; simp [show x ≠ 0 by omega, hx, hm]

private lemma coalitionStarTreeParent_u {Δ x : ℕ} (hx0 : 0 < x) (hx : x ≤ 4 * Δ)
    (hm : (x - 1) % 4 = 2) : coalitionStarTreeParent Δ x = x - 2 := by
  unfold coalitionStarTreeParent; simp [show x ≠ 0 by omega, hx, hm]

private lemma coalitionStarTreeParent_vw {Δ x : ℕ} (hx0 : 0 < x) (hx : x ≤ 4 * Δ)
    (hm : (x - 1) % 4 = 1 ∨ (x - 1) % 4 = 3) : coalitionStarTreeParent Δ x = x - 1 := by
  unfold coalitionStarTreeParent; rcases hm with h | h <;> simp [show x ≠ 0 by omega, hx, h]

/-- Explicit tree `coalitionStarTree Δ m` on `4 * Δ + 1 + m` vertices realizing $S_{\Delta + 2}$
whenever $\Delta \ge 3$. -/
@[expose]
def coalitionStarTree (Δ m : ℕ) : SimpleGraph (Fin (4 * Δ + 1 + m)) where
  Adj x y := (0 < x.val ∧ coalitionStarTreeParent Δ x.val = y.val) ∨
    (0 < y.val ∧ coalitionStarTreeParent Δ y.val = x.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> have hlt := coalitionStarTreeParent_lt Δ hx <;> omega⟩

/-- Decidable adjacency for `coalitionStarTree`. -/
instance instDecidableRelCoalitionStarTreeAdj (Δ m : ℕ) :
    DecidableRel (coalitionStarTree Δ m).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((0 < x.val ∧ coalitionStarTreeParent Δ x.val = y.val) ∨
      (0 < y.val ∧ coalitionStarTreeParent Δ y.val = x.val)))

/-- `coalitionStarTree Δ m` is a tree for all `Δ m : ℕ`. -/
theorem isTree_coalitionStarTree (Δ m : ℕ) : (coalitionStarTree Δ m).IsTree :=
  isTree_of_parent_lt (by omega) (coalitionStarTreeParent Δ)
    (fun _ hx ↦ coalitionStarTreeParent_lt Δ hx) (fun _ _ ↦ Iff.rfl)

private lemma coalitionStarTree_adj_zero {Δ m : ℕ} (hΔ : 3 ≤ Δ) (w : Fin (4 * Δ + 1 + m)) :
    (coalitionStarTree Δ m).Adj ⟨0, by omega⟩ w ↔ ∃ i : Fin Δ, 1 + 4 * i.val = w.val := by
  change (0 < 0 ∧ _) ∨ (0 < w.val ∧ coalitionStarTreeParent Δ w.val = 0) ↔ _
  simp only [lt_self_iff_false, false_and, false_or]
  refine ⟨fun ⟨hw0, hp⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
    ⟨by omega, coalitionStarTreeParent_y (by omega) (by omega) (by omega)⟩⟩
  unfold coalitionStarTreeParent at hp; split_ifs at hp <;> try omega
  refine ⟨⟨(w.val - 1) / 4, by omega⟩, ?_⟩
  dsimp only; have := Nat.div_add_mod (w.val - 1) 4; omega

/-- When `3 ≤ Δ`, the maximum degree of `coalitionStarTree Δ m` equals `Δ`. -/
theorem maxDegree_coalitionStarTree {Δ : ℕ} (hΔ : 3 ≤ Δ) (m : ℕ) :
    (coalitionStarTree Δ m).maxDegree = Δ := by
  have hdeg0 : (coalitionStarTree Δ m).degree ⟨0, by omega⟩ = Δ := by
    let f : Fin Δ → Fin (4 * Δ + 1 + m) := fun i ↦ ⟨1 + 4 * i.val, by omega⟩
    have hf_inj : Function.Injective f := fun i j h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hN : (coalitionStarTree Δ m).neighborFinset ⟨0, by omega⟩ = Finset.univ.image f := by
      ext w
      rw [mem_neighborFinset, coalitionStarTree_adj_zero hΔ w, Finset.mem_image]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, Fin.ext hi⟩,
        fun ⟨i, _, hi⟩ ↦ ⟨i, congrArg Fin.val hi⟩⟩
    rw [← card_neighborFinset_eq_degree, hN, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
  refine le_antisymm ?_
    (le_trans (le_of_eq hdeg0.symm) ((coalitionStarTree Δ m).degree_le_maxDegree ⟨0, by omega⟩))
  refine maxDegree_le_of_forall_degree_le _ Δ fun x ↦ ?_
  by_cases hx0 : x.val = 0
  · have hx0' : x = ⟨0, by clear hx0; omega⟩ := Fin.ext hx0
    rw [hx0']; exact hdeg0.le
  · suffices h3 : (coalitionStarTree Δ m).degree x ≤ 3 by omega
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Fin.val_injective]
    by_cases hx2 : x.val = 2
    · refine (Finset.card_le_card (show ((coalitionStarTree Δ m).neighborFinset x).image Fin.val ⊆
        ({1, 4 * Δ + 1} : Finset ℕ) from fun a ha ↦ ?_)).trans
        (Finset.card_le_two.trans (by omega))
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      rw [mem_neighborFinset] at hw
      rcases hw with ⟨_, hp⟩ | ⟨hw0, hp⟩
      · have hp2 : coalitionStarTreeParent Δ 2 = w.val := by rwa [hx2] at hp
        rw [coalitionStarTreeParent_vw (by omega) (by omega) (Or.inl (by omega))] at hp2
        simp [← hp2]
      · unfold coalitionStarTreeParent at hp
        split_ifs at hp with h0 h1 h2 h3 h4 h5 <;> simp <;> omega
    · refine (Finset.card_le_card (show ((coalitionStarTree Δ m).neighborFinset x).image Fin.val ⊆
        ({coalitionStarTreeParent Δ x.val, x.val + 1, x.val + 2} : Finset ℕ) from
        fun a ha ↦ ?_)).trans Finset.card_le_three
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      rw [mem_neighborFinset] at hw
      rcases hw with ⟨_, hp⟩ | ⟨hw0, hp⟩
      · simp [hp]
      · unfold coalitionStarTreeParent at hp
        split_ifs at hp with h0 h1 h2 h3 h4 h5 <;> simp <;> omega

private lemma coalitionStarPartition_not_rd {Δ m : ℕ} (hΔ : 3 ≤ Δ)
    (Pw Q0 : Finset (Fin (4 * Δ + 1 + m))) (Q : Fin Δ → Finset (Fin (4 * Δ + 1 + m)))
    (hPw_iff : ∀ x, x ∈ Pw ↔
      0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3))
    (hQ0_iff : ∀ x, x ∈ Q0 ↔ x.val = 0)
    (hQ_iff : ∀ i x, x ∈ Q i ↔ x.val = 1 + 4 * i.val ∨ x.val = 3 + 4 * i.val) :
    ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Pw : Set _) ∧
      ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Q0 : Set _) ∧
      ∀ i : Fin Δ, ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Q i : Set _) := by
  let T := coalitionStarTree Δ m
  have hleaf_adj : ∀ (j : Fin Δ) (w : Fin (4 * Δ + 1 + m)),
      T.Adj ⟨4 + 4 * j.val, by omega⟩ w → w = ⟨3 + 4 * j.val, by omega⟩ := fun j w hw ↦ by
    rcases hw with ⟨_, hp⟩ | ⟨hw0, hp⟩
    · have hp' : coalitionStarTreeParent Δ (4 + 4 * j.val) = w.val := hp
      rw [coalitionStarTreeParent_vw (by omega) (by omega) (Or.inr (by omega))] at hp'
      exact Fin.ext (by dsimp only; omega)
    · have hp' : coalitionStarTreeParent Δ w.val = 4 + 4 * j.val := hp
      have hdm := Nat.div_add_mod (w.val - 1) 4
      unfold coalitionStarTreeParent at hp'; split_ifs at hp' <;> omega
  refine ⟨fun hrd ↦ ?_, fun hrd ↦ ?_, fun i hrd ↦ ?_⟩
  · obtain ⟨w, hw, hadj⟩ := hrd.1 ⟨0, by omega⟩ fun h ↦ by
      have := ((hPw_iff _).mp h).1; dsimp only at this; omega
    obtain ⟨i, _⟩ := (coalitionStarTree_adj_zero hΔ w).mp hadj
    have := (hPw_iff w).mp hw; omega
  · obtain ⟨w, hw, hadj⟩ := hrd.1 ⟨4, by omega⟩ fun h ↦ by
      have := (hQ0_iff _).mp h; dsimp only at this; omega
    have hwQ := (hQ0_iff _).mp ((hleaf_adj ⟨0, by omega⟩ w hadj) ▸ hw); dsimp only at hwQ; omega
  · let j : Fin Δ := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : j.val ≠ i.val := by dsimp [j]; split_ifs <;> dsimp only <;> omega
    obtain ⟨w, hw, hadj⟩ := hrd.1 ⟨4 + 4 * j.val, by omega⟩ fun h ↦ by
      have := (hQ_iff i _).mp h; dsimp only at this; omega
    have hwQ := (hQ_iff i _).mp ((hleaf_adj j w hadj) ▸ hw); dsimp only at hwQ; omega

private lemma coalitionStarPartition_res_branch {Δ m : ℕ}
    (Pw S : Finset (Fin (4 * Δ + 1 + m)))
    (hPw_iff : ∀ x, x ∈ Pw ↔
      0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3))
    (hS_disj : ∀ {a : ℕ} (ha : a < 4 * Δ + 1 + m) (x : Fin (4 * Δ + 1 + m)),
      x ∉ S → 0 < x.val → x.val ≤ 4 * Δ →
      ((x.val - 1) % 4 = 0 ∧ a = x.val + 2 ∨ (x.val - 1) % 4 = 2 ∧ a = x.val - 2) →
      (⟨a, ha⟩ : Fin (4 * Δ + 1 + m)) ∉ S)
    {x : Fin (4 * Δ + 1 + m)} (hx : x ∉ (Pw : Set _) ∪ (S : Set _)) (hx0 : 0 < x.val) :
    ∃ u, u ∉ (Pw : Set _) ∪ (S : Set _) ∧ (coalitionStarTree Δ m).Adj x u := by
  have hxPw : x ∉ Pw := fun h ↦ hx (Or.inl h); have hxS : x ∉ S := fun h ↦ hx (Or.inr h)
  have hx_b : 0 < x.val ∧ x.val ≤ 4 * Δ ∧ ((x.val - 1) % 4 = 0 ∨ (x.val - 1) % 4 = 2) := by
    rw [hPw_iff] at hxPw; omega
  have hdm := Nat.div_add_mod (x.val - 1) 4
  rcases hx_b.2.2 with h0 | h2
  · refine ⟨⟨x.val + 2, by omega⟩, fun h ↦ ?_, Or.inr ⟨by dsimp only; omega, ?_⟩⟩
    · rcases h with h | h
      · have := (hPw_iff _).mp h; dsimp only at this; omega
      · exact hS_disj (by omega) x hxS hx_b.1 hx_b.2.1 (Or.inl ⟨h0, rfl⟩) h
    · change coalitionStarTreeParent Δ (x.val + 2) = x.val
      exact coalitionStarTreeParent_u (by omega) (by omega) (by omega)
  · refine ⟨⟨x.val - 2, by omega⟩, fun h ↦ ?_,
      Or.inl ⟨hx_b.1, coalitionStarTreeParent_u hx_b.1 hx_b.2.1 h2⟩⟩
    rcases h with h | h
    · have := (hPw_iff _).mp h; dsimp only at this; omega
    · exact hS_disj (by omega) x hxS hx_b.1 hx_b.2.1 (Or.inr ⟨h2, rfl⟩) h

private lemma coalitionStarPartition_isRDCoalition_zero {Δ m : ℕ}
    (Pw Q0 : Finset (Fin (4 * Δ + 1 + m)))
    (hPw_iff : ∀ x, x ∈ Pw ↔
      0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3))
    (hQ0_iff : ∀ x, x ∈ Q0 ↔ x.val = 0)
    (hPw_notRD : ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Pw : Set _))
    (hQ0_notRD : ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Q0 : Set _)) :
    (coalitionStarTree Δ m).IsRDCoalition (Pw : Set (Fin (4 * Δ + 1 + m)))
      (Q0 : Set (Fin (4 * Δ + 1 + m))) := by
  have hdisj : Disjoint (Pw : Set (Fin (4 * Δ + 1 + m))) (Q0 : Set _) :=
    Set.disjoint_left.mpr fun x hxP hx0 ↦ by
      have h1 := (hPw_iff x).mp hxP; have h2 := (hQ0_iff x).mp hx0; omega
  refine ⟨hdisj, hPw_notRD, hQ0_notRD, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hxPw : x ∉ Pw := fun h ↦ hx (Or.inl h); have hxQ0 : x ∉ Q0 := fun h ↦ hx (Or.inr h)
    rw [hPw_iff] at hxPw; rw [hQ0_iff] at hxQ0
    have hx_b : 0 < x.val ∧ x.val ≤ 4 * Δ ∧ ((x.val - 1) % 4 = 0 ∨ (x.val - 1) % 4 = 2) := by
      omega
    have hdm := Nat.div_add_mod (x.val - 1) 4
    rcases hx_b.2.2 with h0 | h2
    · exact ⟨⟨0, by omega⟩, Or.inr ((hQ0_iff _).mpr rfl),
        Or.inl ⟨hx_b.1, coalitionStarTreeParent_y hx_b.1 hx_b.2.1 h0⟩⟩
    · refine ⟨⟨x.val + 1, by omega⟩, Or.inl ((hPw_iff _).mpr ⟨by dsimp only; omega,
        Or.inr (Or.inr (by dsimp only; omega))⟩), Or.inr ⟨by dsimp only; omega, ?_⟩⟩
      change coalitionStarTreeParent Δ (x.val + 1) = x.val
      exact coalitionStarTreeParent_vw (by omega) (by omega) (Or.inr (by omega))
  · have hx0 : 0 < x.val := by by_contra h; exact hx (Or.inr ((hQ0_iff x).mpr (by omega)))
    refine coalitionStarPartition_res_branch Pw Q0 hPw_iff (fun ha y _ _ _ hor hmem ↦ ?_) hx hx0
    have h0 := (hQ0_iff _).mp hmem; dsimp only at h0; rcases hor with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma coalitionStarPartition_isRDCoalition_branch {Δ m : ℕ} (hΔ : 3 ≤ Δ)
    (Pw : Finset (Fin (4 * Δ + 1 + m))) (Q : Fin Δ → Finset (Fin (4 * Δ + 1 + m)))
    (hPw_iff : ∀ x, x ∈ Pw ↔
      0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3))
    (hQ_iff : ∀ i x, x ∈ Q i ↔ x.val = 1 + 4 * i.val ∨ x.val = 3 + 4 * i.val)
    (hPw_notRD : ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Pw : Set _))
    (hQ_notRD : ∀ i, ¬ (coalitionStarTree Δ m).IsRestrainedDominatingSet (Q i : Set _))
    (j : Fin Δ) :
    (coalitionStarTree Δ m).IsRDCoalition (Pw : Set (Fin (4 * Δ + 1 + m)))
      (Q j : Set (Fin (4 * Δ + 1 + m))) := by
  have hdisj : Disjoint (Pw : Set (Fin (4 * Δ + 1 + m))) (Q j : Set _) :=
    Set.disjoint_left.mpr fun x hxP hxQ ↦ by
      have h1 := (hPw_iff x).mp hxP; have h2 := (hQ_iff j x).mp hxQ; omega
  refine ⟨hdisj, hPw_notRD, hQ_notRD j, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · by_cases hx0 : x.val = 0
    · refine ⟨⟨1 + 4 * j.val, by omega⟩, Or.inr ((hQ_iff j _).mpr (Or.inl rfl)), ?_⟩
      rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, coalitionStarTree_adj_zero hΔ]; exact ⟨j, rfl⟩
    · have hxPw : x ∉ Pw := fun h ↦ hx (Or.inl h); rw [hPw_iff] at hxPw
      have hx_b : 0 < x.val ∧ x.val ≤ 4 * Δ ∧ ((x.val - 1) % 4 = 0 ∨ (x.val - 1) % 4 = 2) := by
        omega
      have hdm := Nat.div_add_mod (x.val - 1) 4
      refine ⟨⟨x.val + 1, by omega⟩, Or.inl ((hPw_iff _).mpr ⟨by dsimp only; omega, ?_⟩),
        Or.inr ⟨by dsimp only; omega, ?_⟩⟩
      · rcases hx_b.2.2 with h0 | h2
        · exact Or.inr (Or.inl (by dsimp only; omega))
        · exact Or.inr (Or.inr (by dsimp only; omega))
      · change coalitionStarTreeParent Δ (x.val + 1) = x.val
        exact coalitionStarTreeParent_vw (by omega) (by omega)
          (hx_b.2.2.imp (fun h ↦ by omega) (fun h ↦ by omega))
  · by_cases hx0 : x.val = 0
    · let i : Fin Δ := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i.val ≠ j.val := by dsimp [i]; split_ifs <;> dsimp only <;> omega
      refine ⟨⟨1 + 4 * i.val, by omega⟩, fun h ↦ ?_, ?_⟩
      · rcases h with h | h
        · have := ((hPw_iff _).mp h).2; dsimp only at this; omega
        · have := (hQ_iff j _).mp h; dsimp only at this; omega
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, coalitionStarTree_adj_zero hΔ]
        exact ⟨i, rfl⟩
    · refine coalitionStarPartition_res_branch Pw (Q j) hPw_iff
        (fun ha y hy _ _ hor hmem ↦ ?_) hx (by omega)
      rw [hQ_iff] at hy hmem; dsimp only at hmem; rcases hor with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma exists_coalitionStarPartition {Δ : ℕ} (hΔ : 3 ≤ Δ) (m : ℕ) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin (4 * Δ + 1 + m))),
      (coalitionStarTree Δ m).IsRDPartition π ∧ π.parts.card = Δ + 2 := by
  classical
  let Pw : Finset (Fin (4 * Δ + 1 + m)) := Finset.univ.filter fun x ↦
    0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3)
  let Q0 : Finset (Fin (4 * Δ + 1 + m)) := {⟨0, by omega⟩}
  let Q : Fin Δ → Finset (Fin (4 * Δ + 1 + m)) := fun i ↦
    {⟨1 + 4 * i.val, by omega⟩, ⟨3 + 4 * i.val, by omega⟩}
  have hPw_iff : ∀ x : Fin (4 * Δ + 1 + m),
      x ∈ Pw ↔ 0 < x.val ∧ (4 * Δ < x.val ∨ (x.val - 1) % 4 = 1 ∨ (x.val - 1) % 4 = 3) :=
    fun x ↦ by simp [Pw]
  have hQ0_iff : ∀ x : Fin (4 * Δ + 1 + m), x ∈ Q0 ↔ x.val = 0 := fun x ↦ by
    simp only [Q0, Finset.mem_singleton, Fin.ext_iff]
  have hQ_iff : ∀ (i : Fin Δ) (x : Fin (4 * Δ + 1 + m)),
      x ∈ Q i ↔ x.val = 1 + 4 * i.val ∨ x.val = 3 + 4 * i.val := fun i x ↦ by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hmem_Q_iff : ∀ (i : Fin Δ) (x : Fin (4 * Δ + 1 + m)),
      x ∈ Q i ↔ 0 < x.val ∧ x.val ≤ 4 * Δ ∧
        ((x.val - 1) % 4 = 0 ∨ (x.val - 1) % 4 = 2) ∧ (x.val - 1) / 4 = i.val := fun i x ↦ by
    rw [hQ_iff]; have hdm := Nat.div_add_mod (x.val - 1) 4
    constructor
    · rintro (h | h) <;> refine ⟨by omega, by omega, ?_, by omega⟩ <;> [left; right] <;> omega
    · rintro ⟨hx0, _, hmod, hdiv⟩; rcases hmod with h | h <;> [left; right] <;> omega
  have h2_mem : (⟨2, by omega⟩ : Fin (4 * Δ + 1 + m)) ∈ Pw :=
    (hPw_iff _).mpr ⟨by dsimp only; omega, Or.inr (Or.inl rfl)⟩
  let parts := insert Pw (insert Q0 (Finset.univ.image Q))
  let π : Finpartition (Finset.univ : Finset (Fin (4 * Δ + 1 + m))) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _) (fun x _ ↦ by
      by_cases hx0 : x.val = 0
      · refine ⟨Q0, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          (hQ0_iff x).mpr hx0⟩, fun P ⟨hP, hxP⟩ ↦ ?_⟩
        simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
        rcases hP with rfl | rfl | ⟨i, rfl⟩
        · have := ((hPw_iff x).mp hxP).1; omega
        · rfl
        · exact absurd ((hmem_Q_iff i x).mp hxP).1 (by omega)
      · have hdm := Nat.div_add_mod (x.val - 1) 4
        have hm4 := Nat.mod_lt (x.val - 1) (by omega : 0 < 4)
        by_cases hbranch : x.val ≤ 4 * Δ ∧ ((x.val - 1) % 4 = 0 ∨ (x.val - 1) % 4 = 2)
        · let i : Fin Δ := ⟨(x.val - 1) / 4, by omega⟩
          refine ⟨Q i, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)),
            (hmem_Q_iff i x).mpr ⟨by omega, hbranch.1, hbranch.2, rfl⟩⟩, fun P ⟨hP, hxP⟩ ↦ ?_⟩
          simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
          rcases hP with rfl | rfl | ⟨j, rfl⟩
          · have := (hPw_iff x).mp hxP; omega
          · rw [hQ0_iff] at hxP; omega
          · exact congrArg Q (Fin.ext (((hmem_Q_iff j x).mp hxP).2.2.2).symm)
        · refine ⟨Pw, ⟨Finset.mem_insert_self _ _,
            (hPw_iff x).mpr ⟨by omega, by omega⟩⟩, fun P ⟨hP, hxP⟩ ↦ ?_⟩
          simp only [parts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hP
          rcases hP with rfl | rfl | ⟨i, rfl⟩
          · rfl
          · rw [hQ0_iff] at hxP; omega
          · have := (hmem_Q_iff i x).mp hxP; omega)
      (by
        intro h; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at h
        rcases h with h | h | ⟨i, _, hi⟩
        · exact Finset.notMem_empty _ (h ▸ h2_mem)
        · exact Finset.singleton_ne_empty _ h.symm
        · have h1i : (⟨1 + 4 * i.val, by omega⟩ : Fin (4 * Δ + 1 + m)) ∈ Q i :=
            Finset.mem_insert_self _ _
          exact Finset.notMem_empty _ (hi ▸ h1i))
  have hQ_inj : Function.Injective Q := fun i j h ↦ by
    have hmem : (⟨1 + 4 * i.val, by omega⟩ : Fin (4 * Δ + 1 + m)) ∈ Q i :=
      Finset.mem_insert_self _ _
    rw [h, hQ_iff] at hmem; dsimp only at hmem; ext; omega
  have hPw_not : Pw ∉ insert Q0 (Finset.univ.image Q) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have h0 : (⟨0, by omega⟩ : Fin (4 * Δ + 1 + m)) ∈ Q0 := Finset.mem_singleton_self _
      rw [← h, hPw_iff] at h0; dsimp only at h0; omega
    · have h2Q := hi ▸ h2_mem; rw [hQ_iff] at h2Q; dsimp only at h2Q; omega
  have hQ0_not : Q0 ∉ Finset.univ.image Q := fun h ↦ by
    rw [Finset.mem_image] at h; rcases h with ⟨i, _, hi⟩
    have h0 : (⟨0, by omega⟩ : Fin (4 * Δ + 1 + m)) ∈ Q0 := Finset.mem_singleton_self _
    rw [← hi, hQ_iff] at h0; dsimp only at h0; omega
  obtain ⟨hPw_notRD, hQ0_notRD, hQ_notRD⟩ :=
    coalitionStarPartition_not_rd hΔ Pw Q0 Q hPw_iff hQ0_iff hQ_iff
  have hPwQ0 := coalitionStarPartition_isRDCoalition_zero Pw Q0 hPw_iff hQ0_iff hPw_notRD hQ0_notRD
  have hPwQ := coalitionStarPartition_isRDCoalition_branch hΔ Pw Q hPw_iff hQ_iff hPw_notRD hQ_notRD
  have hcard : π.parts.card = Δ + 2 := by
    change parts.card = Δ + 2; dsimp only [parts]
    rw [Finset.card_insert_of_notMem hPw_not, Finset.card_insert_of_notMem hQ0_not,
      Finset.card_image_of_injective _ hQ_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨π, ⟨fun X hX _ ↦ ?_, fun X hX hrdX ↦ ?_⟩, hcard⟩
  · change X ∈ parts at hX; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hX
    rcases hX with rfl | rfl | ⟨j, _, rfl⟩
    · exact ⟨Q0, by simp [π, parts], hPwQ0⟩
    · exact ⟨Pw, by simp [π, parts], hPwQ0.symm⟩
    · exact ⟨Pw, by simp [π, parts], (hPwQ j).symm⟩
  · change X ∈ parts at hX; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hX
    rcases hX with rfl | rfl | ⟨j, _, rfl⟩
    · exact absurd hrdX hPw_notRD
    · exact absurd hrdX hQ0_notRD
    · exact absurd hrdX (hQ_notRD j)

/-- When `3 ≤ Δ`, the restrained coalition number of `coalitionStarTree Δ m` is `Δ + 2`. -/
theorem restrainedCoalitionNumber_coalitionStarTree {Δ : ℕ} (hΔ : 3 ≤ Δ) (m : ℕ) :
    (coalitionStarTree Δ m).restrainedCoalitionNumber = Δ + 2 := by
  refine le_antisymm ?_ ?_
  · calc (coalitionStarTree Δ m).restrainedCoalitionNumber
        ≤ (coalitionStarTree Δ m).maxDegree + 2 :=
            restrainedCoalitionNumber_le_maxDegree_add_two_of_isTree (isTree_coalitionStarTree Δ m)
      _ = Δ + 2 := by rw [maxDegree_coalitionStarTree hΔ m]
  · obtain ⟨π, hπ, hcard⟩ := exists_coalitionStarPartition hΔ m
    exact hcard ▸ card_le_restrainedCoalitionNumber_of_isRDPartition hπ

/-- **Sharp existence of trees realizing $S_{\Delta + 2}$**: for every `Δ ≥ 3` and every
`n ≥ 4 * Δ + 1`, there exists a tree `T` on `Fin n` with $\Delta(T) = \Delta$,
$RC(T) = \Delta + 2$, and an RD-partition `π` of `T` whose restrained coalition graph is isomorphic
to $S_{\Delta + 2}$. -/
theorem exists_isTree_maxDegree_eq_restrainedCoalitionGraph_iso_starGraph
    {Δ n : ℕ} (hΔ : 3 ≤ Δ) (hn : 4 * Δ + 1 ≤ n) :
    ∃ (T : SimpleGraph (Fin n)) (π : Finpartition (Finset.univ : Finset (Fin n))),
      T.IsTree ∧ (∀ [DecidableRel T.Adj], T.maxDegree = Δ) ∧
        T.restrainedCoalitionNumber = Δ + 2 ∧ T.IsRDPartition π ∧
          Nonempty (T.restrainedCoalitionGraph π ≃g starGraph (0 : Fin (Δ + 2))) := by
  let m := n - (4 * Δ + 1)
  let T₀ := coalitionStarTree Δ m
  have hm : 4 * Δ + 1 + m = n := Nat.add_sub_of_le hn
  let eqv : Fin (4 * Δ + 1 + m) ≃ Fin n := finCongr hm
  let T : SimpleGraph (Fin n) := T₀.comap eqv.symm
  let instDec : DecidableRel T.Adj := fun x y ↦
    inferInstanceAs (Decidable (T₀.Adj (eqv.symm x) (eqv.symm y)))
  let e : T₀ ≃g T :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by simp [T] }
  obtain ⟨π₀, hπ₀, hcard₀⟩ := exists_coalitionStarPartition hΔ m
  have hT₀ : T₀.IsTree := isTree_coalitionStarTree Δ m
  have hT : T.IsTree := e.isTree_iff.mp hT₀
  let π := e.mapFinpartition π₀
  have hπ : T.IsRDPartition π := (e.isRDPartition_map_iff π₀).mpr hπ₀
  have hcard : π.parts.card = Δ + 2 := by rw [e.card_parts_mapFinpartition, hcard₀]
  let _ : NeZero (Δ + 2) := ⟨by omega⟩
  refine ⟨T, π, hT, fun {inst'} ↦ ?_, ?_, hπ, ?_⟩
  · cases Subsingleton.elim inst' instDec
    rw [← e.maxDegree_eq, maxDegree_coalitionStarTree hΔ m]
  · rw [← e.restrainedCoalitionNumber_eq, restrainedCoalitionNumber_coalitionStarTree hΔ m]
  · exact restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq hT (by simp; omega) hπ hcard

end Tree1SharpRepair

end Papers.arxiv_2512_11440
