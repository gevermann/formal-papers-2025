module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Trong Hoang, Vadim E. Levit, Eugen
   Mandrescu, "Structural properties and characterizations of $\mathbf{W}_{p}$ class",
   arXiv:2509.03847, https://arxiv.org/abs/2509.03847. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03847.StructuralProperties
import Papers.arxiv_2509_03847.WpCharacterizations

/-!
# Characterization of $\alpha$-Critical Graphs in $\mathbf{W}_p$

This module formalizes Section 4 of Hoang, Levit, and Mandrescu (`arXiv:2509.03847v1`,
`WpGraphs_Sep_03.tex:518-671`) on canonical Mathlib `SimpleGraph` carriers under standard
Lean axioms:

1. **Componentwise $\alpha$-criticality (`lemma_disconnected1`)**:
   A finite simple graph $G$ is $\alpha$-critical if and only if each of its connected components
   is $\alpha$-critical.
2. **Well-coveredness from edge localizations (`lemma_HoangTrung_lem1`)**:
   If $G_{ab}$ is well-covered and $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$,
   then $G$ is well-covered.
3. **Edge-localization characterization of $\alpha$-criticality (`lemma_Gab_critical`)**:
   $G$ is $\alpha$-critical if and only if $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge
   $ab \in E(G)$.
4. **Sufficient condition for $\mathbf{W}_p$ and $\alpha$-criticality (`theorem_mthm1`)**:
   For $p \ge 2$ and a connected finite graph $G$ with $\alpha(G) > 1$, if
   $G_{ab} \in \mathbf{W}_{p-1}$ and $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge
   $ab \in E(G)$, then $G \in \mathbf{W}_p$ and $G$ is $\alpha$-critical, accompanied by
   disconnected counterexamples for all $p \ge 2$ (`not_theorem_mthm1_disconnected`,
   `not_theorem_mthm1_disconnected_complete_disj`, `not_theorem_mthm1_disconnected_bot`).
5. **Locally triangle-free and triangle-free characterizations (`corollary_locally_triangleFree`,
   `corollary_triangleFree`)**:
   Full equivalences characterizing connected locally triangle-free $\alpha$-critical $\mathbf{W}_p$
   graphs and connected triangle-free $\mathbf{W}_p$ graphs ($p \ge 2$).

## Main declarations

* `lemma_disconnected1`, `lemma_HoangTrung_lem1`, `lemma_Gab_critical`.
* `theorem_mthm1`, `not_theorem_mthm1_disconnected`,
  `not_theorem_mthm1_disconnected_complete_disj`, `not_theorem_mthm1_disconnected_bot`.
* `corollary_locally_triangleFree`, `corollary_triangleFree`.

## Source correspondence

Formalizes Section 4 (`WpGraphs_Sep_03.tex:518-671`):
- Lemma 4.1 (`WpGraphs_Sep_03.tex:533-537`): `Papers.arxiv_2509_03847.lemma_disconnected1`
- Lemma 4.2 (`WpGraphs_Sep_03.tex:539-542`): `Papers.arxiv_2509_03847.lemma_HoangTrung_lem1`
- Lemma 4.3 (`WpGraphs_Sep_03.tex:547-550`): `Papers.arxiv_2509_03847.lemma_Gab_critical`
- Theorem 4.4 (`WpGraphs_Sep_03.tex:579-583`): `Papers.arxiv_2509_03847.theorem_mthm1`
- Corollary 4.5 (`WpGraphs_Sep_03.tex:631-636`):
  `Papers.arxiv_2509_03847.corollary_locally_triangleFree`
- Corollary 4.6 (`WpGraphs_Sep_03.tex:668-671`):
  `Papers.arxiv_2509_03847.corollary_triangleFree`

## Formalization Notes

Theorem 4.4 (`WpGraphs_Sep_03.tex:579-583`) and Corollaries 4.5–4.6
(`WpGraphs_Sep_03.tex:631-671`) omit the connectedness hypothesis $G.\mathrm{Connected}$, which is
required for every $p \ge 2$ (witnessed by $K_2 \sqcup K_1$, $K_p \sqcup K_{p-1}$, and
$\overline{K_2}$); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_03847

open SimpleGraph Finset

/-! ### 1. Componentwise $\alpha$-Criticality and Edge Localizations -/

section BasicAlphaCritical

variable {V : Type*}

private lemma indepNum_eq_sum_induce_of_no_cross [Finite V]
    (G H : SimpleGraph V) [Fintype G.ConnectedComponent]
    (hcross : ∀ {u w : V}, G.connectedComponentMk u ≠ G.connectedComponentMk w → ¬ H.Adj u w) :
    H.indepNum = ∑ c : G.ConnectedComponent, (H.induce c.supp).indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := H.maximumIndepSet_exists
    rw [← maximumIndepSet_card_eq_indepNum M hM]
    have hpart : M.card = ∑ c : G.ConnectedComponent, (M.subtype (fun x ↦ x ∈ c.supp)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.card_subtype]
      congr 1; ext x; simp
    rw [hpart]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hind_c : (H.induce c.supp).IsIndepSet
        ((M.subtype (fun x ↦ x ∈ c.supp)) : Set {x : V // x ∈ c.supp}) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact hM.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
    exact hind_c.card_le_indepNum
  · choose M_c hM_c using fun c : G.ConnectedComponent ↦
      (H.induce c.supp).maximumIndepSet_exists
    let M : Finset V := Finset.univ.biUnion fun c ↦
      (M_c c).map ⟨Subtype.val, Subtype.val_injective⟩
    have hMind : H.IsIndepSet (M : Set V) := by
      intro a ha b hb hab
      simp only [M, Finset.coe_biUnion, Finset.mem_univ, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
        exists_prop, true_and] at ha hb
      rcases ha with ⟨c₁, u, hu, rfl⟩
      rcases hb with ⟨c₂, w, hw, rfl⟩
      by_cases hc : c₁ = c₂
      · subst hc
        exact (hM_c c₁).isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
      · exact hcross (fun hcomp ↦ hc (u.2.symm.trans (hcomp.trans w.2)))
    have hMcard : M.card = ∑ c : G.ConnectedComponent, (H.induce c.supp).indepNum := by
      rw [Finset.card_biUnion]
      · simp only [Finset.card_map, fun c ↦ maximumIndepSet_card_eq_indepNum (M_c c) (hM_c c)]
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨u, _, rfl⟩
        rcases hx2 with ⟨w, _, hw_eq⟩
        exact hne (u.2.symm.trans ((congrArg G.connectedComponentMk hw_eq.symm).trans w.2))
    rw [← hMcard]
    exact hMind.card_le_indepNum

/-- Componentwise decomposition of $\alpha$-criticality: a finite simple graph `G` is
$\alpha$-critical if and only if each of its connected components is $\alpha$-critical. -/
theorem lemma_disconnected1 [Finite V] (G : SimpleGraph V) :
    IsAlphaCritical G ↔ ∀ c : G.ConnectedComponent, IsAlphaCritical (G.induce c.supp) := by
  classical
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk (fun c ↦ ⟨c.out, c.out_eq⟩)
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hcomp_iff : ∀ (c₀ : G.ConnectedComponent) {u w : {x : V // x ∈ c₀.supp}},
      (G.indepNum < (G.deleteEdges {s(u.1, w.1)}).indepNum) ↔
        (G.induce c₀.supp).indepNum < ((G.induce c₀.supp).deleteEdges {s(u, w)}).indepNum := by
    intro c₀ u w
    have hsumG := indepNum_eq_sum_induce_of_no_cross G G
      (fun hne hadj ↦ hne (ConnectedComponent.sound (Adj.reachable hadj)))
    have hsumH := indepNum_eq_sum_induce_of_no_cross G (G.deleteEdges {s(u.1, w.1)})
      (fun hne hadj ↦ hne (ConnectedComponent.sound
        (Adj.reachable ((deleteEdges_le {s(u.1, w.1)}) hadj))))
    have hother : ∀ c ∈ Finset.univ.erase c₀,
        ((G.deleteEdges {s(u.1, w.1)}).induce c.supp).indepNum = (G.induce c.supp).indepNum := by
      intro c hc
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      congr 1
      ext a b
      simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro _ (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hne (((congrArg G.connectedComponentMk h1).symm.trans a.2).symm.trans u.2)
      · exact hne (((congrArg G.connectedComponentMk h2).symm.trans b.2).symm.trans u.2)
    have hsame : ((G.deleteEdges {s(u.1, w.1)}).induce c₀.supp).indepNum =
        ((G.induce c₀.supp).deleteEdges {s(u, w)}).indepNum := by
      congr 1
      ext a b
      simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff]
    rw [hsumG, hsumH,
      ← Finset.add_sum_erase Finset.univ (fun c ↦ (G.induce c.supp).indepNum) (Finset.mem_univ c₀),
      ← Finset.add_sum_erase Finset.univ
        (fun c ↦ ((G.deleteEdges {s(u.1, w.1)}).induce c.supp).indepNum) (Finset.mem_univ c₀),
      Finset.sum_congr rfl hother, hsame]
    omega
  constructor
  · intro hcrit c u w huw
    have hab : G.Adj u.1 w.1 := huw
    exact ⟨huw, (hcomp_iff c).mp (hcrit hab).2⟩
  · intro hcomp a b hab
    let c₀ := G.connectedComponentMk a
    have hb : b ∈ c₀.supp := ConnectedComponent.sound (Adj.reachable hab.symm)
    refine ⟨hab, ?_⟩
    rw [hcomp_iff c₀ (u := ⟨a, rfl⟩) (w := ⟨b, hb⟩)]
    exact (hcomp c₀ (a := ⟨a, rfl⟩) (b := ⟨b, hb⟩) hab).2

/-- Well-coveredness from edge localizations: if $G_{ab}$ is well-covered and
$\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$, then `G` is well-covered. -/
theorem lemma_HoangTrung_lem1 [Finite V] (G : SimpleGraph V)
    (h : ∀ ⦃a b : V⦄, G.Adj a b →
      (G.edgeLocalize a b).IsWellCovered ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) :
    G.IsWellCovered := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
  intro S hS
  refine le_antisymm hS.1.card_le_indepNum ?_
  by_contra hlt
  have hS_lt : S.card < G.indepNum := by omega
  let F : Finset (Finset V) := Finset.univ.filter fun M : Finset V ↦ G.IsMaximumIndepSet M
  obtain ⟨M₀, hM₀⟩ := G.maximumIndepSet_exists
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F (fun M ↦ (M ∩ S).card)
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀⟩⟩
  have hM : G.IsMaximumIndepSet M := (Finset.mem_filter.mp hMF).2
  have hMcard : M.card = G.indepNum := maximumIndepSet_card_eq_indepNum M hM
  have hdiff_ne : (M \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := Finset.card_le_card hemp
    omega
  obtain ⟨a, ha⟩ := hdiff_ne
  rcases Finset.mem_sdiff.mp ha with ⟨haM, haS⟩
  obtain ⟨b, hbS, hba⟩ := (maximal_isIndepSet_finset_iff.mp hS).2 a haS
  have hab : G.Adj a b := hba.symm
  have hbM : b ∉ M := fun hbM ↦ hM.isIndepSet haM hbM hab.ne hab
  obtain ⟨hwc_ab, hα_ab⟩ := h hab
  let I₀ : Finset {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} :=
    S.subtype (fun x ↦ x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ)
  have hI₀_ind : (G.edgeLocalize a b).IsIndepSet (I₀ : Set _) := by
    intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_subtype] at hu hw
    exact hS.1 hu hw (fun h' ↦ huw (Subtype.ext h'))
  obtain ⟨I, hImax, hI₀I⟩ :=
    (isWellCovered_iff_forall_exists_isMaximumIndepSet (G.edgeLocalize a b)).mp hwc_ab I₀ hI₀_ind
  have hIcard : I.card = G.indepNum - 1 := by
    rw [maximumIndepSet_card_eq_indepNum I hImax, hα_ab]
  let emb : {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hb_not_map : b ∉ I.map emb := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and, emb]
    intro u _ hub
    have hab' : G.Adj a u.1 := hub.symm ▸ hab
    exact u.2 (Or.inl hab')
  let M' : Finset V := insert b (I.map emb)
  have hM'_ind : G.IsIndepSet (M' : Set V) := by
    intro u hu w hw huw
    simp only [M', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, emb] at hu hw
    rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact (huw rfl).elim
    · exact fun hbw ↦ w'.2 (Or.inr hbw)
    · exact fun hub ↦ u'.2 (Or.inr hub.symm)
    · exact hImax.isIndepSet hu' hw' (fun h' ↦ huw (congrArg Subtype.val h'))
  have hα_pos : 1 ≤ G.indepNum :=
    (by simp : G.IsIndepSet (({a} : Finset V) : Set V)).card_le_indepNum
  have hM'_card : M'.card = G.indepNum := by
    rw [Finset.card_insert_of_notMem hb_not_map, Finset.card_map, hIcard]
    omega
  have hM'_max : G.IsMaximumIndepSet M' :=
    ⟨hM'_ind, fun T hT ↦ by rw [hM'_card]; exact hT.card_le_indepNum⟩
  have hsub_inter : M ∩ S ⊆ (M' ∩ S).erase b := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzM, hzS⟩
    have hzb : z ≠ b := fun h ↦ hbM (h ▸ hzM)
    have hz_loc : z ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
      exact ⟨fun haz ↦ hM.isIndepSet haM hzM (G.ne_of_adj haz) haz,
        fun hbz ↦ hS.1 hbS hzS (G.ne_of_adj hbz) hbz⟩
    have hzI : (⟨z, hz_loc⟩ : {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ}) ∈ I :=
      hI₀I (Finset.mem_subtype.mpr hzS)
    exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hz_loc⟩, hzI, rfl⟩), hzS⟩⟩
  have hb_inter : b ∈ M' ∩ S := Finset.mem_inter.mpr ⟨Finset.mem_insert_self b _, hbS⟩
  have hle_inter := Finset.card_le_card hsub_inter
  rw [Finset.card_erase_of_mem hb_inter] at hle_inter
  have hpos_inter : 1 ≤ (M' ∩ S).card := Finset.card_pos.mpr ⟨b, hb_inter⟩
  have hmax_le := hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_max⟩)
  omega

/-- Edge-localization characterization of $\alpha$-criticality: a finite simple graph `G` is
$\alpha$-critical if and only if $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$. -/
theorem lemma_Gab_critical [Finite V] (G : SimpleGraph V) :
    IsAlphaCritical G ↔
      ∀ ⦃a b : V⦄, G.Adj a b → (G.edgeLocalize a b).indepNum = G.indepNum - 1 := by
  rw [isAlphaCritical_def]
  exact ⟨fun h a b hab ↦ ((isCriticalEdge_iff_indepNum_edgeLocalize_eq_sub_one).mp (h hab)).2,
    fun h a b hab ↦ (isCriticalEdge_iff_indepNum_edgeLocalize_eq_sub_one).mpr ⟨hab, h hab⟩⟩

end BasicAlphaCritical

/-! ### 2. Sufficient Condition for $\mathbf{W}_p$ and $\alpha$-Criticality (`theorem_mthm1`) -/

section MainTheoremOne

private lemma eq_top_of_indepNum_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum = 1) : G = ⊤ := by
  classical
  ext u w
  simp only [top_adj]
  refine ⟨fun huw ↦ G.ne_of_adj huw, fun huw ↦ ?_⟩
  by_contra hnot
  have hind2 : G.IsIndepSet (({u, w} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hnot
    · exact fun h' ↦ hnot h'.symm
    · exact (hab rfl).elim
  have hle2 := hind2.card_le_indepNum
  rw [Finset.card_pair huw, hα] at hle2
  omega

private lemma indepNum_le_add_induce_compl {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Set V) : G.indepNum ≤ (G.induce S).indepNum + (G.induce Sᶜ).indepNum := by
  classical
  obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
  rw [← maximumIndepSet_card_eq_indepNum M hM]
  let M₁ := M.subtype (fun z ↦ z ∈ S)
  let M₂ := M.subtype (fun z ↦ z ∈ Sᶜ)
  have hM1 : (G.induce S).IsIndepSet (M₁ : Set _) := by
    intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_subtype] at hu hw
    exact hM.isIndepSet hu hw (fun h' ↦ huw (Subtype.ext h'))
  have hM2 : (G.induce Sᶜ).IsIndepSet (M₂ : Set _) := by
    intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_subtype] at hu hw
    exact hM.isIndepSet hu hw (fun h' ↦ huw (Subtype.ext h'))
  have hcard : M.card = M₁.card + M₂.card := by
    rw [Finset.card_subtype, Finset.card_subtype]
    exact (Finset.card_filter_add_card_filter_not (fun z ↦ z ∈ S)).symm
  have hle1 := hM1.card_le_indepNum
  have hle2 := hM2.card_le_indepNum
  omega

private lemma exists_adj_notMem_closedNeighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hα : 1 < G.indepNum) (hwc : G.IsWellCovered)
    (x : V) :
    ∃ y v : V, G.Adj x y ∧ G.Adj y v ∧ v ∉ G.closedNeighborSet x := by
  classical
  have hex_nonadj : ∃ z : V, z ∉ G.closedNeighborSet x := by
    have h1 : 1 ≤ (G.localizeVertex x).indepNum := by
      have := ((lemma_CP88a hα).mp hwc x).2
      omega
    have hcard : 1 ≤ Nat.card {y : V // y ∈ (G.closedNeighborSet x)ᶜ} :=
      h1.trans ((G.localizeVertex x).indepNum_le_homogNum.trans
        (G.localizeVertex x).homogNum_le_natCard)
    obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hex_nonadj
  obtain ⟨q⟩ := hconn.preconnected x z
  have haux : ∀ (n : ℕ) {a b : V} (w : G.Walk a b),
      w.length = n → b ∉ G.closedNeighborSet a →
      ∃ y v : V, G.Adj a y ∧ G.Adj y v ∧ v ∉ G.closedNeighborSet a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b w hn hb_not
      cases w with
      | nil => exact (hb_not (Or.inl rfl)).elim
      | @cons _ u _ hau w' =>
        by_cases hub : u = b
        · subst hub
          exact (hb_not (Or.inr hau)).elim
        · have haux2 : ∀ {d e : V} (r : G.Walk d e),
              r.length < n → G.Adj a d → e ∉ G.closedNeighborSet a →
              ∃ y v : V, G.Adj a y ∧ G.Adj y v ∧ v ∉ G.closedNeighborSet a := by
            intro d e r
            induction r with
            | nil =>
              intro _ had he_not
              exact (he_not (Or.inr had)).elim
            | @cons u₁ u₂ u₃ hu₁₂ r' ih2 =>
              intro hrlen hau₁ hu₃_not
              by_cases hu₂_a : u₂ = a
              · subst hu₂_a
                exact ih r'.length (by simp at hrlen; omega) r' rfl hu₃_not
              · by_cases hadj_au₂ : G.Adj a u₂
                · exact ih2 (by simp at hrlen; omega) hadj_au₂ hu₃_not
                · refine ⟨u₁, u₂, hau₁, hu₁₂, ?_⟩
                  simp only [mem_closedNeighborSet, not_or]
                  exact ⟨hu₂_a, hadj_au₂⟩
          exact haux2 w' (by simp [← hn]) hau hb_not
  exact haux q.length q rfl hz

private lemma localizeVertex_not_isIsolated_of_indepNum_edgeLocalize {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hα : 1 < G.indepNum) (hwc : G.IsWellCovered)
    (hα_ab : ∀ ⦃a b : V⦄, G.Adj a b → (G.edgeLocalize a b).indepNum = G.indepNum - 1)
    (x : V) (v : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}) :
    ¬ (G.localizeVertex x).IsIsolated v := by
  classical
  intro hiso
  have hvx : v.1 ≠ x := fun h ↦ v.2 (Or.inl h)
  obtain ⟨q⟩ := hconn.preconnected v.1 x
  have hex_w : ∃ w : V, G.Adj v.1 w := by
    have haux : ∀ {a b : V} (r : G.Walk a b), a ≠ b → ∃ w : V, G.Adj a w := by
      intro a b r
      cases r with
      | nil => intro h; exact (h rfl).elim
      | @cons _ w _ haw _ => intro _; exact ⟨w, haw⟩
    exact haux q hvx
  obtain ⟨w, hvw⟩ := hex_w
  have hw_in : w ∈ G.closedNeighborSet x := by
    by_contra hw_not
    exact hiso ⟨w, hw_not⟩ hvw
  have hwx : w ≠ x := by
    rintro rfl
    exact v.2 (Or.inr hvw.symm)
  have hxw : G.Adj x w := by
    rcases hw_in with rfl | hxw
    · exact (hwx rfl).elim
    · exact hxw
  obtain ⟨I, hI⟩ := (G.edgeLocalize x w).maximumIndepSet_exists
  let emb : {y : V // y ∈ (G.neighborSet x ∪ G.neighborSet w)ᶜ} ↪
      {y : V // y ∈ (G.closedNeighborSet x)ᶜ} :=
    ⟨fun u ↦ ⟨u.1, by
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
      exact ⟨fun h ↦ u.2 (Or.inr (h.symm ▸ hxw.symm)), fun hxu ↦ u.2 (Or.inl hxu)⟩⟩,
      fun u₁ u₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hv_not_map : v ∉ I.map emb := by
    simp only [Finset.mem_map, not_exists, not_and, emb]
    intro u _ huv
    have hval : v.1 = u.1 := (congrArg Subtype.val huv).symm
    exact u.2 (Or.inr (hval ▸ hvw.symm))
  let S : Finset {y : V // y ∈ (G.closedNeighborSet x)ᶜ} := insert v (I.map emb)
  have hS_ind : (G.localizeVertex x).IsIndepSet (S : Set _) := by
    intro a ha b hb hab
    simp only [S, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, emb] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨u', hu', rfl⟩
    · exact (hab rfl).elim
    · exact hiso _
    · exact fun h ↦ hiso _ h.symm
    · exact hI.isIndepSet hu hu' (fun h' ↦ hab (Subtype.ext (Subtype.mk.inj h')))
  have hle := hS_ind.card_le_indepNum
  have hα_x : (G.localizeVertex x).indepNum = G.indepNum - 1 :=
    ((lemma_CP88a hα).mp hwc x).2
  rw [Finset.card_insert_of_notMem hv_not_map, Finset.card_map,
    maximumIndepSet_card_eq_indepNum I hI, hα_ab hxw, hα_x] at hle
  omega

private def localizeVertexEdgeLocalizeIso {V : Type*} {G : SimpleGraph V} {x : V}
    {a b : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}} :
    (G.localizeVertex x).edgeLocalize a b ≃g
      (G.edgeLocalize a.1 b.1).localizeVertex ⟨x, by
        simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
        exact ⟨fun hax ↦ a.2 (Or.inr hax.symm), fun hbx ↦ b.2 (Or.inr hbx.symm)⟩⟩ where
  toFun y := ⟨⟨y.1.1, y.2⟩, by
    have hy1 := y.1.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, Subtype.ext_iff,
      not_or] at hy1 ⊢
    exact hy1⟩
  invFun y := ⟨⟨y.1.1, by
    have hy2 := y.2
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, Subtype.ext_iff,
      not_or] at hy2 ⊢
    exact hy2⟩, y.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

private def edgeLocalizeInduceComponentIso {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) {a b : {y : V // y ∈ c.supp}} :
    (G.induce c.supp).edgeLocalize a b ≃g
      (G.edgeLocalize a.1 b.1).induce
        {z : {y : V // y ∈ (G.neighborSet a.1 ∪ G.neighborSet b.1)ᶜ} | z.1 ∈ c.supp} where
  toFun z := ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  invFun z := ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

private lemma indepNum_induce_compl_eq_sum_erase {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    (G.induce c.suppᶜ).indepNum =
      ∑ d ∈ Finset.univ.erase c, (G.induce d.supp).indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := (G.induce c.suppᶜ).maximumIndepSet_exists
    rw [← maximumIndepSet_card_eq_indepNum M hM]
    let f : {x : V // x ∈ c.suppᶜ} → G.ConnectedComponent := fun x ↦ G.connectedComponentMk x.1
    have hpart : M.card = ∑ d ∈ Finset.univ.erase c, (M.filter fun x ↦ f x = d).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    rw [hpart]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    let S_d : Finset {x : V // x ∈ d.supp} :=
      (M.filter fun x ↦ f x = d).attach.map
        ⟨fun u ↦ ⟨u.1.1, by
            have hu_mem : u.1 ∈ M.filter (fun x ↦ f x = d) := u.2
            exact (Finset.mem_filter.mp hu_mem).2⟩,
          fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    have hS_ind : (G.induce d.supp).IsIndepSet (S_d : Set {x : V // x ∈ d.supp}) := by
      intro a ha b hb hab
      simp only [S_d, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at ha hb
      rcases ha with ⟨x, hx_compl, hxF, _, rfl⟩
      rcases hb with ⟨y, hy_compl, hyF, _, rfl⟩
      exact hM.isIndepSet (Finset.mem_filter.mp hxF).1 (Finset.mem_filter.mp hyF).1
        (fun h' ↦ hab (Subtype.ext (Subtype.mk.inj h')))
    have hle := hS_ind.card_le_indepNum
    rw [Finset.card_map, Finset.card_attach] at hle
    exact hle
  · choose M_d hM_d using fun d : G.ConnectedComponent ↦
      (G.induce d.supp).maximumIndepSet_exists
    let emb : ∀ d ∈ Finset.univ.erase c, {x : V // x ∈ d.supp} ↪ {x : V // x ∈ c.suppᶜ} :=
      fun d hd ↦ ⟨fun u ↦ ⟨u.1, fun h ↦ (Finset.mem_erase.mp hd).1 (u.2.symm.trans h)⟩,
        fun u₁ u₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let M : Finset {x : V // x ∈ c.suppᶜ} :=
      (Finset.univ.erase c).attach.biUnion fun d ↦ (M_d d.1).map (emb d.1 d.2)
    have hMind : (G.induce c.suppᶜ).IsIndepSet (M : Set {x : V // x ∈ c.suppᶜ}) := by
      intro a ha b hb hab
      simp only [M, Finset.coe_biUnion, Finset.mem_attach, Finset.coe_map,
        Set.mem_iUnion, Set.mem_image, Finset.mem_coe, exists_prop, true_and, emb] at ha hb
      rcases ha with ⟨⟨d₁, hd₁⟩, u, hu, rfl⟩
      rcases hb with ⟨⟨d₂, hd₂⟩, w, hw, rfl⟩
      by_cases hdeq : d₁ = d₂
      · subst hdeq
        exact (hM_d d₁).isIndepSet hu hw (fun h' ↦ hab (Subtype.ext (Subtype.mk.inj h')))
      · intro hadj
        have hadj' : G.Adj u.1 w.1 := hadj
        have hu2 : G.connectedComponentMk u.1 = d₁ := u.2
        have hw2 : G.connectedComponentMk w.1 = d₂ := w.2
        exact hdeq (hu2.symm.trans ((ConnectedComponent.sound (Adj.reachable hadj')).trans hw2))
    have hMcard : M.card = ∑ d ∈ Finset.univ.erase c, (G.induce d.supp).indepNum := by
      rw [Finset.card_biUnion]
      · simp only [Finset.card_map, fun d : {d // d ∈ Finset.univ.erase c} ↦
          maximumIndepSet_card_eq_indepNum (M_d d.1) (hM_d d.1)]
        exact Finset.sum_attach (Finset.univ.erase c) fun d ↦ (G.induce d.supp).indepNum
      · intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, emb] at hx1 hx2
        rcases hx1 with ⟨u, _, rfl⟩
        rcases hx2 with ⟨w, _, hw_eq⟩
        have hval : u.1 = w.1 :=
          (congrArg (Subtype.val : {x : V // x ∈ c.suppᶜ} → V) hw_eq).symm
        exact hne (Subtype.ext (u.2.symm.trans ((congrArg G.connectedComponentMk hval).trans w.2)))
    rw [← hMcard]
    exact hMind.card_le_indepNum

private lemma isWpGraph_induce_of_closed_union {V : Type*} [Finite V] {G : SimpleGraph V}
    {p : ℕ} (hp : 1 ≤ p) (hG : G.IsWpGraph p) (S : Set V) [Nonempty S]
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) :
    (G.induce S).IsWpGraph p := by
  classical
  have : Nonempty V := ⟨(Classical.arbitrary S).1⟩
  rw [lemma_disconnected (G.induce S) hp]
  intro e
  obtain ⟨u₀, hu₀⟩ := e.nonempty_supp
  let c : G.ConnectedComponent := G.connectedComponentMk u₀.1
  have he_sub : ∀ u : {x : V // x ∈ S}, u ∈ e.supp → u.1 ∈ c.supp := by
    intro u hu
    have hr : (G.induce S).Reachable u₀ u := ConnectedComponent.exact (hu₀.trans hu.symm)
    exact (ConnectedComponent.sound (hr.map ⟨Subtype.val, fun h ↦ h⟩)).symm
  have hc_sub : ∀ x : V, x ∈ c.supp → ∃ u : {x : V // x ∈ S}, u ∈ e.supp ∧ u.1 = x := by
    intro x hx
    obtain ⟨w⟩ := ConnectedComponent.exact
      (show G.connectedComponentMk u₀.1 = G.connectedComponentMk x from hx.symm)
    have hwalk : ∀ {a b : V} (r : G.Walk a b) (u : {y : V // y ∈ S}),
        u ∈ e.supp → u.1 = a → ∃ v : {y : V // y ∈ S}, v ∈ e.supp ∧ v.1 = b := by
      intro a b r
      induction r with
      | nil => intro u hue hua; exact ⟨u, hue, hua⟩
      | @cons y z _ hyz _ ih =>
        intro u hue huy
        have hyz' : G.Adj u.1 z := huy ▸ hyz
        have hzS : z ∈ S := hclosed u.1 u.2 z hyz'
        have hadjS : (G.induce S).Adj u ⟨z, hzS⟩ := hyz'
        exact ih ⟨z, hzS⟩ ((ConnectedComponent.sound (Adj.reachable hadjS)).symm.trans hue) rfl
    exact hwalk w u₀ hu₀ rfl
  let eIso : (G.induce S).induce e.supp ≃g G.induce c.supp :=
    { toFun := fun u ↦ ⟨u.1.1, he_sub u.1 u.2⟩
      invFun := fun x ↦ ⟨(hc_sub x.1 x.2).choose, (hc_sub x.1 x.2).choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (Subtype.ext (hc_sub u.1.1 (he_sub u.1 u.2)).choose_spec.2)
      right_inv := fun x ↦ Subtype.ext (hc_sub x.1 x.2).choose_spec.2
      map_rel_iff' := by
        intro u w
        simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype] }
  exact (eIso.isWpGraph_iff p).mpr ((lemma_disconnected G hp).mp hG c)

private lemma connected_induce_connectedComponent {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨q⟩ := ConnectedComponent.exact (u.2.trans w.2.symm)
  have hwalk : ∀ {a b : V} (r : G.Walk a b) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
      (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b r
    induction r with
    | nil => intro _ _; exact Reachable.refl _
    | @cons y z _ hyz _ ih =>
      intro hy hb
      have hz : z ∈ c.supp := (ConnectedComponent.sound (Adj.reachable hyz).symm).trans hy
      exact (Adj.reachable (by exact hyz : (G.induce c.supp).Adj ⟨y, hy⟩ ⟨z, hz⟩)).trans
        (ih hz hb)
  exact hwalk q u.2 w.2

private lemma theorem_mthm1_aux :
    ∀ (k : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℕ},
      G.indepNum = k → 2 ≤ p → G.Connected → 1 < G.indepNum →
      (∀ ⦃a b : V⦄, G.Adj a b →
        (G.edgeLocalize a b).IsWpGraph (p - 1) ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) →
      G.IsWpGraph p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ G p hk hp hconn hα h
    have : Nonempty V := hconn.nonempty
    have hwc : G.IsWellCovered :=
      lemma_HoangTrung_lem1 G fun a b hab ↦
        have : Nonempty {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} := (h hab).1.nonempty
        ⟨(isWpGraph_one_iff_isWellCovered (G.edgeLocalize a b)).mp
          ((h hab).1.anti le_rfl (by omega)), (h hab).2⟩
    have hloc_wc := (lemma_CP88a hα).mp hwc
    rw [theorem_mth1 G (by omega : 1 ≤ p) (by omega : 2 ≤ G.indepNum)]
    intro x
    refine ⟨?_, (hloc_wc x).2⟩
    let Gx := G.localizeVertex x
    have hα_x : Gx.indepNum = G.indepNum - 1 := (hloc_wc x).2
    by_cases hk2 : k = 2
    · obtain ⟨y, v, hxy, hyv, hv_not⟩ :=
        exists_adj_notMem_closedNeighborSet hconn hα hwc x
      have : Nonempty {u : V // u ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} := (h hxy).1.nonempty
      let emb : {u : V // u ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} ↪
          {u : V // u ∈ (G.closedNeighborSet x)ᶜ} :=
        ⟨fun u ↦ ⟨u.1, by
          simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
          refine ⟨fun h' ↦ ?_, fun hxu ↦ u.2 (Or.inl hxu)⟩
          have huy : G.Adj y u.1 := h'.symm ▸ hxy.symm
          exact u.2 (Or.inr huy)⟩,
          fun u₁ u₂ h' ↦ Subtype.ext (Subtype.mk.inj h')⟩
      have hv_not_range : ⟨v, hv_not⟩ ∉ Set.range emb := by
        rintro ⟨u, hu⟩
        have huv : u.1 = v := congrArg Subtype.val hu
        exact u.2 (Or.inr (huv ▸ hyv))
      have hcard_lt : Nat.card {u : V // u ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} <
          Nat.card {u : V // u ∈ (G.closedNeighborSet x)ᶜ} := by
        classical
        have : Fintype {u : V // u ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} := Fintype.ofFinite _
        have : Fintype {u : V // u ∈ (G.closedNeighborSet x)ᶜ} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← Finset.card_univ (α := {u : V // u ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ}),
          ← Finset.card_univ (α := {u : V // u ∈ (G.closedNeighborSet x)ᶜ})]
        have hsub : Finset.univ.map emb ⊆ Finset.univ.erase ⟨v, hv_not⟩ := by
          intro z hz
          rcases Finset.mem_map.mp hz with ⟨u, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨fun h' ↦ hv_not_range ⟨u, h'⟩, Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)] at hle
        have hpos : 1 ≤ (Finset.univ : Finset {u : V // u ∈ (G.closedNeighborSet x)ᶜ}).card :=
          Finset.card_pos.mpr ⟨⟨v, hv_not⟩, Finset.mem_univ _⟩
        omega
      have hcard_ab := (h hxy).1.le_natCard
      change Gx.IsWpGraph p
      rw [eq_top_of_indepNum_eq_one (by omega : Gx.indepNum = 1)]
      exact isWpGraph_completeGraph (by omega : 1 ≤ p) (by omega)
    · have hk3 : 3 ≤ k := by omega
      have hα_x_ge2 : 2 ≤ Gx.indepNum := by omega
      have hne_Gx : Nonempty {y : V // y ∈ (G.closedNeighborSet x)ᶜ} :=
        (Nat.card_pos_iff.mp (by
          have := Gx.indepNum_le_homogNum.trans Gx.homogNum_le_natCard
          omega)).1
      rw [lemma_disconnected Gx (by omega : 1 ≤ p)]
      intro c
      classical
      have : Finite Gx.ConnectedComponent :=
        Finite.of_surjective Gx.connectedComponentMk (fun d ↦ ⟨d.out, d.out_eq⟩)
      have : Fintype Gx.ConnectedComponent := Fintype.ofFinite Gx.ConnectedComponent
      let C := Gx.induce c.supp
      have hC_α_pos : 1 ≤ C.indepNum := by
        obtain ⟨u₀, hu₀⟩ := c.nonempty_supp
        have hsing : C.IsIndepSet
            (({⟨u₀, hu₀⟩} : Finset {y : {w : V // w ∈ (G.closedNeighborSet x)ᶜ} //
              y ∈ c.supp}) : Set _) := by simp
        have hle := hsing.card_le_indepNum
        rw [Finset.card_singleton] at hle
        exact hle
      have hC_α_le : C.indepNum ≤ Gx.indepNum :=
        SimpleGraph.Embedding.indepNum_le (Embedding.induce c.supp : C ↪g Gx)
      have hGx_split : Gx.indepNum =
          C.indepNum + ∑ d ∈ Finset.univ.erase c, (Gx.induce d.supp).indepNum := by
        rw [indepNum_eq_sum_induce_of_no_cross Gx Gx
          (fun hne hadj ↦ hne (ConnectedComponent.sound (Adj.reachable hadj))),
          ← Finset.add_sum_erase Finset.univ (fun d ↦ (Gx.induce d.supp).indepNum)
            (Finset.mem_univ c)]
      by_cases hC_α1 : C.indepNum = 1
      · obtain ⟨u₀, hu₀⟩ := c.nonempty_supp
        obtain ⟨q⟩ := hconn.preconnected u₀.1 x
        have hex_edge : ∃ (u : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}) (y : V),
            u ∈ c.supp ∧ G.Adj x y ∧ G.Adj u.1 y := by
          have hwalk : ∀ {a b : V} (w : G.Walk a b), b = x →
              ∀ ha_not : a ∈ (G.closedNeighborSet x)ᶜ,
                (⟨a, ha_not⟩ : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.supp →
                ∃ (u : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}) (y : V),
                  u ∈ c.supp ∧ G.Adj x y ∧ G.Adj u.1 y := by
            intro a b w
            induction w with
            | nil => intro hbx ha_not _; exact (ha_not (Or.inl hbx)).elim
            | @cons u₁ z u₂ haz w' ihw =>
              intro hbx ha_not ha_c
              by_cases hz_not : z ∈ (G.closedNeighborSet x)ᶜ
              · have hadj_Gx : Gx.Adj ⟨u₁, ha_not⟩ ⟨z, hz_not⟩ := haz
                have hz_c :
                    (⟨z, hz_not⟩ : {y : V // y ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.supp :=
                  (ConnectedComponent.sound (Adj.reachable hadj_Gx).symm).trans ha_c
                exact ihw hbx hz_not hz_c
              · rw [Set.notMem_compl_iff] at hz_not
                have hzx : z ≠ x := by rintro rfl; exact ha_not (Or.inr haz.symm)
                rcases hz_not with rfl | hxz
                · exact (hzx rfl).elim
                · exact ⟨⟨u₁, ha_not⟩, z, ha_c, hxz, haz⟩
          exact hwalk q rfl u₀.2 hu₀
        obtain ⟨u'', y, hu''_c, hxy, hu''y⟩ := hex_edge
        obtain ⟨hWp_xy, hα_xy⟩ := h hxy
        let S_xy_c : Set {z : V // z ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} :=
          {z | ∃ hz : z.1 ∈ (G.closedNeighborSet x)ᶜ,
            (⟨z.1, hz⟩ : {w : V // w ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.supp}
        let S_xy_other : Set {z : V // z ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} :=
          {z | ∃ hz : z.1 ∈ (G.closedNeighborSet x)ᶜ,
            (⟨z.1, hz⟩ : {w : V // w ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.suppᶜ}
        have hcompl_eq : S_xy_cᶜ = S_xy_other := by
          ext z
          have hz_Gx : z.1 ∈ (G.closedNeighborSet x)ᶜ := by
            simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
            refine ⟨fun h' ↦ ?_, fun hxz ↦ z.2 (Or.inl hxz)⟩
            have hzy : G.Adj y z.1 := h'.symm ▸ hxy.symm
            exact z.2 (Or.inr hzy)
          change ¬ (∃ hz : z.1 ∈ (G.closedNeighborSet x)ᶜ,
              (⟨z.1, hz⟩ : {w : V // w ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.supp) ↔
            ∃ hz : z.1 ∈ (G.closedNeighborSet x)ᶜ,
              (⟨z.1, hz⟩ : {w : V // w ∈ (G.closedNeighborSet x)ᶜ}) ∈ c.suppᶜ
          exact ⟨fun hnot ↦ ⟨hz_Gx, fun hzc ↦ hnot ⟨hz_Gx, hzc⟩⟩,
            fun ⟨_, hnotc⟩ ⟨_, hzc⟩ ↦ hnotc hzc⟩
        have hno_edge_xy : ∀ u ∈ S_xy_c, ∀ w ∈ S_xy_cᶜ, ¬ (G.edgeLocalize x y).Adj u w := by
          intro u hu w hw hadj
          have hw' : w ∈ S_xy_other := by rw [← hcompl_eq]; exact hw
          rcases hu with ⟨hu1, hu2⟩
          rcases hw' with ⟨hw1, hw2⟩
          have hadj_Gx : Gx.Adj ⟨u.1, hu1⟩ ⟨w.1, hw1⟩ := hadj
          exact hw2 ((ConnectedComponent.sound (Adj.reachable hadj_Gx).symm).trans hu2)
        have hα_xy_le := indepNum_le_add_induce_compl (G.edgeLocalize x y) S_xy_c
        let emb_other : {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} //
            z ∈ S_xy_cᶜ} ↪ {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} //
            w ∈ c.suppᶜ} :=
          ⟨fun z ↦
            let hz : z.1 ∈ S_xy_other := hcompl_eq ▸ z.2
            ⟨⟨z.1.1, hz.choose⟩, hz.choose_spec⟩,
            fun z₁ z₂ h' ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h')))⟩
        have hα_other_le : ((G.edgeLocalize x y).induce S_xy_cᶜ).indepNum ≤
            (Gx.induce c.suppᶜ).indepNum :=
          SimpleGraph.Embedding.indepNum_le
            (⟨emb_other, Iff.rfl⟩ :
              (G.edgeLocalize x y).induce S_xy_cᶜ ↪g Gx.induce c.suppᶜ)
        rw [indepNum_induce_compl_eq_sum_erase Gx c] at hα_other_le
        have hα_xy_c_pos : 1 ≤ ((G.edgeLocalize x y).induce S_xy_c).indepNum := by omega
        have hcard_xy_c_pos : 1 ≤ Nat.card
            {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} // z ∈ S_xy_c} :=
          hα_xy_c_pos.trans
            (((G.edgeLocalize x y).induce S_xy_c).indepNum_le_homogNum.trans
              ((G.edgeLocalize x y).induce S_xy_c).homogNum_le_natCard)
        have hne_xy_c : Nonempty
            {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} // z ∈ S_xy_c} :=
          (Nat.card_pos_iff.mp hcard_xy_c_pos).1
        have hWp_xy_c : ((G.edgeLocalize x y).induce S_xy_c).IsWpGraph (p - 1) :=
          isWpGraph_induce_of_closed_union (by omega : 1 ≤ p - 1) hWp_xy S_xy_c
            fun u hu w hadj ↦ by
              by_contra hw_not
              exact hno_edge_xy u hu w hw_not hadj
        let emb_c : {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} // z ∈ S_xy_c} ↪
            {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} // w ∈ c.supp} :=
          ⟨fun z ↦ ⟨⟨z.1.1, z.2.choose⟩, z.2.choose_spec⟩,
            fun z₁ z₂ h' ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h')))⟩
        have hu''_not_range : ⟨u'', hu''_c⟩ ∉ Set.range emb_c := by
          rintro ⟨z, hz⟩
          have huz : z.1.1 = u''.1 := congrArg (fun w ↦ w.1.1) hz
          exact z.1.2 (Or.inr (huz ▸ hu''y.symm))
        have hcard_c_ge : p ≤ Nat.card {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} //
            w ∈ c.supp} := by
          have : Fintype {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} // z ∈ S_xy_c} :=
            Fintype.ofFinite _
          have : Fintype {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} // w ∈ c.supp} :=
            Fintype.ofFinite _
          have h1 : p - 1 ≤
              Nat.card {z : {w : V // w ∈ (G.neighborSet x ∪ G.neighborSet y)ᶜ} // z ∈ S_xy_c} :=
            hWp_xy_c.le_natCard
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h1
          rw [Nat.card_eq_fintype_card,
            ← Finset.card_univ
              (α := {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} // w ∈ c.supp})]
          have hsub : Finset.univ.map emb_c ⊆ Finset.univ.erase ⟨u'', hu''_c⟩ := by
            intro z hz
            rcases Finset.mem_map.mp hz with ⟨w, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨fun h' ↦ hu''_not_range ⟨w, h'⟩, Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)] at hle
          have hpos : 1 ≤ (Finset.univ :
              Finset {w : {u : V // u ∈ (G.closedNeighborSet x)ᶜ} // w ∈ c.supp}).card :=
            Finset.card_pos.mpr ⟨⟨u'', hu''_c⟩, Finset.mem_univ _⟩
          omega
        change C.IsWpGraph p
        rw [eq_top_of_indepNum_eq_one hC_α1]
        exact isWpGraph_completeGraph (by omega : 1 ≤ p) hcard_c_ge
      · have hC_α_gt1 : 1 < C.indepNum := by omega
        refine ih C.indepNum (by omega) C rfl hp
          (connected_induce_connectedComponent Gx c) hC_α_gt1 fun a b hab ↦ ?_
        have hab_Gx : Gx.Adj a.1 b.1 := hab
        have hab_G : G.Adj a.1.1 b.1.1 := hab
        obtain ⟨hWp_ab, hα_ab⟩ := h hab_G
        have : Nonempty {y : V // y ∈ (G.neighborSet a.1.1 ∪ G.neighborSet b.1.1)ᶜ} :=
          hWp_ab.nonempty
        let eComm := localizeVertexEdgeLocalizeIso (G := G) (x := x) (a := a.1) (b := b.1)
        have hα_ab_gt1 : 1 < (G.edgeLocalize a.1.1 b.1.1).indepNum := by omega
        have hWp_Gx_ab : (Gx.edgeLocalize a.1 b.1).IsWpGraph (p - 1) :=
          (eComm.symm.isWpGraph_iff (p - 1)).mp
            (hWp_ab.localizeVertex hα_ab_gt1 ⟨x, by
              simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
              exact ⟨fun hax ↦ a.1.2 (Or.inr hax.symm), fun hbx ↦ b.1.2 (Or.inr hbx.symm)⟩⟩)
        have hα_Gx_ab : (Gx.edgeLocalize a.1 b.1).indepNum = Gx.indepNum - 1 := by
          have hwc_ab : (G.edgeLocalize a.1.1 b.1.1).IsWellCovered :=
            (isWpGraph_one_iff_isWellCovered _).mp (hWp_ab.anti le_rfl (by omega))
          rw [indepNum_congr eComm, ((lemma_CP88a hα_ab_gt1).mp hwc_ab _).2, hα_ab]
          omega
        let S_c : Set {z : {y : V // y ∈ (G.closedNeighborSet x)ᶜ} //
            z ∈ (Gx.neighborSet a.1 ∪ Gx.neighborSet b.1)ᶜ} := {z | z.1 ∈ c.supp}
        have hno_edge : ∀ u ∈ S_c, ∀ w ∈ S_cᶜ, ¬ (Gx.edgeLocalize a.1 b.1).Adj u w := by
          intro u hu w hw hadj
          have hadj_Gx : Gx.Adj u.1 w.1 := hadj
          exact hw ((ConnectedComponent.sound (Adj.reachable hadj_Gx).symm).trans hu)
        have hα_split_le := indepNum_le_add_induce_compl (Gx.edgeLocalize a.1 b.1) S_c
        have hα_other_eq : ((Gx.edgeLocalize a.1 b.1).induce S_cᶜ).indepNum =
            (Gx.induce c.suppᶜ).indepNum := by
          refine le_antisymm ?_ ?_
          · let emb : {z // z ∈ S_cᶜ} ↪ {y // y ∈ c.suppᶜ} :=
              ⟨fun z ↦ ⟨z.1.1, z.2⟩, fun z₁ z₂ h' ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h'))⟩
            exact SimpleGraph.Embedding.indepNum_le
              (⟨emb, Iff.rfl⟩ : (Gx.edgeLocalize a.1 b.1).induce S_cᶜ ↪g Gx.induce c.suppᶜ)
          · let emb : {y // y ∈ c.suppᶜ} ↪ {z // z ∈ S_cᶜ} :=
              ⟨fun y ↦ ⟨⟨y.1, by
                simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
                refine ⟨fun hay ↦ y.2 ?_, fun hby ↦ y.2 ?_⟩
                · exact (ConnectedComponent.sound (Adj.reachable hay).symm).trans a.2
                · exact (ConnectedComponent.sound (Adj.reachable hby).symm).trans b.2⟩,
                y.2⟩,
                fun y₁ y₂ h' ↦ Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h'))⟩
            exact SimpleGraph.Embedding.indepNum_le
              (⟨emb, Iff.rfl⟩ : Gx.induce c.suppᶜ ↪g (Gx.edgeLocalize a.1 b.1).induce S_cᶜ)
        rw [indepNum_induce_compl_eq_sum_erase Gx c] at hα_other_eq
        let eC_ab : (C.edgeLocalize a b) ≃g (Gx.edgeLocalize a.1 b.1).induce S_c :=
          edgeLocalizeInduceComponentIso c (a := a) (b := b)
        have hC_ab_eq : (C.edgeLocalize a b).indepNum =
            ((Gx.edgeLocalize a.1 b.1).induce S_c).indepNum :=
          indepNum_congr eC_ab
        have hC_ab_α : (C.edgeLocalize a b).indepNum = C.indepNum - 1 := by
          have hle1 : (C.edgeLocalize a b).indepNum ≤ C.indepNum - 1 := by
            obtain ⟨I, hI⟩ := (C.edgeLocalize a b).maximumIndepSet_exists
            let IC : Finset {y : {w : V // w ∈ (G.closedNeighborSet x)ᶜ} // y ∈ c.supp} :=
              I.map ⟨Subtype.val, Subtype.val_injective⟩
            have ha_not : a ∉ IC := by
              simp only [IC, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro u _ hua
              have hab' : C.Adj b u.1 := hua.symm ▸ hab.symm
              exact u.2 (Or.inr hab')
            have hins : C.IsIndepSet ((insert a IC : Finset _) : Set _) := by
              intro u hu w hw huw
              simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
                Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, IC] at hu hw
              rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hw with rfl | ⟨w', hw', rfl⟩
              · exact (huw rfl).elim
              · exact fun h_aw ↦ w'.2 (Or.inl h_aw)
              · exact fun h_ua ↦ u'.2 (Or.inl h_ua.symm)
              · exact hI.isIndepSet hu' hw' (fun h' ↦ huw (congrArg Subtype.val h'))
            have hle := hins.card_le_indepNum
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_map,
              maximumIndepSet_card_eq_indepNum I hI] at hle
            omega
          have hge1 : C.indepNum - 1 ≤ (C.edgeLocalize a b).indepNum := by omega
          omega
        have hcard_Sc_pos : 1 ≤ Nat.card {z // z ∈ S_c} :=
          (by omega : 1 ≤ (C.edgeLocalize a b).indepNum).trans
            (hC_ab_eq.trans_le
              (((Gx.edgeLocalize a.1 b.1).induce S_c).indepNum_le_homogNum.trans
                ((Gx.edgeLocalize a.1 b.1).induce S_c).homogNum_le_natCard))
        have hne_Sc : Nonempty {z // z ∈ S_c} := (Nat.card_pos_iff.mp hcard_Sc_pos).1
        have hWp_Sc : ((Gx.edgeLocalize a.1 b.1).induce S_c).IsWpGraph (p - 1) :=
          isWpGraph_induce_of_closed_union (by omega : 1 ≤ p - 1) hWp_Gx_ab S_c
            fun u hu w hadj ↦ by
              by_contra hw_not
              exact hno_edge u hu w hw_not hadj
        exact ⟨(eC_ab.symm.isWpGraph_iff (p - 1)).mp hWp_Sc, hC_ab_α⟩

/-- Let $p \ge 2$ and let `G` be a connected finite graph with $\alpha(G) > 1$. If
$G_{ab} \in \mathbf{W}_{p-1}$ and $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$,
then $G \in \mathbf{W}_p$ and `G` is $\alpha$-critical. -/
theorem theorem_mthm1 {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p)
    (hconn : G.Connected) (hα : 1 < G.indepNum)
    (h : ∀ ⦃a b : V⦄, G.Adj a b →
      (G.edgeLocalize a b).IsWpGraph (p - 1) ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) :
    G.IsWpGraph p ∧ IsAlphaCritical G :=
  ⟨theorem_mthm1_aux G.indepNum G rfl hp hconn hα h,
    (lemma_Gab_critical G).mpr fun _ _ hab ↦ (h hab).2⟩

/-- Disconnected counterexample at $p = 2$: $G = K_2 \sqcup K_1$ on `Fin 3` is triangle-free and
locally triangle-free with $\alpha(G) = 2 > 1$, satisfies $G_{ab} \in \mathbf{W}_1$ and
$\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$, yet $G \notin \mathbf{W}_2$. -/
theorem not_theorem_mthm1_disconnected :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    G.CliqueFree 3 ∧ LocallyTriangleFree G ∧ 1 < G.indepNum ∧
      (∀ ⦃a b : Fin 3⦄, G.Adj a b →
        (G.edgeLocalize a b).IsWpGraph 1 ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) ∧
      ¬ G.IsWpGraph 2 := by
  intro G
  have hadj01 : G.Adj 0 1 := by simp [G]
  have hadj_iff : ∀ a b : Fin 3, G.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [G]
  have htf : G.CliqueFree 3 := fun t ht ↦ by
    have hcard3 : t.card = 3 := ht.2
    have hsub : t ⊆ ({0, 1} : Finset (Fin 3)) := fun x hx ↦ by
      rcases Finset.one_lt_card.mp (by omega : 1 < t.card) with ⟨y, hy, z, hz, hyz⟩
      by_cases hxy : x = y
      · subst hxy
        rcases (hadj_iff x z).mp (ht.1 hx hz hyz) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · rcases (hadj_iff x y).mp (ht.1 hx hy hxy) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hα_G : G.indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
      rw [← maximumIndepSet_card_eq_indepNum M hM]
      by_contra hgt
      have hcard3 : M.card = 3 := by
        have := Finset.card_le_univ M
        rw [Fintype.card_fin] at this; omega
      have huniv : M = Finset.univ := Finset.eq_univ_of_card M (by simpa using hcard3)
      exact hM.isIndepSet (huniv ▸ Finset.mem_univ (0 : Fin 3))
        (huniv ▸ Finset.mem_univ (1 : Fin 3)) (by decide) hadj01
    · have hind : G.IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro a ha b hb hab
        fin_cases a <;> fin_cases b
        all_goals simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Finset.coe_insert,
          Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq] at ha hb hab
        all_goals first | contradiction | rw [hadj_iff]; decide
      simpa using hind.card_le_indepNum
  refine ⟨htf, LocallyTriangleFree.of_cliqueFree_three htf, by omega, ?_, ?_⟩
  · intro a b hab
    have hcases := (hadj_iff a b).mp hab
    have hsub : Subsingleton {x : Fin 3 // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} := by
      refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases u <;> fin_cases w <;> simp [G] at hu hw ⊢
    have : Nonempty {x : Fin 3 // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨2, by simp [G]⟩⟩
    have hcard1 : Nat.card {x : Fin 3 // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} = 1 :=
      Nat.card_unique
    have htop_loc : G.edgeLocalize a b = ⊤ := by
      ext u w; rw [top_adj]
      exact ⟨fun h ↦ (G.edgeLocalize a b).ne_of_adj h, fun h ↦ (h (Subsingleton.elim u w)).elim⟩
    have hα_loc : (G.edgeLocalize a b).indepNum = 1 := by
      rw [htop_loc, ← cliqueNum_compl, compl_top, cliqueNum_bot]
    rw [htop_loc] at hα_loc ⊢
    exact ⟨isWpGraph_completeGraph le_rfl (by omega), by omega⟩
  · intro hW2
    apply hW2.not_isIsolated le_rfl (2 : Fin 3)
    intro y hy; rw [hadj_iff] at hy; rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h

private def sum_top_edgeLocalize_inl {n m : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).edgeLocalize (.inl i) (.inl j))
        ≃g (⊤ : SimpleGraph (Fin m)) := by
  let G := (⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))
  have hno_inl : ∀ k : Fin n,
      (.inl k : Fin n ⊕ Fin m) ∉ (G.neighborSet (.inl i) ∪ G.neighborSet (.inl j))ᶜ := by
    intro k hk
    simp only [G, Set.mem_compl_iff, Set.mem_union, mem_neighborSet, sum_adj, top_adj,
      not_or, not_ne_iff] at hk
    exact hne (hk.1.trans hk.2.symm)
  exact
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl k => False.elim (hno_inl k hx)
        | .inr k => k
      invFun := fun k ↦ ⟨.inr k, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | k
        · exact False.elim (hno_inl k hx)
        · rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨k | k, hx⟩ <;> rcases y with ⟨l | l, hy⟩
        · exact False.elim (hno_inl k hx)
        · exact False.elim (hno_inl k hx)
        · exact False.elim (hno_inl l hy)
        · simp }

private def sum_top_edgeLocalize_inr {n m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    (((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).edgeLocalize (.inr i) (.inr j))
        ≃g (⊤ : SimpleGraph (Fin n)) := by
  let G := (⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))
  have hno_inr : ∀ k : Fin m,
      (.inr k : Fin n ⊕ Fin m) ∉ (G.neighborSet (.inr i) ∪ G.neighborSet (.inr j))ᶜ := by
    intro k hk
    simp only [G, Set.mem_compl_iff, Set.mem_union, mem_neighborSet, sum_adj, top_adj,
      not_or, not_ne_iff] at hk
    exact hne (hk.1.trans hk.2.symm)
  exact
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl k => k
        | .inr k => False.elim (hno_inr k hx)
      invFun := fun k ↦ ⟨.inl k, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | k
        · rfl
        · exact False.elim (hno_inr k hx)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨k | k, hx⟩ <;> rcases y with ⟨l | l, hy⟩
        · simp
        · exact False.elim (hno_inr l hy)
        · exact False.elim (hno_inr k hx)
        · exact False.elim (hno_inr k hx) }

/-- Disconnected counterexample for every $p \ge 2$: $G = K_p \sqcup K_{p-1}$ contains an edge,
satisfies $\alpha(G) = 2 > 1$, has edge localizations $G_{ab} \in \mathbf{W}_{p-1}$ with
$\alpha(G_{ab}) = 1 = \alpha(G) - 1$ for every edge $ab \in E(G)$, yet $G \notin \mathbf{W}_p$. -/
theorem not_theorem_mthm1_disconnected_complete_disj {p : ℕ} (hp : 2 ≤ p) :
    let G : SimpleGraph (Fin p ⊕ Fin (p - 1)) :=
      (⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin (p - 1)))
    (∃ a b, G.Adj a b) ∧ 1 < G.indepNum ∧
      (∀ ⦃a b : Fin p ⊕ Fin (p - 1)⦄, G.Adj a b →
        (G.edgeLocalize a b).IsWpGraph (p - 1) ∧
          (G.edgeLocalize a b).indepNum = G.indepNum - 1) ∧
      ¬ G.IsWpGraph p := by
  intro G
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (p - 1)) := ⟨⟨0, by omega⟩⟩
  have hα_G : G.indepNum = 2 := by
    rw [show G = (⊤ : SimpleGraph (Fin p)) ⊕g (⊤ : SimpleGraph (Fin (p - 1))) from rfl,
      indepNum_sum, ← cliqueNum_compl, compl_top, cliqueNum_bot,
      ← cliqueNum_compl, compl_top, cliqueNum_bot]
  refine ⟨⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by simp [G]⟩, by omega, ?_, ?_⟩
  · intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · let e := sum_top_edgeLocalize_inl (m := p - 1) (by simpa [G] using hab)
      have hα_l : (G.edgeLocalize (.inl i) (.inl j)).indepNum = 1 := by
        rw [indepNum_congr e, ← cliqueNum_compl, compl_top, cliqueNum_bot]
      have hwp_l : (G.edgeLocalize (.inl i) (.inl j)).IsWpGraph (p - 1) :=
        (e.isWpGraph_iff (p - 1)).mpr (isWpGraph_completeGraph (by omega)
          (by simp [Nat.card_eq_fintype_card, Fintype.card_fin]))
      exact ⟨hwp_l, by omega⟩
    · simp [G] at hab
    · simp [G] at hab
    · let e := sum_top_edgeLocalize_inr (n := p) (by simpa [G] using hab)
      have hα_l : (G.edgeLocalize (.inr i) (.inr j)).indepNum = 1 := by
        rw [indepNum_congr e, ← cliqueNum_compl, compl_top, cliqueNum_bot]
      have hwp_l : (G.edgeLocalize (.inr i) (.inr j)).IsWpGraph (p - 1) :=
        (e.isWpGraph_iff (p - 1)).mpr (isWpGraph_completeGraph (by omega)
          (by simp [Nat.card_eq_fintype_card, Fintype.card_fin]))
      exact ⟨hwp_l, by omega⟩
  · intro hG
    let c₀ := G.connectedComponentMk (.inr ⟨0, by omega⟩)
    have hcomp := (lemma_disconnected G (by omega : 1 ≤ p)).mp hG c₀
    have hnot_inl : ∀ i : Fin p, Sum.inl i ∉ c₀.supp := fun i hx ↦ by
      obtain ⟨w⟩ := ConnectedComponent.exact hx
      have hwalk : ∀ {u v : Fin p ⊕ Fin (p - 1)}, G.Walk u v →
          (∃ a, u = .inl a) → ∃ b, v = .inl b := by
        intro u v r
        induction r with
        | nil => exact id
        | @cons u' z _ huz _ ih =>
          rintro ⟨a, rfl⟩
          rcases z with z' | z'
          · exact ih ⟨z', rfl⟩
          · simp [G] at huz
      exact absurd (hwalk w ⟨i, rfl⟩) (by rintro ⟨_, h⟩; cases h)
    let f : c₀.supp ↪ Fin (p - 1) :=
      ⟨fun ⟨x, hx⟩ ↦ match x with
          | .inl i => False.elim (hnot_inl i hx)
          | .inr k => k,
        fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
          rcases x with i | k <;> rcases y with j | l
          · exact False.elim (hnot_inl i hx)
          · exact False.elim (hnot_inl i hx)
          · exact False.elim (hnot_inl j hy)
          · dsimp only at hxy; exact Subtype.ext (congrArg Sum.inr hxy)⟩
    have hcard_le : Nat.card c₀.supp ≤ p - 1 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        Nat.card_le_card_of_injective f f.injective
    have hle := hcomp.le_natCard
    omega

/-- Disconnected triangle-free and locally triangle-free counterexample for every $p \ge 2$:
$G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`) satisfies `G.CliqueFree 3`,
`LocallyTriangleFree G`, `1 < G.indepNum`, vacuously satisfies the edge-localization conditions,
yet $G \notin \mathbf{W}_p$. -/
theorem not_theorem_mthm1_disconnected_bot {p : ℕ} (hp : 2 ≤ p) :
    let G : SimpleGraph (Fin 2) := ⊥
    G.CliqueFree 3 ∧ LocallyTriangleFree G ∧ 1 < G.indepNum ∧
      (∀ ⦃a b : Fin 2⦄, G.Adj a b →
        (G.edgeLocalize a b).IsWpGraph (p - 1) ∧
          (G.edgeLocalize a b).indepNum = G.indepNum - 1) ∧
      ¬ G.IsWpGraph p := by
  intro G
  have htf : G.CliqueFree 3 := cliqueFree_bot (by omega)
  have hα : G.indepNum = 2 := by
    rw [show G = (⊥ : SimpleGraph (Fin 2)) from rfl, ← cliqueNum_compl, compl_bot,
      cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨htf, LocallyTriangleFree.of_cliqueFree_three htf, by omega,
    fun _ _ hab ↦ False.elim hab, fun hG ↦ ?_⟩
  exact hG.not_isIsolated hp (0 : Fin 2) (fun _ hy ↦ hy)

end MainTheoremOne

/-! ### 3. Locally Triangle-Free and Triangle-Free Characterizations -/

section TriangleFreeCorollaries

variable {V : Type*}

private lemma isIndepSet_filter_eq_or_adj_of_cliqueFree_three {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {S : Set V} [Fintype {z : V // z ∈ S}]
    {u₀ v₀ : {z : V // z ∈ S}} (hu₀v₀ : (G.induce S).Adj u₀ v₀)
    [DecidablePred fun y : {z : V // z ∈ S} ↦ y = u₀ ∨ (G.induce S).Adj v₀ y] :
    (G.induce S).IsIndepSet
      ((Finset.univ.filter fun y : {z : V // z ∈ S} ↦
        y = u₀ ∨ (G.induce S).Adj v₀ y) : Set _) := by
  classical
  intro u hu w hw huw hadj
  rw [Finset.mem_coe, Finset.mem_filter] at hu hw
  have hno_tri : ∀ y : {z : V // z ∈ S}, ¬ ((G.induce S).Adj u₀ y ∧ (G.induce S).Adj v₀ y) := by
    rintro y ⟨huy, hvy⟩
    refine htf {u₀.1, v₀.1, y.1} ⟨fun p hp q hq hpq ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hu₀v₀
      · exact huy
      · exact hu₀v₀.symm
      · exact (hpq rfl).elim
      · exact hvy
      · exact huy.symm
      · exact hvy.symm
      · exact (hpq rfl).elim
    · have hu₀v₀_ne : u₀.1 ≠ v₀.1 := G.ne_of_adj hu₀v₀
      have hu₀y_ne : u₀.1 ≠ y.1 := G.ne_of_adj huy
      have hv₀y_ne : v₀.1 ≠ y.1 := G.ne_of_adj hvy
      rw [Finset.card_insert_of_notMem (by simp [hu₀v₀_ne, hu₀y_ne]),
        Finset.card_insert_of_notMem (by simp [hv₀y_ne]), Finset.card_singleton]
  rcases hu.2 with rfl | hvu <;> rcases hw.2 with rfl | hvw
  · exact huw rfl
  · exact hno_tri w ⟨hadj, hvw⟩
  · exact hno_tri u ⟨hadj.symm, hvu⟩
  · refine htf {v₀.1, u.1, w.1} ⟨fun p hp q hq hpq ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hvu
      · exact hvw
      · exact hvu.symm
      · exact (hpq rfl).elim
      · exact hadj
      · exact hvw.symm
      · exact hadj.symm
      · exact (hpq rfl).elim
    · have hv₀u_ne : v₀.1 ≠ u.1 := G.ne_of_adj hvu
      have hv₀w_ne : v₀.1 ≠ w.1 := G.ne_of_adj hvw
      have huw_ne : u.1 ≠ w.1 := G.ne_of_adj hadj
      rw [Finset.card_insert_of_notMem (by simp [hv₀u_ne, hv₀w_ne]),
        Finset.card_insert_of_notMem (by simp [huw_ne]), Finset.card_singleton]

private lemma isAlphaCritical_of_cliqueFree_three_of_isWpGraph_two [Finite V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) (hW2 : G.IsWpGraph 2) :
    IsAlphaCritical G := by
  classical
  rw [lemma_Gab_critical]
  intro a b hab
  have hle_sub : (G.edgeLocalize a b).indepNum ≤ G.indepNum - 1 := by
    obtain ⟨I, hI⟩ := (G.edgeLocalize a b).maximumIndepSet_exists
    let IG : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
    have ha_not : a ∉ IG := by
      simp only [IG, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro u _ hua
      have hab' : G.Adj b u.1 := hua.symm ▸ hab.symm
      exact u.2 (Or.inr hab')
    have hins : G.IsIndepSet ((insert a IG : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, IG] at hx hy
      rcases hx with rfl | ⟨u, hu, rfl⟩ <;> rcases hy with rfl | ⟨w, hw, rfl⟩
      · exact (hxy rfl).elim
      · exact fun h_aw ↦ w.2 (Or.inl h_aw)
      · exact fun h_ua ↦ u.2 (Or.inl h_ua.symm)
      · exact hI.isIndepSet hu hw (fun h' ↦ hxy (congrArg Subtype.val h'))
    have hle := hins.card_le_indepNum
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_map,
      maximumIndepSet_card_eq_indepNum I hI] at hle
    have hα_pos : 1 ≤ G.indepNum :=
      (by simp : G.IsIndepSet (({a} : Finset V) : Set V)).card_le_indepNum
    omega
  refine le_antisymm hle_sub ?_
  by_contra hlt
  obtain ⟨I, hI⟩ := (G.edgeLocalize a b).maximumIndepSet_exists
  let IG : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have hIG_ind : G.IsIndepSet (IG : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
      IG] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨w, hw, rfl⟩
    exact hI.isIndepSet hu hw (fun h' ↦ hxy (congrArg Subtype.val h'))
  have hIG_card : IG.card = (G.edgeLocalize a b).indepNum := by
    rw [Finset.card_map, maximumIndepSet_card_eq_indepNum I hI]
  have hIG_lt : IG.card < G.indepNum := by omega
  let GI := G.localize (IG : Set V)
  obtain ⟨hGI_w2, hGI_α, -⟩ := lemma_key2_b hW2 hIG_ind hIG_lt
  change GI.IsWpGraph 2 at hGI_w2
  change GI.indepNum + IG.card = G.indepNum at hGI_α
  have hGI_α_ge2 : 2 ≤ GI.indepNum := by omega
  have ha_loc : a ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_or, not_exists, not_and, IG]
    refine ⟨fun u _ hua ↦ ?_, ?_⟩
    · have hab' : G.Adj b u.1 := hua.symm ▸ hab.symm
      exact u.2 (Or.inr hab')
    · rintro _ ⟨u, _, rfl⟩ hua
      exact u.2 (Or.inl hua.symm)
  have hb_loc : b ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_or, not_exists, not_and, IG]
    refine ⟨fun u _ hub ↦ ?_, ?_⟩
    · have hab' : G.Adj a u.1 := hub.symm ▸ hab
      exact u.2 (Or.inl hab')
    · rintro _ ⟨u, _, rfl⟩ hub
      exact u.2 (Or.inr hub.symm)
  let a' : {y : V // y ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} := ⟨a, ha_loc⟩
  let b' : {y : V // y ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} := ⟨b, hb_loc⟩
  have ha'b' : GI.Adj a' b' := hab
  have hno_tri : ∀ y : {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ},
      ¬ (GI.Adj a' y ∧ GI.Adj b' y) := by
    rintro y ⟨hay, hby⟩
    refine htf {a, b, y.1} ⟨fun u hu w hw huw ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact (huw rfl).elim
      · exact hab
      · exact hay
      · exact hab.symm
      · exact (huw rfl).elim
      · exact hby
      · exact hay.symm
      · exact hby.symm
      · exact (huw rfl).elim
    · have ha_ne_y : a ≠ y.1 := G.ne_of_adj hay
      have hb_ne_y : b ≠ y.1 := G.ne_of_adj hby
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, ha_ne_y]),
        Finset.card_insert_of_notMem (by simp [hb_ne_y]), Finset.card_singleton]
  have hall_adj : ∀ y : {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ},
      y = a' ∨ y = b' ∨ GI.Adj a' y ∨ GI.Adj b' y := by
    intro y
    by_cases hya : y = a'
    · exact Or.inl hya
    · by_cases hyb : y = b'
      · exact Or.inr (Or.inl hyb)
      · by_cases hadj_a : GI.Adj a' y
        · exact Or.inr (Or.inr (Or.inl hadj_a))
        · by_cases hadj_b : GI.Adj b' y
          · exact Or.inr (Or.inr (Or.inr hadj_b))
          · exfalso
            have hy_ab : y.1 ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ := by
              simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
              exact ⟨hadj_a, hadj_b⟩
            have hy_not_I : (⟨y.1, hy_ab⟩ :
                {z : V // z ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ}) ∉ I := by
              intro hyI
              exact y.2 ((G.mem_setClosedNeighborSet _ _).mpr
                (Or.inl (Finset.mem_map.mpr ⟨⟨y.1, hy_ab⟩, hyI, rfl⟩)))
            let I' := insert (⟨y.1, hy_ab⟩ :
              {z : V // z ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ}) I
            have hI'_ind : (G.edgeLocalize a b).IsIndepSet (I' : Set _) := by
              intro u hu w hw huw
              rw [Finset.coe_insert, Set.mem_insert_iff] at hu hw
              rcases hu with rfl | hu <;> rcases hw with rfl | hw
              · exact (huw rfl).elim
              · exact fun hyw : G.Adj y.1 w.1 ↦
                  y.2 ((G.mem_setClosedNeighborSet _ _).mpr
                    (Or.inr ⟨w.1, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hyw.symm⟩))
              · exact fun huy : G.Adj u.1 y.1 ↦
                  y.2 ((G.mem_setClosedNeighborSet _ _).mpr
                    (Or.inr ⟨u.1, Finset.mem_map.mpr ⟨u, hu, rfl⟩, huy⟩))
              · exact hI.isIndepSet hu hw huw
            have hle' := hI'_ind.card_le_indepNum
            rw [Finset.card_insert_of_notMem hy_not_I,
              maximumIndepSet_card_eq_indepNum I hI] at hle'
            omega
  have : Fintype {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} := Fintype.ofFinite _
  let X := Finset.univ.filter fun y : {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} ↦
    y = a' ∨ GI.Adj b' y
  let Y := Finset.univ.filter fun y : {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} ↦
    y = b' ∨ GI.Adj a' y
  have hX_ind : GI.IsIndepSet (X : Set _) :=
    isIndepSet_filter_eq_or_adj_of_cliqueFree_three htf ha'b'
  have hY_ind : GI.IsIndepSet (Y : Set _) :=
    isIndepSet_filter_eq_or_adj_of_cliqueFree_three htf ha'b'.symm
  have hXY_union : X ∪ Y = Finset.univ := by
    ext y
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hall_adj y with rfl | rfl | ha_y | hb_y
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ha_y)
    · exact Or.inl (Or.inr hb_y)
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro y hyX hyY
    rw [Finset.mem_filter] at hyX hyY
    rcases hyX.2 with hya' | hby <;> rcases hyY.2 with hyb' | hay
    · exact ha'b'.ne (hya'.symm.trans hyb')
    · rw [hya'] at hay
      exact GI.loopless.irrefl a' hay
    · rw [hyb'] at hby
      exact GI.loopless.irrefl b' hby
    · exact hno_tri y ⟨hay, hby⟩
  have hcard_GI : Nat.card {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} =
      2 * GI.indepNum := by
    have h1 := lemma_lem_key_a_le hGI_w2
    have h2 : X.card + Y.card =
        Nat.card {z : V // z ∈ (G.setClosedNeighborSet (IG : Set V))ᶜ} := by
      rw [← Finset.card_union_of_disjoint hXY_disj, hXY_union, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
    have hX_le := hX_ind.card_le_indepNum
    have hY_le := hY_ind.card_le_indepNum
    omega
  obtain ⟨f, hf⟩ := (lemma_lem_key_a_eq hGI_w2).mp hcard_GI
  let k_other : Fin GI.indepNum := ⟨1 - (f a').1.1, by omega⟩
  have hk_ne : k_other ≠ (f a').1 := by
    intro h
    have := congrArg Fin.val h
    dsimp only [k_other] at this
    omega
  have hfb_eq : (f b').1 = (f a').1 := ((hf a' b').mp ha'b').1.symm
  let u := f.symm (k_other, 0)
  have hfu : f u = (k_other, 0) := f.apply_symm_apply _
  rcases hall_adj u with hua' | hub' | ha_u | hb_u
  · rw [hua'] at hfu
    exact hk_ne (congrArg Prod.fst hfu).symm
  · rw [hub'] at hfu
    exact hk_ne ((congrArg Prod.fst hfu).symm.trans hfb_eq)
  · exact hk_ne (((hf a' u).mp ha_u).1.trans (congrArg Prod.fst hfu)).symm
  · exact hk_ne ((((hf b' u).mp hb_u).1.trans (congrArg Prod.fst hfu)).symm.trans hfb_eq)

private lemma corollary_locally_triangleFree_backward_aux :
    ∀ (k : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℕ},
      G.indepNum = k → 2 ≤ p → 1 < G.indepNum → LocallyTriangleFree G →
      G.IsWpGraph p → IsAlphaCritical G →
      ∀ ⦃a b : V⦄, G.Adj a b → (G.edgeLocalize a b).IsWpGraph (p - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ G p hk hp hα hltf hG hcrit a b hab
    have : Nonempty V := hG.nonempty
    have hwc : G.IsWellCovered :=
      (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl (by omega))
    have hα_ab : (G.edgeLocalize a b).indepNum = G.indepNum - 1 :=
      ((lemma_Gab_critical G).mp hcrit) hab
    by_cases hk2 : k = 2
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      let Gv := G.localizeVertex v₀
      have hGv_wp : Gv.IsWpGraph p := lemma_key2_a hG hα v₀
      have hGv_α : Gv.indepNum = 1 := by
        have h1 := ((lemma_CP88a hα).mp hwc v₀).2
        change Gv.indepNum = G.indepNum - 1 at h1
        omega
      have hGv_tf : Gv.CliqueFree 3 := hltf v₀
      have hGv_card_le2 : Nat.card {y : V // y ∈ (G.closedNeighborSet v₀)ᶜ} ≤ 2 := by
        classical
        have : Fintype {y : V // y ∈ (G.closedNeighborSet v₀)ᶜ} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        by_contra hgt
        obtain ⟨S, _, hS_card⟩ :=
          Finset.exists_subset_card_eq
            (s := (Finset.univ : Finset {y : V // y ∈ (G.closedNeighborSet v₀)ᶜ}))
            (n := 3) (by rw [Finset.card_univ]; omega)
        refine hGv_tf S ⟨fun u hu w hw huw ↦ ?_, hS_card⟩
        by_contra hnot
        have hind2 : Gv.IsIndepSet
            (({u, w} : Finset {y : V // y ∈ (G.closedNeighborSet v₀)ᶜ}) : Set _) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hnot
          · exact fun h' ↦ hnot h'.symm
          · exact (hxy rfl).elim
        have hle2 := hind2.card_le_indepNum
        rw [Finset.card_pair huw, hGv_α] at hle2
        omega
      have hp_eq2 : p = 2 := by
        have hle_p := hGv_wp.le_natCard
        omega
      subst hp_eq2
      have hGab_card_pos : 1 ≤ Nat.card {y : V // y ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} := by
        have := (G.edgeLocalize a b).indepNum_le_homogNum.trans
          (G.edgeLocalize a b).homogNum_le_natCard
        omega
      rw [eq_top_of_indepNum_eq_one (by omega : (G.edgeLocalize a b).indepNum = 1)]
      exact isWpGraph_completeGraph le_rfl hGab_card_pos
    · have hk3 : 3 ≤ k := by omega
      have hα_ab_ge2 : 2 ≤ (G.edgeLocalize a b).indepNum := by omega
      rw [theorem_mth1 (G.edgeLocalize a b) (by omega : 1 ≤ p - 1) hα_ab_ge2]
      intro x
      have hx_not_a : x.1 ≠ a := fun h ↦ x.2 (Or.inr (h.symm ▸ hab.symm))
      have hx_not_b : x.1 ≠ b := fun h ↦ x.2 (Or.inl (h.symm ▸ hab))
      have hx_not_adj_a : ¬ G.Adj x.1 a := fun h ↦ x.2 (Or.inl h.symm)
      have hx_not_adj_b : ¬ G.Adj x.1 b := fun h ↦ x.2 (Or.inr h.symm)
      have ha_loc : a ∈ (G.closedNeighborSet x.1)ᶜ := by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
        exact ⟨hx_not_a.symm, hx_not_adj_a⟩
      have hb_loc : b ∈ (G.closedNeighborSet x.1)ᶜ := by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
        exact ⟨hx_not_b.symm, hx_not_adj_b⟩
      let Gx := G.localizeVertex x.1
      let a' : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} := ⟨a, ha_loc⟩
      let b' : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} := ⟨b, hb_loc⟩
      have hGx_wp : Gx.IsWpGraph p := lemma_key2_a hG hα x.1
      have hGx_α : Gx.indepNum = G.indepNum - 1 := ((lemma_CP88a hα).mp hwc x.1).2
      have hGx_tf : Gx.CliqueFree 3 := hltf x.1
      have hGx_ltf : LocallyTriangleFree Gx := LocallyTriangleFree.of_cliqueFree_three hGx_tf
      have hGx_crit : IsAlphaCritical Gx :=
        isAlphaCritical_of_cliqueFree_three_of_isWpGraph_two hGx_tf
          (hGx_wp.anti (by omega) hp)
      have hGx_ab_wp : (Gx.edgeLocalize a' b').IsWpGraph (p - 1) :=
        ih Gx.indepNum (by omega) Gx rfl hp (by omega) hGx_ltf hGx_wp hGx_crit hab
      have hGx_ab_α : (Gx.edgeLocalize a' b').indepNum = Gx.indepNum - 1 :=
        ((lemma_Gab_critical Gx).mp hGx_crit) hab
      let eComm := localizeVertexEdgeLocalizeIso (G := G) (x := x.1) (a := a') (b := b')
      refine ⟨(eComm.isWpGraph_iff (p - 1)).mp hGx_ab_wp, ?_⟩
      rw [indepNum_congr eComm.symm, hGx_ab_α, hGx_α, hα_ab]

/-- Locally triangle-free characterization: let $p \ge 2$ and let `G` be a connected locally
triangle-free finite graph with $\alpha(G) > 1$. Then $G_{ab} \in \mathbf{W}_{p-1}$ and
$\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$ if and only if $G \in \mathbf{W}_p$
and `G` is $\alpha$-critical. -/
theorem corollary_locally_triangleFree [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p)
    (hconn : G.Connected) (hα : 1 < G.indepNum) (hltf : LocallyTriangleFree G) :
    (∀ ⦃a b : V⦄, G.Adj a b →
      (G.edgeLocalize a b).IsWpGraph (p - 1) ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) ↔
      G.IsWpGraph p ∧ IsAlphaCritical G := by
  constructor
  · exact theorem_mthm1 G hp hconn hα
  · rintro ⟨hG, hcrit⟩ a b hab
    exact ⟨corollary_locally_triangleFree_backward_aux G.indepNum G rfl hp hα hltf hG hcrit hab,
      ((lemma_Gab_critical G).mp hcrit) hab⟩

/-- Triangle-free characterization: let $p \ge 2$ and let `G` be a connected triangle-free finite
graph with $\alpha(G) > 1$. Then $G_{ab} \in \mathbf{W}_{p-1}$ and
$\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$ if and only if
$G \in \mathbf{W}_p$. -/
theorem corollary_triangleFree [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p)
    (hconn : G.Connected) (hα : 1 < G.indepNum) (htf : G.CliqueFree 3) :
    (∀ ⦃a b : V⦄, G.Adj a b →
      (G.edgeLocalize a b).IsWpGraph (p - 1) ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1) ↔
      G.IsWpGraph p := by
  rw [corollary_locally_triangleFree G hp hconn hα (LocallyTriangleFree.of_cliqueFree_three htf)]
  exact ⟨fun h ↦ h.1, fun hG ↦
    ⟨hG, isAlphaCritical_of_cliqueFree_three_of_isWpGraph_two htf (hG.anti (by omega) hp)⟩⟩

end TriangleFreeCorollaries

end Papers.arxiv_2509_03847
