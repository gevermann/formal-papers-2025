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

public import Papers.arxiv_2508_12804.MaChenTrees
public import Papers.arxiv_2508_12804.PayanXuong

/-!
# Leaf-Count Upper Bounds on $\gamma_d$ and $\gamma_d^1$ in Terms of $n - \ell$

Formalization of the Section 4 remarks (`L512`, `L553`), Theorem
`thm:trees-upper-bound-leaves-gamma_d^1`, and Corollary `cor:trees-upper-bound-leaves-gamma_d^0`
of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `distDomNum_one_le_card_sub_leafSet`, `distDomNum_one_eq_card_sub_leafSet_iff`:
  $\gamma_1(T) \le n - \ell$ for trees of order $n \ge 3$, with equality iff every vertex is a
  leaf or a support vertex (`L512`).
- `corona_pathCorona_one_indepDistDomNum`: $(H \circ P_1) \circ \overline{K_r}$ ($r \ge 2$)
  satisfies $\gamma_1^1(T) = (1 + r) |V(H)| > 2 |V(H)| = n - \ell$ (`L512`).
- `mul_indepDistDomNum_le_card_sub_leafSet`, `mul_indepDistDomNum_eq_card_sub_leafSet_iff`:
  Theorem `thm:trees-upper-bound-leaves-gamma_d^1` — $d \gamma_d^1(T) \le n - \ell$ for
  $n - \ell \ge d \ge 2$, with equality iff $T \in \mathcal{F}_d$.
- `exists_tree_card_sub_leafSet_lt_and_indepDistDomNum_gt`: necessity of $n - \ell \ge d$ (`L553`).
- `mul_distDomNum_le_card_sub_leafSet`, `mul_distDomNum_eq_card_sub_leafSet_iff`:
  Corollary `cor:trees-upper-bound-leaves-gamma_d^0` — $d \gamma_d(T) \le n - \ell$ for
  $n - \ell \ge d \ge 2$, with equality iff $T \in \mathcal{F}_d'$.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Section 4 Opening Remarks (`L512`) -/

section DomOneLeafRemarks

private lemma eq_or_adj_of_edist_le_one' {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≤ 1) : u = v ∨ G.Adj u v := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
  have hlen : w.length ≤ 1 := by exact_mod_cast (hw.symm ▸ h)
  cases w with
  | nil => exact Or.inl rfl
  | @cons _ b _ hab q =>
      cases q with
      | nil => exact Or.inr hab
      | cons _ _ => simp at hlen

/-- **Section 4 Remark (`L512`)**: for any finite tree $T$ of order $n \ge 3$ with $\ell$ leaves,
the non-leaves dominate $T$, giving $\gamma_1(T) \le n - \ell$. -/
theorem distDomNum_one_le_card_sub_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    T.distDomNum 1 ≤ Fintype.card V - T.leafSet.ncard := by
  classical
  let S : Finset V := Finset.univ \ T.leafFinset
  have hdom : T.IsDistDominatingSet 1 (S : Set V) := fun v ↦ by
    by_cases hv : v ∈ T.leafFinset
    · have hvl : T.IsLeaf v := mem_leafFinset.mp hv
      obtain ⟨p, hvp, huniq⟩ := hvl
      have hp_nl : T.IsNonLeaf p :=
        hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using hn) hvp.symm ⟨p, hvp, huniq⟩
      refine ⟨p, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩),
        (edist_eq_one_iff_adj.mpr hvp).le⟩
      rw [mem_leafFinset]
      exact hp_nl.not_isLeaf
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩), by simp⟩
  have hcard : S.card = Fintype.card V - T.leafSet.ncard := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      T.card_leafFinset_eq_ncard_leafSet]
  exact (distDomNum_le_of_isDistDominatingSet hdom).trans_eq hcard

/-- **Section 4 Remark (`L512`)**: for a finite tree $T$ of order $n \ge 3$ with $\ell$ leaves,
$\gamma_1(T) = n - \ell$ if and only if every vertex of $T$ is either a leaf or a support vertex.
-/
theorem distDomNum_one_eq_card_sub_leafSet_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    T.distDomNum 1 = Fintype.card V - T.leafSet.ncard ↔
      ∀ v : V, T.IsLeaf v ∨ T.IsSupportVertex v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let NL : Finset V := Finset.univ \ T.leafFinset
  have hNL_card : NL.card = Fintype.card V - T.leafSet.ncard := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      T.card_leafFinset_eq_ncard_leafSet]
  constructor
  · intro heq u
    by_contra hno
    rw [not_or] at hno
    obtain ⟨hu_not_leaf, hu_not_supp⟩ := hno
    have hu_mem : u ∈ NL := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h ↦ hu_not_leaf (mem_leafFinset.mp h)⟩
    let S : Finset V := NL.erase u
    have hdom : T.IsDistDominatingSet 1 (S : Set V) := fun z ↦ by
      by_cases hzu : z = u
      · subst hzu
        have hu_nl : T.IsNonLeaf z := (isNonLeaf_iff_not_isLeaf hT.connected).mpr hu_not_leaf
        obtain ⟨a, ha, _, _, _⟩ := isNonLeaf_iff.mp hu_nl
        have ha_not_leaf : ¬ T.IsLeaf a := fun hal ↦
          hu_not_supp (isSupportVertex_iff.mpr ⟨a, ha, hal⟩)
        refine ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha.ne.symm, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h ↦ ha_not_leaf (mem_leafFinset.mp h)⟩⟩),
          (edist_eq_one_iff_adj.mpr ha).le⟩
      · by_cases hzl : T.IsLeaf z
        · obtain ⟨p, hzp, huniq⟩ := hzl
          have hp_nl : T.IsNonLeaf p :=
            hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using hn) hzp.symm ⟨p, hzp, huniq⟩
          have hp_ne : p ≠ u := fun h ↦ by
            subst h
            exact hu_not_supp (isSupportVertex_iff.mpr ⟨z, hzp.symm, ⟨p, hzp, huniq⟩⟩)
          refine ⟨p, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun h ↦ hp_nl.not_isLeaf (mem_leafFinset.mp h)⟩⟩),
            (edist_eq_one_iff_adj.mpr hzp).le⟩
        · have hz_mem : z ∈ S := Finset.mem_erase.mpr ⟨hzu, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun h ↦ hzl (mem_leafFinset.mp h)⟩⟩
          exact ⟨z, Finset.mem_coe.mpr hz_mem, by simp⟩
    have hScard : S.card = NL.card - 1 := Finset.card_erase_of_mem hu_mem
    have hpos : 1 ≤ NL.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hle := distDomNum_le_of_isDistDominatingSet hdom
    omega
  · intro hall
    have hupper := distDomNum_one_le_card_sub_leafSet hT hn
    obtain ⟨D, hD, hDcard⟩ := T.exists_isDistDominatingSet_card_eq_distDomNum 1
    have hleaf_of : ∀ v : NL, ∃ l : V, T.Adj v.1 l ∧ T.IsLeaf l := fun v ↦ by
      have hv_not_leaf : ¬ T.IsLeaf v.1 := fun h ↦
        (Finset.mem_sdiff.mp v.2).2 (mem_leafFinset.mpr h)
      exact isSupportVertex_iff.mp ((hall v.1).resolve_left hv_not_leaf)
    let leafOf : NL → V := fun v ↦ (hleaf_of v).choose
    have hleaf_spec : ∀ v : NL, T.Adj v.1 (leafOf v) ∧ T.IsLeaf (leafOf v) := fun v ↦
      (hleaf_of v).choose_spec
    let B : NL → Finset V := fun v ↦ D.filter fun z ↦ z = v.1 ∨ z = leafOf v
    have hB_pos : ∀ v : NL, 1 ≤ (B v).card := fun v ↦ by
      obtain ⟨z, hzD, hdz⟩ := hD (leafOf v)
      refine Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzD, ?_⟩⟩
      rcases eq_or_adj_of_edist_le_one' hdz with rfl | hadj
      · exact Or.inr rfl
      · exact Or.inl ((hleaf_spec v).2.eq_of_adj hadj (hleaf_spec v).1.symm)
    have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset NL) B := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨_, h₁⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, h₂⟩ := Finset.mem_filter.mp hz₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
      · exact hne (Subtype.ext h)
      · exact (Finset.mem_sdiff.mp v₁.2).2 (mem_leafFinset.mpr (h ▸ (hleaf_spec v₂).2))
      · exact (Finset.mem_sdiff.mp v₂.2).2 (mem_leafFinset.mpr (h ▸ (hleaf_spec v₁).2))
      · have heq : v₁.1 = v₂.1 :=
          (hleaf_spec v₁).2.eq_of_adj (hleaf_spec v₁).1.symm (h ▸ (hleaf_spec v₂).1.symm)
        exact hne (Subtype.ext heq)
    have hlower : NL.card ≤ D.card := by
      calc NL.card = Fintype.card NL := (Fintype.card_coe NL).symm
        _ = ∑ _v : NL, 1 := by simp
        _ ≤ ∑ v : NL, (B v).card := Finset.sum_le_sum fun v _ ↦ hB_pos v
        _ = (Finset.univ.biUnion B).card :=
            (Finset.card_biUnion
              (fun a _ b _ h ↦ hB_disj (Finset.mem_univ a) (Finset.mem_univ b) h)).symm
        _ ≤ D.card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ D)
    omega

/-- **Section 4 Remark (`L512`)**: taking $T' = H \circ P_1 \in \mathcal{T}_1$ ($H$ a tree of
order $m$) and attaching $r \ge 2$ pendant leaves to every vertex of $T'$ via `SimpleGraph.corona`
gives a tree $T = T' \circ \overline{K_r}$ with $n - \ell = 2m < (1 + r)m = \gamma_1^1(T)$. -/
theorem corona_pathCorona_one_indepDistDomNum {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : H.IsTree) {r : ℕ} (hr : 2 ≤ r) :
    let T := (pathCorona H 1).corona (⊥ : SimpleGraph (Fin r))
    T.IsTree ∧
      Fintype.card ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) - T.leafSet.ncard =
        2 * Fintype.card V ∧
      T.indepDistDomNum 1 = (1 + r) * Fintype.card V ∧
      (1 ≤ Fintype.card V →
        Fintype.card ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) - T.leafSet.ncard <
          T.indepDistDomNum 1) := by
  classical
  let T' := pathCorona H 1
  let T := T'.corona (⊥ : SimpleGraph (Fin r))
  have hT'_tree : T'.IsTree := isTree_pathCorona hH 1
  have hT_tree : T.IsTree := hT'_tree.corona_bot (Fin r)
  have hleaf_set : T.leafFinset =
      Finset.univ.image (Sum.inr : (V ⊕ (V × Fin 1)) × Fin r → _) := by
    ext z
    rw [mem_leafFinset, Finset.mem_image]
    constructor
    · intro hz
      rcases z with x | ⟨x, k⟩
      · have hy : ∃ y, T'.Adj x y := by
          rcases x with u | ⟨u, i⟩
          · exact ⟨.inr (u, 0), pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩⟩
          · exact ⟨.inl u, pathCorona_adj_inr_inl.mpr ⟨rfl, congrArg Fin.val (Fin.eq_zero i)⟩⟩
        obtain ⟨y, hxy⟩ := hy
        have h2 : 2 ≤ (T.neighborFinset (.inl x)).card :=
          Finset.one_lt_card.mpr ⟨.inl y, by simp [T, corona_adj_inl_inl.mpr hxy],
            .inr (x, ⟨0, by omega⟩), by simp [T, corona_adj_inl_inr], by simp⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        rw [isLeaf_iff_degree_eq_one] at hz
        omega
      · exact ⟨(x, k), Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨x, k⟩, _, rfl⟩
      refine ⟨.inl x, corona_adj_inr_inl.mpr rfl, fun w hw ↦ ?_⟩
      rcases w with y | ⟨y, k'⟩
      · exact congrArg Sum.inl (corona_adj_inr_inl.mp hw).symm
      · exact False.elim (corona_adj_inr_inr.mp hw).2
  have hleaf_ncard : T.leafSet.ncard = 2 * Fintype.card V * r := by
    rw [← T.card_leafFinset_eq_ncard_leafSet, hleaf_set,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, mul_one]
    ring
  have hcard_total :
      Fintype.card ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) =
        2 * Fintype.card V * (1 + r) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one]
    ring
  have hdiff :
      Fintype.card ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) - T.leafSet.ncard =
        2 * Fintype.card V := by
    rw [hcard_total, hleaf_ncard]
    have hmul : 2 * Fintype.card V * (1 + r) = 2 * Fintype.card V + 2 * Fintype.card V * r := by
      ring
    omega
  have hind_eq : T.indepDistDomNum 1 = (1 + r) * Fintype.card V := by
    refine le_antisymm ?_ ?_
    · let S₁ : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
        Finset.univ.image fun u : V ↦ .inl (.inr (u, 0))
      let S₂ : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
        Finset.univ.image fun uk : V × Fin r ↦ .inr (.inl uk.1, uk.2)
      let S := S₁ ∪ S₂
      have hind : T.IsIndepSet (S : Set _) := by
        rintro a ha b hb hne hadj
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_union, Set.mem_range, S, S₁, S₂] at ha hb
        rcases ha with ⟨u, rfl⟩ | ⟨⟨u, k₁⟩, rfl⟩ <;>
          rcases hb with ⟨v, rfl⟩ | ⟨⟨v, k₂⟩, rfl⟩
        · have h := (pathCorona_adj_inr_inr.mp (corona_adj_inl_inl.mp hadj)).2
          rw [pathGraph_adj] at h
          omega
        · cases (corona_adj_inl_inr.mp hadj)
        · cases (corona_adj_inr_inl.mp hadj)
        · exact (corona_adj_inr_inr.mp hadj).2
      have hdom : T.IsDistDominatingSet 1 (S : Set _) := fun z ↦ by
        rcases z with (u | ⟨u, i⟩) | ⟨x, k⟩
        · let k₀ : Fin r := ⟨0, by omega⟩
          refine ⟨.inr (.inl u, k₀), Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (u, k₀)))), ?_⟩
          exact (edist_eq_one_iff_adj.mpr (by simp [T])).le
        · rw [Fin.eq_zero i]
          exact ⟨.inl (.inr (u, 0)), Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ u))), by simp⟩
        · rcases x with u | ⟨u, i⟩
          · exact ⟨.inr (.inl u, k), Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ (u, k)))), by simp⟩
          · rw [Fin.eq_zero i]
            exact ⟨.inl (.inr (u, 0)), Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ u))),
              (edist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)).le⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image, Finset.mem_univ, true_and, S₁, S₂] at hx₁ hx₂
        obtain ⟨_, rfl⟩ := hx₁
        obtain ⟨_, heq⟩ := hx₂
        cases heq
      have hS_card : S.card = (1 + r) * Fintype.card V := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_image_of_injective _ (fun a b h ↦ by
            simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
            exact Prod.ext h.1 h.2),
          Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hS_card
    · obtain ⟨D, hD, hcard⟩ :=
        T.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos le_rfl
      rw [← hcard]
      let B : V → Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) := fun u ↦
        D.filter fun z ↦ z = .inl (.inl u) ∨ z = .inl (.inr (u, 0)) ∨
          (∃ k : Fin r, z = .inr (.inl u, k)) ∨ (∃ k : Fin r, z = .inr (.inr (u, 0), k))
      have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset V) B := by
        intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hzu hzv
        obtain ⟨_, hu'⟩ := Finset.mem_filter.mp hzu
        obtain ⟨_, hv'⟩ := Finset.mem_filter.mp hzv
        rcases hu' with rfl | rfl | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
          rcases hv' with heq | heq | ⟨k₂, heq⟩ | ⟨k₂, heq⟩ <;> simp_all
      have hB_ge : ∀ u : V, 1 + r ≤ (B u).card := fun u ↦ by
        by_cases h1 : (.inl (.inl u) : (V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) ∈ D
        · have h2_not : (.inl (.inr (u, 0)) : _) ∉ D := fun h2 ↦
            hD.isIndepSet h1 h2 (by simp)
              (corona_adj_inl_inl.mpr (pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩))
          have hk_mem : ∀ k : Fin r, (.inr (.inr (u, 0), k) : _) ∈ D := fun k ↦ by
            obtain ⟨w, hwD, hdw⟩ := hD.isDistDominatingSet (.inr (.inr (u, 0), k))
            rcases eq_or_adj_of_edist_le_one' hdw with rfl | hadj
            · exact hwD
            · rcases w with x | ⟨x, k'⟩
              · obtain rfl := (corona_adj_inr_inl.mp hadj)
                exact absurd hwD h2_not
              · exact False.elim (corona_adj_inr_inr.mp hadj).2
          let S_u : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
            insert (.inl (.inl u)) (Finset.univ.image fun k : Fin r ↦ .inr (.inr (u, 0), k))
          have hsub : S_u ⊆ B u := Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
            ⟨h1, Or.inl rfl⟩, Finset.image_subset_iff.mpr fun k _ ↦
              Finset.mem_filter.mpr ⟨hk_mem k, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩⟩
          have hnot : (Sum.inl (Sum.inl u) :
                (V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) ∉
              Finset.univ.image (fun k : Fin r ↦ Sum.inr (Sum.inr (u, 0), k)) := by simp
          have hSu_card : S_u.card = 1 + r := by
            rw [Finset.card_insert_of_notMem hnot,
              Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
              Finset.card_univ, Fintype.card_fin, add_comm]
          exact hSu_card ▸ Finset.card_le_card hsub
        · have hk_mem : ∀ k : Fin r, (.inr (.inl u, k) : _) ∈ D := fun k ↦ by
            obtain ⟨w, hwD, hdw⟩ := hD.isDistDominatingSet (.inr (.inl u, k))
            rcases eq_or_adj_of_edist_le_one' hdw with rfl | hadj
            · exact hwD
            · rcases w with x | ⟨x, k'⟩
              · obtain rfl := (corona_adj_inr_inl.mp hadj)
                exact absurd hwD h1
              · exact False.elim (corona_adj_inr_inr.mp hadj).2
          by_cases h2 : (.inl (.inr (u, 0)) : _) ∈ D
          · let S_u : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
              insert (.inl (.inr (u, 0))) (Finset.univ.image fun k : Fin r ↦ .inr (.inl u, k))
            have hsub : S_u ⊆ B u := Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
              ⟨h2, Or.inr (Or.inl rfl)⟩, Finset.image_subset_iff.mpr fun k _ ↦
                Finset.mem_filter.mpr ⟨hk_mem k, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩⟩
            have hnot : (Sum.inl (Sum.inr (u, 0)) :
                  (V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) ∉
                Finset.univ.image (fun k : Fin r ↦ Sum.inr (Sum.inl u, k)) := by simp
            have hSu_card : S_u.card = 1 + r := by
              rw [Finset.card_insert_of_notMem hnot,
                Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
                Finset.card_univ, Fintype.card_fin, add_comm]
            exact hSu_card ▸ Finset.card_le_card hsub
          · have hk2_mem : ∀ k : Fin r, (.inr (.inr (u, 0), k) : _) ∈ D := fun k ↦ by
              obtain ⟨w, hwD, hdw⟩ := hD.isDistDominatingSet (.inr (.inr (u, 0), k))
              rcases eq_or_adj_of_edist_le_one' hdw with rfl | hadj
              · exact hwD
              · rcases w with x | ⟨x, k'⟩
                · obtain rfl := (corona_adj_inr_inl.mp hadj)
                  exact absurd hwD h2
                · exact False.elim (corona_adj_inr_inr.mp hadj).2
            let S₁_u : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
              Finset.univ.image fun k : Fin r ↦ .inr (.inl u, k)
            let S₂_u : Finset ((V ⊕ (V × Fin 1)) ⊕ ((V ⊕ (V × Fin 1)) × Fin r)) :=
              Finset.univ.image fun k : Fin r ↦ .inr (.inr (u, 0), k)
            have hdisj_u : Disjoint S₁_u S₂_u := by
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              simp only [Finset.mem_image, Finset.mem_univ, true_and, S₁_u, S₂_u] at hz₁ hz₂
              obtain ⟨_, rfl⟩ := hz₁
              obtain ⟨_, heq⟩ := hz₂
              simp at heq
            have hsub : S₁_u ∪ S₂_u ⊆ B u := Finset.union_subset
              (Finset.image_subset_iff.mpr fun k _ ↦
                Finset.mem_filter.mpr ⟨hk_mem k, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩)
              (Finset.image_subset_iff.mpr fun k _ ↦
                Finset.mem_filter.mpr ⟨hk2_mem k, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩)
            have hcard_u : (S₁_u ∪ S₂_u).card = r + r := by
              rw [Finset.card_union_of_disjoint hdisj_u,
                Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
                Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
                Finset.card_univ, Fintype.card_fin]
            have hle_u := Finset.card_le_card hsub
            omega
      calc (1 + r) * Fintype.card V = ∑ _u : V, (1 + r) := by simp [mul_comm]
        _ ≤ ∑ u : V, (B u).card := Finset.sum_le_sum fun u _ ↦ hB_ge u
        _ = (Finset.univ.biUnion B).card :=
            (Finset.card_biUnion
              (fun a _ b _ h ↦ hB_disj (Finset.mem_univ a) (Finset.mem_univ b) h)).symm
        _ ≤ D.card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ D)
  refine ⟨hT_tree, hdiff, hind_eq, fun hm ↦ ?_⟩
  rw [hdiff, hind_eq]
  nlinarith

end DomOneLeafRemarks

/-! ### 2. Upper Bounds in Terms of $n - \ell$ (`thm:trees-upper-bound-leaves-gamma_d^1`) -/

section TreesUpperBoundLeavesMin

private lemma three_le_card_of_le_sub_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  have h2 : Fintype.card V ≤ 2 := by omega
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h1 | h2ge
  · have hsub : Fintype.card V ≤ 1 := by omega
    have h0 : Fintype.card V - T.leafSet.ncard ≤ 1 := by omega
    omega
  · have hcard2 : Fintype.card V = 2 := by omega
    have h2l := two_le_ncard_leafSet_of_isTree hT h2ge
    omega

private lemma distDomNum_ge_of_pathCorona_compl_leafSet {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn3 : 3 ≤ Fintype.card V) {d m : ℕ} (hd : 2 ≤ d)
    (_hm : 2 ≤ m) {H : SimpleGraph (Fin m)} (hH : H.IsTree)
    (e : T.induce (T.leafSetᶜ : Set V) ≃g pathCorona H (d - 1)) :
    m ≤ T.distDomNum d := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have hT' : T'.IsTree := hT.isTree_induce_compl_leafSet (by simpa using hn3)
  let last' : Fin (d - 1) := ⟨d - 2, by omega⟩
  let x : Fin m → (T.leafSetᶜ : Set V) := fun u ↦ e.symm (.inr (u, last'))
  have hx_leaf : ∀ u : Fin m, T'.IsLeaf (x u) := fun u ↦
    (e.symm.isLeaf_iff (.inr (u, last'))).mp (isLeaf_pathCorona_last H (by omega) u)
  have hl_ex : ∀ u : Fin m, ∃ l : V, T.Adj (x u).1 l ∧ T.IsLeaf l := fun u ↦
    exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet hT (hx_leaf u)
  let l : Fin m → V := fun u ↦ (hl_ex u).choose
  have hl_spec : ∀ u : Fin m, T.Adj (x u).1 (l u) ∧ T.IsLeaf (l u) := fun u ↦
    (hl_ex u).choose_spec
  have hdist_big : ∀ u v : Fin m, u ≠ v → 2 * d + 1 ≤ T.dist (l u) (l v) := by
    intro u v huv
    have hxu_ne_xv : (x u).1 ≠ (x v).1 := fun heq ↦ huv <| by
      have h1 := congrArg e (Subtype.ext heq : x u = x v)
      dsimp only [x] at h1
      rw [e.apply_symm_apply, e.apply_symm_apply] at h1
      exact (Prod.mk.inj (Sum.inr.inj h1)).1
    have hlu_ne_lv : l u ≠ l v := fun heq ↦ hxu_ne_xv <|
      (hl_spec u).2.eq_of_adj (hl_spec u).1.symm (heq ▸ (hl_spec v).1.symm)
    have hxu_ne_lv : (x u).1 ≠ l v := fun heq ↦ (x u).2 (heq ▸ (hl_spec v).2)
    have h1 := dist_eq_one_add_of_isLeaf hT (hl_spec u).1 (hl_spec u).2 hlu_ne_lv.symm
    have h2 := dist_eq_one_add_of_isLeaf hT (hl_spec v).1 (hl_spec v).2 hxu_ne_lv
    have h3 : T'.dist (x u) (x v) = T.dist (x u).1 (x v).1 :=
      dist_induce_eq_of_isTree hT hT' (x u) (x v)
    have h4 : (pathCorona H (d - 1)).dist (.inr (u, last')) (.inr (v, last')) =
        T'.dist (x u) (x v) := (e.symm.dist_eq (.inr (u, last')) (.inr (v, last'))).symm
    have h5 := pathCorona_dist_inr_inr_ge hH.connected huv last' last'
    have hlast : last'.val = d - 2 := rfl
    rw [hlast] at h5
    rw [SimpleGraph.dist_comm (u := l v) (v := (x u).1),
      SimpleGraph.dist_comm (u := (x v).1) (v := (x u).1)] at h2
    omega
  obtain ⟨D, hD, hDcard⟩ := T.exists_isDistDominatingSet_card_eq_distDomNum d
  have hz_ex : ∀ u : Fin m, ∃ z : D, T.dist (l u) z.1 ≤ d := fun u ↦ by
    obtain ⟨z, hzD, hdz⟩ := hD (l u)
    rw [← (hT.connected (l u) z).coe_dist_eq_edist] at hdz
    exact ⟨⟨z, hzD⟩, Nat.cast_le.mp hdz⟩
  let f : Fin m → D := fun u ↦ (hz_ex u).choose
  have hf_spec : ∀ u : Fin m, T.dist (l u) (f u).1 ≤ d := fun u ↦ (hz_ex u).choose_spec
  have hfinj : Function.Injective f := fun u v heq ↦ by
    by_contra huv
    have htri := hT.connected.dist_triangle (u := l u) (v := (f u).1) (w := l v)
    have hfv : T.dist (f u).1 (l v) ≤ d := by
      rw [heq, SimpleGraph.dist_comm]
      exact hf_spec v
    have hbig := hdist_big u v huv
    have hfu := hf_spec u
    omega
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card D := Fintype.card_le_of_injective f hfinj
    _ = D.card := Fintype.card_coe D
    _ = T.distDomNum d := hDcard

private lemma compl_leafSet_setup {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype (T.leafSetᶜ : Set V)] (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    3 ≤ Fintype.card V ∧ (T.induce (T.leafSetᶜ : Set V)).IsTree ∧
      Fintype.card (T.leafSetᶜ : Set V) = Fintype.card V - T.leafSet.ncard := by
  have hn3 := three_le_card_of_le_sub_leafSet hT hd hn
  exact ⟨hn3, hT.isTree_induce_compl_leafSet (by simpa using hn3),
    by rw [← Nat.card_eq_fintype_card, card_compl_leafSet_eq]⟩

/-- **Theorem 4.1 (`thm:trees-upper-bound-leaves-gamma_d^1`, inequality)**: for $d \ge 2$ and any
finite tree $T$ of order $n$ and $\ell$ leaves satisfying $n - \ell \ge d$, we have
$d \gamma_d^1(T) \le n - \ell$. -/
theorem mul_indepDistDomNum_le_card_sub_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    d * T.indepDistDomNum d ≤ Fintype.card V - T.leafSet.ncard := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have : Fintype (T.leafSetᶜ : Set V) := Fintype.ofFinite _
  obtain ⟨hn3, hT', hc'⟩ := compl_leafSet_setup hT hd hn
  have hle1 := indepDistDomNum_le_induce_compl_leafSet hT hn3 hd
  have hle2 := beineke_henning_conjecture (d := d - 1) (by omega) hT' (by omega)
  have hd_eq : (d - 1) + 1 = d := by omega
  rw [hd_eq, hc'] at hle2
  exact (Nat.mul_le_mul_left d hle1).trans hle2

/-- Division form of `mul_indepDistDomNum_le_card_sub_leafSet`:
$\gamma_d^1(T) \le (n - \ell) / d$. -/
theorem indepDistDomNum_le_card_sub_leafSet_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    T.indepDistDomNum d ≤ (Fintype.card V - T.leafSet.ncard) / d :=
  (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [mul_comm]
    exact mul_indepDistDomNum_le_card_sub_leafSet hT hd hn

/-- **Theorem 4.1 (`thm:trees-upper-bound-leaves-gamma_d^1`, equality characterization)**: for
$d \ge 2$ and any finite tree $T$ of order $n$ and $\ell$ leaves with $n - \ell \ge d$,
$d \gamma_d^1(T) = n - \ell$ if and only if $T \in \mathcal{F}_d$ (`IsExtremalLeafTree T d`). -/
theorem mul_indepDistDomNum_eq_card_sub_leafSet_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    d * T.indepDistDomNum d = Fintype.card V - T.leafSet.ncard ↔
      IsExtremalLeafTree T d := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have : Fintype (T.leafSetᶜ : Set V) := Fintype.ofFinite _
  obtain ⟨hn3, hT', hc'⟩ := compl_leafSet_setup hT hd hn
  rw [isExtremalLeafTree_iff]
  constructor
  · intro hext
    refine ⟨inferInstance, hT, ?_⟩
    have hle1 := indepDistDomNum_le_induce_compl_leafSet hT hn3 hd
    have hle2 := beineke_henning_conjecture (d := d - 1) (by omega) hT' (by omega)
    have hd_eq : (d - 1) + 1 = d := by omega
    rw [hd_eq, hc'] at hle2
    have hext' : d * T'.indepDistDomNum (d - 1) = Fintype.card (T.leafSetᶜ : Set V) := by
      rw [hc']
      exact le_antisymm hle2 (hext ▸ Nat.mul_le_mul_left d hle1)
    split_ifs with hd2
    · subst hd2
      exact (extremal_trees_indepDom_one hT').mp hext'
    · refine ⟨by omega, ?_⟩
      have hd3 : 2 ≤ d - 1 := by omega
      have hchar := (extremal_trees_indepDistDom hT' hd3).mp (by
        rw [show (d - 1) + 1 = d by omega]; exact hext')
      rcases hchar with hsmall | hpc
      · left
        refine ⟨hT', ?_⟩
        rw [Nat.card_eq_fintype_card, hsmall]
        omega
      · right; exact hpc
  · rintro ⟨_, _, hcase⟩
    have : Nonempty V := hT.connected.nonempty
    have hupper := mul_indepDistDomNum_le_card_sub_leafSet hT hd hn
    split_ifs at hcase with hd2
    · subst hd2
      have hlb := maChenTree_compl_leafSet_lower_bound hT hcase
      rw [card_compl_leafSet_eq] at hlb
      omega
    · obtain ⟨_, hsmall | hpc⟩ := hcase
      · have hcard : Fintype.card V - T.leafSet.ncard = d := by
          rw [← card_compl_leafSet_eq, hsmall.2]
        have hpos := (T.one_le_distDomNum_of_nonempty d).trans
          (T.distDomNum_le_indepDistDomNum_of_pos (by omega))
        have hd_le : d ≤ d * T.indepDistDomNum d := Nat.le_mul_of_pos_right d hpos
        omega
      · rw [isPathCoronaTree_iff] at hpc
        obtain ⟨_, m, H, hm, hHtree, ⟨e⟩⟩ := hpc
        have hcard_S' : Fintype.card (T.leafSetᶜ : Set V) = d * m := by
          have h := Fintype.card_congr e.toEquiv
          rw [card_pathCorona, Fintype.card_fin] at h
          rwa [show (d - 1) + 1 = d by omega] at h
        have hm_le := (distDomNum_ge_of_pathCorona_compl_leafSet hT hn3 hd hm hHtree e).trans
          (T.distDomNum_le_indepDistDomNum_of_pos (by omega))
        have hmul : d * m ≤ d * T.indepDistDomNum d := Nat.mul_le_mul_left d hm_le
        omega

/-- **Section 4 Sharpness (`L553`)**: for every $d \ge 2$ and $1 \le m < d$ (in fact taking
$T = P_{m + 2}$), there is a tree of order $n$ with $\ell$ leaves satisfying $n - \ell = m < d$
and $d \gamma_d^1(T) > n - \ell$ (so $\gamma_d^1(T) > (n - \ell) / d$). -/
theorem exists_tree_card_sub_leafSet_lt_and_indepDistDomNum_gt {d m : ℕ} (hd : 2 ≤ d)
    (hm1 : 1 ≤ m) (hmd : m < d) :
    Fintype.card (Fin (m + 2)) - (pathGraph (m + 2)).leafSet.ncard = m ∧
      (pathGraph (m + 2)).IsTree ∧
      Fintype.card (Fin (m + 2)) - (pathGraph (m + 2)).leafSet.ncard <
        d * (pathGraph (m + 2)).indepDistDomNum d := by
  have htree : (pathGraph (m + 2)).IsTree := isTree_pathGraph.mpr (by omega)
  have hl := ncard_leafSet_pathGraph (k := m + 2) (by omega)
  have hdiff : Fintype.card (Fin (m + 2)) - (pathGraph (m + 2)).leafSet.ncard = m := by
    rw [Fintype.card_fin, hl]; omega
  have hpos := ((pathGraph (m + 2)).one_le_distDomNum_of_nonempty d).trans
    ((pathGraph (m + 2)).distDomNum_le_indepDistDomNum_of_pos (by omega))
  have hd_le : d ≤ d * (pathGraph (m + 2)).indepDistDomNum d := Nat.le_mul_of_pos_right d hpos
  exact ⟨hdiff, htree, by omega⟩

/-- **Corollary 4.2 (`cor:trees-upper-bound-leaves-gamma_d^0`, inequality)**: for $d \ge 2$ and
any finite tree $T$ of order $n$ and $\ell$ leaves satisfying $n - \ell \ge d$, we have
$d \gamma_d(T) \le n - \ell$. -/
theorem mul_distDomNum_le_card_sub_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    d * T.distDomNum d ≤ Fintype.card V - T.leafSet.ncard :=
  (Nat.mul_le_mul_left d (T.distDomNum_le_indepDistDomNum_of_pos (by omega))).trans
    (mul_indepDistDomNum_le_card_sub_leafSet hT hd hn)

/-- Division form of `mul_distDomNum_le_card_sub_leafSet`:
$\gamma_d(T) \le (n - \ell) / d$. -/
theorem distDomNum_le_card_sub_leafSet_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    T.distDomNum d ≤ (Fintype.card V - T.leafSet.ncard) / d :=
  (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [mul_comm]
    exact mul_distDomNum_le_card_sub_leafSet hT hd hn

/-- **Corollary 4.2 (`cor:trees-upper-bound-leaves-gamma_d^0`, equality characterization)**: for
$d \ge 2$ and any finite tree $T$ of order $n$ and $\ell$ leaves with $n - \ell \ge d$,
$d \gamma_d(T) = n - \ell$ if and only if $T \in \mathcal{F}_d'$ (`IsExtremalDomLeafTree T d`). -/
theorem mul_distDomNum_eq_card_sub_leafSet_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : d ≤ Fintype.card V - T.leafSet.ncard) :
    d * T.distDomNum d = Fintype.card V - T.leafSet.ncard ↔
      IsExtremalDomLeafTree T d := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have : Fintype (T.leafSetᶜ : Set V) := Fintype.ofFinite _
  obtain ⟨hn3, hT', hc'⟩ := compl_leafSet_setup hT hd hn
  rw [isExtremalDomLeafTree_iff]
  constructor
  · intro hext
    refine ⟨inferInstance, hT, ?_⟩
    split_ifs with hd2
    · subst hd2
      have hle1 : T.distDomNum 2 ≤ T'.distDomNum 1 :=
        distDomNum_le_induce_compl_leafSet hT hn3 le_rfl
      have hle2 := beineke_henning_conjecture (d := 1) le_rfl hT' (by omega)
      have hle3 := T'.distDomNum_le_indepDistDomNum_of_pos (by decide : 0 < 1)
      have hext' : 2 * T'.distDomNum 1 = Fintype.card (T.leafSetᶜ : Set V) :=
        le_antisymm ((Nat.mul_le_mul_left 2 hle3).trans hle2)
          (by rw [hc', ← hext]; exact Nat.mul_le_mul_left 2 hle1)
      exact (two_mul_distDomNum_one_eq_iff hT' (by omega)).mp hext'
    · have hle_ind : T.distDomNum d ≤ T.indepDistDomNum d :=
        T.distDomNum_le_indepDistDomNum_of_pos (by omega)
      have hupper := mul_indepDistDomNum_le_card_sub_leafSet hT hd hn
      have hind_eq : d * T.indepDistDomNum d = Fintype.card V - T.leafSet.ncard := by
        have hmul := Nat.mul_le_mul_left d hle_ind
        omega
      exact (mul_indepDistDomNum_eq_card_sub_leafSet_iff hT hd hn).mp hind_eq
  · rintro ⟨_, _, hcase⟩
    have : Nonempty V := hT.connected.nonempty
    have hupper := mul_distDomNum_le_card_sub_leafSet hT hd hn
    split_ifs at hcase with hd2
    · subst hd2
      rcases hcase with hne | hpc
      · obtain ⟨e⟩ := hne
        have hc2 : Fintype.card (T.leafSetᶜ : Set V) = 2 := by
          simpa using Fintype.card_congr e.toEquiv
        have hpos := T.one_le_distDomNum_of_nonempty 2
        omega
      · rw [isPathCoronaTree_iff] at hpc
        obtain ⟨_, m, H, hm, hHtree, ⟨e⟩⟩ := hpc
        have hc2m : Fintype.card (T.leafSetᶜ : Set V) = 2 * m := by
          have h := Fintype.card_congr e.toEquiv
          rw [card_pathCorona, Fintype.card_fin] at h
          linarith
        have hm_le := distDomNum_ge_of_pathCorona_compl_leafSet hT hn3 le_rfl hm hHtree e
        omega
    · have hind_eq := (mul_indepDistDomNum_eq_card_sub_leafSet_iff hT hd hn).mpr hcase
      rw [isExtremalLeafTree_iff] at hcase
      obtain ⟨_, _, hsub⟩ := hcase
      split_ifs at hsub
      obtain ⟨_, hsmall | hpc⟩ := hsub
      · have hc_d : Fintype.card V - T.leafSet.ncard = d := by
          rw [← card_compl_leafSet_eq, hsmall.2]
        have hpos := T.one_le_distDomNum_of_nonempty d
        have hd_le : d ≤ d * T.distDomNum d := Nat.le_mul_of_pos_right d hpos
        omega
      · rw [isPathCoronaTree_iff] at hpc
        obtain ⟨_, m, H, hm, hHtree, ⟨e⟩⟩ := hpc
        have hcard_S' : Fintype.card (T.leafSetᶜ : Set V) = d * m := by
          have h := Fintype.card_congr e.toEquiv
          rw [card_pathCorona, Fintype.card_fin] at h
          rwa [show (d - 1) + 1 = d by omega] at h
        have hm_le := distDomNum_ge_of_pathCorona_compl_leafSet hT hn3 hd hm hHtree e
        have hmul : d * m ≤ d * T.distDomNum d := Nat.mul_le_mul_left d hm_le
        omega

end TreesUpperBoundLeavesMin

end Papers.arxiv_2508_12804
