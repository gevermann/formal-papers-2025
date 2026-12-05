module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.WeaklyPartitive
import Mathlib.Tactic

/-!
# Weakly-Partitive Trees `(T, λ, <)` and Exact Reconstruction

This module defines the quotient weakly-partitive system on the children of each inner strong node,
proves primitivity of every quotient, defines the weakly-partitive tree relational structures
`(T, λ, <)` and `(T, λ, <, repLeaf)`, and proves exact reconstruction of any weakly-partitive set
system `(U, 𝒮)` from its weakly-partitive tree (`main.tex:214-218`).

## Main definitions

- `WeaklyPartitiveSystem.ChildType`, `childUnion`, `quotSystem`: children of an inner strong node
  and their primitive quotient weakly-partitive system.
- `PartitiveNodeKind`, `PartitiveTreeRelSym`, `partitiveTreeVocab`, `PartitiveTreeLeaderRelSym`,
  `partitiveTreeLeaderVocab`: vocabularies for `(T, λ, <)` and `(T, λ, <, repLeaf)`.
- `WeaklyPartitiveSystem.IsValidPartitiveOrder`, `partitiveTreeStruct`,
  `partitiveTreeWithLeaderStruct`.

## Main results

- `WeaklyPartitiveSystem.quotSystem_isPrimitive`: every inner-node quotient is primitive.
- `WeaklyPartitiveSystem.mem_family_iff_of_tree`: exact reconstruction of `S.family` from
  `(T, λ, <)`.
- `WeaklyPartitiveSystem.exists_isValidPartitiveOrder`: existence of a valid sibling order.
- `WeaklyPartitiveSystem.linear_endpoints_spec`: characterization of the two unique endpoints of
  a Linear inner node and the exact `<`-order formula induced by choosing one endpoint.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

namespace WeaklyPartitiveSystem

variable {U : Type u} [Fintype U] [DecidableEq U] (S : WeaklyPartitiveSystem U)

/-! ### Quotient Weakly-Partitive Systems on Children of Strong Nodes -/

/-- The finite subtype of children of a strong node `N` in `S.strongLaminar.laminarTree`. -/
abbrev ChildType (N : S.strongLaminar.Node) : Type u :=
  {c : S.strongLaminar.Node // c ∈ S.strongLaminar.laminarTree.children N}

theorem childType_isChild {N : S.strongLaminar.Node} (c : S.ChildType N) :
    S.strongLaminar.laminarTree.IsChild c.1 N :=
  S.strongLaminar.laminarTree.mem_children.1 c.2

/-- Union of the ground sets of a finset `I` of children of `N`. -/
def childUnion (N : S.strongLaminar.Node) (I : Finset (S.ChildType N)) : Finset U :=
  I.biUnion fun c ↦ c.1.1

theorem childUnion_subset {N : S.strongLaminar.Node} (I : Finset (S.ChildType N)) :
    S.childUnion N I ⊆ N.1 := by
  intro u hu
  rcases Finset.mem_biUnion.1 hu with ⟨c, _, huc⟩
  exact (S.childType_isChild c).desc huc

theorem mem_childUnion_iff {N : S.strongLaminar.Node} (I : Finset (S.ChildType N)) (u : U) :
    u ∈ S.childUnion N I ↔ ∃ c ∈ I, u ∈ c.1.1 :=
  Finset.mem_biUnion

theorem childUnion_empty {N : S.strongLaminar.Node} : S.childUnion N ∅ = ∅ :=
  Finset.biUnion_empty

theorem childUnion_insert {N : S.strongLaminar.Node} (c : S.ChildType N)
    (I : Finset (S.ChildType N)) :
    S.childUnion N (insert c I) = c.1.1 ∪ S.childUnion N I :=
  Finset.biUnion_insert

theorem children_disjoint {N : S.strongLaminar.Node} {c₁ c₂ : S.ChildType N} (hne : c₁ ≠ c₂) :
    Disjoint c₁.1.1 c₂.1.1 :=
  S.strongLaminar.disjoint_of_isChild_ne (S.childType_isChild c₁) (S.childType_isChild c₂)
    (fun h ↦ hne (Subtype.ext h))

theorem childUnion_univ {N : S.strongLaminar.Node}
    (hinner : S.strongLaminar.laminarTree.IsInner N) :
    S.childUnion N Finset.univ = N.1 := by
  ext u
  constructor
  · exact fun hu ↦ S.childUnion_subset Finset.univ hu
  · intro huN
    obtain ⟨c, hcN, huc⟩ := S.strongLaminar.exists_child_mem hinner huN
    exact Finset.mem_biUnion.2
      ⟨⟨c, S.strongLaminar.laminarTree.mem_children.2 hcN⟩, Finset.mem_univ _, huc⟩

theorem childUnion_injective {N : S.strongLaminar.Node} :
    Function.Injective (S.childUnion N) := by
  intro I₁ I₂ hEq
  ext c
  constructor
  · intro hcI₁
    obtain ⟨u, huc⟩ := S.strongLaminar.nonempty_of_mem c.1.1 c.1.2
    have hu : u ∈ S.childUnion N I₂ := hEq ▸ Finset.mem_biUnion.2 ⟨c, hcI₁, huc⟩
    rcases Finset.mem_biUnion.1 hu with ⟨c', hc'I₂, huc'⟩
    have hcc' : c = c' := by
      by_contra hne
      exact Finset.disjoint_left.1 (S.children_disjoint hne) huc huc'
    exact hcc' ▸ hc'I₂
  · intro hcI₂
    obtain ⟨u, huc⟩ := S.strongLaminar.nonempty_of_mem c.1.1 c.1.2
    have hu : u ∈ S.childUnion N I₁ := hEq.symm ▸ Finset.mem_biUnion.2 ⟨c, hcI₂, huc⟩
    rcases Finset.mem_biUnion.1 hu with ⟨c', hc'I₁, huc'⟩
    have hcc' : c = c' := by
      by_contra hne
      exact Finset.disjoint_left.1 (S.children_disjoint hne) huc huc'
    exact hcc' ▸ hc'I₁

theorem childUnion_inter {N : S.strongLaminar.Node} (I J : Finset (S.ChildType N)) :
    S.childUnion N (I ∩ J) = S.childUnion N I ∩ S.childUnion N J := by
  ext u
  simp only [childUnion, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨c, ⟨hcI, hcJ⟩, huc⟩
    exact ⟨⟨c, hcI, huc⟩, ⟨c, hcJ, huc⟩⟩
  · rintro ⟨⟨c₁, hc₁, hu₁⟩, ⟨c₂, hc₂, hu₂⟩⟩
    have hcc : c₁ = c₂ := by
      by_contra hne
      exact Finset.disjoint_left.1 (S.children_disjoint hne) hu₁ hu₂
    exact ⟨c₁, ⟨hc₁, hcc ▸ hc₂⟩, hu₁⟩

theorem childUnion_union {N : S.strongLaminar.Node} (I J : Finset (S.ChildType N)) :
    S.childUnion N (I ∪ J) = S.childUnion N I ∪ S.childUnion N J := by
  ext u
  simp only [childUnion, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨c, hcI | hcJ, huc⟩
    · exact Or.inl ⟨c, hcI, huc⟩
    · exact Or.inr ⟨c, hcJ, huc⟩
  · rintro (⟨c, hcI, huc⟩ | ⟨c, hcJ, huc⟩)
    · exact ⟨c, Or.inl hcI, huc⟩
    · exact ⟨c, Or.inr hcJ, huc⟩

theorem childUnion_sdiff {N : S.strongLaminar.Node} (I J : Finset (S.ChildType N)) :
    S.childUnion N (I \ J) = S.childUnion N I \ S.childUnion N J := by
  ext u
  simp only [childUnion, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨c, ⟨hcI, hcJ⟩, huc⟩
    refine ⟨⟨c, hcI, huc⟩, ?_⟩
    rintro ⟨c', hc'J, huc'⟩
    have hcc : c = c' := by
      by_contra hne
      exact Finset.disjoint_left.1 (S.children_disjoint hne) huc huc'
    exact hcJ (hcc ▸ hc'J)
  · rintro ⟨⟨c, hcI, huc⟩, hnot⟩
    exact ⟨c, ⟨hcI, fun hcJ ↦ hnot ⟨c, hcJ, huc⟩⟩, huc⟩

theorem childUnion_pair {N : S.strongLaminar.Node} (c₁ c₂ : S.ChildType N) :
    S.childUnion N {c₁, c₂} = c₁.1.1 ∪ c₂.1.1 := by
  ext u; simp [childUnion]

theorem overlaps_childUnion_iff {N : S.strongLaminar.Node} (I J : Finset (S.ChildType N)) :
    Overlaps (S.childUnion N I) (S.childUnion N J) ↔ Overlaps I J := by
  have hne_iff : ∀ K : Finset (S.ChildType N), (S.childUnion N K).Nonempty ↔ K.Nonempty := by
    intro K
    constructor
    · rintro ⟨u, hu⟩
      rcases Finset.mem_biUnion.1 hu with ⟨c, hcK, _⟩
      exact ⟨c, hcK⟩
    · rintro ⟨c, hcK⟩
      obtain ⟨u, huc⟩ := S.strongLaminar.nonempty_of_mem c.1.1 c.1.2
      exact ⟨u, Finset.mem_biUnion.2 ⟨c, hcK, huc⟩⟩
  simp only [overlaps_iff, ← S.childUnion_inter, ← S.childUnion_sdiff, hne_iff]

/-- Every `F ∈ S.family` contained in an inner strong node `N` that is not contained in any single
child of `N` is a union of at least two children of `N`. -/
theorem eq_childUnion_of_subset_not_child {N : S.strongLaminar.Node}
    (hinner : S.strongLaminar.laminarTree.IsInner N) {F : Finset U} (hFF : F ∈ S.family)
    (hFN : F ⊆ N.1) (hnot : ∀ c : S.ChildType N, ¬ F ⊆ c.1.1) :
    ∃ I : Finset (S.ChildType N), 2 ≤ I.card ∧ F = S.childUnion N I := by
  classical
  let I : Finset (S.ChildType N) := Finset.univ.filter fun c ↦ c.1.1 ⊆ F
  have hEq : F = S.childUnion N I := by
    ext u
    constructor
    · intro huF
      have huN : u ∈ N.1 := hFN huF
      have huU : u ∈ S.childUnion N Finset.univ := S.childUnion_univ hinner ▸ huN
      rcases Finset.mem_biUnion.1 huU with ⟨c, _, huc⟩
      have hc_strong : S.IsStrong c.1.1 := S.mem_strongLaminar_iff.1 c.1.2
      have hnov : ¬ Overlaps c.1.1 F := (S.isStrong_iff.1 hc_strong).2 F hFF
      rw [overlaps_iff_not_nestedOrDisjoint, not_not, Finset.nestedOrDisjoint_def] at hnov
      rcases hnov with hcF | hFc | hdisj
      · exact Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcF⟩, huc⟩
      · exact (hnot c hFc).elim
      · exact (Finset.disjoint_left.1 hdisj huc huF).elim
    · intro huI
      rcases Finset.mem_biUnion.1 huI with ⟨c, hcI, huc⟩
      exact (Finset.mem_filter.1 hcI).2 huc
  have hcard2 : 2 ≤ I.card := by
    by_contra hlt
    have hne : I.Nonempty := by
      obtain ⟨u, huF⟩ := S.nonempty_of_mem F hFF
      rcases Finset.mem_biUnion.1 (hEq ▸ huF) with ⟨c, hcI, _⟩
      exact ⟨c, hcI⟩
    have h1 : I.card = 1 := by have := Finset.card_pos.2 hne; omega
    obtain ⟨c, hIc⟩ := Finset.card_eq_one.1 h1
    apply hnot c
    intro u huF
    rcases Finset.mem_biUnion.1 (hIc ▸ hEq ▸ huF) with ⟨c', hc', huc'⟩
    exact (Finset.mem_singleton.1 hc') ▸ huc'
  exact ⟨I, hcard2, hEq⟩

/-- The quotient weakly-partitive system on the children of an inner strong node `N`. -/
noncomputable def quotSystem (N : S.strongLaminar.Node)
    (hinner : S.strongLaminar.laminarTree.IsInner N) :
    WeaklyPartitiveSystem (S.ChildType N) where
  family := by
    classical
    exact Finset.univ.filter fun I : Finset (S.ChildType N) ↦
      I.Nonempty ∧ S.childUnion N I ∈ S.family
  univ_mem := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h2 := S.strongLaminar.obs_atLeastTwoChildren hinner
      have hpos : 0 < (S.strongLaminar.laminarTree.children N).card := by omega
      obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
      exact ⟨⟨c, hc⟩, Finset.mem_univ _⟩
    · rw [S.childUnion_univ hinner]
      exact (S.isStrong_iff.1 (S.mem_strongLaminar_iff.1 N.2)).1
  nonempty_of_mem I hI := by
    classical
    exact (Finset.mem_filter.1 hI).2.1
  singleton_mem c := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty c, ?_⟩
    have hEq : S.childUnion N {c} = c.1.1 := by simp [childUnion]
    rw [hEq]
    exact (S.isStrong_iff.1 (S.mem_strongLaminar_iff.1 c.1.2)).1
  inter_mem A B hA hB hov := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (overlaps_iff.1 hov).1, ?_⟩
    rw [S.childUnion_inter]
    exact S.inter_mem (Finset.mem_filter.1 hA).2.2 (Finset.mem_filter.1 hB).2.2
      ((S.overlaps_childUnion_iff A B).2 hov)
  union_mem A B hA hB hov := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((overlaps_iff.1 hov).1.mono Finset.inter_subset_left).mono Finset.subset_union_left, ?_⟩
    rw [S.childUnion_union]
    exact S.union_mem (Finset.mem_filter.1 hA).2.2 (Finset.mem_filter.1 hB).2.2
      ((S.overlaps_childUnion_iff A B).2 hov)
  sdiff_mem A B hA hB hov := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (overlaps_iff.1 hov).2.1, ?_⟩
    rw [S.childUnion_sdiff]
    exact S.sdiff_mem (Finset.mem_filter.1 hA).2.2 (Finset.mem_filter.1 hB).2.2
      ((S.overlaps_childUnion_iff A B).2 hov)

theorem mem_quotSystem_iff {N : S.strongLaminar.Node}
    (hinner : S.strongLaminar.laminarTree.IsInner N) (I : Finset (S.ChildType N)) :
    I ∈ (S.quotSystem N hinner).family ↔ I.Nonempty ∧ S.childUnion N I ∈ S.family := by
  classical
  simp [quotSystem]

theorem card_childType_ge_two {N : S.strongLaminar.Node}
    (hinner : S.strongLaminar.laminarTree.IsInner N) :
    2 ≤ Fintype.card (S.ChildType N) := by
  have h2 := S.strongLaminar.obs_atLeastTwoChildren hinner
  simpa [ChildType, Fintype.card_coe] using h2

/-- Every inner-node quotient `S.quotSystem N hinner` is primitive. -/
theorem quotSystem_isPrimitive {N : S.strongLaminar.Node}
    (hinner : S.strongLaminar.laminarTree.IsInner N) :
    (S.quotSystem N hinner).IsPrimitive := by
  classical
  rw [WeaklyPartitiveSystem.isPrimitive_iff]
  intro I hIstrong
  rcases (S.quotSystem N hinner).isStrong_iff.1 hIstrong with ⟨hI_mem, hI_nov⟩
  rcases (S.mem_quotSystem_iff hinner I).1 hI_mem with ⟨hIne, hUF⟩
  by_contra hnt
  push Not at hnt
  have hI2 : 2 ≤ I.card := by have := Finset.card_pos.2 hIne; omega
  have hInu : I ≠ Finset.univ := hnt.2
  have hU_strong : S.IsStrong (S.childUnion N I) := by
    rw [S.isStrong_iff]
    refine ⟨hUF, fun G hGF hov ↦ ?_⟩
    have hN_strong : S.IsStrong N.1 := S.mem_strongLaminar_iff.1 N.2
    have hGN_nov : ¬ Overlaps G N.1 := (overlaps_comm.not.1 ((S.isStrong_iff.1 hN_strong).2 G hGF))
    rw [overlaps_iff_not_nestedOrDisjoint, not_not, Finset.nestedOrDisjoint_def] at hGN_nov
    have hov' := overlaps_iff.1 hov
    have hGN : G ⊆ N.1 := by
      rcases hGN_nov with h1 | h2 | h3
      · exact h1
      · exfalso
        obtain ⟨u, hu⟩ := hov'.2.1
        exact (Finset.mem_sdiff.1 hu).2 (h2 (S.childUnion_subset I (Finset.mem_sdiff.1 hu).1))
      · exfalso
        obtain ⟨u, hu⟩ := hov'.1
        exact Finset.disjoint_left.1 h3 (Finset.mem_inter.1 hu).2
          (S.childUnion_subset I (Finset.mem_inter.1 hu).1)
    have hnot_ch : ∀ c : S.ChildType N, ¬ G ⊆ c.1.1 := by
      intro c hGc
      by_cases hcI : c ∈ I
      · obtain ⟨u, hu⟩ := hov'.2.2
        exact (Finset.mem_sdiff.1 hu).2
          (Finset.mem_biUnion.2 ⟨c, hcI, hGc (Finset.mem_sdiff.1 hu).1⟩)
      · obtain ⟨u, hu⟩ := hov'.1
        rcases Finset.mem_biUnion.1 (Finset.mem_inter.1 hu).1 with ⟨c', hc'I, huc'⟩
        have hne : c ≠ c' := fun h ↦ hcI (h ▸ hc'I)
        exact Finset.disjoint_left.1 (S.children_disjoint hne)
          (hGc (Finset.mem_inter.1 hu).2) huc'
    obtain ⟨J, hJ2, hGJ⟩ := S.eq_childUnion_of_subset_not_child hinner hGF hGN hnot_ch
    have hJmem : J ∈ (S.quotSystem N hinner).family :=
      (S.mem_quotSystem_iff hinner J).2 ⟨Finset.card_pos.1 (by omega), hGJ ▸ hGF⟩
    exact hI_nov J hJmem ((S.overlaps_childUnion_iff I J).1 (hGJ ▸ hov))
  let M : S.strongLaminar.Node := ⟨S.childUnion N I, S.mem_strongLaminar_iff.2 hU_strong⟩
  obtain ⟨c, hcI⟩ := hIne
  have hcM : S.strongLaminar.laminarTree.desc c.1 M :=
    fun u huc ↦ Finset.mem_biUnion.2 ⟨c, hcI, huc⟩
  have hMN : S.strongLaminar.laminarTree.desc M N := S.childUnion_subset I
  rcases (S.childType_isChild c).between hcM hMN with hEq | hEq
  · have hEq' : S.childUnion N I = S.childUnion N {c} := by
      have := congrArg Subtype.val hEq
      simpa [M, childUnion] using this
    have hIc : I = {c} := S.childUnion_injective hEq'
    rw [hIc, Finset.card_singleton] at hI2; omega
  · have hEq' : S.childUnion N I = S.childUnion N Finset.univ :=
      (congrArg Subtype.val hEq).trans (S.childUnion_univ hinner).symm
    exact hInu (S.childUnion_injective hEq')

/-! ### Linear-Node Endpoints and MSO-Definable Order Characterization -/

/-- A child `c` of a Linear inner node `N` has a unique sibling `c' ≠ c` with
`c.1 ∪ c'.1 ∈ S.family` iff `c` is one of the two endpoints `e 0` or `e (m - 1)` of any linear
order `e` witnessing `S.quotSystem N hN`. Moreover, choosing an endpoint `e₀` uniquely determines
the linear order via
`a < b ↔ a ≠ b ∧ ∃ F ∈ S.family, e₀.1 ⊆ F ∧ a.1 ⊆ F ∧ F ⊆ N.1 ∧ Disjoint b.1 F`. -/
theorem linear_endpoints_spec {N : S.strongLaminar.Node}
    (hN : S.strongLaminar.laminarTree.IsInner N) (hlin : (S.quotSystem N hN).IsLinear) :
    (∃ e₀ : S.ChildType N, ∃! c : S.ChildType N,
      c ≠ e₀ ∧ e₀.1.1 ∪ c.1.1 ∈ S.family) ∧
    (∀ e₀ : S.ChildType N,
      (∃! c : S.ChildType N, c ≠ e₀ ∧ e₀.1.1 ∪ c.1.1 ∈ S.family) →
      ∃ e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N,
        (S.quotSystem N hN).IsLinearOrder e ∧
        e ⟨0, Nat.lt_of_lt_of_le (by decide) (S.card_childType_ge_two hN)⟩ = e₀ ∧
        ∀ a b : S.ChildType N,
          e.symm a < e.symm b ↔
            a ≠ b ∧ ∃ F ∈ S.family,
              e₀.1.1 ⊆ F ∧ a.1.1 ⊆ F ∧ F ⊆ N.1 ∧ Disjoint b.1.1 F) := by
  classical
  have hcard2 := S.card_childType_ge_two hN
  have hcard3 : 3 ≤ Fintype.card (S.ChildType N) := by
    by_contra hlt
    have h2 : Fintype.card (S.ChildType N) = 2 := by omega
    apply ((S.quotSystem N hN).isLinear_iff.1 hlin).1
    rw [WeaklyPartitiveSystem.isComplete_iff]
    intro I hIne
    have hle : I.card ≤ 2 := h2 ▸ Finset.card_le_univ I
    have hpos : 1 ≤ I.card := Finset.card_pos.2 hIne
    by_cases h1 : I.card = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1; exact (S.quotSystem N hN).singleton_mem c
    · exact Finset.eq_univ_of_card I (by omega) ▸ (S.quotSystem N hN).univ_mem
  have hpair_iff : ∀ (e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N),
      (S.quotSystem N hN).IsLinearOrder e →
      ∀ i j : Fin (Fintype.card (S.ChildType N)),
        (e i ≠ e j ∧ (e i).1.1 ∪ (e j).1.1 ∈ S.family) ↔
          i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro e he i j
    have hmem : (e i).1.1 ∪ (e j).1.1 ∈ S.family ↔
        ({e i, e j} : Finset (S.ChildType N)) ∈ (S.quotSystem N hN).family := by
      rw [S.mem_quotSystem_iff hN, S.childUnion_pair]
      exact ⟨fun h ↦ ⟨Finset.insert_nonempty _ _, h⟩, fun h ↦ h.2⟩
    rw [hmem, (S.quotSystem N hN).isLinearOrder_iff e |>.1 he]
    constructor
    · rintro ⟨hne, a, b, hab, hEq⟩
      have hi_mem : a ≤ i ∧ i ≤ b := by
        have hm : e i ∈ Finset.univ.filter (fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b) :=
          hEq ▸ Finset.mem_insert_self _ _
        simpa using (Finset.mem_filter.1 hm).2
      have hj_mem : a ≤ j ∧ j ≤ b := by
        have hm : e j ∈ Finset.univ.filter (fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa using (Finset.mem_filter.1 hm).2
      have hij_ne : i.1 ≠ j.1 := fun h ↦ hne (congrArg e (Fin.ext h))
      have hno_between : ∀ k : Fin (Fintype.card (S.ChildType N)),
          a ≤ k → k ≤ b → k = i ∨ k = j := by
        intro k hak hkb
        have hk : e k ∈ ({e i, e j} : Finset (S.ChildType N)) := by
          rw [hEq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using ⟨hak, hkb⟩⟩
        rcases Finset.mem_insert.1 hk with h | h
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective (Finset.mem_singleton.1 h))
      by_cases hlt : i.1 < j.1
      · left
        by_contra hne1
        let k : Fin (Fintype.card (S.ChildType N)) := ⟨i.1 + 1, by omega⟩
        have hka : a ≤ k := le_trans hi_mem.1 (by simp [Fin.le_def, k])
        have hkb : k ≤ b := le_trans (by simp [Fin.le_def, k]; omega) hj_mem.2
        rcases hno_between k hka hkb with hki | hkj
        · have := congrArg Fin.val hki; simp [k] at this
        · have := congrArg Fin.val hkj; simp [k] at this; omega
      · right
        by_contra hne1
        let k : Fin (Fintype.card (S.ChildType N)) := ⟨j.1 + 1, by omega⟩
        have hka : a ≤ k := le_trans hj_mem.1 (by simp [Fin.le_def, k])
        have hkb : k ≤ b := le_trans (by simp [Fin.le_def, k]; omega) hi_mem.2
        rcases hno_between k hka hkb with hki | hkj
        · have := congrArg Fin.val hki; simp [k] at this; omega
        · have := congrArg Fin.val hkj; simp [k] at this
    · rintro (h | h)
      · refine ⟨fun heq ↦ by have := congrArg Fin.val (e.injective heq); omega, i, j,
          Fin.le_def.2 (by omega), ?_⟩
        ext c
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.le_def]
        constructor
        · rintro (rfl | rfl) <;> simp <;> omega
        · intro ⟨h1, h2⟩
          rcases (by omega : (e.symm c).1 = i.1 ∨ (e.symm c).1 = j.1) with h' | h'
          · left; exact e.symm_apply_eq.1 (Fin.ext h')
          · right; exact e.symm_apply_eq.1 (Fin.ext h')
      · refine ⟨fun heq ↦ by have := congrArg Fin.val (e.injective heq); omega, j, i,
          Fin.le_def.2 (by omega), ?_⟩
        ext c
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.le_def]
        constructor
        · rintro (rfl | rfl) <;> simp <;> omega
        · intro ⟨h1, h2⟩
          rcases (by omega : (e.symm c).1 = i.1 ∨ (e.symm c).1 = j.1) with h' | h'
          · left; exact e.symm_apply_eq.1 (Fin.ext h')
          · right; exact e.symm_apply_eq.1 (Fin.ext h')
  rcases ((S.quotSystem N hN).isLinear_iff.1 hlin).2 with ⟨e₀_ord, he₀_ord⟩
  constructor
  · let i0 : Fin (Fintype.card (S.ChildType N)) := ⟨0, by omega⟩
    let i1 : Fin (Fintype.card (S.ChildType N)) := ⟨1, by omega⟩
    refine ⟨e₀_ord i0, e₀_ord i1, ?_, ?_⟩
    · have h := (hpair_iff e₀_ord he₀_ord i0 i1).2 (Or.inl rfl)
      exact ⟨h.1.symm, h.2⟩
    · intro c ⟨hne, hmem⟩
      have h := (hpair_iff e₀_ord he₀_ord i0 (e₀_ord.symm c)).1
        ⟨by rw [e₀_ord.apply_symm_apply]; exact hne.symm, by rwa [e₀_ord.apply_symm_apply]⟩
      have hc1 : (e₀_ord.symm c).1 = 1 := by simp [i0] at h; omega
      exact e₀_ord.symm_apply_eq.1 (show e₀_ord.symm c = i1 from Fin.ext hc1)
  · intro e₀ ⟨c₁, ⟨hc1_ne, hc1_mem⟩, hc1_uniq⟩
    -- Show `e₀_ord.symm e₀` must be `0` or `m - 1`.
    let idx0 := e₀_ord.symm e₀
    have hidx0_app : e₀_ord idx0 = e₀ := e₀_ord.apply_symm_apply e₀
    have hend : idx0.1 = 0 ∨ idx0.1 = Fintype.card (S.ChildType N) - 1 := by
      by_contra hnot
      push Not at hnot
      let ip : Fin (Fintype.card (S.ChildType N)) := ⟨idx0.1 - 1, by omega⟩
      let in_ : Fin (Fintype.card (S.ChildType N)) := ⟨idx0.1 + 1, by omega⟩
      have hp := (hpair_iff e₀_ord he₀_ord idx0 ip).2 (Or.inr (by simp [ip]; omega))
      have hn := (hpair_iff e₀_ord he₀_ord idx0 in_).2 (Or.inl (by simp [in_]))
      rw [hidx0_app] at hp hn
      have hp' : e₀_ord ip ≠ e₀ ∧ e₀.1.1 ∪ (e₀_ord ip).1.1 ∈ S.family := ⟨hp.1.symm, hp.2⟩
      have hn' : e₀_ord in_ ≠ e₀ ∧ e₀.1.1 ∪ (e₀_ord in_).1.1 ∈ S.family := ⟨hn.1.symm, hn.2⟩
      have hEq : e₀_ord ip = e₀_ord in_ := (hc1_uniq _ hp').trans (hc1_uniq _ hn').symm
      have hval := congrArg Fin.val (e₀_ord.injective hEq)
      dsimp only [ip, in_] at hval; omega
    -- Choose `e` = `e₀_ord` (if `idx0 = 0`) or its reversal (if `idx0 = m - 1`).
    have hex_e : ∃ e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N,
        (S.quotSystem N hN).IsLinearOrder e ∧
        e ⟨0, by omega⟩ = e₀ := by
      rcases hend with h0 | hlast
      · refine ⟨e₀_ord, he₀_ord, ?_⟩
        have : (⟨0, by omega⟩ : Fin (Fintype.card (S.ChildType N))) = idx0 := Fin.ext h0.symm
        rw [this]; exact hidx0_app
      · let rev : Fin (Fintype.card (S.ChildType N)) ≃ Fin (Fintype.card (S.ChildType N)) :=
          Fin.revPerm
        have hrev_c : ∀ c : S.ChildType N,
            ((rev.trans e₀_ord).symm c).1 =
              Fintype.card (S.ChildType N) - ((e₀_ord.symm c).1 + 1) := by
          intro c
          change (Fin.rev (e₀_ord.symm c)).1 = _
          exact Fin.val_rev (e₀_ord.symm c)
        refine ⟨rev.trans e₀_ord, ?_, ?_⟩
        · rw [WeaklyPartitiveSystem.isLinearOrder_iff]
          intro I
          rw [(S.quotSystem N hN).isLinearOrder_iff e₀_ord |>.1 he₀_ord]
          constructor
          · rintro ⟨a, b, hab, rfl⟩
            refine ⟨rev b, rev a, ?_, ?_⟩
            · change (Fin.rev b).1 ≤ (Fin.rev a).1
              rw [Fin.val_rev, Fin.val_rev]
              have ha := a.2; have hb := b.2; have hab' : a.1 ≤ b.1 := hab; omega
            · ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
              have hrb : (rev b).1 = Fintype.card (S.ChildType N) - (b.1 + 1) := Fin.val_rev b
              have hra : (rev a).1 = Fintype.card (S.ChildType N) - (a.1 + 1) := Fin.val_rev a
              rw [hrb, hra, hrev_c c]
              have ha := a.2; have hb := b.2; have hc := (e₀_ord.symm c).2; omega
          · rintro ⟨a, b, hab, rfl⟩
            refine ⟨rev b, rev a, ?_, ?_⟩
            · change (Fin.rev b).1 ≤ (Fin.rev a).1
              rw [Fin.val_rev, Fin.val_rev]
              have ha := a.2; have hb := b.2; have hab' : a.1 ≤ b.1 := hab; omega
            · ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
              have hrb : (rev b).1 = Fintype.card (S.ChildType N) - (b.1 + 1) := Fin.val_rev b
              have hra : (rev a).1 = Fintype.card (S.ChildType N) - (a.1 + 1) := Fin.val_rev a
              rw [hrb, hra, hrev_c c]
              have ha := a.2; have hb := b.2; have hc := (e₀_ord.symm c).2; omega
        · change e₀_ord (Fin.rev ⟨0, by omega⟩) = e₀
          have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin (Fintype.card (S.ChildType N))) = idx0 := by
            apply Fin.ext
            rw [Fin.val_rev, hlast]
          rw [hrev0]; exact hidx0_app
    obtain ⟨e, he_lin, he0⟩ := hex_e
    refine ⟨e, he_lin, he0, fun a b ↦ ?_⟩
    have he0_symm : e.symm e₀ = ⟨0, by omega⟩ := by
      rw [← he0, Equiv.symm_apply_apply]
    constructor
    · intro hlt
      have hab_ne : a ≠ b := fun h ↦ ne_of_lt hlt (congrArg e.symm h)
      let I : Finset (S.ChildType N) :=
        Finset.univ.filter fun c ↦ ⟨0, by omega⟩ ≤ e.symm c ∧ e.symm c ≤ e.symm a
      have hImem : I ∈ (S.quotSystem N hN).family :=
        ((S.quotSystem N hN).isLinearOrder_iff e |>.1 he_lin I).2
          ⟨⟨0, by omega⟩, e.symm a, by simp [Fin.le_def], rfl⟩
      refine ⟨hab_ne, S.childUnion N I, ((S.mem_quotSystem_iff hN I).1 hImem).2, ?_, ?_,
        S.childUnion_subset I, ?_⟩
      · intro u hu
        refine Finset.mem_biUnion.2 ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hu⟩
        rw [he0_symm]; simp [Fin.le_def]
      · intro u hu
        refine Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hu⟩
        simp [Fin.le_def]
      · rw [Finset.disjoint_left]
        intro u hub huI
        rcases Finset.mem_biUnion.1 huI with ⟨c, hcI, huc⟩
        have hbc : b = c := by
          by_contra hne
          exact Finset.disjoint_left.1 (S.children_disjoint hne) hub huc
        have hc_le : (e.symm c).1 ≤ (e.symm a).1 := (Finset.mem_filter.1 hcI).2.2
        have hlt' : (e.symm a).1 < (e.symm b).1 := hlt
        rw [hbc] at hlt'; omega
    · rintro ⟨hab_ne, F, hFF, he0F, haF, hFN, hdisj⟩
      by_cases ha0 : a = e₀
      · subst ha0
        rw [he0_symm]
        have hbne0 : (e.symm b).1 ≠ 0 := fun h ↦ hab_ne (e.symm.injective (by
          rw [he0_symm]; exact Fin.ext h.symm))
        change 0 < (e.symm b).1; omega
      · have hnot_ch : ∀ c : S.ChildType N, ¬ F ⊆ c.1.1 := by
          intro c hFc
          by_cases hc0 : c = e₀
          · subst hc0
            obtain ⟨u, hua⟩ := S.strongLaminar.nonempty_of_mem a.1.1 a.1.2
            exact Finset.disjoint_left.1 (S.children_disjoint ha0) hua (hFc (haF hua))
          · obtain ⟨u, hue0⟩ := S.strongLaminar.nonempty_of_mem e₀.1.1 e₀.1.2
            exact Finset.disjoint_left.1 (S.children_disjoint (Ne.symm hc0)) hue0 (hFc (he0F hue0))
        obtain ⟨I, hI2, hFI⟩ := S.eq_childUnion_of_subset_not_child hN hFF hFN hnot_ch
        have hImem : I ∈ (S.quotSystem N hN).family :=
          (S.mem_quotSystem_iff hN I).2 ⟨Finset.card_pos.1 (by omega), hFI ▸ hFF⟩
        obtain ⟨p, q, hpq, hIeq⟩ := ((S.quotSystem N hN).isLinearOrder_iff e |>.1 he_lin I).1 hImem
        have he0I : e₀ ∈ I := by
          obtain ⟨u, hue0⟩ := S.strongLaminar.nonempty_of_mem e₀.1.1 e₀.1.2
          rcases Finset.mem_biUnion.1 (hFI ▸ he0F hue0) with ⟨c, hcI, huc⟩
          have hce0 : c = e₀ := by
            by_contra hne; exact Finset.disjoint_left.1 (S.children_disjoint hne) huc hue0
          exact hce0 ▸ hcI
        have haI : a ∈ I := by
          obtain ⟨u, hua⟩ := S.strongLaminar.nonempty_of_mem a.1.1 a.1.2
          rcases Finset.mem_biUnion.1 (hFI ▸ haF hua) with ⟨c, hcI, huc⟩
          have hca : c = a := by
            by_contra hne; exact Finset.disjoint_left.1 (S.children_disjoint hne) huc hua
          exact hca ▸ hcI
        have hb_notI : b ∉ I := by
          intro hbI
          obtain ⟨u, hub⟩ := S.strongLaminar.nonempty_of_mem b.1.1 b.1.2
          exact Finset.disjoint_left.1 hdisj hub (hFI ▸ Finset.mem_biUnion.2 ⟨b, hbI, hub⟩)
        have hp0 : p.1 = 0 := by
          have hm := (Finset.mem_filter.1 (hIeq ▸ he0I)).2.1
          rw [he0_symm] at hm
          have : p.1 ≤ 0 := hm; omega
        have haq : (e.symm a).1 ≤ q.1 := (Finset.mem_filter.1 (hIeq ▸ haI)).2.2
        have hbq : q.1 < (e.symm b).1 := by
          by_contra hle
          apply hb_notI
          rw [hIeq]; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · change p.1 ≤ (e.symm b).1; omega
          · change (e.symm b).1 ≤ q.1; omega
        change (e.symm a).1 < (e.symm b).1; omega

/-! ### Weakly-Partitive Tree Structure `(T, λ, <)` and Exact Reconstruction -/

/-- The three node labels of inner nodes in a weakly-partitive tree (`main.tex:215`). -/
inductive PartitiveNodeKind : Type
  | complete : PartitiveNodeKind
  | linear : PartitiveNodeKind
  | prime : PartitiveNodeKind
deriving DecidableEq

/-- Relational symbols `{desc, isComplete, isLinear, isPrime, lt}` for a weakly-partitive tree
`(T, λ, <)` (`main.tex:216-218`). -/
inductive PartitiveTreeRelSym : ℕ → Type
  | desc : PartitiveTreeRelSym 2
  | isComplete : PartitiveTreeRelSym 1
  | isLinear : PartitiveTreeRelSym 1
  | isPrime : PartitiveTreeRelSym 1
  | lt : PartitiveTreeRelSym 2

/-- Vocabulary `{desc, isComplete, isLinear, isPrime, lt}` of weakly-partitive trees `(T, λ, <)`. -/
@[expose] def partitiveTreeVocab : ExtVocab where
  Rel := PartitiveTreeRelSym
  SetPred _ := Empty

/-- Augmented vocabulary `{desc, isComplete, isLinear, isPrime, lt, repLeaf}` carrying also the
binary leaf-leader relation from `laminarOverlayWithLeaderTransduction`. -/
inductive PartitiveTreeLeaderRelSym : ℕ → Type
  | desc : PartitiveTreeLeaderRelSym 2
  | isComplete : PartitiveTreeLeaderRelSym 1
  | isLinear : PartitiveTreeLeaderRelSym 1
  | isPrime : PartitiveTreeLeaderRelSym 1
  | lt : PartitiveTreeLeaderRelSym 2
  | repLeaf : PartitiveTreeLeaderRelSym 2

/-- Vocabulary `{desc, isComplete, isLinear, isPrime, lt, repLeaf}`. -/
@[expose] def partitiveTreeLeaderVocab : ExtVocab where
  Rel := PartitiveTreeLeaderRelSym
  SetPred _ := Empty

/-- Predicate stating that a strict binary relation `lt` on `S.strongLaminar.Node` is a valid
weakly-partitive sibling ordering: it linearly orders the children of every Linear inner node
compatibly with `S.quotSystem`, and relates no other pairs. -/
def IsValidPartitiveOrder (lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop) : Prop :=
  (∀ x y, lt x y →
    ∃ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
      (S.quotSystem N hN).IsLinear ∧
      S.strongLaminar.laminarTree.IsChild x N ∧ S.strongLaminar.laminarTree.IsChild y N) ∧
  (∀ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
    (S.quotSystem N hN).IsLinear →
    ∃ e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N,
      (S.quotSystem N hN).IsLinearOrder e ∧
      ∀ a b : S.ChildType N, lt a.1 b.1 ↔ e.symm a < e.symm b)

theorem isValidPartitiveOrder_iff (lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop) :
    S.IsValidPartitiveOrder lt ↔
      (∀ x y, lt x y →
        ∃ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
          (S.quotSystem N hN).IsLinear ∧
          S.strongLaminar.laminarTree.IsChild x N ∧ S.strongLaminar.laminarTree.IsChild y N) ∧
      (∀ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
        (S.quotSystem N hN).IsLinear →
        ∃ e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N,
          (S.quotSystem N hN).IsLinearOrder e ∧
          ∀ a b : S.ChildType N, lt a.1 b.1 ↔ e.symm a < e.symm b) := by rfl

/-- The weakly-partitive tree `(T, λ, <)` modelled as a `partitiveTreeVocab`-structure for any
valid sibling ordering `lt`. -/
@[expose] noncomputable def partitiveTreeStruct
    (lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop) :
    ExtStructure.{u} partitiveTreeVocab where
  Univ := S.strongLaminar.Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => S.strongLaminar.laminarTree.desc (xs 0) (xs 1)
    | .isComplete, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsComplete
    | .isLinear, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsLinear
    | .isPrime, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsPrime
    | .lt, xs => lt (xs 0) (xs 1)
  setPredMap P := nomatch P

/-- The augmented weakly-partitive tree `(T, λ, <, repLeaf)` carrying a leaf-leader map `lead`. -/
@[expose] noncomputable def partitiveTreeWithLeaderStruct
    (lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop)
    (lead : S.strongLaminar.Node → U) :
    ExtStructure.{u} partitiveTreeLeaderVocab where
  Univ := S.strongLaminar.Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => S.strongLaminar.laminarTree.desc (xs 0) (xs 1)
    | .isComplete, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsComplete
    | .isLinear, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsLinear
    | .isPrime, xs =>
        ∃ hN : S.strongLaminar.laminarTree.IsInner (xs 0),
          (S.quotSystem (xs 0) hN).IsPrime
    | .lt, xs => lt (xs 0) (xs 1)
    | .repLeaf, xs => xs 0 = S.strongLaminar.leafEmb (lead (xs 1))
  setPredMap P := nomatch P

/-- Exact reconstruction of `S.family` from its weakly-partitive tree `(T, λ, <)`:
a subset `F ⊆ U` belongs to `S.family` iff `F` is a strong node of `T`, a union of `≥ 2` children
of a Complete node, or a non-singleton `<`-interval of children of a Linear node. -/
theorem mem_family_iff_of_tree
    {lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop}
    (hlt : S.IsValidPartitiveOrder lt) (F : Finset U) :
    F ∈ S.family ↔
      (∃ N : S.strongLaminar.Node, F = N.1) ∨
      (∃ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
        (S.quotSystem N hN).IsComplete ∧
        ∃ I : Finset (S.ChildType N), 2 ≤ I.card ∧ F = S.childUnion N I) ∨
      (∃ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
        (S.quotSystem N hN).IsLinear ∧
        ∃ a b : S.ChildType N, lt a.1 b.1 ∧
          ∃ I : Finset (S.ChildType N),
            (∀ c : S.ChildType N, c ∈ I ↔ (c = a ∨ lt a.1 c.1) ∧ (c = b ∨ lt c.1 b.1)) ∧
            F = S.childUnion N I) := by
  classical
  constructor
  · intro hFF
    by_cases hstrong : S.IsStrong F
    · exact Or.inl ⟨⟨F, S.mem_strongLaminar_iff.2 hstrong⟩, rfl⟩
    · let above := S.strongLaminar.family.filter fun G ↦ F ⊆ G
      have habove_ne : above.Nonempty :=
        ⟨Finset.univ, Finset.mem_filter.2 ⟨S.strongLaminar.univ_mem, Finset.subset_univ F⟩⟩
      obtain ⟨Nval, hN_mem, hN_min⟩ := Finset.exists_min_image above Finset.card habove_ne
      rcases Finset.mem_filter.1 hN_mem with ⟨hN_strong, hFN⟩
      let N : S.strongLaminar.Node := ⟨Nval, hN_strong⟩
      have hFN_ne : F ≠ N.1 := fun heq ↦ hstrong (heq ▸ S.mem_strongLaminar_iff.1 hN_strong)
      have hNinner : S.strongLaminar.laminarTree.IsInner N := by
        rw [RootedTree.isInner_iff, RootedTree.isLeaf_iff]
        push Not
        obtain ⟨u, huF⟩ := S.nonempty_of_mem F hFF
        refine ⟨S.strongLaminar.leafEmb u, Finset.singleton_subset_iff.2 (hFN huF), ?_⟩
        intro hEq
        have hNsing : N.1 = {u} := (congrArg Subtype.val hEq).symm
        have hFu : F = {u} := by
          ext x
          exact ⟨fun hx ↦ hNsing ▸ hFN hx, fun hx ↦ (Finset.mem_singleton.1 hx) ▸ huF⟩
        exact hFN_ne (hFu.trans hNsing.symm)
      have hnot_ch : ∀ c : S.ChildType N, ¬ F ⊆ c.1.1 := by
        intro c hFc
        have hle := hN_min c.1.1 (Finset.mem_filter.2 ⟨c.1.2, hFc⟩)
        have hsub : c.1.1 ⊆ Nval := (S.childType_isChild c).desc
        have hlt : c.1.1.card < Nval.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2
            ⟨hsub, fun h ↦ (S.childType_isChild c).ne (Subtype.ext h)⟩)
        omega
      obtain ⟨I, hI2, hFI⟩ := S.eq_childUnion_of_subset_not_child hNinner hFF hFN hnot_ch
      have hImem : I ∈ (S.quotSystem N hNinner).family :=
        (S.mem_quotSystem_iff hNinner I).2 ⟨Finset.card_pos.1 (by omega), hFI ▸ hFF⟩
      have hcard2 := S.card_childType_ge_two hNinner
      have hprim := S.quotSystem_isPrimitive hNinner
      rcases (S.quotSystem N hNinner).thm_chein_habib_maurer hcard2 hprim with
        hcomp | hlin | hpr
      · exact Or.inr (Or.inl ⟨N, hNinner, hcomp, I, hI2, hFI⟩)
      · rcases hlt.2 N hNinner hlin with ⟨e, he_lin, he_lt⟩
        obtain ⟨ia, ib, hab, hIeq⟩ :=
          ((S.quotSystem N hNinner).isLinearOrder_iff e |>.1 he_lin I).1 hImem
        have hlt_ab : ia < ib := by
          refine lt_of_le_of_ne hab fun hEq ↦ ?_
          subst hEq
          have hIsing : I = {e ia} := by
            rw [hIeq]; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro ⟨h1, h2⟩
              exact e.symm_apply_eq.1 (le_antisymm h2 h1)
            · rintro rfl; simp
          rw [hIsing, Finset.card_singleton] at hI2; omega
        right; right
        refine ⟨N, hNinner, hlin, e ia, e ib,
          (he_lt (e ia) (e ib)).2 (by simpa using hlt_ab), I, ?_, hFI⟩
        intro c
        rw [hIeq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_lt, Equiv.symm_apply_apply]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨(eq_or_lt_of_le h1).imp (fun h ↦ e.symm_apply_eq.1 h.symm) id,
                 (eq_or_lt_of_le h2).imp (fun h ↦ e.symm_apply_eq.1 h) id⟩
        · rintro ⟨h1 | h1, h2 | h2⟩
          · rw [h1, Equiv.symm_apply_apply]; exact ⟨le_rfl, hab⟩
          · rw [h1, Equiv.symm_apply_apply]; exact ⟨le_rfl, hab⟩
          · rw [h2, Equiv.symm_apply_apply]; exact ⟨hab, le_rfl⟩
          · exact ⟨le_of_lt h1, le_of_lt h2⟩
      · exfalso
        rcases ((S.quotSystem N hNinner).isPrime_iff.1 hpr).2 I hImem with h1 | hu
        · omega
        · exact hFN_ne (hFI.trans (by rw [hu, S.childUnion_univ hNinner]))
  · rintro (⟨N, rfl⟩ | ⟨N, hN, hcomp, I, hI2, rfl⟩ | ⟨N, hN, hlin, a, b, hab, I, hIspec, rfl⟩)
    · exact (S.isStrong_iff.1 (S.mem_strongLaminar_iff.1 N.2)).1
    · have hImem : I ∈ (S.quotSystem N hN).family :=
        ((S.quotSystem N hN).isComplete_iff.1 hcomp) I (Finset.card_pos.1 (by omega))
      exact ((S.mem_quotSystem_iff hN I).1 hImem).2
    · rcases hlt.2 N hN hlin with ⟨e, he_lin, he_lt⟩
      have hlt_ab : e.symm a < e.symm b := (he_lt a b).1 hab
      have hIeq : I =
          Finset.univ.filter fun c : S.ChildType N ↦ e.symm a ≤ e.symm c ∧ e.symm c ≤ e.symm b := by
        ext c
        rw [hIspec c]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_lt]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · rw [h1]; exact ⟨le_rfl, le_of_lt hlt_ab⟩
          · rw [h1]; exact ⟨le_rfl, le_of_lt hlt_ab⟩
          · rw [h2]; exact ⟨le_of_lt hlt_ab, le_rfl⟩
          · exact ⟨le_of_lt h1, le_of_lt h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨(eq_or_lt_of_le h1).imp (fun h ↦ (e.symm.injective h).symm) id,
                 (eq_or_lt_of_le h2).imp (fun h ↦ e.symm.injective h) id⟩
      rw [hIeq]
      have hImem : (Finset.univ.filter fun c : S.ChildType N ↦
          e.symm a ≤ e.symm c ∧ e.symm c ≤ e.symm b) ∈ (S.quotSystem N hN).family :=
        ((S.quotSystem N hN).isLinearOrder_iff e |>.1 he_lin _).2
          ⟨e.symm a, e.symm b, le_of_lt hlt_ab, rfl⟩
      exact ((S.mem_quotSystem_iff hN _).1 hImem).2

/-- Every weakly-partitive set system admits at least one valid sibling ordering `lt`. -/
theorem exists_isValidPartitiveOrder :
    ∃ lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop, S.IsValidPartitiveOrder lt := by
  classical
  have hchoice : ∀ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N),
      (S.quotSystem N hN).IsLinear →
      ∃ e : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N,
        (S.quotSystem N hN).IsLinearOrder e :=
    fun N hN hlin ↦ ((S.quotSystem N hN).isLinear_iff.1 hlin).2
  let lt : S.strongLaminar.Node → S.strongLaminar.Node → Prop := fun x y ↦
    ∃ (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N)
      (hlin : (S.quotSystem N hN).IsLinear)
      (hx : x ∈ S.strongLaminar.laminarTree.children N)
      (hy : y ∈ S.strongLaminar.laminarTree.children N),
      (hchoice N hN hlin).choose.symm ⟨x, hx⟩ < (hchoice N hN hlin).choose.symm ⟨y, hy⟩
  refine ⟨lt, ?_, ?_⟩
  · rintro x y ⟨N, hN, hlin, hx, hy, _⟩
    exact ⟨N, hN, hlin,
      S.strongLaminar.laminarTree.mem_children.1 hx,
      S.strongLaminar.laminarTree.mem_children.1 hy⟩
  · intro N hN hlin
    refine ⟨(hchoice N hN hlin).choose, (hchoice N hN hlin).choose_spec, fun a b ↦ ?_⟩
    constructor
    · rintro ⟨N', hN', hlin', ha', hb', hlt'⟩
      have hNN' : N' = N :=
        S.strongLaminar.laminarTree.isChild_unique_parent
          (S.strongLaminar.laminarTree.mem_children.1 ha') (S.childType_isChild a)
      subst hNN'
      exact hlt'
    · intro hlt'
      exact ⟨N, hN, hlin, a.2, b.2, hlt'⟩

/-! ### Transport Along a Bijection `e : U ≃ V` -/

omit [Fintype U] in
private theorem overlaps_map_iff {V : Type u} [DecidableEq V] (e : U ≃ V) (G₁ G₂ : Finset U) :
    Overlaps (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) ↔ Overlaps G₁ G₂ := by
  simp only [overlaps_iff_not_nestedOrDisjoint, Finset.nestedOrDisjoint_def]
  refine not_congr ?_
  have hsub : ∀ A B : Finset U, A.map e.toEmbedding ⊆ B.map e.toEmbedding ↔ A ⊆ B :=
    fun _ _ ↦ Finset.map_subset_map
  have hdisj : Disjoint (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) ↔ Disjoint G₁ G₂ :=
    Finset.disjoint_map e.toEmbedding
  rw [hsub G₁ G₂, hsub G₂ G₁, hdisj]

private def finsetMapEmb {V : Type u} (e : U ≃ V) : Finset U ↪ Finset V where
  toFun F := F.map e.toEmbedding
  inj' F₁ F₂ h := by
    ext u; have := Finset.ext_iff.1 h (e u); simpa using this

omit [Fintype U] [DecidableEq U] in
private theorem finsetMapEmb_apply {V : Type u} (e : U ≃ V) (F : Finset U) :
    finsetMapEmb e F = F.map e.toEmbedding := by rfl

/-- Transport a weakly-partitive set system along a bijection `e : U ≃ V`. -/
def mapEquiv {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V) : WeaklyPartitiveSystem V where
  family := S.family.map (finsetMapEmb e)
  univ_mem := by
    refine Finset.mem_map.2 ⟨Finset.univ, S.univ_mem, ?_⟩
    rw [finsetMapEmb_apply]
    ext v; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm v, e.apply_symm_apply v⟩
  nonempty_of_mem F hF := by
    rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
    rcases S.nonempty_of_mem G hG with ⟨u, hu⟩
    rw [finsetMapEmb_apply]
    exact ⟨e u, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩
  singleton_mem v := by
    refine Finset.mem_map.2 ⟨{e.symm v}, S.singleton_mem _, ?_⟩
    rw [finsetMapEmb_apply]
    ext y
    simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, exists_eq_left]
    exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  inter_mem F₁ F₂ hF₁ hF₂ hov := by
    rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
    rw [finsetMapEmb_apply] at hov ⊢
    have hEq : (G₁ ∩ G₂).map e.toEmbedding = G₁.map e.toEmbedding ∩ G₂.map e.toEmbedding := by
      ext x; simp
    exact hEq ▸ Finset.mem_map.2
      ⟨G₁ ∩ G₂, S.inter_mem hG₁ hG₂ ((overlaps_map_iff e G₁ G₂).1 hov), rfl⟩
  union_mem F₁ F₂ hF₁ hF₂ hov := by
    rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
    rw [finsetMapEmb_apply] at hov ⊢
    have hEq : (G₁ ∪ G₂).map e.toEmbedding = G₁.map e.toEmbedding ∪ G₂.map e.toEmbedding := by
      ext x; simp
    exact hEq ▸ Finset.mem_map.2
      ⟨G₁ ∪ G₂, S.union_mem hG₁ hG₂ ((overlaps_map_iff e G₁ G₂).1 hov), rfl⟩
  sdiff_mem F₁ F₂ hF₁ hF₂ hov := by
    rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
    rw [finsetMapEmb_apply] at hov ⊢
    have hEq : (G₁ \ G₂).map e.toEmbedding = G₁.map e.toEmbedding \ G₂.map e.toEmbedding := by
      ext x; simp
    exact hEq ▸ Finset.mem_map.2
      ⟨G₁ \ G₂, S.sdiff_mem hG₁ hG₂ ((overlaps_map_iff e G₁ G₂).1 hov), rfl⟩

/-- Membership in `(S.mapEquiv e).family`. -/
theorem mem_mapEquiv_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V) (F : Finset V) :
    F ∈ (S.mapEquiv e).family ↔ ∃ G ∈ S.family, G.map e.toEmbedding = F := by
  change F ∈ S.family.map (finsetMapEmb e) ↔ _
  simp only [Finset.mem_map, finsetMapEmb_apply]

/-- Mapped membership in `(S.mapEquiv e).family`. -/
theorem map_mem_mapEquiv_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (G : Finset U) :
    G.map e.toEmbedding ∈ (S.mapEquiv e).family ↔ G ∈ S.family := by
  rw [S.mem_mapEquiv_iff e]
  constructor
  · rintro ⟨G', hG', hEq⟩
    have : G' = G := by ext u; have := Finset.ext_iff.1 hEq (e u); simpa using this
    exact this ▸ hG'
  · intro hG; exact ⟨G, hG, rfl⟩

/-- Strong-set membership is preserved by `mapEquiv`. -/
theorem map_mem_strongLaminar_mapEquiv_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (G : Finset U) :
    G.map e.toEmbedding ∈ (S.mapEquiv e).strongLaminar.family ↔ G ∈ S.strongLaminar.family := by
  simp only [mem_strongLaminar_iff, isStrong_iff, S.map_mem_mapEquiv_iff e]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h H hH hov
    exact h (H.map e.toEmbedding) ((S.map_mem_mapEquiv_iff e H).2 hH)
      ((overlaps_map_iff e G H).2 hov)
  · intro h F hF hov
    rcases (S.mem_mapEquiv_iff e F).1 hF with ⟨H, hH, rfl⟩
    exact h H hH ((overlaps_map_iff e G H).1 hov)

/-- Bijection between strong-laminar tree nodes of `S` and `S.mapEquiv e`. -/
def mapEquivNode {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V) :
    S.strongLaminar.Node ≃ (S.mapEquiv e).strongLaminar.Node where
  toFun F := ⟨F.1.map e.toEmbedding, (S.map_mem_strongLaminar_mapEquiv_iff e F.1).2 F.2⟩
  invFun F := ⟨F.1.map e.symm.toEmbedding, by
    have hF : F.1 ∈ (S.mapEquiv e).family :=
      ((S.mapEquiv e).isStrong_iff.1 ((S.mapEquiv e).mem_strongLaminar_iff.1 F.2)).1
    rcases (S.mem_mapEquiv_iff e F.1).1 hF with ⟨G, _, hGF⟩
    have hEq : F.1.map e.symm.toEmbedding = G := by rw [← hGF]; ext u; simp
    exact hEq ▸ (S.map_mem_strongLaminar_mapEquiv_iff e G).1 (hGF ▸ F.2)⟩
  left_inv F := by apply Subtype.ext; ext u; simp
  right_inv F := by apply Subtype.ext; ext v; simp

/-- Value of `S.mapEquivNode e F`. -/
theorem mapEquivNode_val {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (F : S.strongLaminar.Node) :
    (S.mapEquivNode e F).1 = F.1.map e.toEmbedding := by rfl

/-- `mapEquivNode` commutes with `leafEmb`. -/
theorem mapEquiv_leafEmb {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V) (u : U) :
    S.mapEquivNode e (S.strongLaminar.leafEmb u) = (S.mapEquiv e).strongLaminar.leafEmb (e u) := by
  apply Subtype.ext
  change ({u} : Finset U).map e.toEmbedding = {e u}
  simp

/-- Descendant relation is preserved by `mapEquivNode`. -/
theorem mapEquiv_desc_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (F G : S.strongLaminar.Node) :
    (S.mapEquiv e).strongLaminar.laminarTree.desc (S.mapEquivNode e F) (S.mapEquivNode e G) ↔
      S.strongLaminar.laminarTree.desc F G := by
  change F.1.map e.toEmbedding ⊆ G.1.map e.toEmbedding ↔ F.1 ⊆ G.1
  exact Finset.map_subset_map

/-- Child relation is preserved by `mapEquivNode`. -/
theorem mapEquiv_isChild_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (c N : S.strongLaminar.Node) :
    (S.mapEquiv e).strongLaminar.laminarTree.IsChild (S.mapEquivNode e c) (S.mapEquivNode e N) ↔
      S.strongLaminar.laminarTree.IsChild c N := by
  simp only [RootedTree.isChild_iff, (S.mapEquivNode e).injective.ne_iff, S.mapEquiv_desc_iff e]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h z hcz hzN
    rcases h (S.mapEquivNode e z) ((S.mapEquiv_desc_iff e c z).2 hcz)
        ((S.mapEquiv_desc_iff e z N).2 hzN) with hz | hz
    · exact Or.inl ((S.mapEquivNode e).injective hz)
    · exact Or.inr ((S.mapEquivNode e).injective hz)
  · intro h z' hcz' hz'N
    have h1 := (S.mapEquiv_desc_iff e c ((S.mapEquivNode e).symm z')).1 (by simpa using hcz')
    have h2 := (S.mapEquiv_desc_iff e ((S.mapEquivNode e).symm z') N).1 (by simpa using hz'N)
    rcases h ((S.mapEquivNode e).symm z') h1 h2 with hz | hz
    · exact Or.inl (by simpa using congrArg (S.mapEquivNode e) hz)
    · exact Or.inr (by simpa using congrArg (S.mapEquivNode e) hz)

/-- Inner-node predicate is preserved by `mapEquivNode`. -/
theorem mapEquiv_isInner_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) :
    (S.mapEquiv e).strongLaminar.laminarTree.IsInner (S.mapEquivNode e N) ↔
      S.strongLaminar.laminarTree.IsInner N := by
  simp only [RootedTree.isInner_iff, RootedTree.isLeaf_iff]
  refine not_congr ?_
  constructor
  · intro h z hzN
    exact (S.mapEquivNode e).injective (h (S.mapEquivNode e z) ((S.mapEquiv_desc_iff e z N).2 hzN))
  · intro h z' hz'N
    have h1 := (S.mapEquiv_desc_iff e ((S.mapEquivNode e).symm z') N).1 (by simpa using hz'N)
    simpa using congrArg (S.mapEquivNode e) (h ((S.mapEquivNode e).symm z') h1)

/-- Child-type equivalence induced by `mapEquiv`. -/
def mapEquivChild {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) :
    S.ChildType N ≃ (S.mapEquiv e).ChildType (S.mapEquivNode e N) where
  toFun c := ⟨S.mapEquivNode e c.1, (S.mapEquiv e).strongLaminar.laminarTree.mem_children.2
    ((S.mapEquiv_isChild_iff e c.1 N).2 (S.childType_isChild c))⟩
  invFun c := ⟨(S.mapEquivNode e).symm c.1, S.strongLaminar.laminarTree.mem_children.2
    ((S.mapEquiv_isChild_iff e ((S.mapEquivNode e).symm c.1) N).1
      (by simpa using (S.mapEquiv e).childType_isChild c))⟩
  left_inv c := by apply Subtype.ext; exact (S.mapEquivNode e).symm_apply_apply c.1
  right_inv c := by apply Subtype.ext; exact (S.mapEquivNode e).apply_symm_apply c.1

/-- Quotient-family membership is preserved by `mapEquivChild`. -/
theorem mapEquiv_quotSystem_mem_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N)
    (I : Finset (S.ChildType N)) :
    I.map (S.mapEquivChild e N).toEmbedding ∈
        ((S.mapEquiv e).quotSystem (S.mapEquivNode e N)
          ((S.mapEquiv_isInner_iff e N).2 hN)).family ↔
      I ∈ (S.quotSystem N hN).family := by
  rw [(S.mapEquiv e).mem_quotSystem_iff ((S.mapEquiv_isInner_iff e N).2 hN),
    S.mem_quotSystem_iff hN]
  have hU : (S.mapEquiv e).childUnion (S.mapEquivNode e N)
      (I.map (S.mapEquivChild e N).toEmbedding) =
      (S.childUnion N I).map e.toEmbedding := by
    ext x
    simp only [childUnion, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨c, hcI, rfl⟩, hxc⟩
      rcases Finset.mem_map.1 hxc with ⟨u, huc, rfl⟩
      exact ⟨u, ⟨c, hcI, huc⟩, rfl⟩
    · rintro ⟨u, ⟨c, hcI, huc⟩, rfl⟩
      exact ⟨S.mapEquivChild e N c, ⟨c, hcI, rfl⟩, Finset.mem_map.2 ⟨u, huc, rfl⟩⟩
  rw [hU, Finset.map_nonempty, S.map_mem_mapEquiv_iff e]

/-- Completeness of quotient systems is preserved by `mapEquiv`. -/
theorem mapEquiv_isComplete_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N) :
    ((S.mapEquiv e).quotSystem (S.mapEquivNode e N)
        ((S.mapEquiv_isInner_iff e N).2 hN)).IsComplete ↔
      (S.quotSystem N hN).IsComplete := by
  rw [isComplete_iff, isComplete_iff]
  constructor
  · intro h I hIne
    exact (S.mapEquiv_quotSystem_mem_iff e N hN I).1 (h _ hIne.map)
  · intro h I₁ hI₁ne
    let I := I₁.map (S.mapEquivChild e N).symm.toEmbedding
    have hIeq : I.map (S.mapEquivChild e N).toEmbedding = I₁ := by ext c; simp [I]
    exact hIeq ▸ (S.mapEquiv_quotSystem_mem_iff e N hN I).2 (h I hI₁ne.map)

/-- Primality of quotient systems is preserved by `mapEquiv`. -/
theorem mapEquiv_isPrime_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N) :
    ((S.mapEquiv e).quotSystem (S.mapEquivNode e N)
        ((S.mapEquiv_isInner_iff e N).2 hN)).IsPrime ↔
      (S.quotSystem N hN).IsPrime := by
  rw [isPrime_iff, isPrime_iff, S.mapEquiv_isComplete_iff e N hN]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h I hIm
    rcases h _ ((S.mapEquiv_quotSystem_mem_iff e N hN I).2 hIm) with h1 | hu
    · rw [Finset.card_map] at h1; exact Or.inl h1
    · right; ext c
      have hm : S.mapEquivChild e N c ∈ I.map (S.mapEquivChild e N).toEmbedding :=
        hu.symm ▸ Finset.mem_univ _
      simpa using hm
  · intro h I₁ hI₁m
    let I := I₁.map (S.mapEquivChild e N).symm.toEmbedding
    have hIeq : I.map (S.mapEquivChild e N).toEmbedding = I₁ := by ext c; simp [I]
    rcases h I ((S.mapEquiv_quotSystem_mem_iff e N hN I).1 (hIeq ▸ hI₁m)) with h1 | hu
    · left; rw [← hIeq, Finset.card_map]; exact h1
    · right; rw [← hIeq, hu]; ext c
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨(S.mapEquivChild e N).symm c, (S.mapEquivChild e N).apply_symm_apply c⟩

/-- Linear-order witnessing on quotient systems is preserved by `mapEquiv`. -/
theorem mapEquiv_isLinearOrder_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N)
    (σ : Fin (Fintype.card (S.ChildType N)) ≃ S.ChildType N) :
    ((S.mapEquiv e).quotSystem (S.mapEquivNode e N)
        ((S.mapEquiv_isInner_iff e N).2 hN)).IsLinearOrder
        ((Fin.castOrderIso (Fintype.card_congr (S.mapEquivChild e N)).symm).toEquiv.trans
          (σ.trans (S.mapEquivChild e N))) ↔
      (S.quotSystem N hN).IsLinearOrder σ := by
  let cEq := Fintype.card_congr (S.mapEquivChild e N)
  let σ' := (Fin.castOrderIso cEq.symm).toEquiv.trans (σ.trans (S.mapEquivChild e N))
  rw [isLinearOrder_iff, isLinearOrder_iff]
  have hcast : ∀ (a b : Fin (Fintype.card (S.ChildType N))) (c : S.ChildType N),
      (Fin.castOrderIso cEq a ≤ σ'.symm (S.mapEquivChild e N c) ∧
        σ'.symm (S.mapEquivChild e N c) ≤ Fin.castOrderIso cEq b) ↔
      (a ≤ σ.symm c ∧ σ.symm c ≤ b) := fun a b c ↦ by
    have hσ' : σ'.symm (S.mapEquivChild e N c) = Fin.castOrderIso cEq (σ.symm c) := by
      simp [σ', Equiv.trans_apply]
    rw [hσ']
    exact and_congr (Fin.castOrderIso cEq).le_iff_le (Fin.castOrderIso cEq).le_iff_le
  have hfwd : ∀ (I : Finset (S.ChildType N)),
      (∃ a₁ b₁, a₁ ≤ b₁ ∧
        I.map (S.mapEquivChild e N).toEmbedding =
          Finset.univ.filter fun c₁ ↦ a₁ ≤ σ'.symm c₁ ∧ σ'.symm c₁ ≤ b₁) ↔
      (∃ a b, a ≤ b ∧ I = Finset.univ.filter fun c ↦ a ≤ σ.symm c ∧ σ.symm c ≤ b) := fun I ↦ by
    constructor
    · rintro ⟨a₁, b₁, hab₁, hEq⟩
      let a := Fin.castOrderIso cEq.symm a₁
      let b := Fin.castOrderIso cEq.symm b₁
      refine ⟨a, b, (Fin.castOrderIso cEq.symm).le_iff_le.2 hab₁, ?_⟩
      ext c
      have hm : S.mapEquivChild e N c ∈ I.map (S.mapEquivChild e N).toEmbedding ↔ c ∈ I := by simp
      rw [← hm, hEq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha : a₁ = Fin.castOrderIso cEq a := by simp [a]
      have hb : b₁ = Fin.castOrderIso cEq b := by simp [b]
      rw [ha, hb]; exact hcast a b c
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨Fin.castOrderIso cEq a, Fin.castOrderIso cEq b,
        (Fin.castOrderIso cEq).le_iff_le.2 hab, ?_⟩
      ext c₁
      let c := (S.mapEquivChild e N).symm c₁
      have hc₁ : c₁ = S.mapEquivChild e N c := ((S.mapEquivChild e N).apply_symm_apply c₁).symm
      rw [hc₁]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        Equiv.coe_toEmbedding, true_and]
      constructor
      · rintro ⟨c', hc', hcc'⟩
        exact (hcast a b c).2 (((S.mapEquivChild e N).injective hcc') ▸ hc')
      · intro hc'
        exact ⟨c, (hcast a b c).1 hc', rfl⟩
  constructor
  · intro h I
    rw [← S.mapEquiv_quotSystem_mem_iff e N hN I, h, hfwd I]
  · intro h I₁
    let I := I₁.map (S.mapEquivChild e N).symm.toEmbedding
    have hIeq : I.map (S.mapEquivChild e N).toEmbedding = I₁ := by ext c; simp [I]
    rw [← hIeq, S.mapEquiv_quotSystem_mem_iff e N hN I, h, ← hfwd I]

/-- Linearity of quotient systems is preserved by `mapEquiv`. -/
theorem mapEquiv_isLinear_iff {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    (N : S.strongLaminar.Node) (hN : S.strongLaminar.laminarTree.IsInner N) :
    ((S.mapEquiv e).quotSystem (S.mapEquivNode e N)
        ((S.mapEquiv_isInner_iff e N).2 hN)).IsLinear ↔
      (S.quotSystem N hN).IsLinear := by
  rw [isLinear_iff, isLinear_iff, S.mapEquiv_isComplete_iff e N hN]
  refine and_congr Iff.rfl ?_
  let cEq := Fintype.card_congr (S.mapEquivChild e N)
  constructor
  · rintro ⟨σ', hσ'⟩
    let σ := (Fin.castOrderIso cEq).toEquiv.trans (σ'.trans (S.mapEquivChild e N).symm)
    refine ⟨σ, (S.mapEquiv_isLinearOrder_iff e N hN σ).1 ?_⟩
    have hEq : (Fin.castOrderIso cEq.symm).toEquiv.trans
        (σ.trans (S.mapEquivChild e N)) = σ' := by
      ext i; simp [σ]
    rwa [hEq]
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (S.mapEquiv_isLinearOrder_iff e N hN σ).2 hσ⟩

/-- Pulling back a valid sibling order on `S.mapEquiv e` along `S.mapEquivNode e` yields a valid
sibling order on `S`. -/
theorem mapEquiv_isValidPartitiveOrder {V : Type u} [Fintype V] [DecidableEq V] (e : U ≃ V)
    {lt' : (S.mapEquiv e).strongLaminar.Node → (S.mapEquiv e).strongLaminar.Node → Prop}
    (hlt' : (S.mapEquiv e).IsValidPartitiveOrder lt') :
    S.IsValidPartitiveOrder (fun x y ↦ lt' (S.mapEquivNode e x) (S.mapEquivNode e y)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases hlt'.1 (S.mapEquivNode e x) (S.mapEquivNode e y) hxy with
      ⟨N₁, hN₁, hlin₁, hchx₁, hchy₁⟩
    obtain ⟨N, rfl⟩ := (S.mapEquivNode e).surjective N₁
    have hN : S.strongLaminar.laminarTree.IsInner N := (S.mapEquiv_isInner_iff e N).1 hN₁
    exact ⟨N, hN, (S.mapEquiv_isLinear_iff e N hN).1 hlin₁,
      (S.mapEquiv_isChild_iff e x N).1 hchx₁, (S.mapEquiv_isChild_iff e y N).1 hchy₁⟩
  · intro N hN hlin
    rcases hlt'.2 (S.mapEquivNode e N) ((S.mapEquiv_isInner_iff e N).2 hN)
        ((S.mapEquiv_isLinear_iff e N hN).2 hlin) with ⟨σ', hσ'_lin, hσ'_lt⟩
    let cEq := Fintype.card_congr (S.mapEquivChild e N)
    let σ := (Fin.castOrderIso cEq).toEquiv.trans (σ'.trans (S.mapEquivChild e N).symm)
    have hEq : (Fin.castOrderIso cEq.symm).toEquiv.trans
        (σ.trans (S.mapEquivChild e N)) = σ' := by
      ext i; simp [σ]
    refine ⟨σ, (S.mapEquiv_isLinearOrder_iff e N hN σ).1 (hEq.symm ▸ hσ'_lin), fun a b ↦ ?_⟩
    have hlt_ab := hσ'_lt (S.mapEquivChild e N a) (S.mapEquivChild e N b)
    change lt' (S.mapEquivNode e a.1) (S.mapEquivNode e b.1) ↔
      σ'.symm (S.mapEquivChild e N a) < σ'.symm (S.mapEquivChild e N b) at hlt_ab
    dsimp only
    rw [hlt_ab]
    have ha : σ.symm a = Fin.castOrderIso cEq.symm (σ'.symm (S.mapEquivChild e N a)) := by
      simp [σ, Equiv.trans_apply]
    have hb : σ.symm b = Fin.castOrderIso cEq.symm (σ'.symm (S.mapEquivChild e N b)) := by
      simp [σ, Equiv.trans_apply]
    rw [ha, hb]
    exact (Fin.castOrderIso cEq.symm).lt_iff_lt.symm

end WeaklyPartitiveSystem

end Papers.arxiv_2512_02617
