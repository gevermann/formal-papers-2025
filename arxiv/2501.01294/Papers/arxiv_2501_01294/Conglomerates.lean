module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.Defs

/-!
# Conglomerates, Peeled Mountains, and Intersection Bounds

Formalization of the structural, degree-peeling, and intersection theory of conglomerates in a
mountain from Section 5 ("Mountains") of Reiher and Schülke
(*Minimum degree in simplicial complexes*, `arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.Mountain.card_le_of_three_le_filter_degree_le`: if every
  inclusion-maximal edge of `𝔅₁` contains at least three vertices of degree at most `2 ^ d - m`
  (with `3 ≤ m`), then every edge of `𝔅₁` has cardinality at most `d`.
- `Papers.arxiv_2501_01294.IsConglomerate`: `(d + 1)`-subsets `K ⊆ V` containing a vertex `x ∈ K`
  missing from `𝔅₁` on at most `m` subsets of `K` through `x`, together with `isConglomerate_def`,
  `IsConglomerate.subset`, `IsConglomerate.card_eq`, and `IsConglomerate.exists_vertex`.
- `Papers.arxiv_2501_01294.IsConglomerate.card_powersetCard_inter_ge`,
  `Papers.arxiv_2501_01294.IsConglomerate.two_le_card_powersetCard_inter`,
  `Papers.arxiv_2501_01294.IsConglomerate.card_powerset_sdiff_le`,
  `Papers.arxiv_2501_01294.IsConglomerate.card_filter_mem_sdiff_le`,
  `Papers.arxiv_2501_01294.IsConglomerate.card_filter_mem_inter_ge`,
  `Papers.arxiv_2501_01294.IsConglomerate.powersetCard_two_subset`: structural density properties
  of conglomerates inside `𝔅₁`.
- `Papers.arxiv_2501_01294.subset_insert_neighbors_of_mem`,
  `Papers.arxiv_2501_01294.isConglomerate_insert_neighbors`,
  `Papers.arxiv_2501_01294.IsConglomerate.eq_insert_neighbors`: existence and uniqueness of the
  conglomerate containing a high-degree vertex of `𝔅₁`-pair degree `d`.
- `Papers.arxiv_2501_01294.IsConglomerate.three_le_card_sdiff`,
  `Papers.arxiv_2501_01294.IsConglomerate.card_inter_le_sub_two`,
  `Papers.arxiv_2501_01294.IsConglomerate.card_inter_le_one_of_four`: boundary-overlap and
  intersection bounds for conglomerates, including the `d = 4` pairwise intersection bound `≤ 1`.
- `Papers.arxiv_2501_01294.peeledMountain`, `Papers.arxiv_2501_01294.splitMountain`: the peeled
  mountain `𝔅₁'` and split mountain `𝔅_{t + 1}` associated with a subset `A`, together with
  `card_edges_peeledMountain_add_splitMountain`, `subset_of_mem_splitMountain`,
  `disjoint_of_mem_splitMountain`, `card_lt_of_mem_splitMountain`,
  `degree_peeledMountain_add_splitMountain_of_notMem`, `degree_peeledMountain_ge`, and
  `exists_subset_inter_splitMountain_nonempty`.

## Source correspondence

- `main.tex`, Section 5:
  - Claim 5.2 (`\label{cl:smalldegvtsexist}`, lines 1576–1602, edge-size consequence):
    `Mountain.card_le_of_three_le_filter_degree_le`.
  - Definition 5.4 (`\label{dfn:cong}`, lines 1740–1746): `IsConglomerate`.
  - Claim 5.5 (`\label{cl:interactionconglob1}`, lines 1750–1809):
    `IsConglomerate.card_powersetCard_inter_ge`,
    `IsConglomerate.two_le_card_powersetCard_inter`,
    `IsConglomerate.card_powerset_sdiff_le`,
    `IsConglomerate.card_filter_mem_sdiff_le`,
    `IsConglomerate.card_filter_mem_inter_ge`,
    `IsConglomerate.powersetCard_two_subset`.
  - Claim 5.6 (`\label{cl:weightheavyvts}`, lines 1812–1825):
    `subset_insert_neighbors_of_mem`, `isConglomerate_insert_neighbors`,
    `IsConglomerate.eq_insert_neighbors`.
  - Claim 5.7 (`\label{cl:largemtnedgeconglo}`, lines 1827–1848, first part) and lines 2167–2168:
    `IsConglomerate.three_le_card_sdiff`, `IsConglomerate.card_inter_le_sub_two`.
  - Claim 5.9 (`\label{clm:1802}`, lines 1992–2015):
    `IsConglomerate.card_inter_le_one_of_four`.
  - Unnumbered degree-peeling claim and Claim 5.10 ingredients (`\label{cl:conglointersection}`,
    lines 2019–2210): `peeledMountain`, `splitMountain`,
    `card_edges_peeledMountain_add_splitMountain`, `subset_of_mem_splitMountain`,
    `disjoint_of_mem_splitMountain`, `card_lt_of_mem_splitMountain`,
    `degree_peeledMountain_add_splitMountain_of_notMem`, `degree_peeledMountain_ge`,
    `exists_subset_inter_splitMountain_nonempty`.

## Formalization Notes

- Formalization note on the `d ≥ 5` peeled-mountain degree estimate (lines 2115–2120, Case 2): in
  the partition of `𝒬 = {L ⊆ K : x ∈ L ∧ L ∉ 𝔅₁}`, the singleton `{x}` lies in
  `𝒬₃ = {L ∈ 𝒬 : ¬ (A ⊆ L)}` and has cardinality `1` rather than `≥ 3`. Removing `{x}` before
  applying `L ↦ L ∪ A` yields `|𝒬₃| ≤ ε + 1` and `δ ≤ 2ε + 2`; combined with `δ ≤ 2m - 1`, parity
  of `2(δ - ε)` still gives the paper's bound `δ - ε ≤ m` unchanged.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2501_01294

section CombinatorialHelpers

private lemma card_powerset_filter_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) :
    #(S.powerset.filter (x ∈ ·)) = 2 ^ (#S - 1) := by
  have himg : S.powerset.filter (x ∈ ·) = (S.erase x).powerset.image (insert x) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hA, hxA⟩
      exact ⟨A.erase x, Finset.erase_subset_erase x hA, Finset.insert_erase hxA⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.insert_subset hx (hT.trans (Finset.erase_subset x S)),
        Finset.mem_insert_self x T⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem hx]
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have h1 : x ∉ T₁ := fun h ↦ Finset.notMem_erase x S (hT₁ h)
    have h2 : x ∉ T₂ := fun h ↦ Finset.notMem_erase x S (hT₂ h)
    have hEr := congrArg (·.erase x) hEq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at hEr

private lemma card_powerset_filter_subset {α : Type*} [DecidableEq α] {S B : Finset α}
    (hBS : B ⊆ S) :
    #(S.powerset.filter (B ⊆ ·)) = 2 ^ (#S - #B) := by
  have himg : S.powerset.filter (B ⊆ ·) = (S \ B).powerset.image (B ∪ ·) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAS, hBA⟩
      refine ⟨A \ B, Finset.sdiff_subset_sdiff hAS Finset.Subset.rfl, ?_⟩
      exact Finset.union_sdiff_of_subset hBA
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.union_subset hBS (hT.trans sdiff_subset), Finset.subset_union_left⟩
  rw [himg, Finset.card_image_of_injOn]
  · have hsd := Finset.card_sdiff_add_card_eq_card hBS
    rw [Finset.card_powerset]
    congr 1
    omega
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have hd₁ : Disjoint B T₁ := disjoint_sdiff_self_right.mono_right hT₁
    have hd₂ : Disjoint B T₂ := disjoint_sdiff_self_right.mono_right hT₂
    have hSd := congrArg (· \ B) hEq
    rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hSd

private lemma card_powerset_le_one {α : Type*} (S : Finset α) :
    #(S.powerset.filter (fun A ↦ #A ≤ 1)) = #S + 1 := by
  classical
  have hEq : S.powerset.filter (fun A ↦ #A ≤ 1) =
      insert ∅ (S.image (fun y ↦ ({y} : Finset α))) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hAS, hle⟩
      rcases Nat.eq_zero_or_pos #A with h0 | hpos
      · left; exact Finset.card_eq_zero.mp h0
      · right
        have h1 : #A = 1 := by omega
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨y, Finset.singleton_subset_iff.mp hAS, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨Finset.empty_subset S, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hy, by simp⟩
  have hnot : (∅ : Finset α) ∉ S.image (fun y ↦ ({y} : Finset α)) := by simp
  rw [hEq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ Finset.singleton_injective]

private lemma two_mul_lt_two_pow_pred {d : ℕ} (hd : 4 ≤ d) :
    2 * d - 1 < 2 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.pow_succ']
    omega

private lemma two_mul_lt_three_mul_two_pow {d : ℕ} (hd : 5 ≤ d) :
    2 * d - 1 < 3 * 2 ^ (d - 3) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
      have heq : k + 1 - 3 = (k - 3) + 1 := by omega
      rw [heq, Nat.pow_succ']
    omega

private lemma card_powerset_two_le {α : Type*} (S : Finset α) :
    #(S.powerset.filter (fun F ↦ 2 ≤ #F)) + (#S + 1) = 2 ^ #S := by
  have hpart := Finset.card_filter_add_card_filter_not (s := S.powerset) (p := fun F ↦ 2 ≤ #F)
  have hnot : S.powerset.filter (fun F ↦ ¬ 2 ≤ #F) = S.powerset.filter (fun F ↦ #F ≤ 1) :=
    Finset.filter_congr fun _ _ ↦ by omega
  rwa [hnot, card_powerset_le_one S, Finset.card_powerset] at hpart

private lemma two_pow_add_two_pow_le (u v : ℕ) : 2 ^ u + 2 ^ v ≤ 2 ^ (u + v) + 1 := by
  induction u with
  | zero => simp; omega
  | succ k ih =>
    have hv : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    rw [Nat.pow_succ', Nat.succ_add, Nat.pow_succ']
    omega

private lemma two_le_card_of_mem_of_ne_singleton {α : Type*}
    {L : Finset α} {x : α} (hx : x ∈ L) (hne : L ≠ {x}) : 2 ≤ #L := by
  by_contra hlt2
  have hpos : 1 ≤ #L := Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (by omega : #L = 1)
  exact hne (congrArg (fun z ↦ ({z} : Finset α)) (Finset.mem_singleton.mp hx).symm)

private lemma injOn_sdiff_of_subset {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} {A : Finset α} (hsub : ∀ L ∈ 𝒮, A ⊆ L) :
    Set.InjOn (· \ A) (𝒮 : Set (Finset α)) := by
  intro L₁ h₁ L₂ h₂ hEq
  rw [Finset.mem_coe] at h₁ h₂
  dsimp only at hEq
  rw [← Finset.union_sdiff_of_subset (hsub L₁ h₁), hEq, Finset.union_sdiff_of_subset (hsub L₂ h₂)]

private lemma injOn_union_product {α : Type*} [DecidableEq α]
    {A W R : Finset α} {P : Finset (Finset α × Finset α)}
    (hAW : Disjoint A W) (hAR : Disjoint A R) (hWR : Disjoint W R)
    (hP : P ⊆ W.powerset ×ˢ R.powerset) :
    Set.InjOn (fun p : Finset α × Finset α ↦ A ∪ p.1 ∪ p.2)
      (P : Set (Finset α × Finset α)) := by
  rintro ⟨T₁, S₁⟩ h1 ⟨T₂, S₂⟩ h2 hEq
  dsimp only at hEq
  have h1' := Finset.mem_product.mp (hP (Finset.mem_coe.mp h1))
  have h2' := Finset.mem_product.mp (hP (Finset.mem_coe.mp h2))
  rw [Finset.mem_powerset, Finset.mem_powerset] at h1' h2'
  have rec_T : ∀ T S : Finset α, T ⊆ W → S ⊆ R → (A ∪ T ∪ S) ∩ W = T := by
    intro T S hT hS; ext v; simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hv, hvW⟩ ↦ ?_, fun hvT ↦ ⟨Or.inl (Or.inr hvT), hT hvT⟩⟩
    rcases hv with (hvA | hvT) | hvS
    · exact absurd hvW (Finset.disjoint_left.mp hAW hvA)
    · exact hvT
    · exact absurd (hS hvS) (Finset.disjoint_left.mp hWR hvW)
  have rec_S : ∀ T S : Finset α, T ⊆ W → S ⊆ R → (A ∪ T ∪ S) ∩ R = S := by
    intro T S hT hS; ext v; simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hv, hvR⟩ ↦ ?_, fun hvS ↦ ⟨Or.inr hvS, hS hvS⟩⟩
    rcases hv with (hvA | hvT) | hvS
    · exact absurd hvR (Finset.disjoint_left.mp hAR hvA)
    · exact absurd hvR (Finset.disjoint_left.mp hWR (hT hvT))
    · exact hvS
  exact Prod.ext
    (by rw [← rec_T T₁ S₁ h1'.1 h1'.2, ← rec_T T₂ S₂ h2'.1 h2'.2, hEq])
    (by rw [← rec_S T₁ S₁ h1'.1 h1'.2, ← rec_S T₂ S₂ h2'.1 h2'.2, hEq])

end CombinatorialHelpers

section MaximalEdgeBound

/-- If `3 ≤ m` and every inclusion-maximal edge `M` of a mountain `𝔅₁` contains at least three
vertices of `𝔅₁`-degree at most `2 ^ d - m`, then every edge of `𝔅₁` has cardinality at most
`d`. -/
theorem Mountain.card_le_of_three_le_filter_degree_le {α : Type*} [DecidableEq α]
    {𝔅₁ : Mountain α} {d m : ℕ} (hm : 3 ≤ m)
    (hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)))
    {F : Finset α} (hF : F ∈ 𝔅₁.edges) : #F ≤ d := by
  by_contra hlt
  have hdF : d + 1 ≤ #F := by omega
  have hSne : (𝔅₁.edges.filter (F ⊆ ·)).Nonempty :=
    ⟨F, Finset.mem_filter.mpr ⟨hF, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image (𝔅₁.edges.filter (F ⊆ ·)) (#·) hSne
  rw [Finset.mem_filter] at hM_mem
  have hmax : ∀ G ∈ 𝔅₁.edges, M ⊆ G → G = M := by
    intro G hG hMG
    have hGF : G ∈ 𝔅₁.edges.filter (F ⊆ ·) := Finset.mem_filter.mpr ⟨hG, hM_mem.2.trans hMG⟩
    exact (Finset.eq_of_subset_of_card_le hMG (hM_max G hGF)).symm
  have h3 := hmax3 M hM_mem.1 hmax
  obtain ⟨x, hx⟩ :=
    Finset.card_pos.mp (by omega : 0 < #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)))
  rw [Finset.mem_filter] at hx
  have hM2 : 2 ≤ #M := 𝔅₁.two_le_card hM_mem.1
  have hdM : d + 1 ≤ #M := hdF.trans (Finset.card_le_card hM_mem.2)
  have hsub : (M.powerset.filter (x ∈ ·)).erase {x} ⊆ 𝔅₁.edges.filter (x ∈ ·) := by
    intro A hA
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hA
    refine Finset.mem_filter.mpr
      ⟨𝔅₁.down_closed hM_mem.1 hA.2.1 (two_le_card_of_mem_of_ne_singleton hA.2.2 hA.1), hA.2.2⟩
  have hmem_sing : ({x} : Finset α) ∈ M.powerset.filter (x ∈ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx.1),
      Finset.mem_singleton_self x⟩
  have hdeg_ge : 2 ^ (#M - 1) - 1 ≤ 𝔅₁.degree x := by
    rw [Mountain.degree_def]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem_sing, card_powerset_filter_mem hx.1] at hcard
    exact hcard
  have hpow_ge : 2 ^ d ≤ 2 ^ (#M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow2 : 2 ≤ 2 ^ (#M - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (#M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end MaximalEdgeBound

section ConglomerateBasic

/-- A `(d + 1)`-element subset `K ⊆ V` is a `(d, m)`-conglomerate for a mountain `𝔅₁` if there is
a vertex `x ∈ K` contained in at most `m` subsets of `K` outside `𝔅₁`. -/
def IsConglomerate {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α) (𝔅₁ : Mountain α)
    (K : Finset α) : Prop :=
  K ⊆ V ∧ #K = d + 1 ∧ ∃ x ∈ K, #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤ m

/-- Definitional unfolding of `IsConglomerate`. -/
theorem isConglomerate_def {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α) (𝔅₁ : Mountain α)
    (K : Finset α) :
    IsConglomerate d m V 𝔅₁ K ↔
      K ⊆ V ∧ #K = d + 1 ∧ ∃ x ∈ K, #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤ m :=
  Iff.rfl

/-- Every conglomerate `K` is a subset of `V`. -/
theorem IsConglomerate.subset {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K : Finset α} (hK : IsConglomerate d m V 𝔅₁ K) : K ⊆ V :=
  hK.1

/-- Every conglomerate `K` has cardinality `d + 1`. -/
theorem IsConglomerate.card_eq {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K : Finset α} (hK : IsConglomerate d m V 𝔅₁ K) : #K = d + 1 :=
  hK.2.1

/-- Witness vertex `x ∈ K` missing from `𝔅₁` on at most `m` subsets of `K` containing `x`. -/
theorem IsConglomerate.exists_vertex {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K : Finset α} (hK : IsConglomerate d m V 𝔅₁ K) :
    ∃ x ∈ K, #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤ m :=
  hK.2.2

/-- A conglomerate `K` contains at least `d - m + 2` edges of `𝔅₁` of cardinality `d`. -/
theorem IsConglomerate.card_powersetCard_inter_ge {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hd : 4 ≤ d) (hmd : m ≤ d)
    (hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ d) (hK : IsConglomerate d m V 𝔅₁ K) :
    d - m + 2 ≤ #(K.powersetCard d ∩ 𝔅₁.edges) := by
  obtain ⟨x, hxK, hxsdiff⟩ := hK.exists_vertex
  set 𝒜 := K.powerset.filter (x ∈ ·)
  have h𝒜_card : #𝒜 = 2 ^ d := by
    rw [card_powerset_filter_mem hxK, hK.card_eq, Nat.add_sub_cancel]
  have hsplit : #(𝒜 ∩ 𝔅₁.edges) + #(𝒜 \ 𝔅₁.edges) = #𝒜 :=
    Finset.card_inter_add_card_sdiff 𝒜 𝔅₁.edges
  have hinter_ge : 2 ^ d - m ≤ #(𝒜 ∩ 𝔅₁.edges) := by omega
  have hsub_union : 𝒜 ∩ 𝔅₁.edges ⊆
      ((K.erase x).powerset.filter (fun T ↦ 1 ≤ #T ∧ #T ≤ d - 2)).image (insert x) ∪
        (K.powersetCard d ∩ 𝔅₁.edges) := by
    intro A hA
    rw [Finset.mem_inter] at hA
    have hA_mem : A ∈ 𝒜 := hA.1
    rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
    have hA_le : #A ≤ d := hcard1 A hA.2
    have hA_ge : 2 ≤ #A := 𝔅₁.two_le_card hA.2
    rcases eq_or_lt_of_le hA_le with hAd | hAlt
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hA_mem.1, hAd⟩, hA.2⟩)
    · refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨A.erase x, ?_, Finset.insert_erase hA_mem.2⟩)
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hcard_er : #(A.erase x) = #A - 1 := Finset.card_erase_of_mem hA_mem.2
      exact ⟨Finset.erase_subset_erase x hA_mem.1, by omega, by omega⟩
  set 𝒰 := (K.erase x).powerset.filter (fun T ↦ 1 ≤ #T ∧ #T ≤ d - 2)
  have hK_er_card : #(K.erase x) = d := by
    rw [Finset.card_erase_of_mem hxK, hK.card_eq, Nat.add_sub_cancel]
  have h𝒰_compl : (K.erase x).powerset.filter (fun T ↦ ¬ (1 ≤ #T ∧ #T ≤ d - 2)) =
      insert ∅ (insert (K.erase x) ((K.erase x).powersetCard (d - 1))) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hT, hnot⟩
      have hTle : #T ≤ d := hK_er_card ▸ Finset.card_le_card hT
      by_cases h0 : #T = 0
      · left; exact Finset.card_eq_zero.mp h0
      · right
        by_cases h1 : #T = d
        · left; exact Finset.eq_of_subset_of_card_le hT (hK_er_card.trans h1.symm).le
        · right; exact ⟨hT, by omega⟩
    · rintro (rfl | rfl | ⟨hT, hcardT⟩)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.Subset.rfl, by rw [hK_er_card]; omega⟩
      · exact ⟨hT, by omega⟩
  have h0_not : (∅ : Finset α) ∉ insert (K.erase x) ((K.erase x).powersetCard (d - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_powersetCard, not_or]
    exact ⟨fun h ↦ by
        have := congrArg Finset.card h; rw [Finset.card_empty, hK_er_card] at this; omega,
      fun ⟨_, hc⟩ ↦ by rw [Finset.card_empty] at hc; omega⟩
  have hKer_not : K.erase x ∉ (K.erase x).powersetCard (d - 1) := by
    rw [Finset.mem_powersetCard, hK_er_card]; omega
  have hcompl_card : #((K.erase x).powerset.filter (fun T ↦ ¬ (1 ≤ #T ∧ #T ≤ d - 2))) = d + 2 := by
    rw [h𝒰_compl, Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem hKer_not,
      Finset.card_powersetCard, hK_er_card, ← Nat.choose_symm (by omega : d - 1 ≤ d),
      show d - (d - 1) = 1 by omega, Nat.choose_one_right]
  have h𝒰_card : #𝒰 = 2 ^ d - d - 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (K.erase x).powerset) (p := fun T ↦ 1 ≤ #T ∧ #T ≤ d - 2)
    change #𝒰 + _ = _ at htot
    rw [Finset.card_powerset, hK_er_card, hcompl_card] at htot; omega
  have hunion_le : #(𝒜 ∩ 𝔅₁.edges) ≤ (2 ^ d - d - 2) + #(K.powersetCard d ∩ 𝔅₁.edges) :=
    (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq h𝒰_card) _))
  have hpow_gt : d + 2 ≤ 2 ^ d := by
    have h := two_mul_lt_two_pow_pred hd
    have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

/-- Every conglomerate `K` contains at least two `d`-element edges of `𝔅₁`. -/
theorem IsConglomerate.two_le_card_powersetCard_inter {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hd : 4 ≤ d) (hmd : m ≤ d)
    (hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ d) (hK : IsConglomerate d m V 𝔅₁ K) :
    2 ≤ #(K.powersetCard d ∩ 𝔅₁.edges) := by
  have h := hK.card_powersetCard_inter_ge hd hmd hcard1
  omega

/-- At most `d + 2 * m` subsets of a conglomerate `K` lie outside `𝔅₁`. -/
theorem IsConglomerate.card_powerset_sdiff_le {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hm : 1 ≤ m) (hK : IsConglomerate d m V 𝔅₁ K) :
    #(K.powerset \ 𝔅₁.edges) ≤ d + 2 * m := by
  obtain ⟨x, hxK, hxsdiff⟩ := hK.exists_vertex
  let 𝒮₀ := K.powerset.filter (fun A ↦ #A ≤ 1)
  let 𝒮₁ := (K.powerset.filter (fun A ↦ 2 ≤ #A ∧ x ∈ A)) \ 𝔅₁.edges
  let 𝒮₂ := (K.powerset.filter (fun A ↦ 2 ≤ #A ∧ x ∉ A)) \ 𝔅₁.edges
  have hsub : K.powerset \ 𝔅₁.edges ⊆ 𝒮₀ ∪ (𝒮₁ ∪ 𝒮₂) := by
    intro A hA
    rw [Finset.mem_sdiff, Finset.mem_powerset] at hA
    by_cases hle : #A ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1, hle⟩)
    · have h2 : 2 ≤ #A := by omega
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hA.1, h2, hxA⟩, hA.2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hA.1, h2, hxA⟩, hA.2⟩))
  have h𝒮₀_card : #𝒮₀ = d + 2 := by dsimp [𝒮₀]; rw [card_powerset_le_one K, hK.card_eq]
  have hx_mem_diff : ({x} : Finset α) ∈ (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hxK),
        Finset.mem_singleton_self x⟩,
      fun hxB ↦ by have := 𝔅₁.two_le_card hxB; simp at this⟩
  have h𝒮₁_sub : 𝒮₁ ⊆ ((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges).erase {x} := by
    intro A hA
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ by subst hEq; simp at hA, Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1.1, hA.1.2.2⟩, hA.2⟩⟩
  have h𝒮₁_le : #𝒮₁ ≤ m - 1 := by
    have h1 := Finset.card_le_card h𝒮₁_sub
    rw [Finset.card_erase_of_mem hx_mem_diff] at h1; omega
  have himg_sub : 𝒮₂.image (insert x) ⊆ 𝒮₁ := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hA
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hxK hA.1.1), ?_, Finset.mem_insert_self x A⟩,
      fun hins ↦ hA.2 (𝔅₁.down_closed hins (Finset.subset_insert x A) hA.1.2.1)⟩
    have := hA.1.2.1; rw [Finset.card_insert_of_notMem hA.1.2.2]; omega
  have hinj : Set.InjOn (insert x) (𝒮₂ : Set (Finset α)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hA₁ hA₂
    have hEr := congrArg (·.erase x) hEq
    rwa [Finset.erase_insert hA₁.1.2.2, Finset.erase_insert hA₂.1.2.2] at hEr
  have h𝒮₂_le : #𝒮₂ ≤ m - 1 :=
    (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card himg_sub).trans h𝒮₁_le
  have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-- For every vertex `z` in a conglomerate `K`, at most `2 * m - 1` subsets of `K` containing `z`
lie outside `𝔅₁`. -/
theorem IsConglomerate.card_filter_mem_sdiff_le {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hm : 1 ≤ m) (hK : IsConglomerate d m V 𝔅₁ K) {z : α} (hz : z ∈ K) :
    #((K.powerset.filter (z ∈ ·)) \ 𝔅₁.edges) ≤ 2 * m - 1 := by
  let 𝒯 := (K.erase z).powerset.filter (fun A ↦ #A ≤ 1)
  have h𝒯_sub : 𝒯 ⊆ (K.powerset \ 𝔅₁.edges).filter (z ∉ ·) := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_powerset.mpr (hA.1.trans (Finset.erase_subset z K)), fun hB ↦ ?_⟩,
      fun hzA ↦ Finset.notMem_erase z K (hA.1 hzA)⟩
    have := 𝔅₁.two_le_card hB; omega
  have h𝒯_card : #𝒯 = d + 1 := by
    dsimp [𝒯]; rw [card_powerset_le_one, Finset.card_erase_of_mem hz, hK.card_eq]; omega
  have hnotz_ge : d + 1 ≤ #((K.powerset \ 𝔅₁.edges).filter (z ∉ ·)) :=
    h𝒯_card ▸ Finset.card_le_card h𝒯_sub
  have heq : (K.powerset.filter (z ∈ ·)) \ 𝔅₁.edges =
      (K.powerset \ 𝔅₁.edges).filter (z ∈ ·) := by
    ext A; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hpart := Finset.card_filter_add_card_filter_not
    (s := K.powerset \ 𝔅₁.edges) (p := (z ∈ ·))
  have htot := hK.card_powerset_sdiff_le hm
  rw [heq]; omega

/-- For every vertex `z` in a conglomerate `K`, at least `2 ^ d - (2 * m - 1)` subsets of `K`
containing `z` belong to `𝔅₁`. -/
theorem IsConglomerate.card_filter_mem_inter_ge {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hm : 1 ≤ m) (hK : IsConglomerate d m V 𝔅₁ K) {z : α} (hz : z ∈ K) :
    2 ^ d - (2 * m - 1) ≤ #((K.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges) := by
  have hsdiff := hK.card_filter_mem_sdiff_le hm hz
  have hsplit := Finset.card_inter_add_card_sdiff (K.powerset.filter (z ∈ ·)) 𝔅₁.edges
  have htot : #(K.powerset.filter (z ∈ ·)) = 2 ^ d := by
    rw [card_powerset_filter_mem hz, hK.card_eq, Nat.add_sub_cancel]
  omega

/-- Every `2`-element subset of a conglomerate `K` belongs to `𝔅₁`. -/
theorem IsConglomerate.powersetCard_two_subset {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K : Finset α}
    (hd : 4 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d) (hK : IsConglomerate d m V 𝔅₁ K) :
    K.powersetCard 2 ⊆ 𝔅₁.edges := by
  intro P hP
  by_contra hPnot
  rw [Finset.mem_powersetCard] at hP
  obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hP.2
  have hzK : z ∈ K := hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have hsub : K.powerset.filter ({y, z} ⊆ ·) ⊆ (K.powerset.filter (z ∈ ·)) \ 𝔅₁.edges := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1,
      hA.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))⟩, ?_⟩
    intro hAB
    exact hPnot (𝔅₁.down_closed hAB hA.2 (by simp [hyz]))
  have hcardP : #(K.powerset.filter ({y, z} ⊆ ·)) = 2 ^ (d - 1) := by
    rw [card_powerset_filter_subset hP.1, hK.card_eq, Finset.card_pair hyz]
    rfl
  have hge : 2 ^ (d - 1) ≤ #((K.powerset.filter (z ∈ ·)) \ 𝔅₁.edges) :=
    hcardP ▸ Finset.card_le_card hsub
  have hle := hK.card_filter_mem_sdiff_le hm hzK
  have hlt := two_mul_lt_two_pow_pred hd
  omega

end ConglomerateBasic

section HeavyVertexConglomerate

/-- Every edge `A ∈ 𝔅₁` containing `x` is contained in
`insert x (V.filter (fun y ↦ {x, y} ∈ 𝔅₁.edges))` whenever all edges of `𝔅₁` lie in `V`. -/
theorem subset_insert_neighbors_of_mem {α : Type*} [DecidableEq α]
    {V : Finset α} {𝔅₁ : Mountain α} {x : α}
    (hV1 : ∀ F ∈ 𝔅₁.edges, F ⊆ V) {A : Finset α} (hA : A ∈ 𝔅₁.edges) (hxA : x ∈ A) :
    A ⊆ insert x (V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)) := by
  intro y hyA
  by_cases hyx : y = x
  · subst hyx
    exact Finset.mem_insert_self y _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV1 A hA hyA, ?_⟩)
    have hsub : ({x, y} : Finset α) ⊆ A := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hxA
      · rw [Finset.mem_singleton.mp hu]
        exact hyA
    exact 𝔅₁.down_closed hA hsub (Finset.card_pair (Ne.symm hyx)).ge

/-- If `x ∈ V` has `𝔅₁`-degree at least `2 ^ d - m` and lies in `d` pairs of `𝔅₁` inside `V`, then
`K = insert x (V.filter (fun y ↦ {x, y} ∈ 𝔅₁.edges))` is a `(d, m)`-conglomerate. -/
theorem isConglomerate_insert_neighbors {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {x : α}
    (hV1 : ∀ F ∈ 𝔅₁.edges, F ⊆ V) (hx : x ∈ V)
    (hdeg1 : 2 ^ d - m ≤ 𝔅₁.degree x)
    (hpair : #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)) = d) :
    IsConglomerate d m V 𝔅₁ (insert x (V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges))) := by
  set N := V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)
  set K := insert x N
  have hxN : x ∉ N := fun hxN ↦ by
    have := 𝔅₁.two_le_card (Finset.mem_filter.mp hxN).2; simp at this
  have hKV : K ⊆ V := Finset.insert_subset hx (Finset.filter_subset _ V)
  have hKcard : #K = d + 1 := by rw [Finset.card_insert_of_notMem hxN, hpair]
  refine ⟨hKV, hKcard, x, Finset.mem_insert_self x N, ?_⟩
  have heq_inter : (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges = 𝔅₁.edges.filter (x ∈ ·) := by
    ext A; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨⟨_, hxA⟩, hAB⟩ ↦ ⟨hAB, hxA⟩,
      fun ⟨hAB, hxA⟩ ↦ ⟨⟨subset_insert_neighbors_of_mem hV1 hAB hxA, hxA⟩, hAB⟩⟩
  have hsplit := Finset.card_inter_add_card_sdiff (K.powerset.filter (x ∈ ·)) 𝔅₁.edges
  have hpow_card : #(K.powerset.filter (x ∈ ·)) = 2 ^ d := by
    rw [card_powerset_filter_mem (Finset.mem_insert_self x N), hKcard, Nat.add_sub_cancel]
  rw [heq_inter, ← Mountain.degree_def, hpow_card] at hsplit; omega

/-- If `x ∈ V` lies in `d` pairs of `𝔅₁` inside `V`, then any `(d, m)`-conglomerate `K'` containing
`x` equals `insert x (V.filter (fun y ↦ {x, y} ∈ 𝔅₁.edges))`. -/
theorem IsConglomerate.eq_insert_neighbors {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {x : α} {K' : Finset α}
    (hd : 4 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hpair : #(V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)) = d)
    (hK' : IsConglomerate d m V 𝔅₁ K') (hxK' : x ∈ K') :
    K' = insert x (V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)) := by
  let N := V.filter (fun y ↦ ({x, y} : Finset α) ∈ 𝔅₁.edges)
  have hxN : x ∉ N := fun hxN ↦ by
    have := 𝔅₁.two_le_card (Finset.mem_filter.mp hxN).2; simp at this
  have hpairs := hK'.powersetCard_two_subset hd hm hmd
  have hsub : K' ⊆ insert x N := by
    intro y hy
    by_cases hyx : y = x
    · exact hyx ▸ Finset.mem_insert_self x N
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hK'.subset hy, hpairs ?_⟩)
      refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, Finset.card_pair (Ne.symm hyx)⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hxK'
      · exact (Finset.mem_singleton.mp hu) ▸ hy
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_insert_of_notMem hxN, hpair, hK'.card_eq]

end HeavyVertexConglomerate

section BoundaryAndIntersection

private lemma le_two_pow_sub_two {d : ℕ} (hd : 4 ≤ d) : d ≤ 2 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.pow_succ']; omega

/-- If `K` is a `(d, m)`-conglomerate and `D ∈ 𝔅₁` is a `d`-element edge not contained in `K`,
then `D \ K` has cardinality at least `3`. -/
theorem IsConglomerate.three_le_card_sdiff {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K D : Finset α}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V 𝔅₁ K)
    (hD : D ∈ 𝔅₁.edges) (hDcard : #D = d) (hnot : ¬ D ⊆ K) :
    3 ≤ #(D \ K) := by
  by_contra hlt3
  have hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ d :=
    fun _ hF ↦ 𝔅₁.card_le_of_three_le_filter_degree_le hm hmax3 hF
  have hmaxD : ∀ F ∈ 𝔅₁.edges, D ⊆ F → F = D := fun F hF hDF ↦
    (Finset.eq_of_subset_of_card_le hDF ((hcard1 F hF).trans_eq hDcard.symm)).symm
  have hdeg_filt := hmax3 D hD hmaxD
  have hsdiff_pos : 0 < #(D \ K) := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnot)
  let S_small := D.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)
  have hex_x : ∃ x ∈ D ∩ K, 𝔅₁.degree x ≤ 2 ^ d - m := by
    by_contra hno; push Not at hno
    have hsub : S_small ⊆ D \ K := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_sdiff.mpr ⟨hx.1, fun hxK ↦ by
        have := hno x (Finset.mem_inter.mpr ⟨hx.1, hxK⟩); omega⟩
    have := Finset.card_le_card hsub; dsimp [S_small] at this; omega
  obtain ⟨x, hxDK, hxdeg⟩ := hex_x
  rw [Finset.mem_inter] at hxDK
  let ℰ_in := (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges
  let Q := (D.powerset.filter (fun A ↦ x ∈ A ∧ 2 ≤ #A)).filter (fun A ↦ ¬ A ⊆ K)
  have hdisj : Disjoint ℰ_in Q := Finset.disjoint_left.mpr fun A hA1 hA2 ↦
    (Finset.mem_filter.mp hA2).2 (Finset.mem_powerset.mp (Finset.mem_filter.mp
      (Finset.mem_inter.mp hA1).1).1)
  have hunion_sub : ℰ_in ∪ Q ⊆ 𝔅₁.edges.filter (x ∈ ·) := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA1 | hA2
    · rw [Finset.mem_inter, Finset.mem_filter] at hA1
      exact Finset.mem_filter.mpr ⟨hA1.2, hA1.1.2⟩
    · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hA2
      exact Finset.mem_filter.mpr ⟨𝔅₁.down_closed hD hA2.1.1 hA2.1.2.2, hA2.1.2.1⟩
  have hsum_le : #ℰ_in + #Q ≤ 2 ^ d - m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans (Mountain.degree_def 𝔅₁ x ▸ hxdeg)
  have hℰ_ge := hK.card_filter_mem_inter_ge (by omega) hxDK.2
  have hpow_gt : 2 * m - 1 < 2 ^ d := by
    have h1 := two_mul_lt_two_pow_pred hd
    have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hQ_le : #Q ≤ m - 1 := by
    dsimp [ℰ_in] at hsum_le
    omega
  let R := (D ∩ K).erase x
  let P := R.powerset ×ˢ ((D \ K).powerset.erase ∅)
  have himg_sub : P.image (fun p ↦ insert x (p.1 ∪ p.2)) ⊆ Q := by
    intro A hA
    obtain ⟨⟨S, T⟩, hST, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powerset] at hST
    obtain ⟨hSR, hTne, hTDK⟩ := hST
    obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
    have huDK := hTDK huT
    rw [Finset.mem_sdiff] at huDK
    have hxu : x ≠ u := fun hEq ↦ huDK.2 (hEq ▸ hxDK.2)
    have hAD : insert x (S ∪ T) ⊆ D := by
      refine Finset.insert_subset hxDK.1 (Finset.union_subset ?_ (hTDK.trans sdiff_subset))
      exact hSR.trans ((Finset.erase_subset x (D ∩ K)).trans Finset.inter_subset_left)
    have hcard2 : 2 ≤ #(insert x (S ∪ T)) := by
      have hsub2 : ({x, u} : Finset α) ⊆ insert x (S ∪ T) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_insert_self v _
        · rw [Finset.mem_singleton.mp hv]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ huT)
      exact (Finset.card_pair hxu).ge.trans (Finset.card_le_card hsub2)
    have hnotK : ¬ insert x (S ∪ T) ⊆ K := fun hsubK ↦
      huDK.2 (hsubK (Finset.mem_insert_of_mem (Finset.mem_union_right _ huT)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAD, Finset.mem_insert_self x _, hcard2⟩, hnotK⟩
  have hinj : Set.InjOn (fun p : Finset α × Finset α ↦ insert x (p.1 ∪ p.2))
      (P : Set (Finset α × Finset α)) := by
    have hdisj1 : Disjoint ({x} : Finset α) R :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x _)
    have hdisj2 : Disjoint ({x} : Finset α) (D \ K) :=
      Finset.disjoint_singleton_left.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hxDK.2
    have hdisj3 : Disjoint R (D \ K) := by
      rw [Finset.disjoint_left]
      intro v hvR hvDK
      exact (Finset.mem_sdiff.mp hvDK).2
        (Finset.mem_inter.mp (Finset.erase_subset x (D ∩ K) hvR)).2
    have hPsub : P ⊆ R.powerset ×ˢ (D \ K).powerset :=
      Finset.product_subset_product Finset.Subset.rfl (Finset.erase_subset _ _)
    have hfn : (fun p : Finset α × Finset α ↦ insert x (p.1 ∪ p.2)) =
        (fun p : Finset α × Finset α ↦ ({x} : Finset α) ∪ p.1 ∪ p.2) := by
      funext p
      rw [Finset.singleton_union, Finset.insert_union]
    rw [hfn]
    exact injOn_union_product hdisj1 hdisj2 hdisj3 hPsub
  have hP_card : #P = 2 ^ (d - #(D \ K) - 1) * (2 ^ #(D \ K) - 1) := by
    dsimp [P, R]
    have hsplitD := Finset.card_inter_add_card_sdiff D K
    have hx_inter : x ∈ D ∩ K := Finset.mem_inter.mpr hxDK
    have hRcard : #((D ∩ K).erase x) = d - #(D \ K) - 1 := by
      rw [Finset.card_erase_of_mem hx_inter]
      omega
    have hemp_mem : (∅ : Finset α) ∈ (D \ K).powerset := Finset.empty_mem_powerset _
    rw [Finset.card_product, Finset.card_powerset, hRcard,
      Finset.card_erase_of_mem hemp_mem, Finset.card_powerset]
  have hP_le_Q : #P ≤ #Q := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hd_pow := le_two_pow_sub_two hd
  have hcases : #(D \ K) = 1 ∨ #(D \ K) = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1] at hP_card
    have heq : d - 1 - 1 = d - 2 := by omega
    rw [heq] at hP_card
    norm_num at hP_card
    omega
  · rw [h2] at hP_card
    have hpow_step : 2 ^ (d - 2) = 2 * 2 ^ (d - 2 - 1) := by
      have hpos : 1 ≤ d - 2 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - 2 ≠ 0)
      rw [hj]
      simp [Nat.pow_succ']
    have heq : d - 2 - 1 = d - 3 := by omega
    omega

/-- Any two distinct `(d, m)`-conglomerates intersect in at most `d - 2` vertices. -/
theorem IsConglomerate.card_inter_le_sub_two {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K K' : Finset α}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V 𝔅₁ K) (hK' : IsConglomerate d m V 𝔅₁ K') (hne : K ≠ K') :
    #(K ∩ K') ≤ d - 2 := by
  have hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ d :=
    fun _ hF ↦ 𝔅₁.card_le_of_three_le_filter_degree_le hm hmax3 hF
  have h2 := hK.two_le_card_powersetCard_inter hd hmd hcard1
  obtain ⟨D₁, hD₁, D₂, hD₂, hDne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(K.powersetCard d ∩ 𝔅₁.edges))
  rw [Finset.mem_inter, Finset.mem_powersetCard] at hD₁ hD₂
  have hex : ∃ D, D ⊆ K ∧ #D = d ∧ D ∈ 𝔅₁.edges ∧ ¬ D ⊆ K' := by
    by_cases hsub1 : D₁ ⊆ K'
    · refine ⟨D₂, hD₂.1.1, hD₂.1.2, hD₂.2, fun hsub2 ↦ hne ?_⟩
      have hss : D₁ ⊂ D₁ ∪ D₂ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq ↦ hDne ?_⟩
        have h21 : D₂ ⊆ D₁ := hEq ▸ Finset.subset_union_right
        exact (Finset.eq_of_subset_of_card_le h21 (by omega)).symm
      have hcard_lt := Finset.card_lt_card hss
      have hunion_K : D₁ ∪ D₂ ⊆ K := Finset.union_subset hD₁.1.1 hD₂.1.1
      have hunion_K' : D₁ ∪ D₂ ⊆ K' := Finset.union_subset hsub1 hsub2
      have hKK : K = D₁ ∪ D₂ :=
        (Finset.eq_of_subset_of_card_le hunion_K (by rw [hK.card_eq]; omega)).symm
      have hK'K : K' = D₁ ∪ D₂ :=
        (Finset.eq_of_subset_of_card_le hunion_K' (by rw [hK'.card_eq]; omega)).symm
      exact hKK.trans hK'K.symm
    · exact ⟨D₁, hD₁.1.1, hD₁.1.2, hD₁.2, hsub1⟩
  obtain ⟨D, hDK, hDcard, hDmem, hDnot⟩ := hex
  have h3 := hK'.three_le_card_sdiff hd hm hmd hmax3 hDmem hDcard hDnot
  have hsdiff_le : #(D \ K') ≤ #(K \ K') :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hDK Finset.Subset.rfl)
  have hsplit := Finset.card_inter_add_card_sdiff K K'
  rw [hK.card_eq] at hsplit
  omega

/-- When `d = 4`, any two distinct `(4, m)`-conglomerates intersect in at most one vertex. -/
theorem IsConglomerate.card_inter_le_one_of_four {α : Type*} [DecidableEq α]
    {m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K K' : Finset α}
    (hm : 3 ≤ m) (hm4 : m ≤ 4)
    (hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ 4 - m)))
    (hK : IsConglomerate 4 m V 𝔅₁ K) (hK' : IsConglomerate 4 m V 𝔅₁ K') (hne : K ≠ K') :
    #(K ∩ K') ≤ 1 := by
  by_contra hlt
  set B := K ∩ K'
  have hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ 4 :=
    fun _ hF ↦ 𝔅₁.card_le_of_three_le_filter_degree_le hm hmax3 hF
  have hBle2 : #B ≤ 2 := hK.card_inter_le_sub_two (by norm_num) hm hm4 hmax3 hK' hne
  have hBeq2 : #B = 2 := by omega
  have hno_quad : ∀ D ∈ 𝔅₁.edges, #D = 4 → ¬ B ⊆ D := by
    intro D hD hD4 hBD
    by_cases hDK' : D ⊆ K'
    · have hnotDK : ¬ D ⊆ K := by
        intro hDK
        have := Finset.card_le_card (Finset.subset_inter hDK hDK')
        dsimp [B] at hBeq2
        omega
      have h3 := hK.three_le_card_sdiff (by norm_num) hm hm4 hmax3 hD hD4 hnotDK
      have h2 : 2 ≤ #(D ∩ K) :=
        hBeq2 ▸ Finset.card_le_card (Finset.subset_inter hBD Finset.inter_subset_left)
      have hsplit := Finset.card_inter_add_card_sdiff D K
      omega
    · have h3 := hK'.three_le_card_sdiff (by norm_num) hm hm4 hmax3 hD hD4 hDK'
      have h2 : 2 ≤ #(D ∩ K') :=
        hBeq2 ▸ Finset.card_le_card (Finset.subset_inter hBD Finset.inter_subset_right)
      have hsplit := Finset.card_inter_add_card_sdiff D K'
      omega
  obtain ⟨z, w, hzw, hBzw⟩ := Finset.card_eq_two.mp hBeq2
  have hzB : z ∈ B := hBzw ▸ Finset.mem_insert_self z {w}
  have hwB : w ∈ B := hBzw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have hzK : z ∈ K := (Finset.mem_inter.mp hzB).1
  have hzK' : z ∈ K' := (Finset.mem_inter.mp hzB).2
  have hwK : w ∈ K := (Finset.mem_inter.mp hwB).1
  let ℰ₁ := (K.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges
  let ℰ₂ := (K'.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges
  have hℰ₁_ge : 9 ≤ #ℰ₁ := by
    have h := hK.card_filter_mem_inter_ge (by omega) hzK; dsimp [ℰ₁]; omega
  have hℰ₂_ge : 9 ≤ #ℰ₂ := by
    have h := hK'.card_filter_mem_inter_ge (by omega) hzK'; dsimp [ℰ₂]; omega
  have hex_M : ∃ M ∈ ℰ₁, B ⊂ M := by
    by_contra hnoM; push Not at hnoM
    let U := insert B (((K.erase w).powerset.filter (z ∈ ·)).erase {z})
    have hsubU : ℰ₁ ⊆ U := by
      intro T hT
      have hT' : T ∈ (K.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges := hT
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at hT'
      by_cases hwT : w ∈ T
      · have hBT : B ⊆ T := by
          rw [hBzw]; intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hT'.1.2
          · exact (Finset.mem_singleton.mp hu) ▸ hwT
        have hEqB : T = B := by
          by_contra hneB
          exact hnoM T hT (Finset.ssubset_iff_subset_ne.mpr ⟨hBT, Ne.symm hneB⟩)
        exact hEqB ▸ Finset.mem_insert_self B _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun hEqz ↦ by subst hEqz; have := 𝔅₁.two_le_card hT'.2; simp at this,
           Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
             (fun u hu ↦ Finset.mem_erase.mpr ⟨fun hEqw ↦ hwT (hEqw ▸ hu), hT'.1.1 hu⟩),
             hT'.1.2⟩⟩)
    have hz_mem_er : z ∈ K.erase w := Finset.mem_erase.mpr ⟨hzw, hzK⟩
    have hsing_mem : ({z} : Finset α) ∈ (K.erase w).powerset.filter (z ∈ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hz_mem_er),
        Finset.mem_singleton_self z⟩
    have hU_le : #U ≤ 8 := by
      have h1 := Finset.card_insert_le B (((K.erase w).powerset.filter (z ∈ ·)).erase {z})
      rw [Finset.card_erase_of_mem hsing_mem, card_powerset_filter_mem hz_mem_er,
        Finset.card_erase_of_mem hwK, hK.card_eq] at h1
      dsimp [U]; omega
    have := (Finset.card_le_card hsubU).trans hU_le; omega
  obtain ⟨M, hM_mem, hBM⟩ := hex_M
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at hM_mem
  have hM_gt2 : 2 < #M := hBeq2 ▸ Finset.card_lt_card hBM
  have hM_le4 : #M ≤ 4 := hcard1 M hM_mem.2
  have hM_ne4 : #M ≠ 4 := fun h4 ↦ hno_quad M hM_mem.2 h4 hBM.subset
  have hM_eq3 : #M = 3 := by omega
  have hM_max : ∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M := by
    intro F hF hMF
    have hFle4 := hcard1 F hF
    have hFne4 : #F ≠ 4 := fun h4 ↦ hno_quad F hF h4 (hBM.subset.trans hMF)
    exact (Finset.eq_of_subset_of_card_le hMF (by omega)).symm
  have hM_filt := hmax3 M hM_mem.2 hM_max
  have hM_all : M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ 4 - m) = M :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ M) (hM_eq3 ▸ hM_filt)
  have hz_deg_le : 𝔅₁.degree z ≤ 2 ^ 4 - m := by
    have hzM : z ∈ M := hBM.subset hzB
    rw [← hM_all, Finset.mem_filter] at hzM
    exact hzM.2
  have hinter_sub : ℰ₁ ∩ ℰ₂ ⊆ {B} := by
    intro T hT
    rw [Finset.mem_inter] at hT
    have h1 : T ∈ (K.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges := hT.1
    have h2 : T ∈ (K'.powerset.filter (z ∈ ·)) ∩ 𝔅₁.edges := hT.2
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at h1 h2
    have hTB : T ⊆ B := Finset.subset_inter h1.1.1 h2.1.1
    have hT2 : 2 ≤ #T := 𝔅₁.two_le_card h1.2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hTB (by omega))
  have hinter_le1 : #(ℰ₁ ∩ ℰ₂) ≤ 1 :=
    Finset.card_singleton B ▸ Finset.card_le_card hinter_sub
  have hunion_sub : ℰ₁ ∪ ℰ₂ ⊆ 𝔅₁.edges.filter (z ∈ ·) := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · rw [Finset.mem_inter, Finset.mem_filter] at h1
      exact Finset.mem_filter.mpr ⟨h1.2, h1.1.2⟩
    · rw [Finset.mem_inter, Finset.mem_filter] at h2
      exact Finset.mem_filter.mpr ⟨h2.2, h2.1.2⟩
  have hcard_union := Finset.card_union_add_card_inter ℰ₁ ℰ₂
  have hdeg_ge : #(ℰ₁ ∪ ℰ₂) ≤ 𝔅₁.degree z := by
    rw [Mountain.degree_def]
    exact Finset.card_le_card hunion_sub
  omega

end BoundaryAndIntersection

section PeeledAndSplitMountains

/-- The peeled mountain `𝔅₁' = {L ∈ 𝔅₁ : ¬ (A ⊆ L ∧ 2 ≤ |L \ A|)}` obtained by deleting all edges
of `𝔅₁` that contain `A` together with at least two vertices outside `A`. -/
def peeledMountain {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (A : Finset α) : Mountain α where
  edges := 𝔅₁.edges.filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A)))
  two_le_card _ h := 𝔅₁.two_le_card (Finset.mem_filter.mp h).1
  down_closed L L' hL hsub h2 := by
    rw [Finset.mem_filter] at hL ⊢
    refine ⟨𝔅₁.down_closed hL.1 hsub h2, fun hbad ↦ hL.2 ⟨hbad.1.trans hsub, ?_⟩⟩
    exact hbad.2.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl))

@[simp]
theorem edges_peeledMountain {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (A : Finset α) :
    (peeledMountain 𝔅₁ A).edges = 𝔅₁.edges.filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A))) :=
  rfl

@[simp, grind =]
theorem mem_peeledMountain_iff {α : Type*} [DecidableEq α] {𝔅₁ : Mountain α} {A L : Finset α} :
    L ∈ peeledMountain 𝔅₁ A ↔ L ∈ 𝔅₁ ∧ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A)) := by
  rw [← Mountain.mem_edges_iff, edges_peeledMountain, Finset.mem_filter, Mountain.mem_edges_iff]

/-- The split mountain `𝔅_{t + 1} = {L \ A : L ∈ 𝔅₁, A ⊆ L, 2 ≤ |L \ A|}` formed by removing `A`
from every edge of `𝔅₁` that extends `A` by at least two vertices. -/
def splitMountain {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (A : Finset α) : Mountain α where
  edges := (𝔅₁.edges.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))).image (· \ A)
  two_le_card F hF := by
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
    exact (Finset.mem_filter.mp hL).2.2
  down_closed F F' hF hsub h2 := by
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.mem_filter] at hL
    have hdisj : Disjoint A F' := disjoint_sdiff_self_right.mono_right hsub
    have hsubL : A ∪ F' ⊆ L := Finset.union_subset hL.2.1 (hsub.trans sdiff_subset)
    have h2union : 2 ≤ #(A ∪ F') := h2.trans (Finset.card_le_card Finset.subset_union_right)
    have hmem : A ∪ F' ∈ 𝔅₁.edges := 𝔅₁.down_closed hL.1 hsubL h2union
    have hsdiff : (A ∪ F') \ A = F' := Finset.union_sdiff_cancel_left hdisj
    refine Finset.mem_image.mpr ⟨A ∪ F', Finset.mem_filter.mpr ⟨hmem, ?_, ?_⟩, hsdiff⟩
    · exact Finset.subset_union_left
    · rwa [hsdiff]

@[simp]
theorem edges_splitMountain {α : Type*} [DecidableEq α] (𝔅₁ : Mountain α) (A : Finset α) :
    (splitMountain 𝔅₁ A).edges =
      (𝔅₁.edges.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))).image (· \ A) :=
  rfl

@[simp, grind =]
theorem mem_splitMountain_iff {α : Type*} [DecidableEq α] {𝔅₁ : Mountain α} {A F : Finset α} :
    F ∈ splitMountain 𝔅₁ A ↔ Disjoint F A ∧ 2 ≤ #F ∧ A ∪ F ∈ 𝔅₁ := by
  rw [← Mountain.mem_edges_iff, edges_splitMountain, Finset.mem_image]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rw [Finset.mem_filter] at hL
    refine ⟨disjoint_sdiff_self_left, hL.2.2, ?_⟩
    rw [Finset.union_sdiff_of_subset hL.2.1]
    exact Mountain.mem_edges_iff.mp hL.1
  · rintro ⟨hdisj, h2, hmem⟩
    have hsdiff : (A ∪ F) \ A = F := Finset.union_sdiff_cancel_left hdisj.symm
    refine ⟨A ∪ F, Finset.mem_filter.mpr
      ⟨Mountain.mem_edges_iff.mpr hmem, Finset.subset_union_left, ?_⟩, hsdiff⟩
    rwa [hsdiff]

/-- The edge counts of `peeledMountain 𝔅₁ A` and `splitMountain 𝔅₁ A` sum to `#𝔅₁.edges`. -/
theorem card_edges_peeledMountain_add_splitMountain {α : Type*} [DecidableEq α]
    (𝔅₁ : Mountain α) (A : Finset α) :
    #(peeledMountain 𝔅₁ A).edges + #(splitMountain 𝔅₁ A).edges = #𝔅₁.edges := by
  have hinj := injOn_sdiff_of_subset (𝒮 := 𝔅₁.edges.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A)))
    (A := A) (fun _ h ↦ (Finset.mem_filter.mp h).2.1)
  rw [edges_peeledMountain, edges_splitMountain, Finset.card_image_of_injOn hinj, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))

/-- Every edge of `splitMountain 𝔅₁ A` is disjoint from `A`. -/
theorem disjoint_of_mem_splitMountain {α : Type*} [DecidableEq α]
    {𝔅₁ : Mountain α} {A F : Finset α} (hF : F ∈ (splitMountain 𝔅₁ A).edges) :
    Disjoint F A :=
  (mem_splitMountain_iff.mp (Mountain.mem_edges_iff.mp hF)).1

/-- If all edges of `𝔅₁` are subsets of `V`, then all edges of `splitMountain 𝔅₁ A` are subsets of
`V` (and disjoint from `A`). -/
theorem subset_of_mem_splitMountain {α : Type*} [DecidableEq α]
    {V : Finset α} {𝔅₁ : Mountain α} {A F : Finset α}
    (hV : ∀ L ∈ 𝔅₁.edges, L ⊆ V) (hF : F ∈ (splitMountain 𝔅₁ A).edges) :
    F ⊆ V ∧ Disjoint F A := by
  obtain ⟨hdisj, _, hunion⟩ := mem_splitMountain_iff.mp (Mountain.mem_edges_iff.mp hF)
  exact ⟨Finset.subset_union_right.trans (hV (A ∪ F) (Mountain.mem_edges_iff.mpr hunion)), hdisj⟩

/-- If `2 ≤ #A` and every edge of `𝔅₁` has cardinality at most `d`, then every edge of
`splitMountain 𝔅₁ A` has cardinality strictly less than `d`. -/
theorem card_lt_of_mem_splitMountain {α : Type*} [DecidableEq α]
    {d : ℕ} {𝔅₁ : Mountain α} {A F : Finset α}
    (hA : 2 ≤ #A) (hcard1 : ∀ L ∈ 𝔅₁.edges, #L ≤ d)
    (hF : F ∈ (splitMountain 𝔅₁ A).edges) :
    #F < d := by
  obtain ⟨hdisj, _, hunion⟩ := mem_splitMountain_iff.mp (Mountain.mem_edges_iff.mp hF)
  have hle : #(A ∪ F) ≤ d := hcard1 (A ∪ F) (Mountain.mem_edges_iff.mpr hunion)
  rw [Finset.card_union_of_disjoint hdisj.symm] at hle
  omega

/-- For every vertex `u ∉ A`, the degrees of `u` in `peeledMountain 𝔅₁ A` and `splitMountain 𝔅₁ A`
sum to `𝔅₁.degree u`. -/
theorem degree_peeledMountain_add_splitMountain_of_notMem {α : Type*} [DecidableEq α]
    {𝔅₁ : Mountain α} {A : Finset α} {u : α} (hu : u ∉ A) :
    (peeledMountain 𝔅₁ A).degree u + (splitMountain 𝔅₁ A).degree u = 𝔅₁.degree u := by
  rw [Mountain.degree_def, Mountain.degree_def, Mountain.degree_def,
    edges_peeledMountain, edges_splitMountain]
  set 𝒮 := 𝔅₁.edges.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))
  have himg_filt : (𝒮.image (· \ A)).filter (u ∈ ·) = (𝒮.filter (u ∈ ·)).image (· \ A) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨L, hL, rfl⟩, huF⟩
      exact ⟨L, ⟨hL, Finset.sdiff_subset huF⟩, rfl⟩
    · rintro ⟨L, ⟨hL, huL⟩, rfl⟩
      exact ⟨⟨L, hL, rfl⟩, Finset.mem_sdiff.mpr ⟨huL, hu⟩⟩
  have hinj : Set.InjOn (· \ A) ((𝒮.filter (u ∈ ·)) : Set (Finset α)) :=
    injOn_sdiff_of_subset fun _ h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
  rw [himg_filt, Finset.card_image_of_injOn hinj]
  have hcomm1 : (𝔅₁.edges.filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A)))).filter (u ∈ ·) =
      (𝔅₁.edges.filter (u ∈ ·)).filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A))) :=
    Finset.filter_comm _ _ _
  have hcomm2 : 𝒮.filter (u ∈ ·) =
      (𝔅₁.edges.filter (u ∈ ·)).filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A)) :=
    Finset.filter_comm _ _ _
  rw [hcomm1, hcomm2, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))

private lemma three_mul_lt_two_pow_pred_add_two {d : ℕ} (hd : 5 ≤ d) :
    3 * d < 2 ^ (d - 1) + 2 := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.pow_succ']
    omega

private lemma card_peeled_removed_subset {α : Type*} [DecidableEq α]
    {d : ℕ} (𝔅₁ : Mountain α) {K A : Finset α} {x : α}
    (hKcard : #K = d + 1) (hAK : A ⊆ K) (hA_le : #A ≤ d - 2) (hx : x ∈ A) :
    #(((K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges).filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))) +
        #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges)) +
        (d + 2 - #A) =
      2 ^ (d + 1 - #A) := by
  set ℛ := ((K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges).filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))
  set 𝒰 := (K \ A).powerset.filter (fun F ↦ 2 ≤ #F)
  have himg : ℛ.image (· \ A) = 𝒰.filter (fun F ↦ A ∪ F ∈ 𝔅₁.edges) := by
    ext F
    constructor
    · intro hF
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
      have hL' : L ∈ ((K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges).filter
          (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A)) := hL
      rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at hL'
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hL'.1.1.1 Finset.Subset.rfl),
          hL'.2.2⟩, ?_⟩
      rw [Finset.union_sdiff_of_subset hL'.2.1]
      exact hL'.1.2
    · intro hF
      have hF' : F ∈ ((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter
          (fun F ↦ A ∪ F ∈ 𝔅₁.edges) := hF
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hF'
      have hdisj : Disjoint A F := disjoint_sdiff_self_right.mono_right hF'.1.1
      have hsdiff : (A ∪ F) \ A = F := Finset.union_sdiff_cancel_left hdisj
      refine Finset.mem_image.mpr ⟨A ∪ F, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hAK (hF'.1.1.trans sdiff_subset)), Finset.mem_union_left F hx⟩,
          hF'.2⟩, Finset.subset_union_left, ?_⟩, hsdiff⟩
      rw [hsdiff]
      exact hF'.1.2
  have hinj : Set.InjOn (· \ A) (ℛ : Set (Finset α)) :=
    injOn_sdiff_of_subset fun _ h ↦ (Finset.mem_filter.mp h).2.1
  have hℛ_eq : #ℛ = #(𝒰.filter (fun F ↦ A ∪ F ∈ 𝔅₁.edges)) := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hpart1 := Finset.card_filter_add_card_filter_not (s := 𝒰) (p := fun F ↦ A ∪ F ∈ 𝔅₁.edges)
  have hKA_card : #(K \ A) = d + 1 - #A := by
    have hsd := Finset.card_sdiff_add_card_eq_card hAK
    omega
  have hpart2 := card_powerset_two_le (K \ A)
  change #𝒰 + (#(K \ A) + 1) = 2 ^ #(K \ A) at hpart2
  rw [hKA_card] at hpart2
  rw [hℛ_eq]
  omega

private lemma degree_peeledMountain_lower_bound {α : Type*} [DecidableEq α]
    {d : ℕ} (𝔅₁ : Mountain α) {K K' A : Finset α} {x : α}
    (hKcard : #K = d + 1) (hK'card : #K' = d + 1)
    (hAK : A ⊆ K ∩ K') (hA_inter : #(K ∩ K') - 1 ≤ #A) (hA_le : #A ≤ d - 2) (hx : x ∈ A) :
    2 ^ (d + 1) +
        #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges)) +
        #(((K' \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges)) +
        2 * (d + 2 - #A) ≤
      (peeledMountain 𝔅₁ A).degree x + 2 ^ #A + 2 ^ (d + 2 - #A) +
        #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) +
        #((K'.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) := by
  have hxKK' : x ∈ K ∩ K' := hAK hx
  have hxK : x ∈ K := (Finset.mem_inter.mp hxKK').1
  have hxK' : x ∈ K' := (Finset.mem_inter.mp hxKK').2
  set ℰ_K := (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges
  set ℰ_K' := (K'.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges
  set δ := #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges)
  set δ' := #((K'.powerset.filter (x ∈ ·)) \ 𝔅₁.edges)
  set ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  set ε' := #(((K' \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  have hsplit_K : #ℰ_K + δ = 2 ^ d := by
    have h := Finset.card_inter_add_card_sdiff (K.powerset.filter (x ∈ ·)) 𝔅₁.edges
    rwa [card_powerset_filter_mem hxK, hKcard, Nat.add_sub_cancel] at h
  have hsplit_K' : #ℰ_K' + δ' = 2 ^ d := by
    have h := Finset.card_inter_add_card_sdiff (K'.powerset.filter (x ∈ ·)) 𝔅₁.edges
    rwa [card_powerset_filter_mem hxK', hK'card, Nat.add_sub_cancel] at h
  have hinter_sub : ℰ_K ∩ ℰ_K' ⊆ (K ∩ K').powerset.filter (x ∈ ·) := by
    intro L hL
    rw [Finset.mem_inter] at hL
    have h1 : L ∈ (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges := hL.1
    have h2 : L ∈ (K'.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges := hL.2
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at h1 h2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_inter h1.1.1 h2.1.1), h1.1.2⟩
  have hinter_le : #(ℰ_K ∩ ℰ_K') ≤ 2 ^ #A :=
    (Finset.card_le_card hinter_sub).trans
      ((card_powerset_filter_mem hxKK').trans_le (Nat.pow_le_pow_right (by decide) hA_inter))
  have hunion_eq := Finset.card_union_add_card_inter ℰ_K ℰ_K'
  set ℛ_K := ℰ_K.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))
  set ℛ_K' := ℰ_K'.filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))
  have hℛ_K := card_peeled_removed_subset 𝔅₁ hKcard (hAK.trans Finset.inter_subset_left) hA_le hx
  have hℛ_K' := card_peeled_removed_subset 𝔅₁ hK'card (hAK.trans Finset.inter_subset_right) hA_le hx
  change #ℛ_K + ε + (d + 2 - #A) = 2 ^ (d + 1 - #A) at hℛ_K
  change #ℛ_K' + ε' + (d + 2 - #A) = 2 ^ (d + 1 - #A) at hℛ_K'
  have hpeel_sub : (ℰ_K ∪ ℰ_K').filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A))) ⊆
      (peeledMountain 𝔅₁ A).edges.filter (x ∈ ·) := by
    intro L hL
    rw [Finset.mem_filter, Finset.mem_union] at hL
    rw [edges_peeledMountain, Finset.mem_filter, Finset.mem_filter]
    rcases hL.1 with h1 | h2
    · have h1' : L ∈ (K.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges := h1
      rw [Finset.mem_inter, Finset.mem_filter] at h1'
      exact ⟨⟨h1'.2, hL.2⟩, h1'.1.2⟩
    · have h2' : L ∈ (K'.powerset.filter (x ∈ ·)) ∩ 𝔅₁.edges := h2
      rw [Finset.mem_inter, Finset.mem_filter] at h2'
      exact ⟨⟨h2'.2, hL.2⟩, h2'.1.2⟩
  have hdeg_nat : #(ℰ_K ∪ ℰ_K') ≤ (peeledMountain 𝔅₁ A).degree x + #ℛ_K + #ℛ_K' := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := ℰ_K ∪ ℰ_K') (p := fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))
    have h1 : #((ℰ_K ∪ ℰ_K').filter (fun L ↦ ¬ (A ⊆ L ∧ 2 ≤ #(L \ A)))) ≤
        (peeledMountain 𝔅₁ A).degree x :=
      Mountain.degree_def (peeledMountain 𝔅₁ A) x ▸ Finset.card_le_card hpeel_sub
    have h2 : #((ℰ_K ∪ ℰ_K').filter (fun L ↦ A ⊆ L ∧ 2 ≤ #(L \ A))) ≤ #ℛ_K + #ℛ_K' := by
      rw [Finset.filter_union]
      exact Finset.card_union_le ℛ_K ℛ_K'
    omega
  have hpow_d : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']
  have hpow_A : 2 ^ (d + 1 - #A) + 2 ^ (d + 1 - #A) = 2 ^ (d + 2 - #A) := by
    have heq : d + 2 - #A = (d + 1 - #A) + 1 := by omega
    rw [heq, Nat.pow_succ', Nat.two_mul]
  omega

private lemma card_filter_le_three_le_one_of_card_eq_two {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K A : Finset α} {x : α}
    (hd : 5 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hK : IsConglomerate d m V 𝔅₁ K) (hAK : A ⊆ K) (hA2 : #A = 2) (hx : x ∈ A) :
    #(((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges).filter (fun L ↦ A ⊆ L ∧ #L ≤ 3)) ≤ 1 := by
  set 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
  set 𝒬₂ := 𝒬.filter (fun L ↦ A ⊆ L ∧ #L ≤ 3)
  by_contra hgt1
  obtain ⟨L₁, hL₁, L₂, hL₂, hLne⟩ := Finset.one_lt_card.mp (by omega : 1 < #𝒬₂)
  have hpairs := hK.powersetCard_two_subset (by omega) hm hmd
  have hA_mem_B : A ∈ 𝔅₁.edges := hpairs (Finset.mem_powersetCard.mpr ⟨hAK, hA2⟩)
  have hcard3 : ∀ L ∈ 𝒬₂, #L = 3 ∧ L ⊆ K ∧ L ∉ 𝔅₁.edges ∧ A ⊆ L := by
    intro L hL
    have hL' : L ∈ 𝒬.filter (fun L ↦ A ⊆ L ∧ #L ≤ 3) := hL
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hL'
    have hneA : L ≠ A := fun hEq ↦ hL'.1.2 (hEq ▸ hA_mem_B)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hL'.2.1, hneA.symm⟩)
    exact ⟨by omega, hL'.1.1.1, hL'.1.2, hL'.2.1⟩
  obtain ⟨hL₁_3, hL₁K, hL₁B, hAL₁⟩ := hcard3 L₁ hL₁
  obtain ⟨hL₂_3, hL₂K, hL₂B, hAL₂⟩ := hcard3 L₂ hL₂
  obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp
    (by have := Finset.card_sdiff_add_card_eq_card hAL₁; omega : #(L₁ \ A) = 1)
  obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp
    (by have := Finset.card_sdiff_add_card_eq_card hAL₂; omega : #(L₂ \ A) = 1)
  have hu₁_mem := Finset.mem_sdiff.mp (hu₁_eq ▸ Finset.mem_singleton_self u₁)
  have hu₂_mem := Finset.mem_sdiff.mp (hu₂_eq ▸ Finset.mem_singleton_self u₂)
  have hL₁_eq : L₁ = A ∪ {u₁} := (Finset.union_sdiff_of_subset hAL₁).symm.trans (by rw [hu₁_eq])
  have hL₂_eq : L₂ = A ∪ {u₂} := (Finset.union_sdiff_of_subset hAL₂).symm.trans (by rw [hu₂_eq])
  have hu_ne : u₁ ≠ u₂ := fun hEq ↦ hLne (by rw [hL₁_eq, hL₂_eq, hEq])
  let W : Finset α := {u₁, u₂}
  have hdisj_AW : Disjoint A W := by
    rw [Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hu₁_mem.2
    · exact (Finset.mem_singleton.mp hv) ▸ hu₂_mem.2
  have hWK : W ⊆ K := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hL₁K hu₁_mem.1
    · exact (Finset.mem_singleton.mp hv) ▸ hL₂K hu₂_mem.1
  let R := K \ (A ∪ W)
  have hR_card : #R = d - 3 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hAK hWK)
    rw [hK.card_eq, Finset.card_union_of_disjoint hdisj_AW, hA2, Finset.card_pair hu_ne] at h
    dsimp [R]
    omega
  let P := (W.powerset.erase ∅) ×ˢ R.powerset
  have himg_sub : P.image (fun p ↦ A ∪ p.1 ∪ p.2) ⊆ 𝒬 := by
    intro M hM
    obtain ⟨⟨T, S⟩, hTS, rfl⟩ := Finset.mem_image.mp hM
    rw [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powerset] at hTS
    obtain ⟨⟨hTne, hTW⟩, hSR⟩ := hTS
    obtain ⟨w, hwT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
    have hMK : A ∪ T ∪ S ⊆ K :=
      Finset.union_subset (Finset.union_subset hAK (hTW.trans hWK)) (hSR.trans sdiff_subset)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMK,
      Finset.mem_union_left S (Finset.mem_union_left T hx)⟩, fun hMB ↦ ?_⟩
    rcases Finset.mem_insert.mp (hTW hwT) with rfl | hw2
    · have hsub1 : L₁ ⊆ A ∪ T ∪ S := by
        rw [hL₁_eq]
        exact (Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr hwT)).trans
          Finset.subset_union_left
      exact hL₁B (𝔅₁.down_closed hMB hsub1 (by omega))
    · rw [Finset.mem_singleton] at hw2
      subst hw2
      have hsub2 : L₂ ⊆ A ∪ T ∪ S := by
        rw [hL₂_eq]
        exact (Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr hwT)).trans
          Finset.subset_union_left
      exact hL₂B (𝔅₁.down_closed hMB hsub2 (by omega))
  have hinj : Set.InjOn (fun p : Finset α × Finset α ↦ A ∪ p.1 ∪ p.2)
      (P : Set (Finset α × Finset α)) :=
    injOn_union_product hdisj_AW
      (disjoint_sdiff_self_right.mono_left Finset.subset_union_left)
      (disjoint_sdiff_self_right.mono_left Finset.subset_union_right)
      (Finset.product_subset_product (Finset.erase_subset _ _) Finset.Subset.rfl)
  have hP_card : #P = 3 * 2 ^ (d - 3) := by
    dsimp [P]
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.empty_mem_powerset W),
      Finset.card_powerset, Finset.card_pair hu_ne, Finset.card_powerset, hR_card]
    rfl
  have h𝒬_ge : 3 * 2 ^ (d - 3) ≤ #𝒬 := by
    rw [← hP_card, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have h𝒬_le := hK.card_filter_mem_sdiff_le hm (hAK hx)
  change #𝒬 ≤ 2 * m - 1 at h𝒬_le
  have hlt := two_mul_lt_three_mul_two_pow hd
  omega

private lemma sdiff_le_eps_add_of_card_eq_two {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K A : Finset α} {x : α}
    (hd : 5 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hK : IsConglomerate d m V 𝔅₁ K) (hAK : A ⊆ K) (hA2 : #A = 2) (hx : x ∈ A) :
    #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤
      #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges)) + m := by
  set 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
  set ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  set 𝒬₁ := 𝒬.filter (fun L ↦ A ⊆ L ∧ 4 ≤ #L)
  set 𝒬₂ := 𝒬.filter (fun L ↦ A ⊆ L ∧ #L ≤ 3)
  set 𝒬₃ := 𝒬.filter (fun L ↦ ¬ A ⊆ L)
  have h𝒬_sub : 𝒬 ⊆ 𝒬₁ ∪ (𝒬₂ ∪ 𝒬₃) := by
    intro L hL
    by_cases hAL : A ⊆ L
    · by_cases h4 : 4 ≤ #L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hAL, h4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hL, hAL, by omega⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hL, hAL⟩))
  have h𝒬₁_sub : 𝒬₁.image (· \ A) ⊆
      ((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges) := by
    intro F hF
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
    have hL' : L ∈ 𝒬.filter (fun L ↦ A ⊆ L ∧ 4 ≤ #L) := hL
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hL'
    have hsd := Finset.card_sdiff_add_card_eq_card hL'.2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hL'.1.1.1 Finset.Subset.rfl),
        by omega⟩, ?_⟩
    rw [Finset.union_sdiff_of_subset hL'.2.1]
    exact hL'.1.2
  have hinj₁ : Set.InjOn (· \ A) (𝒬₁ : Set (Finset α)) :=
    injOn_sdiff_of_subset fun _ h ↦ (Finset.mem_filter.mp h).2.1
  have h𝒬₁_le : #𝒬₁ ≤ ε := by
    rw [← Finset.card_image_of_injOn hinj₁]
    exact Finset.card_le_card h𝒬₁_sub
  have h𝒬₂_le : #𝒬₂ ≤ 1 :=
    card_filter_le_three_le_one_of_card_eq_two hd hm hmd hK hAK hA2 hx
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hx, hA2] : #(A.erase x) = 1)
  have hy_mem := Finset.mem_erase.mp (hy_eq ▸ Finset.mem_singleton_self y)
  have hA_pair : A = {x, y} := by rw [← Finset.insert_erase hx, hy_eq]
  have hy_notMem : ∀ L ∈ 𝒬₃, y ∉ L := by
    intro L hL hyL
    have hL' : L ∈ 𝒬.filter (fun L ↦ ¬ A ⊆ L) := hL
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hL'
    apply hL'.2
    rw [hA_pair]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hL'.1.1.2
    · exact (Finset.mem_singleton.mp hu) ▸ hyL
  have hpairs := hK.powersetCard_two_subset (by omega) hm hmd
  have h𝒬₃_img : (𝒬₃.erase {x}).image (insert y) ⊆ 𝒬₁ := by
    intro M hM
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hM
    rw [Finset.mem_erase] at hL
    have hyL : y ∉ L := hy_notMem L hL.2
    have hL' : L ∈ 𝒬.filter (fun L ↦ ¬ A ⊆ L) := hL.2
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hL'
    have hL2 : 2 ≤ #L := two_le_card_of_mem_of_ne_singleton hL'.1.1.2 hL.1
    have hL3 : 3 ≤ #L := by
      by_contra hlt3
      exact hL'.1.2 (hpairs (Finset.mem_powersetCard.mpr ⟨hL'.1.1.1, by omega⟩))
    have hA_sub : A ⊆ insert y L := by
      rw [hA_pair]
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_of_mem hL'.1.1.2
      · exact (Finset.mem_singleton.mp hu) ▸ Finset.mem_insert_self y L
    have hcard4 : 4 ≤ #(insert y L) := by
      rw [Finset.card_insert_of_notMem hyL]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (hAK hy_mem.2) hL'.1.1.1),
        Finset.mem_insert_of_mem hL'.1.1.2⟩,
        fun hinsB ↦ hL'.1.2 (𝔅₁.down_closed hinsB (Finset.subset_insert y L) hL2)⟩,
      hA_sub, hcard4⟩
  have hinj₃ : Set.InjOn (insert y) ((𝒬₃.erase {x}) : Set (Finset α)) := by
    intro L₁ h₁ L₂ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_erase] at h₁ h₂
    have hEr := congrArg (·.erase y) hEq
    rwa [Finset.erase_insert (hy_notMem L₁ h₁.2), Finset.erase_insert (hy_notMem L₂ h₂.2)] at hEr
  have h𝒬₃_er_le : #(𝒬₃.erase {x}) ≤ ε := by
    rw [← Finset.card_image_of_injOn hinj₃]
    exact (Finset.card_le_card h𝒬₃_img).trans h𝒬₁_le
  have h𝒬₃_le : #𝒬₃ ≤ ε + 1 := by
    by_cases hx3 : ({x} : Finset α) ∈ 𝒬₃
    · have := Finset.card_erase_add_one hx3; omega
    · rw [Finset.erase_eq_of_notMem hx3] at h𝒬₃_er_le; omega
  have h𝒬_le_sum : #𝒬 ≤ #𝒬₁ + (#𝒬₂ + #𝒬₃) :=
    (Finset.card_le_card h𝒬_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h𝒬_2m := hK.card_filter_mem_sdiff_le hm (hAK hx)
  change #𝒬 ≤ 2 * m - 1 at h𝒬_2m
  change #𝒬 ≤ ε + m
  omega

/-- For `5 ≤ d`, `1 ≤ m ≤ d`, conglomerates `K` and `K'`, and any subset `A ⊆ K ∩ K'` with
`max 2 (#(K ∩ K') - 1) ≤ #A ≤ d - 2`, every vertex `x ∈ A` has degree at least `2 ^ d - m` in
`peeledMountain 𝔅₁ A`. -/
theorem degree_peeledMountain_ge {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K K' A : Finset α}
    (hd : 5 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hK : IsConglomerate d m V 𝔅₁ K) (hK' : IsConglomerate d m V 𝔅₁ K')
    (hAK : A ⊆ K ∩ K') (hA_ge : max 2 (#(K ∩ K') - 1) ≤ #A) (hA_le : #A ≤ d - 2)
    {x : α} (hx : x ∈ A) :
    2 ^ d - m ≤ (peeledMountain 𝔅₁ A).degree x := by
  have hA2 : 2 ≤ #A := (le_max_left _ _).trans hA_ge
  have hA_inter : #(K ∩ K') - 1 ≤ #A := (le_max_right _ _).trans hA_ge
  have hlb := degree_peeledMountain_lower_bound 𝔅₁ hK.card_eq hK'.card_eq hAK hA_inter hA_le hx
  set δ := #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges)
  set δ' := #((K'.powerset.filter (x ∈ ·)) \ 𝔅₁.edges)
  set ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  set ε' := #(((K' \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  have hxKK' := hAK hx
  have hδ_le : δ ≤ 2 * m - 1 := hK.card_filter_mem_sdiff_le hm (Finset.mem_inter.mp hxKK').1
  have hδ'_le : δ' ≤ 2 * m - 1 := hK'.card_filter_mem_sdiff_le hm (Finset.mem_inter.mp hxKK').2
  rcases eq_or_lt_of_le hA2 with hAeq2 | hAgt2
  · have hAeq2' : #A = 2 := hAeq2.symm
    have h1 := sdiff_le_eps_add_of_card_eq_two hd hm hmd hK (hAK.trans Finset.inter_subset_left)
      hAeq2' hx
    have h2 := sdiff_le_eps_add_of_card_eq_two hd hm hmd hK' (hAK.trans Finset.inter_subset_right)
      hAeq2' hx
    change δ ≤ ε + m at h1
    change δ' ≤ ε' + m at h2
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
    rw [hAeq2', Nat.add_sub_cancel] at hlb
    omega
  · have hA3 : 3 ≤ #A := by omega
    let u := #A - 3
    let v := d - 1 - #A
    have huv := two_pow_add_two_pow_le u v
    rw [show u + v = d - 4 by omega] at huv
    have h8u : 8 * 2 ^ u = 2 ^ #A := by conv_rhs => rw [show #A = 3 + u by omega, Nat.pow_add]
    have h8v : 8 * 2 ^ v = 2 ^ (d + 2 - #A) := by
      conv_rhs => rw [show d + 2 - #A = 3 + v by omega, Nat.pow_add]
    have h8d : 8 * 2 ^ (d - 4) = 2 ^ (d - 1) := by
      conv_rhs => rw [show d - 1 = 3 + (d - 4) by omega, Nat.pow_add]
    have hpow_d1 : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d + 1 = 2 + (d - 1) by omega, Nat.pow_add]
    have hpow_d0 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, Nat.pow_add]
    have h3d := three_mul_lt_two_pow_pred_add_two hd
    omega

/-- For `5 ≤ d`, `3 ≤ m ≤ d`, and distinct conglomerates `K ≠ K'` with `2 ≤ #(K ∩ K')`, there
exists `A ⊆ K ∩ K'` satisfying `max 2 (#(K ∩ K') - 1) ≤ #A ≤ d - 2` such that
`(splitMountain 𝔅₁ A).edges` is nonempty. -/
theorem exists_subset_inter_splitMountain_nonempty {α : Type*} [DecidableEq α]
    {d m : ℕ} {V : Finset α} {𝔅₁ : Mountain α} {K K' : Finset α}
    (hd : 5 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ 𝔅₁.degree x ≤ 2 ^ d - m)))
    (hK : IsConglomerate d m V 𝔅₁ K) (hK' : IsConglomerate d m V 𝔅₁ K')
    (hne : K ≠ K') (hinter : 2 ≤ #(K ∩ K')) :
    ∃ A ⊆ K ∩ K',
      max 2 (#(K ∩ K') - 1) ≤ #A ∧ #A ≤ d - 2 ∧ (splitMountain 𝔅₁ A).edges.Nonempty := by
  set B := K ∩ K'
  have hB_le : #B ≤ d - 2 := hK.card_inter_le_sub_two (by omega) hm hmd hmax3 hK' hne
  have hcard1 : ∀ F ∈ 𝔅₁.edges, #F ≤ d :=
    fun _ hF ↦ 𝔅₁.card_le_of_three_le_filter_degree_le hm hmax3 hF
  rcases eq_or_lt_of_le hinter with hB2 | hBgt2
  · have hBeq2 : #B = 2 := hB2.symm
    refine ⟨B, Finset.Subset.rfl, by omega, hB_le, ?_⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hBK : B ⊆ K := Finset.inter_subset_left
    let 𝒮₀ := K.powerset.filter (fun L ↦ #L ≤ 1)
    let 𝒰 := (K \ B).powerset.filter (fun F ↦ 2 ≤ #F)
    have hdisj : Disjoint 𝒮₀ (𝒰.image (B ∪ ·)) := by
      rw [Finset.disjoint_left]
      intro L hL1 hL2
      rw [Finset.mem_filter] at hL1
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hL2
      have := (Finset.mem_filter.mp hF).2.trans
        (Finset.card_le_card (Finset.subset_union_right (s₁ := B)))
      omega
    have hunion_sub : 𝒮₀ ∪ 𝒰.image (B ∪ ·) ⊆ K.powerset \ 𝔅₁.edges := by
      intro L hL
      rcases Finset.mem_union.mp hL with hL0 | hL1
      · rw [Finset.mem_filter] at hL0
        refine Finset.mem_sdiff.mpr ⟨hL0.1, fun hLB ↦ ?_⟩
        have := 𝔅₁.two_le_card hLB
        omega
      · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hL1
        rw [Finset.mem_filter, Finset.mem_powerset] at hF
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hBK (hF.1.trans sdiff_subset)),
            fun hunionB ↦ ?_⟩
        have hmem_split : F ∈ (splitMountain 𝔅₁ B).edges := by
          rw [Mountain.mem_edges_iff, mem_splitMountain_iff]
          exact ⟨disjoint_sdiff_self_left.mono_left hF.1, hF.2, Mountain.mem_edges_iff.mp hunionB⟩
        rw [hemp] at hmem_split
        exact Finset.notMem_empty F hmem_split
    have hinj : Set.InjOn (B ∪ ·) (𝒰 : Set (Finset α)) := by
      intro F₁ h₁ F₂ h₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
      dsimp only at hEq
      have hSd := congrArg (· \ B) hEq
      rwa [Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right h₁.1),
        Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right h₂.1)] at hSd
    have h𝒮₀_card : #𝒮₀ = d + 2 := by dsimp [𝒮₀]; rw [card_powerset_le_one K, hK.card_eq]
    have hKB_card : #(K \ B) = d - 1 := by
      have hsd := Finset.card_sdiff_add_card_eq_card hBK
      rw [hK.card_eq, hBeq2] at hsd
      omega
    have h𝒰_card : #𝒰 = 2 ^ (d - 1) - d := by
      have hpart := card_powerset_two_le (K \ B)
      change #𝒰 + (#(K \ B) + 1) = 2 ^ #(K \ B) at hpart
      rw [hKB_card] at hpart
      omega
    have htot_ge : (d + 2) + (2 ^ (d - 1) - d) ≤ #(K.powerset \ 𝔅₁.edges) := by
      calc (d + 2) + (2 ^ (d - 1) - d)
          = #𝒮₀ + #(𝒰.image (B ∪ ·)) := by
            rw [h𝒮₀_card, Finset.card_image_of_injOn hinj, h𝒰_card]
        _ = #(𝒮₀ ∪ 𝒰.image (B ∪ ·)) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(K.powerset \ 𝔅₁.edges) := Finset.card_le_card hunion_sub
    have htot_le := hK.card_powerset_sdiff_le (by omega)
    have h3d := three_mul_lt_two_pow_pred_add_two hd
    omega
  · have hB3 : 3 ≤ #B := by omega
    have h2D := hK.two_le_card_powersetCard_inter (by omega) hmd hcard1
    obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < #(K.powersetCard d ∩ 𝔅₁.edges))
    rw [Finset.mem_inter, Finset.mem_powersetCard] at hD
    let A := D ∩ B
    have hAB : A ⊆ B := Finset.inter_subset_right
    have hAD : A ⊆ D := Finset.inter_subset_left
    have hKD_card : #(K \ D) = 1 := by
      have hsd := Finset.card_sdiff_add_card_eq_card hD.1.1
      rw [hK.card_eq, hD.1.2] at hsd
      omega
    have hBD_le : #(B \ D) ≤ 1 := hKD_card ▸ Finset.card_le_card
      (Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl)
    have hsplitB : #A + #(B \ D) = #B := by
      dsimp [A]
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff B D
    have hDA_card : 2 ≤ #(D \ A) := by
      have hsd := Finset.card_sdiff_add_card_eq_card hAD
      omega
    refine ⟨A, hAB, by omega, (Finset.card_le_card hAB).trans hB_le, ⟨D \ A, ?_⟩⟩
    rw [edges_splitMountain]
    exact Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr ⟨hD.2, hAD, hDA_card⟩, rfl⟩

end PeeledAndSplitMountains

end Papers.arxiv_2501_01294
