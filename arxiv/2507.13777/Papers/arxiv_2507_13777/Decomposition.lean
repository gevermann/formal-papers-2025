module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "Intertwining local (adjacency) metric dimension with the clique number of a graph",
   arXiv:2507.13777 (v1), https://arxiv.org/abs/2507.13777v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13777.Packing

/-!
# Structural Claims (I)–(V) on the Greedy Decomposition (`arXiv:2507.13777`)

This module establishes the five structural properties `(I)`–`(V)` from Section 2 (lines 232–247)
of Ali Ghalavand, Sandi Klavžar, and Xueliang Li,
*"Intertwining local (adjacency) metric dimension with the clique number of a graph"*
(`arXiv:2507.13777v1`).

## Main declarations

* `Papers.arxiv_2507_13777.starBaseClique`,
  `Papers.arxiv_2507_13777.card_starBaseClique`,
  `Papers.arxiv_2507_13777.isClique_starBaseClique`.
* `Papers.arxiv_2507_13777.claim_I`, `Papers.arxiv_2507_13777.claim_II`,
  `Papers.arxiv_2507_13777.claim_II_general`, `Papers.arxiv_2507_13777.claim_III`,
  `Papers.arxiv_2507_13777.claim_III_literal`, `Papers.arxiv_2507_13777.claim_IV`,
  `Papers.arxiv_2507_13777.claim_IV_remVerts`, `Papers.arxiv_2507_13777.claim_V`,
  `Papers.arxiv_2507_13777.exists_pair_induced_pathGraph_three_of_edge`.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`),
  Section 2:
  * Line 233 (Claim `(I)`): `claim_I`.
  * Lines 234–235 (Claim `(II)`): `claim_II`, `claim_II_general`.
  * Lines 236–239 (Claim `(III)`): `claim_III`, `claim_III_literal`.
  * Lines 240–241 (Claim `(IV)`): `claim_IV`, `claim_IV_remVerts`.
  * Lines 243–246 (Claim `(V)`): `claim_V`, `exists_pair_induced_pathGraph_three_of_edge`.

## Formalization Notes

* Section 2, line 238 writes `K_{Γ + 1}` for the order-`(2ω(G) - Γ + 1)` subgraph
  `G[V(X^Γ_i) ∪ {x^Υ_{j_l}}]`; `claim_III` proves non-cliquehood (`≇ K_{2ω - Γ + 1}`) used
  downstream, and `claim_III_literal` also records `≇ K_{Γ + 1}`.
* Section 2, line 244 writes `x^Γ_{i_{l_1}} ≠ x^{ω(G)}_{j_{l_2}}` instead of adjacency
  `G.Adj x^Γ_{i_{l_1}} x^{ω(G)}_{j_{l_2}}` in Claim `(V)`; `claim_V` proves the intended
  adjacency statement, while `Papers.arxiv_2507_13777.Counterexamples` gives a connected
  counterexample to the unguarded `≠` condition when `E_G({x^Γ_{i_{l_1}}}, X^ω_j) = ∅`.
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

section ClaimI

variable {V : Type*}

/-! ### Structural Claims (I)–(V) (Section 2, lines 232–247) -/

/-- **Claim (I)** (Section 2, line 233): for any vertex subset `X`, external vertex `v ∉ X`, and
subset `S ⊆ X` with `S.card = G.cliqueNum` (in particular `X ∈ K_1(G)`), `insert v (S : Set V)` is
not a clique in `G`. -/
theorem claim_I [Finite V] {G : SimpleGraph V} {X S : Finset V} {v : V}
    (hvX : v ∉ X) (hSX : S ⊆ X) (hS_card : S.card = G.cliqueNum) :
    ¬ G.IsClique (insert v (S : Set V)) := by
  classical
  intro hcl
  have hvS : v ∉ S := fun hv ↦ hvX (hSX hv)
  have hcl' : G.IsClique ((insert v S : Finset V) : Set V) := by
    rwa [Finset.coe_insert]
  exact cliqueFree_cliqueNum_add_one G (insert v S)
    ⟨hcl', by rw [Finset.card_insert_of_notMem hvS, hS_card]⟩

end ClaimI

section StructuralClaims

variable {V : Type*} [Fintype V]

/-- Base `ω`-clique `{x^Γ_{i, 0}, ..., x^Γ_{i, ω - 1}}` inside `X ∈ stageBlocks G Γ`
(`Γ < G.cliqueNum`). -/
noncomputable def starBaseClique {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) : Finset V :=
  (Finset.univ.filter fun l : Fin (G.cliqueNum + 1) ↦ l.val < G.cliqueNum).map
    (starBlockEmb hX hΓ).toEmbedding

theorem mem_starBaseClique_iff {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) {u : V} :
    u ∈ starBaseClique hX hΓ ↔
      ∃ l : Fin (G.cliqueNum + 1), l.val < G.cliqueNum ∧ starVertex hX hΓ l = u := by
  simp [starBaseClique, starVertex_def]

theorem starBaseClique_subset {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) :
    starBaseClique hX hΓ ⊆ X := by
  intro u hu
  obtain ⟨l, -, rfl⟩ := (mem_starBaseClique_iff hX hΓ).mp hu
  exact starVertex_mem hX hΓ l

theorem card_starBaseClique {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) :
    (starBaseClique hX hΓ).card = G.cliqueNum := by
  rw [starBaseClique, Finset.card_map]
  have hbij : (Finset.univ.filter fun l : Fin (G.cliqueNum + 1) ↦ l.val < G.cliqueNum) =
      Finset.univ.erase ⟨G.cliqueNum, Nat.lt_succ_self _⟩ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have hlt := l.isLt
    refine ⟨fun h ↦ ⟨fun heq ↦ by have hv := congrArg Fin.val heq; dsimp only at hv; omega,
      trivial⟩,
      fun ⟨hne, _⟩ ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h ↦ hne (Fin.ext h)⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

theorem isClique_starBaseClique {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) :
    G.IsClique (starBaseClique hX hΓ : Set V) := by
  intro a ha b hb hab
  obtain ⟨la, hla, rfl⟩ := (mem_starBaseClique_iff hX hΓ).mp (Finset.mem_coe.mp ha)
  obtain ⟨lb, hlb, rfl⟩ := (mem_starBaseClique_iff hX hΓ).mp (Finset.mem_coe.mp hb)
  rw [starVertex_adj_iff]
  exact completeSubStar_adj_of_lt (fun h ↦ hab (congrArg _ h)) hla hlb

/-- **General Claim (II)**: for `2 ≤ Γ < G.cliqueNum`, `X ∈ stageBlocks G Γ`, any base-clique
vertex `u₀ ∈ starBaseClique hX hΓ`, and any `v ∈ remVerts G Γ` with `v ∉ X`, the set
`insert v ((starBaseClique hX hΓ : Set V) \ {u₀})` is not a clique in `G`. -/
theorem claim_II_general {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hΓ2 : 2 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    {u₀ v : V} (hu₀ : u₀ ∈ starBaseClique hX hΓ) (hv_rem : v ∈ remVerts G Γ) (hvX : v ∉ X) :
    ¬ G.IsClique (insert v ((starBaseClique hX hΓ : Set V) \ {u₀})) := by
  classical
  intro hcl
  let C := starBaseClique hX hΓ
  have hCX : C ⊆ X := starBaseClique_subset hX hΓ
  have hvC : v ∉ C := fun h ↦ hvX (hCX h)
  have hC_cl : G.IsClique (C : Set V) := isClique_starBaseClique hX hΓ
  have hC_card : C.card = G.cliqueNum := card_starBaseClique hX hΓ
  have hadj_erase : ∀ w ∈ C.erase u₀, G.Adj v w := by
    intro w hw
    obtain ⟨hwu₀, hwC⟩ := Finset.mem_erase.mp hw
    exact hcl (Set.mem_insert v _)
      (Set.mem_insert_of_mem v ⟨hwC, hwu₀⟩)
      (fun h ↦ hvC (h ▸ hwC))
  by_cases hvu₀ : G.Adj v u₀
  · have hcl_full : G.IsClique ((insert v C : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haC <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbC
      · exact (hab rfl).elim
      · by_cases hbu₀ : b = u₀
        · exact hbu₀ ▸ hvu₀
        · exact hadj_erase b (Finset.mem_erase.mpr ⟨hbu₀, hbC⟩)
      · by_cases hau₀ : a = u₀
        · exact (hau₀ ▸ hvu₀).symm
        · exact (hadj_erase a (Finset.mem_erase.mpr ⟨hau₀, haC⟩)).symm
      · exact hC_cl haC hbC hab
    exact cliqueFree_cliqueNum_add_one G (insert v C)
      ⟨hcl_full, by rw [Finset.card_insert_of_notMem hvC, hC_card]⟩
  · have hN_card : (C.erase u₀).card = G.cliqueNum - 1 := by
      rw [Finset.card_erase_of_mem hu₀, hC_card]
    obtain ⟨f, hf_map⟩ := exists_embedding_completeSubStar_of_isClique hC_card hC_cl hvC
      (le_refl 1) (by omega) (Finset.erase_subset u₀ C)
      (fun u hu ↦ ⟨fun hvu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hvu₀ (heq ▸ hvu), hu⟩,
        fun huE ↦ hadj_erase u huE⟩) hN_card
    have hsub2 : insert v C ⊆ remVerts G (1 + 1) := by
      refine Finset.Subset.trans ?_ (remVerts_anti G (by omega) hΓ2)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · exact hv_rem
      · exact subset_remVerts_of_mem_stageBlocks hX (hCX hzC)
    have hblk1 : IsStageBlock G 1 (insert v C) :=
      (isStageBlock_of_lt (by omega)).mpr ⟨f, hf_map⟩
    exact not_isStageBlock_of_subset_remVerts_succ (le_refl 1) ⟨v, by simp⟩ hsub2 hblk1

/-- **Claim (II)** (Section 2, lines 234–235): for `2 ≤ Γ < G.cliqueNum`, `X ∈ stageBlocks G Γ`,
`j ∈ {ω - Γ - 1, ω - Γ}` (0-indexed `{ω - Γ, ω - Γ + 1}`), and `v ∈ remVerts G Γ` with `v ∉ X`,
`((starBaseClique \ {x_{ω-Γ-1}, x_{ω-Γ}}) ∪ {x_j, v})` does not induce `K_ω`. -/
theorem claim_II [DecidableEq V] {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    (hΓ2 : 2 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    {j : Fin (G.cliqueNum + 1)}
    (hj : j = ⟨G.cliqueNum - Γ - 1, by omega⟩ ∨ j = ⟨G.cliqueNum - Γ, by omega⟩)
    {v : V} (hv : v ∈ remVerts G Γ \ X) :
    let l₁ : Fin (G.cliqueNum + 1) := ⟨G.cliqueNum - Γ - 1, by omega⟩
    let l₂ : Fin (G.cliqueNum + 1) := ⟨G.cliqueNum - Γ, by omega⟩
    ¬ G.IsClique
      ((((starBaseClique hX hΓ \ {starVertex hX hΓ l₁, starVertex hX hΓ l₂}) ∪
          {starVertex hX hΓ j, v} : Finset V)) : Set V) := by
  intro l₁ l₂ hcl
  obtain ⟨hv_rem, hvX⟩ := Finset.mem_sdiff.mp hv
  have hl₁_mem : starVertex hX hΓ l₁ ∈ starBaseClique hX hΓ :=
    (mem_starBaseClique_iff hX hΓ).mpr ⟨l₁, by dsimp [l₁]; omega, rfl⟩
  have hl₂_mem : starVertex hX hΓ l₂ ∈ starBaseClique hX hΓ :=
    (mem_starBaseClique_iff hX hΓ).mpr ⟨l₂, by dsimp [l₂]; omega, rfl⟩
  have hl₁₂ : starVertex hX hΓ l₁ ≠ starVertex hX hΓ l₂ :=
    (starVertex_injective hX hΓ).ne (by
      intro h; have hv' := congrArg Fin.val h; dsimp [l₁, l₂] at hv'; omega)
  rcases hj with rfl | rfl
  · refine claim_II_general hΓ2 hΓ hX hl₂_mem hv_rem hvX ?_
    have heq : (((starBaseClique hX hΓ \ {starVertex hX hΓ l₁, starVertex hX hΓ l₂}) ∪
        {starVertex hX hΓ l₁, v} : Finset V) : Set V) =
        insert v ((starBaseClique hX hΓ : Set V) \ {starVertex hX hΓ l₂}) := by
      ext z
      simp only [Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hzC, hnot⟩ | rfl | rfl)
        · exact Or.inr ⟨hzC, fun h ↦ hnot (Or.inr h)⟩
        · exact Or.inr ⟨hl₁_mem, hl₁₂⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hzC, hne2⟩)
        · exact Or.inr (Or.inr rfl)
        · by_cases h1 : z = starVertex hX hΓ l₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inl ⟨hzC, fun h ↦ h.elim h1 hne2⟩
    rwa [← heq]
  · refine claim_II_general hΓ2 hΓ hX hl₁_mem hv_rem hvX ?_
    have heq : (((starBaseClique hX hΓ \ {starVertex hX hΓ l₁, starVertex hX hΓ l₂}) ∪
        {starVertex hX hΓ l₂, v} : Finset V) : Set V) =
        insert v ((starBaseClique hX hΓ : Set V) \ {starVertex hX hΓ l₁}) := by
      ext z
      simp only [Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hzC, hnot⟩ | rfl | rfl)
        · exact Or.inr ⟨hzC, fun h ↦ hnot (Or.inl h)⟩
        · exact Or.inr ⟨hl₂_mem, hl₁₂.symm⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hzC, hne1⟩)
        · exact Or.inr (Or.inr rfl)
        · by_cases h2 : z = starVertex hX hΓ l₂
          · exact Or.inr (Or.inl h2)
          · exact Or.inl ⟨hzC, fun h ↦ h.elim hne1 h2⟩
    rwa [← heq]

/-- **Claim (III)** (Section 2, lines 236–239): for
`G.cliqueNum + 1 ≤ Γ ≤ Υ ≤ 2 * G.cliqueNum - 1`, `X ∈ stageBlocks G Γ`, `Y ∈ stageBlocks G Υ`
with `X ≠ Y`, and `v ∈ Y`, `insert v (X : Set V)` is not a clique in `G`. -/
theorem claim_III {G : SimpleGraph V} {Γ Υ : ℕ} {X Y : Finset V} {v : V}
    (hΓ : G.cliqueNum + 1 ≤ Γ) (hΓΥ : Γ ≤ Υ) (hΥ : Υ ≤ 2 * G.cliqueNum - 1)
    (hX : X ∈ stageBlocks G Γ) (hY : Y ∈ stageBlocks G Υ) (hne : X ≠ Y) (hv : v ∈ Y) :
    ¬ G.IsClique (insert v (X : Set V)) := by
  classical
  intro hcl
  have hvX : v ∉ X := by
    rcases eq_or_lt_of_le hΓΥ with rfl | hlt
    · exact Finset.disjoint_right.mp (disjoint_of_mem_stageBlocks hX hY hne) hv
    · exact Finset.disjoint_right.mp
        (disjoint_of_mem_stageBlocks_of_lt (by omega) hlt hX hY) hv
  obtain ⟨hX_card, -⟩ := (isStageBlock_of_ge (by omega)).mp (isStageBlock_of_mem_stageBlocks hX)
  have hv_rem : v ∈ remVerts G Γ :=
    remVerts_anti G (by omega) hΓΥ (subset_remVerts_of_mem_stageBlocks hY hv)
  have hsub : insert v X ⊆ remVerts G ((Γ - 1) + 1) := by
    have heq : (Γ - 1) + 1 = Γ := by omega
    rw [heq]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact hv_rem
    · exact subset_remVerts_of_mem_stageBlocks hX hzX
  have hcl' : G.IsClique ((insert v X : Finset V) : Set V) := by rwa [Finset.coe_insert]
  have hblk : IsStageBlock G (Γ - 1) (insert v X) := by
    rw [isStageBlock_of_ge (by omega)]
    exact ⟨by rw [Finset.card_insert_of_notMem hvX, hX_card]; omega, hcl'⟩
  exact not_isStageBlock_of_subset_remVerts_succ (by omega) ⟨v, by simp⟩ hsub hblk

/-- Literal cardinality-mismatched statement in Section 2, line 238 (`≇ K_{Γ + 1}`). -/
theorem claim_III_literal {G : SimpleGraph V} {Γ : ℕ} {X : Finset V} {v : V}
    (hΓ : G.cliqueNum + 1 ≤ Γ) (hX : X ∈ stageBlocks G Γ) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin (Γ + 1))) ≃g G.induce (insert v (X : Set V))) := by
  classical
  rintro ⟨iso⟩
  have hcard := Fintype.card_congr iso.toEquiv
  let ins : Finset V := insert v X
  have hcoe : (insert v (X : Set V)) = (ins : Set V) := (Finset.coe_insert v X).symm
  have hcard_rhs : Fintype.card ↥(insert v (X : Set V)) = ins.card := by
    refine (Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by rw [hcoe])).trans ?_
    exact Fintype.card_coe ins
  rw [Fintype.card_fin] at hcard
  have hcard' : Γ + 1 = ins.card := hcard.trans hcard_rhs
  obtain ⟨hX_card, -⟩ := (isStageBlock_of_ge (by omega)).mp (isStageBlock_of_mem_stageBlocks hX)
  have hle : ins.card ≤ X.card + 1 := Finset.card_insert_le v X
  omega

/-- **Claim (IV) on `remVerts G ω`** (Section 2, lines 240–241): for `2 ≤ G.cliqueNum`, any
`Y ∈ stageBlocks G G.cliqueNum` has no edges in `G` to any `v ∈ remVerts G G.cliqueNum`
outside `Y`. -/
theorem claim_IV_remVerts {G : SimpleGraph V} (hω : 2 ≤ G.cliqueNum)
    {Y : Finset V} (hY : Y ∈ stageBlocks G G.cliqueNum)
    {y v : V} (hy : y ∈ Y) (hv_rem : v ∈ remVerts G G.cliqueNum) (hvY : v ∉ Y) :
    ¬ G.Adj y v := by
  classical
  intro hadj
  obtain ⟨hY_card_raw, hY_cl⟩ :=
    (isStageBlock_of_ge (le_refl G.cliqueNum)).mp (isStageBlock_of_mem_stageBlocks hY)
  have hY_card : Y.card = G.cliqueNum := by omega
  let N : Finset V := Y.filter fun u ↦ G.Adj v u
  have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hy, hadj.symm⟩
  have hN_pos : 1 ≤ N.card := Finset.one_le_card.mpr ⟨y, hyN⟩
  have hNY : N ⊆ Y := Finset.filter_subset _ Y
  have hN_le : N.card ≤ G.cliqueNum := hY_card ▸ Finset.card_le_card hNY
  by_cases hN_eq : N.card = G.cliqueNum
  · have hNY_eq : N = Y := Finset.eq_of_subset_of_card_le hNY (by omega)
    have hcl_full : G.IsClique ((insert v Y : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haY <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbY
      · exact (hab rfl).elim
      · exact (Finset.mem_filter.mp (hNY_eq ▸ hbY)).2
      · exact (Finset.mem_filter.mp (hNY_eq ▸ haY)).2.symm
      · exact hY_cl haY hbY hab
    exact cliqueFree_cliqueNum_add_one G (insert v Y)
      ⟨hcl_full, by rw [Finset.card_insert_of_notMem hvY, hY_card]⟩
  · let r : ℕ := G.cliqueNum - N.card
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ G.cliqueNum - 1 := by omega
    have hN_card : N.card = G.cliqueNum - r := by omega
    obtain ⟨f, hf_map⟩ := exists_embedding_completeSubStar_of_isClique hY_card hY_cl hvY hr1 hr2
      hNY (fun u hu ↦ ⟨fun hvu ↦ Finset.mem_filter.mpr ⟨hu, hvu⟩,
        fun huN ↦ (Finset.mem_filter.mp huN).2⟩) hN_card
    have hsub : insert v Y ⊆ remVerts G (r + 1) := by
      refine Finset.Subset.trans ?_ (remVerts_anti G (by omega) (show r + 1 ≤ G.cliqueNum by omega))
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzY
      · exact hv_rem
      · exact subset_remVerts_of_mem_stageBlocks hY hzY
    have hblk : IsStageBlock G r (insert v Y) := (isStageBlock_of_lt (by omega)).mpr ⟨f, hf_map⟩
    exact not_isStageBlock_of_subset_remVerts_succ hr1 ⟨v, by simp⟩ hsub hblk

/-- **Claim (IV)** (Section 2, lines 240–241): for `2 ≤ G.cliqueNum`, `G.cliqueNum ≤ Γ`,
`Y ∈ stageBlocks G G.cliqueNum`, `X ∈ stageBlocks G Γ` with `Y ≠ X`, `y ∈ Y`, and `x ∈ X`,
`¬ G.Adj y x`. -/
theorem claim_IV {G : SimpleGraph V} (hω : 2 ≤ G.cliqueNum) {Γ : ℕ}
    (hΓ_lo : G.cliqueNum ≤ Γ)
    {Y X : Finset V} (hY : Y ∈ stageBlocks G G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hne : Y ≠ X) {y x : V} (hy : y ∈ Y) (hx : x ∈ X) :
    ¬ G.Adj y x := by
  have hx_rem : x ∈ remVerts G G.cliqueNum :=
    remVerts_anti G (by omega) hΓ_lo (subset_remVerts_of_mem_stageBlocks hX hx)
  have hxY : x ∉ Y := by
    rcases eq_or_lt_of_le hΓ_lo with hEq | hlt
    · subst hEq
      exact Finset.disjoint_left.mp (disjoint_of_mem_stageBlocks hX hY hne.symm) hx
    · exact Finset.disjoint_right.mp
        (disjoint_of_mem_stageBlocks_of_lt (by omega) hlt hY hX) hx
  exact claim_IV_remVerts hω hY hy hx_rem hxY

/-- **Claim (V)** (Section 2, lines 243–246, under the intended adjacency hypothesis): if
`1 ≤ Γ < G.cliqueNum`, `X ∈ stageBlocks G Γ`, `Y ∈ stageBlocks G G.cliqueNum`, `u ∈ X`, `y ∈ Y`,
and `G.Adj u y`, then there exists `y' ∈ Y` (`y' ≠ y`) such that `G[{u, y, y'}] ≅ P_3` and
`¬ G.Adj u y'`. -/
theorem claim_V {G : SimpleGraph V} {Γ : ℕ} (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum)
    {X Y : Finset V} (hX : X ∈ stageBlocks G Γ) (hY : Y ∈ stageBlocks G G.cliqueNum)
    {u y : V} (hu : u ∈ X) (hy : y ∈ Y) (hadj : G.Adj u y) :
    ∃ y' ∈ Y, y' ≠ y ∧ ¬ G.Adj u y' ∧
      Nonempty (pathGraph 3 ≃g G.induce ({u, y, y'} : Set V)) := by
  classical
  have huY : u ∉ Y :=
    Finset.disjoint_left.mp (disjoint_of_mem_stageBlocks_of_lt hΓ1 hΓ hX hY) hu
  obtain ⟨hY_card_raw, hY_cl⟩ :=
    (isStageBlock_of_ge (le_refl G.cliqueNum)).mp (isStageBlock_of_mem_stageBlocks hY)
  have hY_card : Y.card = G.cliqueNum := by omega
  have hnot_all : ¬ ∀ z ∈ Y, G.Adj u z := by
    intro hall
    have hcl_full : G.IsClique ((insert u Y : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haY <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbY
      · exact (hab rfl).elim
      · exact hall b hbY
      · exact (hall a haY).symm
      · exact hY_cl haY hbY hab
    exact cliqueFree_cliqueNum_add_one G (insert u Y)
      ⟨hcl_full, by rw [Finset.card_insert_of_notMem huY, hY_card]⟩
  push Not at hnot_all
  obtain ⟨y', hy'Y, huy'_not⟩ := hnot_all
  have hy'y : y' ≠ y := fun h ↦ huy'_not (h ▸ hadj)
  have huy : u ≠ y := hadj.ne
  have huy' : u ≠ y' := fun h ↦ huY (h ▸ hy'Y)
  have hyy'_adj : G.Adj y y' := hY_cl hy hy'Y hy'y.symm
  refine ⟨y', hy'Y, hy'y, huy'_not, ?_⟩
  exact (nonempty_pathGraph_three_iso_induce_iff huy huy' hy'y.symm hyy'_adj).mpr
    (iff_of_true hadj huy'_not)

/-- Convenience wrapper for Processes `1` and `Γ`: whenever `u ∈ X ∈ K_Γ(G)` (`1 ≤ Γ < ω`) has
an edge to `Y ∈ K_ω(G)`, there exist `y₁, y₂ ∈ Y` (`y₁ ≠ y₂`) with `G.Adj u y₁`, `¬ G.Adj u y₂`,
and `G[{u, y₁, y₂}] ≅ P_3`. -/
theorem exists_pair_induced_pathGraph_three_of_edge {G : SimpleGraph V} {Γ : ℕ}
    (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum)
    {X Y : Finset V} (hX : X ∈ stageBlocks G Γ) (hY : Y ∈ stageBlocks G G.cliqueNum)
    {u : V} (hu : u ∈ X) (hedg : ∃ y ∈ Y, G.Adj u y) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ G.Adj u y₁ ∧ ¬ G.Adj u y₂ ∧
      Nonempty (pathGraph 3 ≃g G.induce ({u, y₁, y₂} : Set V)) := by
  obtain ⟨y₁, hy₁, hadj⟩ := hedg
  obtain ⟨y₂, hy₂, hne, hnot, hiso⟩ := claim_V hΓ1 hΓ hX hY hu hy₁ hadj
  exact ⟨y₁, hy₁, y₂, hy₂, hne.symm, hadj, hnot, hiso⟩

end StructuralClaims

end Papers.arxiv_2507_13777
