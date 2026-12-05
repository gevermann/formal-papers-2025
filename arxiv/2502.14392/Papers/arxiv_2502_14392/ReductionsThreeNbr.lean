module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14392.ReductionsThreeNbrAux

/-!
# Gained $1$-Reductions at Degree-$3$ Vertices with Three Distinct Neighbours

This module proves that every loopless degree-$3$ vertex $v_0$ with three distinct neighbours in a
$\chi$-split-tight gain multigraph admits a gained $1$-reduction preserving $\chi$-split-tightness,
and deduces the corresponding theorem for $\mathbb{Z}^2 \rtimes \mathcal{C}_s$-tight ($pm$-tight)
and general subgroup-tight ($H \le pm$) gain multigraphs.

## Main declarations

* `at_least_two_isKLTight_of_degree_three_three_neighbours`: at least two of the three candidate
  $1$-reductions at $v_0$ have $(2, 1)$-tight underlying multigraphs.
* `at_least_two_homBalanced_sparse_of_all_isKLTight`: when all three candidate $1$-reductions are
  $(2, 1)$-tight, at least two satisfy $\chi$-balanced $(2, 2)$-sparsity.
* `exists_balanced_sparse_of_all_isKLTight`: when all three candidate $1$-reductions are
  $(2, 1)$-tight, at least one satisfies balanced $(2, 3)$-sparsity.
* `isSplitTight_third_of_all_isKLTight_of_two_not_balanced_sparse`: when all three candidate
  $1$-reductions are $(2, 1)$-tight and two fail balanced $(2, 3)$-sparsity, the third is
  $\chi$-split-tight.
* `homBalanced_sparse_other_two_of_not_isKLTight`: when one candidate $1$-reduction fails
  $(2, 1)$-tightness, both remaining candidate $1$-reductions satisfy $\chi$-balanced
  $(2, 2)$-sparsity.
* `balanced_sparse_or_of_not_isKLTight`: when one candidate $1$-reduction fails
  $(2, 1)$-tightness, at least one of the remaining two satisfies balanced $(2, 3)$-sparsity.
* `exists_isGainedOneRedAt_of_degree_three_three_neighbours`,
  `exists_isGainedOneRedAt_isWallpaperTight_of_degree_three_three_neighbours`,
  `exists_isGainedOneRedAt_isPmTight_of_degree_three_three_neighbours`: existence of a tightness-
  preserving gained $1$-reduction at any degree-$3$ vertex with three distinct neighbours.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Proposition `\ref{Degree3Neighbour3}`,
  Lemma `\ref{Condition1Once}`, Lemma `\ref{Reflective6}`, Lemma `\ref{Reflective7}`,
  Lemma `\ref{Reflective5}`, Lemma `\ref{Fail1Pass3}`, and Lemma `\ref{Reflective8}`
  (Subsection `\ref{SubsubsectNeighbour3}`, including Figures `\ref{Fig3Neighbour}` and
  `\ref{FigReflective7}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open Set
open scoped Graph

/-! ### Internal star-reattachment contradiction helpers -/

section Helpers

private lemma not_homBalanced_attachStar3_of_count_two {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁.1 ≠ e₂.1) (he23 : e₂.1 ≠ e₃.1) (he13 : e₁.1 ≠ e₃.1)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    {U : Graph α β} (hUM : U ≤ M.graph) (hv₀U : v₀ ∉ V(U))
    (hv₁U : v₁ ∈ V(U)) (hv₂U : v₂ ∈ V(U)) (hv₃U : v₃ ∈ V(U))
    (hcU : E(U).ncard + 2 = 2 * V(U).ncard)
    (ηU : V(U) → ℤˣ)
    (hηU : ∀ d : E(U), χ ((M.restrictSubgraph hUM).gain d) =
      ηU ((M.restrictSubgraph hUM).orient.tail d) *
        (ηU ((M.restrictSubgraph hUM).orient.head d))⁻¹)
    (hη₁ : ηU ⟨v₁, hv₁U⟩ = (χ (M.outwardGain v₀ e₁))⁻¹)
    (hη₂ : ηU ⟨v₂, hv₂U⟩ = (χ (M.outwardGain v₀ e₂))⁻¹)
    (hη₃ : ηU ⟨v₃, hv₃U⟩ = (χ (M.outwardGain v₀ e₃))⁻¹) : False := by
  let K := attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 U
  have hKM : K ≤ M.graph := attachStar3_le hv₀ hUM
  have hbalK : (M.restrictSubgraph hKM).IsHomBalanced χ :=
    isHomBalanced_attachStar3 M χ hUM hv₀ hv₀U hv₁U hv₂U hv₃U hl₁ hl₂ hl₃ ηU hηU hη₁ hη₂ hη₃
  have hVU := hM.1.isKLSparse.finite_vertexSet.subset hUM.vertexSet_mono
  have hEU := hM.1.isKLSparse.finite_edgeSet.subset hUM.edgeSet_mono
  obtain ⟨hVK, hEK⟩ :=
    ncard_attachStar3 hUM hVU hEU hv₀U he12 he23 he13 hv₁U hv₂U hv₃U hl₁ hl₂ hl₃
  change V(K).ncard = V(U).ncard + 1 at hVK
  change E(K).ncard = E(U).ncard + 3 at hEK
  exact hM.not_isHomBalanced_of_ncard_eq hKM (by omega) hbalK

private lemma not_balanced_attachStar3_of_count_le_three {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁.1 ≠ e₂.1) (he23 : e₂.1 ≠ e₃.1) (he13 : e₁.1 ≠ e₃.1)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    {U : Graph α β} (hUM : U ≤ M.graph) (hv₀U : v₀ ∉ V(U))
    (hv₁U : v₁ ∈ V(U)) (hv₂U : v₂ ∈ V(U)) (hv₃U : v₃ ∈ V(U))
    (hcU : 2 * V(U).ncard ≤ E(U).ncard + 3)
    (ηU : V(U) → Γ)
    (hηU : ∀ d : E(U), (M.restrictSubgraph hUM).gain d =
      ηU ((M.restrictSubgraph hUM).orient.tail d) *
        (ηU ((M.restrictSubgraph hUM).orient.head d))⁻¹)
    (hη₁ : ηU ⟨v₁, hv₁U⟩ = (M.outwardGain v₀ e₁)⁻¹)
    (hη₂ : ηU ⟨v₂, hv₂U⟩ = (M.outwardGain v₀ e₂)⁻¹)
    (hη₃ : ηU ⟨v₃, hv₃U⟩ = (M.outwardGain v₀ e₃)⁻¹) : False := by
  let K := attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 U
  have hKM : K ≤ M.graph := attachStar3_le hv₀ hUM
  have hbalK : (M.restrictSubgraph hKM).IsBalanced :=
    isBalanced_attachStar3 M hUM hv₀ hv₀U hv₁U hv₂U hv₃U hl₁ hl₂ hl₃ ηU hηU hη₁ hη₂ hη₃
  have hVU := hM.1.isKLSparse.finite_vertexSet.subset hUM.vertexSet_mono
  have hEU := hM.1.isKLSparse.finite_edgeSet.subset hUM.edgeSet_mono
  obtain ⟨hVK, hEK⟩ :=
    ncard_attachStar3 hUM hVU hEU hv₀U he12 he23 he13 hv₁U hv₂U hv₃U hl₁ hl₂ hl₃
  change V(K).ncard = V(U).ncard + 1 at hVK
  change E(K).ncard = E(U).ncard + 3 at hEK
  have he₁K : e₁.1 ∈ E(K) := by
    rw [edgeSet_attachStar3 hUM hv₁U hv₂U hv₃U hl₁ hl₂ hl₃]
    exact Or.inr (mem_insert _ _)
  have hle := (hM.2.2 hKM hbalK).ncard_edgeSet_add_le_of_nonempty ⟨e₁.1, he₁K⟩
  omega

private lemma false_of_connected_inter_balanced_blockers {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁.1 ≠ e₂.1) (he23 : e₂.1 ≠ e₃.1) (he13 : e₁.1 ≠ e₃.1)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    {G₁₂ G₂₃ : Graph α β}
    (hB₁₂ : IsBalancedBlocker M v₀ e₁ e₂ v₁ v₂ G₁₂)
    (hB₂₃ : IsBalancedBlocker M v₀ e₂ e₃ v₂ v₃ G₂₃)
    (hinter : 1 < (V(G₁₂) ∩ V(G₂₃)).ncard)
    (hconn : (G₁₂ ⊓ G₂₃).Connected) : False := by
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, η₁₂, hη₁₂, hη₁_12, hη₂_12⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₂
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, η₂₃, hη₂₃, hη₂_23, hη₃_23⟩ :=
    exists_potential_of_isBalancedBlocker hB₂₃
  rw [isBalancedBlocker_def] at hB₁₂ hB₂₃
  obtain ⟨_, _, _, ht₁₂, _, hv₀₁₂, _⟩ := hB₁₂
  obtain ⟨_, _, _, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃
  have hagree := potentials_agree_of_connected_inf M (MonoidHom.id Γ) hG₁₂ hG₂₃ η₁₂ η₂₃
    hη₁₂ hη₂₃ hconn hv₂_12 hv₂_23 (hη₂_12.trans hη₂_23.symm)
  obtain ⟨ηU, hηU, hleft, hright⟩ :=
    glue_potentials_union M (MonoidHom.id Γ) hG₁₂ hG₂₃ η₁₂ η₂₃ hη₁₂ hη₂₃ hagree
  let U := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
  have hvU := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).vertexSet_union
  have hv₁U : v₁ ∈ V(U) := by rw [hvU]; exact Or.inl hv₁_12
  have hv₂U : v₂ ∈ V(U) := by rw [hvU]; exact Or.inl hv₂_12
  have hv₃U : v₃ ∈ V(U) := by rw [hvU]; exact Or.inr hv₃_23
  have hv₀U : v₀ ∉ V(U) := by rw [hvU]; simp [hv₀₁₂, hv₀₂₃]
  have hcU : 2 * V(U).ncard ≤ E(U).ncard + 3 := by
    rcases tight_two_three_pair_trichotomy hM.1 he12 he23 he13 hl₁ hl₂ hl₃
      hG₁₂ ht₁₂ hv₁_12 hv₂_12 hv₀₁₂ hG₂₃ ht₂₃ hv₂_23 hv₃_23 hv₀₂₃ with
      ⟨_, hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨h1, _, _⟩
    · change E(U).ncard + 3 = 2 * V(U).ncard at hc; omega
    · change E(U).ncard + 2 = 2 * V(U).ncard at hc; omega
    · omega
  exact not_balanced_attachStar3_of_count_le_three hM hv₀ he12 he23 he13 hl₁ hl₂ hl₃
    (Graph.IsSubgraph.union_le hG₁₂ hG₂₃) hv₀U hv₁U hv₂U hv₃U hcU ηU hηU
    ((hleft _ hv₁_12).trans hη₁_12) ((hleft _ hv₂_12).trans hη₂_12)
    ((hright _ hv₃_23).trans hη₃_23)

private lemma false_of_edge_inter_nonempty_balanced_blockers {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁.1 ≠ e₂.1) (he23 : e₂.1 ≠ e₃.1) (he13 : e₁.1 ≠ e₃.1)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    {G₁₂ G₂₃ : Graph α β}
    (hB₁₂ : IsBalancedBlocker M v₀ e₁ e₂ v₁ v₂ G₁₂)
    (hB₂₃ : IsBalancedBlocker M v₀ e₂ e₃ v₂ v₃ G₂₃)
    (hEne : E(G₁₂ ⊓ G₂₃).Nonempty) : False := by
  have hB₁₂' := hB₁₂
  have hB₂₃' := hB₂₃
  rw [isBalancedBlocker_def] at hB₁₂' hB₂₃'
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, ht₁₂, _, hv₀₁₂, _⟩ := hB₁₂'
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃'
  rcases tight_two_three_pair_trichotomy hM.1 he12 he23 he13 hl₁ hl₂ hl₃
    hG₁₂ ht₁₂ hv₁_12 hv₂_12 hv₀₁₂ hG₂₃ ht₂₃ hv₂_23 hv₃_23 hv₀₂₃ with
    ⟨hgt1, _, _, ht_inf⟩ | ⟨hgt1, _, hc_inf⟩ | ⟨_, _, hE0⟩
  · exact false_of_connected_inter_balanced_blockers hM hv₀ he12 he23 he13 hl₁ hl₂ hl₃
      hB₁₂ hB₂₃ hgt1 ht_inf.connected_two_three
  · rcases Graph.connected_or_two_isolated_of_isKLSparse_two_three
      (ht₁₂.isKLSparse.mono_le inf_le_left) hc_inf with hconn | ⟨_, hE0⟩
    · exact false_of_connected_inter_balanced_blockers hM hv₀ he12 he23 he13 hl₁ hl₂ hl₃
        hB₁₂ hB₂₃ hgt1 hconn
    · exact hEne.ne_empty hE0
  · exact hEne.ne_empty hE0

end Helpers

/-! ### Condition 1 and Condition 2/3 interaction across the three candidate $1$-reductions -/

section CandidateTripleLemmas

/-- At least two of the three candidate $1$-reductions at a loopless degree-$3$ vertex `v₀` with
three distinct neighbours have `(2, 1)`-tight underlying multigraphs. -/
theorem at_least_two_isKLTight_of_degree_three_three_neighbours {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃) :
    let L₁₂ := candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂
    let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
    let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
    (L₁₂.graph.IsKLTight 2 1 ∧ L₂₃.graph.IsKLTight 2 1) ∨
      (L₂₃.graph.IsKLTight 2 1 ∧ L₃₁.graph.IsKLTight 2 1) ∨
      (L₃₁.graph.IsKLTight 2 1 ∧ L₁₂.graph.IsKLTight 2 1) := by
  intro L₁₂ L₂₃ L₃₁
  have h12v : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he12
  have h23v : e₂.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he23
  have h13v : e₁.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he13
  by_cases ht₁₂ : L₁₂.graph.IsKLTight 2 1
  · by_cases ht₂₃ : L₂₃.graph.IsKLTight 2 1
    · exact Or.inl ⟨ht₁₂, ht₂₃⟩
    · refine Or.inr (Or.inr ⟨?_, ht₁₂⟩)
      by_contra hnot₃₁
      obtain ⟨G₂₃, hB₂₃⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₂ e₃
        hl₂.inc_left hv₂ hv₃).mp ht₂₃
      obtain ⟨G₃₁, hB₃₁⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₃ e₁
        hl₃.inc_left hv₃ hv₁).mp hnot₃₁
      rw [isTight21Blocker_iff] at hB₂₃ hB₃₁
      obtain ⟨hG₂₃, htG₂₃, hv₂G, hv₃G, hv₀G₂₃⟩ := hB₂₃
      obtain ⟨hG₃₁, htG₃₁, hv₃G', hv₁G', hv₀G₃₁⟩ := hB₃₁
      exact (not_both_isKLTight_two_one_of_three_neighbours hM.1 h23v h13v.symm h12v.symm
        hl₂ hl₃ hl₁ (le_deleteVerts_singleton_of_notMem hG₂₃ hv₀G₂₃) htG₂₃ hv₂G hv₃G).2
        ⟨G₃₁, le_deleteVerts_singleton_of_notMem hG₃₁ hv₀G₃₁, htG₃₁, hv₃G', hv₁G'⟩
  · obtain ⟨G₁₂, hB₁₂⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₁ e₂
      hl₁.inc_left hv₁ hv₂).mp ht₁₂
    rw [isTight21Blocker_iff] at hB₁₂
    obtain ⟨hG₁₂, htG₁₂, hv₁G, hv₂G, hv₀G₁₂⟩ := hB₁₂
    have hboth := not_both_isKLTight_two_one_of_three_neighbours hM.1 h12v h23v h13v
      hl₁ hl₂ hl₃ (le_deleteVerts_singleton_of_notMem hG₁₂ hv₀G₁₂) htG₁₂ hv₁G hv₂G
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · by_contra hnot₂₃
      obtain ⟨G₂₃, hB₂₃⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₂ e₃
        hl₂.inc_left hv₂ hv₃).mp hnot₂₃
      rw [isTight21Blocker_iff] at hB₂₃
      obtain ⟨hG₂₃, htG₂₃, hv₂G', hv₃G', hv₀G₂₃⟩ := hB₂₃
      exact hboth.2 ⟨G₂₃, le_deleteVerts_singleton_of_notMem hG₂₃ hv₀G₂₃, htG₂₃, hv₂G', hv₃G'⟩
    · by_contra hnot₃₁
      obtain ⟨G₃₁, hB₃₁⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₃ e₁
        hl₃.inc_left hv₃ hv₁).mp hnot₃₁
      rw [isTight21Blocker_iff] at hB₃₁
      obtain ⟨hG₃₁, htG₃₁, hv₃G', hv₁G', hv₀G₃₁⟩ := hB₃₁
      exact hboth.1 ⟨G₃₁, le_deleteVerts_singleton_of_notMem hG₃₁ hv₀G₃₁, htG₃₁, hv₁G', hv₃G'⟩

/-- If all three candidate $1$-reductions at `v₀` are `(2, 1)`-tight, at least two satisfy
`χ`-balanced `(2, 2)`-sparsity. -/
theorem at_least_two_homBalanced_sparse_of_all_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    (hne12 : v₁ ≠ v₂) (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃) :
    let L₁₂ := candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂
    let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
    let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
    let P (L : Graph.LabelledGraph α β Γ) : Prop :=
      ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
        (L.restrictSubgraph hHL).IsHomBalanced χ → H.IsKLSparse 2 2
    (P L₁₂ ∧ P L₂₃) ∨ (P L₂₃ ∧ P L₃₁) ∨ (P L₃₁ ∧ P L₁₂) := by
  intro L₁₂ L₂₃ L₃₁ P
  have h12v : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he12
  have h23v : e₂.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he23
  have h13v : e₁.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he13
  have hpair : ∀ {w₁ w₂ w₃ : α} {f₁ f₂ f₃ : E(M.graph)}
      (hf12 : f₁.1 ≠ f₂.1) (hf23 : f₂.1 ≠ f₃.1) (hf13 : f₁.1 ≠ f₃.1)
      (hfl₁ : M.graph.IsLink f₁.1 v₀ w₁) (hfl₂ : M.graph.IsLink f₂.1 v₀ w₂)
      (hfl₃ : M.graph.IsLink f₃.1 v₀ w₃)
      {G_ab G_bc : Graph α β}
      (hBab : IsHomBalancedBlocker χ M v₀ f₁ f₂ w₁ w₂ G_ab)
      (hBbc : IsHomBalancedBlocker χ M v₀ f₂ f₃ w₂ w₃ G_bc), False := by
    intro w₁ w₂ w₃ f₁ f₂ f₃ hf12 hf23 hf13 hfl₁ hfl₂ hfl₃ G_ab G_bc hBab hBbc
    obtain ⟨hGab, hw₁_ab, hw₂_ab, η_ab, hη_ab, hη₁_ab, hη₂_ab⟩ :=
      exists_potential_of_isHomBalancedBlocker hBab
    obtain ⟨hGbc, hw₂_bc, hw₃_bc, η_bc, hη_bc, hη₂_bc, hη₃_bc⟩ :=
      exists_potential_of_isHomBalancedBlocker hBbc
    rw [isHomBalancedBlocker_def] at hBab hBbc
    obtain ⟨_, _, _, ht_ab, _, hv₀_ab, _⟩ := hBab
    obtain ⟨_, _, _, ht_bc, _, hv₀_bc, _⟩ := hBbc
    obtain ⟨hcU, _, ht_inf⟩ := count_two_two_and_tight_two_two_pair hM.1 hf12 hf23 hf13
      hfl₁ hfl₂ hfl₃ hGab ht_ab.ncard_edgeSet_add_eq hw₁_ab hw₂_ab hv₀_ab
      hGbc ht_bc hw₂_bc hw₃_bc hv₀_bc
    have hagree := potentials_agree_of_connected_inf M χ hGab hGbc η_ab η_bc hη_ab hη_bc
      ht_inf.connected_two_two hw₂_ab hw₂_bc (hη₂_ab.trans hη₂_bc.symm)
    obtain ⟨ηU, hηU, hleft, hright⟩ :=
      glue_potentials_union M χ hGab hGbc η_ab η_bc hη_ab hη_bc hagree
    let U := (Graph.Compatible.of_le_le hGab hGbc).union
    have hvU := (Graph.Compatible.of_le_le hGab hGbc).vertexSet_union
    have hw₁U : w₁ ∈ V(U) := by rw [hvU]; exact Or.inl hw₁_ab
    have hw₂U : w₂ ∈ V(U) := by rw [hvU]; exact Or.inl hw₂_ab
    have hw₃U : w₃ ∈ V(U) := by rw [hvU]; exact Or.inr hw₃_bc
    have hv₀U : v₀ ∉ V(U) := by rw [hvU]; simp [hv₀_ab, hv₀_bc]
    exact not_homBalanced_attachStar3_of_count_two hM hv₀ hf12 hf23 hf13 hfl₁ hfl₂ hfl₃
      (Graph.IsSubgraph.union_le hGab hGbc) hv₀U hw₁U hw₂U hw₃U hcU ηU hηU
      ((hleft _ hw₁_ab).trans hη₁_ab) ((hleft _ hw₂_ab).trans hη₂_ab)
      ((hright _ hw₃_bc).trans hη₃_bc)
  by_cases hP₁₂ : P L₁₂
  · by_cases hP₂₃ : P L₂₃
    · exact Or.inl ⟨hP₁₂, hP₂₃⟩
    · refine Or.inr (Or.inr ⟨?_, hP₁₂⟩)
      by_contra hnotP₃₁
      obtain ⟨G₂₃, hB₂₃⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₂ e₃
        hl₂.inc_left hne23 hv₂ hv₃).mp hP₂₃
      obtain ⟨G₃₁, hB₃₁⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₃ e₁
        hl₃.inc_left hne31 hv₃ hv₁).mp hnotP₃₁
      exact hpair h23v h13v.symm h12v.symm hl₂ hl₃ hl₁ hB₂₃ hB₃₁
  · obtain ⟨G₁₂, hB₁₂⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₁ e₂
      hl₁.inc_left hne12 hv₁ hv₂).mp hP₁₂
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · by_contra hnotP₂₃
      obtain ⟨G₂₃, hB₂₃⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₂ e₃
        hl₂.inc_left hne23 hv₂ hv₃).mp hnotP₂₃
      exact hpair h12v h23v h13v hl₁ hl₂ hl₃ hB₁₂ hB₂₃
    · by_contra hnotP₃₁
      obtain ⟨G₃₁, hB₃₁⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₃ e₁
        hl₃.inc_left hne31 hv₃ hv₁).mp hnotP₃₁
      exact hpair h13v.symm h12v h23v.symm hl₃ hl₁ hl₂ hB₃₁ hB₁₂

private lemma false_of_one_lt_inter_balanced_blockers {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hne13 : v₁ ≠ v₃)
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁.1 ≠ e₂.1) (he23 : e₂.1 ≠ e₃.1) (he13 : e₁.1 ≠ e₃.1)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    {G₁₂ G₂₃ G₃₁ : Graph α β}
    (hB₁₂ : IsBalancedBlocker M v₀ e₁ e₂ v₁ v₂ G₁₂)
    (hB₂₃ : IsBalancedBlocker M v₀ e₂ e₃ v₂ v₃ G₂₃)
    (hB₃₁ : IsBalancedBlocker M v₀ e₃ e₁ v₃ v₁ G₃₁)
    (hgt1 : 1 < (V(G₁₂) ∩ V(G₂₃)).ncard) : False := by
  have hB₁₂' := hB₁₂; have hB₂₃' := hB₂₃; have hB₃₁' := hB₃₁
  rw [isBalancedBlocker_def] at hB₁₂' hB₂₃' hB₃₁'
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, ht₁₂, _, hv₀₁₂, _⟩ := hB₁₂'
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃'
  obtain ⟨hG₃₁, hv₃_31, hv₁_31, ht₃₁, _, hv₀₃₁, _⟩ := hB₃₁'
  rcases tight_two_three_pair_trichotomy hM.1 he12 he23 he13 hl₁ hl₂ hl₃
    hG₁₂ ht₁₂ hv₁_12 hv₂_12 hv₀₁₂ hG₂₃ ht₂₃ hv₂_23 hv₃_23 hv₀₂₃ with
    ⟨_, _, _, ht_inf⟩ | ⟨_, hcU₁₂, hc_inf⟩ | ⟨h1, _, _⟩
  · exact false_of_connected_inter_balanced_blockers hM hv₀ he12 he23 he13 hl₁ hl₂ hl₃
      hB₁₂ hB₂₃ hgt1 ht_inf.connected_two_three
  · rcases Graph.connected_or_two_isolated_of_isKLSparse_two_three
      (ht₁₂.isKLSparse.mono_le inf_le_left) hc_inf with hconn | ⟨_, hE12_23⟩
    · exact false_of_connected_inter_balanced_blockers hM hv₀ he12 he23 he13 hl₁ hl₂ hl₃
        hB₁₂ hB₂₃ hgt1 hconn
    · rcases E(G₂₃ ⊓ G₃₁).eq_empty_or_nonempty with hE23_31 | hEne23
      · rcases E(G₃₁ ⊓ G₁₂).eq_empty_or_nonempty with hE31_12 | hEne31
        · let Gstar := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
          have hGstar : Gstar ≤ M.graph := Graph.IsSubgraph.union_le hG₁₂ hG₂₃
          have hvGstar := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).vertexSet_union
          have hv₁_star : v₁ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inl hv₁_12
          have hv₂_star : v₂ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inl hv₂_12
          have hv₃_star : v₃ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inr hv₃_23
          have hv₀_star : v₀ ∉ V(Gstar) := by rw [hvGstar]; simp [hv₀₁₂, hv₀₂₃]
          have hsub : ({v₁, v₃} : Set α) ⊆ V(Gstar) ∩ V(G₃₁) :=
            pair_subset ⟨hv₁_star, hv₁_31⟩ ⟨hv₃_star, hv₃_31⟩
          have hV2 : 2 ≤ (V(Gstar) ∩ V(G₃₁)).ncard := by
            simpa [ncard_pair hne13] using ncard_le_ncard hsub
              ((hM.1.isKLSparse.finite_vertexSet.subset hGstar.vertexSet_mono).inter_of_left _)
          obtain ⟨_, hc_star_inf, _⟩ := count_two_two_and_tight_two_three_pair_of_mem_union
            hM.1 he12 he23 he13 hl₁ hl₂ hl₃ hGstar hcU₁₂ hv₀_star hG₃₁ ht₃₁ hv₀₃₁
            (by omega) (Or.inl hv₁_star) (Or.inl hv₂_star) (Or.inl hv₃_star)
          have hE12_31 : E(G₁₂ ⊓ G₃₁) = ∅ := by
            rw [(Graph.Compatible.of_le_le hG₁₂ hG₃₁).edgeSet_inf, inter_comm,
              ← (Graph.Compatible.of_le_le hG₃₁ hG₁₂).edgeSet_inf, hE31_12]
          have hE_star_inf : E(Gstar ⊓ G₃₁) = ∅ := by
            rw [(Graph.Compatible.of_le_le hGstar hG₃₁).edgeSet_inf,
              (Graph.Compatible.of_le_le hG₁₂ hG₂₃).edgeSet_union, union_inter_distrib_right,
              ← (Graph.Compatible.of_le_le hG₁₂ hG₃₁).edgeSet_inf,
              ← (Graph.Compatible.of_le_le hG₂₃ hG₃₁).edgeSet_inf, hE12_31, hE23_31, union_empty]
          rw [hE_star_inf, ncard_empty, Graph.vertexSet_inf] at hc_star_inf
          omega
        · exact false_of_edge_inter_nonempty_balanced_blockers hM hv₀ he13.symm he12 he23.symm
            hl₃ hl₁ hl₂ hB₃₁ hB₁₂ hEne31
      · exact false_of_edge_inter_nonempty_balanced_blockers hM hv₀ he23 he13.symm he12.symm
          hl₂ hl₃ hl₁ hB₂₃ hB₃₁ hEne23
  · omega

/-- If all three candidate $1$-reductions at `v₀` are `(2, 1)`-tight, at least one satisfies
balanced `(2, 3)`-sparsity. -/
theorem exists_balanced_sparse_of_all_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    (hne12 : v₁ ≠ v₂) (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃) :
    let L₁₂ := candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂
    let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
    let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
    let Q (L : Graph.LabelledGraph α β Γ) : Prop :=
      ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
        (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
    Q L₁₂ ∨ Q L₂₃ ∨ Q L₃₁ := by
  intro L₁₂ L₂₃ L₃₁ Q
  by_contra hnone
  push Not at hnone
  obtain ⟨hnot₁₂, hnot₂₃, hnot₃₁⟩ := hnone
  obtain ⟨G₁₂, hB₁₂⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₁ e₂
    hl₁.inc_left hne12 hv₁ hv₂).mp hnot₁₂
  obtain ⟨G₂₃, hB₂₃⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₂ e₃
    hl₂.inc_left hne23 hv₂ hv₃).mp hnot₂₃
  obtain ⟨G₃₁, hB₃₁⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₃ e₁
    hl₃.inc_left hne31 hv₃ hv₁).mp hnot₃₁
  have h12v : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he12
  have h23v : e₂.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he23
  have h13v : e₁.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he13
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, η₁₂, hη₁₂, hη₁_12, hη₂_12⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₂
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, η₂₃, hη₂₃, hη₂_23, hη₃_23⟩ :=
    exists_potential_of_isBalancedBlocker hB₂₃
  obtain ⟨hG₃₁, hv₃_31, hv₁_31, η₃₁, hη₃₁, hη₃_31, hη₁_31⟩ :=
    exists_potential_of_isBalancedBlocker hB₃₁
  have hB₁₂' := hB₁₂; have hB₂₃' := hB₂₃; have hB₃₁' := hB₃₁
  rw [isBalancedBlocker_def] at hB₁₂' hB₂₃' hB₃₁'
  obtain ⟨_, _, _, ht₁₂, _, hv₀₁₂, _⟩ := hB₁₂'
  obtain ⟨_, _, _, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃'
  obtain ⟨_, _, _, ht₃₁, _, hv₀₃₁, _⟩ := hB₃₁'
  have hVfinM := hM.1.isKLSparse.finite_vertexSet
  have hEfinM := hM.1.isKLSparse.finite_edgeSet
  have hpos12 : 1 ≤ (V(G₁₂) ∩ V(G₂₃)).ncard :=
    (ncard_pos ((hVfinM.subset hG₁₂.vertexSet_mono).inter_of_left _)).mpr ⟨v₂, hv₂_12, hv₂_23⟩
  have hpos23 : 1 ≤ (V(G₂₃) ∩ V(G₃₁)).ncard :=
    (ncard_pos ((hVfinM.subset hG₂₃.vertexSet_mono).inter_of_left _)).mpr ⟨v₃, hv₃_23, hv₃_31⟩
  have hpos31 : 1 ≤ (V(G₃₁) ∩ V(G₁₂)).ncard :=
    (ncard_pos ((hVfinM.subset hG₃₁.vertexSet_mono).inter_of_left _)).mpr ⟨v₁, hv₁_31, hv₁_12⟩
  rcases eq_or_lt_of_le hpos12 with hi12 | hgt12
  · rcases eq_or_lt_of_le hpos23 with hi23 | hgt23
    · rcases eq_or_lt_of_le hpos31 with hi31 | hgt31
      · obtain ⟨hv₁U, hv₂U, hv₃U, ηU, hv₀U, hcU, hηU, hη₁U, hη₂U, hη₃U⟩ :=
          glue_three_potentials_of_singleton_inter M (MonoidHom.id Γ) hVfinM hEfinM hne31.symm
            hG₁₂ hG₂₃ hG₃₁ hv₀₁₂ hv₀₂₃ hv₀₃₁ hv₁_12 hv₂_12 hv₂_23 hv₃_23 hv₃_31 hv₁_31
            ht₁₂ ht₂₃ ht₃₁.ncard_edgeSet_add_eq hi12.symm hi23.symm hi31.symm
            η₁₂ η₂₃ η₃₁ hη₁₂ hη₂₃ hη₃₁ hη₁_12 hη₂_12 hη₂_23 hη₃_23 hη₃_31 hη₁_31
        exact not_balanced_attachStar3_of_count_le_three hM hv₀ h12v h23v h13v hl₁ hl₂ hl₃
          (Graph.IsSubgraph.union_le (Graph.IsSubgraph.union_le hG₁₂ hG₂₃) hG₃₁)
          hv₀U hv₁U hv₂U hv₃U (by omega) ηU hηU hη₁U hη₂U hη₃U
      · exact false_of_one_lt_inter_balanced_blockers hM hv₀ hne23.symm
          h13v.symm h12v h23v.symm hl₃ hl₁ hl₂ hB₃₁ hB₁₂ hB₂₃ hgt31
    · exact false_of_one_lt_inter_balanced_blockers hM hv₀ hne12.symm
        h23v h13v.symm h12v.symm hl₂ hl₃ hl₁ hB₂₃ hB₃₁ hB₁₂ hgt23
  · exact false_of_one_lt_inter_balanced_blockers hM hv₀ hne31.symm
      h12v h23v h13v hl₁ hl₂ hl₃ hB₁₂ hB₂₃ hB₃₁ hgt12

/-- If all three candidate $1$-reductions at `v₀` are `(2, 1)`-tight and two of them fail balanced
`(2, 3)`-sparsity, then the third candidate $1$-reduction is `χ`-split-tight. -/
theorem isSplitTight_third_of_all_isKLTight_of_two_not_balanced_sparse {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph))
    (hne12 : v₁ ≠ v₂) (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (ht₃₁_21 : (candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁).graph.IsKLTight 2 1)
    (hnotB₁₂ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph),
      ((candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3)
    (hnotB₂₃ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃).graph),
      ((candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3) :
    (candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁).IsSplitTight χ := by
  let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
  have hB₃₁_ok : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₃₁.graph),
      (L₃₁.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3 := by
    rcases exists_balanced_sparse_of_all_isKLTight hM hv₀ hne12 hne23 hne31 hv₁ hv₂ hv₃
      he12 he23 he13 hl₁ hl₂ hl₃ with hB₁₂_ok | hB₂₃_ok | hB₃₁_ok
    · exact False.elim (hnotB₁₂ hB₁₂_ok)
    · exact False.elim (hnotB₂₃ hB₂₃_ok)
    · exact hB₃₁_ok
  rw [Graph.LabelledGraph.isSplitTight_iff]
  refine ⟨ht₃₁_21, ?_, hB₃₁_ok⟩
  by_contra hnotP₃₁
  obtain ⟨G₁₂, hB₁₂⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₁ e₂
    hl₁.inc_left hne12 hv₁ hv₂).mp hnotB₁₂
  obtain ⟨G₂₃, hB₂₃⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₂ e₃
    hl₂.inc_left hne23 hv₂ hv₃).mp hnotB₂₃
  obtain ⟨G₃₁, hB₃₁⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₃ e₁
    hl₃.inc_left hne31 hv₃ hv₁).mp hnotP₃₁
  have h12v : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he12
  have h23v : e₂.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he23
  have h13v : e₁.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he13
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, η₁₂_Γ, hη₁₂_Γ, hη₁_12_Γ, hη₂_12_Γ⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₂
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, η₂₃_Γ, hη₂₃_Γ, hη₂_23_Γ, hη₃_23_Γ⟩ :=
    exists_potential_of_isBalancedBlocker hB₂₃
  obtain ⟨hG₃₁, hv₃_31, hv₁_31, η₃₁, hη₃₁, hη₃_31, hη₁_31⟩ :=
    exists_potential_of_isHomBalancedBlocker hB₃₁
  have hB₁₂' := hB₁₂; have hB₂₃' := hB₂₃; have hB₃₁' := hB₃₁
  rw [isBalancedBlocker_def] at hB₁₂' hB₂₃'
  rw [isHomBalancedBlocker_def] at hB₃₁'
  obtain ⟨_, _, _, ht₁₂, _, hv₀₁₂, _⟩ := hB₁₂'
  obtain ⟨_, _, _, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃'
  obtain ⟨_, _, _, ht₃₁, _, hv₀₃₁, _⟩ := hB₃₁'
  let η₁₂ : V(G₁₂) → ℤˣ := fun x ↦ χ (η₁₂_Γ x)
  let η₂₃ : V(G₂₃) → ℤˣ := fun x ↦ χ (η₂₃_Γ x)
  have hη₁₂ : ∀ d : E(G₁₂), χ ((M.restrictSubgraph hG₁₂).gain d) =
      η₁₂ ((M.restrictSubgraph hG₁₂).orient.tail d) *
        (η₁₂ ((M.restrictSubgraph hG₁₂).orient.head d))⁻¹ := fun d ↦ by
    rw [hη₁₂_Γ d, map_mul, map_inv]
  have hη₂₃ : ∀ d : E(G₂₃), χ ((M.restrictSubgraph hG₂₃).gain d) =
      η₂₃ ((M.restrictSubgraph hG₂₃).orient.tail d) *
        (η₂₃ ((M.restrictSubgraph hG₂₃).orient.head d))⁻¹ := fun d ↦ by
    rw [hη₂₃_Γ d, map_mul, map_inv]
  have hη₁_12 : η₁₂ ⟨v₁, hv₁_12⟩ = (χ (M.outwardGain v₀ e₁))⁻¹ := by
    change χ (η₁₂_Γ ⟨v₁, hv₁_12⟩) = _; rw [hη₁_12_Γ, map_inv]
  have hη₂_12 : η₁₂ ⟨v₂, hv₂_12⟩ = (χ (M.outwardGain v₀ e₂))⁻¹ := by
    change χ (η₁₂_Γ ⟨v₂, hv₂_12⟩) = _; rw [hη₂_12_Γ, map_inv]
  have hη₂_23 : η₂₃ ⟨v₂, hv₂_23⟩ = (χ (M.outwardGain v₀ e₂))⁻¹ := by
    change χ (η₂₃_Γ ⟨v₂, hv₂_23⟩) = _; rw [hη₂_23_Γ, map_inv]
  have hη₃_23 : η₂₃ ⟨v₃, hv₃_23⟩ = (χ (M.outwardGain v₀ e₃))⁻¹ := by
    change χ (η₂₃_Γ ⟨v₃, hv₃_23⟩) = _; rw [hη₃_23_Γ, map_inv]
  have hVfinM := hM.1.isKLSparse.finite_vertexSet
  have hEfinM := hM.1.isKLSparse.finite_edgeSet
  have hpos31_12 : 1 ≤ (V(G₃₁) ∩ V(G₁₂)).ncard :=
    (ncard_pos ((hVfinM.subset hG₃₁.vertexSet_mono).inter_of_left _)).mpr ⟨v₁, hv₁_31, hv₁_12⟩
  have hpos31_23 : 1 ≤ (V(G₃₁) ∩ V(G₂₃)).ncard :=
    (ncard_pos ((hVfinM.subset hG₃₁.vertexSet_mono).inter_of_left _)).mpr ⟨v₃, hv₃_31, hv₃_23⟩
  rcases eq_or_lt_of_le hpos31_12 with hi31_12 | hgt31_12
  · rcases eq_or_lt_of_le hpos31_23 with hi31_23 | hgt31_23
    · have hpos12_23 : 1 ≤ (V(G₁₂) ∩ V(G₂₃)).ncard :=
        (ncard_pos ((hVfinM.subset hG₁₂.vertexSet_mono).inter_of_left _)).mpr ⟨v₂, hv₂_12, hv₂_23⟩
      rcases eq_or_lt_of_le hpos12_23 with hi12_23 | hgt12_23
      · have hi23_31 : (V(G₂₃) ∩ V(G₃₁)).ncard = 1 := by rw [inter_comm]; exact hi31_23.symm
        obtain ⟨hv₁U, hv₂U, hv₃U, ηU, hv₀U, hcU, hηU, hη₁U, hη₂U, hη₃U⟩ :=
          glue_three_potentials_of_singleton_inter M χ hVfinM hEfinM hne31.symm
            hG₁₂ hG₂₃ hG₃₁ hv₀₁₂ hv₀₂₃ hv₀₃₁ hv₁_12 hv₂_12 hv₂_23 hv₃_23 hv₃_31 hv₁_31
            ht₁₂ ht₂₃ ht₃₁.ncard_edgeSet_add_eq hi12_23.symm hi23_31 hi31_12.symm
            η₁₂ η₂₃ η₃₁ hη₁₂ hη₂₃ hη₃₁ hη₁_12 hη₂_12 hη₂_23 hη₃_23 hη₃_31 hη₁_31
        exact not_homBalanced_attachStar3_of_count_two hM hv₀ h12v h23v h13v hl₁ hl₂ hl₃
          (Graph.IsSubgraph.union_le (Graph.IsSubgraph.union_le hG₁₂ hG₂₃) hG₃₁)
          hv₀U hv₁U hv₂U hv₃U hcU ηU hηU hη₁U hη₂U hη₃U
      · rcases tight_two_three_pair_trichotomy hM.1 h12v h23v h13v hl₁ hl₂ hl₃
          hG₁₂ ht₁₂ hv₁_12 hv₂_12 hv₀₁₂ hG₂₃ ht₂₃ hv₂_23 hv₃_23 hv₀₂₃ with
          ⟨_, _, _, ht_inf⟩ | ⟨_, hcGstar, _⟩ | ⟨h1, _, _⟩
        · exact false_of_connected_inter_balanced_blockers hM hv₀ h12v h23v h13v hl₁ hl₂ hl₃
            hB₁₂ hB₂₃ hgt12_23 ht_inf.connected_two_three
        · let Gstar := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
          have hGstar : Gstar ≤ M.graph := Graph.IsSubgraph.union_le hG₁₂ hG₂₃
          have hvGstar := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).vertexSet_union
          have hv₁_star : v₁ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inl hv₁_12
          have hv₂_star : v₂ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inl hv₂_12
          have hv₃_star : v₃ ∈ V(Gstar) := by rw [hvGstar]; exact Or.inr hv₃_23
          have hv₀_star : v₀ ∉ V(Gstar) := by rw [hvGstar]; simp [hv₀₁₂, hv₀₂₃]
          obtain ⟨_, hc_inf, _⟩ := count_two_two_and_tight_two_two_pair_of_mem_union
            hM.1 h12v h23v h13v hl₁ hl₂ hl₃ hGstar hcGstar hv₀_star hG₃₁ ht₃₁ hv₀₃₁
            ⟨v₁, hv₁_star, hv₁_31⟩ (Or.inl hv₁_star) (Or.inl hv₂_star) (Or.inl hv₃_star)
          have hE12_31 : E(G₁₂ ⊓ G₃₁) = ∅ :=
            (ht₁₂.isKLSparse.mono_le inf_le_left).edgeSet_eq_empty_of_ncard_vertexSet_eq_one
              (by omega) (by rw [Graph.vertexSet_inf, inter_comm, ← hi31_12])
          have hE23_31 : E(G₂₃ ⊓ G₃₁) = ∅ :=
            (ht₂₃.isKLSparse.mono_le inf_le_left).edgeSet_eq_empty_of_ncard_vertexSet_eq_one
              (by omega) (by rw [Graph.vertexSet_inf, inter_comm, ← hi31_23])
          have hE_star_inf : E(Gstar ⊓ G₃₁) = ∅ := by
            rw [(Graph.Compatible.of_le_le hGstar hG₃₁).edgeSet_inf,
              (Graph.Compatible.of_le_le hG₁₂ hG₂₃).edgeSet_union, union_inter_distrib_right,
              ← (Graph.Compatible.of_le_le hG₁₂ hG₃₁).edgeSet_inf,
              ← (Graph.Compatible.of_le_le hG₂₃ hG₃₁).edgeSet_inf, hE12_31, hE23_31, union_empty]
          have hsub : ({v₁, v₃} : Set α) ⊆ V(Gstar ⊓ G₃₁) := by
            rw [Graph.vertexSet_inf]
            exact pair_subset ⟨hv₁_star, hv₁_31⟩ ⟨hv₃_star, hv₃_31⟩
          have hV2 : 2 ≤ V(Gstar ⊓ G₃₁).ncard := by
            simpa [ncard_pair hne31.symm] using
              ncard_le_ncard hsub (hVfinM.subset (inf_le_right.trans hG₃₁).vertexSet_mono)
          rw [hE_star_inf, ncard_empty] at hc_inf
          omega
        · omega
    · obtain ⟨hcU, _, ht_inf⟩ := count_two_two_and_tight_two_three_pair_of_mem_union
        hM.1 h12v h23v h13v hl₁ hl₂ hl₃ hG₃₁ ht₃₁.ncard_edgeSet_add_eq hv₀₃₁ hG₂₃ ht₂₃ hv₀₂₃
        hgt31_23 (Or.inl hv₁_31) (Or.inr hv₂_23) (Or.inl hv₃_31)
      have hagree := potentials_agree_of_connected_inf M χ hG₃₁ hG₂₃ η₃₁ η₂₃ hη₃₁ hη₂₃
        ht_inf.connected_two_three hv₃_31 hv₃_23 (hη₃_31.trans hη₃_23.symm)
      obtain ⟨ηU, hηU, hleft, hright⟩ :=
        glue_potentials_union M χ hG₃₁ hG₂₃ η₃₁ η₂₃ hη₃₁ hη₂₃ hagree
      let U := (Graph.Compatible.of_le_le hG₃₁ hG₂₃).union
      have hvU := (Graph.Compatible.of_le_le hG₃₁ hG₂₃).vertexSet_union
      have hv₁U : v₁ ∈ V(U) := by rw [hvU]; exact Or.inl hv₁_31
      have hv₂U : v₂ ∈ V(U) := by rw [hvU]; exact Or.inr hv₂_23
      have hv₃U : v₃ ∈ V(U) := by rw [hvU]; exact Or.inl hv₃_31
      have hv₀U : v₀ ∉ V(U) := by rw [hvU]; simp [hv₀₃₁, hv₀₂₃]
      exact not_homBalanced_attachStar3_of_count_two hM hv₀ h12v h23v h13v hl₁ hl₂ hl₃
        (Graph.IsSubgraph.union_le hG₃₁ hG₂₃) hv₀U hv₁U hv₂U hv₃U hcU ηU hηU
        ((hleft _ hv₁_31).trans hη₁_31) ((hright _ hv₂_23).trans hη₂_23)
        ((hleft _ hv₃_31).trans hη₃_31)
  · obtain ⟨hcU, _, ht_inf⟩ := count_two_two_and_tight_two_three_pair_of_mem_union
      hM.1 h12v h23v h13v hl₁ hl₂ hl₃ hG₃₁ ht₃₁.ncard_edgeSet_add_eq hv₀₃₁ hG₁₂ ht₁₂ hv₀₁₂
      hgt31_12 (Or.inl hv₁_31) (Or.inr hv₂_12) (Or.inl hv₃_31)
    have hagree := potentials_agree_of_connected_inf M χ hG₃₁ hG₁₂ η₃₁ η₁₂ hη₃₁ hη₁₂
      ht_inf.connected_two_three hv₁_31 hv₁_12 (hη₁_31.trans hη₁_12.symm)
    obtain ⟨ηU, hηU, hleft, hright⟩ :=
      glue_potentials_union M χ hG₃₁ hG₁₂ η₃₁ η₁₂ hη₃₁ hη₁₂ hagree
    let U := (Graph.Compatible.of_le_le hG₃₁ hG₁₂).union
    have hvU := (Graph.Compatible.of_le_le hG₃₁ hG₁₂).vertexSet_union
    have hv₁U : v₁ ∈ V(U) := by rw [hvU]; exact Or.inl hv₁_31
    have hv₂U : v₂ ∈ V(U) := by rw [hvU]; exact Or.inr hv₂_12
    have hv₃U : v₃ ∈ V(U) := by rw [hvU]; exact Or.inl hv₃_31
    have hv₀U : v₀ ∉ V(U) := by rw [hvU]; simp [hv₀₃₁, hv₀₁₂]
    exact not_homBalanced_attachStar3_of_count_two hM hv₀ h12v h23v h13v hl₁ hl₂ hl₃
      (Graph.IsSubgraph.union_le hG₃₁ hG₁₂) hv₀U hv₁U hv₂U hv₃U hcU ηU hηU
      ((hleft _ hv₁_31).trans hη₁_31) ((hright _ hv₂_12).trans hη₂_12)
      ((hleft _ hv₃_31).trans hη₃_31)

/-- If `L₁₂` fails `(2, 1)`-tightness, then both `L₂₃` and `L₃₁` satisfy `χ`-balanced
`(2, 2)`-sparsity. -/
theorem homBalanced_sparse_other_two_of_not_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (hnot₁₂ : ¬ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph.IsKLTight 2 1) :
    let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
    let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₂₃.graph),
      (L₂₃.restrictSubgraph hHL).IsHomBalanced χ → H.IsKLSparse 2 2) ∧
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₃₁.graph),
      (L₃₁.restrictSubgraph hHL).IsHomBalanced χ → H.IsKLSparse 2 2) := by
  intro L₂₃ L₃₁
  obtain ⟨G₁₂, hB₁₂⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₁ e₂
    hl₁.inc_left hv₁ hv₂).mp hnot₁₂
  rw [isTight21Blocker_iff] at hB₁₂
  obtain ⟨hG₁₂, htG₁₂, hv₁G, hv₂G, hv₀G₁₂⟩ := hB₁₂
  have hboth := not_isKLTight_two_one_and_two_two_of_three_neighbours hM.1
    (Subtype.coe_ne_coe.mpr he12) (Subtype.coe_ne_coe.mpr he23) (Subtype.coe_ne_coe.mpr he13)
    hl₁ hl₂ hl₃ (le_deleteVerts_singleton_of_notMem hG₁₂ hv₀G₁₂) htG₁₂ hv₁G hv₂G
  refine ⟨?_, ?_⟩
  · by_contra hnotP₂₃
    obtain ⟨G₂₃, hB₂₃⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₂ e₃
      hl₂.inc_left hne23 hv₂ hv₃).mp hnotP₂₃
    rw [isHomBalancedBlocker_def] at hB₂₃
    obtain ⟨hG₂₃, hv₂G', hv₃G', htG₂₃, _, hv₀G₂₃, _⟩ := hB₂₃
    exact hboth.2 ⟨G₂₃, le_deleteVerts_singleton_of_notMem hG₂₃ hv₀G₂₃, htG₂₃, hv₂G', hv₃G'⟩
  · by_contra hnotP₃₁
    obtain ⟨G₃₁, hB₃₁⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM e₃ e₁
      hl₃.inc_left hne31 hv₃ hv₁).mp hnotP₃₁
    rw [isHomBalancedBlocker_def] at hB₃₁
    obtain ⟨hG₃₁, hv₃G', hv₁G', htG₃₁, _, hv₀G₃₁, _⟩ := hB₃₁
    exact hboth.1 ⟨G₃₁, le_deleteVerts_singleton_of_notMem hG₃₁ hv₀G₃₁, htG₃₁, hv₁G', hv₃G'⟩

/-- If `L₁₂` fails `(2, 1)`-tightness, then at least one of `L₂₃` or `L₃₁` satisfies balanced
`(2, 3)`-sparsity. -/
theorem balanced_sparse_or_of_not_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hne12 : v₁ ≠ v₂) (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (hnot₁₂ : ¬ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph.IsKLTight 2 1) :
    let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
    let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₂₃.graph),
      (L₂₃.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) ∨
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₃₁.graph),
      (L₃₁.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) := by
  intro L₂₃ L₃₁
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨hnotB₂₃, hnotB₃₁⟩ := hnone
  obtain ⟨G₁₂, hB₁₂⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop e₁ e₂
    hl₁.inc_left hv₁ hv₂).mp hnot₁₂
  rw [isTight21Blocker_iff] at hB₁₂
  obtain ⟨hG₁₂, ht₁₂, hv₁_12, hv₂_12, hv₀₁₂⟩ := hB₁₂
  obtain ⟨G₂₃, hB₂₃⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₂ e₃
    hl₂.inc_left hne23 hv₂ hv₃).mp hnotB₂₃
  obtain ⟨G₃₁, hB₃₁⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM e₃ e₁
    hl₃.inc_left hne31 hv₃ hv₁).mp hnotB₃₁
  have hB₂₃' := hB₂₃; have hB₃₁' := hB₃₁
  rw [isBalancedBlocker_def] at hB₂₃' hB₃₁'
  obtain ⟨hG₂₃, hv₂_23, hv₃_23, ht₂₃, _, hv₀₂₃, _⟩ := hB₂₃'
  obtain ⟨hG₃₁, hv₃_31, hv₁_31, ht₃₁, _, hv₀₃₁, _⟩ := hB₃₁'
  have h12v : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he12
  have h23v : e₂.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he23
  have h13v : e₁.1 ≠ e₃.1 := Subtype.coe_ne_coe.mpr he13
  rcases tight_two_three_pair_trichotomy hM.1 h23v h13v.symm h12v.symm hl₂ hl₃ hl₁
    hG₂₃ ht₂₃ hv₂_23 hv₃_23 hv₀₂₃ hG₃₁ ht₃₁ hv₃_31 hv₁_31 hv₀₃₁ with
    ⟨hgt1, _, _, ht_inf⟩ | ⟨hgt1, hcGstar, hc_inf⟩ | ⟨hi23_31, hcGstar, _⟩
  · exact false_of_connected_inter_balanced_blockers hM hv₀ h23v h13v.symm h12v.symm
      hl₂ hl₃ hl₁ hB₂₃ hB₃₁ hgt1 ht_inf.connected_two_three
  · rcases Graph.connected_or_two_isolated_of_isKLSparse_two_three
      (ht₂₃.isKLSparse.mono_le inf_le_left) hc_inf with hconn | ⟨hV2, hE0⟩
    · exact false_of_connected_inter_balanced_blockers hM hv₀ h23v h13v.symm h12v.symm
        hl₂ hl₃ hl₁ hB₂₃ hB₃₁ hgt1 hconn
    · let compat := Graph.Compatible.of_le_le hG₂₃ hG₃₁
      have hVinter2 : (V(G₂₃) ∩ V(G₃₁)).ncard = 2 := by rw [← Graph.vertexSet_inf, hV2]
      have hsp_star : compat.union.IsKLSparse 2 2 :=
        isKLSparse_two_two_union_of_inter_eq_two compat ht₂₃.isKLSparse ht₃₁.isKLSparse
          hVinter2 hE0
      have ht_star : compat.union.IsKLTight 2 2 := Graph.isKLTight_iff.mpr ⟨hsp_star, hcGstar⟩
      have hv_star := compat.vertexSet_union
      have hv₀_star : v₀ ∉ V(compat.union) := by rw [hv_star]; simp [hv₀₂₃, hv₀₃₁]
      exact (not_isKLTight_two_one_and_two_two_of_three_neighbours hM.1 h12v h23v h13v
        hl₁ hl₂ hl₃ (le_deleteVerts_singleton_of_notMem hG₁₂ hv₀₁₂) ht₁₂ hv₁_12 hv₂_12).2
        ⟨compat.union, le_deleteVerts_singleton_of_notMem (Graph.IsSubgraph.union_le hG₂₃ hG₃₁)
          hv₀_star, ht_star, hv_star ▸ Or.inl hv₂_23, hv_star ▸ Or.inl hv₃_23⟩
  · let compat := Graph.Compatible.of_le_le hG₂₃ hG₃₁
    let Gstar := compat.union
    have hGstar : Gstar ≤ M.graph := Graph.IsSubgraph.union_le hG₂₃ hG₃₁
    have hsp_star : Gstar.IsKLSparse 2 3 :=
      isKLSparse_two_three_union_of_inter_eq_one compat ht₂₃.isKLSparse ht₃₁.isKLSparse hi23_31
    have hVfinM := hM.1.isKLSparse.finite_vertexSet
    have hEfinM := hM.1.isKLSparse.finite_edgeSet
    have hcnt := ncard_edgeSet_union_add_inter_of_two_mul_sub hG₁₂ hGstar
      (hVfinM.subset hG₁₂.vertexSet_mono) (hVfinM.subset hGstar.vertexSet_mono)
      (hEfinM.subset hG₁₂.edgeSet_mono) (hEfinM.subset hGstar.edgeSet_mono)
      ht₁₂.ncard_edgeSet_add_eq hcGstar
    let U := (Graph.Compatible.of_le_le hG₁₂ hGstar).union
    change E(U).ncard + E(G₁₂ ⊓ Gstar).ncard + 1 + 4 =
      2 * V(U).ncard + 2 * V(G₁₂ ⊓ Gstar).ncard at hcnt
    have hv_star := compat.vertexSet_union
    have hv₁_star : v₁ ∈ V(Gstar) := by rw [hv_star]; exact Or.inr hv₁_31
    have hv₂_star : v₂ ∈ V(Gstar) := by rw [hv_star]; exact Or.inl hv₂_23
    have hv₃_star : v₃ ∈ V(Gstar) := by rw [hv_star]; exact Or.inl hv₃_23
    have hv₀_star : v₀ ∉ V(Gstar) := by rw [hv_star]; simp [hv₀₂₃, hv₀₃₁]
    have hsub : ({v₁, v₂} : Set α) ⊆ V(G₁₂ ⊓ Gstar) := by
      rw [Graph.vertexSet_inf]
      exact pair_subset ⟨hv₁_12, hv₁_star⟩ ⟨hv₂_12, hv₂_star⟩
    have hV2 : 2 ≤ V(G₁₂ ⊓ Gstar).ncard := by
      simpa [ncard_pair hne12] using
        ncard_le_ncard hsub (hVfinM.subset (inf_le_left.trans hG₁₂).vertexSet_mono)
    have hi_sp : (G₁₂ ⊓ Gstar).IsKLSparse 2 3 := hsp_star.mono_le inf_le_right
    have hi_bound : E(G₁₂ ⊓ Gstar).ncard + 3 ≤ 2 * V(G₁₂ ⊓ Gstar).ncard :=
      hi_sp.ncard_edgeSet_add_le_of_two_le (by omega) hV2
    have hvU := (Graph.Compatible.of_le_le hG₁₂ hGstar).vertexSet_union
    have hv₀U : v₀ ∉ V(U) := by rw [hvU]; simp [hv₀₁₂, hv₀_star]
    have hu_bound : E(U).ncard + 2 ≤ 2 * V(U).ncard :=
      ncard_edgeSet_add_two_le_of_three_neighbours hM.1 h12v h23v h13v hl₁ hl₂ hl₃
        (Graph.IsSubgraph.union_le hG₁₂ hGstar) hv₀U
        (hvU ▸ Or.inl hv₁_12) (hvU ▸ Or.inl hv₂_12) (hvU ▸ Or.inr hv₃_star)
    have ht_inf : (G₁₂ ⊓ Gstar).IsKLTight 2 3 := Graph.isKLTight_iff.mpr ⟨hi_sp, by omega⟩
    have hv₁_inf : v₁ ∈ V(G₁₂ ⊓ Gstar) := by rw [Graph.vertexSet_inf]; exact ⟨hv₁_12, hv₁_star⟩
    have hv₂_inf : v₂ ∈ V(G₁₂ ⊓ Gstar) := by rw [Graph.vertexSet_inf]; exact ⟨hv₂_12, hv₂_star⟩
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (ht_inf.connected_two_three.reachable hv₂_inf hv₁_inf)
    obtain ⟨z, hz_inf, hz_23, hz_31⟩ := exists_mem_inter_of_walk_le_union compat inf_le_right p
      hv₂_inf hv₂_23 hv₁_31
    obtain ⟨w, hw⟩ := ncard_eq_one.mp hi23_31
    have hv₃_eq_w : v₃ = w := mem_singleton_iff.mp (hw ▸ ⟨hv₃_23, hv₃_31⟩)
    have hz_eq_w : z = w := mem_singleton_iff.mp (hw ▸ ⟨hz_23, hz_31⟩)
    have hv₃_12 : v₃ ∈ V(G₁₂) := by
      have hz_12 : z ∈ V(G₁₂) := (inf_le_left : G₁₂ ⊓ Gstar ≤ G₁₂).vertexSet_mono hz_inf
      rwa [hv₃_eq_w, ← hz_eq_w]
    exact not_isKLTight_two_one_containing_three_neighbours hM.1 h12v h23v h13v hl₁ hl₂ hl₃
      (le_deleteVerts_singleton_of_notMem hG₁₂ hv₀₁₂) hv₁_12 hv₂_12 hv₃_12 ht₁₂

end CandidateTripleLemmas

/-! ### Main existence theorem for degree-$3$ vertices with three distinct neighbours -/

section MainProposition

private lemma exists_splitTight_candidate_of_first_not_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hne12 : v₁ ≠ v₂) (hne23 : v₂ ≠ v₃) (hne31 : v₃ ≠ v₁)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (he12 : e₁ ≠ e₂) (he23 : e₂ ≠ e₃) (he13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (hnot₁₂ : ¬ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph.IsKLTight 2 1) :
    (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃).IsSplitTight χ ∨
      (candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁).IsSplitTight χ := by
  have ht_pair : (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃).graph.IsKLTight 2 1 ∧
      (candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁).graph.IsKLTight 2 1 := by
    rcases at_least_two_isKLTight_of_degree_three_three_neighbours hM hv₀ hd hloop hv₁ hv₂ hv₃
      he12 he23 he13 hl₁ hl₂ hl₃ with ⟨h12, _⟩ | h23_31 | ⟨_, h12⟩
    · exact False.elim (hnot₁₂ h12)
    · exact h23_31
    · exact False.elim (hnot₁₂ h12)
  obtain ⟨hP₂₃, hP₃₁⟩ := homBalanced_sparse_other_two_of_not_isKLTight hM hv₀ hd hloop
    hne23 hne31 hv₁ hv₂ hv₃ he12 he23 he13 hl₁ hl₂ hl₃ hnot₁₂
  rcases balanced_sparse_or_of_not_isKLTight hM hv₀ hd hloop hne12 hne23 hne31 hv₁ hv₂ hv₃
    he12 he23 he13 hl₁ hl₂ hl₃ hnot₁₂ with hB₂₃ | hB₃₁
  · exact Or.inl ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht_pair.1, hP₂₃, hB₂₃⟩)
  · exact Or.inr ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht_pair.2, hP₃₁, hB₃₁⟩)

/-- Every loopless degree-$3$ vertex `v₀` with three distinct neighbours in a `χ`-split-tight gain
multigraph `M` admits a gained $1$-reduction preserving `χ`-split-tightness. -/
theorem exists_isGainedOneRedAt_of_degree_three_three_neighbours {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 3) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero, Graph.incidenceCount_def] at hdeg
  obtain ⟨f₁, f₂, f₃, hf12, hf13, hf23, hinc_set⟩ := ncard_eq_three.mp (hdeg.symm.trans hd)
  have hinc₁ : M.graph.Inc f₁ v₀ := by rw [← Graph.mem_incidenceSet, hinc_set]; simp
  have hinc₂ : M.graph.Inc f₂ v₀ := by rw [← Graph.mem_incidenceSet, hinc_set]; simp
  have hinc₃ : M.graph.Inc f₃ v₀ := by rw [← Graph.mem_incidenceSet, hinc_set]; simp
  let e₁ : E(M.graph) := ⟨f₁, hinc₁.edge_mem⟩
  let e₂ : E(M.graph) := ⟨f₂, hinc₂.edge_mem⟩
  let e₃ : E(M.graph) := ⟨f₃, hinc₃.edge_mem⟩
  have he12 : e₁ ≠ e₂ := Subtype.coe_ne_coe.mp hf12
  have he23 : e₂ ≠ e₃ := Subtype.coe_ne_coe.mp hf23
  have he13 : e₁ ≠ e₃ := Subtype.coe_ne_coe.mp hf13
  let v₁ : α := (M.otherEnd v₀ e₁).1
  let v₂ : α := (M.otherEnd v₀ e₂).1
  let v₃ : α := (M.otherEnd v₀ e₃).1
  have hl₁ : M.graph.IsLink e₁.1 v₀ v₁ := M.isLink_otherEnd_of_inc hinc₁
  have hl₂ : M.graph.IsLink e₂.1 v₀ v₂ := M.isLink_otherEnd_of_inc hinc₂
  have hl₃ : M.graph.IsLink e₃.1 v₀ v₃ := M.isLink_otherEnd_of_inc hinc₃
  have hnl : ∀ f : β, ¬ M.graph.IsLoopAt f v₀ := fun f hf ↦ by
    have : f ∈ M.graph.loopSet v₀ := (Graph.mem_loopSet v₀ f).mpr hf
    rw [hloop] at this; exact notMem_empty f this
  have hne₁ : v₁ ≠ v₀ := M.otherEnd_ne_of_not_isLoopAt hinc₁ (hnl e₁.1)
  have hne₂ : v₂ ≠ v₀ := M.otherEnd_ne_of_not_isLoopAt hinc₂ (hnl e₂.1)
  have hne₃ : v₃ ≠ v₀ := M.otherEnd_ne_of_not_isLoopAt hinc₃ (hnl e₃.1)
  have hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e₁).2, hne₁⟩
  have hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e₂).2, hne₂⟩
  have hv₃ : v₃ ∈ V(M.graph.deleteVerts {v₀}) := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e₃).2, hne₃⟩
  have hnbr_eq : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w} = {v₁, v₂, v₃} := by
    ext w
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, f, hfl⟩
      have hf_mem : f ∈ ({e₁.1, e₂.1, e₃.1} : Set β) := by
        rw [← hinc_set, Graph.mem_incidenceSet]; exact hfl.inc_left
      simp only [mem_insert_iff, mem_singleton_iff] at hf_mem
      rcases hf_mem with rfl | rfl | rfl
      · exact Or.inl (hl₁.isLink_iff_eq.mp hfl)
      · exact Or.inr (Or.inl (hl₂.isLink_iff_eq.mp hfl))
      · exact Or.inr (Or.inr (hl₃.isLink_iff_eq.mp hfl))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne₁, e₁.1, hl₁⟩
      · exact ⟨hne₂, e₂.1, hl₂⟩
      · exact ⟨hne₃, e₃.1, hl₃⟩
  rw [hnbr_eq] at hnbr
  have hne12 : v₁ ≠ v₂ := fun hEq ↦ by
    rw [hEq, insert_eq_of_mem (mem_insert _ _)] at hnbr
    have := ncard_insert_le v₂ ({v₃} : Set α)
    rw [ncard_singleton] at this; omega
  have hne23 : v₂ ≠ v₃ := fun hEq ↦ by
    rw [hEq, insert_eq_of_mem (mem_singleton _)] at hnbr
    have := ncard_insert_le v₁ ({v₃} : Set α)
    rw [ncard_singleton] at this; omega
  have hne31 : v₃ ≠ v₁ := fun hEq ↦ by
    have hEq' : v₁ = v₃ := hEq.symm
    rw [hEq', insert_eq_of_mem (mem_insert_of_mem _ (mem_singleton _))] at hnbr
    have := ncard_insert_le v₂ ({v₃} : Set α)
    rw [ncard_singleton] at this; omega
  let L₁₂ := candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂
  let L₂₃ := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃
  let L₃₁ := candidateOneRedLabelled M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁
  have finish : L₁₂.IsSplitTight χ ∨ L₂₃.IsSplitTight χ ∨ L₃₁.IsSplitTight χ := by
    by_cases ht₁₂ : L₁₂.graph.IsKLTight 2 1
    · by_cases ht₂₃ : L₂₃.graph.IsKLTight 2 1
      · by_cases ht₃₁ : L₃₁.graph.IsKLTight 2 1
        · have hP := at_least_two_homBalanced_sparse_of_all_isKLTight hM hv₀ hne12 hne23 hne31
            hv₁ hv₂ hv₃ he12 he23 he13 hl₁ hl₂ hl₃
          by_cases hB₁₂ : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₁₂.graph),
              (L₁₂.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
          · by_cases hB₂₃ : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₂₃.graph),
                (L₂₃.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
            · rcases hP with ⟨hP₁₂, _⟩ | ⟨hP₂₃, _⟩ | ⟨_, hP₁₂⟩
              · exact Or.inl ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₁₂, hP₁₂, hB₁₂⟩)
              · exact Or.inr (Or.inl
                  ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₂₃, hP₂₃, hB₂₃⟩))
              · exact Or.inl ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₁₂, hP₁₂, hB₁₂⟩)
            · by_cases hB₃₁ : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₃₁.graph),
                  (L₃₁.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
              · rcases hP with ⟨hP₁₂, _⟩ | ⟨_, hP₃₁⟩ | ⟨hP₃₁, _⟩
                · exact Or.inl
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₁₂, hP₁₂, hB₁₂⟩)
                · exact Or.inr (Or.inr
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₃₁, hP₃₁, hB₃₁⟩))
                · exact Or.inr (Or.inr
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₃₁, hP₃₁, hB₃₁⟩))
              · exact Or.inl (isSplitTight_third_of_all_isKLTight_of_two_not_balanced_sparse
                  hM hv₀ hne23 hne31 hne12 hv₂ hv₃ hv₁ he23 he13.symm he12.symm hl₂ hl₃ hl₁
                  ht₁₂ hB₂₃ hB₃₁)
          · by_cases hB₂₃ : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₂₃.graph),
                (L₂₃.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
            · by_cases hB₃₁ : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L₃₁.graph),
                  (L₃₁.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3
              · rcases hP with ⟨_, hP₂₃⟩ | ⟨hP₂₃, _⟩ | ⟨hP₃₁, _⟩
                · exact Or.inr (Or.inl
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₂₃, hP₂₃, hB₂₃⟩))
                · exact Or.inr (Or.inl
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₂₃, hP₂₃, hB₂₃⟩))
                · exact Or.inr (Or.inr
                    ((Graph.LabelledGraph.isSplitTight_iff χ _).mpr ⟨ht₃₁, hP₃₁, hB₃₁⟩))
              · exact Or.inr (Or.inl (isSplitTight_third_of_all_isKLTight_of_two_not_balanced_sparse
                  hM hv₀ hne31 hne12 hne23 hv₃ hv₁ hv₂ he13.symm he12 he23.symm hl₃ hl₁ hl₂
                  ht₂₃ hB₃₁ hB₁₂))
            · exact Or.inr (Or.inr (isSplitTight_third_of_all_isKLTight_of_two_not_balanced_sparse
                hM hv₀ hne12 hne23 hne31 hv₁ hv₂ hv₃ he12 he23 he13 hl₁ hl₂ hl₃
                ht₃₁ hB₁₂ hB₂₃))
        · rcases exists_splitTight_candidate_of_first_not_isKLTight hM hv₀ hd hloop
            hne31 hne12 hne23 hv₃ hv₁ hv₂ he13.symm he12 he23.symm hl₃ hl₁ hl₂ ht₃₁ with
            hL₁₂ | hL₂₃
          · exact Or.inl hL₁₂
          · exact Or.inr (Or.inl hL₂₃)
      · rcases exists_splitTight_candidate_of_first_not_isKLTight hM hv₀ hd hloop
          hne23 hne31 hne12 hv₂ hv₃ hv₁ he23 he13.symm he12.symm hl₂ hl₃ hl₁ ht₂₃ with
          hL₃₁ | hL₁₂
        · exact Or.inr (Or.inr hL₃₁)
        · exact Or.inl hL₁₂
    · exact Or.inr (exists_splitTight_candidate_of_first_not_isKLTight hM hv₀ hd hloop
        hne12 hne23 hne31 hv₁ hv₂ hv₃ he12 he23 he13 hl₁ hl₂ hl₃ ht₁₂)
  rcases finish with hL₁₂ | hL₂₃ | hL₃₁
  · exact ⟨candidateOneRed M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂ hL₁₂,
      isGainedOneRedAt_candidateOneRed hv₀ he12 he23 he13 hinc_set hv₁ hv₂ hv₃ hl₁ hl₂ hl₃ hL₁₂,
      isSplitTight_candidateOneRed M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂ hL₁₂⟩
  · have hinc_set' : M.graph.incidenceSet v₀ = {e₂.1, e₃.1, e₁.1} := by
      rw [hinc_set]; ext x; change x ∈ ({f₁, f₂, f₃} : Set β) ↔ x ∈ ({f₂, f₃, f₁} : Set β)
      simp [or_left_comm, or_comm]
    exact ⟨candidateOneRed M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃ hL₂₃,
      isGainedOneRedAt_candidateOneRed hv₀ he23 he13.symm he12.symm hinc_set'
        hv₂ hv₃ hv₁ hl₂ hl₃ hl₁ hL₂₃,
      isSplitTight_candidateOneRed M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₃ hL₂₃⟩
  · have hinc_set' : M.graph.incidenceSet v₀ = {e₃.1, e₁.1, e₂.1} := by
      rw [hinc_set]; ext x; change x ∈ ({f₁, f₂, f₃} : Set β) ↔ x ∈ ({f₃, f₁, f₂} : Set β)
      simp only [mem_insert_iff, mem_singleton_iff]; tauto
    exact ⟨candidateOneRed M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁ hL₃₁,
      isGainedOneRedAt_candidateOneRed hv₀ he13.symm he12 he23.symm hinc_set'
        hv₃ hv₁ hv₂ hl₃ hl₁ hl₂ hL₃₁,
      isSplitTight_candidateOneRed M v₀ e₃ e₁ hl₃.inc_left hv₃ hv₁ hL₃₁⟩

private lemma loopSet_eq_empty_of_degree_three_three_neighbours {α β : Type*} {G : Graph α β}
    (hEfin : E(G).Finite) {v₀ : α} (hd : G.degree v₀ = 3)
    (hnbr : {w : α | w ≠ v₀ ∧ G.Adj v₀ w}.ncard = 3) :
    G.loopSet v₀ = ∅ := by
  have hinc_fin : (G.incidenceSet v₀).Finite := hEfin.subset (G.incidenceSet_subset_edgeSet v₀)
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hw_set⟩ := ncard_eq_three.mp hnbr
  have hw₁_mem : w₁ ∈ {w : α | w ≠ v₀ ∧ G.Adj v₀ w} := by rw [hw_set]; simp
  have hw₂_mem : w₂ ∈ {w : α | w ≠ v₀ ∧ G.Adj v₀ w} := by rw [hw_set]; simp
  have hw₃_mem : w₃ ∈ {w : α | w ≠ v₀ ∧ G.Adj v₀ w} := by rw [hw_set]; simp
  obtain ⟨hw₁_ne, f₁, hfl₁⟩ := hw₁_mem
  obtain ⟨hw₂_ne, f₂, hfl₂⟩ := hw₂_mem
  obtain ⟨hw₃_ne, f₃, hfl₃⟩ := hw₃_mem
  have hf₁_nl : f₁ ∈ G.incidenceSet v₀ \ G.loopSet v₀ :=
    ⟨(Graph.mem_incidenceSet v₀ f₁).mpr hfl₁.inc_left, fun hloop ↦
      hw₁_ne (hfl₁.isLink_iff_eq.mp ((Graph.isLink_self_iff).mpr
        ((Graph.mem_loopSet v₀ f₁).mp hloop))).symm⟩
  have hf₂_nl : f₂ ∈ G.incidenceSet v₀ \ G.loopSet v₀ :=
    ⟨(Graph.mem_incidenceSet v₀ f₂).mpr hfl₂.inc_left, fun hloop ↦
      hw₂_ne (hfl₂.isLink_iff_eq.mp ((Graph.isLink_self_iff).mpr
        ((Graph.mem_loopSet v₀ f₂).mp hloop))).symm⟩
  have hf₃_nl : f₃ ∈ G.incidenceSet v₀ \ G.loopSet v₀ :=
    ⟨(Graph.mem_incidenceSet v₀ f₃).mpr hfl₃.inc_left, fun hloop ↦
      hw₃_ne (hfl₃.isLink_iff_eq.mp ((Graph.isLink_self_iff).mpr
        ((Graph.mem_loopSet v₀ f₃).mp hloop))).symm⟩
  have hf12 : f₁ ≠ f₂ := fun hEq ↦ hw12 (hfl₁.isLink_iff_eq.mp (hEq ▸ hfl₂)).symm
  have hf13 : f₁ ≠ f₃ := fun hEq ↦ hw13 (hfl₁.isLink_iff_eq.mp (hEq ▸ hfl₃)).symm
  have hf23 : f₂ ≠ f₃ := fun hEq ↦ hw23 (hfl₂.isLink_iff_eq.mp (hEq ▸ hfl₃)).symm
  have hsub : ({f₁, f₂, f₃} : Set β) ⊆ G.incidenceSet v₀ \ G.loopSet v₀ :=
    insert_subset hf₁_nl (pair_subset hf₂_nl hf₃_nl)
  have h3_card : ({f₁, f₂, f₃} : Set β).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hf12, hf13]) (toFinite _), ncard_pair hf23]
  have h3_le : 3 ≤ G.nonloopIncidenceCount v₀ := by
    rw [Graph.nonloopIncidenceCount_def, ← h3_card]
    exact ncard_le_ncard hsub (hinc_fin.sdiff)
  have hdeg := G.degree_eq_nonloopIncidenceCount_add_two_mul hinc_fin
  have hloop_card : (G.loopSet v₀).ncard = 0 := by omega
  exact (ncard_eq_zero (hinc_fin.subset (G.loopSet_subset_incidenceSet v₀))).mp hloop_card

/-- For any subgroup `H ≤ pmGroup`, every degree-$3$ vertex `v₀` with three distinct neighbours in
an `H`-tight gain multigraph `M` admits a gained $1$-reduction to an `H`-tight gain multigraph. -/
theorem exists_isGainedOneRedAt_isWallpaperTight_of_degree_three_three_neighbours {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))} (hH : H ≤ pmGroup)
    {M : Graph.GainGraph α β H} (hM : IsWallpaperTight H M)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 3) :
    ∃ M_red : Graph.GainGraph α β H, IsGainedOneRedAt M M_red v₀ ∧ IsWallpaperTight H M_red := by
  have hM' : M.IsSplitTight (subgroupReflectionSignHom hH) :=
    (isWallpaperTight_iff_isSplitTight hH M).mp hM
  have hloop := loopSet_eq_empty_of_degree_three_three_neighbours
    hM'.1.isKLSparse.finite_edgeSet hd hnbr
  obtain ⟨M_red, hred, htight⟩ :=
    exists_isGainedOneRedAt_of_degree_three_three_neighbours hM' hv₀ hd hloop hnbr
  exact ⟨M_red, hred, (isWallpaperTight_iff_isSplitTight hH M_red).mpr htight⟩

/-- Every degree-$3$ vertex `v₀` with three distinct neighbours in a
`ℤ² ⋊ C_s`-tight (`pm`-tight) gain multigraph `M` admits a gained $1$-reduction to a `pm`-tight
gain multigraph. -/
theorem exists_isGainedOneRedAt_isPmTight_of_degree_three_three_neighbours {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 3) :
    ∃ M_red : Graph.GainGraph α β pmGroup, IsGainedOneRedAt M M_red v₀ ∧ IsPmTight M_red := by
  rw [isPmTight_iff_isWallpaperTight] at hM
  obtain ⟨M_red, hred, htight⟩ :=
    exists_isGainedOneRedAt_isWallpaperTight_of_degree_three_three_neighbours le_rfl hM hv₀ hd hnbr
  exact ⟨M_red, hred, (isPmTight_iff_isWallpaperTight M_red).mpr htight⟩

end MainProposition

end Papers.arxiv_2502_14392
