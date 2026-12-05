module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2501_01294.UpperBounds

/-!
# Minimum Degree Threshold `α(5) = 13 / 4`

Formalization of Section 3.3 ("A special case") of Reiher and Schülke
(*Minimum degree in simplicial complexes*, `arXiv:2501.01294v1`), establishing the weighted edge
lower bound when `f(x) + d(x) ≥ 6` on every vertex and deducing the exact threshold
`α(5) = 13 / 4`.

## Main declarations

- `Papers.arxiv_2501_01294.half_sum_add_card_edges_gt`: for any finite simplicial complex `𝒮` and
  vertex weight function `f : α → ℕ` satisfying `f(x) + d(x) ≥ 6` for all `x ∈ V(𝒮)`, one has
  `(13 / 4) * |V(𝒮)| < (1 / 2) * ∑_{x ∈ V(𝒮)} f(x) + |𝒮|`.
- `Papers.arxiv_2501_01294.alpha_five_eq`: the exact value `α(5) = 13 / 4`.

## Source correspondence

- `main.tex`, Section 3.3 (lines 1141–1261):
  - Lemma 3.13 (lines 1152–1247):
    `Papers.arxiv_2501_01294.half_sum_add_card_edges_gt`.
  - Corollary 3.14 (lines 1249–1260):
    `Papers.arxiv_2501_01294.alpha_five_eq`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2501_01294

section AlphaFive

private lemma card_powerset_filter_mem {α : Type*} [DecidableEq α] {M : Finset α} {x : α}
    (hx : x ∈ M) :
    #(M.powerset.filter (x ∈ ·)) = 2 ^ (#M - 1) := by
  have himg : M.powerset.filter (x ∈ ·) = (M.erase x).powerset.image (insert x) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hS, hxS⟩
      exact ⟨S.erase x, Finset.erase_subset_erase x hS, Finset.insert_erase hxS⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.insert_subset hx (hT.trans (Finset.erase_subset x M)),
        Finset.mem_insert_self x T⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem hx]
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have h1 : x ∉ T₁ := fun h ↦ Finset.notMem_erase x M (hT₁ h)
    have h2 : x ∉ T₂ := fun h ↦ Finset.notMem_erase x M (hT₂ h)
    have hEr := congrArg (·.erase x) hEq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at hEr

private def eraseMaximalEdge {α : Type*} [DecidableEq α] (𝒮 : FinSimplicialComplex α)
    (M : Finset α) (h2 : 2 ≤ #M)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) :
    FinSimplicialComplex α where
  edges := 𝒮.edges.erase M
  nonempty := by
    refine ⟨∅, Finset.mem_erase.mpr ⟨?_, 𝒮.empty_mem⟩⟩
    intro hEq
    rw [← hEq, Finset.card_empty] at h2
    omega
  down_closed S S' hS hsub := by
    rw [Finset.mem_erase] at hS ⊢
    refine ⟨fun hEq ↦ ?_, 𝒮.down_closed hS.2 hsub⟩
    subst hEq
    exact hS.1 (hmax hS.2 hsub)

private lemma edges_eraseMaximalEdge {α : Type*} [DecidableEq α] (𝒮 : FinSimplicialComplex α)
    (M : Finset α) (h2 : 2 ≤ #M)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) :
    (eraseMaximalEdge 𝒮 M h2 hmax).edges = 𝒮.edges.erase M :=
  rfl

private lemma vertices_eraseMaximalEdge {α : Type*} [DecidableEq α] (𝒮 : FinSimplicialComplex α)
    (M : Finset α) (h2 : 2 ≤ #M)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) :
    (eraseMaximalEdge 𝒮 M h2 hmax).vertices = 𝒮.vertices := by
  ext x
  rw [← FinSimplicialComplex.singleton_mem_iff_mem_vertices,
    ← FinSimplicialComplex.singleton_mem_iff_mem_vertices,
    edges_eraseMaximalEdge, Finset.mem_erase]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
  intro hEq
  rw [← hEq, Finset.card_singleton] at h2
  omega

private lemma degree_eraseMaximalEdge_of_notMem {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) (M : Finset α) (h2 : 2 ≤ #M)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) {x : α} (hx : x ∉ M) :
    (eraseMaximalEdge 𝒮 M h2 hmax).degree x = 𝒮.degree x := by
  rw [FinSimplicialComplex.degree_def, FinSimplicialComplex.degree_def,
    edges_eraseMaximalEdge, Finset.filter_erase, Finset.erase_eq_of_notMem]
  rw [Finset.mem_filter]
  exact fun h ↦ hx h.2

private lemma degree_eraseMaximalEdge_add_one_of_mem {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) {M : Finset α} (hM : M ∈ 𝒮.edges) (h2 : 2 ≤ #M)
    (hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M) {x : α} (hx : x ∈ M) :
    (eraseMaximalEdge 𝒮 M h2 hmax).degree x + 1 = 𝒮.degree x := by
  rw [FinSimplicialComplex.degree_def, FinSimplicialComplex.degree_def,
    edges_eraseMaximalEdge, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM, hx⟩)

private lemma step_erase_four {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) (f : α → ℕ)
    (hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x)
    (ih : ∀ (𝒮' : FinSimplicialComplex α) (f' : α → ℕ),
      #𝒮'.edges < #𝒮.edges →
      (∀ x ∈ 𝒮'.vertices, 6 ≤ f' x + 𝒮'.degree x) →
      (13 : ℝ) / 4 * (#𝒮'.vertices : ℝ) <
        (1 : ℝ) / 2 * (∑ x ∈ 𝒮'.vertices, (f' x : ℝ)) + (#𝒮'.edges : ℝ))
    (hF₀ : ∃ F ∈ 𝒮.edges, 4 ≤ #F) :
    (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) <
      (1 : ℝ) / 2 * (∑ x ∈ 𝒮.vertices, (f x : ℝ)) + (#𝒮.edges : ℝ) := by
  obtain ⟨F₀, hF₀_mem, hF₀_card⟩ := hF₀
  obtain ⟨M, hM, hM_max⟩ := Finset.exists_max_image 𝒮.edges (#·) 𝒮.nonempty
  have hM4 : 4 ≤ #M := hF₀_card.trans (hM_max F₀ hF₀_mem)
  have hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → M ⊆ F → F = M := fun F hF hsub ↦
    (Finset.eq_of_subset_of_card_le hsub (hM_max F hF)).symm
  have hM2 : 2 ≤ #M := by omega
  let 𝒮' := eraseMaximalEdge 𝒮 M hM2 hmax
  have hlt : #𝒮'.edges < #𝒮.edges := by
    rw [edges_eraseMaximalEdge]
    exact Finset.card_erase_lt_of_mem hM
  have hverts : 𝒮'.vertices = 𝒮.vertices := vertices_eraseMaximalEdge 𝒮 M hM2 hmax
  have hdeg' : ∀ x ∈ 𝒮'.vertices, 6 ≤ f x + 𝒮'.degree x := by
    intro x hx
    rw [hverts] at hx
    by_cases hxM : x ∈ M
    · have hsub : M.powerset.filter (x ∈ ·) ⊆ 𝒮.edges.filter (x ∈ ·) := by
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_filter.mpr ⟨𝒮.down_closed hM hS.1, hS.2⟩
      have hpow : 8 ≤ 2 ^ (#M - 1) := by
        calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (#M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hdegM : 8 ≤ 𝒮.degree x := by
        rw [FinSimplicialComplex.degree_def]
        exact hpow.trans ((card_powerset_filter_mem hxM).symm ▸ Finset.card_le_card hsub)
      have hEq : 𝒮'.degree x + 1 = 𝒮.degree x :=
        degree_eraseMaximalEdge_add_one_of_mem 𝒮 hM hM2 hmax hxM
      omega
    · have hEq : 𝒮'.degree x = 𝒮.degree x :=
        degree_eraseMaximalEdge_of_notMem 𝒮 M hM2 hmax hxM
      rw [hEq]
      exact hdeg x hx
  have hih := ih 𝒮' f hlt hdeg'
  rw [hverts] at hih
  have hltR : (#𝒮'.edges : ℝ) < (#𝒮.edges : ℝ) := Nat.cast_lt.mpr hlt
  linarith

private lemma step_erase_triple {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) (f : α → ℕ)
    (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3)
    (hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x)
    (ih : ∀ (𝒮' : FinSimplicialComplex α) (f' : α → ℕ),
      #𝒮'.edges < #𝒮.edges →
      (∀ x ∈ 𝒮'.vertices, 6 ≤ f' x + 𝒮'.degree x) →
      (13 : ℝ) / 4 * (#𝒮'.vertices : ℝ) <
        (1 : ℝ) / 2 * (∑ x ∈ 𝒮'.vertices, (f' x : ℝ)) + (#𝒮'.edges : ℝ))
    {T : Finset α} {x : α} (hT : T ∈ 𝒮.edges) (hcT : #T = 3) (hxT : x ∈ T)
    (hxdeg : 7 ≤ 𝒮.degree x) :
    (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) <
      (1 : ℝ) / 2 * (∑ v ∈ 𝒮.vertices, (f v : ℝ)) + (#𝒮.edges : ℝ) := by
  have hmax : ∀ ⦃F : Finset α⦄, F ∈ 𝒮.edges → T ⊆ F → F = T := fun F hF hsub ↦
    (Finset.eq_of_subset_of_card_le hsub ((hcard_le F hF).trans_eq hcT.symm)).symm
  have hT2 : 2 ≤ #T := by omega
  let 𝒮' := eraseMaximalEdge 𝒮 T hT2 hmax
  let f' : α → ℕ := fun v ↦ if v ∈ T.erase x then f v + 1 else f v
  have hlt : #𝒮'.edges < #𝒮.edges := by
    rw [edges_eraseMaximalEdge]
    exact Finset.card_erase_lt_of_mem hT
  have hverts : 𝒮'.vertices = 𝒮.vertices := vertices_eraseMaximalEdge 𝒮 T hT2 hmax
  have hdeg' : ∀ v ∈ 𝒮'.vertices, 6 ≤ f' v + 𝒮'.degree v := by
    intro v hv
    rw [hverts] at hv
    by_cases hvT : v ∈ T
    · have hEq : 𝒮'.degree v + 1 = 𝒮.degree v :=
        degree_eraseMaximalEdge_add_one_of_mem 𝒮 hT hT2 hmax hvT
      by_cases hvx : v = x
      · subst hvx
        have hfx : f' v = f v := by simp [f']
        omega
      · have hfv : f' v = f v + 1 := by simp [f', hvx, hvT]
        have hdv := hdeg v hv
        omega
    · have hfv : f' v = f v := by simp [f', hvT]
      have hEq : 𝒮'.degree v = 𝒮.degree v :=
        degree_eraseMaximalEdge_of_notMem 𝒮 T hT2 hmax hvT
      rw [hfv, hEq]
      exact hdeg v hv
  have hih := ih 𝒮' f' hlt hdeg'
  rw [hverts] at hih
  have hsum : ∑ v ∈ 𝒮.vertices, (f' v : ℝ) = (∑ v ∈ 𝒮.vertices, (f v : ℝ)) + 2 := by
    have hpt : ∀ v ∈ 𝒮.vertices,
        (f' v : ℝ) = (f v : ℝ) + if v ∈ T.erase x then (1 : ℝ) else 0 := by
      intro v _
      dsimp only [f']
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : 𝒮.vertices.filter (· ∈ T.erase x) = T.erase x := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv ↦ 𝒮.subset_vertices_of_mem hT (Finset.erase_subset x T hv)
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hxT, hcT]
    norm_num
  have hcard_e : (#𝒮'.edges : ℝ) + 1 = (#𝒮.edges : ℝ) := by
    have h := Finset.card_erase_add_one hT
    rw [← edges_eraseMaximalEdge 𝒮 T (by omega) hmax] at h
    exact_mod_cast h
  linarith

private lemma card_inter_eq_two_of_mem_triples {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    {T₁ T₂ : Finset α} {x : α} (hT₁ : T₁ ∈ 𝒮.edges) (hT₂ : T₂ ∈ 𝒮.edges)
    (hc₁ : #T₁ = 3) (hc₂ : #T₂ = 3) (hne : T₁ ≠ T₂) (hx₁ : x ∈ T₁) (hx₂ : x ∈ T₂) :
    #(T₁ ∩ T₂) = 2 := by
  have hx12 : x ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
  have h1 : 1 ≤ #(T₁ ∩ T₂) := Finset.card_pos.mpr ⟨x, hx12⟩
  have hle2 : #(T₁ ∩ T₂) ≤ 2 := by
    have hss : T₁ ∩ T₂ ⊂ T₁ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun hEq ↦ hne ?_⟩
      have hsub : T₁ ⊆ T₂ := hEq ▸ Finset.inter_subset_right
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hlt := Finset.card_lt_card hss
    omega
  by_contra hne2
  have hc12 : #(T₁ ∩ T₂) = 1 := by omega
  let A₁ := T₁.powerset.filter (x ∈ ·)
  let A₂ := T₂.powerset.filter (x ∈ ·)
  have hA1 : #A₁ = 4 := by
    rw [card_powerset_filter_mem hx₁, hc₁]
    norm_num
  have hA2 : #A₂ = 4 := by
    rw [card_powerset_filter_mem hx₂, hc₂]
    norm_num
  have hinter : A₁ ∩ A₂ = (T₁ ∩ T₂).powerset.filter (x ∈ ·) := by
    ext S
    simp only [A₁, A₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_inter_iff]
    tauto
  have hA12 : #(A₁ ∩ A₂) = 1 := by
    rw [hinter, card_powerset_filter_mem hx12, hc12]
    norm_num
  have hsub : A₁ ∪ A₂ ⊆ 𝒮.edges.filter (x ∈ ·) := by
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS <;>
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
    · exact Finset.mem_filter.mpr ⟨𝒮.down_closed hT₁ hS.1, hS.2⟩
    · exact Finset.mem_filter.mpr ⟨𝒮.down_closed hT₂ hS.1, hS.2⟩
  have hle_deg : #(A₁ ∪ A₂) ≤ 6 := by
    have h := Finset.card_le_card hsub
    rw [← FinSimplicialComplex.degree_def] at h
    exact h.trans (hdeg_le T₁ hT₁ hc₁ x hx₁)
  have hcard_u := Finset.card_union_add_card_inter A₁ A₂
  omega

private lemma card_triples_containing_le_two {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6) (x : α) :
    #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) ≤ 2 := by
  set 𝒯 := (𝒮.edges.filter (x ∈ ·)).filter (#· = 3)
  by_contra hgt
  obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp (by omega : 0 < #𝒯)
  have hcard1 : 2 ≤ #(𝒯.erase T₁) := by
    rw [Finset.card_erase_of_mem hT₁]
    omega
  obtain ⟨T₂, hT₂_er⟩ := Finset.card_pos.mp (by omega : 0 < #(𝒯.erase T₁))
  have hcard2 : 1 ≤ #((𝒯.erase T₁).erase T₂) := by
    rw [Finset.card_erase_of_mem hT₂_er]
    omega
  obtain ⟨T₃, hT₃_er⟩ := Finset.card_pos.mp (by omega : 0 < #((𝒯.erase T₁).erase T₂))
  rw [Finset.mem_erase] at hT₃_er
  obtain ⟨hne32, hT₃_er1⟩ := hT₃_er
  rw [Finset.mem_erase] at hT₂_er hT₃_er1
  obtain ⟨hne21, hT₂⟩ := hT₂_er
  obtain ⟨hne31, hT₃⟩ := hT₃_er1
  simp only [𝒯, Finset.mem_filter] at hT₁ hT₂ hT₃
  let A₁ := T₁.powerset.filter (x ∈ ·)
  let A₂ := T₂.powerset.filter (x ∈ ·)
  have hc12 : #(T₁ ∩ T₂) = 2 :=
    card_inter_eq_two_of_mem_triples hdeg_le hT₁.1.1 hT₂.1.1 hT₁.2 hT₂.2
      (Ne.symm hne21) hT₁.1.2 hT₂.1.2
  have hinter : A₁ ∩ A₂ = (T₁ ∩ T₂).powerset.filter (x ∈ ·) := by
    ext S
    simp only [A₁, A₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_inter_iff]
    tauto
  have hA_card : #(A₁ ∪ A₂) = 6 := by
    have hu := Finset.card_union_add_card_inter A₁ A₂
    rw [card_powerset_filter_mem hT₁.1.2, hT₁.2, card_powerset_filter_mem hT₂.1.2, hT₂.2,
      hinter, card_powerset_filter_mem (Finset.mem_inter.mpr ⟨hT₁.1.2, hT₂.1.2⟩), hc12] at hu
    omega
  have hnot3 : T₃ ∉ A₁ ∪ A₂ := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem <;>
      rw [Finset.mem_filter, Finset.mem_powerset] at hmem
    · exact hne31 (Finset.eq_of_subset_of_card_le hmem.1 (by omega))
    · exact hne32 (Finset.eq_of_subset_of_card_le hmem.1 (by omega))
  have hsub : insert T₃ (A₁ ∪ A₂) ⊆ 𝒮.edges.filter (x ∈ ·) := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact Finset.mem_filter.mpr hT₃.1
    · rcases Finset.mem_union.mp hS with hS | hS <;>
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
      · exact Finset.mem_filter.mpr ⟨𝒮.down_closed hT₁.1.1 hS.1, hS.2⟩
      · exact Finset.mem_filter.mpr ⟨𝒮.down_closed hT₂.1.1 hS.1, hS.2⟩
  have hle_deg : #(insert T₃ (A₁ ∪ A₂)) ≤ 6 := by
    have h := Finset.card_le_card hsub
    rw [← FinSimplicialComplex.degree_def] at h
    exact h.trans (hdeg_le T₁ hT₁.1.1 hT₁.2 x hT₁.1.2)
  rw [Finset.card_insert_of_notMem hnot3, hA_card] at hle_deg
  omega

private lemma degree_and_weight_eq_of_card_le_three {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α} (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3) {x : α}
    (hx : x ∈ 𝒮.vertices) :
    𝒮.degree x =
      1 + #((𝒮.edges.filter (x ∈ ·)).filter (#· = 2)) +
        #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) ∧
    𝒮.weight x =
      1 + (1 / 2 : ℝ) * (#((𝒮.edges.filter (x ∈ ·)).filter (#· = 2)) : ℝ) +
        (1 / 3 : ℝ) * (#((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) : ℝ) := by
  set E := 𝒮.edges.filter (x ∈ ·)
  set E₂ := E.filter (#· = 2)
  set E₃ := E.filter (#· = 3)
  have hdisj : Disjoint E₂ E₃ := by
    rw [Finset.disjoint_left]
    intro F h2 h3
    rw [Finset.mem_filter] at h2 h3
    omega
  have hnot : ({x} : Finset α) ∉ E₂ ∪ E₃ := by
    simp only [E₂, E₃, Finset.mem_union, Finset.mem_filter, Finset.card_singleton]
    omega
  have hsplit : E = insert {x} (E₂ ∪ E₃) := by
    ext F
    simp only [E, E₂, E₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hF, hxF⟩
      have h1 : 1 ≤ #F := Finset.card_pos.mpr ⟨x, hxF⟩
      have h3 : #F ≤ 3 := hcard_le F hF
      rcases (by omega : #F = 1 ∨ #F = 2 ∨ #F = 3) with hc1 | hc2 | hc3
      · left
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.mem_singleton.mp hxF]
      · exact Or.inr (Or.inl ⟨⟨hF, hxF⟩, hc2⟩)
      · exact Or.inr (Or.inr ⟨⟨hF, hxF⟩, hc3⟩)
    · rintro (rfl | ⟨hF, _⟩ | ⟨hF, _⟩)
      · exact ⟨FinSimplicialComplex.singleton_mem_iff_mem_vertices.mpr hx,
          Finset.mem_singleton_self x⟩
      · exact hF
      · exact hF
  refine ⟨?_, ?_⟩
  · rw [FinSimplicialComplex.degree_def]
    change #E = 1 + #E₂ + #E₃
    rw [hsplit, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]
    omega
  · rw [FinSimplicialComplex.weight_def]
    change ∑ F ∈ E, (1 : ℝ) / (#F : ℝ) = 1 + 1 / 2 * (#E₂ : ℝ) + 1 / 3 * (#E₃ : ℝ)
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_union hdisj, Finset.card_singleton]
    have hsum2 : ∑ F ∈ E₂, (1 : ℝ) / (#F : ℝ) = ∑ _F ∈ E₂, ((1 : ℝ) / 2) := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      rw [(Finset.mem_filter.mp hF).2]
      norm_num
    have hsum3 : ∑ F ∈ E₃, (1 : ℝ) / (#F : ℝ) = ∑ _F ∈ E₃, ((1 : ℝ) / 3) := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      rw [(Finset.mem_filter.mp hF).2]
      norm_num
    rw [hsum2, hsum3, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
    ring

private lemma ten_thirds_le_contrib_of_triples_le_one {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α} {f : α → ℕ} (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3)
    {x : α} (hx : x ∈ 𝒮.vertices) (hdeg_x : 6 ≤ f x + 𝒮.degree x)
    (ht : #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) ≤ 1) :
    (10 : ℝ) / 3 ≤ (1 : ℝ) / 2 * (f x : ℝ) + 𝒮.weight x := by
  obtain ⟨hd, hw⟩ := degree_and_weight_eq_of_card_le_three hcard_le hx
  set p := #((𝒮.edges.filter (x ∈ ·)).filter (#· = 2))
  set t := #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3))
  have h5 : 5 ≤ f x + p + t := by omega
  have h5R : (5 : ℝ) ≤ (f x : ℝ) + (p : ℝ) + (t : ℝ) := by exact_mod_cast h5
  have htR : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  rw [hw]
  linarith

private lemma nineteen_sixths_le_contrib_of_triples_le_two {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α} {f : α → ℕ} (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3)
    {x : α} (hx : x ∈ 𝒮.vertices) (hdeg_x : 6 ≤ f x + 𝒮.degree x)
    (ht : #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) ≤ 2) :
    (19 : ℝ) / 6 ≤ (1 : ℝ) / 2 * (f x : ℝ) + 𝒮.weight x := by
  obtain ⟨hd, hw⟩ := degree_and_weight_eq_of_card_le_three hcard_le hx
  set p := #((𝒮.edges.filter (x ∈ ·)).filter (#· = 2))
  set t := #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3))
  have h5 : 5 ≤ f x + p + t := by omega
  have h5R : (5 : ℝ) ≤ (f x : ℝ) + (p : ℝ) + (t : ℝ) := by exact_mod_cast h5
  have htR : (t : ℝ) ≤ 2 := by exact_mod_cast ht
  rw [hw]
  linarith

private def quartettes {α : Type*} [DecidableEq α] (𝒮 : FinSimplicialComplex α) :
    Finset (Finset α) :=
  (𝒮.vertices.powersetCard 4).filter (fun Q ↦ 2 ≤ #((Q.powersetCard 3).filter (· ∈ 𝒮.edges)))

private lemma triples_le_one_of_notMem_quartettes {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    {x : α} (hnot : ∀ Q ∈ quartettes 𝒮, x ∉ Q) :
    #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) ≤ 1 := by
  by_contra hgt
  have hlt : 1 < #((𝒮.edges.filter (x ∈ ·)).filter (#· = 3)) := by omega
  obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_filter] at hT₁ hT₂
  have hc12 : #(T₁ ∩ T₂) = 2 :=
    card_inter_eq_two_of_mem_triples hdeg_le hT₁.1.1 hT₂.1.1 hT₁.2 hT₂.2 hne hT₁.1.2 hT₂.1.2
  let Q := T₁ ∪ T₂
  have hcQ : #Q = 4 := by
    have hu : #Q + #(T₁ ∩ T₂) = #T₁ + #T₂ := Finset.card_union_add_card_inter T₁ T₂
    omega
  have hQV : Q ⊆ 𝒮.vertices :=
    Finset.union_subset (𝒮.subset_vertices_of_mem hT₁.1.1) (𝒮.subset_vertices_of_mem hT₂.1.1)
  have hpair_sub : ({T₁, T₂} : Finset (Finset α)) ⊆ (Q.powersetCard 3).filter (· ∈ 𝒮.edges) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hT₁.2⟩, hT₁.1.1⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hT₂.2⟩, hT₂.1.1⟩
  have hQ_mem : Q ∈ quartettes 𝒮 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hQV, hcQ⟩, ?_⟩
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hpair_sub
  exact hnot Q hQ_mem (Finset.mem_union_left _ hT₁.1.2)

private lemma eq_left_of_mem_sdiff_inter_triples {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    {T₁ T₂ T : Finset α} {z : α} (hT₁ : T₁ ∈ 𝒮.edges) (hT₂ : T₂ ∈ 𝒮.edges)
    (hc₁ : #T₁ = 3) (hc₂ : #T₂ = 3) (hcI : #(T₁ ∩ T₂) = 2)
    (hz₁ : z ∈ T₁) (hz₂ : z ∉ T₂) (hT : T ∈ 𝒮.edges) (hcT : #T = 3) (hzT : z ∈ T) :
    T = T₁ := by
  by_contra hTT₁
  have hc1T : #(T₁ ∩ T) = 2 :=
    card_inter_eq_two_of_mem_triples hdeg_le hT₁ hT hc₁ hcT (Ne.symm hTT₁) hz₁ hzT
  have hz1T : z ∈ T₁ ∩ T := Finset.mem_inter.mpr ⟨hz₁, hzT⟩
  have hcard_er : #((T₁ ∩ T).erase z) = 1 := by
    rw [Finset.card_erase_of_mem hz1T, hc1T]
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by omega : 0 < #((T₁ ∩ T).erase z))
  rw [Finset.mem_erase, Finset.mem_inter] at hw_er
  obtain ⟨hwz, hw₁, hwT⟩ := hw_er
  have hw₂ : w ∈ T₂ := by
    by_contra hnw₂
    have hsub : ({w, z} : Finset α) ⊆ T₁ \ (T₁ ∩ T₂) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hw₁, fun h ↦ hnw₂ (Finset.mem_inter.mp h).2⟩
      · exact Finset.mem_sdiff.mpr ⟨hz₁, fun h ↦ hz₂ (Finset.mem_inter.mp h).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hwz, Finset.card_sdiff_of_subset Finset.inter_subset_left, hc₁, hcI]
      at hle
    omega
  have hne12 : T₁ ≠ T₂ := fun hEq ↦ hz₂ (hEq ▸ hz₁)
  have hTT₂ : T ≠ T₂ := fun hEq ↦ hz₂ (hEq ▸ hzT)
  have hsub3 : ({T₁, T₂, T} : Finset (Finset α)) ⊆
      (𝒮.edges.filter (w ∈ ·)).filter (#· = 3) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₁, hw₁⟩, hc₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₂, hw₂⟩, hc₂⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT, hwT⟩, hcT⟩
  have hnot1 : T₁ ∉ ({T₂, T} : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne12, Ne.symm hTT₁⟩
  have hc3 : #({T₁, T₂, T} : Finset (Finset α)) = 3 := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hTT₂.symm]
  have hle2 := (Finset.card_le_card hsub3).trans (card_triples_containing_le_two hdeg_le w)
  omega

private lemma exists_spanning_triples_of_quartette {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α} {Q : Finset α} (hQ : Q ∈ quartettes 𝒮) :
    ∃ T₁ ∈ 𝒮.edges, ∃ T₂ ∈ 𝒮.edges,
      #T₁ = 3 ∧ #T₂ = 3 ∧ T₁ ≠ T₂ ∧ T₁ ∪ T₂ = Q ∧ #(T₁ ∩ T₂) = 2 := by
  rw [quartettes, Finset.mem_filter, Finset.mem_powersetCard] at hQ
  obtain ⟨⟨_, hcQ⟩, h2⟩ := hQ
  obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #((Q.powersetCard 3).filter (· ∈ 𝒮.edges)))
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
  have hss : T₁ ⊂ T₁ ∪ T₂ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq ↦ hne ?_⟩
    have hsub : T₂ ⊆ T₁ := hEq ▸ Finset.subset_union_right
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hlt := Finset.card_lt_card hss
  have hsubQ : T₁ ∪ T₂ ⊆ Q := Finset.union_subset hT₁.1.1 hT₂.1.1
  have hleQ := Finset.card_le_card hsubQ
  have huQ : T₁ ∪ T₂ = Q := Finset.eq_of_subset_of_card_le hsubQ (by omega)
  have hc12 : #(T₁ ∩ T₂) = 2 := by
    have hu := Finset.card_union_add_card_inter T₁ T₂
    rw [huQ, hcQ, hT₁.1.2, hT₂.1.2] at hu
    omega
  exact ⟨T₁, hT₁.2, T₂, hT₂.2, hT₁.1.2, hT₂.1.2, hne, huQ, hc12⟩

private lemma quartette_closed_under_triples {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    {Q : Finset α} (hQ : Q ∈ quartettes 𝒮) {z : α} (hz : z ∈ Q)
    {T : Finset α} (hT : T ∈ 𝒮.edges) (hcT : #T = 3) (hzT : z ∈ T) :
    T ⊆ Q := by
  obtain ⟨T₁, hT₁, T₂, hT₂, hc₁, hc₂, hne, huQ, hcI⟩ :=
    exists_spanning_triples_of_quartette hQ
  rw [← huQ]
  by_cases hzI : z ∈ T₁ ∩ T₂
  · rw [Finset.mem_inter] at hzI
    by_cases h1 : T = T₁
    · exact h1 ▸ Finset.subset_union_left
    · by_cases h2 : T = T₂
      · exact h2 ▸ Finset.subset_union_right
      · exfalso
        have hsub3 : ({T₁, T₂, T} : Finset (Finset α)) ⊆
            (𝒮.edges.filter (z ∈ ·)).filter (#· = 3) := by
          intro S hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₁, hzI.1⟩, hc₁⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₂, hzI.2⟩, hc₂⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT, hzT⟩, hcT⟩
        have hnot1 : T₁ ∉ ({T₂, T} : Finset (Finset α)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne, Ne.symm h1⟩
        have hc3 : #({T₁, T₂, T} : Finset (Finset α)) = 3 := by
          rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair (Ne.symm h2)]
        have hle2 := (Finset.card_le_card hsub3).trans (card_triples_containing_le_two hdeg_le z)
        omega
  · rw [← huQ] at hz
    rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · have hnz₂ : z ∉ T₂ := fun h ↦ hzI (Finset.mem_inter.mpr ⟨hz₁, h⟩)
      have hEq := eq_left_of_mem_sdiff_inter_triples hdeg_le hT₁ hT₂ hc₁ hc₂ hcI hz₁ hnz₂ hT hcT hzT
      exact hEq ▸ Finset.subset_union_left
    · have hnz₁ : z ∉ T₁ := fun h ↦ hzI (Finset.mem_inter.mpr ⟨h, hz₂⟩)
      have hcI' : #(T₂ ∩ T₁) = 2 := Finset.inter_comm T₂ T₁ ▸ hcI
      have hEq :=
        eq_left_of_mem_sdiff_inter_triples hdeg_le hT₂ hT₁ hc₂ hc₁ hcI' hz₂ hnz₁ hT hcT hzT
      exact hEq ▸ Finset.subset_union_right

private lemma thirteen_le_sum_quartette {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α} {f : α → ℕ}
    (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3)
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    (hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x)
    {Q : Finset α} (hQ : Q ∈ quartettes 𝒮) :
    (13 : ℝ) ≤ ∑ z ∈ Q, ((1 : ℝ) / 2 * (f z : ℝ) + 𝒮.weight z) := by
  have hQV : Q ⊆ 𝒮.vertices := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1
  have hcQ : #Q = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
  obtain ⟨T₁, hT₁, T₂, hT₂, hc₁, hc₂, _, huQ, hcI⟩ :=
    exists_spanning_triples_of_quartette hQ
  set I := T₁ ∩ T₂
  set J := Q \ I
  have hIQ : I ⊆ Q := huQ ▸ Finset.inter_subset_left.trans Finset.subset_union_left
  have hcJ : #J = 2 := by
    rw [Finset.card_sdiff_of_subset hIQ, hcQ, hcI]
  have hpart : I ∪ J = Q := Finset.union_sdiff_of_subset hIQ
  have hdisj : Disjoint I J := Finset.disjoint_sdiff
  have hsumI : ∑ _z ∈ I, ((19 : ℝ) / 6) ≤ ∑ z ∈ I, ((1 : ℝ) / 2 * (f z : ℝ) + 𝒮.weight z) := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hzV : z ∈ 𝒮.vertices := hQV (hIQ hz)
    exact nineteen_sixths_le_contrib_of_triples_le_two hcard_le hzV (hdeg z hzV)
      (card_triples_containing_le_two hdeg_le z)
  have hsumJ : ∑ _z ∈ J, ((10 : ℝ) / 3) ≤ ∑ z ∈ J, ((1 : ℝ) / 2 * (f z : ℝ) + 𝒮.weight z) := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [Finset.mem_sdiff] at hz
    have hzV : z ∈ 𝒮.vertices := hQV hz.1
    have ht1 : #((𝒮.edges.filter (z ∈ ·)).filter (#· = 3)) ≤ 1 := by
      have hzU : z ∈ T₁ ∪ T₂ := huQ ▸ hz.1
      rcases Finset.mem_union.mp hzU with hz₁ | hz₂
      · have hnz₂ : z ∉ T₂ := fun h ↦ hz.2 (Finset.mem_inter.mpr ⟨hz₁, h⟩)
        have hsub : (𝒮.edges.filter (z ∈ ·)).filter (#· = 3) ⊆ {T₁} := by
          intro T hT
          simp only [Finset.mem_filter] at hT
          exact Finset.mem_singleton.mpr
            (eq_left_of_mem_sdiff_inter_triples hdeg_le hT₁ hT₂ hc₁ hc₂ hcI
              hz₁ hnz₂ hT.1.1 hT.2 hT.1.2)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton T₁)
      · have hnz₁ : z ∉ T₁ := fun h ↦ hz.2 (Finset.mem_inter.mpr ⟨h, hz₂⟩)
        have hcI' : #(T₂ ∩ T₁) = 2 := Finset.inter_comm T₂ T₁ ▸ hcI
        have hsub : (𝒮.edges.filter (z ∈ ·)).filter (#· = 3) ⊆ {T₂} := by
          intro T hT
          simp only [Finset.mem_filter] at hT
          exact Finset.mem_singleton.mpr
            (eq_left_of_mem_sdiff_inter_triples hdeg_le hT₂ hT₁ hc₂ hc₁ hcI'
              hz₂ hnz₁ hT.1.1 hT.2 hT.1.2)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton T₂)
    exact ten_thirds_le_contrib_of_triples_le_one hcard_le hzV (hdeg z hzV) ht1
  rw [Finset.sum_const, hcI, nsmul_eq_mul] at hsumI
  rw [Finset.sum_const, hcJ, nsmul_eq_mul] at hsumJ
  rw [← hpart, Finset.sum_union hdisj]
  linarith

private lemma pairwiseDisjoint_quartettes {α : Type*} [DecidableEq α]
    {𝒮 : FinSimplicialComplex α}
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6) :
    (↑(quartettes 𝒮) : Set (Finset α)).PairwiseDisjoint id := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  rw [Finset.mem_coe] at hQ₁ hQ₂
  by_contra hndisj
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨T₁, hT₁, T₂, hT₂, hc₁, hc₂, _, huQ₂, hcI⟩ :=
    exists_spanning_triples_of_quartette hQ₂
  obtain ⟨u, huI⟩ := Finset.card_pos.mp (by omega : 0 < #(T₁ ∩ T₂))
  rw [Finset.mem_inter] at huI
  have hQ₂_sub : Q₂ ⊆ Q₁ := by
    rw [← huQ₂] at hz₂ ⊢
    rcases Finset.mem_union.mp hz₂ with hzT₁ | hzT₂
    · have hsub1 : T₁ ⊆ Q₁ := quartette_closed_under_triples hdeg_le hQ₁ hz₁ hT₁ hc₁ hzT₁
      have hsub2 : T₂ ⊆ Q₁ :=
        quartette_closed_under_triples hdeg_le hQ₁ (hsub1 huI.1) hT₂ hc₂ huI.2
      exact Finset.union_subset hsub1 hsub2
    · have hsub2 : T₂ ⊆ Q₁ := quartette_closed_under_triples hdeg_le hQ₁ hz₁ hT₂ hc₂ hzT₂
      have hsub1 : T₁ ⊆ Q₁ :=
        quartette_closed_under_triples hdeg_le hQ₁ (hsub2 huI.2) hT₁ hc₁ huI.1
      exact Finset.union_subset hsub1 hsub2
  have hcQ₁ : #Q₁ = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ₁).1).2
  have hcQ₂ : #Q₂ = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ₂).1).2
  exact hne (Finset.eq_of_subset_of_card_le hQ₂_sub (by omega)).symm

private lemma step_quartette_counting {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) (f : α → ℕ)
    (hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3)
    (hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6)
    (hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x) :
    (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) <
      (1 : ℝ) / 2 * (∑ x ∈ 𝒮.vertices, (f x : ℝ)) + (#𝒮.edges : ℝ) := by
  let k : α → ℝ := fun x ↦ (1 : ℝ) / 2 * (f x : ℝ) + 𝒮.weight x
  set 𝒬 := quartettes 𝒮
  set U := 𝒬.biUnion id
  set H := 𝒮.vertices \ U
  have hUV : U ⊆ 𝒮.vertices := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1 hxQ
  have hpart : U ∪ H = 𝒮.vertices := Finset.union_sdiff_of_subset hUV
  have hdisjUH : Disjoint U H := Finset.disjoint_sdiff
  have hpdisj : (↑𝒬 : Set (Finset α)).PairwiseDisjoint id :=
    pairwiseDisjoint_quartettes hdeg_le
  have hcardU : #U = 4 * #𝒬 := by
    rw [Finset.card_biUnion hpdisj]
    have h4 : ∀ Q ∈ 𝒬, #(id Q) = 4 := fun Q hQ ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcardV : #𝒮.vertices = 4 * #𝒬 + #H := by
    rw [← hpart, Finset.card_union_of_disjoint hdisjUH, hcardU]
  have hsumU : 13 * (#𝒬 : ℝ) ≤ ∑ x ∈ U, k x := by
    rw [Finset.sum_biUnion hpdisj]
    have hle : ∑ _Q ∈ 𝒬, (13 : ℝ) ≤ ∑ Q ∈ 𝒬, ∑ x ∈ Q, k x :=
      Finset.sum_le_sum fun Q hQ ↦ thirteen_le_sum_quartette hcard_le hdeg_le hdeg hQ
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hle
    exact hle
  have hsumH : (13 : ℝ) / 4 * (#H : ℝ) ≤ ∑ x ∈ H, k x := by
    have hle : ∑ _x ∈ H, ((13 : ℝ) / 4) ≤ ∑ x ∈ H, k x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx
      have hnot : ∀ Q ∈ 𝒬, x ∉ Q := fun Q hQ hxQ ↦
        hx.2 (Finset.mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
      have h10 : (10 : ℝ) / 3 ≤ k x :=
        ten_thirds_le_contrib_of_triples_le_one hcard_le hx.1 (hdeg x hx.1)
          (triples_le_one_of_notMem_quartettes hdeg_le hnot)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hle
    exact hle
  have hsumV : (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) ≤ ∑ x ∈ 𝒮.vertices, k x := by
    have hsumUH : ∑ x ∈ 𝒮.vertices, k x = (∑ x ∈ U, k x) + ∑ x ∈ H, k x := by
      rw [← hpart, Finset.sum_union hdisjUH]
    rw [hcardV, hsumUH]
    push_cast
    linarith
  have hrhs : (1 : ℝ) / 2 * (∑ x ∈ 𝒮.vertices, (f x : ℝ)) + (#𝒮.edges : ℝ) =
      1 + ∑ x ∈ 𝒮.vertices, k x := by
    rw [𝒮.card_edges_eq_one_add_sum_weight, Finset.mul_sum]
    simp only [k, Finset.sum_add_distrib]
    ring
  linarith

private lemma half_sum_add_card_edges_gt_aux {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (𝒮 : FinSimplicialComplex α) (f : α → ℕ),
      #𝒮.edges = n →
      (∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x) →
      (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) <
        (1 : ℝ) / 2 * (∑ x ∈ 𝒮.vertices, (f x : ℝ)) + (#𝒮.edges : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒮 f hn hdeg
    have ih' : ∀ (𝒮' : FinSimplicialComplex α) (f' : α → ℕ),
        #𝒮'.edges < #𝒮.edges →
        (∀ x ∈ 𝒮'.vertices, 6 ≤ f' x + 𝒮'.degree x) →
        (13 : ℝ) / 4 * (#𝒮'.vertices : ℝ) <
          (1 : ℝ) / 2 * (∑ x ∈ 𝒮'.vertices, (f' x : ℝ)) + (#𝒮'.edges : ℝ) := by
      intro 𝒮' f' hlt hdeg'
      rw [hn] at hlt
      exact ih #𝒮'.edges hlt 𝒮' f' rfl hdeg'
    by_cases h4 : ∃ F ∈ 𝒮.edges, 4 ≤ #F
    · exact step_erase_four 𝒮 f hdeg ih' h4
    · push Not at h4
      have hcard_le : ∀ F ∈ 𝒮.edges, #F ≤ 3 := fun F hF ↦ by
        have := h4 F hF
        omega
      by_cases h3 : ∃ T ∈ 𝒮.edges, #T = 3 ∧ ∃ x ∈ T, 7 ≤ 𝒮.degree x
      · obtain ⟨T, hT, hcT, x, hxT, hxdeg⟩ := h3
        exact step_erase_triple 𝒮 f hcard_le hdeg ih' hT hcT hxT hxdeg
      · push Not at h3
        have hdeg_le : ∀ T ∈ 𝒮.edges, #T = 3 → ∀ x ∈ T, 𝒮.degree x ≤ 6 := by
          intro T hT hcT x hxT
          have := h3 T hT hcT x hxT
          omega
        exact step_quartette_counting 𝒮 f hcard_le hdeg_le hdeg

/-- For any finite simplicial complex `𝒮` and vertex weight function `f : α → ℕ` such that
`6 ≤ f x + 𝒮.degree x` for every vertex `x ∈ 𝒮.vertices`, one has
`(13 / 4) * |V(𝒮)| < (1 / 2) * ∑_{x ∈ V(𝒮)} f(x) + |𝒮|`. -/
theorem half_sum_add_card_edges_gt {α : Type*} [DecidableEq α]
    (𝒮 : FinSimplicialComplex α) (f : α → ℕ)
    (hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ f x + 𝒮.degree x) :
    (13 : ℝ) / 4 * (#𝒮.vertices : ℝ) <
      (1 : ℝ) / 2 * (∑ x ∈ 𝒮.vertices, (f x : ℝ)) + (#𝒮.edges : ℝ) :=
  half_sum_add_card_edges_gt_aux #𝒮.edges 𝒮 f rfl hdeg

/-- The minimum degree threshold at `d = 5` is `α(5) = 13 / 4`. -/
theorem alpha_five_eq : alpha 5 = 13 / 4 := by
  apply le_antisymm
  · have h := alpha_two_pow_sub_le 3 3 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · rw [le_alpha_iff]
    intro 𝒮 hmin
    have hdeg : ∀ x ∈ 𝒮.vertices, 6 ≤ 0 + 𝒮.degree x := by
      intro x hx
      have hlt := FinSimplicialComplex.lt_minDegree_iff.mp hmin x hx
      omega
    have h := half_sum_add_card_edges_gt 𝒮 (fun _ ↦ 0) hdeg
    simpa using h

end AlphaFive

end Papers.arxiv_2501_01294
