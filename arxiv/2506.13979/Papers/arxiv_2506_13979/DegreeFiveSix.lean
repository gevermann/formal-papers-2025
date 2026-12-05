module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13979.ListFramework

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# Distinguishing Type I Arc-Colourings for Maximum Degree `Δ ∈ {5, 6}`

This module establishes the rooted BFS stage extension and the `⌈2 * √Δ⌉₊ = 5` distinguishing
type I arc-colouring upper bound for finite connected simple graphs of maximum degree `Δ = 5` or
`Δ = 6`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13979.ceil_two_sqrt_eq_five_of_five_or_six`
- `Papers.arxiv_2506_13979.BFSState.exists_step_of_maxDegree_five_or_six`
- `Papers.arxiv_2506_13979.distTypeIArcColorable_five_of_maxDegree_five_or_six`
- `Papers.arxiv_2506_13979.distTypeIArcChromaticIndex_le_of_maxDegree_five_or_six`
-/

public section

open Finset Function

namespace Papers.arxiv_2506_13979

/-! ### Finite set-difference and 2-subset pairing helpers -/

private lemma sdiff_nonempty_of_card_eq_of_ne {α : Type*} [DecidableEq α] {s t : Finset α}
    (hcard : #s = #t) (hne : s ≠ t) : (s \ t).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    (by rw [hcard]))

private lemma validPairs_nonempty {α : Type*} [DecidableEq α] {L M : Finset α}
    (hcard : #L = #M) (hne : L ≠ M) : ((L \ M) ×ˢ (M \ L)).Nonempty :=
  (sdiff_nonempty_of_card_eq_of_ne hcard hne).product
    (sdiff_nonempty_of_card_eq_of_ne hcard.symm hne.symm)

private noncomputable def defaultValidPair {α : Type*} [DecidableEq α] (L M : Finset α)
    (defVal : α × α) : α × α :=
  if h : ((L \ M) ×ˢ (M \ L)).Nonempty then h.choose else defVal

private lemma defaultValidPair_mem {α : Type*} [DecidableEq α] {L M : Finset α}
    (defVal : α × α) (hcard : #L = #M) (hne : L ≠ M) :
    defaultValidPair L M defVal ∈ (L \ M) ×ˢ (M \ L) := by
  have hne' := validPairs_nonempty hcard hne
  have heq : defaultValidPair L M defVal = hne'.choose := by simp [defaultValidPair, hne']
  exact heq ▸ hne'.choose_spec

private lemma eq_of_mem_validPairs_of_not_disjoint {α : Type*} [DecidableEq α] {L M : Finset α}
    (hL : #L = 2) (hM : #M = 2) (hnd : ¬ Disjoint L M) {p : α × α}
    (hp : p ∈ (L \ M) ×ˢ (M \ L)) : L = insert p.1 (M \ {p.2}) := by
  obtain ⟨c, hcL, hcM⟩ := Finset.not_disjoint_iff.mp hnd
  have hp1 := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
  have hp2 := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2
  have hc1 : p.1 ≠ c := fun h ↦ hp1.2 (h ▸ hcM)
  have hc2 : p.2 ≠ c := fun h ↦ hp2.2 (h ▸ hcL)
  have hLeq : L = {p.1, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hL, Finset.card_pair hc1])).symm
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp1.1, hcL⟩
  have hMeq : M = {p.2, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hM, Finset.card_pair hc2])).symm
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp2.1, hcM⟩
  have hsdiff : ({p.2, c} : Finset α) \ {p.2} = {c} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, hz ▸ hc2.symm⟩⟩
  rw [hLeq, hMeq, hsdiff]

private lemma exists_ne_of_nonempty_of_two_le_card_union {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hX : X.Nonempty) (hY : Y.Nonempty) (hU : 2 ≤ #(X ∪ Y)) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y := by
  obtain ⟨x₀, hx₀⟩ := hX
  by_cases hY' : (Y \ {x₀}).Nonempty
  · obtain ⟨y, hy⟩ := hY'
    have hy' := Finset.mem_sdiff.mp hy
    exact ⟨x₀, hx₀, y, hy'.1, fun h ↦ hy'.2 (Finset.mem_singleton.mpr h.symm)⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hY'
    obtain ⟨y₀, hy₀⟩ := hY
    have hy₀_eq : y₀ = x₀ := Finset.mem_singleton.mp (hY' hy₀)
    have hx₀Y : x₀ ∈ Y := hy₀_eq ▸ hy₀
    have hUX : X ∪ Y = X :=
      Finset.union_eq_left.mpr (hY'.trans (Finset.singleton_subset_iff.mpr hx₀))
    rw [hUX] at hU
    have hX' : (X \ {x₀}).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx₀),
        Finset.card_singleton]
      omega
    obtain ⟨x, hx⟩ := hX'
    have hx' := Finset.mem_sdiff.mp hx
    exact ⟨x, hx'.1, x₀, hx₀Y, Finset.mem_singleton.not.mp hx'.2⟩

private lemma exists_ne_validPairs {α : Type*} [DecidableEq α] {L₁ L₂ M : Finset α}
    (hL₁ : #L₁ = 2) (hL₂ : #L₂ = 2) (hM : #M = 2)
    (hne : L₁ ≠ L₂) (h₁ : L₁ ≠ M) (h₂ : L₂ ≠ M) :
    ∃ p₁ ∈ (L₁ \ M) ×ˢ (M \ L₁), ∃ p₂ ∈ (L₂ \ M) ×ˢ (M \ L₂), p₁ ≠ p₂ := by
  let X := (L₁ \ M) ×ˢ (M \ L₁)
  let Y := (L₂ \ M) ×ˢ (M \ L₂)
  have hX : X.Nonempty := validPairs_nonempty (hL₁.trans hM.symm) h₁
  have hY : Y.Nonempty := validPairs_nonempty (hL₂.trans hM.symm) h₂
  by_cases hd₁ : Disjoint L₁ M
  · refine exists_ne_of_nonempty_of_two_le_card_union hX hY ?_
    have hcardX : #X = 4 := by
      simp [X, Finset.card_product, Finset.sdiff_eq_self_of_disjoint hd₁,
        Finset.sdiff_eq_self_of_disjoint hd₁.symm, hL₁, hM]
    calc
      2 ≤ 4 := by omega
      _ = #X := hcardX.symm
      _ ≤ #(X ∪ Y) := Finset.card_le_card Finset.subset_union_left
  · by_cases hd₂ : Disjoint L₂ M
    · refine exists_ne_of_nonempty_of_two_le_card_union hX hY ?_
      have hcardY : #Y = 4 := by
        simp [Y, Finset.card_product, Finset.sdiff_eq_self_of_disjoint hd₂,
          Finset.sdiff_eq_self_of_disjoint hd₂.symm, hL₂, hM]
      calc
        2 ≤ 4 := by omega
        _ = #Y := hcardY.symm
        _ ≤ #(X ∪ Y) := Finset.card_le_card Finset.subset_union_right
    · obtain ⟨p₁, hp₁⟩ := hX
      obtain ⟨p₂, hp₂⟩ := hY
      refine ⟨p₁, hp₁, p₂, hp₂, fun heq ↦ hne ?_⟩
      rw [eq_of_mem_validPairs_of_not_disjoint hL₁ hM hd₁ hp₁,
        eq_of_mem_validPairs_of_not_disjoint hL₂ hM hd₂ (heq ▸ hp₂)]

private lemma union_eq_of_card_two_of_card_three {α : Type*} [DecidableEq α]
    {U B₁ B₂ : Finset α} (hU : #U = 3) (h₁ : B₁ ⊆ U) (h₂ : B₂ ⊆ U)
    (hc₁ : #B₁ = 2) (hc₂ : #B₂ = 2) (hne : B₁ ≠ B₂) : B₁ ∪ B₂ = U := by
  refine Finset.eq_of_subset_of_card_le (Finset.union_subset h₁ h₂) ?_
  by_contra! hlt
  have hle2 : #(B₁ ∪ B₂) ≤ 2 := by omega
  have heq₁ : B₁ = B₁ ∪ B₂ :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hsub : B₂ ⊆ B₁ := heq₁.symm ▸ Finset.subset_union_right
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma inter_nonempty_of_subset_of_card_gt {α : Type*} [DecidableEq α]
    {P X Y : Finset α} (hX : X ⊆ P) (hY : Y ⊆ P) (hgt : #P < #X + #Y) :
    (X ∩ Y).Nonempty := by
  apply Finset.card_pos.mp
  have hunion := Finset.card_union_add_card_inter X Y
  have hle := Finset.card_le_card (Finset.union_subset hX hY)
  omega

/-! ### Case 1 (`#S_lists ≤ 4`): five pairwise-distinct free lists in `Fin 5` -/

private lemma exists_five_lists_of_singleton {M₀ : Finset (Fin 5)} (hM₀ : #M₀ = 2) :
    ∃ (L : Fin 5 → Finset (Fin 5)) (p : Fin 5 → Fin 5 × Fin 5),
      Function.Injective L ∧ Function.Injective p ∧
      ∀ i : Fin 5, #(L i) = 2 ∧ L i ≠ rootList 5 ∧
        (p i).1 ∈ L i \ M₀ ∧ (p i).2 ∈ M₀ \ L i := by
  let P : Finset (Fin 5 × Fin 5) := (Finset.univ \ M₀) ×ˢ M₀
  have hcardU : #(Finset.univ \ M₀) = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hM₀]
  have hcardP : #P = 6 := by rw [Finset.card_product, hcardU, hM₀]
  let T : Fin 5 × Fin 5 → Finset (Fin 5) := fun q ↦ insert q.1 (M₀ \ {q.2})
  have hT_props : ∀ q ∈ P, #(T q) = 2 ∧ q.1 ∈ T q \ M₀ ∧ q.2 ∈ M₀ \ T q := by
    intro q hq
    have hq1 : q.1 ∉ M₀ := (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).1).2
    have hq2 : q.2 ∈ M₀ := (Finset.mem_product.mp hq).2
    have hnot : q.1 ∉ M₀ \ {q.2} := fun h ↦ hq1 (Finset.sdiff_subset h)
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hq2), hM₀,
        Finset.card_singleton]
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hq1⟩
    · refine Finset.mem_sdiff.mpr ⟨hq2, ?_⟩
      rw [Finset.mem_insert]; push Not
      exact ⟨fun h ↦ hq1 (h ▸ hq2), by simp⟩
  have hT_inj : Set.InjOn T P := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hp₁ := hT_props q₁ hq₁
    have hp₂ := hT_props q₂ hq₂
    have h1 : q₁.1 = q₂.1 := by
      have hm : q₁.1 ∈ T q₂ := heq ▸ (Finset.mem_sdiff.mp hp₁.2.1).1
      rw [Finset.mem_insert] at hm
      exact hm.resolve_right fun h ↦
        (Finset.mem_sdiff.mp hp₁.2.1).2 (Finset.sdiff_subset h)
    have h2 : q₁.2 = q₂.2 := by
      have hnm : q₁.2 ∉ T q₂ := heq ▸ (Finset.mem_sdiff.mp hp₁.2.2).2
      rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hnm
      push Not at hnm
      exact hnm.2 (Finset.mem_sdiff.mp hp₁.2.2).1
    exact Prod.ext h1 h2
  let P' := P.filter (fun q ↦ T q ≠ rootList 5)
  have hcardP' : 5 ≤ #P' := by
    let Pneg := P.filter (fun q ↦ ¬ T q ≠ rootList 5)
    have hcomp : #Pneg ≤ 1 := by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      simp only [Pneg, Finset.mem_filter, Classical.not_not] at hq₁ hq₂
      exact hT_inj hq₁.1 hq₂.1 (hq₁.2.trans hq₂.2.symm)
    have hdisj : Disjoint P' Pneg := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : P' ∪ Pneg = P := by
      ext q
      simp only [P', Pneg, Finset.mem_union, Finset.mem_filter]
      by_cases hq : T q ≠ rootList 5 <;> simp [hq]
    have hsum : #P' + #Pneg = #P := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hle : #(Finset.univ : Finset (Fin 5)) ≤ #P' := by simpa using hcardP'
  let emb := (finsetInjOfCardLe hle).1
  have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hle).2
  let p : Fin 5 → Fin 5 × Fin 5 := fun i ↦ (emb ⟨i, Finset.mem_univ i⟩).1
  have hpP' : ∀ i, p i ∈ P' := fun i ↦ (emb ⟨i, Finset.mem_univ i⟩).2
  have hp_inj : Function.Injective p := fun i₁ i₂ heq ↦ by
    have hsub : emb ⟨i₁, Finset.mem_univ i₁⟩ = emb ⟨i₂, Finset.mem_univ i₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (hemb_inj hsub)
  refine ⟨fun i ↦ T (p i), p, ?_, hp_inj, fun i ↦ ?_⟩
  · intro i₁ i₂ heq
    exact hp_inj (hT_inj (Finset.mem_filter.mp (hpP' i₁)).1
      (Finset.mem_filter.mp (hpP' i₂)).1 heq)
  · have hmem := Finset.mem_filter.mp (hpP' i)
    obtain ⟨hc, h1, h2⟩ := hT_props (p i) hmem.1
    exact ⟨hc, hmem.2, h1, h2⟩

private lemma exists_five_lists_of_two_lists_aux
    {M₀ M₁ : Finset (Fin 5)} (hM₀ : #M₀ = 2) (hM₁ : #M₁ = 2)
    {ℱ : Finset (Finset (Fin 5))}
    (hℱ_sub : ℱ ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 2)
    (hℱ_card : #ℱ = 5) (hM₀_not : M₀ ∉ ℱ) (hM₁_not : M₁ ∉ ℱ) :
    ∃ (q₀ q₁ : Finset (Fin 5) → Fin 5 × Fin 5),
      (∀ L ∈ ℱ, q₀ L ∈ (L \ M₀) ×ˢ (M₀ \ L) ∧ q₁ L ∈ (L \ M₁) ×ˢ (M₁ \ L)) ∧
      Set.InjOn (fun L ↦ (q₀ L, q₁ L)) ℱ := by
  have hL_card : ∀ L ∈ ℱ, #L = 2 := fun L hL ↦ (Finset.mem_powersetCard.mp (hℱ_sub hL)).2
  let defP : Fin 5 × Fin 5 := (0, 0)
  let ℱ_A := ℱ.filter (fun L ↦ ¬ Disjoint L M₀)
  let ℱ_B := ℱ.filter (fun L ↦ Disjoint L M₀)
  have hU_AB : ℱ_A ∪ ℱ_B = ℱ := by
    ext L
    simp only [ℱ_A, ℱ_B, Finset.mem_union, Finset.mem_filter]
    by_cases hd : Disjoint L M₀ <;> simp [hd]
  have hd_AB : Disjoint ℱ_A ℱ_B := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum_AB : #ℱ_A + #ℱ_B = 5 := by
    rw [← Finset.card_union_of_disjoint hd_AB, hU_AB, hℱ_card]
  have hU_card : #(Finset.univ \ M₀) = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hM₀]
  have hB_sub_pow : ℱ_B ⊆ (Finset.univ \ M₀).powersetCard 2 := by
    intro B hB
    have hBf := Finset.mem_filter.mp hB
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hL_card B hBf.1⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hBf.2 hx⟩
  have hB_le : #ℱ_B ≤ 3 := by
    calc
      #ℱ_B ≤ #((Finset.univ \ M₀).powersetCard 2) := Finset.card_le_card hB_sub_pow
      _ = 3 := by rw [Finset.card_powersetCard, hU_card]; decide
  let q₀A : Finset (Fin 5) → Fin 5 × Fin 5 := fun L ↦ defaultValidPair L M₀ defP
  have hq₀A_mem : ∀ L ∈ ℱ, q₀A L ∈ (L \ M₀) ×ˢ (M₀ \ L) := fun L hL ↦
    defaultValidPair_mem defP ((hL_card L hL).trans hM₀.symm) (fun h ↦ hM₀_not (h ▸ hL))
  have hq₀A_inj : Set.InjOn q₀A ℱ_A := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h₁ := Finset.mem_filter.mp hL₁
    have h₂ := Finset.mem_filter.mp hL₂
    rw [eq_of_mem_validPairs_of_not_disjoint (hL_card L₁ h₁.1) hM₀ h₁.2 (hq₀A_mem L₁ h₁.1),
      eq_of_mem_validPairs_of_not_disjoint (hL_card L₂ h₂.1) hM₀ h₂.2
        (heq ▸ hq₀A_mem L₂ h₂.1)]
  let P₀ : Finset (Fin 5 × Fin 5) := (Finset.univ \ M₀) ×ˢ M₀
  have hP₀_card : #P₀ = 6 := by rw [Finset.card_product, hU_card, hM₀]
  let Used := ℱ_A.image q₀A
  have hUsed_sub : Used ⊆ P₀ := by
    intro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    have hm := Finset.mem_product.mp (hq₀A_mem L (Finset.mem_filter.mp hL).1)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hm.1).2⟩,
        (Finset.mem_sdiff.mp hm.2).1⟩
  have hUsed_card : #Used = #ℱ_A := Finset.card_image_of_injOn hq₀A_inj
  let Free := P₀ \ Used
  have hFree_sub : Free ⊆ P₀ := Finset.sdiff_subset
  have hFree_card : #Free = #ℱ_B + 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsed_sub, hP₀_card, hUsed_card]
    omega
  have hB_prod : ∀ B ∈ ℱ_B, B ×ˢ M₀ = (B \ M₀) ×ˢ (M₀ \ B) ∧ B ×ˢ M₀ ⊆ P₀ ∧ #(B ×ˢ M₀) = 4 := by
    intro B hB
    have hBf := Finset.mem_filter.mp hB
    have hsubU := (Finset.mem_powersetCard.mp (hB_sub_pow hB)).1
    refine ⟨?_, Finset.product_subset_product_left hsubU, ?_⟩
    · rw [Finset.sdiff_eq_self_of_disjoint hBf.2, Finset.sdiff_eq_self_of_disjoint hBf.2.symm]
    · rw [Finset.card_product, hL_card B hBf.1, hM₀]
  let q₁Def : Finset (Fin 5) → Fin 5 × Fin 5 := fun L ↦ defaultValidPair L M₁ defP
  have hq₁Def_mem : ∀ L ∈ ℱ, q₁Def L ∈ (L \ M₁) ×ˢ (M₁ \ L) := fun L hL ↦
    defaultValidPair_mem defP ((hL_card L hL).trans hM₁.symm) (fun h ↦ hM₁_not (h ▸ hL))
  -- Helper: whenever `q₀` alone is injective on `ℱ`, pairing with `q₁Def` finishes immediately.
  have finish_of_inj : ∀ q₀ : Finset (Fin 5) → Fin 5 × Fin 5,
      (∀ L ∈ ℱ, q₀ L ∈ (L \ M₀) ×ˢ (M₀ \ L)) → Set.InjOn q₀ ℱ →
      ∃ (q₀' q₁' : Finset (Fin 5) → Fin 5 × Fin 5),
        (∀ L ∈ ℱ, q₀' L ∈ (L \ M₀) ×ˢ (M₀ \ L) ∧ q₁' L ∈ (L \ M₁) ×ˢ (M₁ \ L)) ∧
        Set.InjOn (fun L ↦ (q₀' L, q₁' L)) ℱ := by
    intro q₀ hq₀ hinj
    refine ⟨q₀, q₁Def, fun L hL ↦ ⟨hq₀ L hL, hq₁Def_mem L hL⟩, ?_⟩
    intro L₁ hL₁ L₂ hL₂ heq
    exact hinj hL₁ hL₂ (congrArg Prod.fst heq)
  interval_cases hcardB : #ℱ_B
  · -- `#ℱ_B = 0`: `ℱ = ℱ_A`
    have hB_emp : ℱ_B = ∅ := Finset.card_eq_zero.mp hcardB
    have hA_eq : ℱ_A = ℱ := by simpa [hB_emp] using hU_AB
    exact finish_of_inj q₀A hq₀A_mem (hA_eq ▸ hq₀A_inj)
  · -- `#ℱ_B = 1`
    obtain ⟨B₁, hB₁_eq⟩ := Finset.card_eq_one.mp hcardB
    have hB₁_memB : B₁ ∈ ℱ_B := hB₁_eq ▸ Finset.mem_singleton_self B₁
    have hB₁_mem : B₁ ∈ ℱ := (Finset.mem_filter.mp hB₁_memB).1
    have hB₁_notA : B₁ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₁_memB
    let q₀ : Finset (Fin 5) → Fin 5 × Fin 5 := q₀A
    by_cases hcoll : q₀ B₁ ∈ Used
    · obtain ⟨Lstar, hLstarA, hq_eq⟩ := Finset.mem_image.mp hcoll
      have hLstar_mem : Lstar ∈ ℱ := (Finset.mem_filter.mp hLstarA).1
      have hBL_ne : B₁ ≠ Lstar := fun h ↦ hB₁_notA (h ▸ hLstarA)
      obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne⟩ := exists_ne_validPairs
        (hL_card B₁ hB₁_mem) (hL_card Lstar hLstar_mem) hM₁ hBL_ne
        (fun h ↦ hM₁_not (h ▸ hB₁_mem)) (fun h ↦ hM₁_not (h ▸ hLstar_mem))
      let q₁ : Finset (Fin 5) → Fin 5 × Fin 5 := fun L ↦
        if L = B₁ then r₁ else if L = Lstar then r₂ else q₁Def L
      refine ⟨q₀, q₁, fun L hL ↦ ⟨hq₀A_mem L hL, ?_⟩, ?_⟩
      · dsimp only [q₁]
        split_ifs with h1 h2
        · exact h1 ▸ hr₁
        · exact h2 ▸ hr₂
        · exact hq₁Def_mem L hL
      · intro L₁ hL₁ L₂ hL₂ heq
        have hq₀_eq : q₀ L₁ = q₀ L₂ := congrArg Prod.fst heq
        have hq₁_eq : q₁ L₁ = q₁ L₂ := congrArg Prod.snd heq
        have hmem_or : ∀ L ∈ ℱ, L ∈ ℱ_A ∨ L = B₁ := by
          intro L hL
          rcases Finset.mem_union.mp (hU_AB ▸ hL) with hLA | hLB
          · exact Or.inl hLA
          · exact Or.inr (Finset.mem_singleton.mp (hB₁_eq ▸ hLB))
        have hq₁_B₁ : q₁ B₁ = r₁ := by simp [q₁]
        have hq₁_Lstar : q₁ Lstar = r₂ := by simp [q₁, hBL_ne.symm]
        rcases hmem_or L₁ hL₁ with h₁A | h₁B <;> rcases hmem_or L₂ hL₂ with h₂A | h₂B
        · exact hq₀A_inj h₁A h₂A hq₀_eq
        · have hL₁_eq : L₁ = Lstar :=
            hq₀A_inj h₁A hLstarA (hq₀_eq.trans ((congrArg q₀ h₂B).trans hq_eq.symm))
          rw [hL₁_eq, h₂B, hq₁_Lstar, hq₁_B₁] at hq₁_eq
          exact absurd hq₁_eq.symm hr_ne
        · have hL₂_eq : L₂ = Lstar :=
            hq₀A_inj h₂A hLstarA (hq₀_eq.symm.trans ((congrArg q₀ h₁B).trans hq_eq.symm))
          rw [h₁B, hL₂_eq, hq₁_B₁, hq₁_Lstar] at hq₁_eq
          exact absurd hq₁_eq hr_ne
        · exact h₁B.trans h₂B.symm
    · refine finish_of_inj q₀ hq₀A_mem ?_
      intro L₁ hL₁ L₂ hL₂ heq
      have hmem_or : ∀ L ∈ ℱ, L ∈ ℱ_A ∨ L = B₁ := by
        intro L hL
        rcases Finset.mem_union.mp (hU_AB ▸ hL) with hLA | hLB
        · exact Or.inl hLA
        · exact Or.inr (Finset.mem_singleton.mp (hB₁_eq ▸ hLB))
      rcases hmem_or L₁ hL₁ with h₁A | rfl <;> rcases hmem_or L₂ hL₂ with h₂A | rfl
      · exact hq₀A_inj h₁A h₂A heq
      · exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hcoll
      · exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hcoll
      · rfl
  · -- `#ℱ_B = 2`
    obtain ⟨B₁, B₂, hB₁₂_ne, hB_eq⟩ := Finset.card_eq_two.mp hcardB
    have hB₁_memB : B₁ ∈ ℱ_B := hB_eq ▸ Finset.mem_insert_self _ _
    have hB₂_memB : B₂ ∈ ℱ_B := hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hpr₁ := hB_prod B₁ hB₁_memB
    have hpr₂ := hB_prod B₂ hB₂_memB
    have hX₁ : ((B₁ ×ˢ M₀) ∩ Free).Nonempty :=
      inter_nonempty_of_subset_of_card_gt hpr₁.2.1 hFree_sub (by omega)
    have hX₂ : ((B₂ ×ˢ M₀) ∩ Free).Nonempty :=
      inter_nonempty_of_subset_of_card_gt hpr₂.2.1 hFree_sub (by omega)
    have hU_eq : ((B₁ ×ˢ M₀) ∩ Free) ∪ ((B₂ ×ˢ M₀) ∩ Free) = Free := by
      rw [← Finset.union_inter_distrib_right, ← Finset.union_product]
      have hBU := union_eq_of_card_two_of_card_three hU_card
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₁_memB)).1
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₂_memB)).1
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₁_memB)).2
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₂_memB)).2 hB₁₂_ne
      rw [hBU]
      exact Finset.inter_eq_right.mpr hFree_sub
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := exists_ne_of_nonempty_of_two_le_card_union hX₁ hX₂
      (by rw [hU_eq]; omega)
    let q₀ : Finset (Fin 5) → Fin 5 × Fin 5 := fun L ↦
      if L = B₁ then p₁ else if L = B₂ then p₂ else q₀A L
    refine finish_of_inj q₀ ?_ ?_
    · intro L hL
      dsimp only [q₀]
      split_ifs with h1 h2
      · subst h1; rw [← hpr₁.1]; exact (Finset.mem_inter.mp hp₁).1
      · subst h2; rw [← hpr₂.1]; exact (Finset.mem_inter.mp hp₂).1
      · exact hq₀A_mem L hL
    · intro L₁ hL₁ L₂ hL₂ heq
      have hnotA₁ : B₁ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₁_memB
      have hnotA₂ : B₂ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₂_memB
      have hp₁_not : p₁ ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁).2).2
      have hp₂_not : p₂ ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₂).2).2
      have hmem_or : ∀ L ∈ ℱ, L ∈ ℱ_A ∨ L = B₁ ∨ L = B₂ := by
        intro L hL
        rcases Finset.mem_union.mp (hU_AB ▸ hL) with hLA | hLB
        · exact Or.inl hLA
        · rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hLB
          exact Or.inr hLB
      have hq₀_A : ∀ L ∈ ℱ_A, q₀ L = q₀A L := by
        intro L hLA
        have h1 : L ≠ B₁ := fun h ↦ hnotA₁ (h ▸ hLA)
        have h2 : L ≠ B₂ := fun h ↦ hnotA₂ (h ▸ hLA)
        simp [q₀, h1, h2]
      have hq₀_B₁ : q₀ B₁ = p₁ := by simp [q₀]
      have hq₀_B₂ : q₀ B₂ = p₂ := by simp [q₀, hB₁₂_ne.symm]
      rcases hmem_or L₁ hL₁ with h₁A | rfl | rfl <;>
      rcases hmem_or L₂ hL₂ with h₂A | rfl | rfl
      · rw [hq₀_A L₁ h₁A, hq₀_A L₂ h₂A] at heq; exact hq₀A_inj h₁A h₂A heq
      · rw [hq₀_A L₁ h₁A, hq₀_B₁] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hp₁_not
      · rw [hq₀_A L₁ h₁A, hq₀_B₂] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hp₂_not
      · rw [hq₀_B₁, hq₀_A L₂ h₂A] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hp₁_not
      · rfl
      · rw [hq₀_B₁, hq₀_B₂] at heq; exact absurd heq hp_ne
      · rw [hq₀_B₂, hq₀_A L₂ h₂A] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hp₂_not
      · rw [hq₀_B₂, hq₀_B₁] at heq; exact absurd heq.symm hp_ne
      · rfl
  · -- `#ℱ_B = 3`
    have hB_nonemp : ℱ_B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B₁, hB₁_memB⟩ := hB_nonemp
    have hcard_rem : #(ℱ_B \ {B₁}) = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hB₁_memB),
        hcardB, Finset.card_singleton]
    obtain ⟨B₂, B₃, hB₂₃_ne, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
    have hB₂_rem : B₂ ∈ ℱ_B \ {B₁} := hrem_eq ▸ Finset.mem_insert_self _ _
    have hB₃_rem : B₃ ∈ ℱ_B \ {B₁} :=
      hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hB₂_memB : B₂ ∈ ℱ_B := (Finset.mem_sdiff.mp hB₂_rem).1
    have hB₃_memB : B₃ ∈ ℱ_B := (Finset.mem_sdiff.mp hB₃_rem).1
    have hB₂₁_ne : B₂ ≠ B₁ := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hB₂_rem).2
    have hB₃₁_ne : B₃ ≠ B₁ := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hB₃_rem).2
    have hpr₁ := hB_prod B₁ hB₁_memB
    have hpr₂ := hB_prod B₂ hB₂_memB
    have hpr₃ := hB_prod B₃ hB₃_memB
    have hX₁ : ((B₁ ×ˢ M₀) ∩ Free).Nonempty :=
      inter_nonempty_of_subset_of_card_gt hpr₁.2.1 hFree_sub (by omega)
    obtain ⟨p₁, hp₁⟩ := hX₁
    let Free' := Free \ {p₁}
    have hFree'_sub : Free' ⊆ P₀ := Finset.sdiff_subset.trans hFree_sub
    have hFree'_card : #Free' = 3 := by
      rw [Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hp₁).2),
        hFree_card, Finset.card_singleton]
    have hX₂ : ((B₂ ×ˢ M₀) ∩ Free').Nonempty :=
      inter_nonempty_of_subset_of_card_gt hpr₂.2.1 hFree'_sub (by omega)
    have hX₃ : ((B₃ ×ˢ M₀) ∩ Free').Nonempty :=
      inter_nonempty_of_subset_of_card_gt hpr₃.2.1 hFree'_sub (by omega)
    have hU_eq : ((B₂ ×ˢ M₀) ∩ Free') ∪ ((B₃ ×ˢ M₀) ∩ Free') = Free' := by
      rw [← Finset.union_inter_distrib_right, ← Finset.union_product]
      have hBU := union_eq_of_card_two_of_card_three hU_card
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₂_memB)).1
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₃_memB)).1
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₂_memB)).2
        (Finset.mem_powersetCard.mp (hB_sub_pow hB₃_memB)).2 hB₂₃_ne
      rw [hBU]
      exact Finset.inter_eq_right.mpr hFree'_sub
    obtain ⟨p₂, hp₂, p₃, hp₃, hp₂₃_ne⟩ := exists_ne_of_nonempty_of_two_le_card_union hX₂ hX₃
      (by rw [hU_eq]; omega)
    let q₀ : Finset (Fin 5) → Fin 5 × Fin 5 := fun L ↦
      if L = B₁ then p₁ else if L = B₂ then p₂ else if L = B₃ then p₃ else q₀A L
    refine finish_of_inj q₀ ?_ ?_
    · intro L hL
      dsimp only [q₀]
      split_ifs with h1 h2 h3
      · subst h1; rw [← hpr₁.1]; exact (Finset.mem_inter.mp hp₁).1
      · subst h2; rw [← hpr₂.1]; exact (Finset.mem_inter.mp hp₂).1
      · subst h3; rw [← hpr₃.1]; exact (Finset.mem_inter.mp hp₃).1
      · exact hq₀A_mem L hL
    · intro L₁ hL₁ L₂ hL₂ heq
      have hnotA₁ : B₁ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₁_memB
      have hnotA₂ : B₂ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₂_memB
      have hnotA₃ : B₃ ∉ ℱ_A := Finset.disjoint_right.mp hd_AB hB₃_memB
      have hp₁_not : p₁ ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁).2).2
      have hp₂_sdiff := Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₂).2
      have hp₃_sdiff := Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₃).2
      have hp₂_not : p₂ ∉ Used := (Finset.mem_sdiff.mp hp₂_sdiff.1).2
      have hp₃_not : p₃ ∉ Used := (Finset.mem_sdiff.mp hp₃_sdiff.1).2
      have hp₂₁_ne : p₂ ≠ p₁ := Finset.mem_singleton.not.mp hp₂_sdiff.2
      have hp₃₁_ne : p₃ ≠ p₁ := Finset.mem_singleton.not.mp hp₃_sdiff.2
      have hmem_or : ∀ L ∈ ℱ, L ∈ ℱ_A ∨ L = B₁ ∨ L = B₂ ∨ L = B₃ := by
        intro L hL
        rcases Finset.mem_union.mp (hU_AB ▸ hL) with hLA | hLB
        · exact Or.inl hLA
        · by_cases h1 : L = B₁
          · exact Or.inr (Or.inl h1)
          · have hrem : L ∈ ℱ_B \ {B₁} :=
              Finset.mem_sdiff.mpr ⟨hLB, Finset.mem_singleton.not.mpr h1⟩
            rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hrem
            exact Or.inr (Or.inr hrem)
      have hq₀_A : ∀ L ∈ ℱ_A, q₀ L = q₀A L := by
        intro L hLA
        have h1 : L ≠ B₁ := fun h ↦ hnotA₁ (h ▸ hLA)
        have h2 : L ≠ B₂ := fun h ↦ hnotA₂ (h ▸ hLA)
        have h3 : L ≠ B₃ := fun h ↦ hnotA₃ (h ▸ hLA)
        simp [q₀, h1, h2, h3]
      have hq₀_B₁ : q₀ B₁ = p₁ := by simp [q₀]
      have hq₀_B₂ : q₀ B₂ = p₂ := by simp [q₀, hB₂₁_ne]
      have hq₀_B₃ : q₀ B₃ = p₃ := by simp [q₀, hB₃₁_ne, hB₂₃_ne.symm]
      rcases hmem_or L₁ hL₁ with h₁A | rfl | rfl | rfl <;>
      rcases hmem_or L₂ hL₂ with h₂A | rfl | rfl | rfl
      · rw [hq₀_A L₁ h₁A, hq₀_A L₂ h₂A] at heq; exact hq₀A_inj h₁A h₂A heq
      · rw [hq₀_A L₁ h₁A, hq₀_B₁] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hp₁_not
      · rw [hq₀_A L₁ h₁A, hq₀_B₂] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hp₂_not
      · rw [hq₀_A L₁ h₁A, hq₀_B₃] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem q₀A h₁A) hp₃_not
      · rw [hq₀_B₁, hq₀_A L₂ h₂A] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hp₁_not
      · rfl
      · rw [hq₀_B₁, hq₀_B₂] at heq; exact absurd heq.symm hp₂₁_ne
      · rw [hq₀_B₁, hq₀_B₃] at heq; exact absurd heq.symm hp₃₁_ne
      · rw [hq₀_B₂, hq₀_A L₂ h₂A] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hp₂_not
      · rw [hq₀_B₂, hq₀_B₁] at heq; exact absurd heq hp₂₁_ne
      · rfl
      · rw [hq₀_B₂, hq₀_B₃] at heq; exact absurd heq hp₂₃_ne
      · rw [hq₀_B₃, hq₀_A L₂ h₂A] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem q₀A h₂A) hp₃_not
      · rw [hq₀_B₃, hq₀_B₁] at heq; exact absurd heq hp₃₁_ne
      · rw [hq₀_B₃, hq₀_B₂] at heq; exact absurd heq.symm hp₂₃_ne
      · rfl

/-! ### Case 2 (`5 ≤ #S_lists ≤ 6`): `(3, 2)` partition and disjoint-list matching -/

private lemma partition_indep_of_inter_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ A : Finset V, #A = n → (∀ u ∈ A, #(G.neighborFinset u ∩ A) ≤ 1) →
      ∃ I₁ I₂ : Finset V, I₁ ∪ I₂ = A ∧ Disjoint I₁ I₂ ∧
        #I₁ ≤ (n + 1) / 2 ∧ #I₂ ≤ n / 2 ∧
        (∀ x ∈ I₁, ∀ y ∈ I₁, ¬ G.Adj x y) ∧ (∀ x ∈ I₂, ∀ y ∈ I₂, ¬ G.Adj x y) := by
  intro n
  refine Nat.strongRecOn n fun m ih A hcard hdeg ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨∅, ∅, by simp [hA], Finset.disjoint_empty_left _, by simp, by simp, by simp, by simp⟩
  · by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨{x}, ∅, by simp, Finset.disjoint_empty_right _, by simp, by simp, ?_, by simp⟩
      intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact G.loopless.irrefl x
    · have hm2 : 2 ≤ m := by omega
      have hpair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
          ∀ z ∈ A \ {x, y}, ¬ G.Adj x z ∧ ¬ G.Adj y z := by
        by_cases hadj : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y
        · obtain ⟨x, hx, y, hy, hxy⟩ := hadj
          refine ⟨x, hx, y, hy, hxy.ne, fun z hz ↦ ?_⟩
          have hz' := Finset.mem_sdiff.mp hz
          have hz_ne : z ≠ x ∧ z ≠ y := by
            rw [Finset.mem_insert, Finset.mem_singleton] at hz'
            push Not at hz'
            exact hz'.2
          refine ⟨fun hxz ↦ ?_, fun hyz ↦ ?_⟩
          · have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x ∩ A := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩,
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hz'.1⟩⟩
            have hle := (Finset.card_le_card hsub).trans (hdeg x hx)
            rw [Finset.card_pair hz_ne.2.symm] at hle
            omega
          · have hsub : ({x, z} : Finset V) ⊆ G.neighborFinset y ∩ A := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hx⟩,
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz, hz'.1⟩⟩
            have hle := (Finset.card_le_card hsub).trans (hdeg y hy)
            rw [Finset.card_pair hz_ne.1.symm] at hle
            omega
        · push Not at hadj
          obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
          exact ⟨x, hx, y, hy, hne, fun z hz ↦
            ⟨hadj x hx z (Finset.mem_sdiff.mp hz).1, hadj y hy z (Finset.mem_sdiff.mp hz).1⟩⟩
      obtain ⟨x, hx, y, hy, hxy_ne, hno_nbr⟩ := hpair
      let A' := A \ {x, y}
      have hxy_sub : ({x, y} : Finset V) ⊆ A := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩
      have hcard' : #A' = m - 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxy_sub, hcard, Finset.card_pair hxy_ne]
      have hdeg' : ∀ u ∈ A', #(G.neighborFinset u ∩ A') ≤ 1 := fun u hu ↦
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
          (hdeg u (Finset.mem_sdiff.mp hu).1)
      obtain ⟨J₁, J₂, hJU, hJd, hJc₁, hJc₂, hJi₁, hJi₂⟩ :=
        ih (m - 2) (by omega) A' hcard' hdeg'
      have hx_not : x ∉ A' := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp)
      have hy_not : y ∉ A' := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp)
      have hxJ₁ : x ∉ J₁ := fun h ↦ hx_not (hJU ▸ Finset.mem_union_left _ h)
      have hxJ₂ : x ∉ J₂ := fun h ↦ hx_not (hJU ▸ Finset.mem_union_right _ h)
      have hyJ₁ : y ∉ J₁ := fun h ↦ hy_not (hJU ▸ Finset.mem_union_left _ h)
      have hyJ₂ : y ∉ J₂ := fun h ↦ hy_not (hJU ▸ Finset.mem_union_right _ h)
      refine ⟨insert x J₁, insert y J₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | hz₁) | (rfl | hz₂))
          · exact hx
          · exact (Finset.mem_sdiff.mp (hJU ▸ Finset.mem_union_left _ hz₁)).1
          · exact hy
          · exact (Finset.mem_sdiff.mp (hJU ▸ Finset.mem_union_right _ hz₂)).1
        · intro hzA
          by_cases hzx : z = x
          · exact Or.inl (Or.inl hzx)
          · by_cases hzy : z = y
            · exact Or.inr (Or.inl hzy)
            · have hzA' : z ∈ A' := Finset.mem_sdiff.mpr ⟨hzA, by simp [hzx, hzy]⟩
              rcases Finset.mem_union.mp (hJU.symm ▸ hzA') with hz₁ | hz₂
              · exact Or.inl (Or.inr hz₁)
              · exact Or.inr (Or.inr hz₂)
      · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        exact ⟨by simp [hxy_ne, hxJ₂], hyJ₁, hJd⟩
      · rw [Finset.card_insert_of_notMem hxJ₁]; omega
      · rw [Finset.card_insert_of_notMem hyJ₂]; omega
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with ha_eq | ha₁ <;>
        rcases Finset.mem_insert.mp hb with hb_eq | hb₁
        · rw [ha_eq, hb_eq]; exact G.loopless.irrefl x
        · rw [ha_eq]; exact (hno_nbr b (hJU ▸ Finset.mem_union_left _ hb₁ : b ∈ A')).1
        · rw [hb_eq]
          exact fun h ↦ (hno_nbr a (hJU ▸ Finset.mem_union_left _ ha₁ : a ∈ A')).1 h.symm
        · exact hJi₁ a ha₁ b hb₁
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with ha_eq | ha₂ <;>
        rcases Finset.mem_insert.mp hb with hb_eq | hb₂
        · rw [ha_eq, hb_eq]; exact G.loopless.irrefl y
        · rw [ha_eq]; exact (hno_nbr b (hJU ▸ Finset.mem_union_right _ hb₂ : b ∈ A')).2
        · rw [hb_eq]; exact fun h ↦
            (hno_nbr a (hJU ▸ Finset.mem_union_right _ ha₂ : a ∈ A')).2 h.symm
        · exact hJi₂ a ha₂ b hb₂

private lemma seven_le_card_pair_union_disj_of_not_disjoint (A₁ A₂ : Finset (Fin 5))
    (h₁ : #A₁ = 2) (h₂ : #A₂ = 2) (hne : A₁ ≠ A₂) (hnd : ¬ Disjoint A₁ A₂) :
    7 ≤ #({A₁, A₂} ∪ (Finset.univ \ A₁).powersetCard 2 ∪ (Finset.univ \ A₂).powersetCard 2) := by
  let D₁ := (Finset.univ \ A₁).powersetCard 2
  let D₂ := (Finset.univ \ A₂).powersetCard 2
  obtain ⟨c, hc₁, hc₂⟩ := Finset.not_disjoint_iff.mp hnd
  have hcD₁ : #D₁ = 3 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h₁]
    decide
  have hcD₂ : #D₂ = 3 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h₂]
    decide
  have hD_inter : D₁ ∩ D₂ ⊆ (Finset.univ \ (A₁ ∪ A₂)).powersetCard 2 := by
    intro B hB
    have hB' := Finset.mem_inter.mp hB
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦ ?_⟩,
      (Finset.mem_powersetCard.mp hB'.1).2⟩
    rcases Finset.mem_union.mp hxU with hx₁ | hx₂
    · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB'.1).1 hx)).2 hx₁
    · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB'.2).1 hx)).2 hx₂
  have hU_ge3 : 3 ≤ #(A₁ ∪ A₂) := by
    by_contra! hlt
    have heq : A₁ = A₁ ∪ A₂ :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact hne (Finset.eq_of_subset_of_card_le (heq.symm ▸ Finset.subset_union_right)
      (by omega)).symm
  have hD_le1 : #(D₁ ∩ D₂) ≤ 1 := by
    calc
      #(D₁ ∩ D₂) ≤ #((Finset.univ \ (A₁ ∪ A₂)).powersetCard 2) := Finset.card_le_card hD_inter
      _ ≤ 1 := by
        rw [Finset.card_powersetCard]
        have hrem : #(Finset.univ \ (A₁ ∪ A₂)) ≤ 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        interval_cases #(Finset.univ \ (A₁ ∪ A₂)) <;> decide
  have hDU_ge5 : 5 ≤ #(D₁ ∪ D₂) := by
    have hu := Finset.card_union_add_card_inter D₁ D₂
    omega
  have hdisj_pair : Disjoint ({A₁, A₂} : Finset (Finset (Fin 5))) (D₁ ∪ D₂) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    refine ⟨?_, ?_⟩ <;> rw [Finset.mem_union] <;> push Not <;> constructor <;>
      intro hm <;> rw [Finset.mem_powersetCard] at hm
    · exact (Finset.mem_sdiff.mp (hm.1 hc₁)).2 hc₁
    · exact (Finset.mem_sdiff.mp (hm.1 hc₁)).2 hc₂
    · exact (Finset.mem_sdiff.mp (hm.1 hc₂)).2 hc₁
    · exact (Finset.mem_sdiff.mp (hm.1 hc₂)).2 hc₂
  rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hne]
  omega

private lemma six_le_card_pair_union_disj (A₁ A₂ : Finset (Fin 5))
    (h₁ : #A₁ = 2) (h₂ : #A₂ = 2) (hne : A₁ ≠ A₂) :
    6 ≤ #({A₁, A₂} ∪ (Finset.univ \ A₁).powersetCard 2 ∪ (Finset.univ \ A₂).powersetCard 2) := by
  by_cases hd : Disjoint A₁ A₂
  · let D₁ := (Finset.univ \ A₁).powersetCard 2
    let D₂ := (Finset.univ \ A₂).powersetCard 2
    have hcD₁ : #D₁ = 3 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h₁]
      decide
    have hcD₂ : #D₂ = 3 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h₂]
      decide
    have hU4 : #(A₁ ∪ A₂) = 4 := by rw [Finset.card_union_of_disjoint hd, h₁, h₂]
    have hD_emp : D₁ ∩ D₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hB' := Finset.mem_inter.mp hB
      have hsub : B ⊆ Finset.univ \ (A₁ ∪ A₂) := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦ by
          rcases Finset.mem_union.mp hxU with hx₁ | hx₂
          · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB'.1).1 hx)).2 hx₁
          · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB'.2).1 hx)).2 hx₂⟩
      have hle := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.mp hB'.1).2, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hU4] at hle
      omega
    have hDU6 : #(D₁ ∪ D₂) = 6 := by
      have hu := Finset.card_union_add_card_inter D₁ D₂
      rw [hD_emp, Finset.card_empty] at hu
      omega
    have hsub : D₁ ∪ D₂ ⊆ {A₁, A₂} ∪ D₁ ∪ D₂ := by
      rw [Finset.union_assoc]; exact Finset.subset_union_right
    exact hDU6 ▸ Finset.card_le_card hsub
  · have h7 := seven_le_card_pair_union_disj_of_not_disjoint A₁ A₂ h₁ h₂ hne hd
    omega

private lemma seven_le_card_pair_union_disj_of_common (A₁ A₂ M : Finset (Fin 5))
    (h₁ : #A₁ = 2) (h₂ : #A₂ = 2) (hne : A₁ ≠ A₂)
    (hM₁ : M ∈ (Finset.univ \ A₁).powersetCard 2)
    (hM₂ : M ∈ (Finset.univ \ A₂).powersetCard 2) :
    7 ≤ #({A₁, A₂} ∪ (Finset.univ \ A₁).powersetCard 2 ∪ (Finset.univ \ A₂).powersetCard 2) := by
  refine seven_le_card_pair_union_disj_of_not_disjoint A₁ A₂ h₁ h₂ hne fun hd ↦ ?_
  have hU4 : #(A₁ ∪ A₂) = 4 := by rw [Finset.card_union_of_disjoint hd, h₁, h₂]
  have hMsub : M ⊆ Finset.univ \ (A₁ ∪ A₂) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦ ?_⟩
    rcases Finset.mem_union.mp hxU with hx₁ | hx₂
    · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hM₁).1 hx)).2 hx₁
    · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hM₂).1 hx)).2 hx₂
  have hle := Finset.card_le_card hMsub
  rw [(Finset.mem_powersetCard.mp hM₁).2, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hU4] at hle
  omega

private lemma exists_disjoint_list_pairs {S_lists : Finset (Finset (Fin 5))}
    (hsub : S_lists ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 2)
    (h5 : 5 ≤ #S_lists) (h6 : #S_lists ≤ 6) :
    ∃ L₁ ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2 \ insert (rootList 5) S_lists,
    ∃ L₂ ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2 \ insert (rootList 5) S_lists,
      L₁ ≠ L₂ ∧ ∃ M₁ ∈ S_lists, ∃ M₂ ∈ S_lists, M₁ ≠ M₂ ∧
        Disjoint L₁ M₁ ∧ Disjoint L₂ M₂ := by
  let P₂ := (Finset.univ : Finset (Fin 5)).powersetCard 2
  have hP₂_card : #P₂ = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let C := P₂ \ S_lists
  have hC_card : #C ≤ 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hP₂_card]; omega
  let F := P₂ \ insert (rootList 5) S_lists
  have hF_sub_C : F ⊆ C := Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _)
  have hroot_mem : rootList 5 ∈ P₂ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_rootList 5⟩
  have hins_sub : insert (rootList 5) S_lists ⊆ P₂ :=
    Finset.insert_subset_iff.mpr ⟨hroot_mem, hsub⟩
  have hins_le : #(insert (rootList 5) S_lists) ≤ 7 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hF_ge3 : 3 ≤ #F := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hins_sub]; omega
  -- Cannot have TWO distinct elements of `F` with empty disjoint-`S_lists` neighbourhood
  have hnot_two_empty : ∀ A₁ ∈ F, ∀ A₂ ∈ F, A₁ ≠ A₂ →
      ((Finset.univ \ A₁).powersetCard 2 ∩ S_lists).Nonempty ∨
      ((Finset.univ \ A₂).powersetCard 2 ∩ S_lists).Nonempty := by
    intro A₁ hA₁ A₂ hA₂ hne
    by_contra! hboth
    have h₁_card : #A₁ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hA₁)).2
    have h₂_card : #A₂ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hA₂)).2
    let U := {A₁, A₂} ∪ (Finset.univ \ A₁).powersetCard 2 ∪ (Finset.univ \ A₂).powersetCard 2
    have hU_sub : U ⊆ C := by
      intro B hB
      rcases Finset.mem_union.mp hB with hB1 | hB2
      · rcases Finset.mem_union.mp hB1 with hpair | hd1
        · rcases Finset.mem_insert.mp hpair with rfl | hsingle
          · exact hF_sub_C hA₁
          · rw [Finset.mem_singleton.mp hsingle]; exact hF_sub_C hA₂
        · refine Finset.mem_sdiff.mpr ⟨?_, fun hBS ↦ ?_⟩
          · exact Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hd1).2⟩
          · exact Finset.notMem_empty B (hboth.1 ▸ Finset.mem_inter.mpr ⟨hd1, hBS⟩)
      · refine Finset.mem_sdiff.mpr ⟨?_, fun hBS ↦ ?_⟩
        · exact Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hB2).2⟩
        · exact Finset.notMem_empty B (hboth.2 ▸ Finset.mem_inter.mpr ⟨hB2, hBS⟩)
    have h6_le := six_le_card_pair_union_disj A₁ A₂ h₁_card h₂_card hne
    have hle5 := (Finset.card_le_card hU_sub).trans hC_card
    dsimp only [U] at hle5
    omega
  -- Pick 3 distinct elements in `F`, hence 2 distinct `L₁, L₂ ∈ F` with nonempty intersections
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hF_ge3
  obtain ⟨A₁, hA₁T⟩ := Finset.card_pos.mp (by omega : 0 < #T)
  have hT_rem : #(T \ {A₁}) = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hA₁T),
      hT_card, Finset.card_singleton]
  obtain ⟨A₂, A₃, hA₂₃_ne, hrem_eq⟩ := Finset.card_eq_two.mp hT_rem
  have hA₂_rem : A₂ ∈ T \ {A₁} := hrem_eq ▸ Finset.mem_insert_self _ _
  have hA₃_rem : A₃ ∈ T \ {A₁} :=
    hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hA₁F : A₁ ∈ F := hT_sub hA₁T
  have hA₂F : A₂ ∈ F := hT_sub (Finset.mem_sdiff.mp hA₂_rem).1
  have hA₃F : A₃ ∈ F := hT_sub (Finset.mem_sdiff.mp hA₃_rem).1
  have hA₁₂_ne : A₁ ≠ A₂ := fun h ↦
    Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hA₂_rem).2 h.symm
  have hA₁₃_ne : A₁ ≠ A₃ := fun h ↦
    Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hA₃_rem).2 h.symm
  have hexists_pair : ∃ L₁ ∈ F, ∃ L₂ ∈ F, L₁ ≠ L₂ ∧
      ((Finset.univ \ L₁).powersetCard 2 ∩ S_lists).Nonempty ∧
      ((Finset.univ \ L₂).powersetCard 2 ∩ S_lists).Nonempty := by
    by_cases h₁ : ((Finset.univ \ A₁).powersetCard 2 ∩ S_lists).Nonempty
    · rcases hnot_two_empty A₂ hA₂F A₃ hA₃F hA₂₃_ne with h₂ | h₃
      · exact ⟨A₁, hA₁F, A₂, hA₂F, hA₁₂_ne, h₁, h₂⟩
      · exact ⟨A₁, hA₁F, A₃, hA₃F, hA₁₃_ne, h₁, h₃⟩
    · have h₂ : ((Finset.univ \ A₂).powersetCard 2 ∩ S_lists).Nonempty :=
        (hnot_two_empty A₁ hA₁F A₂ hA₂F hA₁₂_ne).resolve_left h₁
      have h₃ : ((Finset.univ \ A₃).powersetCard 2 ∩ S_lists).Nonempty :=
        (hnot_two_empty A₁ hA₁F A₃ hA₃F hA₁₃_ne).resolve_left h₁
      exact ⟨A₂, hA₂F, A₃, hA₃F, hA₂₃_ne, h₂, h₃⟩
  obtain ⟨L₁, hL₁F, L₂, hL₂F, hL_ne, hX₁, hX₂⟩ := hexists_pair
  let X₁ := (Finset.univ \ L₁).powersetCard 2 ∩ S_lists
  let X₂ := (Finset.univ \ L₂).powersetCard 2 ∩ S_lists
  have hU_ge2 : 2 ≤ #(X₁ ∪ X₂) := by
    by_contra! hlt
    obtain ⟨M, hMX₁⟩ := hX₁
    have hUX_pos : 0 < #(X₁ ∪ X₂) :=
      Finset.card_pos.mpr ⟨M, Finset.mem_union_left _ hMX₁⟩
    have hUX_eq1 : #(X₁ ∪ X₂) = 1 := by omega
    obtain ⟨M₀, hU_eq⟩ := Finset.card_eq_one.mp hUX_eq1
    have hM_eq : M = M₀ := Finset.mem_singleton.mp (hU_eq ▸ Finset.mem_union_left _ hMX₁)
    rw [← hM_eq] at hU_eq
    have hM_in₁ : M ∈ (Finset.univ \ L₁).powersetCard 2 := (Finset.mem_inter.mp hMX₁).1
    obtain ⟨M', hM'X₂⟩ := hX₂
    have hM'_eq : M' = M := Finset.mem_singleton.mp (hU_eq ▸ Finset.mem_union_right _ hM'X₂)
    rw [hM'_eq] at hM'X₂
    have hM_in₂ : M ∈ (Finset.univ \ L₂).powersetCard 2 := (Finset.mem_inter.mp hM'X₂).1
    have hL₁_card : #L₁ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hL₁F)).2
    have hL₂_card : #L₂ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hL₂F)).2
    let W := {L₁, L₂} ∪ (Finset.univ \ L₁).powersetCard 2 ∪ (Finset.univ \ L₂).powersetCard 2
    have h7 := seven_le_card_pair_union_disj_of_common L₁ L₂ M hL₁_card hL₂_card hL_ne
      hM_in₁ hM_in₂
    have hW_sub : W \ {M} ⊆ C := by
      intro B hB
      have hB' := Finset.mem_sdiff.mp hB
      have hB_ne : B ≠ M := Finset.mem_singleton.not.mp hB'.2
      rcases Finset.mem_union.mp hB'.1 with hB1 | hB2
      · rcases Finset.mem_union.mp hB1 with hpair | hd1
        · rcases Finset.mem_insert.mp hpair with rfl | hsingle
          · exact hF_sub_C hL₁F
          · rw [Finset.mem_singleton.mp hsingle]; exact hF_sub_C hL₂F
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hd1).2⟩, fun hBS ↦ hB_ne ?_⟩
          exact Finset.mem_singleton.mp
            (hU_eq ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hd1, hBS⟩))
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hB2).2⟩, fun hBS ↦ hB_ne ?_⟩
        exact Finset.mem_singleton.mp
          (hU_eq ▸ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hB2, hBS⟩))
    have hWM_ge6 : 6 ≤ #(W \ {M}) := by
      have hle1 : #({M} ∩ W) ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      dsimp only [W] at hle1 ⊢
      rw [Finset.card_sdiff]
      omega
    have hle5 := (Finset.card_le_card hW_sub).trans hC_card
    dsimp only [W] at hWM_ge6 hle5
    omega
  obtain ⟨M₁, hM₁X, M₂, hM₂X, hM_ne⟩ :=
    exists_ne_of_nonempty_of_two_le_card_union hX₁ hX₂ hU_ge2
  have hdisj_of_mem : ∀ L M : Finset (Fin 5),
      M ∈ (Finset.univ \ L).powersetCard 2 → Disjoint L M := by
    intro L M hM
    rw [Finset.disjoint_right]
    intro x hxM
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hM).1 hxM)).2
  exact ⟨L₁, hL₁F, L₂, hL₂F, hL_ne,
    M₁, (Finset.mem_inter.mp hM₁X).2, M₂, (Finset.mem_inter.mp hM₂X).2, hM_ne,
    hdisj_of_mem L₁ M₁ (Finset.mem_inter.mp hM₁X).1,
    hdisj_of_mem L₂ M₂ (Finset.mem_inter.mp hM₂X).1⟩

/-! ### Stage extension and distinguishing type I chromatic index for `Δ ∈ {5, 6}` -/

/-- For `Δ ∈ {5, 6}`, `⌈2 * √Δ⌉₊ = 5`. -/
theorem ceil_two_sqrt_eq_five_of_five_or_six {Δ : ℕ} (h5 : 5 ≤ Δ) (h6 : Δ ≤ 6) :
    ⌈2 * Real.sqrt Δ⌉₊ = 5 := by
  rw [ceil_two_sqrt_eq_iff (by omega)]
  omega

/-- Every non-full `BFSState` with `5` colours on a connected graph of maximum degree
`Δ ∈ {5, 6}` admits a strict stage extension. -/
theorem BFSState.exists_step_of_maxDegree_five_or_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState G 5 w) (hG : G.Connected)
    (hΔ5 : 5 ≤ G.maxDegree) (hΔ6 : G.maxDegree ≤ 6) (hS : st.S ≠ Finset.univ) :
    ∃ st' : BFSState G 5 w, #st.S < #st'.S := by
  classical
  let slice := st.nextSlice hG hS
  have hA_le5 : #slice.A ≤ 5 := by have := slice.card_A_le; omega
  obtain ⟨u₀, hu₀⟩ := slice.A_nonempty
  have hNL_le6 : #slice.NL ≤ 6 := by
    have h1 := slice.card_NL_add_card_inter_A_le u₀ hu₀
    have h2 := G.degree_le_maxDegree u₀
    omega
  let S_lists : Finset (Finset (Fin 5)) := slice.NL.image st.L
  have hv_mem_lists : st.L slice.v ∈ S_lists := Finset.mem_image_of_mem st.L slice.v_mem_NL
  have hS_sub : S_lists ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
    intro M hM
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hM
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, st.card_L z (slice.NL_subset_S hz)⟩
  have hS_le_NL : #S_lists ≤ #slice.NL := Finset.card_image_le
  by_cases hcase : #S_lists ≤ 4
  · -- Case 1: `#S_lists ≤ 4`
    by_cases h1 : #S_lists = 1
    · -- Subcase 1.1: `S_lists = {st.L slice.v}`
      obtain ⟨M₀, hS_eq⟩ := Finset.card_eq_one.mp h1
      have hM₀_mem : M₀ ∈ S_lists := hS_eq ▸ Finset.mem_singleton_self M₀
      have hM₀_card : #M₀ = 2 := (Finset.mem_powersetCard.mp (hS_sub hM₀_mem)).2
      have hLz_eq : ∀ z ∈ slice.NL, st.L z = M₀ := fun z hz ↦
        Finset.mem_singleton.mp (hS_eq ▸ Finset.mem_image_of_mem st.L hz)
      obtain ⟨L_fn, p_fn, hL_inj, hp_inj, hprops⟩ := exists_five_lists_of_singleton hM₀_card
      have hcard_emb : #slice.A ≤ #(Finset.univ : Finset (Fin 5)) := by simpa using hA_le5
      let emb := (finsetInjOfCardLe hcard_emb).1
      have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hcard_emb).2
      let idxOf : V → Fin 5 := fun u ↦ if hu : u ∈ slice.A then (emb ⟨u, hu⟩).1 else 0
      have hidx_inj : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, idxOf u₁ = idxOf u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1' : idxOf u₁ = (emb ⟨u₁, hu₁⟩).1 := by simp [idxOf, hu₁]
        have h2' : idxOf u₂ = (emb ⟨u₂, hu₂⟩).1 := by simp [idxOf, hu₂]
        exact congrArg Subtype.val (hemb_inj (Subtype.ext (h1'.symm.trans (heq.trans h2'))))
      let L_A : V → Finset (Fin 5) := fun u ↦ L_fn (idxOf u)
      let c_out : V → V → Fin 5 := fun _ u ↦ (p_fn (idxOf u)).1
      let c_in : V → V → Fin 5 := fun u _ ↦ (p_fn (idxOf u)).2
      let st' := st.extendSimple slice (by omega) L_A c_out c_in
        (fun u _ ↦ (hprops (idxOf u)).1)
        (fun u _ ↦ (hprops (idxOf u)).2.1)
        (fun z hz u _ ↦ by rw [hLz_eq z hz]; exact (hprops (idxOf u)).2.2.1)
        (fun z hz u _ ↦ by rw [hLz_eq z hz]; exact (hprops (idxOf u)).2.2.2)
        (fun u₁ hu₁ u₂ hu₂ hadj heq ↦ hadj.ne (hidx_inj u₁ hu₁ u₂ hu₂ (hL_inj heq)))
        (fun u₁ hu₁ u₂ hu₂ hfix ↦ by
          have hv := hfix slice.v slice.v_mem_NL
          exact hidx_inj u₁ hu₁ u₂ hu₂ (hp_inj (Prod.ext hv.1 hv.2)))
      exact ⟨st', by rw [BFSState.extendSimple_S]; exact st.lt_card_extend_S slice⟩
    · -- Subcase 1.2: `2 ≤ #S_lists ≤ 4`
      have hS_pos : 0 < #S_lists := Finset.card_pos.mpr ⟨_, hv_mem_lists⟩
      have h2_le : 2 ≤ #S_lists := by omega
      obtain ⟨M₀, hM₀_mem, M₁, hM₁_mem, hMne⟩ := Finset.one_lt_card.mp (by omega : 1 < #S_lists)
      have hM₀_card : #M₀ = 2 := (Finset.mem_powersetCard.mp (hS_sub hM₀_mem)).2
      have hM₁_card : #M₁ = 2 := (Finset.mem_powersetCard.mp (hS_sub hM₁_mem)).2
      let P₂ := (Finset.univ : Finset (Fin 5)).powersetCard 2
      let F := P₂ \ insert (rootList 5) S_lists
      have hroot_mem : rootList 5 ∈ P₂ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_rootList 5⟩
      have hins_sub : insert (rootList 5) S_lists ⊆ P₂ :=
        Finset.insert_subset_iff.mpr ⟨hroot_mem, hS_sub⟩
      have hins_le5 : #(insert (rootList 5) S_lists) ≤ 5 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hF_ge5 : 5 ≤ #F := by
        have hP₂_card : #P₂ = 10 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hins_sub, hP₂_card]
        omega
      obtain ⟨ℱ, hℱ_subF, hℱ_card⟩ := Finset.exists_subset_card_eq hF_ge5
      have hℱ_sub : ℱ ⊆ P₂ := hℱ_subF.trans Finset.sdiff_subset
      have hnot_ℱ : ∀ M ∈ S_lists, M ∉ ℱ := fun M hM hMℱ ↦
        (Finset.mem_sdiff.mp (hℱ_subF hMℱ)).2 (Finset.mem_insert_of_mem hM)
      obtain ⟨q₀, q₁, hq_mem, hq_inj⟩ := exists_five_lists_of_two_lists_aux
        hM₀_card hM₁_card hℱ_sub hℱ_card (hnot_ℱ M₀ hM₀_mem) (hnot_ℱ M₁ hM₁_mem)
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.mem_image.mp hM₀_mem
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := Finset.mem_image.mp hM₁_mem
      have hz_ne : z₀ ≠ z₁ := fun h ↦ hMne (hz₀_eq.symm.trans ((congrArg st.L h).trans hz₁_eq))
      have hcard_emb : #slice.A ≤ #ℱ := by omega
      let emb := (finsetInjOfCardLe hcard_emb).1
      have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hcard_emb).2
      have hℱ_nonemp : ℱ.Nonempty := Finset.card_pos.mp (by omega)
      let L_A : V → Finset (Fin 5) := fun u ↦
        if hu : u ∈ slice.A then (emb ⟨u, hu⟩).1 else hℱ_nonemp.choose
      have hLA_mem : ∀ u ∈ slice.A, L_A u ∈ ℱ := by
        intro u hu
        have heq : L_A u = (emb ⟨u, hu⟩).1 := by simp [L_A, hu]
        exact heq ▸ (emb ⟨u, hu⟩).2
      have hLA_inj : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, L_A u₁ = L_A u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1' : L_A u₁ = (emb ⟨u₁, hu₁⟩).1 := by simp [L_A, hu₁]
        have h2' : L_A u₂ = (emb ⟨u₂, hu₂⟩).1 := by simp [L_A, hu₂]
        exact congrArg Subtype.val (hemb_inj (Subtype.ext (h1'.symm.trans (heq.trans h2'))))
      let pairFn : V → V → Fin 5 × Fin 5 := fun z u ↦
        if z = z₀ then q₀ (L_A u)
        else if z = z₁ then q₁ (L_A u)
        else defaultValidPair (L_A u) (st.L z) (0, 0)
      have hpair_mem : ∀ z ∈ slice.NL, ∀ u ∈ slice.A,
          pairFn z u ∈ (L_A u \ st.L z) ×ˢ (st.L z \ L_A u) := by
        intro z hz u hu
        dsimp only [pairFn]
        split_ifs with h0 h1
        · subst h0; rw [hz₀_eq]; exact (hq_mem (L_A u) (hLA_mem u hu)).1
        · subst h1; rw [hz₁_eq]; exact (hq_mem (L_A u) (hLA_mem u hu)).2
        · have hcardL : #(L_A u) = #(st.L z) :=
            (Finset.mem_powersetCard.mp (hℱ_sub (hLA_mem u hu))).2.trans
              (st.card_L z (slice.NL_subset_S hz)).symm
          have hneL : L_A u ≠ st.L z := fun h ↦
            hnot_ℱ (st.L z) (Finset.mem_image_of_mem st.L hz) (h ▸ hLA_mem u hu)
          exact defaultValidPair_mem (0, 0) hcardL hneL
      let st' := st.extendSimple slice (by omega) L_A
        (fun z u ↦ (pairFn z u).1) (fun u z ↦ (pairFn z u).2)
        (fun u hu ↦ (Finset.mem_powersetCard.mp (hℱ_sub (hLA_mem u hu))).2)
        (fun u hu heq ↦ (Finset.mem_sdiff.mp (hℱ_subF (hLA_mem u hu))).2
          (heq ▸ Finset.mem_insert_self _ _))
        (fun z hz u hu ↦ (Finset.mem_product.mp (hpair_mem z hz u hu)).1)
        (fun z hz u hu ↦ (Finset.mem_product.mp (hpair_mem z hz u hu)).2)
        (fun u₁ hu₁ u₂ hu₂ hadj heq ↦ hadj.ne (hLA_inj u₁ hu₁ u₂ hu₂ heq))
        (fun u₁ hu₁ u₂ hu₂ hfix ↦ by
          have hp0 := hfix z₀ hz₀
          have hp1 := hfix z₁ hz₁
          have hq0_eq : q₀ (L_A u₁) = q₀ (L_A u₂) := by
            have e1 : pairFn z₀ u₁ = q₀ (L_A u₁) := by simp [pairFn]
            have e2 : pairFn z₀ u₂ = q₀ (L_A u₂) := by simp [pairFn]
            exact e1.symm.trans ((Prod.ext hp0.1 hp0.2).trans e2)
          have hq1_eq : q₁ (L_A u₁) = q₁ (L_A u₂) := by
            have e1 : pairFn z₁ u₁ = q₁ (L_A u₁) := by simp [pairFn, hz_ne.symm]
            have e2 : pairFn z₁ u₂ = q₁ (L_A u₂) := by simp [pairFn, hz_ne.symm]
            exact e1.symm.trans ((Prod.ext hp1.1 hp1.2).trans e2)
          exact hLA_inj u₁ hu₁ u₂ hu₂
            (hq_inj (hLA_mem u₁ hu₁) (hLA_mem u₂ hu₂) (Prod.ext hq0_eq hq1_eq)))
      exact ⟨st', by rw [BFSState.extendSimple_S]; exact st.lt_card_extend_S slice⟩
  · -- Case 2: `5 ≤ #S_lists ≤ 6`
    have h5_lists : 5 ≤ #S_lists := by omega
    have h6_lists : #S_lists ≤ 6 := hS_le_NL.trans hNL_le6
    have hinter_le1 : ∀ u ∈ slice.A, #(G.neighborFinset u ∩ slice.A) ≤ 1 := by
      intro u hu
      have h1 := slice.card_NL_add_card_inter_A_le u hu
      have h2 := G.degree_le_maxDegree u
      omega
    obtain ⟨I₁, I₂, hIU, hIdisj, hI₁_le, hI₂_le, hI₁_ind, hI₂_ind⟩ :=
      partition_indep_of_inter_le_one G (#slice.A) slice.A rfl hinter_le1
    have hI₁_le3 : #I₁ ≤ 3 := by omega
    have hI₂_le2 : #I₂ ≤ 2 := by omega
    obtain ⟨L₁, hL₁F, L₂, hL₂F, hL₁₂_ne, M₁, hM₁S, M₂, hM₂S, hM₁₂_ne, hd₁, hd₂⟩ :=
      exists_disjoint_list_pairs hS_sub h5_lists h6_lists
    have hL₁_card : #L₁ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hL₁F)).2
    have hL₂_card : #L₂ = 2 := (Finset.mem_powersetCard.mp (Finset.sdiff_subset hL₂F)).2
    have hL₁_ne_root : L₁ ≠ rootList 5 :=
      fun h ↦ (Finset.mem_sdiff.mp hL₁F).2 (h ▸ Finset.mem_insert_self _ _)
    have hL₂_ne_root : L₂ ≠ rootList 5 :=
      fun h ↦ (Finset.mem_sdiff.mp hL₂F).2 (h ▸ Finset.mem_insert_self _ _)
    have hL₁_notS : L₁ ∉ S_lists :=
      fun h ↦ (Finset.mem_sdiff.mp hL₁F).2 (Finset.mem_insert_of_mem h)
    have hL₂_notS : L₂ ∉ S_lists :=
      fun h ↦ (Finset.mem_sdiff.mp hL₂F).2 (Finset.mem_insert_of_mem h)
    have hM₁_card : #M₁ = 2 := (Finset.mem_powersetCard.mp (hS_sub hM₁S)).2
    have hM₂_card : #M₂ = 2 := (Finset.mem_powersetCard.mp (hS_sub hM₂S)).2
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.mem_image.mp hM₁S
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := Finset.mem_image.mp hM₂S
    have hv₁₂_ne : v₁ ≠ v₂ := fun h ↦ hM₁₂_ne (hv₁_eq.symm.trans ((congrArg st.L h).trans hv₂_eq))
    let p₀ := defaultValidPair L₂ M₁ (0, 0)
    have hp₀_mem : p₀ ∈ (L₂ \ M₁) ×ˢ (M₁ \ L₂) :=
      defaultValidPair_mem (0, 0) (hL₂_card.trans hM₁_card.symm) (fun h ↦ hL₂_notS (h ▸ hM₁S))
    let p₁ := defaultValidPair L₁ M₂ (0, 0)
    have hp₁_mem : p₁ ∈ (L₁ \ M₂) ×ˢ (M₂ \ L₁) :=
      defaultValidPair_mem (0, 0) (hL₁_card.trans hM₂_card.symm) (fun h ↦ hL₁_notS (h ▸ hM₂S))
    let Q₁ := (L₁ ×ˢ M₁) \ {p₀}
    have hQ₁_ge3 : 3 ≤ #Q₁ := by
      have hprod4 : #(L₁ ×ˢ M₁) = 4 := by rw [Finset.card_product, hL₁_card, hM₁_card]
      have hle1 : #({p₀} ∩ (L₁ ×ˢ M₁)) ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      dsimp only [Q₁]
      rw [Finset.card_sdiff]
      omega
    let Q₂ := L₂ ×ˢ M₂
    have hQ₂_eq4 : #Q₂ = 4 := by rw [Finset.card_product, hL₂_card, hM₂_card]
    let emb₁ := (finsetInjOfCardLe (hI₁_le3.trans hQ₁_ge3)).1
    have hemb₁_inj : Function.Injective emb₁ := (finsetInjOfCardLe (hI₁_le3.trans hQ₁_ge3)).2
    let emb₂ := (finsetInjOfCardLe (by omega : #I₂ ≤ #Q₂)).1
    have hemb₂_inj : Function.Injective emb₂ := (finsetInjOfCardLe (by omega : #I₂ ≤ #Q₂)).2
    let L_A : V → Finset (Fin 5) := fun u ↦ if u ∈ I₁ then L₁ else L₂
    let pairFn : V → V → Fin 5 × Fin 5 := fun z u ↦
      if z = v₁ then
        if hu : u ∈ I₁ then (emb₁ ⟨u, hu⟩).1 else p₀
      else if z = v₂ then
        if hu : u ∈ I₂ then (emb₂ ⟨u, hu⟩).1 else p₁
      else defaultValidPair (L_A u) (st.L z) (0, 0)
    have hLA_card : ∀ u ∈ slice.A, #(L_A u) = 2 := by
      intro u _; dsimp only [L_A]; split_ifs <;> assumption
    have hLA_notS : ∀ u ∈ slice.A, L_A u ∉ S_lists := by
      intro u _; dsimp only [L_A]; split_ifs <;> assumption
    have hpair_mem : ∀ z ∈ slice.NL, ∀ u ∈ slice.A,
        pairFn z u ∈ (L_A u \ st.L z) ×ˢ (st.L z \ L_A u) := by
      intro z hz u hu
      dsimp only [pairFn]
      split_ifs with hz1 hu1 hz2 hu2
      · subst hz1
        have hLA_eq : L_A u = L₁ := ite_eq_left_iff.mpr fun h ↦ absurd hu1 h
        rw [hLA_eq, hv₁_eq, Finset.sdiff_eq_self_of_disjoint hd₁,
          Finset.sdiff_eq_self_of_disjoint hd₁.symm]
        exact (Finset.mem_sdiff.mp (emb₁ ⟨u, hu1⟩).2).1
      · subst hz1
        have hLA_eq : L_A u = L₂ := ite_eq_right_iff.mpr fun h ↦ absurd h hu1
        rw [hLA_eq, hv₁_eq]
        exact hp₀_mem
      · subst hz2
        have hnot1 : u ∉ I₁ := Finset.disjoint_right.mp hIdisj hu2
        have hLA_eq : L_A u = L₂ := ite_eq_right_iff.mpr fun h ↦ absurd h hnot1
        rw [hLA_eq, hv₂_eq, Finset.sdiff_eq_self_of_disjoint hd₂,
          Finset.sdiff_eq_self_of_disjoint hd₂.symm]
        exact (emb₂ ⟨u, hu2⟩).2
      · subst hz2
        have hin1 : u ∈ I₁ := (Finset.mem_union.mp (hIU ▸ hu)).resolve_right hu2
        have hLA_eq : L_A u = L₁ := ite_eq_left_iff.mpr fun h ↦ absurd hin1 h
        rw [hLA_eq, hv₂_eq]
        exact hp₁_mem
      · have hcardL : #(L_A u) = #(st.L z) :=
          (hLA_card u hu).trans (st.card_L z (slice.NL_subset_S hz)).symm
        have hneL : L_A u ≠ st.L z := fun h ↦
          hLA_notS u hu (h ▸ Finset.mem_image_of_mem st.L hz)
        exact defaultValidPair_mem (0, 0) hcardL hneL
    let st' := st.extendSimple slice (by omega) L_A
      (fun z u ↦ (pairFn z u).1) (fun u z ↦ (pairFn z u).2)
      hLA_card
      (fun u _ ↦ by dsimp only [L_A]; split_ifs; exacts [hL₁_ne_root, hL₂_ne_root])
      (fun z hz u hu ↦ (Finset.mem_product.mp (hpair_mem z hz u hu)).1)
      (fun z hz u hu ↦ (Finset.mem_product.mp (hpair_mem z hz u hu)).2)
      (fun u₁ hu₁ u₂ hu₂ hadj ↦ by
        dsimp only [L_A]
        split_ifs with h1 h2 h2
        · exact absurd hadj (hI₁_ind u₁ h1 u₂ h2)
        · exact hL₁₂_ne
        · exact hL₁₂_ne.symm
        · have hi₁ : u₁ ∈ I₂ := (Finset.mem_union.mp (hIU ▸ hu₁)).resolve_left h1
          have hi₂ : u₂ ∈ I₂ := (Finset.mem_union.mp (hIU ▸ hu₂)).resolve_left h2
          exact absurd hadj (hI₂_ind u₁ hi₁ u₂ hi₂))
      (fun u₁ hu₁ u₂ hu₂ hfix ↦ by
        have hp_v1 := hfix v₁ hv₁
        have heq1 : pairFn v₁ u₁ = pairFn v₁ u₂ := Prod.ext hp_v1.1 hp_v1.2
        by_cases h1 : u₁ ∈ I₁ <;> by_cases h2 : u₂ ∈ I₁
        · have e1 : pairFn v₁ u₁ = (emb₁ ⟨u₁, h1⟩).1 := by simp [pairFn, h1]
          have e2 : pairFn v₁ u₂ = (emb₁ ⟨u₂, h2⟩).1 := by simp [pairFn, h2]
          exact congrArg Subtype.val
            (hemb₁_inj (Subtype.ext (e1.symm.trans (heq1.trans e2))))
        · have e1 : pairFn v₁ u₁ = (emb₁ ⟨u₁, h1⟩).1 := by simp [pairFn, h1]
          have e2 : pairFn v₁ u₂ = p₀ := by simp [pairFn, h2]
          have hne_p₀ : (emb₁ ⟨u₁, h1⟩).1 ≠ p₀ :=
            Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (emb₁ ⟨u₁, h1⟩).2).2
          exact absurd (e1.symm.trans (heq1.trans e2)) hne_p₀
        · have e1 : pairFn v₁ u₁ = p₀ := by simp [pairFn, h1]
          have e2 : pairFn v₁ u₂ = (emb₁ ⟨u₂, h2⟩).1 := by simp [pairFn, h2]
          have hne_p₀ : (emb₁ ⟨u₂, h2⟩).1 ≠ p₀ :=
            Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (emb₁ ⟨u₂, h2⟩).2).2
          exact absurd (e2.symm.trans (heq1.symm.trans e1)) hne_p₀
        · have hi₁ : u₁ ∈ I₂ := (Finset.mem_union.mp (hIU ▸ hu₁)).resolve_left h1
          have hi₂ : u₂ ∈ I₂ := (Finset.mem_union.mp (hIU ▸ hu₂)).resolve_left h2
          have hp_v2 := hfix v₂ hv₂
          have heq2 : pairFn v₂ u₁ = pairFn v₂ u₂ := Prod.ext hp_v2.1 hp_v2.2
          have e1 : pairFn v₂ u₁ = (emb₂ ⟨u₁, hi₁⟩).1 := by simp [pairFn, hv₁₂_ne.symm, hi₁]
          have e2 : pairFn v₂ u₂ = (emb₂ ⟨u₂, hi₂⟩).1 := by simp [pairFn, hv₁₂_ne.symm, hi₂]
          exact congrArg Subtype.val
            (hemb₂_inj (Subtype.ext (e1.symm.trans (heq2.trans e2)))))
    exact ⟨st', by rw [BFSState.extendSimple_S]; exact st.lt_card_extend_S slice⟩

/-- Every finite connected simple graph `G` with `5 ≤ G.maxDegree` and `G.maxDegree ≤ 6` admits a
distinguishing type I `5`-arc-colouring on `G.toDigraph`. -/
theorem distTypeIArcColorable_five_of_maxDegree_five_or_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hΔ5 : 5 ≤ G.maxDegree) (hΔ6 : G.maxDegree ≤ 6) :
    G.toDigraph.DistTypeIArcColorable 5 := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  exact (BFSState.init G hw.symm (k := 5) (by omega) (by omega)
    (by omega)).distTypeIArcColorable_of_step
    fun st hS ↦ st.exists_step_of_maxDegree_five_or_six hG hΔ5 hΔ6 hS

/-- Upper bound `χ'_{D_{1,2}}(G.toDigraph) ≤ ⌈2 * √(G.maxDegree)⌉₊` for every finite connected
simple graph of maximum degree `Δ ∈ {5, 6}`. -/
theorem distTypeIArcChromaticIndex_le_of_maxDegree_five_or_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hΔ5 : 5 ≤ G.maxDegree) (hΔ6 : G.maxDegree ≤ 6) :
    G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  have hc : G.toDigraph.DistTypeIArcColorable ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
    rw [ceil_two_sqrt_eq_five_of_five_or_six hΔ5 hΔ6]
    exact distTypeIArcColorable_five_of_maxDegree_five_or_six G hG hΔ5 hΔ6
  exact (Digraph.distTypeIArcChromaticIndex_le_iff ⟨_, hc⟩).mpr hc

end Papers.arxiv_2506_13979
