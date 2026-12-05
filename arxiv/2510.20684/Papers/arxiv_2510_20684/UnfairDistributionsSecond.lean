module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20684.UnfairDistributions

import Mathlib.Tactic

/-!
# Distinguished-Block Decomposition and Generalized Bell Enumeration

Combinatorial proof of the distinguished-block identity for unfair distributions and the resulting
combinatorial interpretation of Corcino's generalized Bell polynomials in *Higher Order $r$-Dowling
polynomials* (`arXiv:2510.20684`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.unfairDistributionDistinguishedSubsetEquiv`,
  `Papers.arxiv_2510_20684.unfairDistributionDistinguishedEquiv`: explicit bijections decomposing
  a pair `(d, B)` of an unfair distribution `d` and a distinguished ordinary block
  `B ∈ d.blocks.parts` into its complementary subset `S = Finset.univ \ B` of size
  `j ∈ [k - 1, n)`, the open-compartment choices inside `B`, and a restricted unfair distribution on
  `Fin j` with `k - 1` ordinary blocks.
- `Papers.arxiv_2510_20684.card_unfairDistribution_mul_eq_sum`,
  `Papers.arxiv_2510_20684.cast_card_unfairDistribution_mul_eq_sum`,
  `Papers.arxiv_2510_20684.card_unfairDistribution_mul_eq_mul_genStirling`: combinatorial
  identities counting `(d, B)` in two ways and matching `mul_genStirling_eq_sum`.
- `Papers.arxiv_2510_20684.isEmpty_coloredUnfairDistribution_of_gt`,
  `Papers.arxiv_2510_20684.card_sigma_coloredUnfairDistribution`,
  `Papers.arxiv_2510_20684.card_sigma_coloredUnfairDistribution_nondeg`: combinatorial
  interpretation of `genBell` via colored unfair distributions across `0 ≤ k ≤ n`.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`):
- Section 2 (`\label{UnfairD2}`, `Dowling.tex:317-323`):
  `unfairDistributionDistinguishedSubsetEquiv`, `unfairDistributionDistinguishedEquiv`,
  `card_unfairDistribution_mul_eq_sum`, `cast_card_unfairDistribution_mul_eq_sum`,
  `card_unfairDistribution_mul_eq_mul_genStirling`.
- Section 2 (`Dowling.tex:181-193, 293-310, 325`):
  `isEmpty_coloredUnfairDistribution_of_gt`, `card_sigma_coloredUnfairDistribution`,
  `card_sigma_coloredUnfairDistribution_nondeg`.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset

/-! ### Subset order-isomorphism and transport helpers -/

private lemma unfair_ext₂ {n k α m r : ℕ} {d₁ d₂ : UnfairDistribution n k α m r}
    (hsp : d₁.special = d₂.special) (hbl : d₁.blocks.parts = d₂.blocks.parts)
    (hspc : ∀ b (h₁ : b ∈ d₁.special) (h₂ : b ∈ d₂.special),
      (d₁.specialChoice b h₁ : ℕ) = (d₂.specialChoice b h₂ : ℕ))
    (hord : ∀ B (hB₁ : B ∈ d₁.blocks.parts) (hB₂ : B ∈ d₂.blocks.parts) b (hb₁ : b ∈ B)
      (hb₂ : b ∈ B) (hm₁ : B.min' (d₁.blocks.nonempty_of_mem_parts hB₁) < b)
      (hm₂ : B.min' (d₂.blocks.nonempty_of_mem_parts hB₂) < b),
      (d₁.ordinaryChoice B hB₁ b hb₁ hm₁ : ℕ) = (d₂.ordinaryChoice B hB₂ b hb₂ hm₂ : ℕ)) :
    d₁ = d₂ :=
  ColoredUnfairDistribution.ext hsp hbl (fun _ _ _ ↦ Subsingleton.elim _ _) hspc hord

private lemma ordinaryChoice_congr₂ {n k α m r : ℕ} (d : UnfairDistribution n k α m r)
    {B₁ B₂ : Finset (Fin n)} (hB : B₁ = B₂) (hB₁ : B₁ ∈ d.blocks.parts)
    (hB₂ : B₂ ∈ d.blocks.parts) {b₁ b₂ : Fin n} (hb : b₁ = b₂) (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂)
    (hm₁ : B₁.min' (d.blocks.nonempty_of_mem_parts hB₁) < b₁)
    (hm₂ : B₂.min' (d.blocks.nonempty_of_mem_parts hB₂) < b₂) :
    (d.ordinaryChoice B₁ hB₁ b₁ hb₁ hm₁ : ℕ) = (d.ordinaryChoice B₂ hB₂ b₂ hb₂ hm₂ : ℕ) := by
  subst hB; subst hb; rfl

private lemma specialChoice_congr₂ {n k α m r : ℕ} (d : UnfairDistribution n k α m r)
    {b₁ b₂ : Fin n} (hb : b₁ = b₂) (h₁ : b₁ ∈ d.special) (h₂ : b₂ ∈ d.special) :
    (d.specialChoice b₁ h₁ : ℕ) = (d.specialChoice b₂ h₂ : ℕ) := by
  subst hb; rfl

private lemma min'_congr {γ : Type*} [LinearOrder γ] {s₁ s₂ : Finset γ} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.min' h₁ = s₂.min' h₂ := by
  subst h; rfl

private lemma card_univ_sdiff₂ {n : ℕ} (s : Finset (Fin n)) : #(Finset.univ \ s) = n - #s := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private def valSub {n : ℕ} (S : Finset (Fin n)) (x : Fin #S) : Fin n :=
  (S.orderIsoOfFin rfl x).1

private lemma valSub_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin #S) : valSub S x ∈ S :=
  (S.orderIsoOfFin rfl x).2

private lemma valSub_strictMono {n : ℕ} (S : Finset (Fin n)) : StrictMono (valSub S) :=
  fun _ _ h ↦ (S.orderIsoOfFin rfl).strictMono h

private lemma valSub_injective {n : ℕ} (S : Finset (Fin n)) : Function.Injective (valSub S) :=
  (valSub_strictMono S).injective

private lemma valSub_lt_iff {n : ℕ} {S : Finset (Fin n)} {x y : Fin #S} :
    valSub S x < valSub S y ↔ x < y :=
  (valSub_strictMono S).lt_iff_lt

private def valSubEmb {n : ℕ} (S : Finset (Fin n)) : Fin #S ↪ Fin n :=
  ⟨valSub S, valSub_injective S⟩

private def pullElem {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) : Fin #S :=
  (S.orderIsoOfFin rfl).symm ⟨a, ha⟩

private lemma valSub_pullElem {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) :
    valSub S (pullElem ha) = a :=
  congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)

private lemma pullElem_valSub {n : ℕ} (S : Finset (Fin n)) (x : Fin #S) :
    pullElem (valSub_mem S x) = x :=
  (S.orderIsoOfFin rfl).symm_apply_apply x

private def pullSub {n : ℕ} (S t : Finset (Fin n)) : Finset (Fin #S) :=
  Finset.univ.filter fun x ↦ valSub S x ∈ t

private def pushSub {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S)) : Finset (Fin n) :=
  u.map (valSubEmb S)

private lemma mem_pullSub {n : ℕ} {S t : Finset (Fin n)} {x : Fin #S} :
    x ∈ pullSub S t ↔ valSub S x ∈ t := by
  simp [pullSub]

private lemma mem_pushSub {n : ℕ} {S : Finset (Fin n)} {u : Finset (Fin #S)} {a : Fin n} :
    a ∈ pushSub S u ↔ ∃ x ∈ u, valSub S x = a := by
  simp [pushSub, valSubEmb]

private lemma pushSub_subset {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S)) :
    pushSub S u ⊆ S := by
  intro a ha; obtain ⟨x, _, rfl⟩ := mem_pushSub.mp ha; exact valSub_mem S x

private lemma pullSub_pushSub {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S)) :
    pullSub S (pushSub S u) = u := by
  ext x; simp [pullSub, pushSub, valSubEmb]

private lemma pushSub_pullSub_of_subset {n : ℕ} {S t : Finset (Fin n)} (ht : t ⊆ S) :
    pushSub S (pullSub S t) = t := by
  ext a; simp only [mem_pushSub, mem_pullSub]
  exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx,
    fun ha ↦ ⟨pullElem (ht ha), by rwa [valSub_pullElem], valSub_pullElem (ht ha)⟩⟩

private lemma pushSub_sdiff_univ {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S)) :
    S \ pushSub S u = pushSub S (Finset.univ \ u) := by
  ext a; simp only [Finset.mem_sdiff, mem_pushSub, Finset.mem_univ, true_and]
  refine ⟨fun ⟨haS, hna⟩ ↦
    ⟨pullElem haS, fun hu ↦ hna ⟨_, hu, valSub_pullElem haS⟩, valSub_pullElem haS⟩, ?_⟩
  rintro ⟨x, hxu, rfl⟩
  exact ⟨valSub_mem S x, fun ⟨y, hyu, hyx⟩ ↦ hxu ((valSub_injective S hyx) ▸ hyu)⟩

private lemma card_filter_lt_pullSub {n : ℕ} {S t : Finset (Fin n)} (ht : t ⊆ S) (x : Fin #S) :
    #((pullSub S t).filter (· < x)) = #(t.filter (· < valSub S x)) := by
  have hmap : ((pullSub S t).filter (· < x)).map (valSubEmb S) = t.filter (· < valSub S x) := by
    ext a; simp only [Finset.mem_map, Finset.mem_filter, mem_pullSub, valSubEmb,
      Function.Embedding.coeFn_mk]
    refine ⟨by rintro ⟨y, ⟨hyt, hyx⟩, rfl⟩; exact ⟨hyt, valSub_strictMono S hyx⟩, ?_⟩
    rintro ⟨hat, hax⟩
    exact ⟨pullElem (ht hat), ⟨by rwa [valSub_pullElem],
      valSub_lt_iff.mp (by rwa [valSub_pullElem])⟩, valSub_pullElem (ht hat)⟩
  rw [← hmap, Finset.card_map]

private lemma card_filter_lt_pushSub {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S))
    (x : Fin #S) : #((pushSub S u).filter (· < valSub S x)) = #(u.filter (· < x)) := by
  rw [← card_filter_lt_pullSub (pushSub_subset S u), pullSub_pushSub]

private lemma card_filter_lt_pushSub_pullElem {n : ℕ} {S : Finset (Fin n)} (u : Finset (Fin #S))
    {b : Fin n} (hbS : b ∈ S) :
    #((pushSub S u).filter (· < b)) = #(u.filter (· < pullElem hbS)) := by
  have h := card_filter_lt_pushSub S u (pullElem hbS)
  rwa [valSub_pullElem] at h

private lemma min'_pushSub {n : ℕ} (S : Finset (Fin n)) {u : Finset (Fin #S)}
    (hu : u.Nonempty) (hu' : (pushSub S u).Nonempty) :
    (pushSub S u).min' hu' = valSub S (u.min' hu) := by
  refine le_antisymm (Finset.min'_le _ _ (mem_pushSub.mpr ⟨u.min' hu, u.min'_mem hu, rfl⟩)) ?_
  refine Finset.le_min' _ _ _ fun a ha ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_pushSub.mp ha
  exact (valSub_strictMono S).monotone (u.min'_le y hy)

private lemma valSub_min'_pullSub {n : ℕ} {S t : Finset (Fin n)} (ht : t ⊆ S)
    (ht_ne : t.Nonempty) (hp_ne : (pullSub S t).Nonempty) :
    valSub S ((pullSub S t).min' hp_ne) = t.min' ht_ne := by
  have hpush_ne : (pushSub S (pullSub S t)).Nonempty := by
    rwa [pushSub_pullSub_of_subset ht]
  rw [← min'_pushSub S hp_ne hpush_ne]
  exact min'_congr (pushSub_pullSub_of_subset ht) _ _

/-! ### Distinguished block order-isomorphism on `B \ {min' B}` -/

private lemma complSub_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : #S < n) :
    (Finset.univ \ S).Nonempty := by
  rw [← Finset.card_pos, card_univ_sdiff₂]; omega

private lemma card_erase_min'_compl {n : ℕ} {S : Finset (Fin n)}
    (hne : (Finset.univ \ S).Nonempty) :
    #((Finset.univ \ S).erase ((Finset.univ \ S).min' hne)) = n - #S - 1 := by
  rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne), card_univ_sdiff₂]

private def eraseMinIso {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) : Fin M ≃o ↥(B.erase (B.min' hBne)) :=
  (B.erase (B.min' hBne)).orderIsoOfFin hM

private lemma eraseMinIso_mem {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) (i : Fin M) : (eraseMinIso hBne hM i).1 ∈ B :=
  Finset.mem_of_mem_erase (eraseMinIso hBne hM i).2

private lemma min'_lt_eraseMinIso {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) (i : Fin M) :
    B.min' hBne < (eraseMinIso hBne hM i).1 := by
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp (eraseMinIso hBne hM i).2
  exact lt_of_le_of_ne (B.min'_le _ hb) hne.symm

private lemma card_filter_lt_eraseMinIso {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) (i : Fin M) :
    #(B.filter (· < (eraseMinIso hBne hM i).1)) = i.1 + 1 := by
  let m₀ := B.min' hBne
  let E := B.erase m₀
  let b := (eraseMinIso hBne hM i).1
  have hsplit : B.filter (· < b) = insert m₀ (E.filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, E, Finset.mem_erase]
    refine ⟨fun ⟨hxB, hxb⟩ ↦ ?_, ?_⟩
    · rcases eq_or_ne x m₀ with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hne, hxB⟩, hxb⟩
    · rintro (rfl | ⟨⟨_, hxB⟩, hxb⟩)
      · exact ⟨B.min'_mem hBne, min'_lt_eraseMinIso hBne hM i⟩
      · exact ⟨hxB, hxb⟩
  have hm₀_not : m₀ ∉ E.filter (· < b) :=
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  let emb : Fin M ↪ Fin n :=
    ⟨fun j ↦ (eraseMinIso hBne hM j).1,
      fun j₁ j₂ h ↦ (eraseMinIso hBne hM).injective (Subtype.ext h)⟩
  have hmap : (Finset.Iio i).map emb = E.filter (· < b) := by
    ext x; simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_filter, emb]
    refine ⟨by rintro ⟨j, hji, rfl⟩
               exact ⟨(eraseMinIso hBne hM j).2, (eraseMinIso hBne hM).strictMono hji⟩, ?_⟩
    rintro ⟨hxE, hxb⟩
    refine ⟨(eraseMinIso hBne hM).symm ⟨x, hxE⟩, ?_,
      congrArg Subtype.val ((eraseMinIso hBne hM).apply_symm_apply ⟨x, hxE⟩)⟩
    exact (eraseMinIso hBne hM).lt_iff_lt.mp
      (by simpa [b] using (show (⟨x, hxE⟩ : ↥E) < eraseMinIso hBne hM i from hxb))
  rw [hsplit, Finset.card_insert_of_notMem hm₀_not, ← hmap, Finset.card_map, Fin.card_Iio]

private def eraseMinIdx {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) {b : Fin n} (hb : b ∈ B) (hm : B.min' hBne < b) : Fin M :=
  (eraseMinIso hBne hM).symm ⟨b, Finset.mem_erase.mpr ⟨hm.ne', hb⟩⟩

private lemma eraseMinIso_eraseMinIdx {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) {b : Fin n} (hb : b ∈ B) (hm : B.min' hBne < b) :
    (eraseMinIso hBne hM (eraseMinIdx hBne hM hb hm)).1 = b :=
  congrArg Subtype.val ((eraseMinIso hBne hM).apply_symm_apply _)

private lemma eraseMinIdx_eraseMinIso {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty) {M : ℕ}
    (hM : #(B.erase (B.min' hBne)) = M) (i : Fin M) :
    eraseMinIdx hBne hM (eraseMinIso_mem hBne hM i) (min'_lt_eraseMinIso hBne hM i) = i :=
  (eraseMinIso hBne hM).symm_apply_apply i

private lemma card_filter_lt_of_eraseMinIdx {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty)
    {M : ℕ} (hM : #(B.erase (B.min' hBne)) = M) {b : Fin n} (hb : b ∈ B) (hm : B.min' hBne < b) :
    #(B.filter (· < b)) = (eraseMinIdx hBne hM hb hm).1 + 1 := by
  have h := card_filter_lt_eraseMinIso hBne hM (eraseMinIdx hBne hM hb hm)
  rwa [eraseMinIso_eraseMinIdx] at h

/-! ### Partition transport and fixed-subset fiber equivalence -/

private lemma special_subset_of_compl_mem_parts {n k α m r : ℕ}
    {d : UnfairDistribution n k α m r} {S : Finset (Fin n)}
    (hB₀ : Finset.univ \ S ∈ d.blocks.parts) : d.special ⊆ S := by
  intro a ha
  by_contra haS
  exact (Finset.mem_sdiff.mp (d.blocks.le hB₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩))).2 ha

private lemma part_subset_of_mem_erase_compl {n k α m r : ℕ}
    {d : UnfairDistribution n k α m r} {S D : Finset (Fin n)}
    (hB₀ : Finset.univ \ S ∈ d.blocks.parts) (hD : D ∈ d.blocks.parts.erase (Finset.univ \ S)) :
    D ⊆ S := by
  obtain ⟨hDne, hDP⟩ := Finset.mem_erase.mp hD
  intro a haD
  by_contra haS
  exact Finset.disjoint_left.mp (d.blocks.disjoint hDP hB₀ hDne) haD
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩)

private lemma mem_Ico_of_compl_mem_parts {n k α m r : ℕ} (hk : 1 ≤ k)
    {d : UnfairDistribution n k α m r} {S : Finset (Fin n)}
    (hB₀ : Finset.univ \ S ∈ d.blocks.parts) : #S ∈ Finset.Ico (k - 1) n := by
  have hS_le : #S ≤ n := by simpa using Finset.card_le_univ S
  have hcompl_pos : 0 < #(Finset.univ \ S) :=
    Finset.card_pos.mpr (d.blocks.nonempty_of_mem_parts hB₀)
  rw [card_univ_sdiff₂] at hcompl_pos
  have hS_lt : #S < n := by omega
  have hsum : #(Finset.univ \ S) + ∑ D ∈ d.blocks.parts.erase (Finset.univ \ S), #D =
      n - #d.special := by
    rw [Finset.add_sum_erase _ _ hB₀, d.blocks.sum_card_parts, card_univ_sdiff₂]
  have hk_le : k - 1 ≤ ∑ D ∈ d.blocks.parts.erase (Finset.univ \ S), #D := by
    calc k - 1 = #(d.blocks.parts.erase (Finset.univ \ S)) := by
          rw [Finset.card_erase_of_mem hB₀, d.blocks_card]
      _ = ∑ _D ∈ d.blocks.parts.erase (Finset.univ \ S), 1 := by simp
      _ ≤ ∑ D ∈ d.blocks.parts.erase (Finset.univ \ S), #D :=
          Finset.sum_le_sum fun D hD ↦
            Finset.card_pos.mpr (d.blocks.nonempty_of_mem_parts (Finset.mem_of_mem_erase hD))
  rw [card_univ_sdiff₂] at hsum
  exact Finset.mem_Ico.mpr ⟨by omega, hS_lt⟩

private def pushSubEmb {n : ℕ} (S : Finset (Fin n)) : Finset (Fin #S) ↪ Finset (Fin n) :=
  ⟨pushSub S, Finset.map_injective (valSubEmb S)⟩

@[simp] private lemma pushSubEmb_apply {n : ℕ} (S : Finset (Fin n)) (u : Finset (Fin #S)) :
    pushSubEmb S u = pushSub S u := rfl

private def pushSubPartition {n : ℕ} (S : Finset (Fin n)) {u : Finset (Fin #S)}
    (P : Finpartition u) : Finpartition (pushSub S u) where
  parts := P.parts.map (pushSubEmb S)
  supIndep := Set.PairwiseDisjoint.supIndep fun A hA B hB hne ↦ by
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, pushSubEmb_apply] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩; rcases hB with ⟨B₀, hB₀, rfl⟩
    refine Finset.disjoint_left.mpr fun z hzA hzB ↦ ?_
    obtain ⟨x, hxA, rfl⟩ := mem_pushSub.mp hzA; obtain ⟨y, hyB, hxy⟩ := mem_pushSub.mp hzB
    obtain rfl := valSub_injective S hxy
    exact Finset.disjoint_left.mp
      (P.disjoint hA₀ hB₀ fun h ↦ hne (congrArg (pushSub S) h)) hxA hyB
  sup_parts := by
    ext a; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_map,
      pushSubEmb_apply]
    exact ⟨by rintro ⟨_, ⟨A₀, hA₀, rfl⟩, hmem⟩; obtain ⟨x, hxA, rfl⟩ := mem_pushSub.mp hmem
              exact mem_pushSub.mpr ⟨x, P.le hA₀ hxA, rfl⟩,
      fun ha ↦ (let ⟨x, hxu, hxa⟩ := mem_pushSub.mp ha; let ⟨A₀, hA₀, hxA⟩ := P.exists_mem hxu
        ⟨pushSub S A₀, ⟨A₀, hA₀, rfl⟩, mem_pushSub.mpr ⟨x, hxA, hxa⟩⟩)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_map, pushSubEmb_apply]
    rintro ⟨A₀, hA₀, hemp⟩
    exact P.empty_notMem_parts (Finset.map_eq_empty.mp hemp ▸ hA₀)

private lemma mem_parts_pushSubPartition {n : ℕ} (S : Finset (Fin n)) {u : Finset (Fin #S)}
    (P : Finpartition u) {B : Finset (Fin n)} :
    B ∈ (pushSubPartition S P).parts ↔ ∃ u₀ ∈ P.parts, pushSub S u₀ = B := by
  simp only [pushSubPartition, Finset.mem_map, pushSubEmb_apply]

private lemma compl_notMem_pushSubPartition {n : ℕ} {S : Finset (Fin n)} {u : Finset (Fin #S)}
    (P : Finpartition u) : Finset.univ \ S ∉ (pushSubPartition S P).parts := by
  rw [mem_parts_pushSubPartition]
  rintro ⟨u₀, hu₀, heq⟩
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hu₀
  have hin : valSub S x ∈ Finset.univ \ S := heq ▸ mem_pushSub.mpr ⟨x, hx, rfl⟩
  exact (Finset.mem_sdiff.mp hin).2 (valSub_mem S x)

private def pullSubBlocks {n k α m r : ℕ} {S : Finset (Fin n)}
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts) :
    Finpartition (Finset.univ \ pullSub S d.special) where
  parts := (d.blocks.parts.erase (Finset.univ \ S)).image (pullSub S)
  supIndep := Set.PairwiseDisjoint.supIndep fun A hA B hB hne ↦ by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
    rcases hA with ⟨D₁, hD₁, rfl⟩; rcases hB with ⟨D₂, hD₂, rfl⟩
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp
        (d.blocks.disjoint (Finset.mem_of_mem_erase hD₁) (Finset.mem_of_mem_erase hD₂)
          (fun h ↦ hne (congrArg (pullSub S) h)))
        (mem_pullSub.mp hx₁) (mem_pullSub.mp hx₂)
  sup_parts := by
    ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_univ, true_and, mem_pullSub, Finset.mem_erase]
    refine ⟨by rintro ⟨_, ⟨D, ⟨_, hDP⟩, rfl⟩, hxD⟩
               exact (Finset.mem_sdiff.mp (d.blocks.le hDP (mem_pullSub.mp hxD))).2,
      fun hnot_sp ↦ ?_⟩
    obtain ⟨D, hDP, hxD⟩ :=
      d.blocks.exists_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_sp⟩)
    have hDne : D ≠ Finset.univ \ S := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ hxD)).2 (valSub_mem S x)
    exact ⟨pullSub S D, ⟨D, ⟨hDne, hDP⟩, rfl⟩, mem_pullSub.mpr hxD⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨D, hD, hemp⟩
    obtain ⟨a, ha⟩ := d.blocks.nonempty_of_mem_parts (Finset.mem_of_mem_erase hD)
    have hDS := part_subset_of_mem_erase_compl hB₀ hD
    have : a ∈ pushSub S (pullSub S D) := (pushSub_pullSub_of_subset hDS).symm ▸ ha
    rw [hemp] at this; simp [pushSub] at this

private lemma card_pullSubBlocks {n k α m r : ℕ} {S : Finset (Fin n)}
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts) :
    #(pullSubBlocks d hB₀).parts = k - 1 := by
  have hinj : Set.InjOn (pullSub S)
      ((d.blocks.parts.erase (Finset.univ \ S) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) :=
    fun D₁ hD₁ D₂ hD₂ heq ↦ by
      rw [← pushSub_pullSub_of_subset (part_subset_of_mem_erase_compl hB₀ (Finset.mem_coe.mp hD₁)),
        ← pushSub_pullSub_of_subset (part_subset_of_mem_erase_compl hB₀ (Finset.mem_coe.mp hD₂)),
        heq]
  dsimp only [pullSubBlocks]
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hB₀, d.blocks_card]

private lemma pushSub_mem_erase_of_mem_pullSubBlocks {n k α m r : ℕ} {S : Finset (Fin n)}
    {d : UnfairDistribution n k α m r} (hB₀ : Finset.univ \ S ∈ d.blocks.parts)
    {u : Finset (Fin #S)} (hu : u ∈ (pullSubBlocks d hB₀).parts) :
    pushSub S u ∈ d.blocks.parts.erase (Finset.univ \ S) := by
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hu
  rwa [pushSub_pullSub_of_subset (part_subset_of_mem_erase_compl hB₀ hD)]

private def toChoices {n k α m r : ℕ} {S : Finset (Fin n)} (hS : #S ∈ Finset.Ico (k - 1) n)
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts)
    (i : Fin (n - #S - 1)) : Fin (m - (i.1 + 1) * α) :=
  let hBne := complSub_nonempty (Finset.mem_Ico.mp hS).2
  let hM := card_erase_min'_compl hBne
  let b := (eraseMinIso hBne hM i).1
  Fin.cast (by rw [card_filter_lt_eraseMinIso hBne hM i])
    (d.ordinaryChoice (Finset.univ \ S) hB₀ b (eraseMinIso_mem hBne hM i)
      (min'_lt_eraseMinIso hBne hM i))

private lemma toChoices_val {n k α m r : ℕ} {S : Finset (Fin n)} (hS : #S ∈ Finset.Ico (k - 1) n)
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts)
    (i : Fin (n - #S - 1)) :
    (toChoices hS d hB₀ i : ℕ) =
      (d.ordinaryChoice (Finset.univ \ S) hB₀
        (eraseMinIso (complSub_nonempty (Finset.mem_Ico.mp hS).2)
          (card_erase_min'_compl (complSub_nonempty (Finset.mem_Ico.mp hS).2)) i).1
        (eraseMinIso_mem _ _ i) (min'_lt_eraseMinIso _ _ i) : ℕ) := by
  dsimp only [toChoices]; rw [Fin.val_cast]

private def toSubDist {n k α m r : ℕ} {S : Finset (Fin n)}
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts) :
    UnfairDistribution #S (k - 1) α m r :=
  let bl₀ := pullSubBlocks d hB₀
  { special := pullSub S d.special
    blocks := bl₀
    blocks_card := card_pullSubBlocks d hB₀
    color := fun _ _ ↦ 0
    specialChoice := fun x hx ↦
      Fin.cast (by rw [card_filter_lt_pullSub (special_subset_of_compl_mem_parts hB₀) x])
        (d.specialChoice (valSub S x) (mem_pullSub.mp hx))
    ordinaryChoice := fun u hu x hx hm_u ↦
      have hD_er := pushSub_mem_erase_of_mem_pullSubBlocks hB₀ hu
      have hD : pushSub S u ∈ d.blocks.parts := Finset.mem_of_mem_erase hD_er
      have hx_push : valSub S x ∈ pushSub S u := mem_pushSub.mpr ⟨x, hx, rfl⟩
      have hm_push : (pushSub S u).min' (d.blocks.nonempty_of_mem_parts hD) < valSub S x := by
        rw [min'_pushSub S (bl₀.nonempty_of_mem_parts hu) (d.blocks.nonempty_of_mem_parts hD)]
        exact valSub_strictMono S hm_u
      Fin.cast (by rw [card_filter_lt_pushSub])
        (d.ordinaryChoice (pushSub S u) hD (valSub S x) hx_push hm_push) }

private lemma toSubDist_sc {n k α m r : ℕ} {S : Finset (Fin n)}
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts)
    {x : Fin #S} (hx : x ∈ (toSubDist d hB₀).special) (hvx : valSub S x ∈ d.special) :
    ((toSubDist d hB₀).specialChoice x hx : ℕ) = (d.specialChoice (valSub S x) hvx : ℕ) := by
  dsimp only [toSubDist]; rw [Fin.val_cast]

private lemma toSubDist_oc {n k α m r : ℕ} {S : Finset (Fin n)}
    (d : UnfairDistribution n k α m r) (hB₀ : Finset.univ \ S ∈ d.blocks.parts)
    {u : Finset (Fin #S)} (hu : u ∈ (toSubDist d hB₀).blocks.parts)
    (hD : pushSub S u ∈ d.blocks.parts) {x : Fin #S} (hx : x ∈ u)
    (hvx : valSub S x ∈ pushSub S u)
    (hm_u : u.min' ((toSubDist d hB₀).blocks.nonempty_of_mem_parts hu) < x)
    (hm_D : (pushSub S u).min' (d.blocks.nonempty_of_mem_parts hD) < valSub S x) :
    ((toSubDist d hB₀).ordinaryChoice u hu x hx hm_u : ℕ) =
      (d.ordinaryChoice (pushSub S u) hD (valSub S x) hvx hm_D : ℕ) := by
  dsimp only [toSubDist]; rw [Fin.val_cast]

private def invDist {n k α m r : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : #S ∈ Finset.Ico (k - 1) n)
    (ch : ∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α))
    (d₀ : UnfairDistribution #S (k - 1) α m r) :
    {d : UnfairDistribution n k α m r // Finset.univ \ S ∈ d.blocks.parts} :=
  let hBne := complSub_nonempty (Finset.mem_Ico.mp hS).2
  let hM := card_erase_min'_compl hBne
  let sp := pushSub S d₀.special
  have hdisj : Disjoint (S \ sp) (Finset.univ \ S) :=
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
      (Finset.mem_sdiff.mp ha₂).2 (Finset.mem_sdiff.mp ha₁).1
  have hsup : (S \ sp) ⊔ (Finset.univ \ S) = Finset.univ \ sp := by
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨?_, fun hnsp ↦ if haS : a ∈ S then Or.inl ⟨haS, hnsp⟩ else Or.inr haS⟩
    rintro (⟨_, hnsp⟩ | haS)
    · exact hnsp
    · exact fun hsp ↦ haS (pushSub_subset S d₀.special hsp)
  let bl := ((pushSubPartition S d₀.blocks).copy (pushSub_sdiff_univ S d₀.special).symm).extend
    (Finset.nonempty_iff_ne_empty.mp hBne) hdisj hsup
  have hmem_compl : Finset.univ \ S ∈ bl.parts := by
    dsimp only [bl]; rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _
  ⟨{ special := sp
     blocks := bl
     blocks_card := by
       dsimp only [bl]
       rw [Finpartition.card_extend, Finpartition.copy_parts]
       dsimp only [pushSubPartition]
       rw [Finset.card_map, d₀.blocks_card, Nat.sub_add_cancel hk]
     color := fun _ _ ↦ 0
     specialChoice := fun b hb ↦
       have hbS : b ∈ S := pushSub_subset S d₀.special hb
       have hpull : pullElem hbS ∈ d₀.special := by
         rw [← pullSub_pushSub S d₀.special]; exact mem_pullSub.mpr (by rwa [valSub_pullElem])
       Fin.cast (by dsimp only [sp]; rw [card_filter_lt_pushSub_pullElem])
         (d₀.specialChoice (pullElem hbS) hpull)
     ordinaryChoice := fun B hB b hb hm_lt ↦
       if hB_eq : B = Finset.univ \ S then
         have hb_c : b ∈ Finset.univ \ S := hB_eq ▸ hb
         have hm_c : (Finset.univ \ S).min' hBne < b := by
           rw [← min'_congr hB_eq (bl.nonempty_of_mem_parts hB) hBne]; exact hm_lt
         Fin.cast (by subst hB_eq; rw [card_filter_lt_of_eraseMinIdx hBne hM hb_c hm_c])
           (ch (eraseMinIdx hBne hM hb_c hm_c))
       else
         have hB_push : B ∈ (pushSubPartition S d₀.blocks).parts := by
           dsimp only [bl] at hB
           rw [Finpartition.extend_parts, Finpartition.copy_parts] at hB
           exact (Finset.mem_insert.mp hB).resolve_left hB_eq
         have hBS : B ⊆ S := by
           obtain ⟨u₀, _, rfl⟩ := (mem_parts_pushSubPartition S d₀.blocks).mp hB_push
           exact pushSub_subset S u₀
         have hbS : b ∈ S := hBS hb
         have hu₀ : pullSub S B ∈ d₀.blocks.parts := by
           obtain ⟨u₀, hu₀, rfl⟩ := (mem_parts_pushSubPartition S d₀.blocks).mp hB_push
           rwa [pullSub_pushSub]
         have hx : pullElem hbS ∈ pullSub S B :=
           mem_pullSub.mpr (by rwa [valSub_pullElem])
         have hm_u : (pullSub S B).min' (d₀.blocks.nonempty_of_mem_parts hu₀) < pullElem hbS :=
           valSub_lt_iff.mp (by
             rw [valSub_pullElem, valSub_min'_pullSub hBS (bl.nonempty_of_mem_parts hB)]
             exact hm_lt)
         Fin.cast (by rw [card_filter_lt_pullSub hBS (pullElem hbS), valSub_pullElem])
           (d₀.ordinaryChoice (pullSub S B) hu₀ (pullElem hbS) hx hm_u) },
   hmem_compl⟩

private lemma invDist_parts {n k α m r : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : #S ∈ Finset.Ico (k - 1) n)
    (ch : ∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α))
    (d₀ : UnfairDistribution #S (k - 1) α m r) :
    (invDist hk hS ch d₀).1.blocks.parts =
      insert (Finset.univ \ S) (pushSubPartition S d₀.blocks).parts := by
  dsimp only [invDist]; rw [Finpartition.extend_parts, Finpartition.copy_parts]

private lemma invDist_sc {n k α m r : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : #S ∈ Finset.Ico (k - 1) n)
    (ch : ∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α))
    (d₀ : UnfairDistribution #S (k - 1) α m r) {b : Fin n}
    (hb : b ∈ (invDist hk hS ch d₀).1.special) (hbS : b ∈ S) (hpull : pullElem hbS ∈ d₀.special) :
    ((invDist hk hS ch d₀).1.specialChoice b hb : ℕ) =
      (d₀.specialChoice (pullElem hbS) hpull : ℕ) :=
  by dsimp only [invDist]; rw [Fin.val_cast]

private lemma invDist_oc_compl {n k α m r : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : #S ∈ Finset.Ico (k - 1) n)
    (ch : ∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α))
    (d₀ : UnfairDistribution #S (k - 1) α m r)
    (hB : Finset.univ \ S ∈ (invDist hk hS ch d₀).1.blocks.parts)
    {b : Fin n} (hb : b ∈ Finset.univ \ S)
    (hm : (Finset.univ \ S).min' ((invDist hk hS ch d₀).1.blocks.nonempty_of_mem_parts hB) < b) :
    ((invDist hk hS ch d₀).1.ordinaryChoice (Finset.univ \ S) hB b hb hm : ℕ) =
      (ch (eraseMinIdx (complSub_nonempty (Finset.mem_Ico.mp hS).2)
        (card_erase_min'_compl (complSub_nonempty (Finset.mem_Ico.mp hS).2)) hb hm) : ℕ) := by
  dsimp only [invDist]; rw [dite_eq_left rfl, Fin.val_cast]

private lemma invDist_oc_sub {n k α m r : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hS : #S ∈ Finset.Ico (k - 1) n)
    (ch : ∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α))
    (d₀ : UnfairDistribution #S (k - 1) α m r)
    {B : Finset (Fin n)} (hB : B ∈ (invDist hk hS ch d₀).1.blocks.parts)
    (hBne : B ≠ Finset.univ \ S) (hu₀ : pullSub S B ∈ d₀.blocks.parts)
    {b : Fin n} (hb : b ∈ B) (hbS : b ∈ S) (hx : pullElem hbS ∈ pullSub S B)
    (hm : B.min' ((invDist hk hS ch d₀).1.blocks.nonempty_of_mem_parts hB) < b)
    (hm_u : (pullSub S B).min' (d₀.blocks.nonempty_of_mem_parts hu₀) < pullElem hbS) :
    ((invDist hk hS ch d₀).1.ordinaryChoice B hB b hb hm : ℕ) =
      (d₀.ordinaryChoice (pullSub S B) hu₀ (pullElem hbS) hx hm_u : ℕ) := by
  dsimp only [invDist]; rw [dite_eq_right hBne, Fin.val_cast]

private def distinguishedFiberEquiv {n k α m r : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n))
    (hS : #S ∈ Finset.Ico (k - 1) n) :
    {d : UnfairDistribution n k α m r // Finset.univ \ S ∈ d.blocks.parts} ≃
      (∀ i : Fin (n - #S - 1), Fin (m - (i.1 + 1) * α)) ×
        UnfairDistribution #S (k - 1) α m r where
  toFun p := (toChoices hS p.1 p.2, toSubDist p.1 p.2)
  invFun q := invDist hk hS q.1 q.2
  left_inv := by
    rintro ⟨d, hB₀⟩
    refine Subtype.ext (unfair_ext₂
      (pushSub_pullSub_of_subset (special_subset_of_compl_mem_parts hB₀)) ?_ ?_ ?_)
    · rw [invDist_parts]; ext B
      simp only [Finset.mem_insert, mem_parts_pushSubPartition, toSubDist, pullSubBlocks,
        Finset.mem_image]
      refine ⟨?_, fun hB ↦ ?_⟩
      · rintro (rfl | ⟨_, ⟨D, hD, rfl⟩, rfl⟩)
        · exact hB₀
        · rw [pushSub_pullSub_of_subset (part_subset_of_mem_erase_compl hB₀ hD)]
          exact Finset.mem_of_mem_erase hD
      · rcases eq_or_ne B (Finset.univ \ S) with rfl | hne
        · exact Or.inl rfl
        · have hBer : B ∈ d.blocks.parts.erase (Finset.univ \ S) := Finset.mem_erase.mpr ⟨hne, hB⟩
          exact Or.inr ⟨pullSub S B, ⟨B, hBer, rfl⟩,
            pushSub_pullSub_of_subset (part_subset_of_mem_erase_compl hB₀ hBer)⟩
    · intro b hb₁ hb₂
      have hbS : b ∈ S := special_subset_of_compl_mem_parts hB₀ hb₂
      have hpull : pullElem hbS ∈ (toSubDist d hB₀).special :=
        mem_pullSub.mpr (by rwa [valSub_pullElem])
      rw [invDist_sc hk hS _ _ hb₁ hbS hpull,
        toSubDist_sc d hB₀ hpull (by rwa [valSub_pullElem])]
      exact specialChoice_congr₂ d (valSub_pullElem hbS) _ hb₂
    · intro B hB₁ hB₂ b hb₁ hb₂ hm₁ hm₂
      rcases eq_or_ne B (Finset.univ \ S) with rfl | hBne
      · rw [invDist_oc_compl hk hS _ _ hB₁ hb₁ hm₁, toChoices_val]
        exact ordinaryChoice_congr₂ d rfl _ hB₂ (eraseMinIso_eraseMinIdx _ _ _ _) _ hb₂ _ hm₂
      · have hBer : B ∈ d.blocks.parts.erase (Finset.univ \ S) := Finset.mem_erase.mpr ⟨hBne, hB₂⟩
        have hBS := part_subset_of_mem_erase_compl hB₀ hBer
        have hbS : b ∈ S := hBS hb₂
        have hu₀ : pullSub S B ∈ (toSubDist d hB₀).blocks.parts := Finset.mem_image_of_mem _ hBer
        have hx : pullElem hbS ∈ pullSub S B := mem_pullSub.mpr (by rwa [valSub_pullElem])
        have hm_u : (pullSub S B).min' ((toSubDist d hB₀).blocks.nonempty_of_mem_parts hu₀) <
            pullElem hbS :=
          valSub_lt_iff.mp (by
            rw [valSub_pullElem, valSub_min'_pullSub hBS (d.blocks.nonempty_of_mem_parts hB₂)]
            exact hm₂)
        have hpush_eq : pushSub S (pullSub S B) = B := pushSub_pullSub_of_subset hBS
        have hD : pushSub S (pullSub S B) ∈ d.blocks.parts := hpush_eq.symm ▸ hB₂
        have hvx : valSub S (pullElem hbS) ∈ pushSub S (pullSub S B) :=
          mem_pushSub.mpr ⟨pullElem hbS, hx, rfl⟩
        have hm_D : (pushSub S (pullSub S B)).min' (d.blocks.nonempty_of_mem_parts hD) <
            valSub S (pullElem hbS) := by
          rw [min'_congr hpush_eq _ (d.blocks.nonempty_of_mem_parts hB₂), valSub_pullElem]
          exact hm₂
        rw [invDist_oc_sub hk hS _ _ hB₁ hBne hu₀ hb₁ hbS hx hm₁ hm_u,
          toSubDist_oc d hB₀ hu₀ hD hx hvx hm_u hm_D]
        exact ordinaryChoice_congr₂ d hpush_eq hD hB₂ (valSub_pullElem hbS) hvx hb₂ hm_D hm₂
  right_inv := by
    rintro ⟨ch, d₀⟩
    refine Prod.ext (funext fun i ↦ Fin.ext ?_)
      (unfair_ext₂ (pullSub_pushSub S d₀.special) ?_ ?_ ?_)
    · rw [toChoices_val, invDist_oc_compl]
      exact (by rintro _ rfl; rfl : ∀ j, j = i → (ch j : ℕ) = (ch i : ℕ)) _
        (eraseMinIdx_eraseMinIso _ _ i)
    · dsimp only [toSubDist, pullSubBlocks]
      rw [invDist_parts, Finset.erase_insert (compl_notMem_pushSubPartition d₀.blocks)]
      ext u; simp only [Finset.mem_image, mem_parts_pushSubPartition]
      refine ⟨by rintro ⟨_, ⟨u₀, hu₀, rfl⟩, rfl⟩; rwa [pullSub_pushSub],
        fun hu ↦ ⟨pushSub S u, ⟨u, hu, rfl⟩, pullSub_pushSub S u⟩⟩
    · intro x hx₁ hx₂
      have hvx : valSub S x ∈ (invDist hk hS ch d₀).1.special :=
        mem_pushSub.mpr ⟨x, hx₂, rfl⟩
      have hpull : pullElem (valSub_mem S x) ∈ d₀.special := by
        rwa [pullElem_valSub]
      rw [toSubDist_sc _ _ hx₁ hvx, invDist_sc hk hS ch d₀ hvx (valSub_mem S x) hpull]
      exact specialChoice_congr₂ d₀ (pullElem_valSub S x) hpull hx₂
    · intro u hu₁ hu₂ x hx₁ hx₂ hm₁ hm₂
      have hD_push : pushSub S u ∈ (pushSubPartition S d₀.blocks).parts :=
        (mem_parts_pushSubPartition S d₀.blocks).mpr ⟨u, hu₂, rfl⟩
      have hD : pushSub S u ∈ (invDist hk hS ch d₀).1.blocks.parts := by
        rw [invDist_parts]; exact Finset.mem_insert_of_mem hD_push
      have hDne : pushSub S u ≠ Finset.univ \ S :=
        fun h ↦ compl_notMem_pushSubPartition d₀.blocks (h ▸ hD_push)
      have hvx : valSub S x ∈ pushSub S u := mem_pushSub.mpr ⟨x, hx₂, rfl⟩
      have hm_D : (pushSub S u).min' ((invDist hk hS ch d₀).1.blocks.nonempty_of_mem_parts hD) <
          valSub S x := by
        rw [min'_pushSub S (d₀.blocks.nonempty_of_mem_parts hu₂)]
        exact valSub_strictMono S hm₂
      have hu₀ : pullSub S (pushSub S u) ∈ d₀.blocks.parts := by
        rwa [pullSub_pushSub]
      have hx_p : pullElem (valSub_mem S x) ∈ pullSub S (pushSub S u) := by
        rw [pullSub_pushSub, pullElem_valSub]; exact hx₂
      have hm_p : (pullSub S (pushSub S u)).min' (d₀.blocks.nonempty_of_mem_parts hu₀) <
          pullElem (valSub_mem S x) := by
        rw [min'_congr (pullSub_pushSub S u) _ (d₀.blocks.nonempty_of_mem_parts hu₂),
          pullElem_valSub]
        exact hm₂
      rw [toSubDist_oc _ _ hu₁ hD hx₁ hvx hm₁ hm_D,
        invDist_oc_sub hk hS ch d₀ hD hDne hu₀ hvx (valSub_mem S x) hx_p hm_D hm_p]
      exact ordinaryChoice_congr₂ d₀ (pullSub_pushSub S u) hu₀ hu₂ (pullElem_valSub S x) hx_p hx₂
        hm_p hm₂

/-! ### Distinguished-block equivalences and double-counting identities -/

private def complPartsEquiv {n k α m r : ℕ} (d : UnfairDistribution n k α m r) :
    d.blocks.parts ≃ {S : Finset (Fin n) // Finset.univ \ S ∈ d.blocks.parts} where
  toFun B :=
    ⟨Finset.univ \ B.1, by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ B.1)]; exact B.2⟩
  invFun S := ⟨Finset.univ \ S.1, S.2⟩
  left_inv B := Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ B.1))
  right_inv S := Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S.1))

private def sigmaSwapIcoEquiv (n k α m r : ℕ) (hk : 1 ≤ k) :
    (Σ d : UnfairDistribution n k α m r,
      {S : Finset (Fin n) // Finset.univ \ S ∈ d.blocks.parts}) ≃
    Σ S : {S : Finset (Fin n) // #S ∈ Finset.Ico (k - 1) n},
      {d : UnfairDistribution n k α m r // Finset.univ \ S.1 ∈ d.blocks.parts} where
  toFun p := ⟨⟨p.2.1, mem_Ico_of_compl_mem_parts hk p.2.2⟩, ⟨p.1, p.2.2⟩⟩
  invFun q := ⟨q.2.1, ⟨q.1.1, q.2.2⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def sigmaFiberEquiv {γ : Type*} (f : γ → ℕ) (P : ℕ → Prop) (F : ℕ → Type*) :
    (Σ x : {x : γ // P (f x)}, F (f x.1)) ≃
      Σ (j : {j : ℕ // P j}) (_ : {x : γ // f x = j.1}), F j.1 where
  toFun p := ⟨⟨f p.1.1, p.1.2⟩, ⟨p.1.1, rfl⟩, p.2⟩
  invFun q := ⟨⟨q.2.1.1, q.2.1.2.symm ▸ q.1.2⟩, q.2.1.2.symm ▸ q.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := by rintro ⟨⟨j, hj⟩, ⟨x, hfx⟩, y⟩; dsimp only at hfx ⊢; subst hfx; rfl

/-- Explicit bijection between pairs `(d, B)` of an unfair distribution `d` and a distinguished
ordinary block `B ∈ d.blocks.parts` (for `1 ≤ k`) and triples consisting of the complementary subset
`S = Finset.univ \ B` with `k - 1 ≤ #S < n`, the open-compartment choices inside `B` beyond its
minimal ball, and a restricted unfair distribution on `Fin #S` with `k - 1` ordinary blocks. -/
def unfairDistributionDistinguishedSubsetEquiv (n k α m r : ℕ) (hk : 1 ≤ k) :
    (Σ d : UnfairDistribution n k α m r, d.blocks.parts) ≃
      Σ S : {S : Finset (Fin n) // #S ∈ Finset.Ico (k - 1) n},
        (∀ i : Fin (n - #S.1 - 1), Fin (m - (i.1 + 1) * α)) ×
          UnfairDistribution #S.1 (k - 1) α m r :=
  (Equiv.sigmaCongrRight fun d ↦ complPartsEquiv d).trans
    ((sigmaSwapIcoEquiv n k α m r hk).trans
      (Equiv.sigmaCongrRight fun S ↦ distinguishedFiberEquiv hk S.1 S.2))

/-- Distinguished-block bijection grouped by subset cardinality `j ∈ Finset.Ico (k - 1) n`. -/
def unfairDistributionDistinguishedEquiv (n k α m r : ℕ) (hk : 1 ≤ k) :
    (Σ d : UnfairDistribution n k α m r, d.blocks.parts) ≃
      Σ (j : {j : ℕ // j ∈ Finset.Ico (k - 1) n}) (_ : {S : Finset (Fin n) // #S = j.1}),
        (∀ i : Fin (n - j.1 - 1), Fin (m - (i.1 + 1) * α)) ×
          UnfairDistribution j.1 (k - 1) α m r :=
  (unfairDistributionDistinguishedSubsetEquiv n k α m r hk).trans
    (sigmaFiberEquiv (fun S : Finset (Fin n) ↦ #S) (· ∈ Finset.Ico (k - 1) n)
      (fun j ↦ (∀ i : Fin (n - j - 1), Fin (m - (i.1 + 1) * α)) ×
        UnfairDistribution j (k - 1) α m r))

private lemma card_subtypes_card_eq (n j : ℕ) :
    Fintype.card {S : Finset (Fin n) // #S = j} = n.choose j := by
  have heq : {S : Finset (Fin n) // #S = j} ≃
      ↥((Finset.univ : Finset (Fin n)).powersetCard j) :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma cast_prod_sub_succ_mul_eq_degenerateDescFactorial {α m : ℕ}
    (hαm : α ≠ 0 → α ∣ m) (hm : 1 ≤ m) (N : ℕ) :
    ((∏ i ∈ Finset.range N, (m - (i + 1) * α) : ℕ) : ℤ) =
      degenerateDescFactorial (α : ℤ) ((m : ℤ) - (α : ℤ)) N := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [degenerateDescFactorial_def]
  · obtain ⟨q, hq⟩ := exists_eq_mul_left_of_dvd (hαm hα)
    have hq1 : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; omega
      · omega
    rcases le_or_gt N (q - 1) with hNq | hqN
    · rw [degenerateDescFactorial_def, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 ≤ q := by have := Finset.mem_range.mp hi; omega
      rw [Nat.cast_sub (hq ▸ Nat.mul_le_mul_right α hi1)]
      push_cast; ring
    · have hmem : q - 1 ∈ Finset.range N := Finset.mem_range.mpr hqN
      rw [Finset.prod_eq_zero hmem (by rw [Nat.sub_add_cancel hq1, hq, Nat.sub_self]),
        Nat.cast_zero, degenerateDescFactorial_def, Finset.prod_eq_zero hmem]
      have hmZ : (m : ℤ) = (q : ℤ) * (α : ℤ) := by exact_mod_cast hq
      have hqZ : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub hq1
      rw [hmZ, hqZ]; ring

/-- Combinatorial double-counting identity in `ℕ` for unfair distributions (`1 ≤ k`):
$k |U(n, k; \alpha, m, r)| = \sum_{j = k - 1}^{n - 1} \binom{n}{j}
\bigl(\prod_{i = 0}^{n - j - 2} (m - (i + 1)\alpha)\bigr) |U(j, k - 1; \alpha, m, r)|$. -/
theorem card_unfairDistribution_mul_eq_sum (n k α m r : ℕ) (hk : 1 ≤ k) :
    k * Fintype.card (UnfairDistribution n k α m r) =
      ∑ j ∈ Finset.Ico (k - 1) n,
        n.choose j * (∏ i ∈ Finset.range (n - j - 1), (m - (i + 1) * α)) *
          Fintype.card (UnfairDistribution j (k - 1) α m r) := by
  have hlhs : Fintype.card (Σ d : UnfairDistribution n k α m r, d.blocks.parts) =
      k * Fintype.card (UnfairDistribution n k α m r) := by
    rw [Fintype.card_sigma]
    have hparts : ∀ d : UnfairDistribution n k α m r, Fintype.card d.blocks.parts = k :=
      fun d ↦ by rw [Fintype.card_coe, d.blocks_card]
    simp_rw [hparts, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [← hlhs, Fintype.card_congr (unfairDistributionDistinguishedEquiv n k α m r hk),
    Fintype.card_sigma]
  have hfib : ∀ j : {j : ℕ // j ∈ Finset.Ico (k - 1) n},
      Fintype.card (Σ _ : {S : Finset (Fin n) // #S = j.1},
        (∀ i : Fin (n - j.1 - 1), Fin (m - (i.1 + 1) * α)) ×
          UnfairDistribution j.1 (k - 1) α m r) =
        n.choose j.1 * (∏ i ∈ Finset.range (n - j.1 - 1), (m - (i + 1) * α)) *
          Fintype.card (UnfairDistribution j.1 (k - 1) α m r) := fun j ↦ by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subtypes_card_eq, Fintype.card_prod, Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ m - (i + 1) * α) (n - j.1 - 1), mul_assoc]
  simp_rw [hfib]
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Ico (k - 1) n)
    (fun j ↦ n.choose j * (∏ i ∈ Finset.range (n - j - 1), (m - (i + 1) * α)) *
      Fintype.card (UnfairDistribution j (k - 1) α m r))]

/-- Integer double-counting identity expressing `(k : ℤ) * |U(n, k; α, m, r)|` via
`degenerateDescFactorial` when `α ∣ m` (for `α ≠ 0`), `1 ≤ k`, and `1 ≤ m`. -/
theorem cast_card_unfairDistribution_mul_eq_sum (n k α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (k : ℤ) * (Fintype.card (UnfairDistribution n k α m r) : ℤ) =
      ∑ j ∈ Finset.Ico (k - 1) n,
        (n.choose j : ℤ) * degenerateDescFactorial (α : ℤ) ((m : ℤ) - (α : ℤ)) (n - j - 1) *
          (Fintype.card (UnfairDistribution j (k - 1) α m r) : ℤ) := by
  have hnat := congrArg (Nat.cast (R := ℤ)) (card_unfairDistribution_mul_eq_sum n k α m r hk)
  rw [Nat.cast_mul] at hnat
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_mul,
    cast_prod_sub_succ_mul_eq_degenerateDescFactorial hαm hm (n - j - 1)]

/-- Combinatorial proof of the distinguished-block identity for `genStirling`: under `α ∣ m`,
`α ∣ r` (when `α ≠ 0`), `1 ≤ k`, and `1 ≤ m`, counting pairs `(d, B)` of an unfair distribution and
a distinguished ordinary block yields both the `degenerateDescFactorial` convolution and
`(k : ℤ) * genStirling (α : ℤ) m r n k`. -/
theorem card_unfairDistribution_mul_eq_mul_genStirling (n k α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (k : ℤ) * (Fintype.card (UnfairDistribution n k α m r) : ℤ) =
        ∑ j ∈ Finset.Ico (k - 1) n,
          (n.choose j : ℤ) * degenerateDescFactorial (α : ℤ) ((m : ℤ) - (α : ℤ)) (n - j - 1) *
            genStirling (α : ℤ) m r j (k - 1) ∧
      (k : ℤ) * (Fintype.card (UnfairDistribution n k α m r) : ℤ) =
        (k : ℤ) * genStirling (α : ℤ) m r n k := by
  have hsum : (k : ℤ) * (Fintype.card (UnfairDistribution n k α m r) : ℤ) =
      ∑ j ∈ Finset.Ico (k - 1) n,
        (n.choose j : ℤ) * degenerateDescFactorial (α : ℤ) ((m : ℤ) - (α : ℤ)) (n - j - 1) *
          genStirling (α : ℤ) m r j (k - 1) := by
    rw [cast_card_unfairDistribution_mul_eq_sum n k α m r hαm hk hm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [card_unfairDistribution j (k - 1) α m r hαm hαr (Or.inl hm)]
  exact ⟨hsum, hsum.trans (mul_genStirling_eq_sum (α : ℤ) (m : ℤ) (r : ℤ) n k hk).symm⟩

/-! ### Combinatorial interpretation of generalized Bell polynomials -/

/-- No colored unfair distribution of `Fin n` can have strictly more than `n` nonempty ordinary
blocks. -/
theorem isEmpty_coloredUnfairDistribution_of_gt {n k x α m r : ℕ} (h : n < k) :
    IsEmpty (ColoredUnfairDistribution n k x α m r) :=
  ⟨fun d ↦ by
    have hk_le : k ≤ n - #d.special := calc
      k = #d.blocks.parts := d.blocks_card.symm
      _ = ∑ _B ∈ d.blocks.parts, 1 := by simp
      _ ≤ ∑ B ∈ d.blocks.parts, #B :=
        Finset.sum_le_sum fun B hB ↦ Finset.card_pos.mpr (d.blocks.nonempty_of_mem_parts hB)
      _ = n - #d.special := by rw [d.blocks.sum_card_parts, card_univ_sdiff₂]
    omega⟩

/-- Combinatorial interpretation of Corcino's generalized Bell polynomials `genBell`: for `x : ℕ`
ordinary-block colors, under `α ∣ m`, `α ∣ r` (when `α ≠ 0`), and `1 ≤ m ∨ α = 0`, the total number
of colored unfair distributions of `Fin n` across `0 ≤ k ≤ n` ordinary blocks equals
`genBell (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) n`. -/
theorem card_sigma_coloredUnfairDistribution (n x α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    (Fintype.card (Σ k : Fin (n + 1), ColoredUnfairDistribution n k.1 x α m r) : ℤ) =
      genBell (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) n := by
  rw [Fintype.card_sigma, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ (Fintype.card (ColoredUnfairDistribution n k x α m r) : ℤ))
      (n + 1),
    genBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [card_coloredUnfairDistribution n k x α m r hαm hαr hm, mul_comm]

/-- Non-degenerate specialization ($\alpha = 0$) of `card_sigma_coloredUnfairDistribution`. -/
theorem card_sigma_coloredUnfairDistribution_nondeg (n x m r : ℕ) :
    (Fintype.card (Σ k : Fin (n + 1), ColoredUnfairDistribution n k.1 x 0 m r) : ℤ) =
      genBell (x : ℤ) (0 : ℤ) (m : ℤ) (r : ℤ) n :=
  card_sigma_coloredUnfairDistribution n x 0 m r
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (Or.inr rfl)

end Papers.arxiv_2510_20684
