module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor H. Fernandes, Jörg Koppitz, Tiwadee
   Musunthia, "Presentations for monoids of endomorphisms of a star graph", arXiv:2501.00222,
   https://arxiv.org/abs/2501.00222v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00222.Generators

/-!
# Minimum-Size Generating Sets and Ranks of Star Graph Endomorphism Monoids

Minimum-size generating sets and exact monoid ranks of `(starGraph ⟨0, _⟩).endMonoid`,
`(starGraph ⟨0, _⟩).strongEndMonoid`, `(starGraph ⟨0, _⟩).strongWeakEndMonoid`, and
`(starGraph ⟨0, _⟩).weakEndMonoid` for `4 ≤ n` (Theorem 2.2) and `n = 3`, following
V. H. Fernandes, J. Koppitz, and T. Musunthia (`arXiv:2501.00222v1`, Section 2, lines 455–484).

## Main declarations

- **Ranks for `4 ≤ n` (Theorem 2.2)**:
  `Papers.arxiv_2501_00222.rank_starGraph_endMonoid`,
  `Papers.arxiv_2501_00222.rank_starGraph_strongEndMonoid`,
  `Papers.arxiv_2501_00222.rank_starGraph_strongWeakEndMonoid`,
  `Papers.arxiv_2501_00222.rank_starGraph_weakEndMonoid`.
- **Minimum-size generating sets for `4 ≤ n` (Theorem 2.2)**:
  `Papers.arxiv_2501_00222.minGenSet_starGraph_endMonoid`,
  `Papers.arxiv_2501_00222.minGenSet_starGraph_strongWeakEndMonoid`,
  `Papers.arxiv_2501_00222.minGenSet_starGraph_weakEndMonoid`.
- **Ranks and minimum-size generating sets for `n = 3`**:
  `Papers.arxiv_2501_00222.rank_starGraph_endMonoid_three`,
  `Papers.arxiv_2501_00222.rank_starGraph_strongWeakEndMonoid_three`,
  `Papers.arxiv_2501_00222.rank_starGraph_weakEndMonoid_three`,
  `Papers.arxiv_2501_00222.minGenSet_starGraph_endMonoid_three`,
  `Papers.arxiv_2501_00222.minGenSet_starGraph_strongWeakEndMonoid_three`,
  `Papers.arxiv_2501_00222.minGenSet_starGraph_weakEndMonoid_three`.

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Section 2, Theorem 2.2 (`\label{basics}`, lines 455–478): minimum-size generating sets and
  ranks `4`, `5`, `5` for `End S_n`, `swEnd S_n`, `wEnd S_n` when `4 ≤ n`.
- Section 2 (`\label{basics}`, lines 481–483): minimum-size generating sets and ranks `2`, `3`, `3`
  for `End S_3`, `swEnd S_3`, `wEnd S_3`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2501_00222

open scoped Papers.arxiv_2501_00222

/-! ### 1. Combinatorial Invariants and Submonoid Closure Helpers -/

section RankInvariants

private noncomputable def imgCard {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : ℕ := by
  classical
  exact (Finset.univ.image fun x : Fin n ↦ α.unop x).card

private lemma imgCard_mul_le_left {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    imgCard (α * β) ≤ imgCard α := by
  classical
  change (Finset.univ.image fun x : Fin n ↦ β.unop (α.unop x)).card ≤
    (Finset.univ.image fun x : Fin n ↦ α.unop x).card
  have hcomp : (fun x : Fin n ↦ β.unop (α.unop x)) =
      (fun y : Fin n ↦ β.unop y) ∘ (fun x : Fin n ↦ α.unop x) := rfl
  rw [hcomp, ← Finset.image_image]
  exact Finset.card_image_le

private lemma imgCard_mul_le_right {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    imgCard (α * β) ≤ imgCard β := by
  classical
  change (Finset.univ.image fun x : Fin n ↦ β.unop (α.unop x)).card ≤
    (Finset.univ.image fun x : Fin n ↦ β.unop x).card
  have hcomp : (fun x : Fin n ↦ β.unop (α.unop x)) =
      (fun y : Fin n ↦ β.unop y) ∘ (fun x : Fin n ↦ α.unop x) := rfl
  rw [hcomp, ← Finset.image_image]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

private lemma imgCard_eq_iff_bijective {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    imgCard α = n ↔ Function.Bijective α.unop := by
  unfold imgCard
  conv_lhs => rhs; rw [← Fintype.card_fin n]
  rw [← Finset.card_univ, Finset.card_image_iff, Finset.coe_univ,
    Set.injOn_univ, Finite.injective_iff_bijective]

private lemma imgCard_starFlip {n : ℕ} (hn : 3 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    imgCard (starFlip n (by omega) i) = 2 := by
  classical
  have hsub : (Finset.univ.image fun x : Fin n ↦ (starFlip n (by omega) i).unop x) =
      ({⟨0, by omega⟩, i} : Finset (Fin n)) := by
    ext y
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and, starFlip_apply, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, by simp⟩
  change (Finset.univ.image fun x : Fin n ↦ (starFlip n (by omega) i).unop x).card = 2
  rw [hsub, Finset.card_pair hi.symm]

private lemma imgCard_starConst {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    imgCard (starConst n i) = 1 := by
  classical
  have hsub : (Finset.univ.image fun x : Fin n ↦ (starConst n i).unop x) =
      ({i} : Finset (Fin n)) := by
    ext y
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and, starConst_apply, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hn⟩, h.symm⟩⟩
  change (Finset.univ.image fun x : Fin n ↦ (starConst n i).unop x).card = 1
  rw [hsub, Finset.card_singleton]

private lemma imgCard_starGenE {n : ℕ} (hn : 3 ≤ n) :
    imgCard (starGenE n hn) = n - 1 := by
  classical
  have hsub : (Finset.univ.image fun x : Fin n ↦ (starGenE n hn).unop x) =
      Finset.univ.erase (⟨2, by omega⟩ : Fin n) := by
    ext y
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and, starGenE_apply, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      split_ifs with hx
      · exact ⟨by simp [Fin.ext_iff], trivial⟩
      · exact ⟨hx, trivial⟩
    · rintro ⟨hy, _⟩
      exact ⟨y, by simp [hy]⟩
  change (Finset.univ.image fun x : Fin n ↦ (starGenE n hn).unop x).card = n - 1
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma imgCard_starGenC {n : ℕ} (hn : 3 ≤ n) :
    imgCard (starGenC n hn) = n - 1 := by
  classical
  have hsub : (Finset.univ.image fun x : Fin n ↦ (starGenC n hn).unop x) =
      Finset.univ.erase (⟨1, by omega⟩ : Fin n) := by
    ext y
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and, starGenC_apply, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      split_ifs with hx
      · exact ⟨by simp [Fin.ext_iff], trivial⟩
      · exact ⟨hx, trivial⟩
    · rintro ⟨hy, _⟩
      exact ⟨y, by simp [hy]⟩
  change (Finset.univ.image fun x : Fin n ↦ (starGenC n hn).unop x).card = n - 1
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma imgCard_le_two_of_not_mem_starPTZero {n : ℕ} (hn : 3 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid)
    (hnot : α ∉ starPTZero n (by omega)) :
    imgCard α ≤ 2 := by
  classical
  have hrange := (mem_starGraph_weakEndMonoid_iff (by omega)).mp hα hnot
  have hsub : (Finset.univ.image fun x : Fin n ↦ α.unop x) ⊆
      ({⟨0, by omega⟩, α.unop ⟨0, by omega⟩} : Finset (Fin n)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, _, rfl⟩ := hy
    rcases Set.mem_insert_iff.mp (hrange ⟨x, rfl⟩) with h0 | hc
    · simp [h0]
    · simp [Set.mem_singleton_iff.mp hc]
  calc
    imgCard α = (Finset.univ.image fun x : Fin n ↦ α.unop x).card := rfl
    _ ≤ ({⟨0, by omega⟩, α.unop ⟨0, by omega⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le _ _

private lemma bijective_mul_iff {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    Function.Bijective (α * β).unop ↔ Function.Bijective α.unop ∧ Function.Bijective β.unop := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ hβ.comp hα⟩
  have hcomp : Function.Bijective (β.unop ∘ α.unop) := h
  exact ⟨Finite.injective_iff_bijective.mp hcomp.1.of_comp,
    Finite.surjective_iff_bijective.mp hcomp.2.of_comp⟩

private lemma closure_subtype_finset_eq_top {M : Type*} [Monoid M] (T : Submonoid M)
    (G : Finset T) (hgen : (T : Set M) ≤ Submonoid.closure (Subtype.val '' (G : Set T))) :
    Submonoid.closure (G : Set T) = ⊤ := by
  rw [Submonoid.eq_top_iff']
  intro α
  let a : M := α.1
  have hmem : a ∈ Submonoid.closure (Subtype.val '' (G : Set T)) := hgen α.2
  have hcl_le : Submonoid.closure (Subtype.val '' (G : Set T)) ≤ T := by
    rw [Submonoid.closure_le]; rintro _ ⟨y, _, rfl⟩; exact y.2
  have hrec : ∀ x (hx : x ∈ Submonoid.closure (Subtype.val '' (G : Set T))),
      (⟨x, hcl_le hx⟩ : T) ∈ Submonoid.closure (G : Set T) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨g, hg, rfl⟩
      exact Submonoid.subset_closure hg
    | one => exact Submonoid.one_mem _
    | mul u v hu hv ihu ihv => exact Submonoid.mul_mem _ ihu ihv
  exact hrec a hmem

private lemma lift_submonoid_closure_aux {M : Type*} [Monoid M] (T : Submonoid M)
    {G : Set T} {s : Set M} (hs : ∀ g ∈ G, (g : M) ∈ s)
    (g : T) (hcl : g ∈ Submonoid.closure G) :
    (g : M) ∈ Submonoid.closure s := by
  induction hcl using Submonoid.closure_induction with
  | mem y hy => exact Submonoid.subset_closure (hs y hy)
  | one => exact Submonoid.one_mem _
  | mul u v _ _ ihu ihv => exact Submonoid.mul_mem _ ihu ihv

private lemma lift_submonoid_closure {M : Type*} [Monoid M] (T : Submonoid M)
    {G : Set T} {s : Set M} (hs : ∀ g ∈ G, (g : M) ∈ s)
    {x : M} (hx : x ∈ T) (hcl : (⟨x, hx⟩ : T) ∈ Submonoid.closure G) :
    x ∈ Submonoid.closure s :=
  lift_submonoid_closure_aux T hs ⟨x, hx⟩ hcl

private lemma closure_symZero_of_weakEndMonoid_gen {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Finset (Function.End (Fin n))ᵐᵒᵖ}
    (hsub_w : ∀ s ∈ S₀, s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid)
    (hgen_sym : ∀ α ∈ starSymZero n (by omega),
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ)) :
    Submonoid.closure ({s ∈ S₀ | s ∈ starSymZero n (by omega)} :
      Set (Function.End (Fin n))ᵐᵒᵖ) = starSymZero n (by omega) := by
  apply le_antisymm
  · rw [Submonoid.closure_le]; exact fun _ hx ↦ hx.2
  · intro α hα
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        Function.Bijective γ.unop →
          γ ∈ Submonoid.closure ({s ∈ S₀ | s ∈ starSymZero n (by omega)} :
            Set (Function.End (Fin n))ᵐᵒᵖ) := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem x hx =>
        intro hbij
        have hxaut : x ∈ (starGraph (⟨0, by omega⟩ : Fin n)).autSubmonoid :=
          (bijective_mem_weakEndMonoid_iff_mem_autSubmonoid _ hbij).mp (hsub_w x hx)
        rw [starGraph_autSubmonoid_eq_starSymZero hn] at hxaut
        exact Submonoid.subset_closure ⟨hx, hxaut⟩
      | one => intro _; exact Submonoid.one_mem _
      | mul u v _ _ ihu ihv =>
        intro hbij
        rw [bijective_mul_iff] at hbij
        exact Submonoid.mul_mem _ (ihu hbij.1) (ihv hbij.2)
    exact h_inv α (hgen_sym α hα) hα.1

private lemma two_le_card_filter_symZero {n : ℕ} (hn : 4 ≤ n)
    {S₀ : Finset (Function.End (Fin n))ᵐᵒᵖ}
    (hsub_w : ∀ s ∈ S₀, s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid)
    (hgen_sym : ∀ α ∈ starSymZero n (by omega),
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ)) :
    2 ≤ by
      classical
      exact (S₀.filter (fun s ↦ s ∈ starSymZero n (by omega))).card := by
  classical
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero n (by omega))
  have hcl := closure_symZero_of_weakEndMonoid_gen (by omega) hsub_w hgen_sym
  let S_sub : Finset (starSymZero n (by omega)) :=
    S_sym.attach.map ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : starSymZero n (by omega) → _) h)⟩
  have himg : Subtype.val '' (S_sub : Set (starSymZero n (by omega))) =
      ({s ∈ S₀ | s ∈ starSymZero n (by omega)} : Set (Function.End (Fin n))ᵐᵒᵖ) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
      true_and, S_sub, S_sym]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      exact Finset.mem_filter.mp ha
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, hx2⟩, ⟨⟨x, Finset.mem_filter.mpr ⟨hx1, hx2⟩⟩, rfl⟩, rfl⟩
  have hcl_sub : Submonoid.closure (S_sub : Set (starSymZero n (by omega))) = ⊤ :=
    closure_subtype_finset_eq_top _ S_sub (by rw [himg, hcl])
  have hrank : 2 ≤ Monoid.rank (starSymZero n (by omega)) := by
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
    have hσ₁0 : σ₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hσ₂0 : σ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    refine Monoid.two_le_rank_of_not_commute
      (x := ⟨MulOpposite.op ⇑σ₁, σ₁.bijective, hσ₁0,
        fun i hi h0 ↦ hi (σ₁.injective (h0.trans hσ₁0.symm))⟩)
      (y := ⟨MulOpposite.op ⇑σ₂, σ₂.bijective, hσ₂0,
        fun i hi h0 ↦ hi (σ₂.injective (h0.trans hσ₂0.symm))⟩) fun hcomm ↦ ?_
    have h1 := congrArg (fun γ : starSymZero n (by omega) ↦ γ.1.unop ⟨1, by omega⟩) hcomm
    change σ₂ (σ₁ ⟨1, by omega⟩) = σ₁ (σ₂ ⟨1, by omega⟩) at h1
    have h12 : σ₁ ⟨1, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
    have h23 : σ₂ ⟨2, by omega⟩ = ⟨3, by omega⟩ := Equiv.swap_apply_left _ _
    have h21 : σ₂ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [h12, h23, h21, h12] at h1
    simp [Fin.ext_iff] at h1
  have hle := hrank.trans (Monoid.rank_le hcl_sub)
  simpa [S_sub, S_sym] using hle

private lemma card_four_le_of_three_disjoint {α : Type*}
    {S₀ A B C : Finset α}
    (hA : A ⊆ S₀) (hB : B ⊆ S₀) (hC : C ⊆ S₀)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA2 : 2 ≤ A.card) (hB1 : 1 ≤ B.card) (hC1 : 1 ≤ C.card) :
    4 ≤ S₀.card := by
  classical
  have hABC : A ∪ B ∪ C ⊆ S₀ := Finset.union_subset (Finset.union_subset hA hB) hC
  have hdisj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  calc
    4 = 2 + 1 + 1 := rfl
    _ ≤ A.card + B.card + C.card := by omega
    _ = (A ∪ B).card + C.card := by rw [Finset.card_union_of_disjoint hAB]
    _ = (A ∪ B ∪ C).card := by rw [Finset.card_union_of_disjoint hdisj]
    _ ≤ S₀.card := Finset.card_le_card hABC

private lemma card_five_le_of_four_disjoint {α : Type*}
    {S₀ A B C D : Finset α}
    (hA : A ⊆ S₀) (hB : B ⊆ S₀) (hC : C ⊆ S₀) (hD : D ⊆ S₀)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hA2 : 2 ≤ A.card) (hB1 : 1 ≤ B.card) (hC1 : 1 ≤ C.card) (hD1 : 1 ≤ D.card) :
    5 ≤ S₀.card := by
  classical
  have hABCD : A ∪ B ∪ C ∪ D ⊆ S₀ :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hA hB) hC) hD
  have hdisj1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hdisj2 : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  calc
    5 = 2 + 1 + 1 + 1 := rfl
    _ ≤ A.card + B.card + C.card + D.card := by omega
    _ = (A ∪ B).card + C.card + D.card := by rw [Finset.card_union_of_disjoint hAB]
    _ = (A ∪ B ∪ C).card + D.card := by rw [Finset.card_union_of_disjoint hdisj1]
    _ = (A ∪ B ∪ C ∪ D).card := by rw [Finset.card_union_of_disjoint hdisj2]
    _ ≤ S₀.card := Finset.card_le_card hABCD

private lemma card_finset_le_four {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

private lemma card_finset_le_five {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c, d, e} : Finset α).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_finset_le_four b c d e))

private lemma mem_submonoid_of_mem_image_val {M : Type*} [Monoid M] [DecidableEq M]
    (K : Submonoid M) (S : Finset K) {s : M} (hs : s ∈ S.image Subtype.val) : s ∈ K := by
  obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hs; exact hx

private lemma mem_closure_image_val_of_closure_eq_top {M : Type*} [Monoid M] [DecidableEq M]
    (K : Submonoid M) {S : Finset K} (hS : Submonoid.closure (S : Set K) = ⊤)
    {α : M} (hα : α ∈ K) : α ∈ Submonoid.closure ((S.image Subtype.val : Finset M) : Set M) :=
  lift_submonoid_closure K (fun g hg ↦ Finset.mem_image_of_mem _ hg) hα (by rw [hS]; trivial)

end RankInvariants

/-! ### 2. Ranks and Minimum-Size Generating Sets for `4 ≤ n` (Theorem 2.2) -/

section RanksFourLe

private lemma four_le_rank_starGraph_endMonoid {n : ℕ} (hn : 4 ≤ n) :
    4 ≤ Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid := by
  rw [Monoid.le_rank_iff]
  intro S hS
  classical
  let S₀ : Finset (Function.End (Fin n))ᵐᵒᵖ := S.image Subtype.val
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS₀_end : ∀ s ∈ S₀, s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid :=
    fun _ hs ↦ mem_submonoid_of_mem_image_val _ S hs
  have hS₀_gen : ∀ α ∈ (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid,
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) :=
    fun _ hα ↦ mem_closure_image_val_of_closure_eq_top _ hS hα
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero n (by omega))
  let S_sing := S₀.filter (fun s ↦ s ∈ starTZero n (by omega) ∧ s ∉ starSymZero n (by omega))
  let S_out := S₀.filter (fun s ↦ s ∉ starTZero n (by omega))
  have h2 : 2 ≤ S_sym.card := by
    simpa [S_sym] using two_le_card_filter_symZero hn
      (fun s hs ↦ endMonoid_le_weakEndMonoid _ (hS₀_end s hs))
      (fun α hα ↦ hS₀_gen α (starTZero_le_starGraph_endMonoid _ hα.2))
  have h_sing : 1 ≤ S_sing.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        imgCard γ = n ∨ imgCard γ ≤ 2 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        by_cases hT : s ∈ starTZero n (by omega)
        · have hsym : s ∈ starSymZero n (by omega) := by
            by_contra hnsym
            have : s ∈ S_sing := Finset.mem_filter.mpr ⟨hs, hT, hnsym⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          exact Or.inl ((imgCard_eq_iff_bijective s).mpr hsym.1)
        · rcases (mem_starGraph_endMonoid_iff (by omega)).mp (hS₀_end s hs) with
            hT' | ⟨i, hi, rfl⟩
          · exact absurd hT' hT
          · exact Or.inr (by rw [imgCard_starFlip (by omega) hi])
      | one => exact Or.inl ((imgCard_eq_iff_bijective 1).mpr Function.bijective_id)
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu_n | hu_2
        · rcases ihv with hv_n | hv_2
          · exact Or.inl ((imgCard_eq_iff_bijective _).mpr
              ((bijective_mul_iff u v).mpr ⟨(imgCard_eq_iff_bijective u).mp hu_n,
                (imgCard_eq_iff_bijective v).mp hv_n⟩))
          · exact Or.inr ((imgCard_mul_le_right u v).trans hv_2)
        · exact Or.inr ((imgCard_mul_le_left u v).trans hu_2)
    have he_mem := hS₀_gen (starGenE n (by omega))
      (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))
    rcases h_inv _ he_mem with hn_eq | hle2
    · rw [imgCard_starGenE] at hn_eq; omega
    · rw [imgCard_starGenE] at hle2; omega
  have h_out : 1 ≤ S_out.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle_T : Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        starTZero n (by omega) := by
      rw [Submonoid.closure_le]
      intro s hs; by_contra hnT
      have : s ∈ S_out := Finset.mem_filter.mpr ⟨hs, hnT⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hz_T := hle_T (hS₀_gen (starGenZ n (by omega)) (starGenZ_mem_endMonoid _))
    have hz0 := hz_T.1; rw [starGenZ_apply_zero] at hz0; simp at hz0
  rw [← hS₀_card]
  exact card_four_le_of_three_disjoint (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.2)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1)
    h2 h_sing h_out

/-- For `4 ≤ n`, `{a₀, b₀, e₀, z}` is a generating set of `(starGraph ⟨0, _⟩).endMonoid`
of minimum size `Monoid.rank (starGraph ⟨0, _⟩).endMonoid` (Theorem 2.2). -/
theorem minGenSet_starGraph_endMonoid {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid,
      (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid) =
        {⟨starGenA n (by omega), starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _)⟩,
         ⟨starGenB n (by omega), starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _)⟩,
         ⟨starGenE n (by omega), starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)⟩,
         ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩} ∧
      Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid := by
  classical
  let G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid :=
    {⟨starGenA n (by omega), starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _)⟩,
     ⟨starGenB n (by omega), starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _)⟩,
     ⟨starGenE n (by omega), starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)⟩,
     ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩}
  have hGset : (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid) =
      {⟨starGenA n (by omega), starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _)⟩,
       ⟨starGenB n (by omega), starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _)⟩,
       ⟨starGenE n (by omega), starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)⟩,
       ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid) =
      {starGenA n (by omega), starGenB n (by omega), starGenE n (by omega),
        starGenZ n (by omega)} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid) = ⊤ :=
    closure_subtype_finset_eq_top _ G (by rw [himg, closure_starGraph_endMonoid_gens (by omega)])
  exact ⟨G, hGset, hcl,
    le_antisymm ((card_finset_le_four _ _ _ _).trans (four_le_rank_starGraph_endMonoid hn))
      (Monoid.rank_le hcl)⟩

/-- For `4 ≤ n`, `Monoid.rank (starGraph ⟨0, _⟩).endMonoid = 4` (Theorem 2.2). -/
theorem rank_starGraph_endMonoid {n : ℕ} (hn : 4 ≤ n) :
    Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid = 4 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_endMonoid hn
  have hG4 : G = {⟨starGenA n (by omega), starTZero_le_starGraph_endMonoid _
        (starGenA_mem_starTZero _)⟩,
      ⟨starGenB n (by omega), starTZero_le_starGraph_endMonoid _
        (starGenB_mem_starTZero _)⟩,
      ⟨starGenE n (by omega), starTZero_le_starGraph_endMonoid _
        (starGenE_mem_starTZero _)⟩,
      ⟨starGenZ n (by omega), starGenZ_mem_endMonoid _⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle4 : Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid ≤ 4 :=
    (Monoid.rank_le hGcl).trans (hG4 ▸ card_finset_le_four _ _ _ _)
  exact le_antisymm hle4 (four_le_rank_starGraph_endMonoid hn)

/-- For `4 ≤ n`, `Monoid.rank (starGraph ⟨0, _⟩).strongEndMonoid = 4` (Theorem 2.2). -/
theorem rank_starGraph_strongEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).strongEndMonoid = 4 := by
  have heq : (starGraph (⟨0, by omega⟩ : Fin n)).strongEndMonoid ≃*
      (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid :=
    MulEquiv.submonoidCongr (starGraph_strongEndMonoid_eq_endMonoid (by omega))
  rw [Monoid.rank_congr heq, rank_starGraph_endMonoid hn]

private lemma five_le_rank_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    5 ≤ Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid := by
  rw [Monoid.le_rank_iff]
  intro S hS
  classical
  let S₀ : Finset (Function.End (Fin n))ᵐᵒᵖ := S.image Subtype.val
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS₀_sw : ∀ s ∈ S₀, s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid :=
    fun _ hs ↦ mem_submonoid_of_mem_image_val _ S hs
  have hS₀_gen : ∀ α ∈ (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid,
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) :=
    fun _ hα ↦ mem_closure_image_val_of_closure_eq_top _ hS hα
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero n (by omega))
  let S_sing := S₀.filter (fun s ↦ s ∈ starTZero n (by omega) ∧ s ∉ starSymZero n (by omega))
  let S_flip := S₀.filter (fun s ↦ s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid ∧
    s ∉ starTZero n (by omega))
  let S_const := S₀.filter (fun s ↦ s ∉ (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid)
  have h2 : 2 ≤ S_sym.card := by
    simpa [S_sym] using two_le_card_filter_symZero hn
      (fun s hs ↦ strongWeakEndMonoid_le_weakEndMonoid _ (hS₀_sw s hs))
      (fun α hα ↦ hS₀_gen α (starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ hα.2)))
  have h_sing : 1 ≤ S_sing.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        imgCard γ = n ∨ imgCard γ ≤ 2 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        rcases (mem_starGraph_strongWeakEndMonoid_iff (by omega)).mp (hS₀_sw s hs) with
          hE | ⟨i, rfl⟩
        · rcases (mem_starGraph_endMonoid_iff (by omega)).mp hE with hT | ⟨i, hi, rfl⟩
          · have hsym : s ∈ starSymZero n (by omega) := by
              by_contra hnsym
              have : s ∈ S_sing := Finset.mem_filter.mpr ⟨hs, hT, hnsym⟩
              rw [hempty] at this; exact Finset.notMem_empty _ this
            exact Or.inl ((imgCard_eq_iff_bijective s).mpr hsym.1)
          · exact Or.inr (by rw [imgCard_starFlip (by omega) hi])
        · exact Or.inr (by rw [imgCard_starConst (by omega) i]; omega)
      | one => exact Or.inl ((imgCard_eq_iff_bijective 1).mpr Function.bijective_id)
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu_n | hu_2
        · rcases ihv with hv_n | hv_2
          · exact Or.inl ((imgCard_eq_iff_bijective _).mpr
              ((bijective_mul_iff u v).mpr ⟨(imgCard_eq_iff_bijective u).mp hu_n,
                (imgCard_eq_iff_bijective v).mp hv_n⟩))
          · exact Or.inr ((imgCard_mul_le_right u v).trans hv_2)
        · exact Or.inr ((imgCard_mul_le_left u v).trans hu_2)
    have he_mem := hS₀_gen (starGenE n (by omega))
      (starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)))
    rcases h_inv _ he_mem with hn_eq | hle2
    · rw [imgCard_starGenE] at hn_eq; omega
    · rw [imgCard_starGenE] at hle2; omega
  have h_flip : 1 ≤ S_flip.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        γ.unop ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ ∃ i : Fin n, γ = starConst n i := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        rcases (mem_starGraph_strongWeakEndMonoid_iff (by omega)).mp (hS₀_sw s hs) with
          hE | ⟨i, rfl⟩
        · by_cases hT : s ∈ starTZero n (by omega)
          · exact Or.inl hT.1
          · have : s ∈ S_flip := Finset.mem_filter.mpr ⟨hs, hE, hT⟩
            rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
        · exact Or.inr ⟨i, rfl⟩
      | one => exact Or.inl rfl
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu0 | ⟨i, rfl⟩
        · rcases ihv with hv0 | ⟨j, rfl⟩
          · exact Or.inl (by rw [endOp_mul_apply, hu0, hv0])
          · exact Or.inr ⟨j, endOp_ext fun _ ↦ rfl⟩
        · exact Or.inr ⟨v.unop i, endOp_ext fun _ ↦ rfl⟩
    have hz_mem := hS₀_gen (starGenZ n (by omega))
      (starGraph_endMonoid_le_strongWeakEndMonoid _ (starGenZ_mem_endMonoid _))
    rcases h_inv _ hz_mem with hz0 | ⟨i, hconst⟩
    · rw [starGenZ_apply_zero] at hz0; simp at hz0
    · have h0 := congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop ⟨0, by omega⟩) hconst
      have h1 := congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop ⟨1, by omega⟩) hconst
      rw [starGenZ_apply_zero, starConst_apply] at h0
      rw [starGenZ_apply_of_ne (by omega) (by simp), starConst_apply] at h1
      have : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := h0.trans h1.symm
      simp at this
  have h_const : 1 ≤ S_const.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle_E : Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid := by
      rw [Submonoid.closure_le]
      intro s hs; by_contra hnE
      have : s ∈ S_const := Finset.mem_filter.mpr ⟨hs, hnE⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hz0_E := hle_E (hS₀_gen (starGenZ0 n (by omega)) (starGenZ0_mem_strongWeakEndMonoid _))
    rcases (mem_starGraph_endMonoid_iff (by omega)).mp hz0_E with hT | ⟨i, hi, heq⟩
    · have h1 := hT.2 ⟨1, by omega⟩ (by simp); rw [starGenZ0_apply] at h1; exact h1 rfl
    · have h0 := congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop ⟨0, by omega⟩) heq
      rw [starGenZ0_apply, starFlip_apply_zero] at h0; exact hi h0.symm
  rw [← hS₀_card]
  exact card_five_le_of_four_disjoint (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 (starSymZero_le_starTZero _ h1))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      h2 (starTZero_le_starGraph_endMonoid _ h1.2))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      h2 (starTZero_le_starGraph_endMonoid _ h1.1))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1)
    h2 h_sing h_flip h_const

/-- For `4 ≤ n`, `{a₀, b₀, e₀, z, z₀}` is a generating set of
`(starGraph ⟨0, _⟩).strongWeakEndMonoid` of minimum size (Theorem 2.2). -/
theorem minGenSet_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid,
      (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid) =
        {⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
         ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
         ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
         ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
            (starGenZ_mem_endMonoid _)⟩,
         ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩} ∧
      Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid := by
  classical
  let G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid :=
    {⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
     ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
     ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
     ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starGenZ_mem_endMonoid _)⟩,
     ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩}
  have hGset : (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid) =
      {⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
       ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
       ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
       ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
          (starGenZ_mem_endMonoid _)⟩,
       ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid) =
      {starGenA n (by omega), starGenB n (by omega), starGenE n (by omega),
        starGenZ n (by omega), starGenZ0 n (by omega)} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid) =
      ⊤ :=
    closure_subtype_finset_eq_top _ G
      (by rw [himg, closure_starGraph_strongWeakEndMonoid_gens (by omega)])
  exact ⟨G, hGset, hcl,
    le_antisymm
      ((card_finset_le_five _ _ _ _ _).trans (five_le_rank_starGraph_strongWeakEndMonoid hn))
      (Monoid.rank_le hcl)⟩

/-- For `4 ≤ n`, `Monoid.rank (starGraph ⟨0, _⟩).strongWeakEndMonoid = 5` (Theorem 2.2). -/
theorem rank_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid = 5 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_strongWeakEndMonoid hn
  have hG5 : G = {⟨starGenA n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
      ⟨starGenB n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
      ⟨starGenE n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
      ⟨starGenZ n (by omega), starGraph_endMonoid_le_strongWeakEndMonoid _
        (starGenZ_mem_endMonoid _)⟩,
      ⟨starGenZ0 n (by omega), starGenZ0_mem_strongWeakEndMonoid _⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle5 : Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid ≤ 5 :=
    (Monoid.rank_le hGcl).trans (hG5 ▸ card_finset_le_five _ _ _ _ _)
  exact le_antisymm hle5 (five_le_rank_starGraph_strongWeakEndMonoid hn)

private lemma five_le_rank_starGraph_weakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    5 ≤ Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
  rw [Monoid.le_rank_iff]
  intro S hS
  classical
  let S₀ : Finset (Function.End (Fin n))ᵐᵒᵖ := S.image Subtype.val
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS₀_w : ∀ s ∈ S₀, s ∈ (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid :=
    fun _ hs ↦ mem_submonoid_of_mem_image_val _ S hs
  have hS₀_gen : ∀ α ∈ (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid,
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) :=
    fun _ hα ↦ mem_closure_image_val_of_closure_eq_top _ hS hα
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero n (by omega))
  let S_sing := S₀.filter (fun s ↦ s ∈ starTZero n (by omega) ∧ s ∉ starSymZero n (by omega))
  let S_pt := S₀.filter (fun s ↦ s ∈ starPTZero n (by omega) ∧ s ∉ starTZero n (by omega))
  let S_out := S₀.filter (fun s ↦ s ∉ starPTZero n (by omega))
  have h2 : 2 ≤ S_sym.card := by
    simpa [S_sym] using two_le_card_filter_symZero hn hS₀_w
      (fun α hα ↦ hS₀_gen α (endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ hα.2)))
  have h_sing : 1 ≤ S_sing.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        γ ∈ starSymZero n (by omega) ∨ γ ∉ starTZero n (by omega) ∨ imgCard γ ≤ 2 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        by_cases hT : s ∈ starTZero n (by omega)
        · left; by_contra hnsym
          have : s ∈ S_sing := Finset.mem_filter.mpr ⟨hs, hT, hnsym⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · exact Or.inr (Or.inl hT)
      | one => exact Or.inl (starSymZero n (by omega)).one_mem
      | mul u v hu_cl hv_cl ihu ihv =>
        have hcl_w : Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) ≤
            (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
          rw [Submonoid.closure_le]; exact hS₀_w
        rcases ihu with hu_sym | hu_nT | hu_le2
        · rcases ihv with hv_sym | hv_nT | hv_le2
          · exact Or.inl ((starSymZero n (by omega)).mul_mem hu_sym hv_sym)
          · refine Or.inr (Or.inl fun huvT ↦ hv_nT ⟨?_, fun y hy hy0 ↦ ?_⟩)
            · have h0 := huvT.1; rw [endOp_mul_apply, hu_sym.2.1] at h0; exact h0
            · obtain ⟨x, hx⟩ := hu_sym.1.2 y
              have hx0 : x ≠ ⟨0, by omega⟩ := fun hx0 ↦ hy (by rw [← hx, hx0, hu_sym.2.1])
              have hxy := huvT.2 x hx0
              rw [endOp_mul_apply, hx] at hxy; exact hxy hy0
          · exact Or.inr (Or.inr ((imgCard_mul_le_right u v).trans hv_le2))
        · by_cases hu0 : u.unop ⟨0, by omega⟩ = ⟨0, by omega⟩
          · refine Or.inr (Or.inl fun huvT ↦ ?_)
            have hv0 : v.unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
              have h0 := huvT.1; rw [endOp_mul_apply, hu0] at h0; exact h0
            apply hu_nT
            refine ⟨hu0, fun x hx hux0 ↦ ?_⟩
            have hxy := huvT.2 x hx
            rw [endOp_mul_apply, hux0, hv0] at hxy; exact hxy rfl
          · exact Or.inr (Or.inr ((imgCard_mul_le_left u v).trans
              (imgCard_le_two_of_not_mem_starPTZero (by omega) (hcl_w hu_cl) hu0)))
        · exact Or.inr (Or.inr ((imgCard_mul_le_left u v).trans hu_le2))
    have he_mem := hS₀_gen (starGenE n (by omega))
      (endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _)))
    rcases h_inv _ he_mem with hsym | hnT | hle2
    · have h2 := hsym.1.1 (show (starGenE n (by omega)).unop ⟨2, by omega⟩ =
        (starGenE n (by omega)).unop ⟨1, by omega⟩ by
        rw [starGenE_apply_two, starGenE_apply_one])
      simp at h2
    · exact hnT (starGenE_mem_starTZero _)
    · rw [imgCard_starGenE] at hle2; omega
  have h_pt : 1 ≤ S_pt.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ),
        γ ∈ starTZero n (by omega) ∨ imgCard γ ≤ 2 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        by_cases hPT : s ∈ starPTZero n (by omega)
        · left; by_contra hnT
          have : s ∈ S_pt := Finset.mem_filter.mpr ⟨hs, hPT, hnT⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · exact Or.inr (imgCard_le_two_of_not_mem_starPTZero (by omega) (hS₀_w s hs) hPT)
      | one => exact Or.inl (starTZero n (by omega)).one_mem
      | mul u v _ _ ihu ihv =>
        rcases ihu with huT | hu_le2
        · rcases ihv with hvT | hv_le2
          · exact Or.inl ((starTZero n (by omega)).mul_mem huT hvT)
          · exact Or.inr ((imgCard_mul_le_right u v).trans hv_le2)
        · exact Or.inr ((imgCard_mul_le_left u v).trans hu_le2)
    have hc_mem := hS₀_gen (starGenC n (by omega))
      (starPTZero_le_starGraph_weakEndMonoid _ (starGenC_mem_starPTZero _))
    rcases h_inv _ hc_mem with hcT | hle2
    · have h1 := hcT.2 ⟨1, by omega⟩ (by simp); rw [starGenC_apply_one] at h1; exact h1 rfl
    · rw [imgCard_starGenC] at hle2; omega
  have h_out : 1 ≤ S_out.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle_PT : Submonoid.closure (S₀ : Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        starPTZero n (by omega) := by
      rw [Submonoid.closure_le]
      intro s hs; by_contra hnPT
      have : s ∈ S_out := Finset.mem_filter.mpr ⟨hs, hnPT⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hz_PT := hle_PT (hS₀_gen (starGenZ n (by omega))
      (endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)))
    have hz0 := mem_starPTZero_iff.mp hz_PT
    rw [starGenZ_apply_zero] at hz0; simp at hz0
  rw [← hS₀_card]
  exact card_five_le_of_four_disjoint (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 (starSymZero_le_starTZero _ h1))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      h2 (starTZero_le_starPTZero _ (starSymZero_le_starTZero _ h1)))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.1)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 (starTZero_le_starPTZero _ h1.1))
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1)
    h2 h_sing h_pt h_out

/-- For `4 ≤ n`, `{a₀, b₀, e₀, c₀, z}` is a generating set of
`(starGraph ⟨0, _⟩).weakEndMonoid` of minimum size (Theorem 2.2). -/
theorem minGenSet_starGraph_weakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid,
      (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid) =
        {⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
         ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
         ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
         ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
            (starGenC_mem_starPTZero _)⟩,
         ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩} ∧
      Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
  classical
  let G : Finset (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid :=
    {⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
     ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
     ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
     ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
        (starGenC_mem_starPTZero _)⟩,
     ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩}
  have hGset : (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid) =
      {⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
       ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
       ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
          (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
       ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
          (starGenC_mem_starPTZero _)⟩,
       ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid) =
      {starGenA n (by omega), starGenB n (by omega), starGenE n (by omega),
        starGenC n (by omega), starGenZ n (by omega)} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid) = ⊤ :=
    closure_subtype_finset_eq_top _ G
      (by rw [himg, closure_starGraph_weakEndMonoid_gens (by omega)])
  exact ⟨G, hGset, hcl,
    le_antisymm ((card_finset_le_five _ _ _ _ _).trans (five_le_rank_starGraph_weakEndMonoid hn))
      (Monoid.rank_le hcl)⟩

/-- For `4 ≤ n`, `Monoid.rank (starGraph ⟨0, _⟩).weakEndMonoid = 5` (Theorem 2.2). -/
theorem rank_starGraph_weakEndMonoid {n : ℕ} (hn : 4 ≤ n) :
    Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid = 5 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_weakEndMonoid hn
  have hG5 : G = {⟨starGenA n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenA_mem_starTZero _))⟩,
      ⟨starGenB n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenB_mem_starTZero _))⟩,
      ⟨starGenE n (by omega), endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid _ (starGenE_mem_starTZero _))⟩,
      ⟨starGenC n (by omega), starPTZero_le_starGraph_weakEndMonoid _
        (starGenC_mem_starPTZero _)⟩,
      ⟨starGenZ n (by omega), endMonoid_le_weakEndMonoid _
        (starGenZ_mem_endMonoid _)⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle5 : Monoid.rank (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid ≤ 5 :=
    (Monoid.rank_le hGcl).trans (hG5 ▸ card_finset_le_five _ _ _ _ _)
  exact le_antisymm hle5 (five_le_rank_starGraph_weakEndMonoid hn)

end RanksFourLe

/-! ### 3. Ranks and Minimum-Size Generating Sets for `n = 3` -/

section RanksThree

private lemma two_le_rank_starGraph_endMonoid_three :
    2 ≤ Monoid.rank (starGraph (0 : Fin 3)).endMonoid := by
  refine Monoid.two_le_rank_of_not_commute
    (x := ⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
      (starGenA_mem_starTZero _)⟩)
    (y := ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩) fun hcomm ↦ ?_
  have h0 := congrArg (fun γ : (starGraph (0 : Fin 3)).endMonoid ↦ γ.1.unop 0) hcomm
  change (starGenZ 3 le_rfl).unop ((starGenA 3 le_rfl).unop 0) =
    (starGenA 3 le_rfl).unop ((starGenZ 3 le_rfl).unop 0) at h0
  exact absurd h0 (by decide)

/-- For `n = 3`, `{a₀, z}` is a generating set of `(starGraph (0 : Fin 3)).endMonoid`
of minimum size. -/
theorem minGenSet_starGraph_endMonoid_three :
    ∃ G : Finset (starGraph (0 : Fin 3)).endMonoid,
      (G : Set (starGraph (0 : Fin 3)).endMonoid) =
        {⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
            (starGenA_mem_starTZero _)⟩,
         ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩} ∧
      Submonoid.closure (G : Set (starGraph (0 : Fin 3)).endMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (0 : Fin 3)).endMonoid := by
  classical
  let G : Finset (starGraph (0 : Fin 3)).endMonoid :=
    {⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
        (starGenA_mem_starTZero _)⟩,
     ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩}
  have hGset : (G : Set (starGraph (0 : Fin 3)).endMonoid) =
      {⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
          (starGenA_mem_starTZero _)⟩,
       ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (0 : Fin 3)).endMonoid) =
      {starGenA 3 le_rfl, starGenZ 3 le_rfl} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (0 : Fin 3)).endMonoid) = ⊤ := by
    refine closure_subtype_finset_eq_top _ G ?_
    have hend_eq : (starGraph (0 : Fin 3)).endMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).endMonoid := rfl
    rw [himg, hend_eq, ← closure_starGraph_endMonoid_gens le_rfl]
    change Submonoid.closure _ ≤ Submonoid.closure _
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact Submonoid.subset_closure (by simp)
    · rw [starGenB_three]; exact Submonoid.subset_closure (by simp)
    · rw [starGenE_three]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) 2
    · exact Submonoid.subset_closure (by simp)
  have hle2 : G.card ≤ 2 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
  exact ⟨G, hGset, hcl,
    le_antisymm (hle2.trans two_le_rank_starGraph_endMonoid_three) (Monoid.rank_le hcl)⟩

/-- For `n = 3`, `Monoid.rank (starGraph (0 : Fin 3)).endMonoid = 2`. -/
theorem rank_starGraph_endMonoid_three :
    Monoid.rank (starGraph (0 : Fin 3)).endMonoid = 2 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_endMonoid_three
  have hG2 : G = {⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
        (starGenA_mem_starTZero _)⟩,
      ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle2 : Monoid.rank (starGraph (0 : Fin 3)).endMonoid ≤ 2 :=
    (Monoid.rank_le hGcl).trans
      (hG2 ▸ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp)))
  exact le_antisymm hle2 two_le_rank_starGraph_endMonoid_three

private lemma three_le_rank_starGraph_strongWeakEndMonoid_three :
    3 ≤ Monoid.rank (starGraph (0 : Fin 3)).strongWeakEndMonoid := by
  rw [Monoid.le_rank_iff]
  intro S hS
  classical
  let S₀ : Finset (Function.End (Fin 3))ᵐᵒᵖ := S.image Subtype.val
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS₀_sw : ∀ s ∈ S₀, s ∈ (starGraph (0 : Fin 3)).strongWeakEndMonoid :=
    fun _ hs ↦ mem_submonoid_of_mem_image_val _ S hs
  have hS₀_gen : ∀ α ∈ (starGraph (0 : Fin 3)).strongWeakEndMonoid,
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ) :=
    fun _ hα ↦ mem_closure_image_val_of_closure_eq_top _ hS hα
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero 3 (by omega))
  let S_flip := S₀.filter (fun s ↦ s ∈ (starGraph (0 : Fin 3)).endMonoid ∧
    s ∉ starTZero 3 (by omega))
  let S_const := S₀.filter (fun s ↦ s ∉ (starGraph (0 : Fin 3)).endMonoid)
  have h_sym : 1 ≤ S_sym.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hcl_sym := closure_symZero_of_weakEndMonoid_gen le_rfl
      (fun s hs ↦ strongWeakEndMonoid_le_weakEndMonoid _ (hS₀_sw s hs))
      (fun α hα ↦ hS₀_gen α (starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) hα.2)))
    have ha_mem : starGenA 3 le_rfl ∈ starSymZero 3 (by omega) :=
      ⟨Finite.injective_iff_bijective.mp fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> first | rfl | exact absurd huv (by decide),
       starGenA_mem_starTZero _⟩
    rw [← hcl_sym] at ha_mem
    have hemp_set : ({s ∈ S₀ | s ∈ starSymZero 3 (by omega)} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) = ∅ := by
      ext s
      change (s ∈ S₀ ∧ s ∈ starSymZero 3 (by omega)) ↔ False
      refine ⟨fun h ↦ ?_, False.elim⟩
      have : s ∈ S_sym := Finset.mem_filter.mpr h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    rw [hemp_set, Submonoid.closure_empty] at ha_mem
    have h1 := congrArg (fun γ : (Function.End (Fin 3))ᵐᵒᵖ ↦ γ.unop 1) ha_mem
    exact absurd h1 (by decide)
  have h_flip : 1 ≤ S_flip.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ),
        γ.unop 0 = 0 ∨ ∃ i : Fin 3, γ = starConst 3 i := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        rcases (mem_starGraph_strongWeakEndMonoid_iff (by omega)).mp (hS₀_sw s hs) with
          hE | ⟨i, rfl⟩
        · by_cases hT : s ∈ starTZero 3 (by omega)
          · exact Or.inl hT.1
          · have : s ∈ S_flip := Finset.mem_filter.mpr ⟨hs, hE, hT⟩
            rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
        · exact Or.inr ⟨i, rfl⟩
      | one => exact Or.inl rfl
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu0 | ⟨i, rfl⟩
        · rcases ihv with hv0 | ⟨j, rfl⟩
          · exact Or.inl (by rw [endOp_mul_apply, hu0, hv0])
          · exact Or.inr ⟨j, endOp_ext fun _ ↦ rfl⟩
        · exact Or.inr ⟨v.unop i, endOp_ext fun _ ↦ rfl⟩
    have hz_mem := hS₀_gen (starGenZ 3 le_rfl)
      (starGraph_endMonoid_le_strongWeakEndMonoid (by omega) (starGenZ_mem_endMonoid _))
    rcases h_inv _ hz_mem with hz0 | ⟨i, hconst⟩
    · exact absurd hz0 (by decide)
    · have h0 := congrArg (fun γ : (Function.End (Fin 3))ᵐᵒᵖ ↦ γ.unop 0) hconst
      have h1 := congrArg (fun γ : (Function.End (Fin 3))ᵐᵒᵖ ↦ γ.unop 1) hconst
      change (1 : Fin 3) = i at h0
      change (0 : Fin 3) = i at h1
      exact absurd (h0.trans h1.symm) (by decide)
  have h_const : 1 ≤ S_const.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle_E : Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ) ≤
        (starGraph (0 : Fin 3)).endMonoid := by
      rw [Submonoid.closure_le]
      intro s hs; by_contra hnE
      have : s ∈ S_const := Finset.mem_filter.mpr ⟨hs, hnE⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hz0_E := hle_E (hS₀_gen (starGenZ0 3 le_rfl) (starGenZ0_mem_strongWeakEndMonoid _))
    rcases (mem_starGraph_endMonoid_iff (by omega)).mp hz0_E with hT | ⟨i, hi, heq⟩
    · exact hT.2 (1 : Fin 3) (by simp) rfl
    · have h0 := congrArg (fun γ : (Function.End (Fin 3))ᵐᵒᵖ ↦ γ.unop ⟨0, by omega⟩) heq
      rw [starGenZ0_apply, starFlip_apply_zero] at h0; exact hi h0.symm
  have hdisj1 : Disjoint S_sym S_flip :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 (starSymZero_le_starTZero _ h1)
  have hdisj2 : Disjoint (S_sym ∪ S_flip) S_const :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          h2 (starTZero_le_starGraph_endMonoid _ h1.2),
       Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1⟩
  rw [← hS₀_card]
  calc
    3 = 1 + 1 + 1 := rfl
    _ ≤ S_sym.card + S_flip.card + S_const.card := by omega
    _ = (S_sym ∪ S_flip).card + S_const.card := by rw [Finset.card_union_of_disjoint hdisj1]
    _ = (S_sym ∪ S_flip ∪ S_const).card := by rw [Finset.card_union_of_disjoint hdisj2]
    _ ≤ S₀.card := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _))

/-- For `n = 3`, `{a₀, z, z₀}` is a generating set of
`(starGraph (0 : Fin 3)).strongWeakEndMonoid` of minimum size. -/
theorem minGenSet_starGraph_strongWeakEndMonoid_three :
    ∃ G : Finset (starGraph (0 : Fin 3)).strongWeakEndMonoid,
      (G : Set (starGraph (0 : Fin 3)).strongWeakEndMonoid) =
        {⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
            (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
         ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
            (starGenZ_mem_endMonoid _)⟩,
         ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩} ∧
      Submonoid.closure (G : Set (starGraph (0 : Fin 3)).strongWeakEndMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (0 : Fin 3)).strongWeakEndMonoid := by
  classical
  let G : Finset (starGraph (0 : Fin 3)).strongWeakEndMonoid :=
    {⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
     ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starGenZ_mem_endMonoid _)⟩,
     ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩}
  have hGset : (G : Set (starGraph (0 : Fin 3)).strongWeakEndMonoid) =
      {⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
          (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
       ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
          (starGenZ_mem_endMonoid _)⟩,
       ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (0 : Fin 3)).strongWeakEndMonoid) =
      {starGenA 3 le_rfl, starGenZ 3 le_rfl, starGenZ0 3 le_rfl} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (0 : Fin 3)).strongWeakEndMonoid) = ⊤ := by
    refine closure_subtype_finset_eq_top _ G ?_
    have hsw_eq : (starGraph (0 : Fin 3)).strongWeakEndMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).strongWeakEndMonoid := rfl
    rw [himg, hsw_eq, ← closure_starGraph_strongWeakEndMonoid_gens le_rfl]
    change Submonoid.closure _ ≤ Submonoid.closure _
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact Submonoid.subset_closure (by simp)
    · rw [starGenB_three]; exact Submonoid.subset_closure (by simp)
    · rw [starGenE_three]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) 2
    · exact Submonoid.subset_closure (by simp)
    · exact Submonoid.subset_closure (by simp)
  have hle3 : G.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  exact ⟨G, hGset, hcl,
    le_antisymm (hle3.trans three_le_rank_starGraph_strongWeakEndMonoid_three)
      (Monoid.rank_le hcl)⟩

/-- For `n = 3`, `Monoid.rank (starGraph (0 : Fin 3)).strongWeakEndMonoid = 3`. -/
theorem rank_starGraph_strongWeakEndMonoid_three :
    Monoid.rank (starGraph (0 : Fin 3)).strongWeakEndMonoid = 3 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_strongWeakEndMonoid_three
  have hG3 : G = {⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
      ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starGenZ_mem_endMonoid _)⟩,
      ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle3 : Monoid.rank (starGraph (0 : Fin 3)).strongWeakEndMonoid ≤ 3 :=
    (Monoid.rank_le hGcl).trans (hG3 ▸ (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp)))))
  exact le_antisymm hle3 three_le_rank_starGraph_strongWeakEndMonoid_three

private lemma three_le_rank_starGraph_weakEndMonoid_three :
    3 ≤ Monoid.rank (starGraph (0 : Fin 3)).weakEndMonoid := by
  rw [Monoid.le_rank_iff]
  intro S hS
  classical
  let S₀ : Finset (Function.End (Fin 3))ᵐᵒᵖ := S.image Subtype.val
  have hS₀_card : S₀.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS₀_w : ∀ s ∈ S₀, s ∈ (starGraph (0 : Fin 3)).weakEndMonoid :=
    fun _ hs ↦ mem_submonoid_of_mem_image_val _ S hs
  have hS₀_gen : ∀ α ∈ (starGraph (0 : Fin 3)).weakEndMonoid,
      α ∈ Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ) :=
    fun _ hα ↦ mem_closure_image_val_of_closure_eq_top _ hS hα
  let P3 : Set (Function.End (Fin 3))ᵐᵒᵖ :=
    {γ | γ ∈ starSymZero 3 (by omega) ∨ γ.unop 1 = γ.unop 2}
  let Q3 : Set (Function.End (Fin 3))ᵐᵒᵖ :=
    {γ | γ ∈ starSymZero 3 (by omega) ∨ γ.unop 0 = γ.unop 1 ∨ γ.unop 0 = γ.unop 2}
  let S_sym := S₀.filter (fun s ↦ s ∈ starSymZero 3 (by omega))
  let S_notP := S₀.filter (fun s ↦ s ∉ P3)
  let S_notQ := S₀.filter (fun s ↦ s ∉ Q3)
  have sym_12 : ∀ u ∈ starSymZero 3 (by omega),
      (u.unop 1 = 1 ∧ u.unop 2 = 2) ∨ (u.unop 1 = 2 ∧ u.unop 2 = 1) := by
    intro u hu_sym
    have h1ne : u.unop 1 ≠ 0 := hu_sym.2.2 (1 : Fin 3) (by simp)
    have h2ne : u.unop 2 ≠ 0 := hu_sym.2.2 (2 : Fin 3) (by simp)
    have h12 : u.unop 1 ≠ u.unop 2 := hu_sym.1.1.ne (by decide)
    have h1lt : (u.unop 1).val < 3 := (u.unop 1).isLt
    have h2lt : (u.unop 2).val < 3 := (u.unop 2).isLt
    have h1v0 : (u.unop 1).val ≠ 0 := fun h ↦ h1ne (Fin.ext h)
    have h2v0 : (u.unop 2).val ≠ 0 := fun h ↦ h2ne (Fin.ext h)
    have h12v : (u.unop 1).val ≠ (u.unop 2).val := fun h ↦ h12 (Fin.ext h)
    simp only [Fin.ext_iff, Fin.val_one, Fin.val_two]
    omega
  have h_sym : 1 ≤ S_sym.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hcl_sym := closure_symZero_of_weakEndMonoid_gen le_rfl hS₀_w
      (fun α hα ↦ hS₀_gen α (endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) hα.2)))
    have ha_mem : starGenA 3 le_rfl ∈ starSymZero 3 (by omega) :=
      ⟨Finite.injective_iff_bijective.mp fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> first | rfl | exact absurd huv (by decide),
       starGenA_mem_starTZero _⟩
    rw [← hcl_sym] at ha_mem
    have hemp_set : ({s ∈ S₀ | s ∈ starSymZero 3 (by omega)} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) = ∅ := by
      ext s
      change (s ∈ S₀ ∧ s ∈ starSymZero 3 (by omega)) ↔ False
      refine ⟨fun h ↦ ?_, False.elim⟩
      have : s ∈ S_sym := Finset.mem_filter.mpr h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    rw [hemp_set, Submonoid.closure_empty] at ha_mem
    have h1 := congrArg (fun γ : (Function.End (Fin 3))ᵐᵒᵖ ↦ γ.unop 1) ha_mem
    exact absurd h1 (by decide)
  have h_notP : 1 ≤ S_notP.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ), γ ∈ P3 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        by_contra hnP
        have : s ∈ S_notP := Finset.mem_filter.mpr ⟨hs, hnP⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      | one => exact Or.inl (starSymZero 3 (by omega)).one_mem
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu_sym | hu_eq
        · rcases ihv with hv_sym | hv_eq
          · exact Or.inl ((starSymZero 3 (by omega)).mul_mem hu_sym hv_sym)
          · right; rw [endOp_mul_apply, endOp_mul_apply]
            rcases sym_12 u hu_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hv_eq]
        · right; rw [endOp_mul_apply, endOp_mul_apply, hu_eq]
    have hc_in := h_inv _ (hS₀_gen (starGenC 3 le_rfl)
      (starPTZero_le_starGraph_weakEndMonoid (by omega) (starGenC_mem_starPTZero _)))
    rcases hc_in with hc_sym | hc_eq
    · exact absurd (hc_sym.1.1 (by decide : (starGenC 3 le_rfl).unop 1 =
        (starGenC 3 le_rfl).unop 0)) (by decide)
    · exact absurd hc_eq (by decide)
  have h_notQ : 1 ≤ S_notQ.card := by
    rw [Finset.one_le_card]; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h_inv : ∀ γ ∈ Submonoid.closure (S₀ : Set (Function.End (Fin 3))ᵐᵒᵖ), γ ∈ Q3 := by
      intro γ hγ
      induction hγ using Submonoid.closure_induction with
      | mem s hs =>
        by_contra hnQ
        have : s ∈ S_notQ := Finset.mem_filter.mpr ⟨hs, hnQ⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      | one => exact Or.inl (starSymZero 3 (by omega)).one_mem
      | mul u v _ _ ihu ihv =>
        rcases ihu with hu_sym | hu_eq
        · rcases ihv with hv_sym | hv_eq
          · exact Or.inl ((starSymZero 3 (by omega)).mul_mem hu_sym hv_sym)
          · right
            have hu0 : u.unop 0 = 0 := hu_sym.2.1
            rw [endOp_mul_apply, endOp_mul_apply, endOp_mul_apply, hu0]
            rcases sym_12 u hu_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact hv_eq
            · exact hv_eq.symm
        · right; rw [endOp_mul_apply, endOp_mul_apply, endOp_mul_apply]
          rcases hu_eq with h01 | h02
          · left; rw [h01]
          · right; rw [h02]
    have hz_in := h_inv _ (hS₀_gen (starGenZ 3 le_rfl)
      (endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)))
    rcases hz_in with hz_sym | hz_eq
    · have hz0 := hz_sym.2.1
      rw [starGenZ_apply_zero] at hz0
      simp at hz0
    · exact absurd hz_eq (by decide)
  have hdisj1 : Disjoint S_sym S_notP :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 (Or.inl h1)
  have hdisj2 : Disjoint (S_sym ∪ S_notP) S_notQ :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 (Or.inl h1),
       Finset.disjoint_filter.mpr fun s hs hnP hnQ ↦ by
        have h12 : s.unop 1 ≠ s.unop 2 := fun h ↦ hnP (Or.inr h)
        have h01 : s.unop 0 ≠ s.unop 1 := fun h ↦ hnQ (Or.inr (Or.inl h))
        have h02 : s.unop 0 ≠ s.unop 2 := fun h ↦ hnQ (Or.inr (Or.inr h))
        have hbij : Function.Bijective s.unop :=
          Finite.injective_iff_bijective.mp fun u v huv ↦ by
            fin_cases u <;> fin_cases v <;>
              first | rfl | exact absurd huv h01 | exact absurd huv h02 |
                exact absurd huv h01.symm | exact absurd huv h12 |
                exact absurd huv h02.symm | exact absurd huv h12.symm
        have haut : s ∈ (starGraph (⟨0, by omega⟩ : Fin 3)).autSubmonoid :=
          (bijective_mem_weakEndMonoid_iff_mem_autSubmonoid _ hbij).mp (hS₀_w s hs)
        rw [starGraph_autSubmonoid_eq_starSymZero le_rfl] at haut
        exact hnP (Or.inl haut)⟩
  rw [← hS₀_card]
  calc
    3 = 1 + 1 + 1 := rfl
    _ ≤ S_sym.card + S_notP.card + S_notQ.card := by omega
    _ = (S_sym ∪ S_notP).card + S_notQ.card := by rw [Finset.card_union_of_disjoint hdisj1]
    _ = (S_sym ∪ S_notP ∪ S_notQ).card := by rw [Finset.card_union_of_disjoint hdisj2]
    _ ≤ S₀.card := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _))

/-- For `n = 3`, `{a₀, c₀, z}` is a generating set of
`(starGraph (0 : Fin 3)).weakEndMonoid` of minimum size. -/
theorem minGenSet_starGraph_weakEndMonoid_three :
    ∃ G : Finset (starGraph (0 : Fin 3)).weakEndMonoid,
      (G : Set (starGraph (0 : Fin 3)).weakEndMonoid) =
        {⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
         ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
            (starGenC_mem_starPTZero _)⟩,
         ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩} ∧
      Submonoid.closure (G : Set (starGraph (0 : Fin 3)).weakEndMonoid) = ⊤ ∧
      G.card = Monoid.rank (starGraph (0 : Fin 3)).weakEndMonoid := by
  classical
  let G : Finset (starGraph (0 : Fin 3)).weakEndMonoid :=
    {⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
     ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
        (starGenC_mem_starPTZero _)⟩,
     ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩}
  have hGset : (G : Set (starGraph (0 : Fin 3)).weakEndMonoid) =
      {⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
          (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
       ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
          (starGenC_mem_starPTZero _)⟩,
       ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩} := by
    simp [G]
  have himg : Subtype.val '' (G : Set (starGraph (0 : Fin 3)).weakEndMonoid) =
      {starGenA 3 le_rfl, starGenC 3 le_rfl, starGenZ 3 le_rfl} := by
    ext x; simp [G]
  have hcl : Submonoid.closure (G : Set (starGraph (0 : Fin 3)).weakEndMonoid) = ⊤ := by
    refine closure_subtype_finset_eq_top _ G ?_
    have hw_eq : (starGraph (0 : Fin 3)).weakEndMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).weakEndMonoid := rfl
    rw [himg, hw_eq, ← closure_starGraph_weakEndMonoid_gens le_rfl]
    change Submonoid.closure _ ≤ Submonoid.closure _
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact Submonoid.subset_closure (by simp)
    · rw [starGenB_three]; exact Submonoid.subset_closure (by simp)
    · rw [starGenE_three]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) 2
    · exact Submonoid.subset_closure (by simp)
    · exact Submonoid.subset_closure (by simp)
  have hle3 : G.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  exact ⟨G, hGset, hcl,
    le_antisymm (hle3.trans three_le_rank_starGraph_weakEndMonoid_three)
      (Monoid.rank_le hcl)⟩

/-- For `n = 3`, `Monoid.rank (starGraph (0 : Fin 3)).weakEndMonoid = 3`. -/
theorem rank_starGraph_weakEndMonoid_three :
    Monoid.rank (starGraph (0 : Fin 3)).weakEndMonoid = 3 := by
  classical
  obtain ⟨G, hGset, hGcl, _⟩ := minGenSet_starGraph_weakEndMonoid_three
  have hG3 : G = {⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩,
      ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
        (starGenC_mem_starPTZero _)⟩,
      ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _
        (starGenZ_mem_endMonoid _)⟩} :=
    Finset.ext fun x ↦ by simpa [Finset.mem_coe] using Set.ext_iff.mp hGset x
  have hle3 : Monoid.rank (starGraph (0 : Fin 3)).weakEndMonoid ≤ 3 :=
    (Monoid.rank_le hGcl).trans (hG3 ▸ (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp)))))
  exact le_antisymm hle3 three_le_rank_starGraph_weakEndMonoid_three

end RanksThree

end Papers.arxiv_2501_00222
