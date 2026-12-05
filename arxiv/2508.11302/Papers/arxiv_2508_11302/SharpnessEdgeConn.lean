module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11302.SharpnessHelpers

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Sharpness of Edge-Connectivity and $K_{1, r}$-Freeness (Proposition 8)

This module formalizes the three infinite sharpness counterexample families of Proposition 8
from Yoshimi Egawa, Mikio Kano, and Kenta Ozeki, *Spanning path-cycle systems with given
end-vertices in regular graphs (full version)* (`arXiv:2508.11302v1`), building on
`Papers.arxiv_2508_11302.SharpnessHelpers`, proved unconditionally in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_11302.infinite_odd_counterexamples_edgeConnectivity`
- `Papers.arxiv_2508_11302.infinite_even_counterexamples_edgeConnectivity`
- `Papers.arxiv_2508_11302.infinite_counterexamples_not_starFree`
- `Papers.arxiv_2508_11302.sharpness_proposition_eight`

## Source correspondence

- Section 3, even-$r$ edge-connectivity remark (line 407 of `arXiv:2508.11302v1`):
  re-exported via `isEdgeConnected_of_even_of_pred` from `SharpnessHelpers`.
- Section 3, Proposition 8 (`\label{prop-1}`, lines 411–532 of `arXiv:2508.11302v1`):
  `infinite_odd_counterexamples_edgeConnectivity`,
  `infinite_even_counterexamples_edgeConnectivity`,
  `infinite_counterexamples_not_starFree`,
  `sharpness_proposition_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11302

open scoped BigOperators

/-! ### 1. Generic Cut Bound for Star-of-Blocks Graphs -/

private lemma cutPairs_lift_block {S : Type*} [Fintype S] [DecidableEq S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    [DecidableRel (blockGraph r m L hL).Adj]
    (C : Finset (S ⊕ (Fin B × BlockVert r L))) (j : Fin B) :
    let Aj : Finset (BlockVert r L) := Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C
    (cutPairs (blockGraph r m L hL) Aj).card ≤
      ((cutPairs (starBlocksGraph hr hL wire) C).filter fun p ↦
        (∃ u, p.1 = .inr (j, u)) ∧ (∃ v, p.2 = .inr (j, v))).card := by
  classical
  intro Aj
  refine Finset.card_le_card_of_injOn
    (fun p ↦ (Sum.inr (j, p.1), Sum.inr (j, p.2))) ?_ ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := mem_cutPairs_iff.mp hp
    have huC : Sum.inr (j, u) ∈ C := (Finset.mem_filter.mp hu).2
    have hvC : Sum.inr (j, v) ∉ C := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    exact Finset.mem_filter.mpr ⟨mem_cutPairs_iff.mpr ⟨huC, hvC, ⟨rfl, hadj⟩⟩, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    exact Prod.ext (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj heq).1)).2
      (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj heq).2)).2

private lemma cutPairs_disj_block_union {S : Type*} [Fintype S] [DecidableEq S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    [DecidableRel (blockGraph r m L hL).Adj]
    (C : Finset (S ⊕ (Fin B × BlockVert r L))) :
    let crossPart := (cutPairs (starBlocksGraph hr hL wire) C).filter fun p ↦
      (∃ x, p.1 = .inl x) ∨ (∃ x, p.2 = .inl x)
    (∑ j : Fin B, (cutPairs (blockGraph r m L hL)
      (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C)).card) + crossPart.card ≤
      (cutPairs (starBlocksGraph hr hL wire) C).card := by
  classical
  intro crossPart
  let blockPart (j : Fin B) := (cutPairs (starBlocksGraph hr hL wire) C).filter fun p ↦
    (∃ u, p.1 = .inr (j, u)) ∧ (∃ v, p.2 = .inr (j, v))
  let bUnion := (Finset.univ : Finset (Fin B)).biUnion blockPart
  have hsub1 : bUnion ⊆ cutPairs (starBlocksGraph hr hL wire) C := by
    intro p hp; obtain ⟨j, -, hjp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hjp).1
  have hsub2 : crossPart ⊆ cutPairs (starBlocksGraph hr hL wire) C := Finset.filter_subset _ _
  have hdisj_cb : Disjoint bUnion crossPart := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨j, -, hjp⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (Finset.mem_filter.mp hjp).2
    rcases (Finset.mem_filter.mp hp2).2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hu] at hx; cases hx
    · rw [hv] at hx; cases hx
  have hpdisj : ((Finset.univ : Finset (Fin B)) : Set (Fin B)).PairwiseDisjoint blockPart := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨⟨u₁, hu1⟩, -⟩ := (Finset.mem_filter.mp hp1).2
    obtain ⟨⟨u₂, hu2⟩, -⟩ := (Finset.mem_filter.mp hp2).2
    rw [hu1] at hu2
    exact hne (Prod.mk.inj (Sum.inr.inj hu2)).1
  have hsum_le : ∑ j : Fin B, (cutPairs (blockGraph r m L hL)
      (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C)).card ≤ bUnion.card := by
    rw [Finset.card_biUnion hpdisj]
    exact Finset.sum_le_sum fun j _ ↦ cutPairs_lift_block hr hL wire C j
  have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hdisj_cb] at hle
  omega

private lemma starBlocks_cut_via_matching {S : Type*} [Fintype S] [DecidableEq S]
    {r m L B k : ℕ} [NeZero L] (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    [DecidableRel (blockGraph r m L hL).Adj]
    (hk_block : ∀ A : Finset (BlockVert r L), A.Nonempty → Aᶜ.Nonempty →
      k ≤ (cutPairs (blockGraph r m L hL) A).card)
    (hk_match : ∀ (C : Finset (S ⊕ (Fin B × BlockVert r L))),
      (∀ j : Fin B,
        (∀ u : BlockVert r L, Sum.inr (j, u) ∈ C) ∨
        (∀ u : BlockVert r L, Sum.inr (j, u) ∉ C)) →
      C.Nonempty → Cᶜ.Nonempty →
      k ≤ (cutPairs (starBlocksGraph hr hL wire) C).card) :
    (starBlocksGraph hr hL wire).IsEdgeConnected k := by
  classical
  let G := starBlocksGraph hr hL wire
  rw [isEdgeConnected_iff_forall_card_cutPairs]
  intro C hC hCc
  let isSplitBlk (j : Fin B) : Prop :=
    (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C).Nonempty ∧
    (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C)ᶜ.Nonempty
  by_cases hex_split : ∃ j : Fin B, isSplitBlk j
  · obtain ⟨j, hj1, hj2⟩ := hex_split
    have hsplit_le := cutPairs_disj_block_union hr hL wire C
    have hsingle := Finset.single_le_sum (f := fun j : Fin B ↦
      (cutPairs (blockGraph r m L hL) (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C)).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact (hk_block _ hj1 hj2).trans (hsingle.trans (by omega))
  · push Not at hex_split
    refine hk_match C (fun j ↦ ?_) hC hCc
    by_cases h1 : (Finset.univ.filter fun u ↦ Sum.inr (j, u) ∈ C).Nonempty
    · refine Or.inl fun u ↦ ?_
      by_contra hu
      exact hex_split j ⟨h1, ⟨u, Finset.mem_compl.mpr fun h ↦ hu (Finset.mem_filter.mp h).2⟩⟩
    · refine Or.inr fun u hu ↦ h1 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private lemma starBlocks_cut_sum_of_monochrome {S : Type*} [Fintype S] [DecidableEq S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    (C : Finset (S ⊕ (Fin B × BlockVert r L)))
    (hmono : ∀ j : Fin B,
      (∀ u : BlockVert r L, Sum.inr (j, u) ∈ C) ∨
      (∀ u : BlockVert r L, Sum.inr (j, u) ∉ C)) :
    let Sin := (Finset.univ : Finset S).filter fun x ↦ Sum.inl x ∈ C
    let Sout := (Finset.univ : Finset S).filter fun x ↦ Sum.inl x ∉ C
    let Jin := (Finset.univ : Finset (Fin B)).filter fun j ↦ ∀ u, Sum.inr (j, u) ∈ C
    let Jout := (Finset.univ : Finset (Fin B)).filter fun j ↦ ∀ u, Sum.inr (j, u) ∉ C
    (cutPairs (starBlocksGraph hr hL wire) C).card =
      ((Jin ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ wire p.1 p.2 ∈ Sout).card +
      ((Jout ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ wire p.1 p.2 ∈ Sin).card := by
  classical
  intro Sin Sout Jin Jout
  let G := starBlocksGraph hr hL wire
  let E1 := (Jin ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ wire p.1 p.2 ∈ Sout
  let E2 := (Jout ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ wire p.1 p.2 ∈ Sin
  let toE1 : Fin B × Fin (2 * m) → (S ⊕ (Fin B × BlockVert r L)) × (S ⊕ (Fin B × BlockVert r L)) :=
    fun p ↦ (Sum.inr (p.1, blockAtt (m := m) (L := L) hr p.2), Sum.inl (wire p.1 p.2))
  let toE2 : Fin B × Fin (2 * m) → (S ⊕ (Fin B × BlockVert r L)) × (S ⊕ (Fin B × BlockVert r L)) :=
    fun p ↦ (Sum.inl (wire p.1 p.2), Sum.inr (p.1, blockAtt (m := m) (L := L) hr p.2))
  have hdisj : Disjoint (E1.image toE1) (E2.image toE2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
    cases (Prod.mk.inj heq).1
  have hinj1 : Function.Injective toE1 := by
    intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    obtain ⟨rfl, ht⟩ := Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).1)
    exact Prod.ext rfl (blockAtt_injective hr hL ht)
  have hinj2 : Function.Injective toE2 := by
    intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    obtain ⟨rfl, ht⟩ := Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)
    exact Prod.ext rfl (blockAtt_injective hr hL ht)
  have heq_cut : cutPairs G C = (E1.image toE1) ∪ (E2.image toE2) := by
    ext ⟨v₁, v₂⟩
    simp only [mem_cutPairs_iff, Finset.mem_union, Finset.mem_image, toE1, toE2]
    constructor
    · rintro ⟨hv₁, hv₂, hadj⟩
      rcases v₁ with x₁ | ⟨j₁, u₁⟩ <;> rcases v₂ with x₂ | ⟨j₂, u₂⟩
      · exact False.elim hadj
      · obtain ⟨t, rfl, rfl⟩ := hadj
        refine Or.inr ⟨(j₂, t), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, by simpa [Sin] using hv₁⟩, rfl⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j₂, ?_⟩
        rcases hmono j₂ with h | h
        · exact absurd (h _) hv₂
        · exact h
      · obtain ⟨t, rfl, rfl⟩ := hadj
        refine Or.inl ⟨(j₁, t), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, by simpa [Sout] using hv₂⟩, rfl⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j₁, ?_⟩
        rcases hmono j₁ with h | h
        · exact h
        · exact absurd hv₁ (h _)
      · obtain ⟨rfl, _⟩ := hadj
        rcases hmono j₁ with h | h
        · exact absurd (h u₂) hv₂
        · exact absurd hv₁ (h u₁)
    · rintro (⟨⟨j, t⟩, hm, heq⟩ | ⟨⟨j, t⟩, hm, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hj_prod, hx⟩ := Finset.mem_filter.mp hm
        obtain ⟨hj, -⟩ := Finset.mem_product.mp hj_prod
        exact ⟨(Finset.mem_filter.mp hj).2 _, (Finset.mem_filter.mp hx).2, ⟨t, rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hj_prod, hx⟩ := Finset.mem_filter.mp hm
        obtain ⟨hj, -⟩ := Finset.mem_product.mp hj_prod
        exact ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hj).2 _, ⟨t, rfl, rfl⟩⟩
  rw [heq_cut, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2]

/-! ### 2. Shared `ZMod` Helpers and Cut-Shift Inequalities -/

private lemma zmod_cast_inj_of_lt {L a b : ℕ} (ha : a < L) (hb : b < L)
    (heq : (a : ZMod L) = (b : ZMod L)) : a = b := by
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, heq]

private lemma zmod_neg_one_eq_cast (L : ℕ) (hL : 1 ≤ L) :
    (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
  have h1 : (((L - 1 : ℕ) : ZMod L) + 1) = 0 := by
    have : ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) = (((L - 1 + 1 : ℕ)) : ZMod L) :=
      (Nat.cast_add (L - 1) 1).symm
    rw [Nat.cast_one] at this
    rw [this, show L - 1 + 1 = L by omega, ZMod.natCast_self]
  linear_combination -h1

private def crossShift {M : ℕ} [NeZero M] (A B : Finset (ZMod M)) (k : ZMod M) :
    Finset (ZMod M) :=
  Finset.univ.filter fun y ↦ ¬ (y ∈ A ↔ y + k ∈ B)

private lemma crossShift_triangle {M : ℕ} [NeZero M] (K B : Finset (ZMod M))
    (s₁ s₂ : ZMod M) :
    (crossShift B B (s₂ - s₁)).card ≤
      (crossShift K B s₁).card + (crossShift K B s₂).card := by
  refine (Finset.card_le_card_of_injOn (fun y ↦ y - s₁) ?_
    (fun _ _ _ _ h ↦ sub_left_injective h)).trans (Finset.card_union_le _ _)
  intro y hy
  have hnot : ¬ (y ∈ B ↔ y + (s₂ - s₁) ∈ B) := (Finset.mem_filter.mp hy).2
  by_cases h1 : y - s₁ ∈ crossShift K B s₁
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 ↦ ?_⟩)
    have h1' : y - s₁ ∈ K ↔ (y - s₁) + s₁ ∈ B := by
      by_contra hc
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [sub_add_cancel] at h1'
    have h2' : y - s₁ ∈ K ↔ y + (s₂ - s₁) ∈ B := by
      rwa [show (y - s₁) + s₂ = y + (s₂ - s₁) by ring] at h2
    exact hnot (h1'.symm.trans h2')

private lemma even_card_crossShift {M : ℕ} [NeZero M] (B : Finset (ZMod M)) (k : ZMod M) :
    Even (crossShift B B k).card := by
  let B' : Finset (ZMod M) := B.image (· - k)
  have hcard_eq : B'.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h ↦ sub_left_injective h)
  have hB'_mem : ∀ y : ZMod M, y ∈ B' ↔ y + k ∈ B := fun y ↦
    ⟨fun h ↦ by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h; rwa [sub_add_cancel],
     fun h ↦ Finset.mem_image.mpr ⟨y + k, h, add_sub_cancel_right y k⟩⟩
  have hpart : crossShift B B k = (B \ B') ∪ (B' \ B) := by
    ext y
    simp only [crossShift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, hB'_mem]
    tauto
  have hdisj : Disjoint (B \ B') (B' \ B) := by
    rw [Finset.disjoint_left]
    intro _ h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have heq1 := Finset.card_sdiff_add_card_inter B B'
  have heq2 := Finset.card_sdiff_add_card_inter B' B
  rw [Finset.inter_comm B' B] at heq2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  exact ⟨(B \ B').card, by omega⟩

private lemma two_le_card_crossShift_of_coprime {M : ℕ} [NeZero M]
    {B : Finset (ZMod M)} (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    {k : ℕ} (hcop : Nat.Coprime k M) :
    2 ≤ (crossShift B B (k : ZMod M)).card := by
  have hev := even_card_crossShift B (k : ZMod M)
  have hne : (crossShift B B (k : ZMod M)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hstep : ∀ y : ZMod M, y ∈ B ↔ y + (k : ZMod M) ∈ B := fun y ↦ by
      by_contra hnot
      have hmem : y ∈ crossShift B B (k : ZMod M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    have hall : ∀ n : ℕ, ∀ y : ZMod M, y ∈ B ↔ y + (n : ZMod M) * (k : ZMod M) ∈ B := fun n ↦ by
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact (ih y).trans (hstep _)
    obtain ⟨y₁, hy₁⟩ := hB
    obtain ⟨y₂, hy₂⟩ := hBc
    rw [Finset.mem_compl] at hy₂
    let u := ZMod.unitOfCoprime k hcop
    let z : ZMod M := (y₂ - y₁) * (u⁻¹ : (ZMod M)ˣ)
    have hz_eq : y₁ + (z.val : ZMod M) * (k : ZMod M) = y₂ := by
      have hu : (u : ZMod M) = (k : ZMod M) := ZMod.coe_unitOfCoprime k hcop
      rw [ZMod.natCast_zmod_val, ← hu]
      dsimp [z]
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_sub_cancel]
    exact hy₂ (hz_eq ▸ (hall z.val y₁).mp hy₁)
  obtain ⟨c, hc⟩ := hev
  have hpos := Finset.card_pos.mpr hne
  omega

private lemma card_crossShift_one_of_two_eq_zero {d : ℕ} [NeZero (4 * d)]
    {B : Finset (ZMod (4 * d))} (hB : B.Nonempty) (hBc : Bᶜ.Nonempty)
    (h2 : (crossShift B B 2).card = 0) :
    (crossShift B B 1).card = 4 * d := by
  have hstep2 : ∀ y : ZMod (4 * d), y ∈ B ↔ y + 2 ∈ B := fun y ↦ by
    by_contra hnot
    have hmem : y ∈ crossShift B B 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [Finset.card_eq_zero.mp h2] at hmem; exact Finset.notMem_empty _ hmem
  have heven : ∀ k : ℕ, (0 : ZMod (4 * d)) ∈ B ↔ (2 * k : ZMod (4 * d)) ∈ B := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simpa [mul_add, ← add_assoc] using ih.trans (hstep2 (2 * k))
  have hodd : ∀ k : ℕ, (1 : ZMod (4 * d)) ∈ B ↔ (2 * k + 1 : ZMod (4 * d)) ∈ B := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih.trans (hstep2 (2 * k + 1))
      rwa [show 2 * ((k + 1 : ℕ) : ZMod (4 * d)) + 1 = 2 * (k : ZMod (4 * d)) + 1 + 2 by
        push_cast; ring]
  have h01_ne : ¬ ((0 : ZMod (4 * d)) ∈ B ↔ (1 : ZMod (4 * d)) ∈ B) := by
    intro h01; obtain ⟨u, hu⟩ := hB; obtain ⟨v, hv⟩ := hBc; rw [Finset.mem_compl] at hv
    have hall : ∀ z : ZMod (4 * d), (0 : ZMod (4 * d)) ∈ B ↔ z ∈ B := fun z ↦ by
      rcases Nat.even_or_odd z.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hz : (z.val : ZMod (4 * d)) = 2 * (k : ZMod (4 * d)) := by rw [hk]; push_cast; ring
        simpa [ZMod.natCast_zmod_val, ← hz] using heven k
      · have hz : (z.val : ZMod (4 * d)) = 2 * (k : ZMod (4 * d)) + 1 := by
          rw [hk]; push_cast; ring
        simpa [ZMod.natCast_zmod_val, ← hz] using h01.trans (hodd k)
    exact hv ((hall v).mp ((hall u).mpr hu))
  have h_univ : crossShift B B 1 = Finset.univ := by
    ext z; simp only [crossShift, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Nat.even_or_odd z.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hz : z = 2 * (k : ZMod (4 * d)) := by
        rw [← ZMod.natCast_zmod_val z, hk]; push_cast; ring
      rw [hz]; exact fun h ↦ h01_ne ((heven k).trans (h.trans (hodd k).symm))
    · have hz : z = 2 * (k : ZMod (4 * d)) + 1 := by
        rw [← ZMod.natCast_zmod_val z, hk]; push_cast; ring
      have hz1 : z + 1 = 2 * ((k + 1 : ℕ) : ZMod (4 * d)) := by rw [hz]; push_cast; ring
      rw [hz1, hz]; exact fun h ↦ h01_ne ((heven (k + 1)).trans (h.symm.trans (hodd k).symm))
  rw [h_univ, Finset.card_univ, ZMod.card]

private lemma two_mul_le_sum_range_paired (g : ℕ → ℕ)
    (hg : ∀ i, 2 ≤ g i + g (i + 1)) (base : ℕ) :
    ∀ n : ℕ, 2 * n ≤ ∑ i ∈ Finset.range (2 * n), g (base + i)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hih := two_mul_le_sum_range_paired g hg base n
    have hpair := hg (base + 2 * n)
    rw [show base + 2 * n + 1 = base + (2 * n + 1) by omega] at hpair
    omega

/-! ### 3. Even `r ≥ 4` Case (`infinite_even_counterexamples_edgeConnectivity`) -/

private def evenWire (m : ℕ) :
    Fin (2 * m + 2) → Fin (2 * m) → ZMod (2 * m) :=
  fun j t ↦
    if j.1 < 2 * m then
      if t.1 = 0 then (j.1 : ZMod (2 * m))
      else (j.1 : ZMod (2 * m)) + ((t.1 - 1 : ℕ) : ZMod (2 * m))
    else (t.1 : ZMod (2 * m))

private lemma evenWire_deg_S {m : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] (x : ZMod (2 * m)) :
    ((Finset.univ : Finset (Fin (2 * m + 2) × Fin (2 * m))).filter
      fun p ↦ evenWire m p.1 p.2 = x).card = 2 * m + 2 := by
  let d := 2 * m
  have hd : 2 ≤ d := by omega
  let P := (Finset.univ : Finset (Fin (d + 2) × Fin d)).filter
    fun p ↦ evenWire m p.1 p.2 = x
  let P₁ := P.filter fun p ↦ d ≤ p.1.1
  let P₂ := P.filter fun p ↦ p.1.1 < d ∧ p.2.1 = 0
  let P₃ := P.filter fun p ↦ p.1.1 < d ∧ 0 < p.2.1
  have hP₁ : P₁.card = 2 := by
    let pA : Fin (d + 2) × Fin d := (⟨d, by omega⟩, ⟨x.val, x.val_lt⟩)
    let pB : Fin (d + 2) × Fin d := (⟨d + 1, by omega⟩, ⟨x.val, x.val_lt⟩)
    have hne : pA ≠ pB := fun h ↦ by
      have := congrArg (fun p : Fin (d + 2) × Fin d ↦ p.1.1) h
      simp [pA, pB] at this
    have heq : P₁ = {pA, pB} := by
      ext ⟨j, t⟩
      simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hj⟩
        have hnot : ¬ j.1 < 2 * m := by dsimp [d] at hj; omega
        dsimp [evenWire] at hw
        simp only [hnot, ↓reduceIte] at hw
        have ht_eq : t.1 = x.val := by
          rw [← ZMod.val_natCast_of_lt t.2, hw]
        rcases (by omega : j.1 = d ∨ j.1 = d + 1) with hj1 | hj1
        · exact Or.inl (Prod.ext (Fin.ext hj1) (Fin.ext ht_eq))
        · exact Or.inr (Prod.ext (Fin.ext hj1) (Fin.ext ht_eq))
      · rintro (heq | heq)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨?_, by simp⟩
          dsimp [evenWire, pA, d]
          split_ifs <;> first | omega | exact ZMod.natCast_zmod_val x
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨?_, by dsimp [d]; omega⟩
          dsimp [evenWire, pB, d]
          split_ifs <;> first | omega | exact ZMod.natCast_zmod_val x
    rw [heq, Finset.card_pair hne]
  have hP₂ : P₂.card = 1 := by
    let p0 : Fin (d + 2) × Fin d := (⟨x.val, by have := x.val_lt; omega⟩, ⟨0, by omega⟩)
    have heq : P₂ = {p0} := by
      ext ⟨j, t⟩
      simp only [P₂, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hj, ht⟩
        have hj' : j.1 < 2 * m := hj
        dsimp [evenWire] at hw
        simp only [hj', ht, ↓reduceIte] at hw
        have hj_eq : j.1 = x.val := by
          rw [← ZMod.val_natCast_of_lt hj, hw]
        exact Prod.ext (Fin.ext hj_eq) (Fin.ext ht)
      · rintro heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hxl : x.val < 2 * m := x.val_lt
        refine ⟨?_, hxl, rfl⟩
        dsimp [evenWire, p0]
        simp only [hxl, ↓reduceIte, ZMod.natCast_zmod_val]
    rw [heq, Finset.card_singleton]
  have hP₃ : P₃.card = d - 1 := by
    let T := (Finset.univ : Finset (Fin d)).erase ⟨0, by omega⟩
    let φ : Fin d → Fin (d + 2) × Fin d := fun t ↦
      (⟨(x - ((t.1 - 1 : ℕ) : ZMod d)).val,
        by have := ZMod.val_lt (x - ((t.1 - 1 : ℕ) : ZMod d)); omega⟩, t)
    have hcard_T : T.card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_T]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      obtain ⟨-, -, ht⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ t⟩
      have hv : t.1 = 0 := congrArg Fin.val h
      dsimp only at ht
      omega
    · rintro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ (rfl : t₁ = t₂)
      obtain ⟨hw₁, hj₁, ht₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hw₂, hj₂, ht₂⟩ := Finset.mem_filter.mp hp₂
      dsimp only at hj₁ ht₁ hj₂ ht₂
      have hw₁' := (Finset.mem_filter.mp hw₁).2
      have hw₂' := (Finset.mem_filter.mp hw₂).2
      have hj₁' : j₁.1 < 2 * m := hj₁
      have hj₂' : j₂.1 < 2 * m := hj₂
      dsimp [evenWire] at hw₁' hw₂'
      split_ifs at hw₁' hw₂' <;> try omega
      have hcast : (j₁.1 : ZMod d) = (j₂.1 : ZMod d) := by
        linear_combination hw₁' - hw₂'
      exact Prod.ext (Fin.ext (zmod_cast_inj_of_lt hj₁ hj₂ hcast)) rfl
    · intro t ht
      have ht0 : t.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase ht) (Fin.ext h)
      refine ⟨φ t, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ZMod.val_lt _,
          Nat.pos_of_ne_zero ht0⟩, rfl⟩
      dsimp [evenWire, φ]
      have hlt : (x - ((t.1 - 1 : ℕ) : ZMod d)).val < 2 * m := ZMod.val_lt _
      simp only [hlt, ht0, ↓reduceIte, ZMod.natCast_zmod_val, sub_add_cancel]
  have hu1 : P = P₁ ∪ (P₂ ∪ P₃) := by
    ext p
    by_cases hp : p ∈ P
    · simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, hp, true_and, true_iff]
      dsimp [d]; omega
    · simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, hp, false_and, or_self]
  have hd1 : Disjoint P₁ (P₂ ∪ P₃) := by
    rw [Finset.disjoint_left]
    intro p h1 h23
    obtain ⟨-, hp1⟩ := Finset.mem_filter.mp h1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact absurd (Finset.mem_filter.mp h2).2.1 (by omega)
    · exact absurd (Finset.mem_filter.mp h3).2.1 (by omega)
  have hd2 : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]
    intro p h2 h3
    have h2' := (Finset.mem_filter.mp h2).2.2
    have h3' := (Finset.mem_filter.mp h3).2.2
    omega
  change P.card = 2 * m + 2
  rw [hu1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hP₁, hP₂, hP₃]
  dsimp [d]
  omega

private lemma evenWire_cut_hit_bound {m : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)]
    (J : Finset (Fin (2 * m + 2))) (T : Finset (ZMod (2 * m))) :
    (J.card - 1) * T.card ≤
      ((J ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter
        fun p ↦ evenWire m p.1 p.2 ∈ T).card := by
  let d := 2 * m
  let Bad := (J ×ˢ T).filter fun p : Fin (d + 2) × ZMod d ↦
    p.1.1 < d ∧ (p.1.1 : ZMod d) = p.2 + 1
  let Good := (J ×ˢ T) \ Bad
  have hBad : Bad.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn Prod.snd
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2) ?_
    intro ⟨j₁, x₁⟩ h₁ ⟨j₂, x₂⟩ h₂ (hx : x₁ = x₂)
    subst hx
    obtain ⟨_, hj₁, he₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, hj₂, he₂⟩ := Finset.mem_filter.mp h₂
    exact Prod.ext (Fin.ext (zmod_cast_inj_of_lt hj₁ hj₂ (he₁.trans he₂.symm))) rfl
  have hGood : (J.card - 1) * T.card ≤ Good.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (s := Bad) (t := J ×ˢ T)
      (Finset.filter_subset _ _)
    rw [Finset.card_product] at hs
    change Good.card + Bad.card = J.card * T.card at hs
    rcases Nat.eq_zero_or_pos J.card with h0 | hpos
    · rw [h0]; simp
    · have hmul : (J.card - 1) * T.card + T.card = J.card * T.card := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
  let hitT : Fin (d + 2) → ZMod d → Fin d := fun j x ↦
    if hj : j.1 < d then
      ⟨((x - (j.1 : ZMod d)).val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    else ⟨x.val, ZMod.val_lt x⟩
  have hhit_eq : ∀ j x, ¬ (j.1 < d ∧ (j.1 : ZMod d) = x + 1) → evenWire m j (hitT j x) = x := by
    intro j x hgood
    by_cases hj : j.1 < d
    · have hne : (j.1 : ZMod d) ≠ x + 1 := fun h ↦ hgood ⟨hj, h⟩
      let k := (x - (j.1 : ZMod d)).val
      have hk_lt : k < d := ZMod.val_lt _
      have hk_ne : k ≠ d - 1 := fun hk_eq ↦ hne <| by
        have hsub : x - (j.1 : ZMod d) = -1 := by
          rw [← ZMod.natCast_zmod_val (x - (j.1 : ZMod d)),
            show (x - (j.1 : ZMod d)).val = d - 1 from hk_eq,
            ← zmod_neg_one_eq_cast d (by omega)]
        linear_combination -hsub
      have hk1_lt : k + 1 < d := by omega
      have hval : (hitT j x).1 = k + 1 := by
        dsimp [hitT]
        split_ifs
        · exact Nat.mod_eq_of_lt hk1_lt
        · contradiction
      have hj2m : j.1 < 2 * m := hj
      dsimp [evenWire]
      simp only [hj2m, ↓reduceIte]
      split_ifs
      · omega
      · rw [hval]; simp [k]
    · have hj2m : ¬ j.1 < 2 * m := hj
      dsimp [evenWire, hitT]
      simp only [hj2m, ↓reduceIte]
      split_ifs
      · contradiction
      · exact ZMod.natCast_zmod_val x
  refine hGood.trans (Finset.card_le_card_of_injOn (fun p ↦ (p.1, hitT p.1 p.2)) ?_ ?_)
  · rintro ⟨j, x⟩ hp
    obtain ⟨hjx, hnotbad⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hj, hx⟩ := Finset.mem_product.mp hjx
    have hgood : ¬ (j.1 < d ∧ (j.1 : ZMod d) = x + 1) := fun hb ↦
      hnotbad (Finset.mem_filter.mpr ⟨hjx, hb⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, ?_⟩
    rwa [hhit_eq j x hgood]
  · rintro ⟨j₁, x₁⟩ hp₁ ⟨j₂, x₂⟩ hp₂ heq
    obtain ⟨hj₁, hnot₁⟩ := Finset.mem_sdiff.mp hp₁
    obtain ⟨hj₂, hnot₂⟩ := Finset.mem_sdiff.mp hp₂
    have hg₁ : ¬ (j₁.1 < d ∧ (j₁.1 : ZMod d) = x₁ + 1) := fun hb ↦
      hnot₁ (Finset.mem_filter.mpr ⟨hj₁, hb⟩)
    have hg₂ : ¬ (j₂.1 < d ∧ (j₂.1 : ZMod d) = x₂ + 1) := fun hb ↦
      hnot₂ (Finset.mem_filter.mpr ⟨hj₂, hb⟩)
    obtain ⟨rfl, ht_eq⟩ := Prod.mk.inj heq
    have hx_eq := congrArg (evenWire m j₁) ht_eq
    rw [hhit_eq j₁ x₁ hg₁, hhit_eq j₁ x₂ hg₂] at hx_eq
    exact Prod.ext rfl hx_eq

private lemma evenWire_isEdgeConnected {m L : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero L]
    (hL : 2 * m + 6 ≤ L) :
    (starBlocksGraph (S := ZMod (2 * m)) (r := 2 * m + 2) (m := m) (L := L) (B := 2 * m + 2)
      (by omega) hL (evenWire m)).IsEdgeConnected (2 * m) := by
  classical
  let d := 2 * m
  refine starBlocks_cut_via_matching (by omega) hL (evenWire m)
    (fun A hA hAc ↦ by
      simpa using blockGraph_cutPairs_ge_r_sub_two (by omega : 4 ≤ 2 * m + 2) hL hA hAc)
    (fun C hmono hC hCc ↦ ?_)
  rw [starBlocks_cut_sum_of_monochrome (by omega) hL (evenWire m) C hmono]
  let Sin := (Finset.univ : Finset (ZMod d)).filter fun x ↦ Sum.inl x ∈ C
  let Sout := (Finset.univ : Finset (ZMod d)).filter fun x ↦ Sum.inl x ∉ C
  let Jin := (Finset.univ : Finset (Fin (d + 2))).filter fun j ↦ ∀ u, Sum.inr (j, u) ∈ C
  let Jout := (Finset.univ : Finset (Fin (d + 2))).filter fun j ↦ ∀ u, Sum.inr (j, u) ∉ C
  let E1 := (Jin ×ˢ (Finset.univ : Finset (Fin d))).filter fun p ↦ evenWire m p.1 p.2 ∈ Sout
  let E2 := (Jout ×ˢ (Finset.univ : Finset (Fin d))).filter fun p ↦ evenWire m p.1 p.2 ∈ Sin
  change d ≤ E1.card + E2.card
  by_cases hSin : Sin.Nonempty
  · by_cases hSout : Sout.Nonempty
    · by_cases hJin : Jin.Nonempty
      · by_cases hJout : Jout.Nonempty
        · have hb1 := evenWire_cut_hit_bound hm Jin Sout
          have hb2 := evenWire_cut_hit_bound hm Jout Sin
          have h1 : Jin.card - 1 ≤ E1.card :=
            (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hSout)).trans hb1
          have h2 : Jout.card - 1 ≤ E2.card :=
            (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hSin)).trans hb2
          have hdisj : Disjoint Jin Jout := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_filter.mp h2).2 (0, ⟨0, by omega⟩)
              ((Finset.mem_filter.mp h1).2 (0, ⟨0, by omega⟩))
          have hu : Jin ∪ Jout = Finset.univ := by
            ext j; simp only [Jin, Jout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            exact hmono j
          have hsum_J : Jin.card + Jout.card = d + 2 := by
            rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
          have hpos1 := Finset.card_pos.mpr hJin
          have hpos2 := Finset.card_pos.mpr hJout
          omega
        · push Not at hJout
          obtain ⟨x, hx⟩ := hSout
          have hsub : ((Finset.univ : Finset (Fin (2 * m + 2) × Fin (2 * m))).filter
              fun p ↦ evenWire m p.1 p.2 = x) ⊆ E1 := by
            rintro ⟨j, t⟩ hp
            obtain ⟨-, hwx⟩ := Finset.mem_filter.mp hp
            have hj_in : j ∈ Jin := by
              rcases hmono j with h | h
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              · have hm_j : j ∈ Jout := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
                rw [hJout] at hm_j
                exact False.elim (Finset.notMem_empty j hm_j)
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj_in, Finset.mem_univ t⟩,
              hwx.symm ▸ hx⟩
          have hc := evenWire_deg_S hm x
          have hle := Finset.card_le_card hsub
          dsimp [d]
          omega
      · push Not at hJin
        obtain ⟨x, hx⟩ := hSin
        have hsub : ((Finset.univ : Finset (Fin (2 * m + 2) × Fin (2 * m))).filter
            fun p ↦ evenWire m p.1 p.2 = x) ⊆ E2 := by
          rintro ⟨j, t⟩ hp
          obtain ⟨-, hwx⟩ := Finset.mem_filter.mp hp
          have hj_out : j ∈ Jout := by
            rcases hmono j with h | h
            · have hm_j : j ∈ Jin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hJin] at hm_j
              exact False.elim (Finset.notMem_empty j hm_j)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj_out, Finset.mem_univ t⟩,
            hwx.symm ▸ hx⟩
        have hc := evenWire_deg_S hm x
        have hle := Finset.card_le_card hsub
        dsimp [d]
        omega
    · push Not at hSout
      have hJout : Jout.Nonempty := by
        obtain ⟨v, hv⟩ := hCc; rw [Finset.mem_compl] at hv
        rcases v with x | ⟨j, u⟩
        · have hm_x : x ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩
          rw [hSout] at hm_x
          exact False.elim (Finset.notMem_empty x hm_x)
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (hmono j).resolve_left fun h ↦ hv (h u)⟩⟩
      obtain ⟨j, hj⟩ := hJout
      have hsub : (Finset.univ.map ⟨fun t : Fin d ↦ (j, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ⊆
          E2 := by
        intro p hp
        obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ t⟩, ?_⟩
        by_contra hnot
        have hm_w : evenWire m j t ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        rw [hSout] at hm_w
        exact Finset.notMem_empty _ hm_w
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
      dsimp [d] at hle ⊢
      omega
  · push Not at hSin
    have hJin : Jin.Nonempty := by
      obtain ⟨v, hv⟩ := hC
      rcases v with x | ⟨j, u⟩
      · have hm_x : x ∈ Sin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩
        rw [hSin] at hm_x
        exact False.elim (Finset.notMem_empty x hm_x)
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (hmono j).resolve_right fun h ↦ h u hv⟩⟩
    obtain ⟨j, hj⟩ := hJin
    have hsub : (Finset.univ.map ⟨fun t : Fin d ↦ (j, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ⊆ E1 := by
      intro p hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ t⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      have hm_w : evenWire m j t ∈ Sin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [hSin] at hm_w
      exact Finset.notMem_empty _ hm_w
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    dsimp [d] at hle ⊢
    omega

/-- Proposition 8(2) (`arXiv:2508.11302v1`): for every even integer $r \ge 4$,
infinitely many vertex orders $n \in \mathbb{N}$ admit a $K_{1, r}$-free $(r - 2)$-edge-connected
$r$-regular simple graph $G$ on `Fin n` and an even-sized proper subset $W \subset V(G)$ of
pairwise distance at least $3$ having no spanning path-cycle system. -/
theorem infinite_even_counterexamples_edgeConnectivity
    {r : ℕ} (hr : 4 ≤ r) (heven : Even r) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected (r - 2) ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite := by
  obtain ⟨m₀, rfl⟩ := heven
  have hm₀ : 2 ≤ m₀ := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, m₀ = m + 1 := ⟨m₀ - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hr_eq : (m + 1) + (m + 1) = 2 * m + 2 := by omega
  rw [hr_eq]
  have : NeZero (2 * m) := ⟨by omega⟩
  let L_of : ℕ → ℕ := fun k ↦ 2 * m + 6 + k
  let f : ℕ → ℕ := fun k ↦
    Fintype.card (ZMod (2 * m) ⊕ (Fin (2 * m + 2) × BlockVert (2 * m + 2) (L_of k)))
  have hf_strict : StrictMono f := fun k₁ k₂ hk ↦ by
    dsimp [f]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, L_of,
      show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    have hmul : (2 * m + 6 + k₁) * (2 * m + 1) < (2 * m + 6 + k₂) * (2 * m + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have := Nat.mul_lt_mul_of_pos_left hmul (by omega : 0 < 2 * m + 2)
    omega
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  classical
  have : NeZero (L_of k) := ⟨by dsimp [L_of]; omega⟩
  have hL : 2 * m + 6 ≤ L_of k := by dsimp [L_of]; omega
  let G₀ := starBlocksGraph (S := ZMod (2 * m)) (r := 2 * m + 2) (m := m) (L := L_of k)
    (B := 2 * m + 2) (by omega) hL (evenWire m)
  have hdegS : ∀ x : ZMod (2 * m), G₀.degree (.inl x) = 2 * m + 2 := fun x ↦ by
    rw [starBlocks_degree_inl]; exact evenWire_deg_S hm x
  have hreg : G₀.IsRegularOfDegree (2 * m + 2) := by
    rintro (x | ⟨j, u⟩)
    · exact hdegS x
    · exact starBlocks_degree_inr (by omega) hm hL (evenWire m) j u
  have hstar : IsStarFree G₀ (2 * m + 2) :=
    starBlocks_isStarFree (hr := by omega) hm (hL := hL) (evenWire m) hdegS fun x ↦
      ⟨⟨x.val, by have := x.val_lt; omega⟩,
        by dsimp [evenWire]; simp [x.val_lt],
        by dsimp [evenWire]; simp [x.val_lt]⟩
  have hconn : G₀.IsEdgeConnected ((2 * m + 2) - 2) := by
    simpa [show (2 * m + 2) - 2 = 2 * m by omega] using evenWire_isEdgeConnected hm hL
  obtain ⟨hWsub, hWeven, hWdist, hnsys⟩ := starBlocksW_props (S := ZMod (2 * m))
    (r := 2 * m + 2) (m := m) (L := L_of k) (B := 2 * m + 2) (by omega) hm hL
    (by rw [ZMod.card]) (evenWire m)
  obtain ⟨G, hdec, hstar', _, hconn', hreg', W, hWsub', hWeven', hWdist', hnsys'⟩ :=
    transport_counterexample_to_fin (r := 2 * m + 2) (k := (2 * m + 2) - 2) rfl hconn hreg
      hWsub hWeven hWdist hnsys
  exact ⟨G, hdec, hstar' hstar, hconn', hreg', W, hWsub', hWeven', hWdist', hnsys'⟩

/-! ### 4. Odd `r ≥ 5` Case (`infinite_odd_counterexamples_edgeConnectivity`) -/

private def oddWire (m : ℕ) :
    Fin (4 * m + 2) → Fin (2 * m) → ZMod (4 * m) :=
  fun j t ↦
    if j.1 < 4 * m then
      if t.1 = 0 then (j.1 : ZMod (4 * m))
      else (j.1 : ZMod (4 * m)) + ((t.1 - 1 : ℕ) : ZMod (4 * m))
    else if j.1 = 4 * m then (t.1 : ZMod (4 * m))
    else ((2 * m + t.1 : ℕ) : ZMod (4 * m))

private lemma oddWire_deg_S {m : ℕ} (hm : 2 ≤ m) [NeZero (4 * m)] (x : ZMod (4 * m)) :
    ((Finset.univ : Finset (Fin (4 * m + 2) × Fin (2 * m))).filter
      fun p ↦ oddWire m p.1 p.2 = x).card = 2 * m + 1 := by
  let P := (Finset.univ : Finset (Fin (4 * m + 2) × Fin (2 * m))).filter
    fun p ↦ oddWire m p.1 p.2 = x
  let P₁ := P.filter fun p ↦ 4 * m ≤ p.1.1
  let P₂ := P.filter fun p ↦ p.1.1 < 4 * m ∧ p.2.1 = 0
  let P₃ := P.filter fun p ↦ p.1.1 < 4 * m ∧ 0 < p.2.1
  have hP₁ : P₁.card = 1 := by
    by_cases hx : x.val < 2 * m
    · let p0 : Fin (4 * m + 2) × Fin (2 * m) := (⟨4 * m, by omega⟩, ⟨x.val, hx⟩)
      have heq : P₁ = {p0} := by
        ext ⟨j, t⟩
        simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hj⟩
          rcases (by omega : j.1 = 4 * m ∨ j.1 = 4 * m + 1) with hj0 | hj1
          · have hw' : (t.1 : ZMod (4 * m)) = x := by
              simpa [oddWire, hj0] using hw
            have hte : t.1 = x.val := by rw [← ZMod.val_natCast_of_lt (by omega : t.1 < 4 * m), hw']
            exact Prod.ext (Fin.ext hj0) (Fin.ext hte)
          · exfalso
            have hlt : ¬ j.1 < 4 * m := by omega
            have hne : j.1 ≠ 4 * m := by omega
            have hw' : ((2 * m + t.1 : ℕ) : ZMod (4 * m)) = x := by
              simpa [oddWire, hlt, hne] using hw
            have he := zmod_cast_inj_of_lt (by omega : 2 * m + t.1 < 4 * m) (ZMod.val_lt x)
              (hw'.trans (ZMod.natCast_zmod_val x).symm)
            omega
        · rintro heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨?_, by simp⟩
          dsimp [oddWire, p0]
          split_ifs <;> first | omega | exact ZMod.natCast_zmod_val x
      rw [heq, Finset.card_singleton]
    · let p0 : Fin (4 * m + 2) × Fin (2 * m) :=
        (⟨4 * m + 1, by omega⟩, ⟨x.val - 2 * m, by have := x.val_lt; omega⟩)
      have heq : P₁ = {p0} := by
        ext ⟨j, t⟩
        simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hj⟩
          rcases (by omega : j.1 = 4 * m ∨ j.1 = 4 * m + 1) with hj0 | hj1
          · exfalso
            have hw' : (t.1 : ZMod (4 * m)) = x := by
              simpa [oddWire, hj0] using hw
            have he := zmod_cast_inj_of_lt (by omega : t.1 < 4 * m) (ZMod.val_lt x)
              (hw'.trans (ZMod.natCast_zmod_val x).symm)
            omega
          · have hlt : ¬ j.1 < 4 * m := by omega
            have hne : j.1 ≠ 4 * m := by omega
            have hw' : ((2 * m + t.1 : ℕ) : ZMod (4 * m)) = x := by
              simpa [oddWire, hlt, hne] using hw
            have he := zmod_cast_inj_of_lt (by omega : 2 * m + t.1 < 4 * m) (ZMod.val_lt x)
              (hw'.trans (ZMod.natCast_zmod_val x).symm)
            exact Prod.ext (Fin.ext hj1) (Fin.ext (by dsimp [p0]; omega))
        · rintro heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨?_, by dsimp; omega⟩
          dsimp [oddWire, p0]
          split_ifs <;> first
            | omega
            | exact (by rw [show 2 * m + (x.val - 2 * m) = x.val by omega, ZMod.natCast_zmod_val])
      rw [heq, Finset.card_singleton]
  have hP₂ : P₂.card = 1 := by
    let p0 : Fin (4 * m + 2) × Fin (2 * m) := (⟨x.val, by have := x.val_lt; omega⟩, ⟨0, by omega⟩)
    have heq : P₂ = {p0} := by
      ext ⟨j, t⟩
      simp only [P₂, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hj, ht⟩
        dsimp [oddWire] at hw
        simp only [hj, ht, ↓reduceIte] at hw
        have hj_eq : j.1 = x.val := by rw [← ZMod.val_natCast_of_lt hj, hw]
        exact Prod.ext (Fin.ext hj_eq) (Fin.ext ht)
      · rintro heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hxl : x.val < 4 * m := x.val_lt
        refine ⟨?_, hxl, rfl⟩
        dsimp [oddWire, p0]
        split_ifs
        exact ZMod.natCast_zmod_val x
    rw [heq, Finset.card_singleton]
  have hP₃ : P₃.card = 2 * m - 1 := by
    let T := (Finset.univ : Finset (Fin (2 * m))).erase ⟨0, by omega⟩
    let φ : Fin (2 * m) → Fin (4 * m + 2) × Fin (2 * m) := fun t ↦
      (⟨(x - ((t.1 - 1 : ℕ) : ZMod (4 * m))).val,
        by have := ZMod.val_lt (x - ((t.1 - 1 : ℕ) : ZMod (4 * m))); omega⟩, t)
    have hcard_T : T.card = 2 * m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_T]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      obtain ⟨-, -, ht⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ t⟩
      have hv : t.1 = 0 := congrArg Fin.val h
      dsimp only at ht
      omega
    · rintro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ (rfl : t₁ = t₂)
      obtain ⟨hw₁, hj₁, ht₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hw₂, hj₂, ht₂⟩ := Finset.mem_filter.mp hp₂
      dsimp only at hj₁ ht₁ hj₂ ht₂
      have hw₁' := (Finset.mem_filter.mp hw₁).2
      have hw₂' := (Finset.mem_filter.mp hw₂).2
      dsimp [oddWire] at hw₁' hw₂'
      split_ifs at hw₁' hw₂' <;> try omega
      have hcast : (j₁.1 : ZMod (4 * m)) = (j₂.1 : ZMod (4 * m)) := by
        linear_combination hw₁' - hw₂'
      exact Prod.ext (Fin.ext (zmod_cast_inj_of_lt hj₁ hj₂ hcast)) rfl
    · intro t ht
      have ht0 : t.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase ht) (Fin.ext h)
      refine ⟨φ t, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ZMod.val_lt _,
          Nat.pos_of_ne_zero ht0⟩, rfl⟩
      dsimp [oddWire, φ]
      have hlt : (x - ((t.1 - 1 : ℕ) : ZMod (4 * m))).val < 4 * m := ZMod.val_lt _
      simp only [hlt, ht0, ↓reduceIte, ZMod.natCast_zmod_val, sub_add_cancel]
  have hu1 : P = P₁ ∪ (P₂ ∪ P₃) := by
    ext p
    by_cases hp : p ∈ P
    · simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, hp, true_and, true_iff]
      omega
    · simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, hp, false_and, or_self]
  have hd1 : Disjoint P₁ (P₂ ∪ P₃) := by
    rw [Finset.disjoint_left]; intro p h1 h23
    obtain ⟨-, hp1⟩ := Finset.mem_filter.mp h1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact absurd (Finset.mem_filter.mp h2).2.1 (by omega)
    · exact absurd (Finset.mem_filter.mp h3).2.1 (by omega)
  have hd2 : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]; intro p h2 h3
    have h2' := (Finset.mem_filter.mp h2).2.2
    have h3' := (Finset.mem_filter.mp h3).2.2
    omega
  change P.card = 2 * m + 1
  rw [hu1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hP₁, hP₂, hP₃]
  omega

private lemma oddWire_isEdgeConnected {m L : ℕ} (hm : 2 ≤ m) [NeZero (4 * m)] [NeZero L]
    (hL : 2 * m + 6 ≤ L) :
    (starBlocksGraph (S := ZMod (4 * m)) (r := 2 * m + 1) (m := m) (L := L) (B := 4 * m + 2)
      (by omega) hL (oddWire m)).IsEdgeConnected (2 * m) := by
  classical
  refine starBlocks_cut_via_matching (by omega) hL (oddWire m)
    (fun A hA hAc ↦ by
      simpa using blockGraph_cutPairs_ge_r_sub_one (by omega : 5 ≤ 2 * m + 1)
        (by omega : 1 ≤ m) hL hA hAc)
    (fun C hmono hC hCc ↦ ?_)
  rw [starBlocks_cut_sum_of_monochrome (by omega) hL (oddWire m) C hmono]
  let Sin := (Finset.univ : Finset (ZMod (4 * m))).filter fun x ↦ Sum.inl x ∈ C
  let Sout := (Finset.univ : Finset (ZMod (4 * m))).filter fun x ↦ Sum.inl x ∉ C
  let Jin := (Finset.univ : Finset (Fin (4 * m + 2))).filter fun j ↦ ∀ u, Sum.inr (j, u) ∈ C
  let Jout := (Finset.univ : Finset (Fin (4 * m + 2))).filter fun j ↦ ∀ u, Sum.inr (j, u) ∉ C
  let E1 := (Jin ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ oddWire m p.1 p.2 ∈ Sout
  let E2 := (Jout ×ˢ (Finset.univ : Finset (Fin (2 * m)))).filter fun p ↦ oddWire m p.1 p.2 ∈ Sin
  change 2 * m ≤ E1.card + E2.card
  by_cases hSin : Sin.Nonempty
  · by_cases hSout : Sout.Nonempty
    · have hSinc : Sinᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := hSout
        refine ⟨x, Finset.mem_compl.mpr fun h ↦ ?_⟩
        exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp h).2
      let Kin : Finset (ZMod (4 * m)) :=
        Finset.univ.filter fun y ↦ ⟨y.val, by have := y.val_lt; omega⟩ ∈ Jin
      let D : Fin (2 * m) → Finset (ZMod (4 * m)) := fun t ↦ Finset.univ.filter fun y ↦
        ¬ (y ∈ Kin ↔ oddWire m ⟨y.val, by have := y.val_lt; omega⟩ t ∈ Sin)
      have hdisjE : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]; intro ⟨j, t⟩ h1 h2
        have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        exact (Finset.mem_filter.mp h2').2 (0, ⟨0, by omega⟩)
          ((Finset.mem_filter.mp h1').2 (0, ⟨0, by omega⟩))
      have hsum_le : ∑ t : Fin (2 * m), (D t).card ≤ E1.card + E2.card := by
        rw [← Finset.card_union_of_disjoint hdisjE, ← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn
          (fun p : Σ _ : Fin (2 * m), ZMod (4 * m) ↦
            (⟨p.2.val, by have := p.2.val_lt; omega⟩, p.1)) ?_ ?_
        · rintro ⟨t, y⟩ hp
          obtain ⟨-, hnot⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          have hyK : y ∈ Kin ↔ ⟨y.val, by have := y.val_lt; omega⟩ ∈ Jin := by
            simp [Kin]
          by_cases hj : ⟨y.val, by have := y.val_lt; omega⟩ ∈ Jin
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ t⟩, ?_⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
            exact hnot ⟨fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩,
              fun _ ↦ hyK.mpr hj⟩
          · have hj_out : ⟨y.val, by have := y.val_lt; omega⟩ ∈ Jout :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono _).resolve_left fun h ↦
                hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hj_out, Finset.mem_univ t⟩, ?_⟩)
            by_contra hns
            exact hnot ⟨fun h ↦ (hj (hyK.mp h)).elim, fun h ↦ (hns h).elim⟩
        · rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
          obtain ⟨hj_eq, rfl⟩ := Prod.mk.inj heq
          have hy_val : y₁.val = y₂.val := by simpa using congrArg Fin.val hj_eq
          have hy_eq : y₁ = y₂ := by
            rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, hy_val]
          subst hy_eq; rfl
      have hD0 : D ⟨0, by omega⟩ = crossShift Kin Sin 0 := by
        ext y
        have hylt : y.val < 4 * m := ZMod.val_lt y
        simp [D, crossShift, oddWire, hylt]
      have hDk : ∀ (k : ℕ) (hk : k + 1 < 2 * m),
          D ⟨k + 1, hk⟩ = crossShift Kin Sin (k : ZMod (4 * m)) := fun k hk ↦ by
        ext y
        have hylt : y.val < 4 * m := ZMod.val_lt y
        simp [D, crossShift, oddWire, hylt]
      obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 2 := ⟨m - 2, by omega⟩
      let g : ℕ → ℕ := fun i ↦ if h : i < 2 * (m' + 2) then (D ⟨i, h⟩).card else 0
      have hg0 : g 0 = (crossShift Kin Sin 0).card := by
        dsimp [g]
        rw [show (0 : Fin (2 * (m' + 2))) = ⟨0, by omega⟩ from Fin.ext rfl, hD0]
      have hgk : ∀ k : ℕ, k + 1 < 2 * (m' + 2) →
          g (k + 1) = (crossShift Kin Sin (k : ZMod (4 * (m' + 2)))).card := fun k hk ↦ by
        simp [g, hk, hDk k hk]
      have hsum_eq : ∑ t : Fin (2 * (m' + 2)), (D t).card =
          ∑ i ∈ Finset.range (2 * (m' + 2)), g i := by
        rw [← Fin.sum_univ_eq_sum_range g (2 * (m' + 2))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [g, t.2]
      have hsplit : ∑ i ∈ Finset.range (2 * (m' + 2)), g i =
          g 0 + g 1 + g 2 + g 3 + ∑ i ∈ Finset.range (2 * m'), g (4 + i) := by
        rw [show 2 * (m' + 2) = 4 + 2 * m' by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h1_ge : 2 ≤ (crossShift Sin Sin 1).card :=
        two_le_card_crossShift_of_coprime hSin hSinc (Nat.coprime_one_left _)
      have hpair_ge : ∀ i : ℕ,
          2 ≤ (crossShift Kin Sin ((i + 3 : ℕ) : ZMod (4 * (m' + 2)))).card +
            (crossShift Kin Sin (((i + 1) + 3 : ℕ) : ZMod (4 * (m' + 2)))).card := by
        intro i
        have htri := crossShift_triangle Kin Sin
          ((i + 3 : ℕ) : ZMod (4 * (m' + 2))) (((i + 1) + 3 : ℕ) : ZMod (4 * (m' + 2)))
        have hsub1 : (((i + 1) + 3 : ℕ) : ZMod (4 * (m' + 2))) -
            ((i + 3 : ℕ) : ZMod (4 * (m' + 2))) = 1 := by
          push_cast; ring
        rw [hsub1] at htri
        exact h1_ge.trans htri
      have htail_ge : 2 * m' ≤ ∑ i ∈ Finset.range (2 * m'), g (4 + i) := by
        have hbase := two_mul_le_sum_range_paired
          (fun i ↦ (crossShift Kin Sin ((i + 3 : ℕ) : ZMod (4 * (m' + 2)))).card)
          hpair_ge 0 m'
        refine hbase.trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hi' : i < 2 * m' := Finset.mem_range.mp hi
        have h4i := hgk (i + 3) (by omega)
        rw [show (i + 3) + 1 = 4 + i by omega] at h4i
        simp only [zero_add, h4i, le_refl]
      have hc02 : (crossShift Sin Sin 1).card ≤ g 0 + g 2 := by
        rw [hg0, hgk 1 (by omega), Nat.cast_one]
        simpa using crossShift_triangle Kin Sin (0 : ZMod (4 * (m' + 2))) 1
      have hc13 : (crossShift Sin Sin 2).card ≤ g 1 + g 3 := by
        rw [hgk 0 (by omega), hgk 2 (by omega), Nat.cast_zero]
        simpa using crossShift_triangle Kin Sin (0 : ZMod (4 * (m' + 2))) 2
      have hhead_ge : 4 ≤ g 0 + g 1 + g 2 + g 3 := by
        by_cases h2z : (crossShift Sin Sin 2).card = 0
        · have hall := card_crossShift_one_of_two_eq_zero hSin hSinc h2z
          omega
        · obtain ⟨q, hq⟩ := even_card_crossShift Sin (2 : ZMod (4 * (m' + 2)))
          omega
      omega
    · push Not at hSout
      have hJout : Jout.Nonempty := by
        obtain ⟨v, hv⟩ := hCc; rw [Finset.mem_compl] at hv
        rcases v with x | ⟨j, u⟩
        · have hm : x ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩
          rw [hSout] at hm
          exact False.elim (Finset.notMem_empty x hm)
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (hmono j).resolve_left fun h ↦ hv (h u)⟩⟩
      obtain ⟨j, hj⟩ := hJout
      have hsub : (Finset.univ.map
          ⟨fun t : Fin (2 * m) ↦ (j, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ⊆ E2 := by
        intro p hp
        obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ t⟩, ?_⟩
        by_contra hnot
        have hm : oddWire m j t ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        rw [hSout] at hm
        exact Finset.notMem_empty _ hm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
      omega
  · push Not at hSin
    have hJin : Jin.Nonempty := by
      obtain ⟨v, hv⟩ := hC
      rcases v with x | ⟨j, u⟩
      · have hm : x ∈ Sin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩
        rw [hSin] at hm
        exact False.elim (Finset.notMem_empty x hm)
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (hmono j).resolve_right fun h ↦ h u hv⟩⟩
    obtain ⟨j, hj⟩ := hJin
    have hsub : (Finset.univ.map
        ⟨fun t : Fin (2 * m) ↦ (j, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ⊆ E1 := by
      intro p hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_univ t⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      have hm : oddWire m j t ∈ Sin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [hSin] at hm
      exact Finset.notMem_empty _ hm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- Proposition 8(1) (`arXiv:2508.11302v1`): for every odd integer $r \ge 4$
(hence $r \ge 5$), infinitely many vertex orders $n \in \mathbb{N}$ admit a $K_{1, r}$-free
$(r - 1)$-edge-connected $r$-regular simple graph $G$ on `Fin n` and an even-sized proper subset
$W \subset V(G)$ of pairwise distance at least $3$ having no spanning path-cycle system. -/
theorem infinite_odd_counterexamples_edgeConnectivity
    {r : ℕ} (hr : 4 ≤ r) (hodd : Odd r) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected (r - 1) ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 2 ≤ m := by omega
  have : NeZero (4 * m) := ⟨by omega⟩
  let L_of : ℕ → ℕ := fun k ↦ 2 * m + 6 + k
  let f : ℕ → ℕ := fun k ↦
    Fintype.card (ZMod (4 * m) ⊕ (Fin (4 * m + 2) × BlockVert (2 * m + 1) (L_of k)))
  have hf_strict : StrictMono f := fun k₁ k₂ hk ↦ by
    dsimp [f]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, L_of,
      show 2 * m + 1 - 1 = 2 * m by omega]
    have hmul : (2 * m + 6 + k₁) * (2 * m) < (2 * m + 6 + k₂) * (2 * m) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have := Nat.mul_lt_mul_of_pos_left hmul (by omega : 0 < 4 * m + 2)
    omega
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  classical
  have : NeZero (L_of k) := ⟨by dsimp [L_of]; omega⟩
  have hL : 2 * m + 6 ≤ L_of k := by dsimp [L_of]; omega
  let G₀ := starBlocksGraph (S := ZMod (4 * m)) (r := 2 * m + 1) (m := m) (L := L_of k)
    (B := 4 * m + 2) (by omega) hL (oddWire m)
  have hdegS : ∀ x : ZMod (4 * m), G₀.degree (.inl x) = 2 * m + 1 := fun x ↦ by
    rw [starBlocks_degree_inl]; exact oddWire_deg_S hm x
  have hreg : G₀.IsRegularOfDegree (2 * m + 1) := by
    rintro (x | ⟨j, u⟩)
    · exact hdegS x
    · exact starBlocks_degree_inr (by omega) (by omega) hL (oddWire m) j u
  have hstar : IsStarFree G₀ (2 * m + 1) :=
    starBlocks_isStarFree (hr := by omega) (by omega) (hL := hL) (oddWire m) hdegS fun x ↦
      ⟨⟨x.val, by have := x.val_lt; omega⟩,
        by dsimp [oddWire]; simp [x.val_lt],
        by dsimp [oddWire]; simp [x.val_lt]⟩
  have hconn : G₀.IsEdgeConnected ((2 * m + 1) - 1) := by
    simpa [show (2 * m + 1) - 1 = 2 * m by omega] using oddWire_isEdgeConnected hm hL
  obtain ⟨hWsub, hWeven, hWdist, hnsys⟩ := starBlocksW_props (S := ZMod (4 * m))
    (r := 2 * m + 1) (m := m) (L := L_of k) (B := 4 * m + 2) (by omega)
    (by omega) hL (by rw [ZMod.card]) (oddWire m)
  obtain ⟨G, hdec, hstar', _, hconn', hreg', W, hWsub', hWeven', hWdist', hnsys'⟩ :=
    transport_counterexample_to_fin (r := 2 * m + 1) (k := (2 * m + 1) - 1) rfl hconn hreg
      hWsub hWeven hWdist hnsys
  exact ⟨G, hdec, hstar' hstar, hconn', hreg', W, hWsub', hWeven', hWdist', hnsys'⟩

/-! ### 5. Non-$K_{1, r}$-Free Case (`infinite_counterexamples_not_starFree`) -/

private def bipCircN (r t : ℕ) : ℕ := (t + 1) * Nat.factorial r + 1

private lemma two_mul_lt_bipCircN {r t : ℕ} (hr : 4 ≤ r) : 2 * r < bipCircN r t := by
  unfold bipCircN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hfac_eq : Nat.factorial (4 + k) = (4 + k) * Nat.factorial (3 + k) := by
    rw [show 4 + k = (3 + k) + 1 by omega]
    exact Nat.factorial_succ (3 + k)
  have hfac3 : 6 ≤ Nat.factorial (3 + k) := by
    rw [show (6 : ℕ) = Nat.factorial 3 from rfl]
    exact Nat.factorial_le (by omega)
  have h1 : 2 * (4 + k) < (4 + k) * Nat.factorial (3 + k) + 1 := by nlinarith
  have h2 : Nat.factorial (4 + k) ≤ (t + 1) * Nat.factorial (4 + k) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  omega

private lemma coprime_bipCircN {r t k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) :
    Nat.Coprime k (bipCircN r t) := by
  unfold bipCircN
  have hdvd : k ∣ (t + 1) * Nat.factorial r :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hk1 (by omega)) (t + 1)
  exact Nat.dvd_one.mp
    ((Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).trans hdvd)).mp (Nat.gcd_dvd_right _ _))

private def bipCircAdj (r t : ℕ) :
    ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t) →
    ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t) → Prop
  | .inl i, .inr j => ∃ d < r, j = i + (d : ZMod (bipCircN r t))
  | .inr j, .inl i => ∃ d < r, j = i + (d : ZMod (bipCircN r t))
  | _, _ => False

private def bipCircGraph (r t : ℕ) :
    SimpleGraph (ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t)) where
  Adj := bipCircAdj r t
  symm := ⟨fun u v h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | _ <;> exact h⟩

private lemma bipCirc_isRegularOfDegree {r t : ℕ} (hr : 4 ≤ r) [NeZero (bipCircN r t)]
    [DecidableRel (bipCircGraph r t).Adj] :
    (bipCircGraph r t).IsRegularOfDegree r := by
  have h2r := two_mul_lt_bipCircN (t := t) hr
  intro v
  rw [← (bipCircGraph r t).ncard_neighborSet]
  rcases v with i | j
  · let φ : Fin r → ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t) :=
      fun d ↦ .inr (i + (d.1 : ZMod (bipCircN r t)))
    have hφ_inj : Function.Injective φ := fun d₁ d₂ h ↦ by
      have heq := add_left_cancel (Sum.inr.inj h)
      exact Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) heq)
    have heq : (bipCircGraph r t).neighborSet (.inl i) = Set.range φ := by
      ext z; rcases z with _ | j
      · simp [bipCircGraph, bipCircAdj, φ]
      · simp only [SimpleGraph.mem_neighborSet, bipCircGraph, bipCircAdj, Set.mem_range,
          Sum.inr.injEq, φ]
        exact ⟨fun ⟨d, hd, hj⟩ ↦ ⟨⟨d, hd⟩, hj.symm⟩, fun ⟨d, hd⟩ ↦ ⟨d.1, d.2, hd.symm⟩⟩
    rw [heq, ← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · let φ : Fin r → ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t) :=
      fun d ↦ .inl (j - (d.1 : ZMod (bipCircN r t)))
    have hφ_inj : Function.Injective φ := fun d₁ d₂ h ↦ by
      have heq : (d₁.1 : ZMod (bipCircN r t)) = (d₂.1 : ZMod (bipCircN r t)) := by
        linear_combination -Sum.inl.inj h
      exact Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) heq)
    have heq : (bipCircGraph r t).neighborSet (.inr j) = Set.range φ := by
      ext z; rcases z with i | _
      · simp only [SimpleGraph.mem_neighborSet, bipCircGraph, bipCircAdj, Set.mem_range,
          Sum.inl.injEq, φ]
        exact ⟨fun ⟨d, hd, hj⟩ ↦ ⟨⟨d, hd⟩, by rw [hj]; ring⟩,
          fun ⟨d, hd⟩ ↦ ⟨d.1, d.2, by rw [← hd]; ring⟩⟩
      · simp [bipCircGraph, bipCircAdj, φ]
    rw [heq, ← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma bipCirc_not_isStarFree {r t : ℕ} (hr : 4 ≤ r) :
    ¬ IsStarFree (bipCircGraph r t) r := by
  have h2r := two_mul_lt_bipCircN (t := t) hr
  rw [isStarFree_iff_forall_finset (by omega : 1 ≤ r)]
  push Not
  let φ : Fin r ↪ ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t) :=
    ⟨fun d ↦ .inr (d.1 : ZMod (bipCircN r t)), fun d₁ d₂ h ↦
      Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) (Sum.inr.inj h))⟩
  let s : Finset (ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t)) := Finset.univ.map φ
  refine ⟨.inl 0, s, ?_, by simp [s], ?_⟩
  · intro z hz
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨d.1, d.2, by simp⟩
  · intro x hx y hy _ hadj
    obtain ⟨d₁, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨d₂, -, rfl⟩ := Finset.mem_map.mp hy
    exact hadj

private lemma card_crossShift_neg {M : ℕ} [NeZero M] (B : Finset (ZMod M)) (k : ZMod M) :
    (crossShift B B (-k)).card = (crossShift B B k).card := by
  refine Finset.card_bij (fun y _ ↦ y - k) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    rw [sub_add_cancel] at h
    exact (Finset.mem_filter.mp hy).2 (by simpa [sub_eq_add_neg] using h.symm)
  · intro y hy
    refine ⟨y + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩, add_sub_cancel_right y k⟩
    exact (Finset.mem_filter.mp hy).2 (by simpa [add_assoc] using h.symm)

private lemma bipCirc_isEdgeConnected {r t : ℕ} (hr : 4 ≤ r) [NeZero (bipCircN r t)] :
    (bipCircGraph r t).IsEdgeConnected r := by
  classical
  have h2r := two_mul_lt_bipCircN (t := t) hr
  let N := bipCircN r t
  rw [isEdgeConnected_iff_forall_card_cutPairs]
  intro C hC hCc
  let A := Finset.univ.filter fun i : ZMod N ↦ Sum.inl i ∈ C
  let B := Finset.univ.filter fun j : ZMod N ↦ Sum.inr j ∈ C
  have hsum_le : ∑ d : Fin r, (crossShift A B (d.1 : ZMod N)).card ≤
      (cutPairs (bipCircGraph r t) C).card := by
    rw [← Finset.card_sigma]
    let φ : (Σ _ : Fin r, ZMod N) →
        (ZMod N ⊕ ZMod N) × (ZMod N ⊕ ZMod N) := fun ⟨d, i⟩ ↦
      if i ∈ A then (.inl i, .inr (i + (d.1 : ZMod N)))
      else (.inr (i + (d.1 : ZMod N)), .inl i)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨d, i⟩ hp
      have hnot := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      dsimp [φ]; split_ifs with hi
      · refine mem_cutPairs_iff.mpr ⟨(Finset.mem_filter.mp hi).2, fun hm ↦ ?_, ⟨d.1, d.2, rfl⟩⟩
        exact hnot ⟨fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, fun _ ↦ hi⟩
      · have hjB : Sum.inr (i + (d.1 : ZMod N)) ∈ C := by
          by_contra hm
          exact hnot ⟨fun h ↦ (hi h).elim, fun h ↦ (hm (Finset.mem_filter.mp h).2).elim⟩
        exact mem_cutPairs_iff.mpr
          ⟨hjB, fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), ⟨d.1, d.2, rfl⟩⟩
    · rintro ⟨d₁, i₁⟩ _ ⟨d₂, i₂⟩ _ heq
      dsimp [φ] at heq; split_ifs at heq with h1 h2
      · obtain ⟨hi, hj⟩ := Prod.mk.inj heq
        obtain rfl := Sum.inl.inj hi
        have hd := add_left_cancel (Sum.inr.inj hj)
        obtain rfl := Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) hd)
        rfl
      · cases (Prod.mk.inj heq).1
      · cases (Prod.mk.inj heq).1
      · obtain ⟨hj, hi⟩ := Prod.mk.inj heq
        obtain rfl := Sum.inl.inj hi
        have hd := add_left_cancel (Sum.inr.inj hj)
        obtain rfl := Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) hd)
        rfl
  by_cases hall : ∀ d : Fin r, 1 ≤ (crossShift A B (d.1 : ZMod N)).card
  · have hr_le : r ≤ ∑ d : Fin r, (crossShift A B (d.1 : ZMod N)).card := by
      calc r = ∑ _ : Fin r, 1 := by simp
        _ ≤ ∑ d : Fin r, (crossShift A B (d.1 : ZMod N)).card :=
            Finset.sum_le_sum fun d _ ↦ hall d
    exact hr_le.trans hsum_le
  · push Not at hall
    obtain ⟨d₀, hd₀_lt⟩ := hall
    have hd₀ : ∀ i : ZMod N, i ∈ A ↔ i + (d₀.1 : ZMod N) ∈ B := fun i ↦ by
      by_contra hnot
      have hpos : 1 ≤ (crossShift A B (d₀.1 : ZMod N)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩⟩
      omega
    have hB : B.Nonempty := by
      obtain ⟨v, hv⟩ := hC
      rcases v with i | j
      · exact ⟨i + (d₀.1 : ZMod N), (hd₀ i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩)⟩
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩⟩
    have hBc : Bᶜ.Nonempty := by
      obtain ⟨v, hv⟩ := hCc; rw [Finset.mem_compl] at hv
      rcases v with i | j
      · refine ⟨i + (d₀.1 : ZMod N), Finset.mem_compl.mpr fun hm ↦ hv ?_⟩
        exact (Finset.mem_filter.mp ((hd₀ i).mpr hm)).2
      · exact ⟨j, Finset.mem_compl.mpr fun hm ↦ hv (Finset.mem_filter.mp hm).2⟩
    have hother : ∀ d : Fin r, d ≠ d₀ → 2 ≤ (crossShift A B (d.1 : ZMod N)).card := by
      intro d hne
      have hshift_le : (crossShift B B ((d.1 : ZMod N) - (d₀.1 : ZMod N))).card ≤
          (crossShift A B (d.1 : ZMod N)).card := by
        refine Finset.card_le_card_of_injOn (fun y ↦ y - (d₀.1 : ZMod N)) ?_
          (fun _ _ _ _ h ↦ sub_left_injective h)
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ (Finset.mem_filter.mp hy).2 ?_⟩
        rw [hd₀ (y - (d₀.1 : ZMod N)), sub_add_cancel] at heq
        rwa [show (y - (d₀.1 : ZMod N)) + (d.1 : ZMod N) =
          y + ((d.1 : ZMod N) - (d₀.1 : ZMod N)) by ring] at heq
      rcases lt_trichotomy d₀.1 d.1 with hlt | heq_v | hgt
      · let k := d.1 - d₀.1
        have hcop := coprime_bipCircN (r := r) (t := t) (k := k) (by omega) (by omega)
        have h2 := two_le_card_crossShift_of_coprime hB hBc hcop
        have hcast : (k : ZMod N) = (d.1 : ZMod N) - (d₀.1 : ZMod N) := by
          dsimp [k]; rw [Nat.cast_sub (by omega)]
        rw [hcast] at h2
        exact h2.trans hshift_le
      · exact False.elim (hne (Fin.ext heq_v.symm))
      · let k := d₀.1 - d.1
        have hcop := coprime_bipCircN (r := r) (t := t) (k := k) (by omega) (by omega)
        have h2 := two_le_card_crossShift_of_coprime hB hBc hcop
        rw [← card_crossShift_neg B (k : ZMod N)] at h2
        have hcast : -(k : ZMod N) = (d.1 : ZMod N) - (d₀.1 : ZMod N) := by
          dsimp [k]; rw [Nat.cast_sub (by omega)]; ring
        rw [hcast] at h2
        exact h2.trans hshift_le
    have hsum_ge : 2 * (r - 1) ≤ ∑ d : Fin r, (crossShift A B (d.1 : ZMod N)).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
      have hsub : 2 * (r - 1) ≤
          ∑ d ∈ (Finset.univ : Finset (Fin r)).erase d₀,
            (crossShift A B (d.1 : ZMod N)).card := by
        calc 2 * (r - 1) = ∑ _ ∈ (Finset.univ : Finset (Fin r)).erase d₀, 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ d ∈ (Finset.univ : Finset (Fin r)).erase d₀,
                (crossShift A B (d.1 : ZMod N)).card :=
              Finset.sum_le_sum fun d hd ↦ hother d (Finset.ne_of_mem_erase hd)
      omega
    omega

/-- Proposition 8(3) (`arXiv:2508.11302v1`): for every integer $r \ge 4$,
infinitely many vertex orders $n \in \mathbb{N}$ admit a non-$K_{1, r}$-free, $r$-edge-connected,
$r$-regular simple graph $G$ on `Fin n` and an even-sized proper subset $W \subset V(G)$ of
pairwise distance at least $3$ having no spanning path-cycle system. -/
theorem infinite_counterexamples_not_starFree
    {r : ℕ} (hr : 4 ≤ r) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ¬ IsStarFree G r ∧
      G.IsEdgeConnected r ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite := by
  let f : ℕ → ℕ := fun t ↦
    have : NeZero (bipCircN r t) := ⟨by unfold bipCircN; omega⟩
    Fintype.card (ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t))
  have hf_strict : StrictMono f := fun t₁ t₂ ht ↦ by
    dsimp [f]
    have : NeZero (bipCircN r t₁) := ⟨by unfold bipCircN; omega⟩
    have : NeZero (bipCircN r t₂) := ⟨by unfold bipCircN; omega⟩
    simp only [Fintype.card_sum, ZMod.card]
    dsimp [bipCircN]
    have hfac : 0 < Nat.factorial r := Nat.factorial_pos r
    nlinarith
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  classical
  have : NeZero (bipCircN r t) := ⟨by unfold bipCircN; omega⟩
  have h2r := two_mul_lt_bipCircN (t := t) hr
  let G₀ := bipCircGraph r t
  let W₀ : Set (ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t)) :=
    {.inl 0, .inl (r : ZMod (bipCircN r t))}
  have hne0r : (0 : ZMod (bipCircN r t)) ≠ (r : ZMod (bipCircN r t)) := fun h ↦ by
    have := zmod_cast_inj_of_lt (by omega : 0 < bipCircN r t) (by omega : r < bipCircN r t)
      (by simpa using h)
    omega
  have hWsub : W₀ ⊂ Set.univ := by
    rw [Set.ssubset_univ_iff]; intro h
    have hmem : (Sum.inr (0 : ZMod (bipCircN r t)) :
        ZMod (bipCircN r t) ⊕ ZMod (bipCircN r t)) ∈ W₀ := by
      rw [h]; exact Set.mem_univ _
    simp [W₀] at hmem
  have hWeven : Even W₀.ncard := by
    rw [Set.ncard_pair fun h ↦ hne0r (Sum.inl.inj h)]
    exact even_two
  have hdist0r : 3 ≤ G₀.edist (.inl 0) (.inl (r : ZMod (bipCircN r t))) := by
    refine Order.add_one_le_of_lt (G₀.two_lt_edist_iff.mpr
      ⟨fun h ↦ hne0r (Sum.inl.inj h), id,
       Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩)
    obtain ⟨hz1, hz2⟩ := G₀.mem_commonNeighbors.mp hz
    rcases z with _ | j
    · exact hz1
    · obtain ⟨d₁, hd₁, h1⟩ := hz1
      obtain ⟨d₂, hd₂, h2⟩ := hz2
      have heq : (d₁ : ZMod (bipCircN r t)) = ((r + d₂ : ℕ) : ZMod (bipCircN r t)) := by
        rw [Nat.cast_add, ← h2, h1, zero_add]
      have hnat := zmod_cast_inj_of_lt (by omega) (by omega) heq
      omega
  have hWdist : W₀.Pairwise fun u v ↦ 3 ≤ G₀.edist u v := by
    rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact False.elim (huv rfl)
    · exact hdist0r
    · rw [SimpleGraph.edist_comm]; exact hdist0r
    · exact False.elim (huv rfl)
  have hnsys : ¬ HasSpanningPathCycleSystem G₀ W₀ :=
    not_hasSpanningPathCycleSystem_balanced_bipartite (fun _ _ ↦ ⟨id, id⟩) hne0r
  obtain ⟨G, hdec, _, hnstar', hconn', hreg', W, hWsub', hWeven', hWdist', hnsys'⟩ :=
    transport_counterexample_to_fin (r := r) (k := r) rfl
      (bipCirc_isEdgeConnected hr) (bipCirc_isRegularOfDegree hr)
      hWsub hWeven hWdist hnsys
  exact ⟨G, hdec, hnstar' (bipCirc_not_isStarFree hr), hconn', hreg',
    W, hWsub', hWeven', hWdist', hnsys'⟩

/-! ### 6. Combined Proposition 8 (`sharpness_proposition_eight`) -/

/-- Proposition 8 (`arXiv:2508.11302v1`): for every integer $r \ge 4$, both the
edge-connectivity hypothesis (down to $r - 1$ for odd $r$ and $r - 2$ for even $r$) and the
$K_{1, r}$-freeness hypothesis admit infinitely many counterexamples `(G, W)` on `Fin n` with
$W \subset V(G)$ of even cardinality and pairwise distance at least $3$. -/
theorem sharpness_proposition_eight {r : ℕ} (hr : 4 ≤ r) :
    (Odd r → {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected (r - 1) ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite) ∧
    (Even r → {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected (r - 2) ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite) ∧
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ¬ IsStarFree G r ∧
      G.IsEdgeConnected r ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite :=
  ⟨fun hodd ↦ infinite_odd_counterexamples_edgeConnectivity hr hodd,
   fun heven ↦ infinite_even_counterexamples_edgeConnectivity hr heven,
   infinite_counterexamples_not_starFree hr⟩

end Papers.arxiv_2508_11302
