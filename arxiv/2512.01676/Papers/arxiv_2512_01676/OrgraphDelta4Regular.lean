module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts
public import Papers.arxiv_2512_01676.OrgraphDelta4SubclaimE1
public import Papers.arxiv_2512_01676.OrgraphDelta4MinDeg

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Claim F: 2-Regularity of Minimal Counterexamples

This module proves Claim F (`claimF_two_regular`) of `arXiv:2512.01676v1`, establishing that every
minimal counterexample `D` to Theorem `main4` is 2-regular (`d^+(v) = d^-(v) = 2` for all `v`).

## Main declarations

- `claimF_two_regular`: every minimal counterexample `D` satisfies `D.IsRegularOfDegree 2`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Claim F (Cases F.1, F.2, F.3.a, F.3.b, F.3.c, F.4).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

section ClaimF

/-! ### Private Structural Helpers -/

private lemma outDegree_induce_add_one_le {V : Type u} [Fintype V] {D : Digraph V}
    {S : Set V} [Fintype S] {u : S} {v : V} (hv : v ∉ S) (huv : D.Adj u.1 v) :
    (D.induce S).outDegree u + 1 ≤ D.outDegree u.1 := by
  classical
  have hsub : Subtype.val '' ((D.induce S).outNeighborSet u) ⊆ D.outNeighborSet u.1 \ {v} := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨Digraph.induce_adj.mp hw, fun h ↦ hv (h ▸ w.2)⟩
  have h1 : (D.induce S).outDegree u ≤ (D.outNeighborSet u.1 \ {v}).ncard := by
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr huv) (Set.toFinite _),
    Set.ncard_singleton, ← Digraph.outDegree_eq_ncard] at h1
  have hpos : 1 ≤ D.outDegree u.1 := by
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_singleton v]
    exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr huv) (Set.toFinite _)
  omega

private lemma inDegree_induce_add_one_le {V : Type u} [Fintype V] {D : Digraph V}
    {S : Set V} [Fintype S] {u : S} {v : V} (hv : v ∉ S) (hvu : D.Adj v u.1) :
    (D.induce S).inDegree u + 1 ≤ D.inDegree u.1 := by
  classical
  have hsub : Subtype.val '' ((D.induce S).inNeighborSet u) ⊆ D.inNeighborSet u.1 \ {v} := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨Digraph.induce_adj.mp hw, fun h ↦ hv (h ▸ w.2)⟩
  have h1 : (D.induce S).inDegree u ≤ (D.inNeighborSet u.1 \ {v}).ncard := by
    rw [Digraph.inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hvu) (Set.toFinite _),
    Set.ncard_singleton, ← Digraph.inDegree_eq_ncard] at h1
  have hpos : 1 ≤ D.inDegree u.1 := by
    rw [Digraph.inDegree_eq_ncard, ← Set.ncard_singleton v]
    exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hvu) (Set.toFinite _)
  omega

private lemma outDegree_induce_le {V : Type u} [Fintype V] {D : Digraph V}
    {S : Set V} [Fintype S] (u : S) : (D.induce S).outDegree u ≤ D.outDegree u.1 := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact Digraph.induce_adj.mp hw)
    (Set.toFinite _)

private lemma inDegree_induce_le {V : Type u} [Fintype V] {D : Digraph V}
    {S : Set V} [Fintype S] (u : S) : (D.induce S).inDegree u ≤ D.inDegree u.1 := by
  rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact Digraph.induce_adj.mp hw)
    (Set.toFinite _)

private lemma totalDegree_induce_pair_le_two {V : Type u} [Fintype V] {D : Digraph V}
    {x y z : V} [Fintype (({y, x} : Set V)ᶜ : Set V)] (hz : z ∈ (({y, x} : Set V)ᶜ : Set V))
    (hdeg : D.totalDegree z ≤ 4) (hxz : D.Adj x z) (hzy : D.Adj z y) :
    (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨z, hz⟩ ≤ 2 := by
  have h1 : (D.induce (({y, x} : Set V)ᶜ : Set V)).outDegree ⟨z, hz⟩ + 1 ≤ D.outDegree z :=
    outDegree_induce_add_one_le (D := D) (S := ({y, x} : Set V)ᶜ) (u := ⟨z, hz⟩)
      (v := y) (fun h ↦ h (.inl rfl)) hzy
  have h2 : (D.induce (({y, x} : Set V)ᶜ : Set V)).inDegree ⟨z, hz⟩ + 1 ≤ D.inDegree z :=
    inDegree_induce_add_one_le (D := D) (S := ({y, x} : Set V)ᶜ) (u := ⟨z, hz⟩)
      (v := x) (fun h ↦ h (.inr rfl)) hxz
  rw [Digraph.totalDegree_def] at hdeg ⊢; omega

private lemma totalDegree_induce_pair_le_three_of_in {V : Type u} [Fintype V] {D : Digraph V}
    {x y a : V} [Fintype (({y, x} : Set V)ᶜ : Set V)] (ha : a ∈ (({y, x} : Set V)ᶜ : Set V))
    (hdeg : D.totalDegree a ≤ 4) (hxa : D.Adj x a) :
    (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨a, ha⟩ ≤ 3 := by
  have h1 : (D.induce (({y, x} : Set V)ᶜ : Set V)).inDegree ⟨a, ha⟩ + 1 ≤ D.inDegree a :=
    inDegree_induce_add_one_le (D := D) (S := ({y, x} : Set V)ᶜ) (u := ⟨a, ha⟩)
      (v := x) (fun h ↦ h (.inr rfl)) hxa
  have h2 : (D.induce (({y, x} : Set V)ᶜ : Set V)).outDegree ⟨a, ha⟩ ≤ D.outDegree a :=
    outDegree_induce_le (D := D) (S := ({y, x} : Set V)ᶜ) ⟨a, ha⟩
  rw [Digraph.totalDegree_def] at hdeg ⊢; omega

private lemma totalDegree_induce_pair_le_three_of_out {V : Type u} [Fintype V] {D : Digraph V}
    {x y b : V} [Fintype (({y, x} : Set V)ᶜ : Set V)] (hb : b ∈ (({y, x} : Set V)ᶜ : Set V))
    (hdeg : D.totalDegree b ≤ 4) (hby : D.Adj b y) :
    (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨b, hb⟩ ≤ 3 := by
  have h1 : (D.induce (({y, x} : Set V)ᶜ : Set V)).outDegree ⟨b, hb⟩ + 1 ≤ D.outDegree b :=
    outDegree_induce_add_one_le (D := D) (S := ({y, x} : Set V)ᶜ) (u := ⟨b, hb⟩)
      (v := y) (fun h ↦ h (.inl rfl)) hby
  have h2 : (D.induce (({y, x} : Set V)ᶜ : Set V)).inDegree ⟨b, hb⟩ ≤ D.inDegree b :=
    inDegree_induce_le (D := D) (S := ({y, x} : Set V)ᶜ) ⟨b, hb⟩
  rw [Digraph.totalDegree_def] at hdeg ⊢; omega

private lemma H1_orientation_dichotomy {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (H1.Adj j i ∧ H1.Adj i k ∧ H1.Adj k j) ∨ (H1.Adj i j ∧ H1.Adj j k ∧ H1.Adj k i) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [H1_adj]

private lemma card_inter_pair_le_one {W : Type u} {E : Digraph W} {u v : W}
    (hne : E.toSCC u ≠ E.toSCC v) (C : E.SCC) : (C.carrier ∩ ({u, v} : Set W)).ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  rintro a ⟨haC, ha⟩ b ⟨hbC, hb⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (hne (haC.trans hbC.symm)).elim
  · exact (hne (hbC.trans haC.symm)).elim
  · rfl

private lemma contra_of_fvs_le_induce_compl_yx {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hyx : D.Adj y x)
    [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5)
    (hfvs_le : D.feedbackVertexNumber ≤
      (D.induce (({y, x} : Set V)ᶜ : Set V)).feedbackVertexNumber) : False := by
  have ha := Hlemma_a hD'_inH
  have hcard := card_compl_pair (hmin.isLoopless.ne_of_adj hyx)
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  omega

private lemma isFeedbackVertexSet_empty_pair_yx {V : Type u} {D : Digraph V}
    (hor : D.IsOriented) {y x : V} (hyx : D.Adj y x) :
    (D.induce ({y, x} : Set V)).IsFeedbackVertexSet (∅ : Set ({y, x} : Set V)) := by
  classical
  rw [Digraph.isFeedbackVertexSet_iff]
  have hy_ne : y ≠ x := hor.isLoopless.ne_of_adj hyx
  let r : ({y, x} : Set V) → ℕ := fun u ↦ if u.1 = y then 0 else 1
  have hr : ∀ a b : ({y, x} : Set V), (D.induce ({y, x} : Set V)).Adj a b → r a < r b := by
    intro a b hab
    have hD : D.Adj a.1 b.1 := Digraph.induce_adj.mp hab
    have ha' : a.1 = y ∨ a.1 = x := a.2
    have hb' : b.1 = y ∨ b.1 = x := b.2
    rcases ha' with ha | ha <;> rcases hb' with hb | hb
    · rw [ha, hb] at hD; exact (hor.isLoopless _ hD).elim
    · simp only [r, ha, hb, ↓reduceIte]; split_ifs with hxy
      · exact (hy_ne hxy.symm).elim
      · omega
    · rw [ha, hb] at hD; exact (hor.not_adj_symm hyx hD).elim
    · rw [ha, hb] at hD; exact (hor.isLoopless _ hD).elim
  intro v hvv
  have hlt : ∀ {a b : ((∅ : Set ({y, x} : Set V))ᶜ : Set ({y, x} : Set V))},
      TransGen ((D.induce ({y, x} : Set V)).induce ∅ᶜ).Adj a b → r a.1 < r b.1 := by
    intro a b hab; induction hab with
    | single h => exact hr _ _ (Digraph.induce_adj.mp h)
    | tail _ h ih => exact ih.trans (hr _ _ (Digraph.induce_adj.mp h))
  exact lt_irrefl _ (hlt hvv)

private lemma isFeedbackVertexSet_of_inNeighbors_y_subset {V : Type u} {D : Digraph V}
    {y x : V} (hx_in : ∀ a : V, D.Adj a x → a = y)
    {F' : Set (({y, x} : Set V)ᶜ : Set V)}
    (hF' : (D.induce (({y, x} : Set V)ᶜ : Set V)).IsFeedbackVertexSet F')
    (hy_in : ∀ a : V, D.Adj a y → a ∈ Subtype.val '' F') :
    D.IsFeedbackVertexSet (Subtype.val '' F') := by
  let S : Set V := ({y, x} : Set V)ᶜ
  let F : Set V := Subtype.val '' F'
  rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
  have hno_y : ∀ {a b : (Fᶜ : Set V)}, (D.induce Fᶜ).Adj a b → b.1 ≠ y := fun {a b} hab hby ↦
    a.2 (hy_in a.1 (hby ▸ Digraph.induce_adj.mp hab))
  have hcyc_ne_y : ∀ {w : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj w w → w.1 ≠ y := fun hww ↦
    let ⟨_, _, hpw⟩ := TransGen.tail'_iff.mp hww; hno_y hpw
  have hcyc_S : ∀ {w : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj w w → w.1 ∈ S := fun hww hm ↦
    hm.elim (hcyc_ne_y hww) fun hwx ↦
      let ⟨_, hwp, hpw⟩ := TransGen.tail'_iff.mp hww
      hcyc_ne_y (TransGen.head'_iff.mpr ⟨_, hpw, hwp⟩)
        (hx_in _ (hwx ▸ Digraph.induce_adj.mp hpw))
  intro v hvv
  have hlift : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b →
      ReflTransGen (D.induce Fᶜ).Adj b v → ReflTransGen (D.induce Fᶜ).Adj v a →
      ∀ (ha : a.1 ∈ S) (hb : b.1 ∈ S),
      TransGen ((D.induce S).induce F'ᶜ).Adj
        ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩ ⟨⟨b.1, hb⟩, fun h ↦ b.2 ⟨_, h, rfl⟩⟩ := by
    intro a b hab; induction hab with
    | @single c h =>
      intro _ _ ha hc
      exact .single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr
        ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp h)))
    | @tail m c hma hmc ih =>
      intro hcv hva ha hc
      have hmv : ReflTransGen (D.induce Fᶜ).Adj m v := hcv.head hmc
      have hmm : TransGen (D.induce Fᶜ).Adj m m := by
        rcases Relation.ReflTransGen.cases_head (hmv.trans hva) with heq | ⟨q, hmq, hqa⟩
        · exact heq ▸ hma
        · exact TransGen.head'_iff.mpr ⟨q, hmq, hqa.trans hma.to_reflTransGen⟩
      exact (ih hmv hva ha (hcyc_S hmm)).tail (Digraph.induce_adj.mpr
        (Digraph.induce_adj.mpr ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
  exact hF' _ (hlift hvv .refl .refl (hcyc_S hvv) (hcyc_S hvv))

private lemma fvs_le_of_cross_F3b {V : Type u} [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) {x y z a b : V} (hyx : D.Adj y x)
    (hxin : D.inDegree x = 1) (hyout : D.outDegree y = 1)
    (hx_out_eq : ∀ u, D.Adj x u → u = z ∨ u = a)
    (hy_in_eq : ∀ u, D.Adj u y → u = z ∨ u = b)
    {F' : Set (({y, x} : Set V)ᶜ : Set V)}
    (hF' : (D.induce (({y, x} : Set V)ᶜ : Set V)).IsFeedbackVertexSet F')
    (hzF : z ∈ Subtype.val '' F')
    (habF : a ∈ Subtype.val '' F' ∨ b ∈ Subtype.val '' F') :
    D.feedbackVertexNumber ≤ F'.ncard := by
  have hle : D.feedbackVertexNumber ≤ (∅ : Set ({y, x} : Set V)).ncard + F'.ncard := by
    refine fvs_le_add_of_at_most_one_cross_arc
      (isFeedbackVertexSet_empty_pair_yx hor hyx) hF' ?_
    rcases habF with haF | hbF
    · refine ⟨b, y, fun p q hpF hqF hs hpq ↦ ?_⟩
      rcases hs with ⟨hpS, hqSc⟩ | ⟨hpSc, hqS⟩
      · rcases hpS with hpy | hpx
        · exact (hqSc (.inr (unique_out_neighbor_of_eq_one hyout hyx (hpy ▸ hpq)))).elim
        · rcases hx_out_eq q (hpx ▸ hpq) with hqz | hqa
          · exact (hqF (.inr (hqz ▸ hzF))).elim
          · exact (hqF (.inr (hqa ▸ haF))).elim
      · rcases hqS with hqy | hqx
        · rcases hy_in_eq p (hqy ▸ hpq) with hpz | hpb
          · exact (hpF (.inr (hpz ▸ hzF))).elim
          · exact ⟨hpb, hqy⟩
        · exact (hpSc (.inl (unique_in_neighbor_of_eq_one hxin hyx (hqx ▸ hpq)))).elim
    · refine ⟨x, a, fun p q hpF hqF hs hpq ↦ ?_⟩
      rcases hs with ⟨hpS, hqSc⟩ | ⟨hpSc, hqS⟩
      · rcases hpS with hpy | hpx
        · exact (hqSc (.inr (unique_out_neighbor_of_eq_one hyout hyx (hpy ▸ hpq)))).elim
        · rcases hx_out_eq q (hpx ▸ hpq) with hqz | hqa
          · exact (hqF (.inr (hqz ▸ hzF))).elim
          · exact ⟨hpx, hqa⟩
      · rcases hqS with hqy | hqx
        · rcases hy_in_eq p (hqy ▸ hpq) with hpz | hpb
          · exact (hpF (.inr (hpz ▸ hzF))).elim
          · exact (hpF (.inr (hpb ▸ hbF))).elim
        · exact (hpSc (.inl (unique_in_neighbor_of_eq_one hxin hyx (hqx ▸ hpq)))).elim
  simpa using hle

private lemma bijective_of_fin5_tupleF {V : Type u} {S : Finset V} {g : Fin 5 → V}
    (hinj : Injective g) (hmem : ∀ k : Fin 5, g k ∈ (S : Set V))
    (hbij : ∀ w ∈ (S : Set V), ∃ k : Fin 5, g k = w) :
    Bijective (fun k : Fin 5 ↦ (⟨g k, hmem k⟩ : (S : Set V))) :=
  ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
   fun ⟨w, hw⟩ ↦ let ⟨k, hk⟩ := hbij w hw; ⟨k, Subtype.ext hk⟩⟩

private noncomputable def H3_iso_of_finset {V : Type u} {D : Digraph V}
    (hor : D.IsOriented) {S : Finset V} {g : Fin 5 → V} (hinj : Injective g)
    (hmem : ∀ k : Fin 5, g k ∈ (S : Set V))
    (hbij : ∀ w ∈ (S : Set V), ∃ k : Fin 5, g k = w)
    (h01 : D.Adj (g 0) (g 1)) (h12 : D.Adj (g 1) (g 2)) (h20 : D.Adj (g 2) (g 0))
    (h34 : D.Adj (g 3) (g 4)) (h40 : D.Adj (g 4) (g 0)) (h13 : D.Adj (g 1) (g 3))
    (h42 : D.Adj (g 4) (g 2)) (h23 : D.Adj (g 2) (g 3))
    (hn03 : ¬ D.Adj (g 0) (g 3)) (hn30 : ¬ D.Adj (g 3) (g 0))
    (hn14 : ¬ D.Adj (g 1) (g 4)) (hn41 : ¬ D.Adj (g 4) (g 1)) :
    H3.Iso (D.induce (S : Set V)) :=
  { toEquiv := Equiv.ofBijective (fun k ↦ ⟨g k, hmem k⟩)
      (bijective_of_fin5_tupleF hinj hmem hbij)
    map_rel_iff' := by
      intro a b
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, Digraph.induce_adj]
      symm; rw [H3_adj]
      fin_cases a <;> fin_cases b
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h01
      · exact iff_of_false (by decide) (hor.not_adj_symm h20)
      · exact iff_of_false (by decide) hn03
      · exact iff_of_false (by decide) (hor.not_adj_symm h40)
      · exact iff_of_false (by decide) (hor.not_adj_symm h01)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h12
      · exact iff_of_true (by decide) h13
      · exact iff_of_false (by decide) hn14
      · exact iff_of_true (by decide) h20
      · exact iff_of_false (by decide) (hor.not_adj_symm h12)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h23
      · exact iff_of_false (by decide) (hor.not_adj_symm h42)
      · exact iff_of_false (by decide) hn30
      · exact iff_of_false (by decide) (hor.not_adj_symm h13)
      · exact iff_of_false (by decide) (hor.not_adj_symm h23)
      · exact iff_of_false (by decide) (hor.isLoopless _)
      · exact iff_of_true (by decide) h34
      · exact iff_of_true (by decide) h40
      · exact iff_of_false (by decide) hn41
      · exact iff_of_true (by decide) h42
      · exact iff_of_false (by decide) (hor.not_adj_symm h34)
      · exact iff_of_false (by decide) (hor.isLoopless _) }

private lemma boundaryFinset_subset_compl_wcc {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} (W : (D.induce (S : Set V)ᶜ).WCC) :
    boundaryFinset D (W.finset.image Subtype.val) ⊆ boundaryFinset D S := by
  classical
  let T : Finset V := W.finset.image Subtype.val
  have hT_sub : T ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  intro p hp; rw [mem_boundaryFinset] at hp ⊢
  rcases hp with ⟨hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · by_cases hp2S : p.2 ∈ S
    · exact ⟨hab, .inr ⟨Finset.mem_compl.mp (hT_sub h1), hp2S⟩⟩
    · obtain ⟨y₁, hy₁, hy₁eq⟩ := Finset.mem_image.mp h1
      have hy₂ : (⟨p.2, hp2S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_left hy₁ (Digraph.induce_adj.mpr (hy₁eq.symm ▸ hab))
      exact (h2 (Finset.mem_image.mpr ⟨⟨p.2, hp2S⟩, hy₂, rfl⟩)).elim
  · by_cases hp1S : p.1 ∈ S
    · exact ⟨hab, .inl ⟨hp1S, Finset.mem_compl.mp (hT_sub h2)⟩⟩
    · obtain ⟨y₂, hy₂, hy₂eq⟩ := Finset.mem_image.mp h2
      have hy₁ : (⟨p.1, hp1S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_right hy₂ (Digraph.induce_adj.mpr (hy₂eq.symm ▸ hab))
      exact (h1 (Finset.mem_image.mpr ⟨⟨p.1, hp1S⟩, hy₁, rfl⟩)).elim

private lemma boundaryFinset_disjoint_compl_wcc {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {W₁ W₂ : (D.induce (S : Set V)ᶜ).WCC} (hne : W₁ ≠ W₂) :
    Disjoint (boundaryFinset D (W₁.finset.image Subtype.val))
      (boundaryFinset D (W₂.finset.image Subtype.val)) := by
  classical
  let T₁ : Finset V := W₁.finset.image Subtype.val
  let T₂ : Finset V := W₂.finset.image Subtype.val
  have hT₁_sub : T₁ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hT₂_sub : T₂ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp (Digraph.WCC.disjoint_finset_of_ne hne)
      hy₁ ((Subtype.ext heq.symm : y₁ = y₂) ▸ hy₂)
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have hpS := mem_boundaryFinset.mp (boundaryFinset_subset_compl_wcc W₁ hp₁)
  rw [mem_boundaryFinset] at hp₁ hp₂
  rcases hpS.2 with ⟨hp1S, _⟩ | ⟨_, hp2S⟩
  · exact Finset.disjoint_left.mp hdisj
      (hp₁.2.elim (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.1)) hp1S).elim) And.right)
      (hp₂.2.elim (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.1)) hp1S).elim) And.right)
  · exact Finset.disjoint_left.mp hdisj
      (hp₁.2.elim And.left (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.2)) hp2S).elim))
      (hp₂.2.elim And.left (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.2)) hp2S).elim))

/-! ### Case F.4 (`d^-(y) = 1`) -/

private lemma claimF_case_F4 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hyx : D.Adj y x) (hxin : D.inDegree x = 1)
    (hyin : D.inDegree y = 1) [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5) : False := by
  classical
  let D' := D.induce (({y, x} : Set V)ᶜ : Set V)
  obtain ⟨w, hwy⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < D.inDegree y)
  have hw_mem : w ∈ (({y, x} : Set V)ᶜ : Set V) := fun h ↦ h.elim
    (fun h1 ↦ hmin.isLoopless y (h1 ▸ hwy))
    (fun h2 ↦ hmin.isOriented.not_adj_symm hyx (h2 ▸ hwy))
  have hsing : ∀ C : D'.SCC, (C.carrier ∩ ({⟨w, hw_mem⟩} : Set _)).ncard ≤ 1 := fun C ↦
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (Set.ncard_singleton _).le
  obtain ⟨F', hF', hF'_card, hwF'⟩ := (Hlemma_b hD'_inH).2 {⟨w, hw_mem⟩} hsing
  have hF : D.IsFeedbackVertexSet (Subtype.val '' F') :=
    isFeedbackVertexSet_of_inNeighbors_y_subset
      (fun a hax ↦ unique_in_neighbor_of_eq_one hxin hyx hax) hF'
      (fun a hay ↦ ⟨⟨w, hw_mem⟩, hwF' (Set.mem_singleton _),
        (unique_in_neighbor_of_eq_one hyin hwy hay).symm⟩)
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
    rw [← hF'_card, ← Set.ncard_image_of_injective F' Subtype.val_injective]
    exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
  exact contra_of_fvs_le_induce_compl_yx hmin hyx hD'_inH harc hfvs_le

/-! ### Case F.3.a (`|N^+(x) ∩ N^-(y)| = 0`, arc contraction) -/

private lemma claimF_case_F3a {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hyx : D.Adj y x)
    (hxin : D.inDegree x = 1) (hxout : D.outDegree x = 2)
    (hyout : D.outDegree y = 1) (hyin : D.inDegree y = 2)
    (hdisj : ∀ v : V, ¬ (D.Adj x v ∧ D.Adj v y)) : False := by
  classical
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  let S : Set V := ({x} : Set V)ᶜ
  let y₀ : S := ⟨y, hy_ne⟩
  let Dstar : Digraph S := ⟨fun a b ↦ D.Adj a.1 b.1 ∨ (a.1 = y ∧ D.Adj x b.1)⟩
  have hno_y_out : ∀ b : S, ¬ D.Adj y b.1 := fun b hyb ↦
    b.2 (unique_out_neighbor_of_eq_one hyout hyx hyb)
  have hDstar_or : Dstar.IsOriented := fun a b hab hba ↦ by
    rcases hab with h1 | ⟨ha, hxb⟩ <;> rcases hba with h2 | ⟨hb, hxa⟩
    · exact hmin.isOriented.not_adj_symm h1 h2
    · exact hdisj a.1 ⟨hxa, hb ▸ h1⟩
    · exact hdisj b.1 ⟨hxb, ha ▸ h2⟩
    · exact hmin.isOriented.not_adj_symm hyx (hb ▸ hxb)
  have hDstar_deg : Dstar.maxTotalDegree ≤ 4 := by
    rw [Digraph.maxTotalDegree_le_iff]; intro v
    by_cases hvy : v.1 = y
    · have hout : Dstar.outDegree v ≤ 2 := by
        rw [Digraph.outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
        have hsub : Subtype.val '' Dstar.outNeighborSet v ⊆ D.outNeighborSet x := by
          rintro _ ⟨w, hw, rfl⟩
          exact hw.elim (fun h ↦ (hno_y_out w (hvy ▸ h)).elim) And.right
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (by rw [← Digraph.outDegree_eq_ncard]; omega)
      have hin : Dstar.inDegree v ≤ 2 := by
        rw [Digraph.inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
        have hsub : Subtype.val '' Dstar.inNeighborSet v ⊆ D.inNeighborSet y := by
          rintro _ ⟨u, hu, rfl⟩
          exact hu.elim (fun h ↦ hvy ▸ h)
            (fun ⟨_, h⟩ ↦ (hmin.isOriented.not_adj_symm hyx (hvy ▸ h)).elim)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (by rw [← Digraph.inDegree_eq_ncard]; omega)
      rw [Digraph.totalDegree_def]; omega
    · have hout : Dstar.outDegree v ≤ D.outDegree v.1 := by
        rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨w, hw, rfl⟩; exact hw.elim id fun ⟨h, _⟩ ↦ (hvy h).elim
      have hin : Dstar.inDegree v ≤ D.inDegree v.1 := by
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        let f : S → V := fun u ↦ if u.1 = y then x else u.1
        refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          dsimp only [f]; split_ifs with huy
          · exact hu.elim (fun h ↦ (hno_y_out v (huy ▸ h)).elim) And.right
          · exact hu.elim id fun ⟨h, _⟩ ↦ (huy h).elim
        · dsimp only [f] at heq; split_ifs at heq with h1 h2 h2
          · exact Subtype.ext (h1.trans h2.symm)
          · exact (u₂.2 heq.symm).elim
          · exact (u₁.2 heq).elim
          · exact Subtype.ext heq
      rw [Digraph.totalDegree_def]
      have hDv := hmin.totalDegree_le v.1; rw [Digraph.totalDegree_def] at hDv; omega
  let φm : V → S := fun v ↦ if h : v = x then y₀ else ⟨v, h⟩
  have hφm_x : φm x = y₀ := by
    dsimp only [φm]; split_ifs with h
    · rfl
    · exact (h rfl).elim
  have hφm_ne : ∀ {v : V} (hv : v ≠ x), φm v = ⟨v, hv⟩ := fun hv ↦ by
    dsimp only [φm]; split_ifs with h
    · exact (hv h).elim
    · rfl
  have hφm_step : ∀ a b : V, D.Adj a b →
      φm a = φm b ∨ Dstar.Adj (φm a) (φm b) := fun a b hab ↦ by
    by_cases ha : a = x
    · have hb_ne : b ≠ x := (hmin.isLoopless.ne_of_adj (ha ▸ hab)).symm
      right; rw [ha, hφm_x, hφm_ne hb_ne]; exact .inr ⟨rfl, ha ▸ hab⟩
    · by_cases hb : b = x
      · left; rw [hφm_ne ha, hb, hφm_x]
        exact Subtype.ext (unique_in_neighbor_of_eq_one hxin hyx (hb ▸ hab))
      · right; rw [hφm_ne ha, hφm_ne hb]; exact .inl hab
  have hDstar_conn : Dstar.toSimpleGraphInclusive.Connected := by
    have : Nonempty S := ⟨y₀⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := (claimA_connected hmin).preconnected a.1 b.1
    have hwalk : ∀ {p q : V}, D.toSimpleGraphInclusive.Walk p q →
        Dstar.toSimpleGraphInclusive.Reachable (φm p) (φm q) := by
      intro p q walk; induction walk with
      | nil => exact .refl _
      | @cons p r q hadj _ ih =>
        have hpr : Dstar.toSimpleGraphInclusive.Reachable (φm p) (φm r) := by
          rcases hadj.2 with h1 | h2
          · rcases hφm_step p r h1 with heq | hst
            · exact heq ▸ .refl _
            · exact SimpleGraph.Adj.reachable ⟨hDstar_or.isLoopless.ne_of_adj hst, .inl hst⟩
          · rcases hφm_step r p h2 with heq | hst
            · exact heq.symm ▸ .refl _
            · exact SimpleGraph.Adj.reachable
                ⟨(hDstar_or.isLoopless.ne_of_adj hst).symm, .inr hst⟩
        exact hpr.trans ih
    have hfa : φm a.1 = a := hφm_ne a.2
    have hfb : φm b.1 = b := hφm_ne b.2
    exact hfa ▸ hfb ▸ hwalk w
  have hh_le : hCount Dstar ≤ 1 := hCount_le_one_of_connected hDstar_conn
  have harc_le : Dstar.arcCount + 1 ≤ D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
    let Astar := Finset.univ.filter fun p : S × S ↦ Dstar.Adj p.1 p.2
    let A := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
    let f : S × S → V × V := fun p ↦ if p.1.1 = y then (x, p.2.1) else (p.1.1, p.2.1)
    have hf_mem : ∀ p ∈ Astar, f p ∈ A.erase (y, x) := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      dsimp only [f]; split_ifs with hp1
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (Prod.mk.inj h).1.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hp'.elim (fun h ↦ (hno_y_out p.2 (hp1 ▸ h)).elim) And.right⟩⟩
      · exact Finset.mem_erase.mpr ⟨fun h ↦ p.2.2 (Prod.mk.inj h).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hp'.elim id fun ⟨h, _⟩ ↦ (hp1 h).elim⟩⟩
    have hf_inj : ∀ p₁ ∈ Astar, ∀ p₂ ∈ Astar, f p₁ = f p₂ → p₁ = p₂ := fun p₁ _ p₂ _ heq ↦ by
      dsimp only [f] at heq; split_ifs at heq with h1 h2 h2
      · exact Prod.ext (Subtype.ext (h1.trans h2.symm)) (Subtype.ext (Prod.mk.inj heq).2)
      · exact (p₂.1.2 (Prod.mk.inj heq).1.symm).elim
      · exact (p₁.1.2 (Prod.mk.inj heq).1).elim
      · exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    have hcard_le := Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hA_card : (A.erase (y, x)).card + 1 = A.card :=
      Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩)
    change Astar.card + 1 ≤ A.card; omega
  have hfvs_le : D.feedbackVertexNumber ≤ Dstar.feedbackVertexNumber := by
    obtain ⟨Fstar, hFstar, hFstar_card⟩ := Dstar.exists_isFeedbackVertexSet_ncard_eq
    have hF : D.IsFeedbackVertexSet (Subtype.val '' Fstar) := by
      let F : Set V := Subtype.val '' Fstar
      rw [Digraph.isFeedbackVertexSet_iff] at hFstar ⊢
      by_cases hyF : y₀ ∈ Fstar
      · have hy_mem_F : y ∈ F := ⟨y₀, hyF, rfl⟩
        have hno_x : ∀ {a b : (Fᶜ : Set V)}, (D.induce Fᶜ).Adj a b → b.1 ≠ x :=
          fun {a b} hab hbx ↦ a.2 ((unique_in_neighbor_of_eq_one hxin hyx
            (hbx ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hab)) ▸ hy_mem_F)
        intro v hvv
        have hvx : v.1 ≠ x := let ⟨_, _, hpv⟩ := TransGen.tail'_iff.mp hvv; hno_x hpv
        have hlift : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b → (ha : a.1 ≠ x) →
            ∀ (hb : b.1 ≠ x), TransGen (Dstar.induce Fstarᶜ).Adj
              ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩ ⟨⟨b.1, hb⟩, fun h ↦ b.2 ⟨_, h, rfl⟩⟩ := by
          intro a b hab; induction hab with
          | @single c h =>
            intro ha hc
            exact .single (Digraph.induce_adj.mpr (show Dstar.Adj ⟨a.1, ha⟩ ⟨c.1, hc⟩ from
              .inl ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp h)))
          | @tail m c hma hmc ih =>
            intro ha hc
            have hm : m.1 ≠ x := let ⟨_, _, hpm⟩ := TransGen.tail'_iff.mp hma; hno_x hpm
            exact (ih ha hm).tail (Digraph.induce_adj.mpr
              (show Dstar.Adj ⟨m.1, hm⟩ ⟨c.1, hc⟩ from
                .inl ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
        exact hFstar _ (hlift hvv hvx hvx)
      · let ψ : (Fᶜ : Set V) → (Fstarᶜ : Set S) := fun u ↦
          ⟨φm u.1, fun hmem ↦ by
            by_cases hux : u.1 = x
            · rw [hux, hφm_x] at hmem; exact hyF hmem
            · rw [hφm_ne hux] at hmem; exact u.2 ⟨⟨u.1, hux⟩, hmem, rfl⟩⟩
        have hstep : ∀ {a b : (Fᶜ : Set V)}, (D.induce Fᶜ).Adj a b →
            (a.1 = y ∧ b.1 = x) ∨ (Dstar.induce Fstarᶜ).Adj (ψ a) (ψ b) := fun {a b} hab ↦ by
          have hD : D.Adj a.1 b.1 := (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hab
          rcases hφm_step a.1 b.1 hD with heq | hst
          · by_cases ha : a.1 = x
            · have hb_ne : b.1 ≠ x := (hmin.isLoopless.ne_of_adj (ha ▸ hD)).symm
              rw [ha, hφm_x, hφm_ne hb_ne] at heq
              have hby : b.1 = y := (congrArg Subtype.val heq).symm
              rw [ha, hby] at hD; exact (hmin.isOriented.not_adj_symm hyx hD).elim
            · by_cases hb : b.1 = x
              · exact .inl ⟨unique_in_neighbor_of_eq_one hxin hyx (hb ▸ hD), hb⟩
              · rw [hφm_ne ha, hφm_ne hb] at heq
                exact (hmin.isLoopless _ ((congrArg Subtype.val heq) ▸ hD)).elim
          · exact .inr (Digraph.induce_adj.mpr hst)
        have hpath : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b →
            (a.1 = y ∧ b.1 = x) ∨ TransGen (Dstar.induce Fstarᶜ).Adj (ψ a) (ψ b) := by
          intro a b hab; induction hab with
          | single h => exact (hstep h).imp id TransGen.single
          | @tail m c _ hmc ih =>
            rcases ih with ⟨hay, hmx⟩ | htg
            · rcases hstep hmc with ⟨hmy, _⟩ | hst
              · exact (hy_ne (hmy.symm.trans hmx)).elim
              · have heq : ψ a = ψ m := Subtype.ext (by
                  change φm a.1 = φm m.1; rw [hay, hmx, hφm_ne hy_ne, hφm_x])
                exact .inr (.single (heq ▸ hst))
            · rcases hstep hmc with ⟨hmy, hcx⟩ | hst
              · have heq : ψ m = ψ c := Subtype.ext (by
                  change φm m.1 = φm c.1; rw [hmy, hcx, hφm_ne hy_ne, hφm_x])
                exact .inr (heq ▸ htg)
              · exact .inr (htg.tail hst)
        intro v hvv
        rcases hpath hvv with ⟨hvy, hvx⟩ | hcyc
        · exact hy_ne (hvy.symm.trans hvx)
        · exact hFstar _ hcyc
    rw [← hFstar_card, ← Set.ncard_image_of_injective Fstar Subtype.val_injective]
    exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
  have hcard_S := card_compl_singleton x
  have hS_lt : Fintype.card S < Fintype.card V := by dsimp only [S]; omega
  have hbound := hmin.bound_of_lt hS_lt hDstar_or hDstar_deg
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  dsimp only [S] at hcard_S hbound hfvs_le hh_le harc_le
  omega

/-! ### Case F.3.b (`|N^+(x) ∩ N^-(y)| = 1`) -/

private lemma claimF_case_F3b_H2 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z a b : V} (hyx : D.Adj y x)
    (hza : z ≠ a) (hzb : z ≠ b) (hab_ne : a ≠ b)
    (hx_out_eq : ∀ u, D.Adj x u → u = z ∨ u = a)
    (hy_in_eq : ∀ u, D.Adj u y → u = z ∨ u = b)
    (hxin : D.inDegree x = 1) (hyout : D.outDegree y = 1)
    [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5)
    {hzS : z ∈ (({y, x} : Set V)ᶜ : Set V)}
    {haS : a ∈ (({y, x} : Set V)ᶜ : Set V)}
    {hbS : b ∈ (({y, x} : Set V)ᶜ : Set V)}
    (haC : (⟨a, haS⟩ : (({y, x} : Set V)ᶜ : Set V)) ∈
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier)
    (hbC : (⟨b, hbS⟩ : (({y, x} : Set V)ᶜ : Set V)) ∈
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier)
    (hz_deg_le : (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨z, hzS⟩ ≤ 2)
    (ha_deg_le : (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨a, haS⟩ ≤ 3)
    (hb_deg_le : (D.induce (({y, x} : Set V)ᶜ : Set V)).totalDegree ⟨b, hbS⟩ ≤ 3)
    (φ2 : ((D.induce (({y, x} : Set V)ᶜ : Set V)).induce
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier).Iso H2) : False := by
  classical
  let S : Set V := ({y, x} : Set V)ᶜ
  let D' := D.induce S
  let C₁ : D'.SCC := D'.toSCC ⟨z, hzS⟩
  have hzC : (⟨z, hzS⟩ : S) ∈ C₁.carrier := rfl
  have hz_phi : φ2 ⟨⟨z, hzS⟩, hzC⟩ = 1 := by
    refine (H2_totalDegree_eq_two_iff _).mp ?_
    have ho := H2_outDegree_pos (φ2 ⟨⟨z, hzS⟩, hzC⟩)
    have hi := H2_inDegree_pos (φ2 ⟨⟨z, hzS⟩, hzC⟩)
    have hle : H2.totalDegree (φ2 ⟨⟨z, hzS⟩, hzC⟩) ≤ 2 := by
      rw [φ2.totalDegree_eq]
      exact (D'.totalDegree_induce_le C₁.carrier ⟨⟨z, hzS⟩, hzC⟩).trans hz_deg_le
    rw [Digraph.totalDegree_def] at *; omega
  have h34_of_le3 : ∀ {u : C₁.carrier}, u ≠ ⟨⟨z, hzS⟩, hzC⟩ →
      D'.totalDegree u.1 ≤ 3 → φ2 u = 3 ∨ φ2 u = 4 := fun {u} hne hdeg ↦ by
    refine (H2_totalDegree_eq_three_iff _).mp ?_
    have hle : H2.totalDegree (φ2 u) ≤ 3 := by
      rw [φ2.totalDegree_eq]; exact (D'.totalDegree_induce_le C₁.carrier u).trans hdeg
    have hne2 : H2.totalDegree (φ2 u) ≠ 2 := fun h ↦
      hne (φ2.injective (((H2_totalDegree_eq_two_iff _).mp h).trans hz_phi.symm))
    have ho := H2_outDegree_pos (φ2 u); have hi := H2_inDegree_pos (φ2 u)
    have htd := H2.totalDegree_def (φ2 u)
    omega
  have ha_phi : φ2 ⟨⟨a, haS⟩, haC⟩ = 3 ∨ φ2 ⟨⟨a, haS⟩, haC⟩ = 4 :=
    h34_of_le3 (fun h ↦ hza (congrArg (fun q : C₁.carrier ↦ q.1.1) h).symm) ha_deg_le
  have hb_phi : φ2 ⟨⟨b, hbS⟩, hbC⟩ = 3 ∨ φ2 ⟨⟨b, hbS⟩, hbC⟩ = 4 :=
    h34_of_le3 (fun h ↦ hzb (congrArg (fun q : C₁.carrier ↦ q.1.1) h).symm) hb_deg_le
  have hab_phi_ne : φ2 ⟨⟨a, haS⟩, haC⟩ ≠ φ2 ⟨⟨b, hbS⟩, hbC⟩ := fun h ↦
    hab_ne (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ2.injective h))
  have hdeg_eq : ∀ u : C₁.carrier, D'.totalDegree u.1 = (D'.induce C₁.carrier).totalDegree u := by
    intro u
    have hge := D'.totalDegree_induce_le C₁.carrier u
    have hC : (D'.induce C₁.carrier).totalDegree u = H2.totalDegree (φ2 u) :=
      (φ2.totalDegree_eq u).symm
    have hD'le : D'.totalDegree u.1 ≤ 4 :=
      (D.totalDegree_induce_le S u.1).trans (hmin.totalDegree_le u.1.1)
    have hu_ab : φ2 u = 3 ∨ φ2 u = 4 → u = ⟨⟨a, haS⟩, haC⟩ ∨ u = ⟨⟨b, hbS⟩, hbC⟩ := fun hk ↦ by
      rcases hk with hk | hk <;> rcases ha_phi with h1 | h1 <;> rcases hb_phi with h2 | h2
      all_goals first
        | exact (hab_phi_ne (h1.trans h2.symm)).elim
        | exact .inl (φ2.injective (hk.trans h1.symm))
        | exact .inr (φ2.injective (hk.trans h2.symm))
    have hle : D'.totalDegree u.1 ≤ H2.totalDegree (φ2 u) := by
      have hk_eq : φ2 u = 0 ∨ φ2 u = 1 ∨ φ2 u = 2 ∨ φ2 u = 3 ∨ φ2 u = 4 := by
        have hfin : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
        exact hfin (φ2 u)
      rcases hk_eq with hk | hk | hk | hk | hk
      · rw [hk, H2_totalDegree]; exact hD'le
      · rw [hk, H2_totalDegree, φ2.injective (hk.trans hz_phi.symm)]; exact hz_deg_le
      · rw [hk, H2_totalDegree]; exact hD'le
      · rw [hk, H2_totalDegree]; rcases hu_ab (.inl hk) with rfl | rfl <;> assumption
      · rw [hk, H2_totalDegree]; rcases hu_ab (.inr hk) with rfl | rfl <;> assumption
    omega
  have hC₁_univ : C₁.carrier = Set.univ := by
    by_contra hnu
    obtain ⟨u, huC, v, hvC, huv | hvu⟩ :=
      Digraph.exists_adj_mem_notMem_of_preconnected hD'_inH.connected.preconnected
        C₁.carrier_nonempty hnu
    · have h1 := outDegree_induce_add_one_le (D := D') (S := C₁.carrier) (u := ⟨u, huC⟩) hvC huv
      have h2 := inDegree_induce_le (D := D') (S := C₁.carrier) ⟨u, huC⟩
      have h3 := hdeg_eq ⟨u, huC⟩
      rw [Digraph.totalDegree_def, Digraph.totalDegree_def] at h3; omega
    · have h1 := inDegree_induce_add_one_le (D := D') (S := C₁.carrier) (u := ⟨u, huC⟩) hvC hvu
      have h2 := outDegree_induce_le (D := D') (S := C₁.carrier) ⟨u, huC⟩
      have h3 := hdeg_eq ⟨u, huC⟩
      rw [Digraph.totalDegree_def, Digraph.totalDegree_def] at h3; omega
  let ψ : D'.Iso H2 :=
    { toFun := fun u ↦ φ2 ⟨u, hC₁_univ.symm ▸ Set.mem_univ u⟩
      invFun := fun k ↦ (φ2.symm k).1
      left_inv := fun u ↦ congrArg Subtype.val (φ2.left_inv _)
      right_inv := fun k ↦ (congrArg φ2 (Subtype.ext rfl)).trans (φ2.right_inv k)
      map_rel_iff' := fun {u v} ↦
        (φ2.map_rel_iff (a := ⟨u, hC₁_univ.symm ▸ Set.mem_univ u⟩)
          (b := ⟨v, hC₁_univ.symm ▸ Set.mem_univ v⟩)).trans Digraph.induce_adj }
  let F0 : Set (Fin 5) := if φ2 ⟨⟨a, haS⟩, haC⟩ = 3 then {1, 3} else {1, 4}
  have hF0_fvs : H2.IsFeedbackVertexSet F0 := by
    dsimp only [F0]; split_ifs
    · exact H2_fvs_y_a
    · exact H2_fvs_y_b
  have hF0_card : F0.ncard = 2 := by
    dsimp only [F0]; split_ifs <;> exact Set.ncard_pair (by decide)
  let F' : Set S := ψ ⁻¹' F0
  have hF'_fvs : D'.IsFeedbackVertexSet F' := ψ.isFeedbackVertexSet_preimage_iff.mpr hF0_fvs
  have hF'_card : F'.ncard = 2 := by
    rw [← Set.ncard_image_of_injective F' ψ.injective,
      Set.image_preimage_eq F0 ψ.surjective, hF0_card]
  have hzF' : ⟨z, hzS⟩ ∈ F' := by
    change φ2 ⟨⟨z, hzS⟩, _⟩ ∈ F0
    rw [show (⟨⟨z, hzS⟩, hC₁_univ.symm ▸ Set.mem_univ _⟩ : C₁.carrier) = ⟨⟨z, hzS⟩, hzC⟩ from rfl,
      hz_phi]
    dsimp only [F0]; split_ifs <;> simp
  have haF' : ⟨a, haS⟩ ∈ F' := by
    change φ2 ⟨⟨a, haS⟩, _⟩ ∈ F0
    rw [show (⟨⟨a, haS⟩, hC₁_univ.symm ▸ Set.mem_univ _⟩ : C₁.carrier) = ⟨⟨a, haS⟩, haC⟩ from rfl]
    dsimp only [F0]; split_ifs with h
    · simp [h]
    · rcases ha_phi with h3 | h4
      · exact (h h3).elim
      · simp [h4]
  have hfvs_D : D.feedbackVertexNumber ≤ 2 := by
    have hle := fvs_le_of_cross_F3b hmin.isOriented hyx hxin hyout hx_out_eq hy_in_eq hF'_fvs
      ⟨⟨z, hzS⟩, hzF', rfl⟩ (.inl ⟨⟨a, haS⟩, haF', rfl⟩)
    omega
  have hcard_S : Fintype.card S = 5 := by
    rw [Fintype.card_congr ψ.toEquiv, Fintype.card_fin]
  have harc_D' : D'.arcCount = 8 := by rw [← ψ.arcCount_eq, H2_arcCount]
  have hcard_V := card_compl_pair (hmin.isLoopless.ne_of_adj hyx)
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  dsimp only [D', S] at hcard_S harc_D'
  omega

private lemma claimF_case_F3b_H1 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z a b : V} (hyx : D.Adj y x)
    (hxz : D.Adj x z) (hxa : D.Adj x a) (hzy : D.Adj z y) (hby : D.Adj b y)
    (hza : z ≠ a) (hzb : z ≠ b) (hab_ne : a ≠ b)
    (hx_out_eq : ∀ u, D.Adj x u → u = z ∨ u = a)
    (hy_in_eq : ∀ u, D.Adj u y → u = z ∨ u = b)
    (hxin : D.inDegree x = 1) (hyout : D.outDegree y = 1)
    [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5)
    {hzS : z ∈ (({y, x} : Set V)ᶜ : Set V)}
    {haS : a ∈ (({y, x} : Set V)ᶜ : Set V)}
    {hbS : b ∈ (({y, x} : Set V)ᶜ : Set V)}
    (haC : (⟨a, haS⟩ : (({y, x} : Set V)ᶜ : Set V)) ∈
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier)
    (hbC : (⟨b, hbS⟩ : (({y, x} : Set V)ᶜ : Set V)) ∈
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier)
    (φ1 : ((D.induce (({y, x} : Set V)ᶜ : Set V)).induce
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hzS⟩).carrier).Iso H1) : False := by
  classical
  let S : Set V := ({y, x} : Set V)ᶜ
  let D' := D.induce S
  let C₁ : D'.SCC := D'.toSCC ⟨z, hzS⟩
  have hzC : (⟨z, hzS⟩ : S) ∈ C₁.carrier := rfl
  let iz := φ1 ⟨⟨z, hzS⟩, hzC⟩
  let ia := φ1 ⟨⟨a, haS⟩, haC⟩
  let ib := φ1 ⟨⟨b, hbS⟩, hbC⟩
  have hiza : iz ≠ ia := fun h ↦ hza (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h))
  have hizb : iz ≠ ib := fun h ↦ hzb (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h))
  have hiab : ia ≠ ib := fun h ↦ hab_ne (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h))
  have hC₁_cov : ∀ u : C₁.carrier, u.1.1 = z ∨ u.1.1 = a ∨ u.1.1 = b := fun u ↦ by
    have : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → q ≠ r → s = p ∨ s = q ∨ s = r := by decide
    rcases this iz ia ib (φ1 u) hiza hizb hiab with h | h | h
    · exact .inl (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h))
    · exact .inr (.inl (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h)))
    · exact .inr (.inr (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h)))
  rcases H1_orientation_dichotomy hiza hizb hiab with ⟨_, _, hba_H⟩ | ⟨hza_H, hab_H, hbz_H⟩
  · -- Figure Df3b(a): `a → z → b → a`; any min FVS `F'` of `D'` containing `z` is an FVS of `D`.
    have hba : D.Adj b a := (Digraph.induce_adj (D := D) (S := S)).mp
      ((Digraph.induce_adj (D := D') (S := C₁.carrier)).mp (φ1.map_rel_iff.mp hba_H))
    have hsing : ∀ C : D'.SCC, (C.carrier ∩ ({⟨z, hzS⟩} : Set S)).ncard ≤ 1 := fun C ↦
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (Set.ncard_singleton _).le
    obtain ⟨F', hF', hF'_card, hzF'⟩ := (Hlemma_b hD'_inH).2 {⟨z, hzS⟩} hsing
    have hz_mem_F : z ∈ Subtype.val '' F' := ⟨⟨z, hzS⟩, hzF' (Set.mem_singleton _), rfl⟩
    let F : Set V := Subtype.val '' F'
    have hF : D.IsFeedbackVertexSet F := by
      rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
      let π : (Fᶜ : Set V) → D'.SCC := fun u ↦ if h : u.1 ∈ S then D'.toSCC ⟨u.1, h⟩ else C₁
      have hπ_pos : ∀ {u : (Fᶜ : Set V)} (hu : u.1 ∈ S), π u = D'.toSCC ⟨u.1, hu⟩ :=
        fun hu ↦ by dsimp only [π]; split_ifs; rfl
      have hπ_neg : ∀ {u : (Fᶜ : Set V)}, u.1 ∉ S → π u = C₁ :=
        fun hu ↦ by dsimp only [π]; split_ifs; rfl
      have hπ_le : ∀ {p q : (Fᶜ : Set V)}, (D.induce Fᶜ).Adj p q → π p ≤ π q :=
        fun {p q} hpq ↦ by
        have hD : D.Adj p.1 q.1 := (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hpq
        by_cases hp : p.1 ∈ S <;> by_cases hq : q.1 ∈ S
        · rw [hπ_pos hp, hπ_pos hq]
          exact Digraph.toSCC_le_of_adj (Digraph.induce_adj.mpr hD)
        · rw [hπ_pos hp, hπ_neg hq]
          have hqyx : q.1 = y ∨ q.1 = x := by
            simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_not] using hq
          rcases hqyx with hqy | hqx
          · rcases hy_in_eq p.1 (hqy ▸ hD) with hpz | hpb
            · exact (p.2 (hpz ▸ hz_mem_F)).elim
            · rw [Digraph.SCC.mem_carrier] at hbC
              exact ((congrArg D'.toSCC (Subtype.ext hpb)).trans hbC).le
          · exact (hp (.inl (unique_in_neighbor_of_eq_one hxin hyx (hqx ▸ hD)))).elim
        · rw [hπ_neg hp, hπ_pos hq]
          have hpyx : p.1 = y ∨ p.1 = x := by
            simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_not] using hp
          rcases hpyx with hpy | hpx
          · exact (hq (.inr (unique_out_neighbor_of_eq_one hyout hyx (hpy ▸ hD)))).elim
          · rcases hx_out_eq q.1 (hpx ▸ hD) with hqz | hqa
            · exact (q.2 (hqz ▸ hz_mem_F)).elim
            · rw [Digraph.SCC.mem_carrier] at haC
              exact ((congrArg D'.toSCC (Subtype.ext hqa)).trans haC).symm.le
        · rw [hπ_neg hp, hπ_neg hq]
      have hπ_rtg : ∀ {p q : (Fᶜ : Set V)}, ReflTransGen (D.induce Fᶜ).Adj p q → π p ≤ π q := by
        intro p q hpq; induction hpq with
        | refl => exact le_rfl
        | tail _ h ih => exact ih.trans (hπ_le h)
      intro v hvv
      by_cases hvC : π v = C₁
      · let rk : V → ℕ := fun u ↦ if u = b then 0 else if u = y then 1 else if u = x then 2 else 3
        have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
        have hby_ne : b ≠ y := fun h ↦ hbS (.inl h)
        have hbx_ne : b ≠ x := fun h ↦ hbS (.inr h)
        have hay_ne : a ≠ y := fun h ↦ haS (.inl h)
        have hax_ne : a ≠ x := fun h ↦ haS (.inr h)
        have hmem4 : ∀ {u : (Fᶜ : Set V)}, π u = C₁ →
            u.1 = b ∨ u.1 = y ∨ u.1 = x ∨ u.1 = a := fun {u} huC ↦ by
          by_cases huS : u.1 ∈ S
          · rw [hπ_pos huS] at huC
            rcases hC₁_cov ⟨⟨u.1, huS⟩, huC⟩ with h | h | h
            · exact (u.2 (h ▸ hz_mem_F)).elim
            · exact .inr (.inr (.inr h))
            · exact .inl h
          · have huyx : u.1 = y ∨ u.1 = x := by
              simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                not_not] using huS
            exact huyx.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr (.inl h)))
        have hrk : ∀ {p q : (Fᶜ : Set V)}, (D.induce Fᶜ).Adj p q → π p = C₁ → π q = C₁ →
            rk p.1 < rk q.1 := fun {p q} hpq hpC hqC ↦ by
          have hD : D.Adj p.1 q.1 := (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hpq
          rcases hmem4 hpC with hp | hp | hp | hp <;> rcases hmem4 hqC with hq | hq | hq | hq
          · rw [hp, hq] at hD; exact (hmin.isLoopless _ hD).elim
          · simp [rk, hp, hq, hby_ne.symm]
          · simp [rk, hp, hq, hbx_ne.symm, hy_ne.symm]
          · simp [rk, hp, hq, hab_ne, hay_ne, hax_ne]
          · exact (hbx_ne (unique_out_neighbor_of_eq_one hyout hyx (hp ▸ hq ▸ hD))).elim
          · rw [hp, hq] at hD; exact (hmin.isLoopless _ hD).elim
          · simp [rk, hp, hq, hby_ne.symm, hbx_ne.symm, hy_ne.symm]
          · simp [rk, hp, hq, hby_ne.symm, hab_ne, hay_ne, hax_ne]
          · exact (hx_out_eq b (hp ▸ hq ▸ hD)).elim (fun e ↦ (hzb e.symm).elim)
              (fun e ↦ (hab_ne e.symm).elim)
          · exact (hmin.isOriented.not_adj_symm hyx (hp ▸ hq ▸ hD)).elim
          · rw [hp, hq] at hD; exact (hmin.isLoopless _ hD).elim
          · simp [rk, hp, hq, hbx_ne.symm, hy_ne.symm, hab_ne, hay_ne, hax_ne]
          · exact (hmin.isOriented.not_adj_symm hba (hp ▸ hq ▸ hD)).elim
          · exact (hy_in_eq a (hp ▸ hq ▸ hD)).elim (fun e ↦ (hza e.symm).elim)
              (fun e ↦ (hab_ne e).elim)
          · exact (hmin.isOriented.not_adj_symm hxa (hp ▸ hq ▸ hD)).elim
          · rw [hp, hq] at hD; exact (hmin.isLoopless _ hD).elim
        have hlt_rk : ∀ {p q : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj p q →
            ReflTransGen (D.induce Fᶜ).Adj q v → ReflTransGen (D.induce Fᶜ).Adj v p →
            rk p.1 < rk q.1 := by
          intro p q hpq; induction hpq with
          | @single c h =>
            intro hcv hvp
            exact hrk h
              (le_antisymm ((hπ_le h).trans ((hπ_rtg hcv).trans hvC.le))
                (hvC.symm.le.trans (hπ_rtg hvp)))
              (le_antisymm ((hπ_rtg hcv).trans hvC.le)
                (hvC.symm.le.trans ((hπ_rtg hvp).trans (hπ_le h))))
          | @tail m c hpm hmc ih =>
            intro hcv hvp
            have hmv : ReflTransGen (D.induce Fᶜ).Adj m v := hcv.head hmc
            exact (ih hmv hvp).trans (hrk hmc
              (le_antisymm ((hπ_rtg hmv).trans hvC.le)
                (hvC.symm.le.trans ((hπ_rtg hvp).trans (hπ_rtg hpm.to_reflTransGen))))
              (le_antisymm ((hπ_rtg hcv).trans hvC.le)
                (hvC.symm.le.trans ((hπ_rtg hvp).trans ((hπ_rtg hpm.to_reflTransGen).trans
                  (hπ_le hmc))))))
        exact lt_irrefl _ (hlt_rk hvv .refl .refl)
      · have hmem_S : ∀ {u : (Fᶜ : Set V)}, π u = π v → u.1 ∈ S := fun {u} hu ↦ by
          by_contra huS; rw [hπ_neg huS] at hu; exact hvC hu.symm
        have hlift : ∀ {p q : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj p q →
            ReflTransGen (D.induce Fᶜ).Adj q v → ReflTransGen (D.induce Fᶜ).Adj v p →
            ∀ (hp : p.1 ∈ S) (hq : q.1 ∈ S),
            TransGen (D'.induce F'ᶜ).Adj
              ⟨⟨p.1, hp⟩, fun h ↦ p.2 ⟨_, h, rfl⟩⟩ ⟨⟨q.1, hq⟩, fun h ↦ q.2 ⟨_, h, rfl⟩⟩ := by
          intro p q hpq; induction hpq with
          | @single c h =>
            intro _ _ hp hc
            exact .single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr
              ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp h)))
          | @tail m c hpm hmc ih =>
            intro hcv hvp hp hc
            have hmv : ReflTransGen (D.induce Fᶜ).Adj m v := hcv.head hmc
            have hmEq : π m = π v := le_antisymm (hπ_rtg hmv)
              ((hπ_rtg hvp).trans (hπ_rtg hpm.to_reflTransGen))
            exact (ih hmv hvp hp (hmem_S hmEq)).tail (Digraph.induce_adj.mpr
              (Digraph.induce_adj.mpr ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
        exact hF' _ (hlift hvv .refl .refl (hmem_S rfl) (hmem_S rfl))
    have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
      rw [← hF'_card, ← Set.ncard_image_of_injective F' Subtype.val_injective]
      exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
    exact contra_of_fvs_le_induce_compl_yx hmin hyx hD'_inH harc hfvs_le
  · -- Figure Df3b(b): `z → a → b → z`; `D[V(C₁) ∪ {y, x}] ≅ H3`, so `D ∈ ℋ`.
    have hback : ∀ {u v : C₁.carrier}, H1.Adj (φ1 u) (φ1 v) → D.Adj u.1.1 v.1.1 := fun h ↦
      (Digraph.induce_adj (D := D) (S := S)).mp
        ((Digraph.induce_adj (D := D') (S := C₁.carrier)).mp (φ1.map_rel_iff.mp h))
    let S5 : Finset V := {a, b, z, y, x}
    have hK_eq : Subtype.val '' C₁.carrier ∪ ({y, x} : Set V) = (S5 : Set V) := by
      ext w
      simp only [Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_insert_iff,
        Set.mem_singleton_iff, S5, Finset.coe_insert, Finset.coe_singleton]
      refine ⟨?_, ?_⟩
      · rintro (⟨u, huS, huC, rfl⟩ | hwy | hwx)
        · rcases hC₁_cov ⟨⟨u, huS⟩, huC⟩ with h | h | h
          exacts [.inr (.inr (.inl h)), .inl h, .inr (.inl h)]
        · exact .inr (.inr (.inr (.inl hwy)))
        · exact .inr (.inr (.inr (.inr hwx)))
      · rintro (hw | hw | hw | hw | hw)
        exacts [.inl ⟨a, haS, haC, hw.symm⟩, .inl ⟨b, hbS, hbC, hw.symm⟩,
          .inl ⟨z, hzS, hzC, hw.symm⟩, .inr (.inl hw), .inr (.inr hw)]
    let g5 : Fin 5 → V := fun k ↦ match k with
      | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => z | ⟨3, _⟩ => y | ⟨4, _⟩ => x
    have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
    have hg5_inj : Injective g5 := fin5_fun_inj g5 hab_ne hza.symm (fun h ↦ haS (.inl h))
      (fun h ↦ haS (.inr h)) hzb.symm (fun h ↦ hbS (.inl h)) (fun h ↦ hbS (.inr h))
      (fun h ↦ hzS (.inl h)) (fun h ↦ hzS (.inr h)) hy_ne
    let φ3 : H3.Iso (D.induce (S5 : Set V)) :=
      H3_iso_of_finset hmin.isOriented hg5_inj
        (fun k ↦ by fin_cases k <;> simp [g5, S5])
        (fun w hw ↦ by
          simp only [S5, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw | hw | hw | hw <;> subst hw
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩])
        (hback hab_H) (hback hbz_H) (hback hza_H) hyx hxa hby hxz hzy
        (fun h ↦ (hy_in_eq a h).elim hza.symm hab_ne)
        (fun h ↦ haS (.inr (unique_out_neighbor_of_eq_one hyout hyx h)))
        (fun h ↦ hbS (.inl (unique_in_neighbor_of_eq_one hxin hyx h)))
        (fun h ↦ (hx_out_eq b h).elim hzb.symm hab_ne.symm)
    have hno : ∀ u ∈ ({y, x} : Set V), ∀ v : V,
        v ∉ (Subtype.val '' C₁.carrier ∪ ({y, x} : Set V)) → ¬ D.Adj u v ∧ ¬ D.Adj v u := by
      intro u hu v hv
      rcases hu with huy | hux
      · exact ⟨fun h ↦ hv (.inr (.inr (unique_out_neighbor_of_eq_one hyout hyx (huy ▸ h)))),
          fun h ↦ (hy_in_eq v (huy ▸ h)).elim (fun e ↦ hv (.inl ⟨⟨z, hzS⟩, hzC, e.symm⟩))
            (fun e ↦ hv (.inl ⟨⟨b, hbS⟩, hbC, e.symm⟩))⟩
      · exact ⟨fun h ↦ (hx_out_eq v (hux ▸ h)).elim (fun e ↦ hv (.inl ⟨⟨z, hzS⟩, hzC, e.symm⟩))
            (fun e ↦ hv (.inl ⟨⟨a, haS⟩, haC, e.symm⟩)),
          fun h ↦ hv (.inr (.inl (unique_in_neighbor_of_eq_one hxin hyx (hux ▸ h))))⟩
    exact claimA_not_inClassH hmin (inClassH_of_replace_scc hD'_inH C₁ hno
      (.inr (.inr ⟨(isoInduceOfEq D hK_eq).trans φ3.symm⟩)))

private lemma claimF_case_F3b {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hyx : D.Adj y x)
    (hxin : D.inDegree x = 1) (hxout : D.outDegree x = 2)
    (hyout : D.outDegree y = 1) (hyin : D.inDegree y = 2)
    [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5)
    (hinter1 : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 1) : False := by
  classical
  let S : Set V := ({y, x} : Set V)ᶜ
  let D' := D.induce S
  obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hinter1
  have hz_mem_I : z ∈ D.outNeighborSet x ∩ D.inNeighborSet y := hz_eq.symm ▸ Set.mem_singleton z
  have hxz : D.Adj x z := hz_mem_I.1
  have hzy : D.Adj z y := hz_mem_I.2
  have ha_ncard : (D.outNeighborSet x \ {z}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hxz) (Set.toFinite _),
      Set.ncard_singleton, ← Digraph.outDegree_eq_ncard, hxout]
  obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp ha_ncard
  have ha_mem : a ∈ D.outNeighborSet x \ {z} := ha_eq.symm ▸ Set.mem_singleton a
  have hxa : D.Adj x a := ha_mem.1
  have hza : z ≠ a := Ne.symm ha_mem.2
  have hb_ncard : (D.inNeighborSet y \ {z}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzy) (Set.toFinite _),
      Set.ncard_singleton, ← Digraph.inDegree_eq_ncard, hyin]
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hb_ncard
  have hb_mem : b ∈ D.inNeighborSet y \ {z} := hb_eq.symm ▸ Set.mem_singleton b
  have hby : D.Adj b y := hb_mem.1
  have hzb : z ≠ b := Ne.symm hb_mem.2
  have hab_ne : a ≠ b := fun h ↦ hza.symm (Set.mem_singleton_iff.mp
    (hz_eq ▸ (⟨hxa, h ▸ hby⟩ : a ∈ D.outNeighborSet x ∩ D.inNeighborSet y)))
  have hx_out_eq : ∀ u, D.Adj x u → u = z ∨ u = a := fun u hxu ↦ by
    by_cases huz : u = z
    · exact .inl huz
    · exact .inr (Set.mem_singleton_iff.mp (ha_eq ▸ ⟨hxu, huz⟩))
  have hy_in_eq : ∀ u, D.Adj u y → u = z ∨ u = b := fun u huy ↦ by
    by_cases huz : u = z
    · exact .inl huz
    · exact .inr (Set.mem_singleton_iff.mp (hb_eq ▸ ⟨huy, huz⟩))
  have hzS : z ∈ S := fun h ↦ h.elim (fun h1 ↦ hmin.isLoopless y (h1 ▸ hzy))
    (fun h2 ↦ hmin.isLoopless x (h2 ▸ hxz))
  have haS : a ∈ S := fun h ↦ h.elim (fun h1 ↦ hmin.isOriented.not_adj_symm hyx (h1 ▸ hxa))
    (fun h2 ↦ hmin.isLoopless x (h2 ▸ hxa))
  have hbS : b ∈ S := fun h ↦ h.elim (fun h1 ↦ hmin.isLoopless y (h1 ▸ hby))
    (fun h2 ↦ hmin.isOriented.not_adj_symm hyx (h2 ▸ hby))
  let C₁ : D'.SCC := D'.toSCC ⟨z, hzS⟩
  have hnot_sub : ∀ {w : V} (hwS : w ∈ S) (hwC : (⟨w, hwS⟩ : S) ∉ C₁.carrier)
      (hw_eq : w = a ∨ w = b), False := fun {w} hwS hwC hw_eq ↦ by
    have hne_scc : D'.toSCC ⟨z, hzS⟩ ≠ D'.toSCC ⟨w, hwS⟩ := fun h ↦ hwC h.symm
    obtain ⟨F', hF', hF'_card, hzwF'⟩ :=
      (Hlemma_b hD'_inH).2 {⟨z, hzS⟩, ⟨w, hwS⟩} (card_inter_pair_le_one hne_scc)
    have hfvs_D : D.feedbackVertexNumber ≤ F'.ncard :=
      fvs_le_of_cross_F3b hmin.isOriented hyx hxin hyout hx_out_eq hy_in_eq hF'
        ⟨⟨z, hzS⟩, hzwF' (.inl rfl), rfl⟩
        (hw_eq.elim (fun h ↦ .inl ⟨⟨w, hwS⟩, hzwF' (.inr rfl), h⟩)
          (fun h ↦ .inr ⟨⟨w, hwS⟩, hzwF' (.inr rfl), h⟩))
    rw [hF'_card] at hfvs_D
    exact contra_of_fvs_le_induce_compl_yx hmin hyx hD'_inH harc hfvs_D
  by_cases haC : (⟨a, haS⟩ : S) ∈ C₁.carrier
  · by_cases hbC : (⟨b, hbS⟩ : S) ∈ C₁.carrier
    · have hz_deg_le := totalDegree_induce_pair_le_two hzS (hmin.totalDegree_le z) hxz hzy
      have ha_deg_le := totalDegree_induce_pair_le_three_of_in haS (hmin.totalDegree_le a) hxa
      have hb_deg_le := totalDegree_induce_pair_le_three_of_out hbS (hmin.totalDegree_le b) hby
      rcases hD'_inH.scc_iso C₁ with ⟨⟨φ1⟩⟩ | ⟨⟨φ2⟩⟩ | ⟨⟨φ3⟩⟩
      · exact claimF_case_F3b_H1 hmin hyx hxz hxa hzy hby hza hzb hab_ne hx_out_eq hy_in_eq
          hxin hyout hD'_inH harc haC hbC φ1
      · exact claimF_case_F3b_H2 hmin hyx hza hzb hab_ne hx_out_eq hy_in_eq
          hxin hyout hD'_inH harc haC hbC hz_deg_le ha_deg_le hb_deg_le φ2
      · have h1 : H3.totalDegree (φ3 ⟨⟨z, hzS⟩, rfl⟩) ≤ 2 := by
          rw [φ3.totalDegree_eq]
          exact (D'.totalDegree_induce_le C₁.carrier ⟨⟨z, hzS⟩, rfl⟩).trans hz_deg_le
        have h2 := H3_three_le_totalDegree (φ3 ⟨⟨z, hzS⟩, rfl⟩)
        omega
    · exact hnot_sub hbS hbC (.inr rfl)
  · exact hnot_sub haS haC (.inl rfl)

/-! ### Case F.3.c (`|N^+(x) ∩ N^-(y)| = 2`) -/

private lemma claimF_case_F3c {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hyx : D.Adj y x)
    (hxin : D.inDegree x = 1) (hxout : D.outDegree x = 2)
    (hyout : D.outDegree y = 1) (hyin : D.inDegree y = 2)
    [Fintype (({y, x} : Set V)ᶜ : Set V)]
    (hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)))
    (harc : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5)
    (hinter2 : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 2) : False := by
  classical
  let S : Set V := ({y, x} : Set V)ᶜ
  let D' := D.induce S
  obtain ⟨z, w, hzw, hI_eq⟩ := Set.ncard_eq_two.mp hinter2
  have hI_out : D.outNeighborSet x ∩ D.inNeighborSet y = D.outNeighborSet x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [hinter2, ← Digraph.outDegree_eq_ncard, hxout]) (Set.toFinite _)
  have hI_in : D.outNeighborSet x ∩ D.inNeighborSet y = D.inNeighborSet y :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [hinter2, ← Digraph.inDegree_eq_ncard, hyin]) (Set.toFinite _)
  have hxz : D.Adj x z := (hI_out ▸ hI_eq.symm ▸ Set.mem_insert z {w} : z ∈ D.outNeighborSet x)
  have hxw : D.Adj x w :=
    (hI_out ▸ hI_eq.symm ▸ Set.mem_insert_of_mem z rfl : w ∈ D.outNeighborSet x)
  have hzy : D.Adj z y := (hI_in ▸ hI_eq.symm ▸ Set.mem_insert z {w} : z ∈ D.inNeighborSet y)
  have hwy : D.Adj w y :=
    (hI_in ▸ hI_eq.symm ▸ Set.mem_insert_of_mem z rfl : w ∈ D.inNeighborSet y)
  have hx_out_eq : ∀ u, D.Adj x u → u = z ∨ u = w := fun u h ↦ by
    have hu : u ∈ ({z, w} : Set V) := hI_eq ▸ hI_out.symm ▸ h; exact hu
  have hy_in_eq : ∀ u, D.Adj u y → u = z ∨ u = w := fun u h ↦ by
    have hu : u ∈ ({z, w} : Set V) := hI_eq ▸ hI_in.symm ▸ h; exact hu
  have hzS : z ∈ S := fun h ↦ h.elim (fun h1 ↦ hmin.isLoopless y (h1 ▸ hzy))
    (fun h2 ↦ hmin.isLoopless x (h2 ▸ hxz))
  have hwS : w ∈ S := fun h ↦ h.elim (fun h1 ↦ hmin.isLoopless y (h1 ▸ hwy))
    (fun h2 ↦ hmin.isLoopless x (h2 ▸ hxw))
  let C₁ : D'.SCC := D'.toSCC ⟨z, hzS⟩
  by_cases hwC : (⟨w, hwS⟩ : S) ∈ C₁.carrier
  · have hz_deg_le := totalDegree_induce_pair_le_two hzS (hmin.totalDegree_le z) hxz hzy
    have hw_deg_le := totalDegree_induce_pair_le_two hwS (hmin.totalDegree_le w) hxw hwy
    rcases hD'_inH.scc_iso C₁ with ⟨⟨φ1⟩⟩ | ⟨⟨φ2⟩⟩ | ⟨⟨φ3⟩⟩
    · have hzC : (⟨z, hzS⟩ : S) ∈ C₁.carrier := rfl
      let iz := φ1 ⟨⟨z, hzS⟩, hzC⟩
      let iw := φ1 ⟨⟨w, hwS⟩, hwC⟩
      have hizw : iz ≠ iw := fun h ↦ hzw (congrArg (fun q : C₁.carrier ↦ q.1.1) (φ1.injective h))
      obtain ⟨iu, hiu_z, hiu_w⟩ : ∃ iu : Fin 3, iu ≠ iz ∧ iu ≠ iw :=
        (by decide : ∀ p q : Fin 3, p ≠ q → ∃ r : Fin 3, r ≠ p ∧ r ≠ q) iz iw hizw
      let uC : C₁.carrier := φ1.symm iu
      let u : V := uC.1.1
      have hzu : z ≠ u := fun h ↦ hiu_z (by
        have heq : (⟨⟨z, hzS⟩, hzC⟩ : C₁.carrier) = uC := Subtype.ext (Subtype.ext h)
        simpa [iz, uC] using (congrArg φ1 heq).symm)
      have hwu : w ≠ u := fun h ↦ hiu_w (by
        have heq : (⟨⟨w, hwS⟩, hwC⟩ : C₁.carrier) = uC := Subtype.ext (Subtype.ext h)
        simpa [iw, uC] using (congrArg φ1 heq).symm)
      have hC₁_cov : ∀ q : C₁.carrier, q.1.1 = z ∨ q.1.1 = w ∨ q.1.1 = u := fun q ↦ by
        have : ∀ p r s t : Fin 3, p ≠ r → p ≠ s → r ≠ s → t = p ∨ t = r ∨ t = s := by decide
        rcases this iz iw iu (φ1 q) hizw hiu_z.symm hiu_w.symm with h | h | h
        · exact .inl (congrArg (fun t : C₁.carrier ↦ t.1.1) (φ1.injective h))
        · exact .inr (.inl (congrArg (fun t : C₁.carrier ↦ t.1.1) (φ1.injective h)))
        · exact .inr (.inr (congrArg (fun t : C₁.carrier ↦ t.1.1)
            (φ1.injective (h.trans (φ1.apply_symm_apply iu).symm))))
      have hbuild : ∀ {p q : V}, p ≠ q → p ≠ u → q ≠ u →
          D.Adj x p → D.Adj x q → D.Adj p y → D.Adj q y →
          D.Adj p u → D.Adj u q → D.Adj q p →
          (∀ v, D.Adj x v → v = p ∨ v = q) → (∀ v, D.Adj v y → v = p ∨ v = q) →
          (∀ t : C₁.carrier, t.1.1 = p ∨ t.1.1 = q ∨ t.1.1 = u) →
          ∀ (hpS : p ∈ S) (hqS : q ∈ S),
          (⟨p, hpS⟩ : S) ∈ C₁.carrier → (⟨q, hqS⟩ : S) ∈ C₁.carrier → False := by
        intro p q hpq hpu hqu hxp hxq hpy hqy hpu_a huq_a hqp_a hx_eq hy_eq hcov hpS hqS hpC hqC
        let S5 : Finset V := {p, u, q, y, x}
        have hK_eq : Subtype.val '' C₁.carrier ∪ ({y, x} : Set V) = (S5 : Set V) := by
          ext v
          simp only [Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_insert_iff,
            Set.mem_singleton_iff, S5, Finset.coe_insert, Finset.coe_singleton]
          refine ⟨?_, ?_⟩
          · rintro (⟨t, htS, htC, rfl⟩ | hvy | hvx)
            · rcases hcov ⟨⟨t, htS⟩, htC⟩ with h | h | h
              exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h)]
            · exact .inr (.inr (.inr (.inl hvy)))
            · exact .inr (.inr (.inr (.inr hvx)))
          · rintro (hv | hv | hv | hv | hv)
            exacts [.inl ⟨p, hpS, hpC, hv.symm⟩, .inl ⟨u, uC.1.2, uC.2, hv.symm⟩,
              .inl ⟨q, hqS, hqC, hv.symm⟩, .inr (.inl hv), .inr (.inr hv)]
        let g5 : Fin 5 → V := fun k ↦ match k with
          | ⟨0, _⟩ => p | ⟨1, _⟩ => u | ⟨2, _⟩ => q | ⟨3, _⟩ => y | ⟨4, _⟩ => x
        have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
        have hg5_inj : Injective g5 := fin5_fun_inj g5 hpu hpq (fun h ↦ hpS (.inl h))
          (fun h ↦ hpS (.inr h)) hqu.symm (fun h ↦ uC.1.2 (.inl h)) (fun h ↦ uC.1.2 (.inr h))
          (fun h ↦ hqS (.inl h)) (fun h ↦ hqS (.inr h)) hy_ne
        let φH2 : H2.Iso (D.induce (S5 : Set V)) :=
          H2_iso_of_finset hmin.isOriented hg5_inj
            (fun k ↦ by fin_cases k <;> simp [g5, S5])
            (fun v hv ↦ by
              simp only [S5, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hv | hv | hv | hv | hv <;> subst hv
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩])
            hpu_a huq_a hqp_a hyx hxp hpy hxq hqy
            (fun h ↦ (hy_eq u h).elim hpu.symm hqu.symm)
            (fun h ↦ uC.1.2 (.inr (unique_out_neighbor_of_eq_one hyout hyx h)))
            (fun h ↦ uC.1.2 (.inl (unique_in_neighbor_of_eq_one hxin hyx h)))
            (fun h ↦ (hx_eq u h).elim hpu.symm hqu.symm)
        have hno : ∀ v₁ ∈ ({y, x} : Set V), ∀ v₂ : V,
            v₂ ∉ (Subtype.val '' C₁.carrier ∪ ({y, x} : Set V)) →
            ¬ D.Adj v₁ v₂ ∧ ¬ D.Adj v₂ v₁ := by
          intro v₁ hv₁ v₂ hv₂
          rcases hv₁ with hvy | hvx
          · exact ⟨fun h ↦ hv₂ (.inr (.inr (unique_out_neighbor_of_eq_one hyout hyx (hvy ▸ h)))),
              fun h ↦ (hy_eq v₂ (hvy ▸ h)).elim (fun e ↦ hv₂ (.inl ⟨⟨p, hpS⟩, hpC, e.symm⟩))
                (fun e ↦ hv₂ (.inl ⟨⟨q, hqS⟩, hqC, e.symm⟩))⟩
          · exact ⟨fun h ↦ (hx_eq v₂ (hvx ▸ h)).elim
                (fun e ↦ hv₂ (.inl ⟨⟨p, hpS⟩, hpC, e.symm⟩))
                (fun e ↦ hv₂ (.inl ⟨⟨q, hqS⟩, hqC, e.symm⟩)),
              fun h ↦ hv₂ (.inr (.inl (unique_in_neighbor_of_eq_one hxin hyx (hvx ▸ h))))⟩
        exact claimA_not_inClassH hmin (inClassH_of_replace_scc hD'_inH C₁ hno
          (.inr (.inl ⟨(isoInduceOfEq D hK_eq).trans φH2.symm⟩)))
      have hback : ∀ {a b : C₁.carrier}, H1.Adj (φ1 a) (φ1 b) → D.Adj a.1.1 b.1.1 := fun h ↦
        (Digraph.induce_adj (D := D) (S := S)).mp
          ((Digraph.induce_adj (D := D') (S := C₁.carrier)).mp (φ1.map_rel_iff.mp h))
      have hiu_eq : φ1 uC = iu := φ1.apply_symm_apply iu
      rcases H1_orientation_dichotomy hizw hiu_z.symm hiu_w.symm with
          ⟨hwz_H, hzu_H, huw_H⟩ | ⟨hzw_H, hwu_H, huz_H⟩
      · exact hbuild hzw hzu hwu hxz hxw hzy hwy
          (hback (hiu_eq.symm ▸ hzu_H)) (hback (hiu_eq.symm ▸ huw_H)) (hback hwz_H)
          hx_out_eq hy_in_eq hC₁_cov hzS hwS hzC hwC
      · exact hbuild hzw.symm hwu hzu hxw hxz hwy hzy
          (hback (hiu_eq.symm ▸ hwu_H)) (hback (hiu_eq.symm ▸ huz_H)) (hback hzw_H)
          (fun v hv ↦ (hx_out_eq v hv).symm) (fun v hv ↦ (hy_in_eq v hv).symm)
          (fun t ↦ by
            rcases hC₁_cov t with h | h | h
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h))
          hwS hzS hwC hzC
    · have h_eq1 : ∀ (v : C₁.carrier), D'.totalDegree v.1 ≤ 2 → φ2 v = 1 := fun v hdeg ↦ by
        refine (H2_totalDegree_eq_two_iff _).mp ?_
        have ho := H2_outDegree_pos (φ2 v); have hi := H2_inDegree_pos (φ2 v)
        have hle : H2.totalDegree (φ2 v) ≤ 2 := by
          rw [φ2.totalDegree_eq]; exact (D'.totalDegree_induce_le C₁.carrier v).trans hdeg
        rw [Digraph.totalDegree_def] at *; omega
      exact hzw (congrArg (fun q : C₁.carrier ↦ q.1.1)
        (φ2.injective ((h_eq1 ⟨⟨z, hzS⟩, rfl⟩ hz_deg_le).trans
          (h_eq1 ⟨⟨w, hwS⟩, hwC⟩ hw_deg_le).symm)))
    · have h1 : H3.totalDegree (φ3 ⟨⟨z, hzS⟩, rfl⟩) ≤ 2 := by
        rw [φ3.totalDegree_eq]
        exact (D'.totalDegree_induce_le C₁.carrier ⟨⟨z, hzS⟩, rfl⟩).trans hz_deg_le
      have h2 := H3_three_le_totalDegree (φ3 ⟨⟨z, hzS⟩, rfl⟩)
      omega
  · have hne_scc : D'.toSCC ⟨z, hzS⟩ ≠ D'.toSCC ⟨w, hwS⟩ := fun h ↦ hwC h.symm
    obtain ⟨F', hF', hF'_card, hzwF'⟩ :=
      (Hlemma_b hD'_inH).2 {⟨z, hzS⟩, ⟨w, hwS⟩} (card_inter_pair_le_one hne_scc)
    have hF : D.IsFeedbackVertexSet (Subtype.val '' F') :=
      isFeedbackVertexSet_of_inNeighbors_y_subset
        (fun a hax ↦ unique_in_neighbor_of_eq_one hxin hyx hax) hF'
        (fun a hay ↦ (hy_in_eq a hay).elim
          (fun h ↦ ⟨⟨z, hzS⟩, hzwF' (.inl rfl), h.symm⟩)
          (fun h ↦ ⟨⟨w, hwS⟩, hzwF' (.inr rfl), h.symm⟩))
    have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
      rw [← hF'_card, ← Set.ncard_image_of_injective F' Subtype.val_injective]
      exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
    exact contra_of_fvs_le_induce_compl_yx hmin hyx hD'_inH harc hfvs_le

/-! ### Main Reduction and Proof of Claim F -/

private lemma claimF_not_inDegree_lt_two {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x : V} (hx_lt : D.inDegree x < 2) : False := by
  classical
  have hx_in_ge := claimD_one_le_inDegree hmin x
  have hxin : D.inDegree x = 1 := by omega
  have hx_deg_ge := claimE_three_le_totalDegree hmin x
  have hx_deg_le := hmin.totalDegree_le x
  obtain ⟨y, hyx⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < D.inDegree x)
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  have hy_deg_ge := claimE_three_le_totalDegree hmin y
  have hy_deg_le := hmin.totalDegree_le y
  let S : Finset V := {y, x}
  let PS : Set V := (S : Set V)
  let D' := D.induce PSᶜ
  have hS_set : PS = {y, x} := by simp [PS, S]
  have hD'_iso : D'.Iso (D.induce (({y, x} : Set V)ᶜ : Set V)) :=
    isoInduceOfEq D (by rw [hS_set])
  have h_arc_S : (D.induce PS).arcCount = 1 := by
    rw [Digraph.arcCount_eq_card_filter]
    have huniq : (Finset.univ.filter fun p : PS × PS ↦ (D.induce PS).Adj p.1 p.2) =
        {(⟨y, by simp [PS, S]⟩, ⟨x, by simp [PS, S]⟩)} := by
      ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj,
        Finset.mem_singleton, Prod.mk.injEq, Subtype.mk.injEq]
      simp only [PS, S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine ⟨fun hab ↦ ?_, fun ⟨ha', hb'⟩ ↦ ha'.symm ▸ hb'.symm ▸ hyx⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hmin.isLoopless _ hab).elim
      · exact ⟨rfl, rfl⟩
      · exact (hmin.isOriented.not_adj_symm hyx hab).elim
      · exact (hmin.isLoopless _ hab).elim
    rw [huniq, Finset.card_singleton]
  have hsum_deg_S : ∑ v : PS, (D.induce PS).totalDegree v = 2 := by
    rw [(D.induce PS).sum_totalDegree_eq_two_mul_arcCount, h_arc_S]
  have hsum_deg_D : ∑ v : PS, D.totalDegree v.1 = D.totalDegree y + D.totalDegree x := by
    have hcoe : ∑ v : PS, D.totalDegree v.1 = ∑ v ∈ S, D.totalDegree v :=
      Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcoe, show S = {y, x} from rfl, Finset.sum_pair hy_ne]
  have hbd_eq : D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S + 2 =
      D.totalDegree y + D.totalDegree x := by
    rw [← sum_totalDegree_sub_induce_eq_arcCountBetween D S]
    have hsplit : (∑ v : PS, (D.totalDegree v.1 - (D.induce PS).totalDegree v)) +
        ∑ v : PS, (D.induce PS).totalDegree v = ∑ v : PS, D.totalDegree v.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (D.totalDegree_induce_le PS v)
    dsimp only [PS] at hsplit hsum_deg_S hsum_deg_D; omega
  have harc_split := arcCount_eq_induce_add_boundary D S
  have hcard_D' : Fintype.card (PSᶜ : Set V) + 2 = Fintype.card V := by
    have := card_compl_pair hy_ne
    have heq : (PSᶜ : Set V) = (({y, x} : Set V)ᶜ : Set V) := by rw [hS_set]
    simpa [heq] using this
  have hD'_lt : Fintype.card (PSᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber + 1 := by
    simpa [D', hD'_iso.feedbackVertexNumber_eq] using fvs_insert_of_in_degree_one hxin hyx
  have h3h := three_mul_hCount_induce_compl_le_arcCountBetween hmin S
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  -- Cases `h(D') = 0`, F.1 (`d(x) + d(y) = 8`), and F.2 (`d(x) + d(y) = 7`) fail immediately.
  have hx_deg3 : D.totalDegree x = 3 := by dsimp only [D', PS] at *; omega
  have hy_deg3 : D.totalDegree y = 3 := by dsimp only [D', PS] at *; omega
  have hh1 : hCount D' = 1 := by dsimp only [D', PS] at *; omega
  have hconn : D'.toSimpleGraphInclusive.Connected := by
    have : Fintype D'.WCC := Fintype.ofFinite _
    have hW1_ex : ∃ W₁ : D'.WCC, InClassH (D'.induce W₁.carrier) := by
      by_contra hno; push Not at hno
      have h0 : hCount D' = 0 := by
        rw [hCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro W _; exact hno W
      omega
    obtain ⟨W₁, hW₁⟩ := hW1_ex
    obtain ⟨a₀, _⟩ := W₁.carrier_nonempty
    have : Nonempty ((S : Set V)ᶜ : Set V) := ⟨a₀⟩
    refine ⟨fun a b ↦ ?_⟩
    rw [← Digraph.toWCC_eq_iff_reachable]
    by_contra hne_ab
    have hW2_ex : ∃ W₂ : D'.WCC, W₂ ≠ W₁ := by
      by_cases h1 : D'.toWCC a = W₁
      · exact ⟨D'.toWCC b, fun h ↦ hne_ab (h1.trans h.symm)⟩
      · exact ⟨D'.toWCC a, h1⟩
    obtain ⟨W₂, hW2_ne⟩ := hW2_ex
    let T₁ : Finset V := W₁.finset.image Subtype.val
    let T₂ : Finset V := W₂.finset.image Subtype.val
    have hT₁_set : (T₁ : Set V) = Subtype.val '' W₁.carrier := by
      ext v; simp [T₁, Digraph.WCC.coe_finset]
    have hT₁_inH : InClassH (D.induce (T₁ : Set V)) :=
      hW₁.iso ((isoInduceSubtypeImage D _ W₁.carrier).trans (isoInduceOfEq D hT₁_set.symm))
    have h3 := claimC_three_le_boundary_arcs hmin hT₁_inH
    have hT₂_ne : T₂.Nonempty := by
      obtain ⟨w, hw⟩ := W₂.finset_nonempty; exact ⟨w.1, Finset.mem_image_of_mem _ hw⟩
    have hT₂_nu : T₂ ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨w, _, hwy⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ y)
      exact w.2 (hwy ▸ hS_set ▸ Or.inl rfl)
    have h2 := claimA_two_le_boundary_arcs hmin hT₂_ne hT₂_nu
    have hsum_le := Finset.card_le_card (Finset.union_subset
      (boundaryFinset_subset_compl_wcc W₁) (boundaryFinset_subset_compl_wcc W₂))
    rw [Finset.card_union_of_disjoint (boundaryFinset_disjoint_compl_wcc hW2_ne.symm),
      boundaryFinset_card, boundaryFinset_card, boundaryFinset_card] at hsum_le
    dsimp only [T₁, T₂] at h3 h2; omega
  have hD'_inH : InClassH (D.induce (({y, x} : Set V)ᶜ : Set V)) :=
    ((hCount_eq_one_iff_of_connected hconn).mp hh1).iso hD'_iso
  have harc5 : D.arcCount = (D.induce (({y, x} : Set V)ᶜ : Set V)).arcCount + 5 := by
    rw [hD'_iso.arcCount_eq]; dsimp only [D', PS] at *; omega
  have hxout : D.outDegree x = 2 := by rw [Digraph.totalDegree_def] at hx_deg3; omega
  have hy_out_ge := claimD_one_le_outDegree hmin y
  have hy_in_ge := claimD_one_le_inDegree hmin y
  have hy_tot := D.totalDegree_def y
  by_cases hyin1 : D.inDegree y = 1
  · exact claimF_case_F4 hmin hyx hxin hyin1 hD'_inH harc5
  · have hyout : D.outDegree y = 1 := by omega
    have hyin2 : D.inDegree y = 2 := by omega
    have hinter_le : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard ≤ 2 := by
      refine (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans ?_
      rw [← Digraph.outDegree_eq_ncard, hxout]
    rcases (by omega : (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 0 ∨
        (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 1 ∨
        (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = 2) with h0 | h1 | h2
    · have hdisj : ∀ v : V, ¬ (D.Adj x v ∧ D.Adj v y) := fun v hv ↦ by
        have hempty := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        exact Set.notMem_empty v (hempty ▸ hv)
      exact claimF_case_F3a hmin hyx hxin hxout hyout hyin2 hdisj
    · exact claimF_case_F3b hmin hyx hxin hxout hyout hyin2 hD'_inH harc5 h1
    · exact claimF_case_F3c hmin hyx hxin hxout hyout hyin2 hD'_inH harc5 h2

/-- **Claim F**: every minimal counterexample `D` to Theorem `main4` is 2-regular
(`d^+(v) = d^-(v) = 2` for every vertex `v`). -/
theorem claimF_two_regular {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) : D.IsRegularOfDegree 2 := by
  rw [Digraph.isRegularOfDegree_iff]
  intro x
  have hle := hmin.totalDegree_le x
  rw [Digraph.totalDegree_def] at hle
  by_contra hne
  have hlt : D.outDegree x < 2 ∨ D.inDegree x < 2 := by omega
  rcases hlt with hout | hin
  · exact claimF_not_inDegree_lt_two hmin.reverse (by simpa [Digraph.inDegree_reverse] using hout)
  · exact claimF_not_inDegree_lt_two hmin hin

end ClaimF

end Papers.arxiv_2512_01676
