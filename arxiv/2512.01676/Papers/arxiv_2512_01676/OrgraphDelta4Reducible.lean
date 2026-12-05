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
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts
public import Papers.arxiv_2512_01676.OrgraphDelta4Regular

import PaperLib.Combinatorics.Digraph.Tournament
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reducible Pairs and Claim G for 2-Regular Minimal Counterexamples

This module defines `IsReduciblePair`, proves general reducibility criteria
(`isReduciblePair_of_rank_split`, `isReduciblePair_of_in_rank`, `isReduciblePair_of_out_rank`),
FVS and vertex-peeling bounds (`IsReduciblePair.fvs_le`, `IsReduciblePair.erase_mem`),
boundary counting identities for 2-regular digraphs, and Claim G parts (a)–(d) of
`arXiv:2512.01676v1`.

## Main declarations

- `IsReduciblePair`, `isReduciblePair_def`, `isReduciblePair_iff`, `isReduciblePair_reverse_iff`.
- `isReduciblePair_of_rank_split`, `isReduciblePair_of_in_rank`, `isReduciblePair_of_out_rank`,
  `IsReduciblePair.fvs_le`, `IsReduciblePair.erase_mem`.
- `two_regular_arcCountBetween_eq_sum`, `two_regular_two_mul_arcCount_induce_add_boundary`,
  `two_regular_arcCountBetween_even`, `two_regular_arcCount_compl`,
  `two_regular_four_mul_hCount_le_arcCountBetween`.
- `claimG_a`, `claimG_b`, `claimG_c`, `claimG_d`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  definition of reducible pairs and Claim G (parts (a)–(d), lines 996–1128).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

/-! ### Section 1: Reducible Pairs and Rank-Split Criteria -/

section ReduciblePairs

/-- A pair `(X, Y)` of vertex sets in `D` is reducible if `X` and `Y` are disjoint and for every
feedback vertex set `F'` of `D - (X ∪ Y)`, the union `F' ∪ X` is a feedback vertex set of `D`. -/
def IsReduciblePair {V : Type u} (D : Digraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧
    ∀ F' : Set ((X ∪ Y)ᶜ : Set V),
      (D.induce (X ∪ Y)ᶜ).IsFeedbackVertexSet F' →
      D.IsFeedbackVertexSet (Subtype.val '' F' ∪ X)

/-- Definitional unfolding of `IsReduciblePair`. -/
lemma isReduciblePair_def {V : Type u} (D : Digraph V) (X Y : Set V) :
    IsReduciblePair D X Y =
      (Disjoint X Y ∧
        ∀ F' : Set ((X ∪ Y)ᶜ : Set V),
          (D.induce (X ∪ Y)ᶜ).IsFeedbackVertexSet F' →
          D.IsFeedbackVertexSet (Subtype.val '' F' ∪ X)) := by rfl

/-- Characterization of `IsReduciblePair`. -/
@[grind =] theorem isReduciblePair_iff {V : Type u} (D : Digraph V) (X Y : Set V) :
    IsReduciblePair D X Y ↔
      Disjoint X Y ∧
        ∀ F' : Set ((X ∪ Y)ᶜ : Set V),
          (D.induce (X ∪ Y)ᶜ).IsFeedbackVertexSet F' →
          D.IsFeedbackVertexSet (Subtype.val '' F' ∪ X) := by rfl

/-- Reversing all arcs preserves and reflects `IsReduciblePair`. -/
@[simp] theorem isReduciblePair_reverse_iff {V : Type u} (D : Digraph V) (X Y : Set V) :
    IsReduciblePair D.reverse X Y ↔ IsReduciblePair D X Y := by
  simp only [isReduciblePair_def, ← Digraph.reverse_induce, Digraph.isFeedbackVertexSet_reverse_iff]

/-- If `X` and `Y = Y₁ ∪ Y₂` are disjoint, every in-neighbor of `y ∈ Y₁` lies in `X` or an
earlier vertex of `Y₁` under `r₁`, and every out-neighbor of `y ∈ Y₂` lies in `X` or an earlier
vertex of `Y₂` under `r₂`, then `(X, Y)` is a reducible pair in `D`. -/
theorem isReduciblePair_of_rank_split {V : Type u} {D : Digraph V} {X Y Y₁ Y₂ : Set V}
    (hdisj : Disjoint X Y) (hY : Y = Y₁ ∪ Y₂) (r₁ : Y₁ → ℕ) (r₂ : Y₂ → ℕ)
    (hr₁ : ∀ (y : Y₁) (u : V), D.Adj u y.1 → u ∈ X ∨ ∃ hu : u ∈ Y₁, r₁ ⟨u, hu⟩ < r₁ y)
    (hr₂ : ∀ (y : Y₂) (w : V), D.Adj y.1 w → w ∈ X ∨ ∃ hw : w ∈ Y₂, r₂ ⟨w, hw⟩ < r₂ y) :
    IsReduciblePair D X Y := by
  refine ⟨hdisj, fun F' hF' ↦ ?_⟩
  let F : Set V := Subtype.val '' F' ∪ X
  rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
  have hback₁ : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b →
      ∀ (hb : b.1 ∈ Y₁), ∃ ha : a.1 ∈ Y₁, r₁ ⟨a.1, ha⟩ < r₁ ⟨b.1, hb⟩ := by
    intro a b hab; induction hab with
    | @single y h =>
      intro hy
      rcases hr₁ ⟨y.1, hy⟩ a.1 (Digraph.induce_adj.mp h) with haX | ⟨ha, hlt⟩
      · exact (a.2 (.inr haX)).elim
      · exact ⟨ha, hlt⟩
    | @tail m y _ hmy ih =>
      intro hy
      rcases hr₁ ⟨y.1, hy⟩ m.1 (Digraph.induce_adj.mp hmy) with hmX | ⟨hm, hltmy⟩
      · exact (m.2 (.inr hmX)).elim
      · obtain ⟨ha, hltam⟩ := ih hm
        exact ⟨ha, hltam.trans hltmy⟩
  have hfwd₂ : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b →
      ∀ (ha : a.1 ∈ Y₂), ∃ hb : b.1 ∈ Y₂, r₂ ⟨b.1, hb⟩ < r₂ ⟨a.1, ha⟩ := by
    intro a b hab; induction hab with
    | @single y h =>
      intro ha
      rcases hr₂ ⟨a.1, ha⟩ y.1 (Digraph.induce_adj.mp h) with hyX | ⟨hy, hlt⟩
      · exact (y.2 (.inr hyX)).elim
      · exact ⟨hy, hlt⟩
    | @tail m y _ hmy ih =>
      intro ha
      obtain ⟨hm, hltma⟩ := ih ha
      rcases hr₂ ⟨m.1, hm⟩ y.1 (Digraph.induce_adj.mp hmy) with hyX | ⟨hy, hltym⟩
      · exact (y.2 (.inr hyX)).elim
      · exact ⟨hy, hltym.trans hltma⟩
  have hnot_Y : ∀ {w : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj w w → w.1 ∉ Y := by
    intro w hww hwY
    have hw12 : w.1 ∈ Y₁ ∨ w.1 ∈ Y₂ := by change w.1 ∈ Y₁ ∪ Y₂; rwa [← hY]
    rcases hw12 with hw₁ | hw₂
    · obtain ⟨_, hlt⟩ := hback₁ hww hw₁
      exact lt_irrefl _ hlt
    · obtain ⟨_, hlt⟩ := hfwd₂ hww hw₂
      exact lt_irrefl _ hlt
  have hmem_compl : ∀ {w : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj w w →
      w.1 ∈ (X ∪ Y)ᶜ := fun {w} hww hmem ↦
    hmem.elim (fun hX ↦ w.2 (.inr hX)) (hnot_Y hww)
  intro v hvv
  have hlift : ∀ {a b : (Fᶜ : Set V)}, TransGen (D.induce Fᶜ).Adj a b →
      ReflTransGen (D.induce Fᶜ).Adj b v → ReflTransGen (D.induce Fᶜ).Adj v a →
      ∀ (ha : a.1 ∈ (X ∪ Y)ᶜ) (hb : b.1 ∈ (X ∪ Y)ᶜ),
      TransGen ((D.induce (X ∪ Y)ᶜ).induce F'ᶜ).Adj
        ⟨⟨a.1, ha⟩, fun h ↦ a.2 (.inl ⟨_, h, rfl⟩)⟩
        ⟨⟨b.1, hb⟩, fun h ↦ b.2 (.inl ⟨_, h, rfl⟩)⟩ := by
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
      exact (ih hmv hva ha (hmem_compl hmm)).tail
        (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr
          ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
  exact hF' _ (hlift hvv .refl .refl (hmem_compl hvv) (hmem_compl hvv))

/-- Sufficient condition for a reducible pair via an in-neighbor ranking on `Y`. -/
theorem isReduciblePair_of_in_rank {V : Type u} {D : Digraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) (r : V → ℕ)
    (hr : ∀ y ∈ Y, ∀ u : V, D.Adj u y → u ∈ X ∨ (u ∈ Y ∧ r u < r y)) :
    IsReduciblePair D X Y :=
  isReduciblePair_of_rank_split hdisj (Set.union_empty Y).symm
    (fun y ↦ r y.1) (fun y ↦ (Set.notMem_empty y.1 y.2).elim)
    (fun y u huy ↦ (hr y.1 y.2 u huy).imp id fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt⟩)
    (fun y _ _ ↦ (Set.notMem_empty y.1 y.2).elim)

/-- Sufficient condition for a reducible pair via an out-neighbor ranking on `Y`. -/
theorem isReduciblePair_of_out_rank {V : Type u} {D : Digraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) (r : V → ℕ)
    (hr : ∀ y ∈ Y, ∀ w : V, D.Adj y w → w ∈ X ∨ (w ∈ Y ∧ r w < r y)) :
    IsReduciblePair D X Y :=
  (isReduciblePair_reverse_iff D X Y).mp
    (isReduciblePair_of_in_rank (D := D.reverse) hdisj r hr)

/-- Deleting `(X, Y)` from a reducible pair reduces `fvs(D)` by at most `|X|`. -/
theorem IsReduciblePair.fvs_le {V : Type u} [Finite V] {D : Digraph V} {X Y : Set V}
    (h : IsReduciblePair D X Y) :
    D.feedbackVertexNumber ≤ (D.induce (X ∪ Y)ᶜ).feedbackVertexNumber + X.ncard := by
  obtain ⟨F', hF', hF'_card⟩ := (D.induce (X ∪ Y)ᶜ).exists_isFeedbackVertexSet_ncard_eq
  refine (Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet (h.2 F' hF')).trans ?_
  refine (Set.ncard_union_le _ _).trans_eq ?_
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hF'_card]

/-- Erasing a vertex from `Y` in a reducible pair `(X, Y)` yields another reducible pair. -/
theorem IsReduciblePair.erase_mem {V : Type u} {D : Digraph V} {X Y : Set V}
    (h : IsReduciblePair D X Y) {y : V} (hy : y ∈ Y) :
    IsReduciblePair D X (Y \ {y}) := by
  classical
  refine ⟨h.1.mono_right Set.sdiff_subset, fun F' hF' ↦ ?_⟩
  let y₀ : ((X ∪ (Y \ {y}))ᶜ : Set V) :=
    ⟨y, fun hm ↦ hm.elim (Set.disjoint_right.mp h.1 hy) (fun h' ↦ h'.2 rfl)⟩
  let G : Set ((X ∪ (Y \ {y}))ᶜ : Set V) := if y₀ ∈ F' then F' \ {y₀} else F'
  have hG_sub : G ⊆ F' := by
    dsimp only [G]; split_ifs
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
  let F'' : Set ((X ∪ Y)ᶜ : Set V) := {z | z.1 ∈ Subtype.val '' G}
  have hF'' : (D.induce (X ∪ Y)ᶜ).IsFeedbackVertexSet F'' := by
    rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
    let φ : ((D.induce (X ∪ Y)ᶜ).induce F''ᶜ).Hom
        ((D.induce (X ∪ Y \ {y})ᶜ).induce F'ᶜ) :=
      { toFun := fun v ↦
          let v' : ((X ∪ (Y \ {y}))ᶜ : Set V) :=
            ⟨v.1.1, fun hm ↦ v.1.2 (hm.imp id fun hY ↦ hY.1)⟩
          ⟨v', fun hmem ↦ by
            by_cases hvy : v' = y₀
            · exact v.1.2 (.inr ((congrArg Subtype.val hvy).symm ▸ hy))
            · apply v.2
              refine ⟨v', ?_, rfl⟩
              dsimp only [G]
              split_ifs
              · exact ⟨hmem, hvy⟩
              · exact hmem⟩
        map_rel' := fun hadj ↦ by
          rw [Digraph.induce_adj, Digraph.induce_adj] at hadj ⊢
          exact hadj }
    exact Digraph.Hom.isAcyclic_of_codomain φ hF'
  have hsub : Subtype.val '' F'' ∪ X ⊆ Subtype.val '' F' ∪ X := by
    rintro z (⟨w, hw, rfl⟩ | hzX)
    · obtain ⟨u, hu, huw⟩ := hw
      exact .inl ⟨u, hG_sub hu, huw⟩
    · exact .inr hzX
  exact (h.2 F'' hF'').subset hsub

end ReduciblePairs

/-! ### Section 2: Boundary Identities for 2-Regular Digraphs -/

section TwoRegularBoundary

private lemma card_coe_finset {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma two_regular_totalDegree_eq_four {V : Type u} [Fintype V] {D : Digraph V}
    (hreg : D.IsRegularOfDegree 2) (x : V) : D.totalDegree x = 4 := by
  rw [Digraph.totalDegree_def, hreg.outDegree_eq x, hreg.inDegree_eq x]

private lemma two_regular_maxTotalDegree_le_four {V : Type u} [Fintype V] {D : Digraph V}
    (hreg : D.IsRegularOfDegree 2) : D.maxTotalDegree ≤ 4 :=
  Digraph.maxTotalDegree_le_iff.mpr fun x ↦ (two_regular_totalDegree_eq_four hreg x).le

/-- In a 2-regular digraph `D`, the boundary arc count between `S` and `Sᶜ` equals the sum of
degree deficits `4 - d_{D[S]}(v)` over `v ∈ S`. -/
theorem two_regular_arcCountBetween_eq_sum {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularOfDegree 2) (S : Finset V) :
    ∑ v : (S : Set V), (4 - (D.induce (S : Set V)).totalDegree v) =
      D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  rw [← sum_totalDegree_sub_induce_eq_arcCountBetween D S]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [two_regular_totalDegree_eq_four hreg v.1]

/-- In a 2-regular digraph `D`, `2 * |A(D[S])| + q = 4 * |S|`, where `q` is the number of arcs
between `S` and `Sᶜ`. -/
theorem two_regular_two_mul_arcCount_induce_add_boundary {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularOfDegree 2) (S : Finset V) :
    2 * (D.induce (S : Set V)).arcCount +
        (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) = 4 * S.card := by
  rw [← two_regular_arcCountBetween_eq_sum hreg S,
    ← (D.induce (S : Set V)).sum_totalDegree_eq_two_mul_arcCount, ← Finset.sum_add_distrib]
  calc
    ∑ v : (S : Set V),
        ((D.induce (S : Set V)).totalDegree v + (4 - (D.induce (S : Set V)).totalDegree v)) =
        ∑ _v : (S : Set V), 4 := Finset.sum_congr rfl fun v _ ↦
      Nat.add_sub_cancel' ((D.totalDegree_induce_le (S : Set V) v).trans
        (two_regular_totalDegree_eq_four hreg v.1).le)
    _ = 4 * Fintype.card (S : Set V) := by simp [mul_comm]
    _ = 4 * S.card := by rw [card_coe_finset]

/-- In a 2-regular digraph `D`, the boundary arc count `q` between `S` and `Sᶜ` is even. -/
theorem two_regular_arcCountBetween_even {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularOfDegree 2) (S : Finset V) :
    Even (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) := by
  have h := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  refine ⟨2 * S.card - (D.induce (S : Set V)).arcCount, ?_⟩
  omega

/-- In a 2-regular digraph `D`, `|A(D)| = |A(D - S)| + 2 * |S| + q / 2`. -/
theorem two_regular_arcCount_compl {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularOfDegree 2) (S : Finset V) :
    D.arcCount = (D.induce (S : Set V)ᶜ).arcCount + 2 * S.card +
      (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) / 2 := by
  have hsplit := arcCount_eq_induce_add_boundary D S
  have hsum := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  omega

/-- In a 2-regular digraph `D`, every `InClassH` component of `D - S` uses at least `4` boundary
arcs to `S`, so `4 * h(D - S) ≤ q`. -/
theorem two_regular_four_mul_hCount_le_arcCountBetween {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hreg : D.IsRegularOfDegree 2) (S : Finset V) :
    4 * hCount (D.induce (S : Set V)ᶜ) ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  let D' := D.induce (S : Set V)ᶜ
  have : Fintype D'.WCC := Fintype.ofFinite _
  let HW : Finset D'.WCC := Finset.univ.filter fun W : D'.WCC ↦ InClassH (D'.induce W.carrier)
  have hW_deg : ∀ (W : D'.WCC) (w : W.carrier),
      (D'.induce W.carrier).totalDegree w = D'.totalDegree w.1 := by
    intro W w
    have hout : (D'.induce W.carrier).outDegree w = D'.outDegree w.1 := by
      rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext u
      refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ Digraph.induce_adj.mp hv, fun hwu ↦
        ⟨⟨u, Digraph.WCC.mem_carrier_of_adj_left w.2 hwu⟩, Digraph.induce_adj.mpr hwu, rfl⟩⟩
    have hin : (D'.induce W.carrier).inDegree w = D'.inDegree w.1 := by
      rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext u
      refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ Digraph.induce_adj.mp hv, fun huw ↦
        ⟨⟨u, Digraph.WCC.mem_carrier_of_adj_right w.2 huw⟩, Digraph.induce_adj.mpr huw, rfl⟩⟩
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def, hout, hin]
  have hW_sum : ∀ W ∈ HW, 4 ≤ ∑ w ∈ W.finset, (4 - D'.totalDegree w) := by
    intro W hW
    have hWH : InClassH (D'.induce W.carrier) := (Finset.mem_filter.mp hW).2
    have hdegW : (D'.induce W.carrier).maxTotalDegree ≤ 4 :=
      ((Digraph.maxTotalDegree_induce_le D' W.carrier).trans
        (Digraph.maxTotalDegree_induce_le D _)).trans (two_regular_maxTotalDegree_le_four hreg)
    have h4 := hWH.four_le_sum_four_sub_totalDegree hdegW
    have hcoe : ∑ w : W.carrier, (4 - (D'.induce W.carrier).totalDegree w) =
        ∑ w ∈ W.finset, (4 - D'.totalDegree w) := by
      refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Digraph.WCC.mem_finset.mpr w.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, Digraph.WCC.mem_finset.mp hu⟩, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by rw [hW_deg W w])
    exact h4.trans_eq hcoe
  have hbi : 4 * HW.card ≤ ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) := by
    calc
      4 * HW.card = ∑ _W ∈ HW, 4 := by simp [mul_comm]
      _ ≤ ∑ W ∈ HW, ∑ w ∈ W.finset, (4 - D'.totalDegree w) := Finset.sum_le_sum hW_sum
      _ = ∑ w ∈ HW.biUnion Digraph.WCC.finset, (4 - D'.totalDegree w) :=
        (Finset.sum_biUnion fun W₁ _ W₂ _ hne ↦ Digraph.WCC.disjoint_finset_of_ne hne).symm
      _ ≤ ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  let φ : D'.Iso (D.induce ((Sᶜ : Finset V) : Set V)) :=
    isoInduceOfEq D (Finset.coe_compl S).symm
  have hsum_compl : ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) =
      ∑ w : ((Sᶜ : Finset V) : Set V),
        (4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree w) := by
    rw [← φ.toEquiv.sum_comp (fun w ↦ 4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change 4 - D'.totalDegree w = 4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree (φ w)
    rw [φ.totalDegree_eq w]
  have hbd := two_regular_arcCountBetween_eq_sum hreg Sᶜ
  rw [compl_compl] at hbd
  rw [hCount_eq_card_filter, show 4 * (Finset.univ.filter
      fun W : D'.WCC ↦ InClassH (D'.induce W.carrier)).card = 4 * HW.card from rfl]
  omega

end TwoRegularBoundary

/-! ### Section 3: Claim G -/

section ClaimG

private lemma card_compl_add_card {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card ((S : Set V)ᶜ : Set V) + S.card = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

private lemma strong_four_tournament_cycle {W : Type u} [Fintype W] {T : Digraph W}
    (hcard : Fintype.card W = 4) (hT : T.IsTournament)
    (hdeg : ∀ v : W, 1 ≤ T.outDegree v ∧ T.outDegree v ≤ 2 ∧
      1 ≤ T.inDegree v ∧ T.inDegree v ≤ 2) :
    ∃ v₁ v₂ v₃ v₄ : W,
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
      T.Adj v₁ v₂ ∧ T.Adj v₂ v₃ ∧ T.Adj v₃ v₄ ∧ T.Adj v₄ v₁ ∧
      T.Adj v₁ v₃ ∧ T.Adj v₂ v₄ := by
  classical
  have hex_out2 : ∃ a : W, T.outDegree a = 2 := by
    by_contra hno; push Not at hno
    have hle1 : ∀ v : W, T.outDegree v ≤ 1 := fun v ↦ by have := (hdeg v).2.1; have := hno v; omega
    have hsum : T.arcCount ≤ 4 := by
      rw [← T.sum_outDegree_eq_arcCount]
      exact (Finset.sum_le_sum fun v _ ↦ hle1 v).trans (by simp [hcard])
    have harc := hT.arcCount_eq_choose_two
    rw [hcard] at harc
    have h42 : (4).choose 2 = 6 := by decide
    omega
  obtain ⟨a, ha_out⟩ := hex_out2
  have ha_sum := hT.outDegree_add_inDegree a
  rw [hcard] at ha_sum
  have ha_in : T.inDegree a = 1 := by omega
  obtain ⟨b, hba⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < T.inDegree a)
  have hba_ne : b ≠ a := hT.isLoopless.ne_of_adj hba
  have ha_out_nc : (T.outNeighborSet a).ncard = 2 := by rwa [← Digraph.outDegree_eq_ncard]
  obtain ⟨c, d, hcd, ha_eq⟩ := Set.ncard_eq_two.mp ha_out_nc
  have hac : T.Adj a c := by change c ∈ T.outNeighborSet a; rw [ha_eq]; exact Set.mem_insert c {d}
  have had : T.Adj a d := by
    change d ∈ T.outNeighborSet a; rw [ha_eq]; exact Set.mem_insert_of_mem c rfl
  have hac_ne : a ≠ c := hT.isLoopless.ne_of_adj hac
  have had_ne : a ≠ d := hT.isLoopless.ne_of_adj had
  have hbc_ne : b ≠ c := fun h ↦ hT.isOriented.not_adj_symm hba (h ▸ hac)
  have hbd_ne : b ≠ d := fun h ↦ hT.isOriented.not_adj_symm hba (h ▸ had)
  have hmem_W : ∀ x : W, x = a ∨ x = b ∨ x = c ∨ x = d := fun x ↦ by
    have h4 : ({a, b, c, d} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
      · simp [hbc_ne, hbd_ne]
      · simp [hba_ne.symm, hac_ne, had_ne]
    have huniv : ({a, b, c, d} : Finset W) = Finset.univ :=
      Finset.eq_univ_of_card _ (by omega)
    have hx : x ∈ ({a, b, c, d} : Finset W) := huniv ▸ Finset.mem_univ x
    simpa using hx
  rcases (by have := (hdeg b).1; have := (hdeg b).2.1; omega :
      T.outDegree b = 1 ∨ T.outDegree b = 2) with hb1 | hb2
  · have hcb : T.Adj c b := (hT.adj_iff_not_adj hbc_ne.symm).mpr fun hbc ↦
      hac_ne (unique_out_neighbor_of_eq_one hb1 hba hbc).symm
    have hdb : T.Adj d b := (hT.adj_iff_not_adj hbd_ne.symm).mpr fun hbd ↦
      had_ne (unique_out_neighbor_of_eq_one hb1 hba hbd).symm
    rcases hT.adj_or_adj hcd with hcd_adj | hdc_adj
    · exact ⟨a, c, d, b, hac_ne, had_ne, hba_ne.symm, hcd, hbc_ne.symm, hbd_ne.symm,
        hac, hcd_adj, hdb, hba, had, hcb⟩
    · exact ⟨a, d, c, b, had_ne, hac_ne, hba_ne.symm, hcd.symm, hbd_ne.symm, hbc_ne.symm,
        had, hdc_adj, hcb, hba, hac, hdb⟩
  · have hb_nc : (T.outNeighborSet b \ {a}).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hba) (Set.toFinite _),
        Set.ncard_singleton, ← Digraph.outDegree_eq_ncard, hb2]
    obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hb_nc
    have hx_mem : x ∈ T.outNeighborSet b \ {a} := hx_eq.symm ▸ Set.mem_singleton x
    have hbx : T.Adj b x := hx_mem.1
    have hxa : x ≠ a := hx_mem.2
    have hxb_ne : x ≠ b := (hT.isLoopless.ne_of_adj hbx).symm
    have h_out_b : ∀ y : W, T.Adj b y → y = a ∨ y = x := fun y hy ↦ by
      by_cases hya : y = a
      · exact .inl hya
      · exact .inr (Set.mem_singleton_iff.mp (hx_eq ▸ ⟨hy, hya⟩))
    rcases hmem_W x with h | h | h | h
    · exact (hxa h).elim
    · exact (hxb_ne h).elim
    · rw [h] at hbx h_out_b
      have hdb : T.Adj d b := (hT.adj_iff_not_adj hbd_ne.symm).mpr fun hbd ↦
        (h_out_b d hbd).elim had_ne.symm hcd.symm
      have hc_in2 : (T.inNeighborSet c).ncard = 2 := by
        rw [← Digraph.inDegree_eq_ncard]; exact (hdeg c).2.2.2.antisymm
          (by rw [Digraph.inDegree_eq_ncard, ← Set.ncard_pair hba_ne.symm]
              exact Set.ncard_le_ncard (by rintro z (rfl | rfl); exacts [hac, hbx])
                (Set.toFinite _))
      have hc_in_eq : ({a, b} : Set W) = T.inNeighborSet c :=
        Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl); exacts [hac, hbx])
          (by rw [hc_in2, Set.ncard_pair hba_ne.symm]) (Set.toFinite _)
      have hcd_adj : T.Adj c d := (hT.adj_iff_not_adj hcd).mpr fun hdc ↦
        (hc_in_eq.symm ▸ hdc : d ∈ ({a, b} : Set W)).elim had_ne.symm hbd_ne.symm
      exact ⟨b, a, c, d, hba_ne, hbc_ne, hbd_ne, hac_ne, had_ne, hcd,
        hba, hac, hcd_adj, hdb, hbx, had⟩
    · rw [h] at hbx h_out_b
      have hcb : T.Adj c b := (hT.adj_iff_not_adj hbc_ne.symm).mpr fun hbc ↦
        (h_out_b c hbc).elim hac_ne.symm hcd
      have hd_in2 : (T.inNeighborSet d).ncard = 2 := by
        rw [← Digraph.inDegree_eq_ncard]; exact (hdeg d).2.2.2.antisymm
          (by rw [Digraph.inDegree_eq_ncard, ← Set.ncard_pair hba_ne.symm]
              exact Set.ncard_le_ncard (by rintro z (rfl | rfl); exacts [had, hbx])
                (Set.toFinite _))
      have hd_in_eq : ({a, b} : Set W) = T.inNeighborSet d :=
        Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl); exacts [had, hbx])
          (by rw [hd_in2, Set.ncard_pair hba_ne.symm]) (Set.toFinite _)
      have hdc_adj : T.Adj d c := (hT.adj_iff_not_adj hcd.symm).mpr fun hcd' ↦
        (hd_in_eq.symm ▸ hcd' : c ∈ ({a, b} : Set W)).elim hac_ne.symm hbc_ne.symm
      exact ⟨b, a, d, c, hba_ne, hbd_ne, hbc_ne, had_ne, hac_ne, hcd.symm,
        hba, had, hdc_adj, hcb, hbx, hac⟩

private lemma contra_of_reduciblePair_ne_univ {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinCounterexample D) {X Y : Set V}
    (hred : IsReduciblePair D X Y) {S : Finset V} (hS_set : (S : Set V) = X ∪ Y)
    (hpos : 0 < S.card)
    (hle : 14 * X.ncard ≤ 6 * S.card +
      (D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S) / 2 + 1) : False := by
  have hreg := claimF_two_regular hmin
  have hcard_split := card_compl_add_card S
  have hD'_lt : Fintype.card ((S : Set V)ᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  obtain ⟨r, hr⟩ := two_regular_arcCountBetween_even hreg S
  let q := D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S
  have hq_2r : q = 2 * r := by change q = r + r at hr; omega
  have harc_D := two_regular_arcCount_compl hreg S
  have hh_le := two_regular_four_mul_hCount_le_arcCountBetween hreg S
  have hD'_iso : (D.induce (X ∪ Y)ᶜ).Iso (D.induce (S : Set V)ᶜ) :=
    isoInduceOfEq D (by rw [hS_set])
  have hfvs_le := hred.fvs_le
  rw [← hD'_iso.feedbackVertexNumber_eq] at hfvs_le
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  change 4 * hCount (D.induce (S : Set V)ᶜ) ≤ q at hh_le
  change D.arcCount = (D.induce (S : Set V)ᶜ).arcCount + 2 * S.card + q / 2 at harc_D
  change 14 * X.ncard ≤ 6 * S.card + q / 2 + 1 at hle
  omega

/-- **Claim G (a)**: `D` has no reducible pair `(X, Y)` with `|X| = 2` and `|Y| = 3`. -/
theorem claimG_a {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D) :
    ¬ ∃ X Y : Set V, IsReduciblePair D X Y ∧ X.ncard = 2 ∧ Y.ncard = 3 := by
  classical
  rintro ⟨X, Y, hred, hX, hY⟩
  have hreg := claimF_two_regular hmin
  let S : Finset V := (X ∪ Y).toFinset
  have hS_set : (S : Set V) = X ∪ Y := Set.coe_toFinset _
  have hS_card : S.card = 5 := by
    rw [← Set.ncard_coe_finset, hS_set,
      Set.ncard_union_eq hred.1 (Set.toFinite _) (Set.toFinite _), hX, hY]
  let q := D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S
  by_cases hq0 : q = 0
  · have hSuniv : S = Finset.univ := by
      by_contra hnu
      have h2 := claimA_two_le_boundary_arcs hmin (Finset.card_pos.mp (by omega)) hnu
      change 2 ≤ q at h2
      omega
    have hXY_univ : X ∪ Y = Set.univ := by
      rw [← hS_set, hSuniv, Finset.coe_univ]
    have hV_card : Fintype.card V = 5 := by rw [← Finset.card_univ, ← hSuniv, hS_card]
    have hD_arc : D.arcCount = 10 := by rw [hreg.arcCount_eq, hV_card]
    have hcompl_empty : IsEmpty (((X ∪ Y)ᶜ : Set V)) := by
      rw [hXY_univ, Set.compl_univ]; exact Subtype.isEmpty_false
    have hfvs_D' : (D.induce (X ∪ Y)ᶜ).feedbackVertexNumber = 0 :=
      Digraph.feedbackVertexNumber_of_isEmpty _
    have hfvs_le := hred.fvs_le
    have hlt := hmin.lt_seven_mul_fvs
    have hhD := claimA_hCount_eq_zero hmin
    omega
  · have hq2 : 2 ≤ q := by
      by_contra hlt2
      have hnu : S ≠ Finset.univ := fun huniv ↦ by
        apply hq0; dsimp only [q]; rw [huniv, Finset.compl_univ]; simp
      have h2 := claimA_two_le_boundary_arcs hmin (Finset.card_pos.mp (by omega)) hnu
      change 2 ≤ q at h2
      omega
    exact contra_of_reduciblePair_ne_univ hmin hred hS_set (by omega)
      (by change 14 * X.ncard ≤ 6 * S.card + q / 2 + 1; omega)

/-- **Claim G (b)**: `D` has no reducible pair `(X, Y)` with `|X| = 2` and `|Y| = 2`. -/
theorem claimG_b {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D) :
    ¬ ∃ X Y : Set V, IsReduciblePair D X Y ∧ X.ncard = 2 ∧ Y.ncard = 2 := by
  classical
  rintro ⟨X, Y, hred, hX, hY⟩
  have hreg := claimF_two_regular hmin
  let S : Finset V := (X ∪ Y).toFinset
  have hS_set : (S : Set V) = X ∪ Y := Set.coe_toFinset _
  have hS_card : S.card = 4 := by
    rw [← Set.ncard_coe_finset, hS_set,
      Set.ncard_union_eq hred.1 (Set.toFinite _) (Set.toFinite _), hX, hY]
  let T := D.induce (S : Set V)
  let q := D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S
  have hT_eq := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  change 2 * T.arcCount + q = 4 * S.card at hT_eq
  have hT_or : T.IsOriented := hmin.isOriented.induce _
  have hT_sub : T.toSimpleGraphInclusive.edgeFinset ⊆
      (⊤ : SimpleGraph (S : Set V)).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have hT_arc_eq : T.arcCount = #T.toSimpleGraphInclusive.edgeFinset :=
    Digraph.IsOrientationOf.arcCount_eq_card_edgeFinset ⟨hT_or, rfl⟩
  have htop_card : #(⊤ : SimpleGraph (S : Set V)).edgeFinset = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_finset, hS_card]
    decide
  have hT_arc_le : T.arcCount ≤ 6 := by
    rw [hT_arc_eq, ← htop_card]; exact Finset.card_le_card hT_sub
  by_cases hq5 : 5 ≤ q
  · obtain ⟨r, hr⟩ := two_regular_arcCountBetween_even hreg S
    have hq6 : 6 ≤ q := by change q = r + r at hr; omega
    exact contra_of_reduciblePair_ne_univ hmin hred hS_set (by omega)
      (by change 14 * X.ncard ≤ 6 * S.card + q / 2 + 1; omega)
  · have hT_arc6 : T.arcCount = 6 := by omega
    have hT_edge_eq : T.toSimpleGraphInclusive.edgeFinset =
        (⊤ : SimpleGraph (S : Set V)).edgeFinset :=
      Finset.eq_of_subset_of_card_le hT_sub (by omega)
    have hT_sg_top : T.toSimpleGraphInclusive = ⊤ :=
      SimpleGraph.edgeFinset_inj.mp hT_edge_eq
    have hT_tour : T.IsTournament := ⟨hT_or, hT_sg_top⟩
    have hT_deg : ∀ v : (S : Set V), 1 ≤ T.outDegree v ∧ T.outDegree v ≤ 2 ∧
        1 ≤ T.inDegree v ∧ T.inDegree v ≤ 2 := by
      intro v
      have hsum := hT_tour.outDegree_add_inDegree v
      rw [card_coe_finset, hS_card] at hsum
      have ho_le : T.outDegree v ≤ 2 := by
        rw [← hreg.outDegree_eq v.1, Digraph.outDegree_def, Digraph.outDegree_def,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact Digraph.induce_adj.mp hu)
          (Set.toFinite _)
      have hi_le : T.inDegree v ≤ 2 := by
        rw [← hreg.inDegree_eq v.1, Digraph.inDegree_def, Digraph.inDegree_def,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact Digraph.induce_adj.mp hu)
          (Set.toFinite _)
      omega
    obtain ⟨u₁, u₂, u₃, u₄, h12, h13, h14, h23, h24, h34,
        ha12, ha23, ha34, ha41, ha13, ha24⟩ :=
      strong_four_tournament_cycle (by rw [card_coe_finset, hS_card]) hT_tour hT_deg
    let v₁ := u₁.1; let v₂ := u₂.1; let v₃ := u₃.1; let v₄ := u₄.1
    have hv12 : v₁ ≠ v₂ := fun h ↦ h12 (Subtype.ext h)
    have hv13 : v₁ ≠ v₃ := fun h ↦ h13 (Subtype.ext h)
    have hv14 : v₁ ≠ v₄ := fun h ↦ h14 (Subtype.ext h)
    have hv23 : v₂ ≠ v₃ := fun h ↦ h23 (Subtype.ext h)
    have hv24 : v₂ ≠ v₄ := fun h ↦ h24 (Subtype.ext h)
    have hv34 : v₃ ≠ v₄ := fun h ↦ h34 (Subtype.ext h)
    have hd12 : D.Adj v₁ v₂ := Digraph.induce_adj.mp ha12
    have hd23 : D.Adj v₂ v₃ := Digraph.induce_adj.mp ha23
    have hd34 : D.Adj v₃ v₄ := Digraph.induce_adj.mp ha34
    have hd41 : D.Adj v₄ v₁ := Digraph.induce_adj.mp ha41
    have hd13 : D.Adj v₁ v₃ := Digraph.induce_adj.mp ha13
    have hd24 : D.Adj v₂ v₄ := Digraph.induce_adj.mp ha24
    have hw_nc : (D.inNeighborSet v₂ \ {v₁}).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hd12) (Set.toFinite _),
        Set.ncard_singleton, ← Digraph.inDegree_eq_ncard, hreg.inDegree_eq v₂]
    obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hw_nc
    have hw_mem : w ∈ D.inNeighborSet v₂ \ {v₁} := hw_eq.symm ▸ Set.mem_singleton w
    have hdw2 : D.Adj w v₂ := hw_mem.1
    have hwv1 : w ≠ v₁ := hw_mem.2
    have hwv2 : w ≠ v₂ := hmin.isLoopless.ne_of_adj hdw2
    have hwv3 : w ≠ v₃ := fun h ↦ hmin.isOriented.not_adj_symm hd23 (h ▸ hdw2)
    have hwv4 : w ≠ v₄ := fun h ↦ hmin.isOriented.not_adj_symm hd24 (h ▸ hdw2)
    have hv2_in : ∀ u : V, D.Adj u v₂ → u = v₁ ∨ u = w := fun u hu ↦ by
      by_cases huv1 : u = v₁
      · exact .inl huv1
      · exact .inr (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hu, huv1⟩))
    have hv3_in_eq : ({v₁, v₂} : Set V) = D.inNeighborSet v₃ :=
      Set.eq_of_subset_of_ncard_le (by rintro u (rfl | rfl); exacts [hd13, hd23])
        (by rw [← Digraph.inDegree_eq_ncard, hreg.inDegree_eq v₃, Set.ncard_pair hv12])
        (Set.toFinite _)
    have hv4_in_eq : ({v₂, v₃} : Set V) = D.inNeighborSet v₄ :=
      Set.eq_of_subset_of_ncard_le (by rintro u (rfl | rfl); exacts [hd24, hd34])
        (by rw [← Digraph.inDegree_eq_ncard, hreg.inDegree_eq v₄, Set.ncard_pair hv23])
        (Set.toFinite _)
    let X' : Set V := {v₁, w}
    let Y' : Set V := {v₂, v₃, v₄}
    have hdisj' : Disjoint X' Y' := by
      refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
      simp only [X', Y', Set.mem_insert_iff, Set.mem_singleton_iff] at hzX hzY
      rcases hzX with h1 | h1 <;> rcases hzY with h2 | h2 | h2 <;> rw [h1] at h2
      · exact hv12 h2
      · exact hv13 h2
      · exact hv14 h2
      · exact hwv2 h2
      · exact hwv3 h2
      · exact hwv4 h2
    let rk : V → ℕ := fun z ↦ if z = v₂ then 0 else if z = v₃ then 1 else 2
    have hred' : IsReduciblePair D X' Y' := by
      refine isReduciblePair_of_in_rank hdisj' rk fun y hy u huy ↦ ?_
      rcases hy with rfl | rfl | rfl
      · exact .inl (hv2_in u huy)
      · rcases (hv3_in_eq.symm ▸ huy : u ∈ ({v₁, v₂} : Set V)) with rfl | rfl
        · exact .inl (.inl rfl)
        · exact .inr ⟨.inl rfl, by simp [rk, hv23.symm]⟩
      · rcases (hv4_in_eq.symm ▸ huy : u ∈ ({v₂, v₃} : Set V)) with rfl | rfl
        · exact .inr ⟨.inl rfl, by simp [rk, hv24.symm, hv34.symm]⟩
        · exact .inr ⟨.inr (.inl rfl), by simp [rk, hv23.symm, hv24.symm, hv34.symm]⟩
    have hX'_card : X'.ncard = 2 := Set.ncard_pair hwv1.symm
    have hY'_card : Y'.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hv23, hv24]), Set.ncard_pair hv34]
    exact claimG_a hmin ⟨X', Y', hred', hX'_card, hY'_card⟩

/-- **Claim G (c)**: `D` has no reducible pair `(X, Y)` with `|X| = 4`, `|Y| = 5`, and
`X ∪ Y ≠ Set.univ`. -/
theorem claimG_c {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D) :
    ¬ ∃ X Y : Set V, IsReduciblePair D X Y ∧ X.ncard = 4 ∧ Y.ncard = 5 ∧
      X ∪ Y ≠ Set.univ := by
  classical
  rintro ⟨X, Y, hred, hX, hY, hnu⟩
  let S : Finset V := (X ∪ Y).toFinset
  have hS_set : (S : Set V) = X ∪ Y := Set.coe_toFinset _
  have hS_card : S.card = 9 := by
    rw [← Set.ncard_coe_finset, hS_set,
      Set.ncard_union_eq hred.1 (Set.toFinite _) (Set.toFinite _), hX, hY]
  have hSnu : S ≠ Finset.univ := fun huniv ↦ hnu (by rw [← hS_set, huniv, Finset.coe_univ])
  have hq2 : 2 ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S :=
    claimA_two_le_boundary_arcs hmin (Finset.card_pos.mp (by omega)) hSnu
  exact contra_of_reduciblePair_ne_univ hmin hred hS_set (by omega) (by omega)

/-- **Claim G (d)**: `D` has no reducible pair `(X, Y)` with `|X| = 4` and `6 ≤ |Y|`. -/
theorem claimG_d {V : Type u} [Fintype V] {D : Digraph V} (hmin : IsMinCounterexample D) :
    ¬ ∃ X Y : Set V, IsReduciblePair D X Y ∧ X.ncard = 4 ∧ 6 ≤ Y.ncard := by
  rintro ⟨X, Y, hred, hX, hY⟩
  have hrec : ∀ k : ℕ, ∀ Y' : Set V,
      IsReduciblePair D X Y' → Y'.ncard = 6 + k → False := by
    intro k; induction k with
    | zero =>
      intro Y' hred' hY'
      obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite Y')).mp (by omega)
      have hy_not_X : y ∉ X := Set.disjoint_right.mp hred'.1 hy
      have hnu : X ∪ (Y' \ {y}) ≠ Set.univ := fun huniv ↦
        (huniv.symm ▸ Set.mem_univ y).elim hy_not_X fun hy' ↦ hy'.2 rfl
      have hcard : (Y' \ {y}).ncard = 5 := by
        rw [Set.ncard_sdiff_singleton_of_mem hy, hY']
      exact claimG_c hmin ⟨X, Y' \ {y}, hred'.erase_mem hy, hX, hcard, hnu⟩
    | succ k ih =>
      intro Y' hred' hY'
      obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite Y')).mp (by omega)
      have hcard : (Y' \ {y}).ncard = 6 + k := by
        rw [Set.ncard_sdiff_singleton_of_mem hy, hY']; omega
      exact ih (Y' \ {y}) (hred'.erase_mem hy) hcard
  exact hrec (Y.ncard - 6) Y hred (by omega)

end ClaimG

end Papers.arxiv_2512_01676
