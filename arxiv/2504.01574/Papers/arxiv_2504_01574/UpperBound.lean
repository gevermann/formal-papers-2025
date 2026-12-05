module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, Benoît Groz, "Cutwidth
   Bounds via Vertex Partitions", arXiv:2504.01574, https://arxiv.org/abs/2504.01574. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2504_01574.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Linarith

/-!
# Upper Bounds on Cutwidth via Vertex Partitions

This module formalizes Section 3 (`sec:upper`, `main.tex:453-717`) of Antoine Amarilli and
Benoît Groz, *Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`):
the simple `2x + y` compatible-ordering bound, the orientation-choice claim (`clm:choice`),
the main `1.5x + y` upper bound (`thm:upper`), and its specialization to strongly connected
components and the condensation multigraph of a directed multigraph (Corollary, `main.tex:474-478`).

## Main definitions

* `beforePart`, `afterPart`: the sets `V_-'` and `V_+'` of vertices in classes preceding or
  following a given class `C` under an ordering of `G / P`.
* `IsClassCut`: a cut `(C_-, C_+)` of a single class `C` respecting an ordering on `C`.
* `compatibleOrder`: the lexicographic ordering on `V` compatible with a vertex partition `P`.

## Main results

* `cutwidth_le_two_mul_add_of_partition` (`main.tex:492-534`): the simple `2x + y` upper bound.
* `exists_orientation_external_cut_le` (`clm:choice`, `main.tex:586-599`): for each class `C`,
  either `<_C` or its reverse keeps external crossing edges at most `1.5x` on every cut of `C`.
* `two_mul_cutwidth_le_of_partition`, `cutwidth_le_of_partition`,
  `cutwidth_le_of_partition_real` (`thm:upper`, `main.tex:459-468`): `cw(G) ≤ 1.5x + y`.
* `two_mul_cutwidth_le_of_condensation`, `cutwidth_le_of_condensation`,
  `cutwidth_le_of_condensation_real` (Corollary, `main.tex:474-478`): SCC condensation bound.
-/

public section

namespace Papers.arxiv_2504_01574

open UndirectedMultigraph

section UpperBound

variable {V : Type*}

/-- The set `V_-'` of vertices belonging to classes strictly preceding `C` in `rQ`
(`main.tex:513-514`). -/
def beforePart [Fintype V] [DecidableEq V] (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) (C : P.parts) : Set V :=
  {v : V | rQ.lt (partOf P v) C}

/-- The set `V_+'` of vertices belonging to classes strictly succeeding `C` in `rQ`
(`main.tex:513-514`). -/
def afterPart [Fintype V] [DecidableEq V] (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) (C : P.parts) : Set V :=
  {v : V | rQ.lt C (partOf P v)}

/-- A subset `Csub ⊆ C` defines a cut `(Csub, C \ Csub)` of `C` respecting `r`
(`main.tex:594-598`). -/
def IsClassCut (r : LinearOrder V) (C Csub : Set V) : Prop :=
  Csub ⊆ C ∧ ∀ u ∈ Csub, ∀ v ∈ C \ Csub, r.lt u v

/-- Characterization of `IsClassCut`. -/
theorem isClassCut_iff (r : LinearOrder V) (C Csub : Set V) :
    IsClassCut r C Csub ↔ Csub ⊆ C ∧ ∀ u ∈ Csub, ∀ v ∈ C \ Csub, r.lt u v :=
  Iff.rfl

/-- Cuts of `C` respecting a linear order `r` are totally ordered by inclusion
(`main.tex:692-714`). -/
theorem isClassCut_total {r : LinearOrder V} {C S₁ S₂ : Set V}
    (h₁ : IsClassCut r C S₁) (h₂ : IsClassCut r C S₂) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_cases hsub : S₁ ⊆ S₂
  · exact Or.inl hsub
  · right
    rw [Set.not_subset] at hsub
    rcases hsub with ⟨x, hx₁, hx₂⟩
    intro y hy₂
    by_contra hy₁
    have hxy : r.lt x y := h₁.2 x hx₁ y ⟨h₂.1 hy₂, hy₁⟩
    have hyx : r.lt y x := h₂.2 y hy₂ x ⟨h₁.1 hx₁, hx₂⟩
    exact @lt_irrefl V r.toPreorder x (@lt_trans V r.toPreorder x y x hxy hyx)

/-- Reversing the order complements a class cut (`main.tex:546-548`). -/
theorem isClassCut_reverseOrder_iff {r : LinearOrder V} {C S : Set V} :
    IsClassCut (reverseOrder r) C S ↔ IsClassCut r C (C \ S) ∧ S ⊆ C := by
  constructor
  · intro ⟨hSC, hlt⟩
    refine ⟨⟨Set.sdiff_subset, fun u hu v hv ↦ ?_⟩, hSC⟩
    have hvS : v ∈ S := by
      by_contra hnv
      exact hv.2 ⟨hv.1, hnv⟩
    exact (reverseOrder_lt r v u).mp (hlt v hvS u hu)
  · rintro ⟨⟨_, hlt⟩, hSC⟩
    refine ⟨hSC, fun u hu v hv ↦ ?_⟩
    exact (reverseOrder_lt r u v).mpr (hlt v hv u ⟨hSC hu, fun hnu ↦ hnu.2 hu⟩)

/-- Any class cut `(Csub, C \ Csub)` respecting `r` extends to a global cut of `V` respecting `r`
with the same induced cut size. -/
private theorem card_edgesBetween_le_orderCutwidth_induce (G : UndirectedMultigraph V)
    {r : LinearOrder V} {C Csub : Set V} (hcut : IsClassCut r C Csub) :
    (G.edgesBetween Csub (C \ Csub)).card ≤ (G.induce C).orderCutwidth r := by
  let S : Set V := {w : V | ∃ u ∈ Csub, r.le w u}
  have hS : IsCutRespecting r S := by
    rw [isCutRespecting_iff]
    rintro x ⟨u, hu, hxu⟩ y hy
    have huy : r.lt u y := by
      rcases @lt_trichotomy V r u y with h | rfl | h
      · exact h
      · exact False.elim (hy ⟨u, hu, r.le_refl u⟩)
      · exact False.elim (hy ⟨u, hu, @le_of_lt V r.toPreorder y u h⟩)
    exact @lt_of_le_of_lt V r.toPreorder x u y hxu huy
  have hinter : C ∩ S = Csub := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨hwC, u, hu, hwu⟩
      by_contra hnw
      have huw : r.lt u w := hcut.2 u hu w ⟨hwC, hnw⟩
      exact @lt_irrefl V r.toPreorder u
        (@lt_of_lt_of_le V r.toPreorder u w u huw hwu)
    · intro hw
      exact ⟨hcut.1 hw, w, hw, r.le_refl w⟩
  have hsdiff : C \ S = C \ Csub := by
    ext w
    have : w ∈ C → (w ∈ S ↔ w ∈ Csub) := fun hwC ↦ by
      have := congrArg (fun T : Set V ↦ w ∈ T) hinter
      simpa [hwC] using this
    constructor
    · rintro ⟨hwC, hnw⟩
      exact ⟨hwC, fun h ↦ hnw ((this hwC).mpr h)⟩
    · rintro ⟨hwC, hnw⟩
      exact ⟨hwC, fun h ↦ hnw ((this hwC).mp h)⟩
  have heq : (G.induce C).cutSize S = (G.edgesBetween Csub (C \ Csub)).card := by
    rw [cutSize_induce_eq_card_edgesBetween, hinter, hsdiff]
  rw [← heq]
  exact (G.induce C).cutSize_le_orderCutwidth hS

private theorem disjoint_beforePart_class [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (rQ : LinearOrder P.parts) (C : P.parts) :
    Disjoint (beforePart P rQ C) (C.1 : Set V) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  have heq : partOf P v = C := (partOf_eq_iff P).mpr hv₂
  exact @lt_irrefl P.parts rQ.toPreorder C (heq ▸ hv₁)

private theorem disjoint_beforePart_afterPart [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (rQ : LinearOrder P.parts) (C : P.parts) :
    Disjoint (beforePart P rQ C) (afterPart P rQ C) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  exact @lt_irrefl P.parts rQ.toPreorder C
    (@lt_trans P.parts rQ.toPreorder C (partOf P v) C hv₂ hv₁)

private theorem disjoint_class_afterPart [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (rQ : LinearOrder P.parts) (C : P.parts) :
    Disjoint (C.1 : Set V) (afterPart P rQ C) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  have heq : partOf P v = C := (partOf_eq_iff P).mpr hv₁
  exact @lt_irrefl P.parts rQ.toPreorder C (heq ▸ hv₂)

/-- Equation (2) (`eq:cutleft`, `main.tex:642-644`): considering the cut right before `C`
in `rQ`. -/
private theorem external_cut_left_le [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) {x : ℕ} (hx : (G.quotient P).orderCutwidth rQ ≤ x)
    (C : P.parts) {Csub : Set V} (hsub : Csub ⊆ (C.1 : Set V)) :
    (G.edgesBetween (beforePart P rQ C) Csub).card +
      (G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
      (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card ≤ x := by
  have hQ : IsCutRespecting rQ {D : P.parts | rQ.lt D C} := isCutRespecting_Iio rQ C
  have hcutQ : G.cutSize (beforePart P rQ C) ≤ x := by
    have hpre : beforePart P rQ C = partOf P ⁻¹' {D : P.parts | rQ.lt D C} := rfl
    rw [hpre, ← G.cutSize_quotient P]
    exact le_trans ((G.quotient P).cutSize_le_orderCutwidth hQ) hx
  have hcompl : (beforePart P rQ C)ᶜ =
      (Csub ∪ ((C.1 : Set V) \ Csub)) ∪ afterPart P rQ C := by
    rw [Set.union_sdiff_cancel hsub]
    ext v
    simp only [Set.mem_compl_iff, beforePart, afterPart, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hnot
      rcases @lt_trichotomy P.parts rQ (partOf P v) C with h | heq | h
      · exact False.elim (hnot h)
      · exact Or.inl ((partOf_eq_iff P).mp heq)
      · exact Or.inr h
    · rintro (hvC | hgt) hlt
      · have heq : partOf P v = C := (partOf_eq_iff P).mpr hvC
        exact @lt_irrefl P.parts rQ.toPreorder C (heq ▸ hlt)
      · exact @lt_irrefl P.parts rQ.toPreorder C
          (@lt_trans P.parts rQ.toPreorder C (partOf P v) C hgt hlt)
  have hsplit1 :
      G.edgesBetween (beforePart P rQ C) ((Csub ∪ ((C.1 : Set V) \ Csub)) ∪ afterPart P rQ C) =
      G.edgesBetween (beforePart P rQ C) (Csub ∪ ((C.1 : Set V) \ Csub)) +
        G.edgesBetween (beforePart P rQ C) (afterPart P rQ C) := by
    rw [Set.union_sdiff_cancel hsub]
    exact G.edgesBetween_union_right (disjoint_beforePart_afterPart P rQ C)
      (disjoint_class_afterPart P rQ C)
  have hsplit2 :
      G.edgesBetween (beforePart P rQ C) (Csub ∪ ((C.1 : Set V) \ Csub)) =
      G.edgesBetween (beforePart P rQ C) Csub +
        G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub) := by
    exact G.edgesBetween_union_right
      ((disjoint_beforePart_class P rQ C).mono_right Set.sdiff_subset)
      disjoint_sdiff_self_right
  have heq :
      G.cutSize (beforePart P rQ C) =
      (G.edgesBetween (beforePart P rQ C) Csub).card +
        (G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
        (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card := by
    rw [G.cutSize_eq_card_edgesBetween, hcompl, hsplit1, hsplit2,
      Multiset.card_add, Multiset.card_add]
  omega

/-- Equation (3) (`eq:cutright`, `main.tex:646-648`): considering the cut right after `C`
in `rQ`. -/
private theorem external_cut_right_le [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) {x : ℕ} (hx : (G.quotient P).orderCutwidth rQ ≤ x)
    (C : P.parts) {Csub : Set V} (hsub : Csub ⊆ (C.1 : Set V)) :
    (G.edgesBetween Csub (afterPart P rQ C)).card +
      (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card +
      (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card ≤ x := by
  have hQ : IsCutRespecting rQ {D : P.parts | rQ.le D C} := isCutRespecting_Iic rQ C
  let L : Set V := partOf P ⁻¹' {D : P.parts | rQ.le D C}
  have hcutQ : G.cutSize L ≤ x := by
    rw [← G.cutSize_quotient P]
    exact le_trans ((G.quotient P).cutSize_le_orderCutwidth hQ) hx
  have hLeq : L = (Csub ∪ ((C.1 : Set V) \ Csub)) ∪ beforePart P rQ C := by
    rw [Set.union_sdiff_cancel hsub]
    ext v
    simp only [L, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, beforePart]
    constructor
    · intro hle
      rcases @lt_or_eq_of_le P.parts rQ.toPartialOrder (partOf P v) C hle with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl ((partOf_eq_iff P).mp heq)
    · rintro (hvC | hlt)
      · exact ((partOf_eq_iff P).mpr hvC) ▸ rQ.le_refl C
      · exact @le_of_lt P.parts rQ.toPreorder (partOf P v) C hlt
  have hLcompl : Lᶜ = afterPart P rQ C := by
    ext v
    simp only [L, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, afterPart]
    exact @not_le P.parts rQ (partOf P v) C
  have hsplit1 :
      G.edgesBetween ((Csub ∪ ((C.1 : Set V) \ Csub)) ∪ beforePart P rQ C) (afterPart P rQ C) =
      G.edgesBetween (Csub ∪ ((C.1 : Set V) \ Csub)) (afterPart P rQ C) +
        G.edgesBetween (beforePart P rQ C) (afterPart P rQ C) := by
    rw [Set.union_sdiff_cancel hsub]
    exact G.edgesBetween_union_left (disjoint_beforePart_afterPart P rQ C)
      (disjoint_beforePart_class P rQ C).symm
  have hsplit2 :
      G.edgesBetween (Csub ∪ ((C.1 : Set V) \ Csub)) (afterPart P rQ C) =
      G.edgesBetween Csub (afterPart P rQ C) +
        G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C) := by
    exact G.edgesBetween_union_left
      ((disjoint_class_afterPart P rQ C).mono_left Set.sdiff_subset)
      disjoint_sdiff_self_right
  have heq :
      G.cutSize L =
      (G.edgesBetween Csub (afterPart P rQ C)).card +
        (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card +
        (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card := by
    rw [G.cutSize_eq_card_edgesBetween, hLcompl, hLeq, hsplit1, hsplit2,
      Multiset.card_add, Multiset.card_add]
  omega

/-- **Claim 3.2 (`clm:choice`, `main.tex:586-599`)**: for every class `C` and ordering `rC`, at
least one of `rC` or its reverse bounds the number of external edges crossing every cut of `C`
by `1.5x` (stated division-free as `2 * (...) ≤ 3 * x`). -/
theorem exists_orientation_external_cut_le [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) {x : ℕ} (hx : (G.quotient P).orderCutwidth rQ ≤ x)
    (C : P.parts) (rC : LinearOrder V) :
    (∀ Csub : Set V, IsClassCut rC (C.1 : Set V) Csub →
      2 * ((G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
           (G.edgesBetween Csub (afterPart P rQ C)).card +
           (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card) ≤ 3 * x) ∨
    (∀ Csub : Set V, IsClassCut rC (C.1 : Set V) Csub →
      2 * ((G.edgesBetween (beforePart P rQ C) Csub).card +
           (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card +
           (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card) ≤ 3 * x) := by
  by_cases hfirst :
      ∀ Csub : Set V, IsClassCut rC (C.1 : Set V) Csub →
        2 * ((G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
             (G.edgesBetween Csub (afterPart P rQ C)).card +
             (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card) ≤ 3 * x
  · exact Or.inl hfirst
  · right
    push Not at hfirst
    rcases hfirst with ⟨Csub, hCsub, hlarge⟩
    have hleft := external_cut_left_le G P rQ hx C hCsub.1
    have hright := external_cut_right_le G P rQ hx C hCsub.1
    have hmm : 2 * (G.edgesBetween (beforePart P rQ C) Csub).card < x := by omega
    have hpp : 2 * (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card < x := by omega
    intro Csub' hCsub'
    rcases isClassCut_total hCsub' hCsub with hbefore | hafter
    · -- Case 1: `C_-' ⊆ C_-` (`main.tex:694-703`).
      have h1 : (G.edgesBetween (beforePart P rQ C) Csub').card ≤
          (G.edgesBetween (beforePart P rQ C) Csub).card :=
        Multiset.card_le_card (G.edgesBetween_le_of_subset Set.Subset.rfl hbefore)
      have h2 : (G.edgesBetween ((C.1 : Set V) \ Csub') (afterPart P rQ C)).card ≤
          (G.edgesBetween Csub (afterPart P rQ C)).card +
            (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card := by
        have hsub' : (C.1 : Set V) \ Csub' ⊆ Csub ∪ ((C.1 : Set V) \ Csub) := by
          rw [Set.union_sdiff_cancel hCsub.1]
          exact Set.sdiff_subset
        have hle : (G.edgesBetween ((C.1 : Set V) \ Csub') (afterPart P rQ C)).card ≤
            (G.edgesBetween (Csub ∪ ((C.1 : Set V) \ Csub)) (afterPart P rQ C)).card :=
          Multiset.card_le_card (G.edgesBetween_le_of_subset hsub' Set.Subset.rfl)
        rw [G.edgesBetween_union_left
          ((disjoint_class_afterPart P rQ C).mono_left Set.sdiff_subset)
          disjoint_sdiff_self_right, Multiset.card_add] at hle
        exact hle
      omega
    · -- Case 2: `C_- ⊆ C_-'`, hence `C_+' ⊆ C_+` (`main.tex:704-714`).
      have hsub_plus : (C.1 : Set V) \ Csub' ⊆ (C.1 : Set V) \ Csub :=
        Set.sdiff_subset_sdiff_right hafter
      have h1 : (G.edgesBetween ((C.1 : Set V) \ Csub') (afterPart P rQ C)).card ≤
          (G.edgesBetween ((C.1 : Set V) \ Csub) (afterPart P rQ C)).card :=
        Multiset.card_le_card (G.edgesBetween_le_of_subset hsub_plus Set.Subset.rfl)
      have h2 : (G.edgesBetween (beforePart P rQ C) Csub').card ≤
          (G.edgesBetween (beforePart P rQ C) Csub).card +
            (G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card := by
        have hsub' : Csub' ⊆ Csub ∪ ((C.1 : Set V) \ Csub) := by
          rw [Set.union_sdiff_cancel hCsub.1]
          exact hCsub'.1
        have hle : (G.edgesBetween (beforePart P rQ C) Csub').card ≤
            (G.edgesBetween (beforePart P rQ C) (Csub ∪ ((C.1 : Set V) \ Csub))).card :=
          Multiset.card_le_card (G.edgesBetween_le_of_subset Set.Subset.rfl hsub')
        rw [G.edgesBetween_union_right
          ((disjoint_beforePart_class P rQ C).mono_right Set.sdiff_subset)
          disjoint_sdiff_self_right, Multiset.card_add] at hle
        exact hle
      omega

/-- The lexicographic ordering on `V` compatible with partition `P`, quotient ordering `rQ`, and
within-class orderings `rC` (`main.tex:498-511`). -/
@[instance_reducible]
noncomputable def compatibleOrder [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) (rC : P.parts → LinearOrder V) : LinearOrder V := by
  classical
  let lt : V → V → Prop := fun u v ↦
    rQ.lt (partOf P u) (partOf P v) ∨
      (partOf P u = partOf P v ∧ (rC (partOf P u)).lt u v)
  have hirr : Std.Irrefl lt := ⟨by
    intro u hu
    rcases hu with hq | ⟨_, hc⟩
    · exact @lt_irrefl P.parts rQ.toPreorder (partOf P u) hq
    · exact @lt_irrefl V (rC (partOf P u)).toPreorder u hc⟩
  have htrans : IsTrans V lt := ⟨by
    intro u v w huv hvw
    rcases huv with h1 | ⟨heq1, hc1⟩
    · rcases hvw with h2 | ⟨heq2, _⟩
      · exact Or.inl (@lt_trans P.parts rQ.toPreorder _ _ _ h1 h2)
      · exact Or.inl (heq2 ▸ h1)
    · rcases hvw with h2 | ⟨heq2, hc2⟩
      · exact Or.inl (heq1.symm ▸ h2)
      · refine Or.inr ⟨heq1.trans heq2, ?_⟩
        have hc2' : (rC (partOf P u)).lt v w := heq1 ▸ hc2
        exact @lt_trans V (rC (partOf P u)).toPreorder u v w hc1 hc2'⟩
  have htrich : Std.Trichotomous lt := ⟨by
    intro u v huv hvu
    rcases @lt_trichotomy P.parts rQ (partOf P u) (partOf P v) with h | heq | h
    · exact False.elim (huv (Or.inl h))
    · rcases @lt_trichotomy V (rC (partOf P u)) u v with hc | rfl | hc
      · exact False.elim (huv (Or.inr ⟨heq, hc⟩))
      · rfl
      · exact False.elim (hvu (Or.inr ⟨heq.symm, heq ▸ hc⟩))
    · exact False.elim (hvu (Or.inl h))⟩
  have hso : IsStrictOrder V lt := ⟨⟩
  have hsto : IsStrictTotalOrder V lt := ⟨⟩
  exact @linearOrderOfSTO V lt hsto (Classical.decRel _)

/-- Every cut respecting `compatibleOrder P rQ rC` with nonempty right side decomposes cleanly
around the first class `C` meeting `Sᶜ` (`main.tex:513-524, 607-617`). -/
private theorem cutSize_compatibleOrder_decomp [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V))
    (rQ : LinearOrder P.parts) (rC : P.parts → LinearOrder V)
    {S : Set V} (hS : IsCutRespecting (compatibleOrder P rQ rC) S)
    (hne : ∃ v : V, v ∉ S) :
    ∃ (C : P.parts),
      IsClassCut (rC C) (C.1 : Set V) ((C.1 : Set V) ∩ S) ∧
      G.cutSize S =
        (G.edgesBetween ((C.1 : Set V) ∩ S) ((C.1 : Set V) \ ((C.1 : Set V) ∩ S))).card +
        (G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ ((C.1 : Set V) ∩ S))).card +
        (G.edgesBetween ((C.1 : Set V) ∩ S) (afterPart P rQ C)).card +
        (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card := by
  classical
  let s : Finset P.parts := Finset.univ.filter fun D : P.parts ↦ ∃ v ∈ D.1, v ∉ S
  have hsne : s.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨partOf P v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, mem_partOf_self P v, hv⟩⟩
  let C : P.parts := @Finset.min' P.parts rQ s hsne
  have hC_mem : C ∈ s := @Finset.min'_mem P.parts rQ s hsne
  have hC_wit : ∃ v₀ ∈ C.1, v₀ ∉ S := (Finset.mem_filter.mp hC_mem).2
  have hbefore_sub : beforePart P rQ C ⊆ S := by
    intro v hv
    by_contra hnv
    have hD_mem : partOf P v ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, mem_partOf_self P v, hnv⟩
    have hCle : rQ.le C (partOf P v) := @Finset.min'_le P.parts rQ s (partOf P v) hD_mem
    exact @lt_irrefl P.parts rQ.toPreorder C (@lt_of_le_of_lt P.parts rQ.toPreorder _ _ _ hCle hv)
  have hafter_sub : afterPart P rQ C ⊆ Sᶜ := by
    rcases hC_wit with ⟨v₀, hv₀C, hv₀S⟩
    intro v hv hvS
    have hlt_compat : (compatibleOrder P rQ rC).lt v v₀ := hS.lt hvS hv₀S
    have hpart0 : partOf P v₀ = C := (partOf_eq_iff P).mpr hv₀C
    change rQ.lt (partOf P v) (partOf P v₀) ∨
      (partOf P v = partOf P v₀ ∧ (rC (partOf P v)).lt v v₀) at hlt_compat
    rw [hpart0] at hlt_compat
    rcases hlt_compat with hlt | ⟨heq, _⟩
    · exact @lt_irrefl P.parts rQ.toPreorder C (@lt_trans P.parts rQ.toPreorder _ _ _ hv hlt)
    · exact @lt_irrefl P.parts rQ.toPreorder C (heq ▸ hv)
  let Csub : Set V := (C.1 : Set V) ∩ S
  have hCsub_cut : IsClassCut (rC C) (C.1 : Set V) Csub := by
    refine ⟨Set.inter_subset_left, fun u hu v hv ↦ ?_⟩
    have hvS : v ∉ S := fun h ↦ hv.2 ⟨hv.1, h⟩
    have hlt := hS.lt hu.2 hvS
    change rQ.lt (partOf P u) (partOf P v) ∨
      (partOf P u = partOf P v ∧ (rC (partOf P u)).lt u v) at hlt
    have hpu : partOf P u = C := (partOf_eq_iff P).mpr hu.1
    have hpv : partOf P v = C := (partOf_eq_iff P).mpr hv.1
    rw [hpu, hpv] at hlt
    rcases hlt with hirr | ⟨_, hc⟩
    · exact False.elim (@lt_irrefl P.parts rQ.toPreorder C hirr)
    · exact hc
  have hSeq : S = beforePart P rQ C ∪ Csub := by
    ext v
    simp only [Set.mem_union, Csub, Set.mem_inter_iff]
    constructor
    · intro hvS
      rcases @lt_trichotomy P.parts rQ (partOf P v) C with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨(partOf_eq_iff P).mp heq, hvS⟩
      · exact False.elim (hafter_sub hgt hvS)
    · rintro (hbefore | ⟨_, hvS⟩)
      · exact hbefore_sub hbefore
      · exact hvS
  have hSceq : Sᶜ = ((C.1 : Set V) \ Csub) ∪ afterPart P rQ C := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Csub, Set.mem_inter_iff]
    constructor
    · intro hnv
      rcases @lt_trichotomy P.parts rQ (partOf P v) C with hlt | heq | hgt
      · exact False.elim (hnv (hbefore_sub hlt))
      · exact Or.inl ⟨(partOf_eq_iff P).mp heq, fun ⟨_, h⟩ ↦ hnv h⟩
      · exact Or.inr hgt
    · rintro (⟨_, hnot⟩ | hafter) hvS
      · exact hnot ⟨‹_›, hvS⟩
      · exact hafter_sub hafter hvS
  have hdisj_b_csub : Disjoint (beforePart P rQ C) Csub :=
    (disjoint_beforePart_class P rQ C).mono_right Set.inter_subset_left
  have hdisj_csub_cplus : Disjoint Csub ((C.1 : Set V) \ Csub) :=
    disjoint_sdiff_self_right
  have hdisj_csub_a : Disjoint Csub (afterPart P rQ C) :=
    (disjoint_class_afterPart P rQ C).mono_left Set.inter_subset_left
  have hdisj_cplus_a : Disjoint ((C.1 : Set V) \ Csub) (afterPart P rQ C) :=
    (disjoint_class_afterPart P rQ C).mono_left Set.sdiff_subset
  have hdisj_b_a : Disjoint (beforePart P rQ C) (afterPart P rQ C) :=
    disjoint_beforePart_afterPart P rQ C
  refine ⟨C, hCsub_cut, ?_⟩
  calc
    G.cutSize S = (G.edgesBetween S Sᶜ).card := G.cutSize_eq_card_edgesBetween S
    _ = (G.edgesBetween (beforePart P rQ C ∪ Csub)
          (((C.1 : Set V) \ Csub) ∪ afterPart P rQ C)).card := by
        rw [hSceq, hSeq]
    _ = (G.edgesBetween Csub ((C.1 : Set V) \ Csub)).card +
        (G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
        (G.edgesBetween Csub (afterPart P rQ C)).card +
        (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card := by
        rw [G.edgesBetween_union_left (Disjoint.union_right hdisj_csub_cplus hdisj_csub_a)
          hdisj_b_csub]
        rw [G.edgesBetween_union_right hdisj_b_a hdisj_cplus_a]
        rw [G.edgesBetween_union_right hdisj_csub_a hdisj_cplus_a]
        simp only [Multiset.card_add]
        omega

/-- **Simple `2x + y` upper bound (`main.tex:492-534`)**: if `G / P` has cutwidth at most `x`
and every class of `P` induces a subgraph of cutwidth at most `y`, then `cw(G) ≤ 2x + y`. -/
theorem cutwidth_le_two_mul_add_of_partition [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V)) {x y : ℕ}
    (hx : (G.quotient P).cutwidth ≤ x)
    (hy : ∀ C ∈ P.parts, (G.induce (C : Set V)).cutwidth ≤ y) :
    G.cutwidth ≤ 2 * x + y := by
  rcases (G.quotient P).exists_order_eq_cutwidth with ⟨rQ, hrQ⟩
  have hrQ_le : (G.quotient P).orderCutwidth rQ ≤ x := hrQ.symm ▸ hx
  have hexC : ∀ C : P.parts, ∃ r : LinearOrder V, (G.induce (C.1 : Set V)).orderCutwidth r ≤ y := by
    intro C
    rcases (G.induce (C.1 : Set V)).exists_order_eq_cutwidth with ⟨r, hr⟩
    exact ⟨r, hr.symm ▸ hy C.1 C.2⟩
  choose rC hrC using hexC
  refine le_trans (G.cutwidth_le_orderCutwidth (compatibleOrder P rQ rC)) ?_
  rw [orderCutwidth_le_iff]
  intro S hS
  by_cases hne : ∃ v : V, v ∉ S
  · rcases cutSize_compatibleOrder_decomp G P rQ rC hS hne with ⟨C, hcut, hdecomp⟩
    have hint : (G.edgesBetween ((C.1 : Set V) ∩ S)
        ((C.1 : Set V) \ ((C.1 : Set V) ∩ S))).card ≤ y :=
      le_trans (card_edgesBetween_le_orderCutwidth_induce G hcut) (hrC C)
    have hleft := external_cut_left_le G P rQ hrQ_le C hcut.1
    have hright := external_cut_right_le G P rQ hrQ_le C hcut.1
    omega
  · push Not at hne
    have hSeq : S = Set.univ := Set.eq_univ_iff_forall.mpr hne
    rw [hSeq, cutSize_univ_set]
    exact Nat.zero_le _

/-- **Theorem 3.1 (`thm:upper`, `main.tex:459-468`, division-free integer form)**:
if the quotient multigraph `G / P` has cutwidth at most `x` and every class of `P` induces a
subgraph of cutwidth at most `y`, then `2 * cw(G) ≤ 3 * x + 2 * y`. -/
theorem two_mul_cutwidth_le_of_partition [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V)) {x y : ℕ}
    (hx : (G.quotient P).cutwidth ≤ x)
    (hy : ∀ C ∈ P.parts, (G.induce (C : Set V)).cutwidth ≤ y) :
    2 * G.cutwidth ≤ 3 * x + 2 * y := by
  rcases (G.quotient P).exists_order_eq_cutwidth with ⟨rQ, hrQ⟩
  have hrQ_le : (G.quotient P).orderCutwidth rQ ≤ x := hrQ.symm ▸ hx
  have hexC : ∀ C : P.parts, ∃ r : LinearOrder V,
      (G.induce (C.1 : Set V)).orderCutwidth r ≤ y ∧
      ∀ Csub : Set V, IsClassCut r (C.1 : Set V) Csub →
        2 * ((G.edgesBetween (beforePart P rQ C) ((C.1 : Set V) \ Csub)).card +
             (G.edgesBetween Csub (afterPart P rQ C)).card +
             (G.edgesBetween (beforePart P rQ C) (afterPart P rQ C)).card) ≤ 3 * x := by
    intro C
    rcases (G.induce (C.1 : Set V)).exists_order_eq_cutwidth with ⟨r₀, hr₀⟩
    have hr₀_le : (G.induce (C.1 : Set V)).orderCutwidth r₀ ≤ y := hr₀.symm ▸ hy C.1 C.2
    rcases exists_orientation_external_cut_le G P rQ hrQ_le C r₀ with hdir | hrev
    · exact ⟨r₀, hr₀_le, hdir⟩
    · refine ⟨reverseOrder r₀, ?_, ?_⟩
      · rw [orderCutwidth_reverseOrder]
        exact hr₀_le
      · intro Csub hcut
        rcases (isClassCut_reverseOrder_iff).mp hcut with ⟨hcut', hsub⟩
        have hcomp : (C.1 : Set V) \ ((C.1 : Set V) \ Csub) = Csub := by
          ext v
          simp only [Set.mem_sdiff]
          constructor
          · rintro ⟨hvC, hnot⟩
            by_contra hnv
            exact hnot ⟨hvC, hnv⟩
          · intro hv
            exact ⟨hsub hv, fun h ↦ h.2 hv⟩
        have := hrev ((C.1 : Set V) \ Csub) hcut'
        rwa [hcomp] at this
  choose rC hrC_int hrC_ext using hexC
  have hle : G.cutwidth ≤ G.orderCutwidth (compatibleOrder P rQ rC) :=
    G.cutwidth_le_orderCutwidth (compatibleOrder P rQ rC)
  have hord : 2 * G.orderCutwidth (compatibleOrder P rQ rC) ≤ 3 * x + 2 * y := by
    rcases G.exists_cut_eq_orderCutwidth (compatibleOrder P rQ rC) with ⟨S, hS, hSeq⟩
    rw [← hSeq]
    by_cases hne : ∃ v : V, v ∉ S
    · rcases cutSize_compatibleOrder_decomp G P rQ rC hS hne with ⟨C, hcut, hdecomp⟩
      have hint : (G.edgesBetween ((C.1 : Set V) ∩ S)
          ((C.1 : Set V) \ ((C.1 : Set V) ∩ S))).card ≤ y :=
        le_trans (card_edgesBetween_le_orderCutwidth_induce G hcut) (hrC_int C)
      have hext := hrC_ext C ((C.1 : Set V) ∩ S) hcut
      omega
    · push Not at hne
      have hSuniv : S = Set.univ := Set.eq_univ_iff_forall.mpr hne
      rw [hSuniv, cutSize_univ_set]
      omega
  omega

/-- **Theorem 3.1 (`thm:upper`, `main.tex:459-468`, rational form)**: `cw(G) ≤ 1.5x + y`. -/
theorem cutwidth_le_of_partition [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V)) {x y : ℕ}
    (hx : (G.quotient P).cutwidth ≤ x)
    (hy : ∀ C ∈ P.parts, (G.induce (C : Set V)).cutwidth ≤ y) :
    (G.cutwidth : ℚ) ≤ (3 / 2 : ℚ) * x + y := by
  have hnat : (2 * G.cutwidth : ℚ) ≤ (3 * x + 2 * y : ℚ) := by
    exact_mod_cast two_mul_cutwidth_le_of_partition G P hx hy
  linarith

/-- **Theorem 3.1 (`thm:upper`, `main.tex:459-468`, real form)**: `cw(G) ≤ 1.5x + y`. -/
theorem cutwidth_le_of_partition_real [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V)) {x y : ℕ}
    (hx : (G.quotient P).cutwidth ≤ x)
    (hy : ∀ C ∈ P.parts, (G.induce (C : Set V)).cutwidth ≤ y) :
    (G.cutwidth : ℝ) ≤ (3 / 2 : ℝ) * x + y := by
  have hnat : (2 * G.cutwidth : ℝ) ≤ (3 * x + 2 * y : ℝ) := by
    exact_mod_cast two_mul_cutwidth_le_of_partition G P hx hy
  linarith

/-- **Theorem 3.1 (`thm:upper`, `main.tex:459-468`, natural-number form)**:
`cw(G) ≤ 3 * x / 2 + y`. -/
theorem cutwidth_le_div_two_add_of_partition [Fintype V] [DecidableEq V]
    (G : UndirectedMultigraph V) (P : Finpartition (Finset.univ : Finset V)) {x y : ℕ}
    (hx : (G.quotient P).cutwidth ≤ x)
    (hy : ∀ C ∈ P.parts, (G.induce (C : Set V)).cutwidth ≤ y) :
    G.cutwidth ≤ 3 * x / 2 + y := by
  have h := two_mul_cutwidth_le_of_partition G P hx hy
  omega

/-- **Corollary (`main.tex:474-478`, division-free integer form)**:
if the condensation multigraph `D.condensation` of a directed multigraph `D` has cutwidth at most
`x` and every SCC of `D` has cutwidth at most `y`, then `2 * cw(D) ≤ 3 * x + 2 * y`. -/
theorem two_mul_cutwidth_le_of_condensation [Fintype V] [DecidableEq V]
    (D : DirectedMultigraph V) {x y : ℕ}
    (hx : D.condensation.cutwidth ≤ x)
    (hy : ∀ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth ≤ y) :
    2 * D.cutwidth ≤ 3 * x + 2 * y := by
  rw [DirectedMultigraph.cutwidth_eq_underlying]
  apply two_mul_cutwidth_le_of_partition D.underlying D.sccPartition
  · rwa [← DirectedMultigraph.underlying_quotient, ← DirectedMultigraph.condensation_eq_quotient,
      ← DirectedMultigraph.cutwidth_eq_underlying]
  · intro C hC
    rw [← DirectedMultigraph.underlying_induce, ← DirectedMultigraph.cutwidth_eq_underlying]
    exact hy C hC

/-- **Corollary (`main.tex:474-478`, rational form)**: `cw(D) ≤ 1.5x + y`. -/
theorem cutwidth_le_of_condensation [Fintype V] [DecidableEq V]
    (D : DirectedMultigraph V) {x y : ℕ}
    (hx : D.condensation.cutwidth ≤ x)
    (hy : ∀ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth ≤ y) :
    (D.cutwidth : ℚ) ≤ (3 / 2 : ℚ) * x + y := by
  have hnat : (2 * D.cutwidth : ℚ) ≤ (3 * x + 2 * y : ℚ) := by
    exact_mod_cast two_mul_cutwidth_le_of_condensation D hx hy
  linarith

/-- **Corollary (`main.tex:474-478`, real form)**: `cw(D) ≤ 1.5x + y`. -/
theorem cutwidth_le_of_condensation_real [Fintype V] [DecidableEq V]
    (D : DirectedMultigraph V) {x y : ℕ}
    (hx : D.condensation.cutwidth ≤ x)
    (hy : ∀ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth ≤ y) :
    (D.cutwidth : ℝ) ≤ (3 / 2 : ℝ) * x + y := by
  have hnat : (2 * D.cutwidth : ℝ) ≤ (3 * x + 2 * y : ℝ) := by
    exact_mod_cast two_mul_cutwidth_le_of_condensation D hx hy
  linarith

end UpperBound

end Papers.arxiv_2504_01574
