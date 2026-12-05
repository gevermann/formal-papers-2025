module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00281.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`lem:optprime`): Existence of a `δ`-Clean Near-Optimal Clustering (`arXiv:2503.00281`)

This module proves Lemma 2 (`lem:optprime`) of Jianqi Zhou, Zhongyi Zhang, and Jiong Guo,
*An FPT Constant-Factor Approximation Algorithm for Correlation Clustering* (`arXiv:2503.00281`),
establishing that for any `0 < δ` and good-complete signed graph `H` with bad set `B`, there exists
a `B`-respecting refinement `OPT'` of an optimal `B`-respecting clustering `OPT` whose
non-singleton good-containing clusters are `δ`-clean and whose mistake count is at most
`(4 * (1 + δ) / δ ^ 2 + 1) * m_H(OPT)` (hence at most `(9 / δ ^ 2 + 1) * m_H(OPT)` for `δ ≤ 1`).

## Main results

* `Papers.arxiv_2503_00281.exists_deltaClean_clustering_sharp`: sharpened Lemma 2 giving the
  `(4 * (1 + δ) / δ ^ 2 + 1)` factor, refinement `OPT'.part v ⊆ OPT.part v`, and size dichotomy
  for the bad cluster.
* `Papers.arxiv_2503_00281.exists_deltaClean_clustering`: Lemma 2 (`lem:optprime`) with the
  paper's `(9 / δ ^ 2 + 1)` bound for `0 < δ ≤ 1`.
-/

public section

namespace Papers.arxiv_2503_00281

section SplitHelpers

variable {V : Type*} [DecidableEq V]

/-- The explicit finset of parts for `mkSplitPartition`. -/
private def mkSplitParts (B C₀ C : Finset V) : Finset (Finset V) :=
  let X := C₀ \ C
  let singleVerts := if B ⊆ X then X \ B else X
  let baseParts := singleVerts.image (fun v => ({v} : Finset V))
  let withB := if B ⊆ X ∧ B.Nonempty then insert B baseParts else baseParts
  if C.Nonempty then insert C withB else withB

/-- Build a `Finpartition C₀` consisting of an optional remaining cluster `C ⊆ C₀`, an optional
bad cluster `B` (when `B ⊆ C₀ \ C`), and singleton clusters for all other vertices in `C₀`. -/
private def mkSplitPartition (B C₀ C : Finset V) (hCC₀ : C ⊆ C₀)
    (_hB_case : Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) : Finpartition C₀ :=
  let X := C₀ \ C
  let singleVerts := if B ⊆ X then X \ B else X
  let baseParts := singleVerts.image (fun v => ({v} : Finset V))
  let withB := if B ⊆ X ∧ B.Nonempty then insert B baseParts else baseParts
  Finpartition.ofExistsUnique (mkSplitParts B C₀ C)
    (fun P hP => by
      have hbase_sub : ∀ Q ∈ baseParts, Q ⊆ C₀ := by
        intro Q hQ
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
        have hvX : v ∈ X := by
          by_cases hBX : B ⊆ X
          · simp only [singleVerts, hBX, ↓reduceIte] at hv
            exact (Finset.mem_sdiff.mp hv).1
          · simpa [singleVerts, hBX] using hv
        exact Finset.singleton_subset_iff.mpr (Finset.sdiff_subset hvX)
      have hwithB_sub : ∀ Q ∈ withB, Q ⊆ C₀ := by
        intro Q hQ
        by_cases hB : B ⊆ X ∧ B.Nonempty
        · simp only [withB, hB] at hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact hB.1.trans Finset.sdiff_subset
          · exact hbase_sub Q hQ'
        · simp only [withB, hB, ↓reduceIte] at hQ
          exact hbase_sub Q hQ
      by_cases hCne : C.Nonempty
      · simp only [mkSplitParts, hCne, ↓reduceIte] at hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hCC₀
        · exact hwithB_sub P hP'
      · simp only [mkSplitParts, hCne, ↓reduceIte] at hP
        exact hwithB_sub P hP)
    (fun v hv => by
      have hv_not_base : ∀ w ∈ singleVerts, w ∉ C := fun w hw => by
        have hwX : w ∈ X := by
          by_cases hBX : B ⊆ X
          · simp only [singleVerts, hBX, ↓reduceIte] at hw
            exact (Finset.mem_sdiff.mp hw).1
          · simpa [singleVerts, hBX] using hw
        exact (Finset.mem_sdiff.mp hwX).2
      by_cases hvC : v ∈ C
      · have hCne : C.Nonempty := ⟨v, hvC⟩
        refine ⟨C, ⟨by simp only [mkSplitParts, hCne, ↓reduceIte]; exact Finset.mem_insert_self _ _,
          hvC⟩, ?_⟩
        intro T ⟨hT, hvT⟩
        simp only [mkSplitParts, hCne, ↓reduceIte] at hT
        rcases Finset.mem_insert.mp hT with rfl | hTw
        · rfl
        · exfalso
          by_cases hB : B ⊆ C₀ \ C ∧ B.Nonempty
          · simp only [hB] at hTw
            rcases Finset.mem_insert.mp hTw with rfl | hTb
            · exact (Finset.mem_sdiff.mp (hB.1 hvT)).2 hvC
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hTb
              simp only [↓reduceIte, Finset.mem_sdiff] at hw
              exact hw.1.2 (Finset.mem_singleton.mp hvT ▸ hvC)
          · simp only [hB, ↓reduceIte] at hTw
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hTw
            exact hv_not_base w hw (Finset.mem_singleton.mp hvT ▸ hvC)
      · have hvX : v ∈ X := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
        by_cases hBv : B ⊆ X ∧ v ∈ B
        · have hBne : B.Nonempty := ⟨v, hBv.2⟩
          have hBcond : B ⊆ X ∧ B.Nonempty := ⟨hBv.1, hBne⟩
          have hBmem : B ∈ mkSplitParts B C₀ C := by
            have h1 : B ∈ withB := by
              simp only [withB, hBcond]; exact Finset.mem_insert_self _ _
            by_cases hCne : C.Nonempty
            · simp only [mkSplitParts, hCne, ↓reduceIte]; exact Finset.mem_insert_of_mem h1
            · simp only [mkSplitParts, hCne, ↓reduceIte]; exact h1
          refine ⟨B, ⟨hBmem, hBv.2⟩, ?_⟩
          intro T ⟨hT, hvT⟩
          have hTw : T ∈ withB := by
            by_cases hCne : C.Nonempty
            · simp only [mkSplitParts, hCne, ↓reduceIte] at hT
              exact (Finset.mem_insert.mp hT).resolve_left fun hTC => hvC (hTC ▸ hvT)
            · simp only [mkSplitParts, hCne, ↓reduceIte] at hT; exact hT
          simp only [withB, hBcond] at hTw
          rcases Finset.mem_insert.mp hTw with rfl | hTb
          · rfl
          · exfalso
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hTb
            have hvw : v = w := Finset.mem_singleton.mp hvT
            subst hvw
            simp only [singleVerts, hBv.1, ↓reduceIte, Finset.mem_sdiff] at hw
            exact hw.2 hBv.2
        · have hvS : v ∈ singleVerts := by
            by_cases hBX : B ⊆ X
            · simp only [singleVerts, hBX, ↓reduceIte, Finset.mem_sdiff]
              exact ⟨hvX, fun hvB => hBv ⟨hBX, hvB⟩⟩
            · simpa [singleVerts, hBX] using hvX
          have hvmem : ({v} : Finset V) ∈ mkSplitParts B C₀ C := by
            have h1 : ({v} : Finset V) ∈ baseParts := Finset.mem_image.mpr ⟨v, hvS, rfl⟩
            have h2 : ({v} : Finset V) ∈ withB := by
              by_cases hB : B ⊆ X ∧ B.Nonempty
              · simp only [withB, hB]; exact Finset.mem_insert_of_mem h1
              · simp only [withB, hB, ↓reduceIte]; exact h1
            by_cases hCne : C.Nonempty
            · simp only [mkSplitParts, hCne, ↓reduceIte]; exact Finset.mem_insert_of_mem h2
            · simp only [mkSplitParts, hCne, ↓reduceIte]; exact h2
          refine ⟨{v}, ⟨hvmem, Finset.mem_singleton_self v⟩, ?_⟩
          intro T ⟨hT, hvT⟩
          have hTw : T ∈ withB := by
            by_cases hCne : C.Nonempty
            · simp only [mkSplitParts, hCne, ↓reduceIte] at hT
              exact (Finset.mem_insert.mp hT).resolve_left fun hTC => hvC (hTC ▸ hvT)
            · simp only [mkSplitParts, hCne, ↓reduceIte] at hT; exact hT
          have hTb : T ∈ baseParts := by
            by_cases hB : B ⊆ X ∧ B.Nonempty
            · simp only [withB, hB] at hTw
              exact (Finset.mem_insert.mp hTw).resolve_left fun hTB => hBv ⟨hB.1, hTB ▸ hvT⟩
            · simp only [withB, hB, ↓reduceIte] at hTw; exact hTw
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hTb
          exact congrArg singleton (Finset.mem_singleton.mp hvT).symm)
    (by
      intro hemp
      have hne_base : ∅ ∉ baseParts := by
        intro h
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
        exact Finset.singleton_ne_empty v hv
      have hne_withB : ∅ ∉ withB := by
        by_cases hB : B ⊆ X ∧ B.Nonempty
        · simp only [withB, hB]
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hB.2.ne_empty h1.symm
          · exact hne_base h2
        · simp only [withB, hB, ↓reduceIte]; exact hne_base
      by_cases hCne : C.Nonempty
      · simp only [mkSplitParts, hCne, ↓reduceIte] at hemp
        exact (Finset.mem_insert.mp hemp).elim (fun h => hCne.ne_empty h.symm) hne_withB
      · simp only [mkSplitParts, hCne, ↓reduceIte] at hemp; exact hne_withB hemp)

private theorem mkSplitPartition_parts (B C₀ C : Finset V) (hCC₀ : C ⊆ C₀)
    (hB_case : Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) :
    (mkSplitPartition B C₀ C hCC₀ hB_case).parts = mkSplitParts B C₀ C := rfl

/-- Every part of `mkSplitPartition B C₀ C` with cardinality `≥ 2` and containing a good vertex
must equal `C`. -/
private theorem eq_of_mem_mkSplitPartition_nontrivial (B C₀ C : Finset V) (hCC₀ : C ⊆ C₀)
    (hB_case : Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) {P : Finset V}
    (hP : P ∈ (mkSplitPartition B C₀ C hCC₀ hB_case).parts)
    (hcard : 2 ≤ P.card) (hgood : (P \ B).Nonempty) : P = C := by
  rw [mkSplitPartition_parts] at hP
  have hnot_withB : ∀ hmem : P ∈ (if B ⊆ C₀ \ C ∧ B.Nonempty then
      insert B ((if B ⊆ C₀ \ C then (C₀ \ C) \ B else C₀ \ C).image (fun v => ({v} : Finset V)))
      else (if B ⊆ C₀ \ C then (C₀ \ C) \ B else C₀ \ C).image (fun v => ({v} : Finset V))),
      False := by
    intro hmem
    by_cases hB : B ⊆ C₀ \ C ∧ B.Nonempty
    · simp only [hB, ↓reduceIte] at hmem
      rcases Finset.mem_insert.mp hmem with rfl | hP''
      · obtain ⟨v, hv⟩ := hgood
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv).1
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hP''
        simp at hcard
    · simp only [hB, ↓reduceIte] at hmem
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
      simp at hcard
  by_cases hCne : C.Nonempty
  · simp only [mkSplitParts, hCne, ↓reduceIte] at hP
    rcases Finset.mem_insert.mp hP with rfl | hP'
    · rfl
    · exact False.elim (hnot_withB hP')
  · simp only [mkSplitParts, hCne, ↓reduceIte] at hP
    exact False.elim (hnot_withB hP)

/-- If `B ⊆ C₀` and `B.Nonempty`, then `mkSplitPartition B C₀ C` contains a part containing `B`:
either `C` (when `B ⊆ C`) or `B` itself (when `B ⊆ C₀ \ C`). -/
private theorem exists_badPart_mkSplitPartition (B C₀ C : Finset V) (hCC₀ : C ⊆ C₀)
    (hB_case : Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) (hBC₀ : B ⊆ C₀) (hBne : B.Nonempty) :
    ∃ P ∈ (mkSplitPartition B C₀ C hCC₀ hB_case).parts, B ⊆ P ∧ (P = B ∨ P = C) := by
  rcases hB_case with hdisj | hBC | hBX
  · exfalso
    obtain ⟨b, hb⟩ := hBne
    exact Finset.disjoint_left.mp hdisj (hBC₀ hb) hb
  · have hCne : C.Nonempty := hBne.mono hBC
    refine ⟨C, ?_, hBC, Or.inr rfl⟩
    rw [mkSplitPartition_parts]
    simp only [mkSplitParts, hCne, ↓reduceIte]
    exact Finset.mem_insert_self _ _
  · refine ⟨B, ?_, Finset.Subset.refl B, Or.inl rfl⟩
    have hBcond : B ⊆ C₀ \ C ∧ B.Nonempty := ⟨hBX, hBne⟩
    rw [mkSplitPartition_parts]
    by_cases hCne : C.Nonempty
    · simp only [mkSplitParts, hCne, hBcond, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · simp only [mkSplitParts, hCne, hBcond, ↓reduceIte]
      exact Finset.mem_insert_self _ _

end SplitHelpers

section Lemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of positive edges inside `C₀` whose endpoints lie in different parts of a sub-partition
`Q : Finpartition C₀`. -/
private def cutPosEdges (H : SignedGraph V) [DecidableRel H.pos.Adj] (C₀ : Finset V)
    (Q : Finpartition C₀) : ℕ :=
  ((H.posEdgesWithin C₀).filter fun e =>
    Sym2.lift ⟨fun u v => decide (Q.part u ≠ Q.part v), fun _ _ => by simp [ne_comm]⟩ e = true).card

/-- `cutPosEdges` is always bounded by `|C₀| * (|C₀| - 1) / 2`, hence `2 * cutPosEdges ≤ |C₀|^2`. -/
private theorem two_mul_cutPosEdges_le_sq (H : SignedGraph V) [DecidableRel H.pos.Adj]
    (C₀ : Finset V) (Q : Finpartition C₀) :
    2 * cutPosEdges H C₀ Q ≤ C₀.card * C₀.card := by
  have h1 : cutPosEdges H C₀ Q ≤ (H.posEdgesWithin C₀).card := Finset.card_filter_le _ _
  have h2 := H.two_mul_card_posEdgesWithin_le C₀
  have h3 : C₀.card * (C₀.card - 1) ≤ C₀.card * C₀.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- For `mkSplitPartition B C₀ C`, every cut positive edge inside `C₀` has at least one endpoint in
`X = C₀ \ C`, so `cutPosEdges ≤ |X| * |C₀|`. -/
private theorem cutPosEdges_mkSplitPartition_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    (B C₀ C : Finset V) (hCC₀ : C ⊆ C₀) (hB_case : Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) :
    cutPosEdges H C₀ (mkSplitPartition B C₀ C hCC₀ hB_case) ≤ (C₀ \ C).card * C₀.card := by
  let Q := mkSplitPartition B C₀ C hCC₀ hB_case
  have h2 : 2 * cutPosEdges H C₀ Q ≤ 2 * ((C₀ \ C).card * C₀.card) := by
    let E := (H.posEdgesWithin C₀).filter fun e =>
      Sym2.lift ⟨fun u v => decide (Q.part u ≠ Q.part v), fun _ _ => by simp [ne_comm]⟩ e = true
    let P := (C₀ ×ˢ C₀).filter fun p => H.pos.Adj p.1 p.2 ∧ Q.part p.1 ≠ Q.part p.2
    have hP_eq : P.card = 2 * E.card := by
      have hbi : P.card = ∑ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨u, v⟩
          simp only [P, E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
            SignedGraph.mem_posEdgesWithin, SimpleGraph.mem_edgeFinset]
          constructor
          · rintro ⟨⟨hu, hv⟩, hadj, hne⟩
            refine ⟨s(u, v), ⟨⟨hadj, fun w hw => ?_⟩, by simp [hne]⟩,
              ⟨⟨hu, hv⟩, hadj, hne⟩, rfl⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · rintro ⟨_, _, h, _⟩
            exact h
        · intro e₁ _ e₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact hne (hp₁.2.symm.trans hp₂.2)
      rw [hbi]
      have htwo : ∀ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [E, SignedGraph.mem_posEdgesWithin, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at he
          have hu : u ∈ C₀ := he.1.2 u (Sym2.mem_mk_left u v)
          have hv : v ∈ C₀ := he.1.2 v (Sym2.mem_mk_right u v)
          have hset : (P.filter fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [P, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨hu, hv⟩, he.1.1, he.2⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨hv, hu⟩, he.1.1.symm, he.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hset, Finset.card_pair]
          intro hpair
          exact he.1.1.ne (Prod.mk.inj hpair).1
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    have hP_sub : P ⊆ ((C₀ \ C) ×ˢ C₀) ∪ (C₀ ×ˢ (C₀ \ C)) := by
      intro ⟨u, v⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff]
      by_cases huC : u ∈ C
      · by_cases hvC : v ∈ C
        · exfalso
          have hCne : C.Nonempty := ⟨u, huC⟩
          have hCmem : C ∈ Q.parts := by
            rw [show Q = mkSplitPartition B C₀ C hCC₀ hB_case from rfl, mkSplitPartition_parts]
            simp only [mkSplitParts, hCne, ↓reduceIte]
            exact Finset.mem_insert_self _ _
          exact hp.2.2 ((Q.part_eq_of_mem hCmem huC).trans (Q.part_eq_of_mem hCmem hvC).symm)
        · exact Or.inr ⟨hp.1.1, hp.1.2, hvC⟩
      · exact Or.inl ⟨⟨hp.1.1, huC⟩, hp.1.2⟩
    have hP_le : P.card ≤ 2 * ((C₀ \ C).card * C₀.card) := by
      calc P.card
          ≤ (((C₀ \ C) ×ˢ C₀) ∪ (C₀ ×ˢ (C₀ \ C))).card := Finset.card_le_card hP_sub
        _ ≤ ((C₀ \ C) ×ˢ C₀).card + (C₀ ×ˢ (C₀ \ C)).card := Finset.card_union_le _ _
        _ = (C₀ \ C).card * C₀.card + C₀.card * (C₀ \ C).card := by
            rw [Finset.card_product, Finset.card_product]
        _ = 2 * ((C₀ \ C).card * C₀.card) := by ring
    change 2 * E.card ≤ 2 * ((C₀ \ C).card * C₀.card)
    omega
  change cutPosEdges H C₀ Q ≤ (C₀ \ C).card * C₀.card
  omega

/-- Inductive single-cluster cleaning step for Lemma 2 (`lem:optprime`). -/
private theorem exists_clean_split_of_cluster_aux (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C₀ : Finset V} {δ : ℝ}
    (hδ_pos : 0 < δ) {𝒪 : Clustering V} (hC₀ : C₀ ∈ 𝒪.parts)
    (hC₀B : Disjoint C₀ B ∨ B ⊆ C₀) :
    let α := δ / (2 * (1 + δ))
    ∀ (k : ℕ) (C : Finset V), C.card ≤ k →
      C ⊆ C₀ → (Disjoint C₀ B ∨ B ⊆ C ∨ B ⊆ C₀ \ C) →
        (((C₀ \ C).card : ℝ) < α * (C₀.card : ℝ)) →
        ((δ - α * (1 + δ)) * ((C₀ \ C).card : ℝ) * (C₀.card : ℝ) ≤
          ∑ v ∈ C₀ \ C, (H.vertexMistakes 𝒪 v : ℝ)) →
        ∃ Q : Finpartition C₀,
          (∀ P ∈ Q.parts, 2 ≤ P.card → (P \ B).Nonempty → H.IsDeltaClean δ B P) ∧
          (B ⊆ C₀ → B.Nonempty → ∃ P ∈ Q.parts, B ⊆ P ∧ (P = B ∨ C₀.card < 2 * P.card)) ∧
          ((cutPosEdges H C₀ Q : ℝ) ≤
            (2 * (1 + δ) / δ ^ 2) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ)) := by
  intro α k
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_half : α < 1 / 2 := by
    dsimp [α]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoeff : δ - α * (1 + δ) = δ / 2 := by
    dsimp [α]
    field_simp
    ring
  have hcoeff_pos : 0 < δ - α * (1 + δ) := by rw [hcoeff]; positivity
  have hprod : α * (δ - α * (1 + δ)) = δ ^ 2 / (4 * (1 + δ)) := by
    rw [hcoeff]
    dsimp [α]
    field_simp
    ring
  have h2div_le : 2 / δ ≤ 2 * (1 + δ) / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ_pos (by positivity)]
    nlinarith
  have hsum_mono : ∀ S ⊆ C₀,
      ∑ v ∈ S, (H.vertexMistakes 𝒪 v : ℝ) ≤ ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) :=
    fun S hS => Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => Nat.cast_nonneg _
  induction k with
  | zero =>
    intro C hC0 hCC₀ hB_case hXlt hXsum
    have hCe : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC0)
    subst hCe
    refine ⟨mkSplitPartition B C₀ ∅ hCC₀ hB_case, ?_, ?_, ?_⟩
    · intro P hP hcard hgood
      have hP0 := eq_of_mem_mkSplitPartition_nontrivial B C₀ ∅ hCC₀ hB_case hP hcard hgood
      subst hP0
      simp at hcard
    · intro hBC₀ hBne
      obtain ⟨P, hP, hBP, hPB | hPC⟩ :=
        exists_badPart_mkSplitPartition B C₀ ∅ hCC₀ hB_case hBC₀ hBne
      · exact ⟨P, hP, hBP, Or.inl hPB⟩
      · subst hPC; obtain ⟨b, hb⟩ := hBne; exact absurd (hBP hb) (Finset.notMem_empty _)
    · have hcut : (cutPosEdges H C₀ (mkSplitPartition B C₀ ∅ hCC₀ hB_case) : ℝ) ≤
          ((C₀ \ ∅).card : ℝ) * (C₀.card : ℝ) := by
        exact_mod_cast cutPosEdges_mkSplitPartition_le H B C₀ ∅ hCC₀ hB_case
      have hD := hsum_mono (C₀ \ ∅) Finset.sdiff_subset
      have hlin : ((C₀ \ ∅).card : ℝ) * (C₀.card : ℝ) ≤
          (2 / δ) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by
        rw [hcoeff] at hXsum
        have : (δ / 2) * (((C₀ \ ∅).card : ℝ) * (C₀.card : ℝ)) ≤
            ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 / δ)
        have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp
        nlinarith
      exact hcut.trans (hlin.trans (mul_le_mul_of_nonneg_right h2div_le
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
  | succ k ih =>
    intro C hCk hCC₀ hB_case hXlt hXsum
    let X := C₀ \ C
    have hXcard : X.card + C.card = C₀.card := Finset.card_sdiff_add_card_eq_card hCC₀
    have hdissolve : ∀ X' ⊆ C₀, α * (C₀.card : ℝ) ≤ (X'.card : ℝ) →
        (δ - α * (1 + δ)) * (X'.card : ℝ) * (C₀.card : ℝ) ≤
          ∑ v ∈ X', (H.vertexMistakes 𝒪 v : ℝ) →
        ∃ Q : Finpartition C₀,
          (∀ P ∈ Q.parts, 2 ≤ P.card → (P \ B).Nonempty → H.IsDeltaClean δ B P) ∧
          (B ⊆ C₀ → B.Nonempty → ∃ P ∈ Q.parts, B ⊆ P ∧ (P = B ∨ C₀.card < 2 * P.card)) ∧
          ((cutPosEdges H C₀ Q : ℝ) ≤
            (2 * (1 + δ) / δ ^ 2) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ)) := by
      intro X' hX'sub hX'ge hX'sum
      have hB0 : Disjoint C₀ B ∨ B ⊆ ∅ ∨ B ⊆ C₀ \ ∅ := by
        rcases hC₀B with hd | hBC₀
        · exact Or.inl hd
        · exact Or.inr (Or.inr (by simpa using hBC₀))
      refine ⟨mkSplitPartition B C₀ ∅ (Finset.empty_subset C₀) hB0, ?_, ?_, ?_⟩
      · intro P hP hcard hgood
        have hP0 := eq_of_mem_mkSplitPartition_nontrivial B C₀ ∅ (Finset.empty_subset C₀) hB0
          hP hcard hgood
        subst hP0; simp at hcard
      · intro hBC₀ hBne
        obtain ⟨P, hP, hBP, hPB | hPC⟩ :=
          exists_badPart_mkSplitPartition B C₀ ∅ (Finset.empty_subset C₀) hB0 hBC₀ hBne
        · exact ⟨P, hP, hBP, Or.inl hPB⟩
        · subst hPC; obtain ⟨b, hb⟩ := hBne; exact absurd (hBP hb) (Finset.notMem_empty _)
      · have h2cut : (2 : ℝ) * (cutPosEdges H C₀ (mkSplitPartition B C₀ ∅
            (Finset.empty_subset C₀) hB0) : ℝ) ≤ (C₀.card : ℝ) * (C₀.card : ℝ) := by
          exact_mod_cast two_mul_cutPosEdges_le_sq H C₀ _
        have hD : (δ ^ 2 / (4 * (1 + δ))) * ((C₀.card : ℝ) * (C₀.card : ℝ)) ≤
            ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by
          calc (δ ^ 2 / (4 * (1 + δ))) * ((C₀.card : ℝ) * (C₀.card : ℝ))
              = (δ - α * (1 + δ)) * (α * (C₀.card : ℝ)) * (C₀.card : ℝ) := by
                rw [← hprod]; ring
            _ ≤ (δ - α * (1 + δ)) * (X'.card : ℝ) * (C₀.card : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hX'ge hcoeff_pos.le
                exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
            _ ≤ ∑ v ∈ X', (H.vertexMistakes 𝒪 v : ℝ) := hX'sum
            _ ≤ ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := hsum_mono X' hX'sub
        have hmul := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (1 + δ) / δ ^ 2)
        have hcancel : (2 * (1 + δ) / δ ^ 2) * (δ ^ 2 / (4 * (1 + δ))) = 1 / 2 := by
          field_simp; ring
        have hhalf : (1 / 2 : ℝ) * ((C₀.card : ℝ) * (C₀.card : ℝ)) ≤
            (2 * (1 + δ) / δ ^ 2) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by
          rw [← mul_assoc, hcancel] at hmul
          exact hmul
        linarith
    by_cases hstop : H.IsDeltaClean δ B C ∨ C.card < 2 ∨ ¬ (C \ B).Nonempty
    · refine ⟨mkSplitPartition B C₀ C hCC₀ hB_case, ?_, ?_, ?_⟩
      · intro P hP hcard hgood
        have hPC := eq_of_mem_mkSplitPartition_nontrivial B C₀ C hCC₀ hB_case hP hcard hgood
        subst hPC
        rcases hstop with hclean | hlt | hng
        · exact hclean
        · omega
        · exact absurd hgood hng
      · intro hBC₀ hBne
        obtain ⟨P, hP, hBP, hPB | hPC⟩ :=
          exists_badPart_mkSplitPartition B C₀ C hCC₀ hB_case hBC₀ hBne
        · exact ⟨P, hP, hBP, Or.inl hPB⟩
        · refine ⟨P, hP, hBP, Or.inr ?_⟩
          rw [hPC]
          have hC₀pos : 0 < C₀.card := Finset.card_pos.mpr (hBne.mono hBC₀)
          have hXhalf : (X.card : ℝ) < (1 / 2 : ℝ) * (C₀.card : ℝ) :=
            hXlt.trans (mul_lt_mul_of_pos_right hα_lt_half (Nat.cast_pos.mpr hC₀pos))
          have hcast : (X.card : ℝ) + (C.card : ℝ) = (C₀.card : ℝ) := by exact_mod_cast hXcard
          have h2C : (C₀.card : ℝ) < 2 * (C.card : ℝ) := by linarith
          exact_mod_cast h2C
      · have hcut : (cutPosEdges H C₀ (mkSplitPartition B C₀ C hCC₀ hB_case) : ℝ) ≤
            (X.card : ℝ) * (C₀.card : ℝ) := by
          exact_mod_cast cutPosEdges_mkSplitPartition_le H B C₀ C hCC₀ hB_case
        have hD := hsum_mono X Finset.sdiff_subset
        have hlin : (X.card : ℝ) * (C₀.card : ℝ) ≤
            (2 / δ) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by
          rw [hcoeff] at hXsum
          have : (δ / 2) * ((X.card : ℝ) * (C₀.card : ℝ)) ≤
              ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 / δ)
          have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp
          nlinarith
        exact hcut.trans (hlin.trans (mul_le_mul_of_nonneg_right h2div_le
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    · push Not at hstop
      obtain ⟨hnot_clean, _, _⟩ := hstop
      by_cases hex_bad_v : ∃ v ∈ C \ B, ¬ H.IsDeltaGoodVertex δ C v
      · obtain ⟨v, hvCB, hvbad⟩ := hex_bad_v
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hvCB).1
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hvCB).2
        have hvC₀ : v ∈ C₀ := hCC₀ hvC
        have hvX : v ∉ X := fun h => (Finset.mem_sdiff.mp h).2 hvC
        have hmv : (δ - α * (1 + δ)) * (C₀.card : ℝ) ≤ (H.vertexMistakes 𝒪 v : ℝ) := by
          have hpartv : 𝒪.part v = C₀ := 𝒪.part_eq_of_mem hC₀ hvC₀
          have hneg_le : (H.negNeighbors v ∩ C).card ≤ (H.negNeighbors v ∩ 𝒪.part v).card := by
            rw [hpartv]
            exact Finset.card_le_card (Finset.inter_subset_inter_left hCC₀)
          have hpos_le : (H.posNeighbors v \ C).card ≤
              (H.posNeighbors v \ 𝒪.part v).card + X.card := by
            rw [hpartv]
            have hsub : H.posNeighbors v \ C ⊆ (H.posNeighbors v \ C₀) ∪ X := by
              intro w hw
              simp only [X, Finset.mem_union, Finset.mem_sdiff] at hw ⊢
              by_cases hwC₀ : w ∈ C₀
              · exact Or.inr ⟨hwC₀, hw.2⟩
              · exact Or.inl ⟨hw.1, hwC₀⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hvbad_or : δ * (C.card : ℝ) < ((H.negNeighbors v ∩ C).card : ℝ) ∨
              δ * (C.card : ℝ) < ((H.posNeighbors v \ C).card : ℝ) := by
            by_contra hboth
            push Not at hboth
            exact hvbad ⟨hboth.1, hboth.2⟩
          have hcastC : (X.card : ℝ) + (C.card : ℝ) = (C₀.card : ℝ) := by exact_mod_cast hXcard
          have hmv_def : (H.vertexMistakes 𝒪 v : ℝ) =
              ((H.negNeighbors v ∩ 𝒪.part v).card : ℝ) +
              ((H.posNeighbors v \ 𝒪.part v).card : ℝ) := by
            rw [H.vertexMistakes_eq_add 𝒪 v, Nat.cast_add]
          have hnegR : ((H.negNeighbors v ∩ C).card : ℝ) ≤
              ((H.negNeighbors v ∩ 𝒪.part v).card : ℝ) := by exact_mod_cast hneg_le
          have hposR : ((H.posNeighbors v \ C).card : ℝ) ≤
              ((H.posNeighbors v \ 𝒪.part v).card : ℝ) + (X.card : ℝ) := by exact_mod_cast hpos_le
          rcases hvbad_or with h1 | h2 <;> nlinarith
        let C' := C.erase v
        have hC'sub : C' ⊆ C₀ := (Finset.erase_subset v C).trans hCC₀
        have hX'eq : C₀ \ C' = insert v X := by
          ext w
          simp only [C', X, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hvw : w = v
          · subst hvw; simp [hvC₀]
          · simp [hvw]
        have hX'card : (C₀ \ C').card = X.card + 1 := by
          rw [hX'eq, Finset.card_insert_of_notMem hvX]
        have hX'sum : (δ - α * (1 + δ)) * ((C₀ \ C').card : ℝ) * (C₀.card : ℝ) ≤
            ∑ u ∈ C₀ \ C', (H.vertexMistakes 𝒪 u : ℝ) := by
          rw [hX'eq, Finset.sum_insert hvX, ← hX'eq, hX'card, Nat.cast_add, Nat.cast_one]
          linarith
        by_cases hX'lt : ((C₀ \ C').card : ℝ) < α * (C₀.card : ℝ)
        · have hC'k : C'.card ≤ k := by
            have hcard_er : C'.card = C.card - 1 := Finset.card_erase_of_mem hvC
            have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v, hvC⟩
            omega
          have hB_case' : Disjoint C₀ B ∨ B ⊆ C' ∨ B ⊆ C₀ \ C' := by
            rcases hB_case with hd | hBC | hBX
            · exact Or.inl hd
            · exact Or.inr (Or.inl (fun b hb => Finset.mem_erase.mpr
                ⟨fun h => hvB (h ▸ hb), hBC hb⟩))
            · exact Or.inr (Or.inr (hBX.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl C₀)
                (Finset.erase_subset v C))))
          exact ih C' hC'k hC'sub hB_case' hX'lt hX'sum
        · exact hdissolve (C₀ \ C') Finset.sdiff_subset (le_of_not_gt hX'lt) hX'sum
      · push Not at hex_bad_v
        have hBC : B ⊆ C := by
          rcases hB_case with hd | hBC | hBX
          · exfalso
            have hdisjCB : Disjoint C B := Finset.disjoint_of_subset_left hCC₀ hd
            exact hnot_clean ((H.isDeltaClean_iff δ B C).mpr (Or.inl ⟨hdisjCB, fun v hvC =>
              hex_bad_v v (Finset.mem_sdiff.mpr ⟨hvC, Finset.disjoint_left.mp hdisjCB hvC⟩)⟩))
          · exact hBC
          · exfalso
            have hdisjCB : Disjoint C B :=
              Finset.disjoint_left.mpr fun x hxC hxB => (Finset.mem_sdiff.mp (hBX hxB)).2 hxC
            exact hnot_clean ((H.isDeltaClean_iff δ B C).mpr (Or.inl ⟨hdisjCB, fun v hvC =>
              hex_bad_v v (Finset.mem_sdiff.mpr ⟨hvC, Finset.disjoint_left.mp hdisjCB hvC⟩)⟩))
        have hBbad : ¬ H.IsDeltaGoodBadSet δ B C :=
          fun hBg => hnot_clean ((H.isDeltaClean_iff δ B C).mpr (Or.inr ⟨hBC, hex_bad_v, hBg⟩))
        have hBne : B.Nonempty := by
          by_contra hBe
          rw [Finset.not_nonempty_iff_eq_empty] at hBe
          subst hBe
          exact hBbad ⟨by simp, by simp⟩
        have hdisjXB : Disjoint X B :=
          Finset.disjoint_left.mpr fun x hxX hxB => (Finset.mem_sdiff.mp hxX).2 (hBC hxB)
        have hmB : (δ - α * (1 + δ)) * (B.card : ℝ) * (C₀.card : ℝ) ≤
            ∑ b ∈ B, (H.vertexMistakes 𝒪 b : ℝ) := by
          have hneg_sum : (H.negEdgesBetween B (C \ B)).card ≤
              ∑ b ∈ B, (H.negNeighbors b ∩ 𝒪.part b).card := by
            rw [H.card_negEdgesBetween_eq_sum_left]
            refine Finset.sum_le_sum fun b hb => ?_
            rw [𝒪.part_eq_of_mem hC₀ (hCC₀ (hBC hb))]
            exact Finset.card_le_card
              (Finset.inter_subset_inter_left (Finset.sdiff_subset.trans hCC₀))
          have hpos_sum : (H.posEdgesBetween B ((Finset.univ \ C) \ B)).card ≤
              (∑ b ∈ B, (H.posNeighbors b \ 𝒪.part b).card) + B.card * X.card := by
            have hsub_set : (Finset.univ \ C) \ B ⊆ (Finset.univ \ C₀) ∪ X := by
              intro w hw
              simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
              by_cases hwC₀ : w ∈ C₀
              · exact Or.inr ⟨hwC₀, hw.1⟩
              · exact Or.inl hwC₀
            calc (H.posEdgesBetween B ((Finset.univ \ C) \ B)).card
                ≤ (H.posEdgesBetween B ((Finset.univ \ C₀) ∪ X)).card :=
                  H.card_posEdgesBetween_mono (Finset.Subset.refl B) hsub_set
              _ ≤ (H.posEdgesBetween B (Finset.univ \ C₀)).card +
                    (H.posEdgesBetween B X).card :=
                  H.card_posEdgesBetween_union_right_le B _ X
              _ ≤ (∑ b ∈ B, (H.posNeighbors b \ 𝒪.part b).card) + B.card * X.card := by
                  refine Nat.add_le_add ?_ (H.card_posEdgesBetween_le B X)
                  rw [H.card_posEdgesBetween_eq_sum_left]
                  refine Finset.sum_le_sum fun b hb => ?_
                  rw [𝒪.part_eq_of_mem hC₀ (hCC₀ (hBC hb))]
                  have heq : H.posNeighbors b ∩ (Finset.univ \ C₀) = H.posNeighbors b \ C₀ := by
                    ext w; simp [Finset.mem_inter, Finset.mem_sdiff]
                  rw [heq]
          have hsum_def : ∑ b ∈ B, (H.vertexMistakes 𝒪 b : ℝ) =
              (∑ b ∈ B, ((H.negNeighbors b ∩ 𝒪.part b).card : ℝ)) +
              (∑ b ∈ B, ((H.posNeighbors b \ 𝒪.part b).card : ℝ)) := by
            simp only [H.vertexMistakes_eq_add, Nat.cast_add, Finset.sum_add_distrib]
          have hnegR : ((H.negEdgesBetween B (C \ B)).card : ℝ) ≤
              ∑ b ∈ B, ((H.negNeighbors b ∩ 𝒪.part b).card : ℝ) := by exact_mod_cast hneg_sum
          have hposR : ((H.posEdgesBetween B ((Finset.univ \ C) \ B)).card : ℝ) ≤
              (∑ b ∈ B, ((H.posNeighbors b \ 𝒪.part b).card : ℝ)) +
                (B.card : ℝ) * (X.card : ℝ) := by exact_mod_cast hpos_sum
          have hcastC : (X.card : ℝ) + (C.card : ℝ) = (C₀.card : ℝ) := by exact_mod_cast hXcard
          have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
          have hBbad_or : δ * (B.card : ℝ) * (C.card : ℝ) <
                ((H.negEdgesBetween B (C \ B)).card : ℝ) ∨
              δ * (B.card : ℝ) * (C.card : ℝ) <
                ((H.posEdgesBetween B ((Finset.univ \ C) \ B)).card : ℝ) := by
            by_contra hboth
            push Not at hboth
            exact hBbad ⟨hboth.1, hboth.2⟩
          have hneg_nn : (0 : ℝ) ≤ ∑ b ∈ B, ((H.negNeighbors b ∩ 𝒪.part b).card : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hpos_nn : (0 : ℝ) ≤ ∑ b ∈ B, ((H.posNeighbors b \ 𝒪.part b).card : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hXlt' : (X.card : ℝ) < α * (C₀.card : ℝ) := hXlt
          have hBX_le : (B.card : ℝ) * (X.card : ℝ) ≤ (B.card : ℝ) * (α * (C₀.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hXlt'.le hBnn
          have hBC_eq : (B.card : ℝ) * (C.card : ℝ) =
              (B.card : ℝ) * (C₀.card : ℝ) - (B.card : ℝ) * (X.card : ℝ) := by
            nlinarith
          rcases hBbad_or with h1 | h2 <;> nlinarith
        let C' := C \ B
        have hC'sub : C' ⊆ C₀ := Finset.sdiff_subset.trans hCC₀
        have hX'eq : C₀ \ C' = X ∪ B := by
          ext w
          simp only [C', X, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hwC₀, hnot⟩
            by_cases hwC : w ∈ C
            · right; by_contra hwB; exact hnot ⟨hwC, hwB⟩
            · left; exact ⟨hwC₀, hwC⟩
          · rintro (⟨hwC₀, hwC⟩ | hwB)
            · exact ⟨hwC₀, fun h => hwC h.1⟩
            · exact ⟨hCC₀ (hBC hwB), fun h => h.2 hwB⟩
        have hX'card : (C₀ \ C').card = X.card + B.card := by
          rw [hX'eq, Finset.card_union_of_disjoint hdisjXB]
        have hX'sum : (δ - α * (1 + δ)) * ((C₀ \ C').card : ℝ) * (C₀.card : ℝ) ≤
            ∑ u ∈ C₀ \ C', (H.vertexMistakes 𝒪 u : ℝ) := by
          rw [hX'eq, Finset.sum_union hdisjXB, ← hX'eq, hX'card, Nat.cast_add]
          linarith
        by_cases hX'lt : ((C₀ \ C').card : ℝ) < α * (C₀.card : ℝ)
        · have hC'k : C'.card ≤ k := by
            have h1 : C'.card + B.card = C.card := Finset.card_sdiff_add_card_eq_card hBC
            have h2 : 0 < B.card := Finset.card_pos.mpr hBne
            omega
          have hB_case' : Disjoint C₀ B ∨ B ⊆ C' ∨ B ⊆ C₀ \ C' :=
            Or.inr (Or.inr (fun b hb => by rw [hX'eq]; exact Finset.mem_union_right _ hb))
          exact ih C' hC'k hC'sub hB_case' hX'lt hX'sum
        · exact hdissolve (C₀ \ C') Finset.sdiff_subset (le_of_not_gt hX'lt) hX'sum

/-- **Sharpened Lemma 2 (`lem:optprime`)**: for any `0 < δ` and signed graph `H` with bad set `B`,
there exists a `B`-respecting refinement `𝒪'` of an optimal `B`-respecting clustering `𝒪` such
that:
1. every non-singleton cluster `C ∈ 𝒪'.parts` containing at least one good vertex is `δ`-clean;
2. `m_H(𝒪') ≤ (4 * (1 + δ) / δ ^ 2 + 1) * m_H(OPT_B(H))`;
3. `𝒪'` refines `𝒪` (`∀ v, 𝒪'.part v ⊆ 𝒪.part v`);
4. for every `b ∈ B`, either `𝒪'.part b = B` or `2 * (𝒪'.part b).card > (𝒪.part b).card`. -/
theorem exists_deltaClean_clustering_sharp (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ 𝒪 𝒪' : Clustering V,
      IsRespecting B 𝒪 ∧
      H.mistakes 𝒪 = H.optMistakesRespecting B ∧
      IsRespecting B 𝒪' ∧
      (∀ C ∈ 𝒪'.parts, 2 ≤ C.card → (C \ B).Nonempty → H.IsDeltaClean δ B C) ∧
      (∀ v : V, 𝒪'.part v ⊆ 𝒪.part v) ∧
      (∀ b ∈ B, 𝒪'.part b = B ∨ (𝒪.part b).card < 2 * (𝒪'.part b).card) ∧
      ((H.mistakes 𝒪' : ℝ) ≤ (4 * (1 + δ) / δ ^ 2 + 1) * (H.optMistakesRespecting B : ℝ)) := by
  classical
  obtain ⟨𝒪, h𝒪_resp, h𝒪_opt⟩ := H.exists_optClusteringRespecting B
  have hpart_case : ∀ C₀ ∈ 𝒪.parts, Disjoint C₀ B ∨ B ⊆ C₀ := by
    intro C₀ hC₀
    by_cases hne : (C₀ ∩ B).Nonempty
    · right
      obtain ⟨b₀, hb₀⟩ := hne
      have hb₀C₀ : b₀ ∈ C₀ := (Finset.mem_inter.mp hb₀).1
      have hb₀B : b₀ ∈ B := (Finset.mem_inter.mp hb₀).2
      intro b hb
      have heq : 𝒪.part b = C₀ := (h𝒪_resp b hb b₀ hb₀B).trans (𝒪.part_eq_of_mem hC₀ hb₀C₀)
      exact heq ▸ 𝒪.mem_part (Finset.mem_univ b)
    · left
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  have hex_split : ∀ C₀ ∈ 𝒪.parts,
      ∃ Q : Finpartition C₀,
        (∀ P ∈ Q.parts, 2 ≤ P.card → (P \ B).Nonempty → H.IsDeltaClean δ B P) ∧
        (B ⊆ C₀ → B.Nonempty → ∃ P ∈ Q.parts, B ⊆ P ∧ (P = B ∨ C₀.card < 2 * P.card)) ∧
        ((cutPosEdges H C₀ Q : ℝ) ≤
          (2 * (1 + δ) / δ ^ 2) * ∑ v ∈ C₀, (H.vertexMistakes 𝒪 v : ℝ)) := by
    intro C₀ hC₀
    have hB_init : Disjoint C₀ B ∨ B ⊆ C₀ ∨ B ⊆ C₀ \ C₀ := by
      rcases hpart_case C₀ hC₀ with hd | hsub
      · exact Or.inl hd
      · exact Or.inr (Or.inl hsub)
    have hC₀_pos : 0 < C₀.card := Finset.card_pos.mpr (𝒪.nonempty_of_mem_parts hC₀)
    exact exists_clean_split_of_cluster_aux H hδ_pos hC₀ (hpart_case C₀ hC₀)
      C₀.card C₀ le_rfl (Finset.Subset.refl C₀) hB_init
      (by simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; positivity)
      (by simp)
  choose Q hQ_clean hQ_bad hQ_cut using hex_split
  let 𝒪' : Clustering V := 𝒪.bind Q
  have hpart_ref : ∀ v : V, 𝒪'.part v ⊆ 𝒪.part v := by
    intro v
    have hmem : 𝒪'.part v ∈ 𝒪'.parts := 𝒪'.part_mem.mpr (Finset.mem_univ v)
    rw [Finpartition.mem_bind] at hmem
    obtain ⟨C₀, hC₀, hPQ⟩ := hmem
    have hvC₀ : v ∈ C₀ := (Q C₀ hC₀).le hPQ (𝒪'.mem_part (Finset.mem_univ v))
    rw [𝒪.part_eq_of_mem hC₀ hvC₀]
    exact (Q C₀ hC₀).le hPQ
  have h𝒪'_bad : ∀ b ∈ B, 𝒪'.part b = B ∨ (𝒪.part b).card < 2 * (𝒪'.part b).card := by
    intro b hb
    have hBne : B.Nonempty := ⟨b, hb⟩
    have hC₀ : 𝒪.part b ∈ 𝒪.parts := 𝒪.part_mem.mpr (Finset.mem_univ b)
    have hBC₀ : B ⊆ 𝒪.part b := fun b' hb' =>
      (h𝒪_resp b' hb' b hb) ▸ 𝒪.mem_part (Finset.mem_univ b')
    obtain ⟨P, hP, hBP, hcase⟩ := hQ_bad (𝒪.part b) hC₀ hBC₀ hBne
    have hPmem : P ∈ 𝒪'.parts := Finpartition.mem_bind.mpr ⟨𝒪.part b, hC₀, hP⟩
    have hpart_eq : 𝒪'.part b = P := 𝒪'.part_eq_of_mem hPmem (hBP hb)
    rwa [hpart_eq]
  have h𝒪'_resp : IsRespecting B 𝒪' := by
    by_cases hBne : B.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hBne
      have hBne' : B.Nonempty := ⟨b₀, hb₀⟩
      have hC₀ : 𝒪.part b₀ ∈ 𝒪.parts := 𝒪.part_mem.mpr (Finset.mem_univ b₀)
      have hBC₀ : B ⊆ 𝒪.part b₀ := fun b' hb' =>
        (h𝒪_resp b' hb' b₀ hb₀) ▸ 𝒪.mem_part (Finset.mem_univ b')
      obtain ⟨P, hP, hBP, _⟩ := hQ_bad (𝒪.part b₀) hC₀ hBC₀ hBne'
      have hPmem : P ∈ 𝒪'.parts := Finpartition.mem_bind.mpr ⟨𝒪.part b₀, hC₀, hP⟩
      exact (isRespecting_iff_exists_subset hBne' 𝒪').mpr ⟨P, hPmem, hBP⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      subst hBne
      exact isRespecting_empty 𝒪'
  have hneg_le : H.negMistakes 𝒪' ≤ H.negMistakes 𝒪 := by
    rw [H.negMistakes_eq_card_filter 𝒪', H.negMistakes_eq_card_filter 𝒪]
    refine Finset.card_le_card fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq] at he ⊢
      refine ⟨he.1, ?_⟩
      have hv_in : v ∈ 𝒪'.part u := he.2 ▸ 𝒪'.mem_part (Finset.mem_univ v)
      have hv_in₀ : v ∈ 𝒪.part u := hpart_ref u hv_in
      exact ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).mp hv_in₀).symm
  have hpos_le : H.posMistakes 𝒪' ≤ H.posMistakes 𝒪 +
      ∑ C₀ ∈ 𝒪.parts.attach, cutPosEdges H C₀.1 (Q C₀.1 C₀.2) := by
    let E' := H.pos.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (𝒪'.part u ≠ 𝒪'.part v), fun _ _ => by simp [ne_comm]⟩ e = true
    let E₀ := H.pos.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (𝒪.part u ≠ 𝒪.part v), fun _ _ => by simp [ne_comm]⟩ e = true
    let EC (C₀ : {C // C ∈ 𝒪.parts}) := (H.posEdgesWithin C₀.1).filter fun e =>
      Sym2.lift ⟨fun u v => decide ((Q C₀.1 C₀.2).part u ≠ (Q C₀.1 C₀.2).part v),
        fun _ _ => by simp [ne_comm]⟩ e = true
    have hcov : E' ⊆ E₀ ∪ 𝒪.parts.attach.biUnion EC := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E', Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq] at he
        by_cases hsame : 𝒪.part u = 𝒪.part v
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
          let C₀ : {C // C ∈ 𝒪.parts} := ⟨𝒪.part u, 𝒪.part_mem.mpr (Finset.mem_univ u)⟩
          have huC₀ : u ∈ C₀.1 := 𝒪.mem_part (Finset.mem_univ u)
          have hvC₀ : v ∈ C₀.1 := by
            change v ∈ 𝒪.part u
            rw [hsame]
            exact 𝒪.mem_part (Finset.mem_univ v)
          refine ⟨C₀, Finset.mem_attach _ C₀, ?_⟩
          simp only [EC, SignedGraph.mem_posEdgesWithin, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
          refine ⟨⟨he.1, fun w hw => ?_⟩, ?_⟩
          · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · intro hQeq
            have hQu_mem : (Q C₀.1 C₀.2).part u ∈ 𝒪'.parts :=
              Finpartition.mem_bind.mpr ⟨C₀.1, C₀.2, (Q C₀.1 C₀.2).part_mem.mpr huC₀⟩
            have h1 : 𝒪'.part u = (Q C₀.1 C₀.2).part u :=
              𝒪'.part_eq_of_mem hQu_mem ((Q C₀.1 C₀.2).mem_part huC₀)
            have h2 : 𝒪'.part v = (Q C₀.1 C₀.2).part u :=
              𝒪'.part_eq_of_mem hQu_mem (hQeq ▸ (Q C₀.1 C₀.2).mem_part hvC₀)
            exact he.2 (h1.trans h2.symm)
        · refine Finset.mem_union_left _ ?_
          simp only [E₀, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq]
          exact ⟨he.1, hsame⟩
    calc H.posMistakes 𝒪'
        = E'.card := H.posMistakes_eq_card_filter 𝒪'
      _ ≤ (E₀ ∪ 𝒪.parts.attach.biUnion EC).card := Finset.card_le_card hcov
      _ ≤ E₀.card + (𝒪.parts.attach.biUnion EC).card := Finset.card_union_le _ _
      _ ≤ E₀.card + ∑ C₀ ∈ 𝒪.parts.attach, (EC C₀).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = H.posMistakes 𝒪 + ∑ C₀ ∈ 𝒪.parts.attach, cutPosEdges H C₀.1 (Q C₀.1 C₀.2) := by
          rw [H.posMistakes_eq_card_filter 𝒪]; rfl
  have hmist_le : (H.mistakes 𝒪' : ℝ) ≤
      (4 * (1 + δ) / δ ^ 2 + 1) * (H.optMistakesRespecting B : ℝ) := by
    have hsum_cut : (∑ C₀ ∈ 𝒪.parts.attach, (cutPosEdges H C₀.1 (Q C₀.1 C₀.2) : ℝ)) ≤
        (2 * (1 + δ) / δ ^ 2) * (2 * (H.mistakes 𝒪 : ℝ)) := by
      calc ∑ C₀ ∈ 𝒪.parts.attach, (cutPosEdges H C₀.1 (Q C₀.1 C₀.2) : ℝ)
          ≤ ∑ C₀ ∈ 𝒪.parts.attach,
              ((2 * (1 + δ) / δ ^ 2) * ∑ v ∈ C₀.1, (H.vertexMistakes 𝒪 v : ℝ)) :=
            Finset.sum_le_sum fun C₀ _ => hQ_cut C₀.1 C₀.2
        _ = (2 * (1 + δ) / δ ^ 2) *
              ∑ C₀ ∈ 𝒪.parts.attach, ∑ v ∈ C₀.1, (H.vertexMistakes 𝒪 v : ℝ) := by
            rw [← Finset.mul_sum]
        _ = (2 * (1 + δ) / δ ^ 2) * ∑ v : V, (H.vertexMistakes 𝒪 v : ℝ) := by
            congr 1
            rw [Finset.sum_attach 𝒪.parts (fun C => ∑ v ∈ C, (H.vertexMistakes 𝒪 v : ℝ)),
              ← sum_univ_eq_sum_parts 𝒪]
        _ = (2 * (1 + δ) / δ ^ 2) * (2 * (H.mistakes 𝒪 : ℝ)) := by
            congr 1
            have h2 := H.two_mul_mistakes_eq_sum_vertexMistakes 𝒪
            exact_mod_cast h2.symm
    have hm : (H.mistakes 𝒪' : ℝ) ≤ (H.mistakes 𝒪 : ℝ) +
        ∑ C₀ ∈ 𝒪.parts.attach, (cutPosEdges H C₀.1 (Q C₀.1 C₀.2) : ℝ) := by
      have hm_nat : H.mistakes 𝒪' ≤ H.mistakes 𝒪 +
          ∑ C₀ ∈ 𝒪.parts.attach, cutPosEdges H C₀.1 (Q C₀.1 C₀.2) := by
        rw [H.mistakes_eq_add 𝒪', H.mistakes_eq_add 𝒪]
        omega
      exact_mod_cast hm_nat
    rw [← h𝒪_opt]
    have hring : (2 * (1 + δ) / δ ^ 2) * (2 * (H.mistakes 𝒪 : ℝ)) =
        (4 * (1 + δ) / δ ^ 2) * (H.mistakes 𝒪 : ℝ) := by ring
    linarith
  refine ⟨𝒪, 𝒪', h𝒪_resp, h𝒪_opt, h𝒪'_resp, ?_, hpart_ref, h𝒪'_bad, hmist_le⟩
  intro C hC hcard hgood
  rw [Finpartition.mem_bind] at hC
  obtain ⟨C₀, hC₀, hCQ⟩ := hC
  exact hQ_clean C₀ hC₀ C hCQ hcard hgood

/-- **Lemma 2 (`lem:optprime`)** (`arXiv:2503.00281`, Section 3.2):
For `0 < δ ≤ 1`, there exists a `B`-respecting clustering `OPT'(ℍ)` in which every non-singleton
cluster containing at least one good vertex is `δ`-clean, and
`m_ℍ(OPT'(ℍ)) ≤ (9 / δ ^ 2 + 1) * m_ℍ(OPT(ℍ))`. -/
theorem exists_deltaClean_clustering (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ∃ 𝒪' : Clustering V,
      IsRespecting B 𝒪' ∧
      (∀ C ∈ 𝒪'.parts, 2 ≤ C.card → (C \ B).Nonempty → H.IsDeltaClean δ B C) ∧
      ((H.mistakes 𝒪' : ℝ) ≤ (9 / δ ^ 2 + 1) * (H.optMistakesRespecting B : ℝ)) := by
  obtain ⟨_, 𝒪', _, _, hresp, hclean, _, _, hbound⟩ :=
    exists_deltaClean_clustering_sharp H B hδ_pos
  refine ⟨𝒪', hresp, hclean, hbound.trans ?_⟩
  have hcoeff : 4 * (1 + δ) / δ ^ 2 + 1 ≤ 9 / δ ^ 2 + 1 := by
    have h1 : 4 * (1 + δ) ≤ 9 := by linarith
    have h2 : 4 * (1 + δ) / δ ^ 2 ≤ 9 / δ ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)

end Lemma2

end Papers.arxiv_2503_00281
