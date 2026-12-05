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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.RespectBlock
public import Papers.arxiv_2503_00281.ReduceGraph

import Papers.arxiv_2503_00281.ClusteringOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Repaired Algorithm `good_replace_bad`: Construction and Mistake Comparison (`arXiv:2503.00281`)

This module implements the repaired Step 1 graph `buildHatGraph` (using sharp flip counts
`⌊(l₃ - l₅) / 2⌋` and `⌊(l₄ - l₆) / 2⌋`), the clustering extension `extendHatClustering`, the
timed algorithm `goodReplaceBadTime`, and the exact mistake-comparison theorem
`mistakes_hat_compare`.

## Main definitions

* `Papers.arxiv_2503_00281.buildHatGraph`, `Papers.arxiv_2503_00281.subBplus`
* `Papers.arxiv_2503_00281.extendHatClustering`, `Papers.arxiv_2503_00281.goodReplaceBadTime`

## Main results

* `Papers.arxiv_2503_00281.buildHatGraph_isComplete`
* `Papers.arxiv_2503_00281.goodReplaceBadTime_time_le`,
  `Papers.arxiv_2503_00281.goodReplaceBadTime_isRespecting`
* `Papers.arxiv_2503_00281.mistakes_hat_compare`
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section GoodReplaceBad

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Subset of `H.negNeighbors v ∩ Bplus` flipped from negative to positive in repaired
`good_replace_bad` (cardinality `⌊(l₃ - l₅) / 2⌋` when `l₃ > l₅`, else `0`). -/
def flippedToPos (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B Bplus : Finset V) (v : V) : Finset V :=
  let l₃ := (H.posNeighbors v ∩ B).card
  let l₅ := (H.posNeighbors v ∩ Bplus).card
  if l₅ < l₃ then takeFirst (H.negNeighbors v ∩ Bplus) ((l₃ - l₅) / 2) else ∅

/-- Subset of `H.posNeighbors v ∩ Bplus` flipped from positive to negative in repaired
`good_replace_bad` (cardinality `⌊(l₄ - l₆) / 2⌋` when `l₃ ≤ l₅` and `l₄ > l₆`, else `0`). -/
def flippedToNeg (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B Bplus : Finset V) (v : V) : Finset V :=
  let l₃ := (H.posNeighbors v ∩ B).card
  let l₄ := (H.negNeighbors v ∩ B).card
  let l₅ := (H.posNeighbors v ∩ Bplus).card
  let l₆ := (H.negNeighbors v ∩ Bplus).card
  if ¬ (l₅ < l₃) ∧ l₆ < l₄ then takeFirst (H.posNeighbors v ∩ Bplus) ((l₄ - l₆) / 2) else ∅

/-- **Repaired Step 1 of Algorithm `good_replace_bad`** (`arXiv:2503.00281`, `main.tex:390-399`,
repaired with flip counts `⌊(l₃ - l₅) / 2⌋` and `⌊(l₄ - l₆) / 2⌋`):
constructs the complete signed graph `Ĥ` on vertex type `{v : V // v ∉ B}`. -/
def buildHatGraph (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B Bplus : Finset V) : SignedGraph {v : V // v ∉ B} where
  pos :=
    { Adj := fun u v =>
        (u.1 ∈ Bplus ∧ v.1 ∈ Bplus ∧ H.pos.Adj u.1 v.1) ∨
        (u.1 ∉ Bplus ∧ v.1 ∉ Bplus ∧ H.pos.Adj u.1 v.1) ∨
        (u.1 ∉ Bplus ∧ v.1 ∈ Bplus ∧
          ((H.pos.Adj u.1 v.1 ∧ v.1 ∉ flippedToNeg H B Bplus u.1) ∨
           v.1 ∈ flippedToPos H B Bplus u.1)) ∨
        (u.1 ∈ Bplus ∧ v.1 ∉ Bplus ∧
          ((H.pos.Adj v.1 u.1 ∧ u.1 ∉ flippedToNeg H B Bplus v.1) ∨
           u.1 ∈ flippedToPos H B Bplus v.1))
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hp⟩ | ⟨hu, hv, hp⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
        · exact Or.inl ⟨hv, hu, hp.symm⟩
        · exact Or.inr (Or.inl ⟨hv, hu, hp.symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, h⟩))⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        · exact hp.ne rfl
        · exact hp.ne rfl
        · exact hu hv
        · exact hv hu⟩ }
  neg :=
    { Adj := fun u v =>
        (u.1 ∈ Bplus ∧ v.1 ∈ Bplus ∧ H.neg.Adj u.1 v.1) ∨
        (u.1 ∉ Bplus ∧ v.1 ∉ Bplus ∧ H.neg.Adj u.1 v.1) ∨
        (u.1 ∉ Bplus ∧ v.1 ∈ Bplus ∧
          ((H.neg.Adj u.1 v.1 ∧ v.1 ∉ flippedToPos H B Bplus u.1) ∨
           v.1 ∈ flippedToNeg H B Bplus u.1)) ∨
        (u.1 ∈ Bplus ∧ v.1 ∉ Bplus ∧
          ((H.neg.Adj v.1 u.1 ∧ u.1 ∉ flippedToPos H B Bplus v.1) ∨
           u.1 ∈ flippedToNeg H B Bplus v.1))
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hn⟩ | ⟨hu, hv, hn⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
        · exact Or.inl ⟨hv, hu, hn.symm⟩
        · exact Or.inr (Or.inl ⟨hv, hu, hn.symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, h⟩))⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        · exact hn.ne rfl
        · exact hn.ne rfl
        · exact hu hv
        · exact hv hu⟩ }
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hp, hn⟩
    have hfl_pos : ∀ w z, z ∈ flippedToPos H B Bplus w → H.neg.Adj w z := fun w z hz => by
      dsimp only [flippedToPos] at hz
      split_ifs at hz
      · exact (H.mem_negNeighbors).mp (Finset.mem_inter.mp (takeFirst_subset _ _ hz)).1
      · exact absurd hz (Finset.notMem_empty _)
    have hfl_neg : ∀ w z, z ∈ flippedToNeg H B Bplus w → H.pos.Adj w z := fun w z hz => by
      dsimp only [flippedToNeg] at hz
      split_ifs at hz
      · exact (H.mem_posNeighbors).mp (Finset.mem_inter.mp (takeFirst_subset _ _ hz)).1
      · exact absurd hz (Finset.notMem_empty _)
    rcases hp with ⟨hu, hv, h1⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h1⟩
    · rcases hn with ⟨_, _, h2⟩ | ⟨hu', _, _⟩ | ⟨hu', _, _⟩ | ⟨_, hv', _⟩
      · exact H.not_neg_adj_of_pos h1 h2
      · exact hu' hu
      · exact hu' hu
      · exact hv' hv
    · rcases hn with ⟨hu', _, _⟩ | ⟨_, _, h2⟩ | ⟨_, hv', _⟩ | ⟨hu', _, _⟩
      · exact hu hu'
      · exact H.not_neg_adj_of_pos h1 h2
      · exact hv hv'
      · exact hu hu'
    · rcases hn with ⟨hu', _, _⟩ | ⟨_, hv', _⟩ | ⟨_, _, h2⟩ | ⟨hu', _, _⟩
      · exact hu hu'
      · exact hv' hv
      · rcases h1 with ⟨hp1, hnf⟩ | hfp
        · rcases h2 with ⟨hn2, _⟩ | hfn
          · exact H.not_neg_adj_of_pos hp1 hn2
          · exact hnf hfn
        · rcases h2 with ⟨_, hnp⟩ | hfn
          · exact hnp hfp
          · exact H.not_neg_adj_of_pos (hfl_neg u.1 v.1 hfn) (hfl_pos u.1 v.1 hfp)
      · exact hu hu'
    · rcases hn with ⟨_, hv', _⟩ | ⟨hu', _, _⟩ | ⟨hu', _, _⟩ | ⟨_, _, h2⟩
      · exact hv hv'
      · exact hu' hu
      · exact hu' hu
      · rcases h1 with ⟨hp1, hnf⟩ | hfp
        · rcases h2 with ⟨hn2, _⟩ | hfn
          · exact H.not_neg_adj_of_pos hp1 hn2
          · exact hnf hfn
        · rcases h2 with ⟨_, hnp⟩ | hfn
          · exact hnp hfp
          · exact H.not_neg_adj_of_pos (hfl_neg v.1 u.1 hfn) (hfl_pos v.1 u.1 hfp)

instance instDecidableRelBuildHatGraphPos (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B Bplus : Finset V) :
    DecidableRel (buildHatGraph H B Bplus).pos.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.1 ∈ Bplus ∧ v.1 ∈ Bplus ∧ H.pos.Adj u.1 v.1) ∨
    (u.1 ∉ Bplus ∧ v.1 ∉ Bplus ∧ H.pos.Adj u.1 v.1) ∨
    (u.1 ∉ Bplus ∧ v.1 ∈ Bplus ∧
      ((H.pos.Adj u.1 v.1 ∧ v.1 ∉ flippedToNeg H B Bplus u.1) ∨
       v.1 ∈ flippedToPos H B Bplus u.1)) ∨
    (u.1 ∈ Bplus ∧ v.1 ∉ Bplus ∧
      ((H.pos.Adj v.1 u.1 ∧ u.1 ∉ flippedToNeg H B Bplus v.1) ∨
       u.1 ∈ flippedToPos H B Bplus v.1))))

instance instDecidableRelBuildHatGraphNeg (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B Bplus : Finset V) :
    DecidableRel (buildHatGraph H B Bplus).neg.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.1 ∈ Bplus ∧ v.1 ∈ Bplus ∧ H.neg.Adj u.1 v.1) ∨
    (u.1 ∉ Bplus ∧ v.1 ∉ Bplus ∧ H.neg.Adj u.1 v.1) ∨
    (u.1 ∉ Bplus ∧ v.1 ∈ Bplus ∧
      ((H.neg.Adj u.1 v.1 ∧ v.1 ∉ flippedToPos H B Bplus u.1) ∨
       v.1 ∈ flippedToNeg H B Bplus u.1)) ∨
    (u.1 ∈ Bplus ∧ v.1 ∉ Bplus ∧
      ((H.neg.Adj v.1 u.1 ∧ u.1 ∉ flippedToPos H B Bplus v.1) ∨
       u.1 ∈ flippedToNeg H B Bplus v.1))))

theorem buildHatGraph_isComplete (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B Bplus : Finset V} (hH : H.IsGoodComplete B) :
    (buildHatGraph H B Bplus).IsComplete := by
  rw [SignedGraph.isComplete_iff]
  intro u v huv
  have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  rcases hH.good_adj u.1 v.1 u.2 v.2 hne with hp | hn
  · by_cases hu : u.1 ∈ Bplus <;> by_cases hv : v.1 ∈ Bplus
    · exact Or.inl (Or.inl ⟨hu, hv, hp⟩)
    · by_cases hfl : u.1 ∈ flippedToNeg H B Bplus v.1
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv, Or.inr hfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hu, hv, Or.inl ⟨hp.symm, hfl⟩⟩)))
    · by_cases hfl : v.1 ∈ flippedToNeg H B Bplus u.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv, Or.inr hfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hu, hv, Or.inl ⟨hp, hfl⟩⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨hu, hv, hp⟩))
  · by_cases hu : u.1 ∈ Bplus <;> by_cases hv : v.1 ∈ Bplus
    · exact Or.inr (Or.inl ⟨hu, hv, hn⟩)
    · by_cases hfl : u.1 ∈ flippedToPos H B Bplus v.1
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hu, hv, Or.inr hfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv, Or.inl ⟨hn.symm, hfl⟩⟩)))
    · by_cases hfl : v.1 ∈ flippedToPos H B Bplus u.1
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hu, hv, Or.inr hfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv, Or.inl ⟨hn, hfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv, hn⟩))

/-- The subset of `{v : V // v ∉ B}` corresponding to `Bplus` (when `Disjoint B Bplus`). -/
def subBplus (B Bplus : Finset V) : Finset {v : V // v ∉ B} :=
  Finset.univ.filter fun u => u.1 ∈ Bplus

/-- Extend a `subBplus B Bplus`-respecting clustering `𝒞_hat` of `{v // v ∉ B}` to a
`(B ∪ Bplus)`-respecting clustering of `V` by adding `B` to the cluster containing `Bplus`
(Step 3 of `good_replace_bad`). When `Bplus = ∅`, merges `B` as its own cluster. -/
def extendHatClustering (B Bplus : Finset V) (𝒞_hat : Clustering {v : V // v ∉ B}) :
    Clustering V :=
  if hBp : (subBplus B Bplus).Nonempty then
    let b0 := (subBplus B Bplus).min' hBp
    let P0 := 𝒞_hat.part b0
    let liftP (P : Finset {v : V // v ∉ B}) : Finset V :=
      P.map (Function.Embedding.subtype (· ∉ B))
    let allParts := insert (liftP P0 ∪ B) ((𝒞_hat.parts.erase P0).image liftP)
    Finpartition.ofExistsUnique allParts
      (fun _ _ => Finset.subset_univ _)
      (fun v _ => by
        by_cases hvB : v ∈ B
        · refine ⟨liftP P0 ∪ B, ⟨Finset.mem_insert_self _ _, Finset.mem_union_right _ hvB⟩, ?_⟩
          rintro Q ⟨hQ, hvQ⟩
          rcases Finset.mem_insert.mp hQ with rfl | hQo
          · rfl
          · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQo
            simp only [liftP, Finset.mem_map, Function.Embedding.coe_subtype] at hvQ
            obtain ⟨u, _, rfl⟩ := hvQ
            exact absurd hvB u.2
        · by_cases hvP0 : (⟨v, hvB⟩ : {x // x ∉ B}) ∈ P0
          · refine ⟨liftP P0 ∪ B, ⟨Finset.mem_insert_self _ _,
              Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨v, hvB⟩, hvP0, rfl⟩)⟩, ?_⟩
            rintro Q ⟨hQ, hvQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQo
            · rfl
            · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQo
              obtain ⟨u, huP, huv⟩ := Finset.mem_map.mp hvQ
              have hu_eq : u = ⟨v, hvB⟩ := Subtype.ext huv
              exact absurd (hu_eq ▸ huP)
                (Finset.disjoint_right.mp (𝒞_hat.disjoint (Finset.mem_erase.mp hP).2
                  (𝒞_hat.part_mem.mpr (Finset.mem_univ b0)) (Finset.mem_erase.mp hP).1) hvP0)
          · let vSub : {x : V // x ∉ B} := ⟨v, hvB⟩
            let Pv := 𝒞_hat.part vSub
            have hPv_mem : Pv ∈ 𝒞_hat.parts := 𝒞_hat.part_mem.mpr (Finset.mem_univ vSub)
            have hPv_ne : Pv ≠ P0 := fun h => hvP0 (h ▸ 𝒞_hat.mem_part (Finset.mem_univ vSub))
            have hv_in : v ∈ liftP Pv :=
              Finset.mem_map.mpr ⟨vSub, 𝒞_hat.mem_part (Finset.mem_univ vSub), rfl⟩
            refine ⟨liftP Pv, ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨Pv, Finset.mem_erase.mpr ⟨hPv_ne, hPv_mem⟩, rfl⟩), hv_in⟩, ?_⟩
            rintro Q ⟨hQ, hvQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQo
            · exfalso
              rcases Finset.mem_union.mp hvQ with h1 | h2
              · obtain ⟨u, huP0, huv⟩ := Finset.mem_map.mp h1
                have hu_eq : u = ⟨v, hvB⟩ := Subtype.ext huv
                exact hvP0 (hu_eq ▸ huP0)
              · exact hvB h2
            · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQo
              obtain ⟨u, huP, huv⟩ := Finset.mem_map.mp hvQ
              have hu_eq : u = vSub := Subtype.ext huv
              exact congrArg liftP
                (𝒞_hat.part_eq_of_mem (Finset.mem_erase.mp hP).2 (hu_eq ▸ huP)).symm)
      (fun hemp => by
        rcases Finset.mem_insert.mp hemp with h1 | h2
        · have hne : (liftP P0 ∪ B).Nonempty :=
            ⟨b0.1, Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨b0, 𝒞_hat.mem_part (Finset.mem_univ b0), rfl⟩)⟩
          exact hne.ne_empty h1.symm
        · obtain ⟨P, hP, hPe⟩ := Finset.mem_image.mp h2
          obtain ⟨u, huP⟩ := 𝒞_hat.nonempty_of_mem_parts (Finset.mem_erase.mp hP).2
          have : u.1 ∈ (∅ : Finset V) := hPe ▸ Finset.mem_map.mpr ⟨u, huP, rfl⟩
          exact Finset.notMem_empty _ this)
  else
    -- Fallback when `subBplus B Bplus = ∅`: lift `𝒞_hat` and merge `B`.
    let liftP (P : Finset {v : V // v ∉ B}) : Finset V :=
      P.map (Function.Embedding.subtype (· ∉ B))
    let baseParts := 𝒞_hat.parts.image liftP
    let allParts := if B.Nonempty then insert B baseParts else baseParts
    Finpartition.ofExistsUnique allParts
      (fun _ _ => Finset.subset_univ _)
      (fun v _ => by
        by_cases hvB : v ∈ B
        · have hBne : B.Nonempty := ⟨v, hvB⟩
          refine ⟨B, ⟨by simp only [allParts, hBne, ↓reduceIte]; exact Finset.mem_insert_self _ _,
            hvB⟩, ?_⟩
          rintro Q ⟨hQ, hvQ⟩
          simp only [allParts, hBne, ↓reduceIte] at hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQo
          · rfl
          · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQo
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hvQ
            exact absurd hvB u.2
        · let vSub : {x : V // x ∉ B} := ⟨v, hvB⟩
          let Pv := 𝒞_hat.part vSub
          have hPv_mem : Pv ∈ 𝒞_hat.parts := 𝒞_hat.part_mem.mpr (Finset.mem_univ vSub)
          have hv_in : v ∈ liftP Pv :=
            Finset.mem_map.mpr ⟨vSub, 𝒞_hat.mem_part (Finset.mem_univ vSub), rfl⟩
          have hmem : liftP Pv ∈ allParts := by
            have h1 : liftP Pv ∈ baseParts := Finset.mem_image.mpr ⟨Pv, hPv_mem, rfl⟩
            by_cases hBne : B.Nonempty
            · simp only [allParts, hBne, ↓reduceIte]; exact Finset.mem_insert_of_mem h1
            · simp only [allParts, hBne, ↓reduceIte]; exact h1
          refine ⟨liftP Pv, ⟨hmem, hv_in⟩, ?_⟩
          rintro Q ⟨hQ, hvQ⟩
          have hQo : Q ∈ baseParts := by
            by_cases hBne : B.Nonempty
            · simp only [allParts, hBne, ↓reduceIte] at hQ
              exact (Finset.mem_insert.mp hQ).resolve_left fun h => hvB (h ▸ hvQ)
            · simp only [allParts, hBne, ↓reduceIte] at hQ; exact hQ
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQo
          obtain ⟨u, huP, huv⟩ := Finset.mem_map.mp hvQ
          have hu_eq : u = vSub := Subtype.ext huv
          exact congrArg liftP (𝒞_hat.part_eq_of_mem hP (hu_eq ▸ huP)).symm)
      (fun hemp => by
        have hne_base : ∅ ∉ baseParts := by
          intro h
          obtain ⟨P, hP, hPe⟩ := Finset.mem_image.mp h
          obtain ⟨u, huP⟩ := 𝒞_hat.nonempty_of_mem_parts hP
          exact Finset.notMem_empty u.1 (hPe ▸ Finset.mem_map.mpr ⟨u, huP, rfl⟩)
        by_cases hBne : B.Nonempty
        · simp only [allParts, hBne, ↓reduceIte] at hemp
          exact (Finset.mem_insert.mp hemp).elim (fun h => hBne.ne_empty h.symm) hne_base
        · simp only [allParts, hBne, ↓reduceIte] at hemp; exact hne_base hemp)

/-- **Repaired Algorithm `good_replace_bad`** (`arXiv:2503.00281`, `main.tex:383-403`):
constructs the complete graph `Ĥ = buildHatGraph H B Bplus`, solves constrained complete-graph
correlation clustering on `Ĥ` keeping `Bplus` together, and extends the `Bplus`-cluster by `B`. -/
def goodReplaceBadTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B Bplus : Finset V) : TimeM ℕ (Clustering V) := do
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  let Hhat := buildHatGraph H B Bplus
  let 𝒞_hat ← constrainedCompleteClusterTime Hhat (subBplus B Bplus)
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  pure (extendHatClustering B Bplus 𝒞_hat)

theorem goodReplaceBadTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B Bplus : Finset V) :
    (goodReplaceBadTime H B Bplus).time ≤ 9 * (Fintype.card V + 1) ^ 5 := by
  simp only [goodReplaceBadTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set n := Fintype.card V
  have hsub := constrainedCompleteClusterTime_time_le (buildHatGraph H B Bplus) (subBplus B Bplus)
  have hcard : Fintype.card {v : V // v ∉ B} ≤ n := Fintype.card_subtype_le _
  have hpow5 : (Fintype.card {v : V // v ∉ B} + 1) ^ 5 ≤ (n + 1) ^ 5 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 5
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hsub' : (constrainedCompleteClusterTime (buildHatGraph H B Bplus) (subBplus B Bplus)).time ≤
      7 * (n + 1) ^ 5 := hsub.trans (Nat.mul_le_mul_left 7 hpow5)
  omega

theorem extendHatClustering_isRespecting (B Bplus : Finset V)
    (𝒞_hat : Clustering {v : V // v ∉ B})
    (hhat : IsRespecting (subBplus B Bplus) 𝒞_hat) :
    IsRespecting B (extendHatClustering B Bplus 𝒞_hat) := by
  unfold extendHatClustering
  by_cases hBp : (subBplus B Bplus).Nonempty
  · simp only [hBp, ↓reduceDIte]
    by_cases hBne : B.Nonempty
    · rw [isRespecting_iff_exists_subset hBne, Finpartition.ofExistsUnique_parts]
      exact ⟨_, Finset.mem_insert_self _ _, Finset.subset_union_right⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne; subst hBne; exact isRespecting_empty _
  · simp only [hBp, ↓reduceDIte]
    by_cases hBne : B.Nonempty
    · refine (isRespecting_iff_exists_subset hBne _).mpr ⟨B, ?_, Finset.Subset.refl B⟩
      rw [Finpartition.ofExistsUnique_parts]
      simp only [hBne, ↓reduceIte]
      exact Finset.mem_insert_self _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne; subst hBne; exact isRespecting_empty _

theorem goodReplaceBadTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B Bplus : Finset V) :
    IsRespecting B (goodReplaceBadTime H B Bplus).ret := by
  simp only [goodReplaceBadTime, TimeM.ret_bind, TimeM.ret_pure]
  exact extendHatClustering_isRespecting B Bplus _
    (constrainedCompleteClusterTime_isRespecting _ _)

/-- Exact neighborhood-count inequalities for each vertex `v ∈ V \ (B ∪ Bplus)` between `H` and
`buildHatGraph H B Bplus`. -/
private theorem hat_vertex_counts (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B Bplus : Finset V}
    (hH : H.IsReducedGraph B) (hdisj : Disjoint B Bplus) (hB_le : B.card ≤ Bplus.card)
    (v : {x : V // x ∉ B}) (hvBp : v.1 ∉ Bplus) :
    let Hhat := buildHatGraph H B Bplus
    let BpSub := subBplus B Bplus
    let l₃ := (H.posNeighbors v.1 ∩ B).card
    let l₄ := (H.negNeighbors v.1 ∩ B).card
    let l₅ := (H.posNeighbors v.1 ∩ Bplus).card
    let l₆ := (H.negNeighbors v.1 ∩ Bplus).card
    let l₅' := (Hhat.posNeighbors v ∩ BpSub).card
    let l₆' := (Hhat.negNeighbors v ∩ BpSub).card
    let a := min (l₃ + l₅) (l₄ + l₆)
    l₅' ≤ l₃ + l₅ ∧ l₆' ≤ l₄ + l₆ ∧ l₃ + l₅ ≤ 2 * l₅' + a ∧ l₄ + l₆ ≤ 2 * l₆' + a := by
  intro Hhat BpSub l₃ l₄ l₅ l₆ l₅' l₆' a
  -- First prove `l₅ + l₆ = Bplus.card`, `l₃ ≤ B.card`, `l₄ ≤ B.card`, and `l₃ = 0 ∨ l₄ = 0`.
  have hl56 : l₅ + l₆ = Bplus.card := by
    have hdisj_pn : Disjoint (H.posNeighbors v.1 ∩ Bplus) (H.negNeighbors v.1 ∩ Bplus) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact H.not_neg_adj_of_pos ((H.mem_posNeighbors).mp (Finset.mem_inter.mp hw1).1)
        ((H.mem_negNeighbors).mp (Finset.mem_inter.mp hw2).1)
    rw [← Finset.card_union_of_disjoint hdisj_pn]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_inter, SignedGraph.mem_posNeighbors,
      SignedGraph.mem_negNeighbors]
    constructor
    · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact hw
    · intro hw
      have hwB : w ∉ B := Finset.disjoint_right.mp hdisj hw
      have hvw : v.1 ≠ w := fun h => hvBp (h ▸ hw)
      rcases hH.goodComplete.good_adj v.1 w v.2 hwB hvw with hp | hn
      · exact Or.inl ⟨hp, hw⟩
      · exact Or.inr ⟨hn, hw⟩
  have hl3_le : l₃ ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hl4_le : l₄ ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hpure : l₃ = 0 ∨ l₄ = 0 := by
    rcases hH.pure_sign v.1 v.2 with hnp | hnn
    · left
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact hnp b (Finset.mem_inter.mp hb).2 ((H.mem_posNeighbors).mp (Finset.mem_inter.mp hb).1)
    · right
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact hnn b (Finset.mem_inter.mp hb).2 ((H.mem_negNeighbors).mp (Finset.mem_inter.mp hb).1)
  -- Express `l₅'` and `l₆'` in terms of `flippedToPos` and `flippedToNeg`.
  have hfl_pos_sub : flippedToPos H B Bplus v.1 ⊆ H.negNeighbors v.1 ∩ Bplus := by
    dsimp only [flippedToPos]; split_ifs
    · exact takeFirst_subset _ _
    · exact Finset.empty_subset _
  have hfl_neg_sub : flippedToNeg H B Bplus v.1 ⊆ H.posNeighbors v.1 ∩ Bplus := by
    dsimp only [flippedToNeg]; split_ifs
    · exact takeFirst_subset _ _
    · exact Finset.empty_subset _
  have hl5'_eq :
      l₅' = l₅ - (flippedToNeg H B Bplus v.1).card + (flippedToPos H B Bplus v.1).card := by
    have hbij : l₅' = (((H.posNeighbors v.1 ∩ Bplus) \ flippedToNeg H B Bplus v.1) ∪
        flippedToPos H B Bplus v.1).card := by
      refine Finset.card_bij (fun (u : {x // x ∉ B}) _ => u.1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors, BpSub, subBplus,
          Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu.1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hcase⟩ | ⟨h1, _, _⟩
        · exact absurd h1 hvBp
        · exact absurd hu.2 h2
        · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            SignedGraph.mem_posNeighbors]
          rcases hcase with ⟨hp, hnf⟩ | hfp
          · exact Or.inl ⟨⟨hp, hu.2⟩, hnf⟩
          · exact Or.inr hfp
        · exact absurd h1 hvBp
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro w hw
        have hwBp : w ∈ Bplus := by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
          · exact (Finset.mem_inter.mp (hfl_pos_sub h2)).2
        have hwB : w ∉ B := Finset.disjoint_right.mp hdisj hwBp
        refine ⟨⟨w, hwB⟩, ?_, rfl⟩
        simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors, BpSub, subBplus,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Or.inr (Or.inr (Or.inl ⟨hvBp, hwBp, ?_⟩)), hwBp⟩
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨(H.mem_posNeighbors).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1,
            (Finset.mem_sdiff.mp h1).2⟩
        · exact Or.inr h2
    have hdisj_u : Disjoint ((H.posNeighbors v.1 ∩ Bplus) \ flippedToNeg H B Bplus v.1)
        (flippedToPos H B Bplus v.1) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact H.not_neg_adj_of_pos
        ((H.mem_posNeighbors).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw1).1).1)
        ((H.mem_negNeighbors).mp (Finset.mem_inter.mp (hfl_pos_sub hw2)).1)
    rw [hbij, Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hfl_neg_sub]
  have hl6'_eq :
      l₆' = l₆ - (flippedToPos H B Bplus v.1).card + (flippedToNeg H B Bplus v.1).card := by
    have hbij : l₆' = (((H.negNeighbors v.1 ∩ Bplus) \ flippedToPos H B Bplus v.1) ∪
        flippedToNeg H B Bplus v.1).card := by
      refine Finset.card_bij (fun (u : {x // x ∉ B}) _ => u.1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, BpSub, subBplus,
          Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu.1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hcase⟩ | ⟨h1, _, _⟩
        · exact absurd h1 hvBp
        · exact absurd hu.2 h2
        · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
            SignedGraph.mem_negNeighbors]
          rcases hcase with ⟨hn, hnf⟩ | hfn
          · exact Or.inl ⟨⟨hn, hu.2⟩, hnf⟩
          · exact Or.inr hfn
        · exact absurd h1 hvBp
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro w hw
        have hwBp : w ∈ Bplus := by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
          · exact (Finset.mem_inter.mp (hfl_neg_sub h2)).2
        have hwB : w ∉ B := Finset.disjoint_right.mp hdisj hwBp
        refine ⟨⟨w, hwB⟩, ?_, rfl⟩
        simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, BpSub, subBplus,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Or.inr (Or.inr (Or.inl ⟨hvBp, hwBp, ?_⟩)), hwBp⟩
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨(H.mem_negNeighbors).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1,
            (Finset.mem_sdiff.mp h1).2⟩
        · exact Or.inr h2
    have hdisj_u : Disjoint ((H.negNeighbors v.1 ∩ Bplus) \ flippedToPos H B Bplus v.1)
        (flippedToNeg H B Bplus v.1) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact H.not_neg_adj_of_pos
        ((H.mem_posNeighbors).mp (Finset.mem_inter.mp (hfl_neg_sub hw2)).1)
        ((H.mem_negNeighbors).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw1).1).1)
    rw [hbij, Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hfl_pos_sub]
  by_cases h35 : l₅ < l₃
  · have hfp_card : (flippedToPos H B Bplus v.1).card = (l₃ - l₅) / 2 := by
      dsimp only [flippedToPos]
      simp only [show (H.posNeighbors v.1 ∩ Bplus).card < (H.posNeighbors v.1 ∩ B).card from h35,
        ↓reduceIte]
      exact card_takeFirst _ (by omega)
    have hfn_card : (flippedToNeg H B Bplus v.1).card = 0 := by
      dsimp only [flippedToNeg]
      simp [show (H.posNeighbors v.1 ∩ Bplus).card < (H.posNeighbors v.1 ∩ B).card from h35]
    rw [hfp_card, hfn_card] at hl5'_eq hl6'_eq
    have hl4_0 : l₄ = 0 := hpure.resolve_left (by omega)
    have ha_def : a = min (l₃ + l₅) (l₄ + l₆) := rfl
    omega
  · by_cases h46 : l₆ < l₄
    · have hfp_card : (flippedToPos H B Bplus v.1).card = 0 := by
        dsimp only [flippedToPos]
        simp [show ¬ (H.posNeighbors v.1 ∩ Bplus).card < (H.posNeighbors v.1 ∩ B).card from h35]
      have hfn_card : (flippedToNeg H B Bplus v.1).card = (l₄ - l₆) / 2 := by
        dsimp only [flippedToNeg]
        have hc : ¬ (H.posNeighbors v.1 ∩ Bplus).card < (H.posNeighbors v.1 ∩ B).card ∧
            (H.negNeighbors v.1 ∩ Bplus).card < (H.negNeighbors v.1 ∩ B).card := ⟨h35, h46⟩
        split_ifs
        exact card_takeFirst _ (by omega)
      rw [hfp_card, hfn_card] at hl5'_eq hl6'_eq
      have hl3_0 : l₃ = 0 := hpure.resolve_right (by omega)
      have ha_def : a = min (l₃ + l₅) (l₄ + l₆) := rfl
      omega
    · have hfp_card : (flippedToPos H B Bplus v.1).card = 0 := by
        dsimp only [flippedToPos]
        simp [show ¬ (H.posNeighbors v.1 ∩ Bplus).card < (H.posNeighbors v.1 ∩ B).card from h35]
      have hfn_card : (flippedToNeg H B Bplus v.1).card = 0 := by
        dsimp only [flippedToNeg]
        simp [show ¬ (H.negNeighbors v.1 ∩ Bplus).card < (H.negNeighbors v.1 ∩ B).card from h46]
      rw [hfp_card, hfn_card] at hl5'_eq hl6'_eq
      have ha_def : a = min (l₃ + l₅) (l₄ + l₆) := rfl
      omega

/-- Exact mistake comparison between `H` and `buildHatGraph H B Bplus` for any pair of matching
`(B ∪ Bplus)`-respecting clustering `𝒦` on `V` and `subBplus B Bplus`-respecting clustering
`𝒦_hat` on `{v // v ∉ B}`. -/
theorem mistakes_hat_compare (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B Bplus : Finset V}
    (hH : H.IsReducedGraph B) (hdisj : Disjoint B Bplus) (hB_le : B.card ≤ Bplus.card)
    (hBp_ne : Bplus.Nonempty)
    (𝒦 : Clustering V) (𝒦_hat : Clustering {v : V // v ∉ B})
    (h𝒦_resp : IsRespecting (B ∪ Bplus) 𝒦)
    (hagree : ∀ u v : {x : V // x ∉ B}, 𝒦.part u.1 = 𝒦.part v.1 ↔ 𝒦_hat.part u = 𝒦_hat.part v) :
    let Hhat := buildHatGraph H B Bplus
    let A := ∑ v ∈ Finset.univ \ (B ∪ Bplus),
      min ((H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card)
          ((H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card)
    let cBB := (H.negEdgesBetween B Bplus).card
    Hhat.mistakes 𝒦_hat + cBB ≤ H.mistakes 𝒦 ∧
    A + cBB ≤ H.mistakes 𝒦 ∧
    H.mistakes 𝒦 ≤ 2 * Hhat.mistakes 𝒦_hat + A + cBB := by
  intro Hhat A cBB
  obtain ⟨bp₀, hbp₀⟩ := hBp_ne
  have hbp₀B : bp₀ ∉ B := Finset.disjoint_right.mp hdisj hbp₀
  let bp₀Sub : {x : V // x ∉ B} := ⟨bp₀, hbp₀B⟩
  set C_BB := 𝒦.part bp₀
  set P_Bp := 𝒦_hat.part bp₀Sub
  have h𝒦_BB : ∀ x ∈ B ∪ Bplus, 𝒦.part x = C_BB := fun x hx =>
    h𝒦_resp x hx bp₀ (Finset.mem_union_right _ hbp₀)
  have h𝒦hat_Bp : ∀ x ∈ subBplus B Bplus, 𝒦_hat.part x = P_Bp := fun x hx =>
    (hagree x bp₀Sub).mp (h𝒦_BB x.1 (Finset.mem_union_right _ (Finset.mem_filter.mp hx).2))
  have hv_mem_iff : ∀ v : {x : V // x ∉ B}, v.1 ∈ C_BB ↔ v ∈ P_Bp := by
    intro v
    rw [𝒦.mem_part_iff_part_eq_part (Finset.mem_univ v.1) (Finset.mem_univ bp₀),
      𝒦_hat.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ bp₀Sub)]
    exact hagree v bp₀Sub
  -- Split edges of `H`: (i) inside `B ∪ Bplus`, (ii) crossing to `B ∪ Bplus`, (iii) inside `R`.
  set R := Finset.univ \ (B ∪ Bplus)
  set R_sub : Finset {x : V // x ∉ B} := Finset.univ \ subBplus B Bplus
  have hH_split : H.mistakes 𝒦 =
      (H.negEdgesWithin Bplus).card + cBB +
      (∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card
        else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) +
      (H.induceFinset R).mistakes (restrictClustering 𝒦 R) := by
    -- Positive mistakes of `H`: cross between `R \ C_BB` and `B ∪ Bplus` + inside `R`.
    have hpos : H.posMistakes 𝒦 =
        (∑ v ∈ R, if v ∈ C_BB then 0 else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) +
        (H.induceFinset R).posMistakes (restrictClustering 𝒦 R) := by
      rw [H.posMistakes_eq_card_filter 𝒦, SignedGraph.posMistakes_eq_card_filter]
      set E_all := H.pos.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (𝒦.part u ≠ 𝒦.part v),
          fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true
      set E_cross := E_all.filter fun e => ∃ b ∈ B ∪ Bplus, b ∈ e
      set E_R := E_all.filter fun e => ¬ (∃ b ∈ B ∪ Bplus, b ∈ e)
      have hsp : E_all.card = E_cross.card + E_R.card :=
        (card_filter_add_not _ _).symm
      have hcross : E_cross.card =
          ∑ v ∈ R, if v ∈ C_BB then 0 else
            (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card := by
        have hsum : (∑ v ∈ R, if v ∈ C_BB then 0 else
            (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) =
            (H.posEdgesBetween (R \ C_BB) (B ∪ Bplus)).card := by
          rw [H.card_posEdgesBetween_eq_sum_left,
            ← Finset.sum_filter_add_sum_filter_not R (· ∈ C_BB)]
          have h1 : ∑ x ∈ R.filter (· ∈ C_BB), (if x ∈ C_BB then 0 else
              (H.posNeighbors x ∩ B).card + (H.posNeighbors x ∩ Bplus).card) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have hset : R.filter (fun x => ¬ x ∈ C_BB) = R \ C_BB := by
            ext x; simp [Finset.mem_filter, Finset.mem_sdiff]
          rw [h1, zero_add, hset]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [(Finset.mem_sdiff.mp hx).2, ↓reduceIte]
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
            (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
        rw [hsum]
        refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
        · intro ⟨v, b⟩ hp
          simp only [SignedGraph.mem_posEdgesBetween, R, Finset.mem_sdiff, Finset.mem_univ,
            true_and] at hp
          simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq]
          refine ⟨⟨hp.2.2, fun h => hp.1.2 ?_⟩, ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
          have : v ∈ 𝒦.part v := 𝒦.mem_part (Finset.mem_univ v)
          rw [h, h𝒦_BB b hp.2.1] at this; exact this
        · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
          simp only [SignedGraph.mem_posEdgesBetween, R, Finset.mem_sdiff] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · rfl
          · dsimp only at h1; exact absurd (h1 ▸ hp₂.2.1) hp₁.1.1.2
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            obtain ⟨⟨hadj, hne⟩, ⟨b, hb, hbe⟩⟩ := he
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · rw [hbu] at hb
              have hvBB : v ∉ B ∪ Bplus := fun hv => hne ((h𝒦_BB u hb).trans (h𝒦_BB v hv).symm)
              have hvC : v ∉ C_BB := fun hv => hne ((h𝒦_BB u hb).trans
                ((𝒦.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ bp₀)).mp
                  hv).symm)
              refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [SignedGraph.mem_posEdgesBetween, R, Finset.mem_sdiff, Finset.mem_univ,
                true_and]
              exact ⟨⟨hvBB, hvC⟩, hb, hadj.symm⟩
            · rw [hbv] at hb
              have huBB : u ∉ B ∪ Bplus := fun hu => hne ((h𝒦_BB u hu).trans (h𝒦_BB v hb).symm)
              have huC : u ∉ C_BB := fun hu => hne
                (((𝒦.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ bp₀)).mp
                  hu).trans (h𝒦_BB v hb).symm)
              refine ⟨(u, v), ?_, rfl⟩
              simp only [SignedGraph.mem_posEdgesBetween, R, Finset.mem_sdiff, Finset.mem_univ,
                true_and]
              exact ⟨⟨huBB, huC⟩, hb, hadj⟩
      have hR_card : E_R.card =
          ((H.induceFinset R).pos.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v =>
              decide ((restrictClustering 𝒦 R).part u ≠ (restrictClustering 𝒦 R).part v),
              fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
        refine (Finset.card_bij (fun e _ => Sym2.map (fun x : {x // x ∈ R} => x.1) e)
          ?_ ?_ ?_).symm
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            change s(u.1, v.1) ∈ E_R
            simp only [E_R, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq]
            refine ⟨⟨he.1, fun h => he.2 ((restrictClustering_part_eq_iff _ _ u v).mpr h)⟩, ?_⟩
            rintro ⟨b, hb, hbe⟩
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · exact (Finset.mem_sdiff.mp u.2).2 (hbu ▸ hb)
            · exact (Finset.mem_sdiff.mp v.2).2 (hbv ▸ hb)
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_R, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            have hu : u ∈ R :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => he.2 ⟨u, h, Sym2.mem_mk_left u v⟩⟩
            have hv : v ∈ R :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => he.2 ⟨v, h, Sym2.mem_mk_right u v⟩⟩
            refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            exact ⟨he.1.1, fun h => he.1.2 ((restrictClustering_part_eq_iff _ _ _ _).mp h)⟩
      omega
    -- Negative mistakes of `H`: inside `Bplus`, `cBB`, cross, and inside `R`.
    have hneg : H.negMistakes 𝒦 =
        (H.negEdgesWithin Bplus).card + cBB +
        (∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card else 0) +
        (H.induceFinset R).negMistakes (restrictClustering 𝒦 R) := by
      rw [H.negMistakes_eq_card_filter 𝒦, SignedGraph.negMistakes_eq_card_filter]
      set E_all := H.neg.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (𝒦.part u = 𝒦.part v),
          fun _ _ => by dsimp only; simp only [eq_comm]⟩ e = true
      set E_inBB := E_all.filter fun e => ∀ w ∈ e, w ∈ B ∪ Bplus
      set E_rest := E_all.filter fun e => ¬ (∀ w ∈ e, w ∈ B ∪ Bplus)
      set E_cross := E_rest.filter fun e => ∃ b ∈ B ∪ Bplus, b ∈ e
      set E_R := E_rest.filter fun e => ¬ (∃ b ∈ B ∪ Bplus, b ∈ e)
      have hsp1 : E_all.card = E_inBB.card + E_rest.card :=
        (card_filter_add_not _ _).symm
      have hsp2 : E_rest.card = E_cross.card + E_R.card :=
        (card_filter_add_not _ _).symm
      have hinBB : E_inBB.card = (H.negEdgesWithin Bplus).card + cBB := by
        have h1 : E_inBB.card = (H.negEdgesWithin (B ∪ Bplus)).card := by
          congr 1; ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_inBB, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq, SignedGraph.mem_negEdgesWithin]
            constructor
            · rintro ⟨⟨hadj, _⟩, hmem⟩; exact ⟨hadj, hmem⟩
            · rintro ⟨hadj, hmem⟩
              exact ⟨⟨hadj, (h𝒦_BB u (hmem u (Sym2.mem_mk_left u v))).trans
                (h𝒦_BB v (hmem v (Sym2.mem_mk_right u v))).symm⟩, hmem⟩
        rw [h1, H.card_negEdgesWithin_split Finset.subset_union_left]
        have hdiff : (B ∪ Bplus) \ B = Bplus := Finset.union_sdiff_cancel_left hdisj
        have hB0 : (H.negEdgesWithin B).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
            exact H.not_neg_adj_of_pos (hH.goodComplete.bad_pos u (he.2 u (Sym2.mem_mk_left u v))
              v (he.2 v (Sym2.mem_mk_right u v)) he.1.ne) he.1
        rw [hdiff, hB0]
        omega
      have hcross : E_cross.card =
          ∑ v ∈ R, if v ∈ C_BB then
            (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card else 0 := by
        have hsum : (∑ v ∈ R, if v ∈ C_BB then
            (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card else 0) =
            (H.negEdgesBetween (R ∩ C_BB) (B ∪ Bplus)).card := by
          rw [H.card_negEdgesBetween_eq_sum_left,
            ← Finset.sum_filter_add_sum_filter_not R (· ∈ C_BB)]
          have h1 : ∑ x ∈ R.filter (fun x => ¬ x ∈ C_BB), (if x ∈ C_BB then
              (H.negNeighbors x ∩ B).card + (H.negNeighbors x ∩ Bplus).card else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have hset : R.filter (· ∈ C_BB) = R ∩ C_BB := by
            ext x; simp [Finset.mem_filter, Finset.mem_inter]
          rw [h1, add_zero, hset]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [(Finset.mem_inter.mp hx).2, ↓reduceIte]
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
            (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
        rw [hsum]
        refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
        · intro ⟨v, b⟩ hp
          simp only [SignedGraph.mem_negEdgesBetween, R, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp
          simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            Sym2.lift_mk, decide_eq_true_eq]
          refine ⟨⟨⟨hp.2.2, ((𝒦.mem_part_iff_part_eq_part (Finset.mem_univ v)
              (Finset.mem_univ bp₀)).mp hp.1.2).trans (h𝒦_BB b hp.2.1).symm⟩,
            fun hall => hp.1.1 (hall v (Sym2.mem_mk_left v b))⟩,
            ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
        · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
          simp only [SignedGraph.mem_negEdgesBetween, R, Finset.mem_inter,
            Finset.mem_sdiff] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · rfl
          · dsimp only at h1; exact absurd (h1 ▸ hp₂.2.1) hp₁.1.1.2
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            obtain ⟨⟨⟨hadj, hsame⟩, hnotall⟩, ⟨b, hb, hbe⟩⟩ := he
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · rw [hbu] at hb
              have hvBB : v ∉ B ∪ Bplus := by
                intro hvBB; apply hnotall; intro w hw
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
              have hvC : v ∈ C_BB := by
                have : v ∈ 𝒦.part v := 𝒦.mem_part (Finset.mem_univ v)
                rw [← hsame, h𝒦_BB u hb] at this; exact this
              refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [SignedGraph.mem_negEdgesBetween, R, Finset.mem_inter, Finset.mem_sdiff,
                Finset.mem_univ, true_and]
              exact ⟨⟨hvBB, hvC⟩, hb, hadj.symm⟩
            · rw [hbv] at hb
              have huBB : u ∉ B ∪ Bplus := by
                intro huBB; apply hnotall; intro w hw
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
              have huC : u ∈ C_BB := by
                have : u ∈ 𝒦.part u := 𝒦.mem_part (Finset.mem_univ u)
                rw [hsame, h𝒦_BB v hb] at this; exact this
              refine ⟨(u, v), ?_, rfl⟩
              simp only [SignedGraph.mem_negEdgesBetween, R, Finset.mem_inter, Finset.mem_sdiff,
                Finset.mem_univ, true_and]
              exact ⟨⟨huBB, huC⟩, hb, hadj⟩
      have hR_card : E_R.card =
          ((H.induceFinset R).neg.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v =>
              decide ((restrictClustering 𝒦 R).part u = (restrictClustering 𝒦 R).part v),
              fun _ _ => by dsimp only; simp only [eq_comm]⟩ e = true).card := by
        refine (Finset.card_bij (fun e _ => Sym2.map (fun x : {x // x ∈ R} => x.1) e)
          ?_ ?_ ?_).symm
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            change s(u.1, v.1) ∈ E_R
            simp only [E_R, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq]
            refine ⟨⟨⟨he.1, (restrictClustering_part_eq_iff _ _ u v).mp he.2⟩,
              fun hall => (Finset.mem_sdiff.mp u.2).2 (hall u.1 (Sym2.mem_mk_left u.1 v.1))⟩, ?_⟩
            rintro ⟨b, hb, hbe⟩
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · exact (Finset.mem_sdiff.mp u.2).2 (hbu ▸ hb)
            · exact (Finset.mem_sdiff.mp v.2).2 (hbv ▸ hb)
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_R, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            have hu : u ∈ R :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => he.2 ⟨u, h, Sym2.mem_mk_left u v⟩⟩
            have hv : v ∈ R :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => he.2 ⟨v, h, Sym2.mem_mk_right u v⟩⟩
            refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            exact ⟨he.1.1.1, (restrictClustering_part_eq_iff _ _ _ _).mpr he.1.1.2⟩
      omega
    rw [H.mistakes_eq_add 𝒦, SignedGraph.mistakes_eq_add, hpos, hneg]
    have hsum_comb :
        (∑ v ∈ R, if v ∈ C_BB then 0 else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) +
        (∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card else 0) =
        ∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card
        else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    omega
  -- Now decompose `Hhat.mistakes 𝒦_hat` in the exact same way!
  have hHat_split : Hhat.mistakes 𝒦_hat =
      (H.negEdgesWithin Bplus).card +
      (∑ v ∈ R_sub, if v ∈ P_Bp then
          (Hhat.negNeighbors v ∩ subBplus B Bplus).card
        else
          (Hhat.posNeighbors v ∩ subBplus B Bplus).card) +
      (H.induceFinset R).mistakes (restrictClustering 𝒦 R) := by
    have hpos : Hhat.posMistakes 𝒦_hat =
        (∑ v ∈ R_sub, if v ∈ P_Bp then 0 else (Hhat.posNeighbors v ∩ subBplus B Bplus).card) +
        (H.induceFinset R).posMistakes (restrictClustering 𝒦 R) := by
      rw [Hhat.posMistakes_eq_card_filter 𝒦_hat, SignedGraph.posMistakes_eq_card_filter]
      set E_all := Hhat.pos.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (𝒦_hat.part u ≠ 𝒦_hat.part v),
          fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true
      set E_cross := E_all.filter fun e => ∃ b ∈ subBplus B Bplus, b ∈ e
      set E_R := E_all.filter fun e => ¬ (∃ b ∈ subBplus B Bplus, b ∈ e)
      have hsp : E_all.card = E_cross.card + E_R.card :=
        (card_filter_add_not _ _).symm
      have hcross : E_cross.card =
          ∑ v ∈ R_sub, if v ∈ P_Bp then 0 else (Hhat.posNeighbors v ∩ subBplus B Bplus).card := by
        have hsum : (∑ v ∈ R_sub,
            if v ∈ P_Bp then 0 else (Hhat.posNeighbors v ∩ subBplus B Bplus).card) =
            (Hhat.posEdgesBetween (R_sub \ P_Bp) (subBplus B Bplus)).card := by
          rw [Hhat.card_posEdgesBetween_eq_sum_left,
            ← Finset.sum_filter_add_sum_filter_not R_sub (· ∈ P_Bp)]
          have h1 : ∑ x ∈ R_sub.filter (· ∈ P_Bp),
              (if x ∈ P_Bp then 0 else (Hhat.posNeighbors x ∩ subBplus B Bplus).card) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have hset : R_sub.filter (fun x => ¬ x ∈ P_Bp) = R_sub \ P_Bp := by
            ext x; simp [Finset.mem_filter, Finset.mem_sdiff]
          rw [h1, zero_add, hset]
          exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
        rw [hsum]
        refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
        · intro ⟨v, b⟩ hp
          simp only [SignedGraph.mem_posEdgesBetween, R_sub, Finset.mem_sdiff, Finset.mem_univ,
            true_and] at hp
          simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq]
          refine ⟨⟨hp.2.2, fun h => hp.1.2 ?_⟩, ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
          have : v ∈ 𝒦_hat.part v := 𝒦_hat.mem_part (Finset.mem_univ v)
          rw [h, h𝒦hat_Bp b hp.2.1] at this; exact this
        · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
          simp only [SignedGraph.mem_posEdgesBetween, R_sub, Finset.mem_sdiff] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · rfl
          · dsimp only at h1; exact absurd (h1 ▸ hp₂.2.1) hp₁.1.1.2
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            obtain ⟨⟨hadj, hne⟩, ⟨b, hb, hbe⟩⟩ := he
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · rw [hbu] at hb
              have hvBp : v ∉ subBplus B Bplus := fun hv =>
                hne ((h𝒦hat_Bp u hb).trans (h𝒦hat_Bp v hv).symm)
              have hvP : v ∉ P_Bp := fun hv => hne ((h𝒦hat_Bp u hb).trans
                ((𝒦_hat.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ bp₀Sub)).mp
                  hv).symm)
              refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [SignedGraph.mem_posEdgesBetween, R_sub, Finset.mem_sdiff, Finset.mem_univ,
                true_and]
              exact ⟨⟨hvBp, hvP⟩, hb, hadj.symm⟩
            · rw [hbv] at hb
              have huBp : u ∉ subBplus B Bplus := fun hu =>
                hne ((h𝒦hat_Bp u hu).trans (h𝒦hat_Bp v hb).symm)
              have huP : u ∉ P_Bp := fun hu => hne
                (((𝒦_hat.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ bp₀Sub)).mp
                  hu).trans (h𝒦hat_Bp v hb).symm)
              refine ⟨(u, v), ?_, rfl⟩
              simp only [SignedGraph.mem_posEdgesBetween, R_sub, Finset.mem_sdiff, Finset.mem_univ,
                true_and]
              exact ⟨⟨huBp, huP⟩, hb, hadj⟩
      have hR_card : E_R.card =
          ((H.induceFinset R).pos.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v =>
              decide ((restrictClustering 𝒦 R).part u ≠ (restrictClustering 𝒦 R).part v),
              fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
        let emb : {x // x ∈ R} → {x : V // x ∉ B} := fun x =>
          ⟨x.1, fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_left _ h)⟩
        refine (Finset.card_bij (fun e _ => Sym2.map emb e) ?_ ?_ ?_).symm
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            have huBp : u.1 ∉ Bplus := fun h =>
              (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_right _ h)
            have hvBp : v.1 ∉ Bplus := fun h =>
              (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_right _ h)
            change s(emb u, emb v) ∈ E_R
            simp only [E_R, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq]
            refine ⟨⟨Or.inr (Or.inl ⟨huBp, hvBp, he.1⟩), fun h => he.2
              ((restrictClustering_part_eq_iff _ _ u v).mpr ((hagree (emb u) (emb v)).mpr h))⟩, ?_⟩
            rintro ⟨b, hb, hbe⟩
            have hbBp : b.1 ∈ Bplus := (Finset.mem_filter.mp hb).2
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · exact huBp (congrArg Subtype.val hbu ▸ hbBp)
            · exact hvBp (congrArg Subtype.val hbv ▸ hbBp)
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              change s(emb u₁, emb v₁) = s(emb u₂, emb v₂) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h1),
                  Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h1),
                  Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h2)⟩
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_R, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            have huBp : u.1 ∉ Bplus := fun h =>
              he.2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩, Sym2.mem_mk_left u v⟩
            have hvBp : v.1 ∉ Bplus := fun h =>
              he.2 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩, Sym2.mem_mk_right u v⟩
            have huR : u.1 ∈ R := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ u.1, fun h => (Finset.mem_union.mp h).elim u.2 huBp⟩
            have hvR : v.1 ∈ R := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ v.1, fun h => (Finset.mem_union.mp h).elim v.2 hvBp⟩
            have hposH : H.pos.Adj u.1 v.1 := by
              rcases he.1.1 with ⟨h1, _, _⟩ | ⟨_, _, hp⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
              · exact absurd h1 huBp
              · exact hp
              · exact absurd h2 hvBp
              · exact absurd h1 huBp
            refine ⟨s(⟨u.1, huR⟩, ⟨v.1, hvR⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            exact ⟨hposH, fun h => he.1.2 ((hagree u v).mp
              ((restrictClustering_part_eq_iff _ _ _ _).mp h))⟩
      omega
    have hneg : Hhat.negMistakes 𝒦_hat =
        (H.negEdgesWithin Bplus).card +
        (∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card else 0) +
        (H.induceFinset R).negMistakes (restrictClustering 𝒦 R) := by
      rw [Hhat.negMistakes_eq_card_filter 𝒦_hat, SignedGraph.negMistakes_eq_card_filter]
      set E_all := Hhat.neg.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (𝒦_hat.part u = 𝒦_hat.part v),
          fun _ _ => by dsimp only; simp only [eq_comm]⟩ e = true
      set E_inBp := E_all.filter fun e => ∀ w ∈ e, w ∈ subBplus B Bplus
      set E_rest := E_all.filter fun e => ¬ (∀ w ∈ e, w ∈ subBplus B Bplus)
      set E_cross := E_rest.filter fun e => ∃ b ∈ subBplus B Bplus, b ∈ e
      set E_R := E_rest.filter fun e => ¬ (∃ b ∈ subBplus B Bplus, b ∈ e)
      have hsp1 : E_all.card = E_inBp.card + E_rest.card :=
        (card_filter_add_not _ _).symm
      have hsp2 : E_rest.card = E_cross.card + E_R.card :=
        (card_filter_add_not _ _).symm
      have hinBp : E_inBp.card = (H.negEdgesWithin Bplus).card := by
        refine Finset.card_bij (fun e _ => Sym2.map (fun x : {x // x ∉ B} => x.1) e) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_inBp, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            have huBp : u.1 ∈ Bplus := (Finset.mem_filter.mp (he.2 u (Sym2.mem_mk_left u v))).2
            have hvBp : v.1 ∈ Bplus := (Finset.mem_filter.mp (he.2 v (Sym2.mem_mk_right u v))).2
            have hnH : H.neg.Adj u.1 v.1 := by
              rcases he.1.1 with ⟨_, _, hn⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
              · exact hn
              · exact absurd huBp h1
              · exact absurd huBp h1
              · exact absurd hvBp h2
            simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset]
            refine ⟨hnH, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with hwu | hwv
            · exact hwu ▸ huBp
            · exact hwv ▸ hvBp
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
            have huBp := he.2 u (Sym2.mem_mk_left u v)
            have hvBp := he.2 v (Sym2.mem_mk_right u v)
            let u' : {x : V // x ∉ B} := ⟨u, Finset.disjoint_right.mp hdisj huBp⟩
            let v' : {x : V // x ∉ B} := ⟨v, Finset.disjoint_right.mp hdisj hvBp⟩
            refine ⟨s(u', v'), ?_, rfl⟩
            simp only [E_inBp, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            refine ⟨⟨Or.inl ⟨huBp, hvBp, he.1⟩,
              (h𝒦hat_Bp u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huBp⟩)).trans
                (h𝒦hat_Bp v' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvBp⟩)).symm⟩,
              fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huBp⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvBp⟩
      have hcross : E_cross.card =
          ∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card else 0 := by
        have hsum : (∑ v ∈ R_sub,
            if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card else 0) =
            (Hhat.negEdgesBetween (R_sub ∩ P_Bp) (subBplus B Bplus)).card := by
          rw [Hhat.card_negEdgesBetween_eq_sum_left,
            ← Finset.sum_filter_add_sum_filter_not R_sub (· ∈ P_Bp)]
          have h1 : ∑ x ∈ R_sub.filter (fun x => ¬ x ∈ P_Bp),
              (if x ∈ P_Bp then (Hhat.negNeighbors x ∩ subBplus B Bplus).card else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have hset : R_sub.filter (· ∈ P_Bp) = R_sub ∩ P_Bp := by
            ext x; simp [Finset.mem_filter, Finset.mem_inter]
          rw [h1, add_zero, hset]
          exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_inter.mp hx).2]
        rw [hsum]
        refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
        · intro ⟨v, b⟩ hp
          simp only [SignedGraph.mem_negEdgesBetween, R_sub, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp
          simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            Sym2.lift_mk, decide_eq_true_eq]
          refine ⟨⟨⟨hp.2.2, ((𝒦_hat.mem_part_iff_part_eq_part (Finset.mem_univ v)
              (Finset.mem_univ bp₀Sub)).mp hp.1.2).trans (h𝒦hat_Bp b hp.2.1).symm⟩,
            fun hall => hp.1.1 (hall v (Sym2.mem_mk_left v b))⟩,
            ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
        · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
          simp only [SignedGraph.mem_negEdgesBetween, R_sub, Finset.mem_inter,
            Finset.mem_sdiff] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · rfl
          · dsimp only at h1; exact absurd (h1 ▸ hp₂.2.1) hp₁.1.1.2
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            obtain ⟨⟨⟨hadj, hsame⟩, hnotall⟩, ⟨b, hb, hbe⟩⟩ := he
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · rw [hbu] at hb
              have hvBp : v ∉ subBplus B Bplus := by
                intro hvBp; apply hnotall; intro w hw
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
              have hvP : v ∈ P_Bp := by
                have : v ∈ 𝒦_hat.part v := 𝒦_hat.mem_part (Finset.mem_univ v)
                rw [← hsame, h𝒦hat_Bp u hb] at this; exact this
              refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [SignedGraph.mem_negEdgesBetween, R_sub, Finset.mem_inter, Finset.mem_sdiff,
                Finset.mem_univ, true_and]
              exact ⟨⟨hvBp, hvP⟩, hb, hadj.symm⟩
            · rw [hbv] at hb
              have huBp : u ∉ subBplus B Bplus := by
                intro huBp; apply hnotall; intro w hw
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
              have huP : u ∈ P_Bp := by
                have : u ∈ 𝒦_hat.part u := 𝒦_hat.mem_part (Finset.mem_univ u)
                rw [hsame, h𝒦hat_Bp v hb] at this; exact this
              refine ⟨(u, v), ?_, rfl⟩
              simp only [SignedGraph.mem_negEdgesBetween, R_sub, Finset.mem_inter, Finset.mem_sdiff,
                Finset.mem_univ, true_and]
              exact ⟨⟨huBp, huP⟩, hb, hadj⟩
      have hR_card : E_R.card =
          ((H.induceFinset R).neg.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v =>
              decide ((restrictClustering 𝒦 R).part u = (restrictClustering 𝒦 R).part v),
              fun _ _ => by dsimp only; simp only [eq_comm]⟩ e = true).card := by
        let emb : {x // x ∈ R} → {x : V // x ∉ B} := fun x =>
          ⟨x.1, fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_left _ h)⟩
        refine (Finset.card_bij (fun e _ => Sym2.map emb e) ?_ ?_ ?_).symm
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            have huBp : u.1 ∉ Bplus := fun h =>
              (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_right _ h)
            have hvBp : v.1 ∉ Bplus := fun h =>
              (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_right _ h)
            change s(emb u, emb v) ∈ E_R
            simp only [E_R, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq]
            refine ⟨⟨⟨Or.inr (Or.inl ⟨huBp, hvBp, he.1⟩),
              (hagree (emb u) (emb v)).mp ((restrictClustering_part_eq_iff _ _ u v).mp he.2)⟩,
              fun hall => huBp (Finset.mem_filter.mp (hall _ (Sym2.mem_mk_left _ _))).2⟩, ?_⟩
            rintro ⟨b, hb, hbe⟩
            have hbBp : b.1 ∈ Bplus := (Finset.mem_filter.mp hb).2
            rcases Sym2.mem_iff.mp hbe with hbu | hbv
            · exact huBp (congrArg Subtype.val hbu ▸ hbBp)
            · exact hvBp (congrArg Subtype.val hbv ▸ hbBp)
        · intro e₁ _ e₂ _ heq
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              change s(emb u₁, emb v₁) = s(emb u₂, emb v₂) at heq
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h1),
                  Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h1),
                  Subtype.ext (congrArg (fun z : {x : V // x ∉ B} => z.1) h2)⟩
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_R, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq] at he
            have huBp : u.1 ∉ Bplus := fun h =>
              he.2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩, Sym2.mem_mk_left u v⟩
            have hvBp : v.1 ∉ Bplus := fun h =>
              he.2 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩, Sym2.mem_mk_right u v⟩
            have huR : u.1 ∈ R := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ u.1, fun h => (Finset.mem_union.mp h).elim u.2 huBp⟩
            have hvR : v.1 ∈ R := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ v.1, fun h => (Finset.mem_union.mp h).elim v.2 hvBp⟩
            have hnegH : H.neg.Adj u.1 v.1 := by
              rcases he.1.1.1 with ⟨h1, _, _⟩ | ⟨_, _, hn⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
              · exact absurd h1 huBp
              · exact hn
              · exact absurd h2 hvBp
              · exact absurd h1 huBp
            refine ⟨s(⟨u.1, huR⟩, ⟨v.1, hvR⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            exact ⟨hnegH, (restrictClustering_part_eq_iff _ _ _ _).mpr ((hagree u v).mpr he.1.1.2)⟩
      omega
    rw [Hhat.mistakes_eq_add 𝒦_hat, SignedGraph.mistakes_eq_add, hpos, hneg]
    have hsum_comb :
        (∑ v ∈ R_sub, if v ∈ P_Bp then 0 else (Hhat.posNeighbors v ∩ subBplus B Bplus).card) +
        (∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card else 0) =
        ∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card
          else (Hhat.posNeighbors v ∩ subBplus B Bplus).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    omega
  -- Re-index sums over `R_sub` to `R` via `Subtype.val`, then apply `hat_vertex_counts` pointwise!
  have hsum_reindex :
      (∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card
        else (Hhat.posNeighbors v ∩ subBplus B Bplus).card) ≤
      (∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card
        else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) ∧
      (∑ v ∈ R, if v ∈ C_BB then
          (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card
        else
          (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card) ≤
      2 * (∑ v ∈ R_sub, if v ∈ P_Bp then (Hhat.negNeighbors v ∩ subBplus B Bplus).card
        else (Hhat.posNeighbors v ∩ subBplus B Bplus).card) + A := by
    have hbij_sum : ∀ f : V → ℕ, ∑ v ∈ R, f v = ∑ v ∈ R_sub, f v.1 := by
      intro f
      refine (Finset.sum_bij (fun (v : {x // x ∉ B}) _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro v hv
        have hvBp : v.1 ∉ Bplus := fun h =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v.1, fun h => (Finset.mem_union.mp h).elim v.2 hvBp⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        have hvB : v ∉ B := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
        have hvBp : v ∉ Bplus := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
        refine ⟨⟨v, hvB⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          hvBp (Finset.mem_filter.mp h).2⟩, rfl⟩
    rw [hbij_sum, show A = ∑ v ∈ R_sub,
        min ((H.posNeighbors v.1 ∩ B).card + (H.posNeighbors v.1 ∩ Bplus).card)
            ((H.negNeighbors v.1 ∩ B).card + (H.negNeighbors v.1 ∩ Bplus).card) from hbij_sum _]
    constructor
    · refine Finset.sum_le_sum fun v hv => ?_
      have hvBp : v.1 ∉ Bplus := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      obtain ⟨h1, h2, _, _⟩ := hat_vertex_counts H hH hdisj hB_le v hvBp
      by_cases hmem : v ∈ P_Bp
      · simp only [hmem, (hv_mem_iff v).mpr hmem, ↓reduceIte]; exact h2
      · simp only [hmem, show v.1 ∉ C_BB from fun h => hmem ((hv_mem_iff v).mp h), ↓reduceIte]
        exact h1
    · rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvBp : v.1 ∉ Bplus := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      obtain ⟨_, _, h3, h4⟩ := hat_vertex_counts H hH hdisj hB_le v hvBp
      by_cases hmem : v ∈ P_Bp
      · simp only [hmem, (hv_mem_iff v).mpr hmem, ↓reduceIte]
        change (H.negNeighbors v.1 ∩ B).card + (H.negNeighbors v.1 ∩ Bplus).card ≤ _
        dsimp only [Hhat]; omega
      · simp only [hmem, show v.1 ∉ C_BB from fun h => hmem ((hv_mem_iff v).mp h), ↓reduceIte]
        dsimp only [Hhat]; omega
  have hA_le : A ≤ ∑ v ∈ R, if v ∈ C_BB then
      (H.negNeighbors v ∩ B).card + (H.negNeighbors v ∩ Bplus).card
    else
      (H.posNeighbors v ∩ B).card + (H.posNeighbors v ∩ Bplus).card := by
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · exact Nat.min_le_right _ _
    · exact Nat.min_le_left _ _
  omega

/-- The result of `goodReplaceBadTime H B Bplus` is `extendHatClustering B Bplus` applied to
the constrained complete-graph clustering on `buildHatGraph H B Bplus`. -/
theorem goodReplaceBadTime_ret (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B Bplus : Finset V) :
    (goodReplaceBadTime H B Bplus).ret =
      extendHatClustering B Bplus
        (constrainedCompleteClusterTime (buildHatGraph H B Bplus) (subBplus B Bplus)).ret := by
  simp only [goodReplaceBadTime, TimeM.ret_bind, TimeM.ret_pure]

omit [LinearOrder V] in
/-- Membership characterization of `subBplus B Bplus`. -/
@[simp]
theorem mem_subBplus {B Bplus : Finset V} {u : {x : V // x ∉ B}} :
    u ∈ subBplus B Bplus ↔ u.1 ∈ Bplus := by
  simp only [subBplus, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `extendHatClustering B Bplus 𝒞_hat` respects `B ∪ Bplus` whenever `𝒞_hat` respects
`subBplus B Bplus` and `Bplus` is nonempty and disjoint from `B`. -/
theorem extendHatClustering_isRespecting_union {B Bplus : Finset V}
    (hdisj : Disjoint B Bplus) (hBp : Bplus.Nonempty)
    (𝒞_hat : Clustering {v : V // v ∉ B}) (hhat : IsRespecting (subBplus B Bplus) 𝒞_hat) :
    IsRespecting (B ∪ Bplus) (extendHatClustering B Bplus 𝒞_hat) := by
  obtain ⟨bp₀, hbp₀⟩ := hBp
  have hBpSub_ne : (subBplus B Bplus).Nonempty :=
    ⟨⟨bp₀, Finset.disjoint_right.mp hdisj hbp₀⟩, mem_subBplus.mpr hbp₀⟩
  have hne_BB : (B ∪ Bplus).Nonempty := ⟨bp₀, Finset.mem_union_right _ hbp₀⟩
  refine (isRespecting_iff_exists_subset hne_BB _).mpr ?_
  set b0 := (subBplus B Bplus).min' hBpSub_ne
  set P0 := 𝒞_hat.part b0
  refine ⟨P0.map (Function.Embedding.subtype (· ∉ B)) ∪ B, ?_, ?_⟩
  · dsimp only [extendHatClustering]
    simp only [hBpSub_ne, ↓reduceDIte, Finpartition.ofExistsUnique_parts]
    exact Finset.mem_insert_self _ _
  · intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxBp
    · exact Finset.mem_union_right _ hxB
    · let xSub : {z : V // z ∉ B} := ⟨x, Finset.disjoint_right.mp hdisj hxBp⟩
      refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨xSub, ?_, rfl⟩)
      have heq : 𝒞_hat.part xSub = P0 :=
        hhat xSub (mem_subBplus.mpr hxBp) b0 (Finset.min'_mem _ hBpSub_ne)
      exact heq ▸ 𝒞_hat.mem_part (Finset.mem_univ xSub)

/-- Part-equality agreement between `extendHatClustering B Bplus 𝒞_hat` and `𝒞_hat` on
`{v // v ∉ B}` when `Bplus` is nonempty and disjoint from `B`. -/
theorem extendHatClustering_part_eq_iff {B Bplus : Finset V}
    (hdisj : Disjoint B Bplus) (hBp : Bplus.Nonempty)
    (𝒞_hat : Clustering {v : V // v ∉ B}) (u v : {x : V // x ∉ B}) :
    (extendHatClustering B Bplus 𝒞_hat).part u.1 = (extendHatClustering B Bplus 𝒞_hat).part v.1 ↔
      𝒞_hat.part u = 𝒞_hat.part v := by
  obtain ⟨bp₀, hbp₀⟩ := hBp
  have hBpSub_ne : (subBplus B Bplus).Nonempty :=
    ⟨⟨bp₀, Finset.disjoint_right.mp hdisj hbp₀⟩, mem_subBplus.mpr hbp₀⟩
  set 𝒞 := extendHatClustering B Bplus 𝒞_hat
  set b0 := (subBplus B Bplus).min' hBpSub_ne
  set P0 := 𝒞_hat.part b0
  let liftP (P : Finset {x : V // x ∉ B}) : Finset V :=
    P.map (Function.Embedding.subtype (· ∉ B))
  have h𝒞_parts : 𝒞.parts = insert (liftP P0 ∪ B) ((𝒞_hat.parts.erase P0).image liftP) := by
    dsimp only [𝒞, extendHatClustering]
    simp only [hBpSub_ne, ↓reduceDIte, Finpartition.ofExistsUnique_parts]
    rfl
  have hpart_val : ∀ w : {x : V // x ∉ B},
      𝒞.part w.1 = if w ∈ P0 then liftP P0 ∪ B else liftP (𝒞_hat.part w) := by
    intro w
    by_cases hwP0 : w ∈ P0
    · simp only [hwP0, ↓reduceIte]
      exact 𝒞.part_eq_of_mem (h𝒞_parts ▸ Finset.mem_insert_self _ _)
        (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hwP0, rfl⟩))
    · simp only [hwP0, ↓reduceIte]
      have hne : 𝒞_hat.part w ≠ P0 := fun h => hwP0 (h ▸ 𝒞_hat.mem_part (Finset.mem_univ w))
      exact 𝒞.part_eq_of_mem
        (h𝒞_parts ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨𝒞_hat.part w, Finset.mem_erase.mpr ⟨hne, 𝒞_hat.part_mem.mpr (Finset.mem_univ w)⟩,
            rfl⟩))
        (Finset.mem_map.mpr ⟨w, 𝒞_hat.mem_part (Finset.mem_univ w), rfl⟩)
  rw [hpart_val u, hpart_val v]
  by_cases huP0 : u ∈ P0 <;> by_cases hvP0 : v ∈ P0
  · simp only [huP0, hvP0, ↓reduceIte, true_iff]
    exact (𝒞_hat.part_eq_of_mem (𝒞_hat.part_mem.mpr (Finset.mem_univ b0)) huP0).trans
      (𝒞_hat.part_eq_of_mem (𝒞_hat.part_mem.mpr (Finset.mem_univ b0)) hvP0).symm
  · simp only [huP0, hvP0, ↓reduceIte]
    constructor
    · intro heq; exfalso
      have : v.1 ∈ liftP P0 ∪ B :=
        heq ▸ Finset.mem_map.mpr ⟨v, 𝒞_hat.mem_part (Finset.mem_univ v), rfl⟩
      rcases Finset.mem_union.mp this with h1 | h2
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_map.mp h1
        have hw_eq : w = v := Subtype.ext hvw
        exact hvP0 (hw_eq ▸ hw)
      · exact v.2 h2
    · intro heq; exfalso
      have hu_eq : 𝒞_hat.part u = P0 :=
        𝒞_hat.part_eq_of_mem (𝒞_hat.part_mem.mpr (Finset.mem_univ b0)) huP0
      exact hvP0 ((heq.symm.trans hu_eq) ▸ 𝒞_hat.mem_part (Finset.mem_univ v))
  · simp only [huP0, hvP0, ↓reduceIte]
    constructor
    · intro heq; exfalso
      have : u.1 ∈ liftP P0 ∪ B :=
        heq.symm ▸ Finset.mem_map.mpr ⟨u, 𝒞_hat.mem_part (Finset.mem_univ u), rfl⟩
      rcases Finset.mem_union.mp this with h1 | h2
      · obtain ⟨w, hw, huw⟩ := Finset.mem_map.mp h1
        have hw_eq : w = u := Subtype.ext huw
        exact huP0 (hw_eq ▸ hw)
      · exact u.2 h2
    · intro heq; exfalso
      have hv_eq : 𝒞_hat.part v = P0 :=
        𝒞_hat.part_eq_of_mem (𝒞_hat.part_mem.mpr (Finset.mem_univ b0)) hvP0
      exact huP0 ((heq.trans hv_eq) ▸ 𝒞_hat.mem_part (Finset.mem_univ u))
  · simp only [huP0, hvP0, ↓reduceIte]
    constructor
    · intro heq
      have : u.1 ∈ liftP (𝒞_hat.part v) :=
        heq ▸ Finset.mem_map.mpr ⟨u, 𝒞_hat.mem_part (Finset.mem_univ u), rfl⟩
      obtain ⟨w, hw, huw⟩ := Finset.mem_map.mp this
      have hw_eq : w = u := Subtype.ext huw
      exact (𝒞_hat.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v)).mp
        (hw_eq ▸ hw)
    · intro heq; rw [heq]

/-- Positive adjacency of `buildHatGraph H ∅ ∅` matches `H.pos.Adj`. -/
theorem buildHatGraph_empty_pos_adj (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (u v : {x : V // x ∉ (∅ : Finset V)}) :
    (buildHatGraph H ∅ ∅).pos.Adj u v ↔ H.pos.Adj u.1 v.1 := by
  dsimp only [buildHatGraph]
  constructor
  · rintro (⟨h, _, _⟩ | ⟨_, _, hp⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
    · exact absurd h (Finset.notMem_empty _)
    · exact hp
    · exact absurd h (Finset.notMem_empty _)
    · exact absurd h (Finset.notMem_empty _)
  · intro hp
    exact Or.inr (Or.inl ⟨Finset.notMem_empty _, Finset.notMem_empty _, hp⟩)

/-- Negative adjacency of `buildHatGraph H ∅ ∅` matches `H.neg.Adj`. -/
theorem buildHatGraph_empty_neg_adj (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (u v : {x : V // x ∉ (∅ : Finset V)}) :
    (buildHatGraph H ∅ ∅).neg.Adj u v ↔ H.neg.Adj u.1 v.1 := by
  dsimp only [buildHatGraph]
  constructor
  · rintro (⟨h, _, _⟩ | ⟨_, _, hn⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
    · exact absurd h (Finset.notMem_empty _)
    · exact hn
    · exact absurd h (Finset.notMem_empty _)
    · exact absurd h (Finset.notMem_empty _)
  · intro hn
    exact Or.inr (Or.inl ⟨Finset.notMem_empty _, Finset.notMem_empty _, hn⟩)

/-- Part-equality agreement between `extendHatClustering ∅ ∅ 𝒞_hat` and `𝒞_hat`. -/
theorem extendHatClustering_empty_part_eq_iff (𝒞_hat : Clustering {v : V // v ∉ (∅ : Finset V)})
    (u v : {x : V // x ∉ (∅ : Finset V)}) :
    (extendHatClustering ∅ ∅ 𝒞_hat).part u.1 = (extendHatClustering ∅ ∅ 𝒞_hat).part v.1 ↔
      𝒞_hat.part u = 𝒞_hat.part v := by
  have hBpSub_e : subBplus (∅ : Finset V) ∅ = ∅ := by ext x; simp [mem_subBplus]
  let liftP (P : Finset {x : V // x ∉ (∅ : Finset V)}) : Finset V :=
    P.map (Function.Embedding.subtype _)
  have hparts : (extendHatClustering ∅ ∅ 𝒞_hat).parts = 𝒞_hat.parts.image liftP := by
    dsimp only [extendHatClustering]
    simp [hBpSub_e]
    rfl
  have hpv : ∀ w : {x : V // x ∉ (∅ : Finset V)},
      (extendHatClustering ∅ ∅ 𝒞_hat).part w.1 = liftP (𝒞_hat.part w) := fun w =>
    (extendHatClustering ∅ ∅ 𝒞_hat).part_eq_of_mem
      (hparts ▸ Finset.mem_image.mpr ⟨𝒞_hat.part w, 𝒞_hat.part_mem.mpr (Finset.mem_univ w), rfl⟩)
      (Finset.mem_map.mpr ⟨w, 𝒞_hat.mem_part (Finset.mem_univ w), rfl⟩)
  rw [hpv u, hpv v]
  constructor
  · intro heq
    have : u.1 ∈ liftP (𝒞_hat.part v) :=
      heq ▸ Finset.mem_map.mpr ⟨u, 𝒞_hat.mem_part (Finset.mem_univ u), rfl⟩
    obtain ⟨w, hw, huw⟩ := Finset.mem_map.mp this
    have hw_eq : w = u := Subtype.ext huw
    exact (𝒞_hat.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v)).mp (hw_eq ▸ hw)
  · intro heq; rw [heq]

end GoodReplaceBad

end Papers.arxiv_2503_00281
