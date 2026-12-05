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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_00281.Defs

import Papers.arxiv_2503_00281.ClusteringOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Graph Reduction Step of Algorithm `bad_cluster` (`arXiv:2503.00281`)

This module implements Step 1 of Algorithm `bad_cluster` (`reduceGraph`) from Section 3.2 of
`arXiv:2503.00281`, turning a signed graph `G` (complete on `V \ B`) into a reduced signed graph
with respect to `B` while shifting the cost of every `B`-respecting clustering by an exact
clustering-independent constant `reduceGraphShift G B`.

## Main definitions

* `Papers.arxiv_2503_00281.takeFirst`: deterministic prefix selection of a finset.
* `Papers.arxiv_2503_00281.reduceGraph`, `Papers.arxiv_2503_00281.reduceGraphShift`.

## Main results

* `Papers.arxiv_2503_00281.reduceGraph_isReducedGraph`
* `Papers.arxiv_2503_00281.mistakes_reduceGraph_shift`
* `Papers.arxiv_2503_00281.optMistakesRespecting_reduceGraph_shift`
-/

public section

namespace Papers.arxiv_2503_00281

section TakeFinsetHelper

variable {V : Type*} [DecidableEq V] [LinearOrder V]

/-- Deterministically select the first `k` elements of a finset `S` in increasing order. -/
def takeFirst (S : Finset V) (k : ℕ) : Finset V :=
  ((S.sort (· ≤ ·)).take k).toFinset

theorem takeFirst_subset (S : Finset V) (k : ℕ) : takeFirst S k ⊆ S := by
  intro x hx
  simp only [takeFirst, List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

theorem card_takeFirst (S : Finset V) {k : ℕ} (hk : k ≤ S.card) :
    (takeFirst S k).card = k := by
  have hnd : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [takeFirst, List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hk

end TakeFinsetHelper

section ReduceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Kept positive neighbors in `B` of a good vertex `v ∉ B` after Step 1 of `bad_cluster`. -/
def keptPosB (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (B : Finset V) (v : V) : Finset V :=
  let l₁ := (G.posNeighbors v ∩ B).card
  let l₂ := (G.negNeighbors v ∩ B).card
  if l₂ ≤ l₁ then takeFirst (G.posNeighbors v ∩ B) (l₁ - l₂) else ∅

/-- Kept negative neighbors in `B` of a good vertex `v ∉ B` after Step 1 of `bad_cluster`. -/
def keptNegB (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (B : Finset V) (v : V) : Finset V :=
  let l₁ := (G.posNeighbors v ∩ B).card
  let l₂ := (G.negNeighbors v ∩ B).card
  if l₁ < l₂ then takeFirst (G.negNeighbors v ∩ B) (l₂ - l₁) else ∅

private theorem keptPosB_subset (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) (v : V) :
    keptPosB G B v ⊆ G.posNeighbors v ∩ B := by
  dsimp only [keptPosB]
  split_ifs
  · exact takeFirst_subset _ _
  · exact Finset.empty_subset _

private theorem keptNegB_subset (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) (v : V) :
    keptNegB G B v ⊆ G.negNeighbors v ∩ B := by
  dsimp only [keptNegB]
  split_ifs
  · exact takeFirst_subset _ _
  · exact Finset.empty_subset _

private theorem card_keptPosB (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) (v : V) :
    (keptPosB G B v).card = (G.posNeighbors v ∩ B).card - (G.negNeighbors v ∩ B).card := by
  dsimp only [keptPosB]
  split_ifs with h
  · exact card_takeFirst _ (Nat.sub_le _ _)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private theorem card_keptNegB (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) (v : V) :
    (keptNegB G B v).card = (G.negNeighbors v ∩ B).card - (G.posNeighbors v ∩ B).card := by
  dsimp only [keptNegB]
  split_ifs with h
  · exact card_takeFirst _ (Nat.sub_le _ _)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]

/-- **Step 1 of Algorithm `bad_cluster`** (`arXiv:2503.00281`, `main.tex:269-273`):
constructs the reduced signed graph `ℍ` from `G` and bad set `B`. -/
def reduceGraph (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (B : Finset V) : SignedGraph V where
  pos :=
    { Adj := fun u v =>
        (u ∈ B ∧ v ∈ B ∧ u ≠ v) ∨
        (u ∉ B ∧ v ∉ B ∧ G.pos.Adj u v) ∨
        (u ∉ B ∧ v ∈ B ∧ v ∈ keptPosB G B u) ∨
        (u ∈ B ∧ v ∉ B ∧ u ∈ keptPosB G B v)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv, hp⟩ | ⟨hu, hv, hk⟩ | ⟨hu, hv, hk⟩
        · exact Or.inl ⟨hv, hu, hne.symm⟩
        · exact Or.inr (Or.inl ⟨hv, hu, hp.symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, hk⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, hk⟩))⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hne⟩ | ⟨_, _, hp⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        · exact hne rfl
        · exact hp.ne rfl
        · exact hu hv
        · exact hv hu⟩ }
  neg :=
    { Adj := fun u v =>
        (u ∉ B ∧ v ∉ B ∧ G.neg.Adj u v) ∨
        (u ∉ B ∧ v ∈ B ∧ v ∈ keptNegB G B u) ∨
        (u ∈ B ∧ v ∉ B ∧ u ∈ keptNegB G B v)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hn⟩ | ⟨hu, hv, hk⟩ | ⟨hu, hv, hk⟩
        · exact Or.inl ⟨hv, hu, hn.symm⟩
        · exact Or.inr (Or.inr ⟨hv, hu, hk⟩)
        · exact Or.inr (Or.inl ⟨hv, hu, hk⟩)⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hn⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        · exact hn.ne rfl
        · exact hu hv
        · exact hv hu⟩ }
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hp, hn⟩
    rcases hp with ⟨hu, hv, _⟩ | ⟨hu, hv, hpos⟩ | ⟨hu, hv, hkp⟩ | ⟨hu, hv, hkp⟩
    · rcases hn with ⟨hu', _, _⟩ | ⟨hu', _, _⟩ | ⟨_, hv', _⟩
      · exact hu' hu
      · exact hu' hu
      · exact hv' hv
    · rcases hn with ⟨_, _, hneg⟩ | ⟨_, hv', _⟩ | ⟨hu', _, _⟩
      · exact G.not_neg_adj_of_pos hpos hneg
      · exact hv hv'
      · exact hu hu'
    · rcases hn with ⟨_, hv', _⟩ | ⟨_, _, hkn⟩ | ⟨hu', _, _⟩
      · exact hv' hv
      · have h1 := (G.mem_posNeighbors).mp (Finset.mem_inter.mp (keptPosB_subset G B u hkp)).1
        have h2 := (G.mem_negNeighbors).mp (Finset.mem_inter.mp (keptNegB_subset G B u hkn)).1
        exact G.not_neg_adj_of_pos h1 h2
      · exact hu hu'
    · rcases hn with ⟨hu', _, _⟩ | ⟨hu', _, _⟩ | ⟨_, _, hkn⟩
      · exact hu' hu
      · exact hu' hu
      · have h1 := (G.mem_posNeighbors).mp (Finset.mem_inter.mp (keptPosB_subset G B v hkp)).1
        have h2 := (G.mem_negNeighbors).mp (Finset.mem_inter.mp (keptNegB_subset G B v hkn)).1
        exact G.not_neg_adj_of_pos h1 h2

instance instDecidableRelReduceGraphPos (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) : DecidableRel (reduceGraph G B).pos.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u ∈ B ∧ v ∈ B ∧ u ≠ v) ∨ (u ∉ B ∧ v ∉ B ∧ G.pos.Adj u v) ∨
    (u ∉ B ∧ v ∈ B ∧ v ∈ keptPosB G B u) ∨ (u ∈ B ∧ v ∉ B ∧ u ∈ keptPosB G B v)))

instance instDecidableRelReduceGraphNeg (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) : DecidableRel (reduceGraph G B).neg.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u ∉ B ∧ v ∉ B ∧ G.neg.Adj u v) ∨
    (u ∉ B ∧ v ∈ B ∧ v ∈ keptNegB G B u) ∨ (u ∈ B ∧ v ∉ B ∧ u ∈ keptNegB G B v)))

/-- Exact constant mistake shift induced by `reduceGraph G B` on every `B`-respecting clustering. -/
def reduceGraphShift (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (B : Finset V) : ℕ :=
  (G.negEdgesWithin B).card +
    ∑ v ∈ Finset.univ \ B, min (G.posNeighbors v ∩ B).card (G.negNeighbors v ∩ B).card

/-- If the good vertices `V \ B` induce a complete graph in `G`, then `reduceGraph G B` is a
reduced signed graph with respect to `B`. -/
theorem reduceGraph_isReducedGraph (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {B : Finset V}
    (hgood : ∀ u v : V, u ∉ B → v ∉ B → u ≠ v → G.pos.Adj u v ∨ G.neg.Adj u v) :
    (reduceGraph G B).IsReducedGraph B := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v hu hv huv
    rcases hgood u v hu hv huv with hp | hn
    · exact Or.inl (Or.inr (Or.inl ⟨hu, hv, hp⟩))
    · exact Or.inr (Or.inl ⟨hu, hv, hn⟩)
  · intro u hu v hv huv
    exact Or.inl ⟨hu, hv, huv⟩
  · intro v hv
    by_cases h : (G.negNeighbors v ∩ B).card ≤ (G.posNeighbors v ∩ B).card
    · right
      intro b hb hneg
      rcases hneg with ⟨_, hb', _⟩ | ⟨_, _, hkn⟩ | ⟨hv', _, _⟩
      · exact hb' hb
      · simp only [keptNegB, show ¬ (G.posNeighbors v ∩ B).card < (G.negNeighbors v ∩ B).card by
          omega, ↓reduceIte, Finset.notMem_empty] at hkn
      · exact hv hv'
    · left
      intro b hb hpos
      rcases hpos with ⟨hv', _, _⟩ | ⟨_, hb', _⟩ | ⟨_, _, hkp⟩ | ⟨hv', _, _⟩
      · exact hv hv'
      · exact hb' hb
      · simp only [keptPosB, h, ↓reduceIte, Finset.notMem_empty] at hkp
      · exact hv hv'

/-- Partitioning a finset by a decidable predicate preserves cardinality. -/
theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬ p x then 1 else 0))
      = ∑ _x ∈ s, 1 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    _ = s.card := by simp

/-- On every `B`-respecting clustering `𝒞`, `G.mistakes 𝒞` equals
`(reduceGraph G B).mistakes 𝒞 + reduceGraphShift G B`. -/
theorem mistakes_reduceGraph_shift (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {B : Finset V} {𝒞 : Clustering V} (hresp : IsRespecting B 𝒞) :
    G.mistakes 𝒞 = (reduceGraph G B).mistakes 𝒞 + reduceGraphShift G B := by
  -- Use `mistakes_mergeCluster`? Even simpler: compare `mistakes` via the 3 edge regions:
  -- inside `B`, inside `V \ B`, and between `B` and `V \ B`!
  set H := reduceGraph G B
  have hgood_eq : (G.induceFinset (Finset.univ \ B)).mistakes
      (restrictClustering 𝒞 (Finset.univ \ B)) =
      (H.induceFinset (Finset.univ \ B)).mistakes (restrictClustering 𝒞 (Finset.univ \ B)) := by
    have hpos : (G.induceFinset (Finset.univ \ B)).posMistakes
        (restrictClustering 𝒞 (Finset.univ \ B)) =
        (H.induceFinset (Finset.univ \ B)).posMistakes
        (restrictClustering 𝒞 (Finset.univ \ B)) := by
      rw [SignedGraph.posMistakes_eq_card_filter, SignedGraph.posMistakes_eq_card_filter]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        have huB : u.1 ∉ B := (Finset.mem_sdiff.mp u.2).2
        have hvB : v.1 ∉ B := (Finset.mem_sdiff.mp v.2).2
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq,
          SignedGraph.induce_pos]
        simp [H, reduceGraph, huB, hvB]
    have hneg : (G.induceFinset (Finset.univ \ B)).negMistakes
        (restrictClustering 𝒞 (Finset.univ \ B)) =
        (H.induceFinset (Finset.univ \ B)).negMistakes
        (restrictClustering 𝒞 (Finset.univ \ B)) := by
      rw [SignedGraph.negMistakes_eq_card_filter, SignedGraph.negMistakes_eq_card_filter]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        have huB : u.1 ∉ B := (Finset.mem_sdiff.mp u.2).2
        have hvB : v.1 ∉ B := (Finset.mem_sdiff.mp v.2).2
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq,
          SignedGraph.induce_neg]
        simp [H, reduceGraph, huB, hvB]
    rw [SignedGraph.mistakes_eq_add, SignedGraph.mistakes_eq_add, hpos, hneg]
  by_cases hBne : B.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hBne
    set C_B := 𝒞.part b₀
    have h𝒞_B : ∀ b ∈ B, 𝒞.part b = C_B := fun b hb => hresp b hb b₀ hb₀
    -- Decompose mistakes of any signed graph `K` on `𝒞` into:
    -- `negEdgesWithin B` + `posEdgesBetween (Finset.univ \ B \ C_B) B` +
    -- `negEdgesBetween ((Finset.univ \ B) ∩ C_B) B` + `mistakes on V \ B`.
    have hdecomp : ∀ (K : SignedGraph V) [DecidableRel K.pos.Adj] [DecidableRel K.neg.Adj],
        K.mistakes 𝒞 = (K.negEdgesWithin B).card +
          (∑ v ∈ Finset.univ \ B,
            if v ∈ C_B then (K.negNeighbors v ∩ B).card else (K.posNeighbors v ∩ B).card) +
          (K.induceFinset (Finset.univ \ B)).mistakes
            (restrictClustering 𝒞 (Finset.univ \ B)) := by
      intro K _ _
      -- Split `K.posMistakes 𝒞` and `K.negMistakes 𝒞` cleanly.
      have hpos : K.posMistakes 𝒞 =
          (∑ v ∈ Finset.univ \ B, if v ∈ C_B then 0 else (K.posNeighbors v ∩ B).card) +
          (K.induceFinset (Finset.univ \ B)).posMistakes
            (restrictClustering 𝒞 (Finset.univ \ B)) := by
        rw [K.posMistakes_eq_card_filter 𝒞, SignedGraph.posMistakes_eq_card_filter]
        set E_all := K.pos.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v), fun _ _ => by simp [ne_comm]⟩ e = true
        set E_cross := E_all.filter fun e => ∃ b ∈ B, b ∈ e
        set E_good := E_all.filter fun e => ¬ (∃ b ∈ B, b ∈ e)
        have hsplit : E_all.card = E_cross.card + E_good.card :=
          (card_filter_add_not E_all (fun e => ∃ b ∈ B, b ∈ e)).symm
        have hcross_eq : E_cross.card =
            ∑ v ∈ Finset.univ \ B, if v ∈ C_B then 0 else (K.posNeighbors v ∩ B).card := by
          have hsum : (∑ v ∈ Finset.univ \ B,
              if v ∈ C_B then 0 else (K.posNeighbors v ∩ B).card) =
              (K.posEdgesBetween ((Finset.univ \ B) \ C_B) B).card := by
            rw [K.card_posEdgesBetween_eq_sum_left,
              ← Finset.sum_filter_add_sum_filter_not (Finset.univ \ B) (· ∈ C_B)]
            have h1 : ∑ x ∈ (Finset.univ \ B).filter (· ∈ C_B),
                (if x ∈ C_B then 0 else (K.posNeighbors x ∩ B).card) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
            have h2 : ∑ x ∈ (Finset.univ \ B).filter (fun x => ¬ x ∈ C_B),
                (if x ∈ C_B then 0 else (K.posNeighbors x ∩ B).card) =
                ∑ x ∈ (Finset.univ \ B) \ C_B, (K.posNeighbors x ∩ B).card := by
              have hset :
                  (Finset.univ \ B).filter (fun x => ¬ x ∈ C_B) = (Finset.univ \ B) \ C_B := by
                ext x; simp [Finset.mem_filter, Finset.mem_sdiff]
              rw [hset]
              refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
            rw [h1, zero_add, h2]
          rw [hsum]
          refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ |>.symm
          · intro ⟨v, b⟩ hp
            simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_univ,
              true_and] at hp
            simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            refine ⟨⟨hp.2.2, fun h => hp.1.2 ?_⟩, ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
            have : v ∈ 𝒞.part v := 𝒞.mem_part (Finset.mem_univ v)
            rw [h, h𝒞_B b hp.2.1] at this
            exact this
          · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
            simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff] at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · rfl
            · dsimp only at h1
              exact absurd (h1 ▸ hp₁.1.1.2) (fun h => h hp₂.2.1)
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              simp only [E_cross, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                Sym2.lift_mk, decide_eq_true_eq] at he
              obtain ⟨⟨hadj, hne⟩, ⟨b, hb, hbe⟩⟩ := he
              rcases Sym2.mem_iff.mp hbe with hbu | hbv
              · have huB : u ∈ B := hbu ▸ hb
                have hvB : v ∉ B := fun hv => hne ((h𝒞_B u huB).trans (h𝒞_B v hv).symm)
                have hvC : v ∉ C_B := fun hv => hne ((h𝒞_B u huB).trans
                  ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ b₀)).mp
                    hv).symm)
                refine ⟨(v, u), ?_, Sym2.eq_swap⟩
                simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_univ,
                  true_and]
                exact ⟨⟨hvB, hvC⟩, huB, hadj.symm⟩
              · have hvB : v ∈ B := hbv ▸ hb
                have huB : u ∉ B := fun hu => hne ((h𝒞_B u hu).trans (h𝒞_B v hvB).symm)
                have huC : u ∉ C_B := fun hu => hne
                  (((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ b₀)).mp
                    hu).trans (h𝒞_B v hvB).symm)
                refine ⟨(u, v), ?_, rfl⟩
                simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_univ,
                  true_and]
                exact ⟨⟨huB, huC⟩, hvB, hadj⟩
        have hgood_card : E_good.card =
            ((K.induceFinset (Finset.univ \ B)).pos.edgeFinset.filter fun e =>
              Sym2.lift ⟨fun u v =>
                decide ((restrictClustering 𝒞 (Finset.univ \ B)).part u ≠
                  (restrictClustering 𝒞 (Finset.univ \ B)).part v),
                fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
          refine (Finset.card_bij
            (fun e _ => Sym2.map (fun x : {x // x ∈ Finset.univ \ B} => x.1) e)
            ?_ ?_ ?_).symm
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq] at he
              change s(u.1, v.1) ∈ E_good
              simp only [E_good, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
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
              simp only [E_good, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                Sym2.lift_mk, decide_eq_true_eq] at he
              have hu : u ∈ Finset.univ \ B :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => he.2 ⟨u, h, Sym2.mem_mk_left u v⟩⟩
              have hv : v ∈ Finset.univ \ B := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ v, fun h => he.2 ⟨v, h, Sym2.mem_mk_right u v⟩⟩
              refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq]
              exact ⟨he.1.1, fun h => he.1.2 ((restrictClustering_part_eq_iff _ _ _ _).mp h)⟩
        omega
      have hneg : K.negMistakes 𝒞 =
          (K.negEdgesWithin B).card +
          (∑ v ∈ Finset.univ \ B, if v ∈ C_B then (K.negNeighbors v ∩ B).card else 0) +
          (K.induceFinset (Finset.univ \ B)).negMistakes
            (restrictClustering 𝒞 (Finset.univ \ B)) := by
        rw [K.negMistakes_eq_card_filter 𝒞, SignedGraph.negMistakes_eq_card_filter]
        set E_all := K.neg.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v), fun _ _ => by simp [eq_comm]⟩ e = true
        set E_inB := E_all.filter fun e => ∀ w ∈ e, w ∈ B
        set E_rest := E_all.filter fun e => ¬ (∀ w ∈ e, w ∈ B)
        set E_cross := E_rest.filter fun e => ∃ b ∈ B, b ∈ e
        set E_good := E_rest.filter fun e => ¬ (∃ b ∈ B, b ∈ e)
        have hsplit1 : E_all.card = E_inB.card + E_rest.card :=
          (card_filter_add_not E_all (fun e => ∀ w ∈ e, w ∈ B)).symm
        have hsplit2 : E_rest.card = E_cross.card + E_good.card :=
          (card_filter_add_not E_rest (fun e => ∃ b ∈ B, b ∈ e)).symm
        have hinB_eq : E_inB.card = (K.negEdgesWithin B).card := by
          congr 1; ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E_inB, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq, SignedGraph.mem_negEdgesWithin]
            constructor
            · rintro ⟨⟨hadj, _⟩, hmem⟩; exact ⟨hadj, hmem⟩
            · rintro ⟨hadj, hmem⟩
              exact ⟨⟨hadj, (h𝒞_B u (hmem u (Sym2.mem_mk_left u v))).trans
                (h𝒞_B v (hmem v (Sym2.mem_mk_right u v))).symm⟩, hmem⟩
        have hcross_eq : E_cross.card =
            ∑ v ∈ Finset.univ \ B, if v ∈ C_B then (K.negNeighbors v ∩ B).card else 0 := by
          have hsum : (∑ v ∈ Finset.univ \ B,
              if v ∈ C_B then (K.negNeighbors v ∩ B).card else 0) =
              (K.negEdgesBetween ((Finset.univ \ B) ∩ C_B) B).card := by
            rw [K.card_negEdgesBetween_eq_sum_left,
              ← Finset.sum_filter_add_sum_filter_not (Finset.univ \ B) (· ∈ C_B)]
            have h1 : ∑ x ∈ (Finset.univ \ B).filter (fun x => ¬ x ∈ C_B),
                (if x ∈ C_B then (K.negNeighbors x ∩ B).card else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
            have h2 : ∑ x ∈ (Finset.univ \ B).filter (· ∈ C_B),
                (if x ∈ C_B then (K.negNeighbors x ∩ B).card else 0) =
                ∑ x ∈ (Finset.univ \ B) ∩ C_B, (K.negNeighbors x ∩ B).card := by
              have hset : (Finset.univ \ B).filter (· ∈ C_B) = (Finset.univ \ B) ∩ C_B := by
                ext x; simp [Finset.mem_filter, Finset.mem_inter]
              rw [hset]
              refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_inter.mp hx).2]
            rw [h1, add_zero, h2]
          rw [hsum]
          refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
          · intro ⟨v, b⟩ hp
            simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_inter, Finset.mem_sdiff,
              Finset.mem_univ, true_and] at hp
            simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              Sym2.lift_mk, decide_eq_true_eq]
            refine ⟨⟨⟨hp.2.2, ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v)
                (Finset.mem_univ b₀)).mp hp.1.2).trans (h𝒞_B b hp.2.1).symm⟩,
              fun hall => hp.1.1 (hall v (Sym2.mem_mk_left v b))⟩,
              ⟨b, hp.2.1, Sym2.mem_mk_right v b⟩⟩
          · intro ⟨v₁, b₁⟩ hp₁ ⟨v₂, b₂⟩ hp₂ heq
            simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_inter, Finset.mem_sdiff]
              at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · rfl
            · dsimp only at h1
              exact absurd (h1 ▸ hp₁.1.1.2) (fun h => h hp₂.2.1)
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              simp only [E_cross, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                Sym2.lift_mk, decide_eq_true_eq] at he
              obtain ⟨⟨⟨hadj, hsame⟩, hnotall⟩, ⟨b, hb, hbe⟩⟩ := he
              rcases Sym2.mem_iff.mp hbe with hbu | hbv
              · have huB : u ∈ B := hbu ▸ hb
                have hvB : v ∉ B := by
                  intro hvB; apply hnotall; intro w hw
                  rcases Sym2.mem_iff.mp hw with hwu | hwv
                  · exact hwu ▸ huB
                  · exact hwv ▸ hvB
                have hvC : v ∈ C_B := by
                  have : v ∈ 𝒞.part v := 𝒞.mem_part (Finset.mem_univ v)
                  rw [← hsame, h𝒞_B u huB] at this; exact this
                refine ⟨(v, u), ?_, Sym2.eq_swap⟩
                simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_inter, Finset.mem_sdiff,
                  Finset.mem_univ, true_and]
                exact ⟨⟨hvB, hvC⟩, huB, hadj.symm⟩
              · have hvB : v ∈ B := hbv ▸ hb
                have huB : u ∉ B := by
                  intro huB; apply hnotall; intro w hw
                  rcases Sym2.mem_iff.mp hw with hwu | hwv
                  · exact hwu ▸ huB
                  · exact hwv ▸ hvB
                have huC : u ∈ C_B := by
                  have : u ∈ 𝒞.part u := 𝒞.mem_part (Finset.mem_univ u)
                  rw [hsame, h𝒞_B v hvB] at this; exact this
                refine ⟨(u, v), ?_, rfl⟩
                simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_inter, Finset.mem_sdiff,
                  Finset.mem_univ, true_and]
                exact ⟨⟨huB, huC⟩, hvB, hadj⟩
        have hgood_card : E_good.card =
            ((K.induceFinset (Finset.univ \ B)).neg.edgeFinset.filter fun e =>
              Sym2.lift ⟨fun u v =>
                decide ((restrictClustering 𝒞 (Finset.univ \ B)).part u =
                  (restrictClustering 𝒞 (Finset.univ \ B)).part v),
                fun _ _ => by dsimp only; simp only [eq_comm]⟩ e = true).card := by
          refine (Finset.card_bij
            (fun e _ => Sym2.map (fun x : {x // x ∈ Finset.univ \ B} => x.1) e)
            ?_ ?_ ?_).symm
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq] at he
              change s(u.1, v.1) ∈ E_good
              simp only [E_good, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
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
              simp only [E_good, E_rest, E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                Sym2.lift_mk, decide_eq_true_eq] at he
              have hu : u ∈ Finset.univ \ B :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => he.2 ⟨u, h, Sym2.mem_mk_left u v⟩⟩
              have hv : v ∈ Finset.univ \ B := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ v, fun h => he.2 ⟨v, h, Sym2.mem_mk_right u v⟩⟩
              refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
              simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq]
              exact ⟨he.1.1.1, (restrictClustering_part_eq_iff _ _ _ _).mpr he.1.1.2⟩
        omega
      rw [K.mistakes_eq_add 𝒞, SignedGraph.mistakes_eq_add, hpos, hneg]
      have hsum_add : (∑ v ∈ Finset.univ \ B,
          if v ∈ C_B then 0 else (K.posNeighbors v ∩ B).card) +
          (∑ v ∈ Finset.univ \ B,
          if v ∈ C_B then (K.negNeighbors v ∩ B).card else 0) =
          ∑ v ∈ Finset.univ \ B,
            if v ∈ C_B then (K.negNeighbors v ∩ B).card else (K.posNeighbors v ∩ B).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
      omega
    have hH_negB0 : (H.negEdgesWithin B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
        have huB := he.2 u (Sym2.mem_mk_left u v)
        have hvB := he.2 v (Sym2.mem_mk_right u v)
        rcases he.1 with ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨_, hv, _⟩
        · exact hu huB
        · exact hu huB
        · exact hv hvB
    have hH_posN : ∀ v ∈ Finset.univ \ B,
        (H.posNeighbors v ∩ B).card =
          (G.posNeighbors v ∩ B).card - (G.negNeighbors v ∩ B).card := by
      intro v hv
      have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      have heq : H.posNeighbors v ∩ B = keptPosB G B v := by
        ext b
        simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors]
        dsimp only [H, reduceGraph]
        constructor
        · rintro ⟨(⟨hv', _, _⟩ | ⟨_, hb', _⟩ | ⟨_, _, hk⟩ | ⟨hv', _, _⟩), hb⟩
          · exact absurd hv' hvB
          · exact absurd hb hb'
          · exact hk
          · exact absurd hv' hvB
        · intro hk
          have hb : b ∈ B := (Finset.mem_inter.mp (keptPosB_subset G B v hk)).2
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hvB, hb, hk⟩)), hb⟩
      rw [heq, card_keptPosB]
    have hH_negN : ∀ v ∈ Finset.univ \ B,
        (H.negNeighbors v ∩ B).card =
          (G.negNeighbors v ∩ B).card - (G.posNeighbors v ∩ B).card := by
      intro v hv
      have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      have heq : H.negNeighbors v ∩ B = keptNegB G B v := by
        ext b
        simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors]
        dsimp only [H, reduceGraph]
        constructor
        · rintro ⟨(⟨_, hb', _⟩ | ⟨_, _, hk⟩ | ⟨hv', _, _⟩), hb⟩
          · exact absurd hb hb'
          · exact hk
          · exact absurd hv' hvB
        · intro hk
          have hb : b ∈ B := (Finset.mem_inter.mp (keptNegB_subset G B v hk)).2
          exact ⟨Or.inr (Or.inl ⟨hvB, hb, hk⟩), hb⟩
      rw [heq, card_keptNegB]
    have hsum_shift :
        (∑ v ∈ Finset.univ \ B,
          if v ∈ C_B then (G.negNeighbors v ∩ B).card else (G.posNeighbors v ∩ B).card) =
        (∑ v ∈ Finset.univ \ B,
          if v ∈ C_B then (H.negNeighbors v ∩ B).card else (H.posNeighbors v ∩ B).card) +
        ∑ v ∈ Finset.univ \ B, min (G.posNeighbors v ∩ B).card (G.negNeighbors v ∩ B).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hH_negN v hv, hH_posN v hv]
      split_ifs <;> omega
    rw [hdecomp G, hdecomp H, hH_negB0, zero_add, hgood_eq, hsum_shift, reduceGraphShift]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    subst hBne
    have hpos_eq : G.posMistakes 𝒞 = H.posMistakes 𝒞 := by
      rw [G.posMistakes_eq_card_filter, H.posMistakes_eq_card_filter]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        dsimp only [H, reduceGraph]; simp
    have hneg_eq : G.negMistakes 𝒞 = H.negMistakes 𝒞 := by
      rw [G.negMistakes_eq_card_filter, H.negMistakes_eq_card_filter]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        dsimp only [H, reduceGraph]; simp
    have hsh0 : reduceGraphShift G ∅ = 0 := by
      have hemp : G.negEdgesWithin ∅ = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SignedGraph.mem_negEdgesWithin, Finset.notMem_empty, iff_false]
          rintro ⟨_, hmem⟩
          exact hmem u (Sym2.mem_mk_left u v)
      simp [reduceGraphShift, hemp]
    change G.mistakes 𝒞 = H.mistakes 𝒞 + reduceGraphShift G ∅
    rw [G.mistakes_eq_add, H.mistakes_eq_add, hpos_eq, hneg_eq, hsh0, add_zero]

theorem optMistakesRespecting_reduceGraph_shift (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) :
    G.optMistakesRespecting B =
      (reduceGraph G B).optMistakesRespecting B + reduceGraphShift G B := by
  obtain ⟨𝒪₁, hresp₁, hopt₁⟩ := G.exists_optClusteringRespecting B
  obtain ⟨𝒪₂, hresp₂, hopt₂⟩ := (reduceGraph G B).exists_optClusteringRespecting B
  have hle1 : G.optMistakesRespecting B ≤
      (reduceGraph G B).optMistakesRespecting B + reduceGraphShift G B := by
    rw [← hopt₂, ← mistakes_reduceGraph_shift G hresp₂]
    exact G.optMistakesRespecting_le hresp₂
  have hle2 : (reduceGraph G B).optMistakesRespecting B + reduceGraphShift G B ≤
      G.optMistakesRespecting B := by
    rw [← hopt₁, mistakes_reduceGraph_shift G hresp₁]
    exact Nat.add_le_add_right ((reduceGraph G B).optMistakesRespecting_le hresp₁) _
  omega

end ReduceGraph

end Papers.arxiv_2503_00281
