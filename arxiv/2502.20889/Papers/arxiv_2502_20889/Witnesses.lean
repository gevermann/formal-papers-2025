module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20889.Kwok
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Concrete Witnesses (`arXiv:2502.20889`)

Constructs non-degenerate intended-domain instances verifying joint hypothesis satisfiability and
exact optimal matching weights for every headline theorem in `Papers.arxiv_2502_20889`:

1. `witness_3x3_*`: a `3 × 3` complete weighted bipartite graph over `ℤ` where greedy matching is
   strictly suboptimal, forcing dual adjustments in `hungarian` (**Theorem 2.3.1**,
   **Theorem 3.1.2**, **Corollaries 3.1.3–3.1.5**, optimal weight `24`).
2. `witness_3x4_*`: an incomplete `3 × 4` bipartite graph over `ℤ` with positive, zero, and
   negative weights and a left vertex of degree `4 > 3 = |L|`, simultaneously exercising top-`|L|`
   pruning (**Theorem 4.2.1**, **Corollary 4.2.2**), virtual-edge dominance (**Lemma 4.3.1**,
   **Theorem 4.3.2**), deferred suffix-sum updates (**Theorem 4.4.1** with `stages ≥ 1`),
   `hungarianMWM` (**Theorem 3.3.1**), `kwok_correct`, `kwok_unrestricted_correct`, and
   `section_4_6_time_complexity` (exact optimal weight `24`, matching size `3`).
3. `witness_4x3_*`: an incomplete `4 × 3` (`|R| < |L|`) bipartite graph exercising the swapped
   branch of `kwokUnrestricted` (exact optimal weight `24`).
4. `witness_real_precision`: a real-valued (`ℝ`) incomplete `3 × 4` graph on the non-integer grid
   `ℤ · (1 / 2)` instantiating `kwok_unrestricted_correct` and
   `section_5_1_kwokCore_precision_bound` over `ℝ`.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Non-Degenerate `3 × 3` Complete Weighted Bipartite Witness (`Sections 2–3`) -/

/-- `3 × 3` weight matrix where greedy matches `(0, 0)` and `(2, 2)` and vertex `1` forces a dual
adjustment of `δ = 1` to reach the unique optimum `{(0, 1), (1, 0), (2, 2)}` of weight `24`. -/
@[expose] def witnessW33 : Fin 3 × Fin 3 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 10
  | (⟨0, _⟩, ⟨1, _⟩) => 9
  | (⟨0, _⟩, ⟨2, _⟩) => 1
  | (⟨1, _⟩, ⟨0, _⟩) => 10
  | (⟨1, _⟩, ⟨1, _⟩) => 2
  | (⟨1, _⟩, ⟨2, _⟩) => 1
  | (⟨2, _⟩, ⟨0, _⟩) => 1
  | (⟨2, _⟩, ⟨1, _⟩) => 1
  | (⟨2, _⟩, ⟨2, _⟩) => 5

/-- Witness optimal matching `{(0, 1), (1, 0), (2, 2)}` on `Fin 3 × Fin 3`. -/
@[expose] def witnessM33 : Finset (Fin 3 × Fin 3) :=
  {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)}

/-- Witness feasible dual potentials `(9, 9, 5)` and `(1, 0, 0)` certifying optimality of
`witnessM33` via **Theorem 2.3.1**. -/
@[expose] def witnessHL33 : Fin 3 → ℤ
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 5

/-- Right dual potentials `(1, 0, 0)` certifying optimality of `witnessM33`. -/
@[expose] def witnessHR33 : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- Joint witness for **Theorem 2.3.1**, **Theorem 3.1.2**, and **Corollaries 3.1.3–3.1.5** on
`witnessW33`: both `witnessM33` (certified via `theorem_2_3_1`) and `hungarian witnessW33` are
maximum weight perfect matchings of cardinality `3` and exact weight `24`. -/
theorem witness_3x3_hungarian :
    let st := hungarian witnessW33
    let M := pairToMatching st.pairL
    IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33 witnessM33 ∧
    IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33 M ∧
    IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33
      (pairToMatching (hungarianNoGreedy witnessW33).pairL) ∧
    IsFeasibleLabeling (completeBipartite (Fin 3) (Fin 3)) witnessW33 st.hL st.hR ∧
    M.card = 3 ∧
    matchingWeight witnessW33 M = 24 := by
  have hfeas33 : IsFeasibleLabeling (completeBipartite (Fin 3) (Fin 3)) witnessW33
      witnessHL33 witnessHR33 := by
    intro l v _; revert l v; decide
  have hperf33 : IsPerfectMatching (equalityGraph (completeBipartite (Fin 3) (Fin 3)) witnessW33
      witnessHL33 witnessHR33) witnessM33 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      simp only [witnessM33, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact equalityGraph_eq_true_iff.mpr ⟨rfl, by decide⟩
    · intro u v1 v2 h1 h2
      simp only [witnessM33, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | cases h
    · intro u1 u2 v h1 h2
      simp only [witnessM33, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first | rfl | cases h
    · ext l
      simp only [Finset.mem_univ, iff_true, matchedLeft, witnessM33, Finset.image_insert,
        Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
      revert l; decide
    · ext v
      simp only [Finset.mem_univ, iff_true, matchedRight, witnessM33, Finset.image_insert,
        Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
      revert v; decide
  have h231 := theorem_2_3_1 hfeas33 hperf33
  have hopt33 : IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33
      witnessM33 := h231.1
  have hopt : IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33
      (pairToMatching (hungarian witnessW33).pairL) :=
    theorem_3_1_2 witnessW33
  have hopt_ng : IsMaxWeightPerfectMatching (completeBipartite (Fin 3) (Fin 3)) witnessW33
      (pairToMatching (hungarianNoGreedy witnessW33).pairL) :=
    corollary_3_1_3_mwpm witnessW33
  have hinv := (hungarianWithGreedy_spec true (w := witnessW33) le_rfl).1
  have hcard : (pairToMatching (hungarian witnessW33).pairL).card = 3 := by
    have := card_matchedLeft hopt.1.1
    rw [hopt.1.2.1] at this
    simpa using this.symm
  have hwt33 : matchingWeight witnessW33 witnessM33 = 24 := by
    rw [h231.2]
    decide
  have hwt : matchingWeight witnessW33 (pairToMatching (hungarian witnessW33).pairL) = 24 := by
    have h1 := hopt33.2 _ hopt.1
    have h2 := hopt.2 _ hopt33.1
    rw [hwt33] at h1 h2
    exact le_antisymm h1 h2
  exact ⟨hopt33, hopt, hopt_ng, hinv.feas, hcard, hwt⟩

/-! ### 2. Non-Degenerate Incomplete `3 × 4` Witness (`Sections 3.3, 4.2–4.6`) -/

/-- Incomplete `3 × 4` bipartite graph with `deg(0) = 4 > 3 = |L|`, `deg(1) = 3`, `deg(2) = 3`
(edge `(2, 0)` absent). -/
@[expose] def witnessG34 : Fin 3 × Fin 4 → Bool
  | (⟨2, _⟩, ⟨0, _⟩) => false
  | _ => true

/-- Mixed-sign weights on `witnessG34`: row `0` has four positive weights `(10, 9, 4, 1)` so top-3
pruning strictly removes `(0, 3)`; row `1` has a negative weight `-3` on `(1, 2)` and `0` on
`(1, 3)`; row `2` has a zero weight `0` on `(2, 1)` and positive weights `(5, 2)` on `(2, 2),
(2, 3)`. -/
@[expose] def witnessW34 : Fin 3 × Fin 4 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 10
  | (⟨0, _⟩, ⟨1, _⟩) => 9
  | (⟨0, _⟩, ⟨2, _⟩) => 4
  | (⟨0, _⟩, ⟨3, _⟩) => 1
  | (⟨1, _⟩, ⟨0, _⟩) => 10
  | (⟨1, _⟩, ⟨1, _⟩) => 2
  | (⟨1, _⟩, ⟨2, _⟩) => -3
  | (⟨1, _⟩, ⟨3, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 7
  | (⟨2, _⟩, ⟨1, _⟩) => 0
  | (⟨2, _⟩, ⟨2, _⟩) => 5
  | (⟨2, _⟩, ⟨3, _⟩) => 2

/-- Explicit top-3 pruned positive-edge graph of `(witnessG34, witnessW34)`. -/
@[expose] def witnessG34Pruned : Fin 3 × Fin 4 → Bool
  | (⟨0, _⟩, ⟨0, _⟩) => true
  | (⟨0, _⟩, ⟨1, _⟩) => true
  | (⟨0, _⟩, ⟨2, _⟩) => true
  | (⟨1, _⟩, ⟨0, _⟩) => true
  | (⟨1, _⟩, ⟨1, _⟩) => true
  | (⟨2, _⟩, ⟨2, _⟩) => true
  | (⟨2, _⟩, ⟨3, _⟩) => true
  | _ => false

/-- Explicit descending top-3 pruned adjacency list of `witnessG34Pruned`. -/
@[expose] def witnessAdj34 : Fin 3 → List (Fin 4)
  | ⟨0, _⟩ => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  | ⟨1, _⟩ => [⟨0, by omega⟩, ⟨1, by omega⟩]
  | ⟨2, _⟩ => [⟨2, by omega⟩, ⟨3, by omega⟩]

/-- Witness matching `{(0, 1), (1, 0), (2, 2)}` on `Fin 3 × Fin 4`. -/
@[expose] def witnessM34 : Finset (Fin 3 × Fin 4) :=
  {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)}

private theorem witness34_adj_iff (l : Fin 3) (v : Fin 4) :
    v ∈ witnessAdj34 l ↔ witnessG34Pruned (l, v) = true := by
  revert l v; decide

private theorem witness34_adj_nodup (l : Fin 3) : (witnessAdj34 l).Nodup := by
  revert l; decide

private theorem witness34_w_pos (l : Fin 3) (v : Fin 4)
    (h : witnessG34Pruned (l, v) = true) : 0 < witnessW34 (l, v) := by
  revert l v h; decide

/-- Computable positive-edge graph equal to `posEdges witnessG34 witnessW34`. -/
@[expose] def witnessG34Pos : Fin 3 × Fin 4 → Bool :=
  fun e => witnessG34 e && decide (0 < witnessW34 e)

private theorem posEdges_witness34_eq : posEdges witnessG34 witnessW34 = witnessG34Pos := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [posEdges_eq_true_iff]
  simp [witnessG34Pos]

private theorem witness34_isTopKPruned :
    IsTopKPruned (posEdges witnessG34 witnessW34) witnessG34Pruned witnessW34
      (Fintype.card (Fin 3)) := by
  rw [posEdges_witness34_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro e h; revert e h; decide
  · intro l; revert l; decide
  · intro l r₁ r₂ h1 h2 h3; revert l r₁ r₂ h1 h2 h3; decide

/-- Joint witness for **Theorem 4.2.1**, **Corollary 4.2.2**, **Theorem 4.3.2**, **Theorem 4.4.1**,
**Theorem 3.3.1**, `kwok_correct`, `kwok_unrestricted_correct`, and `section_4_6_time_complexity`
on the incomplete mixed-sign `3 × 4` graph `(witnessG34, witnessW34)`:
* pruning strictly drops edge `(0, 3)` (`deg = 4 > 3`),
* `kwokCore witnessAdj34 witnessW34 true` performs `≥ 1` deferred dual-adjustment stage and outputs
  `witnessM34` of cardinality `3` and exact optimal weight `24`,
* `kwokUnrestricted witnessG34 witnessW34` and `hungarianMWM witnessG34 witnessW34` are both
  maximum weight matchings of `(witnessG34, witnessW34)` with exact optimal weight `24`. -/
theorem witness_3x4_kwok_and_pruning :
    let st := kwokCore witnessAdj34 witnessW34 true
    let Mcore := (pairToMatching st.pairL).filter fun e => witnessG34Pruned e = true
    posEdges witnessG34 witnessW34 (⟨0, by omega⟩, ⟨3, by omega⟩) = true ∧
    witnessG34Pruned (⟨0, by omega⟩, ⟨3, by omega⟩) = false ∧
    1 ≤ st.cost.stages ∧
    Mcore = witnessM34 ∧
    Mcore.card = 3 ∧
    matchingWeight witnessW34 Mcore = 24 ∧
    IsMaxWeightMatching witnessG34 witnessW34 Mcore ∧
    IsMaxWeightMatching witnessG34 witnessW34 (kwokUnrestricted witnessG34 witnessW34) ∧
    matchingWeight witnessW34 (kwokUnrestricted witnessG34 witnessW34) = 24 ∧
    IsMaxWeightMatching witnessG34 witnessW34 (hungarianMWM witnessG34 witnessW34) ∧
    matchingWeight witnessW34 (hungarianMWM witnessG34 witnessW34) = 24 := by
  have hpr_opt : IsMaxWeightMatching witnessG34Pruned witnessW34
      ((pairToMatching (kwokCore witnessAdj34 witnessW34 true).pairL).filter
        fun e => witnessG34Pruned e = true) :=
    theorem_4_3_2 true witness34_adj_iff witness34_adj_nodup witness34_w_pos (by omega)
  have hpos_opt : IsMaxWeightMatching (posEdges witnessG34 witnessW34) witnessW34
      ((pairToMatching (kwokCore witnessAdj34 witnessW34 true).pairL).filter
        fun e => witnessG34Pruned e = true) :=
    isMaxWeightMatching_of_pruned witness34_isTopKPruned hpr_opt
  have hG_opt : IsMaxWeightMatching witnessG34 witnessW34
      ((pairToMatching (kwokCore witnessAdj34 witnessW34 true).pairL).filter
        fun e => witnessG34Pruned e = true) :=
    isMaxWeightMatching_of_posEdges hpos_opt
  have hkw_opt : IsMaxWeightMatching witnessG34 witnessW34
      (kwokUnrestricted witnessG34 witnessW34) :=
    kwok_unrestricted_correct witnessG34 witnessW34
  have hhung_opt : IsMaxWeightMatching witnessG34 witnessW34
      (hungarianMWM witnessG34 witnessW34) :=
    theorem_3_3_1_mwm witnessG34 witnessW34 (by omega)
  have hdrop1 : posEdges witnessG34 witnessW34 (⟨0, by omega⟩, ⟨3, by omega⟩) = true := by
    rw [posEdges_witness34_eq]; decide
  have hdrop2 : witnessG34Pruned (⟨0, by omega⟩, ⟨3, by omega⟩) = false := rfl
  have hstg : 1 ≤ (kwokCore witnessAdj34 witnessW34 true).cost.stages := by decide
  have hMeq : ((pairToMatching (kwokCore witnessAdj34 witnessW34 true).pairL).filter
      fun e => witnessG34Pruned e = true) = witnessM34 := by decide
  have hcard : witnessM34.card = 3 := by decide
  have hwt : matchingWeight witnessW34 witnessM34 = 24 := by decide
  have hkw_wt : matchingWeight witnessW34 (kwokUnrestricted witnessG34 witnessW34) = 24 := by
    have h1 := hG_opt.2 _ hkw_opt.1
    have h2 := hkw_opt.2 _ hG_opt.1
    rw [hMeq, hwt] at h1 h2
    exact le_antisymm h1 h2
  have hhung_wt : matchingWeight witnessW34 (hungarianMWM witnessG34 witnessW34) = 24 := by
    have h1 := hG_opt.2 _ hhung_opt.1
    have h2 := hhung_opt.2 _ hG_opt.1
    rw [hMeq, hwt] at h1 h2
    exact le_antisymm h1 h2
  exact ⟨hdrop1, hdrop2, hstg, hMeq, hMeq ▸ hcard, hMeq ▸ hwt, hG_opt, hkw_opt, hkw_wt,
    hhung_opt, hhung_wt⟩

/-! ### 3. Non-Degenerate Swapped `4 × 3` (`|R| < |L|`) Witness -/

/-- Witness for the `r < m` swapped branch of `kwokUnrestricted` on `Fin 4 × Fin 3`: returns a
maximum weight matching of exact optimal weight `24`. -/
theorem witness_4x3_kwok_unrestricted :
    let G43 := swapGraph witnessG34
    let w43 := swapWeight witnessW34
    IsMaxWeightMatching G43 w43 (kwokUnrestricted G43 w43) ∧
    matchingWeight w43 (kwokUnrestricted G43 w43) = 24 := by
  have hopt := kwok_unrestricted_correct (swapGraph witnessG34) (swapWeight witnessW34)
  have hG_opt := (witness_3x4_kwok_and_pruning).2.2.2.2.2.2.1
  have hMeq := (witness_3x4_kwok_and_pruning).2.2.2.1
  have hM34_opt : IsMaxWeightMatching witnessG34 witnessW34 witnessM34 := hMeq ▸ hG_opt
  have hM43_match : IsMatching (swapGraph witnessG34) (witnessM34.image Prod.swap) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      exact hM34_opt.1.1 (u, v) huv
    · intro v u1 u2 h1 h2
      obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
      dsimp only [Prod.swap] at heq1 heq2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      obtain ⟨hb, rfl⟩ := Prod.mk.inj heq2
      exact hM34_opt.1.2.2 a1 a2 b1 h1' (hb ▸ h2')
    · intro v1 v2 u h1 h2
      obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
      dsimp only [Prod.swap] at heq1 heq2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      obtain ⟨rfl, ha⟩ := Prod.mk.inj heq2
      exact hM34_opt.1.2.1 a1 b1 b2 h1' (ha ▸ h2')
  have hM43_wt : matchingWeight (swapWeight witnessW34) (witnessM34.image Prod.swap) = 24 := by
    decide
  have hle : matchingWeight (swapWeight witnessW34)
      (kwokUnrestricted (swapGraph witnessG34) (swapWeight witnessW34)) ≤ 24 := by
    have hback_match : IsMatching witnessG34
        ((kwokUnrestricted (swapGraph witnessG34) (swapWeight witnessW34)).image Prod.swap) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨⟨v, u⟩, hvu, rfl⟩ := Finset.mem_image.mp he
        exact hopt.1.1 (v, u) hvu
      · intro u v1 v2 h1 h2
        obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
        dsimp only [Prod.swap] at heq1 heq2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        obtain ⟨hb, rfl⟩ := Prod.mk.inj heq2
        exact hopt.1.2.2 a1 a2 b1 h1' (hb ▸ h2')
      · intro u1 u2 v h1 h2
        obtain ⟨⟨a1, b1⟩, h1', heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨a2, b2⟩, h2', heq2⟩ := Finset.mem_image.mp h2
        dsimp only [Prod.swap] at heq1 heq2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        obtain ⟨rfl, ha⟩ := Prod.mk.inj heq2
        exact hopt.1.2.1 a1 b1 b2 h1' (ha ▸ h2')
    have hwt_eq : matchingWeight witnessW34
        ((kwokUnrestricted (swapGraph witnessG34) (swapWeight witnessW34)).image Prod.swap) =
        matchingWeight (swapWeight witnessW34)
          (kwokUnrestricted (swapGraph witnessG34) (swapWeight witnessW34)) :=
      matchingWeight_image_swap witnessW34 _
    have hle' := hM34_opt.2 _ hback_match
    have hwt34 : matchingWeight witnessW34 witnessM34 = 24 := by decide
    rw [hwt_eq, hwt34] at hle'
    exact hle'
  have hge : 24 ≤ matchingWeight (swapWeight witnessW34)
      (kwokUnrestricted (swapGraph witnessG34) (swapWeight witnessW34)) :=
    hM43_wt ▸ hopt.2 _ hM43_match
  exact ⟨hopt, le_antisymm hle hge⟩

/-! ### 4. Real-Valued (`ℝ`) Bounded-Precision Witness (`Section 5.1`) -/

/-- Non-integer real weights `w(l, v) = (witnessW34 (l, v) : ℝ) / 2` lying on the precision grid
`ℤ · (1 / 2)` with maximum weight `N = 5`. -/
@[expose] noncomputable def witnessW34Real (e : Fin 3 × Fin 4) : ℝ :=
  (witnessW34 e : ℝ) * (1 / 2 : ℝ)

/-- Joint real-valued witness for `kwok_unrestricted_correct` and
`section_5_1_kwokCore_precision_bound` over `ℝ` with non-integer precision `p = 1 / 2` and maximum
weight `N = 5`. -/
theorem witness_real_precision :
    IsMaxWeightMatching witnessG34 witnessW34Real
      (kwokUnrestricted witnessG34 witnessW34Real) ∧
    (kwokCore witnessAdj34 witnessW34Real true).cost.stages ≤
      3 * min 3 (Nat.floor ((5 : ℝ) / (1 / 2 : ℝ))) := by
  have hw_pos : ∀ l v, witnessG34Pruned (l, v) = true → 0 < witnessW34Real (l, v) := by
    intro l v h
    unfold witnessW34Real
    have hz : (0 : ℝ) < (witnessW34 (l, v) : ℝ) := Int.cast_pos.mpr (witness34_w_pos l v h)
    positivity
  have hw_grid : ∀ l v, OnPrecisionGrid (1 / 2 : ℝ) (witnessW34Real (l, v)) := fun l v =>
    ⟨witnessW34 (l, v), by simp [witnessW34Real, zsmul_eq_mul]⟩
  have hw_le : ∀ l v, witnessW34Real (l, v) ≤ (5 : ℝ) := by
    intro l v
    unfold witnessW34Real
    have hz : witnessW34 (l, v) ≤ 10 := by revert l v; decide
    have hzr : (witnessW34 (l, v) : ℝ) ≤ (10 : ℝ) := by exact_mod_cast hz
    linarith
  have hprec := section_5_1_kwokCore_precision_bound (G0 := witnessG34Pruned) (adj := witnessAdj34)
    (w := witnessW34Real) (p := (1 / 2 : ℝ)) (N := (5 : ℝ)) true (by norm_num) (by norm_num)
    witness34_adj_iff witness34_adj_nodup hw_pos hw_grid hw_le (by omega) 7
  exact ⟨kwok_unrestricted_correct witnessG34 witnessW34Real, hprec.1⟩

end Papers.arxiv_2502_20889
