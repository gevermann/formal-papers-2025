module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2507_12199.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Strict Step-vs-Swap Trade-Off on `(P_6, K_{1,5})`

This module formalizes the strict step-vs-swap trade-off example from `arXiv:2507.12199v1` on the
6-vertex path hardware graph `H = SimpleGraph.pathGraph 6` and the 6-vertex star algorithm graph
`A = K_{1,5}` (represented both on `Fin 6` as `starFin6 = SimpleGraph.starGraph (0 : Fin 6)` and on
`Unit ⊕ Fin 5` as `SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`).

We construct:
- the graph isomorphism `starFin6IsoStarGraph` between `starFin6` and
  `SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)` (and `completeBipartiteGraph Unit (Fin 5)`),
- the explicit 2-step, 4-swap TMP solution `strictExampleSolTwoSteps`,
- the explicit 3-step, 3-swap TMP solution `strictExampleSolThreeSteps`,
and prove the exact optimal step and swap values via a neighbor-gain analysis on `pathGraph 6`:
- `MT(P_6, K_{1,5}) = 2`,
- `MS(P_6, K_{1,5}) = 3`,
- `MS(P_6, K_{1,5}, 2) = 4`,
- `MS(P_6, K_{1,5}, 3) = 3 < 4 = MS(P_6, K_{1,5}, 2)`.

## Main declarations

- `Papers.arxiv_2507_12199.starFin6`: the 6-vertex star graph on `Fin 6` centered at `0`.
- `Papers.arxiv_2507_12199.starFin6IsoStarGraph` and `starFin6IsoCompleteBipartite`: graph
  isomorphisms from `starFin6` to `SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)` and
  `completeBipartiteGraph Unit (Fin 5)`.
- `Papers.arxiv_2507_12199.strictExampleSolTwoSteps`: explicit 2-step, 4-swap solution.
- `Papers.arxiv_2507_12199.strictExampleSolThreeSteps`: explicit 3-step, 3-swap solution.
- `Papers.arxiv_2507_12199.minSwapsAt_pathGraph6_starFin6_two`,
  `minSwapsAt_pathGraph6_starFin6_three`, `minSwapsAt_pathGraph6_starFin6_three_lt_two`:
  `MS(P_6, K_{1,5}, 3) = 3 < 4 = MS(P_6, K_{1,5}, 2)` on `Fin 6`.
- `Papers.arxiv_2507_12199.minSteps_pathGraph6_starFin6` and `minSwaps_pathGraph6_starFin6`:
  `MT(P_6, K_{1,5}) = 2` and `MS(P_6, K_{1,5}) = 3` on `Fin 6`.
- `Papers.arxiv_2507_12199.minSwapsAt_pathGraph6_starGraph_two`,
  `minSwapsAt_pathGraph6_starGraph_three`, `minSwapsAt_pathGraph6_starGraph_three_lt_two`,
  `minSteps_pathGraph6_starGraph`, `minSwaps_pathGraph6_starGraph`: corresponding identities on
  `SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`.

## Source correspondence

- `ex:strict_ieq`, `fig:counterexample_graphs`, and `fig:counterexample_sol1`
  (`content.tex` lines 273–295): `starFin6`, `starFin6IsoStarGraph`, `strictExampleSolTwoSteps`,
  `strictExampleSolThreeSteps`, `minSwapsAt_pathGraph6_starFin6_two`,
  `minSwapsAt_pathGraph6_starFin6_three`, `minSwapsAt_pathGraph6_starFin6_three_lt_two`,
  `minSteps_pathGraph6_starFin6`, `minSwaps_pathGraph6_starFin6`,
  `minSwapsAt_pathGraph6_starGraph_two`, `minSwapsAt_pathGraph6_starGraph_three`,
  `minSwapsAt_pathGraph6_starGraph_three_lt_two`, `minSteps_pathGraph6_starGraph`,
  `minSwaps_pathGraph6_starGraph`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Six-Vertex Star Graph Carrier and Isomorphisms -/

/-- The 6-vertex star graph `K_{1,5}` on `Fin 6` with center vertex `0 : Fin 6` adjacent to the
five leaf vertices `1, 2, 3, 4, 5`. -/
def starFin6 : SimpleGraph (Fin 6) := SimpleGraph.starGraph (0 : Fin 6)

theorem starFin6_def : starFin6 = SimpleGraph.starGraph (0 : Fin 6) := by rfl

@[simp, grind =]
theorem starFin6_adj (u v : Fin 6) :
    starFin6.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) :=
  SimpleGraph.starGraph_adj

/-- Explicit bijection identifying `0 : Fin 6` with the star center `Sum.inl ()` and
`1, ..., 5 : Fin 6` with the five leaves `Sum.inr i` (`i : Fin 5`). -/
def fin6EquivUnitSumFin5 : Fin 6 ≃ Unit ⊕ Fin 5 where
  toFun i := if h : i = 0 then Sum.inl () else Sum.inr ⟨i.1 - 1, by omega⟩
  invFun
    | Sum.inl () => 0
    | Sum.inr j => ⟨j.1 + 1, by omega⟩
  left_inv i := by
    by_cases h : i = 0
    · subst h; rfl
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      have hi : 0 < i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h)
      omega
  right_inv
    | Sum.inl () => rfl
    | Sum.inr j => by
      have hj : (⟨j.1 + 1, by omega⟩ : Fin 6) ≠ 0 := by
        intro h; exact Nat.succ_ne_zero j.1 (congrArg Fin.val h)
      simp only [hj, ↓reduceDIte]
      congr 1

@[simp, grind =]
theorem fin6EquivUnitSumFin5_zero : fin6EquivUnitSumFin5 0 = Sum.inl () := by rfl

@[simp, grind =]
theorem fin6EquivUnitSumFin5_eq_inl_iff (u : Fin 6) :
    fin6EquivUnitSumFin5 u = Sum.inl () ↔ u = 0 := by
  constructor
  · intro h
    exact fin6EquivUnitSumFin5.injective (h.trans fin6EquivUnitSumFin5_zero.symm)
  · rintro rfl; rfl

/-- Graph isomorphism between `starFin6` on `Fin 6` and
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
def starFin6IsoStarGraph : starFin6 ≃g SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5) where
  toEquiv := fin6EquivUnitSumFin5
  map_rel_iff' {u v} := by
    simp [SimpleGraph.starGraph_adj, starFin6_adj, fin6EquivUnitSumFin5.injective.ne_iff]

/-- Graph isomorphism between `starFin6` on `Fin 6` and the complete bipartite star graph
`completeBipartiteGraph Unit (Fin 5)`. -/
def starFin6IsoCompleteBipartite :
    starFin6 ≃g completeBipartiteGraph Unit (Fin 5) :=
  SimpleGraph.starGraph_inl_unitMk (V := Fin 5) ▸ starFin6IsoStarGraph

/-! ### Explicit Two-Step Four-Swap and Three-Step Three-Swap Solutions -/

private def strictTwoStepM₀ : Finset (Sym2 (Fin 6)) := {s(0, 1), s(3, 4)}

private def strictTwoStepM₁ : Finset (Sym2 (Fin 6)) := {s(2, 3), s(4, 5)}

private theorem isMatchingSet_strictTwoStepM₀ :
    IsMatchingSet (SimpleGraph.pathGraph 6) strictTwoStepM₀ := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · simp only [strictTwoStepM₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
  · simp only [strictTwoStepM₀, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact hne rfl
    · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
    · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
    · exact hne rfl

private theorem isMatchingSet_strictTwoStepM₁ :
    IsMatchingSet (SimpleGraph.pathGraph 6) strictTwoStepM₁ := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · simp only [strictTwoStepM₁, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
  · simp only [strictTwoStepM₁, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact hne rfl
    · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
    · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
    · exact hne rfl

private theorem matchingPerm_strictTwoStepM₀_two : matchingPerm strictTwoStepM₀ 2 = 2 := by
  refine matchingPerm_apply_of_not_mem isMatchingSet_strictTwoStepM₀ fun w hmem ↦ ?_
  simp only [strictTwoStepM₀, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  omega

private theorem matchingPerm_strictTwoStepM₀_five : matchingPerm strictTwoStepM₀ 5 = 5 := by
  refine matchingPerm_apply_of_not_mem isMatchingSet_strictTwoStepM₀ fun w hmem ↦ ?_
  simp only [strictTwoStepM₀, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
  omega

/-- Explicit 2-step, 4-swap TMP solution to `(SimpleGraph.pathGraph 6, starFin6)`:
center token `0` starts at vertex `2` (meeting tokens `1` and `3` at `t = 0`), stays at `2` while
`{s(0, 1), s(3, 4)}` brings tokens `2` and `4` to `{1, 3}` at `t = 1`, and swaps along `s(2, 3)`
while `s(4, 5)` brings token `5` to `4` at `t = 2`. -/
noncomputable def strictExampleSolTwoSteps : Solution (SimpleGraph.pathGraph 6) starFin6 where
  init := Equiv.swap (0 : Fin 6) (2 : Fin 6)
  matchings := [strictTwoStepM₀, strictTwoStepM₁]
  isMatching M hM := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact isMatchingSet_strictTwoStepM₀
    · exact isMatchingSet_strictTwoStepM₁
  adj_cond p q hpq := by
    suffices hleaf : ∀ r : Fin 6, r ≠ 0 →
        ∃ t ≤ ([strictTwoStepM₀, strictTwoStepM₁] : List (Finset (Sym2 (Fin 6)))).length,
          (SimpleGraph.pathGraph 6).Adj
            (stepBijection (Equiv.swap 0 2) [strictTwoStepM₀, strictTwoStepM₁] t 0)
            (stepBijection (Equiv.swap 0 2) [strictTwoStepM₀, strictTwoStepM₁] t r) by
      obtain ⟨hne, hp0 | hq0⟩ := (starFin6_adj p q).mp hpq
      · subst hp0
        exact hleaf q hne.symm
      · subst hq0
        obtain ⟨t, ht, hadj⟩ := hleaf p hne
        exact ⟨t, ht, hadj.symm⟩
    intro r hr0
    have hM₀_0 : matchingPerm strictTwoStepM₀ 0 = 1 :=
      matchingPerm_apply_of_mem isMatchingSet_strictTwoStepM₀ (by simp [strictTwoStepM₀])
    have hM₀_4 : matchingPerm strictTwoStepM₀ 4 = 3 :=
      matchingPerm_apply_of_mem_right isMatchingSet_strictTwoStepM₀ (by simp [strictTwoStepM₀])
    have hM₁_2 : matchingPerm strictTwoStepM₁ 2 = 3 :=
      matchingPerm_apply_of_mem isMatchingSet_strictTwoStepM₁ (by simp [strictTwoStepM₁])
    have hM₁_5 : matchingPerm strictTwoStepM₁ 5 = 4 :=
      matchingPerm_apply_of_mem_right isMatchingSet_strictTwoStepM₁ (by simp [strictTwoStepM₁])
    fin_cases r
    · exact absurd rfl hr0
    · exact ⟨0, by simp, by simp [Equiv.swap_apply_def, SimpleGraph.pathGraph_adj]⟩
    · refine ⟨1, by simp, ?_⟩
      simp [matchingPerm_strictTwoStepM₀_two, hM₀_0, SimpleGraph.pathGraph_adj]
    · exact ⟨0, by simp, by simp [Equiv.swap_apply_def, SimpleGraph.pathGraph_adj]⟩
    · refine ⟨1, by simp, ?_⟩
      simp [Equiv.swap_apply_def, matchingPerm_strictTwoStepM₀_two, hM₀_4,
        SimpleGraph.pathGraph_adj]
    · refine ⟨2, by simp, ?_⟩
      simp [Equiv.swap_apply_def, matchingPerm_strictTwoStepM₀_two,
        matchingPerm_strictTwoStepM₀_five, hM₁_2, hM₁_5, SimpleGraph.pathGraph_adj]

@[simp, grind =]
theorem strictExampleSolTwoSteps_numSteps : strictExampleSolTwoSteps.numSteps = 2 := by
  simp [strictExampleSolTwoSteps]

@[simp, grind =]
theorem strictExampleSolTwoSteps_numSwaps : strictExampleSolTwoSteps.numSwaps = 4 := by
  have hc₀ : strictTwoStepM₀.card = 2 := by decide
  have hc₁ : strictTwoStepM₁.card = 2 := by decide
  simp [strictExampleSolTwoSteps, hc₀, hc₁]

/-- Explicit 3-step, 3-swap TMP solution to `(SimpleGraph.pathGraph 6, starFin6)`:
center token `0` starts at vertex `1` and traverses `1 → 2 → 3 → 4` via three single swaps
`{s(1, 2)}`, `{s(2, 3)}`, `{s(3, 4)}`. -/
noncomputable def strictExampleSolThreeSteps : Solution (SimpleGraph.pathGraph 6) starFin6 where
  init := Equiv.swap (0 : Fin 6) (1 : Fin 6)
  matchings := [{s(1, 2)}, {s(2, 3)}, {s(3, 4)}]
  isMatching M hM := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl <;>
      exact isMatchingSet_singleton.mpr (by simp [SimpleGraph.pathGraph_adj])
  adj_cond p q hpq := by
    suffices hleaf : ∀ r : Fin 6, r ≠ 0 →
        ∃ t ≤ ([({s(1, 2)} : Finset (Sym2 (Fin 6))), {s(2, 3)}, {s(3, 4)}]).length,
          (SimpleGraph.pathGraph 6).Adj
            (stepBijection (Equiv.swap 0 1) [{s(1, 2)}, {s(2, 3)}, {s(3, 4)}] t 0)
            (stepBijection (Equiv.swap 0 1) [{s(1, 2)}, {s(2, 3)}, {s(3, 4)}] t r) by
      obtain ⟨hne, hp0 | hq0⟩ := (starFin6_adj p q).mp hpq
      · subst hp0
        exact hleaf q hne.symm
      · subst hq0
        obtain ⟨t, ht, hadj⟩ := hleaf p hne
        exact ⟨t, ht, hadj.symm⟩
    intro r hr0
    fin_cases r
    · exact absurd rfl hr0
    · exact ⟨0, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
    · exact ⟨0, by simp, by simp [Equiv.swap_apply_def, SimpleGraph.pathGraph_adj]⟩
    · refine ⟨1, by simp, ?_⟩
      have h3 : edgeSwap s((1 : Fin 6), 2) 3 = 3 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      simp [Equiv.swap_apply_def, h3, SimpleGraph.pathGraph_adj]
    · refine ⟨2, by simp, ?_⟩
      have h4a : edgeSwap s((1 : Fin 6), 2) 4 = 4 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      have h4b : edgeSwap s((2 : Fin 6), 3) 4 = 4 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      simp [Equiv.swap_apply_def, h4a, h4b, SimpleGraph.pathGraph_adj]
    · refine ⟨3, by simp, ?_⟩
      have h5a : edgeSwap s((1 : Fin 6), 2) 5 = 5 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      have h5b : edgeSwap s((2 : Fin 6), 3) 5 = 5 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      have h5c : edgeSwap s((3 : Fin 6), 4) 5 = 5 :=
        edgeSwap_apply_of_ne_of_ne (by decide) (by decide)
      simp [Equiv.swap_apply_def, h5a, h5b, h5c, SimpleGraph.pathGraph_adj]

@[simp, grind =]
theorem strictExampleSolThreeSteps_numSteps : strictExampleSolThreeSteps.numSteps = 3 := by
  simp [strictExampleSolThreeSteps]

@[simp, grind =]
theorem strictExampleSolThreeSteps_numSwaps : strictExampleSolThreeSteps.numSwaps = 3 := by
  simp [strictExampleSolThreeSteps]

/-- Direct witness of the step-vs-swap trade-off between `strictExampleSolTwoSteps` and
`strictExampleSolThreeSteps`: `strictExampleSolThreeSteps` uses strictly more steps (`3 > 2`)
while requiring strictly fewer swaps (`3 < 4`). -/
theorem strictExample_solutions_tradeoff :
    strictExampleSolTwoSteps.numSteps < strictExampleSolThreeSteps.numSteps ∧
      strictExampleSolThreeSteps.numSwaps < strictExampleSolTwoSteps.numSwaps := by
  simp

/-- Transported 2-step, 4-swap solution on `(pathGraph 6, starGraph (Sum.inl ()))`. -/
noncomputable def strictExampleSolTwoStepsStarGraph :
    Solution (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) :=
  strictExampleSolTwoSteps.mapIso SimpleGraph.Iso.refl starFin6IsoStarGraph

/-- Transported 3-step, 3-swap solution on `(pathGraph 6, starGraph (Sum.inl ()))`. -/
noncomputable def strictExampleSolThreeStepsStarGraph :
    Solution (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) :=
  strictExampleSolThreeSteps.mapIso SimpleGraph.Iso.refl starFin6IsoStarGraph

@[simp, grind =]
theorem strictExampleSolTwoStepsStarGraph_numSteps :
    strictExampleSolTwoStepsStarGraph.numSteps = 2 := by
  simp [strictExampleSolTwoStepsStarGraph]

@[simp, grind =]
theorem strictExampleSolTwoStepsStarGraph_numSwaps :
    strictExampleSolTwoStepsStarGraph.numSwaps = 4 := by
  simp [strictExampleSolTwoStepsStarGraph]

@[simp, grind =]
theorem strictExampleSolThreeStepsStarGraph_numSteps :
    strictExampleSolThreeStepsStarGraph.numSteps = 3 := by
  simp [strictExampleSolThreeStepsStarGraph]

@[simp, grind =]
theorem strictExampleSolThreeStepsStarGraph_numSwaps :
    strictExampleSolThreeStepsStarGraph.numSwaps = 3 := by
  simp [strictExampleSolThreeStepsStarGraph]

/-! ### Neighbor-Gain Analysis and Lower Bounds on `(P_6, K_{1,5})` -/

private def adjTokens (f : Fin 6 ≃ Fin 6) : Finset (Fin 6) :=
  ((SimpleGraph.pathGraph 6).neighborFinset (f 0)).map f.symm.toEmbedding

private theorem mem_adjTokens_iff (f : Fin 6 ≃ Fin 6) (q : Fin 6) :
    q ∈ adjTokens f ↔ (SimpleGraph.pathGraph 6).Adj (f 0) (f q) := by
  simp only [adjTokens, Finset.mem_map, Equiv.coe_toEmbedding, SimpleGraph.mem_neighborFinset]
  exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun h ↦ ⟨f q, h, f.symm_apply_apply q⟩⟩

private theorem zero_notMem_adjTokens (f : Fin 6 ≃ Fin 6) : 0 ∉ adjTokens f := by
  rw [mem_adjTokens_iff]
  exact (SimpleGraph.pathGraph 6).loopless.irrefl _

private theorem card_neighborFinset_pathGraph6_le_two (u : Fin 6) :
    ((SimpleGraph.pathGraph 6).neighborFinset u).card ≤ 2 := by
  fin_cases u <;> decide

private theorem card_adjTokens_le_two (f : Fin 6 ≃ Fin 6) : (adjTokens f).card ≤ 2 := by
  rw [adjTokens, Finset.card_map]
  exact card_neighborFinset_pathGraph6_le_two (f 0)

private theorem pathGraph6_no_triangle {u x y : Fin 6}
    (hux : (SimpleGraph.pathGraph 6).Adj u x) (huy : (SimpleGraph.pathGraph 6).Adj u y) :
    ¬ (SimpleGraph.pathGraph 6).Adj x y := by
  rw [SimpleGraph.pathGraph_adj] at hux huy ⊢
  omega

/-- One-step neighbor-gain bound in Case B: when center token `0` swaps along `s(u, v) ∈ M`,
the token previously at `v` was already adjacent to `0`, so at most one new neighbor is met. -/
private theorem card_adjTokens_sdiff_le_one_of_mem (f : Fin 6 ≃ Fin 6)
    {M : Finset (Sym2 (Fin 6))} (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M)
    {v : Fin 6} (huv : s(f 0, v) ∈ M) :
    (adjTokens (f.trans (matchingPerm M)) \ adjTokens f).card ≤ 1 := by
  set f' := f.trans (matchingPerm M)
  have hf'0 : f' 0 = v := matchingPerm_apply_of_mem hM huv
  have hadj_uv : (SimpleGraph.pathGraph 6).Adj (f 0) v := hM.adj_of_mem huv
  have hsub : adjTokens f' \ adjTokens f ⊆
      (((SimpleGraph.pathGraph 6).neighborFinset v).erase (f 0)).map f'.symm.toEmbedding := by
    intro q hq
    obtain ⟨hq', hnq⟩ := Finset.mem_sdiff.mp hq
    rw [mem_adjTokens_iff, hf'0] at hq'
    rw [mem_adjTokens_iff] at hnq
    refine Finset.mem_map.mpr ⟨f' q, Finset.mem_erase.mpr ⟨?_, ?_⟩, f'.symm_apply_apply q⟩
    · intro hEq
      have hfq : f q = v := by
        have h1 : matchingPerm M (f q) = f 0 := hEq
        have h2 := congrArg (matchingPerm M) h1
        rwa [matchingPerm_self_comp hM, matchingPerm_apply_of_mem hM huv] at h2
      exact hnq (hfq ▸ hadj_uv)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hq'
  have hu_mem : f 0 ∈ (SimpleGraph.pathGraph 6).neighborFinset v :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_uv.symm
  have herase : (((SimpleGraph.pathGraph 6).neighborFinset v).erase (f 0)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hu_mem]
    have hle := card_neighborFinset_pathGraph6_le_two v
    omega
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact herase)

/-- One-step neighbor-gain bound in Case A: when center token `0` stays fixed
(`∀ v, s(f 0, v) ∉ M`), every newly met neighbor sits on an edge of `M`, and triangle-freeness of
`pathGraph 6` ensures distinct new neighbors lie on distinct edges of `M`. -/
private theorem card_adjTokens_sdiff_le_card_of_not_mem (f : Fin 6 ≃ Fin 6)
    {M : Finset (Sym2 (Fin 6))} (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M)
    (hu : ∀ v, s(f 0, v) ∉ M) :
    (adjTokens (f.trans (matchingPerm M)) \ adjTokens f).card ≤ M.card := by
  set f' := f.trans (matchingPerm M)
  set D := adjTokens f' \ adjTokens f
  have hf'0 : f' 0 = f 0 := matchingPerm_apply_of_not_mem hM hu
  have hcov : D ⊆ M.biUnion fun e ↦ D.filter fun q ↦ f' q ∈ e := by
    intro q hq
    obtain ⟨hq', hnq⟩ := Finset.mem_sdiff.mp hq
    rw [mem_adjTokens_iff, hf'0] at hq'
    rw [mem_adjTokens_iff] at hnq
    have hex : ∃ w, s(f' q, w) ∈ M := by
      by_contra hnot
      push Not at hnot
      have hfix : f q = f' q := by
        have h1 : matchingPerm M (f q) = f' q := rfl
        have h2 := congrArg (matchingPerm M) h1
        rwa [matchingPerm_self_comp hM, matchingPerm_apply_of_not_mem hM hnot] at h2
      exact hnq (hfix ▸ hq')
    obtain ⟨w, hw⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨s(f' q, w), hw, Finset.mem_filter.mpr ⟨hq, Sym2.mem_mk_left _ _⟩⟩
  have hle1 : ∀ e ∈ M, (D.filter fun q ↦ f' q ∈ e).card ≤ 1 := by
    intro e he
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
    by_contra hne
    obtain ⟨hq₁D, hq₁e⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂D, hq₂e⟩ := Finset.mem_filter.mp hq₂
    have hadj₁ : (SimpleGraph.pathGraph 6).Adj (f 0) (f' q₁) := by
      simpa [hf'0, mem_adjTokens_iff] using (Finset.mem_sdiff.mp hq₁D).1
    have hadj₂ : (SimpleGraph.pathGraph 6).Adj (f 0) (f' q₂) := by
      simpa [hf'0, mem_adjTokens_iff] using (Finset.mem_sdiff.mp hq₂D).1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (SimpleGraph.pathGraph 6).Adj a b := hM.adj_of_mem he
      have hne' : f' q₁ ≠ f' q₂ := f'.injective.ne hne
      rcases Sym2.mem_iff.mp hq₁e with h₁ | h₁ <;> rcases Sym2.mem_iff.mp hq₂e with h₂ | h₂
      · exact hne' (h₁.trans h₂.symm)
      · exact pathGraph6_no_triangle hadj₁ hadj₂ (h₁.symm ▸ h₂.symm ▸ hab)
      · exact pathGraph6_no_triangle hadj₁ hadj₂ (h₁.symm ▸ h₂.symm ▸ hab.symm)
      · exact hne' (h₁.trans h₂.symm)
  calc D.card
      ≤ (M.biUnion fun e ↦ D.filter fun q ↦ f' q ∈ e).card := Finset.card_le_card hcov
    _ ≤ ∑ e ∈ M, (D.filter fun q ↦ f' q ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, 1 := Finset.sum_le_sum hle1
    _ = M.card := by simp

/-- Across any matching `M` in `pathGraph 6`, the number of newly met neighbors of center token `0`
is at most `M.card`. -/
private theorem card_adjTokens_sdiff_le_card (f : Fin 6 ≃ Fin 6)
    {M : Finset (Sym2 (Fin 6))} (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M) :
    (adjTokens (f.trans (matchingPerm M)) \ adjTokens f).card ≤ M.card := by
  by_cases hex : ∃ v, s(f 0, v) ∈ M
  · obtain ⟨v, huv⟩ := hex
    have hpos : 1 ≤ M.card := Finset.one_le_card.mpr ⟨s(f 0, v), huv⟩
    exact (card_adjTokens_sdiff_le_one_of_mem f hM huv).trans hpos
  · push Not at hex
    exact card_adjTokens_sdiff_le_card_of_not_mem f hM hex

private noncomputable def seenAll :
    (Fin 6 ≃ Fin 6) → List (Finset (Sym2 (Fin 6))) → Finset (Fin 6)
  | f, [] => adjTokens f
  | f, M :: L => adjTokens f ∪ seenAll (f.trans (matchingPerm M)) L

private theorem adjTokens_subset_seenAll (f : Fin 6 ≃ Fin 6)
    (L : List (Finset (Sym2 (Fin 6)))) : adjTokens f ⊆ seenAll f L := by
  cases L with
  | nil => exact Finset.Subset.refl _
  | cons _ _ => exact Finset.subset_union_left

private theorem mem_seenAll_iff (f : Fin 6 ≃ Fin 6) (L : List (Finset (Sym2 (Fin 6))))
    (q : Fin 6) :
    q ∈ seenAll f L ↔
      ∃ t ≤ L.length,
        (SimpleGraph.pathGraph 6).Adj (stepBijection f L t 0) (stepBijection f L t q) := by
  induction L generalizing f with
  | nil =>
    simp only [seenAll, mem_adjTokens_iff, List.length_nil, Nat.le_zero_eq, exists_eq_left,
      stepBijection_zero]
  | cons M L' ih =>
    simp only [seenAll, Finset.mem_union, mem_adjTokens_iff, ih]
    constructor
    · rintro (h0 | ⟨t', ht', hadj⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using h0⟩
      · exact ⟨t' + 1, Nat.succ_le_succ ht', by simpa using hadj⟩
    · rintro ⟨t, ht, hadj⟩
      cases t with
      | zero => exact Or.inl (by simpa using hadj)
      | succ t' =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
        exact Or.inr ⟨t', ht, by simpa using hadj⟩

private theorem card_seenAll_solution_eq_five
    (S : Solution (SimpleGraph.pathGraph 6) starFin6) :
    (seenAll S.init S.matchings).card = 5 := by
  have heq : seenAll S.init S.matchings = ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by
    ext q
    rw [mem_seenAll_iff]
    constructor
    · rintro ⟨t, _, hadj⟩
      have hne : q ≠ 0 := fun h ↦ by
        subst h
        exact (SimpleGraph.pathGraph 6).loopless.irrefl _ hadj
      fin_cases q
      · exact absurd rfl hne
      all_goals decide
    · intro hq
      have hne : (0 : Fin 6) ≠ q := by
        fin_cases q <;> simp at hq ⊢
      exact S.adj_cond ((starFin6_adj 0 q).mpr ⟨hne, Or.inl rfl⟩)
  rw [heq]
  decide

private theorem card_seenAll_le_two_add_sum (f : Fin 6 ≃ Fin 6)
    (L : List (Finset (Sym2 (Fin 6))))
    (hL : ∀ M ∈ L, IsMatchingSet (SimpleGraph.pathGraph 6) M) :
    (seenAll f L).card ≤ 2 + (L.map Finset.card).sum := by
  induction L generalizing f with
  | nil =>
    simpa [seenAll] using card_adjTokens_le_two f
  | cons M L' ih =>
    have hM : IsMatchingSet (SimpleGraph.pathGraph 6) M := hL M List.mem_cons_self
    let f₂ := f.trans (matchingPerm M)
    have hf_inv : f₂.trans (matchingPerm M) = f :=
      Equiv.ext fun q ↦ matchingPerm_self_comp hM (f q)
    have hsub : seenAll f (M :: L') ⊆ seenAll f₂ L' ∪ (adjTokens f \ adjTokens f₂) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq0 | hq'
      · by_cases hq2 : q ∈ adjTokens f₂
        · exact Finset.mem_union_left _ (adjTokens_subset_seenAll f₂ L' hq2)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq0, hq2⟩)
      · exact Finset.mem_union_left _ hq'
    have hgain : (adjTokens f \ adjTokens f₂).card ≤ M.card := by
      rw [← hf_inv]
      exact card_adjTokens_sdiff_le_card f₂ hM
    have hih := ih f₂ fun M' hM' ↦ hL M' (List.mem_cons_of_mem M hM')
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem card_seenAll_le_two_add_two_mul_length (f : Fin 6 ≃ Fin 6)
    (L : List (Finset (Sym2 (Fin 6)))) :
    (seenAll f L).card ≤ 2 + 2 * L.length := by
  induction L generalizing f with
  | nil =>
    simpa [seenAll] using card_adjTokens_le_two f
  | cons M L' ih =>
    have hcard : (seenAll f (M :: L')).card ≤
        (adjTokens f).card + (seenAll (f.trans (matchingPerm M)) L').card :=
      Finset.card_union_le _ _
    have h0 := card_adjTokens_le_two f
    have hih := ih (f.trans (matchingPerm M))
    simp only [List.length_cons]
    omega

/-- Every solution to `(SimpleGraph.pathGraph 6, starFin6)` uses at least `2` steps. -/
theorem two_le_numSteps_pathGraph6_starFin6
    (S : Solution (SimpleGraph.pathGraph 6) starFin6) : 2 ≤ S.numSteps := by
  have h5 := card_seenAll_solution_eq_five S
  have hle := card_seenAll_le_two_add_two_mul_length S.init S.matchings
  rw [S.numSteps_def]
  omega

/-- Every solution to `(SimpleGraph.pathGraph 6, starFin6)` uses at least `3` swaps. -/
theorem three_le_numSwaps_pathGraph6_starFin6
    (S : Solution (SimpleGraph.pathGraph 6) starFin6) : 3 ≤ S.numSwaps := by
  have h5 := card_seenAll_solution_eq_five S
  have hle := card_seenAll_le_two_add_sum S.init S.matchings S.isMatching
  rw [S.numSwaps_def]
  omega

/-- Classification of 2-edge matchings on `pathGraph 6` achieving maximum neighbor gain `+2`:
either center token `0` is fixed at `2` under `{s(0, 1), s(3, 4)}`, or fixed at `3` under
`{s(1, 2), s(4, 5)}`. -/
private theorem eq_two_step_config_of_gain_two (f : Fin 6 ≃ Fin 6)
    {M : Finset (Sym2 (Fin 6))} (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M)
    (hcard : M.card = 2)
    (hgain : (adjTokens (f.trans (matchingPerm M)) \ adjTokens f).card = 2) :
    (f 0 = 2 ∧ M = {s(0, 1), s(3, 4)}) ∨ (f 0 = 3 ∧ M = {s(1, 2), s(4, 5)}) := by
  let f' := f.trans (matchingPerm M)
  have hu_not : ∀ v, s(f 0, v) ∉ M := by
    intro v huv
    have h1 := card_adjTokens_sdiff_le_one_of_mem f hM huv
    omega
  have hf'0 : f' 0 = f 0 := matchingPerm_apply_of_not_mem hM hu_not
  have hcard_f' : (adjTokens f').card = 2 := by
    have hle1 : (adjTokens f' \ adjTokens f).card ≤ (adjTokens f').card :=
      Finset.card_le_card Finset.sdiff_subset
    have hle2 : (adjTokens f').card ≤ 2 := card_adjTokens_le_two f'
    have hg : (adjTokens f' \ adjTokens f).card = 2 := hgain
    omega
  have hdeg2 : ((SimpleGraph.pathGraph 6).neighborFinset (f 0)).card = 2 := by
    have hc := hcard_f'
    rwa [adjTokens, Finset.card_map, hf'0] at hc
  have hsdiff_eq : adjTokens f' \ adjTokens f = adjTokens f' := by
    apply Finset.eq_of_subset_of_card_le Finset.sdiff_subset
    have hg : (adjTokens f' \ adjTokens f).card = 2 := hgain
    omega
  have hcov_nbr : ∀ x ∈ (SimpleGraph.pathGraph 6).neighborFinset (f 0),
      ∃ y : Fin 6, s(x, y) ∈ M ∧ (SimpleGraph.pathGraph 6).Adj x y ∧ y ≠ f 0 := by
    intro x hx
    let q := f'.symm x
    have hq_in : q ∈ adjTokens f' := by
      rw [mem_adjTokens_iff, hf'0, f'.apply_symm_apply]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hx
    have hq_not : q ∉ adjTokens f := (Finset.mem_sdiff.mp (hsdiff_eq ▸ hq_in)).2
    have hex : ∃ y, s(x, y) ∈ M := by
      by_contra hnot
      push Not at hnot
      have hfq : f q = x := by
        have h1 : matchingPerm M (f q) = x := f'.apply_symm_apply x
        have h2 := congrArg (matchingPerm M) h1
        rwa [matchingPerm_self_comp hM, matchingPerm_apply_of_not_mem hM hnot] at h2
      rw [mem_adjTokens_iff] at hq_not
      exact hq_not (hfq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hx)
    obtain ⟨y, hxy⟩ := hex
    exact ⟨y, hxy, hM.adj_of_mem hxy, fun hyu ↦ hu_not x (Sym2.eq_swap ▸ hyu ▸ hxy)⟩
  generalize hfu : f 0 = u at hdeg2 hcov_nbr ⊢
  fin_cases u
  · exfalso; revert hdeg2; decide
  · exfalso
    obtain ⟨y, _, hadj, hy⟩ := hcov_nbr 0 (by decide)
    fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]
  · left
    refine ⟨rfl, ?_⟩
    obtain ⟨y₁, hm₁, hadj₁, hy₁⟩ := hcov_nbr 1 (by decide)
    obtain ⟨y₂, hm₂, hadj₂, hy₂⟩ := hcov_nbr 3 (by decide)
    have hy₁_eq : y₁ = 0 := by fin_cases y₁ <;> simp_all [SimpleGraph.pathGraph_adj]
    have hy₂_eq : y₂ = 4 := by fin_cases y₂ <;> simp_all [SimpleGraph.pathGraph_adj]
    subst hy₁_eq hy₂_eq
    have h01 : s((0 : Fin 6), 1) ∈ M := Sym2.eq_swap ▸ hm₁
    have hsub : ({s(0, 1), s(3, 4)} : Finset (Sym2 (Fin 6))) ⊆ M := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact h01
      · exact (Finset.mem_singleton.mp he') ▸ hm₂
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨y₁, hm₁, hadj₁, hy₁⟩ := hcov_nbr 2 (by decide)
    obtain ⟨y₂, hm₂, hadj₂, hy₂⟩ := hcov_nbr 4 (by decide)
    have hy₁_eq : y₁ = 1 := by fin_cases y₁ <;> simp_all [SimpleGraph.pathGraph_adj]
    have hy₂_eq : y₂ = 5 := by fin_cases y₂ <;> simp_all [SimpleGraph.pathGraph_adj]
    subst hy₁_eq hy₂_eq
    have h12 : s((1 : Fin 6), 2) ∈ M := Sym2.eq_swap ▸ hm₁
    have hsub : ({s(1, 2), s(4, 5)} : Finset (Sym2 (Fin 6))) ⊆ M := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact h12
      · exact (Finset.mem_singleton.mp he') ▸ hm₂
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
  · exfalso
    obtain ⟨y, _, hadj, hy⟩ := hcov_nbr 5 (by decide)
    fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]
  · exfalso; revert hdeg2; decide

private theorem not_adj_edgeSwap_two_five {e : Sym2 (Fin 6)}
    (he : e ∈ (SimpleGraph.pathGraph 6).edgeSet) :
    ¬ (SimpleGraph.pathGraph 6).Adj (edgeSwap e 2) (edgeSwap e 5) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (SimpleGraph.pathGraph 6).Adj a b :=
      ((SimpleGraph.pathGraph 6).mem_edgeSet).mp he
    rw [edgeSwap_pair_eq_swap]
    fin_cases a <;> fin_cases b <;> revert hab <;> decide

private theorem not_adj_edgeSwap_three_zero {e : Sym2 (Fin 6)}
    (he : e ∈ (SimpleGraph.pathGraph 6).edgeSet) :
    ¬ (SimpleGraph.pathGraph 6).Adj (edgeSwap e 3) (edgeSwap e 0) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (SimpleGraph.pathGraph 6).Adj a b :=
      ((SimpleGraph.pathGraph 6).mem_edgeSet).mp he
    rw [edgeSwap_pair_eq_swap]
    fin_cases a <;> fin_cases b <;> revert hab <;> decide

private theorem matchingPerm_pair_two_five {M : Finset (Sym2 (Fin 6))}
    (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M) (hEq : M = {s(0, 1), s(3, 4)}) :
    matchingPerm M 2 = 2 ∧ matchingPerm M 5 = 5 := by
  subst hEq
  refine ⟨matchingPerm_apply_of_not_mem hM fun w hm ↦ ?_,
    matchingPerm_apply_of_not_mem hM fun w hm ↦ ?_⟩ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    omega

private theorem matchingPerm_pair_three_zero {M : Finset (Sym2 (Fin 6))}
    (hM : IsMatchingSet (SimpleGraph.pathGraph 6) M) (hEq : M = {s(1, 2), s(4, 5)}) :
    matchingPerm M 3 = 3 ∧ matchingPerm M 0 = 0 := by
  subst hEq
  refine ⟨matchingPerm_apply_of_not_mem hM fun w hm ↦ ?_,
    matchingPerm_apply_of_not_mem hM fun w hm ↦ ?_⟩ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    omega

/-- Key 2-step lower bound: every 2-step solution to `(SimpleGraph.pathGraph 6, starFin6)`
requires at least `4` swaps. -/
theorem four_le_numSwaps_of_numSteps_eq_two
    (S : Solution (SimpleGraph.pathGraph 6) starFin6) (hS : S.numSteps = 2) :
    4 ≤ S.numSwaps := by
  by_contra hlt
  rcases hmatch : S.matchings with _ | ⟨M₀, _ | ⟨M₁, _ | _⟩⟩
  · rw [S.numSteps_def, hmatch] at hS; simp at hS
  · rw [S.numSteps_def, hmatch] at hS; simp at hS
  · have hM₀ : IsMatchingSet (SimpleGraph.pathGraph 6) M₀ :=
      S.isMatching M₀ (hmatch ▸ List.mem_cons_self)
    have hM₁ : IsMatchingSet (SimpleGraph.pathGraph 6) M₁ :=
      S.isMatching M₁ (hmatch ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hsum_le : M₀.card + M₁.card ≤ 3 := by
      have hs : S.numSwaps = M₀.card + M₁.card := by simp [S.numSwaps_def, hmatch]
      omega
    let f₀ := S.init
    let f₁ := f₀.trans (matchingPerm M₀)
    let f₂ := f₁.trans (matchingPerm M₁)
    have h5 : (seenAll f₀ [M₀, M₁]).card = 5 := by
      simpa [f₀, hmatch] using card_seenAll_solution_eq_five S
    have hsub : seenAll f₀ [M₀, M₁] ⊆
        (adjTokens f₀ ∪ (adjTokens f₁ \ adjTokens f₀)) ∪ (adjTokens f₂ \ adjTokens f₁) := by
      intro q hq
      simp only [seenAll, Finset.mem_union] at hq
      rcases hq with h0 | h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
      · by_cases h0 : q ∈ adjTokens f₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, h0⟩))
      · by_cases h1 : q ∈ adjTokens f₁
        · by_cases h0 : q ∈ adjTokens f₀
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, h0⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
    have hcard_union : (seenAll f₀ [M₀, M₁]).card ≤
        (adjTokens f₀).card + (adjTokens f₁ \ adjTokens f₀).card +
          (adjTokens f₂ \ adjTokens f₁).card := by
      calc (seenAll f₀ [M₀, M₁]).card
          ≤ ((adjTokens f₀ ∪ (adjTokens f₁ \ adjTokens f₀)) ∪
              (adjTokens f₂ \ adjTokens f₁)).card := Finset.card_le_card hsub
        _ ≤ (adjTokens f₀ ∪ (adjTokens f₁ \ adjTokens f₀)).card +
              (adjTokens f₂ \ adjTokens f₁).card := Finset.card_union_le _ _
        _ ≤ (adjTokens f₀).card + (adjTokens f₁ \ adjTokens f₀).card +
              (adjTokens f₂ \ adjTokens f₁).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hc0 : (adjTokens f₀).card ≤ 2 := card_adjTokens_le_two f₀
    have hg0_card : (adjTokens f₁ \ adjTokens f₀).card ≤ M₀.card :=
      card_adjTokens_sdiff_le_card f₀ hM₀
    have hg1_card : (adjTokens f₂ \ adjTokens f₁).card ≤ M₁.card :=
      card_adjTokens_sdiff_le_card f₁ hM₁
    have hg0_le2 : (adjTokens f₁ \ adjTokens f₀).card ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (card_adjTokens_le_two f₁)
    have hg1_le2 : (adjTokens f₂ \ adjTokens f₁).card ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (card_adjTokens_le_two f₂)
    have hcases : (M₀.card = 2 ∧ M₁.card = 1 ∧ (adjTokens f₁ \ adjTokens f₀).card = 2) ∨
        (M₀.card = 1 ∧ M₁.card = 2 ∧ (adjTokens f₂ \ adjTokens f₁).card = 2) := by omega
    rcases hcases with ⟨hcM₀, hcM₁, hg₀⟩ | ⟨hcM₀, hcM₁, hg₁⟩
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcM₁
      have he : e ∈ (SimpleGraph.pathGraph 6).edgeSet :=
        hM₁.mem_edgeSet (Finset.mem_singleton_self e)
      rcases eq_two_step_config_of_gain_two f₀ hM₀ hcM₀ hg₀ with ⟨hf₀0, hM₀_eq⟩ | ⟨hf₀0, hM₀_eq⟩
      · obtain ⟨hm2, hm5⟩ := matchingPerm_pair_two_five hM₀ hM₀_eq
        let q₅ := f₀.symm 5
        have hq₅_ne : (0 : Fin 6) ≠ q₅ := fun h ↦ by
          have := congrArg f₀ h; simp [hf₀0, q₅] at this
        have hmem := (mem_seenAll_iff f₀ [M₀, {e}] q₅).mpr
          (hmatch ▸ S.adj_cond ((starFin6_adj 0 q₅).mpr ⟨hq₅_ne, Or.inl rfl⟩))
        simp only [seenAll, Finset.mem_union, mem_adjTokens_iff] at hmem
        have hf₀5 : f₀ q₅ = 5 := f₀.apply_symm_apply 5
        have hf₁0 : f₁ 0 = 2 := by simp [f₁, hf₀0, hm2]
        have hf₁5 : f₁ q₅ = 5 := by simp [f₁, hf₀5, hm5]
        rcases hmem with h0 | h1 | h2
        · rw [hf₀0, hf₀5] at h0; revert h0; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₁ 0) (f₁ q₅) at h1
          rw [hf₁0, hf₁5] at h1; revert h1; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₂ 0) (f₂ q₅) at h2
          have hf₂0 : f₂ 0 = edgeSwap e 2 := by simp [f₂, hf₁0]
          have hf₂5 : f₂ q₅ = edgeSwap e 5 := by simp [f₂, hf₁5]
          rw [hf₂0, hf₂5] at h2
          exact not_adj_edgeSwap_two_five he h2
      · obtain ⟨hm3, hm0⟩ := matchingPerm_pair_three_zero hM₀ hM₀_eq
        let q₀ := f₀.symm 0
        have hq₀_ne : (0 : Fin 6) ≠ q₀ := fun h ↦ by
          have := congrArg f₀ h; simp [hf₀0, q₀] at this
        have hmem := (mem_seenAll_iff f₀ [M₀, {e}] q₀).mpr
          (hmatch ▸ S.adj_cond ((starFin6_adj 0 q₀).mpr ⟨hq₀_ne, Or.inl rfl⟩))
        simp only [seenAll, Finset.mem_union, mem_adjTokens_iff] at hmem
        have hf₀_q₀ : f₀ q₀ = 0 := f₀.apply_symm_apply 0
        have hf₁0 : f₁ 0 = 3 := by simp [f₁, hf₀0, hm3]
        have hf₁_q₀ : f₁ q₀ = 0 := by simp [f₁, hf₀_q₀, hm0]
        rcases hmem with h0 | h1 | h2
        · rw [hf₀0, hf₀_q₀] at h0; revert h0; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₁ 0) (f₁ q₀) at h1
          rw [hf₁0, hf₁_q₀] at h1; revert h1; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₂ 0) (f₂ q₀) at h2
          have hf₂0 : f₂ 0 = edgeSwap e 3 := by simp [f₂, hf₁0]
          have hf₂_q₀ : f₂ q₀ = edgeSwap e 0 := by simp [f₂, hf₁_q₀]
          rw [hf₂0, hf₂_q₀] at h2
          exact not_adj_edgeSwap_three_zero he h2
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcM₀
      have he : e ∈ (SimpleGraph.pathGraph 6).edgeSet :=
        hM₀.mem_edgeSet (Finset.mem_singleton_self e)
      rcases eq_two_step_config_of_gain_two f₁ hM₁ hcM₁ hg₁ with ⟨hf₁0, hM₁_eq⟩ | ⟨hf₁0, hM₁_eq⟩
      · obtain ⟨hm2, hm5⟩ := matchingPerm_pair_two_five hM₁ hM₁_eq
        let q₅ := f₁.symm 5
        have hq₅_ne : (0 : Fin 6) ≠ q₅ := fun h ↦ by
          have := congrArg f₁ h; simp [hf₁0, q₅] at this
        have hmem := (mem_seenAll_iff f₀ [{e}, M₁] q₅).mpr
          (hmatch ▸ S.adj_cond ((starFin6_adj 0 q₅).mpr ⟨hq₅_ne, Or.inl rfl⟩))
        simp only [seenAll, Finset.mem_union, mem_adjTokens_iff] at hmem
        have hf₁5 : f₁ q₅ = 5 := f₁.apply_symm_apply 5
        have hf₀0 : f₀ 0 = edgeSwap e 2 := by
          have h : edgeSwap e (f₀ 0) = 2 := by simpa [f₁] using hf₁0
          simpa using congrArg (edgeSwap e) h
        have hf₀5 : f₀ q₅ = edgeSwap e 5 := by
          have h : edgeSwap e (f₀ q₅) = 5 := by simpa [f₁] using hf₁5
          simpa using congrArg (edgeSwap e) h
        have hf₂0 : f₂ 0 = 2 := by simp [f₂, hf₁0, hm2]
        have hf₂5 : f₂ q₅ = 5 := by simp [f₂, hf₁5, hm5]
        rcases hmem with h0 | h1 | h2
        · rw [hf₀0, hf₀5] at h0
          exact not_adj_edgeSwap_two_five he h0
        · change (SimpleGraph.pathGraph 6).Adj (f₁ 0) (f₁ q₅) at h1
          rw [hf₁0, hf₁5] at h1; revert h1; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₂ 0) (f₂ q₅) at h2
          rw [hf₂0, hf₂5] at h2; revert h2; decide
      · obtain ⟨hm3, hm0⟩ := matchingPerm_pair_three_zero hM₁ hM₁_eq
        let q₀ := f₁.symm 0
        have hq₀_ne : (0 : Fin 6) ≠ q₀ := fun h ↦ by
          have := congrArg f₁ h; simp [hf₁0, q₀] at this
        have hmem := (mem_seenAll_iff f₀ [{e}, M₁] q₀).mpr
          (hmatch ▸ S.adj_cond ((starFin6_adj 0 q₀).mpr ⟨hq₀_ne, Or.inl rfl⟩))
        simp only [seenAll, Finset.mem_union, mem_adjTokens_iff] at hmem
        have hf₁_q₀ : f₁ q₀ = 0 := f₁.apply_symm_apply 0
        have hf₀0 : f₀ 0 = edgeSwap e 3 := by
          have h : edgeSwap e (f₀ 0) = 3 := by simpa [f₁] using hf₁0
          simpa using congrArg (edgeSwap e) h
        have hf₀_q₀ : f₀ q₀ = edgeSwap e 0 := by
          have h : edgeSwap e (f₀ q₀) = 0 := by simpa [f₁] using hf₁_q₀
          simpa using congrArg (edgeSwap e) h
        have hf₂0 : f₂ 0 = 3 := by simp [f₂, hf₁0, hm3]
        have hf₂_q₀ : f₂ q₀ = 0 := by simp [f₂, hf₁_q₀, hm0]
        rcases hmem with h0 | h1 | h2
        · rw [hf₀0, hf₀_q₀] at h0
          exact not_adj_edgeSwap_three_zero he h0
        · change (SimpleGraph.pathGraph 6).Adj (f₁ 0) (f₁ q₀) at h1
          rw [hf₁0, hf₁_q₀] at h1; revert h1; decide
        · change (SimpleGraph.pathGraph 6).Adj (f₂ 0) (f₂ q₀) at h2
          rw [hf₂0, hf₂_q₀] at h2; revert h2; decide
  · rw [S.numSteps_def, hmatch] at hS
    simp only [List.length_cons] at hS
    omega

/-! ### Exact Optimal Step and Swap Identities -/

/-- Exact minimum step count `MT(P_6, K_{1,5}) = 2` on `starFin6`. -/
theorem minSteps_pathGraph6_starFin6 :
    minSteps (SimpleGraph.pathGraph 6) starFin6 = 2 := by
  change minSteps (SimpleGraph.pathGraph 6) starFin6 = ((2 : ℕ) : ℕ∞)
  rw [minSteps_eq_natCast_iff]
  exact ⟨⟨strictExampleSolTwoSteps, strictExampleSolTwoSteps_numSteps⟩,
    two_le_numSteps_pathGraph6_starFin6⟩

/-- Exact minimum swap count `MS(P_6, K_{1,5}) = 3` on `starFin6`. -/
theorem minSwaps_pathGraph6_starFin6 :
    minSwaps (SimpleGraph.pathGraph 6) starFin6 = 3 := by
  change minSwaps (SimpleGraph.pathGraph 6) starFin6 = ((3 : ℕ) : ℕ∞)
  rw [minSwaps_eq_natCast_iff]
  exact ⟨⟨strictExampleSolThreeSteps, strictExampleSolThreeSteps_numSwaps⟩,
    three_le_numSwaps_pathGraph6_starFin6⟩

/-- No 0-step solution exists for `(P_6, K_{1,5})`: `MS(P_6, K_{1,5}, 0) = ⊤`. -/
theorem minSwapsAt_pathGraph6_starFin6_zero :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 0 = ⊤ :=
  minSwapsAt_eq_top_of_lt_minSteps (by rw [minSteps_pathGraph6_starFin6]; decide)

/-- No 1-step solution exists for `(P_6, K_{1,5})`: `MS(P_6, K_{1,5}, 1) = ⊤`. -/
theorem minSwapsAt_pathGraph6_starFin6_one :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 1 = ⊤ :=
  minSwapsAt_eq_top_of_lt_minSteps (by rw [minSteps_pathGraph6_starFin6]; decide)

/-- Exact 2-step swap minimum `MS(P_6, K_{1,5}, 2) = 4` on `starFin6`. -/
theorem minSwapsAt_pathGraph6_starFin6_two :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 2 = 4 := by
  change minSwapsAt (SimpleGraph.pathGraph 6) starFin6 2 = ((4 : ℕ) : ℕ∞)
  rw [minSwapsAt_eq_natCast_iff]
  exact ⟨⟨strictExampleSolTwoSteps, strictExampleSolTwoSteps_numSteps,
    strictExampleSolTwoSteps_numSwaps⟩, four_le_numSwaps_of_numSteps_eq_two⟩

/-- Exact 3-step swap minimum `MS(P_6, K_{1,5}, 3) = 3` on `starFin6`. -/
theorem minSwapsAt_pathGraph6_starFin6_three :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 3 = 3 := by
  rw [minSwapsAt_eq_minSwaps_of_ge
    (minSwaps_pathGraph6_starFin6 : minSwaps _ _ = ((3 : ℕ) : ℕ∞)) le_rfl,
    minSwaps_pathGraph6_starFin6]

/-- For every step budget `t ≥ 3`, `MS(P_6, K_{1,5}, t) = 3` on `starFin6`. -/
theorem minSwapsAt_pathGraph6_starFin6_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 t = 3 := by
  rw [minSwapsAt_eq_minSwaps_of_ge
    (minSwaps_pathGraph6_starFin6 : minSwaps _ _ = ((3 : ℕ) : ℕ∞)) ht,
    minSwaps_pathGraph6_starFin6]

/-- Strict inequality `MS(P_6, K_{1,5}, 3) < MS(P_6, K_{1,5}, 2)` on `starFin6`. -/
theorem minSwapsAt_pathGraph6_starFin6_three_lt_two :
    minSwapsAt (SimpleGraph.pathGraph 6) starFin6 3 <
      minSwapsAt (SimpleGraph.pathGraph 6) starFin6 2 := by
  rw [minSwapsAt_pathGraph6_starFin6_three, minSwapsAt_pathGraph6_starFin6_two]
  decide

/-- Exact minimum step count `MT(P_6, K_{1,5}) = 2` on
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
theorem minSteps_pathGraph6_starGraph :
    minSteps (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) = 2 := by
  rw [← minSteps_congr SimpleGraph.Iso.refl starFin6IsoStarGraph, minSteps_pathGraph6_starFin6]

/-- Exact minimum swap count `MS(P_6, K_{1,5}) = 3` on
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
theorem minSwaps_pathGraph6_starGraph :
    minSwaps (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) = 3 := by
  rw [← minSwaps_congr SimpleGraph.Iso.refl starFin6IsoStarGraph, minSwaps_pathGraph6_starFin6]

/-- Exact 2-step swap minimum `MS(P_6, K_{1,5}, 2) = 4` on
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
theorem minSwapsAt_pathGraph6_starGraph_two :
    minSwapsAt (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) 2 =
      4 := by
  rw [← minSwapsAt_congr SimpleGraph.Iso.refl starFin6IsoStarGraph 2,
    minSwapsAt_pathGraph6_starFin6_two]

/-- Exact 3-step swap minimum `MS(P_6, K_{1,5}, 3) = 3` on
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
theorem minSwapsAt_pathGraph6_starGraph_three :
    minSwapsAt (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) 3 =
      3 := by
  rw [← minSwapsAt_congr SimpleGraph.Iso.refl starFin6IsoStarGraph 3,
    minSwapsAt_pathGraph6_starFin6_three]

/-- Strict inequality `MS(P_6, K_{1,5}, 3) < MS(P_6, K_{1,5}, 2)` on
`SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)`. -/
theorem minSwapsAt_pathGraph6_starGraph_three_lt_two :
    minSwapsAt (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) 3 <
      minSwapsAt (SimpleGraph.pathGraph 6) (SimpleGraph.starGraph (Sum.inl () : Unit ⊕ Fin 5)) 2 :=
  by
  rw [minSwapsAt_pathGraph6_starGraph_three, minSwapsAt_pathGraph6_starGraph_two]
  decide

/-- Strict inequality `MS(P_6, K_{1,5}, 3) < MS(P_6, K_{1,5}, 2)` on
`completeBipartiteGraph Unit (Fin 5)`. -/
theorem minSwapsAt_pathGraph6_completeBipartite_three_lt_two :
    minSwapsAt (SimpleGraph.pathGraph 6) (completeBipartiteGraph Unit (Fin 5)) 3 <
      minSwapsAt (SimpleGraph.pathGraph 6) (completeBipartiteGraph Unit (Fin 5)) 2 := by
  rw [← SimpleGraph.starGraph_inl_unitMk]
  exact minSwapsAt_pathGraph6_starGraph_three_lt_two

/-- Witness that step-increase monotonicity `MS(H, A, t + 1) ≤ MS(H, A, t)` can be strict even
between finite feasible values (`MS(H, A, t) ≠ ⊤`). -/
theorem exists_minSwapsAt_succ_lt :
    ∃ (H A : SimpleGraph (Fin 6)) (t : ℕ),
      minSwapsAt H A (t + 1) < minSwapsAt H A t ∧ minSwapsAt H A t ≠ ⊤ :=
  ⟨SimpleGraph.pathGraph 6, starFin6, 2, minSwapsAt_pathGraph6_starFin6_three_lt_two,
    by rw [minSwapsAt_pathGraph6_starFin6_two]; exact ENat.natCast_ne_top 4⟩

end Papers.arxiv_2507_12199
