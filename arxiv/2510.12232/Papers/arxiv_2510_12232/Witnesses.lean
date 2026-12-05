module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_12232.BnBFramework
public import Papers.arxiv_2510_12232.CycleBnB
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.Encodings
public import Papers.arxiv_2510_12232.Heuristics
public import Papers.arxiv_2510_12232.LinearForest
public import Papers.arxiv_2510_12232.MatchingBnB
public import Papers.arxiv_2510_12232.PathBnB

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood

/-!
# Concrete Non-Degenerate Witnesses

Provides unconditional, non-degenerate, intended-domain ground witnesses exercising every major
carrier, encoding, pruning bound, and Branch-and-Bound solver formalized from
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `matchingHost8`: an `8`-vertex host graph containing a strict proper dominating `M_3`.
- `cycleHost7`: a `7`-vertex host graph containing a strict proper dominating `C_5`.

## Main results

- `witness_dominating_matching3`: `matchingHost8` has a strict proper dominating `M_3`,
  extendable partial matching `{0, 1}`, and `matchingBnBSolve` succeeds.
- `witness_dominating_cycle5`: `cycleHost7` has a strict proper dominating `C_5`, extendable
  partial cycle `{0, 1}`, and `cycleBnBSolve` succeeds.
- `witness_dominating_path5`: `pathPattern 7` has a strict proper dominating `P_5`, extendable
  partial path `{1, 2}`, satisfiable CNF and ILP encodings, and both `protoBnBSolve` and
  `pathBnBSolve` succeed.
- `witness_threeScattered_pruning`: `{0, 3, 6}` is a `3`-scattered set of size `3` in `P_7`,
  refuting dominating `M_1` and `P_2` and pruning partial assignment `{1}` for `k = 2`.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section ConcreteHosts

/-- An `8`-vertex host graph consisting of `M_3` on `{0, 1, 2, 3, 4, 5}` (edges `0-1`, `2-3`,
`4-5`) plus two pendant leaves `6—0` and `7—2`. -/
def matchingHost8 : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨
    (u = 7 ∧ v = 2) ∨ (u = 2 ∧ v = 7)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `matchingHost8`. -/
theorem matchingHost8_adj {u v : Fin 8} :
    matchingHost8.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨
      (u = 7 ∧ v = 2) ∨ (u = 2 ∧ v = 7) := by
  rfl

/-- Decidable adjacency for `matchingHost8`. -/
instance instDecidableRelMatchingHost8Adj : DecidableRel matchingHost8.Adj :=
  fun _ _ ↦ decidable_of_iff' _ matchingHost8_adj

/-- A `7`-vertex host graph consisting of `C_5` on `{0, 1, 2, 3, 4}` plus two pendant leaves
`5—0` and `6—2`. -/
def cycleHost7 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val = 4) ∨
        (u.val = 4 ∧ v.val = 0))) ∨
    (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨
    (u = 6 ∧ v = 2) ∨ (u = 2 ∧ v = 6)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `cycleHost7`. -/
theorem cycleHost7_adj {u v : Fin 7} :
    cycleHost7.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val = 4) ∨
          (u.val = 4 ∧ v.val = 0))) ∨
      (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨
      (u = 6 ∧ v = 2) ∨ (u = 2 ∧ v = 6) := by
  rfl

/-- Decidable adjacency for `cycleHost7`. -/
instance instDecidableRelCycleHost7Adj : DecidableRel cycleHost7.Adj :=
  fun _ _ ↦ decidable_of_iff' _ cycleHost7_adj

end ConcreteHosts

section MainWitnesses

/-- Joint non-degenerate witness for dominating `M_3` on `matchingHost8` (`8` vertices):
`S = {0, 1, 2, 3, 4, 5}` is a strict proper dominating `M_3`, `{0, 1}` is a valid extendable
partial matching, and `matchingBnBSolve` finds a solution. -/
theorem witness_dominating_matching3 :
    let S : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
    S ⊂ Finset.univ ∧
    IsDominatingPattern matchingHost8 (matchingPattern 3) (S : Set (Fin 8)) ∧
    IsExtendableMatching matchingHost8 3 {0, 1} ∧
    (matchingBnBSolve matchingHost8 3 (6 : Fin 8) ∅).isSome = true := by
  let S : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  have hS : IsDominatingPattern matchingHost8 (matchingPattern 3) (S : Set (Fin 8)) := by
    refine isDominatingPattern_iff.2 ⟨?_, ?_⟩
    · rw [SimpleGraph.isDominatingSet_iff]
      have hdom : ∀ v : Fin 8, v ∈ S ∨ ∃ u ∈ S, matchingHost8.Adj v u := by decide
      intro v
      simpa using hdom v
    · have hltS : ∀ x : Fin 8, x ∈ S → x.val < 6 := by decide
      have hmemS : ∀ i : Fin 6, (⟨i.val, by omega⟩ : Fin 8) ∈ S := by decide
      have hadj_iff : ∀ i j : Fin 6,
          (matchingPattern 3).Adj i j ↔
            matchingHost8.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by decide
      refine ⟨{ toFun := fun x ↦ ⟨x.1.val, hltS x.1 x.2⟩
                invFun := fun i ↦ ⟨⟨i.val, by omega⟩, hmemS i⟩
                left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.ext rfl)
                right_inv := fun _ ↦ Fin.ext rfl
                map_rel_iff' := fun {a b} ↦
                  hadj_iff ⟨a.1.val, hltS a.1 a.2⟩ ⟨b.1.val, hltS b.1 b.2⟩ }⟩
  have hemp : IsThreeScattered matchingHost8 ((∅ : Finset (Fin 8)) : Set (Fin 8)) :=
    isThreeScattered_iff_pairwise_disjoint_closedNeighbor.2 (by simp)
  have hhas : HasDominatingPattern matchingHost8 (matchingPattern 3) :=
    hasDominatingPattern_iff.2 ⟨(S : Set (Fin 8)), hS⟩
  refine ⟨by decide, hS, isExtendableMatching_iff.2 ⟨S, by decide, hS⟩,
    (matchingBnBSolve_isSome_iff hemp).2 hhas⟩

/-- Joint non-degenerate witness for dominating `C_5` on `cycleHost7` (`7` vertices):
`S = {0, 1, 2, 3, 4}` is a strict proper dominating `C_5`, `{0, 1}` is a valid extendable partial
cycle, and `cycleBnBSolve` finds a solution. -/
theorem witness_dominating_cycle5 :
    let S : Finset (Fin 7) := {0, 1, 2, 3, 4}
    S ⊂ Finset.univ ∧
    IsDominatingPattern cycleHost7 (cyclePattern 5) (S : Set (Fin 7)) ∧
    IsExtendableCycle cycleHost7 5 {0, 1} ∧
    (cycleBnBSolve cycleHost7 5 (5 : Fin 7) ∅).isSome = true := by
  let S : Finset (Fin 7) := {0, 1, 2, 3, 4}
  have hS : IsDominatingPattern cycleHost7 (cyclePattern 5) (S : Set (Fin 7)) := by
    refine isDominatingPattern_iff.2 ⟨?_, ?_⟩
    · rw [SimpleGraph.isDominatingSet_iff]
      have hdom : ∀ v : Fin 7, v ∈ S ∨ ∃ u ∈ S, cycleHost7.Adj v u := by decide
      intro v
      simpa using hdom v
    · have hltS : ∀ x : Fin 7, x ∈ S → x.val < 5 := by decide
      have hmemS : ∀ i : Fin 5, (⟨i.val, by omega⟩ : Fin 7) ∈ S := by decide
      have hadj_iff : ∀ i j : Fin 5,
          (cyclePattern 5).Adj i j ↔
            cycleHost7.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by decide
      refine ⟨{ toFun := fun x ↦ ⟨x.1.val, hltS x.1 x.2⟩
                invFun := fun i ↦ ⟨⟨i.val, by omega⟩, hmemS i⟩
                left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.ext rfl)
                right_inv := fun _ ↦ Fin.ext rfl
                map_rel_iff' := fun {a b} ↦
                  hadj_iff ⟨a.1.val, hltS a.1 a.2⟩ ⟨b.1.val, hltS b.1 b.2⟩ }⟩
  have hemp : IsThreeScattered cycleHost7 ((∅ : Finset (Fin 7)) : Set (Fin 7)) :=
    isThreeScattered_iff_pairwise_disjoint_closedNeighbor.2 (by simp)
  have hhas : HasDominatingPattern cycleHost7 (cyclePattern 5) :=
    hasDominatingPattern_iff.2 ⟨(S : Set (Fin 7)), hS⟩
  refine ⟨by decide, hS, isExtendableCycle_iff.2 ⟨S, by decide, hS⟩,
    (cycleBnBSolve_isSome_iff (by omega : 3 ≤ 5) hemp).2 hhas⟩

/-- Joint non-degenerate witness for dominating `P_5` on `P_7` (`7` vertices):
`S = {1, 2, 3, 4, 5}` is a strict proper dominating `P_5`, `{1, 2}` is a valid extendable partial
path, both the repaired SAT/CNF and ILP encodings are satisfiable, and both `pathBnBSolve` and
`protoBnBSolve` (with the halved orbit cover of size `3`) succeed. -/
theorem witness_dominating_path5 :
    let G := pathPattern 7
    let S : Finset (Fin 7) := {1, 2, 3, 4, 5}
    let ord : Fin 5 → Fin (Fintype.card (Fin 5)) ≃ Fin 5 :=
      fun u₀ ↦ (finCongr (Fintype.card_fin 5)).trans (Equiv.swap (0 : Fin 5) u₀)
    S ⊂ Finset.univ ∧
    IsDominatingPattern G (pathPattern 5) (S : Set (Fin 7)) ∧
    IsExtendablePath G 5 {1, 2} ∧
    (domPatternCNF G (pathPattern 5)).Satisfiable ∧
    (∃ x : Fin 7 × Fin 5 → ℕ, IsDomPatternILPSol G (pathPattern 5) x) ∧
    (pathBnBSolve G 5 (0 : Fin 7) ∅).isSome = true ∧
    (protoBnBSolve G (pathPattern 5)
      ((Finset.univ : Finset (Fin 5)).filter fun i ↦ 2 * i.val < 5).toList
      ord (closedNeighborFinsetOf G (0 : Fin 7)).toList (Finset.univ : Finset (Fin 7)).toList
      ∅).isSome = true := by
  let G := pathPattern 7
  let S : Finset (Fin 7) := {1, 2, 3, 4, 5}
  let ord : Fin 5 → Fin (Fintype.card (Fin 5)) ≃ Fin 5 :=
    fun u₀ ↦ (finCongr (Fintype.card_fin 5)).trans (Equiv.swap (0 : Fin 5) u₀)
  have hS : IsDominatingPattern G (pathPattern 5) (S : Set (Fin 7)) := by
    refine isDominatingPattern_iff.2 ⟨?_, ?_⟩
    · rw [SimpleGraph.isDominatingSet_iff]
      have hdom : ∀ v : Fin 7, v ∈ S ∨ ∃ u ∈ S, G.Adj v u := by decide
      intro v
      simpa using hdom v
    · have hbounds : ∀ x : Fin 7, x ∈ S → 1 ≤ x.val ∧ x.val - 1 < 5 := by decide
      have hmemS : ∀ i : Fin 5, (⟨i.val + 1, by omega⟩ : Fin 7) ∈ S := by decide
      have hadj_iff : ∀ i j : Fin 5,
          (pathPattern 5).Adj i j ↔
            G.Adj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by decide
      refine ⟨{ toFun := fun x ↦ ⟨x.1.val - 1, (hbounds x.1 x.2).2⟩
                invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, hmemS i⟩
                left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
                  have := (hbounds x hx).1
                  dsimp
                  omega))
                right_inv := fun _ ↦ Fin.ext (by simp)
                map_rel_iff' := fun {a b} ↦ by
                  have ha := (hbounds a.1 a.2).1
                  have hb := (hbounds b.1 b.2).1
                  have h1 : (⟨(a.1.val - 1) + 1, by omega⟩ : Fin 7) = a.1 :=
                    Fin.ext (show (a.1.val - 1) + 1 = a.1.val by omega)
                  have h2 : (⟨(b.1.val - 1) + 1, by omega⟩ : Fin 7) = b.1 :=
                    Fin.ext (show (b.1.val - 1) + 1 = b.1.val by omega)
                  have hiff := hadj_iff ⟨a.1.val - 1, (hbounds a.1 a.2).2⟩
                    ⟨b.1.val - 1, (hbounds b.1 b.2).2⟩
                  simpa [h1, h2] using hiff }⟩
  have hemp : IsThreeScattered G ((∅ : Finset (Fin 7)) : Set (Fin 7)) :=
    isThreeScattered_iff_pairwise_disjoint_closedNeighbor.2 (by simp)
  have hhas : HasDominatingPattern G (pathPattern 5) :=
    hasDominatingPattern_iff.2 ⟨(S : Set (Fin 7)), hS⟩
  have horb := pathPattern_isOrbitCover_half 5
  have hord : ∀ u₀ : Fin 5, (ord u₀) ⟨0, Fintype.card_pos⟩ = u₀ := by
    intro u₀
    simp [ord]
  have hnbrs : ∀ v : Fin 7, v ∈ closedNeighborSetOf G (0 : Fin 7) →
      v ∈ (closedNeighborFinsetOf G (0 : Fin 7)).toList := fun v hv ↦ by
    rw [Finset.mem_toList, ← Finset.mem_coe, coe_closedNeighborFinsetOf]
    exact hv
  have hvsG : ∀ v : Fin 7, v ∈ (Finset.univ : Finset (Fin 7)).toList := fun v ↦
    Finset.mem_toList.2 (Finset.mem_univ v)
  refine ⟨by decide, hS, isExtendablePath_iff.2 ⟨S, by decide, hS⟩,
    (domPatternCNF_satisfiable_iff G (pathPattern 5)).2 hhas,
    (exists_domPatternILPSol_iff G (pathPattern 5)).2 hhas,
    (pathBnBSolve_isSome_iff (by omega : 1 ≤ 5) (0 : Fin 7) hemp).2 hhas,
    (protoBnBSolve_isSome_iff horb hord hnbrs hvsG hemp).2 hhas⟩

/-- Concrete `3`-scattered set lower-bound and pruning witness (`main.tex:251-256`):
in `P_7`, `S = {0, 3, 6}` is a `3`-scattered set of size `3`. Consequently:
1. `P_7` has NO dominating `M_1` and NO dominating `P_2` (both have `2 < 3` vertices);
2. given partial set `A = {1}` (`|A| = 1`), `undominatedThreeScattered P_7 S A = {3, 6}` has
   cardinality `2`, triggering the pruning inequality `2 < 1 + 2`. -/
theorem witness_threeScattered_pruning :
    let G := pathPattern 7
    let S : Finset (Fin 7) := {0, 3, 6}
    IsThreeScattered G (S : Set (Fin 7)) ∧
    S.card = 3 ∧
    ¬ HasDominatingPattern G (matchingPattern 1) ∧
    ¬ HasDominatingPattern G (pathPattern 2) ∧
    (undominatedThreeScattered G S {1}).card = 2 := by
  classical
  let G := pathPattern 7
  let S : Finset (Fin 7) := {0, 3, 6}
  have hdisj : ∀ u v x : Fin 7, u ∈ S → v ∈ S → u ≠ v →
      (x = u ∨ G.Adj u x) → (x = v ∨ G.Adj v x) → False := by decide
  have hS : IsThreeScattered G (S : Set (Fin 7)) := by
    rw [isThreeScattered_iff_pairwise_disjoint_closedNeighbor]
    intro u hu v hv hne
    rw [Set.disjoint_left]
    intro x hxu hxv
    rw [mem_closedNeighborSetOf] at hxu hxv
    exact hdisj u v x hu hv hne hxu hxv
  have hcard : S.card = 3 := by decide
  have hno_dom2 : ∀ D : Finset (Fin 7), D.card ≤ 2 → ¬ G.IsDominatingSet (D : Set (Fin 7)) := by
    intro D hDcard hDdom
    have hle := card_threeScattered_le_card_dominatingSet hS hDdom
    omega
  have hno_M1 : ¬ HasDominatingPattern G (matchingPattern 1) := by
    intro hhas
    obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
    let D : Finset (Fin 7) := T.toFinset
    have hDT : (D : Set (Fin 7)) = T := Set.coe_toFinset T
    have hDcard : D.card = 2 := by
      have := (hDT.symm ▸ hT).card_eq
      simpa using this
    exact hno_dom2 D (by omega) (isDominatingPattern_iff.1 (hDT.symm ▸ hT)).1
  have hno_P2 : ¬ HasDominatingPattern G (pathPattern 2) := by
    intro hhas
    obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
    let D : Finset (Fin 7) := T.toFinset
    have hDT : (D : Set (Fin 7)) = T := Set.coe_toFinset T
    have hDcard : D.card = 2 := by
      have := (hDT.symm ▸ hT).card_eq
      simpa using this
    exact hno_dom2 D (by omega) (isDominatingPattern_iff.1 (hDT.symm ▸ hT)).1
  have hundom : (undominatedThreeScattered G S {1}).card = 2 := by
    have heq : undominatedThreeScattered G S {1} = {3, 6} := by
      ext x
      rw [mem_undominatedThreeScattered_iff, mem_closedNeighborFinsetOfSet_iff]
      have hchk : ∀ y : Fin 7,
          (y ∈ S ∧ ¬ (y ∈ ({1} : Finset (Fin 7)) ∨ ∃ u ∈ ({1} : Finset (Fin 7)), G.Adj y u)) ↔
          y ∈ ({3, 6} : Finset (Fin 7)) := by decide
      exact hchk x
    rw [heq]
    decide
  exact ⟨hS, hcard, hno_M1, hno_P2, hundom⟩

end MainWitnesses

end Papers.arxiv_2510_12232
