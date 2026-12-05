module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22728.LowerBounds
public import Papers.arxiv_2506_22728.MainLorentzRuns
public import Papers.arxiv_2506_22728.NonCrossingCount
public import Papers.arxiv_2506_22728.SuffixTreeLNF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-!
# Joint Non-Vacuity Witnesses and Concrete Instantiations

This module provides unconditional, non-degenerate instantiations of all parameterized algorithm
specifications (`IsValidRunsAlg`, `IsValidSuffixTreeAlg`, `IsValidNonCrossingPreproc`) and
concrete intended-domain ground witnesses for the core definitions and theorems of
`arXiv:2506.22728` (zero `native_decide`, standard Lean axioms only).

## Main definitions

* `mlRunsListM`: list-input wrapper around Algorithm 2 (`mlRunsM`) yielding an unconditional
  `IsValidRunsAlg` instance.
* `suffixTreeBuildM`: wrapper around `SuffixTree.build` yielding an unconditional
  `IsValidSuffixTreeAlg` instance.

## Main results

* `mlRunsListM_valid`: unconditional `IsValidRunsAlg` witness for `theo_C_from_runs`.
* `suffixTreeBuildM_valid`: unconditional `IsValidSuffixTreeAlg` witness for `lem_LNF_linear`.
* `witness_run_ababa`, `witness_dup_ababa_pos3`, `witness_localMaxCrossing_ababa`,
  `witness_lpnf_lnf_ababa`, `witness_squareFree_separation`, `witness_suffixTree_ababa`:
  concrete non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib Cslib.Algorithms.Lean

/-! ### Unconditional instantiations of parameterized algorithm specifications -/

/-- Wrap Algorithm 2 (`mlRunsM`) as a `List α → TimeM ℕ (List Run)` algorithm whose step count is
the exact RAM step count `ramStepCount`. -/
def mlRunsListM {α : Type*} [DecidableEq α] (w : List α) : TimeM ℕ (List Run) :=
  let fn : Fin w.length → α := fun i => w[i.1]'i.2
  ⟨(mlRunsM w.length).eval (eqStepOracle fn), ramStepCount fn (mlRunsM w.length)⟩

/-- Unconditional joint non-vacuity witness for `IsValidRunsAlg` (parameter of `theo_C_from_runs`):
Algorithm 2 (`mlRunsListM`) satisfies `IsValidRunsAlg` with `T(n) = 37 * n * (Nat.clog 2 n + 1)`. -/
theorem mlRunsListM_valid {α : Type*} [DecidableEq α] :
    IsValidRunsAlg (mlRunsListM (α := α)) fun n => 37 * n * (Nat.clog 2 n + 1) := by
  intro w
  let fn : Fin w.length → α := fun i => w[i.1]'i.2
  have hofFn : List.ofFn fn = w := List.ofFn_getElem
  obtain ⟨hnd, hmem, hram, _⟩ := theo_ml_runs_unordered fn
  rw [hofFn] at hmem
  exact ⟨hnd, hmem, hram⟩

/-- Wrap `SuffixTree.build` as a `TimeM`-instrumented suffix-tree builder. -/
noncomputable def suffixTreeBuildM {α : Type*} [DecidableEq α] (w : List α) :
    TimeM ℕ (SuffixTree w) :=
  ⟨SuffixTree.build w, w.length⟩

/-- Unconditional joint non-vacuity witness for `IsValidSuffixTreeAlg` (parameter of
`lem_LNF_linear`). -/
theorem suffixTreeBuildM_valid {α : Type*} [DecidableEq α] :
    IsValidSuffixTreeAlg (suffixTreeBuildM (α := α)) id := fun _ => le_rfl

/-- Concrete instantiation of `theo_C_from_runs` via `mlRunsListM_valid` on the non-degenerate
word `[0, 1, 0, 1, 0]` (`"ababa"`). -/
theorem witness_theo_C_from_runs_ababa :
    let w : List ℕ := [0, 1, 0, 1, 0]
    (computeCrossingViaRunsM mlRunsListM w).ret.toList = allCrossingCounts w ∧
    (computeCrossingViaRunsM mlRunsListM w).time ≤ 37 * 5 * (Nat.clog 2 5 + 1) + 26 :=
  theo_C_from_runs (mlRunsListM_valid (α := ℕ)) [0, 1, 0, 1, 0]

/-- Concrete instantiation of `lem_LNF_linear` via `suffixTreeBuildM_valid` on `[0, 1, 0, 1, 0]`. -/
theorem witness_lem_LNF_linear_ababa :
    let w : List ℕ := [0, 1, 0, 1, 0]
    (computeLnfViaSuffixTreeM suffixTreeBuildM w).ret.toList = lnfTable w ∧
    (computeLnfViaSuffixTreeM suffixTreeBuildM w).time ≤ 21 :=
  lem_LNF_linear (suffixTreeBuildM_valid (α := ℕ)) [0, 1, 0, 1, 0]

/-- Concrete instantiation of `theo_N_from_LPnF` via `quadraticPreprocM_valid` on
`[0, 1, 0, 1, 0]`. -/
theorem witness_theo_N_from_LPnF_ababa :
    let w : List ℕ := [0, 1, 0, 1, 0]
    (computeNonCrossingViaPreprocM quadraticPreprocM w).ret.toList = allNonCrossingCounts w ∧
    (computeNonCrossingViaPreprocM quadraticPreprocM w).time ≤ 326 :=
  theo_N_from_LPnF quadraticPreprocM_valid [0, 1, 0, 1, 0]

/-! ### Concrete intended-domain ground witnesses -/

/-- Non-degenerate run witness: `⟨1, 5, 2⟩` is a genuine run of `w = [0, 1, 0, 1, 0]` (`"ababa"`),
with `w.length = 5`, period `2`, and `⟨1, 5, 2⟩ ∈ runs w`. -/
theorem witness_run_ababa :
    IsRun ([0, 1, 0, 1, 0] : List ℕ) ⟨1, 5, 2⟩ ∧
    ⟨1, 5, 2⟩ ∈ runs ([0, 1, 0, 1, 0] : List ℕ) := by
  have hslice : slice ([0, 1, 0, 1, 0] : List ℕ) 1 5 = [0, 1, 0, 1, 0] := by
    rw [slice_eq_take_drop _ (by omega) (by omega)]
    decide
  have hper2 : HasPeriod ([0, 1, 0, 1, 0] : List ℕ) 2 := by
    refine ⟨by omega, by decide, fun i hi => ?_⟩
    have hi3 : i < 3 := by simp at hi; omega
    interval_cases i <;> rfl
  have hsmall : IsSmallestPeriod (slice ([0, 1, 0, 1, 0] : List ℕ) 1 5) 2 := by
    rw [hslice]
    refine ⟨hper2, fun q hq => ?_⟩
    by_contra hlt
    have hq1 : q = 1 := by have := hq.pos; omega
    subst hq1
    have h01 := hq.isPeriod 0 (by decide)
    exact Nat.zero_ne_one h01
  have hrun : IsRun ([0, 1, 0, 1, 0] : List ℕ) ⟨1, 5, 2⟩ :=
    ⟨le_rfl, by decide, by decide, by decide, hsmall, Or.inl rfl, Or.inl rfl⟩
  exact ⟨hrun, mem_runs_iff.mpr hrun⟩

/-- Non-degenerate local-maximal-crossing witness on `[0, 1, 0, 1, 0]`. -/
theorem witness_localMaxCrossing_ababa :
    IsLocalMaxCrossing ([0, 1, 0, 1, 0] : List ℕ) 1 5 ⟨1, 5, 2⟩ :=
  ⟨le_rfl, by decide, by decide, le_rfl, by decide, by decide,
    witness_run_ababa.1.hasPeriod, Or.inl rfl, Or.inl rfl⟩

/-- Non-degenerate crossing-duplicate witness: for `w = [0, 1, 0, 1, 0]` at position `k = 3`,
`dup ⟨1, 5, 2⟩ 3 = 1`, `dupCount w 3 ≥ 1`, and `crossingCount w 3 < crossingMultisetCard 5 3`
(`= 9`). -/
theorem witness_dup_ababa_pos3 :
    dup ⟨1, 5, 2⟩ 3 = 1 ∧
    1 ≤ dupCount ([0, 1, 0, 1, 0] : List ℕ) 3 ∧
    crossingCount ([0, 1, 0, 1, 0] : List ℕ) 3 < crossingMultisetCard 5 3 := by
  have hdup : dup ⟨1, 5, 2⟩ 3 = 1 := by
    rw [dup_eq_mul_mid (by decide) (by decide)]
    decide
  have hmem : ⟨1, 5, 2⟩ ∈ runsCrossing ([0, 1, 0, 1, 0] : List ℕ) 3 :=
    mem_runsCrossing_iff.mpr ⟨witness_run_ababa.1, by decide, by decide⟩
  have hsum : dupCount ([0, 1, 0, 1, 0] : List ℕ) 3 =
      ∑ r ∈ runsCrossing ([0, 1, 0, 1, 0] : List ℕ) 3, dup r 3 :=
    dupCount_eq_sum_runsCrossing _ 3
  have hge : 1 ≤ dupCount ([0, 1, 0, 1, 0] : List ℕ) 3 := by
    rw [hsum]
    exact hdup.symm.le.trans
      (Finset.single_le_sum (f := fun r => dup r 3) (fun _ _ => Nat.zero_le _) hmem)
  have hrel := crossingCount_add_dupCount ([0, 1, 0, 1, 0] : List ℕ) (k := 3) (by omega) (by decide)
  change crossingCount [0, 1, 0, 1, 0] 3 + dupCount [0, 1, 0, 1, 0] 3 =
    crossingMultisetCard 5 3 at hrel
  exact ⟨hdup, hge, by omega⟩

/-- Non-degenerate suffix-tree witness: `SuffixTree.build [0, 1, 0, 1, 0]` has at least `6` nodes
(root plus `5` distinct suffix leaves) and root depth `0`. -/
theorem witness_suffixTree_ababa :
    let st := SuffixTree.build ([0, 1, 0, 1, 0] : List ℕ)
    6 ≤ st.numNodes ∧ st.depth st.root = 0 := by
  set st := SuffixTree.build ([0, 1, 0, 1, 0] : List ℕ)
  let emb : Option (Fin 5) → Fin st.numNodes
    | none => st.root
    | some i => st.leafOfSuffix i
  have hinj : Function.Injective emb := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        exact (st.leafOfSuffix_ne_root j ((congrArg Fin.val hxy.symm).trans st.root_val)).elim
    | some i =>
      cases y with
      | none =>
        exact (st.leafOfSuffix_ne_root i ((congrArg Fin.val hxy).trans st.root_val)).elim
      | some j => exact congrArg some (st.leafOfSuffix_injective hxy)
  have hcard : Fintype.card (Option (Fin 5)) ≤ Fintype.card (Fin st.numNodes) :=
    Fintype.card_le_of_injective emb hinj
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  exact ⟨hcard, st.depth_root_eq⟩

/-- Non-degenerate `LPnF` and `LNF` ground witnesses on `w = [0, 1, 0, 1, 0]`:
`lnf w 1 = 3` (prefix `[0, 1, 0]` recurs at position 3) and `lpnf w 3 = 2` (prefix `[0, 1]` occurs
in `w[1..2]`). -/
theorem witness_lpnf_lnf_ababa :
    lnf ([0, 1, 0, 1, 0] : List ℕ) 1 = 3 ∧
    lpnf ([0, 1, 0, 1, 0] : List ℕ) 3 = 2 := by
  have hlnf_ge : 3 ≤ lnf ([0, 1, 0, 1, 0] : List ℕ) 1 := by
    rw [← slice_mem_suffix_iff_le_lnf _ (by omega) (by decide) (by omega) (by decide)]
    rw [mem_nonemptySubstr_iff_infix]
    refine ⟨?_, ?_⟩
    · rw [slice_eq_take_drop _ (by omega) (by omega)]; decide
    · rw [slice_eq_take_drop _ (by omega) (by omega),
        slice_eq_take_drop _ (by omega) (by decide)]
      decide
  have hlnf_lt : ¬ (4 ≤ lnf ([0, 1, 0, 1, 0] : List ℕ) 1) := by
    rw [← slice_mem_suffix_iff_le_lnf _ (by omega) (by decide) (by omega) (by decide)]
    rw [mem_nonemptySubstr_iff_infix]
    rintro ⟨_, hinf⟩
    rw [slice_eq_take_drop _ (by omega) (by omega),
      slice_eq_take_drop _ (by omega) (by decide)] at hinf
    revert hinf
    decide
  have hlpnf_ge : 2 ≤ lpnf ([0, 1, 0, 1, 0] : List ℕ) 3 := by
    rw [← slice_mem_prefix_iff_le_lpnf _ (by omega) (by decide) (by omega) (by decide)]
    rw [mem_nonemptySubstr_iff_infix]
    refine ⟨?_, ?_⟩
    · rw [slice_eq_take_drop _ (by omega) (by omega)]; decide
    · rw [slice_eq_take_drop _ (by omega) (by omega),
        slice_eq_take_drop _ (by omega) (by omega)]
      decide
  have hlpnf_lt : ¬ (3 ≤ lpnf ([0, 1, 0, 1, 0] : List ℕ) 3) := by
    rw [← slice_mem_prefix_iff_le_lpnf _ (by omega) (by decide) (by omega) (by decide)]
    rw [mem_nonemptySubstr_iff_infix]
    rintro ⟨_, hinf⟩
    rw [slice_eq_take_drop _ (by omega) (by omega),
      slice_eq_take_drop _ (by omega) (by omega)] at hinf
    revert hinf
    decide
  exact ⟨by omega, by omega⟩

/-- Positive and negative non-degenerate witnesses for `IsSquareFree` and Lemma `lem:square-to-C`:
`[0, 1, 2, 0]` (`"abca"`) is square-free whereas `[0, 1, 0, 1, 0]` (`"ababa"`) contains the
square `[0, 1, 0, 1]`. -/
theorem witness_squareFree_separation :
    IsSquareFree ([0, 1, 2, 0] : List ℕ) ∧
    ¬ IsSquareFree ([0, 1, 0, 1, 0] : List ℕ) := by
  rw [isSquareFree_iff_no_periodic_slice, isSquareFree_iff_no_periodic_slice]
  constructor
  · intro i p hi hp hle heq
    have hlen : ([0, 1, 2, 0] : List ℕ).length = 4 := rfl
    rw [hlen] at hle
    have hp_le : p ≤ 2 := by omega
    have hi_le : i ≤ 3 := by omega
    interval_cases p <;> interval_cases i
    all_goals try omega
    all_goals (
      rw [slice_eq_take_drop _ (by omega) (by omega),
        slice_eq_take_drop _ (by omega) (by omega)] at heq
      revert heq; decide)
  · intro hsf
    apply hsf 1 2 le_rfl (by omega) (by decide)
    rw [slice_eq_take_drop _ (by omega) (by omega),
      slice_eq_take_drop _ (by omega) (by omega)]
    decide

end Papers.arxiv_2506_22728
