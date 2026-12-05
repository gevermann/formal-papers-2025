module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.CSPAlgorithms
public import Papers.arxiv_2510_15529.CSSP
public import Papers.arxiv_2510_15529.LowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Witnesses and Formalization-Note Confirmations

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses (zero
`sorry`, zero `native_decide`, standard Lean axioms only) across every major problem and theorem in
`arXiv:2510.15529`, together with compiling witnesses backing the collegial remarks in
`Papers/arxiv_2510_15529/README.md` (`## Formalization Notes`):

* Hamming CSP (`σ = 4, k = 3, n = 4`): solvable at `d = 2`, unsolvable at `d = 1`, with dirty
  columns bounded by `k * d` (`witness_hamming_csp_solvable`, `witness_hamming_csp_unsolvable`).
* Binary CSP ↔ RSP equivalence (`witness_binary_csp_rsp`).
* Levenshtein CSP & Nicolas–Rivals hyperlattice reachability (`k = 2, n = 3, d = 1`,
  `witness_levenshtein_csp`).
* Hamming CSSP & Marx's generator (`k = 3, n = 4, L = 3, d = 1`, `witness_cssp_and_generator`).
* Perfect-tree Markov chain at `d = 2` (`13` states) jointly satisfying all hypotheses of MNRS
  quantum walk search and `prop_csp_hamming` (`witness_treeChain_mnrs_joint`).
* Constant-weight block reduction on concrete satisfiable and unsatisfiable `ValidQCNF 2 2`
  instances (`witness_validQCNF_reduction`).
* Compiling witnesses for the three quantitative notes in `## Formalization Notes`
  (`note_allSubstrings_card_gt_k_mul_n_sub_L`, `note_treeNode_card_gt_d_ary`,
  `note_q3_base2_below_qseth_barrier`).
-/

public section

namespace Papers.arxiv_2510_15529

open Finset

/-! ### Hamming CSP Witnesses (`σ = 4, k = 3, n = 4`) -/

/-- Non-degenerate Hamming CSP instance of `k = 3` length-`4` strings over `Fin 4`:
`[0, 1, 2, 3]`, `[0, 2, 2, 1]`, `[0, 3, 2, 0]` (unanimous at columns `0, 2`; dirty at `1, 3`). -/
def hammingWitnessStrings : Fin 3 → Fin 4 → Fin 4
  | ⟨0, _⟩ => ![0, 1, 2, 3]
  | ⟨1, _⟩ => ![0, 2, 2, 1]
  | ⟨2, _⟩ => ![0, 3, 2, 0]

/-- `hammingWitnessStrings` is solvable for `d = 2` (witnessed by `![0, 1, 2, 3]`). -/
theorem witness_hamming_csp_solvable : HasHammingClosestString hammingWitnessStrings 2 := by
  refine hasHammingClosestString_iff.mpr ⟨![0, 1, 2, 3], isHammingClosestString_iff.mpr fun i => ?_⟩
  fin_cases i <;> decide

/-- `hammingWitnessStrings` is unsolvable for `d = 1` (pigeonhole over the 2 dirty columns). -/
theorem witness_hamming_csp_unsolvable : ¬ HasHammingClosestString hammingWitnessStrings 1 := by
  intro h
  obtain ⟨s, hs⟩ := hasHammingClosestString_iff.mp h
  rw [isHammingClosestString_iff] at hs
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have hsum : hammingDist s (hammingWitnessStrings 0) +
      hammingDist s (hammingWitnessStrings 1) +
      hammingDist s (hammingWitnessStrings 2) ≤ 3 := by omega
  have hcol1 : ∀ a : Fin 4, 2 ≤
      (if a ≠ hammingWitnessStrings 0 1 then 1 else 0) +
      (if a ≠ hammingWitnessStrings 1 1 then 1 else 0) +
      (if a ≠ hammingWitnessStrings 2 1 then 1 else 0) := by
    intro a; fin_cases a <;> decide
  have hcol3 : ∀ a : Fin 4, 2 ≤
      (if a ≠ hammingWitnessStrings 0 3 then 1 else 0) +
      (if a ≠ hammingWitnessStrings 1 3 then 1 else 0) +
      (if a ≠ hammingWitnessStrings 2 3 then 1 else 0) := by
    intro a; fin_cases a <;> decide
  have hexpand : ∀ i : Fin 3,
      hammingDist s (hammingWitnessStrings i) =
        ∑ p : Fin 4, (if s p ≠ hammingWitnessStrings i p then 1 else 0) := fun i => by
    simp only [hammingDist, Finset.card_filter]
  rw [hexpand 0, hexpand 1, hexpand 2] at hsum
  simp only [Fin.sum_univ_four] at hsum
  have hc1 := hcol1 (s 1)
  have hc3 := hcol3 (s 3)
  omega

/-- Dirty-column preprocessing bound holds on `hammingWitnessStrings` (`≤ 3 * 2 = 6`). -/
theorem witness_hamming_dirtyCols_bound : (dirtyCols hammingWitnessStrings).card ≤ 6 :=
  dirtyCols_card_le_of_solvable hammingWitnessStrings witness_hamming_csp_solvable

/-! ### Binary CSP ↔ RSP Witness (`k = 3, n = 4, d = 1`) -/

/-- Non-degenerate binary CSP instance `[0000, 0001, 0010]` with closest string `0000` at `d = 1`.
-/
def binaryWitnessStrings : Fin 3 → Fin 4 → Bool
  | ⟨0, _⟩ => ![false, false, false, false]
  | ⟨1, _⟩ => ![false, false, false, true]
  | ⟨2, _⟩ => ![false, false, true, false]

/-- Joint witness for `HasHammingClosestString` and `HasHammingRemotestString` via bit-flipping. -/
theorem witness_binary_csp_rsp :
    HasHammingClosestString binaryWitnessStrings 1 ∧
      HasHammingRemotestString (fun i => flipBits (binaryWitnessStrings i)) 3 := by
  have hcsp : HasHammingClosestString binaryWitnessStrings 1 := by
    refine hasHammingClosestString_iff.mpr
      ⟨![false, false, false, false], isHammingClosestString_iff.mpr fun i => ?_⟩
    fin_cases i <;> decide
  exact ⟨hcsp, (hasHammingClosestString_iff_rsp binaryWitnessStrings (by omega : 1 ≤ 4)).mp hcsp⟩

/-! ### Levenshtein CSP and Nicolas–Rivals Hyperlattice Witness (`k = 2, n = 3, d = 1`) -/

/-- Non-degenerate Levenshtein CSP instance `[0, 1, 2]` and `[1, 2, 0]` over `Fin 3`, with closest
string `[1, 2]` at Levenshtein distance `1` (whereas Hamming distance is `3`). -/
def levWitnessStrings : Fin 2 → Fin 3 → Fin 3
  | ⟨0, _⟩ => ![0, 1, 2]
  | ⟨1, _⟩ => ![1, 2, 0]

/-- Joint witness for `HasLevenshteinClosestString` and Nicolas–Rivals `HlReach` (`nrEdge`). -/
theorem witness_levenshtein_csp :
    let vStart : HyperlatticeVertex 4 4 := fun _ => ⟨0, by omega⟩
    let vEnd : HyperlatticeVertex 4 4 := fun _ => ⟨3, by omega⟩
    HasLevenshteinClosestString (fun i => List.ofFn (levWitnessStrings i)) 1 ∧
      HlReach (nrEdge levWitnessStrings 1) vStart vEnd := by
  intro vStart vEnd
  have hsol : HasLevenshteinClosestString (fun i => List.ofFn (levWitnessStrings i)) 1 := by
    refine hasLevenshteinClosestString_iff.mpr
      ⟨[(1 : Fin 3), 2], isLevenshteinClosestString_iff.mpr fun i => ?_⟩
    fin_cases i
    · dsimp only
      have h0 : List.ofFn (levWitnessStrings ⟨0, by omega⟩) = [(0 : Fin 3), 1, 2] := by decide
      rw [h0]
      calc levenshteinDist [(1 : Fin 3), 2] [0, 1, 2]
          ≤ 1 + levenshteinDist [(1 : Fin 3), 2] [1, 2] := by
            rw [levenshteinDist_cons_cons]
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 1 := by simp [levenshteinDist_self]
    · dsimp only
      have h1 : List.ofFn (levWitnessStrings ⟨1, by omega⟩) = [(1 : Fin 3), 2, 0] := by decide
      rw [h1]
      rw [levenshteinDist_cons_cons, ite_eq_left rfl, zero_add]
      refine (min_le_left _ _).trans ?_
      rw [levenshteinDist_cons_cons, ite_eq_left rfl, zero_add]
      refine (min_le_left _ _).trans ?_
      simp [levenshteinDist_nil_left]
  exact ⟨hsol, (nrReach_iff_solvable (k := 2) (n := 3) (d := 1) (by omega) (by omega)
    levWitnessStrings).mpr hsol⟩

/-! ### Hamming CSSP and Generator Witness (`k = 3, n = 4, L = 3, d = 1`) -/

/-- Non-degenerate Hamming CSSP instance (`k = 3, n = 4, L = 3, d = 1`) over `Fin 4`:
`[3, 0, 1, 2]`, `[0, 1, 3, 3]`, `[2, 0, 2, 2]`, all within Hamming distance `1` of `[0, 1, 2]` on a
contiguous length-`3` substring! -/
def csspWitnessStrings : Fin 3 → Fin 4 → Fin 4
  | ⟨0, _⟩ => ![3, 0, 1, 2]
  | ⟨1, _⟩ => ![0, 1, 3, 3]
  | ⟨2, _⟩ => ![2, 0, 2, 2]

/-- Joint witness for `HasHammingClosestSubstring` and Marx's generator (`lem_generator`). -/
theorem witness_cssp_and_generator :
    HasHammingClosestSubstring csspWitnessStrings 3 1 ∧
      ∃ (sHat : Fin 3 → Fin 4) (G : Finset (Fin 3 → Fin 4)),
        IsHammingClosestSubstring csspWitnessStrings 1 sHat ∧
        IsGenerator G sHat ∧
        G.Nonempty ∧ G ⊆ allSubstrings csspWitnessStrings 3 (by omega) ∧
        G.card ≤ Nat.log 2 1 + 2 ∧ generatorConflict G ≤ 1 * (Nat.log 2 1 + 2) := by
  have his : IsHammingClosestSubstring csspWitnessStrings 1 ![0, 1, 2] := by
    refine isHammingClosestSubstring_iff.mpr fun i => ?_
    fin_cases i
    · dsimp only
      have hsub : substringAt (csspWitnessStrings 0) 1 (by omega) =
          (![0, 1, 2] : Fin 3 → Fin 4) := by
        ext p; rw [substringAt_apply]; fin_cases p <;> decide
      refine ⟨![0, 1, 2], isFixedLenSubstring_iff.mpr ⟨1, by omega, hsub.symm⟩, by decide⟩
    · dsimp only
      have hsub : substringAt (csspWitnessStrings 1) 0 (by omega) =
          (![0, 1, 3] : Fin 3 → Fin 4) := by
        ext p; rw [substringAt_apply]; fin_cases p <;> decide
      refine ⟨![0, 1, 3], isFixedLenSubstring_iff.mpr ⟨0, by omega, hsub.symm⟩, by decide⟩
    · dsimp only
      have hsub : substringAt (csspWitnessStrings 2) 1 (by omega) =
          (![0, 2, 2] : Fin 3 → Fin 4) := by
        ext p; rw [substringAt_apply]; fin_cases p <;> decide
      refine ⟨![0, 2, 2], isFixedLenSubstring_iff.mpr ⟨1, by omega, hsub.symm⟩, by decide⟩
  exact ⟨hasHammingClosestSubstring_iff.mpr ⟨![0, 1, 2], his⟩,
    lem_generator (k := 3) (n := 4) (L := 3) (d := 1) (by omega) (by omega) csspWitnessStrings his⟩

/-! ### Perfect-Tree Markov Chain and MNRS Joint-Hypothesis Witness (`d = 2`, 13 states) -/

/-- Exact cardinality of `TreeNode 2`: `1 + 3 + 3^2 = 13`. -/
private theorem card_treeNode_two : Fintype.card (TreeNode 2) = 13 := by
  rw [Fintype.card_congr (TreeNode.toSigmaEquiv 2), Fintype.card_sigma]
  simp [Fin.sum_univ_three]

/-- Joint non-degenerate witness on the `13`-state perfect ternary tree `TreeNode 2` satisfying all
hypotheses of `quantum_search_via_random_walk` and instantiating `prop_csp_hamming` on
`hammingWitnessStrings`. -/
theorem witness_treeChain_mnrs_joint :
    let P := treeChain 2 (by omega)
    let π := treeStationary 2 (by omega)
    let M := markedTreeNodes (d := 2) (by omega : 0 < 3) hammingWitnessStrings
    Fintype.card (TreeNode 2) = 13 ∧
    (∀ x : TreeNode 2, 0 < π x) ∧
    P.IsReversible π ∧
    IsLazy P ∧
    0 < P.spectralGap π ∧
    M.Nonempty ∧
    (1 / (2 * (2 : ℝ) * ((2 + 1 : ℝ) ^ 2)) ≤ piMass π M) := by
  intro P π M
  have hd : 1 ≤ (2 : ℕ) := by omega
  have hπ_pos : ∀ x : TreeNode 2, 0 < π x := fun x =>
    pos_iff_ne_zero.mpr (treeStationary_ne_zero 2 hd x)
  have hrev : P.IsReversible π := treeChain_isReversible 2 hd
  have hlazy : IsLazy P := treeChain_isLazy 2 hd
  have hnt : Nontrivial (TreeNode 2) :=
    ⟨⟨⟨⟨0, by omega⟩, Fin.elim0⟩, ⟨⟨1, by omega⟩, fun _ => ⟨0, by omega⟩⟩, fun h => by
      have := congrArg (fun x : TreeNode 2 => x.depth.1) h
      simp at this⟩⟩
  have hgap_gt := treeChain_spectralGap_gt 2 hd
  rw [hlazy.absSpectralGap_eq_spectralGap hrev (treeStationary_ne_zero 2 hd)] at hgap_gt
  have hgap_pos : 0 < P.spectralGap π := lt_trans (by positivity) hgap_gt
  have hM_ne : M.Nonempty :=
    (markedTreeNodes_nonempty_iff (d := 2) (by omega : 0 < 3) hammingWitnessStrings).mpr
      witness_hamming_csp_solvable
  exact ⟨card_treeNode_two, hπ_pos, hrev, hlazy, hgap_pos, hM_ne,
    treeStationary_marked_ge 2 hd hM_ne⟩

/-! ### Section 4.1 Constant-Weight Block Reduction Witness (`q = 2, K = 2, B = 1, h = 1`) -/

/-- Concrete satisfiable `ValidQCNF 2 2` instance on `N = 2` variables and `M = 2` clauses:
`(x_0 ≠ 0 ∨ x_1 ≠ 1) ∧ (x_0 ≠ 1)` (satisfied by `x_0 = 0, x_1 = 0`). -/
def qcnfSatWitness : ValidQCNF 2 2 :=
  ⟨2, [[(0, 0), (1, 1)], [(0, 1)]], by
    rw [isValidQCNF_iff]
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · refine ⟨by decide, fun lit hlit => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl <;> decide
    · refine ⟨by decide, fun lit hlit => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl; decide⟩

/-- Concrete unsatisfiable `ValidQCNF 2 2` instance on `N = 1` variable and `M = 2` clauses:
`(x_0 ≠ 0) ∧ (x_0 ≠ 1)`. -/
def qcnfUnsatWitness : ValidQCNF 2 2 :=
  ⟨1, [[(0, 0)], [(0, 1)]], by
    rw [isValidQCNF_iff]
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · refine ⟨by decide, fun lit hlit => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl; decide
    · refine ⟨by decide, fun lit hlit => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl; decide⟩

/-- Joint positive and negative witness for `redValid` and `mem_validQCNFSat_iff_redValid` at
`q = 2, K = 2, B = 1, h = 1` (`2^1 = 2 ≤ Nat.choose 2 1 = 2`). -/
theorem witness_validQCNF_reduction :
    have hqB : 2 ^ 1 ≤ Nat.choose (2 * 1) 1 := by decide
    redValid (K := 2) hqB qcnfSatWitness ∈ ValidBinaryCSPSat ∧
      redValid (K := 2) hqB qcnfUnsatWitness ∉ ValidBinaryCSPSat := by
  have hqB : 2 ^ 1 ≤ Nat.choose (2 * 1) 1 := by decide
  have hsat : qcnfSatWitness ∈ ValidQCNFSat 2 2 := by
    rw [mem_validQCNFSat_iff, qcnfHasSat_iff]
    refine ⟨fun _ => ⟨0, by omega⟩, fun C hC => ?_⟩
    simp only [qcnfSatWitness, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨(1, 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide, by decide⟩
    · exact ⟨(0, 1), List.mem_cons_self .., by decide, by decide⟩
  have hunsat : qcnfUnsatWitness ∉ ValidQCNFSat 2 2 := by
    rw [mem_validQCNFSat_iff, qcnfHasSat_iff]
    rintro ⟨x, hx⟩
    obtain ⟨lit0, hlit0, hlt0, hne0⟩ := hx [(0, 0)] (List.mem_cons_self ..)
    obtain ⟨lit1, hlit1, hlt1, hne1⟩ := hx [(0, 1)] (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [List.mem_singleton] at hlit0 hlit1
    subst hlit0; subst hlit1
    have hval := (x ⟨0, hlt0⟩).2
    have heq_idx : (⟨0, hlt0⟩ : Fin qcnfUnsatWitness.numVars) = ⟨0, hlt1⟩ := rfl
    rw [heq_idx] at hne0 hval
    dsimp only at hne0 hne1
    omega
  exact ⟨(mem_validQCNFSat_iff_redValid (by omega) (by omega) (by omega) (by omega) hqB
      qcnfSatWitness).mp hsat,
    fun h => hunsat ((mem_validQCNFSat_iff_redValid (by omega) (by omega) (by omega) (by omega) hqB
      qcnfUnsatWitness).mpr h)⟩

/-! ### Compiling Witnesses for `## Formalization Notes` -/

/-- Compiling witness for the `main.tex:642` remark (`|T| ≤ k(n - L)` vs exact `k(n - L + 1)`):
for `k = 2` distinct strings of length `n = 3` and substring length `L = 3`, `k * (n - L) = 0`,
whereas `(allSubstrings S 3 (by omega)).card = 2 ≤ k * (n - L + 1) ≤ k * n`. -/
theorem note_allSubstrings_card_gt_k_mul_n_sub_L :
    let S : Fin 2 → Fin 3 → Bool := ![
      ![false, false, false],
      ![true, true, true]
    ]
    2 * (3 - 3) < (allSubstrings S 3 (by omega)).card ∧
      (allSubstrings S 3 (by omega)).card = 2 * (3 - 3 + 1) := by
  intro S
  have heq : allSubstrings S 3 (by omega) =
      ({![false, false, false], ![true, true, true]} : Finset (Fin 3 → Bool)) := by
    ext t
    rw [mem_allSubstrings_iff]
    simp only [isFixedLenSubstring_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, pos, hpos, rfl⟩
      have hpos0 : pos = 0 := by omega
      subst hpos0
      fin_cases i
      · left; ext p; rw [substringAt_apply]; fin_cases p <;> rfl
      · right; ext p; rw [substringAt_apply]; fin_cases p <;> rfl
    · rintro (rfl | rfl)
      · refine ⟨0, 0, by omega, ?_⟩
        ext p; rw [substringAt_apply]; fin_cases p <;> rfl
      · refine ⟨1, 0, by omega, ?_⟩
        ext p; rw [substringAt_apply]; fin_cases p <;> rfl
  rw [heq]
  have hne : (![false, false, false] : Fin 3 → Bool) ≠ ![true, true, true] := by decide
  rw [card_pair hne]
  decide

/-- Compiling witness for the `main.tex:513, 877` vs `main.tex:523` remark (`1 ≤ j_i ≤ d` vs
`1 ≤ j_i ≤ d + 1` matching `|V_l| = (d + 1)^l`): at `d = 2`, a `d`-ary tree of depth `d` has only
`1 + 2 + 2^2 = 7` nodes, strictly fewer than the `1 + 3 + 3^2 = 13` nodes of `TreeNode 2`. -/
theorem note_treeNode_card_gt_d_ary :
    ∑ l ∈ range 3, 2 ^ l < Fintype.card (TreeNode 2) ∧
      Fintype.card (TreeNode 2) = ∑ l ∈ range 3, (2 + 1) ^ l := by
  rw [card_treeNode_two]
  decide

/-- Compiling witness for the `main.tex:430` (`thm:reduction`) remark: for `q = 3` and `ε = 1 / 2`,
the base-2 factor `2^{1 - ε / 2} = 2^{3 / 4}` is strictly smaller than `3^{1 / 2}` (the Basic
`(3, K)`-CNF SAT QSETH threshold), because `(2^{3 / 4})^4 = 8 < 9 = (3^{1 / 2})^4`. Hence for
general `q ≥ 2`, the reduction yields base `q` (`thm_reduction_general`), specializing to base `2`
at `q = 2` (`thm_reduction_binary`). -/
theorem note_q3_base2_below_qseth_barrier :
    (2 : ℝ) ^ ((1 : ℝ) - (1 / 2 : ℝ) / 2) < (3 : ℝ) ^ ((1 : ℝ) / 2) := by
  have h1 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : ((3 : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hlt : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < ((3 : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) := by
    linarith
  have hle : (2 : ℝ) ^ ((3 : ℝ) / 4) < (3 : ℝ) ^ ((1 : ℝ) / 2) := by
    by_contra hge
    push Not at hge
    have hpow : ((3 : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hge 4
    linarith
  convert hle using 2
  norm_num

end Papers.arxiv_2510_15529
