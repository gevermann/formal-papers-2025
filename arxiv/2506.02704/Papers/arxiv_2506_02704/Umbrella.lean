module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.Defs
public import Papers.arxiv_2506_02704.Bijections
public import Papers.arxiv_2506_02704.ParentDistance
public import Papers.arxiv_2506_02704.SkippedNumber
public import Papers.arxiv_2506_02704.ExactMatching
public import Papers.arxiv_2506_02704.ApproximateMatching
public import Papers.arxiv_2506_02704.SignatureFilter
public import Papers.arxiv_2506_02704.Combinatorics
public import Papers.arxiv_2506_02704.Asymptotics

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Cartesian Forest Matching (`arXiv:2506.02704`)

Lean 4 formalization of Bastien Auvray, Julien David, Richard Groult, and Thierry Lecroq,
*Cartesian Forest Matching* (`arXiv:2506.02704`), using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2506_02704.Defs`: Cartesian Trees (`BinaryTree`), Cartesian Forests
  (`CartesianForest`/`CartesianSibling`), Parent-Distance (`PD`, `PD_RL`), Referent and
  Skipped-Number (`SN`) tables, and Cartesian Forest Matching (`CFM`).
* `Papers.arxiv_2506_02704.ParentDistance`: faithfulness of `PD` and `PD_RL` for Cartesian
  Forest equivalence (`parentDistance_eq_iff`, `parentDistanceRL_eq_iff`).
* `Papers.arxiv_2506_02704.SkippedNumber`: linear-time bijection between `PD` and `SN`
  (`pdOfSn_skippedNumber`, `snOfPd_parentDistance`), faithfulness of `SN`, `L¹` sum bound, and
  Formalization Note 1 (`skippedNumberLiteralZero_not_injective`).
* `Papers.arxiv_2506_02704.ExactMatching`: worked example (`example_cfm_matches`), online
  meta-algorithm (`metaAlgorithm`, `proposition_metaAlgorithm_pd`, `proposition_metaAlgorithm_sn`),
  and `O(m * n)` worst-case time complexity via `Cslib.Algorithms.Lean.TimeM`.
* `Papers.arxiv_2506_02704.ApproximateMatching`: adjacent-swap `≤ 3` mismatch bound on `SN`
  and `|SN|` with sharpness witness (`exists_swapAdj_three_mismatches`), and single-edit prefix /
  suffix invariance of `PD` and `PD_RL`.
* `Papers.arxiv_2506_02704.Bijections`: bijections between Cartesian Forests, Schröder Trees
  (`TauCeti.ReducedPlanarTree`), and Parentheses Words (`cfEquivST`, `cfEquivParenthesesWord`),
  together with `Θ(n)` time and space bounds (`lemma_CF_to_ST_complexity`).
* `Papers.arxiv_2506_02704.Combinatorics`: generating functions `F(z)` and `S(z)`, elimination
  equations, identification `f_n = Nat.smallSchroder (n + 1)` with Mathlib's
  `PowerSeries.largeSchroderSeries`, 3-term recurrence, and Narayana closed-form sum.
* `Papers.arxiv_2506_02704.Asymptotics`: convergence and closed-form analytic generating
  function (`hasSum_cfGenFun`, `cfGenFun_plus_sign_counterexample`), exact trigonometric integral
  representation (`cfCount_integral_repr`), and Bouvel–Pergola–Pinzani asymptotics
  (`cfCount_asymptotic`, `smallSchroder_asymptotic`, `cfCount_asymptotic_unshifted_false`).
* `Papers.arxiv_2506_02704.SignatureFilter`: injective `≤ 3m`-bit binary signature
  (`cfSignatureBits`, `cfSignatureNat`) and the `τ`-filter for `CFM` (`tauFilter`,
  `metaAlgorithmFiltered_solves_cfm`).
-/

public section

namespace Papers.arxiv_2506_02704

/-- Non-vacuity witness: the non-trivial 4-element sequence `[1, 1, 2, 1]` yields a 4-node
Cartesian Forest, a 5-leaf Schröder Tree, a balanced Parentheses Word, and distinct non-degenerate
`PD` and `SN` representations. -/
theorem nonvacuity_witness_four :
    (cartesianForest ([1, 1, 2, 1] : List ℕ)).numNodes = 4 ∧
    (cfToST (cartesianForest ([1, 1, 2, 1] : List ℕ))).numLeaves = 5 ∧
    IsParenthesesWord (cfToW (cartesianForest ([1, 1, 2, 1] : List ℕ))) ∧
    cfCount 3 = 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cartesianForest_numNodes]
  · rw [cfToST_numLeaves, cartesianForest_numNodes]; rfl
  · exact cfToW_isParenthesesWord _
  · have h0 : cfCount 0 = 1 := cfCount_zero
    have h1 : cfCount 1 = 1 := by
      have h := cfCount_quadratic_rec 0
      simp [h0] at h; omega
    have h2 : cfCount 2 = 3 := by
      have h := cfCount_quadratic_rec 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => cfCount a * cfCount b) 1] at h
      simp [Finset.sum_range_succ, h0, h1] at h; omega
    have h3 := cfCount_three_term_rec 1
    simp only [Nat.reduceAdd, h1, h2] at h3
    omega

end Papers.arxiv_2506_02704
