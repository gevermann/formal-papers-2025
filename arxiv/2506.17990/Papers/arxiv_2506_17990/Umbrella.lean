module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17990.KrasnoselskijIteration
public import Papers.arxiv_2506_17990.LinearPseudocontractiveComparison
public import Papers.arxiv_2506_17990.LinearSpectralStability
public import Papers.arxiv_2506_17990.LinearWeightedInfComparison
public import Papers.arxiv_2506_17990.MonotoneOperatorsAndSystems
public import Papers.arxiv_2506_17990.MultiAgentConsensus
public import Papers.arxiv_2506_17990.NormsAndMajorants
public import Papers.arxiv_2506_17990.RademacherJacobian
public import Papers.arxiv_2506_17990.SpectralSubspaceDecay
public import Papers.arxiv_2506_17990.ZeroFindingAndNeuralOperators

/-!
# Formalization of `arXiv:2506.17990v1`

This umbrella module re-exports the Lean 4 formalization of Diego Deplano, Sergio Grammatico,
and Mauro Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and
Monotone Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with every declaration placed strictly inside
`namespace Papers.arxiv_2506_17990`.

## Modules

- `Papers.arxiv_2506_17990.NormsAndMajorants`: Sections 2.A–2.B (matrix majorants, zero sets,
  weighted $\ell_\infty$ and $\ell_2$ norms, Lipschitz/contractive/enriched weakly contractive
  operators, strict pseudocontractivity, and Hilbert-space equivalence Proposition 1).
- `Papers.arxiv_2506_17990.SpectralSubspaceDecay`: symmetric positive definite matrix square
  roots (`exists_posDef_sq_eq`) and uniform exponential decay on strictly contractive generalized
  eigenspaces (`subspace_strict_decay`).
- `Papers.arxiv_2506_17990.LinearSpectralStability`: discrete-time Lyapunov/Gram matrix
  existence for marginally stable real matrices with semi-simple unit-circle eigenvalues
  (`exists_posDef_gram_of_real_matrix`).
- `Papers.arxiv_2506_17990.KrasnoselskijIteration`: Section 3.A (`krasnoselskiiAvg`, Lemma 1,
  Ishikawa asymptotic regularity and convergence, Theorem 4 `thm_nonlin_bene_part_a` and
  `thm_nonlin_bene_part_b`, and `Fin 2` non-vacuity witnesses).
- `Papers.arxiv_2506_17990.RademacherJacobian`: Section 2.A Remark 1 and Section 2.C (Rademacher
  Jacobian calculus, `thm_inf_coenex`, `diagL`, `bStar`, `bStar_isLeast`, `cor_inf_conex`,
  `cor_inf_conex2`, `cor_inf_conex2_linear`, and `cor_inf_conex2_counterexample`).
- `Papers.arxiv_2506_17990.MonotoneOperatorsAndSystems`: Sections 2.D–2.E (weighted $\ell_\infty$
  strong monotonicity, Eq. (9) counterexample, Proposition 2, Theorem 2 `thm_mono_ene_*`,
  order-preserving maps, Proposition 3, strict subhomogeneity, Proposition 4, Theorem 3
  `thm_monoKSPC`, and Corollary 3 `cor_monoKSPC`).
- `Papers.arxiv_2506_17990.LinearPseudocontractiveComparison`: Section 3.B Proposition 5
  (`prop_belgio_forward`, `prop_belgio_iff`), defective unit-circle counterexample
  (`prop_belgio_converse_counterexample`), and `Fin 2` witness (`prop_belgio_nonvacuous_fin_two`).
- `Papers.arxiv_2506_17990.LinearWeightedInfComparison`: Sections 3.B–3.C (`exmp_counter`,
  `thm_nonlin_bene_converse_counterexample`, Proposition 6 `prop_suff_eigenvalues` and
  `prop_suff_converse_counterexample`, and Example 2 `exmp_largerss`).
- `Papers.arxiv_2506_17990.ZeroFindingAndNeuralOperators`: Sections 3.C–4 (Corollary 4
  `cor_nonlin_bene_mono_*`, forward-step operator `forwardStepOp`, Theorem 5 `thm_fsm` and
  `thm_fsm_diagL_max_zero_counterexample`, Section 4.A `sec_aff_example`, Section 4.B Assumption 1
  `IsNonlinearDiagonalSector`, Leaky ReLU, diagonal-affine criterion, and `sec_dnl_example`).
- `Papers.arxiv_2506_17990.MultiAgentConsensus`: Section 5 (`masLaplacianOp`, `masConsensusOp`,
  `consensusSet`, Theorem 6 `thm_consensus_DT_part1` and `thm_consensus_DT_part2`,
  `thm_consensus_DT_jacobian_step_counterexample`, and
  `thm_consensus_DT_subone_nonvacuous_fin_two`).
-/

namespace Papers.arxiv_2506_17990

end Papers.arxiv_2506_17990
