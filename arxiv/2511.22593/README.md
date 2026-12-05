# Formalization of `arXiv:2511.22593`

Lean 4 formalization of Yaromir Viswanathan, Olivier Adjoua, César Feniou, Siwar Badreddine, and Jean-Philip Piquemal, *An Optimal Framework for Constructing Lie-Algebra Generator Pools: Application to Variational Quantum Eigensolvers for Chemistry* (`arXiv:2511.22593v1`, DOI `10.1038/s42005-026-02879-y`).

## Scope & Summary

All declarations live in `namespace Papers.arxiv_2511_22593` and are verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Proved in full**: every compiled definition (Definitions 1, 2, 3, 5, 6, 7, 10, 11, 16, and Methods Definition 2), every proposition (Propositions 9, 13, 15, 17, and Methods Proposition 4), Methods Example 1 (`P = IXYZ`), Remarks 4, 8, 14, and Methods Remark 3, the general `2N + 1` Pauli-pool cardinality lower bound for `su(2^N)` (`N ≥ 2`), the complete `𝔽₂` alternating-matrix congruence classification (`MatrixCongruent A B ↔ A.rank = B.rank`), and the forward (`⇒`) directions of Theorem 18 (`theorem:1`) and Theorem 19 (`theorem:2`).
- **Formally refuted (see `## Refuted Key Results` and `## Formalization Notes`)**: the converse / characterization claims of **Theorem 18** (`theorem:1`), **Theorem 19** (`theorem:2`), and **Corollary 20** are disproved under all standing and local hypotheses by explicit, `0`-sorry counterexamples under standard Lean axioms (`so8PathPool` vs `su8MCP` on `su(8)`, and `p4Pool` vs `su4MCP` on `su(4)`). Because those three headline characterizations are refuted, this formalization proves all sound upstream/independent results and formal disproofs rather than proving those three converse statements.

## Source & Attribution

- **Title**: *An Optimal Framework for Constructing Lie-Algebra Generator Pools: Application to Variational Quantum Eigensolvers for Chemistry*
- **Author(s)**: Yaromir Viswanathan, Olivier Adjoua, César Feniou, Siwar Badreddine, Jean-Philip Piquemal
- **Copyright**: Copyright © 2025 Yaromir Viswanathan, Olivier Adjoua, César Feniou, Siwar Badreddine, Jean-Philip Piquemal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22593 (`arXiv:2511.22593v1`); DOI: https://doi.org/10.1038/s42005-026-02879-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing assumptions of Section 2 (`main.tex:192-426`, `arXiv:2511.22593v1`) — verified non-vacuous by `Papers.arxiv_2511_22593.standing_hypotheses_nonvacuous` — the converse (`⇐`) / characterization directions of the following three compiled results do not hold, and are disproved under standard Lean axioms:

- **Theorem 18 (`theorem:1`, MCP Congruence Theorem, `main.tex:393-405`, `arXiv:2511.22593v1`)** — refuted by `Papers.arxiv_2511_22593.theorem_1_mcp_congruence_refuted` (sound forward direction proved as `Papers.arxiv_2511_22593.theorem_1_forward_of_mcp`).
- **Theorem 19 (`theorem:2`, Characterizing `A` via Matrix Rank, `main.tex:409-417`, `arXiv:2511.22593v1`)** — refuted by `Papers.arxiv_2511_22593.theorem_2_rank_characterization_refuted` (sound forward direction proved as `Papers.arxiv_2511_22593.theorem_2_forward_of_mcp`).
- **Corollary 20 (`main.tex:419-426`, `arXiv:2511.22593v1`)** — refuted by `Papers.arxiv_2511_22593.corollary_rank_complete_refuted` (on `su(8)` with matching cardinality `7`) and `Papers.arxiv_2511_22593.corollary_rank_complete_refuted_two_qubits` (on `su(4)` with cardinality `4` vs `5`).

Downstream results not formalized (depend on refuted Theorem 18, Theorem 19, Corollary 20): None — Sections 2.4–3 (`main.tex:430-668`) consist of quantum-chemistry discussion and numerical VQE benchmarks with no further theorem statements, and Section 4 (`Methods`, `main.tex:669-698`) is logically independent and formalized in full.

## Formalization Notes

1. **Proposition 13 (`prop:transformation`, `main.tex:350-357`, `arXiv:2511.22593v1`) — wording of `e_i, e_j`**:
   In `main.tex:354-356`, the transformation matrix `(e_1 ... (e_i + e_j) ... e_{|A|})` is accompanied by the text "where `e_i` and `e_j` are the `i`-th and `j`-th columns of `Γ_A`", whereas Remark 14 (`main.tex:358-361`) states that contracting `P_i` onto `P_j` adds row `i` to row `j` and column `i` to column `j` of `Γ_A` over `𝔽₂`. That elementary row/column operation uses the standard basis vectors `e_k` of `𝔽₂^{|A|}` (`Papers.arxiv_2511_22593.elementaryAddMatrix`), under which Proposition 13 holds and is proved as `Papers.arxiv_2511_22593.prop_contraction_gammaMatrix`. Taking `e_k` literally as the `k`-th column of `Γ_A` yields `M = Γ_A * elementaryAddMatrix i j`, which fails already on the 3-element 2-qubit path pool `{i Z_0, i X_0 Z_1, i X_1}` where `Mᵀ * Γ_A * M ≠ Γ_{A'}` (`Papers.arxiv_2511_22593.prop_transformation_literal_columns_counterexample`).

2. **Theorem 18 (`theorem:1`, `main.tex:393-405`), Theorem 19 (`theorem:2`, `main.tex:409-417`), and Corollary 20 (`main.tex:419-426`, `arXiv:2511.22593v1`) — congruence vs. contraction reachability**:
   - The forward (`⇒`) implications are valid: any two complete Pauli pools of the same Lie subalgebra `g ⊆ su(2^N)` have the same `𝔽₂`-linear span in `𝔽₂^{2N}` (`Papers.arxiv_2511_22593.pauliSpan_eq_of_lieClosure_eq`), so their `Γ`-matrices have identical rank (`Papers.arxiv_2511_22593.completePool_gammaMatrix_rank_eq`), and any two MCPs of `g` have equal cardinality and congruent `Γ`-matrices (`Papers.arxiv_2511_22593.theorem_2_forward_of_mcp`, `Papers.arxiv_2511_22593.theorem_1_forward_of_mcp`).
   - The converse (`⇐`) directions fail because arbitrary `GL_m(𝔽₂)` congruence classifies symmetric zero-diagonal `𝔽₂`-matrices solely by their even rank (`Papers.arxiv_2511_22593.matrixCongruent_iff_rank_eq`), whereas anti-commuting pairwise contractions (`ContractionReachable`) are strictly more restrictive: commuting row/column additions can preserve `Γ`-rank while changing the generated Lie algebra. On 2 qubits, `p4Pool` (graph `P_4`, generating `so(5)`) and `disjoint2K2Pool` (graph `2K_2`, generating `su(2) ⊕ su(2)`) have congruent `Γ`-matrices of rank `4`, yet are not connected by any contraction sequence (`Papers.arxiv_2511_22593.congruent_not_contractionReachable_two_qubits`).
   - On 3 qubits (`g = su(8)`), `Papers.arxiv_2511_22593.su8MCP` (`{ZII, XII, ZZI, IXI, IZZ, IIX, IZI}`) is a 7-element Pauli MCP of `su(8)` (`Papers.arxiv_2511_22593.su8MCP_isMCP`, minimal by `Papers.arxiv_2511_22593.su_pauli_pool_card_ge`) with `rank(Γ) = 6`. By contrast, `Papers.arxiv_2511_22593.so8PathPool` (`{YII, ZYI, YIZ, IIY, IYZ, YZI, IYI}`) is an injective 7-element subset of `i P_3^* ∩ su(8)` that is Lie-independent (`Papers.arxiv_2511_22593.so8PathPool_isLieIndependent`), bracket-independent (`Papers.arxiv_2511_22593.so8PathPool_isBracketIndependent`), has a connected (`P_7`) anti-commutation graph (`Papers.arxiv_2511_22593.so8PathPool_gammaGraph_connected`), spans all of `𝔽₂^6` (`Papers.arxiv_2511_22593.so8PathVecs_span_top`), and has `rank(Γ) = 6` — hence its `Γ`-matrix is congruent over `𝔽₂` to `Γ_{su8MCP}` (`Papers.arxiv_2511_22593.so8PathPool_gammaMatrix_congruent_su8MCP`). However, every generator has odd `Y`-count (`1`), so the Lie closure lies inside `so(8) ⊊ su(8)` (`Papers.arxiv_2511_22593.so8PathPool_not_complete`). This yields the disproofs `Papers.arxiv_2511_22593.theorem_1_mcp_congruence_refuted`, `Papers.arxiv_2511_22593.theorem_2_rank_characterization_refuted`, and `Papers.arxiv_2511_22593.corollary_rank_complete_refuted` (as well as the 2-qubit refutation `Papers.arxiv_2511_22593.corollary_rank_complete_refuted_two_qubits`), even under the strengthened hypotheses of Lie-independence and graph connectedness.

3. **Ambient generator alphabet in Minimal Complete Pools (`main.tex:255-257`, `main.tex:110`)**:
   As an abstract real Lie algebra, `su(2^N)` admits 2-element generating sets outside the Pauli basis, whereas the paper studies Pauli-string pools inside `i P_N^*` (which require at least `2N + 1` elements for `N ≥ 2`, proved in `Papers.arxiv_2511_22593.su_pauli_pool_card_ge`). Accordingly, `Papers.arxiv_2511_22593.IsMinimalCompletePoolIn R g S A` records minimality relative to the ambient generator alphabet `S` (instantiated with `S = skewPauliStar N`).

4. **Theorem counter reset in Section 4 (`Methods`)**:
   In `main.tex` (`lines 82–94`), the shared `theorem` counter resets at each `\section`, so Section 2 (`Results`) runs 1–20 while Section 4 (`Methods`, `main.tex:672-698`) restarts at 1 (Example 1, Definition 2, Remark 3, Proposition 4, Remark 5). Exact `main.tex` line ranges are cited in the table below.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_22593.lean` | Umbrella re-export of all 5 modules |
| `Papers/arxiv_2511_22593/LiePrelims.lean` | Adjoint map, bracket/Lie closure, complete pools, MCPs, independence, Proposition 17 |
| `Papers/arxiv_2511_22593/PauliStrings.lean` | Pauli strings, `su(2^N)`, `so(2^N)`, Proposition 9, `φ`, Methods Example 1 & Prop 4 |
| `Papers/arxiv_2511_22593/GammaCongruence.lean` | `Γ`-matrix, contractions, Propositions 13 & 15, `𝔽₂` congruence, forward Theorems 18–19 |
| `Papers/arxiv_2511_22593/LowerBound.lean` | `2N + 1` Pauli lower bound, `su8MCP`, standing non-vacuity, Majorana path closure |
| `Papers/arxiv_2511_22593/Counterexamples.lean` | `so8PathPool` (`so(8) ⊊ su(8)`), formal refutations of Theorems 18–19 & Corollary 20, `P_4` vs `2K_2` |

## Upstream Reuse

- **CslibFrontier**: `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.pauliString` (`CslibFrontier.Foundations.Quantum.Pauli`, `CslibFrontier.Foundations.Quantum.PauliTwirl`), and `sum_signVal_dotProduct_mul_signVal_dotProduct` (`CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles`).
- **TauCeti**: `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J` (`TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`) for the complete symplectic normal form over `𝔽₂`.
- **Mathlib**: `LieAlgebra.ad`, `LieRing.ofAssociativeRing`, `LieSubalgebra.lieSpan`, `Matrix.rank`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `SimpleGraph.Connected`, `ZMod 2`.

## Source-to-Lean Index

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2511_22593` | Status |
| :--- | :--- | :--- |
| Definition 1 (`218–226`, Adjoint map) | `adjointMap`, `adjointMap_associative_apply` | Faithful |
| Definition 2 (`228–235`, `closure`) | `nestedAdjoint`, `bracketClosure`, `lieClosure`, `lieClosure_eq_lieSpan` | Faithful |
| Definition 3 (`238–246`, `compelteness`) | `IsCompletePool` | Faithful |
| Remark 4 (`247–253`) | `isCompletePool_iff_lieSpan_eq`, `isCompletePool_iff_le_of_subset` | Faithful |
| Definition 5 (`255–257`, MCP) | `IsMinimalCompletePoolIn` | Faithful (alphabet-scoped) |
| Definition 6 (`260–283`, Pauli strings) | `pauliI`, `pauliX`, `pauliY`, `pauliZ`, `pauliString`, `pauliString_apply_eq_prod` | Faithful |
| Definition 7 (`284–287`, Pauli basis) | `pauliBasisSet`, `pauliBasisStar`, `skewPauli`, `skewPauliStar` | Faithful |
| Remark 8 (`288–292`) | `specialUnitaryLieAlgebra`, `span_skewPauliStar_eq_specialUnitary` | Faithful |
| Proposition 9 (`293–304`, `prop_com`) | `prop_commutator_dichotomy` | Faithful |
| Definition 10 (`311–312`, Contraction) | `contractPool`, `contractPool_eq_half_lie`, `lieClosure_contractPool` | Faithful |
| Definition 11 (`324–335`, `def::gamma`) | `gammaMatrix`, `gammaMatrix_isSymm`, `gammaMatrix_diag` | Faithful |
| Proposition 13 (`350–357`, `prop:transformation`) | `prop_contraction_gammaMatrix`, `prop_transformation_literal_columns_counterexample` | Repaired (see Note 1) |
| Remark 14 (`358–361`) | `elementaryAddMatrix`, `prop_contraction_gammaMatrix` | Faithful |
| Proposition 15 (`364–370`, `propo:trans2`) | `ContractionReachable`, `prop_contraction_sequence_congruent`, `prop_gammaMatrix_congruent_canonical` | Faithful |
| Definition 16 (`380–387`, `def::brack`) | `IsBracketIndependent`, `IsLieIndependent` | Faithful |
| Proposition 17 (`389`) | `IsMinimalCompletePoolIn.isBracketIndependent`, `IsMinimalCompletePoolIn.isLieIndependent` | Faithful |
| Theorem 18 (`393–405`, `theorem:1`) | `theorem_1_forward_of_mcp` (`⇒`), `theorem_1_mcp_congruence_refuted` (`⇐` refuted) | Converse refuted (see Note 2) |
| Theorem 19 (`409–417`, `theorem:2`) | `theorem_2_forward_of_mcp` (`⇒`), `theorem_2_rank_characterization_refuted` (`⇐` refuted) | Converse refuted (see Note 2) |
| Corollary 20 (`419–426`) | `corollary_rank_complete_refuted`, `corollary_rank_complete_refuted_two_qubits` | Refuted (see Note 2) |
| `so(2^N)` odd-`Y` criterion (`463`) | `specialOrthogonalLieAlgebra`, `skewPauli_mem_specialOrthogonal_iff` | Faithful |
| `2N + 1` Pauli lower bound (`110`) | `su_pauli_pool_card_ge` | Faithful |
| Methods Example 1 (`672–675`, `example1`) | `example_ixyz` | Faithful |
| Methods Definition 2 (`676–682`) | `pauliBinaryEquiv`, `pauliBinaryMap` | Faithful |
| Methods Proposition 4 (`688–694`) | `prop_binary_symplectic_commutation` | Faithful |
