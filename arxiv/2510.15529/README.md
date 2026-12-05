# Parameterized Quantum Algorithms for Closest String Problems (`arXiv:2510.15529`)

Lean 4 (`v4.36.0`) formalization of *Parameterized quantum algorithms for closest string problems*
by Josh Cudby and Sergii Strelchuk (`arXiv:2510.15529`). Every compiled definition, algorithm,
lemma, proposition, and theorem of the paper is formalized unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_15529`,
with zero `sorry`s and zero custom axioms or megatheorems (`Basic (q, K)-CNF SAT QSETH` is stated
strictly as a `Prop` hypothesis `BasicQSETH`).

## Source & Attribution

- **Title**: *Parameterized quantum algorithms for closest string problems*
- **Author(s)**: Josh Cudby, Sergii Strelchuk
- **Copyright**: Copyright © 2025 Josh Cudby, Sergii Strelchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15529 (`arXiv:2510.15529`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2510_15529.BasicQSETH` (*Basic `(q, K)`-CNF SAT QSETH*, Buhrman et al. 2021, `main.tex:434-436`), passed explicitly as a `Prop` binder to `Papers.arxiv_2510_15529.binary_csp_qseth_lower_bound`.

## Upstream Libraries Reused

- **Mathlib**: `hammingDist`, `PMF`, `EuclideanSpace`, `LinearIsometryEquiv`, `Matrix.IsHermitian`
  spectral theorem, real analysis and asymptotic bounds.
- **Cslib**: `Cslib.Algorithms.Lean.EditDistance` (`editDist`, `Costs.unit`, `EditScript`,
  `EditOp`), `Cslib.Probability.MarkovChain` (`IsStationary`, `IsReversible`, `spectralGap`,
  `absSpectralGap`), `Cslib.Quantum` (`GateCode`, `acceptProb`, `Grover`, `StateVector`, `QPE`).
- **CslibFrontier**: `CslibFrontier.Computability.Complexity.FineGrained` (`DecidableInTimeO`,
  `ComputableInO`), `Turing.MultiTapeTM.ComputableInPolyTime` and multi-tape TM polynomial-time
  combinators (`PolyTime.Nat`, `PolyTime.List`, `PolyTime.BitString`, `PolyTime.Option`).

## Module Inventory

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2510_15529.Defs` | String distances (Hamming, Levenshtein, weighted edit), Problems 1 & 2 (CSP/CSSP), binary CSP ↔ RSP equivalence, `InFPT`/`InXP`, `DecidableInQuantumTimeO` |
| `Papers.arxiv_2510_15529.MarkovSpectral` | Lazy chains, Kolmogorov's criterion, mixing-time bounds, Cheeger's inequality, canonical-path congestion, eigenvalue gap bound, classical walk search |
| `Papers.arxiv_2510_15529.TreeWalk` | Perfect `(d + 1)`-ary tree Markov chain `treeChain`, stationary distribution, canonical paths, congestion `< 8 d`, spectral gap `> 2⁻⁹ d⁻²` |
| `Papers.arxiv_2510_15529.QuantumSearch` | Unknown-count Grover / BBHT search (`thm:grover`), coherent oracle composition, majority-vote error amplification |
| `Papers.arxiv_2510_15529.QuantumMinFinding` | Dürr–Høyer quantum minimum and maximum finding (Theorem 2) with exact rank-order expected-query bounds |
| `Papers.arxiv_2510_15529.QuantumDP` | Hyperlattice quantum dynamic programming (`thm:qdp`, Glos et al. 2021) with base bounds `m / e ≤ qdpBase m < m` |
| `Papers.arxiv_2510_15529.SzegedyWalk` | Szegedy quantum walk operator, discriminant matrix spectrum, phase-detection reflection error bound |
| `Papers.arxiv_2510_15529.QuantumWalk` | MNRS quantum search via random walk (`thm:q_search`, Appendix A.2) |
| `Papers.arxiv_2510_15529.CSPAlgorithms` | Propositions 1–3 (`prop_csp_trivial`, `prop_csp_hamming`, `prop_csp_levenshtein`), Gramm et al.'s `TreeSearch` (Theorem 8, `thm_treesearch`), Nicolas–Rivals Levenshtein DP (`nrReach_iff_solvable`) |
| `Papers.arxiv_2510_15529.CSSP` | Marx's generator lemma (Lemma 2, `lem_generator`) and Proposition 4 (`prop_cssp_hamming`) |
| `Papers.arxiv_2510_15529.ReductionCore` | Valid `(q, K)`-CNF and binary CSP languages, `BasicQSETH` (Conjecture 1), constant-weight parameter selection, multi-tape TM poly-time computability of `redValid` |
| `Papers.arxiv_2510_15529.LowerBound` | Exact soundness/completeness of `redValid`, Theorem 6 (`thm_reduction_general`, `thm_reduction_binary`), Theorem 7 Basic QSETH lower bound (`binary_csp_qseth_lower_bound`) |
| `Papers.arxiv_2510_15529.Witnesses` | Non-degenerate joint-hypothesis witnesses and compiling confirmations for `## Formalization Notes` |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Problem 1: CSP (`main.tex:249-254`) | `IsClosestString`, `HasClosestString`, `IsHammingClosestString`, `HasHammingClosestString`, `IsLevenshteinClosestString`, `HasLevenshteinClosestString`, `binary_csp_iff_rsp`, `hasHammingClosestString_iff_rsp` | Source: `k` strings of length `≤ n` (equal length `n` for Hamming), threshold `d`, metric `dist`. Lean matches exact binders; binary CSP↔RSP adds `d ≤ n` (totalization guard on `n - d`). | Source: existence of `s` with `dist(s, s_i) ≤ d` for all `i`; binary CSP reduces to RSP with threshold `n - d`. Lean matches 1:1. | Mathlib `hammingDist`, Cslib `EditDistance.editDist`, `WeightedEditCost`, `flipBits`. | Non-degenerate witnesses in `Witnesses.lean` (`witness_hamming_csp_solvable`, `witness_hamming_csp_unsolvable`, `witness_binary_csp_rsp`); `n - d` guarded by `d ≤ n`. | `FAITHFUL` |
| Problem 2: CSSP (`main.tex:264-268`) | `IsClosestSubstring`, `IsHammingClosestSubstring`, `HasHammingClosestSubstring` | Source: `k` strings of length `n`, substring length `L`, threshold `d`. Lean matches exact binders. | Source: existence of length-`L` `s` within distance `d` of some length-`L` contiguous substring of every input string. Lean matches 1:1. | `IsContiguousSubstring` (`<:+:`), `IsFixedLenSubstring` (`substringAt`), Mathlib `hammingDist`. | Non-degenerate witness `witness_cssp_and_generator` (`k = 3, n = 4, L = 3, d = 1`). | `FAITHFUL` |
| Section 3.2: FPT / XP (`main.tex:229-240`) | `InFPT`, `InXP`, `inFPT_subset_inXP` | Source: parameterized language `(A, κ)` on encoded instances. Lean uses `CslibFrontier` `DecidableInTimeO`. | Source: `InFPT` (`f(κ(x)) · poly(|x|)`) and `InXP` (`O(|x|^{g(κ(x))})`), with `FPT ⊆ XP`. Lean proves exact inclusion `inFPT_subset_inXP`. | `Cslib.Complexity.DecidableInTimeO`, `ComputableInO`. | Genuine multi-tape TM complexity classes; zero dummy parameters. | `FAITHFUL` |
| Theorem 1: Grover Search (`thm:grover`, `main.tex:285-289`) | `grover_unknown_count` | Source: search space size `N ≥ 1`, failure probability `η > 0`, unknown number of marked items `0 ≤ t ≤ N`. Lean matches exact binders (`0 < N`, `0 < η`). | Source: detects a marked item with probability `≥ 1 - η` (and `0` false positives when `t = 0`) in `O(√N log(1/η))` queries. Lean constructs explicit BBHT protocol `P` with budget `≤ ⌈4 log(1/η)⌉₊ · (⌊√N⌋ + 4)`. | `Cslib.Quantum.Grover`, `groverRun`, `bbhtStageRun`, `QuantumSearchProtocol`. | Concrete `QuantumSearchProtocol` over unitary `Cslib.Quantum` amplitudes; zero axioms. | `FAITHFUL` |
| Theorem 2: Quantum Min/Max Finding (`main.tex:291-294`) | `quantum_min_finding`, `quantum_max_finding` | Source: array/oracle `f : Fin N → ℝ` (`N ≥ 1`), initial index `y₀`, failure probability `η > 0`. Lean matches exact binders (`hN : 0 < N`, handles arbitrary ties). | Source: finds global minimum/maximum with probability `≥ 1 - η` in `O(√N log(1/η))` queries. Lean proves exact rank-order expected-query bound `≤ 1080 √N` and amplified failure probability `≤ η`. | `bbhtAdaptiveExp`, `durrHoyerExp`, `dhTruncFailProb`, `betterOracle`. | Exact finite-budget Markov inequality; zero totalization gaps. | `FAITHFUL` |
| Theorem 3 / Alg 1: Classical Walk Search (`thm:c_search`, `main.tex:309-340`) | `classical_search_via_random_walk` | Source: reversible ergodic chain `P` with stationary `π`, spectral gap `δ > 0`, marked mass `≥ ε > 0`, failure prob `0 < η ≤ 1`. Lean matches exact binders (`P.IsReversible π`, `∀ x, π x ≠ 0`, `0 < P.absSpectralGap π`, `0 < ε`, `ε ≤ piMass π M`, `0 < η`, `η ≤ 1`). | Source: detects marked element with prob `≥ 1 - η` in `O(S + (1/ε)(C + (1/δ) U) log(1/η))` steps. Lean proves exact mixing-time step count and miss probability `≤ η`. | `Cslib.Probability.MarkovChain`, `IsReversible`, `absSpectralGap`, `piMass`, `classicalSearchMissProb`. | Jointly instantiated on `treeChain 2` (`13` states) in `witness_treeChain_mnrs_joint`. | `FAITHFUL` |
| Theorem 4: MNRS Quantum Walk Search (`thm:q_search`, `main.tex:357-368, 847-868`) | `quantum_search_via_random_walk`, `norm_phaseDetectionRef_sub_refPi` | Source: reversible lazy Markov chain `P` with strictly positive stationary `π`, spectral gap `δ > 0`, marked mass `≥ ε > 0`, error `η > 0`. Lean matches exact binders (`∀ x, 0 < π x`, `P.IsReversible π`, `IsLazy P`, `0 < P.spectralGap π`, `0 < ε`, `0 < η`). | Source: detects marked element with zero false positives and failure probability `≤ η` using `O(S + (1/√ε)(C + (1/√δ) U))` walk/check cost (up to `log(1/ε)` ancillas in phase detection). Lean constructs Szegedy walk + QPE phase-detection reflection and proves exact spectral error and success probability bounds. | `szegedyWalk`, `discMatrix`, `phaseDetectionRef`, `mnrsApproxStep`, `mnrsMarkedProb`, `Cslib.Quantum.QPE`. | Jointly instantiated on `treeChain 2` in `witness_treeChain_mnrs_joint`; `r = O(log(1/ε))` ancillas noted in `## Formalization Notes`. | `FAITHFUL` |
| Theorem 5: Quantum DP (`thm:qdp`, `main.tex:375-378`) | `hyperlattice_quantum_dp`, `qdpBase_bounds` | Source: DAG on `D`-dimensional hyperlattice `{0, ..., m - 1}^D` (`m ≥ 2`), error `η > 0`. Lean matches exact binders (`2 ≤ m`, `0 < η`). | Source: solves source-to-sink reachability in `Õ(T(m)^D)` with `m / e ≤ T(m) < m`. Lean proves `m / e ≤ qdpBase m < m`, bottom/top layer and midpoint size bounds `≤ T^D`, exact midpoint decomposition `hlReach_iff_midpoint_decomp`, and Grover outer search. | `HyperlatticeVertex`, `IsHyperlatticeStep`, `HlReach`, `qdpBase`, `hlBotLayer`, `hlTopLayer`, `hlSmallOffsets`. | Exact real-analysis proof of `m / e ≤ qdpBase m < m` for all `m ≥ 2`. | `FAITHFUL` |
| Proposition 1: Trivial Quantum CSP (`prop:csp_trivial`, `main.tex:129-133, 401-422`) | `prop_csp_trivial`, `wfSuffix_eq_levenshteinDist`, `levenshteinDist_via_wf` | Source: `k ≥ 1` strings over alphabet size `σ ≥ 1`, candidate length `n`, any metric `dist` with cost `D(n)`, error `η > 0`. Lean matches exact binders on `dist : List (Fin σ) → List (Fin σ) → ℝ`. | Source: solves CSP with failure prob `≤ η` in `Õ(σ^{n/2} √k D(n))` (`D(n) = O(n)` Hamming, `O(n²)` Levenshtein). Lean proves nested Dürr–Høyer union bound `≤ η`, exact optimality equivalence, runtime formula, and `O(n²)` Wagner–Fischer exactness. | `IsClosestString`, `cspInnerObj`, `cspOuterObj`, `quantum_min_finding`, `quantum_max_finding`, `wfSuffix`. | Covers Hamming, Levenshtein, and weighted edit metrics uniformly. | `FAITHFUL` |
| Theorem 6 (Sec. 4.1): Fine-Grained Reduction (`thm:reduction`, `main.tex:428-431`) | `thm_reduction_general`, `thm_reduction_binary`, `computableInPolyTime_redValid`, `mem_validQCNFSat_iff_redValid` | Source: `q ≥ 2`, `K ≥ 1`, `0 < ε < 1`, classical `O(2^{(1 - ε) n} poly(k))` binary Hamming CSP solver. Lean uses `DecidableInTimeO` on `ValidBinaryCSPSat`. | Source states `O(2^{(1 - ε / 2) N} poly(M))` (the `q = 2` expression). Lean proves general `O(q^{(1 - ε / 2) N} poly(M))` (`thm_reduction_general`) and exact `q = 2` specialization (`thm_reduction_binary`) via a verified multi-tape TM poly-time constant-weight block reduction. | `ValidQCNF`, `ValidQCNFSat`, `ValidBinaryCSP`, `ValidBinaryCSPSat`, `redValid`, `ComputableInPolyTime`. | Genuine `CslibFrontier` multi-tape TM poly-time proof; concrete witness `witness_validQCNF_reduction` + `note_q3_base2_below_qseth_barrier`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Conjecture 1 & Theorem 7 (Sec. 4.1): Basic QSETH Lower Bound (`main.tex:434-442`) | `BasicQSETH`, `binary_csp_qseth_lower_bound` | Source: assumes Basic `(q, K)`-CNF SAT QSETH (`q ≥ 2, K ≥ 1`), `0 < ε < 1`. Lean passes `hQSETH : BasicQSETH q K` strictly as a `Prop` hypothesis (zero axioms). | Source: no quantum algorithm decides binary Hamming CSP in `O(2^{(1 - ε) n / 2} poly(k))`. Lean proves `¬DecidableInQuantumTimeO` for every polynomial degree `e`. | `BasicQSETH`, `DecidableInQuantumTimeO`, `redValid`, `computableInPolyTime_redValid`. | Uniform quantum circuit model over `Cslib.Quantum.GateCode` and `acceptProb`; zero custom axioms. | `FAITHFUL` |
| Theorem 8 / Alg 2: `TreeSearch` (`thm:treesearch`, `code:treesearch`, `main.tex:450-505`) | `dirtyCols_card_le_of_solvable`, `hasHammingClosestString_iff_restrict_dirty`, `treeSearch`, `treeSearch_sound`, `treeSearch_complete`, `treeSearchCalls_le`, `thm_treesearch` | Source: `k ≥ 1` strings of length `m`, threshold `d ≥ 1`. Lean matches exact binders (`0 < k`, `1 ≤ d`). | Source: unanimous-column preprocessing reduces length to `≤ k d`; `TreeSearch` decides Hamming CSP in at most `(d + 1)^{d + 1}` recursive calls (`O(k d^{d + 1})`). Lean proves exact soundness, completeness, and call bound. | `dirtyCols`, `firstBadIdx`, `diffPositions`, `treeSearch`, `treeSearchCalls`. | Concrete witnesses `witness_hamming_csp_solvable`, `witness_hamming_csp_unsolvable`, `witness_hamming_dirtyCols_bound`. | `FAITHFUL` |
| Lemma 1 (Sec. 4.2) & Appendix B: Perfect-Tree Spectral Gap (`main.tex:542-544, 870-980`) | `TreeNode`, `treeChain`, `treeStationary`, `TreeNode.treeCanonicalPaths`, `treeCongestion_lt_eight_mul`, `treeChain_spectralGap_gt`, `treeStationary_marked_ge` | Source: depth/threshold `d ≥ 1` on perfect `(d + 1)`-ary tree of depth `d`. Lean matches exact binder (`hd : 1 ≤ d`). | Source: stationary mass of any nonempty marked set is `≥ (2 d (d + 1)^d)⁻¹`, congestion `< 8 d`, spectral gap `δ(P) > 2⁻⁹ d⁻²`. Lean proves all three unconditionally. | `TreeNode`, `treeChain`, `treeStationary`, `CanonicalPaths`, `congestion`, `absSpectralGap`. | Clarifies `1 ≤ j_i ≤ d + 1` (`main.tex:513, 877` vs `|V_l| = (d + 1)^l` at `main.tex:523`), witnessed by `note_treeNode_card_gt_d_ary`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Proposition 2: Quantum Walk Hamming CSP (`prop:csp_hamming`, `main.tex:134-137, 506-606`) | `prop_csp_hamming`, `TreeNodeData`, `markedTreeNodes_nonempty_iff`, `tree_walk_cost_algebra` | Source: `k ≥ 1` strings of length `n`, threshold `d ≥ 1`, error `η > 0`. Lean matches exact binders. | Source: solves Hamming CSP with zero false positives and failure prob `≤ η` in `Õ(k n + k² d^{(d + 5) / 2})`. Lean proves preprocessing, marking equivalence, zero false positives, MNRS failure bound `≤ η`, and explicit `≤ 60 k² d^{(d + 5) / 2}` algebraic bound. | `dirtyCols`, `treeChain`, `markedTreeNodes`, `quantum_search_via_random_walk`, `tree_walk_cost_algebra`. | Jointly witnessed on `hammingWitnessStrings` at `d = 2` (`witness_treeChain_mnrs_joint`). | `FAITHFUL` |
| Proposition 3: Quantum DP Levenshtein CSP (`prop:csp_levenshtein`, `main.tex:139-142, 608-615`) | `prop_csp_levenshtein`, `nrEdge`, `nrEdge_isHyperlatticeStep`, `nrReach_iff_solvable` | Source: `k ≥ 1` length-`n` (`n ≥ 1`) strings over alphabet `σ ≥ 1`, threshold `d`, error `η > 0`. Lean holds for arbitrary `σ : ℕ` (`1 ≤ k`, `1 ≤ n`, `0 < η`). | Source: `d ≥ n` solved by `[]`; `d ≤ n` reduces to `2k`-dimensional hyperlattice `{0, ..., n}^{2k}` (`m = n + 1`), solved by QDP in `Õ(σ 2^k T(n)^{2k})` with `(n + 1)/e ≤ T(n) < n + 1`. Lean proves exact 1:1 reachability equivalence and QDP complexity/error bounds. | `nrIdx`, `nrErr`, `nrCoreStep`, `nrEdge`, `HlReach`, `hyperlattice_quantum_dp`. | Concrete solvable witness `witness_levenshtein_csp` (`k = 2, n = 3, d = 1`); `m = n + 1` indexing noted below. | `GENERALIZES` |
| Lemma 2 (Sec. 5): Marx's Generator Lemma (`lem:generator`, `main.tex:629-636`) | `lem_generator`, `card_generatedStrings_le` | Source: solvable Hamming CSSP instance (`k ≥ 1`, `1 ≤ L ≤ n`, `d ≥ 1`). Lean requires only `0 < k`, `L ≤ n`, arbitrary `d : ℕ`. | Source: there exists a solution `sHat` and nonempty generator `G ⊆ T` of size `≤ ⌊log₂ d⌋ + 2` and conflict `≤ d (⌊log₂ d⌋ + 2)` generating `sHat`. Lean proves full halving induction unconditionally. | `IsUnanimousAt`, `IsGenerator`, `conflictPositions`, `generatorConflict`, `allSubstrings`. | Concrete witness `witness_cssp_and_generator` (`k = 3, n = 4, L = 3, d = 1`). | `GENERALIZES` |
| Proposition 4: Quantum Hamming CSSP (`prop:cssp_hamming`, `main.tex:144-149, 638-654`) | `prop_cssp_hamming`, `card_allSubstrings_le`, `card_allSubstrings_le_mul`, `cssp_search_space_iff`, `cssp_hamming_runtime_bound` | Source: `k ≥ 1` length-`n` strings over alphabet `σ ≥ 1`, `1 ≤ L ≤ n`, `d ≥ 1`, error `η > 0`. Lean holds for all `d : ℕ` (`0 < k`, `1 ≤ L ≤ n`, `1 ≤ |α|`, `0 < η`). | Source: nested Grover search over generators and generated strings decides Hamming CSSP in `Õ(σ^{d(log₂ d + 2)/2} (k n)^{log₂(d)/2} k² n³)` with error `≤ η`. Lean proves exact search-space equivalence, nested Grover success/false-positive bounds, and explicit runtime bound. | `candGenSet`, `candGenStr`, `grover_unknown_count`, `lem_generator`, `allSubstrings`. | Fixes `|T| ≤ k(n - L)` typo at `main.tex:642` to exact `k(n - L + 1) ≤ k n`, witnessed by `note_allSubstrings_card_gt_k_mul_n_sub_L`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Appendix A.1: Markov Spectral Theory (Theorems 9–13, `thm:kolmogorov`, `thm:conductance`, `thm:congestion`, `thm:eigenvalue_gap`, `main.tex:766-845`) | `kolmogorov_criterion`, `mixingTime_bounds`, `cheeger_inequality`, `conductance_ge_inv_two_congestion`, `spectralGap_ge_inv_eight_congestion_sq` | Source: finite irreducible/reversible Markov chain `P`, stationary distribution `π > 0`, canonical paths `Γ`. Lean includes `[Nontrivial Ω]` where `conductance`/`mixingTime` are nontrivial and `IsLazy P` on `cheeger_inequality` and `spectralGap_ge_inv_eight_congestion_sq`. | Source: Kolmogorov cycle criterion, mixing time bounds, Cheeger's inequality `Φ² / 2 ≤ δ ≤ 2 Φ`, conductance-congestion `Φ ≥ 1 / (2 ρ)`, and gap-congestion `δ ≥ 1 / (8 ρ²)`. Lean proves all five unconditionally. | `Cslib.Probability.MarkovChain`, `conductance`, `CanonicalPaths`, `congestion`, `spectralGap`, `absSpectralGap`. | Full spectral proof via Hermitian discriminant operator and Rayleigh quotient. | `FAITHFUL` |

## Formalization Notes

During formalization of `arXiv:2510.15529`, three small typographical slips in the compiled TeX
were identified, verified by compiling witnesses in `Papers.arxiv_2510_15529.Witnesses` under
standard Lean axioms, and repaired cleanly with all downstream results proved in full:

1. **Base of `(q, K)`-CNF SAT in Theorem 6 (`thm:reduction`, `main.tex:430`, `arXiv:2510.15529`)**:
   The statement writes the resulting `(q, K)`-CNF SAT runtime as `O(2^{(1 - ε / 2) N} poly(M))`,
   which is the `q = 2` expression. For general `q ≥ 2`, the constant-weight block encoding
   compresses `B` `q`-ary variables (`q^B` assignments) into a binary block of length
   `L ≈ B log₂ q`, yielding base `q`: `O(q^{(1 - ε / 2) N} poly(M))`. Indeed, at `q = 3` and
   `ε = 1 / 2`, `2^{1 - ε / 2} = 2^{3 / 4} < 3^{1 / 2}` (proved in
   `Papers.arxiv_2510_15529.note_q3_base2_below_qseth_barrier`), which would fall strictly below
   the `q^{N / 2}` Basic `(q, K)`-CNF SAT QSETH threshold (`main.tex:435`). We prove both the
   general base-`q` theorem (`thm_reduction_general`) and the literal `q = 2` specialization
   (`thm_reduction_binary`), from which `binary_csp_qseth_lower_bound` follows for all `q ≥ 2`.
2. **Branching degree indexing in the perfect-tree walk (`main.tex:513, 877` vs `main.tex:523`,
   `arXiv:2510.15529`)**: Lines 513 and 877 write the node coordinate range as `1 ≤ j_i ≤ d`,
   whereas `TreeSearch` (`code:treesearch`, `main.tex:485`) branches on `d + 1` differing positions
   and line 523 explicitly states `|V_l| = (d + 1)^l`. At `d = 2`, a `d`-ary tree of depth `d` has
   only `1 + 2 + 4 = 7` nodes versus `1 + 3 + 9 = 13` for the `(d + 1)`-ary tree (proved in
   `Papers.arxiv_2510_15529.note_treeNode_card_gt_d_ary`). Our `TreeNode d` formalizes the
   `(d + 1)`-ary tree (`Fin (d + 1)`), matching `|V_l| = (d + 1)^l`, `code:treesearch`, and all
   stationary-mass and congestion bounds (`treeChain_spectralGap_gt`, `prop_csp_hamming`).
3. **Substring set cardinality bound (`main.tex:642`, `arXiv:2510.15529`)**: Section 5 bounds the
   set `T` of length-`L` substrings of `k` length-`n` strings as `|T| ≤ k(n - L) ≤ k n`. The exact
   number of contiguous length-`L` windows in a length-`n` string is `n - L + 1`, so for `n = L = 3`
   and `k = 2` distinct strings, `k(n - L) = 0 < 2 = |T|` (proved in
   `Papers.arxiv_2510_15529.note_allSubstrings_card_gt_k_mul_n_sub_L`). We prove the sharp bound
   `|T| ≤ k(n - L + 1)` (`card_allSubstrings_le`), from which `|T| ≤ k n`
   (`card_allSubstrings_le_mul`) and all of `prop_cssp_hamming` hold verbatim for `1 ≤ L ≤ n`.

### Implementation Remarks

- **Hyperlattice side length (`prop:csp_levenshtein`, `main.tex:141, 377, 611`)**: In the
  `2k`-dimensional Nicolas–Rivals lattice `{0, ..., n}^{2k}`, each coordinate takes `m = n + 1`
  values (`Fin (n + 1)`), so `hyperlattice_quantum_dp` (`thm:qdp`) yields `T(n) = qdpBase (n + 1)`
  with `(n + 1) / e ≤ T(n) < n + 1` (and for any side length `m ≥ 2`, `qdpBase_bounds` proves
  `m / e ≤ qdpBase m < m`).
- **Phase-detection ancilla registers (`thm:q_search`, `main.tex:363, 598`)**: Realizing the
  approximate reflection `R_A` in MNRS quantum walk search to spectral accuracy `O(1 / m)` uses
  `r = O(log(1 / ε))` phase-estimation ancilla repetitions, which is cleanly absorbed into the
  `Õ` notation of `prop_csp_hamming`.
