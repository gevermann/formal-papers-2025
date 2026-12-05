# Fault-Tolerant Matroid Bases (`arXiv:2506.22010`)

Lean 4 (`v4.36.0`) formalization of **Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle**, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

Every compiled result in `main.tex` (all 12 numbered statements—2 Theorems, 3 Propositions, 2 Observations, 3 Lemmas, 1 Claim, 1 Corollary—together with the tightness proofs for Proposition 3 and the `coNP`-hardness and `XP` oracle-algorithm remarks following Proposition 1) is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero new axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Fault-Tolerant Matroid Bases*
- **Author(s)**: Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, Laure Morelle
- **Copyright**: Copyright © 2025 Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, Laure Morelle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22010 (`arXiv:2506.22010`); arXiv:2506.22010
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Correspondence

All public declarations live under `namespace Papers.arxiv_2506_22010` and are re-exported from `Papers/arxiv_2506_22010.lean`.

| Paper Statement (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2506_22010.*`) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`thm:fpt`, L291–294, L688–694): FPT algorithm for `Fault-Tolerant Basis` parameterized by `k` and rank `r` in `(kr)^{O(kr^4)} · n^{O(1)}` independence-oracle queries | `ftbFPTAlg`, `ftbFPTAlg_spec`, `countQueries_ftbFPTAlg_le`, `countQueries_ftbFPTAlg_asymptotic` | `FPTAlgorithm.lean` |
| **Proposition 1** (`prop:hardtodecide`, L305–308, L462–471): `W[1]`-hardness (complement / `coW[1]`-hardness) of deciding whether a linear matroid has a `k`-fault-tolerant basis parameterized by `k` | `linearMatroidHasFTB_compl_wHard`, `linearMatroidHasFTB_mem_FPT_imp_W1_eq_FPT`, `binaryRankReduction_wHard` | `BinaryRankReduction.lean`, `ParameterizedHardness.lean` |
| **Remark (`coNP`-hardness, L473)** | `linearMatroidHasFTB_coNPHard`, `binaryRankReduction_npHard` | `BinaryRankReduction.lean`, `ParameterizedHardness.lean` |
| **Remark (`XP` oracle algorithm, L474)** | `hasFTBXPAlg`, `hasFTBXPAlg_spec`, `countQueries_hasFTBXPAlg_le` | `ParameterizedHardness.lean` |
| **Observation 1** (`obs:hard-k`, L312–315): `NP`-hardness of `Fault-Tolerant Basis` on graphic matroids for every fixed `k ≥ 1` | `graphicFTB_npHard`, `satToGraphicFTB_mem_iff`, `cycleMatroid_hasFTB_le_iff_exists_isEdgeConnected` | `GraphicBridge.lean`, `GraphicGadget.lean`, `GraphicHardness.lean` |
| **Theorem 2** (`thm:hard-r`, L320–325, L788–819): Rank dichotomy—`NP`-hard on rational linear matroids of rank `r` for every fixed `r ≥ 3`, and `O(n^2)` for `Weighted Fault-Tolerant Basis` when `r ≤ 2` | `ratLinearMatroidFTB_npHard`, `rank_dichotomy`, `gpss_npHard` | `GPSSConstruction.lean`, `GPSSHardness.lean`, `LinearRankHardness.lean` |
| **Proposition 2** (`thm:poly-part`, L330–335, L745–760): `O(n^2)` algorithm for weighted rank-`r` `k`-fault-tolerant subsets in unit-capacity partition matroids | `partitionMinWeightAlg`, `partitionMinWeightAlg_spec`, `partitionMinWeightAlg_time_le` | `PartitionMatroid.lean` |
| **Proposition 3** (`prop:bounds`, L413–432) & Tightness (L434–440): `r + k ≤ |B| ≤ (k + 1)r` for every `k`-fault-tolerant basis `B` of a rank-`r ≥ 1` matroid, with tight constructions | `faultTolerantBasis_card_bounds`, `faultTolerantSpanning_card_lower`, `bounds_lower_tight`, `bounds_upper_tight` | `BasicObservations.lean` |
| **Observation 2** (`obs:minbase`, L445–454): A `(k + r)`-element subset is a `k`-fault-tolerant basis iff it is `r`-uniform | `isFaultTolerantBasis_iff_isUniformSet_of_card_eq` | `BasicObservations.lean` |
| **Lemma 1** (`lem:uniform`, L482–531): Replacement lemma for large `h`-uniform sets (`|X| ≥ (h - 1)((k + 1)r)^{r - 1} + (k + 1)r`) | `exists_faultTolerantBasis_subset_of_isUniformSet` | `UniformReplacement.lean` |
| **Lemma 2** (`lem:important`, L536–539, L674–684): Bounded core-set algorithm outputting `W` of size `≤ r^{r^2} · ((k + 1)r)^{r^3}` | `importantAlg`, `importantAlg_spec`, `countQueries_importantAlg_le` | `ImportantSet.lean` |
| **Claim 1** (`cl:main`, L579–672): Recursive invariant and size bound `|Y| ≤ h^{h^2} · ((k + 1)r)^{r h^2}` for `Important(M, X)` | `importantRec`, `eval_importantRec_spec`, `countQueries_importantRec_le` | `ImportantSet.lean` |
| **Lemma 3** (`lem:partition`, L699–741): Exact uniform-capacity threshold characterization for unit-capacity partition matroids | `partitionMatroid_rankAtLeast_of_cap`, `partitionMatroid_minimal_rankAtLeast_exists_cap` | `PartitionMatroid.lean` |
| **Corollary 1** (`cor:poly-rank`, L764–782): `O(n^2)` independence-oracle algorithm for `Weighted Fault-Tolerant Basis` on matroids of rank `≤ 2` | `rankLeTwoWFTBAlg`, `rankLeTwoWFTBAlg_spec`, `countQueries_rankLeTwoWFTBAlg_le`, `rankLeTwoWFTBAlg_hostTime_le` | `RankTwoMatroid.lean` |

## Module Architecture

- `Papers/arxiv_2506_22010.lean`: Root export module re-exporting all 18 submodules plus non-degenerate joint-hypothesis witnesses.
- `Papers/arxiv_2506_22010/Defs.lean`: Core definitions (`IsFaultTolerantSpanning`, `IsFaultTolerantBasis`, `HasFaultTolerantBasis`, `IsWeightedFaultTolerantBasis`, `IsRankAtLeastFaultTolerant`, `IsMinWeightRankAtLeastFaultTolerant`, `IsUniformSet`) and foundational API.
- `Papers/arxiv_2506_22010/BasicObservations.lean`: Proposition 3 (`prop:bounds`), lower/upper tightness on uniform and scaled standard-basis real linear matroids, and Observation 2 (`obs:minbase`).
- `Papers/arxiv_2506_22010/UniformReplacement.lean`: Lemma 1 (`lem:uniform`).
- `Papers/arxiv_2506_22010/ImportantSet.lean`: Claim 1 (`cl:main`) and Lemma 2 (`lem:important`) in `Cslib`'s independence-oracle query model (`FreeM (IndepQuery α)`).
- `Papers/arxiv_2506_22010/FPTAlgorithm.lean`: Theorem 1 (`thm:fpt`) correctness and explicit / asymptotic query-complexity bounds.
- `Papers/arxiv_2506_22010/Truncation.lean`: Self-contained rank-`s` matroid truncation `truncateMatroid` and rank/deletion lemmas.
- `Papers/arxiv_2506_22010/PartitionMatroid.lean`: Lemma 3 (`lem:partition`) and Proposition 2 (`thm:poly-part`) tracked in `Cslib.Algorithms.Lean.TimeM ℕ`.
- `Papers/arxiv_2506_22010/RankTwoMatroid.lean`: Corollary 1 (`cor:poly-rank`), reducing rank-`≤ 2` weighted fault-tolerant bases to unit-capacity partition matroids via collinearity classes.
- `Papers/arxiv_2506_22010/GraphicBridge.lean`, `GraphicGadget.lean`, `GraphicHardness.lean`: Cycle-matroid / `(k+1)`-edge-connectivity equivalence and a self-contained polynomial-time reduction from `SAT` proving Observation 1 (`obs:hard-k`) for every fixed `k ≥ 1`.
- `Papers/arxiv_2506_22010/GPSSConstruction.lean`, `GPSSHardness.lean`, `LinearRankHardness.lean`: Self-contained `NP`-hardness of rational planar `GPSS` (from `ExactThreeSAT`) and the reduction to rank-`r` rational linear matroids proving Theorem 2 (`thm:hard-r`).
- `Papers/arxiv_2506_22010/LinearTruncation.lean`: Explicit irreducible cyclotomic trinomials `X^{2·3^t} + X^{3^t} + 1` over `𝔽₂`, Moore-matrix linear independence, and deterministic polynomial-time linear matroid truncation over `𝔽_{2^{2·3^t}}`.
- `Papers/arxiv_2506_22010/BinaryRREF.lean`: Deterministic polynomial-time reduced row echelon form over `𝔽₂`, exact binary matroid rank computation, and kernel-basis dual representation with the exact rank-drop identity.
- `Papers/arxiv_2506_22010/BinaryRankReduction.lean`: Self-contained `W[1]`- and `NP`-hardness of binary `Rank h-Reduction` from `Clique` via `BinaryRREF`.
- `Papers/arxiv_2506_22010/ParameterizedHardness.lean`: Reduction from `BinaryRankReduction` to `LinearMatroidHasFTBᶜ` proving Proposition 1 (`prop:hardtodecide`), `coNP`-hardness, and the `XP` oracle decision algorithm.

## Scope and Implementation Notes

- **Self-contained external literature ingredients**: Rather than axiomatizing cited external hardness or representation theorems, all external prerequisites used in the paper's reductions are proved directly under standard Lean axioms: `NP`-hardness of rational planar `GPSS` (Froese et al., 2017), `NP`-hardness of minimum `(k+1)`-edge-connected spanning subgraphs for all `k ≥ 1`, `W[1]`- and `NP`-hardness of binary `Rank h-Reduction` (Fomin et al., 2018), and deterministic polynomial-time linear matroid truncation over explicit binary extension fields `𝔽_{2^{2·3^t}}` (Lokshtanov et al., 2018).
- **Query bound in Lemma 2 (`lem:important`)**: The statement of Lemma 2 (`main.tex:538`) writes `(rk)^{O(r^2)} · n^{O(1)}` time while outputting up to `r^{r^2} · [(k+1)r]^{r^3}` elements, whereas its own proof (`main.tex:676–680`) derives `(rk)^{O(r h^2)} · n^{O(1)}` (giving `(rk)^{O(r^3)} · n^{O(1)}` at `h = r`) and the proof of Theorem 1 (`main.tex:693`) invokes Lemma 2 with time `(rk)^{O(r^3)} · n^{O(1)}`. Our `countQueries_importantAlg_le` formalizes the exact proved bound `(rk)^{O(r^3)} · (n + 1)` used to establish Theorem 1.
- **Complement polarity in Proposition 1 (`prop:hardtodecide`)**: The paper's reduction maps YES-instances of `Rank h-Reduction` (a `W[1]`-hard and `NP`-hard problem) to NO-instances of deciding whether a linear matroid has a `k`-fault-tolerant basis. Accordingly, `linearMatroidHasFTB_compl_wHard` proves `WHard 1 ... LinearMatroidHasFTBᶜ` (`coW[1]`-hardness), `linearMatroidHasFTB_mem_FPT_imp_W1_eq_FPT` derives the `W[1] = FPT` collapse if `LinearMatroidHasFTB ∈ FPT`, and `linearMatroidHasFTB_coNPHard` proves `coNPHard ... LinearMatroidHasFTB`.
- **Upstream libraries reused**: `Mathlib` (`Matroid`, `Matroid.unif`, `Matroid.vectorMatroid`, `SimpleGraph.IsEdgeConnected`, `AdjoinRoot`, `Matrix.rank`), `PaperLib` (`PaperLib.Combinatorics.Matroid.{Rank,BasisExchange,Representable,Graphic}`, `PaperLib.Combinatorics.SimpleGraph.SpanningTree`), `Cslib` (`Cslib.FreeM`, `Cslib.Algorithms.Lean.TimeM`, `Cslib.Logic.PL`, `Cslib.BinaryField`, `Cslib.BitString`), and `CslibFrontier` (`Cslib.Query.IndepQuery`, `matroidGreedySelect`, `Matroid.greedy`, `NPHard`, `coNPHard`, `WHard`, `FPT`, `FPTReducible`, `ComputableInPolyTime`, `CookLevin.SAT_npHard`, `ExactThreeSAT`, `Clique_wHard`, `Clique_npHard`).
