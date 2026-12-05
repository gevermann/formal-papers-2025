# Approximation and Parameterized Algorithms for Covering Disjointness-Compliable Set Families (`arXiv:2512.20180`)

Lean 4 (`v4.36.0`) formalization of Zeev Nutov and Anael Vaknin, *"Approximation and parameterized algorithms for covering disjointness-compliable set families"* (`arXiv:2512.20180`), built on `Mathlib` and `CslibFrontier` under standard Lean axioms with zero `sorry`s and zero megatheorem axioms.

## Scope Summary

- All sound definitions, structural lemmas (Sections 1–2), spider-covering approximation theorems (Section 3, Theorem `t:main`), polynomial-time approximation applications (Section 4: G-P2P Theorem `t:P2P`, Multiroot/Multi-Instance Quota Tree Lemma `l:MQT`, Multiroot Covering/Group Steiner Theorem `t:MGS`), proper-family parameterized algorithms (Section 5, Theorem `t:fpt` Part 1), and Section 6 applications (Corollaries 1–3 and Theorem `t:fpt-ptp` Parts (ii)–(iii)) are formalized unconditionally under standard Lean axioms.
- Two cited literature subroutines used in proofs are formalized from scratch under standard Lean axioms: the `(2, +2)` degree-bounded proper set-family edge-cover iterative rounding theorem (`exists_degreeBounded_proper_cover` in `DegreeBoundedLP.lean` + `DegreeBoundedIR.lean`, discharging `[LZ]` in Algorithm `alg:ptp`) and Nederlof's `O*(2^|K|)` inclusion-exclusion branching-walk Steiner tree algorithm (`nederlofIE_pos_iff` in `NederlofSteiner.lean`, discharging `[Ned]` in Corollary 3).
- The general non-symmetric half of Theorem `t:fpt` (`main.tex:381-382, 1070-1089`) is formally refuted on valid G-P2P instances (`Section5Counterexamples.lean`) and sharply repaired under `IsTerminalSeparable` (`Parameterized.lean`), which suffices for Corollaries 1 and 2; strictly dependent Theorem `t:fpt-ptp` Part (i) (`main.tex:391, 1139, 1146`) is omitted. See `## Refuted Key Results` and `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Approximation and parameterized algorithms for covering disjointness-compliable set families*
- **Author(s)**: Zeev Nutov, Anael Vaknin
- **Copyright**: © 2025 Zeev Nutov and Anael Vaknin
- **Source**: https://arxiv.org/abs/2512.20180 (`arXiv:2512.20180`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4 / Theorem t:fpt Part 2 (main.tex:381-382, main.tex:1070-1089, arXiv:2512.20180)**: Refuted on valid G-P2P instances with `b(V) = 1 > 0` under standard Lean axioms by `Papers.arxiv_2512_20180.section5_nonsymmetric_infeasible_counterexample` (non-vacuity witness `Papers.arxiv_2512_20180.ce1_nonvacuous`, 5-vertex G-P2P instance where the union of the unique optimal restricted halo covers of `{0}` and `{1}` leaves `{0, 1, 2} ∈ ℱ` uncovered) and `Papers.arxiv_2512_20180.section5_nonsymmetric_dp_ratio_counterexample` (non-vacuity witness `Papers.arxiv_2512_20180.ce2_nonvacuous`, 9-vertex 4-terminal G-P2P instance with optimal cost `14` where every feasible Section 5 partition union has cost `35 > 28 = (1 + 1) · 14` even with exact `α = 1` oracles). Under the sharp additional condition `IsTerminalSeparable ℱ`, the Section 5 subset DP is repaired by `Papers.arxiv_2512_20180.theorem_fpt_terminalSeparable`.

Downstream results not formalized (depend on refuted Theorem t:fpt Part 2 / main.tex:1070-1089): Theorem t:fpt-ptp Part (i) (main.tex:391, 1139, 1146).

## Formalization Notes

1. **Non-symmetric Section 5 subset DP (`main.tex:381-382`, `main.tex:1070-1089`, `arXiv:2512.20180`)**:
   The Section 5 argument for general disjointness-compliable families forms a union of per-block restricted covers `H_S ∪ R_S` over a partition `S₁, …, S_q` of the terminal set `T`. Without a separability property on `ℱ`, two individually feasible restricted covers for disjoint blocks can interact when merged: on `ce1Instance` (`Fin 5`, `b(V) = 1`, `T = {0, 1}`), `Papers.arxiv_2512_20180.section5_nonsymmetric_infeasible_counterexample` shows that merging the unique optimal restricted halo covers of `{0}` and `{1}` leaves `{0, 1, 2} ∈ ℱ` uncovered. Moreover, on `ce2Instance` (`Fin 9`, `b(V) = 1`, `|T| = 4`, optimal cover cost `14`), `Papers.arxiv_2512_20180.section5_nonsymmetric_dp_ratio_counterexample` shows that even when the DP filters out infeasible partition unions and uses exact (`α = 1`) Steiner-tree and halo-cover oracles, the minimum-cost feasible partition union of Section 5 block covers has cost `35 > (1 + 1) · 14`. Adding the condition `IsTerminalSeparable ℱ` (`A ∈ ℱ ⇒ ∀ S ⊆ T, A \ (T \ S) ∈ ℱ ∨ A \ S ∈ ℱ`) restores soundness and yields the sharp `(α + 1)`-approximation in `O*(3^τ)` time (`Papers.arxiv_2512_20180.theorem_fpt_terminalSeparable`), preserving Corollaries 1 and 2 unconditionally. Theorem `t:fpt-ptp` Part (i) (`main.tex:391, 1139, 1146`, `b(V) > 0` G-P2P) depends on the refuted non-symmetric case of Theorem `t:fpt` and is omitted.
2. **Parameterization in Theorem `t:fpt-ptp` Part (ii) (`main.tex:390-392`, `main.tex:1148-1150`, `arXiv:2512.20180`)**:
   The theorem statement at `main.tex:390-392` states `O*(3^τ)` where `τ` is the number of negative nodes (`|{v : b(v) < 0}|`), whereas the proof at `main.tex:1148-1150` applies Theorem `t:fpt` Part 1 to the proper family `I.zeroFamily = {A : b(A) ≠ 0}`, whose core count is `τ₀ = |{v : b(v) ≠ 0}|`. The theorem `Papers.arxiv_2512_20180.gp2p_zero_reduces_steinerTree` establishes on standard Lean axioms that for every finite graph `G` and terminal set `K` (`|K| ≥ 2`), the zero-sum G-P2P instance with `b(r) = -(|K| - 1)` at one root `r ∈ K` and `b(v) = +1` on `K \ {r}` has `I.totalCharge = 0`, exactly `1` negative node (`|{v : b(v) < 0}| = 1`), `numCores I.zeroFamily ∅ = |K|`, and feasibility identical to `IsSteinerSpanning G K J`. Thus `numCores I.zeroFamily ∅` is not bounded by any function of `|{v : b(v) < 0}|`, and the exact `O*(3^{τ₀})` result is formalized in `Papers.arxiv_2512_20180.theorem_fpt_gp2p_zero` with `τ₀ = |{v : b(v) ≠ 0}|`.

## Module Structure

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core carriers, families, cores, contractions, spiders, and problem instances |
| `Properties.lean` | Lemma `l:disj`, residual closure, Lemmas `l:forest`, `l:A'`, `l:2`, `l:union` |
| `SpiderDecomp.lean` | Lemma `l:KR`, Lemma `l:de`, minimum-density spider candidate construction |
| `SpiderApprox.lean` | Algorithm `alg:a` (`spiderCoveringAlg`) and Theorem `t:main` |
| `DegreeBoundedLP.lean` | LP compactness, extreme-point rank, and laminar tight-cut basis |
| `DegreeBoundedIR.lean` | Iterative rounding proof of `(2, +2)` degree-bounded proper cover |
| `ApplicationsGP2P.lean` | Vertex-deletion reduction, Lemma `l:P2P`, Lemma `l:GP2P`, Theorem `t:P2P` |
| `ApplicationsSteiner.lean` | Lemma `l:MQT`, Multi-Instance Quota Tree, Lemma `l:MGST`, Theorem `t:MGS` |
| `SteinerDP.lean` | All-subsets terminal-avoiding Dreyfus–Wagner DP and `O*(3^τ)` bounds |
| `NederlofSteiner.lean` | Nederlof's `O*(2^|K|)` branching-walk inclusion-exclusion Steiner tree DP |
| `Section5Counterexamples.lean` | Disproofs `section5_nonsymmetric_*_counterexample` and witnesses |
| `ParameterizedProper.lean` | Lemmas `l:decomp`, `l:J'`, recurrence, Theorem `t:fpt` Part 1 (`properDP`) |
| `Parameterized.lean` | Sharp `IsTerminalSeparable` repair (`tsDP`, `theorem_fpt_terminalSeparable`) |
| `ParameterizedApps.lean` | Corollaries 1–3, Theorem `t:fpt-ptp` Parts (ii)–(iii), Steiner Tree reduction |
| `Witnesses.lean` | Concrete non-degenerate finite-graph joint-hypothesis witnesses |

## Theorem Correspondence

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2512_20180.*`) | Status |
| --- | --- | --- |
| Lemma `l:disj` (`292-298`) | `disj_inter_or_diff`, `core_subset_or_disjoint`, `cores_pairwise_disjoint`, `core_eq_singleton` | Proved |
| Lemma `l:forest` (`417-425`) | `minimal_cover_isAcyclic` | Proved |
| Lemma `l:A'` (`439-454`) | `sdiff_mem_of_disjoint_terminals`, `union_mem_of_proper_disjoint_terminals` | Proved |
| Lemma `l:2` (`456-495`) | `component_isTree`, `component_exists_terminal`, `component_unique_terminal_restricted_cover`, `component_leaf_is_terminal`, `component_two_terminals_of_proper` | Proved |
| Lemma `l:KR` (`512-534`) | `klein_ravi_spider_decomposition` | Proved |
| Lemma `l:de` (`540-560`) | `coreReduction_ge_one_of_covers_halo`, `coreReduction_ge_of_connected_terminals`, `half_le_coreReduction_of_connected_terminals` | Proved |
| Theorem `t:main` (`319-323`, `631-665`) | `spiderCoveringAlg_approx` | Proved |
| Lemma `l:union` & Remark (`676-686`) | `union_isDisjointnessCompliable`, `iUnion_isDisjointnessCompliable`, `monotone_isDisjointnessCompliable`, `monotone_inter_isDisjointnessCompliable` | Proved |
| Lemma `l:P2P` (`709-727`) | `gp2p_isDisjointnessCompliable`, `gp2p_restricted_iff_quotaTree`, `lemma_P2P_approx` | Proved |
| Algorithm `alg:ptp` / Lemma `l:GP2P` (`736-780`) | `exists_degreeBounded_proper_cover`, `lemma_GP2P_approx` | Proved |
| Theorem `t:P2P` (`334-339`, `782`) | `theorem_P2P_approx` | Proved |
| Lemma `l:MQT` (`797-817`) | `mqt_isDisjointnessCompliable`, `mqt_restricted_iff_quotaTree`, `lemma_MQT_approx` | Proved |
| Multi-Instance Quota Tree (`819-846`) | `miqt_isDisjointnessCompliable`, `miqt_approx_of_single_core` | Proved |
| Lemma `l:MGST` / Theorem `t:MGS` (`354-359`, `866-947`) | `mcs_props`, `mcs_halo_oracle`, `theorem_MGS_approx`, `theorem_MGST_group_approx` | Proved |
| Lemma `l:decomp` (`989-998`) | `proper_decomp_of_notMem` | Proved |
| Lemma `l:J'` (`1012-1044`) | `proper_component_decomp` | Proved |
| Unnamed Lemma (`1054-1068`) | `proper_opt_recurrence` | Proved |
| Theorem `t:fpt` Part 1 (`378-380`, `950-1068`) | `theorem_fpt_proper`, `properDP_ops_bound` | Proved |
| Theorem `t:fpt` Part 2 (`381-382`, `1070-1089`) | `section5_nonsymmetric_infeasible_counterexample`, `section5_nonsymmetric_dp_ratio_counterexample`; sharp repair `theorem_fpt_terminalSeparable`, `tsDP_ops_bound` | Refuted / Repaired |
| Corollary 1 (`1098-1100`) | `corollary_mqt_fpt`, `corollary_mqt_fpt_four` | Proved |
| Corollary 2 (`1102-1106`) | `corollary_mcs_fpt` | Proved |
| Corollary 3 (`1119-1130`) | `steinerForest_isProper`, `steinerForest_two_mul_card_le`, `corollary_steinerForest_fpt`, `sf_ops_bound` | Proved |
| Theorem `t:fpt-ptp` Part (i) (`391`, `1139`, `1146`) | Omitted (depends on refuted Theorem `t:fpt` Part 2) | Omitted |
| Theorem `t:fpt-ptp` Part (ii) (`392`, `1141`, `1148-1150`) | `gp2p_isFeasible_iff_zeroFamily`, `theorem_fpt_gp2p_zero`, `gp2p_zero_reduces_steinerTree` | Proved (`τ₀ = \|{v : b(v) ≠ 0}\|`) |
| Theorem `t:fpt-ptp` Part (iii) (`392`, `1143`, `1152-1165`) | `gp2p_red_blue_feasible_iff`, `theorem_fpt_gp2p_red_blue`, `rbDP_ops_bound` | Proved |

## Upstream Declarations Used

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic` (used in `SpiderDecomp.lean` for acyclic/forest leaf-existence and tree structure).
- `Mathlib` (`SimpleGraph`, `Finset`, `Sym2`, `LinearAlgebra`, `Topology`, `Analysis.SpecialFunctions.Log`, `Data.Fintype.Quotient`).
