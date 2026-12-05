# Punch Out Model Synthesis: A Stochastic Algorithm for Constraint Based Tiling Generation

Lean 4 (`v4.36.0`) formalization of Zzyv Zzyzek, *Punch Out Model Synthesis: A Stochastic Algorithm for Constraint Based Tiling Generation* (`arXiv:2501.14786v1`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Punch Out Model Synthesis: A Stochastic Algorithm for Constraint Based Tiling Generation*
- **Author(s)**: Zzyv Zzyzek
- **Copyright**: © 2025 Zzyv Zzyzek (source TeX specifies copyright year 2024; `arXiv:2501.14786v1` posted January 2025)
- **Source**: https://arxiv.org/abs/2501.14786v1 (`arXiv:2501.14786v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algorithms, comparative algorithmic properties (Table 1), correlation-length theorems and separating models, conservation invariants, super-tile extraction soundness, Wang-tiling and binary-CSP equivalences, and NP-completeness of finite-grid Constraint Based Tiling Generation (CBTG) from `main.tex` (`arXiv:2501.14786v1`, Sections 1.2, 2, 3.1, 3.2, 4.1, 4.3, 4.4, and Appendix A).

Under Algorithm 1's collar-pinning rule (`main.tex:490, 523-537`), interior faces of each chosen sub-block (`Block.pinnedCells`) are pinned to the surrounding grid and only unpinned free cells (`Block.freeCells`) are written back. Accordingly, the POMS ergodicity theorems (`poms_ergodic`, `poms_pmf_ergodic`) explicitly state the exact covering condition `3 ≤ M_a ∨ M_a = N_a` along each axis `a ∈ {x, y, z}` (`exists_block_freeCell_covering`), ensuring every parent-grid cell belongs to `Block.freeCells` of some legal sub-block of dimensions `M`.

Empirical experiments, runtime measurements, rendered tiling images, and heuristic parameter tuning across the benchmark tile sets in Section 4 (e.g., tile-weighting distributions and visual comparisons) are empirical evaluations rather than mathematical theorems and are out of scope.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2501_14786.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2501_14786/Defs.lean` | 3D grid lattices, tile constraints, boundary conditions (`free`, `hard`, `wrap`), arc consistency, valid CBTG realizations, sub-grid blocks with interior-boundary collar pinning, and partial grid states |
| `Papers/arxiv_2501_14786/Propagation.lean` | Greatest-fixpoint arc-consistency propagation (`propagate`), AC3/AC4 asynchronous confluence, Wave Function Collapse (`WfcStep`), Merrell's infallible model property (`IsInfallible`), and Appendix A Algorithm 3 Backtracking Model Synthesis (`BmsStep`) with softening safety and contradiction resilience |
| `Papers/arxiv_2501_14786/POMS.lean` | Section 3.1 Algorithm 1 Punch Out Model Synthesis (`PomsStep`, `PomsStepOfDims`), Markov chain transition kernel (`pomsStepPMF`, `pomsIterPMF`), soundness, ergodicity, Table 1 comparison against Modifying in Blocks Model Synthesis (`MmsStepOfDims`), infallibility witness, and grid-independent block workspace scaling |
| `Papers/arxiv_2501_14786/TACCL.lean` | Section 3.2 Algorithm 2 Tile Arc Consistent Correlation Length (`tacclBlock`), semantic correlation length (`corrLengthBlock`), forward bound under initial global consistency with sharpness witness, and the 8-tile XOR-conservation model proving bounded TACCL does not imply bounded correlation length or global consistency |
| `Papers/arxiv_2501_14786/SuperTiles.lean` | *Forest Micro* equal-river-count conservation theorem (`river_top_eq_bottom_count`) and Section 4.1 automatic super-tile constraint extraction (`exemplar_wrap_isValidRealization`, `exemplar_hard_isValidRealization`) |
| `Papers/arxiv_2501_14786/Complexity.lean` | Exact bridges to Wang tilings (`Cslib.WangTile`) and binary CSP (`Cslib.Logic.PL.CSP.KCSP 2`), plus `NP`-completeness of finite 2D hard-boundary CBTG (`cbtg_npComplete`) via Cook–Levin |

## Source-to-Lean Mapping

| Paper Item (`main.tex`, `arXiv:2501.14786v1`) | Lean Declaration(s) (`Papers.arxiv_2501_14786.*`) |
| :--- | :--- |
| §1.2 Grid, tile set, neighbor constraints, boundary conditions (`main.tex:116-140`) | `Dir`, `GridDims`, `Cell`, `TileConstraint`, `BoundaryCond`, `DomainState`, `IsArcConsistent`, `IsValidRealization`, `CBTGSolvable` |
| §1.2 Equivalence with binary CSP (`main.tex:131-137`) | `CBTGRel`, `cbtgCSPSem`, `cbtgToCSP`, `cbtgSolvable_iff_csp_satisfiable`, `cbtgSolvable_iff_mem_KCSP` |
| §1.2, §2.1 NP-completeness of finite-grid CBTG (`main.tex:137-138`) | `CBTGInstance`, `encCBTGInstance`, `CBTGLang`, `cbtgLang_mem_NP`, `polyTimeReducible_SAT_CBTG`, `cbtg_npHard`, `cbtg_npComplete` |
| §2.1 Wang tile equivalence & compactness (`main.tex:166-170`) | `wangTileConstraint`, `wangRectangle_iff_cbtgSolvable`, `wangTilesPlane_iff_cbtgSolvable` |
| §2.2, Table 1 AC3/AC4 constraint propagation & confluence (`main.tex:190-210`) | `propagate`, `propagate_isGreatest_arcConsistent`, `propagate_sound`, `AsyncRemoveStep`, `asyncRemove_confluent` |
| §2.2, Table 1 WFC soundness, ergodicity, infallibility & lack of contradiction resilience (`main.tex:312-316, 359-405`) | `WfcStep`, `wfc_soundness`, `wfc_ergodic`, `IsInfallible`, `infallible_wfc_reaches_resolved`, `eqTile_isInfallible`, `wfc_not_contradiction_resilient` |
| Appendix A Algorithm 3 BMS softening safety, soundness, ergodicity & contradiction resilience (`main.tex:1232-1290`) | `BmsState`, `softenRevert`, `bms_soften_noncontradictory`, `BmsStep`, `bms_soundness`, `bms_ergodic_from_initial`, `bms_contradiction_resilient`, `bms_recovers_on_nonCommuting_witness` |
| §3.1 Algorithm 1 POMS collar pinning, soundness, deterministic & Markov ergodicity (`main.tex:486-599`) | `Block`, `Block.pinnedCells`, `Block.freeCells`, `exists_block_freeCell_covering`, `PomsStep`, `PomsStepOfDims`, `pomsStep_preserves_locallyConsistent`, `poms_soundness`, `poms_ergodic`, `pomsStepPMF`, `pomsIterPMF`, `poms_pmf_ergodic` |
| §2.2, §3.1, Table 1 MMS block-step consistency vs. POMS ergodicity & workspace scaling (`main.tex:99, 235-269, 360-371, 596-599`) | `MmsStepOfDims`, `mms_blockStepConsistent`, `mms_not_ergodic_vs_poms_ergodic`, `poms_not_blockStepConsistent`, `blockWorkspaceBits`, `blockWorkspaceBits_indep_of_grid` |
| §3.2 Algorithm 2 TACCL & forward correlation-length bound (`main.tex:645-675`) | `tacclBlock`, `HasBoundedTACCL`, `HasUnboundedTACCL`, `corrLengthBlock`, `HasUnboundedCorrLength`, `IsInitiallyGloballyConsistent`, `tacclBlock_le_corrLengthBlock_of_globallyConsistent`, `unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent`, `eqTile_globallyConsistent_unboundedTACCL` |
| §3.2, §4.4 Converse separation: bounded TACCL with unbounded correlation & AC-invisible contradiction (`main.tex:675-678, 996-1005`) | `XorTile`, `xorTileConstraint`, `xor_tacclBlock_le_three`, `xor_hasBoundedTACCL`, `xor_boundary_parity_zero`, `xorClosedBoundaryState_isArcConsistent`, `xor_arcConsistent_yet_unsatisfiable`, `xor_unbounded_boundary_correlation` |
| §2.2, §4.3 *Forest Micro* river-count conservation (`main.tex:282-285, 962-965`) | `RiverTile`, `riverTileConstraint`, `river_top_eq_bottom_count`, `river_conservation_witness` |
| §4.1 Automatic super-tile constraint creation (`main.tex:713-742`) | `SuperTile`, `superTileConstraint`, `extractWrapSuperTile`, `extractHardSuperTile`, `exemplar_wrap_isValidRealization`, `exemplar_hard_isValidRealization` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFinset` and `Cslib.Probability.PMF.mem_support_uniformOfFinset_iff` (uniform block and erosion schedulers in `POMS.lean`).
- **`CslibFrontier`**:
  - `Cslib.WangTile`, `Cslib.WangTile.Rectangle`, `Cslib.WangTile.TilesPlane`, and `Cslib.WangTile.tilesPlane_iff_squares` (Wang tiling bridge and compactness in `Complexity.lean`).
  - `Cslib.Logic.PL.Constraint`, `Cslib.Logic.PL.CSP`, `Cslib.Logic.PL.CSP.eval`, `Cslib.Logic.PL.CSP.Satisfiable`, and `Cslib.Logic.PL.CSP.KCSP` (binary CSP equivalence in `Complexity.lean`).
  - `Cslib.Complexity.SAT`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.mem_NP_of_check`, `Cslib.Complexity.CookLevin.SAT_npHard`, and `Turing.MultiTapeTM.ComputableInPolyTime` (NP-completeness proof in `Complexity.lean`).

## Formalization Notes

- **Initial global consistency for unbounded TACCL → unbounded correlation length (`main.tex:675`, `arXiv:2501.14786v1`)**: The source paper states in Section 3.2 (`main.tex:675`) that a tile set with an unbounded TACCL necessarily has an unbounded correlation length. When local arc consistency on the unconstrained test block retains tiles that do not extend to any global realization, fixing the center cell to a realizable tile can trigger arc-consistency eliminations across the entire block even though the set of globally realizable tiles at every cell is already singleton. In our formalization, `Papers.arxiv_2501_14786.nonCommuting_unboundedTACCL_uniqueRealization` exhibits a solvable 4-tile system (`nonCommutingTileConstraint`) whose TACCL satisfies `k ≤ tacclBlock` on every `k × k` grid (`k ≥ 2`), yet every `k × k` grid has the unique valid realization `const 0` (note that `corrLengthBlock` quantifies over all `t : Tile`, whereas `nonCommuting_unboundedTACCL_uniqueRealization` specifically establishes empty semantic influence on the unique globally realizable tile `0`). Adding the sharp hypothesis `IsInitiallyGloballyConsistent` (every tile surviving initial arc consistency extends to a global realization on the block) restores the exact inequality `tacclBlock ≤ corrLengthBlock` (`tacclBlock_le_corrLengthBlock_of_globallyConsistent`) and the unboundedness implication (`unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent`), witnessed non-vacuously by `eqTile_globallyConsistent_unboundedTACCL`.
