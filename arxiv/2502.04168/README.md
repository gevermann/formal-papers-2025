# Cyclic Quantum Causal Modelling with a Graph Separation Theorem

Lean 4 (`v4.36.0`, `module` system) formalization of *Cyclic quantum causal modelling with a
graph separation theorem* (`arXiv:2502.04168v1`, `gencyclic.tex`).

## Formalization Notes

This note documents a statement discrepancy found while formalizing Carla Ferradini, Victor Gitton,
and V. Vilasini, *Cyclic quantum causal modelling with a graph separation theorem* (`arXiv:2502.04168v1`,
compiled source `gencyclic.tex`).

### Lemma 34 (Equivalence of classical and quantum $p$-separation, Appendix B.3)

#### What the paper states

In Appendix B.3 (`gencyclic.tex:2611–2618`), Lemma 34 states that for any directed graph
$G = (V, E)$ and any three disjoint vertex subsets $V_1, V_2, V_3 \subseteq V$ with
$V_1, V_2 \neq \emptyset$,
$$
  (V_1 \perp^{p,c} V_2 \mid V_3)_G \iff (V_1 \perp^p V_2 \mid V_3)_G,
$$
where $\perp^{p,c}$ (classical $p$-separation, Appendix B.3) uses vertex-split teleportation graphs
$G^{\mathrm{sn}} \in \mathcal{F}^{\mathrm{cl}}_G$ (`classicalTeleDigraph`) and $\perp^p$
(quantum $p$-separation, §5.3) uses edge-split teleportation graphs
$G_{\mathrm{tp}} \in \mathcal{F}_G$ (`teleDigraph`).

#### Discrepancy and proof mechanism

- The forward direction $(V_1 \perp^{p,c} V_2 \mid V_3)_G \implies (V_1 \perp^p V_2 \mid V_3)_G$ holds
  unconditionally and is formalized as `Papers.arxiv_2502_04168.isPSeparated_of_isClassicalPSeparated`
  in `Papers/arxiv_2502_04168/ClassicalPSeparation.lean`.
- The converse fails when $V_3 \neq \emptyset$. Splitting a vertex $v \in V_{\mathrm{split}}$ in
  `classicalTeleDigraph` replaces all outgoing arcs $v \to w$ by arcs $R_v \to w$ emanating from a
  single shared pre-selection vertex $R_v \notin V_3 \cup \mathcal{P}^{\mathrm{c}}$ together with
  $v \to P_v \leftarrow R_v$ (Appendix B.3, `gencyclic.tex:2465–2518` and `2625–2663`). When
  $v \in V_3$, this vertex-level merging eliminates the blocking action of $v$: paths in
  $G'_{\mathrm{tp}}$ of the form
  $A \leftarrow Q_{e_1} \to P_{e_1} \leftarrow v \to P_{e_2} \leftarrow Q_{e_2} \to B$ (which are
  blocked at $v \in V_3$) collapse in $G^{\mathrm{sn}}$ into the direct unblocked fork
  $A \leftarrow R_v \to B$, so the proof step claiming that $d$-separation in $G'_{\mathrm{tp}}$
  implies $d$-separation in $G^{\mathrm{sn}}$ (`gencyclic.tex:2677` and `gencyclic.tex:2731`)
  does not hold in general.

#### Counterexample (under standard Lean axioms)

In `Papers/arxiv_2502_04168/ClassicalPSeparation.lean`, `fourVertSplitDigraph` on `Fin 4` is the
loopless digraph (`isLoopless_fourVertSplitDigraph`) with bidirected 2-cycle $0 \leftrightarrow 1$ and
arcs $\{0, 1\} \to \{2, 3\}$, taking $V_1 = \{2\}$, $V_2 = \{3\}$, and $V_3 = \{0, 1\}$:
- Splitting the single arc $(0, 1)$ leaves $0$ and $1$ blocking all paths between $2$ and $3$, so
  `IsPSeparated fourVertSplitDigraph {2} {3} {0, 1}` holds (`isPSeparated_fourVertSplitDigraph`).
- Breaking the cycle $0 \leftrightarrow 1$ by vertex splitting forces $0 \in V_{\mathrm{split}}$ or
  $1 \in V_{\mathrm{split}}$, which creates the unblocked fork $2 \leftarrow R_v \to 3$ in
  `classicalTeleDigraph fourVertSplitDigraph V_split`, so
  `¬ IsClassicalPSeparated fourVertSplitDigraph {2} {3} {0, 1}`
  (`not_isClassicalPSeparated_fourVertSplitDigraph`).

The combined existential witness is proved in
`Papers.arxiv_2502_04168.not_isClassicalPSeparated_of_isPSeparated_fourVertex`.

#### Adjusted formulation and downstream impact

`Papers/arxiv_2502_04168/ClassicalPSeparation.lean` proves two exact repairs:
1. `isClassicalPSeparated_of_isPSeparated_disjoint`: if $(V_1 \perp^p V_2 \mid V_3)_D$ is witnessed
   by a valid split edge set `E_split` whose split-edge tails `{u | ∃ e ∈ E_split, e.1.1 = u}` are
   disjoint from $V_3$, then $(V_1 \perp^{p,c} V_2 \mid V_3)_D$ holds.
2. `isClassicalPSeparated_empty_iff_isPSeparated_empty`: when $V_3 = \emptyset$, the equivalence
   $(V_1 \perp^{p,c} V_2 \mid \emptyset)_D \iff (V_1 \perp^p V_2 \mid \emptyset)_D$ holds
   unconditionally.

In `arXiv:2502.04168v1` (`gencyclic.tex:3360–3362`), the completeness proof of the $p$-separation
theorem (§5.3) invokes Lemma 34 together with a separate classical functional-model completeness
theorem cited as `[Sister_paper]` Theorem 20. Because Lemma 34's converse fails for
$V_3 \neq \emptyset$, `Papers/arxiv_2502_04168/PSepCompleteness.lean` proves completeness of the
$p$-separation theorem (`exists_causalModel_not_configCondIndep_of_not_isPSeparated` and
`pSeparationTheorem`) directly by constructing a functional causal model on `D` from a $p$-connected
simple path in `teleDigraph D (cycleArcs D)`, completely under standard Lean axioms and without
relying on Lemma 34's converse.

## Source & Attribution

- **Title**: *Cyclic quantum causal modelling with a graph separation theorem*
- **Author(s)**: Carla Ferradini, Victor Gitton, V. Vilasini
- **Copyright**: Copyright © 2025 Carla Ferradini, Victor Gitton, V. Vilasini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04168 (`arXiv:2502.04168v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All declarations are packaged inside `namespace Papers.arxiv_2502_04168` across 19 leaf modules
exported by `Papers/arxiv_2502_04168.lean`, proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem`
axioms.

- **Covered source scope**: every formalizable compiled definition, lemma, proposition, theorem,
  corollary, figure construction (the frameworks overview figure, the process-matrix mapping figure,
  and TikZ path/graph motifs), and causal-model example in `gencyclic.tex`
  (Sections 2–7 and Appendices A–B).
- **Statement discrepancy & direct completeness proof**: Lemma 34 (Appendix B.3,
  `gencyclic.tex:2611–2618`) is valid in the forward direction
  `isPSeparated_of_isClassicalPSeparated` and unconditionally when $V_3 = \emptyset$, but its
  converse fails when $V_3 \neq \emptyset$ (see [Formalization Notes](#formalization-notes) and
  `not_isClassicalPSeparated_of_isPSeparated_fourVertex` /
  `isClassicalPSeparated_of_isPSeparated_disjoint` in `ClassicalPSeparation.lean`). Accordingly,
  completeness of the $p$-separation theorem (§5.3, `pSeparationTheorem` in `PSepCompleteness.lean`)
  is proved directly under standard Lean axioms without invoking Lemma 34's converse or the external
  functional-model theorem cited as `[Sister_paper]` Theorem 20.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_04168.lean` | Root export module importing all 19 leaf modules |
| `Papers/arxiv_2502_04168/Defs.lean` | Causal graphs (Def. 1), causal models (Def. 2), edge spaces, decoherence, Lemma 37 |
| `Papers/arxiv_2502_04168/AcyclicProb.lean` | Acyclic DAG composition and Born probability distribution (Def. 3) |
| `Papers/arxiv_2502_04168/AcyclicExamples.lean` | §3.2 prepare-and-measure and Bell scenarios |
| `Papers/arxiv_2502_04168/Teleportation.lean` | Post-selected teleportation protocols (Defs. 4–5), Bell protocol, Lemma 19 |
| `Papers/arxiv_2502_04168/SelfTesting.lean` | Appendix A Lemma 20 (self-testing) and Lemma 21 (`1/d_A^2`) |
| `Papers/arxiv_2502_04168/SelfCycle.lean` | Self-cycle contraction and Lemma 22 implementation invariance |
| `Papers/arxiv_2502_04168/TeleGraph.lean` | Teleportation graph family $\mathcal{F}_G$ (Def. 6), §4.2 acyclicity lemma, maximal graph |
| `Papers/arxiv_2502_04168/CyclicProb.lean` | General cyclic probability rule (§4.3), Corollaries 11 & 12, probabilistic Markovianity (§6) |
| `Papers/arxiv_2502_04168/DSeparation.lean` | §5.1 motifs, $d$-separation, Theorem 16 Soundness |
| `Papers/arxiv_2502_04168/DSepCompleteness.lean` | §5.1 Theorem 16 Completeness and Bell non-signalling |
| `Papers/arxiv_2502_04168/CyclicExamplesMarkov.lean` | §4.4 self-cycle & two-cycle examples and §6 Corollary 18 (TFAE) |
| `Papers/arxiv_2502_04168/PSepDefs.lean` | Quantum $p$-separation (§5.3) and classical $p$-separation (Appendix B.3) |
| `Papers/arxiv_2502_04168/ClassicalPSeparation.lean` | §5.4 acyclic/max-tele examples & Lemma 34 (forward, counterexample, repairs) |
| `Papers/arxiv_2502_04168/FunctionalModels.lean` | Appendix B.2/B.4 `FunctionalCausalModel`, Lemma 31, latent-variable remark, Lemmas 35–36 |
| `Papers/arxiv_2502_04168/QuantumFrameworks.lean` | Appendix B.1 Choi variants, `IsValidProcessMatrix`, `BLOQCM`, `BLOQCMTensor` |
| `Papers/arxiv_2502_04168/QuantumFrameworksMapping.lean` | Faithful mapping of `BLOQCMTensor` and Costa–Shrapnel acyclic case |
| `Papers/arxiv_2502_04168/ProcessMatrixMapping.lean` | Generic `(2N + 1)`-vertex process-matrix mapping and `Fin 2` unfaithfulness |
| `Papers/arxiv_2502_04168/PSeparation.lean` | §5.2 XOR 2-cycle failure of $d$-separation, §5.4 cyclic examples, $p$-separation theorem (§5.3) Soundness |
| `Papers/arxiv_2502_04168/PSepCompleteness.lean` | Direct $p$-separation theorem (§5.3) Completeness, `pSeparationTheorem`, XOR-cycle non-vacuity |

## Paper-to-Lean Correspondence

| Paper result / section (`gencyclic.tex`) | Lean module | Key declaration(s) |
|:--- |:--- |:--- |
| Def. 1 (Causal graph) | `Defs.lean` | `CausalGraph` |
| Def. 2 (Causal model on causal graph) | `Defs.lean` | `EdgeConfig`, `EdgeOp`, `decohereChannel`, `trace_mul_decohereChannel`, `CausalModel` |
| Def. 3 (Probabilities of acyclic causal graphs) | `AcyclicProb.lean` | `dagCompose`, `acyclicProb`, `isProbDist_acyclicProb` |
| §3.2 (Examples of acyclic causal graphs) | `AcyclicExamples.lean` | `pmQuantumGraph`, `pmClassicalGraph`, `bellQuantumGraph`, `bellClassicalGraph` |
| Def. 4 (Quantum post-selected teleportation protocol) | `Teleportation.lean` | `PostSelectedTeleportation` |
| Def. 5 (Bell post-selected teleportation protocol) | `Teleportation.lean` | `bellTeleportation`, `bellTeleportationOfUnitary` |
| Lemma 19 (Teleportation probability independent of input) | `Teleportation.lean` | `teleportProb_eq_of_forall_isDensityMatrix` |
| Lemma 20 (Self-testing of post-selected teleportation) | `SelfTesting.lean` | `isPostSelectedTeleportation_iff_selfTest` |
| Lemma 21 (Maximal teleportation probability $1/d_A^2$) | `SelfTesting.lean` | `PostSelectedTeleportation.prob_le_inv_card_sq`, `isGreatest_teleportationProb` |
| Def. 6 (Family of acyclic causal graphs $\mathcal{F}_G$) | `TeleGraph.lean` | `IsValidSplitSet`, `TeleVertex`, `teleDigraph`, `teleCausalGraph` |
| §4.2 (Acyclicity of teleportation graphs) | `TeleGraph.lean` | `teleDigraph_isAcyclic`, `exists_tele_linearOrder` |
| §4.2 (Causal model on $\mathcal{F}_G$) | `TeleGraph.lean` | `TeleProtocolChoice`, `CausalModel.toTeleportationCausalModel` |
| §4.2 (Maximal teleportation graph) | `TeleGraph.lean` | `maxTeleDigraph`, `maxTeleCausalGraph` |
| §4.2 (Success probability of a causal model) | `TeleGraph.lean` | `successProb`, `condTeleportProb` |
| §4.3 (Invariance of conditioned acyclic probabilities) | `CyclicProb.lean` | `condTeleportProb_eq_condTeleportProb`, `successProb_pos_iff_successProb_pos` |
| §4.3 (Self-cycle contraction) | `SelfCycle.lean` | `selfCycle`, `selfCycleEquiv`, `partialSelfCycle` |
| Lemma 22 (Self-cycle independence of teleportation implementation) | `SelfCycle.lean` | `PostSelectedTeleportation.teleportContractOpen_eq` |
| §4.3 (Cyclic probability rule) | `CyclicProb.lean` | `IsConsistent`, `cyclicProb`, `isProbDist_cyclicProb` |
| §4.3 (Probabilities as self-cycles) | `CyclicProb.lean` | `jointSuccessProb_eq_prod_prob_mul_cycleWeight`, `cyclicProb_eq_selfCycle_openDagCPMap_div` |
| Corollary 11 (Self-cycle independence of teleportation graph) | `CyclicProb.lean` | `selfCycle_openDagCPMap_eq_openDagCPMap` |
| Corollary 12 (Probabilities independent of teleportation implementation) | `CyclicProb.lean` | `cyclicProb_eq_condTeleportProb`, `cyclicProb_eq_acyclicProb` |
| §4.4 (Examples of cyclic causal graphs) | `CyclicExamplesMarkov.lean` | `selfCycleCausalGraph`, `twoCycleCausalGraph`, `not_configCondIndep_X_Y_twoCycleCorrModel` |
| §5.1 (Path motifs and $d$-separation) | `DSeparation.lean` | `chainDigraph`, `forkDigraph`, `colliderDigraph3`, `colliderDescDigraph`, `isDSeparated_iff_dSeparated` |
| Theorem 16 ($d$-separation theorem) | `DSeparation.lean`, `DSepCompleteness.lean` | `acyclicProb_configCondIndep_of_isDSeparated`, `exists_causalModel_not_configCondIndep_of_not_isDSeparated`, `bellQuantumGraph_nonSignalling_A` |
| §5.2 (Failure of $d$-separation in cyclic graphs) | `PSeparation.lean` | `xorCycleDigraph`, `isDSeparated_xorCycleDigraph`, `not_configCondIndep_xorCycleCausalModel` |
| §5.3 ($p$-separation definition) | `PSepDefs.lean` | `IsPSeparated` |
| §5.3 ($p$-separation theorem) | `PSeparation.lean`, `PSepCompleteness.lean` | `cyclicProb_configCondIndep_of_isPSeparated`, `exists_causalModel_not_configCondIndep_of_not_isPSeparated`, `pSeparationTheorem`, `pSeparationTheorem_xorCycle_nonvacuous` |
| §5.4 (Examples of $p$-separation) | `ClassicalPSeparation.lean`, `PSeparation.lean` | `isPSeparated_iff_isDSeparated_of_isAcyclic`, `maxTeleDigraph` motif lemmas, `isPSeparated_xorCycleDigraph_zero_one`, `isPSeparated_twoCycleColliderDigraph` |
| §6 (Probabilistic Markovianity & Corollary 18) | `CyclicProb.lean`, `CyclicExamplesMarkov.lean` | `IsProbabilisticallyMarkov`, `isProbabilisticallyMarkov_tfae`, `exists_consistent_not_isProbabilisticallyMarkov_selfCycle` |
| App. B.1 (Choi variants, process matrices, BLO-QCMs) | `QuantumFrameworks.lean` | `choiOp1`, `choiOp2`, `bloProb`, `IsValidProcessMatrix`, `BLOQCM`, `IsFaithfulMapping`, `BLOQCMTensor` |
| App. B.1 (`BLOQCMTensor` mapping & frameworks overview) | `QuantumFrameworksMapping.lean` | `bloMappedCausalModel`, `cyclicProb_bloMappedCausalModel_eq_bloProb`, `isFaithfulMapping_bloMappedCausalModel`, `acyclicProb_bloMappedCausalModel_eq_bloProb` |
| App. B.1 (Process-matrix mapping figure) | `ProcessMatrixMapping.lean` | `processMatrixChannel`, `procMappedCausalModel`, `cyclicProb_procMappedCausalModel_eq_bloProb`, `exists_unfaithful_procMappedCausalModel_fin_two` |
| App. B.2 (Functional causal models, Lemma 31, latent-variable remark) | `FunctionalModels.lean` | `FunctionalCausalModel`, `toCausalModel`, `acyclicProb_toCausalModel_eq_acyclicFuncProb`, `toLatentCausalModel`, `cycleWeight_toLatentCausalModel_eq_sum`, `acyclicProb_toLatentCausalModel_eq_sum` |
| App. B.3 (Classical teleportation graph family & classical $p$-separation) | `PSepDefs.lean` | `classicalTeleDigraph`, `IsClassicalPSeparated` |
| App. B.3 Lemma 34 (Equivalence of classical and quantum $p$-separation) | `ClassicalPSeparation.lean` | `isPSeparated_of_isClassicalPSeparated`, `not_isClassicalPSeparated_of_isPSeparated_fourVertex`, `isClassicalPSeparated_of_isPSeparated_disjoint`, `isClassicalPSeparated_empty_iff_isPSeparated_empty` |
| App. B.4 (Cyclic FCM equivalence, Lemmas 35–37) | `Defs.lean`, `FunctionalModels.lean` | `cyclicFuncProb_eq_cyclicProb_toCausalModel`, `decohereChannel_comp_obsCPMap_comp_decohereChannel`, `trace_mul_decohereChannel` |

## Reused Mathematical Foundations

- `PaperLib.Combinatorics.Digraph.Acyclic`: finite directed graphs, acyclicity, signed walks, and
  $d$-separation equivalence (`Digraph`, `Digraph.SignedWalk`, `Digraph.dSeparated_iff`).
- `PaperLib.Statistics.Causal.DSeparation` and `PaperLib.Probability.GraphicalModel.{DSeparation,Graphoid}`:
  $d$-separation, walk blocking, and conditional independence (`IsDSeparated`, `WalkIsBlockedBy`).
- `PaperLib.InformationTheory.QuantumChannel.{Channel,Instrument,Tensor}`,
  `PaperLib.Analysis.OperatorSpace.Choi`, and `TauCeti.Analysis.CStarAlgebra.{CStarMatrix,MatrixOrder}`:
  finite-dimensional $C^*$-matrix channels, POVMs, instruments, and Choi–Jamiołkowski matrices.
- `PaperLib.Probability.ProbabilityMassFunction.Basic`: finite discrete probability distributions
  (`IsProbDist`, `configCondIndep`, `cylinderMarginal`).
