# Constrained Cuts, Flows, and Lattice-Linearity (`arXiv:2512.18141`)

Lean 4 (`v4.36.0`) formalization of Robert Streit and Vijay K. Garg, *"Constrained Cuts, Flows, and Lattice-Linearity"* (`arXiv:2512.18141`). All compiled definitions, examples, lemmas, propositions, theorems, corollaries, and algorithms in `main.tex` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, reusing canonical upstream carriers from `Mathlib` (`OrderIso.lowerSetSupIrred`) and `CslibFrontier` (`MaxFlow.Network`, `MaxFlow.RealFlow`, `WeightedCut`, `Complexity.NPComplete`, `Complexity.SAT`, and Cook–Levin).

## Source & Attribution

- **Title**: *Constrained Cuts, Flows, and Lattice-Linearity*
- **Author(s)**: Robert Streit, Vijay K. Garg
- **Copyright**: Copyright © 2025 Robert Streit, Vijay K. Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18141 (`arXiv:2512.18141`); arXiv:2512.18141
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2512_18141.lean` — root umbrella exporting all six submodules under `namespace Papers.arxiv_2512_18141`.
- `Papers/arxiv_2512_18141/LatticeLinearity.lean` — Birkhoff's representation theorem, lattice-linear / dual lattice-linear / regular predicates on coordinate lattices and `Finset ι`, Lemma `lem:basic-LLP`, Proposition `prop:semilattice-rep`, strong advancement, Definition `defn:k-transition`, Lemma `lem:k-trans-conj`, and the abstract LLP fixed-point solver with its sharp `≤ k + 1` round bound.
- `Papers/arxiv_2512_18141/RingOfSets.lean` — finite rings of sets, compiling counterexamples and sharp repairs for Lemma `lem:moore`, and the `≤ |γ|` succinctness bound.
- `Papers/arxiv_2512_18141/MinCutLattice.lean` — `(s, t)`-cut lattice isomorphism, implicational and uniformly directed cuts (Example `ex:udc`), Lemma `lem:forbidden-characterization` (integral and linearly ordered field flows), Theorem `thm:min-cuts-ll`, Algorithm 1 (`alg:forbidden`), residual-reachability strong advancement, Algorithm 2 (`alg:constrained-cuts`), and Theorem `thm:k-trans`.
- `Papers/arxiv_2512_18141/MinCutExamples.lean` — compiling counterexamples and sharpness witnesses for Example `ex:udc`, Algorithm 1, Algorithm 2, the `Θ(n)` transition lower bound for uniformly directed cuts, Figure 1 (`fig:exp-maxflow`), and Figure 3 (`fig:hardness`).
- `Papers/arxiv_2512_18141/Hardness.lean` — Theorem `thm:hardness`, proving `Cslib.Complexity.NPComplete` of constraint-satisfying min-cuts by polynomial-time many-one reduction from `Cslib.Complexity.SAT` (Cook–Levin) and cut-and-flow strong-duality certificates in `NP`.
- `Papers/arxiv_2512_18141/Enumeration.lean` — irreducible count bound (`main.tex:1136, 1418`), Algorithm 3 (`alg:irreducibles`), Algorithm 4 (`alg:enumeration`), Lemma `lem:ideal`, Theorem `thm:enum-correct`, Algorithm 5 (`alg:slicing`), literal-pseudocode counterexamples, and an unconditional non-degenerate joint witness on a 5-vertex terminal network.

## Result Mapping

All Lean declarations below live in `namespace Papers.arxiv_2512_18141`.

| Paper item (`main.tex` lines) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Figure 1 (`fig:exp-maxflow`, L121–174) | `fig1Net`, `fig1Flow`, `fig1_at_least_two_pow_maxFlows`, `fig1_unique_minCut` | Proved |
| Birkhoff's Representation Theorem (L379–381) | `birkhoffRepresentation` (recalling `OrderIso.lowerSetSupIrred`) | Proved |
| Lemma `lem:basic-LLP` (L519–521) | `isLatticeLinear_and`, `isDualLatticeLinear_and`, `isRegular_and`, `isLatticeLinearFinset_and`, `isDualLatticeLinearFinset_and`, `isRegularFinset_and` | Proved |
| Proposition `prop:semilattice-rep` (L525–529) | `isLatticeLinear_iff_inf_closed`, `isDualLatticeLinear_iff_sup_closed`, `isRegular_iff_sublattice`, `isLatticeLinear_boundedRealBox_iff_inf_closed`, `isLatticeLinearFinset_iff_inter_closed`, `isRegularFinset_iff_sublattice` | Proved |
| Definition: Strong Advancement (L546–549) | `IsProgressAdv`, `IsStrongAdv`, `canonicalStrongAdv`, `isStrongAdv_canonicalStrongAdv` | Proved |
| Cut lattice isomorphism (L610–617) | `cutToNonTermIso` | Proved |
| Example: Implicational Cuts (L701–706) | `implicationalCut`, `implicationalCutAdv`, `isForbiddenFinset_implicationalCut_iff`, `isLatticeLinearFinset_implicationalCut`, `isStrongAdv_implicationalCutAdv`, `isKTransition_two_implicationalCut`, `isRegularFinset_implicationalCut_singleton` | Proved |
| Example `ex:udc`: Uniformly Directed Cuts (L715–734) | `IsUniformlyDirectedCut`, `isUniformlyDirectedCut_iff_conj_implicational`, `isRegularFinset_uniformlyDirectedCut`, `ex_udc_literal_formula_false`, `udc_theta_n_transitions` | Repaired (Note 1) |
| Lemma `lem:forbidden-characterization` (L757–768) | `isMinCut_iff_saturated_and_zero_backward`, `isMinCut_iff_resCap_eq_zero`, `isMinRealCut_iff_saturated_and_zero_backward` | Proved |
| Algorithm 1 (`alg:forbidden`, L784–810) | `alg1RawForbidden`, `alg1Forbidden`, `alg1Forbidden_sound`, `isProgressAdv_alg1Forbidden`, `strongMinCutAdv`, `isStrongAdv_strongMinCutAdv`, `alg1Forbidden_not_strong_advancement`, `alg1RawForbidden_outputs_sink_counterexample` | Repaired (Note 2) |
| Theorem `thm:min-cuts-ll` (L811–836) | `isMinCut_inter`, `isMinCut_union`, `isRegularFinset_minCut`, `isRegularFinset_minRealCut`, `isStrongAdv_strongMinCutAdv`, `isLeast_minCut_union_strongMinCutAdv` | Repaired (Note 2) |
| Figure 3 (`fig:hardness`, L876–908) | `parallelPathsNet`, `parallelPathsNet_cutCapacity`, `fig3_card_minCuts_eq_two_pow`, `fig3_unique_maxFlow` | Proved |
| Theorem `thm:hardness` (L910–926) | `ConstrainedMinCutInstance`, `encConstrainedMinCut`, `ConstrainedMinCut`, `toConstrainedMinCut`, `toConstrainedMinCut_mem_iff`, `polyTimeReducible_SAT_ConstrainedMinCut`, `ConstrainedMinCut_mem_NP`, `ConstrainedMinCut_npHard`, `ConstrainedMinCut_npComplete` | Proved |
| Algorithm 2 (`alg:constrained-cuts`, L936–964) | `llpConstrainedMinCut`, `llpConstrainedMinCutStrong`, `llpConstrainedMinCut_correct`, `llpConstrainedMinCutStrong_correct`, `alg2_literal_exit_check_bug` | Repaired (Note 3) |
| Definition `defn:k-transition` (L998–1001) | `chainTransitions`, `natChainTransitions`, `IsKTransition`, `isKTransition_iff_nat_chains`, `isKTransition_const`, `isKTransition_one_of_monotone`, `isKTransition_two_of_solitary` | Proved |
| Theorem `thm:k-trans` (L1010–1044) | `llpLoop_rounds_le_of_kTransition`, `thm_k_trans_strong_advancement`, `alg2_with_alg1_takes_n_rounds` | Repaired (Note 3) |
| Lemma `lem:k-trans-conj` (L1048–1060) | `isKTransition_and` | Proved |
| Lemma `lem:moore` (L1096–1099) | `isSupIrred_ringOfSets_iff`, `isSupIrred_ringOfSets_iff_least_containing`, `isExtendedSupIrred_ringOfSets_iff`, `card_supIrred_ringOfSets_le`, `lem_moore_literal_false`, `lem_moore_strict_bot_nonempty_counterexample`, `lem_moore_extended_empty_counterexample` | Repaired (Note 4) |
| Algorithm 3 (`alg:irreducibles`, L1110–1148) | `leastSatMinCutContaining`, `computeIrreducibles`, `computeIrreducibles_eq_supIrred`, `computeIrreducibles_rounds_le`, `card_computeIrreducibles_le`, `isKTransition_and_implicational_empty`, `alg3_literal_includes_bot_witness` | Repaired (Note 5) |
| Irreducible count bound (L1136, L1418) | `isRegularFinset_forall_fin`, `cor_irr_count` | Proved |
| Algorithm 4 (`alg:enumeration`, L1368–1404) | `minElements`, `upperIn`, `nextAvailable`, `enumIdeals`, `enumIdealsDepth`, `enumIdealsDepth_le`, `enumerateMinCuts`, `alg4_literal_nontermination_witness` | Repaired (Note 5) |
| Lemma `lem:ideal` (L1430–1437) | `EnumValidState`, `enumValidState_init`, `lem_ideal_step`, `lem_ideal` | Proved |
| Theorem `thm:enum-correct` (L1439–1471) | `enumIdeals_spec`, `enumIdeals_univ_spec`, `enumerateMinCuts_correct`, `enumerateMinCuts_nodup`, `mem_enumerateMinCuts_iff`, `length_enumerateMinCuts` | Proved |
| Algorithm 5 (`alg:slicing`, L1474–1508) | `slicingMinCut`, `slicingMinCut_isSome_iff`, `slicingMinCut_spec`, `section5_nondegenerate_witness` | Proved |

## Formalization Notes

During formalization of `arXiv:2512.18141`, five localized typographical or boundary discrepancies were identified in the compiled LaTeX statements and pseudocode. Each is witnessed by a public compiling theorem under standard Lean axioms and resolved by a sharp repair preserving all downstream results:

1. **Example `ex:udc` (`main.tex:723`)**: While `main.tex:715` defines uniformly directed cuts as having no edges from `T` to `S`, `main.tex:723` writes `¬(u ∈ S ∧ v ∈ T)` instead of `¬(u ∈ T ∧ v ∈ S)`. On any connected `(s, t)`-network (witnessed by `Papers.arxiv_2512_18141.ex_udc_literal_formula_false`), the transposed formula holds for no `(s, t)`-cut at all. The repaired characterization `Papers.arxiv_2512_18141.isUniformlyDirectedCut_iff_conj_implicational` expresses `IsUniformlyDirectedCut` as the conjunction of implicational predicates `B_{{v} ⇒ u}` over edges `(u, v)`, yielding regularity (`Papers.arxiv_2512_18141.isRegularFinset_uniformlyDirectedCut`).
2. **Algorithm 1 (`alg:forbidden`, `main.tex:784-810`) and Theorem `thm:min-cuts-ll` (`main.tex:811-836`)**:
   - Line 799 checks `f*(v, u) ≠ 0` instead of `f*(u, v) ≠ 0` on backward crossing edges `(u, v) ∈ T × S`, and raw Algorithm 1 can emit the sink `t` when no min-cut refines `S` (`Papers.arxiv_2512_18141.alg1RawForbidden_outputs_sink_counterexample`).
   - More substantively, even after correcting the flow direction and filtering to non-terminal vertices, scanning only single crossing edges (`alg1Forbidden`) inspects 1-hop residual neighbors of `S` and therefore does not identify all forbidden vertices in one round (`Papers.arxiv_2512_18141.alg1Forbidden_not_strong_advancement`). Thus `alg1Forbidden` provides progress advancement (`Papers.arxiv_2512_18141.isProgressAdv_alg1Forbidden`), whereas full residual-graph reachability from `S` (`Papers.arxiv_2512_18141.strongMinCutAdv`) gives true strong advancement (`Papers.arxiv_2512_18141.isStrongAdv_strongMinCutAdv`, `Papers.arxiv_2512_18141.isLeast_minCut_union_strongMinCutAdv`).
3. **Algorithm 2 (`alg:constrained-cuts`, `main.tex:936-964`) and Theorem `thm:k-trans` (`main.tex:1010-1044`)**:
   - The pseudocode swaps the bottom cut `({s}, V \ {s})` and top cut `(V \ {t}, {t})` at lines 947 and 949, references `X` at line 962, and checks `F_MC ∪ F_B ≠ ∅` at line 956 to detect infeasibility, which rejects a valid solution when the unique min-cut is the top cut (`Papers.arxiv_2512_18141.alg2_literal_exit_check_bug`).
   - Pairing Algorithm 2 with 1-hop `alg1Forbidden` requires `n` rounds on `bottleneckPathNet n` even for the `0`-transition predicate `B ≡ True` (`Papers.arxiv_2512_18141.alg2_with_alg1_takes_n_rounds`). In addition, `main.tex:1035` writes `k / 2` where odd `k` needs `⌈k / 2⌉` (and `k + 1` rounds including infeasible termination). Replacing `alg1Forbidden` with `strongMinCutAdv` and testing satisfaction of `B_MC ∧ B` upon termination yields the exact solver `Papers.arxiv_2512_18141.llpConstrainedMinCutStrong` with the unconditional `≤ k + 1` round bound `Papers.arxiv_2512_18141.thm_k_trans_strong_advancement`.
4. **Lemma `lem:moore` (`main.tex:1096-1099`)**: The literal statement uses non-strict inclusion `Z ⊆ X` instead of strict `Z ⊂ X`, making the right-hand side vacuously false by taking `Z = X` (`Papers.arxiv_2512_18141.lem_moore_literal_false`). Even with strict `Z ⊂ X`, the equivalence requires treating the bottom element `X_⊥` of `R` explicitly: when `X_⊥ ≠ ∅`, `X_⊥` satisfies the witness condition while failing strict `SupIrred` (`Papers.arxiv_2512_18141.lem_moore_strict_bot_nonempty_counterexample`), and when `X_⊥ = ∅`, `X_⊥` satisfies extended join-irreducibility while containing no element `y ∈ ∅` (`Papers.arxiv_2512_18141.lem_moore_extended_empty_counterexample`). The sharp characterizations are proved in `Papers.arxiv_2512_18141.isSupIrred_ringOfSets_iff`, `Papers.arxiv_2512_18141.isSupIrred_ringOfSets_iff_least_containing`, and `Papers.arxiv_2512_18141.isExtendedSupIrred_ringOfSets_iff`.
5. **Algorithm 3 (`alg:irreducibles`, `main.tex:1110-1131`) and Algorithm 4 (`alg:enumeration`, `main.tex:1368-1404`)**:
   - In Algorithm 3, omitting the infeasibility check and retaining `X_⊥` when `X_⊥ ≠ ∅` includes the non-`SupIrred` bottom cut (`Papers.arxiv_2512_18141.alg3_literal_includes_bot_witness`).
   - In Algorithm 4, iterating over all subsets `L ⊆ X` including `L = ∅` (`main.tex:1397`) and updating `J ← I \ ⋃_{x ∈ X \ L} U_x` without removing `L` from `I` (`main.tex:1399`) preserves `(K, I)` identically both at `(K, ∅)` with `L = ∅` and at `(K ∪ X, I)` with `L = X`, causing non-termination and duplicate listings (`Papers.arxiv_2512_18141.alg4_literal_nontermination_witness`).
   - Restricting recursion to nonempty `L ⊆ minElements I`, updating `J := (I \ L) \ ⋃_{x ∈ X \ L} U_x`, excluding `X_⊥` from the strict irreducible set `computeIrreducibles`, and handling the empty-sublattice case yields terminating `Papers.arxiv_2512_18141.enumIdeals` and `Papers.arxiv_2512_18141.enumerateMinCuts`, satisfying Lemma `lem:ideal` (`Papers.arxiv_2512_18141.lem_ideal`), depth bound `≤ |I|` (`Papers.arxiv_2512_18141.enumIdealsDepth_le`), and exact duplicate-free enumeration (`Papers.arxiv_2512_18141.enumerateMinCuts_correct`).
