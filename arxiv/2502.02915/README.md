# `arxiv-2502.02915` — On a Trace Formula for Counting Eulerian Cycles

Formalization in Lean 4 of Ye Luo, *"On a Trace Formula for Counting Eulerian Cycles"* ([`arXiv:2502.02915v2`](https://arxiv.org/abs/2502.02915v2)).

## Formalization Notes

The notes below record mathematical clarifications, sharpness witnesses, and minor discrepancies identified between the revised manuscript `arXiv:2502.02915v2` (Ye Luo, *On a Trace Formula for Counting Eulerian Cycles*) and our Lean 4 formalization under `namespace Papers.arxiv_2502_02915`. All theorems, counterexamples, and witnesses compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. One-Way Partition Condition in Theorem 7.2 and Theorem 7.15

- **Source location**: Theorem 7.2 (Section 7.1) and Theorem 7.15 (Section 7.2) of `arXiv:2502.02915v2`.
- **Source statement**: Assumes a partition `{S_1, S_2}` of `M_2(E^c(T))` such that for all `γ ∈ M_2(E^c(T))`, `γ ≠ γ + γ_T` and *"if `γ ∈ S_1`, then `γ + γ_T ∈ S_2`"*.
- **Note**: Because `S_1` and `S_2` do not necessarily have equal cardinality under the one-sided implication alone (for instance, `S_1` can omit both `γ` and `γ + γ_T` for a pair, placing both in `S_2`), the proof of Theorem 7.2 invokes *"for all `γ ∈ S_1`, `γ + γ_T ∈ S_2` and vice versa"*, which is strictly stronger. Under the literal one-sided hypothesis, the half-sum trace formulas in Theorem 7.2 and the `S_1`/`S_2` formulas in Theorem 7.15 can fail.
- **Lean counterexample**:
  - `Papers.arxiv_2502_02915.counterexample_red_anti_oneWay_partition` (`SpectralAntisymmetry.lean`)
  - `Papers.arxiv_2502_02915.counterexample_red_counting_eulerian_combined_oneWay` (`CombinedReduction.lean`, with `H = ⊥`)
  Constructed on the connected simple non-bipartite Eulerian bowtie graph `bowtieGraph` (`5` vertices, `6` edges, genus `2`, `ec(G) = 4`), with `|S₁| = 1`, `|S₂| = 3`, satisfying every standing and literal hypothesis of Theorem 7.2 and Theorem 7.15, while both the `S₁` and `S₂` formulas fail for both `B_γ` (yielding `1/2 ≠ 4` and `7/2 ≠ 4`) and `A_γ` (yielding `-21/2 ≠ 4` and `29/2 ≠ 4`).
- **Amended formalization**: `ec_eq_trace_half_sum_edge`, `ec_eq_trace_half_sum_vertex`, and `ec_eq_combined_orbit_reduction` use the two-sided equivalence `∀ γ, γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂` matching the paper's proof.

---

### 2. Sharpness Witness for the `H ≤ Aut(G, o)` Hypothesis in Directed Theorem 7.14

- **Source location**: Theorem 7.14 (Section 7.2) of `arXiv:2502.02915v2`.
- **Context**: For an Eulerian graph `G`, spanning tree `T`, Eulerian orientation `o`, and `t ≥ 3`, Theorem 7.14 explicitly assumes an orientation-preserving automorphism subgroup `H ≤ Aut(G, o)` for the directed orbit-reduced trace formulas, matching our formalized statements `ecDir_eq_orbit_trace_twistedEdgeAdjMatrix` and `ecDir_eq_orbit_trace_twistedVertexAdjMatrix` (with `∀ τ ∈ H, PreservesOrientation Γ O τ`).
- **Sharpness witness**: Over `ℤ/2ℤ` (the undirected formula), signs match mod `2` regardless of orientation (`1 · e = 1 · e^{-1}`). For `t ≥ 3`, however, an automorphism `τ ∈ Aut(G)` that reverses the orientation `o` on an edge changes `σ(γ) mod t` (and hence `ε_t^{-σ(γ)}`), making the orbit-reduced sum depend on the choice of orbit representative and potentially non-real.
  `Papers.arxiv_2502_02915.counterexample_red_counting_eulerian_directed` (`AutomorphismReduction.lean`) witnesses the necessity of `H ≤ Aut(G, o)` on the simple triangle `K₃` (`k3Graph`) with cyclic Eulerian orientation `k3Orientation` (`ecDir = 1`), spanning tree `k3SpanningTree`, `t = 3`, and reflection subgroup `H = ⟨k3SwapAut⟩`: the nontrivial orbit `[γ₁] = {γ₁, 2γ₁}` has size `2` and trace `-3` while `ε_3^{-1} ≠ ε_3^{-2}`, so for every orbit representative assignment `rep`, both `rhsEdge` and `rhsVertex` have nonzero imaginary part (`im ≠ 0`) and cannot equal `ecDir(K₃, o) = 1`.

---

### 3. Vertex Degrees and Backtrack Walk in Example 6.1 and Figure 1(a)

- **Source location**: Example 6.1 and Figure 1(a) (Section 6) of `arXiv:2502.02915v2`.
- **Notes**:
  1. Example 6.1 writes of `G₁` that *"none of the vertices have even degrees"*. In Figure 1(a) (`exampleG1`), vertices `v₁, v₂, v₃` have degree `2` (even), while `v₀, v₄, v₅, v₆` have degree `3` (odd). Since odd-degree vertices exist, `G₁` remains non-Eulerian (`ec exampleG1 = 0`).
  2. Example 6.1 writes the backtracked closed walk as `e₆ e₆⁻¹ e₆ e₇ e₇⁻¹ e₇ e₈ e₈⁻¹ e₈`, transposing `e₇` and `e₈`: in Figure 1(a), `e₆` goes `v₄ → v₅`, `e₈` goes `v₅ → v₆`, and `e₇` goes `v₆ → v₄`, so `e₆(1) = v₅ ≠ v₆ = e₇(0)`. The closed walk traversing those edges in valid endpoint order is `e₆ e₆⁻¹ e₆ e₈ e₈⁻¹ e₈ e₇ e₇⁻¹ e₇`.
- **Lean verification**:
  - `Papers.arxiv_2502_02915.vertexDeg_exampleG1` and `ec_exampleG1` (`NonEulerianExample.lean`).
  - `Papers.arxiv_2502_02915.not_step_typo_backtrack_exampleG1` and `exampleG1BacktrackWalk` together with `walkAb_exampleG1_explicit_walks` (`NonEulerianExample.lean`).

---

### 4. Orbit Partition Counts and Merged Orbit Classes in Section 7.2, Example 2

- **Source location**: Section 7.2, Example 2 of `arXiv:2502.02915v2`.
- **Source claims**: Reports `|M₂(E^c(T)) / H| = 15`, `|S₁ / H| = |S₂ / H| = 10`, and `|M₂(E^c(T)) / ⟨H, γ_T⟩| = |S₁ / ⟨H, γ_T⟩| = |S₂ / ⟨H, γ_T⟩| = 7`, placing `{e₂+e₄+e₇, e₄+e₅+e₇, e₄+e₆+e₇}` in a single `H`-orbit and placing `{e₂, e₅, e₆, e₂+e₅+e₆, e₂+e₄+e₅+e₆+e₇, e₄+e₆+e₇, e₄+e₅+e₇, e₂+e₄+e₇}` in a single `⟨H, γ_T⟩`-orbit.
- **Note**: Under `H = ⟨τ₁, τ₂, τ₃, τ₄, τ₅⟩`:
  - `e₂ + e₄ + e₇` is fixed by `H` (forming a singleton `H`-orbit), whereas `{e₄ + e₅ + e₇, e₄ + e₆ + e₇}` forms a distinct `H`-orbit of size `2`. Consequently, `|M₂(E^c(T)) / H| = 16`, `|S₁ / H| = 10`, and `|S₂ / H| = 11`.
  - Under `⟨H, γ_T⟩`, `{e₂ + e₅ + e₆, e₂ + e₄ + e₇}` forms its own orbit of size `2`, separated from the size-`6` orbit `{e₂, e₅, e₆, e₄ + e₅ + e₇, e₄ + e₆ + e₇, e₂ + e₄ + e₅ + e₆ + e₇}`. Consequently, `|M₂(E^c(T)) / ⟨H, γ_T⟩| = |S₁ / ⟨H, γ_T⟩| = |S₂ / ⟨H, γ_T⟩| = 8` (note that those two orbits share the same `((-1)^{σ(γ)} Tr(B_γ^8), (-1)^{σ(γ)} Tr(A_γ^8)) = (112, -12288)` tuple in Example 7.8, though they are not group-equivalent).
  - The reduced trace sums themselves all remain valid and evaluate to `ec(G₂) = 88`.
- **Lean verification**: `Papers.arxiv_2502_02915.exampleG2_ex2_orbit_counts_and_errata` and `exampleG2_ex2_reduced_trace_sums` (`AutomorphismOrbitExamples.lean`).

## Source & Attribution

- **Title**: *On a Trace Formula for Counting Eulerian Cycles*
- **Author(s)**: Ye Luo
- **Copyright**: Copyright © 2026 Ye Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02915v2 (`arXiv:2502.02915v2`); arXiv math.CO (2025/2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every definition, lemma, proposition, theorem, remark, and concrete graph/matrix/orbit example in `arXiv:2502.02915v2`, grounded on `TauCeti.SerreGraph`, `DirectedMultigraph`, and `PaperLib` graph/matrix-tree/Jordan-normal-form APIs. All declarations live strictly inside `namespace Papers.arxiv_2502_02915`.
- **Formalization Notes & Amended Statements**: Theorems 7.2 and 7.15 have a one-sided partition hypothesis in the source text and are formalized in amended biconditional form alongside compiling Lean counterexamples on `bowtieGraph`; a sharpness witness on `k3Graph` demonstrates the necessity of the `H ≤ Aut(G, o)` hypothesis in directed Theorem 7.14; and two concrete computational/orbit examples (Example 6.1 and Section 7.2, Example 2) contain minor numerical or walk discrepancies verified directly in Lean. See `## Formalization Notes`.

## Module Map

Root umbrella: [`Papers/arxiv_2502_02915.lean`](Papers/arxiv_2502_02915/).

| Module | Source Section / Results | Main Formalized Content |
|:--- |:--- |:--- |
| [`Orientations.lean`](Papers/arxiv_2502_02915/Orientations.lean) | Sec. 1–2 | Orientations, `edgeRep`, `orientationEdgeEquiv`, `genus`, `card_coTree_eq_genus`, `vertexDeg`. |
| [`Homology.lean`](Papers/arxiv_2502_02915/Homology.lean) | Sec. 2.1, Lem. 2.2 | 1-chains `Chain₁`, `chainPair`, `Homology₁`, spanning-tree isomorphism `rhoT`, `fundamentalCycleBasis`, `submodChain`, `chainRestrict`. |
| [`ZModTwoChains.lean`](Papers/arxiv_2502_02915/ZModTwoChains.lean) | Rem. 2.3, Sec. 3–4 | Orientation-free `chain₁ZModTwoEquivEdge`, `edgeSubmodChain`, `allOnes`, `allOnesO`, `allOnesT`, `allOnesOT`, `modCast`. |
| [`Walks.lean`](Papers/arxiv_2502_02915/Walks.lean) | Sec. 1, Def. 3.1, Lem. 3.2 | `ClosedWalk`, `Circuit`, `walkAb`, `EulerianCircuit`, `ec`, `DirectedEulerianCircuit`, `ecDir`, counting functions & vanishing outside `H₁`. |
| [`EulerianCharacterization.lean`](Papers/arxiv_2502_02915/EulerianCharacterization.lean) | Prop. 4.1, Lem. 4.2, Sec. 4 | Five-way equivalence `tfae_eulerian`, `mul_ec_eq_circuitCountFull`, directed `t ≥ 3` counting reduction. |
| [`DirectedEulerian.lean`](Papers/arxiv_2502_02915/DirectedEulerian.lean) | Thm. 2.5 setup | `IsClosedEdgeWalk`, `DirEulerianCircuit`, `dirEc`, `PermList`, `inArborescenceCount` & Laplacian determinant link. |
| [`BestBijection.lean`](Papers/arxiv_2502_02915/BestBijection.lean) | Thm. 2.5 | Greedy-walk bijection `bestEquiv`, `best_formula`, `inArborescenceCount_eq_of_connected`, `best_formula_det`. |
| [`BestSerreBridge.lean`](Papers/arxiv_2502_02915/BestSerreBridge.lean) | Thm. 2.5, Sec. 2.3 | `IsEulerianOrientation`, `ecDir_eq_best`, `ecDir_eq_best_det`, `ec_eq_sum_ecDir`, non-vacuity & `G₂` witnesses. |
| [`TwistedMatrices.lean`](Papers/arxiv_2502_02915/TwistedMatrices.lean) | Def. 2.4, Lem. 3.6, Lem. 3.7 | `rootOfUnity`, `twistChar`, `vertexAdjMatrix`, `twistedVertexAdjMatrix`, `edgeAdjMatrix`, `twistedEdgeAdjMatrix`, Hermitian/conjugate spectral properties, trace expansions. |
| [`TraceFormula.lean`](Papers/arxiv_2502_02915/TraceFormula.lean) | Lem. 3.8, Thm. 3.3, Thm. 3.4, Thm. 1.1, Rem. 4.3, Thm. 4.4 | Character orthogonality, circuit/walk trace formulas, main undirected Eulerian trace formula `ec_trace_formula`, non-Eulerian remark, and directed formula (`t ≥ 3`). |
| [`FinSerreEval.lean`](Papers/arxiv_2502_02915/FinSerreEval.lean) | Sec. 6–7 infrastructure | Depth-certified `mkFinSpanningTree`, verified list matrix squaring `matTracePow8List`/`matTracePow9List`, bitmask trace evaluation. |
| [`NonEulerianExample.lean`](Papers/arxiv_2502_02915/NonEulerianExample.lean) | Fig. 1(a), Ex. 6.1 | Non-Eulerian graph `G₁` (`ec = 0`, degree profile, `N_2 = 6`, `N~_2 = 3282`, explicit walks, full-edge `0` counts). |
| [`GraphExamples.lean`](Papers/arxiv_2502_02915/GraphExamples.lean) | Fig. 1(b), Ex. 6.2 | Eulerian graph `G₂` (`ec(G₂, o) = 6`, reduced out-Laplacian, all `16` Eulerian orientations summing to `88`, `32`-term trace evaluation). |
| [`SpectralAntisymmetry.lean`](Papers/arxiv_2502_02915/SpectralAntisymmetry.lean) | Lem. 7.3–7.7, Thm. 7.2 | Canonical element `canonicalElem`, `coTreeSupport`, spectral antisymmetry, hyperplane partition, repaired Theorem 7.2 & `bowtieGraph` counterexample. |
| [`AutomorphismReduction.lean`](Papers/arxiv_2502_02915/AutomorphismReduction.lean) | Sec. 7.2, Lem. 7.11, Thm. 7.13, Thm. 7.14 | Automorphism action on chains, matrix similarity, `RestrictedOrbitQuotient`, undirected and directed orbit reductions, `k3Graph` sharpness witness for `H ≤ Aut(G, o)`. |
| [`CombinedReduction.lean`](Papers/arxiv_2502_02915/CombinedReduction.lean) | Thm. 7.15, Ex. 7.8 | Combined `⟨H, γ_T⟩` orbit reduction (`ec_eq_combined_orbit_reduction`), `bowtieGraph` counterexample, and all `16` rows + half-sums of Example 7.8 on `G₂`. |
| [`AutomorphismZMod4Example.lean`](Papers/arxiv_2502_02915/AutomorphismZMod4Example.lean) | Sec. 7.2, Ex. 1 | `ℤ/4ℤ`-twisted `4 × 4` and `16 × 16` matrices `A_γ`, `A_{τ(γ)}`, `B_γ`, `B_{τ(γ)}` on `G₂` and similarity (`exampleG2_ex1_matrices_and_similarity`). |
| [`AutomorphismOrbitExamples.lean`](Papers/arxiv_2502_02915/AutomorphismOrbitExamples.lean) | Sec. 7.2, Ex. 2 | Automorphism subgroup `H = ⟨τ₁..τ₅⟩` on `G₂`, true orbit cardinalities (`16, 10, 11, 8, 8, 8`), separation witnesses, and all `6` reduced trace sums (`88`). |
