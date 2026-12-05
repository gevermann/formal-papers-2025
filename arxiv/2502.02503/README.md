# Near-Feasible Solutions to Complex Stable Matching Problems

Lean 4 formalization of Gergely Csáji, *Near-Feasible Solutions to Complex Stable Matching Problems* (`arXiv:2502.02503`).

All definitions, intermediate claims, lemmas, algorithms, and main theorems (Theorems 1–4, together with Scarf's Lemma and unconditional fractional Stable Multicommodity Flow existence) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two small source discrepancies witnessed by compiling counterexample theorems and sharply repaired (see [Formalization Notes](#formalization-notes) below). Explicit polynomial iteration bounds are formalized for all three iterative rounding algorithms; Turing-machine bit-complexity bounds for LP solving and Tan's Stable Fixtures algorithm are outside the scope of this formalization.

## Source & Attribution

- **Title**: *Near-Feasible Solutions to Complex Stable Matching Problems*
- **Author(s)**: Gergely Csáji
- **Copyright**: Copyright © 2025 Gergely Csáji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02503 (`arXiv:2502.02503`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2502_02503` and are re-exported by `Papers/arxiv_2502_02503.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_02503/Polyhedra.lean` | Weak preference orders (`WeakPref`), strict tie-breaking (`exists_strict_refinement`), nonnegative polyhedra (`nonnegPolyhedron`), **Lemma 3** (`extremePoint_finrank_tightRows_eq_card`, `extremePoint_exists_max_linearIndependent_tightRows`), extreme-point LP attainment (`exists_extremePoint_isMaxOn`), and fractional-variable counting (`card_fractional_le_finrank_tightRows`). |
| `Papers/arxiv_2502_02503/Scarf.lean` | Scarf dominance (`ScarfDominates`, `IsScarfDominating`) and an unconditional proof of **Lemma 1 (Scarf's Lemma)** (`scarf_lemma`) via lexicographic pivoting and parity involution. |
| `Papers/arxiv_2502_02503/SHM.lean` | Stable Hypergraph Matching & Stable Fixtures (`IndexedSHM`, `SHMInstance`, Definitions 1–2, **Claim 1**, **Lemma 2**, Algorithm 1, **Theorem 1**, **Theorem 2**, and non-vacuity witness `shm_nonvacuity_triangle`). |
| `Papers/arxiv_2502_02503/CACQ.lean` | College Admission with Common Quotas (`CACQInstance`, Definitions 3–4, **Lemma 4**, Algorithm 2 counterexample `cacq_literal_alg2_counterexample`, repaired Algorithm 2, **Theorem 3**, `cacq_card_sets_le`, and non-vacuity witness `cacq_nonvacuity`). |
| `Papers/arxiv_2502_02503/SMFExistence.lean` | Stable Multicommodity Flows (`SMFInstance`, `DirectedWalk`, Definitions 5–6) and unconditional existence of a fractional stable multicommodity flow (`smf_exists_fractional_stable_flow`) via the Fleiner–Király–Pap continuous operator. |
| `Papers/arxiv_2502_02503/SMF.lean` | **Claim 2** (`smf_exists_fractional_cycle_or_path`), **Lemma 5** (`SMFInstance.rounding_stable`), Algorithm 3 & **Theorem 4** (Parts 1–2: `smf_near_feasible_stable_flow`, `smf_near_feasible_stable_flow_agg_tight`), counterexample witness `smf_agg_flow_size_lt_k_sub_one_counterexample`, and non-vacuity witness `smf_nonvacuity`. |

Key upstream declarations reused directly:
- `TauCeti.mem_extremePoints_polyhedron_iff` (`TauCeti.Analysis.Convex.Polyhedron.Extreme`) for the polyhedral extreme-point rank characterization in `Polyhedra.lean`.
- `Cslib.Brouwer.exists_isFixedPt_cube_of_finite` (`CslibFrontier.Foundations.Analysis.Brouwer.Simplex`) for the fixed-point step in `smf_exists_fractional_stable_flow`.

## Statement Coverage

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2502_02503.*`) |
| :--- | :--- |
| Definition 1 (`main.tex:216-218`): SHM blocking edge | `SHMInstance.IsBlockedBy`, `IndexedSHM.IsBlockedBy` |
| Definition 2 (`main.tex:223-225`): SHM stability | `SHMInstance.IsStable`, `IndexedSHM.IsStable` |
| Definition 3 (`main.tex:251-258`): CA-CQ blocking edge | `CACQInstance.IsBlockedBy` |
| Definition 4 (`main.tex:262-264`): CA-CQ stability | `CACQInstance.IsStable` |
| Definition 5 (`main.tex:278-286`): SMF blocking walk | `SMFInstance.IsBlockingWalk` |
| Definition 6 (`main.tex:288-290`): SMF stability | `SMFInstance.IsStable` |
| Lemma 1 (Scarf's Lemma, `main.tex:299-300`) | `scarf_lemma` |
| Claim 1 (`claim:hyp-saturated`, `main.tex:336-350`) | `IndexedSHM.addDummyEdges_all_saturated`, `IndexedSHM.isStable_restrict_of_addDummyEdges` |
| Lemma 2 (`lemma:hyp-1`, `main.tex:356-370`) | `IndexedSHM.rounding_stable`, `SHMInstance.rounding_stable` |
| Algorithm 1 (`alg:shm`, `main.tex:381-405`) | `IndexedSHM.SHMAlgState`, `IndexedSHM.SHMAlgStep`, `IndexedSHM.SHMAlgTrace`, `IndexedSHM.algorithm1_near_feasible` |
| Lemma 3 (`lemma:extremepoint`, `main.tex:439-442`) | `extremePoint_finrank_tightRows_eq_card`, `extremePoint_exists_max_linearIndependent_tightRows` |
| Theorem 1 (`main.tex:408-411`): Near-feasible SHM | `shm_near_feasible_stable_matching` |
| Theorem 2 (`main.tex:464-466`): Near-feasible Stable Fixtures | `stableFixtures_near_feasible_stable_matching` |
| Lemma 4 (`lemma:cacq-1`, `main.tex:493-504`) | `CACQInstance.rounding_stable` |
| Algorithm 2 (`alg:cacq`, `main.tex:520-545`) | `CACQInstance.CACQAlgState`, `CACQInstance.cacqPolytope`, `CACQInstance.CACQAlgStep`, `CACQInstance.CACQAlgTrace` |
| Theorem 3 (`main.tex:548-549`): Near-feasible CA-CQ | `cacq_near_feasible_stable_matching`, `cacq_card_sets_le` |
| Fractional SMF existence (`main.tex:594`) | `smf_exists_fractional_stable_flow` |
| Claim 2 (`claim:smf-cyc`, `main.tex:597-605`) | `smf_exists_fractional_cycle_or_path` |
| Lemma 5 (`lemma:smf-1`, `main.tex:610-627`) | `SMFInstance.rounding_stable` |
| Algorithm 3 (`alg:flow-round`, `main.tex:652-692`) & Theorem 4, Part 1 (`main.tex:695-698`) | `smf_near_feasible_stable_flow` |
| Modified Algorithm 3 & Theorem 4, Part 2 (`main.tex:700, 720-722`) | `smf_near_feasible_stable_flow_agg_tight` |

Concrete intended-domain non-vacuity witnesses are provided for all three problem families: `shm_nonvacuity_triangle` (on $K_3$ with $q \equiv 1$, where no exact integral stable matching exists), `cacq_nonvacuity`, and `smf_nonvacuity`.

## Formalization Notes

1. **Retained tight-set equalities in Algorithm 2 (`alg:cacq`, `main.tex:538`, `arXiv:2502.02503`)**:
   In the pseudocode of Algorithm 2 (`main.tex:538`), the re-optimization polytope specifies only the remaining inequality constraints of $\mathcal{P}$ together with $x[e] = z[e]$ for integral coordinates and $Q_{s_k} x = 1$ when $Q_{s_k} x^* = 1$, without explicitly pinning $Q_{C_j} x = q(C_j)$ for remaining $x^*$-tight college-set rows. Under that literal formulation, an extreme point $z^*$ can drop a previously $x^*$-tight row $Q_{C_j} z^*$ far below $q(C_j)$ even before row $C_j$ is deleted, violating $|q(C_j) - q'(C_j)| \le 2\ell - 1$. This is witnessed under standard Lean axioms by `Papers.arxiv_2502_02503.CACQInstance.cacq_literal_alg2_counterexample` (on an 18-student, 18-college instance with $\ell = 4$, $2\ell - 1 = 7$, and $x^* \equiv 1/2$, where $z^* = 0$ is an extreme point of `literalAlg2Polytope` giving $|q'(C_{\mathrm{big}}) - q(C_{\mathrm{big}})| = 9 > 7$). Retaining the equality $Q_{C_j} x = q(C_j)$ for remaining $x^*$-tight rows $C_j$ (`CACQInstance.cacqPolytope`) preserves $z$ as a feasible point at every step, preserves the proof of Theorem 3 verbatim, and yields the full guarantee $|q(C_j) - q'(C_j)| \le 2\ell - 1$ in `Papers.arxiv_2502_02503.cacq_near_feasible_stable_matching`.

2. **Aggregate flow-size bound in Theorem 4 (`main.tex:698`, `arXiv:2502.02503`)**:
   The statement of Theorem 4 (`main.tex:698`) writes $||f| - |g|| < k - 1$ for Algorithm 3 (`alg:flow-round`), whereas summing the per-commodity bound $||f^j| - |g^j|| < 1$ over $j \in [k]$ (`main.tex:716-717`) yields the sharp bound $||f| - |g|| < k$. The theorem `Papers.arxiv_2502_02503.smf_agg_flow_size_lt_k_sub_one_counterexample` (proved under standard Lean axioms) exhibits a 3-vertex, 2-arc, 2-commodity instance with fractional stable flow $f^0 \equiv f^1 \equiv 1/2$ ($|f| = 1$) where literal Algorithm 3 rounds both commodities up to $g^0 \equiv g^1 \equiv 1$ ($|g| = 2$), giving $||f| - |g|| = 1 \not< k - 1$. In `Papers.arxiv_2502_02503.smf_near_feasible_stable_flow`, Part 1 is formalized with the sharp bound `|I.aggFlowSize f - I.aggFlowSize g| < (k : ℝ)`, while Part 2 (`Papers.arxiv_2502_02503.smf_near_feasible_stable_flow_agg_tight`) achieves the tighter bound `|I.aggFlowSize f - I.aggFlowSize g| < 1` with `|I.flowSize (f j) j - I.flowSize (g j) j| < 2` via Modified Algorithm 3.

3. **Iteration bounds and computational complexity scope**:
   In the proof of Theorem 1 (`main.tex:457`), the iteration count of Algorithm 1 is stated as at most $|V|$; accounting for the separate step that deletes the aggregate capacity row gives the exact upper bound $|V| + 1$ formalized in `IndexedSHM.algorithm1_near_feasible` and `shm_near_feasible_stable_matching`. Similarly, Algorithm 2 terminates in at most $|J| \le \ell |C|$ iterations (`cacq_near_feasible_stable_matching`, `cacq_card_sets_le`) and Algorithm 3 terminates in at most $k |\mathcal{A}|$ iterations (`smf_near_feasible_stable_flow`, `smf_near_feasible_stable_flow_agg_tight`). Turing-machine bit-complexity proofs for solving the LP subproblems in polynomial time and for Tan's Stable Fixtures algorithm (`main.tex:410, 464-466, 549, 725`) are not formalized at the TM level.
