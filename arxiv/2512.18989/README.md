# Considering the Difference in Utility Functions of Team Players in Adversarial Team Games (`arXiv:2512.18989`)

Lean 4 (`v4.36.0`) formalization of Youzhi Zhang, *"Considering the Difference in Utility Functions
of Team Players in Adversarial Team Games"* (`arXiv:2512.18989v1`).

Every sound definition, theorem, corollary, and worked game example in `main.tex`
is formalized with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero megatheorem axioms. Four literal statements in the preprint (exact-rational totality and `PPAD`
membership for general three-player zero-sum games in Corollary 2, and literal Theorems 4, 5, and 6 on
consistent-constraint zero-sum games) are mathematically false under the paper's own standing hypotheses;
each is accompanied by a public, zero-`sorry` counterexample disproof theorem, a standing-hypothesis
non-vacuity witness, and a sharp positive repair (see `## Refuted Key Results` and `## Formalization Notes`).
Two external complexity pillars cited by the paper (`BimatrixNash` `PPAD`-hardness and `LPFeasibility ∈ P`)
are not yet formalized in `CslibFrontier`; rather than introducing hypotheses or axioms, all reductions
(`SearchReducible`, `ComputableInPolyTime`, and the verified exact rational simplex solver) are proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Considering the Difference in Utility Functions of Team Players in Adversarial Team Games*
- **Author(s)**: Youzhi Zhang
- **Copyright**: Copyright © 2025 Youzhi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18989 (`arXiv:2512.18989v1`, December 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2512_18989` and are re-exported by
`Papers/arxiv_2512_18989.lean`:

- `Papers/arxiv_2512_18989/Defs.lean`: `AdversarialTeamGame`, zero-sum games, expected utilities,
  bridges to `Cslib.GameTheory.PayoffGame`/`CostGame` and `Cslib.GameTheory.BimatrixGame`,
  Co-opetition Equilibrium (`IsCoE`, Definition 1), Team-Maximizing CoE (`IsTMCoE`), Nonlinear
  Program (2) (`IsProgram3Feasible`, `IsProgram3Optimal`), consistent-constraint condition Eq. (3)
  (`HasConsistentConstraints`), Program (4) (`IsProgram5Feasible`, `IsProgram5Optimal`), and
  two-player zero-sum Nash equilibrium (`IsTwoPlayerNash`).
- `Papers/arxiv_2512_18989/Existence.lean`: Theorem 1 (mixed Nash equilibria induce CoEs),
  Corollary 1 (existence of CoE), Theorem 3 (Program (2) characterization of CoE and TMCoE),
  compactness of the CoE set (`isCompact_coeSet`), and existence of TMCoE (`exists_isTMCoE`).
- `Papers/arxiv_2512_18989/Examples.lean`: Worked examples from Tables 1–5 (Chicken team game
  $G_a$, averaged-utility game $G_b$, Table 3 equilibrium comparison, modified Chicken game
  separating CE and CoE, and zero-sum non-exchangeable game).
- `Papers/arxiv_2512_18989/Reduction.lean`: Theorem 2 (dummy-team reduction from two-player
  general-sum games to three-player zero-sum adversarial team games), `ThreePlayerZeroSumCode`,
  polynomial-time search reduction from `BimatrixNash` to `ThreePlayerZeroSumCoE`, `PPAD`
  membership and mutual `SearchReducible` equivalence on `DummyThreePlayerZeroSumCoE`, and the
  irrationality/non-totality disproof for exact rational `ThreePlayerZeroSumCoE` (Corollary 2).
- `Papers/arxiv_2512_18989/Consistent.lean`: Consistent-constraint zero-sum adversarial team games,
  public disproofs of literal Theorems 4–6, sharp repairs (`isProgram5Optimal_of_isTwoPlayerNash`,
  `isTMCoE_of_primalDualLP`, `isProgram5Optimal_of_isTMCoE`, `isMaximinOptimal_of_isTMCoE`,
  `tmcoe_expectedTeamTotalUtility_eq`, `isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal`,
  `isCoE_iff_isTwoPlayerNash_of_subsingleton_team`, `isTwoPlayerNash_exchange`,
  `isTMCoE_exchange_with_twoPlayerNash`), and standing-hypothesis non-vacuity witness
  `consistentZeroSum_nonvacuous`.
- `Papers/arxiv_2512_18989/ConsistentLP.lean`: Theorem 7 verified exact rational simplex solver
  (`solveConsistentTMCoE`) and `ComputableInPolyTime` reductions to zero-sum `BimatrixCode` and
  linear-size (`2m + 2n + 4` rows) `Cslib.Complexity.LPFeasibility` systems.
- `Papers/arxiv_2512_18989/NPHardness.lean`: Corollary 3 unconditional `Cslib.Complexity.NPHard`
  proof for `ThreePlayerZeroSumTMCoEAtLeastNegOne` via a `ComputableInPolyTime` reduction from
  `Cslib.Complexity.SAT`.

## Summary of Formalized Results

| Paper Item | Location (`main.tex`) | Status | Lean Declaration(s) (`Papers.arxiv_2512_18989.*`) |
| --- | --- | --- | --- |
| Tables 1–2 ($G_a$, $G_b$) | `main.tex:314-355` | Proved | `chickenTeamGame`, `chickenAveragedGame`, `chickenAveragedGame_CC_B_isTwoPlayerNash`, `chickenAveragedGame_CC_B_isMixedNash`, `chickenTeamGame_CC_B_not_isCoE`, `chickenTeamGame_DD_B_utility` |
| Table 3 (profiles 1–10) | `main.tex:433-458` | Proved | `chickenTeamGame_advBestResponse_eq_B`, `chickenTeamGame_table3_coes`, `chickenTeamGame_tmcoe` |
| Definition 1 (CoE, Eq. (1)) | `main.tex:470-478` | Proved | `AdversarialTeamGame.IsCoE`, `AdversarialTeamGame.IsTeamCE`, `AdversarialTeamGame.IsAdvBestResponse`, `AdversarialTeamGame.teamDevGain_eq_sum_rest`, `AdversarialTeamGame.IsTMCoE` |
| Table 4 (Modified Chicken) | `main.tex:522-531` | Proved | `modifiedChickenGame`, `modifiedChickenGame_tmcoe`, `modifiedChickenGame_ce_marginal_adv_br`, `modifiedChickenGame_threePlayerCE` |
| Theorem 1 (NE induces CoE) | `main.tex:584-586, 1155-1182` | Proved | `AdversarialTeamGame.isCoE_of_isMixedNash` |
| Corollary 1 (CoE existence) | `main.tex:614-617, 1183-1190` | Proved | `AdversarialTeamGame.exists_isCoE`, `AdversarialTeamGame.isCompact_coeSet`, `AdversarialTeamGame.exists_isTMCoE` |
| Theorem 2 (2-player to 3-player zero-sum reduction) | `main.tex:630-635, 1192-1234` | Proved | `dummyTeamExtension`, `dummyTeamExtension_isZeroSum`, `isNash_iff_isCoE_dummyTeamExtension` |
| Corollary 2 (CoE complexity / PPAD) | `main.tex:682-684, 1236-1248` | Reduction & subclass `PPAD` proved; exact-rational general totality / `PPAD` refuted | `ThreePlayerZeroSumCode.bimatrixNash_searchReducible_threePlayerZeroSumCoE`, `ThreePlayerZeroSumCode.bimatrixNash_searchReducible_dummyThreePlayerZeroSumCoE`, `ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_searchReducible_bimatrixNash`, `ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_mem_PPAD`; disproofs: `irrationalCoEGame_coe_irrational`, `not_isTotalSearch_threePlayerZeroSumCoE`, `threePlayerZeroSumCoE_notMem_PPAD` |
| Program (2) & Theorem 3 (TMCoE NLP) | `main.tex:703-724, 1250-1263` | Proved | `AdversarialTeamGame.IsProgram3Feasible`, `AdversarialTeamGame.IsProgram3Optimal`, `AdversarialTeamGame.isProgram3Feasible_iff_isCoE`, `AdversarialTeamGame.isProgram3Optimal_iff_isTMCoE` |
| Corollary 3 (TMCoE NP-hardness) | `main.tex:757-759, 1278-1330` | Proved unconditionally | `satThreePlayerCode`, `ThreePlayerZeroSumTMCoEAtLeastNegOne`, `mem_SAT_iff_satThreePlayerCode_mem`, `polyTimeReducible_SAT_threePlayerZeroSumTMCoE`, `threePlayerZeroSumTMCoE_npHard` |
| Consistent constraints Eq. (3) & Program (4) | `main.tex:833-857` | Proved | `AdversarialTeamGame.HasConsistentConstraints`, `AdversarialTeamGame.hasConsistentConstraints_of_pos_ratio`, `AdversarialTeamGame.IsProgram5Feasible`, `AdversarialTeamGame.IsProgram5Optimal` |
| Theorem 4 (Program (4) and TMCoE) | `main.tex:861-865, 1387-1424` | Literal statement refuted; sharp repairs proved | Disproof: `disproof_theorem4_program5_not_isCoE`. Repairs: `isProgram5Optimal_of_isTwoPlayerNash`, `isProgram5Optimal_of_isTMCoE`, `isMaximinOptimal_of_isProgram5Optimal`, `isTMCoE_of_primalDualLP`, `exists_lp_tmcoe` |
| Theorem 5 (TMCoE vs. 2-player NE) | `main.tex:900-904, 1425-1445` | Converse proved; forward direction refuted; sharp repairs proved | Disproof: `disproof_theorem5_tmcoe_not_twoPlayerNash`. Repairs: `isTMCoE_of_isTwoPlayerNash`, `isMaximinOptimal_of_isTMCoE`, `tmcoe_expectedTeamTotalUtility_eq`, `isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal`, `isCoE_iff_isTwoPlayerNash_of_subsingleton_team` |
| Theorem 6 (TMCoE exchangeability) | `main.tex:922-925, 1446-1456` | Literal statement refuted; sharp repairs proved | Disproof: `disproof_theorem6_tmcoe_not_exchangeable`. Repairs: `isTwoPlayerNash_exchange`, `isTMCoE_exchange_with_twoPlayerNash` |
| Table 5 (Non-exchangeable zero-sum game) | `main.tex:936-949` | Proved | `nonExchangeableGame`, `nonExchangeableGame_isZeroSum`, `nonExchangeableGame_not_hasConsistentConstraints`, `nonExchangeableGame_tmcoe_not_exchangeable` |
| Theorem 7 (Polynomial-time TMCoE computation) | `main.tex:974-978, 1479-1488` | Verified solver & poly-time LP reduction proved | `solveConsistentTMCoE`, `solveConsistentTMCoE_isTMCoE`, `ConsistentZeroSumCode.computableInPolyTime_toZeroSumBimatrix`, `primalDualLPSystem`, `length_primalDualLPSystem`, `computableInPolyTime_consistentToLP`, `isTMCoE_of_primalDualLPSystem_solution`, `primalDualLPSystem_mem_LPFeasibility` |

## Refuted Key Results

Four literal claims in `arXiv:2512.18989v1` do not hold as stated under the paper's standing hypotheses.
All four disproofs are proved unconditionally under standard Lean axioms (`0` `sorry`, `0` megatheorems).
Non-vacuity of the standing hypotheses (`IsZeroSum`, `HasConsistentConstraints`, genuinely heterogeneous
team utilities `u₁ ≠ u₂`, and existence of a TMCoE) is witnessed by
`Papers.arxiv_2512_18989.consistentZeroSum_nonvacuous`.

- **Corollary 2 (`main.tex:682-684, 1236-1248`, `arXiv:2512.18989v1`) —
  exact rational totality and `PPAD` membership for general 3-player zero-sum CoE**: refuted by
  `Papers.arxiv_2512_18989.irrationalCoEGame_coe_irrational`,
  `Papers.arxiv_2512_18989.not_isTotalSearch_threePlayerZeroSumCoE`, and
  `Papers.arxiv_2512_18989.threePlayerZeroSumCoE_notMem_PPAD`. Downstream results not formalized
  (depend on refuted Corollary 2): None — the paper's search reduction
  `Papers.arxiv_2512_18989.ThreePlayerZeroSumCode.bimatrixNash_searchReducible_threePlayerZeroSumCoE`
  and dummy-player `PPAD` membership
  `Papers.arxiv_2512_18989.ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_mem_PPAD` are proved.
- **Theorem 4 (`main.tex:861-865, 1387-1424`, `arXiv:2512.18989v1`) — literal equivalence of
  Program (4) optimal solutions with TMCoEs**: refuted
  by `Papers.arxiv_2512_18989.disproof_theorem4_program5_not_isCoE` (on
  `Papers.arxiv_2512_18989.prog5CounterexampleGame`). Downstream results not formalized (depend on
  refuted Theorem 4): None — Theorem 7 is proved via the verified primal-dual LP / two-player
  zero-sum Nash direction (`Papers.arxiv_2512_18989.isTMCoE_of_primalDualLP` and
  `Papers.arxiv_2512_18989.isTMCoE_of_isTwoPlayerNash`).
- **Theorem 5 (`main.tex:900-904, 1425-1445`, `arXiv:2512.18989v1`) —
  forward direction asserting that every TMCoE is a two-player zero-sum Nash equilibrium**: refuted
  by `Papers.arxiv_2512_18989.disproof_theorem5_tmcoe_not_twoPlayerNash` (on
  `Papers.arxiv_2512_18989.thm5CounterexampleGame`). Downstream results not formalized (depend on
  refuted Theorem 5): None — the converse (`Papers.arxiv_2512_18989.isTMCoE_of_isTwoPlayerNash`),
  maximin optimality and unique minimax value (`Papers.arxiv_2512_18989.isMaximinOptimal_of_isTMCoE`,
  `Papers.arxiv_2512_18989.tmcoe_expectedTeamTotalUtility_eq`), and exact characterization
  `Papers.arxiv_2512_18989.isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal` are proved.
- **Theorem 6 (`main.tex:922-925, 1446-1456`, `arXiv:2512.18989v1`) — literal exchangeability of
  arbitrary TMCoEs**: refuted by
  `Papers.arxiv_2512_18989.disproof_theorem6_tmcoe_not_exchangeable` (on
  `Papers.arxiv_2512_18989.thm6CounterexampleGame`). Downstream results not formalized (depend on
  refuted Theorem 6): None — exchangeability among two-player NEs
  (`Papers.arxiv_2512_18989.isTwoPlayerNash_exchange`) and between any TMCoE and any two-player NE
  (`Papers.arxiv_2512_18989.isTMCoE_exchange_with_twoPlayerNash`) are proved.

## Formalization Notes

### 1. Exact Rationality vs. Irrational CoEs in Corollary 2 (`main.tex:682-684, 1236-1248`)

Theorem 2 constructs a faithful correspondence between Nash equilibria of a two-player general-sum game
and CoEs of a three-player zero-sum adversarial team game with a dummy team player (`|A₁| = 1`),
yielding a polynomial-time search reduction from `BimatrixNash` to `ThreePlayerZeroSumCoE`
(`ThreePlayerZeroSumCode.bimatrixNash_searchReducible_threePlayerZeroSumCoE`). On the dummy-player
subclass `DummyThreePlayerZeroSumCoE`, the correspondence runs in both directions, giving exact
`PPAD` membership (`ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_mem_PPAD`).

For general three-player zero-sum adversarial team games (`|A₁| ≥ 2`), however, the CoE system mixes
a bilinear adversary best-response constraint with team correlated-equilibrium constraints, so exact
equilibria need not be rational. `irrationalCoEGame` is a `2 × 2 × 2` integer-payoff zero-sum
adversarial team game whose unique CoE forces the adversary probability `p = x₃(0)` to satisfy
`3p² + 4p - 1 = 0`, giving `p = (√7 - 2) / 3 ∉ ℚ` (`irrationalCoEGame_coe_irrational`). Consequently,
the exact-rational search problem `ThreePlayerZeroSumCoE` is not total
(`not_isTotalSearch_threePlayerZeroSumCoE`) and does not lie in `PPAD`
(`threePlayerZeroSumCoE_notMem_PPAD`). (Membership in `PPAD` for general three-player games applies to
an approximate `ε`-CoE formulation rather than exact rational CoEs.)

### 2. Consistent-Constraint Zero-Sum Games: Theorems 4, 5, and 6 (`main.tex:847-933, 1387-1456`)

In `main.tex:847-857`, Program (4) maximizes `u_T(x_T, x_n)` subject to `u_T(x_T, x_n) ≤ u_T(x_T, a_n)`
for all `a_n ∈ A_n` and simplex constraints on `(x_T, x_n)`—it constrains `x_n` to be an adversary best
response (`IsAdvBestResponse`), but does *not* constrain `x_n` to be a minimax strategy for the
adversary (the dual constraint `u_T(a_T, x_n) ≤ v` is omitted). Under zero-sum and Eq. (3)
(`HasConsistentConstraints`), the paper's proofs in `main.tex:1387-1456` assume that an optimal
solution `(x_T, x_n)` of Program (4)—or an arbitrary TMCoE—already prevents team deviations and forms a
two-player zero-sum Nash equilibrium. (Note: in Lean identifier names, Program (2) and Program (4) are
named `IsProgram3*` and `IsProgram5*` respectively.)

Three explicit games built from `scaledTeamGame` (with `u₁ = (1/3) u_T`, `u₂ = (2/3) u_T`,
`u₃ = -u_T`, hence zero-sum, consistent by `hasConsistentConstraints_of_pos_ratio`, and genuinely
heterogeneous; joint non-vacuity with an explicit two-player NE TMCoE is witnessed by
`Papers.arxiv_2512_18989.consistentZeroSum_nonvacuous`) show where the literal statements fail:

- **Theorem 4 (`prog5CounterexampleGame`, `2 × 2 × 2`)**: Setting `u_T((0,0), 0) = u_T((0,0), 1) = 1`,
  `u_T((1,0), 1) = 2`, and `0` elsewhere, the profile `(δ_{(0,0)}, δ_1)` is optimal for Program (4)
  (achieving the minimax value `1`), yet player 1 strictly gains by deviating from `0` to `1` against
  `x_n = δ_1` (`u_T((1,0), 1) = 2 > 1`), so `(δ_{(0,0)}, δ_1)` is neither a CoE nor a two-player Nash
  equilibrium (`disproof_theorem4_program5_not_isCoE`).
- **Theorem 5 (`thm5CounterexampleGame`, `2 × 2 × 2`)**: Setting `u_T((0,0), 0) = u_T((0,0), 1) = 1`,
  `u_T((1,1), 1) = 2`, and `0` elsewhere, the profile `(δ_{(0,0)}, δ_1)` is a TMCoE (achieving value
  `1`): every single-player team deviation yields `0 < 1`, so team CE holds even though the joint team
  action `(1,1)` yields `2 > 1` against `x_n = δ_1`. Thus `(δ_{(0,0)}, δ_1)` is a TMCoE that is *not*
  a two-player zero-sum Nash equilibrium (`disproof_theorem5_tmcoe_not_twoPlayerNash`). Notice that
  this requires `|T| ≥ 2`; for a single-player team (`Subsingleton T`), CoE and two-player NE coincide
  (`isCoE_iff_isTwoPlayerNash_of_subsingleton_team`).
- **Theorem 6 (`thm6CounterexampleGame`, `3 × 3 × 2`)**: Setting `u_T((0,0), b) = u_T((1,1), b) = 1`,
  `u_T((0,2), 1) = 2`, and `0` elsewhere, both `(δ_{(0,0)}, δ_0)` and `(δ_{(1,1)}, δ_1)` are TMCoEs
  (achieving value `1`), yet the exchanged profile `(δ_{(0,0)}, δ_1)` fails the team CE constraint
  (player 2 strictly gains `2/3` by deviating from `0` to `2`, since `u_T((0,2), 1) = 2 > 1`) and is
  not even a CoE (`disproof_theorem6_tmcoe_not_exchangeable`).

The positive structure for consistent-constraint zero-sum games holds cleanly and is proved
unconditionally:

- Every two-player zero-sum Nash equilibrium `(x_T, x_n)` is a TMCoE (`isTMCoE_of_isTwoPlayerNash`)
  and optimal for Program (4) (`isProgram5Optimal_of_isTwoPlayerNash`).
- Adding the dual minimax constraint to Program (4) yields a primal-dual LP whose feasible solutions are
  guaranteed to be TMCoEs (`isTMCoE_of_primalDualLP`, `exists_lp_tmcoe`), proving Theorem 7 without
  relying on the false converses.
- Every TMCoE is optimal for Program (4) (`isProgram5Optimal_of_isTMCoE`), its team component `x_T` is
  maximin-optimal (`isMaximinOptimal_of_isTMCoE`), and all TMCoEs share the unique minimax value
  (`tmcoe_expectedTeamTotalUtility_eq`).
- A profile is a two-player zero-sum NE if and only if it is a TMCoE whose adversary strategy `x_n` is
  minimax-optimal (`isTwoPlayerNash_iff_isTMCoE_and_isMinimaxOptimal`), and any TMCoE exchanges with
  any two-player zero-sum NE (`isTMCoE_exchange_with_twoPlayerNash`).

### 3. Corollary 3 Matrix Definition & Variable-Free Formulas (`main.tex:1296-1308`)

In the proof of Corollary 3 (`main.tex:1297-1298`), the first payoff clause writes
`u₁(l₁, l₂) = 1 ∀ l₁, l₂ ∈ L, l₁ ≠ l₂` while the second writes `u₁(l, ¬l) = -2`, and line 1314 verifies
that playing `l_i` against the uniform assignment strategy yields payoff `1`, which requires
`u₁(l_i, l_i) = 1` (the intended condition is `l₁ ≠ ¬l₂`, as in Conitzer–Sandholm). The formalization
uses the intended payoff `1` whenever `l₁ ≠ ¬l₂` and `-2` when `l₁ = ¬l₂` (`satPayoffInt`). In
addition, to handle variable-free CNF formulas uniformly without dividing by `k = 0`, `padCNF` prepends
the tautological clause `[(0, true), (0, false)]`, preserving satisfiability (`padCNF_satisfiable_iff`)
and ensuring `k ≥ 1` (`padCNF_distinctVars_pos`) in polynomial time (`computableInPolyTime_padCNF`).

### 4. Upstream Complexity Pillars (`CslibFrontier`)

- **Corollary 2 (`BimatrixNash` `PPAD`-hardness)**: `CslibFrontier` currently provides
  `BimatrixCode.BimatrixNash_mem_PPAD`, `PPAD`, and `SearchReducible`, but not yet the Chen–Deng–Teng
  `PPAD`-hardness theorem for `BimatrixNash`. We therefore formalize the exact search reductions
  `ThreePlayerZeroSumCode.bimatrixNash_searchReducible_threePlayerZeroSumCoE`,
  `ThreePlayerZeroSumCode.bimatrixNash_searchReducible_dummyThreePlayerZeroSumCoE`,
  `ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_searchReducible_bimatrixNash`, and
  `ThreePlayerZeroSumCode.dummyThreePlayerZeroSumCoE_mem_PPAD` unconditionally.
- **Theorem 7 (`LPFeasibility ∈ P`)**: `CslibFrontier` currently provides `Cslib.Complexity.LPFeasibility`,
  `ComputableInPolyTime`, and the verified rational simplex solver `Cslib.Algorithms.Lean.Simplex.solveGame`,
  but not yet Khachiyan's ellipsoid theorem (`LPFeasibility ∈ P`). We therefore formalize both the
  verified exact rational solver (`solveConsistentTMCoE`, `solveConsistentTMCoE_isTMCoE`) and the
  end-to-end `ComputableInPolyTime` reduction to linear-size `LPFeasibility` systems
  (`computableInPolyTime_consistentToLP`, `isTMCoE_of_primalDualLPSystem_solution`,
  `primalDualLPSystem_mem_LPFeasibility`) unconditionally.

## Upstream Dependencies

- **`Cslib` / `CslibFrontier` Game Theory & Simplex**:
  - `CslibFrontier.GameTheory.Strategic.Payoff`, `Nash`, `Correlated` (`PayoffGame`, `CostGame`,
    `IsMixedStrategy`, `IsMixedNash`, `exists_isMixedNash`, `IsCorrelatedEquilibrium`, `productWeight`)
  - `CslibFrontier.GameTheory.Bimatrix.ZeroSum`, `FNP`, `PPAD` (`BimatrixGame`, `BimatrixCode`,
    `BimatrixNash`, `BimatrixNash_mem_PPAD`, `IsMaximinOptimal`, `IsMinimaxOptimal`,
    `isNash_iff_maximin_minimax`, `exists_minimax_solution`)
  - `CslibFrontier.Algorithms.Lean.Simplex.Minimax` (`Simplex.solveGame`, `Simplex.solveGame_isNash`)
- **`Cslib` / `CslibFrontier` Complexity Theory**:
  - `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses` (`PPAD`, `FNP`, `IsTotalSearch`,
    `SearchReducible`)
  - `CslibFrontier.Computability.Complexity.CookLevin.Completeness` (`CookLevin.SAT_npHard`)
  - `CslibFrontier.Computability.Complexity.Problems.SAT`, `SAT.PolyTime`, `LinearProgramming`
    (`SAT`, `NPHard`, `PolyTimeReducible`, `LPFeasibility`, `LinearInequality`)
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*` (`ComputableInPolyTime`)
  - `CslibFrontier.Logics.Propositional.CNF.ModelCount` (`CNF.distinctVars`)
- **`Mathlib`**:
  - `Mathlib.Topology.Order.Compact`, `Mathlib.Topology.Instances.Real.Lemmas` (compactness of the
    CoE set and existence of TMCoE)
  - `Mathlib.NumberTheory.Real.Irrational` (`irrational_sqrt_ofNat_iff` for `√7 ∉ ℚ`)
  - `Mathlib.Algebra.BigOperators.*`, `Mathlib.Data.Fin.VecNotation`
