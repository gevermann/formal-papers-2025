# Algorithms for Dynamic Computational Geometry with Applications

Lean 4 formalization of Laurence Boxer, *"Algorithms for Dynamic Computational Geometry with Applications"* (`arXiv:2509.21681`). All compiled definitions, lemmas, theorems, corollaries, examples, remarks, and algorithms in `main.tex` are formalized under `namespace Papers.arxiv_2509_21681` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including compiling counterexamples and sharp repairs for four literal statements in the source preprint (detailed in [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Algorithms for Dynamic Computational Geometry with Applications*
- **Author(s)**: Laurence Boxer
- **Copyright**: Copyright © 2025 Laurence Boxer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.21681 (`arXiv:2509.21681`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2509_21681` | Top-level re-export umbrella (`Papers/arxiv_2509_21681.lean`) |
| `Papers.arxiv_2509_21681.Piecewise` | §2.2–§2.3: Weierstrass approximation, elliptic motion, pieces, switchpoints, Remark 2.3, Lemma 2.4 counterexample and Baire-category repair |
| `Papers.arxiv_2509_21681.PolyPartition` | Compressed piecewise-polynomial partitions on `[0, M]` and `TimeM ℕ` compression |
| `Papers.arxiv_2509_21681.AbsValue` | §5.1: Lemma 5.1, Corollary 5.2, Example 5.3, Lemma 5.4, Algorithm 5.5 |
| `Papers.arxiv_2509_21681.Combine` | §5.1–§5.2: Lemma 5.6, two-pointer Algorithm 5.10, sharp repairs of Theorem 5.9, Corollary 5.11 |
| `Papers.arxiv_2509_21681.CombineCounterexamples` | Compiling counterexamples to the literal bounds and non-polynomial generality of Theorem 5.9 |
| `Papers.arxiv_2509_21681.TooCloseFar` | §2.1 `MovingPointSystem` (`PiLp 1`, `EuclideanSpace`), first-crossing IVT lemmas, §3 Too Close (literal counterexample, repaired algorithm, Theorem 3.2 `Θ(n)` + `Cslib.Query.LowerBound`), §4 Too Far |
| `Papers.arxiv_2509_21681.ThreeAligned` | §5.1–§5.2: Corollaries 5.7–5.8, Remark 5.12, approximate collinearity trichotomy & `3ds` bound, Lemma 5.13, Remark 5.14, Algorithm 5.15 (literal `t = 0` counterexample, repaired algorithms, `Θ(n²)` + pair-oracle lower bound + `d = 1` scope), and joint non-vacuity witness |

## Formalized Statements

All compiled definitions and claims in `main.tex` (excluding the four `\begin{comment}...\end{comment}` blocks omitted from the compiled PDF) map 1:1 to declarations in `namespace Papers.arxiv_2509_21681`:

| Source item (`main.tex` line) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §2.1 `motionAssumps` (L84–104) | `MovingPointSystem`, `evalManhattan`, `evalEuclidean`, `dist_evalManhattan_eq_sum`, `euclidDistSqPoly`, `natDegree_euclidDistSqPoly_le` | Faithful |
| §2.2 `circMotion` (L105–143) | `approx_continuous_by_polynomial`, `ellipticMotion`, `approx_ellipticMotion_by_polynomials` | Faithful |
| Def. 2.1 `pieceDef` (L208–221) | `Piece`, `IsPiecewiseBasedOn`, `IsPiece`, `pieces` | Faithful |
| Def. 2.2 `switchPieceDef` (L223–235) | `IsSwitchpoint`, `switchpoints` | Faithful |
| Rem. 2.3 `switchInterior` (L241–244) | `switchpoint_mem_Ioo` | Faithful |
| Lem. 2.4 `switchPtsAndPieces` (L246–255) | `switchPtsAndPieces_counterexample`, `switchpoints_iff_pieces`, `pieces_ncard_eq_switchpoints_ncard_add_one` | Repaired (see Notes) |
| §3 Eq. `danger` & IVT (L312–338) | `IsTooCloseAt`, `firstLeTime`, `firstLeTime_spec`, `firstLeTime_eq_boundary_of_gt_zero` | Faithful |
| Alg. 3.1 `tooCloseAlg` (L340–385) | `tooCloseAlgLiteral`, `tooCloseAlg_literal_counterexample`, `tooCloseAlg`, `tooCloseAlg_correct` | Repaired (see Notes) |
| Thm. 3.2 `tooCloseTHm` (L387–406) | `tooCloseAlg_time_isTheta`, `tooCloseQueryProg`, `tooCloseQueryProg_correct`, `tooCloseQueryProg_upperBound`, `tooClose_query_lowerBound` | Faithful |
| §4 "Too Far" (L408–421) | `IsTooFarAt`, `firstGeTime_eq_boundary_of_lt_zero`, `tooFarAlg`, `tooFarAlg_correct`, `tooFarAlg_time_isTheta`, `tooFarQueryProg_upperBound`, `tooFar_query_lowerBound` | Faithful |
| Lem. 5.1 `signOfFunction` (L461–490) | `abs_eq_on_Icc_of_ne_zero_Ioo`, `signOfFunctionAlg`, `signOfFunctionAlg_time`, `signOfFunctionAlg_correct` | Faithful |
| Cor. 5.2 `signSwitch` (L492–501) | `switchpoint_abs_eq_zero` | Faithful |
| Ex. 5.3 `notAllPtsOfEquality` (L525–534) | `example_notAllPtsOfEquality` | Faithful |
| Lem. 5.4 `absValueLem` (L505–522) | `absValueLem_const_nonneg`, `absValueLem_const_neg`, `absValueLem_poly`, `absValueLem_nonconst` | Faithful |
| Alg. 5.5 `absValueAlg` (L538–596) | `absValueAlg`, `absValueAlg_time_le`, `absValueAlg_correct` | Faithful |
| Lem. 5.6 `notPieceBd` (L598–622) | `notPieceBd_op`, `lemma_notPieceBd` | Faithful |
| Cor. 5.7 `multidim-zeroes` (L624–642) | `manhattanNorm`, `manhattanNorm_eq_norm`, `manhattanNormPiecesAlg`, `corollary_multidim_zeroes` | Faithful |
| Cor. 5.8 `piecesOfDistFunct` (L644–663) | `manhattanDist`, `manhattanDist_eq_manhattanNorm`, `corollary_piecesOfDistFunct` | Faithful |
| Thm. 5.9 `combine` (L677–748) | `theorem_combine_counterexample_basis_card`, `theorem_combine_counterexample_linear_beats_ks`, `theorem_combine_counterexample_nonpoly`, `theorem_combine_repaired`, `theorem_combine_basis_bound` | Repaired (see Notes) |
| Alg. 5.10 `combineAlg` (L722–743) | `mergePolyPartitionsAux`, `combineAlg`, `combineAlg_spec`, `combineAlg_time_isTheta` | Repaired (see Notes) |
| Cor. 5.11 `combine3` (L750–771) | `combine3Alg`, `corollary_combine3` | Faithful |
| Rem. 5.12 `distSwitches` (L776–792) | `corollary_piecesOfDistFunct` | Faithful |
| §5.2 Eqs. (3)–(5) (L794–833) | `collinExcess`, `collinExcess_nonneg`, `IsApproxCollinearCentered`, `approxCollinear_trichotomy`, `approxCollinear_any_trichotomy`, `collinExcess_pieces_bound` | Faithful |
| Lem. 5.13 `pieceExtrema` (L838–845) | `lemma_pieceExtrema` | Faithful |
| Rem. 5.14 `whatsCentered` (L847–864) | `IsApproxCollinear`, `minCollinExcess`, `threeAlignedCenteredAlg`, `threeAlignedCenteredAlg_correct`, `threeAlignedCenteredAlg_time_isTheta` | Faithful |
| Alg. 5.15 `3alignedAlg` (L866–915) | `threeAlignedAlg_literal_t0_counterexample`, `threeAlignedAlg`, `threeAlignedAlg_correct`, `threeAlignedAlg_time_isTheta`, `threeAlignedQueryProg_correct`, `threeAlignedQueryProg_upperBound`, `threeAligned_pair_query_lowerBound`, `threeAligned_dim1_always_collinear` | Repaired (see Notes) |
| Joint non-vacuity witness | `joint_movingPointSystem_witness` | Witness |

## Formalization Notes

During formalization of `arXiv:2509.21681`, four literal statements in the compiled source (`main.tex`) were found to require mild sharpening to hold unconditionally. In each case, we provide both a compiling counterexample to the literal formulation under all standing hypotheses and a sharp repaired theorem/algorithm supporting all downstream results:

1. **Lemma 2.4 (`switchPtsAndPieces`, `main.tex:246-250`, `arXiv:2509.21681`)**:
   - *Observation*: The literal statement omits a non-overlap hypothesis on the basis family (and reuses the letter `s` for both the basis size and the number of switchpoints). For arbitrary distinct continuous functions that can agree on nontrivial subintervals, a continuous function can have more than `switchpoints + 1` maximal pieces.
   - *Counterexample*: `Papers.arxiv_2509_21681.switchPtsAndPieces_counterexample` exhibits two distinct continuous functions `f₁ = 0` and `f₂` on `[0, 5]` agreeing on `[1, 2]` and `[3, 4]`, for which `h = f₂` has `3` maximal pieces and `0` switchpoints.
   - *Repair*: `Papers.arxiv_2509_21681.switchpoints_iff_pieces` and `Papers.arxiv_2509_21681.pieces_ncard_eq_switchpoints_ncard_add_one` establish the exact equivalence (for arbitrary basis size and `0 < M`) under `PairwiseNoIntervalOverlap M F`, which holds automatically for all polynomial families (`pairwiseNoIntervalOverlap_poly`) and for any family whose distinct members have finite graph intersections (`pairwiseNoIntervalOverlap_of_finite_inter`).

2. **Algorithm 3.1 (`tooCloseAlg`, `main.tex:358-363`, `arXiv:2509.21681`)**:
   - *Observation*: In step 2(c), when `|S_j(0)| ≤ d_j`, the pseudocode executes `minTime := 0; earliestIndices := earliestIndices ∪ {j}` without resetting `earliestIndices` to `{j}` when `minTime` was previously positive.
   - *Counterexample*: `Papers.arxiv_2509_21681.tooCloseAlg_literal_counterexample` constructs `n = 3` objects on `[0, 1]` with `g = 1/2`, `f₀(t) = 0`, `f₁(t) = 1 - t` (safe at `t = 0`, first too close at `t = 1/2`), and `f₂(t) = 0` (too close at `t = 0`): `tooCloseAlgLiteral` returns `(0, {1, 2})` instead of `(0, {2})`.
   - *Repair*: `Papers.arxiv_2509_21681.tooCloseAlg` (via `updateEarliestStep`) clears `earliestIndices` whenever a strictly earlier time (including `0`) is discovered, preserving exact correctness (`tooCloseAlg_correct`) and optimal `Θ(n)` sequential/query complexity (`tooCloseAlg_time_isTheta`, `tooClose_query_lowerBound`).

3. **Theorem 5.9 (`combine`, `main.tex:677-698`) and Algorithm 5.10 (`combineAlg`, `main.tex:722-743`, `arXiv:2509.21681`)**:
   - *Observation*: The theorem statement bounds the switchpoints of `F ± G` and `F · G` by `k + m` where `k = |ℱ|` and `m = |𝒢|` are the basis cardinalities (while the proof bounds them by `(k + m) * s`), omits the pairwise finite-intersection condition on the combined basis `{f_i ∘ g_j}`, and Algorithm 5.10 iterates over all pairs of pieces `(𝒫, 𝒬)` (`O(|𝒫| · |𝒬|)`).
   - *Counterexamples*:
     - `Papers.arxiv_2509_21681.theorem_combine_counterexample_basis_card`: with `M = 5`, `k = 2` (`ℱ = {0, (X - 1)(X - 2)(X - 3)(X - 4)}`), `m = 1` (`𝒢 = {1}`), and pairwise intersection bound `s = 4`, `F(t) = max 0 (p₂(t))` and `G(t) = 1` yield `4` switchpoints for all three of `F + G`, `F - G`, and `F * G`, strictly exceeding `k + m = 3`.
     - `Papers.arxiv_2509_21681.theorem_combine_counterexample_linear_beats_ks`: even for linear polynomials (`s = 1`), `k = 5` lines in `ℱ` and `m = 1` constant line in `𝒢` on `[0, 8]` yield continuous piecewise-linear `F` and constant `G` for which `F + G`, `F - G`, and `F * G` each have `7` switchpoints, strictly exceeding both `k + m = 6` and `(k + m) * s = 6`.
     - `Papers.arxiv_2509_21681.theorem_combine_counterexample_nonpoly`: for four non-polynomial continuous functions `{f₁, f₂, g₁, g₂}` on `[0, 2]` whose distinct pairs intersect in at most `1` point, `F = f₂` and `G = g₁` each have `0` switchpoints, yet `F - G` has two distinct maximal pieces `⟨f₂ - g₁, 0, 2⟩` and `⟨f₁ - g₂, 0, 1⟩` because `f₂ - g₁` and `f₁ - g₂` coincide identically on `[0, 1]`.
   - *Repairs*:
     - **Sharp Repair A (switchpoint-count parameterization)**: `Papers.arxiv_2509_21681.theorem_combine_repaired` proves that if piecewise polynomial `F` and `G` have `k` and `m` switchpoints respectively, then `F + G`, `F - G`, and `F * G` have at most `k + m` switchpoints and at most `k + m + 1` pieces, computed by the two-pointer merge `combineAlg` in `Θ(k + m + 1)` time (`combineAlg_time_isTheta`).
     - **Sharp Repair B (basis-cardinality parameterization)**: `Papers.arxiv_2509_21681.theorem_combine_basis_bound` proves the sharp basis-size bound `(k.choose 2 + m.choose 2) * s` switchpoints and `(k.choose 2 + m.choose 2) * s + 1` pieces for finite polynomial bases `|ℱ| = k`, `|𝒢| = m` with pairwise `≤ s` intersections.

4. **Algorithm 5.15 (`3alignedAlg`, `main.tex:866-915`, `arXiv:2509.21681`)**:
   - *Observation (a) (`t = 0` check)*: Line 873 tests `t = 0` using only equation (`useForTime0`), which checks whether `q₁` is the middle point (plus line 885 checking zero pairwise distances), whereas lines 887–892 and Remark 5.14 (`whatsCentered`) check all three middle-point orderings for `t > 0`.
   - *Counterexample*: `Papers.arxiv_2509_21681.threeAlignedAlg_literal_t0_counterexample` constructs `q₀(t) = (0, 0)`, `q₁(t) = (1, t)`, `q₂(t) = (2, 0)` on `[0, 2]` with `ε = 1/2`: `q₁(0)` lies exactly between `q₀(0)` and `q₂(0)` (so `t = 0` is the true earliest time), yet `literalThreeAlignedTime0Check` fails at `t = 0` and the first candidate root in lines 887–892 occurs at `t = 1/4`.
   - *Repair*: `Papers.arxiv_2509_21681.threeAlignedAlg` checks all three middle-point orderings uniformly at `t = 0` and on `(0, M]` (`threeAlignedAlg_correct`), while `Papers.arxiv_2509_21681.threeAlignedCenteredAlg` implements Remark 5.14's `q₀`-centered variant.
   - *Observation (b) (`Ω(n²)` optimality scope)*: The `Ω(n²)` lower bound (`main.tex:912-914`) holds in the pair-oracle model (`Papers.arxiv_2509_21681.threeAligned_pair_query_lowerBound`, matching `(n - 1).choose 2` queries in `threeAlignedQueryProg_upperBound`). For unrestricted algorithms reading coordinates directly in dimension `d = 1`, `Papers.arxiv_2509_21681.threeAligned_dim1_always_collinear` shows that every triple has zero minimum collinearity excess, so the earliest time is identically `0` for `n ≥ 3` and `ε ≥ 0`.

Minor typographical slips in `main.tex` (such as `min{q_1, q_j}` for `min{g_1, g_j}` at L330/353, `S_j(t) = d_j` for `|S_j(t)| = d_j` at L364, `[0,M]^d → ℝ` for `[0,M] → ℝ^d` at L626, `k=1..n` for `k=1..d` at L649, `1 ≤ i ≤ k` for `1 ≤ i ≤ a` at L761, and `f_J`/`f_k`/`f_u` at L819/826–827) are resolved transparently to the mathematically intended forms.
