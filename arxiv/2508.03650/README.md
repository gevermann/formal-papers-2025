# Notes and Computations on Forbidden Differences (`arXiv:2508.03650`)

## Formalization Notes

All references below are to the compiled LaTeX source `ForbiddenDifferencesPaper4.tex` (`arXiv:2508.03650`).

1. **Section 2 (Preliminaries), Definition 2.2 — congruence characterization of local intersectivity**
   - **Location**: `ForbiddenDifferencesPaper4.tex`, lines 121–122 (`Definition 2.2`).
   - **Issue**: The paper defines $X \subseteq \mathbb{Z}$ to be locally intersective if $X$ contains a nonzero multiple of every positive integer, and states that this is equivalent to $x - y \equiv z \pmod{m}$ being solvable with distinct $x, y \in A$ and $z \in X$ for every infinite $A \subseteq \mathbb{N}$ and every $m \in \mathbb{N}$. When $0 \in X$, any infinite $A \subseteq \mathbb{N}$ contains two distinct elements $x \equiv y \pmod{m}$ by the pigeonhole principle, solving $x - y \equiv 0 \pmod{m}$ with $z = 0 \in X$ even if $X$ contains no nonzero multiple of $m$.
   - **Lean counterexample & repair** (`Papers/arxiv_2508_03650/LocalIntersectivity.lean`):
     - Counterexample: `not_isLocallyIntersective_singleton_zero` and `congr_solvable_singleton_zero` show that $X = \{0\}$ satisfies the unguarded congruence condition for every infinite $A \subseteq \mathbb{N}$ and $m > 0$, while failing local intersectivity.
     - Repair: `isLocallyIntersective_iff_congr_ne_zero` requires $z \neq 0$ in the congruence witness (and `isLocallyIntersective_iff_congr_of_zero_notMem` recovers the stated equivalence whenever $0 \notin X$).

2. **Section 2 (Preliminaries), Conjecture 2.3 and following remark — zero in $X_m$**
   - **Location**: `ForbiddenDifferencesPaper4.tex`, lines 130–132 (`Conjecture 2.3` / `\label{locconj}`).
   - **Issue**: The conjecture defines $d_X(m) = \max\{|A| : A \subseteq \mathbb{Z}/m\mathbb{Z},\ (A - A) \cap X_m = \emptyset\}$, where $X_m$ is the set of residue classes modulo $m$ intersecting $X$. Whenever $0 \in X$, we have $0 \bmod m \in X_m$ for every $m \ge 1$, so every nonempty $A \subseteq \mathbb{Z}/m\mathbb{Z}$ contains $a - a = 0 \in X_m$, forcing $d_X(m) = 0$ for all $m \ge 1$ and $\sup_m d_X(m)/m = 0$. For the nonzero polynomial $h(x) = x - 2 \in \mathbb{Z}[x]$ and $X = h(\mathcal{P}) = \mathcal{P} - 2$, we have $0 = 2 - 2 \in X$ while $X \cap 4\mathbb{Z} = \{0\}$, so $\mu(X) \ge 1/4 > 0 = \sup_m d_X(m)/m$ and $X$ is not locally intersective despite $d_X(m) = 0$ for all $m$.
   - **Lean counterexample & repair** (`Papers/arxiv_2508_03650/LocalIntersectivity.lean`):
     - Counterexample: `localAvoidanceMax_primeSubTwo_eq_zero`, `not_isLocallyIntersective_primeSubTwo`, `quarter_le_intersectivityMeasure_primeSubTwo`, and `not_localAvoidanceConjectureUnguarded` disprove `LocalAvoidanceConjectureUnguarded` via $h(x) = x - 2$ and $X = \mathcal{P} - 2$.
     - Repair: `modClassImageNonzero` and `localAvoidanceMaxRepaired` define $X_m$ as the image of $X \setminus \{0\}$ modulo $m$, yielding the repaired equivalence `isLocallyIntersective_iff_forall_localAvoidanceMaxRepaired_eq_zero` and statement `LocalAvoidanceConjecture`.

3. **Section 3 (Exact formulas and estimates), compatibility remark for $S + 3$**
   - **Location**: `ForbiddenDifferencesPaper4.tex`, line 152 (paragraph between Theorem 1.2 and Theorem 1.3).
   - **Issue**: To illustrate the compatibility of Theorem 1.3 ($D(S + 1, N) = \lceil N / 3 \rceil + (1_E + 1_{\{9, 24\}})(N)$, giving $\mu(S + 1) = 1/3$) with Conjecture 2.3, the text writes $h(x) = x^2 + 3$, $d_{S+3}(3) = 1$, and states that the formula proven below establishes equality $\mu(S + 3) = 1/3$. In fact, Theorem 1.3 concerns $S + 1$ ($h(x) = x^2 + 1$), which has no multiples of $3$ and satisfies $d_{S+1}(3) = 1$ and $\mu(S + 1) = 1/3$, whereas $S + 3$ contains $3^2 + 3 = 12 \in 3\mathbb{Z} \setminus \{0\}$ so $d_{S+3}(3) = 0$.
   - **Lean witness & repair** (`Papers/arxiv_2508_03650/Compatibility.lean` and `Papers/arxiv_2508_03650/LocalIntersectivity.lean`):
     - `posSquareSet_add_three_intersects_two_three_four` exhibits $12 \in (S + 3) \cap 3\mathbb{Z} \setminus \{0\}$ and `localAvoidanceMax_posSquareSet_add_three_three` verifies $d_{S+3}(3) = 0$.
     - `localAvoidanceMax_posSquareSet_add_one_three`, `iSup_localAvoidanceMax_posSquareSet_add_one_div`, and `iSup_localAvoidanceMaxRepaired_posSquareSet_add_one_div` verify $d_{S+1}(3) = 1$ and $\sup_m d_{S+1}(m)/m = 1/3 = \mu(S + 1)$.

4. **Section 3 (Exact formulas and estimates), proof of Theorem 1.3 — modulo-$15$ residue $k = 8$**
   - **Location**: `ForbiddenDifferencesPaper4.tex`, line 154 (`\begin{proof}[Proof of Theorem \ref{sform}]`).
   - **Issue**: For $N > 42$, the proof partitions $[N]$ using $k \in \{0, 1, 32, 33, 4, 35, 36, 7, 8, 39, 40, 41, 42, 13, 14\}$ with $k \equiv N \pmod{15}$ and applies $D(S + 1, 15) = 5$ and subadditivity to obtain $D(S + 1, N) \le \lceil N / 3 \rceil$. Because $8 \in E$, we have $D(S + 1, 8) = 4$, so $q \cdot D(S + 1, 15) + D(S + 1, 8) = 5q + 4 = \lceil (15q + 8)/3 \rceil + 1 > \lceil (15q + 8)/3 \rceil$.
   - **Lean counterexample & repair** (`Papers/arxiv_2508_03650/SquareShiftOne.lean`):
     - Counterexample: `forbidDiffMax_posSquareSet_add_one_eight` (`= 4`) and `not_subadditive_mod_fifteen_at_eight` show $q \cdot D(S + 1, 15) + D(S + 1, 8) > \lceil (15q + 8)/3 \rceil$ for every $q : \mathbb{N}$.
     - Repair: Replacing $k = 8$ with $k = 38 \equiv 8 \pmod{15}$ (`forbidDiffMax_posSquareSet_add_one_thirtyEight`, proving $D(S + 1, 38) = 13 = \lceil 38 / 3 \rceil$) completes the proof of `forbidDiffMax_posSquareSet_add_one` for all $N > 42$.

5. **Section 3 (Exact formulas and estimates), Theorem 3.2 — boundary case $N = 1$**
   - **Location**: `ForbiddenDifferencesPaper4.tex`, lines 158–164 (`\begin{theorem}\label{Sp2}` and its proof).
   - **Issue**: Both the strict inequality $D(S + 2, N) > \lceil N / 4 \rceil$ (unless $N = 4k^2 + 5$) and the explicit piecewise lower bound in Theorem 3.2 are stated for all $N \in \mathbb{N}$ ($\ge 1$). At $N = 1$, $1$ is not of the form $4k^2 + 5$, $\lceil 1 / 4 \rceil = 1$, and $4j - 6 = -2 \notin S + 2$, so the piecewise lower bound gives $2$, whereas $D(S + 2, 1) = 1$ (and in the proof, the construction $A' = \{1\} \cup \{4j - 5\}$ at $j = 1$ produces $4j - 5 = -1 \notin [1]$).
   - **Lean counterexample & repair** (`Papers/arxiv_2508_03650/SquareShiftTwo.lean`):
     - Counterexample: `forbidDiffMax_posSquareSet_add_two_one`, `not_ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two_one`, and `sp2_piecewise_fails_at_one` show that both claims fail at $N = 1$.
     - Repair: `sp2LowerBound_le_forbidDiffMax` and `ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two` prove both statements for all $N \ge 2$.

## Source & Attribution

- **Title**: *Notes and computations on forbidden differences*
- **Author(s)**: Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard, Andrew Lott, Alex Rice
- **Copyright**: Copyright © 2025 Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard, Andrew Lott, Alex Rice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03650 (`arXiv:2508.03650`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Christian Dean, Haley Havard, Elizabeth Hawkins, Patch Heard, Andrew Lott, and Alex Rice, *Notes and computations on forbidden differences* (`arXiv:2508.03650`, source file `ForbiddenDifferencesPaper4.tex`). All formalized declarations live in `namespace Papers.arxiv_2508_03650` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized vs. External Scope

- **Fully formalized unconditionally under standard Lean axioms**:
  - Definitions of `X`-sets (`IsDiffFreeSet`, `IsNatDiffFree`, `IsDiffFreeFinset`), the finitary extremal counting function `D(X, N)` (`forbidDiffMax`), natural density (`HasNaturalDensity`), and Ruzsa's intersectivity measure `μ(X)` (`intersectivityMeasure`).
  - Ruzsa's limit and realization theorem (`D(X, N) / N → μ(X)` and existence of an `X`-set `A ⊆ ℕ` with `upperNaturalDensity A = μ(X)`).
  - Local intersectivity (`IsLocallyIntersective`), congruence characterizations, the implication `μ(X) = 0 → IsLocallyIntersective X`, the irrational equidistribution counterexample to the converse (`α > 5`, witnessed by `6√2`, including `δ(X) = 2 / α`), local intersectivity of factorial and Fibonacci difference sets (non-intersectivity of lacunary sequences is an external citation `\cite{peres}`), local intersectivity of `ℙ ± 1` (via Dirichlet's theorem) and failure for `ℙ + k` (`k ∉ {-1, 1}`), modular avoidance `d_X(m)` (`localAvoidanceMax` and repaired `localAvoidanceMaxRepaired`), and the local avoidance conjecture statement (`LocalAvoidanceConjecture`).
  - Subadditivity (`forbidDiffMax_add_le`), exact formula `D(ℙ, N) = ⌈N / 4⌉ + 1_E(N)` and `μ(ℙ) = 1 / 4`, exact formula `D(S + 1, N) = ⌈N / 3⌉ + (1_E + 1_{9, 24})(N)` and `μ(S + 1) = 1 / 3`, repaired lower bounds on `D(S + 2, N)` for `N ≥ 2` and `38 ≤ D(S + 2, 149)`, and `1 / 4 ≤ μ(S + 3)` with `d_{S+3}(8) = 2` and `d_{S+3}(3) = 0`.
  - Graph-theoretic maximum-clique formulation (`forbidDiffGraph`), `ZeroNeighborhoodGraph` reduction, `MaxCliqueCascade` correctness and strict descent, kernel-verified small-range exact values (`D(S, 12) = 5`, `D(ℙ - 1, 12) = 4`, `D(S + 1, N)` for `N ≤ 42`), difference-freeness and lower bounds for the paper's highlighted witness sets in `[269]` (`|A| = 54`, `54 ≤ D(S, n)` for `n ≥ 269`) and `[302]` (`|A| = 24`, `24 ≤ D(ℙ - 1, n)` for `n ≥ 302`), and greedy coloring lower bounds.
- **Not exhaustively re-executed / survey-only**:
  - The full computational tables in Section 4 (`D(S, N)` for `N ≤ 300`, `D(ℙ - 1, N)` for `N ≤ 500`, and Section 3's remark `D(S + 2, N)` for `51 ≤ N ≤ 150`, computed externally via the C++ `MaxCliqueDyn` solver) — including upper-bound optimality claims `D(S, 282) ≤ 54`, `D(ℙ - 1, 488) ≤ 24`, and `D(S + 2, 149) ≤ 38` — are not exhaustively re-executed inside Lean's kernel, though the reduction algorithms, representative small exact values (`N = 12` and `N ≤ 42`), and difference-freeness/lower bounds for the highlighted witness sets are verified.
  - External literature citations — non-intersectivity of finite unions of lacunary sequences (Peres–Schlag `\cite{peres}`) and the survey bounds in Section 5 (`Tables 3–5`, citing Furstenberg, Sárközy, Pintz–Steiger–Szemerédi, Bloom–Maynard, Green–Sawhney, Ruzsa, Lewko, Lucier, Ruzsa–Sanders, Wang, Green, Kamae–Mendès France, Balog–Pelikán–Pintz–Szemerédi, Slijepčević, Li–Pan, Hamel–Lyall–Rice, Rice, Younis, Doyle–Rice, and Arala) — are not re-proved here, except for the greedy lower bound (`D(X, N) ≥ (N - 1) / (|X ∩ [N]| + 1)`).

## Paper-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
| --- | --- | --- |
| Sec. 1 (`intro`): `D(X, N)`, `μ(X)`, `X`-sets, `ℙ`, `S`, `X + k` | [`Defs.lean`](Papers/arxiv_2508_03650/Defs.lean) | `IsDiffFreeSet`, `IsNatDiffFree`, `IsDiffFreeFinset`, `forbidDiffMax`, `intersectivityMeasure`, `IsIntersective`, `primeSet`, `posSquareSet`, `shiftSet` |
| Sec. 2 (`prelim`): Theorem 2.1 (`D(X, N) / N → μ(X)` and realization) | [`RuzsaMeasure.lean`](Papers/arxiv_2508_03650/RuzsaMeasure.lean) | `forbidDensityLimsup`, `tendsto_forbidDiffMax_div`, `exists_natDiffFree_upperNaturalDensity_eq`, `isIntersective_iff_tendsto_zero` |
| Sec. 2 (`prelim`): Definition 2.2, counterexamples, Conjecture 2.3 | [`LocalIntersectivity.lean`](Papers/arxiv_2508_03650/LocalIntersectivity.lean) | `IsLocallyIntersective`, `isLocallyIntersective_of_isIntersective`, `exists_locallyIntersective_not_intersective`, `isLocallyIntersective_factorialDiffSet`, `localAvoidanceMaxRepaired`, `LocalAvoidanceConjecture`, `quarter_le_intersectivityMeasure_posSquareSet_add_three` |
| Sec. 2 (`prelim`, `ℙ ± 1`, Fib, `2/α`) & Sec. 3 (`forms`, compatibility) | [`Compatibility.lean`](Papers/arxiv_2508_03650/Compatibility.lean) | `isLocallyIntersective_primeSubOne`, `isLocallyIntersective_primeAddOne`, `not_isLocallyIntersective_primeShift`, `hasNaturalDensity_irrationalTargetSet`, `fibonacciDiffSet`, `isLocallyIntersective_fibonacciDiffSet`, `localAvoidanceMax_primeSet_four`, `iSup_localAvoidanceMaxRepaired_primeSet_div`, `localAvoidanceMax_posSquareSet_add_one_three`, `iSup_localAvoidanceMaxRepaired_posSquareSet_add_one_div`, `localAvoidanceMax_posSquareSet_add_three_three`, `localAvoidanceMax_posSquareSet_add_three_eight` |
| Sec. 3 (`forms`): Lemma 3.1 (`tinv`) | [`Defs.lean`](Papers/arxiv_2508_03650/Defs.lean) | `forbidDiffMax_add_le`, `forbidDiffMax_mul_add_le` |
| Sec. 3 (`forms`): Theorem 1.2 (`pform`, `D(ℙ, N)`) | [`PrimeFormula.lean`](Papers/arxiv_2508_03650/PrimeFormula.lean) | `primeExceptSet`, `primeFormula`, `forbidDiffMax_primeSet_eq_primeFormula`, `forbidDiffMax_primeSet` |
| Bitmask clique-cover & branch-and-bound certificate verifier | [`CliqueCertificate.lean`](Papers/arxiv_2508_03650/CliqueCertificate.lean) | `UBCert`, `maskFromDiffs`, `initMask`, `isCliqueMask`, `checkUBCert`, `card_le_of_checkUBCert` |
| Sec. 3 (`forms`): Theorem 1.3 (`sform`, `D(S + 1, N)`), `μ(ℙ)`, `μ(S + 1)` | [`SquareShiftOne.lean`](Papers/arxiv_2508_03650/SquareShiftOne.lean) | `sqPlusOneExceptSet`, `sqPlusOneDoubleSet`, `sqPlusOneFormula`, `forbidDiffMax_posSquareSet_add_one`, `intersectivityMeasure_primeSet`, `intersectivityMeasure_posSquareSet_add_one` |
| Sec. 3 (`forms`): Theorem 3.2 (`Sp2`, `D(S + 2, N)` for `N ≥ 2`) | [`SquareShiftTwo.lean`](Papers/arxiv_2508_03650/SquareShiftTwo.lean) | `sp2LowerBound`, `sp2LowerBound_le_forbidDiffMax`, `ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two`, `thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149` |
| Sec. 4 (`compsec`) & Sec. 5 (`kbs`, Table 5 greedy bound) | [`CliqueCascade.lean`](Papers/arxiv_2508_03650/CliqueCascade.lean) | `forbidDiffGraph`, `zeroNeighborhoodGraph`, `forbidDiffMax_eq_one_add_cliqueNum_zeroNeighborhoodGraph`, `forbidDiffMax_eq_of_isMaximumClique_zeroNeighborhoodGraph`, `sqOptimal269`, `pm1Optimal302`, `forbidDiffMax_posSquareSet_twelve`, `forbidDiffMax_primeSubOne_twelve`, `greedy_forbidDiffMax_le` |
| Top-level umbrella export | [`../arxiv-2508.03650.lean`](Papers/arxiv_2508_03650/) | Re-exports all modules above |
