# Formalization of *A simpler QPTAS for scheduling jobs with precedence constraints* (`arXiv:2501.09091`)

## Source & Attribution

- **Title**: *A simpler QPTAS for scheduling jobs with precedence constraints*
- **Author(s)**: Syamantak Das, Andreas Wiese
- **Copyright**: Copyright © 2025 Syamantak Das, Andreas Wiese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09091 (`arXiv:2501.09091`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Syamantak Das and Andreas Wiese's quasipolynomial-time approximation scheme (QPTAS) for scheduling unit-time jobs with precedence constraints on $m$ identical parallel machines ($P\,m \mid \text{prec}, p_j = 1 \mid C_{\max}$) from `arXiv:2501.09091`. All definitions, algorithms, main results (**Lemmas 1–9**, **Proposition 1**, and **Theorem 1**), and source formalization notes are proved unconditionally under standard Lean axioms with zero `sorry`s in `namespace Papers.arxiv_2501_09091`.

Section 2's exact recursive job-guessing and Earliest-Deadline-First (EDF) algorithm (`solveRec` / `solveFixedT`) and the full QPTAS wrapper (`qptasSchedule`) are formalized verbatim and proved to achieve both the $(1 + 6\varepsilon)T$ fixed-horizon makespan bound (**Lemma 9**) and the $(1 + \varepsilon)\,\mathrm{OPT}$ approximation ratio with $n^{(\log_2 n)^{O(m/\varepsilon)}}$ runtime (**Lemma 1** and **Theorem 1**). Because the literal Section 3.2–3.3 intermediate analysis admits counterexamples to Proposition 1, Lemma 7, and Lemma 8 (documented below with compiling counterexamples in `SourceNotes.lean`), the proof of **Lemma 9** and **Theorem 1** uses a repaired dyadic fixed-point and boundary-closure analysis (`BinaryFixedPoint.lean` and `RepairedAnalysis.lean`) that analyzes Section 2's exact unchanged algorithm `solveFixedT`.

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and results:

- `CslibFrontier.Algorithms.Lean.Scheduling.Precedence` (re-exporting `Cslib.Algorithms.Lean.Scheduling.Precedence`): `IsFeasible`, `makespan`, `running`, `mem_running`, `le_makespan`, and `makespan_le_iff`, specialized to unit processing times (`unitProc := fun _ => 1`) and finite strict partial orders (`IsStrictOrder J prec`).
- `CslibFrontier.Foundations.Data.Nat.RecursionTree`: `Nat.recursionBound` and `Nat.recursionBound_le` for bounding the recursion-tree work of `solveRec` in `Runtime.lean`.
- `TauCeti.Data.Finset.Laminar`: `Finset.NestedOrDisjoint` for certifying laminarity of the $2^\rho$-ary interval family in `Laminar.lean`.
- `Mathlib`: `Nat.log`, `Nat.clog`, `Real.logb`, `Lex` (`Mathlib.Order.Sum.Order`), `List.IsChain`, and `Finset` big-operator / cardinality infrastructure.

## Module Layout

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2501_09091.lean` | Package umbrella re-exporting all ten submodules |
| `Papers/arxiv_2501_09091/Defs.lean` | Unit-time scheduling API, `optMakespan`, greedy reinsertion (`reinsertAll`), and power-of-two makespan padding (`PadJob`, `padPrec`) |
| `Papers/arxiv_2501_09091/Partition.lean` | `IntervalPartition`, earliest/latest slots, `isForcedInto`, `bottomJobs`, `topJobs`, `IsValidGuess`, `releaseDate`, and `deadline` |
| `Papers/arxiv_2501_09091/EDF.lean` | Sweep-line EDF (`edfRun`), `EdfInv`, backward-scan precedence-chain extraction, and non-degenerate top-job discard bounds |
| `Papers/arxiv_2501_09091/Algorithm.lean` | Section 2's recursive algorithm (`solveRec`), fixed-horizon wrapper (`solveFixedT`), feasibility, and optimality over candidate guesses |
| `Papers/arxiv_2501_09091/Runtime.lean` | Operation-count model (`solveRecWork`, `solveFixedTWork`) and **Lemma 1** (`lemma_runtime`, `lemma_runtime_asymp`) |
| `Papers/arxiv_2501_09091/Laminar.lean` | Laminar interval family (`laminarFamily`), **Lemma 2**, **Lemma 3**, **Lemma 5**, and **Lemma 6** |
| `Papers/arxiv_2501_09091/BinaryFixedPoint.lean` | Dyadic fixed-point construction (`FixedPointG`), **Repaired Proposition 1**, Boundary-Closure Exactness, and top-job chain bounds |
| `Papers/arxiv_2501_09091/RepairedAnalysis.lean` | Closed-form parameters (`RepairedParams`), **Repaired Lemma 4** (`lemma_few_discard_repaired`), and **Lemma 9** (`lemma_makespan`) |
| `Papers/arxiv_2501_09091/MainTheorem.lean` | Full QPTAS (`qptasSchedule`), **Theorem 1** (`theorem_qptas`, `theorem_qptas_asymp`), and non-vacuity witness (`qptas_nonvacuous_witness`) |
| `Papers/arxiv_2501_09091/SourceNotes.lean` | Compiling standard-Lean-axioms counterexamples for the literal source notes below |

## Correspondence with `main.tex`

All results below live in `namespace Papers.arxiv_2501_09091` with precision parameter $q \ge 1$ corresponding to $\varepsilon = 1/q$.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 Padding & Reinsertion (`main.tex:272-278, 386-400`) | `optMakespan_padPrec`, `makespan_restrict_pad_le`, `isFeasible_reinsertAll`, `isFeasible_solveFixedT` | Faithful |
| **Lemma 1** (`lemma:runtime`, `main.tex:406-416`) | `lemma_runtime`, `lemma_runtime_asymp` | Faithful |
| **Lemma 2** (`main.tex:442-456`) | `laminarMaxLevel_le_nat`, `lemma_laminar_levels`, `laminarNumLevels_literal_counterexample` | Repaired (see Note 1) |
| **Proposition 1** (`prop:unique`, `main.tex:512-515`) | `repaired_prop_unique`, `prop_unique_literal_false` | Repaired (see Note 2) |
| **Lemma 3** (`lemma:shift`, `main.tex:556-565`) | `lemma_shift_general`, `lemma_shift` | Faithful |
| **Lemma 4** (`lem:few-discard`, `main.tex:591-626`) | `lemma_few_discard_repaired` | Repaired (see Notes 2–4) |
| **Lemma 5** (`lemma:like-OPT`, `main.tex:640-669`) | `lemma_like_OPT`, `lemma_like_OPT_uniform` | Faithful |
| **Lemma 6** (`lem:deg`, `main.tex:680-696`) | `lemma_deg` | Faithful |
| **Lemma 7** (`lemma:waste`, `main.tex:724-756`) | `exists_chain_covering_badSlots`, `lemma_waste_literal_false` | Repaired (see Note 3) |
| **Lemma 8** (`lem:non-deg`, `main.tex:761-824`) | `card_discarded_nonDeg_le`, `lemma_non_deg_literal_false` | Repaired (see Note 4) |
| **Lemma 9** (`lemma:makespan`, `main.tex:898-915`) | `lemma_makespan_nat`, `lemma_makespan` | Faithful (unconditional on exact `solveFixedT`) |
| **Theorem 1** (`main.tex:916-918`) | `theorem_qptas`, `theorem_qptas_asymp`, `qptas_nonvacuous_witness`, `algorithm_branches_exceed_theorem_exponent` | Faithful to Lemma 1's exponent (see Note 5) |

## Formalization Notes

During formalization of `arXiv:2501.09091`, five literal discrepancies in the compiled source (`main.tex`) were identified, witnessed by compiling theorems under standard Lean axioms, and repaired so that Section 2's exact algorithm `solveFixedT` and the full QPTAS `qptasSchedule` are proved unconditionally:

1. **Lemma 2 level count and typo (`main.tex:439, 442-456`)**:
   Line 439 writes $1 < |I| < \rho$ where the construction requires $1 < |I| < 2^\rho$ (as used in the proof at line 453). In addition, because the laminar family includes level $0$ (`[0, T)`) and appends a final length-$1$ level when $t \bmod \rho \ne 0$, the total number of levels is `laminarNumLevels t ρ = laminarMaxLevel t ρ + 1`, which can exceed $\log_2 n / \log_2(\log_2 n / \varepsilon) + 1$ by $1$ (e.g., at $n = T = 16, \varepsilon = 1/2$, `laminarNumLevels 4 3 = 3 > 4/3 + 1 = 7/3`).
   - Counterexample: `Papers.arxiv_2501_09091.laminarNumLevels_literal_counterexample` (`Laminar.lean`).
   - Sharp bound: `Papers.arxiv_2501_09091.laminarMaxLevel_le_nat` and `Papers.arxiv_2501_09091.lemma_laminar_levels` (bounding the maximum 0-based level index by $\log_2 n / \log_2(\log_2 n / \varepsilon) + 1$ and the total number of levels by $\log_2 n / \log_2(\log_2 n / \varepsilon) + 2$).

2. **Proposition 1 (`prop:unique`, `main.tex:489-515`)**:
   Literal Proposition 1 states that every $j \in J$ belongs to $J_{\mathrm{top}}^{(\ell)}$ for a unique $\ell \in \{0, 1, \dots, \rho\}$. Three issues arise literally: (i) the maximum level `laminarMaxLevel t ρ` can exceed $\rho$ (at $t = 64, n = 2^{64}, q = 2$, $\rho = 7 < 10 = \ell_{\max}$); (ii) existence fails both for guessed jobs and for unguessed jobs pushed into a length-$1$ interval (`Fin 8`, $m = 2, q = 2, T = 4$); and (iii) uniqueness fails under the literal level-by-level cumulative guess sets, because a job $g \in J_{\mathrm{guess}}^{(1)}$ placed at the boundary slot $L_1 - 1$ of one level-$1$ interval can trap a job $j \in J_{\mathrm{top}}^{(0)}$ into a single level-$2$ interval where it remains flexible, placing $j \in J_{\mathrm{top}}^{(0)} \cap J_{\mathrm{top}}^{(2)}$.
   - Counterexample: `Papers.arxiv_2501_09091.prop_unique_literal_false` (`SourceNotes.lean`).
   - Repair: `Papers.arxiv_2501_09091.exists_fixedPointG`, `Papers.arxiv_2501_09091.repaired_prop_unique`, and `Papers.arxiv_2501_09091.forcedBy_boundaryClosure_iff` (`BinaryFixedPoint.lean`) construct a global dyadic fixed-point guess set `fp.G` and classify every non-guessed job $j \notin \mathrm{fp.G}$ into a unique superlevel `superLevel ρ fp j`, with exact child-bottom preservation via boundary closure.

3. **Lemma 7 (`lemma:waste`, `main.tex:724-756`)**:
   Literal Lemma 7 claims that any meta-interval $\hat{I}_i$ where some top job is pending at every slot has at most $|\hat{I}_i| \frac{\varepsilon}{m \log n}$ slots with an idle machine. However, even a short chain of length $2$ (strictly below Section 3.2's chain-breaking threshold) released at $0$ with deadline $2$ on $m \ge 2$ machines occupies only $1$ machine at both slots of $\hat{I} = [0, 2)$, leaving an idle machine on $100\%$ of the slots ($2 > 2 \cdot \frac{\varepsilon}{m \log_2 n}$).
   - Counterexample: `Papers.arxiv_2501_09091.lemma_waste_literal_false` (`SourceNotes.lean`).
   - Repair: `Papers.arxiv_2501_09091.exists_chain_covering_badSlots` (`EDF.lean`) proves the sharp backward-scan invariant: every under-filled slot in a maximal pending block is covered by a single precedence chain of scheduled jobs in `edf.1`, whose length is bounded globally by the fixed-point chain limit rather than proportionally to $|\hat{I}_i|$.

4. **Lemma 8 (`lem:non-deg`, `main.tex:761-824`)**:
   Literal Lemma 8 claims that EDF discards at most $m|\bar{I}|(2\varepsilon/\log^2 n + \varepsilon/\log n)$ non-degenerate jobs in $\tilde{J}_{\mathrm{top}, 1}$. Under Section 3.2's construction, on a strict partial order with $m = 5, q = 4, T = 2^{15}, n = 114688$ ($\rho = 7, B = 128, L = 256$) built from a full spine chain plus $32$ pairwise incomparable $4$-interval blocks $(V_s, C_s, U_s)$ where every chain in $J_{\mathrm{top}}$ has length at most $101 < 102.4 = \varepsilon T / (m \cdot 2^{\lceil \log_2 \log_2 n \rceil})$, EDF prioritizes the earlier-deadline independent jobs $V_s$ before the length-$100$ chain $C_s$, leaving two machines idle during $C_s$ and discarding at least $6336$ non-degenerate jobs in $J_{\mathrm{top}}$ (more than double Lemma 8's claimed upper bound $< 2880$).
   - Counterexample: `Papers.arxiv_2501_09091.lemma_non_deg_literal_false` (`SourceNotes.lean`).
   - Repair: `Papers.arxiv_2501_09091.card_discarded_nonDeg_le` (`EDF.lean`) and `Papers.arxiv_2501_09091.lemma_few_discard_repaired` (`RepairedAnalysis.lean`) combine the dyadic chain threshold $F = M R (M' \rho) B_0^{M'}$ (which still fits inside Section 2's exact guess budget $k = (m \log_2 n / \varepsilon)^{m/\varepsilon + 1}$) with per-segment volume accounting to recover **Lemma 9** (`lemma_makespan`) and **Theorem 1** (`theorem_qptas`) unconditionally for Section 2's exact unchanged algorithm.

5. **Theorem 1 vs. Lemma 1 runtime exponent (`main.tex:916-918` vs. `main.tex:406-416`)**:
   Lemma 1 (`main.tex:408`) states the running time $n^{(\log n)^{O_{m,\varepsilon}(m/\varepsilon)}}$, whereas Theorem 1 (`main.tex:917`) places $O_{m,\varepsilon}$ outside the inner exponent as $n^{O_{m,\varepsilon}((\log n)^{m/\varepsilon})}$. Because Section 2's parameter $k = (m \log n / \varepsilon)^{m/\varepsilon + 1}$ (`main.tex:289`) already incurs an extra $\log n$ factor in the exponent, even a single recursive node's job-guessing branching count $(1 + n T)^k$ strictly exceeds $n^{C (\log_2 n)^{m/\varepsilon}}$ for every constant $C$ once $n \ge \max(4, 2^{C+1})$.
   - Witness: `Papers.arxiv_2501_09091.algorithm_branches_exceed_theorem_exponent` (`SourceNotes.lean`).
   - Formalized runtime bounds: `Papers.arxiv_2501_09091.lemma_runtime_asymp` (`Runtime.lean`) and `Papers.arxiv_2501_09091.theorem_qptas_asymp` (`MainTheorem.lean`) establish the exact $n^{(\log_2 n)^{O(m/\varepsilon)}}$ scaling matching Lemma 1.
