# One-Shot Learning for $k$-SAT (`arXiv:2502.07135`)

Lean 4 formalization of Andreas Galanis, Leslie Ann Goldberg, and Xusheng Zhang, *One-Shot Learning for $k$-SAT* (`arXiv:2502.07135`, `arxiv_sub3.tex`), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Scope

This formalization covers all sound definitions, gadget constructions, Lovász Local Lemma bridges, MPLE optimality/derivative identities, and quadratic-degree impossibility results in `arXiv:2502.07135`, supplies repaired Chebyshev and $O(1/n)$-MSE forms alongside counterexamples to the overly strong literal MPLE statements, and refutes two not valid as stated negative claims (with their strictly dependent downstream theorems omitted — see `## Refuted Key Results` and `## Formalization Notes`).

## Formalization Notes

- **Second derivative sign (`(eq: GKK bound 3)`, `(eq: GKK bound 2)`, `arxiv_sub3.tex:386–403`)**: Since the log-pseudo-likelihood `F(β; σ)` is concave, `hasDerivAt_mpleGrad` establishes the exact negated identity `∂²F/∂β² = -(e^β / (e^β + 1)^2) * flippableCount Φ σ`.
- **Unbounded infimum over `ℝ` (`(eq: GKK bound 2)`, `arxiv_sub3.tex:386–392`)**: The infimum over all `β ∈ ℝ` is `0` (`Papers.arxiv_2502_07135.gkk_second_deriv_inf_real_eq_zero`); restricting to compact `[-2B, 2B]` recovers the intended `1 - exp(-Ω(n))` lower bound `Papers.arxiv_2502_07135.gkk_second_deriv_lower_bound`.
- **Tail probability at `O(n^{-1/2})` error (`thm: consistent`, `thm: algo bound`, `arxiv_sub3.tex:135–149, 351–366`)**: Neither the exact MPLE (`Papers.arxiv_2502_07135.thm_consistent_literal_false`) nor any estimator sequence (`Papers.arxiv_2502_07135.thm_algo_bound_literal_false`) can achieve `1 - exp(-cn)` probability at error `C / √n`. The sharp repaired guarantees (`Papers.arxiv_2502_07135.thm_consistent_chebyshev`, `thm_consistent_mse`, `thm_consistent_eps`, `thm_algo_bound_chebyshev`, `thm_algo_bound_mse`, `thm_algo_bound_eps`, and joint non-vacuity witness `thm_algo_bound_nonvacuous`) hold at probability `1 - δ - exp(-cn)` (for any `δ > 0`) and MSE `O(1/n)`.

This file documents mathematical discrepancies in `arxiv_sub3.tex` (`arXiv:2502.07135`) that fail literally under all standing hypotheses of the paper, together with the corresponding Lean 4 counterexamples, refutations, and (where applicable) adjusted formulations. All counterexamples and refutations are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Not valid as stated Negative Claims (Omitted Dependents)

### 1.1 `lem: large gadget` (`arxiv_sub3.tex:717–730`, `arXiv:2502.07135`)

- **Compiled claim**: For even $k \ge 4$, real $b > 1$, integer $d \ge k^3 (1 - 1/b)^{-k/2}$, and sufficiently large $n$ divisible by $k/2$, there exist $\Psi_2, \Psi_3 \in \Phi_{n,k,d}$ such that every satisfying assignment $\sigma$ of $\Psi_2$ satisfies $\sigma = \sigma^+$ or has at least $n/b$ variables assigned $\mathsf{FALSE}$ (and symmetrically for $\Psi_3$).
- **Reason it fails**: Under a homogeneous Bernoulli assignment with $p = 3/4$ (so $\max(p, 1 - p) = 3/4$), a formula $\Psi_2 \in \Phi_{n,k,d}$ with $k = 400$, $b = 3$, and $d = 400^3 \cdot (\lfloor (3/2)^{200} \rfloor + 1)$ satisfies the asymmetric Lovász Local Lemma criterion $e \cdot (3/4)^k (kd + 1) \le 1$, giving $\Pr_{3/4}[\sigma \models \Psi_2] \ge \exp(-2n / k^2) = \exp(-n / 80000)$, whereas both $\{\sigma^+\}$ and $\{n - m(\sigma) \ge n/3\}$ have probability at most $\exp(-(13/768) n)$. Thus for all $n \ge 400$, every $\Psi_2 \in \Phi_{n,400,d_0}$ admits a satisfying assignment $\sigma \ne \sigma^+$ with fewer than $n/3$ false variables (and symmetrically for $\Psi_3$ at $p = 1/4$). In the paper's proof (`arxiv_sub3.tex:861–873`), each random block $\Xi_{\ell k/2}^{\pi}$ meets $S$ with probability $1 - \prod_{r=0}^{k/2-1} \frac{n - |S| - r}{n - r}$, which requires the positive-probability event of being disjoint from $S$; the degree allowance $d \ge k^3 (1 - 1/b)^{-k/2}$ grows only as $(1 - 1/b)^{-k/2}$, which for $b > 1$ is strictly smaller than the LLL threshold $(4/3)^k$ once $b$ is bounded above $1 - 9/16$ (e.g., $b = 3$, where $(1 - 1/3)^{-k/2} = (3/2)^{k/2} \approx 1.225^k \ll (4/3)^k$).
- **Lean 4 formalization** (`Papers/arxiv_2502_07135/LargeGadgetCounterexample.lean`):
  - Non-vacuity of all standing and local hypotheses at `(k₀, b₀, d₀)`: `Papers.arxiv_2502_07135.lem_large_gadget_hypotheses_nonvacuous`
  - Refutations: `Papers.arxiv_2502_07135.lem_large_gadget_disproved`, `Papers.arxiv_2502_07135.lem_large_gadget_symm_disproved`, and asymptotic negation `Papers.arxiv_2502_07135.lem_large_gadget_not_exists`.
- **Omitted downstream results**: `thm: impossible3` (`arxiv_sub3.tex:879–945`) and `thm: impossible4` (`arxiv_sub3.tex:162–172, 947–984`), both of which rely directly on `lem: large gadget` (`arxiv_sub3.tex:898, 910, 947`) and whose stated degree threshold $d \ge k^3 (1 + e/(e^{|\beta^*|} - e))^{k/2}$ lies inside the same sub-LLL regime (e.g., at $|\beta^*| = 2$).

### 1.2 Single-assignment concentration `Remark` on `thm: impossible4` (`arxiv_sub3.tex:207–211`, `arXiv:2502.07135`)

- **Compiled claim**: In the regimes of `thm: impossible4`, the constructed formula $\Phi \in \Phi_{n,k,d}$ ensures that a single assignment carries probability $1 - e^{-\Omega(n)}$ under $\Pr_{\Phi, \beta^*}$.
- **Reason it fails**: Take $\beta^* = 2$, $k = 800$, and $d = 800^3 \cdot (\lfloor 1.59^{400} \rfloor + 1) \ge k^3 (1 + e/(e^2 - e))^{k/2}$. Again every $\Phi \in \Phi_{n,800,d_1}$ ($n \ge 800$) satisfies the asymmetric LLL criterion at Bernoulli bias $p = 3/4$; combining the LLL lower bound $\exp(-n / 320000)$ on $\Pr_{3/4}[\sigma \models \Phi]$ with a Chernoff upper bound $\exp(-n/500)$ on $\{n - m(\sigma) \ge 0.28 n\}$ shows that the partition function satisfies $Z_{\Phi}(2) \ge \frac{1}{2} \exp((2 + 1/50 - 1/320000)n)$, whereas any single assignment has weight at most $\exp(2n)$. Hence every single assignment has Gibbs probability at most $\exp(-n/100)$.
- **Lean 4 formalization** (`Papers/arxiv_2502_07135/LargeGadgetCounterexample.lean`):
  - Non-vacuity witness: `Papers.arxiv_2502_07135.remark_impossible4_single_assignment_nonvacuous`
  - Refutations: `Papers.arxiv_2502_07135.remark_impossible4_single_assignment_disproved` and asymptotic negation `Papers.arxiv_2502_07135.remark_impossible4_no_dominant_assignment`.

### 2. Repaired Literal Discrepancies in Positive MPLE Results

### 2.1 Sign of the second derivative (`(eq: GKK bound 3)`, `(eq: GKK bound 2)`, `arxiv_sub3.tex:386–403`)

- **Note**: Equations `(eq: GKK bound 3)` (`arxiv_sub3.tex:402`) and `(eq: GKK bound 2)` (`arxiv_sub3.tex:389`) omit the minus sign on $\frac{\partial^2 F(\beta; \sigma)}{\partial \beta^2}$. Since $F(\cdot; \sigma)$ is concave, its second derivative is non-positive: $-\frac{e^\beta}{(e^\beta+1)^2} \sum_v e_v(\sigma) \le 0$.
- **Formalization**: `Papers.arxiv_2502_07135.hasDerivAt_mpleGrad` (`Defs.lean`) establishes the exact negated identity, and `Papers.arxiv_2502_07135.gkk_second_deriv_lower_bound` (`MPLEConsistency.lean`) bounds $-\partial_\beta^2 F(\beta; \sigma)$ from below.

### 2.2 Unbounded infimum over $\mathbb{R}$ (`(eq: GKK bound 2)`, `arxiv_sub3.tex:386–392`)

- **Note**: Literally taken, $\inf_{\beta \in \mathbb{R}} (-\partial_\beta^2 F(\beta; \sigma)) = 0$ for every $\sigma$ because $e^\beta / (e^\beta + 1)^2 \to 0$ as $|\beta| \to \infty$, so an $\Omega(n)$ lower bound cannot hold uniformly over all $\beta \in \mathbb{R}$.
- **Counterexample and formalization**: `Papers.arxiv_2502_07135.gkk_second_deriv_inf_real_eq_zero` (`MPLECounterexamples.lean`) proves that the infimum over $\mathbb{R}$ equals $0$; `Papers.arxiv_2502_07135.gkk_second_deriv_lower_bound` (`MPLEConsistency.lean`) establishes the intended $\Omega(n)$ uniform lower bound over the compact interval $[-2B, 2B]$ with probability at least $1 - \exp(-n/(6 d^2 k^2))$.

### 2.3 Failure probability at $O(n^{-1/2})$ scale (`thm: consistent`, `thm: algo bound`, `arxiv_sub3.tex:135–149, 351–366`)

- **Note**: Both theorems write $\Pr_{\Phi, \beta^*}[|\hat{\beta}(\sigma) - \beta^*| = O(n^{-1/2})] = 1 - e^{-\Omega(n)}$. Because `thm: consistent` relies on Chebyshev's inequality applied to the score variance bound $kdn$ (not sub-Gaussian concentration at the exact $C/\sqrt{n}$ radius), and because any empty formula $\Phi_{\emptyset} \in \Phi_{n,k,d}$ yields i.i.d. Bernoulli($e^\beta/(e^\beta+1)$) coordinates whose normal/binomial fluctuation at radius $C/\sqrt{n}$ leaves constant mass $\Omega(1)$ outside the $C/\sqrt{n}$-ball, no constants $C, c > 0$ can yield failure probability $e^{-cn}$ at error $C/\sqrt{n}$ (indeed, by Le Cam's two-point $\chi^2$ bound between $\beta = 0$ and $\beta = 3C/\sqrt{n}$, this fails for any estimator sequence).
- **Counterexample and formalization**:
  - Counterexamples (`MPLECounterexamples.lean`): `Papers.arxiv_2502_07135.thm_consistent_emptyFormula_nonvacuous`, `Papers.arxiv_2502_07135.thm_consistent_literal_false`, and `Papers.arxiv_2502_07135.thm_algo_bound_literal_false`.
  - Amended bounds (`MPLEConsistency.lean`): Chebyshev concentration at probability $1 - \delta - e^{-cn}$ for any $\delta > 0$ (`Papers.arxiv_2502_07135.thm_consistent_chebyshev`, `Papers.arxiv_2502_07135.thm_algo_bound_chebyshev`), $O(1/n)$ mean squared error (`Papers.arxiv_2502_07135.thm_consistent_mse`, `Papers.arxiv_2502_07135.thm_algo_bound_mse`), fixed-$\varepsilon$ $1 - O(1/(n\varepsilon^2))$ Markov bounds (`thm_consistent_eps`, `thm_algo_bound_eps`), and joint non-vacuity witness `Papers.arxiv_2502_07135.thm_algo_bound_nonvacuous`.

## Source & Attribution

- **Title**: *One-Shot Learning for k-SAT*
- **Author(s)**: Andreas Galanis, Leslie Ann Goldberg, Xusheng Zhang
- **Copyright**: Copyright © 2025 Andreas Galanis, Leslie Ann Goldberg, Xusheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07135 (`arXiv:2502.07135`); DOI: https://doi.org/10.1016/j.ic.2025.105385; Information and Computation (Rank #229)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Lemma 3.4 (arxiv_sub3.tex:717, arXiv:2502.07135) (`lem: large gadget`): For `b₀ = 3`, `k₀ = 400`, and `d₀ = 400^3 * (3^200 / 2^200 + 1)` — jointly satisfying all hypotheses (`Papers.arxiv_2502_07135.lem_large_gadget_hypotheses_nonvacuous`) — the asymmetric Lovász Local Lemma and Chernoff bounds show that for every `n ≥ 400`, every formula `Ψ₂ ∈ Φ_{n, 400, d₀}` has a satisfying assignment `σ ≠ σ⁺` with fewer than `n / 3` false variables (`Papers.arxiv_2502_07135.lem_large_gadget_disproved`), and symmetrically every `Ψ₃ ∈ Φ_{n, 400, d₀}` has a satisfying assignment `σ ≠ σ⁻` with fewer than `n / 3` true variables (`Papers.arxiv_2502_07135.lem_large_gadget_symm_disproved`), refuting asymptotic existence (`Papers.arxiv_2502_07135.lem_large_gadget_not_exists`); see `## Formalization Notes`.
- Remark (arxiv_sub3.tex:207, arXiv:2502.07135, on Theorem 1.2 `thm: impossible4`): For `β₁ = 2`, `k₁ = 800`, and `d₁ = 800^3 * (159^400 / 100^400 + 1)` — jointly satisfying all hypotheses of `thm: impossible4` (`Papers.arxiv_2502_07135.remark_impossible4_single_assignment_nonvacuous`) — every formula `Φ ∈ Φ_{n, 800, d₁}` (`n ≥ 800`) is satisfiable and assigns Gibbs probability at most `exp(-n / 100)` to every single assignment `σ₀` (`Papers.arxiv_2502_07135.remark_impossible4_single_assignment_disproved`, `Papers.arxiv_2502_07135.remark_impossible4_no_dominant_assignment`); see `## Formalization Notes`.

Downstream results not formalized (depend on refuted Lemma 3.4): Theorem 3.5 (`thm: impossible3`, line 879 of `arxiv_sub3.tex`) and Theorem 1.2 (`thm: impossible4`, lines 162 and 947 of `arxiv_sub3.tex`).

## Module Map

All declarations lie in `namespace Papers.arxiv_2502_07135` on canonical shared carriers (`BooleanFunction.Literal`, `BooleanFunction.evalClause`, `BooleanFunction.Term.HasDistinctVars`, `ProbabilityTheory.IsEventDependencyDigraph`, `ProbabilityTheory.bernoulliHomMeasure`, `TauCeti.Probability.blockSigma`, `PMF.ofFintype`):

- `Papers/arxiv_2502_07135.lean` — root umbrella re-exporting all seven modules below.
- `Papers/arxiv_2502_07135/Defs.lean` — `KSATFormula`, bounded-degree class `InClass`, weighted $k$-SAT Gibbs measure (`gibbsWeight`, `gibbsPartition`, `gibbsProb`, `gibbsEventProb`, `gibbsPMF`, `gibbsExpectation`), flippable variables (`IsFlippable`, `flippableCount`), `logPseudoLikelihood`, first/second derivative identities (`hasDerivAt_logPseudoLikelihood`, `hasDerivAt_mpleGrad`), and MPLE optimality (`mpleEst`, `mpleEst_isGlobalMax`).
- `Papers/arxiv_2502_07135/GadgetConstruction.lean` — cyclic and permuted gadget formulas (`psi0`, `psi1`, `psi0Perm`, `psi1Perm`), `lem_gadget`, `lem_cover_gadget`, `cor_cover_gadget`, and lexicographically least canonical cover blocks `canonicalCoverBlocks`.
- `Papers/arxiv_2502_07135/LocalLemmaBridge.lean` — Bernoulli product coupling (`gibbsEventProb_eq_div_satisfies`), event dependency digraph Lovász Local Lemma (`lem_LLL_GJL19_sat`, `lem_LLL_GJL19_translate`), linear flippability lower bound (`lem_flippable`), and Bernoulli MGF tail bounds.
- `Papers/arxiv_2502_07135/MPLEConsistency.lean` — score second-moment bound (`gkk_first_deriv_second_moment_le`), compact second-derivative lower bound (`gkk_second_deriv_lower_bound`), $O(\log(nB))$-step binary search algorithm (`binarySearchMPLE`, `mpleSearchSteps`), mean-value lemma (`mpleEst_mvt_bound`), and repaired Chebyshev / MSE / Markov theorems (`thm_consistent_*`, `thm_algo_bound_*`, `thm_algo_bound_nonvacuous`).
- `Papers/arxiv_2502_07135/MPLECounterexamples.lean` — counterexamples to the unlocalized second-derivative infimum and literal exponential-tail `O(n^{-1/2})` error bounds (`gkk_second_deriv_inf_real_eq_zero`, `thm_consistent_emptyFormula_nonvacuous`, `thm_consistent_literal_false`, `thm_algo_bound_literal_false`).
- `Papers/arxiv_2502_07135/Impossibility.lean` — `thm_impossible2` (quadratic-degree impossibility for $|\beta^*| \ge k \ln 2$, $d \ge k^2/2$), multi-sample TV bound (`thm_impossible2_multiSample_tv_le`), consistent hypothesis-testing impossibility (`remark_thm_impossible2_hypothesis_testing`), and `thm_impossible2_nonvacuous`.
- `Papers/arxiv_2502_07135/LargeGadgetCounterexample.lean` — standard-Lean-axiom refutations and non-vacuity witnesses for `lem: large gadget` and the `thm: impossible4` single-assignment remark.
