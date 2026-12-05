# Increasing Delay as a Strategy to Prove Stability (`arXiv:2505.11372v2`)

Formalization of Ziyad AlSharawi and Jose S. Cánovas, *Increasing delay as a strategy to prove
stability* (`arXiv:2505.11372v2`, DOI `10.1080/10236198.2025.2508263`), in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- Every theorem, proposition, lemma, remark, and mathematical example across Sections 2–5 of
  `DelayAndStabilityV4RevisedV2.tex` is formalized in
  `Papers.arxiv_2505_11372` without `sorry` and without custom axioms or external axiomatized
  pillars: every declaration relies strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- The cited mixed-monotone global stability theorem (Theorem 4.2 in the paper) and the underlying
  delay-expansion and Schur-stability machinery are proved completely in
  `PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay` and
  `PaperLib.Dynamics.DifferenceEquation.DelayExpansion`.
- Five mathematical discrepancies in Section 5 of `arXiv:2505.11372v2` are accompanied by compiling
  counterexamples on genuine model instances and sharp amended theorems; see
  [Formalization Notes](#formalization-notes) for full details.
- Illustrative numerical plots (Figures 1–4) are not rendered graphically; the algebraic stability
  boundaries, parameter curves, and region inequalities defining them are formalized directly.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2505_11372.Expansion` | Section 2 | Iterated forward-substitution delay expansion, fixed-point preservation, solution embedding (Proposition 2.1), spurious fixed-point example (Eq. (2.3)), and monotonicity invariance (Proposition 2.2). |
| `Papers.arxiv_2505_11372.Linear` | Section 3 | Linear delay expansion, companion-transpose iteration (Lemma 3.1), leading-zero invariance (Remark 3.1), spectral factorization (Proposition 3.2, Lemma 3.4), stability transfer (Theorem 3.5), $\ell^1$ Schur equivalence (Theorem 3.6), Example 3.3 and Tables 1–2, planar eigenvalue regions, necessary root conditions, and linear equilibria (Theorem 3.7, Example 3.8). |
| `Papers.arxiv_2505_11372.ConeInstability` | Supporting Sections 4–5 | Stein-Lyapunov cone instability, Baire-category non-global-attractivity for open $C^1$ maps with an eigenvalue outside the closed unit disk, and hyperbolic LAS equivalence. |
| `Papers.arxiv_2505_11372.Nonlinear` | Section 4 | Nonlinear delay expansion, $C^1$ chain-rule linearization, Theorem 4.1 (spectral, sufficient topological, and hyperbolic topological LAS), mixed-monotone global stability (Theorems 4.2–4.3), and a $C^1$ 2-lag witness. |
| `Papers.arxiv_2505_11372.ApplicationsAlgebraic` | Section 5 (Example 5.1) | Parameterized $5 \times 5$ matrix example, Jury necessary conditions, exact expansions $V_1, V_2, V_3$, Schur stability on $I_3$, and disk rescaling ($R = 3/2, 5/4$). |
| `Papers.arxiv_2505_11372.ApplicationsRicker` | Subsection 5.1 | Ricker-type delay models with constant stocking, unique positive equilibrium, local stability expansions $V_0$–$V_3$ and cubic Schur criterion, exponential Ricker curves, Proposition 5.2, Lemma 5.3, Theorem 5.4, and counterexamples with repairs for Eq. (5.4) and Remark 5.1. |
| `Papers.arxiv_2505_11372.ApplicationsClark` | Subsection 5.2 | Clark-type stock-recruitment models, expansions $V_k, V_{k+1}$, Propositions 5.5–5.6, Theorem 5.7 Parts (i)–(ii) with counterexamples and adjusted formulations, the affine example, and Example 5.8. |
| `Papers.arxiv_2505_11372` | Umbrella | Re-exports all seven modules above. |

## Supporting Reusable Modules

- `PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay`: lag-ordered delay recurrences,
  $\tau$-orthant extremal vertices, mixed monotonicity, pseudo-fixed points, and global squeezing
  convergence on order-connected intervals.
- `PaperLib.Dynamics.DifferenceEquation.DelayExpansion`: state-space step maps, iterated delay
  expansion, companion-matrix transpose iteration, characteristic polynomial factorization, $\ell^1$
  Schur-stability equivalence, and $C^1$ chain-rule linearization.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing the compiled source
`DelayAndStabilityV4RevisedV2.tex` of Ziyad AlSharawi and
Jose S. Cánovas, *Increasing delay as a strategy to prove stability* (`arXiv:2505.11372v2`,
DOI `10.1080/10236198.2025.2508263`). Each entry cites the exact compiled location, summarizes the
mathematical reason for the discrepancy, and identifies both the compiling Lean counterexample and
the amended theorem.

### 1. Three-step $\ell^1$ inequality in Eq. (5.4) for Ricker-type models (Section 5.1, Eq. (5.4), lines 697–700)

- **Compiled statement**: For $V_0 = (a_0, 0, a_2)$ with $0 < a_0 < 1$ and $a_2 < 0$, Eq. (5.4)
  states
  $$\|V_3\|_1 < 1 \iff a_0 |a_0^3 + 2 a_2| + |a_2(a_0^3 + a_0^2 + a_2)| < 1$$
  and claims on line 700 that this inequality is a sufficient condition for local stability of
  $\bar{x}$.
- **Note**: Computing $V_3 = (J_0^T)^3 V_0 = (a_0(a_0^3 + 2 a_2),\, a_0^2 a_2,\,
  a_2(a_0^3 + a_2))$ gives
  $$\|V_3\|_1 = a_0 |a_0^3 + 2 a_2| + a_0^2 |a_2| + |a_2(a_0^3 + a_2)|.$$
  Combining the second and third terms into $|a_2(a_0^3 + a_0^2 + a_2)|$ is valid only when
  $a_0^3 + a_2 \ge 0$; when $a_0^3 + a_2 < 0$, the merged expression strictly underestimates
  $\|V_3\|_1$ and can be less than $1$ even when the equilibrium is spectrally unstable.
- **Counterexample**: `Papers.arxiv_2505_11372.ricker_InV3_counterexample` in
  `Papers/arxiv-2505.11372/ApplicationsRicker.lean`. For the exponential Ricker model
  $f(t) = e^{b - t}$ with $h = \frac{9}{25}$, $\bar{x} = \frac{6}{5}$, and
  $b = \frac{6}{5} + \ln\frac{7}{10}$, we have $a_0 = \frac{7}{10}$ and $a_2 = -\frac{21}{25}$;
  the printed expression evaluates to $\frac{47089}{50000} < 1$, whereas
  $\|V_3\|_1 = \frac{88249}{50000} > 1$ and $\bar{x}$ is spectrally unstable and not locally
  asymptotically stable.
- **Formalization**: `Papers.arxiv_2505_11372.ricker_l1Norm_V3_eq`, `ricker_l1Norm_V3_lt_one_iff`,
  `ricker_l1Norm_V3_eq_merged_of_nonneg` (recovering the printed form when $a_0^3 + a_2 \ge 0$),
  and `ricker_isDiscreteLocallyAsymptoticallyStable_of_l1Norm_lt_one`.

### 2. Exponential Ricker monotonicity threshold (Section 5.1, Remark 5.1, lines 872–874)

- **Compiled statement**: For $f(t) = \exp(b - t)$, Remark 5.1 following Lemma 5.3 states that
  $h > \frac{b^2}{b^2 + b + 1}$ is sufficient to make $F_2$ decreasing in all its arguments, citing
  $q(x) = \bar{x} - 1$ and $\bar{x} > h$.
- **Note**: In Lemma 5.3 the symbol $b$ denotes $f(0)$, whereas for $f(t) = \exp(b - t)$
  one has $f(0) = e^b$ rather than $b$. In addition, $q(x) = x - 1$ depends on the state variable
  $x$ (not the equilibrium $\bar{x}$), so $q(x) \ge h - 1$ holds on $[h, \infty)$ while only
  $q(x) \ge -1$ holds on $[0, \infty)$.
- **Counterexample**: `Papers.arxiv_2505_11372.ricker_remark_counterexample` in
  `Papers/arxiv-2505.11372/ApplicationsRicker.lean`. Taking $b = 4$ and $h = \frac{9}{10}$
  satisfies $h > \frac{16}{21} = \frac{b^2}{b^2 + b + 1}$, yet at $x = y = z = \frac{91}{100} > h$
  the partial derivative $\frac{\partial F_2}{\partial x}(x, x, x)$ is strictly positive, so $F_2$
  is not nonincreasing in its first argument on $[h, \infty)^3$ or $[0, \infty)^3$.
- **Formalization**: `Papers.arxiv_2505_11372.ricker_remark_repaired_nonneg` (on $[0, \infty)^3$,
  $h > \frac{e^{2b}}{e^b + 1}$ suffices) and `ricker_remark_repaired_Ici_h` (on $[h, \infty)^3$,
  $h > \frac{e^{2b}}{e^{2b} + e^b + 1}$ suffices).

### 3. Theorem 5.7, Part (i), for Clark-type models (Section 5.2, Theorem 5.7, lines 1044–1057)

- **Compiled statement**: Part (i) of Theorem 5.7 asserts that if $\sup f'(t) < \gamma =
  -\frac{a^{k+1}}{1 - a}$ and $f'(t) \ne \gamma_1 = -\frac{1 + a^{k+1}}{1 - a^{k+1}}$, then the
  unique positive equilibrium $\bar{x}$ of Eq. (5.8) is globally attracting.
- **Note**: Two distinct domain-dependent issues arise. First, under Subsection 5.2's
  stated domain assumption (line 900: $f \in C^1([0, \infty))$, $f > 0$,
  $\lim_{t \to \infty} f(t) = 0$), no positive differentiable function on the unbounded ray
  $[0, \infty)$ can satisfy $f'(t) \le c < 0$ everywhere on $[0, \infty)$, rendering the
  hypothesis $\sup_{t \ge 0} f'(t) < \gamma < 0$ vacuous on $[0, \infty)$. Second, on $\mathbb{R}$
  (where line 1074 applies Part (i) to the affine map $f(t) = -t + 2b$), the non-equality
  $f'(t) \ne \gamma_1$ allows the unstable regime $f'(t) < \gamma_1$ (where $g_2'(t) < -1$):
  $g_2$ still has no $2$-cycles, but the box inequalities $x < g_2(y)$ and $g_2(x) < y$ have no
  solutions with $x < \bar{x} < y$ and the equilibrium can be unstable. (By contrast, on a
  compact $f$-invariant interval $[A, B] \subseteq [0, \infty)$ with continuous $f'$, the mean
  value theorem forces some point in $(A, B)$ to satisfy $f'(\xi) \ge -1 > \gamma_1$, so
  $f'(t) \ne \gamma_1$ on $[A, B]$ would automatically imply $f'(t) > \gamma_1$ on $[A, B]$ by
  the intermediate value theorem.)
- **Counterexamples**: `Papers.arxiv_2505_11372.clark_part1_vacuous_on_Ici` (proving vacuity on
  Subsection 5.2's stated ray $[0, \infty)$ for positive $f$) and
  `Papers.arxiv_2505_11372.clark_part1_counterexample` in
  `Papers/arxiv-2505.11372/ApplicationsClark.lean`. For $k = 1$, $a = \frac{1}{2}$, and
  $f(t) = -10t + 11$ on $\mathbb{R}$, we have unique positive fixed point $\bar{x} = 1$,
  $f'(t) = -10 < -\frac{1}{2} = \gamma$, $f'(t) \ne -\frac{5}{3} = \gamma_1$, and no $2$-cycles
  for $g_2$, yet $\bar{x} = 1$ is spectrally unstable and the orbit starting at $(2, 1)$ does not
  converge to $1$.
- **Formalization**: `Papers.arxiv_2505_11372.clark_globalAttractor_part1_repaired` proves global
  attractivity on $\mathbb{R}$ whenever $\gamma_1 < c_{\mathrm{lo}} \le f'(t) \le c_{\mathrm{hi}}
  \le \gamma$ for all $t \in \mathbb{R}$ (the sharp condition on $\mathbb{R}$ excluding the
  unstable regime $f' < \gamma_1$), which immediately implies the affine example
  $f(t) = -t + 2b$ for $a(1 + a^k) \le 1$ (`Papers.arxiv_2505_11372.clark_affine_example`).

### 4. Parameter $\gamma_2$ in Proposition 5.6 and Theorem 5.7, Part (ii) (Section 5.2, lines 1032–1072)

- **Compiled statement**: Proposition 5.6 defines $g_3(x) = \frac{\gamma_2 x - f(x)}{\gamma_2 - 1}$
  and $g_4(x) = f^{-1}(g_3(x))$ with $\gamma_2 = \frac{1 - a^k}{1 - a}$, and Theorem 5.7(ii)
  claims that if $\inf f'(t) > \gamma$ and $g_4$ has no $2$-cycles, then the unique positive
  equilibrium $\bar{x}$ of Eq. (5.8) is globally attracting.
- **Note**: Solving the pseudo-fixed-point equation
  $$F_k(x, y, \dots, y) = a^{k+1} x + (1 - a) f(x) + (1 - a)\Bigl(\sum_{j=1}^k a^j\Bigr) f(y) = x$$
  gives $(a - a^{k+1}) f(y) = (1 - a^{k+1}) x - (1 - a) f(x)$, so dividing by $(1 - a)$ yields
  $f(y) = \frac{\tilde{\gamma}_2 x - f(x)}{\tilde{\gamma}_2 - 1}$ with
  $$\tilde{\gamma}_2 = \frac{1 - a^{k+1}}{1 - a} = 1 + a + \dots + a^k,$$
  rather than $\gamma_2 = \frac{1 - a^k}{1 - a}$ (which also degenerates to $\gamma_2 = 1$ when
  $k = 1$, giving division by zero in $g_3$). For $k = 2$ and any $a \in (0, 1)$, the printed
  $\gamma_2 = 1 + a < 2$ forces $(\gamma_2 - 2)(f(y) - f(x)) = \gamma_2(x - y)$ to have no
  solution with $x \ne y$ for *any* strictly decreasing $f$, so the printed $g_4$ has no
  $2$-cycles even when Eq. (5.8) is spectrally unstable.
- **Counterexample**: `Papers.arxiv_2505_11372.clark_part2_counterexample` in
  `Papers/arxiv-2505.11372/ApplicationsClark.lean` (plus `clarkGamma2Paper_one` for $k = 1$).
  Taking $k = 2$, $a = \frac{9}{10}$, and $f(t) = \frac{2}{1 + \exp(14(t - 1))}$ satisfies every
  standing and local assumption of Section 5.2 and Theorem 5.7(ii) ($f \in C^1([0, \infty))$,
  $f > 0$, strictly decreasing, $\lim_{t \to \infty} f(t) = 0$, unique positive fixed point
  $\bar{x} = 1$, $\inf_{t \ge 0} f'(t) = -7 > -\frac{729}{100} = \gamma$, and the printed $g_4$
  has no $2$-cycles), yet the linearization has eigenvalues outside the closed unit disk and
  there exists a strictly positive orbit of Eq. (5.8) that does not converge to $1$.
- **Formalization**: `Papers.arxiv_2505_11372.clark_prClark2_param` / `clark_prClark2_true` (for all
  $k \ge 1$) and `clark_globalAttractor_part2_repaired` /
  `clark_globalAttractor_part2_repaired_of_no_g4_twoCycle` using $\tilde{\gamma}_2 =
  \frac{1 - a^{k+1}}{1 - a}$.

### 5. Parameter choice in Example 5.8 (Section 5.2, lines 1076–1083)

- **Compiled statement**: Example 5.8 considers $f(t) = \frac{b}{1 + t}$ with
  $b < -\gamma = \frac{a^{k+1}}{1 - a}$ (so that $\inf f'(t) > \gamma$) and then fixes $b = 2$,
  $k = 3$, and $a = \frac{7}{10}$, computing $\gamma_2 = \frac{219}{100}$ and the corresponding
  rational expressions for $g_3$ and $g_4$.
- **Note**: At $k = 3$ and $a = \frac{7}{10}$, one has
  $-\gamma = \frac{(7/10)^4}{1 - 7/10} = \frac{2401}{3000} \approx 0.8003 < 2 = b$, violating the
  example's stated hypothesis $b < -\gamma$; indeed
  $a^4 + (1 - a) f'(0) = -\frac{3599}{10000} < 0$, so $F_3$ is not increasing in its first
  argument near $0$. In addition, $\gamma_2 = \frac{219}{100}$ reflects the off-by-one exponent
  from Item 4 rather than $\tilde{\gamma}_2 = \frac{1 - (7/10)^4}{1 - 7/10} = \frac{2533}{1000}$.
- **Verification and corrected witness**: `Papers.arxiv_2505_11372.ex58_paper_identities`
  verifies the algebraic formulas for the printed $g_3$ and $g_4$,
  `Papers.arxiv_2505_11372.ex58_parameter_violation` proves the parameter discrepancy, and
  `Papers.arxiv_2505_11372.ex58_corrected_globalAttractor` proves global convergence to
  $\bar{x} = \frac{\sqrt{3} - 1}{2}$ for the corrected parameter choice $b = \frac{1}{2}$,
  $k = 3$, $a = \frac{7}{10}$ (which satisfies $b < -\gamma$ and has no $2$-cycles for the
  repaired $\tilde{g}_4$).

## Source & Attribution

- **Title**: *Increasing delay as a strategy to prove stability*
- **Author(s)**: Ziyad AlSharawi, Jose S. Cánovas
- **Copyright**: Copyright © 2025 Ziyad AlSharawi, Jose S. Cánovas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11372 (`arXiv:2505.11372v2`, submitted 2025-05-16,
  revised 2025-05-19); DOI: https://doi.org/10.1080/10236198.2025.2508263; Published (math.DS,
  DOI `10.1080/10236198.2025.2508263`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.
