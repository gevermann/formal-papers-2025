# Beyond the Euler--Mascheroni Constant: A Family of Functionals (`arXiv:2509.22289v1`)

## Formalization Notes

The notes below record the mathematical discrepancies between the compiled LaTeX source of Ken Nagai, *Beyond the Euler--Mascheroni Constant: A Family of Functionals*, `arXiv:2509.22289v1` (`backup00_beyond_gamma_v1.0.tex`), and the verified identities formalized in `Papers.arxiv_2509_22289`. Every discrepancy below is witnessed by a compiling theorem in `Papers/arxiv_2509_22289/Errata.lean` under standard Lean axioms.

### 1. Proposition 1 (Sign of Leading Terms in the Integral Representation)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 106–112 (`\begin{prop}[Integral representation]`).
- **Preprint statement**:
  $$g_n(x) = H_n - \log(2\pi x) - n \int_0^1 (1 - u)^{n-1} \log(2\sin(\pi x u))\,du.$$
- **Corrected identity** (`g_eq_integral` in `Papers/arxiv_2509_22289/Identities.lean`): for $n \ge 1$ and $0 < x < 1$,
  $$g_n(x) = -H_n + \log(2\pi x) - n \int_0^1 (1 - u)^{n-1} \log(2\sin(\pi x u))\,du.$$
- **Explanation & counterexample**: Using $\log(2\sin(\pi x u)) = \log(2\pi x) + \log u + \log(\sin(\pi x u)/(\pi x u))$ together with $n \int_0^1 (1-u)^{n-1}\,du = 1$, $n \int_0^1 (1-u)^{n-1}\log u\,du = -H_n$, and Euler's series for $-\log(\sin(\pi x u)/(\pi x u))$, the constant and logarithmic terms integrate to $\log(2\pi x) - H_n$, opposite in sign to the preprint's $H_n - \log(2\pi x)$ (while the integral keeps its minus sign). The two expressions differ by $2(H_n - \log(2\pi x))$; at $(n, x) = (1, 1/2)$, this difference is $2(1 - \log\pi) < 0$. Under the unflipped sign, Corollary 1 ($O(x^2)$ as $x \to 0^+$) and Corollary 2 ($O(1/n)$ as $n \to \infty$) would also fail. See `erratum_prop_integral_sign` (`gPaperIntegral 1 (1 / 2) < g 1 (1 / 2)`).

### 2. Proposition 1 & Corollary 2 (Domain Restriction $0 < x < 1$)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 107, 122, 136, 146, and 194.
- **Preprint statement**: Propositions 1, 2, and 3 state $x > 0$, Corollary 2 states "For fixed $x > 0$", and Proposition 4 omits a range restriction on $x$.
- **Corrected domain**: $0 < x < 1$ (with $|x| \le 1$ for convergence of the defining series).
- **Explanation & counterexample**: By Stirling's formula and $\zeta(2m) \to 1$, the $m$-th term of the defining series of $g_n(x)$ grows like $n!\,m^{-n-1} x^{2m}$, so the defining power series diverges whenever $|x| > 1$. Moreover, for $x > 1$, $\sin(\pi x u)$ changes sign on $(0, 1)$, so $\log(2\sin(\pi x u))$ is not real-valued throughout $(0, 1)$. At $(n, x) = (1, 2)$, every term of the defining series is bounded below by $1$, proving divergence (`erratum_prop_integral_domain`).

### 3. Proposition 2 (Extraneous $-1$ in Both Expressions of the Differential Form)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 121–128 (`\begin{prop}[Differential form]`).
- **Preprint statement**:
  $$x\,g_n'(x) = 2n!\sum_{m \ge 1} \frac{(2m)!}{(2m+n)!}\zeta(2m)x^{2m} - 1 = -\,n \int_0^1 (1 - u)^{n-1} \pi x u \cot(\pi x u)\,du - 1.$$
- **Corrected identity** (`x_mul_deriv_g_eq_series` and `x_mul_deriv_g_eq_integral` in `Papers/arxiv_2509_22289/Identities.lean`): for $n \ge 1$ and $0 < x < 1$,
  $$x\,g_n'(x) = 2n!\sum_{m=1}^{\infty} \frac{(2m)!}{(2m+n)!}\mathrm{Re}\,\zeta(2m)\,x^{2m} = 1 - n \int_0^1 (1 - u)^{n-1} \pi x u \cot(\pi x u)\,du.$$
- **Explanation & counterexample**: Differentiating $g_n(x)$ termwise multiplies $x^{2m}$ by $2m$, canceling the factor of $m$ in the denominator without producing $-1$. Equivalently, differentiating the corrected integral representation $g_n(x) = -H_n + \log(2\pi x) - n\int_0^1 (1-u)^{n-1}\log(2\sin(\pi x u))\,du$ yields $x\,g_n'(x) = 1 - n\int_0^1 (1-u)^{n-1}\pi x u\cot(\pi x u)\,du$. Both preprint right-hand expressions equal $x\,g_n'(x) - 1 \ne x\,g_n'(x)$ for all $n \ge 1$ and $0 < x < 1$ (`erratum_prop_differential_const`).

### 4. Proposition 3 (Sign of $\frac{1}{n+1}$ in the Ladder Relation)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 135–143 (`\begin{prop}[Ladder in $n$]`).
- **Preprint statement**:
  $$g_{n+1}(x) - g_n(x) = \frac{1}{n+1} - \int_0^1 \bigl[(n+1)(1 - u)^n - n(1 - u)^{n-1}\bigr]\log(2\sin(\pi x u))\,du.$$
- **Corrected identity** (`g_succ_sub_g_integral` in `Papers/arxiv_2509_22289/Identities.lean`): for $n \ge 1$ and $0 < x < 1$,
  $$g_{n+1}(x) - g_n(x) = -\frac{1}{n+1} - \int_0^1 \bigl[(n+1)(1 - u)^n - n(1 - u)^{n-1}\bigr]\log(2\sin(\pi x u))\,du.$$
- **Explanation & counterexample**: Subtracting the corrected Proposition 1 at $n$ from that at $n + 1$ gives $(-H_{n+1} + \log(2\pi x)) - (-H_n + \log(2\pi x)) = -H_{n+1} + H_n = -\frac{1}{n+1}$, while the integral retains its minus sign. Thus the preprint expression exceeds $g_{n+1}(x) - g_n(x)$ by $\frac{2}{n+1} > 0$ for every $n \ge 1$ and $0 < x < 1$ (`erratum_prop_ladder_sign`).

### 5. Section 3 Cotangent Expansion (Missing Factor of $\pi$)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 154–157.
- **Preprint statement**:
  $$\pi \cot(\pi z) = \frac{1}{z} + \sum_{m=1}^{\infty} (-1)^m \frac{2^{2m} B_{2m}}{(2m)!}\,(\pi z)^{2m-1}.$$
- **Corrected identity** (`hasSum_bernoulli_cot` in `Papers/arxiv_2509_22289/TrigSeries.lean`): for $0 < z < 1$,
  $$\pi \cot(\pi z) = \frac{1}{z} + \sum_{m=1}^{\infty} (-1)^m \frac{2^{2m} B_{2m}}{(2m)!}\,\pi^{2m} z^{2m-1}.$$
- **Explanation & counterexample**: In $\cot w = \frac{1}{w} + \sum_{m=1}^\infty (-1)^m \frac{2^{2m} B_{2m}}{(2m)!} w^{2m-1}$ at $w = \pi z$, multiplying both sides by $\pi$ multiplies $(\pi z)^{2m-1}$ by $\pi$, producing $\pi^{2m} z^{2m-1}$. Evaluating the preprint expression at $z = 1/4$ gives $5 - 4/\pi \ne \pi = \pi\cot(\pi/4)$ (`erratum_section3_cotangent_pi_factor`).

### 6. Proposition 4 (Signs in the Umbral Generating Function) & Remark 3 Convention

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 174–187 (`\begin{remark}[Clausen origin]`) and lines 193–202 (`\begin{prop}[Generating function]`).
- **Preprint statement** (Proposition 4):
  $$\sum_{n \ge 1} g_n(x)\,z^n = -\,\frac{z}{1-z}\,\log(2\pi x) - \frac{\log(1-z)}{1-z} - \int_0^1 \log\bigl(2\sin(\pi x u)\bigr)\,\frac{z}{\bigl(1 - z(1-u)\bigr)^2}\,du.$$
- **Corrected identity** (`hasSum_g_mul_pow_complex` and `hasSum_g_mul_pow_real` in `Papers/arxiv_2509_22289/Generating.lean`): for $0 < x < 1$ and $|z| < 1$,
  $$\sum_{n=0}^{\infty} g_{n+1}(x)\,z^{n+1} = \frac{z}{1-z}\log(2\pi x) + \frac{\log(1-z)}{1-z} - \int_0^1 \log\bigl(2\sin(\pi x u)\bigr)\,\frac{z}{\bigl(1 - z(1-u)\bigr)^2}\,du.$$
- **Explanation & counterexample**: Using $\sum_{n=1}^\infty z^n = \frac{z}{1-z}$, $\sum_{n=1}^\infty H_n z^n = -\frac{\log(1-z)}{1-z}$, and $\sum_{n=1}^\infty n(1-u)^{n-1} z^n = \frac{z}{(1-z(1-u))^2}$ inside the corrected Proposition 1 yields $+\frac{z}{1-z}\log(2\pi x) + \frac{\log(1-z)}{1-z}$ rather than the negated leading terms inherited from Proposition 1. At $(x, z) = (1/2, 1/2)$, the preprint expression exceeds the true series sum by $-2\log(\pi/4) > 0$ (`erratum_prop_generating_sign`). In Remark 3 (`multipleClausen_odd_eq_sum_sub_g` in `Papers/arxiv_2509_22289/ClausenBridge.lean`), the exact closed form for $\mathrm{Cl}_{2m+1}(\theta)$ on $0 < |\theta| < 2\pi$ has $+\frac{(-1)^m\theta^{2m}}{(2m)!}\bigl(g_{2m}(|\theta|/(2\pi)) + H_{2m} - \log|\theta|\bigr)$ rather than the preprint's $-\frac{(-1)^m\theta^{2m}}{(2m)!}g_{2m}(|\theta|/(2\pi)) + \cdots$.

### 7. Appendix A, Table 1 (Numerical Sign Entries)

- **Source location**: `backup00_beyond_gamma_v1.0.tex`, lines 243–254 (`\begin{table}[H]`).
- **Preprint statement**: Table 1 reports $g_2(0.5) \approx -0.0619$, $g_3(0.5) \approx -0.0597$, and $g_2(1.0) \approx -0.1639$.
- **Corrected behavior** (`g_pos`, `g_nonneg`, and `erratum_appendix_table_pos` in `Papers/arxiv_2509_22289/Errata.lean`): $g_n(x) > 0$ for all $n \ge 1$ and $x \in (0, 1)$, and $g_n(x) \ge 0$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$.
- **Explanation & counterexample**: Every summand $\frac{n!(2m)!}{m(2m+n)!}\mathrm{Re}\,\zeta(2m) x^{2m}$ in the defining series of $g_n(x)$ is strictly positive for $x \neq 0$, so $g_2(1/2) > 0$, $g_3(1/2) > 0$, and $g_2(1) \ge 0$ (`erratum_appendix_table_pos`). The negative entries in Table 1 reflect the sign offset $2(H_n - \log(2\pi x))$ from Proposition 1.

## Source & Attribution

- **Title**: *Beyond the Euler--Mascheroni Constant: A Family of Functionals*
- **Author(s)**: Ken Nagai
- **Copyright**: Copyright © 2025 Ken Nagai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22289 (`arXiv:2509.22289v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`).
- **Scope**: All definitions, identities, asymptotic estimates, generating functions, Bernoulli/Clausen connections, and the unified Main Theorem of `arXiv:2509.22289v1` are formalized on canonical `Mathlib` and `PaperLib` carriers (`ℝ`, `ℂ`, `harmonic`, `riemannZeta`, `bernoulli`, `Real.sinc`, `Real.multipleClausen`). Where the v1 preprint contains sign, constant, domain, or numerical table discrepancies, the Lean theorems state the exact corrected identities and `Papers.arxiv_2509_22289.Errata` provides machine-checked counterexamples to the unamended preprint formulas (see `## Formalization Notes`).

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2509_22289/Defs.lean` | Defining Beta-weighted even-zeta series `g n x`, termwise derivative series `gDeriv n x`, unflipped preprint integral `gPaperIntegral n x`, convergence on `\|x\| < 1`, positivity, Corollary 1 ($O(x^2)$ as $x \to 0^+$), and Corollary 2 ($O(1/n)$ as $n \to \infty$ for $0 < x < 1$). |
| `Papers/arxiv_2509_22289/TrigSeries.lean` | Euler's $\log(\sin(\pi x)/(\pi x))$ series, Section 3 Bernoulli--zeta identity and $\pi\cot(\pi x)$ expansion, Euler Beta polynomial integral, and harmonic logarithmic integral $n\int_0^1 (1-u)^{n-1}\log u\,du = -H_n$. |
| `Papers/arxiv_2509_22289/Identities.lean` | Sign- and domain-corrected Proposition 1 (integral representation), Proposition 2 (differential form), and Proposition 3 (ladder relation in $n$). |
| `Papers/arxiv_2509_22289/Generating.lean` | Sign- and domain-corrected Proposition 4 (complex and real umbral generating functions on $\|z\| < 1$ and $0 < x < 1$). |
| `Papers/arxiv_2509_22289/ClausenBridge.lean` | Remark 3 (exact odd-weight Clausen expansion $\mathrm{Cl}_{2m+1}(\theta)$ in terms of $g_{2m}(\|\theta\|/(2\pi))$ for $0 < \|\theta\| < 2\pi$) and Theorem 1 (`main_theorem`). |
| `Papers/arxiv_2509_22289/Errata.lean` | Compiling counterexamples for all 7 mathematical discrepancies identified in `arXiv:2509.22289v1`. |
| `Papers/arxiv_2509_22289.lean` | Top-level module re-exporting all submodules in `namespace Papers.arxiv_2509_22289`. |

## Source-to-Lean Correspondence (`arXiv:2509.22289v1`)

| Source item (`backup00_beyond_gamma_v1.0.tex`) | Lean declaration(s) in `Papers.arxiv_2509_22289` | Notes |
|:--- |:--- |:--- |
| Section 1 & Section 3 (defining series of $g_n(x)$) | `g`, `g_def`, `summable_g_term`, `g_zero`, `g_neg`, `g_nonneg`, `g_pos` | Converges absolutely for $\|x\| < 1$; strictly positive on $(0, 1)$. |
| Theorem 1 (Main Theorem, lines 85–92) | `main_theorem` | Synthesizes small-$x$ normalization, integral representation, differential form, ladder relation, large-$n$ decay, umbral generating function, and Clausen origin. |
| Proposition 1 (Integral representation, lines 106–112) | `intervalIntegrable_one_sub_pow_mul_log_two_sin`, `g_eq_integral`, `gPaperIntegral_eq`, `erratum_prop_integral_sign`, `erratum_prop_integral_domain` | Corrected leading sign $-H_n + \log(2\pi x)$ and domain $0 < x < 1$. |
| Corollary 1 (Small-$x$ normalization, lines 114–119) | `g_isBigO_sq_nhdsGT_zero` | Proved with explicit asymptotic constant $\pi^2 / 3$ as $x \to 0^+$. |
| Proposition 2 (Differential form, lines 121–128) | `hasDerivAt_g`, `deriv_g_eq`, `x_mul_deriv_g_eq_series`, `x_mul_deriv_g_eq_integral`, `erratum_prop_differential_const` | Removes the extraneous $-1$ on both right-hand expressions; restricted to $0 < x < 1$. |
| Proposition 3 (Ladder in $n$, lines 135–143) | `g_succ_sub_g_series`, `g_succ_sub_g_integral`, `erratum_prop_ladder_sign` | Corrected leading sign $-\frac{1}{n+1}$ and domain $0 < x < 1$. |
| Corollary 2 (Large-$n$ decay, lines 145–150) | `g_isBigO_inv_sq_atTop`, `g_isBigO_inv_atTop` | Proved on $0 < x < 1$ (strengthened to $O(1/n^2)$). |
| Section 3 (Cotangent expansion & Bernoulli--zeta relation, lines 154–165) | `riemannZeta_two_mul_eq_bernoulli`, `hasSum_zeta_mul_pow_cot`, `hasSum_bernoulli_cot`, `erratum_section3_cotangent_pi_factor` | Restores the missing $\pi$ factor ($\pi^{2m} z^{2m-1}$) in the cotangent display. |
| Remark 3 (Clausen origin, lines 174–187) | `multipleClausen_odd_eq_sum_sub_g` | Exact closed form for $\mathrm{Cl}_{2m+1}(\theta)$ on $0 < \|\theta\| < 2\pi$ completing the $+\cdots$ remainder. |
| Proposition 4 (Generating function, lines 193–202) | `hasSum_g_mul_pow_complex`, `hasSum_g_mul_pow_real`, `erratum_prop_generating_sign` | Corrected signs $+\frac{z}{1-z}\log(2\pi x) + \frac{\log(1-z)}{1-z}$ and domain $0 < x < 1$. |
| Appendix A, Table 1 (Numerical checks, lines 243–254) | `erratum_appendix_table_pos` | Refutes the negative signs reported for $(2, 0.5)$, $(3, 0.5)$, and $(2, 1.0)$. |
