# Exploring Integration by Differentiation (`arXiv:2505.22896`)

Lean 4 formalization of R. D. George and C. Vignat, *Exploring Integration by Differentiation* (`arXiv:2505.22896v1`, 2025-05-28; compiled source `paper2.tex`).

## Source & Attribution

- **Title**: *Exploring Integration by Differentiation*
- **Author(s)**: R. D. George, C. Vignat
- **Copyright**: Copyright © 2025 R. D. George, C. Vignat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22896 (`arXiv:2505.22896`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, examples, and proofs across Sections 1–8 of `paper2.tex` are formalized in Lean 4 inside `namespace Papers.arxiv_2505_22896`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Ten source statement discrepancies in `paper2.tex` (covering sign/normalization typos in the Fourier–Dirac and Laplace limit rules, $n \ge 0$ and midpoint-Heaviside conditions in Ramanujan's integral $I_{n,p}$, pole-creating signs in Prudnikov 3.1.3.8, numerator vs. reciprocal $\varphi(\imath y)$ in simplex Fourier transforms, the $n \ge 0$ Euler product for $e_q(x)$, the definite $[0, 1]$ Jackson sum, the $\mathrm{Re}(s) < 1$ convergence domain of the Kurokawa–Mimachi–Wakayama Hurwitz-zeta Jackson integral, and the quadratic term in the second Cohen operator) are accompanied by formally verified counterexample theorems and repaired mathematical statements; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_22896.Basic` | Section 1.1–1.3 (`L42–96`) | `pseudoDiffOp`, `analyticPseudoDiffOp`, `pseudoDiffOpPos`, `f(-\partial_x)e^{-xy} = f(y)e^{-xy}` (Equation (1), `paper2.tex:53`), shift identities, Laplace integral differentiation on sets, `[a, b]`, and `(0, \infty)`. |
| `Papers.arxiv_2505_22896.LaplaceFourier` | Section 1.3–1.4 (`L87–135`) | Laplace limit (Equation (2), `paper2.tex:100`) and Fourier limit (Equation (3), `paper2.tex:106`) repairs + counterexamples (`not_integral_Ioi_eq_tendsto_pseudoDiffOpPos`, `not_fourier_dirac_pairing_paper_eq`), Proposition 1 (`paper2.tex:126–134`), Schwartz Fourier–Dirac pairings. |
| `Papers.arxiv_2505_22896.RamanujanIntegral` | Section 2 (`L141–300`) | Dirichlet sine integral (Kempf `Complex.log` shift and alternative Laplace proofs), Ramanujan integral `I_{n,p}`, Berndt recurrence, midpoint-Heaviside formula, Equation (4) (`paper2.tex:203`) Gamma formula, Schwartz Fourier–Heaviside proof, and `L197, 219, 224–232` counterexamples. |
| `Papers.arxiv_2505_22896.Compatibility` | Section 3.1 (`L305–351`) | Commutator identity `f(-\partial_y)(y e^{-xy}) = -\partial_x(f(-\partial_y)e^{-xy})` and compatibility with integration by parts on `[a, b]` and `(0, \infty)`. |
| `Papers.arxiv_2505_22896.ChangeOfVariables` | Section 3.2 (`L364–383`) | Compatibility with change of variables on finite intervals and `(0, \infty)`. |
| `Papers.arxiv_2505_22896.Multivariate` | Section 4 (`L387–473`) | Bivariate Equation (5) (`paper2.tex:395`) and `n`-variate tensorization (`pseudoDiffOp₂`, `pseudoDiffOpPi`), rotational invariance, Prudnikov (3.3.2.1), and the radial sinc integral `I_n`. |
| `Papers.arxiv_2505_22896.MultivariateApps` | Section 5 (`L477–560`) | Prudnikov Entries (3.1.3.8) (with `L491–497, 502` pole counterexample and repair), (3.1.3.7) (`Re(\nu) > 0`), and (3.3.5.4). |
| `Papers.arxiv_2505_22896.SimplexVolumes` | Section 6.1–6.3 (`L561–689`) | Simplex indicator Laplace transform `I_{S_n}(a)` on `TauCeti.fullSimplex n`, Fourier–Heaviside Equation (9) (`paper2.tex:636`), Equation (6) (`paper2.tex:591`), `L679, 681` counterexample and partial-fraction repair, and `Vol(S_n) = 1/n!`. |
| `Papers.arxiv_2505_22896.SimplexReduction` | Section 6.4 (`L765–775`) | Arbitrary-dimensional Prudnikov Entry (3.2.2.3) simplex integral reduction. |
| `Papers.arxiv_2505_22896.SimplexOperator` | Section 6.4 (`L691–764, 776–777`) | 3D `I_{\alpha,\beta,\gamma}`, `J_{\alpha,\beta,\gamma}(u)`, 3D positive-orthant Euler factorization, and `H(1 + \partial_u) f(-\partial_u)` Fourier–Heaviside truncation on `LaplaceTransform.laplaceTransform` via `Real.sineIntegral`. |
| `Papers.arxiv_2505_22896.QCalculus` | Sections 7.1–7.2, 8 (`L781–840, 892–913`) | Noncommutative `q`-binomial theorem, `D_q e_q(ax) = a e_q(ax)`, Jackson integral Equation (10) (`paper2.tex:837`), `L792` and `L826–827` counterexamples/repairs, Cohen kernels `u_1, u_2`, and `L910` counterexample/repair. |
| `Papers.arxiv_2505_22896.HurwitzQCalculus` | Section 7.3 (`L851–884`) | Kurokawa–Mimachi–Wakayama Jackson integral of the Hurwitz zeta function, `L856–857, 865` divergence counterexamples, truncated `Re(s) > 1` repair, and analytic continuation `Re(s) < 1` (plus `s = 0`). |

- **Entrypoint umbrella**: `Papers/arxiv-2505.22896.lean` re-exports all 12 modules above.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2505_22896'`
- `lake exe axioms --module 'Papers.arxiv_2505_22896'`

## Formalization Notes

All references below are to the compiled LaTeX source `paper2.tex` of R. D. George and C. Vignat, *Exploring Integration by Differentiation* (`arXiv:2505.22896v1`, 2025-05-28). Every item below identifies a statement discrepancy in the source text that fails under the stated hypotheses, pairs it with a formally verified counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and documents the repaired formulation proved in Lean 4.

### 1. Fourier–Dirac normalization and differential sign (`paper2.tex:87, 89`)

- **Source text (`paper2.tex:87, 89`)**: Section 1.3 writes
  $$\int_{-\infty}^{\infty} f(y) e^{-\imath x y}\,dy = 2\pi f(-\imath \partial_x)\delta(x), \qquad \delta(x) = \int_{-\infty}^{\infty} e^{-\imath x y}\,dy.$$
- **Discrepancy**:
  1. The representation of $\delta(x)$ omits the factor $\frac{1}{2\pi}$, which clashes with the explicit $2\pi$ factor in front of $f(-\imath \partial_x)\delta(x)$ and in the Fourier limit rule (Equation (3), `paper2.tex:105–110`).
  2. For the kernel $e^{-\imath x y}$, differentiation in $x$ brings down $-\imath y$, so multiplication by $y$ corresponds to $+\imath \partial_x$ (`f(+\imath \partial_x) \delta`), whereas $f(-\imath \partial_x)\delta$ corresponds to the conjugate kernel $e^{+\imath x y}$ (used later in Section 2.2 at `paper2.tex:254–264`). At $x = 0$ (Equation (3), `paper2.tex:105–110`), both conventions give the same full-line integral.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_fourier_dirac_pairing_paper_eq` (`LaplaceFourier.lean`), using the Schwartz Gaussian $\psi_0(x) = e^{-x^2}$ (giving $2\pi\,\delta_0(\psi_0) \neq \delta_0(\psi_0)$) and the shifted Gaussian $\psi_1(x) = e^{-(x-1)^2}$ for $f(y) = y$.
- **Repaired formulation**: `Papers.arxiv_2505_22896.schwartz_fourier_dirac_pairing_pow`, `Papers.arxiv_2505_22896.schwartz_fourier_dirac_pairing`, and `Papers.arxiv_2505_22896.tendsto_fourier_integral_nhds_zero` (`LaplaceFourier.lean`).

### 2. Sign error in the Laplace limit rule (Equation (2), `paper2.tex:99–104`)

- **Source text (`paper2.tex:99–104`)**:
  $$\int_0^\infty f(y)\,dy = \lim_{x \to 0} f(\partial_x)\left(\frac{1}{x}\right).$$
- **Discrepancy**: Because $\partial_x^n e^{-xy} = (-y)^n e^{-xy}$, the Laplace-limit operator is $f(-\partial_x)$, not $f(\partial_x)$. With $+\partial_x$ and $f(y) = e^{-y}$ (inside the paper's exponential-polynomial class at `paper2.tex:118`), $\int_0^\infty e^{-y}\,dy = 1$, while $f(+\partial_x)(1/x) = (x - 1)^{-1}$ for $x > 1$, whose limit as $x \to 0$ is $-1 \neq 1$.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_integral_Ioi_eq_tendsto_pseudoDiffOpPos` (`LaplaceFourier.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.pseudoDiffOp_exp_neg_inv` and `Papers.arxiv_2505_22896.pseudoDiffOp_pow_mul_exp_neg_inv` (`LaplaceFourier.lean`) using `pseudoDiffOp` ($f(-\partial_x)$).

### 3. Nonnegativity of $n$ in Ramanujan's integral (`paper2.tex:197, 219`)

- **Source text (`paper2.tex:197, 219`)**: States both propositions for "integers $n$" without requiring $n \ge 0$.
- **Discrepancy**: For negative integers $n$ (e.g., $n = -1$, $p = 0$), the integrand $\frac{\sin^{2n+1} x}{x} \cos(2px) = \frac{1}{x \sin x}$ behaves like $x^{-2}$ near $0$ and is not integrable on $(0, 1)$.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_intervalIntegrable_sin_inv_div` (`RamanujanIntegral.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.tendsto_ramanujanIntegral` and `Papers.arxiv_2505_22896.ramanujanIntegral_int_eq_gamma` (`RamanujanIntegral.lean`) restrict $n$ to $\mathbb{N}$ ($n \ge 0$).

### 4. Heaviside convention at jump points in $I_{n,p}$ (`paper2.tex:224–232`)

- **Source text (`paper2.tex:224–232`)**: Evaluates $I_{n,p}$ for all real $p$ as an alternating sum of $H(p + n + 1/2 - k)$ using the right-continuous Heaviside convention $H(0) = 1$.
- **Discrepancy**: As an improper Fourier/Dirichlet integral, $I_{n,p}$ takes the midpoint value at its jump discontinuities $p = k - n - 1/2$, corresponding to $H(0) = 1/2$. At $n = 0$, $I_{0, 1/2} = \pi/4$ whereas $H(0) = 1$ yields $0$, and $I_{0, -1/2} = \pi/4$ whereas $H(0) = 1$ yields $\pi/2$.
- **Counterexample theorems**: `Papers.arxiv_2505_22896.not_ramanujanIntegral_eq_heavisideStep_at_half` and `Papers.arxiv_2505_22896.not_ramanujanIntegral_eq_heavisideStep_at_neg_half` (`RamanujanIntegral.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.ramanujanIntegral_eq_balancedHeaviside_sum` (`Real.balancedHeaviside`, $H(0) = 1/2$) holds for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$, and `Papers.arxiv_2505_22896.ramanujanIntegral_eq_heavisideStep_sum_of_ne_zero` recovers the right-continuous `heavisideStep` formula away from the half-integer jump points (`RamanujanIntegral.lean`).

### 5. Sign error in the Euler shift representation of $(-\partial_u - \partial_v)^{-1}$ (`paper2.tex:491–497, 502`)

- **Source text (`paper2.tex:491–497, 502`)**: Writes
  $$\frac{1}{\partial_u + \partial_v} = \int_0^\infty e^{-w(\partial_u + \partial_v)}\,dw, \qquad \frac{1}{-\partial_u - \partial_v}\frac{1}{uv} = -\int_0^\infty \frac{dw}{(u-w)(v-w)} = \frac{\log(-v) - \log(-u)}{v-u} = \frac{\log v - \log u}{v-u}.$$
- **Discrepancy**: Shifting $(u, v) \mapsto (u - w, v - w)$ for $u, v > 0$ introduces non-integrable simple poles at $w = u$ and $w = v$ in $(0, \infty)$, and line `L502` then drops the negative arguments inside $\log(-v)$ and $\log(-u)$. The convergent upward-shift representation is $(-\partial_u - \partial_v)^{-1} = \int_0^\infty e^{w(\partial_u + \partial_v)}\,dw$, which produces $\int_0^\infty \frac{dw}{(u+w)(v+w)}$.
- **Counterexample theorems**: `Papers.arxiv_2505_22896.not_integrableOn_sub_shift_poles` and `Papers.arxiv_2505_22896.not_integrableOn_sub_shift_poles_witness` (`MultivariateApps.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.pseudoDiffOp₂_shift_inv_add`, `Papers.arxiv_2505_22896.integral_Ioi_inv_add_mul_add`, and `Papers.arxiv_2505_22896.integral_Ioi_Ioi_inv_add_mul_exp_neg` (`MultivariateApps.lean`).

### 6. Reciprocal factor $\varphi(\imath y)^{-1}$ in simplex Fourier expansion (`paper2.tex:679, 681`)

- **Source text (`paper2.tex:679, 681`)**: Writes $\mathrm{Im}\left(\frac{e^{\imath y}}{(a_1 + \imath y)\cdots(a_n + \imath y)}\right) = \mathrm{Im}(e^{\imath y} \varphi(\imath y))$ and refers to partial-fraction decomposition of $\varphi(\imath y)$ with $\varphi(x) = \prod_{i=1}^n (x + a_i)$ (`paper2.tex:598`).
- **Discrepancy**: $\varphi(\imath y)$ belongs in the denominator ($\varphi(\imath y)^{-1}$), not the numerator.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_im_cexp_div_simplexDenomC_eq_im_cexp_mul` (`SimplexVolumes.lean`), refuting equality at $n = 1$, $a = ![1]$, $y = 1$.
- **Repaired formulation**: `Papers.arxiv_2505_22896.im_cexp_div_simplexDenomC_eq_im_cexp_inv` and `Papers.arxiv_2505_22896.inv_simplexDenomC_eq_sum` (`SimplexVolumes.lean`).

### 7. Index start of the Euler product for $e_q(x)$ (`paper2.tex:792`)

- **Source text (`paper2.tex:792`)**: Writes $e_q(x) = \prod_{n \ge 1} \frac{1}{1 - x(1-q)q^n}$.
- **Discrepancy**: Starting the infinite product at $n = 1$ drops the $n = 0$ factor $(1 - x(1 - q))^{-1}$. For $q = 1/2$ and $x = 1$, the missing factor is $2$.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_littleQExp_eq_tprod_succ` (`QCalculus.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.littleQExp_eq_tprod` (product over $n \ge 0$) and `Papers.arxiv_2505_22896.littleQExp_eq_mul_tprod_succ` (`QCalculus.lean`).

### 8. Upper limit of the definite Jackson sum (`paper2.tex:826–827`)

- **Source text (`paper2.tex:826–827`)**: Writes $\int_0^\infty f(x)\,d_q x = (1 - q) \sum_{n \ge 0} q^n f(q^n)$.
- **Discrepancy**: $(1 - q)\sum_{n \ge 0} q^n f(q^n)$ equals $\int_0^1 f(x)\,d_q x$, the definite Jackson integral on $[0, 1]$, rather than $\int_0^\infty f(x)\,d_q x = (1 - q)\sum_{n \in \mathbb{Z}} q^n f(q^n)$. For $f \equiv 1$ and $q = 1/2$, the sum gives $1 = \int_0^1 1\,d_q x \neq 2 = \int_0^2 1\,d_q x$.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_jacksonIntegral_one_eq_scaling` (`QCalculus.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.jacksonIntegral_one_eq` and `Papers.arxiv_2505_22896.jacksonIntegral_const_one` (`QCalculus.lean`).

### 9. Convergence region of the Kurokawa–Mimachi–Wakayama Hurwitz-zeta Jackson integral (`paper2.tex:856–857, 865`)

- **Source text (`paper2.tex:856–857, 865`)**: Attributes to Kurokawa, Mimachi, and Wakayama (2007, Thm. 2) the identity
  $$\int_0^1 \zeta(s, a)\,d_q a = \frac{1}{[1-s]_q} + \sum_{k=0}^\infty \binom{-s}{k} \frac{\zeta(s+k)}{[k+1]_q}$$
  "for $\mathrm{Re}(s) > 1$".
- **Discrepancy**: When $\mathrm{Re}(s) > 1$ and $0 < q < 1$, both sides of the displayed equation diverge: on the left-hand side, $q^n \zeta(s, q^n) \sim q^{n(1 - s)}$ grows exponentially in norm ($\ge 1$); on the right-hand side, $|\binom{-s}{k}| \ge 1$, $\zeta(s + k) \to 1$, and $[k + 1]_q \to (1 - q)^{-1}$, so the summands do not tend to $0$. In Kurokawa–Mimachi–Wakayama (2007, Thm. 2), the identity holds instead in the analytic-continuation region $\mathrm{Re}(s) < 1$ with $s + k \neq 1$ (and converges absolutely for $\mathrm{Re}(s) < 0$). Separately, `paper2.tex:881` prints $e_q^y - 1$ as a typo for $e_q(y) - 1$.
- **Counterexample theorems**: `Papers.arxiv_2505_22896.not_summable_hurwitzZeta_jackson`, `Papers.arxiv_2505_22896.not_summable_hurwitzZeta_jackson_at_two`, `Papers.arxiv_2505_22896.not_summable_hurwitzZeta_kurokawa_rhs`, and `Papers.arxiv_2505_22896.not_summable_hurwitzZeta_kurokawa_rhs_at_two` (`HurwitzQCalculus.lean`).
- **Repaired formulations**:
  1. For $\mathrm{Re}(s) > 1$ and $0 \le b < 1$, the shifted Jackson integral $\int_0^b (\zeta(s, a) - a^{-s})\,d_q a$ converges to $\sum_{k=0}^\infty \binom{-s}{k} \zeta(s+k) \frac{b^{k+1}}{[k+1]_q}$ (`Papers.arxiv_2505_22896.jacksonIntegral_hurwitzZetaShiftOne_of_lt_one`).
  2. For $\mathrm{Re}(s) < 1$ with $s + k \neq 1$ (and as an unconditional `tsum` when $\mathrm{Re}(s) < 0$), the full Kurokawa–Mimachi–Wakayama formula holds (`Papers.arxiv_2505_22896.jacksonIntegral_hurwitzZeta_kurokawa`, `Papers.arxiv_2505_22896.jacksonIntegral_hurwitzZeta_kurokawa_of_re_lt_zero`, and `Papers.arxiv_2505_22896.jacksonIntegral_hurwitzZeta_zero` at $s = 0`).

### 10. Exponent in the second Cohen differential operator (`paper2.tex:910`)

- **Source text (`paper2.tex:910`)**: Pairs the kernel $u_2(x, y) = e^{-\imath x y} e^{\imath x^3 / 3}$ with the operator $D_x = \imath \frac{d}{dx} + x^3$.
- **Discrepancy**: Differentiating $e^{\imath x^3 / 3}$ yields $\imath x^2$, so $(\imath \frac{d}{dx} + x^3) u_2(x, y) = (x^3 - x^2 + y) u_2(x, y) \neq y u_2(x, y)$ for all $x \notin \{0, 1\}$. The matching operator is $D_x = \imath \frac{d}{dx} + x^2$.
- **Counterexample theorem**: `Papers.arxiv_2505_22896.not_cohenOp₂Paper_eigenfunction` (`QCalculus.lean`).
- **Repaired formulation**: `Papers.arxiv_2505_22896.cohenOp₂`, `Papers.arxiv_2505_22896.cohenOp₂_cohenKernel₂`, `Papers.arxiv_2505_22896.iterated_cohenOp₂_cohenKernel₂`, and `Papers.arxiv_2505_22896.cohenOp₂_integral_pow` (`QCalculus.lean`).
