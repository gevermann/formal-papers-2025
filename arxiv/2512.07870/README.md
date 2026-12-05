# Mixed Exponential Statistical Structures and Their Approximation Operators (`arXiv:2512.07870`)

Lean 4 formalization of **Yurii Volkov, Oleksandr Volkov, and Nataliia Voinalovych**,
*"Mixed exponential statistical structures and their approximation operators"*
(`arXiv:2512.07870v1`, `math.ST`, December 2025).

## Mathematical Overview

The paper introduces and studies mixed exponential statistical structures obtained by combining
discrete exponential-type probability families (**statistical structures B**) with continuous
exponential-type density families (**statistical structures H**) to form **Phillips-type
approximation operators**:

$$P_n(f, x) = \sum_{k=0}^{\infty} b_{n,k}(x) \int_{-\infty}^{\infty} f(t)\, h_{n,k}(t)\, dt.$$

1. **Statistical Structures B (Section 2)**:
   A family of probabilities $\{b_{n,k}(x)\}_{k \ge 0}$ on a domain $D \subseteq \mathbb{R}$
   governed by the differential equation $b(x)\, b'_{n,k}(x) = (k - n x)\, b_{n,k}(x)$ with
   polynomial covariance characteristic $b(x)$. The formalization proves the impossibility of
   $b(x) = 1$ on $\mathbb{R}$ and $b(x) = x^2$ on $(0, \infty)$, the power-series generating
   construction, the Fisher information identity $I_n(x) = n / b(x)$, the central-moment
   recurrence $\mu_{m+1}(x) = \frac{1}{n} b(x) \mu'_m(x) + \frac{m}{n} b(x) \mu_{m-1}(x)$,
   its asymptotic expansion as $n \to \infty$, and the four canonical examples: Binomial
   ($b(x) = x(1-x)$), Poisson ($b(x) = x$), Negative Binomial ($b(x) = x(1+x)$), and Catalan
   ($b(x) = x(1+x)(1+2x)$).

2. **Statistical Structures H (Section 2, printed as a second Section 2 in `matstud__6_.tex`)**:
   A family of continuous probability densities $\{h_{n,k}(t)\}$ supported on an interval
   $E \subseteq \mathbb{R}$ satisfying $h(t)\, h'_{n,k}(t) = (k - n t)\, h_{n,k}(t)$ with
   polynomial covariance characteristic $h(t)$. The formalization proves the Laplace-transform
   generating criterion, raw-moment and central-moment recurrences (Lemmas 4–5), and the complete
   six-family classification for quadratic characteristics $h(t) = a t^2 + b t + c$ (Lemma 3):
   Beta $(-1,1,0)$, Beta-prime $(1,1,0)$, Gamma $(0,1,0)$, Inverse-Gamma $(1,0,0)$, Gaussian
   $(0,0,1)$, and Arctan-Cauchy $(1,0,1)$.

3. **Phillips-Type Operators & Central-Moment Recurrences (Section 3)**:
   Combining a structure **B** and a structure **H** defines the positive linear operator
   $P_n(f, x)$. The formalization establishes the differential recurrence for the central moments
   $\mu_m(x) = P_n((t - \alpha(x))^m, x)$ around the centering function $\alpha(x)$ (Theorem 1),
   deduces the closed-form quadratic recurrence when $h(t) = a t^2 + b t + c$ (Corollary), and
   specializes to the Phillips ($b(x) = x$, $h(t) = t$, Example 5) and Szász–Baskakov / Beta-prime
   ($b(x) = x$, $h(t) = t(1+t)$, Example 6) operators.

4. **Quantitative Approximation Bounds (Section 4)**:
   Using the modulus-of-continuity space $H^\omega$, the formalization proves the quantitative
   error estimate for $|P_n(f, x) - f(x)|$ (Theorem 2, including the amended constant term $+ c$
   of $h(t) = a t^2 + b t + c$) and derives explicit bounds for the Modified Phillips operator
   (Remark 1) and the Bernstein–Durrmeyer, Szász–Baskakov, and Durrmeyer–Beta operators
   (unnumbered examples following Remark 2).

## Module Map

All declarations live inside `namespace Papers.arxiv_2512_07870` and are re-exported by
[`Papers/arxiv_2512_07870.lean`](Papers/arxiv_2512_07870/).

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`StructureB.lean`](Papers/arxiv_2512_07870/StructureB.lean) | Section 2 (Structures B) | `StatisticalStructureB`, `PowerSeriesGeneratorB`, `not_exists_structureB_const_one`, `not_exists_structureB_sq`, `fisherInformationB_eq`, `centralMomentB_succ`, `centralMomentB_asymptotic_even`, `centralMomentB_asymptotic_odd` |
| [`ExamplesB.lean`](Papers/arxiv_2512_07870/ExamplesB.lean) | Section 2 (Structures B), Examples 1–4 | `binomialStructureB`, `poissonStructureB`, `negBinomialStructureB`, `catalanStructureB` |
| [`StructureH.lean`](Papers/arxiv_2512_07870/StructureH.lean) | Section 2 (Structures H), Lemmas 4–5 | `StatisticalStructureH`, `LaplaceGeneratorH`, `initialMomentH_eq`, `centralMomentH_succ`, `centralMomentH_succ_eq6`, `centralMomentH_two_expanded` |
| [`ExamplesH.lean`](Papers/arxiv_2512_07870/ExamplesH.lean) | Section 2 (Structures H), Lemma 3 (part 1) | `mkStructureHIoi`, `mkStructureHUniv`, `betaStructureH`, `betaPrimeStructureH`, `gammaStructureH` |
| [`ExamplesH2.lean`](Papers/arxiv_2512_07870/ExamplesH2.lean) | Section 2 (Structures H), Lemma 3 (part 2) | `invGammaStructureH`, `gaussianStructureH`, `arctanCauchyStructureH`, `exists_structureH_quadratic` |
| [`PhillipsOperator.lean`](Papers/arxiv_2512_07870/PhillipsOperator.lean) | Section 3, eq. `(7)` | `phillipsDensity`, `phillipsOp`, `phillipsOp_nonneg`, `phillipsOp_one`, `phillipsOp_mono`, `phillipsMean`, `phillipsOp_id_eq`, `phillipsCentralMoment`, `phillipsCentralMoment_one_quadratic` |
| [`PhillipsMoments.lean`](Papers/arxiv_2512_07870/PhillipsMoments.lean) | Section 3, Theorem 1 | `integral_Icc_poly_mul_deriv_mul_sub_pow`, `phillipsCentralMoment_rec_of_hasDerivAt`, `phillipsCentralMoment_rec` |
| [`PhillipsQuadratic.lean`](Papers/arxiv_2512_07870/PhillipsQuadratic.lean) | Section 3, Corollary & Examples 5–6 | `phillipsCentralMoment_quadratic_rec`, `phillipsCentralMoment_two_expanded`, `phillipsCentralMoment_gamma_succ`, `phillipsCentralMoment_betaPrime_succ` |
| [`Approximation.lean`](Papers/arxiv_2512_07870/Approximation.lean) | Section 4, Theorem 2, Remarks 1–2 & following examples | `IsModulusOfContinuity`, `MemModulusClass`, `abs_phillipsOp_sub_le_quadratic`, `abs_phillipsOp_poisson_gamma_sub_le`, `abs_phillipsOp_binomial_beta_sub_le_exact`, `abs_phillipsOp_binomial_beta_sub_le`, `abs_phillipsOp_poisson_betaPrime_sub_le`, `abs_phillipsOp_negBinomial_betaPrime_sub_le` |
| [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean) | Formalization notes counterexamples | `erratum_betaPrime_norm_L285`, `erratum_betaPrime_norm_L498`, `erratum_invGamma_zero_k`, `erratum_invGamma_exp_kn`, `erratum_arctanCauchy_even_k0`, `erratum_quadratic_mu2_missing_c`, `erratum_theor2_missing_c`, `erratum_modifiedPhillips_kernel_L550`, `erratum_modifiedPhillips_bound_L557`, `erratum_bernsteinDurrmeyer_kernel_L568`, `erratum_bernsteinDurrmeyer_bound_L574`, `erratum_szaszBaskakov_L582`, `erratum_durrmeyerBeta_norm_L586` |

## Verification Scope

- Every theorem, lemma, proposition, corollary, and example in `arXiv:2512.07870` is formalized
  and proved with zero `sorry`s and zero custom axioms, relying solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Typographical and formula discrepancies identified in the source LaTeX (`matstud__6_.tex`) are
  repaired in the main theorem statements (`PhillipsQuadratic.lean`, `Approximation.lean`) and
  witnessed by explicit compiling counterexamples in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean); see
  `## Formalization Notes` for details.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX
source `matstud__6_.tex` of Yurii Volkov, Oleksandr Volkov, and
Nataliia Voinalovych, *"Mixed exponential statistical structures and their approximation
operators"* (`arXiv:2512.07870v1`), together with the amended formulas proved in the formalization
and the corresponding compiling counterexamples in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 1. Beta-Prime Normalization Constants (`matstud__6_.tex:285, 498`)

- **Source statement**: At `matstud__6_.tex:285` (Section 2, "Statistical Structures H", Lemma 3,
  case `(1, 1, 0)`) the Beta-prime density on $(0, \infty)$ is printed as
  $$h_{n,k}(t) = (n - 1)\, C_{n+k}^k\, t^k (1 + t)^{-n-k},$$
  and at `matstud__6_.tex:498` (Section 3, Example 6) it is printed as
  $$h_{n,k}(t) = (n - 1)\, C_{n+k+1}^k\, t^k (1 + t)^{-n-k}.$$
- **Discrepancy & repair**: Since $\int_0^\infty t^k (1 + t)^{-n-k}\, dt = \mathrm{B}(k+1, n-1) =
  \frac{k!\,(n-2)!}{(n+k-1)!} = \bigl((n - 1)\, C_{n+k-1}^k\bigr)^{-1}$ for $k \ge 0$ and
  $n > 2$, the printed formulas exceed unit total mass by factors of $\frac{n+k}{n}$ and
  $\frac{(n+k+1)(n+k)}{n(n+1)}$ respectively. The exact density is
  $$h_{n,k}(t) = (n - 1)\, C_{n+k-1}^k\, t^k (1 + t)^{-n-k} \quad (k \ge 0,\ n > 2).$$
- **Lean counterexamples**: `erratum_betaPrime_norm_L285` (gives $\int_0^\infty h_{4,1}(t)\, dt =
  5/4 \ne 1$) and `erratum_betaPrime_norm_L498` (gives $\int_0^\infty h_{4,1}(t)\, dt = 3/2 \ne 1$)
  in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 2. Inverse-Gamma Density Formula (`matstud__6_.tex:297`)

- **Source statement**: At `matstud__6_.tex:297` (Section 2, "Statistical Structures H", Lemma 3,
  case `(1, 0, 0)`), the density on $(0, \infty)$ is printed as
  $$h_{n,k}(t) = \frac{k^{n-1} t^{-n}}{\Gamma(n - 1)} \exp(-k / n).$$
- **Discrepancy & repair**: Two typographical substitutions occur: the exponent $-k/n$ should be
  $-k/t$, and the normalization constant $k^{n-1}/\Gamma(n-1)$ corresponds to the shifted index
  $k > 0$ (for integer $k \ge 1$, the defining differential equation
  $t^2 h'_{n,k}(t) = (k - n t)\, h_{n,k}(t)$ with $t \in (0, \infty)$ is only integrable when
  $k > 0$, where $h_{n,k}(t) = \frac{k^{n-1}}{\Gamma(n-1)}\, t^{-n} e^{-k/t}$). At $k = 0$ the
  printed expression vanishes identically, and at $k = 1, n = 4, t = 1$ the constant factor
  $\exp(-k/n)$ violates $t^2 h'_{n,k}(t) = (k - n t)\, h_{n,k}(t)$.
- **Lean counterexamples**: `erratum_invGamma_zero_k` and `erratum_invGamma_exp_kn` in
  [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 3. Arctan-Cauchy Even-Order Normalization Integral (`matstud__6_.tex:316`)

- **Source statement**: At `matstud__6_.tex:316` (Section 2, "Statistical Structures H", Lemma 3,
  case `(1, 0, 1)`), the normalization integral
  $I_{2m,k} = \int_{-\infty}^{\infty} e^{k \arctan t} (1 + t^2)^{-m}\, dt$ for even $n = 2m$ is
  printed as
  $$I_{2m,k} = \frac{2 \sinh(k \pi / 2)\, (2m - 2)!}{\prod_{j=1}^{m-1} \bigl(k^2 + (2j)^2\bigr)}.$$
- **Discrepancy & repair**: Substituting $t = \tan \theta$ gives
  $I_{2m,k} = \int_{-\pi/2}^{\pi/2} e^{k \theta} \cos^{2m-2}\theta\, d\theta$, whose exact closed
  form for even $n = 2m$ retains the hyperbolic sine factor but includes an additional factor of
  $k$ in the denominator:
  $$I_{2m,k} = \frac{2 \sinh(k \pi / 2)}{k} \cdot \frac{(2m - 2)!}{\prod_{j=1}^{m-1} \bigl(k^2 + (2j)^2\bigr)},$$
  with the removable singularity $\lim_{k \to 0} \frac{2 \sinh(k \pi / 2)}{k} = \pi$ at $k = 0$.
  Because the source omits the denominator factor $k$, the printed formula vanishes at $k = 0$
  whereas the actual integral is strictly positive for all $k \in \mathbb{R}$.
- **Lean counterexample**: `erratum_arctanCauchy_even_k0` in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean)
  (evaluates the printed formula to $0$ at $m = 2, k = 0$, whereas the integral is strictly
  positive).

### 4. Omission of the Constant Term $c$ in Quadratic Moment and Error Bound (`matstud__6_.tex:478, 519`)

- **Source statement**: For $h(t) = a t^2 + b t + c$ with $n > 3 a$, the expanded second central
  moment at `matstud__6_.tex:478` (Section 3) is printed as
  $$\mu_2(x) = \frac{1}{n - 3a}\left(a\left(\frac{nx + b}{n - 2a}\right)^2 +
    b\left(\frac{nx + b}{n - 2a}\right) + b(x)\frac{n}{n - 2a}\right),$$
  and the corresponding upper bound in Theorem 2 (`matstud__6_.tex:519`, Section 4) omits the
  $+ c$ term inside the bracket.
- **Discrepancy & repair**: Because $h(\alpha(x)) = a\,\alpha(x)^2 + b\,\alpha(x) + c$, the
  exact formula includes $+ c$ inside the outer parentheses:
  $$\mu_2(x) = \frac{1}{n - 3a}\left(a\left(\frac{nx + b}{n - 2a}\right)^2 +
    b\left(\frac{nx + b}{n - 2a}\right) + c + b(x)\frac{n}{n - 2a}\right).$$
- **Lean counterexamples**: `erratum_quadratic_mu2_missing_c` (Poisson–Gaussian structure with
  $(a, b, c) = (0, 0, 1)$ at $n = 4, x = 1$, where $\mu_2(1) = 1/2$ vs. printed $1/4$) and
  `erratum_theor2_missing_c` (Poisson–Arctan-Cauchy structure with $(a, b, c) = (1, 0, 1)$ at
  $n = 4, x = 1/1000$, where $|P_4(|\cdot|, 1/1000) - 1/1000| > 3/5$ while the printed bound is
  $< 3/5$) in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 5. Modified Phillips Kernel Exponent and Approximation Bound (`matstud__6_.tex:550, 557`)

- **Source statement**: At `matstud__6_.tex:550` (Section 4, Remark 1), the continuous kernel of
  the modified Phillips operator on $(0, \infty)$ is printed as
  $$h_{n,k}(t) = e^{-n t} \frac{n^{k+1} t^{k+1}}{k!},$$
  and at `matstud__6_.tex:557` the quantitative approximation inequality is printed as
  $$|P_n(f, x) - f(x)| \le \omega(1/\sqrt{n})(1 + x + x^2), \quad x \ge 0.$$
- **Discrepancy & repair**: Integrating the printed kernel over $(0, \infty)$ yields
  $\frac{k+1}{n} \ne 1$ in general; the normalized Gamma density is
  $h_{n,k}(t) = e^{-n t} \frac{n^{k+1} t^k}{k!}$ (with $t^k$ in place of $t^{k+1}$). Moreover,
  for the modified Phillips operator ($b(x) = x$, $h(t) = t$, so $(a, b, c) = (0, 1, 0)$ and
  $\mu_2(x) = \frac{2x}{n} + \frac{1}{n^2}$), Theorem 2 yields
  $$|P_n(f, x) - f(x)| \le \omega(1/\sqrt{n})\left(1 + 2x + \frac{1}{n}\right) + \omega(1/n),$$
  rather than $\omega(1/\sqrt{n})(1 + x + x^2)$ (which omits $+\,\omega(1/n)$ and underestimates
  $1 + 2x + 1/n$ near $x = 0$).
- **Lean counterexamples**: `erratum_modifiedPhillips_kernel_L550` (at $n = 2, k = 0$, the printed
  kernel integrates to $1/2 \ne 1$) and `erratum_modifiedPhillips_bound_L557` (at $n = 1, x = 1/100$,
  $\omega(\delta) = \mathbf{1}_{\delta > 0}\lceil \delta \rceil$, and
  $f(t) = \lceil \max(|t| - 1/10, 0) \rceil \in H^\omega$, the printed bound equals $10101/10000$
  whereas $|P_1(f, 1/100) - f(1/100)| > 10101/10000$) in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 6. Bernstein–Durrmeyer Kernel and Leading Constant (`matstud__6_.tex:568, 574`)

- **Source statement**: At `matstud__6_.tex:568` (Section 4, unnumbered Bernstein–Durrmeyer
  example following Remark 2), the continuous kernel on $(0, 1)$ is printed as
  $h_{n,k}(t) = (n + 1) C_n^k t^k (1 - t)^k$, and at `matstud__6_.tex:574` the approximation
  inequality is printed as
  $$|P_n(f, x) - f(x)| \le \frac{1}{4}\omega(1/\sqrt{n}) + \omega(1/n), \quad 0 \le x \le 1.$$
- **Discrepancy & repair**: The normalized Bernstein basis density is $h_{n,k}(t) = (n + 1) C_n^k
  t^k (1 - t)^{n - k}$ (with $(1 - t)^{n - k}$ in place of $(1 - t)^k$). Furthermore, for the
  Bernstein–Durrmeyer operator ($a = -1, b = 1, c = 0$, $b(x) = x(1-x)$), Theorem 2 gives the
  exact second central moment (proved in `abs_phillipsOp_binomial_beta_sub_le_exact`)
  $$\mu_2(x) = \frac{(n + 1)\bigl(2n\, x(1 - x) + 1\bigr)}{(n + 3)(n + 2)^2} \le \frac{n + 1}{2(n + 2)(n + 3)} \le \frac{1}{2n},$$
  so the factor multiplying $\omega(1/\sqrt{n})$ is $1 + n\,\mu_2(x) \le \frac{3}{2}$ (not
  $\frac{1}{4}$), yielding $|P_n(f, x) - f(x)| \le \frac{3}{2}\omega(1/\sqrt{n}) +
  \omega(1/n)$.
- **Lean counterexamples**: `erratum_bernsteinDurrmeyer_kernel_L568` (at $n = 2, k = 0$, the
  printed kernel integrates to $3 \ne 1$) and `erratum_bernsteinDurrmeyer_bound_L574` (at
  $n = 900, x = 1/2, \omega = \mathrm{id}, f(t) = |t - 1/2|$, the printed bound evaluates to
  $17/1800$ whereas $|P_{900}(f, 1/2) - f(1/2)| > 17/1800$) in [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

### 7. Szász–Baskakov Constant Term and Durrmeyer–Beta Weights (`matstud__6_.tex:582, 586`)

- **Source statement**: At `matstud__6_.tex:582` (Section 4, unnumbered Szász–Baskakov example
  following Remark 2), the numerator in the Szász–Baskakov bound is printed as
  $n^2 x^2 + 2 n^2 x - 2 n x + n - 2$, and at `matstud__6_.tex:586` (Section 4, unnumbered
  Durrmeyer–Beta example following Remark 2), the discrete weights of the Durrmeyer–Beta operator
  on $(0, \infty)$ are printed as $b_{n,k}(x) = C_{n+k}^k x^k (1 + x)^{-n-k}$.
- **Discrepancy & repair**: Expanding $n\,\mu_2(x)$ for $b(x) = x$ and $h(t) = t^2 + t$ gives
  numerator $n^2 x^2 + 2 n^2 x - 2 n x + n - 1$ (constant term $n - 1$ rather than $n - 2$). For
  the Durrmeyer–Beta operator, the normalized Negative Binomial weights are
  $b_{n,k}(x) = C_{n+k-1}^k x^k (1 + x)^{-n-k}$ (with $C_{n+k-1}^k$ in place of $C_{n+k}^k$,
  which sums to $1 + x$).
- **Lean counterexamples**: `erratum_szaszBaskakov_L582` and `erratum_durrmeyerBeta_norm_L586` in
  [`Errata.lean`](Papers/arxiv_2512_07870/Errata.lean).

## Source & Attribution

- **Title**: Mixed exponential statistical structures and their approximation operators
- **Authors**: Yurii Volkov, Oleksandr Volkov, Nataliia Voinalovych
- **Copyright**: Copyright © 2025 Yurii Volkov, Oleksandr Volkov, Nataliia Voinalovych
- **Preprint**: `arXiv:2512.07870v1` (<https://arxiv.org/abs/2512.07870>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties of any kind in accordance with CC BY 4.0 §5
  (Disclaimer of Warranties and Limitation of Liability).
- **Adaptation Notice**: This directory and `Papers/arxiv_2512_07870.lean` constitute an
  AI-generated Lean 4 adaptation translating the mathematical definitions, statements, and proofs
  of the original preprint into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is
  implied.
