# Weighted Approximation by Max-Product Kantorovich-Type Exponential Sampling Series

Lean 4 formalization of Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"* (`arXiv:2504.19668v1`).

## Formalization Notes

All items below refer to the compiled text of Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"*, `arXiv:2504.19668v1` (`main.tex`).

### 1. Theorem 3.1: Exponent on $\zeta_\varkappa$ in the Operator Norm Bound (`main.tex`, line 264)

- **Compiled statement**: Theorem 3.1 displays
  $$\|\mathscr{M}^{\varkappa}_{\mathrm{m}} h\|_{\mathrm{w}} \le \frac{\|h\|_{\mathrm{w}}}{\zeta_{\varkappa}^2}\left[\left(1+\frac{1}{\mathrm{m}}+\frac{1}{3\mathrm{m}^2}\right)m_{0}(\varkappa)+\left(\frac{1}{\mathrm{m}}+\frac{1}{\mathrm{m}^2}\right)m_{1}(\varkappa)+\frac{1}{\mathrm{m}^2}m_{2}(\varkappa)\right],$$
  whereas the proof (`main.tex`, lines 270–312) divides once by $\zeta_{\varkappa}$ (`1 / \zeta_z`) and derives $1 / \zeta_{\varkappa}$.
- **Note**: Whenever $\zeta_{\varkappa} > 1$, the factor $1 / \zeta_{\varkappa}^2$ is strictly smaller than $1 / \zeta_{\varkappa}$ and can make the displayed bound strictly smaller than $\|\mathscr{M}^{\varkappa}_{\mathrm{m}} h\|_{\mathrm{w}}$. For $\varkappa(z) = 2 \cdot \mathbf{1}_{[1, e]}(z)$ (`errataStepKernel`) and $h(z) = 1$ at $\mathrm{m} = 10$, $\varkappa$ satisfies $(\varkappa_1)$ and $(\varkappa_2)$ with $\zeta_{\varkappa} = 2$ and $m_k(\varkappa) \le 2$ ($k = 0, 1, 2$), giving $\|\mathscr{M}^{\varkappa}_{10}(1)\|_{\mathrm{w}} = 1$ while the printed bound with $1 / \zeta_{\varkappa}^2 = 1/4$ is strictly less than $1$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_theorem31_inv_zeta_sq_counterexample` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorem: `Papers.arxiv_2504_19668.weightedNorm_maxProdKantorovich_le` in [`Convergence.lean`](Papers/arxiv_2504_19668/Convergence.lean).

### 2. Theorem 3.4: Omitted $l = 0$ Term and Nonlinear Supremum Splitting (`main.tex`, lines 488, 496)

- **Compiled statement**: Theorem 3.4 states a two-sided inequality
  $$\left|\mathrm{m}\big[\mathscr{M}^{\varkappa}_{\mathrm{m}}(h,z)-h(z)\big]-\sum_{r=1}^{n}\frac{\theta^{r}h(z)}{r!\,\mathrm{m}^{r-1}}\sum_{l=1}^{r}\binom{r}{l}\frac{\mathcal{A}_{l}(\varkappa,z^{\mathrm{m}})}{r-l+1}\right|\le \cdots$$
  with inner sum starting at $l = 1$, and its proof (`main.tex`, line 496) splits the nonlinear supremum $\bigvee_{j \in \mathbb{Z}}$ additively (`= I_1 + I_2`) rather than subadditively (`≤`).
- **Note**:
  1. Integrating $(v - \log z)^r = \big((v - j/\mathrm{m}) + (j - \mathrm{m}\log z)/\mathrm{m}\big)^r$ over $[j/\mathrm{m}, (j+1)/\mathrm{m}]$ yields binomial terms $l = 0, 1, \dots, r$; the $l = 0$ term contributes the Kantorovich midpoint shift $\frac{1}{2}\theta^1 h(z)$ at $r = 1$.
  2. For the nonlinear max-product operator $\mathscr{M}^{\varkappa}_{\mathrm{m}}$, the two-sided inequality can fail when $\theta^1 h(z) < 0$. Taking $\varkappa(z) = \mathbf{1}_{[e^{-1/2}, e^{1/2}]}(z) + \frac{3}{4}\mathbf{1}_{(e^{1/2}, e]}(z)$ (`errataVoronovskajaKernel`) and $h(u) = 3 - \log u$ (`errataVoronovskajaFunc`) at $z = 1$, $\mathrm{m} = 1$, $n = 1$, one has $\mathcal{A}_0(\varkappa, 1) = 1$, $\mathcal{A}_1(\varkappa, 1) = 0$, $\theta^1 h(1) = -1 < 0$, and $\theta^1 h \equiv -1$ (so the quantitative remainder vanishes identically), whereas $1 \cdot (\mathscr{M}^{\varkappa}_1(h, 1) - h(1)) = 21/8 - 3 = -3/8$, differing from both the printed $l = 1$ main term ($0$) and the $l \in \{0, 1\}$ main term ($-1/2$).
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_theorem34_voronovskaja_counterexample` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorems: `Papers.arxiv_2504_19668.voronovskaja_maxProdKantorovich_upper` (upper quantitative Voronovskaja inequality for $\mathscr{M}^{\varkappa}_{\mathrm{m}}$ with $l = 0, \dots, r$) and `Papers.arxiv_2504_19668.voronovskaja_linearKantorovich` (two-sided quantitative Voronovskaja inequality for the linear Kantorovich operator $I^{\varkappa}_{\mathrm{m}}$) in [`Voronovskaja.lean`](Papers/arxiv_2504_19668/Voronovskaja.lean).

### 3. Subsection 4.1: Truncated-Power Exponent in the Mellin B-Spline Formula (`main.tex`, line 537)

- **Compiled statement**: Subsection 4.1 prints
  $$B_n(z) := \frac{1}{(n-1)!}\sum_{k=0}^{n}(-1)^k \binom{n}{k}\left(\frac{n}{2} + \log z - k\right)_+^{n+1}.$$
- **Note**: A B-spline of order $n$ is a piecewise polynomial of degree $n - 1$, so the truncated-power exponent must be $n - 1$ rather than $n + 1$. With exponent $n + 1$, at $n = 3$ the alternating sum reduces to $12 \log z$ for all $z \ge e^{3/2}$, growing unboundedly as $z \to \infty$ and failing to have compact support.
- **Lean counterexample & amended definition**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinBSplineFormula_not_compactSupport` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition: `Papers.arxiv_2504_19668.cardinalBSpline` and `Papers.arxiv_2504_19668.mellinBSpline` in [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean).

### 4. Subsection 4.1: Piecewise Formula for $B_3(z)$ (`main.tex`, lines 543–548)

- **Compiled statement**: Subsection 4.1 writes $B_3(z)$ piecewise in $|z|$ with knots $1$ and $2$ (`3/4 - z^2` for $|z| \le 1$, `(1/2)(2 - |z|)^2` for $1 < |z| \le 2$) instead of in $|\log z|$ with knots $1/2$ and $3/2$.
- **Note**: Under the printed formula, $B_3(1) = 3/4 - 1^2 = -1/4 < 0$, so $\inf_{z \in [1, e]} B_3(z) = -1/4 < 0$, violating condition $(\varkappa_2)$. Under $B_3(z) = M_3(\log z)$, $\inf_{z \in [1, e]} B_3(z) = B_3(e) = 1/8 > 0$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedB3Kernel_infimum_neg` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended theorems: `Papers.arxiv_2504_19668.mellinBSpline_three_eq` and `Papers.arxiv_2504_19668.kernelIccInf_mellinBSpline_three` in [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean).

### 5. Subsection 4.2: Scaling Factor in the Mellin–Fejér Kernel (`main.tex`, line 586)

- **Compiled statement**: Subsection 4.2 defines
  $$F_\beta^t(z) = \frac{\beta}{2\pi z^t}\,\mathrm{sinc}^2(\beta\pi\log z)$$
  with $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$.
- **Note**: With $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$, the argument $\beta\pi\log z$ vanishes at $z_0 = \exp(1/(\beta\pi)) \in [1, e]$ for every $\beta \ge 1$, giving $\inf_{z \in [1, e]} F_\beta^t(z) = 0$ and violating $(\varkappa_2)$. The canonical Mellin–Fejér kernel uses $\mathrm{sinc}\!\left(\frac{\beta \log z}{2\pi}\right)^2$, which is strictly positive on $[1, e]$ for $0 < \beta < 2\pi$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinFejerKernel_infimum_zero` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition & positivity: `Papers.arxiv_2504_19668.mellinFejerKernel` and `Papers.arxiv_2504_19668.kernelIccInf_mellinFejerKernel_pos` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).

### 6. Subsection 4.3: Measure in the Mellin–Jackson Normalization Constant (`main.tex`, line 628)

- **Compiled statement**: Subsection 4.3 writes
  $$C_{\beta, n}^{-1} = \int_{0}^{\infty} \mathrm{sinc}^{2n}\!\left(\frac{\log z}{2\beta\pi n}\right)\mathrm{d}z$$
  with Lebesgue measure $\mathrm{d}z$ in place of the Mellin Haar measure $\mathrm{d}z / z$.
- **Note**: Under the change of variables $z = e^u$, $\mathrm{d}z = e^u\,\mathrm{d}u$, so the integrand $e^u\,\mathrm{sinc}^{2n}(u/(2\beta\pi n))$ grows exponentially along $u \approx 2\beta\pi n(k + 1/2)$ and is not Lebesgue integrable on $(0, \infty)$ for any $\beta \ge 1$ and $n \ge 1$. Replacing $\mathrm{d}z$ by $\mathrm{d}z / z$ yields a finite, strictly positive normalization constant and unit Mellin Haar integral.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2504_19668.errata_printedMellinJacksonNorm_not_integrableOn` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).
  - Amended definition & unit Haar integral: `Papers.arxiv_2504_19668.mellinJacksonNormInv`, `Papers.arxiv_2504_19668.mellinJacksonKernel`, and `Papers.arxiv_2504_19668.integral_mellinJacksonKernel_div` in [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean).

### 7. Lemma 2.5(1): Boundary Restriction in the Finite Index Set (`main.tex`, lines 224–236)

- **Compiled statement**: Lemma 2.5(1) states $\bigvee_{j \in \mathbb{I}_{\mathrm{m}}} |\varkappa(e^{-j} z^{\mathrm{m}})| \ge \zeta_z$ for every $z \in [a, b]$ with $\mathbb{I}_{\mathrm{m}} = \{j \in \mathbb{Z} : \lceil \mathrm{m} \log a \rceil \le j \le \lfloor \mathrm{m} \log b \rfloor\}$.
- **Note**: The proof selects $j_1 = \lfloor \mathrm{m} \log z \rfloor$ so that $e^{-j_1} z^{\mathrm{m}} \in [1, e]$. At the left boundary $z = a$ when $\mathrm{m} \log a \notin \mathbb{Z}$, one has $\lfloor \mathrm{m} \log a \rfloor < \lceil \mathrm{m} \log a \rceil$, so $j_1 \notin \mathbb{I}_{\mathrm{m}}$. The formalization makes the boundary restriction `hlo : ⌈m * Real.log a⌉ ≤ ⌊m * Real.log z⌋` explicit.
- **Lean declaration**: `Papers.arxiv_2504_19668.kernelIccInf_le_sSup_Icc` in [`Operator.lean`](Papers/arxiv_2504_19668/Operator.lean).

## Source & Attribution

- **Title**: *Weighted approximation By Max-product Kantrovich type Exponential Sampling Series*
- **Author(s)**: Satyaranjan Pradhan, Madan Mohan Soren
- **Copyright**: Copyright © 2025 Satyaranjan Pradhan, Madan Mohan Soren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19668 (`arXiv:2504.19668v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in Sections 2, 3, and 4 of `arXiv:2504.19668v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_19668`:

- **Section 2 (Preliminaries and Operator Properties)**: Logarithmic weight $w(z) = (1 + \log^2 z)^{-1}$, weighted spaces $\mathcal{B}^w(\mathbb{R}_+)$, $\mathcal{V}^w(\mathbb{R}_+)$, and $\mathcal{V}^w_+(\mathbb{R}_+)$, weighted logarithmic modulus of continuity $\Upsilon(h, \rho)$ (Definition 2.1), Lemma 2.2 (1)–(5), discrete absolute and algebraic kernel moments $m_\kappa(\varkappa)$ and $\mathcal{A}_k(\varkappa, s)$, kernel conditions $(\varkappa_1)$ and $(\varkappa_2)$, Lemmas 2.3–2.5, the max-product Kantorovich exponential sampling operator $\mathscr{M}^\varkappa_{\mathrm{m}}(h, z)$ on intervals and on $(0, \infty)$ (Definition 2.6), and Lemma 2.7 (1)–(4).
- **Section 3 (Main Approximation Theorems)**: Boundedness and explicit operator norm bound on $\mathcal{B}^w(\mathbb{R}_+)$ (Theorem 3.1), pointwise convergence at log-continuity points and uniform weighted convergence on $\mathcal{V}^w_+(\mathbb{R}_+)$ (Theorem 3.2), quantitative modulus-of-continuity convergence rate (Theorem 3.3), and quantitative Voronovskaja-type asymptotic theorems (Theorem 3.4). Because the max-product supremum operator $\bigvee_{j \in \mathbb{Z}}$ is subadditive rather than additive, Theorem 3.4 is formalized both as the sharp quantitative upper Voronovskaja inequality for $\mathscr{M}^\varkappa_{\mathrm{m}}$ (including the $l = 0$ Kantorovich midpoint term) and as the full two-sided quantitative Voronovskaja inequality for the linear Kantorovich exponential sampling series $I^\varkappa_{\mathrm{m}}$ (see `## Formalization Notes`).
- **Section 4 (Kernel Examples and Test Signals)**: Normalized $\mathrm{sinc}$ function, test signals $h_1(z) = e^{-z}\cos(2\pi z)$, $h_2(z) = \log(1 + z) \in \mathcal{V}^w_+(\mathbb{R}_+)$, and $h_3(z) = \sin(z)/(1 + z^2)$ (along with nonnegatively shifted variants $h_1 + 1, h_3 + 1 \in \mathcal{V}^w_+(\mathbb{R}_+)$, since $h_1$ and $h_3$ take negative values on $(0, \infty)$), centered cardinal and Mellin B-spline kernels $M_n$ and $B_n$ (Subsection 4.1), Mellin–Fejér kernel $F_\beta^t$ (Subsection 4.2), Mellin–Jackson kernel $J_{\beta, n}^t$ (Subsection 4.3), and direct instantiations of Theorems 3.2 and 3.3.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Def. 2.1, Lemma 2.2) | [`WeightedSpaces.lean`](Papers/arxiv_2504_19668/WeightedSpaces.lean) | `logWeight`, `IsWeightedBounded`, `weightedNorm`, `IsWeightedLogUnifCont`, `IsWeightedLogUnifContNonneg`, `weightedLogModulus`, `weightedLogModulus_mono`, `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le`, `abs_sub_le_weightedLogModulus`, `tendsto_weightedLogModulus_zero` |
| Section 3 (Mellin–Taylor & moments) | [`MellinTaylor.lean`](Papers/arxiv_2504_19668/MellinTaylor.lean) | `mellinTaylorPoly`, `mellinTaylorRemainder`, `exists_mellinTaylorRemainder_eq_lagrange`, `abs_mellinTaylorRemainder_le_of_osc_bound`, `kantorovich_binomial_integral`, `kantorovich_abs_pow_integral_le`, `kantorovich_one_add_sq_bound` |
| Section 2 (Lemmas 2.3–2.7, Def. 2.6) | [`Operator.lean`](Papers/arxiv_2504_19668/Operator.lean) | `discreteAbsMoment`, `HasFiniteDiscreteMoment`, `hasFiniteDiscreteMoment_of_le`, `kernel_tail_decay`, `kernelIccInf`, `kernelIccInf_le_sSup_Icc`, `kernelIccInf_le_sSup_univ`, `discreteAlgMoment`, `maxProdKantorovichOn`, `maxProdKantorovich`, `linearKantorovich`, `maxProdKantorovichOn_mono`, `maxProdKantorovichOn_add_le`, `abs_maxProdKantorovichOn_sub_le`, `maxProdKantorovichOn_const_mul` |
| Section 3 (Theorems 3.1–3.3) | [`Convergence.lean`](Papers/arxiv_2504_19668/Convergence.lean) | `isWeightedBounded_maxProdKantorovich`, `weightedNorm_maxProdKantorovich_le`, `tendsto_maxProdKantorovich_at_logContinuousAt`, `tendsto_weightedNorm_maxProdKantorovich`, `weightedNorm_maxProdKantorovich_sub_le_modulus` |
| Section 3 (Theorem 3.4) | [`Voronovskaja.lean`](Papers/arxiv_2504_19668/Voronovskaja.lean) | `voronovskaja_maxProdKantorovich_upper`, `linearAlgMoment`, `linearAbsMoment`, `voronovskaja_linearKantorovich` |
| Section 4 (Subsection 4.1) | [`Kernels.lean`](Papers/arxiv_2504_19668/Kernels.lean) | `normalizedSinc`, `testFuncOne`, `testFuncTwo`, `testFuncThree`, `cardinalBSpline`, `cardinalBSpline_succ_eq_integral`, `mellinBSpline`, `hasFiniteDiscreteMoment_mellinBSpline`, `kernelIccInf_mellinBSpline_pos`, `kernelIccInf_mellinBSpline_three`, `tsum_mellinBSpline_three`, `tendsto_weightedNorm_maxProdKantorovich_mellinBSpline` |
| Section 4 (Subsections 4.2–4.3 & formalization notes) | [`SpecialKernels.lean`](Papers/arxiv_2504_19668/SpecialKernels.lean) | `mellinFejerKernel`, `hasFiniteDiscreteMoment_mellinFejerKernel_zero`, `kernelIccInf_mellinFejerKernel_pos`, `mellinJacksonNormInv`, `mellinJacksonKernel`, `integral_mellinJacksonKernel_div`, `kernelIccInf_mellinJacksonKernel_pos`, `errata_theorem31_inv_zeta_sq_counterexample`, `errata_theorem34_voronovskaja_counterexample`, `errata_printedMellinBSplineFormula_not_compactSupport`, `errata_printedB3Kernel_infimum_neg`, `errata_printedMellinFejerKernel_infimum_zero`, `errata_printedMellinJacksonNorm_not_integrableOn` |
