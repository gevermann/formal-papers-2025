# Higher Order $r$-Dowling Polynomials (`arXiv:2510.20684v1`)

Lean 4 formalization of **Higher Order $r$-Dowling polynomials** by Funani Sinethemba, Ndiweni Odilo, and Nkonkobe Sithembele (`arXiv:2510.20684v1`, submitted 23 October 2025).

All declarations reside in `namespace Papers.arxiv_2510_20684` and verify strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Mathematical Scope

This formalization covers all definitions, combinatorial interpretations, generating functions, recurrences, integral representations, and asymptotic expansions in `arXiv:2510.20684v1`:

1. **Preliminaries & Combinatorial Models (Section 1)**:
   - Barred preferential arrangements $P_{n, l}$ (`barredPreferential`) and their exponential generating function (`barredPreferentialEGF`, `barredPreferentialEGF_eq_subst`, `barredPreferentialEGF_mul_pow_eq_one`).
   - Hsu–Shiue generalized Stirling numbers $S(n, k; \alpha, \beta, \gamma)$ (`genStirling`), Newton expansion (`eq_sum_genStirling_mul_descFactorial`), triangular recurrence (`genStirling_recurrence`), divided-difference formula (`pow_mul_factorial_mul_genStirling`), exponential generating function (`genStirlingEGF_eq`), and Table 1 specializations (translated Whitney, Broder $r$-Stirling, Mező $r$-Whitney, Howard weighted degenerate Stirling, Carlitz degenerate Stirling, and Benoumhani Whitney numbers).
   - Generalized Bell polynomials $B_n(x, \alpha, \beta, r)$ (`genBell`, `genBellEGF_eq`) and finite combinatorial models of colored, uncolored, and ordered unfair distributions (`ColoredUnfairDistribution`, `UnfairDistribution`, `OrderedUnfairDistribution`, `card_unfairDistribution`, `card_orderedUnfairDistribution`, `card_sigma_coloredUnfairDistribution`).
   - $r$-Whitney numbers $W_{m, r}(n, k)$ (`rWhitney`), $r$-Dowling polynomials $D_{m, r}(n; x)$ (`rDowling`, `rDowlingEGF_eq`), and colored set-partition models (`RWhitneyPartition`, `RDowlingPartition`, `RDowlingMaxPartition`) built on `Finpartition`.

2. **Generalized Bell Polynomials (Section 2)**:
   - Non-degenerate ($\alpha = 0$) shift, derivative, and binomial recurrences (`genBell_nondeg_succ_shift`, `genBell_nondeg_eq_sum_zero`, `genBell_nondeg_succ_rec`) and Cesàro trigonometric integral representation (`genBell_nondeg_integral_eq`).
   - Bijective proof of $(km + r)\, S(n, k; \alpha, m, r) = \sum_{j=0}^{n-k} \binom{n}{j} (m + r - \alpha)_{j, \alpha}\, S(n - j, k; \alpha, m, 0)$ via distinguished subsets and cells (`unfairDistributionDistinguishedSubsetEquiv`, `unfairDistributionDistinguishedEquiv`, `card_unfairDistribution_mul_eq_sum`, `mul_genStirling_eq_sum`).
   - Degenerate ($\alpha \ne 0$) recurrences and convolutions (`genBell_deg_succ_rec`, `genBell_deg_succ_shift`, `genBell_deg_succ_split`, `genBell_deg_eq_sum_zero`).

3. **Higher-Order Non-Degenerate $r$-Dowling Polynomials (Section 3)**:
   - Combinatorial model (`HigherDowlingPartition`, `card_higherDowlingPartition`) and symmetry in $(\lambda, x)$ (`higherDowling_comm_lam_x`).
   - All twelve theorems of Section 3.1 (`HigherDowlingNonDeg.lean`): derivative/shift/split recurrences, multinomial expansion into products of $\lambda$ $r$-Dowling polynomials (`higherDowling_nondeg_eq_sum_multinomial_rDowling`), generalized Bell convolution, $r$-Whitney expansion (`higherDowling_nondeg_eq_sum_rWhitney`), exponential generating function (`higherDowlingEGF_nondeg_eq`), parameter-shift identity (`higherDowling_nondeg_shift_r`), reverse shift recurrence (`higherDowling_nondeg_succ_rec_rev`), classical Stirling expansion (`higherDowling_nondeg_eq_sum_stirlingSecond`), complete homogeneous symmetric sum (`higherDowling_nondeg_eq_sum_completeHomogeneous`), and Cesàro integral formula (`higherDowling_nondeg_integral_eq`).

4. **Higher-Order Degenerate $r$-Dowling Polynomials (Section 4)**:
   - Convergent real-analytic exponential generating functions (`hasSum_higherDowling_div_factorial`, `tsum_higherDowling_div_factorial`, `hasSum_higherDowling_div_factorial_rpow`, `hasSum_higherDowling_div_factorial_of_dvd`).
   - Stirling and divided-difference expansions (`higherDowling_deg_eq_sum_genStirling`, `higherDowling_deg_eq_sum_dividedDiff`), combinatorial non-negativity under $\alpha \mid m, r$ (`genStirling_nonneg_of_dvd`, `higherDowling_nonneg_of_dvd`), all five Section 4 recurrence and convolution theorems, and the $\alpha \to 0$ limit (`tendsto_higherDowling_zero_alpha`).

5. **Asymptotics (Section 5)**:
   - Hsu–Chu partition weights $W(n, e)$ (`hsuChuWeight`), excess-partition bijection (`partitionExcessEquiv`), bridge to `ordBellPoly` (`factorial_mul_hsuChuWeight_eq_ordBellPoly`), exact finite falling-factorial expansions (`coeff_pow_eq_sum_hsuChuWeight`, `higherDowling_eq_sum_hsuChuWeight`), and explicit formulas for $W(n, 0), \dots, W(n, 4)$.
   - Hsu–Chu asymptotic expansion (`hsuChu_asymptotic`) as `Asymptotics.IsLittleO` along `Filter.atTop`, exponential coefficient bounds (`abs_higherDowling_div_factorial_le`), and asymptotic expansions for $D^{\lambda, x}_{m, r\lambda}(n; \alpha)$ in both the non-degenerate ($\alpha = 0$, `higherDowling_asymptotic_zero`, `higherDowling_five_term_asymptotic`) and degenerate combinatorial ($\alpha \mid m, r$, `higherDowling_asymptotic_of_dvd`, `higherDowling_five_term_asymptotic_of_dvd`) regimes.

Where `arXiv:2510.20684v1` contains typographical or mathematical misstatements (such as misprinted binomial indices, omitted $\lambda$ or $x$ factors, swapped parameter slots, or the unshifted $r$ vs. $r\lambda$ exponent in Section 5), both a concrete Lean counterexample to the literal printed formula and a complete proof of the amended theorem are provided; see `## Formalization Notes`. Minor purely notational slips in prose equations (such as writing $e_\alpha^r$ for $e_\alpha^\gamma$ in equation (4), mixing $r$ and $\gamma$ in equation (5), writing $\gamma$ for $\beta$ in Definition 1.1, and writing $S_n$ for $B_n$ in Section 2.2) follow the authors' intended definitions directly.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_20684.lean` | Top-level umbrella re-exporting all submodules |
| `Papers/arxiv_2510_20684/GeneralizedStirling.lean` | Hsu–Shiue generalized Stirling numbers, Table 1 specializations, EGF, and weighted convolution |
| `Papers/arxiv_2510_20684/GeneratingFunctions.lean` | Barred preferential arrangements, generalized Bell and higher-order $r$-Dowling polynomials, formal EGFs, algebraic recurrences, and Cesàro integral kernel |
| `Papers/arxiv_2510_20684/GeneralizedBell.lean` | Section 2.1 non-degenerate and Section 2.2 degenerate generalized Bell theorems |
| `Papers/arxiv_2510_20684/UnfairDistributions.lean` | Combinatorial models of colored, uncolored, and ordered unfair distributions |
| `Papers/arxiv_2510_20684/UnfairDistributionsSecond.lean` | Distinguished-subset/cell bijections for Section 2.1.1 and generalized Bell sum |
| `Papers/arxiv_2510_20684/HigherDowlingPartitions.lean` | $r$-Whitney numbers, $r$-Dowling polynomials, and colored set-partition models |
| `Papers/arxiv_2510_20684/HigherDowlingNonDeg.lean` | All 12 theorems of Section 3.1 on non-degenerate higher-order $r$-Dowling polynomials |
| `Papers/arxiv_2510_20684/HigherDowlingDeg.lean` | Analytic EGFs, positivity under $\alpha \mid m, r$, all 5 theorems of Section 4, and $\alpha \to 0$ limit |
| `Papers/arxiv_2510_20684/AsymptoticsWeights.lean` | Hsu–Chu partition weights $W(n, e)$, `ordBellPoly` bridge, and explicit formulas for $0 \le e \le 4$ |
| `Papers/arxiv_2510_20684/Asymptotics.lean` | Section 5 Hsu–Chu little-$o$ asymptotics and higher-order $r$-Dowling asymptotic expansions |

## Formalization Notes

The notes below record mathematical discrepancies in the compiled source of *Higher Order $r$-Dowling polynomials* by Funani Sinethemba, Ndiweni Odilo, and Nkonkobe Sithembele (`arXiv:2510.20684v1`, `Dowling.tex`). Each entry cites the exact location in `arXiv:2510.20684v1`, links to a compiling Lean 4 counterexample under the paper's standing assumptions, and identifies the proved adjusted formulation in `namespace Papers.arxiv_2510_20684`.

---

### 1. Section 1, Equation (2) (`Dowling.tex:115`) — Barred Preferential Arrangement Formula

- **Printed claim**: $P_{n, l} = \sum_{k=0}^n S(n, k)\, k!\, \binom{l + k - 1}{k}$.
- **Note**: Distributing $k$ blocks across $l + 1$ sections determined by $l$ bars requires stars-and-bars factor $\binom{l + k}{k}$ rather than $\binom{l + k - 1}{k}$. At $(n, l) = (1, 1)$, placing a single element to the left or right of one bar gives $P_{1, 1} = 2$ whereas the printed sum evaluates to $\binom{1}{1} = 1$; at $(n, l) = (1, 0)$, $P_{1, 0} = 1$ whereas the printed sum evaluates to $0$.
- **Counterexample**: `Papers.arxiv_2510_20684.barredPreferential_erratum_counterexample` (`GeneratingFunctions.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.barredPreferential` and `Papers.arxiv_2510_20684.barredPreferentialEGF_eq_subst`, proving $\sum_{n=0}^\infty P_{n, l} \frac{X^n}{n!} = \frac{1}{(2 - e^X)^{l + 1}}$ (`Dowling.tex:119`).

---

### 2. Section 1, Table 1 (`Dowling.tex:141, 144, 146`) — Parameter Signs for Howard Weighted, Broder $r$-Stirling, and Mező $r$-Whitney Numbers

- **Printed claim**: Table 1 lists $(\alpha, \beta, \gamma) = (\alpha, 1, -r)$ for Howard's degenerate weighted Stirling numbers $S(n, k, r \mid \alpha)$, $(0, -1, r)$ for Broder's $r$-Stirling numbers $S_r(n + r, k + r)$, and $(0, \beta, -r)$ for Mező's $r$-Whitney numbers $W_{\beta, r}(n, k)$.
- **Note**: Under Hsu–Shiue's recurrence (equation (5), `Dowling.tex:131`), $S(1, 0; \alpha, \beta, \gamma) = \gamma$ and $S(2, 1; 0, \beta, \gamma) = \beta + 2\gamma$:
  1. At $(n, k, \alpha, r) = (1, 0, 1, 1)$, $S(1, 0; 1, 1, -1) = -1 \ne 1 = S(1, 0; 1, 1, 1)$.
  2. At $(n, k, r) = (2, 1, 1)$, $S(2, 1; 0, -1, 1) = 1 \ne 3 = S(2, 1; 0, 1, 1)$.
  3. At $(n, k, \beta, r) = (1, 0, 1, 1)$, $S(1, 0; 0, 1, -1) = -1 \ne 1 = S(1, 0; 0, 1, 1)$.
- **Counterexample**: `Papers.arxiv_2510_20684.genStirling_table1_erratum_counterexample` (`GeneralizedStirling.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.genStirling_howardWeighted_rec` at $(\alpha, 1, r)$, `Papers.arxiv_2510_20684.genStirling_rStirling_rec` at $(0, 1, r)$, and `Papers.arxiv_2510_20684.genStirling_rWhitney_rec` at $(0, \beta, r)$.

---

### 3. Section 1.1, Equation (7) (`Dowling.tex:188`) — Exponential Generating Function of Generalized Bell Polynomials

- **Printed claim**: $\sum_{n=0}^\infty B_n(x, \alpha, \beta, r)\frac{z^n}{n!} = (1 + \alpha z)^{r / \alpha}\exp\bigl[rz + \frac{(1 + \alpha z)^{\beta / \alpha} - 1}{\beta}\bigr]$.
- **Note**: Inside the exponential, $rz$ duplicates the prefactor $(1 + \alpha z)^{r / \alpha}$ at $\alpha = 0$ and omits the polynomial variable $x$: at $(x, \alpha, \beta, r) = (1, 0, 1, 1)$, $[z^1]$ of the printed series is $3$ whereas $B_1(1, 0, 1, 1) = 2$; at $(x, \alpha, \beta, r) = (3, 0, 1, 0)$, $[z^1]$ of the printed series is $1$ whereas $B_1(3, 0, 1, 0) = 3$.
- **Counterexample**: `Papers.arxiv_2510_20684.genBellEGF_erratum_counterexample` (`GeneratingFunctions.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.genBellEGF_eq`, proving $\sum_{n=0}^\infty B_n(x, \alpha, m, r)\frac{X^n}{n!} = e_\alpha^r(X)\exp\bigl(x\frac{e_\alpha^m(X) - 1}{m}\bigr)$.

---

### 4. Section 2.1, Theorem 4, Equation (13) (`Dowling.tex:280-284`) — Cesàro Integral for Non-Degenerate Generalized Bell Polynomials

- **Printed claim**: For $n, m, x \in \mathbb{Z}^+$ and $k \ge 0$, $B_n(x, m, r) = \frac{2n!}{\pi e^{x/m}}\, \mathrm{Im}\int_0^\pi e^{e^{\frac{x m i\theta}{m}}} e^{r e^{i\theta}} \sin(n\theta)\, d\theta$.
- **Note**: Evaluating $G(e^{i\theta}) = e^{-x/m}\exp\bigl(\frac{x}{m} e^{m e^{i\theta}} + r e^{i\theta}\bigr)$ gives complex integrand $\exp\bigl(\frac{x}{m} e^{m e^{i\theta}}\bigr) e^{r e^{i\theta}}$ rather than $\exp\bigl(e^{x m i\theta / m}\bigr) e^{r e^{i\theta}}$: at $(n, m, x, r) = (1, 1, 1, 1)$, the printed formula evaluates to $2 / e$, whereas $B_1(1, 0, 1, 1) = 2 \ne 2 / e$.
- **Counterexample**: `Papers.arxiv_2510_20684.genBell_nondeg_integral_erratum_counterexample` (`GeneralizedBell.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.genBell_nondeg_integral_eq` and `Papers.arxiv_2510_20684.genBell_nondeg_integral_eq_nat` (`GeneralizedBell.lean`).

---

### 5. Section 2 (Unfair Distributions), Definition 2.1 (`Dowling.tex:300-310`) — Combinatorial Interpretation

- **Printed claim**: The number of unfair distributions of $[n]$ into $k + 1$ cells whose $k$ ordinary cells are colored independently with one of $x$ colors (bullet 6, `Dowling.tex:308`) equals $S(n, k; \alpha, m, r)$.
- **Note**:
  1. Coloring the $k$ non-empty ordinary cells independently from $x$ colors multiplies the uncolored count by $x^k$: at $(n, k, x, \alpha, m, r) = (1, 1, 2, 0, 1, 0)$, there are $2$ colored distributions while $S(1, 1; 0, 1, 0) = 1$.
  2. When $\alpha \ne 0$, the condition $m \ge 1$ (present in Theorems 2.5 and 2.6, Equations (14)–(15)) cannot be omitted even when $\alpha \mid m$ and $\alpha \mid r$: at $(n, k, x, \alpha, m, r) = (2, 1, 1, 1, 0, 0)$, `ColoredUnfairDistribution 2 1 1 1 0 0` is empty (`card = 0`) because the second ball in the unique block has $0$ available compartments, whereas $S(2, 1; 1, 0, 0) = -1$.
- **Counterexamples**: `Papers.arxiv_2510_20684.coloredUnfairDistribution_xk_erratum_counterexample` and `Papers.arxiv_2510_20684.coloredUnfairDistribution_m_zero_erratum_counterexample` (`UnfairDistributions.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.card_coloredUnfairDistribution` (proving cardinality $x^k S(n, k; \alpha, m, r)$ under $m \ge 1 \lor \alpha = 0$ and $\alpha \ne 0 \to \alpha \mid m, r$) and `Papers.arxiv_2510_20684.card_unfairDistribution` (proving uncolored cardinality $S(n, k; \alpha, m, r)$).

---

### 6. Section 2.2, Theorem 3, Equation (18) (`Dowling.tex:351-355`) — Degenerate Generalized Bell Binomial Recurrence

- **Printed claim**: $B_{n+1}(x, \alpha, m, r) = r B_n(x, \alpha, m, r - \alpha) + x\sum_{j=0}^n \binom{n}{j} (m + r \mid \alpha)_j B_{n - j}(x, m, \alpha)$.
- **Note**: Differentiating $e_\alpha^r(X)\exp(x\frac{e_\alpha^m(X)-1}{m})$ produces $e_\alpha^{m + r - \alpha}(X)\exp(x\frac{e_\alpha^m(X)-1}{m})$, whose factors have parameters $(m + r - \alpha)_{j, \alpha}$ and $B_{n - j}(x, \alpha, m, 0)$. At $(n, x, \alpha, m, r) = (1, 1, 1, 1, 1)$, $B_2(1, 1, 1, 1) = 3$, whereas using $(m + r)_{j, \alpha} B_{n - j}(x, \alpha, m, 0)$ gives $4$ (and using $B_{n - j}(x, m, \alpha, 0)$ gives $5$).
- **Counterexample**: `Papers.arxiv_2510_20684.genBell_deg_succ_split_erratum_counterexample` (`GeneralizedBell.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.genBell_deg_succ_split` (`GeneralizedBell.lean`).

---

### 7. Section 3.1, Definition 3.1 (`Dowling.tex:377-386`) — Combinatorial Interpretation

- **Printed claim**: For $n, r \ge 0$ and $\lambda, m, x \in \mathbb{Z}^+$, $D^{\lambda, x}_{m, r}(n)$ counts colored set partitions specified by four bullets without assigning non-distinguished blocks to $\lambda$ sections.
- **Note**: The four printed bullets define `RDowlingMaxPartition`, which is independent of $\lambda$ and has cardinality $D^{1, x}_{m, r}(n)$. At $(n, r, m, x, \lambda) = (1, 1, 1, 1, 2)$, the four-bullet model has cardinality $2$ whereas $D^{2, 1}_{1, 1}(1) = 3$; Section 3's combinatorial proofs explicitly distribute non-distinguished blocks across $\lambda$ sections (`Dowling.tex:396, 412, 424`).
- **Counterexample**: `Papers.arxiv_2510_20684.rDowlingMaxPartition_def_erratum_counterexample` (`HigherDowlingPartitions.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.HigherDowlingPartition` and `Papers.arxiv_2510_20684.card_higherDowlingPartition` (`HigherDowlingPartitions.lean`).

---

### 8. Section 3.1, Theorem 3.5 (Equation (24), `Dowling.tex:438-442`) — Binomial Sum Over $r = 0$ Terms

- **Printed claim**: $D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n \binom{n}{i} B_i(0, m, 0, x)\lambda^i r^{n - i}$ (with parameter order $(\alpha, m, r, x)$).
- **Note**: Pulling $\lambda^i$ outside $B_i$ instead of scaling the polynomial argument to $\lambda x$ fails for $i \ge 2$: at $(n, \lambda, x, m, r) = (2, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(2) = 11$, whereas $\sum_{i=0}^2 \binom{2}{i} B_i(1, 0, 1, 0)\, 2^i\, 1^{2 - i} = 13$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_thm4_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_genBell_zero` and `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_zero` (`HigherDowlingNonDeg.lean`).

---

### 9. Section 3.1, Theorem 8, Equation (26) (`Dowling.tex:464-469`) — Parameter-Shift Identity in $r$

- **Printed claim**: $D^{\lambda, x}_{m, r}(n) = \sum_{j=0}^n \binom{n}{j} \lambda^{n - j} (r - s)^{n - j} D^{\lambda, x}_{m, s}(j)$.
- **Note**: In $e^{r X}\exp(\lambda x\frac{e^{m X}-1}{m}) = e^{(r - s) X}\cdot e^{s X}\exp(\lambda x\frac{e^{m X}-1}{m})$, the factor $e^{(r - s) X}$ is independent of $\lambda$. At $(n, \lambda, x, m, r, s) = (1, 2, 1, 1, 2, 1)$, $D^{2, 1}_{1, 2}(1) = 4$, whereas the printed sum evaluates to $5$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_shift_r_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_shift_r` (`HigherDowlingNonDeg.lean`).

---

### 10. Section 3.1, Theorem 9, Equation (27) (`Dowling.tex:474-479`) — Re-Indexed Binomial Recurrence

- **Printed claim**: $D^{\lambda, x}_{m, r}(n + 1) = r\lambda D^{\lambda, x}_{m, r}(n) + x\lambda \sum_{j=0}^n \binom{n}{j} D^{\lambda, x}_{m, r}(j) m^{n - j}$.
- **Note**: Re-indexing Theorem 1 (`Dowling.tex:390`) via $j = n - i$ preserves the coefficient $r$ on $D^{\lambda, x}_{m, r}(n)$ (elements placed in one of the $r$ distinguished blocks are not assigned a $\lambda$-section), rather than $r\lambda$. At $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(2) = 11$, whereas the printed right-hand side evaluates to $14$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_succ_r_lam_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_succ_rec_rev` (`HigherDowlingNonDeg.lean`).

---

### 11. Section 3.1, Theorem 10, Equation (28) (`Dowling.tex:488-492`) — Classical Stirling Expansion

- **Printed claim**: $D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n \Bigl[\sum_{s=i}^n \binom{n}{s} r^{n - i} m^{s - i} S(s, i)\Bigr] x^i$.
- **Note**: Expanding $W_{m, r}(n, i) = \sum_{s=i}^n \binom{n}{s} r^{n - s} m^{s - i} S(s, i)$ inside $D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n (\lambda x)^i W_{m, r}(n, i)$ requires exponent $r^{n - s}$ (for the $n - s$ elements placed into the $r$ distinguished blocks) and outer factor $(\lambda x)^i$ rather than $x^i$:
  1. At $(n, \lambda, x, m, r) = (2, 1, 1, 1, 2)$, $D^{1, 1}_{1, 2}(2) = 10$, whereas the printed sum evaluates to $11$.
  2. At $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(1) = 3$, whereas the printed sum evaluates to $2$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_stirling_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_stirlingSecond` (`HigherDowlingNonDeg.lean`).

---

### 12. Section 3.1, Theorem 11, Equation (29) (`Dowling.tex:497-501`) — Complete Homogeneous Symmetric Polynomial Expansion

- **Printed claim**: $D^{\lambda, x}_{m, r}(n) = \sum_{k=0}^n \Bigl[\sum_{e_0 + e_1 + \dots + e_k = n - k} r^{e_0} (r + m)^{e_1} \cdots (r + k m)^{e_k}\Bigr] x^k$.
- **Note**: Because $D^{\lambda, x}_{m, r}(n) = \sum_{k=0}^n (\lambda x)^k W_{m, r}(n, k)$, the outer power must be $(\lambda x)^k$ rather than $x^k$. At $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(1) = 3$, whereas the printed sum evaluates to $2$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_completeHomogeneous_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_completeHomogeneous` (`HigherDowlingNonDeg.lean`).

---

### 13. Section 3.1, Theorem 12, Equation (30) (`Dowling.tex:507-511`) — Cesàro Integral for Higher-Order $r$-Dowling Polynomials

- **Printed claim**: For $n, \lambda, r \ge 0$ and $m, x \ge 1$, $D^{x, \lambda}_{m, r}(n) = \frac{2 n!}{\pi e^{x\lambda / m}}\, \mathrm{Im}\int_0^\pi e^{\frac{e^{x\lambda m i\theta}}{m}} e^{r e^{i\theta}} \sin(n\theta)\, d\theta$.
- **Note**: At $n = 0$ (e.g., $(n, \lambda, x, m, r) = (0, 1, 1, 1, 1)$), $\sin(0 \cdot \theta) = 0$ makes the integral $0 \ne 1 = D^{1, 1}_{1, 1}(0)$; moreover for $n \ge 1$ ($m \ne 0$) the first exponential factor from $\exp\bigl(\frac{\lambda x}{m}(e^{m e^{i\theta}} - 1)\bigr)$ must be $\exp\bigl(\frac{\lambda x}{m} e^{m e^{i\theta}}\bigr)$ rather than $\exp\bigl(e^{x\lambda m i\theta}/m\bigr)$ (at $(n, \lambda, x, m, r) = (1, 1, 1, 1, 1)$, the printed formula evaluates to $2 / e \ne 2 = D^{1, 1}_{1, 1}(1)$).
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_erratum_counterexample` (`HigherDowlingNonDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_eq` and `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_eq_nat` (`HigherDowlingNonDeg.lean`).

---

### 14. Section 4, Theorem 3, Equation (34) (`Dowling.tex:551-555`) — Degenerate Shift Recurrence

- **Printed claim**: For $n \ge 0$ and $\alpha, x, m, r \in \mathbb{Z}^+$ with $\alpha \mid m$ and $\alpha \mid r$, $D^{\lambda, x}_{m, r}(n + 1; \alpha) = r D^{\lambda, x}_{m, r - \alpha}(n; \alpha) + x\lambda D^{\lambda, x}_{m + r - \alpha, r}(n; \alpha)$.
- **Note**: Merging the cell of ball $n + 1$ with the special cell adds $m - \alpha$ compartments to the special cell ($r \mapsto m + r - \alpha$) while leaving ordinary cells of size $m$ unchanged, so the second term must be $D^{\lambda, x}_{m, m + r - \alpha}(n; \alpha)$. At $(n, \lambda, x, \alpha, m, r) = (1, 1, 1, 1, 2, 2)$ (satisfying $\alpha, x, m, r \in \mathbb{Z}^+$ and $\alpha \mid m, r$), $D^{1, 1}_{2, 2}(2; 1) = 8$, whereas the printed right-hand side evaluates to $7$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift_erratum_counterexample` (`HigherDowlingDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift` and `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift_nat` (`HigherDowlingDeg.lean`).

---

### 15. Section 4, Theorem 4, Equation (35) (`Dowling.tex:565-569`) — Degenerate Binomial Split Recurrence

- **Printed claim**: For $n \ge 0$ and $\alpha, x, m, r \in \mathbb{Z}^+$ with $\alpha \mid m$ and $\alpha \mid r$, $D^{x, \lambda}_{m, r}(n + 1; \alpha) = r D^{x, \lambda}_{m, r - \alpha}(n; \alpha) + x\lambda \sum_{i=0}^n \binom{n}{i} (m + r \mid \alpha)_i B_{n - i}(\alpha, m, 0, x)$.
- **Note**: Differentiating $e_\alpha^r(X)\exp(\lambda x\frac{e_\alpha^m(X)-1}{m})$ produces $(m + r - \alpha)_{i, \alpha}$ (rather than $(m + r)_{i, \alpha}$) and polynomial argument $\lambda x$ in $B_{n - i}(\lambda x, \alpha, m, 0) = D^{\lambda, x}_{m, 0}(n - i; \alpha)$ (rather than $x$). Under all standing hypotheses ($\alpha, x, m, r \in \mathbb{Z}^+$, $\alpha \mid m, r$):
  1. At $(n, \lambda, x, \alpha, m, r) = (1, 1, 1, 1, 1, 1)$, $D^{1, 1}_{1, 1}(2; 1) = 3$, whereas the printed right-hand side evaluates to $4$.
  2. At $(n, \lambda, x, \alpha, m, r) = (1, 3, 1, 1, 2, 2)$, $D^{3, 1}_{2, 2}(2; 1) = 26$, whereas the printed right-hand side evaluates to $23$ (and fixing only one of the two defects gives $29$ or $20$).
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_deg_succ_split_erratum_counterexample` (`HigherDowlingDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_deg_succ_split` and `Papers.arxiv_2510_20684.higherDowling_deg_succ_split_higherDowling` (`HigherDowlingDeg.lean`).

---

### 16. Section 4, Theorem 5, Equation (36) (`Dowling.tex:579-583`) — Degenerate Generalized Bell Convolution

- **Printed claim**: For $n \ge 0$ and $\alpha, x, m, r \in \mathbb{Z}^+$ with $\alpha \mid m$ and $\alpha \mid r$, $D^{\lambda, x}_{m, r}(n; \alpha) = \sum_{i=0}^n \binom{n}{i} \lambda^i B_i(\alpha, m, 0, x) (r \mid \alpha)_{n - k}$.
- **Note**: Beyond the unbound subscript $n - k$ (intended $n - i$, as written in the proof at `Dowling.tex:585`), sectioning non-distinguished blocks across $\lambda$ sections scales the polynomial variable inside $B_i$ to $B_i(\lambda x, \alpha, m, 0)$ rather than multiplying outside by $\lambda^i$. At $(n, \lambda, x, \alpha, m, r) = (2, 2, 1, 1, 2, 2)$ (satisfying $\alpha, x, m, r \in \mathbb{Z}^+$ and $\alpha \mid m, r$), $D^{2, 1}_{2, 2}(2; 1) = 16$, whereas $\sum_{i=0}^2 \binom{2}{i} 2^i B_i(1, 1, 2, 0) (2)_{2 - i, 1} = 18$.
- **Counterexample**: `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_erratum_counterexample` (`HigherDowlingDeg.lean`).
- **Formalized statement**: `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_genBell_zero` (`HigherDowlingDeg.lean`).

---

### 17. Section 5 (`Dowling.tex:596-673`) — Hsu–Chu Asymptotics and Explicit Weights $W(n, e)$

- **Printed claims**:
  1. Equation (38) (`Dowling.tex:599`) states $\frac{1}{(\lambda)_n}[z^n](\lambda(z))^\lambda = \sum_{e=0}^r \frac{W(n, e)}{(\lambda - n + e)_e} + o\!\left(\frac{W(n, r)}{(\lambda - n + r)_r}\right)$ (printing $(\lambda(z))^\lambda$ for $(\Theta(z))^\lambda$) without non-vanishing hypotheses on $W(n, r)$.
  2. Equations (40)–(41), Equation (42), and the five-term expansion (`Dowling.tex:608-618, 673`) identify $(\Theta(t))^\lambda = e_\alpha^{r\lambda}(z)\exp\bigl(x\lambda\frac{e_\alpha^m(z) - 1}{m}\bigr)$ with $\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n; \alpha)\frac{z^n}{n!}$.
  3. The explicit evaluations of $W(n, 0), \dots, W(n, 4)$ (`Dowling.tex:623-670`) write $D^{\lambda, x}_{m, r}$ instead of $D^{1, x}_{m, r}$, print $D(5; \alpha)/2!$ instead of $D(2; \alpha)/2!$ in $W(n, 3)$ (`Dowling.tex:639`), and insert a spurious $1/2!$ factor on the $(n - 6)!$ cross term $m_1^{n - 6} m_2 m_4$ in $W(n, 4)$ (`Dowling.tex:663`).
- **Discrepancies & Counterexamples**:
  1. If $W(n, K) = 0$ (for $\Theta(z) = 1 + z + z^3$ at $n = 3, K = 1$), $W(3, 1) = 0$ while the remainder equals $\frac{1}{(\lambda - 1)(\lambda - 2)} \ne 0$, so the little-$o$ bound fails: `Papers.arxiv_2510_20684.hsuChu_vanishing_weight_counterexample` (`Asymptotics.lean`).
  2. Raising $\Theta(z) = e_\alpha^r(z)\exp(x\frac{e_\alpha^m(z)-1}{m})$ to the power $\lambda$ shifts $r \mapsto r\lambda$, generating $D^{\lambda, x}_{m, r\lambda}(n; \alpha)$ rather than $D^{\lambda, x}_{m, r}(n; \alpha)$ (at $(n, \lambda, r, x, m, \alpha) = (1, 2, 1, 1, 1, 1)$, $D^{2, 1}_{1, 2}(1; 1) = 4 \ne 3 = D^{2, 1}_{1, 1}(1; 1)$): `Papers.arxiv_2510_20684.higherDowling_shift_erratum_counterexample` (`Asymptotics.lean`).
  3. Substituting $D^{\lambda, x}_{m, r}$ for $D^{1, x}_{m, r}$ in $W(n, e)$ (`2 ≠ 3` at $(\lambda, x, \alpha, m, r, n) = (2, 1, 1, 1, 1, 1)$), printing $D(5; \alpha)/2!$ in $W(n, 3)$ ($W(6, 3) = 311/16$ vs. literal printed $2788745/16$ at $(\lambda, x, \alpha, m, r) = (1, 1, 0, 1, 1)$), and inserting $1/2!$ on $m_1^{n-6} m_2 m_4$ in the five-term $W(n, 4)$ formula ($W(8, 4) = 35/24$ vs. literal printed $29/24$ at $m_k = 1$) all fail: `Papers.arxiv_2510_20684.hsuChuWeight_wrong_lambda_counterexample` (`Asymptotics.lean`), `Papers.arxiv_2510_20684.hsuChuWeight_three_erratum_counterexample` (`Asymptotics.lean`), and `Papers.arxiv_2510_20684.hsuChuWeight_four_erratum_counterexample` (`AsymptoticsWeights.lean`).
- **Amended statements**: `Papers.arxiv_2510_20684.hsuChu_asymptotic`, `Papers.arxiv_2510_20684.higherDowlingEGF_one_pow`, `Papers.arxiv_2510_20684.higherDowling_asymptotic_zero`, `Papers.arxiv_2510_20684.higherDowling_five_term_asymptotic`, `Papers.arxiv_2510_20684.higherDowling_asymptotic_of_dvd`, `Papers.arxiv_2510_20684.higherDowling_five_term_asymptotic_of_dvd` (`Asymptotics.lean`), and `Papers.arxiv_2510_20684.hsuChuWeight_zero` through `Papers.arxiv_2510_20684.hsuChuWeight_four` (`AsymptoticsWeights.lean`).

## Source & Attribution

- **Title**: *Higher Order r-Dowling polynomials*
- **Author(s)**: Funani Sinethemba, Ndiweni Odilo, Nkonkobe Sithembele
- **Copyright**: Copyright © 2025 Funani Sinethemba, Ndiweni Odilo, Nkonkobe Sithembele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20684 (`arXiv:2510.20684`, version `arXiv:2510.20684v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
