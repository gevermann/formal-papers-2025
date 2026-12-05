# Weighted Inequality of Integral Operators Induced by Hardy Kernels (`arXiv:2504.09992v1`)

Lean 4 formalization of Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy kernels* (`arXiv:2504.09992v1`, 2025).

## Overview

For $\alpha > 0$, the Hardy-kernel integral operator on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ with normalized area measure $dA(z) = \frac{1}{\pi}\,dx\,dy$ is

$$(K_\alpha f)(z) = \int_{\mathbb{D}} \frac{f(\lambda)}{(1 - z\overline{\lambda})^\alpha}\,dA(\lambda).$$

Given $1 < p, p' < \infty$ with $\frac{1}{p} + \frac{1}{p'} = 1$, a positive integrable weight $\omega$ on $\mathbb{D}$, and its dual weight $\sigma = \omega^{1 - p'}$, the one-weight Hardy-kernel characteristic is

$$[\omega]_{p,\alpha} = \sup_{I \subseteq \mathbb{T}} \frac{|Q_I|_\omega |Q_I|_\sigma^{p - 1}}{|Q_I|^{p\alpha / 2}},$$

where $Q_I = \{z \in \mathbb{D} : z/|z| \in I,\; 1 - |I| < |z| < 1\}$ is the Carleson box associated with an interval $I \subseteq \mathbb{T}$ of normalized arc length $|I| \in (0, 1]$. When both $\omega$ and $\sigma$ satisfy the Euclidean doubling condition on $\mathbb{D}$, Theorem 1.1 characterizes $L^p(\omega)$ boundedness of $K_\alpha$ by finiteness of $[\omega]_{p,\alpha}$, confirming a conjecture of Guo and Wang for $\alpha = 1, p = 2$ in the doubling regime.

## Module Map

| File | Description |
|:--- |:--- |
| [`Papers/arxiv-2504.09992.lean`](Papers/arxiv_2504_09992/) | Top-level module re-exporting `Defs`, `Sufficiency`, `Necessity`, `Counterexample`, and `Main`. |
| [`Papers/arxiv-2504.09992/Defs.lean`](Papers/arxiv_2504_09992/Defs.lean) | Disk weights (`IsDiskWeight`), weighted measures (`weightedDiskMeasure`), dual weights (`dualDiskWeight`), Euclidean doubling (`IsDoublingDiskWeight`), reverse doubling (`HasReverseDoubling`), $[\omega]_{p,\alpha}$ (`hardyKernelWeightChar`), $K_\alpha$ (`hardyKernelOp`), dyadic box and maximal operators (`dyadicBoxOp`, `dyadicWeightedMaximalOp`), Sawyer's two-weight duality equivalences, and the `MeasureTheory.Lp` bounded-operator equivalence. |
| [`Papers/arxiv-2504.09992/Sufficiency.lean`](Papers/arxiv_2504_09992/Sufficiency.lean) | Two-sided Carleson-box area and kernel estimates, Mei's two-grid covering ($\beta \in \{0, 1/3\}$), pointwise domination of $K_\alpha$ by $T_\alpha^0 + T_\alpha^{1/3}$ (Lemma 2.2), uniform $L^p(\omega)$ bound for $M_\omega^\beta$ (Lemma 2.3), proof that doubling implies reverse doubling, reverse-doubling Carleson embedding (Lemma 2.4), and $L^p(\omega)$ boundedness of $T_\alpha^\beta$ and $K_\alpha$ when $[\omega]_{p,\alpha} < \infty$. |
| [`Papers/arxiv-2504.09992/Necessity.lean`](Papers/arxiv_2504_09992/Necessity.lean) | Lower bound for $K_\alpha g$ on shifted Carleson boxes $Q_J$ (Lemma 2.1), unconditional necessity of dual-weight integrability and the shifted-box Carleson bound without doubling, and same-box necessity $[\omega]_{p,\alpha} < \infty$ when $\omega$ is doubling. |
| [`Papers/arxiv-2504.09992/Counterexample.lean`](Papers/arxiv_2504_09992/Counterexample.lean) | Explicit weight at $p = p' = 2, \alpha = 1$ with `IsDiskWeight ω` and `IsDiskWeight (dualDiskWeight 2 ω)` whose shifted-box suprema are finite for every integer shift $d \ge 3$ and threshold $\theta_0 \in (0, 1/(2d)]$ while $[\omega]_{2,1} = \infty$. |
| [`Papers/arxiv-2504.09992/Main.lean`](Papers/arxiv_2504_09992/Main.lean) | Main characterization (Theorem 1.1), doubling/reverse-doubling equivalence (Remark 1.1), Guo–Wang $p = 2, \alpha = 1$ specialization, and joint non-vacuity verification on the non-constant radial weight $\omega_{\mathrm{quad}}(z) = 1 + \|z\|^2$. |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2504_09992` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

| Source (`arXiv:2504.09992v1`) | Lean Declaration | File | Role |
|:--- |:--- |:--- |:--- |
| Section 1, $(K_\alpha f)(z)$ and $\mathcal{K}_\alpha(z,\lambda)$ | `hardyKernel`, `hardyKernelOp` | `Defs.lean` | Definition |
| Section 1, weight $\omega$, $L^p(\omega)$, $\sigma = \omega^{1-p'}$ | `IsDiskWeight`, `weightedDiskMeasure`, `dualDiskWeight` | `Defs.lean` | Definition |
| Section 1, Carleson box $Q_I$ and doubling condition | `carlesonSquare`, `IsDoublingDiskMeasure`, `IsDoublingDiskWeight` | `Defs.lean` | Definition |
| Section 1, characteristic $[\omega]_{p,\alpha}$ | `hardyKernelWeightChar` | `Defs.lean` | Definition |
| Section 1, boundedness $K_\alpha : L^p(\omega) \to L^p(\omega)$ | `IsBoundedHardyKernelOp`, `isBoundedHardyKernelOp_iff_exists_continuousLinearMap` | `Defs.lean` | Definition & equivalence |
| Section 1, Theorem 1.1 | `isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top` | `Main.lean` | Theorem |
| Section 1, Remark 1.1 | `isBoundedHardyKernelOp_iff_of_isDoubling_and_hasReverseDoubling`, `isBoundedHardyKernelOp_of_hasReverseDoubling` | `Main.lean`, `Sufficiency.lean` | Theorem |
| Section 1, Guo–Wang conjecture ($\alpha = 1, p = 2$) | `isBoundedHardyKernelOp_one_two_iff` | `Main.lean` | Theorem |
| Section 2.1, Sawyer's duality & weak-type estimate | `isBoundedHardyKernelOp_iff_weighted`, `weakType_weightedHardyKernelOp` | `Defs.lean`, `Necessity.lean` | Equivalence & lemma |
| Section 2.1, Lemma 2.1 | `hardyKernelOp_lowerBound_shiftedBox`, `exists_shiftedBox_hardyKernelOp_lowerBound` | `Necessity.lean` | Theorem |
| Section 2.1, necessity of $[\omega]_{p,\alpha} < \infty$ | `integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`, `hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`, `exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top` | `Necessity.lean`, `Counterexample.lean` | Theorem & counterexample |
| Section 2.2, dyadic systems $\mathcal{D}^0, \mathcal{D}^{1/3}$ and operators $T_\alpha^\beta$ | `dyadicArc`, `dyadicSquare`, `dyadicBoxOp`, `weightedDyadicBoxOp` | `Defs.lean` | Definition |
| Section 2.2, Lemma 2.2 | `norm_hardyKernelOp_le_dyadicBoxOp_norm`, `norm_hardyKernelOp_le_dyadicBoxOp` | `Sufficiency.lean` | Theorem |
| Section 2.2, maximal operator $M_\omega^\beta$ and Lemma 2.3 | `dyadicWeightedMaximalOp`, `exists_dyadicWeightedMaximalOp_eLpNorm_le` | `Defs.lean`, `Sufficiency.lean` | Definition & theorem |
| Section 2.2, reverse doubling and doubling $\implies$ reverse doubling | `carlesonBottomHalf`, `HasReverseDoubling`, `IsDoublingDiskWeight.hasReverseDoubling` | `Defs.lean`, `Sufficiency.lean` | Definition & theorem |
| Section 2.2, Lemma 2.4 (Carleson embedding) | `exists_carlesonEmbedding_tsum_le`, `exists_carlesonEmbedding_tsum_le_real` | `Sufficiency.lean` | Theorem |
| Section 2.2, bilinear estimate and sufficiency of Theorem 1.1 | `integral_weightedDyadicBoxOp_mul_le`, `isBoundedDyadicBoxOp_of_hasReverseDoubling`, `isBoundedHardyKernelOp_of_isDoublingDiskWeight` | `Sufficiency.lean` | Theorem |

## Scope

- Every theorem and lemma in `Papers/arxiv-2504.09992/` is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- For the subtlety in Section 2.1 regarding whether the necessity direction holds without doubling, see `## Formalization Notes`.

## Formalization Notes

The notes below record a mathematical clarification identified during the formalization of Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy kernels* (`arXiv:2504.09992v1`).

### Section 2.1 & Remark 1.1: Shifted-Box vs. Same-Box Necessity Without Doubling

#### Location in Source

- `main.tex`, Section 2.1, lines 389–393:
  > Denote $C_2 = (A / C_1)^p$, then we have
  > $$\frac{|Q_J|_\omega |Q_I|_\sigma^{p-1}}{|Q_I|^{\frac{p\alpha}{2}}} \leqslant C_2.$$
  > Since $|I| = |J|$ by Lemma 2.1,
  > $$\sup_{I \subset \mathbb{T},\text{ interval}} \frac{|Q_I|_\omega |Q_I|_\sigma^{p-1}}{|Q_I|^{\frac{p\alpha}{2}}} \leqslant C_2 < \infty.$$
- `main.tex`, Section 1, Remark 1.1, lines 255–257:
  > The only if part holds without requiring the doubling conditions.

#### Mathematical Issue

In Lemma 2.1, the test box $Q_I$ ($I = (0, \theta)$) and the evaluation box $Q_J$ ($J = (d\theta, (d+1)\theta)$ with $d \ge 3$) are disjoint Carleson boxes of equal arc length $|J| = |I| = \theta$. Testing the weak-type $(p, p)$ bound for $K_{\alpha, \sigma}$ on $\chi_{Q_I}$ therefore yields an upper bound on the **shifted-box** quantity

$$\frac{|Q_J|_\omega |Q_I|_\sigma^{p-1}}{|Q_I|^{p\alpha/2}} \le C_2$$

for small intervals $I$ and shifted intervals $J = I + d|I|$. Equal Euclidean arc length $|I| = |J|$ implies $|Q_I| = |Q_J|$ for unweighted normalized area, but for a general non-doubling weight $\omega$ it does not bound $|Q_I|_\omega$ in terms of $|Q_J|_\omega$.

#### Counterexample Witness

In [`Papers/arxiv-2504.09992/Counterexample.lean`](Papers/arxiv_2504_09992/Counterexample.lean), theorem `Papers.arxiv_2504_09992.exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top` constructs an explicit weight $\omega$ on $\mathbb{D}$ at $p = p' = 2$, $\alpha = 1$ on pairwise disjoint Carleson boxes $Q_{I_k}$ ($I_k = [2^{-(k+1)}, 2^{-(k+1)} + 2^{-(4k+12)})$, $\ell_k = 2^{-(4k+12)}$) by setting $\omega(z) = \ell_k^{-3/2}$ on the top halves $T_{1/2}(Q_{I_k})$, $\omega(z) = \ell_k^{3/2}$ on the bottom halves $B_{I_k}$, and $\omega(z) = 1$ outside $\bigcup_k Q_{I_k}$:

1. Both $\omega$ and its dual weight $\sigma = \omega^{-1}$ are strictly positive and integrable on $\mathbb{D}$ (`IsDiskWeight ω` and `IsDiskWeight (dualDiskWeight 2 ω)`).
2. For every integer shift $d \ge 3$ and threshold $\theta_0 \in (0, 1/(2d)]$, any shifted pair $(Q_I, Q_{I + d|I|})$ with $|I| \le \theta_0$ avoids landing simultaneously in the high-$\omega$ top half and high-$\sigma$ bottom half of the same $Q_{I_k}$, yielding a uniform finite shifted-box bound
   $$\sup_{a \in \mathbb{R},\; 0 < |I| \le \theta_0} \frac{|Q_{I + d|I|}|_\omega |Q_I|_{\omega^{-1}}}{|Q_I|} \le C_2(d) < \infty.$$
3. On each unshifted box $Q_{I_k}$, however, the top half contributes $|Q_{I_k}|_\omega \ge \frac{1}{4}\ell_k^{-3/2} \ell_k^2 = \frac{1}{4}\ell_k^{1/2}$ while the bottom half contributes $|Q_{I_k}|_{\omega^{-1}} \ge \frac{1}{2}\ell_k^{-3/2} \ell_k^2 = \frac{1}{2}\ell_k^{1/2}$, so
   $$\frac{|Q_{I_k}|_\omega |Q_{I_k}|_{\omega^{-1}}}{|Q_{I_k}|} \ge \frac{1}{16}\ell_k^{-1} = \frac{1}{16} 2^{4k+12} \xrightarrow{k \to \infty} \infty,$$
   giving $[\omega]_{2,1} = \infty$.

#### Sharp Resolution in the Formalization

- **Unconditional necessity without doubling**: [`Papers/arxiv-2504.09992/Necessity.lean`](Papers/arxiv_2504_09992/Necessity.lean), theorem `integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`, proves that boundedness of $K_\alpha$ on $L^p(\omega)$ for any `IsDiskWeight ω` implies `Integrable (dualDiskWeight p' ω) diskArea` and the uniform shifted-box Carleson bound for all small boxes.
- **Same-box necessity under doubling**: Under the Euclidean doubling hypothesis on $\omega$ (`IsDoublingDiskWeight ω`) assumed in Theorem 1.1, `weightedDiskMeasure_carlesonSquare_le_shifted` covers $Q_I$ by finitely many Euclidean doublings of a ball inside $Q_J$, yielding $|Q_I|_\omega \le K |Q_J|_\omega$ and hence $[\omega]_{p,\alpha} < \infty$ (`hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`). Thus Theorem 1.1 (`isBoundedHardyKernelOp_iff_hardyKernelWeightChar_lt_top`) holds unconditionally as stated.

## Source & Attribution

- **Title**: *Weighted inequality of integral operators induced by Hardy kernels*
- **Creators / Authors**: Zipeng Wang, Kenan Zhang
- **Source**: `arXiv:2504.09992v1` (submitted 2025-04-14), <https://arxiv.org/abs/2504.09992>
- **Copyright**: Copyright © 2025 Zipeng Wang and Kenan Zhang.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties of any kind; see Section 5 of the CC BY 4.0 legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization is an adapted work (AI-generated Lean 4 code and documentation) derived from the LaTeX preprint `arXiv:2504.09992v1`; mathematical statements and proofs have been translated and formalized into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or licensors is implied.
