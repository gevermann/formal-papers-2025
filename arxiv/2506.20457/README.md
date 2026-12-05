# A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs (`arXiv:2506.20457`)

Formalization in Lean 4 of the mathematical definitions, Sumudu transform operational rules, He and Adomian decomposition polynomials, Banach-space convergence theorems, meshless Gaussian radial basis function collocation analysis, and nonlinear fractional PDE applications from Maryam Jalili, *A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and Comparative Analysis* (`arXiv:2506.20457v2`, 2025).

## Formalization Notes

Statement discrepancies and typographical notes identified while formalizing Maryam Jalili, *A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and Comparative Analysis* (`arXiv:2506.20457v2`, `Template-HPSTM.tex`).

1. **Sign omission in the HPSTM component recurrence (`Section 2.1`)**
   - **Source text**: The inverse-Sumudu equation in `Section 2.1` states $u(x,t) = G(x,t) - S^{-1}\{u^\alpha S[R u(x,t) + N u(x,t)]\}$, whereas the coefficient-matching display immediately following He's polynomials writes $u_n = S^{-1}\{u^\alpha S(R[u_{n-1}(x,t)] + H_{n-1}(u))\}$ without the leading minus sign (while `Section 2.3` retains the minus sign $u_{n+1} = -J^\alpha(R[u_n] + A_n)$, and `Section 3` Examples 2–3 use the signed recurrence).
   - **Formalization & witness**: `Papers.arxiv_2506_20457.hpstmRecurrenceSeq` in `Papers/arxiv_2506_20457/HPSTMConvergence.lean` retains the minus sign of the inverse-Sumudu equation, preserving `hpstmRecurrenceSeq_eq_admRecurrenceSeq` and `sum_hpstmRecurrenceSeq_succ`. `Papers.arxiv_2506_20457.hpstm_signless_recurrence_mismatch` (`Papers/arxiv_2506_20457/ErrataWitnesses.lean`) verifies that omitting the minus sign violates the first-order Volterra balance $u_0 + u_1 = G - J(R u_0 + N u_0)$ even for $G = 1$, $J = \mathrm{id}$, $R = \mathrm{id}$, $N = 0$.

2. **Omitted outer spatial derivative in displayed He polynomials for Example 1 (`Section 3`, Example 1)**
   - **Source text**: The fractional porous medium PDE in `Section 3`, Example 1 is $D_t^\alpha u(x,t) = (u(x,t) u_x(x,t))_x$, so the nonlinear operator is $N[u] = (u u_x)_x$. The displayed He polynomials write $H_0(u) = u_0 u_{0x}$ and $H_1(u) = u_0 u_{1x} + u_1 u_{0x}$, omitting the outer $\partial_x$ derivative, while the subsequent recurrence evaluation gives $u_1(x,t) = t^\alpha / \Gamma(\alpha + 1)$ and $u_2(x,t) = 0$ from the differentiated flux $(u u_x)_x$.
   - **Formalization & witness**: `Papers.arxiv_2506_20457.riemannLiouvilleIntegral_porousMedium_H0`, `riemannLiouvilleIntegral_porousMedium_H1`, and `porousMediumApprox_solves_caputoPDE` (`Papers/arxiv_2506_20457/Applications.lean`) formalize the full operator $(u u_x)_x$ and prove exactness of $u(x,t) = x + t^\alpha / \Gamma(\alpha + 1)$ for all $0 < \alpha \le 1$. `Papers.arxiv_2506_20457.porousMedium_unDifferentiated_H0_mismatch` (`Papers/arxiv_2506_20457/ErrataWitnesses.lean`) confirms at $\alpha = 1, x = 2, t = 1$ that $J^1(u_0 u_{0x}) = 2 \ne 1 = J^1((u_0 u_{0x})_x)$.

3. **Gamma-ratio and factorial factors in third-order terms of Examples 2 and 3 (`Section 3`, Examples 2 and 3)**
   - **Source text**: In the third-order iterate $u_3 = J^\alpha(u_{2,xx} + \dots)$, the quadratic terms $u_0 u_1^2$ (Example 2) and $-6 u_1^2$ (Example 3) carry the time factor $(t^\alpha / \Gamma(\alpha + 1))^2 = t^{2\alpha} / \Gamma(\alpha + 1)^2$, whose Riemann–Liouville fractional integral $J^\alpha$ contributes the factor $\frac{\Gamma(2\alpha + 1)}{\Gamma(\alpha + 1)^2}$ before $\frac{t^{3\alpha}}{\Gamma(3\alpha + 1)}$; in `Section 3`, Examples 2 and 3 this ratio was omitted, and in the $\alpha = 1$ specializations the factorial denominators $1 / \Gamma(2\alpha + 1) = 1/2!$ and $1 / \Gamma(3\alpha + 1) = 1/3!$ were omitted.
   - **Formalization & witness**: `Papers.arxiv_2506_20457.heatTransfer_step3`, `heatTransferApprox3_one`, `fisher_step3`, and `fisherApprox3_one` (`Papers/arxiv_2506_20457/Applications.lean`) formalize the exact Riemann–Liouville recurrence for $u_0, u_1, u_2, u_3$ with the exact $\frac{\Gamma(2\alpha + 1)}{\Gamma(\alpha + 1)^2}$ factor and exact factorial denominators at $\alpha = 1$. `Papers.arxiv_2506_20457.heatTransfer_alphaOne_coeff_mismatch` and `fisher_alphaOne_coeff_mismatch` (`Papers/arxiv_2506_20457/ErrataWitnesses.lean`) verify at $\alpha = 1, x = 0, t = 1$ that the exact four-term series sums (`-185` in Example 2; `11 / 24` in Example 3) differ from the printed polynomials (`-1013` and `-13 / 8`).

## Source & Attribution

- **Title**: *A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and Comparative Analysis*
- **Author(s)**: Maryam Jalili
- **Copyright**: Copyright © 2025 Maryam Jalili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20457 (`arXiv:2506.20457v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - **Section 1 (Basic Definitions and Preliminaries: Definitions 1–5 & Table 1)**: Sumudu transform $S[f](u) = \frac{1}{u}\int_0^\infty e^{-t/u} f(t)\,\mathrm{d}t$ on exponentially bounded functions (`IsSumuduClass`), Bromwich inversion, all 12 rows of Table 1, weighted power spaces $C_\mu$ and $C_\mu^m$, Riemann–Liouville fractional integral $J^\alpha$ and Caputo fractional derivative $D^\alpha$ properties, and the Sumudu transform formula for Caputo fractional derivatives.
  - **Section 2.1–2.4 (Theorems 1–2)**: He's homotopy perturbation polynomials $H_n$ and Adomian decomposition polynomials $A_n$, Faà di Bruno agreement between infinite-series and truncated homotopy polynomials, Cauchy-convolution and closed-form polynomial formulas, term-by-term equivalence of HPSTM and ADM recurrences, Banach-space geometric Cauchy and series convergence theorems (Theorems 1 and 2), Riemann–Liouville Volterra contraction on $C([0, T], \mathbb{R})$, and Caputo FPDE recovery.
  - **Section 2.5–2.6 (Meshless RBF Method)**: Gaussian radial basis function $\phi(r) = \exp(-\varepsilon^2 r^2)$, strict positive definiteness of the Gaussian collocation matrix at pairwise distinct nodes ($\varepsilon \ne 0$), nodal interpolation unisolvency, Gaussian RKHS native-space power-function and fill-distance convergence bounds, and the $N = 100$, $\varepsilon = 0.1$ unit-interval benchmark.
  - **Section 3 (Examples 1–3)**: HPSTM/ADM series constructions for the nonlinear fractional porous medium PDE (proved exact for all $0 < \alpha \le 1$), the nonlinear fractional heat transfer PDE ($D_t^\alpha u = u_{xx} - 2u^3$), and the nonlinear fractional Fisher PDE ($D_t^\alpha u = u_{xx} + 6u(1 - u)$, including exactness of the traveling-wave solution at $\alpha = 1$).
- **Empirical / numerical items outside scope**: Floating-point Mathematica 12.3 evaluation tables (Tables 2–10), runtime benchmarks, sensitivity percentages, and numerical comparison figures (`ex1_plot.png`–`ex3_plot.png`, referenced in Figures 1–3 but absent from the arXiv source archive) are numerical experiments rather than mathematical theorems and are not formalized as empirical claims.

## Module Structure

| Module | Paper Section | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_20457.lean` | All | Root export module re-exporting all formalization leaves |
| `Papers/arxiv_2506_20457/SumuduTransform.lean` | Section 1 (Basic Definitions and Preliminaries) | Sumudu transform (`IsSumuduClass`, `sumuduTransform`, `invSumuduTransform`), all 12 rows of Table 1, $C_\mu$ and $C_\mu^m$ spaces, Riemann–Liouville & Caputo operators, and $S[D_t^\alpha f]$ |
| `Papers/arxiv_2506_20457/Polynomials.lean` | Sections 2.1, 2.3, 3 | He's polynomials $H_n$, Adomian polynomials $A_n$, Faà di Bruno agreement, quadratic/cubic/Fisher formulas, and Banach-algebra series summation |
| `Papers/arxiv_2506_20457/HPSTMConvergence.lean` | Sections 2.1–2.4 | HPSTM and ADM recursive sequences, HPSTM = ADM equivalence, Banach-space convergence theorems (Theorems 1 & 2), Volterra contraction on $C([0, T], \mathbb{R})$, and Caputo FPDE recovery |
| `Papers/arxiv_2506_20457/RBFCollocation.lean` | Sections 2.5–2.6 | Meshless Gaussian RBF expansion, collocation positive definiteness & unisolvency, RKHS fill-distance convergence bounds, and $N = 100, \varepsilon = 0.1$ benchmark |
| `Papers/arxiv_2506_20457/Applications.lean` | Section 3 (Examples 1–3) | Nonlinear fractional porous medium, heat transfer, and Fisher PDE series solutions and exactness theorems |
| `Papers/arxiv_2506_20457/ErrataWitnesses.lean` | Sections 2.1, 3 | Compiling witnesses for the statement discrepancies documented in `## Formalization Notes` |
