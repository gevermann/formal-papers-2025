# Degenerations of $q$-Heun Equation (`arXiv:2505.06857v1`)

Lean 4 formalization of Chihiro Sato and Kouichi Takemura, *Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, submitted 2025-05-11), proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_06857`.

## Formalization Notes

Notes on fourteen minor typographical discrepancies (sign, factor, index, and gauge-direction adjustments) identified while formalizing Chihiro Sato and Kouichi Takemura, *Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, submitted 2025-05-11; `main.tex`). The first five items are accompanied by compiling counterexamples on genuine carriers satisfying all standing assumptions of the preprint in [`Papers/arxiv-2505.06857/ErrataWitnesses.lean`](Papers/arxiv_2505_06857/ErrataWitnesses.lean), and all fourteen are resolved in the corresponding Lean theorems.

### 1. Index Typo in the $z y(z)$ Coefficient of Eq. (1.9)

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 1, Eq. (1.9), line 196.
- **Note**: When specializing the $q\text{-P}(D_5^{(1)})$ scalar Lax equation $L_1 y(z) = 0$ to $f = \nu_4$, the numerator of the rational term in the coefficient of $z y(z)$ is printed as $(\nu_3 \nu_7 - \kappa_1)(\nu_4 \nu_7 - \kappa_1) / (\nu_1 \nu_2 \nu_4 \nu_7 \nu_8 g)$ (in 1-based indexing). Substituting $f = \nu_4$ into Eq. (1.8) instead yields $(\nu_4 \nu_7 - \kappa_1)(\nu_4 \nu_8 - \kappa_1)$ in the numerator (while the subsequent specialization to Eq. (1.10) already uses $\nu_8$).
- **Counterexample and formalization**: [`erratum_eq19_counterexample`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) exhibits nonzero rational parameters satisfying $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ with $q \neq 1$ where the printed formula fails while the amended formula holds; [`isQuadQShiftEqOn_d5LaxEq_nu4_iff`](Papers/arxiv_2505_06857/Defs.lean) proves the exact equivalence.

### 2. Gauge Transformation Direction Between Eqs. (2.2) and (2.3)

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 2, line 281.
- **Note**: Starting from Eq. (2.2) for $f(x)$, the text writes $f(x) = (q \tilde{\gamma}_1 x; q)_\infty g(x)$ to obtain Eq. (2.3) for $g(x)$. Under the $q$-Pochhammer recurrence $(q \tilde{\gamma}_1 x; q)_\infty = (1 - q \tilde{\gamma}_1 x)(q^2 \tilde{\gamma}_1 x; q)_\infty$, dividing out the $(1 - \tilde{\gamma}_1 x)$ factor in the $f(x/q)$ term requires $g(x) = (q \tilde{\gamma}_1 x; q)_\infty f(x)$ (equivalently $f(x) = g(x) / (q \tilde{\gamma}_1 x; q)_\infty$).
- **Counterexample and formalization**: [`erratum_eq22_gauge_direction_counterexample`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) shows that for $g(x) \equiv 1$ solving Eq. (2.3) on $\mathbb{C}$, $f_{\mathrm{printed}}(x) = (q \tilde{\gamma}_1 x; q)_\infty g(x)$ does not satisfy Eq. (2.2) at $x = 1/2$; [`isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff`](Papers/arxiv_2505_06857/Defs.lean) proves the exact equivalence under $g(x) = (q \tilde{\gamma}_1 x; q)_\infty f(x)$.

### 3. Leading Factor and $d$-Term Sign in the $q\text{-P}(A_4)$ Gauge Reduction (Eq. (3.5))

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 3.1, Eq. (3.5), line 386.
- **Note**: Substituting $y_1(x) = u(x) f(x/q)$ with $u(q x) = (x - a_1 t) u(x)$ into Eq. (3.4) cancels $q x - a_1 t$ and leaves $(x - a_1 t) f(q x) - (q^2 \kappa_1 x^2 - d x + (\theta_1 + \theta_2) t) f(x) + \kappa_1 \kappa_2 (q x - a_3)(x - a_2 t) f(x/q) = 0$, whereas Eq. (3.5) prints $(q x - a_1 t) f(q x)$ and $+d x f(x)$.
- **Counterexample and formalization**: [`erratum_murata_a4_gauge_counterexample`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) verifies the discrepancy on concrete rational parameters, and [`isQuadQShiftEqOn_murataA4_gauge`](Papers/arxiv_2505_06857/MurataLax.lean) (along with [`isQuadQShiftEqOn_murataA4_gauge_neg_d`](Papers/arxiv_2505_06857/MurataLax.lean) for $d' = -d$) proves the repaired gauge reduction.

### 4. Multiplicative Normalization in the $q\text{-P}(A_5)$ $\lambda \to 0$ Limit Ansatz

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 3.2, lines 435–441.
- **Note**: Writing $\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1} + d \lambda$ without rescaling the $O(\lambda)$ perturbation by $\frac{a_1 a_2 t}{q \theta_1}$ produces a coefficient $\frac{q^2 \theta_1^2}{a_1 a_2} d$ in front of $x y_1(q x)$ as $\lambda \to 0$, whereas the normalized ansatz $\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1}(1 + d \lambda)$ reproduces Eq. (3.13) with $q \theta_1 t d$.
- **Counterexample and formalization**: [`erratum_murata_a5_limit_counterexample`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) compares the two $\lambda \to 0$ limits explicitly, and [`tendsto_murataA5_coeffs_and_eq_zero`](Papers/arxiv_2505_06857/MurataLax.lean) (together with [`tendsto_murataA5_unrescaled_coeff`](Papers/arxiv_2505_06857/MurataLax.lean)) formalizes both limits.

### 5. Sign of the $y(z/q)$ Term in the $q\text{-P}(E_3^{(1)}; b)$ Lax Reduction

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.3, Eq. (4.7), line 898.
- **Note**: Expanding the scalar Lax equation for $q\text{-P}(E_3^{(1)}; b)$ at $f = \nu_4$ and clearing denominators yields $-q \nu_1 \nu_2 \nu_3 (z - \nu_4) y(z/q)$ (in 1-based indexing), whereas line 898 (and the unnumbered Section 4.8 summary table at line 1136) prints $+q \nu_1 \nu_2 \nu_3 (z - \nu_4) y(z/q)$.
- **Counterexample and formalization**: [`erratum_kny_e31b_sign_counterexample`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) exhibits nonzero rational parameters satisfying $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ where the amended equation holds and the $+q$ sign fails; [`isQuadQShiftEqOn_e31bLaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) proves the exact equivalence.

### 6. Spurious $2q\kappa_2$ and $-2q\kappa_2\lambda$ Terms in $q\text{-P}(A_4)$ Scalar Elimination ($b_2, b_1$)

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 3.1, Eq. (3.3), lines 369–372.
- **Note**: Expanding $(x - \lambda) A_{00}(q x) + (q x - \lambda) A_{11}(x)$ in the scalar elimination of $Y(q x) = A(x, t) Y(x)$ for $q\text{-P}(A_4)$ gives $b_2$ without $+2q\kappa_2$ and $b_1$ without $-2q\kappa_2\lambda$.
- **Formalization**: [`fst_qShift_eq_zero_of_murataA4`](Papers/arxiv_2505_06857/MurataLax.lean) proves the exact scalar elimination with the spurious terms omitted.

### 7. Missing $\lambda^{-1}$ Factor in $b_2$ for $q\text{-P}(A_5)$ Scalar Elimination

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 3.2, Eq. (3.8), line 408.
- **Note**: The last term of $b_2$ is printed as $-\frac{(\lambda - a_1 t)(\lambda - a_2 t)}{\mu}$, missing a factor of $\lambda^{-1}$; the exact scalar elimination has $-\frac{(\lambda - a_1 t)(\lambda - a_2 t)}{\mu \lambda}$.
- **Formalization**: [`fst_qShift_eq_zero_of_murataA5`](Papers/arxiv_2505_06857/MurataLax.lean) proves the exact scalar elimination with the $\lambda^{-1}$ factor restored.

### 8. Sign of the $d x$ Term in the $q\text{-P}(A_5)^\#$ Gauge Reduction

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 3.3, Eq. (3.18), line 473.
- **Note**: Under the parameter $d = q\kappa_1 a_3 + \frac{q\theta_1 t}{a_3} - \frac{a_3 - a_1 t}{\mu}$ of Eq. (3.17), the gauge reduction $f(x) = y_1(q x) / u(q x)$ with $u(q x) = (x - a_1 t) u(x)$ produces $-d x f(x)$ rather than $+d x f(x)$ (reconciled with Eq. (3.18) and the Section 3.8 summary table via $d' = -d$).
- **Formalization**: [`isQuadQShiftEqOn_murataA5Sharp_gauge`](Papers/arxiv_2505_06857/MurataLax.lean) and [`isQuadQShiftEqOn_murataA5Sharp_gauge_neg_d`](Papers/arxiv_2505_06857/MurataLax.lean) prove both sign conventions.

### 9. $q$-Factor and $1/g$ Sign in the $q\text{-P}(A_4^{(1)})$ Lax Reduction

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.1, Eq. (4.2), lines 846–849.
- **Note**: Clearing denominators in $L_1 y(z) = 0$ at $f = \nu_4$ yields $d_{\mathrm{exact}} = \frac{\nu_1 \{q \nu_2 \nu_3 (\nu_5 + \nu_6) + \kappa_2 \nu_4\}}{\kappa_2} - \frac{(\kappa_1 - \nu_4 \nu_7)(\kappa_1 - \nu_4 \nu_8)}{\nu_4 \nu_7 \nu_8 g}$, whereas Eq. (4.2) prints an extraneous $1/q$ factor on both terms and $+ \frac{(\kappa_1 - \nu_4 \nu_7)(\kappa_1 - \nu_4 \nu_8)}{q \nu_4 \nu_7 \nu_8 g}$ on the $1/g$ term.
- **Formalization**: [`isQuadQShiftEqOn_a41LaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) proves the exact equivalence.

### 10. Missing $q$ Factors and $-\nu_4$ Scaling in $q\text{-P}(E_3^{(1)}; a)$ Lax Reductions

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.2, Eqs. (4.4)–(4.5), lines 870–878.
- **Note**: In Eq. (4.4), the first term of $d$ is missing a $q$ factor in front of $\nu_2 \nu_3 (\nu_5 + \nu_6)$ and the $1/g$ term has an extraneous $1/q$ factor; the exact coefficient is $d_{\mathrm{exact}} = -\frac{\nu_1 \{q \nu_2 \nu_3 (\nu_5 + \nu_6) + \kappa_2 \nu_4\}}{\kappa_2} + \frac{\kappa_1 (\kappa_1 - \nu_4 \nu_7)}{\nu_4 \nu_7 \nu_8 g}$. In Eq. (4.5), applying the gauge $u(z) = (q z / \nu_4; q)_\infty y(z)$ yields $\frac{\kappa_1}{\nu_8}(1 - \frac{q z}{\nu_4})(z - \frac{\kappa_1}{\nu_7}) u(q z) + (\nu_1 z^2 + d_{\mathrm{exact}} z + \dots) u(z) - q \nu_1 \nu_2 \nu_3 \nu_4 u(z/q) = 0$, whereas Eq. (4.5) writes $(q z - \nu_4)$ without scaling the $u(z)$ and $u(z/q)$ terms by $-\nu_4$.
- **Formalization**: [`isQuadQShiftEqOn_e31aLaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) and [`isQuadQShiftEqOn_e31aLaxEq_nu4_qPochhammerInf_gauge_iff`](Papers/arxiv_2505_06857/KNYLax.lean) prove the exact equivalences.

### 11. $q$-Sign/Factor and $-\nu_4$ Scaling in $q\text{-P}(E_2^{(1)}; a)$ Lax Reductions

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.4, Eqs. (4.9)–(4.10), lines 913–926.
- **Note**: In Eq. (4.9), the coefficient of $z y(z)$ is $-\bigl(\frac{\nu_1 (q \nu_2 \nu_3 \nu_5 + \kappa_2 \nu_4)}{\kappa_2} + \frac{\kappa_1}{\nu_8 g}\bigr) = -q d$, whereas Eq. (4.9) prints $+d z y(z)$ (missing $-q$). In Eq. (4.10), the $q$-Pochhammer gauge $u(z) = (q z / \nu_4; q)_\infty y(z)$ gives $\frac{\kappa_1}{\nu_8} z (1 - \frac{q z}{\nu_4}) u(q z) + (\nu_1 z^2 - q d z + \frac{q \prod_{i=1}^5 \nu_i}{\kappa_2}) u(z) - q \nu_1 \nu_2 \nu_3 \nu_4 u(z/q) = 0$, whereas Eq. (4.10) omits $-q$ on $d$ and $-\nu_4$ on the $u(z)$ and $u(z/q)$ terms.
- **Formalization**: [`isQuadQShiftEqOn_e21aLaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) and [`isQuadQShiftEqOn_e21aLaxEq_nu4_qPochhammerInf_gauge_iff`](Papers/arxiv_2505_06857/KNYLax.lean) prove the exact equivalences.

### 12. Missing $q$ Factor in the $z y(z)$ Term of $q\text{-P}(E_2^{(1)}; b)$

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.5, Eq. (4.12), lines 941–946.
- **Note**: Clearing denominators in $L_1 y(z) = 0$ at $f = \nu_4$ gives $+q d z y(z)$ for $d = \frac{\nu_1 \nu_4}{q} + \frac{\kappa_1 - \nu_4 \nu_8}{q \nu_8 g}$, whereas Eq. (4.12) prints $+d z y(z)$.
- **Formalization**: [`isQuadQShiftEqOn_e21bLaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) proves the exact equivalence.

### 13. Missing $q$ Factor in the $z y(z)$ Term of $q\text{-P}(A_1^{(1)})$

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.6, Eq. (4.14), lines 960–965.
- **Note**: Clearing denominators in $L_1 y(z) = 0$ at $f = \nu_4$ gives $+q d z y(z)$ for $d = \frac{\kappa_1 - \nu_4 \nu_8}{q \nu_8 g}$, whereas Eq. (4.14) prints $+d z y(z)$.
- **Formalization**: [`isQuadQShiftEqOn_a11LaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) proves the exact equivalence.

### 14. Missing $q$ Factor and $-\nu_4$ Scaling in Another $q\text{-P}(A_1^{(1)} / A_7^{(1)})$

- **Source location**: `main.tex` (`arXiv:2505.06857v1`), Section 4.7, Eqs. (4.16)–(4.17), lines 981–993.
- **Note**: In Eq. (4.16), clearing denominators in $L_1 y(z) = 0$ at $f = \nu_4$ gives $-q d z y(z)$ for $d = \frac{\nu_1 \nu_4}{q} + \frac{\kappa_1}{q \nu_8 g}$, whereas Eq. (4.16) prints $-d z y(z)$. In Eq. (4.17), the $q$-Pochhammer gauge $u(z) = (q z / \nu_4; q)_\infty y(z)$ gives $\frac{\kappa_1}{\nu_8} z (1 - \frac{q z}{\nu_4}) u(q z) + (\nu_1 z^2 - q d z) u(z) - q \nu_1 \nu_2 \nu_3 \nu_4 u(z/q) = 0$, whereas Eq. (4.17) omits $q$ on $d$ and $-\nu_4$ on the $u(z)$ and $u(z/q)$ terms.
- **Formalization**: [`isQuadQShiftEqOn_a11AltLaxEq_nu4_iff`](Papers/arxiv_2505_06857/KNYLax.lean) and [`isQuadQShiftEqOn_a11AltLaxEq_nu4_qPochhammerInf_gauge_iff`](Papers/arxiv_2505_06857/KNYLax.lean) prove the exact equivalences.

## Source & Attribution

- **Title**: *Degenerations of $q$-Heun equation*
- **Author(s)**: Chihiro Sato, Kouichi Takemura
- **Copyright**: Copyright © 2025 Chihiro Sato, Kouichi Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06857 (`arXiv:2505.06857v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every formalizable definition, algebraic reduction, gauge transformation, $\lambda \to 0$ degeneration limit, convex-hull Newton polygon, confluent $q$-Heun classification, $q \to 1$ differential limit, and local indicial equation in Sections 1–6 of `main.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & $q\text{-P}(D_5^{(1)})$ Lax reduction)**: Parameter constraint $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$, Jimbo–Sakai evolution equations, scalar Lax operator $L_1$, specialization $f = \nu_4$ to the non-degenerate $q$-Heun equation, and the positive-real square-root identity $\nu_5^{1/2}\nu_6^{1/2}((\nu_6/\nu_5)^{1/2} + (\nu_6/\nu_5)^{-1/2}) = \nu_5 + \nu_6$.
- **Section 2 (Hypergeometric reduction & Newton polygons)**: Infinite $q$-Pochhammer gauge transformation $g(x) = (q \tilde{\gamma}_1 x; q)_\infty f(x)$ and exact triangle/rectangle Newton polygons.
- **Section 3 (Murata's $q$-Painlevé Lax list)**: All seven $2 \times 2$ Lax systems — $q\text{-P}(A_4)$, $q\text{-P}(A_5)$, $q\text{-P}(A_5)^\#$, $q\text{-P}(A_6)$, $q\text{-P}(A_6)^\#$, $q\text{-P}(A_7)$, and $q\text{-P}(A_7')$ — including determinants, $x = 0$ eigenvalues, scalar eliminations, parameter specializations, shifted-multiplier gauge reductions, $\lambda \to 0$ limits, exact Newton polygons, and confluent classifications.
- **Section 4 (Kajiwara–Noumi–Yamada scalar Lax list)**: All seven scalar Lax operators — $q\text{-P}(A_4^{(1)})$, $q\text{-P}(E_3^{(1)}; a)$, $q\text{-P}(E_3^{(1)}; b)$, $q\text{-P}(E_2^{(1)}; a)$, $q\text{-P}(E_2^{(1)}; b)$, $q\text{-P}(A_1^{(1)})$, and $q\text{-P}(A_1^{(1)})_{\mathrm{alt}}$ — their $f = \nu_4$ reductions, $q$-Pochhammer gauge transformations, exact Newton polygons, and confluent classifications.
- **Section 5 (Confluent, biconfluent, and doubly confluent $q$-Heun variants & $q \to 1$ limits)**: Inversion $x \mapsto x^{-1}$, $q$-Pochhammer, and Jacobi $q$-theta gauge equivalences among all 4 confluent, 6 biconfluent, and 4 doubly confluent $q$-Heun variants; exact convex-hull Newton polygons for all non-reduced and reduced cases; and $q = 1 + \varepsilon \to 1$ differential limits to CHE, reduced CHE, BHE, DHE, singly-reduced DHE, and doubly-reduced DHE.
- **Section 6 (Local indicial equations of $q\text{-P}(A_4)$)**: Asymptotic leading-term extractions at $x = 0$ (quadratic indicial equation $a_1 q^{2\rho} + (\theta_1 + \theta_2) q^\rho - \kappa_1 \kappa_2 a_2 a_3 = 0$) and $x = \infty$ (linear indicial equation $\kappa_2 q^\rho - q = 0$).

Fourteen minor typographical discrepancies in the preprint (including an index typo in Eq. (1.9), a gauge-factor direction in Section 2, a factor and sign in Eq. (3.5), a scaling factor in the $q\text{-P}(A_5)$ $\lambda \to 0$ ansatz, a sign in the $q\text{-P}(E_3^{(1)}; b)$ Lax reduction, and nine additional sign/factor adjustments in Sections 3.1–3.3 and 4.1–4.7) are documented in `## Formalization Notes`, with compiling counterexamples for the first five in [`Papers/arxiv-2505.06857/ErrataWitnesses.lean`](Papers/arxiv_2505_06857/ErrataWitnesses.lean).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella entry point | [`Papers/arxiv-2505.06857.lean`](Papers/arxiv_2505_06857/) | Exports all submodules below |
| Sections 1, 2, 5 (classes) | [`Defs.lean`](Papers/arxiv_2505_06857/Defs.lean) | `qPD5ParameterConstraint`, `IsQPD5Evolution`, `d5LaxOp`, `isQuadQShiftEqOn_d5LaxEq_nu4_iff`, `isNonDegenQHeun_d5LaxEq_nu4`, `rpow_sqrt_pair_sum`, `isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff`, `quadNewtonPolygon_eqA0G20`, `quadNewtonPolygon_eqA10C10`, `IsConfluentQHeun1`..`4`, `IsBiconfluentQHeun1`..`6`, `IsDoublyConfluentQHeun1`..`4`, `exists_d5LaxEq_nonDegen_witness` |
| Sections 3.1–3.5 | [`MurataLax.lean`](Papers/arxiv_2505_06857/MurataLax.lean) | `murataA4Matrix`, `murataA5Matrix`, `murataA5SharpMatrix`, `murataA6Matrix`, `murataA6SharpMatrix`, determinants, $x=0$ eigenvalues, eliminations, gauge reductions, $\lambda \to 0$ limits |
| Sections 3.6–3.8 | [`MurataLaxA7List.lean`](Papers/arxiv_2505_06857/MurataLaxA7List.lean) | `murataA7Matrix`, `murataA7PrimeMatrix`, limits, `quadNewtonPolygon_murataA4`..`murataA7Prime`, `isConfluentQHeun1_murataA4`, `isDoublyConfluentQHeun3_murataA5`, `exists_murata_section3_nonvacuity_witness` |
| Section 4 | [`KNYLax.lean`](Papers/arxiv_2505_06857/KNYLax.lean) | `a41LaxOp`, `e31aLaxOp`, `e31bLaxOp`, `e21aLaxOp`, `e21bLaxOp`, `a11LaxOp`, `a11AltLaxOp`, $f=\nu_4$ reductions, gauges, Newton polygons, classifications, `exists_knyLax_joint_witness` |
| Sections 5.1–5.2 | [`ConfluentVariants.lean`](Papers/arxiv_2505_06857/ConfluentVariants.lean) | Inversion, $q$-Pochhammer, and $q$-theta variant equivalences (`cqHE1`..`4`, `bqHE1`..`6`, `dqHE1`..`4`) and exact Newton polygons (`quadNewtonPolygon_*`) |
| Sections 5.3 & 6 | [`ClassicalAndIndicialLimits.lean`](Papers/arxiv_2505_06857/ClassicalAndIndicialLimits.lean) | `IsQuadQShiftCoeffLimit`, `exists_che_of_confluent_qLimit`, `exists_bhe_of_biconfluent_qLimit`, `exists_dhe_of_doublyConfluent_qLimit`, `qPMA4Op_frobeniusZero_leading_eq_zero_iff`, `exists_two_roots_qPMA4Op_indicialZero`, `qPMA4Op_laurentInfty_leading_eq_zero_iff` |
| Formalization notes counterexamples | [`ErrataWitnesses.lean`](Papers/arxiv_2505_06857/ErrataWitnesses.lean) | `erratum_eq19_counterexample`, `erratum_eq22_gauge_direction_counterexample`, `erratum_murata_a4_gauge_counterexample`, `erratum_murata_a5_limit_counterexample`, `erratum_kny_e31b_sign_counterexample` |
