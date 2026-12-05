# A Resolvent Approach to Generalized Lambert Series and $q$-Series Identities (`arXiv:2507.15160v2`)

Formalization in Lean 4 of Ronald Orozco López,
*"A Resolvent Approach to Generalized Lambert Series and $q$-Series Identities"*
(`arXiv:2507.15160v2`; source file `main.tex`).

## Source & Attribution

- **Title**: *A Resolvent Approach to Generalized Lambert Series and $q$-Series Identities*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2025–2026 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15160 (`arXiv:2507.15160v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Several key claims in `arXiv:2507.15160v2` do not hold under all standing and local hypotheses of
the paper. Each is witnessed by a public zero-`sorry` disproof theorem on standard Lean axioms in
[`Counterexamples.lean`](Papers/arxiv_2507_15160/Counterexamples.lean),
[`BilateralCounterexamples.lean`](Papers/arxiv_2507_15160/BilateralCounterexamples.lean), and
[`BilateralKroneckerCounterexamples.lean`](Papers/arxiv_2507_15160/BilateralKroneckerCounterexamples.lean), while all sound
definitions, theorems, and corollaries are formalized unconditionally:

- **Proposition 5 (`main.tex:358–368, 376`, `arXiv:2507.15160v2`)**:
  While the dilated-series expansion
  $\Theta(y\mathbf{D}_q)f(x) = \sum_{k=0}^{\infty} (y/x)^k \mathbf{M}_q^k f(x)$ holds
  (`Papers.arxiv_2507_15160.partialTheta_eq_tsum`), the operator resolvent identity
  $\Theta(y\mathbf{D}_q) = (\mathbf{I} - (y/x)\mathbf{M}_q)^{-1}$ fails because multiplication by
  $x^{-1}$ and $\mathbf{M}_q$ do not commute; witnessed by
  `Papers.arxiv_2507_15160.discrepancy_prop5_resolvent`.
- **Example 1 (`main.tex:384–401`, `arXiv:2507.15160v2`) & Example 2
  (`main.tex:403–417`, `arXiv:2507.15160v2`)**:
  The monomial and series evaluations hold (`Papers.arxiv_2507_15160.partialTheta_monomial`,
  `Papers.arxiv_2507_15160.partialTheta_monomial_affine`,
  `Papers.arxiv_2507_15160.partialTheta_powerSeries_eq_genLambert`), whereas the stated
  $q$-difference equations $f(x) - (y/x)f(qx) = g(x)$ fail; witnessed by
  `Papers.arxiv_2507_15160.discrepancy_example1_qdiff_monomial`,
  `Papers.arxiv_2507_15160.discrepancy_example1_qdiff_affine`, and
  `Papers.arxiv_2507_15160.discrepancy_example2_qdiff_analytic`.
- **Theorem 5 (`main.tex:684–695`, `arXiv:2507.15160v2`)**:
  The bilateral Lambert representation fails for annulus-convergent Laurent series (even on
  $\mathbb{C}^{\times}$); witnessed by
  `Papers.arxiv_2507_15160.discrepancy_bilateral_gls`.
- **Lemma 2 (`main.tex:697–712`, `arXiv:2507.15160v2`)**:
  The $q$-dilation identity for the ${}_1\psi_1$ quotient acquires prefactor $(q/b)^n$ rather than
  $q^n x^n$; witnessed by `Papers.arxiv_2507_15160.discrepancy_lemma2`.
- **Corollary 4 (`main.tex:717–747`, `arXiv:2507.15160v2`) & Remark 3
  (`main.tex:749–758`, `arXiv:2507.15160v2`)**:
  Refuted in the joint convergence and nonvanishing region by
  `Papers.arxiv_2507_15160.discrepancy_coro_RL` and
  `Papers.arxiv_2507_15160.discrepancy_remark3_product_spec`.
- **Theorem 6 (`main.tex:780–785`, `arXiv:2507.15160v2`) & Corollary 5
  (`main.tex:787–820`, `arXiv:2507.15160v2`)**:
  Refuted by `Papers.arxiv_2507_15160.discrepancy_bilateral_mehler` and
  `Papers.arxiv_2507_15160.discrepancy_coro_BLM`.
- **Theorem 7 (`main.tex:831–836`, `arXiv:2507.15160v2`) & Corollary 6
  (`main.tex:838–870`, `arXiv:2507.15160v2`)**:
  Refuted by `Papers.arxiv_2507_15160.discrepancy_bilateral_rogers` and
  `Papers.arxiv_2507_15160.discrepancy_coro_BLR`.
- **Section 7.3 Step 3 Kronecker extensions (`main.tex:914–927`, `arXiv:2507.15160v2`)**:
  All three displayed Kronecker-type extensions are refuted by
  `Papers.arxiv_2507_15160.discrepancy_kronecker_step3_single`,
  `Papers.arxiv_2507_15160.discrepancy_kronecker_step3_double`, and
  `Papers.arxiv_2507_15160.discrepancy_kronecker_step3_rogers`.
Every broken claim in Sections 3.2–3.3 and 7.1–7.3 is explicitly refuted by its own public disproof
theorem above, and all sound claims across Sections 1–7.3 Step 2 (including `partialTheta_eq_tsum`,
Theorems 1–4, Corollaries 1–3, and Section 7.3 Steps 1–2 Kronecker identities) are proved
unconditionally.

## Scope and Reusable Carriers

- **Source coverage**: Covers all active compiled definitions, propositions, theorems,
  corollaries, remarks, and examples across Sections 1–8 of `main.tex`
  (`arXiv:2507.15160v2`, 1020 lines, excluding `%`-commented draft lines).
- **Reusable `PaperLib` and `TauCeti` carriers**:
  - `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `TauCeti.qTheta`
    (`TauCeti.Analysis.SpecialFunctions.QPochhammer`);
  - `QCalculus.lambdaDeriv`, `QCalculus.partialTheta` (`PaperLib.Analysis.QCalculus.PartialTheta`);
  - `QCalculus.basicHypergeom`, `QCalculus.phi21`, `QCalculus.phi32`
    (`PaperLib.Analysis.QCalculus.Basic`), `QCalculus.tsum_qBinomial`
    (`PaperLib.Analysis.QCalculus.QBinomial`), `QCalculus.phi21_qGauss`
    (`PaperLib.Analysis.QCalculus.QGauss`), `QCalculus.psi11`, `QCalculus.qPochhammerZ`,
    `QCalculus.psi11Ratio`, `QCalculus.psi11_ramanujan`
    (`PaperLib.Analysis.QCalculus.RamanujanPsi`, `RamanujanPsi11`);
  - `jacobiTheta₁`, `Complex.tsum_jordan_kronecker`
    (`PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta`, `JordanKronecker`).
  All paper-specific declarations live inside `namespace Papers.arxiv_2507_15160`.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2507_15160.lean`](Papers/arxiv_2507_15160/).

| Source section | Content | Formal declarations & modules |
| :--- | :--- | :--- |
| Section 1 (`lines 102–199`) | Weighted classical Lambert series | [`weightedClassicalLambert`](Papers/arxiv_2507_15160/PartialTheta.lean) |
| Section 2 (`lines 201–260`) | $q$-binomial (Eq. (1)), $q$-Gauss (Eq. (2)), $q$-Pochhammer identities (Eqs. (3)–(5)), Ramanujan ${}_1\psi_1$ (Eq. (8)), Jacobi $\theta_1$ (Eqs. (6)–(7)) | [`qBinomial_eq_tsum`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`qGauss_sum`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`qPochhammer_eq_div_qPochhammerInf`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`qPochhammer_add_eq`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`qPochhammerInf_neg_pow_mul`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`ramanujan_psi11`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`ramanujan_psi11_eq_tsum`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`jacobiTheta₁_series`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`jacobiTheta₁_product`](Papers/arxiv_2507_15160/BilateralKronecker.lean) |
| Section 3 (`lines 261–429`) | $\mathbf{D}_q$, Theorem 1 (incl. `zpow`), Propositions 1–4 (product $q$-rule, iterates, Leibniz $q$-rule, $k$-fold Leibniz), $\mathbf{M}_q$, Lemma 1, $\Theta(y\mathbf{D}_q)$ (Definition 2), Proposition 5 valid series step, Examples 1–3 | [`lambdaDeriv`](Papers/arxiv_2507_15160/PartialTheta.lean), [`lambdaDeriv_zpow`](Papers/arxiv_2507_15160/PartialTheta.lean), [`iterate_lambdaDeriv`](Papers/arxiv_2507_15160/PartialTheta.lean), [`iterate_lambdaDeriv_mul`](Papers/arxiv_2507_15160/PartialTheta.lean), [`iterate_lambdaDeriv_prod`](Papers/arxiv_2507_15160/PartialTheta.lean), [`qDilation`](Papers/arxiv_2507_15160/PartialTheta.lean), [`pow_mul_iterate_lambdaDeriv_eq_zpow_mul_iterate_qDilation`](Papers/arxiv_2507_15160/PartialTheta.lean), [`partialTheta`](Papers/arxiv_2507_15160/PartialTheta.lean), [`partialTheta_monomial`](Papers/arxiv_2507_15160/PartialTheta.lean), [`partialTheta_monomial_affine`](Papers/arxiv_2507_15160/PartialTheta.lean), [`partialTheta_eq_tsum`](Papers/arxiv_2507_15160/PartialTheta.lean), [`partialTheta_powerSeries_eq_genLambert`](Papers/arxiv_2507_15160/PartialTheta.lean), [`example_classicalLambert_zero`](Papers/arxiv_2507_15160/PartialTheta.lean), [`example_classicalLambert_q`](Papers/arxiv_2507_15160/PartialTheta.lean) |
| Section 4 (`lines 434–503`) | Generalized Lambert series, Remark 1 specializations, Theorem 2, Corollary 1 | [`genLambertSeries`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_spec_one_pm_q`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_spec_q_pm_q_sq_one`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_spec_q_pm_q_sq_q`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_spec_q_pow`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_eq_tsum`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_eq_partialTheta`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertSeries_cauchy`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`cauchy_genLambert`](Papers/arxiv_2507_15160/QHypergeometric.lean) |
| Section 5 (`lines 505–588`) | Generalized Lambert–Mehler series, Remark 2 specializations, Theorem 3, Corollary 2 | [`genLambertMehler`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertMehler_spec_q_pow`](Papers/arxiv_2507_15160/PartialTheta.lean), [`mehler_formula`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertMehler_eq_partialTheta`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertMehler_cauchy`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`cauchy_genLambertMehler`](Papers/arxiv_2507_15160/QHypergeometric.lean) |
| Section 6 (`lines 591–654`) | Generalized Lambert–Rogers series, $q$-power specialization, Theorem 4, Corollary 3 | [`genLambertRogers`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertRogers_spec_q_pow`](Papers/arxiv_2507_15160/PartialTheta.lean), [`rogers_formula`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertRogers_eq_partialTheta`](Papers/arxiv_2507_15160/PartialTheta.lean), [`genLambertRogers_cauchy`](Papers/arxiv_2507_15160/QHypergeometric.lean), [`cauchy_genLambertRogers`](Papers/arxiv_2507_15160/QHypergeometric.lean) |
| Section 7 (`lines 658–932`) | Bilateral Definitions 6–8; Kronecker Step 1 (Eq. (59)) & Step 2 (Eqs. (60)–(61)) | [`bilateralGenLambert`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`bilateralGenLambertMehler`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`bilateralGenLambertRogers`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`summable_kroneckerKernel`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`kroneckerKernel_eq`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`kroneckerFunction`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`summable_kroneckerIdentity`](Papers/arxiv_2507_15160/BilateralKronecker.lean), [`kroneckerIdentity`](Papers/arxiv_2507_15160/BilateralKronecker.lean) |
| Discrepancy witnesses (`Sections 3–6`) | Counterexamples to operator resolvent, $q$-difference eqs., and specialization typos | [`discrepancy_prop5_resolvent`](Papers/arxiv_2507_15160/Counterexamples.lean) through [`discrepancy_mehler_rogers_y_pow_typo`](Papers/arxiv_2507_15160/Counterexamples.lean) (7 theorems) |
| Discrepancy witnesses (`Sections 7.1–7.2`) | Counterexamples to Theorems 5–7, Lemma 2, Corollaries 4–6, Remark 3 | [`discrepancy_bilateral_gls`](Papers/arxiv_2507_15160/BilateralCounterexamples.lean) through [`discrepancy_coro_BLR`](Papers/arxiv_2507_15160/BilateralCounterexamples.lean) (8 theorems) |
| Discrepancy witnesses (`Section 7.3 Step 3`) | Counterexamples to the three Kronecker extension claims | [`discrepancy_kronecker_step3_single`](Papers/arxiv_2507_15160/BilateralKroneckerCounterexamples.lean), [`discrepancy_kronecker_step3_double`](Papers/arxiv_2507_15160/BilateralKroneckerCounterexamples.lean), [`discrepancy_kronecker_step3_rogers`](Papers/arxiv_2507_15160/BilateralKroneckerCounterexamples.lean) |
| Non-vacuity witnesses | Joint intended-domain non-vacuity witnesses for sound v2 theorems | [`NonVacuity.lean`](Papers/arxiv_2507_15160/NonVacuity.lean) |

## Formalization Notes

All notes below refer solely to active compiled TeX in `main.tex`
(`arXiv:2507.15160v2`, 1020 lines).

1. **Non-commutativity in the Proposition 5 resolvent and Examples 1–2 (`main.tex:84, 139–152, 358–417`)**:
   Because the multiplication operator $X^{-1}$ and the $q$-dilation operator $\mathbf{M}_q$ satisfy
   $\mathbf{M}_q X^{-1} = q^{-1} X^{-1} \mathbf{M}_q \neq X^{-1} \mathbf{M}_q$, one has
   $\left(\frac{y}{x}\mathbf{M}_q\right)^k \neq \left(\frac{y}{x}\right)^k \mathbf{M}_q^k$ for
   $k \ge 2$. Consequently, the dilated-series expansion
   $\Theta(y\mathbf{D}_q)f(x) = \sum_{k=0}^{\infty} (y/x)^k f(q^k x)$
   (`Papers.arxiv_2507_15160.partialTheta_eq_tsum`) and the monomial evaluations
   `Papers.arxiv_2507_15160.partialTheta_monomial` / `partialTheta_monomial_affine` hold, but
   Proposition 5 (`main.tex:358–368, 376`) and the $q$-difference equations
   in Example 1 (`main.tex:384–401`) and Example 2 (`main.tex:403–417`) fail.
   Witnessed by `Papers.arxiv_2507_15160.discrepancy_prop5_resolvent`,
   `discrepancy_example1_qdiff_monomial`, `discrepancy_example1_qdiff_affine`, and
   `discrepancy_example2_qdiff_analytic` ([`Counterexamples.lean`](Papers/arxiv_2507_15160/Counterexamples.lean)). In
   Example 3 (`main.tex:424–427`), at $y = x = q$ the series $\sum_k (y/x)^k g(q^k x)$ does not
   converge in general since $\lvert y/x \rvert = 1$, though the termwise algebraic simplification to
   the weighted classical Lambert series holds (`Papers.arxiv_2507_15160.example_classicalLambert_q`).

2. **Notation typo in the Jacobi $\theta_1$ product formula (`main.tex:249`)**:
   Line 249 prints `(q/e^{2iz;q})_\infty` with a stray `;q` inside the denominator; the standard
   infinite $q$-Pochhammer factor $(q e^{-2iz}; q)_\infty$ is formalized in
   `Papers.arxiv_2507_15160.jacobiTheta₁_product` ([`BilateralKronecker.lean`](Papers/arxiv_2507_15160/BilateralKronecker.lean)).

3. **Denominator exponent sign in Section 4 Remark 1 (`main.tex:457`)**:
   Substituting $(x, y, z, \lambda) = (1, \pm q^{-\beta}, q^{\alpha}, q^{\alpha})$ into
   $x - \lambda^n y$ yields $1 \mp q^{\alpha n - \beta}$ rather than the printed
   $1 \mp q^{\alpha n + \beta}$. Witnessed at $q = 1/2, \alpha = 2, \beta = -3$ by
   `Papers.arxiv_2507_15160.discrepancy_q_pow_exponent`; repaired in
   `Papers.arxiv_2507_15160.genLambertSeries_spec_q_pow` ([`PartialTheta.lean`](Papers/arxiv_2507_15160/PartialTheta.lean)).

4. **Printed $y^{-\beta}$ and $q^{2\alpha n}$ typos in Section 5 Remark 2 and Section 6 (`main.tex:520–532, 602`)**:
   - Lines 520, 524, 528, 532, and 602 print $y^{-\beta}$ in place of $q^{-\beta}$. Witnessed at
     $y = 1/3, q = 1/2, \alpha = 1, \beta = -1, \gamma = -1$ by
     `Papers.arxiv_2507_15160.discrepancy_mehler_rogers_y_pow_typo`.
   - Lines 520, 524, 528, and 532 print numerator $q^{2\alpha n}$, whereas
     $x^{n+1} z^{n+1} t^n = 1 \cdot 1 \cdot (q^{\alpha})^n = q^{\alpha n}$. Witnessed by
     `Papers.arxiv_2507_15160.discrepancy_mehler_q_spec_numerator`; repaired in
     `Papers.arxiv_2507_15160.genLambertMehler_spec_q_pow` ([`PartialTheta.lean`](Papers/arxiv_2507_15160/PartialTheta.lean)).

5. **Section 7.1–7.2 bilateral Lambert identities and Lemma 2 (`main.tex:684–870`)**:
   - **Theorems 5–7 (`main.tex:684–690, 780–785, 831–836`)**: For bilateral Laurent series
     $f(u) = \sum_{n \in \mathbb{Z}} a_n u^n$, letting $q^k \to 0$ drives $q^k x z \to 0$, escaping
     any proper annulus $r_1 < \lvert u \rvert < r_2$ and diverging even on $\mathbb{C}^{\times}$
     for $f(u) = u^{-1}$. Witnessed by `discrepancy_bilateral_gls`, `discrepancy_bilateral_mehler`,
     and `discrepancy_bilateral_rogers`.
   - **Lemma 2 (`main.tex:697–712`)**: The $q$-shift $(q^{1-n}/(ax); q)_\infty$ and
     $(q^{-n} b / (ax); q)_\infty$ yields prefactor $(q/b)^n$ rather than $(qx)^n$ (e.g. $5/2$ vs.
     $1/12$ at $n=1, q=1/4, x=1/3, a=4/5, b=1/10$), witnessed by `discrepancy_lemma2`.
   - **Corollaries 4–6 and Remark 3 (`main.tex:717–758, 787–820, 838–870`)**: Because the bilateral
     series converge on the $\mathbb{Z}$-indexed sum while the ${}_1\psi_1$ product formulas rely
     on analytic continuation across the annulus and the incorrect Lemma 2 prefactor, all four
     identities fail even within the region where both sides converge absolutely; witnessed by
     `discrepancy_coro_RL`, `discrepancy_remark3_product_spec`, `discrepancy_coro_BLM`, and
     `discrepancy_coro_BLR` ([`BilateralCounterexamples.lean`](Papers/arxiv_2507_15160/BilateralCounterexamples.lean)).

6. **Section 7.3 Step 3 Kronecker extensions (`main.tex:914–927`)**:
   Steps 1–2 (`main.tex:884–909`) are true and proved unconditionally in
   [`BilateralKronecker.lean`](Papers/arxiv_2507_15160/BilateralKronecker.lean) (`kroneckerKernel_eq`, `kroneckerIdentity`),
   while the three Step 3 extensions (`main.tex:915–926`) fail under all standing Kronecker
   hypotheses; witnessed by `discrepancy_kronecker_step3_single`,
   `discrepancy_kronecker_step3_double`, and `discrepancy_kronecker_step3_rogers`
   ([`BilateralKroneckerCounterexamples.lean`](Papers/arxiv_2507_15160/BilateralKroneckerCounterexamples.lean)).
