# On Composition of Multivariable Formal Power Series (`arXiv:2504.04433v1`)

Lean 4 formalization of Motaz Mokatren, *On composition of muiltivariable formal power series*
(`arXiv:2504.04433v1`, 2025), inside `namespace Papers.arxiv_2504_04433`.

## Formalization Notes

Source paper: Motaz Mokatren, *On composition of muiltivariable formal power series*,
`arXiv:2504.04433v1` (`main.tex`).

All counterexamples and amended statements referenced below are proved in
`namespace Papers.arxiv_2504_04433` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Section 3, Definition 13 (`main.tex`, line 223)

- **Compiled statement**: For $f = \sum_\alpha a_\alpha X^\alpha$ and $g(x) = \sum_{n=0}^\infty b_n
  x^n$, line 223 writes
  $$h := \sum_\alpha \left(\sum_{n=0}^\infty b_n a_\alpha^n\right) X^\alpha,$$
  raising the individual coefficient $a_\alpha$ to the $n$-th power instead of taking the
  $\alpha$-th coefficient $(f^n)_\alpha$ of the $n$-th Cauchy power $f^n$ (cf. Definition 2.8 of
  Bugajewski, Galimberti, and Maćkowiak, `arXiv:2211.06879`, cited on line 221, and Remark 9 /
  Theorem 19).
- **Counterexample**: Over any nontrivial Hausdorff semiring (in particular $\mathbb{R}$), for
  $g(x) = x^2$ and $f(x_1) = x_1$, the degree-$2$ coefficient of $g \circ f = x_1^2$ is
  $(f^2)_2 = 1$, whereas $\sum_{n=0}^2 b_n (a_2)^n = 0$
  (`Papers.arxiv_2504_04433.errata_uniFormalComp_sq_X_ne_coeff_pow` in `CompositionDefs.lean`).
- **Formalization**: `HasUniFormalComp` and `uniFormalComp` sum `PowerSeries.coeff m g *
  coeff α (f ^ m)`, matching `formalComp` for $n = 1$
  (`hasFormalComp_finOne_iff_hasUniFormalComp`, `formalComp_finOne_eq_uniFormalComp`).

### 2. Section 3, Definition 16 (`main.tex`, lines 239–241)

- **Compiled statement**: Line 239 defines $f \circ G = \sum_\alpha a_\alpha G^\alpha$, and
  lines 240–241 add the special-case clause $f \circ \theta = 1$ when $G = \theta = (0, \ldots, 0)$.
  Under $G^\theta = 1$ and $G^\alpha = 0$ for $\alpha \neq \theta$, the series $\sum_\alpha a_\alpha
  \theta^\alpha$ evaluates to the constant series $a_\theta$, which differs from $1$ whenever
  $a_\theta \neq 1$.
- **Counterexample**: For the zero series $f = 0$ over any nontrivial Hausdorff semiring (in
  particular $\mathbb{R}$), evaluating $\sum_\alpha a_\alpha \theta^\alpha$ yields $0 \neq 1$
  (`Papers.arxiv_2504_04433.errata_formalComp_zero_zero_ne_one` in `CompositionBridge.lean`), and
  setting $0 \circ \theta = 1$ would violate linearity of composition in $f$ (`formalComp_add`,
  `formalComp_smul`) as well as constant-term comparison in Theorem 24 (`main.tex`, line 422).
- **Formalization**: `formalComp` is defined uniformly from rectangular partial sums for all inner
  tuples $G$, giving `formalComp f 0 = C (constantCoeff f)` (`formalComp_zero_right`).

### 3. Section 3, Theorem 19, Eq. (5) (`main.tex`, lines 260–263)

- **Compiled statement**: Equation (5) inside Theorem 19 (`main.tex`, line 261) writes
  $$\lim_{|\beta|\to\infty} \sum_{|\alpha|\ge|\beta|} \binom{\alpha_1}{\beta_1}\cdots
  \binom{\alpha_n}{\beta_n} a_\alpha (b_\theta^1)^{\alpha_1-\beta_1}\cdots
  (b_\theta^n)^{\alpha_n-\beta_n} \in \mathbb{F}$$
  and line 263 asserts: *"If $|\alpha| \ge |\beta|$, it follows that $\alpha_i \ge \beta_i$ for
  every $i \in [n]$."*
- **Counterexample**: On $\mathbb{N}_0^2$, $\alpha = (2, 0)$ and $\beta = (0, 1)$ satisfy
  $|\alpha| = 2 \ge 1 = |\beta|$ while $\alpha_2 = 0 < 1 = \beta_2$
  (`Papers.arxiv_2504_04433.errata_degree_ge_not_coord_ge` in `CompositionWitnesses.lean`). In
  the proof of Theorem 19 (`main.tex`, lines 293–327 and 348), the fixed lower binomial multi-index
  is $s = (s_1, \ldots, s_n) \in \mathbb{N}_0^n$ while the rectangular truncation upper bound
  $\beta = (\beta_1, \ldots, \beta_n)$ tends to infinity coordinatewise.
- **Formalization**: `binomialPartialSum f G s β` sums over $\alpha \in \mathrm{Iic}(\beta)$
  (equivalently $\alpha \in \mathrm{Icc}(s, \beta)$ with $s_i \le \alpha_i \le \beta_i$ for every
  $i$, by `binomialPartialSum_eq_sum_Icc`), and `HasBinomialSeries f G` requires convergence of
  `binomialPartialSum f G s` along `Filter.atTop` for every $s \in \mathbb{N}_0^n$.

### 4. Section 3, Theorem 19 Necessity Direction (`main.tex`, lines 257–264 and 329–349)

- **Compiled statement**: Theorem 19 claims that for any vector $G = (g_1, \ldots, g_n)$ of
  non-constant formal power series over $\mathbb{F}$, $f \circ G$ exists if and only if the
  binomial series converge for every multi-index $s$. In the necessity proof (`main.tex`,
  lines 337–348), the induction step isolates $(k_1 + 1, s_2)$ one coordinate at a time using
  $d_{m_i l_i, m_i}(g_i) = \frac{1}{m_i!} g_i[l_i]^{m_i}$, overlooking cross-coordinate
  cancellation when the leading positive-degree monomials of $g_1 - b_\theta^1, \ldots,
  g_n - b_\theta^n$ have $\mathbb{N}_0$-linearly dependent exponents.
- **Counterexample**: Over $\mathbb{R}$, let $g_1(x_1, x_2) = 1 + x_1$, $g_2(x_1, x_2) =
  (1 + x_1)^{-1} = \sum_{k=0}^\infty (-1)^k x_1^k$, and
  $$f(x_1, x_2) = \sum_{m=1}^\infty \frac{1}{m(m+1)} x_1^m x_2^m.$$
  Both $g_1$ and $g_2$ are non-constant with $g_1 g_2 = 1$, so $(g_1, g_2)^{(m,m)} = 1$ for every
  $m \ge 1$ and the rectangular partial sums of $f \circ (g_1, g_2)$ telescope to
  $1 - \frac{1}{\min(\beta_1, \beta_2) + 1} \to 1$; hence $f \circ (g_1, g_2) = 1$ exists. However,
  for $s = (1, 0)$ and $\beta = (N, N)$, the binomial partial sum equals
  $\sum_{m=1}^N m \cdot \frac{1}{m(m+1)} = \sum_{m=1}^N \frac{1}{m+1}$, which diverges
  (`Papers.arxiv_2504_04433.errata_hasFormalComp_not_hasBinomialSeries` in
  `CompositionWitnesses.lean`).
- **Formalization**: Sufficiency holds unconditionally (`hasFormalComp_of_hasBinomialSeries`), and
  the full equivalence `HasFormalComp f G ↔ HasBinomialSeries f G` is proved under
  `HasIndepLeadingExponents G` (`hasFormalComp_iff_hasBinomialSeries` in
  `CompositionCriterion.lean`), which holds automatically when $n = 1$
  (`hasIndepLeadingExponents_finOne`, `hasUniFormalComp_iff_hasBinomialSeries`) and whenever each
  $g_i$ has leading positive-degree term along $x_i^{\ell_i}$
  (`hasIndepLeadingExponents_of_coord_leading`).

### 5. Section 3, Remark 23 (`main.tex`, lines 403–406)

- **Compiled statement**: Remark 23 asserts that whenever $f \circ G$ exists, the formal Jacobian
  identity $J_{f \circ G} = J_f(G) \cdot J_G$ holds. Theorem 21 establishes the chain rule under
  the stronger assumption that $(G^\alpha)_\alpha$ admits addition, whereas mere convergence of
  $f \circ G$ does not guarantee convergence of the partial-derivative compositions
  $(D_i f) \circ G$ appearing as entries of $J_f(G)$.
- **Counterexample**: Over $\mathbb{R}$, for $f(x_1, x_2) = \sum_{m=1}^\infty \frac{1}{m(m+1)}
  x_1^m x_2^m$ and $G = (1 + x_1, (1 + x_1)^{-1})$, $f \circ G = 1$ converges, whereas the constant
  coefficients of the diagonal partial sums of $(D_1 f) \circ G$ equal
  $\sum_{k=0}^{N-1} \frac{1}{k+2}$ and diverge
  (`Papers.arxiv_2504_04433.errata_hasFormalComp_not_hasFormalComp_pderiv` in
  `FormalJacobian.lean`).
- **Formalization**: The matrix chain rule $J_{f \circ G} = J_f(G) \cdot J_G$ is proved under
  `AdmitsAddition (fpsMonomial G)` (`formalJacobian_formalComp_of_admitsAddition`), under
  `HasFormalComp f G` together with `∀ i, HasFormalComp (pderiv i f) G`
  (`formalJacobian_formalComp_of_hasFormalComp`), and under `HasBinomialSeries f G`
  (`formalJacobian_formalComp_of_hasBinomialSeries`).

### 6. Section 4, Proof of Theorem 24 (`main.tex`, lines 450–453)

- **Compiled statement**: Theorem 24 (`main.tex`, lines 411–414) characterizes existence and
  uniqueness of a formal composition inverse $G^{-1}$ for a vector $G$ of nonunit formal power
  series by $\det(J_G(\theta)) \neq 0$. In the proof, line 451 writes $J_G(\theta) \neq 0$ as a
  shorthand after $\det(J_G(\theta)) \cdot \det(J_{G^{-1}}(\theta)) = 1$ on line 450, and
  lines 452–453 claim that comparing coefficients in $\hat{\alpha}_j$ for $j \ge 2$ yields
  homogeneous linear systems in $b_\alpha^i$ solved trivially by $b_\alpha^i = 0$ for all
  $|\alpha| \ge 2$. Because products $G^\beta$ with $1 \le |\beta| < j$ contribute known
  lower-degree inverse coefficients $b_\beta^i$ to degree $j$, the degree-$j$ linear system is in
  fact inhomogeneous when $G$ has nonlinear terms.
- **Counterexamples**: For the nonunit quadratic shear $G(x_1, x_2) = (x_1 + x_1^2, x_2)$,
  $\det(J_G(\theta)) = 1 \neq 0$, yet the unique composition inverse $G^{-1}$ satisfies
  $b_{(2, 0)}^1 = -1 \neq 0$ and its first component is not a polynomial
  (`Papers.arxiv_2504_04433.coeff_two_formalCoordInv_shearQuadAuto` and
  `Papers.arxiv_2504_04433.shearQuadAuto_nonpoly_isFormalCompInv` in `InverseTheorem.lean`).
  Moreover, $G(x_1, x_2) = (x_1, x_1)$ satisfies $J_G(\theta) \neq 0$ while $\det(J_G(\theta)) = 0$
  and admits no formal composition inverse
  (`Papers.arxiv_2504_04433.not_exists_isFormalCompInv_duplicate_X`).
- **Formalization**: Theorem 24 is proved in full (`existsUnique_isFormalCompInv_iff_det_ne_zero`
  and `existsUnique_isFormalCompInv_iff_det_formalJacobian_ne_zero` in `InverseTheorem.lean`):
  necessity follows the paper's constant-term and degree-$1$ origin-Jacobian determinant argument,
  uniqueness uses the group `NonunitCompAuto`, and existence uses recursive formal coordinate
  inversion `MvPowerSeries.formalCoordInv`.

## Source & Attribution

- **Title**: *On composition of muiltivariable formal power series*
- **Author(s)**: Motaz Mokatren
- **Copyright**: Copyright © 2025 Motaz Mokatren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04433 (`arXiv:2504.04433v1`, `arXiv:2504.04433`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, remarks, examples, lemmas, theorems, and corollaries
in Sections 2–4 of `main.tex` (`arXiv:2504.04433v1`) are formalized
in `Papers/arxiv_2504_04433/` and exported through `Papers/arxiv_2504_04433.lean` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero open-conjecture or preprint hypotheses.

Where a compiled formula or proof step in `arXiv:2504.04433v1` requires a mathematical correction
(notably the binomial-series index region and leading-exponent independence hypothesis in
Theorem 19, the derivative-composition convergence hypothesis in Remark 23, and the inhomogeneous
higher-degree recursion in Theorem 24), both a genuine-carrier counterexample to the literal
unamended statement and the sharp amended theorem are proved; see
`## Formalization Notes` for details.

## Shared Upstream Carriers

Every definition and theorem is stated directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- Multivariate and univariate formal power series: `MvPowerSeries (Fin n) R`, `MvPowerSeries σ R`,
  and `PowerSeries R` (`Mathlib.RingTheory.MvPowerSeries.Basic`,
  `Mathlib.RingTheory.PowerSeries.Basic`).
- Homogeneous components and formal partial derivatives: `MvPowerSeries.homogeneousComponent` and
  `MvPowerSeries.pderiv` (`Mathlib.RingTheory.MvPowerSeries.Basic`,
  `Mathlib.RingTheory.MvPowerSeries.Derivative`, `TauCeti.RingTheory.MvPowerSeries.Derivative`).
- Algebraic substitution: `MvPowerSeries.HasSubst` and `MvPowerSeries.subst`
  (`Mathlib.RingTheory.MvPowerSeries.Substitution`,
  `TauCeti.RingTheory.MvPowerSeries.Substitution`).
- Origin Jacobian and formal inverse function theorem: `MvPowerSeries.originJacobian`,
  `MvPowerSeries.substComp`, `MvPowerSeries.IsFormalCoordAuto`, `MvPowerSeries.formalCoordInv`, and
  `MvPowerSeries.shearQuadAuto` (`PaperLib.RingTheory.MvPowerSeries.InverseFunction`).

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2504.04433v1`) |
|:--- |:--- |
| `Papers/arxiv_2504_04433/MultiIndex.lean` | Multi-index degree blocks `hatAlpha` and `hatAlphaLe`, stars-and-bars cardinality `card_hatAlpha` (Remark 1, Definition 4), lexicographic characterization `lexLt_iff_first_diff`, well-founded degree-lexicographic order `degLexLt`/`degLexLe`, and leading-monomial product lemmas. |
| `Papers/arxiv_2504_04433/Basic.lean` | Univariate algebra isomorphism `finOneAlgEquiv` (Definition 2, Remark 3), Cauchy product `coeff_mul_eq_sum_Iic` (Definition 5, Eq. (2)), integral domain `isDomain_fps` and `mul_eq_zero_iff_fps` (Theorem 6), unit criteria `isUnit_fps_iff` and `not_isUnit_fps_iff` (Definition 7), homogeneous-block characterization `coeff_homogeneousComponent_hatAlpha` (Definition 8), block multinomial power formulas `coeff_pow_eq_sum_blockMultinomialSolutions` and `coeff_pow_eq_sum_factorial_div` (Remark 9, Eqs. (3)–(4)), and formal partial derivatives `coeff_pderiv_fps`, `iterPderiv`, `pderiv_add_fps`, `pderiv_mul_fps`, `pderiv_pow_fps`, `pderiv_finset_prod`, `pderiv_fintype_prod` (Definition 10, Theorems 11–12). |
| `Papers/arxiv_2504_04433/CompositionDefs.lean` | Univariate-outer formal composition `HasUniFormalComp` and `uniFormalComp` (Definition 13), formal power series monomials `fpsMonomial` (Definition 15), and rectangular partial-sum multivariate/vector formal composition `formalCompPartialSum`, `HasFormalComp`, `formalComp`, `HasFormalVecComp`, `formalVecComp` (Definitions 16–17). |
| `Papers/arxiv_2504_04433/CompositionBridge.lean` | Coordinate, constant, zero-tuple (`formalComp_zero_right`), univariate (`formalComp_finOne_eq_uniFormalComp`), polynomial (`formalComp_coe_mvPolynomial`), and `MvPowerSeries.subst` (`formalComp_eq_subst_of_hasSubst`) bridges, plus `binomialPartialSum`, `HasBinomialSeries`, and `coeff_formalCompPartialSum_eq_sum_binomialPartialSum`. |
| `Papers/arxiv_2504_04433/CompositionCriterion.lean` | Homogeneous-block polynomials `homogPartExponents`, `homogBlockMonomial`, `homogBlockSum`, `factorial_smul_homogBlockSum_eq_homogeneousComponent`, `homogBlockSum_mul_leading`, unconditional sufficiency `hasFormalComp_of_hasBinomialSeries`, leading-exponent independence `HasIndepLeadingExponents`, sharp equivalence `hasFormalComp_iff_hasBinomialSeries` (Theorem 19), and univariate-outer specialization `hasUniFormalComp_iff_hasBinomialSeries` (Remark 14). |
| `Papers/arxiv_2504_04433/CompositionWitnesses.lean` | Partial-versus-joint composition example `remark18Outer`, `hasFormalComp_remark18_left`, `hasFormalComp_remark18_right`, `not_hasFormalComp_remark18_both` (Remark 18), intended-domain non-polynomial unit-inner witness `exists_nonpoly_unit_hasFormalComp`, and Section 3 counterexamples `errata_degree_ge_not_coord_ge` and `errata_hasFormalComp_not_hasBinomialSeries`. |
| `Papers/arxiv_2504_04433/ChainRule.lean` | `AdmitsSeqAddition` and `AdmitsAddition` with `MvPowerSeries.HasSubst` equivalences (Definition 20), `locallyFiniteSum`, termwise partial differentiation, index shift, and chain rules `pderiv_formalComp_of_admitsAddition`, `pderiv_formalComp_of_hasFormalComp`, and `pderiv_formalComp_of_hasBinomialSeries` (Theorem 21). |
| `Papers/arxiv_2504_04433/FormalJacobian.lean` | Formal Jacobian matrices `formalJacobian` and `formalJacobianAt`, origin evaluation bridge `map_constantCoeff_formalJacobian` (Definition 22), matrix chain rules `formalJacobian_formalVecComp_of_admitsAddition`, `formalJacobian_formalComp_of_hasFormalComp`, `formalJacobian_formalVecComp_of_hasBinomialSeries`, and counterexample `errata_hasFormalComp_not_hasFormalComp_pderiv` (Remark 23). |
| `Papers/arxiv_2504_04433/InverseTheorem.lean` | Two-sided composition inverse `IsFormalCompInv`, origin-Jacobian linear system `originJacobian_mul_eq_one_of_formalVecComp_eq_X`, composition automorphism group `NonunitCompAuto`, existence and uniqueness equivalences `existsUnique_isFormalCompInv_iff_det_ne_zero` and `existsUnique_isFormalCompInv_iff_det_formalJacobian_ne_zero` (Theorem 24), affine unit inverse pair `example25G` and `example25GInv` (Example 25), `exists_unit_vec_isFormalCompInv` (Corollary 26), and non-polynomial nonunit witness `exists_nonpoly_nonunit_isFormalCompInv`. |
