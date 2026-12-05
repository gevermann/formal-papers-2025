# Unsupervised Linear Discrimination Using Skewness (`arXiv:2508.02412v1`)

This directory contains a Lean 4 formalization of Una Radojičić, Klaus Nordhausen, and Joni Virta,
*Unsupervised linear discrimination using skewness* (`arXiv:2508.02412v1`; published in *Journal of
Multivariate Analysis*, 211, Article 105524, 2026), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All 26 lemmas and theorems, asymptotic variance formulas, efficiency comparisons, and analytical
simulation-section diagnostics across Sections 1–7 and Appendix A of `arXiv:2508.02412v1` are
formalized inside `namespace Papers.arxiv_2508_02412`. Four repairable statement discrepancies in
the compiled preprint (documented in `## Formalization Notes` below) are accompanied by public
counterexample theorems under standard Lean axioms, joint hypothesis non-vacuity witnesses, and
sharp amended theorems from which all downstream results follow. Empirical R simulation tables,
figures, and narrative discussion in Sections 7–8 are outside formal scope.

## Formalization Notes

Four mathematical statement discrepancies in `arXiv:2508.02412v1` were identified during
formalization. Each affects a compiled mathematical formula or hypothesis under all standing
assumptions of the paper, admits a direct mathematical repair aligned with the authors' proofs, and
is accompanied in `namespace Papers.arxiv_2508_02412` by (1) a public counterexample theorem proved
under standard Lean axioms refuting the literal formula or boundary case on genuine mixture/sample
carriers, (2) a public non-vacuity witness showing all amended hypotheses hold jointly on a concrete
non-degenerate instance, and (3) the amended theorem together with full proofs of all downstream
results.

### 1. Sixth-Moment Covariance Coefficient in Lemma 11 (`main.tex:903–905`)

- **Compiled source statement**: For a general centered two-component Gaussian location mixture
  $\mathbf{x} \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{h}, \boldsymbol{\Sigma}) + \alpha_2
  \mathcal{N}_p(\alpha_1 \mathbf{h}, \boldsymbol{\Sigma})$ with positive-definite covariance
  $\boldsymbol{\Sigma}$, nonzero mean difference $\mathbf{h}$, $\beta = \alpha_1\alpha_2$, and
  $\gamma = \alpha_1 - \alpha_2$ (so $\gamma^2 = 1 - 4\beta$), Lemma 11 states the six covariance
  blocks of $(\mathbf{x}, \mathbf{x} \otimes \mathbf{x}, \|\mathbf{x}\|^2 \mathbf{x})$. In the
  sixth-order block $\mathrm{Cov}(\|\mathbf{x}\|^2 \mathbf{x}) = \mathrm{Cov}(\mathbf{x}\mathbf{x}^\top\mathbf{x})$,
  the compiled statement writes $\gamma$ in place of $1 - 3\beta$ in two terms.
- **Note**: Under the standing assumption $\alpha_1 > \alpha_2 > 0$ with $\alpha_1 + \alpha_2 = 1$,
  the fourth-moment factor arising from the two-point discrete mixture component is
  $\beta(\alpha_1^3 + \alpha_2^3) = \beta(1 - 3\beta)$, whereas $\gamma = \alpha_1 - \alpha_2 \ne
  1 - 3\beta$. Replacing both occurrences of $\gamma$ in $\mathrm{Cov}(\|\mathbf{x}\|^2\mathbf{x})$
  by $1 - 3\beta$ yields the exact general-$(\boldsymbol{\Sigma}, \mathbf{h})$ covariance identity,
  from which the downstream proof of Theorem 1 follows without change.
- **Lean formalization**:
  - **Counterexample**: `Papers.arxiv_2508_02412.not_cov_normSq_smul_literal_gamma`
    (`MixtureMoments.lean`) refutes the literal $\gamma$ formula on a concrete positive-definite
    $p = 2$ Gaussian location mixture.
  - **Amended identity**: `Papers.arxiv_2508_02412.cov_normSq_smul_self` (`MixtureMoments.lean`)
    proves the exact general-$(\boldsymbol{\Sigma}, \mathbf{h})$ covariance formula for
    $\mathrm{Cov}(\|\mathbf{x}\|^2 \mathbf{x})$ with $(1 - 3\beta)$ in place of $\gamma$ in both
    terms, alongside all five remaining blocks (`cov_x`, `cov_x_kronecker`, `cov_x_normSq_smul`,
    `cov_kronecker_self`, `cov_kronecker_normSq_smul`).

---

### 2. Boundary Sample Size $n = p + 1$ in Lemma 6 (`main.tex:356–358`)

- **Compiled source statement**: Lemma 6 states that for any invertible $\mathbf{A} \in
  \mathbb{R}^{p \times p}$ and any $\mathbf{b} \in \mathbb{R}^p$, the sample TOBI estimator
  satisfies $\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{A}^\top\mathbf{x}_i + \mathbf{b}) =
  s\,\mathbf{A}^{-1}\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{x}_i)$ almost surely for some
  sign $s \in \{-1, 1\}$, without stating a lower bound on the sample size $n$ in terms of the
  dimension $p$. The remark following Lemma 6 notes that this requires the leading eigenvalue of
  the sample TOBI third-order matrix
  $$\hat{\mathbf{T}}\bigl(\hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i - \bar{\mathbf{x}})\bigr) =
    \sum_{k=1}^p \hat{\mathbf{T}}_k\bigl(\hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i - \bar{\mathbf{x}})\bigr)^2$$
  (`sampleTobiMatrix`) to be simple almost surely.
- **Note**: When $p \ge 2$ and $n = p + 1$, any affinely independent sample
  $\mathbf{x}_1, \dots, \mathbf{x}_{p+1} \in \mathbb{R}^p$ maps under empirical centering and
  whitening $\mathbf{y}_i = \hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i - \bar{\mathbf{x}})$ to the
  vertices of a centered regular $p$-simplex. By simplex symmetry, `sampleTobiMatrix` collapses to
  a scalar multiple of $\mathbf{I}_p$ almost surely, so its leading eigenvalue has multiplicity
  $p \ge 2$ rather than being simple, and almost-sure affine equivariance up to sign fails.
  Requiring $p = 0 \lor (p = 1 \land n \ge 2) \lor (p \ge 2 \land n \ge p + 2)$ (i.e., $n \ge p + 2$
  whenever $p \ge 2$, and $n \ge 2$ when $p = 1$) restores almost-sure eigenvalue simplicity of
  `sampleTobiMatrix` (via polynomial non-vanishing on i.i.d. Gaussian location mixtures) and leaves
  all asymptotic results ($n \to \infty$) intact.
- **Lean formalization**:
  - **Counterexamples**: `Papers.arxiv_2508_02412.tobiSampleEstimator_not_ae_affineEquivariant_of_succ`
    (`TobiAffineEquivariance.lean`) refutes almost-sure affine equivariance for all $p \ge 2$ at
    $n = p + 1$, and `Papers.arxiv_2508_02412.not_tobiSampleEstimator_ae_affineEquivariant_p2_n3`
    (`SimulationAndShortcutWitnesses.lean`) instantiates this disproof on `iidMixtureMeasure` at
    $p = 2, n = 3$.
  - **Amended theorem & non-vacuity witness**:
    `Papers.arxiv_2508_02412.tobiSampleEstimator_affineEquivariant_ae`
    (`TobiAffineEquivariance.lean`) proves almost-sure affine equivariance up to sign under
    $p = 0 \lor (p = 1 \land n \ge 2) \lor (p \ge 2 \land n \ge p + 2)$ (using
    `ae_separable_charpoly_sampleTobiMatrix` and `ae_hasSimpleLeadingEigenvector_sampleTobiMatrix`),
    instantiated at $p = 2, n = 4$ on `iidMixtureMeasure` by
    `Papers.arxiv_2508_02412.tobiSampleEstimator_ae_affineEquivariant_p2_n4`
    (`SimulationAndShortcutWitnesses.lean`).

---

### 3. Missing Unwhitening Factor $\hat{\mathbf{C}}_2^{-1/2}$ and Sign Ambiguity in Lemma 8 (`main.tex:414–420`)

- **Compiled source statement**: In Section 6, Lemma 8 asserts exact sample affine equivariance
  $\hat{\boldsymbol{\theta}}_{\mathrm{J}}(\mathbf{A}^\top\mathbf{x}_i + \mathbf{b}) =
  \mathbf{A}^{-1}\hat{\boldsymbol{\theta}}_{\mathrm{J}}(\mathbf{x}_i)$ without a sign factor
  $s \in \{-1, 1\}$, where $\hat{\boldsymbol{\theta}}_{\mathrm{J}}(\mathbf{x}_i)$ is displayed as
  $$\hat{\boldsymbol{\theta}}_{\mathrm{J}}(\mathbf{x}_i) \in
    \operatorname*{arg\,max}_{\mathbf{v} \in \mathbb{R}^p,\, \|\mathbf{v}\| = 1}
    \sum_{k=1}^p \bigl(\mathbf{v}^\top \hat{\mathbf{T}}_k \mathbf{v}\bigr)^2$$
  (omitting the unwhitening factor $\hat{\mathbf{C}}_2^{-1/2}$, unlike the population definition
  $\boldsymbol{\theta}_{\mathrm{J}} = \mathbf{C}_2^{-1/2}(\mathbf{x})\mathbf{u}$ and the sample
  formula $\hat{\boldsymbol{\theta}}_{\mathrm{J}} = \hat{\mathbf{C}}_2^{-1/2}\hat{\mathbf{u}}$
  written immediately after Lemma 8 in Section 6).
- **Note**: Two separate issues arise in the literal display:
  1. Because any maximizer $\hat{\mathbf{v}}$ lies on the unit sphere ($\|\hat{\mathbf{v}}\| = 1$)
     whereas $\mathbf{A}^{-1}\hat{\mathbf{v}}$ scales by $a^{-1}$ under $\mathbf{A} = a\mathbf{I}_p$
     ($a > 0, a \ne 1$), omitting the unwhitening factor $\hat{\mathbf{C}}_2^{-1/2}$ makes
     contravariant transformation under non-orthogonal scalings impossible.
  2. Even after restoring $\hat{\mathbf{C}}_2^{-1/2}$, the even quartic objective
     $g(\mathbf{v}) = \sum_{k=1}^p (\mathbf{v}^\top \hat{\mathbf{T}}_k \mathbf{v})^2$ satisfies
     $g(-\mathbf{v}) = g(\mathbf{v})$. Under $\mathbf{A} = -\mathbf{I}_p$, the whitened sample
     transforms by $-\mathbf{I}_p$, negating each $\hat{\mathbf{T}}_k$ and leaving $g(\mathbf{v})$
     unchanged while $\mathbf{A}^{-1}\hat{\boldsymbol{\theta}}_{\mathrm{J}} =
     -\hat{\boldsymbol{\theta}}_{\mathrm{J}}$ flips sign. Thus sample affine equivariance holds up
     to sign, or equivalently as exact set-valued equivariance of the unwhitened maximizer set
     $\{\hat{\mathbf{C}}_2^{-1/2}\hat{\mathbf{v}} : \hat{\mathbf{v}} \in
     \arg\max_{\|\mathbf{v}\|=1} \sum_{k=1}^p (\mathbf{v}^\top \hat{\mathbf{T}}_k \mathbf{v})^2\}$.
- **Lean formalization**:
  - **Counterexamples**: `Papers.arxiv_2508_02412.not_literal_jade_ae_without_whitening` and
    `Papers.arxiv_2508_02412.not_literal_jade_ae_without_sign_of_objective`
    (`JadeAsymptotics.lean`) refute both the unwhitened formula and sign-free single-valued
    equivariance.
  - **Amended theorem & non-vacuity witness**:
    `Papers.arxiv_2508_02412.isSampleJadeEstimator_affineEquivariant` (`JadeCore.lean`) proves
    exact set-valued sample affine equivariance of `IsSampleJadeEstimator` whenever
    $\hat{\mathbf{C}}_2 \succ \mathbf{0}$, and
    `Papers.arxiv_2508_02412.sampleJadeEstimator_affineEquivariant_nonvacuity`
    (`SimulationAndShortcutWitnesses.lean`) exhibits a concrete 3-point sample in $\mathbb{R}^2$
    satisfying all hypotheses jointly.

---

### 4. Sign Condition $B > 0$ vs. $B \ne 0$ in Theorem 2 (`main.tex:158–163`) and Lemma 12 (`main.tex:1108–1117`)

- **Compiled source statement**: Theorem 2 assumes that $\hat{\boldsymbol{\theta}}$ is affine
  equivariant ($\hat{\boldsymbol{\theta}}(\mathbf{A}^\top\mathbf{x}_i + \mathbf{b}) =
  \mathbf{A}^{-1}\hat{\boldsymbol{\theta}}(\mathbf{x}_i)$) and satisfies
  $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{x}_i) - B\boldsymbol{\theta}) \rightsquigarrow
  \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda})$ for some $B \ne 0$, and concludes that
  $\sqrt{n}\bigl(\hat{\boldsymbol{\theta}}(\mathbf{x}_i)/\|\hat{\boldsymbol{\theta}}(\mathbf{x}_i)\|
  - \boldsymbol{\theta}/\|\boldsymbol{\theta}\|\bigr) \rightsquigarrow \mathcal{N}_p(\mathbf{0},
  C (\tau / \|\boldsymbol{\theta}\|^2)\mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}})$.
  Similarly, Lemma 12 assumes $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - B\mathbf{m}) =
  O_P(1)$ for some $B \ne 0$ and concludes that
  $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{x}_i)/\|\hat{\boldsymbol{\theta}}(\mathbf{x}_i)\| -
  \boldsymbol{\theta}/\|\boldsymbol{\theta}\|)$ equals a linear image of
  $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i)/\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\| -
  \mathbf{m}/\|\mathbf{m}\|)$ up to $o_P(1)$.
- **Note**: In the proof of Lemma 12 (`main.tex:1132–1140`), simplifying
  $(B\boldsymbol{\Sigma}^{-1/2}\mathbf{m}) / \|B\boldsymbol{\Sigma}^{-1/2}\mathbf{m}\|$ to
  $\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$ uses $B / |B| = +1$ and therefore holds if and only
  if $B > 0$. When $B < 0$ (for example, taking $\hat{\boldsymbol{\theta}} :=
  -\hat{\boldsymbol{\theta}}_{\mathrm{R}}$, which satisfies exact affine equivariance and
  $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - B\mathbf{m}) \rightsquigarrow
  \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$ with $B < 0$), the normalized estimator
  converges in probability to $-\boldsymbol{\theta}/\|\boldsymbol{\theta}\| \ne
  +\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$, so
  $\sqrt{n}(\hat{\boldsymbol{\theta}}/\|\hat{\boldsymbol{\theta}}\| -
  \boldsymbol{\theta}/\|\boldsymbol{\theta}\|)$ diverges along
  $-2\sqrt{n}\,\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$. Requiring $B > 0$ (or centering around
  $\mathrm{sign}(B)\,\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$ for general $B \ne 0$) repairs
  both Lemma 12 and Theorem 2; for $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ under $\alpha_1 >
  \alpha_2 > 0$ one has $B > 0$ automatically, while TOBI and 3-JADE already use sign alignment.
- **Lean formalization**:
  - **Counterexamples**:
    `Papers.arxiv_2508_02412.not_ae_standardized_reduction_literal_nonzero_B` and
    `Papers.arxiv_2508_02412.not_limiting_cov_form_literal_nonzero_B`
    (`ErrataAndWitnesses.lean`) refute the literal $B \ne 0$ versions of Lemma 12 and Theorem 2 on
    `iidMixtureMeasure` at $p = 2$.
  - **Amended theorems & non-vacuity witness**:
    `Papers.arxiv_2508_02412.ae_standardized_reduction` (`AffineEquivariance.lean`) and
    `Papers.arxiv_2508_02412.limiting_cov_form_of_affineEquivariant`
    (`AffineEquivariantAsymptotics.lean`) prove Lemma 12 and Theorem 2 under $B > 0$;
    `Papers.arxiv_2508_02412.limiting_cov_form_of_affineEquivariant_nonzero_sign`
    (`ErrataAndWitnesses.lean`) proves the signed generalization for all $B \ne 0$ centering around
    $\mathrm{sign}(B)\,\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$; and
    `Papers.arxiv_2508_02412.limiting_cov_form_nonvacuity` (`ErrataAndWitnesses.lean`) provides a
    concrete $p = 2$ non-vacuity witness on `iidMixtureMeasure`.

---

### Editorial and Expository Notes

- **Section 7 asymptotic variance prose (`main.tex:625–627`)**: In explaining how the universal
  constant $C$ is estimated empirically in simulations, the prose notes that for $\mathbf{t} \perp
  \mathbf{h}$ with $\|\mathbf{t}\| = 1$, $Y_n := \mathbf{t}^\top\hat{\boldsymbol{\theta}}(\mathbf{X}_n)
  / \|\hat{\boldsymbol{\theta}}(\mathbf{X}_n)\|$ satisfies $\sqrt{n}\,Y_n \rightsquigarrow
  \mathcal{N}(0, C)$ and adds informally that $n\,\mathrm{Var}[Y_n] \to C$ as $n \to \infty$. While
  $|Y_n| \le 1$ guarantees exact finite-sample integrability and $\mathrm{E}[Y_n] = 0$ by reflection
  symmetry (formalized in `Papers.arxiv_2508_02412.orth_proj_normalized_ae_symm_and_clt`), the
  rescaled squares $n\,Y_n^2$ are bounded only by $n$, so deducing moment convergence
  $\mathrm{E}[n\,Y_n^2] \to C$ from distributional convergence $\sqrt{n}\,Y_n \rightsquigarrow
  \mathcal{N}(0, C)$ requires an additional uniform-integrability condition on $\{n\,Y_n^2\}_{n \ge 1}$.
- **Minor Appendix A typographical slips**: A few intermediate proof lines in Appendix A contain
  benign typographical slips that do not enter theorem statements (such as omitting transpose
  symbols in intermediate quadratic displays).

## Source & Attribution

- **Title**: *Unsupervised linear discrimination using skewness*
- **Author(s)**: Una Radojičić, Klaus Nordhausen, Joni Virta
- **Copyright**: Copyright © 2025 Una Radojičić, Klaus Nordhausen, Joni Virta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02412 (`arXiv:2508.02412v1`); published in *Journal of Multivariate Analysis*, 211, Article 105524 (2026), DOI: https://doi.org/10.1016/j.jmva.2025.105524
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

| Source item (`arXiv:2508.02412v1`) | Mathematical content | Primary Lean declaration(s) (`Papers.arxiv_2508_02412.*`) |
|:--- |:--- |:--- |
| §1 (Introduction) | Two-group Gaussian location mixture $\alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}) + \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ ($\alpha_1 > \alpha_2 > 0$), discriminant direction $\boldsymbol{\theta} = \boldsymbol{\Sigma}^{-1}\mathbf{h}$, Mahalanobis separation $\tau = \mathbf{h}^\top\boldsymbol{\Sigma}^{-1}\mathbf{h}$, $\beta = \alpha_1\alpha_2$, $\gamma = \alpha_1 - \alpha_2$ | `gaussianLocationMixture`, `IsIIDGaussianLocationMixture`, `iidMixtureMeasure`, `discriminantDir`, `mahalanobisTau`, `mixtureBeta`, `mixtureGamma` |
| Lemma 1 (§2) | Population recovery of $\boldsymbol{\Sigma}$ and $\boldsymbol{\theta}$ from $(\mathbf{C}_2, \mathbf{c}_3)$ | `momPopMatrix`, `momPopEstimator`, `momPopMatrix_eq_cov`, `discriminantDir_eq_momPopEstimator`, `discriminantDir_eq_momPopEstimator_centered` |
| Theorem 1 (§2) | Limiting Gaussian distribution of the normalized method-of-moments estimator $\hat{\boldsymbol{\theta}}_{\mathrm{M}}$ under general $(\boldsymbol{\mu}_1, \boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ with explicit $\omega_1, \omega_2$ and covariance $\boldsymbol{\Upsilon}_{\mathrm{M}}$ | `momAsympOmega1`, `momAsympOmega2`, `momAsympCov`, `momAsympCov_eq_quadForm`, `posSemidef_momAsympCov`, `limiting_methodOfMoments_centered`, `limiting_methodOfMoments` |
| Theorem 2 (§3) | Universal limiting covariance $C(\tau/\|\boldsymbol{\theta}\|^2)\mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}}$ with $C > 0$ depending only on $(\alpha_1, p, \tau)$ for affine equivariant estimators (repaired for $B > 0$ and signed $B \ne 0$; see Note #4) | `limiting_cov_form_of_affineEquivariant`, `limiting_cov_const_invariant_of_same_tau`, `limiting_cov_form_of_affineEquivariant_nonzero_sign`, `not_limiting_cov_form_literal_nonzero_B`, `limiting_cov_form_nonvacuity` |
| Theorem 3 (§3) | Asymptotic variance shortcut for whitening-based estimators $\hat{\boldsymbol{\theta}}(\mathbf{x}_i) = \hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i)\hat{\mathbf{u}}(\hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i)(\mathbf{x}_i - \bar{\mathbf{x}}))$ (matrix and Kronecker-vec forms) | `whiteningEstimator`, `whiteningEstimator_affineEquivariant`, `whitening_shortcut_asymptotic_var`, `whitening_shortcut_asymptotic_var_vec`, `whitening_shortcut_nonvacuity` |
| Theorem 4 (§3) | Distribution of the whitened mixture $\mathbf{C}_2^{-1/2}(\mathbf{x})\{\mathbf{x} - \mathrm{E}(\mathbf{x})\} = \mathbf{O}\mathbf{z}$ up to an orthogonal matrix $\mathbf{O}$ and invariance of the Mahalanobis separation $\tau$ | `whitening_gaussianLocationMixture`, `whitening_mahalanobis_eq`, `IsIIDGaussianLocationMixture.whiten` |
| Lemma 2 (§4) | Population and sample affine equivariance of $\boldsymbol{\theta}_{\mathrm{R}}(\mathbf{x}) = \mathbf{C}_2^{-1/2}(\mathbf{x})\mathbf{c}_3(\mathbf{x}_w)$ and $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ | `aeMomPopEstimator`, `aeMomSampleEstimator`, `aeMomPopEstimator_affineEquivariant`, `aeMomPopEstimator_isPopAffineEquivariant`, `aeMomSampleEstimator_affineEquivariant`, `aeMomSampleEstimator_isSampleAffineEquivariant` |
| Lemma 3 (§4) | Fisher consistency $\boldsymbol{\theta}_{\mathrm{R}}(\mathbf{x}) = \frac{\beta\gamma\tau}{(1+\beta\tau)^2}\boldsymbol{\theta}$ | `aeMomPopEstimator_fisherConsistent`, `aeMomPopEstimator_fisherConsistent_centered` |
| Theorem 5 (§4) | Limiting Gaussian distribution of normalized $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ with constant $C = C_0 + \frac{2(p+1)(1+\beta\tau)^4}{\beta^2(1-4\beta)\tau^3} > C_0$ | `aeMomLimitingConst`, `limitingConstC0_lt_aeMomLimitingConst`, `aeMom_orthCompl_cov_eq`, `aeMom_std_linearization`, `limiting_aeMomEstimator`, `aeMom_std_clt` |
| Lemma 4 (§5) | Loperfido's sum-of-squares decomposition $\mathbf{T}(\mathbf{x}_w) = \sum_{k=1}^p \mathbf{T}_k(\mathbf{x}_w)^2$ (population and sample) | `thirdMomentSliceMatrix`, `sampleThirdMomentSliceMatrix`, `tobiMatrix`, `sampleTobiMatrix`, `tobiMatrix_eq_sum_sq`, `sampleTobiMatrix_eq_sum_sq` |
| Lemma 5 (§5) | Fisher consistency of population TOBI $\boldsymbol{\theta}_{\mathrm{L}}(\mathbf{x}) = s\{\tau(1+\beta\tau)\}^{-1/2}\boldsymbol{\theta}$ ($s \in \{-1, 1\}$) | `tobiPopEstimator`, `tobi_whitenMeasure_rankOne_params`, `tobiPopEstimator_fisherConsistent` |
| Lemma 6 (§5) | Almost-sure affine equivariance up to sign of sample TOBI $\hat{\boldsymbol{\theta}}_{\mathrm{L}}$ (repaired for $p \le 1 \lor n \ge p + 2$ with $n = p + 1$ counterexamples; see Note #2) | `tobiSampleEstimator_affineEquivariant_of_simple`, `tobiPopEstimator_affineEquivariant`, `ae_separable_charpoly_sampleTobiMatrix`, `ae_hasSimpleLeadingEigenvector_sampleTobiMatrix`, `tobiSampleEstimator_affineEquivariant_ae`, `tobiSampleEstimator_not_ae_affineEquivariant_of_succ`, `not_tobiSampleEstimator_ae_affineEquivariant_p2_n3`, `tobiSampleEstimator_ae_affineEquivariant_p2_n4` |
| Theorem 6 (§5) | Limiting Gaussian distribution of hemisphere-aligned normalized sample TOBI $\hat{\boldsymbol{\theta}}_{\mathrm{L}}$ with constant $C_0$ | `limiting_tobiEstimator` |
| Lemma 7 (§6) | Fisher consistency of population 3-JADE $\boldsymbol{\theta}_{\mathrm{J}} = s\{\tau(1+\beta\tau)\}^{-1/2}\boldsymbol{\theta}$ ($s \in \{-1, 1\}$) | `jadeObjective`, `jadePopEstimator`, `jadePopEstimator_fisherConsistent` |
| Lemma 8 (§6) | Sample affine equivariance of 3-JADE (repaired by restoring $\hat{\mathbf{C}}_2^{-1/2}$ unwhitening and $\pm 1$ / set-valued equivariance; see Note #3) | `IsSampleJadeEstimator`, `isSampleJadeEstimator_affineEquivariant`, `jadeSampleEstimator`, `isSampleJadeEstimator_jadeSampleEstimator`, `not_literal_jade_ae_without_whitening`, `not_literal_jade_ae_without_sign_of_objective`, `sampleJadeEstimator_affineEquivariant_nonvacuity` |
| Theorem 7 (§6) | Limiting Gaussian distribution of hemisphere-aligned normalized sample 3-JADE $\hat{\boldsymbol{\theta}}_{\mathrm{J}}$ with constant $C_0$ (plus Lagrangian critical-point equation and Algorithm 1 in `JadeCore.lean`) | `jade_sample_consistency`, `jade_lagrangian_expansion`, `jade_sample_orth_linearization`, `limiting_jadeEstimator` |
| §7 (Simulations) | Analytical simulation diagnostics: maximal similarity index and orthogonal projection reflection symmetry / Gaussian limit | `maximalSimilarityIndex`, `maximalSimilarityIndex_mem_Icc`, `maximalSimilarityIndex_smul_right`, `maximalSimilarityIndex_sub_one_isLittleOInProb`, `orth_proj_normalized_ae_symm_and_clt` |
| Lemma 9 (Appendix A) | Joint influence linearization and multivariate Gaussian limit of $\sqrt{n}(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3)$ | `momCenteringMatrix`, `momMomentBlockMatrix`, `momJointInfluenceMatrix`, `momJointLimitingCov`, `joint_limiting_linearization`, `joint_limiting_moments` |
| Lemma 10 (Appendix A) | First-order stochastic linearization of $\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathrm{M}} - \boldsymbol{\theta})$ | `momThirdMomentJacobian`, `momSampleLinearizationMatrix`, `methodOfMoments_sample_linearization` |
| Lemma 11 (Appendix A) | Six covariance blocks of $(\mathbf{x}, \mathbf{x} \otimes \mathbf{x}, \|\mathbf{x}\|^2 \mathbf{x})$ under a general centered Gaussian location mixture (with Note #1 repair $1 - 3\beta$ in place of $\gamma$) | `cov_x`, `cov_x_kronecker`, `cov_x_normSq_smul`, `cov_kronecker_self`, `cov_kronecker_normSq_smul`, `cov_normSq_smul_self`, `not_cov_normSq_smul_literal_gamma` |
| Lemma 12 (Appendix A) | Standardized asymptotic reduction of normalized affine equivariant estimators from general $(\boldsymbol{\mu}_1, \boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ to $\mathbf{z}_i$ (repaired for $B > 0$; see Note #4) | `ae_standardized_reduction`, `not_ae_standardized_reduction_literal_nonzero_B` |
| Lemma 13 (Appendix A) | Classification of symmetric matrices invariant under the orthogonal stabilizer of a unit vector | `eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer`, `eq_smul_lineProj_add_orthComplProj_of_orthogonal_stabilizer` |
| Lemma 14 (Appendix A) | Invertibility and closed-form inverse of Kronecker products and Kronecker sums of $\mathbf{I}_p + \alpha \mathbf{u}\mathbf{u}^\top$ ($\alpha > -1$, specialized to $\alpha \ge 0$) | `isUnit_kronecker_one_add_smul_vecMulVec`, `inv_kronecker_one_add_smul_vecMulVec`, `isUnit_kronecker_one_add_smul_vecMulVec_of_nonneg`, `inv_kronecker_one_add_smul_vecMulVec_of_nonneg`, `isUnit_kroneckerSum_one_add_smul_vecMulVec`, `inv_kroneckerSum_one_add_smul_vecMulVec` |
| Lemma 15 (Appendix A) | Standardized moment identity $\mathrm{E}[\mathbf{x}\mathbf{x}^\top\mathbf{A}^2\mathbf{x}] = \beta\gamma\Delta^2\tau\mathbf{m}$ | `integral_mulVec_posDefInvSqrt_sq_mulVec` |
| Lemma 16 (Appendix A) | Perturbed rank-one leading eigenvector linearization | `leadingEigenvector_linearization`, `exists_sign_leadingEigenvector_linearization` |
| Lemma 17 (Appendix A) | Standardized $O_P(n^{-1/2})$ rate and first-order linearization of sample TOBI | `tobi_std_linearization` |
| Lemma 18 (Appendix A) | Closed-form expressions for $\mathbf{T}_k(\mathbf{x}_w)$, $\mathbf{T}_k(\mathbf{x}_w)\mathbf{u}$, and $\mathbf{u}^\top\mathbf{T}_k(\mathbf{x}_w)\mathbf{u}$ on the standardized whitened mixture | `thirdMomentSliceMatrix_whitened_eq`, `thirdMomentSliceMatrix_whitened_mulVec`, `thirdMomentSliceMatrix_whitened_quad` |
| Lemma 19 (Appendix A) | Closed-form limiting 3-JADE Lagrangian Hessian, eigenvalues along $\mathbf{m}$ and $\mathbf{m}^\perp$, invertibility, and inverse actions on $\mathbf{m}^\perp$ | `jadeHessianMatrix`, `jadeHessianLimit`, `jadeHessianLimit_eq`, `jadeHessianLimit_eigenval_self`, `jadeHessianLimit_eigenval_orth`, `jadeHessianLimit_isUnit`, `jadeHessianLimit_inv_mulVec_orth`, `jadeHessianLimit_vecMul_inv_orth` |

## Module Architecture

| Module (`Papers/arxiv_2508_02412/`) | Role |
|:--- |:--- |
| `GaussianStein.lean` | Univariate and multivariate Gaussian Stein identities and polynomial moment integrability |
| `GaussianOrthogonalMoments.lean` | Whitening decomposition for i.i.d. mixtures (`IsIIDGaussianLocationMixture.whiten`), Gaussian variance uniqueness, and orthonormal-basis Fubini moment integrals |
| `RankOneKronecker.lean` | Rank-one matrix perturbations, positive-definite square roots, orthogonal-stabilizer classification (Lemma 13), and Kronecker product/sum inverses (Lemma 14) |
| `UnivariateMixtureVariance.lean` | Standardized two-point discrete mixture moments ($\beta = \alpha_1\alpha_2$, $\gamma = \alpha_1 - \alpha_2$) and univariate variance identities |
| `MixtureBasic.lean` | Two-group Gaussian location mixture measure, discriminant direction, and Mahalanobis separation |
| `MixtureMoments.lean` | Population mixture moments, method-of-moments recovery (Lemma 1), six-block covariance identities (Lemma 11), and Note #1 counterexample and repair |
| `GaussianContiguity.lean` | Finite-sample Gaussian mixture contiguity obstruction and orthogonal transitivity for strict positivity $C > 0$ and $\tau$-only parameter invariance in Theorem 2 |
| `AffineEquivariance.lean` | Population and sample affine/orthogonal equivariance, whitening estimator, standardized reduction (Lemma 12), whitening theorem (Theorem 4), affine equivariant method-of-moments equivariance and Fisher consistency (Lemmas 2–3), and Lemma 15 |
| `AsymptoticLinearization.lean` | Convergence in probability, $o_P(1)$ / $O_P(1)$ calculus, multivariate Slutsky, and normalization derivative linearization |
| `AffineEquivariantAsymptotics.lean` | Universal limiting covariance structure (Theorem 2) and whitening linearization shortcut (Theorem 3) |
| `WhiteningLinearization.lean` | $\sqrt{n}$-linearization of sample mean, sample covariance, and inverse square-root whitening $\hat{\mathbf{C}}_2^{-1/2}$ |
| `ThirdMomentSliceLinearization.lean` | $\sqrt{n}$-linearization of empirical third-moment slices $\hat{\mathbf{T}}_k$ and third-moment vectors |
| `EigenvectorLinearization.lean` | Measurable unit-sphere maximizer / leading eigenvector selection and perturbed rank-one leading eigenvector linearization (Lemma 16) |
| `SignAlignedTransfer.lean` | Sign-aligned affine equivariant transfer from whitened unit-vector limits to general Gaussian mixtures |
| `MethodOfMomentsJointLimit.lean` | I.i.d. mixture predicate, sample method-of-moments estimator, and joint limiting Gaussian distribution of $(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3)$ (Lemma 9) |
| `MethodOfMomentsLinearization.lean` | Sample method-of-moments stochastic Fréchet linearization (Lemma 10) |
| `MethodOfMomentsAsymptotics.lean` | Limiting Gaussian distribution of the normalized method-of-moments estimator $\hat{\boldsymbol{\theta}}_{\mathrm{M}}$ (Theorem 1) |
| `AeMomAsymptotics.lean` | Standardized linearization and limiting distribution of the affine equivariant method-of-moments estimator $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ (Theorem 5) |
| `TobiCore.lean` | Third-moment slice matrices $\mathbf{T}_k$, TOBI matrix $\mathbf{T} = \sum_k \mathbf{T}_k^2$ (Lemma 4), whitened slice formulas (Lemma 18), and population TOBI Fisher consistency (Lemma 5) |
| `TobiSimplicityCurve.lean` | Polynomial curve witness with distinct eigenvalues for `sampleTobiMatrix` in $\mathbb{R}^p$ |
| `TobiGenericSimplicity.lean` | Polynomial Zariski-openness and generic eigenvalue simplicity for `sampleTobiMatrix` |
| `TobiSampleRegularity.lean` | Almost-sure sample covariance positive definiteness, `sampleTobiMatrix` eigenvalue simplicity for $n \ge p + 2$, and $n = p + 1$ simplex collapse |
| `TobiAffineEquivariance.lean` | Population and sample TOBI affine equivariance up to sign and Note #2 boundary disproof (Lemma 6) |
| `TobiAsymptotics.lean` | Standardized TOBI linearization (Lemma 17) and limiting distribution of $\hat{\boldsymbol{\theta}}_{\mathrm{L}}$ (Theorem 6) |
| `JadeCore.lean` | 3-JADE objective $\sum_k (\mathbf{v}^\top \mathbf{T}_k \mathbf{v})^2$, Lagrangian fixed-point characterization, Algorithm 1, population Fisher consistency (Lemma 7), repaired sample equivariance (Lemma 8), and limiting Hessian (Lemma 19) |
| `JadeConsistency.lean` | Measurable sample 3-JADE estimator `jadeSampleEstimator` and sign-aligned consistency under standardized mixtures |
| `JadeLagrangianExpansion.lean` | Second-order Taylor and Hessian perturbation expansion for sample 3-JADE |
| `JadeAsymptotics.lean` | Orthogonal linearization, limiting distribution of sample 3-JADE $\hat{\boldsymbol{\theta}}_{\mathrm{J}}$ (Theorem 7), and Note #3 literal counterexamples |
| `ErrataAndWitnesses.lean` | Canonical i.i.d. product measure `iidMixtureMeasure`, full-vector standardized CLTs, and Note #4 disproofs, signed repair, and non-vacuity witness |
| `SimulationAndShortcutWitnesses.lean` | Theorem 3 non-vacuity witness, concrete $p = 2$ product-measure witnesses for Notes #2–#3, and Section 7 simulation diagnostics |
