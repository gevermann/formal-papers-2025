# Sampling models for selective inference (`arXiv:2502.02213`)

Lean 4 formalization of Daniel García Rasines and G. Alastair Young, *Sampling models for selective
inference* (`arXiv:2502.02213`).

All definitions, examples, propositions, counterexamples, repairs, and applications in the compiled
source (`sn-article.tex`, lines 1–360) are formalized completely with
zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
external megatheorems. Two local discrepancies in Section 4 (the exponential approximate-mode remark
on line 318 and the unregularized statement/proof Jacobian formula of Proposition 2 on lines
325–336) are documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Sampling models for selective inference*
- **Author(s)**: Daniel García Rasines, G. Alastair Young
- **Copyright**: Copyright © 2025 Daniel García Rasines, G. Alastair Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02213 (`arXiv:2502.02213v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2502_02213` and are exported by the umbrella
module `Papers/arxiv_2502_02213.lean`.

| Module | Sections / Items | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_02213/Defs.lean` | Sections 1–2, Examples 1–2 (`sn-article.tex:132-187`) | `IsSelectionFunction`, `IsMultiSelectionFamily`, `indicatorSelection`, `randomisedSelection`, `selectionProb`, `selectiveDensity`, `integral_selectiveDensity`, `fileDrawerDetSelection`, `fileDrawerRandSelection`, `fileDrawer_selectiveExpectation_gt`, `subDesignMatrix`, `regressionProjectionParam`, `regressionProjectionParam_normal_eq`, `regressionProjectionParam_sq_dist_eq`, `selectionProb_prod`, `selectiveDensity_prod`, `bayesianPosterior`, `fixedRegimePosterior`, `randomRegimePosterior`, `fixedRegimePosterior_ratio`, `randomRegimePosterior_eq_bayesianPosterior` |
| `Papers/arxiv_2502_02213/SamplingModels.lean` | Section 3, Examples 3–5 (`sn-article.tex:188-280`) | `condSelectionProb`, `jointSelectionProb`, `condSelectiveDensity`, `uncondSelectiveDensity`, `integral_condSelectiveDensity_marginal_A`, `integral_uncondSelectiveDensity_marginal_A`, `uncondSelectiveDensity_div_marginal_eq`, `stdNormalCDF`, `randomSampleSizeUncondSelectiveDensity`, `randomSampleSizeSelectiveMarginalPMF`, `randomSampleSizeCondSelectiveDensity`, `integral_randomSampleSizeUncondSelectiveDensity`, `integral_randomSampleSizeCondSelectiveDensity`, `locationNormConst`, `locationNormConst_eq_zero`, `locationCondDensity`, `locationPValue`, `locationSelectiveDensity`, `nuisanceCondSelectiveDensity`, `nuisanceUncondSelectiveDensity`, `expFamilyJointDensity`, `expFamilyCondDensity_eq_free_of_nuisance`, `winnerFirstSelection`, `winnerJointSelectiveDensity`, `winnerCondSelectiveDensity`, `winnerJointSelectiveDensity_cond_eq` |
| `Papers/arxiv_2502_02213/Ancillarity.lean` | Section 4 Part 1, Proposition 1 (`sn-article.tex:281-319`) | `IsMinimalSufficientStat`, `selectiveDensity_ratio`, `isMinimalSufficientStat_selective_iff`, `selectiveMarginalA`, `integral_nuisanceUncondSelectiveDensity_marginal_A`, `selectiveCondDensity_eq_free_of_nuisance`, `IsCompleteForNuisance`, `IsGAncillary`, `selectiveMarginalExpectation_eq`, `isGAncillary_selective_iff` (Proposition 1), `HasPerfectFit`, `HasExactMode`, `exponential_not_hasExactMode`, `exponential_hasPerfectFit_unrestricted`, `exponential_not_hasPerfectFit_boundedBelow`, `logExponentialDensity`, `logExponential_hasExactMode`, `logExponential_hasPerfectFit` |
| `Papers/arxiv_2502_02213/TildeMAncillarity.lean` | Section 4 Part 2, Definition 1, Proposition 2 (`sn-article.tex:320-336`) | `SmoothOpenBijection`, `transformedDensity1D`, `IsTildeMAncillary1D`, `IsExactTildeMAncillary1D`, `proposition2_counterexample_discontinuous_phi`, `antiderivSmoothOpenBijection`, `antiderivSmoothOpenBijection_deriv_invFun`, `isTildeMAncillary1D_selective_iff` (repaired 1D Proposition 2), `isExactTildeMAncillary1D_selective_iff`, `SmoothOpenBijectionRn`, `transformedDensityRn`, `IsTildeMAncillaryRn`, `coordZeroSmoothOpenBijection`, `coordZeroSmoothOpenBijection_det_fderiv_invFun`, `isTildeMAncillaryRn_selective_iff` (repaired multivariate Proposition 2) |
| `Papers/arxiv_2502_02213/Applications.lean` | Section 4 applications & Examples 2–3 non-degeneracy (`sn-article.tex:149`, `197-201`, `338-342`) | `gaussianPosDefDensity`, `gaussianPosDef_isCompleteForNuisance`, `gaussianIsotropic_isCompleteForNuisance`, `gaussianWinner_condSelectionProb_eq_gaussianQ`, `gaussianWinner_isGAncillary`, `gaussianWinner_isTildeMAncillary`, `gaussianWinner1D_selective_ancillarity`, `linearContrastReconstruct`, `linearContrastReconstruct_proj`, `linearContrast_norm_sq_split`, `linearContrast_A_isGAncillary_selective`, `linearContrast_A_isTildeMAncillary_nonselective`, `linearContrast_A_isTildeMAncillary_selective`, `linearContrast_selectiveCond_truncatedGaussian`, `regressionProjectionParam_unique_min`, `stdNormalCDF_strictMono`, `randomSampleSizeSelectiveMarginalPMF_depends_on_theta` |

## Verification

Build and check axioms for this formalization:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2502_02213
```

## Formalization Notes

This section records mathematical discrepancies found in the compiled TeX source
(`sn-article.tex`, `arXiv:2502.02213v1`) of Daniel García Rasines and
G. Alastair Young, *Sampling models for selective inference*, together with the formalized
counterexamples and sharp repairs proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2502_02213/`.

---

### 1. Exponential family and approximate-mode perfect fit (`sn-article.tex:318`)

- **Compiled statement (`sn-article.tex:313-318`)**: Equation (3)
  (`sn-article.tex:315`) defines Barndorff-Nielsen's perfect-fit condition for a family of densities
  $\{g(\cdot; \lambda) : \lambda \in \Lambda\}$ at an observation $x \in \mathcal{X}$ as
  $$
  \forall \varepsilon > 0,\;\exists \lambda \in \Lambda,\quad
  g(x; \lambda) > (1 - \varepsilon)\sup_{\tilde x \in \mathcal{X}} g(\tilde x; \lambda).
  $$
  Line 318 then remarks: *"For example, the family of exponential distributions does not provide a
  perfect fit for any positive observation, as all the densities have mode $0$."*
- **Discrepancy**: While no $x > 0$ is an **exact** mode of any exponential density
  $g(x; \lambda) = \lambda e^{-\lambda x}$ on $(0, \infty)$, under the **approximate-mode**
  criterion (3) with unrestricted rate space $\Lambda = (0, \infty)$ we
  have $\sup_{\tilde x > 0} \lambda e^{-\lambda \tilde x} = \lambda$, so
  $g(x; \lambda) / \sup_{\tilde x > 0} g(\tilde x; \lambda) = e^{-\lambda x} \to 1$ as
  $\lambda \to 0^+$. Thus every $x > 0$ satisfies Equation (3) for the
  unrestricted exponential family.
- **Formalized counterexample**: `Papers.arxiv_2502_02213.exponential_hasPerfectFit_unrestricted`
  (in `Papers/arxiv_2502_02213/Ancillarity.lean`) proves `HasPerfectFit (Set.Ioi 0) ... x` for
  every $x > 0$ with $\Lambda = (0, \infty)$ by taking $\lambda = \min(\varepsilon, 1) / (2x)$.
- **Sharp repair**:
  - Under exact-mode perfect fit (`HasExactMode`), no $x > 0$ admits a mode in the exponential
    family (`Papers.arxiv_2502_02213.exponential_not_hasExactMode`).
  - Under approximate-mode perfect fit (`HasPerfectFit`), the non-perfect-fit conclusion holds at
    every $x > 0$ whenever the rate parameter is bounded below by some $\lambda_0 > 0$, i.e.
    $\Lambda = [\lambda_0, \infty)$
    (`Papers.arxiv_2502_02213.exponential_not_hasPerfectFit_boundedBelow`).
  - After the log-transformation $Z = \log X$, every $z \in \mathbb{R}$ is an exact (hence also
    approximate) mode at $\lambda = e^{-z}$
    (`Papers.arxiv_2502_02213.logExponential_hasExactMode`,
    `Papers.arxiv_2502_02213.logExponential_hasPerfectFit`).

---

### 2. Proposition 2: missing smoothness assumption on $\varphi(\psi; \cdot)$ and Jacobian factor in the proof (`sn-article.tex:325-336`)

- **Compiled statement (`sn-article.tex:325-327`)**: Proposition 2 states:
  *"If the selection mechanism is such that $\varphi(\psi; a) > 0$ for all possible $(\psi, a)$,
  then $A$ is $\tilde M$-ancillary in the non-selective model if and only if it is $\tilde M$-ancillary
  in the selective model."*
- **Discrepancies**:
  1. **Missing smoothness hypothesis on $a \mapsto \varphi(\psi; a)$**: Definition 1
     (`sn-article.tex:320-322`) requires the change of variable $h$ on the
     open sample space $\mathcal{A}$ to be a **smooth bijection**. Positivity
     $\varphi(\psi; a) > 0$ alone does not guarantee smoothness or even continuity of
     $a \mapsto \varphi(\psi; a)$. If $\varphi(\psi; \cdot)$ has a jump discontinuity, no smooth
     bijection $h$ can remove the jump, and $\tilde M$-ancillarity can fail after selection.
  2. **Proof formula typography (`sn-article.tex:334`)**: In constructing $Z_2 = h_2(Z_1)$, the
     proof asks for $h_2$ to have absolute Jacobian determinant
     $\varphi(\psi; h_1^{-1}(z_1)) |J h_1^{-1}(z_1)|$ (and writes
     $f_{Z_1}(h_2^{-1}(z_1); \psi, \chi)$ instead of $f_{Z_1}(h_2^{-1}(z_2); \psi, \chi)$). Since
     the transformed density $f_{Z_1}(z_1; \psi, \chi) = f_A(h_1^{-1}(z_1); \psi, \chi)
     |J h_1^{-1}(z_1)|$ already includes $|J h_1^{-1}(z_1)|$, cancelling the selection weight
     $\varphi(\psi; h_1^{-1}(z_1))$ requires $|\det J h_2(z_1)| = \varphi(\psi; h_1^{-1}(z_1))$
     (equivalently $|\det J h_2^{-1}(z_2)| = \varphi(\psi; h_1^{-1}(h_2^{-1}(z_2)))^{-1}$), without
     the extra factor $|J h_1^{-1}(z_1)|$.
- **Formalized counterexample**:
  `Papers.arxiv_2502_02213.proposition2_counterexample_discontinuous_phi` (in
  `Papers/arxiv_2502_02213/TildeMAncillarity.lean`) constructs independent $T \sim N(\psi, 1)$ and
  $A \sim N(\chi, 1)$ on $\mathcal{A} = \mathbb{R}$ with $\Theta = \mathbb{R} \times \mathbb{R}$
  and the valid selection function $p(t, a) = \mathbf{1}\{a > 0\} + \frac{1}{2}\mathbf{1}\{a \le 0\}
  \in [0, 1]$. All Section 4 standing hypotheses and the literal hypothesis $\varphi(\psi; a) > 0$
  hold (with $\varphi(\psi; a) \in \{1/2, 1\}$ and $\varphi(\psi, \chi) \ge 1/2 > 0$ everywhere),
  and $A$ is $\tilde M$-ancillary in the non-selective model, yet $A$ is not $\tilde M$-ancillary in
  the selective model because every smooth bijection preserves the factor-$2$ jump at $a = 0$,
  violating Equation (3) at $h(0)$ for $\varepsilon = 1/4$.
- **Sharp repair**:
  - In one dimension on any nonempty open interval $\mathcal{A} \subseteq \mathbb{R}$, assuming
    $\varphi(\psi; a) > 0$ and $a \mapsto \varphi(\psi; a)$ is $C^\infty$ smooth on $\mathcal{A}$
    (with $\varphi(\psi, \chi) > 0$), the Fundamental Theorem of Calculus construction
    `Papers.arxiv_2502_02213.antiderivSmoothOpenBijection` builds the exact Jacobian-matching
    smooth bijection $h_2$ with $(h_2^{-1})'(z) = \varphi(\psi; h_1^{-1}(h_2^{-1}(z)))^{-1}$,
    establishing both directions of Proposition 2 for approximate-mode
    (`Papers.arxiv_2502_02213.isTildeMAncillary1D_selective_iff`) and exact-mode
    (`Papers.arxiv_2502_02213.isExactTildeMAncillary1D_selective_iff`) $\tilde M$-ancillarity.
  - In arbitrary Euclidean dimension $d \in \mathbb{N}$ on $\mathcal{A} = \mathbb{R}^d$, assuming
    $\varphi(\psi; a) > 0$ and $a \mapsto \varphi(\psi; a)$ is $C^\infty$ smooth on $\mathbb{R}^d$
    (with $\varphi(\psi, \chi) > 0$), the coordinate-0 antiderivative diffeomorphism
    `Papers.arxiv_2502_02213.coordZeroSmoothOpenBijection` builds the exact smooth bijection
    with prescribed Jacobian determinant, establishing both directions of Proposition 2 in full
    generality on $\mathbb{R}^d$ (`Papers.arxiv_2502_02213.isTildeMAncillaryRn_selective_iff`).
  - All Section 4 downstream applications are proved in full in
    `Papers/arxiv_2502_02213/Applications.lean`: the two-arm Gaussian winner witness satisfies all
    hypotheses of repaired 1D Proposition 2 (`gaussianWinner1D_selective_ancillarity`), the
    multivariate Gaussian winner model ($m \ge 2$) is proved directly to be both $G$- and
    $\tilde M$-ancillary before and after selection (`gaussianWinner_isGAncillary`,
    `gaussianWinner_isTildeMAncillary`), and the multivariate Gaussian linear contrast $A = P^T Y$
    is proved to be $G$- and $\tilde M$-ancillary before and after selection with a truncated 1D
    Gaussian selective conditional distribution for $T \mid A$
    (`linearContrast_A_isGAncillary_selective`, `linearContrast_A_isTildeMAncillary_nonselective`,
    `linearContrast_A_isTildeMAncillary_selective`,
    `linearContrast_selectiveCond_truncatedGaussian`).
