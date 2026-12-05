# Entropic Regularization in the Deep Linear Network (`arXiv:2512.06137v1`)

## Source & Attribution

- **Title**: *Entropic Regularization in the Deep Linear Network*
- **Author(s)**: Alan Chen, Tejas Kotwal, Govind Menon
- **Copyright**: Copyright © 2025 Alan Chen, Tejas Kotwal, Govind Menon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06137 (`arXiv:2512.06137v1`); arXiv cs.NE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory formalizes the compiled LaTeX source (`chen_kotwal_menon-v2.tex`, lines 1–1898 up to `\end{document}`) of Alan Chen, Tejas Kotwal, and Govind Menon, *Entropic Regularization in the Deep Linear Network* (`arXiv:2512.06137v1`), strictly inside `namespace Papers.arxiv_2512_06137` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All sound definitions, lemmas, theorems, corollaries, and proofs across Sections 1–8 — including the real-analytic extensions and valid infinite-depth (`S_∞`, `g^∞`, `g^∞_σ`) counterparts of Remark 1.4 — are formalized using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with statement-level boundary/domain conditions sharpened and verified in [Formalization Notes](#formalization-notes). Note that Remark 1.4's universal extension claim fails for Theorem 1.10 (see `## Refuted Key Results` below), while Theorem 2.2 and Theorem 1.7 are intrinsically finite-`N` statements (balanced parameter manifolds and `ν = N p` quadrature require finite depth `N`). Figure 1 (`figures/d_2_beta_5.pdf`, `figures/d_3_beta_5.pdf`) displays numerical phase portraits for `(N, p, β) = (10, 2, 5)`; the underlying chamber vector field, equilibrium point, and diagonal invariance illustrated there are proved analytically in `ChamberGradientFlow.lean` and `ExactDiagonalFlow.lean`.

## Refuted Key Results

* **Remark 1.4 (`chen_kotwal_menon-v2.tex:308`, `arXiv:2512.06137v1`) applied to Theorem 1.10 (`chen_kotwal_menon-v2.tex:458–460`)**: Remark 1.4 claims that *"All the theorems in this paper continue to hold with these modifications in the infinite-depth regime."* This universal claim is false for Theorem 1.10: in the infinite-depth metric `g^∞_σ = ∑ σ_i^{-2} dσ_i^2`, the log map flattens `g^∞_σ`, making `S_∞` globally geodesically convex (`∇²_{g^∞_σ} S_∞(σ) ⪰ 0` everywhere on both `(ℝ_{>0}^d, g^∞_σ)` and `(𝒮_d^∘, g^∞_σ)`), with equal-SV eigenvalues `θ_1^{Riem}(S_∞) = 0` and `θ_⊥^{Riem}(S_∞) = d / (6 s^2) > 0` rather than indefiniteness. Refuted under standard Lean axioms by `Papers.arxiv_2512_06137.remark_inf_concavity_gap2_false` in [InfiniteDepthGeometry.lean](Papers/arxiv_2512_06137/InfiniteDepthGeometry.lean); see [Formalization Notes](#formalization-notes) §5.

Downstream results not formalized (depend on refuted Remark 1.4 / Theorem 1.10): None — all sound infinite-depth counterparts (including `thm:analyticity`, `thm:concavity-gap` for all `2 ≤ d`, `lem:SV-submersion`, `lem:GF-pushforward`, `thm:isotropic`, `thm:local-rates`, `cor:matrix-orbit`, `cor:matrix-local-rates`, the constrained dual problem `eq:dual-problem`–`eq:dual-solution`, `lem:riem-hess-entropy`, and `lem:riem-equal-sv`) are formalized in `Analyticity.lean` and `InfiniteDepth*.lean`.

## Module Overview

| Module | Sections / Results | Main Formalized Content |
| :--- | :--- | :--- |
| [Papers/arxiv-2512.06137.lean](Papers/arxiv_2512_06137/) | Root export | Re-exports all 22 modules of `Papers.arxiv_2512_06137` |
| [Basic.lean](Papers/arxiv_2512_06137/Basic.lean) | §1.2, §2.2, §3 | Singular-value chambers `svChamber` / `svChamberOpen`, Vandermonde ratio `phiN`, entropies `dlnEntropyChamber` / `dlnEntropyMatrix` / `dlnEntropyInfChamber`, `SpectralEnergy`, `schattenEnergy`, DLN metric operator `dlnMetricOp` & Lemma 2.1 (`dlnMetricOp_svd_basis`) |
| [Analyticity.lean](Papers/arxiv_2512_06137/Analyticity.lean) | §1.5 (`thm:analyticity`), §1.2 Rem. 1.4, §3 (`lem:grad-SN-sigma`, `eq:gradSinf-sigma`) | Real-analyticity of `S_N` and `S_∞` across repeated singular values, pairwise gradient kernels `rN` / `rInf`, diagonal limits, infinite-depth renormalization limit, and unrestricted gradient `hasFDerivAt_dlnEntropyInfChamber` |
| [EntropyHessian.lean](Papers/arxiv_2512_06137/EntropyHessian.lean) | §4 (`lem:hess-sigma`, `lem:block-sigma`, `lem:signs`) | Coordinate Euclidean Hessian `entropyEuclideanHessian`, smooth extension across coincidences, `2 × 2` block decomposition, signs `pN_neg` / `qN_neg`, and diagonal limits (plus `pInf` / `qInf` kernels) |
| [EuclideanConcavity.lean](Papers/arxiv_2512_06137/EuclideanConcavity.lean) | §1.5 (`thm:concavity-gap`), §4 (`lem:block-def`, `lem:criterion`) | Definiteness of `2 × 2` blocks, embedded block-sum criterion, strict Euclidean concavity of `S_N` on `svChamber d` for `(N, d) ≠ (2, 2)`, rank-1 degeneracy at `(2, 2)` |
| [Submersion.lean](Papers/arxiv_2512_06137/Submersion.lean) | §2.2 (`thm:submersion`) | Parameter space `DLNParamSpace`, open invertible manifold `InvertibleMatricesManifold`, regular-level balanced submanifold `BalancedManifold`, Riemannian submersion `isRiemannianSubmersion_balancedEndToEndMap` |
| [ChamberSubmersion.lean](Papers/arxiv_2512_06137/ChamberSubmersion.lean) | §2.3 (`lem:SV-submersion`) | Riemannian manifolds `PosOrthantManifold`, `SvChamberManifold`, `RegularMatricesManifold`, Kato first-order perturbation & `C^∞` smoothness of singular values, Riemannian submersion `isRiemannianSubmersion_regularSingularValuesMap` |
| [ChamberGradientFlow.lean](Papers/arxiv_2512_06137/ChamberGradientFlow.lean) | §1.2 Rem. 1.4, §2.3–2.4 (`lem:GF-pushforward`, Lemma 2.5) | Boundary continuity of `chamberMetric` on `svChamber d`, non-smoothness of `singularValues` at `1`, infinite-depth metric limits `N g^N → g^∞` & `N g^N_σ → g^∞_σ`, chamber gradient flow & pushforward under `σ` |
| [ExactDiagonalFlow.lean](Papers/arxiv_2512_06137/ExactDiagonalFlow.lean) | §1.4 (`thm:diagonal`), §7 (`lem:lambda-flow`, `lem:d2`, `lem:gd`, `lem:collisions`) | `λ`-coordinate metric flattening, `(s, u)` scale-ratio ODEs, finite collision limits and `u ≡ 1` invariance, scalar ODE & `₂F₁` quadrature on `(0, s_⋆)` (`diagonal_quadrature_of_lt`), integral quadrature on `(0, s_⋆)` and `(s_⋆, ∞)`, stationary-datum counterexamples |
| [EquilibriaAndRates.lean](Papers/arxiv_2512_06137/EquilibriaAndRates.lean) | §1.2 (`thm:isotropic`), §6.2–6.3 (`lem:monotone-summand`, `lem:skew`, `lem:balance-unique`) | Pairwise monotonicity and skewness of `r_N`, sharp scalar balance uniqueness `existsUnique_balance_solution`, Theorem 1.2 characterization `equilibrium_and_minimizer_freeEnergyChamber`, permutation symmetry uniqueness, Lemma 6.3 / Theorem 1.2 counterexamples |
| [LocalRates.lean](Papers/arxiv_2512_06137/LocalRates.lean) | §1.2 (`thm:local-rates`), §6.4 (`lem:HS-sigma-equal`, `lem:HE-sigma-equal`, `rem:explicit-rates`, Lemmas 6.5–6.6, Remarks 6.7–6.8) | Euclidean Hessians `H_S`, `H_E` at `vecDiag d s`, invariant splitting `ℝ^d = span {1} ⊕ {w \| ∑ w_i = 0}`, eigenvalues `ρ_1`, `ρ_⊥`, explicit `(N, d, β)` formulas, and hierarchy `ρ_1 < ρ_⊥ < 0` |
| [RiemannianHessian.lean](Papers/arxiv_2512_06137/RiemannianHessian.lean) | §1.5 (`thm:concavity-gap2`), §5 (`lem:riem-hess-entropy`, `lem:riem-equal-sv`) | Coordinate Riemannian Hessian `chamberRiemannianHessian` for `(ℝ_{>0}^d, g^N_σ)`, opposite-sign eigenvalues `θ_1(S_N) < 0 < θ_⊥(S_N)`, indefiniteness on `PosOrthantManifold` & near-diagonal `SvChamberManifold`, `N = 1` and `d = 1` boundary vanishing |
| [MatrixGradientFlow.lean](Papers/arxiv_2512_06137/MatrixGradientFlow.lean) | §1.2 (`eq:main-grad`, `eq:dln-gf`) | Frobenius gradient calculus, `O_d × O_d` equivariance, DLN matrix gradient flow `matrixFlowRHS`, global `C^∞` smoothness of `dlnEntropyMatrix` and `C¹`/`C²` regularity of `freeEnergyMatrix` & `matrixFlowRHS` across repeated singular values |
| [MatrixEquilibria.lean](Papers/arxiv_2512_06137/MatrixEquilibria.lean) | §1.3 (`cor:matrix-orbit`) | `O_d × O_d`-equivariance, diagonal reduction & converse SVD decoupling `\dot U = \dot V = 0`, equilibrium/minimizer orbit `matrixEquilibriumOrbit`, `(2, 2, 1)` anisotropic counterexample |
| [MatrixLocalRates.lean](Papers/arxiv_2512_06137/MatrixLocalRates.lean) | §1.3 (`cor:matrix-local-rates`) | Frobenius-orthogonal direct-sum splitting `𝕄_d = T_{X_⋆} 𝒪_⋆ ⊕ span {X_⋆} ⊕ {Q S : Sᵀ = S, tr S = 0}`, tangent-space curve identification, dimensions, and linearized eigenspace eigenvalues `0`, `ρ_1`, `ρ_⊥` |
| [DualAndMeanField.lean](Papers/arxiv_2512_06137/DualAndMeanField.lean) | §1.4 (`eq:dual-problem`–`eq:dual-solution`), §8.2–8.3 (`eq:FOC-finite-d`–`eq:diag-limit`) | Constrained dual entropy maximization & `(2, 2, 1)` non-uniqueness, matrix completion affine zero locus & non-spectral coupling, finite-`d` FOC, mean-field log/kernel integral equations & Dirac-mass characterization |
| [InfiniteDepthHessian.lean](Papers/arxiv_2512_06137/InfiniteDepthHessian.lean) | §1.2 Rem. 1.4, §1.5 (`thm:analyticity`, `thm:concavity-gap`), §3–4 (`eq:HessSInf-sigma`) | Real-analyticity of `pInf` / `qInf`, unrestricted second Fréchet derivative of `S_∞`, continuous `entropyInfEuclideanHessian` across coincidences, `2 × 2` block positivity, unconditional strict Euclidean concavity for all `2 ≤ d` |
| [InfiniteDepthEquilibria.lean](Papers/arxiv_2512_06137/InfiniteDepthEquilibria.lean) | §1.2 Rem. 1.4 (`thm:isotropic`, `thm:local-rates`), §6.2–6.4 | Monotonicity/skewness of `rInf`, unique infinite-depth balance `existsUnique_balanceInf_solution`, global minimization `equilibrium_and_minimizer_freeEnergyInfChamber` (`2 ≤ d`), local rates `rhoOneInf < rhoPerpInf < 0` |
| [InfiniteDepthMetric.lean](Papers/arxiv_2512_06137/InfiniteDepthMetric.lean) | §1.2 Rem. 1.4, §2.2 (`lem:spectral`), §1.5 (`thm:analyticity`) | Parametric integral `dlnMetricInfOpCLM`, SVD eigenbasis & inverse `dlnMetricInfInvOp`, global `C^∞` smoothness of `dlnEntropyInfMatrix` on `GL_d(ℝ)`, `matrixFlowInfRHS` regularity |
| [InfiniteDepthSubmersion.lean](Papers/arxiv_2512_06137/InfiniteDepthSubmersion.lean) | §1.2 Rem. 1.4, §2.3–2.4 (`lem:SV-submersion`, `lem:GF-pushforward`) | Limiting `C^∞` Riemannian manifolds `InvertibleMatricesInfManifold`, `RegularMatricesInfManifold`, `PosOrthantInfManifold`, `SvChamberInfManifold`, submersion `isRiemannianSubmersion_regularSingularValuesInfMap`, and gradient-flow pushforward |
| [InfiniteDepthMatrix.lean](Papers/arxiv_2512_06137/InfiniteDepthMatrix.lean) | §1.2 Rem. 1.4, §1.3 (`cor:matrix-orbit`) | `O_d × O_d`-equivariance, diagonal/SVD reduction, converse SVD decoupling `\dot U = \dot V = 0`, unconditional `2 ≤ d` equilibrium & minimizer orbit `equilibrium_and_minimizer_freeEnergyInfMatrix` |
| [InfiniteDepthMatrixRates.lean](Papers/arxiv_2512_06137/InfiniteDepthMatrixRates.lean) | §1.2 Rem. 1.4, §1.3 (`cor:matrix-local-rates`), §1.4 (`eq:dual-problem`–`eq:dual-solution`) | Infinite-depth matrix local-rate splitting `matrix_local_rates_splitting_inf` (`0`, `ρ_1^∞`, `ρ_⊥^∞`) and unconditionally unique dual maximization `dual_maximize_dlnEntropyInfChamber` / `_Matrix` (`2 ≤ d`, `1 ≤ p`) |
| [InfiniteDepthGeometry.lean](Papers/arxiv_2512_06137/InfiniteDepthGeometry.lean) | §1.2 Rem. 1.4, §1.5 (`thm:concavity-gap2`), §5 (`lem:riem-hess-entropy`, `lem:riem-equal-sv`) | Coordinate Riemannian Hessian `chamberInfRiemannianHessian`, rank-1 PSD decomposition proving global geodesic convexity `∇²_{g^∞_σ} S_∞ ⪰ 0`, equal-SV spectrum `0` and `d / (6 s^2)`, and standard-Lean-axioms refutation `remark_inf_concavity_gap2_false` |

## Building

From the repository root:

```bash
lake build
```

## Formalization Notes

This file records minor statement-level discrepancies between the compiled LaTeX source
(`chen_kotwal_menon-v2.tex`, `arXiv:2512.06137v1`) and the
sharp hypotheses verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Each entry cites the exact compiled source location, describes the discrepancy,
and identifies both the Lean counterexample theorem and the sharp formalized statement.

---

### 1. Omitted Convexity, Growth, and Non-Degeneracy Hypotheses in Lemma 6.3 and Theorem 1.2

* **Source location**: Lemma 6.3 (`chen_kotwal_menon-v2.tex:1435–1442` and proof at `:1523–1569`)
  and Theorem 1.2 (`:227–238`), together with Definition 1.1 (Eq. (1.6), `:162–169`).
* **Discrepancy**: Definition 1.1 assumes only that `g : ℝ → ℝ` is nondecreasing and
  `f : (0, ∞) → ℝ` is convex, and Theorem 1.2 / Lemma 6.3 implicitly assume non-degeneracy
  `2 ≤ N` and `2 ≤ d` (when `N = 1` or `d = 1`, `S_N` is constant and the right-hand side
  `β⁻¹ ((d - 1) / (2 σ)) (1 - 1 / N)` of the balance equation vanishes identically, so
  `g'(d f(σ)) f'(σ) = 0` has no positive solution whenever `g' f' > 0`, e.g., Schatten-`p`).
  Moreover, the proof of Lemma 6.3 (`:1533–1558`) uses `g'' ≥ 0`, `g' > 0`, `f'' ≥ 0`, `C¹`
  differentiability, and `lim_{σ → ∞} g'(d f(σ)) f'(σ) = +∞`, none of which follow from
  Definition 1.1 alone. Without convexity of `g` and a positive-derivative witness
  `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`:
  - When `g = id` and `f(σ) = exp (-σ)`, `E` satisfies Definition 1.1 (`g'' ≥ 0`, `f'' > 0`) at
    `(N, d, β) = (2, 2, 1)`, yet `g'(d f(σ)) f'(σ) = -exp (-σ) < 0` for all `σ > 0`, so the
    balance equation has no positive solution and `F_β` has neither a critical point nor a
    minimizer on `svChamber 2`.
  - When `g(s) = 2 arctan s` (strictly increasing, `C^∞`, nonconvex) and `f = id`, `E` satisfies
    Definition 1.1 at `(N, d, β) = (2, 2, 1)`, yet the balance equation reduces to
    `4 σ² - 8 σ + 1 = 0`, which has two distinct positive solutions `(2 ± √3) / 2`, and `F_β`
    has no minimizer on `svChamber 2`.
* **Verified counterexamples**:
  - `Papers.arxiv_2512_06137.not_exists_balance_and_equilibrium_exp_neg` in
    [EquilibriaAndRates.lean](Papers/arxiv_2512_06137/EquilibriaAndRates.lean)
  - `Papers.arxiv_2512_06137.exists_multiple_balance_solutions_nonconvex_g` in
    [EquilibriaAndRates.lean](Papers/arxiv_2512_06137/EquilibriaAndRates.lean)
* **Sharp formalized theorems**:
  - `Papers.arxiv_2512_06137.existsUnique_balance_solution` and
    `Papers.arxiv_2512_06137.equilibrium_and_minimizer_freeEnergyChamber` (with `2 ≤ N`, `2 ≤ d`,
    `ConvexOn ℝ Set.univ E.g`, `Differentiable ℝ E.g`, `Continuous (deriv E.g)`,
    `DifferentiableOn ℝ E.f (Set.Ioi 0)`, `ContinuousOn (deriv E.f) (Set.Ioi 0)`, and
    `∃ σ₁ > 0, 0 < deriv E.g (d * E.f σ₁) * deriv E.f σ₁`).

---

### 2. Non-Uniqueness at `(N, d, p) = (2, 2, 1)` in Theorem 1.2, Corollary 1.5, and the Dual Problem

* **Source location**: Theorem 1.2 (`chen_kotwal_menon-v2.tex:227–238`),
  Corollary 1.5 (`:326–328`), and the dual constrained maximization statement (`:429–433`).
* **Discrepancy**: Theorem 1.2, Corollary 1.5, and the dual characterization (`:429–433`) assert
  uniqueness of the equilibrium / minimizer / constrained maximizer among isotropic points or the
  isotropic `O_d` orbit for `2 ≤ N`, `2 ≤ d` without excluding the degenerate finite-depth case
  `(N, d) = (2, 2)` when `f` is not strictly convex (in particular, the Schatten-`1` energy
  `E_1(σ) = σ₁ + σ₂`). When `(N, d) = (2, 2)`, `S_2(σ) = c_2 + (1 / 2) log (σ₁ + σ₂)` depends
  only on `σ₁ + σ₂` (as noted in Theorem 1.9), so for
  `E_1(σ) = σ₁ + σ₂` both `E_1` and `F_β` are constant along positive lines `σ₁ + σ₂ = const`.
  Consequently:
  - In the chamber, `σ_anis = (3 / (8 β), 1 / (8 β)) ∈ svChamberOpen 2` has distinct singular
    values, satisfies the first-order equilibrium condition `chamberFlowRHS = 0`, and globally
    minimizes `F_β` on `svChamber 2`.
  - In matrix space, `X_anis = diag(3 / (8 β), 1 / (8 β))` is invertible, satisfies
    `matrixFlowRHS = 0`, globally minimizes `F_β` on `invertibleMatricesOpen 2`, and lies outside
    `matrixEquilibriumOrbit 2 (schattenEquilibriumSigma 2 2 1 β)`.
  - In the dual problem (`E_1(X) = 1`), `X_anis = diag(3 / 4, 1 / 4)` maximizes `S_2(X)` subject
    to `E_1(X) = 1` outside `matrixEquilibriumOrbit 2 (dualEquilibriumSigma 2 1)`.
* **Verified counterexamples**:
  - `Papers.arxiv_2512_06137.anisotropic_equilibrium_and_minimizer_schatten_one_two_two` in
    [EquilibriaAndRates.lean](Papers/arxiv_2512_06137/EquilibriaAndRates.lean)
  - `Papers.arxiv_2512_06137.anisotropic_equilibrium_and_minimizer_matrix_schatten_one_two_two` in
    [MatrixEquilibria.lean](Papers/arxiv_2512_06137/MatrixEquilibria.lean)
  - `Papers.arxiv_2512_06137.dual_nonunique_schatten_one_two_two` in
    [DualAndMeanField.lean](Papers/arxiv_2512_06137/DualAndMeanField.lean)
* **Sharp formalized theorems**:
  - `Papers.arxiv_2512_06137.equilibrium_and_minimizer_freeEnergyChamber`,
    `Papers.arxiv_2512_06137.equilibrium_and_minimizer_freeEnergyMatrix`,
    `Papers.arxiv_2512_06137.dual_maximize_dlnEntropyChamber`, and
    `Papers.arxiv_2512_06137.dual_maximize_dlnEntropyMatrix`, which establish universal isotropic
    existence/minimization for all `2 ≤ N`, `2 ≤ d` (`1 ≤ p`) and uniqueness under the sharp
    condition `(N, d) ≠ (2, 2) ∨ (StrictConvexOn ℝ (Set.Ioi 0) E.f ∧ ∀ x, 0 < deriv E.g x)`
    (respectively `(N, d) ≠ (2, 2) ∨ 1 < p` in the Schatten-`p` dual problem).

---

### 3. Domain and Stationary-Datum Condition in Theorem 1.7 (Exact Diagonal Quadrature)

* **Source location**: Theorem 1.7 (`chen_kotwal_menon-v2.tex:395–405`, and proof at `:1812–1826`).
* **Discrepancy**: Theorem 1.7 states that *every* solution `s(t)` of
  `s' = -s^{ν - 1} + s_⋆^ν / s` with `s(t₀) = s₀ > 0` satisfies the closed-form quadrature
  `t - t₀ = 𝒯(s(t)) - 𝒯(s₀)` in the hypergeometric quadrature formula (`:389–392`). Two
  obstructions arise as stated:
  1. At the stationary equilibrium datum `s₀ = s_⋆ > 0`, the constant trajectory `s(t) ≡ s_⋆`
     globally solves the scalar ODE (and `σ(t) = vecDiag d (s_⋆^N)` globally solves the
     Schatten-`p` chamber gradient flow), whereas `T(s(t)) - T(s₀) = 0 ≠ t` for any `t ≠ 0` and
     every function `T : ℝ → ℝ`.
  2. Separation of variables divides by `s_⋆^ν - s^ν`, requiring `s(t) ≠ s_⋆`, and the Gauss
     hypergeometric series `₂F₁(1, 2/ν; 1 + 2/ν; (s / s_⋆)^ν)` in the quadrature formula converges on
     `|z| < 1`, i.e., `0 < s < s_⋆`.
* **Verified counterexamples**:
  - `Papers.arxiv_2512_06137.not_exists_quadrature_at_equilibrium` in
    [ExactDiagonalFlow.lean](Papers/arxiv_2512_06137/ExactDiagonalFlow.lean)
  - `Papers.arxiv_2512_06137.not_exists_quadrature_at_schatten_equilibrium` in
    [ExactDiagonalFlow.lean](Papers/arxiv_2512_06137/ExactDiagonalFlow.lean)
* **Sharp formalized theorems**:
  - `Papers.arxiv_2512_06137.diagonal_quadrature_of_lt` (exact `₂F₁` quadrature on `(0, s_⋆)`),
  - `Papers.arxiv_2512_06137.diagonal_integral_quadrature_of_ne`,
    `Papers.arxiv_2512_06137.diagonal_integral_quadrature_of_lt`, and
    `Papers.arxiv_2512_06137.diagonal_integral_quadrature_of_gt` (separation-of-variables integral
    quadrature `t - t₀ = ∫_{s(t₀)}^{s(t)} u / (s_⋆^ν - u^ν) du` on both `(0, s_⋆)` and
    `(s_⋆, ∞)`).

---

### 4. Dimension/Depth Conditions (`2 ≤ N`, `2 ≤ d`) and Smooth Locus in Lemma 5.2 and Theorem 1.10

* **Source location**: Theorem 1.10 (`chen_kotwal_menon-v2.tex:458–460`), Section 1 (`:218–222`),
  and Lemma 5.2 (`:1328–1351`).
* **Discrepancy**:
  1. Lemma 5.2 and Theorem 1.10 assert `θ_1(S_N) < 0 < θ_⊥(S_N)` and indefiniteness of
     `∇²_{g^N_σ} S_N` at equal singular values for positive integers `N, d` (`:122`). However, at
     `N = 1`, `S_1 ≡ 0`, and at `d = 1`, `S_N` is constant, so `∇²_{g^N_σ} S_N ≡ 0` in both cases
     (`θ_1(S_1) = 0`, and `span {1}⊥ = {0}` when `d = 1`). Indefiniteness holds strictly for
     `2 ≤ N` and `2 ≤ d`.
  2. As noted at `:218–222`, the smooth manifold `(𝒮_d^∘, g^N_σ)` excludes coinciding singular
     values; thus equal singular-value points `vecDiag d s` lie on the boundary of `svChamber d`
     rather than in `SvChamberManifold`.
* **Verified boundary and sharp statements**:
  - Boundary vanishing (`N = 1` and `d = 1`):
    `Papers.arxiv_2512_06137.entropyRiemannianHessian_one`,
    `Papers.arxiv_2512_06137.hessian_dlnEntropy_posOrthant_one`, and
    `Papers.arxiv_2512_06137.entropyRiemannianHessian_dim_one` in
    [RiemannianHessian.lean](Papers/arxiv_2512_06137/RiemannianHessian.lean).
  - Exact isotropic orthant indefiniteness and interior chamber indefiniteness arbitrarily close to
    `vecDiag d s` for `2 ≤ N`, `2 ≤ d`:
    `Papers.arxiv_2512_06137.hessian_dlnEntropy_indefinite_posOrthant` and
    `Papers.arxiv_2512_06137.hessian_dlnEntropy_indefinite_svChamber_near_diag` in
    [RiemannianHessian.lean](Papers/arxiv_2512_06137/RiemannianHessian.lean).

---

### 5. Refuted Universal Infinite-Depth Extension in Remark 1.4 (Theorem 1.10)

* **Source location**: Remark 1.4 (`chen_kotwal_menon-v2.tex:296–309`, specifically `:308`,
  `arXiv:2512.06137v1`) and Theorem 1.10 (`:458–460`).
* **Discrepancy**: Remark 1.4 asserts at `:308`: *"All the theorems in this paper continue to hold
  with these modifications in the infinite-depth regime."* This universal statement is **false**
  for **Theorem 1.10** (i.e. `S_∞` on `(𝒮_d^∘, g^∞_σ)` and
  `(ℝ_{>0}^d, g^∞_σ)` is globally geodesically **convex**, not non-concave/indefinite):
  - In the limiting metric `g^∞_σ = ∑_{i=1}^d σ_i^{-2} dσ_i^2`, the log change of variables
    `x_i = log σ_i` flattens `g^∞_σ` (`Γ^i_{ii}(∞) = -σ_i⁻¹`), adding `+σ_i⁻¹ ∂_{σ_i} S_∞` to
    the Euclidean Hessian.
  - Because `q_∞(a, b) + a⁻¹ r_∞(a, b) = -(b / a) p_∞(a, b)` for all `a, b > 0` with
    `p_∞(a, b) < 0`, the coordinate Riemannian Hessian decomposes exactly into rank-1 positive
    semidefinite `2 × 2` blocks with quadratic form
    `v ⬝ᵥ (∇²_{g^∞_σ} S_∞(σ) *ᵥ v) = ∑_{i < j} (-σ_i σ_j p_∞(σ_i, σ_j)) (v_i / σ_i - v_j / σ_j)^2 ≥ 0`
    everywhere on `(0, ∞)^d`. Thus `TauCeti.Manifold.hessian` of `S_∞` is everywhere non-negative
    on both `PosOrthantInfManifold d` and `SvChamberInfManifold d` (and strictly positive along any
    non-radial perturbation for `2 ≤ d`).
  - At equal singular values `vecDiag d s` (`s > 0`), the eigenvalues are `θ_1^{Riem}(S_∞) = 0`
    and `θ_⊥^{Riem}(S_∞) = d / (6 s^2) > 0`, matching `lim_{N → ∞} θ_1(S_N) = 0` and
    `lim_{N → ∞} θ_⊥(S_N) = d / (6 s^2)`.
  - Additionally, in the infinite-depth limit the finite-depth `(N, d) = (2, 2)` exception in
    Theorem 1.9 (`thm:concavity-gap`), Theorem 1.2 (`thm:isotropic`), Corollary 1.5
    (`cor:matrix-orbit`), and the dual problem disappears (holding strictly for *all* `2 ≤ d`),
    while Theorem 2.2 (`thm:submersion`) and Theorem 1.7 (`thm:diagonal`) apply specifically to
    finite depth `N` (balanced parametrizations and `ν = N p` hypergeometric quadrature).
* **Verified refutation theorem (standard Lean axioms)**:
  - `Papers.arxiv_2512_06137.remark_inf_concavity_gap2_false` in
    [InfiniteDepthGeometry.lean](Papers/arxiv_2512_06137/InfiniteDepthGeometry.lean) (together with
    `posSemidef_entropyInfRiemannianHessian`, `hessian_dlnEntropyInf_posOrthant_nonneg`,
    `hessian_dlnEntropyInf_svChamber_nonneg`, `riemThetaOneEntropyInf_eq_zero`, and
    `riemThetaPerpEntropyInf_pos`), proving simultaneously that `∇²_{g^∞_σ} S_∞` has zero negative
    directions anywhere on `PosOrthantInfManifold d` or `SvChamberInfManifold d` (`∀ d p v`) and
    strictly positive non-radial directions on both manifolds.
  - All valid infinite-depth counterparts (`thm:analyticity`, `thm:concavity-gap` for all `2 ≤ d`,
    `lem:SV-submersion`, `lem:GF-pushforward`, `thm:isotropic`, `thm:local-rates`,
    `cor:matrix-orbit`, `cor:matrix-local-rates`, `eq:dual-problem`–`eq:dual-solution`,
    `lem:riem-hess-entropy`, `lem:riem-equal-sv`) are formalized in `Analyticity.lean` and
    `InfiniteDepth*.lean`.
