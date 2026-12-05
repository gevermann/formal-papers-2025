# `arxiv-2508.07420`: Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate diffusion equations

## Formalization Notes

All citations below refer to compiled text in `main.tex` (`arXiv:2508.07420v1`, staged as `v1`). Each entry records a statement-level refinement required for universal validity in Lean 4, together with a compiling counterexample on admissible data and the sharp amended theorem under standard Lean axioms.

### 1. Remark 2.1 (`rem:Aprop`, `main.tex:436-440`): Local Convexity of $B$ Near $0^+$

- **Source statement**: From `(A.1a)` and `(A.1b)` alone, Remark 2.1 states that $B'(s) = \Phi'(b(s)) b'(s)$ implies that either $B'(0) > 0$ (when $\Phi'(0^+) > 0$) or $B$ is convex in a right neighborhood of $0$.
- **Note**: Convexity of $\Phi$ near $0^+$ and monotonicity of $b$ do not preserve convexity of the composition $B = \Phi \circ b$ without local convexity of $b$ near $0^+$ (for instance, when $b$ itself is strictly concave on $(0, u^*)$).
- **Lean counterexample**: `Papers.arxiv_2508_07420.rem_2_1_nonconvex_b_counterexample` in [`DecompositionExamples.lean`](Papers/arxiv_2508_07420/DecompositionExamples.lean) constructs concrete $(\omega, \Phi, b, B)$ satisfying `IsDiffusionPhi ⊤ Φ` (with $\Phi'(0^+) = 0$ and convexity near $0$) and `IsSplittingPair ⊤ Φ b B` for which $B'(0) = 0$ and $B$ fails `ConvexOn ℝ (Ico 0 δ) B` for every $\delta > 0$.
- **Formalized statement**: `Papers.arxiv_2508_07420.pos_deriv_B_zero_or_convexOn_B_near_zero` assumes `IsSplittingPair` together with local convexity of $b$ near $0^+$, and `pos_deriv_B_zero_or_convexOn_B_near_zero_of_canonical` (used in `IsCanonicalSplitting`) derives the dichotomy automatically because canonical splittings satisfy $b(s) = s$ on $[0, u^*]$.

### 2. Lemma 2.4 (`lemma:decomspoition`, `main.tex:469-484`): Global Lipschitz Continuity of $B'$ and $b'$

- **Source statement**: Under `(A.1a)`, `(A.1b)`, and `(B.1)`, Lemma 2.4 states that the explicit splitting pair `(decompSmallB, decompCapB)` of `(2.5a)`–`(2.5b)` has globally Lipschitz continuous derivatives $b'$ and $B'$.
- **Note**: On $(0, u^*)$, $B$ agrees with $\Phi$, so global Lipschitz continuity of $B'$ requires $\Phi'$ to be Lipschitz up to $0^+$ (while `(B.1)` only asks for local Lipschitz continuity of $\Phi'$ on the open interval $(0, \omega)$). Similarly, global Lipschitz continuity of $b'$ requires the inverse-slope bound $|1/\Phi'(u) - 1/\Phi'(v)| \le K_2 |\Phi(u) - \Phi(v)|$ on $(u^*, \omega)$ and $\Phi'(u) \to +\infty$ as $u \nearrow \omega$ when $\Phi$ is bounded above at $\omega = 1$.
- **Lean counterexample**: `Papers.arxiv_2508_07420.isDiffusionPhi_pmeThreeHalvesPhi`, `hasExtraRegularity_pmeThreeHalvesPhi`, `exists_splittingPair_pmeThreeHalvesPhi`, and `not_lipschitzWith_deriv_of_eq_pmeThreeHalvesPhi` in [`DecompositionExamples.lean`](Papers/arxiv_2508_07420/DecompositionExamples.lean) and [`Decomposition.lean`](Papers/arxiv_2508_07420/Decomposition.lean) show that $\Phi(u) = [u]_+^{3/2}$ satisfies `(A.1a)`, `(A.1b)`, and `(B.1)` at $u^* = 4/9$, yet `deriv B` fails global Lipschitz continuity (because $B'(s) = \frac{3}{2}\sqrt{s}$ on $(0, 4/9)$).
- **Formalized statement**: `IsRegularDiffusionPhi` and `IsRegularDiffusionPhi.lipschitzWith_deriv_decompCapB` / `lipschitzWith_deriv_decompSmallB` in [`Decomposition.lean`](Papers/arxiv_2508_07420/Decomposition.lean) isolate the sharp hypotheses under which `deriv (decompCapB Φ uStar)` and `deriv (decompSmallB ω Φ uStar)` are globally Lipschitz.

### 3. Proposition 2.5 (`prop:well-posedness`, `main.tex:516-517, 2339-2361`): Linear Coercivity of $B$ for General $f \in H^{-1}(\Omega)$

- **Source statement**: Proposition 2.5 states that for $\tau \in (0, L_F^{-1})$, the time-discrete weak formulation (`prob:time-disc`) admits a unique solution $(s_n, u_n, w_n) \in \mathcal{Z}$ under `(A.1a)`, `(A.1b)`, `(A.2)`, `(A.3)` alone (extended by `b, B` onto $\mathbb{R}$).
- **Note**: For negative arguments $s < 0$, `(A.1b)` ensures $B'(s) \in [0, 1]$ and strict monotonicity of $B$, which does not preclude $B$ from remaining bounded below on $(-\infty, 0]$ (e.g., $B(s) \to -1/2$ as $s \to -\infty$). In that situation, weak solutions in $H^1_0(\Omega)$ with concentrated negative distributional sources $f \in H^{-1}(\Omega)$ cannot solve $B(s_n) = w_n$ because $w_n$ drops below $-1/2$.
- **Lean counterexample**: `Papers.arxiv_2508_07420.not_exists_isTimeDiscreteWeakSolution_counterexample` in [`WellPosedness.lean`](Papers/arxiv_2508_07420/WellPosedness.lean) exhibits $\Omega = (-1, 1)$, $(\omega, \Phi, b, B) = (\infty, \mathrm{id}, \mathrm{id}, \mathrm{counterexampleB})$ satisfying `IsDiffusionPhi`, `IsSplittingPair`, `IsAdvectionFlux` ($\bm{F} = 0$, $L_F = 1$), `IsValidInitialData`, $\tau = 1/2$, and $f = -10\delta_0 \in H^{-1}(-1, 1)$ for which no solution exists in $\mathcal{Z}$.
- **Formalized statement**: `Papers.arxiv_2508_07420.existsUnique_timeDiscreteWeakSolution` proves existence and uniqueness under the added hypothesis `IsLinearlyCoercive B` (which holds automatically for the canonical splitting `decompCapB` via `isLinearlyCoercive_decompCapB`).

### 4. Proposition 3.7 (`M_ineq_LB`, `main.tex:1000-1008`): Clipping Cap $1 + \epsilon$ in the M-Scheme Lower Bound

- **Source statement**: Proposition 3.7 states the pointwise lower bound $(M - M_0)\tau \le L_{\rho, n}^i - \rho[s_n^{i-1}, s_n]$ for $\rho \in \{b, B\}$ under the M-scheme parameter conditions of Theorem 3.3.
- **Note**: The M-scheme weight is defined with the upper cap $1 + \epsilon$: $L_{\rho, n}^i = \min(\max(\rho'(s_n^{i-1}) + M\tau, 2M\tau), 1 + \epsilon)$. Wherever the cap $1 + \epsilon$ is active (for instance at $s_n^{i-1} = s_n = 0$ with $b'(0) = 1$ and $\epsilon < (M - M_0 - L_F)\tau$), $L_{b, n}^i - b[s_n^{i-1}, s_n] = (1 + \epsilon) - 1 = \epsilon < (M - M_0)\tau$.
- **Lean counterexample**: `Papers.arxiv_2508_07420.prop_3_7_unclipped_counterexample` in [`MSchemeConvergence.lean`](Papers/arxiv_2508_07420/MSchemeConvergence.lean) exhibits admissible canonical data satisfying every hypothesis of Theorem 3.3 where $(M - M_0)\tau \le L_{b, n}^0 - b[s_n^0, s_n]$ fails almost everywhere.
- **Formalized statement**: `Papers.arxiv_2508_07420.mSchemeWeight_sub_diffQuot_mem_Icc` establishes the sharp global a.e. interval $[\min(\epsilon, (M - M_0)\tau), 2M\tau]$ (and `mSchemeWeight_sub_diffQuot_unclipped_ae` recovers $[(M - M_0)\tau, 2M\tau]$ on the unclipped locus $L_{\rho, n}^i < 1 + \epsilon$).

### 5. Lemma 3.8 (`3.7`, `main.tex:1038-1114`): Upper Cap and Canonical Splitting Structure in $(G_1^i, G_2^i, G_3^i)$

- **Source statement**: Lemma 3.8 states $G_3^i \le 2M\tau \le G_1^i$ and $G_2^i \ge 2\epsilon M\tau$ under the assumptions of Theorem 3.3.
- **Discrepancies**:
  1. **Upper clipping regime ($1 + \epsilon < 2M\tau$)**: When $\tau$ satisfies $\tau < \min(1/(M + M_0), L_F^{-1})$ and $\epsilon < (M - M_0 - L_F)\tau$, it is possible to have $1 + \epsilon < 2M\tau$ (e.g., $M = 12, \tau = 1/15, \epsilon = 1/10$). In this regime the M-scheme reduces identically to the L-scheme with weight $1 + \epsilon$, so the separating threshold between $G_3^i$ and $G_1^i$ is $1 + \epsilon$ rather than $2M\tau$.
  2. **Canonical splitting structure (`IsCanonicalSplitting`)**: The case analysis in the proof of Lemma 3.8 (`main.tex:1049-1114`) relies on $b' \equiv 1$ below $u^*$ and $B' \equiv 1$ above $u^*$ (which holds for the explicit `(2.5a)`–`(2.5b)` splitting). Under general `(A.1b)` splitting pairs where $b'(0) < 1$ and $B'(0) < 1$ simultaneously (e.g., $b = B$ with $b' \equiv 0.96$ near $0$), $G_3^i \le \min(2M\tau, 1 + \epsilon)$ can fail even when $2M\tau < 1 + \epsilon$.
- **Lean counterexamples**: `Papers.arxiv_2508_07420.lemma_3_8_clipping_counterexample` (failing $2M\tau \le G_1^0$ when $1 + \epsilon < 2M\tau$) and `Papers.arxiv_2508_07420.lemma_3_8_noncanonical_counterexample` (failing $G_3^0 \le \min(2M\tau, 1 + \epsilon)$ when `IsCanonicalSplitting` is dropped) in [`MSchemeConvergence.lean`](Papers/arxiv_2508_07420/MSchemeConvergence.lean).
- **Amended theorems**: `Papers.arxiv_2508_07420.mScheme_coeffG_bounds` proves $G_3^i \le \min(2M\tau, 1 + \epsilon) \le G_1^i$, $2\epsilon M\tau \le G_2^i$, and $2\ell \le G_1^i$ under `IsCanonicalSplitting uStar b B`, and `mScheme_convergence` / `mScheme_convergence_decomp` prove all convergence and contraction conclusions of Theorem 3.3 and Remark 3.4.

## Source & Attribution

- **Title**: *Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate diffusion equations*
- **Author(s)**: Ayesha Javed, Koondanibha Mitra, Iuliu Sorin Pop
- **Copyright**: Copyright © 2025 Ayesha Javed, Koondanibha Mitra, Iuliu Sorin Pop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07420 (`arXiv:2508.07420v1`, submitted `2025-08-10`, staged version `arXiv:2508.07420v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, counterexamples, and amended statements live in `namespace Papers.arxiv_2508_07420` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `TauCeti` Sobolev, Poincaré, Rellich–Kondrachov, and Lax–Milgram infrastructure.

- **Formalized**: All theoretical content of Sections 2–4 and Appendix A (weak formulations Problems 1–3, Remark 2.1, explicit double-splitting `(2.5a)`–`(2.5b)` construction and Lemma 2.4, Propositions 2.5 and 2.6, Lemma 3.6, Theorems 3.1 and 3.3, Remarks 3.2 and 3.4, Proposition 3.7 and Lemma 3.8, Definition 4.1, Lemma 4.2, Lemma 4.3, Theorem 4.4, and Algorithm 1), together with the analytical constitutive nonlinearities and initial-data models of Section 5 (Barenblatt profile, quadratic PME, saturating doubly-degenerate toy model, singular biofilm nonlinearity, and van Genuchten saturation/permeability curves).
- **Out of formal scope**: The two-point flux approximation finite-volume discretization, MATLAB benchmarks, and numerical plots reported in Section 5.
- **Statement discrepancies**: Five statement-level discrepancies found in `arXiv:2508.07420v1` (Remark 2.1, Lemma 2.4, Proposition 2.5, Proposition 3.7, and Lemma 3.8) are accompanied by compiling Lean counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Map

| Source section(s) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2508_07420.lean`](Papers/arxiv_2508_07420/) | Re-exports all 10 submodules |
| §2.1 | [`Spaces.lean`](Papers/arxiv_2508_07420/Spaces.lean) | $L^2(\Omega)$, $L^1(\Omega)$, $H^1_0(\Omega)$, $H^{-1}(\Omega)$, $\mathcal{V}$, $\mathcal{Z}$, Poincaré inequality, Young's inequality, difference quotients |
| §§2.2–2.4 | [`Defs.lean`](Papers/arxiv_2508_07420/Defs.lean) | Assumptions `(A.1a)`–`(A.3)` & `(B.1)`, Nemytskii/weight operators, Problems 1–2, Newton/L/M weights, Remark 2.7 reductions |
| §§2.2, 5.1–5.2 | [`DecompositionExamples.lean`](Papers/arxiv_2508_07420/DecompositionExamples.lean) | Remark 2.1 dichotomy & counterexample, `IsCanonicalSplitting`, $C^2$ convexity criterion, `pmeThreeHalvesPhi`, `pmeQuadPhi`, `toyPhi` |
| §§2.2.1, 5.1–5.2 | [`Decomposition.lean`](Papers/arxiv_2508_07420/Decomposition.lean) | Explicit `(2.5a)`–`(2.5b)` splitting `(decompSmallB, decompCapB)`, `IsRegularDiffusionPhi` (amended Lemma 2.4), integral forms, model bridges |
| Appendix A | [`FrozenAdvection.lean`](Papers/arxiv_2508_07420/FrozenAdvection.lean) | Weighted Lax–Milgram, $L^2(\Omega)$ homeomorphism for linearly coercive $B$, frozen-advection existence, uniqueness & contraction |
| §2.3 & Appendix A | [`WellPosedness.lean`](Papers/arxiv_2508_07420/WellPosedness.lean) | Proposition 2.6 well-posedness & consistency, amended Proposition 2.5 (`IsLinearlyCoercive B`), positivity, 1D $f = -10\delta_0$ counterexample |
| §§3.1–3.2 | [`ConvergenceCriteria.lean`](Papers/arxiv_2508_07420/ConvergenceCriteria.lean) | Error identities, main energy inequality, Lemma 3.6 criterion, L-scheme global & single-degenerate Theorem 3.1, Remark 3.2 contraction |
| §3.3 | [`MSchemeConvergence.lean`](Papers/arxiv_2508_07420/MSchemeConvergence.lean) | Proposition 3.7 & Lemma 3.8 clipped/unclipped/noncanonical counterexamples & sharp bounds, Theorem 3.3 (all 3 regimes + `mScheme_convergence_decomp`), Remark 3.4 rates |
| §4 | [`AdaptiveError.lean`](Papers/arxiv_2508_07420/AdaptiveError.lean) | Residual operator $\mathcal{R}_n^i$, bilinear form $\mathcal{B}_n^i$, norms $\|\cdot\|_{\pm 1, i}$, Problem 3, Lemma 4.2, Lemma 4.3, Theorem 4.4, Algorithm 1 (`mAdaptiveStep`) |
| §5 | [`ApplicationModels.lean`](Papers/arxiv_2508_07420/ApplicationModels.lean) | Barenblatt profile (`IsValidInitialData`), singular biofilm model (`IsDiffusionPhi 1`, unique $u^*$, `HasExtraRegularity`), van Genuchten curves |

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`) via `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms` under standard Lean axioms.
