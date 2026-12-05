# Nonlinear Preconditioning of Newton's Method via Anderson-Accelerated Picard (`arXiv:2501.08855`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all theoretical definitions, algorithms, lemmas, and convergence theorems in Sections 2 and 3 of Muhammad Mohebujjaman, Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855v2`, source file `AAPicardNewton_7_30_25.tex`, updated 2025-08-01).

## Formalization Notes

The notes below record minor notation and formula discrepancies observed while formalizing Muhammad Mohebujjaman, Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855v2`, compiled source `AAPicardNewton_7_30_25.tex`, updated 2025-08-01).

### 1. Denominator in the General-Depth Anderson Gain Eq. (3.34) (`eqn:thetam`, Section 3.3)

- **Source location**: `AAPicardNewton_7_30_25.tex`, Section 3.3, Eq. (3.34) (`eqn:thetam`, line 1206).
- **Note**: Eq. (3.34) (`eqn:thetam`) defines the general-depth Anderson gain as
  $$\theta_{k+1,m} = \|\nabla w_{k+1,m}^\alpha\| / \|\nabla (\tilde{u}_{k+1} - \hat{u}_k)\|,$$
  with $\hat{u}_k$ in the denominator, and immediately asserts $\theta_{k+1,m} < 1$ when $\alpha_{k+1}^{m_k} \ne 0$ (and $\theta_{k,m} < \theta_{k,l} \le 1$ in Remark 3.18, line 1241). By contrast, the depth-one gain Eq. (3.5) (`eqn:theta1`, line 456) and depth-two gain Eq. (3.26) (`eqn:theta2`, line 903) both divide by $\|\nabla(\tilde{u}_{k+1} - u_k)\|$:
  $$\theta_{k+1,m} = \frac{\|\nabla w_{k+1,m}^\alpha\|}{\|\nabla(\tilde{u}_{k+1} - u_k)\|}.$$
  Because $w_{k+1,m}^\alpha$ minimizes over affine combinations of $\tilde{u}_{k+1} - u_k$ and past residuals $\tilde{u}_{k+1-j} - u_{k-j}$ ($1 \le j \le m_k$), setting $\alpha_{k+1}^j = 0$ gives $\|w_{k+1,m}^\alpha\|_A \le \|\tilde{u}_{k+1} - u_k\|_A$, rather than $\le \|\tilde{u}_{k+1} - \hat{u}_k\|_A$. Whenever $0 < \|\nabla(\tilde{u}_{k+1} - \hat{u}_k)\| < \|\nabla w_{k+1,m}^\alpha\|$, the literal ratio in Eq. (3.34) (`eqn:thetam`) exceeds $1$.
- **Formalization resolution & counterexample**:
  - In [`GeneralDepth.lean`](Papers/arxiv_2501_08855/GeneralDepth.lean), `Papers.arxiv_2501_08855.aapnmGain` uses the mathematically consistent denominator `formNorm A (uTilde (k + 1) - u k)` (matching Eq. (3.5) and Eq. (3.26)), under which $0 \le \theta_{k+1,m} \le 1$, $\theta_{k+1,m} \le \theta_{k+1,l}$ for $l \le m$, and Theorem 3.17 (`thm:aapnm`, Eq. (3.36)) hold, while `aapnmGainPaperExpr` preserves the literal source ratio for counterexample verification.
  - In [`DepthTwo.lean`](Papers/arxiv_2501_08855/DepthTwo.lean), `Papers.arxiv_2501_08855.errata_thetam_denominator_exceeds_one` constructs a concrete planar `Fin 2 → ℝ` system satisfying all standing hypotheses (`IsInnerProductForm A`, skew-symmetric bounded trilinear form $b^*$, $0 < \sigma < 1$, and global Step-2 optimality of $\alpha$) for which the literal source ratio `aapnmGainPaperExpr A u uTilde uHat α m 2` equals $2 > 1$, whereas `aapnmGain A u uTilde α m 2` equals $1 \le 1$.

### 2. Intermediate Proof Index in Eq. (3.23) (`eqn:betak02`, Section 3.1)

- **Source location**: `AAPicardNewton_7_30_25.tex`, Section 3.1, proof of Theorem 3.9 (`thm:aapn11`), Eq. (3.23) (`eqn:betak02`, line 711).
- **Note**: When forming $(1 - \alpha_k)\times(3.22)_{j=k} + \alpha_k\times(3.22)_{j=k-1}$, the third term on line 711 is written as $-\alpha_k b^*(u_k - u_{k-1}, \tilde{u}_{k-1} - u_{k-2}, v)$ instead of $-\alpha_k b^*(u_{k-1} - u_{k-2}, \tilde{u}_{k-1} - u_{k-2}, v)$ (the corresponding identity Eq. (3.33) (`eqn:thm2eq1`) in Section 3.2, line 988, uses the exact difference $u_{k-1} - u_{k-2}$). Both expressions have the same quadratic order in the convergence estimate, so the theorem statement Eq. (3.20) (`eqn:conv1`) is unaffected.
- **Formalization resolution**: In [`DepthOneConvergence.lean`](Papers/arxiv_2501_08855/DepthOneConvergence.lean), `Papers.arxiv_2501_08855.aapn1ResidualComb_diff_eq` proves the exact identity with $u_{k-1} - u_{k-2}$.

### 3. Non-Vanishing Weight Hypothesis $\alpha_k^m \ne 0$ in Convergence Theorems (Section 3)

- **Source location**: `AAPicardNewton_7_30_25.tex`, Theorem 3.9 (`thm:aapn11`, line 672), Theorem 3.14 (`thm:aapn21`, line 952), and Theorem 3.17 (`thm:aapnm`, line 1217).
- **Formalization note**: Each of these theorems lists $\alpha_k^m \ne 0$ among its hypotheses, whereas the quadratic error recurrences Eqs. (3.20), (3.30), and (3.36) (`eqn:conv1`, `eqn:conv2`, and `eqn:convm`) remain valid for arbitrary weights (including $\alpha_k^m = 0$, where the algorithm reduces to lower-depth AAPicard–Newton or Picard–Newton). The hypothesis $\alpha_k^m \ne 0$ is used in the accompanying remarks to obtain strict gain improvement $\theta_{k,m} < \theta_{k,l} \le 1$. Our formalized convergence theorems omit the unnecessary $\alpha_k^m \ne 0$ assumption, and separate theorems (`aapn1_strict_gain_of_alpha_ne_zero`, `aapnmGain_lt_of_ne`, `aapn2Gain_lt_depthOne_of_ne`) establish the strict gain reduction.

## Source & Attribution

- **Title**: *A simple-to-implement nonlinear preconditioning of Newton's method for solving the steady Navier-Stokes equations*
- **Author(s)**: Muhammad Mohebujjaman, Mengying Xiao, Cheng Zhang
- **Copyright**: Copyright © 2025 Muhammad Mohebujjaman, Mengying Xiao, Cheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08855 (`arXiv:2501.08855v2`, `AAPicardNewton_7_30_25.tex`, 2025-08-01); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Formalized theoretical scope (Sections 2–3)**: Every analytical definition, algorithm, assumption, lemma, proposition, theorem, and remark in Sections 2, 2.1, 2.2, 3.1 (`m = 1`), 3.2 (`m = 2`), and 3.3 (`m ≥ 1`) is proved in Lean 4 under standard Lean axioms, both in abstract inner-product variational form (`IsInnerProductForm A`) and specialized concretely to the infinite-dimensional solenoidal Sobolev space `TauCeti.PDE.solenoidalH10Submodule Ω` and finite-dimensional Galerkin subspaces `Vh ≤ TauCeti.PDE.SobolevH10Vec Ω`.
- **Out-of-scope numerical benchmarks (Section 4)**: Section 4 of the preprint presents finite-element CFD simulations (2D lid-driven cavity at $Re \le 20{,}000$, 3D lid-driven cavity at $Re \le 3{,}000$, and 2D channel flow past a cylinder at $Re = 2{,}500$), which are empirical numerical experiments rather than mathematical theorems and are not formalized.
- **Statement discrepancies**: Three minor notation/index discrepancies identified during formalization (most notably the denominator of Eq. (3.34), `eqn:thetam`) are documented with a compiling Lean counterexample in `## Formalization Notes`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2501_08855` and are re-exported by [`Papers/arxiv-2501.08855.lean`](Papers/arxiv_2501_08855/):

1. **[`Preliminaries.lean`](Papers/arxiv_2501_08855/Preliminaries.lean)** *(Section 2)*:
   - Bridges continuous velocity–pressure spaces $(Q, X, V)$ and discretely divergence-free Galerkin subspaces $V_h \le H^1_0(\Omega; \mathbb{R}^d)$ to `TauCeti.PDE.l2ZeroMeanSubmodule`, `TauCeti.PDE.SobolevH10Vec`, `TauCeti.PDE.solenoidalH10Submodule`, and `TauCeti.PDE.discretelyDivFreeSubmodule`.
   - Proves Temam skew-symmetry Eq. (2.4) (`bsym`), uniform gradient boundedness Eq. (2.5) (`bstarbound`, `exists_temam_grad_bound`), Hilbert polarization Eq. (2.6) (`eqn:polar`), and Young's inequality Eq. (2.7) (`eqn:youn`).
   - Formalizes the weak steady Navier–Stokes equation Eq. (2.8) (`weakNS`), a priori energy bound Eq. (2.9) (`nsstab`), coercivity and Lax–Milgram well-posedness of the Newton operator $g_N$, and global stability Eq. (2.12) (`pnstable`) and quadratic convergence of the Picard–Newton composition $g_{PN} = g_N \circ g_P$ (`Algorithm 2.1`) under $\sigma = M \nu^{-2} \|f\|_{-1} < 1$.
   - Connects windowed Anderson acceleration (Eqs. (2.13)–(2.15): `eqn:opt-v0`, `eqn:update-v0`, `thetadef`) to `PaperLib.Analysis.FixedPoint` and proves the Pollock–Rebholz one-step residual bound Eq. (2.16) (`eqn:tgenm`, `pollockRebholz_residual_bound`, `pollockRebholz_residual_bound_of_linearIndependent`, `pollockRebholz_residual_bound_depth_one`).
2. **[`VortexWitnesses.lean`](Papers/arxiv_2501_08855/VortexWitnesses.lean)** *(Intended-domain Sobolev witnesses)*:
   - Constructs smooth compactly supported planar stream-function curl fields in `solenoidalH10Submodule unitDisk2D` on `unitDisk2D = B(0, 1) ⊆ ℝ²`, establishing an infinite `galerkinGradForm`-orthonormal Beltrami annulus family (`linearIndependent_unitAnnulusVortex`, `not_finiteDimensional_solenoidalH10Submodule_unitDisk2D`) and a non-Beltrami convective witness (`galerkinTemamForm_nonBeltramiVortex_pos`, `solenoidalOseenPicardMap_nonBeltramiVortex_ne`).
3. **[`DepthOne.lean`](Papers/arxiv_2501_08855/DepthOne.lean)** & **[`DepthOneConvergence.lean`](Papers/arxiv_2501_08855/DepthOneConvergence.lean)** *(Section 3.1, $m = 1$)*:
   - Formalizes Algorithm 3.1 (`alg:aapn1`), the Step-2 residual-correction equivalence Eq. (3.2) (`hatu_dfn`), the PRTX four-step comparison (`Remark 3.2`), the Anderson gain Eq. (3.5) (`eqn:theta1`), bounded depth-one weights (`Assumption 3.3`), Oseen–Picard bounds (`Lemma 3.4`), iterate bounds (`Assumption 3.5`), intermediate bounds Eqs. (3.11) and (3.12) (`aaukbd` and `eqn:haterr`), and global stability at $\beta \equiv 1$ (`Remark 3.6`).
   - Proves quadratic defect and norm equivalence (`Lemma 3.7`, `lemma10`), successive Newton difference bounds (`Lemma 3.8`, `lemma20`), quadratic convergence (`Theorem 3.9`, `thm:aapn11`, Eq. (3.20)), optimal damping specialization $\beta_k = 1$ (`Remark 3.10`, Eq. (3.21)), strict gain improvement $\theta_k < 1$ when $\alpha_k \ne 0$, concrete PDE specializations, and a joint intended-domain non-vacuity witness (`exists_nonvacuous_aapn1_convergence_witness`).
4. **[`GeneralDepth.lean`](Papers/arxiv_2501_08855/GeneralDepth.lean)** & **[`GeneralConvergence.lean`](Papers/arxiv_2501_08855/GeneralConvergence.lean)** *(Section 3.3, $m \ge 1$)*:
   - Formalizes Algorithm 3.16 (`alg:aapnm`) with adaptive window depth $m_k = \min\{k - 1, m\}$, uniform $\ell^1$ weight bounds Eq. (3.35) (`eqn:aam`), gain bounds $0 \le \theta_{k,m} \le 1$, depth monotonicity $\theta_{k,m} \le \theta_{k,l}$ ($l \le m$), strict decrease $\theta_{k,m} < \theta_{k,l}$ when the optimal residual combinations differ, global stability at $\beta \equiv 1$ under $\sigma C_A < 1$, general-depth Lemma `lemma20m`, quadratic convergence (`Theorem 3.17`, `thm:aapnm`, Eq. (3.36)), Remark 3.18 (Eq. (3.37)), and concrete PDE specializations.
5. **[`DepthTwo.lean`](Papers/arxiv_2501_08855/DepthTwo.lean)** *(Section 3.2, $m = 2$, and Eq. (3.34) counterexample)*:
   - Formalizes Algorithm 3.11 (`alg:aapn2`), Assumption 3.12 (`ass:aapn2`), Eq. (3.28) (`eqn:haterrm2`), Lemma 3.13 (`lemma20m2`), Theorem 3.14 (`thm:aapn21`, Eq. (3.30)), Remark 3.15 (Eq. (3.31)), strict gain improvement $\theta_{k,2} < \theta_{k,1} \le 1$, concrete PDE specializations, and the compiling disproof `errata_thetam_denominator_exceeds_one`.
