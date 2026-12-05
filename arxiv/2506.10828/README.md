# Coherence and Transients in Nonlocally Coupled Dissipative Kicked Rotors

Formalization in Lean 4 of the mathematical definitions, reductions, linear stability analysis,
and period-doubling criticality results from Jin Yan's preprint `arXiv:2506.10828v1`, compiled
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled preprint source
`nonlocal_ckr_PRE_final.tex` (`arXiv:2506.10828v1`, Jin Yan,
*Coherence and Transients in Nonlocally Coupled Dissipative Kicked Rotors*), together with the
amended theorem and compiling counterexample in our formalization.

### 1. Intermediate Upper Bound on $\max_w |\lambda_w^+|$ in Appendix B

- **Location in `arXiv:2506.10828v1`**: `nonlocal_ckr_PRE_final.tex`,
  Appendix B (line 283).
- **Source statement**:
  For $\gamma \in (0, 1)$ and $K_0 > 1$, the paper writes:
  $$\max_w |\lambda_w^+| = \frac{1}{2}\Bigl[(\gamma + 1 - K_0) + \sqrt{(\gamma + 1 - K_0)^2 - 4\gamma}\Bigr] < 1 + (\gamma - K_0) < 1.$$
- **Mathematical issue**:
  1. When the discriminant $(\gamma + 1 - K_0)^2 - 4\gamma$ is negative, the roots $\lambda_0^{\pm}$
     form a non-real complex conjugate pair with $|\lambda_0^+| = \sqrt{\gamma}$. Writing
     $\frac{1}{2}[(\gamma + 1 - K_0) + \sqrt{\Delta}]$ as a real upper bound ignores the complex
     norm.
  2. In particular, at the paper's primary parameter choice $(\gamma, K_0) = (0.8, 2)$ used
     throughout Section III.A, one has
     $$(\gamma + 1 - K_0)^2 - 4\gamma = (-0.2)^2 - 3.2 = -3.16 < 0,$$
     so $|\lambda_0^+| = \sqrt{0.8} \approx 0.8944$, whereas the paper's intermediate quantity is
     $$1 + (\gamma - K_0) = -0.2 < 0.$$
     Thus the intermediate inequality $|\lambda_0^+| < 1 + (\gamma - K_0)$ does not hold at
     $(\gamma, K_0) = (0.8, 2)$ (nor whenever $1 + (\gamma - K_0) < \sqrt{\gamma}$, or even
     when the discriminant is real negative-root so $\lambda_0^+ < 0$ makes
     $|\lambda_0^+| = -\lambda_0^+ > 0 > \gamma + 1 - K_0$).
- **What remains true & amended statement**:
  The paper's conclusion $\max_w |\lambda_w^+| < 1$ holds unconditionally for all $\gamma \in (0, 1)$,
  $K_0 > 1$, $K > 0$, and $P_c \ge 1$ via the sharp bound $|\lambda_w^+| \le \sqrt{\gamma} < 1$:
  - When the discriminant is negative, $|\lambda_w^+| = \sqrt{\gamma}$.
  - When the discriminant is nonnegative and $A_w \le -K_0 < -1$, the quadratic sum
    $\gamma + 1 + A_w < \gamma < 2\sqrt{\gamma}$ implies both real roots are negative with
    $\lambda_w^- \le \lambda_w^+ < 0$ and $\lambda_w^+ \lambda_w^- = \gamma$, hence
    $|\lambda_w^+| = -\lambda_w^+ \le \sqrt{\gamma} < 1$.
- **Lean formalization**:
  - Compiling counterexample to the intermediate inequality:
    `Papers.arxiv_2506_10828.errata_modeEigenvaluePlus_counterexample` in
    [Criticality.lean](Papers/arxiv_2506_10828/Criticality.lean), proving
    `1 + (γ - K₀) < ‖modeEigenvaluePlus γ A0‖ ∧ ‖modeEigenvaluePlus γ A0‖ < 1` at
    `γ = 4/5`, `K₀ = 2`, `w = 0`.
  - Repaired general theorems under standard Lean axioms:
    `Papers.arxiv_2506_10828.norm_modeEigenvaluePlus_le_sqrt` (`‖λ_w^+‖ ≤ √γ`) and
    `Papers.arxiv_2506_10828.norm_modeEigenvaluePlus_lt_one` (`‖λ_w^+‖ < 1`) in
    [Criticality.lean](Papers/arxiv_2506_10828/Criticality.lean), propagated into
    `Papers.arxiv_2506_10828.coupledRotorLinearMatrix_critical_spectrum` in
    [LinearStability.lean](Papers/arxiv_2506_10828/LinearStability.lean).

## Source & Attribution

- **Title**: *Coherence and Transients in Nonlocally Coupled Dissipative Kicked Rotors*
- **Author(s)**: Jin Yan
- **Copyright**: Copyright © 2025 Jin Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10828 (`arXiv:2506.10828v1`); DOI: https://doi.org/10.1103/652d-6vhw; arXiv nlin.CD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers/arxiv_2506_10828/` are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalized analytical content (from `nonlocal_ckr_PRE_final.tex`):
1. **Model & reductions (Section II, Section III.B, Fig. 5 caption)**:
   - Nonlocally coupled dissipative kicked rotor map on `(Fin N → ℝ) × (Fin N → ℝ)` and its
     quotient to the cylindrical phase space `Fin N → ℝ × AddCircle (2 * Real.pi)` (Eq. (1)).
   - Invariance of the zero synchronized state `(0, 0)`, uncoupled sitewise reduction (`K = 0`),
     synchronized orbit reduction (`coupledRotorLiftIterate_const`), `γ = 0` Arnold circle map and
     `γ = 1` Chirikov standard map specializations, single-rotor fixed-point classification on
     both the lifted plane and cylinder `ℝ × AddCircle (2 * Real.pi)`
     (`isFixedPoint_singleRotorLiftStep_mod_two_pi_iff`, `isFixedPoint_singleRotorStep_iff`), and
     verified concrete parameter witnesses for `(γ, K₀) = (0.8, 2)` (`n = 0, ±1`) and
     `(γ, K₀) = (0.8, 6.6)` (`n = 5`, `p* = 10 * π`).
2. **Linear stability & block-circulant spectral reduction (Appendix B)**:
   - Exact Fréchet derivative (`HasFDerivAt`) of `coupledRotorLiftStep` at `(0, 0)`.
   - `2N × 2N` Jacobian matrix in `Fin N × Fin 2` coordinates and identification with
     `Matrix.blockRowCirculant`, reproducing the paper's `2 × 2` Fourier mode blocks
     `[[γ, A(w)], [γ, 1 + A(w)]]` and factoring the `2N × 2N` characteristic polynomial over `ℂ`
     via `Matrix.charpoly_blockRowCirculant`.
3. **Period-doubling criticality & stability dichotomy (Section III.A, Appendix B)**:
   - Dirichlet-type closed form for `S(w) = ∑_{k=1}^{P_c} cos (w k)`, mode coupling coefficients
     `A(w)`, and quadratic roots `λ_w^±`.
   - Proof that `‖λ_w^+‖ ≤ √γ < 1` for `γ ∈ (0, 1)`, `K₀ > 1`, `K > 0`, `P_c ≥ 1`, strict
     monotonicity of `λ_w^-(A)` for `A ≤ -(1 + γ + 2√γ)`, and `λ_w^- = -1 ↔ A(w) = -2(1 + γ)`.
   - Exact period-doubling critical curve `K = [2(1 + γ) - K₀] * P_c / (P_c - S_min)`
     (Eq. (2)), subcritical/supercritical stability dichotomy (`critical_coupling_dichotomy`),
     nearest-neighbor `P_c = 1` specialization (`S_min = -1`, `K₀ = -2K + 2(1 + γ)`), and
     continuum-vs-finite-`N` onset inequality.
4. **Wavenumber selection & `N = 100` parameter regime (Section III.A)**:
   - Non-realizability of wavenumber `l = 1` for `N = 100` and `1 ≤ P_c ≤ 49` (with boundary
     sharpness `S_50(2π/100) = -1`), rigorous Taylor enclosure proving `l = 2` minimizes
     `S_32(2π l / 100)` with `-6.9435 < S_min < -6.9420` (`S_min ≈ -6.94219`) and
     `1.3147 < K_crit < 1.3148` (`K ≈ 1.31`), and joint non-vacuity witnesses at
     `(γ, K₀, N, P_c) = (0.8, 2, 100, 32)`.
5. **Coupled Chebyshev maps (Appendix C)**:
   - Chebyshev maps `T_n(x) = cos (n * arccos x)` via `Polynomial.Chebyshev.T`, explicit polynomial
     identities for `T_2, T_3, T_4`, forward invariance of `[-1, 1]^N` for `K ∈ [0, 1]`, and
     diagonal synchronization reduction.

**Empirical / numerical simulation material not formalized as theorems**:
Section III.B (Layers I–V classification, phase diagrams in Fig. 3, and basin-size plots in Fig. 4),
Section IV (numerical transient-time heatmaps and semi-log scaling in Figs. 5–6), Appendix A
(Figs. A1–A2), and Appendix D (Fig. A7) present numerical trajectory simulations, numerical
bifurcation curves from `BifurcationKit.jl`, and qualitative physical observations rather than
proved mathematical theorems; those empirical plots are not restated as formal claims, while the
rigorous mathematical parts cited in those sections (single-rotor parameterizations,
synchronized-state reduction, and `(p*, θ*)` at `p* = 10π`) are proved in Lean.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers.arxiv_2506_10828](Papers/arxiv_2506_10828/) | Root export importing all modules of the formalization |
| [Model](Papers/arxiv_2506_10828/Model.lean) | Lifted & cylindrical coupled kicked rotor maps, reductions, fixed points, coupled Chebyshev maps |
| [Criticality](Papers/arxiv_2506_10828/Criticality.lean) | Cosine sum identity, eigenvalue bounds & monotonicity, Eq. (2), stability dichotomy, `P_c = 1` line, continuum vs finite-`N` |
| [ModeSelection](Papers/arxiv_2506_10828/ModeSelection.lean) | `N = 100` non-realizability of `l = 1`, `l = 2` minimality & Taylor enclosures for `S_min` and `K_crit`, parameter witnesses |
| [LinearStability](Papers/arxiv_2506_10828/LinearStability.lean) | Fréchet derivative at `(0, 0)`, `2N × 2N` block-row-circulant Jacobian, Fourier block charpoly factorization |
