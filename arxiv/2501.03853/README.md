# Leveraging Time and Parameters for Nonlinear Model Reduction Methods

Formalization of `arXiv:2501.03853v1` (*Leveraging time and parameters for nonlinear model reduction methods* by Silke Glas and Benjamin Unger) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record discrepancies encountered in the compiled LaTeX source `GlaU25.tex` (`arXiv:2501.03853v1`) together with the repaired Lean constructions and compiling counterexample.

### 1. Extended decoder formula and block dimensions in the proof of Theorem 2 (`thm:linEncoder`, `GlaU25.tex` lines 186–200)

* **Source location**: `GlaU25.tex` (`arXiv:2501.03853v1`), Section 3 (`sec:contribution`), statement and proof of Theorem 2 (`thm:linEncoder`, lines 186–191 and lines 197–200).
* **Observation**:
  1. Line 199 of the proof defines the extended decoder by
     $$\varphi_{\mathrm{ext}}([t, \mu]^{\mathsf{T}}) = [1, \varphi(t, \mu), 1_{1\times p}]^{\mathsf{T}},$$
     placing the constant $1$ in the time slot and the constant vector $1_{1\times p}$ in the parameter slot rather than $t$ and $\mu$. Because the extended snapshots are $z_i = [t_i, x_i, \mu_i]^{\mathsf{T}}$, this formula does not reconstruct $z_i$ whenever $t_i \neq 1$ or $\mu_i \neq 1_{1\times p}$.
  2. Lines 186–191 write $W_{\mathrm{ext}} = [W_{\mathrm{t}}, W_{\mathrm{x}}, W_{\mathrm{p}}] \in \mathbb{R}^{(1+n+p)\times r}$ horizontally, and line 197 writes $W_{\mathrm{t}} = 1$ and $W_{\mathrm{p}} = [0_{(1+n)\times r}, \mathrm{Id}_{\mathbb{R}^p}]$, which have incompatible matrix dimensions for extracting $[t, \mu]^{\mathsf{T}}$ from $z = [t, x, \mu]^{\mathsf{T}}$.
* **Counterexample in Lean**: `Papers.arxiv_2501_03853.paperProofDecoder_counterexample` (in [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean)) instantiates `paperProofDecoder` (`y ↦ packExt 1 (φ y) (fun _ ↦ 1)`) on the single snapshot $z_0 = [2, 0, 0]^{\mathsf{T}}$ ($n = 1$, $p = 1$, $M = 1$, $(t_0, \mu_0) = (2, 0)$) of the smooth zero solution $x(t; \mu) = 0$, proving that for every $\varphi : \mathbb{R}^2 \to \mathbb{R}^1$,
  $$\sum_{i=1}^1 \|z_i - \varphi_{\mathrm{ext}}(W_{\mathrm{ext}}^{\mathsf{T}} z_i)\|_2^2 \ge 2 > 0,$$
  whereas the repaired decoder attains $0$.
* **Formalized statement**: [`Setting.lean`](Papers/arxiv_2501_03853/Setting.lean) defines the vertical block matrix `extCanonicalMatrix n p : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ` with top block $[1, 0_{1\times p}]$, zero middle block $0_{n\times(1+p)}$, and bottom block $[0_{p\times 1}, I_p]$, satisfying `(extCanonicalMatrix n p)ᵀ *ᵥ packExt t x μ = packTP t μ`. [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) defines `extCanonicalDecoder x` mapping $[t, \mu]^{\mathsf{T}} \mapsto [t, x(t; \mu), \mu]^{\mathsf{T}}$ and proves `extSnapshotReconLoss_extCanonicalMatrix_eq_zero` and `thm_linEncoder_eq`.

### 2. Implicit injectivity in $\rho = \varphi^{-1}$ in the proof of Theorem 2 (`thm:linEncoder`, `GlaU25.tex` line 197)

* **Source location**: `GlaU25.tex` (`arXiv:2501.03853v1`), proof of Theorem 2 (`thm:linEncoder`, line 197).
* **Observation**: Line 197 sets $\rho = \varphi^{-1}$ where $\varphi$ is the `(time × parameter)`-to-solution map. When $(t, \mu) \mapsto x(t; \mu)$ is not globally injective on the parameter–time domain, a left inverse $\rho$ recovering $(t, \mu)$ from $x(t; \mu)$ does not exist globally, even for non-constant smooth IVP solutions.
* **Counterexample in Lean**: `Papers.arxiv_2501_03853.noGlobalInverse_counterexample` (in [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean)) instantiates the non-constant, globally analytic two-dimensional parametric IVP $\dot{x}_0 = x_0$, $\dot{x}_1 = 1$, $x(0; \mu) = [\exp(\mu_0), \mu_0]^{\mathsf{T}}$ with global solution $x(t; \mu) = [\exp(\mu_0 + t), \mu_0 + t]^{\mathsf{T}}$ on $\mathbb{R} \times \mathbb{R}$, proving $x(1; [0]) = x(0; [1])$ and hence that no encoder $\rho : \mathbb{R}^2 \to \mathbb{R}^2$ satisfies $\rho(x(t; \mu)) = [t, \mu]^{\mathsf{T}}$ (equivalently $\neg \exists \rho,\, \rho \circ \varphi = \mathrm{id}$).
* **Formalized statement**: [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) separates the two cases cleanly: on any finite snapshot family `{x_i}_{i=1}^M` with reduced dimension $r \ge 1$, zero reconstruction loss is unconditionally attained even by a smooth (polynomial) decoder and linear encoder (`isLeast_snapshotReconLoss_contDiff`, `thm_linEncoder_smooth`), and when a smooth left-inverse encoder $\rho$ exists globally on $(P, I)$, the same $\rho$ and `timeParamDecoder x` attain zero loss (`thm_linEncoder_smooth_with_encoder`).

## Source & Attribution

- **Title**: *Leveraging time and parameters for nonlinear model reduction methods*
- **Author(s)**: Silke Glas, Benjamin Unger
- **Copyright**: Copyright © 2025 Silke Glas, Benjamin Unger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03853 (`arXiv:2501.03853v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, analytical PDE models, autoencoder architectures, and exact numerical examples from `GlaU25.tex` (`arXiv:2501.03853v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical PyTorch/Adam optimization runs, training runtimes, and plotted simulation tables reported in Section 4 (whose `.dat` data files are not bundled in the LaTeX source) are outside the scope of this formalization; instead, the formalization covers the exact autoencoder architectures, parameter counts, error functional, Burgers' analytical Cole–Hopf solution, and sawtooth advection PDE and non-smoothness properties.

## Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2 & 3 (`eqn:IVP`, `eqn:ROM`, `eqn:projectionProperty`, `eqn:IVP:timeExtended`) | [`Setting.lean`](Papers/arxiv_2501_03853/Setting.lean) | `ParametricIVP`, `IsErrorFreeSurrogate`, `HasPointProjection`, linear/nonlinear Petrov–Galerkin ROMs, `packExt`, `extendedIVP_isSolutionOn_iff`, `extCanonicalMatrix` |
| Section 2 & 3 (`thm:cor3-6`, `thm:linEncoder`) | [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) | Error-free `(p + 1)`-dimensional surrogates (`thm_cor3_6_timeParamSurrogate`, `thm_cor3_6_smooth_surrogate`, `thm_cor3_6_petrovGalerkin`), linear-encoder reconstruction equivalence (`thm_linEncoder_eq`, `thm_linEncoder_smooth`), `paperProofDecoder_counterexample`, 2D IVP witnesses |
| Section 3 (`thm:linearDecoder`, `eqn:linearDecoder`, Example 1) | [`LinearDecoder.lean`](Papers/arxiv_2501_03853/LinearDecoder.lean) | Eckart–Young–Mirsky linear-decoder optimality (`thm_linearDecoder_linear_eq_nonlinear`), discrete Kolmogorov width identity, extended-state bounds & singular-value interlacing (`singularValues_ext_add_le`), Example 1 bounds (`ex1_comparison`) |
| Section 4 (`subsec:autoenc_training`, `eqn:error_measure`, `subsec:Burgers`, `subsec:advection`) | [`Benchmarks.lean`](Papers/arxiv_2501_03853/Benchmarks.lean) | `NeuralNetwork.ANN` configurations (I)–(V) and scenarios (A)–(C) with parameter counts, `avgRelativeL2Error`, Cole–Hopf Burgers' solution (`isClassicalViscousBurgersOn_burgersSol`), sawtooth advection PDE and non-differentiability |
| Umbrella module | [`../arxiv-2501.03853.lean`](Papers/arxiv_2501_03853/) | Re-exports all four paper modules |
