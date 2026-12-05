# Phase Space Formulation of S-matrix (`arXiv:2512.23100v1`)

Lean 4 formalization of Joon-Hwi Kim, *Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`),
verified by the Lean 4 kernel under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Structure

### Paper modules (`namespace Papers.arxiv_2512_23100`)

| Module | Paper sections | Contents |
| --- | --- | --- |
| `Papers.arxiv_2512_23100.Defs` | Sec. `PSFOR` (`CLAS`, `TFUZ`) | Perturbation-series derivations `seriesDeriv`, formal automorphism exponentials `expSeriesDeriv`, bracket preservation, naturality, and 3rd-order expansions |
| `Papers.arxiv_2512_23100.PhaseSpaceFlows` | Secs. `CLAS`, `IQMAP`, `TFUZ` | Classical Hamiltonian vector fields, symplectomorphism pullbacks, deformed Hamiltonian vector fields, fuzzy diffeomorphisms on `FormalStarSeries`, `ħ → 0` classical limits, and trace cyclicity / quasiprobability conservation |
| `Papers.arxiv_2512_23100.LaurentIntertwiners` | Secs. `PSFOR` (Adjoint Actions), `LIM3` | Central `ħ⁻¹` Laurent localization `FormalLaurentStar`, `ħ → 0` regularity vs polar singularities, divided operator adjoint actions, quantization intertwining identities, and Hadamard conjugation pole cancellation |
| `Papers.arxiv_2512_23100.QuantizationOrderings` | Secs. `QU`, `QMAP`, `IQMAP`, `NORMAL`; App. `WIGHTMAN` | Weyl algebra CCR, McCoy's symmetric-ordering theorem, Moyal and Wick star products, oscillator `(a, ā)` coordinates, Bayen–Flato equivalence, coherent-state symbols, and Kähler Wightman tensor decomposition |
| `Papers.arxiv_2512_23100.ScatteringAndLimits` | Secs. `SCA` (`CIP`, `S-SYMP`, `QIP`, `S-DIFF`, `S-MAT`), `LIMIT` (`LIM1`–`LIM3`), Fig. `S-summary` | Two-parameter evolution groupoids, classical/quantum interaction-picture equations, third-order Dyson–Magnus equality, scattering flows, classical-limit commutativity, and order-`n` polar obstructions in `S_⋆ = exp(κ ħ⁻¹ χ^⋆)` |
| `Papers.arxiv_2512_23100.ImpulseAndKMOC` | Sec. `IMPULSE` | Classical, fuzzy, and operator impulse formulas, nested-bracket expansions through 3rd order, expectation transfer, classical limits, KMOC impulse identity, and all-orders superclassical pole cancellation |
| `Papers.arxiv_2512_23100.InteractionPictureAndBFT` | Apps. `INTCD`, `BFT` | Commutativity of quantization and the interaction picture for quadratic Moyal and harmonic Wick Hamiltonians, quartic Moyal non-commutativity counterexample, and formal star-logarithm versus pointwise logarithm discrepancy |
| `Papers.arxiv_2512_23100.MagnusGraphs` | Secs. `CEMAGNUS`, `QMU.MOYAL`, `QMU.WICK`; Figs. `breakdown`, `breakdownG` | Magnus graphs `Mag(n, ℓ)` and `Mag²(n, ℓ)`, primaries, descendants, bicolorings, symmetry factors `σ(G)`, acyclic triangle coloring classification (6 of 8), linear-extension freeing theorem (with Footnote 3 repair), and classical Magnus coefficients `ω(G)` through `n = 4` (including `ω(F4Bt) = 0`) |
| `Papers.arxiv_2512_23100.MoyalQuantumEikonal` | Sec. `QEMAGNUS.MOYAL` | Multivariate Moyal star product and deformed Poisson bracket, all-order bubble-popping (multivariate Leibniz) identities, all-loop third-order Moyal Magnus expansion (`M3`, `M3!`), asymmetric V-graph double-counting counterexample and repair, and concrete 2-loop fuzzification non-commutativity witness `χ^⋆_(3) ≠ Fuz(χ_(3))` |
| `Papers.arxiv_2512_23100.WickQuantumEikonal` | Sec. `QEMAGNUS.WICK` | Multivariate Wick star product and deformed Poisson bracket (`W-to-Pi`, `starW`, `spbW`), all-loop second-order exact fuzzification, all-loop third-order Wick Magnus expansion (`W3`, `W3!`) with exact vanishing of the 2 cyclic triangle colorings, 1-loop fuzzification discrepancy witness, and all-`n` tree bicoloring sign rule `(-1)^{n_-}` |
| `Papers.arxiv_2512_23100.RetardedFieldPropagators` | App. `QFT` | 1D harmonic oscillator propagators, homogeneous ODE, and distributional Green's function; Klein–Gordon field formalized in a finite-`N`-mode discretization (`Fin N` spatial modes with positive weights `w_i > 0` and mass `μ > 0`), homogeneous `d = 1 + d'` PDE, per-mode 1D-in-time distributional retarded Green's function (`kgModeRetardedGreen_integral_eq`), potential chain rules, and cubic-potential contraction (rather than continuum `∫ d̄^{d-1}k` integrals or `d`-dimensional tempered distributions) |

### Supporting reusable `PaperLib` modules

- `PaperLib.RingTheory.Noncommutative.MoyalDeformation.AdjointExp`: formal adjoint exponentials, derivation exponentials, third-order Baker–Campbell–Hausdorff expansion, and deformed Hamiltonian derivations on `FormalStarSeries`.
- `PaperLib.RingTheory.Noncommutative.MoyalDeformation.MultivarExpStar`: multivariate exponential bidifferential star products `multivarExpStarCoeffs` and Moyal-to-Wick intertwining equivalence.

## Formalization Notes

Two minor index/formula typos in the compiled source (`arXiv:2512.23100v1`) were identified during formalization; for each, a counterexample under standard Lean axioms, a sharp repair, and all downstream results are proved:

1. **Footnote 3 Heaviside freeing identity** (`QEMAGNUS.tex:629-636`, `arXiv:2512.23100v1`): the displayed left-hand side writes $\Theta(t_1, t_2)\Theta(t_2, t_3)$ rather than $\Theta(t_1, t_2)\Theta(t_1, t_3)$, and the second right-hand term prints $\Theta(t_1, t_2)\Theta(t_3, t_2)$ rather than $\Theta(t_1, t_3)\Theta(t_3, t_2)$. The literal printed identity fails at $(t_1, t_2, t_3) = (2, 0, 1)$, as proved in `Papers.arxiv_2512_23100.footnote3_heaviside_counterexample`. The intended freeing identity $\Theta(t_1, t_2)\Theta(t_1, t_3) = \Theta(t_1, t_2)\Theta(t_2, t_3) + \Theta(t_1, t_3)\Theta(t_3, t_2)$ for $t_2 \neq t_3$ and its symmetrized average are proved in `Papers.arxiv_2512_23100.heaviside_freeing_three_eq` and `Papers.arxiv_2512_23100.heaviside_freeing_three_symm_avg`.
2. **Asymmetric V-graph multiplicity sum in Eq. (`M3.desc`)** (`QEMAGNUS.tex:1500-1523`, `arXiv:2512.23100v1`): the sum over distinct odd multiplicities includes both an explicit factor of $2$ and an ordered condition $a \neq b$, double-counting unordered pairs $\{a, b\}$ relative to Eqs. (`graphical.ME2`) and (`graphical.fuz3`). This discrepancy is refuted for symmetric summands in `Papers.arxiv_2512_23100.m3_desc_asymmetric_v_doublecount_counterexample`, and the sharp unordered repair ($a < b$ with factor $2$, equivalently $a \neq b$ without factor $2$) is proved in `Papers.arxiv_2512_23100.m3_desc_asymmetric_v_repair`.

## Source & Attribution

- **Title:** *Phase Space Formulation of S-matrix*
- **Author:** Joon-Hwi Kim
- **Source:** https://arxiv.org/abs/2512.23100 (`arXiv:2512.23100v1`)
- **Copyright:** Original paper copyright © 2025 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty disclaimer:** As provided under §5 of the CC BY 4.0 license, the adapted material is offered as-is and without warranties of any kind.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting the definitions, mathematical statements, and proofs of the source paper into Lean 4. No endorsement by the original author is implied.
