# Time-Optimal Synchronisation to Self-Sustained Oscillations under Bounded Control

Lean 4 formalization of C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, and A. Prados,
*Time-optimal synchronisation to self-sustained oscillations under bounded control*,
Phys. Rev. Research **7**, 043187 (2025) (`arXiv:2507.19560`).

## Formalization Notes

None.

All compiled definitions, equations (`Eqs. (1)–(20)`), main results (`1`–`4`), and End Matter Appendix derivations in `main.tex` (`arXiv:2507.19560`, Phys. Rev. Research 7, 043187 (2025)) hold as stated under the paper's standing classical Liénard hypotheses and non-degeneracy conditions ($V'(x_1(t_s)) \neq F(t_s)$ at $x_1$-axis crossings along critical trajectories).

## Source & Attribution

- **Title**: *Time-optimal synchronisation to self-sustained oscillations under bounded control*
- **Author(s)**: C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados
- **Copyright**: Copyright © 2025 C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19560 (`arXiv:2507.19560`); DOI: https://doi.org/10.1103/ydzs-l1zd; Phys. Rev. Research 7, 043187 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every analytical definition, equation, main result (`1`–`4`), and End Matter Appendix derivation in `main.tex` (`arXiv:2507.19560`), together with the analytical van der Pol terminal-bang laws and bang-count / axis-crossing results, is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_19560`. The numerical backward-integration phase portraits and plots (Figures 1–4) are outside the scope of the formal theorems.

## Module Map

- [`Papers/arxiv_2507_19560.lean`](Papers/arxiv_2507_19560/): top-level export module.
- [`Papers/arxiv_2507_19560/PontryaginModel.lean`](Papers/arxiv_2507_19560/PontryaginModel.lean): driven Liénard control system (`Eqs. (1)–(5)`), Pontryagin Hamiltonian (`Eq. (6)`), costate adjoint vector field (`Eq. (7)`), $C^2$ limit-cycle defining function $\chi_{\ell c}$ (`Eqs. (5), (15)`), first- and second-order directional derivatives (`Eqs. (16)–(17)`), and Pontryagin Maximum Principle extremals (`Eqs. (4)–(8)`).
- [`Papers/arxiv_2507_19560/BangBangAndTerminal.lean`](Papers/arxiv_2507_19560/BangBangAndTerminal.lean): inversion symmetry $(x, p, F) \mapsto (-x, -p, -F)$, positive costate rescaling, bang-bang control law $F(t) = \operatorname{sgn}(p_2(t)) K$ (`Main Result 1`, `Eq. (9)`), Kelley condition ruling out singular arcs (`Eqs. (10)–(12)`), and terminal costate characterization for non-extreme and extreme terminal states (`Main Result 2`, `Eqs. (13)–(17)`).
- [`Papers/arxiv_2507_19560/CriticalAndFinalBang.lean`](Papers/arxiv_2507_19560/CriticalAndFinalBang.lean): critical trajectories terminating at $(\pm x_{\ell c}^{\max}, 0)$, equivalence between switching points and $x_1$-axis crossings (`Main Result 3`), and first- and second-order terminal bang sign laws including the small-bound critical trajectories `BL+` and `BR-` (`Main Result 4`, `Eqs. (15)–(20)`).
- [`Papers/arxiv_2507_19560/VanDerPolAndBangCount.lean`](Papers/arxiv_2507_19560/VanDerPolAndBangCount.lean): specialization to the van der Pol oscillator $h(x) = x^2 - 1$, $V(x) = x^2 / 2$, two-bang necessity from the $x_1$-axis in the exterior non-extreme regime, bang-count classifications, and exact equality between critical-trajectory switching points and interior $x_1$-axis crossings.
- [`PaperLib/Analysis/ODE/LienardFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/LienardFlow.lean): general reusable theory of classical Liénard oscillators ($\ddot{x} + \mu h(x)\dot{x} + V'(x) = 0$), Liénard-plane conjugacy, energy coercivity, uniform Carathéodory trajectory bounds, global forward semiflow, and van der Pol instantiation.
