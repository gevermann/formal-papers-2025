# Formalization of `arXiv:2511.11288v1` (Boyko, 2025)

Lean 4 formalization of Ruslan R. Boyko, *On Non-Uniqueness of Solutions to Degenerate Parabolic
Equations in the Context of Option Pricing in the Heston Model* (`arXiv:2511.11288v1`, staged
LaTeX source `Boyko-Uniqueness_Heston.tex`).

## Source & Attribution

- **Title**: *On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context of Option Pricing in the Heston Model* (catalogued on arXiv as *On non-uniqueness of solutions to degenerate parabolic equations in the context of option pricing in the Heston model*)
- **Author(s)**: Ruslan R. Boyko
- **Copyright**: Copyright © 2025 Ruslan R. Boyko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11288 (`arXiv:2511.11288v1`); arXiv math.AP (2025-11-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2511_11288` and its supporting `PaperLib.Analysis.DegenerateParabolic` library modules are proved without `sorry` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Main results proved**: Every formalizable mathematical definition, operator transformation, boundary classification, uniqueness class, explicit bubble construction, and counterexample/sharpness statement from Sections 1–4 of `arXiv:2511.11288v1` is formalized and proved in Lean 4, including the Fichera boundary-region characterization (Feller condition, Equation (5)), the log-spot reduction (Equation (9)) and generalized Tikhonov–Täcklind uniqueness class (Equation (10)), Theorem 1 (Section 3, Subsection 3.4, for the Heston–Loewenstein–Willard (HLW) Equation (6)), non-vacuity and sharpness witnesses, and the three-regime power-degenerate comparison (Equation (13)).
- **Cited background vs. proved uniqueness machinery**: General Fichera (1963) weak-solution existence (`Boyko-Uniqueness_Heston.tex`, lines 118–121) is motivating context for why Dirichlet data are posed on `Σ₂ ∪ Σ₃`; the full Fichera operator, divergence-corrected Fichera vector/function, and boundary classification are formalized directly. The half-space Kamynin–Khimchenko / Täcklind uniqueness theorem (Subsections 3.1–3.2, 3.4) and the Ekström–Tysk and Ladykova–Rozanova power-degenerate uniqueness theorems (Subsection 3.3) are fully proved from first principles in `PaperLib.Analysis.DegenerateParabolic` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies and repairs**: Three discrepancies in `arXiv:2511.11288v1` (forward vs. backward Feller drift parameters in Equation (11), the Cox–Hobson asset vs. bubble sign in Equation (14), and the scope of `o(1 / v)` uniqueness when generalizing from HLW Equation (6) to general Heston Equation (2) under the Feller condition (5)) are accompanied by formal counterexamples and sharp repairs in Lean and documented in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2511_11288`)

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [`Papers/arxiv_2511_11288.lean`](Papers/arxiv_2511_11288/) | Umbrella re-exporting all five paper modules | All sections |
| [`FicheraBoundary.lean`](Papers/arxiv_2511_11288/FicheraBoundary.lean) | Heston/HLW non-divergence operators, Fichera drift/function, `Σ₀`–`Σ₃` partition, and Feller boundary iff | Section 1, Subsection 1.1, Section 2 |
| [`PowerDegenerateBubble.lean`](Papers/arxiv_2511_11288/PowerDegenerateBubble.lean) | Auxiliary HLW volatility PDE and bubble, forward/backward Feller reductions, Cox–Hobson (`α = 2`), and Boyko (`α = 3 / 2`) bubbles | Section 2, Subsection 3.3, Section 4 |
| [`PowerDegenerateRegimes.lean`](Papers/arxiv_2511_11288/PowerDegenerateRegimes.lean) | 3D HLW singular-bubble lift, `α : ℝ` / `0 ≤ α ≤ 1` / `α > 1` regime comparison, and `α = 3 / 2` Feller drift iff | Section 2, Subsection 3.3, Section 4 |
| [`LogSpotReduction.lean`](Papers/arxiv_2511_11288/LogSpotReduction.lean) | `x = ln S` transformation (Equation (9)), coefficient growth bounds, `S ↦ S⁻¹` symmetry, and class (10) | Subsections 3.1–3.2 |
| [`UniquenessClass.lean`](Papers/arxiv_2511_11288/UniquenessClass.lean) | `o(v^{-γ})` and `o(1 / v)` classes, Theorem 1 (Section 3, Subsection 3.4), general-Heston `o(1 / v)` counterexample, sharp repairs, and non-vacuity witness | Subsection 3.4, Section 4 |

### Supporting Library Modules (`DegenerateParabolic`)

- `PaperLib.Analysis.DegenerateParabolic.Fichera` — General `m`-dimensional non-divergence operators, Fichera vector and function, `Σ₀`–`Σ₃` partition, and planar space-time benchmarks.
- `PaperLib.Analysis.DegenerateParabolic.PowerDegenerate` — Power-degenerate CEV (`powerDegenerateOp`) and backward Feller (`backwardFellerOp`) operators, CEV-to-Feller reductions, Ekström–Tysk sublinear uniqueness, and Cox–Hobson solutions.
- `PaperLib.Analysis.DegenerateParabolic.TacklindWeight` — Täcklind weight functions (`IsTacklindFunction`), integral divergence grid, and log-radial growth class (`HasLogRadialTacklindGrowth`).
- `PaperLib.Analysis.DegenerateParabolic.TacklindUniqueness` — Compact-cylinder parabolic maximum principle and Kamynin–Khimchenko / Täcklind uniqueness on half-spaces.
- `PaperLib.Analysis.DegenerateParabolic.PowerDegenerateTacklind` — Specialization of half-space Täcklind uniqueness to `powerDegenerateOp` for `0 ≤ α ≤ 1`.

## Source-to-Lean Correspondence

| Compiled Source Item (`Boyko-Uniqueness_Heston.tex`) | Primary Lean Declarations (`Papers.arxiv_2511_11288.*`) |
| :--- | :--- |
| General Heston PDE (2), (3) (Section 1) | `hestonPricingOp`, `hestonDiffusionMatrix`, `hestonDriftVector`, `hestonReaction`, `ellipticParabolicOp_heston_eq_hestonPricingOp` |
| Fichera operator (4), function `H`, sets `Σ₀`–`Σ₃`, and Feller condition (5) (Subsection 1.1) | `ficheraVector_heston`, `ficheraFunction_heston`, `hestonTerminalFace_subset_ficheraSigma2`, `hestonInitialFace_subset_ficheraSigma1`, `hestonSpotZeroFace_subset_ficheraSigma0`, `hestonVolZeroFace_disjoint_ficheraDirichlet_iff`, `hestonFicheraDirichlet_eq_terminalFace_iff` |
| HLW pricing PDE (6) and boundary analysis (Section 2) | `hlwPricingOp`, `hlwPricingOp_eq_hestonPricingOp`, `hlw_fichera_boundary_classification` |
| Auxiliary volatility PDE (7), singular bubble (8), 3D lift (Section 2) | `hlwVolatilityOp`, `hlwSingularBubble`, `hlwVolatilityOp_hlwSingularBubble`, `tendsto_mul_hlwSingularBubble_nhdsGT_zero`, `hlwThreeDimBubble`, `hlwPricingOp_hlwThreeDimBubble`, `hlw_zero_terminal_nonuniqueness` |
| Log-spot PDE (9), coefficient bounds, generalized Täcklind class (10), `S → 0` equivalence (Subsections 3.1–3.2) | `hestonLogSpotOp`, `hlwLogSpotOp`, `hestonPricingOp_comp_log`, `hlwPricingOp_comp_log`, `hestonLogSpotMatrix_quadraticForm_le`, `hestonLogSpotDrift_entry_le`, `HasHestonTacklindGrowthOn`, `logSpotRadial_inv_spot`, `HasHestonTacklindGrowthOn.to_hasLogRadialTacklindGrowth_away` |
| Feller and CEV equations (11), (12), (13) (Subsection 3.3) | `forwardFellerDivOp`, `forwardFellerDivOp_eq_backwardFellerOp`, `hlwVolatilityOp_comp_fellerCoord`, `backwardFellerOp_two_zero_four_comp_hlwCoord`, `powerDegenerateOp_two_three_halves_comp_hlwCoord` |
| Subsection 3.3 regimes (items 1–3), Cox–Hobson example (14), Boyko bubble (15) (Subsection 3.3) | `powerDegenerate_sublinear_uniqueness_all_alpha`, `powerDegenerate_le_one_strictly_wider_than_sublinear`, `coxHobsonAsset_initial_ne_zero_and_sublinear_slope`, `coxHobson_alpha_two_sharpness`, `boykoThreeHalvesBubble`, `powerDegenerateOp_boykoThreeHalvesBubble`, `boyko_three_halves_sublinear_sharpness` |
| Theorem 1 (Section 3, Subsection 3.4) and Conclusion items 1–2 (Section 4) | `HasSubVolRpowGrowthOn`, `HasSubReciprocalVolGrowthOn`, `hlw_option_price_uniqueness`, `heston_option_price_uniqueness_of_sq_le`, `heston_feller_option_price_uniqueness_of_rpow`, `heston_feller_subreciprocal_counterexample`, `heston_main_theorem_nonvacuity` |
| Section 4 `α ≠ 3 / 2` Feller drift obstruction remark | `feller_obstruction_ne_three_halves`, `feller_three_halves_drift_discrepancy`, `powerDegenerate_three_regime_summary` |

## Formalization Notes

All notes below concern the compiled LaTeX source `Boyko-Uniqueness_Heston.tex` (`arXiv:2511.11288v1`, Ruslan R. Boyko, 2025-11-14). Each item is accompanied by a verified counterexample and a sharp repaired formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2511_11288`.

### 1. Forward vs. Backward Feller Drift Convention (Equation (11), Subsection 3.3)

- **Source location**: `Boyko-Uniqueness_Heston.tex`, lines 242–249 (Equation (11), Subsection 3.3, `arXiv:2511.11288v1`).
- **Discrepancy**:
  1. Equation (11) (line 243) writes the forward (divergence-form) Feller equation $u_t = (a x u)_{xx} - ((b x + c) u)_x$ (`forwardFellerDivOp`), which expands for spatially $C^2$ functions to $u_t = a x u_{xx} + (2a - c - bx) u_x - b u$ (`forwardFellerDivOp_eq_backwardFellerOp`). Setting $(a, b, c) = (2, 0, 4)$ in Equation (11) therefore yields $u_\tau = 2 x u_{xx}$, rather than the backward equation $\Pi_\tau = 2 x \Pi_{xx} + 4 \Pi_x$ (`backwardFellerOp 2 0 4`) displayed on line 247 (which equals `forwardFellerDivOp 2 0 0`).
  2. Line 249 also writes $c = 4 = \frac{3 - 2\alpha}{1 - \alpha}$ alongside $\alpha = \frac{1}{2}$: for the CEV transformation $x = (2 a (1 - \alpha)^2)^{-1} y^{2(1 - \alpha)}$ reducing $\Pi_\tau = a y^{2\alpha} \Pi_{yy}$ to the Feller equation, the backward Feller drift coefficient is $c_{\mathrm{bwd}}(\alpha) = \frac{1 - 2\alpha}{1 - \alpha}$ (which equals $4$ at $\alpha = \frac{3}{2}$ and $0$ at $\alpha = \frac{1}{2}$), whereas the forward divergence coefficient is $c_{\mathrm{fwd}}(\alpha) = 4 - c_{\mathrm{bwd}}(\alpha) = \frac{3 - 2\alpha}{1 - \alpha}$ (which equals $0$ at $\alpha = \frac{3}{2}$ and $4$ at $\alpha = \frac{1}{2}$).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2511_11288.forwardFellerDivOp_two_zero_four_ne_backwardFellerOp` evaluates both operators on $u(\tau, x) = x$, yielding $0 \ne -4$.
  - `Papers.arxiv_2511_11288.feller_three_halves_drift_discrepancy` and `Papers.arxiv_2511_11288.feller_obstruction_ne_three_halves` verify the exact forward/backward drift formulas at $\alpha = 1/2$ and $\alpha = 3/2$.
  - `Papers.arxiv_2511_11288.hlwVolatilityOp_comp_fellerCoord`, `Papers.arxiv_2511_11288.backwardFellerOp_two_zero_four_comp_hlwCoord`, `Papers.arxiv_2511_11288.powerDegenerateOp_two_three_halves_comp_hlwCoord`, and `DegenerateParabolic.powerDegenerateOp_comp_cevToFellerCoord` state the exact reductions using `backwardFellerOp`.

### 2. Asset vs. Bubble Formula in the $\alpha = 2$ Example (Equation (14), Subsection 3.3)

- **Source location**: `Boyko-Uniqueness_Heston.tex`, lines 279–282 (Equation (14); also lines 270, 273, 282, Subsection 3.3, `arXiv:2511.11288v1`).
- **Discrepancy**:
  1. Equation (14) (line 280) displays $\Pi_2(y, t) = y \bigl(1 - 2 \Phi(-1 / (\sigma y \sqrt{t}))\bigr)$ (`DegenerateParabolic.coxHobsonAsset`) as a nontrivial solution with zero initial data and linear growth at $+\infty$. In Cox–Hobson (2005), this expression is the fundamental asset price rather than the bubble: for $\sigma > 0$ and $y > 0$, $\Pi_2(y, t) \to y \ne 0$ as $t \to 0^+$ and $\Pi_2(y, t) / y \to 0$ as $y \to +\infty$ for every $t > 0$.
  2. Minor citation and boundary notation slips in Subsection 3.3: line 270 cites Theorem 4.8 of Ekström–Tysk [16] whereas line 282 refers to Theorem 4.3 of [16], and line 273 refers to the initial condition $\Pi(x, 0) = g(x)$ as a terminal condition in Equation (7).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2511_11288.coxHobsonAsset_initial_ne_zero_and_sublinear_slope` verifies both $\Pi_2(y, t) \to y \ne 0$ as $t \to 0^+$ and $\Pi_2(y, t) / y \to 0$ as $y \to +\infty$ for `coxHobsonAsset`.
  - `DegenerateParabolic.coxHobsonBubble` ($B(y, t) = y - \Pi_2(y, t) = 2 y \Phi(-1 / (\sigma y \sqrt{t}))$) and `Papers.arxiv_2511_11288.coxHobson_alpha_two_sharpness` formalize the complementary Cox–Hobson bubble, proving joint continuity with $B(y, 0) = 0$, classical PDE satisfaction for `powerDegenerateOp (σ ^ 2 / 2) 2`, and exact linear growth $B(y, t) / y \to 1$ as $y \to +\infty$.

### 3. Generalizing $o(1/v)$ Uniqueness Beyond the HLW Specialization (Theorem 1, Subsection 3.4 & Section 4)

- **Source location**: `Boyko-Uniqueness_Heston.tex`, lines 299–301 (Theorem 1 in Section 3, Subsection 3.4, referencing Equations (6) and (5)) and line 308 (Section 4, Conclusion item 1, `arXiv:2511.11288v1`).
- **Discrepancy**:
  - Theorem 1 (Section 3, Subsection 3.4) holds verbatim for the HLW Equation (6) (where $\kappa \theta = \sigma^2 > \sigma^2 / 2$), formalized as `Papers.arxiv_2511_11288.hlw_option_price_uniqueness`.
  - However, the theorem's invocation of the Feller condition (5) ($\kappa \theta \ge \sigma^2 / 2$) and Conclusion item 1's general statement for the Heston model suggest that $o(1 / v)$ as $v \to 0^+$ characterizes the uniqueness class for general Heston Equation (2) whenever Equation (5) holds. When $\sigma^2 / 2 \le \kappa \theta < \sigma^2$, this is false: the near-zero behavior admits nontrivial solutions of order $v^{-(2\kappa\theta/\sigma^2 - 1)}$ (for instance $O(v^{-1/2}) = o(1/v)$ when $\kappa\theta = \frac{3}{4}\sigma^2$).
- **Lean counterexample & repairs**:
  - `Papers.arxiv_2511_11288.heston_feller_subreciprocal_counterexample` proves that $o(1 / v)$ uniqueness in `HasHestonTacklindGrowthOn` fails for general Heston Equation (2) under strict Feller $\sigma^2 / 2 < \kappa \theta$, witnessed by `0` versus `Papers.arxiv_2511_11288.fellerThreeQuarterBubble` at $(r, q, \kappa, \theta, \sigma, \rho, \lambda, T) = (0, 0, 1, 3/4, 1, 0, 0, 1)$.
  - `Papers.arxiv_2511_11288.heston_option_price_uniqueness_of_sq_le` establishes $o(1 / v)$ uniqueness for general Heston under the sharp threshold $\sigma^2 \le \kappa \theta$.
  - `Papers.arxiv_2511_11288.heston_feller_option_price_uniqueness_of_rpow` establishes sharp general-Heston uniqueness under strict Feller $\sigma^2 / 2 < \kappa \theta$ in the class `HasSubVolRpowGrowthOn · T γ` ($o(v^{-\gamma})$ as $v \to 0^+$) for $0 < \gamma \le 2 \kappa \theta / \sigma^2 - 1$.
