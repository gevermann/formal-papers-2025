# Formalization of `arXiv:2501.07379v3`

Lean 4 (`v4.36.0`, `module` system) formalization of the preprint *Eco-evolutionary dynamics of a trait-structured predator-prey model* (compiled TeX title: *Eco-evolutionary dynamics of trait-structured, sexually reproducing interacting populations with time-dependent birth and mortality rates*), `arXiv:2501.07379v3`, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg.

All declarations live in `namespace Papers.arxiv_2501_07379` inside `Papers/arxiv_2501_07379/` and [`Papers/arxiv_2501_07379.lean`](Papers/arxiv_2501_07379/), proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

## Formalization Notes

Source checked: `SubmittedManuscript.tex` (`arXiv:2501.07379v3`).

Items 1–5 below document repairable literal statement discrepancies in `SubmittedManuscript.tex`, each accompanied by an explicit, `sorry`-free counterexample proved under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2501_07379/Counterexamples.lean), with the repaired formulations used throughout `Papers.arxiv_2501_07379`. Item 6 documents the constant and hypothesis alignment between Proposition 1 and Lemma 1.

---

### 1. Gaussian Normalization Prefactor in Eq. (8)

- **Source location**: `SubmittedManuscript.tex`, Section 2.1, Eq. (8) (compare Section 3.4, Eq. (36), where the auxiliary profile $\bar{g}_\varepsilon(x, t)$ already carries the normalized prefactor $(2\pi \varepsilon^2)^{-1/2}$).
- **Literal source claim**: Eq. (8) defines the approximating Gaussian profile $g_\varepsilon(x, t)$ with prefactor $(2\pi \varepsilon)^{-1/2}$ multiplying $\exp(-(x - \bar{Z}_\varepsilon(t))^2 / (2\varepsilon^2))$.
- **Note**: For any $\varepsilon > 0$ with $\varepsilon \neq 1$, this literal function integrates over $\mathbb{R}$ to $\sqrt{\varepsilon} \neq 1$, so it is not a probability density and does not define a probability measure for $W_1(q_\varepsilon(t), g_\varepsilon(t))$ against the unit-mass trait distribution $q_\varepsilon$. (By contrast, $\bar{g}_\varepsilon(x, t)$ in Eq. (36) already uses the normalized prefactor $(2\pi \varepsilon^2)^{-1/2}$.)
- **Counterexamples**: [`Papers.arxiv_2501_07379.integral_literalApproxGaussianDens_eq_sqrt`](Papers/arxiv_2501_07379/Counterexamples.lean), [`integral_literalApproxGaussianDens_ne_one`](Papers/arxiv_2501_07379/Counterexamples.lean), and [`integral_literalApproxGaussianDens_ne_approxGaussianDens`](Papers/arxiv_2501_07379/Counterexamples.lean) (using [`literalApproxGaussianDens`](Papers/arxiv_2501_07379/Defs.lean)).
- **Formalization**: Use standard deviation $\varepsilon$ (variance $\varepsilon^2$), giving the normalized prefactor $(2\pi \varepsilon^2)^{-1/2} = (\varepsilon \sqrt{2\pi})^{-1}$ (`approxGaussianDens` and `approxGaussianMeasure` via `ProbabilityTheory.gaussianReal z ⟨ε ^ 2, sq_nonneg ε⟩`), matching Eq. (36).

---

### 2. Higher-Order Even-Moment Dissipation Factor in `(H4)`, `(A5)`, and Eq. (26)

- **Source locations**: `SubmittedManuscript.tex`, Section 2.1 `(H4)`, Section 2.2 `(A5)`, and Section 3.3, Eq. (26).
- **Literal source claim**: The identity immediately preceding Eq. (26) in Section 3.3 correctly computes the leading term in $\int (x - M_{\varepsilon,1})^{2k} \tilde{T}_\varepsilon[q_\varepsilon]\,dx$ as $\frac{2}{4^k} M_{\varepsilon,2k}^c$ (matching $1 - \frac{2}{4} = \frac{1}{2}$ at $k = 1$ in Section 3.2), yet Eq. (26), `(H4)`, and `(A5)` subtract $\frac{1}{4^k}$ instead of $\frac{2}{4^k}$, writing the dissipation condition as
  $$r_L\left(1 - \frac{1}{4^{k_0}}\right) - \max_{(x,t)\in[-L,L]\times[0,\infty)} m_\varepsilon(x,t) := \eta > 0.$$
- **Note**: For every $k \ge 1$, the true sexual-reproduction remainder satisfies $(1 - 2/4^k) M_{\varepsilon,2k}^c < (1 - 1/4^k) M_{\varepsilon,2k}^c$, and at $k_0 = 1$ the literal inequality permits a strictly negative true dissipation margin while the literal margin remains positive.
- **Counterexamples**: [`Papers.arxiv_2501_07379.counterexample_literal_dissipation_factor`](Papers/arxiv_2501_07379/Counterexamples.lean) (evaluated on an exact stationary Gaussian classical solution) and [`Papers.arxiv_2501_07379.counterexample_h4_dissipation_sign_reversal`](Papers/arxiv_2501_07379/Counterexamples.lean) (exhibiting sign reversal at $k_0 = 1$).
- **Formalization**: Replace $(1 - 1/4^{k_0})$ with $(1 - 2/4^{k_0})$ in `IsInitiallyConcentrated` (`(H4)`) and `HasPredatorPreyInitialConcentration` (`(A5)`), together with moment-order compatibility `p + 4 ≤ 2 * k₀` for `(H4)` and `2 * p + 4 ≤ 2 * k₀` (`1 < k₀`) for `(A5)` so intermediate moments $M_{\varepsilon,2+p}^{|c|}$ and $M_{\varepsilon,4+p}^c$ interpolate cleanly between $2$ and $2k_0$.

---

### 3. Theorem 1 (Eqs. (12)–(13)) Limiting Population Formula and Omitted Hypotheses

- **Source locations**: `SubmittedManuscript.tex`, Section 2.1, Theorem 1 (Eqs. (12)–(13)) and `(H5)`.
- **Literal source claims**:
  1. Eq. (13) in Theorem 1(ii) states the limiting population formula $\rho(t) = (r_0(t) - m_0(\bar{Z}_0(t), t)) / \kappa$.
  2. Theorem 1 lists only `(H1)–(H5)` in part (i) and `(H6)–(H8)` in part (ii), omitting `(H0)`, `(H7)`, and `(H9)`.
  3. Typographical slips in `(H5)` (writes $M_{\varepsilon,1}(0) = x_0 + O(\varepsilon) > 0$ for $x_0 \in (-L, L)$, which is incompatible with $x_0 \le 0$) and Theorem 1(i) (writes $r_0(x, t)$ instead of $r_0(t)$).
- **Discrepancies**:
  1. When the limiting optimal trait $X_0(t)$ is non-zero, $\tilde{m}_\varepsilon(x, t) = m_\varepsilon(x - X_\varepsilon(t), t)$ concentrates around $\bar{Z}_0(t) - X_0(t)$, not $\bar{Z}_0(t)$. Thus Eq. (13) differs from the true limit by $(m_0(\bar{Z}_0(t), t) - m_0(\bar{Z}_0(t) - X_0(t), t))/\kappa$, which stays bounded away from $0$ uniformly as $\varepsilon \to 0^+$.
  2. Without `(H9)` (`HasUniformLagMargin`), hypotheses `(H0)–(H3)` and `(H7)` do not prevent $|\bar{Z}_0(t) - X_0(t)|$ from leaving $(-L, L)$.
- **Counterexamples**: [`Papers.arxiv_2501_07379.counterexample_literal_as_rho_formula`](Papers/arxiv_2501_07379/Counterexamples.lean) (explicit moving-optimum system satisfying `(H0)–(H9)` where the literal Eq. (13) formula differs from the true limit by at least $1/40$ on $[2, \infty)$) and [`Papers.arxiv_2501_07379.counterexample_lag_escapes_without_H9`](Papers/arxiv_2501_07379/Counterexamples.lean) (lag exceeding $L = 1$ at $t = 1$ without `(H9)`).
- **Formalization**: Use `singleSpeciesLimitPop` $\rho(t) = (r_0(t) - m_0(\bar{Z}_0(t) - X_0(t), t)) / \kappa$, require `(H0)–(H9)` explicitly (dropping `> 0` in `(H5)`), and include quantitative $O(\varepsilon)$ convergence rates and bounded $\rho'(t)$ in `HasSingleSpeciesLimitConvergence` (`SingleSpeciesMain.lean`).

---

### 4. Lemma 2 Two-Sided Derivative Hypothesis and Decay Exponent

- **Source locations**: `SubmittedManuscript.tex`, Section 4, Lemma 2 and its proof.
- **Literal source claims**:
  1. Part (a) assumes only the one-sided upper bound $H'_\varepsilon(t) < C_H$, while the proof uses the two-sided bound $|H_\varepsilon(s) - H_\varepsilon(t)| \le C_H \varepsilon^\beta$.
  2. Part (b) states the one-sided decay estimate $\dot{y}_\varepsilon(t) \le C_1 + \varepsilon^{-1} C_2 \exp(-\frac{H_L}{2\varepsilon^2} t)$, omitting $\alpha_L$ from the exponent after dropping $\alpha_\varepsilon(t)$ when differentiating $\varepsilon^2 \dot{y}_\varepsilon = \alpha_\varepsilon(t)(H_\varepsilon(t) - y_\varepsilon)y_\varepsilon$.
- **Note**: With only a one-sided upper bound on $H'_\varepsilon$, a rapidly decreasing $H_\varepsilon(t) = 1 + \exp(-t/\varepsilon^3)$ violates $O(\varepsilon)$ tracking of $y_\varepsilon$; and when $\alpha_\varepsilon < 1$ (e.g. $\alpha_\varepsilon = 1/8$), the decay rate of $\dot{y}_\varepsilon$ is governed by $\alpha_L H_L / (2\varepsilon^2)$, not $H_L / (2\varepsilon^2)$.
- **Counterexamples**: [`Papers.arxiv_2501_07379.counterexample_kpp_one_sided_deriv`](Papers/arxiv_2501_07379/Counterexamples.lean) and [`Papers.arxiv_2501_07379.counterexample_kpp_decay_exponent`](Papers/arxiv_2501_07379/Counterexamples.lean).
- **Formalization**: Require two-sided $|H'_\varepsilon(t)| \le C_H$ in part (a) (`kpp_abs_sub_le_mul_eps_on_Ici`) and establish the two-sided derivative estimate $|\dot{y}_\varepsilon(t)| \le C_1 + C_2 \varepsilon^{-1} \exp(-(\alpha_L H_L / (2\varepsilon^2)) t)$ in part (b) (`kpp_abs_deriv_le_on_Ici` in `KPPLemma.lean`), used in predator-prey Steps 4–5 with $\gamma = \alpha_L H_L / 2$.

---

### 5. Predator-Prey Growth Rate `G(x, I)`, `(A2)` Stability, and Theorem 2 Typos

- **Source locations**: `SubmittedManuscript.tex`, Section 2.2 (Eqs. (14)–(18), `(A1)–(A2)`, Theorem 2) and Section 4.
- **Literal source claims**:
  1. With $F(x, I, C) := \frac{f(x) C}{(1 + h C I)^2}$ (Section 2.2, following Eq. (14)), the definitions of $I(x)$ and $G(x, I)$ in Section 2.2, Theorem 2, and Section 4 write $G(x, I) = r_1 - (F(x, I, f(x))^2 + \kappa_1 - \delta(x)) I$, squaring $F$ instead of evaluating $F(x, I, f(x)) = \frac{f(x)^2}{(1 + h f(x) I)^2}$ (compare the PDE in Eq. (4) and the cubic-degree discussion in Section 4).
  2. Assumption `(A2)` states only partial spatial convexity $\partial_{xx} F(x, I(x), f(x)) - \partial_{xx}\delta(x) > A_0 > 0$, yet Section 4 invokes `(A2)` to deduce global attractivity and $O(\varepsilon^{1-\delta})$ stability of $x^*$ for the autonomous ODE $\dot{\bar{Z}}_0 = -\Phi(\bar{Z}_0)$, where $\Phi(x) = (\partial_x F(x, I(x), f(x)) - \delta'(x)) I(x)$ differentiates also through $I(x)$ and $f(x)$.
  3. Typographical slips in Section 2.2 and Theorem 2: the display for $m_0(x,t)$ writes $x_m(\rho_{1,\varepsilon}(t), \bar{F}[q_{1,\varepsilon}](t))$ instead of $x_m(\rho_1(t), f(\bar{Z}_0(t)))$, Theorem 2 writes $\bar{Z}_0(t) = x_0$ instead of $\bar{Z}_0(0) = x_0$, and Theorem 2 writes $\kappa + 1$ instead of $\kappa_1$.
- **Counterexamples**: [`Papers.arxiv_2501_07379.counterexample_literal_preyGrowthRate_mismatch`](Papers/arxiv_2501_07379/Counterexamples.lean) (exact stationary predator-prey solution where `preyGrowthRate` vanishes while `literalPreyGrowthRate` is $3/16 \neq 0$) and [`Papers.arxiv_2501_07379.counterexample_A2_unstable_equilibrium`](Papers/arxiv_2501_07379/Counterexamples.lean) (an explicit $C^3$ predator-prey system satisfying `(A0)`, `(A1)`, and both box and diagonal `(A2)` spatial convexity around $x^* = 0$ whose effective gradient satisfies $\Phi'(0) < 0$, repelling trajectories away from $x^*$).
- **Formalization**: Evaluate `preyGrowthRate` with unsquared `F(x, I, f x)`, assume box spatial convexity (`A₀`) together with total-derivative effective fitness stability `Φ'(x) ≥ A_Φ > 0` in `HasPredatorPreyConvexity` (`PredatorPreySteps.lean`), require `0 < r_M < L₁` basin initial bounds matching `HasPredatorPreyInitialConcentration`, and formalize the corrected limiting formulas in `PredatorPreyMain.lean`.

---

### 6. Proposition 1 Moment-Envelope Constants and $\eta \le r_L / 2$

- **Source locations**: `SubmittedManuscript.tex`, Section 3, Proposition 1 (Eqs. (19)–(21)) and Section 3.4, Lemma 1 (Eqs. (27)–(29), Eqs. (31)–(35)).
- **Literal source claim**: Proposition 1 states $H_{2,\varepsilon}(t) \le 2$ and eventually $H_{1,\varepsilon}(t) \le 2\varepsilon^{1-\delta}$ for sufficiently large $t$, whereas Lemma 1 (which proves Proposition 1 via the Banach fixed-point construction in Eq. (35) on the ball $\{h : \max |h| \le 3\}$ with $H_{2,\varepsilon}(0) = 2$) establishes $H_{2,\varepsilon}(t) \le 3$ and $H_{1,\varepsilon}(t) \le 3\varepsilon^{1-\delta}$ for sufficiently large $t$. In addition, the proof of Lemma 1 assumes $\eta < r_L / 2$ "without loss of generality" when passing from Eq. (30) to Eq. (31).
- **Formalization**: [`Papers.arxiv_2501_07379.proposition_moment_estimates`](Papers/arxiv_2501_07379/HigherMomentBounds.lean) proves the bounds $H_{2,\varepsilon}(t) \le 3$ and $H_{1,\varepsilon}(t) \le 3\varepsilon^{1-\delta}$ for sufficiently large $t$ (matching Lemma 1 and `rawBootstrapH2` / `rawBootstrapH1`, repairing the literal `2` in Proposition 1), and explicitly assumes $\eta \le r_L / 2$ (along with `(H0)`).

## Source & Attribution

- **Title**: *Eco-evolutionary dynamics of a trait-structured predator-prey model*
- **Author(s)**: Manh Hong Duong, Fabian Spill, Blaine van Rensburg
- **Copyright**: Copyright © 2026 Manh Hong Duong, Fabian Spill, Blaine van Rensburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07379 (`arXiv:2501.07379v3`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified scope**: All analytical definitions, hypotheses `(H0)–(H9)` and `(A0)–(A5)`, the fast-timescale logistic lemma (Lemma 2), single-species moment equations, Lemma 1 (Eqs. (27)–(29)), Proposition 1 (Eqs. (19)–(21)), Theorem 1 (Eqs. (12)–(13)), reduced predator-prey Steps 1–6, Theorem 2 (Eq. (18)), global classical PDE existence and uniqueness (`GlobalExistence.lean`), and non-degenerate non-vacuity witnesses (`singleSpecies_nonvacuity_witness`, `predatorPrey_nonvacuity_witness`) are formalized and verified under **standard Lean axioms**.
- **Statement repairs**: Five statement discrepancies in `SubmittedManuscript.tex` are refutably demonstrated on genuine analytic solutions in [`Counterexamples.lean`](Papers/arxiv_2501_07379/Counterexamples.lean) and documented alongside the Proposition 1 constant/hypothesis alignment in [Formalization Notes](#formalization-notes), with sharp amended formulations proved throughout the downstream pipeline.
- **Technical hypothesis refinements**:
  - **Proposition 1 envelope constants and $\eta \le r_L / 2$**: `proposition_moment_estimates` proves $H_{2,\varepsilon}(t) \le 3$ and $H_{1,\varepsilon}(t) \le 3\varepsilon^{1-\delta}$ (matching Lemma 1, repairing the literal `2` in Proposition 1) and explicitly assumes $\eta \le r_L / 2$.
  - **Exponential tail bounds (`(H4)` / `(A5)`)**: `C₂` and `β₀` in `IsInitiallyConcentrated` and `HasPredatorPreyInitialConcentration` are indexed by `ε` so localized `O(ε)` Gaussian initial densities satisfy the tail condition for every `ε > 0`, and moment orders satisfy `p + 4 ≤ 2 * k₀` (single species) and `2 * p + 4 ≤ 2 * k₀`, `1 < k₀` (predator-prey).
  - **Quantitative single-species limit (`(H8)` in `HasSingleSpeciesLimitConvergence`)**: Quantitative $O(\varepsilon^{1-\delta})$ convergence of total population size on $[\varepsilon^\beta, \infty)$ is proved under explicit $O(\varepsilon)$ convergence of `(r_ε, m_ε, ∂_x m_ε, X_ε) → (r₀, m₀, ∂_x m₀, X₀)` together with a uniform Lipschitz derivative bound `|ρ'(t)| ≤ C_ρ` and interior lag `|Z₀(t) - X₀(t)| < L`.
  - **Predator-prey `(A4)` and local basin**: `HasPredatorPreyPolyGrowth` enforces the order-`(p - 1)` third-derivative polynomial bound directly on `f` and `δ` used in Step 1 of Section 4 of `SubmittedManuscript.tex`, and `HasPredatorPreyInitialConcentration` requires the initial trait `x₀` to lie inside an `r_M < L₁` dissipation sub-ball around `x_star`.
- **Unformalized sections**:
  - The full two-timescale coupled predator-prey system (Eq. (3) of `SubmittedManuscript.tex`, Section 1.2), which the authors explicitly defer to future work.
  - Section 5 of `SubmittedManuscript.tex` (numerical simulations): empirical MATLAB finite-difference / `trapz` simulations and numerical plots (`ScaledDistribution{Intial,Final}_eps0p{1,2}.pdf`, `MeanTrait_eps0p{1,2}.pdf`, `Rho_eps0p{1,2}.pdf`); note that Section 5 takes locally `C³` piecewise test rates rather than globally `C³` rates.
  - Section 6 of `SubmittedManuscript.tex` (Conclusion): prose discussion and outlook.

## Canonical Upstream Carriers

- **Wasserstein optimal transport**: `TauCeti.wassersteinEDist`, `TauCeti.IsCoupling`, `TauCeti.HasFiniteMoment`, `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`, `TauCeti.wassersteinEDist_one_eq_iSup`, `TauCeti.wassersteinEDist_conv_left_le`, `TauCeti.wassersteinEDist_map_add_right_eq_enorm`.
- **Gaussian measures & exponential integral decay**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianPDFReal`, `TauCeti.MeasureTheory.Integral.Exp.Decay`, `TauCeti.Analysis.MeanInequalities`.
- **Finite measures & compact-open topology**: `MeasureTheory.FiniteMeasure`, `C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)`.
- **Contractions & ODE estimates**: `ContractingWith`, `gronwallBound`, `ODE.exists_hasDerivAt_eq_of_isPicardLindelof`.

## Source-to-Lean Correspondence

| Compiled Source Item (`SubmittedManuscript.tex`) | Lean 4 Declaration (`Papers.arxiv_2501_07379`) | Module | Notes |
|---|---|---|---|
| Single-species PDE, Eqs. (1)–(2) (Section 1.2) | `offspringKernel`, `reproductionOp`, `infinitesimalOp`, `IsSingleSpeciesSolution` | `Defs.lean` | Classical PDE solution with exponential spatial decay |
| Predator-prey reduced PDE, Eq. (4) (Section 1.2) | `predationFactor`, `predatorPreyMortality`, `IsPredatorPreySolution` | `Defs.lean` | Equivalence via `isPredatorPreySolution_iff_isSingleSpeciesSolution` |
| Trait distribution & moments, Eqs. (5) and (7a)–(7b) (Section 2.1) | `popSize`, `traitDist`, `meanTrait`, `centralMoment`, `absCentralMoment`, `traitAverage` | `Defs.lean` | Measurable/integrable moment calculus |
| Assumptions `(H0)–(H6)` (Section 2.1) | `HasMortalityRegularity`, `IsMortalityNonneg`, `IsMortalityLocallyConvex`, `IsBirthDominating`, `HasThirdDerivPolyGrowth`, `IsInitiallyConcentrated`, `HasInitialMeanNearLimit`, `HasBoundedInitialMass` | `Defs.lean` | `(H4)` repaired with `1 - 2 / 4 ^ k₀`, `p + 4 ≤ 2 * k₀`, per-`ε` `(C₂, β₀)` |
| Approximating Gaussian, Eq. (8) (Section 2.1) and Eq. (36) (Section 3.4) | `approxGaussianDens`, `approxGaussianMeasure` (literal Eq. (8): `literalApproxGaussianDens`) | `Defs.lean` | Repaired prefactor `(2π ε²)^(-1/2)` in Eq. (8), matching Eq. (36) (`Counterexamples.lean`) |
| Approximate & limiting mean-trait ODEs, Eqs. (9)–(10) (Section 2.1) | `IsApproxMeanTrait`, `IsLimitingMeanTrait` | `Defs.lean` | Global uniqueness, existence, lag barrier & contraction (`MeanTraitODE.lean`) |
| Assumptions `(H7)–(H9)` (Section 2.1) | `HasControlledOptimumDrift`, `HasSingleSpeciesLimitConvergence`, `HasUniformLagMargin` | `Defs.lean`, `SingleSpeciesMain.lean` | Quantitative `(H8)` rates & bounded `ρ'` |
| `T_ε` and Gaussian `W₂` contraction (Sections 3.2–3.4) | `reproductionMeasure`, `wassersteinEDist_reproductionMeasure_le`, `reproductionMeasure_approxGaussianMeasure` | `ReproductionMoments.lean`, `WassersteinContraction.lean`, `GaussianWasserstein.lean` | `1 / √2` `W₂` contraction + Gaussian `W₁` transport bounds |
| Theorem 1(i), Eq. (12) (Section 2.1) | `theorem_singleSpecies_wasserstein` | `SingleSpeciesMain.lean` | Full `(H0)–(H9)` hypotheses |
| Theorem 1(ii), Eq. (13) (Section 2.1) | `singleSpeciesLimitPop`, `theorem_singleSpecies_population_rate`, `theorem_singleSpecies_measure_convergence` | `SingleSpeciesMain.lean` | Repaired `m₀(Z₀(t) - X₀(t), t)` formula; convergence in `C((0, ∞), FiniteMeasure ℝ)` |
| Single-species non-vacuity | `singleSpecies_nonvacuity_witness` | `SingleSpeciesMain.lean` | Concrete moving-optimum global classical solution witness |
| Predator-prey form & `F, G`, Eqs. (14)–(16) (Section 2.2) | `preyGrowthRate`, `HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium` | `Defs.lean`, `PredatorPreySteps.lean` | Unsquared `F` in `G(x, I)` (`literalPreyGrowthRate` in `Counterexamples.lean`) |
| Assumptions `(A0)–(A4)` (Section 2.2) | `HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`, `HasPredatorPreyInitialData`, `HasPredatorPreyPolyGrowth` | `PredatorPreySteps.lean` | `(A2)` includes total-derivative `Φ' ≥ A_Φ > 0`; `(A4)` includes 3rd-deriv growth |
| Shifted `X_ε, m_ε, X₀, m₀, \bar{Z}_0`, Eq. (17) (Section 2.2) | `predatorPreyOptTrait`, `predatorPreyLimitOptTrait`, `predatorPreyLimitMort`, `IsLimitingPredatorPreyTrait` | `PredatorPreyBootstrap.lean`, `PredatorPreyMain.lean` | Corrected `x_m(ρ₁(t), f(Z₀(t)))` and `Z₀(0) = x₀` |
| Assumption `(A5)` (Section 2.2) | `HasPredatorPreyInitialConcentration` | `PredatorPreyGlobal.lean` | Repaired `1 - 2 / 4 ^ k₀`, `2 * p + 4 ≤ 2 * k₀`, `r_M < L₁` |
| Theorem 2, Eq. (18) (Section 2.2) | `theorem_predatorPrey_wasserstein`, `theorem_predatorPrey_population_rate`, `theorem_predatorPrey_measure_convergence`, `theorem_predatorPrey_main` | `PredatorPreyMain.lean` | `O(ε^(1-θ))` population & `W₁` bounds, compact-open measure limit |
| Predator-prey non-vacuity | `predatorPrey_nonvacuity_witness` | `PredatorPreyWitness.lean` | Concrete `C³` solution family (`deriv f 0 ≠ 0`, `deriv δ 0 ≠ 0`, `Z₀ 1 ≠ Z₀ 0`) |
| Proposition 1, Eqs. (19)–(21) (Section 3) | `proposition_moment_estimates` | `HigherMomentBounds.lean` | Global-in-time moment & mean-trait closeness; proves `H₂ ≤ 3`, `H₁ ≤ 3 ε^(1-δ)` (matching Lemma 1) and assumes `η ≤ r_L / 2` |
| Shifted moments & `F₁, F₂, F_{2k}`, Eqs. (22)–(26) (Sections 3.1–3.3) | `shiftedMomentODE`, `firstMomentRem`, `secondMomentRem`, `higherMomentRem` | `MomentEquations.lean`, `ShiftedMoments.lean`, `FirstMomentBounds.lean`, `SecondMomentBounds.lean`, `HigherMomentBounds.lean` | Leibniz time differentiation & polynomial-growth bounds |
| Fixed-point `H̄`, Eq. (35), & Lemma 1, Eqs. (27)–(29) (Section 3.4) | `rawBootstrapH1`, `rawBootstrapH2`, `lemma_finite_exit_time_strict_bootstrap`, `global_of_continuousOn_strict_bootstrap` | `BootstrapFixedPoint.lean`, `HigherMomentBounds.lean` | Banach fixed point + topological exit-time continuation (`T_ε = ∞`) |
| Lemma 2 (Section 4) | `kpp_abs_sub_le_mul_eps_on_Ici`, `kpp_abs_deriv_le_on_Ici`, `perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init_global` | `KPPLemma.lean` | Two-sided `H'_ε`, `α_L H_L / (2ε²)` decay rate, `O(ε^(1-δ))` perturbed variant |
| Predator-prey Steps 1–6 (Section 4) | `abs_traitAverage_*`, `abs_deriv_traitAverage_*`, `popSize_sub_preyEquil_*`, `abs_deriv_predatorPreyOptTrait_le`, `predatorPrey_global_bootstrap` | `PredatorPreySteps.lean`, `PredatorPreyMoments.lean`, `PredatorPreyBootstrap.lean`, `PredatorPreyGlobal.lean` | Taylor closure, Duhamel KPP tracking, `f̄/ρ₁/X_ε` derivatives, global bootstrap |
| Global PDE existence & uniqueness (standing well-posedness) | `exists_isSingleSpeciesSolution_of_bounded_mortality`, `isSingleSpeciesSolution_unique_of_bounded_mortality`, `exists_isPredatorPreySolution_of_bounded_rates`, `isPredatorPreySolution_unique_of_bounded_rates` | `WellPosedness.lean`, `GlobalExistence.lean` | Truncated Duhamel contraction + continuity bootstrap on `ℝ × [0, ∞)` |
| Statement-discrepancy counterexamples ([Formalization Notes](#formalization-notes) items 1–5) | `integral_literalApproxGaussianDens_ne_one`, `counterexample_literal_dissipation_factor`, `counterexample_h4_dissipation_sign_reversal`, `counterexample_literal_as_rho_formula`, `counterexample_lag_escapes_without_H9`, `counterexample_kpp_one_sided_deriv`, `counterexample_kpp_decay_exponent`, `counterexample_literal_preyGrowthRate_mismatch`, `counterexample_A2_unstable_equilibrium` | `Counterexamples.lean` | Explicit classical counterexamples under standard Lean axioms |

## Module Inventory

| Module | Summary |
|---|---|
| [`Papers/arxiv_2501_07379.lean`](Papers/arxiv_2501_07379/) | Root umbrella exporting all 25 leaf modules |
| [`Defs.lean`](Papers/arxiv_2501_07379/Defs.lean) | Core operators (`offspringKernel`, `reproductionOp`, `infinitesimalOp`), Gaussian densities/measures, PDE solution predicates, and single-species/predator-prey hypotheses |
| [`ReproductionMoments.lean`](Papers/arxiv_2501_07379/ReproductionMoments.lean) | Even Gaussian kernel moments, exponential-tail reproduction integrability, and exact `2 * k`-th moment identity for `reproductionOp` |
| [`MortalityInterpolations.lean`](Papers/arxiv_2501_07379/MortalityInterpolations.lean) | Interpolation of `absCentralMoment`, `Taylor` growth bounds for `m`, and explicit bounds on `m(x, t)` and `deriv (fun w ↦ m w t) x` |
| [`GaussianInitialData.lean`](Papers/arxiv_2501_07379/GaussianInitialData.lean) | Exact moments, `L²` density bounds, and verification of `(H4)`/`(A5)` moment concentration for `approxGaussianDens` |
| [`GaussianWasserstein.lean`](Papers/arxiv_2501_07379/GaussianWasserstein.lean) | `W_p` identities and `W₁`/`W₂` upper bounds for `approxGaussianMeasure` and `traitMeasure` via `TauCeti.wassersteinEDist` |
| [`WassersteinContraction.lean`](Papers/arxiv_2501_07379/WassersteinContraction.lean) | `reproductionMeasure` pushforward convolution law, `1 / √2` `W₂` contraction, and `W₁` duality inequality |
| [`MeasureConvergence.lean`](Papers/arxiv_2501_07379/MeasureConvergence.lean) | Continuity of `popMeasureCurve` and compact-open convergence criteria in `C((0, ∞), FiniteMeasure ℝ)` |
| [`KPPLemma.lean`](Papers/arxiv_2501_07379/KPPLemma.lean) | Fast-timescale logistic comparison, Duhamel inversion, `O(ε)` and `O(ε^(1-δ))` tracking, and two-sided derivative decay (Lemma 2) |
| [`MeanTraitODE.lean`](Papers/arxiv_2501_07379/MeanTraitODE.lean) | Existence, uniqueness, uniform lag invariance, and dissipative contraction for `IsApproxMeanTrait` and `IsLimitingMeanTrait` |
| [`MomentEquations.lean`](Papers/arxiv_2501_07379/MomentEquations.lean) | Leibniz time differentiation for `popSize`, `meanTrait`, `shiftedMean`, `centralMoment`, and `traitAverage` |
| [`ShiftedMoments.lean`](Papers/arxiv_2501_07379/ShiftedMoments.lean) | Exact shifted moment ODEs, `F₁`, `F₂`, and exponential-tail vanishing of boundary terms |
| [`FirstMomentBounds.lean`](Papers/arxiv_2501_07379/FirstMomentBounds.lean) | Section 3.1 bounds on `|F₁|` and Duhamel convergence estimates for `meanTrait - approxMeanTrait` |
| [`SecondMomentBounds.lean`](Papers/arxiv_2501_07379/SecondMomentBounds.lean) | Section 3.2 bounds on `|F₂|` and Duhamel estimates for `centralMoment 2 - ε^2` |
| [`BootstrapFixedPoint.lean`](Papers/arxiv_2501_07379/BootstrapFixedPoint.lean) | Banach contraction fixed point for `H̄` (Eq. (35)) and topological continuation principle `T_ε = ∞` |
| [`HigherMomentBounds.lean`](Papers/arxiv_2501_07379/HigherMomentBounds.lean) | Section 3.3 `2 * k`-th central moment ODE, Lemma 1 (`lemma_finite_exit_time_strict_bootstrap`), and Proposition 1 (`proposition_moment_estimates`) |
| [`WellPosedness.lean`](Papers/arxiv_2501_07379/WellPosedness.lean) | Truncated weighted Duhamel contraction on `[0, T]`, `IsDampingRate`, and local uniqueness |
| [`GlobalExistence.lean`](Papers/arxiv_2501_07379/GlobalExistence.lean) | Global classical existence and uniqueness on `ℝ × [0, ∞)` for both PDE models |
| [`SingleSpeciesMain.lean`](Papers/arxiv_2501_07379/SingleSpeciesMain.lean) | Reproduction duality, Theorem 1 (`theorem_singleSpecies_wasserstein`, `theorem_singleSpecies_population_rate`, `theorem_singleSpecies_measure_convergence`), and `singleSpecies_nonvacuity_witness` |
| [`PredatorPreySteps.lean`](Papers/arxiv_2501_07379/PredatorPreySteps.lean) | Assumptions `(A0)–(A4)`, a priori bound `popSize ≤ max ρ₀ (r₁ / κ_star)`, cubic root factorization, and implicit regularity of `I_fn` and `x_m` |
| [`PredatorPreyMoments.lean`](Papers/arxiv_2501_07379/PredatorPreyMoments.lean) | Step 1 Taylor closure for `traitAverage` and Step 3 `(ε, T)`-uniform time-derivative bounds |
| [`PredatorPreyBootstrap.lean`](Papers/arxiv_2501_07379/PredatorPreyBootstrap.lean) | Autonomous effective gradient `predatorPreyEffGrad`, global limiting ODE `Z₀`, and Steps 2 & 4 KPP derivative bounds |
| [`PredatorPreyGlobal.lean`](Papers/arxiv_2501_07379/PredatorPreyGlobal.lean) | Assumption `(A5)` (`HasPredatorPreyInitialConcentration`) and Step 6 global-in-time predator-prey continuity bootstrap |
| [`PredatorPreyMain.lean`](Papers/arxiv_2501_07379/PredatorPreyMain.lean) | Theorem 2 (`theorem_predatorPrey_wasserstein`, `theorem_predatorPrey_population_rate`, `theorem_predatorPrey_measure_convergence`, `theorem_predatorPrey_main`) |
| [`PredatorPreyWitness.lean`](Papers/arxiv_2501_07379/PredatorPreyWitness.lean) | Explicit non-degenerate `C³` witness (`predatorPrey_nonvacuity_witness`) satisfying `(A0)–(A5)` |
| [`Counterexamples.lean`](Papers/arxiv_2501_07379/Counterexamples.lean) | Explicit counterexamples on classical solutions backing items 1–5 in [Formalization Notes](#formalization-notes) |
