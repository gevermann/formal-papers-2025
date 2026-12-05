# Formalization of `arXiv:2510.05716`

Lean 4 formalization of Frederik Krabbe, *"A Note on 'Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A Stochastic Recurrence Equations Approach'"* (`arXiv:2510.05716`).

## Formalization Notes

The following two proof steps in the compiled source `note_3.tex` (`arXiv:2510.05716`) do not hold at the stated generality without additional hypotheses; each is illustrated by a compiling Lean 4 counterexample on canonical carriers and repaired in the formalization.

### 1. Composition Lipschitz Inequality for Nonlinear Maps in Proposition 3

- **Source location**: `note_3.tex` (`arXiv:2510.05716`), Section 3.3 ("Proof of Proposition 3"), Eq. (13) (lines 198–200) and the inductive step on lines 213–218.
- **Note**: In the induction on `n ∈ ℕ` for Eq. (13), line 215 bounds
  $$\Lambda(\hat{\Phi}_t \circ \hat{\Phi}_{t-1}^{(n)} - \hat{\Phi}_t \circ \Phi_{t-1}^{(n)}) + \Lambda(\hat{\Phi}_t \circ \Phi_{t-1}^{(n)} - \Phi_t \circ \Phi_{t-1}^{(n)}) \leq \Lambda(\hat{\Phi}_t)\,\Lambda(\hat{\Phi}_{t-1}^{(n)} - \Phi_{t-1}^{(n)}) + \Lambda(\hat{\Phi}_t - \Phi_t)\,\Lambda(\Phi_{t-1}^{(n)})$$
  and concludes that $\Lambda(\hat{\Phi}_t^{(n)} - \Phi_t^{(n)}) \xrightarrow{\text{e.a.s.}} 0$ for all $n \in \mathbb{N}$ using only $\Lambda(\hat{\Phi}_t - \Phi_t) \xrightarrow{\text{e.a.s.}} 0$ and $\|\hat{\Phi}_t(y) - \Phi_t(y)\| \xrightarrow{\text{e.a.s.}} 0$. While the second term $\Lambda((\hat{\Phi}_t - \Phi_t) \circ \Phi_{t-1}^{(n)}) \le \Lambda(\hat{\Phi}_t - \Phi_t)\,\Lambda(\Phi_{t-1}^{(n)})$ holds for all Lipschitz maps (`lipConstOn_comp_sub_comp_le` in `Papers/arxiv-2510.05716/LipschitzIterates.lean`), the first term $\Lambda(\hat{\Phi}_t \circ \hat{\Phi}_{t-1}^{(n)} - \hat{\Phi}_t \circ \Phi_{t-1}^{(n)}) \le \Lambda(\hat{\Phi}_t)\,\Lambda(\hat{\Phi}_{t-1}^{(n)} - \Phi_{t-1}^{(n)})$ fails when $\hat{\Phi}_t$ is nonlinear (holding in general only when $\hat{\Phi}_t$ is affine on a convex domain, `tendstoExpAE_lipConstOn_iterBackward_sub_of_affine` in `Papers/arxiv-2510.05716/PerturbedSre.lean`).
- **Compiling counterexample**: `Papers.arxiv_2510_05716.counterexample_eq_C3_nonlinear` in `Papers/arxiv-2510.05716/Applications.lean` exhibits a deterministic stationary system on the one-point probability space `Unit` and compact interval $Y = [0, 2] \subseteq \mathbb{R}$ (`y = 2`) with $\Phi_0(x) = \min(2, \frac{1}{2} + 3x)$ and $\hat{\Phi}_t(x) = \max(0, \Phi_0(x) - 2^{-|t|})$. Here $\Phi_0$ satisfies all hypotheses of Proposition 1 at $r = 2$ (since $\Phi_0^{(2)} \equiv 2$ has $\Lambda(\Phi_0^{(2)}) = 0$, so $\mathbb{E}[\log \Lambda(\Phi_0^{(2)})] = -\infty < 0$), $\|\hat{\Phi}_t(2) - \Phi_0(2)\| = 2^{-|t|} \xrightarrow{\text{e.a.s.}} 0$, and $\Lambda(\hat{\Phi}_t - \Phi_0) = 0 \xrightarrow{\text{e.a.s.}} 0$, yet $\Lambda(\hat{\Phi}_t^{(2)} - \Phi_0^{(2)}) \ge 3 > 0$ for every $t \ge 3$, so Eq. (13) fails at $n = 2$.
- **Formalization**:
  - `proposition_3_of_r_eq_one` (`Papers/arxiv-2510.05716/PerturbedSreMain.lean`) proves Proposition 3 unconditionally for general Lipschitz maps when $r = 1$, where only $n = 1$ is required (which covers the Section 1 ARMA–GARCH conditional variance application `arma_garch_condVar_eas_stability`).
  - `proposition_3_of_affine` (`Papers/arxiv-2510.05716/PerturbedSreMain.lean`) proves Proposition 3 unconditionally for arbitrary $r \ge 1$ whenever $\Phi_t$ and $\hat{\Phi}_t$ are affine on a convex complete subset $Y \subseteq B$, using `tendstoExpAE_lipConstOn_iterBackward_sub_of_affine` (`Papers/arxiv-2510.05716/PerturbedSre.lean`).
  - `proposition_3_of_iterBackward_lip_tendsto` (`Papers/arxiv-2510.05716/PerturbedSreMain.lean`) proves Proposition 3 for general Lipschitz maps and arbitrary $r \ge 1$ under the additional hypothesis $\Lambda(\hat{\Phi}_t^{(r)} - \Phi_t^{(r)}) \xrightarrow{\text{e.a.s.}} 0$.

### 2. Ergodicity of `r`-Step Block Subsequences in Proposition 3

- **Source location**: `note_3.tex` (`arXiv:2510.05716`), Section 3.3 ("Proof of Proposition 3"), lines 251, 289, and 309.
- **Note**: In lines 251, 289, and 309, Lemma 3 (which requires a stationary and *ergodic* sequence) is applied to the $r$-step block subsequences $(\Lambda(\Phi_{kr}^{(r)}) + \varepsilon_1)_{k \in \mathbb{N}}$, $(\gamma_1 / \tilde{\Lambda}(\Phi_{lr}^{(r)}) + \varepsilon_2)_{l \in \mathbb{N}}$, and $(\tilde{\Lambda}(\Phi_{lr}^{(r)}) + \varepsilon_3)_{l \in \mathbb{N}}$. However, Proposition 1 assumes only that the one-step shift $\theta$ is ergodic, which does not imply ergodicity of $\theta^r$ when $r \ge 2$.
- **Compiling counterexample**: `Papers.arxiv_2510_05716.counterexample_block_subsequence_nonergodic` in `Papers/arxiv-2510.05716/Applications.lean` constructs the two-point uniform probability space $\Omega = \{\mathrm{true}, \mathrm{false}\}$ with the ergodic swap transformation $\theta = \neg$ (`Ergodic θ μ`), $B = \mathbb{R} \times \mathbb{R}$, $Y = B$, $r = 2$, $\Phi_0(\mathrm{true})(u, v) = (2v, 0)$, and $\Phi_0(\mathrm{false})(u, v) = (u, 0)$. Here $\mathbb{E}[\log \Lambda(\Phi_0^{(2)})] = -\infty < 0$, yet $\theta^2 = \mathrm{id}$ is not ergodic, and for every $\varepsilon_1 > 0$ the block product $\prod_{k=1}^t (\Lambda(\Phi_{2k}^{(2)}) + \varepsilon_1)$ equals $(2 + \varepsilon_1)^t \to \infty$ on $\{\mathrm{false}\}$ of probability $1/2$, so Lemma 3 does not apply to the $r$-step block subsequence.
- **Formalization**: `proposition_3_of_r_eq_one` (`Papers/arxiv-2510.05716/PerturbedSreMain.lean`) requires only `Ergodic θ μ` (since $\theta^1 = \theta$), whereas `proposition_3_of_affine` and `proposition_3_of_iterBackward_lip_tendsto` (`Papers/arxiv-2510.05716/PerturbedSreMain.lean`) make the required ergodicity of the $r$-step shift explicit via `(herg_r : Ergodic (zpowEquiv θ (r : ℤ)) μ)` and apply `tendstoExpAE_finset_prod_of_ae_le_add` (`Papers/arxiv-2510.05716/PerturbedSre.lean`) to the $r$-step shift `zpowEquiv θ (r : ℤ)`.

## Source & Attribution

- **Title**: *A Note on "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A Stochastic Recurrence Equations Approach"*
- **Author(s)**: Frederik Krabbe
- **Copyright**: Copyright © 2025 Frederik Krabbe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05716 (`arXiv:2510.05716`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all definitions, lemmata, propositions, proofs, and the motivating ARMA–GARCH conditional variance application from the compiled source `note_3.tex` (`arXiv:2510.05716`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Setting and Canonical Carriers

- **Ergodic dynamical system**: A probability space `(Ω, μ)` (`[MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]`) equipped with an invertible ergodic measurable transformation `θ : Ω ≃ᵐ Ω` (`Ergodic θ μ`), generating two-sided stationary sequences via integer powers `zpowEquiv θ t`.
- **State space**: A complete nonempty subset `Y : Set B` (`IsComplete Y`) of a separable real or complex Banach space `(B, ‖·‖)` (`[NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]`).
- **Restricted Lipschitz constants and backward iterates**: For `f : B → B`, `lipConstOn Y f` (`Λ(f)`) is defined as the supremum of `‖f x - f y‖ / ‖x - y‖` over distinct `x, y ∈ Y`, and `iterBackward Φ n t` (`Φ_t^{(n)}`) is the `n`-fold backward composition `Φ_t ∘ Φ_{t-1} ∘ ⋯ ∘ Φ_{t-n+1}`.
- **Exponential almost-sure convergence**: `TendstoExpAE μ X` (`X_t → 0` e.a.s.) formalizes the existence of `γ > 1` such that `γ^t * X t ω → 0` as `t → ∞` for `μ`-almost every `ω`.

### Scope Notes

1. **Proposition 3 (`note_3.tex`, Section 2 and Section 3.3)**:
   - `proposition_3_of_r_eq_one` proves Proposition 3 unconditionally for general random Lipschitz maps on a complete subset `Y ⊆ B` when the contraction horizon is `r = 1` (which directly covers the motivating ARMA–GARCH conditional variance recursion on `Y = [0, ∞) ⊆ ℝ` in Section 1).
   - `proposition_3_of_affine` proves Proposition 3 unconditionally for affine random maps on a convex complete subset `Y ⊆ B` for arbitrary contraction horizon `r ≥ 1`.
   - `proposition_3_of_iterBackward_lip_tendsto` proves Proposition 3 for general random Lipschitz maps and arbitrary `r ≥ 1` under the explicit `r`-fold difference Lipschitz hypothesis `Λ(Φhat_t^{(r)} - Φ_t^{(r)}) → 0` e.a.s. (which holds automatically for `r = 1` and for affine maps, whereas for general nonlinear maps with `r ≥ 2` it can fail; see `## Formalization Notes`).
2. **Ergodicity of the `r`-step shift `θ^r`**: In Section 3.3 of `note_3.tex` (lines 251, 289, 309), Lemma 3 is applied to the `r`-step block subsequences `(Λ(Φ_{kr}^{(r)}) + ε_1)_{k ∈ ℕ}`, `(γ_1 / Λtilde(Φ_{lr}^{(r)}) + ε_2)_{l ∈ ℕ}`, and `(Λtilde(Φ_{lr}^{(r)}) + ε_3)_{l ∈ ℕ}`, even though ergodicity of `θ` does not imply ergodicity of `θ^r` for `r ≥ 2` (`counterexample_block_subsequence_nonergodic`). Accordingly, `proposition_3_of_r_eq_one` requires only `Ergodic θ μ` (since `θ^1 = θ`), whereas `proposition_3_of_affine` and `proposition_3_of_iterBackward_lip_tendsto` include `(herg_r : Ergodic (zpowEquiv θ (r : ℤ)) μ)` as an explicit hypothesis and apply `tendstoExpAE_finset_prod_of_ae_le_add` (`PerturbedSre.lean`) to the `r`-step shift `zpowEquiv θ (r : ℤ)`.

## Section-to-Module Map

| Source Section (`note_3.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (3) and (10), lines 91–93) | `Papers/arxiv-2510.05716/Basic.lean` | `TendstoExpAE`, `TendstoExpAE.ae_tendsto_zero`, `TendstoExpAE.exists_geometric_bound`, `HasNegLogExpectation` |
| Section 2 (`Λ(Φ_t)`, `Φ_t^{(r)}`, lines 126–140) | `Papers/arxiv-2510.05716/LipschitzIterates.lean` | `lipConstOn`, `norm_sub_le_lipConstOn_mul`, `lipConstOn_comp_le`, `measurable_lipConstOn`, `iterBackward` |
| Section 4 (Lemmas 1–3, lines 315–338) | `Papers/arxiv-2510.05716/Lemmata.lean` | `tendstoExpAE_mul_of_identDistrib`, `tendstoExpAE_mul_of_stationary`, `integral_posLog_add_le`, `integral_posLog_mul_le`, `zpowEquiv`, `tendstoExpAE_finset_prod_of_hasNegLogExpectation`, `tendstoExpAE_shifted_finset_prod_of_hasNegLogExpectation` |
| Section 3.1–3.2 (backward contraction) | `Papers/arxiv-2510.05716/BackwardContraction.lean` | `shiftMap`, `tendstoExpAE_lipConstOn_iterBackward`, `tendstoExpAE_lipConstOn_iterBackward_diag` |
| Section 2 & 3.1–3.2 (Propositions 1–2, lines 129–155) | `Papers/arxiv-2510.05716/ExistenceUniqueness.lean` | `sreLimit`, `exists_stationary_ergodic_sre_solution`, `unique_stationary_sre_solution`, `proposition_1`, `proposition_2` |
| Section 3.3 (Eqs. (12), (13), and (14), lines 194–253) | `Papers/arxiv-2510.05716/PerturbedSre.lean` | `TendstoExpAE.mul`, `exists_add_pos_between_log_hasNegLogExpectation`, `tendstoExpAE_finset_prod_of_ae_le_add`, `tendstoExpAE_iterBackward_apply_sub`, `tendstoExpAE_lipConstOn_iterBackward_sub_of_affine` |
| Section 2 & 3.3 (Proposition 3, Eqs. (11) and (15), lines 158–312) | `Papers/arxiv-2510.05716/PerturbedSreMain.lean` | `proposition_3_of_iterBackward_lip_tendsto`, `proposition_3_of_r_eq_one`, `proposition_3_of_affine` |
| Section 1 (Eqs. (4)–(8), lines 96–120), non-vacuity, and formalization notes counterexamples | `Papers/arxiv-2510.05716/Applications.lean` | `armaMeanMap`, `armaCondVarMap`, `arma_mean_eas_stability`, `arma_garch_condVar_eas_stability`, `nonvacuity_arma_garch_condVar`, `counterexample_eq_C3_nonlinear`, `counterexample_block_subsequence_nonergodic` |
