# Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces (`arXiv:2510.00426`)

## Formalization Notes

The following three discrepancies appear in the compiled LaTeX source `Yang2.tex` of Jingliang Du and Hua Wang, *"Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces"* (`arXiv:2510.00426`). Each discrepancy is verified by a compiling Lean 4 counterexample on $\mathbb{R}^2$ in `Papers/arxiv_2510_00426/Examples.lean` and repaired in the formalization.

---

### 1. Global $L^1(\mathbb{R}^n)$ Integrability in Definitions 1.4 and 1.5

- **Source location**: `Yang2.tex`, Section 1, Definition 1.4 (lines 174–181) and Definition 1.5 (lines 183–190) (`arXiv:2510.00426`; cf. the analogous phrasing for weighted Morrey spaces on line 151, in contrast to `"locally integrable functions"` on line 141).
- **Note**: Definitions 1.4 and 1.5 define the Campanato spaces $\mathcal{C}^{\gamma,\ell}_\omega$ and $\mathcal{C}^{\gamma,\ell}(\nu)$ as sets of "all integrable functions $\hbar$ on $\mathbb{R}^n$" (i.e., $\hbar \in L^1(\mathbb{R}^n)$) with finite Campanato seminorm, rather than locally integrable functions $\hbar \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$. However, nonzero functions in Campanato spaces—and in particular fractional integrals $T_{\Omega,\alpha} f$ of nonzero nonnegative compactly supported functions—do not belong to $L^1(\mathbb{R}^n)$ because $|T_{\Omega,\alpha} f(x)| \gtrsim |x|^{-(n-\alpha)}$ as $|x| \to \infty$ (with $n - \alpha < n$).
- **Lean counterexample**: `Papers.arxiv_2510_00426.counterexample_homogFracIntegral_ball_not_integrable` in `Papers/arxiv_2510_00426/Examples.lean` proves that on $\mathbb{R}^2$ with $\Omega \equiv 1$, $\alpha = 1$, and $f = \mathbf{1}_{B(0, 1)}$, the Riesz potential $T_{1,1} f$ satisfies $T_{1,1} f(x) \ge \frac{2}{3} m(B(0, 1)) |x|^{-1}$ for $|x| > 2$ and therefore `¬ Integrable (homogFracIntegral (fun _ ↦ 1) 1 ((Metric.ball 0 1).indicator 1)) volume`.
- **Formalization**: In `Papers/arxiv_2510_00426/Defs.lean`, `MemCampanatoRespectWeight` and `MemWeightedCampanato` (and `MemWeightedMorrey`, matching line 141) require `LocallyIntegrable h volume` together with finiteness of the respective seminorms, matching the standard Campanato and Morrey space definitions and ensuring that both constant functions and fractional integrals $T_{\Omega,\alpha} f$ belong to the target spaces.

---

### 2. Everywhere Divergence of the Unmodified Integral $T_{\Omega,\alpha} f(x)$ in Theorem 2.3

- **Source location**: `Yang2.tex`, Section 2, Theorem 2.3 (line 234) and Section 4 (lines 428–619) (`arXiv:2510.00426`).
- **Note**: Theorem 2.3 states boundedness of the unmodified homogeneous fractional integral operator
  $$T_{\Omega,\alpha} f(x) := \int_{\mathbb{R}^n} \frac{\Omega(x - y)}{|x - y|^{n - \alpha}} f(y)\,dy$$
  for all $f \in L^p(\omega^p)$ with $n / \alpha < p < \infty$ and $\omega^{s'} \in A(p / s', \infty)$. When $p > n / \alpha$, the kernel $|x - y|^{-(n - \alpha)}$ fails to belong to $L^{p'}(\mathbb{R}^n)$ at infinity (since $(n - \alpha) p' < n$), so the raw integral defining $T_{\Omega,\alpha} f(x)$ diverges everywhere on $\mathbb{R}^n$ for general $f \in L^p(\omega^p)$.
- **Lean counterexample**: `Papers.arxiv_2510_00426.counterexample_thm1_unmodified_everywhere_divergent` in `Papers/arxiv_2510_00426/Examples.lean` verifies all hypotheses of Theorem 2.3 on $\mathbb{R}^2$ for $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3$, $\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1} \in L^3(\mathbb{R}^2)$, and proves that for every $x \in \mathbb{R}^2$, `¬ Integrable (fun y ↦ 1 / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume`.
- **Formalization**: Following Ding and Lu (reference `[4]` in the paper), `Papers/arxiv_2510_00426/Theorem1.lean` establishes Theorem 2.3 in two complementary forms:
  1. `modifiedHomogFracIntegral_memCampanatoRespectWeight` proves almost-everywhere well-definedness and $L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$ boundedness on all of $L^p(\omega^p)$ for the modified operator
     $$\widetilde{T}_{\Omega,\alpha} f(x) := \int_{\mathbb{R}^n} \left(\frac{\Omega(x - y)}{|x - y|^{n - \alpha}} - \frac{\Omega(-y)}{|y|^{n - \alpha}} \chi_{\{|y| \ge 1\}}(y)\right) f(y)\,dy.$$
  2. `homogFracIntegral_memCampanatoRespectWeight_of_support` proves almost-everywhere well-definedness and the same uniform $L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$ seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on all boundedly supported functions $f \in L^p(\omega^p)$.

---

### 3. Everywhere Divergence of the Unmodified Integral $T_{\Omega,\alpha} f(x)$ in Theorem 2.5

- **Source location**: `Yang2.tex`, Section 2, Theorem 2.5 (line 246) and Section 5 (lines 623–805) (`arXiv:2510.00426`).
- **Note**: Theorem 2.5 states boundedness of the unmodified operator $T_{\Omega,\alpha}$ on the entire weighted Morrey space $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ when $p / q < \kappa < 1$. Because $\kappa > p / q = 1 - \alpha p / n$ permits slower decay at infinity than $L^{n / \alpha}(\mathbb{R}^n)$, the unmodified integral defining $T_{\Omega,\alpha} f(x)$ again diverges everywhere on $\mathbb{R}^n$ for general $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.
- **Lean counterexample**: `Papers.arxiv_2510_00426.counterexample_thm2_unmodified_everywhere_divergent` in `Papers/arxiv_2510_00426/Examples.lean` verifies all hypotheses of Theorem 2.5 on $\mathbb{R}^2$ for $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3 / 2$, $q = 6$, $\kappa = 1 / 3$, $\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1} \in \mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$, and proves that for every $x \in \mathbb{R}^2$, `¬ Integrable (fun y ↦ 1 / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume`.
- **Formalization**: `Papers/arxiv_2510_00426/Theorem2.lean` establishes Theorem 2.5 in two complementary forms:
  1. `modifiedHomogFracIntegral_memWeightedCampanato` proves almost-everywhere well-definedness and $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$ boundedness on all of $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ for $\widetilde{T}_{\Omega,\alpha}$.
  2. `homogFracIntegral_memWeightedCampanato_of_support` proves almost-everywhere well-definedness and the same uniform $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$ seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on all boundedly supported functions $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.

## Source & Attribution

- **Title**: *Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces*
- **Author(s)**: Jingliang Du, Hua Wang
- **Copyright**: Copyright © 2025 Jingliang Du, Hua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00426 (`arXiv:2510.00426`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Jingliang Du and Hua Wang, *"Homogeneous fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces"* (`arXiv:2510.00426`, compiled TeX source `Yang2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every definition, preliminary lemma (Lemmas 3.1–3.5), and main boundedness theorem (Theorems 2.3 and 2.5) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, Lebesgue `volume`, normalized sphere measure `sphereMeasure n`, `TauCeti.specialOrthogonalGroup`, `MeasureTheory.IsMuckenhouptWeight`, `TauCeti.MemBMO`, `TauCeti.lintegral_Lp_lintegral_le`, and `ENNReal.HolderConjugate`), with all declarations isolated inside `namespace Papers.arxiv_2510_00426`.

### Summary of Main Results

1. **Weighted Lebesgue-to-Campanato Boundedness (`Theorem1.lean`, Theorem 2.3)**:
   For $n \ge 1$, $0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) \le s \le \infty$, $0 < \beta \le 1$, $n / \alpha < p < \infty$, $\gamma := \alpha - n / p < \beta$, $\Omega \in \mathfrak{D}_{s;\beta}$, and $\omega^{s'} \in A(p / s', \infty)$:
   - `modifiedHomogFracIntegral_memCampanatoRespectWeight` proves that the Ding--Lu modified operator $\widetilde{T}_{\Omega,\alpha}$ is well-defined almost everywhere on $\mathbb{R}^n$ and bounded from $L^p(\omega^p)$ to $\mathcal{C}^{\gamma,\ell}_\omega$.
   - `homogFracIntegral_memCampanatoRespectWeight_of_support` proves that the unmodified operator $T_{\Omega,\alpha}$ is well-defined almost everywhere and satisfies the same uniform seminorm bound on all boundedly supported functions $f \in L^p(\omega^p)$.
   - `alpha_lt_one_add_div_of_gamma_lt_beta` proves that the condition $\alpha < 1 + n / p$ stated in Theorem 2.3 of `arXiv:2510.00426` follows automatically from $\gamma = \alpha - n / p < \beta \le 1$.

2. **Weighted Morrey-to-Campanato Boundedness (`Theorem2.lean`, Theorem 2.5)**:
   For $n \ge 1$, $0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) < s \le \infty$, $0 < \beta \le 1$, $s' \le p < n / \alpha$, $1 / q = 1 / p - \alpha / n$, $p / q < \kappa$, $\gamma_* := \alpha - (1 - \kappa) n / p$ with $\tau \gamma_* < \beta$ (where $\tau = 1 + (q / s') / (p / s')'$ for $s' < p$ and $\tau = 1$ for $s' = p$), $\Omega \in \mathfrak{D}_{s;\beta}$, and $\omega^{s'} \in A(p / s', q / s')$:
   - `modifiedHomogFracIntegral_memWeightedCampanato` proves that $\widetilde{T}_{\Omega,\alpha}$ is well-defined almost everywhere and bounded from $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ to $\mathcal{C}^{\gamma_*,\ell}(\omega^q)$ (generalizing Theorem 2.5 by omitting the redundant hypothesis $\alpha < 1 + n / p$ and the unused upper bound $\kappa < 1$).
   - `homogFracIntegral_memWeightedCampanato_of_support` proves the same uniform seminorm bound for the unmodified operator $T_{\Omega,\alpha}$ on boundedly supported inputs in $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$.

3. **Formalization notes & Intended-Domain Witnesses (`Examples.lean`, `## Formalization Notes`)**:
   Three subtle global-integrability issues in Definitions 1.4–1.5 and Theorems 2.3 and 2.5 of `arXiv:2510.00426` are documented with compiling counterexamples on $\mathbb{R}^2$ in `Examples.lean` and repaired via `LocallyIntegrable` Campanato spaces and the Ding--Lu modification $\widetilde{T}_{\Omega,\alpha}$ (or bounded-support restriction for $T_{\Omega,\alpha}$); see `## Formalization Notes`. In addition, `thm1_intendedDomain_joint_witness` and `thm2_intendedDomain_joint_witness` verify joint satisfiability of all hypotheses on $\mathbb{R}^2$ with a non-constant angular kernel $\Omega(x) = x_0 / |x| \in \mathfrak{D}_{4;\beta}$ ($s = 4 < \infty$) and non-constant Euclidean power weights $|x|^\eta$.

## Module Structure

| Module | Source Correspondence (`Yang2.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_00426.lean` | Entire paper | Umbrella module re-exporting all formalization submodules. |
| `Papers/arxiv_2510_00426/Defs.lean` | Sections 1–2 (Defs. 1.1–1.5, Def. 2.1, Remarks 2.2, 2.4, 2.6) | Weighted Lebesgue, weighted BMO, $A_p$, $A(p, q)$, $A(p, \infty)$, weighted Morrey $\mathcal{M}^{p,\kappa}$, Campanato spaces $\mathcal{C}^{\gamma,\ell}_\omega$ and $\mathcal{C}^{\gamma,\ell}(\nu)$, rotation modulus $\omega_s(\delta)$, $\mathfrak{D}_{s;\beta}$, $T_{\Omega,\alpha}$, and $\widetilde{T}_{\Omega,\alpha}$. |
| `Papers/arxiv_2510_00426/WeightLemmas.lean` | Section 3 (Lemmas 3.4–3.5) | Open-ball and global doubling for $A_p$ weights, equivalence $\omega \in A(p, q) \iff \omega^q \in A_\tau$, weighted ball $L^{s'}$ and $L^1$ estimates, and Euclidean power-weight criteria. |
| `Papers/arxiv_2510_00426/KernelLemmas.lean` | Section 3 (Lemmas 3.1–3.3) | Polar-coordinate local $L^\ell$ kernel bounds (Lemma 3.1), $L^s$ annulus translation estimates under $\mathfrak{D}_s$ (Lemma 3.2), and dyadic annulus difference bounds under $\mathfrak{D}_{s;\beta}$ (Lemma 3.3). |
| `Papers/arxiv_2510_00426/OperatorBounds.lean` | Sections 4–5 (local/tail decomposition) | Local Minkowski $L^\ell$ ball-oscillation estimates, dyadic tail sum convergence, a.e. and local integrability of $\widetilde{T}_{\Omega,\alpha} f$, and a.e. equivalence modulo constants with $T_{\Omega,\alpha} f$ on boundedly supported inputs. |
| `Papers/arxiv_2510_00426/Theorem1.lean` | Sections 2 & 4 (Theorem 2.3) | Weighted Lebesgue-to-Campanato boundedness $\widetilde{T}_{\Omega,\alpha}, T_{\Omega,\alpha} : L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$. |
| `Papers/arxiv_2510_00426/Theorem2.lean` | Sections 2 & 5 (Theorem 2.5) | Weighted Morrey-to-Campanato boundedness $\widetilde{T}_{\Omega,\alpha}, T_{\Omega,\alpha} : \mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$. |
| `Papers/arxiv_2510_00426/Examples.lean` | Sections 1–2 (Counterexamples & witnesses) | Compiling counterexamples for the three global-integrability formalization notes and joint intended-domain witnesses on $\mathbb{R}^2$. |
