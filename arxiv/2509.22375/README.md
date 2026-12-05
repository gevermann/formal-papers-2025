# Formalization of `arXiv:2509.22375`

Lean 4 formalization of George Crowley and Iñaki Esnaola, *"Symmetry of concentration and scaling for self-bounding functions"* (`arXiv:2509.22375`, submitted 2025-09-26, updated 2025-09-29).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `Draft.tex` (up to `\end{document}`, `arXiv:2509.22375`, submitted 2025-09-26, updated 2025-09-29) during formalization, together with the repaired Lean statements and counterexamples.

---

### 1. Remark 1 (`Draft.tex`, lines 82–88): Monotonicity Direction in $M$

- **Source statement**: Remark 1 states that if $M \leq 1$, then $(a, b)$ self-bounding implies $(M, a, b)$ self-bounding, whereas if $M > 1$, $(a, b)$ self-bounding does not imply $(M, a, b)$ self-bounding.
- **Note**: In Definition 1 (`def:(a,b)self-bounding`), $0 \leq f(x) - f_i(x^{(i)}) \leq 1$, while Definition 2 (`def:(M,a,b)self-bounding`) requires $0 \leq f(x) - f_i(x^{(i)}) \leq M$. Consequently, the implication holds for $M \geq 1$ rather than $M \leq 1$. When $0 < M < 1$, an $(a, b)$ self-bounding function can have coordinate increments equal to $1 > M$.
- **Lean repair & counterexample (`Papers/arxiv_2509_22375/Defs.lean`)**:
  - `IsSelfBounding.isScaledSelfBounding_of_one_le`: proves $(a, b)$ self-bounding $\implies (M, a, b)$ self-bounding for all $1 \leq M$.
  - `not_isScaledSelfBounding_of_isSelfBounding_lt_one`: proves that for every $0 < M < 1$, the indicator `boolIndicator₀ : (Fin 1 → Bool) → ℝ` ($x \mapsto \mathbf{1}_{x_0 = \mathrm{true}}$) is $(0, 1)$ self-bounding (and $(1, 0)$ self-bounding) yet not $(M, a, b)$ self-bounding for any $a, b \in \mathbb{R}$.

---

### 2. Theorem 3(b) and Theorem 4(b) (`Draft.tex`, lines 132–136, 167–171, 345–374): Negative-$\lambda$ CGF Bound

- **Source statement**: Theorem 3 (`theorem:M_symmetry`, eq. `(10)`) states that for all $\lambda < \frac{2}{aM}$,
  $$\log \mathbb{E}[e^{\lambda(Z - \mathbb{E}[Z])}] \leq \frac{(a\mathbb{E}[Z] + b) M \lambda^2}{2\left(1 - \frac{a M \lambda}{2}\right)},$$
  and uses this negative-$\lambda$ bound to deduce Theorem 3(b) and the $0 < a < 1/3$ branch of Theorem 4(b).
- **Note**: In the $\lambda < 0$ branch of the proof of Theorem 3 (`Draft.tex`, lines 358–369), rewriting $\int_\lambda^0 \frac{\psi(-sM)}{s^2 M}\,ds = \int_0^\lambda -\frac{\psi(-sM)}{s^2 M}\,ds$ and substituting $-\psi(-x) \leq -x^2/2$ over the reversed limits $\int_0^\lambda (\cdots)\,ds$ ($\lambda < 0$) reverses the direction of the inequality: for $\lambda < 0$, $\int_0^\lambda \frac{M}{2}\,ds = \frac{\lambda M}{2} < 0$, so $\int_0^\lambda -\frac{\psi(-sM)}{s^2 M}\,ds \geq -\frac{\lambda M}{2}$ rather than $\leq -\frac{\lambda M}{2}$. Moreover, dividing the differential inequality (35) by $\lambda^2$ omits the $\frac{a M}{2} G(\lambda)$ term needed to integrate $\frac{d}{d\lambda}\bigl((\frac{1}{\lambda} - \frac{aM}{2}) G(\lambda)\bigr)$. Indeed, the negative-$\lambda$ CGF bound does not hold unconditionally for $(M, a, b)$ self-bounding functions: for $Z = X_0 + X_1$ with $X_0, X_1 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bernoulli}(1/2)$ ($M = 1, a = 1, b = 0$, $\mathbb{E}[Z] = 1$), at $\lambda = -10 < \frac{2}{aM} = 2$ we have $\log \mathbb{E}[e^{-10(Z - 1)}] > 10 - \log 4 > 10 - \frac{5}{3} = \frac{25}{3} = \frac{(1 \cdot 1 + 0) \cdot 1 \cdot (-10)^2}{2(1 - 1 \cdot 1 \cdot (-10)/2)}$.
- **Lean repair & counterexample (`Papers/arxiv_2509_22375/SymmetryConcentration.lean`, `ImprovedConcentration.lean`, `ScalingAndCorollaries.lean`)**:
  - `cgf_le_of_isScaledSelfBounding_of_pos`: proves the CGF bound of Theorem 3 unconditionally for all $0 \leq \lambda < \frac{2}{aM}$.
  - `not_cgf_le_of_isScaledSelfBounding_neg`: proves on `twoInd` under `Measure.fairCoinBool` ($\mathrm{Bernoulli}(1/2)^{\otimes 2}$, $M = 1, a = 1, b = 0$) that the negative-$\lambda$ CGF inequality fails at $\lambda = -10$ (where $\log \mathbb{E}[e^{-10(Z-1)}] > 10 - 5/3 = 25/3$).
  - `cgf_le_zero_div_one_add_third` and `measureReal_sub_integral_le_neg_subGamma_third`: applying the valid rational upper bound $\psi(-sM) \leq \frac{(sM)^2}{2(1 + sM/3)}$ on $-3/M < \lambda \leq s < 0$ yields the unconditional negative-$\lambda$ CGF bound $G(\lambda) \leq \frac{(a\mathbb{E}[Z] + b) M \lambda^2}{2(1 + M\lambda / 3)}$ for all $-3/M < \lambda \leq 0$ and the unconditional lower-tail concentration bound $\mathbb{P}(Z - \mathbb{E}[Z] \leq -t) \leq \exp\bigl(-\frac{1}{M}\frac{t^2}{2(a\mathbb{E}[Z] + b) + \frac{2}{3} t}\bigr)$ for all $a \geq 0, b \geq 0, M > 0, t > 0$.
  - `measureReal_sub_integral_le_neg_of_third_le` and `measureReal_sub_integral_le_neg` (Theorem 3(b)): prove Theorem 3(b) unconditionally with the exact paper exponent $a t$ for all $a \geq 1/3, t > 0$, and with $\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; a \;\mathrm{else}\; 2/3$ across all $a \geq 0, t > 0$.
  - `cgf_le_zero_of_third_le`, `measureReal_sub_integral_le_neg_deltaMinus_of_third_le`, and `measureReal_sub_integral_le_neg_deltaMinus` (Theorem 4(b)): prove Theorem 4(b) unconditionally with exact $\delta(a, M)_- = 0$ across all $a \geq 1/3, 0 < t \leq \mathbb{E}[Z]$, and with $\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; \delta(a, M)_- \;\mathrm{else}\; 2/3$ across all $a \geq 0, 0 < t \leq \mathbb{E}[Z]$.
  - `measureReal_sub_integral_le_neg_of_isSelfBounding` (Theorem 2): specializes at $M = 1$ to prove Theorem 2 unconditionally for all $a, b \geq 0$ and all $t > 0$.

---

### 3. Section 3 (`Draft.tex`, lines 188–211): Rescaled Additive Parameter $b_2 = b_1 / M$

- **Source statement**: For an $(M, a_1, b_1)$ self-bounding function $f$, Section 3 sets $g(x) = f(x) / M$ and writes that multiplying $\sum_{i=1}^n (g(x) - g_i(x^{(i)})) \leq a_2 g(x) + b_2$ by $M$ yields $a_2 = a_1$ and $b_2 = M b_1$.
- **Note**:
  1. Since $g(x) - g_i(x^{(i)}) = \frac{1}{M}(f(x) - f_i(x^{(i)}))$, dividing $\sum_{i=1}^n (f(x) - f_i(x^{(i)})) \leq a_1 f(x) + b_1$ by $M > 0$ gives
     $$\sum_{i=1}^n (g(x) - g_i(x^{(i)})) \leq a_1 \frac{f(x)}{M} + \frac{b_1}{M} = a_1 g(x) + \frac{b_1}{M},$$
     so $g$ is $(a_1, b_1 / M)$ self-bounding rather than $(a_1, M b_1)$ self-bounding.
  2. When comparing the denominators $2 M b_1 + 2 c_+ t$ and $\frac{2 b_1}{M} + \delta(a_1, M)_+ t$ for $2 c_+ = a_1 - 1/3$ and $\delta(a_1, M)_+ = a_1$, solving $\frac{1}{3} t \leq 2 b_1 (M - \frac{1}{M})$ gives the exact equivalence $t \leq 6 b_1 (M - \frac{1}{M})$ rather than $t \leq \frac{2 b_1}{3}(M - \frac{1}{M})$ (the latter remains a valid sufficient condition for $b_1 \geq 0$).
- **Lean repair & counterexample (`Papers/arxiv_2509_22375/Defs.lean`, `ScalingAndCorollaries.lean`)**:
  - `IsScaledSelfBounding.isSelfBounding_div_const`: proves $g(x) = f(x) / M$ is $(a_1, b_1 / M)$ self-bounding.
  - `not_rescaled_b_eq_mul_of_one_lt`: witnesses $b_1 / M < M b_1$ for all $M > 1$ and $b_1 > 0$.
  - `measureReal_div_const_sub_integral_ge_le` and `scaling_upper_eq_of_deltaPlus_eq_two_mul`: formalize the exact rescaled bound with $b_2 = b_1 / M$, showing exact agreement with Theorem 4(a) whenever $\delta(a_1, M)_+ = 2 c_+$.
  - `scaling_upper_paper_formula_lt_of_deltaPlus_eq`, `scaling_upper_paper_threshold_iff`, and `scaling_upper_paper_sufficient`: formalize the comparison against $2 M b_1 + 2 c_+ t$, proving exact equivalence with $t \leq 6 b_1 (M - 1/M)$ and sufficiency of the paper's $t \leq \frac{2 b_1}{3}(M - 1/M)$.

---

### 4. Section 3, Remark 2 (`Draft.tex`, lines 174–180): Endpoint $M = 1/2$ in the Threshold Formula

- **Source statement**: Remark 2 (`\label{remark:t_delta}`) states the sharpened upper-tail threshold for $0 < M \leq 1/2$ and $a > 1/3$ as
  $$t \leq \frac{a\mathbb{E}[Z] + b}{a - \frac{1}{3}}\left(\left(\frac{\sqrt{a^2 M\left(1 - M + \frac{2M}{3a} - \frac{1}{3a}\right)} + a(M - 1)}{M(a - \frac{1}{3}) - a}\right)^{-2} - 1\right).$$
- **Note**: At $M = 1/2$, $1 - M + \frac{2M}{3a} - \frac{1}{3a} = \frac{1}{2}$, so $\sqrt{a^2 M(1 - M + \frac{2M}{3a} - \frac{1}{3a})} + a(M - 1) = \sqrt{a^2 / 4} - a/2 = 0$, causing the numerator inside $(\cdots)^{-2}$ (and hence the denominator after inverting) to vanish at $M = 1/2$.
- **Lean repair (`Papers/arxiv_2509_22375/ImprovedParameters.lean`, `ImprovedConcentration.lean`)**:
  - `tDeltaUpper` and `measureReal_sub_integral_ge_le_of_le_tDeltaUpper`: restrict Remark 2 to $0 < M < 1/2$, where $\sqrt{a^2 M(1 - M + \frac{2M}{3a} - \frac{1}{3a})} + a(M - 1) > 0$ holds strictly for all $a > 1/3$.

---

### 5. Section 4.2.1 (`Draft.tex`, line 465): Coefficient in $D_\gamma(\lambda)$

- **Source statement**: Line 465 writes $D_\gamma(\lambda) = (M \gamma \lambda - 2)^2 (1 + a G'_\gamma(\lambda)) = 4\bigl(1 + \lambda M(a - \gamma) + \frac{M \gamma \lambda^2}{4}(M \gamma - a)\bigr)$.
- **Note**: Expanding $(M \gamma \lambda - 2)^2 (1 + a G'_\gamma(\lambda))$ where $G'_\gamma(\lambda) = \frac{M \lambda(4 - M \gamma \lambda)}{(M \gamma \lambda - 2)^2}$ gives
  $$(M \gamma \lambda - 2)^2 + a M \lambda(4 - M \gamma \lambda) = 4\left(1 + \lambda M(a - \gamma) + \frac{M \gamma \lambda^2}{4}(M \gamma - M a)\right),$$
  with $M \gamma - M a$ in place of $M \gamma - a$ (the two coincide at $M = 1$, and the subsequent inequalities in `Draft.tex` lines 496–521 hold on $[0, \lambda^*(M, a))$ under the exact polynomial).
- **Lean repair (`Papers/arxiv_2509_22375/BoucheronComparison.lean`, `ImprovedParameters.lean`)**:
  - `denomParam`: defines $D_\gamma(\lambda) = 4\bigl(1 + \lambda M(a - \gamma) + \frac{M \gamma \lambda^2}{4}(M \gamma - M a)\bigr)$ and proves `one_add_mul_deriv_scaledSubGammaCGF` and `scaledSubGammaCGF_ode` identically for all $M > 0$.

## Source & Attribution

- **Title**: *Symmetry of concentration and scaling for self-bounding functions*
- **Author(s)**: George Crowley, Iñaki Esnaola
- **Copyright**: Copyright © 2025 George Crowley, Iñaki Esnaola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22375 (`arXiv:2509.22375`, submitted 2025-09-26, updated 2025-09-29); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2509_22375` and are re-exported by `Papers/arxiv_2509_22375.lean`.
- Every theorem, lemma, corollary, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- All upper-tail bounds (Theorem 3(a), Theorem 4(a), Remark 2, Remark 6, and Theorem 1) and lower-tail bounds (Theorem 2 for all $a, b \geq 0, t > 0$; Theorem 3(b) unconditionally for all $a \geq 1/3, t > 0$ via `measureReal_sub_integral_le_neg_of_third_le` and with $\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; a \;\mathrm{else}\; 2/3$ for all $a \geq 0, t > 0$ via `measureReal_sub_integral_le_neg`; Theorem 4(b) unconditionally for all $a \geq 1/3, 0 < t \leq \mathbb{E}[Z]$ via `measureReal_sub_integral_le_neg_deltaMinus_of_third_le` and with $\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; \delta(a, M)_- \;\mathrm{else}\; 2/3$ for all $a \geq 0, 0 < t \leq \mathbb{E}[Z]$ via `measureReal_sub_integral_le_neg_deltaMinus`) are proved unconditionally under standard Lean axioms with zero CGF hypotheses.
- As detailed in `## Formalization Notes`, the negative-$\lambda$ CGF bound in Theorem 3 fails in general for large negative $\lambda$ (disproved on an explicit two-variable Bernoulli $(M, a, b)$ self-bounding function in `not_cgf_le_of_isScaledSelfBounding_neg`), whereas the true rational bound $G(\lambda) \leq (a\mathbb{E}[Z] + b) M \lambda^2 / (2(1 + M \lambda / 3))$ holds unconditionally on $-3 / M < \lambda \leq 0$ (`cgf_le_zero_div_one_add_third`) and $G(\lambda) \leq (a\mathbb{E}[Z] + b) M \lambda^2 / 2$ holds unconditionally on $[-1/(aM), 0]$ for all $a \geq 1/3$ (`cgf_le_zero_of_third_le`).

## Module Guide

1. **`Papers/arxiv_2509_22375/Defs.lean`**
   - `coordInf`: coordinate-wise infimum $f_i(x^{(i)}) = \inf_{x'_i} f(\mathrm{update}\; x\; i\; x'_i)$.
   - `IsSelfBounding` (Definition 1) and `IsScaledSelfBounding` (Definition 2).
   - `IsSelfBounding.isScaledSelfBounding_of_one_le` and `not_isScaledSelfBounding_of_isSelfBounding_lt_one` (Remark 1 monotonicity for $M \geq 1$ and counterexample `boolIndicator₀` for $0 < M < 1$).
   - `IsScaledSelfBounding.isSelfBounding_div_const`: rescaling $g(x) = f(x) / M$ yields an $(a, b / M)$ self-bounding function.
   - `twoBoolSum`, `isScaledSelfBounding_twoBoolSum`, `isScaledSelfBounding_half_twoBoolSum`: concrete two-variable Bernoulli $(M, a, b)$ self-bounding functions.

2. **`Papers/arxiv_2509_22375/EntropyAndHarris.lean`**
   - `psi`, `alpha`, `alpha_le_alpha_of_mem_Ioc` (Lemma 1), `hasDerivAt_alpha`, and `psi_neg_mul_le` (Remark 4).
   - `modified_log_sobolev_pi` and `modified_log_sobolev_iIndepFun` (Theorem 5: Boucheron–Lugosi–Massart modified logarithmic Sobolev inequality).
   - `harris_ineq_pi`, `harris_ineq_antitone_pi`, `harris_ineq_iIndepFun`, `harris_ineq_antitone_iIndepFun` (Theorem 6: Harris's association inequality).
   - `cgf_sub_integral_nonneg`, `hasDerivAt_cgf_sub_integral`, `deriv_cgf_sub_integral_nonneg_of_pos`, `deriv_cgf_sub_integral_nonpos_of_neg` (Corollary 1).

3. **`Papers/arxiv_2509_22375/VariationalSymmetry.lean`**
   - `lamStarUpper`, `lamStarLower`, `optimisation_upper_eq`, `sSup_optimisation_upper`, `optimisation_lower_eq`, `sSup_optimisation_lower` (Theorem 7: symmetric Fenchel–Legendre dual optimizers).
   - `div_le_two_mul_subGammaRate`, `div_le_two_mul_subGammaRate_neg`, `t_mul_lamStarUpper_sub_cgf_ge`, `neg_t_mul_lamStarLower_sub_cgf_ge` (Massart rational lower bounds on $2 s(\pm x)$).

4. **`Papers/arxiv_2509_22375/BoucheronComparison.lean`**
   - `boucheron_ode_comparison` (Lemma 2) and `boucheron_second_comparison` (Lemma 3).
   - `scaledSubGammaCGF` ($G_\gamma(\lambda)$), `denomParam` ($D_\gamma(\lambda)$), `rhoParam` ($\rho_\gamma(\lambda)$), `scaledSubGammaCGF_ode`, and `psi_neg_le_sq_div_two_mul_one_add_third` (Remark 5 for $G_\gamma$).

5. **`Papers/arxiv_2509_22375/ImprovedParameters.lean`**
   - `deltaPlus`, `deltaMinus` (`eq:deltas`), `lamStarPos` ($\lambda^*(M, a)$).
   - `cond1_deltaPlus_zero`, `cond1_deltaPlus_sub_third`, `cond2_deltaPlus_sub_third`, `cond1_deltaPlus_self`, `cond1_deltaMinus_zero`, `cond2_deltaMinus_zero` (Condition 1 and Condition 2 verification).
   - `tDeltaUpper` (Remark 2) and `tNumericalUpper` (Remark 6).

6. **`Papers/arxiv_2509_22375/SymmetryConcentration.lean`**
   - `cgf_differential_ineq`: differential CGF inequality for $(M, a, b)$ self-bounding functions.
   - `cgf_le_of_isScaledSelfBounding`, `cgf_le_of_isScaledSelfBounding_of_pos` (Theorem 3 upper-tail CGF bound), `cgf_le_zero_div_one_add_third` (unconditional negative-$\lambda$ rational CGF bound on $-3/M < \lambda \leq 0$), and `not_cgf_le_of_isScaledSelfBounding_neg` (negative-$\lambda$ CGF counterexample).
   - `hasSubGammaMGF_sub_integral_of_isScaledSelfBounding`, `measureReal_sub_integral_ge_le` (Theorem 3(a)), and `measureReal_sub_integral_le_neg_subGamma_third`.
   - `measureReal_twoBoolSum_sub_integral_ge_le` and `measureReal_half_twoBoolSum_sub_integral_ge_le` (jointly inhabited instances on non-degenerate Bernoulli product spaces).

7. **`Papers/arxiv_2509_22375/ImprovedConcentration.lean`**
   - `cgf_le_deltaPlus`, `hasSubGammaMGF_sub_integral_deltaPlus`, and `measureReal_sub_integral_ge_le_deltaPlus` (Theorem 4(a)).
   - `measureReal_sub_integral_le_neg_of_third_le`, `measureReal_sub_integral_le_neg` (unconditional Theorem 3(b) symmetric lower-tail bounds), and `measureReal_twoBoolSum_sub_integral_le_neg`.
   - `cgf_le_zero_of_third_le`, `measureReal_sub_integral_le_neg_deltaMinus_of_third_le`, and `measureReal_sub_integral_le_neg_deltaMinus` (unconditional Theorem 4(b) improved lower-tail bounds with $\delta(a, M)_-$).
   - `measureReal_sub_integral_ge_le_of_le_tDeltaUpper` (Remark 2) and `measureReal_sub_integral_ge_le_of_numerical` (Remark 6).

8. **`Papers/arxiv_2509_22375/ScalingAndCorollaries.lean`**
   - `boucheronUpperConst`, `cgf_le_of_isSelfBounding_mcdiarmid`, `measureReal_sub_integral_ge_le_of_isSelfBounding_mcdiarmid`, `cgf_le_of_isSelfBounding_boucheron`, `measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron` (Theorem 1).
   - `measureReal_sub_integral_le_neg_of_isSelfBounding` (unconditional Theorem 2 for all $a, b \geq 0$ and $t > 0$) and `remark4_lower_tail_strict_improvement` (Remark 3).
   - `measureReal_div_const_sub_integral_ge_le`, `not_rescaled_b_eq_mul_of_one_lt`, `scaling_upper_eq_of_deltaPlus_eq_two_mul`, `scaling_upper_paper_formula_lt_of_deltaPlus_eq`, `scaling_upper_paper_threshold_iff`, `scaling_upper_paper_sufficient`, `scaling_lower_tail_strictly_better` (Section 3 scaling comparisons).

## Paper-to-Lean Index

| Paper Item (`Draft.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 (`def:(a,b)self-bounding`, lines 62–70) | `IsSelfBounding` |
| Definition 2 (`def:(M,a,b)self-bounding`, lines 72–80) | `IsScaledSelfBounding` |
| Remark 1 (lines 82–88) | `IsSelfBounding.isScaledSelfBounding_of_one_le`, `not_isScaledSelfBounding_of_isSelfBounding_lt_one` |
| Theorem 1 (`theorem:old_results_upper_tail`, lines 90–111) | `boucheronUpperConst`, `cgf_le_of_isSelfBounding_mcdiarmid`, `measureReal_sub_integral_ge_le_of_isSelfBounding_mcdiarmid`, `cgf_le_of_isSelfBounding_boucheron`, `measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron` |
| Theorem 2 (`theorem:old_results_lower_tail`, lines 113–119) | `measureReal_sub_integral_le_neg_of_isSelfBounding` |
| Theorem 3 (`theorem:M_symmetry`, lines 121–137) | `cgf_le_of_isScaledSelfBounding_of_pos`, `cgf_le_zero_div_one_add_third`, `hasSubGammaMGF_sub_integral_of_isScaledSelfBounding`, `measureReal_sub_integral_ge_le`, `measureReal_sub_integral_le_neg_subGamma_third`, `measureReal_sub_integral_le_neg_of_third_le`, `measureReal_sub_integral_le_neg`, `not_cgf_le_of_isScaledSelfBounding_neg` |
| Theorem 4 (`theorem:M_improved`, lines 148–172) | `deltaPlus`, `deltaMinus`, `cgf_le_deltaPlus`, `hasSubGammaMGF_sub_integral_deltaPlus`, `measureReal_sub_integral_ge_le_deltaPlus`, `measureReal_sub_integral_le_neg_deltaMinus_of_third_le`, `measureReal_sub_integral_le_neg_deltaMinus` |
| Remark 2 (`remark:t_delta`, lines 174–180) | `tDeltaUpper`, `measureReal_sub_integral_ge_le_of_le_tDeltaUpper` |
| Remark 3 (lines 182–184) | `remark4_lower_tail_strict_improvement` |
| Section 3 (`section:scaling`, lines 186–211) | `IsScaledSelfBounding.isSelfBounding_div_const`, `measureReal_div_const_sub_integral_ge_le`, `not_rescaled_b_eq_mul_of_one_lt`, `scaling_upper_eq_of_deltaPlus_eq_two_mul`, `scaling_upper_paper_formula_lt_of_deltaPlus_eq`, `scaling_upper_paper_threshold_iff`, `scaling_upper_paper_sufficient`, `scaling_lower_tail_strictly_better` |
| Theorem 5 (`theorem:sobolev`, lines 217–222) | `modified_log_sobolev_pi`, `modified_log_sobolev_iIndepFun` |
| Lemma 1 (`lemma:alpha_increasing`, lines 225–227) | `alpha`, `alpha_le_alpha_of_mem_Ioc` |
| Remark 4 (`remark:alpha_M`, lines 235–239) | `psi_neg_mul_le` |
| Theorem 6 (`theorem:Harris_inequality`, lines 241–249) | `harris_ineq_pi`, `harris_ineq_antitone_pi`, `harris_ineq_iIndepFun`, `harris_ineq_antitone_iIndepFun` |
| Corollary 1 (`corollary:cumulant_props`, lines 253–263) | `cgf_sub_integral_nonneg`, `hasDerivAt_cgf_sub_integral`, `deriv_cgf_sub_integral_nonneg_of_pos`, `deriv_cgf_sub_integral_nonpos_of_neg` |
| Theorem 7 (`theorem:optimisation_symmetry`, lines 290–313) | `lamStarUpper`, `lamStarLower`, `optimisation_upper_eq`, `sSup_optimisation_upper`, `optimisation_lower_eq`, `sSup_optimisation_lower` |
| Lemma 2 (`lemma:Boucheron_ODE`, lines 390–395) | `boucheron_ode_comparison` |
| Lemma 3 (`lemma:boucheron_second_proof`, lines 400–417) | `boucheron_second_comparison` |
| Remark 5 (lines 439–448) | `scaledSubGammaCGF`, `scaledSubGammaCGF_ode` |
| Remark 6 (`remark:improvement_upper_tail`, lines 583–601) | `tNumericalUpper`, `measureReal_sub_integral_ge_le_of_numerical` |
