module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.FiniteNetworkLaplace

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Network Characteristic Roots, Exact Laplace Algebra, and Boundary Asymptotics

This module formalizes the exact finite-$N$ algebraic theory of Section 6
of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`), connecting directly to the true finite-$N$ ODE zero-frequency
Laplace transforms `laplaceZeroS`, `laplaceZeroC`, and `laplaceZeroM` from
`Papers.arxiv_2508_19983.FiniteNetworkLaplace`.

## Main declarations

- `Papers.arxiv_2508_19983.omegaMu`, `Papers.arxiv_2508_19983.omegaDiscMu`,
  `Papers.arxiv_2508_19983.phiMuOne`, `Papers.arxiv_2508_19983.phiMuTwo`,
  `Papers.arxiv_2508_19983.coeffAMu`: $\mu$-shifted characteristic roots and particular
  coefficient, specializing at $\mu = 0$ to `omegaZero`, `omegaDisc`, `phiRate`, `phiRateTwo`, and
  `coeffAZero`, together with exact algebraic Lipschitz bounds and power limits as $\mu \to 0^+$.
- `Papers.arxiv_2508_19983.finiteF1`, `Papers.arxiv_2508_19983.finiteF2`,
  `Papers.arxiv_2508_19983.finiteStStSeq`: finite-$N$ boundary-value sequence solving the
  second-order recurrence with absorbing boundary $\tilde{n}_{N+1} = 0$ (Lemma `lem:exp stst N`).
- `Papers.arxiv_2508_19983.finitePsiN`, `Papers.arxiv_2508_19983.finiteGN`,
  `Papers.arxiv_2508_19983.finiteNormSum`, `Papers.arxiv_2508_19983.finiteNS`,
  `Papers.arxiv_2508_19983.laplaceZeroC_eq_finiteStStSeq`,
  `Papers.arxiv_2508_19983.laplaceZeroC_zero_eq_finiteGN_mul`,
  `Papers.arxiv_2508_19983.laplaceZeroS_eq_finiteNS`,
  `Papers.arxiv_2508_19983.finiteStSt_unique_sol`: exact identification of the finite-$N$ ODE
  Laplace transform with the closed-form algebraic solution and uniqueness for the full linear
  system (Lemma `lem:exp stst N complete`).
- `Papers.arxiv_2508_19983.lem_exp_stst_N_complete_written_erratum`: rational-valued
  counterexample showing that the written formula for $\hat{n}_S(0)$ in lines 1767–1771 of
  `main.tex` does not satisfy line 1775.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 6 (`\label{lem:exp stst N}`, `\eqref{eq nk rig}`, `\eqref{F}`): `finiteF1`, `finiteF2`,
  `finiteStStSeq`, `finiteStStSeq_zero`, `finiteStStSeq_last_succ`, `finiteStStSeq_recurrence`.
- Section 6: `finitePsiN`, `finiteGN`, `finiteNS`,
  `laplaceZeroC_eq_finiteStStSeq`, `laplaceZeroC_zero_eq_finiteGN_mul`,
  `laplaceZeroS_eq_finiteNS`, `finiteStSt_unique_sol`.

## Formalization Notes

In Section 6 (Lemma `\label{lem:exp stst N complete}`, lines 1767–1771 of `main.tex`), the written
expression for $\hat{n}_S(0)$ omits the reciprocal and contains coefficient typos in $C_N$
(`lem_exp_stst_N_complete_written_erratum`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### $\mu$-Shifted Characteristic Quantities and $\mu \to 0^+$ Limits -/

section MuShiftedCharacteristics

/-- Degradation-shifted characteristic sum $\Omega_\mu(0) = \Omega(0) + \mu$. -/
noncomputable def omegaMu (α E Δ σ μ : ℝ) : ℝ :=
  omegaZero α E Δ σ + μ

/-- Defining equality for `omegaMu`. -/
theorem omegaMu_def (α E Δ σ μ : ℝ) :
    omegaMu α E Δ σ μ = omegaZero α E Δ σ + μ := rfl

/-- Specialization of `omegaMu` at $\mu = 0$. -/
@[simp]
theorem omegaMu_zero (α E Δ σ : ℝ) : omegaMu α E Δ σ 0 = omegaZero α E Δ σ := by
  simp [omegaMu_def]

/-- Positivity of $\Omega_\mu(0)$ for $\alpha > 0, \mu \ge 0$. -/
theorem omegaMu_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < omegaMu α E Δ σ μ := by
  rw [omegaMu_def]
  linarith [omegaZero_pos hα E Δ σ]

/-- Degradation-shifted discriminant $\Omega_\mu(0)^2 - 4\alpha^2 e^{\Delta + E}$. -/
noncomputable def omegaDiscMu (α E Δ σ μ : ℝ) : ℝ :=
  omegaMu α E Δ σ μ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E)

/-- Defining equality for `omegaDiscMu`. -/
theorem omegaDiscMu_def (α E Δ σ μ : ℝ) :
    omegaDiscMu α E Δ σ μ = omegaMu α E Δ σ μ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E) := rfl

/-- Specialization of `omegaDiscMu` at $\mu = 0$. -/
@[simp]
theorem omegaDiscMu_zero (α E Δ σ : ℝ) : omegaDiscMu α E Δ σ 0 = omegaDisc α E Δ σ := by
  simp [omegaDiscMu_def, omegaDisc_def]

/-- Sum-of-squares decomposition for `omegaDiscMu`. -/
theorem omegaDiscMu_eq_sq_add (α E Δ σ μ : ℝ) :
    omegaDiscMu α E Δ σ μ =
      (Real.exp σ + μ + α * (Real.exp Δ - Real.exp E)) ^ 2 +
        4 * α * (Real.exp σ + μ) * Real.exp E := by
  rw [omegaDiscMu_def, omegaMu_def, omegaZero_def, Real.exp_add]
  ring

/-- Positivity of `omegaDiscMu` for $\alpha > 0, \mu \ge 0$. -/
theorem omegaDiscMu_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < omegaDiscMu α E Δ σ μ := by
  rw [omegaDiscMu_eq_sq_add]
  have h1 : 0 < Real.exp σ + μ := by linarith [Real.exp_pos σ]
  positivity

/-- Monotonicity lower bound $\Omega(0)^2 - 4\alpha^2 e^{\Delta+E} \le
\Omega_\mu(0)^2 - 4\alpha^2 e^{\Delta+E}$ for $\alpha > 0, \mu \ge 0$. -/
theorem omegaDisc_le_omegaDiscMu {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    omegaDisc α E Δ σ ≤ omegaDiscMu α E Δ σ μ := by
  rw [omegaDisc_def, omegaDiscMu_def, omegaMu_def]
  have hω : 0 < omegaZero α E Δ σ := omegaZero_pos hα E Δ σ
  nlinarith

/-- Smaller $\mu$-shifted characteristic root
$\varphi_{1,\mu} = \frac{\Omega_\mu(0) - \sqrt{\Omega_\mu(0)^2 - 4\alpha^2 e^{\Delta + E}}}
{2\alpha}$. -/
noncomputable def phiMuOne (α E Δ σ μ : ℝ) : ℝ :=
  (omegaMu α E Δ σ μ - Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α)

/-- Defining equality for `phiMuOne`. -/
theorem phiMuOne_def (α E Δ σ μ : ℝ) :
    phiMuOne α E Δ σ μ = (omegaMu α E Δ σ μ - Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α) := rfl

/-- Specialization of `phiMuOne` at $\mu = 0$. -/
@[simp]
theorem phiMuOne_zero (α E Δ σ : ℝ) : phiMuOne α E Δ σ 0 = phiRate α E Δ σ := by
  simp [phiMuOne_def, phiRate_def]

/-- Larger $\mu$-shifted characteristic root
$\varphi_{2,\mu} = \frac{\Omega_\mu(0) + \sqrt{\Omega_\mu(0)^2 - 4\alpha^2 e^{\Delta + E}}}
{2\alpha}$. -/
noncomputable def phiMuTwo (α E Δ σ μ : ℝ) : ℝ :=
  (omegaMu α E Δ σ μ + Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α)

/-- Defining equality for `phiMuTwo`. -/
theorem phiMuTwo_def (α E Δ σ μ : ℝ) :
    phiMuTwo α E Δ σ μ = (omegaMu α E Δ σ μ + Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α) := rfl

/-- Specialization of `phiMuTwo` at $\mu = 0$. -/
@[simp]
theorem phiMuTwo_zero (α E Δ σ : ℝ) : phiMuTwo α E Δ σ 0 = phiRateTwo α E Δ σ := by
  simp [phiMuTwo_def, phiRateTwo_def]

/-- Degradation-shifted particular-solution coefficient
$A_\mu = (\mu + e^\sigma - \alpha(e^\Delta - 1)(e^E - 1))^{-1}$. -/
noncomputable def coeffAMu (α E Δ σ μ : ℝ) : ℝ :=
  (μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹

/-- Defining equality for `coeffAMu`. -/
theorem coeffAMu_def (α E Δ σ μ : ℝ) :
    coeffAMu α E Δ σ μ = (μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹ := rfl

/-- Specialization of `coeffAMu` at $\mu = 0$. -/
@[simp]
theorem coeffAMu_zero (α E Δ σ : ℝ) : coeffAMu α E Δ σ 0 = coeffAZero α E Δ σ := by
  simp [coeffAMu_def, coeffAZero_def]

/-- Product identity $\varphi_{1,\mu} \varphi_{2,\mu} = e^{\Delta + E}$. -/
theorem phiMuOne_mul_phiMuTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiMuOne α E Δ σ μ * phiMuTwo α E Δ σ μ = Real.exp (Δ + E) := by
  rw [phiMuOne_def, phiMuTwo_def]
  have hsq : Real.sqrt (omegaDiscMu α E Δ σ μ) ^ 2 = omegaDiscMu α E Δ σ μ :=
    Real.sq_sqrt (omegaDiscMu_pos hα E Δ σ hμ).le
  calc
    ((omegaMu α E Δ σ μ - Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α)) *
        ((omegaMu α E Δ σ μ + Real.sqrt (omegaDiscMu α E Δ σ μ)) / (2 * α))
      = (omegaMu α E Δ σ μ ^ 2 - Real.sqrt (omegaDiscMu α E Δ σ μ) ^ 2) / (4 * α ^ 2) := by ring
    _ = (omegaMu α E Δ σ μ ^ 2 - omegaDiscMu α E Δ σ μ) / (4 * α ^ 2) := by rw [hsq]
    _ = (4 * α ^ 2 * Real.exp (Δ + E)) / (4 * α ^ 2) := by rw [omegaDiscMu_def]; ring
    _ = Real.exp (Δ + E) := by field_simp [hα.ne']

/-- Sum identity $\varphi_{1,\mu} + \varphi_{2,\mu} = \Omega_\mu(0)/\alpha$. -/
theorem phiMuOne_add_phiMuTwo {α : ℝ} (hα : 0 < α) (E Δ σ μ : ℝ) :
    phiMuOne α E Δ σ μ + phiMuTwo α E Δ σ μ = omegaMu α E Δ σ μ / α := by
  rw [phiMuOne_def, phiMuTwo_def]
  field_simp [hα.ne']
  ring

/-- Quadratic equation for $\varphi_{1,\mu}$. -/
theorem phiMuOne_quadratic {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    α * phiMuOne α E Δ σ μ ^ 2 - omegaMu α E Δ σ μ * phiMuOne α E Δ σ μ +
      α * Real.exp (Δ + E) = 0 := by
  have hprod := phiMuOne_mul_phiMuTwo hα E Δ σ hμ
  have hsum := phiMuOne_add_phiMuTwo hα E Δ σ μ
  calc
    α * phiMuOne α E Δ σ μ ^ 2 - omegaMu α E Δ σ μ * phiMuOne α E Δ σ μ + α * Real.exp (Δ + E)
      = α * phiMuOne α E Δ σ μ ^ 2 - α * (phiMuOne α E Δ σ μ + phiMuTwo α E Δ σ μ) *
          phiMuOne α E Δ σ μ + α * (phiMuOne α E Δ σ μ * phiMuTwo α E Δ σ μ) := by
          rw [hsum, hprod]; field_simp [hα.ne']
    _ = 0 := by ring

/-- Quadratic equation for $\varphi_{2,\mu}$. -/
theorem phiMuTwo_quadratic {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    α * phiMuTwo α E Δ σ μ ^ 2 - omegaMu α E Δ σ μ * phiMuTwo α E Δ σ μ +
      α * Real.exp (Δ + E) = 0 := by
  have hprod := phiMuOne_mul_phiMuTwo hα E Δ σ hμ
  have hsum := phiMuOne_add_phiMuTwo hα E Δ σ μ
  calc
    α * phiMuTwo α E Δ σ μ ^ 2 - omegaMu α E Δ σ μ * phiMuTwo α E Δ σ μ + α * Real.exp (Δ + E)
      = α * phiMuTwo α E Δ σ μ ^ 2 - α * (phiMuOne α E Δ σ μ + phiMuTwo α E Δ σ μ) *
          phiMuTwo α E Δ σ μ + α * (phiMuOne α E Δ σ μ * phiMuTwo α E Δ σ μ) := by
          rw [hsum, hprod]; field_simp [hα.ne']
    _ = 0 := by ring

/-- Rationalized form of `phiMuOne`. -/
theorem phiMuOne_eq_div {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiMuOne α E Δ σ μ =
      2 * α * Real.exp (Δ + E) / (omegaMu α E Δ σ μ + Real.sqrt (omegaDiscMu α E Δ σ μ)) := by
  have h2pos : 0 < phiMuTwo α E Δ σ μ := by
    rw [phiMuTwo_def]
    exact div_pos (add_pos_of_pos_of_nonneg (omegaMu_pos hα E Δ σ hμ) (Real.sqrt_nonneg _))
      (by positivity)
  have hprod := phiMuOne_mul_phiMuTwo hα E Δ σ hμ
  have h1 : phiMuOne α E Δ σ μ = Real.exp (Δ + E) / phiMuTwo α E Δ σ μ :=
    eq_div_of_mul_eq h2pos.ne' hprod
  rw [h1, phiMuTwo_def]
  field_simp [hα.ne']

/-- Strict positivity of $\varphi_{1,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiMuOne_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < phiMuOne α E Δ σ μ := by
  rw [phiMuOne_eq_div hα E Δ σ hμ]
  exact div_pos (by positivity)
    (add_pos_of_pos_of_nonneg (omegaMu_pos hα E Δ σ hμ) (Real.sqrt_nonneg _))

/-- Strict upper bound $\varphi_{1,\mu} < e^E$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiMuOne_lt_exp {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiMuOne α E Δ σ μ < Real.exp E := by
  rw [phiMuOne_def, div_lt_iff₀ (by positivity), sub_lt_comm]
  by_cases hle : omegaMu α E Δ σ μ - Real.exp E * (2 * α) ≤ 0
  · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (omegaDiscMu_pos hα E Δ σ hμ))
  · push Not at hle
    rw [← Real.sqrt_sq hle.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [omegaDiscMu_eq_sq_add, omegaMu_def, omegaZero_def]
    have h1 : 0 < Real.exp σ + μ := by linarith [Real.exp_pos σ]
    have hpos : 0 < 4 * α * (Real.exp σ + μ) * Real.exp E := by positivity
    nlinarith

/-- Strict lower bound $e^E < \varphi_{2,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem exp_lt_phiMuTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.exp E < phiMuTwo α E Δ σ μ := by
  rw [phiMuTwo_def, lt_div_iff₀ (by positivity)]
  have hsub : Real.exp E * (2 * α) - omegaMu α E Δ σ μ < Real.sqrt (omegaDiscMu α E Δ σ μ) := by
    by_cases hle : Real.exp E * (2 * α) - omegaMu α E Δ σ μ ≤ 0
    · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (omegaDiscMu_pos hα E Δ σ hμ))
    · push Not at hle
      rw [← Real.sqrt_sq hle.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [omegaDiscMu_eq_sq_add, omegaMu_def, omegaZero_def]
      have h1 : 0 < Real.exp σ + μ := by linarith [Real.exp_pos σ]
      have hpos : 0 < 4 * α * (Real.exp σ + μ) * Real.exp E := by positivity
      nlinarith
  linarith

/-- Strict positivity of $\varphi_{2,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiMuTwo_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < phiMuTwo α E Δ σ μ :=
  (Real.exp_pos E).trans (exp_lt_phiMuTwo hα E Δ σ hμ)

/-- Strict root separation $\varphi_{1,\mu} < \varphi_{2,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiMuOne_lt_phiMuTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiMuOne α E Δ σ μ < phiMuTwo α E Δ σ μ :=
  (phiMuOne_lt_exp hα E Δ σ hμ).trans (exp_lt_phiMuTwo hα E Δ σ hμ)

/-- Monotonicity $\varphi_{1,\mu} \le \varphi(\sigma)$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiMuOne_le_phiRate {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiMuOne α E Δ σ μ ≤ phiRate α E Δ σ := by
  rw [phiMuOne_eq_div hα E Δ σ hμ, phiRate_eq_div hα E Δ σ]
  refine div_le_div_of_nonneg_left (by positivity)
    (add_pos_of_pos_of_nonneg (omegaZero_pos hα E Δ σ) (Real.sqrt_nonneg _)) ?_
  have h1 : omegaZero α E Δ σ ≤ omegaMu α E Δ σ μ := by rw [omegaMu_def]; linarith
  have h2 : Real.sqrt (omegaDisc α E Δ σ) ≤ Real.sqrt (omegaDiscMu α E Δ σ μ) :=
    Real.sqrt_le_sqrt (omegaDisc_le_omegaDiscMu hα E Δ σ hμ)
  linarith

/-- Monotonicity $\varphi_2(\sigma) \le \varphi_{2,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem phiRateTwo_le_phiMuTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiRateTwo α E Δ σ ≤ phiMuTwo α E Δ σ μ := by
  rw [phiRateTwo_def, phiMuTwo_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : omegaZero α E Δ σ ≤ omegaMu α E Δ σ μ := by rw [omegaMu_def]; linarith
  have h2 : Real.sqrt (omegaDisc α E Δ σ) ≤ Real.sqrt (omegaDiscMu α E Δ σ μ) :=
    Real.sqrt_le_sqrt (omegaDisc_le_omegaDiscMu hα E Δ σ hμ)
  linarith

/-- Global algebraic Lipschitz bound on $\varphi_{1,\mu}$ for all $\mu \ge 0$:
$0 \le \varphi(\sigma) - \varphi_{1,\mu} \le \frac{\varphi(\sigma)}{\sqrt{\Omega(0)^2 -
4\alpha^2 e^{\Delta+E}}} \mu$. -/
theorem phiRate_sub_phiMuOne_le {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    phiRate α E Δ σ - phiMuOne α E Δ σ μ ≤
      (phiRate α E Δ σ / Real.sqrt (omegaDisc α E Δ σ)) * μ := by
  set ω₀ : ℝ := omegaZero α E Δ σ
  set ωμ : ℝ := omegaMu α E Δ σ μ
  set D₀ : ℝ := Real.sqrt (omegaDisc α E Δ σ)
  set Dμ : ℝ := Real.sqrt (omegaDiscMu α E Δ σ μ)
  have hω₀ : 0 < ω₀ := omegaZero_pos hα E Δ σ
  have hωμ : 0 < ωμ := omegaMu_pos hα E Δ σ hμ
  have hD₀ : 0 < D₀ := Real.sqrt_pos.mpr (omegaDisc_pos hα E Δ σ)
  have hDμ : 0 < Dμ := Real.sqrt_pos.mpr (omegaDiscMu_pos hα E Δ σ hμ)
  have hD₀_sq : D₀ ^ 2 = ω₀ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E) :=
    Real.sq_sqrt (omegaDisc_pos hα E Δ σ).le
  have hDμ_sq : Dμ ^ 2 = ωμ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E) :=
    Real.sq_sqrt (omegaDiscMu_pos hα E Δ σ hμ).le
  have hω_le : ω₀ ≤ ωμ := by dsimp [ω₀, ωμ]; rw [omegaMu_def]; linarith
  have hcross_sq : (ωμ * D₀) ^ 2 ≤ (ω₀ * Dμ) ^ 2 := by
    have hdiff : (ω₀ * Dμ) ^ 2 - (ωμ * D₀) ^ 2 =
        4 * α ^ 2 * Real.exp (Δ + E) * (ωμ ^ 2 - ω₀ ^ 2) := by
      have h1 : (ω₀ * Dμ) ^ 2 = ω₀ ^ 2 * Dμ ^ 2 := by ring
      have h2 : (ωμ * D₀) ^ 2 = ωμ ^ 2 * D₀ ^ 2 := by ring
      rw [h1, h2, hDμ_sq, hD₀_sq]; ring
    have hnonneg : 0 ≤ 4 * α ^ 2 * Real.exp (Δ + E) * (ωμ ^ 2 - ω₀ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hcross : ωμ * D₀ ≤ ω₀ * Dμ := by nlinarith [mul_pos hωμ hD₀, mul_pos hω₀ hDμ]
  have hD_diff_mul : (Dμ - D₀) * (Dμ + D₀) = μ * (ωμ + ω₀) := by
    have h1 : (Dμ - D₀) * (Dμ + D₀) = Dμ ^ 2 - D₀ ^ 2 := by ring
    rw [h1, hDμ_sq, hD₀_sq]
    have hω_eq : ωμ = ω₀ + μ := rfl
    rw [hω_eq]; ring
  have hD_bound : (Dμ - D₀) * D₀ ≤ μ * ω₀ := by
    have h1 : (Dμ - D₀) * D₀ * (Dμ + D₀) ≤ μ * ω₀ * (Dμ + D₀) := by
      have h2 : (Dμ - D₀) * D₀ * (Dμ + D₀) = μ * (ωμ + ω₀) * D₀ := by
        calc
          (Dμ - D₀) * D₀ * (Dμ + D₀) = (Dμ - D₀) * (Dμ + D₀) * D₀ := by ring
          _ = μ * (ωμ + ω₀) * D₀ := by rw [hD_diff_mul]
      rw [h2]
      nlinarith
    exact le_of_mul_le_mul_right h1 (add_pos hDμ hD₀)
  have hsub_eq : phiRate α E Δ σ - phiMuOne α E Δ σ μ = ((Dμ - D₀) - μ) / (2 * α) := by
    rw [phiRate_def, phiMuOne_def]
    have hω_eq : ωμ = ω₀ + μ := rfl
    change (ω₀ - D₀) / (2 * α) - (ωμ - Dμ) / (2 * α) = _
    rw [hω_eq]; ring
  rw [hsub_eq, phiRate_def]
  change ((Dμ - D₀) - μ) / (2 * α) ≤ (((ω₀ - D₀) / (2 * α)) / D₀) * μ
  have hα2 : 0 < 2 * α := by positivity
  rw [div_le_iff₀ hα2]
  have hrhs : (((ω₀ - D₀) / (2 * α)) / D₀) * μ * (2 * α) = ((ω₀ - D₀) * μ) / D₀ := by
    field_simp [hα.ne', hD₀.ne']
  rw [hrhs, le_div_iff₀ hD₀]
  linarith

/-- Continuity of $\mu \mapsto \varphi_{1,\mu}$ at $\mu = 0$. -/
theorem tendsto_phiMuOne_zero (α E Δ σ : ℝ) :
    Tendsto (fun μ ↦ phiMuOne α E Δ σ μ) (𝓝 0) (𝓝 (phiRate α E Δ σ)) := by
  have hcont : Continuous (fun μ ↦ phiMuOne α E Δ σ μ) := by
    unfold phiMuOne omegaDiscMu omegaMu
    fun_prop
  simpa [phiMuOne_zero] using hcont.tendsto 0

/-- Continuity of $\mu \mapsto \varphi_{2,\mu}$ at $\mu = 0$. -/
theorem tendsto_phiMuTwo_zero (α E Δ σ : ℝ) :
    Tendsto (fun μ ↦ phiMuTwo α E Δ σ μ) (𝓝 0) (𝓝 (phiRateTwo α E Δ σ)) := by
  have hcont : Continuous (fun μ ↦ phiMuTwo α E Δ σ μ) := by
    unfold phiMuTwo omegaDiscMu omegaMu
    fun_prop
  simpa [phiMuTwo_zero] using hcont.tendsto 0

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h2 : (1 - (N : ℝ) * x) * (1 - x) ≤ (1 - x) ^ N * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    push_cast
    nlinarith

/-- Exponentially small $\mu(N) \sim e^{-b N}$ ($b > 0$) implies $N \mu(N) \to 0$. -/
theorem tendsto_nat_mul_mu_zero {b : ℝ} (hb : 0 < b) {μ : ℕ → ℝ}
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * μ N) atTop (𝓝 0) := by
  have hNexp : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-b * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
    have hcongr : (fun N : ℕ ↦ (N : ℝ) * Real.exp (-b * (N : ℝ))) =
        fun N : ℕ ↦ b⁻¹ * ((b * (N : ℝ)) * Real.exp (-(b * (N : ℝ)))) := by
      ext N
      have hneg : -(b * (N : ℝ)) = -b * (N : ℝ) := by ring
      rw [hneg]; field_simp [hb.ne']
    rw [hcongr]
    simpa using h2.const_mul b⁻¹
  have hcongr : (fun N : ℕ ↦ (N : ℝ) * μ N) =
      fun N : ℕ ↦ (μ N / Real.exp (-b * (N : ℝ))) * ((N : ℝ) * Real.exp (-b * (N : ℝ))) := by
    ext N
    have hexp : Real.exp (-b * (N : ℝ)) ≠ 0 := Real.exp_ne_zero _
    field_simp
  rw [hcongr]
  simpa using hμ_asymp.mul hNexp

/-- Exponentially small $\mu(N) \sim e^{-b N}$ ($b > 0$) implies $\mu(N) \to 0$. -/
theorem tendsto_mu_zero {b : ℝ} (hb : 0 < b) {μ : ℕ → ℝ}
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto μ atTop (𝓝 0) := by
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-b * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_natCast_atTop_atTop)
  have hcongr : μ = fun N : ℕ ↦ (μ N / Real.exp (-b * (N : ℝ))) * Real.exp (-b * (N : ℝ)) := by
    ext N
    exact (div_mul_cancel₀ (μ N) (Real.exp_ne_zero _)).symm
  rw [hcongr]
  simpa using hμ_asymp.mul hexp

/-- Power stability of $\varphi_{1,\mu(N)}$: if $\mu(N) > 0$ and $\mu(N) \sim e^{-b N}$ with
$b > 0$, then $(\varphi_{1,\mu(N)} / \varphi(\sigma))^N \to 1$ as $N \to \infty$. -/
theorem tendsto_pow_phiMuOne_div_phiRate {α b : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (hb : 0 < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N) atTop (𝓝 1) := by
  set D₀ : ℝ := Real.sqrt (omegaDisc α E Δ σ)
  have hD₀ : 0 < D₀ := Real.sqrt_pos.mpr (omegaDisc_pos hα E Δ σ)
  have hφ₀ : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hμ0 : Tendsto μ atTop (𝓝 0) := tendsto_mu_zero hb hμ_asymp
  have hNμ0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * μ N) atTop (𝓝 0) :=
    tendsto_nat_mul_mu_zero hb hμ_asymp
  have hlower : Tendsto (fun N : ℕ ↦ 1 - ((N : ℝ) * μ N) / D₀) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hNμ0.div_const D₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ0.eventually (gt_mem_nhds hD₀)] with N hN
    have hμN : 0 ≤ μ N := (hμ_pos N).le
    have hx1 : μ N / D₀ ≤ 1 := (div_le_one hD₀).mpr hN.le
    have hlip := phiRate_sub_phiMuOne_le hα E Δ σ hμN
    have hrat_lb : 1 - μ N / D₀ ≤ phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ := by
      have h1 : 1 - phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ ≤ μ N / D₀ := by
        rw [one_sub_div hφ₀.ne', div_le_iff₀ hφ₀]
        calc
          phiRate α E Δ σ - phiMuOne α E Δ σ (μ N)
            ≤ (phiRate α E Δ σ / D₀) * μ N := hlip
          _ = μ N / D₀ * phiRate α E Δ σ := by ring
      linarith
    have hpow_le : (1 - μ N / D₀) ^ N ≤ (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx1) hrat_lb N
    have hbern := one_sub_mul_le_one_sub_pow hx1 N
    have hmul : (N : ℝ) * (μ N / D₀) = (N : ℝ) * μ N / D₀ := by ring
    rw [hmul] at hbern
    exact hbern.trans hpow_le
  · filter_upwards with N
    have hle : phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ ≤ 1 :=
      (div_le_one hφ₀).mpr (phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le)
    have hnn : 0 ≤ phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ :=
      div_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le hφ₀.le
    exact pow_le_one₀ hnn hle

/-- Power stability of $\varphi_{2,\mu(N)}$: $(\varphi_{2,\mu(N)} / \varphi_2(\sigma))^N \to 1$. -/
theorem tendsto_pow_phiMuTwo_div_phiRateTwo {α b : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (hb : 0 < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (phiMuTwo α E Δ σ (μ N) / phiRateTwo α E Δ σ) ^ N) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_phiMuOne_div_phiRate hα E Δ σ hb hμ_pos hμ_asymp).inv₀ one_ne_zero
  simp only [inv_one] at h1
  refine h1.congr fun N ↦ ?_
  have hprod0 := phiRate_mul_phiRateTwo hα E Δ σ
  have hprodμ := phiMuOne_mul_phiMuTwo hα E Δ σ (hμ_pos N).le
  have h1pos : 0 < phiMuOne α E Δ σ (μ N) := phiMuOne_pos hα E Δ σ (hμ_pos N).le
  have h2pos : 0 < phiRateTwo α E Δ σ := (Real.exp_pos E).trans (exp_lt_phiRateTwo hα E Δ σ)
  have hrat : (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ)⁻¹ =
      phiMuTwo α E Δ σ (μ N) / phiRateTwo α E Δ σ := by
    rw [inv_div]
    have h0pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
    rw [div_eq_div_iff h1pos.ne' h2pos.ne']
    linarith
  rw [← inv_pow, hrat]

/-- At the critical threshold $\Delta = \Delta_c(\sigma)$, `coeffAMu` equals $\mu^{-1}$. -/
theorem coeffAMu_crit {α E : ℝ} (hα : 0 < α) (hE : 0 < E) {Δ σ : ℝ}
    (hΔ : Δ = critDelta α E σ) (μ : ℝ) :
    coeffAMu α E Δ σ μ = μ⁻¹ := by
  have hzero : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = 0 := by
    by_contra hne
    exact ((denomAZero_ne_zero_iff hα hE Δ σ).mp hne) hΔ
  rw [coeffAMu_def]
  congr 1
  linarith

/-- Singularity-free identity at $\Delta = \Delta_c(\sigma)$:
$\frac{1 - \varphi_{1,\mu}}{\mu} = \frac{\varphi_{1,\mu}}{\alpha(e^{E+\Delta} - \varphi_{1,\mu})}$.
-/
theorem one_sub_phiMuOne_div_mu_crit {α E : ℝ} (hα : 0 < α) (hE : 0 < E) {Δ σ : ℝ}
    (hΔ : Δ = critDelta α E σ) {μ : ℝ} (hμ : 0 < μ) :
    (1 - phiMuOne α E Δ σ μ) / μ =
      phiMuOne α E Δ σ μ / (α * (Real.exp (E + Δ) - phiMuOne α E Δ σ μ)) := by
  have hω : omegaZero α E Δ σ = α * (1 + Real.exp (E + Δ)) := by
    subst hΔ
    rw [omegaZero_def, Real.exp_add, exp_critDelta hα hE σ]
    have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
    have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
    field_simp; ring
  have hquad := phiMuOne_quadratic hα E Δ σ hμ.le
  rw [omegaMu_def, hω] at hquad
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hφ_lt : phiMuOne α E Δ σ μ < Real.exp (E + Δ) :=
    (phiMuOne_lt_exp hα E Δ σ hμ.le).trans (Real.exp_lt_exp.mpr (by linarith))
  have hden_ne : α * (Real.exp (E + Δ) - phiMuOne α E Δ σ μ) ≠ 0 :=
    mul_ne_zero hα.ne' (sub_pos.mpr hφ_lt).ne'
  rw [div_eq_div_iff hμ.ne' hden_ne]
  have hcomm : Real.exp (Δ + E) = Real.exp (E + Δ) := by rw [add_comm]
  rw [hcomm] at hquad
  linarith

/-- Singularity-free power identity at $\Delta = \Delta_c(\sigma)$:
$\frac{1 - \varphi_{1,\mu}^k}{\mu} =
\frac{\varphi_{1,\mu}}{\alpha(e^{E+\Delta} - \varphi_{1,\mu})} \sum_{j=0}^{k-1} \varphi_{1,\mu}^j$.
-/
theorem one_sub_phiMuOne_pow_div_mu_crit {α E : ℝ} (hα : 0 < α) (hE : 0 < E) {Δ σ : ℝ}
    (hΔ : Δ = critDelta α E σ) {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    (1 - phiMuOne α E Δ σ μ ^ k) / μ =
      (phiMuOne α E Δ σ μ / (α * (Real.exp (E + Δ) - phiMuOne α E Δ σ μ))) *
        ∑ j ∈ Finset.range k, phiMuOne α E Δ σ μ ^ j := by
  have hgeom : 1 - phiMuOne α E Δ σ μ ^ k =
      (1 - phiMuOne α E Δ σ μ) * ∑ j ∈ Finset.range k, phiMuOne α E Δ σ μ ^ j := by
    have h := mul_geom_sum (phiMuOne α E Δ σ μ) k
    linarith
  rw [hgeom, mul_div_right_comm, one_sub_phiMuOne_div_mu_crit hα hE hΔ hμ]

end MuShiftedCharacteristics

/-! ### Lemma `lem:exp stst N`: Finite-$N$ Boundary-Value Sequence -/

section FiniteRecurrenceSequence

/-- Coefficient $F_1(N)$ in the finite-$N$ exact recurrence formula `\eqref{F}`. -/
noncomputable def finiteF1 (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) : ℝ :=
  (coeffAMu α E Δ σ μ * nS + (n0 - coeffAMu α E Δ σ μ * nS) * phiMuTwo α E Δ σ μ ^ (N + 1)) /
    (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1))

/-- Defining equality for `finiteF1`. -/
theorem finiteF1_def (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) :
    finiteF1 α E Δ σ μ N nS n0 =
      (coeffAMu α E Δ σ μ * nS + (n0 - coeffAMu α E Δ σ μ * nS) * phiMuTwo α E Δ σ μ ^ (N + 1)) /
        (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) := rfl

/-- Coefficient $F_2(N)$ in the finite-$N$ exact recurrence formula `\eqref{F}`. -/
noncomputable def finiteF2 (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) : ℝ :=
  (coeffAMu α E Δ σ μ * nS + (n0 - coeffAMu α E Δ σ μ * nS) * phiMuOne α E Δ σ μ ^ (N + 1)) /
    (phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1))

/-- Defining equality for `finiteF2`. -/
theorem finiteF2_def (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) :
    finiteF2 α E Δ σ μ N nS n0 =
      (coeffAMu α E Δ σ μ * nS + (n0 - coeffAMu α E Δ σ μ * nS) * phiMuOne α E Δ σ μ ^ (N + 1)) /
        (phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1)) := rfl

/-- Exact finite-$N$ sequence `\eqref{eq nk rig}`:
$\hat{n}_k(0) = e^{-k E}\bigl(A_\mu n_S + F_1(N)\varphi_{1,\mu}^k + F_2(N)\varphi_{2,\mu}^k\bigr)$.
-/
noncomputable def finiteStStSeq (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * E) *
    (coeffAMu α E Δ σ μ * nS +
      finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ ^ k +
      finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ ^ k)

/-- Defining equality for `finiteStStSeq`. -/
theorem finiteStStSeq_def (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 : ℝ) (k : ℕ) :
    finiteStStSeq α E Δ σ μ N nS n0 k =
      Real.exp (-(k : ℝ) * E) *
        (coeffAMu α E Δ σ μ * nS +
          finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ ^ k +
          finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ ^ k) := rfl

/-- Positivity of the Wronskian denominator $\varphi_{2,\mu}^{N+1} - \varphi_{1,\mu}^{N+1} > 0$. -/
theorem phiMuTwo_pow_sub_phiMuOne_pow_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    0 < phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) := by
  have h1 : 0 ≤ phiMuOne α E Δ σ μ := (phiMuOne_pos hα E Δ σ hμ).le
  have hlt : phiMuOne α E Δ σ μ < phiMuTwo α E Δ σ μ := phiMuOne_lt_phiMuTwo hα E Δ σ hμ
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt h1 (Nat.succ_ne_zero N))

/-- Boundary value at $k = 0$: `finiteStStSeq ... 0 = n0`. -/
theorem finiteStStSeq_zero {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (N : ℕ) (nS n0 : ℝ) :
    finiteStStSeq α E Δ σ μ N nS n0 0 = n0 := by
  rw [finiteStStSeq_def, finiteF1_def, finiteF2_def]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, pow_zero, mul_one]
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  have hden' : phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1) ≠ 0 := by
    intro h; exact hden (by linarith)
  field_simp [hden, hden']
  ring

/-- Absorbing boundary value at $k = N + 1$: `finiteStStSeq ... (N + 1) = 0`. -/
theorem finiteStStSeq_last_succ {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (N : ℕ) (nS n0 : ℝ) :
    finiteStStSeq α E Δ σ μ N nS n0 (N + 1) = 0 := by
  rw [finiteStStSeq_def, finiteF1_def, finiteF2_def]
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  have hden' : phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1) ≠ 0 := by
    intro h; exact hden (by linarith)
  suffices h : coeffAMu α E Δ σ μ * nS +
      (coeffAMu α E Δ σ μ * nS +
        (n0 - coeffAMu α E Δ σ μ * nS) * phiMuTwo α E Δ σ μ ^ (N + 1)) /
        (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) *
        phiMuOne α E Δ σ μ ^ (N + 1) +
      (coeffAMu α E Δ σ μ * nS +
        (n0 - coeffAMu α E Δ σ μ * nS) * phiMuOne α E Δ σ μ ^ (N + 1)) /
        (phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1)) *
        phiMuTwo α E Δ σ μ ^ (N + 1) = 0 by
    rw [h, mul_zero]
  field_simp [hden, hden']
  ring

/-- Second-order interior recurrence for `finiteStStSeq` (Lemma `lem:exp stst N` with general
$\mu \ge 0$): for every $k \ge 1$ and nonvanishing `denomAMu`,
$\Omega_\mu(0)\tilde{n}_k = e^{-k E} n_S + \alpha e^E \tilde{n}_{k+1} + \alpha e^\Delta
\tilde{n}_{k-1}$. -/
theorem finiteStStSeq_recurrence {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0)
    (N : ℕ) (nS n0 : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    omegaMu α E Δ σ μ * finiteStStSeq α E Δ σ μ N nS n0 k =
      Real.exp (-(k : ℝ) * E) * nS +
        α * Real.exp E * finiteStStSeq α E Δ σ μ N nS n0 (k + 1) +
        α * Real.exp Δ * finiteStStSeq α E Δ σ μ N nS n0 (k - 1) := by
  set φ₁ : ℝ := phiMuOne α E Δ σ μ
  set φ₂ : ℝ := phiMuTwo α E Δ σ μ
  set A : ℝ := coeffAMu α E Δ σ μ
  set F₁ : ℝ := finiteF1 α E Δ σ μ N nS n0
  set F₂ : ℝ := finiteF2 α E Δ σ μ N nS n0
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΔE : Real.exp Δ * Real.exp E = Real.exp (Δ + E) := (Real.exp_add Δ E).symm
  have hexp_succ : Real.exp (-((k + 1 : ℕ) : ℝ) * E) =
      Real.exp (-(k : ℝ) * E) * Real.exp (-E) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_pred : Real.exp (-((k - 1 : ℕ) : ℝ) * E) =
      Real.exp (-(k : ℝ) * E) * Real.exp E := by
    rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hk]; ring
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hφ1_cur : φ₁ ^ k = φ₁ ^ (k - 1) * φ₁ := by conv_lhs => rw [← hk_sub, pow_succ]
  have hφ1_succ : φ₁ ^ (k + 1) = φ₁ ^ (k - 1) * φ₁ ^ 2 := by rw [pow_succ, hφ1_cur]; ring
  have hφ2_cur : φ₂ ^ k = φ₂ ^ (k - 1) * φ₂ := by conv_lhs => rw [← hk_sub, pow_succ]
  have hφ2_succ : φ₂ ^ (k + 1) = φ₂ ^ (k - 1) * φ₂ ^ 2 := by rw [pow_succ, hφ2_cur]; ring
  have hA_eq : omegaMu α E Δ σ μ * A - α * A - α * Real.exp (Δ + E) * A = 1 := by
    have hcancel : (μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) * A = 1 :=
      mul_inv_cancel₀ hA
    have hid : omegaMu α E Δ σ μ - α - α * Real.exp (Δ + E) =
        μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) := by
      rw [omegaMu_def, omegaZero_def, Real.exp_add]; ring
    calc
      omegaMu α E Δ σ μ * A - α * A - α * Real.exp (Δ + E) * A
        = (omegaMu α E Δ σ μ - α - α * Real.exp (Δ + E)) * A := by ring
      _ = (μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) * A := by rw [hid]
      _ = 1 := hcancel
  have hq1 := phiMuOne_quadratic hα E Δ σ hμ
  have hq2 := phiMuTwo_quadratic hα E Δ σ hμ
  rw [finiteStStSeq_def, finiteStStSeq_def, finiteStStSeq_def, hexp_succ, hexp_pred]
  change omegaMu α E Δ σ μ * (Real.exp (-(k : ℝ) * E) * (A * nS + F₁ * φ₁ ^ k + F₂ * φ₂ ^ k)) =
    Real.exp (-(k : ℝ) * E) * nS +
      α * Real.exp E *
        (Real.exp (-(k : ℝ) * E) * Real.exp (-E) *
          (A * nS + F₁ * φ₁ ^ (k + 1) + F₂ * φ₂ ^ (k + 1))) +
      α * Real.exp Δ *
        (Real.exp (-(k : ℝ) * E) * Real.exp E * (A * nS + F₁ * φ₁ ^ (k - 1) + F₂ * φ₂ ^ (k - 1)))
  have hterm1 : α * Real.exp E *
      (Real.exp (-(k : ℝ) * E) * Real.exp (-E) * (A * nS + F₁ * φ₁ ^ (k + 1) + F₂ * φ₂ ^ (k + 1))) =
      Real.exp (-(k : ℝ) * E) * (α * (A * nS + F₁ * φ₁ ^ (k + 1) + F₂ * φ₂ ^ (k + 1))) := by
    calc
      α * Real.exp E *
          (Real.exp (-(k : ℝ) * E) * Real.exp (-E) *
            (A * nS + F₁ * φ₁ ^ (k + 1) + F₂ * φ₂ ^ (k + 1)))
        = Real.exp (-(k : ℝ) * E) * (α * (Real.exp E * Real.exp (-E)) *
            (A * nS + F₁ * φ₁ ^ (k + 1) + F₂ * φ₂ ^ (k + 1))) := by ring
      _ = _ := by rw [hEE, mul_one]
  have hterm2 : α * Real.exp Δ *
      (Real.exp (-(k : ℝ) * E) * Real.exp E * (A * nS + F₁ * φ₁ ^ (k - 1) + F₂ * φ₂ ^ (k - 1))) =
      Real.exp (-(k : ℝ) * E) *
        (α * Real.exp (Δ + E) * (A * nS + F₁ * φ₁ ^ (k - 1) + F₂ * φ₂ ^ (k - 1))) := by
    rw [← hΔE]; ring
  rw [hterm1, hterm2, hφ1_cur, hφ1_succ, hφ2_cur, hφ2_succ]
  have hdiff :
      omegaMu α E Δ σ μ * (Real.exp (-(k : ℝ) * E) *
        (A * nS + F₁ * (φ₁ ^ (k - 1) * φ₁) + F₂ * (φ₂ ^ (k - 1) * φ₂))) -
      (Real.exp (-(k : ℝ) * E) * nS +
        Real.exp (-(k : ℝ) * E) *
          (α * (A * nS + F₁ * (φ₁ ^ (k - 1) * φ₁ ^ 2) + F₂ * (φ₂ ^ (k - 1) * φ₂ ^ 2))) +
        Real.exp (-(k : ℝ) * E) *
          (α * Real.exp (Δ + E) * (A * nS + F₁ * φ₁ ^ (k - 1) + F₂ * φ₂ ^ (k - 1)))) =
      Real.exp (-(k : ℝ) * E) * nS *
        (omegaMu α E Δ σ μ * A - α * A - α * Real.exp (Δ + E) * A - 1) -
      Real.exp (-(k : ℝ) * E) * F₁ * φ₁ ^ (k - 1) *
        (α * φ₁ ^ 2 - omegaMu α E Δ σ μ * φ₁ + α * Real.exp (Δ + E)) -
      Real.exp (-(k : ℝ) * E) * F₂ * φ₂ ^ (k - 1) *
        (α * φ₂ ^ 2 - omegaMu α E Δ σ μ * φ₂ + α * Real.exp (Δ + E)) := by ring
  have hzero : omegaMu α E Δ σ μ * (Real.exp (-(k : ℝ) * E) *
        (A * nS + F₁ * (φ₁ ^ (k - 1) * φ₁) + F₂ * (φ₂ ^ (k - 1) * φ₂))) -
      (Real.exp (-(k : ℝ) * E) * nS +
        Real.exp (-(k : ℝ) * E) *
          (α * (A * nS + F₁ * (φ₁ ^ (k - 1) * φ₁ ^ 2) + F₂ * (φ₂ ^ (k - 1) * φ₂ ^ 2))) +
        Real.exp (-(k : ℝ) * E) *
          (α * Real.exp (Δ + E) * (A * nS + F₁ * φ₁ ^ (k - 1) + F₂ * φ₂ ^ (k - 1)))) = 0 := by
    rw [hdiff, hA_eq, sub_self, mul_zero]
    change 0 - _ * (α * φ₁ ^ 2 - omegaMu α E Δ σ μ * φ₁ + α * Real.exp (Δ + E)) -
      _ * (α * φ₂ ^ 2 - omegaMu α E Δ σ μ * φ₂ + α * Real.exp (Δ + E)) = 0
    rw [hq1, hq2]; ring
  linarith

/-- Literal $\mu = 0$ specialization of Lemma `lem:exp stst N` (lines 1733–1753 of `main.tex`). -/
theorem finiteStStSeq_zero_mu_recurrence {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) (N : ℕ) (nS n0 : ℝ) :
    finiteStStSeq α E Δ σ 0 N nS n0 (N + 1) = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
        omegaZero α E Δ σ * finiteStStSeq α E Δ σ 0 N nS n0 k =
          Real.exp (-(k : ℝ) * E) * nS +
            α * Real.exp E * finiteStStSeq α E Δ σ 0 N nS n0 (k + 1) +
            α * Real.exp Δ * finiteStStSeq α E Δ σ 0 N nS n0 (k - 1) := by
  have hA : (0 : ℝ) + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 := by
    rw [zero_add]
    exact (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
  refine ⟨finiteStStSeq_last_succ hα E Δ σ le_rfl N nS n0, fun k hk _ ↦ ?_⟩
  simpa [omegaMu_zero] using finiteStStSeq_recurrence hα E Δ σ le_rfl hA N nS n0 hk

/-- Linearity of `finiteF1` under simultaneous scaling of `(nS, n0)`. -/
theorem finiteF1_mul (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 c : ℝ) :
    finiteF1 α E Δ σ μ N (c * nS) (c * n0) = c * finiteF1 α E Δ σ μ N nS n0 := by
  rw [finiteF1_def, finiteF1_def]; ring

/-- Linearity of `finiteF2` under simultaneous scaling of `(nS, n0)`. -/
theorem finiteF2_mul (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 c : ℝ) :
    finiteF2 α E Δ σ μ N (c * nS) (c * n0) = c * finiteF2 α E Δ σ μ N nS n0 := by
  rw [finiteF2_def, finiteF2_def]; ring

/-- Linearity of `finiteStStSeq` under simultaneous scaling of `(nS, n0)`. -/
theorem finiteStStSeq_mul (α E Δ σ μ : ℝ) (N : ℕ) (nS n0 c : ℝ) (k : ℕ) :
    finiteStStSeq α E Δ σ μ N (c * nS) (c * n0) k = c * finiteStStSeq α E Δ σ μ N nS n0 k := by
  rw [finiteStStSeq_def, finiteStStSeq_def, finiteF1_mul, finiteF2_mul]; ring

end FiniteRecurrenceSequence

/-! ### Lemma `lem:exp stst N complete`: Exact Identification with ODE Laplace Transforms -/

section CompleteAlgebraicSolution

/-- Auxiliary root ratio $\Psi_N = \frac{\varphi_{2,\mu}^{N+1} \varphi_{1,\mu} -
\varphi_{1,\mu}^{N+1} \varphi_{2,\mu}}{\varphi_{2,\mu}^{N+1} - \varphi_{1,\mu}^{N+1}}$ from
Lemma `lem:exp stst N complete` (line 1763 of `main.tex`). -/
noncomputable def finitePsiN (α E Δ σ μ : ℝ) (N : ℕ) : ℝ :=
  (phiMuTwo α E Δ σ μ ^ (N + 1) * phiMuOne α E Δ σ μ -
      phiMuOne α E Δ σ μ ^ (N + 1) * phiMuTwo α E Δ σ μ) /
    (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1))

/-- Defining equality for `finitePsiN`. -/
theorem finitePsiN_def (α E Δ σ μ : ℝ) (N : ℕ) :
    finitePsiN α E Δ σ μ N =
      (phiMuTwo α E Δ σ μ ^ (N + 1) * phiMuOne α E Δ σ μ -
          phiMuOne α E Δ σ μ ^ (N + 1) * phiMuTwo α E Δ σ μ) /
        (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) := rfl

/-- Boundary ratio $G_N$ from Lemma `lem:exp stst N complete` (line 1763 of `main.tex`). -/
noncomputable def finiteGN (α E Δ σ μ : ℝ) (N : ℕ) : ℝ :=
  (1 + α * coeffAMu α E Δ σ μ +
      α * coeffAMu α E Δ σ μ *
        ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
            (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
          finitePsiN α E Δ σ μ N)) /
    (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N)

/-- Defining equality for `finiteGN`. -/
theorem finiteGN_def (α E Δ σ μ : ℝ) (N : ℕ) :
    finiteGN α E Δ σ μ N =
      (1 + α * coeffAMu α E Δ σ μ +
          α * coeffAMu α E Δ σ μ *
            ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
                (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
              finitePsiN α E Δ σ μ N)) /
        (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N) := rfl

/-- Normalized complex sum $\sum_{k=0}^N \hat{n}_k(0) / \hat{n}_S(0)$. -/
noncomputable def finiteNormSum (α E Δ σ μ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), finiteStStSeq α E Δ σ μ N 1 (finiteGN α E Δ σ μ N) k

/-- Defining equality for `finiteNormSum`. -/
theorem finiteNormSum_def (α E Δ σ μ : ℝ) (N : ℕ) :
    finiteNormSum α E Δ σ μ N =
      ∑ k ∈ Finset.range (N + 1), finiteStStSeq α E Δ σ μ N 1 (finiteGN α E Δ σ μ N) k := rfl

/-- Exact closed form for $\hat{n}_S(0)$ repairing lines 1767–1771 of `main.tex`:
$\hat{n}_S(0) = \bigl(1 + S_N(E) + \mu - e^\sigma \sum_{k=0}^N (\hat{n}_k(0)/\hat{n}_S(0))
\bigr)^{-1}$. -/
noncomputable def finiteNS (α E Δ σ μ : ℝ) (N : ℕ) : ℝ :=
  (1 + seriesSN E N + μ - Real.exp σ * finiteNormSum α E Δ σ μ N)⁻¹

/-- Defining equality for `finiteNS`. -/
theorem finiteNS_def (α E Δ σ μ : ℝ) (N : ℕ) :
    finiteNS α E Δ σ μ N =
      (1 + seriesSN E N + μ - Real.exp σ * finiteNormSum α E Δ σ μ N)⁻¹ := rfl

/-- Exact discrepancy $\varphi_{1,\mu} - \Psi_N = \frac{\varphi_{1,\mu}^{N+1}(\varphi_{2,\mu} -
\varphi_{1,\mu})}{\varphi_{2,\mu}^{N+1} - \varphi_{1,\mu}^{N+1}}$. -/
theorem phiMuOne_sub_finitePsiN {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    phiMuOne α E Δ σ μ - finitePsiN α E Δ σ μ N =
      phiMuOne α E Δ σ μ ^ (N + 1) * (phiMuTwo α E Δ σ μ - phiMuOne α E Δ σ μ) /
        (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) := by
  rw [finitePsiN_def]
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  field_simp [hden]
  ring

/-- Nonnegativity $0 \le \Psi_N$ for $\alpha > 0, \mu \ge 0$. -/
theorem finitePsiN_nonneg {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    0 ≤ finitePsiN α E Δ σ μ N := by
  rw [finitePsiN_def]
  refine div_nonneg ?_ (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).le
  have h1 : 0 < phiMuOne α E Δ σ μ := phiMuOne_pos hα E Δ σ hμ
  have h2 : 0 < phiMuTwo α E Δ σ μ := phiMuTwo_pos hα E Δ σ hμ
  have hlt : phiMuOne α E Δ σ μ ≤ phiMuTwo α E Δ σ μ := (phiMuOne_lt_phiMuTwo hα E Δ σ hμ).le
  have hfac : phiMuTwo α E Δ σ μ ^ (N + 1) * phiMuOne α E Δ σ μ -
      phiMuOne α E Δ σ μ ^ (N + 1) * phiMuTwo α E Δ σ μ =
      phiMuOne α E Δ σ μ * phiMuTwo α E Δ σ μ *
        (phiMuTwo α E Δ σ μ ^ N - phiMuOne α E Δ σ μ ^ N) := by
    rw [pow_succ, pow_succ]; ring
  rw [hfac]
  exact mul_nonneg (mul_pos h1 h2).le (sub_nonneg.mpr (pow_le_pow_left₀ h1.le hlt N))

/-- Strict upper bound $\Psi_N < \varphi_{1,\mu}$ for $\alpha > 0, \mu \ge 0$. -/
theorem finitePsiN_lt_phiMuOne {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    finitePsiN α E Δ σ μ N < phiMuOne α E Δ σ μ := by
  rw [← sub_pos, phiMuOne_sub_finitePsiN hα E Δ σ hμ N]
  have h1 := phiMuOne_pos hα E Δ σ hμ
  have hlt := sub_pos.mpr (phiMuOne_lt_phiMuTwo hα E Δ σ hμ)
  have hden := phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N
  positivity

/-- Positivity of the denominator $e^\sigma + \alpha e^\Delta + \mu - \alpha \Psi_N > 0$. -/
theorem denomFiniteGN_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    0 < Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N := by
  have hsum := phiMuOne_add_phiMuTwo hα E Δ σ μ
  have h2gt : Real.exp E < phiMuTwo α E Δ σ μ := exp_lt_phiMuTwo hα E Δ σ hμ
  have hid : Real.exp σ + α * Real.exp Δ + μ - α * phiMuOne α E Δ σ μ =
      α * (phiMuTwo α E Δ σ μ - Real.exp E) := by
    rw [omegaMu_def, omegaZero_def] at hsum
    have hcalc : α * (phiMuOne α E Δ σ μ + phiMuTwo α E Δ σ μ) =
        Real.exp σ + α * (Real.exp E + Real.exp Δ) + μ := by
      rw [hsum]; field_simp [hα.ne']
    linarith
  have hlt := finitePsiN_lt_phiMuOne hα E Δ σ hμ N
  nlinarith [mul_pos hα (sub_pos.mpr h2gt)]

/-- Exact closed form for $G_N - A_\mu$ showing cancellation of the $\alpha A_\mu \Psi_N$ term. -/
theorem finiteGN_sub_coeffAMu {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0) (N : ℕ) :
    finiteGN α E Δ σ μ N - coeffAMu α E Δ σ μ =
      α * coeffAMu α E Δ σ μ *
          ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
              (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
            Real.exp E * (Real.exp Δ - 1)) /
        (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N) := by
  rw [finiteGN_def]
  have hD : Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N ≠ 0 :=
    (denomFiniteGN_pos hα E Δ σ hμ N).ne'
  have hA_cancel : coeffAMu α E Δ σ μ *
      (μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) = 1 :=
    inv_mul_cancel₀ hA
  rw [div_sub' hD]
  congr 1
  linear_combination -hA_cancel

/-- Exact evaluation of $e^{N E} \tilde{n}_N / n_S$ from `finiteStStSeq` and `finiteGN`. -/
theorem finiteStStSeq_last_eq_div {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (N : ℕ) (nS : ℝ) :
    finiteStStSeq α E Δ σ μ N nS (finiteGN α E Δ σ μ N * nS) N =
      nS * Real.exp (-(N : ℝ) * E) *
        ((coeffAMu α E Δ σ μ *
            (phiMuTwo α E Δ σ μ ^ N * (phiMuTwo α E Δ σ μ - 1) -
              phiMuOne α E Δ σ μ ^ N * (phiMuOne α E Δ σ μ - 1)) +
          (finiteGN α E Δ σ μ N - coeffAMu α E Δ σ μ) *
            phiMuOne α E Δ σ μ ^ N * phiMuTwo α E Δ σ μ ^ N *
              (phiMuTwo α E Δ σ μ - phiMuOne α E Δ σ μ)) /
          (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1))) := by
  rw [finiteStStSeq_def, finiteF1_def, finiteF2_def]
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  have hden' : phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1) ≠ 0 := by
    intro h; exact hden (by linarith)
  set φ₁ := phiMuOne α E Δ σ μ
  set φ₂ := phiMuTwo α E Δ σ μ
  set A := coeffAMu α E Δ σ μ
  set G := finiteGN α E Δ σ μ N
  have h1 : φ₁ ^ (N + 1) = φ₁ ^ N * φ₁ := pow_succ φ₁ N
  have h2 : φ₂ ^ (N + 1) = φ₂ ^ N * φ₂ := pow_succ φ₂ N
  field_simp [hden, hden']
  rw [h1, h2]
  ring

/-- Singularity-free critical numerator factorization:
$(e^\sigma + \alpha e^\Delta + \mu - \alpha \Psi_N)(A_\mu(\varphi_{2,\mu} - 1) +
(G_N - A_\mu)(\varphi_{2,\mu} - \varphi_{1,\mu}))$ factors out $(1 - \varphi_{1,\mu})$. -/
theorem critical_bracket_factor {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0) (N : ℕ) :
    (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N) *
        (coeffAMu α E Δ σ μ * (phiMuTwo α E Δ σ μ - 1) +
          (finiteGN α E Δ σ μ N - coeffAMu α E Δ σ μ) *
            (phiMuTwo α E Δ σ μ - phiMuOne α E Δ σ μ)) =
      α * coeffAMu α E Δ σ μ * (1 - phiMuOne α E Δ σ μ) *
        (phiMuTwo α E Δ σ μ ^ 2 - phiMuTwo α E Δ σ μ * (1 + phiMuOne α E Δ σ μ) + Real.exp E -
          (phiMuTwo α E Δ σ μ - phiMuOne α E Δ σ μ) /
              (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) *
            (1 + (phiMuTwo α E Δ σ μ - 1) *
              ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ μ ^ j)) := by
  set φ₁ := phiMuOne α E Δ σ μ
  set φ₂ := phiMuTwo α E Δ σ μ
  set A := coeffAMu α E Δ σ μ
  set Ψ := finitePsiN α E Δ σ μ N
  set D := Real.exp σ + α * Real.exp Δ + μ - α * Ψ
  have hD : D ≠ 0 := (denomFiniteGN_pos hα E Δ σ hμ N).ne'
  have hden : φ₂ ^ (N + 1) - φ₁ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  have hGA := finiteGN_sub_coeffAMu hα E Δ σ hμ hA N
  have hsum := phiMuOne_add_phiMuTwo hα E Δ σ μ
  have hprod := phiMuOne_mul_phiMuTwo hα E Δ σ hμ
  have hD_eq : D = α * (φ₂ - Real.exp E) + α * (φ₁ - Ψ) := by
    rw [omegaMu_def, omegaZero_def] at hsum
    have h1 : α * (φ₁ + φ₂) = Real.exp σ + α * (Real.exp E + Real.exp Δ) + μ := by
      rw [hsum]; field_simp [hα.ne']
    dsimp [D]; linarith
  have hΨ_sub := phiMuOne_sub_finitePsiN hα E Δ σ hμ N
  have hgeom : 1 - φ₁ ^ (N + 1) = (1 - φ₁) * ∑ j ∈ Finset.range (N + 1), φ₁ ^ j := by
    have h := mul_geom_sum φ₁ (N + 1); linarith
  have hEΔ : Real.exp E * Real.exp Δ = φ₁ * φ₂ := by
    rw [← Real.exp_add, add_comm, hprod]
  have hGA' : finiteGN α E Δ σ μ N - A =
      α * A * ((φ₁ - φ₂) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1)) - Real.exp E * (Real.exp Δ - 1)) / D :=
    hGA
  have hΨ_sub' : φ₁ - Ψ = φ₁ ^ (N + 1) * (φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1)) := hΨ_sub
  rw [hGA', mul_add, ← mul_assoc D (_ / D), mul_div_cancel₀ _ hD, hD_eq, hΨ_sub']
  have hpart1 : α * (φ₂ - Real.exp E) * (A * (φ₂ - 1)) -
      α * A * (Real.exp E * (Real.exp Δ - 1)) * (φ₂ - φ₁) =
      α * A * (1 - φ₁) * (φ₂ ^ 2 - φ₂ * (1 + φ₁) + Real.exp E) := by
    have hexp : α * A * (Real.exp E * (Real.exp Δ - 1)) * (φ₂ - φ₁) =
        α * A * (φ₁ * φ₂ - Real.exp E) * (φ₂ - φ₁) := by
      linear_combination α * A * (φ₂ - φ₁) * hEΔ
    rw [hexp]; ring
  have hpart2 : α * (φ₁ ^ (N + 1) * (φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) * (A * (φ₂ - 1)) +
      α * A * ((φ₁ - φ₂) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) * (φ₂ - φ₁) =
      -(α * A * (1 - φ₁) * ((φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1)) *
        (1 + (φ₂ - 1) * ∑ j ∈ Finset.range (N + 1), φ₁ ^ j))) := by
    have hbr : φ₁ ^ (N + 1) * (φ₂ - 1) - (φ₂ - φ₁) =
        -(1 - φ₁) * (1 + (φ₂ - 1) * ∑ j ∈ Finset.range (N + 1), φ₁ ^ j) := by
      linear_combination -(φ₂ - 1) * hgeom
    calc
      α * (φ₁ ^ (N + 1) * (φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) * (A * (φ₂ - 1)) +
          α * A * ((φ₁ - φ₂) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) * (φ₂ - φ₁)
        = α * A * ((φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) *
            (φ₁ ^ (N + 1) * (φ₂ - 1) - (φ₂ - φ₁)) := by ring
      _ = α * A * ((φ₂ - φ₁) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) *
            (-(1 - φ₁) * (1 + (φ₂ - 1) * ∑ j ∈ Finset.range (N + 1), φ₁ ^ j)) := by rw [hbr]
      _ = _ := by ring
  linear_combination hpart1 + hpart2

/-- Uniqueness of the homogeneous finite-$N$ boundary value problem: any sequence $u_k$ solving
$\Omega_\mu(0) u_k = \alpha e^E u_{k+1} + \alpha e^\Delta u_{k-1}$ for $1 \le k \le N$ with
$u_0 = u_{N+1} = 0$ vanishes identically on $\{0, \dots, N + 1\}$. -/
theorem eq_zero_of_homFiniteRecurrence {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (N : ℕ) {u : ℕ → ℝ} (hu0 : u 0 = 0) (huN : u (N + 1) = 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      omegaMu α E Δ σ μ * u k = α * Real.exp E * u (k + 1) + α * Real.exp Δ * u (k - 1)) :
    ∀ k : ℕ, k ≤ N + 1 → u k = 0 := by
  set φ₁ := phiMuOne α E Δ σ μ
  set φ₂ := phiMuTwo α E Δ σ μ
  let v : ℕ → ℝ := fun k ↦ Real.exp ((k : ℝ) * E) * u k
  let w : ℕ → ℝ := fun k ↦ v (k + 1) - φ₁ * v k
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hvN : v (N + 1) = 0 := by simp [v, huN]
  have hsum := phiMuOne_add_phiMuTwo hα E Δ σ μ
  have hprod := phiMuOne_mul_phiMuTwo hα E Δ σ hμ
  have hw_step : ∀ k : ℕ, k < N → w (k + 1) = φ₂ * w k := by
    intro k hkN
    have hk := hrec (k + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hk
    have hv_rec : omegaMu α E Δ σ μ * v (k + 1) =
        α * v (k + 2) + α * Real.exp (Δ + E) * v k := by
      have hexp1 : Real.exp (((k + 1 : ℕ) : ℝ) * E) * Real.exp E =
          Real.exp (((k + 2 : ℕ) : ℝ) * E) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hexp2 : Real.exp (((k + 1 : ℕ) : ℝ) * E) * Real.exp Δ =
          Real.exp (Δ + E) * Real.exp ((k : ℝ) * E) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      dsimp [v]
      calc
        omegaMu α E Δ σ μ * (Real.exp (((k + 1 : ℕ) : ℝ) * E) * u (k + 1))
          = Real.exp (((k + 1 : ℕ) : ℝ) * E) * (omegaMu α E Δ σ μ * u (k + 1)) := by ring
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * E) *
              (α * Real.exp E * u (k + 2) + α * Real.exp Δ * u k) := by rw [hk]
        _ = α * (Real.exp (((k + 1 : ℕ) : ℝ) * E) * Real.exp E) * u (k + 2) +
              α * (Real.exp (((k + 1 : ℕ) : ℝ) * E) * Real.exp Δ) * u k := by ring
        _ = α * (Real.exp (((k + 2 : ℕ) : ℝ) * E) * u (k + 2)) +
              α * Real.exp (Δ + E) * (Real.exp ((k : ℝ) * E) * u k) := by
              rw [hexp1, hexp2]; ring
    have hω_eq : omegaMu α E Δ σ μ = α * (φ₁ + φ₂) := by rw [hsum]; field_simp [hα.ne']
    have hmul : α * w (k + 1) = α * (φ₂ * w k) := by
      dsimp [w]
      rw [hω_eq, ← hprod] at hv_rec
      linarith
    exact mul_left_cancel₀ hα.ne' hmul
  have hw_pow : ∀ k : ℕ, k ≤ N → w k = φ₂ ^ k * w 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hw_step k (by omega), ih (by omega), pow_succ]; ring
  have hv_form : ∀ k : ℕ, k ≤ N + 1 → (φ₂ - φ₁) * v k = (φ₂ ^ k - φ₁ ^ k) * w 0 := by
    intro k
    induction k with
    | zero => intro _; simp [hv0]
    | succ k ih =>
      intro hk
      have hwk : v (k + 1) = φ₁ * v k + φ₂ ^ k * w 0 := by
        have h := hw_pow k (by omega); dsimp [w] at h; linarith
      rw [hwk, mul_add, mul_left_comm, ih (by omega), pow_succ, pow_succ]; ring
  have hw0 : w 0 = 0 := by
    have hN := hv_form (N + 1) le_rfl
    rw [hvN, mul_zero] at hN
    have hden : φ₂ ^ (N + 1) - φ₁ ^ (N + 1) ≠ 0 :=
      (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
    exact (mul_eq_zero.mp hN.symm).resolve_left hden
  intro k hk
  have hvk_eq := hv_form k hk
  rw [hw0, mul_zero] at hvk_eq
  have hsep : φ₂ - φ₁ ≠ 0 := (sub_pos.mpr (phiMuOne_lt_phiMuTwo hα E Δ σ hμ)).ne'
  have hvk : v k = 0 := (mul_eq_zero.mp hvk_eq).resolve_left hsep
  dsimp [v] at hvk
  exact (mul_eq_zero.mp hvk).resolve_left (Real.exp_ne_zero _)

/-- Any vector solving the finite-$N$ interior recurrence equations `(laplaceZeroC_succ_eq)` equals
`finiteStStSeq`. -/
theorem eq_finiteStStSeq_of_recurrence {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0)
    (N : ℕ) (nS : ℝ) {n : Fin (N + 1) → ℝ}
    (hrec : ∀ k : Fin (N + 1), 0 < (k : ℕ) →
      omegaMu α E Δ σ μ * n k =
        Real.exp (-(k : ℝ) * E) * nS +
          (if hkN : (k : ℕ) < N then
            α * Real.exp E * n ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩
          else 0) +
          α * Real.exp Δ * n ⟨(k : ℕ) - 1, by omega⟩) :
    ∀ k : Fin (N + 1), n k = finiteStStSeq α E Δ σ μ N nS (n ⟨0, Nat.succ_pos N⟩) k := by
  set n0 : ℝ := n ⟨0, Nat.succ_pos N⟩
  let extN : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then n ⟨k, hk⟩ else 0
  let u : ℕ → ℝ := fun k ↦ extN k - finiteStStSeq α E Δ σ μ N nS n0 k
  have hu0 : u 0 = 0 := by
    dsimp [u, extN]
    rw [finiteStStSeq_zero hα E Δ σ hμ N nS n0]
    exact sub_self _
  have huN : u (N + 1) = 0 := by
    dsimp [u, extN]
    rw [dite_eq_right (lt_irrefl (N + 1)), finiteStStSeq_last_succ hα E Δ σ hμ N nS n0, sub_self]
  have hurec : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      omegaMu α E Δ σ μ * u k = α * Real.exp E * u (k + 1) + α * Real.exp Δ * u (k - 1) := by
    intro k hk1 hkN
    have h1 := hrec ⟨k, by omega⟩ (by dsimp; omega)
    dsimp only at h1
    have h2 := finiteStStSeq_recurrence hα E Δ σ hμ hA N nS n0 hk1
    have hext_k : extN k = n ⟨k, by omega⟩ := dite_eq_left (by omega)
    have hext_pred : extN (k - 1) = n ⟨k - 1, by omega⟩ := dite_eq_left (by omega)
    have hext_succ : α * Real.exp E * extN (k + 1) =
        if hkN' : k < N then α * Real.exp E * n ⟨k + 1, Nat.succ_lt_succ hkN'⟩ else 0 := by
      dsimp [extN]
      by_cases hlt : k < N
      · rw [dite_eq_left (Nat.succ_lt_succ hlt), dite_eq_left hlt]
      · rw [dite_eq_right (by omega), dite_eq_right hlt, mul_zero]
    dsimp [u]
    rw [hext_k, hext_pred]
    linarith [h1, h2, hext_succ]
  intro k
  have huk := eq_zero_of_homFiniteRecurrence hα E Δ σ hμ N hu0 huN hurec k.1 (by omega)
  have hext_k : extN k.1 = n k := by
    dsimp [extN]
    rw [ite_eq_left k.2]
  dsimp [u] at huk
  rw [hext_k] at huk
  exact sub_eq_zero.mp huk

/-- Exact identification of the ODE zero-frequency Laplace transform `laplaceZeroC` with
`finiteStStSeq`. -/
theorem laplaceZeroC_eq_finiteStStSeq (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0)
    (k : Fin (N + 1)) :
    laplaceZeroC N α E Δ σ μ k =
      finiteStStSeq α E Δ σ μ N (laplaceZeroS N α E Δ σ μ)
        (laplaceZeroC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩) k := by
  refine eq_finiteStStSeq_of_recurrence hα E Δ σ hμ.le hA N (laplaceZeroS N α E Δ σ μ) ?_ k
  intro j hj
  have h := laplaceZeroC_succ_eq N hα.le E Δ σ hμ j hj
  have hω : omegaMu α E Δ σ μ = μ + Real.exp σ + α * Real.exp Δ + α * Real.exp E := by
    rw [omegaMu_def, omegaZero_def]; ring
  rw [hω]
  exact h

/-- Boundary-matching identity at $k = 0$: if `n 0` satisfies the $k = 0$ equation together with
`n k = finiteStStSeq ... nS (n 0) k`, then `n 0 = finiteGN * nS`. -/
theorem boundary_zero_eq_finiteGN_mul {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (N : ℕ) (nS n0 : ℝ)
    (hbnd : (Real.exp σ + α * Real.exp Δ + μ) * n0 =
      nS + (if 0 < N then α * Real.exp E * finiteStStSeq α E Δ σ μ N nS n0 1 else 0)) :
    n0 = finiteGN α E Δ σ μ N * nS := by
  have h1_eq : (if 0 < N then α * Real.exp E * finiteStStSeq α E Δ σ μ N nS n0 1 else 0) =
      α * Real.exp E * finiteStStSeq α E Δ σ μ N nS n0 1 := by
    by_cases hN : 0 < N
    · rw [ite_eq_left hN]
    · have hN0 : N = 0 := by omega
      subst hN0
      rw [ite_eq_right hN, finiteStStSeq_last_succ hα E Δ σ hμ 0 nS n0, mul_zero]
  rw [h1_eq] at hbnd
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hαn1 : α * Real.exp E * finiteStStSeq α E Δ σ μ N nS n0 1 =
      α * (coeffAMu α E Δ σ μ * nS +
        (finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ +
          finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ)) := by
    rw [finiteStStSeq_def]
    simp only [Nat.cast_one, neg_mul, one_mul, pow_one]
    set S : ℝ := coeffAMu α E Δ σ μ * nS +
      finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ +
      finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ
    have hS : S = coeffAMu α E Δ σ μ * nS +
        (finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ +
          finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ) := by dsimp [S]; ring
    calc
      α * Real.exp E * (Real.exp (-E) * S) = α * (Real.exp E * Real.exp (-E)) * S := by ring
      _ = α * S := by rw [hEE, mul_one]
      _ = _ := by rw [hS]
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  have hden' : phiMuOne α E Δ σ μ ^ (N + 1) - phiMuTwo α E Δ σ μ ^ (N + 1) ≠ 0 := by
    intro h; exact hden (by linarith)
  have hlin : finiteF1 α E Δ σ μ N nS n0 * phiMuOne α E Δ σ μ +
      finiteF2 α E Δ σ μ N nS n0 * phiMuTwo α E Δ σ μ =
      coeffAMu α E Δ σ μ * nS *
          ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
              (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
            finitePsiN α E Δ σ μ N) +
        n0 * finitePsiN α E Δ σ μ N := by
    rw [finiteF1_def, finiteF2_def, finitePsiN_def]
    field_simp [hden, hden']
    ring
  rw [hαn1, hlin] at hbnd
  have hD : Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N ≠ 0 :=
    (denomFiniteGN_pos hα E Δ σ hμ N).ne'
  rw [finiteGN_def]
  have hmul : (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N) * n0 =
      (1 + α * coeffAMu α E Δ σ μ +
        α * coeffAMu α E Δ σ μ *
          ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
              (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
            finitePsiN α E Δ σ μ N)) * nS := by
    linarith
  calc
    n0 = ((1 + α * coeffAMu α E Δ σ μ +
        α * coeffAMu α E Δ σ μ *
          ((phiMuOne α E Δ σ μ - phiMuTwo α E Δ σ μ) /
              (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) -
            finitePsiN α E Δ σ μ N)) * nS) /
        (Real.exp σ + α * Real.exp Δ + μ - α * finitePsiN α E Δ σ μ N) :=
      eq_div_of_mul_eq hD (by linarith)
    _ = _ := by ring

/-- Exact identification $\hat{n}_0(0) = G_N \hat{n}_S(0)$ for the finite-$N$ ODE Laplace
transform. -/
theorem laplaceZeroC_zero_eq_finiteGN_mul (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0) :
    laplaceZeroC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩ =
      finiteGN α E Δ σ μ N * laplaceZeroS N α E Δ σ μ := by
  refine boundary_zero_eq_finiteGN_mul hα E Δ σ hμ.le N (laplaceZeroS N α E Δ σ μ)
    (laplaceZeroC N α E Δ σ μ ⟨0, Nat.succ_pos N⟩) ?_
  have hb := laplaceZeroC_zero_eq N hα.le E Δ σ hμ
  by_cases hN : 0 < N
  · rw [dite_eq_left hN] at hb
    rw [ite_eq_left hN, ← laplaceZeroC_eq_finiteStStSeq N hα E Δ σ hμ hA ⟨1, Nat.succ_lt_succ hN⟩]
    exact hb
  · rw [dite_eq_right hN] at hb
    rw [ite_eq_right hN]
    exact hb

/-- Exact closed-form evaluation of the ODE free-ligand Laplace transform $\hat{n}_S(0)$. -/
theorem laplaceZeroS_eq_finiteNS (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0) :
    laplaceZeroS N α E Δ σ μ = finiteNS α E Δ σ μ N := by
  have hS := laplaceZeroS_eq N hα.le E Δ σ hμ
  have hsum : (∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k) =
      laplaceZeroS N α E Δ σ μ * finiteNormSum α E Δ σ μ N := by
    rw [finiteNormSum_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [laplaceZeroC_eq_finiteStStSeq N hα E Δ σ hμ hA k,
      laplaceZeroC_zero_eq_finiteGN_mul N hα E Δ σ hμ hA]
    have hlin := finiteStStSeq_mul α E Δ σ μ N 1 (finiteGN α E Δ σ μ N)
      (laplaceZeroS N α E Δ σ μ) k
    rw [mul_one, mul_comm (laplaceZeroS N α E Δ σ μ)] at hlin
    exact hlin
  rw [laplaceZeroM_def, hsum] at hS
  have hprod : (1 + seriesSN E N + μ - Real.exp σ * finiteNormSum α E Δ σ μ N) *
      laplaceZeroS N α E Δ σ μ = 1 := by linarith
  have hne : 1 + seriesSN E N + μ - Real.exp σ * finiteNormSum α E Δ σ μ N ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; norm_num at hprod
  rw [finiteNS_def]
  exact (eq_inv_of_mul_eq_one_right hprod)

/-- Existence and uniqueness for the complete finite-$N$ zero-frequency Laplace linear system
(repaired Lemma `lem:exp stst N complete`). -/
theorem finiteStSt_unique_sol (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0)
    (nS : ℝ) (n : Fin (N + 1) → ℝ) :
    ((1 + seriesSN E N + μ + Real.exp σ) * nS =
        1 + Real.exp σ * (nS + ∑ k : Fin (N + 1), n k) ∧
      (Real.exp σ + α * Real.exp Δ + μ) * n ⟨0, Nat.succ_pos N⟩ =
        nS + (if hN : 0 < N then α * Real.exp E * n ⟨1, Nat.succ_lt_succ hN⟩ else 0) ∧
      ∀ k : Fin (N + 1), 0 < (k : ℕ) →
        omegaMu α E Δ σ μ * n k =
          Real.exp (-(k : ℝ) * E) * nS +
            (if hkN : (k : ℕ) < N then
              α * Real.exp E * n ⟨(k : ℕ) + 1, Nat.succ_lt_succ hkN⟩
            else 0) +
            α * Real.exp Δ * n ⟨(k : ℕ) - 1, by omega⟩) ↔
      (nS = finiteNS α E Δ σ μ N ∧
        ∀ k : Fin (N + 1), n k =
          finiteStStSeq α E Δ σ μ N (finiteNS α E Δ σ μ N)
            (finiteGN α E Δ σ μ N * finiteNS α E Δ σ μ N) k) := by
  have hS_true := laplaceZeroS_eq_finiteNS N hα E Δ σ hμ hA
  have hC0_true := laplaceZeroC_zero_eq_finiteGN_mul N hα E Δ σ hμ hA
  have hC_true := laplaceZeroC_eq_finiteStStSeq N hα E Δ σ hμ hA
  constructor
  · rintro ⟨hS_eq, h0_eq, hrec⟩
    have hn_seq := eq_finiteStStSeq_of_recurrence hα E Δ σ hμ.le hA N nS hrec
    have hn0 : n ⟨0, Nat.succ_pos N⟩ = finiteGN α E Δ σ μ N * nS := by
      refine boundary_zero_eq_finiteGN_mul hα E Δ σ hμ.le N nS (n ⟨0, Nat.succ_pos N⟩) ?_
      by_cases hN : 0 < N
      · rw [dite_eq_left hN] at h0_eq
        rw [ite_eq_left hN, ← hn_seq ⟨1, Nat.succ_lt_succ hN⟩]
        exact h0_eq
      · rw [dite_eq_right hN] at h0_eq
        rw [ite_eq_right hN]
        exact h0_eq
    have hsum : (∑ k : Fin (N + 1), n k) = nS * finiteNormSum α E Δ σ μ N := by
      rw [finiteNormSum_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hn_seq k, hn0]
      have hlin := finiteStStSeq_mul α E Δ σ μ N 1 (finiteGN α E Δ σ μ N) nS k
      rw [mul_one, mul_comm nS] at hlin
      exact hlin
    rw [hsum] at hS_eq
    have hprod : (1 + seriesSN E N + μ - Real.exp σ * finiteNormSum α E Δ σ μ N) * nS = 1 := by
      linarith
    have hnS_eq : nS = finiteNS α E Δ σ μ N := by
      rw [finiteNS_def]
      exact eq_inv_of_mul_eq_one_right hprod
    refine ⟨hnS_eq, fun k ↦ ?_⟩
    rw [hn_seq k, hn0, hnS_eq]
  · rintro ⟨rfl, hn⟩
    have hn_eq : ∀ k : Fin (N + 1), n k = laplaceZeroC N α E Δ σ μ k := fun k ↦ by
      rw [hn k, ← hS_true, ← hC0_true, ← hC_true k]
    have hsum_eq : (∑ k : Fin (N + 1), n k) = ∑ k : Fin (N + 1), laplaceZeroC N α E Δ σ μ k :=
      Finset.sum_congr rfl fun k _ ↦ hn_eq k
    refine ⟨?_, ?_, ?_⟩
    · rw [← hS_true, hsum_eq, ← laplaceZeroM_def]
      exact laplaceZeroS_eq N hα.le E Δ σ hμ
    · rw [← hS_true, hn_eq]
      have hb := laplaceZeroC_zero_eq N hα.le E Δ σ hμ
      by_cases hN : 0 < N
      · rw [dite_eq_left hN, hn_eq]; rw [dite_eq_left hN] at hb; exact hb
      · rw [dite_eq_right hN]; rw [dite_eq_right hN] at hb; exact hb
    · intro k hk
      have hr := laplaceZeroC_succ_eq N hα.le E Δ σ hμ k hk
      have hω : omegaMu α E Δ σ μ = μ + Real.exp σ + α * Real.exp Δ + α * Real.exp E := by
        rw [omegaMu_def, omegaZero_def]; ring
      rw [hω, ← hS_true, hn_eq, hn_eq]
      by_cases hkN : (k : ℕ) < N
      · rw [dite_eq_left hkN, hn_eq]; rw [dite_eq_left hkN] at hr; exact hr
      · rw [dite_eq_right hkN]; rw [dite_eq_right hkN] at hr; exact hr

/-- Closed-form geometric evaluation of `finiteNormSum` for $\alpha > 0, \mu \ge 0$. -/
theorem finiteNormSum_eq_closed_form {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    finiteNormSum α E Δ σ μ N =
      coeffAMu α E Δ σ μ * (1 + seriesSN E N) +
        finiteF1 α E Δ σ μ N 1 (finiteGN α E Δ σ μ N) *
          ((1 - (Real.exp (-E) * phiMuOne α E Δ σ μ) ^ (N + 1)) /
            (1 - Real.exp (-E) * phiMuOne α E Δ σ μ)) +
        finiteF2 α E Δ σ μ N 1 (finiteGN α E Δ σ μ N) *
          ((1 - (Real.exp (-E) * phiMuTwo α E Δ σ μ) ^ (N + 1)) /
            (1 - Real.exp (-E) * phiMuTwo α E Δ σ μ)) := by
  have hr1 : Real.exp (-E) * phiMuOne α E Δ σ μ ≠ 1 := by
    have hlt : Real.exp (-E) * phiMuOne α E Δ σ μ < 1 := by
      rw [Real.exp_neg]
      exact (inv_mul_lt_one₀ (Real.exp_pos E)).mpr (phiMuOne_lt_exp hα E Δ σ hμ)
    exact hlt.ne
  have hr2 : Real.exp (-E) * phiMuTwo α E Δ σ μ ≠ 1 := by
    have hgt : 1 < Real.exp (-E) * phiMuTwo α E Δ σ μ := by
      rw [Real.exp_neg]
      exact (one_lt_inv_mul₀ (Real.exp_pos E)).mpr (exp_lt_phiMuTwo hα E Δ σ hμ)
    exact hgt.ne'
  have hS_sum : (∑ k ∈ Finset.range (N + 1), Real.exp (-(k : ℝ) * E)) = 1 + seriesSN E N := by
    rw [Finset.sum_range_succ', Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, add_comm,
      seriesSN_def]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have hexp_pow : ∀ (φ : ℝ) (k : ℕ),
      Real.exp (-(k : ℝ) * E) * φ ^ k = (Real.exp (-E) * φ) ^ k := fun φ k ↦ by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h1 : (∑ k ∈ Finset.range (N + 1), Real.exp (-(k : ℝ) * E) * coeffAMu α E Δ σ μ) =
      coeffAMu α E Δ σ μ * (1 + seriesSN E N) := by
    rw [← Finset.sum_mul, hS_sum, mul_comm]
  have hgeom_term : ∀ (c φ : ℝ), Real.exp (-E) * φ ≠ 1 →
      (∑ k ∈ Finset.range (N + 1), Real.exp (-(k : ℝ) * E) * (c * φ ^ k)) =
        c * ((1 - (Real.exp (-E) * φ) ^ (N + 1)) / (1 - Real.exp (-E) * φ)) := fun c φ hr ↦ by
    have hre : (∑ k ∈ Finset.range (N + 1), Real.exp (-(k : ℝ) * E) * (c * φ ^ k)) =
        c * ∑ k ∈ Finset.range (N + 1), (Real.exp (-E) * φ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hexp_pow]; ring
    rw [hre, geom_sum_eq hr]
    have hne1 : Real.exp (-E) * φ - 1 ≠ 0 := sub_ne_zero.mpr hr
    have hne2 : 1 - Real.exp (-E) * φ ≠ 0 := sub_ne_zero.mpr hr.symm
    have hneg : ((Real.exp (-E) * φ) ^ (N + 1) - 1) / (Real.exp (-E) * φ - 1) =
        (1 - (Real.exp (-E) * φ) ^ (N + 1)) / (1 - Real.exp (-E) * φ) := by
      field_simp [hne1, hne2]; ring
    rw [hneg]
  rw [finiteNormSum_def]
  simp_rw [finiteStStSeq_def, mul_one, mul_add, Finset.sum_add_distrib]
  rw [h1, hgeom_term _ _ hr1, hgeom_term _ _ hr2]
  ring

/-- Erratum counterexample for Lemma `lem:exp stst N complete` (lines 1767–1775 of `main.tex`):
at the valid positive parameters $N = 1, \alpha = 1, E = \log 3, \Delta = \log 4, \sigma = 0,
\mu = 1$ (where $\varphi(0) = 2, \varphi_2(0) = 6, A(0) = -1/5, G_1 = 1/4$), the paper's written
formula for $\hat{n}_S(0)$ in lines 1767–1771 fails to satisfy line 1775. -/
theorem lem_exp_stst_N_complete_written_erratum :
    let N : ℕ := 1
    let α : ℝ := 1
    let E : ℝ := Real.log 3
    let Δ : ℝ := Real.log 4
    let σ : ℝ := 0
    let μ : ℝ := 1
    let φ₁ : ℝ := phiRate α E Δ σ
    let φ₂ : ℝ := phiRateTwo α E Δ σ
    let A0 : ℝ := coeffAZero α E Δ σ
    let ΨN : ℝ := (φ₂ ^ (N + 1) * φ₁ - φ₁ ^ (N + 1) * φ₂) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))
    let GN : ℝ := (1 + α * A0 + α * A0 * ((φ₁ - φ₂) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1)) - ΨN)) /
      (Real.exp σ + α * Real.exp Δ + μ - α * ΨN)
    let CN : ℝ := 1 - A0 * ((Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E))) -
      ((A0 + (GN - A0) * φ₁ ^ N) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1))) *
        ((φ₁ ^ (-(N : ℤ)) - 1) / (1 - φ₁)) -
      ((A0 + (GN - A0) * φ₂ ^ N) / (φ₁ ^ (N + 1) - φ₂ ^ (N + 1))) *
        ((φ₂ ^ (-(N : ℤ)) - 1) / (1 - φ₂))
    let nS : ℝ := (Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E)) + μ + Real.exp σ * CN
    let n0 : ℝ := GN * nS
    let n1 : ℝ := finiteStStSeq α E Δ σ 0 N nS n0 1
    let M : ℝ := nS + n0 + n1
    ((Real.exp (-(N : ℝ) * E) - 1) / (1 - Real.exp (-E)) + μ + Real.exp σ) * nS ≠
      1 + Real.exp σ * M := by
  intro N α E Δ σ μ φ₁ φ₂ A0 ΨN GN CN nS n0 n1 M
  have hE : Real.exp E = 3 := Real.exp_log (by norm_num)
  have hΔ : Real.exp Δ = 4 := Real.exp_log (by norm_num)
  have hσ : Real.exp σ = 1 := Real.exp_zero
  have hE_neg : Real.exp (-E) = 1 / 3 := by rw [Real.exp_neg, hE]; norm_num
  have hΔE : Real.exp (Δ + E) = 12 := by rw [Real.exp_add, hΔ, hE]; norm_num
  have hω : omegaZero α E Δ σ = 8 := by
    rw [omegaZero_def]; dsimp [α]; rw [hσ, hE, hΔ]; norm_num
  have hdisc : omegaDisc α E Δ σ = 16 := by
    rw [omegaDisc_def, hω, hΔE]; dsimp [α]; norm_num
  have hsqrt : Real.sqrt (omegaDisc α E Δ σ) = 4 := by
    rw [hdisc, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hφ1 : φ₁ = 2 := by dsimp [φ₁]; rw [phiRate_def, hω, hsqrt]; dsimp [α]; norm_num
  have hφ2 : φ₂ = 6 := by dsimp [φ₂]; rw [phiRateTwo_def, hω, hsqrt]; dsimp [α]; norm_num
  have hA0 : A0 = -1 / 5 := by
    dsimp [A0]; rw [coeffAZero_def]; dsimp [α]; rw [hσ, hΔ, hE]; norm_num
  have hΨ : ΨN = 3 / 2 := by dsimp [ΨN, N]; rw [hφ1, hφ2]; norm_num
  have hG : GN = 1 / 4 := by
    dsimp [GN, N]; rw [hφ1, hφ2, hA0, hΨ, hσ, hΔ]; dsimp [α, μ]; norm_num
  have hC : CN = 77 / 96 := by
    dsimp [CN, N]
    simp only [Nat.cast_one, neg_mul, one_mul, pow_one, zpow_neg, zpow_one]
    rw [hE_neg, hA0, hG, hφ1, hφ2]
    norm_num
  have hnS : nS = 77 / 96 := by
    dsimp [nS, N]
    simp only [Nat.cast_one, neg_mul, one_mul]
    rw [hE_neg, hσ, hC]; dsimp [μ]; norm_num
  have hn0 : n0 = 77 / 384 := by dsimp [n0]; rw [hG, hnS]; norm_num
  have hn1 : n1 = 77 / 576 := by
    dsimp [n1]
    rw [finiteStStSeq_def, finiteF1_def, finiteF2_def, coeffAMu_zero, phiMuOne_zero, phiMuTwo_zero]
    simp only [Nat.cast_one, neg_mul, one_mul, pow_one]
    change Real.exp (-E) * (A0 * nS +
      (A0 * nS + (n0 - A0 * nS) * φ₂ ^ (N + 1)) / (φ₂ ^ (N + 1) - φ₁ ^ (N + 1)) * φ₁ +
      (A0 * nS + (n0 - A0 * nS) * φ₁ ^ (N + 1)) / (φ₁ ^ (N + 1) - φ₂ ^ (N + 1)) * φ₂) = 77 / 576
    dsimp [N]
    rw [hE_neg, hA0, hnS, hn0, hφ1, hφ2]
    norm_num
  have hM : M = 1309 / 1152 := by dsimp [M]; rw [hnS, hn0, hn1]; norm_num
  simp only [N, Nat.cast_one, neg_mul, one_mul]
  rw [hE_neg, hσ, hnS, hM]
  dsimp [μ]
  norm_num

end CompleteAlgebraicSolution

end Papers.arxiv_2508_19983
