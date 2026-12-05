module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_10724.DeterministicDynamics
public import Papers.arxiv_2506_10724.GammaProperties

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Logistic Equilibrium Branches, Moment Identities, and Dynamical Stability

This module formalizes the stochastic logistic model $X_{t+1} = r X_t (1 - X_t) \varepsilon_t$
at a Gamma-distributed steady state $X_t \sim \mathrm{Gamma}(k, \theta)$ with mean- and
variance-stationarity $E[X_{t+1}] = E[X_t]$ and $\mathrm{Var}[X_{t+1}] = \mathrm{Var}[X_t]$,
assuming $\varepsilon_t$ is independent of $X_t$ with $E[\varepsilon_t] = 1$.

## Main declarations

* `Papers.arxiv_2506_10724.logisticGrowthBranchPlus`,
  `Papers.arxiv_2506_10724.logisticGrowthBranchMinus`, and their `_def`, range, zero-variance,
  and monotonicity API (`logisticGrowthBranchMinus_ge_one`, `logisticGrowthBranchMinus_gt_one`,
  `logisticGrowthBranchMinus_le_branchPlus`, `logisticGrowthBranchMinus_lt_branchPlus`,
  `logisticGrowthBranchPlus_le_zeroVar`, `logisticGrowthBranchPlus_lt_three`,
  `logisticGrowthBranchMinus_zero_var`, `logisticGrowthBranchPlus_zero_var`,
  `five_thirds_lt_logisticGrowthBranchPlus_zero`, `logisticGrowthBranchPlus_zero_lt_three`,
  `zeroVar_branchPlus_mem_Ioo`, `strictMonoOn_logisticGrowthBranchPlus_zero`,
  `logisticGrowthBranchPlus_quadratic_eq`, `logisticGrowthBranchMinus_quadratic_eq`).
* `Papers.arxiv_2506_10724.stochasticLogistic_integrable`,
  `Papers.arxiv_2506_10724.stochasticLogistic_integral_eq`,
  `Papers.arxiv_2506_10724.stochasticLogistic_memLp_two_of_var_eq`,
  `Papers.arxiv_2506_10724.stochasticLogistic_integral_sq_eq_of_memLp`,
  `Papers.arxiv_2506_10724.stochasticLogistic_integral_sq_eq`,
  `Papers.arxiv_2506_10724.logistic_theta_eq_of_mean_eq`,
  `Papers.arxiv_2506_10724.stochasticLogistic_quadratic_eq`,
  `Papers.arxiv_2506_10724.stochasticLogistic_discriminant_eq`: automatic `L¹`/`L²` inference
  and exact moment and equilibrium identities.
* `Papers.arxiv_2506_10724.stochasticLogistic_equilibrium_branches`,
  `Papers.arxiv_2506_10724.stochasticLogistic_zero_variance_eq`,
  `Papers.arxiv_2506_10724.stochasticLogistic_isDiscreteLocallyAsymptoticallyStable`:
  characterization of the equilibrium branches, perturbation-variance bounds, zero-variance
  specialization, and absence of transitions to chaos (local asymptotic stability of $1 - 1 / r$).
* `Papers.arxiv_2506_10724.twoPointPerturbMeasure` and its probability, nonnegativity, mean,
  `L²`, and variance API, together with
  `Papers.arxiv_2506_10724.exists_stochasticLogistic_equilibrium`,
  `Papers.arxiv_2506_10724.exists_stochasticLogistic_equilibrium_plus`,
  `Papers.arxiv_2506_10724.exists_stochasticLogistic_equilibrium_minus`,
  `Papers.arxiv_2506_10724.stochasticLogistic_feasible_growthRate_iff`, and
  `Papers.arxiv_2506_10724.stochasticLogistic_feasible_growthRate_ssubset`: non-vacuity,
  full-domain realizability on `ℝ × ℝ`, exact feasible growth-rate interval characterization
  `r ∈ Set.Ioc 1 ((3 * k + 5) / (k + 3))`, and strict expansion of the feasible interval with `k`.
* `Papers.arxiv_2506_10724.not_exists_stochasticLogistic_equilibrium_at_k_100_var_10`:
  infeasibility witness for the Section 3.1.1 prose example $\mathrm{Var}(\varepsilon_t) = 10$,
  $k = 100$.

## Source correspondence

`chaos4-15.tex` (`arXiv:2506.10724v1`):

* Section 3–3.1 (Theorem 2, equations (21)–(23)): `logisticGrowthBranchPlus`,
  `logisticGrowthBranchMinus`, `stochasticLogistic_equilibrium_branches`,
  `stochasticLogistic_zero_variance_eq`,
  `stochasticLogistic_isDiscreteLocallyAsymptoticallyStable`.
* Section 3.1.1 (Figure 1, lines 220--285; cf. Appendix equations (52)–(53)):
  `stochasticLogistic_equilibrium_branches`, `strictMonoOn_logisticGrowthBranchPlus_zero`,
  `exists_stochasticLogistic_equilibrium`, `stochasticLogistic_feasible_growthRate_iff`,
  `stochasticLogistic_feasible_growthRate_ssubset`, and
  `not_exists_stochasticLogistic_equilibrium_at_k_100_var_10`.
* Appendix Section 5.1 (equations (28)–(55)):
  `stochasticLogistic_integrable`, `stochasticLogistic_integral_eq`,
  `stochasticLogistic_memLp_two_of_var_eq`, `stochasticLogistic_integral_sq_eq`,
  `logistic_theta_eq_of_mean_eq`, `stochasticLogistic_quadratic_eq`,
  `stochasticLogistic_discriminant_eq`, `logisticGrowthBranchMinus_ge_one`,
  `logisticGrowthBranchMinus_gt_one`, `logisticGrowthBranchMinus_le_branchPlus`,
  `logisticGrowthBranchPlus_le_zeroVar`, `logisticGrowthBranchPlus_lt_three`.
-/

public section

namespace Papers.arxiv_2506_10724

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

/-! ### Section 1: Equilibrium Growth-Rate Branches and Range API -/

section Branches

/-- Upper equilibrium growth-rate branch $r_+(k, v)$ for the stochastic logistic model with
Gamma shape $k$ and perturbation variance $v$. -/
noncomputable def logisticGrowthBranchPlus (k v : ℝ) : ℝ :=
  ((2 * k + 4) + (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3)

/-- Lower equilibrium growth-rate branch $r_-(k, v)$ for the stochastic logistic model with
Gamma shape $k$ and perturbation variance $v$. -/
noncomputable def logisticGrowthBranchMinus (k v : ℝ) : ℝ :=
  ((2 * k + 4) - (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3)

/-- Definitional unfolding of `logisticGrowthBranchPlus`. -/
theorem logisticGrowthBranchPlus_def (k v : ℝ) :
    logisticGrowthBranchPlus k v =
      ((2 * k + 4) + (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3) := by
  unfold logisticGrowthBranchPlus
  rfl

/-- Definitional unfolding of `logisticGrowthBranchMinus`. -/
theorem logisticGrowthBranchMinus_def (k v : ℝ) :
    logisticGrowthBranchMinus k v =
      ((2 * k + 4) - (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3) := by
  unfold logisticGrowthBranchMinus
  rfl

private lemma radicand_le_one {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) :
    (1 - v * (k + 2)) / (v + 1) ≤ 1 := by
  have hv1 : 0 < v + 1 := by linarith
  rw [div_le_one hv1]
  nlinarith

private lemma radicand_lt_one {k v : ℝ} (hk : 0 < k) (hv0 : 0 < v) :
    (1 - v * (k + 2)) / (v + 1) < 1 := by
  have hv1 : 0 < v + 1 := by linarith
  rw [div_lt_one hv1]
  nlinarith

private lemma radicand_nonneg {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) (hv_le : v ≤ 1 / (k + 2)) :
    0 ≤ (1 - v * (k + 2)) / (v + 1) := by
  have hk2 : 0 < k + 2 := by linarith
  have hmul : v * (k + 2) ≤ 1 := (le_div_iff₀ hk2).mp hv_le
  exact div_nonneg (sub_nonneg.mpr hmul) (by linarith)

private lemma radicand_pos {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) (hv_lt : v < 1 / (k + 2)) :
    0 < (1 - v * (k + 2)) / (v + 1) := by
  have hk2 : 0 < k + 2 := by linarith
  have hmul : v * (k + 2) < 1 := (lt_div_iff₀ hk2).mp hv_lt
  exact div_pos (sub_pos.mpr hmul) (by linarith)

/-- For `0 < k`, the lower logistic branch never exceeds the upper branch. -/
theorem logisticGrowthBranchMinus_le_branchPlus {k : ℝ} (hk : 0 < k) (v : ℝ) :
    logisticGrowthBranchMinus k v ≤ logisticGrowthBranchPlus k v := by
  rw [logisticGrowthBranchMinus_def, logisticGrowthBranchPlus_def]
  have hk3 : 0 < k + 3 := by linarith
  refine div_le_div_of_nonneg_right ?_ hk3.le
  have hterm : 0 ≤ (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- For `0 < k` and `0 ≤ v < 1 / (k + 2)`, the lower logistic branch is strictly less than the
upper branch. -/
theorem logisticGrowthBranchMinus_lt_branchPlus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_lt : v < 1 / (k + 2)) :
    logisticGrowthBranchMinus k v < logisticGrowthBranchPlus k v := by
  rw [logisticGrowthBranchMinus_def, logisticGrowthBranchPlus_def]
  have hk3 : 0 < k + 3 := by linarith
  refine div_lt_div_of_pos_right ?_ hk3
  have hsqrt : 0 < Real.sqrt ((1 - v * (k + 2)) / (v + 1)) :=
    Real.sqrt_pos_of_pos (radicand_pos hk hv0 hv_lt)
  have hterm : 0 < (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1)) :=
    mul_pos (by linarith) hsqrt
  linarith

/-- For `0 < k` and `0 ≤ v`, the lower logistic branch satisfies
`1 ≤ logisticGrowthBranchMinus k v`. -/
theorem logisticGrowthBranchMinus_ge_one {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) :
    1 ≤ logisticGrowthBranchMinus k v := by
  rw [logisticGrowthBranchMinus_def]
  have hk3 : 0 < k + 3 := by linarith
  rw [le_div_iff₀ hk3]
  have hsqrt : Real.sqrt ((1 - v * (k + 2)) / (v + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (radicand_le_one hk hv0)
  nlinarith

/-- For `0 < k` and `0 < v`, the lower logistic branch satisfies
`1 < logisticGrowthBranchMinus k v`. -/
theorem logisticGrowthBranchMinus_gt_one {k v : ℝ} (hk : 0 < k) (hv0 : 0 < v) :
    1 < logisticGrowthBranchMinus k v := by
  rw [logisticGrowthBranchMinus_def]
  have hk3 : 0 < k + 3 := by linarith
  rw [lt_div_iff₀ hk3]
  have hsqrt : Real.sqrt ((1 - v * (k + 2)) / (v + 1)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using radicand_lt_one hk hv0)
  nlinarith

/-- For `0 < k` and `0 ≤ v`, the upper logistic branch is bounded above by its zero-variance value
`(3 * k + 5) / (k + 3)`. -/
theorem logisticGrowthBranchPlus_le_zeroVar {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) :
    logisticGrowthBranchPlus k v ≤ (3 * k + 5) / (k + 3) := by
  rw [logisticGrowthBranchPlus_def]
  have hk3 : 0 < k + 3 := by linarith
  refine div_le_div_of_nonneg_right ?_ hk3.le
  have hsqrt : Real.sqrt ((1 - v * (k + 2)) / (v + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (radicand_le_one hk hv0)
  nlinarith

/-- For `0 < k` and `0 ≤ v`, the upper logistic branch is strictly less than `3`. -/
theorem logisticGrowthBranchPlus_lt_three {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) :
    logisticGrowthBranchPlus k v < 3 := by
  have hk3 : 0 < k + 3 := by linarith
  have hle := logisticGrowthBranchPlus_le_zeroVar hk hv0
  have hlt : (3 * k + 5) / (k + 3) < 3 := by
    rw [div_lt_iff₀ hk3]
    linarith
  exact hle.trans_lt hlt

/-- Zero-variance specialization of the lower logistic branch: for `0 < k`,
`logisticGrowthBranchMinus k 0 = 1`. -/
theorem logisticGrowthBranchMinus_zero_var {k : ℝ} (hk : 0 < k) :
    logisticGrowthBranchMinus k 0 = 1 := by
  rw [logisticGrowthBranchMinus_def]
  have hk3 : k + 3 ≠ 0 := by linarith
  simp only [zero_mul, sub_zero, zero_add, div_one, Real.sqrt_one, mul_one]
  field_simp [hk3]
  ring

/-- Zero-variance specialization of the upper logistic branch:
`logisticGrowthBranchPlus k 0 = (3 * k + 5) / (k + 3)`. -/
theorem logisticGrowthBranchPlus_zero_var (k : ℝ) :
    logisticGrowthBranchPlus k 0 = (3 * k + 5) / (k + 3) := by
  rw [logisticGrowthBranchPlus_def]
  simp only [zero_mul, sub_zero, zero_add, div_one, Real.sqrt_one, mul_one]
  ring

/-- For `0 < k`, the zero-variance upper branch exceeds `5 / 3`. -/
theorem five_thirds_lt_logisticGrowthBranchPlus_zero {k : ℝ} (hk : 0 < k) :
    5 / 3 < logisticGrowthBranchPlus k 0 := by
  rw [logisticGrowthBranchPlus_zero_var, lt_div_iff₀ (by linarith : 0 < k + 3)]
  linarith

/-- For `0 < k`, the zero-variance upper branch is strictly less than `3`. -/
theorem logisticGrowthBranchPlus_zero_lt_three {k : ℝ} (hk : 0 < k) :
    logisticGrowthBranchPlus k 0 < 3 := by
  rw [logisticGrowthBranchPlus_zero_var, div_lt_iff₀ (by linarith : 0 < k + 3)]
  linarith

/-- For `0 < k`, the zero-variance equilibrium value `(3 * k + 5) / (k + 3)` lies strictly
between `5 / 3` and `3`. -/
theorem zeroVar_branchPlus_mem_Ioo {k : ℝ} (hk : 0 < k) :
    5 / 3 < (3 * k + 5) / (k + 3) ∧ (3 * k + 5) / (k + 3) < 3 := by
  rw [← logisticGrowthBranchPlus_zero_var]
  exact ⟨five_thirds_lt_logisticGrowthBranchPlus_zero hk,
    logisticGrowthBranchPlus_zero_lt_three hk⟩

/-- At zero perturbation variance, the upper equilibrium growth rate
`k ↦ logisticGrowthBranchPlus k 0` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_logisticGrowthBranchPlus_zero :
    StrictMonoOn (fun k ↦ logisticGrowthBranchPlus k 0) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  simp only [logisticGrowthBranchPlus_zero_var]
  have hk₁3 : 0 < k₁ + 3 := by linarith [mem_Ioi.mp hk₁]
  have hk₂3 : 0 < k₂ + 3 := by linarith [mem_Ioi.mp hk₂]
  rw [div_lt_div_iff₀ hk₁3 hk₂3]
  nlinarith

/-- Algebraic completion-of-squares equivalence between the logistic equilibrium quadratic
`(k + 3) * r ^ 2 - (4 * k + 8) * r + (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0` and its
discriminant form
`(2 * (k + 3) * r - (4 * k + 8)) ^ 2 = 4 * (k + 1) ^ 2 * ((1 - v * (k + 2)) / (v + 1))`. -/
theorem logistic_quadratic_eq_iff_discriminant {k v r : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) :
    (k + 3) * r ^ 2 - (4 * k + 8) * r + (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0 ↔
      (2 * (k + 3) * r - (4 * k + 8)) ^ 2 =
        4 * (k + 1) ^ 2 * ((1 - v * (k + 2)) / (v + 1)) := by
  have hk3 : k + 3 ≠ 0 := by linarith
  have hv1 : v + 1 ≠ 0 := by linarith
  have hdiff :
      (2 * (k + 3) * r - (4 * k + 8)) ^ 2 -
        4 * (k + 1) ^ 2 * ((1 - v * (k + 2)) / (v + 1)) =
      4 * (k + 3) *
        ((k + 3) * r ^ 2 - (4 * k + 8) * r + (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2)) := by
    field_simp [hv1]
    ring
  constructor
  · intro hq
    rw [hq, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  · intro hd
    rw [hd, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h4 | hq
    · exfalso; exact absurd h4 (mul_ne_zero (by norm_num) hk3)
    · exact hq

/-- For `0 < k` and `0 ≤ v ≤ 1 / (k + 2)`, `logisticGrowthBranchPlus k v` solves the equilibrium
quadratic equation. -/
theorem logisticGrowthBranchPlus_quadratic_eq {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ 1 / (k + 2)) :
    (k + 3) * (logisticGrowthBranchPlus k v) ^ 2 - (4 * k + 8) * logisticGrowthBranchPlus k v +
      (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0 := by
  rw [logistic_quadratic_eq_iff_discriminant hk hv0, logisticGrowthBranchPlus_def]
  have hk3 : k + 3 ≠ 0 := by linarith
  have hlin :
      2 * (k + 3) *
          (((2 * k + 4) + (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3)) -
        (4 * k + 8) =
      2 * (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1)) := by
    field_simp [hk3]
    ring
  rw [hlin, mul_pow, Real.sq_sqrt (radicand_nonneg hk hv0 hv_le)]
  ring

/-- For `0 < k` and `0 ≤ v ≤ 1 / (k + 2)`, `logisticGrowthBranchMinus k v` solves the equilibrium
quadratic equation. -/
theorem logisticGrowthBranchMinus_quadratic_eq {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ 1 / (k + 2)) :
    (k + 3) * (logisticGrowthBranchMinus k v) ^ 2 - (4 * k + 8) * logisticGrowthBranchMinus k v +
      (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0 := by
  rw [logistic_quadratic_eq_iff_discriminant hk hv0, logisticGrowthBranchMinus_def]
  have hk3 : k + 3 ≠ 0 := by linarith
  have hlin :
      2 * (k + 3) *
          (((2 * k + 4) - (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) / (k + 3)) -
        (4 * k + 8) =
      -(2 * (k + 1) * Real.sqrt ((1 - v * (k + 2)) / (v + 1))) := by
    field_simp [hk3]
    ring
  rw [hlin, neg_sq, mul_pow, Real.sq_sqrt (radicand_nonneg hk hv0 hv_le)]
  ring

end Branches

/-! ### Section 2: Moment and Equilibrium Identities -/

section MomentsAndEquilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X X₁ ε : Ω → ℝ} {k θ r : ℝ}

private lemma integrable_eps_of_integral_eq_one (hε_mean : ∫ ω, ε ω ∂μ = 1) :
    Integrable ε μ := by
  by_contra hnot
  have h0 : ∫ ω, ε ω ∂μ = 0 := integral_undef hnot
  linarith

private lemma integrable_logisticMap_comp (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (r : ℝ) :
    Integrable (fun ω ↦ Dynamics.logisticMap r (X ω)) μ := by
  have hX1 := integrable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hX2 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 2
  have hfun : (fun ω ↦ Dynamics.logisticMap r (X ω)) =
      fun ω ↦ r * X ω - r * X ω ^ 2 := by
    ext ω
    rw [Dynamics.logisticMap_apply]
    ring
  rw [hfun]
  exact (hX1.const_mul r).sub (hX2.const_mul r)

private lemma integrable_sq_logisticMap_comp (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (r : ℝ) :
    Integrable (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2) μ := by
  have hX2 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 2
  have hX3 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 3
  have hX4 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 4
  have hfun : (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2) =
      fun ω ↦ r ^ 2 * X ω ^ 2 - 2 * r ^ 2 * X ω ^ 3 + r ^ 2 * X ω ^ 4 := by
    ext ω
    rw [Dynamics.logisticMap_apply]
    ring
  rw [hfun]
  exact ((hX2.const_mul _).sub (hX3.const_mul _)).add (hX4.const_mul _)

private lemma integral_sq_logisticMap_comp (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (r : ℝ) :
    ∫ ω, Dynamics.logisticMap r (X ω) ^ 2 ∂μ =
      r ^ 2 * k * (k + 1) * θ ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) := by
  have hX2 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 2
  have hX3 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 3
  have hX4 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 4
  have hfun : (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2) =
      fun ω ↦ (r ^ 2 * X ω ^ 2 - 2 * r ^ 2 * X ω ^ 3) + r ^ 2 * X ω ^ 4 := by
    ext ω
    rw [Dynamics.logisticMap_apply]
    ring
  rw [hfun,
    integral_add (f := fun ω ↦ r ^ 2 * X ω ^ 2 - 2 * r ^ 2 * X ω ^ 3)
      (g := fun ω ↦ r ^ 2 * X ω ^ 4) ((hX2.const_mul _).sub (hX3.const_mul _))
      (hX4.const_mul _),
    integral_sub (f := fun ω ↦ r ^ 2 * X ω ^ 2) (g := fun ω ↦ 2 * r ^ 2 * X ω ^ 3)
      (hX2.const_mul _) (hX3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_of_map_eq_gammaScaleMeasure hk hθ hX,
    integral_pow_three_of_map_eq_gammaScaleMeasure hk hθ hX,
    integral_pow_four_of_map_eq_gammaScaleMeasure hk hθ hX]
  ring

private lemma indepFun_sq_logisticMap (hindep : IndepFun X ε μ) (r : ℝ) :
    (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2) ⟂ᵢ[μ] (fun ω ↦ ε ω ^ 2) :=
  (hindep.comp (Dynamics.continuous_logisticMap r).measurable measurable_id).comp
    (measurable_id.pow_const 2) (measurable_id.pow_const 2)

/-- Under `X ~ gammaScaleMeasure k θ`, `IndepFun X ε μ`, `∫ ε = 1`, and the stochastic logistic
update `X₁ =ᵐ r X (1 - X) ε`, both `ε` and `X₁` are automatically integrable. -/
theorem stochasticLogistic_integrable (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    Integrable ε μ ∧ Integrable X₁ μ := by
  have hε_int : Integrable ε μ := integrable_eps_of_integral_eq_one hε_mean
  have hL_int := integrable_logisticMap_comp hk hθ hX r
  have hindep_L : (fun ω ↦ Dynamics.logisticMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (Dynamics.continuous_logisticMap r).measurable measurable_id
  exact ⟨hε_int, (hindep_L.integrable_mul hL_int hε_int).congr hstep.symm⟩

/-- First moment of the stochastic logistic update:
`∫ ω, X₁ ω ∂μ = r * k * θ * (1 - (k + 1) * θ)`. -/
theorem stochasticLogistic_integral_eq (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    ∫ ω, X₁ ω ∂μ = r * k * θ * (1 - (k + 1) * θ) := by
  have hε_int : Integrable ε μ := integrable_eps_of_integral_eq_one hε_mean
  have hL_int := integrable_logisticMap_comp hk hθ hX r
  have hindep_L : (fun ω ↦ Dynamics.logisticMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (Dynamics.continuous_logisticMap r).measurable measurable_id
  rw [integral_congr_ae hstep,
    hindep_L.integral_fun_mul_eq_mul_integral hL_int.aestronglyMeasurable
      hε_int.aestronglyMeasurable,
    hε_mean, mul_one]
  have hX1 := integrable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hX2 := integrable_pow_of_map_eq_gammaScaleMeasure hk hθ hX 2
  have hfun : (fun ω ↦ Dynamics.logisticMap r (X ω)) = fun ω ↦ r * X ω - r * X ω ^ 2 := by
    ext ω; rw [Dynamics.logisticMap_apply]; ring
  rw [hfun, integral_sub (hX1.const_mul r) (hX2.const_mul r), integral_const_mul,
    integral_const_mul, integral_of_map_eq_gammaScaleMeasure hk hθ hX,
    integral_sq_of_map_eq_gammaScaleMeasure hk hθ hX]
  ring

/-- Automatic `L²` membership of both `X₁` and `ε` deduced from variance equilibrium
`Var[X₁; μ] = Var[X; μ]` without any prior `MemLp` hypothesis. -/
theorem stochasticLogistic_memLp_two_of_var_eq [IsProbabilityMeasure μ] (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hvar : Var[X₁; μ] = Var[X; μ]) :
    MemLp X₁ 2 μ ∧ MemLp ε 2 μ := by
  obtain ⟨hε_int, hX₁_int⟩ := stochasticLogistic_integrable hk hθ hX hindep hε_mean hstep
  have hvar_pos : 0 < Var[X; μ] := by
    rw [variance_of_map_eq_gammaScaleMeasure hk hθ hX]; positivity
  have hX₁_var_ne : Var[X₁; μ] ≠ 0 := by rw [hvar]; exact hvar_pos.ne'
  have hX₁_memLp : MemLp X₁ 2 μ :=
    memLp_two_of_variance_ne_zero hX₁_int.aestronglyMeasurable hX₁_var_ne
  have hL_sq_int := integrable_sq_logisticMap_comp hk hθ hX r
  have hL_sq_ne : ¬ (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2) =ᵐ[μ] 0 := by
    intro h0
    have hX₁_0 : X₁ =ᵐ[μ] 0 := by
      filter_upwards [hstep, h0] with ω hω1 hω0
      have hL0 : Dynamics.logisticMap r (X ω) = 0 :=
        sq_eq_zero_iff.mp (by simpa only [Pi.zero_apply] using hω0)
      change X₁ ω = 0
      rw [hω1, hL0, zero_mul]
    have hvar0 : Var[X₁; μ] = 0 := by rw [variance_congr hX₁_0, variance_zero]
    exact hX₁_var_ne hvar0
  have hprod_sq_int : Integrable (fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2 * ε ω ^ 2) μ := by
    refine hX₁_memLp.integrable_sq.congr ?_
    filter_upwards [hstep] with ω hω; rw [hω, mul_pow]
  have hε_sq_asm : AEStronglyMeasurable (fun ω ↦ ε ω ^ 2) μ :=
    (hε_int.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
  have hε_sq_int : Integrable (fun ω ↦ ε ω ^ 2) μ :=
    (indepFun_sq_logisticMap hindep r).integrable_right_of_integrable_op ((· * ·) : ℝ → ℝ → ℝ)
      (1 : ℝ≥0) (by norm_num : (1 : ℝ≥0) ≠ 0) (fun x y ↦ by simp [eNorm_mul]) hprod_sq_int
      hL_sq_int.aestronglyMeasurable hε_sq_asm hL_sq_ne
  exact ⟨hX₁_memLp, (memLp_two_iff_integrable_sq hε_int.aestronglyMeasurable).mpr hε_sq_int⟩

/-- Second-moment formula for the stochastic logistic update given `MemLp ε 2 μ` (without requiring
`Var[X₁; μ] = Var[X; μ]`), also proving `MemLp X₁ 2 μ`. -/
theorem stochasticLogistic_integral_sq_eq_of_memLp [IsProbabilityMeasure μ] (hk : 0 < k)
    (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hε_memLp : MemLp ε 2 μ) :
    MemLp X₁ 2 μ ∧
      ∫ ω, X₁ ω ^ 2 ∂μ =
        r ^ 2 * k * (k + 1) * θ ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) *
          (Var[ε; μ] + 1) := by
  have hX₁_asm : AEStronglyMeasurable X₁ μ :=
    (stochasticLogistic_integrable hk hθ hX hindep hε_mean hstep).2.aestronglyMeasurable
  have hL_sq_int := integrable_sq_logisticMap_comp hk hθ hX r
  have hε_sq_int : Integrable (fun ω ↦ ε ω ^ 2) μ := hε_memLp.integrable_sq
  have hindep_sq := indepFun_sq_logisticMap hindep r
  have hX₁_sq_int : Integrable (fun ω ↦ X₁ ω ^ 2) μ := by
    refine (hindep_sq.integrable_mul hL_sq_int hε_sq_int).congr ?_
    filter_upwards [hstep] with ω hω; rw [hω, mul_pow]; rfl
  have hX₁_memLp : MemLp X₁ 2 μ := (memLp_two_iff_integrable_sq hX₁_asm).mpr hX₁_sq_int
  have hε_sq_eq : ∫ ω, ε ω ^ 2 ∂μ = Var[ε; μ] + 1 := by
    have hv := variance_eq_sub hε_memLp
    simp only [Pi.pow_apply, hε_mean, one_pow] at hv
    linarith
  have hstep_sq : (fun ω ↦ X₁ ω ^ 2) =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) ^ 2 * ε ω ^ 2 := by
    filter_upwards [hstep] with ω hω; rw [hω, mul_pow]
  refine ⟨hX₁_memLp, ?_⟩
  rw [integral_congr_ae hstep_sq,
    hindep_sq.integral_fun_mul_eq_mul_integral hL_sq_int.aestronglyMeasurable
      hε_sq_int.aestronglyMeasurable,
    integral_sq_logisticMap_comp hk hθ hX r, hε_sq_eq]

/-- Second moment of the stochastic logistic update deduced automatically from variance
stationarity `Var[X₁; μ] = Var[X; μ]`. -/
theorem stochasticLogistic_integral_sq_eq [IsProbabilityMeasure μ] (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hvar : Var[X₁; μ] = Var[X; μ]) :
    ∫ ω, X₁ ω ^ 2 ∂μ =
      r ^ 2 * k * (k + 1) * θ ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) *
        (Var[ε; μ] + 1) :=
  (stochasticLogistic_integral_sq_eq_of_memLp hk hθ hX hindep hε_mean hstep
    (stochasticLogistic_memLp_two_of_var_eq hk hθ hX hindep hε_mean hstep hvar).2).2

/-- Scale parameter relation from mean stationarity:
`∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ` implies `r ≠ 0`, `r ≠ 1`, and `θ = (r - 1) / (r * (k + 1))`. -/
theorem logistic_theta_eq_of_mean_eq (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) :
    r ≠ 0 ∧ r ≠ 1 ∧ θ = (r - 1) / (r * (k + 1)) := by
  have heq : r * k * θ * (1 - (k + 1) * θ) = k * θ := by
    rw [← stochasticLogistic_integral_eq hk hθ hX hindep hε_mean hstep,
      ← integral_of_map_eq_gammaScaleMeasure hk hθ hX, hmean]
  have hkθ : k * θ ≠ 0 := (mul_pos hk hθ).ne'
  have h1 : r * (1 - (k + 1) * θ) = 1 := by
    have hmul : r * (1 - (k + 1) * θ) * (k * θ) = 1 * (k * θ) := by linarith
    exact mul_right_cancel₀ hkθ hmul
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr, zero_mul] at h1
    exact zero_ne_one h1
  have hr1 : r ≠ 1 := by
    intro hr
    rw [hr, one_mul] at h1
    have hpos : 0 < (k + 1) * θ := mul_pos (by linarith) hθ
    linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have hθ_eq : θ = (r - 1) / (r * (k + 1)) := by
    rw [eq_div_iff (mul_ne_zero hr0 hk1)]
    linarith
  exact ⟨hr0, hr1, hθ_eq⟩

private lemma logistic_factored_eq_of_mean_var [IsProbabilityMeasure μ] (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    (r - 1) * (-r * (k + 3) + 3 * k + 5) =
      Var[ε; μ] / (Var[ε; μ] + 1) * (k + 1) ^ 2 := by
  obtain ⟨hr0, -, hθ_eq⟩ := logistic_theta_eq_of_mean_eq hk hθ hX hindep hε_mean hstep hmean
  obtain ⟨hX₁_memLp, _⟩ :=
    stochasticLogistic_memLp_two_of_var_eq hk hθ hX hindep hε_mean hstep hvar
  have hX_memLp : MemLp X 2 μ := memLp_of_map_eq_gammaScaleMeasure hk hθ hX 2
  have hX₁_var := variance_eq_sub hX₁_memLp
  have hX_var := variance_eq_sub hX_memLp
  have hsq_eq : ∫ ω, X₁ ω ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ := by
    have heq : Var[X₁; μ] + (∫ ω, X₁ ω ∂μ) ^ 2 = Var[X; μ] + (∫ ω, X ω ∂μ) ^ 2 := by
      rw [hvar, hmean]
    simp only [Pi.pow_apply] at hX₁_var hX_var
    linarith
  have hprod_eq :
      r ^ 2 * k * (k + 1) * θ ^ 2 *
          (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) * (Var[ε; μ] + 1) =
        k * (k + 1) * θ ^ 2 := by
    rw [← stochasticLogistic_integral_sq_eq hk hθ hX hindep hε_mean hstep hvar, hsq_eq,
      integral_sq_of_map_eq_gammaScaleMeasure hk hθ hX]
  have hcoeff_pos : 0 < k * (k + 1) * θ ^ 2 := by positivity
  have hnorm :
      r ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) * (Var[ε; μ] + 1) = 1 := by
    have hmul :
        r ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) * (Var[ε; μ] + 1) *
          (k * (k + 1) * θ ^ 2) = 1 * (k * (k + 1) * θ ^ 2) := by
      linarith
    exact mul_right_cancel₀ hcoeff_pos.ne' hmul
  have hk1 : k + 1 ≠ 0 := by linarith
  have hv1 : Var[ε; μ] + 1 ≠ 0 := by linarith [variance_nonneg ε μ]
  have hr_eq :
      r ^ 2 * (1 - 2 * (k + 2) * ((r - 1) / (r * (k + 1))) +
          (k + 2) * (k + 3) * ((r - 1) / (r * (k + 1))) ^ 2) =
        1 / (Var[ε; μ] + 1) := (eq_div_iff hv1).mpr (by rw [← hθ_eq]; exact hnorm)
  have hlhs :
      (k + 1) ^ 2 -
        (k + 1) ^ 2 *
          (r ^ 2 * (1 - 2 * (k + 2) * ((r - 1) / (r * (k + 1))) +
            (k + 2) * (k + 3) * ((r - 1) / (r * (k + 1))) ^ 2)) =
      (r - 1) * (-r * (k + 3) + 3 * k + 5) := by
    field_simp [hr0, hk1]
    ring
  rw [hr_eq] at hlhs
  rw [← hlhs]
  field_simp [hv1]
  ring

/-- Equilibrium quadratic equation satisfied by the growth rate `r` under mean and variance
stationarity. -/
theorem stochasticLogistic_quadratic_eq [IsProbabilityMeasure μ] (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    (k + 3) * r ^ 2 - (4 * k + 8) * r +
      (3 * k + 5 + Var[ε; μ] / (Var[ε; μ] + 1) * (k + 1) ^ 2) = 0 := by
  have hfac := logistic_factored_eq_of_mean_var hk hθ hX hindep hε_mean hstep hmean hvar
  linarith

/-- Discriminant identity at stochastic logistic equilibrium. -/
theorem stochasticLogistic_discriminant_eq [IsProbabilityMeasure μ] (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    (2 * (k + 3) * r - (4 * k + 8)) ^ 2 =
      4 * (k + 1) ^ 2 * ((1 - Var[ε; μ] * (k + 2)) / (Var[ε; μ] + 1)) :=
  (logistic_quadratic_eq_iff_discriminant hk (variance_nonneg ε μ)).mp
    (stochasticLogistic_quadratic_eq hk hθ hX hindep hε_mean hstep hmean hvar)

end MomentsAndEquilibrium

/-! ### Section 3: Main Branch Theorem and Dynamical Stability -/

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X X₁ ε : Ω → ℝ} {k θ r : ℝ}

/-- **Equilibrium growth-rate branches for the stochastic logistic model**: if
`X ~ gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), `ε` is independent of `X` with `∫ ε = 1`, and the
logistic update `X₁ =ᵐ r X (1 - X) ε` preserves both mean and variance, then:
1. `0 ≤ Var[ε; μ] ≤ 1 / (k + 2)` and `Var[ε; μ] < 1 / 2`;
2. `1 < r < 3`;
3. `r = logisticGrowthBranchPlus k Var[ε; μ]`, or `0 < Var[ε; μ]` and
   `r = logisticGrowthBranchMinus k Var[ε; μ]`;
4. `θ = (r - 1) / (r * (k + 1))`. -/
theorem stochasticLogistic_equilibrium_branches (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    (0 ≤ Var[ε; μ] ∧ Var[ε; μ] ≤ 1 / (k + 2) ∧ Var[ε; μ] < 1 / 2) ∧
    (1 < r ∧ r < 3) ∧
    (r = logisticGrowthBranchPlus k Var[ε; μ] ∨
      (0 < Var[ε; μ] ∧ r = logisticGrowthBranchMinus k Var[ε; μ])) ∧
    θ = (r - 1) / (r * (k + 1)) := by
  have hv0 : 0 ≤ Var[ε; μ] := variance_nonneg ε μ
  have hv1 : 0 < Var[ε; μ] + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hk3 : 0 < k + 3 := by linarith
  obtain ⟨hr0, hr1, hθ_eq⟩ := logistic_theta_eq_of_mean_eq hk hθ hX hindep hε_mean hstep hmean
  have hfac := logistic_factored_eq_of_mean_var hk hθ hX hindep hε_mean hstep hmean hvar
  have hr_gt_one : 1 < r := by
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · exfalso
      have hr_sub : r - 1 < 0 := by linarith
      have hr_lin : 0 < -r * (k + 3) + 3 * k + 5 := by nlinarith
      have hlhs : (r - 1) * (-r * (k + 3) + 3 * k + 5) < 0 := mul_neg_of_neg_of_pos hr_sub hr_lin
      have hrhs : 0 ≤ Var[ε; μ] / (Var[ε; μ] + 1) * (k + 1) ^ 2 := by positivity
      linarith
    · exact absurd rfl hr0
    · by_contra hle
      have hr_lt : r < 1 := lt_of_le_of_ne (not_lt.mp hle) hr1
      have hθ_neg : θ < 0 := by
        rw [hθ_eq]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos hr_pos (by linarith))
      linarith
  have hr_lt_three : r < 3 := by
    have hfac_nn : 0 ≤ (r - 1) * (-r * (k + 3) + 3 * k + 5) := by rw [hfac]; positivity
    have hlin_nn : 0 ≤ -r * (k + 3) + 3 * k + 5 :=
      nonneg_of_mul_nonneg_right hfac_nn (sub_pos.mpr hr_gt_one)
    nlinarith
  have hdisc := stochasticLogistic_discriminant_eq hk hθ hX hindep hε_mean hstep hmean hvar
  have hdisc_nn : 0 ≤ 4 * (k + 1) ^ 2 * ((1 - Var[ε; μ] * (k + 2)) / (Var[ε; μ] + 1)) := by
    rw [← hdisc]; exact sq_nonneg _
  have hrad_nn : 0 ≤ (1 - Var[ε; μ] * (k + 2)) / (Var[ε; μ] + 1) :=
    nonneg_of_mul_nonneg_right hdisc_nn (by positivity)
  have hnum_nn : 0 ≤ 1 - Var[ε; μ] * (k + 2) :=
    nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using hrad_nn) (inv_pos.mpr hv1)
  have hv_le : Var[ε; μ] ≤ 1 / (k + 2) := (le_div_iff₀ hk2).mpr (by linarith)
  have hv_lt_half : Var[ε; μ] < 1 / 2 :=
    hv_le.trans_lt (div_lt_div_of_pos_left one_pos zero_lt_two (by linarith))
  have hsq_eq :
      (2 * (k + 3) * r - (4 * k + 8)) ^ 2 =
        (2 * (k + 1) * Real.sqrt ((1 - Var[ε; μ] * (k + 2)) / (Var[ε; μ] + 1))) ^ 2 := by
    rw [hdisc, mul_pow, Real.sq_sqrt hrad_nn]; ring
  have hbranch_raw :
      r = logisticGrowthBranchPlus k Var[ε; μ] ∨
        r = logisticGrowthBranchMinus k Var[ε; μ] := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · left; rw [logisticGrowthBranchPlus_def]; field_simp [hk3.ne']; linarith
    · right; rw [logisticGrowthBranchMinus_def]; field_simp [hk3.ne']; linarith
  have hbranch :
      r = logisticGrowthBranchPlus k Var[ε; μ] ∨
        (0 < Var[ε; μ] ∧ r = logisticGrowthBranchMinus k Var[ε; μ]) := by
    rcases hbranch_raw with hplus | hminus
    · exact Or.inl hplus
    · refine Or.inr ⟨lt_of_le_of_ne hv0 fun hv_zero ↦ ?_, hminus⟩
      rw [← hv_zero, logisticGrowthBranchMinus_zero_var hk] at hminus
      exact hr1 hminus
  exact ⟨⟨hv0, hv_le, hv_lt_half⟩, ⟨hr_gt_one, hr_lt_three⟩, hbranch, hθ_eq⟩

/-- At zero perturbation variance `Var[ε; μ] = 0`, the unique equilibrium logistic growth rate is
`r = (3 * k + 5) / (k + 3)`, which lies in `(5 / 3, 3)`. -/
theorem stochasticLogistic_zero_variance_eq (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ])
    (hε_var : Var[ε; μ] = 0) :
    r = (3 * k + 5) / (k + 3) ∧ 5 / 3 < r ∧ r < 3 := by
  obtain ⟨-, -, hbranch, -⟩ :=
    stochasticLogistic_equilibrium_branches hk hθ hX hindep hε_mean hstep hmean hvar
  rcases hbranch with hplus | ⟨hpos, -⟩
  · rw [hε_var, logisticGrowthBranchPlus_zero_var] at hplus
    rw [hplus]
    exact ⟨rfl, zeroVar_branchPlus_mem_Ioo hk⟩
  · linarith

/-- **Absence of transitions to chaos in the stochastic logistic model**: at any Gamma equilibrium
of the stochastic logistic equation, the deterministic logistic map `Dynamics.logisticMap r` is
locally asymptotically stable at its positive fixed point `1 - 1 / r`. -/
theorem stochasticLogistic_isDiscreteLocallyAsymptoticallyStable (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)
    (hmean : ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ) (hvar : Var[X₁; μ] = Var[X; μ]) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.logisticMap r) (1 - 1 / r) := by
  obtain ⟨-, ⟨hr1, hr3⟩, -, -⟩ :=
    stochasticLogistic_equilibrium_branches hk hθ hX hindep hε_mean hstep hmean hvar
  exact isDiscreteLocallyAsymptoticallyStable_logisticMap hr1 hr3

end MainTheorem

/-! ### Section 4: Two-Point Perturbation Law and Intended-Domain Realizability -/

section Realizability

/-- Two-point nonnegative perturbation probability distribution on `ℝ` with mean `1` and variance
`v ≥ 0`: mass `v / (1 + v)` at `0` and mass `1 / (1 + v)` at `1 + v`. -/
noncomputable def twoPointPerturbMeasure (v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (v / (1 + v)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (1 + v)) • Measure.dirac (1 + v)

/-- Definitional unfolding of `twoPointPerturbMeasure`. -/
theorem twoPointPerturbMeasure_def (v : ℝ) :
    twoPointPerturbMeasure v =
      ENNReal.ofReal (v / (1 + v)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (1 + v)) • Measure.dirac (1 + v) := by
  unfold twoPointPerturbMeasure
  rfl

/-- For `0 ≤ v`, `twoPointPerturbMeasure v` is a probability measure. -/
theorem isProbabilityMeasure_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) :
    IsProbabilityMeasure (twoPointPerturbMeasure v) := by
  refine ⟨?_⟩
  rw [twoPointPerturbMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (div_nonneg hv (by linarith)) (div_nonneg zero_le_one (by linarith))]
  have hv1 : 1 + v ≠ 0 := by linarith
  have hsum : v / (1 + v) + 1 / (1 + v) = 1 := by
    field_simp [hv1]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- For `0 ≤ v`, the identity variable is almost everywhere nonnegative under
`twoPointPerturbMeasure v`. -/
theorem ae_nonneg_id_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ᵐ[twoPointPerturbMeasure v] id := by
  change ∀ᵐ x ∂twoPointPerturbMeasure v, 0 ≤ x
  rw [ae_iff, twoPointPerturbMeasure_def]
  have hset : {x : ℝ | ¬ (0 ≤ x)} = Set.Iio 0 := by
    ext x
    simp
  rw [hset, add_apply, smul_apply, smul_apply]
  have h0 : Measure.dirac (0 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)]
  have h1 : Measure.dirac (1 + v) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp only [mem_Iio, not_lt]; linarith)]
  simp [h0, h1]

/-- Integration formula for any function `f : ℝ → ℝ` against `twoPointPerturbMeasure v` (`0 ≤ v`).
-/
theorem integral_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) (f : ℝ → ℝ) :
    Integrable f (twoPointPerturbMeasure v) ∧
      ∫ x, f x ∂twoPointPerturbMeasure v = v / (1 + v) * f 0 + 1 / (1 + v) * f (1 + v) := by
  rw [twoPointPerturbMeasure_def]
  have h0 : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (1 + v)) := integrable_dirac (by simp)
  have hs0 : Integrable f (ENNReal.ofReal (v / (1 + v)) • Measure.dirac 0) :=
    h0.smul_measure ENNReal.ofReal_ne_top
  have hs1 : Integrable f (ENNReal.ofReal (1 / (1 + v)) • Measure.dirac (1 + v)) :=
    h1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_add_measure.mpr ⟨hs0, hs1⟩, ?_⟩
  rw [integral_add_measure hs0 hs1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg hv (by linarith)),
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]

/-- For `0 ≤ v`, `twoPointPerturbMeasure v` has mean `1`. -/
theorem integral_id_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) :
    ∫ x, x ∂twoPointPerturbMeasure v = 1 := by
  rw [(integral_twoPointPerturbMeasure hv (fun x ↦ x)).2]
  have hv1 : 1 + v ≠ 0 := by linarith
  simp only [mul_zero, zero_add]
  field_simp [hv1]

/-- For `0 ≤ v`, the identity belongs to `L²(twoPointPerturbMeasure v)`. -/
theorem memLp_two_id_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) :
    MemLp (id : ℝ → ℝ) 2 (twoPointPerturbMeasure v) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integral_twoPointPerturbMeasure hv (fun x ↦ x ^ 2)).1

/-- For `0 ≤ v`, `twoPointPerturbMeasure v` has variance `v`. -/
theorem variance_id_twoPointPerturbMeasure {v : ℝ} (hv : 0 ≤ v) :
    Var[id; twoPointPerturbMeasure v] = v := by
  have hprob : IsProbabilityMeasure (twoPointPerturbMeasure v) :=
    isProbabilityMeasure_twoPointPerturbMeasure hv
  rw [variance_eq_sub (memLp_two_id_twoPointPerturbMeasure hv)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_twoPointPerturbMeasure hv,
    (integral_twoPointPerturbMeasure hv (fun x ↦ x ^ 2)).2]
  have hv1 : 1 + v ≠ 0 := by linarith
  field_simp [hv1]
  ring

private lemma exists_stochasticLogistic_equilibrium_of_quadratic {k v r : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hr1 : 1 < r)
    (hquad : (k + 3) * r ^ 2 - (4 * k + 8) * r +
      (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0) :
    ∃ θ > 0, ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      Measure.map Prod.fst μ = gammaScaleMeasure k θ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      0 ≤ᵐ[μ] Prod.snd ∧
      ∫ ω, Prod.snd ω ∂μ = 1 ∧
      Var[Prod.snd; μ] = v ∧
      ∫ ω, Dynamics.logisticMap r ω.1 * ω.2 ∂μ = ∫ ω, ω.1 ∂μ ∧
      Var[fun ω ↦ Dynamics.logisticMap r ω.1 * ω.2; μ] = Var[Prod.fst; μ] ∧
      θ = (r - 1) / (r * (k + 1)) := by
  let θ : ℝ := (r - 1) / (r * (k + 1))
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hr1) (mul_pos hr_pos (by linarith))
  have hprob_gamma : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ_pos
  have hprob_eps : IsProbabilityMeasure (twoPointPerturbMeasure v) :=
    isProbabilityMeasure_twoPointPerturbMeasure hv0
  let μ : Measure (ℝ × ℝ) := (gammaScaleMeasure k θ).prod (twoPointPerturbMeasure v)
  have hmap_fst : Measure.map Prod.fst μ = gammaScaleMeasure k θ := by
    simp [μ, Measure.map_fst_prod]
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd μ :=
    indepFun_prod measurable_id measurable_id
  have hae_eps_nn : 0 ≤ᵐ[μ] Prod.snd :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_nonneg_id_twoPointPerturbMeasure hv0)
  have hmap_snd : Measure.map Prod.snd μ = twoPointPerturbMeasure v := by
    simp [μ, Measure.map_snd_prod]
  have hε_mean : ∫ ω, Prod.snd ω ∂μ = 1 := by
    change ∫ ω : ℝ × ℝ, id (Prod.snd ω) ∂μ = 1
    rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id, hmap_snd]
    simpa only [id_eq] using integral_id_twoPointPerturbMeasure hv0
  have hε_memLp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
    (memLp_two_id_twoPointPerturbMeasure hv0).comp_measurePreserving measurePreserving_snd
  have hε_var : Var[Prod.snd; μ] = v := by
    rw [← variance_id_map measurable_snd.aemeasurable, hmap_snd,
      variance_id_twoPointPerturbMeasure hv0]
  let X₁ : ℝ × ℝ → ℝ := fun ω ↦ Dynamics.logisticMap r ω.1 * ω.2
  have hmean_eq : ∫ ω, X₁ ω ∂μ = ∫ ω, ω.1 ∂μ := by
    rw [stochasticLogistic_integral_eq hk hθ_pos hmap_fst hindep hε_mean Filter.EventuallyEq.rfl,
      integral_of_map_eq_gammaScaleMeasure hk hθ_pos hmap_fst]
    have hk1 : k + 1 ≠ 0 := by linarith
    dsimp only [θ]
    field_simp [hr_pos.ne', hk1]
    ring
  obtain ⟨hX₁_memLp, hsq_eq⟩ :=
    stochasticLogistic_integral_sq_eq_of_memLp hk hθ_pos hmap_fst hindep hε_mean
      Filter.EventuallyEq.rfl hε_memLp
  have hvar_eq : Var[X₁; μ] = Var[Prod.fst; μ] := by
    rw [variance_eq_sub hX₁_memLp, variance_of_map_eq_gammaScaleMeasure hk hθ_pos hmap_fst]
    simp only [Pi.pow_apply]
    rw [hsq_eq, hmean_eq, integral_of_map_eq_gammaScaleMeasure hk hθ_pos hmap_fst, hε_var]
    have hk1 : k + 1 ≠ 0 := by linarith
    have hv1 : v + 1 ≠ 0 := by linarith
    have hpoly :
        r ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) * (v + 1) = 1 := by
      have hid :
          (k + 1) ^ 2 *
              (r ^ 2 * (1 - 2 * (k + 2) * θ + (k + 2) * (k + 3) * θ ^ 2) * (v + 1) - 1) =
            (v + 1) *
              ((k + 3) * r ^ 2 - (4 * k + 8) * r + (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2)) := by
        dsimp only [θ]; field_simp [hr_pos.ne', hk1, hv1]; ring
      rw [hquad, mul_zero] at hid
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hk1))
    linear_combination k * (k + 1) * θ ^ 2 * hpoly
  exact ⟨θ, hθ_pos, μ, inferInstance, hmap_fst, hindep, hae_eps_nn, hε_mean, hε_var, hmean_eq,
    hvar_eq, rfl⟩

/-- **Intended-domain realizability (upper branch)**: for every `k > 0` and
`0 ≤ v ≤ 1 / (k + 2)`, `r = logisticGrowthBranchPlus k v` is realized by a genuine Gamma
equilibrium on `ℝ × ℝ` with nonnegative perturbation `ε = Prod.snd` of variance `v`. -/
theorem exists_stochasticLogistic_equilibrium_plus {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ 1 / (k + 2)) :
    ∃ θ > 0, ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      Measure.map Prod.fst μ = gammaScaleMeasure k θ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      0 ≤ᵐ[μ] Prod.snd ∧
      ∫ ω, Prod.snd ω ∂μ = 1 ∧
      Var[Prod.snd; μ] = v ∧
      ∫ ω, Dynamics.logisticMap (logisticGrowthBranchPlus k v) ω.1 * ω.2 ∂μ = ∫ ω, ω.1 ∂μ ∧
      Var[fun ω ↦ Dynamics.logisticMap (logisticGrowthBranchPlus k v) ω.1 * ω.2; μ] =
        Var[Prod.fst; μ] ∧
      θ = (logisticGrowthBranchPlus k v - 1) / (logisticGrowthBranchPlus k v * (k + 1)) := by
  have hr1 : 1 < logisticGrowthBranchPlus k v := by
    rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · exact lt_trans (by norm_num) (five_thirds_lt_logisticGrowthBranchPlus_zero hk)
    · exact (logisticGrowthBranchMinus_gt_one hk hv_pos).trans_le
        (logisticGrowthBranchMinus_le_branchPlus hk v)
  exact exists_stochasticLogistic_equilibrium_of_quadratic hk hv0 hr1
    (logisticGrowthBranchPlus_quadratic_eq hk hv0 hv_le)

/-- **Intended-domain realizability (lower branch)**: for every `k > 0` and
`0 < v ≤ 1 / (k + 2)`, `r = logisticGrowthBranchMinus k v` is realized by a genuine Gamma
equilibrium on `ℝ × ℝ` with nonnegative perturbation `ε = Prod.snd` of variance `v`. -/
theorem exists_stochasticLogistic_equilibrium_minus {k v : ℝ} (hk : 0 < k) (hv0 : 0 < v)
    (hv_le : v ≤ 1 / (k + 2)) :
    ∃ θ > 0, ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      Measure.map Prod.fst μ = gammaScaleMeasure k θ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      0 ≤ᵐ[μ] Prod.snd ∧
      ∫ ω, Prod.snd ω ∂μ = 1 ∧
      Var[Prod.snd; μ] = v ∧
      ∫ ω, Dynamics.logisticMap (logisticGrowthBranchMinus k v) ω.1 * ω.2 ∂μ = ∫ ω, ω.1 ∂μ ∧
      Var[fun ω ↦ Dynamics.logisticMap (logisticGrowthBranchMinus k v) ω.1 * ω.2; μ] =
        Var[Prod.fst; μ] ∧
      θ = (logisticGrowthBranchMinus k v - 1) / (logisticGrowthBranchMinus k v * (k + 1)) :=
  exists_stochasticLogistic_equilibrium_of_quadratic hk hv0.le
    (logisticGrowthBranchMinus_gt_one hk hv0)
    (logisticGrowthBranchMinus_quadratic_eq hk hv0.le hv_le)

/-- **Full intended-domain realizability**: for every `k > 0`, `0 ≤ v ≤ 1 / (k + 2)`, and every
growth rate `r` in the branch locus `r = logisticGrowthBranchPlus k v` or
`(0 < v ∧ r = logisticGrowthBranchMinus k v)`, there exist `θ > 0` and a probability measure on
`ℝ × ℝ` realizing the stochastic logistic equilibrium with `0 ≤ᵐ[μ] Prod.snd` and
`Var[Prod.snd; μ] = v`. -/
theorem exists_stochasticLogistic_equilibrium {k v r : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v)
    (hv_le : v ≤ 1 / (k + 2))
    (hr : r = logisticGrowthBranchPlus k v ∨
      (0 < v ∧ r = logisticGrowthBranchMinus k v)) :
    ∃ θ > 0, ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      Measure.map Prod.fst μ = gammaScaleMeasure k θ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      0 ≤ᵐ[μ] Prod.snd ∧
      ∫ ω, Prod.snd ω ∂μ = 1 ∧
      Var[Prod.snd; μ] = v ∧
      ∫ ω, Dynamics.logisticMap r ω.1 * ω.2 ∂μ = ∫ ω, ω.1 ∂μ ∧
      Var[fun ω ↦ Dynamics.logisticMap r ω.1 * ω.2; μ] = Var[Prod.fst; μ] ∧
      θ = (r - 1) / (r * (k + 1)) := by
  rcases hr with rfl | ⟨hv_pos, rfl⟩
  · exact exists_stochasticLogistic_equilibrium_plus hk hv0 hv_le
  · exact exists_stochasticLogistic_equilibrium_minus hk hv_pos hv_le

/-- **Characterization of feasible logistic growth rates**: for fixed `k > 0`, a growth rate
`r : ℝ` is realized by a genuine $\mathrm{Gamma}(k, \theta)$ stochastic logistic equilibrium with
nonnegative independent unit-mean perturbation `ε` if and only if
`r ∈ Set.Ioc 1 ((3 * k + 5) / (k + 3))`. -/
theorem stochasticLogistic_feasible_growthRate_iff {k r : ℝ} (hk : 0 < k) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X X₁ ε : Ω → ℝ) (θ : ℝ),
      IsProbabilityMeasure μ ∧
      0 < θ ∧
      Measure.map X μ = gammaScaleMeasure k θ ∧
      IndepFun X ε μ ∧
      0 ≤ᵐ[μ] ε ∧
      ∫ ω, ε ω ∂μ = 1 ∧
      X₁ =ᵐ[μ] (fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) ∧
      ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ ∧
      Var[X₁; μ] = Var[X; μ]) ↔
      r ∈ Set.Ioc 1 ((3 * k + 5) / (k + 3)) := by
  constructor
  · rintro ⟨Ω, _, μ, X, X₁, ε, θ, hprob, hθ, hmap, hindep, -, hε_mean, hstep, hmean, hvar⟩
    obtain ⟨⟨hv0, -⟩, ⟨hr1, -⟩, hbranch, -⟩ :=
      stochasticLogistic_equilibrium_branches hk hθ hmap hindep hε_mean hstep hmean hvar
    refine ⟨hr1, ?_⟩
    rcases hbranch with rfl | ⟨-, rfl⟩
    · exact logisticGrowthBranchPlus_le_zeroVar hk hv0
    · exact (logisticGrowthBranchMinus_le_branchPlus hk Var[ε; μ]).trans
        (logisticGrowthBranchPlus_le_zeroVar hk hv0)
  · rintro ⟨hr1, hr_le⟩
    have hk3 : 0 < k + 3 := by linarith
    have hk1_sq : 0 < (k + 1) ^ 2 := by positivity
    have hlin_nn : 0 ≤ -r * (k + 3) + 3 * k + 5 := by
      have hmul : r * (k + 3) ≤ 3 * k + 5 := (le_div_iff₀ hk3).mp hr_le
      linarith
    let p : ℝ := (r - 1) * (-r * (k + 3) + 3 * k + 5)
    have hp0 : 0 ≤ p := mul_nonneg (sub_pos.mpr hr1).le hlin_nn
    have hsq_id : (k + 1) ^ 2 - (k + 3) * p = ((k + 3) * r - (2 * k + 4)) ^ 2 := by
      dsimp only [p]
      ring
    let q : ℝ := p / (k + 1) ^ 2
    have hq0 : 0 ≤ q := div_nonneg hp0 hk1_sq.le
    have hq_le : q ≤ 1 / (k + 3) := by
      rw [div_le_div_iff₀ hk1_sq hk3]
      nlinarith [sq_nonneg ((k + 3) * r - (2 * k + 4))]
    have hq1 : q < 1 := hq_le.trans_lt ((div_lt_one hk3).mpr (by linarith))
    have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
    let v : ℝ := q / (1 - q)
    have hv0 : 0 ≤ v := div_nonneg hq0 h1mq_pos.le
    have hv_div : v / (v + 1) = q := by
      dsimp only [v]
      field_simp [h1mq_pos.ne']
      ring
    have hquad : (k + 3) * r ^ 2 - (4 * k + 8) * r +
        (3 * k + 5 + v / (v + 1) * (k + 1) ^ 2) = 0 := by
      rw [hv_div]
      have hmul : q * (k + 1) ^ 2 = p := div_mul_cancel₀ p hk1_sq.ne'
      rw [hmul]
      dsimp only [p]
      ring
    obtain ⟨θ, hθ, μ, hprob, hmap, hindep, hε_nn, hε_mean, -, hmean, hvar, -⟩ :=
      exists_stochasticLogistic_equilibrium_of_quadratic hk hv0 hr1 hquad
    exact ⟨ℝ × ℝ, inferInstance, μ, Prod.fst, fun ω ↦ Dynamics.logisticMap r ω.1 * ω.2,
      Prod.snd, θ, hprob, hθ, hmap, hindep, hε_nn, hε_mean, Filter.EventuallyEq.rfl, hmean, hvar⟩

/-- **Strict expansion of feasible logistic growth-rate intervals with `k`**: for `0 < k₁ < k₂`,
the feasible growth-rate interval `Set.Ioc 1 ((3 * k + 5) / (k + 3))` strictly expands. -/
theorem stochasticLogistic_feasible_growthRate_ssubset {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₁₂ : k₁ < k₂) :
    Set.Ioc 1 ((3 * k₁ + 5) / (k₁ + 3)) ⊂ Set.Ioc 1 ((3 * k₂ + 5) / (k₂ + 3)) := by
  have hk₂ : 0 < k₂ := hk₁.trans hk₁₂
  have hb_lt : (3 * k₁ + 5) / (k₁ + 3) < (3 * k₂ + 5) / (k₂ + 3) := by
    simpa only [logisticGrowthBranchPlus_zero_var] using
      strictMonoOn_logisticGrowthBranchPlus_zero hk₁ hk₂ hk₁₂
  have hb₂_gt_one : 1 < (3 * k₂ + 5) / (k₂ + 3) := by
    have h53 := five_thirds_lt_logisticGrowthBranchPlus_zero hk₂
    rw [logisticGrowthBranchPlus_zero_var] at h53
    linarith
  exact ⟨Set.Ioc_subset_Ioc_right hb_lt.le,
    fun hsub ↦ hb_lt.not_ge (hsub ⟨hb₂_gt_one, le_rfl⟩).2⟩

end Realizability

/-! ### Section 5: Section 3.1.1 Parameter-Infeasibility Discrepancy Witness -/

section DiscrepancyWitness

/-- **Parameter-infeasibility witness for the `Var(ε_t) = 10, k = 100` prose example**: on any
probability space `(Ω, μ)`, there do not exist `θ > 0`, `r : ℝ`, and random variables `X, X₁, ε`
satisfying the stochastic logistic Gamma-equilibrium conditions at `k = 100` and `Var[ε; μ] = 10`.
-/
theorem not_exists_stochasticLogistic_equilibrium_at_k_100_var_10
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ ∃ (X X₁ ε : Ω → ℝ) (θ r : ℝ),
        0 < θ ∧
        Measure.map X μ = gammaScaleMeasure 100 θ ∧
        IndepFun X ε μ ∧
        ∫ ω, ε ω ∂μ = 1 ∧
        Var[ε; μ] = 10 ∧
        X₁ =ᵐ[μ] (fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) ∧
        ∫ ω, X₁ ω ∂μ = ∫ ω, X ω ∂μ ∧
        Var[X₁; μ] = Var[X; μ] := by
  rintro ⟨X, X₁, ε, θ, r, hθ, hX, hindep, hε_mean, hε_var, hstep, hmean, hvar⟩
  obtain ⟨⟨-, hv_le, -⟩, -⟩ :=
    stochasticLogistic_equilibrium_branches (k := 100) (by norm_num) hθ hX hindep hε_mean hstep
      hmean hvar
  rw [hε_var] at hv_le
  norm_num at hv_le

end DiscrepancyWitness

end Papers.arxiv_2506_10724
