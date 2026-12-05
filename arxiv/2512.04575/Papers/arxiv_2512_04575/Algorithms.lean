/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_04575.LineSearch

/-!
# Prediction-Correction Algorithms (`pseudo-convex-IPC-C`, `pseudo-convex-IPC-A`, `convex-IPC`)

Formalization of Algorithms 1, 2, and 3 from `cas-sc-sample.tex`
(Ting Li, Deren Han, Tanxing Wang, Xingju Cai, `arXiv:2512.04575v1`), building
on the shared adaptive line search in `Papers.arxiv_2512_04575.LineSearch`:

1. **Algorithm 1 (`pseudo-convex-IPC-C`)**: parameter bundle `Alg1Params`, positivity of
   `alg1Kappa1` and `1 / 2 < beta`, constant-stepsize iteration `alg1Iter`, and stopping predicate
   `alg1StoppedAt`.
2. **Algorithm 2 (`pseudo-convex-IPC-A`)**: parameter bundle `Alg2Params`, positivity of
   `alg2Kappa2`, state transition `alg2Step`, iteration `alg2Iter`, bounds on adaptive stepsizes
   `alg2Gamma0` and `alg2H`, and stopping predicate `alg2StoppedAt`.
3. **Algorithm 3 (`convex-IPC`)**: parameter bundle `Alg3Params`, correction direction `alg3Dir`,
   adaptive correction stepsize `alg3Alpha`, nonvanishing direction and numerator lower bounds
   (`alg3Dir_ne_zero`, `alg3AlphaNum_ge`), state transition `alg3Step`, iteration `alg3Iter`, and
   stopping predicate `alg3StoppedAt`.

## Main declarations

- `Papers.arxiv_2512_04575.Alg1Params`, `Papers.arxiv_2512_04575.alg1Kappa1`,
  `Papers.arxiv_2512_04575.Alg1Params.beta_gt_half`,
  `Papers.arxiv_2512_04575.Alg1Params.kappa1_pos`, `Papers.arxiv_2512_04575.alg1Pred`,
  `Papers.arxiv_2512_04575.alg1Next`, `Papers.arxiv_2512_04575.alg1Iter`,
  `Papers.arxiv_2512_04575.alg1StoppedAt`: Algorithm 1 parameters, recurrence, and stopping.
- `Papers.arxiv_2512_04575.Alg2Params`, `Papers.arxiv_2512_04575.alg2Kappa2`,
  `Papers.arxiv_2512_04575.Alg2Params.kappa2_pos`, `Papers.arxiv_2512_04575.Alg2State`,
  `Papers.arxiv_2512_04575.alg2Step`, `Papers.arxiv_2512_04575.alg2Iter`,
  `Papers.arxiv_2512_04575.alg2H`, `Papers.arxiv_2512_04575.alg2StoppedAt`:
  Algorithm 2 parameters, recurrence, and invariant estimates.
- `Papers.arxiv_2512_04575.Alg3Params`, `Papers.arxiv_2512_04575.alg3Dir`,
  `Papers.arxiv_2512_04575.alg3AlphaNum`, `Papers.arxiv_2512_04575.alg3Alpha`,
  `Papers.arxiv_2512_04575.alg3Kappa3`, `Papers.arxiv_2512_04575.alg3Dir_ne_zero`,
  `Papers.arxiv_2512_04575.Alg3State`, `Papers.arxiv_2512_04575.alg3Step`,
  `Papers.arxiv_2512_04575.alg3Iter`, `Papers.arxiv_2512_04575.alg3StoppedAt`:
  Algorithm 3 parameters, adaptive correction stepsize, recurrence, and invariant estimates.

## Source correspondence

Read against `cas-sc-sample.tex`:

- Algorithm 1 (`\label{eqn3-2-1}`, `\label{remark1}`): `Alg1Params`, `alg1Kappa1`, `alg1Pred`,
  `alg1Next`, `alg1Iter`, `alg1StoppedAt`.
- Algorithm 2 (`\label{eqn3-2}`): `Alg2Params`, `alg2Kappa2`, `Alg2State`, `alg2Step`, `alg2Iter`,
  `alg2X`, `alg2Gamma0`, `alg2H`, `alg2Z`, `alg2Ratio`, `alg2StoppedAt`.
- Algorithm 3 (`\label{eqn3-16}`, `\label{eqn3-17}`): `Alg3Params`, `alg3Dir`, `alg3AlphaNum`,
  `alg3Alpha`, `alg3Kappa3`, `Alg3State`, `alg3Step`, `alg3Iter`, `alg3X`, `alg3Gamma0`, `alg3H`,
  `alg3Z`, `alg3D`, `alg3AlphaAt`, `alg3Ratio`, `alg3StoppedAt`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04575

/-! ### Shared helper lemmas for quadratic ranges and stopping times -/

private lemma half_lt_inv_sqrt_bound {u β : ℝ} (hu_pos : 0 < u) (hu_lt : u < 1)
    (hβ_gt : (1 - Real.sqrt (1 - u ^ 2)) / u ^ 2 < β) : 1 / 2 < β := by
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 - u ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith [sq_pos_of_pos hu_pos]
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
  have hprod : (1 - Real.sqrt (1 - u ^ 2)) * (1 + Real.sqrt (1 - u ^ 2)) = u ^ 2 := by
    have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    linarith [show (1 - Real.sqrt (1 - u ^ 2)) * (1 + Real.sqrt (1 - u ^ 2)) =
        1 - Real.sqrt (1 - u ^ 2) ^ 2 by ring]
  have hdiv : (1 - Real.sqrt (1 - u ^ 2)) / u ^ 2 = 1 / (1 + Real.sqrt (1 - u ^ 2)) := by
    rw [div_eq_div_iff (sq_pos_of_pos hu_pos).ne' (by linarith), one_mul, hprod]
  have hhalf : (1 / 2 : ℝ) < (1 - Real.sqrt (1 - u ^ 2)) / u ^ 2 := by
    rw [hdiv, one_div, one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  exact hhalf.trans hβ_gt

private lemma quadratic_coeff_pos_of_range {u β : ℝ} (hu_pos : 0 < u) (hu_lt : u < 1)
    (hβ_gt : (1 - Real.sqrt (1 - u ^ 2)) / u ^ 2 < β) (hβ_le : β ≤ 1) :
    0 < 2 * β - 1 - β ^ 2 * u ^ 2 := by
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu_sq_lt : u ^ 2 < 1 := by nlinarith
  have h1u : 0 < 1 - u ^ 2 := by linarith
  have hβu_pos : 0 < 1 - β * u ^ 2 := by nlinarith
  have hmul : 1 - Real.sqrt (1 - u ^ 2) < β * u ^ 2 := by
    calc 1 - Real.sqrt (1 - u ^ 2) = (1 - Real.sqrt (1 - u ^ 2)) / u ^ 2 * u ^ 2 := by field_simp
      _ < β * u ^ 2 := mul_lt_mul_of_pos_right hβ_gt hu_sq_pos
  have hsq : (1 - β * u ^ 2) ^ 2 < Real.sqrt (1 - u ^ 2) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (1 - u ^ 2)]
  rw [Real.sq_sqrt h1u.le] at hsq
  have hscaled : 0 < u ^ 2 * (2 * β - 1 - β ^ 2 * u ^ 2) := by nlinarith
  exact (mul_pos_iff_of_pos_left hu_sq_pos).mp hscaled

private lemma exists_first_lt_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {seq : ℕ → E} {ε : ℝ}
    (htend : Tendsto (fun k ↦ ‖g (seq k)‖) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ k : ℕ, ‖g (seq k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (seq j)‖ := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  have hex : ∃ k : ℕ, ‖g (seq k)‖ < ε := ⟨N, hN N le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex hj hlt

private lemma first_lt_unique {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {seq : ℕ → E} {ε : ℝ} {k₁ k₂ : ℕ}
    (h1 : ‖g (seq k₁)‖ < ε ∧ ∀ j < k₁, ε ≤ ‖g (seq j)‖)
    (h2 : ‖g (seq k₂)‖ < ε ∧ ∀ j < k₂, ε ≤ ‖g (seq j)‖) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h1.1 (not_lt.mpr (h2.2 k₁ hlt))
  · rfl
  · exact absurd h2.1 (not_lt.mpr (h1.2 k₂ hgt))

/-! ### Algorithm 1 (`pseudo-convex-IPC-C`) -/

section Algorithm1

/-- Parameter bundle for Algorithm 1 (constant-stepsize prediction-correction method for
pseudo-convex optimization), specifying stepsize `h`, gradient Lipschitz constant `L`, and
adjustment coefficient `beta`. -/
@[ext]
structure Alg1Params where
  /-- Constant prediction-correction stepsize `h`. -/
  h : ℝ
  /-- Gradient Lipschitz constant `L`. -/
  L : ℝ
  /-- Adjustment coefficient `beta`. -/
  beta : ℝ
  /-- Positivity of the constant stepsize `h`. -/
  h_pos : 0 < h
  /-- Positivity of the Lipschitz constant `L`. -/
  L_pos : 0 < L
  /-- Upper stepsize bound `h < 1 / L`. -/
  h_lt : h < 1 / L
  /-- Lower bound on the adjustment coefficient `beta`. -/
  beta_gt : (1 - Real.sqrt (1 - h ^ 2 * L ^ 2)) / (h ^ 2 * L ^ 2) < beta
  /-- Upper bound `beta ≤ 1` on the adjustment coefficient. -/
  beta_le : beta ≤ 1

/-- Descent contraction coefficient `kappa_1 = 2 * beta - 1 - beta ^ 2 * h ^ 2 * L ^ 2` for
Algorithm 1. -/
def alg1Kappa1 (p : Alg1Params) : ℝ :=
  2 * p.beta - 1 - p.beta ^ 2 * p.h ^ 2 * p.L ^ 2

/-- Definitional equality for `alg1Kappa1`. -/
lemma alg1Kappa1_def (p : Alg1Params) :
    alg1Kappa1 p = 2 * p.beta - 1 - p.beta ^ 2 * p.h ^ 2 * p.L ^ 2 := rfl

namespace Alg1Params

/-- The product `h * L` is strictly positive. -/
theorem h_mul_L_pos (p : Alg1Params) : 0 < p.h * p.L := mul_pos p.h_pos p.L_pos

/-- The product `h * L` is strictly less than `1`. -/
theorem h_mul_L_lt_one (p : Alg1Params) : p.h * p.L < 1 := (lt_div_iff₀ p.L_pos).mp p.h_lt

/-- The adjustment coefficient `beta` in Algorithm 1 satisfies `1 / 2 < beta`. -/
theorem beta_gt_half (p : Alg1Params) : 1 / 2 < p.beta := by
  have hlt := p.beta_gt
  rw [show p.h ^ 2 * p.L ^ 2 = (p.h * p.L) ^ 2 by ring] at hlt
  exact half_lt_inv_sqrt_bound p.h_mul_L_pos p.h_mul_L_lt_one hlt

/-- The adjustment coefficient `beta` in Algorithm 1 is positive. -/
theorem beta_pos (p : Alg1Params) : 0 < p.beta := lt_trans (by norm_num) p.beta_gt_half

/-- The Algorithm 1 contraction coefficient `alg1Kappa1 p` is strictly positive. -/
theorem kappa1_pos (p : Alg1Params) : 0 < alg1Kappa1 p := by
  have hlt := p.beta_gt
  rw [show p.h ^ 2 * p.L ^ 2 = (p.h * p.L) ^ 2 by ring] at hlt
  simpa [alg1Kappa1, mul_pow, mul_assoc] using
    quadratic_coeff_pos_of_range p.h_mul_L_pos p.h_mul_L_lt_one hlt p.beta_le

end Alg1Params

/-- Explicit rational witness inhabiting `Alg1Params` (`h = 3 / 5`, `L = 1`, `beta = 3 / 4`). -/
noncomputable def alg1Params_witness : Alg1Params where
  h := 3 / 5
  L := 1
  beta := 3 / 4
  h_pos := by norm_num
  L_pos := by norm_num
  h_lt := by norm_num
  beta_gt := by
    rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 * 1 ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  beta_le := by norm_num

/-- Nonemptiness of `Alg1Params`, witnessed by `alg1Params_witness`. -/
instance instNonemptyAlg1Params : Nonempty Alg1Params := ⟨alg1Params_witness⟩

section Alg1Iterates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Prediction step `z^k = x^k - h • g x^k` of Algorithm 1. -/
def alg1Pred (g : E → E) (p : Alg1Params) (x : E) : E :=
  x - p.h • g x

/-- Definitional equality for `alg1Pred`. -/
lemma alg1Pred_def (g : E → E) (p : Alg1Params) (x : E) :
    alg1Pred g p x = x - p.h • g x := rfl

/-- Displacement `alg1Pred g p x - x = -(p.h • g x)`. -/
@[simp]
lemma alg1Pred_sub (g : E → E) (p : Alg1Params) (x : E) :
    alg1Pred g p x - x = -(p.h • g x) := by
  simp [alg1Pred]

/-- Displacement `x - alg1Pred g p x = p.h • g x`. -/
@[simp]
lemma sub_alg1Pred (g : E → E) (p : Alg1Params) (x : E) :
    x - alg1Pred g p x = p.h • g x := by
  simp [alg1Pred]

/-- Single correction update of Algorithm 1 from `x` with prediction `z = alg1Pred g p x`. -/
def alg1Next (g : E → E) (p : Alg1Params) (x : E) : E :=
  let z := alg1Pred g p x
  x - p.h • (g x - p.beta • (g x - g z))

/-- Definitional equality for `alg1Next`. -/
lemma alg1Next_def (g : E → E) (p : Alg1Params) (x : E) :
    alg1Next g p x = x - p.h • (g x - p.beta • (g x - g (alg1Pred g p x))) := rfl

/-- Unbounded iterate sequence `{x^k}` generated by Algorithm 1 from initial point `x0`. -/
def alg1Iter (g : E → E) (p : Alg1Params) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => alg1Next g p (alg1Iter g p x0 k)

/-- Initial iterate of Algorithm 1 equals `x0`. -/
@[simp]
lemma alg1Iter_zero (g : E → E) (p : Alg1Params) (x0 : E) :
    alg1Iter g p x0 0 = x0 := rfl

/-- Step recurrence for the Algorithm 1 iterate sequence. -/
@[simp]
lemma alg1Iter_succ (g : E → E) (p : Alg1Params) (x0 : E) (k : ℕ) :
    alg1Iter g p x0 (k + 1) = alg1Next g p (alg1Iter g p x0 k) := rfl

/-- Stopping-time predicate for Algorithm 1: index `k` is the first iterate where
`‖g (alg1Iter g p x0 k)‖ < ε`. -/
def alg1StoppedAt (g : E → E) (p : Alg1Params) (x0 : E) (ε : ℝ) (k : ℕ) : Prop :=
  ‖g (alg1Iter g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg1Iter g p x0 j)‖

/-- Characterization of `alg1StoppedAt`. -/
@[simp, grind =]
lemma alg1StoppedAt_iff {g : E → E} {p : Alg1Params} {x0 : E} {ε : ℝ} {k : ℕ} :
    alg1StoppedAt g p x0 ε k ↔
      ‖g (alg1Iter g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg1Iter g p x0 j)‖ :=
  Iff.rfl

/-- The stopping index `alg1StoppedAt` is unique when it exists. -/
theorem alg1StoppedAt_unique {g : E → E} {p : Alg1Params} {x0 : E} {ε : ℝ} {k₁ k₂ : ℕ}
    (h1 : alg1StoppedAt g p x0 ε k₁) (h2 : alg1StoppedAt g p x0 ε k₂) : k₁ = k₂ :=
  first_lt_unique h1 h2

/-- If `‖g (alg1Iter g p x0 k)‖ → 0` and `0 < ε`, Algorithm 1 terminates in finitely many steps. -/
theorem exists_alg1StoppedAt_of_tendsto {g : E → E} {p : Alg1Params} {x0 : E} {ε : ℝ}
    (htend : Tendsto (fun k ↦ ‖g (alg1Iter g p x0 k)‖) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ k : ℕ, alg1StoppedAt g p x0 ε k :=
  exists_first_lt_of_tendsto htend hε

end Alg1Iterates

end Algorithm1

/-! ### Algorithm 2 (`pseudo-convex-IPC-A`) -/

section Algorithm2

/-- Parameter bundle for Algorithm 2 (adaptive-stepsize prediction-correction method for
pseudo-convex optimization). Note that positivity of the lower stepsize bound `0 < underlineH`
is made explicit here, matching the positive stepsize lower bound convention throughout the
convergence rate analysis. -/
@[ext]
structure Alg2Params where
  /-- Line-search growth threshold `mu`. -/
  mu : ℝ
  /-- Line-search acceptance threshold `nu`. -/
  nu : ℝ
  /-- Lower bound `underlineH` for adaptive trial stepsizes. -/
  underlineH : ℝ
  /-- Initial trial stepsize `gamma00`. -/
  gamma00 : ℝ
  /-- Upper bound `overlineH` for adaptive trial stepsizes. -/
  overlineH : ℝ
  /-- Backtracking contraction factor `theta`. -/
  theta : ℝ
  /-- Trial stepsize growth factor `tau`. -/
  tau : ℝ
  /-- Adjustment coefficient `beta`. -/
  beta : ℝ
  /-- Positivity of the line-search growth threshold `mu`. -/
  mu_pos : 0 < mu
  /-- Ordering `mu < nu` between line-search thresholds. -/
  mu_lt_nu : mu < nu
  /-- Upper bound `nu < 1` on the acceptance threshold. -/
  nu_lt_one : nu < 1
  /-- Positivity of the lower stepsize bound `underlineH`. -/
  underlineH_pos : 0 < underlineH
  /-- Strict upper bound `underlineH < 1`. -/
  underlineH_lt_one : underlineH < 1
  /-- Initial trial stepsize lower bound `1 ≤ gamma00`. -/
  one_le_gamma00 : 1 ≤ gamma00
  /-- Initial trial stepsize upper bound `gamma00 ≤ overlineH`. -/
  gamma00_le_overlineH : gamma00 ≤ overlineH
  /-- Positivity of the backtracking contraction factor `theta`. -/
  theta_pos : 0 < theta
  /-- Upper bound `theta < 1` on the backtracking contraction factor. -/
  theta_lt_one : theta < 1
  /-- Strict lower bound `1 < tau` on the adaptive growth factor. -/
  one_lt_tau : 1 < tau
  /-- Lower bound on the adjustment coefficient `beta`. -/
  beta_gt : (1 - Real.sqrt (1 - nu ^ 2)) / nu ^ 2 < beta
  /-- Upper bound `beta ≤ 1` on the adjustment coefficient. -/
  beta_le : beta ≤ 1

/-- Descent contraction coefficient `kappa_2 = 2 * beta - 1 - beta ^ 2 * nu ^ 2` for
Algorithm 2. -/
def alg2Kappa2 (p : Alg2Params) : ℝ :=
  2 * p.beta - 1 - p.beta ^ 2 * p.nu ^ 2

/-- Definitional equality for `alg2Kappa2`. -/
lemma alg2Kappa2_def (p : Alg2Params) :
    alg2Kappa2 p = 2 * p.beta - 1 - p.beta ^ 2 * p.nu ^ 2 := rfl

namespace Alg2Params

/-- The line-search threshold `nu` is strictly positive. -/
theorem nu_pos (p : Alg2Params) : 0 < p.nu := p.mu_pos.trans p.mu_lt_nu

/-- Strict ordering `underlineH < overlineH`. -/
theorem underlineH_lt_overlineH (p : Alg2Params) : p.underlineH < p.overlineH :=
  p.underlineH_lt_one.trans_le (p.one_le_gamma00.trans p.gamma00_le_overlineH)

/-- Ordering `underlineH ≤ overlineH`. -/
theorem underlineH_le_overlineH (p : Alg2Params) : p.underlineH ≤ p.overlineH :=
  p.underlineH_lt_overlineH.le

/-- The upper stepsize bound satisfies `1 ≤ overlineH`. -/
theorem one_le_overlineH (p : Alg2Params) : 1 ≤ p.overlineH :=
  p.one_le_gamma00.trans p.gamma00_le_overlineH

/-- The initial trial stepsize `gamma00` is positive. -/
theorem gamma00_pos (p : Alg2Params) : 0 < p.gamma00 :=
  lt_of_lt_of_le zero_lt_one p.one_le_gamma00

/-- The upper stepsize bound `overlineH` is positive. -/
theorem overlineH_pos (p : Alg2Params) : 0 < p.overlineH :=
  lt_of_lt_of_le zero_lt_one p.one_le_overlineH

/-- The adaptive growth factor `tau` is positive. -/
theorem tau_pos (p : Alg2Params) : 0 < p.tau := lt_trans zero_lt_one p.one_lt_tau

/-- The adjustment coefficient `beta` in Algorithm 2 satisfies `1 / 2 < beta`. -/
theorem beta_gt_half (p : Alg2Params) : 1 / 2 < p.beta :=
  half_lt_inv_sqrt_bound p.nu_pos p.nu_lt_one p.beta_gt

/-- The adjustment coefficient `beta` in Algorithm 2 is positive. -/
theorem beta_pos (p : Alg2Params) : 0 < p.beta := lt_trans (by norm_num) p.beta_gt_half

/-- The Algorithm 2 contraction coefficient `alg2Kappa2 p` is strictly positive. -/
theorem kappa2_pos (p : Alg2Params) : 0 < alg2Kappa2 p :=
  quadratic_coeff_pos_of_range p.nu_pos p.nu_lt_one p.beta_gt p.beta_le

end Alg2Params

/-- Explicit rational witness inhabiting `Alg2Params`, matching the Experiment 1 parameters
(`mu = 0.3`, `nu = 0.5`, `underlineH = 10^-6`, `gamma00 = 1`, `overlineH = 3`, `theta = 0.67`,
`tau = 1.5`, `beta = 0.54`). -/
noncomputable def alg2Params_exp1 : Alg2Params where
  mu := 3 / 10
  nu := 1 / 2
  underlineH := 1 / 10 ^ 6
  gamma00 := 1
  overlineH := 3
  theta := 67 / 100
  tau := 3 / 2
  beta := 27 / 50
  mu_pos := by norm_num
  mu_lt_nu := by norm_num
  nu_lt_one := by norm_num
  underlineH_pos := by norm_num
  underlineH_lt_one := by norm_num
  one_le_gamma00 := by norm_num
  gamma00_le_overlineH := by norm_num
  theta_pos := by norm_num
  theta_lt_one := by norm_num
  one_lt_tau := by norm_num
  beta_gt := by
    have hsqrt : (173 / 200 : ℝ) < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmul : (1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ) ^ 2 =
        4 * (1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) := by ring
    linarith
  beta_le := by norm_num

/-- Nonemptiness of `Alg2Params`, witnessed by `alg2Params_exp1`. -/
instance instNonemptyAlg2Params : Nonempty Alg2Params := ⟨alg2Params_exp1⟩

/-- Iteration state `(x^k, gamma_0^k)` for Algorithm 2. -/
@[ext]
structure Alg2State (E : Type*) where
  /-- Current iterate `x^k`. -/
  x : E
  /-- Current initial line-search stepsize `gamma_0^k`. -/
  gamma0 : ℝ

section Alg2Iterates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single step update of Algorithm 2 on state `s = ⟨x^k, gamma_0^k⟩`. -/
noncomputable def alg2Step (g : E → E) (p : Alg2Params) (s : Alg2State E) : Alg2State E :=
  let h := lineSearchStep g p.theta p.nu s.x s.gamma0
  let z := lineSearchZ g s.x h
  let xNext := s.x - h • (g s.x - p.beta • (g s.x - g z))
  let rawGamma0 := if lineSearchRatio g s.x h ≤ p.mu then p.tau * h else h
  ⟨xNext, max p.underlineH (min p.overlineH rawGamma0)⟩

/-- Definitional formula for `alg2Step`. -/
lemma alg2Step_def (g : E → E) (p : Alg2Params) (s : Alg2State E) :
    alg2Step g p s =
      let h := lineSearchStep g p.theta p.nu s.x s.gamma0
      let xNext := s.x - h • (g s.x - p.beta • (g s.x - g (lineSearchZ g s.x h)))
      let rawGamma0 := if lineSearchRatio g s.x h ≤ p.mu then p.tau * h else h
      ⟨xNext, max p.underlineH (min p.overlineH rawGamma0)⟩ := rfl

/-- Unbounded state sequence `{⟨x^k, gamma_0^k⟩}` generated by Algorithm 2 from `x0`. -/
noncomputable def alg2Iter (g : E → E) (p : Alg2Params) (x0 : E) : ℕ → Alg2State E
  | 0 => ⟨x0, p.gamma00⟩
  | k + 1 => alg2Step g p (alg2Iter g p x0 k)

/-- Initial state `alg2Iter g p x0 0` of Algorithm 2. -/
@[simp]
lemma alg2Iter_zero (g : E → E) (p : Alg2Params) (x0 : E) :
    alg2Iter g p x0 0 = ⟨x0, p.gamma00⟩ := rfl

/-- Step recurrence for `alg2Iter` in Algorithm 2. -/
@[simp]
lemma alg2Iter_succ (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2Iter g p x0 (k + 1) = alg2Step g p (alg2Iter g p x0 k) := rfl

/-- Iterate point `x^k` of Algorithm 2. -/
noncomputable def alg2X (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : E :=
  (alg2Iter g p x0 k).x

/-- Initial line-search stepsize `gamma_0^k` at outer iteration `k` of Algorithm 2. -/
noncomputable def alg2Gamma0 (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : ℝ :=
  (alg2Iter g p x0 k).gamma0

/-- Accepted stepsize `h_k` at iteration `k` of Algorithm 2. -/
noncomputable def alg2H (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : ℝ :=
  lineSearchStep g p.theta p.nu (alg2X g p x0 k) (alg2Gamma0 g p x0 k)

/-- Prediction point `z^k = x^k - h_k • g x^k` at iteration `k` of Algorithm 2. -/
noncomputable def alg2Z (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : E :=
  lineSearchZ g (alg2X g p x0 k) (alg2H g p x0 k)

/-- Line-search ratio `r_k(h_k)` at iteration `k` of Algorithm 2. -/
noncomputable def alg2Ratio (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : ℝ :=
  lineSearchRatio g (alg2X g p x0 k) (alg2H g p x0 k)

/-- Initial iterate `x^0` of Algorithm 2 equals `x0`. -/
@[simp]
lemma alg2X_zero (g : E → E) (p : Alg2Params) (x0 : E) : alg2X g p x0 0 = x0 := rfl

/-- Step recurrence for `alg2X` in terms of `alg2H` and `alg2Z`. -/
@[simp]
lemma alg2X_succ (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2X g p x0 (k + 1) =
      alg2X g p x0 k -
        alg2H g p x0 k • (g (alg2X g p x0 k) -
          p.beta • (g (alg2X g p x0 k) - g (alg2Z g p x0 k))) := rfl

/-- Initial trial stepsize `gamma_0^0` of Algorithm 2 equals `p.gamma00`. -/
@[simp]
lemma alg2Gamma0_zero (g : E → E) (p : Alg2Params) (x0 : E) :
    alg2Gamma0 g p x0 0 = p.gamma00 := rfl

/-- Step recurrence for `alg2Gamma0` in Algorithm 2. -/
@[simp]
lemma alg2Gamma0_succ (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2Gamma0 g p x0 (k + 1) =
      max p.underlineH
        (min p.overlineH
          (if alg2Ratio g p x0 k ≤ p.mu then p.tau * alg2H g p x0 k else alg2H g p x0 k)) :=
  rfl

/-- Definitional equality for `alg2H`. -/
lemma alg2H_def (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2H g p x0 k = lineSearchStep g p.theta p.nu (alg2X g p x0 k) (alg2Gamma0 g p x0 k) := rfl

/-- Expansion of `alg2Z` in terms of `alg2X` and `alg2H`. -/
@[simp]
lemma alg2Z_eq (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2Z g p x0 k = alg2X g p x0 k - alg2H g p x0 k • g (alg2X g p x0 k) := rfl

/-- Displacement `x^k - z^k = h_k • g x^k` in Algorithm 2. -/
lemma alg2X_sub_alg2Z (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2X g p x0 k - alg2Z g p x0 k = alg2H g p x0 k • g (alg2X g p x0 k) := by
  simp only [alg2Z_eq, sub_sub_cancel]

/-- Definitional equality for `alg2Ratio`. -/
lemma alg2Ratio_eq (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2Ratio g p x0 k = lineSearchRatio g (alg2X g p x0 k) (alg2H g p x0 k) := rfl

/-- Every outer initial stepsize `alg2Gamma0` stays in `[underlineH, overlineH]`. -/
theorem alg2Gamma0_mem_Icc (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    p.underlineH ≤ alg2Gamma0 g p x0 k ∧ alg2Gamma0 g p x0 k ≤ p.overlineH := by
  cases k with
  | zero => exact ⟨p.underlineH_lt_one.le.trans p.one_le_gamma00, p.gamma00_le_overlineH⟩
  | succ k =>
    rw [alg2Gamma0_succ]
    exact ⟨le_max_left _ _, max_le p.underlineH_le_overlineH (min_le_left _ _)⟩

/-- Positivity of `alg2Gamma0` at every iteration `k`. -/
theorem alg2Gamma0_pos (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    0 < alg2Gamma0 g p x0 k :=
  lt_of_lt_of_le p.underlineH_pos (alg2Gamma0_mem_Icc g p x0 k).1

/-- Positivity of the accepted stepsize `alg2H` at every iteration `k`. -/
theorem alg2H_pos (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) : 0 < alg2H g p x0 k :=
  lineSearchStep_pos g p.theta_pos p.nu_pos (alg2X g p x0 k) (alg2Gamma0_pos g p x0 k)

/-- Upper bound `alg2H ... k ≤ alg2Gamma0 ... k`. -/
theorem alg2H_le_gamma0 (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2H g p x0 k ≤ alg2Gamma0 g p x0 k :=
  lineSearchStep_le_init g p.theta_pos.le p.theta_lt_one.le (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k).le

/-- Uniform upper bound `alg2H ... k ≤ p.overlineH`. -/
theorem alg2H_le_overlineH (g : E → E) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2H g p x0 k ≤ p.overlineH :=
  (alg2H_le_gamma0 g p x0 k).trans (alg2Gamma0_mem_Icc g p x0 k).2

/-- Sharp unconditional lower bound on `alg2H` for every `L`-Lipschitz gradient field (`0 < L`). -/
theorem alg2H_ge_min {g : E → E} {L : ℝ} (hL_pos : 0 < L)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg2Params) (x0 : E) (k : ℕ) :
    min p.underlineH (min (p.nu * p.theta / L) (p.nu * p.theta / (p.overlineH * L ^ 2))) ≤
      alg2H g p x0 k :=
  lineSearchStep_ge_min hL_pos hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_mem_Icc g p x0 k).1 (alg2Gamma0_pos g p x0 k) (alg2Gamma0_mem_Icc g p x0 k).2

/-- Simplified lower bound `min underlineH (nu * theta / (overlineH * L ^ 2)) ≤ alg2H` when
`1 ≤ overlineH * L`. -/
theorem alg2H_ge_min_of_one_le {g : E → E} {L : ℝ} (hL_pos : 0 < L)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg2Params) (x0 : E) (k : ℕ)
    (h1oL : 1 ≤ p.overlineH * L) :
    min p.underlineH (p.nu * p.theta / (p.overlineH * L ^ 2)) ≤ alg2H g p x0 k :=
  lineSearchStep_ge_min_of_one_le hL_pos hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_mem_Icc g p x0 k).1 (alg2Gamma0_pos g p x0 k) (alg2Gamma0_mem_Icc g p x0 k).2 h1oL

/-- Under `L`-Lipschitz continuity of `g`, `alg2Ratio g p x0 k ≤ p.nu` for all `k`. -/
theorem alg2Ratio_le {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg2Params) (x0 : E) (k : ℕ) : alg2Ratio g p x0 k ≤ p.nu :=
  lineSearchStep_ratio_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k)

/-- Product bound `h_k * ‖g z^k - g x^k‖ ≤ ν * ‖z^k - x^k‖` in Algorithm 2. -/
theorem alg2H_mul_norm_grad_sub_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg2Params) (x0 : E) (k : ℕ) :
    alg2H g p x0 k * ‖g (alg2Z g p x0 k) - g (alg2X g p x0 k)‖ ≤
      p.nu * ‖alg2Z g p x0 k - alg2X g p x0 k‖ :=
  lineSearchStep_norm_grad_sub_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k)

/-- Gradient difference bound `‖g z^k - g x^k‖ ≤ ν * ‖g x^k‖` in Algorithm 2. -/
theorem alg2Norm_grad_diff_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg2Params) (x0 : E) (k : ℕ) :
    ‖g (alg2Z g p x0 k) - g (alg2X g p x0 k)‖ ≤ p.nu * ‖g (alg2X g p x0 k)‖ :=
  lineSearchStep_norm_grad_diff_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k)

/-- Stopping characterization for the line search at iteration `k` of Algorithm 2. -/
theorem alg2H_eq_init_or_succ {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg2Params) (x0 : E) (k : ℕ) :
    (alg2H g p x0 k = alg2Gamma0 g p x0 k ∧
        lineSearchRatio g (alg2X g p x0 k) (alg2Gamma0 g p x0 k) ≤ p.nu) ∨
      ∃ l : ℕ,
        alg2H g p x0 k =
          lineSearchGamma g p.theta (alg2X g p x0 k) (alg2Gamma0 g p x0 k) (l + 1) ∧
        p.nu < lineSearchRatio g (alg2X g p x0 k)
          (lineSearchGamma g p.theta (alg2X g p x0 k) (alg2Gamma0 g p x0 k) l) ∧
        alg2Ratio g p x0 k ≤ p.nu :=
  lineSearchStep_eq_init_or_succ hg p.theta_pos p.theta_lt_one p.nu_pos (alg2X g p x0 k)
    (alg2Gamma0_pos g p x0 k)

/-- Stopping-time predicate for Algorithm 2: index `k` is the first iterate where
`‖g (alg2X g p x0 k)‖ < ε`. -/
def alg2StoppedAt (g : E → E) (p : Alg2Params) (x0 : E) (ε : ℝ) (k : ℕ) : Prop :=
  ‖g (alg2X g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg2X g p x0 j)‖

/-- Characterization of `alg2StoppedAt`. -/
@[simp, grind =]
lemma alg2StoppedAt_iff {g : E → E} {p : Alg2Params} {x0 : E} {ε : ℝ} {k : ℕ} :
    alg2StoppedAt g p x0 ε k ↔
      ‖g (alg2X g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg2X g p x0 j)‖ :=
  Iff.rfl

/-- The stopping index `alg2StoppedAt` is unique when it exists. -/
theorem alg2StoppedAt_unique {g : E → E} {p : Alg2Params} {x0 : E} {ε : ℝ} {k₁ k₂ : ℕ}
    (h1 : alg2StoppedAt g p x0 ε k₁) (h2 : alg2StoppedAt g p x0 ε k₂) : k₁ = k₂ :=
  first_lt_unique h1 h2

/-- If `‖g (alg2X g p x0 k)‖ → 0` and `0 < ε`, Algorithm 2 terminates in finitely many steps. -/
theorem exists_alg2StoppedAt_of_tendsto {g : E → E} {p : Alg2Params} {x0 : E} {ε : ℝ}
    (htend : Tendsto (fun k ↦ ‖g (alg2X g p x0 k)‖) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ k : ℕ, alg2StoppedAt g p x0 ε k :=
  exists_first_lt_of_tendsto htend hε

end Alg2Iterates

end Algorithm2

/-! ### Algorithm 3 (`convex-IPC`) -/

section Algorithm3

/-- Parameter bundle for Algorithm 3 (adaptive prediction-correction method for convex
optimization with independent correction stepsize scaling `eta * alpha_k`). -/
@[ext]
structure Alg3Params where
  /-- Gradient Lipschitz constant `L`. -/
  L : ℝ
  /-- Line-search growth threshold `mu`. -/
  mu : ℝ
  /-- Line-search acceptance threshold `nu`. -/
  nu : ℝ
  /-- Lower bound `underlineH` for adaptive trial stepsizes. -/
  underlineH : ℝ
  /-- Initial trial stepsize `gamma00`. -/
  gamma00 : ℝ
  /-- Upper bound `overlineH` for adaptive trial stepsizes. -/
  overlineH : ℝ
  /-- Adjustment coefficient `beta`. -/
  beta : ℝ
  /-- Backtracking contraction factor `theta`. -/
  theta : ℝ
  /-- Trial stepsize growth factor `tau`. -/
  tau : ℝ
  /-- Correction stepsize relaxation factor `eta`. -/
  eta : ℝ
  /-- Positivity of the gradient Lipschitz constant `L`. -/
  L_pos : 0 < L
  /-- Positivity of the line-search growth threshold `mu`. -/
  mu_pos : 0 < mu
  /-- Strict ordering `mu < nu` between line-search thresholds. -/
  mu_lt_nu : mu < nu
  /-- Upper bound `nu < 1` on the acceptance threshold. -/
  nu_lt_one : nu < 1
  /-- Positivity of the lower stepsize bound `underlineH`. -/
  underlineH_pos : 0 < underlineH
  /-- Strict upper bound `underlineH < 1`. -/
  underlineH_lt_one : underlineH < 1
  /-- Initial trial stepsize lower bound `1 ≤ gamma00`. -/
  one_le_gamma00 : 1 ≤ gamma00
  /-- Initial trial stepsize upper bound `gamma00 ≤ overlineH`. -/
  gamma00_le_overlineH : gamma00 ≤ overlineH
  /-- Upper stepsize cap `overlineH < 4 / L`. -/
  overlineH_lt : overlineH < 4 / L
  /-- Nonnegativity `0 ≤ beta` of the adjustment coefficient. -/
  beta_nonneg : 0 ≤ beta
  /-- Upper bound `beta ≤ 1` on the adjustment coefficient. -/
  beta_le_one : beta ≤ 1
  /-- Positivity of the backtracking contraction factor `theta`. -/
  theta_pos : 0 < theta
  /-- Upper bound `theta < 1` on the backtracking contraction factor. -/
  theta_lt_one : theta < 1
  /-- Strict lower bound `1 < tau` on the adaptive growth factor. -/
  one_lt_tau : 1 < tau
  /-- Positivity of the relaxation factor `eta`. -/
  eta_pos : 0 < eta
  /-- Upper bound `eta < 2` on the relaxation factor. -/
  eta_lt_two : eta < 2

namespace Alg3Params

/-- The line-search threshold `nu` is strictly positive. -/
theorem nu_pos (p : Alg3Params) : 0 < p.nu := p.mu_pos.trans p.mu_lt_nu

/-- Strict ordering `underlineH < overlineH`. -/
theorem underlineH_lt_overlineH (p : Alg3Params) : p.underlineH < p.overlineH :=
  p.underlineH_lt_one.trans_le (p.one_le_gamma00.trans p.gamma00_le_overlineH)

/-- Ordering `underlineH ≤ overlineH`. -/
theorem underlineH_le_overlineH (p : Alg3Params) : p.underlineH ≤ p.overlineH :=
  p.underlineH_lt_overlineH.le

/-- The upper stepsize bound satisfies `1 ≤ overlineH`. -/
theorem one_le_overlineH (p : Alg3Params) : 1 ≤ p.overlineH :=
  p.one_le_gamma00.trans p.gamma00_le_overlineH

/-- The initial trial stepsize `gamma00` is positive. -/
theorem gamma00_pos (p : Alg3Params) : 0 < p.gamma00 :=
  lt_of_lt_of_le zero_lt_one p.one_le_gamma00

/-- The upper stepsize bound `overlineH` is positive. -/
theorem overlineH_pos (p : Alg3Params) : 0 < p.overlineH :=
  lt_of_lt_of_le zero_lt_one p.one_le_overlineH

/-- The adaptive growth factor `tau` is positive. -/
theorem tau_pos (p : Alg3Params) : 0 < p.tau := lt_trans zero_lt_one p.one_lt_tau

/-- Product bound `L * overlineH < 4`. -/
theorem L_mul_overlineH_lt_four (p : Alg3Params) : p.L * p.overlineH < 4 := by
  rw [mul_comm]
  exact (lt_div_iff₀ p.L_pos).mp p.overlineH_lt

end Alg3Params

/-- Explicit rational witness inhabiting `Alg3Params`, matching the Experiment 2 parameters at
`L = 1` (`mu = 0.4`, `nu = 0.9`, `underlineH = 10^-6`, `gamma00 = overlineH = 2`, `beta = 0.5`,
`theta = 0.7`, `tau = 1.5`, `eta = 1.9`). -/
noncomputable def alg3Params_exp2 : Alg3Params where
  L := 1
  mu := 2 / 5
  nu := 9 / 10
  underlineH := 1 / 10 ^ 6
  gamma00 := 2
  overlineH := 2
  beta := 1 / 2
  theta := 7 / 10
  tau := 3 / 2
  eta := 19 / 10
  L_pos := by norm_num
  mu_pos := by norm_num
  mu_lt_nu := by norm_num
  nu_lt_one := by norm_num
  underlineH_pos := by norm_num
  underlineH_lt_one := by norm_num
  one_le_gamma00 := by norm_num
  gamma00_le_overlineH := by norm_num
  overlineH_lt := by norm_num
  beta_nonneg := by norm_num
  beta_le_one := by norm_num
  theta_pos := by norm_num
  theta_lt_one := by norm_num
  one_lt_tau := by norm_num
  eta_pos := by norm_num
  eta_lt_two := by norm_num

/-- Nonemptiness of `Alg3Params`, witnessed by `alg3Params_exp2`. -/
instance instNonemptyAlg3Params : Nonempty Alg3Params := ⟨alg3Params_exp2⟩

section Alg3DirectionAndAlpha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Correction direction `d_k = h * (g x - beta * (g x - g z))` in Algorithm 3, where
`z = x - h • g x`. -/
def alg3Dir (g : E → E) (β h : ℝ) (x : E) : E :=
  let z := lineSearchZ g x h
  h • (g x - β • (g x - g z))

/-- Numerator of the adaptive correction stepsize `alpha_k` in Algorithm 3. -/
noncomputable def alg3AlphaNum (g : E → E) (L β h : ℝ) (x : E) : ℝ :=
  let z := lineSearchZ g x h
  (1 - β) * (1 - L * h / 4) * ‖x - z‖ ^ 2 + β * ⟪x - z, h • g z⟫_ℝ

/-- Adaptive correction stepsize scaling `alpha_k` in Algorithm 3. -/
noncomputable def alg3Alpha (g : E → E) (L β h : ℝ) (x : E) : ℝ :=
  let z := lineSearchZ g x h
  alg3AlphaNum g L β h x / (h ^ 2 * ‖g x - β • (g x - g z)‖ ^ 2)

/-- Coercive lower coefficient `kappa_3 = (1 - beta) * (1 - L * h / 4) + beta * (1 - nu)` in
Algorithm 3. -/
noncomputable def alg3Kappa3 (L β ν h : ℝ) : ℝ :=
  (1 - β) * (1 - L * h / 4) + β * (1 - ν)

/-- Definitional equality for `alg3Dir`. -/
lemma alg3Dir_def (g : E → E) (β h : ℝ) (x : E) :
    alg3Dir g β h x = h • (g x - β • (g x - g (lineSearchZ g x h))) := rfl

/-- Definitional equality for `alg3AlphaNum`. -/
lemma alg3AlphaNum_def (g : E → E) (L β h : ℝ) (x : E) :
    alg3AlphaNum g L β h x =
      (1 - β) * (1 - L * h / 4) * ‖x - lineSearchZ g x h‖ ^ 2 +
        β * ⟪x - lineSearchZ g x h, h • g (lineSearchZ g x h)⟫_ℝ := rfl

/-- Definitional equality for `alg3Alpha`. -/
lemma alg3Alpha_def (g : E → E) (L β h : ℝ) (x : E) :
    alg3Alpha g L β h x =
      alg3AlphaNum g L β h x /
        (h ^ 2 * ‖g x - β • (g x - g (lineSearchZ g x h))‖ ^ 2) := rfl

/-- Definitional equality for `alg3Kappa3`. -/
lemma alg3Kappa3_def (L β ν h : ℝ) :
    alg3Kappa3 L β ν h = (1 - β) * (1 - L * h / 4) + β * (1 - ν) := rfl

/-- Rewrites `alg3Dir g β h x` as `(x - z) - (β * h) • (g x - g z)`. -/
theorem alg3Dir_eq_sub (g : E → E) (β h : ℝ) (x : E) :
    alg3Dir g β h x = (x - lineSearchZ g x h) - (β * h) • (g x - g (lineSearchZ g x h)) := by
  have hxz : x - lineSearchZ g x h = h • g x := sub_lineSearchZ g x h
  rw [alg3Dir, hxz, smul_sub, smul_smul, mul_comm h β]

/-- Identity `‖alg3Dir g β h x‖ ^ 2 = h ^ 2 * ‖g x - β • (g x - g z)‖ ^ 2`. -/
theorem norm_alg3Dir_sq_eq (g : E → E) (β h : ℝ) (x : E) :
    ‖alg3Dir g β h x‖ ^ 2 = h ^ 2 * ‖g x - β • (g x - g (lineSearchZ g x h))‖ ^ 2 := by
  rw [alg3Dir, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `alg3Alpha` equals `alg3AlphaNum / ‖alg3Dir‖ ^ 2`. -/
theorem alg3Alpha_eq_div_norm_sq (g : E → E) (L β h : ℝ) (x : E) :
    alg3Alpha g L β h x = alg3AlphaNum g L β h x / ‖alg3Dir g β h x‖ ^ 2 := by
  rw [alg3Alpha, norm_alg3Dir_sq_eq]

/-- Positivity of `alg3Kappa3 L β ν h` for `0 ≤ β ≤ 1`, `ν < 1`, `0 < L`, `h < 4 / L`. -/
theorem alg3Kappa3_pos {L β ν h : ℝ} (hL : 0 < L) (hh : h < 4 / L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hν1 : ν < 1) :
    0 < alg3Kappa3 L β ν h := by
  have hLh : 0 < 1 - L * h / 4 := by have hmul : h * L < 4 := (lt_div_iff₀ hL).mp hh; linarith
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  rcases hβ1.eq_or_lt with rfl | hβ_lt
  · simp [alg3Kappa3, h1ν]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hβ_lt) hLh) (mul_nonneg hβ0 h1ν.le)

/-- Lower bound `alg3Kappa3 L β ν h * ‖x - z‖ ^ 2 ≤ alg3AlphaNum g L β h x` whenever
`0 ≤ β`, `0 ≤ h`, and `lineSearchRatio g x h ≤ ν`. -/
theorem alg3AlphaNum_ge {g : E → E} {L β ν h : ℝ} (hβ0 : 0 ≤ β) (hh0 : 0 ≤ h) {x : E}
    (hrat : lineSearchRatio g x h ≤ ν) :
    alg3Kappa3 L β ν h * ‖x - lineSearchZ g x h‖ ^ 2 ≤ alg3AlphaNum g L β h x := by
  let z := lineSearchZ g x h
  have hxz : x - z = h • g x := sub_lineSearchZ g x h
  have hprod : h * ‖g z - g x‖ ≤ ν * ‖z - x‖ := by
    by_cases hz : z = x
    · simp [hz]
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mp hrat
  have hinner : (1 - ν) * ‖x - z‖ ^ 2 ≤ ⟪x - z, h • g z⟫_ℝ := by
    have hid : h • g z = (x - z) - h • (g x - g z) := by rw [hxz]; module
    rw [hid, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    have hcs := real_inner_le_norm (x - z) (g x - g z)
    have hscaled : h * ⟪x - z, g x - g z⟫_ℝ ≤ ‖x - z‖ * (h * ‖g x - g z‖) := by
      calc h * ⟪x - z, g x - g z⟫_ℝ ≤ h * (‖x - z‖ * ‖g x - g z‖) :=
            mul_le_mul_of_nonneg_left hcs hh0
        _ = ‖x - z‖ * (h * ‖g x - g z‖) := by ring
    have hprod' : h * ‖g x - g z‖ ≤ ν * ‖x - z‖ := by simpa only [norm_sub_rev] using hprod
    have hnu_bound : ‖x - z‖ * (h * ‖g x - g z‖) ≤ ν * ‖x - z‖ ^ 2 := by
      calc ‖x - z‖ * (h * ‖g x - g z‖) ≤ ‖x - z‖ * (ν * ‖x - z‖) :=
            mul_le_mul_of_nonneg_left hprod' (norm_nonneg _)
        _ = ν * ‖x - z‖ ^ 2 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner hβ0
  rw [alg3AlphaNum, alg3Kappa3]
  change ((1 - β) * (1 - L * h / 4) + β * (1 - ν)) * ‖x - z‖ ^ 2 ≤
    (1 - β) * (1 - L * h / 4) * ‖x - z‖ ^ 2 + β * ⟪x - z, h • g z⟫_ℝ
  linarith

/-- Lower norm estimate `(1 - ν) * ‖x - z‖ ≤ ‖alg3Dir g β h x‖` under `0 ≤ β ≤ 1`, `0 ≤ h`,
and `lineSearchRatio g x h ≤ ν`. -/
theorem norm_alg3Dir_ge {g : E → E} {β ν h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh0 : 0 ≤ h)
    {x : E} (hrat : lineSearchRatio g x h ≤ ν) :
    (1 - ν) * ‖x - lineSearchZ g x h‖ ≤ ‖alg3Dir g β h x‖ := by
  let z := lineSearchZ g x h
  have hprod : h * ‖g z - g x‖ ≤ ν * ‖z - x‖ := by
    by_cases hz : z = x
    · simp [hz]
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mp hrat
  have hrev : ‖x - z‖ - ‖(β * h) • (g x - g z)‖ ≤ ‖alg3Dir g β h x‖ := by
    rw [alg3Dir_eq_sub]; exact norm_sub_norm_le _ _
  have htail : ‖(β * h) • (g x - g z)‖ ≤ ν * ‖x - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hβ0 hh0), mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hprod) hβ0
    have hν0 : 0 ≤ ν := (lineSearchRatio_nonneg g x hh0).trans hrat
    have h2 : β * (ν * ‖x - z‖) ≤ 1 * (ν * ‖x - z‖) :=
      mul_le_mul_of_nonneg_right hβ1 (mul_nonneg hν0 (norm_nonneg _))
    linarith
  linarith

/-- Nonvanishing of `alg3Dir g β h x` whenever `g x ≠ 0`, `0 < h`, `0 ≤ β ≤ 1`, and
`lineSearchRatio g x h ≤ ν < 1`. -/
theorem alg3Dir_ne_zero {g : E → E} {β ν h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh_pos : 0 < h)
    (hν1 : ν < 1) {x : E} (hgx : g x ≠ 0) (hrat : lineSearchRatio g x h ≤ ν) :
    alg3Dir g β h x ≠ 0 := by
  have hnorm_xz : 0 < ‖x - lineSearchZ g x h‖ := by
    rw [sub_lineSearchZ, norm_smul]
    exact mul_pos (norm_pos_iff.mpr hh_pos.ne') (norm_pos_iff.mpr hgx)
  exact norm_pos_iff.mp
    ((mul_pos (sub_pos.mpr hν1) hnorm_xz).trans_le (norm_alg3Dir_ge hβ0 hβ1 hh_pos.le hrat))

/-- Upper bound `‖alg3Dir g β h x‖ ^ 2 ≤ (2 + 2 * β ^ 2 * ν ^ 2) * ‖x - z‖ ^ 2`. -/
theorem norm_alg3Dir_sq_le {g : E → E} {β ν h : ℝ} (hβ0 : 0 ≤ β) (hh0 : 0 ≤ h) {x : E}
    (hrat : lineSearchRatio g x h ≤ ν) :
    ‖alg3Dir g β h x‖ ^ 2 ≤ (2 + 2 * β ^ 2 * ν ^ 2) * ‖x - lineSearchZ g x h‖ ^ 2 := by
  let z := lineSearchZ g x h
  have hprod : h * ‖g x - g z‖ ≤ ν * ‖x - z‖ := by
    by_cases hz : z = x
    · simp [hz]
    · simpa only [norm_sub_rev] using (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mp hrat
  have htri : ‖alg3Dir g β h x‖ ≤ ‖x - z‖ + ‖(β * h) • (g x - g z)‖ := by
    rw [alg3Dir_eq_sub]; exact norm_sub_le _ _
  have hsq1 : ‖alg3Dir g β h x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖(β * h) • (g x - g z)‖ ^ 2 := by
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x - z‖ - ‖(β * h) • (g x - g z)‖)]
  have htail_sq : ‖(β * h) • (g x - g z)‖ ^ 2 ≤ (β * ν) ^ 2 * ‖x - z‖ ^ 2 := by
    have hnorm : ‖(β * h) • (g x - g z)‖ ≤ (β * ν) * ‖x - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hβ0 hh0), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod hβ0).trans_eq (by ring)
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

end Alg3DirectionAndAlpha

/-- Iteration state `(x^k, gamma_0^k)` for Algorithm 3. -/
@[ext]
structure Alg3State (E : Type*) where
  /-- Current iterate `x^k`. -/
  x : E
  /-- Current initial line-search stepsize `gamma_0^k`. -/
  gamma0 : ℝ

section Alg3Iterates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single step update of Algorithm 3 on state `s = ⟨x^k, gamma_0^k⟩`. -/
noncomputable def alg3Step (g : E → E) (p : Alg3Params) (s : Alg3State E) : Alg3State E :=
  let h := lineSearchStep g p.theta p.nu s.x s.gamma0
  let xNext := s.x - (p.eta * alg3Alpha g p.L p.beta h s.x) • alg3Dir g p.beta h s.x
  let rawGamma0 := if lineSearchRatio g s.x h ≤ p.mu then p.tau * h else h
  ⟨xNext, max p.underlineH (min p.overlineH rawGamma0)⟩

/-- Definitional formula for `alg3Step`. -/
lemma alg3Step_def (g : E → E) (p : Alg3Params) (s : Alg3State E) :
    alg3Step g p s =
      let h := lineSearchStep g p.theta p.nu s.x s.gamma0
      let xNext := s.x - (p.eta * alg3Alpha g p.L p.beta h s.x) • alg3Dir g p.beta h s.x
      let rawGamma0 := if lineSearchRatio g s.x h ≤ p.mu then p.tau * h else h
      ⟨xNext, max p.underlineH (min p.overlineH rawGamma0)⟩ := rfl

/-- Unbounded state sequence `{⟨x^k, gamma_0^k⟩}` generated by Algorithm 3 from `x0`. -/
noncomputable def alg3Iter (g : E → E) (p : Alg3Params) (x0 : E) : ℕ → Alg3State E
  | 0 => ⟨x0, p.gamma00⟩
  | k + 1 => alg3Step g p (alg3Iter g p x0 k)

/-- Initial state `alg3Iter g p x0 0` of Algorithm 3. -/
@[simp]
lemma alg3Iter_zero (g : E → E) (p : Alg3Params) (x0 : E) :
    alg3Iter g p x0 0 = ⟨x0, p.gamma00⟩ := rfl

/-- Step recurrence for `alg3Iter` in Algorithm 3. -/
@[simp]
lemma alg3Iter_succ (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3Iter g p x0 (k + 1) = alg3Step g p (alg3Iter g p x0 k) := rfl

/-- Iterate point `x^k` of Algorithm 3. -/
noncomputable def alg3X (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : E :=
  (alg3Iter g p x0 k).x

/-- Initial line-search stepsize `gamma_0^k` at outer iteration `k` of Algorithm 3. -/
noncomputable def alg3Gamma0 (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : ℝ :=
  (alg3Iter g p x0 k).gamma0

/-- Accepted stepsize `h_k` at iteration `k` of Algorithm 3. -/
noncomputable def alg3H (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : ℝ :=
  lineSearchStep g p.theta p.nu (alg3X g p x0 k) (alg3Gamma0 g p x0 k)

/-- Prediction point `z^k = x^k - h_k • g x^k` at iteration `k` of Algorithm 3. -/
noncomputable def alg3Z (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : E :=
  lineSearchZ g (alg3X g p x0 k) (alg3H g p x0 k)

/-- Correction direction `d^k` at iteration `k` of Algorithm 3. -/
noncomputable def alg3D (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : E :=
  alg3Dir g p.beta (alg3H g p x0 k) (alg3X g p x0 k)

/-- Adaptive correction stepsize `alpha_k` at iteration `k` of Algorithm 3. -/
noncomputable def alg3AlphaAt (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : ℝ :=
  alg3Alpha g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k)

/-- Line-search ratio `r_k(h_k)` at iteration `k` of Algorithm 3. -/
noncomputable def alg3Ratio (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : ℝ :=
  lineSearchRatio g (alg3X g p x0 k) (alg3H g p x0 k)

/-- Initial iterate `x^0` of Algorithm 3 equals `x0`. -/
@[simp]
lemma alg3X_zero (g : E → E) (p : Alg3Params) (x0 : E) : alg3X g p x0 0 = x0 := rfl

/-- Step recurrence for `alg3X` in terms of `alg3AlphaAt` and `alg3D`. -/
@[simp]
lemma alg3X_succ (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3X g p x0 (k + 1) =
      alg3X g p x0 k - (p.eta * alg3AlphaAt g p x0 k) • alg3D g p x0 k := rfl

/-- Initial trial stepsize `gamma_0^0` of Algorithm 3 equals `p.gamma00`. -/
@[simp]
lemma alg3Gamma0_zero (g : E → E) (p : Alg3Params) (x0 : E) :
    alg3Gamma0 g p x0 0 = p.gamma00 := rfl

/-- Step recurrence for `alg3Gamma0` in Algorithm 3. -/
@[simp]
lemma alg3Gamma0_succ (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3Gamma0 g p x0 (k + 1) =
      max p.underlineH
        (min p.overlineH
          (if alg3Ratio g p x0 k ≤ p.mu then p.tau * alg3H g p x0 k else alg3H g p x0 k)) :=
  rfl

/-- Expansion of `alg3D` in terms of `alg3H` and `alg3Z`. -/
@[simp]
lemma alg3D_eq (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3D g p x0 k =
      alg3H g p x0 k •
        (g (alg3X g p x0 k) - p.beta • (g (alg3X g p x0 k) - g (alg3Z g p x0 k))) := rfl

/-- Definitional equality for `alg3H`. -/
lemma alg3H_def (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3H g p x0 k = lineSearchStep g p.theta p.nu (alg3X g p x0 k) (alg3Gamma0 g p x0 k) := rfl

/-- Expansion of `alg3Z` in terms of `alg3X` and `alg3H`. -/
@[simp]
lemma alg3Z_eq (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3Z g p x0 k = alg3X g p x0 k - alg3H g p x0 k • g (alg3X g p x0 k) := rfl

/-- Displacement `x^k - z^k = h_k • g x^k` in Algorithm 3. -/
lemma alg3X_sub_alg3Z (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3X g p x0 k - alg3Z g p x0 k = alg3H g p x0 k • g (alg3X g p x0 k) := by
  simp only [alg3Z_eq, sub_sub_cancel]

/-- Expansion of `alg3AlphaAt` in terms of `alg3AlphaNum` and `‖alg3D‖ ^ 2`. -/
lemma alg3AlphaAt_eq (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3AlphaAt g p x0 k =
      alg3AlphaNum g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k) / ‖alg3D g p x0 k‖ ^ 2 :=
  alg3Alpha_eq_div_norm_sq g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k)

/-- Clearing the denominator of `alg3AlphaAt` whenever `alg3D g p x0 k ≠ 0`. -/
theorem alg3AlphaAt_mul_norm_sq {g : E → E} {p : Alg3Params} {x0 : E} {k : ℕ}
    (hd : alg3D g p x0 k ≠ 0) :
    alg3AlphaAt g p x0 k * ‖alg3D g p x0 k‖ ^ 2 =
      alg3AlphaNum g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k) := by
  rw [alg3AlphaAt_eq]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))

/-- Definitional equality for `alg3Ratio`. -/
lemma alg3Ratio_eq (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3Ratio g p x0 k = lineSearchRatio g (alg3X g p x0 k) (alg3H g p x0 k) := rfl

/-- Every outer initial stepsize `alg3Gamma0` stays in `[underlineH, overlineH]`. -/
theorem alg3Gamma0_mem_Icc (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    p.underlineH ≤ alg3Gamma0 g p x0 k ∧ alg3Gamma0 g p x0 k ≤ p.overlineH := by
  cases k with
  | zero => exact ⟨p.underlineH_lt_one.le.trans p.one_le_gamma00, p.gamma00_le_overlineH⟩
  | succ k =>
    rw [alg3Gamma0_succ]
    exact ⟨le_max_left _ _, max_le p.underlineH_le_overlineH (min_le_left _ _)⟩

/-- Positivity of `alg3Gamma0` at every iteration `k`. -/
theorem alg3Gamma0_pos (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    0 < alg3Gamma0 g p x0 k :=
  lt_of_lt_of_le p.underlineH_pos (alg3Gamma0_mem_Icc g p x0 k).1

/-- Positivity of the accepted stepsize `alg3H` at every iteration `k`. -/
theorem alg3H_pos (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) : 0 < alg3H g p x0 k :=
  lineSearchStep_pos g p.theta_pos p.nu_pos (alg3X g p x0 k) (alg3Gamma0_pos g p x0 k)

/-- Upper bound `alg3H ... k ≤ alg3Gamma0 ... k`. -/
theorem alg3H_le_gamma0 (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3H g p x0 k ≤ alg3Gamma0 g p x0 k :=
  lineSearchStep_le_init g p.theta_pos.le p.theta_lt_one.le (alg3X g p x0 k)
    (alg3Gamma0_pos g p x0 k).le

/-- Uniform upper bound `alg3H ... k ≤ p.overlineH`. -/
theorem alg3H_le_overlineH (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3H g p x0 k ≤ p.overlineH :=
  (alg3H_le_gamma0 g p x0 k).trans (alg3Gamma0_mem_Icc g p x0 k).2

/-- Strict upper bound `alg3H ... k < 4 / p.L`. -/
theorem alg3H_lt_four_div_L (g : E → E) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3H g p x0 k < 4 / p.L :=
  lt_of_le_of_lt (alg3H_le_overlineH g p x0 k) p.overlineH_lt

/-- Sharp unconditional lower bound on `alg3H` for every `p.L`-Lipschitz gradient field. -/
theorem alg3H_ge_min {g : E → E} (p : Alg3Params)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ p.L * ‖u - v‖) (x0 : E) (k : ℕ) :
    min p.underlineH (min (p.nu * p.theta / p.L) (p.nu * p.theta / (p.overlineH * p.L ^ 2))) ≤
      alg3H g p x0 k :=
  lineSearchStep_ge_min p.L_pos hg p.theta_pos p.theta_lt_one p.nu_pos (alg3X g p x0 k)
    (alg3Gamma0_mem_Icc g p x0 k).1 (alg3Gamma0_pos g p x0 k) (alg3Gamma0_mem_Icc g p x0 k).2

/-- Under `L`-Lipschitz continuity of `g`, `alg3Ratio g p x0 k ≤ p.nu` for all `k`. -/
theorem alg3Ratio_le {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg3Params) (x0 : E) (k : ℕ) : alg3Ratio g p x0 k ≤ p.nu :=
  lineSearchStep_ratio_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg3X g p x0 k)
    (alg3Gamma0_pos g p x0 k)

/-- Product bound `h_k * ‖g z^k - g x^k‖ ≤ ν * ‖z^k - x^k‖` in Algorithm 3. -/
theorem alg3H_mul_norm_grad_sub_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3H g p x0 k * ‖g (alg3Z g p x0 k) - g (alg3X g p x0 k)‖ ≤
      p.nu * ‖alg3Z g p x0 k - alg3X g p x0 k‖ :=
  lineSearchStep_norm_grad_sub_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg3X g p x0 k)
    (alg3Gamma0_pos g p x0 k)

/-- Gradient difference bound `‖g z^k - g x^k‖ ≤ ν * ‖g x^k‖` in Algorithm 3. -/
theorem alg3Norm_grad_diff_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg3Params) (x0 : E) (k : ℕ) :
    ‖g (alg3Z g p x0 k) - g (alg3X g p x0 k)‖ ≤ p.nu * ‖g (alg3X g p x0 k)‖ :=
  lineSearchStep_norm_grad_diff_le hg p.theta_pos p.theta_lt_one p.nu_pos (alg3X g p x0 k)
    (alg3Gamma0_pos g p x0 k)

/-- Nonvanishing of `alg3D g p x0 k` whenever `g (alg3X g p x0 k) ≠ 0` and `g` is
`L`-Lipschitz. -/
theorem alg3D_ne_zero {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg3Params) (x0 : E) (k : ℕ) (hgx : g (alg3X g p x0 k) ≠ 0) :
    alg3D g p x0 k ≠ 0 :=
  alg3Dir_ne_zero p.beta_nonneg p.beta_le_one (alg3H_pos g p x0 k) p.nu_lt_one hgx
    (alg3Ratio_le hg p x0 k)

/-- Lower bound on the numerator of `alg3AlphaAt` in Algorithm 3. -/
theorem alg3AlphaNumAt_ge {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (p : Alg3Params) (x0 : E) (k : ℕ) :
    alg3Kappa3 p.L p.beta p.nu (alg3H g p x0 k) * ‖alg3X g p x0 k - alg3Z g p x0 k‖ ^ 2 ≤
      alg3AlphaNum g p.L p.beta (alg3H g p x0 k) (alg3X g p x0 k) :=
  alg3AlphaNum_ge p.beta_nonneg (alg3H_pos g p x0 k).le (alg3Ratio_le hg p x0 k)

/-- Stopping characterization for the line search at iteration `k` of Algorithm 3. -/
theorem alg3H_eq_init_or_succ {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (p : Alg3Params) (x0 : E) (k : ℕ) :
    (alg3H g p x0 k = alg3Gamma0 g p x0 k ∧
        lineSearchRatio g (alg3X g p x0 k) (alg3Gamma0 g p x0 k) ≤ p.nu) ∨
      ∃ l : ℕ,
        alg3H g p x0 k =
          lineSearchGamma g p.theta (alg3X g p x0 k) (alg3Gamma0 g p x0 k) (l + 1) ∧
        p.nu < lineSearchRatio g (alg3X g p x0 k)
          (lineSearchGamma g p.theta (alg3X g p x0 k) (alg3Gamma0 g p x0 k) l) ∧
        alg3Ratio g p x0 k ≤ p.nu :=
  lineSearchStep_eq_init_or_succ hg p.theta_pos p.theta_lt_one p.nu_pos (alg3X g p x0 k)
    (alg3Gamma0_pos g p x0 k)

/-- Stopping-time predicate for Algorithm 3: index `k` is the first iterate where
`‖g (alg3X g p x0 k)‖ < ε`. -/
def alg3StoppedAt (g : E → E) (p : Alg3Params) (x0 : E) (ε : ℝ) (k : ℕ) : Prop :=
  ‖g (alg3X g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg3X g p x0 j)‖

/-- Characterization of `alg3StoppedAt`. -/
@[simp, grind =]
lemma alg3StoppedAt_iff {g : E → E} {p : Alg3Params} {x0 : E} {ε : ℝ} {k : ℕ} :
    alg3StoppedAt g p x0 ε k ↔
      ‖g (alg3X g p x0 k)‖ < ε ∧ ∀ j < k, ε ≤ ‖g (alg3X g p x0 j)‖ :=
  Iff.rfl

/-- The stopping index `alg3StoppedAt` is unique when it exists. -/
theorem alg3StoppedAt_unique {g : E → E} {p : Alg3Params} {x0 : E} {ε : ℝ} {k₁ k₂ : ℕ}
    (h1 : alg3StoppedAt g p x0 ε k₁) (h2 : alg3StoppedAt g p x0 ε k₂) : k₁ = k₂ :=
  first_lt_unique h1 h2

/-- If `‖g (alg3X g p x0 k)‖ → 0` and `0 < ε`, Algorithm 3 terminates in finitely many steps. -/
theorem exists_alg3StoppedAt_of_tendsto {g : E → E} {p : Alg3Params} {x0 : E} {ε : ℝ}
    (htend : Tendsto (fun k ↦ ‖g (alg3X g p x0 k)‖) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ k : ℕ, alg3StoppedAt g p x0 ε k :=
  exists_first_lt_of_tendsto htend hε

end Alg3Iterates

end Algorithm3

end Papers.arxiv_2512_04575
