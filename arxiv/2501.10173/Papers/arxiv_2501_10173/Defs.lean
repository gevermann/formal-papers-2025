module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Schönenberger and Hans-Georg Beyer,
   "Optimal Restart Strategies for Parameter-dependent Optimization Algorithms",
   arXiv:2501.10173 (v1), https://arxiv.org/abs/2501.10173v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Restart Strategies, Loss Functions, and Asymptotic Optimality

Definitions and foundational properties for restart strategies of parameter-dependent optimization
algorithms, following Lisa Schönenberger and Hans-Georg Beyer, *Optimal Restart Strategies for
Parameter-dependent Optimization Algorithms* (`arXiv:2501.10173v1`).

We formalize the threshold success criterion, the four canonical parameter-dependent restart
strategy families ($\mathcal{R}^+$, $\mathcal{R}^*$, $\mathcal{R}^\times$, and $\mathcal{R}^\#$),
the minimum restart count $\hat{k}(\hat{\lambda})$, the evaluation and reduced loss functions
together with the iterative numerical loss computation algorithm and the saw-tooth monotonicity
laws, and the relative-loss asymptotic optimality framework (asymptotic upper and lower bounds,
bounded, unbounded, and strictly unbounded restart strategies, and optimal restart parameters).

## Main declarations

- `Papers.arxiv_2501_10173.IsSuccessfulAt`: threshold success condition
  $\lambda \ge \hat{\lambda}$.
- `Papers.arxiv_2501_10173.seqPlus`, `Papers.arxiv_2501_10173.seqStar`,
  `Papers.arxiv_2501_10173.seqTimes`, `Papers.arxiv_2501_10173.seqPow`: the four canonical
  restart strategy sequences $\mathcal{R}^+$, $\mathcal{R}^*$, $\mathcal{R}^\times$, and
  $\mathcal{R}^\#$, together with monotonicity, divergence, and integer-multiplier coincidence
  (`Papers.arxiv_2501_10173.seqStar_nat_eq_seqTimes`).
- `Papers.arxiv_2501_10173.minRestarts`, `Papers.arxiv_2501_10173.evalLoss`,
  `Papers.arxiv_2501_10173.loss`: minimum restart count $\hat{k}(\hat{\lambda})$, general
  evaluation loss $\Delta F_E$, and reduced loss $\mathcal{L}$, together with saw-tooth
  monotonicity (`Papers.arxiv_2501_10173.loss_gt_loss_apply`,
  `Papers.arxiv_2501_10173.loss_le_loss_add_one`) and strategy-specific loss functions
  `Papers.arxiv_2501_10173.lossPlus`, `Papers.arxiv_2501_10173.lossTimes`,
  `Papers.arxiv_2501_10173.lossStar`, and `Papers.arxiv_2501_10173.lossPow`.
- `Papers.arxiv_2501_10173.algLossLoop`, `Papers.arxiv_2501_10173.algLoss`,
  `Papers.arxiv_2501_10173.algLoss_eq_loss`: iterative calculation of the reduced loss function
  and its equivalence with `loss`.
- `Papers.arxiv_2501_10173.relLoss`, `Papers.arxiv_2501_10173.relLossPlus`,
  `Papers.arxiv_2501_10173.relLossTimes`, `Papers.arxiv_2501_10173.relLossStar`,
  `Papers.arxiv_2501_10173.relLossPow`: relative loss functions.
- `Papers.arxiv_2501_10173.IsAsymptoticUpperBound`,
  `Papers.arxiv_2501_10173.IsTightAsymptoticUpperBound`,
  `Papers.arxiv_2501_10173.IsBoundedRS`, `Papers.arxiv_2501_10173.IsUnboundedRS`,
  `Papers.arxiv_2501_10173.IsAsymptoticLowerBound`,
  `Papers.arxiv_2501_10173.IsTightAsymptoticLowerBound`,
  `Papers.arxiv_2501_10173.IsStrictlyUnboundedRS`,
  `Papers.arxiv_2501_10173.IsOptimalRestartParam`,
  `Papers.arxiv_2501_10173.IsAsymptoticallyOptimalFamily`,
  `Papers.arxiv_2501_10173.IsOptimalLowerRestartParam`: asymptotic upper/lower bounds,
  boundedness hierarchy, and optimal restart parameters, together with
  `Papers.arxiv_2501_10173.IsStrictlyUnboundedRS.isUnboundedRS` and
  `Papers.arxiv_2501_10173.exists_strictMono_isUnboundedRS_and_not_isStrictlyUnboundedRS`.

## Source correspondence

- Threshold success criterion: `Papers.arxiv_2501_10173.IsSuccessfulAt`.
- Canonical restart strategies: `Papers.arxiv_2501_10173.seqPlus`,
  `Papers.arxiv_2501_10173.seqStar`, `Papers.arxiv_2501_10173.seqTimes`,
  `Papers.arxiv_2501_10173.seqPow`, `Papers.arxiv_2501_10173.strictMono_seqPow`,
  `Papers.arxiv_2501_10173.seqStar_nat_eq_seqTimes`.
- Minimum restart count and loss functions:
  `Papers.arxiv_2501_10173.minRestarts`, `Papers.arxiv_2501_10173.evalLoss`,
  `Papers.arxiv_2501_10173.loss`, `Papers.arxiv_2501_10173.evalLoss_const_gen`,
  `Papers.arxiv_2501_10173.loss_gt_loss_apply`, `Papers.arxiv_2501_10173.algLoss`,
  `Papers.arxiv_2501_10173.algLoss_eq_loss`.
- Relative loss and asymptotic optimality (`\label{eq:rl}`, Section 4 preamble):
  `Papers.arxiv_2501_10173.relLoss`, `Papers.arxiv_2501_10173.IsAsymptoticUpperBound`,
  `Papers.arxiv_2501_10173.IsBoundedRS`, `Papers.arxiv_2501_10173.IsUnboundedRS`,
  `Papers.arxiv_2501_10173.IsStrictlyUnboundedRS`,
  `Papers.arxiv_2501_10173.IsOptimalRestartParam`,
  `Papers.arxiv_2501_10173.IsStrictlyUnboundedRS.isUnboundedRS`,
  `Papers.arxiv_2501_10173.exists_strictMono_isUnboundedRS_and_not_isStrictlyUnboundedRS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10173

/-! ### Threshold success criterion -/

/-- An algorithm with unknown threshold parameter `lopt` terminates successfully at parameter
`lam` precisely when `lopt ≤ lam`. -/
def IsSuccessfulAt (lopt lam : ℕ) : Prop :=
  lopt ≤ lam

theorem isSuccessfulAt_def (lopt lam : ℕ) :
    IsSuccessfulAt lopt lam = (lopt ≤ lam) := by rfl

@[simp, grind =]
theorem isSuccessfulAt_iff {lopt lam : ℕ} :
    IsSuccessfulAt lopt lam ↔ lopt ≤ lam := by rfl

/-- An algorithm with threshold `lopt` fails at parameter `lam` if and only if `lam < lopt`. -/
theorem not_isSuccessfulAt_iff {lopt lam : ℕ} :
    ¬ IsSuccessfulAt lopt lam ↔ lam < lopt :=
  Nat.not_le

/-! ### Canonical restart strategy sequences -/

/-- Additive restart strategy $\mathcal{R}^+$ with initial value `lam0` and step size `nu`:
$\lambda_k = \lambda_0 + k \nu$. -/
def seqPlus (lam0 nu k : ℕ) : ℕ :=
  lam0 + k * nu

theorem seqPlus_def (lam0 nu k : ℕ) :
    seqPlus lam0 nu k = lam0 + k * nu := by rfl

@[simp, grind =]
theorem seqPlus_zero (lam0 nu : ℕ) :
    seqPlus lam0 nu 0 = lam0 := by simp [seqPlus]

/-- One-step additive recurrence $\lambda_{k+1} = \lambda_k + \nu$ for $\mathcal{R}^+$. -/
theorem seqPlus_succ (lam0 nu k : ℕ) :
    seqPlus lam0 nu (k + 1) = seqPlus lam0 nu k + nu := by
  simp only [seqPlus, Nat.add_mul, one_mul, Nat.add_assoc]

/-- For positive step size `0 < nu`, the additive sequence `seqPlus lam0 nu` is strictly
increasing. -/
theorem strictMono_seqPlus {lam0 nu : ℕ} (hnu : 0 < nu) :
    StrictMono (seqPlus lam0 nu) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [seqPlus_succ]
    exact Nat.lt_add_of_pos_right hnu

/-- For positive step size `0 < nu`, `seqPlus lam0 nu` tends to infinity. -/
theorem tendsto_seqPlus_atTop {lam0 nu : ℕ} (hnu : 0 < nu) :
    Filter.Tendsto (seqPlus lam0 nu) Filter.atTop Filter.atTop :=
  (strictMono_seqPlus hnu).tendsto_atTop

/-- For positive step size `0 < nu`, `seqPlus lam0 nu` eventually exceeds any natural number. -/
theorem exists_le_seqPlus {lam0 nu : ℕ} (hnu : 0 < nu) (n : ℕ) :
    ∃ k, n ≤ seqPlus lam0 nu k :=
  ((tendsto_seqPlus_atTop hnu).eventually_ge_atTop n).exists

/-- Iteratively rounded multiplicative restart strategy $\mathcal{R}^*$ with initial value `lam0`
and multiplier `rho`: $\lambda_0 = \mathrm{lam0}$ and
$\lambda_{k+1} = \lceil \lambda_k \rho \rceil$. -/
noncomputable def seqStar (lam0 : ℕ) (rho : ℝ) : ℕ → ℕ
  | 0 => lam0
  | k + 1 => ⌈(seqStar lam0 rho k : ℝ) * rho⌉₊

@[simp, grind =]
theorem seqStar_zero (lam0 : ℕ) (rho : ℝ) :
    seqStar lam0 rho 0 = lam0 := by rfl

@[simp, grind =]
theorem seqStar_succ (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    seqStar lam0 rho (k + 1) = ⌈(seqStar lam0 rho k : ℝ) * rho⌉₊ := by rfl

/-- Unfolding characterization of `seqStar` on an arbitrary index `k`. -/
theorem seqStar_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    seqStar lam0 rho k =
      match k with
      | 0 => lam0
      | k + 1 => ⌈(seqStar lam0 rho k : ℝ) * rho⌉₊ := by
  cases k <;> rfl

/-- Lower ceiling bound $\lambda_k \rho \le \lambda_{k+1}$ for `seqStar`. -/
theorem mul_le_seqStar_succ (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    (seqStar lam0 rho k : ℝ) * rho ≤ seqStar lam0 rho (k + 1) := by
  rw [seqStar_succ]
  exact Nat.le_ceil _

/-- Upper ceiling bound $\lambda_{k+1} < \lambda_k \rho + 1$ for `seqStar` when `0 ≤ rho`. -/
theorem seqStar_succ_lt_mul_add_one (lam0 : ℕ) {rho : ℝ} (hrho : 0 ≤ rho) (k : ℕ) :
    (seqStar lam0 rho (k + 1) : ℝ) < (seqStar lam0 rho k : ℝ) * rho + 1 := by
  rw [seqStar_succ]
  exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hrho)

/-- All terms of `seqStar lam0 rho` are positive when `0 < lam0` and `1 < rho`. -/
theorem seqStar_pos {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) (k : ℕ) :
    0 < seqStar lam0 rho k := by
  induction k with
  | zero => exact hlam0
  | succ k ih =>
    rw [seqStar_succ, Nat.ceil_pos]
    have hk : (0 : ℝ) < seqStar lam0 rho k := Nat.cast_pos.mpr ih
    positivity

/-- For `0 < lam0` and `1 < rho`, `seqStar lam0 rho` is strictly increasing. -/
theorem strictMono_seqStar {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    StrictMono (seqStar lam0 rho) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [seqStar_succ, Nat.lt_ceil]
    have hk : (0 : ℝ) < seqStar lam0 rho k := Nat.cast_pos.mpr (seqStar_pos hlam0 hrho k)
    exact lt_mul_of_one_lt_right hk hrho

/-- Unrounded geometric lower bound $\lambda_0 \rho^k \le \lambda_k$ for `seqStar` when
`0 ≤ rho`. -/
theorem geom_le_seqStar (lam0 : ℕ) {rho : ℝ} (hrho : 0 ≤ rho) (k : ℕ) :
    (lam0 : ℝ) * rho ^ k ≤ seqStar lam0 rho k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (lam0 : ℝ) * rho ^ (k + 1) = (lam0 : ℝ) * rho ^ k * rho := by
        rw [pow_succ, mul_assoc]
      _ ≤ (seqStar lam0 rho k : ℝ) * rho := mul_le_mul_of_nonneg_right ih hrho
      _ ≤ seqStar lam0 rho (k + 1) := mul_le_seqStar_succ lam0 rho k

/-- For `0 < lam0` and `1 < rho`, `seqStar lam0 rho` tends to infinity. -/
theorem tendsto_seqStar_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (seqStar lam0 rho) Filter.atTop Filter.atTop :=
  (strictMono_seqStar hlam0 hrho).tendsto_atTop

/-- For `0 < lam0` and `1 < rho`, `seqStar lam0 rho` eventually exceeds any natural number. -/
theorem exists_le_seqStar {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) (n : ℕ) :
    ∃ k, n ≤ seqStar lam0 rho k :=
  ((tendsto_seqStar_atTop hlam0 hrho).eventually_ge_atTop n).exists

/-- Direct rounded multiplicative restart strategy $\mathcal{R}^\times$ with initial value `lam0`
and multiplier `rho`: $\lambda_k = \lceil \lambda_0 \rho^k \rceil$. -/
noncomputable def seqTimes (lam0 : ℕ) (rho : ℝ) (k : ℕ) : ℕ :=
  ⌈(lam0 : ℝ) * rho ^ k⌉₊

theorem seqTimes_def (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    seqTimes lam0 rho k = ⌈(lam0 : ℝ) * rho ^ k⌉₊ := by rfl

@[simp, grind =]
theorem seqTimes_zero (lam0 : ℕ) (rho : ℝ) :
    seqTimes lam0 rho 0 = lam0 := by simp [seqTimes]

/-- Unrounded geometric lower bound $\lambda_0 \rho^k \le \lambda_k$ for `seqTimes`. -/
theorem geom_le_seqTimes (lam0 : ℕ) (rho : ℝ) (k : ℕ) :
    (lam0 : ℝ) * rho ^ k ≤ seqTimes lam0 rho k :=
  Nat.le_ceil _

/-- Upper ceiling bound $\lambda_k < \lambda_0 \rho^k + 1$ for `seqTimes` when `0 ≤ rho`. -/
theorem seqTimes_lt_geom_add_one (lam0 : ℕ) {rho : ℝ} (hrho : 0 ≤ rho) (k : ℕ) :
    (seqTimes lam0 rho k : ℝ) < (lam0 : ℝ) * rho ^ k + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrho k))

/-- For `1 ≤ rho`, `seqTimes lam0 rho` is monotone nondecreasing. -/
theorem monotone_seqTimes (lam0 : ℕ) {rho : ℝ} (hrho : 1 ≤ rho) :
    Monotone (seqTimes lam0 rho) := fun _ _ hij ↦
  Nat.ceil_mono <| mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrho hij) (Nat.cast_nonneg _)

/-- Every term of `seqTimes lam0 rho` is bounded above by the corresponding term of
`seqStar lam0 rho` when `0 ≤ rho`. -/
theorem seqTimes_le_seqStar (lam0 : ℕ) {rho : ℝ} (hrho : 0 ≤ rho) (k : ℕ) :
    seqTimes lam0 rho k ≤ seqStar lam0 rho k :=
  Nat.ceil_le.mpr (geom_le_seqStar lam0 hrho k)

/-- For an integer multiplier `m : ℕ`, `seqTimes` requires no rounding:
$\lceil \lambda_0 m^k \rceil = \lambda_0 m^k$. -/
theorem seqTimes_nat (lam0 m k : ℕ) :
    seqTimes lam0 (m : ℝ) k = lam0 * m ^ k := by
  rw [seqTimes_def]
  exact_mod_cast Nat.ceil_natCast (lam0 * m ^ k)

/-- For an integer multiplier `m : ℕ`, the iteratively rounded strategy $\mathcal{R}^*$ and the
directly rounded strategy $\mathcal{R}^\times$ coincide at every step. -/
theorem seqStar_nat_eq_seqTimes (lam0 m k : ℕ) :
    seqStar lam0 (m : ℝ) k = seqTimes lam0 (m : ℝ) k := by
  rw [seqTimes_nat]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seqStar_succ, ih, pow_succ, ← mul_assoc]
    exact_mod_cast Nat.ceil_natCast (lam0 * m ^ k * m)

/-- For `0 < lam0` and `1 < rho`, `seqTimes lam0 rho` tends to infinity. -/
theorem tendsto_seqTimes_atTop {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) :
    Filter.Tendsto (seqTimes lam0 rho) Filter.atTop Filter.atTop := by
  have hcast : Filter.Tendsto (fun k ↦ (seqTimes lam0 rho k : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (geom_le_seqTimes lam0 rho) ?_
    exact Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hlam0)
      (tendsto_pow_atTop_atTop_of_one_lt hrho)
  exact tendsto_natCast_atTop_iff.mp hcast

/-- For `0 < lam0` and `1 < rho`, `seqTimes lam0 rho` eventually exceeds any natural number. -/
theorem exists_le_seqTimes {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho) (n : ℕ) :
    ∃ k, n ≤ seqTimes lam0 rho k :=
  ((tendsto_seqTimes_atTop hlam0 hrho).eventually_ge_atTop n).exists

/-- Power-law restart strategy $\mathcal{R}^\#$ with initial value `lam0` and exponent `alpha`:
$\lambda_k = \lceil \lambda_0 (k + 1)^\alpha \rceil$. -/
noncomputable def seqPow (lam0 : ℕ) (alpha : ℝ) (k : ℕ) : ℕ :=
  ⌈(lam0 : ℝ) * ((k : ℝ) + 1) ^ alpha⌉₊

theorem seqPow_def (lam0 : ℕ) (alpha : ℝ) (k : ℕ) :
    seqPow lam0 alpha k = ⌈(lam0 : ℝ) * ((k : ℝ) + 1) ^ alpha⌉₊ := by rfl

@[simp, grind =]
theorem seqPow_zero (lam0 : ℕ) (alpha : ℝ) :
    seqPow lam0 alpha 0 = lam0 := by simp [seqPow]

/-- Unrounded power-law lower bound $\lambda_0 (k + 1)^\alpha \le \lambda_k$ for `seqPow`. -/
theorem rpow_le_seqPow (lam0 : ℕ) (alpha : ℝ) (k : ℕ) :
    (lam0 : ℝ) * ((k : ℝ) + 1) ^ alpha ≤ seqPow lam0 alpha k :=
  Nat.le_ceil _

/-- Upper ceiling bound $\lambda_k < \lambda_0 (k + 1)^\alpha + 1$ for `seqPow`. -/
theorem seqPow_lt_rpow_add_one (lam0 : ℕ) (alpha : ℝ) (k : ℕ) :
    (seqPow lam0 alpha k : ℝ) < (lam0 : ℝ) * ((k : ℝ) + 1) ^ alpha + 1 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hk alpha))

/-- For `0 < lam0` and `1 ≤ alpha`, the power-law sequence `seqPow lam0 alpha` is strictly
increasing ($\lambda_k > \lambda_{k-1}$). -/
theorem strictMono_seqPow {lam0 : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    StrictMono (seqPow lam0 alpha) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlam0_one : (1 : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hlam0
    have hdiff : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ alpha - ((k : ℝ) + 1) ^ alpha := by
      have ha0 : 0 ≤ alpha - 1 := sub_nonneg.mpr halpha
      have hpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (alpha - 1) := Real.one_le_rpow hk1 ha0
      have hpow_mono : ((k : ℝ) + 1) ^ (alpha - 1) ≤ ((k : ℝ) + 2) ^ (alpha - 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith) ha0
      have split1 : ((k : ℝ) + 1) ^ alpha = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (alpha - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]
        ring_nf
      have split2 : ((k : ℝ) + 2) ^ alpha = ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (alpha - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]
        ring_nf
      nlinarith
    have hstep :
        (seqPow lam0 alpha k : ℝ) < (lam0 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ alpha := by
      have hlt := seqPow_lt_rpow_add_one lam0 alpha k
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      nlinarith
    exact Nat.lt_ceil.mpr hstep

/-- For `0 < lam0` and `1 ≤ alpha`, `seqPow lam0 alpha` tends to infinity. -/
theorem tendsto_seqPow_atTop {lam0 : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    Filter.Tendsto (seqPow lam0 alpha) Filter.atTop Filter.atTop :=
  (strictMono_seqPow hlam0 halpha).tendsto_atTop

/-- For `0 < lam0` and `1 ≤ alpha`, `seqPow lam0 alpha` eventually exceeds any natural number. -/
theorem exists_le_seqPow {lam0 : ℕ} {alpha : ℝ} (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) (n : ℕ) :
    ∃ k, n ≤ seqPow lam0 alpha k :=
  ((tendsto_seqPow_atTop hlam0 halpha).eventually_ge_atTop n).exists

/-! ### Minimum restart count and loss functions -/

/-- Minimum number of restarts $\hat{k}(\hat{\lambda}) = \min \{k \in \mathbb{N} \mid R(k) \ge
\hat{\lambda}\}$ required by strategy `R` to reach or exceed threshold `lopt`. -/
noncomputable def minRestarts (R : ℕ → ℕ) (lopt : ℕ) : ℕ :=
  sInf {k : ℕ | lopt ≤ R k}

theorem minRestarts_def (R : ℕ → ℕ) (lopt : ℕ) :
    minRestarts R lopt = sInf {k : ℕ | lopt ≤ R k} := by
  rfl

/-- When `R` eventually reaches `lopt`, `minRestarts R lopt` is the least index `k` with
`lopt ≤ R k`. -/
theorem isLeast_minRestarts {R : ℕ → ℕ} {lopt : ℕ} (h : ∃ k, lopt ≤ R k) :
    IsLeast {k : ℕ | lopt ≤ R k} (minRestarts R lopt) := by
  rw [minRestarts_def]
  exact ⟨Nat.sInf_mem (s := {k : ℕ | lopt ≤ R k}) h, fun _ hk ↦ Nat.sInf_le hk⟩

/-- At index `minRestarts R lopt`, the strategy value `R (minRestarts R lopt)` is at least `lopt`
whenever `lopt` is reachable. -/
theorem le_apply_minRestarts {R : ℕ → ℕ} {lopt : ℕ} (h : ∃ k, lopt ≤ R k) :
    lopt ≤ R (minRestarts R lopt) :=
  (isLeast_minRestarts h).1

/-- Every restart index strictly prior to `minRestarts R lopt` falls strictly short of `lopt`. -/
theorem apply_lt_of_lt_minRestarts {R : ℕ → ℕ} {lopt j : ℕ} (hj : j < minRestarts R lopt) :
    R j < lopt :=
  Nat.lt_of_not_ge fun hge ↦ hj.not_ge (by rw [minRestarts_def]; exact Nat.sInf_le hge)

/-- Any index `k` with `lopt ≤ R k` is an upper bound for `minRestarts R lopt`. -/
theorem minRestarts_le_of_le {R : ℕ → ℕ} {lopt k : ℕ} (hk : lopt ≤ R k) :
    minRestarts R lopt ≤ k := by
  rw [minRestarts_def]
  exact Nat.sInf_le hk

/-- Characterization of `minRestarts R lopt = k` when `lopt` is reachable by `R`. -/
theorem minRestarts_eq_iff {R : ℕ → ℕ} {lopt k : ℕ} (h : ∃ m, lopt ≤ R m) :
    minRestarts R lopt = k ↔ lopt ≤ R k ∧ ∀ j < k, R j < lopt := by
  constructor
  · rintro rfl
    exact ⟨le_apply_minRestarts h, fun j hj ↦ apply_lt_of_lt_minRestarts hj⟩
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (minRestarts_le_of_le hle) ?_
    by_contra! hgt
    exact (hlt _ hgt).not_ge (le_apply_minRestarts h)

/-- No restarts are required when `lopt ≤ R 0`. -/
theorem minRestarts_eq_zero_of_le {R : ℕ → ℕ} {lopt : ℕ} (h : lopt ≤ R 0) :
    minRestarts R lopt = 0 :=
  Nat.le_zero.mp (minRestarts_le_of_le h)

/-- At least one restart is required when `R 0 < lopt` and `lopt` is reachable. -/
theorem minRestarts_pos_of_gt {R : ℕ → ℕ} {lopt : ℕ} (h : ∃ m, lopt ≤ R m) (h0 : R 0 < lopt) :
    0 < minRestarts R lopt := by
  by_contra! hle
  have hz : minRestarts R lopt = 0 := Nat.le_zero.mp hle
  have hge := le_apply_minRestarts h
  rw [hz] at hge
  exact h0.not_ge hge

/-- For a strictly increasing strategy `R`, reaching threshold `R k` requires exactly `k`
restarts. -/
theorem minRestarts_apply_of_strictMono {R : ℕ → ℕ} (hR : StrictMono R) (k : ℕ) :
    minRestarts R (R k) = k := by
  rw [minRestarts_eq_iff ⟨k, le_rfl⟩]
  exact ⟨le_rfl, fun j hj ↦ hR hj⟩

/-- For a strictly increasing strategy `R`, reaching threshold `R k + 1` requires `k + 1`
restarts. -/
theorem minRestarts_add_one_of_strictMono {R : ℕ → ℕ} (hR : StrictMono R) (k : ℕ) :
    minRestarts R (R k + 1) = k + 1 := by
  rw [minRestarts_eq_iff ⟨k + 1, Nat.succ_le_of_lt (hR (Nat.lt_succ_self k))⟩]
  refine ⟨Nat.succ_le_of_lt (hR (Nat.lt_succ_self k)), fun j hj ↦ ?_⟩
  exact Nat.lt_succ_of_le (hR.monotone (Nat.lt_succ_iff.mp hj))

/-- For a monotone strategy `R` and `1 ≤ k`, every threshold `lopt` in `[R (k - 1) + 1, R k]`
requires `k` restarts. -/
theorem minRestarts_eq_of_mem_Ioc {R : ℕ → ℕ} (hR : Monotone R) {k lopt : ℕ}
    (hk : 1 ≤ k) (hlow : R (k - 1) + 1 ≤ lopt) (hhigh : lopt ≤ R k) :
    minRestarts R lopt = k := by
  rw [minRestarts_eq_iff ⟨k, hhigh⟩]
  refine ⟨hhigh, fun j hj ↦ ?_⟩
  rw [← Nat.sub_add_cancel hk, Nat.lt_succ_iff] at hj
  exact lt_of_le_of_lt (hR hj) (Nat.lt_of_succ_le hlow)

/-- General function-evaluation loss
$\Delta F_E(\hat{\lambda}) = \sum_{k=0}^{\hat{k}(\hat{\lambda})} F_E(R_k) - F_E(\hat{\lambda})$
of restart strategy `R` under evaluation cost `fe`. -/
noncomputable def evalLoss (R : ℕ → ℕ) (fe : ℕ → ℝ) (lopt : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (minRestarts R lopt + 1), fe (R k)) - fe lopt

theorem evalLoss_def (R : ℕ → ℕ) (fe : ℕ → ℝ) (lopt : ℕ) :
    evalLoss R fe lopt = (∑ k ∈ Finset.range (minRestarts R lopt + 1), fe (R k)) - fe lopt := by
  rfl

/-- Reduced loss function $\mathcal{L}(\hat{\lambda}) = \sum_{k=0}^{\hat{k}(\hat{\lambda})} R_k -
\hat{\lambda}$ of restart strategy `R`. -/
noncomputable def loss (R : ℕ → ℕ) (lopt : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (minRestarts R lopt + 1), (R k : ℝ)) - (lopt : ℝ)

theorem loss_def (R : ℕ → ℕ) (lopt : ℕ) :
    loss R lopt = (∑ k ∈ Finset.range (minRestarts R lopt + 1), (R k : ℝ)) - (lopt : ℝ) := by
  rfl

/-- Under a constant generation count `g` ($F_E(\lambda) = \lambda g$), the evaluation loss
factors as $\Delta F_E(\hat{\lambda}) = \mathcal{L}(\hat{\lambda}) g$. -/
theorem evalLoss_const_gen (R : ℕ → ℕ) (g : ℝ) (lopt : ℕ) :
    evalLoss R (fun lam ↦ (lam : ℝ) * g) lopt = loss R lopt * g := by
  rw [evalLoss_def, loss_def, sub_mul, Finset.sum_mul]

@[simp]
theorem loss_apply_zero (R : ℕ → ℕ) :
    loss R (R 0) = 0 := by
  rw [loss_def, minRestarts_eq_zero_of_le le_rfl]
  simp

/-- If `lopt = R 0`, the reduced loss vanishes. -/
theorem loss_eq_zero_of_eq_zero {R : ℕ → ℕ} {lopt : ℕ} (h : lopt = R 0) :
    loss R lopt = 0 := by
  rw [h, loss_apply_zero]

/-- Whenever `lopt` is reachable by `R`, the reduced loss `loss R lopt` is nonnegative. -/
theorem loss_nonneg {R : ℕ → ℕ} {lopt : ℕ} (h : ∃ k, lopt ≤ R k) :
    0 ≤ loss R lopt := by
  rw [loss_def, sub_nonneg, Finset.sum_range_succ]
  have hle : (lopt : ℝ) ≤ R (minRestarts R lopt) := by exact_mod_cast le_apply_minRestarts h
  have hsum : (0 : ℝ) ≤ ∑ x ∈ Finset.range (minRestarts R lopt), (R x : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- At a strategy point `lopt = R k` of a strictly increasing strategy `R`, the reduced loss equals
the sum of the preceding parameters $\sum_{j=0}^{k-1} R_j$. -/
theorem loss_apply_of_strictMono {R : ℕ → ℕ} (hR : StrictMono R) (k : ℕ) :
    loss R (R k) = ∑ j ∈ Finset.range k, (R j : ℝ) := by
  rw [loss_def, minRestarts_apply_of_strictMono hR, Finset.sum_range_succ, add_sub_cancel_right]

/-- Just past a strategy point (`lopt = R k + 1`) of a strictly increasing strategy `R`, the
reduced loss jumps to $\sum_{j=0}^{k+1} R_j - R_k - 1$. -/
theorem loss_add_one_of_strictMono {R : ℕ → ℕ} (hR : StrictMono R) (k : ℕ) :
    loss R (R k + 1) = (∑ j ∈ Finset.range (k + 2), (R j : ℝ)) - (R k : ℝ) - 1 := by
  rw [loss_def, minRestarts_add_one_of_strictMono hR]
  push_cast
  ring

/-- On the half-open interval `R (k - 1) + 1 ≤ lopt ≤ R k` for a monotone strategy `R` (`1 ≤ k`),
the reduced loss equals $\sum_{j=0}^k R_j - \hat{\lambda}$. -/
theorem loss_eq_of_mem_Ioc {R : ℕ → ℕ} (hR : Monotone R) {k lopt : ℕ} (hk : 1 ≤ k)
    (hlow : R (k - 1) + 1 ≤ lopt) (hhigh : lopt ≤ R k) :
    loss R lopt = (∑ j ∈ Finset.range (k + 1), (R j : ℝ)) - (lopt : ℝ) := by
  rw [loss_def, minRestarts_eq_of_mem_Ioc hR hk hlow hhigh]

/-- Saw-tooth strict inequality: for a monotone strategy `R` and `1 ≤ k`,
$\mathcal{L}(\hat{\lambda}) > \mathcal{L}(R_k)$ whenever $R_{k-1} + 1 \le \hat{\lambda} < R_k$. -/
theorem loss_gt_loss_apply {R : ℕ → ℕ} (hR : Monotone R) {k lopt : ℕ} (hk : 1 ≤ k)
    (hlow : R (k - 1) + 1 ≤ lopt) (hhigh : lopt < R k) :
    loss R (R k) < loss R lopt := by
  have hkRk : minRestarts R (R k) = k :=
    minRestarts_eq_of_mem_Ioc hR hk (hlow.trans hhigh.le) le_rfl
  rw [loss_eq_of_mem_Ioc hR hk hlow hhigh.le, loss_def, hkRk]
  have hcast : (lopt : ℝ) < (R k : ℝ) := by exact_mod_cast hhigh
  linarith

/-- Saw-tooth upper bound on an interval: for a monotone strategy `R`,
$\mathcal{L}(\hat{\lambda}) \le \mathcal{L}(R_k + 1)$ whenever
$R_k + 1 \le \hat{\lambda} \le R_{k+1}$. -/
theorem loss_le_loss_add_one {R : ℕ → ℕ} (hR : Monotone R) {k lopt : ℕ}
    (hlow : R k + 1 ≤ lopt) (hhigh : lopt ≤ R (k + 1)) :
    loss R lopt ≤ loss R (R k + 1) := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have heq1 := loss_eq_of_mem_Ioc hR hk1 (by simpa using hlow) hhigh
  have heq2 := loss_eq_of_mem_Ioc hR hk1 (by simp) (hlow.trans hhigh)
  rw [heq1, heq2]
  have hcast : ((R k + 1 : ℕ) : ℝ) ≤ (lopt : ℝ) := by exact_mod_cast hlow
  linarith

/-- Reduced loss function $\mathcal{L}^+(\hat{\lambda}, \nu)$ of the additive restart strategy
$\mathcal{R}^+$. -/
noncomputable def lossPlus (lam0 nu lopt : ℕ) : ℝ :=
  loss (seqPlus lam0 nu) lopt

theorem lossPlus_def (lam0 nu lopt : ℕ) :
    lossPlus lam0 nu lopt = loss (seqPlus lam0 nu) lopt := by rfl

/-- Reduced loss function $\mathcal{L}^\times(\hat{\lambda}, \rho)$ of the direct multiplicative
restart strategy $\mathcal{R}^\times$. -/
noncomputable def lossTimes (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  loss (seqTimes lam0 rho) lopt

theorem lossTimes_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossTimes lam0 rho lopt = loss (seqTimes lam0 rho) lopt := by rfl

/-- Reduced loss function $\mathcal{L}^*(\hat{\lambda}, \rho)$ of the iteratively rounded
multiplicative restart strategy $\mathcal{R}^*$. -/
noncomputable def lossStar (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  loss (seqStar lam0 rho) lopt

theorem lossStar_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    lossStar lam0 rho lopt = loss (seqStar lam0 rho) lopt := by rfl

/-- Reduced loss function $\mathcal{L}^\#(\hat{\lambda}, \alpha)$ of the power-law restart strategy
$\mathcal{R}^\#$. -/
noncomputable def lossPow (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) : ℝ :=
  loss (seqPow lam0 alpha) lopt

theorem lossPow_def (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) :
    lossPow lam0 alpha lopt = loss (seqPow lam0 alpha) lopt := by rfl

/-! ### Numerical loss calculation algorithm -/

/-- Iterative while-loop accumulating total function evaluations $F_E$ for a restart strategy `R`
given update step `step : ℕ → ℕ → ℕ` (receiving the new restart index `k + 1` and current
parameter `lam`), terminating via `minRestarts R lopt - k` when `lam ≥ lopt`. -/
def algLossLoop (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m) (step : ℕ → ℕ → ℕ)
    (lam fe k : ℕ) (hinv : ∀ j ≥ k, step (j + 1) (R j) = R (j + 1))
    (hlam : lam = R k) (hk : k ≤ minRestarts R lopt) : ℕ :=
  if hlt : lam < lopt then
    have hklt : k < minRestarts R lopt := by
      refine lt_of_le_of_ne hk ?_
      rintro rfl
      exact hlt.not_ge (hlam ▸ le_apply_minRestarts hR)
    let lam' := step (k + 1) lam
    have hlam' : lam' = R (k + 1) := by
      dsimp [lam']
      rw [hlam]
      exact hinv k le_rfl
    algLossLoop R hR step lam' (fe + lam') (k + 1)
      (fun j hj ↦ hinv j (Nat.le_of_succ_le hj)) hlam' hklt
  else
    fe
termination_by minRestarts R lopt - k

theorem algLossLoop_def (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m) (step : ℕ → ℕ → ℕ)
    (lam fe k : ℕ) (hinv : ∀ j ≥ k, step (j + 1) (R j) = R (j + 1))
    (hlam : lam = R k) (hk : k ≤ minRestarts R lopt) :
    algLossLoop R hR step lam fe k hinv hlam hk =
      if hlt : lam < lopt then
        algLossLoop R hR step (step (k + 1) lam) (fe + step (k + 1) lam) (k + 1)
          (fun j hj ↦ hinv j (Nat.le_of_succ_le hj))
          (by rw [hlam]; exact hinv k le_rfl)
          (lt_of_le_of_ne hk fun heq ↦ hlt.not_ge (hlam ▸ heq ▸ le_apply_minRestarts hR))
      else
        fe := by
  rw [algLossLoop]

/-- Exact evaluation of `algLossLoop` at any intermediate state `k ≤ minRestarts R lopt`. -/
theorem algLossLoop_eq_add_sum (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m)
    (step : ℕ → ℕ → ℕ) (lam fe k : ℕ)
    (hinv : ∀ j ≥ k, step (j + 1) (R j) = R (j + 1))
    (hlam : lam = R k) (hk : k ≤ minRestarts R lopt) :
    algLossLoop R hR step lam fe k hinv hlam hk =
      fe + ∑ j ∈ Finset.Ico (k + 1) (minRestarts R lopt + 1), R j := by
  induction hn : minRestarts R lopt - k generalizing lam fe k with
  | zero =>
    have hkeq : k = minRestarts R lopt := le_antisymm hk (Nat.le_of_sub_eq_zero hn)
    subst hkeq
    rw [algLossLoop_def]
    have hge : lopt ≤ lam := hlam ▸ le_apply_minRestarts hR
    rw [dite_eq_right (not_lt_of_ge hge), Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hklt : k < minRestarts R lopt := Nat.lt_of_sub_eq_succ hn
    have hlt : lam < lopt := hlam ▸ apply_lt_of_lt_minRestarts hklt
    rw [algLossLoop_def, dite_eq_left hlt]
    have hstep : step (k + 1) lam = R (k + 1) := by
      rw [hlam]
      exact hinv k le_rfl
    have hsub : minRestarts R lopt - (k + 1) = d := by omega
    rw [ih (step (k + 1) lam) (fe + step (k + 1) lam) (k + 1) _ hstep hklt hsub]
    rw [hstep, add_assoc]
    congr 1
    have hlt' : k + 1 < minRestarts R lopt + 1 := Nat.succ_lt_succ hklt
    rw [← Finset.sum_eq_sum_Ico_succ_bot hlt']

/-- Iterative calculation of the reduced loss function: initializes
`(lam, fe, k) := (R 0, R 0, 0)`, repeatedly updates `k := k + 1`, `lam := R k`, `fe := fe + lam`
while `lam < lopt`, and returns `fe - lopt`. -/
noncomputable def algLoss (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m) : ℝ :=
  (algLossLoop R hR (fun k _ ↦ R k) (R 0) (R 0) 0 (fun _ _ ↦ rfl) rfl (Nat.zero_le _) : ℝ) -
    (lopt : ℝ)

theorem algLoss_def (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m) :
    algLoss R hR =
      (algLossLoop R hR (fun k _ ↦ R k) (R 0) (R 0) 0 (fun _ _ ↦ rfl) rfl (Nat.zero_le _) : ℝ) -
        (lopt : ℝ) := by
  rfl

/-- Equivalence between the iterative numerical loss algorithm `algLoss` and the closed-form sum
definition `loss`. -/
theorem algLoss_eq_loss (R : ℕ → ℕ) {lopt : ℕ} (hR : ∃ m, lopt ≤ R m) :
    algLoss R hR = loss R lopt := by
  rw [algLoss_def, loss_def, algLossLoop_eq_add_sum]
  congr 1
  have h0 : 0 < minRestarts R lopt + 1 := Nat.succ_pos _
  have hsum :
      R 0 + ∑ j ∈ Finset.Ico 1 (minRestarts R lopt + 1), R j =
        ∑ j ∈ Finset.range (minRestarts R lopt + 1), R j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0]
  exact_mod_cast hsum

/-- Step-rule compatibility for $\mathcal{R}^+$: updating via $r(\lambda) = \lambda + \nu$ agrees
with `algLoss` on `seqPlus lam0 nu`. -/
theorem algLossLoop_seqPlus_eq {lam0 nu lopt : ℕ} (hnu : 0 < nu) :
    (algLossLoop (seqPlus lam0 nu) (exists_le_seqPlus hnu lopt) (fun _ lam ↦ lam + nu)
      lam0 lam0 0 (fun j _ ↦ (seqPlus_succ lam0 nu j).symm)
      (seqPlus_zero lam0 nu).symm (Nat.zero_le _) : ℝ) - (lopt : ℝ) =
      lossPlus lam0 nu lopt := by
  rw [lossPlus_def, ← algLoss_eq_loss (seqPlus lam0 nu) (exists_le_seqPlus hnu lopt),
    algLoss_def, algLossLoop_eq_add_sum, algLossLoop_eq_add_sum, seqPlus_zero]

/-- Step-rule compatibility for $\mathcal{R}^*$: updating via $r(\lambda) = \lceil \lambda \rho
\rceil$ agrees with `algLoss` on `seqStar lam0 rho`. -/
theorem algLossLoop_seqStar_eq {lam0 : ℕ} {rho : ℝ} (hlam0 : 0 < lam0) (hrho : 1 < rho)
    (lopt : ℕ) :
    (algLossLoop (seqStar lam0 rho) (exists_le_seqStar hlam0 hrho lopt)
      (fun _ lam ↦ ⌈(lam : ℝ) * rho⌉₊)
      lam0 lam0 0 (fun j _ ↦ (seqStar_succ lam0 rho j).symm)
      (seqStar_zero lam0 rho).symm (Nat.zero_le _) : ℝ) - (lopt : ℝ) =
      lossStar lam0 rho lopt := by
  rw [lossStar_def, ← algLoss_eq_loss (seqStar lam0 rho) (exists_le_seqStar hlam0 hrho lopt),
    algLoss_def, algLossLoop_eq_add_sum, algLossLoop_eq_add_sum, seqStar_zero]

/-! ### Relative loss and asymptotic optimality framework -/

/-- Relative loss function $\ell(\hat{\lambda}) = \mathcal{L}(\hat{\lambda}) / \hat{\lambda}$ of a
restart strategy `R`. -/
noncomputable def relLoss (R : ℕ → ℕ) (lopt : ℕ) : ℝ :=
  loss R lopt / (lopt : ℝ)

theorem relLoss_def (R : ℕ → ℕ) (lopt : ℕ) :
    relLoss R lopt = loss R lopt / (lopt : ℝ) := by rfl

/-- Whenever `lopt` is reachable by `R`, the relative loss `relLoss R lopt` is nonnegative. -/
theorem relLoss_nonneg {R : ℕ → ℕ} {lopt : ℕ} (h : ∃ k, lopt ≤ R k) :
    0 ≤ relLoss R lopt :=
  div_nonneg (loss_nonneg h) (Nat.cast_nonneg _)

/-- Relative loss function $\ell^+(\hat{\lambda}, \nu)$ of the additive restart strategy
$\mathcal{R}^+$. -/
noncomputable def relLossPlus (lam0 nu lopt : ℕ) : ℝ :=
  relLoss (seqPlus lam0 nu) lopt

theorem relLossPlus_def (lam0 nu lopt : ℕ) :
    relLossPlus lam0 nu lopt = relLoss (seqPlus lam0 nu) lopt := by rfl

/-- Relative loss function $\ell^\times(\hat{\lambda}, \rho)$ of the direct multiplicative restart
strategy $\mathcal{R}^\times$. -/
noncomputable def relLossTimes (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  relLoss (seqTimes lam0 rho) lopt

theorem relLossTimes_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossTimes lam0 rho lopt = relLoss (seqTimes lam0 rho) lopt := by rfl

/-- Relative loss function $\ell^*(\hat{\lambda}, \rho)$ of the iteratively rounded multiplicative
restart strategy $\mathcal{R}^*$. -/
noncomputable def relLossStar (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) : ℝ :=
  relLoss (seqStar lam0 rho) lopt

theorem relLossStar_def (lam0 : ℕ) (rho : ℝ) (lopt : ℕ) :
    relLossStar lam0 rho lopt = relLoss (seqStar lam0 rho) lopt := by rfl

/-- Relative loss function $\ell^\#(\hat{\lambda}, \alpha)$ of the power-law restart strategy
$\mathcal{R}^\#$. -/
noncomputable def relLossPow (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) : ℝ :=
  relLoss (seqPow lam0 alpha) lopt

theorem relLossPow_def (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) :
    relLossPow lam0 alpha lopt = relLoss (seqPow lam0 alpha) lopt := by rfl

/-- A real number `B` is an asymptotic upper bound of the relative loss of `R` if there exists an
upper bound function `ellUp` on `{lopt | R 0 ≤ lopt}` converging to `B` as `lopt → ∞`. -/
def IsAsymptoticUpperBound (R : ℕ → ℕ) (B : ℝ) : Prop :=
  ∃ ellUp : ℕ → ℝ,
    (∀ lopt, R 0 ≤ lopt → relLoss R lopt ≤ ellUp lopt) ∧
      Filter.Tendsto ellUp Filter.atTop (nhds B)

theorem isAsymptoticUpperBound_def (R : ℕ → ℕ) (B : ℝ) :
    IsAsymptoticUpperBound R B =
      (∃ ellUp : ℕ → ℝ,
        (∀ lopt, R 0 ≤ lopt → relLoss R lopt ≤ ellUp lopt) ∧
          Filter.Tendsto ellUp Filter.atTop (nhds B)) := by rfl

@[simp, grind =]
theorem isAsymptoticUpperBound_iff {R : ℕ → ℕ} {B : ℝ} :
    IsAsymptoticUpperBound R B ↔
      ∃ ellUp : ℕ → ℝ,
        (∀ lopt, R 0 ≤ lopt → relLoss R lopt ≤ ellUp lopt) ∧
          Filter.Tendsto ellUp Filter.atTop (nhds B) := by rfl

/-- `B` is the tight (least) asymptotic upper bound of the relative loss of `R`. -/
def IsTightAsymptoticUpperBound (R : ℕ → ℕ) (B : ℝ) : Prop :=
  IsLeast {B' : ℝ | IsAsymptoticUpperBound R B'} B

theorem isTightAsymptoticUpperBound_def (R : ℕ → ℕ) (B : ℝ) :
    IsTightAsymptoticUpperBound R B = IsLeast {B' : ℝ | IsAsymptoticUpperBound R B'} B := by rfl

@[simp, grind =]
theorem isTightAsymptoticUpperBound_iff {R : ℕ → ℕ} {B : ℝ} :
    IsTightAsymptoticUpperBound R B ↔ IsLeast {B' : ℝ | IsAsymptoticUpperBound R B'} B := by rfl

/-- A restart strategy `R` is bounded if its relative loss admits a finite asymptotic upper
bound. -/
def IsBoundedRS (R : ℕ → ℕ) : Prop :=
  ∃ B : ℝ, IsAsymptoticUpperBound R B

theorem isBoundedRS_def (R : ℕ → ℕ) :
    IsBoundedRS R = (∃ B : ℝ, IsAsymptoticUpperBound R B) := by rfl

/-- A restart strategy `R` is bounded if and only if its relative loss is uniformly bounded above
for all `lopt ≥ R 0`. -/
theorem isBoundedRS_iff_bddAbove {R : ℕ → ℕ} :
    IsBoundedRS R ↔ ∃ M : ℝ, ∀ lopt, R 0 ≤ lopt → relLoss R lopt ≤ M := by
  constructor
  · rintro ⟨B, ellUp, hle, htend⟩
    have hev : ∀ᶠ n in Filter.atTop, ellUp n < B + 1 :=
      htend.eventually (gt_mem_nhds (lt_add_one B))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let S : Finset ℝ := (Finset.range (N + 1)).image ellUp
    refine ⟨max (B + 1) (S.sup' ⟨ellUp 0, Finset.mem_image_of_mem _ (by simp)⟩ id),
      fun lopt hlopt ↦ (hle lopt hlopt).trans ?_⟩
    by_cases hlt : lopt < N + 1
    · exact le_trans
        (Finset.le_sup' id (Finset.mem_image_of_mem ellUp (Finset.mem_range.mpr hlt)))
        (le_max_right _ _)
    · have hge : N ≤ lopt := by omega
      exact (hN lopt hge).le.trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun _ ↦ M, hM, tendsto_const_nhds⟩

/-- A restart strategy `R` is unbounded if no finite asymptotic upper bound exists for its relative
loss. -/
def IsUnboundedRS (R : ℕ → ℕ) : Prop :=
  ¬ IsBoundedRS R

theorem isUnboundedRS_def (R : ℕ → ℕ) :
    IsUnboundedRS R = ¬ IsBoundedRS R := by rfl

@[simp, grind =]
theorem isUnboundedRS_iff {R : ℕ → ℕ} :
    IsUnboundedRS R ↔ ¬ IsBoundedRS R := by rfl

/-- A real number `B` is an asymptotic lower bound of the relative loss of `R` if there exists a
lower bound function `ellLow` on `{lopt | R 0 ≤ lopt}` converging to `B` as `lopt → ∞`. -/
def IsAsymptoticLowerBound (R : ℕ → ℕ) (B : ℝ) : Prop :=
  ∃ ellLow : ℕ → ℝ,
    (∀ lopt, R 0 ≤ lopt → ellLow lopt ≤ relLoss R lopt) ∧
      Filter.Tendsto ellLow Filter.atTop (nhds B)

theorem isAsymptoticLowerBound_def (R : ℕ → ℕ) (B : ℝ) :
    IsAsymptoticLowerBound R B =
      (∃ ellLow : ℕ → ℝ,
        (∀ lopt, R 0 ≤ lopt → ellLow lopt ≤ relLoss R lopt) ∧
          Filter.Tendsto ellLow Filter.atTop (nhds B)) := by rfl

@[simp, grind =]
theorem isAsymptoticLowerBound_iff {R : ℕ → ℕ} {B : ℝ} :
    IsAsymptoticLowerBound R B ↔
      ∃ ellLow : ℕ → ℝ,
        (∀ lopt, R 0 ≤ lopt → ellLow lopt ≤ relLoss R lopt) ∧
          Filter.Tendsto ellLow Filter.atTop (nhds B) := by rfl

/-- `B` is the tight (greatest) asymptotic lower bound of the relative loss of `R`. -/
def IsTightAsymptoticLowerBound (R : ℕ → ℕ) (B : ℝ) : Prop :=
  IsGreatest {B' : ℝ | IsAsymptoticLowerBound R B'} B

theorem isTightAsymptoticLowerBound_def (R : ℕ → ℕ) (B : ℝ) :
    IsTightAsymptoticLowerBound R B = IsGreatest {B' : ℝ | IsAsymptoticLowerBound R B'} B := by rfl

@[simp, grind =]
theorem isTightAsymptoticLowerBound_iff {R : ℕ → ℕ} {B : ℝ} :
    IsTightAsymptoticLowerBound R B ↔ IsGreatest {B' : ℝ | IsAsymptoticLowerBound R B'} B := by rfl

/-- A restart strategy `R` is strictly unbounded if its relative loss admits an asymptotic lower
bound tending to $+\infty$. -/
def IsStrictlyUnboundedRS (R : ℕ → ℕ) : Prop :=
  ∃ ellLow : ℕ → ℝ,
    (∀ lopt, R 0 ≤ lopt → ellLow lopt ≤ relLoss R lopt) ∧
      Filter.Tendsto ellLow Filter.atTop Filter.atTop

theorem isStrictlyUnboundedRS_def (R : ℕ → ℕ) :
    IsStrictlyUnboundedRS R =
      (∃ ellLow : ℕ → ℝ,
        (∀ lopt, R 0 ≤ lopt → ellLow lopt ≤ relLoss R lopt) ∧
          Filter.Tendsto ellLow Filter.atTop Filter.atTop) := by rfl

/-- A restart strategy `R` is strictly unbounded if and only if its relative loss tends to $+\infty$
as `lopt → ∞`. -/
theorem isStrictlyUnboundedRS_iff_tendsto_atTop {R : ℕ → ℕ} :
    IsStrictlyUnboundedRS R ↔ Filter.Tendsto (relLoss R) Filter.atTop Filter.atTop := by
  constructor
  · rintro ⟨ellLow, hle, htend⟩
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend
    filter_upwards [Filter.eventually_ge_atTop (R 0)] with lopt hlopt
    exact hle lopt hlopt
  · intro htend
    exact ⟨relLoss R, fun _ _ ↦ le_rfl, htend⟩

/-- Parameter `pHat` with tight asymptotic upper bound `bHat` is an optimal restart parameter for
the parameterized strategy family `S : P → ℕ → ℕ` if every strategy in `S` is bounded, `bHat` is
the tight asymptotic upper bound of `S pHat`, and `bHat ≤ B` for every asymptotic upper bound `B`
of every `S p`. -/
def IsOptimalRestartParam {P : Type*} (S : P → ℕ → ℕ) (pHat : P) (bHat : ℝ) : Prop :=
  (∀ p : P, IsBoundedRS (S p)) ∧
    IsTightAsymptoticUpperBound (S pHat) bHat ∧
    ∀ (p : P) (B : ℝ), IsAsymptoticUpperBound (S p) B → bHat ≤ B

theorem isOptimalRestartParam_def {P : Type*} (S : P → ℕ → ℕ) (pHat : P) (bHat : ℝ) :
    IsOptimalRestartParam S pHat bHat =
      ((∀ p : P, IsBoundedRS (S p)) ∧
        IsTightAsymptoticUpperBound (S pHat) bHat ∧
        ∀ (p : P) (B : ℝ), IsAsymptoticUpperBound (S p) B → bHat ≤ B) := by rfl

/-- A parameterized family of restart strategies `S : P → ℕ → ℕ` is asymptotically optimal if it
admits an optimal restart parameter `pHat` and minimal tight asymptotic upper bound `bHat`. -/
def IsAsymptoticallyOptimalFamily {P : Type*} (S : P → ℕ → ℕ) : Prop :=
  ∃ pHat bHat, IsOptimalRestartParam S pHat bHat

theorem isAsymptoticallyOptimalFamily_def {P : Type*} (S : P → ℕ → ℕ) :
    IsAsymptoticallyOptimalFamily S = (∃ pHat bHat, IsOptimalRestartParam S pHat bHat) := by rfl

/-- Parameter `pHat` with tight asymptotic lower bound `bHat` minimizes the tight asymptotic lower
bound across the parameterized strategy family `S : P → ℕ → ℕ`. -/
def IsOptimalLowerRestartParam {P : Type*} (S : P → ℕ → ℕ) (pHat : P) (bHat : ℝ) : Prop :=
  IsTightAsymptoticLowerBound (S pHat) bHat ∧
    ∀ (p : P) (B : ℝ), IsTightAsymptoticLowerBound (S p) B → bHat ≤ B

theorem isOptimalLowerRestartParam_def {P : Type*} (S : P → ℕ → ℕ) (pHat : P) (bHat : ℝ) :
    IsOptimalLowerRestartParam S pHat bHat =
      (IsTightAsymptoticLowerBound (S pHat) bHat ∧
        ∀ (p : P) (B : ℝ), IsTightAsymptoticLowerBound (S p) B → bHat ≤ B) := by rfl

/-- Strict unboundedness of a restart strategy implies unboundedness. -/
theorem IsStrictlyUnboundedRS.isUnboundedRS {R : ℕ → ℕ} (h : IsStrictlyUnboundedRS R) :
    IsUnboundedRS R := by
  rw [isUnboundedRS_iff, isBoundedRS_iff_bddAbove]
  rintro ⟨M, hM⟩
  have htend := isStrictlyUnboundedRS_iff_tendsto_atTop.mp h
  have hev : ∀ᶠ lopt in Filter.atTop, M + 1 ≤ relLoss R lopt :=
    htend.eventually_ge_atTop (M + 1)
  have hev0 : ∀ᶠ lopt in Filter.atTop, R 0 ≤ lopt := Filter.eventually_ge_atTop (R 0)
  obtain ⟨lopt, hlopt1, hlopt0⟩ := (hev.and hev0).exists
  linarith [hM lopt hlopt0]

/-- Strict unboundedness is strictly stronger than unboundedness: there exists a positive, strictly
increasing restart strategy ($R_k = 2^{k^2}$) that is unbounded yet not strictly unbounded. -/
theorem exists_strictMono_isUnboundedRS_and_not_isStrictlyUnboundedRS :
    ∃ R : ℕ → ℕ, 0 < R 0 ∧ StrictMono R ∧ IsUnboundedRS R ∧ ¬ IsStrictlyUnboundedRS R := by
  let R : ℕ → ℕ := fun k ↦ 2 ^ (k ^ 2)
  have hR0_eq : R 0 = 1 := by simp [R]
  have hR0 : 0 < R 0 := by omega
  have hStrict : StrictMono R := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp [R]
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    calc
      k ^ 2 < k ^ 2 + 2 * k + 1 := by omega
      _ = (k + 1) ^ 2 := by ring
  refine ⟨R, hR0, hStrict, ?_, ?_⟩
  · -- Unboundedness: along `lopt = R k + 1` (`k ≥ 1`), `relLoss R (R k + 1) ≥ k`.
    rw [isUnboundedRS_iff, isBoundedRS_iff_bddAbove]
    rintro ⟨M, hM⟩
    obtain ⟨k, hkM⟩ := exists_nat_gt (max M 1 + 2)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < k := lt_of_le_of_lt (by linarith [le_max_right M 1]) hkM
      exact_mod_cast this.le
    let lopt := R k + 1
    have hlopt0 : R 0 ≤ lopt := by
      rw [hR0_eq]
      exact Nat.le_add_left 1 (R k)
    have hloss : ((R (k + 1) : ℝ) - (lopt : ℝ)) ≤ loss R lopt := by
      rw [loss_add_one_of_strictMono hStrict k]
      have hsum : (R (k + 1) : ℝ) ≤ ∑ j ∈ Finset.range (k + 2), (R j : ℝ) := by
        rw [Finset.sum_range_succ]
        have hnn : (0 : ℝ) ≤ ∑ x ∈ Finset.range (k + 1), (R x : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      dsimp [lopt]
      push_cast
      linarith
    have hRk_ge : 2 ≤ R k := by
      have : R 1 ≤ R k := hStrict.monotone hk1
      simpa [R] using this
    have hRk1_eq : R (k + 1) = R k * 2 ^ (2 * k + 1) := by
      dsimp [R]
      rw [← pow_add]
      congr 1
      ring
    have hpow_ge : 2 * (k + 1) ≤ 2 ^ (2 * k + 1) := by
      have hbin : k + 1 ≤ 2 ^ (2 * k) := by
        calc
          k + 1 ≤ 2 * k := by omega
          _ ≤ 2 ^ (2 * k) := (Nat.lt_two_pow_self (n := 2 * k)).le
      calc
        2 * (k + 1) ≤ 2 * 2 ^ (2 * k) := Nat.mul_le_mul_left 2 hbin
        _ = 2 ^ (2 * k + 1) := by rw [pow_succ']
    have hlopt_le : lopt ≤ 2 * R k := by
      dsimp [lopt]
      omega
    have hRk1_mul : (k + 1) * lopt ≤ R (k + 1) := by
      calc
        (k + 1) * lopt ≤ (k + 1) * (2 * R k) := Nat.mul_le_mul_left (k + 1) hlopt_le
        _ = R k * (2 * (k + 1)) := by ring
        _ ≤ R k * 2 ^ (2 * k + 1) := Nat.mul_le_mul_left (R k) hpow_ge
        _ = R (k + 1) := hRk1_eq.symm
    have hrel_ge : (k : ℝ) ≤ relLoss R lopt := by
      rw [relLoss_def, le_div_iff₀ (by positivity : (0 : ℝ) < lopt)]
      have hcast : ((k : ℝ) + 1) * (lopt : ℝ) ≤ (R (k + 1) : ℝ) := by exact_mod_cast hRk1_mul
      linarith
    have hleM := hM lopt hlopt0
    have : M < (k : ℝ) := lt_of_le_of_lt (by linarith [le_max_left M 1]) hkM
    linarith
  · -- Not strictly unbounded: along `lopt = R k` (`k ≥ 1`), `relLoss R (R k) ≤ 1`.
    rw [isStrictlyUnboundedRS_iff_tendsto_atTop]
    intro htend
    have hev : ∀ᶠ n in Filter.atTop, (2 : ℝ) ≤ relLoss R n := htend.eventually_ge_atTop 2
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨k, hkN⟩ := (hStrict.tendsto_atTop.eventually_ge_atTop N).exists
    let m := max k 1
    have hm1 : 1 ≤ m := le_max_right k 1
    have hRmN : N ≤ R m := hkN.trans (hStrict.monotone (le_max_left k 1))
    have hloss_le : loss R (R m) ≤ (m : ℝ) * (R (m - 1) : ℝ) := by
      rw [loss_apply_of_strictMono hStrict m]
      calc
        ∑ j ∈ Finset.range m, (R j : ℝ)
          ≤ ∑ _j ∈ Finset.range m, (R (m - 1) : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            exact_mod_cast hStrict.monotone hjm
        _ = (m : ℝ) * (R (m - 1) : ℝ) := by simp
    have hm_pow : m * R (m - 1) ≤ R m := by
      dsimp [R]
      rw [← Nat.sub_add_cancel hm1]
      set n := m - 1
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsq, pow_add, mul_comm (n + 1)]
      refine Nat.mul_le_mul_left (2 ^ (n ^ 2)) ?_
      calc
        n + 1 ≤ 2 * n + 1 := by omega
        _ ≤ 2 ^ (2 * n + 1) := (Nat.lt_two_pow_self (n := 2 * n + 1)).le
    have hRm_pos : (0 : ℝ) < R m :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hR0 (hStrict.monotone (Nat.zero_le m)))
    have hrel_le_one : relLoss R (R m) ≤ 1 := by
      rw [relLoss_def, div_le_one hRm_pos]
      have hcast : (m : ℝ) * (R (m - 1) : ℝ) ≤ (R m : ℝ) := by exact_mod_cast hm_pow
      linarith
    have hge2 : (2 : ℝ) ≤ relLoss R (R m) := hN (R m) hRmN
    linarith

end Papers.arxiv_2501_10173

end
