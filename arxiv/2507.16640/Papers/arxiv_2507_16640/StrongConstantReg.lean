module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_16640.StrongMonotone

/-!
# Iteration-Complexity of `IneIREG` Under Strong Monotonicity and Constant Regularization

This module formalizes the iteration-complexity analysis of the inertial iteratively regularized
extragradient algorithm (`IneIREG`) when the upper-level operator $H$ is $\mu$-strongly monotone
and the regularization parameter is constant ($\eta_k = \eta > 0$):

1. **Constant regularization regime and uniform contraction factor $\beta$**
   (`IsStrongConstantReg`, `ineIregConstBeta`, `ineIregConstBeta_le_ineIregBeta`,
   `ineIregStrongLambdaSum_bounds_of_constantReg`): proves $\beta \in (0, 1)$,
   $\beta \le \beta_k$, $p_k \ge (1 - \beta)^{-(k+1)}$, and exponential growth of $\Lambda_k$.
2. **Optimality rates and logarithmic iteration-complexity**
   (`ineIregStrong_optimality_bounds_of_constantReg`,
   `ineIregStrong_optimality_bounds_of_constantReg_of_alpha_eq_zero`,
   `sum_ineIregPPrev_mul_delta_le`, `ineIregStrong_optimality_rate_of_constantReg`,
   `ineIregStrong_optimality_complexity_of_constantReg`): proves linear convergence for
   $\alpha_k = 0$, $\sum_{j=0}^{k-1} p_{j-1} \delta_j \le 2 k \, \mathrm{diam}(X)^2$, the rate
   $(k + 1)(1 - \beta)^k \mathrm{diam}(X)^2 / (\underline{\lambda} \eta)$, and logarithmic
   $\varepsilon$-optimality complexity.
3. **Feasibility rates and joint optimality-feasibility iteration-complexity**
   (`ineIregStrong_feasibility_bounds_of_constantReg`,
   `ineIregStrong_feasibility_rate_of_constantReg`,
   `ineIregStrong_feasibility_complexity_of_constantReg`,
   `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg`,
   `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg`): proves feasibility gap rates,
   $\varepsilon$-feasibility under $\eta = \varepsilon / (2 \mathcal{D}_0)$, and joint optimality,
   feasibility, and weak-sharpness lower bounds.

## Main declarations

- `IsStrongConstantReg`, `ineIregConstBeta`, `ineIregConstBeta_mem_Ioo`,
  `ineIregConstBeta_le_ineIregBeta`, `one_div_one_sub_constBeta_pow_le_ineIregP`,
  `ineIregStrongLambdaSum_bounds_of_constantReg`.
- `ineIregStrong_optimality_bounds_of_constantReg`,
  `ineIregStrong_optimality_bounds_of_constantReg_of_alpha_eq_zero`,
  `sum_ineIregPPrev_mul_delta_le`, `ineIregStrong_optimality_rate_of_constantReg`,
  `ineIregStrong_optimality_complexity_of_constantReg`.
- `ineIregStrong_feasibility_bounds_of_constantReg`,
  `ineIregStrong_feasibility_rate_of_constantReg`,
  `ineIregStrong_feasibility_complexity_of_constantReg`,
  `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg`,
  `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{subsec:str}`, `\label{assu:botelho}` (`\label{assu:botelho.seg}`,
  `\label{assu:botelho.ter}`), `\label{eq:def.beta}`: `IsStrongConstantReg`, `ineIregConstBeta`,
  `ineIregConstBeta_mem_Ioo`, `ineIregConstBeta_le_ineIregBeta`.
- `\label{lem:raman}` (`\label{eq:belchior}`): `one_div_one_sub_constBeta_pow_le_ineIregP`,
  `ineIregStrongLambdaSum_bounds_of_constantReg`.
- `\label{pro:optstr02}` (`\label{eq:natura}`), `\label{cor:optstr02b}` (`\label{eq:peterlax}`):
  `ineIregStrong_optimality_bounds_of_constantReg`,
  `ineIregStrong_optimality_bounds_of_constantReg_of_alpha_eq_zero`.
- `\label{lem:kaizen}` (`\label{eq:kaizen}`), `\label{cor:optstr02}` (`\label{eq:naturab}`),
  `\label{cor:optstr03}` (`\label{eq:logdx}`, `\label{eq:optdx}`):
  `sum_ineIregPPrev_mul_delta_le`, `ineIregStrong_optimality_rate_of_constantReg`,
  `ineIregStrong_optimality_complexity_of_constantReg`.
- `\label{pro:feasstr02}` (`\label{eq:gilmour}`), `\label{cor:feasstr02}` (`\label{eq:james}`),
  `\label{cor:feasstr03}` (`\label{eq:niver}`, `\label{eq:shor}`):
  `ineIregStrong_feasibility_bounds_of_constantReg`,
  `ineIregStrong_feasibility_rate_of_constantReg`,
  `ineIregStrong_feasibility_complexity_of_constantReg`.
- `\label{the:ejinho}` (`\label{eq:niver02}`, `\label{eq:bertsekas}`, `\label{eq:bertsekas02}`):
  `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg`,
  `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Constant regularization regime, contraction rate $\beta$, and $\Lambda_k$ bounds -/

section ConstantRegime

/-- Constant regularization and bounded stepsize regime for `IneIREG` under strong monotonicity:
$\eta_k = \eta > 0$ and $\lambda_k \in [\underline{\lambda}, \overline{\lambda}]$ with
$0 < \underline{\lambda} \le \overline{\lambda} < 1 / (L_F + \eta L_H)$. -/
def IsStrongConstantReg (L_F L_H : ℝ) (lam η : ℕ → ℝ) (lamLow lamHigh ηConst : ℝ) : Prop :=
  0 < ηConst ∧ (∀ k, η k = ηConst) ∧ 0 < lamLow ∧ lamLow ≤ lamHigh ∧
  lamHigh < 1 / (L_F + ηConst * L_H) ∧ ∀ k, lam k ∈ Icc lamLow lamHigh
/-- Definitional equality for `IsStrongConstantReg`. -/
theorem isStrongConstantReg_def (L_F L_H : ℝ) (lam η : ℕ → ℝ) (lamLow lamHigh ηConst : ℝ) :
    IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst =
      (0 < ηConst ∧ (∀ k, η k = ηConst) ∧ 0 < lamLow ∧ lamLow ≤ lamHigh ∧
      lamHigh < 1 / (L_F + ηConst * L_H) ∧ ∀ k, lam k ∈ Icc lamLow lamHigh) := by rfl
/-- Logical characterization of `IsStrongConstantReg`. -/
@[simp, grind =]
theorem isStrongConstantReg_iff {L_F L_H : ℝ} {lam η : ℕ → ℝ} {lamLow lamHigh ηConst : ℝ} :
    IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst ↔
      0 < ηConst ∧ (∀ k, η k = ηConst) ∧ 0 < lamLow ∧ lamLow ≤ lamHigh ∧
      lamHigh < 1 / (L_F + ηConst * L_H) ∧ ∀ k, lam k ∈ Icc lamLow lamHigh := Iff.rfl

namespace IsStrongConstantReg

variable {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {lamLow lamHigh ηConst : ℝ}

/-- Positivity `0 < ηConst` of the constant regularization parameter. -/
theorem etaConst_pos (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) :
    0 < ηConst := h.1
/-- Constant regularization identity `η k = ηConst`. -/
theorem eta_eq (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    η k = ηConst := h.2.1 k
/-- Positivity `0 < lamLow` of the stepsize lower bound. -/
theorem lamLow_pos (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) :
    0 < lamLow := h.2.2.1
/-- Ordering `lamLow ≤ lamHigh` of the stepsize interval endpoints. -/
theorem lamLow_le_lamHigh (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) :
    lamLow ≤ lamHigh := h.2.2.2.1
/-- Strict upper stepsize bound `lamHigh < 1 / (L_F + ηConst * L_H)`. -/
theorem lamHigh_lt (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) :
    lamHigh < 1 / (L_F + ηConst * L_H) := h.2.2.2.2.1
/-- Interval membership `lam k ∈ Icc lamLow lamHigh`. -/
theorem lam_mem_Icc (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    lam k ∈ Icc lamLow lamHigh := h.2.2.2.2.2 k
/-- Pointwise lower stepsize bound `lamLow ≤ lam k`. -/
theorem lam_ge (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    lamLow ≤ lam k := (h.lam_mem_Icc k).1
/-- Pointwise upper stepsize bound `lam k ≤ lamHigh`. -/
theorem lam_le (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    lam k ≤ lamHigh := (h.lam_mem_Icc k).2
/-- Pointwise positivity `0 < η k` under `IsStrongConstantReg`. -/
theorem eta_pos (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    0 < η k := by rw [h.eta_eq k]; exact h.etaConst_pos
/-- A constant regularization sequence `η` is automatically nonincreasing (`Antitone`). -/
theorem antitone_eta (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) :
    Antitone η := fun i j _ ↦ by rw [h.eta_eq i, h.eta_eq j]
/-- Constant Lipschitz modulus `ineIregLipConst L_F L_H η k = L_F + ηConst * L_H`. -/
theorem lipConst_eq (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    ineIregLipConst L_F L_H η k = L_F + ηConst * L_H := by rw [ineIregLipConst_def, h.eta_eq k]
/-- `IsStrongConstantReg` implies $0 < \lambda_k < 1 / L_k$ for all $k \ge 0$. -/
theorem lam_pos_and_lt (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k := by
  rw [h.lipConst_eq k]
  exact ⟨h.lamLow_pos.trans_le (h.lam_ge k), (h.lam_le k).trans_lt h.lamHigh_lt⟩
/-- Any non-inertial sequence $\alpha_k = 0$ under `IsStrongConstantReg` satisfies
`IsStrongMonotoneSchedule`. -/
theorem isStrongMonotoneSchedule_of_alpha_eq_zero
    (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hα : ∀ k, α k = 0) :
    IsStrongMonotoneSchedule L_F L_H μ α lam η :=
  Papers.arxiv_2507_16640.isStrongMonotoneSchedule_of_alpha_eq_zero hα h.eta_pos
    h.lam_pos_and_lt

end IsStrongConstantReg

/-- Uniform contraction factor
$\beta = ((1 - \overline{\lambda}^2 (L_F + \eta L_H)^2)^{-1} +
(2 \underline{\lambda} \eta \mu)^{-1})^{-1}$ for constant regularization. -/
noncomputable def ineIregConstBeta (L_F L_H μ lamLow lamHigh ηConst : ℝ) : ℝ :=
  (1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ))⁻¹
/-- Explicit formula for `ineIregConstBeta`. -/
theorem ineIregConstBeta_def (L_F L_H μ lamLow lamHigh ηConst : ℝ) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst =
      (1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ))⁻¹ := by
  rfl
/-- Evaluation simp lemma for `ineIregConstBeta`. -/
@[simp, grind =]
theorem ineIregConstBeta_apply (L_F L_H μ lamLow lamHigh ηConst : ℝ) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst =
      (1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ))⁻¹ := by
  rfl

section ConstBetaProps

variable {L_F L_H μ lamLow lamHigh ηConst : ℝ} {lam η : ℕ → ℝ}

/-- Positivity $0 < 1 - \overline{\lambda}^2 (L_F + \eta L_H)^2$ for
$0 \le \overline{\lambda} < 1 / (L_F + \eta L_H)$ with $L_F, L_H, \eta > 0$. -/
theorem one_sub_lamHigh_sq_mul_lip_sq_pos (hLF : 0 < L_F) (hLH : 0 < L_H) (hη : 0 < ηConst)
    (hlam_nonneg : 0 ≤ lamHigh) (hlam_lt : lamHigh < 1 / (L_F + ηConst * L_H)) :
    0 < 1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2 := by
  have hL : 0 < L_F + ηConst * L_H := by positivity
  have hsq := pow_lt_pow_left₀ ((lt_div_iff₀ hL).mp hlam_lt) (mul_nonneg hlam_nonneg hL.le)
    two_ne_zero
  nlinarith

/-- Strict upper bound $1 - \overline{\lambda}^2 (L_F + \eta L_H)^2 < 1$ for
$L_F, L_H, \eta, \overline{\lambda} > 0$. -/
theorem one_sub_lamHigh_sq_mul_lip_sq_lt_one (hLF : 0 < L_F) (hLH : 0 < L_H) (hη : 0 < ηConst)
    (hlam_pos : 0 < lamHigh) : 1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2 < 1 := by
  have : 0 < lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2 := by positivity
  linarith

/-- Harmonic-mean rational formula $\beta = \frac{a b}{a + b}$ with
$a = 1 - \overline{\lambda}^2 (L_F + \eta L_H)^2$ and $b = 2 \underline{\lambda} \eta \mu$. -/
theorem ineIregConstBeta_eq_mul_div_add (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hη : 0 < ηConst) (hlamLow : 0 < lamLow) (hle : lamLow ≤ lamHigh)
    (hlamHigh : lamHigh < 1 / (L_F + ηConst * L_H)) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst =
      (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) * (2 * lamLow * ηConst * μ) /
        ((1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 2 * lamLow * ηConst * μ) := by
  set a := 1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2; set b := 2 * lamLow * ηConst * μ
  have ha : 0 < a := one_sub_lamHigh_sq_mul_lip_sq_pos hLF hLH hη (hlamLow.le.trans hle) hlamHigh
  have hb : 0 < b := by positivity
  rw [ineIregConstBeta_def]; change (1 / a + 1 / b)⁻¹ = a * b / (a + b)
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring

/-- Positivity $0 < \beta$ for admissible constant regularization and stepsize bounds. -/
theorem ineIregConstBeta_pos (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < ηConst)
    (hlamLow : 0 < lamLow) (hle : lamLow ≤ lamHigh)
    (hlamHigh : lamHigh < 1 / (L_F + ηConst * L_H)) :
    0 < ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst := by
  have ha := one_sub_lamHigh_sq_mul_lip_sq_pos hLF hLH hη (hlamLow.le.trans hle) hlamHigh
  rw [ineIregConstBeta_eq_mul_div_add hLF hLH hμ hη hlamLow hle hlamHigh]; positivity

/-- Strict upper bound $\beta < 1$ for admissible constant regularization and stepsize bounds. -/
theorem ineIregConstBeta_lt_one (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < ηConst)
    (hlamLow : 0 < lamLow) (hle : lamLow ≤ lamHigh)
    (hlamHigh : lamHigh < 1 / (L_F + ηConst * L_H)) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst < 1 := by
  set a := 1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2; set b := 2 * lamLow * ηConst * μ
  have ha : 0 < a := one_sub_lamHigh_sq_mul_lip_sq_pos hLF hLH hη (hlamLow.le.trans hle) hlamHigh
  have ha1 : a < 1 := one_sub_lamHigh_sq_mul_lip_sq_lt_one hLF hLH hη (hlamLow.trans_le hle)
  have hb : 0 < b := by positivity
  rw [ineIregConstBeta_eq_mul_div_add hLF hLH hμ hη hlamLow hle hlamHigh]
  change a * b / (a + b) < 1; rw [div_lt_one (add_pos ha hb)]; nlinarith

/-- Open-interval membership $\beta \in (0, 1)$ for the constant contraction factor. -/
theorem ineIregConstBeta_mem_Ioo (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < ηConst)
    (hlamLow : 0 < lamLow) (hle : lamLow ≤ lamHigh)
    (hlamHigh : lamHigh < 1 / (L_F + ηConst * L_H)) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst ∈ Ioo 0 1 :=
  ⟨ineIregConstBeta_pos hLF hLH hμ hη hlamLow hle hlamHigh,
    ineIregConstBeta_lt_one hLF hLH hμ hη hlamLow hle hlamHigh⟩

/-- Open-interval membership $\beta \in (0, 1)$ directly from `IsStrongConstantReg`. -/
theorem IsStrongConstantReg.constBeta_mem_Ioo
    (h : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst)
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst ∈ Ioo 0 1 :=
  ineIregConstBeta_mem_Ioo hLF hLH hμ h.etaConst_pos h.lamLow_pos h.lamLow_le_lamHigh h.lamHigh_lt

/-- Uniform lower bound $\beta \le \beta_k$ for all $k \ge 0$ under `IsStrongConstantReg`. -/
theorem ineIregConstBeta_le_ineIregBeta (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst ≤ ineIregBeta L_F L_H μ lam η k := by
  set L := L_F + ηConst * L_H
  have hlamLow_pos := hreg.lamLow_pos; have hη_pos := hreg.etaConst_pos
  have ha_low := one_sub_lamHigh_sq_mul_lip_sq_pos hLF hLH hη_pos
    (hlamLow_pos.le.trans hreg.lamLow_le_lamHigh) hreg.lamHigh_lt
  have hlam_ge := hreg.lam_ge k; have hlam_pos : 0 < lam k := hlamLow_pos.trans_le hlam_ge
  have hsq_le : lam k ^ 2 * L ^ 2 ≤ lamHigh ^ 2 * L ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le (hreg.lam_le k) 2) (sq_nonneg L)
  have hterm1 : 1 / (1 - lam k ^ 2 * L ^ 2) ≤ 1 / (1 - lamHigh ^ 2 * L ^ 2) :=
    one_div_le_one_div_of_le ha_low (by linarith)
  have h2lam_le : 2 * lamLow * ηConst * μ ≤ 2 * lam k * ηConst * μ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hlam_ge]) hη_pos.le) hμ.le
  have hterm2 := one_div_le_one_div_of_le (by positivity) h2lam_le
  have hden_pos : 0 < 1 / (1 - lam k ^ 2 * L ^ 2) + 1 / (2 * lam k * ηConst * μ) := by
    have : 0 < 1 - lam k ^ 2 * L ^ 2 := by linarith
    positivity
  rw [ineIregConstBeta_def, ineIregBeta_def, hreg.lipConst_eq k, hreg.eta_eq k]
  exact inv_anti₀ hden_pos (add_le_add hterm1 hterm2)

/-- Exponential lower bound $(1 - \beta)^{-(k+1)} \le p_k$ for all $k \ge 0$ under
`IsStrongConstantReg`. -/
theorem one_div_one_sub_constBeta_pow_le_ineIregP (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (k : ℕ) :
    1 / (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ (k + 1) ≤
      ineIregP L_F L_H μ lam η k := by
  set β := ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst
  have h1β_nonneg : 0 ≤ 1 - β := (sub_pos.mpr (hreg.constBeta_mem_Ioo hLF hLH hμ).2).le
  have hprod_pos : ∀ n, 0 < ∏ i ∈ Finset.range n, (1 - ineIregBeta L_F L_H μ lam η i) := fun n ↦
    Finset.prod_pos fun i _ ↦ one_sub_ineIregBeta_pos hLF hLH hμ (hreg.eta_pos i)
      (hreg.lam_pos_and_lt i).1 (hreg.lam_pos_and_lt i).2
  have hprod_le : ∀ n, ∏ i ∈ Finset.range n, (1 - ineIregBeta L_F L_H μ lam η i) ≤
      (1 - β) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih
        (sub_le_sub_left (ineIregConstBeta_le_ineIregBeta hLF hLH hμ hreg n) 1)
        (one_sub_ineIregBeta_pos hLF hLH hμ (hreg.eta_pos n) (hreg.lam_pos_and_lt n).1
          (hreg.lam_pos_and_lt n).2).le (pow_nonneg h1β_nonneg n)
  rw [one_div, ineIregP_def]; exact inv_anti₀ (hprod_pos (k + 1)) (hprod_le (k + 1))

/-- Exponential lower bounds $\frac{\underline{\lambda} \eta}{(1 - \beta)^k} \le
\underline{\lambda} \eta \sum_{j=0}^{k-1} p_j \le \Lambda_k$ for all $k \ge 1$ under
`IsStrongConstantReg`. -/
theorem ineIregStrongLambdaSum_bounds_of_constantReg (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) {k : ℕ} (hk : 1 ≤ k) :
    lamLow * ηConst / (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k ≤
      lamLow * ηConst * ∑ j ∈ Finset.range k, ineIregP L_F L_H μ lam η j ∧
    lamLow * ηConst * ∑ j ∈ Finset.range k, ineIregP L_F L_H μ lam η j ≤
      ineIregStrongLambdaSum L_F L_H μ lam η k := by
  have hlamLow_pos := hreg.lamLow_pos; have hη_pos := hreg.etaConst_pos
  have hp_nonneg : ∀ j, 0 ≤ ineIregP L_F L_H μ lam η j := fun j ↦
    (ineIregP_pos_of_forall hLF hLH hμ hreg.eta_pos hreg.lam_pos_and_lt j).le
  refine ⟨?_, ?_⟩
  · have hlast : ineIregP L_F L_H μ lam η (k - 1) ≤
        ∑ j ∈ Finset.range k, ineIregP L_F L_H μ lam η j :=
      Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_range.mpr (by omega))
    have hpow := one_div_one_sub_constBeta_pow_le_ineIregP hLF hLH hμ hreg (k - 1)
    rw [show k - 1 + 1 = k by omega] at hpow; rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hpow.trans hlast) (by positivity)
  · rw [Finset.mul_sum, ineIregStrongLambdaSum_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hreg.eta_eq j]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hreg.lam_ge j) hη_pos.le) (hp_nonneg j)

end ConstBetaProps

end ConstantRegime

/-! ### Optimality and feasibility rates and logarithmic iteration-complexity -/

section ComplexityBounds

private theorem one_sub_pow_mul_le_of_ceil_inv_mul_log_le {β C δ : ℝ} {k : ℕ}
    (hβ : β ∈ Ioo 0 1) (hC : 0 < C) (hδ : 0 < δ)
    (hk_ceil : ⌈β⁻¹ * Real.log (C / δ)⌉ ≤ (k : ℤ)) : (1 - β) ^ k * C ≤ δ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hk_real : β⁻¹ * Real.log (C / δ) ≤ (k : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hk_ceil)
  have hlog_le : Real.log (C / δ) ≤ (k : ℝ) * β := by
    have := mul_le_mul_of_nonneg_left hk_real hβ.1.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.1.ne', one_mul, mul_comm] at this
  have hβ_le_log : β ≤ Real.log ((1 - β)⁻¹) := by
    have hlog1 := Real.log_le_log h1β (by linarith [Real.add_one_le_exp (-β)] :
      1 - β ≤ Real.exp (-β))
    rw [Real.log_exp] at hlog1; rw [Real.log_inv]; linarith
  have hlog_pow : Real.log (C / δ) ≤ Real.log (((1 - β) ^ k)⁻¹) := by
    calc Real.log (C / δ) ≤ (k : ℝ) * β := hlog_le
      _ ≤ (k : ℝ) * Real.log ((1 - β)⁻¹) :=
          mul_le_mul_of_nonneg_left hβ_le_log (Nat.cast_nonneg k)
      _ = Real.log (((1 - β)⁻¹) ^ k) := (Real.log_pow _ k).symm
      _ = Real.log (((1 - β) ^ k)⁻¹) := by rw [inv_pow]
  have hpow_pos : 0 < (1 - β) ^ k := pow_pos h1β k
  have hdiv_le := (div_le_iff₀ hδ).mp
    ((Real.log_le_log_iff (div_pos hC hδ) (inv_pos.mpr hpow_pos)).mp hlog_pow)
  have hmul := mul_le_mul_of_nonneg_left hdiv_le hpow_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {X Ω domF domH : Set E} {F H : E → E} {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
variable {lamLow lamHigh ηConst : ℝ} {x₀ : E} {k : ℕ}

/-- Optimality dual-gap bounds under $\mu$-strong monotonicity of $H$ and constant regularization
$\eta_k = \eta > 0$ for $k \ge 1$. -/
theorem ineIregStrong_optimality_bounds_of_constantReg
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k / (2 * lamLow * ηConst) *
        (Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
          ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j) := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_optimality_bounds hp hX_bdd hx₀ hμ hstrong hsched hk
  refine ⟨hlb, hub.trans ?_⟩
  have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  have h1β_pow : 0 < (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k :=
    pow_pos (sub_pos.mpr hβ.2) k
  have hlamLow_pos := hreg.lamLow_pos; have hη_pos := hreg.etaConst_pos
  obtain ⟨hb1, hb2⟩ := ineIregStrongLambdaSum_bounds_of_constantReg hp.LF_pos hp.LH_pos hμ hreg hk
  have hinv_le : 1 / ineIregStrongLambdaSum L_F L_H μ lam η k ≤
      (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k / (lamLow * ηConst) :=
    (one_div_le_one_div_of_le (by positivity) (hb1.trans hb2)).trans (by rw [one_div_div])
  have hnum_nonneg : 0 ≤ Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ineIregPPrev_pos hp.LF_pos hp.LH_pos hμ hsched j).le
        (ineIregDelta_nonneg (hsched.alpha_nonneg j)))
  exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq (by ring)

/-- Linear optimality dual-gap rate in the non-inertial case $\alpha_k = 0$ under constant
regularization for $k \ge 1$. -/
theorem ineIregStrong_optimality_bounds_of_constantReg_of_alpha_eq_zero
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hα : ∀ j, α j = 0)
    (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k *
        (Metric.diam X ^ 2 / (2 * lamLow * ηConst)) := by
  have hsched := hreg.isStrongMonotoneSchedule_of_alpha_eq_zero (μ := μ) hα
  obtain ⟨hlb, hub⟩ := ineIregStrong_optimality_bounds_of_constantReg hp hX_bdd hx₀ hμ hstrong
    hsched hreg hk
  refine ⟨hlb, hub.trans_eq ?_⟩
  have hsum_zero : ∑ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [ineIregDelta_of_alpha_eq_zero (hα j), mul_zero]
  rw [hsum_zero, add_zero]; ring

/-- Cumulative weighted inertial residual bound
$\sum_{j=0}^{k-1} p_{j-1} \delta_j \le 2 k \, \mathrm{diam}(X)^2$ under
`IsStrongMonotoneSchedule`. -/
theorem sum_ineIregPPrev_mul_delta_le (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X) (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j ≤
      2 * (k : ℝ) * Metric.diam X ^ 2 := by
  have hstep : ∀ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j ≤
        2 * Metric.diam X ^ 2 := fun j _ ↦ by
    have hpα_le := ineIregPPrev_mul_alpha_le_one hLF hLH hμ hsched j
    have hpα_nn := mul_nonneg (ineIregPPrev_pos hLF hLH hμ hsched j).le (hsched.alpha_nonneg j)
    have hα_mem := hsched.alpha_mem_Icc hLF hLH hμ j
    have hcoeff : (ineIregPPrev L_F L_H μ lam η j * α j) * (1 + α j) ≤ 2 := by
      nlinarith [hα_mem.1, hα_mem.2]
    have hnorm_sq := norm_ineIregX_sub_ineIregXPrev_sq_le_diam_sq (F := F) (H := H)
      (α := α) (lam := lam) (η := η) (Ω := Ω) hX_closed hX_conv hX_bdd hx₀ j
    rw [ineIregDelta_def]
    exact (le_of_eq_of_le (by ring) (mul_le_mul hcoeff hnorm_sq (sq_nonneg _) (by positivity)))
  exact (Finset.sum_le_sum hstep).trans_eq (by simp; ring)

/-- General inertial optimality rate under constant regularization: for all $k \ge 1$,
$-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
(k + 1) (1 - \beta)^k \frac{\mathrm{diam}(X)^2}{\underline{\lambda} \eta}$. -/
theorem ineIregStrong_optimality_rate_of_constantReg
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      ((k : ℝ) + 1) * (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k *
        (Metric.diam X ^ 2 / (lamLow * ηConst)) := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_optimality_bounds_of_constantReg hp hX_bdd hx₀ hμ hstrong
    hsched hreg hk
  refine ⟨hlb, hub.trans ?_⟩
  have hkaizen := sum_ineIregPPrev_mul_delta_le (Ω := Ω) (F := F) (H := H)
    hp.X_isClosed hp.X_convex hX_bdd hx₀ hp.LF_pos hp.LH_pos hμ hsched k
  have hsum_le : Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j ≤
      2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 := by nlinarith [sq_nonneg (Metric.diam X)]
  have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  have hpref_nonneg : 0 ≤ (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k /
      (2 * lamLow * ηConst) :=
    div_nonneg (pow_nonneg (sub_pos.mpr hβ.2).le k)
      (by have := hreg.lamLow_pos; have := hreg.etaConst_pos; positivity)
  exact (mul_le_mul_of_nonneg_left hsum_le hpref_nonneg).trans_eq (by ring)

/-- Logarithmic iteration-complexity for $\varepsilon$-optimality under constant regularization:
whenever $k \ge 1$ satisfies
$\lceil ((1 - \overline{\lambda}^2 (L_F + \eta L_H)^2)^{-1} +
(2 \underline{\lambda} \eta \mu)^{-1})
\log(\frac{(k + 1) \mathrm{diam}(X)^2}{\underline{\lambda} \eta \varepsilon}) \rceil \le k$,
we have $-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
\varepsilon$. -/
theorem ineIregStrong_optimality_complexity_of_constantReg {ε : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X)
    (hDX : 0 < Metric.diam X) (hx₀ : x₀ ∈ X) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hε : 0 < ε) (hk : 1 ≤ k)
    (hk_bound :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ)) *
        Real.log (((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ηConst * ε))⌉ ≤ (k : ℤ)) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      ε := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_optimality_rate_of_constantReg hp hX_bdd hx₀ hμ hstrong
    hsched hreg hk
  refine ⟨hlb, hub.trans ?_⟩
  set β := ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst
  set C := ((k : ℝ) + 1) * (Metric.diam X ^ 2 / (lamLow * ηConst))
  have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  have hC_pos : 0 < C := by have := hreg.lamLow_pos; have := hreg.etaConst_pos; positivity
  have hβ_inv : β⁻¹ =
      1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ) := by
    rw [show β = ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst from rfl,
      ineIregConstBeta_def, inv_inv]
  have harg : C / ε = ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ηConst * ε) := by
    dsimp only [C]; ring
  have hk_ceil : ⌈β⁻¹ * Real.log (C / ε)⌉ ≤ (k : ℤ) := by rwa [hβ_inv, harg]
  have hle := one_sub_pow_mul_le_of_ceil_inv_mul_log_le hβ hC_pos hε hk_ceil
  exact (show ((k : ℝ) + 1) * (1 - β) ^ k * (Metric.diam X ^ 2 / (lamLow * ηConst)) =
    (1 - β) ^ k * C by dsimp only [C]; ring).trans_le hle

/-- Feasibility dual-gap bounds under $\mu$-strong monotonicity of $H$ and constant regularization
$\eta_k = \eta > 0$ for $k \ge 1$. -/
theorem ineIregStrong_feasibility_bounds_of_constantReg
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k / (2 * lamLow) *
        (Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
          ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j) +
      ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_feasibility_bounds hp hX_bdd hx₀ hμ hstrong hsched
    hreg.antitone_eta hk
  refine ⟨hlb, hub.trans ?_⟩
  set Λ := ineIregStrongLambdaSum L_F L_H μ lam η k
  set β := ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst
  have hΛ_pos : 0 < Λ := ineIregStrongLambdaSum_pos hp.LF_pos hp.LH_pos hμ hsched hk
  have hlamLow_pos := hreg.lamLow_pos; have hη_pos := hreg.etaConst_pos
  have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  obtain ⟨hbel1, hbel2⟩ := ineIregStrongLambdaSum_bounds_of_constantReg hp.LF_pos hp.LH_pos hμ
    hreg hk
  have hsum_eta_delta : ∑ j ∈ Finset.range k,
      η j * ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j =
      ηConst * ∑ j ∈ Finset.range k,
        ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hreg.eta_eq j, mul_assoc]
  have hsum_lam_eta_sq : ∑ j ∈ Finset.range k, lam j * η j ^ 2 * ineIregP L_F L_H μ lam η j ≤
      lamHigh * ηConst ^ 2 * ∑ j ∈ Finset.range k, ineIregP L_F L_H μ lam η j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hreg.eta_eq j]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hreg.lam_le j) (sq_nonneg ηConst))
      (ineIregP_pos hp.LF_pos hp.LH_pos hμ hsched j).le
  have h1_ratio : ηConst / (2 * Λ) ≤ (1 - β) ^ k / (2 * lamLow) := by
    have hpos : 0 < lamLow * ηConst / (1 - β) ^ k :=
      div_pos (mul_pos hlamLow_pos hη_pos) (pow_pos (sub_pos.mpr hβ.2) k)
    have hdiv := (one_div_le_one_div_of_le hpos (hbel1.trans hbel2)).trans_eq (one_div_div _ _)
    have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ ηConst / 2 by positivity)
    calc ηConst / (2 * Λ) = (ηConst / 2) * (1 / Λ) := by ring
      _ ≤ (ηConst / 2) * ((1 - β) ^ k / (lamLow * ηConst)) := hmul
      _ = (1 - β) ^ k / (2 * lamLow) := by field_simp [hlamLow_pos.ne', hη_pos.ne']
  have hnum_nonneg : 0 ≤ Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ineIregPPrev_pos hp.LF_pos hp.LH_pos hμ hsched j).le
        (ineIregDelta_nonneg (hsched.alpha_nonneg j)))
  have hpart1 := mul_le_mul_of_nonneg_right h1_ratio hnum_nonneg
  have hCHD_nonneg : 0 ≤ opNormSup H X * Metric.diam X :=
    mul_nonneg (opNormSup_nonneg H X) Metric.diam_nonneg
  have hlamHigh_pos : 0 < lamHigh := hlamLow_pos.trans_le hreg.lamLow_le_lamHigh
  have hpart2 : 1 / (2 * Λ) * (2 * (∑ j ∈ Finset.range k,
        lam j * η j ^ 2 * ineIregP L_F L_H μ lam η j) * opNormSup H X * Metric.diam X) ≤
      ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
    have hp_sum_le : ∑ j ∈ Finset.range k, ineIregP L_F L_H μ lam η j ≤ Λ / (lamLow * ηConst) :=
      (le_div_iff₀ (mul_pos hlamLow_pos hη_pos)).mpr (by linarith [hbel2])
    have h1 := hsum_lam_eta_sq.trans (mul_le_mul_of_nonneg_left hp_sum_le (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hCHD_nonneg
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * Λ) by positivity)
    refine (le_of_eq_of_le (by ring) h3).trans_eq ?_
    field_simp [hΛ_pos.ne', hlamLow_pos.ne', hη_pos.ne']
  rw [hreg.eta_eq 0, hsum_eta_delta]
  refine (le_of_eq_of_le ?_ (add_le_add hpart1 hpart2)); ring

/-- General inertial feasibility rate under constant regularization for $k \ge 1$. -/
theorem ineIregStrong_feasibility_rate_of_constantReg
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      ((k : ℝ) + 1) * (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k *
        (Metric.diam X ^ 2 / lamLow) +
      ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_feasibility_bounds_of_constantReg hp hX_bdd hx₀ hμ hstrong
    hsched hreg hk
  refine ⟨hlb, hub.trans ?_⟩
  have hkaizen := sum_ineIregPPrev_mul_delta_le (Ω := Ω) (F := F) (H := H)
    hp.X_isClosed hp.X_convex hX_bdd hx₀ hp.LF_pos hp.LH_pos hμ hsched k
  have hsum_le : Metric.diam X ^ 2 + ∑ j ∈ Finset.range k,
      ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j ≤
      2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 := by nlinarith [sq_nonneg (Metric.diam X)]
  have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  have hpref := div_nonneg (pow_nonneg (sub_pos.mpr hβ.2).le k)
    (show 0 ≤ 2 * lamLow by have := hreg.lamLow_pos; positivity)
  have hterm1 := (mul_le_mul_of_nonneg_left hsum_le hpref).trans_eq
    (show (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k / (2 * lamLow) *
      (2 * ((k : ℝ) + 1) * Metric.diam X ^ 2) =
      ((k : ℝ) + 1) * (1 - ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst) ^ k *
        (Metric.diam X ^ 2 / lamLow) by ring)
  linarith

/-- Logarithmic iteration-complexity for $\varepsilon$-feasibility under constant regularization
$\eta = \varepsilon / (2 \mathcal{D}_0)$ with
$\overline{\lambda} C_H \, \mathrm{diam}(X) / \underline{\lambda} \le \mathcal{D}_0$. -/
theorem ineIregStrong_feasibility_complexity_of_constantReg {ε D₀ : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X)
    (hDX : 0 < Metric.diam X) (hx₀ : x₀ ∈ X) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hε : 0 < ε) (hD₀ : 0 < D₀)
    (hD₀_bound : lamHigh * opNormSup H X * Metric.diam X / lamLow ≤ D₀)
    (hη_eq : ηConst = ε / (2 * D₀)) (hk : 1 ≤ k)
    (hk_bound :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε)) *
        Real.log (2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ε))⌉ ≤ (k : ℤ)) :
    0 ≤ dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤ ε := by
  obtain ⟨hlb, hub⟩ := ineIregStrong_feasibility_rate_of_constantReg hp hX_bdd hx₀ hμ hstrong
    hsched hreg hk
  refine ⟨hlb, hub.trans ?_⟩
  set β := ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst
  set C := ((k : ℝ) + 1) * (Metric.diam X ^ 2 / lamLow)
  have hlamLow_pos := hreg.lamLow_pos; have hβ := hreg.constBeta_mem_Ioo hp.LF_pos hp.LH_pos hμ
  have hC_pos : 0 < C := by positivity
  have hβ_inv : β⁻¹ =
      1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε) := by
    rw [show β = ineIregConstBeta L_F L_H μ lamLow lamHigh ηConst from rfl,
      ineIregConstBeta_def, inv_inv, hη_eq]
    congr 1; field_simp [hlamLow_pos.ne', hμ.ne', hε.ne', hD₀.ne']
  have harg : C / (ε / 2) = 2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ε) := by
    dsimp only [C]; field_simp [hlamLow_pos.ne', hε.ne']
  have hk_ceil : ⌈β⁻¹ * Real.log (C / (ε / 2))⌉ ≤ (k : ℤ) := by rwa [hβ_inv, harg]
  have hterm1 : ((k : ℝ) + 1) * (1 - β) ^ k * (Metric.diam X ^ 2 / lamLow) ≤ ε / 2 :=
    (show ((k : ℝ) + 1) * (1 - β) ^ k * (Metric.diam X ^ 2 / lamLow) = (1 - β) ^ k * C by
      dsimp only [C]; ring).trans_le
      (one_sub_pow_mul_le_of_ceil_inv_mul_log_le hβ hC_pos (half_pos hε) hk_ceil)
  have hterm2 : ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hD₀_bound hreg.etaConst_pos.le).trans_eq
      (by rw [hη_eq]; field_simp [hD₀.ne'])
  linarith

/-- Joint optimality and feasibility iteration-complexity under $\mu$-strong monotonicity of $H$
and constant regularization $\eta = \varepsilon / (2 \mathcal{D}_0)$ with
$\mathcal{D}_0 > \varepsilon$. -/
theorem ineIregStrong_optimality_and_feasibility_complexity_of_constantReg {ε D₀ : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X)
    (hDX : 0 < Metric.diam X) (hx₀ : x₀ ∈ X) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst)
    (hε : 0 < ε) (hD₀ : 0 < D₀) (hD₀_gt : ε < D₀)
    (hD₀_bound : lamHigh * opNormSup H X * Metric.diam X / lamLow ≤ D₀)
    (hη_eq : ηConst = ε / (2 * D₀)) (hk : 1 ≤ k)
    (hk_bound :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε)) *
        Real.log (2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 * D₀ / (lamLow * ε ^ 2))⌉ ≤ (k : ℤ)) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤ ε ∧
    0 ≤ dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤ ε := by
  have hlamLow_pos := hreg.lamLow_pos
  have hpref_eq :
      1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ) =
        1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε) := by
    rw [hη_eq]; congr 1; field_simp [hlamLow_pos.ne', hμ.ne', hε.ne', hD₀.ne']
  have hlog_opt_eq : ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ηConst * ε) =
      2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 * D₀ / (lamLow * ε ^ 2) := by
    rw [hη_eq]; field_simp [hlamLow_pos.ne', hε.ne', hD₀.ne']
  have hk_opt :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + 1 / (2 * lamLow * ηConst * μ)) *
        Real.log (((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ηConst * ε))⌉ ≤ (k : ℤ) := by
    rwa [hpref_eq, hlog_opt_eq]
  have hpref_pos : 0 < 1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) +
      D₀ / (lamLow * μ * ε) := by
    have ha := one_sub_lamHigh_sq_mul_lip_sq_pos hp.LF_pos hp.LH_pos hreg.etaConst_pos
      (hlamLow_pos.le.trans hreg.lamLow_le_lamHigh) hreg.lamHigh_lt
    positivity
  have harg_feas_pos : 0 < 2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ε) := by positivity
  have harg_feas_le : 2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ε) ≤
      2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 * D₀ / (lamLow * ε ^ 2) :=
    (le_mul_of_one_le_right harg_feas_pos.le ((one_le_div hε).mpr hD₀_gt.le)).trans_eq (by ring)
  have hk_feas :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε)) *
        Real.log (2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 / (lamLow * ε))⌉ ≤ (k : ℤ) :=
    (Int.ceil_le_ceil (mul_le_mul_of_nonneg_left
      (Real.log_le_log harg_feas_pos harg_feas_le) hpref_pos.le)).trans hk_bound
  obtain ⟨hopt1, hopt2⟩ := ineIregStrong_optimality_complexity_of_constantReg hp hX_bdd hDX hx₀
    hμ hstrong hsched hreg hε hk hk_opt
  obtain ⟨hfeas1, hfeas2⟩ := ineIregStrong_feasibility_complexity_of_constantReg hp hX_bdd hDX hx₀
    hμ hstrong hsched hreg hε hD₀ hD₀_bound hη_eq hk hk_feas
  exact ⟨hopt1, hopt2, hfeas1, hfeas2⟩

/-- Weak-sharpness optimality lower bound
$-(B_H / \sigma^{1 / M}) \varepsilon^{1 / M} \le \mathrm{Gap}(\overline{y}_k, H, Q)$ under the
joint constant-regularization complexity regime when $Q$ is $\sigma$-weakly sharp of order
$M \ge 1$. -/
theorem ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg {ε D₀ σ M : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X)
    (hDX : 0 < Metric.diam X) (hx₀ : x₀ ∈ X) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hreg : IsStrongConstantReg L_F L_H lam η lamLow lamHigh ηConst) (hε : 0 < ε) (hD₀ : 0 < D₀)
    (hD₀_gt : ε < D₀) (hD₀_bound : lamHigh * opNormSup H X * Metric.diam X / lamLow ≤ D₀)
    (hη_eq : ηConst = ε / (2 * D₀))
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) (hk : 1 ≤ k)
    (hk_bound :
      ⌈(1 / (1 - lamHigh ^ 2 * (L_F + ηConst * L_H) ^ 2) + D₀ / (lamLow * μ * ε)) *
        Real.log (2 * ((k : ℝ) + 1) * Metric.diam X ^ 2 * D₀ / (lamLow * ε ^ 2))⌉ ≤ (k : ℤ)) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) * ε ^ (1 / M) ≤
      dualGap H (lowerLevelSolSet X F)
        (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) := by
  obtain ⟨_, _, hfeas_nonneg, hfeas_le⟩ :=
    ineIregStrong_optimality_and_feasibility_complexity_of_constantReg hp hX_bdd hDX hx₀ hμ
      hstrong hsched hreg hε hD₀ hD₀_gt hD₀_bound hη_eq hk hk_bound
  set yk := ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k
  have hyk_mem := ineIregStrongErgodicY_mem (Ω := Ω) (F := F) (H := H) (x₀ := x₀)
    hp.X_nonempty hp.X_isClosed hp.X_convex hp.LF_pos hp.LH_pos hμ hsched hk
  have hQ_bdd := isBounded_lowerLevelSolSet hX_bdd F
  have hlb := neg_opNormSup_div_rpow_mul_dualGap_rpow_le_dualGap hp.solSet_nonempty
    (lowerLevelSolSet_subset X F)
    (bddAbove_norm_image_of_isBounded_of_lipschitz hQ_bdd hp.solSet_subset_domH hp.LH_pos.le
      hp.lipH)
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hQ_bdd hp.solSet_subset_domH hp.LH_pos.le
      hp.lipH yk)
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domF hp.LF_pos.le
      hp.lipF yk)
    hsharp hyk_mem
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hsharp.one_le_order
  have hrpow_le := Real.rpow_le_rpow hfeas_nonneg hfeas_le (show 0 ≤ 1 / M by positivity)
  have hcoeff_nonneg := div_nonneg (opNormSup_nonneg H (lowerLevelSolSet X F))
    (Real.rpow_pos_of_pos hsharp.sigma_pos (1 / M)).le
  have hmul := mul_le_mul_of_nonneg_left hrpow_le hcoeff_nonneg
  linarith

end ComplexityBounds

end Papers.arxiv_2507_16640
