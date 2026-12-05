module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Duplication-Divergence Model Parameters and Rate Functions

This module defines the algebraic parameters, limiting isolated-vertex proportion constants,
limiting degree distribution for `p = q = 1`, martingale concentration exponent rates, and
parameter-region inequalities used in the analysis of duplication-divergence random graph models
with edge deletion (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

- Drift and moment parameters:
  `Papers.«arxiv-2501.11077».ddParamU`, `Papers.«arxiv-2501.11077».ddParamU_def`,
  `Papers.«arxiv-2501.11077».ddParamU_le_one`, `Papers.«arxiv-2501.11077».ddParamU_nonneg_iff`,
  `Papers.«arxiv-2501.11077».two_mul_mul_one_sub_le_one_iff`,
  `Papers.«arxiv-2501.11077».one_sub_mul_one_sub_pos`,
  `Papers.«arxiv-2501.11077».ddTau`, `Papers.«arxiv-2501.11077».ddTau_def`,
  `Papers.«arxiv-2501.11077».ddKappa`, `Papers.«arxiv-2501.11077».ddKappa_def`.
- Asymptotic proportion constants:
  `Papers.«arxiv-2501.11077».ddRho0`, `Papers.«arxiv-2501.11077».ddRho0_def`,
  `Papers.«arxiv-2501.11077».two_mul_one_sub_div_ddParamU_add_one`,
  `Papers.«arxiv-2501.11077».ddRho0_zero_right`,
  `Papers.«arxiv-2501.11077».ddRho1`, `Papers.«arxiv-2501.11077».ddRho1_def`,
  `Papers.«arxiv-2501.11077».div_ddParamU_add_one_eq_ddRho1`,
  `Papers.«arxiv-2501.11077».ddRho1_lt_one_iff`,
  `Papers.«arxiv-2501.11077».ddRho1_lt_one_of_inv_lt`,
  `Papers.«arxiv-2501.11077».ddTheta0`, `Papers.«arxiv-2501.11077».ddTheta0_def`,
  `Papers.«arxiv-2501.11077».div_add_one_eq_ddTheta0`,
  `Papers.«arxiv-2501.11077».one_sub_add_mul_nonneg`,
  `Papers.«arxiv-2501.11077».one_sub_add_mul_le_one`,
  `Papers.«arxiv-2501.11077».two_sub_mul_one_sub_pos`,
  `Papers.«arxiv-2501.11077».ddTheta1`, `Papers.«arxiv-2501.11077».ddTheta1_def`,
  `Papers.«arxiv-2501.11077».div_add_one_eq_ddTheta1`.
- Limiting degree distribution at `p = q = 1` and martingale rate functions:
  `Papers.«arxiv-2501.11077».ddLimitingDist`, `Papers.«arxiv-2501.11077».ddLimitingDist_zero`,
  `Papers.«arxiv-2501.11077».ddLimitingDist_succ`,
  `Papers.«arxiv-2501.11077».ddLimitingDist_of_pos`,
  `Papers.«arxiv-2501.11077».ddLimitingDist_succ_eq`,
  `Papers.«arxiv-2501.11077».ddLimitingDist_nonneg`,
  `Papers.«arxiv-2501.11077».summable_ddLimitingDist`,
  `Papers.«arxiv-2501.11077».tsum_ddLimitingDist`,
  `Papers.«arxiv-2501.11077».weakBMAlpha`, `Papers.«arxiv-2501.11077».weakBMAlpha_def`,
  `Papers.«arxiv-2501.11077».weakBMAlpha_of_lt_two`,
  `Papers.«arxiv-2501.11077».weakBMAlpha_of_two_le`,
  `Papers.«arxiv-2501.11077».weakBMAlpha_pos`, `Papers.«arxiv-2501.11077».weakBMAlpha_le_half`,
  `Papers.«arxiv-2501.11077».weakBMBeta`, `Papers.«arxiv-2501.11077».weakBMBeta_def`,
  `Papers.«arxiv-2501.11077».weakBMBeta_of_lt_two`, `Papers.«arxiv-2501.11077».weakBMBeta_two`,
  `Papers.«arxiv-2501.11077».weakBMBeta_of_two_lt`, `Papers.«arxiv-2501.11077».weakBMBeta_pos`.
- Parameter-region inequalities and logical independence:
  `Papers.«arxiv-2501.11077».lt_four_div_of_ddTau_lt_one`,
  `Papers.«arxiv-2501.11077».ddKappa_lt_two_sqrt_two_sub_two_of_ddTau_lt_one`,
  `Papers.«arxiv-2501.11077».ddKappa_lt_one_of_ddTau_lt_one`,
  `Papers.«arxiv-2501.11077».min_one_sub_max_ddTau_ddKappa_pos`,
  `Papers.«arxiv-2501.11077».exists_ddTau_lt_one_and_not_two_mul_le`,
  `Papers.«arxiv-2501.11077».exists_two_mul_le_and_not_ddTau_lt_one`.

## Source correspondence

- Equations `\label{tau}`, `\label{kappa}`, `\label{de:rho}`, `\label{rho1}`, `\label{theta}`,
  `\label{theta1}` (`arxiv_main.tex`, lines 272–280): `ddTau`, `ddKappa`, `ddRho0`, `ddRho1`,
  `ddTheta0`, `ddTheta1`, together with `ddParamU` (`u = 1 - 2q(1 - r)`, lines 263–264, 735).
- Remark 3.3(1) and Figure `\label{fig:pqr}` (`arxiv_main.tex`, lines 298–306):
  `exists_ddTau_lt_one_and_not_two_mul_le` and `exists_two_mul_le_and_not_ddTau_lt_one`.
- Equation `\label{ak}` (`arxiv_main.tex`, lines 367–378, 886–899): `ddLimitingDist`,
  `summable_ddLimitingDist`, and `tsum_ddLimitingDist`.
- Remark `\label{tk}` (`arxiv_main.tex`, lines 547–555): `lt_four_div_of_ddTau_lt_one`,
  `ddKappa_lt_two_sqrt_two_sub_two_of_ddTau_lt_one`, `ddKappa_lt_one_of_ddTau_lt_one`, and
  `min_one_sub_max_ddTau_ddKappa_pos`.
- Lemma `\label{lemma:weakBM}`, Equations `\label{alpha}` and `\label{beta}` (`arxiv_main.tex`,
  lines 576–586): `weakBMAlpha` and `weakBMBeta`.

-/

public section

namespace Papers.arxiv_2501_11077

/-! ### Duplication-divergence parameters and algebraic API -/

/-- Drift parameter `u = 1 - 2q(1 - r)` governing the expected isolated-vertex recursion in
duplication-divergence Model A. -/
def ddParamU (q r : ℝ) : ℝ :=
  1 - 2 * q * (1 - r)

lemma ddParamU_def (q r : ℝ) : ddParamU q r = 1 - 2 * q * (1 - r) := by
  rfl

@[simp]
lemma ddParamU_zero_left (r : ℝ) : ddParamU 0 r = 1 := by
  simp [ddParamU_def]

@[simp]
lemma ddParamU_one_right (q : ℝ) : ddParamU q 1 = 1 := by
  simp [ddParamU_def]

/-- When `0 ≤ q` and `r ≤ 1`, the drift parameter `ddParamU q r` is at most `1`. -/
theorem ddParamU_le_one {q r : ℝ} (hq : 0 ≤ q) (hr : r ≤ 1) : ddParamU q r ≤ 1 := by
  rw [ddParamU_def]
  have hqr : 0 ≤ 2 * q * (1 - r) := by
    have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr
    positivity
  linarith

/-- Nonnegativity of `ddParamU q r` is equivalent to `2 * q * (1 - r) ≤ 1`. -/
theorem ddParamU_nonneg_iff {q r : ℝ} : 0 ≤ ddParamU q r ↔ 2 * q * (1 - r) ≤ 1 := by
  rw [ddParamU_def]
  constructor <;> intro h <;> linarith

/-- For `r ≤ 1`, the bound `2 * q * (1 - r) ≤ 1` holds if and only if either `r = 1` or
`q ≤ (2 * (1 - r))⁻¹`. -/
theorem two_mul_mul_one_sub_le_one_iff {q r : ℝ} (hr : r ≤ 1) :
    2 * q * (1 - r) ≤ 1 ↔ r = 1 ∨ q ≤ (2 * (1 - r))⁻¹ := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have hpos : 0 < 2 * (1 - r) := by linarith
    have hne : r ≠ 1 := hlt.ne
    simp only [hne, false_or]
    rw [← one_div, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- Whenever `2 * q * (1 - r) ≤ 1`, the denominator factor `1 - q * (1 - r)` is strictly
positive. -/
theorem one_sub_mul_one_sub_pos {q r : ℝ} (h : 2 * q * (1 - r) ≤ 1) :
    0 < 1 - q * (1 - r) := by
  linarith

/-- Second-moment exponent parameter `τ(p, q) = 6q - 4pq - 3 + p^2 q` in Model A. -/
def ddTau (p q : ℝ) : ℝ :=
  6 * q - 4 * p * q - 3 + p ^ 2 * q

lemma ddTau_def (p q : ℝ) : ddTau p q = 6 * q - 4 * p * q - 3 + p ^ 2 * q := by
  rfl

@[simp]
lemma ddTau_one_left (q : ℝ) : ddTau 1 q = 3 * q - 3 := by
  rw [ddTau_def]; ring

@[simp]
lemma ddTau_zero_right (p : ℝ) : ddTau p 0 = -3 := by
  rw [ddTau_def]; ring

/-- First-moment exponent parameter `κ(p, q) = 4q - 2pq - 2` in Model A. -/
def ddKappa (p q : ℝ) : ℝ :=
  4 * q - 2 * p * q - 2

lemma ddKappa_def (p q : ℝ) : ddKappa p q = 4 * q - 2 * p * q - 2 := by
  rfl

@[simp]
lemma ddKappa_one_left (q : ℝ) : ddKappa 1 q = 2 * q - 2 := by
  rw [ddKappa_def]; ring

@[simp]
lemma ddKappa_zero_right (p : ℝ) : ddKappa p 0 = -2 := by
  rw [ddKappa_def]; ring

/-- Asymptotic lower-bound constant `ρ_0(q, r) = (1 - q) / (1 - q(1 - r))` for the proportion of
isolated vertices in Model A. -/
noncomputable def ddRho0 (q r : ℝ) : ℝ :=
  (1 - q) / (1 - q * (1 - r))

lemma ddRho0_def (q r : ℝ) : ddRho0 q r = (1 - q) / (1 - q * (1 - r)) := by
  rfl

/-- Algebraic identification of `2(1 - q) / (u + 1)` with `ddRho0 q r`, where `u = ddParamU q r`. -/
theorem two_mul_one_sub_div_ddParamU_add_one (q r : ℝ) :
    2 * (1 - q) / (ddParamU q r + 1) = ddRho0 q r := by
  rw [ddParamU_def, ddRho0_def, show 1 - 2 * q * (1 - r) + 1 = 2 * (1 - q * (1 - r)) by ring]
  exact mul_div_mul_left (1 - q) (1 - q * (1 - r)) two_ne_zero

/-- At `r = 0` and `q ≠ 1`, the lower-bound constant `ddRho0 q 0` equals `1`. -/
theorem ddRho0_zero_right {q : ℝ} (hq : q ≠ 1) : ddRho0 q 0 = 1 := by
  rw [ddRho0_def, sub_zero, mul_one]
  exact div_self (sub_ne_zero.mpr hq.symm)

/-- Asymptotic upper-bound constant `ρ_1(p, q, r) = (3(1 - q) + pq(1 - r)) / (2(1 - q(1 - r)))`
for the proportion of isolated vertices in Model A. -/
noncomputable def ddRho1 (p q r : ℝ) : ℝ :=
  (3 * (1 - q) + p * q * (1 - r)) / (2 * (1 - q * (1 - r)))

lemma ddRho1_def (p q r : ℝ) :
    ddRho1 p q r = (3 * (1 - q) + p * q * (1 - r)) / (2 * (1 - q * (1 - r))) := by
  rfl

/-- Algebraic identification of `(3(1 - q) + pq(1 - r)) / (u + 1)` with `ddRho1 p q r`, where
`u = ddParamU q r`. -/
theorem div_ddParamU_add_one_eq_ddRho1 (p q r : ℝ) :
    (3 * (1 - q) + p * q * (1 - r)) / (ddParamU q r + 1) = ddRho1 p q r := by
  rw [ddParamU_def, ddRho1_def]; congr 1; ring

/-- When `0 < 1 - q * (1 - r)`, the upper-bound constant `ddRho1 p q r` is strictly less than `1`
if and only if `1 < q * (3 - (p + 2) * (1 - r))`. -/
theorem ddRho1_lt_one_iff {p q r : ℝ} (h : 0 < 1 - q * (1 - r)) :
    ddRho1 p q r < 1 ↔ 1 < q * (3 - (p + 2) * (1 - r)) := by
  rw [ddRho1_def, div_lt_one (by positivity)]
  constructor <;> intro hlt <;> linarith

/-- If `0 < 1 - q * (1 - r)`, `0 < 3 - (p + 2) * (1 - r)`, and `(3 - (p + 2) * (1 - r))⁻¹ < q`,
then `ddRho1 p q r < 1`. -/
theorem ddRho1_lt_one_of_inv_lt {p q r : ℝ} (h₁ : 0 < 1 - q * (1 - r))
    (h₂ : 0 < 3 - (p + 2) * (1 - r)) (hq : (3 - (p + 2) * (1 - r))⁻¹ < q) :
    ddRho1 p q r < 1 := by
  rw [ddRho1_lt_one_iff h₁]
  rwa [inv_lt_iff_one_lt_mul₀ h₂] at hq

/-- Tightened asymptotic lower-bound constant `θ_0(q, r) = (2(1 - q) + q(1 - r)) / (2 - q(1 - r))`
for the `p = 1` specialization of Model A. -/
noncomputable def ddTheta0 (q r : ℝ) : ℝ :=
  (2 * (1 - q) + q * (1 - r)) / (2 - q * (1 - r))

lemma ddTheta0_def (q r : ℝ) :
    ddTheta0 q r = (2 * (1 - q) + q * (1 - r)) / (2 - q * (1 - r)) := by
  rfl

/-- Algebraic identification of `(2(1 - q) + q(1 - r)) / ((1 - q + qr) + 1)` with
`ddTheta0 q r`. -/
theorem div_add_one_eq_ddTheta0 (q r : ℝ) :
    (2 * (1 - q) + q * (1 - r)) / (1 - q + q * r + 1) = ddTheta0 q r := by
  rw [ddTheta0_def]; congr 1; ring

/-- For `0 ≤ q ≤ 1` and `0 ≤ r`, the drift parameter `1 - q + q * r` in the `p = 1` recursion is
nonnegative. -/
theorem one_sub_add_mul_nonneg {q r : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) :
    0 ≤ 1 - q + q * r := by
  linarith [mul_nonneg hq₀ hr₀]

/-- For `0 ≤ q` and `r ≤ 1`, the drift parameter `1 - q + q * r` in the `p = 1` recursion is at
most `1`. -/
theorem one_sub_add_mul_le_one {q r : ℝ} (hq₀ : 0 ≤ q) (hr₁ : r ≤ 1) :
    1 - q + q * r ≤ 1 := by
  linarith [mul_nonneg hq₀ (sub_nonneg.mpr hr₁)]

/-- For `0 ≤ q ≤ 1` and `0 ≤ r`, the denominator `2 - q * (1 - r)` of `ddTheta0` and `ddTheta1`
is strictly positive. -/
theorem two_sub_mul_one_sub_pos {q r : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) :
    0 < 2 - q * (1 - r) := by
  linarith [one_sub_add_mul_nonneg hq₀ hq₁ hr₀]

/-- Tightened asymptotic upper-bound constant `θ_1(q, r) = (3(1 - q) + q(1 - r)) / (2 - q(1 - r))`
for the `p = 1` specialization of Model A. -/
noncomputable def ddTheta1 (q r : ℝ) : ℝ :=
  (3 * (1 - q) + q * (1 - r)) / (2 - q * (1 - r))

lemma ddTheta1_def (q r : ℝ) :
    ddTheta1 q r = (3 * (1 - q) + q * (1 - r)) / (2 - q * (1 - r)) := by
  rfl

/-- Algebraic identification of `(3(1 - q) + q(1 - r)) / ((1 - q + qr) + 1)` with
`ddTheta1 q r`. -/
theorem div_add_one_eq_ddTheta1 (q r : ℝ) :
    (3 * (1 - q) + q * (1 - r)) / (1 - q + q * r + 1) = ddTheta1 q r := by
  rw [ddTheta1_def]; congr 1; ring

/-- Limiting degree distribution `(a_k)_{k ≥ 0}` for Model A when `p = q = 1`, defined by
`a_0 = (1 - r) / (1 + r)` and `a_k = (r / (1 + r))^k (1 + a_0)` for `k ≥ 1`. -/
noncomputable def ddLimitingDist (r : ℝ) : ℕ → ℝ
  | 0 => (1 - r) / (1 + r)
  | k + 1 => (r / (1 + r)) ^ (k + 1) * (1 + (1 - r) / (1 + r))

@[simp]
theorem ddLimitingDist_zero (r : ℝ) : ddLimitingDist r 0 = (1 - r) / (1 + r) := by
  rfl

@[simp]
theorem ddLimitingDist_succ (r : ℝ) (k : ℕ) :
    ddLimitingDist r (k + 1) = (r / (1 + r)) ^ (k + 1) * (1 + (1 - r) / (1 + r)) := by
  rfl

/-- Explicit geometric-series formula for `ddLimitingDist r k` when `1 ≤ k`. -/
theorem ddLimitingDist_of_pos {r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ddLimitingDist r k = (r / (1 + r)) ^ k * (1 + ddLimitingDist r 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- One-step recursion `a_{k+1} = (r / (1 + r)) (1_{k=0} + a_k)` for `ddLimitingDist`. -/
theorem ddLimitingDist_succ_eq (r : ℝ) (k : ℕ) :
    ddLimitingDist r (k + 1) =
      r / (1 + r) * ((if k = 0 then 1 else 0) + ddLimitingDist r k) := by
  cases k with
  | zero => simp [pow_one]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
      ddLimitingDist_succ]
    ring

/-- For `0 ≤ r ≤ 1`, every entry of `ddLimitingDist r` is nonnegative. -/
theorem ddLimitingDist_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℕ) :
    0 ≤ ddLimitingDist r k := by
  have h1r : 0 < 1 + r := by linarith
  have hsub : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  cases k with
  | zero => rw [ddLimitingDist_zero]; positivity
  | succ n => rw [ddLimitingDist_succ]; positivity

/-- For `0 ≤ r`, the sequence `ddLimitingDist r` is summable. -/
theorem summable_ddLimitingDist {r : ℝ} (hr : 0 ≤ r) : Summable (ddLimitingDist r) := by
  rw [← summable_nat_add_iff 1]
  have h1r : 0 < 1 + r := by linarith
  have hlt : r / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦ (r / (1 + r)) ^ k :=
    summable_geometric_of_lt_one (div_nonneg hr h1r.le) hlt
  simpa only [ddLimitingDist_succ] using ((summable_nat_add_iff 1).mpr hgeom).mul_right _

/-- For `0 ≤ r`, the total mass `∑' k, ddLimitingDist r k` equals `1`. -/
theorem tsum_ddLimitingDist {r : ℝ} (hr : 0 ≤ r) : ∑' k, ddLimitingDist r k = 1 := by
  have h1r : 0 < 1 + r := by linarith
  have hlt : r / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  have hnn : 0 ≤ r / (1 + r) := div_nonneg hr h1r.le
  rw [(summable_ddLimitingDist hr).tsum_eq_zero_add]
  have hfun : (fun k : ℕ ↦ ddLimitingDist r (k + 1)) =
      fun k : ℕ ↦ (r / (1 + r)) ^ k * (r / (1 + r) * (1 + (1 - r) / (1 + r))) := by
    ext k; rw [ddLimitingDist_succ, pow_succ]; ring
  rw [ddLimitingDist_zero, hfun, tsum_mul_right, tsum_geometric_of_lt_one hnn hlt]
  have hne1 : 1 + r ≠ 0 := h1r.ne'
  have hne2 : 1 - r / (1 + r) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp
  ring

/-- Exponent rate `α_δ = δ / 4` if `δ < 2`, and `1 / 2` if `δ ≥ 2`, appearing in the martingale
concentration deviation scale. -/
noncomputable def weakBMAlpha (δ : ℝ) : ℝ :=
  if δ < 2 then δ / 4 else 1 / 2

lemma weakBMAlpha_def (δ : ℝ) : weakBMAlpha δ = if δ < 2 then δ / 4 else 1 / 2 := by
  rfl

/-- Evaluation of `weakBMAlpha δ` in the regime `δ < 2`. -/
theorem weakBMAlpha_of_lt_two {δ : ℝ} (hδ : δ < 2) : weakBMAlpha δ = δ / 4 := by
  simp [weakBMAlpha_def, hδ]

/-- Evaluation of `weakBMAlpha δ` in the regime `2 ≤ δ`. -/
theorem weakBMAlpha_of_two_le {δ : ℝ} (hδ : 2 ≤ δ) : weakBMAlpha δ = 1 / 2 := by
  simp [weakBMAlpha_def, not_lt.mpr hδ]

/-- For `0 < δ`, the exponent `weakBMAlpha δ` is strictly positive. -/
theorem weakBMAlpha_pos {δ : ℝ} (hδ : 0 < δ) : 0 < weakBMAlpha δ := by
  rw [weakBMAlpha_def]; split_ifs <;> linarith

/-- The exponent `weakBMAlpha δ` never exceeds `1 / 2`. -/
theorem weakBMAlpha_le_half (δ : ℝ) : weakBMAlpha δ ≤ 1 / 2 := by
  rw [weakBMAlpha_def]; split_ifs <;> linarith

/-- Failure-probability rate `β_{m, δ}` equal to `m^{-δ / 2}` for `δ < 2`, `m⁻¹ log m` for
`δ = 2`, and `m⁻¹` for `δ > 2`. -/
noncomputable def weakBMBeta (m : ℕ) (δ : ℝ) : ℝ :=
  if δ < 2 then (m : ℝ) ^ (-δ / 2)
  else if δ = 2 then (m : ℝ)⁻¹ * Real.log m
  else (m : ℝ)⁻¹

lemma weakBMBeta_def (m : ℕ) (δ : ℝ) :
    weakBMBeta m δ =
      if δ < 2 then (m : ℝ) ^ (-δ / 2)
      else if δ = 2 then (m : ℝ)⁻¹ * Real.log m
      else (m : ℝ)⁻¹ := by
  rfl

/-- Evaluation of `weakBMBeta m δ` in the regime `δ < 2`. -/
theorem weakBMBeta_of_lt_two (m : ℕ) {δ : ℝ} (hδ : δ < 2) :
    weakBMBeta m δ = (m : ℝ) ^ (-δ / 2) := by
  simp [weakBMBeta_def, hδ]

@[simp]
theorem weakBMBeta_two (m : ℕ) : weakBMBeta m 2 = (m : ℝ)⁻¹ * Real.log m := by
  simp [weakBMBeta_def]

/-- Evaluation of `weakBMBeta m δ` in the regime `2 < δ`. -/
theorem weakBMBeta_of_two_lt (m : ℕ) {δ : ℝ} (hδ : 2 < δ) :
    weakBMBeta m δ = (m : ℝ)⁻¹ := by
  simp [weakBMBeta_def, not_lt.mpr hδ.le, hδ.ne']

/-- For `2 ≤ m` and any `δ : ℝ`, the rate `weakBMBeta m δ` is strictly positive. -/
theorem weakBMBeta_pos {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) : 0 < weakBMBeta m δ := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_gt_one : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [weakBMBeta_def]
  split_ifs
  · exact Real.rpow_pos_of_pos hm_pos _
  · exact mul_pos (inv_pos.mpr hm_pos) (Real.log_pos hm_gt_one)
  · exact inv_pos.mpr hm_pos

/-! ### Parameter-region inequalities and logical independence -/

/-- Whenever `ddTau p q < 1`, the duplication probability satisfies `q < 4 / (6 - 4p + p^2)`. -/
theorem lt_four_div_of_ddTau_lt_one {p q : ℝ} (hτ : ddTau p q < 1) :
    q < 4 / (6 - 4 * p + p ^ 2) := by
  have hden : 0 < 6 - 4 * p + p ^ 2 := by
    linarith [sq_nonneg (p - 2), show 6 - 4 * p + p ^ 2 = (p - 2) ^ 2 + 2 by ring]
  rw [lt_div_iff₀ hden]
  rw [ddTau_def] at hτ
  linarith [show q * (6 - 4 * p + p ^ 2) = 6 * q - 4 * p * q + p ^ 2 * q by ring]

/-- If `p ≤ 1` and `ddTau p q < 1`, then `ddKappa p q < 2 * √2 - 2`. -/
theorem ddKappa_lt_two_sqrt_two_sub_two_of_ddTau_lt_one {p q : ℝ} (hp : p ≤ 1)
    (hτ : ddTau p q < 1) :
    ddKappa p q < 2 * Real.sqrt 2 - 2 := by
  have hq := lt_four_div_of_ddTau_lt_one hτ
  have hden : 0 < 6 - 4 * p + p ^ 2 := by
    linarith [sq_nonneg (p - 2), show 6 - 4 * p + p ^ 2 = (p - 2) ^ 2 + 2 by ring]
  have hp4 : 0 < 4 - 2 * p := by linarith
  have hk1 : ddKappa p q < (16 - 8 * p) / (6 - 4 * p + p ^ 2) - 2 := by
    have hmul : (4 - 2 * p) * q < (4 - 2 * p) * (4 / (6 - 4 * p + p ^ 2)) :=
      mul_lt_mul_of_pos_left hq hp4
    rw [ddKappa_def]
    linarith [show (4 - 2 * p) * (4 / (6 - 4 * p + p ^ 2)) =
        (16 - 8 * p) / (6 - 4 * p + p ^ 2) by ring,
      show 4 * q - 2 * p * q = (4 - 2 * p) * q by ring]
  have hk2 : (16 - 8 * p) / (6 - 4 * p + p ^ 2) ≤ 2 * Real.sqrt 2 := by
    rw [div_le_iff₀ hden]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hnonneg : 0 ≤ 2 * Real.sqrt 2 * (p - (2 - Real.sqrt 2)) ^ 2 := by positivity
    have hid : 2 * Real.sqrt 2 * (6 - 4 * p + p ^ 2) - (16 - 8 * p) =
        2 * Real.sqrt 2 * (p - (2 - Real.sqrt 2)) ^ 2 := by
      calc
        2 * Real.sqrt 2 * (6 - 4 * p + p ^ 2) - (16 - 8 * p)
            = 2 * Real.sqrt 2 * (6 - 4 * p + p ^ 2) -
                (8 - 4 * p) * (Real.sqrt 2 ^ 2) := by rw [hs2]; ring
        _ = 2 * Real.sqrt 2 * (p ^ 2 - 4 * p + 6 +
              Real.sqrt 2 * (2 * p - 4)) := by ring
        _ = 2 * Real.sqrt 2 * (p ^ 2 - 4 * p + (4 + Real.sqrt 2 ^ 2) +
              Real.sqrt 2 * (2 * p - 4)) := by rw [hs2]; ring
        _ = 2 * Real.sqrt 2 * (p - (2 - Real.sqrt 2)) ^ 2 := by ring
    linarith
  linarith

/-- If `p ≤ 1` and `ddTau p q < 1`, then `ddKappa p q < 1`. -/
theorem ddKappa_lt_one_of_ddTau_lt_one {p q : ℝ} (hp : p ≤ 1) (hτ : ddTau p q < 1) :
    ddKappa p q < 1 := by
  have hk := ddKappa_lt_two_sqrt_two_sub_two_of_ddTau_lt_one hp hτ
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  linarith

/-- If `p ≤ 1` and `ddTau p q < 1`, then `0 < min 1 (1 - max (ddTau p q) (ddKappa p q))`. -/
theorem min_one_sub_max_ddTau_ddKappa_pos {p q : ℝ} (hp : p ≤ 1) (hτ : ddTau p q < 1) :
    0 < min 1 (1 - max (ddTau p q) (ddKappa p q)) :=
  lt_min zero_lt_one (sub_pos.mpr (max_lt hτ (ddKappa_lt_one_of_ddTau_lt_one hp hτ)))

/-- Existence of parameters `(p, q, r) ∈ [0, 1]³` satisfying `ddTau p q < 1` while violating
`2 * q * (1 - r) ≤ 1`, showing that the second-moment condition does not imply the drift
condition. -/
theorem exists_ddTau_lt_one_and_not_two_mul_le :
    ∃ p q r : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      ddTau p q < 1 ∧ ¬ (2 * q * (1 - r) ≤ 1) := by
  refine ⟨1, 1, 0, ?_⟩
  rw [ddTau_def]
  norm_num

/-- Existence of parameters `(p, q, r) ∈ [0, 1]³` satisfying `2 * q * (1 - r) ≤ 1` while violating
`ddTau p q < 1`, showing that the drift condition does not imply the second-moment condition. -/
theorem exists_two_mul_le_and_not_ddTau_lt_one :
    ∃ p q r : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      2 * q * (1 - r) ≤ 1 ∧ ¬ (ddTau p q < 1) := by
  refine ⟨0, 3 / 4, 1 / 2, ?_⟩
  rw [ddTau_def]
  norm_num

end Papers.arxiv_2501_11077

end
