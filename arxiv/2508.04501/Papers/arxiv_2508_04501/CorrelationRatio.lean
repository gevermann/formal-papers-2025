module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Calvert, Dana Randall, "Local-global
   correlations of dynamics on disordered energy landscapes", arXiv:2508.04501,
   https://arxiv.org/abs/2508.04501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2508_04501.Definitions

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Local--Global Correlation Formula and Expected Variance-Ratio Lower Bound

Deterministic expansion of `localGlobalCorr (arrheniusRateMatrix G W B)` in terms of the
empirical correlation between vertex well depths `W` and neighbor barrier log-sum-exp values
`A_i(B)`, the resulting lower bound `1 - 2 r^2 ≤ ρ`, Proposition 3.1 bounding `E[ρ]` below by
`1 - 2 E[Var(A_I) / Var(W_I)]`, and the Cauchy--Schwarz decoupling inequality for `E[Y * U]`.

## Main declarations

* `Papers.arxiv_2508_04501.sampleCovariance_add_right`,
  `Papers.arxiv_2508_04501.sampleVariance_add`: bilinearity and quadratic expansion of finite
  sample covariance and variance.
* `Papers.arxiv_2508_04501.localGlobalCorr_arrheniusRateMatrix_eq_formula`: exact algebraic
  expression `ρ = (1 + ρ̂ r) / √(1 + 2 ρ̂ r + r^2)`.
* `Papers.arxiv_2508_04501.localGlobalCorr_nonneg_of_ratio_le_one`,
  `Papers.arxiv_2508_04501.one_sub_ratio_sq_le_localGlobalCorr_of_ratio_le_one`,
  `Papers.arxiv_2508_04501.one_sub_two_mul_ratio_sq_le_localGlobalCorr`: deterministic lower
  bounds on `ρ` in terms of `r = √(Var A_I / Var W_I)`.
* `Papers.arxiv_2508_04501.aemeasurable_localGlobalCorr_arrheniusRateMatrix`,
  `Papers.arxiv_2508_04501.expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio`:
  measurability of `ρ(Arr_G(W, B))` and Proposition 3.1.
* `Papers.arxiv_2508_04501.integral_mul_le_integral_mul_add_sqrt_two_mul_variance`:
  Cauchy--Schwarz decoupling upper bound on `E[Y * U]`.

## Source correspondence

`main.tex` (`arXiv:2508.04501v1`):
* Eq. (9) (`\label{eq:rho_formula}`): `localGlobalCorr_arrheniusRateMatrix_eq_formula`.
* Eqs. (10)–(11) (`\label{eq:rho 2r2}`–`\label{eq:conditionalErho}`):
  `localGlobalCorr_nonneg_of_ratio_le_one`,
  `one_sub_ratio_sq_le_localGlobalCorr_of_ratio_le_one`,
  `one_sub_ratio_sq_sub_indicator_le_localGlobalCorr`,
  `one_sub_two_mul_ratio_sq_le_localGlobalCorr`.
* Proposition 3.1 (`\label{prop: first part}`):
  `expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio`.
* Eqs. (12)–(13) (`\label{eq:split_r^2}` & `\label{eq:r2_starting_point}`):
  `integral_mul_le_integral_mul_add_sqrt_two_mul_variance`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_04501

/-! ### 1. Finite-sample covariance bilinearity and variance expansion -/

section SampleCovarianceAdd

variable {ι : Type*} [Fintype ι]

private lemma sampleMean_add (x y : ι → ℝ) :
    ProbabilityTheory.sampleMean (fun i ↦ x i + y i) =
      ProbabilityTheory.sampleMean x + ProbabilityTheory.sampleMean y := by
  simp only [ProbabilityTheory.sampleMean_apply, Finset.sum_add_distrib, add_div]

private lemma centerVec_add (x y : ι → ℝ) (i : ι) :
    ProbabilityTheory.centerVec (fun k ↦ x k + y k) i =
      ProbabilityTheory.centerVec x i + ProbabilityTheory.centerVec y i := by
  simp only [ProbabilityTheory.centerVec_apply, sampleMean_add]
  ring

/-- Right additivity of empirical `sampleCovariance`. -/
theorem sampleCovariance_add_right (x y z : ι → ℝ) :
    ProbabilityTheory.sampleCovariance x (fun i ↦ y i + z i) =
      ProbabilityTheory.sampleCovariance x y + ProbabilityTheory.sampleCovariance x z := by
  simp only [ProbabilityTheory.sampleCovariance_eq_sum_centerVec, centerVec_add, mul_add,
    Finset.sum_add_distrib, add_div]

/-- Left additivity of empirical `sampleCovariance`. -/
theorem sampleCovariance_add_left (x y z : ι → ℝ) :
    ProbabilityTheory.sampleCovariance (fun i ↦ x i + y i) z =
      ProbabilityTheory.sampleCovariance x z + ProbabilityTheory.sampleCovariance y z := by
  rw [ProbabilityTheory.sampleCovariance_comm, sampleCovariance_add_right,
    ProbabilityTheory.sampleCovariance_comm x z, ProbabilityTheory.sampleCovariance_comm y z]

/-- Quadratic expansion of `sampleVariance (x + y)`. -/
theorem sampleVariance_add (x y : ι → ℝ) :
    ProbabilityTheory.sampleVariance (fun i ↦ x i + y i) =
      ProbabilityTheory.sampleVariance x + 2 * ProbabilityTheory.sampleCovariance x y +
        ProbabilityTheory.sampleVariance y := by
  rw [← ProbabilityTheory.sampleCovariance_self, sampleCovariance_add_left,
    sampleCovariance_add_right, sampleCovariance_add_right,
    ProbabilityTheory.sampleCovariance_self, ProbabilityTheory.sampleCovariance_self,
    ProbabilityTheory.sampleCovariance_comm y x]
  ring

/-- Product of `empiricalCorrelation x y` with `√(sampleVariance y / sampleVariance x)` equals
`sampleCovariance x y / sampleVariance x` whenever `0 < sampleVariance x`, including the
degenerate case `sampleVariance y = 0`. -/
theorem empiricalCorrelation_mul_sqrt_variance_div {x y : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) :
    ProbabilityTheory.empiricalCorrelation x y *
        Real.sqrt (ProbabilityTheory.sampleVariance y / ProbabilityTheory.sampleVariance x) =
      ProbabilityTheory.sampleCovariance x y / ProbabilityTheory.sampleVariance x := by
  set vx : ℝ := ProbabilityTheory.sampleVariance x
  set vy : ℝ := ProbabilityTheory.sampleVariance y
  have hvy_nonneg : 0 ≤ vy := ProbabilityTheory.sampleVariance_nonneg y
  rw [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleStdDev_def,
    ProbabilityTheory.sampleStdDev_def, Real.sqrt_div hvy_nonneg]
  rcases eq_or_lt_of_le hvy_nonneg with hvy0 | hvy_pos
  · have hvy_eq : vy = 0 := hvy0.symm
    have hcov_abs : |ProbabilityTheory.sampleCovariance x y| ≤ 0 := by
      simpa [ProbabilityTheory.sampleStdDev_def, vx, vy, hvy_eq] using
        ProbabilityTheory.abs_sampleCovariance_le x y
    have hcov0 : ProbabilityTheory.sampleCovariance x y = 0 :=
      abs_nonpos_iff.mp hcov_abs
    simp [hvy_eq, hcov0]
  · have hsx_ne : Real.sqrt vx ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsy_ne : Real.sqrt vy ≠ 0 := (Real.sqrt_pos.mpr hvy_pos).ne'
    have hsq : Real.sqrt vx * Real.sqrt vx = vx := Real.mul_self_sqrt hx.le
    calc
      ProbabilityTheory.sampleCovariance x y / (Real.sqrt vx * Real.sqrt vy) *
          (Real.sqrt vy / Real.sqrt vx)
          = (ProbabilityTheory.sampleCovariance x y * Real.sqrt vy) /
              ((Real.sqrt vx * Real.sqrt vx) * Real.sqrt vy) := by ring
      _ = ProbabilityTheory.sampleCovariance x y / (Real.sqrt vx * Real.sqrt vx) :=
            mul_div_mul_right _ _ hsy_ne
      _ = ProbabilityTheory.sampleCovariance x y / vx := by rw [hsq]

end SampleCovarianceAdd

/-! ### 2. Exact correlation formula and deterministic lower bounds -/

section CorrelationFormula

variable {V : Type*} [Fintype V]

/-- Exact formula `ρ = (1 + ρ̂ r) / √(1 + 2 ρ̂ r + r^2)` for the local--global correlation of a
reversible Arrhenius rate matrix `Arr_G(W, B)` on a connected graph `G` with `|V| ≥ 2`. -/
theorem localGlobalCorr_arrheniusRateMatrix_eq_formula {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B)) :
    localGlobalCorr (arrheniusRateMatrix G W B) =
      (1 + ProbabilityTheory.empiricalCorrelation W (barrierLogSum G B) *
        Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
          ProbabilityTheory.sampleVariance W)) /
      Real.sqrt (1 + 2 * ProbabilityTheory.empiricalCorrelation W (barrierLogSum G B) *
        Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
          ProbabilityTheory.sampleVariance W) +
        (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
          ProbabilityTheory.sampleVariance W)) ^ 2) := by
  have hvW : 0 < ProbabilityTheory.sampleVariance W :=
    ((wellDefinedCorr_arrheniusRateMatrix_iff hconn hcard W B hsymm).mp hwell).1
  have hvW_ne : ProbabilityTheory.sampleVariance W ≠ 0 := hvW.ne'
  set A : V → ℝ := barrierLogSum G B
  set vW : ℝ := ProbabilityTheory.sampleVariance W
  set vA : ℝ := ProbabilityTheory.sampleVariance A
  set r : ℝ := Real.sqrt (vA / vW)
  set ρhat : ℝ := ProbabilityTheory.empiricalCorrelation W A
  have hr_mul : ρhat * r = ProbabilityTheory.sampleCovariance W A / vW :=
    empiricalCorrelation_mul_sqrt_variance_div hvW
  have hr_sq : r ^ 2 = vA / vW :=
    Real.sq_sqrt (div_nonneg (ProbabilityTheory.sampleVariance_nonneg A) hvW.le)
  have hcov_num : ProbabilityTheory.sampleCovariance W (fun i ↦ W i + A i) =
      vW * (1 + ρhat * r) := by
    rw [sampleCovariance_add_right, ProbabilityTheory.sampleCovariance_self, hr_mul]
    change vW + ProbabilityTheory.sampleCovariance W A =
      vW * (1 + ProbabilityTheory.sampleCovariance W A / vW)
    field_simp [hvW_ne]
  have hvar_den : ProbabilityTheory.sampleVariance (fun i ↦ W i + A i) =
      vW * (1 + 2 * ρhat * r + r ^ 2) := by
    rw [sampleVariance_add, mul_assoc 2 ρhat r, hr_mul, hr_sq]
    change vW + 2 * ProbabilityTheory.sampleCovariance W A + vA =
      vW * (1 + 2 * (ProbabilityTheory.sampleCovariance W A / vW) + vA / vW)
    field_simp [hvW_ne]
  have hquad_nonneg : 0 ≤ 1 + 2 * ρhat * r + r ^ 2 := by
    have hnonneg : 0 ≤ vW * (1 + 2 * ρhat * r + r ^ 2) := by
      rw [← hvar_den]
      exact ProbabilityTheory.sampleVariance_nonneg _
    exact nonneg_of_mul_nonneg_right hnonneg hvW
  have hstd_prod : ProbabilityTheory.sampleStdDev W *
      ProbabilityTheory.sampleStdDev (fun i ↦ W i + A i) =
      vW * Real.sqrt (1 + 2 * ρhat * r + r ^ 2) := by
    rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleStdDev_def, hvar_den,
      Real.sqrt_mul hvW.le, ← mul_assoc, Real.mul_self_sqrt hvW.le]
  rw [localGlobalCorr_arrheniusRateMatrix_eq hconn hcard W B hsymm,
    ProbabilityTheory.empiricalCorrelation_def, hcov_num, hstd_prod,
    mul_div_mul_left _ _ hvW_ne]

/-- Strict positivity of the quadratic factor `1 + 2 ρ̂ r + r^2` under `WellDefinedCorr`. -/
theorem one_add_two_mul_corr_mul_ratio_add_sq_pos {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B)) :
    0 < 1 + 2 * ProbabilityTheory.empiricalCorrelation W (barrierLogSum G B) *
      Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
        ProbabilityTheory.sampleVariance W) +
      (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
        ProbabilityTheory.sampleVariance W)) ^ 2 := by
  obtain ⟨hvW, hvWA⟩ := (wellDefinedCorr_arrheniusRateMatrix_iff hconn hcard W B hsymm).mp hwell
  have hvW_ne : ProbabilityTheory.sampleVariance W ≠ 0 := hvW.ne'
  set A : V → ℝ := barrierLogSum G B
  set vW : ℝ := ProbabilityTheory.sampleVariance W
  set vA : ℝ := ProbabilityTheory.sampleVariance A
  set r : ℝ := Real.sqrt (vA / vW)
  set ρhat : ℝ := ProbabilityTheory.empiricalCorrelation W A
  have hr_mul : ρhat * r = ProbabilityTheory.sampleCovariance W A / vW :=
    empiricalCorrelation_mul_sqrt_variance_div hvW
  have hr_sq : r ^ 2 = vA / vW :=
    Real.sq_sqrt (div_nonneg (ProbabilityTheory.sampleVariance_nonneg A) hvW.le)
  have hvar_den : ProbabilityTheory.sampleVariance (fun i ↦ W i + A i) =
      vW * (1 + 2 * ρhat * r + r ^ 2) := by
    rw [sampleVariance_add, mul_assoc 2 ρhat r, hr_mul, hr_sq]
    change vW + 2 * ProbabilityTheory.sampleCovariance W A + vA =
      vW * (1 + 2 * (ProbabilityTheory.sampleCovariance W A / vW) + vA / vW)
    field_simp [hvW_ne]
  rw [hvar_den] at hvWA
  exact pos_of_mul_pos_right hvWA hvW.le

/-- When `r ≤ 1`, the local--global correlation `ρ(Arr_G(W, B))` is nonnegative. -/
theorem localGlobalCorr_nonneg_of_ratio_le_one {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B))
    (hr : Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W) ≤ 1) :
    0 ≤ localGlobalCorr (arrheniusRateMatrix G W B) := by
  rw [localGlobalCorr_arrheniusRateMatrix_eq_formula hconn hcard W B hsymm hwell]
  set r : ℝ := Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
    ProbabilityTheory.sampleVariance W)
  set ρhat : ℝ := ProbabilityTheory.empiricalCorrelation W (barrierLogSum G B)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hρhat_ge : -1 ≤ ρhat := (abs_le.mp (ProbabilityTheory.abs_empiricalCorrelation_le_one _ _)).1
  have hnum : 0 ≤ 1 + ρhat * r := by nlinarith
  exact div_nonneg hnum (Real.sqrt_nonneg _)

/-- When `r ≤ 1`, `1 - r^2 ≤ ρ(Arr_G(W, B))^2` via `(1 + ρ̂ r)^2 - (1 - r^2)(1 + 2 ρ̂ r + r^2) =
r^2 (ρ̂ + r)^2 ≥ 0`. -/
theorem one_sub_ratio_sq_le_sq_localGlobalCorr_of_ratio_le_one {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B))
    (hr : Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W) ≤ 1) :
    1 - (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W)) ^ 2 ≤
      (localGlobalCorr (arrheniusRateMatrix G W B)) ^ 2 := by
  have hden_pos := one_add_two_mul_corr_mul_ratio_add_sq_pos hconn hcard W B hsymm hwell
  rw [localGlobalCorr_arrheniusRateMatrix_eq_formula hconn hcard W B hsymm hwell, div_pow,
    Real.sq_sqrt hden_pos.le, le_div_iff₀ hden_pos]
  set r : ℝ := Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
    ProbabilityTheory.sampleVariance W)
  set ρhat : ℝ := ProbabilityTheory.empiricalCorrelation W (barrierLogSum G B)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ 1 := hr
  have hid : (1 + ρhat * r) ^ 2 - (1 - r ^ 2) * (1 + 2 * ρhat * r + r ^ 2) =
      (r * (ρhat + r)) ^ 2 := by ring
  have hsq : 0 ≤ (r * (ρhat + r)) ^ 2 := sq_nonneg _
  linarith

/-- When `r ≤ 1`, `1 - r^2 ≤ ρ(Arr_G(W, B))`. -/
theorem one_sub_ratio_sq_le_localGlobalCorr_of_ratio_le_one {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B))
    (hr : Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W) ≤ 1) :
    1 - (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W)) ^ 2 ≤
      localGlobalCorr (arrheniusRateMatrix G W B) := by
  have h0 : 0 ≤ localGlobalCorr (arrheniusRateMatrix G W B) :=
    localGlobalCorr_nonneg_of_ratio_le_one hconn hcard W B hsymm hwell hr
  have h1 : localGlobalCorr (arrheniusRateMatrix G W B) ≤ 1 :=
    (abs_le.mp (abs_localGlobalCorr_le_one _)).2
  have hsq : localGlobalCorr (arrheniusRateMatrix G W B) ^ 2 ≤
      localGlobalCorr (arrheniusRateMatrix G W B) := by nlinarith
  exact (one_sub_ratio_sq_le_sq_localGlobalCorr_of_ratio_le_one
    hconn hcard W B hsymm hwell hr).trans hsq

/-- Decomposition `ρ = ρ₊ + ρ · 1_{ρ < 0}` of the local--global correlation into nonnegative and
strictly negative parts. -/
theorem localGlobalCorr_eq_posPart_add_negPart (Q : Matrix V V ℝ) :
    localGlobalCorr Q =
      (if 0 ≤ localGlobalCorr Q then localGlobalCorr Q else 0) +
        (if localGlobalCorr Q < 0 then localGlobalCorr Q else 0) := by
  split_ifs <;> linarith

/-- Indicator-split lower bound `1 - r^2 - 1_{r > 1} ≤ ρ(Arr_G(W, B))` matching Eqs.
`\label{eq:conditionalErho}`–`\label{eq:rho 2r2}`. -/
theorem one_sub_ratio_sq_sub_indicator_le_localGlobalCorr {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B)) :
    1 - (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W)) ^ 2 -
      (if 1 < Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
        ProbabilityTheory.sampleVariance W) then (1 : ℝ) else 0) ≤
      localGlobalCorr (arrheniusRateMatrix G W B) := by
  rw [localGlobalCorr_eq_posPart_add_negPart]
  set r : ℝ := Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
    ProbabilityTheory.sampleVariance W)
  set ρ : ℝ := localGlobalCorr (arrheniusRateMatrix G W B)
  have hρ_ge : -1 ≤ ρ := (abs_le.mp (abs_localGlobalCorr_le_one _)).1
  rcases le_or_gt r 1 with hr | hr
  · have hρ0 : 0 ≤ ρ := localGlobalCorr_nonneg_of_ratio_le_one hconn hcard W B hsymm hwell hr
    have hnot_gt : ¬ 1 < r := not_lt.mpr hr
    have hnot_lt : ¬ ρ < 0 := not_lt.mpr hρ0
    simp only [hnot_gt, hρ0, hnot_lt, ↓reduceIte, sub_zero, add_zero]
    exact one_sub_ratio_sq_le_localGlobalCorr_of_ratio_le_one hconn hcard W B hsymm hwell hr
  · have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : 1 < r ^ 2 := by nlinarith
    simp only [hr, ↓reduceIte]
    split_ifs <;> linarith

/-- Deterministic lower bound `1 - 2 r^2 ≤ ρ(Arr_G(W, B))` valid for all `r ≥ 0` under
`WellDefinedCorr`. -/
theorem one_sub_two_mul_ratio_sq_le_localGlobalCorr {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i)
    (hwell : WellDefinedCorr (arrheniusRateMatrix G W B)) :
    1 - 2 * (Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
      ProbabilityTheory.sampleVariance W)) ^ 2 ≤
      localGlobalCorr (arrheniusRateMatrix G W B) := by
  set r : ℝ := Real.sqrt (ProbabilityTheory.sampleVariance (barrierLogSum G B) /
    ProbabilityTheory.sampleVariance W)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hind_le : (if 1 < r then (1 : ℝ) else 0) ≤ r ^ 2 := by
    split_ifs with hr
    · nlinarith
    · exact sq_nonneg r
  have h1 := one_sub_ratio_sq_sub_indicator_le_localGlobalCorr hconn hcard W B hsymm hwell
  linarith

end CorrelationFormula

/-! ### 3. Proposition 3.1: lower bound on expected correlation -/

section Proposition31

variable {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]

private lemma aemeasurable_finset_sum {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  have h := Finset.aemeasurable_sum s hf
  have heq : (∑ i ∈ s, f i) = fun ω ↦ ∑ i ∈ s, f i ω := by
    ext ω
    simp
  rwa [heq] at h

private lemma aemeasurable_barrierLogSum {P : Measure Ω} {G : SimpleGraph V}
    {B : Ω → V → V → ℝ} (hB_meas : ∀ i j, G.Adj i j → AEMeasurable (fun ω ↦ B ω i j) P)
    (i : V) :
    AEMeasurable (fun ω ↦ barrierLogSum G (B ω) i) P := by
  classical
  have hfun : (fun ω ↦ barrierLogSum G (B ω) i) =
      fun ω ↦ Real.log (∑ j ∈ G.neighborFinset i, Real.exp (-B ω i j)) := by
    ext ω
    rw [barrierLogSum_def, Finset.logSumExp_def]
  rw [hfun]
  refine Real.measurable_log.comp_aemeasurable
    (aemeasurable_finset_sum (G.neighborFinset i) fun j hj ↦ ?_)
  exact Real.measurable_exp.comp_aemeasurable
    (hB_meas i j ((mem_neighborFinset G i j).mp hj)).neg

private lemma aemeasurable_sampleMean {P : Measure Ω} {x : Ω → V → ℝ}
    (hx : ∀ i, AEMeasurable (fun ω ↦ x ω i) P) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.sampleMean (x ω)) P := by
  have hfun : (fun ω ↦ ProbabilityTheory.sampleMean (x ω)) =
      fun ω ↦ (∑ i : V, x ω i) / (Fintype.card V : ℝ) := by
    ext ω
    exact ProbabilityTheory.sampleMean_apply (x ω)
  rw [hfun]
  exact (aemeasurable_finset_sum (Finset.univ : Finset V) fun i _ ↦ hx i).div_const _

private lemma aemeasurable_centerVec {P : Measure Ω} {x : Ω → V → ℝ}
    (hx : ∀ i, AEMeasurable (fun ω ↦ x ω i) P) (i : V) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.centerVec (x ω) i) P :=
  (hx i).sub (aemeasurable_sampleMean hx)

private lemma aemeasurable_sampleCovariance {P : Measure Ω} {x y : Ω → V → ℝ}
    (hx : ∀ i, AEMeasurable (fun ω ↦ x ω i) P) (hy : ∀ i, AEMeasurable (fun ω ↦ y ω i) P) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.sampleCovariance (x ω) (y ω)) P := by
  have hfun : (fun ω ↦ ProbabilityTheory.sampleCovariance (x ω) (y ω)) =
      fun ω ↦ (∑ i : V, ProbabilityTheory.centerVec (x ω) i *
        ProbabilityTheory.centerVec (y ω) i) / (Fintype.card V : ℝ) := by
    ext ω
    exact ProbabilityTheory.sampleCovariance_eq_sum_centerVec (x ω) (y ω)
  rw [hfun]
  refine (aemeasurable_finset_sum (Finset.univ : Finset V) fun i _ ↦ ?_).div_const _
  exact (aemeasurable_centerVec hx i).mul (aemeasurable_centerVec hy i)

private lemma aemeasurable_sampleStdDev {P : Measure Ω} {x : Ω → V → ℝ}
    (hx : ∀ i, AEMeasurable (fun ω ↦ x ω i) P) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.sampleStdDev (x ω)) P := by
  have hfun : (fun ω ↦ ProbabilityTheory.sampleStdDev (x ω)) =
      fun ω ↦ Real.sqrt (ProbabilityTheory.sampleCovariance (x ω) (x ω)) := by
    ext ω
    rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleCovariance_self]
  rw [hfun]
  exact (aemeasurable_sampleCovariance hx hx).sqrt

private lemma aemeasurable_empiricalCorrelation {P : Measure Ω} {x y : Ω → V → ℝ}
    (hx : ∀ i, AEMeasurable (fun ω ↦ x ω i) P) (hy : ∀ i, AEMeasurable (fun ω ↦ y ω i) P) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.empiricalCorrelation (x ω) (y ω)) P := by
  have hfun : (fun ω ↦ ProbabilityTheory.empiricalCorrelation (x ω) (y ω)) =
      fun ω ↦ ProbabilityTheory.sampleCovariance (x ω) (y ω) /
        (ProbabilityTheory.sampleStdDev (x ω) * ProbabilityTheory.sampleStdDev (y ω)) := by
    ext ω
    exact ProbabilityTheory.empiricalCorrelation_def (x ω) (y ω)
  rw [hfun]
  exact (aemeasurable_sampleCovariance hx hy).div
    ((aemeasurable_sampleStdDev hx).mul (aemeasurable_sampleStdDev hy))

/-- Almost-everywhere measurability of `ω ↦ localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω))`
on a connected graph `G` with `|V| ≥ 2` and symmetric barriers `B`. -/
theorem aemeasurable_localGlobalCorr_arrheniusRateMatrix {P : Measure Ω} {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hsymm : ∀ ω i j, G.Adj i j → B ω i j = B ω j i)
    (hW_meas : ∀ i, AEMeasurable (fun ω ↦ W ω i) P)
    (hB_meas : ∀ i j, G.Adj i j → AEMeasurable (fun ω ↦ B ω i j) P) :
    AEMeasurable (fun ω ↦ localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω))) P := by
  have hfun : (fun ω ↦ localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω))) =
      fun ω ↦ ProbabilityTheory.empiricalCorrelation (W ω)
        (fun i ↦ W ω i + barrierLogSum G (B ω) i) := by
    ext ω
    exact localGlobalCorr_arrheniusRateMatrix_eq hconn hcard (W ω) (B ω) (hsymm ω)
  rw [hfun]
  exact aemeasurable_empiricalCorrelation hW_meas
    (fun i ↦ (hW_meas i).add (aemeasurable_barrierLogSum hB_meas i))

/-- Proposition 3.1 (`\label{prop: first part}`): for a connected graph `G` with `n ≥ 2` vertices
and symmetric barriers `B` such that `ρ(Arr_G(W, B))` is a.s. well defined,
`E[ρ] ≥ 1 - 2 E[Var(A_I) / Var(W_I)]`. -/
theorem expected_localGlobalCorr_ge_one_sub_two_mul_expected_variance_ratio
    {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {W : Ω → V → ℝ} {B : Ω → V → V → ℝ}
    (hsymm : ∀ ω i j, G.Adj i j → B ω i j = B ω j i)
    (hW_meas : ∀ i, AEMeasurable (fun ω ↦ W ω i) P)
    (hB_meas : ∀ i j, G.Adj i j → AEMeasurable (fun ω ↦ B ω i j) P)
    (hwell : ∀ᵐ ω ∂P, WellDefinedCorr (arrheniusRateMatrix G (W ω) (B ω)))
    (hint : Integrable
      (fun ω ↦ ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
        ProbabilityTheory.sampleVariance (W ω)) P) :
    1 - 2 * ∫ ω, ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
        ProbabilityTheory.sampleVariance (W ω) ∂P ≤
      ∫ ω, localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω)) ∂P := by
  let f : Ω → ℝ := fun ω ↦
    ProbabilityTheory.sampleVariance (barrierLogSum G (B ω)) /
      ProbabilityTheory.sampleVariance (W ω)
  let g : Ω → ℝ := fun ω ↦ localGlobalCorr (arrheniusRateMatrix G (W ω) (B ω))
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦
    div_nonneg (ProbabilityTheory.sampleVariance_nonneg _)
      (ProbabilityTheory.sampleVariance_nonneg _)
  have hae : ∀ᵐ ω ∂P, 1 - 2 * f ω ≤ g ω := by
    filter_upwards [hwell] with ω hω
    have hsq : (Real.sqrt (f ω)) ^ 2 = f ω := Real.sq_sqrt (hf_nonneg ω)
    simpa only [f, g, hsq] using
      one_sub_two_mul_ratio_sq_le_localGlobalCorr hconn hcard (W ω) (B ω) (hsymm ω) hω
  have hg_meas : AEMeasurable g P :=
    aemeasurable_localGlobalCorr_arrheniusRateMatrix hconn hcard hsymm hW_meas hB_meas
  have hdom : Integrable (fun ω ↦ 1 + 2 * f ω) P :=
    (integrable_const (1 : ℝ)).add (hint.const_mul 2)
  have hg_int : Integrable g P := by
    refine hdom.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    have hbd := abs_le.mp (abs_localGlobalCorr_le_one (arrheniusRateMatrix G (W ω) (B ω)))
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ f ω := hf_nonneg ω
      linarith [hbd.1]
    · have : 0 ≤ f ω := hf_nonneg ω
      linarith [hbd.2]
  have hint_mono : ∫ ω, (1 - 2 * f ω) ∂P ≤ ∫ ω, g ω ∂P :=
    integral_mono_ae ((integrable_const (1 : ℝ)).sub (hint.const_mul 2)) hg_int hae
  have hlhs : ∫ ω, (1 - 2 * f ω) ∂P = 1 - 2 * ∫ ω, f ω ∂P := by
    rw [integral_sub (integrable_const (1 : ℝ)) (hint.const_mul 2), integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
  linarith

end Proposition31

/-! ### 4. Cauchy--Schwarz decoupling bound for `E[Y * U]` -/

section CauchySchwarzDecoupling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cauchy--Schwarz decoupling bound (`\label{eq:split_r^2}` & `\label{eq:r2_starting_point}`):
for square-integrable `Y, U` on a probability space with `Y ≥ 0` a.e.,
`E[Y * U] ≤ E[Y] * E[U] + √(E[Y^2] * (2 * Var(U)))`. -/
theorem integral_mul_le_integral_mul_add_sqrt_two_mul_variance
    {P : Measure Ω} [IsProbabilityMeasure P] {Y U : Ω → ℝ}
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hY : MemLp Y 2 P) (hU : MemLp U 2 P) :
    ∫ ω, Y ω * U ω ∂P ≤
      (∫ ω, Y ω ∂P) * (∫ ω, U ω ∂P) +
        Real.sqrt ((∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P)) := by
  set μ : ℝ := ∫ ω, U ω ∂P
  let V : Ω → ℝ := fun ω ↦ U ω - μ
  let absV : Ω → ℝ := fun ω ↦ |U ω - μ|
  have hV : MemLp V 2 P := hU.sub (memLp_const μ)
  have habsV : MemLp absV 2 P := hV.norm
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hYV_int : Integrable (fun ω ↦ Y ω * V ω) P := hY.integrable_mul hV
  have hYabsV_int : Integrable (fun ω ↦ Y ω * absV ω) P := hY.integrable_mul habsV
  have hsplit : (fun ω ↦ Y ω * U ω) = fun ω ↦ Y ω * μ + Y ω * V ω := by
    ext ω
    simp only [V]
    ring
  have hint_eq : ∫ ω, Y ω * U ω ∂P = (∫ ω, Y ω ∂P) * μ + ∫ ω, Y ω * V ω ∂P := by
    rw [hsplit, integral_add (hY_int.mul_const μ) hYV_int, integral_mul_const]
  have hint_le_abs : ∫ ω, Y ω * V ω ∂P ≤ ∫ ω, Y ω * absV ω ∂P := by
    refine integral_mono_ae hYV_int hYabsV_int ?_
    filter_upwards [hY_nonneg] with ω hω
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hω
  have hcs_sq : (∫ ω, Y ω * absV ω ∂P) ^ 2 ≤
      (∫ ω, Y ω ^ 2 ∂P) * ∫ ω, absV ω ^ 2 ∂P :=
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY habsV
  have habsV_sq : (∫ ω, absV ω ^ 2 ∂P) = ProbabilityTheory.variance U P := by
    have hfun : (fun ω ↦ absV ω ^ 2) = fun ω ↦ (U ω - μ) ^ 2 := by
      ext ω
      exact sq_abs (U ω - μ)
    rw [hfun, ProbabilityTheory.variance_eq_integral hU.aemeasurable]
  have hY2_nonneg : 0 ≤ ∫ ω, Y ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hvar_nonneg : 0 ≤ ProbabilityTheory.variance U P :=
    ProbabilityTheory.variance_nonneg U P
  have hcs : ∫ ω, Y ω * absV ω ∂P ≤
      Real.sqrt ((∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P)) := by
    have hcs_sq' : (∫ ω, Y ω * absV ω ∂P) ^ 2 ≤
        (∫ ω, Y ω ^ 2 ∂P) * (2 * ProbabilityTheory.variance U P) := by
      rw [habsV_sq] at hcs_sq
      nlinarith
    exact Real.le_sqrt_of_sq_le hcs_sq'
  linarith

end CauchySchwarzDecoupling

end Papers.arxiv_2508_04501
