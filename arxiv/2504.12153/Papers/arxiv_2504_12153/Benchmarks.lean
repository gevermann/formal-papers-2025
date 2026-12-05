module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, "Central-Upwind Scheme for
the Phase-Transition Traffic Flow Model", arXiv:2504.12153, https://arxiv.org/abs/2504.12153.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_12153/README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_12153.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase-Transition Traffic Flow Numerical Benchmarks

Formalization of the numerical benchmark setups, Courant–Friedrichs–Lewy (CFL) parameters, Table 2
Riemann test data, and Examples 1–4 initial/boundary conditions from Section 4 of Chu, Kurganov,
Mohammadian, and Zheng (`arXiv:2504.12153`).

## Main declarations

- `cflNumber`, `cflNumber_def`, `cflNumber_pos`, `cflNumber_le_one`,
  `satisfiesCFLCondition_table1_cflNumber`, `satisfiesCFLCondition_table1_dx_200`,
  `satisfiesCFLCondition_table1_dx_25`, `satisfiesCFLCondition_table1_dx_5`,
  `satisfiesCFLCondition_table1_dx_five_fourths`, `rhoCrC_table1Params_bounds`.
- `table2Left`, `table2Left_def`, `table2Right`, `table2Right_def`, `table2LeftSpeed`,
  `table2LeftSpeed_def`, `table2RightSpeed`, `table2RightSpeed_def`,
  `table2Left_mem_congestedDomain`, `table2Right_mem_congestedDomain`,
  `table2Right_5_upperBoundary_tol`, `table2Right_5_not_mem_congestedDomain`,
  `table2_freeFlow_q_close`, `table2_congested_speed_close`.
- `example1Init`, `example1Init_def`, `example1Init_of_lt`, `example1Init_of_ge`.
- `example2Init`, `example2Init_def`, `example2LeftBC`, `example2LeftBC_def`,
  `example2LeftBC_mem_freeFlowCurve`, `example2Init_mem_freeFlowCurve`,
  `example2Init_mem_congestedDomain`, `example2_middle_mem_congestedDomain`,
  `example2_right_mem_congestedDomain`, `example2_middle_speed_close`,
  `example2_right_speed_close`.
- `example3Init`, `example3Init_def`, `example3RightRho`, `example3RightRho_def`,
  `example3RightBC`, `example3RightBC_def`, `example3Init_mem_freeFlowCurve`,
  `example3Init_mem_congestedDomain`, `example3_congested_mem_congestedDomain`,
  `example3_congested_speed_close`.
- `example4Init`, `example4Init_def`, `example4RightRho`, `example4RightRho_def`,
  `example4RightBC`, `example4RightBC_def`, `example4Init_freeFlow_q_close`,
  `example4Init_mem_congestedDomain`, `example4_middle_mem_congestedDomain`,
  `example4_right_mem_congestedDomain`, `example4_middle_speed_close`,
  `example4_right_speed_close`, `example4RightBC_mem_freeFlowCurve`.

## Source correspondence

- `CKMZ_PTM_Revised.tex`:
  `\label{sec4}` (Section 4 numerical tests and CFL `0.4`), `\label{tab0}` (Table 1 parameters),
  `\label{tab1}` (Table 2, Tests 1–12), Example 1 (`x_0 = 40000`, `\Delta x \in \{200, 5\}`),
  Example 2 (`L = 10000`, `\Delta x \in \{25, 5/4\}`), Example 3 (note the source text sets
  $T_{\mathrm{final}} = 250$ at line 825 while plots and text run to $t = 500$), and Example 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace PhaseTransitionTraffic

private lemma table1Params_vMax : table1Params.vMax = 30 := rfl
private lemma table1Params_vcPlus : table1Params.vcPlus = 24 := rfl
private lemma table1Params_rhoMax : table1Params.rhoMax = 0.16 := rfl
private lemma table1Params_qStar : table1Params.qStar = 0.6 := rfl
private lemma table1Params_rhoCrF : table1Params.rhoCrF = 0.02 := rfl
private lemma table1Params_qPlus : table1Params.qPlus = 0.93186 := rfl
private lemma table1Params_qMinus : table1Params.qMinus = 0.18856 := rfl

private lemma mem_congestedDomain_table1_of_bounds {ρ q : ℝ}
    (hρf : 0.02 < ρ) (hρm : ρ ≤ 0.16)
    (hL2 : 0.6 + ((0.18856 - 0.6) / 0.16) * ρ ≤ q)
    (hL1 : q ≤ 0.6 + ((0.93186 - 0.6) / 0.16) * ρ)
    (hL3 : ρ < 0.16 → q ≤ (ρ * 0.16 * 24) / (0.16 - ρ)) :
    ![ρ, q] ∈ congestedDomain table1Params := by
  rw [mem_congestedDomain_iff, lowerBoundary_def, upperBoundary_def, congestedSpeedBound_def,
    table1Params_rhoCrF, table1Params_rhoMax, table1Params_qStar, table1Params_qMinus,
    table1Params_qPlus, table1Params_vcPlus]
  exact ⟨hρf, hρm, hL2, hL1, hL3⟩

private lemma abs_sub_freeFlowQ_table1_lt {ρ q ε : ℝ} (hρm : ρ < 0.16)
    (h : |q * (0.16 - ρ) - ρ * 0.16 * 30| < ε * (0.16 - ρ)) :
    |q - freeFlowQ table1Params ρ| < ε := by
  have hsub : 0 < 0.16 - ρ := sub_pos.mpr hρm
  rw [freeFlowQ_def, table1Params_rhoMax, table1Params_vMax]
  rw [show q - (ρ * 0.16 * 30) / (0.16 - ρ) =
    (q * (0.16 - ρ) - ρ * 0.16 * 30) / (0.16 - ρ) by field_simp [hsub.ne']]
  rwa [abs_div, abs_of_pos hsub, div_lt_iff₀ hsub]

private lemma abs_congestedSpeed_table1_sub_lt {ρ q v ε : ℝ} (hρ : 0 < ρ)
    (h : |(0.16 - ρ) * q - 0.16 * ρ * v| < ε * (0.16 * ρ)) :
    |congestedSpeed table1Params ρ q - v| < ε := by
  have hden : 0 < 0.16 * ρ := by positivity
  rw [congestedSpeed_def, table1Params_rhoMax]
  rw [show (1 - ρ / 0.16) * (q / ρ) - v =
    ((0.16 - ρ) * q - 0.16 * ρ * v) / (0.16 * ρ) by field_simp [hρ.ne']]
  rwa [abs_div, abs_of_pos hden, div_lt_iff₀ hden]

/-! ### 1. CFL Number, Mesh Sizes, and Critical Congested Density Bounds -/

/-- CFL number $\nu = 0.4$ used throughout Section 4 of Chu–Kurganov–Mohammadian–Zheng. -/
def cflNumber : ℝ := 0.4

theorem cflNumber_def : cflNumber = 0.4 := rfl

/-- Strict positivity of `cflNumber`: $0 < 0.4$. -/
theorem cflNumber_pos : 0 < cflNumber := by
  rw [cflNumber_def]; norm_num

/-- Upper unit bound on `cflNumber`: $0.4 \le 1$. -/
theorem cflNumber_le_one : cflNumber ≤ 1 := by
  rw [cflNumber_def]; norm_num

/-- For every positive spatial step $\Delta x > 0$, the explicit CFL step
$\Delta t = \nu\,\Delta x / V_{\max}$ with $\nu = 0.4$ and Table 1 wave speed $V_{\max}$
satisfies `SatisfiesCFLCondition`. -/
theorem satisfiesCFLCondition_table1_cflNumber {dx : ℝ} (hdx : 0 < dx) :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (cflNumber * dx / table1Params.vMax) dx table1Params.vMax cflNumber := by
  rw [← NumericalAnalysis.FiniteVolume.cflTimeStep_def]
  exact NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_cflTimeStep
    cflNumber_pos cflNumber_le_one hdx (TrafficFlowParams.IsAdmissible.vMax_pos (p := table1Params))

/-- Explicit CFL stability witness for Example 1 coarse mesh $\Delta x = 200$. -/
theorem satisfiesCFLCondition_table1_dx_200 :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (cflNumber * 200 / table1Params.vMax) 200 table1Params.vMax cflNumber :=
  satisfiesCFLCondition_table1_cflNumber (by norm_num)

/-- Explicit CFL stability witness for Examples 2–3 coarse mesh $\Delta x = 25$. -/
theorem satisfiesCFLCondition_table1_dx_25 :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (cflNumber * 25 / table1Params.vMax) 25 table1Params.vMax cflNumber :=
  satisfiesCFLCondition_table1_cflNumber (by norm_num)

/-- Explicit CFL stability witness for Example 1 reference mesh $\Delta x = 5$. -/
theorem satisfiesCFLCondition_table1_dx_5 :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (cflNumber * 5 / table1Params.vMax) 5 table1Params.vMax cflNumber :=
  satisfiesCFLCondition_table1_cflNumber (by norm_num)

/-- Explicit CFL stability witness for Examples 2–3 reference mesh $\Delta x = 5/4$. -/
theorem satisfiesCFLCondition_table1_dx_five_fourths :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (cflNumber * (5 / 4) / table1Params.vMax) (5 / 4) table1Params.vMax cflNumber :=
  satisfiesCFLCondition_table1_cflNumber (by norm_num)

/-- Tight rational enclosure $0.023 < \rho^c_{\mathrm{cr}} < 0.0232$ for Table 1 parameters. -/
theorem rhoCrC_table1Params_bounds :
    0.023 < rhoCrC table1Params ∧ rhoCrC table1Params < 0.0232 := by
  rw [rhoCrC_def, table1Params_rhoMax, table1Params_qStar, table1Params_vcPlus, table1Params_qPlus]
  set D : ℝ := (0.16 * 24 + 2 * 0.6 - 0.93186) ^ 2 + 4 * (0.93186 - 0.6) * 0.6
  have hS_lo : 4.2 < Real.sqrt D := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by dsimp [D]; norm_num)
  have hS_hi : Real.sqrt D < 4.21 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.21)]
    exact Real.sqrt_lt_sqrt (by dsimp [D]; norm_num) (by dsimp [D]; norm_num)
  have hden : 0 < 0.16 * 24 + 2 * 0.6 - 0.93186 + Real.sqrt D := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> linarith

/-! ### 2. Table 2 Riemann Benchmarks (Tests 1–12) -/

/-- Left-hand initial states $(\rho_L, q^* + (q_L - q^*))$ for Tests 1–12 in Table 2. -/
def table2Left (i : Fin 12) : Fin 2 → ℝ :=
  match i with
  | 0 | 1 => ![0.011, 0.6 - 0.2456]
  | 2 => ![0.0075, 0.6 - 0.3639]
  | 3 | 4 => ![0.001, 0.6 - 0.5698]
  | 5 => ![0.128, 0.6 - 0.3291]
  | 6 => ![0.0375, 0.6 + 0.07778]
  | 7 => ![0.0825, 0.6 + 0.1684]
  | 8 => ![0.0775, 0.6 + 0.0906]
  | 9 => ![0.0675, 0.6 + 0.02324]
  | 10 => ![0.0625, 0.6 - 0.1149]
  | 11 => ![0.0875, 0.6 - 0.02175]

theorem table2Left_def (i : Fin 12) :
    table2Left i = match i with
      | 0 | 1 => ![0.011, 0.6 - 0.2456] | 2 => ![0.0075, 0.6 - 0.3639]
      | 3 | 4 => ![0.001, 0.6 - 0.5698] | 5 => ![0.128, 0.6 - 0.3291]
      | 6 => ![0.0375, 0.6 + 0.07778] | 7 => ![0.0825, 0.6 + 0.1684]
      | 8 => ![0.0775, 0.6 + 0.0906] | 9 => ![0.0675, 0.6 + 0.02324]
      | 10 => ![0.0625, 0.6 - 0.1149] | 11 => ![0.0875, 0.6 - 0.02175] := rfl

/-- Right-hand initial states $(\rho_R, q^* + (q_R - q^*))$ for Tests 1–12 in Table 2. -/
def table2Right (i : Fin 12) : Fin 2 → ℝ :=
  match i with
  | 0 => ![0.0825, 0.6 + 0.1684]
  | 1 => ![0.0775, 0.6 + 0.0906]
  | 2 => ![0.0675, 0.6 + 0.02325]
  | 3 => ![0.0625, 0.6 - 0.1149]
  | 4 => ![0.0875, 0.6 - 0.02175]
  | 5 => ![0.0375, 0.6 + 0.07778]
  | 6 => ![0.128, 0.6 - 0.3291]
  | 7 | 8 => ![0.011, 0.6 - 0.2456]
  | 9 => ![0.0075, 0.6 - 0.3639]
  | 10 | 11 => ![0.001, 0.6 - 0.5698]

theorem table2Right_def (i : Fin 12) :
    table2Right i = match i with
      | 0 => ![0.0825, 0.6 + 0.1684] | 1 => ![0.0775, 0.6 + 0.0906]
      | 2 => ![0.0675, 0.6 + 0.02325] | 3 => ![0.0625, 0.6 - 0.1149]
      | 4 => ![0.0875, 0.6 - 0.02175] | 5 => ![0.0375, 0.6 + 0.07778]
      | 6 => ![0.128, 0.6 - 0.3291] | 7 | 8 => ![0.011, 0.6 - 0.2456]
      | 9 => ![0.0075, 0.6 - 0.3639] | 10 | 11 => ![0.001, 0.6 - 0.5698] := rfl

/-- Reported left-side traffic speeds $V_L$ for Tests 1–12 in Table 2. -/
def table2LeftSpeed (i : Fin 12) : ℝ :=
  match i with
  | 0 | 1 | 2 | 3 | 4 => 30
  | 5 => 0.42321 | 6 => 13.838 | 7 => 4.5113 | 8 => 4.5945 | 9 => 5.338
  | 10 => 4.73 | 11 => 2.9945

theorem table2LeftSpeed_def (i : Fin 12) :
    table2LeftSpeed i = match i with
      | 0 | 1 | 2 | 3 | 4 => 30 | 5 => 0.42321 | 6 => 13.838 | 7 => 4.5113
      | 8 => 4.5945 | 9 => 5.338 | 10 => 4.73 | 11 => 2.9945 := rfl

/-- Reported right-side traffic speeds $V_R$ for Tests 1–12 in Table 2. -/
def table2RightSpeed (i : Fin 12) : ℝ :=
  match i with
  | 0 => 4.5113 | 1 => 4.5945 | 2 => 5.338 | 3 => 4.73 | 4 => 2.9945
  | 5 => 13.838 | 6 => 0.42321
  | 7 | 8 | 9 | 10 | 11 => 30

theorem table2RightSpeed_def (i : Fin 12) :
    table2RightSpeed i = match i with
      | 0 => 4.5113 | 1 => 4.5945 | 2 => 5.338 | 3 => 4.73 | 4 => 2.9945
      | 5 => 13.838 | 6 => 0.42321 | 7 | 8 | 9 | 10 | 11 => 30 := rfl

/-- All congested left states in Table 2 except Test 7 (`i = 6`) lie strictly inside
`congestedDomain table1Params`. -/
theorem table2Left_mem_congestedDomain {i : Fin 12} (hi : 5 ≤ i) (hne : i ≠ 6) :
    table2Left i ∈ congestedDomain table1Params := by
  fin_cases i <;>
    first
    | exact absurd hi (by decide)
    | exact absurd rfl hne
    | exact mem_congestedDomain_table1_of_bounds
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- All congested right states in Table 2 except Test 6 (`i = 5`) lie strictly inside
`congestedDomain table1Params`. -/
theorem table2Right_mem_congestedDomain {i : Fin 12} (hi : i ≤ 4 ∨ i = 6) :
    table2Right i ∈ congestedDomain table1Params := by
  fin_cases i <;>
    first
    | exact absurd hi (by decide)
    | exact mem_congestedDomain_table1_of_bounds
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- Five-digit decimal rounding of Table 1's $q^+ = 0.93186$ and Table 2's $q - q^* = 0.07778$
places the state $(0.0375, 0.67778)$ (Test 6R and Test 7L) above $L_1(0.0375)$ by $3.125 \times
10^{-7} \in (0, 10^{-6})$. -/
theorem table2Right_5_upperBoundary_tol :
    0 < table2Right 5 1 - upperBoundary table1Params 0.0375 ∧
      table2Right 5 1 - upperBoundary table1Params 0.0375 < 1e-6 := by
  dsimp only [table2Right]
  rw [upperBoundary_def, table1Params_qStar, table1Params_qPlus, table1Params_rhoMax]
  norm_num

/-- Because $(0.0375, 0.67778)$ slightly exceeds $L_1(0.0375)$, Test 6R (and Test 7L) does not
strictly belong to `congestedDomain table1Params`. -/
theorem table2Right_5_not_mem_congestedDomain :
    table2Right 5 ∉ congestedDomain table1Params := by
  intro h
  rw [mem_congestedDomain_iff] at h
  have htol := table2Right_5_upperBoundary_tol.1
  dsimp only [table2Right] at h htol
  have h0 : (![0.0375, 0.6 + 0.07778] : Fin 2 → ℝ) 0 = 0.0375 := rfl
  have h1 : (![0.0375, 0.6 + 0.07778] : Fin 2 → ℝ) 1 = 0.6 + 0.07778 := rfl
  rw [h0, h1] at h; rw [h1] at htol
  linarith [h.2.2.2.1]

/-- All free-flow states in Table 2 (Tests 1L–5L and 8R–12R) have
$\rho \in [0, \rho^f_{\mathrm{cr}}]$ and reported $q$ within $10^{-4}$ of `freeFlowQ`. -/
theorem table2_freeFlow_q_close :
    (∀ i : Fin 12, i ≤ 4 →
      0 ≤ table2Left i 0 ∧ table2Left i 0 ≤ table1Params.rhoCrF ∧
        |table2Left i 1 - freeFlowQ table1Params (table2Left i 0)| < 1e-4) ∧
    (∀ i : Fin 12, 7 ≤ i →
      0 ≤ table2Right i 0 ∧ table2Right i 0 ≤ table1Params.rhoCrF ∧
        |table2Right i 1 - freeFlowQ table1Params (table2Right i 0)| < 1e-4) := by
  constructor
  · intro i hi
    fin_cases i <;>
      first
      | exact absurd hi (by decide)
      | ( dsimp only [table2Left]
          rw [table1Params_rhoCrF]
          exact ⟨by norm_num, by norm_num,
            abs_sub_freeFlowQ_table1_lt (by norm_num) (by norm_num)⟩ )
  · intro i hi
    fin_cases i <;>
      first
      | exact absurd hi (by decide)
      | ( dsimp only [table2Right]
          rw [table1Params_rhoCrF]
          exact ⟨by norm_num, by norm_num,
            abs_sub_freeFlowQ_table1_lt (by norm_num) (by norm_num)⟩ )

/-- All 14 congested entries in Table 2 (Tests 1R–5R, 6L, 6R, 7L, 7R, 8L–12L) have model speed
`congestedSpeed table1Params ρ q` within $10^{-3}$ of the reported speed $V$. -/
theorem table2_congested_speed_close :
    (∀ i : Fin 12, 5 ≤ i →
      |congestedSpeed table1Params (table2Left i 0) (table2Left i 1) -
        table2LeftSpeed i| < 1e-3) ∧
    (∀ i : Fin 12, i ≤ 6 →
      |congestedSpeed table1Params (table2Right i 0) (table2Right i 1) -
        table2RightSpeed i| < 1e-3) := by
  constructor
  · intro i hi
    fin_cases i <;>
      first
      | exact absurd hi (by decide)
      | ( dsimp only [table2Left, table2LeftSpeed]
          exact abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num) )
  · intro i hi
    fin_cases i <;>
      first
      | exact absurd hi (by decide)
      | ( dsimp only [table2Right, table2RightSpeed]
          exact abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num) )

/-! ### 3. Example 1 (Riemann Initial Data) -/

/-- Riemann initial data $\mathbf{U}(x, 0)$ for Example 1 with discontinuity at $x_0 = 40000$. -/
noncomputable def example1Init (uL uR : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  if x < 40000 then uL else uR

theorem example1Init_def (uL uR : Fin 2 → ℝ) (x : ℝ) :
    example1Init uL uR x = if x < 40000 then uL else uR := rfl

/-- Evaluation of `example1Init` to the left of $x_0 = 40000$. -/
theorem example1Init_of_lt {uL uR : Fin 2 → ℝ} {x : ℝ} (hx : x < 40000) :
    example1Init uL uR x = uL := by
  rw [example1Init_def]; split_ifs; rfl

/-- Evaluation of `example1Init` at or to the right of $x_0 = 40000$. -/
theorem example1Init_of_ge {uL uR : Fin 2 → ℝ} {x : ℝ} (hx : 40000 ≤ x) :
    example1Init uL uR x = uR := by
  rw [example1Init_def]; split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

/-! ### 4. Example 2 (Three-Piece Initial Data and Left Free-Flow Boundary Condition) -/

/-- Three-piece initial condition $(\rho(x, 0), q(x, 0))$ on $[0, 10000]$ for Example 2. -/
noncomputable def example2Init (x : ℝ) : Fin 2 → ℝ :=
  if x ≤ 10000 / 3 then ![0.01, 0.6 - 0.28]
  else if x ≤ 20000 / 3 then ![0.03, 0.6 + 0.0546]
  else ![0.04, 0.6 + 0.03]

theorem example2Init_def (x : ℝ) :
    example2Init x =
      if x ≤ 10000 / 3 then ![0.01, 0.6 - 0.28]
      else if x ≤ 20000 / 3 then ![0.03, 0.6 + 0.0546]
      else ![0.04, 0.6 + 0.03] := rfl

/-- Constant left-end Dirichlet boundary state at $x = 0$ for Example 2. -/
noncomputable def example2LeftBC : Fin 2 → ℝ :=
  ![0.01, (0.01 * table1Params.vMax) / (1 - 0.01 / table1Params.rhoMax)]

theorem example2LeftBC_def :
    example2LeftBC =
      ![0.01, (0.01 * table1Params.vMax) / (1 - 0.01 / table1Params.rhoMax)] := rfl

/-- The Example 2 left boundary condition lies exactly on `freeFlowCurve table1Params`. -/
theorem example2LeftBC_mem_freeFlowCurve :
    example2LeftBC ∈ freeFlowCurve table1Params := by
  rw [example2LeftBC_def, mem_freeFlowCurve_iff]
  rw [freeFlowQ_def, table1Params_rhoCrF, table1Params_vMax, table1Params_rhoMax]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- The Example 2 initial free-flow region ($x \le 10000/3$) lies on
`freeFlowCurve table1Params`. -/
theorem example2Init_mem_freeFlowCurve {x : ℝ} (hx : x ≤ 10000 / 3) :
    example2Init x ∈ freeFlowCurve table1Params := by
  rw [example2Init_def]; split_ifs
  rw [mem_freeFlowCurve_iff, freeFlowQ_def, table1Params_rhoCrF, table1Params_vMax,
    table1Params_rhoMax]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- The Example 2 middle state $(0.03, 0.6 + 0.0546)$ lies in `congestedDomain table1Params`. -/
theorem example2_middle_mem_congestedDomain :
    ![0.03, 0.6 + 0.0546] ∈ congestedDomain table1Params :=
  mem_congestedDomain_table1_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- The Example 2 right state $(0.04, 0.6 + 0.03)$ lies in `congestedDomain table1Params`. -/
theorem example2_right_mem_congestedDomain :
    ![0.04, 0.6 + 0.03] ∈ congestedDomain table1Params :=
  mem_congestedDomain_table1_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- Every point $x > 10000/3$ in Example 2's initial profile lies in `congestedDomain table1Params`.
-/
theorem example2Init_mem_congestedDomain {x : ℝ} (hx : 10000 / 3 < x) :
    example2Init x ∈ congestedDomain table1Params := by
  rw [example2Init_def]
  split_ifs with h1
  · exact absurd h1 (not_le.mpr hx)
  · exact example2_middle_mem_congestedDomain
  · exact example2_right_mem_congestedDomain

/-- The Example 2 middle state $(0.03, 0.6 + 0.0546)$ matches reported speed $17.729$ within
$10^{-3}$. -/
theorem example2_middle_speed_close :
    |congestedSpeed table1Params 0.03 (0.6 + 0.0546) - 17.729| < 1e-3 :=
  abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num)

/-- The Example 2 right state $(0.04, 0.6 + 0.03)$ matches reported speed $11.812$ within
$10^{-3}$. -/
theorem example2_right_speed_close :
    |congestedSpeed table1Params 0.04 (0.6 + 0.03) - 11.812| < 1e-3 :=
  abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num)

/-! ### 5. Example 3 (Time-Dependent Downstream Boundary Condition) -/

/-- Three-piece initial condition $(\rho(x, 0), q(x, 0))$ on $[0, 10000]$ for Example 3. -/
noncomputable def example3Init (x : ℝ) : Fin 2 → ℝ :=
  if x ≤ 10000 / 3 then ![0.01, 0.6 - 0.28]
  else if x ≤ 20000 / 3 then ![0.03, 0.6 + 0.0546]
  else ![0.05, 0.6 - 0.0225]

theorem example3Init_def (x : ℝ) :
    example3Init x =
      if x ≤ 10000 / 3 then ![0.01, 0.6 - 0.28]
      else if x ≤ 20000 / 3 then ![0.03, 0.6 + 0.0546]
      else ![0.05, 0.6 - 0.0225] := rfl

/-- Downstream Dirichlet density $\rho(L, t)$ for Example 3 with $W = 201.25$, $T_0 = 1500$,
$T_1 = 3000$, parameterized by `tFinal` (the TeX text sets $T_{\mathrm{final}} = 250$ at the
parameter line while its plots and discussion run to $t = 500$). -/
noncomputable def example3RightRho (tFinal t : ℝ) : ℝ :=
  if t ≤ (2 / 3) * tFinal then
    0.05 + 0.3 *
      ((Real.cosh ((t - 1500 / 2) / 201.25))⁻¹ ^ 2 -
        (1 / 4) * (Real.cosh ((t - 3000 - 1500 / 2) / 201.25))⁻¹ ^ 2)
  else
    0.03 + 0.2 *
      ((Real.cosh ((t - 1500) / 201.25))⁻¹ ^ 2 -
        (1 / 4) * (Real.cosh ((t - 3000 - 1500) / 201.25))⁻¹ ^ 2)

theorem example3RightRho_def (tFinal t : ℝ) :
    example3RightRho tFinal t =
      if t ≤ (2 / 3) * tFinal then
        0.05 + 0.3 *
          ((Real.cosh ((t - 1500 / 2) / 201.25))⁻¹ ^ 2 -
            (1 / 4) * (Real.cosh ((t - 3000 - 1500 / 2) / 201.25))⁻¹ ^ 2)
      else
        0.03 + 0.2 *
          ((Real.cosh ((t - 1500) / 201.25))⁻¹ ^ 2 -
            (1 / 4) * (Real.cosh ((t - 3000 - 1500) / 201.25))⁻¹ ^ 2) := rfl

/-- Downstream Dirichlet state $(\rho(L, t), q(L, t))$ for Example 3 with $a = 30/7$,
parameterized by `tFinal` (the TeX text sets $T_{\mathrm{final}} = 250$ at the parameter line
while its plots and discussion run to $t = 500$). -/
noncomputable def example3RightBC (tFinal t : ℝ) : Fin 2 → ℝ :=
  let ρ := example3RightRho tFinal t
  let q :=
    if table1Params.rhoCrF < ρ then
      (21 / 4) * table1Params.rhoMax *
        (1 + (30 / 7 - 1) * (ρ / table1Params.rhoMax) -
          ((30 / 7 * (ρ / table1Params.rhoMax)) ^ 20 +
            (1 - ρ / table1Params.rhoMax) ^ 20) ^ (1 / 20 : ℝ))
    else
      ρ * table1Params.vMax * (1 - ρ / table1Params.rhoMax)⁻¹
  ![ρ, q]

theorem example3RightBC_def (tFinal t : ℝ) :
    example3RightBC tFinal t =
      let ρ := example3RightRho tFinal t
      let q :=
        if table1Params.rhoCrF < ρ then
          (21 / 4) * table1Params.rhoMax *
            (1 + (30 / 7 - 1) * (ρ / table1Params.rhoMax) -
              ((30 / 7 * (ρ / table1Params.rhoMax)) ^ 20 +
                (1 - ρ / table1Params.rhoMax) ^ 20) ^ (1 / 20 : ℝ))
        else
          ρ * table1Params.vMax * (1 - ρ / table1Params.rhoMax)⁻¹
      ![ρ, q] := rfl

/-- The Example 3 initial free-flow region ($x \le 10000/3$) lies on
`freeFlowCurve table1Params`. -/
theorem example3Init_mem_freeFlowCurve {x : ℝ} (hx : x ≤ 10000 / 3) :
    example3Init x ∈ freeFlowCurve table1Params := by
  rw [example3Init_def]; split_ifs
  rw [mem_freeFlowCurve_iff, freeFlowQ_def, table1Params_rhoCrF, table1Params_vMax,
    table1Params_rhoMax]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- The Example 3 right state $(0.05, 0.6 - 0.0225)$ lies in `congestedDomain table1Params`. -/
theorem example3_congested_mem_congestedDomain :
    ![0.05, 0.6 - 0.0225] ∈ congestedDomain table1Params :=
  mem_congestedDomain_table1_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- Every point $x > 10000/3$ in Example 3's initial profile lies in `congestedDomain table1Params`.
-/
theorem example3Init_mem_congestedDomain {x : ℝ} (hx : 10000 / 3 < x) :
    example3Init x ∈ congestedDomain table1Params := by
  rw [example3Init_def]
  split_ifs with h1
  · exact absurd h1 (not_le.mpr hx)
  · exact example2_middle_mem_congestedDomain
  · exact example3_congested_mem_congestedDomain

/-- The Example 3 right state $(0.05, 0.6 - 0.0225)$ matches reported speed $7.941$ within
$10^{-3}$. -/
theorem example3_congested_speed_close :
    |congestedSpeed table1Params 0.05 (0.6 - 0.0225) - 7.941| < 1e-3 :=
  abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num)

/-! ### 6. Example 4 (Bottleneck Initial Data and Stop-and-Go Boundary Condition) -/

/-- Three-piece bottleneck initial condition $(\rho(x, 0), q(x, 0))$ on $[0, 10000]$ for
Example 4. -/
noncomputable def example4Init (x : ℝ) : Fin 2 → ℝ :=
  if x ≤ 10000 / 2 then ![0.015, 0.6 - 0.1034]
  else if x ≤ 3 * 10000 / 5 then ![0.08, 0.6 + 0.1]
  else ![0.025, 0.6 + 0.0501]

theorem example4Init_def (x : ℝ) :
    example4Init x =
      if x ≤ 10000 / 2 then ![0.015, 0.6 - 0.1034]
      else if x ≤ 3 * 10000 / 5 then ![0.08, 0.6 + 0.1]
      else ![0.025, 0.6 + 0.0501] := rfl

/-- Downstream Dirichlet density $\rho(L, t)$ for Example 4 with $W = 10.25$,
$T_0 = \lfloor t / 100 \rfloor + 50$, and $T_1 = 3000$. -/
noncomputable def example4RightRho (t : ℝ) : ℝ :=
  if t ≤ 1000 then
    let t0 : ℝ := (⌊t / 100⌋ : ℝ) + 50
    0.03 + 0.03 *
      ((Real.cosh ((t - t0) / 10.25))⁻¹ ^ 2 -
        2.05 * (Real.cosh ((t - 3000 - t0) / 10.25))⁻¹ ^ 2)
  else if t < 1200 then 0.03
  else 0.01

theorem example4RightRho_def (t : ℝ) :
    example4RightRho t =
      if t ≤ 1000 then
        let t0 : ℝ := (⌊t / 100⌋ : ℝ) + 50
        0.03 + 0.03 *
          ((Real.cosh ((t - t0) / 10.25))⁻¹ ^ 2 -
            2.05 * (Real.cosh ((t - 3000 - t0) / 10.25))⁻¹ ^ 2)
      else if t < 1200 then 0.03
      else 0.01 := rfl

/-- Downstream Dirichlet state $(\rho(L, t), q(L, t))$ for Example 4 with $a = 30/7$. -/
noncomputable def example4RightBC (t : ℝ) : Fin 2 → ℝ :=
  let ρ := example4RightRho t
  let q :=
    if t < 1200 then
      (21 / 4) * table1Params.rhoMax *
        (1 + (30 / 7 - 1) * (ρ / table1Params.rhoMax) -
          ((30 / 7 * (ρ / table1Params.rhoMax)) ^ 20 +
            (1 - ρ / table1Params.rhoMax) ^ 20) ^ (1 / 20 : ℝ))
    else
      ρ * table1Params.vMax * (1 - ρ / table1Params.rhoMax)⁻¹
  ![ρ, q]

theorem example4RightBC_def (t : ℝ) :
    example4RightBC t =
      let ρ := example4RightRho t
      let q :=
        if t < 1200 then
          (21 / 4) * table1Params.rhoMax *
            (1 + (30 / 7 - 1) * (ρ / table1Params.rhoMax) -
              ((30 / 7 * (ρ / table1Params.rhoMax)) ^ 20 +
                (1 - ρ / table1Params.rhoMax) ^ 20) ^ (1 / 20 : ℝ))
        else
          ρ * table1Params.vMax * (1 - ρ / table1Params.rhoMax)⁻¹
      ![ρ, q] := rfl

/-- The Example 4 initial free-flow region ($x \le 10000/2$) has density in
$[0, \rho^f_{\mathrm{cr}}]$ and reported $q$ within $10^{-4}$ of `freeFlowQ table1Params 0.015`.
-/
theorem example4Init_freeFlow_q_close {x : ℝ} (hx : x ≤ 10000 / 2) :
    0 ≤ example4Init x 0 ∧ example4Init x 0 ≤ table1Params.rhoCrF ∧
      |example4Init x 1 - freeFlowQ table1Params (example4Init x 0)| < 1e-4 := by
  rw [example4Init_def]; split_ifs
  rw [table1Params_rhoCrF]
  exact ⟨by norm_num, by norm_num, abs_sub_freeFlowQ_table1_lt (by norm_num) (by norm_num)⟩

/-- The Example 4 middle bottleneck state $(0.08, 0.6 + 0.1)$ lies in
`congestedDomain table1Params`. -/
theorem example4_middle_mem_congestedDomain :
    ![0.08, 0.6 + 0.1] ∈ congestedDomain table1Params :=
  mem_congestedDomain_table1_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- The Example 4 right congested state $(0.025, 0.6 + 0.0501)$ lies in
`congestedDomain table1Params`. -/
theorem example4_right_mem_congestedDomain :
    ![0.025, 0.6 + 0.0501] ∈ congestedDomain table1Params :=
  mem_congestedDomain_table1_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)

/-- Every point $x > 10000/2$ in Example 4's initial profile lies in `congestedDomain table1Params`.
-/
theorem example4Init_mem_congestedDomain {x : ℝ} (hx : 10000 / 2 < x) :
    example4Init x ∈ congestedDomain table1Params := by
  rw [example4Init_def]
  split_ifs with h1
  · exact absurd h1 (not_le.mpr hx)
  · exact example4_middle_mem_congestedDomain
  · exact example4_right_mem_congestedDomain

/-- The Example 4 middle bottleneck state $(0.08, 0.6 + 0.1)$ matches reported speed $4.375$ within
$10^{-3}$. -/
theorem example4_middle_speed_close :
    |congestedSpeed table1Params 0.08 (0.6 + 0.1) - 4.375| < 1e-3 :=
  abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num)

/-- The Example 4 right congested state $(0.025, 0.6 + 0.0501)$ matches reported speed $21.94$
within $10^{-3}$. -/
theorem example4_right_speed_close :
    |congestedSpeed table1Params 0.025 (0.6 + 0.0501) - 21.94| < 1e-3 :=
  abs_congestedSpeed_table1_sub_lt (by norm_num) (by norm_num)

/-- For all $t \ge 1200$, the downstream boundary state `example4RightBC t` lies on
`freeFlowCurve table1Params`. -/
theorem example4RightBC_mem_freeFlowCurve {t : ℝ} (ht : 1200 ≤ t) :
    example4RightBC t ∈ freeFlowCurve table1Params := by
  rw [example4RightBC_def, example4RightRho_def]
  dsimp only
  split_ifs with h1 h2 h3
  · exact absurd h1 (by linarith)
  · exact absurd h2 (by linarith)
  · exact absurd h3 (not_lt.mpr ht)
  · rw [mem_freeFlowCurve_iff, freeFlowQ_def, table1Params_rhoCrF, table1Params_vMax,
      table1Params_rhoMax]
    exact ⟨by norm_num, by norm_num, by norm_num⟩

end PhaseTransitionTraffic
