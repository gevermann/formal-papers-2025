module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for the Controlled Planar Ricker System

Foundational structures, coexistence equilibrium, prediction-based control (PBC) maps, Jacobian
matrices, and non-autonomous / variable-control trajectories for Braverman and Rodkina's study
*Global stabilization of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams`: bundled competition parameters `(r, s, a, b)` together
  with standing coexistence conditions `0 < a < 1`, `0 < b < 1`, `a * s < r`, and `b * r < s`.
* `RickerParams.p`, `RickerParams.q`, `RickerParams.equilibrium`: positive coexistence equilibrium
  $K = (p, q) = (\frac{r - as}{1 - ab}, \frac{s - br}{1 - ab})$.
* `RickerParams.f`, `RickerParams.g`, `RickerParams.rickerMap`, `RickerParams.pbcMap`: uncontrolled
  and prediction-based controlled planar Ricker maps $T$ and $T_{\alpha, \beta}$ on
  `Fin 2 → ℝ`.
* `RickerParams.pbcControlMatrix`, `RickerParams.pAlpha`, `RickerParams.qBeta`,
  `RickerParams.pbcJacobian`: control matrix $\Upsilon_{\alpha, \beta}$ and Jacobian
  $J_{\alpha, \beta}$ at $K$.
* `RickerParams.varTrajectory`: non-autonomous PBC trajectory
  $U_{n+1} = T_{\alpha_{n+1}, \beta_{n+1}}(U_n)$.

## Source correspondence

Corresponds to Section 1 of `Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{cond:mainposeq}`: `RickerParams`.
* `\label{def:pqK}`: `RickerParams.p`, `RickerParams.q`, `RickerParams.equilibrium`,
  `RickerParams.equilibrium_pos`, `RickerParams.rickerMap_equilibrium`,
  `RickerParams.pbcMap_equilibrium`.
* `\label{eq:Rick}`, `\label{def:Talphabeta}`:
  `RickerParams.f`, `RickerParams.g`, `RickerParams.rickerMap`, `RickerParams.pbcControlMatrix`,
  `RickerParams.pbcMap`, `RickerParams.pbcMap_eq_convex_comb`.
* `\label{eq:RickPBCvar}`, `\label{def:Tn+1}`: `RickerParams.varTrajectory`.
* `\label{Jacobian_control}`, `\label{def:paqb}`: `RickerParams.pAlpha`, `RickerParams.qBeta`,
  `RickerParams.pbcJacobian`, `RickerParams.pbcJacobian_trace`, `RickerParams.pbcJacobian_det`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2512_10919

/-- Standing parameters $(r, s, a, b)$ for the competitive planar Ricker system, encoding the
coexistence and interspecific competition conditions `r > a * s`, `s > b * r`, `0 < a < 1`,
and `0 < b < 1`. -/
@[ext]
structure RickerParams where
  /-- Intrinsic growth rate of the first species. -/
  r : ℝ
  /-- Intrinsic growth rate of the second species. -/
  s : ℝ
  /-- Interspecific competition coefficient from the second species on the first. -/
  a : ℝ
  /-- Interspecific competition coefficient from the first species on the second. -/
  b : ℝ
  /-- Positivity of `a`. -/
  a_pos : 0 < a
  /-- Sub-unit bound `a < 1`. -/
  a_lt_one : a < 1
  /-- Positivity of `b`. -/
  b_pos : 0 < b
  /-- Sub-unit bound `b < 1`. -/
  b_lt_one : b < 1
  /-- Coexistence condition `a * s < r`. -/
  as_lt_r : a * s < r
  /-- Coexistence condition `b * r < s`. -/
  br_lt_s : b * r < s

namespace RickerParams

section EquilibriumAndParams

variable (P : RickerParams)

/-- Positive quantity $1 - ab$ appearing in the equilibrium denominator. -/
theorem one_sub_ab_pos : 0 < 1 - P.a * P.b := by
  have hab : P.a * P.b < 1 := by nlinarith [P.a_pos, P.a_lt_one, P.b_pos, P.b_lt_one]
  linarith

/-- Nonzero statement for $1 - ab$. -/
theorem one_sub_ab_ne_zero : 1 - P.a * P.b ≠ 0 :=
  P.one_sub_ab_pos.ne'

/-- Positivity of the first intrinsic growth rate $r$. -/
theorem r_pos : 0 < P.r := by
  have hab : P.a * P.b < 1 := by nlinarith [P.a_pos, P.a_lt_one, P.b_pos, P.b_lt_one]
  have h1 : P.a * (P.b * P.r) < P.a * P.s := mul_lt_mul_of_pos_left P.br_lt_s P.a_pos
  nlinarith [P.as_lt_r]

/-- Positivity of the second intrinsic growth rate $s$. -/
theorem s_pos : 0 < P.s := by
  have h1 : P.b * (P.a * P.s) < P.b * P.r := mul_lt_mul_of_pos_left P.as_lt_r P.b_pos
  have hab : P.a * P.b < 1 := by nlinarith [P.a_pos, P.a_lt_one, P.b_pos, P.b_lt_one]
  nlinarith [P.br_lt_s]

/-- First coordinate $p = (r - a s)/(1 - a b)$ of the positive equilibrium. -/
noncomputable def p : ℝ := (P.r - P.a * P.s) / (1 - P.a * P.b)

/-- Definitional equation for `RickerParams.p`. -/
theorem p_def : P.p = (P.r - P.a * P.s) / (1 - P.a * P.b) := rfl

/-- Second coordinate $q = (s - b r)/(1 - a b)$ of the positive equilibrium. -/
noncomputable def q : ℝ := (P.s - P.b * P.r) / (1 - P.a * P.b)

/-- Definitional equation for `RickerParams.q`. -/
theorem q_def : P.q = (P.s - P.b * P.r) / (1 - P.a * P.b) := rfl

/-- Strictly positive first equilibrium coordinate $p > 0$. -/
@[simp]
theorem p_pos : 0 < P.p :=
  div_pos (sub_pos.mpr P.as_lt_r) P.one_sub_ab_pos

/-- Strictly positive second equilibrium coordinate $q > 0$. -/
@[simp]
theorem q_pos : 0 < P.q :=
  div_pos (sub_pos.mpr P.br_lt_s) P.one_sub_ab_pos

/-- Linear equilibrium relation $r - p - a q = 0$. -/
@[simp]
theorem r_sub_p_sub_aq : P.r - P.p - P.a * P.q = 0 := by
  rw [p_def, q_def]
  have hne : 1 - P.a * P.b ≠ 0 := P.one_sub_ab_ne_zero
  field_simp [hne]
  ring

/-- Linear equilibrium relation $s - b p - q = 0$. -/
@[simp]
theorem s_sub_bp_sub_q : P.s - P.b * P.p - P.q = 0 := by
  rw [p_def, q_def]
  have hne : 1 - P.a * P.b ≠ 0 := P.one_sub_ab_ne_zero
  have hne' : 1 - P.b * P.a ≠ 0 := by rwa [mul_comm]
  field_simp [hne, hne']
  ring

/-- Upper bound $p < r$. -/
theorem p_lt_r : P.p < P.r := by
  have h1 : P.r - P.p = P.a * P.q := by linarith [P.r_sub_p_sub_aq]
  have h2 : 0 < P.a * P.q := mul_pos P.a_pos P.q_pos
  linarith

/-- Upper bound $q < s$. -/
theorem q_lt_s : P.q < P.s := by
  have h1 : P.s - P.q = P.b * P.p := by linarith [P.s_sub_bp_sub_q]
  have h2 : 0 < P.b * P.p := mul_pos P.b_pos P.p_pos
  linarith

/-- The coexistence equilibrium $K = (p, q)$ as a vector in `Fin 2 → ℝ`. -/
noncomputable def equilibrium : Fin 2 → ℝ := ![P.p, P.q]

/-- Definitional equation for `RickerParams.equilibrium`. -/
theorem equilibrium_def : P.equilibrium = ![P.p, P.q] := rfl

@[simp]
theorem equilibrium_zero : P.equilibrium 0 = P.p := rfl

@[simp]
theorem equilibrium_one : P.equilibrium 1 = P.q := rfl

/-- Positivity of both coordinates of $K$. -/
theorem equilibrium_pos : ∀ i : Fin 2, 0 < P.equilibrium i
  | 0 => P.p_pos
  | 1 => P.q_pos

end EquilibriumAndParams

section Maps

variable (P : RickerParams)

/-- First coordinate map $f(\alpha, x, y) = x [(1 - \alpha) e^{r - x - a y} + \alpha]$ of the
controlled planar Ricker system. -/
noncomputable def f (α x y : ℝ) : ℝ :=
  x * ((1 - α) * Real.exp (P.r - x - P.a * y) + α)

/-- Definitional equation for `RickerParams.f`. -/
theorem f_def (α x y : ℝ) :
    P.f α x y = x * ((1 - α) * Real.exp (P.r - x - P.a * y) + α) := rfl

/-- Second coordinate map $g(\beta, x, y) = y [(1 - \beta) e^{s - b x - y} + \beta]$ of the
controlled planar Ricker system. -/
noncomputable def g (β x y : ℝ) : ℝ :=
  y * ((1 - β) * Real.exp (P.s - P.b * x - y) + β)

/-- Definitional equation for `RickerParams.g`. -/
theorem g_def (β x y : ℝ) :
    P.g β x y = y * ((1 - β) * Real.exp (P.s - P.b * x - y) + β) := rfl

/-- Uncontrolled planar Ricker map $T(x, y) = (x e^{r - x - a y}, y e^{s - b x - y})$ on
`Fin 2 → ℝ`. -/
noncomputable def rickerMap (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.f 0 (u 0) (u 1), P.g 0 (u 0) (u 1)]

/-- Definitional equation for `RickerParams.rickerMap`. -/
theorem rickerMap_def (u : Fin 2 → ℝ) :
    P.rickerMap u = ![P.f 0 (u 0) (u 1), P.g 0 (u 0) (u 1)] := rfl

@[simp]
theorem rickerMap_zero (u : Fin 2 → ℝ) :
    P.rickerMap u 0 = u 0 * Real.exp (P.r - u 0 - P.a * u 1) := by
  simp [rickerMap_def, f_def]

@[simp]
theorem rickerMap_one (u : Fin 2 → ℝ) :
    P.rickerMap u 1 = u 1 * Real.exp (P.s - P.b * u 0 - u 1) := by
  simp [rickerMap_def, g_def]

/-- Prediction-based controlled planar Ricker map $T_{\alpha, \beta}(u)$ on `Fin 2 → ℝ`. -/
noncomputable def pbcMap (α β : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.f α (u 0) (u 1), P.g β (u 0) (u 1)]

/-- Definitional equation for `RickerParams.pbcMap`. -/
theorem pbcMap_def (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcMap α β u = ![P.f α (u 0) (u 1), P.g β (u 0) (u 1)] := rfl

@[simp]
theorem pbcMap_zero (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcMap α β u 0 = P.f α (u 0) (u 1) := rfl

@[simp]
theorem pbcMap_one (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcMap α β u 1 = P.g β (u 0) (u 1) := rfl

@[simp]
theorem pbcMap_zero_zero (u : Fin 2 → ℝ) : P.pbcMap 0 0 u = P.rickerMap u := by
  ext i
  fin_cases i <;> simp [f_def, g_def]

/-- Diagonal PBC control matrix $\Upsilon_{\alpha, \beta} = \mathrm{diag}(\alpha, \beta)$. -/
def pbcControlMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![α, β]

/-- Definitional equation for `pbcControlMatrix`. -/
theorem pbcControlMatrix_def (α β : ℝ) :
    pbcControlMatrix α β = Matrix.diagonal ![α, β] := rfl

@[simp]
theorem pbcControlMatrix_zero_zero (α β : ℝ) : pbcControlMatrix α β 0 0 = α := rfl

@[simp]
theorem pbcControlMatrix_zero_one (α β : ℝ) : pbcControlMatrix α β 0 1 = 0 := rfl

@[simp]
theorem pbcControlMatrix_one_zero (α β : ℝ) : pbcControlMatrix α β 1 0 = 0 := rfl

@[simp]
theorem pbcControlMatrix_one_one (α β : ℝ) : pbcControlMatrix α β 1 1 = β := rfl

/-- Matrix representation $T_{\alpha, \beta}(u) = (I - \Upsilon_{\alpha, \beta}) T(u) +
\Upsilon_{\alpha, \beta} u$. -/
theorem pbcMap_eq_convex_comb (α β : ℝ) (u : Fin 2 → ℝ) :
    P.pbcMap α β u =
      (1 - pbcControlMatrix α β) *ᵥ P.rickerMap u + pbcControlMatrix α β *ᵥ u := by
  ext i
  fin_cases i <;>
    simp [f_def, g_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

@[simp]
theorem f_equilibrium (α : ℝ) : P.f α P.p P.q = P.p := by
  rw [f_def, P.r_sub_p_sub_aq, Real.exp_zero]
  ring

@[simp]
theorem g_equilibrium (β : ℝ) : P.g β P.p P.q = P.q := by
  rw [g_def, P.s_sub_bp_sub_q, Real.exp_zero]
  ring

@[simp]
theorem rickerMap_equilibrium : P.rickerMap P.equilibrium = P.equilibrium := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pbcMap_equilibrium (α β : ℝ) : P.pbcMap α β P.equilibrium = P.equilibrium := by
  ext i
  fin_cases i <;> simp

/-- Scaled equilibrium parameter $p_\alpha = (1 - \alpha) p$. -/
noncomputable def pAlpha (α : ℝ) : ℝ := (1 - α) * P.p

/-- Definitional equation for `RickerParams.pAlpha`. -/
theorem pAlpha_def (α : ℝ) : P.pAlpha α = (1 - α) * P.p := rfl

/-- Scaled equilibrium parameter $q_\beta = (1 - \beta) q$. -/
noncomputable def qBeta (β : ℝ) : ℝ := (1 - β) * P.q

/-- Definitional equation for `RickerParams.qBeta`. -/
theorem qBeta_def (β : ℝ) : P.qBeta β = (1 - β) * P.q := rfl

/-- Jacobian $J_{\alpha, \beta}$ of $T_{\alpha, \beta}$ at the positive equilibrium $K = (p, q)$. -/
noncomputable def pbcJacobian (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - P.pAlpha α
    | 0, 1 => -P.a * P.pAlpha α
    | 1, 0 => -P.b * P.qBeta β
    | 1, 1 => 1 - P.qBeta β

/-- Definitional equation for `RickerParams.pbcJacobian`. -/
theorem pbcJacobian_def (α β : ℝ) :
    P.pbcJacobian α β = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 - P.pAlpha α
      | 0, 1 => -P.a * P.pAlpha α
      | 1, 0 => -P.b * P.qBeta β
      | 1, 1 => 1 - P.qBeta β := rfl

@[simp]
theorem pbcJacobian_zero_zero (α β : ℝ) :
    P.pbcJacobian α β 0 0 = 1 - P.pAlpha α := rfl

@[simp]
theorem pbcJacobian_zero_one (α β : ℝ) :
    P.pbcJacobian α β 0 1 = -P.a * P.pAlpha α := rfl

@[simp]
theorem pbcJacobian_one_zero (α β : ℝ) :
    P.pbcJacobian α β 1 0 = -P.b * P.qBeta β := rfl

@[simp]
theorem pbcJacobian_one_one (α β : ℝ) :
    P.pbcJacobian α β 1 1 = 1 - P.qBeta β := rfl

/-- Matrix affine relation $J_{\alpha, \beta} = (I - \Upsilon_{\alpha, \beta}) J_{0, 0} +
\Upsilon_{\alpha, \beta}$. -/
theorem pbcJacobian_eq_convex_comb (α β : ℝ) :
    P.pbcJacobian α β =
      (1 - pbcControlMatrix α β) * P.pbcJacobian 0 0 + pbcControlMatrix α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pAlpha_def, qBeta_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Trace formula $\mathrm{tr}\, J_{\alpha, \beta} = 2 - p_\alpha - q_\beta$. -/
theorem pbcJacobian_trace (α β : ℝ) :
    (P.pbcJacobian α β).trace = 2 - P.pAlpha α - P.qBeta β := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, pbcJacobian_zero_zero,
    pbcJacobian_one_one]
  ring

/-- Determinant formula
$\det J_{\alpha, \beta} = 1 - p_\alpha - q_\beta + p_\alpha q_\beta (1 - a b)$. -/
theorem pbcJacobian_det (α β : ℝ) :
    (P.pbcJacobian α β).det =
      1 - P.pAlpha α - P.qBeta β + P.pAlpha α * P.qBeta β * (1 - P.a * P.b) := by
  rw [Matrix.det_fin_two]
  simp only [pbcJacobian_zero_zero, pbcJacobian_zero_one, pbcJacobian_one_zero,
    pbcJacobian_one_one]
  ring

/-- Non-autonomous trajectory $U_{n+1} = T_{\alpha_{n+1}, \beta_{n+1}}(U_n)$ starting at `u₀`,
with step controls $\alpha_{n+1}, \beta_{n+1}$ at step $n \to n + 1$. -/
noncomputable def varTrajectory (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => u₀
  | n + 1 => P.pbcMap (α (n + 1)) (β (n + 1)) (varTrajectory α β u₀ n)

@[simp]
theorem varTrajectory_zero (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) :
    P.varTrajectory α β u₀ 0 = u₀ := rfl

@[simp]
theorem varTrajectory_succ (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (n : ℕ) :
    P.varTrajectory α β u₀ (n + 1) =
      P.pbcMap (α (n + 1)) (β (n + 1)) (P.varTrajectory α β u₀ n) := rfl

/-- Constant-control trajectory agrees with `Iterate` of `P.pbcMap α β`. -/
theorem varTrajectory_const (α β : ℝ) (u₀ : Fin 2 → ℝ) (n : ℕ) :
    P.varTrajectory (fun _ ↦ α) (fun _ ↦ β) u₀ n = (P.pbcMap α β)^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [varTrajectory_succ, ih, Function.iterate_succ_apply']

/-- Strict positivity preservation along `varTrajectory` when $\alpha_k, \beta_k \in [0, 1)$
and initial coordinates are positive. -/
theorem varTrajectory_pos {α β : ℕ → ℝ} {u₀ : Fin 2 → ℝ}
    (hα : ∀ n, 0 ≤ α (n + 1) ∧ α (n + 1) < 1)
    (hβ : ∀ n, 0 ≤ β (n + 1) ∧ β (n + 1) < 1)
    (hu₀ : ∀ i : Fin 2, 0 < u₀ i) (n : ℕ) :
    ∀ i : Fin 2, 0 < P.varTrajectory α β u₀ n i := by
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    intro i
    rw [varTrajectory_succ]
    fin_cases i
    · change 0 < P.f (α (n + 1)) (P.varTrajectory α β u₀ n 0) (P.varTrajectory α β u₀ n 1)
      rw [f_def]
      have h1 : 0 < (1 - α (n + 1)) * Real.exp (P.r - P.varTrajectory α β u₀ n 0 -
          P.a * P.varTrajectory α β u₀ n 1) + α (n + 1) := by
        have hpos : 0 < (1 - α (n + 1)) * Real.exp (P.r - P.varTrajectory α β u₀ n 0 -
            P.a * P.varTrajectory α β u₀ n 1) :=
          mul_pos (sub_pos.mpr (hα n).2) (Real.exp_pos _)
        linarith [(hα n).1]
      exact mul_pos (ih 0) h1
    · change 0 < P.g (β (n + 1)) (P.varTrajectory α β u₀ n 0) (P.varTrajectory α β u₀ n 1)
      rw [g_def]
      have h1 : 0 < (1 - β (n + 1)) * Real.exp (P.s - P.b * P.varTrajectory α β u₀ n 0 -
          P.varTrajectory α β u₀ n 1) + β (n + 1) := by
        have hpos : 0 < (1 - β (n + 1)) * Real.exp (P.s - P.b * P.varTrajectory α β u₀ n 0 -
            P.varTrajectory α β u₀ n 1) :=
          mul_pos (sub_pos.mpr (hβ n).2) (Real.exp_pos _)
        linarith [(hβ n).1]
      exact mul_pos (ih 1) h1

end Maps

end RickerParams

end Papers.arxiv_2512_10919
