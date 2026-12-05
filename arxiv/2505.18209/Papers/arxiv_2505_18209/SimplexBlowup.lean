module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Literal Unit-Box Controls: Inwardness Failure, Simplex Escape, and Finite-Time Blowup

Standalone counterexamples on genuine seven-compartment epidemiological carriers showing why the
literal `[0, 1]⁹` control box in Kemajou-Brown et al. (`arXiv:2505.18209v1`) must be restricted
(for instance via `uMax ≤ 1 / 4` as in `Model.lean`) to preserve compartmental positivity and
global trajectory existence, proved under standard Lean axioms:

1. **Failure of simplex inwardness and global linear growth**: under `[0, 1]⁹`, the controlled
   COVID-19 vector field violates boundary inwardness on the unit mass simplex (`dS/dt < 0` when
   `S = 0` and `u₃ = u₄ = u₅ = 1`) and violates global linear growth on `ℝ⁷`.
2. **Orthant escape and finite-time blowup from a strictly positive simplex state**: starting from
   an interior positive state in `ODE.massSimplex (Fin 7) 1` under the constant control
   `![0, 0, 1, 1, 1, 0, 0, 0, 0] ∈ [0, 1]⁹`, every continuous trajectory exits the nonnegative
   orthant before `t = 1 / 200` and ceases to exist as a continuous global solution before `t = 7`.

## Main declarations

- `LiteralCovidParams`, `literalControlBox`, `literalCovidField`, `literalCovidField_sum_eq_zero`.
- `blowupParams`, `blowupInitialState`, `blowupControl`.
- `literal_box_inward_and_growth_failure`, `literal_box_simplex_escape_and_blowup`.

## Source correspondence

- `Optimal_Control_Max.tex` (System `\eqref{contsyst1}`,
  `\eqref{affine-funct}`, literal control box `[0, 1]⁹`, and Theorem `\label{control1}`,
  lines 381–630): `literal_box_inward_and_growth_failure`,
  `literal_box_simplex_escape_and_blowup`.

## Formalization Notes

Documents why `Model.lean` restricts `uMax ≤ 1 / 4`: on the unconstrained `[0, 1]⁹` box, the
combined factors `1 - u₁ + u₂ - u₃ - u₄ - u₅`, `1 - u₃ - u₄ - u₅`, and `1 - u₇ - u₈` become
negative, causing positive simplex trajectories to cross into `S < 0` and blow up in finite time.
-/

public section

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2505_18209

section LiteralBoxBlowup

/-- Epidemiological parameters for the seven-compartment SEIR-type COVID-19 ODE system without a
coupled `u_max ≤ 1 / 4` control-box bound. -/
structure LiteralCovidParams where
  /-- Total constant population `N > 0`. -/
  N : ℝ
  /-- Strict positivity of total population `N`. -/
  hN : 0 < N
  /-- Infectiousness weights `(ζ_{ia,s}, ζ_{is,s}, ζ_{h,s})`. -/
  zeta : Fin 3 → ℝ
  /-- Nonnegativity of infectiousness weights. -/
  hzeta : ∀ i, 0 ≤ zeta i
  /-- Compartment transition rates `(τ_{e,ia}, τ_{ia,is}, τ_{ia,r}, τ_{is,r}, τ_{is,h},
  τ_{is,d}, τ_{h,r}, τ_{h,d}, τ_{r,s})`. -/
  tau : Fin 9 → ℝ
  /-- Nonnegativity of transition rates. -/
  htau : ∀ i, 0 ≤ tau i

/-- The literal `[0, 1]⁹` control box stated without coupled sum or `u_max ≤ 1 / 4` bounds. -/
def literalControlBox : Set (Fin 9 → ℝ) := {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}
theorem literalControlBox_def :
    literalControlBox = {u : Fin 9 → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_literalControlBox_iff {u : Fin 9 → ℝ} :
    u ∈ literalControlBox ↔ ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by rfl

/-- Seven-compartment COVID-19 vector field on `EuclideanSpace ℝ (Fin 7)` with state
`(S, E, I_a, I_s, H, R, D)` and controls `(u₁, ..., u₉)`. -/
noncomputable def literalCovidField (p : LiteralCovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  let infForce := (p.zeta 0 * x 2 + p.zeta 1 * x 3 + p.zeta 2 * x 4) * (x 0 / p.N)
  let cTrans := 1 - u 0 + u 1 - u 2 - u 3 - u 4
  let cRec := 1 - u 2 - u 3 - u 4
  let cExp := 1 - u 5
  let cSym := 1 - u 6 - u 7
  let cHosp := 1 - u 8
  WithLp.toLp 2
    ![-cTrans * infForce + cRec * p.tau 8 * x 5,
      cTrans * infForce - cExp * p.tau 0 * x 1,
      cExp * p.tau 0 * x 1 - cExp * (p.tau 1 + p.tau 2) * x 2,
      cExp * p.tau 1 * x 2 - cSym * (p.tau 3 + p.tau 4 + p.tau 5) * x 3,
      cSym * p.tau 4 * x 3 - cHosp * p.tau 7 * x 4 - u 8 * p.tau 6 * x 4,
      cSym * p.tau 3 * x 3 + cExp * p.tau 2 * x 2 + u 8 * p.tau 6 * x 4 - cRec * p.tau 8 * x 5,
      cHosp * p.tau 7 * x 4 + cSym * p.tau 5 * x 3]

theorem literalCovidField_def (p : LiteralCovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) :
    literalCovidField p x u =
      WithLp.toLp 2
        ![-(1 - u 0 + u 1 - u 2 - u 3 - u 4) *
              ((p.zeta 0 * x 2 + p.zeta 1 * x 3 + p.zeta 2 * x 4) * (x 0 / p.N)) +
            (1 - u 2 - u 3 - u 4) * p.tau 8 * x 5,
          (1 - u 0 + u 1 - u 2 - u 3 - u 4) *
              ((p.zeta 0 * x 2 + p.zeta 1 * x 3 + p.zeta 2 * x 4) * (x 0 / p.N)) -
            (1 - u 5) * p.tau 0 * x 1,
          (1 - u 5) * p.tau 0 * x 1 - (1 - u 5) * (p.tau 1 + p.tau 2) * x 2,
          (1 - u 5) * p.tau 1 * x 2 - (1 - u 6 - u 7) * (p.tau 3 + p.tau 4 + p.tau 5) * x 3,
          (1 - u 6 - u 7) * p.tau 4 * x 3 - (1 - u 8) * p.tau 7 * x 4 - u 8 * p.tau 6 * x 4,
          (1 - u 6 - u 7) * p.tau 3 * x 3 + (1 - u 5) * p.tau 2 * x 2 + u 8 * p.tau 6 * x 4 -
            (1 - u 2 - u 3 - u 4) * p.tau 8 * x 5,
          (1 - u 8) * p.tau 7 * x 4 + (1 - u 6 - u 7) * p.tau 5 * x 3] := by rfl

@[simp, grind =] theorem literalCovidField_apply_zero (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 0 =
      -(1 - u 0 + u 1 - u 2 - u 3 - u 4) *
          ((p.zeta 0 * x 2 + p.zeta 1 * x 3 + p.zeta 2 * x 4) * (x 0 / p.N)) +
        (1 - u 2 - u 3 - u 4) * p.tau 8 * x 5 := by rfl

@[simp, grind =] theorem literalCovidField_apply_one (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 1 =
      (1 - u 0 + u 1 - u 2 - u 3 - u 4) *
          ((p.zeta 0 * x 2 + p.zeta 1 * x 3 + p.zeta 2 * x 4) * (x 0 / p.N)) -
        (1 - u 5) * p.tau 0 * x 1 := by rfl

@[simp, grind =] theorem literalCovidField_apply_two (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 2 =
      (1 - u 5) * p.tau 0 * x 1 - (1 - u 5) * (p.tau 1 + p.tau 2) * x 2 := by rfl

@[simp, grind =] theorem literalCovidField_apply_three (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 3 =
      (1 - u 5) * p.tau 1 * x 2 -
        (1 - u 6 - u 7) * (p.tau 3 + p.tau 4 + p.tau 5) * x 3 := by rfl

@[simp, grind =] theorem literalCovidField_apply_four (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 4 =
      (1 - u 6 - u 7) * p.tau 4 * x 3 - (1 - u 8) * p.tau 7 * x 4 -
        u 8 * p.tau 6 * x 4 := by rfl

@[simp, grind =] theorem literalCovidField_apply_five (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 5 =
      (1 - u 6 - u 7) * p.tau 3 * x 3 + (1 - u 5) * p.tau 2 * x 2 + u 8 * p.tau 6 * x 4 -
        (1 - u 2 - u 3 - u 4) * p.tau 8 * x 5 := by rfl

@[simp, grind =] theorem literalCovidField_apply_six (p : LiteralCovidParams)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    literalCovidField p x u 6 =
      (1 - u 8) * p.tau 7 * x 4 + (1 - u 6 - u 7) * p.tau 5 * x 3 := by rfl

/-- Exact algebraic mass conservation for `literalCovidField` across all controls `u : Fin 9 → ℝ`.
-/
theorem literalCovidField_sum_eq_zero (p : LiteralCovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : ∑ i, literalCovidField p x u i = 0 := by
  rw [Fin.sum_univ_seven]
  simp only [literalCovidField_apply_zero, literalCovidField_apply_one,
    literalCovidField_apply_two, literalCovidField_apply_three, literalCovidField_apply_four,
    literalCovidField_apply_five, literalCovidField_apply_six]
  ring

/-- Parameters with unit population and strictly interior transition rates in `(0, 1)`. -/
noncomputable def blowupParams : LiteralCovidParams where
  N := 1
  hN := zero_lt_one
  zeta := ![9 / 10, 1 / 10, 1 / 10]
  hzeta i := by fin_cases i <;> norm_num
  tau := ![9 / 10, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 9 / 10]
  htau i := by fin_cases i <;> norm_num

@[simp, grind =] theorem blowupParams_N : blowupParams.N = 1 := by rfl
@[simp, grind =] theorem blowupParams_zeta (i : Fin 3) :
    blowupParams.zeta i = (![9 / 10, 1 / 10, 1 / 10] : Fin 3 → ℝ) i := by rfl
@[simp, grind =] theorem blowupParams_tau (i : Fin 9) :
    blowupParams.tau i =
      (![9 / 10, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 9 / 10] :
        Fin 9 → ℝ) i := by rfl

/-- Strictly interior initial state in `ODE.massSimplex (Fin 7) 1`. -/
noncomputable def blowupInitialState : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![1 / 1000, 1 / 4, 1 / 4, 1 / 100, 1 / 100, 469 / 1000, 1 / 100]
theorem blowupInitialState_def :
    blowupInitialState =
      WithLp.toLp 2 ![1 / 1000, 1 / 4, 1 / 4, 1 / 100, 1 / 100, 469 / 1000, 1 / 100] := by rfl
@[simp, grind =] theorem blowupInitialState_apply (i : Fin 7) :
    blowupInitialState i =
      (![1 / 1000, 1 / 4, 1 / 4, 1 / 100, 1 / 100, 469 / 1000, 1 / 100] : Fin 7 → ℝ) i := by rfl

/-- Constant control `![0, 0, 1, 1, 1, 0, 0, 0, 0] ∈ [0, 1]⁹`. -/
def blowupControl : Fin 9 → ℝ := ![0, 0, 1, 1, 1, 0, 0, 0, 0]
theorem blowupControl_def : blowupControl = ![0, 0, 1, 1, 1, 0, 0, 0, 0] := by rfl
@[simp, grind =] theorem blowupControl_apply (i : Fin 9) :
    blowupControl i = (![0, 0, 1, 1, 1, 0, 0, 0, 0] : Fin 9 → ℝ) i := by rfl

/-- Counterexample showing that under the literal box `[0, 1]⁹`, `literalCovidField` fails both
inwardness on `ODE.massSimplex (Fin 7) 1` and global linear growth on `ℝ⁷`. -/
theorem literal_box_inward_and_growth_failure :
    blowupControl ∈ literalControlBox ∧
      let xBdry : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![0, 0, 0, 0, 0, 1, 0]
      xBdry ∈ ODE.massSimplex (Fin 7) 1 ∧ xBdry 0 = 0 ∧
      literalCovidField blowupParams xBdry blowupControl 0 < 0 ∧
      ∀ C : ℝ, ∃ x : EuclideanSpace ℝ (Fin 7),
        C * (1 + ‖x‖ + ‖(0 : Fin 9 → ℝ)‖) <
          ‖literalCovidField blowupParams x (0 : Fin 9 → ℝ)‖ := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [blowupControl], ?_, ?_, ?_, fun C ↦ ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_seven]; norm_num
  · rfl
  · simp [literalCovidField_apply_zero]; norm_num
  · set r : ℝ := max 1 (4 * |C| + 4)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hrC : 4 * |C| + 4 ≤ r := le_max_right _ _
    let x : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![r, 0, r, 0, 0, 0, 0]
    refine ⟨x, ?_⟩
    have hx_norm : ‖x‖ ≤ 2 * r := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_seven]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith
    have hf0 : literalCovidField blowupParams x (0 : Fin 9 → ℝ) 0 = -(9 / 10 : ℝ) * r ^ 2 := by
      simp [literalCovidField_apply_zero, x]; ring
    have hf_norm : (9 / 10 : ℝ) * r ^ 2 ≤ ‖literalCovidField blowupParams x (0 : Fin 9 → ℝ)‖ := by
      have h0 := PiLp.norm_apply_le (literalCovidField blowupParams x (0 : Fin 9 → ℝ)) 0
      rwa [Real.norm_eq_abs, hf0, show -(9 / 10 : ℝ) * r ^ 2 = -((9 / 10 : ℝ) * r ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)] at h0
    have hC_le : C * (1 + ‖x‖ + ‖(0 : Fin 9 → ℝ)‖) ≤ |C| * (1 + 2 * r) := by
      rw [norm_zero, add_zero]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
    nlinarith [show |C| * (1 + 2 * r) < (9 / 10 : ℝ) * r ^ 2 by nlinarith]

private lemma coord_cont {a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hx : ContinuousOn x (Icc a b)) (i : Fin 7) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx

private lemma coord_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 7)} {v : EuclideanSpace ℝ (Fin 7)}
    {t : ℝ} (hd : HasDerivAt x v t) (i : Fin 7) : HasDerivAt (fun s ↦ x s i) (v i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hd)

private lemma linear_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, C ≤ f' t) :
    ∀ t ∈ Icc a b, f a + C * (t - a) ≤ f t := fun t ht ↦ by
  have hg_cont : ContinuousOn (fun s ↦ f s - C * s) (Icc a b) :=
    hf_cont.sub (continuous_const.mul continuous_id).continuousOn
  have hg_deriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt (fun r ↦ f r - C * r) (f' s - C) (interior (Icc a b)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact (((hf_deriv s hs).sub ((hasDerivAt_id' s).const_mul C)).congr_deriv
      (by ring)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv
    fun s hs ↦ by rw [interior_Icc] at hs; linarith [hineq s hs]
  linarith [hmono ⟨le_rfl, hab⟩ ht ht.1]

private lemma linear_upper_of_deriv_le {f f' : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, f' t ≤ C) : ∀ t ∈ Icc a b, f t ≤ f a + C * (t - a) := fun t ht ↦ by
  have h := linear_lower_of_deriv_ge (-C) hab hf_cont.neg (fun s hs ↦ (hf_deriv s hs).neg)
    (fun s hs ↦ by linarith [hineq s hs]) t ht
  change -f a + (-C) * (t - a) ≤ -f t at h; linarith

private lemma exp_lower_of_deriv_add_mul {f f' : ℝ → ℝ} {a b k C : ℝ} (hab : a ≤ b) (hk : k ≠ 0)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, C ≤ f' t + k * f t) :
    ∀ t ∈ Icc a b, (f a - C / k) * Real.exp (-k * (t - a)) + C / k ≤ f t := fun t ht ↦ by
  let Φ : ℝ → ℝ := fun s ↦ (f s - C / k) * Real.exp (k * s)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    (hf_cont.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hΦ_deriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt Φ ((f' s + k * f s - C) * Real.exp (k * s)) (interior (Icc a b)) s :=
    fun s hs ↦ by
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun r ↦ Real.exp (k * r)) (k * Real.exp (k * s)) s :=
        (((hasDerivAt_id' s).const_mul k).exp).congr_deriv (by ring)
      refine (((hf_deriv s hs).sub_const (C / k)).mul hexp).congr_deriv ?_ |>.hasDerivWithinAt
      field_simp; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hΦ_cont hΦ_deriv
    fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_nonneg (by linarith [hineq s hs]) (Real.exp_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right (hmono ⟨le_rfl, hab⟩ ht ht.1) (Real.exp_nonneg (-k * t))
  have hlhs : Φ a * Real.exp (-k * t) = (f a - C / k) * Real.exp (-k * (t - a)) := by
    simp only [Φ, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs : Φ t * Real.exp (-k * t) = f t - C / k := by
    have hzero : k * t + -k * t = 0 := by ring
    simp only [Φ, mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one]
  rw [hlhs, hrhs] at hmul; linarith

private lemma exp_pos_of_deriv_add_mul {f f' : ℝ → ℝ} {a b : ℝ} (k : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + k * f t) (ha : 0 < f a) : 0 < f b := by
  have h := exp_lower_of_deriv_add_mul hab hk hf_cont hf_deriv hineq b ⟨hab, le_rfl⟩
  rw [zero_div, sub_zero, add_zero] at h
  exact lt_of_lt_of_le (mul_pos ha (Real.exp_pos _)) h

private lemma first_nonpos_exit {n : ℕ} {a b : ℝ} (_hab : a ≤ b)
    {g : Fin n → ℝ → ℝ} (hg_cont : ∀ i, ContinuousOn (g i) (Icc a b))
    (hg_pos : ∀ i, 0 < g i a) (hfail : ¬ ∀ t ∈ Icc a b, ∀ i, 0 < g i t) :
    ∃ tstar ∈ Ioc a b,
      (∀ s ∈ Ico a tstar, ∀ i, 0 < g i s) ∧ (∀ i, 0 ≤ g i tstar) ∧ ∃ i, g i tstar = 0 := by
  let B : Set ℝ := Icc a b ∩ ⋃ i : Fin n, (g i) ⁻¹' Iic 0
  have hB_ne : B.Nonempty := by
    push Not at hfail; obtain ⟨t, ht, i, hi⟩ := hfail; exact ⟨t, ht, mem_iUnion.mpr ⟨i, hi⟩⟩
  have hB_bdd : BddBelow B := ⟨a, fun r hr ↦ hr.1.1⟩
  have hB_eq : B = ⋃ i : Fin n, (Icc a b ∩ (g i) ⁻¹' Iic 0) := Set.inter_iUnion _ _
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact isClosed_iUnion_of_finite fun i ↦
      (hg_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set tstar : ℝ := sInf B
  have ht_mem : tstar ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ht_mem.2
  have ha_lt : a < tstar := lt_of_le_of_ne ht_mem.1.1 fun heq ↦ by
    linarith [hg_pos i₀, show g i₀ a ≤ 0 from heq ▸ hi₀]
  have hpre : ∀ s ∈ Ico a tstar, ∀ i, 0 < g i s := fun s hs i ↦ by
    by_contra hle
    exact absurd (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩,
      mem_iUnion.mpr ⟨i, not_lt.mp hle⟩⟩) (not_le_of_gt hs.2)
  have hnn : ∀ i, 0 ≤ g i tstar := fun i ↦
    ge_of_tendsto (((hg_cont i tstar ht_mem.1).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.1.2))).mono_left
      (nhdsWithin_le_iff.mpr (Ico_mem_nhdsLT ha_lt)))
      (Eventually.mono (Ico_mem_nhdsLT ha_lt) fun r hr ↦ (hpre r hr i).le)
  exact ⟨tstar, ⟨ha_lt, ht_mem.1.2⟩, hpre, hnn, i₀, le_antisymm hi₀ (hnn i₀)⟩

private lemma pos_right_of_hasDerivAt_pos {g : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivAt g d t₀) (hd_pos : 0 < d) (hg0 : g t₀ = 0) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), 0 < g t := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hd.tendsto_slope_zero).eventually (Ioi_mem_nhds hd_pos))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hpos := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2], sub_ne_zero.mpr ht.1.ne'⟩
  change 0 < (t - t₀)⁻¹ • (g (t₀ + (t - t₀)) - g t₀) at hpos
  rw [smul_eq_mul, hg0, sub_zero, show t₀ + (t - t₀) = t by ring] at hpos
  have hmul := mul_pos (sub_pos.mpr ht.1) hpos
  rwa [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr ht.1).ne', one_mul] at hmul

private lemma neg_left_of_hasDerivAt_pos {g : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivAt g d t₀) (hd_pos : 0 < d) (hg0 : g t₀ = 0) :
    ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) t₀, g t < 0 := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hd.tendsto_slope_zero).eventually (Ioi_mem_nhds hd_pos))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hpos := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_neg (sub_neg.mpr ht.2)]; linarith [ht.1], sub_ne_zero.mpr ht.2.ne⟩
  change 0 < (t - t₀)⁻¹ • (g (t₀ + (t - t₀)) - g t₀) at hpos
  rw [smul_eq_mul, hg0, sub_zero, show t₀ + (t - t₀) = t by ring] at hpos
  have hmul := mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) hpos
  rwa [← mul_assoc, mul_inv_cancel₀ (sub_neg.mpr ht.2).ne, one_mul] at hmul

private lemma blowup_coord_hasDerivAt {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ x s 0)
        (2 * ((9 / 10 : ℝ) * x t 2 + (1 / 10 : ℝ) * x t 3 + (1 / 10 : ℝ) * x t 4) * x t 0 -
          (9 / 5 : ℝ) * x t 5) t ∧
      HasDerivAt (fun s ↦ x s 1)
        (-2 * ((9 / 10 : ℝ) * x t 2 + (1 / 10 : ℝ) * x t 3 + (1 / 10 : ℝ) * x t 4) * x t 0 -
          (9 / 10 : ℝ) * x t 1) t ∧
      HasDerivAt (fun s ↦ x s 2) ((9 / 10 : ℝ) * x t 1 - (1 / 10 : ℝ) * x t 2) t ∧
      HasDerivAt (fun s ↦ x s 3) ((1 / 20 : ℝ) * x t 2 - (3 / 20 : ℝ) * x t 3) t ∧
      HasDerivAt (fun s ↦ x s 4) ((1 / 20 : ℝ) * x t 3 - (1 / 20 : ℝ) * x t 4) t ∧
      HasDerivAt (fun s ↦ x s 5)
        ((1 / 20 : ℝ) * x t 3 + (1 / 20 : ℝ) * x t 2 + (9 / 5 : ℝ) * x t 5) t ∧
      HasDerivAt (fun s ↦ x s 6) ((1 / 20 : ℝ) * x t 4 + (1 / 20 : ℝ) * x t 3) t := by
  have hd := hx_deriv t ht
  refine ⟨(coord_hasDerivAt hd 0).congr_deriv ?_, (coord_hasDerivAt hd 1).congr_deriv ?_,
    (coord_hasDerivAt hd 2).congr_deriv ?_, (coord_hasDerivAt hd 3).congr_deriv ?_,
    (coord_hasDerivAt hd 4).congr_deriv ?_, (coord_hasDerivAt hd 5).congr_deriv ?_,
    (coord_hasDerivAt hd 6).congr_deriv ?_⟩ <;>
    simp <;> norm_num <;> ring

private lemma blowup_initial_cross {T : ℝ} (hT : 1 / 200 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx0 : x 0 = blowupInitialState)
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t) :
    ∃ t₀ ∈ Ioo (0 : ℝ) (1 / 200),
      x t₀ 0 = 0 ∧ (1 / 5 : ℝ) < x t₀ 1 ∧ (1 / 5 : ℝ) < x t₀ 2 ∧
      0 < x t₀ 3 ∧ 0 < x t₀ 4 ∧ (2 / 5 : ℝ) < x t₀ 5 := by
  have hsum : ∀ t ∈ Icc (0 : ℝ) T, ∑ i, x t i = 1 := fun t ht ↦ by
    have h := ODE.sum_eq_const_of_sum_deriv_eq_zero hx_cont hx_deriv
      (fun s _ ↦ literalCovidField_sum_eq_zero blowupParams (x s) blowupControl) t ht
    rw [h, hx0, Fin.sum_univ_seven]; simp; norm_num
  let g : Fin 8 → ℝ → ℝ := fun i t ↦ match i with
    | 0 => x t 0 | 1 => 1 / 100 - x t 0 | 2 => x t 1 | 3 => x t 2
    | 4 => x t 3 | 5 => x t 4 | 6 => x t 5 | 7 => x t 6
  have hxc := hx_cont.mono (Icc_subset_Icc_right hT)
  have hg_cont : ∀ i, ContinuousOn (g i) (Icc 0 (1 / 200)) := fun i ↦ by
    fin_cases i
    · exact coord_cont hxc 0
    · exact continuousOn_const.sub (coord_cont hxc 0)
    all_goals exact coord_cont hxc _
  have hg_pos : ∀ i, 0 < g i 0 := fun i ↦ by
    fin_cases i <;> dsimp [g] <;> rw [hx0] <;> simp; norm_num
  have hprefix : ∀ t₁ ∈ Ioc (0 : ℝ) (1 / 200),
      (∀ s ∈ Ico 0 t₁, ∀ i, 0 < g i s) → (∀ i, 0 ≤ g i t₁) →
      x t₁ 0 ≤ 1 / 1000 - t₁ / 2 ∧ (1 / 5 : ℝ) < x t₁ 1 ∧ (1 / 5 : ℝ) < x t₁ 2 ∧
      (1 / 200 : ℝ) ≤ x t₁ 3 ∧ (1 / 200 : ℝ) ≤ x t₁ 4 ∧ (2 / 5 : ℝ) < x t₁ 5 ∧
      (1 / 100 : ℝ) ≤ x t₁ 6 := fun t₁ ht₁ hpre hnn1 ↦ by
    have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right (ht₁.2.trans hT)
    have hx_sub := hx_cont.mono hsub
    have hnn : ∀ s ∈ Icc 0 t₁, ∀ i : Fin 7, 0 ≤ x s i := fun s hs i ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · fin_cases i <;> [exact hnn1 0; exact hnn1 2; exact hnn1 3; exact hnn1 4;
          exact hnn1 5; exact hnn1 6; exact hnn1 7]
      · have hp := hpre s ⟨hs.1, hlt⟩
        fin_cases i <;> [exact (hp 0).le; exact (hp 2).le; exact (hp 3).le; exact (hp 4).le;
          exact (hp 5).le; exact (hp 6).le; exact (hp 7).le]
    have hle1 : ∀ s ∈ Icc 0 t₁, ∀ i : Fin 7, x s i ≤ 1 := fun s hs i ↦
      hsum s (hsub hs) ▸ Finset.single_le_sum (fun j _ ↦ hnn s hs j) (Finset.mem_univ i)
    have hS_le : ∀ s ∈ Icc 0 t₁, x s 0 ≤ 1 / 100 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have h1 := hnn1 1; dsimp [g] at h1; linarith
      · have h1 := hpre s ⟨hs.1, hlt⟩ 1; dsimp [g] at h1; linarith
    have hd_sub (r : ℝ) (hr : r ∈ Ioo 0 t₁) :=
      blowup_coord_hasDerivAt hx_deriv ⟨hr.1, hr.2.trans_le (ht₁.2.trans hT)⟩
    have hR : ∀ s ∈ Icc 0 t₁, 469 / 1000 ≤ x s 5 := fun s hs ↦ by
      have h := linear_lower_of_deriv_ge (0 : ℝ) ht₁.1.le (coord_cont hx_sub 5)
        (fun r hr ↦ (hd_sub r hr).2.2.2.2.2.1) (fun r hr ↦ by
          have hrs := Ioo_subset_Icc_self hr; nlinarith [hnn r hrs 2, hnn r hrs 3, hnn r hrs 5])
        s hs
      rw [hx0] at h; simpa using h
    have hD := linear_lower_of_deriv_ge (0 : ℝ) ht₁.1.le (coord_cont hx_sub 6)
      (fun r hr ↦ (hd_sub r hr).2.2.2.2.2.2)
      (fun r hr ↦ by have hrs := Ioo_subset_Icc_self hr; nlinarith [hnn r hrs 3, hnn r hrs 4])
      t₁ ⟨ht₁.1.le, le_rfl⟩
    have hS := linear_upper_of_deriv_le (-1 / 2 : ℝ) ht₁.1.le (coord_cont hx_sub 0)
      (fun r hr ↦ (hd_sub r hr).1) (fun r hr ↦ by
        have hrs := Ioo_subset_Icc_self hr
        nlinarith [hnn r hrs 0, hS_le r hrs, hle1 r hrs 2, hle1 r hrs 3, hle1 r hrs 4, hR r hrs])
      t₁ ⟨ht₁.1.le, le_rfl⟩
    have hE := linear_lower_of_deriv_ge (-1 : ℝ) ht₁.1.le (coord_cont hx_sub 1)
      (fun r hr ↦ (hd_sub r hr).2.1) (fun r hr ↦ by
        have hrs := Ioo_subset_Icc_self hr
        nlinarith [hnn r hrs 0, hS_le r hrs, hle1 r hrs 1, hle1 r hrs 2, hle1 r hrs 3,
          hle1 r hrs 4]) t₁ ⟨ht₁.1.le, le_rfl⟩
    have hIa := linear_lower_of_deriv_ge (-1 : ℝ) ht₁.1.le (coord_cont hx_sub 2)
      (fun r hr ↦ (hd_sub r hr).2.2.1)
      (fun r hr ↦ by have hrs := Ioo_subset_Icc_self hr; nlinarith [hnn r hrs 1, hle1 r hrs 2])
      t₁ ⟨ht₁.1.le, le_rfl⟩
    have hIs := linear_lower_of_deriv_ge (-1 : ℝ) ht₁.1.le (coord_cont hx_sub 3)
      (fun r hr ↦ (hd_sub r hr).2.2.2.1)
      (fun r hr ↦ by have hrs := Ioo_subset_Icc_self hr; nlinarith [hnn r hrs 2, hle1 r hrs 3])
      t₁ ⟨ht₁.1.le, le_rfl⟩
    have hH := linear_lower_of_deriv_ge (-1 : ℝ) ht₁.1.le (coord_cont hx_sub 4)
      (fun r hr ↦ (hd_sub r hr).2.2.2.2.1)
      (fun r hr ↦ by have hrs := Ioo_subset_Icc_self hr; nlinarith [hnn r hrs 3, hle1 r hrs 4])
      t₁ ⟨ht₁.1.le, le_rfl⟩
    rw [hx0] at hD hS hE hIa hIs hH
    simp only [blowupInitialState_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, zero_mul, add_zero] at hD hS hE hIa hIs hH
    exact ⟨by linarith, by linarith [ht₁.2], by linarith [ht₁.2], by linarith [ht₁.2],
      by linarith [ht₁.2], by linarith [hR t₁ ⟨ht₁.1.le, le_rfl⟩], hD⟩
  have hfail : ¬ ∀ t ∈ Icc (0 : ℝ) (1 / 200), ∀ i, 0 < g i t := fun hall ↦ by
    have hres := hprefix (1 / 200) ⟨by norm_num, le_rfl⟩
      (fun s hs i ↦ hall s (Ico_subset_Icc_self hs) i)
      (fun i ↦ (hall (1 / 200) ⟨by norm_num, le_rfl⟩ i).le)
    have hpos0 := hall (1 / 200) ⟨by norm_num, le_rfl⟩ 0
    change 0 < x (1 / 200) 0 at hpos0; linarith [hres.1]
  obtain ⟨t₀, ht₀, hpre, hnn, i₀, hi₀⟩ :=
    first_nonpos_exit (by norm_num : (0 : ℝ) ≤ 1 / 200) hg_cont hg_pos hfail
  obtain ⟨hS_up, hE, hIa, hIs, hH, hR, _hD⟩ := hprefix t₀ ht₀ hpre hnn
  have hS_zero : x t₀ 0 = 0 := by
    fin_cases i₀ <;> dsimp [g] at hi₀ <;> [exact hi₀; linarith [hS_up, ht₀.1];
      linarith; linarith; linarith; linarith; linarith; linarith]
  exact ⟨t₀, ⟨ht₀.1, lt_of_le_of_ne ht₀.2 fun htop ↦ by linarith [htop ▸ hS_up, htop ▸ hS_zero]⟩,
    hS_zero, hE, hIa, by linarith, by linarith, hR⟩

private lemma blowup_positivity {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) T)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t)
    (hS0 : x t₀ 0 = 0) (hE0 : 0 < x t₀ 1) (hIa0 : 0 < x t₀ 2)
    (hIs0 : 0 < x t₀ 3) (hH0 : 0 < x t₀ 4) (hR0 : 0 < x t₀ 5) :
    ∀ t ∈ Ioc t₀ T,
      0 < -x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ 0 < x t 5 := by
  have hS_d0 : HasDerivAt (fun s ↦ -x s 0) ((9 / 5 : ℝ) * x t₀ 5) t₀ := by
    refine ((blowup_coord_hasDerivAt hx_deriv ht₀).1.neg).congr_deriv ?_; rw [hS0]; ring
  obtain ⟨δ₀, hδ₀, hS_right⟩ := pos_right_of_hasDerivAt_pos hS_d0 (by positivity) (by simp [hS0])
  let g : Fin 6 → ℝ → ℝ := fun i t ↦ match i with
    | 0 => -x t 0 | 1 => x t 1 | 2 => x t 2 | 3 => x t 3 | 4 => x t 4 | 5 => x t 5
  have hnear : ∀ i : Fin 5, ∃ δ > 0, ∀ t ∈ Icc t₀ (min (t₀ + δ) T), 0 < g i.succ t := fun i ↦ by
    have h0 : 0 < g i.succ t₀ := by fin_cases i <;> assumption
    have hxc := hx_cont.mono (Icc_subset_Icc_left ht₀.1.le)
    have hc : ContinuousWithinAt (g i.succ) (Icc t₀ T) t₀ := by
      fin_cases i
      · exact coord_cont hxc 1 t₀ ⟨le_rfl, ht₀.2.le⟩
      · exact coord_cont hxc 2 t₀ ⟨le_rfl, ht₀.2.le⟩
      · exact coord_cont hxc 3 t₀ ⟨le_rfl, ht₀.2.le⟩
      · exact coord_cont hxc 4 t₀ ⟨le_rfl, ht₀.2.le⟩
      · exact coord_cont hxc 5 t₀ ⟨le_rfl, ht₀.2.le⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hc.tendsto (Ioi_mem_nhds h0))
    refine ⟨δ / 2, half_pos hδ, fun t ht ↦ hball ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2.trans (min_le_left _ _)]
  choose δv hδv hgv using hnear
  set δm : ℝ := (Finset.univ : Finset (Fin 5)).inf' Finset.univ_nonempty δv
  have hδm : 0 < δm := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδv i
  set δ : ℝ := min (min (δ₀ / 2) (T - t₀)) δm
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₀) (sub_pos.mpr ht₀.2)) hδm
  have hδ_T : t₀ + δ ≤ T := by
    have h1 : δ ≤ T - t₀ := (min_le_left _ δm).trans (min_le_right (δ₀ / 2) (T - t₀))
    linarith
  have hgood_δ : ∀ t ∈ Ioc t₀ (t₀ + δ), ∀ i, 0 < g i t := fun t ht i ↦ by
    have hδj (j : Fin 5) : δ ≤ δv j :=
      (min_le_right (min (δ₀ / 2) (T - t₀)) δm).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have hle_j (j : Fin 5) : t ≤ min (t₀ + δv j) T :=
      le_min (by linarith [ht.2, hδj j]) (ht.2.trans hδ_T)
    have h1 : δ ≤ δ₀ / 2 := (min_le_left _ δm).trans (min_le_left (δ₀ / 2) (T - t₀))
    fin_cases i
    · exact hS_right t ⟨ht.1, by linarith [ht.2, half_lt_self hδ₀]⟩
    · exact hgv 0 t ⟨ht.1.le, hle_j 0⟩
    · exact hgv 1 t ⟨ht.1.le, hle_j 1⟩
    · exact hgv 2 t ⟨ht.1.le, hle_j 2⟩
    · exact hgv 3 t ⟨ht.1.le, hle_j 3⟩
    · exact hgv 4 t ⟨ht.1.le, hle_j 4⟩
  have hcheck : ∀ t ∈ Icc (t₀ + δ) T, ∀ i, 0 < g i t := by
    by_contra hfail
    have hxc := hx_cont.mono (Icc_subset_Icc_left (by linarith [ht₀.1] : (0 : ℝ) ≤ t₀ + δ))
    have hg_cont : ∀ i, ContinuousOn (g i) (Icc (t₀ + δ) T) := fun i ↦ by
      fin_cases i
      · exact (coord_cont hxc 0).neg
      all_goals exact coord_cont hxc _
    obtain ⟨t₁, ht₁, hpre, hnn, i₀, hi₀⟩ :=
      first_nonpos_exit hδ_T hg_cont
        (fun i ↦ hgood_δ (t₀ + δ) ⟨by linarith, le_rfl⟩ i) hfail
    have hpre_nn : ∀ s ∈ Icc t₀ t₁, ∀ i, 0 ≤ g i s := fun s hs i ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · fin_cases i <;> dsimp [g] <;> [linarith [hS0]; exact hE0.le; exact hIa0.le;
          exact hIs0.le; exact hH0.le; exact hR0.le]
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hnn i
        · by_cases hδs : s ≤ t₀ + δ
          · exact (hgood_δ s ⟨hgt, hδs⟩ i).le
          · exact (hpre s ⟨(lt_of_not_ge hδs).le, hlt⟩ i).le
    have hxc1 := hx_cont.mono (Icc_subset_Icc ht₀.1.le ht₁.2)
    have ht₀_lt : t₀ ≤ t₁ := by linarith [ht₁.1]
    have hd1 (r : ℝ) (hr : r ∈ Ioo t₀ t₁) :=
      blowup_coord_hasDerivAt (t := r) hx_deriv ⟨ht₀.1.trans hr.1, hr.2.trans_le ht₁.2⟩
    have hR_ge := linear_lower_of_deriv_ge (0 : ℝ) ht₀_lt (coord_cont hxc1 5)
      (fun r hr ↦ (hd1 r hr).2.2.2.2.2.1)
      (fun r hr ↦ by have h := hpre_nn r (Ioo_subset_Icc_self hr); nlinarith [h 2, h 3, h 5])
      t₁ ⟨ht₀_lt, le_rfl⟩
    have hS_pos : 0 < -x t₁ 0 := by
      have h := linear_lower_of_deriv_ge ((9 / 5 : ℝ) * x t₀ 5) ht₀_lt (coord_cont hxc1 0).neg
        (fun r hr ↦ (hd1 r hr).1.neg) (fun r hr ↦ by
          have h := hpre_nn r (Ioo_subset_Icc_self hr)
          have hRr := linear_lower_of_deriv_ge (0 : ℝ) ht₀_lt (coord_cont hxc1 5)
            (fun s hs ↦ (hd1 s hs).2.2.2.2.2.1) (fun s hs ↦ by
              have hs' := hpre_nn s (Ioo_subset_Icc_self hs); nlinarith [hs' 2, hs' 3, hs' 5])
            r (Ioo_subset_Icc_self hr)
          nlinarith [h 0, h 2, h 3, h 4]) t₁ ⟨ht₀_lt, le_rfl⟩
      change -x t₀ 0 + (9 / 5 : ℝ) * x t₀ 5 * (t₁ - t₀) ≤ -x t₁ 0 at h
      have ht₀_lt_t₁ : t₀ < t₁ := by linarith [ht₁.1]
      nlinarith [hS0]
    have hE_pos : 0 < x t₁ 1 := exp_pos_of_deriv_add_mul (9 / 10 : ℝ) ht₀_lt (by norm_num)
      (coord_cont hxc1 1) (fun r hr ↦ (hd1 r hr).2.1)
      (fun r hr ↦ by have h := hpre_nn r (Ioo_subset_Icc_self hr); nlinarith [h 0, h 2, h 3, h 4])
      hE0
    have hIa_pos : 0 < x t₁ 2 := exp_pos_of_deriv_add_mul (1 / 10 : ℝ) ht₀_lt (by norm_num)
      (coord_cont hxc1 2) (fun r hr ↦ (hd1 r hr).2.2.1)
      (fun r hr ↦ by have h := hpre_nn r (Ioo_subset_Icc_self hr); nlinarith [h 1]) hIa0
    have hIs_pos : 0 < x t₁ 3 := exp_pos_of_deriv_add_mul (3 / 20 : ℝ) ht₀_lt (by norm_num)
      (coord_cont hxc1 3) (fun r hr ↦ (hd1 r hr).2.2.2.1)
      (fun r hr ↦ by have h := hpre_nn r (Ioo_subset_Icc_self hr); nlinarith [h 2]) hIs0
    have hH_pos : 0 < x t₁ 4 := exp_pos_of_deriv_add_mul (1 / 20 : ℝ) ht₀_lt (by norm_num)
      (coord_cont hxc1 4) (fun r hr ↦ (hd1 r hr).2.2.2.2.1)
      (fun r hr ↦ by have h := hpre_nn r (Ioo_subset_Icc_self hr); nlinarith [h 3]) hH0
    fin_cases i₀ <;> dsimp [g] at hi₀ <;> linarith
  intro t ht
  by_cases hδt : t ≤ t₀ + δ
  · exact ⟨hgood_δ t ⟨ht.1, hδt⟩ 0, hgood_δ t ⟨ht.1, hδt⟩ 1, hgood_δ t ⟨ht.1, hδt⟩ 2,
      hgood_δ t ⟨ht.1, hδt⟩ 3, hgood_δ t ⟨ht.1, hδt⟩ 4, hgood_δ t ⟨ht.1, hδt⟩ 5⟩
  · have hm : t ∈ Icc (t₀ + δ) T := ⟨(lt_of_not_ge hδt).le, ht.2⟩
    exact ⟨hcheck t hm 0, hcheck t hm 1, hcheck t hm 2,
      hcheck t hm 3, hcheck t hm 4, hcheck t hm 5⟩

private lemma blowup_pre_estimates {T t₀ : ℝ} (hT : 7 ≤ T) (ht₀ : t₀ ∈ Ioo (0 : ℝ) (1 / 200))
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t)
    (hE0 : (1 / 5 : ℝ) < x t₀ 1) (hIa0 : (1 / 5 : ℝ) < x t₀ 2) (hR0 : (2 / 5 : ℝ) < x t₀ 5)
    (hpos : ∀ t ∈ Ioc t₀ T,
      0 < -x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ 0 < x t 5) :
    3 < -x 6 0 ∧ 3 < x 6 1 ∧ 2 < x 6 2 := by
  have ht₀_T : t₀ < T := ht₀.2.trans (by norm_num; linarith)
  have hnn : ∀ t ∈ Icc t₀ T,
      0 ≤ -x t 0 ∧ 0 ≤ x t 1 ∧ 0 ≤ x t 2 ∧ 0 ≤ x t 3 ∧ 0 ≤ x t 4 ∧ 0 ≤ x t 5 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hm := ((hx_cont.mono (Icc_subset_Icc_left ht₀.1.le) t₀ ⟨le_rfl, ht₀_T.le⟩).mono
        Ioc_subset_Icc_self).mono_left (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT ht₀_T))
      have hsub (i : Fin 7) := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hm
      have hmem : Ioc t₀ T ∈ 𝓝[>] t₀ := Ioc_mem_nhdsGT ht₀_T
      exact ⟨ge_of_tendsto (hsub 0).neg (Eventually.mono hmem fun s hs ↦ (hpos s hs).1.le),
        by linarith, by linarith,
        ge_of_tendsto (hsub 3) (Eventually.mono hmem fun s hs ↦ (hpos s hs).2.2.2.1.le),
        ge_of_tendsto (hsub 4) (Eventually.mono hmem fun s hs ↦ (hpos s hs).2.2.2.2.1.le),
        by linarith⟩
    · have h := hpos t ⟨hlt, ht.2⟩
      exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩
  have hxc_t₀ := hx_cont.mono (Icc_subset_Icc_left ht₀.1.le)
  have hxc36 :=
    hx_cont.mono (Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (6 : ℝ) ≤ T))
  have hd36 (s : ℝ) (hs : s ∈ Ioo (3 : ℝ) 6) :=
    blowup_coord_hasDerivAt (t := s) hx_deriv ⟨by linarith [hs.1], by linarith [hs.2, hT]⟩
  have hR_est : ∀ t ∈ Icc (3 : ℝ) 4, 38 ≤ x t 5 := fun t ht ↦ by
    have hR := exp_lower_of_deriv_add_mul (k := -(9 / 5 : ℝ)) (C := 0) ht₀_T.le (by norm_num)
      (coord_cont hxc_t₀ 5)
      (fun s hs ↦
        (blowup_coord_hasDerivAt (t := s) hx_deriv ⟨ht₀.1.trans hs.1, hs.2⟩).2.2.2.2.2.1)
      (fun s hs ↦ by have h := hnn s (Ioo_subset_Icc_self hs); nlinarith [h.2.2.1, h.2.2.2.1])
      t ⟨by linarith [ht₀.2, ht.1], by linarith [ht.2, hT]⟩
    rw [zero_div, sub_zero, add_zero, neg_neg] at hR
    have hexp5 : (5 / 2 : ℝ) ^ 5 ≤ Real.exp ((9 / 5 : ℝ) * (t - t₀)) := by
      calc (5 / 2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := by gcongr; linarith [Real.exp_one_gt_d9]
        _ = Real.exp ((5 : ℕ) * 1) := (Real.exp_nat_mul 1 5).symm
        _ ≤ Real.exp ((9 / 5 : ℝ) * (t - t₀)) := Real.exp_le_exp.mpr (by linarith [ht.1, ht₀.2])
    nlinarith
  have hS_4 : 68 ≤ -x 4 0 := by
    have h := linear_lower_of_deriv_ge (68 : ℝ) (by norm_num : (3 : ℝ) ≤ 4)
      (coord_cont (hxc36.mono (Icc_subset_Icc_right (by norm_num : (4 : ℝ) ≤ 6))) 0).neg
      (fun s hs ↦ (hd36 s ⟨hs.1, by linarith [hs.2]⟩).1.neg) (fun s hs ↦ by
        have hs0 := hnn s ⟨by linarith [ht₀.2, hs.1], by linarith [hs.2, hT]⟩
        have hsR := hR_est s (Ioo_subset_Icc_self hs)
        nlinarith [hs0.1, hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2.1]) 4 ⟨by norm_num, le_rfl⟩
    change -x 3 0 + 68 * (4 - 3) ≤ -x 4 0 at h
    linarith [(hnn 3 ⟨by linarith [ht₀.2], by linarith⟩).1]
  have hS_ge_68 : ∀ t ∈ Icc (4 : ℝ) 6, 68 ≤ -x t 0 := fun t ht ↦ by
    have h := linear_lower_of_deriv_ge (0 : ℝ) (by norm_num : (4 : ℝ) ≤ 6)
      (coord_cont (hxc36.mono (Icc_subset_Icc_left (by norm_num : (3 : ℝ) ≤ 4))) 0).neg
      (fun s hs ↦ (hd36 s ⟨by linarith [hs.1], hs.2⟩).1.neg) (fun s hs ↦ by
        have hs0 := hnn s ⟨by linarith [ht₀.2, hs.1], by linarith [hs.2, hT]⟩
        nlinarith [hs0.1, hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2]) t ht
    change -x 4 0 + 0 * (t - 4) ≤ -x t 0 at h; linarith
  have hIa_est : ∀ t ∈ Icc (4 : ℝ) 6, (1 / 10 : ℝ) ≤ x t 2 := fun t ht ↦ by
    have h := exp_lower_of_deriv_add_mul (k := (1 / 10 : ℝ)) (C := 0) ht₀_T.le (by norm_num)
      (coord_cont hxc_t₀ 2)
      (fun s hs ↦ (blowup_coord_hasDerivAt hx_deriv ⟨ht₀.1.trans hs.1, hs.2⟩).2.2.1)
      (fun s hs ↦ by nlinarith [(hnn s (Ioo_subset_Icc_self hs)).2.1])
      t ⟨by linarith [ht₀.2, ht.1], by linarith [ht.2, hT]⟩
    rw [zero_div, sub_zero, add_zero] at h
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ) * (t - t₀)) := by
      have hpow5 : Real.exp (3 / 5 : ℝ) ^ 5 < 32 := by
        rw [← Real.exp_nat_mul]; norm_num
        calc Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 3 := by gcongr; exact Real.exp_one_lt_three
          _ < 32 := by norm_num
      have hlt2 : Real.exp (3 / 5 : ℝ) < 2 := by
        by_contra hge; linarith [pow_le_pow_left₀ zero_le_two (not_lt.mp hge) 5]
      have hinv : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := by
        rw [Real.exp_neg]; simp only [one_div]; exact inv_anti₀ (Real.exp_pos (3 / 5 : ℝ)) hlt2.le
      exact hinv.trans (Real.exp_le_exp.mpr (by linarith [ht.2, ht₀.1]))
    nlinarith
  have hE_5 : 4 ≤ x 5 1 := by
    have h := exp_lower_of_deriv_add_mul (k := (9 / 10 : ℝ)) (C := (61 / 5 : ℝ))
      (by norm_num : (4 : ℝ) ≤ 5) (by norm_num)
      (coord_cont (hxc36.mono
        (Icc_subset_Icc (by norm_num : (3 : ℝ) ≤ 4) (by norm_num : (5 : ℝ) ≤ 6))) 1)
      (fun s hs ↦ (hd36 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1) (fun s hs ↦ by
        have hs0 := hnn s ⟨by linarith [ht₀.2, hs.1], by linarith [hs.2, hT]⟩
        have hsS := hS_ge_68 s ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
        have hsIa := hIa_est s ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
        nlinarith [hs0.2.2.2.1, hs0.2.2.2.2.1]) 5 ⟨by norm_num, le_rfl⟩
    have hexp_le : Real.exp (-(9 / 10 : ℝ) * (5 - 4)) ≤ 1 / 2 := by
      have hsum3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum3
      norm_num at hsum3
      rw [show -(9 / 10 : ℝ) * (5 - 4) = -(9 / 10 : ℝ) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ Real.exp (9 / 10 : ℝ))
      norm_num at hinv; exact hinv
    have hE4_nn := (hnn 4 ⟨by linarith [ht₀.2], by linarith⟩).2.1
    rw [show (61 / 5 : ℝ) / (9 / 10 : ℝ) = 122 / 9 by norm_num] at h
    nlinarith [Real.exp_pos (-(9 / 10 : ℝ) * (5 - 4))]
  have hE_ge_4 : ∀ t ∈ Icc (5 : ℝ) 6, 4 ≤ x t 1 := fun t ht ↦ by
    have h := exp_lower_of_deriv_add_mul (k := (9 / 10 : ℝ)) (C := (18 / 5 : ℝ))
      (by norm_num : (5 : ℝ) ≤ 6) (by norm_num)
      (coord_cont (hxc36.mono (Icc_subset_Icc_left (by norm_num : (3 : ℝ) ≤ 5))) 1)
      (fun s hs ↦ (hd36 s ⟨by linarith [hs.1], hs.2⟩).2.1) (fun s hs ↦ by
        have hs0 := hnn s ⟨by linarith [ht₀.2, hs.1], by linarith [hs.2, hT]⟩
        have hsS := hS_ge_68 s ⟨by linarith [hs.1], hs.2.le⟩
        have hsIa := hIa_est s ⟨by linarith [hs.1], hs.2.le⟩
        nlinarith [hs0.2.2.2.1, hs0.2.2.2.2.1]) t ht
    rw [show (18 / 5 : ℝ) / (9 / 10 : ℝ) = 4 by norm_num] at h
    nlinarith [Real.exp_pos (-(9 / 10 : ℝ) * (t - 5))]
  have hIa_6 : 36 / 11 ≤ x 6 2 := by
    have h := exp_lower_of_deriv_add_mul (k := (1 / 10 : ℝ)) (C := (18 / 5 : ℝ))
      (by norm_num : (5 : ℝ) ≤ 6) (by norm_num)
      (coord_cont (hxc36.mono (Icc_subset_Icc_left (by norm_num : (3 : ℝ) ≤ 5))) 2)
      (fun s hs ↦ (hd36 s ⟨by linarith [hs.1], hs.2⟩).2.2.1)
      (fun s hs ↦ by linarith [hE_ge_4 s (Ioo_subset_Icc_self hs)]) 6 ⟨by norm_num, le_rfl⟩
    have hexp_le : Real.exp (-(1 / 10 : ℝ) * (6 - 5)) ≤ 10 / 11 := by
      rw [show -(1 / 10 : ℝ) * (6 - 5) = -(1 / 10 : ℝ) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 11 / 10)
        (by linarith [Real.add_one_le_exp (1 / 10 : ℝ)] : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ))
      norm_num at hinv; exact hinv
    have hIa5_nn := (hnn 5 ⟨by linarith [ht₀.2], by linarith⟩).2.2.1
    rw [show (18 / 5 : ℝ) / (1 / 10 : ℝ) = 36 by norm_num] at h
    nlinarith [Real.exp_pos (-(1 / 10 : ℝ) * (6 - 5))]
  refine ⟨by linarith [hS_ge_68 6 ⟨by norm_num, le_rfl⟩],
    by linarith [hE_ge_4 6 ⟨by norm_num, le_rfl⟩], by linarith⟩

private lemma blowup_subsolution_contradiction {T : ℝ} (hT : 7 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t)
    (hpos : ∀ t ∈ Icc (6 : ℝ) 7, 0 ≤ x t 3 ∧ 0 ≤ x t 4 ∧ 0 ≤ x t 5)
    (hS6 : 3 < -x 6 0) (hE6 : 3 < x 6 1) (hIa6 : 2 < x 6 2) : False := by
  let xSub : ℝ → ℝ := fun t ↦ 3 / (7 - t) ^ 2
  let zSub : ℝ → ℝ := fun t ↦ 2 / (7 - t)
  let g : Fin 3 → ℝ → ℝ := fun i t ↦ match i with
    | 0 => -x t 0 - xSub t | 1 => x t 1 - xSub t | 2 => x t 2 - zSub t
  have hsub_t : ∀ t ∈ Ico (6 : ℝ) 7, ∀ i : Fin 3, 0 < g i t := by
    by_contra hfail; push Not at hfail; obtain ⟨tHit, htHit, iHit, hiHit⟩ := hfail
    have hx_sub : Icc (6 : ℝ) tHit ⊆ Icc 0 T := Icc_subset_Icc (by norm_num) (htHit.2.le.trans hT)
    have hxc := hx_cont.mono hx_sub
    have hxSub_c : ContinuousOn xSub (Icc 6 tHit) :=
      continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (by linarith [ht.2, htHit.2])
    have hzSub_c : ContinuousOn zSub (Icc 6 tHit) :=
      continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ by linarith [ht.2, htHit.2]
    have hg_cont : ∀ i, ContinuousOn (g i) (Icc 6 tHit) := fun i ↦ by
      fin_cases i
      · exact (coord_cont hxc 0).neg.sub hxSub_c
      · exact (coord_cont hxc 1).sub hxSub_c
      · exact (coord_cont hxc 2).sub hzSub_c
    have hg_pos : ∀ i, 0 < g i 6 := fun i ↦ by
      fin_cases i <;> dsimp [g, xSub, zSub] <;> norm_num <;> linarith
    obtain ⟨s, hs, hpre, hnn, i₀, hi₀⟩ := first_nonpos_exit htHit.1 hg_cont hg_pos
      fun hall ↦ absurd (hall tHit ⟨htHit.1, le_rfl⟩ iHit) (not_lt.mpr hiHit)
    have hs_oo : s ∈ Ioo (6 : ℝ) 7 := ⟨hs.1, hs.2.trans_lt htHit.2⟩
    have h7s : 0 < 7 - s := by linarith [hs_oo.2]
    have h7s_le : 7 - s ≤ 1 := by linarith [hs_oo.1]
    have hne : 7 - s ≠ 0 := h7s.ne'
    have hl : HasDerivAt (fun r : ℝ ↦ 7 - r) (-1) s :=
      ((hasDerivAt_id' s).const_sub 7).congr_deriv (by ring)
    have hxSub_d : HasDerivAt xSub (6 / (7 - s) ^ 3) s :=
      ((hasDerivAt_const s (3 : ℝ)).div (hl.pow 2) (pow_ne_zero 2 hne)).congr_deriv
        (by dsimp [Pi.pow_apply]; field_simp [hne]; ring)
    have hzSub_d : HasDerivAt zSub (2 / (7 - s) ^ 2) s :=
      ((hasDerivAt_const s (2 : ℝ)).div hl hne).congr_deriv (by field_simp [hne]; ring)
    have hcd :=
      blowup_coord_hasDerivAt (t := s) hx_deriv ⟨by linarith [hs_oo.1], by linarith [hs_oo.2, hT]⟩
    have hS_nn : xSub s ≤ -x s 0 := sub_nonneg.mp (hnn 0)
    have hE_nn : xSub s ≤ x s 1 := sub_nonneg.mp (hnn 1)
    have hIa_nn : zSub s ≤ x s 2 := sub_nonneg.mp (hnn 2)
    have hxS_nn : 0 ≤ -x s 0 := by linarith [hS_nn, show (0 : ℝ) ≤ xSub s by positivity]
    have hxIa_nn : 0 ≤ x s 2 := by linarith [hIa_nn, show (0 : ℝ) ≤ zSub s by positivity]
    have hpos_s := hpos s (Ioo_subset_Icc_self hs_oo)
    have hderiv_pos : ∃ d > 0, HasDerivAt (g i₀) d s := by
      fin_cases i₀
      · refine ⟨_, ?_, hcd.1.neg.sub hxSub_d⟩
        change -x s 0 - 3 / (7 - s) ^ 2 = 0 at hi₀
        have hS_eq : -x s 0 = 3 / (7 - s) ^ 2 := by linarith
        have h1 : (9 / 5 : ℝ) * (3 / (7 - s) ^ 2) * (2 / (7 - s)) - 6 / (7 - s) ^ 3 =
            24 / (5 * (7 - s) ^ 3) := by field_simp [hne]; ring
        have h2 : (9 / 5 : ℝ) * (-x s 0) * x s 2 ≤
            -(2 * ((9 / 10 : ℝ) * x s 2 + (1 / 10 : ℝ) * x s 3 + (1 / 10 : ℝ) * x s 4) * x s 0 -
              (9 / 5 : ℝ) * x s 5) := by
          nlinarith [hxS_nn, hxIa_nn, hpos_s.1, hpos_s.2.1, hpos_s.2.2]
        have h3 : (9 / 5 : ℝ) * (3 / (7 - s) ^ 2) * (2 / (7 - s)) ≤
            (9 / 5 : ℝ) * (-x s 0) * x s 2 := by rw [hS_eq]; gcongr
        linarith [show (0 : ℝ) < 24 / (5 * (7 - s) ^ 3) by positivity]
      · refine ⟨_, ?_, hcd.2.1.sub hxSub_d⟩
        change x s 1 - 3 / (7 - s) ^ 2 = 0 at hi₀
        have hE_eq : x s 1 = 3 / (7 - s) ^ 2 := by linarith
        have h1 : (9 / 5 : ℝ) * (3 / (7 - s) ^ 2) * (2 / (7 - s)) -
            (9 / 10 : ℝ) * (3 / (7 - s) ^ 2) - 6 / (7 - s) ^ 3 =
            ((24 / 5 : ℝ) - (27 / 10 : ℝ) * (7 - s)) / (7 - s) ^ 3 := by field_simp [hne]; ring
        have h2 : (21 / 10 : ℝ) / (7 - s) ^ 3 ≤
            ((24 / 5 : ℝ) - (27 / 10 : ℝ) * (7 - s)) / (7 - s) ^ 3 := by gcongr; nlinarith
        have h3 : (9 / 5 : ℝ) * (-x s 0) * x s 2 ≤
            -2 * ((9 / 10 : ℝ) * x s 2 + (1 / 10 : ℝ) * x s 3 +
              (1 / 10 : ℝ) * x s 4) * x s 0 := by
          nlinarith [hxS_nn, hxIa_nn, hpos_s.1, hpos_s.2.1]
        have h4 : (9 / 5 : ℝ) * (3 / (7 - s) ^ 2) * (2 / (7 - s)) ≤
            (9 / 5 : ℝ) * (-x s 0) * x s 2 := by
          have := mul_le_mul (show (3 / (7 - s) ^ 2 : ℝ) ≤ -x s 0 from hS_nn)
            (show (2 / (7 - s) : ℝ) ≤ x s 2 from hIa_nn) (by positivity) hxS_nn
          linarith
        rw [hE_eq]; linarith [show (0 : ℝ) < (21 / 10 : ℝ) / (7 - s) ^ 3 by positivity]
      · refine ⟨_, ?_, hcd.2.2.1.sub hzSub_d⟩
        change x s 2 - 2 / (7 - s) = 0 at hi₀
        have hIa_eq : x s 2 = 2 / (7 - s) := by linarith
        have h1 : (9 / 10 : ℝ) * (3 / (7 - s) ^ 2) - (1 / 10 : ℝ) * (2 / (7 - s)) -
            2 / (7 - s) ^ 2 = ((7 / 10 : ℝ) - (1 / 5 : ℝ) * (7 - s)) / (7 - s) ^ 2 := by
          field_simp [hne]; ring
        have h2 : (1 / 2 : ℝ) / (7 - s) ^ 2 ≤
            ((7 / 10 : ℝ) - (1 / 5 : ℝ) * (7 - s)) / (7 - s) ^ 2 := by gcongr; nlinarith
        have h3 : (9 / 10 : ℝ) * (3 / (7 - s) ^ 2) ≤ (9 / 10 : ℝ) * x s 1 := by
          linarith [show xSub s ≤ x s 1 from hE_nn]
        rw [hIa_eq]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) / (7 - s) ^ 2 by positivity]
    obtain ⟨d, hd_pos, hd⟩ := hderiv_pos
    obtain ⟨δ, _, hneg⟩ := neg_left_of_hasDerivAt_pos hd hd_pos hi₀
    set u := max 6 (s - δ / 2)
    have hu_pre : u ∈ Ico 6 s := ⟨le_max_left _ _, max_lt hs_oo.1 (by linarith)⟩
    linarith [hpre u hu_pre i₀,
      hneg u ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hu_pre.2⟩]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 7)).exists_bound_of_continuousOn
    ((coord_cont (hx_cont.mono (Icc_subset_Icc_right hT)) 0).neg)
  set K : ℝ := max M 1 + 1; set t := 7 - 1 / K
  have hK1 : 2 ≤ K := by linarith [le_max_right M 1]
  have hinv : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK1
  have ht_mem : t ∈ Ico (6 : ℝ) 7 :=
    ⟨by linarith, by linarith [show (0 : ℝ) < 1 / K by positivity]⟩
  have h1 := hsub_t t ht_mem 0
  change 0 < -x t 0 - 3 / (7 - t) ^ 2 at h1
  have hbd : -x t 0 ≤ M := (le_abs_self (-x t 0)).trans
    (by simpa [Real.norm_eq_abs] using hM t ⟨by linarith [ht_mem.1], ht_mem.2.le⟩)
  have hval : 3 / (7 - t) ^ 2 = 3 * K ^ 2 := by
    rw [show 7 - t = 1 / K by simp only [t]; ring, one_div, inv_pow, div_inv_eq_mul]
  have hK2 : K < 3 * K ^ 2 := by nlinarith [le_max_right M 1]
  linarith [le_max_left M 1]

/-- Finite-time escape from the nonnegative orthant and nonexistence of continuous global
solutions on `[0, T]` (`T ≥ 7`) for the literal COVID-19 ODE under `blowupControl ∈ [0, 1]⁹`
starting from the strictly positive unit-simplex state `blowupInitialState`. -/
theorem literal_box_simplex_escape_and_blowup :
    blowupInitialState ∈ ODE.massSimplex (Fin 7) 1 ∧
      (∀ i, 0 < blowupInitialState i) ∧
      blowupControl ∈ literalControlBox ∧
      (∀ T : ℝ, 1 / 200 ≤ T → ∀ x : ℝ → EuclideanSpace ℝ (Fin 7),
        ContinuousOn x (Icc 0 T) → x 0 = blowupInitialState →
        (∀ t ∈ Ioo 0 T, HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t) →
        x (1 / 200) 0 < 0 ∧ x (1 / 200) ∉ ODE.nonnegOrthant (Fin 7) ∧
          x (1 / 200) ∉ ODE.massSimplex (Fin 7) 1) ∧
      (∀ T : ℝ, 7 ≤ T → ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 7),
        ContinuousOn x (Icc 0 T) ∧ x 0 = blowupInitialState ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt x (literalCovidField blowupParams (x t) blowupControl) t) := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [blowupInitialState],
      by rw [Fin.sum_univ_seven]; norm_num [blowupInitialState]⟩,
    fun i ↦ by fin_cases i <;> norm_num [blowupInitialState],
    fun i ↦ by fin_cases i <;> norm_num [blowupControl], ?_, ?_⟩
  · intro T hT x hx_cont hx0 hx_deriv
    obtain ⟨t₀, ht₀, hS0, hE0, hIa0, hIs0, hH0, hR0⟩ :=
      blowup_initial_cross hT hx_cont hx0 hx_deriv
    have hpos := blowup_positivity ⟨ht₀.1, ht₀.2.trans_le hT⟩ hx_cont hx_deriv
      hS0 (by linarith) (by linarith) hIs0 hH0 (by linarith)
    have hlt : x (1 / 200) 0 < 0 := by linarith [(hpos (1 / 200) ⟨ht₀.2, hT⟩).1]
    exact ⟨hlt, fun hmem ↦ absurd (hmem 0) (not_le_of_gt hlt),
      fun hmem ↦ absurd (hmem.1 0) (not_le_of_gt hlt)⟩
  · rintro T hT ⟨x, hx_cont, hx0, hx_deriv⟩
    obtain ⟨t₀, ht₀, hS0, hE0, hIa0, hIs0, hH0, hR0⟩ :=
      blowup_initial_cross (by linarith) hx_cont hx0 hx_deriv
    have hpos := blowup_positivity ⟨ht₀.1, ht₀.2.trans (by linarith)⟩ hx_cont hx_deriv
      hS0 (by linarith) (by linarith) hIs0 hH0 (by linarith)
    obtain ⟨hS6, hE6, hIa6⟩ := blowup_pre_estimates hT ht₀ hx_cont hx_deriv hE0 hIa0 hR0 hpos
    exact blowup_subsolution_contradiction hT hx_cont hx_deriv
      (fun t ht ↦ let hp := hpos t ⟨by linarith [ht₀.2, ht.1], by linarith [ht.2]⟩
        ⟨hp.2.2.2.1.le, hp.2.2.2.2.1.le, hp.2.2.2.2.2.le⟩)
      hS6 hE6 hIa6

end LiteralBoxBlowup

end Papers.arxiv_2505_18209
