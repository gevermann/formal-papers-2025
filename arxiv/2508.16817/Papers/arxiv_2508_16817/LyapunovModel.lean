module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Largest Lyapunov Exponent, Contractive Reparameterization, and Numerical Estimation

Formalization of the Largest Lyapunov Exponent (LLE) and predictability framework from
`arXiv:2508.16817` (`arXiv:2508.16817`, 2026-02-07 snapshot): general induced
operator-norm and spectral-norm LLE (`lleERealAtWrt`, `lleAtWrt`, `lleERealAt`, `lleAt`),
predictability predicates (`IsPredictableLLE`, `IsUnpredictableLLE`), explicit scalar and diagonal
LLE computations, contractive $\tanh$ SSM parameterizations (Appendix I), renormalized tangent
iteration for LLE estimation (Appendix K.6), and forward Euler discretization time-rescaling
(Appendix L).

## Main declarations

* `Papers.arxiv_2508_16817.prefixOpProd`, `Papers.arxiv_2508_16817.finiteTimeLLEERealWrt`,
  `Papers.arxiv_2508_16817.lleERealAtWrt`, `Papers.arxiv_2508_16817.lleAtWrt`,
  `Papers.arxiv_2508_16817.IsPredictableLLEWrt`,
  `Papers.arxiv_2508_16817.IsUnpredictableLLEWrt`, `Papers.arxiv_2508_16817.prefixMatProd`,
  `Papers.arxiv_2508_16817.finiteTimeLLEEReal`, `Papers.arxiv_2508_16817.lleERealAt`,
  `Papers.arxiv_2508_16817.lleAt`, `Papers.arxiv_2508_16817.IsPredictableLLE`,
  `Papers.arxiv_2508_16817.IsUnpredictableLLE`,
  `Papers.arxiv_2508_16817.lleAt_const_smul_one`, `Papers.arxiv_2508_16817.lleAt_const_diagonal`
* `Papers.arxiv_2508_16817.hasDerivAt_tanh_reparam`,
  `Papers.arxiv_2508_16817.deriv_tanh_reparam`,
  `Papers.arxiv_2508_16817.deriv_tanh_reparam_eq_one_sub_sq`,
  `Papers.arxiv_2508_16817.abs_deriv_tanh_reparam_le`,
  `Papers.arxiv_2508_16817.abs_deriv_tanh_reparam_lt_one`,
  `Papers.arxiv_2508_16817.l2_opNorm_mul_diagonal_le`,
  `Papers.arxiv_2508_16817.rnnStep`, `Papers.arxiv_2508_16817.fderiv_rnnStep`,
  `Papers.arxiv_2508_16817.lipschitz_rnnStep`,
  `Papers.arxiv_2508_16817.isPredictableLLE_of_rnnStep_contraction`,
  `Papers.arxiv_2508_16817.isPredictableLLE_of_tanh_reparam`
* `Papers.arxiv_2508_16817.tangentStep`, `Papers.arxiv_2508_16817.tangentVec`,
  `Papers.arxiv_2508_16817.tangentStretch`, `Papers.arxiv_2508_16817.lleEstimate`,
  `Papers.arxiv_2508_16817.norm_tangentVec`,
  `Papers.arxiv_2508_16817.prefixMatProd_mulVec_eq_prod_smul_tangentVec`,
  `Papers.arxiv_2508_16817.log_norm_prefixMatProd_mulVec_eq_sum_log`
* `Papers.arxiv_2508_16817.eulerStep`, `Papers.arxiv_2508_16817.fderiv_eulerStep`,
  `Papers.arxiv_2508_16817.lle_euler_scaling`,
  `Papers.arxiv_2508_16817.lle_euler_scaling_ereal`,
  `Papers.arxiv_2508_16817.lle_euler_sign_preservation`

## Source correspondence

* `\label{def:predictable_systems}` & `\label{eq:LLE_definition}` (`02_problem_statement.tex`):
  `prefixOpProd`, `lleERealAtWrt`, `lleAtWrt`, `prefixMatProd`, `lleERealAt`, `lleAt`,
  `IsPredictableLLE`, `IsUnpredictableLLE`.
* `\label{app:ssm_param_contract}` (`07_appendix.tex`, Appendix I): `hasDerivAt_tanh_reparam`,
  `abs_deriv_tanh_reparam_le`, `abs_deriv_tanh_reparam_lt_one`, `l2_opNorm_mul_diagonal_le`,
  `rnnStep`, `lipschitz_rnnStep`, `isPredictableLLE_of_rnnStep_contraction`,
  `isPredictableLLE_of_tanh_reparam`.
* `\label{alg:LLE_estimate}` (`07_appendix.tex`, Appendix K.6): `tangentStep`, `tangentVec`,
  `tangentStretch`, `lleEstimate`, `norm_tangentVec`,
  `prefixMatProd_mulVec_eq_prod_smul_tangentVec`, `log_norm_prefixMatProd_mulVec_eq_sum_log`.
* `\label{app:lle}` (`07_appendix.tex`, Appendix L): `eulerStep`, `fderiv_eulerStep`,
  `lle_euler_scaling`, `lle_euler_scaling_ereal`, `lle_euler_sign_preservation`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16817

open scoped Matrix.Norms.L2Operator

/-! ### Section 1: Largest Lyapunov Exponent and Predictability -/

section GeneralOperatorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-composed prefix product `A (N - 1) ∘ ... ∘ A 0` of a sequence of bounded linear
operators `A : ℕ → E →L[ℝ] E`, with `prefixOpProd A 0 = id`. -/
noncomputable def prefixOpProd (A : ℕ → E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | N + 1 => (A N).comp (prefixOpProd A N)

theorem prefixOpProd_def (A : ℕ → E →L[ℝ] E) :
    prefixOpProd A 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ N, prefixOpProd A (N + 1) = (A N).comp (prefixOpProd A N) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem prefixOpProd_zero (A : ℕ → E →L[ℝ] E) :
    prefixOpProd A 0 = ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =] theorem prefixOpProd_succ (A : ℕ → E →L[ℝ] E) (N : ℕ) :
    prefixOpProd A (N + 1) = (A N).comp (prefixOpProd A N) := rfl

/-- Prefix products of a constant operator equal its operator powers. -/
@[simp]
theorem prefixOpProd_const (T : E →L[ℝ] E) (N : ℕ) :
    prefixOpProd (fun _ ↦ T) N = T ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [prefixOpProd_succ, ih, pow_succ', ContinuousLinearMap.mul_def]

/-- Uniform operator-norm bound `∀ t, ‖A t‖ ≤ r` yields `‖prefixOpProd A T‖ ≤ r ^ T`. -/
theorem norm_prefixOpProd_le_pow {A : ℕ → E →L[ℝ] E} {r : ℝ}
    (hr : 0 ≤ r) (hA : ∀ t, ‖A t‖ ≤ r) (T : ℕ) :
    ‖prefixOpProd A T‖ ≤ r ^ T := by
  induction T with
  | zero =>
    rw [prefixOpProd_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ T ih =>
    rw [prefixOpProd_succ, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hA T) ih (norm_nonneg _) hr)

/-- Extended real finite-time Largest Lyapunov Exponent estimator
`(1 / T) * log ‖prefixOpProd A T‖`, evaluating to `⊥` (`-∞`) whenever `prefixOpProd A T = 0`. -/
noncomputable def finiteTimeLLEERealWrt (A : ℕ → E →L[ℝ] E) (T : ℕ) : EReal :=
  if 0 < ‖prefixOpProd A T‖ then (((1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖ : ℝ) : EReal)
  else ⊥

theorem finiteTimeLLEERealWrt_def (A : ℕ → E →L[ℝ] E) (T : ℕ) :
    finiteTimeLLEERealWrt A T =
      if 0 < ‖prefixOpProd A T‖ then
        (((1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖ : ℝ) : EReal)
      else ⊥ := rfl

@[simp, grind =] theorem finiteTimeLLEERealWrt_of_pos {A : ℕ → E →L[ℝ] E} {T : ℕ}
    (hpos : 0 < ‖prefixOpProd A T‖) :
    finiteTimeLLEERealWrt A T =
      (((1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖ : ℝ) : EReal) := by
  simp [finiteTimeLLEERealWrt_def, hpos]

@[simp, grind =] theorem finiteTimeLLEERealWrt_of_zero {A : ℕ → E →L[ℝ] E} {T : ℕ}
    (hzero : prefixOpProd A T = 0) :
    finiteTimeLLEERealWrt A T = ⊥ := by
  simp [finiteTimeLLEERealWrt_def, hzero]

/-- Predicate stating that `A : ℕ → E →L[ℝ] E` has extended Largest Lyapunov Exponent
`lam : EReal` (including `lam = ⊥` for `-∞`) with respect to the operator norm on `E`. -/
def lleERealAtWrt (A : ℕ → E →L[ℝ] E) (lam : EReal) : Prop :=
  Filter.Tendsto (finiteTimeLLEERealWrt A) Filter.atTop (nhds lam)

theorem lleERealAtWrt_def (A : ℕ → E →L[ℝ] E) (lam : EReal) :
    lleERealAtWrt A lam ↔ Filter.Tendsto (finiteTimeLLEERealWrt A) Filter.atTop (nhds lam) :=
  Iff.rfl

@[simp, grind =] theorem lleERealAtWrt_iff {A : ℕ → E →L[ℝ] E} {lam : EReal} :
    lleERealAtWrt A lam ↔ Filter.Tendsto (finiteTimeLLEERealWrt A) Filter.atTop (nhds lam) :=
  Iff.rfl

/-- Uniqueness of the extended Largest Lyapunov Exponent limit for `lleERealAtWrt`. -/
theorem lleERealAtWrt_unique {A : ℕ → E →L[ℝ] E} {lam₁ lam₂ : EReal}
    (h₁ : lleERealAtWrt A lam₁) (h₂ : lleERealAtWrt A lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Predicate stating that `A : ℕ → E →L[ℝ] E` has finite real Largest Lyapunov Exponent
`lam : ℝ`: `prefixOpProd A T` is eventually nonzero and `(1 / T) * Real.log ‖prefixOpProd A T‖`
tends to `lam`. -/
def lleAtWrt (A : ℕ → E →L[ℝ] E) (lam : ℝ) : Prop :=
  (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixOpProd A T‖) ∧
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖)
      Filter.atTop (nhds lam)

theorem lleAtWrt_def (A : ℕ → E →L[ℝ] E) (lam : ℝ) :
    lleAtWrt A lam ↔
      (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixOpProd A T‖) ∧
        Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖)
          Filter.atTop (nhds lam) := Iff.rfl

@[simp, grind =] theorem lleAtWrt_iff {A : ℕ → E →L[ℝ] E} {lam : ℝ} :
    lleAtWrt A lam ↔
      (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixOpProd A T‖) ∧
        Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖)
          Filter.atTop (nhds lam) := Iff.rfl

/-- Finite real `lleAtWrt A lam` coincides with `lleERealAtWrt A (lam : EReal)`. -/
theorem lleAtWrt_iff_lleERealAtWrt {A : ℕ → E →L[ℝ] E} {lam : ℝ} :
    lleAtWrt A lam ↔ lleERealAtWrt A (lam : EReal) := by
  constructor
  · rintro ⟨hpos, hlim⟩
    rw [lleERealAtWrt_iff]
    refine (EReal.tendsto_coe.mpr hlim).congr' ?_
    filter_upwards [hpos] with T hT
    exact (finiteTimeLLEERealWrt_of_pos hT).symm
  · intro hlim
    rw [lleERealAtWrt_iff] at hlim
    have hmem : Set.Ioo ((lam - 1 : ℝ) : EReal) ((lam + 1 : ℝ) : EReal) ∈ nhds (lam : EReal) :=
      Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
        (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev := hlim.eventually hmem
    have hpos : ∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixOpProd A T‖ := by
      filter_upwards [hev] with T hT
      by_contra hnot
      simp only [finiteTimeLLEERealWrt_def, hnot, ↓reduceIte] at hT
      exact absurd hT.1 (not_lt_of_ge bot_le)
    refine ⟨hpos, EReal.tendsto_coe.mp (hlim.congr' ?_)⟩
    filter_upwards [hpos] with T hT
    exact finiteTimeLLEERealWrt_of_pos hT

/-- Uniqueness of the Largest Lyapunov Exponent limit for `lleAtWrt`. -/
theorem lleAtWrt_unique {A : ℕ → E →L[ℝ] E} {lam₁ lam₂ : ℝ}
    (h₁ : lleAtWrt A lam₁) (h₂ : lleAtWrt A lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- If `prefixOpProd A T` vanishes for all sufficiently large `T`, then `A` has extended LLE
`⊥` (`-∞`). -/
theorem lleERealAtWrt_bot_of_eventually_zero {A : ℕ → E →L[ℝ] E}
    (hzero : ∀ᶠ T : ℕ in Filter.atTop, prefixOpProd A T = 0) :
    lleERealAtWrt A ⊥ := by
  rw [lleERealAtWrt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hzero] with T hT
  exact (finiteTimeLLEERealWrt_of_zero hT).symm

/-- If `∀ t, ‖A t‖ ≤ r` with `0 < r` and `lleERealAtWrt A lam`, then `lam ≤ (Real.log r : EReal)`.
-/
theorem lleERealAtWrt_le_log_of_norm_le {A : ℕ → E →L[ℝ] E} {r : ℝ} (hr : 0 < r)
    (hA : ∀ t, ‖A t‖ ≤ r) {lam : EReal} (hlam : lleERealAtWrt A lam) :
    lam ≤ (Real.log r : EReal) := by
  refine le_of_tendsto hlam ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT1
  by_cases hpos : 0 < ‖prefixOpProd A T‖
  · rw [finiteTimeLLEERealWrt_of_pos hpos, EReal.coe_le_coe_iff]
    have hTpos : (0 : ℝ) < T := by positivity
    have hlog : Real.log ‖prefixOpProd A T‖ ≤ (T : ℝ) * Real.log r := by
      simpa only [Real.log_pow] using
        Real.log_le_log hpos (norm_prefixOpProd_le_pow hr.le hA T)
    calc (1 / (T : ℝ)) * Real.log ‖prefixOpProd A T‖
        ≤ (1 / (T : ℝ)) * ((T : ℝ) * Real.log r) :=
          mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hTpos.le)
      _ = Real.log r := by field_simp [hTpos.ne']
  · simp only [finiteTimeLLEERealWrt_def, hpos, ↓reduceIte]
    exact bot_le

/-- A sequence of linear operators is predictable with respect to the induced norm on `E` if it
admits a strictly negative extended Largest Lyapunov Exponent `lam < 0` (including `lam = ⊥`). -/
def IsPredictableLLEWrt (A : ℕ → E →L[ℝ] E) : Prop := ∃ lam : EReal, lam < 0 ∧ lleERealAtWrt A lam

theorem isPredictableLLEWrt_def (A : ℕ → E →L[ℝ] E) :
    IsPredictableLLEWrt A ↔ ∃ lam : EReal, lam < 0 ∧ lleERealAtWrt A lam := Iff.rfl

@[simp, grind =] theorem isPredictableLLEWrt_iff {A : ℕ → E →L[ℝ] E} :
    IsPredictableLLEWrt A ↔ ∃ lam : EReal, lam < 0 ∧ lleERealAtWrt A lam := Iff.rfl

/-- A sequence of linear operators is unpredictable with respect to the induced norm on `E` if it
admits a nonnegative extended Largest Lyapunov Exponent `0 ≤ lam`. -/
def IsUnpredictableLLEWrt (A : ℕ → E →L[ℝ] E) : Prop :=
  ∃ lam : EReal, 0 ≤ lam ∧ lleERealAtWrt A lam

theorem isUnpredictableLLEWrt_def (A : ℕ → E →L[ℝ] E) :
    IsUnpredictableLLEWrt A ↔ ∃ lam : EReal, 0 ≤ lam ∧ lleERealAtWrt A lam := Iff.rfl

@[simp, grind =] theorem isUnpredictableLLEWrt_iff {A : ℕ → E →L[ℝ] E} :
    IsUnpredictableLLEWrt A ↔ ∃ lam : EReal, 0 ≤ lam ∧ lleERealAtWrt A lam := Iff.rfl

/-- Predictability and unpredictability are disjoint. -/
theorem not_isUnpredictableLLEWrt_of_isPredictableLLEWrt {A : ℕ → E →L[ℝ] E}
    (h : IsPredictableLLEWrt A) : ¬ IsUnpredictableLLEWrt A := by
  rintro ⟨lam₁, hnonneg, h₁⟩
  obtain ⟨lam₂, hneg, h₂⟩ := h
  have heq : lam₁ = lam₂ := lleERealAtWrt_unique h₁ h₂
  subst heq
  exact not_lt_of_ge hnonneg hneg

/-- When `lleERealAtWrt A lam` holds, predictability is equivalent to `lam < 0`. -/
theorem isPredictableLLEWrt_iff_of_lleERealAtWrt {A : ℕ → E →L[ℝ] E} {lam : EReal}
    (hlam : lleERealAtWrt A lam) : IsPredictableLLEWrt A ↔ lam < 0 :=
  ⟨fun ⟨_, hneg, hlam'⟩ ↦ by rwa [lleERealAtWrt_unique hlam hlam'], fun hneg ↦ ⟨lam, hneg, hlam⟩⟩

/-- When finite `lleAtWrt A lam` holds, predictability is equivalent to `lam < 0`. -/
theorem isPredictableLLEWrt_iff_of_lleAtWrt {A : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlam : lleAtWrt A lam) : IsPredictableLLEWrt A ↔ lam < 0 := by
  rw [isPredictableLLEWrt_iff_of_lleERealAtWrt (lleAtWrt_iff_lleERealAtWrt.mp hlam),
    ← EReal.coe_zero, EReal.coe_lt_coe_iff]

/-- When `lleERealAtWrt A lam` holds, unpredictability is equivalent to `0 ≤ lam`. -/
theorem isUnpredictableLLEWrt_iff_of_lleERealAtWrt {A : ℕ → E →L[ℝ] E} {lam : EReal}
    (hlam : lleERealAtWrt A lam) : IsUnpredictableLLEWrt A ↔ 0 ≤ lam :=
  ⟨fun ⟨_, hnn, hlam'⟩ ↦ by rwa [lleERealAtWrt_unique hlam hlam'], fun hnn ↦ ⟨lam, hnn, hlam⟩⟩

/-- When finite `lleAtWrt A lam` holds, unpredictability is equivalent to `0 ≤ lam`. -/
theorem isUnpredictableLLEWrt_iff_of_lleAtWrt {A : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlam : lleAtWrt A lam) : IsUnpredictableLLEWrt A ↔ 0 ≤ lam := by
  rw [isUnpredictableLLEWrt_iff_of_lleERealAtWrt (lleAtWrt_iff_lleERealAtWrt.mp hlam),
    ← EReal.coe_zero, EReal.coe_le_coe_iff]

/-- When an extended LLE exists, `IsUnpredictableLLEWrt A` is equivalent to
`¬ IsPredictableLLEWrt A`. -/
theorem isUnpredictableLLEWrt_iff_not_isPredictableLLEWrt_of_exists {A : ℕ → E →L[ℝ] E}
    (hex : ∃ lam : EReal, lleERealAtWrt A lam) :
    IsUnpredictableLLEWrt A ↔ ¬ IsPredictableLLEWrt A := by
  obtain ⟨lam, hlam⟩ := hex
  rw [isUnpredictableLLEWrt_iff_of_lleERealAtWrt hlam,
    isPredictableLLEWrt_iff_of_lleERealAtWrt hlam, not_lt]

/-- Eventually vanishing prefix products are predictable (`lam = ⊥ < 0`). -/
theorem isPredictableLLEWrt_of_eventually_zero {A : ℕ → E →L[ℝ] E}
    (hzero : ∀ᶠ T : ℕ in Filter.atTop, prefixOpProd A T = 0) :
    IsPredictableLLEWrt A :=
  ⟨⊥, EReal.bot_lt_coe 0, lleERealAtWrt_bot_of_eventually_zero hzero⟩

/-- Uniform strict contraction `∀ t, ‖A t‖ ≤ r` (`0 ≤ r < 1`) with an extended LLE `lam` implies
predictability (covering `r = 0`, finite-time nilpotency, super-exponential decay, and finite
`lam < 0`). -/
theorem isPredictableLLEWrt_of_norm_lt_one {A : ℕ → E →L[ℝ] E} {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hA : ∀ t, ‖A t‖ ≤ r) {lam : EReal}
    (hlam : lleERealAtWrt A lam) : IsPredictableLLEWrt A := by
  rcases hr₀.eq_or_lt with rfl | hr_pos
  · refine isPredictableLLEWrt_of_eventually_zero ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    exact norm_le_zero_iff.mp ((norm_prefixOpProd_le_pow le_rfl hA T).trans
      (by simp [zero_pow (Nat.ne_of_gt hT)]))
  · exact (isPredictableLLEWrt_iff_of_lleERealAtWrt hlam).mpr
      ((lleERealAtWrt_le_log_of_norm_le hr_pos hA hlam).trans_lt
        (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact Real.log_neg hr_pos hr₁))

end GeneralOperatorNorm

section MatrixLLE

/-- Left-multiplied prefix product `J (N - 1) * ... * J 0` of a sequence of `D × D` real
Jacobian matrices, with `prefixMatProd J 0 = 1`. -/
def prefixMatProd {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    ℕ → Matrix (Fin D) (Fin D) ℝ
  | 0 => 1
  | N + 1 => J N * prefixMatProd J N

theorem prefixMatProd_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    prefixMatProd J 0 = 1 ∧ ∀ N, prefixMatProd J (N + 1) = J N * prefixMatProd J N :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem prefixMatProd_zero {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    prefixMatProd J 0 = 1 := rfl

@[simp, grind =] theorem prefixMatProd_succ {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (N : ℕ) :
    prefixMatProd J (N + 1) = J N * prefixMatProd J N := rfl

/-- Prefix products of a constant matrix equal its matrix powers. -/
@[simp]
theorem prefixMatProd_const {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (N : ℕ) :
    prefixMatProd (fun _ ↦ A) N = A ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [prefixMatProd_succ, ih, pow_succ']

/-- `Matrix.toEuclideanCLM` intertwines `prefixMatProd` and `prefixOpProd`. -/
theorem toEuclideanCLM_prefixMatProd {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (T : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (prefixMatProd J T) =
      prefixOpProd (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) T := by
  induction T with
  | zero => rw [prefixMatProd_zero, prefixOpProd_zero, map_one]; rfl
  | succ T ih => rw [prefixMatProd_succ, prefixOpProd_succ, map_mul, ← ih]; rfl

/-- Determinant of a prefix product equals the product of determinants. -/
theorem det_prefixMatProd {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (T : ℕ) :
    (prefixMatProd J T).det = ∏ t ∈ Finset.range T, (J t).det := by
  induction T with
  | zero => simp
  | succ T ih => rw [prefixMatProd_succ, Matrix.det_mul, ih, Finset.prod_range_succ, mul_comm]

/-- Uniform spectral-norm bound `∀ t, ‖J t‖ ≤ r` yields `‖prefixMatProd J T‖ ≤ r ^ T`. -/
theorem norm_prefixMatProd_le_pow {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ t, ‖J t‖ ≤ r) (T : ℕ) :
    ‖prefixMatProd J T‖ ≤ r ^ T := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_prefixMatProd]
  exact norm_prefixOpProd_le_pow hr
    (fun t ↦ by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hJ t) T

/-- Extended real finite-time Largest Lyapunov Exponent estimator
`(1 / T) * log ‖prefixMatProd J T‖` in the Euclidean `ℓ²` operator norm, evaluating to `⊥` (`-∞`)
whenever `prefixMatProd J T = 0`. -/
noncomputable def finiteTimeLLEEReal {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (T : ℕ) : EReal :=
  if 0 < ‖prefixMatProd J T‖ then (((1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖ : ℝ) : EReal)
  else ⊥

theorem finiteTimeLLEEReal_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (T : ℕ) :
    finiteTimeLLEEReal J T =
      if 0 < ‖prefixMatProd J T‖ then
        (((1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖ : ℝ) : EReal)
      else ⊥ := rfl

@[simp, grind =] theorem finiteTimeLLEEReal_of_pos {D : ℕ}
    {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {T : ℕ} (hpos : 0 < ‖prefixMatProd J T‖) :
    finiteTimeLLEEReal J T = (((1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖ : ℝ) : EReal) := by
  simp [finiteTimeLLEEReal_def, hpos]

@[simp, grind =] theorem finiteTimeLLEEReal_of_zero {D : ℕ}
    {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {T : ℕ} (hzero : prefixMatProd J T = 0) :
    finiteTimeLLEEReal J T = ⊥ := by
  simp [finiteTimeLLEEReal_def, hzero]

/-- `finiteTimeLLEEReal` coincides with `finiteTimeLLEERealWrt` via `Matrix.toEuclideanCLM`. -/
theorem finiteTimeLLEEReal_eq_wrt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (T : ℕ) :
    finiteTimeLLEEReal J T =
      finiteTimeLLEERealWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) T := by
  simp only [finiteTimeLLEEReal_def, finiteTimeLLEERealWrt_def, ← toEuclideanCLM_prefixMatProd,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- Predicate stating that a matrix sequence `J : ℕ → Matrix (Fin D) (Fin D) ℝ` has extended
Largest Lyapunov Exponent `lam : EReal` in the Euclidean `ℓ²` operator norm. -/
noncomputable def lleERealAt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : EReal) : Prop :=
  Filter.Tendsto (finiteTimeLLEEReal J) Filter.atTop (nhds lam)

theorem lleERealAt_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : EReal) :
    lleERealAt J lam ↔ Filter.Tendsto (finiteTimeLLEEReal J) Filter.atTop (nhds lam) := Iff.rfl

@[simp, grind =] theorem lleERealAt_iff {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {lam : EReal} :
    lleERealAt J lam ↔ Filter.Tendsto (finiteTimeLLEEReal J) Filter.atTop (nhds lam) := Iff.rfl

/-- `lleERealAt` coincides with `lleERealAtWrt` via `Matrix.toEuclideanCLM`. -/
theorem lleERealAt_iff_lleERealAtWrt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : EReal) :
    lleERealAt J lam ↔ lleERealAtWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) lam := by
  simp only [lleERealAt_iff, lleERealAtWrt_iff]
  rw [show finiteTimeLLEEReal J =
      finiteTimeLLEERealWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) from
    funext (finiteTimeLLEEReal_eq_wrt J)]

/-- Uniqueness of the extended Largest Lyapunov Exponent limit for `lleERealAt`. -/
theorem lleERealAt_unique {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam₁ lam₂ : EReal}
    (h₁ : lleERealAt J lam₁) (h₂ : lleERealAt J lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Predicate stating that a matrix sequence `J : ℕ → Matrix (Fin D) (Fin D) ℝ` has finite real
Largest Lyapunov Exponent `lam : ℝ` in the Euclidean `ℓ²` operator norm: `prefixMatProd J T` is
eventually nonzero and `(1 / T) * Real.log ‖prefixMatProd J T‖` tends to `lam`. -/
noncomputable def lleAt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : ℝ) : Prop :=
  (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixMatProd J T‖) ∧
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖)
      Filter.atTop (nhds lam)

theorem lleAt_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : ℝ) :
    lleAt J lam ↔
      (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixMatProd J T‖) ∧
        Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖)
          Filter.atTop (nhds lam) := Iff.rfl

@[simp, grind =] theorem lleAt_iff {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam : ℝ} :
    lleAt J lam ↔
      (∀ᶠ T : ℕ in Filter.atTop, 0 < ‖prefixMatProd J T‖) ∧
        Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖)
          Filter.atTop (nhds lam) := Iff.rfl

/-- `lleAt` coincides with `lleAtWrt` via `Matrix.toEuclideanCLM`. -/
theorem lleAt_iff_lleAtWrt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (lam : ℝ) :
    lleAt J lam ↔ lleAtWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) lam := by
  simp only [lleAt_iff, lleAtWrt_iff, ← toEuclideanCLM_prefixMatProd,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- Finite real `lleAt J lam` coincides with `lleERealAt J (lam : EReal)`. -/
theorem lleAt_iff_lleERealAt {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam : ℝ} :
    lleAt J lam ↔ lleERealAt J (lam : EReal) := by
  rw [lleAt_iff_lleAtWrt, lleERealAt_iff_lleERealAtWrt]
  exact lleAtWrt_iff_lleERealAtWrt

/-- Uniqueness of the Largest Lyapunov Exponent limit for `lleAt`. -/
theorem lleAt_unique {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : lleAt J lam₁) (h₂ : lleAt J lam₂) : lam₁ = lam₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- A matrix Jacobian sequence `J` is predictable if it admits a strictly negative extended LLE
`lam < 0` (including `lam = ⊥`). -/
noncomputable def IsPredictableLLE {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ lam : EReal, lam < 0 ∧ lleERealAt J lam

theorem isPredictableLLE_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    IsPredictableLLE J ↔ ∃ lam : EReal, lam < 0 ∧ lleERealAt J lam := Iff.rfl

@[simp, grind =] theorem isPredictableLLE_iff {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} :
    IsPredictableLLE J ↔ ∃ lam : EReal, lam < 0 ∧ lleERealAt J lam := Iff.rfl

/-- `IsPredictableLLE` matches `IsPredictableLLEWrt` via `Matrix.toEuclideanCLM`. -/
theorem isPredictableLLE_iff_wrt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    IsPredictableLLE J ↔ IsPredictableLLEWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) := by
  simp only [isPredictableLLE_iff, isPredictableLLEWrt_iff, lleERealAt_iff_lleERealAtWrt]

/-- A matrix Jacobian sequence `J` is unpredictable if it admits a nonnegative extended LLE
`0 ≤ lam`. -/
noncomputable def IsUnpredictableLLE {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ lam : EReal, 0 ≤ lam ∧ lleERealAt J lam

theorem isUnpredictableLLE_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    IsUnpredictableLLE J ↔ ∃ lam : EReal, 0 ≤ lam ∧ lleERealAt J lam := Iff.rfl

@[simp, grind =] theorem isUnpredictableLLE_iff {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} :
    IsUnpredictableLLE J ↔ ∃ lam : EReal, 0 ≤ lam ∧ lleERealAt J lam := Iff.rfl

/-- `IsUnpredictableLLE` matches `IsUnpredictableLLEWrt` via `Matrix.toEuclideanCLM`. -/
theorem isUnpredictableLLE_iff_wrt {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) :
    IsUnpredictableLLE J ↔
      IsUnpredictableLLEWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) := by
  simp only [isUnpredictableLLE_iff, isUnpredictableLLEWrt_iff, lleERealAt_iff_lleERealAtWrt]

/-- Predictability and unpredictability are disjoint for matrix Jacobian sequences. -/
theorem not_isUnpredictableLLE_of_isPredictableLLE {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    (h : IsPredictableLLE J) : ¬ IsUnpredictableLLE J := by
  rw [isUnpredictableLLE_iff_wrt]
  exact not_isUnpredictableLLEWrt_of_isPredictableLLEWrt ((isPredictableLLE_iff_wrt J).mp h)

/-- When `lleERealAt J lam` holds, `IsPredictableLLE J` is equivalent to `lam < 0`. -/
theorem isPredictableLLE_iff_of_lleERealAt {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {lam : EReal} (hlam : lleERealAt J lam) : IsPredictableLLE J ↔ lam < 0 := by
  rw [isPredictableLLE_iff_wrt, lleERealAt_iff_lleERealAtWrt] at *
  exact isPredictableLLEWrt_iff_of_lleERealAtWrt hlam

/-- When finite `lleAt J lam` holds, `IsPredictableLLE J` is equivalent to `lam < 0`. -/
theorem isPredictableLLE_iff_of_lleAt {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam : ℝ}
    (hlam : lleAt J lam) : IsPredictableLLE J ↔ lam < 0 := by
  rw [isPredictableLLE_iff_wrt, lleAt_iff_lleAtWrt] at *
  exact isPredictableLLEWrt_iff_of_lleAtWrt hlam

/-- When `lleERealAt J lam` holds, `IsUnpredictableLLE J` is equivalent to `0 ≤ lam`. -/
theorem isUnpredictableLLE_iff_of_lleERealAt {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {lam : EReal} (hlam : lleERealAt J lam) : IsUnpredictableLLE J ↔ 0 ≤ lam := by
  rw [isUnpredictableLLE_iff_wrt, lleERealAt_iff_lleERealAtWrt] at *
  exact isUnpredictableLLEWrt_iff_of_lleERealAtWrt hlam

/-- When finite `lleAt J lam` holds, `IsUnpredictableLLE J` is equivalent to `0 ≤ lam`. -/
theorem isUnpredictableLLE_iff_of_lleAt {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {lam : ℝ}
    (hlam : lleAt J lam) : IsUnpredictableLLE J ↔ 0 ≤ lam := by
  rw [isUnpredictableLLE_iff_wrt, lleAt_iff_lleAtWrt] at *
  exact isUnpredictableLLEWrt_iff_of_lleAtWrt hlam

/-- When an extended LLE exists, `IsUnpredictableLLE J` is equivalent to
`¬ IsPredictableLLE J`. -/
theorem isUnpredictableLLE_iff_not_isPredictableLLE_of_exists {D : ℕ}
    {J : ℕ → Matrix (Fin D) (Fin D) ℝ} (hex : ∃ lam : EReal, lleERealAt J lam) :
    IsUnpredictableLLE J ↔ ¬ IsPredictableLLE J := by
  rw [isUnpredictableLLE_iff_wrt, isPredictableLLE_iff_wrt]
  exact isUnpredictableLLEWrt_iff_not_isPredictableLLEWrt_of_exists
    (let ⟨lam, h⟩ := hex; ⟨lam, (lleERealAt_iff_lleERealAtWrt J lam).mp h⟩)

/-- Two-sided exponential norm envelopes
`b * exp (lam * T) ≤ ‖prefixMatProd J T‖ ≤ a * exp (lam * T)` with `b, a > 0` imply
`lleAt J lam`. -/
theorem lleAt_of_exp_bounds {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {a b lam : ℝ}
    (hb : 0 < b) (ha : 0 < a)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop,
      b * Real.exp (lam * T) ≤ ‖prefixMatProd J T‖ ∧
        ‖prefixMatProd J T‖ ≤ a * Real.exp (lam * T)) :
    lleAt J lam := by
  have hlim (c : ℝ) : Filter.Tendsto (fun T : ℕ ↦ Real.log c / (T : ℝ) + lam)
      Filter.atTop (nhds lam) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := lam))
  have hmul_eq (c : ℝ) {T : ℕ} (hT : (0 : ℝ) < T) :
      (1 / (T : ℝ)) * (Real.log c + lam * T) = Real.log c / (T : ℝ) + lam := by
    field_simp [hT.ne']
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim b) (hlim a) ?_ ?_⟩
  · filter_upwards [hbound] with T hT
    exact lt_of_lt_of_le (mul_pos hb (Real.exp_pos _)) hT.1
  · filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT _
    have hTpos : (0 : ℝ) < T := by positivity
    have hlog := Real.log_le_log (mul_pos hb (Real.exp_pos _)) hT.1
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact (hmul_eq b hTpos) ▸ mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hTpos.le)
  · filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT _
    have hTpos : (0 : ℝ) < T := by positivity
    have hlog := Real.log_le_log (lt_of_lt_of_le (mul_pos hb (Real.exp_pos _)) hT.1) hT.2
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact (mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hTpos.le)).trans_eq (hmul_eq a hTpos)

/-- If `prefixMatProd J T` vanishes for all sufficiently large `T`, then `lleERealAt J ⊥` and `J`
is predictable. -/
theorem lleERealAt_bot_of_eventually_zero {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    (hzero : ∀ᶠ T : ℕ in Filter.atTop, prefixMatProd J T = 0) :
    lleERealAt J ⊥ := by
  rw [lleERealAt_iff_lleERealAtWrt]
  refine lleERealAtWrt_bot_of_eventually_zero ?_
  filter_upwards [hzero] with T hT
  rw [← toEuclideanCLM_prefixMatProd, hT, map_zero]

/-- Eventually vanishing matrix prefix products are predictable (`lam = ⊥ < 0`). -/
theorem isPredictableLLE_of_eventually_zero {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ}
    (hzero : ∀ᶠ T : ℕ in Filter.atTop, prefixMatProd J T = 0) :
    IsPredictableLLE J :=
  ⟨⊥, EReal.bot_lt_coe 0, lleERealAt_bot_of_eventually_zero hzero⟩

/-- If `∀ t, ‖J t‖ ≤ r` with `0 < r` and `lleERealAt J lam`, then `lam ≤ (Real.log r : EReal)`. -/
theorem lleEReal_le_log_of_norm_le {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {r : ℝ}
    (hr : 0 < r) (hJ : ∀ t, ‖J t‖ ≤ r) {lam : EReal} (hlam : lleERealAt J lam) :
    lam ≤ (Real.log r : EReal) := by
  rw [lleERealAt_iff_lleERealAtWrt] at hlam
  exact lleERealAtWrt_le_log_of_norm_le hr
    (fun t ↦ by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hJ t) hlam

/-- If `∀ t, ‖J t‖ ≤ r` with `0 < r` and `lleAt J lam`, then `lam ≤ Real.log r`. -/
theorem lle_le_log_of_norm_le {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {r lam : ℝ}
    (hr : 0 < r) (hJ : ∀ t, ‖J t‖ ≤ r) (hlam : lleAt J lam) : lam ≤ Real.log r := by
  have hle := lleEReal_le_log_of_norm_le hr hJ (lleAt_iff_lleERealAt.mp hlam)
  exact EReal.coe_le_coe_iff.mp hle

/-- If `∀ t, ‖J t‖ ≤ r` with `0 ≤ r < 1` and `lleERealAt J lam`, then `J` is predictable. -/
theorem isPredictableLLE_of_norm_lt_one {D : ℕ} {J : ℕ → Matrix (Fin D) (Fin D) ℝ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (hJ : ∀ t, ‖J t‖ ≤ r) {lam : EReal}
    (hlam : lleERealAt J lam) : IsPredictableLLE J := by
  rw [isPredictableLLE_iff_wrt]
  rw [lleERealAt_iff_lleERealAtWrt] at hlam
  exact isPredictableLLEWrt_of_norm_lt_one hr_nn hr_lt
    (fun t ↦ by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hJ t) hlam

/-- Prefix products of scalar matrices `c • 1` equal `(c ^ T) • 1`. -/
theorem prefixMatProd_const_smul_one {D : ℕ} (c : ℝ) (T : ℕ) :
    prefixMatProd (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) T =
      (c ^ T) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [prefixMatProd_succ, ih, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      pow_succ']

/-- For `c ≠ 0` and `0 < D`, the constant scalar-matrix sequence `fun _ ↦ c • 1` has Largest
Lyapunov Exponent `Real.log |c|`. -/
theorem lleAt_const_smul_one {D : ℕ} (hD : 0 < D) {c : ℝ} (hc : c ≠ 0) :
    lleAt (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) (Real.log |c|) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hnorm_one : ‖(1 : Matrix (Fin D) (Fin D) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
      (by simpa only [Real.norm_eq_abs, abs_one] using
        norm_le_pi_norm (fun _ : Fin D ↦ (1 : ℝ)) ⟨0, hD⟩)
  refine lleAt_of_exp_bounds zero_lt_one zero_lt_one ?_
  filter_upwards with T
  have hnorm : ‖prefixMatProd (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) T‖ = |c| ^ T := by
    rw [prefixMatProd_const_smul_one, ← Matrix.l2_opNorm_toEuclideanCLM, map_smul, norm_smul,
      Real.norm_eq_abs, Matrix.l2_opNorm_toEuclideanCLM, hnorm_one, mul_one, abs_pow]
  have hexp : 1 * Real.exp (Real.log |c| * T) = |c| ^ T := by
    rw [one_mul, mul_comm, Real.exp_nat_mul, Real.exp_log (abs_pos.mpr hc)]
  exact ⟨(hnorm.trans hexp.symm).ge, (hnorm.trans hexp.symm).le⟩

/-- For `0 < D` and any `c : ℝ` (including `c = 0`), `fun _ ↦ c • 1` is predictable if and only if
`|c| < 1`. -/
theorem isPredictableLLE_const_smul_one_iff {D : ℕ} (hD : 0 < D) (c : ℝ) :
    IsPredictableLLE (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) ↔ |c| < 1 := by
  by_cases hc : c = 0
  · subst hc
    have hz : ∀ᶠ T : ℕ in Filter.atTop,
        prefixMatProd (fun _ ↦ (0 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) T = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      rw [prefixMatProd_const_smul_one, zero_pow (Nat.ne_of_gt hT), zero_smul]
    simpa using isPredictableLLE_of_eventually_zero hz
  · rw [isPredictableLLE_iff_of_lleAt (lleAt_const_smul_one hD hc)]
    exact Real.log_neg_iff (abs_pos.mpr hc)

/-- For `0 < D` and any `c : ℝ` (including `c = 0`), `fun _ ↦ c • 1` is unpredictable if and only
if `1 ≤ |c|`. -/
theorem isUnpredictableLLE_const_smul_one_iff {D : ℕ} (hD : 0 < D) (c : ℝ) :
    IsUnpredictableLLE (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) ↔ 1 ≤ |c| := by
  have hex : ∃ lam : EReal, lleERealAt (fun _ ↦ c • (1 : Matrix (Fin D) (Fin D) ℝ)) lam := by
    by_cases hc : c = 0
    · refine ⟨⊥, lleERealAt_bot_of_eventually_zero ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      rw [prefixMatProd_const_smul_one, hc, zero_pow (Nat.ne_of_gt hT), zero_smul]
    · exact ⟨(Real.log |c| : ℝ), lleAt_iff_lleERealAt.mp (lleAt_const_smul_one hD hc)⟩
  rw [isUnpredictableLLE_iff_not_isPredictableLLE_of_exists hex,
    isPredictableLLE_const_smul_one_iff hD c, not_lt]

/-- Prefix products of a constant diagonal matrix `Matrix.diagonal d` equal
`Matrix.diagonal (fun i ↦ d i ^ T)`. -/
theorem prefixMatProd_const_diagonal {D : ℕ} (d : Fin D → ℝ) (T : ℕ) :
    prefixMatProd (fun _ ↦ Matrix.diagonal d) T = Matrix.diagonal (fun i ↦ d i ^ T) := by
  induction T with
  | zero => simp only [prefixMatProd_zero, pow_zero]; exact Matrix.diagonal_one.symm
  | succ T ih =>
    rw [prefixMatProd_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1 with i
    exact (pow_succ' (d i) T).symm

private theorem norm_diagonal_pow {D : ℕ} (hD : 0 < D) (d : Fin D → ℝ) (T : ℕ) :
    ‖Matrix.diagonal (fun i ↦ d i ^ T)‖ = ‖d‖ ^ T := by
  rw [Matrix.l2_opNorm_diagonal]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |d i|)
    ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hnorm_d : ‖d‖ = |d i₀| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (d i₀))).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i))
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i₀)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg d) T)).mpr fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i) T
  · rw [hnorm_d, ← abs_pow]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ d i ^ T) i₀

/-- For any nonzero vector `d : Fin D → ℝ`, the constant diagonal-matrix sequence
`fun _ ↦ Matrix.diagonal d` has Largest Lyapunov Exponent `Real.log ‖d‖`. -/
theorem lleAt_const_diagonal {D : ℕ} {d : Fin D → ℝ} (hd : d ≠ 0) :
    lleAt (fun _ ↦ Matrix.diagonal d) (Real.log ‖d‖) := by
  have hD : 0 < D := by
    by_contra h0
    exact hd (funext fun i ↦ Fin.elim0 (Nat.eq_zero_of_not_pos h0 ▸ i))
  refine ⟨?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    rw [prefixMatProd_const_diagonal, norm_diagonal_pow hD d T]
    exact pow_pos (norm_pos_iff.mpr hd) T
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    have hTpos : (0 : ℝ) < T := by positivity
    rw [prefixMatProd_const_diagonal, norm_diagonal_pow hD d T, Real.log_pow]
    field_simp [hTpos.ne']

/-- For any `d : Fin D → ℝ` (including `d = 0`), `fun _ ↦ Matrix.diagonal d` is predictable if and
only if `‖d‖ < 1`. -/
theorem isPredictableLLE_const_diagonal_iff {D : ℕ} (d : Fin D → ℝ) :
    IsPredictableLLE (fun _ ↦ Matrix.diagonal d) ↔ ‖d‖ < 1 := by
  by_cases hd : d = 0
  · subst hd
    have hz : ∀ᶠ T : ℕ in Filter.atTop,
        prefixMatProd (fun _ ↦ Matrix.diagonal (0 : Fin D → ℝ)) T = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      rw [prefixMatProd_const_diagonal]
      ext i j
      by_cases hij : i = j <;> simp [hij, zero_pow (Nat.ne_of_gt hT)]
    simpa using isPredictableLLE_of_eventually_zero hz
  · rw [isPredictableLLE_iff_of_lleAt (lleAt_const_diagonal hd)]
    exact Real.log_neg_iff (norm_pos_iff.mpr hd)

/-- Concrete non-vacuity witness of a predictable 2D system (`c = 1 / 2`). -/
theorem isPredictableLLE_half_smul_one :
    IsPredictableLLE (fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isPredictableLLE_const_smul_one_iff (by norm_num) (1 / 2 : ℝ)]; norm_num

/-- Concrete non-vacuity witness of an unpredictable 2D system (`c = 2`). -/
theorem isUnpredictableLLE_two_smul_one :
    IsUnpredictableLLE (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isUnpredictableLLE_const_smul_one_iff (by norm_num) (2 : ℝ)]; norm_num

end MatrixLLE

/-! ### Section 2: Contractive Parameterization of Nonlinear SSMs (Appendix I) -/

section ContractiveParam

/-- The scalar $\tanh$-reparameterized map $x \mapsto \tanh(\tanh(b) x + u)$ is everywhere
differentiable with derivative $\tanh(b) \cdot \cosh(\tanh(b) x + u)^{-2}$. -/
theorem hasDerivAt_tanh_reparam (b u x : ℝ) :
    HasDerivAt (fun t ↦ Real.tanh (Real.tanh b * t + u))
      (Real.tanh b * (Real.cosh (Real.tanh b * x + u))⁻¹ ^ 2) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ Real.tanh b * t + u) (Real.tanh b) x := by
    have h := ((hasDerivAt_id x).const_mul (Real.tanh b)).add_const u
    rwa [mul_one] at h
  refine ((Real.hasDerivAt_tanh (Real.tanh b * x + u)).comp x hinner).congr_deriv ?_
  rw [one_div, inv_pow, mul_comm]

/-- Exact derivative formula for $x \mapsto \tanh(\tanh(b) x + u)$ in $\mathrm{sech}^2$ form. -/
theorem deriv_tanh_reparam (b u x : ℝ) :
    deriv (fun t ↦ Real.tanh (Real.tanh b * t + u)) x =
      Real.tanh b * (Real.cosh (Real.tanh b * x + u))⁻¹ ^ 2 :=
  (hasDerivAt_tanh_reparam b u x).deriv

/-- Alternative form of the derivative of $x \mapsto \tanh(\tanh(b) x + u)$ using
$\mathrm{sech}^2(z) = 1 - \tanh^2(z)$. -/
theorem deriv_tanh_reparam_eq_one_sub_sq (b u x : ℝ) :
    deriv (fun t ↦ Real.tanh (Real.tanh b * t + u)) x =
      Real.tanh b * (1 - Real.tanh (Real.tanh b * x + u) ^ 2) := by
  rw [deriv_tanh_reparam, Real.one_sub_tanh_sq, one_div, inv_pow]

private theorem abs_inv_cosh_sq_le_one (z : ℝ) : |(Real.cosh z)⁻¹ ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos z).le)
    (inv_le_one_of_one_le₀ (Real.one_le_cosh z)) 2

/-- The magnitude of the derivative of $x \mapsto \tanh(\tanh(b) x + u)$ is bounded above by
$|\tanh(b)|$. -/
theorem abs_deriv_tanh_reparam_le (b u x : ℝ) :
    |deriv (fun t ↦ Real.tanh (Real.tanh b * t + u)) x| ≤ |Real.tanh b| := by
  rw [deriv_tanh_reparam, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_inv_cosh_sq_le_one _)

/-- The magnitude of the derivative of $x \mapsto \tanh(\tanh(b) x + u)$ is strictly less than
`1` for all unconstrained real parameters `b, u` and states `x`. -/
theorem abs_deriv_tanh_reparam_lt_one (b u x : ℝ) :
    |deriv (fun t ↦ Real.tanh (Real.tanh b * t + u)) x| < 1 :=
  (abs_deriv_tanh_reparam_le b u x).trans_lt
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩)

/-- The scalar $\tanh$-reparameterized map is globally $|\tanh(b)|$-Lipschitz. -/
theorem abs_tanh_reparam_sub_le (b u x y : ℝ) :
    |Real.tanh (Real.tanh b * x + u) - Real.tanh (Real.tanh b * y + u)| ≤
      |Real.tanh b| * |x - y| := by
  have hdiff : ∀ t ∈ Set.univ, DifferentiableAt ℝ (fun s ↦ Real.tanh (Real.tanh b * s + u)) t :=
    fun t _ ↦ (hasDerivAt_tanh_reparam b u t).differentiableAt
  have hbound : ∀ t ∈ Set.univ,
      ‖deriv (fun s ↦ Real.tanh (Real.tanh b * s + u)) t‖ ≤ |Real.tanh b| := fun t _ ↦ by
    simpa only [Real.norm_eq_abs] using abs_deriv_tanh_reparam_le b u t
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (Set.mem_univ y) (Set.mem_univ x)

/-- Distinct inputs strictly contract under $x \mapsto \tanh(\tanh(b) x + u)$. -/
theorem abs_tanh_reparam_sub_lt (b u : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    |Real.tanh (Real.tanh b * x + u) - Real.tanh (Real.tanh b * y + u)| < |x - y| :=
  (abs_tanh_reparam_sub_le b u x y).trans_lt
    (mul_lt_of_lt_one_left (abs_sub_pos.mpr hxy)
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩))

/-- Multiplying a matrix `W` on the right by a diagonal matrix with entries in `[-1, 1]` does not
increase its Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_mul_diagonal_le {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) {v : Fin D → ℝ}
    (hv : ∀ i, |v i| ≤ 1) : ‖W * Matrix.diagonal v‖ ≤ ‖W‖ := by
  have hv_norm : ‖Matrix.diagonal v‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using hv i
  exact (Matrix.l2_opNorm_mul W (Matrix.diagonal v)).trans
    (mul_le_of_le_one_right (norm_nonneg W) hv_norm)

/-- Multiplying a matrix `W` on the left by a diagonal matrix with entries in `[-1, 1]` does not
increase its Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_diagonal_mul_le {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) {v : Fin D → ℝ}
    (hv : ∀ i, |v i| ≤ 1) : ‖Matrix.diagonal v * W‖ ≤ ‖W‖ := by
  have hv_norm : ‖Matrix.diagonal v‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using hv i
  exact (Matrix.l2_opNorm_mul (Matrix.diagonal v) W).trans
    (mul_le_of_le_one_left (norm_nonneg W) hv_norm)

/-- Elementwise hyperbolic tangent on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def tanhVec {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i ↦ Real.tanh (s i))

theorem tanhVec_def {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) :
    tanhVec s = WithLp.toLp 2 (fun i ↦ Real.tanh (s i)) := rfl

@[simp, grind =] theorem tanhVec_apply {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    tanhVec s i = Real.tanh (s i) := rfl

/-- `tanhVec` is everywhere Fréchet differentiable with diagonal Jacobian
`diag (i ↦ (cosh (s i))⁻¹ ^ 2)`. -/
theorem hasFDerivAt_tanhVec {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt tanhVec
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2))) s := by
  let e : EuclideanSpace ℝ (Fin D) ≃L[ℝ] (Fin D → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)
  let eCLM : EuclideanSpace ℝ (Fin D) →L[ℝ] (Fin D → ℝ) := e.toContinuousLinearMap
  have hcoord : ∀ i : Fin D, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ Real.tanh (x i))
      ((Real.cosh (s i))⁻¹ ^ 2 •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM)) s := by
    intro i
    have htanh := (Real.hasDerivAt_tanh (s i)).comp_hasFDerivAt s
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM).hasFDerivAt
    rw [one_div, ← inv_pow] at htanh
    exact htanh
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp s (hasFDerivAt_pi.mpr hcoord)
  have hderiv_eq :
      e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦
            (Real.cosh (s i))⁻¹ ^ 2 •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2)) := by
    ext x i
    simp [e, eCLM, Matrix.mulVec_diagonal]
  rw [hderiv_eq] at hcomp
  exact hcomp

@[simp] theorem fderiv_tanhVec {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ tanhVec s =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2)) :=
  (hasFDerivAt_tanhVec s).fderiv

/-- One-step nonlinear RNN map `s ↦ W *ᵥ tanh(s) + u` on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def rnnStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) W (tanhVec s) + u

theorem rnnStep_def {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) (u s : EuclideanSpace ℝ (Fin D)) :
    rnnStep W u s = Matrix.toEuclideanCLM (𝕜 := ℝ) W (tanhVec s) + u := rfl

@[simp, grind =] theorem rnnStep_apply {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    rnnStep W u s = Matrix.toEuclideanCLM (𝕜 := ℝ) W (tanhVec s) + u := rfl

/-- `rnnStep W u` is everywhere Fréchet differentiable with Jacobian
`W * Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2)`. -/
theorem hasFDerivAt_rnnStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (rnnStep W u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (W * Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2))) s := by
  have hlin := (Matrix.toEuclideanCLM (𝕜 := ℝ) W).hasFDerivAt.comp s (hasFDerivAt_tanhVec s)
  rw [← ContinuousLinearMap.mul_def, ← map_mul] at hlin
  exact hlin.add_const u

@[simp] theorem fderiv_rnnStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (rnnStep W u) s =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (W * Matrix.diagonal (fun i ↦ (Real.cosh (s i))⁻¹ ^ 2)) :=
  (hasFDerivAt_rnnStep W u s).fderiv

/-- The operator norm of the Jacobian of `rnnStep W u` at any state `s` is bounded by `‖W‖`. -/
theorem norm_fderiv_rnnStep_le {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) : ‖fderiv ℝ (rnnStep W u) s‖ ≤ ‖W‖ := by
  rw [fderiv_rnnStep, Matrix.l2_opNorm_toEuclideanCLM]
  exact l2_opNorm_mul_diagonal_le W (fun i ↦ abs_inv_cosh_sq_le_one (s i))

/-- The RNN step `s ↦ W *ᵥ tanh(s) + u` is globally `‖W‖`-Lipschitz. -/
theorem lipschitz_rnnStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s₁ s₂ : EuclideanSpace ℝ (Fin D)) :
    ‖rnnStep W u s₁ - rnnStep W u s₂‖ ≤ ‖W‖ * ‖s₁ - s₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun s _ ↦ (hasFDerivAt_rnnStep W u s).differentiableAt)
    (fun s _ ↦ norm_fderiv_rnnStep_le W u s) (Set.mem_univ s₂) (Set.mem_univ s₁)

/-- When `‖W‖ < 1`, `rnnStep W u` is a strict global contraction on `EuclideanSpace ℝ (Fin D)`. -/
theorem strict_contraction_rnnStep {D : ℕ} {W : Matrix (Fin D) (Fin D) ℝ} (hW : ‖W‖ < 1)
    (u : EuclideanSpace ℝ (Fin D)) {s₁ s₂ : EuclideanSpace ℝ (Fin D)} (hne : s₁ ≠ s₂) :
    ‖rnnStep W u s₁ - rnnStep W u s₂‖ < ‖s₁ - s₂‖ :=
  (lipschitz_rnnStep W u s₁ s₂).trans_lt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hne) hW)

/-- Alternative RNN convention `s ↦ tanh(W *ᵥ s + u)` on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def rnnActStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u)

theorem rnnActStep_def {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) (u s : EuclideanSpace ℝ (Fin D)) :
    rnnActStep W u s = tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) := rfl

@[simp, grind =] theorem rnnActStep_apply {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    rnnActStep W u s = tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) := rfl

/-- `rnnActStep W u` is everywhere Fréchet differentiable with Jacobian
`Matrix.diagonal (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i))⁻¹ ^ 2) * W`.
-/
theorem hasFDerivAt_rnnActStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (rnnActStep W u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal
          (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i))⁻¹ ^ 2) * W)) s := by
  have haff := ((Matrix.toEuclideanCLM (𝕜 := ℝ) W).hasFDerivAt (x := s)).add_const u
  have hcomp := (hasFDerivAt_tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u)).comp s haff
  rw [← ContinuousLinearMap.mul_def, ← map_mul] at hcomp
  exact hcomp

@[simp] theorem fderiv_rnnActStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (rnnActStep W u) s =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal
          (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i))⁻¹ ^ 2) * W) :=
  (hasFDerivAt_rnnActStep W u s).fderiv

/-- The operator norm of the Jacobian of `rnnActStep W u` at any state `s` is bounded by `‖W‖`. -/
theorem norm_fderiv_rnnActStep_le {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) : ‖fderiv ℝ (rnnActStep W u) s‖ ≤ ‖W‖ := by
  rw [fderiv_rnnActStep, Matrix.l2_opNorm_toEuclideanCLM]
  exact l2_opNorm_diagonal_mul_le W
    (fun i ↦ abs_inv_cosh_sq_le_one ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i))

/-- The RNN step `s ↦ tanh(W *ᵥ s + u)` is globally `‖W‖`-Lipschitz. -/
theorem lipschitz_rnnActStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s₁ s₂ : EuclideanSpace ℝ (Fin D)) :
    ‖rnnActStep W u s₁ - rnnActStep W u s₂‖ ≤ ‖W‖ * ‖s₁ - s₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun s _ ↦ (hasFDerivAt_rnnActStep W u s).differentiableAt)
    (fun s _ ↦ norm_fderiv_rnnActStep_le W u s) (Set.mem_univ s₂) (Set.mem_univ s₁)

/-- For any weight matrix `W` with `‖W‖ < 1`, any trajectory's `rnnStep` Jacobian sequence
admitting an extended LLE `lam : EReal` is predictable (without invertibility assumptions on `W`).
-/
theorem isPredictableLLE_of_rnnStep_contraction {D : ℕ}
    {W : Matrix (Fin D) (Fin D) ℝ} (hW_norm : ‖W‖ < 1)
    (s : ℕ → EuclideanSpace ℝ (Fin D)) {lam : EReal}
    (hlam : lleERealAt (fun t ↦ W * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2)) lam) :
    IsPredictableLLE (fun t ↦ W * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2)) :=
  isPredictableLLE_of_norm_lt_one (norm_nonneg W) hW_norm
    (fun t ↦ l2_opNorm_mul_diagonal_le W (fun i ↦ abs_inv_cosh_sq_le_one (s t i))) hlam

/-- For the scalar reparameterized map `s ↦ tanh (tanh b * s + u t)` with any finite `b : ℝ`
(including `b = 0`), the Jacobian sequence
`J t := (deriv (fun s ↦ Real.tanh (Real.tanh b * s + u t)) (x t)) • 1` is predictable whenever it
admits an extended LLE `lam` (and unconditionally predictable at `b = 0`). -/
theorem isPredictableLLE_of_tanh_reparam (b : ℝ) (u x : ℕ → ℝ) :
    let J : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦
      (deriv (fun s ↦ Real.tanh (Real.tanh b * s + u t)) (x t)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (b = 0 → IsPredictableLLE J) ∧ (∀ lam : EReal, lleERealAt J lam → IsPredictableLLE J) := by
  intro J
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
      (by simpa only [Real.norm_eq_abs, abs_one] using
        norm_le_pi_norm (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
  have hJ_bd : ∀ t : ℕ, ‖J t‖ ≤ |Real.tanh b| := fun t ↦ by
    dsimp [J]
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_smul, norm_smul, Real.norm_eq_abs,
      Matrix.l2_opNorm_toEuclideanCLM, hnorm1, mul_one]
    exact abs_deriv_tanh_reparam_le b (u t) (x t)
  have htanh_lt : |Real.tanh b| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩
  refine ⟨fun hb0 ↦ ?_, fun lam hlam ↦ ?_⟩
  · subst hb0
    refine isPredictableLLE_of_eventually_zero ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    refine norm_le_zero_iff.mp ((norm_prefixMatProd_le_pow (abs_nonneg _) hJ_bd T).trans ?_)
    simp [Real.tanh_zero, zero_pow (Nat.ne_of_gt hT)]
  · exact isPredictableLLE_of_norm_lt_one (abs_nonneg _) htanh_lt hJ_bd hlam

/-- Strict upper-triangular nilpotent `2 × 2` weight matrix `[[0, 1 / 2], [0, 0]]`. -/
noncomputable def nilpotentHalfMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i.val = 0 ∧ j.val = 1 then (1 / 2 : ℝ) else 0

/-- `‖nilpotentHalfMatrix‖ ≤ 1 / 2 < 1`, and for every state trajectory `s`, the `rnnStep`
Jacobian sequence generated by `nilpotentHalfMatrix` has extended LLE `⊥` and is predictable. -/
theorem isPredictableLLE_nilpotent_rnnStep (s : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ‖nilpotentHalfMatrix‖ ≤ 1 / 2 ∧ ‖nilpotentHalfMatrix‖ < 1 ∧
      lleERealAt
        (fun t ↦ nilpotentHalfMatrix * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2)) ⊥ ∧
      IsPredictableLLE
        (fun t ↦ nilpotentHalfMatrix * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2)) := by
  have hnorm : ‖nilpotentHalfMatrix‖ ≤ 1 / 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) nilpotentHalfMatrix x) 0 = (1 / 2 : ℝ) * x 1 := by
      simp [nilpotentHalfMatrix, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) nilpotentHalfMatrix x) 1 = 0 := by
      simp [nilpotentHalfMatrix, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0)]
  have hnorm_lt : ‖nilpotentHalfMatrix‖ < 1 := lt_of_le_of_lt hnorm (by norm_num)
  let J : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    nilpotentHalfMatrix * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2)
  have hpair : ∀ a b : ℕ, J a * J b = 0 := fun a b ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, nilpotentHalfMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : ∀ᶠ T : ℕ in Filter.atTop, prefixMatProd J T = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
    rw [prefixMatProd_succ, prefixMatProd_succ, ← Matrix.mul_assoc, hpair (k + 1) k,
      Matrix.zero_mul]
  have hbot : lleERealAt J ⊥ := lleERealAt_bot_of_eventually_zero hzero
  exact ⟨hnorm, hnorm_lt, hbot, isPredictableLLE_of_rnnStep_contraction hnorm_lt s hbot⟩

end ContractiveParam

/-! ### Section 3: Renormalized Tangent Iteration (Appendix K.6) -/

section TangentIteration

/-- One step of renormalized tangent vector propagation: `u ↦ (‖A u‖)⁻¹ • A u`. -/
noncomputable def tangentStep {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (‖A.toEuclideanLin u‖)⁻¹ • A.toEuclideanLin u

theorem tangentStep_def {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (u : EuclideanSpace ℝ (Fin D)) :
    tangentStep A u = (‖A.toEuclideanLin u‖)⁻¹ • A.toEuclideanLin u := rfl

@[simp, grind =] theorem tangentStep_apply {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D)) :
    tangentStep A u = (‖A.toEuclideanLin u‖)⁻¹ • A.toEuclideanLin u := rfl

/-- Multiplying `tangentStep A u` by the stretch norm `‖A u‖` recovers `A u` unconditionally. -/
theorem norm_smul_tangentStep {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D)) :
    ‖A.toEuclideanLin u‖ • tangentStep A u = A.toEuclideanLin u := by
  by_cases h : ‖A.toEuclideanLin u‖ = 0
  · rw [h, zero_smul, norm_eq_zero.mp h]
  · rw [tangentStep_apply, smul_inv_smul₀ h]

/-- If `‖A u‖ > 0`, then `tangentStep A u` has unit Euclidean norm. -/
theorem norm_tangentStep {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    {u : EuclideanSpace ℝ (Fin D)} (hpos : 0 < ‖A.toEuclideanLin u‖) :
    ‖tangentStep A u‖ = 1 := by
  rw [tangentStep_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Renormalized tangent vector sequence generated by iterating `tangentStep` along `J` starting
from `u₀`. -/
noncomputable def tangentVec {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => u₀
  | t + 1 => tangentStep (J t) (tangentVec J u₀ t)

theorem tangentVec_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) :
    tangentVec J u₀ 0 = u₀ ∧
      ∀ t, tangentVec J u₀ (t + 1) =
        (‖(J t).toEuclideanLin (tangentVec J u₀ t)‖)⁻¹ •
          (J t).toEuclideanLin (tangentVec J u₀ t) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem tangentVec_zero {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) : tangentVec J u₀ 0 = u₀ := rfl

@[simp, grind =] theorem tangentVec_succ {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    tangentVec J u₀ (t + 1) =
      (‖(J t).toEuclideanLin (tangentVec J u₀ t)‖)⁻¹ •
        (J t).toEuclideanLin (tangentVec J u₀ t) := rfl

/-- Local stretch factor `‖J t (tangentVec J u₀ t)‖` at step `t` of the tangent iteration. -/
noncomputable def tangentStretch {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) : ℝ :=
  ‖(J t).toEuclideanLin (tangentVec J u₀ t)‖

theorem tangentStretch_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    tangentStretch J u₀ t = ‖(J t).toEuclideanLin (tangentVec J u₀ t)‖ := rfl

@[simp, grind =] theorem tangentStretch_apply {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    tangentStretch J u₀ t = ‖(J t).toEuclideanLin (tangentVec J u₀ t)‖ := rfl

/-- Every stretch factor is nonnegative. -/
theorem tangentStretch_nonneg {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) : 0 ≤ tangentStretch J u₀ t := norm_nonneg _

/-- When `‖u₀‖ = 1` and all stretch factors before `t` are strictly positive, the renormalized
tangent vector `tangentVec J u₀ t` has unit Euclidean norm. -/
theorem norm_tangentVec {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1) {t : ℕ}
    (hpos : ∀ k < t, 0 < tangentStretch J u₀ k) :
    ‖tangentVec J u₀ t‖ = 1 := by
  cases t with
  | zero => rw [tangentVec_zero, hu₀]
  | succ t =>
    have hstep_pos : 0 < ‖(J t).toEuclideanLin (tangentVec J u₀ t)‖ := by
      simpa only [tangentStretch_apply] using hpos t (Nat.lt_succ_self t)
    simpa only [tangentVec_succ, tangentStep_apply] using norm_tangentStep hstep_pos

/-- If all Jacobians `J k` for `k < T` are invertible and `u₀ ≠ 0`, then all stretch factors
for `k < T` are strictly positive. -/
theorem tangentStretch_pos_of_det_ne_zero {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : u₀ ≠ 0) {T : ℕ} (hdet : ∀ k < T, (J k).det ≠ 0) :
    ∀ k < T, 0 < tangentStretch J u₀ k := by
  have hlin_inj {k : ℕ} (hk : k < T) : Function.Injective (J k).toEuclideanLin := by
    intro x y hxy
    apply (Matrix.toEuclideanCLE (J k) (hdet k hk)).injective
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]
    exact hxy
  have hJk_ne {k : ℕ} (hk : k < T) (hv : tangentVec J u₀ k ≠ 0) :
      (J k).toEuclideanLin (tangentVec J u₀ k) ≠ 0 :=
    fun hz ↦ hv (hlin_inj hk (hz.trans (LinearMap.map_zero _).symm))
  have hvec : ∀ k ≤ T, tangentVec J u₀ k ≠ 0 := by
    intro k hk
    induction k with
    | zero => exact hu₀
    | succ k ih =>
      have hkT : k < T := hk
      have hne := hJk_ne hkT (ih (Nat.le_of_lt hkT))
      rw [tangentVec_succ]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) hne
  exact fun k hk ↦ norm_pos_iff.mpr (hJk_ne hk (hvec k (Nat.le_of_lt hk)))

/-- Exact factorization of the propagated tangent vector `(prefixMatProd J T).toEuclideanLin u₀`
into the product of stretch factors times the renormalized direction `tangentVec J u₀ T`. -/
theorem prefixMatProd_mulVec_eq_prod_smul_tangentVec {D : ℕ}
    (J : ℕ → Matrix (Fin D) (Fin D) ℝ) (u₀ : EuclideanSpace ℝ (Fin D)) (T : ℕ) :
    (prefixMatProd J T).toEuclideanLin u₀ =
      (∏ t ∈ Finset.range T, tangentStretch J u₀ t) • tangentVec J u₀ T := by
  induction T with
  | zero =>
    rw [prefixMatProd_zero, Matrix.toLpLin_one, LinearMap.id_apply, Finset.range_zero,
      Finset.prod_empty, one_smul, tangentVec_zero]
  | succ T ih =>
    rw [prefixMatProd_succ, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih, LinearMap.map_smul]
    have hstep : (J T).toEuclideanLin (tangentVec J u₀ T) =
        tangentStretch J u₀ T • tangentVec J u₀ (T + 1) := by
      simpa only [tangentStretch_apply, tangentVec_succ, tangentStep_apply] using
        (norm_smul_tangentStep (J T) (tangentVec J u₀ T)).symm
    rw [hstep, smul_smul, Finset.prod_range_succ]

/-- When `‖u₀‖ = 1` and all stretch factors before `T` are strictly positive, the norm of the
propagated tangent vector equals the product of the stretch factors. -/
theorem norm_prefixMatProd_mulVec_eq_prod {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1) {T : ℕ}
    (hpos : ∀ t < T, 0 < tangentStretch J u₀ t) :
    ‖(prefixMatProd J T).toEuclideanLin u₀‖ = ∏ t ∈ Finset.range T, tangentStretch J u₀ t := by
  rw [prefixMatProd_mulVec_eq_prod_smul_tangentVec, norm_smul, norm_tangentVec J hu₀ hpos, mul_one,
    Real.norm_eq_abs, abs_of_nonneg]
  exact Finset.prod_nonneg fun t _ ↦ tangentStretch_nonneg J u₀ t

/-- Under unit initial tangent vector and positive stretch factors, the logarithm of the
propagated tangent norm equals the sum of logarithmic stretches accumulated in the renormalized
LLE algorithm. -/
theorem log_norm_prefixMatProd_mulVec_eq_sum_log {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1) {T : ℕ}
    (hpos : ∀ t < T, 0 < tangentStretch J u₀ t) :
    Real.log ‖(prefixMatProd J T).toEuclideanLin u₀‖ =
      ∑ t ∈ Finset.range T, Real.log (tangentStretch J u₀ t) := by
  rw [norm_prefixMatProd_mulVec_eq_prod J hu₀ hpos]
  exact Real.log_prod fun t ht ↦ (hpos t (Finset.mem_range.mp ht)).ne'

/-- Finite-time LLE estimator along initial tangent vector `u₀` over `T` steps. -/
noncomputable def lleEstimate {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Real.log (tangentStretch J u₀ t)

theorem lleEstimate_def {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (T : ℕ) :
    lleEstimate J u₀ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Real.log (tangentStretch J u₀ t) := rfl

@[simp, grind =] theorem lleEstimate_apply {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin D)) (T : ℕ) :
    lleEstimate J u₀ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Real.log (tangentStretch J u₀ t) := rfl

/-- Exact equality between the renormalized tangent estimator `lleEstimate J u₀ T` and the direct
normalized log-norm `(1 / T) * log ‖(prefixMatProd J T).toEuclideanLin u₀‖`. -/
theorem lleEstimate_eq_div_log_norm {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1) {T : ℕ}
    (hpos : ∀ t < T, 0 < tangentStretch J u₀ t) :
    lleEstimate J u₀ T = (1 / (T : ℝ)) * Real.log ‖(prefixMatProd J T).toEuclideanLin u₀‖ := by
  rw [lleEstimate_apply, log_norm_prefixMatProd_mulVec_eq_sum_log J hu₀ hpos]

/-- For `T > 0` and unit `u₀` with positive stretch factors, the directional LLE estimator along
`u₀` never exceeds the finite-time operator-norm LLE `(1 / T) * log ‖prefixMatProd J T‖`. -/
theorem lleEstimate_le_lleFinite {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1) {T : ℕ} (hT : 0 < T)
    (hpos : ∀ t < T, 0 < tangentStretch J u₀ t) :
    lleEstimate J u₀ T ≤ (1 / (T : ℝ)) * Real.log ‖prefixMatProd J T‖ := by
  rw [lleEstimate_eq_div_log_norm J hu₀ hpos]
  have hvec_pos : 0 < ‖(prefixMatProd J T).toEuclideanLin u₀‖ := by
    rw [norm_prefixMatProd_mulVec_eq_prod J hu₀ hpos]
    exact Finset.prod_pos fun t ht ↦ hpos t (Finset.mem_range.mp ht)
  have hle_op : ‖(prefixMatProd J T).toEuclideanLin u₀‖ ≤ ‖prefixMatProd J T‖ := by
    simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, hu₀, mul_one] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (prefixMatProd J T)).le_opNorm u₀
  have hTpos : (0 : ℝ) < T := by positivity
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hvec_pos hle_op) (one_div_nonneg.mpr hTpos.le)

end TangentIteration

/-! ### Section 4: Forward Euler Discretization and Continuous-Time Scaling (Appendix L) -/

section EulerScaling

/-- Forward Euler discretization map `x ↦ x + Δt • F t x` with step size `Δt` at time/index `t`. -/
def eulerStep {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : ι → E → E) (Δt : ℝ) (t : ι) (x : E) : E := x + Δt • F t x

theorem eulerStep_def {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : ι → E → E) (Δt : ℝ) (t : ι) (x : E) : eulerStep F Δt t x = x + Δt • F t x := rfl

@[simp, grind =] theorem eulerStep_apply {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : ι → E → E) (Δt : ℝ) (t : ι) (x : E) : eulerStep F Δt t x = x + Δt • F t x := rfl

/-- Zero-timestep Euler step leaves the state unchanged. -/
theorem eulerStep_zero {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : ι → E → E) (t : ι) (x : E) : eulerStep F 0 t x = x := by simp [eulerStep_apply]

section EulerDeriv

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of the forward Euler step `eulerStep F Δt t` given `HasFDerivAt (F t) F' x`.
-/
theorem hasFDerivAt_eulerStep {F : ι → E → E} {Δt : ℝ} {t : ι} {x : E} {F' : E →L[ℝ] E}
    (hF : HasFDerivAt (F t) F' x) :
    HasFDerivAt (eulerStep F Δt t) (ContinuousLinearMap.id ℝ E + Δt • F') x :=
  (hasFDerivAt_id x).add (hF.const_smul Δt)

/-- Explicit `fderiv` of the forward Euler step `eulerStep F Δt t` when `F t` is differentiable at
`x`. -/
theorem fderiv_eulerStep {F : ι → E → E} {Δt : ℝ} {t : ι} {x : E}
    (hF : DifferentiableAt ℝ (F t) x) :
    fderiv ℝ (eulerStep F Δt t) x = ContinuousLinearMap.id ℝ E + Δt • fderiv ℝ (F t) x :=
  (hasFDerivAt_eulerStep hF.hasFDerivAt).fderiv

/-- Matrix representation of the forward Euler Jacobian `I + Δt • A` on
`EuclideanSpace ℝ (Fin D)`. -/
theorem fderiv_eulerStep_matrix {D : ℕ}
    {F : ι → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Δt : ℝ} {t : ι} {x : EuclideanSpace ℝ (Fin D)} {A : Matrix (Fin D) (Fin D) ℝ}
    (hF : HasFDerivAt (F t) (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x) :
    fderiv ℝ (eulerStep F Δt t) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + Δt • A) := by
  rw [(hasFDerivAt_eulerStep hF).fderiv, map_add, map_one, map_smul]; rfl

/-- General operator-norm time-rescaling law for Euler-discretized finite LLE: dividing the
discrete-time LLE estimator by `Δt > 0` rescales the limit `lam_d` to `lam_d / Δt`. -/
theorem lle_euler_scaling_wrt (A : ℕ → E →L[ℝ] E) {lam_d Δt : ℝ}
    (hlam : lleAtWrt A lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * Δt)) * Real.log ‖prefixOpProd A N‖)
      Filter.atTop (nhds (lam_d / Δt)) := by
  refine (hlam.2.div_const Δt).congr fun N ↦ ?_
  have hne : Δt ≠ 0 := hΔt.ne'
  field_simp [hne]

/-- Extended real operator-norm time-rescaling law for Euler-discretized LLE (covering `⊥` and
`⊤`): under `0 < Δt`, both the continuous-time physical-window estimator
`(1 / (N * Δt)) * log ‖prefixOpProd A N‖` (taking `⊥` when `prefixOpProd A N = 0`) and
`finiteTimeLLEERealWrt A N / (Δt : EReal)` tend to `lam_d / (Δt : EReal)`. -/
theorem lle_euler_scaling_ereal_wrt (A : ℕ → E →L[ℝ] E) {lam_d : EReal} {Δt : ℝ}
    (hlam : lleERealAtWrt A lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto
        (fun N : ℕ ↦
          if 0 < ‖prefixOpProd A N‖ then
            (((1 / ((N : ℝ) * Δt)) * Real.log ‖prefixOpProd A N‖ : ℝ) : EReal)
          else ⊥)
        Filter.atTop (nhds (lam_d / (Δt : EReal))) ∧
      Filter.Tendsto (fun N : ℕ ↦ finiteTimeLLEERealWrt A N / (Δt : EReal))
        Filter.atTop (nhds (lam_d / (Δt : EReal))) := by
  have hinv_pos : 0 < Δt⁻¹ := inv_pos.mpr hΔt
  have htend : Filter.Tendsto (fun N : ℕ ↦ finiteTimeLLEERealWrt A N / (Δt : EReal))
      Filter.atTop (nhds (lam_d / (Δt : EReal))) := by
    change Filter.Tendsto (fun N : ℕ ↦ finiteTimeLLEERealWrt A N * (Δt : EReal)⁻¹)
      Filter.atTop (nhds (lam_d * (Δt : EReal)⁻¹))
    rw [← EReal.coe_inv Δt]
    exact EReal.Tendsto.mul_const hlam (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  refine ⟨htend.congr fun N ↦ ?_, htend⟩
  by_cases hpos : 0 < ‖prefixOpProd A N‖
  · simp only [hpos, ↓reduceIte]
    change finiteTimeLLEERealWrt A N * (Δt : EReal)⁻¹ = _
    rw [finiteTimeLLEERealWrt_of_pos hpos, ← EReal.coe_inv Δt, ← EReal.coe_mul,
      EReal.coe_eq_coe_iff]
    have hne : Δt ≠ 0 := hΔt.ne'
    field_simp [hne]
  · simp only [hpos, ↓reduceIte]
    change finiteTimeLLEERealWrt A N * (Δt : EReal)⁻¹ = ⊥
    simp only [finiteTimeLLEERealWrt_def, hpos, ↓reduceIte]
    rw [← EReal.coe_inv Δt, EReal.bot_mul_coe_of_pos hinv_pos]

end EulerDeriv

/-- Discrete-vs-continuous LLE scaling for a matrix Jacobian sequence: if the discrete-time LLE
is `lam_d` and `0 < Δt`, then normalizing by the physical window `N * Δt` gives `lam_d / Δt`. -/
theorem lle_euler_scaling {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) {lam_d Δt : ℝ}
    (hlam : lleAt J lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * Δt)) * Real.log ‖prefixMatProd J N‖)
      Filter.atTop (nhds (lam_d / Δt)) := by
  rw [lleAt_iff_lleAtWrt] at hlam
  simpa only [← toEuclideanCLM_prefixMatProd, Matrix.l2_opNorm_toEuclideanCLM] using
    lle_euler_scaling_wrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) hlam hΔt

/-- Extended real discrete-vs-continuous LLE scaling for a matrix Jacobian sequence (`Δt > 0`). -/
theorem lle_euler_scaling_ereal {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) {lam_d : EReal}
    {Δt : ℝ} (hlam : lleERealAt J lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto
        (fun N : ℕ ↦
          if 0 < ‖prefixMatProd J N‖ then
            (((1 / ((N : ℝ) * Δt)) * Real.log ‖prefixMatProd J N‖ : ℝ) : EReal)
          else ⊥)
        Filter.atTop (nhds (lam_d / (Δt : EReal))) ∧
      Filter.Tendsto (fun N : ℕ ↦ finiteTimeLLEEReal J N / (Δt : EReal))
        Filter.atTop (nhds (lam_d / (Δt : EReal))) := by
  rw [lleERealAt_iff_lleERealAtWrt] at hlam
  have hres := lle_euler_scaling_ereal_wrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) hlam hΔt
  have hnorm : ∀ N, ‖prefixOpProd (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) N‖ =
      ‖prefixMatProd J N‖ := fun N ↦ by
    rw [← toEuclideanCLM_prefixMatProd, Matrix.l2_opNorm_toEuclideanCLM]
  refine ⟨hres.1.congr fun N ↦ by simp_rw [hnorm N], ?_⟩
  rw [show finiteTimeLLEEReal J =
      finiteTimeLLEERealWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)) from
    funext (finiteTimeLLEEReal_eq_wrt J)]
  exact hres.2

/-- Forward Euler scaling theorem applied directly to the Fréchet Jacobians of `eulerStep F Δt`.
-/
theorem lle_euler_scaling_of_eulerStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (t : ℕ → ℝ) (x : ℕ → E) {Δt lam_d : ℝ} (hΔt : 0 < Δt)
    (hdiff : ∀ k, DifferentiableAt ℝ (F (t k)) (x k))
    (hlam : lleAtWrt (fun k ↦ ContinuousLinearMap.id ℝ E + Δt • fderiv ℝ (F (t k)) (x k)) lam_d) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / ((N : ℝ) * Δt)) *
          Real.log ‖prefixOpProd (fun k ↦ fderiv ℝ (eulerStep F Δt (t k)) (x k)) N‖)
      Filter.atTop (nhds (lam_d / Δt)) := by
  rw [show (fun k ↦ fderiv ℝ (eulerStep F Δt (t k)) (x k)) =
      (fun k ↦ ContinuousLinearMap.id ℝ E + Δt • fderiv ℝ (F (t k)) (x k)) from
    funext fun k ↦ fderiv_eulerStep (hdiff k)]
  exact lle_euler_scaling_wrt _ hlam hΔt

/-- Time-step rescaling by `0 < Δt` preserves both the continuous-time LLE limit `lam_d / Δt` and
the sign classification of predictability. -/
theorem lle_euler_sign_preservation {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ) {lam_d Δt : ℝ}
    (hlam : lleAt J lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * Δt)) * Real.log ‖prefixMatProd J N‖)
        Filter.atTop (nhds (lam_d / Δt)) ∧
      (lam_d / Δt < 0 ↔ lam_d < 0) ∧ (IsPredictableLLE J ↔ lam_d / Δt < 0) := by
  have hsign : lam_d / Δt < 0 ↔ lam_d < 0 := by
    rw [div_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (not_lt_of_ge hΔt.le h1.2)) And.left,
      fun h ↦ Or.inr ⟨h, hΔt⟩⟩
  exact ⟨lle_euler_scaling J hlam hΔt, hsign, (isPredictableLLE_iff_of_lleAt hlam).trans hsign.symm⟩

/-- Extended real time-step rescaling by `0 < Δt` preserves `lam_d / (Δt : EReal)` and sign
classification of predictability (including `lam_d = ⊥`). -/
theorem lle_euler_sign_preservation_ereal {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {lam_d : EReal} {Δt : ℝ} (hlam : lleERealAt J lam_d) (hΔt : 0 < Δt) :
    Filter.Tendsto (fun N : ℕ ↦ finiteTimeLLEEReal J N / (Δt : EReal))
        Filter.atTop (nhds (lam_d / (Δt : EReal))) ∧
      (lam_d / (Δt : EReal) < 0 ↔ lam_d < 0) ∧
      (IsPredictableLLE J ↔ lam_d / (Δt : EReal) < 0) := by
  have hinv_pos : 0 < Δt⁻¹ := inv_pos.mpr hΔt
  have hsign : lam_d / (Δt : EReal) < 0 ↔ lam_d < 0 := by
    change lam_d * (Δt : EReal)⁻¹ < 0 ↔ lam_d < 0
    rw [← EReal.coe_inv Δt]
    induction lam_d with
    | bot =>
      rw [EReal.bot_mul_coe_of_pos hinv_pos]
    | coe x =>
      rw [← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff,
        mul_neg_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (not_lt_of_ge hinv_pos.le h1.2)) And.left,
        fun h ↦ Or.inr ⟨h, hinv_pos⟩⟩
    | top =>
      rw [EReal.top_mul_coe_of_pos hinv_pos]
  exact ⟨(lle_euler_scaling_ereal J hlam hΔt).2, hsign,
    (isPredictableLLE_iff_of_lleERealAt hlam).trans hsign.symm⟩

/-- Predictability and unpredictability of a matrix Jacobian sequence are invariant under
time-window rescaling by `Δt > 0`. -/
theorem isPredictableLLE_iff_continuousLLE_neg {D : ℕ} (J : ℕ → Matrix (Fin D) (Fin D) ℝ)
    {lam_d lam_c Δt : ℝ} (hlam_d : lleAt J lam_d) (hΔt : 0 < Δt)
    (hlam_c : Filter.Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * Δt)) * Real.log ‖prefixMatProd J N‖)
      Filter.atTop (nhds lam_c)) :
    lam_c = lam_d / Δt ∧ (IsPredictableLLE J ↔ lam_c < 0) ∧ (IsUnpredictableLLE J ↔ 0 ≤ lam_c) := by
  have hpres := lle_euler_sign_preservation J hlam_d hΔt
  have heq : lam_c = lam_d / Δt := tendsto_nhds_unique hlam_c hpres.1
  subst heq
  refine ⟨rfl, hpres.2.2, ?_⟩
  rw [isUnpredictableLLE_iff_of_lleAt hlam_d, ← not_lt, ← hpres.2.1, not_lt]

end EulerScaling

end Papers.arxiv_2508_16817
