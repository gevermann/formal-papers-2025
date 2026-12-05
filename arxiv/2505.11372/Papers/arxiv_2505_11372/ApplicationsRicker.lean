module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_11372.Nonlinear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Applications to Ricker-Type Delay-Difference Models

Section 5.1 of Ziyad AlSharawi and Jose S. Cánovas, *Increasing delay as a strategy to prove
stability* (`arXiv:2505.11372v2`), formalized under standard Lean axioms on top of `PaperLib`
and `Papers.«arxiv-2505.11372».Nonlinear`:

1. Delay-2 Ricker-type model with constant stocking, equilibrium bounds, and uniqueness.
2. Linearization, expanded vectors `V₀, V₁, V₂, V₃`, their `ℓ¹` stability tests, and the
   genuine-carrier counterexample plus repaired formula for `‖V₃‖₁ < 1` (Eq. (5.4); Formalization
   Note 1).
3. Exact cubic local stability criterion and exponential Ricker parameter curves (`LC`, `b_∞`).
4. Nonlinear expansions `F₁, F₂`, fixed-point preservation, coordinate-wise antitonicity via
   `q(x) = x + f(x) / f'(x)`, the genuine-carrier counterexample plus repaired thresholds for
   Remark 5.1 (Formalization Note 2), global attractivity, diagonal derivative comparison with
   `‖V₂‖₁`, and a joint non-vacuity witness on an exponential Ricker model.
-/

public section

open Filter Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2505_11372

/-! ### 1. Ricker-type delay-2 model and unique positive equilibrium -/
section RickerModel

/-- Lag-ordered step operator `F₀(u₀, u₁, u₂) = u₀ f(u₂) + h` for a delay-2 Ricker-type model
with constant stocking `h`. -/
def rickerOp (f : ℝ → ℝ) (h : ℝ) : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0 * f (u 2) + h
theorem rickerOp_def (f : ℝ → ℝ) (h : ℝ) : rickerOp f h = fun u ↦ u 0 * f (u 2) + h := by rfl
@[simp, grind =]
theorem rickerOp_apply (f : ℝ → ℝ) (h : ℝ) (u : Fin 3 → ℝ) :
    rickerOp f h u = u 0 * f (u 2) + h := by rfl

/-- Any nonnegative equilibrium `xbar` of `rickerOp f h` with `h > 0` and `f xbar > 0`
satisfies `h < xbar`, `f xbar = 1 - h / xbar`, and `0 < f xbar < 1`. -/
theorem rickerOp_fixedPt_bounds {f : ℝ → ℝ} {h xbar : ℝ} (hh : 0 < h) (hpos : 0 < f xbar)
    (hx0 : 0 ≤ xbar) (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar) :
    h < xbar ∧ f xbar = 1 - h / xbar ∧ 0 < f xbar ∧ f xbar < 1 := by
  rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply] at hfix
  have hx_pos : 0 < xbar := by nlinarith
  have hfx : f xbar = 1 - h / xbar := by field_simp [hx_pos.ne']; linarith
  exact ⟨by nlinarith, hfx, hpos, by rw [hfx]; linarith [div_pos hh hx_pos]⟩

/-- Uniqueness of nonnegative scalar equilibria of `rickerOp f h` when `h > 0` and `f` is
positive and antitone on `[0, ∞)`. -/
theorem rickerOp_fixedPt_unique {f : ℝ → ℝ} {h x y : ℝ} (hh : 0 < h)
    (hpos : ∀ t ≥ 0, 0 < f t) (hanti : AntitoneOn f (Set.Ici 0))
    (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ))
    (hfx : Dynamics.IsScalarFixedPt (rickerOp f h) x)
    (hfy : Dynamics.IsScalarFixedPt (rickerOp f h) y) : x = y := by
  have hbx := rickerOp_fixedPt_bounds hh (hpos x hx) hx hfx
  have hby := rickerOp_fixedPt_bounds hh (hpos y hy) hy hfy
  rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply] at hfx hfy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have := mul_le_mul_of_nonneg_left (hanti hx hy hxy.le) (by linarith : 0 ≤ y); nlinarith
  · rfl
  · have := mul_le_mul_of_nonneg_left (hanti hy hx hyx.le) (by linarith : 0 ≤ x); nlinarith

/-- Existence and uniqueness of a nonnegative equilibrium for `rickerOp f h` under positive
stocking `h > 0` and a positive, continuous, antitone density function `f` with
`t * f t → 0` as `t → ∞`. -/
theorem existsUnique_fixedPt_rickerOp {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f (Set.Ici 0)) (hpos : ∀ t ≥ 0, 0 < f t)
    (hanti : AntitoneOn f (Set.Ici 0)) (hlim : Tendsto (fun t ↦ t * f t) atTop (𝓝 0)) :
    ∃! xbar : ℝ, xbar ∈ Set.Ici (0 : ℝ) ∧ Dynamics.IsScalarFixedPt (rickerOp f h) xbar := by
  obtain ⟨M, hMf, hMge⟩ :=
    ((hlim.eventually (Iio_mem_nhds (half_pos hh))).and (eventually_ge_atTop (2 * h))).exists
  let φ : ℝ → ℝ := fun t ↦ t * f t + h - t
  have hφ_cont : ContinuousOn φ (Set.Icc 0 M) :=
    (((continuous_id.continuousOn.mul hcont).add continuousOn_const).sub
      continuous_id.continuousOn).mono fun t ht ↦ ht.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ M) (φ 0) := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  obtain ⟨xbar, hxbar_icc, hxbar_eq⟩ :=
    intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ M) hφ_cont h0_mem
  have hxbar_fix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar := by
    rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply]; dsimp [φ] at hxbar_eq; linarith
  exact ⟨xbar, ⟨hxbar_icc.1, hxbar_fix⟩,
    fun y ⟨hy0, hyfix⟩ ↦ rickerOp_fixedPt_unique hh hpos hanti hy0 hxbar_icc.1 hyfix hxbar_fix⟩
end RickerModel

/-! ### 2. Linearization, expanded vectors `V₀, V₁, V₂, V₃`, and Eq. (5.4) -/
section RickerLinearization

/-- Linearized coefficient vector `(a₀, 0, a₂)` of a delay-2 Ricker-type model. -/
def rickerLinCoeffs (a₀ a₂ : ℝ) : Fin 3 → ℝ := ![a₀, 0, a₂]
theorem rickerLinCoeffs_def (a₀ a₂ : ℝ) : rickerLinCoeffs a₀ a₂ = ![a₀, 0, a₂] := by rfl
@[simp, grind =]
theorem rickerLinCoeffs_apply (a₀ a₂ : ℝ) (j : Fin 3) :
    rickerLinCoeffs a₀ a₂ j = ![a₀, 0, a₂] j := by rfl

/-- Differentiability of `rickerOp f h` at `u` follows from differentiability of `f` at `u 2`. -/
theorem differentiableAt_rickerOp {f : ℝ → ℝ} {h : ℝ} {u : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (u 2)) : DifferentiableAt ℝ (rickerOp f h) u :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).differentiableAt).mul
    (hf.comp u (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      (2 : Fin 3)).differentiableAt)).add_const h

/-- Gradient of `rickerOp f h` at a constant profile `(xbar, xbar, xbar)`. -/
theorem delayGrad_rickerOp_const {f : ℝ → ℝ} {h xbar : ℝ} (hf : DifferentiableAt ℝ f xbar) :
    Dynamics.delayGrad (rickerOp f h) (fun _ ↦ xbar) = ![f xbar, 0, xbar * deriv f xbar] := by
  ext j; rw [delayGrad_const_apply_eq_deriv (differentiableAt_rickerOp hf)]; fin_cases j
  · change deriv (fun t ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (0 : Fin 3) t)) xbar = _
    rw [show (fun t : ℝ ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (0 : Fin 3) t)) =
        fun t ↦ t * f xbar + h from funext fun t ↦ by simp [rickerOp_apply],
      (by simpa using ((hasDerivAt_id xbar).mul_const (f xbar)).add_const h :
        HasDerivAt (fun t ↦ t * f xbar + h) (f xbar) xbar).deriv]; rfl
  · change deriv (fun t ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (1 : Fin 3) t)) xbar = _
    rw [show (fun t : ℝ ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (1 : Fin 3) t)) =
        fun _ ↦ xbar * f xbar + h from funext fun t ↦ by simp [rickerOp_apply], deriv_const]; rfl
  · change deriv (fun t ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (2 : Fin 3) t)) xbar = _
    rw [show (fun t : ℝ ↦ rickerOp f h (Function.update (fun _ ↦ xbar) (2 : Fin 3) t)) =
        fun t ↦ xbar * f t + h from funext fun t ↦ by simp [rickerOp_apply],
      (by simpa using (hf.hasDerivAt.const_mul xbar).add_const h :
        HasDerivAt (fun t ↦ xbar * f t + h) (xbar * deriv f xbar) xbar).deriv]; rfl

private lemma delayExpandCoeffs_ricker_step (a₀ a₂ : ℝ) (m : ℕ) :
    Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) (m + 1) =
      ![a₀ * Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) m 0 +
          Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) m 1,
        Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) m 2,
        a₂ * Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) m 0] := by
  ext j; fin_cases j
  · simpa [rickerLinCoeffs_apply] using
      Dynamics.delayExpandCoeffs_succ_castSucc (rickerLinCoeffs a₀ a₂) m 0
  · simpa [rickerLinCoeffs_apply] using
      Dynamics.delayExpandCoeffs_succ_castSucc (rickerLinCoeffs a₀ a₂) m 1
  · simpa [rickerLinCoeffs_apply] using
      Dynamics.delayExpandCoeffs_succ_last (rickerLinCoeffs a₀ a₂) m

/-- Exact one-step expanded linearization vector `V₁ = (a₀², a₂, a₀ a₂)`. -/
theorem ricker_V1_eq (a₀ a₂ : ℝ) :
    Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 1 = ![a₀ ^ 2, a₂, a₀ * a₂] := by
  rw [delayExpandCoeffs_ricker_step, Dynamics.delayExpandCoeffs_zero]
  ext j; fin_cases j <;> simp [rickerLinCoeffs_apply] <;> ring

/-- Exact two-step expanded linearization vector `V₂ = (a₀³ + a₂, a₀ a₂, a₀² a₂)`. -/
theorem ricker_V2_eq (a₀ a₂ : ℝ) :
    Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 2 =
      ![a₀ ^ 3 + a₂, a₀ * a₂, a₀ ^ 2 * a₂] := by
  rw [delayExpandCoeffs_ricker_step, ricker_V1_eq]; ext j; fin_cases j <;> simp <;> ring

/-- Exact three-step expanded linearization vector
`V₃ = (a₀ (a₀³ + 2 a₂), a₀² a₂, a₂ (a₀³ + a₂))`. -/
theorem ricker_V3_eq (a₀ a₂ : ℝ) :
    Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3 =
      ![a₀ * (a₀ ^ 3 + 2 * a₂), a₀ ^ 2 * a₂, a₂ * (a₀ ^ 3 + a₂)] := by
  rw [delayExpandCoeffs_ricker_step, ricker_V2_eq]; ext j; fin_cases j <;> simp; ring

/-- The `m = 0` `ℓ¹` stability criterion `‖V₀‖₁ < 1 ↔ a₀ + |a₂| < 1` for `a₀ > 0`. -/
theorem ricker_l1Norm_V0_lt_one_iff {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (rickerLinCoeffs a₀ a₂) < 1 ↔ a₀ + |a₂| < 1 := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_three]
  simp only [rickerLinCoeffs_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    abs_zero, add_zero, abs_of_pos ha₀]

/-- Equilibrium derivative form of the `m = 0` `ℓ¹` stability condition:
`‖∇ F₀(xbar, xbar, xbar)‖₁ < 1 ↔ |f'(xbar)| < h / xbar²`. -/
theorem ricker_l1Norm_V0_lt_one_iff_deriv {f : ℝ → ℝ} {h xbar : ℝ} (hh : 0 < h)
    (hpos : 0 < f xbar) (hx0 : 0 ≤ xbar) (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hf : DifferentiableAt ℝ f xbar) :
    Dynamics.l1Norm (Dynamics.delayGrad (rickerOp f h) (fun _ ↦ xbar)) < 1 ↔
      |deriv f xbar| < h / xbar ^ 2 := by
  obtain ⟨hx_gt, hfx, hf_pos, _⟩ := rickerOp_fixedPt_bounds hh hpos hx0 hfix
  have hx_pos : 0 < xbar := hh.trans hx_gt
  rw [delayGrad_rickerOp_const hf]
  change Dynamics.l1Norm (rickerLinCoeffs (f xbar) (xbar * deriv f xbar)) < 1 ↔ _
  rw [ricker_l1Norm_V0_lt_one_iff hf_pos, hfx, abs_mul, abs_of_pos hx_pos,
    lt_div_iff₀ (sq_pos_of_pos hx_pos),
    show 1 - h / xbar + xbar * |deriv f xbar| < 1 ↔ xbar * |deriv f xbar| < h / xbar from
      ⟨fun hc ↦ by linarith, fun hc ↦ by linarith⟩, lt_div_iff₀ hx_pos]
  exact ⟨fun hc ↦ by nlinarith, fun hc ↦ by nlinarith⟩

/-- The `m = 1` `ℓ¹` stability criterion `‖V₁‖₁ < 1 ↔ (a₀ + 1)(a₀ - 1 + |a₂|) < 0`. -/
theorem ricker_l1Norm_V1_lt_one_iff {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 1) < 1 ↔
      (a₀ + 1) * (a₀ - 1 + |a₂|) < 0 := by
  rw [ricker_V1_eq, Dynamics.l1Norm_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    abs_of_pos (sq_pos_of_pos ha₀), abs_mul, abs_of_pos ha₀]
  exact ⟨fun hc ↦ by nlinarith, fun hc ↦ by nlinarith⟩

/-- For `a₀ > 0`, the `m = 1` criterion `‖V₁‖₁ < 1` is equivalent to `a₀ + |a₂| < 1`. -/
theorem ricker_l1Norm_V1_lt_one_iff_V0 {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 1) < 1 ↔
      a₀ + |a₂| < 1 := by
  rw [ricker_l1Norm_V1_lt_one_iff ha₀, mul_neg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, by linarith⟩⟩

/-- The `m = 2` `ℓ¹` stability criterion `‖V₂‖₁ < 1 ↔ |a₀³ + a₂| + a₀ (1 + a₀) |a₂| < 1`. -/
theorem ricker_l1Norm_V2_lt_one_iff {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 2) < 1 ↔
      |a₀ ^ 3 + a₂| + a₀ * (1 + a₀) * |a₂| < 1 := by
  rw [ricker_V2_eq, Dynamics.l1Norm_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul,
    abs_of_pos ha₀, abs_of_pos (sq_pos_of_pos ha₀)]
  exact ⟨fun hc ↦ by linarith, fun hc ↦ by linarith⟩

/-- Exact formula for `‖V₃‖₁` (the repaired three-step `ℓ¹` expression) for `a₀ > 0`. -/
theorem ricker_l1Norm_V3_eq {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) =
      a₀ * |a₀ ^ 3 + 2 * a₂| + a₀ ^ 2 * |a₂| + |a₂ * (a₀ ^ 3 + a₂)| := by
  rw [ricker_V3_eq, Dynamics.l1Norm_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul,
    abs_of_pos ha₀, abs_of_pos (sq_pos_of_pos ha₀)]

/-- Repaired `m = 3` `ℓ¹` stability criterion for `a₀ > 0`. -/
theorem ricker_l1Norm_V3_lt_one_iff {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) < 1 ↔
      a₀ * |a₀ ^ 3 + 2 * a₂| + a₀ ^ 2 * |a₂| + |a₂ * (a₀ ^ 3 + a₂)| < 1 := by
  rw [ricker_l1Norm_V3_eq ha₀]

/-- When `0 ≤ a₀³ + a₂` (with `a₀ > 0`), the exact `‖V₃‖₁` formula agrees with the merged form
`a₀ |a₀³ + 2 a₂| + |a₂ (a₀³ + a₀² + a₂)|`. -/
theorem ricker_l1Norm_V3_eq_merged_of_nonneg {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (hsum : 0 ≤ a₀ ^ 3 + a₂) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) =
      a₀ * |a₀ ^ 3 + 2 * a₂| + |a₂ * (a₀ ^ 3 + a₀ ^ 2 + a₂)| := by
  rw [ricker_l1Norm_V3_eq ha₀, abs_mul, abs_mul, abs_of_nonneg hsum,
    abs_of_nonneg (by nlinarith : 0 ≤ a₀ ^ 3 + a₀ ^ 2 + a₂)]; ring

/-- Any expansion level `m` with `‖V_m‖₁ < 1` certifies local asymptotic stability of the
delay-2 Ricker equilibrium via co-linearization. -/
theorem ricker_isDiscreteLocallyAsymptoticallyStable_of_l1Norm_lt_one
    {f : ℝ → ℝ} {h xbar : ℝ} (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hf : DifferentiableAt ℝ f xbar)
    (hm : ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayExpandCoeffs (rickerLinCoeffs (f xbar) (xbar * deriv f xbar)) m) < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (Dynamics.delayStepMap (rickerOp f h)) (fun _ ↦ xbar) := by
  obtain ⟨m, hlt⟩ := hm
  refine isDiscreteLocallyAsymptoticallyStable_of_exists_l1Norm_lt_one hfix
    (differentiableAt_rickerOp hf) ⟨m, ?_⟩
  rw [delayGrad_delayExpand_const_eq hfix (differentiableAt_rickerOp hf) m,
    delayGrad_rickerOp_const hf]
  exact hlt
end RickerLinearization

/-! ### 3. Exact cubic local stability, Eq. (5.4) counterexample, and exponential curves -/
section RickerLocalStabilityAndCurves

private lemma charpoly_delayCompanion_rickerLinCoeffs (a₀ a₂ : ℝ) :
    (Dynamics.delayCompanion (rickerLinCoeffs a₀ a₂)).charpoly =
      X ^ 3 + C (-a₀) * X ^ 2 + C 0 * X + C (-a₂) := by
  rw [Dynamics.charpoly_delayCompanion, Dynamics.delayCharPoly_def, Fin.sum_univ_three]
  simp only [Dynamics.delayExpandCoeffs_zero, rickerLinCoeffs_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, Fin.val_zero, Fin.val_one,
    Fin.val_two, map_neg]
  ring

/-- Exact necessary and sufficient Schur stability criterion for the delay-2 Ricker companion
matrix with `a₀ > 0` and `a₂ < 0`: `|a₀ + a₂| < 1` and `a₂ (a₂ - a₀) < 1`. -/
theorem ricker_isSchurStable_iff {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : a₂ < 0) :
    (Dynamics.delayCompanion (rickerLinCoeffs a₀ a₂)).IsSchurStable ↔
      |a₀ + a₂| < 1 ∧ a₂ * (a₂ - a₀) < 1 := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    charpoly_delayCompanion_rickerLinCoeffs,
    Polynomial.hasRootsInUnitDisk_cubic_iff_minimal (-a₀) 0 (-a₂),
    show (-a₂) * (-a₀) - 0 = a₂ * a₀ by ring,
    abs_of_neg (mul_neg_of_neg_of_pos ha₂ ha₀), abs_lt]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by nlinarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith, by nlinarith⟩⟩

/-- Equilibrium-level spectral local asymptotic stability characterization for `rickerOp f h`. -/
theorem ricker_isSpectrallyLAS_iff {f : ℝ → ℝ} {h xbar : ℝ} (hh : 0 < h)
    (hpos : 0 < f xbar) (hx0 : 0 ≤ xbar) (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hf : DifferentiableAt ℝ f xbar) (hderiv : deriv f xbar < 0) :
    IsSpectrallyLocallyAsymptoticallyStable (rickerOp f h) xbar ↔
      |f xbar + xbar * deriv f xbar| < 1 ∧
        (xbar * deriv f xbar) * (xbar * deriv f xbar - f xbar) < 1 := by
  obtain ⟨hx_gt, _, hf_pos, _⟩ := rickerOp_fixedPt_bounds hh hpos hx0 hfix
  rw [isSpectrallyLocallyAsymptoticallyStable_iff_isSchurStable, delayGrad_rickerOp_const hf]
  change (Dynamics.IsScalarFixedPt (rickerOp f h) xbar ∧
    (Dynamics.delayCompanion (rickerLinCoeffs (f xbar) (xbar * deriv f xbar))).IsSchurStable) ↔ _
  rw [ricker_isSchurStable_iff hf_pos (mul_neg_of_pos_of_neg (hh.trans hx_gt) hderiv)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfix, h⟩⟩

private lemma ricker_charpoly_no_unit_root {a₀ a₂ : ℝ}
    (h1 : 1 - a₀ - a₂ ≠ 0) (hm1 : -1 - a₀ - a₂ ≠ 0) (hpair : a₂ * (a₂ - a₀) ≠ 1) {z : ℂ}
    (hz : Polynomial.aeval z (Dynamics.delayCompanion (rickerLinCoeffs a₀ a₂)).charpoly = 0) :
    ‖z‖ ≠ 1 := by
  intro hnorm; rw [charpoly_delayCompanion_rickerLinCoeffs] at hz
  have hz' : z ^ 3 - (a₀ : ℂ) * z ^ 2 - (a₂ : ℂ) = 0 := by
    simpa [map_add, map_mul, map_pow, map_neg, map_zero, sub_eq_add_neg, add_assoc] using hz
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using (by rw [← Complex.sq_norm, hnorm, one_pow] :
      Complex.normSq z = 1)
  have hre : z.re ^ 3 - 3 * z.re * z.im ^ 2 - a₀ * (z.re ^ 2 - z.im ^ 2) - a₂ = 0 := by
    have h := congrArg Complex.re hz'
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, pow_three, pow_two] at h; linarith
  have him : 3 * z.re ^ 2 * z.im - z.im ^ 3 - 2 * a₀ * z.re * z.im = 0 := by
    have h := congrArg Complex.im hz'
    simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, pow_three, pow_two] at h; linarith
  by_cases hy : z.im = 0
  · rw [hy] at hsq hre
    rcases sq_eq_one_iff.mp (by linarith : z.re ^ 2 = 1) with hx1 | hxm1
    · rw [hx1] at hre; exact h1 (by linarith)
    · rw [hxm1] at hre; exact hm1 (by linarith)
  · have hmid : 3 * z.re ^ 2 - z.im ^ 2 - 2 * a₀ * z.re = 0 :=
      (mul_eq_zero.mp (by linarith : z.im * (3 * z.re ^ 2 - z.im ^ 2 - 2 * a₀ * z.re) = 0))
        |>.resolve_left hy
    have hquad : 4 * z.re ^ 2 - 2 * a₀ * z.re - 1 = 0 := by linarith
    have hlin : 2 * z.re = a₀ - a₂ := by
      linear_combination -hre + (-3 * z.re + a₀) * hsq + z.re * hquad
    exact hpair (by linear_combination hquad - (2 * z.re - a₂) * hlin)

private lemma hasDerivAt_exp_sub (b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (b - s)) (-Real.exp (b - t)) t := by
  simpa [mul_neg_one] using ((hasDerivAt_id t).const_sub b).exp

private lemma tendsto_mul_exp_sub (b : ℝ) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (b - t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h1.const_mul (Real.exp b); rw [mul_zero] at h2
  exact h2.congr fun t ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- Counterexample refuting the merged three-step `ℓ¹` inequality
`a₀ |a₀³ + 2 a₂| + |a₂ (a₀³ + a₀² + a₂)| < 1` as a characterization of `‖V₃‖₁ < 1` or a
sufficient condition for local stability. Realized by the genuine exponential Ricker model
`f(t) = exp(b - t)` with `h = 9/25`, `xbar = 6/5`, `b = 6/5 + log(7/10)`, giving
`a₀ = 7/10` and `a₂ = -21/25`: the merged expression equals `47089/50000 < 1`, whereas
`‖V₃‖₁ = 88249/50000 > 1`, the companion matrix is not Schur stable, and the equilibrium is
spectrally unstable and not locally asymptotically stable. -/
theorem ricker_InV3_counterexample :
    let h : ℝ := 9 / 25
    let xbar : ℝ := 6 / 5
    let b : ℝ := 6 / 5 + Real.log (7 / 10)
    let f : ℝ → ℝ := fun t ↦ Real.exp (b - t)
    let a₀ : ℝ := 7 / 10
    let a₂ : ℝ := -21 / 25
    0 < h ∧ ContinuousOn f (Set.Ici 0) ∧ (∀ t ≥ 0, 0 < f t) ∧ AntitoneOn f (Set.Ici 0) ∧
    Tendsto (fun t ↦ t * f t) atTop (𝓝 0) ∧ Dynamics.IsScalarFixedPt (rickerOp f h) xbar ∧
    Dynamics.delayGrad (rickerOp f h) (fun _ ↦ xbar) = rickerLinCoeffs a₀ a₂ ∧
    a₀ * |a₀ ^ 3 + 2 * a₂| + |a₂ * (a₀ ^ 3 + a₀ ^ 2 + a₂)| = 47089 / 50000 ∧
    a₀ * |a₀ ^ 3 + 2 * a₂| + |a₂ * (a₀ ^ 3 + a₀ ^ 2 + a₂)| < 1 ∧
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) = 88249 / 50000 ∧
    1 < Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) ∧
    ¬ (Dynamics.delayCompanion (rickerLinCoeffs a₀ a₂)).IsSchurStable ∧
    IsSpectrallyUnstable (rickerOp f h) xbar ∧
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStepMap (rickerOp f h)) (fun _ ↦ xbar) := by
  intro h xbar b f a₀ a₂
  have hfx : f xbar = a₀ := by
    dsimp [f, b, xbar, a₀]
    rw [show (6 / 5 : ℝ) + Real.log (7 / 10) - 6 / 5 = Real.log (7 / 10) by ring,
      Real.exp_log (by norm_num)]
  have hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar := by
    rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply, hfx]; dsimp [xbar, a₀, h]; norm_num
  have hderiv_x : HasDerivAt f (-a₀) xbar := by simpa [f, hfx] using hasDerivAt_exp_sub b xbar
  have hgrad : Dynamics.delayGrad (rickerOp f h) (fun _ ↦ xbar) = rickerLinCoeffs a₀ a₂ := by
    rw [delayGrad_rickerOp_const hderiv_x.differentiableAt, hfx, hderiv_x.deriv]
    ext j; fin_cases j <;> simp [rickerLinCoeffs_apply, xbar, a₀, a₂]; norm_num
  have hnot_schur : ¬ (Dynamics.delayCompanion (rickerLinCoeffs a₀ a₂)).IsSchurStable := by
    rw [ricker_isSchurStable_iff (by norm_num : 0 < a₀) (by norm_num : a₂ < 0)]
    dsimp [a₀, a₂]; norm_num
  have hunst : IsSpectrallyUnstable (rickerOp f h) xbar := by
    rw [isSpectrallyUnstable_iff, hgrad]; refine ⟨hfix, ?_⟩
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      Polynomial.hasRootsInUnitDisk_iff] at hnot_schur
    push Not at hnot_schur; obtain ⟨z, hz_root, hz_ge⟩ := hnot_schur
    have hz_ne := ricker_charpoly_no_unit_root (by dsimp [a₀, a₂]; norm_num)
      (by dsimp [a₀, a₂]; norm_num) (by dsimp [a₀, a₂]; norm_num) hz_root
    exact ⟨z, (Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly _ z).mpr hz_root,
      lt_of_le_of_ne hz_ge hz_ne.symm⟩
  have hv3 : Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rickerLinCoeffs a₀ a₂) 3) =
      88249 / 50000 := by
    rw [ricker_l1Norm_V3_eq (by norm_num : 0 < a₀)]; dsimp [a₀, a₂]; norm_num
  refine ⟨by norm_num,
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn,
    fun t _ ↦ Real.exp_pos _, fun s _ t _ hst ↦ Real.exp_le_exp.mpr (by linarith),
    tendsto_mul_exp_sub b, hfix, hgrad, by dsimp [a₀, a₂]; norm_num, by dsimp [a₀, a₂]; norm_num,
    hv3, by rw [hv3]; norm_num, hnot_schur, hunst,
    not_isDiscreteLocallyAsymptoticallyStable_of_isSpectrallyUnstable
      (differentiableAt_rickerOp hderiv_x.differentiableAt) hunst⟩

/-- Parameter relations for the exponential Ricker model `f(t) = exp(b - t)` at an equilibrium
`xbar > h > 0`, including the `LC` stability boundary curve and the `b_∞` curve from
`‖V₀‖₁ = 1`. -/
theorem ricker_exp_param_relations {b h xbar : ℝ} (hh : 0 < h) (hx : h < xbar)
    (hfix : Dynamics.IsScalarFixedPt (rickerOp (fun t ↦ Real.exp (b - t)) h) xbar) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (b - t)
    let a₀ : ℝ := f xbar
    let a₂ : ℝ := xbar * deriv f xbar
    a₀ = 1 - h / xbar ∧ a₂ = -xbar * a₀ ∧ xbar = -a₂ / a₀ ∧ h = a₂ * (a₀ - 1) / a₀ ∧
    b = xbar + Real.log (1 - h / xbar) ∧ xbar - h = xbar * Real.exp (b - xbar) ∧
    (a₂ * (a₂ - a₀) = 1 ↔ (xbar - h) ^ 2 * (1 + xbar) = xbar) ∧
    (a₀ - a₂ = 1 ↔ xbar = (h + Real.sqrt (h ^ 2 + 4 * h)) / 2) := by
  intro f a₀ a₂
  have hx_pos : 0 < xbar := hh.trans hx
  obtain ⟨_, ha₀_eq, ha₀_pos, _⟩ :=
    rickerOp_fixedPt_bounds (f := f) hh (Real.exp_pos (b - xbar)) hx_pos.le hfix
  change a₀ = 1 - h / xbar at ha₀_eq; change 0 < a₀ at ha₀_pos
  have ha₂_eq : a₂ = -xbar * a₀ := by
    dsimp [a₂]; rw [(hasDerivAt_exp_sub b xbar).deriv]; ring
  have ha₀_frac : a₀ = (xbar - h) / xbar := by rw [ha₀_eq]; field_simp [hx_pos.ne']
  have ha₂_val : a₂ = -(xbar - h) := by rw [ha₂_eq, ha₀_frac]; field_simp [hx_pos.ne']
  set h₀ := Real.sqrt (h ^ 2 + 4 * h)
  have hh₀_sq : h₀ ^ 2 = h ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
  have hh₀_gt : h < h₀ := by nlinarith [Real.sqrt_nonneg (h ^ 2 + 4 * h)]
  refine ⟨ha₀_eq, ha₂_eq, by rw [ha₂_eq]; field_simp [ha₀_pos.ne'],
    by rw [ha₂_eq, ha₀_eq]; field_simp [ha₀_pos.ne', hx_pos.ne']; ring,
    by rw [← ha₀_eq]; dsimp [a₀, f]; rw [Real.log_exp]; ring,
    by rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply] at hfix; linarith, ?_, ?_⟩
  · rw [ha₂_val, ha₀_frac, show -(xbar - h) * (-(xbar - h) - (xbar - h) / xbar) =
      (xbar - h) ^ 2 * (1 + xbar) / xbar by field_simp [hx_pos.ne']; ring,
      div_eq_one_iff_eq hx_pos.ne']
  · rw [ha₀_frac, ha₂_val, show (xbar - h) / xbar - -(xbar - h) =
      (xbar - h) * (1 + xbar) / xbar by field_simp [hx_pos.ne']; ring,
      div_eq_one_iff_eq hx_pos.ne']
    have hfac : (xbar - h) * (1 + xbar) - xbar =
        (xbar - (h + h₀) / 2) * (xbar - (h - h₀) / 2) := by nlinarith [hh₀_sq]
    have hpos_fac : 0 < xbar - (h - h₀) / 2 := by linarith
    exact ⟨fun heq ↦ sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : (xbar - (h + h₀) / 2) * (xbar - (h - h₀) / 2) = 0))
          |>.resolve_right hpos_fac.ne'),
      fun heq ↦ by rw [heq] at hfac ⊢; nlinarith [hh₀_sq]⟩

/-- For fixed stocking `h > 0`, the equilibrium parameter `b(xbar) = xbar + log(1 - h / xbar)`
is strictly increasing in `xbar ∈ (h, ∞)`. -/
theorem ricker_exp_b_strictMonoOn {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (fun t : ℝ ↦ t + Real.log (1 - h / t)) (Set.Ioi h) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hh.trans hx
  have h1 : 0 < 1 - h / x := by rw [sub_pos, div_lt_one hx_pos]; exact hx
  have h2 : 1 - h / x < 1 - h / y := by linarith [div_lt_div_of_pos_left hh hx_pos hxy]
  linarith [Real.log_lt_log h1 h2]

/-- In the exponential Ricker model `f(t) = exp(b - t)`, the `m = 0` `ℓ¹` local stability
region `‖V₀‖₁ < 1` is characterized in the `(h, b)`-plane by `b < b_∞(h)`. -/
theorem ricker_exp_l1Norm_V0_lt_one_iff_lt_bInfty {b h xbar : ℝ} (hh : 0 < h) (hx : h < xbar)
    (hfix : Dynamics.IsScalarFixedPt (rickerOp (fun t ↦ Real.exp (b - t)) h) xbar) :
    let h₀ := Real.sqrt (h ^ 2 + 4 * h)
    Dynamics.l1Norm (Dynamics.delayGrad (rickerOp (fun t ↦ Real.exp (b - t)) h)
      (fun _ ↦ xbar)) < 1 ↔
      b < Real.log (1 + (h - h₀) / 2) + (h + h₀) / 2 := by
  intro h₀
  have hx_pos : 0 < xbar := hh.trans hx
  obtain ⟨ha₀_eq, ha₂_eq, _, _, hb_eq, _, _, _⟩ := ricker_exp_param_relations hh hx hfix
  dsimp only at ha₀_eq ha₂_eq
  have hh₀_sq : h₀ ^ 2 = h ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
  have hh₀_gt : h < h₀ := by nlinarith [Real.sqrt_nonneg (h ^ 2 + 4 * h)]
  have hx_inf_gt : h < (h + h₀) / 2 := by linarith
  have h1sub : 1 - h / ((h + h₀) / 2) = 1 + (h - h₀) / 2 := by
    field_simp [(by linarith : h + h₀ ≠ 0)]; nlinarith [hh₀_sq]
  rw [delayGrad_rickerOp_const (hasDerivAt_exp_sub b xbar).differentiableAt]
  change Dynamics.l1Norm (rickerLinCoeffs (Real.exp (b - xbar))
    (xbar * deriv (fun t : ℝ ↦ Real.exp (b - t)) xbar)) < 1 ↔ _
  rw [ricker_l1Norm_V0_lt_one_iff (Real.exp_pos _),
    abs_of_neg (by rw [ha₂_eq]; nlinarith [Real.exp_pos (b - xbar)]), ha₂_eq, ha₀_eq]
  have hstep1 : 1 - h / xbar + -(-xbar * (1 - h / xbar)) < 1 ↔ xbar < (h + h₀) / 2 := by
    have hiden : 1 - h / xbar + -(-xbar * (1 - h / xbar)) - 1 =
        (xbar - (h + h₀) / 2) * (xbar - (h - h₀) / 2) / xbar := by
      field_simp [hx_pos.ne']; nlinarith [hh₀_sq]
    have hpos_fac : 0 < xbar - (h - h₀) / 2 := by linarith
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hmul := ((div_neg_iff.mp (by linarith :
          (xbar - (h + h₀) / 2) * (xbar - (h - h₀) / 2) / xbar < 0)).resolve_left
        fun hc ↦ hx_pos.not_gt hc.2).1
      nlinarith
    · have := div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith : xbar - (h + h₀) / 2 < 0) hpos_fac) hx_pos
      linarith
  rw [hstep1, hb_eq, show Real.log (1 + (h - h₀) / 2) + (h + h₀) / 2 =
    (h + h₀) / 2 + Real.log (1 - h / ((h + h₀) / 2)) by rw [h1sub]; ring]
  exact ((ricker_exp_b_strictMonoOn hh).lt_iff_lt hx hx_inf_gt).symm
end RickerLocalStabilityAndCurves

/-! ### 4. Nonlinear expansions `F₁, F₂`, monotonicity, Remark 5.1, and global attractivity -/
section RickerGlobalStability

/-- Explicit one-step nonlinear delay expansion `F₁(u₀, u₁, u₂) = (u₀ f(u₂) + h) f(u₁) + h`. -/
theorem delayExpand_rickerOp_one (f : ℝ → ℝ) (h : ℝ) (u : Fin 3 → ℝ) :
    Dynamics.delayExpand (rickerOp f h) 1 u = (u 0 * f (u 2) + h) * f (u 1) + h := by
  rw [delayExpand_one_eq, rickerOp_apply, rickerOp_apply]; rfl

/-- Explicit two-step nonlinear delay expansion
`F₂(u₀, u₁, u₂) = u₀ f(u₀) f(u₁) f(u₂) + h f(u₀) f(u₁) + h f(u₀) + h`. -/
theorem delayExpand_rickerOp_two (f : ℝ → ℝ) (h : ℝ) (u : Fin 3 → ℝ) :
    Dynamics.delayExpand (rickerOp f h) 2 u =
      u 0 * f (u 0) * f (u 1) * f (u 2) + h * f (u 0) * f (u 1) + h * f (u 0) + h := by
  rw [delayExpand_succ_eq, delayExpand_rickerOp_one, rickerOp_apply]
  change ((u 0 * f (u 2) + h) * f (u 1) + h) * f (u 0) + h = _; ring

private lemma mapsTo_rickerOp_Ici {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hpos : ∀ t ≥ 0, 0 < f t) :
    Set.MapsTo (rickerOp f h) (Set.univ.pi fun _ : Fin 3 ↦ Set.Ici (0 : ℝ)) (Set.Ici 0) := by
  intro u hu; have hu0 : 0 ≤ u 0 := hu 0 trivial
  have hf2 : 0 < f (u 2) := hpos (u 2) (hu 2 trivial)
  change 0 ≤ u 0 * f (u 2) + h; nlinarith

private lemma monotoneOn_first_rickerOp_lt_two {f : ℝ → ℝ} {h : ℝ} (hpos : ∀ t ≥ 0, 0 < f t) :
    ∀ j < 2, ∀ z ∈ Set.Ici (0 : ℝ),
      MonotoneOn (fun t : ℝ ↦
        Dynamics.delayExpand (rickerOp f h) j (Fin.cons t (fun _ : Fin 2 ↦ z))) (Set.Ici 0) := by
  intro j hj z hz s _ t _ hst; have hfz : 0 < f z := hpos z hz
  interval_cases j
  · simp only [Dynamics.delayExpand_zero, rickerOp_apply]
    change s * f z + h ≤ t * f z + h; nlinarith
  · simp only [delayExpand_rickerOp_one]
    change (s * f z + h) * f z + h ≤ (t * f z + h) * f z + h; nlinarith [mul_pos hfz hfz]

/-- Scalar fixed points of `F₁` on `[0, ∞)` coincide with those of `F₀`. -/
theorem isScalarFixedPt_ricker_F1_iff {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hpos : ∀ t ≥ 0, 0 < f t) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand (rickerOp f h) 1) x ↔
      Dynamics.IsScalarFixedPt (rickerOp f h) x :=
  ⟨fun hfix1 ↦ isScalarFixedPt_of_isScalarFixedPt_delayExpand_on (mapsTo_rickerOp_Ici hh hpos)
      (fun j hj ↦ monotoneOn_first_rickerOp_lt_two hpos j (by omega)) hx hfix1,
    fun hfix0 ↦ isScalarFixedPt_delayExpand hfix0 1⟩

/-- Scalar fixed points of `F₂` on `[0, ∞)` coincide with those of `F₀`. -/
theorem isScalarFixedPt_ricker_F2_iff {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hpos : ∀ t ≥ 0, 0 < f t) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand (rickerOp f h) 2) x ↔
      Dynamics.IsScalarFixedPt (rickerOp f h) x :=
  ⟨fun hfix2 ↦ isScalarFixedPt_of_isScalarFixedPt_delayExpand_on (mapsTo_rickerOp_Ici hh hpos)
      (monotoneOn_first_rickerOp_lt_two hpos) hx hfix2,
    fun hfix0 ↦ isScalarFixedPt_delayExpand hfix0 2⟩

/-- The two-step expansion `F₂` of `rickerOp f h` has a unique nonnegative equilibrium,
coinciding with the unique equilibrium of `F₀`. -/
theorem existsUnique_fixedPt_ricker_F2 {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f (Set.Ici 0)) (hpos : ∀ t ≥ 0, 0 < f t)
    (hanti : AntitoneOn f (Set.Ici 0)) (hlim : Tendsto (fun t ↦ t * f t) atTop (𝓝 0)) :
    ∃! xbar : ℝ, xbar ∈ Set.Ici (0 : ℝ) ∧
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand (rickerOp f h) 2) xbar := by
  obtain ⟨xbar, ⟨hx0, hfix⟩, huniq⟩ := existsUnique_fixedPt_rickerOp hh hcont hpos hanti hlim
  exact ⟨xbar, ⟨hx0, (isScalarFixedPt_ricker_F2_iff hh hpos hx0).mpr hfix⟩,
    fun y ⟨hy0, hyfix⟩ ↦ huniq y ⟨hy0, (isScalarFixedPt_ricker_F2_iff hh hpos hy0).mp hyfix⟩⟩

/-- Auxiliary function `q(x) = x + f(x) / f'(x)` governing the first partial derivative of
`F₂`. -/
noncomputable def rickerQ (f : ℝ → ℝ) (x : ℝ) : ℝ := x + f x / deriv f x
theorem rickerQ_def (f : ℝ → ℝ) : rickerQ f = fun x ↦ x + f x / deriv f x := by rfl
@[simp, grind =]
theorem rickerQ_apply (f : ℝ → ℝ) (x : ℝ) : rickerQ f x = x + f x / deriv f x := by rfl

private lemma rickerQ_exp_sub (b x : ℝ) :
    rickerQ (fun t : ℝ ↦ Real.exp (b - t)) x = x - 1 := by
  rw [rickerQ_apply, (hasDerivAt_exp_sub b x).deriv]
  field_simp [(Real.exp_pos (b - x)).ne']; ring

/-- Exact first partial derivative identity for `F₂(x, y, z)` in terms of `rickerQ f x`. -/
theorem ricker_F2_hasDerivAt_first {f : ℝ → ℝ} {h x y z : ℝ} (hf : DifferentiableAt ℝ f x)
    (hdne : deriv f x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, y, z])
      (deriv f x * (rickerQ f x * f y * f z + h * (1 + f y))) x := by
  rw [show (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, y, z]) =
      fun t ↦ t * f t * f y * f z + h * f t * f y + h * f t + h from
    funext fun t ↦ by rw [delayExpand_rickerOp_two]; rfl]
  have h1 : HasDerivAt (fun t ↦ t * f t) (1 * f x + x * deriv f x) x :=
    (hasDerivAt_id x).mul hf.hasDerivAt
  have h2 : HasDerivAt (fun t ↦ t * f t * f y * f z + h * f t * f y + h * f t + h)
      (((1 * f x + x * deriv f x) * f y * f z + h * deriv f x * f y) + h * deriv f x) x :=
    ((((h1.mul_const (f y)).mul_const (f z)).add
      ((hf.hasDerivAt.const_mul h).mul_const (f y))).add
      (hf.hasDerivAt.const_mul h)).add_const h
  convert h2 using 1
  rw [rickerQ_apply]; field_simp [hdne]; ring

private lemma antitoneOn_of_diff_deriv_neg {f : ℝ → ℝ} (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0) : AntitoneOn f (Set.Ici 0) :=
  (strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hderiv_neg t (interior_subset ht)).antitoneOn

/-- Pointwise sign criterion for the first partial derivative of `F₂`: if
`-(h / f 0) * (1 + 1 / f 0) < rickerQ f x`, then `∂₁ F₂(x, y, z) < 0` for all `y, z ≥ 0`. -/
theorem ricker_F2_deriv_first_neg_at {f : ℝ → ℝ} {h x y z : ℝ} (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hq : -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) :
    deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, y, z]) x < 0 := by
  have hanti := antitoneOn_of_diff_deriv_neg hdiff hderiv_neg
  have hfy_pos : 0 < f y := hpos y hy; have hfz_pos : 0 < f z := hpos z hz
  have hf0_pos : 0 < f 0 := hpos 0 le_rfl
  have hfy_le : f y ≤ f 0 := hanti le_rfl hy hy; have hfz_le : f z ≤ f 0 := hanti le_rfl hz hz
  have hdx : deriv f x < 0 := hderiv_neg x hx
  rw [(ricker_F2_hasDerivAt_first (hdiff x hx) hdx.ne).deriv]
  refine mul_neg_of_neg_of_pos hdx ?_; set q := rickerQ f x; set b₀ := f 0
  by_cases hq0 : 0 ≤ q
  · nlinarith [mul_pos hfy_pos hfz_pos]
  · push Not at hq0
    have hstep1 : f y * (b₀ * q + h) + h ≤ q * f y * f z + h * (1 + f y) := by
      have := mul_le_mul_of_nonpos_left hfz_le (mul_nonpos_of_nonpos_of_nonneg hq0.le hfy_pos.le)
      linarith
    by_cases hq1 : -(h / b₀) ≤ q
    · have := mul_le_mul_of_nonneg_left hq1 hf0_pos.le
      rw [mul_neg, mul_div_cancel₀ h hf0_pos.ne'] at this; nlinarith
    · push Not at hq1
      have hbqn : b₀ * q + h < 0 := by
        have := mul_lt_mul_of_pos_left hq1 hf0_pos
        rw [mul_neg, mul_div_cancel₀ h hf0_pos.ne'] at this; linarith
      have hstep2 := mul_le_mul_of_nonpos_right hfy_le hbqn.le
      have hmul := mul_lt_mul_of_pos_left hq (sq_pos_of_pos hf0_pos)
      have hlhs : b₀ ^ 2 * (-(h / b₀) * (1 + 1 / b₀)) = -(h * (b₀ + 1)) := by
        field_simp [hf0_pos.ne']
      linarith

/-- If `-(h / f 0) * (1 + 1 / f 0) < rickerQ f x` for all `x ≥ 0`, then the first partial
derivative of `F₂` is strictly negative on `[0, ∞)³`. -/
theorem ricker_F2_deriv_first_neg {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0)
    (hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) :
    ∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0,
      deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, y, z]) x < 0 :=
  fun x hx _ hy _ hz ↦ ricker_F2_deriv_first_neg_at hh hdiff hpos hderiv_neg hx hy hz (hq x hx)

private lemma ricker_F2_isTauMonotoneOn_Ici {f : ℝ → ℝ} {h c : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0)
    (hq : ∀ x ≥ c, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) :
    Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
      (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici c) := by
  have hanti := antitoneOn_of_diff_deriv_neg hdiff hderiv_neg
  refine Dynamics.isTauMonotoneOn_of_coord fun w hw i ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte]; fin_cases i
  · change AntitoneOn (fun t : ℝ ↦
        Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 0 t)) (Set.Ici c)
    rw [show (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 0 t)) =
        fun t ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, w 1, w 2] from
      funext fun t ↦ by congr 1; ext j; fin_cases j <;> simp]
    exact (strictAntiOn_of_deriv_neg (convex_Ici c)
      (fun t ht ↦ (ricker_F2_hasDerivAt_first (hdiff t (hc.trans ht))
        (hderiv_neg t (hc.trans ht)).ne).continuousAt.continuousWithinAt)
      fun t ht ↦ ricker_F2_deriv_first_neg_at hh hdiff hpos hderiv_neg
        (hc.trans (interior_subset ht)) (hc.trans (hw 1)) (hc.trans (hw 2))
        (hq t (interior_subset ht))).antitoneOn
  · intro s hs t ht hst
    change Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 1 t) ≤
      Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 1 s)
    rw [delayExpand_rickerOp_two, delayExpand_rickerOp_two]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hle : f t ≤ f s := hanti (hc.trans hs) (hc.trans ht) hst
    have hcoef : 0 ≤ w 0 * f (w 0) * f (w 2) + h * f (w 0) :=
      add_nonneg (mul_nonneg (mul_nonneg (hc.trans (hw 0)) (hpos _ (hc.trans (hw 0))).le)
        (hpos _ (hc.trans (hw 2))).le) (mul_nonneg hh.le (hpos _ (hc.trans (hw 0))).le)
    nlinarith
  · intro s hs t ht hst
    change Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 2 t) ≤
      Dynamics.delayExpand (rickerOp f h) 2 (Function.update w 2 s)
    rw [delayExpand_rickerOp_two, delayExpand_rickerOp_two]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hle : f t ≤ f s := hanti (hc.trans hs) (hc.trans ht) hst
    have hcoef : 0 ≤ w 0 * f (w 0) * f (w 1) :=
      mul_nonneg (mul_nonneg (hc.trans (hw 0)) (hpos _ (hc.trans (hw 0))).le)
        (hpos _ (hc.trans (hw 1))).le
    nlinarith

/-- Under the `rickerQ` lower bound on `[0, ∞)`, `F₂` is decreasing in all three arguments on
`[0, ∞)³`. -/
theorem ricker_F2_antitone_all {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0)
    (hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) :
    Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
      (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici 0) :=
  ricker_F2_isTauMonotoneOn_Ici le_rfl hh hdiff hpos hderiv_neg hq

/-- Counterexample refuting the threshold `h > b² / (b² + b + 1)` for `f(t) = exp(b - t)`:
for `b = 4` and `h = 9/10`, we have `b² / (b² + b + 1) = 16/21 < 9/10`, yet at
`x = 91/100 > h` the first partial derivative of `F₂` at `(x, x, x)` is strictly positive, so
`F₂` is not decreasing in all arguments on `[h, ∞)³` or `[0, ∞)³`. -/
theorem ricker_remark_counterexample :
    let b : ℝ := 4
    let h : ℝ := 9 / 10
    let f : ℝ → ℝ := fun t ↦ Real.exp (b - t)
    let x : ℝ := 91 / 100
    b ^ 2 / (b ^ 2 + b + 1) < h ∧ h < x ∧
    0 < deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, x, x]) x ∧
    ¬ Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
        (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici h) ∧
    ¬ Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
        (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici 0) := by
  intro b h f x
  have hdx : HasDerivAt f (-f x) x := hasDerivAt_exp_sub b x
  have hF2_deriv := ricker_F2_hasDerivAt_first (h := h) (y := x) (z := x) hdx.differentiableAt
    (by rw [hdx.deriv]; linarith [Real.exp_pos (b - x)])
  have hfx_gt : (19 : ℝ) < f x := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (19 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [sq_nonneg (Real.exp 1 - 27 / 10)]
    exact he3.trans (Real.exp_lt_exp.mpr (by dsimp [b, x]; norm_num))
  have hderiv_pos :
      0 < deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, x, x]) x := by
    rw [hF2_deriv.deriv, hdx.deriv,
      show rickerQ f x = -9 / 100 by dsimp [f]; rw [rickerQ_exp_sub]; dsimp [x]; norm_num]
    have hbr : -(9 / 100 : ℝ) * f x * f x + h * (1 + f x) < 0 := by dsimp [h]; nlinarith
    nlinarith [Real.exp_pos (b - x)]
  have hnot_h : ¬ Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
      (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici h) := by
    intro hmono
    have hcoord := (Dynamics.isTauMonotoneOn_iff_coord.mp hmono) (fun _ ↦ x)
      (fun _ ↦ by dsimp [h, x]; norm_num) 0
    simp only [Bool.false_eq_true, ↓reduceIte] at hcoord
    rw [show (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2
        (Function.update (fun _ ↦ x) 0 t)) =
        fun t ↦ Dynamics.delayExpand (rickerOp f h) 2 ![t, x, x] from
      funext fun t ↦ by congr 1; ext j; fin_cases j <;> simp] at hcoord
    obtain ⟨s, hs_pos, hs_lt⟩ := (eventually_mem_nhdsWithin.and
      (hF2_deriv.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds (by rwa [← hF2_deriv.deriv])))).exists
    have hs0 : 0 < s := hs_pos
    rw [smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right hs0] at hs_lt
    have hxs : x + s ∈ Set.Ici h := by change h ≤ x + s; dsimp [h, x]; linarith
    have := hcoord (by dsimp [h, x]; norm_num) hxs (by linarith : x ≤ x + s)
    linarith
  exact ⟨by dsimp [b, h]; norm_num, by dsimp [h, x]; norm_num, hderiv_pos, hnot_h,
    fun h0 ↦ hnot_h (h0.mono (Set.Ici_subset_Ici.mpr (by dsimp [h]; norm_num)))⟩

/-- Repaired exponential Ricker threshold on `[0, ∞)³`: `h > exp(b)² / (exp(b) + 1)` ensures
`q(x) > -(h / f(0)) (1 + 1 / f(0))` for all `x ≥ 0`, making `F₂` decreasing in all arguments
on `[0, ∞)³`. -/
theorem ricker_remark_repaired_nonneg {b h : ℝ}
    (hh_thr : (Real.exp b) ^ 2 / (Real.exp b + 1) < h) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (b - t)
    0 < h ∧ (∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) ∧
    Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
      (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici 0) := by
  intro f; have heb : 0 < Real.exp b := Real.exp_pos b
  have hh : 0 < h := (div_pos (sq_pos_of_pos heb) (by linarith)).trans hh_thr
  have hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x := fun x hx ↦ by
    rw [rickerQ_exp_sub, show f 0 = Real.exp b by simp [f]]
    have hmul : (Real.exp b) ^ 2 < h * (Real.exp b + 1) :=
      (div_lt_iff₀ (by linarith : 0 < Real.exp b + 1)).mp hh_thr
    have hiden : -(h / Real.exp b) * (1 + 1 / Real.exp b) + 1 =
        ((Real.exp b) ^ 2 - h * (Real.exp b + 1)) / (Real.exp b) ^ 2 := by
      field_simp [heb.ne']; ring
    have := div_neg_of_neg_of_pos (by linarith : (Real.exp b) ^ 2 - h * (Real.exp b + 1) < 0)
      (sq_pos_of_pos heb)
    linarith
  exact ⟨hh, hq, ricker_F2_antitone_all hh (fun t _ ↦ (hasDerivAt_exp_sub b t).differentiableAt)
    (fun t _ ↦ Real.exp_pos _)
    (fun t _ ↦ by rw [(hasDerivAt_exp_sub b t).deriv]; linarith [Real.exp_pos (b - t)]) hq⟩

/-- Repaired exponential Ricker threshold on `[h, ∞)³`: `h > exp(b)² / (exp(b)² + exp(b) + 1)`
ensures `q(x) > -(h / f(0)) (1 + 1 / f(0))` for all `x ≥ h`, making `F₂` decreasing in all
arguments on `[h, ∞)³`. -/
theorem ricker_remark_repaired_Ici_h {b h : ℝ}
    (hh_thr : (Real.exp b) ^ 2 / ((Real.exp b) ^ 2 + Real.exp b + 1) < h) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (b - t)
    0 < h ∧ (∀ x ≥ h, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) ∧
    Dynamics.IsTauMonotoneOn (fun _ : Fin 3 ↦ false)
      (Dynamics.delayExpand (rickerOp f h) 2) (Set.Ici h) := by
  intro f; have heb : 0 < Real.exp b := Real.exp_pos b
  have hden : 0 < (Real.exp b) ^ 2 + Real.exp b + 1 := by positivity
  have hh : 0 < h := (div_pos (sq_pos_of_pos heb) hden).trans hh_thr
  have hq : ∀ x ≥ h, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x := fun x hx ↦ by
    rw [rickerQ_exp_sub, show f 0 = Real.exp b by simp [f]]
    have hmul : (Real.exp b) ^ 2 < h * ((Real.exp b) ^ 2 + Real.exp b + 1) :=
      (div_lt_iff₀ hden).mp hh_thr
    have hiden : h - 1 - -(h / Real.exp b) * (1 + 1 / Real.exp b) =
        (h * ((Real.exp b) ^ 2 + Real.exp b + 1) - (Real.exp b) ^ 2) / (Real.exp b) ^ 2 := by
      field_simp [heb.ne']; ring
    have := div_pos (by linarith : 0 < h * ((Real.exp b) ^ 2 + Real.exp b + 1) - (Real.exp b) ^ 2)
      (sq_pos_of_pos heb)
    linarith
  exact ⟨hh, hq, ricker_F2_isTauMonotoneOn_Ici hh.le hh
    (fun t _ ↦ (hasDerivAt_exp_sub b t).differentiableAt) (fun t _ ↦ Real.exp_pos _)
    (fun t _ ↦ by rw [(hasDerivAt_exp_sub b t).deriv]; linarith [Real.exp_pos (b - t)]) hq⟩

/-- Global attractivity for the delay-2 Ricker-type model: if `F₂` is decreasing in all
arguments via the `rickerQ` lower bound and the diagonal map `g(x) = F₂(x, x, x)` has no
2-cycle on `[0, ∞)`, then every nonnegative orbit converges to the equilibrium `xbar`. -/
theorem ricker_globalAttractor {f : ℝ → ℝ} {h xbar : ℝ} (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0)
    (hfix : xbar ∈ Set.Ici (0 : ℝ) ∧ Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x)
    (hno2 : ∀ x ≥ 0, ∀ y ≥ 0,
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ x) = y →
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ y) = x → x = y)
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution (rickerOp f h) x)
    (hinit : ∀ j ≤ 2, 0 ≤ x j) :
    (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar) := by
  have hanti := antitoneOn_of_diff_deriv_neg hdiff hderiv_neg
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hF2_cont : ContinuousOn (Dynamics.delayExpand (rickerOp f h) 2)
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Ici (0 : ℝ)) := by
    rw [show Dynamics.delayExpand (rickerOp f h) 2 = fun u : Fin 3 → ℝ ↦
        u 0 * f (u 0) * f (u 1) * f (u 2) + h * f (u 0) * f (u 1) + h * f (u 0) + h from
      funext (delayExpand_rickerOp_two f h)]
    have hproj (i : Fin 3) : ContinuousOn (fun u : Fin 3 → ℝ ↦ u i)
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Ici (0 : ℝ)) := (continuous_apply i).continuousOn
    have hfcomp (i : Fin 3) : ContinuousOn (fun u : Fin 3 → ℝ ↦ f (u i))
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Ici (0 : ℝ)) :=
      hf_cont.comp (hproj i) fun u hu ↦ hu i trivial
    exact (((((hproj 0).mul (hfcomp 0)).mul (hfcomp 1)).mul (hfcomp 2)).add
      ((continuousOn_const.mul (hfcomp 0)).mul (hfcomp 1))).add
      (continuousOn_const.mul (hfcomp 0)) |>.add continuousOn_const
  refine globalAttractor_of_tauMonotone_delayExpand_of_monotone_first
    (m := 2) (τ := fun _ : Fin 3 ↦ false) (V := Set.Ici (0 : ℝ))
    Set.ordConnected_Ici (mapsTo_rickerOp_Ici hh hpos) hF2_cont
    (ricker_F2_antitone_all hh hdiff hpos hderiv_neg hq)
    (monotoneOn_first_rickerOp_lt_two hpos)
    (fun y hy hfy ↦ rickerOp_fixedPt_unique hh hpos hanti hy hfix.1 hfy hfix.2)
    (Dynamics.hasNoPseudoFixedPtsOn_const_false_iff_no_twoCycle.mpr hno2)
    (fun X₀ hX₀ ↦ ?_) hx hinit
  set M := max (max (X₀ 0) (max (X₀ 1) (X₀ 2))) (h * ((f 0) ^ 2 + f 0 + 1))
  set b := M + 1
  have hM0 : X₀ 0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM1 : X₀ 1 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM2 : X₀ 2 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMc : h * ((f 0) ^ 2 + f 0 + 1) ≤ M := le_max_right _ _
  have hb_ge0 : 0 ≤ b := by linarith [show (0 : ℝ) ≤ X₀ 0 from hX₀ 0]
  have hX₀_le : ∀ i : Fin 3, X₀ i ≤ b := fun i ↦ by
    fin_cases i
    · exact hM0.trans (by linarith)
    · exact hM1.trans (by linarith)
    · exact hM2.trans (by linarith)
  have hlo_gt : 0 < Dynamics.delayExpand (rickerOp f h) 2
      (Dynamics.tauLowerVertex (fun _ : Fin 3 ↦ false) 0 b) := by
    rw [Dynamics.tauLowerVertex_const_false, delayExpand_rickerOp_two]
    have hfb : 0 < f b := hpos b hb_ge0; positivity
  have hup_lt : Dynamics.delayExpand (rickerOp f h) 2
      (Dynamics.tauUpperVertex (fun _ : Fin 3 ↦ false) 0 b) < b := by
    rw [Dynamics.tauUpperVertex_const_false, delayExpand_rickerOp_two]; linarith
  obtain ⟨hlo, hup⟩ := (Dynamics.orthantLE_tauLowerVertex_iff (τ := fun _ : Fin 3 ↦ false)).mpr
    fun i ↦ ⟨hX₀ i, hX₀_le i⟩
  exact ⟨0, b, le_rfl, hb_ge0, hb_ge0, hlo_gt, hup_lt, hlo, hup⟩

/-- Combined existence, uniqueness, and global attractivity of the equilibrium for the delay-2
Ricker-type model under the standing asymptotic condition `t * f t → 0`. -/
theorem existsUnique_fixedPt_and_ricker_globalAttractor {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t) (hpos : ∀ t ≥ 0, 0 < f t)
    (hderiv_neg : ∀ t ≥ 0, deriv f t < 0) (hlim : Tendsto (fun t ↦ t * f t) atTop (𝓝 0))
    (hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x)
    (hno2 : ∀ x ≥ 0, ∀ y ≥ 0,
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ x) = y →
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ y) = x → x = y) :
    ∃! xbar : ℝ, xbar ∈ Set.Ici (0 : ℝ) ∧ Dynamics.IsScalarFixedPt (rickerOp f h) xbar ∧
      ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (rickerOp f h) x → (∀ j ≤ 2, 0 ≤ x j) →
        (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨xbar, hfix, huniq⟩ := existsUnique_fixedPt_rickerOp hh
    (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt) hpos
    (antitoneOn_of_diff_deriv_neg hdiff hderiv_neg) hlim
  exact ⟨xbar, ⟨hfix.1, hfix.2, fun x hx hinit ↦
    ricker_globalAttractor hh hdiff hpos hderiv_neg hfix hq hno2 hx hinit⟩,
    fun y ⟨hy0, hyfix, _⟩ ↦ huniq y ⟨hy0, hyfix⟩⟩

/-! ### 5. Diagonal derivative condition `g'(xbar) ≥ -1` and equivalence with `‖V₂‖₁` -/

/-- Derivative of the diagonal map `g(x) = F₂(x, x, x)` at a fixed point `xbar` of
`rickerOp f h`: `g'(xbar) = a₀³ + a₂ (a₀² + a₀ + 1)`. -/
theorem ricker_diag_deriv_eq {f : ℝ → ℝ} {h xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar) (hf : DifferentiableAt ℝ f xbar) :
    deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ t)) xbar =
      (f xbar) ^ 3 + (xbar * deriv f xbar) * ((f xbar) ^ 2 + f xbar + 1) := by
  rw [Dynamics.isScalarFixedPt_iff, rickerOp_apply] at hfix
  rw [show (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ t)) =
      fun t ↦ t * (f t) ^ 3 + h * (f t) ^ 2 + h * f t + h from
    funext fun t ↦ by rw [delayExpand_rickerOp_two]; ring]
  have hf3 : HasDerivAt (fun t ↦ (f t) ^ 3) (3 * (f xbar) ^ 2 * deriv f xbar) xbar := by
    simpa using hf.hasDerivAt.fun_pow 3
  have hf2 : HasDerivAt (fun t ↦ (f t) ^ 2) (2 * f xbar * deriv f xbar) xbar := by
    simpa using hf.hasDerivAt.fun_pow 2
  have hd : HasDerivAt (fun t ↦ t * (f t) ^ 3 + h * (f t) ^ 2 + h * f t + h)
      ((1 * (f xbar) ^ 3 + xbar * (3 * (f xbar) ^ 2 * deriv f xbar)) +
        h * (2 * f xbar * deriv f xbar) + h * deriv f xbar) xbar :=
    ((((hasDerivAt_id xbar).mul hf3).add (hf2.const_mul h)).add
      (hf.hasDerivAt.const_mul h)).add_const h
  rw [hd.deriv, show h = xbar - xbar * f xbar by linarith]; ring

/-- Equivalent derivative bound for `-1 ≤ g'(xbar)` at the equilibrium `xbar > h > 0` when
`f'(xbar) ≤ 0`. -/
theorem ricker_diag_deriv_ge_neg_one_iff {f : ℝ → ℝ} {h xbar : ℝ} (hh : 0 < h)
    (hpos : 0 < f xbar) (hx0 : 0 ≤ xbar) (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hf : DifferentiableAt ℝ f xbar) (hderiv_le : deriv f xbar ≤ 0) :
    -1 ≤ deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ t)) xbar ↔
      |deriv f xbar| ≤ (2 * xbar - h) * (xbar ^ 2 - h * xbar + h ^ 2) /
        (xbar ^ 2 * (3 * xbar ^ 2 - 3 * h * xbar + h ^ 2)) := by
  obtain ⟨hx_gt, hfx, _, _⟩ := rickerOp_fixedPt_bounds hh hpos hx0 hfix
  have hx_pos : 0 < xbar := hh.trans hx_gt
  have hq_pos : 0 < 3 * xbar ^ 2 - 3 * h * xbar + h ^ 2 := by nlinarith
  rw [ricker_diag_deriv_eq hfix hf, abs_of_nonpos hderiv_le, hfx,
    le_div_iff₀ (mul_pos (sq_pos_of_pos hx_pos) hq_pos)]
  set E := 1 + (1 - h / xbar) ^ 3 +
    (xbar * deriv f xbar) * ((1 - h / xbar) ^ 2 + (1 - h / xbar) + 1)
  have hiden : E * xbar ^ 3 = (2 * xbar - h) * (xbar ^ 2 - h * xbar + h ^ 2) -
      (-deriv f xbar) * (xbar ^ 2 * (3 * xbar ^ 2 - 3 * h * xbar + h ^ 2)) := by
    dsimp [E]; field_simp [hx_pos.ne']; ring
  have hx3_pos : 0 < xbar ^ 3 := pow_pos hx_pos 3
  refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
  · have : 0 ≤ E * xbar ^ 3 := mul_nonneg (by dsimp [E]; linarith) hx3_pos.le; linarith
  · have : 0 ≤ E := nonneg_of_mul_nonneg_left (by linarith) hx3_pos; dsimp [E] at this; linarith

/-- When `a₂ < -a₀³` (with `a₀ = f(xbar) > 0` and `a₂ = xbar * f'(xbar)`), the `m = 2` `ℓ¹`
norm `‖V₂‖₁` equals `-g'(xbar)`, so `‖V₂‖₁ ≤ 1 ↔ -1 ≤ g'(xbar)`. -/
theorem ricker_l1Norm_V2_le_one_iff_diag_deriv_ge_neg_one {f : ℝ → ℝ} {h xbar : ℝ}
    (hpos : 0 < f xbar) (hfix : Dynamics.IsScalarFixedPt (rickerOp f h) xbar)
    (hf : DifferentiableAt ℝ f xbar) (hcase : xbar * deriv f xbar < -(f xbar) ^ 3) :
    let a₀ := f xbar
    let a₂ := xbar * deriv f xbar
    |a₀ ^ 3 + a₂| + a₀ * (1 + a₀) * |a₂| ≤ 1 ↔
      -1 ≤ deriv (fun t : ℝ ↦ Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ t)) xbar := by
  intro a₀ a₂
  rw [ricker_diag_deriv_eq hfix hf, abs_of_neg (by linarith : a₀ ^ 3 + a₂ < 0),
    abs_of_neg (by linarith [pow_pos hpos 3] : a₂ < 0)]
  exact ⟨fun hc ↦ by linarith, fun hc ↦ by linarith⟩

/-! ### 6. Joint non-vacuity witness for global attractivity -/

/-- Joint non-vacuity witness for the global attractivity theorem: the genuine exponential
Ricker model `f(t) = exp(-t) / 2` with stocking `h = 1` satisfies every standing and local
hypothesis (including `t * f t → 0`, the `rickerQ` lower bound, and the absence of 2-cycles
of `g(x) = F₂(x, x, x)` via a uniform contraction bound `|g'(t)| ≤ 7/8` on `[0, ∞)`), so
its unique nonnegative equilibrium is globally attracting for all nonnegative orbits. -/
theorem ricker_globalAttractor_witness :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t) / 2
    let h : ℝ := 1
    (0 < h) ∧ (∀ t ≥ 0, DifferentiableAt ℝ f t) ∧ (∀ t ≥ 0, 0 < f t) ∧
    (∀ t ≥ 0, deriv f t < 0) ∧ Tendsto (fun t ↦ t * f t) atTop (𝓝 0) ∧
    (∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x) ∧
    (∀ x ≥ 0, ∀ y ≥ 0,
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ x) = y →
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ y) = x → x = y) ∧
    (∃! xbar : ℝ, xbar ∈ Set.Ici (0 : ℝ) ∧ Dynamics.IsScalarFixedPt (rickerOp f h) xbar ∧
      ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (rickerOp f h) x → (∀ j ≤ 2, 0 ≤ x j) →
        (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar)) := by
  intro f h
  have hderiv (t : ℝ) : HasDerivAt f (-f t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg_one] using (hasDerivAt_neg t).exp
    simpa [f, neg_div] using h1.div_const 2
  have hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t := fun t _ ↦ (hderiv t).differentiableAt
  have hpos : ∀ t ≥ 0, 0 < f t := fun t _ ↦ half_pos (Real.exp_pos (-t))
  have hderiv_neg : ∀ t ≥ 0, deriv f t < 0 := fun t ht ↦ by
    rw [(hderiv t).deriv]; linarith [hpos t ht]
  have hlim : Tendsto (fun t ↦ t * f t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa [f, mul_div_assoc] using h1.div_const 2
  have hq : ∀ x ≥ 0, -(h / f 0) * (1 + 1 / f 0) < rickerQ f x := fun x hx ↦ by
    have hqx : rickerQ f x = x - 1 := by
      rw [rickerQ_apply, (hderiv x).deriv]; field_simp [(hpos x hx).ne']; ring
    rw [show f 0 = 1 / 2 by simp [f], hqx]; dsimp [h]; linarith
  have hno2 : ∀ x ≥ 0, ∀ y ≥ 0,
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ x) = y →
      Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ y) = x → x = y := by
    let g : ℝ → ℝ := fun t ↦ Dynamics.delayExpand (rickerOp f h) 2 (fun _ ↦ t)
    have hg_eq (t : ℝ) : g t = t * (f t) ^ 3 + (f t) ^ 2 + f t + 1 := by
      change Dynamics.delayExpand (rickerOp f 1) 2 (fun _ ↦ t) = _
      rw [delayExpand_rickerOp_two]; ring
    have hg_deriv (t : ℝ) :
        HasDerivAt g ((f t) ^ 3 * (1 - 3 * t) - 2 * (f t) ^ 2 - f t) t := by
      rw [show g = fun s ↦ s * (f s) ^ 3 + (f s) ^ 2 + f s + 1 from funext hg_eq]
      have hd3 : HasDerivAt (fun s ↦ (f s) ^ 3) (3 * (f t) ^ 2 * (-f t)) t := by
        simpa using (hderiv t).fun_pow 3
      have hd2 : HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * (-f t)) t := by
        simpa using (hderiv t).fun_pow 2
      have hsum : HasDerivAt (fun s ↦ s * (f s) ^ 3 + (f s) ^ 2 + f s + 1)
          (((1 * (f t) ^ 3 + t * (3 * (f t) ^ 2 * (-f t))) + 2 * f t * (-f t)) + (-f t)) t :=
        ((((hasDerivAt_id t).fun_mul hd3).fun_add hd2).fun_add (hderiv t)).add_const 1
      convert hsum using 1; ring
    have hg_bound (t : ℝ) (ht : 0 ≤ t) :
        |(f t) ^ 3 * (1 - 3 * t) - 2 * (f t) ^ 2 - f t| ≤ 7 / 8 := by
      set u := f t; have hu_pos : 0 < u := hpos t ht
      have hu_le : u ≤ 1 / 2 := by
        dsimp [u, f]; linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
      have htu : t * u ≤ 1 / 2 - u := by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp t] : 1 + t ≤ Real.exp t) (Real.exp_pos (-t)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; dsimp [u, f]; linarith
      have hneg : u ^ 3 * (1 - 3 * t) - 2 * u ^ 2 - u ≤ 0 := by
        nlinarith [mul_nonneg ht (pow_nonneg hu_pos.le 3)]
      have h3tu : 3 * t * u ^ 3 ≤ (3 / 2) * u ^ 2 - 3 * u ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right htu (sq_nonneg u)]
      have hgap : (1 / 8 : ℝ) ≤ 1 - (u + (7 / 2) * u ^ 2 - 4 * u ^ 3) := by
        have hfac : 1 - (u + (7 / 2) * u ^ 2 - 4 * u ^ 3) - 1 / 8 =
            (1 / 2 - u) * (3 / 4 + (3 / 2) * u + (1 - 4 * u ^ 2)) := by ring
        nlinarith [show 0 ≤ 3 / 4 + (3 / 2) * u + (1 - 4 * u ^ 2) by nlinarith]
      rw [abs_of_nonpos hneg]; linarith
    intro x hx y hy hgx hgy; by_contra hne
    have hlip (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : |g b - g a| ≤ (7 / 8) * (b - a) := by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hab
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
      have hab_pos : 0 < b - a := sub_pos.mpr hab
      exact (div_le_iff₀ hab_pos).mp (by
        rw [← abs_of_pos hab_pos, ← abs_div, ← hslope]; exact hg_bound c (ha.trans hc.1.le))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hlip x y hx hlt
      rw [show g y - g x = x - y by linarith, abs_of_neg (by linarith)] at h1; linarith
    · have h1 := hlip y x hy hgt
      rw [show g x - g y = y - x by linarith, abs_of_neg (by linarith)] at h1; linarith
  exact ⟨by norm_num, hdiff, hpos, hderiv_neg, hlim, hq, hno2,
    existsUnique_fixedPt_and_ricker_globalAttractor (by norm_num) hdiff hpos hderiv_neg hlim hq
      hno2⟩
end RickerGlobalStability

end Papers.arxiv_2505_11372
