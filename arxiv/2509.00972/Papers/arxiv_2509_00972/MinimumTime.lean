module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2509_00972.SurrogateHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Time Cruise Optimization and Closed-Form Constant-Wind Zermelo Formula

This module formalizes the minimum-time specialization of the surrogate cruise optimal control
problem and the closed-form constant-wind Zermelo trajectory from Jafarimoghaddam, Soler, and
Cerezo-Magaña (`arXiv:2509.00972`), proved under standard Lean axioms.

## Main declarations

- `minTimeHamiltonian`, `minTimeQ`, `minTimeSwitchingFunction`,
  `minTimeHamiltonian_eq_surrogateHamiltonian`, `minTimeHamiltonian_eq_mul_Q`: reduced
  minimum-time Hamiltonian, ground-speed projection `Q`, and switching function `λ_x / cos χ`.
- `abs_proj_le_norm`, `minTimeQ_pos_of_norm_lt`, `switchingFunction_neg_of_minTimeHamiltonian`,
  `hasDerivAt_minTimeHamiltonian_speed`, `minTimeHamiltonian_minimized_at_vmax`,
  `minTimeOptimalSpeed_eq_vmax`: subsonic-wind positivity of `minTimeQ`, negativity of the
  switching function, and unique global bang-bang optimality of `vmax`.
- `minTimeHamiltonian_erratum_eq60_counterexample`: counterexample for the stray tangent term.
- `constWindOptHeading`, `constWindOptTime`, `constWindOptHeading_trig_relation`,
  `constWind_exact_trajectory_and_optTime`, `constWind_time_optimal_off_finset`,
  `constWind_time_optimal`: closed-form Zermelo heading and arrival time under constant subsonic
  wind, exact reachability, and global time-optimality among admissible trajectories.
- `constWind_trig_identity_yf_neg_counterexample`, `constWind_negative_yf_counterexample`,
  `constWind_xf_zero_collapse`: boundary counterexamples for `0 < yf` and `xf ≠ 0`.
- `cruise_minTime_witness`: physical cruise non-vacuity witness.
-/

public section

namespace Papers.arxiv_2509_00972

open Filter MeasureTheory Set

/-! ### Minimum-Time Hamiltonian and Bang-Bang Optimal Airspeed -/

/-- Reduced Pontryagin Hamiltonian for the minimum-time cruise problem at wind vector `W`,
x-costate `lamX`, airspeed `v`, and heading angle `χ`, with `λ_y = λ_x * tan χ`. -/
noncomputable def minTimeHamiltonian (W : EuclideanSpace ℝ (Fin 2)) (lamX v χ : ℝ) : ℝ :=
  lamX * (v * Real.cos χ + W 0) + (lamX * Real.tan χ) * (v * Real.sin χ + W 1)

/-- Definitional unfolding of `minTimeHamiltonian`. -/
theorem minTimeHamiltonian_def (W : EuclideanSpace ℝ (Fin 2)) :
    minTimeHamiltonian W = fun lamX v χ ↦
      lamX * (v * Real.cos χ + W 0) + (lamX * Real.tan χ) * (v * Real.sin χ + W 1) := by rfl

/-- Pointwise evaluation of `minTimeHamiltonian`. -/
@[simp]
theorem minTimeHamiltonian_apply (W : EuclideanSpace ℝ (Fin 2)) (lamX v χ : ℝ) :
    minTimeHamiltonian W lamX v χ =
      lamX * (v * Real.cos χ + W 0) + (lamX * Real.tan χ) * (v * Real.sin χ + W 1) := by rfl

/-- When `λ_y = tan χ * λ_x`, `λ_m = 0` (mass decoupled), and `g = 0` (zero spatial penalty),
`surrogateHamiltonian` reduces to `minTimeHamiltonian`. -/
theorem minTimeHamiltonian_eq_surrogateHamiltonian
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ : ℝ}
    (hlam1 : lam 1 = Real.tan χ * lam 0) (hlam2 : lam 2 = 0) (hg : g (statePos X) = 0) :
    surrogateHamiltonian W D Cs g X lam (v, χ) =
      minTimeHamiltonian (W (statePos X)) (lam 0) v χ := by
  rw [surrogateHamiltonian_eq, hlam1, hlam2, hg, minTimeHamiltonian_apply]; ring

/-- Ground-speed projection factor `Q = v + W_x cos χ + W_y sin χ` along heading `χ`. -/
noncomputable def minTimeQ (W : EuclideanSpace ℝ (Fin 2)) (v χ : ℝ) : ℝ :=
  v + W 0 * Real.cos χ + W 1 * Real.sin χ

/-- Definitional unfolding of `minTimeQ`. -/
theorem minTimeQ_def (W : EuclideanSpace ℝ (Fin 2)) :
    minTimeQ W = fun v χ ↦ v + W 0 * Real.cos χ + W 1 * Real.sin χ := by rfl

/-- Pointwise evaluation of `minTimeQ`. -/
@[simp]
theorem minTimeQ_apply (W : EuclideanSpace ℝ (Fin 2)) (v χ : ℝ) :
    minTimeQ W v χ = v + W 0 * Real.cos χ + W 1 * Real.sin χ := by rfl

/-- Airspeed switching function `S = λ_x / cos χ` for the minimum-time Hamiltonian. -/
noncomputable def minTimeSwitchingFunction (lamX χ : ℝ) : ℝ :=
  lamX / Real.cos χ

/-- Definitional unfolding of `minTimeSwitchingFunction`. -/
theorem minTimeSwitchingFunction_def :
    minTimeSwitchingFunction = fun lamX χ ↦ lamX / Real.cos χ := by rfl

/-- Pointwise evaluation of `minTimeSwitchingFunction`. -/
@[simp]
theorem minTimeSwitchingFunction_apply (lamX χ : ℝ) :
    minTimeSwitchingFunction lamX χ = lamX / Real.cos χ := by rfl

/-- Factorization of `minTimeHamiltonian` as `(λ_x / cos χ) * Q` whenever `cos χ ≠ 0`. -/
theorem minTimeHamiltonian_eq_mul_Q {W : EuclideanSpace ℝ (Fin 2)} {lamX v χ : ℝ}
    (hcos : Real.cos χ ≠ 0) :
    minTimeHamiltonian W lamX v χ = (lamX / Real.cos χ) * minTimeQ W v χ := by
  rw [minTimeHamiltonian_apply, minTimeQ_apply, Real.tan_eq_sin_div_cos]
  have hpyth := Real.sin_sq_add_cos_sq χ
  field_simp [hcos]
  calc
    lamX * (Real.cos χ * (v * Real.cos χ + W 0) + Real.sin χ * (v * Real.sin χ + W 1))
      = lamX * (v * (Real.sin χ ^ 2 + Real.cos χ ^ 2) +
          (W 0 * Real.cos χ + W 1 * Real.sin χ)) := by ring
    _ = lamX * (v + Real.cos χ * W 0 + Real.sin χ * W 1) := by rw [hpyth]; ring

/-- Cauchy–Schwarz bound for the projection of a planar wind vector onto a unit heading vector:
`|W_x cos χ + W_y sin χ| ≤ ‖W‖`. -/
theorem abs_proj_le_norm (W : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    |W 0 * Real.cos χ + W 1 * Real.sin χ| ≤ ‖W‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos χ, Real.sin χ]
  have he_norm_sq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e, Real.norm_eq_abs, sq_abs]
  have he_norm : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
  have hinner : inner ℝ W e = W 0 * Real.cos χ + W 1 * Real.sin χ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e, mul_comm]
  calc
    |W 0 * Real.cos χ + W 1 * Real.sin χ| = |inner ℝ W e| := by rw [hinner]
    _ ≤ ‖W‖ * ‖e‖ := abs_real_inner_le_norm W e
    _ = ‖W‖ := by rw [he_norm, mul_one]

/-- Under subsonic wind `‖W‖ < v`, the ground-speed projection `minTimeQ W v χ` is strictly
positive. -/
theorem minTimeQ_pos_of_norm_lt {W : EuclideanSpace ℝ (Fin 2)} {v χ : ℝ} (hW : ‖W‖ < v) :
    0 < minTimeQ W v χ := by
  rw [minTimeQ_apply]; linarith [(abs_lt.mp ((abs_proj_le_norm W χ).trans_lt hW)).1]

/-- For positive time cost `c_t > 0` and subsonic wind `‖W‖ < v`, the transversality relation
`H = -c_t` forces the switching function `λ_x / cos χ` to be strictly negative. -/
theorem switchingFunction_neg_of_minTimeHamiltonian
    {W : EuclideanSpace ℝ (Fin 2)} {lamX v χ ct : ℝ}
    (hcos : Real.cos χ ≠ 0) (hct : 0 < ct) (hW : ‖W‖ < v)
    (hH : minTimeHamiltonian W lamX v χ = -ct) :
    lamX / Real.cos χ < 0 := by
  have hQ : 0 < minTimeQ W v χ := minTimeQ_pos_of_norm_lt hW
  have hmul : (lamX / Real.cos χ) * minTimeQ W v χ = -ct := by
    rw [← minTimeHamiltonian_eq_mul_Q hcos, hH]
  by_contra hnonneg; push Not at hnonneg
  have hprod : 0 ≤ (lamX / Real.cos χ) * minTimeQ W v χ := mul_nonneg hnonneg hQ.le
  linarith

/-- The airspeed derivative of `minTimeHamiltonian` equals `λ_x / cos χ`. -/
theorem hasDerivAt_minTimeHamiltonian_speed
    (W : EuclideanSpace ℝ (Fin 2)) (lamX v χ : ℝ) (hcos : Real.cos χ ≠ 0) :
    HasDerivAt (fun u ↦ minTimeHamiltonian W lamX u χ) (lamX / Real.cos χ) v := by
  have hfun : (fun u ↦ minTimeHamiltonian W lamX u χ) =
      fun u ↦ (lamX / Real.cos χ) * minTimeQ W u χ := by
    funext u; exact minTimeHamiltonian_eq_mul_Q hcos
  have hQ : HasDerivAt (fun u ↦ minTimeQ W u χ) 1 v := by
    have hfunQ : (fun u ↦ minTimeQ W u χ) =
        fun u ↦ u + (W 0 * Real.cos χ + W 1 * Real.sin χ) := by
      funext u; rw [minTimeQ_apply]; ring
    rw [hfunQ]; simpa using (hasDerivAt_id' v).add_const (W 0 * Real.cos χ + W 1 * Real.sin χ)
  rw [hfun]; convert hQ.const_mul (lamX / Real.cos χ) using 1; ring

/-- Bang-bang optimal speed theorem for the minimum-time Hamiltonian: whenever `cos χ ≠ 0`,
`0 < c_t`, `v_min ≤ v_max`, `‖W‖ < v`, and `H(v, χ) = -c_t`, the switching function is strictly
negative and `v_max` is the unique global minimizer of `u ↦ minTimeHamiltonian W λ_x u χ` on
`[v_min, v_max]`. -/
theorem minTimeHamiltonian_minimized_at_vmax
    {W : EuclideanSpace ℝ (Fin 2)} {lamX v χ ct vmin vmax : ℝ}
    (hcos : Real.cos χ ≠ 0) (hct : 0 < ct) (hvbound : vmin ≤ vmax)
    (hW : ‖W‖ < v) (hH : minTimeHamiltonian W lamX v χ = -ct) :
    lamX / Real.cos χ < 0 ∧
      vmax ∈ Set.Icc vmin vmax ∧
      (∀ u ∈ Set.Icc vmin vmax,
        minTimeHamiltonian W lamX vmax χ ≤ minTimeHamiltonian W lamX u χ) ∧
      (∀ u ∈ Set.Icc vmin vmax, u < vmax →
        minTimeHamiltonian W lamX vmax χ < minTimeHamiltonian W lamX u χ) ∧
      (∀ u ∈ Set.Icc vmin vmax,
        (∀ w ∈ Set.Icc vmin vmax,
          minTimeHamiltonian W lamX u χ ≤ minTimeHamiltonian W lamX w χ) → u = vmax) := by
  have hS : lamX / Real.cos χ < 0 := switchingFunction_neg_of_minTimeHamiltonian hcos hct hW hH
  have hvmax_mem : vmax ∈ Set.Icc vmin vmax := ⟨hvbound, le_rfl⟩
  have hle : ∀ u ∈ Set.Icc vmin vmax,
      minTimeHamiltonian W lamX vmax χ ≤ minTimeHamiltonian W lamX u χ := by
    intro u hu
    rw [minTimeHamiltonian_eq_mul_Q hcos, minTimeHamiltonian_eq_mul_Q hcos]
    have hQdiff : minTimeQ W u χ ≤ minTimeQ W vmax χ := by
      simp only [minTimeQ_apply]; linarith [hu.2]
    nlinarith
  have hlt : ∀ u ∈ Set.Icc vmin vmax, u < vmax →
      minTimeHamiltonian W lamX vmax χ < minTimeHamiltonian W lamX u χ := by
    intro u _ hu_lt
    rw [minTimeHamiltonian_eq_mul_Q hcos, minTimeHamiltonian_eq_mul_Q hcos]
    have hQdiff : 0 < minTimeQ W vmax χ - minTimeQ W u χ := by
      simp only [minTimeQ_apply]; linarith
    have hmul : (lamX / Real.cos χ) * (minTimeQ W vmax χ - minTimeQ W u χ) < 0 :=
      mul_neg_of_neg_of_pos hS hQdiff
    linarith
  refine ⟨hS, hvmax_mem, hle, hlt, fun u hu hmin ↦ ?_⟩
  by_contra hne
  have hstrict := hlt u hu (lt_of_le_of_ne hu.2 hne)
  have hw := hmin vmax hvmax_mem
  linarith

/-- Trajectory-level consequence on `[0, t_f]`: any admissible speed profile
`v(t) ∈ [v_min, v_max]` satisfying subsonic wind `‖W(x(t))‖ < v(t)`, Hamiltonian transversality
`H = -c_t` (`c_t > 0`), and pointwise Hamiltonian minimization equals `v_max` on `[0, t_f]`. -/
theorem minTimeOptimalSpeed_eq_vmax
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {pos : ℝ → EuclideanSpace ℝ (Fin 2)} {lamX v χ : ℝ → ℝ}
    {tf ct vmin vmax : ℝ} (hct : 0 < ct)
    (hcos : ∀ t ∈ Icc 0 tf, Real.cos (χ t) ≠ 0)
    (hW : ∀ t ∈ Icc 0 tf, ‖W (pos t)‖ < v t)
    (hH : ∀ t ∈ Icc 0 tf, minTimeHamiltonian (W (pos t)) (lamX t) (v t) (χ t) = -ct)
    (hv_mem : ∀ t ∈ Icc 0 tf, v t ∈ Set.Icc vmin vmax)
    (hmin : ∀ t ∈ Icc 0 tf, ∀ w ∈ Set.Icc vmin vmax,
      minTimeHamiltonian (W (pos t)) (lamX t) (v t) (χ t) ≤
        minTimeHamiltonian (W (pos t)) (lamX t) w (χ t)) :
    ∀ t ∈ Icc 0 tf, v t = vmax := fun t ht ↦
  (minTimeHamiltonian_minimized_at_vmax
    (hcos t ht) hct ((hv_mem t ht).1.trans (hv_mem t ht).2) (hW t ht) (hH t ht)).2.2.2.2
    (v t) (hv_mem t ht) (hmin t ht)

/-- Counterexample showing that adding the stray `+ λ_x * tan χ` term appearing in the expanded
Hamiltonian display produces a distinct expression from `minTimeHamiltonian` and from the
factorization `(λ_x / cos χ) * Q`. -/
theorem minTimeHamiltonian_erratum_eq60_counterexample :
    let W : EuclideanSpace ℝ (Fin 2) := 0
    let lamX : ℝ := 1; let v : ℝ := 1; let χ : ℝ := Real.pi / 4
    let printedDisplay : ℝ :=
      lamX * (v * Real.cos χ + W 0) + lamX * Real.tan χ +
        (lamX * Real.tan χ) * (v * Real.sin χ + W 1)
    printedDisplay = minTimeHamiltonian W lamX v χ + 1 ∧
      printedDisplay ≠ minTimeHamiltonian W lamX v χ ∧
      printedDisplay ≠ (lamX / Real.cos χ) * minTimeQ W v χ := by
  dsimp only
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hdiff :
      1 * (1 * Real.cos (Real.pi / 4) + (0 : EuclideanSpace ℝ (Fin 2)) 0) +
          1 * Real.tan (Real.pi / 4) + (1 * Real.tan (Real.pi / 4)) *
            (1 * Real.sin (Real.pi / 4) + (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        minTimeHamiltonian 0 1 1 (Real.pi / 4) + 1 := by
    rw [minTimeHamiltonian_apply, Real.tan_pi_div_four]; ring
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hdiff]; norm_num
  · rw [hdiff, ← minTimeHamiltonian_eq_mul_Q hcos]; norm_num

/-! ### Constant-Wind Closed-Form Optimal Heading, Time, and Global Optimality -/

/-- Closed-form optimal heading angle `χ₀ = -arctan(x_f / y_f) + arccos(A / (v_max * B))` for
minimum-time flight in a constant wind field `(W_x, W_y)` to `(x_f, y_f)` with `y_f > 0`. -/
noncomputable def constWindOptHeading (xf yf Wx Wy vmax : ℝ) : ℝ :=
  -Real.arctan (xf / yf) +
    Real.arccos ((xf * Wy - yf * Wx) / (vmax * Real.sqrt (xf ^ 2 + yf ^ 2)))

/-- Definitional unfolding of `constWindOptHeading`. -/
theorem constWindOptHeading_def :
    constWindOptHeading = fun xf yf Wx Wy vmax ↦
      -Real.arctan (xf / yf) +
        Real.arccos ((xf * Wy - yf * Wx) / (vmax * Real.sqrt (xf ^ 2 + yf ^ 2))) := by rfl

/-- Pointwise evaluation of `constWindOptHeading`. -/
@[simp]
theorem constWindOptHeading_apply (xf yf Wx Wy vmax : ℝ) :
    constWindOptHeading xf yf Wx Wy vmax =
      -Real.arctan (xf / yf) +
        Real.arccos ((xf * Wy - yf * Wx) / (vmax * Real.sqrt (xf ^ 2 + yf ^ 2))) := by rfl

/-- Closed-form optimal arrival time `t_f* = x_f / (v_max * cos χ₀ + W_x)` for constant-wind
minimum-time flight to `(x_f, y_f)`. -/
noncomputable def constWindOptTime (xf yf Wx Wy vmax : ℝ) : ℝ :=
  xf / (vmax * Real.cos (constWindOptHeading xf yf Wx Wy vmax) + Wx)

/-- Definitional unfolding of `constWindOptTime`. -/
theorem constWindOptTime_def :
    constWindOptTime = fun xf yf Wx Wy vmax ↦
      xf / (vmax * Real.cos (constWindOptHeading xf yf Wx Wy vmax) + Wx) := by rfl

/-- Pointwise evaluation of `constWindOptTime`. -/
@[simp]
theorem constWindOptTime_apply (xf yf Wx Wy vmax : ℝ) :
    constWindOptTime xf yf Wx Wy vmax =
      xf / (vmax * Real.cos (constWindOptHeading xf yf Wx Wy vmax) + Wx) := by rfl

private theorem cos_sin_arctan_div_of_pos {xf yf : ℝ} (hyf : 0 < yf) :
    let B := Real.sqrt (xf ^ 2 + yf ^ 2); let φ := Real.arctan (xf / yf)
    0 < B ∧ Real.cos φ = yf / B ∧ Real.sin φ = xf / B := by
  dsimp only
  have hB_pos : 0 < Real.sqrt (xf ^ 2 + yf ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad : 1 + (xf / yf) ^ 2 = (xf ^ 2 + yf ^ 2) / yf ^ 2 := by field_simp [hyf.ne']; ring
  have hsqrt : Real.sqrt (1 + (xf / yf) ^ 2) = Real.sqrt (xf ^ 2 + yf ^ 2) / yf := by
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hyf.le]
  refine ⟨hB_pos, ?_, ?_⟩
  · rw [Real.cos_arctan, hsqrt]; field_simp [hyf.ne', hB_pos.ne']
  · rw [Real.sin_arctan, hsqrt]; field_simp [hyf.ne', hB_pos.ne']

/-- Trigonometric, collinearity, and forward-velocity identities for `constWindOptHeading`
under `0 < y_f` and subsonic wind `‖(W_x, W_y)‖ < v_max`. -/
theorem constWindOptHeading_trig_relation {xf yf Wx Wy vmax : ℝ}
    (hyf : 0 < yf) (hW : ‖WithLp.toLp 2 ![Wx, Wy]‖ < vmax) :
    let χ₀ := constWindOptHeading xf yf Wx Wy vmax
    |(xf * Wy - yf * Wx) / (vmax * Real.sqrt (xf ^ 2 + yf ^ 2))| < 1 ∧
      yf * Real.cos χ₀ - xf * Real.sin χ₀ = (xf * Wy - yf * Wx) / vmax ∧
      yf * (vmax * Real.cos χ₀ + Wx) = xf * (vmax * Real.sin χ₀ + Wy) ∧
      0 < vmax * Real.sin χ₀ + Wy ∧
      0 < vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀ := by
  dsimp only
  let W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Wx, Wy]
  have hvmax : 0 < vmax := lt_of_le_of_lt (norm_nonneg W) hW
  have hW_sq : Wx ^ 2 + Wy ^ 2 < vmax ^ 2 := by
    have hnorm_sq : ‖W‖ ^ 2 = Wx ^ 2 + Wy ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [W, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg W]) hW
  obtain ⟨hB_pos, hcosφ, hsinφ⟩ := cos_sin_arctan_div_of_pos hyf
  set B := Real.sqrt (xf ^ 2 + yf ^ 2); set φ := Real.arctan (xf / yf)
  set A := xf * Wy - yf * Wx; set C := xf * Wx + yf * Wy
  set u := A / (vmax * B); set θ := Real.arccos u
  set χ₀ := constWindOptHeading xf yf Wx Wy vmax
  have hB_sq : B ^ 2 = xf ^ 2 + yf ^ 2 := Real.sq_sqrt (by positivity)
  have hvB_pos : 0 < vmax * B := mul_pos hvmax hB_pos
  have hlag : A ^ 2 + C ^ 2 < (vmax * B) ^ 2 := by
    have h1 : A ^ 2 + C ^ 2 = B ^ 2 * (Wx ^ 2 + Wy ^ 2) := by rw [hB_sq]; ring
    rw [h1, mul_pow, mul_comm (vmax ^ 2)]
    exact mul_lt_mul_of_pos_left hW_sq (sq_pos_of_pos hB_pos)
  have hA_sq_lt : A ^ 2 < (vmax * B) ^ 2 := by nlinarith [sq_nonneg C]
  have hAbs_u : |u| < 1 := by
    rw [abs_div, abs_of_pos hvB_pos, div_lt_one hvB_pos]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hA_sq_lt hvB_pos.le)
  have hu_mem := abs_lt.mp hAbs_u
  have hcosθ : Real.cos θ = u := Real.cos_arccos hu_mem.1.le hu_mem.2.le
  have hχ_eq : χ₀ = θ - φ := by simp only [χ₀, constWindOptHeading_apply, φ, θ, u, A, B]; ring
  have hy : yf = B * Real.cos φ := by rw [hcosφ]; field_simp [hB_pos.ne']
  have hx : xf = B * Real.sin φ := by rw [hsinφ]; field_simp [hB_pos.ne']
  have hcross : yf * Real.cos χ₀ - xf * Real.sin χ₀ = A / vmax := by
    rw [hy, hx, hχ_eq, Real.cos_sub, Real.sin_sub]
    have htrig : (B * Real.cos φ) * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) -
        (B * Real.sin φ) * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) =
        B * Real.cos θ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    rw [htrig, Real.cos_sq_add_sin_sq, mul_one, hcosθ]
    dsimp only [u]; field_simp [hB_pos.ne', hvmax.ne']
  have hcollinear : yf * (vmax * Real.cos χ₀ + Wx) = xf * (vmax * Real.sin χ₀ + Wy) := by
    have hmul : vmax * (yf * Real.cos χ₀ - xf * Real.sin χ₀) = A := by
      rw [hcross]; field_simp [hvmax.ne']
    dsimp only [A] at hmul; linarith
  have hdot_alg : xf * Real.cos χ₀ + yf * Real.sin χ₀ = B * Real.sin θ := by
    rw [hy, hx, hχ_eq, Real.cos_sub, Real.sin_sub]
    have htrig : (B * Real.sin φ) * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) +
        (B * Real.cos φ) * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) =
        B * Real.sin θ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    rw [htrig, Real.sin_sq_add_cos_sq, mul_one]
  have hvBsin_gt : |C| < vmax * B * Real.sin θ := by
    have h1sub : 1 - u ^ 2 = ((vmax * B) ^ 2 - A ^ 2) / (vmax * B) ^ 2 := by
      dsimp only [u]; field_simp [hvB_pos.ne']
    have hsin_eq : Real.sin θ = Real.sqrt ((vmax * B) ^ 2 - A ^ 2) / (vmax * B) := by
      rw [Real.sin_arccos u, h1sub, Real.sqrt_div (by linarith), Real.sqrt_sq hvB_pos.le]
    rw [hsin_eq, mul_div_cancel₀ _ hvB_pos.ne', ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg C) (by linarith)
  have hdot_pos : 0 < xf * (vmax * Real.cos χ₀ + Wx) + yf * (vmax * Real.sin χ₀ + Wy) := by
    have heq : xf * (vmax * Real.cos χ₀ + Wx) + yf * (vmax * Real.sin χ₀ + Wy) =
        vmax * (xf * Real.cos χ₀ + yf * Real.sin χ₀) + C := by dsimp only [C]; ring
    rw [heq, hdot_alg, ← mul_assoc]; linarith [(abs_lt.mp hvBsin_gt).1]
  have hvy_pos : 0 < vmax * Real.sin χ₀ + Wy := by
    have hy_dot := mul_pos hyf hdot_pos
    have hfactor : yf * (xf * (vmax * Real.cos χ₀ + Wx) + yf * (vmax * Real.sin χ₀ + Wy)) =
        (xf ^ 2 + yf ^ 2) * (vmax * Real.sin χ₀ + Wy) := by
      calc yf * (xf * (vmax * Real.cos χ₀ + Wx) + yf * (vmax * Real.sin χ₀ + Wy))
          = xf * (yf * (vmax * Real.cos χ₀ + Wx)) + yf ^ 2 * (vmax * Real.sin χ₀ + Wy) := by
              ring
        _ = (xf ^ 2 + yf ^ 2) * (vmax * Real.sin χ₀ + Wy) := by rw [hcollinear]; ring
    rw [hfactor] at hy_dot; nlinarith [sq_pos_of_pos hyf]
  exact ⟨hAbs_u, hcross, hcollinear, hvy_pos,
    by simpa [minTimeQ_apply, W] using minTimeQ_pos_of_norm_lt (χ := χ₀) hW⟩

/-- Closed-form constant-heading trajectory theorem: for `x_f ≠ 0`, `0 < y_f`, and subsonic
constant wind `‖(W_x, W_y)‖ < v_max`, `constWindOptTime` is strictly positive,
`v_max cos χ₀ + W_x ≠ 0`, and the constant-heading, maximum-speed trajectory satisfies the state
ODEs and reaches `(x_f, y_f)` from `(0, 0)` at `t_f*`. -/
theorem constWind_exact_trajectory_and_optTime {xf yf Wx Wy vmax : ℝ}
    (hxf : xf ≠ 0) (hyf : 0 < yf) (hW : ‖WithLp.toLp 2 ![Wx, Wy]‖ < vmax) :
    let χ₀ := constWindOptHeading xf yf Wx Wy vmax
    let tfStar := constWindOptTime xf yf Wx Wy vmax
    let x : ℝ → ℝ := fun t ↦ (vmax * Real.cos χ₀ + Wx) * t
    let y : ℝ → ℝ := fun t ↦ (vmax * Real.sin χ₀ + Wy) * t
    (vmax * Real.cos χ₀ + Wx ≠ 0) ∧ (0 < vmax * Real.sin χ₀ + Wy) ∧ (0 < tfStar) ∧
      (x 0 = 0 ∧ y 0 = 0) ∧ (x tfStar = xf ∧ y tfStar = yf) ∧
      ((∀ t, HasDerivAt x (vmax * Real.cos χ₀ + Wx) t) ∧
        (∀ t, HasDerivAt y (vmax * Real.sin χ₀ + Wy) t)) := by
  dsimp only
  obtain ⟨_, _, hcollinear, hvy_pos, _⟩ := constWindOptHeading_trig_relation (xf := xf) hyf hW
  set χ₀ := constWindOptHeading xf yf Wx Wy vmax
  set tfStar := constWindOptTime xf yf Wx Wy vmax
  have hvx_ne : vmax * Real.cos χ₀ + Wx ≠ 0 := by
    intro hvx0; rw [hvx0, mul_zero] at hcollinear
    exact (mul_ne_zero hxf hvy_pos.ne') hcollinear.symm
  have htf_eq_y : tfStar = yf / (vmax * Real.sin χ₀ + Wy) := by
    simp only [tfStar, constWindOptTime_apply]
    rw [div_eq_div_iff hvx_ne hvy_pos.ne']; exact hcollinear.symm
  have hx_end : (vmax * Real.cos χ₀ + Wx) * tfStar = xf := by
    simp only [tfStar, constWindOptTime_apply]; exact mul_div_cancel₀ xf hvx_ne
  have hy_end : (vmax * Real.sin χ₀ + Wy) * tfStar = yf := by
    rw [htf_eq_y]; exact mul_div_cancel₀ yf hvy_pos.ne'
  refine ⟨hvx_ne, hvy_pos, by rw [htf_eq_y]; exact div_pos hyf hvy_pos,
    ⟨mul_zero _, mul_zero _⟩, ⟨hx_end, hy_end⟩,
    ⟨fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (vmax * Real.cos χ₀ + Wx),
      fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (vmax * Real.sin χ₀ + Wy)⟩⟩

/-- Global minimum-time optimality of `constWindOptTime` among all piecewise-`C¹` trajectories
(differentiable off a finite breakpoint set `F`) starting at `(0, 0)`, reaching `(x_f, y_f)` at
`t_f ≥ 0`, with integrable velocity and bounded speed `|v(t)| ≤ v_max`. -/
theorem constWind_time_optimal_off_finset
    {xf yf Wx Wy vmax tf : ℝ} {x y v χ : ℝ → ℝ} {F : Finset ℝ}
    (htf : 0 ≤ tf) (hxf : xf ≠ 0) (hyf : 0 < yf) (hW : ‖WithLp.toLp 2 ![Wx, Wy]‖ < vmax)
    (hx_cont : ContinuousOn x (Icc 0 tf)) (hy_cont : ContinuousOn y (Icc 0 tf))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxf_end : x tf = xf) (hyf_end : y tf = yf)
    (hdx : ∀ t ∈ Ioo 0 tf \ (F : Set ℝ), HasDerivAt x (v t * Real.cos (χ t) + Wx) t)
    (hdy : ∀ t ∈ Ioo 0 tf \ (F : Set ℝ), HasDerivAt y (v t * Real.sin (χ t) + Wy) t)
    (hintx : IntervalIntegrable (fun t ↦ v t * Real.cos (χ t) + Wx) volume 0 tf)
    (hinty : IntervalIntegrable (fun t ↦ v t * Real.sin (χ t) + Wy) volume 0 tf)
    (hv : ∀ t ∈ Icc 0 tf, |v t| ≤ vmax) :
    constWindOptTime xf yf Wx Wy vmax ≤ tf := by
  set χ₀ := constWindOptHeading xf yf Wx Wy vmax
  set tfStar := constWindOptTime xf yf Wx Wy vmax
  obtain ⟨_, _, _, _, hQ_pos⟩ := constWindOptHeading_trig_relation (xf := xf) hyf hW
  obtain ⟨_, _, _, _, ⟨hx_star_end, hy_star_end⟩, _⟩ :=
    constWind_exact_trajectory_and_optTime hxf hyf hW
  dsimp only at hx_star_end hy_star_end
  let φ : ℝ → ℝ := fun t ↦ Real.cos χ₀ * x t + Real.sin χ₀ * y t
  let φ' : ℝ → ℝ := fun t ↦
    Real.cos χ₀ * (v t * Real.cos (χ t) + Wx) + Real.sin χ₀ * (v t * Real.sin (χ t) + Wy)
  have hφ_cont : ContinuousOn φ (uIcc 0 tf) := by
    rw [uIcc_of_le htf]
    exact (hx_cont.const_smul (Real.cos χ₀)).add (hy_cont.const_smul (Real.sin χ₀))
  have hφ_deriv : ∀ t ∈ Ioo (min 0 tf) (max 0 tf) \ (F : Set ℝ), HasDerivAt φ (φ' t) t := by
    intro t ht; rw [min_eq_left htf, max_eq_right htf] at ht
    exact ((hdx t ht).const_mul (Real.cos χ₀)).add ((hdy t ht).const_mul (Real.sin χ₀))
  have hφ_int : IntervalIntegrable φ' volume 0 tf :=
    (hintx.const_mul (Real.cos χ₀)).add (hinty.const_mul (Real.sin χ₀))
  have hftc : ∫ t in (0 : ℝ)..tf, φ' t = φ tf - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hφ_cont hφ_deriv hφ_int
  have hφ_diff : φ tf - φ 0 = Real.cos χ₀ * xf + Real.sin χ₀ * yf := by
    simp only [φ, hx0, hy0, hxf_end, hyf_end, mul_zero, add_zero, sub_zero]
  have hxy : Real.cos χ₀ * xf + Real.sin χ₀ * yf =
      Real.cos χ₀ * ((vmax * Real.cos χ₀ + Wx) * tfStar) +
        Real.sin χ₀ * ((vmax * Real.sin χ₀ + Wy) * tfStar) := by
    rw [hx_star_end, hy_star_end]
  have hproj_star : Real.cos χ₀ * xf + Real.sin χ₀ * yf =
      (vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀) * tfStar := by
    rw [hxy]
    calc Real.cos χ₀ * ((vmax * Real.cos χ₀ + Wx) * tfStar) +
            Real.sin χ₀ * ((vmax * Real.sin χ₀ + Wy) * tfStar)
        = (vmax * (Real.sin χ₀ ^ 2 + Real.cos χ₀ ^ 2) + Wx * Real.cos χ₀ + Wy * Real.sin χ₀) *
            tfStar := by ring
      _ = (vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀) * tfStar := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
  have hpt_le : ∀ t ∈ Icc 0 tf, φ' t ≤ vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀ := by
    intro t ht
    have hcos_sub : φ' t =
        v t * Real.cos (χ t - χ₀) + (Wx * Real.cos χ₀ + Wy * Real.sin χ₀) := by
      dsimp only [φ']; rw [Real.cos_sub]; ring
    have hle_abs : v t * Real.cos (χ t - χ₀) ≤ vmax := by
      calc v t * Real.cos (χ t - χ₀) ≤ |v t * Real.cos (χ t - χ₀)| := le_abs_self _
        _ = |v t| * |Real.cos (χ t - χ₀)| := abs_mul _ _
        _ ≤ vmax * 1 := mul_le_mul (hv t ht) (Real.abs_cos_le_one _) (abs_nonneg _)
            (le_trans (abs_nonneg _) (hv t ht))
        _ = vmax := mul_one _
    rw [hcos_sub]; linarith
  have hint_le := intervalIntegral.integral_mono_on htf hφ_int intervalIntegrable_const hpt_le
  have hconst_int : ∫ _t in (0 : ℝ)..tf, (vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀) =
      (vmax + Wx * Real.cos χ₀ + Wy * Real.sin χ₀) * tf := by simp [smul_eq_mul]; ring
  rw [hftc, hφ_diff, hproj_star, hconst_int] at hint_le
  exact le_of_mul_le_mul_left hint_le hQ_pos

/-- Global minimum-time optimality of `constWindOptTime` for everywhere-differentiable
trajectories on `[0, t_f]`. -/
theorem constWind_time_optimal
    {xf yf Wx Wy vmax tf : ℝ} {x y v χ : ℝ → ℝ}
    (htf : 0 ≤ tf) (hxf : xf ≠ 0) (hyf : 0 < yf) (hW : ‖WithLp.toLp 2 ![Wx, Wy]‖ < vmax)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxf_end : x tf = xf) (hyf_end : y tf = yf)
    (hdx : ∀ t ∈ Icc 0 tf, HasDerivAt x (v t * Real.cos (χ t) + Wx) t)
    (hdy : ∀ t ∈ Icc 0 tf, HasDerivAt y (v t * Real.sin (χ t) + Wy) t)
    (hintx : IntervalIntegrable (fun t ↦ v t * Real.cos (χ t) + Wx) volume 0 tf)
    (hinty : IntervalIntegrable (fun t ↦ v t * Real.sin (χ t) + Wy) volume 0 tf)
    (hv : ∀ t ∈ Icc 0 tf, |v t| ≤ vmax) :
    constWindOptTime xf yf Wx Wy vmax ≤ tf :=
  constWind_time_optimal_off_finset (F := ∅) htf hxf hyf hW
    (fun t ht ↦ (hdx t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdy t ht).continuousAt.continuousWithinAt)
    hx0 hy0 hxf_end hyf_end (fun t ht ↦ hdx t (Ioo_subset_Icc_self ht.1))
    (fun t ht ↦ hdy t (Ioo_subset_Icc_self ht.1)) hintx hinty hv

private theorem one_div_cos_three_pi_div_four :
    1 / Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 := by
  have hcos : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_pi_div_four]; ring
  rw [hcos]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt2]; nlinarith

/-- Counterexample showing that for `y_f < 0`, the trigonometric identity
`y_f cos χ - x_f sin χ = √(x_f² + y_f²) cos(χ + arctan(x_f / y_f))` fails by a sign flip. -/
theorem constWind_trig_identity_yf_neg_counterexample :
    let xf : ℝ := 1; let yf : ℝ := -1; let χ : ℝ := 0
    yf * Real.cos χ - xf * Real.sin χ = -1 ∧
      Real.sqrt (xf ^ 2 + yf ^ 2) * Real.cos (χ + Real.arctan (xf / yf)) = 1 := by
  dsimp only; refine ⟨by norm_num, ?_⟩
  rw [show (1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 2 by norm_num, show (1 : ℝ) / -1 = -1 by norm_num,
    zero_add, Real.arctan_neg, Real.arctan_one, Real.cos_neg, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- Counterexample showing why `0 < y_f` is necessary for the closed-form formula: at
`(x_f, y_f) = (1, -1)` in still air (`W = 0, v_max = 1`), `constWindOptTime` gives `-√2 < 0`. -/
theorem constWind_negative_yf_counterexample :
    constWindOptTime 1 (-1) 0 0 1 = -Real.sqrt 2 ∧ constWindOptTime 1 (-1) 0 0 1 < 0 := by
  have hχ : constWindOptHeading 1 (-1) 0 0 1 = 3 * Real.pi / 4 := by
    simp only [constWindOptHeading_apply]
    norm_num [Real.arctan_neg, Real.arctan_one, Real.arccos_zero]; ring
  have hval : constWindOptTime 1 (-1) 0 0 1 = -Real.sqrt 2 := by
    rw [constWindOptTime_apply, hχ, one_mul, add_zero]
    exact one_div_cos_three_pi_div_four
  exact ⟨hval, by rw [hval]; exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))⟩

/-- Boundary degeneracy at `x_f = 0` and northwest-quadrant remark: for `(x_f, y_f) = (0, 1)`,
`constWindOptTime` collapses to `0` (`0 / 0`), whereas for `(x_f, y_f) = (-1, 1)` the optimal
heading `3π/4` lies outside `[-π/2, π/2]` yet yields the exact positive time `√2`. -/
theorem constWind_xf_zero_collapse :
    constWindOptTime 0 1 0 0 1 = 0 ∧
      constWindOptHeading (-1) 1 0 0 1 = 3 * Real.pi / 4 ∧
      Real.pi / 2 < constWindOptHeading (-1) 1 0 0 1 ∧
      constWindOptTime (-1) 1 0 0 1 = Real.sqrt 2 := by
  have hχ : constWindOptHeading (-1) 1 0 0 1 = 3 * Real.pi / 4 := by
    simp only [constWindOptHeading_apply]
    norm_num [Real.arctan_neg, Real.arctan_one, Real.arccos_zero]; ring
  have ht : constWindOptTime (-1) 1 0 0 1 = Real.sqrt 2 := by
    rw [constWindOptTime_apply, hχ, one_mul, add_zero, neg_div, one_div_cos_three_pi_div_four,
      neg_neg]
  refine ⟨by simp [constWindOptTime_apply], hχ, ?_, ht⟩
  rw [hχ]; linarith [Real.pi_pos]

/-! ### Intended-Domain Physical Cruise Non-Vacuity Witness -/

/-- Intended-domain physical cruise witness instantiating both the bang-bang speed theorem and
the constant-wind closed-form optimal trajectory theorem at `(x_f, y_f) = (1000, 1000)`,
`W = (20, 10)`, `v_min = 180`, `v_max = 250`, and `c_t = 1`. -/
theorem cruise_minTime_witness :
    let xf : ℝ := 1000; let yf : ℝ := 1000; let Wx : ℝ := 20; let Wy : ℝ := 10
    let vmin : ℝ := 180; let vmax : ℝ := 250; let ct : ℝ := 1
    let W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Wx, Wy]
    let χ₀ := constWindOptHeading xf yf Wx Wy vmax
    let tfStar := constWindOptTime xf yf Wx Wy vmax
    let lamX := -(Real.cos χ₀) / minTimeQ W vmax χ₀
    ‖W‖ < vmax ∧ 0 < tfStar ∧
      ((vmax * Real.cos χ₀ + Wx) * tfStar = xf ∧
        (vmax * Real.sin χ₀ + Wy) * tfStar = yf) ∧
      Real.cos χ₀ ≠ 0 ∧ minTimeHamiltonian W lamX vmax χ₀ = -ct ∧ lamX / Real.cos χ₀ < 0 ∧
      (∀ u ∈ Set.Icc vmin vmax, u < vmax →
        minTimeHamiltonian W lamX vmax χ₀ < minTimeHamiltonian W lamX u χ₀) ∧
      (∀ u ∈ Set.Icc vmin vmax, (∀ w ∈ Set.Icc vmin vmax,
        minTimeHamiltonian W lamX u χ₀ ≤ minTimeHamiltonian W lamX w χ₀) → u = vmax) := by
  dsimp only
  set W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(20 : ℝ), 10]
  have hW_norm_sq : ‖W‖ ^ 2 = 500 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [W]; norm_num
  have hW_lt : ‖W‖ < (250 : ℝ) := by nlinarith [norm_nonneg W]
  set χ₀ := constWindOptHeading 1000 1000 20 10 250
  obtain ⟨_, hcross, _, _, _⟩ := constWindOptHeading_trig_relation (xf := 1000) (yf := 1000)
    (Wx := 20) (Wy := 10) (vmax := 250) (by norm_num) hW_lt
  obtain ⟨_, _, htf_pos, _, ⟨hx_end, hy_end⟩, _⟩ := constWind_exact_trajectory_and_optTime
    (xf := 1000) (yf := 1000) (Wx := 20) (Wy := 10) (vmax := 250)
    (by norm_num) (by norm_num) hW_lt
  have hcos_ne : Real.cos χ₀ ≠ 0 := by
    intro hcos0
    have hsin : Real.sin χ₀ = 1 / 25 := by dsimp only [χ₀] at hcross hcos0; linarith
    nlinarith [Real.sin_sq_add_cos_sq χ₀]
  have hQ_pos : 0 < minTimeQ W 250 χ₀ := minTimeQ_pos_of_norm_lt hW_lt
  set lamX := -(Real.cos χ₀) / minTimeQ W 250 χ₀
  have hH_eq : minTimeHamiltonian W lamX 250 χ₀ = -1 := by
    rw [minTimeHamiltonian_eq_mul_Q hcos_ne]; dsimp only [lamX]
    field_simp [hcos_ne, hQ_pos.ne']
  obtain ⟨hS, _, _, hlt, huniq⟩ := minTimeHamiltonian_minimized_at_vmax
    (vmin := 180) (vmax := 250) (ct := 1) hcos_ne (by norm_num) (by norm_num) hW_lt hH_eq
  exact ⟨hW_lt, htf_pos, ⟨hx_end, hy_end⟩, hcos_ne, hH_eq, hS, hlt, huniq⟩

end Papers.arxiv_2509_00972
