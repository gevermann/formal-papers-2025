module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_02992.GoverningEquations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elevation Dynamics, Terrain-Dependent Finish Times, and Steep-Descent Speed Reversal

Formalizes under standard Lean axioms Appendix C ("Elevation", `cycling_project.tex` lines
828–866) of J. Chico-Vázquez and I. M. Griffiths, *A mathematical model for optimal breakaways in
cycling: balancing energy expenditure and crash risk* (`arXiv:2507.02992v1`):

1. **Gravity-to-drag parameter and elevated ODEs**: `gravityParam`, benchmark `35 < γ < 45`,
   small-slope `O(1)` bound, `IsDimElevatedRiderTrajectory`, `IsElevatedPelotonTrajectory`,
   `IsElevatedRiderTrajectory`, reductions, and rescaling equivalence recovering `γ`.
2. **Peloton completion time and energy**: `dimlessEnergy (fun _ ↦ 1) t_p = t_p`, strict delay
   `1 < t_p` uphill, strict speedup `t_p < 1` downhill, and explicit constant-grade trajectory and
   benchmark finish-time witnesses.
3. **Course steepness and quasi-steady speed**: `courseSteepness` (`θ = arctan(h')`), unique
   positive speed solving `C_d v^3 + s v = P` for every real `s`, and comparative statics.
4. **Lurking-power clamping and speed reversal**: `unclampedLurkingPower`, `clampedLurkingPower`,
   zero-power clamping on steep descents, `elevatedCritSlope`, and benchmark verification.

## Main declarations

* `Papers.arxiv_2507_02992.gravityParam`,
  `Papers.arxiv_2507_02992.gravityParam_benchmark_approx`,
  `Papers.arxiv_2507_02992.gravityTerm_small_slope_benchmark` — dimensionless gravity-to-drag
  ratio `γ`, benchmark bounds `35 < γ < 45`, and small-slope force bound.
* `Papers.arxiv_2507_02992.IsDimElevatedRiderTrajectory`,
  `Papers.arxiv_2507_02992.IsElevatedPelotonTrajectory`,
  `Papers.arxiv_2507_02992.IsElevatedRiderTrajectory`,
  `Papers.arxiv_2507_02992.isDimElevatedRiderTrajectory_rescaled_iff` — dimensional and
  dimensionless elevated equations of motion and exact rescaling equivalence.
* `Papers.arxiv_2507_02992.inertial_elevated_nonzero_accel_ne_zero`,
  `Papers.arxiv_2507_02992.isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero`,
  `Papers.arxiv_2507_02992.elevated_inertial_rhs_nonzero_benchmark` — non-vanishing inertial
  force balance under nonzero acceleration and concrete smooth accelerated benchmark witness.
* `Papers.arxiv_2507_02992.elevated_peloton_energy_eq_finishTime`,
  `Papers.arxiv_2507_02992.elevated_peloton_finishTime_gt_one_of_uphill`,
  `Papers.arxiv_2507_02992.elevated_peloton_finishTime_lt_one_of_downhill`,
  `Papers.arxiv_2507_02992.isElevatedPelotonTrajectory_const_grade`,
  `Papers.arxiv_2507_02992.elevated_peloton_finishTime_benchmark_witness` — terrain-dependent
  peloton completion energy, uphill/downhill finish-time bounds, and constructive witnesses.
* `Papers.arxiv_2507_02992.courseSteepness`,
  `Papers.arxiv_2507_02992.quasiSteadyElevatedSpeed`,
  `Papers.arxiv_2507_02992.isElevatedPelotonTrajectory_quasiSteady_eq`,
  `Papers.arxiv_2507_02992.isElevatedRiderTrajectory_quasiSteady_eq`,
  `Papers.arxiv_2507_02992.elevated_speed_prose_benchmark_discrepancy` — road inclination,
  unique positive quasi-steady speed, trajectory characterizations, and benchmark speed witness.
* `Papers.arxiv_2507_02992.unclampedLurkingPower`,
  `Papers.arxiv_2507_02992.clampedLurkingPower`,
  `Papers.arxiv_2507_02992.elevatedCritSlope`,
  `Papers.arxiv_2507_02992.elevated_peloton_lt_solo_of_nonneg_slope`,
  `Papers.arxiv_2507_02992.elevated_solo_lt_peloton_of_steep_descent`,
  `Papers.arxiv_2507_02992.elevation_paper_benchmark` — clamped lurking power, critical descent
  slope, solo-vs-peloton speed reversal, and benchmark verification.

## Source correspondence

* `cycling_project.tex`, Appendix C (lines 832–845): eqs. (49)–(51) (`eq. (49)` peloton ODE at
  line 834, `eq. (50)` for `γ` at line 838, `eq. (51)` individual rider ODE at line 842),
  `gravityParam`, `elevated_peloton_energy_eq_finishTime`, undulating finish-time bounds,
  `isElevatedPelotonTrajectory_const_grade`, `elevated_peloton_finishTime_benchmark_witness`, and
  `elevated_inertial_rhs_nonzero_benchmark`.
* `cycling_project.tex`, Appendix C (lines 846–865): `courseSteepness`,
  `quasiSteadyElevatedSpeed`, `clampedLurkingPower`, `elevated_peloton_lt_solo_of_nonneg_slope`,
  `elevated_solo_lt_peloton_of_steep_descent`, `elevation_paper_benchmark` (fig. 9), and
  `elevated_speed_prose_benchmark_discrepancy` (line 856).

## Formalization Notes

1. **Trailing `= 0` in printed inertial ODEs (`cycling_project.tex`, Appendix C, eqs. (49) and
   (51), lines 834 & 842)**: both printed equations append `= 0` to `ε a = rhs` and
   `ε m_i a = rhs`, whereas `rhs ≠ 0` whenever `ε > 0`, `m > 0`, and `dv/dt ≠ 0`
   (`inertial_elevated_nonzero_accel_ne_zero`,
   `isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero`, and concrete benchmark witness
   `elevated_inertial_rhs_nonzero_benchmark`).
2. **Pre-attack and post-attack speed prose slip (`cycling_project.tex`, Appendix C, line 856)**:
   the prose writes `v_i = 1` before and `v_i = P_a` after the breakaway, whereas on variable
   terrain the peloton speed solves `v_p^3 + γ sin(θ(x)) v_p = 1`
   (`isElevatedPelotonTrajectory_quasiSteady_eq`) and post-attack solo speed is
   `quasiSteadyElevatedSpeed C_{d,1} (m_i γ sin(θ(x))) P_a`
   (`isElevatedRiderTrajectory_quasiSteady_eq`, with concrete benchmark counterexample
   `elevated_speed_prose_benchmark_discrepancy`).
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Gravity-to-Drag Ratio and Elevated Equations of Motion -/

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_two_thirds_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  rw [show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Dimensionless gravity-to-drag ratio `2^{1/3} ⟨m̂⟩ g / (P̂_p^{2/3} (⟨Ĉ_d⟩ ρ A)^{1/3})`. -/
noncomputable def gravityParam (mAvg g pPelotonHat cDragAvg rho area : ℝ) : ℝ :=
  2 ^ ((1 : ℝ) / 3) * mAvg * g /
    (pPelotonHat ^ ((2 : ℝ) / 3) * (cDragAvg * rho * area) ^ ((1 : ℝ) / 3))

/-- Definitional unfolding of `gravityParam`. -/
theorem gravityParam_def (mAvg g pPelotonHat cDragAvg rho area : ℝ) :
    gravityParam mAvg g pPelotonHat cDragAvg rho area = 2 ^ ((1 : ℝ) / 3) * mAvg * g /
      (pPelotonHat ^ ((2 : ℝ) / 3) * (cDragAvg * rho * area) ^ ((1 : ℝ) / 3)) := by rfl

/-- Strict positivity of `gravityParam` for positive physical parameters. -/
theorem gravityParam_pos {mAvg g pPelotonHat cDragAvg rho area : ℝ} (hm : 0 < mAvg) (hg : 0 < g)
    (hp : 0 < pPelotonHat) (hc : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area) :
    0 < gravityParam mAvg g pPelotonHat cDragAvg rho area := by rw [gravityParam]; positivity

/-- Rationalized cube identity for `gravityParam` under nonnegative denominators. -/
theorem gravityParam_cubed {mAvg g pPelotonHat cDragAvg rho area : ℝ}
    (hp : 0 ≤ pPelotonHat) (hc : 0 ≤ cDragAvg) (hrho : 0 ≤ rho) (harea : 0 ≤ area) :
    gravityParam mAvg g pPelotonHat cDragAvg rho area ^ 3 =
      2 * (mAvg * g) ^ 3 / (pPelotonHat ^ 2 * (cDragAvg * rho * area)) := by
  rw [gravityParam]; simp only [div_pow, mul_pow]
  rw [rpow_one_third_cubed (by norm_num), rpow_two_thirds_cubed hp,
    rpow_one_third_cubed (mul_nonneg (mul_nonneg hc hrho) harea)]; ring

/-- Benchmark approximation (`⟨m̂⟩ = 70`, `g = 9.81`, `P̂_p = 150`, `⟨Ĉ_d⟩ = 1`, `ρ = 1.225`,
`A = 0.4`): `35 < γ < 45`. -/
theorem gravityParam_benchmark_approx :
    35 < gravityParam 70 (981 / 100) 150 1 (1225 / 1000) (4 / 10) ∧
      gravityParam 70 (981 / 100) 150 1 (1225 / 1000) (4 / 10) < 45 := by
  set gam := gravityParam 70 (981 / 100) 150 1 (1225 / 1000) (4 / 10)
  have hgam_pos : 0 < gam := gravityParam_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hcube : gam ^ 3 =
      2 * ((70 : ℝ) * (981 / 100)) ^ 3 / (150 ^ 2 * (1 * (1225 / 1000) * (4 / 10))) :=
    gravityParam_cubed (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hgam_pos.le (by rw [hcube]; norm_num),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hcube]; norm_num)⟩

private lemma abs_gravityTerm_le_abs_steepness {gamma : ℝ} (hgamma : 0 ≤ gamma) (theta : ℝ) :
    |gamma * Real.sin theta| ≤ gamma * |theta| := by
  rw [abs_mul, abs_of_nonneg hgamma]; exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hgamma

/-- Benchmark small-slope gravity force bound: `|θ| ≤ 0.1` keeps `|γ sin θ| < 9 / 2`. -/
theorem gravityTerm_small_slope_benchmark {theta : ℝ} (htheta : |theta| ≤ 1 / 10) :
    |gravityParam 70 (981 / 100) 150 1 (1225 / 1000) (4 / 10) * Real.sin theta| < 9 / 2 := by
  have hgam := gravityParam_benchmark_approx
  have h1 := abs_gravityTerm_le_abs_steepness (by linarith :
    0 ≤ gravityParam 70 (981 / 100) 150 1 (1225 / 1000) (4 / 10)) theta
  nlinarith [h1, hgam.2]

/-- Dimensional elevated trajectory predicate with inclination `thetaHat(x̂)` on `s`. -/
def IsDimElevatedRiderTrajectory (m rho area cDrag g : ℝ) (thetaHat P x v : ℝ → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
    m * a = P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2 -
      m * g * Real.sin (thetaHat (x t))

/-- Definitional equality for `IsDimElevatedRiderTrajectory`. -/
theorem isDimElevatedRiderTrajectory_def (m rho area cDrag g : ℝ) (thetaHat P x v : ℝ → ℝ)
    (s : Set ℝ) : IsDimElevatedRiderTrajectory m rho area cDrag g thetaHat P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧ m * a =
        P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2 -
          m * g * Real.sin (thetaHat (x t))) := by rfl

/-- Logical unfolding equivalence for `IsDimElevatedRiderTrajectory`. -/
theorem isDimElevatedRiderTrajectory_iff (m rho area cDrag g : ℝ) (thetaHat P x v : ℝ → ℝ)
    (s : Set ℝ) : IsDimElevatedRiderTrajectory m rho area cDrag g thetaHat P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧ m * a =
        P t * (v t)⁻¹ - (1 / 2) * cDrag * rho * area * (v t) ^ 2 -
          m * g * Real.sin (thetaHat (x t)) := by rfl

/-- Flat-terrain reduction of `IsDimElevatedRiderTrajectory` to `IsDimRiderTrajectory`. -/
theorem isDimElevatedRiderTrajectory_flat_iff (m rho area cDrag g : ℝ) (P x v : ℝ → ℝ)
    (s : Set ℝ) : IsDimElevatedRiderTrajectory m rho area cDrag g (fun _ ↦ 0) P x v s ↔
      IsDimRiderTrajectory m rho area cDrag P x v s := by
  rw [isDimElevatedRiderTrajectory_iff, isDimRiderTrajectory_iff]
  simp only [Real.sin_zero, mul_zero, sub_zero]

/-- Dimensionless elevated-terrain trajectory predicate for the peloton head on `s`. -/
def IsElevatedPelotonTrajectory (eps gamma : ℝ) (theta P x v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
    eps * a = P t * (v t)⁻¹ - (v t) ^ 2 - gamma * Real.sin (theta (x t))

/-- Definitional equality for `IsElevatedPelotonTrajectory`. -/
theorem isElevatedPelotonTrajectory_def (eps gamma : ℝ) (theta P x v : ℝ → ℝ) (s : Set ℝ) :
    IsElevatedPelotonTrajectory eps gamma theta P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
        eps * a = P t * (v t)⁻¹ - (v t) ^ 2 - gamma * Real.sin (theta (x t))) := by rfl

/-- Logical unfolding equivalence for `IsElevatedPelotonTrajectory`. -/
theorem isElevatedPelotonTrajectory_iff (eps gamma : ℝ) (theta P x v : ℝ → ℝ) (s : Set ℝ) :
    IsElevatedPelotonTrajectory eps gamma theta P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
        eps * a = P t * (v t)⁻¹ - (v t) ^ 2 - gamma * Real.sin (theta (x t)) := by rfl

/-- Flat-terrain reduction of `IsElevatedPelotonTrajectory` to `IsDimlessPelotonTrajectory`. -/
theorem isElevatedPelotonTrajectory_flat_iff (eps gamma : ℝ) (P x v : ℝ → ℝ) (s : Set ℝ) :
    IsElevatedPelotonTrajectory eps gamma (fun _ ↦ 0) P x v s ↔
      IsDimlessPelotonTrajectory eps P x v s := by
  rw [isElevatedPelotonTrajectory_iff, isDimlessPelotonTrajectory_iff]
  simp only [Real.sin_zero, mul_zero, sub_zero]

/-- Dimensionless elevated-terrain trajectory predicate for an individual rider on `s`. -/
def IsElevatedRiderTrajectory (eps m cDrag gamma : ℝ) (theta P x v : ℝ → ℝ) (s : Set ℝ) :
    Prop :=
  ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
    eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2 - m * gamma * Real.sin (theta (x t))

/-- Definitional equality for `IsElevatedRiderTrajectory`. -/
theorem isElevatedRiderTrajectory_def (eps m cDrag gamma : ℝ) (theta P x v : ℝ → ℝ)
    (s : Set ℝ) : IsElevatedRiderTrajectory eps m cDrag gamma theta P x v s =
      (∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
        eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2 -
          m * gamma * Real.sin (theta (x t))) := by rfl

/-- Logical unfolding equivalence for `IsElevatedRiderTrajectory`. -/
theorem isElevatedRiderTrajectory_iff (eps m cDrag gamma : ℝ) (theta P x v : ℝ → ℝ)
    (s : Set ℝ) : IsElevatedRiderTrajectory eps m cDrag gamma theta P x v s ↔
      ∀ t ∈ s, 0 < v t ∧ HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧
        eps * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2 -
          m * gamma * Real.sin (theta (x t)) := by rfl

/-- At unit mass (`m = 1`) and unit drag (`cDrag = 1`), `IsElevatedRiderTrajectory` reduces
to `IsElevatedPelotonTrajectory`. -/
@[simp]
theorem isElevatedRiderTrajectory_one_one_iff (eps gamma : ℝ) (theta P x v : ℝ → ℝ)
    (s : Set ℝ) : IsElevatedRiderTrajectory eps 1 1 gamma theta P x v s ↔
      IsElevatedPelotonTrajectory eps gamma theta P x v s := by
  simp [IsElevatedRiderTrajectory, IsElevatedPelotonTrajectory]

/-- Flat-terrain reduction of `IsElevatedRiderTrajectory` to `IsDimlessRiderTrajectory`. -/
theorem isElevatedRiderTrajectory_flat_iff (eps m cDrag gamma : ℝ) (P x v : ℝ → ℝ)
    (s : Set ℝ) : IsElevatedRiderTrajectory eps m cDrag gamma (fun _ ↦ 0) P x v s ↔
      IsDimlessRiderTrajectory eps m cDrag P x v s := by
  rw [isElevatedRiderTrajectory_iff, isDimlessRiderTrajectory_iff]
  simp only [Real.sin_zero, mul_zero, sub_zero]

private lemma hasDerivAt_rescale_iff {f : ℝ → ℝ} {c T₀ f' t : ℝ} (hc : c ≠ 0) (hT : T₀ ≠ 0) :
    HasDerivAt (fun u ↦ c * f (u / T₀)) (c * f' / T₀) (T₀ * t) ↔ HasDerivAt f f' t := by
  constructor
  · intro hHat
    have hcomp := (hHat.comp t (by simpa using (hasDerivAt_id' t).const_mul T₀)).const_mul c⁻¹
    have hfun : (fun y ↦ c⁻¹ * ((fun u ↦ c * f (u / T₀)) ∘ fun τ ↦ T₀ * τ) y) = f := by
      ext τ; simp only [Function.comp_apply, mul_div_cancel_left₀ _ hT, inv_mul_cancel_left₀ hc]
    rwa [hfun, show c⁻¹ * (c * f' / T₀ * T₀) = f' by field_simp [hc, hT]] at hcomp
  · intro hf
    have hf' : HasDerivAt f f' ((T₀ * t) / T₀) := by rwa [mul_div_cancel_left₀ t hT]
    have hcomp := (hf'.comp (T₀ * t) (by simpa [one_div] using
      (hasDerivAt_id' (T₀ * t)).div_const T₀)).const_mul c
    rwa [show c * (f' * T₀⁻¹) = c * f' / T₀ by ring] at hcomp

private lemma forceScale_mul_gravityParam {mAvg cDragAvg rho area length pZeroAvg : ℝ}
    (g : ℝ) (hcDragAvg : 0 < cDragAvg) (hrho : 0 < rho)
    (harea : 0 < area) (hL : 0 < length) (hp0 : 0 < pZeroAvg) :
    ((1 / 2) * cDragAvg * rho * area * length ^ 2 /
        timeScale cDragAvg rho area length pZeroAvg ^ 2) *
        gravityParam mAvg g pZeroAvg cDragAvg rho area = mAvg * g := by
  set T₀ := timeScale cDragAvg rho area length pZeroAvg
  have hT₀_pos : 0 < T₀ := timeScale_pos hcDragAvg hrho harea hL hp0
  have hT₀_cube : T₀ ^ 3 = cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg) :=
    timeScale_cubed hcDragAvg.le hrho.le harea.le hL.le hp0
  set A := (1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2
  set B := pZeroAvg ^ ((2 : ℝ) / 3) * (cDragAvg * rho * area) ^ ((1 : ℝ) / 3) / 2 ^ ((1 : ℝ) / 3)
  have hAB_cube : A ^ 3 = B ^ 3 := by
    dsimp only [A, B]; simp only [div_pow, mul_pow]
    rw [rpow_two_thirds_cubed hp0.le, rpow_one_third_cubed (by positivity),
      rpow_one_third_cubed (by norm_num), show (T₀ ^ 2) ^ 3 = (T₀ ^ 3) ^ 2 by ring, hT₀_cube]
    field_simp [hcDragAvg.ne', hrho.ne', harea.ne', hL.ne', hp0.ne']
  have hAB : A = B := (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp hAB_cube
  rw [gravityParam, hAB]; have hB0 : B ≠ 0 := by positivity
  dsimp only [B] at hB0 ⊢; field_simp [hB0]

/-- Exact non-dimensionalization equivalence between `IsDimElevatedRiderTrajectory` on
`(fun t ↦ T_0 * t) '' s` and `IsElevatedRiderTrajectory` on `s`, recovering `gravityParam` when
`P̂_p = ⟨P̂(0)⟩`. -/
theorem isDimElevatedRiderTrajectory_rescaled_iff
    {mAvg cDragAvg rho area length pZeroAvg m cDrag : ℝ} (g : ℝ)
    (hcDragAvg : 0 < cDragAvg) (hrho : 0 < rho) (harea : 0 < area) (hL : 0 < length)
    (hp0 : 0 < pZeroAvg) (theta P x v : ℝ → ℝ) (s : Set ℝ) :
    let T₀ := timeScale cDragAvg rho area length pZeroAvg
    IsDimElevatedRiderTrajectory (mAvg * m) rho area (cDragAvg * cDrag) g
        (fun xHat ↦ theta (xHat / length)) (fun tHat ↦ pZeroAvg * P (tHat / T₀))
        (fun tHat ↦ length * x (tHat / T₀)) (fun tHat ↦ (length / T₀) * v (tHat / T₀))
        ((fun t ↦ T₀ * t) '' s) ↔
      IsElevatedRiderTrajectory (inertiaParam mAvg length cDragAvg rho area)
        m cDrag (gravityParam mAvg g pZeroAvg cDragAvg rho area) theta P x v s := by
  intro T₀
  have hT₀_pos : 0 < T₀ := timeScale_pos hcDragAvg hrho harea hL hp0
  have hT₀ : T₀ ≠ 0 := hT₀_pos.ne'
  have hLT₀ : length / T₀ ≠ 0 := (div_pos hL hT₀_pos).ne'
  have hT₀_cube : T₀ ^ 3 = cDragAvg * rho * area * length ^ 3 / (2 * pZeroAvg) :=
    timeScale_cubed hcDragAvg.le hrho.le harea.le hL.le hp0
  have hK_pos : 0 < (1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2 := by positivity
  have hp_coeff : pZeroAvg * T₀ / length =
      (1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2 := by
    have h1 : (pZeroAvg * T₀ / length) * (length * T₀ ^ 2) = pZeroAvg * T₀ ^ 3 := by
      field_simp [hL.ne']
    rw [hT₀_cube] at h1; field_simp [hL.ne', hT₀, hp0.ne'] at h1 ⊢; linarith
  have heps_coeff : mAvg * length / T₀ ^ 2 =
      ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
        inertiaParam mAvg length cDragAvg rho area := by
    rw [inertiaParam_def]; field_simp [hL.ne', hcDragAvg.ne', hrho.ne', harea.ne', hT₀]
  have hgam_coeff := forceScale_mul_gravityParam (mAvg := mAvg) g hcDragAvg hrho harea hL hp0
  have hode_equiv : ∀ t a, (mAvg * m) * ((length / T₀) * a / T₀) =
      (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ - (1 / 2) * (cDragAvg * cDrag) * rho * area *
        ((length / T₀) * v t) ^ 2 - (mAvg * m) * g * Real.sin (theta (length * x t / length)) ↔
      inertiaParam mAvg length cDragAvg rho area * m * a = P t * (v t)⁻¹ - cDrag * (v t) ^ 2 -
        m * gravityParam mAvg g pZeroAvg cDragAvg rho area * Real.sin (theta (x t)) := by
    intro t a
    have hlhs : (mAvg * m) * ((length / T₀) * a / T₀) =
        ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) *
          (inertiaParam mAvg length cDragAvg rho area * m * a) := by
      rw [show (mAvg * m) * ((length / T₀) * a / T₀) =
        (mAvg * length / T₀ ^ 2) * (m * a) by field_simp [hT₀], heps_coeff]; ring
    have hrhs : (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ -
          (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 -
          (mAvg * m) * g * Real.sin (theta (length * x t / length)) =
        ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) * (P t * (v t)⁻¹ -
          cDrag * (v t) ^ 2 - m * gravityParam mAvg g pZeroAvg cDragAvg rho area *
          Real.sin (theta (x t))) := by
      rw [mul_div_cancel_left₀ (x t) hL.ne', show (pZeroAvg * P t) * ((length / T₀) * v t)⁻¹ =
        (pZeroAvg * T₀ / length) * (P t * (v t)⁻¹) by field_simp [hL.ne', hT₀],
        show (1 / 2) * (cDragAvg * cDrag) * rho * area * ((length / T₀) * v t) ^ 2 =
          ((1 / 2) * cDragAvg * rho * area * length ^ 2 / T₀ ^ 2) * (cDrag * (v t) ^ 2) by
          field_simp [hT₀], show (mAvg * m) * g * Real.sin (theta (x t)) =
          (mAvg * g) * (m * Real.sin (theta (x t))) by ring, ← hgam_coeff, hp_coeff]; ring
    rw [hlhs, hrhs]; exact mul_right_inj' hK_pos.ne'
  simp only [IsDimElevatedRiderTrajectory, IsElevatedRiderTrajectory, Set.forall_mem_image]
  refine forall₂_congr fun t _ ↦ ?_
  have hv_iff : 0 < (length / T₀) * v ((T₀ * t) / T₀) ↔ 0 < v t := by
    rw [mul_div_cancel_left₀ t hT₀]; exact mul_pos_iff_of_pos_left (div_pos hL hT₀_pos)
  have hx_iff : HasDerivAt (fun tHat ↦ length * x (tHat / T₀))
      ((length / T₀) * v ((T₀ * t) / T₀)) (T₀ * t) ↔ HasDerivAt x (v t) t := by
    rw [mul_div_cancel_left₀ t hT₀, show (length / T₀) * v t = length * v t / T₀ by ring]
    exact hasDerivAt_rescale_iff hL.ne' hT₀
  refine and_congr hv_iff (and_congr hx_iff ⟨?_, ?_⟩)
  · rintro ⟨aHat, hvaHat, heqHat⟩
    have hval : (length / T₀) * (aHat * T₀ ^ 2 / length) / T₀ = aHat := by
      field_simp [hL.ne', hT₀]
    rw [mul_div_cancel_left₀ t hT₀] at heqHat
    exact ⟨aHat * T₀ ^ 2 / length, (hasDerivAt_rescale_iff hLT₀ hT₀).mp (by rwa [hval]),
      (hode_equiv t _).mp (by rwa [hval])⟩
  · rintro ⟨a, hva, heq⟩
    refine ⟨(length / T₀) * a / T₀, (hasDerivAt_rescale_iff hLT₀ hT₀).mpr hva, ?_⟩
    rw [mul_div_cancel_left₀ t hT₀]; exact (hode_equiv t a).mpr heq

/-- When `eps > 0`, `m > 0`, and `a ≠ 0`, `eps * m * a = rhs` forces `rhs ≠ 0`. -/
theorem inertial_elevated_nonzero_accel_ne_zero {eps m a rhs : ℝ}
    (heps : 0 < eps) (hm : 0 < m) (ha : a ≠ 0) (heq : eps * m * a = rhs) : rhs ≠ 0 := by
  rw [← heq]; exact mul_ne_zero (mul_ne_zero heps.ne' hm.ne') ha

/-- In an elevated rider trajectory with `eps > 0`, `m > 0`, and `a ≠ 0` at `t ∈ s`, the
power-drag-gravity force balance cannot vanish. -/
theorem isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero
    {eps m cDrag gamma : ℝ} {theta P x v : ℝ → ℝ} {s : Set ℝ} {t a : ℝ}
    (heps : 0 < eps) (hm : 0 < m)
    (htraj : IsElevatedRiderTrajectory eps m cDrag gamma theta P x v s)
    (ht : t ∈ s) (hva : HasDerivAt v a t) (ha : a ≠ 0) :
    P t * (v t)⁻¹ - cDrag * (v t) ^ 2 - m * gamma * Real.sin (theta (x t)) ≠ 0 := by
  rcases htraj t ht with ⟨_, _, a', hva', heq⟩
  rw [hva'.unique hva] at heq; exact inertial_elevated_nonzero_accel_ne_zero heps hm ha heq

/-! ### Peloton Completion Time and Energy on Undulating Terrain -/

/-- Under constant unit dimensionless peloton power, peloton energy equals completion time. -/
theorem elevated_peloton_energy_eq_finishTime (tPeloton : ℝ) :
    dimlessEnergy (fun _ ↦ 1) tPeloton = tPeloton := by rw [dimlessEnergy_const, one_mul]

private lemma peloton_finishTime_mvt {x v : ℝ → ℝ} {tPeloton : ℝ} (ht0 : 0 ≤ tPeloton)
    (hx0 : x 0 = 0) (hx1 : x tPeloton = 1)
    (hderiv : ∀ u ∈ Set.Icc 0 tPeloton, HasDerivAt x (v u) u) :
    0 < tPeloton ∧ ∃ c ∈ Set.Ioo 0 tPeloton, v c = 1 / tPeloton := by
  have ht_pos : 0 < tPeloton := ht0.lt_of_ne' fun h ↦ by subst h; linarith
  have hcont : ContinuousOn x (Set.Icc 0 tPeloton) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope x v ht_pos hcont
      (fun u hu ↦ hderiv u ⟨hu.1.le, hu.2.le⟩) with ⟨c, hc, hslope⟩
  rw [hx1, hx0, sub_zero, sub_zero] at hslope; exact ⟨ht_pos, c, hc, hslope⟩

/-- Strictly uphill delay: under `0 < gamma * sin(theta(x))`, a quasi-steady unit-power peloton
has `v u < 1` on `[0, tPeloton]` and `1 < tPeloton`. -/
theorem elevated_peloton_finishTime_gt_one_of_uphill
    {gamma tPeloton : ℝ} {theta x v : ℝ → ℝ} (ht0 : 0 ≤ tPeloton)
    (htraj : IsElevatedPelotonTrajectory 0 gamma theta (fun _ ↦ 1) x v (Set.Icc 0 tPeloton))
    (hx0 : x 0 = 0) (hx1 : x tPeloton = 1)
    (hup : ∀ u ∈ Set.Icc 0 tPeloton, 0 < gamma * Real.sin (theta (x u))) :
    (∀ u ∈ Set.Icc 0 tPeloton, v u < 1) ∧ 1 < tPeloton := by
  have hv_lt : ∀ u ∈ Set.Icc 0 tPeloton, v u < 1 := by
    intro u hu; rcases htraj u hu with ⟨hv_pos, _, a, _, heq⟩
    have hg := hup u hu; rw [zero_mul, one_mul] at heq
    have hmul := mul_lt_mul_of_pos_right (by linarith : (v u) ^ 2 < (v u)⁻¹) hv_pos
    rw [inv_mul_cancel₀ hv_pos.ne'] at hmul
    exact lt_of_pow_lt_pow_left₀ 3 zero_le_one
      (by nlinarith [show (v u) ^ 3 = (v u) ^ 2 * v u by ring])
  refine ⟨hv_lt, ?_⟩
  rcases peloton_finishTime_mvt ht0 hx0 hx1 (fun u hu ↦ (htraj u hu).2.1) with
    ⟨ht_pos, c, hc, hvc⟩
  have hvc_lt := hv_lt c ⟨hc.1.le, hc.2.le⟩; rw [hvc] at hvc_lt
  simpa only [div_one] using (one_div_lt ht_pos zero_lt_one).mp hvc_lt

/-- Strictly downhill speedup: under `gamma * sin(theta(x)) < 0`, a quasi-steady unit-power
peloton has `1 < v u` on `[0, tPeloton]` and `tPeloton < 1`. -/
theorem elevated_peloton_finishTime_lt_one_of_downhill
    {gamma tPeloton : ℝ} {theta x v : ℝ → ℝ} (ht0 : 0 ≤ tPeloton)
    (htraj : IsElevatedPelotonTrajectory 0 gamma theta (fun _ ↦ 1) x v (Set.Icc 0 tPeloton))
    (hx0 : x 0 = 0) (hx1 : x tPeloton = 1)
    (hdown : ∀ u ∈ Set.Icc 0 tPeloton, gamma * Real.sin (theta (x u)) < 0) :
    (∀ u ∈ Set.Icc 0 tPeloton, 1 < v u) ∧ tPeloton < 1 := by
  have hv_gt : ∀ u ∈ Set.Icc 0 tPeloton, 1 < v u := by
    intro u hu; rcases htraj u hu with ⟨hv_pos, _, a, _, heq⟩
    have hg := hdown u hu; rw [zero_mul, one_mul] at heq
    have hmul := mul_lt_mul_of_pos_right (by linarith : (v u)⁻¹ < (v u) ^ 2) hv_pos
    rw [inv_mul_cancel₀ hv_pos.ne'] at hmul
    exact lt_of_pow_lt_pow_left₀ 3 hv_pos.le
      (by nlinarith [show (v u) ^ 3 = (v u) ^ 2 * v u by ring])
  refine ⟨hv_gt, ?_⟩
  rcases peloton_finishTime_mvt ht0 hx0 hx1 (fun u hu ↦ (htraj u hu).2.1) with
    ⟨ht_pos, c, hc, hvc⟩
  have hvc_gt := hv_gt c ⟨hc.1.le, hc.2.le⟩; rw [hvc] at hvc_gt
  simpa only [div_one] using (lt_one_div zero_lt_one ht_pos).mp hvc_gt

/-! ### Course Steepness and Quasi-Steady Speed on Arbitrary Terrain -/

/-- Road inclination angle `θ(x) = arctan(h'(x))` from elevation derivative `hDeriv`. -/
noncomputable def courseSteepness (hDeriv : ℝ → ℝ) (x : ℝ) : ℝ := Real.arctan (hDeriv x)

/-- Definitional unfolding of `courseSteepness`. -/
theorem courseSteepness_def (hDeriv : ℝ → ℝ) (x : ℝ) :
    courseSteepness hDeriv x = Real.arctan (hDeriv x) := by rfl

/-- The inclination angle lies strictly inside `(-π / 2, π / 2)`. -/
theorem abs_courseSteepness_lt_pi_div_two (hDeriv : ℝ → ℝ) (x : ℝ) :
    |courseSteepness hDeriv x| < Real.pi / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (hDeriv x), Real.arctan_lt_pi_div_two (hDeriv x)⟩

/-- Exact sine formula `sin(θ(x)) = h'(x) / √(1 + h'(x)^2)`. -/
theorem sin_courseSteepness (hDeriv : ℝ → ℝ) (x : ℝ) :
    Real.sin (courseSteepness hDeriv x) = hDeriv x / Real.sqrt (1 + hDeriv x ^ 2) :=
  Real.sin_arctan (hDeriv x)

/-- Equivalence between polynomial and power-balance forms for `0 < v`. -/
theorem quasiSteadyElevatedBalance_iff {cDrag slopeForce p v : ℝ} (hv : 0 < v) :
    cDrag * v ^ 3 + slopeForce * v = p ↔ p * v⁻¹ - cDrag * v ^ 2 - slopeForce = 0 := by
  constructor
  · intro h; rw [← h]; field_simp [hv.ne']; ring
  · intro h
    have hv_mul : v * (p * v⁻¹ - cDrag * v ^ 2 - slopeForce) = 0 := by rw [h, mul_zero]
    field_simp [hv.ne'] at hv_mul; linarith

private lemma quasiSteady_factor_pos {cDrag slopeForce p v w : ℝ} (hc : 0 < cDrag) (hp : 0 < p)
    (hv : 0 < v) (hw : 0 < w) (hbal : cDrag * w ^ 3 + slopeForce * w = p) :
    0 < cDrag * (v ^ 2 + v * w + w ^ 2) + slopeForce := by
  have hmul : 0 < w * (cDrag * (v ^ 2 + v * w + w ^ 2) + slopeForce) := by
    rw [show w * (cDrag * (v ^ 2 + v * w + w ^ 2) + slopeForce) =
      cDrag * v * w * (v + w) + (cDrag * w ^ 3 + slopeForce * w) by ring, hbal]; positivity
  exact (mul_pos_iff_of_pos_left hw).mp hmul

/-- Unconditional existence and uniqueness of a positive quasi-steady speed solving
`cDrag * v^3 + slopeForce * v = p` for `cDrag > 0`, `p > 0`, and any `slopeForce : ℝ`. -/
theorem existsUnique_quasiSteadyElevatedSpeed {cDrag p : ℝ} (hc : 0 < cDrag) (hp : 0 < p)
    (slopeForce : ℝ) : ∃! v : ℝ, 0 < v ∧ cDrag * v ^ 3 + slopeForce * v = p := by
  let f : ℝ → ℝ := fun v ↦ cDrag * v ^ 3 + slopeForce * v
  let b : ℝ := 1 + p / cDrag + |slopeForce| / cDrag
  have hb_ge_one : 1 ≤ b := by
    have : 0 < p / cDrag := div_pos hp hc
    have : 0 ≤ |slopeForce| / cDrag := div_nonneg (abs_nonneg slopeForce) hc.le; linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 b) :=
    ((continuous_const.mul (continuous_pow 3)).add
      (continuous_const.mul continuous_id)).continuousOn
  have hf_b : p ≤ f b := by
    have hcb : p - slopeForce < cDrag * b := by
      have hmul : cDrag * b = cDrag + p + |slopeForce| := by dsimp only [b]; field_simp [hc.ne']
      linarith [neg_le_abs slopeForce]
    have hcb2 : cDrag * b ≤ cDrag * b ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
    have hquad_pos : 0 < cDrag * b ^ 2 + slopeForce := by linarith
    rw [show f b = b * (cDrag * b ^ 2 + slopeForce) by dsimp only [f]; ring]; nlinarith
  rcases intermediate_value_Icc (zero_le_one.trans hb_ge_one) hf_cont
      ⟨by dsimp only [f]; linarith, hf_b⟩ with ⟨v, hv_mem, hv_eq⟩
  have hv_pos : 0 < v := hv_mem.1.lt_of_ne' fun h ↦ by
    subst h; dsimp only [f] at hv_eq; linarith
  refine ⟨v, ⟨hv_pos, hv_eq⟩, fun w ⟨hw_pos, hw_eq⟩ ↦ ?_⟩
  have hdiff : (w - v) * (cDrag * (w ^ 2 + w * v + v ^ 2) + slopeForce) = 0 := by
    rw [show (w - v) * (cDrag * (w ^ 2 + w * v + v ^ 2) + slopeForce) = f w - f v by
      dsimp only [f]; ring]; dsimp only [f] at hv_eq ⊢; linarith
  have hq := quasiSteady_factor_pos hc hp hw_pos hv_pos hv_eq
  rcases mul_eq_zero.mp hdiff with hsub | hq0 <;> [linarith; exact absurd hq0 hq.ne']

/-- Unique positive quasi-steady speed solving `cDrag * v^3 + slopeForce * v = p` for `cDrag > 0`,
`p > 0`, and any real `slopeForce` (returning `0` outside `0 < cDrag ∧ 0 < p`). -/
noncomputable def quasiSteadyElevatedSpeed (cDrag slopeForce p : ℝ) : ℝ :=
  if h : 0 < cDrag ∧ 0 < p then
    Classical.choose (existsUnique_quasiSteadyElevatedSpeed h.1 h.2 slopeForce).exists
  else 0

/-- Definitional unfolding of `quasiSteadyElevatedSpeed`. -/
theorem quasiSteadyElevatedSpeed_def (cDrag slopeForce p : ℝ) :
    quasiSteadyElevatedSpeed cDrag slopeForce p = if h : 0 < cDrag ∧ 0 < p then
      Classical.choose (existsUnique_quasiSteadyElevatedSpeed h.1 h.2 slopeForce).exists
    else 0 := by rfl

/-- Defining specification of `quasiSteadyElevatedSpeed` for `0 < cDrag` and `0 < p`. -/
theorem quasiSteadyElevatedSpeed_spec {cDrag slopeForce p : ℝ} (hc : 0 < cDrag) (hp : 0 < p) :
    0 < quasiSteadyElevatedSpeed cDrag slopeForce p ∧
      cDrag * quasiSteadyElevatedSpeed cDrag slopeForce p ^ 3 +
        slopeForce * quasiSteadyElevatedSpeed cDrag slopeForce p = p := by
  rw [quasiSteadyElevatedSpeed]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_quasiSteadyElevatedSpeed h.1 h.2 slopeForce).exists
  · exact absurd ⟨hc, hp⟩ h

/-- Strict positivity of `quasiSteadyElevatedSpeed` for `0 < cDrag` and `0 < p`. -/
theorem quasiSteadyElevatedSpeed_pos {cDrag slopeForce p : ℝ} (hc : 0 < cDrag) (hp : 0 < p) :
    0 < quasiSteadyElevatedSpeed cDrag slopeForce p := (quasiSteadyElevatedSpeed_spec hc hp).1

/-- Polynomial balance `cDrag * v^3 + slopeForce * v = p` for `quasiSteadyElevatedSpeed`. -/
theorem quasiSteadyElevatedSpeed_eq {cDrag slopeForce p : ℝ} (hc : 0 < cDrag) (hp : 0 < p) :
    cDrag * quasiSteadyElevatedSpeed cDrag slopeForce p ^ 3 +
      slopeForce * quasiSteadyElevatedSpeed cDrag slopeForce p = p :=
  (quasiSteadyElevatedSpeed_spec hc hp).2

/-- Cubic identity `v^3 = (p - slopeForce * v) / cDrag` for `quasiSteadyElevatedSpeed`. -/
theorem quasiSteadyElevatedSpeed_cube_eq {cDrag slopeForce p : ℝ} (hc : 0 < cDrag) (hp : 0 < p) :
    quasiSteadyElevatedSpeed cDrag slopeForce p ^ 3 =
      (p - slopeForce * quasiSteadyElevatedSpeed cDrag slopeForce p) / cDrag := by
  have heq := quasiSteadyElevatedSpeed_eq hc hp (slopeForce := slopeForce)
  field_simp [hc.ne']; linarith

/-- Power-balance form `p * v⁻¹ - cDrag * v^2 - slopeForce = 0` for `quasiSteadyElevatedSpeed`. -/
theorem quasiSteadyElevatedSpeed_balance_eq {cDrag slopeForce p : ℝ}
    (hc : 0 < cDrag) (hp : 0 < p) :
    p * (quasiSteadyElevatedSpeed cDrag slopeForce p)⁻¹ -
      cDrag * quasiSteadyElevatedSpeed cDrag slopeForce p ^ 2 - slopeForce = 0 :=
  (quasiSteadyElevatedBalance_iff (quasiSteadyElevatedSpeed_pos hc hp)).mp
    (quasiSteadyElevatedSpeed_eq hc hp)

/-- Uniqueness characterization of `quasiSteadyElevatedSpeed` among positive speeds. -/
theorem quasiSteadyElevatedSpeed_eq_iff {cDrag slopeForce p v : ℝ}
    (hc : 0 < cDrag) (hp : 0 < p) (hv : 0 < v) :
    v = quasiSteadyElevatedSpeed cDrag slopeForce p ↔ cDrag * v ^ 3 + slopeForce * v = p :=
  ⟨by rintro rfl; exact quasiSteadyElevatedSpeed_eq hc hp,
   fun heq ↦ (existsUnique_quasiSteadyElevatedSpeed hc hp slopeForce).unique
     ⟨hv, heq⟩ (quasiSteadyElevatedSpeed_spec hc hp)⟩

/-- Upper-bound criterion `quasiSteadyElevatedSpeed cDrag slopeForce p < v` for `0 < v`. -/
theorem quasiSteadyElevatedSpeed_lt_iff {cDrag slopeForce p v : ℝ}
    (hc : 0 < cDrag) (hp : 0 < p) (hv : 0 < v) :
    quasiSteadyElevatedSpeed cDrag slopeForce p < v ↔ p < cDrag * v ^ 3 + slopeForce * v := by
  set v₀ := quasiSteadyElevatedSpeed cDrag slopeForce p
  have hv₀ := quasiSteadyElevatedSpeed_pos hc hp (slopeForce := slopeForce)
  have hbal := quasiSteadyElevatedSpeed_eq hc hp (slopeForce := slopeForce)
  have hq := quasiSteady_factor_pos hc hp hv hv₀ hbal
  have hdiff : cDrag * v ^ 3 + slopeForce * v - p =
      (v - v₀) * (cDrag * (v ^ 2 + v * v₀ + v₀ ^ 2) + slopeForce) := by nth_rw 1 [← hbal]; ring
  rw [← sub_pos (b := p), hdiff, mul_pos_iff_of_pos_right hq, sub_pos]

/-- Lower-bound criterion `v < quasiSteadyElevatedSpeed cDrag slopeForce p` for `0 < v`. -/
theorem lt_quasiSteadyElevatedSpeed_iff {cDrag slopeForce p v : ℝ}
    (hc : 0 < cDrag) (hp : 0 < p) (hv : 0 < v) :
    v < quasiSteadyElevatedSpeed cDrag slopeForce p ↔ cDrag * v ^ 3 + slopeForce * v < p := by
  set v₀ := quasiSteadyElevatedSpeed cDrag slopeForce p
  have hv₀ := quasiSteadyElevatedSpeed_pos hc hp (slopeForce := slopeForce)
  have hbal := quasiSteadyElevatedSpeed_eq hc hp (slopeForce := slopeForce)
  have hq := quasiSteady_factor_pos hc hp hv hv₀ hbal
  have hdiff : p - (cDrag * v ^ 3 + slopeForce * v) =
      (v₀ - v) * (cDrag * (v ^ 2 + v * v₀ + v₀ ^ 2) + slopeForce) := by nth_rw 1 [← hbal]; ring
  rw [← sub_pos (a := p), hdiff, mul_pos_iff_of_pos_right hq, sub_pos]

/-- Flat-terrain evaluation `quasiSteadyElevatedSpeed cDrag 0 p = (p / cDrag)^{1/3}`. -/
theorem quasiSteadyElevatedSpeed_zero_slope {cDrag p : ℝ} (hc : 0 < cDrag) (hp : 0 < p) :
    quasiSteadyElevatedSpeed cDrag 0 p = (p / cDrag) ^ ((1 : ℝ) / 3) := by
  refine ((quasiSteadyElevatedSpeed_eq_iff hc hp (by positivity)).mpr ?_).symm
  rw [rpow_one_third_cubed (div_nonneg hp.le hc.le), zero_mul, add_zero, mul_div_cancel₀ p hc.ne']

/-- Strict monotonicity of `quasiSteadyElevatedSpeed` in power `p ∈ (0, ∞)`. -/
theorem quasiSteadyElevatedSpeed_strictMono_power {cDrag : ℝ} (hc : 0 < cDrag)
    (slopeForce : ℝ) : StrictMonoOn (quasiSteadyElevatedSpeed cDrag slopeForce) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt; rw [Set.mem_Ioi] at hp₁ hp₂
  rw [lt_quasiSteadyElevatedSpeed_iff hc hp₂ (quasiSteadyElevatedSpeed_pos hc hp₁),
    quasiSteadyElevatedSpeed_eq hc hp₁]; exact hlt

/-- Strict antitonicity of `quasiSteadyElevatedSpeed` in `slopeForce` across all of `ℝ`. -/
theorem quasiSteadyElevatedSpeed_strictAnti_slopeForce {cDrag p : ℝ}
    (hc : 0 < cDrag) (hp : 0 < p) :
    StrictAnti (fun slopeForce ↦ quasiSteadyElevatedSpeed cDrag slopeForce p) := by
  intro s₁ s₂ hlt; have hv₂ := quasiSteadyElevatedSpeed_pos hc hp (slopeForce := s₂)
  rw [lt_quasiSteadyElevatedSpeed_iff hc hp hv₂]
  have heq₂ := quasiSteadyElevatedSpeed_eq hc hp (slopeForce := s₂); nlinarith

/-- Strict antitonicity of `quasiSteadyElevatedSpeed` in drag `cDrag ∈ (0, ∞)`. -/
theorem quasiSteadyElevatedSpeed_strictAnti_cDrag {p : ℝ} (hp : 0 < p) (slopeForce : ℝ) :
    StrictAntiOn (fun cDrag ↦ quasiSteadyElevatedSpeed cDrag slopeForce p) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt; rw [Set.mem_Ioi] at hc₁ hc₂
  have hv₂ := quasiSteadyElevatedSpeed_pos hc₂ hp (slopeForce := slopeForce)
  rw [lt_quasiSteadyElevatedSpeed_iff hc₁ hp hv₂]
  have heq₂ := quasiSteadyElevatedSpeed_eq hc₂ hp (slopeForce := slopeForce)
  have hv₂_cube : 0 < quasiSteadyElevatedSpeed c₂ slopeForce p ^ 3 := pow_pos hv₂ 3; nlinarith

/-- Quasi-steady (`eps = 0`) rider trajectory speed matches `quasiSteadyElevatedSpeed`. -/
theorem isElevatedRiderTrajectory_quasiSteady_eq
    {m cDrag gamma : ℝ} {theta P x v : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hc : 0 < cDrag)
    (htraj : IsElevatedRiderTrajectory 0 m cDrag gamma theta P x v s)
    (ht : t ∈ s) (hp : 0 < P t) :
    v t = quasiSteadyElevatedSpeed cDrag (m * gamma * Real.sin (theta (x t))) (P t) := by
  rcases htraj t ht with ⟨hv_pos, _, a, _, heq⟩; rw [zero_mul, zero_mul] at heq
  exact (quasiSteadyElevatedSpeed_eq_iff hc hp hv_pos).mpr
    ((quasiSteadyElevatedBalance_iff hv_pos).mpr heq.symm)

/-- Quasi-steady (`eps = 0`) peloton trajectory speed matches `quasiSteadyElevatedSpeed`. -/
theorem isElevatedPelotonTrajectory_quasiSteady_eq
    {gamma : ℝ} {theta P x v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (htraj : IsElevatedPelotonTrajectory 0 gamma theta P x v s) (ht : t ∈ s) (hp : 0 < P t) :
    v t = quasiSteadyElevatedSpeed 1 (gamma * Real.sin (theta (x t))) (P t) := by
  rw [← isElevatedRiderTrajectory_one_one_iff] at htraj
  simpa only [one_mul] using isElevatedRiderTrajectory_quasiSteady_eq zero_lt_one htraj ht hp

/-- Constructive constant-grade quasi-steady peloton trajectory on `[0, t_p]` with speed
`v_0 = quasiSteadyElevatedSpeed 1 (gamma * sin(arctan(grade))) 1` and finish time `t_p = 1 / v_0`,
strictly delayed (`1 < t_p`) on uphill grades and strictly accelerated (`t_p < 1`) on downhill
grades when `0 < gamma`. -/
theorem isElevatedPelotonTrajectory_const_grade (gamma grade : ℝ) :
    let theta := courseSteepness (fun _ ↦ grade)
    let v₀ := quasiSteadyElevatedSpeed 1 (gamma * Real.sin (Real.arctan grade)) 1
    let t_p := 1 / v₀
    0 < t_p ∧
      (fun t ↦ v₀ * t) 0 = 0 ∧
      (fun t ↦ v₀ * t) t_p = 1 ∧
      IsElevatedPelotonTrajectory 0 gamma theta (fun _ ↦ 1) (fun t ↦ v₀ * t) (fun _ ↦ v₀)
        (Set.Icc 0 t_p) ∧
      (0 < gamma → 0 < grade → 1 < t_p) ∧
      (0 < gamma → grade < 0 → t_p < 1) := by
  intro theta v₀ t_p
  have hv₀ : 0 < v₀ := quasiSteadyElevatedSpeed_pos zero_lt_one zero_lt_one
  have htp : 0 < t_p := one_div_pos.mpr hv₀
  have hx0 : (fun t ↦ v₀ * t) 0 = 0 := mul_zero v₀
  have hx1 : (fun t ↦ v₀ * t) t_p = 1 := mul_one_div_cancel hv₀.ne'
  have hbal : 1 * v₀⁻¹ - 1 * v₀ ^ 2 - gamma * Real.sin (Real.arctan grade) = 0 :=
    quasiSteadyElevatedSpeed_balance_eq zero_lt_one zero_lt_one
  have htraj : IsElevatedPelotonTrajectory 0 gamma theta (fun _ ↦ 1)
      (fun t ↦ v₀ * t) (fun _ ↦ v₀) (Set.Icc 0 t_p) := by
    intro t _
    refine ⟨hv₀, by simpa only [mul_one] using (hasDerivAt_id' t).const_mul v₀,
      0, hasDerivAt_const t v₀, ?_⟩
    change 0 * 0 = 1 * v₀⁻¹ - v₀ ^ 2 - gamma * Real.sin (Real.arctan grade)
    linarith [hbal]
  have hsqrt : 0 < Real.sqrt (1 + grade ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨htp, hx0, hx1, htraj, fun hgam hgr ↦ ?_, fun hgam hgr ↦ ?_⟩
  · exact (elevated_peloton_finishTime_gt_one_of_uphill htp.le htraj hx0 hx1 fun u _ ↦ by
      rw [sin_courseSteepness]; exact mul_pos hgam (div_pos hgr hsqrt)).2
  · exact (elevated_peloton_finishTime_lt_one_of_downhill htp.le htraj hx0 hx1 fun u _ ↦ by
      rw [sin_courseSteepness]
      exact mul_neg_of_pos_of_neg hgam (div_neg_of_neg_of_pos hgr hsqrt)).2

/-- Concrete benchmark trajectories (`gamma = 40`, constant grades `±1 / 10`) witnessing both
strictly delayed uphill peloton completion (`1 < t_p`) and strictly accelerated downhill peloton
completion (`0 < t_p < 1`). -/
theorem elevated_peloton_finishTime_benchmark_witness :
    (∃ t_p > 1, ∃ x v, x 0 = 0 ∧ x t_p = 1 ∧
      IsElevatedPelotonTrajectory 0 40 (courseSteepness (fun _ ↦ 1 / 10)) (fun _ ↦ 1)
        x v (Set.Icc 0 t_p)) ∧
    (∃ t_p, 0 < t_p ∧ t_p < 1 ∧ ∃ x v, x 0 = 0 ∧ x t_p = 1 ∧
      IsElevatedPelotonTrajectory 0 40 (courseSteepness (fun _ ↦ -(1 / 10))) (fun _ ↦ 1)
        x v (Set.Icc 0 t_p)) := by
  have hup := isElevatedPelotonTrajectory_const_grade 40 (1 / 10)
  have hdown := isElevatedPelotonTrajectory_const_grade 40 (-(1 / 10))
  dsimp only at hup hdown
  exact ⟨⟨_, hup.2.2.2.2.1 (by norm_num) (by norm_num), _, _, hup.2.1, hup.2.2.1, hup.2.2.2.1⟩,
    ⟨_, hdown.1, hdown.2.2.2.2.2 (by norm_num) (by norm_num), _, _, hdown.2.1, hdown.2.2.1,
      hdown.2.2.2.1⟩⟩

/-! ### Lurking-Power Clamping and Solo-vs-Peloton Speed Reversal -/

/-- Unclamped pre-attack lurking power `C_{d,i} v_p^3 + s v_p` matching peloton speed `v_p`. -/
def unclampedLurkingPower (cDrag slopeForce vPeloton : ℝ) : ℝ :=
  cDrag * vPeloton ^ 3 + slopeForce * vPeloton

/-- Definitional unfolding of `unclampedLurkingPower`. -/
theorem unclampedLurkingPower_def (cDrag slopeForce vPeloton : ℝ) :
    unclampedLurkingPower cDrag slopeForce vPeloton =
      cDrag * vPeloton ^ 3 + slopeForce * vPeloton := by rfl

/-- A sheltered rider (`cDrag < 1`) matching a unit-mass peloton (`v_p^3 + s v_p = 1`) at
positive speed requires strictly less than unit unclamped power. -/
theorem unclampedLurkingPower_lt_one_of_unit_mass {cDrag slopeForce vPeloton : ℝ}
    (hc : cDrag < 1) (hv : 0 < vPeloton) (hbal : vPeloton ^ 3 + slopeForce * vPeloton = 1) :
    unclampedLurkingPower cDrag slopeForce vPeloton < 1 := by
  rw [show unclampedLurkingPower cDrag slopeForce vPeloton =
    (vPeloton ^ 3 + slopeForce * vPeloton) - (1 - cDrag) * vPeloton ^ 3 by
      rw [unclampedLurkingPower]; ring, hbal]
  linarith [mul_pos (sub_pos.mpr hc) (pow_pos hv 3)]

/-- Pre-attack lurking power `max(unclampedLurkingPower, 0)` clamped at zero on steep descents. -/
def clampedLurkingPower (cDrag slopeForce vPeloton : ℝ) : ℝ :=
  max (unclampedLurkingPower cDrag slopeForce vPeloton) 0

/-- Definitional unfolding of `clampedLurkingPower`. -/
theorem clampedLurkingPower_def (cDrag slopeForce vPeloton : ℝ) :
    clampedLurkingPower cDrag slopeForce vPeloton =
      max (unclampedLurkingPower cDrag slopeForce vPeloton) 0 := by rfl

/-- Nonnegativity of `clampedLurkingPower`. -/
theorem clampedLurkingPower_nonneg (cDrag slopeForce vPeloton : ℝ) :
    0 ≤ clampedLurkingPower cDrag slopeForce vPeloton := le_max_right _ _

/-- On flat or uphill terrain (`0 ≤ slopeForce`) with `0 ≤ cDrag, vPeloton`, no clamping
occurs. -/
theorem clampedLurkingPower_eq_unclamped_of_nonneg {cDrag slopeForce vPeloton : ℝ}
    (hc : 0 ≤ cDrag) (hs : 0 ≤ slopeForce) (hv : 0 ≤ vPeloton) :
    clampedLurkingPower cDrag slopeForce vPeloton =
      unclampedLurkingPower cDrag slopeForce vPeloton := by
  rw [clampedLurkingPower, max_eq_left]; rw [unclampedLurkingPower]; positivity

/-- When `cDrag < 1`, `0 < vPeloton`, and `v_p^3 + s v_p = 1`, `clampedLurkingPower < 1`. -/
theorem clampedLurkingPower_lt_one_of_unit_mass {cDrag slopeForce vPeloton : ℝ}
    (hc : cDrag < 1) (hv : 0 < vPeloton) (hbal : vPeloton ^ 3 + slopeForce * vPeloton = 1) :
    clampedLurkingPower cDrag slopeForce vPeloton < 1 :=
  max_lt (unclampedLurkingPower_lt_one_of_unit_mass hc hv hbal) zero_lt_one

/-- Zero-clamping criterion for `0 < vPeloton`: `clampedLurkingPower = 0` iff
`cDrag * vPeloton^2 + slopeForce ≤ 0`. -/
theorem clampedLurkingPower_eq_zero_iff {cDrag slopeForce vPeloton : ℝ} (hv : 0 < vPeloton) :
    clampedLurkingPower cDrag slopeForce vPeloton = 0 ↔
      cDrag * vPeloton ^ 2 + slopeForce ≤ 0 := by
  rw [clampedLurkingPower, max_eq_right_iff, unclampedLurkingPower,
    show cDrag * vPeloton ^ 3 + slopeForce * vPeloton =
      vPeloton * (cDrag * vPeloton ^ 2 + slopeForce) by ring]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hv.le h⟩

/-- On any region `s` where a unit-mass rider requires positive lurking power to match a
quasi-steady peloton trajectory, `(x, v)` with `clampedLurkingPower` solves the rider ODE. -/
theorem isElevatedRiderTrajectory_lurking_of_pos
    {cDrag gamma : ℝ} {theta x v : ℝ → ℝ} {s : Set ℝ}
    (htraj : IsElevatedPelotonTrajectory 0 gamma theta (fun _ ↦ 1) x v s)
    (hpos : ∀ t ∈ s, 0 < unclampedLurkingPower cDrag (gamma * Real.sin (theta (x t))) (v t)) :
    IsElevatedRiderTrajectory 0 1 cDrag gamma theta
      (fun t ↦ clampedLurkingPower cDrag (gamma * Real.sin (theta (x t))) (v t)) x v s := by
  intro t ht; rcases htraj t ht with ⟨hv_pos, hx, a, hva, _⟩
  refine ⟨hv_pos, hx, a, hva, ?_⟩
  dsimp only; rw [clampedLurkingPower, max_eq_left (hpos t ht).le, unclampedLurkingPower]
  rw [zero_mul, zero_mul]; field_simp [hv_pos.ne']; ring

/-- Exact solo-vs-peloton speed comparison criterion for `1 < cSolo < pAttack` across all
`slope : ℝ`. -/
theorem elevated_solo_vs_peloton_speed_iff {cSolo pAttack : ℝ}
    (hc : 1 < cSolo) (hcp : cSolo < pAttack) (slope : ℝ) :
    let v_p := quasiSteadyElevatedSpeed 1 slope 1
    let v_s := quasiSteadyElevatedSpeed cSolo slope pAttack
    (v_p < v_s ↔ v_p ^ 3 < (pAttack - 1) / (cSolo - 1)) ∧
      (v_s < v_p ↔ (pAttack - 1) / (cSolo - 1) < v_p ^ 3) := by
  intro v_p v_s
  have hc_pos : 0 < cSolo := by linarith
  have hp_pos : 0 < pAttack := by linarith
  have hvp_pos : 0 < v_p := quasiSteadyElevatedSpeed_pos zero_lt_one zero_lt_one
  have hvp_eq : v_p ^ 3 + slope * v_p = 1 := by
    simpa only [one_mul] using
      quasiSteadyElevatedSpeed_eq zero_lt_one zero_lt_one (slopeForce := slope)
  have hcs_pos : 0 < cSolo - 1 := sub_pos.mpr hc
  have hval : cSolo * v_p ^ 3 + slope * v_p = 1 + (cSolo - 1) * v_p ^ 3 := by linarith
  constructor
  · rw [lt_quasiSteadyElevatedSpeed_iff hc_pos hp_pos hvp_pos, hval]
    exact ⟨fun hlt ↦ (lt_div_iff₀ hcs_pos).mpr (by linarith),
      fun hlt ↦ by have := (lt_div_iff₀ hcs_pos).mp hlt; linarith⟩
  · rw [quasiSteadyElevatedSpeed_lt_iff hc_pos hp_pos hvp_pos, hval]
    exact ⟨fun hlt ↦ (div_lt_iff₀ hcs_pos).mpr (by linarith),
      fun hlt ↦ by have := (div_lt_iff₀ hcs_pos).mp hlt; linarith⟩

/-- On flat and uphill sectors (`0 ≤ slope`), a solo rider with `1 < cSolo < pAttack` moves
strictly faster than the peloton. -/
theorem elevated_peloton_lt_solo_of_nonneg_slope {cSolo pAttack slope : ℝ}
    (hc : 1 < cSolo) (hcp : cSolo < pAttack) (hs : 0 ≤ slope) :
    quasiSteadyElevatedSpeed 1 slope 1 < quasiSteadyElevatedSpeed cSolo slope pAttack := by
  rw [(elevated_solo_vs_peloton_speed_iff hc hcp slope).1]
  have hvp_pos := quasiSteadyElevatedSpeed_pos zero_lt_one zero_lt_one (slopeForce := slope)
  have hvp_le_one : quasiSteadyElevatedSpeed 1 slope 1 ≤ 1 := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [quasiSteadyElevatedSpeed_zero_slope zero_lt_one zero_lt_one, div_one, Real.one_rpow]
    · have hanti := quasiSteadyElevatedSpeed_strictAnti_slopeForce zero_lt_one zero_lt_one hs_pos
      dsimp only at hanti
      rw [quasiSteadyElevatedSpeed_zero_slope zero_lt_one zero_lt_one, div_one, Real.one_rpow]
        at hanti; exact hanti.le
  exact (pow_le_one₀ hvp_pos.le hvp_le_one).trans_lt
    ((one_lt_div (sub_pos.mpr hc)).mpr (by linarith))

/-- Critical downhill slope force `(1 - R) / R^{1/3}` with `R = (pAttack - 1) / (cSolo - 1)`. -/
noncomputable def elevatedCritSlope (cSolo pAttack : ℝ) : ℝ :=
  (1 - (pAttack - 1) / (cSolo - 1)) / ((pAttack - 1) / (cSolo - 1)) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `elevatedCritSlope`. -/
theorem elevatedCritSlope_def (cSolo pAttack : ℝ) : elevatedCritSlope cSolo pAttack =
    (1 - (pAttack - 1) / (cSolo - 1)) / ((pAttack - 1) / (cSolo - 1)) ^ ((1 : ℝ) / 3) := by rfl

/-- For `1 < cSolo < pAttack`, `elevatedCritSlope cSolo pAttack < 0`. -/
theorem elevatedCritSlope_neg {cSolo pAttack : ℝ} (hc : 1 < cSolo) (hcp : cSolo < pAttack) :
    elevatedCritSlope cSolo pAttack < 0 := by
  rw [elevatedCritSlope]
  have hr_gt : 1 < (pAttack - 1) / (cSolo - 1) := by rw [one_lt_div (sub_pos.mpr hc)]; linarith
  exact div_neg_of_neg_of_pos (sub_neg.mpr hr_gt)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hr_gt) ((1 : ℝ) / 3))

/-- Peloton speed at `slope = elevatedCritSlope cSolo pAttack` equals `R^{1/3}`. -/
theorem quasiSteadyElevatedSpeed_critSlope {cSolo pAttack : ℝ}
    (hc : 1 < cSolo) (hcp : cSolo < pAttack) :
    quasiSteadyElevatedSpeed 1 (elevatedCritSlope cSolo pAttack) 1 =
      ((pAttack - 1) / (cSolo - 1)) ^ ((1 : ℝ) / 3) := by
  have hr_pos : 0 < (pAttack - 1) / (cSolo - 1) := div_pos (by linarith) (sub_pos.mpr hc)
  have hv_pos : 0 < ((pAttack - 1) / (cSolo - 1)) ^ ((1 : ℝ) / 3) := by positivity
  refine ((quasiSteadyElevatedSpeed_eq_iff zero_lt_one zero_lt_one hv_pos).mpr ?_).symm
  rw [one_mul, rpow_one_third_cubed hr_pos.le, elevatedCritSlope, div_mul_cancel₀ _ hv_pos.ne']
  ring

/-- Exact threshold characterization of solo-vs-peloton speed ordering by `elevatedCritSlope`. -/
theorem elevated_solo_vs_peloton_critSlope_iff {cSolo pAttack : ℝ}
    (hc : 1 < cSolo) (hcp : cSolo < pAttack) (slope : ℝ) :
    (quasiSteadyElevatedSpeed 1 slope 1 < quasiSteadyElevatedSpeed cSolo slope pAttack ↔
        elevatedCritSlope cSolo pAttack < slope) ∧
      (quasiSteadyElevatedSpeed cSolo slope pAttack < quasiSteadyElevatedSpeed 1 slope 1 ↔
        slope < elevatedCritSlope cSolo pAttack) := by
  have hr_pos : 0 < (pAttack - 1) / (cSolo - 1) := div_pos (by linarith) (sub_pos.mpr hc)
  have hvcrit_pos : 0 < ((pAttack - 1) / (cSolo - 1)) ^ ((1 : ℝ) / 3) := by positivity
  have hvp_pos := quasiSteadyElevatedSpeed_pos zero_lt_one zero_lt_one (slopeForce := slope)
  have hanti := quasiSteadyElevatedSpeed_strictAnti_slopeForce zero_lt_one zero_lt_one
  have hiff := elevated_solo_vs_peloton_speed_iff hc hcp slope; dsimp only at hiff
  constructor
  · rw [hiff.1, ← rpow_one_third_cubed hr_pos.le,
      pow_lt_pow_iff_left₀ hvp_pos.le hvcrit_pos.le (by norm_num : 3 ≠ 0),
      ← quasiSteadyElevatedSpeed_critSlope hc hcp, hanti.lt_iff_gt]
  · rw [hiff.2, ← rpow_one_third_cubed hr_pos.le,
      pow_lt_pow_iff_left₀ hvcrit_pos.le hvp_pos.le (by norm_num : 3 ≠ 0),
      ← quasiSteadyElevatedSpeed_critSlope hc hcp, hanti.lt_iff_gt]

/-- Steep-descent speed reversal: for `slope < elevatedCritSlope cSolo pAttack`, the peloton
descends strictly faster than the solo breakaway rider (`v_s < v_p`). -/
theorem elevated_solo_lt_peloton_of_steep_descent {cSolo pAttack slope : ℝ}
    (hc : 1 < cSolo) (hcp : cSolo < pAttack) (hs : slope < elevatedCritSlope cSolo pAttack) :
    quasiSteadyElevatedSpeed cSolo slope pAttack < quasiSteadyElevatedSpeed 1 slope 1 :=
  (elevated_solo_vs_peloton_critSlope_iff hc hcp slope).2.mpr hs

/-- Benchmark verification (`C_{d,1} = 1.43`, `C_{d,i} = 0.46`, `P_a = 3.6`, `γ = 40`): solo
beats peloton on flat (`slope = 0`) and uphill (`slope = 4`), peloton beats solo on steep descent
(`slope = -4`), and pre-attack lurking power clamps to zero on the steep descent. -/
theorem elevation_paper_benchmark :
    let cSolo : ℝ := 143 / 100
    let cLurk : ℝ := 46 / 100
    let pAttack : ℝ := 18 / 5
    quasiSteadyElevatedSpeed 1 0 1 < quasiSteadyElevatedSpeed cSolo 0 pAttack ∧
      quasiSteadyElevatedSpeed 1 4 1 < quasiSteadyElevatedSpeed cSolo 4 pAttack ∧
      quasiSteadyElevatedSpeed cSolo (-4) pAttack < quasiSteadyElevatedSpeed 1 (-4) 1 ∧
      clampedLurkingPower cLurk (-4) (quasiSteadyElevatedSpeed 1 (-4) 1) = 0 := by
  intro cSolo cLurk pAttack
  have hc : 1 < cSolo := by norm_num [cSolo]
  have hcp : cSolo < pAttack := by norm_num [cSolo, pAttack]
  set vDown := quasiSteadyElevatedSpeed 1 (-4) 1
  have hv_gt_two : 2 < vDown := by
    rw [lt_quasiSteadyElevatedSpeed_iff zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hdown : quasiSteadyElevatedSpeed cSolo (-4) pAttack < vDown := by
    rw [(elevated_solo_vs_peloton_speed_iff hc hcp (-4)).2]
    exact (by norm_num [cSolo, pAttack] : (pAttack - 1) / (cSolo - 1) < (2 : ℝ) ^ 3).trans
      (pow_lt_pow_left₀ hv_gt_two (by norm_num) (by norm_num : 3 ≠ 0))
  have hv_lt_half : vDown < 5 / 2 := by
    rw [quasiSteadyElevatedSpeed_lt_iff zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 5 / 2)]
    norm_num
  have hv_pos : 0 < vDown := quasiSteadyElevatedSpeed_pos zero_lt_one zero_lt_one
  have hv_sq : vDown ^ 2 < (5 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hv_lt_half hv_pos.le (by norm_num : 2 ≠ 0)
  have hclamp : clampedLurkingPower cLurk (-4) vDown = 0 := by
    rw [clampedLurkingPower_eq_zero_iff hv_pos]; dsimp only [cLurk]; nlinarith
  exact ⟨elevated_peloton_lt_solo_of_nonneg_slope hc hcp (le_refl 0),
    elevated_peloton_lt_solo_of_nonneg_slope hc hcp (by norm_num), hdown, hclamp⟩

/-- Smooth accelerated trajectory (`x(t) = t + t^2 / 2`, `v(t) = 1 + t` on `[0, 1]`) at benchmark
parameters (`eps = 1 / 200`, `m = 1`, `cSolo = 143 / 100`, `gamma = 40`, constant grade `1 / 10`)
with strictly positive power profiles solving both the elevated peloton and elevated individual
rider ODEs while maintaining a strictly non-zero power-drag-gravity force balance throughout
`[0, 1]`. -/
theorem elevated_inertial_rhs_nonzero_benchmark :
    let x : ℝ → ℝ := fun t ↦ t + (1 / 2) * t ^ 2
    let v : ℝ → ℝ := fun t ↦ 1 + t
    let theta : ℝ → ℝ := courseSteepness (fun _ ↦ 1 / 10)
    let P_p : ℝ → ℝ := fun t ↦ v t * (1 / 200 + (v t) ^ 2 + 40 * Real.sin (theta (x t)))
    let P_i : ℝ → ℝ :=
      fun t ↦ v t * (1 / 200 + (143 / 100) * (v t) ^ 2 + 40 * Real.sin (theta (x t)))
    (∀ t ∈ Set.Icc 0 1, 0 < P_p t ∧ 0 < P_i t) ∧
      IsElevatedPelotonTrajectory (1 / 200) 40 theta P_p x v (Set.Icc 0 1) ∧
      IsElevatedRiderTrajectory (1 / 200) 1 (143 / 100) 40 theta P_i x v (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, P_p t * (v t)⁻¹ - (v t) ^ 2 - 40 * Real.sin (theta (x t)) ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 1,
        P_i t * (v t)⁻¹ - (143 / 100) * (v t) ^ 2 - 1 * 40 * Real.sin (theta (x t)) ≠ 0) := by
  intro x v theta P_p P_i
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t := fun t ht ↦ by dsimp only [v]; linarith [ht.1]
  have hsin_pos : ∀ t, 0 < Real.sin (theta (x t)) := fun t ↦ by
    dsimp only [theta]; rw [sin_courseSteepness]
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hv_deriv : ∀ t, HasDerivAt v 1 t := fun t ↦ (hasDerivAt_id' t).const_add 1
  have hx_deriv : ∀ t, HasDerivAt x (v t) t := fun t ↦ by
    have hsum := (hasDerivAt_id' t).add
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (1 / 2 : ℝ))
    convert hsum using 1
    · ext y; dsimp [x]; ring
    · dsimp [v]; ring
  have hp_pos : ∀ t ∈ Set.Icc 0 1, 0 < P_p t ∧ 0 < P_i t := fun t ht ↦ by
    have hv := hv_pos t ht
    have hs := hsin_pos t
    dsimp only [P_p, P_i]; constructor <;> positivity
  have htraj_p : IsElevatedPelotonTrajectory (1 / 200) 40 theta P_p x v (Set.Icc 0 1) := by
    intro t ht; have hv := hv_pos t ht
    refine ⟨hv, hx_deriv t, 1, hv_deriv t, ?_⟩
    dsimp only [P_p]; field_simp [hv.ne']; ring
  have htraj_i :
      IsElevatedRiderTrajectory (1 / 200) 1 (143 / 100) 40 theta P_i x v (Set.Icc 0 1) := by
    intro t ht; have hv := hv_pos t ht
    refine ⟨hv, hx_deriv t, 1, hv_deriv t, ?_⟩
    dsimp only [P_i]; field_simp [hv.ne']; ring
  refine ⟨hp_pos, htraj_p, htraj_i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrhs := isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero (by norm_num) zero_lt_one
      ((isElevatedRiderTrajectory_one_one_iff (1 / 200) 40 theta P_p x v (Set.Icc 0 1)).mpr
        htraj_p) ht (hv_deriv t) one_ne_zero
    simpa only [one_mul] using hrhs
  · exact isElevatedRiderTrajectory_rhs_ne_zero_of_accel_ne_zero (by norm_num) zero_lt_one
      htraj_i ht (hv_deriv t) one_ne_zero

/-- Benchmark counterexample (`cSolo = 143 / 100`, `pAttack = 18 / 5`, uphill slope force `4`, flat
slope force `0`) showing that pre-attack quasi-steady peloton speed on uphill terrain is strictly
below unity (`v_p < 1`, hence `v_p ≠ 1`) and post-attack solo speed differs from `pAttack` on both
flat and uphill terrain. -/
theorem elevated_speed_prose_benchmark_discrepancy :
    quasiSteadyElevatedSpeed 1 4 1 < 1 ∧
      quasiSteadyElevatedSpeed 1 4 1 ≠ 1 ∧
      quasiSteadyElevatedSpeed (143 / 100) 0 (18 / 5) ≠ 18 / 5 ∧
      quasiSteadyElevatedSpeed (143 / 100) 4 (18 / 5) ≠ 18 / 5 := by
  have h1 : quasiSteadyElevatedSpeed 1 4 1 < 1 := by
    rw [quasiSteadyElevatedSpeed_lt_iff zero_lt_one zero_lt_one zero_lt_one]; norm_num
  have h2 : quasiSteadyElevatedSpeed (143 / 100) 0 (18 / 5) < 18 / 5 := by
    rw [quasiSteadyElevatedSpeed_lt_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have h3 : quasiSteadyElevatedSpeed (143 / 100) 4 (18 / 5) < 18 / 5 := by
    rw [quasiSteadyElevatedSpeed_lt_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num
  exact ⟨h1, h1.ne, h2.ne, h3.ne⟩

end Papers.arxiv_2507_02992
