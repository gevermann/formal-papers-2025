module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_02155.EffectivePotential

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 3 (`γ > 2`) Turning-Point Coordinates and Periodic Potential Construction

Provides the turning-point roots `case3Y1`, `case3Y2`, the regularized half-period
`case3HalfPeriod`, and the `2 * case3HalfPeriod`-periodic `C^1` potential `case3PeriodicPotential`
used for Case 3 (`γ > 2`) of Theorem 3.1 in
`Papers.arxiv_2505_02155.EffectivePotentialRegimes`.

## Main declarations

- `case3Y1`, `case3Y1_def`, `case3Y2`, `case3Y2_def`:
  turning-point roots `(γ ∓ √(γ^2 - 4)) / 2` of `s^2 - γ s + 1 = 0` for `γ > 2`.
- `case3HalfPeriod`, `case3HalfPeriod_def`, `case3HalfPeriod_pos`,
  `tendsto_quadTime_case3HalfPeriod`, `quadTime_le_case3HalfPeriod`:
  regularized turning-time integral `a`, its identification with `lim_{y → y₁⁻} quadTime j_x γ y`,
  and the uniform bound `quadTime j_x γ y ≤ a` on `[0, y₁]`.
- `case3PeriodicPotential`, `case3PeriodicPotential_def`, `case3PeriodicPotential_periodic`,
  `case3PeriodicPotential_contDiff_one`, `case3PeriodicPotential_contDiffOn_two_Ioo`,
  `case3PeriodicPotential_ode_Ioo`, `case3PeriodicPotential_eq_quadTime_inv`:
  the explicit `2 * a`-periodic `C^1` potential and its ODE / quadrature properties.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2505_02155

/-! ### Turning-point roots for `γ > 2` -/

/-- Smaller turning-point root `y₁(γ) = (γ - √(γ ^ 2 - 4)) / 2` of `s ^ 2 - γ * s + 1 = 0`. -/
noncomputable def case3Y1 (γ : ℝ) : ℝ :=
  (γ - Real.sqrt (γ ^ 2 - 4)) / 2

/-- Definitional expansion of `case3Y1`. -/
theorem case3Y1_def (γ : ℝ) :
    case3Y1 γ = (γ - Real.sqrt (γ ^ 2 - 4)) / 2 := rfl

/-- Larger turning-point root `y₂(γ) = (γ + √(γ ^ 2 - 4)) / 2` of `s ^ 2 - γ * s + 1 = 0`. -/
noncomputable def case3Y2 (γ : ℝ) : ℝ :=
  (γ + Real.sqrt (γ ^ 2 - 4)) / 2

/-- Definitional expansion of `case3Y2`. -/
theorem case3Y2_def (γ : ℝ) :
    case3Y2 γ = (γ + Real.sqrt (γ ^ 2 - 4)) / 2 := rfl

private lemma discrim_pos_of_two_lt {γ : ℝ} (hγ : 2 < γ) : 0 < γ ^ 2 - 4 := by
  nlinarith

/-- Sum of the turning-point roots `y₁(γ) + y₂(γ) = γ`. -/
theorem case3Y1_add_case3Y2 (γ : ℝ) : case3Y1 γ + case3Y2 γ = γ := by
  rw [case3Y1_def, case3Y2_def]
  ring

/-- Product of the turning-point roots `y₁(γ) * y₂(γ) = 1` for `γ > 2`. -/
theorem case3Y1_mul_case3Y2 {γ : ℝ} (hγ : 2 < γ) : case3Y1 γ * case3Y2 γ = 1 := by
  rw [case3Y1_def, case3Y2_def]
  have hsq : Real.sqrt (γ ^ 2 - 4) ^ 2 = γ ^ 2 - 4 :=
    Real.sq_sqrt (discrim_pos_of_two_lt hγ).le
  calc
    (γ - Real.sqrt (γ ^ 2 - 4)) / 2 * ((γ + Real.sqrt (γ ^ 2 - 4)) / 2)
      = (γ ^ 2 - Real.sqrt (γ ^ 2 - 4) ^ 2) / 4 := by ring
    _ = (γ ^ 2 - (γ ^ 2 - 4)) / 4 := by rw [hsq]
    _ = 1 := by ring

/-- Positivity `0 < y₁(γ)` for `γ > 2`. -/
theorem case3Y1_pos {γ : ℝ} (hγ : 2 < γ) : 0 < case3Y1 γ := by
  rw [case3Y1_def]
  have hlt : Real.sqrt (γ ^ 2 - 4) < γ := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  linarith

/-- Upper bound `y₁(γ) < 1` for `γ > 2`. -/
theorem case3Y1_lt_one {γ : ℝ} (hγ : 2 < γ) : case3Y1 γ < 1 := by
  rw [case3Y1_def]
  have hlt : γ - 2 < Real.sqrt (γ ^ 2 - 4) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

/-- Lower bound `1 < y₂(γ)` for `γ > 2`. -/
theorem one_lt_case3Y2 {γ : ℝ} (hγ : 2 < γ) : 1 < case3Y2 γ := by
  have h1 : 0 < case3Y1 γ := case3Y1_pos hγ
  have h2 : case3Y1 γ < 1 := case3Y1_lt_one hγ
  have hm : case3Y1 γ * case3Y2 γ = 1 := case3Y1_mul_case3Y2 hγ
  nlinarith

/-- Ordering `y₁(γ) < y₂(γ)` for `γ > 2`. -/
theorem case3Y1_lt_case3Y2 {γ : ℝ} (hγ : 2 < γ) : case3Y1 γ < case3Y2 γ :=
  (case3Y1_lt_one hγ).trans (one_lt_case3Y2 hγ)

/-- Factorization `s ^ 2 - γ * s + 1 = (y₁(γ) - s) * (y₂(γ) - s)` for `γ > 2`. -/
theorem quadPoly_eq_mul_roots {γ : ℝ} (hγ : 2 < γ) (s : ℝ) :
    s ^ 2 - γ * s + 1 = (case3Y1 γ - s) * (case3Y2 γ - s) := by
  have hadd := case3Y1_add_case3Y2 γ
  have hmul := case3Y1_mul_case3Y2 hγ
  linear_combination s * hadd - hmul

/-- Turning-point root equation `y₁(γ) ^ 2 - γ * y₁(γ) + 1 = 0` for `γ > 2`. -/
theorem quadPoly_case3Y1 {γ : ℝ} (hγ : 2 < γ) :
    case3Y1 γ ^ 2 - γ * case3Y1 γ + 1 = 0 := by
  rw [quadPoly_eq_mul_roots hγ, sub_self, zero_mul]

/-- Positivity `0 < s ^ 2 - γ * s + 1` for `s < y₁(γ)` when `γ > 2`. -/
theorem quadPoly_pos_of_lt_case3Y1 {γ s : ℝ} (hγ : 2 < γ) (hs : s < case3Y1 γ) :
    0 < s ^ 2 - γ * s + 1 := by
  rw [quadPoly_eq_mul_roots hγ]
  have h1 : 0 < case3Y1 γ - s := sub_pos.mpr hs
  have h2 : 0 < case3Y2 γ - s := sub_pos.mpr (hs.trans (case3Y1_lt_case3Y2 hγ))
  exact mul_pos h1 h2

/-! ### Turning time `case3HalfPeriod` and regularizing integral -/

/-- Regularized turning-point integrand `2 √((y₁ - t²) / (2 j_x (y₂ - y₁ + t²)))`. -/
noncomputable def case3RegIntegrand (j_x γ t : ℝ) : ℝ :=
  2 * Real.sqrt ((case3Y1 γ - t ^ 2) / (2 * j_x * (case3Y2 γ - case3Y1 γ + t ^ 2)))

/-- Definitional expansion of `case3RegIntegrand`. -/
theorem case3RegIntegrand_def (j_x γ t : ℝ) :
    case3RegIntegrand j_x γ t =
      2 * Real.sqrt ((case3Y1 γ - t ^ 2) / (2 * j_x * (case3Y2 γ - case3Y1 γ + t ^ 2))) :=
  rfl

/-- Regularized turning-point time integral `∫_0^z case3RegIntegrand j_x γ t dt`. -/
noncomputable def case3RegTime (j_x γ z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, case3RegIntegrand j_x γ t

/-- Definitional expansion of `case3RegTime`. -/
theorem case3RegTime_def (j_x γ z : ℝ) :
    case3RegTime j_x γ z = ∫ t in (0 : ℝ)..z, case3RegIntegrand j_x γ t := rfl

/-- Half-period turning time `a(j_x, γ)` at which `D(a) = y₁(γ) ^ 2` and `D'(a⁻) = 0`. -/
noncomputable def case3HalfPeriod (j_x γ : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..Real.sqrt (case3Y1 γ),
    2 * Real.sqrt ((case3Y1 γ - z ^ 2) / (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2)))

/-- Definitional expansion of `case3HalfPeriod`. -/
theorem case3HalfPeriod_def (j_x γ : ℝ) :
    case3HalfPeriod j_x γ =
      ∫ z in (0 : ℝ)..Real.sqrt (case3Y1 γ),
        2 * Real.sqrt ((case3Y1 γ - z ^ 2) / (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2))) :=
  rfl

private lemma case3RegIntegrand_den_pos {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) (t : ℝ) :
    0 < 2 * j_x * (case3Y2 γ - case3Y1 γ + t ^ 2) := by
  have hgap : 0 < case3Y2 γ - case3Y1 γ := sub_pos.mpr (case3Y1_lt_case3Y2 hγ)
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  positivity

private lemma case3RegIntegrand_continuous {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    Continuous (case3RegIntegrand j_x γ) := by
  unfold case3RegIntegrand
  refine continuous_const.mul (Real.continuous_sqrt.comp ?_)
  refine (continuous_const.sub (continuous_pow 2)).div ?_ ?_
  · exact continuous_const.mul (continuous_const.add (continuous_pow 2))
  · exact fun t ↦ (case3RegIntegrand_den_pos hj hγ t).ne'

private lemma case3RegIntegrand_pos {j_x γ t : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (ht : t ∈ Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ))) :
    0 < case3RegIntegrand j_x γ t := by
  have hsq_y1 : Real.sqrt (case3Y1 γ) ^ 2 = case3Y1 γ :=
    Real.sq_sqrt (case3Y1_pos hγ).le
  have ht_sq : t ^ 2 < case3Y1 γ := by
    rw [← hsq_y1]
    nlinarith [ht.1, ht.2]
  have hnum : 0 < case3Y1 γ - t ^ 2 := sub_pos.mpr ht_sq
  have hden := case3RegIntegrand_den_pos hj hγ t
  unfold case3RegIntegrand
  exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hnum hden))

private lemma case3RegIntegrand_nonneg (j_x γ t : ℝ) : 0 ≤ case3RegIntegrand j_x γ t := by
  unfold case3RegIntegrand
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

private lemma case3RegTime_continuous {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    Continuous (case3RegTime j_x γ) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (case3RegIntegrand_continuous hj hγ).intervalIntegrable a b) 0

private lemma case3RegTime_hasDerivAt {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) (z : ℝ) :
    HasDerivAt (case3RegTime j_x γ) (case3RegIntegrand j_x γ z) z := by
  have hcont := case3RegIntegrand_continuous hj hγ
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 z)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 z)) hcont.continuousAt

private lemma case3RegTime_neg {j_x γ z : ℝ} :
    case3RegTime j_x γ (-z) = -case3RegTime j_x γ z := by
  unfold case3RegTime
  have heven : (fun t ↦ case3RegIntegrand j_x γ (-t)) = case3RegIntegrand j_x γ := by
    ext t
    simp [case3RegIntegrand]
  have h1 := intervalIntegral.integral_comp_neg (case3RegIntegrand j_x γ) (a := 0) (b := z)
  rw [heven, neg_zero, intervalIntegral.integral_symm 0 (-z)] at h1
  linarith

private lemma case3RegTime_strictMono {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    StrictMonoOn (case3RegTime j_x γ)
      (Icc (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ))) := by
  intro u hu v hv huv
  have hcont := case3RegIntegrand_continuous hj hγ
  have hint0u := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 u
  have hintuv := hcont.intervalIntegrable (μ := MeasureTheory.volume) u v
  have hdiff : case3RegTime j_x γ v - case3RegTime j_x γ u =
      ∫ t in u..v, case3RegIntegrand j_x γ t := by
    unfold case3RegTime
    linarith [intervalIntegral.integral_add_adjacent_intervals hint0u hintuv]
  have hmid : (u + v) / 2 ∈ Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ)) :=
    ⟨by linarith [hu.1], by linarith [hv.2]⟩
  have hpos : 0 < ∫ t in u..v, case3RegIntegrand j_x γ t := by
    refine intervalIntegral.integral_pos huv hcont.continuousOn
      (fun t _ ↦ case3RegIntegrand_nonneg j_x γ t)
      ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, case3RegIntegrand_pos hj hγ hmid⟩
  linarith

/-- Strict positivity `0 < case3HalfPeriod j_x γ` for `j_x > 0` and `γ > 2`. -/
theorem case3HalfPeriod_pos {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    0 < case3HalfPeriod j_x γ := by
  have hr : 0 < Real.sqrt (case3Y1 γ) := Real.sqrt_pos.mpr (case3Y1_pos hγ)
  have hmono := case3RegTime_strictMono hj hγ
  have h0 : case3RegTime j_x γ 0 = 0 := by simp [case3RegTime]
  have hr_eq : case3RegTime j_x γ (Real.sqrt (case3Y1 γ)) = case3HalfPeriod j_x γ := rfl
  rw [← hr_eq, ← h0]
  exact hmono ⟨by linarith, hr.le⟩ ⟨by linarith, le_rfl⟩ hr

private lemma quadTime_continuousOn_Ico_case3Y1 {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ContinuousOn (quadTime j_x γ) (Ico 0 (case3Y1 γ)) := by
  have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
  exact quadTime_continuousOn hj (left_mem_Ico.mpr hy1_pos) (convex_Ico 0 (case3Y1 γ))
    (fun _ h ↦ h.1) (fun _ h ↦ quadPoly_pos_of_lt_case3Y1 hγ h.2) (Ico_mem_nhdsGE hy1_pos)
    (fun _ hy ↦ mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), hy.1.2⟩)
      Ioo_subset_Ico_self)

private lemma quadTime_add_case3RegTime_eq {j_x γ z : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hz : z ∈ Ioc 0 (Real.sqrt (case3Y1 γ))) :
    quadTime j_x γ (case3Y1 γ - z ^ 2) + case3RegTime j_x γ z = case3HalfPeriod j_x γ := by
  let r := Real.sqrt (case3Y1 γ)
  have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
  have hr_sq : r ^ 2 = case3Y1 γ := Real.sq_sqrt hy1_pos.le
  let F : ℝ → ℝ := fun t ↦ quadTime j_x γ (case3Y1 γ - t ^ 2) + case3RegTime j_x γ t
  have hF_cont : ContinuousOn F (Icc z r) := by
    have hmap : MapsTo (fun t : ℝ ↦ case3Y1 γ - t ^ 2) (Icc z r) (Ico 0 (case3Y1 γ)) := by
      intro t ht
      have htz : 0 < t := hz.1.trans_le ht.1
      have ht_sq : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ htz.le ht.2 2
      rw [hr_sq] at ht_sq
      exact ⟨sub_nonneg.mpr ht_sq, sub_lt_self _ (sq_pos_of_pos htz)⟩
    have hq_cont := (quadTime_continuousOn_Ico_case3Y1 hj hγ).comp
      (continuousOn_const.sub (continuousOn_pow 2)) hmap
    exact hq_cont.add (case3RegTime_continuous hj hγ).continuousOn
  have hF_deriv : ∀ t ∈ Ioo z r, HasDerivAt F 0 t := by
    intro t ht
    have ht_pos : 0 < t := hz.1.trans ht.1
    have ht_sq : t ^ 2 < case3Y1 γ := by
      rw [← hr_sq]
      exact pow_lt_pow_left₀ ht.2 ht_pos.le (by norm_num)
    let y := case3Y1 γ - t ^ 2
    have hy_pos : 0 < y := sub_pos.mpr ht_sq
    have hy_lt : y < case3Y1 γ := sub_lt_self _ (sq_pos_of_pos ht_pos)
    have hT_d : HasDerivAt (quadTime j_x γ) (quadIntegrand j_x γ y) y :=
      quadTime_hasDerivAt hj hy_pos.le
        (fun s hs ↦ quadPoly_pos_of_lt_case3Y1 hγ (hs.2.trans_lt hy_lt)) hy_pos
    have hy_d : HasDerivAt (fun u : ℝ ↦ case3Y1 γ - u ^ 2) (-2 * t) t := by
      have hpow := (hasDerivAt_pow 2 t).const_sub (case3Y1 γ)
      convert hpow using 1
      ring
    have hG_d := case3RegTime_hasDerivAt hj hγ t
    have hsum := (hT_d.comp t hy_d).add hG_d
    have hpoly : y ^ 2 - γ * y + 1 = t ^ 2 * (case3Y2 γ - case3Y1 γ + t ^ 2) := by
      rw [quadPoly_eq_mul_roots hγ]
      dsimp only [y]
      ring
    have hden_pos : 0 < 2 * j_x * (case3Y2 γ - case3Y1 γ + t ^ 2) :=
      case3RegIntegrand_den_pos hj hγ t
    have hval : quadIntegrand j_x γ y * (-2 * t) + case3RegIntegrand j_x γ t = 0 := by
      rw [quadIntegrand_def, hpoly]
      have hdiv : y / (2 * j_x * (t ^ 2 * (case3Y2 γ - case3Y1 γ + t ^ 2))) =
          (y / (2 * j_x * (case3Y2 γ - case3Y1 γ + t ^ 2))) * (1 / t ^ 2) := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp [ht_ne]
      rw [hdiv, Real.sqrt_mul (div_nonneg hy_pos.le hden_pos.le),
        Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ht_pos.le]
      unfold case3RegIntegrand
      dsimp only [y]
      have ht_ne : t ≠ 0 := ht_pos.ne'
      field_simp [ht_ne]
      ring
    rw [hval] at hsum
    exact hsum
  have hconst := const_on_Icc_of_deriv_eq_zero hz.2 hF_cont hF_deriv
  have hFr : F r = case3HalfPeriod j_x γ := by
    dsimp only [F]
    rw [hr_sq, sub_self]
    have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
    rw [hT0, zero_add]
    rfl
  dsimp only [F] at hconst
  linarith

/-- Left-hand limit `lim_{y → y₁(γ)⁻} quadTime j_x γ y = case3HalfPeriod j_x γ`. -/
theorem tendsto_quadTime_case3HalfPeriod {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    Tendsto (quadTime j_x γ) (𝓝[<] (case3Y1 γ)) (𝓝 (case3HalfPeriod j_x γ)) := by
  have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
  have hreg_cont : ContinuousAt (case3RegTime j_x γ) 0 :=
    (case3RegTime_continuous hj hγ).continuousAt
  have hreg0 : case3RegTime j_x γ 0 = 0 := by simp [case3RegTime]
  have hlim_sub : Tendsto (fun y : ℝ ↦ Real.sqrt (case3Y1 γ - y)) (𝓝[<] (case3Y1 γ)) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ Real.sqrt (case3Y1 γ - y)) := by fun_prop
    have h1 := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (case3Y1 γ) ≤ 𝓝 _)
    simpa only [sub_self, Real.sqrt_zero] using h1
  have hlim_reg :
      Tendsto (fun y ↦ case3HalfPeriod j_x γ - case3RegTime j_x γ (Real.sqrt (case3Y1 γ - y)))
        (𝓝[<] (case3Y1 γ)) (𝓝 (case3HalfPeriod j_x γ)) := by
    have hcomp := (tendsto_const_nhds (x := case3HalfPeriod j_x γ)).sub
      (hreg_cont.tendsto.comp hlim_sub)
    simpa only [hreg0, sub_zero, Function.comp_def] using hcomp
  refine hlim_reg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hy1_pos] with y hy
  have hy_sub : 0 < case3Y1 γ - y := sub_pos.mpr hy.2
  have hz_pos : 0 < Real.sqrt (case3Y1 γ - y) := Real.sqrt_pos.mpr hy_sub
  have hz_le : Real.sqrt (case3Y1 γ - y) ≤ Real.sqrt (case3Y1 γ) :=
    Real.sqrt_le_sqrt (by linarith [hy.1])
  have heq := quadTime_add_case3RegTime_eq hj hγ ⟨hz_pos, hz_le⟩
  rw [Real.sq_sqrt hy_sub.le] at heq
  have hy_eq : case3Y1 γ - (case3Y1 γ - y) = y := by ring
  rw [hy_eq] at heq
  linarith

/-- Strict upper bound `quadTime j_x γ y < case3HalfPeriod j_x γ` on `[0, y₁(γ))`. -/
theorem quadTime_lt_case3HalfPeriod {j_x γ y : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hy : y ∈ Ico 0 (case3Y1 γ)) : quadTime j_x γ y < case3HalfPeriod j_x γ := by
  have hy_sub : 0 < case3Y1 γ - y := sub_pos.mpr hy.2
  have hz_pos : 0 < Real.sqrt (case3Y1 γ - y) := Real.sqrt_pos.mpr hy_sub
  have hz_le : Real.sqrt (case3Y1 γ - y) ≤ Real.sqrt (case3Y1 γ) :=
    Real.sqrt_le_sqrt (by linarith [hy.1])
  have heq := quadTime_add_case3RegTime_eq hj hγ ⟨hz_pos, hz_le⟩
  rw [Real.sq_sqrt hy_sub.le] at heq
  have hy_eq : case3Y1 γ - (case3Y1 γ - y) = y := by ring
  rw [hy_eq] at heq
  have hmono := case3RegTime_strictMono hj hγ
  have h0 : case3RegTime j_x γ 0 = 0 := by simp [case3RegTime]
  have hreg_pos : 0 < case3RegTime j_x γ (Real.sqrt (case3Y1 γ - y)) := by
    rw [← h0]
    exact hmono ⟨by linarith [Real.sqrt_nonneg (case3Y1 γ)], Real.sqrt_nonneg _⟩
      ⟨by linarith [Real.sqrt_nonneg (case3Y1 γ)], hz_le⟩ hz_pos
  linarith

private lemma quadIntegrand_intervalIntegrable_case3Y1 {j_x γ : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) :
    IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 (case3Y1 γ) := by
  have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
  have hgap : 0 < case3Y2 γ - case3Y1 γ := sub_pos.mpr (case3Y1_lt_case3Y2 hγ)
  let C := Real.sqrt (case3Y1 γ / (2 * j_x * (case3Y2 γ - case3Y1 γ)))
  have h_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ))
      MeasureTheory.volume 0 (case3Y1 γ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h_sub := ((h_rpow.comp_sub_left (case3Y1 γ)).symm).const_mul C
  rw [sub_self, sub_zero] at h_sub
  have h_meas : Measurable (quadIntegrand j_x γ) := by
    rw [show quadIntegrand j_x γ = fun s ↦ Real.sqrt (s / (2 * j_x * (s ^ 2 - γ * s + 1))) from
      funext (quadIntegrand_def j_x γ)]
    refine Real.continuous_sqrt.measurable.comp (measurable_id.div ?_)
    exact measurable_const.mul
      (((measurable_id.pow_const 2).sub (measurable_const.mul measurable_id)).add measurable_const)
  refine h_sub.mono_fun' h_meas.aestronglyMeasurable ?_
  rw [uIoc_of_le hy1_pos.le]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (by rw [quadIntegrand_def]; exact Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hq0 : case3Y1 γ ^ 2 - γ * case3Y1 γ + 1 = 0 := quadPoly_case3Y1 hγ
    rw [quadIntegrand_def, hq0]
    simp
  · have hq_eq : s ^ 2 - γ * s + 1 = (case3Y1 γ - s) * (case3Y2 γ - s) :=
      quadPoly_eq_mul_roots hγ s
    have hy1s : 0 < case3Y1 γ - s := sub_pos.mpr hs_lt
    have hy2s : case3Y2 γ - case3Y1 γ ≤ case3Y2 γ - s := by linarith
    have hden_le : 2 * j_x * (case3Y2 γ - case3Y1 γ) * (case3Y1 γ - s) ≤
        2 * j_x * (s ^ 2 - γ * s + 1) := by
      rw [hq_eq]
      have h1 : 2 * j_x * (case3Y2 γ - case3Y1 γ) ≤ 2 * j_x * (case3Y2 γ - s) := by gcongr
      have h2 := mul_le_mul_of_nonneg_right h1 hy1s.le
      linarith
    have hfrac : s / (2 * j_x * (s ^ 2 - γ * s + 1)) ≤
        (case3Y1 γ / (2 * j_x * (case3Y2 γ - case3Y1 γ))) * (case3Y1 γ - s)⁻¹ := by
      have h1 : s / (2 * j_x * (s ^ 2 - γ * s + 1)) ≤
          s / (2 * j_x * (case3Y2 γ - case3Y1 γ) * (case3Y1 γ - s)) :=
        div_le_div_of_nonneg_left hs.1.le (by positivity) hden_le
      have h2 : s / (2 * j_x * (case3Y2 γ - case3Y1 γ) * (case3Y1 γ - s)) ≤
          case3Y1 γ / (2 * j_x * (case3Y2 γ - case3Y1 γ) * (case3Y1 γ - s)) :=
        div_le_div_of_nonneg_right hs.2 (by positivity)
      have h3 : case3Y1 γ / (2 * j_x * (case3Y2 γ - case3Y1 γ) * (case3Y1 γ - s)) =
          (case3Y1 γ / (2 * j_x * (case3Y2 γ - case3Y1 γ))) * (case3Y1 γ - s)⁻¹ := by
        field_simp
      linarith
    have hsq := Real.sqrt_le_sqrt hfrac
    have hinv_eq : (Real.sqrt (case3Y1 γ - s))⁻¹ = (case3Y1 γ - s) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy1s.le]
      norm_num
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, hinv_eq] at hsq
    simpa only [quadIntegrand_def, Function.comp_apply, C] using hsq

/-- Equality `quadTime j_x γ (y₁(γ)) = case3HalfPeriod j_x γ` at the turning point `y₁(γ)`. -/
theorem quadTime_case3Y1_eq_case3HalfPeriod {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    quadTime j_x γ (case3Y1 γ) = case3HalfPeriod j_x γ := by
  have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
  have hcont : ContinuousOn (quadTime j_x γ) (Icc 0 (case3Y1 γ)) := by
    change ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, quadIntegrand j_x γ s) (Icc 0 (case3Y1 γ))
    rw [← uIcc_of_le hy1_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (quadIntegrand_intervalIntegrable_case3Y1 hj hγ) left_mem_uIcc
  have hlim1 : Tendsto (quadTime j_x γ) (𝓝[<] (case3Y1 γ)) (𝓝 (quadTime j_x γ (case3Y1 γ))) := by
    have hmem : Icc 0 (case3Y1 γ) ∈ 𝓝[<] (case3Y1 γ) :=
      mem_of_superset (Ioo_mem_nhdsLT hy1_pos) (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    exact (hcont (case3Y1 γ) (right_mem_Icc.mpr hy1_pos.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
  exact tendsto_nhds_unique hlim1 (tendsto_quadTime_case3HalfPeriod hj hγ)

/-- Continuity of `quadTime j_x γ` on the closed turning-point interval `[0, y₁(γ)]`. -/
theorem quadTime_continuousOn_Icc_case3Y1 {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ContinuousOn (quadTime j_x γ) (Icc 0 (case3Y1 γ)) := by
  change ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, quadIntegrand j_x γ s) (Icc 0 (case3Y1 γ))
  rw [← uIcc_of_le (case3Y1_pos hγ).le]
  exact intervalIntegral.continuousOn_primitive_interval'
    (quadIntegrand_intervalIntegrable_case3Y1 hj hγ) left_mem_uIcc

/-- Uniform upper bound `quadTime j_x γ y ≤ case3HalfPeriod j_x γ` on `[0, y₁(γ)]`. -/
theorem quadTime_le_case3HalfPeriod {j_x γ y : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hy : y ∈ Icc 0 (case3Y1 γ)) : quadTime j_x γ y ≤ case3HalfPeriod j_x γ := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · exact (quadTime_case3Y1_eq_case3HalfPeriod hj hγ).le
  · exact (quadTime_lt_case3HalfPeriod hj hγ ⟨hy.1, hlt⟩).le

/-! ### Case 3 (`γ > 2`) periodic potential and regularity -/

/-- Regularized turning-point inverse coordinate `z(ξ)` on `(-a, a)`. -/
noncomputable def case3RegInv (j_x γ : ℝ) : ℝ → ℝ :=
  Function.invFunOn (case3RegTime j_x γ) (Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ)))

/-- Definitional expansion of `case3RegInv`. -/
theorem case3RegInv_def (j_x γ : ℝ) :
    case3RegInv j_x γ =
      Function.invFunOn (case3RegTime j_x γ)
        (Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ))) :=
  rfl

/-- Canonical `2 * case3HalfPeriod j_x γ`-periodic `C^1` extension for Case 3 (`γ > 2`), defined
via the regularized turning-point coordinate `z(ξ)` on `(0, 2a)` and extended periodically by
`x - 2 a ⌊x / (2 a)⌋`. -/
noncomputable def case3PeriodicPotential (j_x γ x : ℝ) : ℝ :=
  let a := case3HalfPeriod j_x γ
  let t := x - (2 * a) * ↑⌊x / (2 * a)⌋
  if 0 < t ∧ t < 2 * a then (case3Y1 γ - case3RegInv j_x γ (a - t) ^ 2) ^ 2 else 0

/-- Definitional expansion of `case3PeriodicPotential`. -/
theorem case3PeriodicPotential_def (j_x γ x : ℝ) :
    case3PeriodicPotential j_x γ x =
      let a := case3HalfPeriod j_x γ
      let t := x - (2 * a) * ↑⌊x / (2 * a)⌋
      if 0 < t ∧ t < 2 * a then (case3Y1 γ - case3RegInv j_x γ (a - t) ^ 2) ^ 2 else 0 :=
  rfl

private lemma case3RegTime_map_Ioo {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    MapsTo (case3RegTime j_x γ) (Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ)))
      (Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) := by
  let r := Real.sqrt (case3Y1 γ)
  let a := case3HalfPeriod j_x γ
  have hmono := case3RegTime_strictMono hj hγ
  have hr_eq : case3RegTime j_x γ r = a := rfl
  have hnr_eq : case3RegTime j_x γ (-r) = -a := by rw [case3RegTime_neg, hr_eq]
  intro z hz
  have h1 : -a < case3RegTime j_x γ z := by
    rw [← hnr_eq]
    exact hmono ⟨le_rfl, by linarith [hz.1, hz.2]⟩ ⟨hz.1.le, hz.2.le⟩ hz.1
  have h2 : case3RegTime j_x γ z < a := by
    rw [← hr_eq]
    exact hmono ⟨hz.1.le, hz.2.le⟩ ⟨by linarith [hz.1, hz.2], le_rfl⟩ hz.2
  exact ⟨h1, h2⟩

private lemma case3RegTime_surj_Ioo {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    SurjOn (case3RegTime j_x γ) (Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ)))
      (Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) := by
  let r := Real.sqrt (case3Y1 γ)
  let a := case3HalfPeriod j_x γ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (case3Y1_pos hγ)
  have hcont : ContinuousOn (case3RegTime j_x γ) (Icc (-r) r) :=
    (case3RegTime_continuous hj hγ).continuousOn
  have hr_eq : case3RegTime j_x γ r = a := rfl
  have hnr_eq : case3RegTime j_x γ (-r) = -a := by rw [case3RegTime_neg, hr_eq]
  intro ξ hξ
  obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hcont
    (by rw [hnr_eq, hr_eq]; exact ⟨hξ.1.le, hξ.2.le⟩)
  have h1 : -r < z := by
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · rw [hnr_eq] at hz_eq; linarith [hξ.1]
    · exact hlt
  have h2 : z < r := by
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · rw [hr_eq] at hz_eq; linarith [hξ.2]
    · exact hlt
  exact ⟨z, ⟨h1, h2⟩, hz_eq⟩

private lemma case3RegInv_mem {j_x γ ξ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hξ : ξ ∈ Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) :
    case3RegInv j_x γ ξ ∈ Ioo (-Real.sqrt (case3Y1 γ)) (Real.sqrt (case3Y1 γ)) ∧
      case3RegTime j_x γ (case3RegInv j_x γ ξ) = ξ := by
  have hsurj := case3RegTime_surj_Ioo hj hγ
  exact ⟨Function.invFunOn_mem (hsurj hξ), Function.invFunOn_eq (hsurj hξ)⟩

private lemma case3RegInv_zero {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    case3RegInv j_x γ 0 = 0 := by
  have hr_pos : 0 < Real.sqrt (case3Y1 γ) := Real.sqrt_pos.mpr (case3Y1_pos hγ)
  have hmono := (case3RegTime_strictMono hj hγ).mono Ioo_subset_Icc_self
  have h0 : case3RegTime j_x γ 0 = 0 := by simp [case3RegTime]
  simpa [h0, case3RegInv] using hmono.injOn.leftInvOn_invFunOn ⟨by linarith, hr_pos⟩

private lemma case3RegInv_neg {j_x γ ξ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hξ : ξ ∈ Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) :
    case3RegInv j_x γ (-ξ) = -case3RegInv j_x γ ξ := by
  have hmono := (case3RegTime_strictMono hj hγ).mono Ioo_subset_Icc_self
  have h1 := case3RegInv_mem hj hγ hξ
  have hneg : -ξ ∈ Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ) :=
    ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have h2 := case3RegInv_mem hj hγ hneg
  apply hmono.injOn h2.1 ⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩
  rw [h2.2, case3RegTime_neg, h1.2]

private lemma case3RegInv_contDiffOn_two {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ContDiffOn ℝ 2 (case3RegInv j_x γ)
      (Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) := by
  let r := Real.sqrt (case3Y1 γ)
  let a := case3HalfPeriod j_x γ
  have hmono := (case3RegTime_strictMono hj hγ).mono Ioo_subset_Icc_self
  have hmap := case3RegTime_map_Ioo hj hγ
  have hsurj := case3RegTime_surj_Ioo hj hγ
  have hinv_maps : MapsTo (case3RegInv j_x γ) (Ioo (-a) a) (Ioo (-r) r) :=
    fun ξ hξ ↦ (case3RegInv_mem hj hγ hξ).1
  have hf_deriv : ∀ z ∈ Ioo (-r) r,
      HasDerivAt (case3RegTime j_x γ) (case3RegIntegrand j_x γ z) z :=
    fun z _ ↦ case3RegTime_hasDerivAt hj hγ z
  have hf'_ne : ∀ z ∈ Ioo (-r) r, case3RegIntegrand j_x γ z ≠ 0 :=
    fun z hz ↦ (case3RegIntegrand_pos hj hγ hz).ne'
  have hf'_c1 : ContDiffOn ℝ 1 (fun z ↦ (case3RegIntegrand j_x γ z)⁻¹) (Ioo (-r) r) := by
    let F : ℝ → ℝ := fun z ↦
      Real.sqrt (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2) / (case3Y1 γ - z ^ 2)) / 2
    have hsq_y1 : r ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
    have heq : EqOn (fun z ↦ (case3RegIntegrand j_x γ z)⁻¹) F (Ioo (-r) r) := by
      intro z hz
      have hz_sq : z ^ 2 < case3Y1 γ := by rw [← hsq_y1]; nlinarith [hz.1, hz.2]
      have hnum : 0 < case3Y1 γ - z ^ 2 := sub_pos.mpr hz_sq
      have hden := case3RegIntegrand_den_pos hj hγ z
      dsimp only [F, case3RegIntegrand]
      rw [mul_inv, ← Real.sqrt_inv, inv_div]
      ring
    have hnum_c1 : ContDiffOn ℝ 1
        (fun z : ℝ ↦ 2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2)) (Ioo (-r) r) :=
      contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_id.pow 2))
    have hden_c1 : ContDiffOn ℝ 1 (fun z : ℝ ↦ case3Y1 γ - z ^ 2) (Ioo (-r) r) :=
      contDiffOn_const.sub (contDiffOn_id.pow 2)
    have hrat_c1 := hnum_c1.div hden_c1 (fun z hz ↦ by
      have hz_sq : z ^ 2 < case3Y1 γ := by rw [← hsq_y1]; nlinarith [hz.1, hz.2]
      exact (sub_pos.mpr hz_sq).ne')
    have hF_c1 : ContDiffOn ℝ 1 F (Ioo (-r) r) := by
      refine (hrat_c1.sqrt (fun z hz ↦ ?_)).div_const 2
      have hz_sq : z ^ 2 < case3Y1 γ := by rw [← hsq_y1]; nlinarith [hz.1, hz.2]
      exact div_ne_zero (case3RegIntegrand_den_pos hj hγ z).ne' (sub_pos.mpr hz_sq).ne'
    exact hF_c1.congr heq
  exact invFunOn_contDiffOn_two isOpen_Ioo isOpen_Ioo Subset.rfl Subset.rfl hmono hmap hsurj
    hinv_maps hf_deriv hf'_ne hf'_c1

private lemma case3RegInv_hasDerivAt {j_x γ ξ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hξ : ξ ∈ Ioo (-case3HalfPeriod j_x γ) (case3HalfPeriod j_x γ)) :
    HasDerivAt (case3RegInv j_x γ)
      (case3RegIntegrand j_x γ (case3RegInv j_x γ ξ))⁻¹ ξ := by
  have hmono := (case3RegTime_strictMono hj hγ).mono Ioo_subset_Icc_self
  have hmap := case3RegTime_map_Ioo hj hγ
  have hsurj := case3RegTime_surj_Ioo hj hγ
  have hz := (case3RegInv_mem hj hγ hξ).1
  exact invFunOn_hasDerivAt hmono hmap hsurj (isOpen_Ioo.mem_nhds hξ) (isOpen_Ioo.mem_nhds hz)
    (case3RegTime_hasDerivAt hj hγ _) (case3RegIntegrand_pos hj hγ hz).ne'

private lemma case3RegInv_pos_of_pos {j_x γ ξ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hξ : ξ ∈ Ioo 0 (case3HalfPeriod j_x γ)) : 0 < case3RegInv j_x γ ξ := by
  have hmono := (case3RegTime_strictMono hj hγ).mono Ioo_subset_Icc_self
  have hsurj := case3RegTime_surj_Ioo hj hγ
  have ha := case3HalfPeriod_pos hj hγ
  have hinv_mono := invFunOn_strictMonoOn hmono hsurj
  rw [← case3RegInv_zero hj hγ]
  unfold case3RegInv
  exact hinv_mono ⟨by linarith, ha⟩ ⟨by linarith [hξ.1], hξ.2⟩ hξ.1

/-- Periodicity `case3PeriodicPotential j_x γ (x + 2 * a) = case3PeriodicPotential j_x γ x`. -/
theorem case3PeriodicPotential_periodic (j_x γ : ℝ) :
    Function.Periodic (case3PeriodicPotential j_x γ) (2 * case3HalfPeriod j_x γ) := by
  intro x
  by_cases ha0 : case3HalfPeriod j_x γ = 0
  · simp [case3PeriodicPotential, ha0]
  · have h2a : 2 * case3HalfPeriod j_x γ ≠ 0 := mul_ne_zero two_ne_zero ha0
    have hmod : (x + 2 * case3HalfPeriod j_x γ) -
        (2 * case3HalfPeriod j_x γ) * ↑⌊(x + 2 * case3HalfPeriod j_x γ) /
          (2 * case3HalfPeriod j_x γ)⌋ =
        x - (2 * case3HalfPeriod j_x γ) * ↑⌊x / (2 * case3HalfPeriod j_x γ)⌋ := by
      rw [add_div, div_self h2a, Int.floor_add_one]
      push_cast
      ring
    simp only [case3PeriodicPotential, hmod]

/-- Explicit formula for `case3PeriodicPotential` on `(0, 2 * a)`. -/
theorem case3PeriodicPotential_eq_on_Ioo {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Ioo 0 (2 * case3HalfPeriod j_x γ)) :
    case3PeriodicPotential j_x γ x =
      (case3Y1 γ - case3RegInv j_x γ (case3HalfPeriod j_x γ - x) ^ 2) ^ 2 := by
  have h2a_pos : 0 < 2 * case3HalfPeriod j_x γ := mul_pos two_pos (case3HalfPeriod_pos hj hγ)
  have hfl : ⌊x / (2 * case3HalfPeriod j_x γ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hx.1.le h2a_pos.le, (div_lt_one h2a_pos).mpr hx.2⟩
  rw [case3PeriodicPotential_def]
  dsimp only
  rw [hfl, Int.cast_zero, mul_zero, sub_zero, ite_eq_left_iff]
  intro hnot
  exact absurd hx hnot

/-- Value `case3PeriodicPotential j_x γ 0 = 0`. -/
theorem case3PeriodicPotential_zero (j_x γ : ℝ) :
    case3PeriodicPotential j_x γ 0 = 0 := by
  rw [case3PeriodicPotential_def]
  simp

/-- Nonnegativity `0 ≤ case3PeriodicPotential j_x γ x`. -/
theorem case3PeriodicPotential_nonneg (j_x γ x : ℝ) :
    0 ≤ case3PeriodicPotential j_x γ x := by
  rw [case3PeriodicPotential_def]
  dsimp only
  split_ifs <;> positivity

private lemma case3PeriodicPotential_symm {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Icc 0 (2 * case3HalfPeriod j_x γ)) :
    case3PeriodicPotential j_x γ (2 * case3HalfPeriod j_x γ - x) =
      case3PeriodicPotential j_x γ x := by
  let a := case3HalfPeriod j_x γ
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [sub_zero]
    simpa only [zero_add] using case3PeriodicPotential_periodic j_x γ 0
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [sub_self]
    simpa only [zero_add] using (case3PeriodicPotential_periodic j_x γ 0).symm
  rw [case3PeriodicPotential_eq_on_Ioo hj hγ ⟨hx_pos, hx_lt⟩,
    case3PeriodicPotential_eq_on_Ioo hj hγ ⟨by linarith, by linarith⟩]
  have hξ : a - x ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
  have hneg_eq : a - (2 * a - x) = -(a - x) := by ring
  rw [hneg_eq, case3RegInv_neg hj hγ hξ, neg_sq]

/-- Quadrature identity `quadTime j_x γ (√(case3PeriodicPotential j_x γ x)) = x` on `(0, a)`. -/
theorem case3PeriodicPotential_eq_quadTime_inv {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Ioo 0 (case3HalfPeriod j_x γ)) :
    let Y := Real.sqrt (case3PeriodicPotential j_x γ x)
    Y ∈ Ioo 0 (case3Y1 γ) ∧ quadTime j_x γ Y = x := by
  let a := case3HalfPeriod j_x γ
  let r := Real.sqrt (case3Y1 γ)
  have ha := case3HalfPeriod_pos hj hγ
  have hbase := case3PeriodicPotential_eq_on_Ioo hj hγ ⟨hx.1, by linarith [hx.2, ha]⟩
  have hξ : a - x ∈ Ioo 0 a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz_mem := (case3RegInv_mem hj hγ ⟨by linarith [hξ.1, ha], hξ.2⟩).1
  have hz_eq := (case3RegInv_mem hj hγ ⟨by linarith [hξ.1, ha], hξ.2⟩).2
  have hz_pos : 0 < case3RegInv j_x γ (a - x) := case3RegInv_pos_of_pos hj hγ hξ
  have hr_sq : r ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
  have hz_sq_lt : case3RegInv j_x γ (a - x) ^ 2 < case3Y1 γ := by
    rw [← hr_sq]
    exact pow_lt_pow_left₀ hz_mem.2 hz_pos.le (by norm_num)
  let Y₀ := case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2
  have hY₀_pos : 0 < Y₀ := sub_pos.mpr hz_sq_lt
  have hY₀_lt : Y₀ < case3Y1 γ := sub_lt_self _ (sq_pos_of_pos hz_pos)
  have hsq : Real.sqrt (case3PeriodicPotential j_x γ x) = Y₀ := by
    rw [hbase, Real.sqrt_sq hY₀_pos.le]
  rw [hsq]
  refine ⟨⟨hY₀_pos, hY₀_lt⟩, ?_⟩
  have hadd := quadTime_add_case3RegTime_eq hj hγ ⟨hz_pos, hz_mem.2.le⟩
  rw [hz_eq] at hadd
  change quadTime j_x γ Y₀ + (a - x) = a at hadd
  linarith

/-- Strict positivity of `case3PeriodicPotential` on `(0, 2 * a)`. -/
theorem case3PeriodicPotential_pos_Ioo {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Ioo 0 (2 * case3HalfPeriod j_x γ)) :
    0 < case3PeriodicPotential j_x γ x := by
  let a := case3HalfPeriod j_x γ
  rw [case3PeriodicPotential_eq_on_Ioo hj hγ hx]
  have hξ : a - x ∈ Ioo (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz_mem := (case3RegInv_mem hj hγ hξ).1
  have hr_sq : Real.sqrt (case3Y1 γ) ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
  have hz_sq_lt : case3RegInv j_x γ (a - x) ^ 2 < case3Y1 γ := by
    rw [← hr_sq]
    nlinarith [hz_mem.1, hz_mem.2]
  exact sq_pos_of_pos (sub_pos.mpr hz_sq_lt)

/-- `C^2` regularity of `case3PeriodicPotential` on `(0, 2 * a)`. -/
theorem case3PeriodicPotential_contDiffOn_two_Ioo {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ContDiffOn ℝ 2 (case3PeriodicPotential j_x γ) (Ioo 0 (2 * case3HalfPeriod j_x γ)) := by
  let a := case3HalfPeriod j_x γ
  have hZ_c2 := case3RegInv_contDiffOn_two hj hγ
  have hmap : MapsTo (fun x : ℝ ↦ a - x) (Ioo 0 (2 * a)) (Ioo (-a) a) :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp : ContDiffOn ℝ 2 (fun x : ℝ ↦ case3RegInv j_x γ (a - x)) (Ioo 0 (2 * a)) :=
    hZ_c2.comp (contDiffOn_const.sub contDiffOn_id) hmap
  have hD_c2 : ContDiffOn ℝ 2
      (fun x : ℝ ↦ (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) ^ 2) (Ioo 0 (2 * a)) :=
    (contDiffOn_const.sub (hcomp.pow 2)).pow 2
  exact hD_c2.congr (fun x hx ↦ case3PeriodicPotential_eq_on_Ioo hj hγ hx)

private lemma case3PeriodicPotential_deriv_Ioo {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Ioo 0 (2 * case3HalfPeriod j_x γ)) :
    HasDerivAt (case3PeriodicPotential j_x γ)
      (2 * case3RegInv j_x γ (case3HalfPeriod j_x γ - x) *
        Real.sqrt (2 * j_x * (case3Y1 γ - case3RegInv j_x γ (case3HalfPeriod j_x γ - x) ^ 2) *
          (case3Y2 γ - case3Y1 γ + case3RegInv j_x γ (case3HalfPeriod j_x γ - x) ^ 2))) x := by
  let a := case3HalfPeriod j_x γ
  let G : ℝ → ℝ := fun t ↦ (case3Y1 γ - case3RegInv j_x γ (a - t) ^ 2) ^ 2
  have hG_eq : G =ᶠ[𝓝 x] case3PeriodicPotential j_x γ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (case3PeriodicPotential_eq_on_Ioo hj hγ ht).symm
  have hxξ : a - x ∈ Ioo (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd_sub : HasDerivAt (fun u : ℝ ↦ a - u) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x a).fun_sub (hasDerivAt_id' x)
  have hz_d : HasDerivAt (fun u ↦ case3RegInv j_x γ (a - u))
      (-(case3RegIntegrand j_x γ (case3RegInv j_x γ (a - x)))⁻¹) x := by
    have hcomp : HasDerivAt (case3RegInv j_x γ ∘ fun u ↦ a - u)
        ((case3RegIntegrand j_x γ (case3RegInv j_x γ (a - x)))⁻¹ * -1) x :=
      (case3RegInv_hasDerivAt hj hγ hxξ).comp x hd_sub
    simpa only [Function.comp_def, mul_neg_one] using hcomp
  have hG_d : HasDerivAt G (4 * (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) *
      case3RegInv j_x γ (a - x) *
      (case3RegIntegrand j_x γ (case3RegInv j_x γ (a - x)))⁻¹) x := by
    have h1 := ((hz_d.fun_pow 2).const_sub (case3Y1 γ)).fun_pow 2
    convert h1 using 1
    ring
  have hz_mem := (case3RegInv_mem hj hγ hxξ).1
  have hr_sq : Real.sqrt (case3Y1 γ) ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
  have hz_sq_lt : case3RegInv j_x γ (a - x) ^ 2 < case3Y1 γ := by
    rw [← hr_sq]
    nlinarith [hz_mem.1, hz_mem.2]
  have hY_pos : 0 < case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2 := sub_pos.mpr hz_sq_lt
  have hp_pos := case3RegIntegrand_den_pos hj hγ (case3RegInv j_x γ (a - x))
  have hval : 4 * (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) *
      case3RegInv j_x γ (a - x) *
      (case3RegIntegrand j_x γ (case3RegInv j_x γ (a - x)))⁻¹ =
      2 * case3RegInv j_x γ (a - x) *
        Real.sqrt (2 * j_x * (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) *
          (case3Y2 γ - case3Y1 γ + case3RegInv j_x γ (a - x) ^ 2)) := by
    unfold case3RegIntegrand
    rw [mul_inv, ← Real.sqrt_inv, inv_div]
    have hmul_sq : (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) *
        Real.sqrt (2 * j_x * (case3Y2 γ - case3Y1 γ + case3RegInv j_x γ (a - x) ^ 2) /
          (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2)) =
        Real.sqrt (2 * j_x * (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) *
          (case3Y2 γ - case3Y1 γ + case3RegInv j_x γ (a - x) ^ 2)) := by
      nth_rw 1 [← Real.sqrt_sq hY_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      have hne : case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2 ≠ 0 := hY_pos.ne'
      field_simp [hne]
    rw [← hmul_sq]
    ring
  rw [hval] at hG_d
  exact hG_d.congr_of_eventuallyEq hG_eq.symm

/-- `case3PeriodicPotential` satisfies `\eqref{DU}` on `(0, 2 * a)`. -/
theorem case3PeriodicPotential_ode_Ioo {j_x γ x : ℝ} (hj : 0 < j_x) (hγ : 2 < γ)
    (hx : x ∈ Ioo 0 (2 * case3HalfPeriod j_x γ)) :
    deriv (deriv (case3PeriodicPotential j_x γ)) x =
      j_x * (6 * Real.sqrt (case3PeriodicPotential j_x γ x) +
        2 / Real.sqrt (case3PeriodicPotential j_x γ x) - 4 * γ) := by
  let a := case3HalfPeriod j_x γ
  let ξ := a - x
  have hξ : ξ ∈ Ioo (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz_mem := (case3RegInv_mem hj hγ hξ).1
  let z := case3RegInv j_x γ ξ
  have hr_sq : Real.sqrt (case3Y1 γ) ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
  have hz_sq_lt : z ^ 2 < case3Y1 γ := by
    rw [← hr_sq]
    nlinarith [hz_mem.1, hz_mem.2]
  let Y₀ := case3Y1 γ - z ^ 2
  have hY₀_pos : 0 < Y₀ := sub_pos.mpr hz_sq_lt
  have hgap : 0 < case3Y2 γ - case3Y1 γ + z ^ 2 := by
    have := sub_pos.mpr (case3Y1_lt_case3Y2 hγ)
    linarith [sq_nonneg z]
  have hp_pos : 0 < 2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2) :=
    case3RegIntegrand_den_pos hj hγ z
  have hGx_sqrt : Real.sqrt (case3PeriodicPotential j_x γ x) = Y₀ := by
    rw [case3PeriodicPotential_eq_on_Ioo hj hγ hx, Real.sqrt_sq hY₀_pos.le]
  rw [hGx_sqrt]
  have hd_sub : HasDerivAt (fun u : ℝ ↦ a - u) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x a).fun_sub (hasDerivAt_id' x)
  have hz_d : HasDerivAt (fun u ↦ case3RegInv j_x γ (a - u))
      (-(case3RegIntegrand j_x γ z)⁻¹) x := by
    have hcomp : HasDerivAt (case3RegInv j_x γ ∘ fun u ↦ a - u)
        ((case3RegIntegrand j_x γ z)⁻¹ * -1) x :=
      (case3RegInv_hasDerivAt hj hγ hξ).comp x hd_sub
    simpa only [Function.comp_def, mul_neg_one] using hcomp
  let H : ℝ → ℝ := fun u ↦ 2 * u * Real.sqrt (2 * j_x * (case3Y1 γ - u ^ 2) *
    (case3Y2 γ - case3Y1 γ + u ^ 2))
  have hH_eq : (fun t ↦ H (case3RegInv j_x γ (a - t))) =ᶠ[𝓝 x]
      deriv (case3PeriodicPotential j_x γ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (case3PeriodicPotential_deriv_Ioo hj hγ ht).deriv.symm
  let Q : ℝ → ℝ := fun u ↦ 2 * j_x * (case3Y1 γ - u ^ 2) * (case3Y2 γ - case3Y1 γ + u ^ 2)
  have hQ_pos : 0 < Q z := mul_pos (mul_pos (mul_pos two_pos hj) hY₀_pos) hgap
  have hQ_d : HasDerivAt Q
      (2 * j_x * (-2 * z) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
        2 * j_x * (case3Y1 γ - z ^ 2) * (2 * z)) z := by
    have h1 := ((hasDerivAt_pow 2 z).const_sub (case3Y1 γ)).const_mul (2 * j_x)
    have h2 := (hasDerivAt_pow 2 z).const_add (case3Y2 γ - case3Y1 γ)
    convert h1.mul h2 using 1
    ring
  have hH_d : HasDerivAt H
      (2 * Real.sqrt (Q z) + 2 * z *
        ((2 * j_x * (-2 * z) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
          2 * j_x * (case3Y1 γ - z ^ 2) * (2 * z)) / (2 * Real.sqrt (Q z)))) z := by
    have hid := (hasDerivAt_id' z).const_mul 2
    convert hid.mul (hQ_d.sqrt hQ_pos.ne') using 1
    ring
  have hcomp_d : HasDerivAt (fun t ↦ H (case3RegInv j_x γ (a - t)))
      ((2 * Real.sqrt (Q z) + 2 * z *
          ((2 * j_x * (-2 * z) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
            2 * j_x * (case3Y1 γ - z ^ 2) * (2 * z)) / (2 * Real.sqrt (Q z)))) *
        (-(case3RegIntegrand j_x γ z)⁻¹)) x := by
    have hc := HasDerivAt.comp x hH_d hz_d
    simpa only [Function.comp_def] using hc
  have hdd_eq := (hcomp_d.congr_of_eventuallyEq hH_eq.symm).deriv
  rw [hdd_eq]
  have hreg_z : case3RegIntegrand j_x γ z =
      2 * Real.sqrt (Q z) / (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2)) := by
    have hden_ne := hp_pos.ne'
    have hmul : (case3Y1 γ - z ^ 2) / (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2)) =
        Q z / (2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2)) ^ 2 := by
      dsimp only [Q]
      field_simp [hden_ne]
    unfold case3RegIntegrand
    rw [hmul, Real.sqrt_div hQ_pos.le, Real.sqrt_sq hp_pos.le]
    ring
  have hsqQ_ne : Real.sqrt (Q z) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  have hden_ne : 2 * j_x * (case3Y2 γ - case3Y1 γ + z ^ 2) ≠ 0 := hp_pos.ne'
  have hY₀_ne : Y₀ ≠ 0 := hY₀_pos.ne'
  have hadd := case3Y1_add_case3Y2 γ
  have hsqQ_sq : Real.sqrt (Q z) ^ 2 = Q z := Real.sq_sqrt hQ_pos.le
  rw [hreg_z]
  field_simp [hsqQ_ne, hden_ne, hY₀_ne]
  rw [hsqQ_sq]
  dsimp only [Q, Y₀]
  have hpoly2 : (case3Y1 γ - z ^ 2) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
      z ^ 2 * (-(case3Y2 γ - case3Y1 γ + z ^ 2) + (case3Y1 γ - z ^ 2)) =
      -(3 * (case3Y1 γ - z ^ 2) ^ 2 + 1 - 2 * γ * (case3Y1 γ - z ^ 2)) := by
    have hdiff : case3Y2 γ - case3Y1 γ + z ^ 2 = γ - 2 * case3Y1 γ + z ^ 2 := by linarith
    rw [hdiff]
    have hy1 := quadPoly_case3Y1 hγ
    linear_combination hy1
  have hlhs :
      -(2 * (case3Y2 γ - case3Y1 γ + z ^ 2) *
        (2 * j_x * (case3Y1 γ - z ^ 2) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
          2 * z ^ 2 * j_x * (-(case3Y2 γ - case3Y1 γ + z ^ 2) + (case3Y1 γ - z ^ 2))) *
        (case3Y1 γ - z ^ 2)) =
      -4 * j_x * (case3Y1 γ - z ^ 2) * (case3Y2 γ - case3Y1 γ + z ^ 2) *
        ((case3Y1 γ - z ^ 2) * (case3Y2 γ - case3Y1 γ + z ^ 2) +
          z ^ 2 * (-(case3Y2 γ - case3Y1 γ + z ^ 2) + (case3Y1 γ - z ^ 2))) := by
    ring
  rw [hlhs, hpoly2]
  ring

/-- Value `case3PeriodicPotential j_x γ (case3HalfPeriod j_x γ) = case3Y1 γ ^ 2`. -/
theorem case3PeriodicPotential_at_halfPeriod {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    case3PeriodicPotential j_x γ (case3HalfPeriod j_x γ) = case3Y1 γ ^ 2 := by
  have ha := case3HalfPeriod_pos hj hγ
  rw [case3PeriodicPotential_eq_on_Ioo hj hγ ⟨ha, by linarith⟩, sub_self, case3RegInv_zero hj hγ]
  norm_num

/-- Turning-point derivative `HasDerivAt (case3PeriodicPotential j_x γ) 0 a`. -/
theorem case3PeriodicPotential_deriv_at_halfPeriod {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    HasDerivAt (case3PeriodicPotential j_x γ) 0 (case3HalfPeriod j_x γ) := by
  have ha := case3HalfPeriod_pos hj hγ
  have hd := case3PeriodicPotential_deriv_Ioo hj hγ ⟨ha, by linarith⟩
  rw [sub_self, case3RegInv_zero hj hγ, mul_zero, zero_mul] at hd
  exact hd

private lemma case3PeriodicPotential_tendsto_zero_right {j_x γ : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) :
    Tendsto (case3PeriodicPotential j_x γ) (𝓝[>] 0) (𝓝 0) := by
  let a := case3HalfPeriod j_x γ
  let r := Real.sqrt (case3Y1 γ)
  have ha := case3HalfPeriod_pos hj hγ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (case3Y1_pos hγ)
  have hr_sq : r ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
  have hlim_z : Tendsto (fun x ↦ case3RegInv j_x γ (a - x)) (𝓝[>] 0) (𝓝 r) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ε' := min ε r
    have hε'_pos : 0 < ε' := lt_min hε hr_pos
    have hmem : r - ε' ∈ Icc (-r) r := ⟨by linarith [min_le_right ε r], by linarith⟩
    have hG_lt : case3RegTime j_x γ (r - ε') < a := by
      have hr_eq : case3RegTime j_x γ r = a := rfl
      rw [← hr_eq]
      exact case3RegTime_strictMono hj hγ hmem ⟨by linarith, le_rfl⟩ (by linarith)
    refine ⟨min (a - case3RegTime j_x γ (r - ε')) (2 * a),
      lt_min (sub_pos.mpr hG_lt) (mul_pos two_pos ha), fun x hx hdist ↦ ?_⟩
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hdist' : x < min (a - case3RegTime j_x γ (r - ε')) (2 * a) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
      exact hdist
    have hx_lt_2a : x < 2 * a := hdist'.trans_le (min_le_right _ _)
    have hξ : a - x ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
    have hz_mem := (case3RegInv_mem hj hγ hξ).1
    have hz_eq := (case3RegInv_mem hj hγ hξ).2
    have hG_gt : case3RegTime j_x γ (r - ε') <
        case3RegTime j_x γ (case3RegInv j_x γ (a - x)) := by
      rw [hz_eq]
      linarith [hdist'.trans_le (min_le_left _ _)]
    have hz_gt : r - ε' < case3RegInv j_x γ (a - x) := by
      by_contra hle
      push Not at hle
      have hle' := (case3RegTime_strictMono hj hγ).monotoneOn
        ⟨hz_mem.1.le, hz_mem.2.le⟩ hmem hle
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz_mem.2, min_le_left ε r]
  have hcont_pow : Continuous (fun u : ℝ ↦ (case3Y1 γ - u ^ 2) ^ 2) := by fun_prop
  have hlim_pow : Tendsto (fun x ↦ (case3Y1 γ - case3RegInv j_x γ (a - x) ^ 2) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := hcont_pow.continuousAt.tendsto.comp hlim_z
    simpa only [hr_sq, sub_self, zero_pow two_ne_zero, Function.comp_def] using hcomp
  refine hlim_pow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos ha)] with x hx
  exact (case3PeriodicPotential_eq_on_Ioo hj hγ hx).symm

private lemma case3PeriodicPotential_sqrt_tendsto_zero_right {j_x γ : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) :
    Tendsto (fun x ↦ Real.sqrt (case3PeriodicPotential j_x γ x)) (𝓝[>] 0) (𝓝 0) := by
  have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp
    (case3PeriodicPotential_tendsto_zero_right hj hγ)
  simpa only [Real.sqrt_zero, Function.comp_def] using hcomp

private lemma case3PeriodicPotential_deriv_tendsto_zero_right {j_x γ : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) :
    Tendsto (deriv (case3PeriodicPotential j_x γ)) (𝓝[>] 0) (𝓝 0) := by
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have hY_lim := case3PeriodicPotential_sqrt_tendsto_zero_right hj hγ
  let C : ℝ := 2 * Real.sqrt (case3Y1 γ) *
    Real.sqrt (2 * j_x * (case3Y2 γ - case3Y1 γ + case3Y1 γ))
  have hbound : ∀ᶠ x in 𝓝[>] 0,
      ‖deriv (case3PeriodicPotential j_x γ) x‖ ≤
        C * Real.sqrt (Real.sqrt (case3PeriodicPotential j_x γ x)) := by
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos ha)] with x hx
    have hξ : a - x ∈ Ioo (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hz_mem := (case3RegInv_mem hj hγ hξ).1
    let z := case3RegInv j_x γ (a - x)
    have hr_sq : Real.sqrt (case3Y1 γ) ^ 2 = case3Y1 γ := Real.sq_sqrt (case3Y1_pos hγ).le
    have hz_sq_lt : z ^ 2 < case3Y1 γ := by rw [← hr_sq]; nlinarith [hz_mem.1, hz_mem.2]
    let Y₀ := case3Y1 γ - z ^ 2
    have hY₀_pos : 0 < Y₀ := sub_pos.mpr hz_sq_lt
    have hY_eq : Real.sqrt (case3PeriodicPotential j_x γ x) = Y₀ := by
      rw [case3PeriodicPotential_eq_on_Ioo hj hγ hx, Real.sqrt_sq hY₀_pos.le]
    have hd_val := (case3PeriodicPotential_deriv_Ioo hj hγ hx).deriv
    rw [hd_val, hY_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hz_abs : |z| ≤ Real.sqrt (case3Y1 γ) :=
      abs_le.mpr ⟨hz_mem.1.le, hz_mem.2.le⟩
    have hgap_le : case3Y2 γ - case3Y1 γ + z ^ 2 ≤ case3Y2 γ - case3Y1 γ + case3Y1 γ := by
      linarith
    have hrad_le : 2 * j_x * Y₀ * (case3Y2 γ - case3Y1 γ + z ^ 2) ≤
        2 * j_x * (case3Y2 γ - case3Y1 γ + case3Y1 γ) * Y₀ := by
      have h1 : 2 * j_x * Y₀ * (case3Y2 γ - case3Y1 γ + z ^ 2) ≤
          2 * j_x * Y₀ * (case3Y2 γ - case3Y1 γ + case3Y1 γ) := by gcongr
      linarith
    have hsq_le : Real.sqrt (2 * j_x * Y₀ * (case3Y2 γ - case3Y1 γ + z ^ 2)) ≤
        Real.sqrt (2 * j_x * (case3Y2 γ - case3Y1 γ + case3Y1 γ)) * Real.sqrt Y₀ := by
      rw [← Real.sqrt_mul (by
        have : 0 < case3Y2 γ := (one_lt_case3Y2 hγ).trans_le' (by norm_num)
        nlinarith [hj])]
      exact Real.sqrt_le_sqrt hrad_le
    calc
      2 * |z| * Real.sqrt (2 * j_x * Y₀ * (case3Y2 γ - case3Y1 γ + z ^ 2))
        ≤ 2 * Real.sqrt (case3Y1 γ) *
            (Real.sqrt (2 * j_x * (case3Y2 γ - case3Y1 γ + case3Y1 γ)) * Real.sqrt Y₀) := by
          gcongr
      _ = C * Real.sqrt Y₀ := by dsimp only [C]; ring
  have hlim_rhs : Tendsto (fun x ↦ C * Real.sqrt (Real.sqrt (case3PeriodicPotential j_x γ x)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ C * Real.sqrt y) := by fun_prop
    have hcomp := hcont.continuousAt.tendsto.comp hY_lim
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using hcomp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_rhs (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

/-- `HasDerivAt (case3PeriodicPotential j_x γ) 0 0`. -/
theorem case3PeriodicPotential_hasDerivAt_zero {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    HasDerivAt (case3PeriodicPotential j_x γ) 0 0 := by
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have hper := case3PeriodicPotential_periodic j_x γ
  have hdiff_r : DifferentiableOn ℝ (case3PeriodicPotential j_x γ) (Ioo 0 (2 * a)) :=
    (case3PeriodicPotential_contDiffOn_two_Ioo hj hγ).differentiableOn (by norm_num)
  have hcont_r : ContinuousWithinAt (case3PeriodicPotential j_x γ) (Ioo 0 (2 * a)) 0 := by
    rw [ContinuousWithinAt, case3PeriodicPotential_zero]
    exact (case3PeriodicPotential_tendsto_zero_right hj hγ).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ioi_self)
  have hR : HasDerivWithinAt (case3PeriodicPotential j_x γ) 0 (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hdiff_r hcont_r (Ioo_mem_nhdsGT h2a)
      (case3PeriodicPotential_deriv_tendsto_zero_right hj hγ)
  have hshift : (fun x ↦ case3PeriodicPotential j_x γ (x + 2 * a)) =
      case3PeriodicPotential j_x γ := by
    ext x
    exact hper x
  have hneg_map : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have hcont0 : ContinuousAt (fun x : ℝ ↦ -x) 0 := continuousAt_neg
    refine ⟨by simpa only [neg_zero] using hcont0.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_pos.mpr hx
  have hL : HasDerivWithinAt (case3PeriodicPotential j_x γ) 0 (Iic 0) 0 := by
    have hdiff_l : DifferentiableOn ℝ (case3PeriodicPotential j_x γ) (Ioo (-(2 * a)) 0) := by
      intro x hx
      have hx' : x + 2 * a ∈ Ioo 0 (2 * a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd := (hdiff_r (x + 2 * a) hx').differentiableAt (isOpen_Ioo.mem_nhds hx')
      have hd_shift : DifferentiableAt ℝ (fun t ↦ case3PeriodicPotential j_x γ (t + 2 * a)) x :=
        hd.comp x ((differentiableAt_id).add (differentiableAt_const (2 * a)))
      rw [hshift] at hd_shift
      exact hd_shift.differentiableWithinAt
    have hlim_l : Tendsto (case3PeriodicPotential j_x γ) (𝓝[<] 0) (𝓝 0) := by
      have hsymm_lim : Tendsto (fun x ↦ case3PeriodicPotential j_x γ (-x)) (𝓝[<] 0) (𝓝 0) :=
        (case3PeriodicPotential_tendsto_zero_right hj hγ).comp hneg_map
      refine hsymm_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr h2a)] with x hx
      have hx' : -x ∈ Icc 0 (2 * a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := case3PeriodicPotential_symm hj hγ hx'
      have h2 := hper x
      have hsum : x + 2 * a = 2 * a - (-x) := by ring
      rw [← h2, hsum, h1]
    have hcont_l : ContinuousWithinAt (case3PeriodicPotential j_x γ) (Ioo (-(2 * a)) 0) 0 := by
      rw [ContinuousWithinAt, case3PeriodicPotential_zero]
      exact hlim_l.mono_left (nhdsWithin_mono 0 Ioo_subset_Iio_self)
    have hd_lim_l : Tendsto (deriv (case3PeriodicPotential j_x γ)) (𝓝[<] 0) (𝓝 0) := by
      have hlim_neg : Tendsto (fun x ↦ -deriv (case3PeriodicPotential j_x γ) (-x))
          (𝓝[<] 0) (𝓝 0) := by
        have h1 := ((case3PeriodicPotential_deriv_tendsto_zero_right hj hγ).comp hneg_map).neg
        simpa only [neg_zero, Function.comp_def] using h1
      refine hlim_neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr h2a)] with x hx
      have hx_2a : -x ∈ Ioo 0 (2 * a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h_eq : case3PeriodicPotential j_x γ =ᶠ[𝓝 x]
          fun t ↦ case3PeriodicPotential j_x γ (-t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        have ht' : -t ∈ Icc 0 (2 * a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h1 := case3PeriodicPotential_symm hj hγ ht'
        have h2 := hper t
        have hsum : t + 2 * a = 2 * a - (-t) := by ring
        rw [← h2, hsum, h1]
      have hd_neg : HasDerivAt (fun t ↦ case3PeriodicPotential j_x γ (-t))
          (-deriv (case3PeriodicPotential j_x γ) (-x)) x := by
        have hd_pos := case3PeriodicPotential_deriv_Ioo hj hγ hx_2a
        have hd_eq : deriv (case3PeriodicPotential j_x γ) (-x) = _ := hd_pos.deriv
        have hd_pos' : HasDerivAt (case3PeriodicPotential j_x γ)
            (deriv (case3PeriodicPotential j_x γ) (-x)) (-x) :=
          hd_pos.differentiableAt.hasDerivAt
        have hcomp := hd_pos'.comp x (hasDerivAt_neg x)
        simpa only [Function.comp_def, mul_neg_one] using hcomp
      exact (hd_neg.congr_of_eventuallyEq h_eq).deriv.symm
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_l hcont_l
      (Ioo_mem_nhdsLT (neg_lt_zero.mpr h2a)) hd_lim_l
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hL.union hR

/-- Global `C^1` regularity of `case3PeriodicPotential` on `ℝ`. -/
theorem case3PeriodicPotential_contDiff_one {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ContDiff ℝ 1 (case3PeriodicPotential j_x γ) := by
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have hper := case3PeriodicPotential_periodic j_x γ
  have h_hasDeriv : ∀ x : ℝ, ∃ f' : ℝ, HasDerivAt (case3PeriodicPotential j_x γ) f' x := by
    intro x
    let n := ⌊x / (2 * a)⌋
    let t := x - (2 * a) * ↑n
    have ht_mem : t ∈ Ico 0 (2 * a) := by
      have hfl := Int.floor_le (x / (2 * a))
      have hlt := Int.lt_floor_add_one (x / (2 * a))
      have h1 : (↑n : ℝ) * (2 * a) ≤ x := (le_div_iff₀ h2a).mp hfl
      have h2 : x < (↑n + 1) * (2 * a) := (div_lt_iff₀ h2a).mp hlt
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hshift : ∀ y : ℝ, case3PeriodicPotential j_x γ y =
        case3PeriodicPotential j_x γ (y - (2 * a) * ↑n) := by
      intro y
      have h1 := hper.sub_int_mul_eq (x := y) n
      have h2 : y - (n : ℝ) * (2 * a) = y - (2 * a) * ↑n := by ring
      rw [h2] at h1
      exact h1.symm
    rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
    · refine ⟨0, ?_⟩
      have hd0 := case3PeriodicPotential_hasDerivAt_zero hj hγ
      have hsub : HasDerivAt (fun y : ℝ ↦ y - (2 * a) * ↑n) 1 x := by
        simpa only [sub_zero] using (hasDerivAt_id' x).sub_const ((2 * a) * ↑n)
      have hcomp := hd0.comp_of_eq x hsub ht0
      have hfun : (case3PeriodicPotential j_x γ ∘ fun y ↦ y - (2 * a) * ↑n) =
          case3PeriodicPotential j_x γ := by
        ext y; exact (hshift y).symm
      rwa [hfun, mul_one] at hcomp
    · have ht_Ioo : t ∈ Ioo 0 (2 * a) := ⟨ht_pos, ht_mem.2⟩
      have hf' := case3PeriodicPotential_deriv_Ioo hj hγ ht_Ioo
      have hsub : HasDerivAt (fun y : ℝ ↦ y - (2 * a) * ↑n) 1 x := by
        simpa only [sub_zero] using (hasDerivAt_id' x).sub_const ((2 * a) * ↑n)
      have hcomp := hf'.comp x hsub
      have hfun : (case3PeriodicPotential j_x γ ∘ fun y ↦ y - (2 * a) * ↑n) =
          case3PeriodicPotential j_x γ := by
        ext y; exact (hshift y).symm
      rw [hfun, mul_one] at hcomp
      exact ⟨_, hcomp⟩
  have hdiff : Differentiable ℝ (case3PeriodicPotential j_x γ) :=
    fun x ↦ (h_hasDeriv x).choose_spec.differentiableAt
  have hderiv_cont : Continuous (deriv (case3PeriodicPotential j_x γ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    let n := ⌊x / (2 * a)⌋
    let t := x - (2 * a) * ↑n
    have ht_mem : t ∈ Ico 0 (2 * a) := by
      have hfl := Int.floor_le (x / (2 * a))
      have hlt := Int.lt_floor_add_one (x / (2 * a))
      have h1 : (↑n : ℝ) * (2 * a) ≤ x := (le_div_iff₀ h2a).mp hfl
      have h2 : x < (↑n + 1) * (2 * a) := (div_lt_iff₀ h2a).mp hlt
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hper_d : Function.Periodic (deriv (case3PeriodicPotential j_x γ)) (2 * a) := by
      intro y
      have hfun : (case3PeriodicPotential j_x γ ∘ fun u ↦ u + 2 * a) =
          case3PeriodicPotential j_x γ := by ext u; exact hper u
      have hd1 : HasDerivAt (case3PeriodicPotential j_x γ)
          (deriv (case3PeriodicPotential j_x γ) (y + 2 * a)) (y + 2 * a) :=
        (hdiff (y + 2 * a)).hasDerivAt
      have hd2 := hd1.comp y ((hasDerivAt_id' y).add_const (2 * a))
      rw [mul_one, hfun] at hd2
      exact hd2.deriv.symm
    have hshift_d : ∀ y : ℝ, deriv (case3PeriodicPotential j_x γ) y =
        deriv (case3PeriodicPotential j_x γ) (y - (2 * a) * ↑n) := by
      intro y
      have h1 := hper_d.sub_int_mul_eq (x := y) n
      have h2 : y - (n : ℝ) * (2 * a) = y - (2 * a) * ↑n := by ring
      rw [h2] at h1
      exact h1.symm
    have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont0 : ContinuousAt (fun u : ℝ ↦ -u) 0 := continuousAt_neg
      refine ⟨by simpa only [neg_zero] using hcont0.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact neg_pos.mpr hu
    rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
    · have hcont0 : ContinuousAt (deriv (case3PeriodicPotential j_x γ)) 0 := by
        rw [ContinuousAt, (case3PeriodicPotential_hasDerivAt_zero hj hγ).deriv]
        have hIoi : Tendsto (deriv (case3PeriodicPotential j_x γ)) (𝓝[>] 0) (𝓝 0) :=
          case3PeriodicPotential_deriv_tendsto_zero_right hj hγ
        have hIio : Tendsto (deriv (case3PeriodicPotential j_x γ)) (𝓝[<] 0) (𝓝 0) := by
          have hlim_neg : Tendsto (fun u ↦ -deriv (case3PeriodicPotential j_x γ) (-u))
              (𝓝[<] 0) (𝓝 0) := by
            have h1 := (hIoi.comp hneg_map).neg
            simpa only [neg_zero, Function.comp_def] using h1
          refine hlim_neg.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr h2a)] with u hu
          have h_eq : case3PeriodicPotential j_x γ =ᶠ[𝓝 u]
              fun s ↦ case3PeriodicPotential j_x γ (-s) := by
            filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
            have hs' : -s ∈ Icc 0 (2 * a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
            have h1 := case3PeriodicPotential_symm hj hγ hs'
            have h2 := hper s
            have hsum : s + 2 * a = 2 * a - (-s) := by ring
            rw [← h2, hsum, h1]
          have hd_neg : HasDerivAt (fun s ↦ case3PeriodicPotential j_x γ (-s))
              (-deriv (case3PeriodicPotential j_x γ) (-u)) u := by
            have hd_pos := (hdiff (-u)).hasDerivAt
            have hcomp := hd_pos.comp u (hasDerivAt_neg u)
            simpa only [Function.comp_def, mul_neg_one] using hcomp
          exact (hd_neg.congr_of_eventuallyEq h_eq).deriv.symm
        have hne0 : Tendsto (deriv (case3PeriodicPotential j_x γ)) (𝓝[≠] 0) (𝓝 0) := by
          rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
          exact ⟨hIio, hIoi⟩
        have hpure : Tendsto (deriv (case3PeriodicPotential j_x γ)) (pure 0) (𝓝 0) := by
          rw [tendsto_pure_left]
          intro s hs
          rw [(case3PeriodicPotential_hasDerivAt_zero hj hγ).deriv]
          exact mem_of_mem_nhds hs
        nth_rw 1 [← nhdsNE_sup_pure (0 : ℝ)]
        exact tendsto_sup.mpr ⟨hne0, hpure⟩
      have hsub_cont : ContinuousAt (fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
        continuousAt_id.sub continuousAt_const
      have hcont_sub : ContinuousAt
          (deriv (case3PeriodicPotential j_x γ) ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
        ContinuousAt.comp_of_eq hcont0 hsub_cont ht0.symm
      have hcongr : (deriv (case3PeriodicPotential j_x γ) ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) =
          deriv (case3PeriodicPotential j_x γ) := by
        ext y; exact (hshift_d y).symm
      rw [hcongr] at hcont_sub
      exact hcont_sub
    · have ht_Ioo : t ∈ Ioo 0 (2 * a) := ⟨ht_pos, ht_mem.2⟩
      have hcont_t : ContinuousAt (deriv (case3PeriodicPotential j_x γ)) t :=
        ((case3PeriodicPotential_contDiffOn_two_Ioo hj hγ).continuousOn_deriv_of_isOpen
          isOpen_Ioo (by norm_num)).continuousAt (isOpen_Ioo.mem_nhds ht_Ioo)
      have hsub_cont : ContinuousAt (fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
        continuousAt_id.sub continuousAt_const
      have hcont_sub : ContinuousAt
          (deriv (case3PeriodicPotential j_x γ) ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
        ContinuousAt.comp hcont_t hsub_cont
      have hcongr : (deriv (case3PeriodicPotential j_x γ) ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) =
          deriv (case3PeriodicPotential j_x γ) := by
        ext y; exact (hshift_d y).symm
      rw [hcongr] at hcont_sub
      exact hcont_sub
  rw [contDiff_one_iff_deriv]
  exact ⟨hdiff, hderiv_cont⟩

end Papers.arxiv_2505_02155

end
