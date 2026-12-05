module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.SPDEMomentBounds
public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Dirichlet Spectral Smoothness Scale (`IsSmoothDirichletState`) and Trig-Series Calculus

This module develops the 1D Dirichlet spectral regularity calculus underlying Section 3 of
Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`):

1. **Smooth test/initial functions (`IsCompactlySupportedSmooth01`) and 1D Sobolev/Agmon bounds**:
   pointwise inequalities `(w x)² ≤ ∫₀¹ (w')²` and `(w x)² ≤ 2 ‖w‖_{L²} ‖w'‖_{L²}` for `C¹`
   functions with `w 0 = 0`, together with recursive Dirichlet sine derivative modes
   `sineModeIterDeriv` and Bessel spectral-scale bounds under zero even-derivative boundary values.
2. **Smooth Dirichlet spectral scale (`IsSmoothDirichletState`) and `sineSeriesEval`**:
   uniform absolute convergence of all spatial derivatives of `sineSeriesEval`, odd `2`-periodic
   symmetry, a.e. agreement with `StateSpace`, exact `H¹` Parseval identity
   `integral_deriv_sineSeriesEval_sq`, Laplacian mode identity `repr_second_deriv_sineSeriesEval`,
   and iterated-derivative Nemytskii composition bound `exists_iterate_deriv_comp_bound`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators ContDiff InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Smooth test functions, 1D Sobolev/Agmon bounds, and trig-mode Bessel estimates -/

/-- Smooth functions compactly supported inside `(0, 1)` (`C_c^∞((0, 1))`, `tex:262, 605`). -/
abbrev IsCompactlySupportedSmooth01 (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ tsupport u ⊆ Ioo (0 : ℝ) 1

/-- Characterization of `IsCompactlySupportedSmooth01`. -/
@[simp, grind =]
theorem isCompactlySupportedSmooth01_iff (u : ℝ → ℝ) :
    IsCompactlySupportedSmooth01 u ↔ ContDiff ℝ ∞ u ∧ tsupport u ⊆ Ioo (0 : ℝ) 1 := by rfl

theorem IsCompactlySupportedSmooth01.contDiff {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) :
    ContDiff ℝ ∞ u :=
  ((isCompactlySupportedSmooth01_iff u).mp hu).1

theorem IsCompactlySupportedSmooth01.tsupport_subset {u : ℝ → ℝ}
    (hu : IsCompactlySupportedSmooth01 u) :
    tsupport u ⊆ Ioo (0 : ℝ) 1 :=
  ((isCompactlySupportedSmooth01_iff u).mp hu).2

private lemma memLp_two_of_continuous {u : ℝ → ℝ} (hu : Continuous u) :
    MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := u) (s := Icc (0 : ℝ) 1) hu.continuousOn
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- Canonical `StateSpace = L²((0, 1))` class of a continuous function `u : ℝ → ℝ`. -/
noncomputable def toStateSpaceOfCont (u : ℝ → ℝ) (hu : Continuous u) : StateSpace :=
  (memLp_two_of_continuous hu).toLp u

/-- Almost-everywhere representative of `toStateSpaceOfCont u hu` on `(0, 1)`. -/
theorem coeFn_toStateSpaceOfCont {u : ℝ → ℝ} (hu : Continuous u) :
    ⇑(toStateSpaceOfCont u hu) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u :=
  (memLp_two_of_continuous hu).coeFn_toLp

/-- Fourier sine coefficient formula for `toStateSpaceOfCont u hu`. -/
theorem repr_toStateSpaceOfCont {u : ℝ → ℝ} (hu : Continuous u) (k : ℕ) :
    sineBasis.repr (toStateSpaceOfCont u hu) k =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * u x := by
  rw [TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toStateSpaceOfCont hu] with x hx
  rw [hx]

/-- `L²` norm-square identity for `toStateSpaceOfCont u hu`. -/
theorem norm_sq_toStateSpaceOfCont {u : ℝ → ℝ} (hu : Continuous u) :
    ‖toStateSpaceOfCont u hu‖ ^ 2 = ∫ x in (0 : ℝ)..1, (u x) ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq StateSpace, L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toStateSpaceOfCont hu] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]; ring

/-- Inner product of two continuous representatives in `StateSpace`. -/
theorem inner_toStateSpaceOfCont {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ⟪toStateSpaceOfCont u hu, toStateSpaceOfCont v hv⟫_ℝ =
      ∫ x in (0 : ℝ)..1, u x * v x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toStateSpaceOfCont hu, coeFn_toStateSpaceOfCont hv] with x hxu hxv
  rw [RCLike.inner_apply, conj_trivial, hxu, hxv, mul_comm]

/-- 1D Dirichlet Poincaré/Sobolev pointwise bound `(w x)² ≤ ∫₀¹ (w'(y))² dy` for `C¹` functions
with `w 0 = 0`. -/
theorem sq_le_integral_deriv_sq_of_apply_zero {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hw0 : w 0 = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (w x) ^ 2 ≤ ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2 := by
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hw0, zero_pow two_ne_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  · have hftc : ∫ y in (0 : ℝ)..x, deriv w y = w x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hw.differentiable one_ne_zero y).hasDerivAt)
        (hw'_cont.intervalIntegrable (μ := volume) 0 x), hw0, sub_zero]
    let c : ℝ := w x / x
    have hnn : 0 ≤ ∫ y in (0 : ℝ)..x, (deriv w y - c) ^ 2 :=
      intervalIntegral.integral_nonneg hx_pos.le fun y _ ↦ sq_nonneg _
    have hexp : ∫ y in (0 : ℝ)..x, (deriv w y - c) ^ 2 =
        (∫ y in (0 : ℝ)..x, (deriv w y) ^ 2) - (w x) ^ 2 / x := by
      have hfn : (fun y ↦ (deriv w y - c) ^ 2) =
          fun y ↦ ((deriv w y) ^ 2 - (2 * c) * deriv w y) + c ^ 2 := by ext y; ring
      rw [hfn, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y ↦
          (deriv w y) ^ 2 - (2 * c) * deriv w y).intervalIntegrable (μ := volume) 0 x)
        (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun y ↦ (deriv w y) ^ 2).intervalIntegrable (μ := volume) 0 x)
          ((by fun_prop : Continuous fun y ↦ (2 * c) * deriv w y).intervalIntegrable
            (μ := volume) 0 x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, hftc]
      dsimp [c]; field_simp [hx_pos.ne']; ring
    have hle_x : (w x) ^ 2 ≤ x * ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 := by
      have hdiv : (w x) ^ 2 / x ≤ ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 := by linarith
      linarith [(div_le_iff₀ hx_pos).mp hdiv]
    have hmono : ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 ≤ ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun y ↦ (deriv w y) ^ 2).intervalIntegrable (μ := volume) 0 x)
        ((by fun_prop : Continuous fun y ↦ (deriv w y) ^ 2).intervalIntegrable (μ := volume) x 1)
      have hrem : 0 ≤ ∫ y in x..1, (deriv w y) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun y _ ↦ sq_nonneg _
      linarith
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 :=
      intervalIntegral.integral_nonneg hx_pos.le fun y _ ↦ sq_nonneg _
    calc (w x) ^ 2 ≤ x * ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 := hle_x
      _ ≤ 1 * ∫ y in (0 : ℝ)..x, (deriv w y) ^ 2 := mul_le_mul_of_nonneg_right hx.2 hint_nn
      _ ≤ ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2 := by linarith

/-- 1D Agmon interpolation inequality `(w x)² ≤ 2 ‖w‖_{L²} ‖w'‖_{L²}` for `C¹` functions with
`w 0 = 0`. -/
theorem sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hw0 : w 0 = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (w x) ^ 2 ≤ 2 * Real.sqrt (∫ y in (0 : ℝ)..1, (w y) ^ 2) *
      Real.sqrt (∫ y in (0 : ℝ)..1, (deriv w y) ^ 2) := by
  have hw_cont : Continuous w := hw.continuous
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hftc : (w x) ^ 2 = ∫ y in (0 : ℝ)..x, 2 * w y * deriv w y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ (w y) ^ 2)
      (f' := fun y ↦ 2 * w y * deriv w y)
      (fun y _ ↦ ((hasDerivAt_pow 2 (w y)).comp y
        (hw.differentiable one_ne_zero y).hasDerivAt).congr_deriv (by ring))
      ((by fun_prop : Continuous fun y ↦ 2 * w y * deriv w y).intervalIntegrable
        (μ := volume) 0 x),
      hw0, zero_pow two_ne_zero, sub_zero]
  let A : ℝ := ∫ y in (0 : ℝ)..1, (w y) ^ 2
  let B : ℝ := ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hyoung : ∀ α > 0, (w x) ^ 2 ≤ α * A + α⁻¹ * B := fun α hα ↦ by
    have hle1 : ∫ y in (0 : ℝ)..x, 2 * w y * deriv w y ≤
        ∫ y in (0 : ℝ)..x, (α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2) :=
      intervalIntegral.integral_mono_on hx.1
        ((by fun_prop : Continuous fun y ↦ 2 * w y * deriv w y).intervalIntegrable
          (μ := volume) 0 x)
        ((by fun_prop : Continuous fun y ↦ α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2).intervalIntegrable
          (μ := volume) 0 x)
        fun y _ ↦ by
          have hsq : 0 ≤ (Real.sqrt α * w y - (Real.sqrt α)⁻¹ * deriv w y) ^ 2 := sq_nonneg _
          have hs1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
          have hs_inv : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hs1]
          have hs2 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne'
          have hexp : (Real.sqrt α * w y - (Real.sqrt α)⁻¹ * deriv w y) ^ 2 =
              α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2 - 2 * w y * deriv w y := by
            calc (Real.sqrt α * w y - (Real.sqrt α)⁻¹ * deriv w y) ^ 2
                = (Real.sqrt α) ^ 2 * (w y) ^ 2 + ((Real.sqrt α)⁻¹) ^ 2 * (deriv w y) ^ 2 -
                    2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * w y * deriv w y := by ring
              _ = α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2 - 2 * w y * deriv w y := by
                  rw [hs1, hs_inv, hs2]; ring
          linarith
    have hle2 : ∫ y in (0 : ℝ)..x, (α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2) ≤ α * A + α⁻¹ * B := by
      let g : ℝ → ℝ := fun y ↦ α * (w y) ^ 2 + α⁻¹ * (deriv w y) ^ 2
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 x)
        (hg_cont.intervalIntegrable (μ := volume) x 1)
      have hrem : 0 ≤ ∫ y in x..1, g y := intervalIntegral.integral_nonneg hx.2 fun y _ ↦ by
        dsimp [g]; positivity
      have htot : ∫ y in (0 : ℝ)..1, g y = α * A + α⁻¹ * B := by
        dsimp [g, A, B]
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun y ↦ α * (w y) ^ 2).intervalIntegrable (μ := volume) 0 1)
          ((by fun_prop : Continuous fun y ↦ α⁻¹ * (deriv w y) ^ 2).intervalIntegrable
            (μ := volume) 0 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    linarith
  change (w x) ^ 2 ≤ 2 * Real.sqrt A * Real.sqrt B
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h := hyoung ((B + 1) / η) (by positivity)
    rw [← hA0, mul_zero, zero_add] at h
    have hlt : ((B + 1) / η)⁻¹ * B ≤ η := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      have h := sq_le_integral_deriv_sq_of_apply_zero hw hw0 hx
      change (w x) ^ 2 ≤ B at h; linarith
    · have h := hyoung (Real.sqrt B / Real.sqrt A) (by positivity)
      refine h.trans_eq ?_
      have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hsA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA_pos.le
      have hsB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB_pos.le
      calc Real.sqrt B / Real.sqrt A * A + (Real.sqrt B / Real.sqrt A)⁻¹ * B
          = Real.sqrt B / Real.sqrt A * (Real.sqrt A) ^ 2 +
              Real.sqrt A / Real.sqrt B * (Real.sqrt B) ^ 2 := by rw [inv_div, hsA, hsB]
        _ = 2 * Real.sqrt A * Real.sqrt B := by field_simp [hA_ne, hB_ne]; ring

/-- Closed-form `r`-th spatial derivative of the normalized Dirichlet sine mode
`x ↦ √2 sin(((k + 1) π) x)`. -/
noncomputable def sineModeIterDeriv : ℕ → ℕ → ℝ → ℝ
  | 0, k, x => Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x)
  | 1, k, x => Real.sqrt 2 * (((k : ℝ) + 1) * π) * Real.cos (((k : ℝ) + 1) * π * x)
  | r + 2, k, x => -dirichletEig k * sineModeIterDeriv r k x

theorem sineModeIterDeriv_zero (k : ℕ) (x : ℝ) :
    sineModeIterDeriv 0 k x = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x) := by rfl

theorem sineModeIterDeriv_one (k : ℕ) (x : ℝ) :
    sineModeIterDeriv 1 k x =
      Real.sqrt 2 * (((k : ℝ) + 1) * π) * Real.cos (((k : ℝ) + 1) * π * x) := by rfl

theorem sineModeIterDeriv_add_two (r k : ℕ) (x : ℝ) :
    sineModeIterDeriv (r + 2) k x = -dirichletEig k * sineModeIterDeriv r k x := by rfl

/-- Exact derivative step `HasDerivAt (sineModeIterDeriv r k) (sineModeIterDeriv (r + 1) k x) x`. -/
theorem hasDerivAt_sineModeIterDeriv (r : ℕ) :
    ∀ (k : ℕ) (x : ℝ), HasDerivAt (sineModeIterDeriv r k) (sineModeIterDeriv (r + 1) k x) x := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k x
    rcases r with _ | _ | r
    · have hlin : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) + 1) * π * y) (((k : ℝ) + 1) * π) x := by
        simpa using (hasDerivAt_id x).const_mul (((k : ℝ) + 1) * π)
      exact (hlin.sin.const_mul (Real.sqrt 2)).congr_deriv (by simp [sineModeIterDeriv]; ring)
    · have hlin : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) + 1) * π * y) (((k : ℝ) + 1) * π) x := by
        simpa using (hasDerivAt_id x).const_mul (((k : ℝ) + 1) * π)
      exact (hlin.cos.const_mul (Real.sqrt 2 * (((k : ℝ) + 1) * π))).congr_deriv
        (by simp [sineModeIterDeriv, dirichletEig_apply]; ring)
    · exact ((ih r (by omega) k x).const_mul (-dirichletEig k)).congr_deriv rfl

/-- Continuity of `sineModeIterDeriv r k`. -/
@[fun_prop]
theorem continuous_sineModeIterDeriv (r k : ℕ) : Continuous (sineModeIterDeriv r k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sineModeIterDeriv r k x).continuousAt

/-- Pointwise bound `|sineModeIterDeriv r k x| ≤ √2 * (((k + 1) * π) ^ r)`. -/
theorem abs_sineModeIterDeriv_le (r : ℕ) :
    ∀ (k : ℕ) (x : ℝ), |sineModeIterDeriv r k x| ≤ Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k x
    rcases r with _ | _ | r
    · simp only [sineModeIterDeriv, pow_zero, mul_one, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr two_pos)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
    · have hk_pos : 0 < ((k : ℝ) + 1) * π := mul_pos (by positivity) pi_pos
      rw [sineModeIterDeriv_one, pow_one, abs_mul, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr two_pos), abs_of_pos hk_pos]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg 2) hk_pos.le)
        (Real.abs_cos_le_one _)
    · rw [sineModeIterDeriv_add_two, abs_mul, abs_neg, abs_of_pos (dirichletEig_pos k)]
      calc dirichletEig k * |sineModeIterDeriv r k x|
          ≤ dirichletEig k * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ r) :=
            mul_le_mul_of_nonneg_left (ih r (by omega) k x) (dirichletEig_nonneg k)
        _ = Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ (r + 2) := by
            rw [dirichletEig_apply, pow_add]; ring

/-- Even-order derivatives `sineModeIterDeriv (2 * j) k` vanish at `0` and `1`. -/
theorem sineModeIterDeriv_even_zero_one (j k : ℕ) :
    sineModeIterDeriv (2 * j) k 0 = 0 ∧ sineModeIterDeriv (2 * j) k 1 = 0 := by
  induction j with
  | zero =>
    simp only [mul_zero, sineModeIterDeriv_zero, mul_one]
    exact ⟨by simp, by rw [show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]⟩
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, sineModeIterDeriv_add_two,
      sineModeIterDeriv_add_two, ih.1, ih.2, mul_zero]
    exact ⟨rfl, rfl⟩

theorem sineModeIterDeriv_zero_neg (k : ℕ) (x : ℝ) :
    sineModeIterDeriv 0 k (-x) = -sineModeIterDeriv 0 k x := by
  simp only [sineModeIterDeriv_zero, mul_neg, Real.sin_neg, mul_neg]

theorem sineModeIterDeriv_zero_add_two (k : ℕ) (x : ℝ) :
    sineModeIterDeriv 0 k (x + 2) = sineModeIterDeriv 0 k x := by
  simp only [sineModeIterDeriv_zero]
  congr 1
  rw [show ((k : ℝ) + 1) * π * (x + 2) = ((k : ℝ) + 1) * π * x + (k + 1 : ℕ) * (2 * π) by
    push_cast; ring]
  exact Real.sin_add_nat_mul_two_pi _ (k + 1)

private lemma integral_cos_int_mul_pi (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * π * x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_ne : (n : ℝ) * π ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) pi_ne_zero
    have hGd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ Real.sin ((n : ℝ) * π * y) / ((n : ℝ) * π))
          (Real.cos ((n : ℝ) * π * x)) x := fun x _ ↦
      ((((hasDerivAt_id' x).const_mul ((n : ℝ) * π)).sin).div_const _).congr_deriv
        (by field_simp [hn_ne])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((n : ℝ) * π * x)).intervalIntegrable
          (μ := volume) 0 1)]
    simp [Real.sin_int_mul_pi]

private lemma integral_cos_mode_mul (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
      (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x)) = if j = k then 1 else 0 := by
  have hfn : (fun x : ℝ ↦ (Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
      (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))) =
      fun x ↦ Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * π * x) +
        Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * π * x) := by
    ext x
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hprod : 2 * Real.cos (((j : ℝ) + 1) * π * x) * Real.cos (((k : ℝ) + 1) * π * x) =
        Real.cos (((j : ℝ) + 1) * π * x - ((k : ℝ) + 1) * π * x) +
          Real.cos (((j : ℝ) + 1) * π * x + ((k : ℝ) + 1) * π * x) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    calc (Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
          (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (((j : ℝ) + 1) * π * x) *
            Real.cos (((k : ℝ) + 1) * π * x) := by ring
      _ = Real.cos (((j : ℝ) + 1) * π * x - ((k : ℝ) + 1) * π * x) +
            Real.cos (((j : ℝ) + 1) * π * x + ((k : ℝ) + 1) * π * x) := by rw [hsqrt, hprod]
      _ = _ := by congr 1 <;> (congr 1; push_cast; ring)
  rw [hfn, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1),
    integral_cos_int_mul_pi, integral_cos_int_mul_pi]
  have hsum_ne : ((j + k + 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum_ne, add_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hsub_ne : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    simp [hjk, hsub_ne]

private lemma sum_sq_integral_mul_le_of_orthonormal {e : ℕ → ℝ → ℝ}
    (he_cont : ∀ k, Continuous (e k))
    (he_orth : ∀ j k, ∫ x in (0 : ℝ)..1, e j x * e k x = if j = k then 1 else 0)
    {h : ℝ → ℝ} (hh : Continuous h) (N : ℕ) :
    ∑ k ∈ Finset.range N, (∫ x in (0 : ℝ)..1, e k x * h x) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (h x) ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ ∫ x in (0 : ℝ)..1, e k x * h x
  let p : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, c k * e k x
  have hp_cont : Continuous p := by unfold p; fun_prop
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (h x - p x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hhp : ∫ x in (0 : ℝ)..1, h x * p x = ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    have hfn : (fun x ↦ h x * p x) =
        fun x ↦ ∑ k ∈ Finset.range N, c k * (e k x * h x) := by
      ext x; simp only [p, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum fun k _ ↦
      ((by fun_prop : Continuous fun x ↦ c k * (e k x * h x)).intervalIntegrable
        (μ := volume) 0 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
  have hpp : ∫ x in (0 : ℝ)..1, (p x) ^ 2 = ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    have hfn : (fun x ↦ (p x) ^ 2) = fun x ↦
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x) := by
      ext x; simp only [p, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum fun j _ ↦ by
      have hc : Continuous fun x ↦ ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x) := by
        fun_prop
      exact hc.intervalIntegrable (μ := volume) 0 1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((by fun_prop : Continuous fun x ↦ (c j * c k) * (e j x * e k x)).intervalIntegrable
        (μ := volume) 0 1)]
    have hinner : ∀ k ∈ Finset.range N,
        ∫ x in (0 : ℝ)..1, (c j * c k) * (e j x * e k x) =
          if j = k then (c j) ^ 2 else 0 := fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, he_orth j k]
      by_cases hjk : j = k
      · subst hjk; simp [sq]
      · simp [hjk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  have hexp : ∫ x in (0 : ℝ)..1, (h x - p x) ^ 2 =
      (∫ x in (0 : ℝ)..1, (h x) ^ 2) - ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    have hfn : (fun x ↦ (h x - p x) ^ 2) =
        fun x ↦ ((h x) ^ 2 - 2 * (h x * p x)) + (p x) ^ 2 := by ext x; ring
    rw [hfn, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ (h x) ^ 2 - 2 * (h x * p x)).intervalIntegrable
        (μ := volume) 0 1)
      ((by fun_prop : Continuous fun x ↦ (p x) ^ 2).intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x ↦ (h x) ^ 2).intervalIntegrable (μ := volume) 0 1)
        ((by fun_prop : Continuous fun x ↦ 2 * (h x * p x)).intervalIntegrable
          (μ := volume) 0 1),
      intervalIntegral.integral_const_mul, hhp, hpp]
    ring
  linarith

/-- Smoothness (`C^∞`) of all iterated derivatives of a `C^∞` function. -/
theorem contDiff_iterate_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℕ) :
    ContDiff ℝ ∞ (deriv^[r] g) := by
  induction r with
  | zero => exact hg
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem mul_integral_sine_eq_integral_iterate_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbc : ∀ j : ℕ, deriv^[2 * j] g 0 = 0 ∧ deriv^[2 * j] g 1 = 0) (m k : ℕ) :
    (((k : ℝ) + 1) * π) ^ m *
        (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * g x) =
      (-1 : ℝ) ^ (m / 2) * ∫ x in (0 : ℝ)..1,
        (if m % 2 = 0 then Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x)
          else Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x)) * deriv^[m] g x := by
  set ωk : ℝ := ((k : ℝ) + 1) * π
  have hω_pos : 0 < ωk := by dsimp [ωk]; positivity
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_div, Nat.zero_mod, ↓reduceIte, Function.iterate_zero,
      id_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [TauCeti.PDE.dirichletSineMode_apply]; dsimp [ωk]; ring
  | succ m ih =>
    have hgm : ContDiff ℝ ∞ (deriv^[m] g) := contDiff_iterate_deriv hg m
    have hgm_diff : ∀ x, HasDerivAt (deriv^[m] g) (deriv^[m + 1] g x) x := fun x ↦ by
      rw [Function.iterate_succ_apply']
      exact ((contDiff_infty_iff_deriv.mp hgm).1 x).hasDerivAt
    have hgm1_cont : Continuous (deriv^[m + 1] g) := (contDiff_iterate_deriv hg (m + 1)).continuous
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_comm ωk, mul_assoc]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hm_mod : (2 * j) % 2 = 0 := by omega
      have hm1_mod : (2 * j + 1) % 2 = 1 := by omega
      have hm_div : (2 * j + 1) / 2 = j := by omega
      have hm0_div : (2 * j) / 2 = j := by omega
      simp only [hm_mod, hm1_mod, hm_div, hm0_div, ↓reduceIte, one_ne_zero]
      congr 1
      let v : ℝ → ℝ := fun x ↦ -Real.sqrt 2 * Real.cos (ωk * x) / ωk
      have hv : ∀ x, HasDerivAt v (Real.sqrt 2 * Real.sin (ωk * x)) x := fun x ↦
        (((((hasDerivAt_id' x).const_mul ωk).cos).const_mul
          (-Real.sqrt 2)).div_const ωk).congr_deriv (by field_simp [hω_pos.ne'])
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := deriv^[2 * j] g) (v := v) (u' := deriv^[2 * j + 1] g)
        (v' := fun x ↦ Real.sqrt 2 * Real.sin (ωk * x))
        (fun x _ ↦ hgm.continuous.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hgm_diff x) (fun x _ ↦ hv x)
        (hgm1_cont.intervalIntegrable (μ := volume) 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
      have hcomm : ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.sin (ωk * x) * deriv^[2 * j] g x =
          ∫ x in (0 : ℝ)..1, deriv^[2 * j] g x * (Real.sqrt 2 * Real.sin (ωk * x)) :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      rw [hcomm, hibp, (hbc j).1, (hbc j).2, zero_mul, zero_mul, sub_self, zero_sub,
        ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [v]; field_simp [hω_pos.ne']
    · have hm_mod : (2 * j + 1) % 2 = 1 := by omega
      have hm1_mod : (2 * j + 1 + 1) % 2 = 0 := by omega
      have hm_div : (2 * j + 1) / 2 = j := by omega
      have hm1_div : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [hm_mod, hm1_mod, hm_div, hm1_div, ↓reduceIte, one_ne_zero]
      let v : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.sin (ωk * x) / ωk
      have hv : ∀ x, HasDerivAt v (Real.sqrt 2 * Real.cos (ωk * x)) x := fun x ↦
        (((((hasDerivAt_id' x).const_mul ωk).sin).const_mul
          (Real.sqrt 2)).div_const ωk).congr_deriv (by field_simp [hω_pos.ne'])
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := deriv^[2 * j + 1] g) (v := v) (u' := deriv^[2 * j + 2] g)
        (v' := fun x ↦ Real.sqrt 2 * Real.cos (ωk * x))
        (fun x _ ↦ hgm.continuous.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hgm_diff x) (fun x _ ↦ hv x)
        (hgm1_cont.intervalIntegrable (μ := volume) 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
      have hv0 : v 0 = 0 := by simp [v]
      have hv1 : v 1 = 0 := by
        dsimp [v, ωk]
        rw [mul_one, show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
          Real.sin_nat_mul_pi, mul_zero, zero_div]
      have hcomm : ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.cos (ωk * x) * deriv^[2 * j + 1] g x =
          ∫ x in (0 : ℝ)..1, deriv^[2 * j + 1] g x * (Real.sqrt 2 * Real.cos (ωk * x)) :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      rw [hcomm, hibp, hv0, hv1, mul_zero, mul_zero, sub_self, zero_sub,
        mul_neg ωk, mul_neg ((-1 : ℝ) ^ j), pow_succ, mul_neg_one, neg_mul,
        ← intervalIntegral.integral_const_mul]
      congr 2
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [v]; field_simp [hω_pos.ne']

theorem sum_dirichletEig_pow_mul_sq_le_integral_iterate_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbc : ∀ j : ℕ, deriv^[2 * j] g 0 = 0 ∧ deriv^[2 * j] g 1 = 0) (m N : ℕ) :
    ∑ k ∈ Finset.range N, (dirichletEig k) ^ m *
        (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * g x) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (deriv^[m] g x) ^ 2 := by
  let e : ℕ → ℝ → ℝ := fun k x ↦
    if m % 2 = 0 then Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x)
    else Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x)
  have he_cont : ∀ k, Continuous (e k) := fun k ↦ by
    dsimp [e]; split_ifs <;> fun_prop
  have he_orth : ∀ j k, ∫ x in (0 : ℝ)..1, e j x * e k x = if j = k then 1 else 0 := fun j k ↦ by
    dsimp [e]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      have hfn : (fun x : ℝ ↦ (Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * π * x)) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x))) =
          fun x ↦ 2 * (TauCeti.PDE.dirichletSineMode j x * TauCeti.PDE.dirichletSineMode k x) := by
        ext x; rw [TauCeti.PDE.dirichletSineMode_apply, TauCeti.PDE.dirichletSineMode_apply]
        have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc (Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * π * x)) *
              (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (((j : ℝ) + 1) * π * x) * Real.sin (((k : ℝ) + 1) * π * x)) := by ring
          _ = _ := by rw [hsqrt]
      rw [hfn, intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul j k]
      by_cases hjk : j = k <;> simp [hjk]
    · simp only [hm, ↓reduceIte]; exact integral_cos_mode_mul j k
  have hrewrite : ∀ k ∈ Finset.range N, (dirichletEig k) ^ m *
      (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * g x) ^ 2 =
      (∫ x in (0 : ℝ)..1, e k x * deriv^[m] g x) ^ 2 := fun k _ ↦ by
    have hid := mul_integral_sine_eq_integral_iterate_deriv hg hbc m k
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hid
    dsimp only [e]
    rw [dirichletEig_apply, ← pow_mul, mul_comm 2 m, pow_mul, ← mul_pow]
    refine hsq.trans ?_
    rw [mul_pow, ← pow_mul, show m / 2 * 2 = 2 * (m / 2) by ring, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [Finset.sum_congr rfl hrewrite]
  exact sum_sq_integral_mul_le_of_orthonormal he_cont he_orth
    (contDiff_iterate_deriv hg m).continuous N

theorem iterate_deriv_zero_one_of_compactSupport {u : ℝ → ℝ}
    (hu : IsCompactlySupportedSmooth01 u) (r : ℕ) :
    deriv^[r] u 0 = 0 ∧ deriv^[r] u 1 = 0 := by
  have hnot0 : (0 : ℝ) ∉ tsupport u := fun h0 ↦ lt_irrefl 0 (hu.tsupport_subset h0).1
  have hnot1 : (1 : ℝ) ∉ tsupport u := fun h1 ↦ lt_irrefl 1 (hu.tsupport_subset h1).2
  have hev0 : u =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hnot0)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hev1 : u =ᶠ[𝓝 1] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hnot1)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hiter : ∀ n : ℕ, deriv^[n] u =ᶠ[𝓝 0] 0 ∧ deriv^[n] u =ᶠ[𝓝 1] 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨hev0, hev1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ 0),
        ih.2.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ 0)⟩
  exact ⟨(hiter r).1.eq_of_nhds, (hiter r).2.eq_of_nhds⟩

theorem iterate_deriv_even_zero_one_of_odd_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hodd : ∀ x, g (-x) = -g x) (hper : ∀ x, g (x + 2) = g x) (j : ℕ) :
    deriv^[2 * j] g 0 = 0 ∧ deriv^[2 * j] g 1 = 0 := by
  have hstep : ∀ n : ℕ, (∀ x, deriv^[n] g (x + 2) = deriv^[n] g x) ∧
      (if n % 2 = 0 then ∀ x, deriv^[n] g (-x) = -deriv^[n] g x
       else ∀ x, deriv^[n] g (-x) = deriv^[n] g x) := fun n ↦ by
    induction n with
    | zero => exact ⟨hper, hodd⟩
    | succ n ih =>
      have hgn_diff : Differentiable ℝ (deriv^[n] g) :=
        (contDiff_infty_iff_deriv.mp (contDiff_iterate_deriv hg n)).1
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        have hd1 := ((hgn_diff (x + 2)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const 2))
        have hd2 := (hgn_diff x).hasDerivAt
        have heq : (deriv^[n] g ∘ fun y ↦ y + 2) = deriv^[n] g := funext ih.1
        rw [heq] at hd1
        simpa using hd1.unique hd2
      · rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
        · have hn0 : (2 * i) % 2 = 0 := by omega
          have hn1 : (2 * i + 1) % 2 = 1 := by omega
          simp only [hn0, ↓reduceIte] at ih
          simp only [hn1, one_ne_zero, ↓reduceIte]
          intro x
          rw [Function.iterate_succ_apply' deriv (2 * i)]
          have hd1 := ((hgn_diff (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
          have hd2 := (hgn_diff x).hasDerivAt.neg
          have heq : (deriv^[2 * i] g ∘ Neg.neg) = fun y ↦ -deriv^[2 * i] g y := funext ih.2
          rw [heq] at hd1
          linarith [hd1.unique hd2]
        · have hn0 : (2 * i + 1) % 2 = 1 := by omega
          have hn1 : (2 * i + 1 + 1) % 2 = 0 := by omega
          simp only [hn0, one_ne_zero, ↓reduceIte] at ih
          simp only [hn1, ↓reduceIte]
          intro x
          rw [Function.iterate_succ_apply' deriv (2 * i + 1)]
          have hd1 := ((hgn_diff (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
          have hd2 := (hgn_diff x).hasDerivAt
          have heq : (deriv^[2 * i + 1] g ∘ Neg.neg) = deriv^[2 * i + 1] g := funext ih.2
          rw [heq] at hd1
          linarith [hd1.unique hd2]
  obtain ⟨hper_j, hodd_j⟩ := hstep (2 * j)
  have hm0 : (2 * j) % 2 = 0 := by omega
  simp only [hm0, ↓reduceIte] at hodd_j
  have h0 : deriv^[2 * j] g 0 = 0 := by
    have h := hodd_j 0; rw [neg_zero] at h; linarith
  have h1 : deriv^[2 * j] g 1 = 0 := by
    have hp := hper_j (-1); have ho := hodd_j 1
    rw [show (-1 : ℝ) + 2 = 1 by ring] at hp; linarith
  exact ⟨h0, h1⟩

/-! ### 2. Smooth Dirichlet spectral scale `IsSmoothDirichletState` and Duhamel bootstrap -/

/-- Smooth Dirichlet spectral state `v ∈ ⋂_{m : ℕ} H^m` (`sineBasis`, `dirichletEig`). -/
abbrev IsSmoothDirichletState (v : StateSpace) : Prop :=
  ∀ m : ℕ, sineBasis.InSpectralSpace dirichletEig (m : ℝ) v

theorem IsSmoothDirichletState.inSpectralSpace_one {v : StateSpace}
    (hv : IsSmoothDirichletState v) :
    sineBasis.InSpectralSpace dirichletEig 1 v := by
  simpa using hv 1

/-- Pointwise trigonometric series evaluation `∑' k, ⟨e_k, v⟩ √2 sin(((k + 1) π) x)`. -/
noncomputable def sineSeriesEval (v : StateSpace) (x : ℝ) : ℝ :=
  ∑' k : ℕ, sineBasis.repr v k * sineModeIterDeriv 0 k x

theorem isSmoothDirichletState_toStateSpaceOfCont {u : ℝ → ℝ}
    (hu : IsCompactlySupportedSmooth01 u) :
    IsSmoothDirichletState (toStateSpaceOfCont u hu.contDiff.continuous) := fun m ↦ by
  rw [sineBasis.inSpectralSpace_iff]
  refine summable_of_sum_range_le (c := ∫ x in (0 : ℝ)..1, (deriv^[m] u x) ^ 2)
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)) fun N ↦ ?_
  have hcongr : ∑ k ∈ Finset.range N,
      (dirichletEig k) ^ (m : ℝ) *
        (sineBasis.repr (toStateSpaceOfCont u hu.contDiff.continuous) k) ^ 2 =
      ∑ k ∈ Finset.range N, (dirichletEig k) ^ m *
        (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * u x) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.rpow_natCast, repr_toStateSpaceOfCont hu.contDiff.continuous k]
  rw [hcongr]
  exact sum_dirichletEig_pow_mul_sq_le_integral_iterate_deriv hu.contDiff
    (fun j ↦ iterate_deriv_zero_one_of_compactSupport hu (2 * j)) m N

theorem isSmoothDirichletState_of_mem_galerkinSubspace {N : ℕ} {v : StateSpace}
    (hv : v ∈ sineBasis.galerkinSubspace N) : IsSmoothDirichletState v := fun m ↦ by
  rw [sineBasis.inSpectralSpace_iff]
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  have h0 : sineBasis.repr v k = 0 := by
    have heq := (sineBasis.mem_galerkinSubspace_iff N v).mp hv
    rw [← heq, sineBasis.repr_galerkinProj,
      ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk, zero_mul]
  rw [h0, zero_pow two_ne_zero, mul_zero]

/-- Summability of `k ↦ (dirichletEig k)⁻¹` (`∑ 1 / ((k+1)² π²) < ∞`). -/
theorem summable_inv_dirichletEig : Summable fun k : ℕ ↦ (dirichletEig k)⁻¹ := by
  have hp : Summable fun k : ℕ ↦ (π ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hs : Summable fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹ := by
      simp
    exact ((summable_nat_add_iff 1).mpr hs).mul_left (π ^ 2)⁻¹
  refine hp.congr fun k ↦ ?_
  rw [dirichletEig_apply, mul_pow, mul_inv, Nat.cast_add, Nat.cast_one, mul_comm]

theorem summable_and_tsum_abs_repr_mul_pow_le {v : StateSpace} (r : ℕ)
    (hv : sineBasis.InSpectralSpace dirichletEig ((r + 1 : ℕ) : ℝ) v) :
    Summable (fun k : ℕ ↦ |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) ∧
      (∑' k : ℕ, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) ^ 2 ≤
        (∑' k : ℕ, (dirichletEig k)⁻¹) *
          sineBasis.spectralNormSq dirichletEig ((r + 1 : ℕ) : ℝ) v := by
  let a : ℕ → ℝ := fun k ↦ (dirichletEig k)⁻¹
  let b : ℕ → ℝ := fun k ↦ (dirichletEig k) ^ ((r + 1 : ℕ) : ℝ) * (sineBasis.repr v k) ^ 2
  have ha : Summable a := summable_inv_dirichletEig
  have hb : Summable b := sineBasis.inSpectralSpace_iff dirichletEig _ v |>.mp hv
  have hterm_sq : ∀ k : ℕ, (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) ^ 2 = a k * b k :=
    fun k ↦ by
      dsimp [a, b]
      have hpos : dirichletEig k ≠ 0 := (dirichletEig_pos k).ne'
      have hpow : ((((k : ℝ) + 1) * π) ^ r) ^ 2 = (dirichletEig k) ^ r := by
        rw [← pow_mul, mul_comm r 2, pow_mul, ← dirichletEig_apply]
      rw [Real.rpow_natCast, mul_pow, sq_abs, hpow, pow_succ]
      field_simp [hpos]; rw [pow_succ]; ring
  have hdom : ∀ k : ℕ, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r ≤
      (1 / 2) * a k + (1 / 2) * b k := fun k ↦ by
    have ha_nn : 0 ≤ a k := inv_nonneg.mpr (dirichletEig_nonneg k)
    have hb_nn : 0 ≤ b k := mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
    have hsq : 0 ≤ (Real.sqrt (a k) - Real.sqrt (b k)) ^ 2 := sq_nonneg _
    have hab : Real.sqrt (a k) * Real.sqrt (b k) =
        |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r := by
      rw [← Real.sqrt_mul ha_nn, ← hterm_sq k, Real.sqrt_sq (by positivity)]
    nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  have hs : Summable fun k : ℕ ↦ |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom
      ((ha.mul_left _).add (hb.mul_left _))
  refine ⟨hs, ?_⟩
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) ^ 2 ≤
      (∑' k : ℕ, a k) * sineBasis.spectralNormSq dirichletEig ((r + 1 : ℕ) : ℝ) v := fun N ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ Real.sqrt (a k)) (fun k ↦ Real.sqrt (b k))
    have hlhs : ∑ k ∈ Finset.range N, Real.sqrt (a k) * Real.sqrt (b k) =
        ∑ k ∈ Finset.range N, |sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.sqrt_mul (inv_nonneg.mpr (dirichletEig_nonneg k)), ← hterm_sq k,
          Real.sqrt_sq (by positivity)]
    have hrhs1 : ∑ k ∈ Finset.range N, (Real.sqrt (a k)) ^ 2 ≤ ∑' k : ℕ, a k := by
      calc ∑ k ∈ Finset.range N, (Real.sqrt (a k)) ^ 2
          = ∑ k ∈ Finset.range N, a k :=
            Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (inv_nonneg.mpr (dirichletEig_nonneg k))
        _ ≤ ∑' k : ℕ, a k := ha.sum_le_tsum _ fun k _ ↦ inv_nonneg.mpr (dirichletEig_nonneg k)
    have hrhs2 : ∑ k ∈ Finset.range N, (Real.sqrt (b k)) ^ 2 ≤
        sineBasis.spectralNormSq dirichletEig ((r + 1 : ℕ) : ℝ) v := by
      rw [sineBasis.spectralNormSq_def]
      calc ∑ k ∈ Finset.range N, (Real.sqrt (b k)) ^ 2
          = ∑ k ∈ Finset.range N, b k := Finset.sum_congr rfl fun k _ ↦
            Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
        _ ≤ ∑' k : ℕ, b k := hb.sum_le_tsum _ fun k _ ↦
            mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
    rw [hlhs] at hcs
    exact hcs.trans (mul_le_mul hrhs1 hrhs2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun k ↦ inv_nonneg.mpr (dirichletEig_nonneg k)))
  exact le_of_tendsto ((hs.hasSum.tendsto_sum_nat).pow 2) (Eventually.of_forall hfin)

theorem contDiff_and_iterate_deriv_sineSeriesEval {v : StateSpace} (hv : IsSmoothDirichletState v) :
    ContDiff ℝ ∞ (sineSeriesEval v) ∧
      ∀ (r : ℕ) (x : ℝ), deriv^[r] (sineSeriesEval v) x =
        ∑' k : ℕ, sineBasis.repr v k * sineModeIterDeriv r k x := by
  let G : ℕ → ℝ → ℝ := fun r x ↦ ∑' k : ℕ, sineBasis.repr v k * sineModeIterDeriv r k x
  have hdom : ∀ r : ℕ, Summable fun k : ℕ ↦
      Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) := fun r ↦
    (summable_and_tsum_abs_repr_mul_pow_le r (hv (r + 1))).1.mul_left (Real.sqrt 2)
  have hbd : ∀ (r k : ℕ) (x : ℝ),
      ‖sineBasis.repr v k * sineModeIterDeriv r k x‖ ≤
        Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) := fun r k x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |sineBasis.repr v k| * |sineModeIterDeriv r k x|
        ≤ |sineBasis.repr v k| * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ r) :=
          mul_le_mul_of_nonneg_left (abs_sineModeIterDeriv_le r k x) (abs_nonneg _)
      _ = Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ r) := by ring
  have hcont : ∀ r : ℕ, Continuous (G r) := fun r ↦
    continuous_tsum (fun k ↦ by
      have hc : Continuous (sineModeIterDeriv r k) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sineModeIterDeriv r k x).continuousAt
      exact continuous_const.mul hc) (hdom r) (hbd r)
  have hderiv : ∀ (r : ℕ) (x : ℝ), HasDerivAt (G r) (G (r + 1) x) x := fun r x ↦ by
    have hs0 : Summable fun k : ℕ ↦ sineBasis.repr v k * sineModeIterDeriv r k x :=
      Summable.of_norm_bounded (hdom r) fun k ↦ hbd r k x
    exact hasDerivAt_tsum_of_isPreconnected (hdom (r + 1)) isOpen_univ isPreconnected_univ
      (fun k y _ ↦ (hasDerivAt_sineModeIterDeriv r k y).const_mul (sineBasis.repr v k))
      (fun k y _ ↦ hbd (r + 1) k y) (mem_univ x) hs0 (mem_univ x)
  have hcd_nat : ∀ (n : ℕ) (r : ℕ), ContDiff ℝ n (G r) := fun n ↦ by
    induction n with
    | zero => intro r; exact contDiff_zero.mpr (hcont r)
    | succ n ih =>
      intro r
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hderiv r x).differentiableAt, by simp, ?_⟩
      rw [show deriv (G r) = G (r + 1) from funext fun x ↦ (hderiv r x).deriv]
      exact ih (r + 1)
  have hiter : ∀ r : ℕ, deriv^[r] (G 0) = G r := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      exact funext fun x ↦ (hderiv r x).deriv
  exact ⟨contDiff_infty.mpr fun n ↦ hcd_nat n 0, fun r x ↦ congr_fun (hiter r) x⟩

theorem sineSeriesEval_zero_one_odd_periodic (v : StateSpace) :
    sineSeriesEval v 0 = 0 ∧ sineSeriesEval v 1 = 0 ∧
      (∀ x, sineSeriesEval v (-x) = -sineSeriesEval v x) ∧
      (∀ x, sineSeriesEval v (x + 2) = sineSeriesEval v x) := by
  refine ⟨by simp [sineSeriesEval, (sineModeIterDeriv_even_zero_one 0 _).1],
    by simp [sineSeriesEval, (sineModeIterDeriv_even_zero_one 0 _).2], fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [sineSeriesEval, sineModeIterDeriv_zero_neg, mul_neg, tsum_neg]
  · simp only [sineSeriesEval, sineModeIterDeriv_zero_add_two]

theorem sineSeriesEval_ae_eq {v : StateSpace}
    (hv : sineBasis.InSpectralSpace dirichletEig ((1 : ℕ) : ℝ) v) :
    sineSeriesEval v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ⇑v := by
  have hs_abs := (summable_and_tsum_abs_repr_mul_pow_le 0 hv).1
  simp only [pow_zero, mul_one] at hs_abs
  have hcont : Continuous (sineSeriesEval v) :=
    continuous_tsum (fun k ↦ by unfold sineModeIterDeriv; fun_prop)
      (hs_abs.mul_left (Real.sqrt 2)) fun k x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |sineBasis.repr v k| * |sineModeIterDeriv 0 k x|
            ≤ |sineBasis.repr v k| * (Real.sqrt 2 * 1) :=
              mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k x)
                (abs_nonneg _)
          _ = Real.sqrt 2 * |sineBasis.repr v k| := by ring
  let w : StateSpace := toStateSpaceOfCont (sineSeriesEval v) hcont
  have hw_eq : w = v := by
    apply sineBasis.repr.injective; ext k
    rw [repr_toStateSpaceOfCont hcont k]
    have hfn : (fun x : ℝ ↦ TauCeti.PDE.dirichletSineMode k x * sineSeriesEval v x) =
        fun x ↦ ∑' m : ℕ, sineBasis.repr v m * Real.sqrt 2 *
          (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode m x) := by
      ext x; rw [sineSeriesEval, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      simp only [sineModeIterDeriv_zero, TauCeti.PDE.dirichletSineMode_apply]; ring
    rw [hfn, intervalIntegral.integral_of_le zero_le_one]
    let F : ℕ → ℝ → ℝ := fun m x ↦ sineBasis.repr v m * Real.sqrt 2 *
      (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode m x)
    have hu_sum : Summable fun m : ℕ ↦ Real.sqrt 2 * |sineBasis.repr v m| :=
      hs_abs.mul_left (Real.sqrt 2)
    have hF_bd : ∀ m x, ‖F m x‖ ≤ Real.sqrt 2 * |sineBasis.repr v m| := fun m x ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos),
        TauCeti.PDE.dirichletSineMode_apply]
      calc |sineBasis.repr v m| * Real.sqrt 2 *
            (|Real.sin (((k : ℝ) + 1) * π * x)| * |Real.sin (((m : ℝ) + 1) * π * x)|)
          ≤ |sineBasis.repr v m| * Real.sqrt 2 * (1 * 1) := by
            gcongr <;> exact Real.abs_sin_le_one _
        _ = Real.sqrt 2 * |sineBasis.repr v m| := by ring
    have hlint_ne_top : (∑' m : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖F m x‖ₑ) ≠ ⊤ := by
      let uNN : ℕ → ℝ≥0 := fun m ↦ ⟨Real.sqrt 2 * |sineBasis.repr v m|, by positivity⟩
      have hle : (∑' m : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖F m x‖ₑ) ≤ ∑' m : ℕ, (uNN m : ℝ≥0∞) :=
        tsum_le_tsum fun m ↦ by
          calc ∫⁻ x in Ioc (0 : ℝ) 1, ‖F m x‖ₑ
              ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (uNN m) :=
                lintegral_mono fun x ↦ by
                  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hF_bd m x)
            _ = (uNN m : ℝ≥0∞) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
                  ENNReal.ofReal_coe_nnreal]
      exact ne_top_of_le_ne_top
        ((ENNReal.tsum_coe_ne_top_iff_summable).mpr (NNReal.summable_coe.mp hu_sum)) hle
    have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Ioc (0 : ℝ) 1)) := fun m ↦
      (by simp only [F, TauCeti.PDE.dirichletSineMode_apply]; fun_prop :
        Continuous (F m)).aestronglyMeasurable
    rw [integral_tsum hF_meas hlint_ne_top]
    have hterm : ∀ m : ℕ, ∫ x in Ioc (0 : ℝ) 1, F m x =
        if m = k then sineBasis.repr v k / Real.sqrt 2 else 0 := fun m ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      simp only [F]
      rw [intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul k m]
      by_cases hmk : m = k
      · subst hmk; simp only [↓reduceIte]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']
        rw [Real.sq_sqrt zero_le_two]
      · have hkm : k ≠ m := fun h ↦ hmk h.symm
        simp [hmk, hkm]
    simp_rw [hterm]
    rw [tsum_ite_eq]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  have hae_w : ⇑w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] sineSeriesEval v :=
    coeFn_toStateSpaceOfCont hcont
  rw [hw_eq] at hae_w
  exact hae_w.symm

theorem integral_deriv_sineSeriesEval_sq {v : StateSpace} (hv : IsSmoothDirichletState v) :
    ∫ x in (0 : ℝ)..1, (deriv (sineSeriesEval v) x) ^ 2 =
      sineBasis.spectralNormSq dirichletEig 1 v := by
  obtain ⟨hcd, hiter⟩ := contDiff_and_iterate_deriv_sineSeriesEval hv
  have hg_bc := iterate_deriv_even_zero_one_of_odd_periodic hcd
    (sineSeriesEval_zero_one_odd_periodic v).2.2.1 (sineSeriesEval_zero_one_odd_periodic v).2.2.2
  have hrepr_eq : ∀ k : ℕ, sineBasis.repr v k =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode k x * sineSeriesEval v x := fun k ↦ by
    have hae := sineSeriesEval_ae_eq (hv 1)
    have h1 := repr_toStateSpaceOfCont hcd.continuous k
    have heq : toStateSpaceOfCont (sineSeriesEval v) hcd.continuous = v :=
      Lp.ext ((coeFn_toStateSpaceOfCont hcd.continuous).trans hae)
    rwa [heq] at h1
  refine le_antisymm ?_ ?_
  · let S : ℕ → ℝ → ℝ := fun N x ↦
      ∑ k ∈ Finset.range N, sineBasis.repr v k * sineModeIterDeriv 1 k x
    have hS_sq : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, (S N x) ^ 2 =
        ∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr v k) ^ 2 := fun N ↦ by
      have hfn : (fun x ↦ (S N x) ^ 2) = fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (sineBasis.repr v j * (((j : ℝ) + 1) * π) *
            (sineBasis.repr v k * (((k : ℝ) + 1) * π))) *
          ((Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
            (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))) := by
        ext x; simp only [S, sineModeIterDeriv_one, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfn, intervalIntegral.integral_finsetSum fun j _ ↦ by
        have hc : Continuous fun x ↦ ∑ k ∈ Finset.range N,
            (sineBasis.repr v j * (((j : ℝ) + 1) * π) *
              (sineBasis.repr v k * (((k : ℝ) + 1) * π))) *
            ((Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
              (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))) := by fun_prop
        exact hc.intervalIntegrable (μ := volume) 0 1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)]
      have hterm : ∀ k ∈ Finset.range N,
          ∫ x in (0 : ℝ)..1, (sineBasis.repr v j * (((j : ℝ) + 1) * π) *
              (sineBasis.repr v k * (((k : ℝ) + 1) * π))) *
            ((Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
              (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))) =
          if j = k then dirichletEig j * (sineBasis.repr v j) ^ 2 else 0 := fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_cos_mode_mul j k]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte, mul_one, dirichletEig_apply]; ring
        · simp [hjk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hs1 := (summable_and_tsum_abs_repr_mul_pow_le 1 (hv 2)).1.mul_left (Real.sqrt 2)
    have hM_def : ∀ x : ℝ, deriv (sineSeriesEval v) x =
        ∑' k : ℕ, sineBasis.repr v k * sineModeIterDeriv 1 k x := hiter 1
    let M : ℝ := ∑' k : ℕ, Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ 1)
    have hS_bd : ∀ N x, |S N x| ≤ M := fun N x ↦ by
      calc |S N x| ≤ ∑ k ∈ Finset.range N, |sineBasis.repr v k * sineModeIterDeriv 1 k x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N,
            Real.sqrt 2 * (|sineBasis.repr v k| * (((k : ℝ) + 1) * π) ^ 1) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            calc |sineBasis.repr v k| * |sineModeIterDeriv 1 k x|
                ≤ |sineBasis.repr v k| * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ 1) :=
                  mul_le_mul_of_nonneg_left (abs_sineModeIterDeriv_le 1 k x) (abs_nonneg _)
              _ = _ := by ring
        _ ≤ M := hs1.sum_le_tsum _ fun _ _ ↦ by positivity
    have hint_tend : Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..1, (S N x) ^ 2) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, (deriv (sineSeriesEval v) x) ^ 2)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
        (fun N ↦ (by unfold S; fun_prop : Continuous fun x ↦ (S N x) ^ 2).aestronglyMeasurable)
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (fun N ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd N x) 2)
        (Eventually.of_forall fun x ↦ ?_)
      rw [hM_def x]
      have hhas : HasSum (fun k : ℕ ↦ sineBasis.repr v k * sineModeIterDeriv 1 k x)
          (∑' k : ℕ, sineBasis.repr v k * sineModeIterDeriv 1 k x) :=
        (Summable.of_norm_bounded hs1 fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |sineBasis.repr v k| * |sineModeIterDeriv 1 k x|
              ≤ |sineBasis.repr v k| * (Real.sqrt 2 * (((k : ℝ) + 1) * π) ^ 1) :=
                mul_le_mul_of_nonneg_left (abs_sineModeIterDeriv_le 1 k x) (abs_nonneg _)
            _ = _ := by ring).hasSum
      exact (hhas.tendsto_sum_nat).pow 2
    have hrhs_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        dirichletEig k * (sineBasis.repr v k) ^ 2) atTop
        (𝓝 (sineBasis.spectralNormSq dirichletEig 1 v)) := by
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 v).mp hv.inSpectralSpace_one
      have heq : (fun k : ℕ ↦ dirichletEig k * (sineBasis.repr v k) ^ 2) =
          fun k ↦ (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr v k) ^ 2 := by
        ext k; rw [Real.rpow_one]
      rw [sineBasis.spectralNormSq_def, heq]
      exact hs.hasSum.tendsto_sum_nat
    exact le_of_eq (tendsto_nhds_unique hint_tend (by simpa only [hS_sq] using hrhs_tend))
  · rw [sineBasis.spectralNormSq_def]
    have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 v).mp hv.inSpectralSpace_one
    refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
    have hcongr : ∑ k ∈ Finset.range N, (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr v k) ^ 2 =
        ∑ k ∈ Finset.range N, (dirichletEig k) ^ 1 *
          (Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
            TauCeti.PDE.dirichletSineMode k x * sineSeriesEval v x) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_one, pow_one, hrepr_eq k]
    rw [hcongr]
    exact sum_dirichletEig_pow_mul_sq_le_integral_iterate_deriv hcd hg_bc 1 N

theorem repr_second_deriv_sineSeriesEval {v : StateSpace} (hv : IsSmoothDirichletState v) (k : ℕ) :
    sineBasis.repr (toStateSpaceOfCont (deriv^[2] (sineSeriesEval v))
      (contDiff_iterate_deriv (contDiff_and_iterate_deriv_sineSeriesEval hv).1 2).continuous) k =
      -dirichletEig k * sineBasis.repr v k := by
  obtain ⟨hcd, _⟩ := contDiff_and_iterate_deriv_sineSeriesEval hv
  have hg_bc := iterate_deriv_even_zero_one_of_odd_periodic hcd
    (sineSeriesEval_zero_one_odd_periodic v).2.2.1 (sineSeriesEval_zero_one_odd_periodic v).2.2.2
  have hid := mul_integral_sine_eq_integral_iterate_deriv hcd hg_bc 2 k
  have hrepr_v : sineBasis.repr v k =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode k x * sineSeriesEval v x := by
    have hae := sineSeriesEval_ae_eq (hv 1)
    have h1 := repr_toStateSpaceOfCont hcd.continuous k
    have heq : toStateSpaceOfCont (sineSeriesEval v) hcd.continuous = v :=
      Lp.ext ((coeFn_toStateSpaceOfCont hcd.continuous).trans hae)
    rwa [heq] at h1
  rw [repr_toStateSpaceOfCont (contDiff_iterate_deriv hcd 2).continuous k]
  simp only [Nat.reduceDiv, pow_one, Nat.mod_self, ↓reduceIte] at hid
  rw [← hrepr_v, ← dirichletEig_apply] at hid
  have hint_eq : ∫ x in (0 : ℝ)..1,
      Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x) * deriv^[2] (sineSeriesEval v) x =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode k x * deriv^[2] (sineSeriesEval v) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [TauCeti.PDE.dirichletSineMode_apply, mul_assoc]
  rw [hint_eq] at hid; linarith

private lemma iterate_deriv_mul {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (n : ℕ) (x : ℝ) :
    deriv^[n] (fun y ↦ u y * v y) x =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * deriv^[i] u x * deriv^[n - i] v x := by
  induction n generalizing u v x with
  | zero => simp
  | succ n ih =>
    have hu_d : Differentiable ℝ u := (contDiff_infty_iff_deriv.mp hu).1
    have hv_d : Differentiable ℝ v := (contDiff_infty_iff_deriv.mp hv).1
    have hu' : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
    have hv' : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
    have hprod_eq : deriv (fun y ↦ u y * v y) =
        fun y ↦ deriv u y * v y + u y * deriv v y := funext fun y ↦
      ((hu_d y).hasDerivAt.mul (hv_d y).hasDerivAt).deriv
    have hlin : ∀ (a b : ℝ → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        ∀ m y, deriv^[m] (fun z ↦ a z + b z) y = deriv^[m] a y + deriv^[m] b y := by
      intro a b ha hb m
      induction m generalizing a b with
      | zero => intro y; rfl
      | succ m ihm =>
        intro y
        have hsum_fn : deriv^[m] (fun z ↦ a z + b z) =
            fun z ↦ deriv^[m] a z + deriv^[m] b z := funext (ihm a b ha hb)
        rw [Function.iterate_succ_apply', hsum_fn, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        exact (((contDiff_infty_iff_deriv.mp (contDiff_iterate_deriv ha m)).1 y).hasDerivAt.add
          ((contDiff_infty_iff_deriv.mp (contDiff_iterate_deriv hb m)).1 y).hasDerivAt).deriv
    rw [Function.iterate_succ_apply, hprod_eq,
      hlin _ _ (hu'.mul hv) (hu.mul hv') n x, ih hu' hv x, ih hu hv' x]
    have hs1 : ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * deriv^[i] (deriv u) x * deriv^[n - i] v x =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℝ) * deriv^[i + 1] u x * deriv^[n - i] v x :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one]
    have hs2 : ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * deriv^[i] u x * deriv^[n - i] (deriv v) x =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℝ) * deriv^[i] u x * deriv^[n + 1 - i] v x :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
          show n - i + 1 = n + 1 - i by omega]
    have hL1 : ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * deriv^[i + 1] u x * deriv^[n - i] v x =
        (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x) +
          deriv^[n + 1] u x * v x := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
    have hL2 : ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * deriv^[i] u x * deriv^[n + 1 - i] v x =
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x) +
          u x * deriv^[n + 1] v x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
        Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hR : ∑ i ∈ Finset.range (n + 1 + 1),
        (Nat.choose (n + 1) i : ℝ) * deriv^[i] u x * deriv^[n + 1 - i] v x =
        (∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x) +
          deriv^[n + 1] u x * v x + u x * deriv^[n + 1] v x := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
        Function.iterate_zero, id_eq, Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ k ∈ Finset.range n,
        (Nat.choose n k : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x +
      ∑ k ∈ Finset.range n,
        (Nat.choose n (k + 1) : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x =
      ∑ k ∈ Finset.range n,
        (Nat.choose (n + 1) (k + 1) : ℝ) * deriv^[k + 1] u x * deriv^[n - k] v x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hs1, hs2, hL1, hL2, hR, ← hmid]; ring

/-- Iterated-derivative chain-rule bound `|(h ∘ g)^{(m+1)}(x)| ≤ C * (1 + |g^{(m+1)}(x)|)` under
uniform `C^m` bounds on `g`. -/
theorem exists_iterate_deriv_comp_bound (m : ℕ) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ∀ {A : ℝ}, 0 ≤ A →
      ∃ C ≥ 0, ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
        (∀ j ≤ m, ∀ x, |deriv^[j] g x| ≤ A) →
        ∀ x, |deriv^[m + 1] (h ∘ g) x| ≤ C * (1 + |deriv^[m + 1] g x|) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h hh A hA
    have hh' : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-A) A) hh'.continuous.continuousOn
    let C₀ : ℝ := max M₀ 0
    have hC₀_nn : 0 ≤ C₀ := le_max_right M₀ 0
    have hdh_le : ∀ z : ℝ, |z| ≤ A → |deriv h z| ≤ C₀ := fun z hz ↦ by
      have h1 : ‖deriv h z‖ ≤ M₀ := hM₀ z (abs_le.mp hz)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M₀ 0)
    rcases m with _ | m
    · refine ⟨C₀, hC₀_nn, fun {g} hg hbd x ↦ ?_⟩
      have hcomp_d : deriv (h ∘ g) x = deriv h (g x) * deriv g x :=
        (((contDiff_infty_iff_deriv.mp hh).1 (g x)).hasDerivAt.comp x
          ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt).deriv
      simp only [Nat.zero_add, Function.iterate_one, hcomp_d, abs_mul]
      calc |deriv h (g x)| * |deriv g x|
          ≤ C₀ * |deriv g x| :=
            mul_le_mul_of_nonneg_right (hdh_le _ (hbd 0 le_rfl x)) (abs_nonneg _)
        _ ≤ C₀ * (1 + |deriv g x|) := by nlinarith
    · have hih_sub : ∀ k : Fin (m + 1), ∃ Ck ≥ 0, ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
          (∀ j ≤ m + 1, ∀ x, |deriv^[j] g x| ≤ A) →
          ∀ x, |deriv^[k.1 + 1] (deriv h ∘ g) x| ≤ Ck := fun k ↦ by
        obtain ⟨Ck, hCk_nn, hCk⟩ := ih k.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)) hh' hA
        refine ⟨Ck * (1 + A), by positivity, fun {g} hg hbd x ↦ ?_⟩
        have h1 := hCk hg
          (fun j hj y ↦ hbd j (hj.trans (Nat.le_succ_of_le (Nat.le_of_lt_succ k.2))) y) x
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by linarith [hbd (k.1 + 1) k.2 x]) hCk_nn)
      choose C_fn hC_fn using hih_sub
      let C_sum : ℝ := C₀ + ∑ k : Fin (m + 1),
        (Nat.choose (m + 1) (k.1 + 1) : ℝ) * C_fn k * A
      have hC_sum_nn : 0 ≤ C_sum := add_nonneg hC₀_nn
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hC_fn k).1) hA)
      refine ⟨C_sum, hC_sum_nn, fun {g} hg hbd x ↦ ?_⟩
      have hcomp1 : deriv (h ∘ g) = fun y ↦ (deriv h ∘ g) y * deriv g y := funext fun y ↦
        (((contDiff_infty_iff_deriv.mp hh).1 (g y)).hasDerivAt.comp y
          ((contDiff_infty_iff_deriv.mp hg).1 y).hasDerivAt).deriv
      have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
      have hgoal_eq : deriv^[m + 1 + 1] (h ∘ g) x =
          (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (k + 1) : ℝ) * deriv^[k + 1] (deriv h ∘ g) x *
              deriv^[m + 1 - (k + 1) + 1] g x) +
            (deriv h ∘ g) x * deriv^[m + 2] g x := by
        rw [Function.iterate_succ_apply, hcomp1,
          iterate_deriv_mul (hh'.comp hg) hg' (m + 1) x, Finset.sum_range_succ' _ (m + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
          Nat.sub_zero]
        rfl
      rw [hgoal_eq]
      have h0_term : |(deriv h ∘ g) x * deriv^[m + 2] g x| ≤ C₀ * |deriv^[m + 2] g x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hdh_le _ (hbd 0 (Nat.zero_le _) x)) (abs_nonneg _)
      have hrest : |∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (k + 1) : ℝ) * deriv^[k + 1] (deriv h ∘ g) x *
            deriv^[m + 1 - (k + 1) + 1] g x| ≤
          ∑ k : Fin (m + 1), (Nat.choose (m + 1) (k.1 + 1) : ℝ) * C_fn k * A := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun k ↦ (Nat.choose (m + 1) (k + 1) : ℝ) * deriv^[k + 1] (deriv h ∘ g) x *
            deriv^[m + 1 - (k + 1) + 1] g x) (m + 1)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := (hC_fn k).2 hg hbd x
        have h2 := hbd (m + 1 - (k.1 + 1) + 1) (by omega) x
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC_fn k).1)
      have htri := abs_add_le
        (∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (k + 1) : ℝ) * deriv^[k + 1] (deriv h ∘ g) x *
            deriv^[m + 1 - (k + 1) + 1] g x)
        ((deriv h ∘ g) x * deriv^[m + 2] g x)
      have hsum_nn : 0 ≤ ∑ k : Fin (m + 1),
          (Nat.choose (m + 1) (k.1 + 1) : ℝ) * C_fn k * A :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_fn k).1) hA
      rw [show C_sum = C₀ + ∑ k : Fin (m + 1),
        (Nat.choose (m + 1) (k.1 + 1) : ℝ) * C_fn k * A from rfl]
      nlinarith [abs_nonneg (deriv^[m + 2] g x)]


/-- Orthogonality of `sineModeIterDeriv r` on `[0, 1]`. -/
theorem integral_sineModeIterDeriv_mul (r : ℕ) :
    ∀ j k : ℕ, ∫ x in (0 : ℝ)..1, sineModeIterDeriv r j x * sineModeIterDeriv r k x =
      if j = k then (dirichletEig j) ^ r else 0 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro j k
    rcases r with _ | _ | r
    · have hfn : (fun x : ℝ ↦ sineModeIterDeriv 0 j x * sineModeIterDeriv 0 k x) =
          fun x ↦ 2 * (TauCeti.PDE.dirichletSineMode j x *
            TauCeti.PDE.dirichletSineMode k x) := by
        ext x
        rw [sineModeIterDeriv_zero, sineModeIterDeriv_zero,
          TauCeti.PDE.dirichletSineMode_apply, TauCeti.PDE.dirichletSineMode_apply]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc (Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * π * x)) *
              (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * x))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (((j : ℝ) + 1) * π * x) * Real.sin (((k : ℝ) + 1) * π * x)) := by ring
          _ = _ := by rw [h2]
      rw [hfn, intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul j k]
      by_cases hjk : j = k <;> simp [hjk]
    · have hfn : (fun x : ℝ ↦ sineModeIterDeriv 1 j x * sineModeIterDeriv 1 k x) =
          fun x ↦ (((j : ℝ) + 1) * π * (((k : ℝ) + 1) * π)) *
            ((Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * π * x)) *
              (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * π * x))) := by
        ext x; simp only [sineModeIterDeriv_one]; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_cos_mode_mul j k]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, mul_one, dirichletEig_apply]; ring
      · simp [hjk]
    · have hfn : (fun x : ℝ ↦ sineModeIterDeriv (r + 2) j x * sineModeIterDeriv (r + 2) k x) =
          fun x ↦ (dirichletEig j * dirichletEig k) *
            (sineModeIterDeriv r j x * sineModeIterDeriv r k x) := by
        ext x; simp only [sineModeIterDeriv_add_two]; ring
      rw [hfn, intervalIntegral.integral_const_mul, ih r (by omega) j k]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, pow_add]; ring
      · simp [hjk]

end

end Papers.arxiv_2510_01950
