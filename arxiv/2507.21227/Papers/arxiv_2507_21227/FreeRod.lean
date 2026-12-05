module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic
public import Papers.arxiv_2507_21227.EnergyFreeRod
public import Papers.arxiv_2507_21227.EnergyTethered
public import Papers.arxiv_2507_21227.MaximalSolution
public import Papers.arxiv_2507_21227.ConstantCurvatureEstimates

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Free-Endpoint Elastic Rod: Global Existence and Finite-Time Blow-Up

Formalizes Section 3 of Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod
in an expanding universe"*, `arXiv:2507.21227v1`, using standard Lean axioms:

1. **Initial energy and `L^∞` control**: `H(0) = -∫_0^1 K(0, λ) dλ` (`rodEnergy_zero_eq`) and
   the energy-to-`L^∞` bound `\eqref{Linftybound}` (`spatialSupNorm_sq_le_rodEnergy_zero_add`).
2. **Global existence for nonpositive curvature (Theorem 3.1)**: global existence `T = ⊤` and
   uniform `L^∞` bound `‖u(τ, ·)‖_{L^∞} ≤ √H(0)` whenever `K̇ ≥ 0` and `K ≤ 0`
   (`freeRod_global_of_nonpos`, `exists_global_freeRod_of_nonpos`).
3. **Global existence for small nonnegative curvature (Theorem 3.2, `\label{globalintime}`)**:
   global existence `T = ⊤` and `‖u(τ, ·)‖_{L^∞} < 1` when `K̇ ≥ 0` and `0 ≤ K ≤ κ < e^{-2}`,
   plus footnote sharpness (`freeRod_global_of_lt_exp_neg_two`, `exp_neg_two_sharpness`).
4. **Finite-time blow-up for large curvature (Theorem 3.3, `\label{blowupThm}`)**: boundary-
   independent ODE comparison blow-up before `π / (2 √κ) < 1 / 2` whenever `K ≥ κ > π²`
   (`not_mem_timeInterval_of_ge_pi_sq`, `freeRod_blowup_of_gt_pi_sq`,
   `exists_blowup_freeRod_of_gt_pi_sq`).

## Main declarations

- `Papers.«arxiv-2507.21227».rodEnergy_zero_eq`,
  `Papers.«arxiv-2507.21227».rodEnergy_zero_nonneg_of_nonpos`,
  `Papers.«arxiv-2507.21227».spatialSupNorm_sq_le_rodEnergy_zero_add`.
- `Papers.«arxiv-2507.21227».freeRod_global_of_nonpos`,
  `Papers.«arxiv-2507.21227».exists_global_freeRod_of_nonpos`.
- `Papers.«arxiv-2507.21227».freeRod_global_of_lt_exp_neg_two`,
  `Papers.«arxiv-2507.21227».exists_global_freeRod_of_lt_exp_neg_two`,
  `Papers.«arxiv-2507.21227».exp_neg_two_sharpness`.
- `Papers.«arxiv-2507.21227».not_mem_timeInterval_of_ge_pi_sq`,
  `Papers.«arxiv-2507.21227».lifespan_lt_half_of_ge_pi_sq`,
  `Papers.«arxiv-2507.21227».freeRod_blowup_of_gt_pi_sq`,
  `Papers.«arxiv-2507.21227».exists_blowup_freeRod_of_gt_pi_sq`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`, lines 239–388): Theorems 3.1, 3.2
  (`\label{globalintime}`), Footnote 2 (`x² - κ e^{2x} > 0 ↔ κ < e^{-2}`), and Theorem 3.3
  (`\label{blowupThm}`).

## Formalization notes

Section 3 statements hold under the `C^1` characteristic IBVP formulation `IsSolutionIBVP`;
see `MaximalSolution.lean` for the Appendix B corner compatibility requirement
`K(0, 0) = K(0, 1) = 0` for `C^2` regularity.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Initial Energy and Energy-to-`L^∞` Estimate -/

/-- At `τ = 0`, any `C^1` characteristic solution of the free-endpoint rod IBVP (`\label{IBVP}`)
has initial energy `H(0) = -∫_0^1 K(0, y) dy`. -/
theorem rodEnergy_zero_eq {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} (hu : IsSolutionIBVP K T u) :
    rodEnergy (timeInterval T) K u 0 = -∫ y in (0 : ℝ)..1, K (0, y) := by
  rw [rodEnergy_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy
  have hu0 : u (0, y) = 0 := hu.init_pos y hy
  have hut0 : partialTauOn (timeInterval T) u (0, y) = 0 := hu.init_vel y hy
  have hul0 : partialLambda u (0, y) = 0 := by
    rw [partialLambda_def]
    exact ((hasDerivWithinAt_const y rodInterval (0 : ℝ)).congr hu.init_pos hu0).derivWithin
      (uniqueDiffOn_rodInterval y hy)
  simp [hu0, hut0, hul0]

/-- If `K ≤ 0` on `[0, ∞) × [0, 1]`, then the initial rod energy `H(0)` is nonnegative. -/
theorem rodEnergy_zero_nonneg_of_nonpos {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0) :
    0 ≤ rodEnergy (timeInterval T) K u 0 := by
  rw [rodEnergy_zero_eq hu, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
    neg_nonneg.mpr (hK_nonpos (0, y)
      (mem_nonnegHalfPlaneStrip_iff.mpr ⟨le_rfl, by rwa [rodInterval_def]⟩))

/-- Energy-to-`L^∞` estimate `\eqref{Linftybound}`: for any `C^1` solution of IBVP
(`\label{IBVP}`) with `K̇ ≥ 0` and any `τ ∈ [0, T)`,
`‖u(τ, ·)‖_{L^∞}^2 ≤ H(0) + ∫_0^1 K(τ, y) e^{-2 u(τ, y)} dy`. -/
theorem spatialSupNorm_sq_le_rodEnergy_zero_add {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP K T u) (hK : IsTimeMonotoneCurvature K)
    {τ : ℝ} (hτ : τ ∈ timeInterval T) :
    spatialSupNorm u τ ^ 2 ≤
      rodEnergy (timeInterval T) K u 0 +
        ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) := by
  have hJ : UniqueDiffOn ℝ (timeInterval T) := uniqueDiffOn_timeInterval hu.pos_T
  have hu_strip : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn
  have hu_slice : ContDiffOn ℝ 1 (fun y ↦ u (τ, y)) rodInterval :=
    hu_strip.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨hτ, hy⟩
  have hsup_le := spatialSupNorm_sq_le_l2_of_bdry_zero hu_slice (hu.bdry_left τ hτ)
  have hK_cont : ContinuousOn K (timeInterval T ×ˢ rodInterval) :=
    (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn.mono fun p hp ↦
      mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hp.1).1, hp.2⟩
  have htau_sq : IntervalIntegrable (fun y ↦ partialTauOn (timeInterval T) u (τ, y) ^ 2)
      volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((continuousOn_partialTauOn hJ hu_strip).pow 2).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩)
  have hlam_sq : IntervalIntegrable (fun y ↦ partialLambda u (τ, y) ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((continuousOn_partialLambda hJ hu_strip).pow 2).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩)
  have hpot : IntervalIntegrable (fun y ↦ K (τ, y) * Real.exp (-2 * u (τ, y))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((hK_cont.mul (Real.continuous_exp.comp_continuousOn
        (hu_strip.continuousOn.const_smul (-2 : ℝ)))).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩))
  have hl2_le : (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) ≤
      ∫ y in (0 : ℝ)..1,
        (partialTauOn (timeInterval T) u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hlam_sq (htau_sq.add hlam_sq) fun y _ ↦
      le_add_of_nonneg_left (sq_nonneg _)
  have hsplit : rodEnergy (timeInterval T) K u τ =
      (∫ y in (0 : ℝ)..1,
        (partialTauOn (timeInterval T) u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2)) -
        ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) := by
    rw [rodEnergy_def, intervalIntegral.integral_sub (htau_sq.add hlam_sq) hpot]
  have hanti := rodEnergy_antitone hu hK le_rfl (mem_timeInterval_iff.mp hτ).1 hτ
  linarith

/-! ### 2. Theorem 3.1: Global Existence for Nonpositive Curvature -/

/-- **Theorem 3.1**: If `K̇ ≥ 0` and `K ≤ 0` on `[0, ∞) × [0, 1]`, then any maximal solution
`(T, u)` of the free-endpoint rod IBVP (`\label{IBVP}`) exists globally in time (`T = ⊤`) and
remains uniformly bounded by `‖u(τ, ·)‖_{L^∞} ≤ √H(0)` for all `τ ≥ 0`. -/
theorem freeRod_global_of_nonpos {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hK : IsTimeMonotoneCurvature K)
    (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0)
    (hmax : IsMaximalSolutionIBVP K T u) :
    T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ →
      spatialSupNorm u τ ≤ Real.sqrt (rodEnergy (timeInterval T) K u 0) := by
  have hu := hmax.toIsSolution
  have hK_cont : ContinuousOn K nonnegHalfPlaneStrip :=
    (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  have hbdd : ∀ τ ∈ timeInterval T,
      spatialSupNorm u τ ≤ Real.sqrt (rodEnergy (timeInterval T) K u 0) := fun τ hτ ↦ by
    have hpot_nonpos : ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (hK_nonpos (τ, y) (mem_nonnegHalfPlaneStrip_iff.mpr
            ⟨(mem_timeInterval_iff.mp hτ).1, by rwa [rodInterval_def]⟩))
          (Real.exp_pos _).le)
    have hsq := spatialSupNorm_sq_le_rodEnergy_zero_add hu hK hτ
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hT_top : T = ⊤ := isMaximalSolutionIBVP_global_of_bdd hK_cont hmax hbdd
  refine ⟨hT_top, fun τ hτ ↦ hbdd τ ?_⟩
  rw [hT_top, timeInterval_top]
  exact hτ

/-- Global existence and uniform boundedness for `\eqref{IBVP}` when `K̇ ≥ 0` and `K ≤ 0`. -/
theorem exists_global_freeRod_of_nonpos {K : ℝ × ℝ → ℝ} (hK : IsTimeMonotoneCurvature K)
    (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0) :
    ∃ u : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP K ⊤ u ∧
      0 ≤ rodEnergy (timeInterval ⊤) K u 0 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        spatialSupNorm u τ ≤ Real.sqrt (rodEnergy (timeInterval ⊤) K u 0) := by
  obtain ⟨T, u, hmax⟩ :=
    exists_isMaximalSolutionIBVP (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  obtain ⟨rfl, hbdd⟩ := freeRod_global_of_nonpos hK hK_nonpos hmax
  exact ⟨u, hmax, rodEnergy_zero_nonneg_of_nonpos hmax.toIsSolution hK_nonpos, hbdd⟩

/-! ### 3. Theorem 3.2: Global Existence for `0 ≤ K ≤ κ < e^{-2}` and Footnote Sharpness -/

/-- **Theorem 3.2 (`\label{globalintime}`)**: If `K̇ ≥ 0` and `0 ≤ K ≤ κ < e^{-2}` on
`[0, ∞) × [0, 1]`, then any maximal solution `(T, u)` of the free-endpoint rod IBVP
(`\label{IBVP}`) exists globally in time (`T = ⊤`) and satisfies `‖u(τ, ·)‖_{L^∞} < 1` for all
`τ ≥ 0`. -/
theorem freeRod_global_of_lt_exp_neg_two {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ0 : 0 ≤ κ) (hκ_lt : κ < Real.exp (-2))
    (hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ)
    (hmax : IsMaximalSolutionIBVP K T u) :
    T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < 1 := by
  have hu := hmax.toIsSolution
  have hK_cont : ContinuousOn K nonnegHalfPlaneStrip :=
    (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  have hu_strip : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn
  have hH0_nonpos : rodEnergy (timeInterval T) K u 0 ≤ 0 := by
    rw [rodEnergy_zero_eq hu]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
      (hK_bnd (0, y) (mem_nonnegHalfPlaneStrip_iff.mpr
        ⟨le_rfl, by rwa [rodInterval_def]⟩)).1)
  have hquad : ∀ τ ∈ timeInterval T,
      spatialSupNorm u τ ^ 2 ≤ κ * Real.exp (2 * spatialSupNorm u τ) := fun τ hτ ↦ by
    have hK_slice : ContinuousOn (fun y ↦ K (τ, y)) rodInterval :=
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hy⟩
    have hu_slice : ContinuousOn (fun y ↦ u (τ, y)) rodInterval :=
      hu_strip.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hτ, hy⟩
    have hpot : IntervalIntegrable (fun y ↦ K (τ, y) * Real.exp (-2 * u (τ, y))) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((hK_slice.mul (Real.continuous_exp.comp_continuousOn
          (hu_slice.const_smul (-2 : ℝ)))).mono (by rw [rodInterval_def]))
    have hint_le : (∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y))) ≤
        κ * Real.exp (2 * spatialSupNorm u τ) := by
      have hm := intervalIntegral.integral_mono_on zero_le_one hpot intervalIntegrable_const
        fun y hy ↦ by
          have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
          have hKp := hK_bnd (τ, y)
            (mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hy_rod⟩)
          have hexp_le : Real.exp (-2 * u (τ, y)) ≤ Real.exp (2 * spatialSupNorm u τ) :=
            Real.exp_le_exp.mpr (by
              linarith [neg_le_abs (u (τ, y)), abs_le_spatialSupNorm hu_slice hy_rod])
          exact mul_le_mul hKp.2 hexp_le (Real.exp_pos _).le hκ0
      simpa using hm
    linarith [spatialSupNorm_sq_le_rodEnergy_zero_add hu hK hτ]
  have hlt1 : ∀ τ ∈ timeInterval T, spatialSupNorm u τ < 1 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
    · have hsq : spatialSupNorm u τ ^ 2 ≤ 0 := by simpa using hquad τ hτ
      have hz : spatialSupNorm u τ = 0 := by nlinarith [spatialSupNorm_nonneg u τ]
      linarith
    · by_contra! hge
      have hsup_cont : ContinuousOn (spatialSupNorm u) (Set.Icc 0 τ) :=
        (continuousOn_spatialSupNorm hu_strip.continuousOn).mono (Icc_subset_timeInterval hτ)
      have h0 : spatialSupNorm u 0 = 0 := spatialSupNorm_eq_zero_of_forall_zero hu.init_pos
      have h1_mem : (1 : ℝ) ∈ Set.Icc (spatialSupNorm u 0) (spatialSupNorm u τ) :=
        ⟨by rw [h0]; exact zero_le_one, hge⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc (mem_timeInterval_iff.mp hτ).1 hsup_cont h1_mem
      have hsT : s ∈ timeInterval T := Icc_subset_timeInterval hτ hs_mem
      have hsq1 : (1 : ℝ) ≤ κ * Real.exp 2 := by
        simpa [hs_eq] using hquad s hsT
      have hexp_lt : κ * Real.exp 2 < 1 := by
        have h1 : κ < (Real.exp 2)⁻¹ := by simpa [Real.exp_neg] using hκ_lt
        calc κ * Real.exp 2 < (Real.exp 2)⁻¹ * Real.exp 2 :=
              mul_lt_mul_of_pos_right h1 (Real.exp_pos 2)
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos 2).ne'
      linarith
  have hT_top : T = ⊤ :=
    isMaximalSolutionIBVP_global_of_bdd hK_cont hmax (M := 1) fun τ hτ ↦ (hlt1 τ hτ).le
  refine ⟨hT_top, fun τ hτ ↦ hlt1 τ ?_⟩
  rw [hT_top, timeInterval_top]
  exact hτ

/-- Global existence and `‖u(τ, ·)‖_{L^∞} < 1` for `\eqref{IBVP}` when `K̇ ≥ 0` and
`0 ≤ K ≤ κ < e^{-2}`. -/
theorem exists_global_freeRod_of_lt_exp_neg_two {K : ℝ × ℝ → ℝ} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ0 : 0 ≤ κ) (hκ_lt : κ < Real.exp (-2))
    (hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ) :
    ∃ u : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP K ⊤ u ∧
      ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < 1 := by
  obtain ⟨T, u, hmax⟩ :=
    exists_isMaximalSolutionIBVP (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  obtain ⟨rfl, hlt⟩ := freeRod_global_of_lt_exp_neg_two hK hκ0 hκ_lt hK_bnd hmax
  exact ⟨u, hmax, hlt⟩

/-- **Footnote sharpness for Theorem 3.2**: `x ↦ x² - κ e^{2x}` becomes positive on `(0, ∞)` if
and only if `κ < e^{-2}`. -/
theorem exp_neg_two_sharpness (κ : ℝ) :
    (∃ x : ℝ, 0 < x ∧ 0 < x ^ 2 - κ * Real.exp (2 * x)) ↔ κ < Real.exp (-2) := by
  constructor
  · rintro ⟨x, hx, hpos⟩
    have hlt : κ * Real.exp (2 * x) < x ^ 2 := sub_pos.mp hpos
    have hκ_lt : κ < (x * Real.exp (-x)) ^ 2 := by
      have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
      have hdiv : κ < x ^ 2 / Real.exp (2 * x) := (lt_div_iff₀ hexp_pos).mpr hlt
      have h2 : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]
      have heq : x ^ 2 / Real.exp (2 * x) = (x * Real.exp (-x)) ^ 2 := by
        rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, h2]
      exact hdiv.trans_eq heq
    have hx_le : x * Real.exp (-x) ≤ Real.exp (-1) := by
      have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
      calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have hsq_le : (x * Real.exp (-x)) ^ 2 ≤ Real.exp (-2) := by
      have hnonneg : 0 ≤ x * Real.exp (-x) := mul_nonneg hx.le (Real.exp_pos (-x)).le
      calc (x * Real.exp (-x)) ^ 2 ≤ Real.exp (-1) ^ 2 := pow_le_pow_left₀ hnonneg hx_le 2
        _ = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
    exact hκ_lt.trans_le hsq_le
  · intro hκ
    refine ⟨1, zero_lt_one, ?_⟩
    have h1 : κ < (Real.exp 2)⁻¹ := by simpa [Real.exp_neg] using hκ
    have hmul : κ * Real.exp 2 < 1 := by
      calc κ * Real.exp 2 < (Real.exp 2)⁻¹ * Real.exp 2 :=
            mul_lt_mul_of_pos_right h1 (Real.exp_pos 2)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos 2).ne'
    simpa using sub_pos.mpr hmul

/-! ### 4. Theorem 3.3: Boundary-Independent ODE Blow-Up for `K ≥ κ > π²` -/

/-- Whenever `κ > π²`, the ODE blow-up time `π / (2 √κ)` is strictly less than `1 / 2`. -/
theorem pi_div_two_sqrt_lt_half {κ : ℝ} (hκ : Real.pi ^ 2 < κ) :
    Real.pi / (2 * Real.sqrt κ) < 1 / 2 := by
  have hκ_pos : 0 < κ := lt_trans (sq_pos_of_pos Real.pi_pos) hκ
  have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hpi_lt : Real.pi < Real.sqrt κ :=
    (sq_lt_sq₀ Real.pi_pos.le hsκ_pos.le).mp (by rwa [Real.sq_sqrt hκ_pos.le])
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  linarith

/-- **Reusable `κ > π²` blow-up lemma**: any `C^1` characteristic wave solution on
`[0, T) × [0, 1]` with `u(0, ·) = u̇(0, ·) = 0` and curvature `K ≥ κ > π²` (regardless of
boundary conditions at `λ = 0, 1`) cannot survive to `τ_* = π / (2 √κ)`. -/
theorem not_mem_timeInterval_of_ge_pi_sq {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ}
    (hT : 0 < T) (hK : ContinuousOn K nonnegHalfPlaneStrip)
    (hκ : Real.pi ^ 2 < κ) (hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, κ ≤ K p)
    (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) K u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0) :
    ¬ (Real.pi / (2 * Real.sqrt κ) ∈ timeInterval T) := by
  intro hτ_star_mem
  have hκ_pos : 0 < κ := lt_trans (sq_pos_of_pos Real.pi_pos) hκ
  have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  let τ_star : ℝ := Real.pi / (2 * Real.sqrt κ)
  have hτ_star_pos : 0 < τ_star := div_pos Real.pi_pos (by positivity)
  have hτ_star_lt : τ_star < 1 / 2 := pi_div_two_sqrt_lt_half hκ
  have hIcc_T : Set.Icc 0 τ_star ⊆ timeInterval T := Icc_subset_timeInterval hτ_star_mem
  have hmaps_half : MapsTo (fun s : ℝ ↦ (s, 1 / 2)) (Set.Icc 0 τ_star) (stripDomain T) :=
    fun s hs ↦ mem_stripDomain_iff.mpr
      ⟨hIcc_T hs, mem_rodInterval_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨s_min, _, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hτ_star_pos.le⟩
    (hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmaps_half)
  let M : ℝ := u (s_min, 1 / 2)
  have hcos_star : Real.cos (Real.sqrt κ * τ_star) = 0 := by
    dsimp [τ_star]
    rw [show Real.sqrt κ * (Real.pi / (2 * Real.sqrt κ)) = Real.pi / 2 by
      field_simp [hsκ_pos.ne'], Real.cos_pi_div_two]
  have hlim : Tendsto (fun τ ↦ Real.cos (Real.sqrt κ * τ)) (𝓝[<] τ_star) (𝓝 0) := by
    rw [← hcos_star]
    exact (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ τ in 𝓝[<] τ_star, τ ∈ Set.Ioo 0 τ_star := Ioo_mem_nhdsLT hτ_star_pos
  have hev : ∀ᶠ τ in 𝓝[<] τ_star,
      τ ∈ Set.Ioo 0 τ_star ∧ Real.cos (Real.sqrt κ * τ) < Real.exp M :=
    hmem.and (hlim.eventually_lt_const (Real.exp_pos M))
  obtain ⟨τ₁, hτ₁_Ioo, hcos_lt⟩ := hev.exists
  have hτ₁_mem : τ₁ ∈ timeInterval T := hIcc_T ⟨hτ₁_Ioo.1.le, hτ₁_Ioo.2.le⟩
  have hcos_pos : ∀ τ ∈ Set.Icc 0 τ₁, 0 < Real.cos (Real.sqrt κ * τ) := fun τ hτ ↦ by
    have hlt_pi2 : Real.sqrt κ * τ < Real.pi / 2 := by
      have hτ_lt : τ < τ_star := hτ.2.trans_lt hτ₁_Ioo.2
      have h1 : Real.sqrt κ * τ < Real.sqrt κ * τ_star :=
        mul_lt_mul_of_pos_left hτ_lt hsκ_pos
      have heq : Real.sqrt κ * τ_star = Real.pi / 2 := by
        dsimp [τ_star]; field_simp [hsκ_pos.ne']
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hsκ_pos.le hτ.1], hlt_pi2⟩
  let v : ℝ → ℝ := fun τ ↦ Real.log (Real.cos (Real.sqrt κ * τ))
  let v' : ℝ → ℝ := fun τ ↦ -Real.sqrt κ * Real.tan (Real.sqrt κ * τ)
  have hv_deriv : ∀ τ ∈ Set.Icc 0 τ₁, HasDerivWithinAt v (v' τ) (Set.Icc 0 τ₁) τ :=
    fun τ hτ ↦ by
      have hc := hcos_pos τ hτ
      have hlin : HasDerivAt (fun r : ℝ ↦ Real.sqrt κ * r) (Real.sqrt κ) τ := by
        simpa using (hasDerivAt_id τ).const_mul (Real.sqrt κ)
      have hdv : HasDerivAt v (v' τ) τ := ((hlin.cos).log hc.ne').congr_deriv (by
        dsimp [v']; rw [Real.tan_eq_sin_div_cos]; ring)
      exact hdv.hasDerivWithinAt
  have hv'_deriv : ∀ τ ∈ Set.Icc 0 τ₁,
      HasDerivWithinAt v' (-κ * Real.exp (-2 * v τ)) (Set.Icc 0 τ₁) τ := fun τ hτ ↦ by
    have hc := hcos_pos τ hτ
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.sqrt κ * r) (Real.sqrt κ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Real.sqrt κ)
    have hdv' : HasDerivAt v' (-κ * Real.exp (-2 * v τ)) τ := by
      refine (((Real.hasDerivAt_tan hc.ne').comp τ hlin).const_mul (-Real.sqrt κ)).congr_deriv ?_
      have hexp : Real.exp (-2 * v τ) = (Real.cos (Real.sqrt κ * τ) ^ 2)⁻¹ := by
        dsimp [v]
        rw [show -2 * Real.log (Real.cos (Real.sqrt κ * τ)) =
            -((2 : ℕ) : ℝ) * Real.log (Real.cos (Real.sqrt κ * τ)) by norm_num,
          neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hc]
      rw [hexp, show -Real.sqrt κ * (1 / Real.cos (Real.sqrt κ * τ) ^ 2 * Real.sqrt κ) =
          -(Real.sqrt κ * Real.sqrt κ) * (Real.cos (Real.sqrt κ * τ) ^ 2)⁻¹ by ring,
        Real.mul_self_sqrt hκ_pos.le]
    exact hdv'.hasDerivWithinAt
  have hK_strip : ContinuousOn K (stripDomain T) := hK.mono fun p hp ↦
    mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).1, (mem_stripDomain_iff.mp hp).2⟩
  have hK_ge' : ∀ p ∈ cauchyDevOn 0 0 1, p.1 ≤ τ₁ → κ ≤ K p := fun p hp _ ↦ by
    rw [mem_cauchyDevOn_iff] at hp
    exact hK_ge p (mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨hp.1, mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩⟩)
  have hinit_u : ∀ y ∈ Set.Icc 0 1, u (0, y) ≤ v 0 := fun y hy ↦ by
    have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
    rw [hinit0 y hy_rod]; simp [v]
  have hinit_plus :
      ∀ y ∈ Set.Icc 0 1, nullPlusOn (timeInterval T) u (0, y) ≤ v' 0 := fun y hy ↦ by
    have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
    have hul0 : partialLambda u (0, y) = 0 := by
      rw [partialLambda_def]
      exact ((hasDerivWithinAt_const y rodInterval (0 : ℝ)).congr hinit0
        (hinit0 y hy_rod)).derivWithin (uniqueDiffOn_rodInterval y hy_rod)
    rw [nullPlusOn_def, hinit_t y hy_rod, hul0, add_zero]
    simp [v']
  have hcomp := characteristic_le_ode_on_cauchyDevOn hT hK_strip hu hw
    (zero_mem_timeInterval_iff.mpr hT) hτ₁_mem hτ₁_Ioo.1.le
    zero_mem_rodInterval one_mem_rodInterval hκ_pos.le hK_ge' hinit_u hinit_plus
    (by simp [v']) hv_deriv hv'_deriv
  have hmid : (τ₁, 1 / 2) ∈ cauchyDevOn 0 0 1 := by
    rw [mem_cauchyDevOn_iff]
    exact ⟨hτ₁_Ioo.1.le, by linarith [hτ₁_Ioo.2, hτ_star_lt],
      by linarith [hτ₁_Ioo.2, hτ_star_lt]⟩
  have hle_v := (hcomp (τ₁, 1 / 2) hmid le_rfl).1
  have hM_le : M ≤ u (τ₁, 1 / 2) := hs_min ⟨hτ₁_Ioo.1.le, hτ₁_Ioo.2.le⟩
  have hv_lt : v τ₁ < M :=
    (Real.log_lt_log (hcos_pos τ₁ ⟨hτ₁_Ioo.1.le, le_rfl⟩) hcos_lt).trans_eq (Real.log_exp M)
  linarith

/-- Finite-lifespan bounds `T ≤ ENNReal.ofReal (π / (2 √κ)) ∧ T < ENNReal.ofReal (1 / 2) ∧ T < ⊤`
derived from `¬ (π / (2 √κ) ∈ timeInterval T)` when `κ > π²`. -/
theorem lifespan_lt_half_of_ge_pi_sq {T : ℝ≥0∞} {κ : ℝ} (hκ : Real.pi ^ 2 < κ)
    (hnot : ¬ (Real.pi / (2 * Real.sqrt κ) ∈ timeInterval T)) :
    T ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt κ)) ∧ T < ENNReal.ofReal (1 / 2) ∧ T < ⊤ := by
  have hnn : 0 ≤ Real.pi / (2 * Real.sqrt κ) :=
    div_nonneg Real.pi_pos.le (mul_nonneg zero_le_two (Real.sqrt_nonneg κ))
  obtain ⟨hle, htop⟩ := lifespan_le_ofReal_of_not_mem_timeInterval hnn hnot
  have hlt_half : T < ENNReal.ofReal (1 / 2) :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (pi_div_two_sqrt_lt_half hκ))
  exact ⟨hle, hlt_half, htop⟩

/-- **Theorem 3.3 (`\label{blowupThm}`)**: If `K̇ ≥ 0` and `K ≥ κ > π²` on `[0, ∞) × [0, 1]`,
then any maximal solution `(T, u)` of the free-endpoint rod IBVP (`\label{IBVP}`) blows up in
finite time before `τ = 1 / 2`, with `T ≤ π / (2 √κ) < 1 / 2`. -/
theorem freeRod_blowup_of_gt_pi_sq {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ : Real.pi ^ 2 < κ)
    (hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, κ ≤ K p)
    (hmax : IsMaximalSolutionIBVP K T u) :
    T ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt κ)) ∧
      T < ENNReal.ofReal (1 / 2) ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  have hu := hmax.toIsSolution
  have hK_cont : ContinuousOn K nonnegHalfPlaneStrip :=
    (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  have hnot := not_mem_timeInterval_of_ge_pi_sq hu.pos_T hK_cont hκ hK_ge hu.contDiffOn hu.wave
    hu.init_pos hu.init_vel
  obtain ⟨hle, hlt_half, htop⟩ := lifespan_lt_half_of_ge_pi_sq hκ hnot
  have hblow : BlowsUpAt u T.toReal := by
    rcases isMaximalSolutionIBVP_blowup_alternative hK_cont hmax with rfl | hb
    · exact False.elim (lt_irrefl (⊤ : ℝ≥0∞) htop)
    · exact hb
  exact ⟨hle, hlt_half, htop, hblow⟩

/-- Existence of a finite-time blowing-up maximal solution to `\eqref{IBVP}` whenever `K̇ ≥ 0`
and `K ≥ κ > π²`. -/
theorem exists_blowup_freeRod_of_gt_pi_sq {K : ℝ × ℝ → ℝ} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ : Real.pi ^ 2 < κ)
    (hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, κ ≤ K p) :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ),
      IsMaximalSolutionIBVP K T u ∧
        T ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt κ)) ∧
        T < ENNReal.ofReal (1 / 2) ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨T, u, hmax⟩ :=
    exists_isMaximalSolutionIBVP (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn
  exact ⟨T, u, hmax, freeRod_blowup_of_gt_pi_sq hK hκ hK_ge hmax⟩

end Papers.arxiv_2507_21227
