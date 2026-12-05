module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import Papers.arxiv_2510_05801.Existence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Solvability and Threshold Analysis of the Capillary-Rise Volterra Equation

Continuous kernel and nonlinearity models for the Bosanquet–Washburn capillary-rise integral
equation on `unitInterval`, explicit `J_{α, β}[0, 1]` operator-norm constant evaluation,
existence of physically bounded solutions `0 ≤ x(t) ≤ 1 / 2` in
`IntegralHolder.IntegralHolderSpace α β`, and quadratic threshold analysis for the invariant-ball
radius condition. On `[0, 1]²`, `capillaryKernel` models the Volterra kernel via the continuous
clamped extension `(t, s) ↦ 1 - Real.exp (-max 0 (t - s))`, which agrees identically with
`1 - Real.exp (-(t - s))` on the Volterra integration domain `s ≤ t`.

## Main declarations

* `Papers.arxiv_2510_05801.capillaryKernel`,
  `Papers.arxiv_2510_05801.capillaryKernel_of_le`,
  `Papers.arxiv_2510_05801.capillaryKernel_zero_left`,
  `Papers.arxiv_2510_05801.norm_capillaryKernel`,
  `Papers.arxiv_2510_05801.norm_capillaryKernel_le_one`,
  `Papers.arxiv_2510_05801.isAdmissibleKernel_capillaryKernel`: continuous Volterra-clamped
  capillary-rise kernel on `unitInterval × unitInterval`, uniform norm `1 - e⁻¹ ≤ 1`, and
  Lipschitz slice regularity (`ρ = id`, `K_G = 1`).
* `Papers.arxiv_2510_05801.capillaryNonlinearity`,
  `Papers.arxiv_2510_05801.zeroSliceSup_capillaryNonlinearity`,
  `Papers.arxiv_2510_05801.isAdmissibleNonlinearity_capillaryNonlinearity`: `1/2`-Hölder
  capillary-rise nonlinearity `(s, u) ↦ 1 - Real.sqrt (2 * u)` with modulus `d ↦ √(2 d)`.
* `Papers.arxiv_2510_05801.volterraNormConst_capillary`,
  `Papers.arxiv_2510_05801.exists_capillaryRise_solution`: closed-form operator-norm constant
  `2 / (β * (1 / α - 1)) ^ (α / β)` and existence of an integral-Hölder solution satisfying
  `0 ≤ x(t) ≤ 1 / 2` for all `t ∈ [0, 1]`.
* `Papers.arxiv_2510_05801.existsUnique_capillaryRise_threshold_eq`,
  `Papers.arxiv_2510_05801.eventually_capillaryRise_threshold_lt`,
  `Papers.arxiv_2510_05801.not_existsUnique_capillaryRise_threshold_lt`: unique positive root of
  the threshold equality, open-ray characterization `(r_*, ∞)` of the strict inequality, and
  refutation of uniqueness for the strict inequality.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * `\eqref{eqn:CapillaryRiseEq}` and Section 2.2 Example (lines 362–375):
    `Papers.arxiv_2510_05801.capillaryKernel`,
    `Papers.arxiv_2510_05801.capillaryNonlinearity`,
    `Papers.arxiv_2510_05801.volterraNormConst_capillary`,
    `Papers.arxiv_2510_05801.exists_capillaryRise_solution`,
    `Papers.arxiv_2510_05801.existsUnique_capillaryRise_threshold_eq`,
    `Papers.arxiv_2510_05801.eventually_capillaryRise_threshold_lt`,
    `Papers.arxiv_2510_05801.not_existsUnique_capillaryRise_threshold_lt`.
-/

public section

namespace Papers.arxiv_2510_05801

open MeasureTheory Metric Set

/-! ### The capillary-rise equation -/

section CapillaryRise

/-- Continuous Volterra-clamped capillary-rise kernel `(t, s) ↦ 1 - Real.exp (-max 0 (t - s))` on
`unitInterval × unitInterval`, modeling the continuous extension of
`(t, s) ↦ 1 - Real.exp (-(t - s))` from the Volterra integration triangle `s ≤ t` to `[0, 1]²`. -/
noncomputable def capillaryKernel : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ 1 - Real.exp (-max 0 ((p.1 : ℝ) - (p.2 : ℝ))),
    continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.max
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd))).neg)⟩

/-- Definitional expansion of `capillaryKernel`. -/
theorem capillaryKernel_def :
    capillaryKernel =
      ⟨fun p ↦ 1 - Real.exp (-max 0 ((p.1 : ℝ) - (p.2 : ℝ))),
        continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.max
            ((continuous_subtype_val.comp continuous_fst).sub
              (continuous_subtype_val.comp continuous_snd))).neg)⟩ := by rfl

@[simp, grind =] theorem capillaryKernel_apply (t s : unitInterval) :
    capillaryKernel (t, s) = 1 - Real.exp (-max 0 ((t : ℝ) - (s : ℝ))) := by rfl

/-- On the Volterra domain `(s : ℝ) ≤ (t : ℝ)`, `capillaryKernel (t, s)` equals
`1 - Real.exp (-((t : ℝ) - (s : ℝ)))`. -/
theorem capillaryKernel_of_le {t s : unitInterval} (hst : (s : ℝ) ≤ (t : ℝ)) :
    capillaryKernel (t, s) = 1 - Real.exp (-((t : ℝ) - (s : ℝ))) := by
  rw [capillaryKernel_apply, max_eq_right (sub_nonneg.mpr hst)]

/-- At the initial time `0`, `capillaryKernel (0, s)` vanishes for every `s : unitInterval`. -/
@[simp high, grind =] theorem capillaryKernel_zero_left (s : unitInterval) :
    capillaryKernel (0, s) = 0 := by
  rw [capillaryKernel_apply, Icc.coe_zero, zero_sub, max_eq_left (neg_nonpos.mpr s.2.1),
    neg_zero, Real.exp_zero, sub_self]

private lemma abs_one_sub_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 - Real.exp (-a)) - (1 - Real.exp (-b))| ≤ |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |(1 - Real.exp (-x)) - (1 - Real.exp (-y))| ≤ y - x := fun {x y} hx hxy ↦ by
    have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
    have hdiff : (1 - Real.exp (-x)) - (1 - Real.exp (-y)) = Real.exp (-y) - Real.exp (-x) := by
      ring
    rw [hdiff, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : 0 ≤ 1 - Real.exp (-(y - x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have he3 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
    rw [hfac]
    exact (mul_le_mul he1 he3 he2 zero_le_one).trans_eq (one_mul _)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]; exact haux ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_sub_comm]; exact haux hb hba

/-- Exact uniform norm `‖capillaryKernel‖ = 1 - Real.exp (-1)`. -/
theorem norm_capillaryKernel : ‖capillaryKernel‖ = 1 - Real.exp (-1) := by
  have h1_nn : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine le_antisymm ((capillaryKernel.norm_le h1_nn).mpr fun p ↦ ?_) ?_
  · have hm_nn : 0 ≤ max 0 ((p.1 : ℝ) - (p.2 : ℝ)) := le_max_left _ _
    have hm_le : max 0 ((p.1 : ℝ) - (p.2 : ℝ)) ≤ 1 :=
      max_le zero_le_one (by linarith [p.1.2.2, p.2.2.1])
    have hv_nn : 0 ≤ 1 - Real.exp (-max 0 ((p.1 : ℝ) - (p.2 : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [Real.norm_eq_abs, capillaryKernel_apply, abs_of_nonneg hv_nn]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hm_le)) 1
  · have heval : capillaryKernel (1, 0) = 1 - Real.exp (-1) := by
      rw [capillaryKernel_of_le zero_le_one, Icc.coe_one, Icc.coe_zero, sub_zero]
    simpa only [heval, Real.norm_eq_abs, abs_of_nonneg h1_nn] using
      capillaryKernel.norm_coe_le_norm (1, 0)

/-- Upper bound `‖capillaryKernel‖ ≤ 1` (`M_G = 1`). -/
theorem norm_capillaryKernel_le_one : ‖capillaryKernel‖ ≤ 1 := by
  rw [norm_capillaryKernel]; linarith [Real.exp_pos (-1)]

/-- `capillaryKernel` satisfies `IsAdmissibleKernel id 1` (`ρ = id`, `K_G = 1`). -/
theorem isAdmissibleKernel_capillaryKernel : IsAdmissibleKernel id 1 capillaryKernel := by
  have hsemi : ∀ s : unitInterval,
      IntegralHolder.modulusSemiNorm id (kernelSlice capillaryKernel s) ≤ 1 := fun s ↦ by
    rw [IntegralHolder.modulusSemiNorm_def]
    refine iSup_le fun t ↦ iSup_le fun τ ↦ iSup_le fun htτ ↦ ?_
    have hd_pos : 0 < dist t τ := dist_pos.mpr htτ
    have hmax_lip : |max 0 ((t : ℝ) - (s : ℝ)) - max 0 ((τ : ℝ) - (s : ℝ))| ≤ dist t τ := by
      have hl := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
        ((t : ℝ) - (s : ℝ)) ((τ : ℝ) - (s : ℝ))
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, id_eq, sub_sub_sub_cancel_right,
        Subtype.dist_eq] using hl
    have hinc : |kernelSlice capillaryKernel s t - kernelSlice capillaryKernel s τ| ≤ dist t τ := by
      rw [kernelSlice_apply, kernelSlice_apply, capillaryKernel_apply, capillaryKernel_apply]
      exact (abs_one_sub_exp_neg_sub_le (le_max_left _ _) (le_max_left _ _)).trans hmax_lip
    exact ENNReal.ofReal_le_one.mpr ((div_le_one hd_pos).mpr hinc)
  refine ⟨fun s ↦ ((hsemi s).trans_lt ENNReal.one_lt_top).ne, fun s ↦ ?_⟩
  rw [IntegralHolder.modulusNorm_def, kernelSlice_apply, capillaryKernel_zero_left, abs_zero,
    zero_add]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (hsemi s)).trans_eq ENNReal.toReal_one

/-- Capillary-rise nonlinearity `(s, u) ↦ 1 - Real.sqrt (2 * u)` on `unitInterval × ℝ`. -/
noncomputable def capillaryNonlinearity : C(unitInterval × ℝ, ℝ) :=
  ⟨fun p ↦ 1 - Real.sqrt (2 * p.2),
    continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd))⟩

/-- Definitional expansion of `capillaryNonlinearity`. -/
theorem capillaryNonlinearity_def :
    capillaryNonlinearity =
      ⟨fun p ↦ 1 - Real.sqrt (2 * p.2),
        continuous_const.sub
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd))⟩ := by rfl

@[simp, grind =] theorem capillaryNonlinearity_apply (s : unitInterval) (u : ℝ) :
    capillaryNonlinearity (s, u) = 1 - Real.sqrt (2 * u) := by rfl

/-- Zero-slice supremum `zeroSliceSup capillaryNonlinearity = 1` (`M_f = 1`). -/
@[simp, grind =] theorem zeroSliceSup_capillaryNonlinearity :
    zeroSliceSup capillaryNonlinearity = 1 := by
  rw [zeroSliceSup_def]
  let g : C(unitInterval, ℝ) := ⟨fun t : unitInterval ↦ capillaryNonlinearity (t, 0),
    capillaryNonlinearity.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine le_antisymm ((g.norm_le zero_le_one).mpr fun t ↦ by simp [g, capillaryNonlinearity_apply])
    ?_
  simpa [g, capillaryNonlinearity_apply] using g.norm_coe_le_norm (0 : unitInterval)

/-- `capillaryNonlinearity` satisfies `IsAdmissibleNonlinearity (fun d ↦ Real.sqrt (2 * d))`. -/
theorem isAdmissibleNonlinearity_capillaryNonlinearity :
    IsAdmissibleNonlinearity (fun d ↦ Real.sqrt (2 * d)) capillaryNonlinearity := by
  refine ⟨fun _ _ _ _ h ↦ Real.sqrt_le_sqrt (by linarith), fun _ u v ↦ ?_⟩
  have hsqrt_max : ∀ z : ℝ, Real.sqrt (2 * z) = Real.sqrt (max 0 (2 * z)) := fun z ↦ by
    rcases le_total (2 * z) 0 with hz | hz
    · rw [max_eq_left hz, Real.sqrt_eq_zero_of_nonpos hz, Real.sqrt_zero]
    · rw [max_eq_right hz]
  rw [capillaryNonlinearity_apply, capillaryNonlinearity_apply, hsqrt_max u, hsqrt_max v,
    show (1 - Real.sqrt (max 0 (2 * u))) - (1 - Real.sqrt (max 0 (2 * v))) =
      Real.sqrt (max 0 (2 * v)) - Real.sqrt (max 0 (2 * u)) by ring, abs_sub_comm]
  have h1 : |Real.sqrt (max 0 (2 * u)) - Real.sqrt (max 0 (2 * v))| ≤
      Real.sqrt |max 0 (2 * u) - max 0 (2 * v)| := by
    have hraw := isAdmissibleNonlinearity_sqrt_abs.2 0 (max 0 (2 * u)) (max 0 (2 * v))
    dsimp only [ContinuousMap.coe_mk] at hraw
    rwa [abs_of_nonneg (le_max_left 0 (2 * u)), abs_of_nonneg (le_max_left 0 (2 * v))] at hraw
  have h2 : |max 0 (2 * u) - max 0 (2 * v)| ≤ 2 * |u - v| := by
    have hl := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (2 * u) (2 * v)
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, id_eq, ← mul_sub, abs_mul,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hl
  exact h1.trans (Real.sqrt_le_sqrt h2)

/-- Explicit closed form `volterraNormConst α β 1 1 id = 2 / (β * (1 / α - 1)) ^ (α / β)` for the
capillary-rise kernel parameters `K_G = 1`, `M_G = 1`, and `ρ = id` (`0 < α < 1`, `α ≤ β`). -/
theorem volterraNormConst_capillary {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β) :
    volterraNormConst α β 1 1 id = 2 / (β * (1 / α - 1)) ^ (α / β) := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hexp_pos : 0 < β * (1 / α - 1) := mul_pos hβ0 (sub_pos.mpr ((one_lt_div hα0).mpr hα1))
  have hcongr : volterraKernelFactor α β 1 1 id 1 =
      ENNReal.ofReal ((2 : ℝ) ^ (β / α)) *
        IntegralHolder.integralHolderFunctional α β ⟨Subtype.val, continuous_subtype_val⟩ 1 := by
    rw [volterraKernelFactor_def, IntegralHolder.integralHolderFunctional_def,
      IntegralHolder.integralHolderFunctionalOn_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hmod_id : (⟨Subtype.val, continuous_subtype_val⟩ :
        C(unitInterval, ℝ)).modulusOfContinuity σ = σ := by
      have heq : (⟨Subtype.val, continuous_subtype_val⟩ :
          C(unitInterval, ℝ)).modulusOfContinuity σ =
          (ContinuousMap.id unitInterval).modulusOfContinuity σ := by
        simp only [ContinuousMap.modulusOfContinuity_def, ContinuousMap.coe_mk,
          ContinuousMap.id_apply, Subtype.dist_eq]
      rw [heq, ContinuousMap.modulusOfContinuity_id_unitInterval hσ.1.le hσ.2]
    rw [hmod_id, id_eq, show 1 * σ + σ * 1 = 2 * σ by ring, Real.mul_rpow zero_le_two hσ.1.le,
      ← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
  rw [volterraNormConst_def, hcongr,
    IntegralHolder.integralHolderFunctional_id hα0 hα1 hαβ zero_le_one le_rfl,
    Real.one_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _),
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hexp_pos.le),
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (div_nonneg zero_le_one hexp_pos.le),
    ← Real.rpow_mul zero_le_two,
    show (β / α) * (α / β) = 1 by field_simp [hα0.ne', hβ0.ne'], Real.rpow_one,
    Real.div_rpow zero_le_one hexp_pos.le, Real.one_rpow, mul_one_div]

/-- **Existence and physical bounds for the capillary-rise equation**: for `0 < α < 1` and
`α ≤ β`, there exists `x : IntegralHolderSpace α β` solving the Volterra capillary-rise integral
equation with `0 ≤ x t ≤ 1 / 2` for every `t : unitInterval` (so `2 * x s ≥ 0` everywhere inside
`Real.sqrt`). -/
theorem exists_capillaryRise_solution {α β : ℝ} [IntegralHolder.IsIntegralHolderExponent α β]
    (hα1 : α < 1) :
    ∃ x : IntegralHolder.IntegralHolderSpace α β,
      IsVolterraSolution capillaryKernel capillaryNonlinearity x.toContinuousMap ∧
        (∀ t : unitInterval, 0 ≤ x t ∧ x t ≤ 1 / 2) ∧
        ∀ t : unitInterval, x t =
          ∫ s in (0 : ℝ)..(t : ℝ),
            (1 - Real.exp (-((t : ℝ) - s))) * (1 - Real.sqrt (2 * x (unitClampIcc s))) := by
  have hα0 : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ0 : 0 < β := IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have : IntegralHolder.IsModulusOfContinuity id := IntegralHolder.isModulusOfContinuity_id
  have hρ : HasIntegrableModulus α β id := by
    have heq : (id : ℝ → ℝ) = fun σ ↦ 1 * σ ^ (1 : ℝ) := by
      ext σ; rw [id_eq, Real.rpow_one, one_mul]
    rw [heq]; exact (hasIntegrableModulus_rpow_iff hα0 hβ0 zero_lt_one zero_lt_one).mpr hα1
  obtain ⟨x, hx_sol⟩ := exists_integralHolder_solution hα1 hρ isAdmissibleKernel_capillaryKernel
    isAdmissibleNonlinearity_capillaryNonlinearity
  have hx_eq : ∀ t : unitInterval, x t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (1 - Real.exp (-((t : ℝ) - s))) * (1 - Real.sqrt (2 * x (unitClampIcc s))) := fun t ↦ by
    have ht := DFunLike.congr_fun (isVolterraSolution_iff.mp hx_sol) t
    rw [IntegralHolder.IntegralHolderSpace.toContinuousMap_apply, volterraOp_apply] at ht
    refine ht.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
    have hcs : (unitClampIcc s : ℝ) = s := unitClampIcc_of_mem hs_mem
    have hker : capillaryKernel (t, unitClampIcc s) = 1 - Real.exp (-((t : ℝ) - s)) := by
      rw [capillaryKernel_of_le (by rw [hcs]; exact hs.2), hcs]
    rw [hker, capillaryNonlinearity_apply, IntegralHolder.IntegralHolderSpace.toContinuousMap_apply]
  have hx_upper : ∀ t : unitInterval, x t ≤ 1 / 2 := fun t ↦ by
    rw [hx_eq t]
    have hcont : Continuous (fun s : ℝ ↦
        (1 - Real.exp (-((t : ℝ) - s))) * (1 - Real.sqrt (2 * x (unitClampIcc s)))) :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).mul
        (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.mul
          (x.toContinuousMap.continuous.comp continuous_unitClampIcc))))
    have hlin_cont : Continuous (fun s : ℝ ↦ (t : ℝ) - s) := continuous_const.sub continuous_id
    have hmono := intervalIntegral.integral_mono_on t.2.1
      (hcont.intervalIntegrable (μ := volume) 0 (t : ℝ))
      (hlin_cont.intervalIntegrable (μ := volume) 0 (t : ℝ)) fun s hs ↦ by
        have hu0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
        have hk_nn : 0 ≤ 1 - Real.exp (-((t : ℝ) - s)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hk_le : 1 - Real.exp (-((t : ℝ) - s)) ≤ (t : ℝ) - s := by
          linarith [Real.add_one_le_exp (-((t : ℝ) - s))]
        have hf_le : 1 - Real.sqrt (2 * x (unitClampIcc s)) ≤ 1 := by
          linarith [Real.sqrt_nonneg (2 * x (unitClampIcc s))]
        exact ((mul_le_mul_of_nonneg_left hf_le hk_nn).trans_eq (mul_one _)).trans hk_le
    have hint_lin : ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) = (t : ℝ) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable (μ := volume) 0 (t : ℝ)),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    exact (hmono.trans_eq hint_lin).trans (by nlinarith [t.2.1, t.2.2])
  have hx_lower : ∀ t : unitInterval, 0 ≤ x t := fun t ↦ by
    rw [hx_eq t]
    refine intervalIntegral.integral_nonneg t.2.1 fun s hs ↦ mul_nonneg ?_ ?_
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.2]))
    · exact sub_nonneg.mpr (Real.sqrt_le_one.mpr (by linarith [hx_upper (unitClampIcc s)]))
  exact ⟨x, hx_sol, fun t ↦ ⟨hx_lower t, hx_upper t⟩, hx_eq⟩

private lemma strictAntiOn_capillaryLHS :
    StrictAntiOn (fun r : ℝ ↦ 1 / Real.sqrt (2 * r) + 1 / r) (Set.Ioi 0) := by
  intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) hlt
  have hs_lt : Real.sqrt (2 * r₁) < Real.sqrt (2 * r₂) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact add_lt_add (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hs_lt)
    (one_div_lt_one_div_of_lt hr₁ hlt)

private noncomputable def capillaryThresholdRoot (c : ℝ) : ℝ :=
  1 / (2 * ((-1 + Real.sqrt (1 + 8 * c)) / 4) ^ 2)

private lemma capillaryThresholdRoot_spec {c : ℝ} (hc : 0 < c) :
    0 < capillaryThresholdRoot c ∧
      1 / Real.sqrt (2 * capillaryThresholdRoot c) + 1 / capillaryThresholdRoot c = c := by
  let u : ℝ := (-1 + Real.sqrt (1 + 8 * c)) / 4
  have hdisc : 1 < Real.sqrt (1 + 8 * c) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + 8 * c)
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hquad : 2 * u ^ 2 + u = c := by
    have hsq : Real.sqrt (1 + 8 * c) ^ 2 = 1 + 8 * c := Real.sq_sqrt (by linarith)
    calc 2 * u ^ 2 + u
        = (Real.sqrt (1 + 8 * c) ^ 2 - 1) / 8 := by dsimp [u]; ring
      _ = c := by rw [hsq]; ring
  have hr_pos : 0 < capillaryThresholdRoot c := by dsimp [capillaryThresholdRoot, u]; positivity
  refine ⟨hr_pos, ?_⟩
  have h2r : 2 * capillaryThresholdRoot c = (1 / u) ^ 2 := by
    dsimp [capillaryThresholdRoot, u]; field_simp [hu_pos.ne']
  have hsqrt : Real.sqrt (2 * capillaryThresholdRoot c) = 1 / u := by
    rw [h2r, Real.sqrt_sq (by positivity)]
  have hinv_r : 1 / capillaryThresholdRoot c = 2 * u ^ 2 := by
    dsimp [capillaryThresholdRoot, u]; field_simp [hu_pos.ne']
  rw [hsqrt, one_div_one_div, hinv_r]; linarith

/-- For `0 < α < 1` and `α ≤ β`, there exists a unique `r₀ > 0` solving the capillary-rise
threshold equation `1 / Real.sqrt (2 * r₀) + 1 / r₀ = (1 / 2) * (β * (1 / α - 1)) ^ (α / β)`. -/
theorem existsUnique_capillaryRise_threshold_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hαβ : α ≤ β) :
    ∃! r₀ : ℝ, 0 < r₀ ∧
      1 / Real.sqrt (2 * r₀) + 1 / r₀ = (1 / 2) * (β * (1 / α - 1)) ^ (α / β) := by
  let c : ℝ := (1 / 2) * (β * (1 / α - 1)) ^ (α / β)
  have hc : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (mul_pos (hα0.trans_le hαβ) (sub_pos.mpr ((one_lt_div hα0).mpr hα1))) _)
  obtain ⟨hr_pos, hr_eq⟩ := capillaryThresholdRoot_spec hc
  refine ⟨capillaryThresholdRoot c, ⟨hr_pos, hr_eq⟩, fun r ⟨hr0, hreq⟩ ↦ ?_⟩
  rcases lt_trichotomy r (capillaryThresholdRoot c) with hlt | rfl | hgt
  · exact absurd (hreq.trans hr_eq.symm) (strictAntiOn_capillaryLHS hr0 hr_pos hlt).ne'
  · rfl
  · exact absurd (hr_eq.trans hreq.symm) (strictAntiOn_capillaryLHS hr_pos hr0 hgt).ne'

/-- For `0 < α < 1` and `α ≤ β`, the strict capillary-rise threshold inequality
`1 / Real.sqrt (2 * r₀) + 1 / r₀ < (1 / 2) * (β * (1 / α - 1)) ^ (α / β)` holds on an open ray
`(rStar, ∞)`. -/
theorem eventually_capillaryRise_threshold_lt {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hαβ : α ≤ β) :
    ∃ rStar > 0, ∀ r₀ : ℝ, rStar < r₀ ↔
      (0 < r₀ ∧ 1 / Real.sqrt (2 * r₀) + 1 / r₀ < (1 / 2) * (β * (1 / α - 1)) ^ (α / β)) := by
  let c : ℝ := (1 / 2) * (β * (1 / α - 1)) ^ (α / β)
  have hc : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (mul_pos (hα0.trans_le hαβ) (sub_pos.mpr ((one_lt_div hα0).mpr hα1))) _)
  obtain ⟨hr_pos, hr_eq⟩ := capillaryThresholdRoot_spec hc
  refine ⟨capillaryThresholdRoot c, hr_pos, fun r₀ ↦ ⟨fun hgt ↦ ?_, fun ⟨hr0, hlt⟩ ↦ ?_⟩⟩
  · exact ⟨hr_pos.trans hgt, (strictAntiOn_capillaryLHS hr_pos (hr_pos.trans hgt) hgt).trans_eq
      hr_eq⟩
  · by_contra hle
    exact not_le.mpr (hlt.trans_eq hr_eq.symm)
      (strictAntiOn_capillaryLHS.antitoneOn hr0 hr_pos (not_lt.mp hle))

/-- For `0 < α < 1` and `α ≤ β`, the strict capillary-rise threshold inequality `<` does not admit
a unique `r₀ > 0` (since every `r₀ > rStar` satisfies `<`). -/
theorem not_existsUnique_capillaryRise_threshold_lt {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hαβ : α ≤ β) :
    ¬ ∃! r₀ : ℝ, 0 < r₀ ∧
      1 / Real.sqrt (2 * r₀) + 1 / r₀ < (1 / 2) * (β * (1 / α - 1)) ^ (α / β) := by
  obtain ⟨rStar, _, hiff⟩ := eventually_capillaryRise_threshold_lt hα0 hα1 hαβ
  rintro ⟨r₀, _, huniq⟩
  have h1 : rStar + 1 = r₀ := huniq (rStar + 1) ((hiff (rStar + 1)).mp (by linarith))
  have h2 : rStar + 2 = r₀ := huniq (rStar + 2) ((hiff (rStar + 2)).mp (by linarith))
  linarith

end CapillaryRise

end Papers.arxiv_2510_05801
