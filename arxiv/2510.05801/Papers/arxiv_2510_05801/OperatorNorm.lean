module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Analysis.Holder.Integral.Spaces
public import Papers.arxiv_2510_05801.Defs

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integral-Hölder Mapping Bounds and Invariant Balls for the Volterra Operator

Kernel modulus integrability, power-modulus exponent characterization, self-mapping and norm
estimates for `volterraOp` on `IntegralHolder.IntegralHolderSpace α β`, invariant closed- and
open-ball criteria, and sharpness / statement-discrepancy witnesses for Section 2 of
`arXiv:2510.05801v1`.

## Main declarations

* `Papers.arxiv_2510_05801.HasIntegrableModulus`,
  `Papers.arxiv_2510_05801.hasIntegrableModulus_rpow_iff`,
  `Papers.arxiv_2510_05801.volterraKernelFactor`, `Papers.arxiv_2510_05801.volterraNormConst`,
  `Papers.arxiv_2510_05801.volterraKernelFactor_ne_top`,
  `Papers.arxiv_2510_05801.tendsto_volterraKernelFactor_nhdsWithin_zero`,
  `Papers.arxiv_2510_05801.iInf_volterraKernelFactor_eq_zero`: kernel modulus integrability,
  power-law exponent characterization `α < γ`, and vanishing tail functional as `s → 0⁺`.
* `Papers.arxiv_2510_05801.integralHolderFunctional_volterraOp_le`,
  `Papers.arxiv_2510_05801.memIntegralHolder_volterraOp`, `Papers.arxiv_2510_05801.volterraOpJ`,
  `Papers.arxiv_2510_05801.integralHolderNorm_volterraOp_le_supNorm`,
  `Papers.arxiv_2510_05801.norm_volterraOpJ_le`,
  `Papers.arxiv_2510_05801.norm_volterraOpJ_le_exact`,
  `Papers.arxiv_2510_05801.mapsTo_closedBall_volterraOpJ`,
  `Papers.arxiv_2510_05801.mapsTo_closedBall_volterraOpJ_exact`,
  `Papers.arxiv_2510_05801.mapsTo_ball_volterraOpJ`,
  `Papers.arxiv_2510_05801.mapsTo_ball_volterraOpJ_exact`: self-mapping of `T` on
  `J_{α, β}[0, 1]`, repaired norm bounds, and invariant-ball criteria.
* `Papers.arxiv_2510_05801.counterexample_remark4_literal`,
  `Papers.arxiv_2510_05801.counterexample_prop1_alpha_eq_one`,
  `Papers.arxiv_2510_05801.exists_norm_gt_integralHolderNorm`,
  `Papers.arxiv_2510_05801.counterexample_prop1_and_rem5_subcritical`: sharpness and
  statement-discrepancy witnesses for Section 2 of `arXiv:2510.05801v1`.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * `\eqref{eqn:AssumRho}` and Remark 4 (line 268):
    `Papers.arxiv_2510_05801.HasIntegrableModulus`,
    `Papers.arxiv_2510_05801.hasIntegrableModulus_rpow_iff`,
    `Papers.arxiv_2510_05801.counterexample_remark4_literal`.
  * `\label{prop:TNorm}`, `\eqref{eqn:TNorm}`, `\eqref{eqn:HolderT}`:
    `Papers.arxiv_2510_05801.integralHolderFunctional_volterraOp_le`,
    `Papers.arxiv_2510_05801.memIntegralHolder_volterraOp`,
    `Papers.arxiv_2510_05801.volterraOpJ`,
    `Papers.arxiv_2510_05801.integralHolderNorm_volterraOp_le_supNorm`,
    `Papers.arxiv_2510_05801.norm_volterraOpJ_le`,
    `Papers.arxiv_2510_05801.norm_volterraOpJ_le_exact`,
    `Papers.arxiv_2510_05801.counterexample_prop1_alpha_eq_one`,
    `Papers.arxiv_2510_05801.exists_norm_gt_integralHolderNorm`,
    `Papers.arxiv_2510_05801.counterexample_prop1_and_rem5_subcritical`.
  * `\label{rem:R0}`, `\eqref{eqn:AssumR0}`:
    `Papers.arxiv_2510_05801.mapsTo_closedBall_volterraOpJ`,
    `Papers.arxiv_2510_05801.mapsTo_closedBall_volterraOpJ_exact`,
    `Papers.arxiv_2510_05801.mapsTo_ball_volterraOpJ`,
    `Papers.arxiv_2510_05801.mapsTo_ball_volterraOpJ_exact`,
    `Papers.arxiv_2510_05801.counterexample_prop1_and_rem5_subcritical`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Remark 4 (line 268) states that `\eqref{eqn:AssumRho}` holds for
  `ρ(σ) = C σ ^ γ` when `0 < γ < α`; integration gives exponent `β * (γ / α - 1) - 1`, which is
  integrable near `0` if and only if `α < γ` (`hasIntegrableModulus_rpow_iff`,
  `counterexample_remark4_literal`).
* In `arXiv:2510.05801v1`, `\label{prop:TNorm}` allows `0 < α ≤ 1`, whereas at `α = 1` the
  Lipschitz integral `∫_0^1 σ ^ (-(β + 1)) σ ^ (β / α) dσ = ∫_0^1 σ⁻¹ dσ` diverges;
  `counterexample_prop1_alpha_eq_one` refutes `α = 1` on `G ≡ 1`, `f ≡ 1`, `ρ(σ) = σ²`, `x ≡ 0`,
  and `memIntegralHolder_volterraOp` requires `α < 1`.
* In `arXiv:2510.05801v1`, the proof of `\label{prop:TNorm}` (line 256) invokes
  `‖x‖_∞ ≤ ‖x‖_{α, β}` without an embedding constant (`exists_norm_gt_integralHolderNorm` gives
  `‖t‖_{1/4, 1} = (1/3)^(1/4) < 1 = ‖t‖_∞`); consequently, both `\eqref{eqn:TNorm}` in
  `\label{prop:TNorm}` and open- and closed-ball invariance under `\eqref{eqn:AssumR0}` in
  `\label{rem:R0}` fail for `0 < α < 1` (`counterexample_prop1_and_rem5_subcritical`).
  `norm_volterraOpJ_le`, `mapsTo_closedBall_volterraOpJ`, and `mapsTo_ball_volterraOpJ` insert
  `IntegralHolder.embeddingConst α β` inside `φ`, while `integralHolderNorm_volterraOp_le_supNorm`
  retains the constant-`1` bound in terms of `‖x‖_∞`.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Kernel integrability and integral-Hölder mapping bounds -/

section IntegralHolderMapping

/-- Integrability condition `∫_0^1 σ ^ (-(β + 1)) * (ρ σ) ^ (β / α) dσ < ∞` for a kernel modulus
`ρ` with respect to integral-Hölder parameters `(α, β)`. -/
@[expose] def HasIntegrableModulus (α β : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ (-(β + 1)) * (ρ σ) ^ (β / α)) ≠ ⊤

/-- Definitional expansion of `HasIntegrableModulus`. -/
theorem hasIntegrableModulus_def (α β : ℝ) (ρ : ℝ → ℝ) :
    HasIntegrableModulus α β ρ =
      (∫⁻ σ in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (ρ σ) ^ (β / α)) ≠ ⊤) := rfl

@[simp, grind =] theorem hasIntegrableModulus_iff {α β : ℝ} {ρ : ℝ → ℝ} :
    HasIntegrableModulus α β ρ ↔
      ∫⁻ σ in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (ρ σ) ^ (β / α)) ≠ ⊤ := Iff.rfl

/-- For `0 < α`, `0 < β`, `0 < γ`, and `0 < C`, the power modulus `σ ↦ C * σ ^ γ` satisfies
`HasIntegrableModulus α β` if and only if `α < γ`. -/
theorem hasIntegrableModulus_rpow_iff {α β γ C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hC : 0 < C) :
    HasIntegrableModulus α β (fun σ ↦ C * σ ^ γ) ↔ α < γ := by
  let r : ℝ := -(β + 1) + γ * (β / α)
  have hCpow_pos : 0 < C ^ (β / α) := Real.rpow_pos_of_pos hC (β / α)
  have hcongr :
      (∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ (-(β + 1)) * (C * σ ^ γ) ^ (β / α))) =
        ENNReal.ofReal (C ^ (β / α)) * ∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hσ.1.le γ), ← Real.rpow_mul hσ.1.le,
      ← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc, ← Real.rpow_add hσ.1,
      ENNReal.ofReal_mul hCpow_pos.le]
  have hC_ne_zero : ENNReal.ofReal (C ^ (β / α)) ≠ 0 := (ENNReal.ofReal_pos.mpr hCpow_pos).ne'
  have hmul_ne_top : ENNReal.ofReal (C ^ (β / α)) *
      (∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ r)) ≠ ⊤ ↔
      (∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ r)) ≠ ⊤ := by
    rw [Ne, ENNReal.mul_eq_top, not_or]; simp [hC_ne_zero, ENNReal.ofReal_ne_top]
  have hint_iff : (∫⁻ σ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (σ ^ r)) ≠ ⊤ ↔
      IntegrableOn (fun σ : ℝ ↦ σ ^ r) (Set.Ioo (0 : ℝ) 1) := by
    have hmeas : Measurable (fun σ : ℝ ↦ σ ^ r) := measurable_id.pow_const r
    have hae : (fun σ : ℝ ↦ ‖σ ^ r‖ₑ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun σ ↦ ENNReal.ofReal (σ ^ r) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hσ.1.le r)]
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, IntegrableOn, Integrable,
      and_iff_right hmeas.aestronglyMeasurable, hasFiniteIntegral_def, lintegral_congr_ae hae,
      lt_top_iff_ne_top]
  have hexp_iff : -1 < r ↔ α < γ := by
    rw [show (-1 < r) ↔ β / γ < β / α by
      dsimp [r]; rw [div_lt_iff₀ hγ, mul_comm (β / α) γ]; constructor <;> intro h <;> linarith,
      div_lt_div_iff_of_pos_left hβ hγ hα]
  rw [hasIntegrableModulus_iff, hcongr, hmul_ne_top, hint_iff,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, hexp_iff]

/-- Extended kernel integral factor
`∫⁻ σ in (0, s], σ ^ (-(β + 1)) * (K_G * ρ σ + σ * M_G) ^ (β / α)` controlling the
`J_{α, β}`-functional of `volterraOp`. -/
noncomputable def volterraKernelFactor (α β K_G M_G : ℝ) (ρ : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (σ ^ (-(β + 1)) * (K_G * ρ σ + σ * M_G) ^ (β / α))

/-- Definitional expansion of `volterraKernelFactor`. -/
theorem volterraKernelFactor_def (α β K_G M_G : ℝ) (ρ : ℝ → ℝ) (s : ℝ) :
    volterraKernelFactor α β K_G M_G ρ s =
      ∫⁻ σ in Set.Ioc (0 : ℝ) s,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (K_G * ρ σ + σ * M_G) ^ (β / α)) := by rfl

/-- Monotonicity of `volterraKernelFactor` in the upper endpoint `s`. -/
theorem volterraKernelFactor_mono {α β K_G M_G : ℝ} {ρ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) :
    volterraKernelFactor α β K_G M_G ρ s ≤ volterraKernelFactor α β K_G M_G ρ t :=
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

@[simp, grind =] theorem volterraKernelFactor_zero_right (α β K_G M_G : ℝ) (ρ : ℝ → ℝ)
    {s : ℝ} (hs : s ≤ 0) : volterraKernelFactor α β K_G M_G ρ s = 0 := by
  rw [volterraKernelFactor_def, Set.Ioc_eq_empty (not_lt_of_ge hs), setLIntegral_empty]

/-- Real norm factor `((volterraKernelFactor α β K_G M_G ρ 1).toReal) ^ (α / β)` appearing in the
`J_{α, β}` norm bound for `volterraOp`. -/
noncomputable def volterraNormConst (α β K_G M_G : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ((volterraKernelFactor α β K_G M_G ρ 1).toReal) ^ (α / β)

/-- Definitional expansion of `volterraNormConst`. -/
theorem volterraNormConst_def (α β K_G M_G : ℝ) (ρ : ℝ → ℝ) :
    volterraNormConst α β K_G M_G ρ =
      ((volterraKernelFactor α β K_G M_G ρ 1).toReal) ^ (α / β) := by rfl

/-- Nonnegativity of `volterraNormConst`. -/
theorem volterraNormConst_nonneg (α β K_G M_G : ℝ) (ρ : ℝ → ℝ) :
    0 ≤ volterraNormConst α β K_G M_G ρ :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * a ^ p + (2 : ℝ) ^ p * b ^ p := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm] using this hb ha (le_of_not_ge hab)
  calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
    _ = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow zero_le_two hb
    _ ≤ (2 : ℝ) ^ p * a ^ p + (2 : ℝ) ^ p * b ^ p :=
        le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg ha p))

/-- Finiteness of `volterraKernelFactor α β K_G M_G ρ s` for `s ≤ 1`, `α < 1`, and an integrable
modulus `ρ`. -/
theorem volterraKernelFactor_ne_top {α β K_G M_G s : ℝ} {ρ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    (hKG : 0 ≤ K_G) (hMG : 0 ≤ M_G) (hs : s ≤ 1) :
    volterraKernelFactor α β K_G M_G ρ s ≠ ⊤ := by
  refine ((volterraKernelFactor_mono hs).trans_lt ?_).ne
  have hα : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ : 0 < β := IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  let p : ℝ := β / α; have hp : 0 ≤ p := (div_pos hβ hα).le
  have hlip : HasIntegrableModulus α β (fun σ ↦ 1 * σ ^ (1 : ℝ)) :=
    (hasIntegrableModulus_rpow_iff hα hβ zero_lt_one zero_lt_one).mpr hα1
  let c₁ : ℝ := (2 : ℝ) ^ p * K_G ^ p; let c₂ : ℝ := (2 : ℝ) ^ p * M_G ^ p
  have hc₁ : 0 ≤ c₁ := mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hKG p)
  have hc₂ : 0 ≤ c₂ := mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hMG p)
  let g₁ : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (σ ^ (-(β + 1)) * (ρ σ) ^ p)
  let g₂ : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (σ ^ (-(β + 1)) * (1 * σ ^ (1 : ℝ)) ^ p)
  have hg₂_meas : Measurable g₂ := ENNReal.measurable_ofReal.comp <|
    (measurable_id.pow_const _).mul ((measurable_const.mul (measurable_id.pow_const _)).pow_const _)
  have hdom : volterraKernelFactor α β K_G M_G ρ 1 ≤
      ENNReal.ofReal c₁ * (∫⁻ σ in Set.Ioc (0 : ℝ) 1, g₁ σ) +
        ENNReal.ofReal c₂ * (∫⁻ σ in Set.Ioc (0 : ℝ) 1, g₂ σ) := by
    rw [volterraKernelFactor_def,
      ← lintegral_const_mul' (ENNReal.ofReal c₂) g₂ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal c₁) g₁ ENNReal.ofReal_ne_top,
      ← lintegral_add_right (fun a ↦ ENNReal.ofReal c₁ * g₁ a) (hg₂_meas.const_mul _)]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)
    have hρ_nn : 0 ≤ ρ σ := IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le
    have hsplit := add_rpow_le_two_rpow_mul_add (mul_nonneg hKG hρ_nn) (mul_nonneg hσ.1.le hMG) hp
    rw [Real.mul_rpow hKG hρ_nn, Real.mul_rpow hσ.1.le hMG] at hsplit
    have hmul := (mul_le_mul_of_nonneg_left hsplit (Real.rpow_nonneg hσ.1.le (-(β + 1)))).trans_eq
      (show σ ^ (-(β + 1)) * ((2 : ℝ) ^ p * (K_G ^ p * (ρ σ) ^ p) +
          (2 : ℝ) ^ p * (σ ^ p * M_G ^ p)) = c₁ * (σ ^ (-(β + 1)) * (ρ σ) ^ p) +
          c₂ * (σ ^ (-(β + 1)) * (1 * σ ^ (1 : ℝ)) ^ p) by
        rw [one_mul, Real.rpow_one]; dsimp [c₁, c₂]; ring)
    have ht₁ : 0 ≤ σ ^ (-(β + 1)) * (ρ σ) ^ p :=
      mul_nonneg (Real.rpow_nonneg hσ.1.le _) (Real.rpow_nonneg hρ_nn p)
    have ht₂ : 0 ≤ σ ^ (-(β + 1)) * (1 * σ ^ (1 : ℝ)) ^ p := mul_nonneg (Real.rpow_nonneg hσ.1.le _)
      (Real.rpow_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hσ.1.le _)) p)
    exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg hc₁ ht₁) (mul_nonneg hc₂ ht₂),
        ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂])
  exact hdom.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ.lt_top,
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlip.lt_top⟩)

/-- Right-hand limit `volterraKernelFactor α β K_G M_G ρ s → 0` as `s → 0⁺`. -/
theorem tendsto_volterraKernelFactor_nhdsWithin_zero {α β K_G M_G : ℝ} {ρ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    (hKG : 0 ≤ K_G) (hMG : 0 ≤ M_G) :
    Tendsto (volterraKernelFactor α β K_G M_G ρ) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let g : ℝ → ℝ≥0∞ := fun σ ↦
    ENNReal.ofReal (σ ^ (-(β + 1)) * (K_G * ρ σ + σ * M_G) ^ (β / α))
  have hfin : ∫⁻ σ, g σ ∂μ ≠ ⊤ := volterraKernelFactor_ne_top hα1 hρ hKG hMG le_rfl
  have hmeas_zero : Tendsto (μ ∘ fun s : ℝ ↦ Set.Ioc (0 : ℝ) s) (𝓝[>] 0) (𝓝 0) := by
    have hvol : Tendsto (fun s : ℝ ↦ ENNReal.ofReal s) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvol
      (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_nhdsWithin_of_forall fun s (_ : s ∈ Set.Ioi (0 : ℝ)) ↦ ?_)
    calc μ (Set.Ioc 0 s)
        ≤ volume (Set.Ioc (0 : ℝ) s) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal s := by rw [Real.volume_Ioc, sub_zero]
  refine (MeasureTheory.tendsto_setLIntegral_zero hfin hmeas_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs.2.le), volterraKernelFactor_def]

/-- Vanishing infimum `(⨅ (s : ℝ) (_ : 0 < s), volterraKernelFactor α β K_G M_G ρ s) = 0`. -/
theorem iInf_volterraKernelFactor_eq_zero {α β K_G M_G : ℝ} {ρ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    (hKG : 0 ≤ K_G) (hMG : 0 ≤ M_G) :
    (⨅ (s : ℝ) (_ : 0 < s), volterraKernelFactor α β K_G M_G ρ s) = 0 :=
  nonpos_iff_eq_zero.mp <|
    ge_of_tendsto (tendsto_volterraKernelFactor_nhdsWithin_zero hα1 hρ hKG hMG)
      (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦
        iInf₂_le (f := fun t (_ : 0 < t) ↦ volterraKernelFactor α β K_G M_G ρ t) s hs)

/-- Bound on the integral-Hölder functional `j_{α, β}(volterraOp G f x, [0, s])` for
`s ∈ [0, 1]`. -/
theorem integralHolderFunctional_volterraOp_le {α β K_G M_G M_f s : ℝ} {ρ φ : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) [IntegralHolder.IsModulusOfContinuity ρ]
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : C(unitInterval, ℝ)) (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegralHolder.integralHolderFunctional α β (volterraOp G f x) s ≤
      ENNReal.ofReal ((φ ‖x‖ + M_f) ^ (β / α)) * volterraKernelFactor α β K_G M_G ρ s := by
  have hp : 0 ≤ β / α := (div_pos (hα.trans_le hαβ) hα).le
  have hC_nn : 0 ≤ φ ‖x‖ + M_f :=
    add_nonneg (hf.phi_nonneg (norm_nonneg x)) ((zeroSliceSup_nonneg f).trans hMf)
  have hMG0 : 0 ≤ M_G := (norm_nonneg G).trans hMG
  rw [IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def, volterraKernelFactor_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)
  have hmod := modulusOfContinuity_volterraOp_le_of_bounds hG hf x hMG hMf
    ⟨hσ.1, hσ.2.trans hs.2⟩
  have hker_nn : 0 ≤ K_G * ρ σ + σ * M_G :=
    add_nonneg (mul_nonneg hG.K_G_nonneg
      (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le))
      (mul_nonneg hσ.1.le hMG0)
  have hrpow : ((volterraOp G f x).modulusOfContinuity σ) ^ (β / α) ≤
      (φ ‖x‖ + M_f) ^ (β / α) * (K_G * ρ σ + σ * M_G) ^ (β / α) :=
    (Real.rpow_le_rpow ((volterraOp G f x).modulusOfContinuity_nonneg σ) hmod hp).trans_eq
      (Real.mul_rpow hC_nn hker_nn)
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hσ.1.le (-(β + 1)))
  refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
  rw [← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn _)]

/-- For `0 < α < 1`, `α ≤ β`, and an integrable kernel modulus `ρ`, `volterraOp G f x` belongs to
`J_{α, β}[0, 1]` for every `x : C(unitInterval, ℝ)`. -/
theorem memIntegralHolder_volterraOp {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : C(unitInterval, ℝ)) :
    IntegralHolder.MemIntegralHolder α β (volterraOp G f x) := by
  rw [IntegralHolder.memIntegralHolder_iff]
  have hle := integralHolderFunctional_volterraOp_le
    (IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β))
    (IntegralHolder.IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β))
    hG hf x le_rfl le_rfl ⟨zero_le_one, le_rfl⟩
  have hfin := volterraKernelFactor_ne_top hα1 hρ hG.K_G_nonneg (norm_nonneg G) le_rfl
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)).ne

/-- The nonlinear Volterra integral operator bundled as a self-map on
`IntegralHolder.IntegralHolderSpace α β`. -/
noncomputable def volterraOpJ {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    IntegralHolder.IntegralHolderSpace α β :=
  ⟨volterraOp G f x.toContinuousMap,
    memIntegralHolder_volterraOp hα1 hρ hG hf x.toContinuousMap⟩

/-- Definitional expansion of `volterraOpJ`. -/
theorem volterraOpJ_def {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    volterraOpJ hα1 hρ hG hf x =
      ⟨volterraOp G f x.toContinuousMap,
        memIntegralHolder_volterraOp hα1 hρ hG hf x.toContinuousMap⟩ := by rfl

@[simp] theorem toContinuousMap_volterraOpJ {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    (volterraOpJ hα1 hρ hG hf x).toContinuousMap = volterraOp G f x.toContinuousMap := by rfl

@[simp] theorem volterraOpJ_apply {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) (t : unitInterval) :
    volterraOpJ hα1 hρ hG hf x t = volterraOp G f x.toContinuousMap t := by rfl

@[simp high] theorem volterraOpJ_apply_zero {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    volterraOpJ hα1 hρ hG hf x 0 = 0 := by simp [volterraOpJ_apply]

/-- Integral-Hölder norm estimate
`integralHolderNorm α β (volterraOp G f x) ≤ (φ ‖x‖ + M_f) * volterraNormConst α β K_G M_G ρ`
in terms of the supremum norm `‖x‖` on `C(unitInterval, ℝ)`. -/
theorem integralHolderNorm_volterraOp_le_supNorm {α β K_G M_G M_f : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f) (x : C(unitInterval, ℝ)) :
    IntegralHolder.integralHolderNorm α β (volterraOp G f x) ≤
      (φ ‖x‖ + M_f) * volterraNormConst α β K_G M_G ρ := by
  have hα := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ := IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have hαβ := IntegralHolder.IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  have hC_nn : 0 ≤ φ ‖x‖ + M_f :=
    add_nonneg (hf.phi_nonneg (norm_nonneg x)) ((zeroSliceSup_nonneg f).trans hMf)
  have hfin : volterraKernelFactor α β K_G M_G ρ 1 ≠ ⊤ :=
    volterraKernelFactor_ne_top hα1 hρ hG.K_G_nonneg ((norm_nonneg G).trans hMG) le_rfl
  have hfunc := integralHolderFunctional_volterraOp_le hα hαβ hG hf x hMG hMf ⟨zero_le_one, le_rfl⟩
  have htoReal :
      (IntegralHolder.integralHolderFunctional α β (volterraOp G f x) 1).toReal ≤
        (φ ‖x‖ + M_f) ^ (β / α) * (volterraKernelFactor α β K_G M_G ρ 1).toReal := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfunc).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hC_nn _)]
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (div_pos hα hβ).le
  rw [Real.mul_rpow (Real.rpow_nonneg hC_nn _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hC_nn, show (β / α) * (α / β) = 1 by field_simp [hα.ne', hβ.ne'],
    Real.rpow_one] at hrpow
  rw [IntegralHolder.integralHolderNorm_def, volterraOp_apply_zero, abs_zero, zero_add,
    IntegralHolder.integralHolderSemiNorm_def, volterraNormConst_def]
  exact hrpow

private lemma embeddingConst_nonneg_of_exp (α β : ℝ) [IntegralHolder.IsIntegralHolderExponent α β] :
    0 ≤ IntegralHolder.embeddingConst α β :=
  (zero_lt_one.trans (IntegralHolder.one_lt_embeddingConst
    (IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β))
    (IntegralHolder.IsIntegralHolderExponent.alpha_le_one (α := α) (β := β))
    (IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)))).le

/-- Norm estimate for the self-map `volterraOpJ` on `IntegralHolderSpace α β`, incorporating the
continuous-embedding constant `IntegralHolder.embeddingConst α β`. -/
theorem norm_volterraOpJ_le {α β K_G M_G M_f : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    ‖volterraOpJ hα1 hρ hG hf x‖ ≤
      (φ (IntegralHolder.embeddingConst α β * ‖x‖) + M_f) *
        volterraNormConst α β K_G M_G ρ := by
  have hφ_le : φ ‖x.toContinuousMap‖ ≤ φ (IntegralHolder.embeddingConst α β * ‖x‖) :=
    hf.1 (norm_nonneg _) (mul_nonneg (embeddingConst_nonneg_of_exp α β) (norm_nonneg x))
      x.norm_toContinuousMap_le
  rw [IntegralHolder.IntegralHolderSpace.norm_def, toContinuousMap_volterraOpJ]
  exact (integralHolderNorm_volterraOp_le_supNorm hα1 hρ hG hf hMG hMf x.toContinuousMap).trans
    (mul_le_mul_of_nonneg_right (add_le_add hφ_le le_rfl)
      (volterraNormConst_nonneg α β K_G M_G ρ))

/-- Exact norm estimate for `volterraOpJ` on `IntegralHolderSpace α β` in terms of `‖G‖` and
`zeroSliceSup f`, incorporating `IntegralHolder.embeddingConst α β`. -/
theorem norm_volterraOpJ_le_exact {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    ‖volterraOpJ hα1 hρ hG hf x‖ ≤
      (φ (IntegralHolder.embeddingConst α β * ‖x‖) + zeroSliceSup f) *
        volterraNormConst α β K_G ‖G‖ ρ :=
  norm_volterraOpJ_le hα1 hρ hG hf le_rfl le_rfl x

/-- Closed-ball invariance criterion for `volterraOpJ` on `IntegralHolderSpace α β`: if
`0 ≤ r₀` and `(φ (embeddingConst α β * r₀) + M_f) * volterraNormConst α β K_G M_G ρ ≤ r₀`, then
`volterraOpJ` maps `Metric.closedBall 0 r₀` into itself. -/
theorem mapsTo_closedBall_volterraOpJ {α β K_G M_G M_f r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f) (hr₀ : 0 ≤ r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + M_f) *
      volterraNormConst α β K_G M_G ρ ≤ r₀) :
    Set.MapsTo (volterraOpJ hα1 hρ hG hf) (Metric.closedBall 0 r₀) (Metric.closedBall 0 r₀) := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hemb := embeddingConst_nonneg_of_exp α β
  exact (norm_volterraOpJ_le hα1 hρ hG hf hMG hMf x).trans ((mul_le_mul_of_nonneg_right
    (add_le_add (hf.1 (mul_nonneg hemb (norm_nonneg x)) (mul_nonneg hemb hr₀)
      (mul_le_mul_of_nonneg_left hx hemb)) le_rfl)
    (volterraNormConst_nonneg α β K_G M_G ρ)).trans hball)

/-- Exact closed-ball invariance criterion for `volterraOpJ` in terms of `‖G‖` and
`zeroSliceSup f`. -/
theorem mapsTo_closedBall_volterraOpJ_exact {α β K_G r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) (hr₀ : 0 ≤ r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + zeroSliceSup f) *
      volterraNormConst α β K_G ‖G‖ ρ ≤ r₀) :
    Set.MapsTo (volterraOpJ hα1 hρ hG hf) (Metric.closedBall 0 r₀) (Metric.closedBall 0 r₀) :=
  mapsTo_closedBall_volterraOpJ hα1 hρ hG hf le_rfl le_rfl hr₀ hball

/-- Open-ball invariance criterion for `volterraOpJ` on `IntegralHolderSpace α β` under strict
inequality `(φ (embeddingConst α β * r₀) + M_f) * volterraNormConst α β K_G M_G ρ < r₀`. -/
theorem mapsTo_ball_volterraOpJ {α β K_G M_G M_f r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f) (hr₀ : 0 < r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + M_f) *
      volterraNormConst α β K_G M_G ρ < r₀) :
    Set.MapsTo (volterraOpJ hα1 hρ hG hf) (Metric.ball 0 r₀) (Metric.ball 0 r₀) := by
  intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hemb := embeddingConst_nonneg_of_exp α β
  exact ((norm_volterraOpJ_le hα1 hρ hG hf hMG hMf x).trans (mul_le_mul_of_nonneg_right
    (add_le_add (hf.1 (mul_nonneg hemb (norm_nonneg x)) (mul_nonneg hemb hr₀.le)
      (mul_le_mul_of_nonneg_left hx.le hemb)) le_rfl)
    (volterraNormConst_nonneg α β K_G M_G ρ))).trans_lt hball

/-- Exact open-ball invariance criterion for `volterraOpJ` in terms of `‖G‖` and
`zeroSliceSup f`. -/
theorem mapsTo_ball_volterraOpJ_exact {α β K_G r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) (hr₀ : 0 < r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + zeroSliceSup f) *
      volterraNormConst α β K_G ‖G‖ ρ < r₀) :
    Set.MapsTo (volterraOpJ hα1 hρ hG hf) (Metric.ball 0 r₀) (Metric.ball 0 r₀) :=
  mapsTo_ball_volterraOpJ hα1 hρ hG hf le_rfl le_rfl hr₀ hball

end IntegralHolderMapping

/-! ### Sharpness and statement-discrepancy witnesses -/

section SharpnessWitnesses

/-- Concrete power-modulus witness in the subcritical regime `0 < γ < α`: for `α = 1 / 2`,
`β = 1`, `γ = 1 / 4`, and `ρ(σ) = 1 * σ ^ (1 / 4)`, `IsIntegralHolderExponent α β` and
`IsModulusOfContinuity ρ` hold with `0 < γ < α`, yet `¬ HasIntegrableModulus α β ρ`. -/
theorem counterexample_remark4_literal :
    IntegralHolder.IsIntegralHolderExponent (1 / 2 : ℝ) 1 ∧
      IntegralHolder.IsModulusOfContinuity (fun σ : ℝ ↦ 1 * σ ^ (1 / 4 : ℝ)) ∧
      ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2) ∧
      ¬ HasIntegrableModulus (1 / 2 : ℝ) 1 (fun σ : ℝ ↦ 1 * σ ^ (1 / 4 : ℝ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have : IntegralHolder.IsModulusOfContinuity (fun σ : ℝ ↦ σ ^ (1 / 4 : ℝ)) :=
      IntegralHolder.isModulusOfContinuity_rpow (by norm_num)
    exact IntegralHolder.isModulusOfContinuity_smul_of_pos zero_lt_one
  · rw [hasIntegrableModulus_rpow_iff (by norm_num) zero_lt_one (by norm_num) zero_lt_one]
    norm_num

private lemma modulusOfContinuity_subtype_val {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)).modulusOfContinuity σ = σ := by
  rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)).modulusOfContinuity σ =
    (ContinuousMap.id unitInterval).modulusOfContinuity σ by
      simp [ContinuousMap.modulusOfContinuity_def, Subtype.dist_eq],
    ContinuousMap.modulusOfContinuity_id_unitInterval h0 h1]

/-- Concrete witness showing that `memIntegralHolder_volterraOp` fails at the boundary exponent
`α = 1`: with `α = β = 1`, `ρ(σ) = 1 * σ ^ 2`, `G ≡ 1`, `f ≡ 1`, `φ ≡ 0`, and
`x = 0 ∈ J_{1, 1}[0, 1]`, all standing kernel and nonlinearity hypotheses hold, yet
`volterraOp G f 0` (`t ↦ t`) does not belong to `J_{1, 1}[0, 1]`. -/
theorem counterexample_prop1_alpha_eq_one :
    let ρ : ℝ → ℝ := fun σ ↦ 1 * σ ^ (2 : ℝ)
    let G : C(unitInterval × unitInterval, ℝ) := ContinuousMap.const _ 1
    let f : C(unitInterval × ℝ, ℝ) := ContinuousMap.const _ 1
    IntegralHolder.IsIntegralHolderExponent 1 1 ∧
      IntegralHolder.IsModulusOfContinuity ρ ∧
      HasIntegrableModulus 1 1 ρ ∧
      IsAdmissibleKernel ρ 1 G ∧
      IsAdmissibleNonlinearity (fun _ ↦ 0) f ∧
      IntegralHolder.MemIntegralHolder 1 1 0 ∧
      ¬ IntegralHolder.MemIntegralHolder 1 1 (volterraOp G f 0) := by
  dsimp only
  have hparams : IntegralHolder.IsIntegralHolderExponent 1 1 := ⟨zero_lt_one, le_rfl, le_rfl⟩
  have : IntegralHolder.IsModulusOfContinuity (fun σ : ℝ ↦ σ ^ (2 : ℝ)) :=
    IntegralHolder.isModulusOfContinuity_rpow two_pos
  have hmod : IntegralHolder.IsModulusOfContinuity (fun σ : ℝ ↦ 1 * σ ^ (2 : ℝ)) :=
    IntegralHolder.isModulusOfContinuity_smul_of_pos zero_lt_one
  have hρ : HasIntegrableModulus 1 1 (fun σ : ℝ ↦ 1 * σ ^ (2 : ℝ)) :=
    (hasIntegrableModulus_rpow_iff zero_lt_one zero_lt_one two_pos zero_lt_one).mpr one_lt_two
  have hG : IsAdmissibleKernel (fun σ : ℝ ↦ 1 * σ ^ (2 : ℝ)) 1 (ContinuousMap.const _ 1) :=
    ⟨fun _ ↦ by rw [IntegralHolder.memModulusSpace_iff, IntegralHolder.modulusSemiNorm_def]; simp,
     fun _ ↦ by rw [IntegralHolder.modulusNorm_def, IntegralHolder.modulusSemiNorm_def]; simp⟩
  refine ⟨hparams, hmod, hρ, hG, ⟨monotoneOn_const, fun _ _ _ ↦ by simp⟩,
    IntegralHolder.memIntegralHolder_zero 1 1, ?_⟩
  have hT : volterraOp (ContinuousMap.const _ 1) (ContinuousMap.const _ 1) 0 =
      ⟨Subtype.val, continuous_subtype_val⟩ := by ext t; simp [volterraOp_apply]
  rw [hT, IntegralHolder.memIntegralHolder_iff, IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def,
    setLIntegral_congr_fun (g := fun σ ↦ ENNReal.ofReal
      (σ ^ (-((1 : ℝ) + 1)) * (1 * σ ^ (1 : ℝ)) ^ ((1 : ℝ) / 1))) measurableSet_Ioc
      (fun σ hσ ↦ by dsimp only; rw [modulusOfContinuity_subtype_val hσ.1.le hσ.2, one_mul,
        Real.rpow_one]),
    ← hasIntegrableModulus_iff,
    hasIntegrableModulus_rpow_iff zero_lt_one zero_lt_one zero_lt_one zero_lt_one]
  exact lt_irrefl 1

/-- At `α = 1 / 4`, `β = 1`, the coordinate map `t ↦ (t : ℝ)` in `J_{1/4, 1}[0, 1]` satisfies
`‖x‖_{1/4, 1} = (1 / 3) ^ (1 / 4) < 1 = ‖x‖_∞`, showing that the embedding bound
`‖x‖_∞ ≤ C * ‖x‖_{α, β}` requires a constant strictly larger than `1`. -/
theorem exists_norm_gt_integralHolderNorm :
    ∃ x : C(unitInterval, ℝ),
      IntegralHolder.MemIntegralHolder (1 / 4 : ℝ) 1 x ∧
        IntegralHolder.integralHolderNorm (1 / 4 : ℝ) 1 x < ‖x‖ := by
  let x : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨x, IntegralHolder.memIntegralHolder_id (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hfunc := IntegralHolder.integralHolderFunctional_id (α := (1 / 4 : ℝ)) (β := 1) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl
  norm_num at hfunc
  refine lt_of_lt_of_le ?_ (by simpa [x] using x.norm_coe_le_norm 1 : (1 : ℝ) ≤ ‖x‖)
  rw [IntegralHolder.integralHolderNorm_def, IntegralHolder.integralHolderSemiNorm_def, hfunc,
    ENNReal.toReal_ofReal (by positivity), show x 0 = 0 from rfl, abs_zero, zero_add, div_one]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

private noncomputable def subcritRamp (u : ℝ) : ℝ := max 0 (min 1 (100 * u))
private noncomputable def subcritPhi (u : ℝ) : ℝ := subcritRamp u + subcritRamp (u - 19 / 25)
private lemma subcritRamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : subcritRamp u = 0 := by
  simp [subcritRamp, min_eq_right (by linarith : 100 * u ≤ 1),
    max_eq_left (by linarith : 100 * u ≤ 0)]
private lemma subcritRamp_of_ge {u : ℝ} (hu : 1 / 100 ≤ u) : subcritRamp u = 1 := by
  simp [subcritRamp, min_eq_left (by linarith : (1 : ℝ) ≤ 100 * u)]
private lemma subcritPhi_mono : Monotone subcritPhi := fun _ _ h ↦ add_le_add
  (max_le_max_left 0 (min_le_min_left 1 (by linarith)))
  (max_le_max_left 0 (min_le_min_left 1 (by linarith)))
private lemma subcritRamp_sub_le (a b : ℝ) :
    subcritRamp b - subcritRamp a ≤ subcritRamp (b - a) := by
  unfold subcritRamp
  refine sub_le_iff_le_add.mpr (max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_)
  rcases le_total 1 (100 * (b - a)) with h1 | h1
  · rw [min_eq_left h1, max_eq_right zero_le_one]
    exact (min_le_left _ _).trans (by linarith [le_max_left 0 (min 1 (100 * a))])
  · rcases le_total 1 (100 * a) with h2 | h2
    · rw [min_eq_left h2, max_eq_right zero_le_one]
      exact (min_le_left _ _).trans (by linarith [le_max_left 0 (min 1 (100 * (b - a)))])
    · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans
        (by linarith [le_max_right 0 (100 * (b - a)), le_max_right 0 (100 * a)])
private lemma abs_subcritPhi_sub_le (u v : ℝ) :
    |subcritPhi u - subcritPhi v| ≤ subcritPhi |u - v| := by
  wlog hvu : v ≤ u generalizing u v; · simpa only [abs_sub_comm] using this v u (le_of_not_ge hvu)
  rw [abs_of_nonneg (sub_nonneg.mpr (subcritPhi_mono hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
  rcases le_or_gt u (19 / 25) with hu | hu
  · simp only [subcritPhi, subcritRamp_of_nonpos (by linarith : u - 19 / 25 ≤ 0),
      subcritRamp_of_nonpos (by linarith : v - 19 / 25 ≤ 0), add_zero]
    exact (subcritRamp_sub_le v u).trans (le_add_of_nonneg_right (le_max_left _ _))
  · rcases le_or_gt (1 / 100) v with hv | hv
    · have h := subcritRamp_sub_le (v - 19 / 25) (u - 19 / 25); rw [sub_sub_sub_cancel_right] at h
      simp only [subcritPhi, subcritRamp_of_ge (by linarith : 1 / 100 ≤ u), subcritRamp_of_ge hv]
      linarith [show 0 ≤ subcritRamp (u - v - 19 / 25) from le_max_left _ _]
    · rcases le_or_gt v 0 with hv0 | hv0
      · rw [show subcritPhi v = 0 by rw [subcritPhi, subcritRamp_of_nonpos hv0,
          subcritRamp_of_nonpos (by linarith), add_zero], sub_zero]
        exact subcritPhi_mono (by linarith)
      · have h := subcritRamp_sub_le (u - v - 19 / 25) (u - 19 / 25)
        rw [show u - 19 / 25 - (u - v - 19 / 25) = v by ring] at h
        simp only [subcritPhi, subcritRamp_of_ge (by linarith : (1 : ℝ) / 100 ≤ u),
          subcritRamp_of_ge (by linarith : (1 : ℝ) / 100 ≤ u - v),
          subcritRamp_of_nonpos (by linarith : v - 19 / 25 ≤ 0), add_zero]; linarith

/-- Subcritical witness at `α = 1 / 4`, `β = 1`, `r₀ = 19 / 25`: for `ρ(σ) = (1 / 100) * σ`,
`G ≡ 100 / 101` (`K_G = ‖G‖ = 100 / 101`), a continuous modulus `φ` (`φ 0 = 0`) with
`f(t, u) = φ u`, and `x(t) = t` (`‖x‖ = (1 / 3) ^ (1 / 4) < r₀`), the unit-constant inequality
`(φ r₀ + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ < r₀` holds strictly while
`(φ ‖x‖ + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ < ‖T_J x‖` and `r₀ < ‖T_J x‖`, so
`T_J` preserves neither `Metric.ball 0 r₀` nor `Metric.closedBall 0 r₀`. -/
theorem counterexample_prop1_and_rem5_subcritical :
    let α : ℝ := 1 / 4
    let β : ℝ := 1
    let r₀ : ℝ := 19 / 25
    ∃ (hexp : IntegralHolder.IsIntegralHolderExponent α β) (hα1 : α < 1)
      (ρ : ℝ → ℝ) (hmod : IntegralHolder.IsModulusOfContinuity ρ) (hρ : HasIntegrableModulus α β ρ)
      (K_G : ℝ) (G : C(unitInterval × unitInterval, ℝ)) (hG : IsAdmissibleKernel ρ K_G G)
      (φ : ℝ → ℝ) (f : C(unitInterval × ℝ, ℝ)) (hf : IsAdmissibleNonlinearity φ f)
      (x : IntegralHolder.IntegralHolderSpace α β),
      let T_J := @volterraOpJ α β K_G ρ φ hexp hα1 hmod hρ G hG f hf
      (0 < α ∧ α < 1) ∧ (0 < K_G ∧ 0 < ‖G‖) ∧ (φ 0 = 0 ∧ Continuous φ) ∧
        (0 < r₀ ∧ x ∈ Metric.ball 0 r₀ ∧ ‖x‖ < r₀) ∧
        (φ r₀ + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ < r₀ ∧
        (φ ‖x‖ + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ < ‖T_J x‖ ∧
        r₀ < ‖T_J x‖ ∧ ¬ Set.MapsTo T_J (Metric.ball 0 r₀) (Metric.ball 0 r₀) ∧
        ¬ Set.MapsTo T_J (Metric.closedBall 0 r₀) (Metric.closedBall 0 r₀) := by
  dsimp only
  have hα1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hexp : IntegralHolder.IsIntegralHolderExponent (1 / 4) 1 := ⟨by norm_num, hα1.le, hα1.le⟩
  let ρ : ℝ → ℝ := fun σ ↦ (1 / 100 : ℝ) * σ ^ (1 : ℝ)
  have : IntegralHolder.IsModulusOfContinuity (fun σ : ℝ ↦ σ ^ (1 : ℝ)) :=
    IntegralHolder.isModulusOfContinuity_rpow zero_lt_one
  have hmod : IntegralHolder.IsModulusOfContinuity ρ :=
    IntegralHolder.isModulusOfContinuity_smul_of_pos (by norm_num)
  have hρ : HasIntegrableModulus (1 / 4) 1 ρ :=
    (hasIntegrableModulus_rpow_iff (by norm_num) zero_lt_one zero_lt_one (by norm_num)).mpr hα1
  let G : C(unitInterval × unitInterval, ℝ) := ContinuousMap.const _ (100 / 101 : ℝ)
  have hGnorm : ‖G‖ = 100 / 101 := le_antisymm ((G.norm_le (by positivity)).mpr fun _ ↦ by simp [G])
    (by simpa [G, abs_of_pos] using G.norm_coe_le_norm (0, 0))
  have hG : IsAdmissibleKernel ρ (100 / 101) G := ⟨fun _ ↦ by
      rw [IntegralHolder.memModulusSpace_iff, IntegralHolder.modulusSemiNorm_def]; simp [G],
    fun _ ↦ by
      rw [IntegralHolder.modulusNorm_def, IntegralHolder.modulusSemiNorm_def]; simp [G]; norm_num⟩
  have hcr : Continuous subcritRamp :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hφ_cont : Continuous subcritPhi := hcr.add (hcr.comp (continuous_id.sub continuous_const))
  let f : C(unitInterval × ℝ, ℝ) := ⟨fun p ↦ subcritPhi p.2, hφ_cont.comp continuous_snd⟩
  have hf : IsAdmissibleNonlinearity subcritPhi f :=
    ⟨subcritPhi_mono.monotoneOn _, fun _ u v ↦ abs_subcritPhi_sub_le u v⟩
  let x : IntegralHolder.IntegralHolderSpace (1 / 4) 1 := ⟨⟨Subtype.val, continuous_subtype_val⟩,
    IntegralHolder.memIntegralHolder_id (by norm_num) hα1 (by norm_num)⟩
  have hx_func : IntegralHolder.integralHolderFunctional (1 / 4) 1 x.toContinuousMap 1 =
      ENNReal.ofReal (1 / 3) := by
    have h := IntegralHolder.integralHolderFunctional_id (α := 1 / 4) (β := 1) (s := 1)
      (by norm_num) hα1 (by norm_num) zero_le_one le_rfl; norm_num at h; exact h
  have hx_norm : ‖x‖ = (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [IntegralHolder.IntegralHolderSpace.norm_def, show x 0 = 0 from rfl, abs_zero, zero_add,
      IntegralHolder.integralHolderSemiNorm_def, hx_func, ENNReal.toReal_ofReal (by positivity),
      div_one]
  have hC_eq : volterraNormConst (1 / 4) 1 (100 / 101) ‖G‖ ρ = (1 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [volterraNormConst_def, show volterraKernelFactor (1 / 4) 1 (100 / 101) ‖G‖ ρ 1 =
      ENNReal.ofReal (1 / 3) by
        rw [← hx_func, volterraKernelFactor_def, IntegralHolder.integralHolderFunctional_def,
          IntegralHolder.integralHolderFunctionalOn_def, hGnorm]
        refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
        rw [modulusOfContinuity_subtype_val hσ.1.le hσ.2]; congr 3
        simp only [ρ, Real.rpow_one]; ring,
      ENNReal.toReal_ofReal (by positivity), div_one]
  have hx_ge : (1 / 100 : ℝ) ≤ (1 / 3 : ℝ) ^ (1 / 4 : ℝ) :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have hx_lt : (1 / 3 : ℝ) ^ (1 / 4 : ℝ) < 19 / 25 :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp
      (by rw [← Real.rpow_mul (by positivity)]; norm_num)
  have hφ0 : subcritPhi 0 = 0 := by norm_num [subcritPhi, subcritRamp]
  have hφ_mid : ∀ {u : ℝ}, 1 / 100 ≤ u → u ≤ 19 / 25 → subcritPhi u = 1 := fun hu1 hu2 ↦ by
    rw [subcritPhi, subcritRamp_of_ge hu1, subcritRamp_of_nonpos (by linarith), add_zero]
  have hφ_top : subcritPhi (77 / 100) = 2 := by norm_num [subcritPhi, subcritRamp]
  have hMf : zeroSliceSup f = 0 := zeroSliceSup_eq_zero_of_forall_zero fun _ ↦ hφ0
  let y : C(unitInterval, ℝ) := volterraOp G f x.toContinuousMap
  have hmod_lb : ∀ σ ∈ Set.Ioc (23 / 100 : ℝ) (99 / 100),
      (6 / 5 : ℝ) * σ ≤ y.modulusOfContinuity σ := fun σ hσ ↦ by
    let τ : unitInterval := ⟨1 - σ, by linarith [hσ.2], by linarith [hσ.1]⟩
    have hdist : dist (1 : unitInterval) τ ≤ σ := by
      simp [Subtype.dist_eq, τ, abs_of_pos (by linarith [hσ.1] : 0 < σ)]
    let g : ℝ → ℝ := fun s ↦ (100 / 101 : ℝ) * subcritPhi (unitClampIcc s : ℝ)
    have hg : Continuous g :=
      continuous_const.mul (hφ_cont.comp (continuous_subtype_val.comp continuous_unitClampIcc))
    have hy_diff : y 1 - y τ = (100 / 101 : ℝ) * ∫ s in (1 - σ)..(1 : ℝ), subcritPhi s := by
      simp only [y, volterraOp_apply, G, f, x, ContinuousMap.const_apply, ContinuousMap.coe_mk,
        show ((1 : unitInterval) : ℝ) = 1 from rfl, show (τ : ℝ) = 1 - σ from rfl]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - σ)
        (hg.intervalIntegrable 0 (1 - σ)) (hg.intervalIntegrable (1 - σ) 1), add_sub_cancel_left,
        show ∫ s in (1 - σ)..(1 : ℝ), g s = ∫ s in (1 - σ)..(1 : ℝ), (100 / 101 : ℝ) * subcritPhi s
          from intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le (by linarith [hσ.1] : 1 - σ ≤ 1)] at hs
            simp [g, unitClampIcc_of_mem ⟨by linarith [hs.1, hσ.2], hs.2⟩],
        intervalIntegral.integral_const_mul]
    have hint1 := intervalIntegral.integral_mono_on (by linarith [hσ.1] : 1 - σ ≤ 77 / 100)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) (hφ_cont.intervalIntegrable _ _)
      fun s hs ↦ (hφ_mid le_rfl (by norm_num)).symm.trans_le
        (subcritPhi_mono (by linarith [hs.1, hσ.2]))
    have hint2 := intervalIntegral.integral_mono_on (by norm_num : (77 / 100 : ℝ) ≤ 1)
      (intervalIntegrable_const (μ := volume) (c := (2 : ℝ))) (hφ_cont.intervalIntegrable _ _)
      fun s hs ↦ hφ_top.symm.trans_le (subcritPhi_mono hs.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint1 hint2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) (1 - σ) (77 / 100))
      (hφ_cont.intervalIntegrable (μ := volume) (77 / 100) 1)
    exact (by linarith [hσ.2] : (6 / 5 : ℝ) * σ ≤ y 1 - y τ).trans ((le_abs_self _).trans
      ((Real.dist_eq _ _).symm.trans_le
        (ContinuousMap.dist_le_modulusOfContinuity (by linarith [hσ.1]) hdist)))
  have hy_gt : (19 / 25 : ℝ) < ‖volterraOpJ hα1 hρ hG hf x‖ := by
    let c : ℝ := (6 / 5 : ℝ) ^ (4 : ℝ) *
      (((99 / 100 : ℝ) ^ ((2 : ℝ) + 1) - (23 / 100 : ℝ) ^ ((2 : ℝ) + 1)) / ((2 : ℝ) + 1))
    have hle_func : ENNReal.ofReal c ≤ IntegralHolder.integralHolderFunctional (1 / 4) 1 y 1 := by
      rw [show ENNReal.ofReal c = ∫⁻ σ in Set.Ioc (23 / 100 : ℝ) (99 / 100),
          ENNReal.ofReal ((6 / 5 : ℝ) ^ (4 : ℝ) * σ ^ (2 : ℝ)) by
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _))
            ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hσ.1]) _)),
          ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num))],
        IntegralHolder.integralHolderFunctional_def, IntegralHolder.integralHolderFunctionalOn_def]
      refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)).trans
        (lintegral_mono_set fun σ hσ ↦ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      have hσ0 : 0 < σ := by linarith [hσ.1]
      refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hmod_lb σ hσ) (by positivity))
        (Real.rpow_nonneg hσ0.le (-((1 : ℝ) + 1)))))
      rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num, show -((1 : ℝ) + 1) = -2 by norm_num,
        Real.mul_rpow (by positivity) hσ0.le, ← mul_assoc, mul_comm (σ ^ (-2 : ℝ)), mul_assoc,
        ← Real.rpow_add hσ0, show (-2 : ℝ) + 4 = 2 by norm_num]
    refine (Real.rpow_lt_rpow_iff (by positivity) (norm_nonneg _) (by norm_num : (0 : ℝ) < 4)).mp ?_
    rw [IntegralHolder.IntegralHolderSpace.norm_def, toContinuousMap_volterraOpJ,
      volterraOpJ_apply_zero, abs_zero, zero_add, IntegralHolder.integralHolderSemiNorm_def,
      ← Real.rpow_mul ENNReal.toReal_nonneg, show ((1 / 4 : ℝ) / 1) * 4 = 1 by norm_num,
      Real.rpow_one]
    exact lt_of_lt_of_le (by dsimp [c]; norm_num)
      ((ENNReal.ofReal_le_iff_le_toReal (volterraOpJ hα1 hρ hG hf x).mem).mp hle_func)
  have hx_ball : x ∈ Metric.ball 0 (19 / 25) := by simpa [hx_norm] using hx_lt
  refine ⟨hexp, hα1, ρ, hmod, hρ, 100 / 101, G, hG, subcritPhi, f, hf, x,
    ⟨by norm_num, hα1⟩, ⟨by norm_num, by rw [hGnorm]; norm_num⟩, ⟨hφ0, hφ_cont⟩,
    ⟨by norm_num, hx_ball, by rw [hx_norm]; exact hx_lt⟩,
    by rw [hφ_mid (by norm_num) le_rfl, hMf, add_zero, one_mul, hC_eq]; exact hx_lt,
    by rw [hx_norm, hφ_mid hx_ge hx_lt.le, hMf, add_zero, one_mul, hC_eq]; exact hx_lt.trans hy_gt,
    hy_gt, fun h ↦ not_lt_of_ge (by simpa [Metric.mem_ball] using h hx_ball : ‖_‖ < _).le hy_gt,
    fun h ↦ not_lt_of_ge
      (by simpa [Metric.mem_closedBall] using h (Metric.ball_subset_closedBall hx_ball)) hy_gt⟩
end SharpnessWitnesses
end Papers.arxiv_2510_05801
