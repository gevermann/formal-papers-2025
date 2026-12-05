/-
Copyright (c) 2025 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08660.ClosedFormRational
public import Papers.arxiv_2512_08660.ConstantCapacity
public import Papers.arxiv_2512_08660.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Exponential Mutation Rate Cases

Explicit closed-form solutions `Z(x, t)` and `μ(x, t)` to `∂ₜ u + v(t) ∂ₓ u = r(x) q` (`q = 1`)
for `r(x) = δ x / (1 + x)` under exponentially decaying `v(t) = v₀ exp(-α t)` and growing
`v(t) = v₀ exp(α t)` mutation rates (`arXiv:2512.08660v1`, Subsection 3.2).

## Main declarations

- `expDecayVelocity`, `cumulativeVelocity_expDecayVelocity`,
  `inverseCumulativeVelocity_expDecayVelocity`, `expDecayZ`, `expDecayMu`,
  `expDecayZ_eq_integral`, `expDecayMu_eq_integral`, `expDecayZ_solves_pde`,
  `expDecayZ_solves_pde_on_region₁`, `expDecayMu_solves_pde`, `expDecayMu_solves_pde_on_region₂`:
  decaying mutation velocity `v(t) = v₀ exp(-α t)` and its closed-form solutions.
- `expGrowthVelocity`, `cumulativeVelocity_expGrowthVelocity`,
  `inverseCumulativeVelocity_expGrowthVelocity`, `expGrowthZ`, `expGrowthMu`,
  `expGrowthZ_eq_integral`, `expGrowthMu_eq_integral`, `expGrowthZ_solves_pde`,
  `expGrowthZ_solves_pde_on_region₁`, `expGrowthMu_solves_pde`, `expGrowthMu_solves_pde_on_region₂`:
  growing mutation velocity `v(t) = v₀ exp(α t)` via `α ↦ -α` away from `1 + x = (v₀ / α) e^{α t}`.
- `characteristicZ_expGrowth_at_locus`, `tendsto_expGrowthZ_at_locus`,
  `characteristicMu_expGrowth_at_locus`, `tendsto_expGrowthMu_at_locus`: exact values and
  removable-singularity limits along `1 + x = (v₀ / α) exp(α t)`.

## Source correspondence

- `Bratus2025.tex:252-285` (Subsection 3.2.1, `v(t) = v₀ e^{-α t}`).
- `Bratus2025.tex:286-288` (Subsection 3.2.2, `v(t) = v₀ e^{α t}`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

private lemma hasDerivAt_exp_neg_mul (α t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  exact hlin.exp.congr_deriv (by ring)

private lemma exp_neg_mul_eq_inv (α t : ℝ) :
    Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by
  rw [← Real.exp_neg, neg_mul]

private lemma advection_quotient_pde {v : ℝ → ℝ} {M L A : ℝ → ℝ → ℝ}
    {δ α x t Mt Mx Lt Lx At Ax : ℝ}
    (hα : α ≠ 0) (hx1 : 1 + x ≠ 0) (hA : A x t ≠ 0)
    (hMt : HasDerivAt (fun s ↦ M x s) Mt t) (hMx : HasDerivAt (fun ξ ↦ M ξ t) Mx x)
    (hLt : HasDerivAt (fun s ↦ L x s) Lt t) (hLx : HasDerivAt (fun ξ ↦ L ξ t) Lx x)
    (hAt : HasDerivAt (fun s ↦ A x s) At t) (hAx : HasDerivAt (fun ξ ↦ A ξ t) Ax x)
    (hA_eq : A x t = 1 + x + v t / α) (hM_pde : Mt + v t * Mx = 1)
    (hL_pde : Lt + v t * Lx = 1 + v t / (α * (1 + x))) (hA_pde : At + v t * Ax = 0) :
    advectionOperator v (fun ξ s ↦ δ * (M ξ s - L ξ s / A ξ s)) x t =
      monotoneRationalGrowth δ x := by
  have hu_t := (hMt.fun_sub (hLt.fun_div hAt hA)).const_mul δ
  have hu_x := (hMx.fun_sub (hLx.fun_div hAx hA)).const_mul δ
  rw [advectionOperator_def, hu_t.deriv, hu_x.deriv, monotoneRationalGrowth_apply]
  have hAt_eq : At = -(v t * Ax) := by linarith
  have hMt_eq : Mt = 1 - v t * Mx := by linarith
  have hLt_eq : Lt = 1 + v t / (α * (1 + x)) - v t * Lx := by linarith
  rw [hAt_eq, hMt_eq, hLt_eq]
  field_simp [hA, hx1, hα]
  rw [hA_eq]
  field_simp [hx1, hα]
  ring

/-! ### Subsection 3.2.1: Exponentially Decaying Mutation Rate `v(t) = v₀ exp(-α t)` -/

/-- Exponentially decaying mutation velocity `v(t) = v₀ exp(-α t)`. -/
noncomputable def expDecayVelocity (v₀ α t : ℝ) : ℝ := v₀ * Real.exp (-α * t)

@[simp]
lemma expDecayVelocity_apply (v₀ α t : ℝ) :
    expDecayVelocity v₀ α t = v₀ * Real.exp (-α * t) := by unfold expDecayVelocity; rfl

/-- Positivity of `expDecayVelocity v₀ α` when `v₀ > 0`. -/
theorem expDecayVelocity_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (α t : ℝ) :
    0 < expDecayVelocity v₀ α t := mul_pos hv₀ (Real.exp_pos (-α * t))

private lemma continuous_expDecayVelocity (v₀ α : ℝ) :
    Continuous (expDecayVelocity v₀ α) := by unfold expDecayVelocity; fun_prop

/-- Cumulative mutation velocity `V(t) = (v₀ / α) (1 - exp(-α t))` for `v(t) = v₀ exp(-α t)`. -/
theorem cumulativeVelocity_expDecayVelocity {v₀ α t : ℝ} (hα : α ≠ 0) :
    cumulativeVelocity (expDecayVelocity v₀ α) t = (v₀ / α) * (1 - Real.exp (-α * t)) := by
  rw [cumulativeVelocity_def]
  let f : ℝ → ℝ := fun τ ↦ -(v₀ / α) * Real.exp (-α * τ)
  have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt f (expDecayVelocity v₀ α τ) τ := fun τ _ ↦ by
    refine ((hasDerivAt_exp_neg_mul α τ).const_mul (-(v₀ / α))).congr_deriv ?_
    simp only [expDecayVelocity_apply]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    ((continuous_expDecayVelocity v₀ α).intervalIntegrable 0 t)]
  simp only [f, mul_zero, Real.exp_zero]; ring

/-- Inverse cumulative mutation velocity `V⁻¹(s) = -(1 / α) log(1 - (α / v₀) s)` for
`v(t) = v₀ exp(-α t)` on `0 ≤ s < v₀ / α`. -/
theorem inverseCumulativeVelocity_expDecayVelocity {v₀ α s : ℝ}
    (hα : 0 < α) (hv₀ : 0 < v₀) (hs0 : 0 ≤ s) (hs : s < v₀ / α) :
    inverseCumulativeVelocity (expDecayVelocity v₀ α) s =
      -(1 / α) * Real.log (1 - (α / v₀) * s) := by
  have hmul : (α / v₀) * s < 1 := by
    have h1 := mul_lt_mul_of_pos_left hs (div_pos hα hv₀)
    have h2 : (α / v₀) * (v₀ / α) = 1 := by field_simp [hα.ne', hv₀.ne']
    linarith
  have harg_pos : 0 < 1 - (α / v₀) * s := sub_pos.mpr hmul
  have harg_le : 1 - (α / v₀) * s ≤ 1 := by nlinarith [mul_nonneg (div_nonneg hα.le hv₀.le) hs0]
  let t₀ : ℝ := -(1 / α) * Real.log (1 - (α / v₀) * s)
  have ht₀_nonneg : 0 ≤ t₀ :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hα.le))
      (Real.log_nonpos harg_pos.le harg_le)
  have hVt₀ : cumulativeVelocity (expDecayVelocity v₀ α) t₀ = s := by
    rw [cumulativeVelocity_expDecayVelocity hα.ne']
    have hexp_arg : -α * t₀ = Real.log (1 - (α / v₀) * s) := by dsimp [t₀]; field_simp [hα.ne']
    rw [hexp_arg, Real.exp_log harg_pos]; field_simp [hα.ne', hv₀.ne']; ring
  have hmono := strictMonoOn_cumulativeVelocity (continuous_expDecayVelocity v₀ α)
    (fun τ _ ↦ expDecayVelocity_pos hv₀ α τ)
  have hinv := inverseCumulativeVelocity_cumulativeVelocity hmono ht₀_nonneg
  rwa [hVt₀] at hinv

/-- Closed-form characteristic integral `Z(x, t)` in `D₁` for `v(t) = v₀ exp(-α t)` and
`r(x) = δ x / (1 + x)`. -/
noncomputable def expDecayZ (δ v₀ α x t : ℝ) : ℝ :=
  δ * (t - (1 / (1 + x + (v₀ / α) * Real.exp (-α * t))) *
    (t + (1 / α) * Real.log (1 + x) -
      (1 / α) * Real.log (1 + x + (v₀ / α) * (Real.exp (-α * t) - 1))))

lemma expDecayZ_def (δ v₀ α x t : ℝ) :
    expDecayZ δ v₀ α x t = δ * (t - (1 / (1 + x + (v₀ / α) * Real.exp (-α * t))) *
      (t + (1 / α) * Real.log (1 + x) -
        (1 / α) * Real.log (1 + x + (v₀ / α) * (Real.exp (-α * t) - 1)))) := by
  unfold expDecayZ; rfl

@[simp]
lemma expDecayZ_zero (δ v₀ α x : ℝ) : expDecayZ δ v₀ α x 0 = 0 := by simp [expDecayZ]

/-- Closed-form boundary-inflow auxiliary function `μ(x, t)` in `D₂` for `v(t) = v₀ exp(-α t)`
and `r(x) = δ x / (1 + x)`. -/
noncomputable def expDecayMu (δ v₀ α x t : ℝ) : ℝ :=
  δ * (t + (1 / α) * Real.log (Real.exp (-α * t) + (α / v₀) * x)) -
    (δ / (1 + x + (v₀ / α) * Real.exp (-α * t))) *
      (t + (1 / α) * Real.log (Real.exp (-α * t) + (α / v₀) * x) + (1 / α) * Real.log (1 + x))

lemma expDecayMu_def (δ v₀ α x t : ℝ) :
    expDecayMu δ v₀ α x t = δ * (t + (1 / α) * Real.log (Real.exp (-α * t) + (α / v₀) * x)) -
      (δ / (1 + x + (v₀ / α) * Real.exp (-α * t))) *
        (t + (1 / α) * Real.log (Real.exp (-α * t) + (α / v₀) * x) + (1 / α) * Real.log (1 +
          x)) := by
  unfold expDecayMu; rfl

@[simp]
lemma expDecayMu_zero_x (δ v₀ α t : ℝ) (hα : α ≠ 0) :
    expDecayMu δ v₀ α 0 t = 0 := by
  unfold expDecayMu
  simp only [mul_zero, add_zero, Real.log_exp, Real.log_one]
  have hcancel : t + (1 / α) * (-α * t) = 0 := by field_simp; ring
  rw [hcancel]; ring

private lemma integral_monotoneRationalGrowth_exp {δ v₀ α x t a b : ℝ}
    (hα : α ≠ 0) (hab : a ≤ b)
    (hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0)
    (hB : ∀ τ ∈ Icc a b,
      0 < 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * τ)) :
    ∫ τ in a..b,
      monotoneRationalGrowth δ
        (x - (v₀ / α) * (1 - Real.exp (-α * t)) + (v₀ / α) * (1 - Real.exp (-α * τ))) =
      δ * ((b - a) - (1 / (1 + x + (v₀ / α) * Real.exp (-α * t))) * ((b - a) +
        (1 / α) * Real.log
          (1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * b)) -
        (1 / α) * Real.log
          (1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * a)))) := by
  let A : ℝ := 1 + x + (v₀ / α) * Real.exp (-α * t)
  have hA' : A ≠ 0 := hA
  let F : ℝ → ℝ := fun τ ↦
    δ * (τ - (1 / A) * (τ + (1 / α) * Real.log (A - (v₀ / α) * Real.exp (-α * τ))))
  have hf_deriv : ∀ τ ∈ uIcc a b,
      HasDerivAt F (monotoneRationalGrowth δ
        (x - (v₀ / α) * (1 - Real.exp (-α * t)) + (v₀ / α) * (1 - Real.exp (-α * τ)))) τ := by
    intro τ hτ
    rw [uIcc_of_le hab] at hτ
    have hBne : A - (v₀ / α) * Real.exp (-α * τ) ≠ 0 := (hB τ hτ).ne'
    have hB_d : HasDerivAt (fun s ↦ A - (v₀ / α) * Real.exp (-α * s))
        (v₀ * Real.exp (-α * τ)) τ :=
      ((hasDerivAt_const τ A).fun_sub
        ((hasDerivAt_exp_neg_mul α τ).const_mul (v₀ / α))).congr_deriv (by field_simp; ring)
    have hinner : HasDerivAt
        (fun s ↦ s + (1 / α) * Real.log (A - (v₀ / α) * Real.exp (-α * s)))
        (A / (A - (v₀ / α) * Real.exp (-α * τ))) τ := by
      refine ((hasDerivAt_id τ).fun_add ((hB_d.log hBne).const_mul (1 / α))).congr_deriv ?_
      have hmul : (1 / α) * (v₀ * Real.exp (-α * τ) / (A - (v₀ / α) * Real.exp (-α * τ))) =
          ((v₀ / α) * Real.exp (-α * τ)) / (A - (v₀ / α) * Real.exp (-α * τ)) := by ring
      rw [hmul, one_add_div hBne, sub_add_cancel]
    refine (((hasDerivAt_id τ).fun_sub (hinner.const_mul (1 / A))).const_mul δ).congr_deriv ?_
    simp only [monotoneRationalGrowth_apply]
    have hden : 1 + (x - (v₀ / α) * (1 - Real.exp (-α * t)) +
        (v₀ / α) * (1 - Real.exp (-α * τ))) = A - (v₀ / α) * Real.exp (-α * τ) := by
      dsimp [A]; ring
    rw [hden, one_div, div_eq_mul_inv, inv_mul_cancel_left₀ hA', ← one_div, one_sub_div hBne,
      mul_div_assoc]
    dsimp [A]; ring_nf
  have h_cont : ContinuousOn (fun τ ↦ monotoneRationalGrowth δ
      (x - (v₀ / α) * (1 - Real.exp (-α * t)) + (v₀ / α) * (1 - Real.exp (-α * τ))))
      (uIcc a b) := by
    intro τ hτ
    rw [uIcc_of_le hab] at hτ
    have hden : 1 + (x - (v₀ / α) * (1 - Real.exp (-α * t)) +
        (v₀ / α) * (1 - Real.exp (-α * τ))) ≠ 0 := by
      have hBτ := hB τ hτ
      have h1 : 1 + (x - (v₀ / α) * (1 - Real.exp (-α * t)) +
          (v₀ / α) * (1 - Real.exp (-α * τ))) = A - (v₀ / α) * Real.exp (-α * τ) := by
        dsimp [A]; ring
      linarith
    simp only [monotoneRationalGrowth_apply]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv h_cont.intervalIntegrable]
  dsimp [F]; ring

private lemma expDecayZ_eq_integral_general {δ v₀ α x t : ℝ} (hα : α ≠ 0) (ht : 0 ≤ t)
    (hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0)
    (hB : ∀ τ ∈ Icc (0 : ℝ) t,
      0 < 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * τ)) :
    characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expDecayVelocity v₀ α) 1 x t =
      expDecayZ δ v₀ α x t := by
  rw [characteristicZ_def, one_mul]
  have hcongr : (∫ τ in (0 : ℝ)..t, monotoneRationalGrowth δ
      (x - cumulativeVelocity (expDecayVelocity v₀ α) t +
        cumulativeVelocity (expDecayVelocity v₀ α) τ)) =
      ∫ τ in (0 : ℝ)..t, monotoneRationalGrowth δ
        (x - (v₀ / α) * (1 - Real.exp (-α * t)) + (v₀ / α) * (1 - Real.exp (-α * τ))) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [cumulativeVelocity_expDecayVelocity hα, cumulativeVelocity_expDecayVelocity hα]
  rw [hcongr, integral_monotoneRationalGrowth_exp hα ht hA hB]
  have ht' : 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * t) = 1 + x := by ring
  have h0' : 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * 0) =
      1 + x + (v₀ / α) * (Real.exp (-α * t) - 1) := by simp only [mul_zero, Real.exp_zero]; ring
  rw [ht', h0', expDecayZ_def]; ring

private lemma expDecayMu_eq_integral_general {δ v₀ α x t : ℝ} (hα : α ≠ 0) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hxt : x ≤ cumulativeVelocity (expDecayVelocity v₀ α) t)
    (hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0) :
    characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expDecayVelocity v₀ α) 1 x t =
      expDecayMu δ v₀ α x t := by
  have hmono := strictMonoOn_cumulativeVelocity (continuous_expDecayVelocity v₀ α)
    (fun τ _ ↦ expDecayVelocity_pos hv₀ α τ)
  have hs_mem := mem_image_cumulativeVelocity_of_le (continuous_expDecayVelocity v₀ α) ht
    (sub_nonneg.mpr hxt) (sub_le_self _ hx0)
  let y₂ : ℝ := inverseCumulativeVelocity (expDecayVelocity v₀ α)
    (cumulativeVelocity (expDecayVelocity v₀ α) t - x)
  have hy₂_nonneg : 0 ≤ y₂ := inverseCumulativeVelocity_nonneg hs_mem
  have hVy₂ : cumulativeVelocity (expDecayVelocity v₀ α) y₂ =
      cumulativeVelocity (expDecayVelocity v₀ α) t - x :=
    cumulativeVelocity_inverseCumulativeVelocity hs_mem
  have hy₂_le : y₂ ≤ t := (hmono.le_iff_le hy₂_nonneg ht).mp (by linarith [hVy₂])
  rw [cumulativeVelocity_expDecayVelocity hα, cumulativeVelocity_expDecayVelocity hα] at hVy₂
  have hexp_y₂ : Real.exp (-α * y₂) = Real.exp (-α * t) + (α / v₀) * x := by
    have h1 : (v₀ / α) * (Real.exp (-α * y₂) - Real.exp (-α * t)) = x := by linarith
    rw [← h1]; field_simp [hv₀.ne']; ring
  have hy₂_log : y₂ = -(1 / α) * Real.log (Real.exp (-α * t) + (α / v₀) * x) := by
    rw [← hexp_y₂, Real.log_exp]; field_simp
  rw [characteristicMu_def, one_mul]
  change (∫ τ in y₂..t, monotoneRationalGrowth δ
      (x - cumulativeVelocity (expDecayVelocity v₀ α) t +
        cumulativeVelocity (expDecayVelocity v₀ α) τ)) = expDecayMu δ v₀ α x t
  have hcongr : (∫ τ in y₂..t, monotoneRationalGrowth δ
      (x - cumulativeVelocity (expDecayVelocity v₀ α) t +
        cumulativeVelocity (expDecayVelocity v₀ α) τ)) =
      ∫ τ in y₂..t, monotoneRationalGrowth δ
        (x - (v₀ / α) * (1 - Real.exp (-α * t)) + (v₀ / α) * (1 - Real.exp (-α * τ))) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [cumulativeVelocity_expDecayVelocity hα, cumulativeVelocity_expDecayVelocity hα]
  have hB : ∀ τ ∈ Icc y₂ t,
      0 < 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * τ) := fun τ hτ ↦ by
    have hVτ := hmono.monotoneOn hy₂_nonneg (hy₂_nonneg.trans hτ.1) hτ.1
    rw [cumulativeVelocity_expDecayVelocity hα, cumulativeVelocity_expDecayVelocity hα] at hVτ
    linarith
  rw [hcongr, integral_monotoneRationalGrowth_exp hα hy₂_le hA hB]
  have ht' : 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * t) = 1 + x := by ring
  have hy' : 1 + x + (v₀ / α) * Real.exp (-α * t) - (v₀ / α) * Real.exp (-α * y₂) = 1 := by
    rw [hexp_y₂]; field_simp [hv₀.ne']; ring
  rw [ht', hy', Real.log_one, hy₂_log, expDecayMu_def]; ring

/-- Exact evaluation of the characteristic integral for `r(x) = δ x / (1 + x)` and
`v(t) = v₀ exp(-α t)` on `D₁`. -/
theorem expDecayZ_eq_integral {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : (v₀ / α) * (1 - Real.exp (-α * t)) ≤ x) :
    characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expDecayVelocity v₀ α) 1 x t =
      expDecayZ δ v₀ α x t := by
  have hva : 0 < v₀ / α := div_pos hv₀ hα
  refine expDecayZ_eq_integral_general hα.ne' ht (by linarith) fun τ hτ ↦ ?_
  have hmul_le : (v₀ / α) * Real.exp (-α * τ) ≤ v₀ / α :=
    mul_le_of_le_one_right hva.le (Real.exp_le_one_iff.mpr (by nlinarith [hτ.1]))
  linarith

/-- Exact evaluation of the boundary-inflow characteristic integral for `r(x) = δ x / (1 + x)` and
`v(t) = v₀ exp(-α t)` on `D₂`. -/
theorem expDecayMu_eq_integral {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x < (v₀ / α) * (1 - Real.exp (-α * t))) :
    characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expDecayVelocity v₀ α) 1 x t =
      expDecayMu δ v₀ α x t := by
  have hxt : x ≤ cumulativeVelocity (expDecayVelocity v₀ α) t := by
    rw [cumulativeVelocity_expDecayVelocity hα.ne']; exact hx.le
  have hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0 := by
    have h1 : 0 < (v₀ / α) * Real.exp (-α * t) := mul_pos (div_pos hv₀ hα) (Real.exp_pos (-α * t))
    linarith
  exact expDecayMu_eq_integral_general hα.ne' hv₀ ht hx0 hxt hA

/-- `expDecayZ` solves `∂ₜ Z + v₀ exp(-α t) ∂ₓ Z = δ x / (1 + x)` with `Z(x, 0) = 0`. -/
theorem expDecayZ_solves_pde {δ v₀ α x t : ℝ} (hα : α ≠ 0)
    (hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0)
    (hx1 : 0 < 1 + x) (hB : 0 < 1 + x + (v₀ / α) * (Real.exp (-α * t) - 1)) :
    advectionOperator (expDecayVelocity v₀ α) (expDecayZ δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expDecayZ δ v₀ α x 0 = 0 := by
  refine ⟨?_, expDecayZ_zero δ v₀ α x⟩
  let A : ℝ → ℝ → ℝ := fun ξ s ↦ 1 + ξ + (v₀ / α) * Real.exp (-α * s)
  let L : ℝ → ℝ → ℝ := fun ξ s ↦ s + (1 / α) * Real.log (1 + ξ) -
    (1 / α) * Real.log (1 + ξ + (v₀ / α) * (Real.exp (-α * s) - 1))
  have hfn : expDecayZ δ v₀ α = fun ξ s ↦ δ * (s - L ξ s / A ξ s) := by
    ext ξ s; simp only [expDecayZ_def, A, L, div_eq_mul_inv]; ring
  have hE := hasDerivAt_exp_neg_mul α t
  have h1x : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hAt : HasDerivAt (fun s ↦ A x s) (-v₀ * Real.exp (-α * t)) t :=
    ((hE.const_mul (v₀ / α)).const_add (1 + x)).congr_deriv (by field_simp)
  have hAx : HasDerivAt (fun ξ ↦ A ξ t) 1 x := by
    simpa [A] using h1x.add_const ((v₀ / α) * Real.exp (-α * t))
  have hBt : HasDerivAt (fun s ↦ 1 + x + (v₀ / α) * (Real.exp (-α * s) - 1))
      (-v₀ * Real.exp (-α * t)) t :=
    (((hE.sub_const 1).const_mul (v₀ / α)).const_add (1 + x)).congr_deriv (by field_simp)
  have hBx : HasDerivAt (fun ξ ↦ 1 + ξ + (v₀ / α) * (Real.exp (-α * t) - 1)) 1 x := by
    simpa using h1x.add_const ((v₀ / α) * (Real.exp (-α * t) - 1))
  let B := 1 + x + (v₀ / α) * (Real.exp (-α * t) - 1)
  have hB_ne : B ≠ 0 := hB.ne'
  have hx1_ne : 1 + x ≠ 0 := hx1.ne'
  have hLt : HasDerivAt (fun s ↦ L x s) (1 + v₀ * Real.exp (-α * t) / (α * B)) t := by
    refine (((hasDerivAt_id t).add_const ((1 / α) * Real.log (1 + x))).fun_sub
      ((hBt.log hB_ne).const_mul (1 / α))).congr_deriv ?_
    change 1 - (1 / α) * (-v₀ * Real.exp (-α * t) / B) = 1 + v₀ * Real.exp (-α * t) / (α * B)
    field_simp; ring
  have hLx : HasDerivAt (fun ξ ↦ L ξ t) (1 / (α * (1 + x)) - 1 / (α * B)) x := by
    refine ((((h1x.log hx1_ne).const_mul (1 / α)).const_add t).fun_sub
      ((hBx.log hB_ne).const_mul (1 / α))).congr_deriv ?_
    change (1 / α) * (1 / (1 + x)) - (1 / α) * (1 / B) = 1 / (α * (1 + x)) - 1 / (α * B)
    field_simp
  rw [hfn]
  refine advection_quotient_pde hα hx1_ne hA (hasDerivAt_id t) (hasDerivAt_const x t)
    hLt hLx hAt hAx (by dsimp [A]; simp [expDecayVelocity_apply]; ring)
    (by simp [expDecayVelocity_apply]) ?_ (by simp [expDecayVelocity_apply])
  simp only [expDecayVelocity_apply]; field_simp; ring

/-- `expDecayZ` solves `∂ₜ Z + v₀ exp(-α t) ∂ₓ Z = δ x / (1 + x)` on
`openCharacteristicRegion₁`. -/
theorem expDecayZ_solves_pde_on_region₁ {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (hp : (x, t) ∈ openCharacteristicRegion₁ (expDecayVelocity v₀ α)) :
    advectionOperator (expDecayVelocity v₀ α) (expDecayZ δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expDecayZ δ v₀ α x 0 = 0 := by
  rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_expDecayVelocity hα.ne'] at hp
  have hexp_lt : Real.exp (-α * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hp.2])
  have hva : 0 < v₀ / α := div_pos hv₀ hα
  have hx_pos : 0 < x := lt_trans (mul_pos hva (sub_pos.mpr hexp_lt)) hp.1
  have hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0 := by
    have h1 : 0 < (v₀ / α) * Real.exp (-α * t) := mul_pos hva (Real.exp_pos (-α * t))
    linarith
  exact expDecayZ_solves_pde hα.ne' hA (by linarith) (by linarith)

/-- `expDecayMu` solves `∂ₜ μ + v₀ exp(-α t) ∂ₓ μ = δ x / (1 + x)` with `μ(0, t) = 0`. -/
theorem expDecayMu_solves_pde {δ v₀ α x t : ℝ} (hα : α ≠ 0) (hv₀ : 0 < v₀)
    (hC : 0 < Real.exp (-α * t) + (α / v₀) * x) (hx1 : 0 < 1 + x)
    (hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0) :
    advectionOperator (expDecayVelocity v₀ α) (expDecayMu δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expDecayMu δ v₀ α 0 t = 0 := by
  refine ⟨?_, expDecayMu_zero_x δ v₀ α t hα⟩
  let A : ℝ → ℝ → ℝ := fun ξ s ↦ 1 + ξ + (v₀ / α) * Real.exp (-α * s)
  let M : ℝ → ℝ → ℝ := fun ξ s ↦ s + (1 / α) * Real.log (Real.exp (-α * s) + (α / v₀) * ξ)
  let L : ℝ → ℝ → ℝ := fun ξ s ↦ M ξ s + (1 / α) * Real.log (1 + ξ)
  have hfn : expDecayMu δ v₀ α = fun ξ s ↦ δ * (M ξ s - L ξ s / A ξ s) := by
    ext ξ s; simp only [expDecayMu_def, A, M, L, div_eq_mul_inv]; ring
  have hE := hasDerivAt_exp_neg_mul α t
  have h1x : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hAt : HasDerivAt (fun s ↦ A x s) (-v₀ * Real.exp (-α * t)) t :=
    ((hE.const_mul (v₀ / α)).const_add (1 + x)).congr_deriv (by field_simp)
  have hAx : HasDerivAt (fun ξ ↦ A ξ t) 1 x := by
    simpa [A] using h1x.add_const ((v₀ / α) * Real.exp (-α * t))
  have hCt : HasDerivAt (fun s ↦ Real.exp (-α * s) + (α / v₀) * x) (-α * Real.exp (-α * t)) t :=
    hE.add_const ((α / v₀) * x)
  have hCx : HasDerivAt (fun ξ ↦ Real.exp (-α * t) + (α / v₀) * ξ) (α / v₀) x := by
    simpa using ((hasDerivAt_id x).const_mul (α / v₀)).const_add (Real.exp (-α * t))
  let C := Real.exp (-α * t) + (α / v₀) * x
  have hC_ne : C ≠ 0 := hC.ne'
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + x ≠ 0 := hx1.ne'
  have hMt : HasDerivAt (fun s ↦ M x s) (1 - Real.exp (-α * t) / C) t := by
    refine ((hasDerivAt_id t).fun_add ((hCt.log hC_ne).const_mul (1 / α))).congr_deriv ?_
    change 1 + (1 / α) * (-α * Real.exp (-α * t) / C) = 1 - Real.exp (-α * t) / C
    field_simp; ring
  have hMx : HasDerivAt (fun ξ ↦ M ξ t) (1 / (v₀ * C)) x := by
    refine (((hCx.log hC_ne).const_mul (1 / α)).const_add t).congr_deriv ?_
    change (1 / α) * ((α / v₀) / C) = 1 / (v₀ * C)
    field_simp
  have hLt : HasDerivAt (fun s ↦ L x s) (1 - Real.exp (-α * t) / C) t := by
    simpa [L] using hMt.add_const ((1 / α) * Real.log (1 + x))
  have hLx : HasDerivAt (fun ξ ↦ L ξ t) (1 / (v₀ * C) + 1 / (α * (1 + x))) x := by
    refine (hMx.fun_add ((h1x.log hx1_ne).const_mul (1 / α))).congr_deriv ?_
    change 1 / (v₀ * C) + (1 / α) * (1 / (1 + x)) = 1 / (v₀ * C) + 1 / (α * (1 + x))
    field_simp
  rw [hfn]
  refine advection_quotient_pde hα hx1_ne hA hMt hMx hLt hLx hAt hAx
    (by dsimp [A]; simp [expDecayVelocity_apply]; ring) ?_ ?_ (by simp [expDecayVelocity_apply])
  · simp only [expDecayVelocity_apply]; field_simp; ring
  · simp only [expDecayVelocity_apply]; field_simp; ring

/-- `expDecayMu` solves `∂ₜ μ + v₀ exp(-α t) ∂ₓ μ = δ x / (1 + x)` on
`openCharacteristicRegion₂`. -/
theorem expDecayMu_solves_pde_on_region₂ {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (hp : (x, t) ∈ openCharacteristicRegion₂ (expDecayVelocity v₀ α)) :
    advectionOperator (expDecayVelocity v₀ α) (expDecayMu δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expDecayMu δ v₀ α 0 t = 0 := by
  rw [mem_openCharacteristicRegion₂_iff, cumulativeVelocity_expDecayVelocity hα.ne'] at hp
  have hC : 0 < Real.exp (-α * t) + (α / v₀) * x :=
    add_pos (Real.exp_pos (-α * t)) (mul_pos (div_pos hα hv₀) hp.1)
  have hA : 1 + x + (v₀ / α) * Real.exp (-α * t) ≠ 0 := by
    have h1 : 0 < (v₀ / α) * Real.exp (-α * t) := mul_pos (div_pos hv₀ hα) (Real.exp_pos (-α * t))
    linarith [hp.1]
  exact expDecayMu_solves_pde hα.ne' hv₀ hC (by linarith [hp.1]) hA

/-! ### Subsection 3.2.2: Accelerating Exponential Mutation Rate `v(t) = v₀ exp(α t)` -/

/-- Exponentially growing mutation velocity `v(t) = v₀ exp(α t)` via `α ↦ -α`. -/
noncomputable def expGrowthVelocity (v₀ α t : ℝ) : ℝ := expDecayVelocity v₀ (-α) t

lemma expGrowthVelocity_def (v₀ α t : ℝ) :
    expGrowthVelocity v₀ α t = expDecayVelocity v₀ (-α) t := by unfold expGrowthVelocity; rfl

@[simp]
lemma expGrowthVelocity_eq (v₀ α t : ℝ) :
    expGrowthVelocity v₀ α t = v₀ * Real.exp (α * t) := by
  unfold expGrowthVelocity expDecayVelocity; ring_nf

/-- Positivity of `expGrowthVelocity v₀ α` when `v₀ > 0`. -/
theorem expGrowthVelocity_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (α t : ℝ) :
    0 < expGrowthVelocity v₀ α t := expDecayVelocity_pos hv₀ (-α) t

private lemma continuous_expGrowthVelocity (v₀ α : ℝ) :
    Continuous (expGrowthVelocity v₀ α) := continuous_expDecayVelocity v₀ (-α)

/-- Cumulative mutation velocity `V(t) = (v₀ / α) (exp(α t) - 1)` for `v(t) = v₀ exp(α t)`. -/
theorem cumulativeVelocity_expGrowthVelocity {v₀ α t : ℝ} (hα : α ≠ 0) :
    cumulativeVelocity (expGrowthVelocity v₀ α) t = (v₀ / α) * (Real.exp (α * t) - 1) := by
  change cumulativeVelocity (expDecayVelocity v₀ (-α)) t = _
  rw [cumulativeVelocity_expDecayVelocity (neg_ne_zero.mpr hα)]
  simp only [neg_mul, neg_neg, div_neg]; ring

/-- Inverse cumulative mutation velocity `V⁻¹(s) = (1 / α) log(1 + (α / v₀) s)` for
`v(t) = v₀ exp(α t)` on `0 ≤ s`. -/
theorem inverseCumulativeVelocity_expGrowthVelocity {v₀ α s : ℝ}
    (hα : 0 < α) (hv₀ : 0 < v₀) (hs0 : 0 ≤ s) :
    inverseCumulativeVelocity (expGrowthVelocity v₀ α) s =
      (1 / α) * Real.log (1 + (α / v₀) * s) := by
  have harg_ge : 1 ≤ 1 + (α / v₀) * s := by nlinarith [mul_nonneg (div_nonneg hα.le hv₀.le) hs0]
  have harg_pos : 0 < 1 + (α / v₀) * s := by linarith
  let t₀ : ℝ := (1 / α) * Real.log (1 + (α / v₀) * s)
  have ht₀_nonneg : 0 ≤ t₀ := mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg harg_ge)
  have hVt₀ : cumulativeVelocity (expGrowthVelocity v₀ α) t₀ = s := by
    rw [cumulativeVelocity_expGrowthVelocity hα.ne']
    have hexp_arg : α * t₀ = Real.log (1 + (α / v₀) * s) := by dsimp [t₀]; field_simp [hα.ne']
    rw [hexp_arg, Real.exp_log harg_pos]; field_simp [hα.ne', hv₀.ne']; ring
  have hmono := strictMonoOn_cumulativeVelocity (continuous_expGrowthVelocity v₀ α)
    (fun τ _ ↦ expGrowthVelocity_pos hv₀ α τ)
  have hinv := inverseCumulativeVelocity_cumulativeVelocity hmono ht₀_nonneg
  rwa [hVt₀] at hinv

/-- Closed-form characteristic integral `Z(x, t)` in `D₁` for `v(t) = v₀ exp(α t)` (`α ↦ -α`). -/
noncomputable def expGrowthZ (δ v₀ α x t : ℝ) : ℝ := expDecayZ δ v₀ (-α) x t

lemma expGrowthZ_def (δ v₀ α x t : ℝ) :
    expGrowthZ δ v₀ α x t = expDecayZ δ v₀ (-α) x t := by unfold expGrowthZ; rfl

@[simp]
lemma expGrowthZ_zero (δ v₀ α x : ℝ) : expGrowthZ δ v₀ α x 0 = 0 := expDecayZ_zero δ v₀ (-α) x

/-- Closed-form boundary-inflow auxiliary function `μ(x, t)` in `D₂` for `v(t) = v₀ exp(α t)`
(`α ↦ -α`). -/
noncomputable def expGrowthMu (δ v₀ α x t : ℝ) : ℝ := expDecayMu δ v₀ (-α) x t

lemma expGrowthMu_def (δ v₀ α x t : ℝ) :
    expGrowthMu δ v₀ α x t = expDecayMu δ v₀ (-α) x t := by unfold expGrowthMu; rfl

@[simp]
lemma expGrowthMu_zero_x (δ v₀ α t : ℝ) (hα : α ≠ 0) :
    expGrowthMu δ v₀ α 0 t = 0 := expDecayMu_zero_x δ v₀ (-α) t (neg_ne_zero.mpr hα)

/-- Exact evaluation of the characteristic integral for `r(x) = δ x / (1 + x)` and
`v(t) = v₀ exp(α t)` on `D₁` away from `1 + x = (v₀ / α) exp(α t)`. -/
theorem expGrowthZ_eq_integral {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : (v₀ / α) * (Real.exp (α * t) - 1) ≤ x)
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) :
    characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expGrowthVelocity v₀ α) 1 x t =
      expGrowthZ δ v₀ α x t := by
  change characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ)
    (expDecayVelocity v₀ (-α)) 1 x t = expDecayZ δ v₀ (-α) x t
  refine expDecayZ_eq_integral_general (neg_ne_zero.mpr hα.ne') ht
    (by convert hA using 1; simp only [div_neg, neg_mul, neg_neg]; ring) fun τ hτ ↦ ?_
  have hmul : 0 ≤ (v₀ / α) * (Real.exp (α * τ) - 1) :=
    mul_nonneg (div_pos hv₀ hα).le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα.le hτ.1)))
  have hrew : 1 + x + (v₀ / -α) * Real.exp (-(-α) * t) - (v₀ / -α) * Real.exp (-(-α) * τ) =
      1 + (x - (v₀ / α) * (Real.exp (α * t) - 1)) + (v₀ / α) * (Real.exp (α * τ) - 1) := by
    simp only [div_neg, neg_mul, neg_neg]; ring
  linarith

/-- Exact evaluation of the boundary-inflow characteristic integral for `r(x) = δ x / (1 + x)` and
`v(t) = v₀ exp(α t)` on `D₂` away from `1 + x = (v₀ / α) exp(α t)`. -/
theorem expGrowthMu_eq_integral {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x < (v₀ / α) * (Real.exp (α * t) - 1))
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) :
    characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expGrowthVelocity v₀ α) 1 x t =
      expGrowthMu δ v₀ α x t := by
  change characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ)
    (expDecayVelocity v₀ (-α)) 1 x t = expDecayMu δ v₀ (-α) x t
  have hxt : x ≤ cumulativeVelocity (expDecayVelocity v₀ (-α)) t := by
    change x ≤ cumulativeVelocity (expGrowthVelocity v₀ α) t
    rw [cumulativeVelocity_expGrowthVelocity hα.ne']; exact hx.le
  exact expDecayMu_eq_integral_general (neg_ne_zero.mpr hα.ne') hv₀ ht hx0 hxt
    (by convert hA using 1; simp only [div_neg, neg_mul, neg_neg]; ring)

/-- `expGrowthZ` solves `∂ₜ Z + v₀ exp(α t) ∂ₓ Z = δ x / (1 + x)` with `Z(x, 0) = 0`. -/
theorem expGrowthZ_solves_pde {δ v₀ α x t : ℝ} (hα : α ≠ 0)
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) (hx1 : 0 < 1 + x)
    (hB : 0 < 1 + x - (v₀ / α) * (Real.exp (α * t) - 1)) :
    advectionOperator (expGrowthVelocity v₀ α) (expGrowthZ δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expGrowthZ δ v₀ α x 0 = 0 := by
  change advectionOperator (expDecayVelocity v₀ (-α)) (expDecayZ δ v₀ (-α)) x t =
    monotoneRationalGrowth δ x ∧ expDecayZ δ v₀ (-α) x 0 = 0
  exact expDecayZ_solves_pde (neg_ne_zero.mpr hα)
    (by convert hA using 1; simp only [div_neg, neg_mul, neg_neg]; ring) hx1
    (by convert hB using 1; simp only [div_neg, neg_mul, neg_neg]; ring)

/-- `expGrowthZ` solves `∂ₜ Z + v₀ exp(α t) ∂ₓ Z = δ x / (1 + x)` on `openCharacteristicRegion₁`
away from `1 + x = (v₀ / α) exp(α t)`. -/
theorem expGrowthZ_solves_pde_on_region₁ {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (hp : (x, t) ∈ openCharacteristicRegion₁ (expGrowthVelocity v₀ α))
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) :
    advectionOperator (expGrowthVelocity v₀ α) (expGrowthZ δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expGrowthZ δ v₀ α x 0 = 0 := by
  rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_expGrowthVelocity hα.ne'] at hp
  have hx_pos : 0 < x := lt_trans (mul_pos (div_pos hv₀ hα)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hp.2)))) hp.1
  exact expGrowthZ_solves_pde hα.ne' hA (by linarith) (by linarith)

/-- `expGrowthMu` solves `∂ₜ μ + v₀ exp(α t) ∂ₓ μ = δ x / (1 + x)` with `μ(0, t) = 0`. -/
theorem expGrowthMu_solves_pde {δ v₀ α x t : ℝ} (hα : α ≠ 0) (hv₀ : 0 < v₀)
    (hC : 0 < Real.exp (α * t) - (α / v₀) * x) (hx1 : 0 < 1 + x)
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) :
    advectionOperator (expGrowthVelocity v₀ α) (expGrowthMu δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expGrowthMu δ v₀ α 0 t = 0 := by
  change advectionOperator (expDecayVelocity v₀ (-α)) (expDecayMu δ v₀ (-α)) x t =
    monotoneRationalGrowth δ x ∧ expDecayMu δ v₀ (-α) 0 t = 0
  exact expDecayMu_solves_pde (neg_ne_zero.mpr hα) hv₀
    (by convert hC using 1; simp only [neg_mul, neg_neg, neg_div]; ring) hx1
    (by convert hA using 1; simp only [div_neg, neg_mul, neg_neg]; ring)

/-- `expGrowthMu` solves `∂ₜ μ + v₀ exp(α t) ∂ₓ μ = δ x / (1 + x)` on `openCharacteristicRegion₂`
away from `1 + x = (v₀ / α) exp(α t)`. -/
theorem expGrowthMu_solves_pde_on_region₂ {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (hp : (x, t) ∈ openCharacteristicRegion₂ (expGrowthVelocity v₀ α))
    (hA : 1 + x - (v₀ / α) * Real.exp (α * t) ≠ 0) :
    advectionOperator (expGrowthVelocity v₀ α) (expGrowthMu δ v₀ α) x t =
      monotoneRationalGrowth δ x ∧ expGrowthMu δ v₀ α 0 t = 0 := by
  rw [mem_openCharacteristicRegion₂_iff, cumulativeVelocity_expGrowthVelocity hα.ne'] at hp
  have hx_lt : x < (v₀ / α) * Real.exp (α * t) := by linarith [hp.2.1, div_pos hv₀ hα]
  have hmul := mul_lt_mul_of_pos_left hx_lt (div_pos hα hv₀)
  have hcancel : (α / v₀) * ((v₀ / α) * Real.exp (α * t)) = Real.exp (α * t) := by
    field_simp [hα.ne', hv₀.ne']
  exact expGrowthMu_solves_pde hα.ne' hv₀ (by linarith) (by linarith [hp.1]) hA

/-! ### Removable Singularity Along `1 + x = (v₀ / α) exp(α t)` for Exponential Growth -/

private lemma integral_locus_expGrowth {δ v₀ α a b : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (hab : a ≤ b) :
    ∫ τ in a..b, monotoneRationalGrowth δ ((v₀ / α) * Real.exp (α * τ) - 1) =
      δ * ((b - a) + (Real.exp (-α * b) - Real.exp (-α * a)) / v₀) := by
  let F : ℝ → ℝ := fun τ ↦ δ * (τ + Real.exp (-α * τ) / v₀)
  have hf_deriv : ∀ τ ∈ uIcc a b,
      HasDerivAt F (monotoneRationalGrowth δ ((v₀ / α) * Real.exp (α * τ) - 1)) τ := fun τ _ ↦ by
    refine (((hasDerivAt_id τ).fun_add
      ((hasDerivAt_exp_neg_mul α τ).div_const v₀)).const_mul δ).congr_deriv ?_
    simp only [monotoneRationalGrowth_apply]
    have hexp_ne : Real.exp (α * τ) ≠ 0 := (Real.exp_pos (α * τ)).ne'
    have hden : 1 + ((v₀ / α) * Real.exp (α * τ) - 1) = (v₀ / α) * Real.exp (α * τ) := by ring
    rw [hden, exp_neg_mul_eq_inv]; field_simp [hα.ne', hv₀.ne']; ring
  have h_cont : ContinuousOn
      (fun τ ↦ monotoneRationalGrowth δ ((v₀ / α) * Real.exp (α * τ) - 1)) (uIcc a b) := by
    intro τ hτ; rw [uIcc_of_le hab] at hτ
    have hexp_pos : 0 < Real.exp (α * τ) := lt_of_lt_of_le (Real.exp_pos (α * a))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.1 hα.le))
    have hden_ne : 1 + ((v₀ / α) * Real.exp (α * τ) - 1) ≠ 0 := by
      have h1 : 1 + ((v₀ / α) * Real.exp (α * τ) - 1) = (v₀ / α) * Real.exp (α * τ) := by ring
      rw [h1]; exact mul_ne_zero (div_pos hv₀ hα).ne' hexp_pos.ne'
    simp only [monotoneRationalGrowth_apply]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv h_cont.intervalIntegrable]
  dsimp [F]; ring

private lemma integral_expGrowth_at_locus_congr {δ v₀ α a x t : ℝ} (hα : α ≠ 0)
    (hx : x = (v₀ / α) * Real.exp (α * t) - 1) :
    (∫ τ in a..t, monotoneRationalGrowth δ
      (x - cumulativeVelocity (expGrowthVelocity v₀ α) t +
        cumulativeVelocity (expGrowthVelocity v₀ α) τ)) =
      ∫ τ in a..t, monotoneRationalGrowth δ ((v₀ / α) * Real.exp (α * τ) - 1) :=
  intervalIntegral.integral_congr fun τ _ ↦ by
    rw [cumulativeVelocity_expGrowthVelocity hα, cumulativeVelocity_expGrowthVelocity hα, hx]
    ring_nf

/-- Along `1 + x = (v₀ / α) exp(α t)` (in `D₁` when `α < v₀`), `characteristicZ` evaluates to
`δ (t - (1 - exp(-α t)) / v₀)`. -/
theorem characteristicZ_expGrowth_at_locus {δ v₀ α x t : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : x = (v₀ / α) * Real.exp (α * t) - 1) :
    characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expGrowthVelocity v₀ α) 1 x t =
      δ * (t - (1 - Real.exp (-α * t)) / v₀) := by
  rw [characteristicZ_def, one_mul, integral_expGrowth_at_locus_congr hα.ne' hx,
    integral_locus_expGrowth hα hv₀ ht]
  simp only [sub_zero, mul_zero, Real.exp_zero]; ring

/-- Removable-singularity limit of `expGrowthZ` along `1 + x = (v₀ / α) exp(α t)`. -/
theorem tendsto_expGrowthZ_at_locus (δ : ℝ) {v₀ α : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀) (t : ℝ) :
    Tendsto (fun ξ ↦ expGrowthZ δ v₀ α ξ t) (𝓝[≠] ((v₀ / α) * Real.exp (α * t) - 1))
      (𝓝 (δ * (t - (1 - Real.exp (-α * t)) / v₀))) := by
  let x₀ : ℝ := (v₀ / α) * Real.exp (α * t) - 1
  let φ : ℝ → ℝ := fun ξ ↦ t - (1 / α) * Real.log (1 + ξ) +
    (1 / α) * Real.log (1 + ξ - (v₀ / α) * (Real.exp (α * t) - 1))
  have hx₀_1 : 1 + x₀ = (v₀ / α) * Real.exp (α * t) := by dsimp [x₀]; ring
  have hx₀_2 : 1 + x₀ - (v₀ / α) * (Real.exp (α * t) - 1) = v₀ / α := by dsimp [x₀]; ring
  have hφ_x₀ : φ x₀ = 0 := by
    dsimp [φ]; rw [hx₀_2, hx₀_1, Real.log_mul (div_pos hv₀ hα).ne' (Real.exp_pos _).ne',
      Real.log_exp]; field_simp [hα.ne']; ring
  have hφ_deriv : HasDerivAt φ ((1 - Real.exp (-α * t)) / v₀) x₀ := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ) 1 x₀ := by simpa using (hasDerivAt_id x₀).const_add 1
    have h2 : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ - (v₀ / α) * (Real.exp (α * t) - 1)) 1 x₀ := by
      simpa using h1.sub_const ((v₀ / α) * (Real.exp (α * t) - 1))
    have hp1 : 1 + x₀ ≠ 0 := by rw [hx₀_1]; exact (mul_pos (div_pos hv₀ hα) (Real.exp_pos _)).ne'
    have hp2 : 1 + x₀ - (v₀ / α) * (Real.exp (α * t) - 1) ≠ 0 := by
      rw [hx₀_2]; exact (div_pos hv₀ hα).ne'
    refine (((hasDerivAt_const x₀ t).fun_sub ((h1.log hp1).const_mul (1 / α))).fun_add
      ((h2.log hp2).const_mul (1 / α))).congr_deriv ?_
    rw [hx₀_2, hx₀_1, exp_neg_mul_eq_inv]
    have hexp_ne : Real.exp (α * t) ≠ 0 := (Real.exp_pos (α * t)).ne'
    field_simp [hα.ne', hv₀.ne']; ring
  refine ((tendsto_const_nhds.sub (hasDerivAt_iff_tendsto_slope.mp hφ_deriv)).const_mul δ).congr
    fun ξ ↦ ?_
  rw [slope_def_field, hφ_x₀, sub_zero, expGrowthZ_def, expDecayZ_def]
  have hden : 1 + ξ + (v₀ / -α) * Real.exp (-(-α) * t) = ξ - x₀ := by
    dsimp [x₀]; simp only [div_neg, neg_mul, neg_neg]; ring
  have harg : 1 + ξ + (v₀ / -α) * (Real.exp (-(-α) * t) - 1) =
      1 + ξ - (v₀ / α) * (Real.exp (α * t) - 1) := by simp only [div_neg, neg_mul, neg_neg]; ring
  dsimp [φ]; rw [hden, harg]; simp only [div_neg]; ring

/-- Along `1 + x = (v₀ / α) exp(α t)` in `D₂` (when `v₀ < α` and `(v₀ / α) exp(α t) ≥ 1`),
`characteristicMu` evaluates to `δ (t - (1 / α) log(α / v₀) - 1 / α + exp(-α t) / v₀)`. -/
theorem characteristicMu_expGrowth_at_locus {δ v₀ α x t : ℝ}
    (hα : 0 < α) (hv₀ : 0 < v₀) (hx0 : 0 ≤ x)
    (hx_eq : x = (v₀ / α) * Real.exp (α * t) - 1)
    (hx_lt : x < (v₀ / α) * (Real.exp (α * t) - 1)) :
    characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (expGrowthVelocity v₀ α) 1 x t =
      δ * (t - (1 / α) * Real.log (α / v₀) - 1 / α + Real.exp (-α * t) / v₀) := by
  have hva_lt : v₀ / α < 1 := by
    have h1 : (v₀ / α) * Real.exp (α * t) - 1 < (v₀ / α) * Real.exp (α * t) - v₀ / α := by linarith
    linarith
  have hVs : cumulativeVelocity (expGrowthVelocity v₀ α) t - x = 1 - v₀ / α := by
    rw [cumulativeVelocity_expGrowthVelocity hα.ne', hx_eq]; ring
  have hy₂ : inverseCumulativeVelocity (expGrowthVelocity v₀ α) (1 - v₀ / α) =
      (1 / α) * Real.log (α / v₀) := by
    rw [inverseCumulativeVelocity_expGrowthVelocity hα hv₀ (sub_nonneg.mpr hva_lt.le),
      show 1 + (α / v₀) * (1 - v₀ / α) = α / v₀ by field_simp [hα.ne', hv₀.ne']; ring]
  have hy₂_le : (1 / α) * Real.log (α / v₀) ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ (v₀ / α) * Real.exp (α * t) by linarith)
      (div_nonneg hα.le hv₀.le)
    have hcancel : (α / v₀) * ((v₀ / α) * Real.exp (α * t)) = Real.exp (α * t) := by
      field_simp [hα.ne', hv₀.ne']
    rw [mul_one, hcancel] at hmul
    have hdiv := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (div_pos hα hv₀)).mpr hmul)
      (one_div_nonneg.mpr hα.le)
    rwa [← mul_assoc, one_div_mul_cancel hα.ne', one_mul] at hdiv
  rw [characteristicMu_def, one_mul, hVs, hy₂, integral_expGrowth_at_locus_congr hα.ne' hx_eq,
    integral_locus_expGrowth hα hv₀ hy₂_le]
  have hexp_y₂ : Real.exp (-α * ((1 / α) * Real.log (α / v₀))) = v₀ / α := by
    rw [show -α * ((1 / α) * Real.log (α / v₀)) = -Real.log (α / v₀) by field_simp [hα.ne'],
      Real.exp_neg, Real.exp_log (div_pos hα hv₀), inv_div]
  rw [hexp_y₂]; field_simp [hα.ne', hv₀.ne']; ring

/-- Removable-singularity limit of `expGrowthMu` along `1 + x = (v₀ / α) exp(α t)`. -/
theorem tendsto_expGrowthMu_at_locus (δ : ℝ) {v₀ α : ℝ} (hα : 0 < α) (hv₀ : 0 < v₀) (t : ℝ) :
    Tendsto (fun ξ ↦ expGrowthMu δ v₀ α ξ t) (𝓝[≠] ((v₀ / α) * Real.exp (α * t) - 1))
      (𝓝 (δ * (t - (1 / α) * Real.log (α / v₀) - 1 / α + Real.exp (-α * t) / v₀))) := by
  let x₀ : ℝ := (v₀ / α) * Real.exp (α * t) - 1
  let T₁ : ℝ → ℝ := fun ξ ↦ δ * (t - (1 / α) * Real.log (Real.exp (α * t) - (α / v₀) * ξ))
  let ψ : ℝ → ℝ := fun ξ ↦
    t - (1 / α) * Real.log (Real.exp (α * t) - (α / v₀) * ξ) - (1 / α) * Real.log (1 + ξ)
  have hx₀_1 : Real.exp (α * t) - (α / v₀) * x₀ = α / v₀ := by
    dsimp [x₀]; field_simp [hα.ne', hv₀.ne']; ring
  have hx₀_2 : 1 + x₀ = (v₀ / α) * Real.exp (α * t) := by dsimp [x₀]; ring
  have hψ_x₀ : ψ x₀ = 0 := by
    dsimp [ψ]; rw [hx₀_1, hx₀_2, Real.log_mul (div_pos hv₀ hα).ne' (Real.exp_pos _).ne',
      Real.log_exp, ← inv_div α v₀, Real.log_inv]; field_simp [hα.ne']; ring
  have hp1 : Real.exp (α * t) - (α / v₀) * x₀ ≠ 0 := by rw [hx₀_1]; exact (div_pos hα hv₀).ne'
  have hψ_deriv : HasDerivAt ψ (1 / α - Real.exp (-α * t) / v₀) x₀ := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ Real.exp (α * t) - (α / v₀) * ξ) (-(α / v₀)) x₀ := by
      simpa using (hasDerivAt_const x₀ (Real.exp (α * t))).fun_sub
        ((hasDerivAt_id x₀).const_mul (α / v₀))
    have h2 : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ) 1 x₀ := by simpa using (hasDerivAt_id x₀).const_add 1
    have hp2 : 1 + x₀ ≠ 0 := by rw [hx₀_2]; exact (mul_pos (div_pos hv₀ hα) (Real.exp_pos _)).ne'
    refine (((hasDerivAt_const x₀ t).fun_sub ((h1.log hp1).const_mul (1 / α))).fun_sub
      ((h2.log hp2).const_mul (1 / α))).congr_deriv ?_
    rw [hx₀_1, hx₀_2, exp_neg_mul_eq_inv]
    have hexp_ne : Real.exp (α * t) ≠ 0 := (Real.exp_pos (α * t)).ne'
    field_simp [hα.ne', hv₀.ne']; ring
  have hT₁_lim : Tendsto T₁ (𝓝[≠] x₀) (𝓝 (δ * (t - (1 / α) * Real.log (α / v₀)))) := by
    have hT₁_cont : ContinuousAt T₁ x₀ := by unfold T₁; fun_prop (disch := assumption)
    have hval : T₁ x₀ = δ * (t - (1 / α) * Real.log (α / v₀)) := by dsimp [T₁]; rw [hx₀_1]
    rw [← hval]; exact hT₁_cont.continuousWithinAt
  have h_lim : Tendsto (fun ξ ↦ T₁ ξ - δ * slope ψ x₀ ξ) (𝓝[≠] x₀)
      (𝓝 (δ * (t - (1 / α) * Real.log (α / v₀) - 1 / α + Real.exp (-α * t) / v₀))) := by
    convert hT₁_lim.sub ((tendsto_const_nhds (x := δ)).mul
      (hasDerivAt_iff_tendsto_slope.mp hψ_deriv)) using 2; ring
  refine h_lim.congr fun ξ ↦ ?_
  rw [slope_def_field, hψ_x₀, sub_zero, expGrowthMu_def, expDecayMu_def]
  have hden : 1 + ξ + (v₀ / -α) * Real.exp (-(-α) * t) = ξ - x₀ := by
    dsimp [x₀]; simp only [div_neg, neg_mul, neg_neg]; ring
  have harg1 : Real.exp (-(-α) * t) + (-α / v₀) * ξ = Real.exp (α * t) - (α / v₀) * ξ := by
    simp only [neg_mul, neg_neg, neg_div]; ring
  dsimp [T₁, ψ]; rw [hden, harg1]; simp only [div_neg, neg_mul]; ring

end Papers.arxiv_2512_08660
