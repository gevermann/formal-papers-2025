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

public import Papers.arxiv_2512_08660.Model
public import Papers.arxiv_2512_08660.ConstantCapacity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Rational Growth Cases with Constant Mutation Velocity

Explicit closed-form solutions `Z(x, t)` and `μ(x, t)` to the first-order transport equation
`∂ₜ u + v₀ ∂ₓ u = r(x) q` (with `q = 1`) for monotone and non-monotone rational fitness growth
profiles `r(x)` under constant mutation velocity `v(t) = v₀` from Bratus, Yakushkina, and
Posvyanski (`arXiv:2512.08660v1`, Section 3, Subsection 3.1).

## Main declarations

- `Papers.arxiv_2512_08660.monotoneRationalGrowth`,
  `Papers.arxiv_2512_08660.monotoneRationalZ`,
  `Papers.arxiv_2512_08660.monotoneRationalMu`: monotone rational growth `r(x) = δ x / (1 + x)`
  and its closed-form characteristic solutions `Z` in `D₁` and `μ` in `D₂`.
- `Papers.arxiv_2512_08660.monotoneRationalZ_eq_integral`,
  `Papers.arxiv_2512_08660.monotoneRationalMu_eq_integral`,
  `Papers.arxiv_2512_08660.characteristicZ_monotoneRational`,
  `Papers.arxiv_2512_08660.characteristicMu_monotoneRational`,
  `Papers.arxiv_2512_08660.monotoneRationalZ_solves_pde`,
  `Papers.arxiv_2512_08660.monotoneRationalMu_solves_pde`: integral evaluations, connections to
  `characteristicZ` and `characteristicMu`, and PDE verification for monotone rational growth.
- `Papers.arxiv_2512_08660.errata_monotoneRationalGrowth_disproof`,
  `Papers.arxiv_2512_08660.monotoneRationalTypoZ_eq_integral`: formal refutation of the
  missing numerator `x` in `r(x) = δ / (1 + x)` printed at `Bratus2025.tex:230`.
- `Papers.arxiv_2512_08660.nonmonotoneRationalGrowth`,
  `Papers.arxiv_2512_08660.nonmonotoneRationalZ`,
  `Papers.arxiv_2512_08660.nonmonotoneRationalMu`: non-monotone rational growth
  `r(x) = δ₁ x / (1 + δ₂ x²)` and its sign-corrected closed-form solutions `Z` and `μ`.
- `Papers.arxiv_2512_08660.nonmonotoneRationalZ_eq_integral`,
  `Papers.arxiv_2512_08660.nonmonotoneRationalMu_eq_integral`,
  `Papers.arxiv_2512_08660.characteristicZ_nonmonotoneRational`,
  `Papers.arxiv_2512_08660.characteristicMu_nonmonotoneRational`,
  `Papers.arxiv_2512_08660.nonmonotoneRationalZ_solves_pde`,
  `Papers.arxiv_2512_08660.nonmonotoneRationalMu_solves_pde`: integral evaluations, connections to
  `characteristicZ` and `characteristicMu`, and PDE verification for non-monotone rational growth.
- `Papers.arxiv_2512_08660.errata_nonmonotoneSign_disproof`: formal refutation of the inverted
  logarithm sign printed for `Z` and `μ` at `Bratus2025.tex:245-248`.

## Source correspondence

- `Bratus2025.tex:228-237` (Subsection 3.1, monotone growth `r(x) = δ x / (1 + x)`).
- `Bratus2025.tex:239-249` (Subsection 3.1, non-monotone growth `r(x) = δ₁ x / (1 + δ₂ x²)`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

private lemma advectionOperator_eq_of_hasDerivAt {v : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t ut ux : ℝ}
    (ht : HasDerivAt (fun s ↦ u x s) ut t) (hx : HasDerivAt (fun ξ ↦ u ξ t) ux x) :
    advectionOperator v u x t = ut + v t * ux := by
  rw [advectionOperator_def, ht.deriv, hx.deriv]

private lemma advectionOperator_neg (v : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    advectionOperator v (fun ξ s ↦ -u ξ s) x t = -advectionOperator v u x t := by
  simp only [advectionOperator_def]
  change deriv (-(fun s ↦ u x s)) t + v t * deriv (-(fun ξ ↦ u ξ t)) x =
    -(deriv (fun s ↦ u x s) t + v t * deriv (fun ξ ↦ u ξ t) x)
  rw [deriv.neg, deriv.neg]
  ring

private lemma cumulativeVelocity_one_at_one :
    cumulativeVelocity (fun _ ↦ (1 : ℝ)) 1 = 1 := by
  rw [cumulativeVelocity_def, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private lemma cumulativeVelocity_const (v₀ s : ℝ) :
    cumulativeVelocity (fun _ ↦ v₀) s = v₀ * s := by
  rw [cumulativeVelocity_def, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma inverseCumulativeVelocity_const_sub {v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ v₀ * t) :
    inverseCumulativeVelocity (fun _ ↦ v₀) (cumulativeVelocity (fun _ ↦ v₀) t - x) =
      t - x / v₀ := by
  have hV_mono : StrictMonoOn (cumulativeVelocity (fun _ ↦ v₀)) (Ici 0) :=
    strictMonoOn_cumulativeVelocity continuous_const (fun _ _ ↦ hv₀)
  have hVt : cumulativeVelocity (fun _ ↦ v₀) t = v₀ * t := cumulativeVelocity_const v₀ t
  have hxt : x ≤ cumulativeVelocity (fun _ ↦ v₀) t := by linarith
  have hs_mem : cumulativeVelocity (fun _ ↦ v₀) t - x ∈
      cumulativeVelocity (fun _ ↦ v₀) '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le continuous_const ht
      (sub_nonneg.mpr hxt) (sub_le_self _ hx0)
  obtain ⟨τ, hτ, hVτ⟩ := hs_mem
  have hsub_eq : cumulativeVelocity (fun _ ↦ v₀) t - x =
      cumulativeVelocity (fun _ ↦ v₀) (t - x / v₀) := by
    rw [hVt, cumulativeVelocity_const]
    have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
    field_simp
  have hτ_eq : τ = t - x / v₀ := by
    rw [hsub_eq, cumulativeVelocity_const, cumulativeVelocity_const] at hVτ
    exact mul_left_cancel₀ hv₀.ne' hVτ
  rw [← hVτ, inverseCumulativeVelocity_cumulativeVelocity hV_mono hτ, hτ_eq]

/-! ### Subsection 3.1 (a): Monotone Rational Growth with Constant Mutation Velocity -/

/-- Monotone saturating rational fitness growth rate `r(x) = δ x / (1 + x)`. -/
noncomputable def monotoneRationalGrowth (δ x : ℝ) : ℝ :=
  δ * x / (1 + x)

@[simp]
lemma monotoneRationalGrowth_apply (δ x : ℝ) :
    monotoneRationalGrowth δ x = δ * x / (1 + x) := by
  unfold monotoneRationalGrowth; rfl

/-- Closed-form characteristic integral `Z(x, t)` in `D₁` for `r(x) = δ x / (1 + x)` and
constant mutation velocity `v(t) = v₀`. -/
noncomputable def monotoneRationalZ (δ v₀ x t : ℝ) : ℝ :=
  δ * t - (δ / v₀) * Real.log ((1 + x) / (1 + x - v₀ * t))

lemma monotoneRationalZ_def (δ v₀ x t : ℝ) :
    monotoneRationalZ δ v₀ x t =
      δ * t - (δ / v₀) * Real.log ((1 + x) / (1 + x - v₀ * t)) := by
  unfold monotoneRationalZ; rfl

@[simp]
lemma monotoneRationalZ_zero (δ v₀ x : ℝ) :
    monotoneRationalZ δ v₀ x 0 = 0 := by
  unfold monotoneRationalZ
  by_cases hx : 1 + x = 0
  · simp [hx]
  · simp [div_self hx]

/-- Closed-form boundary-inflow auxiliary function `μ(x, t)` in `D₂` for `r(x) = δ x / (1 + x)`
and constant mutation velocity `v(t) = v₀`. -/
noncomputable def monotoneRationalMu (δ v₀ x : ℝ) : ℝ :=
  δ * x / v₀ - (δ / v₀) * Real.log (1 + x)

lemma monotoneRationalMu_def (δ v₀ x : ℝ) :
    monotoneRationalMu δ v₀ x = δ * x / v₀ - (δ / v₀) * Real.log (1 + x) := by
  unfold monotoneRationalMu; rfl

@[simp]
lemma monotoneRationalMu_zero (δ v₀ : ℝ) :
    monotoneRationalMu δ v₀ 0 = 0 := by
  simp [monotoneRationalMu]

private lemma hasDerivAt_monotoneRationalAntideriv {δ v₀ x t τ : ℝ} (hv₀ : 0 < v₀)
    (hpos : 0 < 1 + x - v₀ * t + v₀ * τ) :
    HasDerivAt (fun s ↦ δ * s - (δ / v₀) * Real.log (1 + x - v₀ * t + v₀ * s))
      (monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ)) τ := by
  have h_lin : HasDerivAt (fun s ↦ 1 + x - v₀ * t + v₀ * s) v₀ τ :=
    (((hasDerivAt_id τ).const_mul v₀).const_add (1 + x - v₀ * t)).congr_deriv (by ring)
  have h_log : HasDerivAt (fun s ↦ Real.log (1 + x - v₀ * t + v₀ * s))
      (v₀ / (1 + x - v₀ * t + v₀ * τ)) τ :=
    h_lin.log hpos.ne'
  refine (((hasDerivAt_id τ).const_mul δ).sub (h_log.const_mul (δ / v₀))).congr_deriv ?_
  simp only [monotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hden_ne : 1 + (x - v₀ * t + v₀ * τ) ≠ 0 := by linarith
  have hden_ne' : 1 + x - v₀ * t + v₀ * τ ≠ 0 := hpos.ne'
  field_simp
  ring

/-- Exact evaluation of the characteristic integral for `r(x) = δ x / (1 + x)` and constant
velocity `v₀ > 0` on `D₁ = {(x, t) : x ≥ v₀ t, t ≥ 0}`. -/
theorem monotoneRationalZ_eq_integral {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t ≤ x) :
    ∫ τ in (0 : ℝ)..t, monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ) =
      monotoneRationalZ δ v₀ x t := by
  let f : ℝ → ℝ := fun τ ↦ δ * τ - (δ / v₀) * Real.log (1 + x - v₀ * t + v₀ * τ)
  have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt f (monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by nlinarith [hτ.1]
    exact hasDerivAt_monotoneRationalAntideriv hv₀ hpos
  have h_int : ContinuousOn
      (fun τ ↦ monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ)) (uIcc (0 : ℝ) t) := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by nlinarith [hτ.1]
    have hden_ne : 1 + (x - v₀ * t + v₀ * τ) ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold monotoneRationalGrowth
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv h_int.intervalIntegrable]
  have hx1 : 0 < 1 + x := by nlinarith
  have hx2 : 0 < 1 + x - v₀ * t := by linarith
  simp only [f, mul_zero, add_zero, Real.log_div hx1.ne' hx2.ne', monotoneRationalZ_def]
  have hsub : 1 + x - v₀ * t + v₀ * t = 1 + x := by ring
  rw [hsub]
  ring

/-- Exact evaluation of the boundary-inflow characteristic integral for `r(x) = δ x / (1 + x)`
and constant velocity `v₀ > 0` on `D₂ = {(x, t) : 0 ≤ x ≤ v₀ t}`. -/
theorem monotoneRationalMu_eq_integral {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (hx0 : 0 ≤ x) :
    ∫ τ in (t - x / v₀)..t, monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ) =
      monotoneRationalMu δ v₀ x := by
  have hle : t - x / v₀ ≤ t := sub_le_self t (div_nonneg hx0 hv₀.le)
  let f : ℝ → ℝ := fun τ ↦ δ * τ - (δ / v₀) * Real.log (1 + x - v₀ * t + v₀ * τ)
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hlower : 1 + x - v₀ * t + v₀ * (t - x / v₀) = 1 := by
    field_simp
    ring
  have hf_deriv : ∀ τ ∈ uIcc (t - x / v₀) t,
      HasDerivAt f (monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le hle] at hτ
    have htau : v₀ * (t - x / v₀) ≤ v₀ * τ := mul_le_mul_of_nonneg_left hτ.1 hv₀.le
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by linarith
    exact hasDerivAt_monotoneRationalAntideriv hv₀ hpos
  have h_int : ContinuousOn
      (fun τ ↦ monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ)) (uIcc (t - x / v₀) t) := by
    intro τ hτ
    rw [uIcc_of_le hle] at hτ
    have htau : v₀ * (t - x / v₀) ≤ v₀ * τ := mul_le_mul_of_nonneg_left hτ.1 hv₀.le
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by linarith
    have hden_ne : 1 + (x - v₀ * t + v₀ * τ) ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold monotoneRationalGrowth
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv h_int.intervalIntegrable]
  simp only [f]
  have hupper : 1 + x - v₀ * t + v₀ * t = 1 + x := by ring
  rw [hupper, hlower, Real.log_one, monotoneRationalMu_def]
  ring

/-- Connection between `characteristicZ` (with `q = 1` and constant velocity `v(t) = v₀ > 0`) and
`monotoneRationalZ` on `D₁ = {(x, t) : x ≥ v₀ t, t ≥ 0}`. -/
theorem characteristicZ_monotoneRational {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t ≤ x) :
    characteristicZ (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (fun _ ↦ v₀) 1 x t =
      monotoneRationalZ δ v₀ x t := by
  rw [characteristicZ_def, one_mul]
  let V : ℝ → ℝ := fun _ ↦ v₀
  have hcongr :
      (∫ τ in (0 : ℝ)..t,
        monotoneRationalGrowth δ (x - cumulativeVelocity V t + cumulativeVelocity V τ)) =
      ∫ τ in (0 : ℝ)..t, monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [cumulativeVelocity_const, cumulativeVelocity_const]
  rw [hcongr]
  exact monotoneRationalZ_eq_integral hv₀ ht hx

/-- Connection between `characteristicMu` (with `q = 1` and constant velocity `v(t) = v₀ > 0`) and
`monotoneRationalMu` on `D₂ = {(x, t) : 0 ≤ x ≤ v₀ t, t ≥ 0}`. -/
theorem characteristicMu_monotoneRational {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ v₀ * t) :
    characteristicMu (fun ξ _ ↦ monotoneRationalGrowth δ ξ) (fun _ ↦ v₀) 1 x t =
      monotoneRationalMu δ v₀ x := by
  rw [characteristicMu_def, one_mul, inverseCumulativeVelocity_const_sub hv₀ ht hx0 hx]
  let V : ℝ → ℝ := fun _ ↦ v₀
  have hcongr :
      (∫ τ in (t - x / v₀)..t,
        monotoneRationalGrowth δ (x - cumulativeVelocity V t + cumulativeVelocity V τ)) =
      ∫ τ in (t - x / v₀)..t, monotoneRationalGrowth δ (x - v₀ * t + v₀ * τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [cumulativeVelocity_const, cumulativeVelocity_const]
  rw [hcongr]
  exact monotoneRationalMu_eq_integral hv₀ hx0

private lemma hasDerivAt_monotoneRationalZ_t {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t < x) :
    HasDerivAt (fun s ↦ monotoneRationalZ δ v₀ x s)
      (δ - δ / (1 + x - v₀ * t)) t := by
  have hx1 : 0 < 1 + x := by nlinarith
  have hx2 : 0 < 1 + x - v₀ * t := by linarith
  have h_den : HasDerivAt (fun s ↦ 1 + x - v₀ * s) (-v₀) t :=
    ((hasDerivAt_const t (1 + x)).sub ((hasDerivAt_id t).const_mul v₀)).congr_deriv (by ring)
  have h_quot : HasDerivAt (fun s ↦ (1 + x) / (1 + x - v₀ * s))
      ((0 * (1 + x - v₀ * t) - (1 + x) * (-v₀)) / (1 + x - v₀ * t) ^ 2) t :=
    (hasDerivAt_const t (1 + x)).div h_den hx2.ne'
  have h_qpos : 0 < (1 + x) / (1 + x - v₀ * t) := div_pos hx1 hx2
  have h_log : HasDerivAt (fun s ↦ Real.log ((1 + x) / (1 + x - v₀ * s)))
      (((0 * (1 + x - v₀ * t) - (1 + x) * (-v₀)) / (1 + x - v₀ * t) ^ 2) /
        ((1 + x) / (1 + x - v₀ * t))) t :=
    h_quot.log h_qpos.ne'
  refine (((hasDerivAt_id t).const_mul δ).sub (h_log.const_mul (δ / v₀))).congr_deriv ?_
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + x ≠ 0 := hx1.ne'
  have hx2_ne : 1 + x - v₀ * t ≠ 0 := hx2.ne'
  field_simp
  ring

private lemma hasDerivAt_monotoneRationalZ_x {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t < x) :
    HasDerivAt (fun ξ ↦ monotoneRationalZ δ v₀ ξ t)
      (-(δ / v₀) * (1 / (1 + x) - 1 / (1 + x - v₀ * t))) x := by
  have hx1 : 0 < 1 + x := by nlinarith
  have hx2 : 0 < 1 + x - v₀ * t := by linarith
  have h_num : HasDerivAt (fun ξ ↦ 1 + ξ) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have h_den : HasDerivAt (fun ξ ↦ 1 + ξ - v₀ * t) 1 x :=
    (h_num.sub_const (v₀ * t)).congr_deriv (by ring)
  have h_quot : HasDerivAt (fun ξ ↦ (1 + ξ) / (1 + ξ - v₀ * t))
      ((1 * (1 + x - v₀ * t) - (1 + x) * 1) / (1 + x - v₀ * t) ^ 2) x :=
    h_num.div h_den hx2.ne'
  have h_qpos : 0 < (1 + x) / (1 + x - v₀ * t) := div_pos hx1 hx2
  have h_log : HasDerivAt (fun ξ ↦ Real.log ((1 + ξ) / (1 + ξ - v₀ * t)))
      (((1 * (1 + x - v₀ * t) - (1 + x) * 1) / (1 + x - v₀ * t) ^ 2) /
        ((1 + x) / (1 + x - v₀ * t))) x :=
    h_quot.log h_qpos.ne'
  refine ((hasDerivAt_const x (δ * t)).sub (h_log.const_mul (δ / v₀))).congr_deriv ?_
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + x ≠ 0 := hx1.ne'
  have hx2_ne : 1 + x - v₀ * t ≠ 0 := hx2.ne'
  field_simp
  ring

/-- `monotoneRationalZ` solves the first-order transport PDE `∂ₜ Z + v₀ ∂ₓ Z = δ x / (1 + x)` on
`x > v₀ t ≥ 0` with initial condition `Z(x, 0) = 0`. -/
theorem monotoneRationalZ_solves_pde {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t < x) :
    advectionOperator (fun _ ↦ v₀) (monotoneRationalZ δ v₀) x t =
      monotoneRationalGrowth δ x ∧ monotoneRationalZ δ v₀ x 0 = 0 := by
  refine ⟨?_, monotoneRationalZ_zero δ v₀ x⟩
  rw [advectionOperator_eq_of_hasDerivAt
    (hasDerivAt_monotoneRationalZ_t hv₀ ht hx)
    (hasDerivAt_monotoneRationalZ_x hv₀ ht hx)]
  simp only [monotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + x ≠ 0 := by nlinarith
  have hx2_ne : 1 + x - v₀ * t ≠ 0 := by linarith
  field_simp
  ring

/-- `monotoneRationalMu` solves the first-order transport PDE `∂ₜ μ + v₀ ∂ₓ μ = δ x / (1 + x)` on
`x ≥ 0` with boundary value `μ(0) = 0`. -/
theorem monotoneRationalMu_solves_pde {δ v₀ x t : ℝ} (hv₀ : 0 < v₀) (hx : 0 ≤ x) :
    advectionOperator (fun _ ↦ v₀) (fun ξ _ ↦ monotoneRationalMu δ v₀ ξ) x t =
      monotoneRationalGrowth δ x ∧ monotoneRationalMu δ v₀ 0 = 0 := by
  refine ⟨?_, monotoneRationalMu_zero δ v₀⟩
  have hx1 : 0 < 1 + x := by linarith
  have ht_deriv : HasDerivAt (fun _ : ℝ ↦ monotoneRationalMu δ v₀ x) 0 t :=
    hasDerivAt_const t _
  have h1x : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun ξ : ℝ ↦ Real.log (1 + ξ)) (1 / (1 + x)) x :=
    h1x.log hx1.ne'
  have hx_deriv : HasDerivAt (fun ξ : ℝ ↦ monotoneRationalMu δ v₀ ξ)
      (δ / v₀ - (δ / v₀) * (1 / (1 + x))) x := by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ δ * ξ / v₀) (δ / v₀) x := by
      simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul δ).div_const v₀
    exact hlin.sub (hlog.const_mul (δ / v₀))
  rw [advectionOperator_eq_of_hasDerivAt ht_deriv hx_deriv]
  simp only [monotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + x ≠ 0 := hx1.ne'
  field_simp
  ring

/-- Disproof of the growth-rate formula `r_typo(x) = δ / (1 + x)` printed in Subsection 3.1
(`Bratus2025.tex:230`): at interior points `(2, 1) ∈ D₁°` and `(1/2, 1) ∈ D₂°` with
`δ = v₀ = 1`, `monotoneRationalZ` and `monotoneRationalMu` satisfy the zero boundary/initial
conditions and solve the transport equation for `r(x) = δ x / (1 + x)`, not `δ / (1 + x)`. -/
theorem errata_monotoneRationalGrowth_disproof :
    (((2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₁ (fun _ ↦ 1) ∧
      monotoneRationalZ 1 1 2 0 = 0 ∧
      advectionOperator (fun _ ↦ (1 : ℝ)) (monotoneRationalZ 1 1) 2 1 ≠
        (1 : ℝ) / (1 + 2)) ∧
    (((1 / 2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₂ (fun _ ↦ 1) ∧
      monotoneRationalMu 1 1 0 = 0 ∧
      advectionOperator (fun _ ↦ (1 : ℝ)) (fun ξ _ ↦ monotoneRationalMu 1 1 ξ) (1 / 2) 1 ≠
        (1 : ℝ) / (1 + 1 / 2)) := by
  refine ⟨⟨?_, monotoneRationalZ_zero 1 1 2, ?_⟩,
    ⟨?_, monotoneRationalMu_zero 1 1, ?_⟩⟩
  · rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_one_at_one]
    norm_num
  · rw [(monotoneRationalZ_solves_pde zero_lt_one zero_le_one (by norm_num)).1,
      monotoneRationalGrowth_apply]
    norm_num
  · rw [mem_openCharacteristicRegion₂_iff, cumulativeVelocity_one_at_one]
    norm_num
  · rw [(monotoneRationalMu_solves_pde zero_lt_one (by norm_num)).1,
      monotoneRationalGrowth_apply]
    norm_num

/-- Characteristic integral of the printed rate `r_typo(x) = δ / (1 + x)` (`Bratus2025.tex:230`):
without the numerator factor `x`, the integral yields only `(δ / v₀) log ((1 + x)/(1 + x - v₀ t))`
and lacks the leading `δ t` term of `monotoneRationalZ`. -/
theorem monotoneRationalTypoZ_eq_integral {δ v₀ x t : ℝ} (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) (hx : v₀ * t < 1 + x) :
    ∫ τ in (0 : ℝ)..t, δ / (1 + (x - v₀ * t + v₀ * τ)) =
      (δ / v₀) * Real.log ((1 + x) / (1 + x - v₀ * t)) := by
  let f : ℝ → ℝ := fun τ ↦ (δ / v₀) * Real.log (1 + x - v₀ * t + v₀ * τ)
  have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt f (δ / (1 + (x - v₀ * t + v₀ * τ))) τ := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by nlinarith [hτ.1]
    have h_lin : HasDerivAt (fun s ↦ 1 + x - v₀ * t + v₀ * s) v₀ τ :=
      (((hasDerivAt_id τ).const_mul v₀).const_add (1 + x - v₀ * t)).congr_deriv (by ring)
    refine ((h_lin.log hpos.ne').const_mul (δ / v₀)).congr_deriv ?_
    have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
    have hden_ne : 1 + (x - v₀ * t + v₀ * τ) ≠ 0 := by linarith
    have hden_ne' : 1 + x - v₀ * t + v₀ * τ ≠ 0 := hpos.ne'
    field_simp
    ring
  have h_int : ContinuousOn
      (fun τ ↦ δ / (1 + (x - v₀ * t + v₀ * τ))) (uIcc (0 : ℝ) t) := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hpos : 0 < 1 + x - v₀ * t + v₀ * τ := by nlinarith [hτ.1]
    have hden_ne : 1 + (x - v₀ * t + v₀ * τ) ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv h_int.intervalIntegrable]
  have hx1 : 0 < 1 + x := by nlinarith
  have hx2 : 0 < 1 + x - v₀ * t := by linarith
  simp only [f, mul_zero, add_zero, Real.log_div hx1.ne' hx2.ne']
  have hsub : 1 + x - v₀ * t + v₀ * t = 1 + x := by ring
  rw [hsub]
  ring

/-! ### Subsection 3.1 (b): Non-Monotone Rational Growth with Constant Mutation Velocity -/

/-- Non-monotone rational fitness growth rate `r(x) = δ₁ x / (1 + δ₂ x²)`. -/
noncomputable def nonmonotoneRationalGrowth (δ₁ δ₂ x : ℝ) : ℝ :=
  δ₁ * x / (1 + δ₂ * x ^ 2)

@[simp]
lemma nonmonotoneRationalGrowth_apply (δ₁ δ₂ x : ℝ) :
    nonmonotoneRationalGrowth δ₁ δ₂ x = δ₁ * x / (1 + δ₂ * x ^ 2) := by
  unfold nonmonotoneRationalGrowth; rfl

/-- Closed-form characteristic integral `Z(x, t)` in `D₁` for `r(x) = δ₁ x / (1 + δ₂ x²)` and
constant mutation velocity `v(t) = v₀`. -/
noncomputable def nonmonotoneRationalZ (δ₁ δ₂ v₀ x t : ℝ) : ℝ :=
  (δ₁ / (2 * v₀ * δ₂)) * Real.log ((1 + δ₂ * x ^ 2) / (1 + δ₂ * (x - v₀ * t) ^ 2))

lemma nonmonotoneRationalZ_def (δ₁ δ₂ v₀ x t : ℝ) :
    nonmonotoneRationalZ δ₁ δ₂ v₀ x t =
      (δ₁ / (2 * v₀ * δ₂)) *
        Real.log ((1 + δ₂ * x ^ 2) / (1 + δ₂ * (x - v₀ * t) ^ 2)) := by
  unfold nonmonotoneRationalZ; rfl

@[simp]
lemma nonmonotoneRationalZ_zero (δ₁ δ₂ v₀ x : ℝ) :
    nonmonotoneRationalZ δ₁ δ₂ v₀ x 0 = 0 := by
  unfold nonmonotoneRationalZ
  by_cases hx : 1 + δ₂ * x ^ 2 = 0
  · simp [hx]
  · simp [div_self hx]

/-- Closed-form boundary-inflow auxiliary function `μ(x, t)` in `D₂` for
`r(x) = δ₁ x / (1 + δ₂ x²)` and constant mutation velocity `v(t) = v₀`. -/
noncomputable def nonmonotoneRationalMu (δ₁ δ₂ v₀ x : ℝ) : ℝ :=
  (δ₁ / (2 * v₀ * δ₂)) * Real.log (1 + δ₂ * x ^ 2)

lemma nonmonotoneRationalMu_def (δ₁ δ₂ v₀ x : ℝ) :
    nonmonotoneRationalMu δ₁ δ₂ v₀ x =
      (δ₁ / (2 * v₀ * δ₂)) * Real.log (1 + δ₂ * x ^ 2) := by
  unfold nonmonotoneRationalMu; rfl

@[simp]
lemma nonmonotoneRationalMu_zero (δ₁ δ₂ v₀ : ℝ) :
    nonmonotoneRationalMu δ₁ δ₂ v₀ 0 = 0 := by
  simp [nonmonotoneRationalMu]

private lemma one_add_mul_sq_pos {δ₂ y : ℝ} (hδ₂ : 0 < δ₂) : 0 < 1 + δ₂ * y ^ 2 := by
  have : 0 ≤ δ₂ * y ^ 2 := mul_nonneg hδ₂.le (sq_nonneg y)
  linarith

private lemma hasDerivAt_nonmonotoneRationalAntideriv {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) (τ : ℝ) :
    HasDerivAt
      (fun s ↦ (δ₁ / (2 * v₀ * δ₂)) * Real.log (1 + δ₂ * (x - v₀ * t + v₀ * s) ^ 2))
      (nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ)) τ := by
  have hpos : 0 < 1 + δ₂ * (x - v₀ * t + v₀ * τ) ^ 2 := one_add_mul_sq_pos hδ₂
  have hu : HasDerivAt (fun s ↦ x - v₀ * t + v₀ * s) v₀ τ :=
    (((hasDerivAt_id τ).const_mul v₀).const_add (x - v₀ * t)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s ↦ (x - v₀ * t + v₀ * s) ^ 2)
      (2 * (x - v₀ * t + v₀ * τ) ^ 1 * v₀) τ :=
    hu.pow 2
  have hden : HasDerivAt (fun s ↦ 1 + δ₂ * (x - v₀ * t + v₀ * s) ^ 2)
      (δ₂ * (2 * (x - v₀ * t + v₀ * τ) ^ 1 * v₀)) τ := by
    simpa using (hsq.const_mul δ₂).const_add (1 : ℝ)
  refine ((hden.log hpos.ne').const_mul (δ₁ / (2 * v₀ * δ₂))).congr_deriv ?_
  simp only [nonmonotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hδ₂_ne : δ₂ ≠ 0 := hδ₂.ne'
  have hpos_ne : 1 + δ₂ * (x - v₀ * t + v₀ * τ) ^ 2 ≠ 0 := hpos.ne'
  field_simp

private lemma continuous_nonmonotoneRationalIntegrand (δ₁ δ₂ v₀ x t : ℝ) (hδ₂ : 0 < δ₂) :
    Continuous (fun τ ↦ nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ)) := by
  unfold nonmonotoneRationalGrowth
  have hpos_ne : ∀ τ : ℝ, 1 + δ₂ * (x - v₀ * t + v₀ * τ) ^ 2 ≠ 0 :=
    fun τ ↦ (one_add_mul_sq_pos hδ₂).ne'
  fun_prop (disch := assumption)

/-- Exact evaluation of the characteristic integral for `r(x) = δ₁ x / (1 + δ₂ x²)` and
constant velocity `v₀ > 0`. -/
theorem nonmonotoneRationalZ_eq_integral {δ₁ δ₂ v₀ x t : ℝ} (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    ∫ τ in (0 : ℝ)..t, nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ) =
      nonmonotoneRationalZ δ₁ δ₂ v₀ x t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_nonmonotoneRationalAntideriv hδ₂ hv₀ τ)
    ((continuous_nonmonotoneRationalIntegrand δ₁ δ₂ v₀ x t hδ₂).intervalIntegrable 0 t)]
  have hx1 : 0 < 1 + δ₂ * x ^ 2 := one_add_mul_sq_pos hδ₂
  have hx2 : 0 < 1 + δ₂ * (x - v₀ * t) ^ 2 := one_add_mul_sq_pos hδ₂
  simp only [mul_zero, add_zero, nonmonotoneRationalZ_def, Real.log_div hx1.ne' hx2.ne']
  have hsub : x - v₀ * t + v₀ * t = x := by ring
  rw [hsub]
  ring

/-- Exact evaluation of the boundary-inflow characteristic integral for
`r(x) = δ₁ x / (1 + δ₂ x²)` and constant velocity `v₀ > 0`. -/
theorem nonmonotoneRationalMu_eq_integral {δ₁ δ₂ v₀ x t : ℝ} (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    ∫ τ in (t - x / v₀)..t, nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ) =
      nonmonotoneRationalMu δ₁ δ₂ v₀ x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_nonmonotoneRationalAntideriv hδ₂ hv₀ τ)
    ((continuous_nonmonotoneRationalIntegrand δ₁ δ₂ v₀ x t hδ₂).intervalIntegrable _ _)]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hupper : x - v₀ * t + v₀ * t = x := by ring
  have hlower : x - v₀ * t + v₀ * (t - x / v₀) = 0 := by
    field_simp
    ring
  rw [hupper, hlower]
  simp [nonmonotoneRationalMu_def]

/-- Connection between `characteristicZ` (with `q = 1` and constant velocity `v(t) = v₀ > 0`) and
`nonmonotoneRationalZ` on `D₁`. -/
theorem characteristicZ_nonmonotoneRational {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    characteristicZ (fun ξ _ ↦ nonmonotoneRationalGrowth δ₁ δ₂ ξ) (fun _ ↦ v₀) 1 x t =
      nonmonotoneRationalZ δ₁ δ₂ v₀ x t := by
  rw [characteristicZ_def, one_mul]
  let V : ℝ → ℝ := fun _ ↦ v₀
  have hcongr :
      (∫ τ in (0 : ℝ)..t,
        nonmonotoneRationalGrowth δ₁ δ₂
          (x - cumulativeVelocity V t + cumulativeVelocity V τ)) =
      ∫ τ in (0 : ℝ)..t, nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [cumulativeVelocity_const, cumulativeVelocity_const]
  rw [hcongr]
  exact nonmonotoneRationalZ_eq_integral hδ₂ hv₀

/-- Connection between `characteristicMu` (with `q = 1` and constant velocity `v(t) = v₀ > 0`) and
`nonmonotoneRationalMu` on `D₂ = {(x, t) : 0 ≤ x ≤ v₀ t, t ≥ 0}`. -/
theorem characteristicMu_nonmonotoneRational {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ v₀ * t) :
    characteristicMu (fun ξ _ ↦ nonmonotoneRationalGrowth δ₁ δ₂ ξ) (fun _ ↦ v₀) 1 x t =
      nonmonotoneRationalMu δ₁ δ₂ v₀ x := by
  rw [characteristicMu_def, one_mul, inverseCumulativeVelocity_const_sub hv₀ ht hx0 hx]
  let V : ℝ → ℝ := fun _ ↦ v₀
  have hcongr :
      (∫ τ in (t - x / v₀)..t,
        nonmonotoneRationalGrowth δ₁ δ₂
          (x - cumulativeVelocity V t + cumulativeVelocity V τ)) =
      ∫ τ in (t - x / v₀)..t, nonmonotoneRationalGrowth δ₁ δ₂ (x - v₀ * t + v₀ * τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [cumulativeVelocity_const, cumulativeVelocity_const]
  rw [hcongr]
  exact nonmonotoneRationalMu_eq_integral hδ₂ hv₀

private lemma hasDerivAt_nonmonotoneRationalZ_t {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    HasDerivAt (fun s ↦ nonmonotoneRationalZ δ₁ δ₂ v₀ x s)
      (δ₁ * (x - v₀ * t) / (1 + δ₂ * (x - v₀ * t) ^ 2)) t := by
  have hx1 : 0 < 1 + δ₂ * x ^ 2 := one_add_mul_sq_pos hδ₂
  have hx2 : 0 < 1 + δ₂ * (x - v₀ * t) ^ 2 := one_add_mul_sq_pos hδ₂
  have hu : HasDerivAt (fun s ↦ x - v₀ * s) (-v₀) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v₀)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s ↦ 1 + δ₂ * (x - v₀ * s) ^ 2)
      (δ₂ * (2 * (x - v₀ * t) ^ 1 * (-v₀))) t := by
    simpa using ((hu.pow 2).const_mul δ₂).const_add (1 : ℝ)
  have hquot : HasDerivAt (fun s ↦ (1 + δ₂ * x ^ 2) / (1 + δ₂ * (x - v₀ * s) ^ 2))
      ((0 * (1 + δ₂ * (x - v₀ * t) ^ 2) -
        (1 + δ₂ * x ^ 2) * (δ₂ * (2 * (x - v₀ * t) ^ 1 * (-v₀)))) /
        (1 + δ₂ * (x - v₀ * t) ^ 2) ^ 2) t :=
    (hasDerivAt_const t (1 + δ₂ * x ^ 2)).div hden hx2.ne'
  have hqpos : 0 < (1 + δ₂ * x ^ 2) / (1 + δ₂ * (x - v₀ * t) ^ 2) := div_pos hx1 hx2
  refine ((hquot.log hqpos.ne').const_mul (δ₁ / (2 * v₀ * δ₂))).congr_deriv ?_
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hδ₂_ne : δ₂ ≠ 0 := hδ₂.ne'
  have hx1_ne : 1 + δ₂ * x ^ 2 ≠ 0 := hx1.ne'
  have hx2_ne : 1 + δ₂ * (x - v₀ * t) ^ 2 ≠ 0 := hx2.ne'
  field_simp
  ring

private lemma hasDerivAt_nonmonotoneRationalZ_x {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    HasDerivAt (fun ξ ↦ nonmonotoneRationalZ δ₁ δ₂ v₀ ξ t)
      ((δ₁ / v₀) * (x / (1 + δ₂ * x ^ 2) - (x - v₀ * t) / (1 + δ₂ * (x - v₀ * t) ^ 2))) x := by
  have hx1 : 0 < 1 + δ₂ * x ^ 2 := one_add_mul_sq_pos hδ₂
  have hx2 : 0 < 1 + δ₂ * (x - v₀ * t) ^ 2 := one_add_mul_sq_pos hδ₂
  have hnum : HasDerivAt (fun ξ ↦ 1 + δ₂ * ξ ^ 2) (δ₂ * (2 * x ^ 1 * 1)) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_mul δ₂).const_add (1 : ℝ)
  have hu : HasDerivAt (fun ξ ↦ ξ - v₀ * t) 1 x :=
    ((hasDerivAt_id x).sub_const (v₀ * t)).congr_deriv (by ring)
  have hden : HasDerivAt (fun ξ ↦ 1 + δ₂ * (ξ - v₀ * t) ^ 2)
      (δ₂ * (2 * (x - v₀ * t) ^ 1 * 1)) x := by
    simpa using ((hu.pow 2).const_mul δ₂).const_add (1 : ℝ)
  have hquot : HasDerivAt (fun ξ ↦ (1 + δ₂ * ξ ^ 2) / (1 + δ₂ * (ξ - v₀ * t) ^ 2))
      ((δ₂ * (2 * x ^ 1 * 1) * (1 + δ₂ * (x - v₀ * t) ^ 2) -
        (1 + δ₂ * x ^ 2) * (δ₂ * (2 * (x - v₀ * t) ^ 1 * 1))) /
        (1 + δ₂ * (x - v₀ * t) ^ 2) ^ 2) x :=
    hnum.div hden hx2.ne'
  have hqpos : 0 < (1 + δ₂ * x ^ 2) / (1 + δ₂ * (x - v₀ * t) ^ 2) := div_pos hx1 hx2
  refine ((hquot.log hqpos.ne').const_mul (δ₁ / (2 * v₀ * δ₂))).congr_deriv ?_
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hδ₂_ne : δ₂ ≠ 0 := hδ₂.ne'
  have hx1_ne : 1 + δ₂ * x ^ 2 ≠ 0 := hx1.ne'
  have hx2_ne : 1 + δ₂ * (x - v₀ * t) ^ 2 ≠ 0 := hx2.ne'
  field_simp

/-- `nonmonotoneRationalZ` solves `∂ₜ Z + v₀ ∂ₓ Z = δ₁ x / (1 + δ₂ x²)` with `Z(x, 0) = 0`. -/
theorem nonmonotoneRationalZ_solves_pde {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    advectionOperator (fun _ ↦ v₀) (nonmonotoneRationalZ δ₁ δ₂ v₀) x t =
      nonmonotoneRationalGrowth δ₁ δ₂ x ∧ nonmonotoneRationalZ δ₁ δ₂ v₀ x 0 = 0 := by
  refine ⟨?_, nonmonotoneRationalZ_zero δ₁ δ₂ v₀ x⟩
  rw [advectionOperator_eq_of_hasDerivAt
    (hasDerivAt_nonmonotoneRationalZ_t hδ₂ hv₀)
    (hasDerivAt_nonmonotoneRationalZ_x hδ₂ hv₀)]
  simp only [nonmonotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hx1_ne : 1 + δ₂ * x ^ 2 ≠ 0 := (one_add_mul_sq_pos hδ₂).ne'
  have hx2_ne : 1 + δ₂ * (x - v₀ * t) ^ 2 ≠ 0 := (one_add_mul_sq_pos hδ₂).ne'
  field_simp
  ring

/-- `nonmonotoneRationalMu` solves `∂ₜ μ + v₀ ∂ₓ μ = δ₁ x / (1 + δ₂ x²)` with `μ(0) = 0`. -/
theorem nonmonotoneRationalMu_solves_pde {δ₁ δ₂ v₀ x t : ℝ}
    (hδ₂ : 0 < δ₂) (hv₀ : 0 < v₀) :
    advectionOperator (fun _ ↦ v₀) (fun ξ _ ↦ nonmonotoneRationalMu δ₁ δ₂ v₀ ξ) x t =
      nonmonotoneRationalGrowth δ₁ δ₂ x ∧ nonmonotoneRationalMu δ₁ δ₂ v₀ 0 = 0 := by
  refine ⟨?_, nonmonotoneRationalMu_zero δ₁ δ₂ v₀⟩
  have hx1 : 0 < 1 + δ₂ * x ^ 2 := one_add_mul_sq_pos hδ₂
  have ht_deriv : HasDerivAt (fun _ : ℝ ↦ nonmonotoneRationalMu δ₁ δ₂ v₀ x) 0 t :=
    hasDerivAt_const t _
  have hden : HasDerivAt (fun ξ : ℝ ↦ 1 + δ₂ * ξ ^ 2) (δ₂ * (2 * x ^ 1 * 1)) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_mul δ₂).const_add (1 : ℝ)
  have hx_deriv : HasDerivAt (fun ξ : ℝ ↦ nonmonotoneRationalMu δ₁ δ₂ v₀ ξ)
      ((δ₁ / (2 * v₀ * δ₂)) * ((δ₂ * (2 * x ^ 1 * 1)) / (1 + δ₂ * x ^ 2))) x :=
    (hden.log hx1.ne').const_mul (δ₁ / (2 * v₀ * δ₂))
  rw [advectionOperator_eq_of_hasDerivAt ht_deriv hx_deriv]
  simp only [nonmonotoneRationalGrowth_apply]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  have hδ₂_ne : δ₂ ≠ 0 := hδ₂.ne'
  have hx1_ne : 1 + δ₂ * x ^ 2 ≠ 0 := hx1.ne'
  field_simp
  ring

/-- Disproof of the sign-inverted logarithm formulas printed in Subsection 3.1
(`Bratus2025.tex:245-248`): both `Z_paper` and `μ_paper` solve the transport equation with
`-r(x)` instead of `+r(x)`, failing at the interior points `(2, 1) ∈ D₁°` and
`(1/2, 1) ∈ D₂°` for `(δ₁, δ₂, v₀) = (1, 1, 1)`. -/
theorem errata_nonmonotoneSign_disproof :
    let Z_paper : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun δ₁ δ₂ v₀ x t ↦
      (δ₁ / (2 * v₀ * δ₂)) * Real.log ((1 + δ₂ * (x - v₀ * t) ^ 2) / (1 + δ₂ * x ^ 2))
    let μ_paper : ℝ → ℝ → ℝ → ℝ → ℝ := fun δ₁ δ₂ v₀ x ↦
      -(δ₁ / (2 * v₀ * δ₂)) * Real.log (1 + δ₂ * x ^ 2)
    (∀ {δ₁ δ₂ v₀ x t : ℝ}, 0 < δ₂ → 0 < v₀ →
      advectionOperator (fun _ ↦ v₀) (Z_paper δ₁ δ₂ v₀) x t =
        -nonmonotoneRationalGrowth δ₁ δ₂ x) ∧
    (∀ {δ₁ δ₂ v₀ x t : ℝ}, 0 < δ₂ → 0 < v₀ →
      advectionOperator (fun _ ↦ v₀) (fun ξ _ ↦ μ_paper δ₁ δ₂ v₀ ξ) x t =
        -nonmonotoneRationalGrowth δ₁ δ₂ x) ∧
    (((2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₁ (fun _ ↦ 1) ∧
      Z_paper 1 1 1 2 0 = 0 ∧
      advectionOperator (fun _ ↦ (1 : ℝ)) (Z_paper 1 1 1) 2 1 ≠
        nonmonotoneRationalGrowth 1 1 2) ∧
    (((1 / 2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₂ (fun _ ↦ 1) ∧
      μ_paper 1 1 1 0 = 0 ∧
      advectionOperator (fun _ ↦ (1 : ℝ)) (fun ξ _ ↦ μ_paper 1 1 1 ξ) (1 / 2) 1 ≠
        nonmonotoneRationalGrowth 1 1 (1 / 2)) := by
  intro Z_paper μ_paper
  have hZ_neg : ∀ {δ₁ δ₂ v₀ : ℝ}, 0 < δ₂ → 0 < v₀ →
      Z_paper δ₁ δ₂ v₀ = fun ξ s ↦ -nonmonotoneRationalZ δ₁ δ₂ v₀ ξ s := by
    intro δ₁ δ₂ v₀ hδ₂ hv₀
    ext ξ s
    have hx1 : 0 < 1 + δ₂ * ξ ^ 2 := one_add_mul_sq_pos hδ₂
    have hx2 : 0 < 1 + δ₂ * (ξ - v₀ * s) ^ 2 := one_add_mul_sq_pos hδ₂
    dsimp only [Z_paper, nonmonotoneRationalZ]
    rw [Real.log_div hx2.ne' hx1.ne', Real.log_div hx1.ne' hx2.ne']
    ring
  have hμ_neg : ∀ δ₁ δ₂ v₀ : ℝ,
      (fun ξ (_ : ℝ) ↦ μ_paper δ₁ δ₂ v₀ ξ) =
        fun ξ (_ : ℝ) ↦ -nonmonotoneRationalMu δ₁ δ₂ v₀ ξ := by
    intro δ₁ δ₂ v₀
    ext ξ s
    dsimp only [μ_paper, nonmonotoneRationalMu]
    ring
  have hZ_pde : ∀ {δ₁ δ₂ v₀ x t : ℝ}, 0 < δ₂ → 0 < v₀ →
      advectionOperator (fun _ ↦ v₀) (Z_paper δ₁ δ₂ v₀) x t =
        -nonmonotoneRationalGrowth δ₁ δ₂ x := by
    intro δ₁ δ₂ v₀ x t hδ₂ hv₀
    rw [hZ_neg hδ₂ hv₀, advectionOperator_neg,
      (nonmonotoneRationalZ_solves_pde hδ₂ hv₀).1]
  have hμ_pde : ∀ {δ₁ δ₂ v₀ x t : ℝ}, 0 < δ₂ → 0 < v₀ →
      advectionOperator (fun _ ↦ v₀) (fun ξ _ ↦ μ_paper δ₁ δ₂ v₀ ξ) x t =
        -nonmonotoneRationalGrowth δ₁ δ₂ x := by
    intro δ₁ δ₂ v₀ x t hδ₂ hv₀
    rw [hμ_neg, advectionOperator_neg,
      (nonmonotoneRationalMu_solves_pde hδ₂ hv₀).1]
  refine ⟨hZ_pde, hμ_pde, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_one_at_one]
    norm_num
  · dsimp only [Z_paper]
    norm_num
  · rw [hZ_pde zero_lt_one zero_lt_one, nonmonotoneRationalGrowth_apply]
    norm_num
  · rw [mem_openCharacteristicRegion₂_iff, cumulativeVelocity_one_at_one]
    norm_num
  · dsimp only [μ_paper]
    norm_num
  · rw [hμ_pde zero_lt_one zero_lt_one, nonmonotoneRationalGrowth_apply]
    norm_num

end Papers.arxiv_2512_08660
