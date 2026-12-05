module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.PredatorPreyMoments
public import Papers.arxiv_2501_07379.PredatorPreySteps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.KPPLemma
import Papers.arxiv_2501_07379.MomentEquations
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Predator-Prey Effective Fitness Gradient, Limiting Trait ODE, and KPP Tracking

This module formalizes the autonomous limiting trait ODE and Steps 2 and 4 of the reduced
predator-prey asymptotic moment closure proof in `arXiv:2501.07379` (*Eco-evolutionary dynamics of
trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under
standard Lean axioms.

## Main definitions and results

* `predatorPreyEffGrad`, `predatorPreyEffGrad_eq`, `predatorPreyEffGrad_eq_zero_at`,
  `sub_mul_predatorPreyEffGrad_sub_ge`, `lipschitzOnWith_predatorPreyEffGrad`: effective
  autonomous fitness gradient `Φ`, vanishing at `x_star`, strong monotonicity, and local Lipschitz
  regularity.
* `predatorPreyMean_sub_le_of_rem`, `predatorPreyMean_sub_x_star_le`,
  `exists_predatorPreyLimitingTrait`: perturbed mean-trait comparison, global well-posedness,
  and exponential convergence of the limiting ODE `Z₀`.
* `popSize_sub_preyEquil_le_of_approx`, `predatorPreyOptTrait`,
  `popSize_sub_preyEquil_meanTrait_le`, `abs_deriv_popSize_predatorPrey_le`,
  `abs_deriv_predatorPreyOptTrait_le`, `integral_abs_deriv_predatorPreyOptTrait_mul_exp_le`:
  Step 2/4 fast-timescale KPP tracking around `I_fn`, time-derivative bounds for `ρ₁` and `X_ε`,
  and verification of the `(H7)` drift integral.

## Source correspondence

* Predator-prey Steps 2 and 4: `AsymptoticMomentClosurePredatorPrey.tex` lines 900–980.
* Limiting autonomous mean-trait ODE: `AsymptoticMomentClosurePredatorPrey.tex` lines 333–426.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Metric Set
open scoped NNReal

/-! ### 3. Effective Fitness Gradient, Limiting Trait ODE `Z₀`, and KPP Population Tracking -/

/-- Effective autonomous fitness gradient
`Φ(x) = (∂ₓ F(x, I_fn x, f x) - δ'(x)) * I_fn x`. -/
noncomputable def predatorPreyEffGrad (f δ I_fn : ℝ → ℝ) (h x : ℝ) : ℝ :=
  deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x

/-- Unapplied definitional equality for `predatorPreyEffGrad`. -/
theorem predatorPreyEffGrad_def :
    predatorPreyEffGrad = fun f δ I_fn h x ↦
      deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x := by
  rfl

/-- Pointwise evaluation of `predatorPreyEffGrad`. -/
@[simp]
theorem predatorPreyEffGrad_apply (f δ I_fn : ℝ → ℝ) (h x : ℝ) :
    predatorPreyEffGrad f δ I_fn h x =
      deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x := by
  rfl

private lemma deriv_predationSubDelta' {f δ : ℝ → ℝ} {h I C y : ℝ}
    (hf1 : DifferentiableAt ℝ f y) (hδ1 : DifferentiableAt ℝ δ y) :
    deriv (fun z ↦ predationFactor f h z I C - δ z) y =
      (C / (1 + h * C * I) ^ 2) * deriv f y - deriv δ y := by
  have hd := ((hf1.hasDerivAt.mul_const C).div_const ((1 + h * C * I) ^ 2)).sub hδ1.hasDerivAt
  exact ((hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [Pi.sub_apply]; rw [predationFactor_apply])).congr_deriv (by ring)).deriv

/-- Explicit derivative formula for `predatorPreyEffGrad` when `f` and `δ` are differentiable. -/
theorem predatorPreyEffGrad_eq {f δ I_fn : ℝ → ℝ} {h x : ℝ}
    (hf1 : DifferentiableAt ℝ f x) (hδ1 : DifferentiableAt ℝ δ x) :
    predatorPreyEffGrad f δ I_fn h x =
      ((f x / (1 + h * f x * I_fn x) ^ 2) * deriv f x - deriv δ x) * I_fn x := by
  rw [predatorPreyEffGrad_apply, deriv_predationSubDelta' hf1 hδ1]

/-- Vanishing of `predatorPreyEffGrad` at the evolutionary equilibrium `x_star`. -/
theorem predatorPreyEffGrad_eq_zero_at {r₁ κ₁ h x_star L₁ G_star I_L I_U : ℝ}
    {f δ I_fn : ℝ → ℝ}
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn) :
    predatorPreyEffGrad f δ I_fn h x_star = 0 := by
  rw [predatorPreyEffGrad_apply, (hasPredatorPreyEquilibrium_iff.mp heq).2.2.2.2.2.2, zero_mul]

/-- Strong monotonicity `A_Φ * (x - y) ^ 2 ≤ (x - y) * (Φ x - Φ y)` on
`(x_star - L₁, x_star + L₁)` from `HasPredatorPreyConvexity`. -/
theorem sub_mul_predatorPreyEffGrad_sub_ge {h x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    {x y : ℝ} (hx : x ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hy : y ∈ Ioo (x_star - L₁) (x_star + L₁)) :
    A_Φ * (x - y) ^ 2 ≤
      (x - y) * (predatorPreyEffGrad f δ I_fn h x - predatorPreyEffGrad f δ I_fn h y) := by
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨_, _, _, _, _, _, _, hmono⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hm := mul_le_mul_of_nonneg_left (hmono x hx y hy hlt.le) (sub_nonneg.mpr hlt.le)
    simp only [← predatorPreyEffGrad_apply] at hm; nlinarith
  · simp
  · have hm := mul_le_mul_of_nonneg_left (hmono y hy x hx hgt.le) (sub_nonneg.mpr hgt.le)
    simp only [← predatorPreyEffGrad_apply] at hm; nlinarith

/-- Local Lipschitz continuity of `predatorPreyEffGrad f δ I_fn h` on `(x_star - L₁, x_star + L₁)`.
-/
theorem lipschitzOnWith_predatorPreyEffGrad
    {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U : ℝ} {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn) :
    ∃ K_Φ : ℝ≥0, LipschitzOnWith K_Φ (predatorPreyEffGrad f δ I_fn h)
      (Ioo (x_star - L₁) (x_star + L₁)) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, _, hIL, hIU, _, hbranch, _⟩
  obtain ⟨F_max, hF, F'_max, hF', _, _, Δ'_max, hΔ', hbd1⟩ :=
    exists_rateReg_bounds_on_Icc hreg hL₁
  have hne : (Icc (x_star - L₁) (x_star + L₁)).Nonempty := ⟨x_star, by linarith, by linarith⟩
  obtain ⟨z₁, _, hz₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hf3.continuous_iteratedDeriv 2 (by norm_num)).abs.continuousOn
  obtain ⟨z₂, _, hz₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hδ3.continuous_iteratedDeriv 2 (by norm_num)).abs.continuousOn
  let F''_max := |iteratedDeriv 2 f z₁|; let Δ''_max := |iteratedDeriv 2 δ z₂|
  obtain ⟨K_I, hK_I⟩ := lipschitzOnWith_preyEquil hreg heq
  have hIU_pos : 0 < I_U := lt_trans hIL hIU
  let K_q : ℝ := F'_max + 2 * F_max * h * (F_max * (K_I : ℝ) + I_U * F'_max)
  let K_g : ℝ := F_max * F''_max + K_q * F'_max + Δ''_max
  let K_Φ_r : ℝ := (F_max * F'_max + Δ'_max) * (K_I : ℝ) + K_g * I_U
  refine ⟨⟨K_Φ_r, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change |predatorPreyEffGrad f δ I_fn h x - predatorPreyEffGrad f δ I_fn h y| ≤
    K_Φ_r * |x - y|
  have hf1 : Differentiable ℝ f := hf3.differentiable (by simp)
  have hδ1 : Differentiable ℝ δ := hδ3.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf3.differentiable_iteratedDeriv 1 (by norm_num)
  have hδ2 : Differentiable ℝ (deriv δ) := by
    simpa [iteratedDeriv_one] using hδ3.differentiable_iteratedDeriv 1 (by norm_num)
  have hlip_of : ∀ {φ : ℝ → ℝ} {M : ℝ}, Differentiable ℝ φ →
      (∀ z ∈ Icc (x_star - L₁) (x_star + L₁), |deriv φ z| ≤ M) → |φ x - φ y| ≤ M * |x - y| :=
    fun hφ hM ↦ by
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        (convex_Icc (x_star - L₁) (x_star + L₁)).norm_image_sub_le_of_norm_deriv_le
          (fun z _ ↦ hφ z) (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM z hz)
          ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
  have hd2_eq : ∀ {φ : ℝ → ℝ} (z : ℝ), deriv (deriv φ) z = iteratedDeriv 2 φ z := fun _ ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfx_lip : |f x - f y| ≤ F'_max * |x - y| := hlip_of hf1 fun z hz ↦ (hbd1 z hz).2.1
  have hdf_lip : |deriv f x - deriv f y| ≤ F''_max * |x - y| :=
    hlip_of hf2 fun z hz ↦ (hd2_eq z).symm ▸ hz₁ hz
  have hdδ_lip : |deriv δ x - deriv δ y| ≤ Δ''_max * |x - y| :=
    hlip_of hδ2 fun z hz ↦ (hd2_eq z).symm ▸ hz₂ hz
  have hI_lip : |I_fn x - I_fn y| ≤ (K_I : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hK_I.dist_le_mul x hx y hy
  have hbx := hbd1 x ⟨hx.1.le, hx.2.le⟩; have hby := hbd1 y ⟨hy.1.le, hy.2.le⟩
  have hIx := hbranch x hx; have hIy := hbranch y hy
  have hIx_nn : 0 ≤ I_fn x := (lt_trans hIL hIx.1).le
  have hIy_nn : 0 ≤ I_fn y := (lt_trans hIL hIy.1).le
  have hfx : f x ≤ F_max := by simpa [abs_of_nonneg (hf_nn x)] using hbx.1
  have hfy : f y ≤ F_max := by simpa [abs_of_nonneg (hf_nn y)] using hby.1
  let D := fun z ↦ 1 + h * f z * I_fn z
  have hDx : 1 ≤ D x := by dsimp [D]; have := mul_nonneg (mul_nonneg hh (hf_nn x)) hIx_nn; linarith
  have hDy : 1 ≤ D y := by dsimp [D]; have := mul_nonneg (mul_nonneg hh (hf_nn y)) hIy_nn; linarith
  have hD_lip : |D x - D y| ≤ h * (F_max * (K_I : ℝ) + I_U * F'_max) * |x - y| := by
    have heq : D x - D y = h * (f x * (I_fn x - I_fn y) + (f x - f y) * I_fn y) := by
      dsimp [D]; ring
    rw [heq, abs_mul, abs_of_nonneg hh]
    have htri : |f x * (I_fn x - I_fn y) + (f x - f y) * I_fn y| ≤
        (F_max * (K_I : ℝ) + I_U * F'_max) * |x - y| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg hIy_nn]
      exact (add_le_add (mul_le_mul hfx hI_lip (abs_nonneg _) hF)
        (mul_le_mul hfx_lip hIy.2.1.le hIy_nn (by positivity))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left htri hh).trans_eq (by ring)
  let q := fun z ↦ f z / D z ^ 2
  have hqx_bd : |q x| ≤ F_max := by
    dsimp [q]; rw [abs_div, abs_of_nonneg (hf_nn x), abs_of_nonneg (sq_nonneg _)]
    exact (div_le_self (hf_nn x) (by nlinarith)).trans hfx
  have hq_lip : |q x - q y| ≤ K_q * |x - y| := by
    have hDx0 : 0 < D x := by linarith
    have hDy0 : 0 < D y := by linarith
    have heq : q x - q y = (f x - f y) / D x ^ 2 + f y * ((D y + D x) / (D x ^ 2 * D y ^ 2)) *
        (D y - D x) := by dsimp [q]; field_simp; ring
    have ht1 : |(f x - f y) / D x ^ 2| ≤ F'_max * |x - y| := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (D x))]
      exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hfx_lip
    have ht2 : |f y * ((D y + D x) / (D x ^ 2 * D y ^ 2)) * (D y - D x)| ≤
        (2 * F_max * h * (F_max * (K_I : ℝ) + I_U * F'_max)) * |x - y| := by
      have hfd_nn : 0 ≤ (D y + D x) / (D x ^ 2 * D y ^ 2) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg hfd_nn, abs_sub_comm (D y), abs_of_nonneg (hf_nn y)]
      have hfrac : (D y + D x) / (D x ^ 2 * D y ^ 2) ≤ 2 := by
        have hx1 : (1 : ℝ) ≤ D x ^ 2 := one_le_pow₀ hDx
        have hy1 : (1 : ℝ) ≤ D y ^ 2 := one_le_pow₀ hDy
        have hdx : D x ≤ D x ^ 2 := le_self_pow₀ hDx (by norm_num)
        have hdy : D y ≤ D y ^ 2 := le_self_pow₀ hDy (by norm_num)
        have h1 : D x ≤ D x ^ 2 * D y ^ 2 := hdx.trans (le_mul_of_one_le_right (by positivity) hy1)
        have h2 : D y ≤ D x ^ 2 * D y ^ 2 := hdy.trans (le_mul_of_one_le_left (by positivity) hx1)
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact (mul_le_mul (mul_le_mul hfy hfrac hfd_nn hF) hD_lip (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (heq ▸ abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [K_q]; ring))
  let g := fun z ↦ q z * deriv f z - deriv δ z
  have hgx_bd : |g x| ≤ F_max * F'_max + Δ'_max := (abs_sub _ _).trans (by
    rw [abs_mul]; exact add_le_add (mul_le_mul hqx_bd hbx.2.1 (abs_nonneg _) hF) hbx.2.2.2)
  have hg_lip : |g x - g y| ≤ K_g * |x - y| := by
    have heq : g x - g y = q x * (deriv f x - deriv f y) + (q x - q y) * deriv f y -
        (deriv δ x - deriv δ y) := by dsimp [g]; ring
    have hadd : |q x * (deriv f x - deriv f y) + (q x - q y) * deriv f y| ≤
        F_max * (F''_max * |x - y|) + K_q * |x - y| * F'_max := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hqx_bd hdf_lip (abs_nonneg _) hF)
        (mul_le_mul hq_lip hby.2.1 (abs_nonneg _) (by positivity))
    calc |g x - g y|
        = |q x * (deriv f x - deriv f y) + (q x - q y) * deriv f y -
            (deriv δ x - deriv δ y)| := by rw [heq]
      _ ≤ |q x * (deriv f x - deriv f y) + (q x - q y) * deriv f y| +
            |deriv δ x - deriv δ y| := abs_sub _ _
      _ ≤ (F_max * (F''_max * |x - y|) + K_q * |x - y| * F'_max) +
            Δ''_max * |x - y| := add_le_add hadd hdδ_lip
      _ = K_g * |x - y| := by dsimp [K_g]; ring
  rw [predatorPreyEffGrad_eq (hf1 x) (hδ1 x), predatorPreyEffGrad_eq (hf1 y) (hδ1 y)]
  change |g x * I_fn x - g y * I_fn y| ≤ K_Φ_r * |x - y|
  rw [show g x * I_fn x - g y * I_fn y = g x * (I_fn x - I_fn y) + (g x - g y) * I_fn y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hIy_nn]
  exact (add_le_add (mul_le_mul hgx_bd hI_lip (abs_nonneg _) (by positivity))
    (mul_le_mul hg_lip hIy.2.1.le hIy_nn (by positivity))).trans_eq (by dsimp [K_Φ_r]; ring)

/-- Perturbed comparison bound for solutions `Z₁, Z₂` of
`Zᵢ'(t) = -predatorPreyEffGrad f δ I_fn h (Zᵢ t) + remᵢ(t)` inside `(x_star - L₁, x_star + L₁)`.
-/
theorem predatorPreyMean_sub_le_of_rem {T h x_star L₁ L₂ L₃ A₀ A_Φ E_rem : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} {Z₁ Z₂ rem₁ rem₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hE : 0 ≤ E_rem)
    (hZ₁ : ContinuousOn Z₁ (Icc 0 T)) (hZ₂ : ContinuousOn Z₂ (Icc 0 T))
    (hZ₁_mem : ∀ t ∈ Icc 0 T, Z₁ t ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hZ₂_mem : ∀ t ∈ Icc 0 T, Z₂ t ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hZ₁_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z₁ (-predatorPreyEffGrad f δ I_fn h (Z₁ t) + rem₁ t)
      (Ici 0) t)
    (hZ₂_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z₂ (-predatorPreyEffGrad f δ I_fn h (Z₂ t) + rem₂ t)
      (Ici 0) t)
    (hrem : ∀ t ∈ Ico 0 T, |rem₁ t - rem₂ t| ≤ E_rem)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |Z₁ t - Z₂ t| ≤
      |Z₁ 0 - Z₂ 0| * Real.exp (-A_Φ * t) + (E_rem / A_Φ) * (1 - Real.exp (-A_Φ * t)) := by
  have hA_pos : 0 < A_Φ := (hasPredatorPreyConvexity_iff.mp hconv).2.2.2.2.1
  let D : ℝ → ℝ := fun s ↦ Z₁ s - Z₂ s
  let RHS : ℝ := |D 0| * Real.exp (-A_Φ * t) + (E_rem / A_Φ) * (1 - Real.exp (-A_Φ * t))
  have hsmooth : ∀ ζ > 0, Real.sqrt (D t ^ 2 + ζ ^ 2) ≤ RHS + ζ := fun ζ hζ ↦ by
    let v : ℝ → ℝ := fun s ↦ Real.sqrt (D s ^ 2 + ζ ^ 2)
    let D' : ℝ → ℝ := fun s ↦
      -(predatorPreyEffGrad f δ I_fn h (Z₁ s) - predatorPreyEffGrad f δ I_fn h (Z₂ s)) +
        (rem₁ s - rem₂ s)
    let v' : ℝ → ℝ := fun s ↦ D s * D' s / v s
    have hv_pos : ∀ s, 0 < v s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hv_cont : ContinuousOn v (Icc 0 T) :=
      Real.continuous_sqrt.comp_continuousOn (((hZ₁.sub hZ₂).pow 2).add continuousOn_const)
    have hv_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
      have hDs : HasDerivWithinAt D (D' s) (Ici 0) s :=
        ((hZ₁_d s hs).fun_sub (hZ₂_d s hs)).congr_deriv (by dsimp [D']; ring)
      have hsq : HasDerivWithinAt (fun u ↦ D u ^ 2 + ζ ^ 2) (2 * D s * D' s) (Ici 0) s :=
        ((hDs.fun_pow 2).add_const (ζ ^ 2)).congr_deriv (by ring)
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt s hsq).congr_deriv ?_
      dsimp [v', v]; have hvne : Real.sqrt (D s ^ 2 + ζ ^ 2) ≠ 0 := (hv_pos s).ne'
      field_simp [hvne]
    have hv_ineq : ∀ s ∈ Ico 0 T, v' s + A_Φ * v s ≤ E_rem + A_Φ * ζ := fun s hs ↦ by
      have hmono := sub_mul_predatorPreyEffGrad_sub_ge hconv
        (hZ₁_mem s ⟨hs.1, hs.2.le⟩) (hZ₂_mem s ⟨hs.1, hs.2.le⟩)
      have hD_le : |D s| ≤ v s := by
        rw [← Real.sqrt_sq_eq_abs (D s)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ζ])
      have hζ_le : ζ ≤ v s := by
        rw [← Real.sqrt_sq hζ.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (D s)])
      have hnum : D s * D' s + A_Φ * v s ^ 2 ≤ (E_rem + A_Φ * ζ) * v s := by
        have hrem_bd : D s * (rem₁ s - rem₂ s) ≤ E_rem * v s :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            ((mul_le_mul hD_le (hrem s hs) (abs_nonneg _) (hv_pos s).le).trans_eq (mul_comm _ _)))
        have hζ2 : A_Φ * ζ ^ 2 ≤ A_Φ * ζ * v s := by
          have : ζ ^ 2 ≤ ζ * v s := by rw [sq]; exact mul_le_mul_of_nonneg_left hζ_le hζ.le
          nlinarith
        have hdeq : D s * D' s + A_Φ * v s ^ 2 = -((Z₁ s - Z₂ s) *
            (predatorPreyEffGrad f δ I_fn h (Z₁ s) - predatorPreyEffGrad f δ I_fn h (Z₂ s))) +
            (Z₁ s - Z₂ s) * (rem₁ s - rem₂ s) + A_Φ * ((Z₁ s - Z₂ s) ^ 2 + ζ ^ 2) := by
          dsimp [D, D', v]; rw [Real.sq_sqrt (by positivity)]; ring
        have hre : (E_rem + A_Φ * ζ) * v s = E_rem * v s + A_Φ * ζ * v s := by ring
        dsimp [D] at hrem_bd; linarith
      dsimp [v']; have hdiv := (div_le_iff₀ (hv_pos s)).mpr hnum
      have hrew : (D s * D' s + A_Φ * v s ^ 2) / v s = D s * D' s / v s + A_Φ * v s := by
        field_simp [(hv_pos s).ne']
      linarith
    have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hT hv_cont continuousOn_const
      hv_d hv_ineq ht
    have hv0 : v 0 ≤ |D 0| + ζ := by
      dsimp [v]; rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_abs (D 0), abs_nonneg (D 0)]⟩
    have hI : (∫ s in (0 : ℝ)..t, (E_rem + A_Φ * ζ) * Real.exp (-A_Φ * (t - s))) =
        (E_rem / A_Φ + ζ) * (1 - Real.exp (-A_Φ * t)) := by
      rw [intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun s ↦ A_Φ⁻¹ * Real.exp (-A_Φ * (t - s)))
        (f' := fun s ↦ Real.exp (-A_Φ * (t - s))) (fun s _ ↦ by
          have hlin : HasDerivAt (fun x ↦ -A_Φ * (t - x)) A_Φ s := by
            simpa using ((hasDerivAt_id s).const_sub t).const_mul (-A_Φ)
          exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul A_Φ⁻¹).congr_deriv
            (by field_simp [hA_pos.ne'])) (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [hftc, sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp [hA_pos.ne']
    have := mul_le_mul_of_nonneg_right hv0 (Real.exp_pos (-A_Φ * t)).le
    rw [hI] at hduh; dsimp [RHS]; linarith
  by_contra hlt; push Not at hlt
  have hsm := hsmooth ((|D t| - RHS) / 2) (by linarith)
  have hle : |D t| ≤ Real.sqrt (D t ^ 2 + ((|D t| - RHS) / 2) ^ 2) :=
    (Real.sqrt_sq_eq_abs (D t)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  linarith

/-- Perturbed distance-to-equilibrium estimate `|Z t - x_star|` on `[0, T]`. -/
theorem predatorPreyMean_sub_x_star_le
    {T r₁ κ₁ h x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ E_rem : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} {Z rem : ℝ → ℝ}
    (hT : 0 ≤ T)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hE : 0 ≤ E_rem) (hZ : ContinuousOn Z (Icc 0 T))
    (hZ_mem : ∀ t ∈ Icc 0 T, Z t ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hZ_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (-predatorPreyEffGrad f δ I_fn h (Z t) + rem t)
      (Ici 0) t)
    (hrem : ∀ t ∈ Ico 0 T, |rem t| ≤ E_rem) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |Z t - x_star| ≤
      |Z 0 - x_star| * Real.exp (-A_Φ * t) + (E_rem / A_Φ) * (1 - Real.exp (-A_Φ * t)) := by
  have hL₁ : 0 < L₁ := (hasPredatorPreyConvexity_iff.mp hconv).1
  exact predatorPreyMean_sub_le_of_rem (rem₂ := fun _ ↦ 0) hT hconv hE hZ continuousOn_const
    hZ_mem (fun _ _ ↦ ⟨by linarith, by linarith⟩) hZ_d
    (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) x_star).congr_deriv
      (by rw [predatorPreyEffGrad_eq_zero_at heq]; ring))
    (fun s hs ↦ by simpa only [sub_zero] using hrem s hs) ht

private lemma exists_global_autonomous_ode_Ici' {g : ℝ → ℝ} (z₀ : ℝ) {K L : ℝ≥0}
    (hK : LipschitzWith K g) (hL : ∀ x, |g x| ≤ L) :
    ∃ Z : ℝ → ℝ, Z 0 = z₀ ∧ ContinuousOn Z (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt Z (g (Z t)) (Ici 0) t := by
  have hstep : ∀ (n : ℕ) (x : ℝ), ∃ α : ℝ → ℝ, α (n : ℝ) = x ∧
      ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivWithinAt α (g (α t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := fun n x ↦
    ({ lipschitzOnWith := fun _ _ ↦ hK.lipschitzOnWith
       continuousOn := fun _ _ ↦ continuousOn_const
       norm_le := fun _ _ y _ ↦ by simpa [Real.norm_eq_abs] using hL y
       mul_max_le := by simp } :
      IsPicardLindelof (fun _ y ↦ g y) (tmin := (n : ℝ)) (tmax := ((n + 1 : ℕ) : ℝ))
        ⟨(n : ℝ), left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ n)⟩ x L 0 L K)
      |>.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose stepFun hstep_init hstep_deriv using hstep
  let val : ℕ → ℝ := Nat.rec z₀ (fun n x ↦ stepFun n x ((n + 1 : ℕ) : ℝ))
  let Z : ℝ → ℝ := fun t ↦ stepFun ⌊t⌋₊ (val ⌊t⌋₊) t
  have hZ_cell : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), Z t = stepFun n (val n) t :=
    fun n t ht ↦ by
      by_cases hlt : t < ((n + 1 : ℕ) : ℝ)
      · have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1) |>.mpr
          ⟨ht.1, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
        dsimp [Z]; rw [hfl]
      · have heq : t = ((n + 1 : ℕ) : ℝ) := le_antisymm ht.2 (not_lt.mp hlt)
        subst heq; dsimp [Z]; rw [Nat.floor_natCast (n + 1), hstep_init (n + 1) (val (n + 1))]
  have hZ_dc : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt Z (g (Z t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := fun n t ht ↦
    ((hstep_deriv n (val n) t ht).congr (fun s hs ↦ hZ_cell n s hs)
      (hZ_cell n t ht)).congr_deriv (by rw [hZ_cell n t ht])
  have hZ_d : ∀ t ≥ 0, HasDerivWithinAt Z (g (Z t)) (Ici 0) t := fun t ht ↦ by
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
    have hcell := hZ_dc ⌊t⌋₊ t ⟨hfl_le, ht_lt.le⟩
    by_cases hgt : (⌊t⌋₊ : ℝ) < t
    · exact (hcell.hasDerivAt (Icc_mem_nhds hgt ht_lt)).hasDerivWithinAt
    · have heq : t = (⌊t⌋₊ : ℝ) := le_antisymm (not_lt.mp hgt) hfl_le
      generalize hfl_eq : ⌊t⌋₊ = n at hcell heq
      cases n with
      | zero => rw [heq, Nat.cast_zero] at hcell ⊢
                exact hcell.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
      | succ m =>
        have hleft := hZ_dc m t ⟨by rw [heq]; exact_mod_cast Nat.le_succ m, heq.le⟩
        have hleft' : HasDerivWithinAt Z (g (Z t)) (Iic t) t :=
          hleft.mono_of_mem_nhdsWithin (by rw [heq]; exact Icc_mem_nhdsLE (by push_cast; linarith))
        have hcell' : HasDerivWithinAt Z (g (Z t)) (Ici t) t :=
          hcell.mono_of_mem_nhdsWithin (by rw [heq]; exact Icc_mem_nhdsGE (by push_cast; linarith))
        have hcomb := hleft'.union hcell'
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hcomb; exact hcomb.hasDerivWithinAt
  exact ⟨Z, by rw [hZ_cell 0 0 ⟨by simp, by norm_num⟩]; simpa [val] using hstep_init 0 z₀,
    fun t ht ↦ (hZ_d t ht).continuousWithinAt, hZ_d⟩

/-- Global existence, interior invariance `Z₀ t ∈ (x_star - L₁, x_star + L₁)`, and exponential
convergence to `x_star` for the limiting autonomous ODE
`Z₀'(t) = -predatorPreyEffGrad f δ I_fn h (Z₀ t)`. -/
theorem exists_predatorPreyLimitingTrait
    {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hx₀ : x₀ ∈ Ioo (x_star - L₁) (x_star + L₁)) :
    ∃ Z₀ : ℝ → ℝ, Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Ici 0) ∧
      (∀ t ≥ 0, Z₀ t ∈ Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Ici 0) t) ∧
      (∀ t ≥ 0, |Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t)) := by
  have hx₀_lt : |x₀ - x_star| < L₁ := abs_sub_lt_iff.mpr ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  let R₀ : ℝ := (|x₀ - x_star| + L₁) / 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [abs_nonneg (x₀ - x_star)]
  have hR₀_L₁ : R₀ < L₁ := by dsimp [R₀]; linarith
  have hx₀_R₀ : |x₀ - x_star| ≤ R₀ := by dsimp [R₀]; linarith
  let proj : ℝ → ℝ := fun y ↦ max (x_star - R₀) (min (x_star + R₀) y)
  have hproj_mem : ∀ y, proj y ∈ Ioo (x_star - L₁) (x_star + L₁) := fun y ↦
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) (by linarith)⟩
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hm1 : |min (x_star + R₀) y₁ - min (x_star + R₀) y₂| ≤ |y₁ - y₂| := by
      rcases le_total (x_star + R₀) y₁ with h1 | h1 <;>
        rcases le_total (x_star + R₀) y₂ with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2, sub_self, abs_zero, abs_nonneg, le_rfl]
      · exact abs_sub_le_iff.mpr ⟨by linarith [neg_abs_le (y₁ - y₂), le_abs_self (y₁ - y₂)],
          by linarith [neg_abs_le (y₁ - y₂), le_abs_self (y₁ - y₂)]⟩
      · exact abs_sub_le_iff.mpr ⟨by linarith [neg_abs_le (y₁ - y₂), le_abs_self (y₁ - y₂)],
          by linarith [neg_abs_le (y₁ - y₂), le_abs_self (y₁ - y₂)]⟩
    dsimp only [proj]; rw [max_comm (x_star - R₀), max_comm (x_star - R₀)]
    exact (abs_max_sub_max_le_abs _ _ _).trans hm1
  obtain ⟨K_Φ, hK_Φ⟩ := lipschitzOnWith_predatorPreyEffGrad hreg heq
  let g : ℝ → ℝ := fun y ↦ -predatorPreyEffGrad f δ I_fn h (proj y)
  have hg_lip : LipschitzWith K_Φ g := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, show g y₁ - g y₂ =
      -(predatorPreyEffGrad f δ I_fn h (proj y₁) - predatorPreyEffGrad f δ I_fn h (proj y₂)) from
      by dsimp [g]; ring, abs_neg]
    have h1 := hK_Φ.dist_le_mul (proj y₁) (hproj_mem y₁) (proj y₂) (hproj_mem y₂)
    have h2 := hproj_lip.dist_le_mul y₁ y₂
    rw [Real.dist_eq, Real.dist_eq] at h1; rw [Real.dist_eq, NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K_Φ.coe_nonneg)
  have hg_bd : ∀ y, |g y| ≤ (K_Φ : ℝ) * R₀ := fun y ↦ by
    dsimp [g]; rw [abs_neg, ← sub_zero (predatorPreyEffGrad f δ I_fn h (proj y)),
      ← predatorPreyEffGrad_eq_zero_at heq]
    have h1 := hK_Φ.dist_le_mul (proj y) (hproj_mem y) x_star
      ⟨by linarith [hR₀_pos, hR₀_L₁], by linarith [hR₀_pos, hR₀_L₁]⟩
    rw [Real.dist_eq, Real.dist_eq] at h1
    have hpr : |proj y - x_star| ≤ R₀ := by
      dsimp [proj]; rw [abs_sub_le_iff]; constructor
      · linarith [max_le (by linarith : x_star - R₀ ≤ x_star + R₀) (min_le_left (x_star + R₀) y)]
      · linarith [le_max_left (x_star - R₀) (min (x_star + R₀) y)]
    exact h1.trans (mul_le_mul_of_nonneg_left hpr K_Φ.coe_nonneg)
  obtain ⟨Z₀, hZ₀_zero, hZ₀_cont, hZ₀_d⟩ :=
    exists_global_autonomous_ode_Ici' (L := ⟨(K_Φ : ℝ) * R₀, by positivity⟩) x₀ hg_lip hg_bd
  have hv_anti : AntitoneOn (fun t ↦ (Z₀ t - x_star) ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ 2 * (Z₀ t - x_star) * g (Z₀ t))
      (convex_Ici 0) ((hZ₀_cont.sub continuousOn_const).pow 2) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((((hZ₀_d t ht.le).sub_const x_star).pow 2).congr_deriv (by ring)).mono
        interior_subset
    · have hA_nn : 0 ≤ A_Φ := (hasPredatorPreyConvexity_iff.mp hconv).2.2.2.2.1.le
      have hmono := sub_mul_predatorPreyEffGrad_sub_ge hconv (hproj_mem (Z₀ t)) (y := x_star)
        ⟨by linarith [hR₀_pos, hR₀_L₁], by linarith [hR₀_pos, hR₀_L₁]⟩
      rw [predatorPreyEffGrad_eq_zero_at heq, sub_zero] at hmono
      have hp_nn : 0 ≤ (proj (Z₀ t) - x_star) * predatorPreyEffGrad f δ I_fn h (proj (Z₀ t)) :=
        le_trans (by positivity) hmono
      have hprod_nn : 0 ≤ (Z₀ t - x_star) * predatorPreyEffGrad f δ I_fn h (proj (Z₀ t)) := by
        rcases le_total (Z₀ t) x_star with hle | hge
        · have hp_le : proj (Z₀ t) ≤ x_star := max_le (by linarith) (min_le_of_right_le hle)
          rcases eq_or_lt_of_le hp_le with hpeq | hplt
          · rw [hpeq, predatorPreyEffGrad_eq_zero_at heq, mul_zero]
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
              (nonpos_of_mul_nonneg_right hp_nn (sub_neg.mpr hplt))
        · have hp_ge : x_star ≤ proj (Z₀ t) := le_max_of_le_right (le_min (by linarith) hge)
          rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
          · rw [← hpeq, predatorPreyEffGrad_eq_zero_at heq, mul_zero]
          · exact mul_nonneg (sub_nonneg.mpr hge)
              (nonneg_of_mul_nonneg_right hp_nn (sub_pos.mpr hpgt))
      dsimp [g]; linarith
  have hZ₀_R₀ : ∀ t ≥ 0, |Z₀ t - x_star| ≤ R₀ := fun t ht ↦ by
    have h1 := hv_anti (mem_Ici.mpr le_rfl) ht ht
    dsimp only at h1; rw [hZ₀_zero, ← sq_abs (x₀ - x_star)] at h1
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR₀_pos.le]
    exact Real.sqrt_le_sqrt (h1.trans (pow_le_pow_left₀ (abs_nonneg _) hx₀_R₀ 2))
  have hZ₀_mem : ∀ t ≥ 0, Z₀ t ∈ Ioo (x_star - L₁) (x_star + L₁) := fun t ht ↦ by
    have := abs_le.mp (hZ₀_R₀ t ht); exact ⟨by linarith, by linarith⟩
  have hproj_eq : ∀ t ≥ 0, proj (Z₀ t) = Z₀ t := fun t ht ↦ by
    have := abs_le.mp (hZ₀_R₀ t ht)
    dsimp [proj]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hZ₀_d' : ∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Ici 0) t :=
    fun t ht ↦ by have hd := hZ₀_d t ht; dsimp [g] at hd; rwa [hproj_eq t ht] at hd
  refine ⟨Z₀, hZ₀_zero, hZ₀_cont, hZ₀_mem, hZ₀_d', fun t ht ↦ ?_⟩
  simpa only [zero_div, zero_mul, add_zero, hZ₀_zero] using predatorPreyMean_sub_x_star_le
    (rem := fun _ ↦ 0) ht heq hconv le_rfl (hZ₀_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hZ₀_mem s hs.1) (fun s hs ↦ by simpa only [add_zero] using hZ₀_d' s hs.1)
    (fun _ _ ↦ by simp) ⟨ht, le_rfl⟩

/-- Lipschitz bound in `C` for the Holling Type II squared coefficient `C ^ 2 / (1 + h * C * ρ) ^ 2`
when `0 ≤ h`, `0 ≤ ρ`, `0 ≤ C₁`, and `0 ≤ C₂`. -/
theorem abs_predationSq_sub_le {h ρ C₁ C₂ : ℝ}
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    |C₁ ^ 2 / (1 + h * C₁ * ρ) ^ 2 - C₂ ^ 2 / (1 + h * C₂ * ρ) ^ 2| ≤
      (C₁ + C₂) * |C₁ - C₂| := by
  have hd1 : 1 ≤ 1 + h * C₁ * ρ := by nlinarith [mul_nonneg (mul_nonneg hh hC₁) hρ]
  have hd2 : 1 ≤ 1 + h * C₂ * ρ := by nlinarith [mul_nonneg (mul_nonneg hh hC₂) hρ]
  let a₁ := C₁ / (1 + h * C₁ * ρ); let a₂ := C₂ / (1 + h * C₂ * ρ)
  have hsub : a₁ - a₂ = (C₁ - C₂) / ((1 + h * C₁ * ρ) * (1 + h * C₂ * ρ)) := by
    dsimp [a₁, a₂]; rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring
  have habs_sub : |a₁ - a₂| ≤ |C₁ - C₂| := by
    have hp12 : 0 < (1 + h * C₁ * ρ) * (1 + h * C₂ * ρ) := by nlinarith [hd1, hd2]
    rw [hsub, abs_div, abs_of_pos hp12]; exact div_le_self (abs_nonneg _) (by nlinarith)
  rw [show C₁ ^ 2 / (1 + h * C₁ * ρ) ^ 2 - C₂ ^ 2 / (1 + h * C₂ * ρ) ^ 2 = (a₁ + a₂) * (a₁ - a₂)
    from by dsimp [a₁, a₂]; field_simp [show 1 + h * C₁ * ρ ≠ 0 by linarith,
      show 1 + h * C₂ * ρ ≠ 0 by linarith]; ring,
    abs_mul,
    abs_of_nonneg (add_nonneg (div_nonneg hC₁ (by linarith)) (div_nonneg hC₂ (by linarith)))]
  exact mul_le_mul (add_le_add (div_le_self hC₁ hd1) (div_le_self hC₂ hd2))
    habs_sub (abs_nonneg _) (by positivity)

private lemma traitAverage_f_nonneg' {ε r₁ κ₁ h κ_star : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ traitAverage f (traitDist n) t := by
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  rw [traitAverage_apply]; refine integral_nonneg fun x ↦ mul_nonneg ?_
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.2.1 x)
  rw [traitDist_apply]; exact div_nonneg (hn_nn x t ht) (hpop_pos t ht).le

private lemma continuousOn_traitAverage_predatorPrey'
    {ε r₁ κ₁ h : ℝ} {p : ℕ} {A_φ : ℝ} {f δ φ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) (hφ : ContDiff ℝ 2 φ) (hAφ : 0 ≤ A_φ)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ContinuousOn (traitAverage φ (traitDist n)) (Ici 0) := by
  let C_φ := |φ 0| + |deriv φ 0| + 2 * (A_φ * (2 : ℝ) ^ p)
  refine continuousOn_traitAverage (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol)
    hφ.continuous (C_φ := C_φ) (d := p + 2) (by positivity) fun x ↦ ?_
  have hpow : ∀ k ≤ p + 2, |x| ^ k ≤ 1 + |x| ^ (p + 2) := fun k hk ↦ by
    rcases le_or_gt |x| 1 with hx | hx
    · exact (pow_le_one₀ (abs_nonneg _) hx).trans (by linarith [pow_nonneg (abs_nonneg x) (p + 2)])
    · exact (pow_le_pow_right₀ hx.le hk).trans (by linarith)
  have h1 := hpow 0 (by omega)
  have h2 := hpow 1 (by omega)
  have h3 := hpow 2 (by omega)
  have h4 := hpow (p + 2) le_rfl
  have htr : |taylorRemainder2 φ 0 x| ≤ A_φ * (2 : ℝ) ^ p / 2 * (2 + |x| ^ p) := by
    have h0p : |(0 : ℝ)| ^ p ≤ 1 := by simp; cases p <;> norm_num
    refine (abs_taylorRemainder2_le_of_d2 hφ hAφ hbd2 0 x).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    simp only [sub_zero]; linarith
  have htri : |φ x| ≤ |φ 0| + |x| * |deriv φ 0| + |x| ^ 2 * |taylorRemainder2 φ 0 x| := by
    have h := eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hφ 0 x
    rw [h]; simp only [sub_zero]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul]
    · rw [abs_mul, abs_pow]
  have hxp2 : |x| ^ 2 * |x| ^ p = |x| ^ (p + 2) := by rw [← pow_add, add_comm 2 p]
  have hprod := mul_le_mul_of_nonneg_left htr (sq_nonneg |x|)
  have h0_nn : 0 ≤ A_φ * (2 : ℝ) ^ p := by positivity
  have h1_nn : 0 ≤ 1 + |x| ^ (p + 2) := by positivity
  have hb1 : |φ 0| ≤ |φ 0| * (1 + |x| ^ (p + 2)) := by
    nlinarith [abs_nonneg (φ 0)]
  have hb2 : |x| * |deriv φ 0| ≤ |deriv φ 0| * (1 + |x| ^ (p + 2)) := by
    nlinarith [abs_nonneg (deriv φ 0)]
  have hb3 : |x| ^ 2 * (A_φ * (2 : ℝ) ^ p / 2 * (2 + |x| ^ p)) ≤
      (2 * (A_φ * (2 : ℝ) ^ p)) * (1 + |x| ^ (p + 2)) := by
    have heq : |x| ^ 2 * (A_φ * (2 : ℝ) ^ p / 2 * (2 + |x| ^ p)) =
        (A_φ * (2 : ℝ) ^ p) * |x| ^ 2 + (A_φ * (2 : ℝ) ^ p / 2) * (|x| ^ 2 * |x| ^ p) := by ring
    rw [heq, hxp2]
    nlinarith [mul_le_mul_of_nonneg_left h3 h0_nn, mul_le_mul_of_nonneg_left h4 (by positivity :
      0 ≤ A_φ * (2 : ℝ) ^ p / 2)]
  dsimp [C_φ]; linarith

private lemma kpp_predatorPrey_track_aux'
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U ρ_max C_max : ℝ} {p : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) :
    ∃ B_err ≥ 0, ∃ B_H ≥ 0, ∃ B_d ≥ 0, ∀ {ε T E_f E_δ C_z' C_init : ℝ}
      {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {z : ℝ → ℝ},
      0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      0 ≤ E_f → 0 ≤ E_δ → 0 ≤ C_z' →
      B_err * (E_f + E_δ) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
      (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
      (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
      ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Icc 0 T, z t ∈ Ioo (x_star - L₁) (x_star + L₁)) →
      (∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt z d (Ici 0) t ∧ |d| ≤ C_z') →
      (∀ t ∈ Icc 0 T, |traitAverage f (traitDist n) t - f (z t)| ≤ E_f) →
      (∀ t ∈ Icc 0 T, |traitAverage δ (traitDist n) t - δ (z t)| ≤ E_δ) →
      |popSize n 0 - I_fn (z 0)| ≤ C_init * ε →
      ∀ t ∈ Icc 0 T,
        |popSize n t - I_fn (z t)| ≤
          |popSize n 0 - I_fn (z 0)| * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) +
            Real.sqrt 2 * (B_err * (E_f + E_δ)) + B_H * C_z' * ε ^ 2 ∧
        ∃ dρ : ℝ, HasDerivWithinAt (popSize n) dρ (Ici 0) t ∧
          |dρ| ≤ (B_d / ε ^ 2) *
            (C_init * ε * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) +
              (Real.sqrt 2 + 1) * (B_err * (E_f + E_δ)) + B_H * C_z' * ε ^ 2) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, hG, hIL, hIU, hI_c, hbranch, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hbd2, _⟩
  obtain ⟨F_max, hF, _, _, _, _, _, _, hbd1⟩ :=
    exists_rateReg_bounds_on_Icc (x_star := x_star) hreg hL₁
  obtain ⟨P_max, hP, hP_bd⟩ := preyGrowthFactor_le hreg heq hρ
  obtain ⟨C_I, hCI, hCI_bd⟩ := abs_deriv_preyEquil_le hreg heq
  let B_err : ℝ := (ρ_max / G_star) * (C_max + F_max + 1)
  let B_H : ℝ := 2 * Real.sqrt 2 * C_I / (G_star * I_L)
  let B_d : ℝ := P_max * ρ_max
  refine ⟨B_err, by positivity, B_H, by positivity, B_d, by positivity,
    fun {ε T E_f E_δ C_z' C_init n₀ n z} hT hsol hEf hEδ hCz' hE_sm hinit_sm hρ_bd hC_bd
      hz_c hz_mem hz_d hf_err hδ_err hinit t ht ↦ ?_⟩
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases isPredatorPreySolution_iff.mp hsol with ⟨hε, _, hpop_pos, _, _, _, _, _⟩
  let P : ℝ → ℝ := fun s ↦ preyGrowthFactor f δ r₁ κ₁ h I_fn (z s) (popSize n s)
  let D : ℝ → ℝ := fun s ↦ 1 + h * f (z s) * popSize n s
  let α : ℝ → ℝ := fun s ↦ P s / D s ^ 2
  let C_av : ℝ → ℝ := traitAverage f (traitDist n); let δ_av : ℝ → ℝ := traitAverage δ (traitDist n)
  let err : ℝ → ℝ := fun s ↦ ((δ_av s - δ (z s)) -
    (C_av s ^ 2 / (1 + h * C_av s * popSize n s) ^ 2 - f (z s) ^ 2 / D s ^ 2)) * popSize n s / α s
  have hρ_c : ContinuousOn (popSize n) (Icc 0 T) :=
    (continuousOn_popSize hsol_ss).mono Icc_subset_Ici_self
  have hCav_c : ContinuousOn C_av (Icc 0 T) :=
    (continuousOn_traitAverage_predatorPrey' hsol (hf3.of_le (by norm_num)) hAm.le
      (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd2 x))).mono Icc_subset_Ici_self
  have hδav_c : ContinuousOn δ_av (Icc 0 T) :=
    (continuousOn_traitAverage_predatorPrey' hsol (hδ3.of_le (by norm_num)) hAm.le
      (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd2 x))).mono Icc_subset_Ici_self
  have hf_zc : ContinuousOn (fun s ↦ f (z s)) (Icc 0 T) := hf3.continuous.comp_continuousOn hz_c
  have hδ_zc : ContinuousOn (fun s ↦ δ (z s)) (Icc 0 T) := hδ3.continuous.comp_continuousOn hz_c
  have hI_zc : ContinuousOn (fun s ↦ I_fn (z s)) (Icc 0 T) := hI_c.comp hz_c hz_mem
  have hD_c : ContinuousOn D (Icc 0 T) :=
    continuousOn_const.fun_add ((continuousOn_const.fun_mul hf_zc).fun_mul hρ_c)
  have hD_ge : ∀ s ∈ Icc 0 T, 1 ≤ D s := fun s hs ↦ by
    dsimp [D]; have := mul_nonneg (mul_nonneg hh (hf_nn (z s))) (hpop_pos s hs.1).le; linarith
  have hα_c : ContinuousOn α (Icc 0 T) := by
    have hk_c : ContinuousOn (fun s ↦ κ₁ - δ (z s)) (Icc 0 T) := continuousOn_const.sub hδ_zc
    have hf2_c := hf_zc.fun_pow 2
    have hP_c : ContinuousOn P (Icc 0 T) := by
      simp_rw [P, preyGrowthFactor_apply]
      exact (((hf2_c.fun_add hk_c).fun_sub (hf_zc.const_mul (2 * r₁ * h))).fun_add
        (((((hk_c.const_mul 2).mul_const h).fun_mul hf_zc).fun_sub
          (hf2_c.const_mul (r₁ * h ^ 2))).fun_mul (hρ_c.fun_add hI_zc))).fun_add
        (((hk_c.mul_const (h ^ 2)).fun_mul hf2_c).fun_mul
          (((hρ_c.fun_pow 2).fun_add (hρ_c.fun_mul hI_zc)).fun_add (hI_zc.fun_pow 2)))
    exact hP_c.div₀ (hD_c.fun_pow 2) fun s hs ↦ pow_ne_zero 2 (by linarith [hD_ge s hs])
  have hα_bd : ∀ s ∈ Icc 0 T, G_star ≤ α s ∧ α s ≤ P_max := fun s hs ↦ by
    have hlb := preyGrowthFactor_div_ge hreg heq (hz_mem s hs) (hpop_pos s hs.1).le
    have hub := hP_bd (z s) (hz_mem s hs) (popSize n s) ⟨(hpop_pos s hs.1).le, hρ_bd s hs⟩
    have hD2 : 1 ≤ D s ^ 2 := by nlinarith [hD_ge s hs]
    have hD_ne : D s ≠ 0 := by have := hD_ge s hs; linarith
    have hP_nn : 0 ≤ P s := by
      rw [← div_mul_cancel₀ (P s) (pow_ne_zero 2 hD_ne)]
      exact mul_nonneg (hG.le.trans hlb) (by positivity)
    exact ⟨hlb, (div_le_self hP_nn hD2).trans (le_trans (le_abs_self _) hub)⟩
  have herr_c : ContinuousOn err (Icc 0 T) := by
    have hCden : ContinuousOn (fun s ↦ (1 + h * C_av s * popSize n s) ^ 2) (Icc 0 T) :=
      (continuousOn_const.fun_add ((continuousOn_const.fun_mul hCav_c).fun_mul hρ_c)).fun_pow 2
    exact (((hδav_c.fun_sub hδ_zc).fun_sub
      (((hCav_c.fun_pow 2).div₀ hCden fun s hs ↦ by
        have := traitAverage_f_nonneg' hsol hreg hs.1; have := hpop_pos s hs.1; positivity).fun_sub
        ((hf_zc.fun_pow 2).div₀ (hD_c.fun_pow 2) fun s hs ↦
          pow_ne_zero 2 (by linarith [hD_ge s hs])))).fun_mul hρ_c).div₀ hα_c fun s hs ↦
      (lt_of_lt_of_le hG (hα_bd s hs).1).ne'
  have herr_bd : ∀ s ∈ Icc 0 T, |err s| ≤ B_err * (E_f + E_δ) := fun s hs ↦ by
    have hCs := traitAverage_f_nonneg' hsol hreg hs.1; have hρs := hpop_pos s hs.1
    have hfzs_le : f (z s) ≤ F_max := by
      have hm := hz_mem s hs
      simpa [abs_of_nonneg (hf_nn (z s))] using (hbd1 (z s) ⟨hm.1.le, hm.2.le⟩).1
    have hbr : |δ_av s - δ (z s) -
        (C_av s ^ 2 / (1 + h * C_av s * popSize n s) ^ 2 - f (z s) ^ 2 / D s ^ 2)| ≤
        (C_max + F_max + 1) * (E_f + E_δ) := by
      have hsq := (abs_predationSq_sub_le hh hρs.le hCs (hf_nn (z s))).trans (mul_le_mul
        (add_le_add (hC_bd s hs) hfzs_le) (hf_err s hs) (abs_nonneg _) (by positivity))
      exact (abs_sub _ _).trans ((add_le_add (hδ_err s hs) hsq).trans (by nlinarith))
    have hα_pos : 0 < α s := lt_of_lt_of_le hG (hα_bd s hs).1
    dsimp [err]; rw [abs_div, abs_mul, abs_of_pos hρs, abs_of_pos hα_pos]
    exact (div_le_div₀ (by positivity) (mul_le_mul hbr (hρ_bd s hs) hρs.le (by positivity)) hG
      (hα_bd s hs).1).trans_eq (by dsimp [B_err]; ring)
  let z' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ico 0 T then (hz_d s hs).choose else 0
  let H' : ℝ → ℝ := fun s ↦ deriv I_fn (z s) * z' s
  have hH_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ I_fn (z u)) (H' s) (Ici 0) s :=
    fun s hs ↦ by
      have hz_s := (hz_d s hs).choose_spec
      have hz'_eq : z' s = (hz_d s hs).choose := by dsimp [z']; split_ifs; rfl
      dsimp [H']; rw [hz'_eq]
      exact (hasDerivAt_preyEquil hreg heq (hz_mem s ⟨hs.1, hs.2.le⟩)).comp_hasDerivWithinAt s
        hz_s.1
  have hH'_bd : ∀ s ∈ Icc 0 T, |H' s| ≤ C_I * C_z' := fun s hs ↦ by
    dsimp [H']; rw [abs_mul]
    have hz'_bd : |z' s| ≤ C_z' := by
      dsimp [z']; split_ifs with hco
      · exact (hz_d s hco).choose_spec.2
      · simpa using hCz'
    exact mul_le_mul (hCI_bd (z s) (hz_mem s hs)) hz'_bd (abs_nonneg _) hCI
  have hH_bd : ∀ s ∈ Icc 0 T, I_L ≤ I_fn (z s) ∧ I_fn (z s) ≤ I_U := fun s hs ↦
    ⟨(hbranch (z s) (hz_mem s hs)).1.le, (hbranch (z s) (hz_mem s hs)).2.1.le⟩
  have hρ_d : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (popSize n) (α s * (I_fn (z s) - popSize n s + err s) * popSize n s / ε ^ 2)
        (Ici 0) s := fun s hs ↦ by
    refine (hasDerivWithinAt_popSize_predatorPrey hsol hreg hpoly (by linarith : 0 ≤ T + 1)
      ⟨hs.1, by linarith [hs.2]⟩).congr_deriv ?_
    have hα_ne : α s ≠ 0 := (lt_of_lt_of_le hG (hα_bd s hs).1).ne'
    have hD_ne : D s ≠ 0 := by have := hD_ge s hs; linarith
    have hfac := preyGrowthRate_mul_sq_eq_factor (f := f) (δ := δ) (r₁ := r₁) (κ₁ := κ₁)
      (h := h) (I_fn := I_fn) (I := popSize n s) hD_ne
      (by have := mul_nonneg (mul_nonneg hh (hf_nn (z s))) (lt_trans hIL (hbranch (z s)
        (hz_mem s hs)).1).le; linarith) (hbranch (z s) (hz_mem s hs)).2.2.1
    have hα_mul : α s * (I_fn (z s) - popSize n s) =
        preyGrowthRate f δ r₁ κ₁ h (z s) (popSize n s) := by
      dsimp [α, P, D]; rw [div_mul_eq_mul_div, ← hfac, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD_ne)]
    dsimp [err, C_av, δ_av]
    rw [mul_add, hα_mul, mul_div_cancel₀ _ hα_ne, preyGrowthRate_apply, predationFactor_apply, ← sq]
    ring
  have htrack : |popSize n t - I_fn (z t)| ≤
      |popSize n 0 - I_fn (z 0)| * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) +
        Real.sqrt 2 * (B_err * (E_f + E_δ)) + B_H * C_z' * ε ^ 2 :=
    (kpp_perturbed_abs_sub_le hT hε hG hIL (by positivity : 0 ≤ C_I * C_z')
      (by positivity : 0 ≤ B_err * (E_f + E_δ)) hE_sm hinit_sm hρ_c hα_c hI_zc herr_c
      (fun s hs ↦ (hα_bd s hs).1) hH_bd herr_bd hH_d hH'_bd hinit
      (fun s hs ↦ hρ_d s ⟨hs.1, hs.2.le⟩) ht).trans_eq (by dsimp [B_H]; ring)
  refine ⟨htrack, _, hρ_d t ht, ?_⟩
  have hαt_pos : 0 < α t := lt_of_lt_of_le hG (hα_bd t ht).1
  have hρt_pos : 0 < popSize n t := hpop_pos t ht.1
  have hbr_bd : |I_fn (z t) - popSize n t + err t| ≤
      C_init * ε * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) +
        (Real.sqrt 2 + 1) * (B_err * (E_f + E_δ)) + B_H * C_z' * ε ^ 2 := by
    have h1 := (abs_add_le _ _).trans (add_le_add
      ((abs_sub_comm (I_fn (z t)) _).symm ▸ htrack) (herr_bd t ht))
    have h2 := mul_le_mul_of_nonneg_right hinit
      (Real.exp_pos (-(G_star * I_L / (4 * ε ^ 2)) * t)).le
    linarith
  rw [abs_div, abs_of_pos (sq_pos_of_pos hε), abs_mul, abs_mul, abs_of_pos hαt_pos,
    abs_of_pos hρt_pos]
  calc α t * |I_fn (z t) - popSize n t + err t| * popSize n t / ε ^ 2
      = (α t * popSize n t / ε ^ 2) * |I_fn (z t) - popSize n t + err t| := by ring
    _ ≤ (B_d / ε ^ 2) * _ := mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul (hα_bd t ht).2 (hρ_bd t ht) hρt_pos.le hP) (sq_nonneg ε))
        hbr_bd (abs_nonneg _) (by positivity)

/-- Fast-timescale logistic population tracking bound for `|popSize n t - I_fn (z t)|` around
any approximating trait curve `z` on `[0, T]` with `|meanTrait (traitDist n) t - z t| ≤ M_err`
and `|z' t| ≤ C_z'`. -/
theorem popSize_sub_preyEquil_le_of_approx
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U ρ_max C_max : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C_M ≥ 0, ∃ C_mom ≥ 0, ∃ C_der ≥ 0,
      ∀ {ε T K₁ K₂ H₂ M_err C_z' C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {z : ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ → 0 ≤ M_err → 0 ≤ C_z' →
        C_small * (M_err + K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
        (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
        ContinuousOn z (Icc 0 T) →
        (∀ t ∈ Icc 0 T, z t ∈ Ioo (x_star - L₁) (x_star + L₁)) →
        (∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt z d (Ici 0) t ∧ |d| ≤ C_z') →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| ≤ L₁) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - z t| ≤ M_err) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (z 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T,
          |popSize n t - I_fn (z t)| ≤
            |popSize n 0 - I_fn (z 0)| * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) +
              C_M * M_err + (C_mom * (K₂ * H₂) + C_der * C_z') * ε ^ 2 := by
  have hL₁ : 0 < L₁ := (hasPredatorPreyEquilibrium_iff.mp heq).1
  have hAm : 0 ≤ A_m := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le
  obtain ⟨_, _, F'_max, _, _, _, Δ'_max, _, hbd1⟩ :=
    exists_rateReg_bounds_on_Icc (x_star := x_star) hreg hL₁
  obtain ⟨B_err, hBe, B_H, hBH, _, _, htrack⟩ :=
    kpp_predatorPrey_track_aux' hreg heq hpoly hρ hC
  let B_fd : ℝ := (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  let B_M : ℝ := max (F'_max + Δ'_max) (2 * B_fd)
  refine ⟨B_err * B_M + 1, by positivity, Real.sqrt 2 * B_err * (F'_max + Δ'_max), by positivity,
    Real.sqrt 2 * B_err * (2 * B_fd), by positivity, B_H, hBH,
    fun {ε T K₁ K₂ H₂ M_err C_z' C_init n₀ n z} hT hsol hε1 hK₁ hK₁₂ hH₂ hMerr hCz' hE_sm
      hinit_sm hρ_bd hC_bd hz_c hz_mem hz_d hM1_bd hM1_z hM2 hM2k hinit t ht ↦ ?_⟩
  let E_f := F'_max * M_err + B_fd * (K₂ * ε ^ 2 * H₂)
  let E_δ := Δ'_max * M_err + B_fd * (K₂ * ε ^ 2 * H₂)
  have hK2 : 0 ≤ K₂ := by linarith
  have hH2 : 0 ≤ H₂ := by linarith
  have hEf_Eδ : E_f + E_δ ≤ B_M * (M_err + K₂ * ε ^ 2 * H₂) := by
    have h1 := le_max_left (F'_max + Δ'_max) (2 * B_fd)
    have h2 := le_max_right (F'_max + Δ'_max) (2 * B_fd)
    dsimp [E_f, E_δ, B_M]
    nlinarith [mul_nonneg hMerr (sub_nonneg.mpr h1),
      mul_nonneg (show 0 ≤ K₂ * ε ^ 2 * H₂ by positivity) (sub_nonneg.mpr h2)]
  have hErr_sm : B_err * (E_f + E_δ) ≤ I_L / 4 :=
    ((mul_le_mul_of_nonneg_left hEf_Eδ hBe).trans (by
      have : 0 ≤ M_err + K₂ * ε ^ 2 * H₂ := by positivity
      nlinarith)).trans hE_sm
  exact (htrack hT hsol (by positivity) (by positivity) hCz' hErr_sm hinit_sm hρ_bd hC_bd hz_c
    hz_mem hz_d (fun s hs ↦ abs_traitAverage_f_sub_eval_le hsol hreg hpoly
      (fun x hx ↦ (hbd1 x hx).2.1) hε1 hK₁ hK₁₂ hH₂ hk₀ (by omega) hs.1
      ⟨(hz_mem s hs).1.le, (hz_mem s hs).2.le⟩ (hM1_bd s hs) (hM1_z s hs) (hM2 s hs) (hM2k s hs))
    (fun s hs ↦ abs_traitAverage_δ_sub_eval_le hsol hreg hpoly (fun x hx ↦ (hbd1 x hx).2.2.2)
      hε1 hK₁ hK₁₂ hH₂ hk₀ (by omega) hs.1 ⟨(hz_mem s hs).1.le, (hz_mem s hs).2.le⟩ (hM1_bd s hs)
      (hM1_z s hs) (hM2 s hs) (hM2k s hs)) hinit t ht).1.trans_eq (by dsimp [E_f, E_δ]; ring)

/-! ### 4. Step 4: Fast-Timescale Population Tracking, Derivative Bounds, and `(H7)` Drift -/

/-- Moving optimum trait curve `X_ε(t) = x_m (ρ₁ t) (f̄[q] t) - x_m (ρ₁ 0) (f̄[q] 0)` along a
predator-prey solution. -/
noncomputable def predatorPreyOptTrait (f : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  x_m (popSize n t) (traitAverage f (traitDist n) t) -
    x_m (popSize n 0) (traitAverage f (traitDist n) 0)

/-- Unapplied definitional equality for `predatorPreyOptTrait`. -/
theorem predatorPreyOptTrait_def :
    predatorPreyOptTrait = fun f x_m n t ↦
      x_m (popSize n t) (traitAverage f (traitDist n) t) -
        x_m (popSize n 0) (traitAverage f (traitDist n) 0) := by
  rfl

/-- Pointwise evaluation of `predatorPreyOptTrait`. -/
@[simp]
theorem predatorPreyOptTrait_apply (f : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) :
    predatorPreyOptTrait f x_m n t =
      x_m (popSize n t) (traitAverage f (traitDist n) t) -
        x_m (popSize n 0) (traitAverage f (traitDist n) 0) := by
  rfl

/-- Vanishing of `predatorPreyOptTrait` at `t = 0`. -/
theorem predatorPreyOptTrait_zero (f : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ) :
    predatorPreyOptTrait f x_m n 0 = 0 := by
  rw [predatorPreyOptTrait_apply, sub_self]

private lemma kpp_predatorPrey_meanTrait_aux'
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U ρ_max C_max : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C_track ≥ 0, ∃ C₁_ρ ≥ 0, ∃ C₂_ρ ≥ 0,
      ∀ {ε T K₁ K₂ H₂ C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
        C_small * (K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
        (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T,
          |popSize n t - I_fn (meanTrait (traitDist n) t)| ≤
            |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| *
              Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) + C_track * (K₂ * H₂) * ε ^ 2 ∧
          ∃ dρ : ℝ, HasDerivWithinAt (popSize n) dρ (Ici 0) t ∧
            |dρ| ≤ C₁_ρ * (K₂ * H₂) +
              (C₂_ρ * C_init) * ε⁻¹ * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) := by
  have hL₁ : 0 < L₁ := (hasPredatorPreyEquilibrium_iff.mp heq).1
  have hAm : 0 ≤ A_m := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le
  obtain ⟨B_err, hBe, B_H, hBH, B_d, hBd, htrack⟩ :=
    kpp_predatorPrey_track_aux' hreg heq hpoly hρ hC
  obtain ⟨C_M1, hCM1, hM1_d⟩ :=
    abs_deriv_meanTrait_predatorPrey_le hreg hpoly hL₁.le hC hk₀ hpk₀
  let B_fd : ℝ := (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  refine ⟨2 * B_err * B_fd + 1, by positivity, Real.sqrt 2 * (2 * B_err * B_fd) + B_H * C_M1,
    by positivity, B_d * ((Real.sqrt 2 + 1) * (2 * B_err * B_fd) + B_H * C_M1), by positivity,
    B_d, hBd, fun {ε T K₁ K₂ H₂ C_init n₀ n} hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm
      hρ_bd hC_bd hM1_lt hM2 hM2k hinit t ht ↦ ?_⟩
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hK2 : 0 ≤ K₂ := by linarith
  have hH2 : 0 ≤ H₂ := by linarith
  let E_fd := B_fd * (K₂ * ε ^ 2 * H₂)
  have hErr_sm : B_err * (E_fd + E_fd) ≤ I_L / 4 := by
    have : 0 ≤ K₂ * ε ^ 2 * H₂ := by positivity
    nlinarith [mul_nonneg hBe (show 0 ≤ B_fd * (K₂ * ε ^ 2 * H₂) by positivity)]
  have hres := htrack hT hsol (by positivity) (by positivity) (by positivity) hErr_sm hinit_sm
    hρ_bd hC_bd
    ((continuousOn_meanTrait (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol)).mono
      Icc_subset_Ici_self)
    (fun s hs ↦ abs_sub_lt_iff.mp (hM1_lt s hs) |>.symm |> fun ⟨h1, h2⟩ ↦
      ⟨by linarith, by linarith⟩)
    (fun s hs ↦ hM1_d hsol hε1 hK₁ hK₁₂ hH₂ hs.1 (hρ_bd s ⟨hs.1, hs.2.le⟩)
      (hC_bd s ⟨hs.1, hs.2.le⟩) (hM1_lt s ⟨hs.1, hs.2.le⟩).le (hM2 s ⟨hs.1, hs.2.le⟩)
      (hM2k s ⟨hs.1, hs.2.le⟩))
    (fun s hs ↦ abs_traitAverage_f_sub_eval_meanTrait_le_sq hsol hreg hpoly hε1 hK₁ hK₁₂ hH₂ hk₀
      (by omega) hs.1 (hM1_lt s hs).le (hM2 s hs) (hM2k s hs))
    (fun s hs ↦ abs_traitAverage_δ_sub_eval_meanTrait_le_sq hsol hreg hpoly hε1 hK₁ hK₁₂ hH₂ hk₀
      (by omega) hs.1 (hM1_lt s hs).le (hM2 s hs) (hM2k s hs))
    hinit t ht
  refine ⟨hres.1.trans_eq (by dsimp [E_fd]; ring), hres.2.choose, hres.2.choose_spec.1,
    hres.2.choose_spec.2.trans_eq (by dsimp [E_fd]; field_simp [hε.ne']; ring)⟩

/-- Sharp `O(ε ^ 2)` logistic population tracking of `popSize n t` around
`I_fn (meanTrait (traitDist n) t)` with initial boundary-layer relaxation on `[0, T]`. -/
theorem popSize_sub_preyEquil_meanTrait_le
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U ρ_max C_max : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C_track ≥ 0,
      ∀ {ε T K₁ K₂ H₂ C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
        C_small * (K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
        (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T,
          |popSize n t - I_fn (meanTrait (traitDist n) t)| ≤
            |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| *
              Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) + C_track * (K₂ * H₂) * ε ^ 2 := by
  obtain ⟨C_small, hCs, C_track, hCt, _, _, _, _, hmain⟩ :=
    kpp_predatorPrey_meanTrait_aux' hreg heq hpoly hρ hC hk₀ hpk₀
  exact ⟨C_small, hCs, C_track, hCt, fun hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_bd hC_bd
    hM1_lt hM2 hM2k hinit t ht ↦ (hmain hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_bd hC_bd
    hM1_lt hM2 hM2k hinit t ht).1⟩

/-- Time-derivative bound `|dρ| ≤ C₁_ρ * (K₂ * H₂) + (C₂_ρ * C_init) * ε⁻¹ * exp(...)` for
`popSize n` along `IsPredatorPreySolution` on `[0, T]`. -/
theorem abs_deriv_popSize_predatorPrey_le
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U ρ_max C_max : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C₁_ρ ≥ 0, ∃ C₂_ρ ≥ 0,
      ∀ {ε T K₁ K₂ H₂ C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
        C_small * (K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
        (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T, ∃ dρ : ℝ, HasDerivWithinAt (popSize n) dρ (Ici 0) t ∧
          |dρ| ≤ C₁_ρ * (K₂ * H₂) +
            (C₂_ρ * C_init) * ε⁻¹ * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) := by
  obtain ⟨C_small, hCs, _, _, C₁_ρ, hC1, C₂_ρ, hC2, hmain⟩ :=
    kpp_predatorPrey_meanTrait_aux' hreg heq hpoly hρ hC hk₀ hpk₀
  exact ⟨C_small, hCs, C₁_ρ, hC1, C₂_ρ, hC2, fun hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_bd
    hC_bd hM1_lt hM2 hM2k hinit t ht ↦ (hmain hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_bd hC_bd
    hM1_lt hM2 hM2k hinit t ht).2⟩

/-- Time-derivative bound for the moving optimum `predatorPreyOptTrait f x_m n` along a
predator-prey solution on `[0, T]`. -/
theorem abs_deriv_predatorPreyOptTrait_le
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C₁_X ≥ 0, ∃ C₂_X ≥ 0,
      ∀ {ε T K₁ K₂ H₂ C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
        C_small * (K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, |popSize n t - I_fn x_star| < L₂) →
        (∀ t ∈ Icc 0 T, |traitAverage f (traitDist n) t - f x_star| < L₃) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T, ∃ dX : ℝ, HasDerivWithinAt (predatorPreyOptTrait f x_m n) dX (Ici 0) t ∧
          |dX| ≤ C₁_X * (K₂ * H₂) +
            (C₂_X * C_init) * ε⁻¹ * Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) := by
  have hL₁ : 0 < L₁ := (hasPredatorPreyEquilibrium_iff.mp heq).1
  have hL₂ : 0 < L₂ := (hasPredatorPreyConvexity_iff.mp hconv).2.1
  have hL₃ : 0 < L₃ := (hasPredatorPreyConvexity_iff.mp hconv).2.2.1
  let ρ_max : ℝ := |I_fn x_star| + L₂; let C_max : ℝ := |f x_star| + L₃
  obtain ⟨C_small, hCs, C₁_ρ, hC1ρ, C₂_ρ, hC2ρ, hρ_d⟩ := abs_deriv_popSize_predatorPrey_le
    (ρ_max := ρ_max) (C_max := C_max) hreg heq hpoly (by positivity) (by positivity) hk₀ hpk₀
  obtain ⟨C_f, hCf, hf_d⟩ := abs_deriv_traitAverage_f_le
    (ρ_max := ρ_max) (C_max := C_max) hreg hpoly hL₁.le (by positivity) hk₀ hpk₀
  obtain ⟨K_I, hKI, K_C, hKC, hopt⟩ := hasDerivWithinAt_optTrait hreg hconv
  refine ⟨C_small, hCs, K_I * C₁_ρ + K_C * C_f, by positivity, K_I * C₂_ρ, by positivity,
    fun {ε T K₁ K₂ H₂ C_init n₀ n} hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_L2 hC_L3
      hM1_lt hM2 hM2k hinit t ht ↦ ?_⟩
  have hpop_pos := (isPredatorPreySolution_iff.mp hsol).2.2.1
  have hρ_bd : ∀ s ∈ Icc 0 T, popSize n s ≤ ρ_max := fun s hs ↦ by
    have := (le_abs_self (popSize n s - I_fn x_star)).trans (hρ_L2 s hs).le
    linarith [le_abs_self (I_fn x_star)]
  have hC_bd : ∀ s ∈ Icc 0 T, traitAverage f (traitDist n) s ≤ C_max := fun s hs ↦ by
    have := (le_abs_self (traitAverage f (traitDist n) s - f x_star)).trans (hC_L3 s hs).le
    linarith [le_abs_self (f x_star)]
  obtain ⟨dρ, hdρ, hbdρ⟩ := hρ_d hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_bd hC_bd hM1_lt
    hM2 hM2k hinit t ht
  obtain ⟨dC, hdC, hbdC⟩ := hf_d hsol hε1 hK₁ hK₁₂ hH₂ ht.1 (hρ_bd t ht) (hC_bd t ht)
    (hM1_lt t ht).le (hM2 t ht) (hM2k t ht)
  obtain ⟨dI, dCm, hdI, hdCm, hdxm⟩ := hopt (hρ_L2 t ht) (hC_L3 t ht)
    (hpop_pos t ht.1).le (traitAverage_f_nonneg' hsol hreg ht.1) hdρ hdC
  refine ⟨dI * dρ + dCm * dC, ?_, ?_⟩
  · simpa only [predatorPreyOptTrait_def] using hdxm.sub_const _
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hdI hbdρ (abs_nonneg _) hKI
    have h2 := mul_le_mul hdCm hbdC (abs_nonneg _) hKC
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Generic exponentially-weighted integral bound `∫₀ᵗ |X'(s)| exp(-(η / ε²) (t - s)) ds` from
right-derivative bounds `|X'(s)| ≤ A + B ε⁻¹ exp(-(γ / ε²) s)` on `(0, t]`. -/
theorem integral_abs_deriv_mul_exp_le {ε η γ A B t : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    {X : ℝ → ℝ}
    (hX : ∀ s ∈ Ioc 0 t, ∃ d : ℝ, HasDerivWithinAt X d (Ici 0) s ∧
      |d| ≤ A + B * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s)) :
    (∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
      (A / η) * ε ^ 2 + (2 * B / η) * ε := by
  let f : ℝ → ℝ := fun s ↦ |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))
  let g : ℝ → ℝ := fun s ↦
    (A + B * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s)) * Real.exp (-(η / ε ^ 2) * (t - s))
  have hpt : ∀ s ∈ Ioc 0 t, f s ≤ g s := fun s hs ↦ by
    obtain ⟨d, hd, hbd⟩ := hX s hs
    have hder : deriv X s = d := (hd.hasDerivAt (Ici_mem_nhds hs.1)).deriv
    dsimp [f, g]; rw [hder]; exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
  have hg_int : IntegrableOn g (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hf_meas : Measurable f := (continuous_abs.measurable.comp (measurable_deriv X)).mul
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).measurable
  have hf_int : IntegrableOn f (Ioc 0 t) volume := hg_int.mono' hf_meas.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]; exact hpt s hs)
  have hmono := setIntegral_mono_on hf_int hg_int measurableSet_Ioc hpt
  rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht] at hmono
  exact hmono.trans (integral_const_add_inv_eps_exp_mul_exp_le hε hη hγ hA hB ht)

/-- Exponentially-weighted drift integral bound for `predatorPreyOptTrait f x_m n` on `[0, T]`,
verifying `HasControlledOptimumDrift` over finite horizons. -/
theorem integral_abs_deriv_predatorPreyOptTrait_mul_exp_le
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C₁_X ≥ 0, ∃ C₂_X ≥ 0,
      ∀ {ε η T K₁ K₂ H₂ C_init : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 < η → 0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
        C_small * (K₂ * ε ^ 2 * H₂) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (∀ t ∈ Icc 0 T, |popSize n t - I_fn x_star| < L₂) →
        (∀ t ∈ Icc 0 T, |traitAverage f (traitDist n) t - f x_star| < L₃) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        ∀ t ∈ Icc 0 T,
          (∫ s in (0 : ℝ)..t,
            |deriv (predatorPreyOptTrait f x_m n) s| * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
            (C₁_X * (K₂ * H₂) / η) * ε ^ 2 + (2 * (C₂_X * C_init) / η) * ε := by
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨_, hG, hIL, _⟩
  obtain ⟨C_small, hCs, C₁_X, hC1X, C₂_X, hC2X, hX_d⟩ :=
    abs_deriv_predatorPreyOptTrait_le hreg heq hconv hpoly hk₀ hpk₀
  refine ⟨C_small, hCs, C₁_X, hC1X, C₂_X, hC2X,
    fun {ε η T K₁ K₂ H₂ C_init n₀ n} hη hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_L2 hC_L3
      hM1_lt hM2 hM2k hinit t ht ↦ ?_⟩
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hCinit : 0 ≤ C_init := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hinit) hε
  have hK2 : 0 ≤ K₂ := by linarith
  have hH2 : 0 ≤ H₂ := by linarith
  exact integral_abs_deriv_mul_exp_le hε hη (by positivity : 0 < G_star * I_L / 4)
    (by positivity) (by positivity) ht.1 fun s hs ↦
    (hX_d hT hsol hε1 hK₁ hK₁₂ hH₂ hE_sm hinit_sm hρ_L2 hC_L3 hM1_lt hM2 hM2k hinit s
      ⟨hs.1.le, hs.2.trans ht.2⟩) |> fun ⟨dX, hdX, hbd⟩ ↦ ⟨dX, hdX, hbd.trans_eq (by ring)⟩

end Papers.arxiv_2501_07379
