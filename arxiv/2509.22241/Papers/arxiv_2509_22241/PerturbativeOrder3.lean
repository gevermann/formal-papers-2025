module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22241.PerturbativeOrder2
public import Papers.arxiv_2509_22241.PropagatingHighCurrent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Third-Order `O(β³)` Perturbative Velocity, Virial Equivalence, and Lorentz Comparison

Formalization of `O(β³)` velocity solvability, `1 / α³` and `1 / α` parameter splitting with
exact `A₁ = π³ / 16`, virial equivalence, the `eq:v3` sign repair, and Lorentz-profile virial
velocity comparison (`DWcurrent.tex:395-417, 796-805`) for G. Theodorou and S. Komineas,
*Antiferromagnetic domain walls under spin-orbit torque* (`arXiv:2509.22241v2`), constructed
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `g3Rest`, `g3`, `iteratedDeriv_three_perturbative_traveling_ode_zero_eq_zero_iff`,
  `integral_g3_mul_homSol1_eq_zero_iff`: `O(β³)` forcing and solvability condition.
- `integral_g3CoeffA_mul_homSol1`, `v3_pert_param_split`: exact `1 / α²` integral `π / 2` and
  `v₃ = -(π³ / 16 / α³ + A₂ / α)` decomposition.
- `v3Virial`, `v3Virial_eq_v3_pert`, `v3Virial_param_split`: virial `O(β³)` formula, exact
  equivalence with Appendix A solvability, and virial parameter split.
- `erratum_eqv3_sign_disproof`: Case-1 disproof against `eq:v3` (`DWcurrent.tex:804`) showing
  sign mismatch, non-vanishing solvability residual, and discrepancy with `v3Virial`.
- `lorentz_virial_velocity_iff`, `lorentz_virial_velocity_solve_iff`,
  `lorentz_virial_velocity_eq_iff`, `erratum_lorentz_virial_missing_pi_counterexample`: exact
  Lorentz-profile virial velocity with `π` restored and Case-1 counterexample.
- `abs_div_sqrt_one_add_sq_sub_taylor3_le`, `lorentz_velocity_expansion_order3`,
  `iteratedDeriv_lorentz_velocity_zero`, `iteratedDeriv_three_lorentz_velocity_zero`: `O(β³/α³)`
  Taylor expansion of the Lorentz velocity showing exact `A₁ = π³ / 16` match and zero `β³ / α`
  term (`DWcurrent.tex:414-416`).
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory Topology

/-! ### Shared decay and integrability helpers -/

private lemma tendsto_inv_cosh_atTop : Tendsto (fun ξ : ℝ ↦ (Real.cosh ξ)⁻¹) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)).const_mul (2 : ℝ)
  rw [mul_zero] at h
  exact squeeze_zero (fun ξ ↦ (inv_pos.mpr (Real.cosh_pos ξ)).le) inv_cosh_le_two_exp_neg_abs h

private lemma continuous_theta1Canon : Continuous theta1Canon := by
  rw [theta1Canon_def]; exact (contDiff_theta1 1 (Real.pi / 2) (-1)).continuous

private lemma abs_homSol1_le_one (ξ : ℝ) : |homSol1 ξ| ≤ 1 := by
  rw [homSol1_apply, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)

private lemma integrable_mul_homSol1 {f : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f) :
    Integrable (fun ξ : ℝ ↦ f ξ * homSol1 ξ) :=
  hf.norm.mono' (hc.mul (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_homSol1_le_one ξ))

private lemma continuous_deriv_theta2 (α : ℝ) : Continuous (deriv (theta2 α)) := by
  rw [show deriv (theta2 α) = fun ξ ↦ (Real.pi / (2 * α)) ^ 2 * deriv phiA ξ +
      deriv theta2Free ξ from funext (deriv_theta2 α)]
  exact (continuous_const.mul ((contDiff_phiA (n := 1)).continuous_deriv (by norm_num))).add
    (continuous_iff_continuousAt.mpr fun ξ ↦ (theta2Free_vop.2.1 ξ).continuousAt)

/-! ### `O(β³)` perturbation, `v₃` solvability, virial identity, and `eq:v3` sign repair -/

/-- Parameter-dependent `O(β³)` remainder forcing `g₃,rest(α, ξ)` (`DWcurrent.tex:798`). -/
noncomputable def g3Rest (α ξ : ℝ) : ℝ :=
  (Real.pi / (2 * α)) ^ 2 * iteratedDeriv 2 theta1Canon ξ -
    α * (Real.pi / (2 * α)) * deriv (theta2 α) ξ -
    2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2 α ξ -
    (2 / 3) * Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3

/-- Full `O(β³)` forcing `g₃(α, v₃, ξ) = g₃,rest(α, ξ) - α v₃ Θ₀'(ξ)` (`DWcurrent.tex:798`). -/
noncomputable def g3 (α v₃ ξ : ℝ) : ℝ := g3Rest α ξ - α * v₃ * deriv theta0Canon ξ

lemma g3Rest_apply (α ξ : ℝ) : g3Rest α ξ =
    (Real.pi / (2 * α)) ^ 2 * iteratedDeriv 2 theta1Canon ξ -
      α * (Real.pi / (2 * α)) * deriv (theta2 α) ξ -
      2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2 α ξ -
      (2 / 3) * Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3 := by rw [g3Rest]

lemma g3_apply (α v₃ ξ : ℝ) : g3 α v₃ ξ = g3Rest α ξ - α * v₃ * deriv theta0Canon ξ := by rw [g3]

/-- Order `O(β³)` perturbation third derivative of the traveling-wave ODE. -/
theorem iteratedDeriv_three_perturbative_traveling_ode_zero
    (α v₁ v₃ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' Θ₂ Θ₂' Θ₂'' Θ₃ Θ₃' Θ₃'' : ℝ) :
    iteratedDeriv 3 (fun β : ℝ ↦
        (1 - (β * v₁ + β ^ 3 * v₃) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'' + β ^ 3 * Θ₃'') +
          α * (β * v₁ + β ^ 3 * v₃) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂' + β ^ 3 * Θ₃') -
          (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂ + β ^ 3 * Θ₃)) + β) 0 =
      6 * (Θ₃'' - Real.cos (2 * Θ₀) * Θ₃ -
        (v₁ ^ 2 * Θ₁'' - α * v₃ * Θ₀' - α * v₁ * Θ₂' -
          2 * Real.sin (2 * Θ₀) * Θ₁ * Θ₂ - (2 / 3) * Real.cos (2 * Θ₀) * Θ₁ ^ 3)) := by
  let p (a0 a1 a2 a3 β : ℝ) : ℝ := a0 + β * a1 + β ^ 2 * a2 + β ^ 3 * a3
  let p1 (a1 a2 a3 β : ℝ) : ℝ := a1 + 2 * β * a2 + 3 * β ^ 2 * a3
  let p2 (a2 a3 β : ℝ) : ℝ := 2 * a2 + 6 * β * a3
  have hp : ∀ a0 a1 a2 a3 β, HasDerivAt (p a0 a1 a2 a3) (p1 a1 a2 a3 β) β := fun a0 a1 a2 a3 β ↦
    (((((hasDerivAt_id β).mul_const a1).const_add a0).fun_add
      ((hasDerivAt_pow 2 β).mul_const a2)).fun_add
      ((hasDerivAt_pow 3 β).mul_const a3)).congr_deriv (by dsimp [p, p1]; ring)
  have hp1 : ∀ a1 a2 a3 β, HasDerivAt (p1 a1 a2 a3) (p2 a2 a3 β) β := fun a1 a2 a3 β ↦
    ((((hasDerivAt_id β).const_mul 2).mul_const a2).const_add a1 |>.fun_add
      (((hasDerivAt_pow 2 β).const_mul 3).mul_const a3)).congr_deriv (by dsimp [p1, p2]; ring)
  have hp2 : ∀ a2 a3, HasDerivAt (p2 a2 a3) (6 * a3) 0 := fun a2 a3 ↦
    ((((hasDerivAt_id (0 : ℝ)).const_mul 6).mul_const a3).const_add (2 * a2)).congr_deriv (by ring)
  let F1 : ℝ → ℝ := fun β ↦
    (-2 * p 0 v₁ 0 v₃ β * p1 v₁ 0 v₃ β) * p Θ₀'' Θ₁'' Θ₂'' Θ₃'' β +
      (1 - p 0 v₁ 0 v₃ β ^ 2) * p1 Θ₁'' Θ₂'' Θ₃'' β +
      α * (p1 v₁ 0 v₃ β * p Θ₀' Θ₁' Θ₂' Θ₃' β + p 0 v₁ 0 v₃ β * p1 Θ₁' Θ₂' Θ₃' β) -
      Real.cos (2 * p Θ₀ Θ₁ Θ₂ Θ₃ β) * p1 Θ₁ Θ₂ Θ₃ β + 1
  have hF : ∀ β, HasDerivAt (fun β : ℝ ↦
      (1 - (β * v₁ + β ^ 3 * v₃) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'' + β ^ 3 * Θ₃'') +
        α * (β * v₁ + β ^ 3 * v₃) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂' + β ^ 3 * Θ₃') -
        (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂ + β ^ 3 * Θ₃)) + β) (F1 β) β := fun β ↦ by
    have hv : HasDerivAt (fun t ↦ t * v₁ + t ^ 3 * v₃) (p1 v₁ 0 v₃ β) β := by
      simpa only [p, zero_add, mul_zero, add_zero] using hp 0 v₁ 0 v₃ β
    have h1 := ((hv.fun_pow 2).const_sub 1).fun_mul (hp Θ₀'' Θ₁'' Θ₂'' Θ₃'' β)
    have h2 := (hv.const_mul α).fun_mul (hp Θ₀' Θ₁' Θ₂' Θ₃' β)
    have h3 := ((Real.hasDerivAt_sin (2 * p Θ₀ Θ₁ Θ₂ Θ₃ β)).comp β
      ((hp Θ₀ Θ₁ Θ₂ Θ₃ β).const_mul 2)).const_mul (1 / 2 : ℝ)
    rw [Function.comp_def] at h3
    refine (((h1.fun_add h2).fun_sub h3).fun_add (hasDerivAt_id β)).congr_deriv ?_
    dsimp [F1, p]; ring
  let F2 : ℝ → ℝ := fun β ↦
    (-2 * p1 v₁ 0 v₃ β * p1 v₁ 0 v₃ β - 2 * p 0 v₁ 0 v₃ β * p2 0 v₃ β) * p Θ₀'' Θ₁'' Θ₂'' Θ₃'' β +
      (-2 * p 0 v₁ 0 v₃ β * p1 v₁ 0 v₃ β) * p1 Θ₁'' Θ₂'' Θ₃'' β +
      (-2 * p 0 v₁ 0 v₃ β * p1 v₁ 0 v₃ β) * p1 Θ₁'' Θ₂'' Θ₃'' β +
      (1 - p 0 v₁ 0 v₃ β ^ 2) * p2 Θ₂'' Θ₃'' β +
      α * (p2 0 v₃ β * p Θ₀' Θ₁' Θ₂' Θ₃' β + 2 * p1 v₁ 0 v₃ β * p1 Θ₁' Θ₂' Θ₃' β +
        p 0 v₁ 0 v₃ β * p2 Θ₂' Θ₃' β) +
      2 * Real.sin (2 * p Θ₀ Θ₁ Θ₂ Θ₃ β) * p1 Θ₁ Θ₂ Θ₃ β ^ 2 -
      Real.cos (2 * p Θ₀ Θ₁ Θ₂ Θ₃ β) * p2 Θ₂ Θ₃ β
  have hF1 : ∀ β, HasDerivAt F1 (F2 β) β := fun β ↦ by
    have h1 := (((hp 0 v₁ 0 v₃ β).const_mul (-2)).fun_mul (hp1 v₁ 0 v₃ β)).fun_mul
      (hp Θ₀'' Θ₁'' Θ₂'' Θ₃'' β)
    have h2 := (((hp 0 v₁ 0 v₃ β).fun_pow 2).const_sub 1).fun_mul (hp1 Θ₁'' Θ₂'' Θ₃'' β)
    have h3 := (((hp1 v₁ 0 v₃ β).fun_mul (hp Θ₀' Θ₁' Θ₂' Θ₃' β)).fun_add
      ((hp 0 v₁ 0 v₃ β).fun_mul (hp1 Θ₁' Θ₂' Θ₃' β))).const_mul α
    have hcos := (Real.hasDerivAt_cos (2 * p Θ₀ Θ₁ Θ₂ Θ₃ β)).comp β
      ((hp Θ₀ Θ₁ Θ₂ Θ₃ β).const_mul 2)
    rw [Function.comp_def] at hcos
    have h4 := hcos.fun_mul (hp1 Θ₁ Θ₂ Θ₃ β)
    refine ((((h1.fun_add h2).fun_add h3).fun_sub h4).add_const 1).congr_deriv ?_
    dsimp [F2]; ring
  have hF2 : HasDerivAt F2 (6 * (Θ₃'' - Real.cos (2 * Θ₀) * Θ₃ -
      (v₁ ^ 2 * Θ₁'' - α * v₃ * Θ₀' - α * v₁ * Θ₂' -
        2 * Real.sin (2 * Θ₀) * Θ₁ * Θ₂ - (2 / 3) * Real.cos (2 * Θ₀) * Θ₁ ^ 3))) 0 := by
    have hs1 := ((((hp1 v₁ 0 v₃ 0).const_mul (-2)).fun_mul (hp1 v₁ 0 v₃ 0)).fun_sub
      (((hp 0 v₁ 0 v₃ 0).const_mul 2).fun_mul (hp2 0 v₃))).fun_mul (hp Θ₀'' Θ₁'' Θ₂'' Θ₃'' 0)
    have hs2 := (((hp 0 v₁ 0 v₃ 0).const_mul (-2)).fun_mul (hp1 v₁ 0 v₃ 0)).fun_mul
      (hp1 Θ₁'' Θ₂'' Θ₃'' 0)
    have hs3 := (((hp 0 v₁ 0 v₃ 0).fun_pow 2).const_sub 1).fun_mul (hp2 Θ₂'' Θ₃'')
    have hs4 := (((hp2 0 v₃).fun_mul (hp Θ₀' Θ₁' Θ₂' Θ₃' 0)).fun_add
      (((hp1 v₁ 0 v₃ 0).const_mul 2).fun_mul (hp1 Θ₁' Θ₂' Θ₃' 0)) |>.fun_add
      ((hp 0 v₁ 0 v₃ 0).fun_mul (hp2 Θ₂' Θ₃'))).const_mul α
    have hsin := ((Real.hasDerivAt_sin (2 * p Θ₀ Θ₁ Θ₂ Θ₃ 0)).comp 0
      ((hp Θ₀ Θ₁ Θ₂ Θ₃ 0).const_mul 2)).const_mul 2
    rw [Function.comp_def] at hsin
    have hs5 := hsin.fun_mul ((hp1 Θ₁ Θ₂ Θ₃ 0).fun_pow 2)
    have hcos := (Real.hasDerivAt_cos (2 * p Θ₀ Θ₁ Θ₂ Θ₃ 0)).comp 0
      ((hp Θ₀ Θ₁ Θ₂ Θ₃ 0).const_mul 2)
    rw [Function.comp_def] at hcos
    have hs6 := hcos.fun_mul (hp2 Θ₂ Θ₃)
    refine ((((((hs1.fun_add hs2).fun_add hs2).fun_add hs3).fun_add hs4).fun_add
      hs5).fun_sub hs6).congr_deriv ?_
    simp only [p, p1, p2, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0)]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun β : ℝ ↦
        (1 - (β * v₁ + β ^ 3 * v₃) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'' + β ^ 3 * Θ₃'') +
          α * (β * v₁ + β ^ 3 * v₃) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂' + β ^ 3 * Θ₃') -
          (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂ + β ^ 3 * Θ₃)) + β) = F1 from
      funext fun β ↦ (hF β).deriv,
    show deriv F1 = F2 from funext fun β ↦ (hF1 β).deriv, hF2.deriv]

theorem iteratedDeriv_three_perturbative_traveling_ode_zero_eq_zero_iff
    (α v₁ v₃ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' Θ₂ Θ₂' Θ₂'' Θ₃ Θ₃' Θ₃'' : ℝ) :
    iteratedDeriv 3 (fun β : ℝ ↦
        (1 - (β * v₁ + β ^ 3 * v₃) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'' + β ^ 3 * Θ₃'') +
          α * (β * v₁ + β ^ 3 * v₃) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂' + β ^ 3 * Θ₃') -
          (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂ + β ^ 3 * Θ₃)) + β) 0 = 0 ↔
      Θ₃'' - Real.cos (2 * Θ₀) * Θ₃ = v₁ ^ 2 * Θ₁'' - α * v₃ * Θ₀' - α * v₁ * Θ₂' -
        2 * Real.sin (2 * Θ₀) * Θ₁ * Θ₂ - (2 / 3) * Real.cos (2 * Θ₀) * Θ₁ ^ 3 := by
  rw [iteratedDeriv_three_perturbative_traveling_ode_zero]; constructor <;> intro h <;> linarith

theorem g3Rest_neg (α ξ : ℝ) : g3Rest α (-ξ) = g3Rest α ξ := by
  have hid : iteratedDeriv 2 theta1Canon (-ξ) = iteratedDeriv 2 theta1Canon ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hdiff : ∀ x, DifferentiableAt ℝ (deriv theta1Canon) x :=
      fun x ↦ (hasDerivAt_deriv_theta1Canon x).differentiableAt
    have hd1 := ((hdiff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_id ξ).neg).deriv
    have h2 := ((hdiff ξ).hasDerivAt.fun_neg).deriv
    rw [Function.comp_def, show (fun x ↦ deriv theta1Canon (-x)) = fun x ↦ -deriv theta1Canon x
      from funext deriv_theta1Canon_neg] at hd1
    rw [hd1] at h2; linarith
  rw [g3Rest_apply, g3Rest_apply, hid, deriv_theta2_neg, sin_two_mul_theta0Canon_neg,
    theta1Canon_neg, theta2_neg, show Real.cos (2 * theta0Canon (-ξ)) =
      Real.cos (2 * theta0Canon ξ) by
        rw [cos_two_mul_theta0Canon, cos_two_mul_theta0Canon, Real.cosh_neg]]
  ring

theorem g3_neg (α v₃ ξ : ℝ) : g3 α v₃ (-ξ) = g3 α v₃ ξ := by
  rw [g3_apply, g3_apply, g3Rest_neg, deriv_theta0Canon, deriv_theta0Canon, Real.cosh_neg]

private lemma integrable_sin_t1_mul_homSol1 {f : ℝ → ℝ} (hf : Continuous f)
    (hbd : ∃ C > 0, ∀ ξ : ℝ, |f ξ| ≤ C * Real.exp (-(1 / 4 * |ξ|))) :
    Integrable (fun ξ : ℝ ↦ Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * f ξ * homSol1 ξ) := by
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  obtain ⟨C, _, hC⟩ := hbd
  refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (M * C)).mono' ((((Real.continuous_sin.comp (continuous_const.mul
      (contDiff_theta0Canon (n := 0)).continuous)).mul continuous_theta1Canon).mul hf).mul
      (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h1 := mul_le_mul (Real.abs_sin_le_one (2 * theta0Canon ξ)) (hM ξ) (abs_nonneg _)
        zero_le_one
      have h2 := mul_le_mul h1 (hC ξ) (abs_nonneg _) (by positivity)
      exact (mul_le_mul h2 (abs_homSol1_le_one ξ) (abs_nonneg _) (by positivity)).trans_eq
        (by ring))

private lemma integrable_g3Rest_parts (α : ℝ) :
    Integrable (fun ξ : ℝ ↦ iteratedDeriv 2 theta1Canon ξ * homSol1 ξ) ∧
    Integrable (fun ξ : ℝ ↦ deriv (theta2 α) ξ * homSol1 ξ) ∧
    Integrable (fun ξ : ℝ ↦ Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2 α ξ * homSol1 ξ) ∧
    Integrable (fun ξ : ℝ ↦ Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3 * homSol1 ξ) := by
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  have ht1 : Continuous fun ξ : ℝ ↦ iteratedDeriv 2 theta1Canon ξ := by
    rw [show iteratedDeriv 2 theta1Canon = fun ξ ↦
        (1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta1Canon ξ - 1 + (Real.pi / 2) * (Real.cosh ξ)⁻¹ from
      funext fun ξ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one,
        (hasDerivAt_deriv_theta1Canon ξ).deriv]]
    exact ((continuous_const.sub (continuous_const.mul
      ((Real.continuous_cosh.inv₀ fun ξ ↦ (Real.cosh_pos ξ).ne').pow 2))).mul
      continuous_theta1Canon).sub continuous_const |>.add
      (continuous_const.mul (Real.continuous_cosh.inv₀ fun ξ ↦ (Real.cosh_pos ξ).ne'))
  have h1 : Integrable (fun ξ : ℝ ↦ iteratedDeriv 2 theta1Canon ξ * homSol1 ξ) :=
    integrable_mul_homSol1 (integrable_deriv_deriv_theta1Canon.congr
      (Eventually.of_forall fun ξ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one])) ht1
  have h2 : Integrable (fun ξ : ℝ ↦ deriv (theta2 α) ξ * homSol1 ξ) :=
    integrable_mul_homSol1 (integrable_deriv_theta2 α) (continuous_deriv_theta2 α)
  have ht2c : Continuous (theta2 α) := by
    rw [theta2_def]
    exact (continuous_const.mul (contDiff_phiA (n := 0)).continuous).add
      ((isSecondOrderLinearSol_iff _ _ _).mp isSecondOrderLinearSol_theta2Free).1.continuous
  have h3 := integrable_sin_t1_mul_homSol1 ht2c
    (let ⟨C, hC, h⟩ := theta2_exp_bound α; ⟨C, hC, fun ξ ↦ (h ξ).1⟩)
  have h4 : Integrable (fun ξ : ℝ ↦ Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3 * homSol1 ξ) :=
    (integrable_inv_cosh.const_mul (M ^ 3)).mono'
      (((Real.continuous_cos.comp (continuous_const.mul (contDiff_theta0Canon (n :=
        0)).continuous)).mul (continuous_theta1Canon.pow 3)).mul
        (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, homSol1_apply,
          abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (Real.abs_cos_le_one _)
          (pow_le_pow_left₀ (abs_nonneg _) (hM ξ) 3) (by positivity) zero_le_one)
          (by positivity)).trans_eq (by ring))
  exact ⟨h1, h2, h3, h4⟩

theorem integrable_g3Rest_mul_homSol1 (α : ℝ) :
    Integrable (fun ξ : ℝ ↦ g3Rest α ξ * homSol1 ξ) := by
  obtain ⟨h1, h2, h3, h4⟩ := integrable_g3Rest_parts α
  simp_rw [g3Rest_apply, sub_mul]
  exact (((h1.const_mul ((Real.pi / (2 * α)) ^ 2)).congr (Eventually.of_forall fun ξ ↦ by ring)).sub
    ((h2.const_mul (α * (Real.pi / (2 * α)))).congr (Eventually.of_forall fun ξ ↦ by ring))).sub
    ((h3.const_mul 2).congr (Eventually.of_forall fun ξ ↦ by ring)) |>.sub
    ((h4.const_mul (2 / 3)).congr (Eventually.of_forall fun ξ ↦ by ring))

theorem integral_g3_mul_homSol1_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (v₃ : ℝ) :
    (∫ ξ : ℝ, g3 α v₃ ξ * homSol1 ξ = 0) ↔
      v₃ = -(1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ := by
  have hint3 : Integrable (fun ξ : ℝ ↦ α * v₃ * deriv theta0Canon ξ * homSol1 ξ) := by
    simp_rw [deriv_theta0Canon, homSol1_apply]
    exact (integrable_inv_cosh_sq.const_mul (-(α * v₃))).congr
      (Eventually.of_forall fun ξ ↦ by ring)
  simp_rw [g3_apply, sub_mul]
  rw [integral_sub (integrable_g3Rest_mul_homSol1 α) hint3,
    show (fun ξ : ℝ ↦ α * v₃ * deriv theta0Canon ξ * homSol1 ξ) =
        fun ξ ↦ -(α * v₃) * (Real.cosh ξ)⁻¹ ^ 2 from funext fun ξ ↦ by
      rw [deriv_theta0Canon, homSol1_apply]; ring,
    integral_const_mul, integral_inv_cosh_sq]
  constructor <;> intro h
  · field_simp [hα]; linarith
  · rw [h]; field_simp [hα]; ring

private noncomputable def g3CoeffL1 (ξ : ℝ) : ℝ :=
  Real.cos (2 * theta0Canon ξ) * theta1Canon ξ - 1 + (Real.pi / 2) * homSol1 ξ

private noncomputable def g3CoeffF (ξ : ℝ) : ℝ :=
  -deriv theta1Canon ξ * deriv theta0Canon ξ + deriv theta1Canon ξ * deriv phiA ξ -
    g3CoeffL1 ξ * phiA ξ + (Real.pi / 2) * homSol1 ξ * phiA ξ

private lemma g3CoeffF_hasDerivAt (ξ : ℝ) :
    HasDerivAt g3CoeffF ((deriv (deriv theta1Canon) ξ - (Real.pi / 2) * deriv phiA ξ -
      2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * phiA ξ) * homSol1 ξ +
      Real.pi * deriv phiA ξ * homSol1 ξ) ξ := by
  have hL1_eq : ∀ x, deriv (deriv theta1Canon) x = g3CoeffL1 x := fun x ↦ by
    dsimp [g3CoeffL1]; rw [(hasDerivAt_deriv_theta1Canon x).deriv, cos_two_mul_theta0Canon,
      homSol1_apply]
  have hL1 : HasDerivAt g3CoeffL1 (-2 * Real.sin (2 * theta0Canon ξ) * deriv theta0Canon ξ *
      theta1Canon ξ + Real.cos (2 * theta0Canon ξ) * deriv theta1Canon ξ +
      (Real.pi / 2) * deriv homSol1 ξ) ξ := by
    have ht1 : HasDerivAt theta1Canon (deriv theta1Canon ξ) ξ := by
      rw [theta1Canon_def]
      exact ((contDiff_theta1 1 (Real.pi / 2) (-1)).differentiable (by norm_num) ξ).hasDerivAt
    have hc : HasDerivAt (fun x ↦ Real.cos (2 * theta0Canon x))
        (-Real.sin (2 * theta0Canon ξ) * (2 * deriv theta0Canon ξ)) ξ :=
      ((hasDerivAt_theta0Canon ξ).const_mul 2).cos.congr_deriv (by rw [deriv_theta0Canon])
    have hp : HasDerivAt (fun x ↦ (Real.pi / 2) * homSol1 x) ((Real.pi / 2) * deriv homSol1 ξ) ξ :=
      ((hasDerivAt_homSol1 ξ).congr_deriv (deriv_homSol1 ξ).symm).const_mul _
    exact ((hc.fun_mul ht1).sub_const 1).fun_add hp |>.congr_deriv (by ring)
  have hphi := (hasDerivAt_phiA ξ).congr_deriv (deriv_phiA ξ).symm
  refine (((((hasDerivAt_deriv_theta1Canon ξ).fun_neg.fun_mul
      (hasDerivAt_deriv_theta0Canon ξ)).fun_add
      ((hasDerivAt_deriv_theta1Canon ξ).fun_mul (hasDerivAt_deriv_phiA ξ))).fun_sub
    (hL1.fun_mul hphi)).fun_add
    ((((hasDerivAt_homSol1 ξ).congr_deriv (deriv_homSol1 ξ).symm).const_mul (Real.pi / 2)).fun_mul
      hphi)).congr_deriv ?_
  rw [hL1_eq ξ]; dsimp [g3CoeffL1]
  rw [deriv_theta0Canon, homSol1_apply, cos_two_mul_theta0Canon]; ring

private lemma integrable_g3CoeffA_mul_homSol1 :
    Integrable (fun ξ : ℝ ↦ (deriv (deriv theta1Canon) ξ - (Real.pi / 2) * deriv phiA ξ -
      2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * phiA ξ) * homSol1 ξ) := by
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  have h1 : Integrable (fun ξ : ℝ ↦ deriv (deriv theta1Canon) ξ * homSol1 ξ) :=
    integrable_mul_homSol1 integrable_deriv_deriv_theta1Canon
      (continuous_iff_continuousAt.mpr fun ξ ↦ by
        rw [show deriv (deriv theta1Canon) = fun x ↦
            (1 - 2 * (Real.cosh x)⁻¹ ^ 2) * theta1Canon x - 1 + (Real.pi / 2) * (Real.cosh x)⁻¹
          from funext fun x ↦ (hasDerivAt_deriv_theta1Canon x).deriv]
        exact (((continuous_const.sub (continuous_const.mul
          ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2))).mul
          continuous_theta1Canon).sub continuous_const |>.add
          (continuous_const.mul (Real.continuous_cosh.inv₀ fun x ↦
            (Real.cosh_pos x).ne'))).continuousAt)
  have h3 : Integrable (fun ξ : ℝ ↦
      Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * phiA ξ * homSol1 ξ) :=
    (integrable_one_add_abs_mul_inv_cosh_sq.const_mul (M / 2)).mono'
      ((((Real.continuous_sin.comp (continuous_const.mul
        (contDiff_theta0Canon (n := 0)).continuous)).mul continuous_theta1Canon).mul
        (contDiff_phiA (n := 0)).continuous).mul
        (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, phiA_apply, homSol1_apply, neg_mul,
          neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
        calc |Real.sin (2 * theta0Canon ξ)| * |theta1Canon ξ| *
              ((1 / 2) * |ξ| * (Real.cosh ξ)⁻¹) * (Real.cosh ξ)⁻¹
            ≤ 1 * M * ((1 / 2) * (1 + |ξ|) * (Real.cosh ξ)⁻¹) * (Real.cosh ξ)⁻¹ := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact hM ξ
              · linarith
          _ = (M / 2) * ((1 + |ξ|) * (Real.cosh ξ)⁻¹ ^ 2) := by ring)
  simp_rw [sub_mul]
  exact (h1.sub ((integrable_deriv_phiA_mul_homSol1.const_mul (Real.pi / 2)).congr
    (Eventually.of_forall fun ξ ↦ by ring))).sub
    ((h3.const_mul 2).congr (Eventually.of_forall fun ξ ↦ by ring))

private lemma g3CoeffF_tendsto : Tendsto g3CoeffF atTop (𝓝 0) ∧ Tendsto g3CoeffF atBot (𝓝 0) := by
  have hphi_lim : Tendsto (fun ξ : ℝ ↦ |ξ| * (Real.cosh ξ)⁻¹) atTop (𝓝 0) := by
    have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      tendsto_abs_atTop_atTop).const_mul (2 : ℝ)
    rw [mul_zero] at hlim
    have hlim2 : Tendsto (fun ξ : ℝ ↦ 2 * (|ξ| * Real.exp (-|ξ|))) atTop (𝓝 0) :=
      hlim.congr fun ξ ↦ by dsimp only [Function.comp_def]; rw [pow_one]
    refine squeeze_zero (fun ξ ↦ by positivity) (fun ξ ↦ ?_) hlim2
    calc |ξ| * (Real.cosh ξ)⁻¹ ≤ |ξ| * (2 * Real.exp (-|ξ|)) := by
          gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
      _ = 2 * (|ξ| * Real.exp (-|ξ|)) := by ring
  have hphi0_top : Tendsto phiA atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hphi_lim
    rw [Real.norm_eq_abs, phiA_apply, homSol1_apply, neg_mul, neg_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ (1 / 2 : ℝ) * |ξ| * (Real.cosh ξ)⁻¹)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh ξ))
    linarith [mul_nonneg (abs_nonneg ξ) (inv_pos.mpr (Real.cosh_pos ξ)).le]
  have hdphi_top : Tendsto (deriv phiA) atTop (𝓝 0) := by
    have hlim := tendsto_inv_cosh_atTop.add hphi_lim
    rw [add_zero] at hlim
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, deriv_phiA, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    have h1x : |(1 / 2) * ξ * Real.tanh ξ - 1 / 2| ≤ 1 + |ξ| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht := mul_le_of_le_one_right (abs_nonneg ξ) (Real.abs_tanh_lt_one ξ).le
      linarith [abs_nonneg ξ]
    rw [show (Real.cosh ξ)⁻¹ + |ξ| * (Real.cosh ξ)⁻¹ = (1 + |ξ|) * (Real.cosh ξ)⁻¹ by ring]
    gcongr
  have ht0_top : Tendsto (deriv theta0Canon) atTop (𝓝 0) := by
    have h0 := tendsto_inv_cosh_atTop.neg; rw [neg_zero] at h0
    exact h0.congr fun ξ ↦ (deriv_theta0Canon ξ).symm
  have hhom1_top : Tendsto homSol1 atTop (𝓝 0) :=
    tendsto_inv_cosh_atTop.congr fun ξ ↦ (homSol1_apply ξ).symm
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  have hL1_top : Tendsto (fun ξ : ℝ ↦ g3CoeffL1 ξ * phiA ξ) atTop (𝓝 0) := by
    have hlim := hphi0_top.norm.const_mul (M + 1 + Real.pi / 2)
    rw [norm_zero, mul_zero] at hlim
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hc : |Real.cos (2 * theta0Canon ξ) * theta1Canon ξ| ≤ M := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (hM ξ) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M)
    have hh : |(Real.pi / 2) * homSol1 ξ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_homSol1_le_one ξ)
    have hLbd : |g3CoeffL1 ξ| ≤ M + 1 + Real.pi / 2 := by
      dsimp [g3CoeffL1]
      linarith [abs_add_le (Real.cos (2 * theta0Canon ξ) * theta1Canon ξ - 1)
        ((Real.pi / 2) * homSol1 ξ),
        abs_sub (Real.cos (2 * theta0Canon ξ) * theta1Canon ξ) 1, show |(1 : ℝ)| = 1 from abs_one]
    exact mul_le_mul_of_nonneg_right hLbd (abs_nonneg _)
  have htop : Tendsto g3CoeffF atTop (𝓝 0) := by
    have h := (((tendsto_deriv_theta1Canon_atTop.neg.mul ht0_top).add
      (tendsto_deriv_theta1Canon_atTop.mul hdphi_top)).sub hL1_top).add
      ((hhom1_top.const_mul (Real.pi / 2)).mul hphi0_top)
    rw [show -(0 : ℝ) * 0 + 0 * 0 - 0 + Real.pi / 2 * 0 * 0 = 0 by ring] at h
    exact h.congr fun ξ ↦ rfl
  have hFneg : ∀ ξ, g3CoeffF (-ξ) = -g3CoeffF ξ := fun ξ ↦ by
    have hL1neg : g3CoeffL1 (-ξ) = g3CoeffL1 ξ := by
      dsimp [g3CoeffL1]; simp only [cos_two_mul_theta0Canon, Real.cosh_neg, theta1Canon_neg,
        homSol1_neg]
    dsimp [g3CoeffF]; rw [deriv_theta1Canon_neg, deriv_theta0Canon, deriv_theta0Canon,
      Real.cosh_neg, deriv_phiA_neg, hL1neg, phiA_neg, homSol1_neg]; ring
  have hbot := htop.neg.comp tendsto_neg_atBot_atTop
  rw [neg_zero] at hbot
  exact ⟨htop, hbot.congr fun ξ ↦ by dsimp only [Function.comp_def]; rw [hFneg, neg_neg]⟩

/-- Exact `1 / α²` coefficient evaluation (`DWcurrent.tex:406`): `∫ g₃,A(ξ) sech(ξ) dξ = π / 2`. -/
theorem integral_g3CoeffA_mul_homSol1 :
    ∫ ξ : ℝ, (deriv (deriv theta1Canon) ξ - (Real.pi / 2) * deriv phiA ξ -
      2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * phiA ξ) * homSol1 ξ = Real.pi / 2 := by
  have hint_phi : Integrable (fun ξ : ℝ ↦ Real.pi * deriv phiA ξ * homSol1 ξ) :=
    (integrable_deriv_phiA_mul_homSol1.const_mul Real.pi).congr
      (Eventually.of_forall fun ξ ↦ by ring)
  have hres := integral_of_hasDerivAt_of_tendsto g3CoeffF_hasDerivAt
    (integrable_g3CoeffA_mul_homSol1.add hint_phi) g3CoeffF_tendsto.2 g3CoeffF_tendsto.1
  rw [integral_add integrable_g3CoeffA_mul_homSol1 hint_phi,
    show (fun ξ : ℝ ↦ Real.pi * deriv phiA ξ * homSol1 ξ) =
        fun ξ ↦ Real.pi * (deriv phiA ξ * homSol1 ξ) from funext fun ξ ↦ by ring,
    integral_const_mul, integral_deriv_phiA_mul_homSol1] at hres
  linarith

theorem v3_pert_param_split {α : ℝ} (hα : α ≠ 0) :
    -(1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ =
      -(Real.pi ^ 3 / 16 / α ^ 3 + ((1 / 2) * ∫ ξ : ℝ,
        (-(Real.pi / 2) * deriv theta2Free ξ -
          2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2Free ξ -
          (2 / 3) * Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3) * homSol1 ξ) / α) := by
  have hfree_int : Integrable (fun ξ : ℝ ↦
      (-(Real.pi / 2) * deriv theta2Free ξ -
        2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2Free ξ -
        (2 / 3) * Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3) * homSol1 ξ) := by
    obtain ⟨_, _, _, h4⟩ := integrable_g3Rest_parts α
    have hc_t2f : Continuous theta2Free :=
      ((isSecondOrderLinearSol_iff _ _ _).mp isSecondOrderLinearSol_theta2Free).1.continuous
    have h2 : Integrable (fun ξ : ℝ ↦ deriv theta2Free ξ * homSol1 ξ) :=
      integrable_mul_homSol1 integrable_deriv_theta2Free
        (continuous_iff_continuousAt.mpr fun ξ ↦ (theta2Free_vop.2.1 ξ).continuousAt)
    have h3 := integrable_sin_t1_mul_homSol1 hc_t2f
      (let ⟨C, hC, h⟩ := theta2Free_exp_bound; ⟨C, hC, fun ξ ↦ (h ξ).1⟩)
    simp_rw [sub_mul]
    exact (((h2.const_mul (-(Real.pi / 2))).congr (Eventually.of_forall fun ξ ↦ by ring)).sub
      ((h3.const_mul 2).congr (Eventually.of_forall fun ξ ↦ by ring))).sub
      ((h4.const_mul (2 / 3)).congr (Eventually.of_forall fun ξ ↦ by ring))
  have hsplit : (fun ξ : ℝ ↦ g3Rest α ξ * homSol1 ξ) = fun ξ ↦
      (Real.pi / (2 * α)) ^ 2 * ((deriv (deriv theta1Canon) ξ - (Real.pi / 2) * deriv phiA ξ -
        2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * phiA ξ) * homSol1 ξ) +
      (-(Real.pi / 2) * deriv theta2Free ξ -
        2 * Real.sin (2 * theta0Canon ξ) * theta1Canon ξ * theta2Free ξ -
        (2 / 3) * Real.cos (2 * theta0Canon ξ) * theta1Canon ξ ^ 3) * homSol1 ξ := by
    funext ξ
    rw [g3Rest_apply, theta2_apply, deriv_theta2 α ξ, iteratedDeriv_succ, iteratedDeriv_one]
    field_simp [hα]; ring
  rw [hsplit, integral_add (integrable_g3CoeffA_mul_homSol1.const_mul _) hfree_int,
    integral_const_mul, integral_g3CoeffA_mul_homSol1]
  field_simp [hα]; ring

/-- `O(β³)` virial velocity correction (`DWcurrent.tex:398`):
`v₃,vir(α) = -(π / (4α)) ∫ (Θ₁'² + 2 Θ₀' Θ₂') dξ`. -/
noncomputable def v3Virial (α : ℝ) : ℝ :=
  -(Real.pi / (4 * α)) * ∫ ξ : ℝ, (deriv theta1Canon ξ ^ 2 +
    2 * deriv theta0Canon ξ * deriv (theta2 α) ξ)

lemma v3Virial_apply (α : ℝ) : v3Virial α = -(Real.pi / (4 * α)) *
    ∫ ξ : ℝ, (deriv theta1Canon ξ ^ 2 + 2 * deriv theta0Canon ξ * deriv (theta2 α) ξ) := by
  rw [v3Virial]

private noncomputable def virialH3 (α ξ : ℝ) : ℝ :=
  deriv theta1Canon ξ * deriv (theta2 α) ξ -
    (Real.pi / (2 * α)) ^ 2 * (deriv theta0Canon ξ * deriv theta1Canon ξ) -
    Real.cos (2 * theta0Canon ξ) * theta1Canon ξ * theta2 α ξ +
    (1 / 3) * (Real.sin (2 * theta0Canon ξ) * theta1Canon ξ ^ 3) + theta2 α ξ

private lemma virialH3_hasDerivAt {α : ℝ} (hα : α ≠ 0) (ξ : ℝ) :
    HasDerivAt (virialH3 α) (g3Rest α ξ * homSol1 ξ -
      (Real.pi / 2) * (deriv theta1Canon ξ ^ 2 +
        2 * deriv theta0Canon ξ * deriv (theta2 α) ξ)) ξ := by
  have hsolv : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp [hα]
  have hd2_deriv : HasDerivAt (deriv (theta2 α))
      ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta2 α ξ + g2 α (Real.pi / (2 * α)) 0 (-1) ξ) ξ := by
    rw [show deriv (theta2 α) = fun t ↦ (Real.pi / (2 * α)) ^ 2 * deriv phiA t +
        deriv theta2Free t from funext (deriv_theta2 α)]
    refine (((hasDerivAt_deriv_phiA ξ).const_mul ((Real.pi / (2 * α)) ^ 2)).fun_add
      (theta2Free_vop.2.1 ξ)).congr_deriv ?_
    rw [g2_eq_split hα 0 ξ, iteratedDeriv_two_theta0Canon, theta2_apply]
    simp only [mul_zero, zero_mul, sub_zero]; ring
  have hdiff2 : DifferentiableAt ℝ (theta2 α) ξ := by
    rw [theta2_def]
    exact (((hasDerivAt_phiA ξ).const_mul _).fun_add (theta2Free_vop.1 ξ)).differentiableAt
  have ht0 := hasDerivAt_theta0Canon ξ
  have ht1 : HasDerivAt theta1Canon (deriv theta1Canon ξ) ξ := by
    rw [theta1Canon_def]
    exact ((contDiff_theta1 1 (Real.pi / 2) (-1)).differentiable (by norm_num) ξ).hasDerivAt
  have hcos : HasDerivAt (fun t ↦ Real.cos (2 * theta0Canon t))
      (-2 * Real.sin (2 * theta0Canon ξ) * deriv theta0Canon ξ) ξ :=
    (ht0.const_mul 2).cos.congr_deriv (by rw [deriv_theta0Canon]; ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (2 * theta0Canon t))
      (2 * Real.cos (2 * theta0Canon ξ) * deriv theta0Canon ξ) ξ :=
    (ht0.const_mul 2).sin.congr_deriv (by rw [deriv_theta0Canon]; ring)
  refine ((((((hasDerivAt_deriv_theta1Canon ξ).fun_mul hd2_deriv).fun_sub
      (((hasDerivAt_deriv_theta0Canon ξ).fun_mul (hasDerivAt_deriv_theta1Canon ξ)).const_mul
        ((Real.pi / (2 * α)) ^ 2))).fun_sub
    ((hcos.fun_mul ht1).fun_mul hdiff2.hasDerivAt)).fun_add
    ((hsin.fun_mul (ht1.fun_pow 3)).const_mul (1 / 3 : ℝ))).fun_add
      hdiff2.hasDerivAt).congr_deriv ?_
  rw [g3Rest_apply, iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_theta1Canon ξ).deriv,
    g2_eq_split hα 0 ξ, iteratedDeriv_two_theta0Canon, deriv_theta0Canon, homSol1_apply,
    cos_two_mul_theta0Canon]
  simp only [mul_zero, zero_mul, sub_zero]
  rw [show α * (Real.pi / (2 * α)) * deriv (theta2 α) ξ = (Real.pi / 2) * deriv (theta2 α) ξ by
      rw [hsolv],
    show Real.tanh ξ * (Real.cosh ξ)⁻¹ = (1 / 2) * Real.sin (2 * theta0Canon ξ) by
      rw [sin_two_mul_theta0Canon]; ring, g2Free_apply]
  ring

private lemma virialH3_tendsto (α : ℝ) :
    Tendsto (virialH3 α) atTop (𝓝 0) ∧ Tendsto (virialH3 α) atBot (𝓝 0) := by
  have ht0_lim : Tendsto (deriv theta0Canon) atTop (𝓝 0) := by
    have h0 := tendsto_inv_cosh_atTop.neg; rw [neg_zero] at h0
    exact h0.congr fun ξ ↦ (deriv_theta0Canon ξ).symm
  have ht2_lim : Tendsto (theta2 α) atTop (𝓝 0) := tendsto_theta2_atTop α
  obtain ⟨C₂, _, hbd2⟩ := theta2_exp_bound α
  have hdt2_lim : Tendsto (deriv (theta2 α)) atTop (𝓝 0) := by
    have hlim := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_abs_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)))).const_mul C₂
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact (hbd2 ξ).2) hlim
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  have hsin_lim : Tendsto (fun ξ : ℝ ↦ Real.sin (2 * theta0Canon ξ)) atTop (𝓝 0) := by
    have hlim := tendsto_inv_cosh_atTop.const_mul (2 : ℝ); rw [mul_zero] at hlim
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, sin_two_mul_theta0Canon, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two
      (Real.abs_tanh_lt_one ξ).le) (by positivity)).trans_eq (by ring)
  have h3_lim : Tendsto (fun ξ : ℝ ↦ (1 / 3) * (Real.sin (2 * theta0Canon ξ) * theta1Canon ξ ^ 3))
      atTop (𝓝 0) := by
    have hlim := hsin_lim.norm.const_mul (M ^ 3 / 3); rw [norm_zero, mul_zero] at hlim
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hM ξ) 3) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hcos_lim : Tendsto (fun ξ : ℝ ↦ Real.cos (2 * theta0Canon ξ) * theta1Canon ξ * theta2 α ξ)
      atTop (𝓝 0) := by
    have hlim := ht2_lim.norm.const_mul M; rw [norm_zero, mul_zero] at hlim
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (Real.abs_cos_le_one _) (hM ξ)
      (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans_eq (by ring)
  have htop : Tendsto (virialH3 α) atTop (𝓝 0) := by
    have h := ((((tendsto_deriv_theta1Canon_atTop.mul hdt2_lim).sub
      ((ht0_lim.mul tendsto_deriv_theta1Canon_atTop).const_mul ((Real.pi / (2 * α)) ^ 2))).sub
      hcos_lim).add h3_lim).add ht2_lim
    rw [show (0 : ℝ) * 0 - (Real.pi / (2 * α)) ^ 2 * (0 * 0) - 0 + 0 + 0 = 0 by ring] at h
    exact h.congr fun ξ ↦ rfl
  have hHneg : ∀ ξ, virialH3 α (-ξ) = -virialH3 α ξ := fun ξ ↦ by
    dsimp [virialH3]; rw [deriv_theta1Canon_neg, deriv_theta2_neg, deriv_theta0Canon,
      deriv_theta0Canon, Real.cosh_neg, cos_two_mul_theta0Canon, cos_two_mul_theta0Canon,
      Real.cosh_neg, theta1Canon_neg, theta2_neg, sin_two_mul_theta0Canon_neg]; ring
  have hbot := htop.neg.comp tendsto_neg_atBot_atTop
  rw [neg_zero] at hbot
  exact ⟨htop, hbot.congr fun ξ ↦ by dsimp only [Function.comp_def]; rw [hHneg, neg_neg]⟩

/-- Exact equivalence between the virial `O(β³)` velocity and the Appendix A solvability value. -/
theorem v3Virial_eq_v3_pert {α : ℝ} (hα : α ≠ 0) :
    v3Virial α = -(1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ := by
  have h2 : Integrable (fun ξ : ℝ ↦ 2 * deriv theta0Canon ξ * deriv (theta2 α) ξ) :=
    ((integrable_mul_homSol1 (integrable_deriv_theta2 α) (continuous_deriv_theta2 α)).const_mul
      (-2)).congr (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [deriv_theta0Canon, homSol1_apply]; ring)
  have hint_vir : Integrable (fun ξ : ℝ ↦
      deriv theta1Canon ξ ^ 2 + 2 * deriv theta0Canon ξ * deriv (theta2 α) ξ) :=
    integrable_deriv_theta1Canon_sq.add h2
  have hres := integral_of_hasDerivAt_of_tendsto (virialH3_hasDerivAt hα)
    ((integrable_g3Rest_mul_homSol1 α).sub (hint_vir.const_mul (Real.pi / 2)))
    (virialH3_tendsto α).2 (virialH3_tendsto α).1
  rw [integral_sub (integrable_g3Rest_mul_homSol1 α) (hint_vir.const_mul _),
    integral_const_mul] at hres
  rw [v3Virial_apply]; field_simp [hα]; linarith

theorem v3Virial_param_split {α : ℝ} (hα : α ≠ 0) :
    v3Virial α = -(Real.pi ^ 3 / 16 / α ^ 3 + ((Real.pi / 4) *
      ∫ ξ : ℝ, (deriv theta1Canon ξ ^ 2 + 2 * deriv theta0Canon ξ * deriv theta2Free ξ)) / α) := by
  have h1 : Integrable (fun ξ : ℝ ↦
      2 * (Real.pi / (2 * α)) ^ 2 * (deriv theta0Canon ξ * deriv phiA ξ)) :=
    (integrable_deriv_phiA_mul_homSol1.const_mul (-(2 * (Real.pi / (2 * α)) ^ 2))).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [deriv_theta0Canon, homSol1_apply]; ring)
  have h02 : Integrable (fun ξ : ℝ ↦ 2 * deriv theta0Canon ξ * deriv theta2Free ξ) :=
    ((integrable_mul_homSol1 integrable_deriv_theta2Free
      (continuous_iff_continuousAt.mpr fun ξ ↦ (theta2Free_vop.2.1 ξ).continuousAt)).const_mul
      (-2)).congr (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [deriv_theta0Canon, homSol1_apply]; ring)
  have h2 : Integrable (fun ξ : ℝ ↦
      deriv theta1Canon ξ ^ 2 + 2 * deriv theta0Canon ξ * deriv theta2Free ξ) :=
    integrable_deriv_theta1Canon_sq.add h02
  have hsplit : (fun ξ : ℝ ↦ deriv theta1Canon ξ ^ 2 +
      2 * deriv theta0Canon ξ * deriv (theta2 α) ξ) =
      fun ξ ↦ 2 * (Real.pi / (2 * α)) ^ 2 * (deriv theta0Canon ξ * deriv phiA ξ) +
        (deriv theta1Canon ξ ^ 2 + 2 * deriv theta0Canon ξ * deriv theta2Free ξ) :=
    funext fun ξ ↦ by rw [deriv_theta2 α ξ]; ring
  rw [v3Virial_apply, hsplit, integral_add h1 h2, integral_const_mul,
    integral_deriv_theta0Canon_mul_deriv_phiA]
  field_simp [hα]; ring

/-- Case-1 sign disproof against `DWcurrent.tex:804` (`eq:v3` missing `-` sign): for some `α > 0`,
the literal source formula `v3_src = (1 / (2α)) ∫ g₃,rest sech` differs from the true solvability
value `-(1 / (2α)) ∫ g₃,rest sech`, fails the solvability orthogonality condition, and disagrees
with `v3Virial α`. -/
theorem erratum_eqv3_sign_disproof :
    ∃ α : ℝ, 0 < α ∧
      let v3_src := (1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ
      v3_src ≠ -(1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ ∧
        ∫ ξ : ℝ, g3 α v3_src ξ * homSol1 ξ ≠ 0 ∧
        v3_src ≠ v3Virial α := by
  have hne : ∃ α : ℝ, 0 < α ∧ ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ ≠ 0 := by
    by_contra h; push Not at h
    have hs1 := v3_pert_param_split (α := 1) one_ne_zero
    have hs2 := v3_pert_param_split (α := 2) two_ne_zero
    rw [h 1 one_pos, mul_zero] at hs1; rw [h 2 two_pos, mul_zero] at hs2
    linarith [show (0 : ℝ) < (3 / 64 : ℝ) * Real.pi ^ 3 by positivity]
  obtain ⟨α, hα, hI⟩ := hne
  refine ⟨α, hα, ?_⟩
  set v3_src := (1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ
  have hneq_neg : v3_src ≠ -(1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ := by
    intro heq
    have h0 : (1 / (2 * α)) * ∫ ξ : ℝ, g3Rest α ξ * homSol1 ξ = 0 := by linarith
    exact (mul_eq_zero.mp h0).elim
      (fun h1 ↦ one_div_ne_zero (mul_ne_zero two_ne_zero hα.ne') h1) hI
  exact ⟨hneq_neg,
    fun h0 ↦ hneq_neg ((integral_g3_mul_homSol1_eq_zero_iff hα.ne' v3_src).mp h0),
    fun hv ↦ hneq_neg (hv.trans (v3Virial_eq_v3_pert hα.ne'))⟩

/-! ### Lorentz-profile virial formula, missing-`π` repair, and `O(β³ / α³)` Taylor comparison -/

/-- Exact Lorentz-contracted virial relation (`DWcurrent.tex:411-413`, restoring `π`). -/
theorem lorentz_virial_velocity_iff {α β v : ℝ} (hα : 0 < α) (hv : |v| < 1) :
    let Θ := dwTheta (-1) 0 (lorentzWidth v)
    v * ∫ ξ : ℝ, deriv Θ ξ ^ 2 = β * Real.pi / α ↔
      v / Real.sqrt (1 - v ^ 2) = Real.pi * β / (2 * α) := by
  intro Θ
  have hl : 0 < lorentzWidth v := lorentzWidth_pos hv
  have hint : ∫ ξ : ℝ, deriv Θ ξ ^ 2 = 2 / Real.sqrt (1 - v ^ 2) := by
    have hfun : (fun ξ : ℝ ↦ deriv Θ ξ ^ 2) =
        fun ξ ↦ (1 / lorentzWidth v ^ 2) * (Real.cosh (ξ / lorentzWidth v))⁻¹ ^ 2 :=
      funext fun ξ ↦ by
        dsimp [Θ]; rw [deriv_dwTheta hl.ne']
        simp only [sub_zero, neg_one_mul, neg_div, Real.cosh_neg]; ring
    rw [hfun, integral_const_mul, integral_inv_cosh_sq_div hl.ne', abs_of_pos hl, lorentzWidth_def]
    field_simp [hl.ne']
  rw [hint, show v * (2 / Real.sqrt (1 - v ^ 2)) = 2 * (v / Real.sqrt (1 - v ^ 2)) by ring]
  constructor <;> intro h <;> field_simp [hα.ne'] at h ⊢ <;> linarith

/-- Algebraic equivalence `v / √(1 - v²) = r ↔ v = r / √(1 + r²)` for `|v| < 1`. -/
theorem lorentz_virial_velocity_solve_iff {v r : ℝ} (hv : |v| < 1) :
    v / Real.sqrt (1 - v ^ 2) = r ↔ v = r / Real.sqrt (1 + r ^ 2) := by
  have hv2 : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).mpr hv
  have hs : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have h1v : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by linarith)
  constructor
  · intro h
    have hv_eq : v = r * Real.sqrt (1 - v ^ 2) := (div_eq_iff hs.ne').mp h
    have hsq : 1 + r ^ 2 = (1 / Real.sqrt (1 - v ^ 2)) ^ 2 := by
      field_simp [hs.ne']
      linarith [h1v, (congrArg (· ^ 2) hv_eq).trans (mul_pow r (Real.sqrt (1 - v ^ 2)) 2)]
    rw [show Real.sqrt (1 + r ^ 2) = 1 / Real.sqrt (1 - v ^ 2) by
      rw [hsq, Real.sqrt_sq (by positivity)], div_div_eq_mul_div, div_one]
    exact hv_eq
  · intro h
    have hvs : 1 - v ^ 2 = (1 / Real.sqrt (1 + r ^ 2)) ^ 2 := by
      rw [h]; simp only [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)]
      field_simp [(by positivity : 0 < 1 + r ^ 2).ne']; ring
    rw [show Real.sqrt (1 - v ^ 2) = 1 / Real.sqrt (1 + r ^ 2) by
      rw [hvs, Real.sqrt_sq (by positivity)], h]
    field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (1 + r ^ 2)).ne']

/-- Explicit solved form of the Lorentz-profile virial velocity (`DWcurrent.tex:413-414` repair). -/
theorem lorentz_virial_velocity_eq_iff {α β v : ℝ} (hα : 0 < α) (hv : |v| < 1) :
    let Θ := dwTheta (-1) 0 (lorentzWidth v)
    v * ∫ ξ : ℝ, deriv Θ ξ ^ 2 = β * Real.pi / α ↔
      v = (Real.pi * β / (2 * α)) / Real.sqrt (1 + (Real.pi * β / (2 * α)) ^ 2) :=
  (lorentz_virial_velocity_iff hα hv).trans (lorentz_virial_velocity_solve_iff hv)

/-- Case-1 counterexample refuting `DWcurrent.tex:413-414` at `α = 1, β = 1 / 2`: the missing `π`
gives `v / √(1 - v²) = π / 4 ≠ 1 / 4`. -/
theorem erratum_lorentz_virial_missing_pi_counterexample :
    let v := (Real.pi / 4) / Real.sqrt (1 + (Real.pi / 4) ^ 2)
    |v| < 1 ∧
      v * ∫ ξ : ℝ, deriv (dwTheta (-1) 0 (lorentzWidth v)) ξ ^ 2 = (1 / 2) * Real.pi / 1 ∧
      v / Real.sqrt (1 - v ^ 2) = Real.pi / 4 ∧ v / Real.sqrt (1 - v ^ 2) ≠ 1 / 4 := by
  intro v
  have hv_lt : |v| < 1 := by
    have hsq : v ^ 2 < 1 := by
      rw [show v = (Real.pi / 4) / Real.sqrt (1 + (Real.pi / 4) ^ 2) from rfl, div_pow,
        Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
      linarith
    exact (sq_lt_one_iff_abs_lt_one v).mp hsq
  have hvir : v * ∫ ξ : ℝ, deriv (dwTheta (-1) 0 (lorentzWidth v)) ξ ^ 2 = (1 / 2) * Real.pi / 1 :=
    (lorentz_virial_velocity_eq_iff (α := 1) (β := 1 / 2) one_pos hv_lt).mpr
      (by dsimp only [v]; ring_nf)
  have hrat : v / Real.sqrt (1 - v ^ 2) = Real.pi / 4 :=
    ((lorentz_virial_velocity_iff (α := 1) (β := 1 / 2) one_pos hv_lt).mp hvir).trans (by ring)
  exact ⟨hv_lt, hvir, hrat, fun h ↦ by linarith [Real.pi_gt_three]⟩

/-- Quantitative third-order Taylor remainder bound `|u / √(1 + u²) - (u - u³ / 2)| ≤ (3 / 8) |u|⁵`
for `|u| ≤ 1`. -/
theorem abs_div_sqrt_one_add_sq_sub_taylor3_le {u : ℝ} (hu : |u| ≤ 1) :
    |u / Real.sqrt (1 + u ^ 2) - (u - u ^ 3 / 2)| ≤ (3 / 8) * |u| ^ 5 := by
  set s := Real.sqrt (1 + u ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])
  have hs2 : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hu2 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr hu
  have hden_ge : 8 ≤ 2 * s * (2 + s * (2 - u ^ 2)) := by
    have hrem : 0 ≤ u ^ 2 * (1 - u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
    rw [show 2 * s * (2 + s * (2 - u ^ 2)) = 4 * s + 2 * s ^ 2 * (2 - u ^ 2) by ring, hs2]
    linarith [show 4 * 1 + 2 * (1 + u ^ 2) * (2 - u ^ 2) = 8 + 2 * (u ^ 2 * (1 - u ^ 2)) by ring]
  have hden_pos : 0 < 2 * s * (2 + s * (2 - u ^ 2)) := by linarith
  have hid : u / s - (u - u ^ 3 / 2) =
      u ^ 5 * (3 - u ^ 2) / (2 * s * (2 + s * (2 - u ^ 2))) := by
    rw [eq_div_iff hden_pos.ne']
    calc (u / s - (u - u ^ 3 / 2)) * (2 * s * (2 + s * (2 - u ^ 2)))
        = (u / s * s) * 2 * (2 + s * (2 - u ^ 2)) -
            (u - u ^ 3 / 2) * (2 * s * (2 + s * (2 - u ^ 2))) := by ring
      _ = u * (4 - s ^ 2 * (2 - u ^ 2) ^ 2) := by rw [div_mul_cancel₀ u hs_pos.ne']; ring
      _ = u ^ 5 * (3 - u ^ 2) := by rw [hs2]; ring
  rw [hid, abs_div, abs_mul, abs_pow, abs_of_pos hden_pos,
    abs_of_nonneg (by linarith : 0 ≤ 3 - u ^ 2)]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (by linarith [sq_nonneg u] : 3 - u ^ 2 ≤ 3) (by positivity))
    (by norm_num) hden_ge).trans_eq (by ring)

/-- Order-3 Taylor expansion of the Lorentz-profile virial velocity (`DWcurrent.tex:414-416`):
for `|π β / (2 α)| ≤ 1`, `v` matches `(π / 2)(β / α) - (π³ / 16)(β³ / α³)` up to `O((β/α)⁵)`,
exhibiting `A₁ = π³ / 16` and zero `β³ / α` term (in contrast to `v3Virial_param_split`). -/
theorem lorentz_velocity_expansion_order3 {α β v : ℝ} (hα : 0 < α) (hv : |v| < 1)
    (hvir : v * ∫ ξ : ℝ, deriv (dwTheta (-1) 0 (lorentzWidth v)) ξ ^ 2 = β * Real.pi / α)
    (hbd : |Real.pi * β / (2 * α)| ≤ 1) :
    |v - ((Real.pi / 2) * (β / α) - (Real.pi ^ 3 / 16) * (β ^ 3 / α ^ 3))| ≤
      (3 / 8) * |Real.pi * β / (2 * α)| ^ 5 := by
  have hv_eq := (lorentz_virial_velocity_eq_iff hα hv).mp hvir
  have halg : Real.pi * β / (2 * α) - (Real.pi * β / (2 * α)) ^ 3 / 2 =
      (Real.pi / 2) * (β / α) - (Real.pi ^ 3 / 16) * (β ^ 3 / α ^ 3) := by ring
  rw [hv_eq, ← halg]; exact abs_div_sqrt_one_add_sq_sub_taylor3_le hbd

/-- First three derivatives at `β = 0` of `β ↦ (r β) / √(1 + (r β)²)`. -/
theorem iteratedDeriv_lorentz_velocity_zero (r : ℝ) :
    let vL : ℝ → ℝ := fun β ↦ (r * β) / Real.sqrt (1 + (r * β) ^ 2)
    iteratedDeriv 1 vL 0 = r ∧ iteratedDeriv 2 vL 0 = 0 ∧ iteratedDeriv 3 vL 0 = -3 * r ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ u / Real.sqrt (1 + u ^ 2)
  let g1 : ℝ → ℝ := fun u ↦ (1 + u ^ 2)⁻¹ * (Real.sqrt (1 + u ^ 2))⁻¹
  let g2 : ℝ → ℝ := fun u ↦ -3 * u * (1 + u ^ 2)⁻¹ ^ 2 * (Real.sqrt (1 + u ^ 2))⁻¹
  have hs_d : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
      ((2 * u) / (2 * Real.sqrt (1 + u ^ 2))) u := fun u ↦
    ((((hasDerivAt_id u).fun_pow 2).const_add 1).congr_deriv (by dsimp; ring)).sqrt (by positivity)
  have hs0 : ∀ u : ℝ, 0 < Real.sqrt (1 + u ^ 2) := fun u ↦ Real.sqrt_pos.mpr (by positivity)
  have hsq : ∀ u : ℝ, Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := fun u ↦ Real.sq_sqrt (by positivity)
  have hg1 : ∀ u : ℝ, HasDerivAt g (g1 u) u := fun u ↦ by
    refine ((hasDerivAt_id u).fun_div (hs_d u) (hs0 u).ne').congr_deriv ?_
    dsimp [g1]; field_simp [(hs0 u).ne', (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    rw [hsq u]; ring
  have hg2 : ∀ u : ℝ, HasDerivAt g1 (g2 u) u := fun u ↦ by
    have hinv1 := (((hasDerivAt_id u).fun_pow 2).const_add 1).fun_inv (by positivity : 1 + u ^ 2 ≠
      0)
    refine (hinv1.fun_mul ((hs_d u).fun_inv (hs0 u).ne')).congr_deriv ?_
    dsimp [g2]; field_simp [(hs0 u).ne', (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    rw [hsq u]; ring
  have hg2_zero : HasDerivAt g2 (-3) 0 := by
    have hd1 := ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).fun_inv
      (by norm_num)).congr_deriv (by norm_num : _ = (0 : ℝ))
    have hds := ((hs_d 0).fun_inv (by norm_num)).congr_deriv (by norm_num : _ = (0 : ℝ))
    have hm := ((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).congr_deriv (by norm_num : _ = (-3 : ℝ))
    exact ((hm.fun_mul (hd1.fun_pow 2)).fun_mul hds).congr_deriv (by norm_num)
  intro vL
  have hmul : ∀ β : ℝ, HasDerivAt (fun t : ℝ ↦ r * t) r β := fun β ↦
    ((hasDerivAt_id β).const_mul r).congr_deriv (by ring)
  have hvL1 : ∀ β : ℝ, HasDerivAt vL (r * g1 (r * β)) β := fun β ↦
    ((hg1 (r * β)).comp β (hmul β)).congr_deriv (by ring)
  have hvL2 : ∀ β : ℝ, HasDerivAt (deriv vL) (r ^ 2 * g2 (r * β)) β := fun β ↦ by
    rw [show deriv vL = fun t ↦ r * g1 (r * t) from funext fun t ↦ (hvL1 t).deriv]
    exact (((hg2 (r * β)).comp β (hmul β)).const_mul r).congr_deriv (by ring)
  have hvL3 : HasDerivAt (deriv (deriv vL)) (-3 * r ^ 3) 0 := by
    rw [show deriv (deriv vL) = fun t ↦ r ^ 2 * g2 (r * t) from funext fun t ↦ (hvL2 t).deriv]
    have hg2_r0 : HasDerivAt g2 (-3) (r * 0) := by rwa [mul_zero]
    exact ((hg2_r0.comp 0 (hmul 0)).const_mul (r ^ 2)).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, (hvL1 0).deriv, mul_zero]; norm_num [g1]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hvL2 0).deriv, mul_zero]; norm_num [g2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hvL3.deriv]

/-- Exact 1st, 2nd, and 3rd `β`-derivatives at `β = 0` of the Lorentz-profile virial velocity
(`DWcurrent.tex:414-416`): `v'(0) = π / (2α)`, `v''(0) = 0`, and
`v'''(0) / 3! = -π³ / (16 α³)`, matching `A₁ = π³ / 16` with `A₂ = 0`. -/
theorem iteratedDeriv_three_lorentz_velocity_zero (α : ℝ) :
    let vL : ℝ → ℝ :=
      fun β ↦ (Real.pi * β / (2 * α)) / Real.sqrt (1 + (Real.pi * β / (2 * α)) ^ 2)
    iteratedDeriv 1 vL 0 = Real.pi / (2 * α) ∧
      iteratedDeriv 2 vL 0 = 0 ∧
      iteratedDeriv 3 vL 0 = 6 * (-(Real.pi ^ 3 / 16 / α ^ 3)) := by
  have h := iteratedDeriv_lorentz_velocity_zero (Real.pi / (2 * α))
  simp only [show ∀ β : ℝ, (Real.pi / (2 * α)) * β = Real.pi * β / (2 * α) by intro β; ring] at h
  refine ⟨h.1, h.2.1, h.2.2.trans (by ring)⟩

end Papers.arxiv_2509_22241
