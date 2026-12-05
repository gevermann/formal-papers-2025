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

public import Papers.arxiv_2509_22241.PerturbativeBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Second-Order `O(β²)` Perturbative Wall Correction and Parameter Decomposition

Formalization of the `O(β²)` perturbative ODE, solvability `v₂ = 0`, closed-form `1 / α²`
component `φ_A`, parameter-free remainder `Θ₂,free`, full `C²` odd solution `Θ₂`, exponential
decay bounds, and integrability (`DWcurrent.tex:402-403, 763, 787-795`) for G. Theodorou and
S. Komineas, *Antiferromagnetic domain walls under spin-orbit torque* (`arXiv:2509.22241v2`),
constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `phiA`, `phiA_solves_ode`, `isSecondOrderLinearSol_phiA`,
  `integral_deriv_phiA_mul_homSol1`, `integral_deriv_theta0Canon_mul_deriv_phiA`: closed-form
  `1 / α²` component `φ_A(ξ) = -(1/2) ξ sech(ξ)` and its inner products.
- `g2`, `iteratedDeriv_two_perturbative_traveling_ode_zero_eq_zero_iff`, `g2Free`,
  `integral_g2_mul_homSol1_eq_zero_iff`: `O(β²)` forcing `g₂`, ODE verification, and solvability
  `v₂ = 0`.
- `theta2Free`, `theta2`, `isSecondOrderLinearSol_theta2Free`, `isSecondOrderLinearSol_theta2`,
  `theta2_neg`: global `C²` odd decaying solution `Θ₂` (`(π/(2α))² φ_A + Θ₂,free`).
- `theta2_exp_bound`, `tendsto_theta2Free_atTop`, `tendsto_theta2_atTop`,
  `integrable_deriv_theta2Free`, `integrable_deriv_theta2`: exponential decay `O(exp(-|ξ|/4))`,
  vanishing limits, and `L¹` integrability of `Θ₂'`.
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory Topology

/-! ### Closed-form `1 / α²` component `phiA` (Appendix A) -/

/-- Closed-form `1 / α²` profile `φ_A(ξ) = -(1 / 2) * ξ * sech(ξ)`. -/
noncomputable def phiA (ξ : ℝ) : ℝ := -(1 / 2) * ξ * homSol1 ξ
lemma phiA_apply (ξ : ℝ) : phiA ξ = -(1 / 2) * ξ * homSol1 ξ := by rw [phiA]
lemma phiA_def : phiA = fun ξ : ℝ ↦ -(1 / 2) * ξ * homSol1 ξ := funext phiA_apply

@[simp] lemma phiA_zero : phiA 0 = 0 := by simp [phiA_apply]
lemma phiA_neg (ξ : ℝ) : phiA (-ξ) = -phiA ξ := by simp [phiA_apply, homSol1_neg]

theorem contDiff_phiA {n : WithTop ℕ∞} : ContDiff ℝ n phiA := by
  rw [phiA_def]; exact (contDiff_const.mul contDiff_id).mul contDiff_homSol1

theorem hasDerivAt_phiA (ξ : ℝ) :
    HasDerivAt phiA (((1 / 2) * ξ * Real.tanh ξ - 1 / 2) * (Real.cosh ξ)⁻¹) ξ := by
  rw [phiA_def]
  refine (((hasDerivAt_id ξ).const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_homSol1 ξ)).congr_deriv
    ?_
  rw [homSol1_apply]; dsimp; ring

theorem deriv_phiA (ξ : ℝ) :
    deriv phiA ξ = ((1 / 2) * ξ * Real.tanh ξ - 1 / 2) * (Real.cosh ξ)⁻¹ :=
  (hasDerivAt_phiA ξ).deriv

lemma deriv_phiA_neg (ξ : ℝ) : deriv phiA (-ξ) = deriv phiA ξ := by
  simp [deriv_phiA, Real.tanh_neg, Real.cosh_neg]

theorem hasDerivAt_deriv_phiA (ξ : ℝ) :
    HasDerivAt (deriv phiA)
      ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * phiA ξ + Real.tanh ξ * (Real.cosh ξ)⁻¹) ξ := by
  rw [show deriv phiA = fun t ↦ ((1 / 2) * t * Real.tanh t - 1 / 2) * (Real.cosh t)⁻¹ from
    funext deriv_phiA]
  have h1 : HasDerivAt (fun t ↦ (1 / 2) * t * Real.tanh t - 1 / 2)
      ((1 / 2) * Real.tanh ξ + (1 / 2) * ξ * (Real.cosh ξ)⁻¹ ^ 2) ξ :=
    ((((hasDerivAt_id ξ).const_mul (1 / 2 : ℝ)).fun_mul (Real.hasDerivAt_tanh ξ)).sub_const
      (1 / 2 : ℝ)).congr_deriv (by dsimp; rw [one_div, inv_pow]; ring)
  refine (h1.fun_mul (Real.hasDerivAt_inv_cosh ξ)).congr_deriv ?_
  have hsq := Real.one_sub_tanh_sq ξ
  rw [one_div, ← inv_pow] at hsq
  rw [phiA_apply, homSol1_apply]
  linear_combination (1 / 2) * ξ * (Real.cosh ξ)⁻¹ * hsq

theorem phiA_solves_ode (ξ : ℝ) :
    iteratedDeriv 2 phiA ξ - Real.cos (2 * theta0Canon ξ) * phiA ξ =
      iteratedDeriv 2 theta0Canon ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_phiA ξ).deriv,
    cos_two_mul_theta0Canon, iteratedDeriv_two_theta0Canon]; ring

theorem isSecondOrderLinearSol_phiA :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * theta0Canon ξ))
      (iteratedDeriv 2 theta0Canon) phiA :=
  (isSecondOrderLinearSol_iff _ _ _).mpr ⟨contDiff_phiA, fun ξ ↦ by linarith [phiA_solves_ode ξ]⟩

lemma integrable_deriv_phiA_mul_homSol1 :
    Integrable (fun ξ : ℝ ↦ deriv phiA ξ * homSol1 ξ) := by
  refine integrable_one_add_abs_mul_inv_cosh_sq.mono'
    (((contDiff_phiA (n := 1)).continuous_deriv (by norm_num)).mul
      (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, deriv_phiA, homSol1_apply, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
  have h1 : |(1 / 2) * ξ * Real.tanh ξ - 1 / 2| ≤ 1 + |ξ| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have ht := mul_le_of_le_one_right (abs_nonneg ξ) (Real.abs_tanh_lt_one ξ).le
    linarith [abs_nonneg ξ]
  calc |(1 / 2) * ξ * Real.tanh ξ - 1 / 2| * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹
      ≤ (1 + |ξ|) * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by gcongr
    _ = (1 + |ξ|) * (Real.cosh ξ)⁻¹ ^ 2 := by ring

theorem integral_deriv_phiA_mul_homSol1 : ∫ ξ : ℝ, deriv phiA ξ * homSol1 ξ = -(1 / 2) := by
  let F : ℝ → ℝ := fun ξ ↦ -(1 / 4) * ξ * (Real.cosh ξ)⁻¹ ^ 2 - (1 / 4) * Real.tanh ξ
  have hF : ∀ ξ : ℝ, HasDerivAt F (deriv phiA ξ * homSol1 ξ) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun t ↦ -(1 / 4) * t * (Real.cosh t)⁻¹ ^ 2)
        (-(1 / 4) * (Real.cosh ξ)⁻¹ ^ 2 +
          (1 / 2) * ξ * Real.tanh ξ * (Real.cosh ξ)⁻¹ ^ 2) ξ :=
      (((hasDerivAt_id ξ).const_mul (-(1 / 4 : ℝ))).fun_mul
        ((Real.hasDerivAt_inv_cosh ξ).fun_pow 2)).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun t ↦ (1 / 4) * Real.tanh t) ((1 / 4) * (Real.cosh ξ)⁻¹ ^ 2) ξ :=
      ((Real.hasDerivAt_tanh ξ).const_mul (1 / 4 : ℝ)).congr_deriv
        (by rw [one_div (Real.cosh ξ ^ 2), inv_pow])
    refine (h1.fun_sub h2).congr_deriv ?_; rw [deriv_phiA, homSol1_apply]; ring
  have hterm : Tendsto (fun ξ : ℝ ↦ -(1 / 4) * ξ * (Real.cosh ξ)⁻¹ ^ 2) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun ξ : ℝ ↦ |ξ| * Real.exp (-|ξ|)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_abs_atTop_atTop).congr
        fun ξ ↦ by simp
    have ht2 : Tendsto (fun ξ : ℝ ↦ Real.exp (-|ξ|)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)
    have hlim : Tendsto (fun ξ : ℝ ↦ 4 * (|ξ| * Real.exp (-|ξ|) * Real.exp (-|ξ|)))
        atTop (𝓝 0) := by simpa using (ht1.mul ht2).const_mul (4 : ℝ)
    refine squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ ?_) hlim
    rw [Real.norm_eq_abs, show -(1 / 4 : ℝ) * ξ * (Real.cosh ξ)⁻¹ ^ 2 =
        -((1 / 4) * ξ * (Real.cosh ξ)⁻¹ ^ 2) by ring, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num), abs_pow, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    calc (1 / 4 : ℝ) * |ξ| * (Real.cosh ξ)⁻¹ ^ 2
        ≤ 1 * |ξ| * (2 * Real.exp (-|ξ|)) ^ 2 := by
          gcongr
          · norm_num
          · exact inv_cosh_le_two_exp_neg_abs ξ
      _ = 4 * (|ξ| * Real.exp (-|ξ|) * Real.exp (-|ξ|)) := by ring
  have htop : Tendsto F atTop (𝓝 (-(1 / 4))) := by
    simpa using (hterm.sub (Real.tendsto_tanh_atTop.const_mul (1 / 4 : ℝ))).congr
      fun _ ↦ by dsimp [F]
  have hbot : Tendsto F atBot (𝓝 (1 / 4)) := by
    have hFneg : ∀ ξ : ℝ, F (-ξ) = -F ξ := fun ξ ↦ by
      simp [F, Real.cosh_neg, Real.tanh_neg]; ring
    have h := htop.neg.comp tendsto_neg_atBot_atTop
    rw [show -( -(1 / 4 : ℝ)) = 1 / 4 by ring] at h
    exact h.congr fun ξ ↦ by simp [hFneg]
  linarith [integral_of_hasDerivAt_of_tendsto hF integrable_deriv_phiA_mul_homSol1 hbot htop]

theorem integral_deriv_theta0Canon_mul_deriv_phiA :
    ∫ ξ : ℝ, deriv theta0Canon ξ * deriv phiA ξ = 1 / 2 := by
  rw [show (fun ξ : ℝ ↦ deriv theta0Canon ξ * deriv phiA ξ) =
      fun ξ ↦ -(deriv phiA ξ * homSol1 ξ) from funext fun ξ ↦ by
        rw [deriv_theta0Canon, homSol1_apply]; ring,
    integral_neg, integral_deriv_phiA_mul_homSol1]; ring

/-! ### `O(β²)` perturbation ODE, solvability, `theta2Free`, and `theta2` -/

/-- `O(β²)` forcing `g₂(ξ)` in `DWcurrent.tex:763`. -/
noncomputable def g2 (α v₁ v₂ σ ξ : ℝ) : ℝ :=
  v₁ ^ 2 * iteratedDeriv 2 (dwTheta σ 0 1) ξ - α * v₂ * deriv (dwTheta σ 0 1) ξ -
    α * v₁ * deriv (theta1 α v₁ σ) ξ - Real.sin (2 * dwTheta σ 0 1 ξ) * theta1 α v₁ σ ξ ^ 2

lemma g2_apply (α v₁ v₂ σ ξ : ℝ) : g2 α v₁ v₂ σ ξ =
    v₁ ^ 2 * iteratedDeriv 2 (dwTheta σ 0 1) ξ - α * v₂ * deriv (dwTheta σ 0 1) ξ -
      α * v₁ * deriv (theta1 α v₁ σ) ξ - Real.sin (2 * dwTheta σ 0 1 ξ) * theta1 α v₁ σ ξ ^ 2 := by
  rw [g2]

lemma g2_def (α v₁ v₂ σ : ℝ) : g2 α v₁ v₂ σ = fun ξ : ℝ ↦
    v₁ ^ 2 * iteratedDeriv 2 (dwTheta σ 0 1) ξ - α * v₂ * deriv (dwTheta σ 0 1) ξ -
      α * v₁ * deriv (theta1 α v₁ σ) ξ - Real.sin (2 * dwTheta σ 0 1 ξ) * theta1 α v₁ σ ξ ^ 2 :=
  funext (g2_apply α v₁ v₂ σ)

/-- Order `O(β²)` perturbation second derivative of the traveling-wave ODE. -/
theorem iteratedDeriv_two_perturbative_traveling_ode_zero
    (α v₁ v₂ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' Θ₂ Θ₂' Θ₂'' : ℝ) :
    iteratedDeriv 2 (fun β : ℝ ↦
        (1 - (β * v₁ + β ^ 2 * v₂) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'') +
          α * (β * v₁ + β ^ 2 * v₂) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂') -
          (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂)) + β) 0 =
      2 * (Θ₂'' - Real.cos (2 * Θ₀) * Θ₂ -
        (v₁ ^ 2 * Θ₀'' - α * v₂ * Θ₀' - α * v₁ * Θ₁' - Real.sin (2 * Θ₀) * Θ₁ ^ 2)) := by
  let q (a b c β : ℝ) : ℝ := a + β * b + β ^ 2 * c
  let qp (b c β : ℝ) : ℝ := b + 2 * β * c
  have hq : ∀ a b c β, HasDerivAt (q a b c) (qp b c β) β := fun a b c β ↦ by
    simpa [q, qp] using (((hasDerivAt_id β).mul_const b).const_add a).fun_add
      ((hasDerivAt_pow 2 β).mul_const c) |>.congr_deriv (by ring)
  have hqp : ∀ b c, HasDerivAt (qp b c) (2 * c) 0 := fun b c ↦ by
    simpa [qp] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c).const_add b
      |>.congr_deriv (by ring)
  let F1 : ℝ → ℝ := fun β ↦
    (-2 * q 0 v₁ v₂ β * qp v₁ v₂ β) * q Θ₀'' Θ₁'' Θ₂'' β +
      (1 - q 0 v₁ v₂ β ^ 2) * qp Θ₁'' Θ₂'' β +
      α * (qp v₁ v₂ β * q Θ₀' Θ₁' Θ₂' β + q 0 v₁ v₂ β * qp Θ₁' Θ₂' β) -
      (1 / 2) * Real.cos (2 * q Θ₀ Θ₁ Θ₂ β) * (2 * qp Θ₁ Θ₂ β) + 1
  have hF : ∀ β, HasDerivAt (fun β : ℝ ↦
      (1 - (β * v₁ + β ^ 2 * v₂) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'') +
        α * (β * v₁ + β ^ 2 * v₂) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂') -
        (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂)) + β) (F1 β) β := fun β ↦ by
    have hv : HasDerivAt (fun t ↦ t * v₁ + t ^ 2 * v₂) (qp v₁ v₂ β) β := by
      simpa [q] using hq 0 v₁ v₂ β
    have h1 := ((hv.fun_pow 2).const_sub 1).fun_mul (hq Θ₀'' Θ₁'' Θ₂'' β)
    have h2 := (hv.const_mul α).fun_mul (hq Θ₀' Θ₁' Θ₂' β)
    have h3 := (((Real.hasDerivAt_sin (2 * q Θ₀ Θ₁ Θ₂ β)).comp β
      ((hq Θ₀ Θ₁ Θ₂ β).const_mul 2)).const_mul (1 / 2 : ℝ))
    rw [Function.comp_def] at h3
    refine (((h1.fun_add h2).fun_sub h3).fun_add (hasDerivAt_id β)).congr_deriv ?_
    dsimp [F1, q]; ring
  have ht1 : HasDerivAt (fun β ↦ (-2 * q 0 v₁ v₂ β * qp v₁ v₂ β) * q Θ₀'' Θ₁'' Θ₂'' β)
      ((-2 * v₁ ^ 2) * Θ₀'') 0 := by
    refine ((((hq 0 v₁ v₂ 0).const_mul (-2)).fun_mul (hqp v₁ v₂)).fun_mul
      (hq Θ₀'' Θ₁'' Θ₂'' 0)).congr_deriv ?_
    dsimp [q, qp]; ring
  have ht2 : HasDerivAt (fun β ↦ (1 - q 0 v₁ v₂ β ^ 2) * qp Θ₁'' Θ₂'' β) (2 * Θ₂'') 0 := by
    refine ((((hq 0 v₁ v₂ 0).fun_pow 2).const_sub 1).fun_mul (hqp Θ₁'' Θ₂'')).congr_deriv ?_
    dsimp [q, qp]; ring
  have ht3 : HasDerivAt (fun β ↦ α * (qp v₁ v₂ β * q Θ₀' Θ₁' Θ₂' β + q 0 v₁ v₂ β * qp Θ₁' Θ₂' β))
      (α * (2 * v₂ * Θ₀' + 2 * v₁ * Θ₁')) 0 := by
    refine ((((hqp v₁ v₂).fun_mul (hq Θ₀' Θ₁' Θ₂' 0)).fun_add
      ((hq 0 v₁ v₂ 0).fun_mul (hqp Θ₁' Θ₂'))).const_mul α).congr_deriv ?_
    dsimp [q, qp]; ring
  have ht4 : HasDerivAt (fun β ↦ (1 / 2) * Real.cos (2 * q Θ₀ Θ₁ Θ₂ β) * (2 * qp Θ₁ Θ₂ β))
      (2 * Real.cos (2 * Θ₀) * Θ₂ - 2 * Real.sin (2 * Θ₀) * Θ₁ ^ 2) 0 := by
    have hcos := ((Real.hasDerivAt_cos (2 * q Θ₀ Θ₁ Θ₂ 0)).comp 0
      ((hq Θ₀ Θ₁ Θ₂ 0).const_mul 2)).const_mul (1 / 2 : ℝ)
    rw [Function.comp_def] at hcos
    refine (hcos.fun_mul ((hqp Θ₁ Θ₂).const_mul 2)).congr_deriv ?_
    simp only [q, qp, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun β : ℝ ↦ (1 - (β * v₁ + β ^ 2 * v₂) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'') +
        α * (β * v₁ + β ^ 2 * v₂) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂') -
        (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂)) + β) = F1 from
      funext fun β ↦ (hF β).deriv]
  have hF1 : HasDerivAt F1
      ((-2 * v₁ ^ 2) * Θ₀'' + 2 * Θ₂'' + α * (2 * v₂ * Θ₀' + 2 * v₁ * Θ₁') -
        (2 * Real.cos (2 * Θ₀) * Θ₂ - 2 * Real.sin (2 * Θ₀) * Θ₁ ^ 2)) 0 :=
    (((ht1.fun_add ht2).fun_add ht3).fun_sub ht4).add_const 1
  rw [hF1.deriv]; ring

theorem iteratedDeriv_two_perturbative_traveling_ode_zero_eq_zero_iff
    (α v₁ v₂ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' Θ₂ Θ₂' Θ₂'' : ℝ) :
    iteratedDeriv 2 (fun β : ℝ ↦
        (1 - (β * v₁ + β ^ 2 * v₂) ^ 2) * (Θ₀'' + β * Θ₁'' + β ^ 2 * Θ₂'') +
          α * (β * v₁ + β ^ 2 * v₂) * (Θ₀' + β * Θ₁' + β ^ 2 * Θ₂') -
          (1 / 2) * Real.sin (2 * (Θ₀ + β * Θ₁ + β ^ 2 * Θ₂)) + β) 0 = 0 ↔
      Θ₂'' - Real.cos (2 * Θ₀) * Θ₂ =
        v₁ ^ 2 * Θ₀'' - α * v₂ * Θ₀' - α * v₁ * Θ₁' - Real.sin (2 * Θ₀) * Θ₁ ^ 2 := by
  rw [iteratedDeriv_two_perturbative_traveling_ode_zero]; constructor <;> intro h <;> linarith

theorem g2_neg_of_solvability {α v₁ : ℝ} (hsolv : α * v₁ = Real.pi / 2) (ξ : ℝ) :
    g2 α v₁ 0 (-1) (-ξ) = -g2 α v₁ 0 (-1) ξ := by
  rw [g2_apply, g2_apply, theta1_eq_theta1Canon hsolv, ← theta0Canon_def,
    iteratedDeriv_two_theta0Canon, iteratedDeriv_two_theta0Canon,
    deriv_theta1Canon_neg, theta1Canon_neg, sin_two_mul_theta0Canon_neg,
    Real.tanh_neg, Real.cosh_neg]; ring

/-- Parameter-free `O(β²)` forcing component `g₂,free(ξ)`. -/
noncomputable def g2Free (ξ : ℝ) : ℝ :=
  -(Real.pi / 2) * deriv theta1Canon ξ - Real.sin (2 * theta0Canon ξ) * theta1Canon ξ ^ 2
lemma g2Free_apply (ξ : ℝ) : g2Free ξ =
    -(Real.pi / 2) * deriv theta1Canon ξ - Real.sin (2 * theta0Canon ξ) * theta1Canon ξ ^ 2 := by
  rw [g2Free]
lemma g2Free_def : g2Free = fun ξ : ℝ ↦
    -(Real.pi / 2) * deriv theta1Canon ξ - Real.sin (2 * theta0Canon ξ) * theta1Canon ξ ^ 2 :=
  funext g2Free_apply

lemma g2Free_neg (ξ : ℝ) : g2Free (-ξ) = -g2Free ξ := by
  rw [g2Free_apply, g2Free_apply, deriv_theta1Canon_neg, sin_two_mul_theta0Canon_neg,
    theta1Canon_neg]; ring

lemma g2_eq_split {α : ℝ} (hα : α ≠ 0) (v₂ ξ : ℝ) :
    g2 α (Real.pi / (2 * α)) v₂ (-1) ξ =
      (Real.pi / (2 * α)) ^ 2 * iteratedDeriv 2 theta0Canon ξ + g2Free ξ -
        α * v₂ * deriv theta0Canon ξ := by
  have hsolv : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp [hα]
  rw [g2_apply, g2Free_apply, theta1_eq_theta1Canon hsolv, ← theta0Canon_def, hsolv]; ring

private lemma g2Free_exp_bound :
    ∃ C > 0, ∀ ξ : ℝ, |g2Free ξ| ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
  obtain ⟨C₁, hC₁, hbd⟩ := theta1Canon_exp_bounds
  obtain ⟨M, hMpos, hM⟩ := bdd_theta1Canon
  refine ⟨(Real.pi / 2) * C₁ + 2 * M ^ 2, by positivity, fun ξ ↦ ?_⟩
  rw [g2Free_apply, sin_two_mul_theta0Canon]
  have hc_pos : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have h1 : |-(Real.pi / 2) * deriv theta1Canon ξ| ≤
      (Real.pi / 2) * C₁ * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity)]
    calc (Real.pi / 2) * |deriv theta1Canon ξ|
        ≤ (Real.pi / 2) * (C₁ * (1 + |ξ|) * (Real.cosh ξ)⁻¹) := by gcongr; exact (hbd ξ).2
      _ = (Real.pi / 2) * C₁ * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by ring
  have h2 : |2 * Real.tanh ξ * (Real.cosh ξ)⁻¹ * theta1Canon ξ ^ 2| ≤
      2 * M ^ 2 * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr hc_pos), abs_pow]
    calc 2 * |Real.tanh ξ| * (Real.cosh ξ)⁻¹ * |theta1Canon ξ| ^ 2
        ≤ 2 * 1 * (Real.cosh ξ)⁻¹ * M ^ 2 := by
          gcongr
          · exact (Real.abs_tanh_lt_one ξ).le
          · exact hM ξ
      _ ≤ 2 * M ^ 2 * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
          have h1le : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
          calc 2 * 1 * (Real.cosh ξ)⁻¹ * M ^ 2
              = 2 * M ^ 2 * 1 * (Real.cosh ξ)⁻¹ := by ring
            _ ≤ 2 * M ^ 2 * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by gcongr
  exact (abs_sub _ _).trans (by linarith)

private lemma continuous_g2Free : Continuous g2Free := by
  rw [g2Free_def]
  have ht1 : Continuous theta1Canon := by
    rw [theta1Canon_def]; exact (contDiff_theta1 1 (Real.pi / 2) (-1)).continuous
  have ht0 : Continuous (fun ξ : ℝ ↦ Real.sin (2 * theta0Canon ξ)) :=
    Real.continuous_sin.comp (continuous_const.mul (contDiff_theta0Canon (n := 0)).continuous)
  have hd : Continuous (deriv theta1Canon) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_deriv_theta1Canon ξ).continuousAt
  exact (continuous_const.mul hd).sub (ht0.mul (ht1.pow 2))

private lemma integrable_g2Free_mul_homSol1 : Integrable (fun ξ : ℝ ↦ g2Free ξ * homSol1 ξ) := by
  obtain ⟨C, _, hbd⟩ := g2Free_exp_bound
  refine (integrable_one_add_abs_mul_inv_cosh.const_mul C).mono'
    (continuous_g2Free.mul (contDiff_homSol1 (n := 0)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, homSol1_apply, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
  have hle1 : (Real.cosh ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)
  calc |g2Free ξ| * (Real.cosh ξ)⁻¹ ≤ (C * (1 + |ξ|) * (Real.cosh ξ)⁻¹) * 1 := by
        gcongr; exact hbd ξ
    _ = C * ((1 + |ξ|) * (Real.cosh ξ)⁻¹) := by ring

theorem integrable_g2_mul_homSol1 {α : ℝ} (hα : α ≠ 0) (v₂ : ℝ) :
    Integrable (fun ξ : ℝ ↦ g2 α (Real.pi / (2 * α)) v₂ (-1) ξ * homSol1 ξ) := by
  simp_rw [g2_eq_split hα v₂, sub_mul, add_mul]
  have h1a : Integrable (fun ξ : ℝ ↦ iteratedDeriv 2 theta0Canon ξ * homSol1 ξ) := by
    refine integrable_inv_cosh_sq.mono'
      (by simp_rw [iteratedDeriv_two_theta0Canon, homSol1_apply]; fun_prop)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, iteratedDeriv_two_theta0Canon, homSol1_apply, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ)), sq]
    calc |Real.tanh ξ| * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹
        ≤ 1 * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by
          gcongr; exact (Real.abs_tanh_lt_one ξ).le
      _ = (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by ring
  have h1 : Integrable (fun ξ : ℝ ↦
      (Real.pi / (2 * α)) ^ 2 * iteratedDeriv 2 theta0Canon ξ * homSol1 ξ) :=
    (h1a.const_mul ((Real.pi / (2 * α)) ^ 2)).congr (Eventually.of_forall fun ξ ↦ by ring)
  have h3 : Integrable (fun ξ : ℝ ↦ α * v₂ * deriv theta0Canon ξ * homSol1 ξ) := by
    simp_rw [deriv_theta0Canon, homSol1_apply]
    exact (integrable_inv_cosh_sq.const_mul (-(α * v₂))).congr
      (Eventually.of_forall fun ξ ↦ by ring)
  exact (h1.add integrable_g2Free_mul_homSol1).sub h3

theorem integral_g2_mul_homSol1 {α : ℝ} (hα : α ≠ 0) (v₂ : ℝ) :
    ∫ ξ : ℝ, g2 α (Real.pi / (2 * α)) v₂ (-1) ξ * homSol1 ξ = 2 * α * v₂ := by
  have hsolv : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp [hα]
  have hsplit : (fun ξ : ℝ ↦ g2 α (Real.pi / (2 * α)) v₂ (-1) ξ * homSol1 ξ) =
      fun ξ ↦ g2 α (Real.pi / (2 * α)) 0 (-1) ξ * homSol1 ξ +
        α * v₂ * (Real.cosh ξ)⁻¹ ^ 2 := funext fun ξ ↦ by
    rw [g2_apply, g2_apply, ← theta0Canon_def, deriv_theta0Canon, homSol1_apply]; ring
  have hint0 := integrable_g2_mul_homSol1 hα 0
  have hodd : ∀ ξ : ℝ, g2 α (Real.pi / (2 * α)) 0 (-1) (-ξ) * homSol1 (-ξ) =
      -(g2 α (Real.pi / (2 * α)) 0 (-1) ξ * homSol1 ξ) := fun ξ ↦ by
    rw [g2_neg_of_solvability hsolv, homSol1_neg]; ring
  rw [hsplit, integral_add hint0 (integrable_inv_cosh_sq.const_mul _),
    integral_of_odd_integrable hint0 hodd, zero_add, integral_const_mul, integral_inv_cosh_sq]; ring

theorem integral_g2_mul_homSol1_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (v₂ : ℝ) :
    (∫ ξ : ℝ, g2 α (Real.pi / (2 * α)) v₂ (-1) ξ * homSol1 ξ = 0) ↔ v₂ = 0 := by
  rw [integral_g2_mul_homSol1 hα v₂, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero two_ne_zero hα), fun h ↦ Or.inr h⟩

/-- Parameter-free variation-of-constants solution `Θ₂,free` for `g2Free`. -/
noncomputable def theta2Free (ξ : ℝ) : ℝ :=
  (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t) +
    (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t

lemma theta2Free_apply (ξ : ℝ) : theta2Free ξ =
    (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t) +
      (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t := by rw [theta2Free]
lemma theta2Free_def : theta2Free = fun ξ : ℝ ↦
    (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t) +
      (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t :=
  funext theta2Free_apply

/-- Full `O(β²)` wall correction `Θ₂(α, ξ) = (π / (2α))² φ_A(ξ) + Θ₂,free(ξ)`. -/
noncomputable def theta2 (α ξ : ℝ) : ℝ := (Real.pi / (2 * α)) ^ 2 * phiA ξ + theta2Free ξ
lemma theta2_apply (α ξ : ℝ) :
    theta2 α ξ = (Real.pi / (2 * α)) ^ 2 * phiA ξ + theta2Free ξ := by rw [theta2]
lemma theta2_def (α : ℝ) :
    theta2 α = fun ξ : ℝ ↦ (Real.pi / (2 * α)) ^ 2 * phiA ξ + theta2Free ξ :=
  funext (theta2_apply α)

@[simp] lemma theta2Free_zero : theta2Free 0 = 0 := by rw [theta2Free_apply]; simp
@[simp] lemma theta2_zero (α : ℝ) : theta2 α 0 = 0 := by simp [theta2_apply]

theorem theta2Free_neg (ξ : ℝ) : theta2Free (-ξ) = -theta2Free ξ := by
  have h1 : ∫ t in (0 : ℝ)..(-ξ), g2Free t * homSol2 t =
      -(∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ξ)
      (fun t ↦ g2Free t * homSol2 t)
    simp_rw [neg_zero, show ∀ t : ℝ, g2Free (-t) * homSol2 (-t) = g2Free t * homSol2 t from
      fun t ↦ by rw [g2Free_neg, homSol2_neg]; ring] at hcomp
    rw [intervalIntegral.integral_symm 0 (-ξ)] at hcomp; linarith
  have htot : ∫ t : ℝ, g2Free t * homSol1 t = 0 :=
    integral_of_odd_integrable integrable_g2Free_mul_homSol1
      (fun t ↦ by rw [g2Free_neg, homSol1_neg]; ring)
  have h2 : ∫ t in Set.Iic (-ξ), g2Free t * homSol1 t = ∫ t in Set.Iic ξ, g2Free t * homSol1 t := by
    have hcomp := integral_comp_neg_Iic (-ξ) (fun t ↦ g2Free t * homSol1 t)
    simp_rw [neg_neg, show ∀ t : ℝ, g2Free (-t) * homSol1 (-t) = -(g2Free t * homSol1 t) from
      fun t ↦ by rw [g2Free_neg, homSol1_neg]; ring, integral_neg] at hcomp
    have hsp := intervalIntegral.integral_Iic_add_Ioi (b := ξ)
      integrable_g2Free_mul_homSol1.integrableOn integrable_g2Free_mul_homSol1.integrableOn
    rw [htot] at hsp; linarith
  rw [theta2Free_apply, theta2Free_apply, homSol1_neg, homSol2_neg, h1, h2]; ring

theorem theta2_neg (α ξ : ℝ) : theta2 α (-ξ) = -theta2 α ξ := by
  rw [theta2_apply, theta2_apply, phiA_neg, theta2Free_neg]; ring

private lemma hasDerivAt_integral_Iic_of_integrable {g : ℝ → ℝ} (hg_int : Integrable g)
    (hg_cont : Continuous g) (ξ : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) (g ξ) ξ := by
  have hsub {a b : ℝ} (hab : a ≤ b) :
      ∫ t in Set.Iic b, g t = (∫ t in Set.Iic a, g t) + ∫ t in a..b, g t := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
        ← intervalIntegral.integral_of_le hab]
  rw [show (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), g t) +
      ∫ t in (0 : ℝ)..x, g t from funext fun x ↦ (le_total 0 x).elim hsub fun hx ↦ by
        have h0 := hsub hx; rw [intervalIntegral.integral_symm x 0]; linarith]
  exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 ξ)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hg_cont.continuousAt).const_add _

lemma theta2Free_vop :
    (∀ ξ, HasDerivAt theta2Free ((-(1 / 2) * deriv homSol1 ξ * ∫ t in (0 : ℝ)..ξ,
        g2Free t * homSol2 t) + (1 / 2) * deriv homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t)
      ξ) ∧
    (∀ ξ, HasDerivAt (deriv theta2Free)
      ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta2Free ξ + g2Free ξ) ξ) ∧
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * theta0Canon ξ)) g2Free theta2Free := by
  have hf2 : Continuous (fun t ↦ g2Free t * homSol2 t) :=
    continuous_g2Free.mul (contDiff_homSol2 (n := 0)).continuous
  have hf1 : Continuous (fun t ↦ g2Free t * homSol1 t) :=
    continuous_g2Free.mul (contDiff_homSol1 (n := 0)).continuous
  have hvp := secondOrder_variationOfParameters (f₀ := fun ξ ↦ -(1 - 2 * (Real.cosh ξ)⁻¹ ^ 2))
    (continuous_const.sub (continuous_const.mul
      ((Real.continuous_cosh.inv₀ fun ξ ↦ (Real.cosh_pos ξ).ne').pow 2))).neg continuous_g2Free
    (fun ξ ↦ by rw [deriv_homSol1]; exact hasDerivAt_homSol1 ξ)
    (fun ξ ↦ by simpa only [neg_neg] using hasDerivAt_deriv_homSol1 ξ)
    (fun ξ ↦ by rw [deriv_homSol2]; exact hasDerivAt_homSol2 ξ)
    (fun ξ ↦ by simpa only [neg_neg] using hasDerivAt_deriv_homSol2 ξ)
    (fun ξ ↦ (intervalIntegral.integral_hasDerivAt_right (hf2.intervalIntegrable 0 ξ)
      (hf2.stronglyMeasurableAtFilter volume (𝓝 ξ)) hf2.continuousAt).const_mul (-(1 / 2 : ℝ)))
    (fun ξ ↦ (hasDerivAt_integral_Iic_of_integrable integrable_g2Free_mul_homSol1
      hf1 ξ).const_mul (1 / 2 : ℝ)) (fun ξ ↦ by ring) (fun ξ ↦ by
        have hW := wronskian_homSol1_homSol2 ξ
        rw [TauCeti.scalarWronskian_apply] at hW; linear_combination (1 / 2) * g2Free ξ * hW)
  rw [show (fun ξ ↦ (-(1 / 2) * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t) * homSol1 ξ +
      ((1 / 2) * ∫ t in Set.Iic ξ, g2Free t * homSol1 t) * homSol2 ξ) = theta2Free from
      funext fun ξ ↦ by rw [theta2Free_apply]; ring] at hvp
  obtain ⟨hc, hode⟩ := (isSecondOrderLinearSol_iff _ _ _).mp hvp.2.2
  refine ⟨fun ξ ↦ (hvp.1 ξ).congr_deriv (by ring),
    fun ξ ↦ (hvp.2.1 ξ).congr_deriv (by ring), (isSecondOrderLinearSol_iff _ _ _).mpr ⟨hc,
      fun ξ ↦ ?_⟩⟩
  have h := hode ξ; rw [cos_two_mul_theta0Canon]; linarith

theorem isSecondOrderLinearSol_theta2Free :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * theta0Canon ξ)) g2Free theta2Free :=
  theta2Free_vop.2.2

theorem isSecondOrderLinearSol_theta2 {α : ℝ} (hα : α ≠ 0) :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * theta0Canon ξ))
      (g2 α (Real.pi / (2 * α)) 0 (-1)) (theta2 α) := by
  obtain ⟨hc_phiA, hode_phiA⟩ := (isSecondOrderLinearSol_iff _ _ _).mp isSecondOrderLinearSol_phiA
  obtain ⟨hc_t2f, hode_t2f⟩ :=
    (isSecondOrderLinearSol_iff _ _ _).mp isSecondOrderLinearSol_theta2Free
  have hsmul_cd : ContDiff ℝ 2 (fun t : ℝ ↦ (Real.pi / (2 * α)) ^ 2 * phiA t) :=
    contDiff_const.mul contDiff_phiA
  have hc : ContDiff ℝ 2 (theta2 α) := by
    rw [theta2_def]
    exact hsmul_cd.add hc_t2f
  rw [isSecondOrderLinearSol_iff]
  refine ⟨hc, fun ξ ↦ ?_⟩
  have heq : theta2 α = (fun t : ℝ ↦ (Real.pi / (2 * α)) ^ 2 * phiA t) + theta2Free :=
    funext fun t ↦ by simp [theta2_apply, Pi.add_apply]
  have hid : iteratedDeriv 2 (theta2 α) ξ =
      (Real.pi / (2 * α)) ^ 2 * iteratedDeriv 2 phiA ξ + iteratedDeriv 2 theta2Free ξ := by
    rw [heq, iteratedDeriv_add hsmul_cd.contDiffAt hc_t2f.contDiffAt,
      iteratedDeriv_const_mul_field]
  rw [hid, g2_eq_split hα 0 ξ]; simp only [mul_zero, zero_mul, sub_zero, theta2_apply]
  linear_combination (Real.pi / (2 * α)) ^ 2 * hode_phiA ξ + hode_t2f ξ

lemma deriv_theta2 (α ξ : ℝ) :
    deriv (theta2 α) ξ = (Real.pi / (2 * α)) ^ 2 * deriv phiA ξ + deriv theta2Free ξ := by
  rw [theta2_def]
  exact ((((hasDerivAt_phiA ξ).const_mul ((Real.pi / (2 * α)) ^ 2)).fun_add
    (theta2Free_vop.1 ξ)).congr_deriv
      (by rw [deriv_phiA, (theta2Free_vop.1 ξ).deriv])).deriv

lemma deriv_theta2Free_neg (ξ : ℝ) : deriv theta2Free (-ξ) = deriv theta2Free ξ := by
  have hd := ((theta2Free_vop.1 (-ξ)).differentiableAt.hasDerivAt.comp ξ
    (hasDerivAt_id ξ).neg).deriv
  have h2 := ((theta2Free_vop.1 ξ).differentiableAt.hasDerivAt.fun_neg).deriv
  rw [Function.comp_def] at hd
  rw [show (fun x ↦ theta2Free (-x)) = fun x ↦ -theta2Free x from funext theta2Free_neg] at hd
  rw [hd] at h2; linarith

lemma deriv_theta2_neg (α ξ : ℝ) : deriv (theta2 α) (-ξ) = deriv (theta2 α) ξ := by
  have hdiff : ∀ x, DifferentiableAt ℝ (theta2 α) x := fun x ↦ by
    rw [theta2_def]; exact ((contDiff_phiA (n :=
      1)).differentiable (by norm_num) x |>.const_mul _).add
      (theta2Free_vop.1 x).differentiableAt
  have hd := ((hdiff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_id ξ).neg).deriv
  have h2 := ((hdiff ξ).hasDerivAt.fun_neg).deriv
  rw [Function.comp_def] at hd
  rw [show (fun x ↦ theta2 α (-x)) = fun x ↦ -theta2 α x from funext (theta2_neg α)] at hd
  rw [hd] at h2; linarith

private lemma theta2Free_Iic_bound :
    ∃ Cg > 0, (∀ ξ : ℝ, |g2Free ξ| ≤ Cg * (1 + |ξ|) * (Real.cosh ξ)⁻¹) ∧
      ∀ ξ : ℝ, 0 ≤ ξ →
        |∫ t in Set.Iic ξ, g2Free t * homSol1 t| ≤ (16 * Cg / 3) * Real.exp (-(3 / 2 * ξ)) := by
  obtain ⟨Cg, hCg, hg⟩ := g2Free_exp_bound
  have htot : ∫ t : ℝ, g2Free t * homSol1 t = 0 :=
    integral_of_odd_integrable integrable_g2Free_mul_homSol1
      (fun t ↦ by rw [g2Free_neg, homSol1_neg]; ring)
  have hIic : ∀ ξ : ℝ,
      ∫ t in Set.Iic ξ, g2Free t * homSol1 t = -∫ t in Set.Ici ξ, g2Free t * homSol1 t := fun ξ ↦ by
    have hsp := intervalIntegral.integral_Iic_add_Ioi (b := ξ)
      integrable_g2Free_mul_homSol1.integrableOn integrable_g2Free_mul_homSol1.integrableOn
    rw [htot] at hsp; rw [integral_Ici_eq_integral_Ioi]; linarith
  refine ⟨Cg, hCg, hg, fun ξ hξ ↦ ?_⟩
  rw [hIic, abs_neg]
  have hint1 : IntegrableOn (fun t : ℝ ↦ (8 * Cg) * Real.exp (-(3 / 2) * t)) (Set.Ici ξ) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi ξ (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _
  have hbd1 : ∀ t ∈ Set.Ici ξ, ‖g2Free t * homSol1 t‖ ≤ (8 * Cg) * Real.exp (-(3 / 2) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := hξ.trans ht
    have h1t : 1 + t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    rw [Real.norm_eq_abs, abs_mul, homSol1_apply, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
    calc |g2Free t| * (Real.cosh t)⁻¹ ≤ (Cg * (1 + t) * (Real.cosh t)⁻¹) * (Real.cosh t)⁻¹ := by
          gcongr; simpa [abs_of_nonneg ht0] using hg t
      _ ≤ (Cg * (2 * Real.exp (t / 2)) * (2 * Real.exp (-t))) * (2 * Real.exp (-t)) := by
          gcongr
          · simpa [abs_of_nonneg ht0] using inv_cosh_le_two_exp_neg_abs t
          · simpa [abs_of_nonneg ht0] using inv_cosh_le_two_exp_neg_abs t
      _ = (8 * Cg) * (Real.exp (t / 2) * Real.exp (-t) * Real.exp (-t)) := by ring
      _ = (8 * Cg) * Real.exp (-(3 / 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hnorm := norm_integral_le_of_norm_le hint1
    (ae_restrict_of_forall_mem measurableSet_Ici hbd1)
  have heval : ∫ t in Set.Ici ξ, (8 * Cg) * Real.exp (-(3 / 2) * t) =
      (16 * Cg / 3) * Real.exp (-(3 / 2 * ξ)) := by
    rw [integral_const_mul, integral_Ici_eq_integral_Ioi]
    have hd : ∀ t ∈ Set.Ici ξ,
        HasDerivAt (fun x ↦ -(2 / 3 : ℝ) * Real.exp (-(3 / 2) * x))
          (Real.exp (-(3 / 2) * t)) t := fun t _ ↦
      (((Real.hasDerivAt_exp (-(3 / 2) * t)).comp t
        ((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ)))).const_mul (-(2 / 3 : ℝ))).congr_deriv
        (by ring)
    have hlim : Tendsto (fun x : ℝ ↦ -(2 / 3 : ℝ) * Real.exp (-(3 / 2) * x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(3 / 2 : ℝ) < 0) tendsto_id)).const_mul
        (-(2 / 3 : ℝ))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ ↦ (Real.exp_pos _).le) hlim]
    ring_nf
  rw [Real.norm_eq_abs] at hnorm; linarith

private lemma abs_homSol2_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    |homSol2 t| ≤ 2 * (1 + t) * Real.cosh t := by
  rw [homSol2_apply]
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hs : |Real.sinh t| ≤ Real.cosh t := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hinv : |t * (Real.cosh t)⁻¹| ≤ t * Real.cosh t := by
    rw [abs_mul, abs_of_nonneg ht, abs_of_pos (inv_pos.mpr hc)]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_one_of_one_le₀ (Real.one_le_cosh t)).trans (Real.one_le_cosh t)) ht
  have h1 : |Real.sinh t + t * (Real.cosh t)⁻¹| ≤ (1 + t) * Real.cosh t :=
    (abs_add_le _ _).trans (by
      linarith [show Real.cosh t + t * Real.cosh t = (1 + t) * Real.cosh t by ring])
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) hc.le]

private lemma abs_deriv_homSol2_le_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |deriv homSol2 ξ| ≤ 2 * (1 + ξ) * Real.cosh ξ := by
  rw [deriv_homSol2]
  have hcpos := Real.cosh_pos ξ
  have hc1 : (Real.cosh ξ)⁻¹ ≤ Real.cosh ξ :=
    (inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)).trans (Real.one_le_cosh ξ)
  have ht1 : |ξ * Real.tanh ξ * (Real.cosh ξ)⁻¹| ≤ ξ * Real.cosh ξ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hξ, abs_of_pos (inv_pos.mpr hcpos)]
    calc ξ * |Real.tanh ξ| * (Real.cosh ξ)⁻¹ ≤ ξ * 1 * Real.cosh ξ := by
          gcongr; exact (Real.abs_tanh_lt_one ξ).le
      _ = ξ * Real.cosh ξ := by ring
  have hadd : |Real.cosh ξ + (Real.cosh ξ)⁻¹| ≤ Real.cosh ξ + Real.cosh ξ :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_of_pos hcpos])
      (by rw [abs_of_pos (inv_pos.mpr hcpos)]; exact hc1))
  have hsub := (abs_sub _ _).trans (add_le_add hadd ht1)
  have hnn : 0 ≤ ξ * Real.cosh ξ := mul_nonneg hξ hcpos.le
  linarith

private lemma exp_half_poly_bound (k : ℕ) : ∃ K > 0, ∀ ξ : ℝ,
    |ξ| ^ k * Real.exp (-(1 / 2 * |ξ|)) ≤ K * Real.exp (-(1 / 4 * |ξ|)) :=
  ⟨(4 : ℝ) ^ k * (Nat.factorial k : ℝ) + 1, by positivity, fun ξ ↦ by
    have h := abs_pow_mul_exp_neg_le k (by norm_num : (0 : ℝ) < 1 / 2) ξ
    have h1 : (2 / (1 / 2 : ℝ)) ^ k * (Nat.factorial k : ℝ) ≤
        (4 : ℝ) ^ k * (Nat.factorial k : ℝ) + 1 := by norm_num
    calc |ξ| ^ k * Real.exp (-(1 / 2 * |ξ|))
        ≤ (2 / (1 / 2 : ℝ)) ^ k * (Nat.factorial k : ℝ) *
            Real.exp (-((1 / 2 / 2) * |ξ|)) := h
      _ = (2 / (1 / 2 : ℝ)) ^ k * (Nat.factorial k : ℝ) *
            Real.exp (-(1 / 4 * |ξ|)) := by ring_nf
      _ ≤ _ := by gcongr⟩

lemma theta2Free_exp_bound :
    ∃ C > 0, ∀ ξ : ℝ,
      |theta2Free ξ| ≤ C * Real.exp (-(1 / 4 * |ξ|)) ∧
      |deriv theta2Free ξ| ≤ C * Real.exp (-(1 / 4 * |ξ|)) := by
  obtain ⟨Cg, hCg, hg, hIic_bd⟩ := theta2Free_Iic_bound
  obtain ⟨K1, hK1p, hK1⟩ := exp_half_poly_bound 1
  obtain ⟨K3, hK3p, hK3⟩ := exp_half_poly_bound 3
  let C : ℝ := (2 * Cg + 16 * Cg / 3) * (4 * (1 + K3) + 2 * (1 + K1))
  have hge0 : ∀ ξ : ℝ, 0 ≤ ξ →
      |theta2Free ξ| ≤ C * Real.exp (-(1 / 4 * ξ)) ∧
      |deriv theta2Free ξ| ≤ C * Real.exp (-(1 / 4 * ξ)) := fun ξ hξ ↦ by
    have hI0_bd : |∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t| ≤ 2 * Cg * (1 + ξ) ^ 2 * ξ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hξ] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ)
          (f := fun t ↦ g2Free t * homSol2 t) (C := 2 * Cg * (1 + ξ) ^ 2) fun t ht ↦ by
        rw [Set.uIoc_of_le hξ] at ht
        have ht0 : 0 ≤ t := ht.1.le
        rw [Real.norm_eq_abs, abs_mul]
        calc |g2Free t| * |homSol2 t|
            ≤ (Cg * (1 + t) * (Real.cosh t)⁻¹) * (2 * (1 + t) * Real.cosh t) := by
              gcongr
              · simpa [abs_of_nonneg ht0] using hg t
              · exact abs_homSol2_le_of_nonneg ht0
          _ = 2 * Cg * (1 + t) ^ 2 := by field_simp [(Real.cosh_pos t).ne']
          _ ≤ 2 * Cg * (1 + ξ) ^ 2 := by gcongr; exact ht.2
    have hpoly_cubic : (1 + ξ) ^ 2 * ξ ≤ 4 * (1 + ξ ^ 3) := by
      have hid : 4 * (1 + ξ ^ 3) - (1 + ξ) ^ 2 * ξ =
          2 * ((ξ - 1) ^ 2 * (ξ + 1)) + ξ ^ 3 + ξ + 2 := by ring
      have h1 : 0 ≤ (ξ - 1) ^ 2 * (ξ + 1) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith [pow_nonneg hξ 3]
    have hinv_e : (Real.cosh ξ)⁻¹ ≤ 2 * Real.exp (-ξ) := by
      simpa [abs_of_nonneg hξ] using inv_cosh_le_two_exp_neg_abs ξ
    have h1_half : (1 + ξ) * Real.exp (-(1 / 2 * ξ)) ≤ (1 + K1) * Real.exp (-(1 / 4 * ξ)) := by
      have hk := hK1 ξ; simp only [abs_of_nonneg hξ, pow_one] at hk
      have he : Real.exp (-(1 / 2 * ξ)) ≤ Real.exp (-(1 / 4 * ξ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3_half : (1 + ξ ^ 3) * Real.exp (-ξ) ≤ (1 + K3) * Real.exp (-(1 / 4 * ξ)) := by
      have hk := hK3 ξ; simp only [abs_of_nonneg hξ] at hk
      have he : Real.exp (-ξ) ≤ Real.exp (-(1 / 4 * ξ)) := Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-ξ) ≤ Real.exp (-(1 / 2 * ξ)) := Real.exp_le_exp.mpr (by linarith)
      have hle : ξ ^ 3 * Real.exp (-ξ) ≤ ξ ^ 3 * Real.exp (-(1 / 2 * ξ)) := by gcongr
      linarith
    have hc_prod : Real.cosh ξ * Real.exp (-(3 / 2 * ξ)) ≤ Real.exp (-(1 / 2 * ξ)) := by
      have hce : Real.cosh ξ ≤ Real.exp ξ := by simpa [abs_of_nonneg hξ] using cosh_le_exp_abs ξ
      calc Real.cosh ξ * Real.exp (-(3 / 2 * ξ)) ≤ Real.exp ξ * Real.exp (-(3 / 2 * ξ)) := by gcongr
        _ = Real.exp (-(1 / 2 * ξ)) := by rw [← Real.exp_add]; congr 1; ring
    have ht1_bd : |-(1 / 2 : ℝ) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t| ≤
        (2 * Cg) * (4 * (1 + K3)) * Real.exp (-(1 / 4 * ξ)) := by
      rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num), homSol1_apply,
        abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
      calc (1 / 2) * (Real.cosh ξ)⁻¹ * |∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t|
          ≤ (1 / 2) * (2 * Real.exp (-ξ)) * (2 * Cg * (1 + ξ) ^ 2 * ξ) := by gcongr
        _ = (2 * Cg) * ((1 + ξ) ^ 2 * ξ) * Real.exp (-ξ) := by ring
        _ ≤ (2 * Cg) * (4 * (1 + ξ ^ 3)) * Real.exp (-ξ) := by gcongr
        _ = (2 * Cg) * 4 * ((1 + ξ ^ 3) * Real.exp (-ξ)) := by ring
        _ ≤ (2 * Cg) * 4 * ((1 + K3) * Real.exp (-(1 / 4 * ξ))) := by gcongr
        _ = _ := by ring
    have hdt1_bd : |-(1 / 2 : ℝ) * deriv homSol1 ξ * ∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t| ≤
        (2 * Cg) * (4 * (1 + K3)) * Real.exp (-(1 / 4 * ξ)) := by
      rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num), deriv_homSol1,
        neg_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
      have hdh1 : |Real.tanh ξ| * (Real.cosh ξ)⁻¹ ≤ 2 * Real.exp (-ξ) :=
        (mul_le_of_le_one_left (inv_pos.mpr (Real.cosh_pos ξ)).le
          (Real.abs_tanh_lt_one ξ).le).trans hinv_e
      calc (1 / 2) * (|Real.tanh ξ| * (Real.cosh ξ)⁻¹) * |∫ t in (0 : ℝ)..ξ, g2Free t * homSol2 t|
          ≤ (1 / 2) * (2 * Real.exp (-ξ)) * (2 * Cg * (1 + ξ) ^ 2 * ξ) := by gcongr
        _ = (2 * Cg) * ((1 + ξ) ^ 2 * ξ) * Real.exp (-ξ) := by ring
        _ ≤ (2 * Cg) * (4 * (1 + ξ ^ 3)) * Real.exp (-ξ) := by gcongr
        _ = (2 * Cg) * 4 * ((1 + ξ ^ 3) * Real.exp (-ξ)) := by ring
        _ ≤ (2 * Cg) * 4 * ((1 + K3) * Real.exp (-(1 / 4 * ξ))) := by gcongr
        _ = _ := by ring
    have ht2_bd : |(1 / 2 : ℝ) * homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t| ≤
        (16 * Cg / 3) * (1 + K1) * Real.exp (-(1 / 4 * ξ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      calc (1 / 2) * |homSol2 ξ| * |∫ t in Set.Iic ξ, g2Free t * homSol1 t|
          ≤ (1 / 2) * (2 * (1 + ξ) * Real.cosh ξ) * ((16 * Cg / 3) * Real.exp (-(3 / 2 * ξ))) := by
            gcongr
            · exact abs_homSol2_le_of_nonneg hξ
            · exact hIic_bd ξ hξ
        _ = (16 * Cg / 3) * (1 + ξ) * (Real.cosh ξ * Real.exp (-(3 / 2 * ξ))) := by ring
        _ ≤ (16 * Cg / 3) * (1 + ξ) * Real.exp (-(1 / 2 * ξ)) := by gcongr
        _ = (16 * Cg / 3) * ((1 + ξ) * Real.exp (-(1 / 2 * ξ))) := by ring
        _ ≤ (16 * Cg / 3) * ((1 + K1) * Real.exp (-(1 / 4 * ξ))) := by gcongr
        _ = _ := by ring
    have hdt2_bd : |(1 / 2 : ℝ) * deriv homSol2 ξ * ∫ t in Set.Iic ξ, g2Free t * homSol1 t| ≤
        (16 * Cg / 3) * (1 + K1) * Real.exp (-(1 / 4 * ξ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      calc (1 / 2) * |deriv homSol2 ξ| * |∫ t in Set.Iic ξ, g2Free t * homSol1 t|
          ≤ (1 / 2) * (2 * (1 + ξ) * Real.cosh ξ) * ((16 * Cg / 3) * Real.exp (-(3 / 2 * ξ))) := by
            gcongr
            · exact abs_deriv_homSol2_le_of_nonneg hξ
            · exact hIic_bd ξ hξ
        _ = (16 * Cg / 3) * (1 + ξ) * (Real.cosh ξ * Real.exp (-(3 / 2 * ξ))) := by ring
        _ ≤ (16 * Cg / 3) * (1 + ξ) * Real.exp (-(1 / 2 * ξ)) := by gcongr
        _ = (16 * Cg / 3) * ((1 + ξ) * Real.exp (-(1 / 2 * ξ))) := by ring
        _ ≤ (16 * Cg / 3) * ((1 + K1) * Real.exp (-(1 / 4 * ξ))) := by gcongr
        _ = _ := by ring
    have hc0 : (2 * Cg) * (4 * (1 + K3)) + (16 * Cg / 3) * (1 + K1) ≤ C := by
      refine sub_nonneg.mp ?_
      rw [show C - ((2 * Cg) * (4 * (1 + K3)) + (16 * Cg / 3) * (1 + K1)) =
          (28 / 3) * Cg * (1 + K1) + (64 / 3) * Cg * (1 + K3) by dsimp [C]; ring]
      positivity
    have hsum : (2 * Cg) * (4 * (1 + K3)) * Real.exp (-(1 / 4 * ξ)) +
        (16 * Cg / 3) * (1 + K1) * Real.exp (-(1 / 4 * ξ)) ≤
        C * Real.exp (-(1 / 4 * ξ)) := by
      calc _ = ((2 * Cg) * (4 * (1 + K3)) + (16 * Cg / 3) * (1 + K1)) *
              Real.exp (-(1 / 4 * ξ)) := by ring
        _ ≤ C * Real.exp (-(1 / 4 * ξ)) := by gcongr
    refine ⟨?_, ?_⟩
    · rw [theta2Free_apply]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [(theta2Free_vop.1 ξ).deriv]
      exact (abs_add_le _ _).trans (by linarith)
  refine ⟨C, by positivity, fun ξ ↦ ?_⟩
  rcases le_total 0 ξ with hξ | hξ
  · simpa [abs_of_nonneg hξ] using hge0 ξ hξ
  · have h := hge0 (-ξ) (neg_nonneg.mpr hξ)
    rw [theta2Free_neg, abs_neg, deriv_theta2Free_neg] at h
    simpa [abs_of_nonpos hξ] using h

theorem theta2_exp_bound (α : ℝ) :
    ∃ C > 0, ∀ ξ : ℝ,
      |theta2 α ξ| ≤ C * Real.exp (-(1 / 4 * |ξ|)) ∧
      |deriv (theta2 α) ξ| ≤ C * Real.exp (-(1 / 4 * |ξ|)) := by
  obtain ⟨C₂, hC₂, hbd⟩ := theta2Free_exp_bound
  obtain ⟨K, hKp, hK0⟩ := exp_half_poly_bound 1
  have hK : ∀ ξ : ℝ, |ξ| * Real.exp (-|ξ|) ≤ K * Real.exp (-(1 / 4 * |ξ|)) := fun ξ ↦ by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg ξ] : -|ξ| ≤ -(1 / 2 * |ξ|))) (abs_nonneg ξ)
    have h2 := hK0 ξ; rw [pow_one] at h2; exact h1.trans h2
  let A := (Real.pi / (2 * α)) ^ 2
  refine ⟨C₂ + A * (2 + 2 * K), by positivity, fun ξ ↦ ?_⟩
  have hphi : |phiA ξ| ≤ K * Real.exp (-(1 / 4 * |ξ|)) := by
    rw [phiA_apply, homSol1_apply, neg_mul, neg_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    calc (1 / 2) * |ξ| * (Real.cosh ξ)⁻¹ ≤ (1 / 2) * |ξ| * (2 * Real.exp (-|ξ|)) := by
          gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
      _ = |ξ| * Real.exp (-|ξ|) := by ring
      _ ≤ K * Real.exp (-(1 / 4 * |ξ|)) := hK ξ
  have hdphi : |deriv phiA ξ| ≤ (2 + 2 * K) * Real.exp (-(1 / 4 * |ξ|)) := by
    rw [deriv_phiA, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    have h1 : |(1 / 2) * ξ * Real.tanh ξ - 1 / 2| ≤ 1 + |ξ| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      have ht := mul_le_of_le_one_right (abs_nonneg ξ) (Real.abs_tanh_lt_one ξ).le
      linarith [abs_nonneg ξ]
    have he4 : Real.exp (-|ξ|) ≤ Real.exp (-(1 / 4 * |ξ|)) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg ξ])
    have h1K := hK ξ
    calc |(1 / 2) * ξ * Real.tanh ξ - 1 / 2| * (Real.cosh ξ)⁻¹
        ≤ (1 + |ξ|) * (2 * Real.exp (-|ξ|)) := by
          gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
      _ = 2 * Real.exp (-|ξ|) + 2 * (|ξ| * Real.exp (-|ξ|)) := by ring
      _ ≤ 2 * Real.exp (-(1 / 4 * |ξ|)) + 2 * (K * Real.exp (-(1 / 4 * |ξ|))) :=
          add_le_add (mul_le_mul_of_nonneg_left he4 zero_le_two)
            (mul_le_mul_of_nonneg_left h1K zero_le_two)
      _ = _ := by ring
  have hAnn : 0 ≤ A := sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [theta2_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hAnn]
    calc A * |phiA ξ| + |theta2Free ξ|
        ≤ A * (K * Real.exp (-(1 / 4 * |ξ|))) + C₂ * Real.exp (-(1 / 4 * |ξ|)) := by
          gcongr; exact (hbd ξ).1
      _ = (C₂ + A * K) * Real.exp (-(1 / 4 * |ξ|)) := by ring
      _ ≤ (C₂ + A * (2 + 2 * K)) * Real.exp (-(1 / 4 * |ξ|)) := by gcongr; linarith
  · rw [deriv_theta2 α ξ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hAnn]
    calc A * |deriv phiA ξ| + |deriv theta2Free ξ|
        ≤ A * ((2 + 2 * K) * Real.exp (-(1 / 4 * |ξ|))) + C₂ * Real.exp (-(1 / 4 * |ξ|)) := by
          gcongr; exact (hbd ξ).2
      _ = (C₂ + A * (2 + 2 * K)) * Real.exp (-(1 / 4 * |ξ|)) := by ring

theorem tendsto_theta2Free_atTop : Tendsto theta2Free atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := theta2Free_exp_bound
  have ht : Tendsto (fun ξ : ℝ ↦ C * Real.exp (-(1 / 4 * |ξ|))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)))).const_mul C
  exact squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs]; exact (hbd ξ).1) ht

theorem tendsto_theta2_atTop (α : ℝ) : Tendsto (theta2 α) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := theta2_exp_bound α
  have ht : Tendsto (fun ξ : ℝ ↦ C * Real.exp (-(1 / 4 * |ξ|))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)))).const_mul C
  exact squeeze_zero_norm' (Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs]; exact (hbd ξ).1) ht

theorem integrable_deriv_theta2Free : Integrable (deriv theta2Free) := by
  obtain ⟨C, _, hbd⟩ := theta2Free_exp_bound
  exact ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C).mono'
    (continuous_iff_continuousAt.mpr fun ξ ↦
      (theta2Free_vop.2.1 ξ).continuousAt).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact (hbd ξ).2)

theorem integrable_deriv_theta2 (α : ℝ) : Integrable (deriv (theta2 α)) := by
  obtain ⟨C, _, hbd⟩ := theta2_exp_bound α
  have hc : Continuous (deriv (theta2 α)) := by
    rw [show deriv (theta2 α) = fun ξ ↦ (Real.pi / (2 * α)) ^ 2 * deriv phiA ξ +
        deriv theta2Free ξ from funext (deriv_theta2 α)]
    exact (continuous_const.mul ((contDiff_phiA (n := 1)).continuous_deriv (by norm_num))).add
      (continuous_iff_continuousAt.mpr fun ξ ↦ (theta2Free_vop.2.1 ξ).continuousAt)
  exact ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact (hbd ξ).2)

end Papers.arxiv_2509_22241
