module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogGaussianDeriv
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Derivative Commutation on the Smooth Compressible Shear-Flow Profile

`dt1`, `dxCoord 0`, and `dt2` integrability and differentiation-under-the-integral commutation
lemmas for the smooth compressible Couette/shear-flow profile `(shearContRho, shearContU,
shearContT)` of `arXiv:2510.04197v2`.

## Main results

- `dt1_fEq_shearCont`, `dt1_gEq_shearCont`, `dxCoord_zero_fEq_shearCont`,
  `dxCoord_zero_gEq_shearCont`: vanishing of `dt1` and `dxCoord 0`.
- `integrable_shearF0`, `integral_energyIntegrand_shearCont`: velocity-moment integrability and
  energy decomposition on the shear-flow profile.
- `dt2_mul_fEq_shearCont`, `dt2_fEq_shearCont`, `dt2_coord_mul_fEq_shearCont`,
  `dt2_energyIntegrand_shearCont`: `dt2` integrability and integral commutation at
  `(0, 0, ![0, 1/2])`.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-- `dt1` vanishes identically on `fEq` of the shear-flow profile. -/
theorem dt1_fEq_shearCont (μ₀ t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    dt1 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) t₁ t₂ x = 0 := by
  rw [dt1_congr (G := fun _ ↦
    fEq 2 (shearContRho (t₁, t₂, x)) (shearContU (t₁, t₂, x)) 1 (shearContT μ₀ (t₁, t₂, x)) v)
    (fun _ ↦ by simp only [shearContRho_apply, shearContU_apply, shearContT_apply]), dt1_const]

/-- `dt1` vanishes identically on `gEq` of the shear-flow profile. -/
theorem dt1_gEq_shearCont (split : EnergySplit) (μ₀ t₁ t₂ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    dt1 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z) v)
      t₁ t₂ x = 0 := by
  rw [dt1_congr (G := fun _ ↦
    gEq split 2 (shearContRho (t₁, t₂, x)) (shearContU (t₁, t₂, x)) 1 2
      (shearContT μ₀ (t₁, t₂, x)) v)
    (fun _ ↦ by simp only [shearContRho_apply, shearContU_apply, shearContT_apply]), dt1_const]

/-- `dxCoord 0` vanishes identically on `fEq` of the shear-flow profile. -/
theorem dxCoord_zero_fEq_shearCont (μ₀ t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 0 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v)
      t₁ t₂ x = 0 :=
  dxCoord_zero_of_depends_on_coord1 (G := fun r ↦
    fEq 2 (2 + r)⁻¹ (WithLp.toLp 2 ![r, 0]) 1 ((2 + r) * (1 + (μ₀ / 2) * t₂)) v)
    (fun y ↦ by simp only [shearContRho_apply, shearContU_apply, shearContT_apply])

/-- `dxCoord 0` vanishes identically on `gEq` of the shear-flow profile. -/
theorem dxCoord_zero_gEq_shearCont (split : EnergySplit) (μ₀ t₁ t₂ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    dxCoord 0 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z) v)
      t₁ t₂ x = 0 :=
  dxCoord_zero_of_depends_on_coord1 (G := fun r ↦
    gEq split 2 (2 + r)⁻¹ (WithLp.toLp 2 ![r, 0]) 1 2 ((2 + r) * (1 + (μ₀ / 2) * t₂)) v)
    (fun y ↦ by simp only [shearContRho_apply, shearContU_apply, shearContT_apply])

private lemma shearCont_t2_slice (μ₀ s : ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    shearContRho (0, s, x₀) = 2 / 5 ∧
    shearContU (0, s, x₀) = WithLp.toLp 2 ![1 / 2, 0] ∧
    shearContT μ₀ (0, s, x₀) = (5 / 2 : ℝ) * (1 + (μ₀ / 2) * s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [shearContRho_apply]; norm_num
  · simp [shearContU_apply]
  · simp [shearContT_apply]; norm_num

private lemma shearCont_t2_gauss_setup (μ₀ : ℝ) :
    let T₂ : ℝ → ℝ := fun s ↦ (5 / 2 : ℝ) * (1 + (μ₀ / 2) * s)
    let T₂' : ℝ → ℝ := fun _ ↦ (5 / 4 : ℝ) * μ₀
    let a₂ : ℝ → ℝ := fun s ↦ (2 / 5 : ℝ) / (2 * Real.pi * T₂ s)
    let a₂' : ℝ → ℝ := fun s ↦ -((Real.pi)⁻¹ * μ₀ / 25) * ((1 + (μ₀ / 2) * s) ^ 2)⁻¹
    let r : ℝ := 1 / (|μ₀| + 1)
    0 < r ∧ (∀ s ∈ ball (0 : ℝ) r, 0 < T₂ s) ∧
    (∀ s ∈ ball (0 : ℝ) r, HasDerivAt T₂ (T₂' s) s) ∧
    (∀ s ∈ ball (0 : ℝ) r, HasDerivAt a₂ (a₂' s) s) ∧
    ContinuousOn a₂' (ball (0 : ℝ) r) := by
  intro T₂ T₂' a₂ a₂' r
  have hr : 0 < r := by positivity
  have h1m : ∀ s ∈ ball (0 : ℝ) r, (1 / 2 : ℝ) < 1 + (μ₀ / 2) * s := fun s hs ↦ by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hmul : |μ₀ * s| < 1 := by
      rw [abs_mul]
      rcases eq_or_ne μ₀ 0 with rfl | hne
      · simp
      · have hlt1 : |μ₀| * r < 1 := by
          dsimp only [r]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg μ₀]
        exact (mul_lt_mul_of_pos_left hs (abs_pos.mpr hne)).trans hlt1
    linarith [(abs_lt.mp hmul).1]
  have hT_pos : ∀ s ∈ ball (0 : ℝ) r, 0 < T₂ s := fun s hs ↦
    mul_pos (by norm_num) (lt_trans (by norm_num) (h1m s hs))
  have hTd : ∀ s ∈ ball (0 : ℝ) r, HasDerivAt T₂ (T₂' s) s := fun s _ ↦
    (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul (μ₀ / 2))).const_mul
      (5 / 2 : ℝ)).congr_deriv (by dsimp only [T₂']; ring)
  have ha : ∀ s ∈ ball (0 : ℝ) r, HasDerivAt a₂ (a₂' s) s := fun s hs ↦ by
    have h1ne : 1 + (μ₀ / 2) * s ≠ 0 := by linarith [h1m s hs]
    refine (((hTd s hs).const_mul (2 * Real.pi)).inv
      (mul_ne_zero (by positivity) (hT_pos s hs).ne') |>.const_mul (2 / 5 : ℝ)).congr_deriv ?_
    dsimp only [a₂', T₂, T₂']; field_simp [h1ne, Real.pi_ne_zero]; ring
  have ha' : ContinuousOn a₂' (ball (0 : ℝ) r) := by
    refine ContinuousOn.const_mul ?_ _
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_
    exact pow_ne_zero 2 (by linarith [h1m s hs])
  exact ⟨hr, hT_pos, hTd, ha, ha'⟩

/-- Integrability of `(v 0)^p * (v 1)^q * shearF0 μ₀ z` whenever `0 < shearContT μ₀ z`. -/
theorem integrable_shearF0 (μ₀ : ℝ) {z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < shearContT μ₀ z) (p q : ℕ) :
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) := by
  have heq : (fun v ↦ (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) =
      gaussTerm (fun _ ↦ shearContRho z / (2 * Real.pi * shearContT μ₀ z))
        (fun _ ↦ z.2.2 1) (fun _ ↦ shearContT μ₀ z) p q 0 := by
    ext v
    rw [shearF0_apply, shearContU_apply]
    exact fEq_eq_gaussTerm p q (fun _ ↦ shearContRho z) (fun _ ↦ z.2.2 1)
      (fun _ ↦ shearContT μ₀ z) 0 v
  rw [heq]; exact integrable_gaussTerm p q hT

/-- Algebraic decomposition of the `energyIntegrand` moment on the shear-flow profile. -/
theorem integral_energyIntegrand_shearCont (split : EnergySplit) (μ₀ : ℝ)
    {z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)} (hT : 0 < shearContT μ₀ z) (p q : ℕ) :
    ∫ v, (v 0) ^ p * (v 1) ^ q * energyIntegrand split (shearF0 μ₀ z) (shearG0 split μ₀ z) v =
      shearContT μ₀ z * (∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ (p + 2) * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ p * (v 1) ^ (q + 2) * shearF0 μ₀ z v) := by
  have i0 := (integrable_shearF0 μ₀ hT p q).const_mul (shearContT μ₀ z)
  have i2 := (integrable_shearF0 μ₀ hT (p + 2) q).const_mul (1 / 2 : ℝ)
  have i3 := (integrable_shearF0 μ₀ hT p (q + 2)).const_mul (1 / 2 : ℝ)
  rw [show (fun v ↦ (v 0) ^ p * (v 1) ^ q *
        energyIntegrand split (shearF0 μ₀ z) (shearG0 split μ₀ z) v) = fun v ↦
      shearContT μ₀ z * ((v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * ((v 0) ^ (p + 2) * (v 1) ^ q * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * ((v 0) ^ p * (v 1) ^ (q + 2) * shearF0 μ₀ z v) from
    funext fun v ↦ by rw [energyIntegrand_shearCont_eq, pow_add, pow_add]; ring]
  rw [integral_add3 i0 i2 i3, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma dt2_mul_fEq_shearCont_aux (μ₀ : ℝ) (p q : ℕ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀) ∧
    (∫ v, (v 0) ^ p * (v 1) ^ q * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀ =
      dt2 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ z v) 0 0 x₀) ∧
    DifferentiableAt ℝ (fun s ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, s, x₀) v) 0 := by
  intro x₀
  rcases shearCont_t2_gauss_setup μ₀ with ⟨hr, hT_pos, hTd, ha, ha'⟩
  set T₂ : ℝ → ℝ := fun s ↦ (5 / 2 : ℝ) * (1 + (μ₀ / 2) * s)
  set T₂' : ℝ → ℝ := fun _ ↦ (5 / 4 : ℝ) * μ₀
  set a₂ : ℝ → ℝ := fun s ↦ (2 / 5 : ℝ) / (2 * Real.pi * T₂ s)
  set a₂' : ℝ → ℝ := fun s ↦ -((Real.pi)⁻¹ * μ₀ / 25) * ((1 + (μ₀ / 2) * s) ^ 2)⁻¹
  have hd_int := hasDerivAt_integral_gaussTerm_on_ball p q hr hT_pos ha
    (fun s _ ↦ hasDerivAt_const s (1 / 2 : ℝ)) hTd ha' continuousOn_const continuousOn_const
  have hslice : ∀ s v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, s, x₀) v =
      gaussTerm a₂ (fun _ ↦ 1 / 2) T₂ p q s v := fun s v ↦ by
    rcases shearCont_t2_slice μ₀ s with ⟨hρ, hu, hT⟩
    rw [shearF0_apply, hρ, hu, hT]
    exact fEq_eq_gaussTerm p q (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 2) T₂ s v
  have hpt : ∀ v, (v 0) ^ p * (v 1) ^ q * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀ =
      gaussTermDeriv a₂ (fun _ ↦ 1 / 2) T₂ a₂' (fun _ ↦ 0) T₂' p q 0 v := fun v ↦ by
    have heq0 : (fun s ↦ shearF0 μ₀ (0, s, x₀) v) =
        fun s ↦ gaussTerm a₂ (fun _ ↦ 1 / 2) T₂ 0 0 s v := funext fun s ↦ by
      rcases shearCont_t2_slice μ₀ s with ⟨hρ, hu, hT⟩
      rw [shearF0_apply, hρ, hu, hT]
      simpa only [pow_zero, one_mul] using
        fEq_eq_gaussTerm 0 0 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 2) T₂ s v
    have hderiv0 := hasDerivAt_gaussTerm (b := fun _ ↦ (1 / 2 : ℝ)) (b' := fun _ ↦ (0 : ℝ))
      (T' := T₂') 0 0 (hT_pos 0 (mem_ball_self hr)).ne' (ha 0 (mem_ball_self hr))
      (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)) (hTd 0 (mem_ball_self hr)) v
    rw [dt2_apply, heq0, hderiv0.deriv, mul_gaussTermDeriv, zero_add, zero_add]
  have hint_eq : (fun s ↦ ∫ v, (v 0) ^ p * (v 1) ^ q * shearF0 μ₀ (0, s, x₀) v) =
      fun s ↦ ∫ v, gaussTerm a₂ (fun _ ↦ 1 / 2) T₂ p q s v :=
    funext fun s ↦ integral_congr_ae (Eventually.of_forall fun v ↦ hslice s v)
  refine ⟨hd_int.1.congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_, ?_⟩
  · simp_rw [hpt]; rw [dt2_apply, hint_eq, hd_int.2.deriv]
  · rw [hint_eq]; exact hd_int.2.differentiableAt

/-- `dt2` integrability and commutation for `(v 0)^p * (v 1)^q * fEq` on the shear-flow profile
at `(0, 0, ![0, 1/2])`. -/
theorem dt2_mul_fEq_shearCont (μ₀ : ℝ) (p q : ℕ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    Integrable (fun v ↦ (v 0) ^ p * (v 1) ^ q *
      dt2 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀) ∧
    ∫ v, (v 0) ^ p * (v 1) ^ q *
      dt2 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ =
      dt2 (fun z ↦ ∫ v, (v 0) ^ p * (v 1) ^ q *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ :=
  ⟨(dt2_mul_fEq_shearCont_aux μ₀ p q).1, (dt2_mul_fEq_shearCont_aux μ₀ p q).2.1⟩

/-- `dt2` integrability and commutation for `fEq` on the shear-flow profile at
`(0, 0, ![0, 1/2])`. -/
theorem dt2_fEq_shearCont (μ₀ : ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    Integrable (fun v ↦ dt2 (fun z ↦
      fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀) ∧
    ∫ v, dt2 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ =
      dt2 (fun z ↦ ∫ v,
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ := by
  simpa only [pow_zero, one_mul] using dt2_mul_fEq_shearCont μ₀ 0 0

/-- `dt2` integrability and commutation for `v β * fEq` on the shear-flow profile
at `(0, 0, ![0, 1/2])`. -/
theorem dt2_coord_mul_fEq_shearCont (μ₀ : ℝ) (β : Fin 2) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    Integrable (fun v ↦ v β * dt2 (fun z ↦
      fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀) ∧
    ∫ v, v β * dt2 (fun z ↦
      fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ =
      dt2 (fun z ↦ ∫ v, v β *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v) 0 0 x₀ := by
  rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl
  · simpa only [pow_zero, pow_one, one_mul, mul_one] using dt2_mul_fEq_shearCont μ₀ 1 0
  · simpa only [pow_zero, pow_one, one_mul] using dt2_mul_fEq_shearCont μ₀ 0 1

/-- `dt2` integrability and commutation for `energyIntegrand` on the shear-flow profile
at `(0, 0, ![0, 1/2])`. -/
theorem dt2_energyIntegrand_shearCont (split : EnergySplit) (μ₀ : ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt2 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) w) 0 0 x₀)
      (fun w ↦ dt2 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 x₀) v) ∧
    ∫ v, energyIntegrand split
      (fun w ↦ dt2 (fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) w) 0 0 x₀)
      (fun w ↦ dt2 (fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2
        (shearContT μ₀ z) w) 0 0 x₀) v =
      dt2 (fun z ↦ ∫ v, energyIntegrand split
        (fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z))
        (gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z)) v) 0 0 x₀ := by
  intro x₀
  rcases shearCont_t2_gauss_setup μ₀ with ⟨hr, hT_pos, hTd, ha, _⟩
  set r : ℝ := 1 / (|μ₀| + 1)
  set T₂ : ℝ → ℝ := fun s ↦ (5 / 2 : ℝ) * (1 + (μ₀ / 2) * s)
  set T₂' : ℝ → ℝ := fun _ ↦ (5 / 4 : ℝ) * μ₀
  set a₂ : ℝ → ℝ := fun s ↦ (2 / 5 : ℝ) / (2 * Real.pi * T₂ s)
  set a₂' : ℝ → ℝ := fun s ↦ -((Real.pi)⁻¹ * μ₀ / 25) * ((1 + (μ₀ / 2) * s) ^ 2)⁻¹
  have h00 := dt2_mul_fEq_shearCont_aux μ₀ 0 0
  have h20 := dt2_mul_fEq_shearCont_aux μ₀ 2 0
  have h02 := dt2_mul_fEq_shearCont_aux μ₀ 0 2
  simp only [pow_zero, one_mul, mul_one] at h00 h20 h02
  have hT_ball : ∀ s ∈ ball (0 : ℝ) r, 0 < shearContT μ₀ (0, s, x₀) := fun s hs ↦ by
    rw [(shearCont_t2_slice μ₀ s).2.2]; exact hT_pos s hs
  have hf0_int : Integrable (shearF0 μ₀ (0, 0, x₀)) := by
    simpa only [pow_zero, one_mul] using
      integrable_shearF0 μ₀ (hT_ball 0 (mem_ball_self hr)) 0 0
  have hT_slice : (fun s ↦ shearContT μ₀ (0, s, x₀)) = T₂ :=
    funext fun s ↦ (shearCont_t2_slice μ₀ s).2.2
  have hT_diff : DifferentiableAt ℝ (fun s ↦ shearContT μ₀ (0, s, x₀)) 0 := by
    rw [hT_slice]; exact (hTd 0 (mem_ball_self hr)).differentiableAt
  have hT_dt2 : dt2 (fun z ↦ shearContT μ₀ z) 0 0 x₀ = (5 / 4 : ℝ) * μ₀ := by
    rw [dt2_apply, hT_slice, (hTd 0 (mem_ball_self hr)).deriv]
  have hT0 : shearContT μ₀ (0, 0, x₀) = 5 / 2 := by rw [(shearCont_t2_slice μ₀ 0).2.2]; ring
  have hf_diff : ∀ v, DifferentiableAt ℝ (fun s ↦ shearF0 μ₀ (0, s, x₀) v) 0 := fun v ↦ by
    rw [show (fun s ↦ shearF0 μ₀ (0, s, x₀) v) = fun s ↦ gaussTerm a₂ (fun _ ↦ 1 / 2) T₂ 0 0 s v
      from funext fun s ↦ by
        rcases shearCont_t2_slice μ₀ s with ⟨hρ, hu, hT⟩; rw [shearF0_apply, hρ, hu, hT]
        simpa only [pow_zero, one_mul] using
          fEq_eq_gaussTerm 0 0 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 2) T₂ s v]
    exact (hasDerivAt_gaussTerm (a' := a₂') (b := fun _ ↦ (1 / 2 : ℝ)) (b' := fun _ ↦ (0 : ℝ))
      (T' := T₂') 0 0 (hT_pos 0 (mem_ball_self hr)).ne' (ha 0 (mem_ball_self hr))
      (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)) (hTd 0 (mem_ball_self hr)) v).differentiableAt
  have hpt : ∀ v, energyIntegrand split (fun w ↦ dt2 (fun z ↦ shearF0 μ₀ z w) 0 0 x₀)
      (fun w ↦ dt2 (fun z ↦ shearG0 split μ₀ z w) 0 0 x₀) v =
      ((5 / 4 : ℝ) * μ₀) * shearF0 μ₀ (0, 0, x₀) v +
      (5 / 2 : ℝ) * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀ +
      (1 / 2 : ℝ) * ((v 0) ^ 2 * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀) +
      (1 / 2 : ℝ) * ((v 1) ^ 2 * dt2 (fun z ↦ shearF0 μ₀ z v) 0 0 x₀) := fun v ↦ by
    have d0 := (hT_diff.add (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2))).add
      (differentiableAt_const ((1 / 2 : ℝ) * (v 1) ^ 2))
    have hEd : DifferentiableAt ℝ (fun s ↦ energyIntegrand split (shearF0 μ₀ (0, s, x₀))
        (shearG0 split μ₀ (0, s, x₀)) v) 0 := by
      simp_rw [energyIntegrand_shearCont_eq]; exact d0.mul (hf_diff v)
    have hGd : DifferentiableAt ℝ (fun s ↦ shearG0 split μ₀ (0, s, x₀) v) 0 := by
      cases split
      · simpa only [energyIntegrand_totalEnergy] using hEd
      · rw [show (fun s ↦ shearG0 .internalNonTranslational μ₀ (0, s, x₀) v) = fun s ↦
            energyIntegrand .internalNonTranslational (shearF0 μ₀ (0, s, x₀))
              (shearG0 .internalNonTranslational μ₀ (0, s, x₀)) v -
              ((1 / 2 : ℝ) * ‖v‖ ^ 2) * shearF0 μ₀ (0, s, x₀) v from
          funext fun s ↦ by rw [energyIntegrand_internalNonTranslational]; ring]
        exact hEd.sub ((hf_diff v).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2))
    have he_dt2 : energyIntegrand split (fun w ↦ dt2 (fun z ↦ shearF0 μ₀ z w) 0 0 x₀)
        (fun w ↦ dt2 (fun z ↦ shearG0 split μ₀ z w) 0 0 x₀) v =
        dt2 (fun z ↦ energyIntegrand split (shearF0 μ₀ z) (shearG0 split μ₀ z) v) 0 0 x₀ := by
      cases split
      · simp only [energyIntegrand_totalEnergy]
      · simp only [energyIntegrand_internalNonTranslational]
        rw [dt2_add hGd ((hf_diff v).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2)),
          dt2_const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2) (hf_diff v)]
    rw [he_dt2, dt2_congr (G := fun z ↦ (shearContT μ₀ z + (1 / 2 : ℝ) * (v 0) ^ 2 +
        (1 / 2 : ℝ) * (v 1) ^ 2) * shearF0 μ₀ z v)
        (fun s ↦ energyIntegrand_shearCont_eq split μ₀ (0, s, x₀) v),
      dt2_mul d0 (hf_diff v),
      dt2_add (hT_diff.add (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2)))
        (differentiableAt_const ((1 / 2 : ℝ) * (v 1) ^ 2)),
      dt2_add hT_diff (differentiableAt_const ((1 / 2 : ℝ) * (v 0) ^ 2)),
      dt2_const, dt2_const, add_zero, add_zero, hT_dt2, hT0]
    ring
  have i0 := hf0_int.const_mul ((5 / 4 : ℝ) * μ₀); have i1 := h00.1.const_mul (5 / 2 : ℝ)
  have i2 := h20.1.const_mul (1 / 2 : ℝ); have i3 := h02.1.const_mul (1 / 2 : ℝ)
  refine ⟨(((i0.add i1).add i2).add i3).congr (Eventually.of_forall fun v ↦ (hpt v).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_add4 i0 i1 i2 i3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, h00.2.1, h20.2.1, h02.2.1]
  have hrhs := dt2_congr_nhds (t₁ := 0) (t₂ := 0) (x := x₀)
    (F := fun z ↦ ∫ v, energyIntegrand split (shearF0 μ₀ z) (shearG0 split μ₀ z) v)
    (G := fun z ↦ shearContT μ₀ z * (∫ v, shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 0) ^ 2 * shearF0 μ₀ z v) +
      (1 / 2 : ℝ) * (∫ v, (v 1) ^ 2 * shearF0 μ₀ z v))
    (eventually_of_mem (ball_mem_nhds (0 : ℝ) hr) fun s hs ↦ by
      simpa only [pow_zero, one_mul, mul_one, Nat.zero_add] using
        integral_energyIntegrand_shearCont split μ₀ (hT_ball s hs) 0 0)
  rw [hrhs, dt2_add ((hT_diff.mul h00.2.2).add (h20.2.2.const_mul (1 / 2 : ℝ)))
      (h02.2.2.const_mul (1 / 2 : ℝ)),
    dt2_add (hT_diff.mul h00.2.2) (h20.2.2.const_mul (1 / 2 : ℝ)), dt2_mul hT_diff h00.2.2,
    dt2_const_mul (1 / 2 : ℝ) h20.2.2, dt2_const_mul (1 / 2 : ℝ) h02.2.2, hT_dt2, hT0]

end Papers.arxiv_2510_04197
