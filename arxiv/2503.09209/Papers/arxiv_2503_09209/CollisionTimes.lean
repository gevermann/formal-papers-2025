module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.LoopBlowUp

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.AddCircle

/-!
# Collision Times, Linear Homogeneous ODE, and Extended Blow-Up

This module formalizes the first part of Section 6 of Urs Frauenfelder, *Periodic orbits in
time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

It defines the untwisted and twisted collision time sets $\mathfrak{C}_z$, rewrites the regularized
second-order delay equation as a second-order linear homogeneous ODE, proves second-order linear ODE
uniqueness via Gronwall energy estimates, establishes nonvanishing of $z'(\tau_0)$ at collisions
(assuming only continuity of $B$) and finiteness of collision times, proves the critical-point and
inflection-point properties of $t_z$, and extends the loop blow-up map $\Sigma$ across collisions
on $\mathfrak{L^*Z}_0$ and $\mathfrak{L^*_-Z}_0$.

## Main declarations

* `Papers.arxiv_2503_09209.collisionTimeSet`,
  `Papers.arxiv_2503_09209.twistedCollisionTimeSet`: sets of collision times $\mathfrak{C}_z$.
* `Papers.arxiv_2503_09209.linearCoeffA`, `Papers.arxiv_2503_09209.linearCoeffB`,
  `Papers.arxiv_2503_09209.linearCoeffC`,
  `Papers.arxiv_2503_09209.satisfiesLinearHomogeneousODE_of_satisfiesDelayEq`: linear homogeneous
  ODE representation of the delay equation.
* `Papers.arxiv_2503_09209.eq_zero_of_norm_deriv_deriv_le`,
  `Papers.arxiv_2503_09209.deriv_ne_zero_of_delayEq_of_eq_zero`,
  `Papers.arxiv_2503_09209.finite_zeros_Icc_of_satisfiesDelayEq`,
  `Papers.arxiv_2503_09209.finite_collisionTimeSet`,
  `Papers.arxiv_2503_09209.finite_twistedCollisionTimeSet`: nonvanishing collision velocity and
  finiteness of collision times.
* `Papers.arxiv_2503_09209.collisionTimeSet_eq_crit_circleReparam`,
  `Papers.arxiv_2503_09209.inflection_reparamLift_of_mem_collisionTimeSet`,
  `Papers.arxiv_2503_09209.collisionalBlowUp`,
  `Papers.arxiv_2503_09209.twistedCollisionalBlowUp`: critical-point / inflection properties of
  $t_z$ and extended blow-up maps across collisions.

## Source correspondence

* Section 6 (`\label{coll}`, eqs. `\label{finite}`):
  `collisionTimeSet`, `twistedCollisionTimeSet`, `linearCoeffA`, `linearCoeffB`, `linearCoeffC`,
  `satisfiesLinearHomogeneousODE_of_satisfiesDelayEq`,
  `deriv_ne_zero_of_delayEq_of_eq_zero`, and `finite_collisionTimeSet`.
* Section 6 (`\label{coll}`, eq. `\label{inflection}`):
  `collisionTimeSet_eq_crit_circleReparam`, `inflection_reparamLift_of_mem_collisionTimeSet`,
  `collisionalBlowUp`, and `twistedCollisionalBlowUp`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

local instance instFactZeroLtOneCollisionTimes : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Collision Time Sets and Linear Homogeneous ODE Representation -/

/-- The set of collision times $\mathfrak{C}_z = \{\tau \in S^1 : z(\tau) = 0\}$ of an untwisted
blown-up loop $z \in \mathfrak{L^*Z}_0$. -/
def collisionTimeSet {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : Set UnitAddCircle :=
  {τ : UnitAddCircle | z τ = 0}

/-- Defining formula for `collisionTimeSet`. -/
theorem collisionTimeSet_def {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    collisionTimeSet z = {τ : UnitAddCircle | z τ = 0} := rfl

@[simp, grind =]
theorem mem_collisionTimeSet_iff {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (τ : UnitAddCircle) :
    τ ∈ collisionTimeSet z ↔ z τ = 0 := Iff.rfl

@[simp]
theorem collisionTimeSet_neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    collisionTimeSet (-z) = collisionTimeSet z := by
  ext τ
  simp [mem_collisionTimeSet_iff]

/-- The set of collision times $\mathfrak{C}_z = \{[\tau] \in S^1 : z(\tau) = 0\}$ of a twisted
blown-up loop $z \in \mathfrak{L^*_-Z}_0$. -/
def twistedCollisionTimeSet {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : Set UnitAddCircle :=
  {x : UnitAddCircle | ∃ τ : ℝ, (τ : UnitAddCircle) = x ∧ z τ = 0}

/-- Defining formula for `twistedCollisionTimeSet`. -/
theorem twistedCollisionTimeSet_def {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    twistedCollisionTimeSet z =
      {x : UnitAddCircle | ∃ τ : ℝ, (τ : UnitAddCircle) = x ∧ z τ = 0} := rfl

private lemma norm_add_int_blownUpTwisted {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀)
    (τ : ℝ) (k : ℤ) : ‖z (τ + k)‖ = ‖z τ‖ := by
  simpa using (Periodic.int_mul (f := fun s ↦ ‖z s‖) (c := 1) z.norm_add_one k) τ

@[simp, grind =]
theorem coe_mem_twistedCollisionTimeSet_iff {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀)
    (τ : ℝ) : (τ : UnitAddCircle) ∈ twistedCollisionTimeSet z ↔ z τ = 0 := by
  rw [twistedCollisionTimeSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, hzσ⟩
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hσ)
    have hσ_eq : σ = τ - m := by
      simp only [zsmul_eq_mul, mul_one] at hm
      linarith
    rw [hσ_eq] at hzσ
    have hshift := norm_add_int_blownUpTwisted z τ (-m)
    rw [Int.cast_neg, ← sub_eq_add_neg] at hshift
    rw [← norm_eq_zero, ← hshift, norm_eq_zero]
    exact hzσ
  · intro hz
    exact ⟨τ, rfl, hz⟩

@[simp]
theorem twistedCollisionTimeSet_neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    twistedCollisionTimeSet (-z) = twistedCollisionTimeSet z := by
  ext x
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp [coe_mem_twistedCollisionTimeSet_iff]

/-- Linear-ODE coefficient $a_z(\tau)$ multiplying $z(\tau)$ in the homogeneous linear equation
for a solution $z$ of the delay equation. -/
noncomputable def linearCoeffA (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℝ :=
  (1 / (2 * normSqIntegral z ^ 2)) *
      (2 * normSqIntegral z * normSqIntegral (deriv z) + electricPart E z +
        electricAuxPart E z - E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) -
    (1 / (2 * normSqIntegral z ^ 3)) *
      ((∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) + 1)

/-- Defining formula for `linearCoeffA`. -/
theorem linearCoeffA_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffA E z τ =
      (1 / (2 * normSqIntegral z ^ 2)) *
          (2 * normSqIntegral z * normSqIntegral (deriv z) + electricPart E z +
            electricAuxPart E z - E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) -
        (1 / (2 * normSqIntegral z ^ 3)) *
          ((∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) + 1) :=
  rfl

@[simp, grind =]
theorem linearCoeffA_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffA E z τ =
      (1 / (2 * normSqIntegral z ^ 2)) *
          (2 * normSqIntegral z * normSqIntegral (deriv z) + electricPart E z +
            electricAuxPart E z - E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) -
        (1 / (2 * normSqIntegral z ^ 3)) *
          ((∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) + 1) :=
  rfl

/-- Linear-ODE coefficient $b_z(\tau) = -\frac{|z(\tau)|^2}{2\|z\|^4}
\nabla E_{t_z(\tau)}(z(\tau)^2)$ multiplying $\overline{z(\tau)}$ in the homogeneous linear
equation. -/
noncomputable def linearCoeffB (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -((‖z τ‖ ^ 2 / (2 * normSqIntegral z ^ 2) : ℝ) : ℂ) *
    complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2)

/-- Defining formula for `linearCoeffB`. -/
theorem linearCoeffB_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffB E z τ =
      -((‖z τ‖ ^ 2 / (2 * normSqIntegral z ^ 2) : ℝ) : ℂ) *
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) := rfl

@[simp, grind =]
theorem linearCoeffB_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffB E z τ =
      -((‖z τ‖ ^ 2 / (2 * normSqIntegral z ^ 2) : ℝ) : ℂ) *
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) := rfl

/-- Linear-ODE coefficient $c_z(\tau) = -\frac{i|z(\tau)|^2 B(z(\tau)^2)}{\|z\|^2}$ multiplying
$z'(\tau)$ in the homogeneous linear equation. -/
noncomputable def linearCoeffC (B : ℂ → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I

/-- Defining formula for `linearCoeffC`. -/
theorem linearCoeffC_def (B : ℂ → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffC B z τ = -((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp, grind =]
theorem linearCoeffC_apply (B : ℂ → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    linearCoeffC B z τ = -((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I :=
  rfl

/-- Any curve $z$ with $\|z\|_{L^2}^2 > 0$ solving `SatisfiesDelayEq B E z` solves the
second-order linear homogeneous ODE
$z''(\tau) = a_z(\tau)\,z(\tau) + b_z(\tau)\,\overline{z(\tau)} + c_z(\tau)\,z'(\tau)$. -/
theorem satisfiesLinearHomogeneousODE_of_satisfiesDelayEq {B : ℂ → ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {z : ℝ → ℂ} (hpos : 0 < normSqIntegral z)
    (hdel : SatisfiesDelayEq B E z) :
    ∀ τ : ℝ,
      deriv (deriv z) τ =
        (linearCoeffA E z τ : ℂ) * z τ +
          linearCoeffB E z τ * starRingEnd ℂ (z τ) +
          linearCoeffC B z τ * deriv z τ := by
  intro τ
  rw [satisfiesDelayEq_def] at hdel
  have hτ := hdel τ
  rw [delayEqRHS_def, epsilonField_def, epsilonField1_def, epsilonField2_def, epsilonField3_def,
    electricPart_def, electricAuxPart_def] at hτ
  rw [hτ, linearCoeffA_apply, linearCoeffB_apply, linearCoeffC_apply, electricPart_def,
    electricAuxPart_def]
  have hn : (normSqIntegral z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast
  field_simp [hn]
  ring

/-! ### 2. Linear Second-Order ODE Uniqueness, Nonvanishing Derivative, and Finiteness -/

private lemma hasDerivAt_norm_sq_complex_curve {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ}
    (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f τ * conj f').re) τ := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hf
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]
  ring

private lemma hasDerivAt_norm_sq_add_deriv_norm_sq {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (τ : ℝ) :
    HasDerivAt (fun s ↦ ‖w s‖ ^ 2 + ‖deriv w s‖ ^ 2)
      (2 * (w τ * conj (deriv w τ)).re + 2 * (deriv w τ * conj (deriv (deriv w) τ)).re) τ := by
  have hw1 : HasDerivAt w (deriv w τ) τ :=
    (hw.differentiable (by simp) τ).hasDerivAt
  have hd_cd : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw).2.2
  have hw2 : HasDerivAt (deriv w) (deriv (deriv w) τ) τ :=
    (hd_cd.differentiable one_ne_zero τ).hasDerivAt
  exact (hasDerivAt_norm_sq_complex_curve hw1).add (hasDerivAt_norm_sq_complex_curve hw2)

/-- **Gronwall uniqueness for second-order linear homogeneous ODEs**: if `w : ℝ → ℂ` is $C^2$,
$\|w''(\tau)\| \le M(\|w(\tau)\| + \|w'(\tau)\|)$ on `[a, b]`, and `w τ₀ = 0`, `deriv w τ₀ = 0` at
some `τ₀ ∈ [a, b]`, then `w = 0` on `[a, b]`. -/
theorem eq_zero_of_norm_deriv_deriv_le {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) {a b τ₀ M : ℝ}
    (ha : a ≤ τ₀) (hb : τ₀ ≤ b) (hM : 0 ≤ M)
    (hbound : ∀ τ ∈ Icc a b, ‖deriv (deriv w) τ‖ ≤ M * (‖w τ‖ + ‖deriv w τ‖))
    (hw0 : w τ₀ = 0) (hdw0 : deriv w τ₀ = 0) :
    ∀ τ ∈ Icc a b, w τ = 0 := by
  let K : ℝ := 1 + 3 * M
  have hK_pos : 0 < K := by positivity
  let E : ℝ → ℝ := fun τ ↦ ‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2
  have hE0 : E τ₀ = 0 := by simp [E, hw0, hdw0]
  have hE_nonneg : ∀ τ, 0 ≤ E τ := fun τ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_deriv : ∀ τ, HasDerivAt E
      (2 * (w τ * conj (deriv w τ)).re + 2 * (deriv w τ * conj (deriv (deriv w) τ)).re) τ :=
    hasDerivAt_norm_sq_add_deriv_norm_sq hw
  have hE_bound : ∀ τ ∈ Icc a b,
      2 * (w τ * conj (deriv w τ)).re + 2 * (deriv w τ * conj (deriv (deriv w) τ)).re ≤
        K * E τ := by
    intro τ hτ
    have h1 : (w τ * conj (deriv w τ)).re ≤ ‖w τ‖ * ‖deriv w τ‖ := by
      simpa [norm_mul, Complex.norm_conj] using Complex.re_le_norm (w τ * conj (deriv w τ))
    have h2 : (deriv w τ * conj (deriv (deriv w) τ)).re ≤
        ‖deriv w τ‖ * ‖deriv (deriv w) τ‖ := by
      simpa [norm_mul, Complex.norm_conj] using
        Complex.re_le_norm (deriv w τ * conj (deriv (deriv w) τ))
    have hbd := hbound τ hτ
    have h3 : ‖deriv w τ‖ * ‖deriv (deriv w) τ‖ ≤ ‖deriv w τ‖ * (M * (‖w τ‖ + ‖deriv w τ‖)) :=
      mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hsq1 : 2 * (‖w τ‖ * ‖deriv w τ‖) ≤ ‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w τ‖ - ‖deriv w τ‖)]
    have hsq2 : 2 * M * (‖deriv w τ‖ * ‖w τ‖) ≤ M * (‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w τ‖ - ‖deriv w τ‖), hM]
    have hsq3 : 2 * M * ‖deriv w τ‖ ^ 2 ≤ 2 * M * (‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    dsimp [K, E]
    nlinarith
  have hE_bound_low : ∀ τ ∈ Icc a b,
      -(K * E τ) ≤
        2 * (w τ * conj (deriv w τ)).re + 2 * (deriv w τ * conj (deriv (deriv w) τ)).re := by
    intro τ hτ
    have h1 : -(‖w τ‖ * ‖deriv w τ‖) ≤ (w τ * conj (deriv w τ)).re := by
      have h := Complex.re_le_norm (-(w τ * conj (deriv w τ)))
      rw [neg_re, norm_neg, norm_mul, Complex.norm_conj] at h
      linarith
    have h2 : -(‖deriv w τ‖ * ‖deriv (deriv w) τ‖) ≤
        (deriv w τ * conj (deriv (deriv w) τ)).re := by
      have h := Complex.re_le_norm (-(deriv w τ * conj (deriv (deriv w) τ)))
      rw [neg_re, norm_neg, norm_mul, Complex.norm_conj] at h
      linarith
    have hbd := hbound τ hτ
    have h3 : ‖deriv w τ‖ * ‖deriv (deriv w) τ‖ ≤ ‖deriv w τ‖ * (M * (‖w τ‖ + ‖deriv w τ‖)) :=
      mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hsq1 : 2 * (‖w τ‖ * ‖deriv w τ‖) ≤ ‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w τ‖ - ‖deriv w τ‖)]
    have hsq2 : 2 * M * (‖deriv w τ‖ * ‖w τ‖) ≤ M * (‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w τ‖ - ‖deriv w τ‖), hM]
    have hsq3 : 2 * M * ‖deriv w τ‖ ^ 2 ≤ 2 * M * (‖w τ‖ ^ 2 + ‖deriv w τ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    dsimp [K, E]
    nlinarith
  let Fpos : ℝ → ℝ := fun τ ↦ E τ * Real.exp (-K * (τ - τ₀))
  have hFpos_anti : AntitoneOn Fpos (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun τ _ ↦ ((hE_deriv τ).continuousAt.mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousAt)).continuousWithinAt)
      (f' := fun τ ↦ (2 * (w τ * conj (deriv w τ)).re +
          2 * (deriv w τ * conj (deriv (deriv w) τ)).re) * Real.exp (-K * (τ - τ₀)) +
        E τ * (-K * Real.exp (-K * (τ - τ₀))))
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · have hexp : HasDerivAt (fun s ↦ Real.exp (-K * (s - τ₀)))
          ((-K) * Real.exp (-K * (τ - τ₀))) τ := by
        have hlin : HasDerivAt (fun s ↦ -K * (s - τ₀)) (-K) τ := by
          simpa using ((hasDerivAt_id τ).sub_const τ₀).const_mul (-K)
        simpa [mul_comm] using hlin.exp
      exact ((hE_deriv τ).mul hexp).hasDerivWithinAt
    · have hτ' : τ ∈ Icc a b := interior_subset hτ
      have hexp_pos : 0 < Real.exp (-K * (τ - τ₀)) := Real.exp_pos _
      have hle := hE_bound τ hτ'
      have hfac : (2 * (w τ * conj (deriv w τ)).re +
          2 * (deriv w τ * conj (deriv (deriv w) τ)).re) * Real.exp (-K * (τ - τ₀)) +
          E τ * (-K * Real.exp (-K * (τ - τ₀))) =
          (2 * (w τ * conj (deriv w τ)).re +
            2 * (deriv w τ * conj (deriv (deriv w) τ)).re - K * E τ) *
            Real.exp (-K * (τ - τ₀)) := by
        ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp_pos.le
  let Fneg : ℝ → ℝ := fun τ ↦ E τ * Real.exp (K * (τ - τ₀))
  have hFneg_mono : MonotoneOn Fneg (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun τ _ ↦ ((hE_deriv τ).continuousAt.mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousAt)).continuousWithinAt)
      (f' := fun τ ↦ (2 * (w τ * conj (deriv w τ)).re +
          2 * (deriv w τ * conj (deriv (deriv w) τ)).re) * Real.exp (K * (τ - τ₀)) +
        E τ * (K * Real.exp (K * (τ - τ₀))))
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · have hexp : HasDerivAt (fun s ↦ Real.exp (K * (s - τ₀)))
          (K * Real.exp (K * (τ - τ₀))) τ := by
        have hlin : HasDerivAt (fun s ↦ K * (s - τ₀)) K τ := by
          simpa using ((hasDerivAt_id τ).sub_const τ₀).const_mul K
        simpa [mul_comm] using hlin.exp
      exact ((hE_deriv τ).mul hexp).hasDerivWithinAt
    · have hτ' : τ ∈ Icc a b := interior_subset hτ
      have hexp_pos : 0 < Real.exp (K * (τ - τ₀)) := Real.exp_pos _
      have hle := hE_bound_low τ hτ'
      have hfac : (2 * (w τ * conj (deriv w τ)).re +
          2 * (deriv w τ * conj (deriv (deriv w) τ)).re) * Real.exp (K * (τ - τ₀)) +
          E τ * (K * Real.exp (K * (τ - τ₀))) =
          (2 * (w τ * conj (deriv w τ)).re +
            2 * (deriv w τ * conj (deriv (deriv w) τ)).re + K * E τ) *
            Real.exp (K * (τ - τ₀)) := by
        ring
      rw [hfac]
      exact mul_nonneg (by linarith) hexp_pos.le
  intro τ hτ
  have hτ₀_mem : τ₀ ∈ Icc a b := ⟨ha, hb⟩
  have hE_zero : E τ = 0 := by
    rcases le_total τ₀ τ with hle | hge
    · have hle1 : Fpos τ ≤ Fpos τ₀ := hFpos_anti hτ₀_mem hτ hle
      have hF0 : Fpos τ₀ = 0 := by simp [Fpos, hE0]
      rw [hF0] at hle1
      have hexp_pos : 0 < Real.exp (-K * (τ - τ₀)) := Real.exp_pos _
      have hnonneg : 0 ≤ Fpos τ := mul_nonneg (hE_nonneg τ) hexp_pos.le
      have hF_zero : Fpos τ = 0 := le_antisymm hle1 hnonneg
      exact (mul_eq_zero.mp hF_zero).resolve_right hexp_pos.ne'
    · have hle1 : Fneg τ ≤ Fneg τ₀ := hFneg_mono hτ hτ₀_mem hge
      have hF0 : Fneg τ₀ = 0 := by simp [Fneg, hE0]
      rw [hF0] at hle1
      have hexp_pos : 0 < Real.exp (K * (τ - τ₀)) := Real.exp_pos _
      have hnonneg : 0 ≤ Fneg τ := mul_nonneg (hE_nonneg τ) hexp_pos.le
      have hF_zero : Fneg τ = 0 := le_antisymm hle1 hnonneg
      exact (mul_eq_zero.mp hF_zero).resolve_right hexp_pos.ne'
  have hsq_zero : ‖w τ‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ‖w τ‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖deriv w τ‖ ^ 2 := sq_nonneg _
    dsimp [E] at hE_zero
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

private lemma continuous_timeDerivElectric_along_curve {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    Continuous (fun σ : ℝ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2)) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have htd_eq : ∀ s : ℝ, ∀ q ∈ Q₀,
      timeDerivElectric E s q = fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) (0, 1) := by
    intro s q hq
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt
        (by simp)
    have hinj : HasDerivAt (fun u : ℝ ↦ (q, u)) (0, 1) s :=
      (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    rw [timeDerivElectric_def]
    exact (hd_pair.hasFDerivAt.comp_hasDerivAt s hinj).deriv
  have heq : (fun σ : ℝ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2)) =
      fun σ : ℝ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z σ) ^ 2, reparamLift z σ) (0, 1) :=
    funext fun σ ↦ htd_eq _ _ (hm σ)
  rw [heq]
  exact (hfd_cd.continuousOn.comp_continuous
    ((hz.continuous.pow 2).prodMk (contDiff_reparamLift hz).continuous)
    fun σ ↦ ⟨hm σ, trivial⟩).clm_apply continuous_const

private lemma continuous_linearCoeffA {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    Continuous (linearCoeffA E z) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hE_cont : Continuous (fun τ : ℝ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) :=
    hElift.continuousOn.comp_continuous
      ((hz.continuous.pow 2).prodMk (contDiff_reparamLift hz).continuous)
      fun τ ↦ ⟨hm τ, trivial⟩
  have htd_cont : Continuous (fun σ : ℝ ↦
      timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) :=
    (continuous_timeDerivElectric_along_curve hQ₀ hE hz hm).mul (hz.continuous.norm.pow 2)
  have hint_cont : Continuous (fun τ : ℝ ↦
      ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) := by
    have heq : (fun τ : ℝ ↦
        ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) =
        fun τ : ℝ ↦
          (∫ σ in (0 : ℝ)..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) -
            ∫ σ in (0 : ℝ)..τ, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 := by
      ext τ
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (htd_cont.intervalIntegrable (μ := volume) 0 τ)
        (htd_cont.intervalIntegrable (μ := volume) τ 1)
      linarith
    rw [heq]
    exact continuous_const.sub
      (intervalIntegral.differentiable_integral_of_continuous htd_cont).continuous
  have heqA : linearCoeffA E z = fun τ ↦
      (1 / (2 * normSqIntegral z ^ 2)) *
          (2 * normSqIntegral z * normSqIntegral (deriv z) + electricPart E z +
            electricAuxPart E z - E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) -
        (1 / (2 * normSqIntegral z ^ 3)) *
          ((∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) + 1) :=
    funext (linearCoeffA_def E z)
  rw [heqA]
  exact (continuous_const.mul (continuous_const.sub hE_cont)).sub
    (continuous_const.mul (hint_cont.add continuous_const))

private lemma continuous_linearCoeffB {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    Continuous (linearCoeffB E z) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have hpt_cont : Continuous fun τ : ℝ ↦
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) :=
    hfd_cd.continuousOn.comp_continuous
      ((hz.continuous.pow 2).prodMk (contDiff_reparamLift hz).continuous)
      fun τ ↦ ⟨hm τ, trivial⟩
  have hpart (v : ℂ) : (fun τ : ℝ ↦
      fderiv ℝ (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) v) =
      fun τ : ℝ ↦
        fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) (v, 0) := by
    ext τ
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)
        ((z τ) ^ 2, reparamLift z τ) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hm τ, trivial⟩)).differentiableAt
        (by simp)
    have hinj : HasFDerivAt (fun w : ℂ ↦ (w, reparamLift z τ))
        (ContinuousLinearMap.inl ℝ ℂ ℝ) ((z τ) ^ 2) :=
      (hasFDerivAt_id ((z τ) ^ 2)).prodMk (hasFDerivAt_const _ _)
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (hd_pair.hasFDerivAt.comp ((z τ) ^ 2) hinj).fderiv
  have hc1 : Continuous fun τ : ℝ ↦
      fderiv ℝ (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) 1 := by
    rw [hpart 1]; exact hpt_cont.clm_apply continuous_const
  have hcI : Continuous fun τ : ℝ ↦
      fderiv ℝ (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) I := by
    rw [hpart I]; exact hpt_cont.clm_apply continuous_const
  have hgrad_cont : Continuous (fun τ : ℝ ↦
      complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2)) := by
    simp_rw [complexGrad_def]
    exact (Complex.continuous_ofReal.comp hc1).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hcI))
  have heqB : linearCoeffB E z = fun τ ↦
      -((‖z τ‖ ^ 2 / (2 * normSqIntegral z ^ 2) : ℝ) : ℂ) *
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) :=
    funext (linearCoeffB_def E z)
  rw [heqB]
  exact (Complex.continuous_ofReal.comp ((hz.continuous.norm.pow 2).div_const _)).neg.mul hgrad_cont

private lemma continuous_linearCoeffC {Q₀ : Set ℂ} {B : ℂ → ℝ} (hB : ContinuousOn B Q₀)
    {z : ℝ → ℂ} (hz : Continuous z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    Continuous (linearCoeffC B z) := by
  have heqC : linearCoeffC B z = fun τ ↦
      -((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I :=
    funext (linearCoeffC_def B z)
  rw [heqC]
  have hBc : Continuous (fun τ ↦ B ((z τ) ^ 2)) := hB.comp_continuous (hz.pow 2) hm
  exact (Complex.continuous_ofReal.comp
    (((hz.norm.pow 2).mul hBc).div_const _)).neg.mul continuous_const

/-- **Nonvanishing collision velocity** via linear homogeneous ODE uniqueness
for any smooth solution of `SatisfiesDelayEq B E z` with `0 < normSqIntegral z` and continuous
magnetic field `B`: if `z τ₀ = 0`, then `deriv z τ₀ ≠ 0`. -/
theorem deriv_ne_zero_of_delayEq_of_eq_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hdel : SatisfiesDelayEq B E z) {τ₀ : ℝ} (hz0 : z τ₀ = 0) :
    deriv z τ₀ ≠ 0 := by
  intro hdz0
  let a := min 0 τ₀
  let b := max 1 τ₀
  have ha : a ≤ τ₀ := min_le_right _ _
  have hb : τ₀ ≤ b := le_max_right _ _
  have hA_cont := continuous_linearCoeffA hQ₀ hE hz hm
  have hB_cont := continuous_linearCoeffB hQ₀ hE hz hm
  have hC_cont := continuous_linearCoeffC hB hz.continuous hm
  obtain ⟨MA, hMA⟩ := (isCompact_Icc : IsCompact (Icc a b)).bddAbove_image hA_cont.norm.continuousOn
  obtain ⟨MB, hMB⟩ := (isCompact_Icc : IsCompact (Icc a b)).bddAbove_image hB_cont.norm.continuousOn
  obtain ⟨MC, hMC⟩ := (isCompact_Icc : IsCompact (Icc a b)).bddAbove_image hC_cont.norm.continuousOn
  let M₀ : ℝ := max (max MA MB) (max MC 0)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_of_le_right (le_max_right _ _)
  let M : ℝ := 2 * M₀
  have hM_nonneg : 0 ≤ M := by positivity
  have hode := satisfiesLinearHomogeneousODE_of_satisfiesDelayEq hpos hdel
  have hbound : ∀ τ ∈ Icc a b, ‖deriv (deriv z) τ‖ ≤ M * (‖z τ‖ + ‖deriv z τ‖) := by
    intro τ hτ
    have hA_le : ‖linearCoeffA E z τ‖ ≤ M₀ :=
      (hMA ⟨τ, hτ, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hB_le : ‖linearCoeffB E z τ‖ ≤ M₀ :=
      (hMB ⟨τ, hτ, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hC_le : ‖linearCoeffC B z τ‖ ≤ M₀ :=
      (hMC ⟨τ, hτ, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [hode τ]
    have htri : ‖(linearCoeffA E z τ : ℂ) * z τ + linearCoeffB E z τ * starRingEnd ℂ (z τ) +
        linearCoeffC B z τ * deriv z τ‖ ≤
        ‖(linearCoeffA E z τ : ℂ) * z τ‖ + ‖linearCoeffB E z τ * starRingEnd ℂ (z τ)‖ +
          ‖linearCoeffC B z τ * deriv z τ‖ :=
      le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
    rw [norm_mul, Complex.norm_real, norm_mul, Complex.norm_conj, norm_mul] at htri
    have h1 : ‖linearCoeffA E z τ‖ * ‖z τ‖ ≤ M₀ * ‖z τ‖ :=
      mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
    have h2 : ‖linearCoeffB E z τ‖ * ‖z τ‖ ≤ M₀ * ‖z τ‖ :=
      mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
    have h3 : ‖linearCoeffC B z τ‖ * ‖deriv z τ‖ ≤ M₀ * ‖deriv z τ‖ :=
      mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
    calc ‖(linearCoeffA E z τ : ℂ) * z τ + linearCoeffB E z τ * starRingEnd ℂ (z τ) +
          linearCoeffC B z τ * deriv z τ‖
        ≤ ‖(linearCoeffA E z τ)‖ * ‖z τ‖ + ‖linearCoeffB E z τ‖ * ‖z τ‖ +
          ‖linearCoeffC B z τ‖ * ‖deriv z τ‖ := by
          simpa [Real.norm_eq_abs] using htri
      _ ≤ M₀ * ‖z τ‖ + M₀ * ‖z τ‖ + M₀ * ‖deriv z τ‖ := by linarith
      _ ≤ (2 * M₀) * (‖z τ‖ + ‖deriv z τ‖) := by nlinarith [norm_nonneg (deriv z τ), hM₀_nonneg]
  have hzero := eq_zero_of_norm_deriv_deriv_le (hz.of_le (by simp)) ha hb hM_nonneg hbound hz0 hdz0
  have hIcc_zero : ∀ τ ∈ Icc (0 : ℝ) 1, z τ = 0 := fun τ hτ ↦
    hzero τ ⟨(min_le_left 0 τ₀).trans hτ.1, hτ.2.trans (le_max_left 1 τ₀)⟩
  have hnorm_zero : normSqIntegral z = 0 := by
    rw [normSqIntegral_def]
    have hcongr : ∫ s in (0 : ℝ)..1, ‖z s‖ ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      simp [hIcc_zero s hs]
    rw [hcongr]
    simp
  exact hpos.ne' hnorm_zero

/-- **Nonvanishing collision velocity on `BlownUpFreeLoop`**: at every collision time
`τ₀ ∈ collisionTimeSet z` of an untwisted solution of `SatisfiesDelayEq`, the lifted derivative
`deriv z.periodicLift t₀` is nonzero for any lift `t₀` of `τ₀`. -/
theorem deriv_ne_zero_of_mem_collisionTimeSet {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpFreeLoop Q₀}
    (hdel : SatisfiesDelayEq B E z.periodicLift) {t₀ : ℝ}
    (ht₀ : (t₀ : UnitAddCircle) ∈ collisionTimeSet z) :
    deriv z.periodicLift t₀ ≠ 0 := by
  rw [mem_collisionTimeSet_iff, ← BlownUpFreeLoop.periodicLift_apply] at ht₀
  exact deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE z.contDiff_periodicLift
    z.normSqIntegral_periodicLift_pos z.periodicLift_sq_mem hdel ht₀

/-- **Nonvanishing collision velocity on `BlownUpTwistedLoop`**: at every collision time
`(τ₀ : UnitAddCircle) ∈ twistedCollisionTimeSet z` of a twisted solution of `SatisfiesDelayEq`,
`deriv z τ₀ ≠ 0`. -/
theorem deriv_ne_zero_of_mem_twistedCollisionTimeSet {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpTwistedLoop Q₀}
    (hdel : SatisfiesDelayEq B E z) {τ₀ : ℝ}
    (hτ₀ : (τ₀ : UnitAddCircle) ∈ twistedCollisionTimeSet z) :
    deriv z τ₀ ≠ 0 := by
  rw [coe_mem_twistedCollisionTimeSet_iff] at hτ₀
  exact deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE z.contDiff_toFun
    z.normSqIntegral_pos z.apply_sq_mem hdel hτ₀

private lemma exists_nhds_eq_zero_singleton {z : ℝ → ℂ} {τ₀ : ℝ}
    (hz0 : z τ₀ = 0) (hdz0 : HasDerivAt z (deriv z τ₀) τ₀) (hne : deriv z τ₀ ≠ 0) :
    ∃ U ∈ 𝓝 τ₀, ∀ τ ∈ U, z τ = 0 → τ = τ₀ := by
  have htend : Tendsto (slope z τ₀) (𝓝[≠] τ₀) (𝓝 (deriv z τ₀)) := hdz0.tendsto_slope
  have hmem : {w : ℂ | w ≠ 0} ∈ 𝓝 (deriv z τ₀) := isOpen_ne.mem_nhds hne
  have hev : ∀ᶠ τ in 𝓝[≠] τ₀, slope z τ₀ τ ≠ 0 := htend hmem
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨U, hU_mem, hU⟩ := hev.exists_mem
  refine ⟨U, hU_mem, fun τ hτU hzτ ↦ ?_⟩
  by_contra hne_τ
  have hslope0 : slope z τ₀ τ = 0 := by
    rw [slope_def_module, hzτ, hz0, sub_zero, smul_zero]
  exact (hU τ hτU hne_τ) hslope0

/-- **Finiteness of collision times on `[0, 1]`**: any smooth curve `z` solving
`SatisfiesDelayEq B E z` with `0 < normSqIntegral z` and `(z τ)^2 ∈ Q₀` has finitely many zeros
in `[0, 1]`. -/
theorem finite_zeros_Icc_of_satisfiesDelayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hdel : SatisfiesDelayEq B E z) :
    (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite := by
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hz.continuous)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hS_discrete : ∀ τ ∈ S, ∃ U ∈ 𝓝 τ, U ∩ S = {τ} := by
    intro τ hτ
    have hzτ : z τ = 0 := hτ.2
    have hdz_ne := deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE hz hpos hm hdel hzτ
    have hdz_at : HasDerivAt z (deriv z τ) τ := (hz.differentiable (by simp) τ).hasDerivAt
    obtain ⟨U, hU_mem, hU⟩ := exists_nhds_eq_zero_singleton hzτ hdz_at hdz_ne
    refine ⟨U, hU_mem, Set.ext fun σ ↦ ⟨fun ⟨hσU, hσS⟩ ↦ hU σ hσU hσS.2, ?_⟩⟩
    rintro rfl
    exact ⟨mem_of_mem_nhds hU_mem, hτ⟩
  have hopen : ∀ τ ∈ S, ∃ U : Set ℝ, IsOpen U ∧ τ ∈ U ∧ U ∩ S = {τ} := by
    intro τ hτ
    obtain ⟨U, hU_mem, hU⟩ := hS_discrete τ hτ
    obtain ⟨V, hVU, hV_open, hτV⟩ := _root_.mem_nhds_iff.mp hU_mem
    refine ⟨V, hV_open, hτV, Set.Subset.antisymm (fun σ ⟨hσV, hσS⟩ ↦ hU ▸ ⟨hVU hσV, hσS⟩) ?_⟩
    rintro σ rfl
    exact ⟨hτV, hτ⟩
  choose U hU_open hτU hU_int using fun p : S ↦ hopen p.1 p.2
  have hcov : S ⊆ ⋃ p : S, U p := fun τ hτ ↦ mem_iUnion.mpr ⟨⟨τ, hτ⟩, hτU ⟨τ, hτ⟩⟩
  obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover U hU_open hcov
  have hS_eq : S = ⋃ p ∈ t, ({(p : ℝ)} : Set ℝ) := by
    refine Set.Subset.antisymm (fun τ hτ ↦ ?_) ?_
    · obtain ⟨p, hp, hτU⟩ := mem_iUnion₂.mp (ht hτ)
      have hmem : τ ∈ ({(p : ℝ)} : Set ℝ) := hU_int p ▸ ⟨hτU, hτ⟩
      exact mem_iUnion₂.mpr ⟨p, hp, hmem⟩
    · intro τ hτ
      obtain ⟨p, _, rfl⟩ := mem_iUnion₂.mp hτ
      exact p.2
  change S.Finite
  rw [hS_eq]
  exact t.finite_toSet.biUnion fun _ _ ↦ finite_singleton _

/-- **Finiteness of untwisted collision times**: for any untwisted solution
`z : BlownUpFreeLoop Q₀` of `SatisfiesDelayEq`, `collisionTimeSet z` is finite. -/
theorem finite_collisionTimeSet {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpFreeLoop Q₀}
    (hdel : SatisfiesDelayEq B E z.periodicLift) :
    (collisionTimeSet z).Finite := by
  have hfin := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z.contDiff_periodicLift
    z.normSqIntegral_periodicLift_pos z.periodicLift_sq_mem hdel
  have hsub : collisionTimeSet z ⊆
      ((↑) : ℝ → UnitAddCircle) '' (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z.periodicLift τ = 0}) := by
    intro x hx
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective x
    set σ := Int.fract τ
    have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
    have hσ_coe : (σ : UnitAddCircle) = (τ : UnitAddCircle) := by
      have hdif : τ = σ + ((⌊τ⌋ : ℤ) • (1 : ℝ)) := by
        dsimp [σ]; rw [Int.fract, zsmul_eq_mul, mul_one]; ring
      conv_rhs => rw [hdif]
      rw [QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hσ_z : z.periodicLift σ = 0 := by
      rw [BlownUpFreeLoop.periodicLift_apply, hσ_coe]
      exact (mem_collisionTimeSet_iff z (τ : UnitAddCircle)).mp hx
    exact ⟨σ, ⟨hσ_mem, hσ_z⟩, hσ_coe⟩
  exact (hfin.image _).subset hsub

/-- **Finiteness of twisted collision times**: for any twisted solution
`z : BlownUpTwistedLoop Q₀` of `SatisfiesDelayEq`, `twistedCollisionTimeSet z` is finite. -/
theorem finite_twistedCollisionTimeSet {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : BlownUpTwistedLoop Q₀}
    (hdel : SatisfiesDelayEq B E z) :
    (twistedCollisionTimeSet z).Finite := by
  have hfin := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z.contDiff_toFun
    z.normSqIntegral_pos z.apply_sq_mem hdel
  have hsub : twistedCollisionTimeSet z ⊆
      ((↑) : ℝ → UnitAddCircle) '' (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}) := by
    intro x hx
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective x
    set σ := Int.fract τ
    have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
    have hσ_coe : (σ : UnitAddCircle) = (τ : UnitAddCircle) := by
      have hdif : τ = σ + ((⌊τ⌋ : ℤ) • (1 : ℝ)) := by
        dsimp [σ]; rw [Int.fract, zsmul_eq_mul, mul_one]; ring
      conv_rhs => rw [hdif]
      rw [QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hσ_z : z σ = 0 := by
      rw [← coe_mem_twistedCollisionTimeSet_iff z σ, hσ_coe]
      exact hx
    exact ⟨σ, ⟨hσ_mem, hσ_z⟩, hσ_coe⟩
  exact (hfin.image _).subset hsub

/-! ### 3. Critical-Point Characterization of $t_z$, Inflection Points, and Extended Blow-Up -/

/-- Real-lift critical-point characterization: `deriv (reparamLift z) τ = 0 ↔ z τ = 0` for any
continuous `z` with `0 < normSqIntegral z`. -/
theorem deriv_reparamLift_eq_zero_iff {z : ℝ → ℂ} (hz : Continuous z)
    (hpos : 0 < normSqIntegral z) (τ : ℝ) :
    deriv (reparamLift z) τ = 0 ↔ z τ = 0 := by
  rw [deriv_reparamLift hz, div_eq_zero_iff]
  constructor
  · rintro (hsq | h0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact (hpos.ne' h0).elim
  · intro hz0
    left
    simp [hz0]

/-- Real-lift set equality `{τ : ℝ | deriv (reparamLift z) τ = 0} = {τ : ℝ | z τ = 0}`. -/
theorem setOf_deriv_reparamLift_eq_zero {z : ℝ → ℂ} (hz : Continuous z)
    (hpos : 0 < normSqIntegral z) :
    {τ : ℝ | deriv (reparamLift z) τ = 0} = {τ : ℝ | z τ = 0} :=
  Set.ext fun τ ↦ deriv_reparamLift_eq_zero_iff hz hpos τ

private lemma mfderiv_circleReparam_coe {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z) (τ : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleReparam z) (τ : UnitAddCircle) =
      ((‖z τ‖ ^ 2 / normSqIntegral z) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
  have hcomp : circleReparam z ∘ ((↑) : ℝ → UnitAddCircle) =
      ((↑) : ℝ → UnitAddCircle) ∘ reparamLift z := by
    ext s
    exact circleReparam_coe hz.continuous hper hpos.ne' s
  have hfd : HasFDerivAt (reparamLift z)
      ((‖z τ‖ ^ 2 / normSqIntegral z) • ContinuousLinearMap.id ℝ ℝ) τ := by
    have hd := (hasDerivAt_reparamLift hz.continuous τ).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  exact (AddCircle.hasMFDerivAt_of_comp_coe_eq hcomp hfd).mfderiv

/-- **Critical-point characterization of `t_z`**:
`collisionTimeSet z = {τ | mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleReparam z.periodicLift) τ = 0}`. -/
theorem collisionTimeSet_eq_crit_circleReparam {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    collisionTimeSet z =
      {τ : UnitAddCircle |
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleReparam z.periodicLift) τ = 0} := by
  ext τ
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective τ
  have hper : ∀ u, ‖z.periodicLift (u + 1)‖ = ‖z.periodicLift u‖ := fun u ↦ by
    rw [BlownUpFreeLoop.periodicLift_apply, BlownUpFreeLoop.periodicLift_apply,
      AddCircle.coe_add_period]
  rw [mem_collisionTimeSet_iff, Set.mem_ofPred_eq]
  have hmf := mfderiv_circleReparam_coe z.contDiff_periodicLift hper
    z.normSqIntegral_periodicLift_pos s
  have heq0 :
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleReparam z.periodicLift) (s : UnitAddCircle) = 0) ↔
        ((‖z.periodicLift s‖ ^ 2 / normSqIntegral z.periodicLift) •
          ContinuousLinearMap.id ℝ ℝ = 0) := by
    change ((mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleReparam z.periodicLift) (s : UnitAddCircle) : ℝ →L[ℝ] ℝ) =
      (0 : ℝ →L[ℝ] ℝ)) ↔ _
    rw [hmf]
    rfl
  have hid_ne : (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using DFunLike.congr_fun h (1 : ℝ))
  rw [heq0, smul_eq_zero, or_iff_left hid_ne, div_eq_zero_iff]
  change z.periodicLift s = 0 ↔ _
  constructor
  · intro hz0
    left
    rw [hz0]
    simp
  · rintro (hsq | hn0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact (z.normSqIntegral_periodicLift_pos.ne' hn0).elim

/-- **Inflection-point property**: at any collision time `τ₀` (`z τ₀ = 0`)
of a solution of `SatisfiesDelayEq`, `t_z'(τ₀) = 0`, `t_z''(τ₀) = 0`, and `t_z'''(τ₀) > 0` with
explicit value `2 * ‖deriv z τ₀‖ ^ 2 / normSqIntegral z`. -/
theorem inflection_reparamLift_of_mem_collisionTimeSet {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hpos : 0 < normSqIntegral z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀)
    (hdel : SatisfiesDelayEq B E z) {τ₀ : ℝ} (hz0 : z τ₀ = 0) :
    deriv (reparamLift z) τ₀ = 0 ∧
      deriv (deriv (reparamLift z)) τ₀ = 0 ∧
      0 < deriv (deriv (deriv (reparamLift z))) τ₀ ∧
      deriv (deriv (deriv (reparamLift z))) τ₀ = 2 * ‖deriv z τ₀‖ ^ 2 / normSqIntegral z := by
  have hdz_ne := deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE hz hpos hm hdel hz0
  obtain ⟨h1, h2, h3⟩ := inflection_reparamLift_of_eq_zero hz hpos hz0 hdz_ne
  refine ⟨h1, h2, h3, ?_⟩
  rw [deriv_deriv_deriv_reparamLift hz, hz0, zero_mul, Complex.zero_re, add_zero]

/-- Extended loop blow-up map $\Sigma : \mathfrak{L^*Z}_0 \to C(S^1, \mathfrak{Q}_0)$ descending
`blownUpCurve z.periodicLift` when it is `1`-periodic, and totalized to `0` otherwise. -/
noncomputable def collisionalBlowUp {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : UnitAddCircle → ℂ :=
  @dite _ (Periodic (blownUpCurve z.periodicLift) 1) (Classical.propDecidable _)
    (fun h ↦ h.lift) (fun _ ↦ 0)

/-- Defining formula for `collisionalBlowUp`. -/
theorem collisionalBlowUp_def {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    collisionalBlowUp z =
      @dite _ (Periodic (blownUpCurve z.periodicLift) 1) (Classical.propDecidable _)
        (fun h ↦ h.lift) (fun _ ↦ 0) := rfl

@[simp]
theorem collisionalBlowUp_neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    collisionalBlowUp (-z) = collisionalBlowUp z := by
  have heq : blownUpCurve (-z).periodicLift = blownUpCurve z.periodicLift := by
    rw [BlownUpFreeLoop.periodicLift_neg, blownUpCurve_neg]
  rw [collisionalBlowUp_def, collisionalBlowUp_def, heq]

theorem collisionalBlowUp_coe {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z.periodicLift τ = 0}).Finite) (t : ℝ) :
    collisionalBlowUp z (t : UnitAddCircle) = blownUpCurve z.periodicLift t := by
  have hp : Periodic (blownUpCurve z.periodicLift) 1 :=
    periodic_blownUpCurve_of_periodic z.contDiff_periodicLift z.periodic_periodicLift
      z.normSqIntegral_periodicLift_pos hfin
  have heq : collisionalBlowUp z = hp.lift := by
    rw [collisionalBlowUp_def]
    split_ifs
    rfl
  rw [heq]
  exact hp.lift_coe t

@[simp]
theorem collisionalBlowUp_ofFreeLoop {Q₀ : Set ℂ} (w : FreeLoop (squaringDomain Q₀)) :
    collisionalBlowUp (BlownUpFreeLoop.ofFreeLoop w) = loopBlowUp w := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hne : ∀ τ, w.periodicLift τ ≠ 0 :=
    fun τ ↦ (mem_squaringDomain_iff.mp (w.periodicLift_mem τ)).2
  have hfin : (Icc (0 : ℝ) 1 ∩
      {τ : ℝ | (BlownUpFreeLoop.ofFreeLoop w).periodicLift τ = 0}).Finite := by
    rw [BlownUpFreeLoop.periodicLift_ofFreeLoop]
    exact finite_zeros_of_ne_zero hne
  rw [collisionalBlowUp_coe _ hfin, BlownUpFreeLoop.periodicLift_ofFreeLoop, loopBlowUp_coe]

/-- Extended loop blow-up map $\Sigma : \mathfrak{L^*_-Z}_0 \to C(S^1, \mathfrak{Q}_0)$
descending `blownUpCurve z` when it is `1`-periodic, and totalized to `0` otherwise. -/
noncomputable def twistedCollisionalBlowUp {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    UnitAddCircle → ℂ :=
  @dite _ (Periodic (blownUpCurve z) 1) (Classical.propDecidable _)
    (fun h ↦ h.lift) (fun _ ↦ 0)

/-- Defining formula for `twistedCollisionalBlowUp`. -/
theorem twistedCollisionalBlowUp_def {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    twistedCollisionalBlowUp z =
      @dite _ (Periodic (blownUpCurve z) 1) (Classical.propDecidable _)
        (fun h ↦ h.lift) (fun _ ↦ 0) := rfl

@[simp]
theorem twistedCollisionalBlowUp_neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    twistedCollisionalBlowUp (-z) = twistedCollisionalBlowUp z := by
  have heq : blownUpCurve ((-z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) = blownUpCurve z := by
    rw [BlownUpTwistedLoop.coe_neg, blownUpCurve_neg]
  rw [twistedCollisionalBlowUp_def, twistedCollisionalBlowUp_def, heq]

@[simp]
theorem twistedCollisionalBlowUp_coe {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite) (t : ℝ) :
    twistedCollisionalBlowUp z (t : UnitAddCircle) = blownUpCurve z t := by
  have hp : Periodic (blownUpCurve z) 1 :=
    periodic_blownUpCurve_of_antiperiodic z.contDiff_toFun z.antiperiodic
      z.normSqIntegral_pos hfin
  have heq : twistedCollisionalBlowUp z = hp.lift := by
    rw [twistedCollisionalBlowUp_def]
    split_ifs
    rfl
  rw [heq]
  exact hp.lift_coe t

@[simp]
theorem twistedCollisionalBlowUp_ofTwistedLoop {Q₀ : Set ℂ}
    (w : TwistedLoop (squaringDomain Q₀)) :
    twistedCollisionalBlowUp (BlownUpTwistedLoop.ofTwistedLoop w) = twistedLoopBlowUp w := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hne : ∀ τ, w τ ≠ 0 := fun τ ↦ (mem_squaringDomain_iff.mp (w.apply_mem τ)).2
  have hfin : (Icc (0 : ℝ) 1 ∩
      {τ : ℝ | (BlownUpTwistedLoop.ofTwistedLoop w) τ = 0}).Finite := by
    rw [BlownUpTwistedLoop.coe_ofTwistedLoop]
    exact finite_zeros_of_ne_zero hne
  rw [twistedCollisionalBlowUp_coe _ hfin, BlownUpTwistedLoop.coe_ofTwistedLoop,
    twistedLoopBlowUp_coe]

end Papers.arxiv_2503_09209
