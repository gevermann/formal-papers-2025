module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Extending the
   Accelerated Failure Conditionals Model to Location-Scale Families", arXiv:2511.17463 (v1),
   https://arxiv.org/abs/2511.17463. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Accelerated Failure Conditionals Location-Scale Model

This module formalizes Section 1 of Jared N. Lakhani, *Extending the Accelerated Failure
Conditionals Model to Location-Scale Families* (`arXiv:2511.17463v1`), under standard Lean
axioms:

1. The conditional survival specification `afcCondSurvival` and joint survival specification
   `afcJointSurvival` for a positive-support variable $X$ and a real-valued location-scale
   variable $Y$, together with the right-hand limit at $x \to 0^+$ yielding the marginal
   survival and density of $Y$.
2. The mixed partial derivative identity $\frac{\partial}{\partial x} \frac{\partial}{\partial y}
   P(X > x, Y > y)$ in terms of $t = (y - \mu(x)) / \beta(x)$, the baseline hazards, and
   $\mu'(x), \beta'(x)$.
3. Necessary and sufficient non-negativity conditions on $\beta'(x)$ in the fixed-location case
   ($\mu'(x) = 0$) and on $\mu'(x)$ in the constant-scale case ($\beta'(x) = 0$).
4. Extremal location functions $\mu^{\pm}(x) = \gamma - c \beta \log \bar{F}_0(x)$, their
   derivatives, monotonicity, and limits as $x \to 0^+$.
5. The dependence-scaling parameterization $\mu(x) = \gamma - c \beta \log \bar{F}_0(\tau x)$
   and equivalence of the derivative admissibility condition with $0 \le r(x, \tau) \le 1$
   where $r(x, \tau) = \tau h_0(\tau x) / h_0(x)$.
-/

public section

namespace Papers.arxiv_2511_17463

open Filter Topology

/-! ## Conditional and Joint Survival Functions -/

/-- Conditional survival function $P(Y > y \mid X > x) = \bar{F}_1((y - \mu(x)) / \beta(x))$
in the general location-scale accelerated failure conditionals model. -/
@[expose] noncomputable def afcCondSurvival
    (S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) (x y : ℝ) : ℝ :=
  S₁ ((y - μ x) / β x)

/-- Function-level unfolding lemma for `afcCondSurvival`. -/
theorem afcCondSurvival_def (S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) :
    afcCondSurvival S₁ μ β = fun x y ↦ S₁ ((y - μ x) / β x) :=
  rfl

/-- Pointwise evaluation lemma for `afcCondSurvival`. -/
@[simp]
theorem afcCondSurvival_apply (S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) (x y : ℝ) :
    afcCondSurvival S₁ μ β x y = S₁ ((y - μ x) / β x) :=
  rfl

/-- Joint survival function $P(X > x, Y > y) = \bar{F}_0(x) \bar{F}_1((y - \mu(x)) / \beta(x))$
in the general location-scale accelerated failure conditionals model. -/
@[expose] noncomputable def afcJointSurvival
    (S₀ S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) (x y : ℝ) : ℝ :=
  S₀ x * S₁ ((y - μ x) / β x)

/-- Function-level unfolding lemma for `afcJointSurvival`. -/
theorem afcJointSurvival_def (S₀ S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) :
    afcJointSurvival S₀ S₁ μ β = fun x y ↦ S₀ x * S₁ ((y - μ x) / β x) :=
  rfl

/-- Pointwise evaluation lemma for `afcJointSurvival`. -/
@[simp]
theorem afcJointSurvival_apply (S₀ S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) (x y : ℝ) :
    afcJointSurvival S₀ S₁ μ β x y = S₀ x * S₁ ((y - μ x) / β x) :=
  rfl

/-- Factorization of the joint survival function into marginal and conditional survival. -/
theorem afcJointSurvival_eq_mul_afcCondSurvival
    (S₀ S₁ : ℝ → ℝ) (μ β : ℝ → ℝ) (x y : ℝ) :
    afcJointSurvival S₀ S₁ μ β x y = S₀ x * afcCondSurvival S₁ μ β x y :=
  rfl

/-- Taking $x \to 0^+$ recovers the marginal survival function
$P(Y > y) = \bar{F}_1((y - \mu_0)/\beta_0)$ of $Y$. -/
theorem tendsto_afcJointSurvival_nhdsGT_zero
    {S₀ S₁ μ β : ℝ → ℝ} {μ₀ β₀ y : ℝ}
    (hS₀ : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hμ : Tendsto μ (𝓝[>] 0) (𝓝 μ₀))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 β₀))
    (hβ₀ : β₀ ≠ 0)
    (hS₁ : ContinuousAt S₁ ((y - μ₀) / β₀)) :
    Tendsto (fun x ↦ afcJointSurvival S₀ S₁ μ β x y) (𝓝[>] 0)
      (𝓝 (S₁ ((y - μ₀) / β₀))) := by
  have harg : Tendsto (fun x ↦ (y - μ x) / β x) (𝓝[>] 0) (𝓝 ((y - μ₀) / β₀)) :=
    (tendsto_const_nhds.sub hμ).div hβ hβ₀
  have hcond : Tendsto (fun x ↦ S₁ ((y - μ x) / β x)) (𝓝[>] 0)
      (𝓝 (S₁ ((y - μ₀) / β₀))) :=
    hS₁.tendsto.comp harg
  simpa [afcJointSurvival_apply] using hS₀.mul hcond

/-- Differentiating the marginal survival function $P(Y > y) = \bar{F}_1((y - \mu_0)/\beta_0)$
gives the marginal density $f_Y(y) = f_1((y - \mu_0)/\beta_0) / \beta_0$. -/
theorem hasDerivAt_afcMarginalSurvivalY
    {S₁ f₁ : ℝ → ℝ} {μ₀ β₀ y : ℝ}
    (hS₁ : HasDerivAt S₁ (-f₁ ((y - μ₀) / β₀)) ((y - μ₀) / β₀)) :
    HasDerivAt (fun y ↦ -(S₁ ((y - μ₀) / β₀))) (f₁ ((y - μ₀) / β₀) / β₀) y := by
  have hlin : HasDerivAt (fun y ↦ (y - μ₀) / β₀) (1 / β₀) y :=
    ((hasDerivAt_id y).sub_const μ₀).div_const β₀
  have hcomp : HasDerivAt (fun y ↦ S₁ ((y - μ₀) / β₀))
      (-f₁ ((y - μ₀) / β₀) * (1 / β₀)) y :=
    hS₁.comp y hlin
  convert hcomp.neg using 1
  ring

/-! ## Mixed Partial Derivative Identity -/

/-- First partial derivative $-\frac{\partial}{\partial y} P(X > x, Y > y)
= \bar{F}_0(x) f_1((y - \mu(x))/\beta(x)) / \beta(x)$ for fixed $x$. -/
theorem hasDerivAt_afcJointSurvival_y
    {S₀ S₁ f₁ μ β : ℝ → ℝ} {x y : ℝ}
    (hS₁ : HasDerivAt S₁ (-f₁ ((y - μ x) / β x)) ((y - μ x) / β x)) :
    HasDerivAt (fun y ↦ -(afcJointSurvival S₀ S₁ μ β x y))
      (S₀ x * f₁ ((y - μ x) / β x) / β x) y := by
  have hy := (hasDerivAt_afcMarginalSurvivalY hS₁).const_mul (S₀ x)
  convert hy using 1
  · ext z
    simp [afcJointSurvival_apply, mul_neg]
  · ring

/-- Product-rule derivative $(t f_1(t))' = t f_1'(t) + f_1(t)$ appearing in the scale term
of the mixed partial derivative. -/
theorem hasDerivAt_id_mul_density
    {f₁ : ℝ → ℝ} {f₁' t : ℝ} (hf₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun t ↦ t * f₁ t) (t * f₁' + f₁ t) t := by
  convert (hasDerivAt_id t).mul hf₁ using 1
  · ext
    simp
  · simp [add_comm]

/-- Mixed partial derivative identity
$\frac{\partial}{\partial x}\frac{\partial}{\partial y} P(X > x, Y > y)
= \frac{f_0(x) f_1(t)}{\beta(x)}
+ \frac{\bar{F}_0(x)}{\beta(x)^2}\bigl[f_1'(t)\mu'(x) + \beta'(x)(t f_1'(t) + f_1(t))\bigr]$
where $t = (y - \mu(x)) / \beta(x)$. -/
theorem hasDerivAt_afcJointSurvival_xy
    {S₀ f₀ f₁ f₁' μ β : ℝ → ℝ} {μ' β' x y : ℝ}
    (hβx : β x ≠ 0)
    (hS₀ : HasDerivAt S₀ (-f₀ x) x)
    (hμ : HasDerivAt μ μ' x)
    (hβ : HasDerivAt β β' x)
    (hf₁ : HasDerivAt f₁ (f₁' ((y - μ x) / β x)) ((y - μ x) / β x)) :
    HasDerivAt (fun x ↦ -(S₀ x * f₁ ((y - μ x) / β x) / β x))
      (f₀ x * f₁ ((y - μ x) / β x) / β x +
        (S₀ x / β x ^ 2) *
          (f₁' ((y - μ x) / β x) * μ' +
            β' * (((y - μ x) / β x) * f₁' ((y - μ x) / β x) + f₁ ((y - μ x) / β x)))) x := by
  have ht : HasDerivAt (fun x ↦ (y - μ x) / β x)
      ((-μ' * β x - (y - μ x) * β') / β x ^ 2) x := by
    convert ((hasDerivAt_const x y).sub hμ).div hβ hβx using 1
    dsimp only [Pi.sub_apply]
    ring
  have hf₁t : HasDerivAt (fun x ↦ f₁ ((y - μ x) / β x))
      (f₁' ((y - μ x) / β x) * ((-μ' * β x - (y - μ x) * β') / β x ^ 2)) x :=
    hf₁.comp x ht
  have hnum : HasDerivAt (fun x ↦ S₀ x * f₁ ((y - μ x) / β x))
      (-f₀ x * f₁ ((y - μ x) / β x) +
        S₀ x * (f₁' ((y - μ x) / β x) * ((-μ' * β x - (y - μ x) * β') / β x ^ 2))) x :=
    hS₀.mul hf₁t
  have hquot : HasDerivAt (fun x ↦ (S₀ x * f₁ ((y - μ x) / β x)) / β x)
      (((-f₀ x * f₁ ((y - μ x) / β x) +
          S₀ x * (f₁' ((y - μ x) / β x) * ((-μ' * β x - (y - μ x) * β') / β x ^ 2))) * β x -
        (S₀ x * f₁ ((y - μ x) / β x)) * β') / β x ^ 2) x :=
    hnum.div hβ hβx
  convert hquot.neg using 1
  field_simp [hβx]
  ring

/-! ## Case 1: Fixed Location ($\mu'(x) = 0$) -/

/-- Density-to-scale-derivative quotient $S(t) = f_1(t) / (t f_1'(t) + f_1(t))$ governing the
admissibility bounds on $\beta'(x)$ when $\mu(x)$ is constant. -/
@[expose] noncomputable def afcScaleQuotient (f₁ f₁' : ℝ → ℝ) (t : ℝ) : ℝ :=
  f₁ t / (t * f₁' t + f₁ t)

/-- Function-level unfolding lemma for `afcScaleQuotient`. -/
theorem afcScaleQuotient_def (f₁ f₁' : ℝ → ℝ) :
    afcScaleQuotient f₁ f₁' = fun t ↦ f₁ t / (t * f₁' t + f₁ t) :=
  rfl

/-- Pointwise evaluation lemma for `afcScaleQuotient`. -/
@[simp]
theorem afcScaleQuotient_apply (f₁ f₁' : ℝ → ℝ) (t : ℝ) :
    afcScaleQuotient f₁ f₁' t = f₁ t / (t * f₁' t + f₁ t) :=
  rfl

private theorem afc_fixedLocation_factor
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β β' x t : ℝ} (hS₀ : S₀ x ≠ 0) (hβ : β ≠ 0) :
    f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (β' * (t * f₁' t + f₁ t)) =
      (S₀ x / β ^ 2) * ((f₀ x / S₀ x) * β * f₁ t + β' * (t * f₁' t + f₁ t)) := by
  field_simp [hS₀, hβ]

/-- Fixed-location non-negativity equivalence when $(t f_1(t))' > 0$. -/
theorem afc_fixedLocation_mixedDeriv_nonneg_iff_pos
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β β' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hD : 0 < t * f₁' t + f₁ t) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (β' * (t * f₁' t + f₁ t)) ↔
      -afcScaleQuotient f₁ f₁' t * (f₀ x / S₀ x) * β ≤ β' := by
  rw [afc_fixedLocation_factor hS₀.ne' hβ.ne']
  have hpos : 0 < S₀ x / β ^ 2 := div_pos hS₀ (sq_pos_of_pos hβ)
  rw [mul_nonneg_iff_of_pos_left hpos, afcScaleQuotient_apply]
  constructor
  · intro h
    have h1 : -(f₀ x / S₀ x * β * f₁ t) ≤ β' * (t * f₁' t + f₁ t) := by linarith
    have h2 : -(f₀ x / S₀ x * β * f₁ t) / (t * f₁' t + f₁ t) ≤ β' :=
      (div_le_iff₀ hD).mpr h1
    convert h2 using 1
    ring
  · intro h
    have h1 : -(f₁ t / (t * f₁' t + f₁ t)) * (f₀ x / S₀ x) * β * (t * f₁' t + f₁ t) ≤
        β' * (t * f₁' t + f₁ t) :=
      mul_le_mul_of_nonneg_right h hD.le
    have h2 : -(f₁ t / (t * f₁' t + f₁ t)) * (f₀ x / S₀ x) * β * (t * f₁' t + f₁ t) =
        -(f₀ x / S₀ x * β * f₁ t) := by
      field_simp [hD.ne']
    linarith

/-- Fixed-location non-negativity equivalence when $(t f_1(t))' < 0$. -/
theorem afc_fixedLocation_mixedDeriv_nonneg_iff_neg
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β β' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hD : t * f₁' t + f₁ t < 0) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (β' * (t * f₁' t + f₁ t)) ↔
      β' ≤ -afcScaleQuotient f₁ f₁' t * (f₀ x / S₀ x) * β := by
  rw [afc_fixedLocation_factor hS₀.ne' hβ.ne']
  have hpos : 0 < S₀ x / β ^ 2 := div_pos hS₀ (sq_pos_of_pos hβ)
  have hnegD : 0 < -(t * f₁' t + f₁ t) := neg_pos.mpr hD
  rw [mul_nonneg_iff_of_pos_left hpos, afcScaleQuotient_apply]
  constructor
  · intro h
    have h1 : β' * -(t * f₁' t + f₁ t) ≤ f₀ x / S₀ x * β * f₁ t := by linarith
    have h2 : β' ≤ (f₀ x / S₀ x * β * f₁ t) / -(t * f₁' t + f₁ t) :=
      (le_div_iff₀ hnegD).mpr h1
    convert h2 using 1
    field_simp [hD.ne']
  · intro h
    have h1 : β' * -(t * f₁' t + f₁ t) ≤
        -(f₁ t / (t * f₁' t + f₁ t)) * (f₀ x / S₀ x) * β * -(t * f₁' t + f₁ t) :=
      mul_le_mul_of_nonneg_right h hnegD.le
    have h2 : -(f₁ t / (t * f₁' t + f₁ t)) * (f₀ x / S₀ x) * β * -(t * f₁' t + f₁ t) =
        f₀ x / S₀ x * β * f₁ t := by
      field_simp [hD.ne]
    linarith

/-- Fixed-location non-negativity holds unconditionally when $(t f_1(t))' = 0$ and the
densities $f_0(x), f_1(t)$ are non-negative. -/
private theorem afc_fixedLocation_mixedDeriv_nonneg_iff_zero
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β β' x t : ℝ}
    (hβ : 0 < β) (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ t) (hD : t * f₁' t + f₁ t = 0) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (β' * (t * f₁' t + f₁ t)) ↔ True := by
  simp [hD, div_nonneg (mul_nonneg hf₀ hf₁) hβ.le]

/-- Complete three-branch characterization of non-negativity of the mixed partial derivative
in the fixed-location case $\mu'(x) = 0$. -/
theorem afc_fixedLocation_mixedDeriv_nonneg_iff
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β β' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ t) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (β' * (t * f₁' t + f₁ t)) ↔
      if 0 < t * f₁' t + f₁ t then
        -afcScaleQuotient f₁ f₁' t * (f₀ x / S₀ x) * β ≤ β'
      else if t * f₁' t + f₁ t < 0 then
        β' ≤ -afcScaleQuotient f₁ f₁' t * (f₀ x / S₀ x) * β
      else
        True := by
  split_ifs with hpos hneg
  · exact afc_fixedLocation_mixedDeriv_nonneg_iff_pos hS₀ hβ hpos
  · exact afc_fixedLocation_mixedDeriv_nonneg_iff_neg hS₀ hβ hneg
  · have hzero : t * f₁' t + f₁ t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    exact afc_fixedLocation_mixedDeriv_nonneg_iff_zero hβ hf₀ hf₁ hzero

/-! ## Case 2: Constant Scale ($\beta'(x) = 0$) and Extremal Location Functions -/

/-- Density-to-derivative quotient $Q(t) = f_1(t) / f_1'(t)$ governing the admissibility
bounds on $\mu'(x)$ when $\beta(x) = \beta > 0$ is constant. -/
@[expose] noncomputable def afcLocationQuotient (f₁ f₁' : ℝ → ℝ) (t : ℝ) : ℝ :=
  f₁ t / f₁' t

/-- Function-level unfolding lemma for `afcLocationQuotient`. -/
theorem afcLocationQuotient_def (f₁ f₁' : ℝ → ℝ) :
    afcLocationQuotient f₁ f₁' = fun t ↦ f₁ t / f₁' t :=
  rfl

/-- Pointwise evaluation lemma for `afcLocationQuotient`. -/
@[simp]
theorem afcLocationQuotient_apply (f₁ f₁' : ℝ → ℝ) (t : ℝ) :
    afcLocationQuotient f₁ f₁' t = f₁ t / f₁' t :=
  rfl

private theorem afc_constScale_factor
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x t : ℝ} (hS₀ : S₀ x ≠ 0) (hβ : β ≠ 0) :
    f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ') =
      (S₀ x / β ^ 2) * ((f₀ x / S₀ x) * β * f₁ t + μ' * f₁' t) := by
  field_simp [hS₀, hβ]

/-- Constant-scale non-negativity equivalence when $f_1'(t) > 0$. -/
theorem afc_constScale_mixedDeriv_nonneg_iff_pos
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hf₁' : 0 < f₁' t) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ') ↔
      -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β ≤ μ' := by
  rw [afc_constScale_factor hS₀.ne' hβ.ne']
  have hpos : 0 < S₀ x / β ^ 2 := div_pos hS₀ (sq_pos_of_pos hβ)
  rw [mul_nonneg_iff_of_pos_left hpos, afcLocationQuotient_apply]
  constructor
  · intro h
    have h1 : -(f₀ x / S₀ x * β * f₁ t) ≤ μ' * f₁' t := by linarith
    have h2 : -(f₀ x / S₀ x * β * f₁ t) / f₁' t ≤ μ' := (div_le_iff₀ hf₁').mpr h1
    convert h2 using 1
    ring
  · intro h
    have h1 : -(f₁ t / f₁' t) * (f₀ x / S₀ x) * β * f₁' t ≤ μ' * f₁' t :=
      mul_le_mul_of_nonneg_right h hf₁'.le
    have h2 : -(f₁ t / f₁' t) * (f₀ x / S₀ x) * β * f₁' t = -(f₀ x / S₀ x * β * f₁ t) := by
      field_simp [hf₁'.ne']
    linarith

/-- Constant-scale non-negativity equivalence when $f_1'(t) < 0$. -/
theorem afc_constScale_mixedDeriv_nonneg_iff_neg
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hf₁' : f₁' t < 0) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ') ↔
      μ' ≤ -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β := by
  rw [afc_constScale_factor hS₀.ne' hβ.ne']
  have hpos : 0 < S₀ x / β ^ 2 := div_pos hS₀ (sq_pos_of_pos hβ)
  have hneg : 0 < -f₁' t := neg_pos.mpr hf₁'
  rw [mul_nonneg_iff_of_pos_left hpos, afcLocationQuotient_apply]
  constructor
  · intro h
    have h1 : μ' * -f₁' t ≤ f₀ x / S₀ x * β * f₁ t := by linarith
    have h2 : μ' ≤ (f₀ x / S₀ x * β * f₁ t) / -f₁' t := (le_div_iff₀ hneg).mpr h1
    convert h2 using 1
    field_simp [hf₁'.ne']
  · intro h
    have h1 : μ' * -f₁' t ≤ -(f₁ t / f₁' t) * (f₀ x / S₀ x) * β * -f₁' t :=
      mul_le_mul_of_nonneg_right h hneg.le
    have h2 : -(f₁ t / f₁' t) * (f₀ x / S₀ x) * β * -f₁' t = f₀ x / S₀ x * β * f₁ t := by
      field_simp [hf₁'.ne]
    linarith

/-- Constant-scale non-negativity holds unconditionally when $f_1'(t) = 0$ and the densities
$f_0(x), f_1(t)$ are non-negative. -/
private theorem afc_constScale_mixedDeriv_nonneg_iff_zero
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x t : ℝ}
    (hβ : 0 < β) (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ t) (hf₁' : f₁' t = 0) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ') ↔ True := by
  simp [hf₁', div_nonneg (mul_nonneg hf₀ hf₁) hβ.le]

/-- Complete three-branch characterization of non-negativity of the mixed partial derivative
in the constant-scale case $\beta'(x) = 0$. -/
theorem afc_constScale_mixedDeriv_nonneg_iff
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x t : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β) (hf₀ : 0 ≤ f₀ x) (hf₁ : 0 ≤ f₁ t) :
    0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ') ↔
      if 0 < f₁' t then
        -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β ≤ μ'
      else if f₁' t < 0 then
        μ' ≤ -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β
      else
        True := by
  split_ifs with hpos hneg
  · exact afc_constScale_mixedDeriv_nonneg_iff_pos hS₀ hβ hpos
  · exact afc_constScale_mixedDeriv_nonneg_iff_neg hS₀ hβ hneg
  · have hzero : f₁' t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    exact afc_constScale_mixedDeriv_nonneg_iff_zero hβ hf₀ hf₁ hzero

/-- Supremum/infimum admissibility bounds on $\mu'(x)$:
$\sup_{t : f_1'(t) > 0} (-Q(t) h_0(x) \beta) \le \mu'(x)
\le \inf_{t : f_1'(t) < 0} (-Q(t) h_0(x) \beta)$. -/
theorem afc_constScale_sSup_le_and_le_sInf
    {S₀ f₀ f₁ f₁' : ℝ → ℝ} {β μ' x : ℝ}
    (hS₀ : 0 < S₀ x) (hβ : 0 < β)
    (hpos_ne : {t : ℝ | 0 < f₁' t}.Nonempty)
    (hneg_ne : {t : ℝ | f₁' t < 0}.Nonempty)
    (hall : ∀ t : ℝ, 0 ≤ f₀ x * f₁ t / β + (S₀ x / β ^ 2) * (f₁' t * μ')) :
    sSup ((fun t ↦ -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β) '' {t | 0 < f₁' t}) ≤ μ' ∧
      μ' ≤
        sInf ((fun t ↦ -afcLocationQuotient f₁ f₁' t * (f₀ x / S₀ x) * β) '' {t | f₁' t < 0}) := by
  refine ⟨csSup_le (hpos_ne.image _) ?_, le_csInf (hneg_ne.image _) ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (afc_constScale_mixedDeriv_nonneg_iff_pos hS₀ hβ ht).mp (hall t)
  · rintro _ ⟨t, ht, rfl⟩
    exact (afc_constScale_mixedDeriv_nonneg_iff_neg hS₀ hβ ht).mp (hall t)

/-- Extremal location function $\mu^{\pm}(x) = \gamma - c \beta \log \bar{F}_0(x)$
corresponding to $c = s^* > 0$ ($\mu^+$) or $c = c^* < 0$ ($\mu^-$). -/
@[expose] noncomputable def afcExtremalLocation
    (S₀ : ℝ → ℝ) (γ β bound : ℝ) (x : ℝ) : ℝ :=
  γ - bound * β * Real.log (S₀ x)

/-- Function-level unfolding lemma for `afcExtremalLocation`. -/
theorem afcExtremalLocation_def (S₀ : ℝ → ℝ) (γ β bound : ℝ) :
    afcExtremalLocation S₀ γ β bound = fun x ↦ γ - bound * β * Real.log (S₀ x) :=
  rfl

/-- Pointwise evaluation lemma for `afcExtremalLocation`. -/
@[simp]
theorem afcExtremalLocation_apply (S₀ : ℝ → ℝ) (γ β bound x : ℝ) :
    afcExtremalLocation S₀ γ β bound x = γ - bound * β * Real.log (S₀ x) :=
  rfl

/-- Derivative of the extremal location function:
$\frac{d}{dx} \mu^{\pm}(x) = c h_0(x) \beta$ where $h_0(x) = f_0(x) / \bar{F}_0(x)$. -/
theorem hasDerivAt_afcExtremalLocation
    {S₀ f₀ : ℝ → ℝ} {γ β bound x : ℝ}
    (hS₀pos : 0 < S₀ x)
    (hS₀ : HasDerivAt S₀ (-f₀ x) x) :
    HasDerivAt (afcExtremalLocation S₀ γ β bound) (bound * (f₀ x / S₀ x) * β) x := by
  rw [afcExtremalLocation_def]
  have hlog : HasDerivAt (fun x ↦ Real.log (S₀ x)) ((S₀ x)⁻¹ * -f₀ x) x :=
    (Real.hasDerivAt_log hS₀pos.ne').comp x hS₀
  have hscaled := (hlog.const_mul (bound * β)).const_sub γ
  convert hscaled using 1
  field_simp [hS₀pos.ne']

/-- Monotonicity of $\mu^+(x)$ on $s$ when $c = s^* \ge 0$, $\beta \ge 0$, and $\bar{F}_0$ is
antitone and positive on $s$. -/
theorem monotoneOn_afcExtremalLocation
    {S₀ : ℝ → ℝ} {γ β bound : ℝ} {s : Set ℝ}
    (hbound : 0 ≤ bound) (hβ : 0 ≤ β)
    (hS₀anti : AntitoneOn S₀ s) (hS₀pos : ∀ x ∈ s, 0 < S₀ x) :
    MonotoneOn (afcExtremalLocation S₀ γ β bound) s := by
  intro x hx y hy hxy
  simp only [afcExtremalLocation_apply]
  have hlog : Real.log (S₀ y) ≤ Real.log (S₀ x) :=
    Real.log_le_log (hS₀pos y hy) (hS₀anti hx hy hxy)
  have hmul : bound * β * Real.log (S₀ y) ≤ bound * β * Real.log (S₀ x) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hbound hβ)
  linarith

/-- Antitonicity of $\mu^-(x)$ on $s$ when $c = c^* \le 0$, $\beta \ge 0$, and $\bar{F}_0$ is
antitone and positive on $s$. -/
theorem antitoneOn_afcExtremalLocation
    {S₀ : ℝ → ℝ} {γ β bound : ℝ} {s : Set ℝ}
    (hbound : bound ≤ 0) (hβ : 0 ≤ β)
    (hS₀anti : AntitoneOn S₀ s) (hS₀pos : ∀ x ∈ s, 0 < S₀ x) :
    AntitoneOn (afcExtremalLocation S₀ γ β bound) s := by
  intro x hx y hy hxy
  simp only [afcExtremalLocation_apply]
  have hlog : Real.log (S₀ y) ≤ Real.log (S₀ x) :=
    Real.log_le_log (hS₀pos y hy) (hS₀anti hx hy hxy)
  have hmul : bound * β * Real.log (S₀ x) ≤ bound * β * Real.log (S₀ y) :=
    mul_le_mul_of_nonpos_left hlog (mul_nonpos_of_nonpos_of_nonneg hbound hβ)
  linarith

/-- Right-hand limit $\lim_{x \to 0^+} \mu^{\pm}(x) = \gamma$ when
$\lim_{x \to 0^+} \bar{F}_0(x) = 1$. -/
theorem tendsto_afcExtremalLocation_nhdsGT_zero
    {S₀ : ℝ → ℝ} {γ β bound : ℝ}
    (hS₀ : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) :
    Tendsto (afcExtremalLocation S₀ γ β bound) (𝓝[>] 0) (𝓝 γ) := by
  rw [afcExtremalLocation_def]
  have hlog : Tendsto (fun x ↦ Real.log (S₀ x)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hS₀
  rw [Real.log_one] at hlog
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog)

/-! ## Dependence Parameter $\tau$ and Hazard Ratio Bounds -/

/-- Scaled extremal location function $\mu^{\pm}(x) = \gamma - c \beta \log \bar{F}_0(\tau x)$
incorporating the dependence-scaling parameter $\tau$. -/
@[expose] noncomputable def afcScaledLocation
    (S₀ : ℝ → ℝ) (γ β bound τ x : ℝ) : ℝ :=
  γ - bound * β * Real.log (S₀ (τ * x))

/-- Function-level unfolding lemma for `afcScaledLocation`. -/
theorem afcScaledLocation_def (S₀ : ℝ → ℝ) (γ β bound τ : ℝ) :
    afcScaledLocation S₀ γ β bound τ = fun x ↦ γ - bound * β * Real.log (S₀ (τ * x)) :=
  rfl

/-- Pointwise evaluation lemma for `afcScaledLocation`. -/
@[simp]
theorem afcScaledLocation_apply (S₀ : ℝ → ℝ) (γ β bound τ x : ℝ) :
    afcScaledLocation S₀ γ β bound τ x = γ - bound * β * Real.log (S₀ (τ * x)) :=
  rfl

/-- Relation between `afcScaledLocation` and `afcExtremalLocation`. -/
theorem afcScaledLocation_eq_afcExtremalLocation (S₀ : ℝ → ℝ) (γ β bound τ x : ℝ) :
    afcScaledLocation S₀ γ β bound τ x = afcExtremalLocation S₀ γ β bound (τ * x) :=
  rfl

/-- Scaled hazard ratio $r(x, \tau) = \tau \frac{h_0(\tau x)}{h_0(x)}$ controlling the
admissibility range of the dependence parameter $\tau$. -/
@[expose] noncomputable def afcHazardRatio (h₀ : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  τ * (h₀ (τ * x) / h₀ x)

/-- Function-level unfolding lemma for `afcHazardRatio`. -/
theorem afcHazardRatio_def (h₀ : ℝ → ℝ) :
    afcHazardRatio h₀ = fun x τ ↦ τ * (h₀ (τ * x) / h₀ x) :=
  rfl

/-- Pointwise evaluation lemma for `afcHazardRatio`. -/
@[simp]
theorem afcHazardRatio_apply (h₀ : ℝ → ℝ) (x τ : ℝ) :
    afcHazardRatio h₀ x τ = τ * (h₀ (τ * x) / h₀ x) :=
  rfl

/-- Derivative of the $\tau$-scaled location function:
$\frac{d}{dx} \mu^{\pm}(x) = c \beta \tau \frac{f_0(\tau x)}{\bar{F}_0(\tau x)}$. -/
theorem hasDerivAt_afcScaledLocation
    {S₀ f₀ : ℝ → ℝ} {γ β bound τ x : ℝ}
    (hS₀pos : 0 < S₀ (τ * x))
    (hS₀ : HasDerivAt S₀ (-f₀ (τ * x)) (τ * x)) :
    HasDerivAt (afcScaledLocation S₀ γ β bound τ)
      (bound * β * τ * (f₀ (τ * x) / S₀ (τ * x))) x := by
  have hmul : HasDerivAt (fun x ↦ τ * x) (τ * 1) x := (hasDerivAt_id x).const_mul τ
  have hcomp := (hasDerivAt_afcExtremalLocation (γ := γ) (β := β) (bound := bound) hS₀pos hS₀).comp
    x hmul
  convert hcomp using 1
  · ext z
    rfl
  · ring

/-- Equivalence of the positive-dependence derivative admissibility condition
$0 \le \tau s^* \beta h_0(\tau x) \le s^* h_0(x) \beta$ ($s^* > 0$) with
$0 \le r(x, \tau) \le 1$. -/
theorem afcScaledLocation_bounds_iff_hazardRatio
    {h₀ : ℝ → ℝ} {sStar β τ x : ℝ}
    (hs : 0 < sStar) (hβ : 0 < β) (hh₀ : 0 < h₀ x) :
    (0 ≤ sStar * β * τ * h₀ (τ * x) ∧ sStar * β * τ * h₀ (τ * x) ≤ sStar * h₀ x * β) ↔
      (0 ≤ afcHazardRatio h₀ x τ ∧ afcHazardRatio h₀ x τ ≤ 1) := by
  have hc : 0 < sStar * β * h₀ x := mul_pos (mul_pos hs hβ) hh₀
  have h1 : sStar * β * τ * h₀ (τ * x) = (sStar * β * h₀ x) * afcHazardRatio h₀ x τ := by
    simp only [afcHazardRatio_apply]
    field_simp [hh₀.ne']
  have h2 : sStar * h₀ x * β = (sStar * β * h₀ x) * 1 := by ring
  rw [h1, h2, mul_nonneg_iff_of_pos_left hc, mul_le_mul_iff_of_pos_left hc]

/-- Equivalence of the negative-dependence derivative admissibility condition
$c^* h_0(x) \beta \le \tau c^* \beta h_0(\tau x) \le 0$ ($c^* < 0$) with
$0 \le r(x, \tau) \le 1$. -/
theorem afcScaledLocation_neg_bounds_iff_hazardRatio
    {h₀ : ℝ → ℝ} {cStar β τ x : ℝ}
    (hc : cStar < 0) (hβ : 0 < β) (hh₀ : 0 < h₀ x) :
    (cStar * h₀ x * β ≤ cStar * β * τ * h₀ (τ * x) ∧ cStar * β * τ * h₀ (τ * x) ≤ 0) ↔
      (0 ≤ afcHazardRatio h₀ x τ ∧ afcHazardRatio h₀ x τ ≤ 1) := by
  have hpos : 0 < -(cStar * β * h₀ x) :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hβ) hh₀)
  have h1 : -(cStar * β * τ * h₀ (τ * x)) = -(cStar * β * h₀ x) * afcHazardRatio h₀ x τ := by
    simp only [afcHazardRatio_apply]
    field_simp [hh₀.ne']
  have h2 : -(cStar * h₀ x * β) = -(cStar * β * h₀ x) * 1 := by ring
  have hiff1 : cStar * β * τ * h₀ (τ * x) ≤ 0 ↔ 0 ≤ afcHazardRatio h₀ x τ := by
    rw [← neg_nonneg, h1, mul_nonneg_iff_of_pos_left hpos]
  have hiff2 : cStar * h₀ x * β ≤ cStar * β * τ * h₀ (τ * x) ↔ afcHazardRatio h₀ x τ ≤ 1 := by
    rw [← neg_le_neg_iff, h1, h2, mul_le_mul_iff_of_pos_left hpos]
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨hiff1.mp hr, hiff2.mp hl⟩, fun ⟨hr, hl⟩ ↦ ⟨hiff2.mpr hl, hiff1.mpr hr⟩⟩

/-- Setting $\tau = 0$ collapses $\mu^{\pm}(x)$ to the constant $\gamma$ whenever
$\bar{F}_0(0) = 1$, decoupling $Y$ from $X$. -/
theorem afcScaledLocation_zero_tau
    {S₀ : ℝ → ℝ} {γ β bound x : ℝ} (hS₀ : S₀ 0 = 1) :
    afcScaledLocation S₀ γ β bound 0 x = γ := by
  simp [afcScaledLocation_apply, hS₀]

end Papers.arxiv_2511_17463

end
