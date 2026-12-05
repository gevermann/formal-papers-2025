module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigifredo Herrón, Emer Lopera, and Diana
   Sánchez, "Nonexistence of positive radial solutions for semipositone φ-Laplacian problems with
   superlinear reaction term", arXiv:2508.05930 (HLS_Nonexistence-phi-Laplace.tex),
   https://arxiv.org/abs/2508.05930. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Standing Hypotheses, Inverse Weight Estimates, and Reaction Primitive

This module formalizes the standing hypotheses, weight-product inversion and growth bounds,
superlinear semipositone reaction structure, and reaction primitive analysis for the radial
semipositone $\varphi$-Laplacian Dirichlet problem.

## Main declarations

* `PhiLaplace.phiProd`, `PhiLaplace.phiProd_def`, `PhiLaplace.phiProd_apply`,
  `PhiLaplace.phiProd_zero`, `PhiLaplace.IsPhiWeight`, `PhiLaplace.isPhiWeight_def`,
  `PhiLaplace.isPhiWeight_iff`.
* `PhiLaplace.phiProd_neg`, `PhiLaplace.phiProd_nonneg_of_nonneg`,
  `PhiLaplace.phiProd_pos_of_pos`, `PhiLaplace.phiProd_neg_of_neg`,
  `PhiLaplace.strictMono_phiProd`, `PhiLaplace.continuous_phiProd`,
  `PhiLaplace.tendsto_phiProd_atTop`, `PhiLaplace.tendsto_phiProd_atBot`,
  `PhiLaplace.hasDerivAt_phiProd_of_ne_zero`, `PhiLaplace.deriv_phiProd_pos_of_ne_zero`.
* `PhiLaplace.phiProdEquiv`, `PhiLaplace.phiProdEquiv_apply`, `PhiLaplace.phiProdEquiv_symm_apply`,
  `PhiLaplace.phiProdInv`, `PhiLaplace.phiProdInv_def`, `PhiLaplace.phiProdInv_phiProd`,
  `PhiLaplace.phiProd_phiProdInv`, `PhiLaplace.phiProdInv_zero`, `PhiLaplace.phiProdInv_neg`,
  `PhiLaplace.strictMono_phiProdInv`, `PhiLaplace.continuous_phiProdInv`,
  `PhiLaplace.phiProdInv_pos_iff`, `PhiLaplace.phiProdInv_nonneg_iff`,
  `PhiLaplace.phiProdInv_neg_iff`, `PhiLaplace.hasDerivAt_phiProdInv_of_ne_zero`,
  `PhiLaplace.phiProdInv_bounds`, `PhiLaplace.phiProdInv_mul_bounds`.
* `PhiLaplace.IsSemipositoneF1`, `PhiLaplace.isSemipositoneF1_def`,
  `PhiLaplace.isSemipositoneF1_iff`, `PhiLaplace.IsSemipositoneF1.neg_of_mem_Ico`,
  `PhiLaplace.IsSemipositoneF1.pos_of_lt`, `PhiLaplace.criticalSobolevExp`,
  `PhiLaplace.criticalSobolevExp_def`, `PhiLaplace.lt_criticalSobolevExp_iff`,
  `PhiLaplace.sub_one_lt_criticalSobolevExp`, `PhiLaplace.IsSuperlinearF2`,
  `PhiLaplace.isSuperlinearF2_def`, `PhiLaplace.isSuperlinearF2_iff`,
  `PhiLaplace.IsSuperlinearF2.exists_pos_eventually_le`.
* `PhiLaplace.reactionPrimitive`, `PhiLaplace.reactionPrimitive_def`,
  `PhiLaplace.reactionPrimitive_zero`, `PhiLaplace.hasDerivWithinAt_reactionPrimitive_Ici`,
  `PhiLaplace.hasDerivAt_reactionPrimitive_of_pos`, `PhiLaplace.continuousOn_reactionPrimitive`,
  `PhiLaplace.antitoneOn_reactionPrimitive_Icc`, `PhiLaplace.strictMonoOn_reactionPrimitive_Ici`,
  `PhiLaplace.reactionPrimitive_neg_of_mem_Ioc`, `PhiLaplace.tendsto_reactionPrimitive_atTop`,
  `PhiLaplace.existsUnique_pos_reactionPrimitive_eq_zero`, `PhiLaplace.energyZero`,
  `PhiLaplace.energyZero_pos`, `PhiLaplace.reactionPrimitive_energyZero`,
  `PhiLaplace.energyZero_eq_of_pos`, `PhiLaplace.u0_lt_energyZero`,
  `PhiLaplace.reactionPrimitive_neg_of_mem_Ioo`, `PhiLaplace.reactionPrimitive_pos_of_lt`,
  `PhiLaplace.exists_pos_mul_rpow_le_f`.
* `PhiLaplace.exists_joint_hypotheses_laplacian_witness`,
  `PhiLaplace.exists_joint_hypotheses_nonlinear_witness`.

## Source correspondence

* `HLS_Nonexistence-phi-Laplace.tex`:
  * `\eqref{varphi-phi}`: `PhiLaplace.phiProd`.
  * `(\boldsymbol{\varphi})` and `\eqref{hipot_phi_2}`: `PhiLaplace.IsPhiWeight`.
  * `\eqref{estim-varphi-invers}`: `PhiLaplace.phiProdInv_bounds`.
  * `\eqref{varphi-inv-product}`: `PhiLaplace.phiProdInv_mul_bounds`.
  * `(\boldsymbol{f_1})`: `PhiLaplace.IsSemipositoneF1`.
  * `(\boldsymbol{f_2})`: `PhiLaplace.criticalSobolevExp`, `PhiLaplace.IsSuperlinearF2`.
  * `\eqref{fest^alfa}`: `PhiLaplace.reactionPrimitive`, `PhiLaplace.energyZero`,
    `PhiLaplace.exists_pos_mul_rpow_le_f`.

-/

@[expose] public section

namespace Papers.arxiv_2508_05930.PhiLaplace

/-! ### Weight Product `φ(s) = ϕ(s) s` and Weight Hypotheses -/

/-- The odd nonlinearity `φ(s) = ϕ(s) * s` associated with a radial diffusion weight `ϕ`. -/
def phiProd (ϕ : ℝ → ℝ) (s : ℝ) : ℝ := ϕ s * s

/-- Defining formula for `PhiLaplace.phiProd`. -/
theorem phiProd_def (ϕ : ℝ → ℝ) (s : ℝ) : phiProd ϕ s = ϕ s * s := rfl

@[simp, grind =]
theorem phiProd_apply (ϕ : ℝ → ℝ) (s : ℝ) : phiProd ϕ s = ϕ s * s := rfl

@[simp 1100]
theorem phiProd_zero (ϕ : ℝ → ℝ) : phiProd ϕ 0 = 0 := by
  rw [phiProd_def, mul_zero]

/-- Standing hypothesis on the diffusion weight `ϕ` with exponent `p > 1` and positive comparison
constants `c₁, c₂ > 0`: `ϕ` is continuous, nonnegative, differentiable on `ℝ \ {0}`,
nondecreasing on `(0, ∞)`, even, and satisfies `c₂ * r ^ (p - 1) ≤ ϕ r * r ≤ c₁ * r ^ (p - 1)`
for all `r ≥ 0`. -/
def IsPhiWeight (p c₁ c₂ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧ Continuous ϕ ∧ (∀ s, 0 ≤ ϕ s) ∧
    DifferentiableOn ℝ ϕ {0}ᶜ ∧ MonotoneOn ϕ (Set.Ioi 0) ∧ Function.Even ϕ ∧
    ∀ r, 0 ≤ r → c₂ * r ^ (p - 1) ≤ phiProd ϕ r ∧ phiProd ϕ r ≤ c₁ * r ^ (p - 1)

/-- Defining formula for `PhiLaplace.IsPhiWeight`. -/
theorem isPhiWeight_def (p c₁ c₂ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhiWeight p c₁ c₂ ϕ =
      (1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧ Continuous ϕ ∧ (∀ s, 0 ≤ ϕ s) ∧
        DifferentiableOn ℝ ϕ {0}ᶜ ∧ MonotoneOn ϕ (Set.Ioi 0) ∧ Function.Even ϕ ∧
        ∀ r, 0 ≤ r → c₂ * r ^ (p - 1) ≤ phiProd ϕ r ∧ phiProd ϕ r ≤ c₁ * r ^ (p - 1)) :=
  rfl

@[simp, grind =]
theorem isPhiWeight_iff (p c₁ c₂ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhiWeight p c₁ c₂ ϕ ↔
      1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧ Continuous ϕ ∧ (∀ s, 0 ≤ ϕ s) ∧
        DifferentiableOn ℝ ϕ {0}ᶜ ∧ MonotoneOn ϕ (Set.Ioi 0) ∧ Function.Even ϕ ∧
        ∀ r, 0 ≤ r → c₂ * r ^ (p - 1) ≤ phiProd ϕ r ∧ phiProd ϕ r ≤ c₁ * r ^ (p - 1) :=
  Iff.rfl

namespace IsPhiWeight

section Accessors

variable {p c₁ c₂ : ℝ} {ϕ : ℝ → ℝ}

/-- The exponent `p` in `PhiLaplace.IsPhiWeight` satisfies `1 < p`. -/
theorem one_lt_p (hϕ : IsPhiWeight p c₁ c₂ ϕ) : 1 < p :=
  hϕ.1

/-- The upper comparison constant `c₁` in `PhiLaplace.IsPhiWeight` is positive. -/
theorem c₁_pos (hϕ : IsPhiWeight p c₁ c₂ ϕ) : 0 < c₁ :=
  hϕ.2.1

/-- The lower comparison constant `c₂` in `PhiLaplace.IsPhiWeight` is positive. -/
theorem c₂_pos (hϕ : IsPhiWeight p c₁ c₂ ϕ) : 0 < c₂ :=
  hϕ.2.2.1

/-- The weight `ϕ` in `PhiLaplace.IsPhiWeight` is continuous on `ℝ`. -/
theorem continuous (hϕ : IsPhiWeight p c₁ c₂ ϕ) : Continuous ϕ :=
  hϕ.2.2.2.1

/-- The weight `ϕ` in `PhiLaplace.IsPhiWeight` is everywhere nonnegative. -/
theorem nonneg (hϕ : IsPhiWeight p c₁ c₂ ϕ) : ∀ s, 0 ≤ ϕ s :=
  hϕ.2.2.2.2.1

/-- The weight `ϕ` in `PhiLaplace.IsPhiWeight` is differentiable on `{0}ᶜ`. -/
theorem differentiableOn (hϕ : IsPhiWeight p c₁ c₂ ϕ) : DifferentiableOn ℝ ϕ {0}ᶜ :=
  hϕ.2.2.2.2.2.1

/-- The weight `ϕ` in `PhiLaplace.IsPhiWeight` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn (hϕ : IsPhiWeight p c₁ c₂ ϕ) : MonotoneOn ϕ (Set.Ioi 0) :=
  hϕ.2.2.2.2.2.2.1

/-- The weight `ϕ` in `PhiLaplace.IsPhiWeight` is an even function. -/
theorem even (hϕ : IsPhiWeight p c₁ c₂ ϕ) : Function.Even ϕ :=
  hϕ.2.2.2.2.2.2.2.1

/-- Two-sided power growth bounds on `phiProd ϕ r` for `r ≥ 0`. -/
theorem bounds (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    ∀ r, 0 ≤ r → c₂ * r ^ (p - 1) ≤ phiProd ϕ r ∧ phiProd ϕ r ≤ c₁ * r ^ (p - 1) :=
  hϕ.2.2.2.2.2.2.2.2

/-- Lower power bound `c₂ * r ^ (p - 1) ≤ phiProd ϕ r` for `r ≥ 0`. -/
theorem lower_bound (hϕ : IsPhiWeight p c₁ c₂ ϕ) {r : ℝ} (hr : 0 ≤ r) :
    c₂ * r ^ (p - 1) ≤ phiProd ϕ r :=
  (hϕ.bounds r hr).1

/-- Upper power bound `phiProd ϕ r ≤ c₁ * r ^ (p - 1)` for `r ≥ 0`. -/
theorem upper_bound (hϕ : IsPhiWeight p c₁ c₂ ϕ) {r : ℝ} (hr : 0 ≤ r) :
    phiProd ϕ r ≤ c₁ * r ^ (p - 1) :=
  (hϕ.bounds r hr).2

end Accessors

end IsPhiWeight

section PhiProdProps

variable {p c₁ c₂ : ℝ} {ϕ : ℝ → ℝ}

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ` is an odd function. -/
theorem phiProd_neg (hϕ : IsPhiWeight p c₁ c₂ ϕ) (s : ℝ) :
    phiProd ϕ (-s) = -phiProd ϕ s := by
  rw [phiProd_def, phiProd_def, hϕ.even s]
  ring

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ r ≥ 0` when `r ≥ 0`. -/
theorem phiProd_nonneg_of_nonneg (hϕ : IsPhiWeight p c₁ c₂ ϕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ phiProd ϕ r := by
  rw [phiProd_def]
  exact mul_nonneg (hϕ.nonneg r) hr

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ r > 0` when `r > 0`. -/
theorem phiProd_pos_of_pos (hϕ : IsPhiWeight p c₁ c₂ ϕ) {r : ℝ} (hr : 0 < r) :
    0 < phiProd ϕ r := by
  have hpow : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr (p - 1)
  exact lt_of_lt_of_le (mul_pos hϕ.c₂_pos hpow) (hϕ.lower_bound hr.le)

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ s < 0` when `s < 0`. -/
theorem phiProd_neg_of_neg (hϕ : IsPhiWeight p c₁ c₂ ϕ) {s : ℝ} (hs : s < 0) :
    phiProd ϕ s < 0 := by
  have hneg : -s > 0 := neg_pos.mpr hs
  have hpos : 0 < phiProd ϕ (-s) := phiProd_pos_of_pos hϕ hneg
  have heq : phiProd ϕ s = -phiProd ϕ (-s) := by
    rw [← neg_neg s, phiProd_neg hϕ (-s), neg_neg]
  linarith

private lemma phi_pos_of_pos (hϕ : IsPhiWeight p c₁ c₂ ϕ) {r : ℝ} (hr : 0 < r) :
    0 < ϕ r := by
  have hprod : 0 < ϕ r * r := by
    rw [← phiProd_def]
    exact phiProd_pos_of_pos hϕ hr
  exact pos_of_mul_pos_left hprod hr.le

private lemma phiProd_strictMonoOn_Ioi (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    StrictMonoOn (phiProd ϕ) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hϕa : 0 < ϕ a := phi_pos_of_pos hϕ ha0
  have hle : ϕ a ≤ ϕ b := hϕ.monotoneOn ha hb hab.le
  rw [phiProd_def, phiProd_def]
  calc
    ϕ a * a < ϕ a * b := mul_lt_mul_of_pos_left hab hϕa
    _ ≤ ϕ b * b := mul_le_mul_of_nonneg_right hle hb.out.le

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ` is strictly increasing on `ℝ`. -/
theorem strictMono_phiProd (hϕ : IsPhiWeight p c₁ c₂ ϕ) : StrictMono (phiProd ϕ) := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hlt : -b < -a := neg_lt_neg hab
      have hpos : phiProd ϕ (-b) < phiProd ϕ (-a) :=
        phiProd_strictMonoOn_Ioi hϕ (neg_pos.mpr hb) (neg_pos.mpr ha) hlt
      have hae : phiProd ϕ a = -phiProd ϕ (-a) := by
        rw [← neg_neg a, phiProd_neg hϕ (-a), neg_neg]
      have hbe : phiProd ϕ b = -phiProd ϕ (-b) := by
        rw [← neg_neg b, phiProd_neg hϕ (-b), neg_neg]
      linarith
    · rw [phiProd_zero]
      exact phiProd_neg_of_neg hϕ ha
    · exact lt_trans (phiProd_neg_of_neg hϕ ha) (phiProd_pos_of_pos hϕ hb)
  · rw [phiProd_zero]
    exact phiProd_pos_of_pos hϕ hab
  · exact phiProd_strictMonoOn_Ioi hϕ ha (lt_trans ha hab) hab

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ` is continuous on `ℝ`. -/
theorem continuous_phiProd (hϕ : IsPhiWeight p c₁ c₂ ϕ) : Continuous (phiProd ϕ) := by
  have hfun : phiProd ϕ = fun s ↦ ϕ s * s := funext (phiProd_def ϕ)
  rw [hfun]
  exact hϕ.continuous.mul continuous_id

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ r → ∞` as `r → ∞`. -/
theorem tendsto_phiProd_atTop (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    Filter.Tendsto (phiProd ϕ) Filter.atTop Filter.atTop := by
  have hp : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  have hlow : Filter.Tendsto (fun r : ℝ ↦ c₂ * r ^ (p - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hϕ.c₂_pos (tendsto_rpow_atTop hp)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  exact hϕ.lower_bound hr

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ s → -∞` as `s → -∞`. -/
theorem tendsto_phiProd_atBot (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    Filter.Tendsto (phiProd ϕ) Filter.atBot Filter.atBot := by
  have hfun : phiProd ϕ = fun s ↦ -phiProd ϕ (-s) := by
    ext s
    rw [← neg_neg s, phiProd_neg hϕ (-s), neg_neg]
  rw [hfun]
  exact Filter.tendsto_neg_atTop_atBot.comp
    ((tendsto_phiProd_atTop hϕ).comp Filter.tendsto_neg_atBot_atTop)

/-- At any `s ≠ 0`, `phiProd ϕ` is differentiable with derivative `deriv ϕ s * s + ϕ s`. -/
theorem hasDerivAt_phiProd_of_ne_zero (hϕ : IsPhiWeight p c₁ c₂ ϕ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (phiProd ϕ) (deriv ϕ s * s + ϕ s) s := by
  have hmem : ({0}ᶜ : Set ℝ) ∈ nhds s := isOpen_ne.mem_nhds hs
  have hdiff : DifferentiableAt ℝ ϕ s := (hϕ.differentiableOn s hs).differentiableAt hmem
  have hmul : HasDerivAt (fun x ↦ ϕ x * x) (deriv ϕ s * s + ϕ s * 1) s :=
    hdiff.hasDerivAt.mul (hasDerivAt_id s)
  have hfun : (fun x ↦ ϕ x * x) = phiProd ϕ := funext fun x ↦ (phiProd_def ϕ x).symm
  rw [hfun, mul_one] at hmul
  exact hmul

/-- At any `s ≠ 0`, `deriv (phiProd ϕ) s > 0`. -/
theorem deriv_phiProd_pos_of_ne_zero (hϕ : IsPhiWeight p c₁ c₂ ϕ) {s : ℝ} (hs : s ≠ 0) :
    0 < deriv (phiProd ϕ) s := by
  have hpos_of_pos : ∀ {r : ℝ}, 0 < r → 0 < deriv (phiProd ϕ) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have hd : HasDerivAt (phiProd ϕ) (deriv ϕ r * r + ϕ r) r :=
      hasDerivAt_phiProd_of_ne_zero hϕ hr0
    have hd_eq : deriv (phiProd ϕ) r = deriv ϕ r * r + ϕ r := hd.deriv
    have hnonneg_within : 0 ≤ derivWithin ϕ (Set.Ioi 0) r := hϕ.monotoneOn.derivWithin_nonneg
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds r := isOpen_Ioi.mem_nhds hr
    have hnonneg : 0 ≤ deriv ϕ r := by
      rwa [derivWithin_of_mem_nhds hmem] at hnonneg_within
    have hϕr : 0 < ϕ r := phi_pos_of_pos hϕ hr
    rw [hd_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hnonneg hr.le) hϕr
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · have hrs : 0 < -s := neg_pos.mpr hs_neg
    have hd_neg_s : HasDerivAt (phiProd ϕ) (deriv (phiProd ϕ) (-s)) (-s) := by
      have hd := hasDerivAt_phiProd_of_ne_zero hϕ hrs.ne'
      rwa [← hd.deriv] at hd
    have hcomp : HasDerivAt (fun x ↦ -phiProd ϕ (-x))
        (-(deriv (phiProd ϕ) (-s) * (-1))) s := by
      exact (hd_neg_s.comp s (hasDerivAt_neg s)).neg
    have hfun : (fun x ↦ -phiProd ϕ (-x)) = phiProd ϕ := by
      ext x
      rw [← neg_neg x, phiProd_neg hϕ (-x), neg_neg]
    rw [hfun, mul_neg_one, neg_neg] at hcomp
    rw [hcomp.deriv]
    exact hpos_of_pos hrs
  · exact hpos_of_pos hs_pos

/-- For an `IsPhiWeight` weight `ϕ`, `phiProd ϕ` is surjective onto `ℝ`. -/
theorem surjective_phiProd (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    Function.Surjective (phiProd ϕ) := by
  intro y
  obtain ⟨a, ha⟩ := (Filter.tendsto_atBot.mp (tendsto_phiProd_atBot hϕ) y).exists
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.mp (tendsto_phiProd_atTop hϕ) y).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_phiProd hϕ) ⟨a, ha⟩ ⟨b, hb⟩

/-! ### Order Isomorphism `phiProdEquiv` and Inverse `phiProdInv` -/

/-- Order isomorphism `ℝ ≃o ℝ` realized by `phiProd ϕ` for an `IsPhiWeight` weight `ϕ`. -/
noncomputable def phiProdEquiv (hϕ : IsPhiWeight p c₁ c₂ ϕ) : ℝ ≃o ℝ :=
  (strictMono_phiProd hϕ).orderIsoOfSurjective (phiProd ϕ) (surjective_phiProd hϕ)

@[simp]
theorem phiProdEquiv_apply (hϕ : IsPhiWeight p c₁ c₂ ϕ) (s : ℝ) :
    phiProdEquiv hϕ s = phiProd ϕ s :=
  rfl

/-- Inverse map `φ⁻¹ : ℝ → ℝ` of `phiProd ϕ` for an `IsPhiWeight` weight `ϕ`. -/
noncomputable def phiProdInv (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) : ℝ :=
  (phiProdEquiv hϕ).symm t

/-- Defining formula for `PhiLaplace.phiProdInv`. -/
theorem phiProdInv_def (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    phiProdInv hϕ t = (phiProdEquiv hϕ).symm t :=
  rfl

@[simp]
theorem phiProdEquiv_symm_apply (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    (phiProdEquiv hϕ).symm t = phiProdInv hϕ t :=
  rfl

@[simp, grind =, nolint simpNF]
theorem phiProdInv_phiProd (hϕ : IsPhiWeight p c₁ c₂ ϕ) (s : ℝ) :
    phiProdInv hϕ (phiProd ϕ s) = s :=
  (phiProdEquiv hϕ).symm_apply_apply s

@[simp 1100, grind =, nolint simpNF]
theorem phiProd_phiProdInv (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    phiProd ϕ (phiProdInv hϕ t) = t :=
  (phiProdEquiv hϕ).apply_symm_apply t

@[simp]
theorem phiProdInv_zero (hϕ : IsPhiWeight p c₁ c₂ ϕ) : phiProdInv hϕ 0 = 0 := by
  simpa only [phiProd_zero] using phiProdInv_phiProd hϕ 0

/-- The inverse map `phiProdInv hϕ` is odd. -/
theorem phiProdInv_neg (hϕ : IsPhiWeight p c₁ c₂ ϕ) (t : ℝ) :
    phiProdInv hϕ (-t) = -phiProdInv hϕ t := by
  apply (strictMono_phiProd hϕ).injective
  rw [phiProd_phiProdInv hϕ, phiProd_neg hϕ, phiProd_phiProdInv hϕ]

/-- The inverse map `phiProdInv hϕ` is strictly increasing on `ℝ`. -/
theorem strictMono_phiProdInv (hϕ : IsPhiWeight p c₁ c₂ ϕ) : StrictMono (phiProdInv hϕ) :=
  (phiProdEquiv hϕ).symm.strictMono

/-- The inverse map `phiProdInv hϕ` is continuous on `ℝ`. -/
theorem continuous_phiProdInv (hϕ : IsPhiWeight p c₁ c₂ ϕ) : Continuous (phiProdInv hϕ) :=
  (phiProdEquiv hϕ).symm.continuous

/-- `phiProdInv hϕ t > 0` if and only if `t > 0`. -/
theorem phiProdInv_pos_iff (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} :
    0 < phiProdInv hϕ t ↔ 0 < t := by
  simpa only [phiProdInv_zero] using (strictMono_phiProdInv hϕ).lt_iff_lt (a := 0) (b := t)

/-- `phiProdInv hϕ t ≥ 0` if and only if `t ≥ 0`. -/
theorem phiProdInv_nonneg_iff (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} :
    0 ≤ phiProdInv hϕ t ↔ 0 ≤ t := by
  simpa only [phiProdInv_zero] using (strictMono_phiProdInv hϕ).le_iff_le (a := 0) (b := t)

/-- `phiProdInv hϕ t < 0` if and only if `t < 0`. -/
theorem phiProdInv_neg_iff (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} :
    phiProdInv hϕ t < 0 ↔ t < 0 := by
  simpa only [phiProdInv_zero] using (strictMono_phiProdInv hϕ).lt_iff_lt (a := t) (b := 0)

/-- At any `t ≠ 0`, `phiProdInv hϕ` is differentiable with derivative
`(deriv (phiProd ϕ) (phiProdInv hϕ t))⁻¹`. -/
theorem hasDerivAt_phiProdInv_of_ne_zero (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (phiProdInv hϕ) (deriv (phiProd ϕ) (phiProdInv hϕ t))⁻¹ t := by
  have hs : phiProdInv hϕ t ≠ 0 := by
    intro h0
    apply ht
    have h1 := congrArg (phiProd ϕ) h0
    rwa [phiProd_phiProdInv hϕ, phiProd_zero] at h1
  have hcont : ContinuousAt (phiProdInv hϕ) t := (continuous_phiProdInv hϕ).continuousAt
  have hd : HasDerivAt (phiProd ϕ) (deriv (phiProd ϕ) (phiProdInv hϕ t)) (phiProdInv hϕ t) := by
    have hd0 := hasDerivAt_phiProd_of_ne_zero hϕ hs
    rwa [← hd0.deriv] at hd0
  have hd_ne : deriv (phiProd ϕ) (phiProdInv hϕ t) ≠ 0 :=
    (deriv_phiProd_pos_of_ne_zero hϕ hs).ne'
  have hfg : ∀ᶠ y in nhds t, phiProd ϕ (phiProdInv hϕ y) = y :=
    Filter.Eventually.of_forall (phiProd_phiProdInv hϕ)
  exact hd.of_local_left_inverse hcont hd_ne hfg

/-! ### Inverse Power and Submultiplicative Bounds -/

private lemma rpow_neg_inv_eq {c p : ℝ} (hc : 0 ≤ c) :
    c ^ (1 / (1 - p)) = c⁻¹ ^ (1 / (p - 1)) := by
  have hexp : (1 : ℝ) / (1 - p) = -(1 / (p - 1)) := by
    rw [← div_neg, neg_sub]
  rw [hexp, Real.rpow_neg hc, Real.inv_rpow hc]

/-- Two-sided power estimates on `phiProdInv hϕ t` for `t ≥ 0`. -/
theorem phiProdInv_bounds (hϕ : IsPhiWeight p c₁ c₂ ϕ) {t : ℝ} (ht : 0 ≤ t) :
    c₁ ^ (1 / (1 - p)) * t ^ (1 / (p - 1)) ≤ phiProdInv hϕ t ∧
      phiProdInv hϕ t ≤ c₂ ^ (1 / (1 - p)) * t ^ (1 / (p - 1)) := by
  have hp : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  have hinv_pos : 0 < 1 / (p - 1) := one_div_pos.mpr hp
  set r : ℝ := phiProdInv hϕ t
  have hr : 0 ≤ r := (phiProdInv_nonneg_iff hϕ).mpr ht
  have hphi : phiProd ϕ r = t := phiProd_phiProdInv hϕ t
  have hlow_r : c₂ * r ^ (p - 1) ≤ t := by
    rw [← hphi]
    exact hϕ.lower_bound hr
  have hupp_r : t ≤ c₁ * r ^ (p - 1) := by
    rw [← hphi]
    exact hϕ.upper_bound hr
  have hr_pow_eq : (r ^ (p - 1)) ^ (1 / (p - 1)) = r := by
    rw [← Real.rpow_mul hr, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hc₁_inv : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hϕ.c₁_pos.le
  have hc₂_inv : 0 ≤ c₂⁻¹ := inv_nonneg.mpr hϕ.c₂_pos.le
  constructor
  · have hdiv : c₁⁻¹ * t ≤ r ^ (p - 1) := by
      calc
        c₁⁻¹ * t ≤ c₁⁻¹ * (c₁ * r ^ (p - 1)) := mul_le_mul_of_nonneg_left hupp_r hc₁_inv
        _ = r ^ (p - 1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hϕ.c₁_pos.ne', one_mul]
    have hpow := Real.rpow_le_rpow (mul_nonneg hc₁_inv ht) hdiv hinv_pos.le
    rw [Real.mul_rpow hc₁_inv ht, hr_pow_eq, ← rpow_neg_inv_eq hϕ.c₁_pos.le] at hpow
    exact hpow
  · have hdiv : r ^ (p - 1) ≤ c₂⁻¹ * t := by
      calc
        r ^ (p - 1) = c₂⁻¹ * (c₂ * r ^ (p - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hϕ.c₂_pos.ne', one_mul]
        _ ≤ c₂⁻¹ * t := mul_le_mul_of_nonneg_left hlow_r hc₂_inv
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hdiv hinv_pos.le
    rw [Real.mul_rpow hc₂_inv ht, hr_pow_eq, ← rpow_neg_inv_eq hϕ.c₂_pos.le] at hpow
    exact hpow

/-- Two-sided multiplicative estimates comparing `phiProdInv hϕ (s * t)` with
`phiProdInv hϕ s * phiProdInv hϕ t` for `s, t ≥ 0`. -/
theorem phiProdInv_mul_bounds (hϕ : IsPhiWeight p c₁ c₂ ϕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (c₁⁻¹ * c₂ ^ 2) ^ (1 / (p - 1)) * phiProdInv hϕ s * phiProdInv hϕ t ≤ phiProdInv hϕ (s * t) ∧
      phiProdInv hϕ (s * t) ≤
        (c₂⁻¹ * c₁ ^ 2) ^ (1 / (p - 1)) * phiProdInv hϕ s * phiProdInv hϕ t := by
  have hp : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  set q : ℝ := 1 / (p - 1)
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hs_inv : 0 ≤ phiProdInv hϕ s := (phiProdInv_nonneg_iff hϕ).mpr hs
  have ht_inv : 0 ≤ phiProdInv hϕ t := (phiProdInv_nonneg_iff hϕ).mpr ht
  have hc₁_pos : 0 < c₁ ^ q := Real.rpow_pos_of_pos hϕ.c₁_pos q
  have hc₂_pos : 0 < c₂ ^ q := Real.rpow_pos_of_pos hϕ.c₂_pos q
  have hc₁_inv_nonneg : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hϕ.c₁_pos.le
  have hc₂_inv_nonneg : 0 ≤ c₂⁻¹ := inv_nonneg.mpr hϕ.c₂_pos.le
  have hs_b := phiProdInv_bounds hϕ hs
  have ht_b := phiProdInv_bounds hϕ ht
  have hst_b := phiProdInv_bounds hϕ hst
  have hmul_rpow : (s * t) ^ q = s ^ q * t ^ q := Real.mul_rpow hs ht
  constructor
  · have hs_le : c₂ ^ q * phiProdInv hϕ s ≤ s ^ q := by
      have h1 : phiProdInv hϕ s ≤ (c₂ ^ q)⁻¹ * s ^ q := by
        simpa only [q, rpow_neg_inv_eq hϕ.c₂_pos.le, Real.inv_rpow hϕ.c₂_pos.le] using hs_b.2
      calc
        c₂ ^ q * phiProdInv hϕ s ≤ c₂ ^ q * ((c₂ ^ q)⁻¹ * s ^ q) :=
          mul_le_mul_of_nonneg_left h1 hc₂_pos.le
        _ = s ^ q := by rw [← mul_assoc, mul_inv_cancel₀ hc₂_pos.ne', one_mul]
    have ht_le : c₂ ^ q * phiProdInv hϕ t ≤ t ^ q := by
      have h1 : phiProdInv hϕ t ≤ (c₂ ^ q)⁻¹ * t ^ q := by
        simpa only [q, rpow_neg_inv_eq hϕ.c₂_pos.le, Real.inv_rpow hϕ.c₂_pos.le] using ht_b.2
      calc
        c₂ ^ q * phiProdInv hϕ t ≤ c₂ ^ q * ((c₂ ^ q)⁻¹ * t ^ q) :=
          mul_le_mul_of_nonneg_left h1 hc₂_pos.le
        _ = t ^ q := by rw [← mul_assoc, mul_inv_cancel₀ hc₂_pos.ne', one_mul]
    have hcoeff : (c₁⁻¹ * c₂ ^ 2) ^ q = c₁ ^ (1 / (1 - p)) * (c₂ ^ q * c₂ ^ q) := by
      rw [Real.mul_rpow hc₁_inv_nonneg (sq_nonneg c₂), ← rpow_neg_inv_eq hϕ.c₁_pos.le,
        ← Real.rpow_natCast c₂ 2, ← Real.rpow_mul hϕ.c₂_pos.le]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * q = q + q by ring, Real.rpow_add hϕ.c₂_pos]
    calc
      (c₁⁻¹ * c₂ ^ 2) ^ q * phiProdInv hϕ s * phiProdInv hϕ t
          = c₁ ^ (1 / (1 - p)) * ((c₂ ^ q * phiProdInv hϕ s) * (c₂ ^ q * phiProdInv hϕ t)) := by
        rw [hcoeff]; ring
      _ ≤ c₁ ^ (1 / (1 - p)) * (s ^ q * t ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hs_le ht_le (mul_nonneg hc₂_pos.le ht_inv) (Real.rpow_nonneg hs _))
          (Real.rpow_nonneg hϕ.c₁_pos.le _)
      _ = c₁ ^ (1 / (1 - p)) * (s * t) ^ q := by rw [hmul_rpow]
      _ ≤ phiProdInv hϕ (s * t) := hst_b.1
  · have hs_ge : s ^ q ≤ c₁ ^ q * phiProdInv hϕ s := by
      have h1 : (c₁ ^ q)⁻¹ * s ^ q ≤ phiProdInv hϕ s := by
        simpa only [q, rpow_neg_inv_eq hϕ.c₁_pos.le, Real.inv_rpow hϕ.c₁_pos.le] using hs_b.1
      calc
        s ^ q = c₁ ^ q * ((c₁ ^ q)⁻¹ * s ^ q) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc₁_pos.ne', one_mul]
        _ ≤ c₁ ^ q * phiProdInv hϕ s := mul_le_mul_of_nonneg_left h1 hc₁_pos.le
    have ht_ge : t ^ q ≤ c₁ ^ q * phiProdInv hϕ t := by
      have h1 : (c₁ ^ q)⁻¹ * t ^ q ≤ phiProdInv hϕ t := by
        simpa only [q, rpow_neg_inv_eq hϕ.c₁_pos.le, Real.inv_rpow hϕ.c₁_pos.le] using ht_b.1
      calc
        t ^ q = c₁ ^ q * ((c₁ ^ q)⁻¹ * t ^ q) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc₁_pos.ne', one_mul]
        _ ≤ c₁ ^ q * phiProdInv hϕ t := mul_le_mul_of_nonneg_left h1 hc₁_pos.le
    have hcoeff : (c₂⁻¹ * c₁ ^ 2) ^ q = c₂ ^ (1 / (1 - p)) * (c₁ ^ q * c₁ ^ q) := by
      rw [Real.mul_rpow hc₂_inv_nonneg (sq_nonneg c₁), ← rpow_neg_inv_eq hϕ.c₂_pos.le,
        ← Real.rpow_natCast c₁ 2, ← Real.rpow_mul hϕ.c₁_pos.le]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * q = q + q by ring, Real.rpow_add hϕ.c₁_pos]
    calc
      phiProdInv hϕ (s * t) ≤ c₂ ^ (1 / (1 - p)) * (s * t) ^ q := hst_b.2
      _ = c₂ ^ (1 / (1 - p)) * (s ^ q * t ^ q) := by rw [hmul_rpow]
      _ ≤ c₂ ^ (1 / (1 - p)) * ((c₁ ^ q * phiProdInv hϕ s) * (c₁ ^ q * phiProdInv hϕ t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hs_ge ht_ge (Real.rpow_nonneg ht _) (mul_nonneg hc₁_pos.le hs_inv))
          (Real.rpow_nonneg hϕ.c₂_pos.le _)
      _ = (c₂⁻¹ * c₁ ^ 2) ^ q * phiProdInv hϕ s * phiProdInv hϕ t := by
        rw [hcoeff]; ring

end PhiProdProps

/-! ### Semipositone and Superlinear Reaction Hypotheses -/

/-- Semipositone hypothesis on the reaction term `f` with unique nonnegative zero `u₀ > 0`:
`f` is continuous and nondecreasing on `[0, ∞)`, `f 0 < 0`, `f u₀ = 0`, and `u₀` is the unique
zero of `f` on `[0, ∞)`. -/
def IsSemipositoneF1 (f : ℝ → ℝ) (u₀ : ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 < 0 ∧ 0 < u₀ ∧ f u₀ = 0 ∧
    ∀ u, 0 ≤ u → f u = 0 → u = u₀

/-- Defining formula for `PhiLaplace.IsSemipositoneF1`. -/
theorem isSemipositoneF1_def (f : ℝ → ℝ) (u₀ : ℝ) :
    IsSemipositoneF1 f u₀ =
      (ContinuousOn f (Set.Ici 0) ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 < 0 ∧ 0 < u₀ ∧ f u₀ = 0 ∧
        ∀ u, 0 ≤ u → f u = 0 → u = u₀) :=
  rfl

@[simp, grind =]
theorem isSemipositoneF1_iff (f : ℝ → ℝ) (u₀ : ℝ) :
    IsSemipositoneF1 f u₀ ↔
      ContinuousOn f (Set.Ici 0) ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 < 0 ∧ 0 < u₀ ∧ f u₀ = 0 ∧
        ∀ u, 0 ≤ u → f u = 0 → u = u₀ :=
  Iff.rfl

namespace IsSemipositoneF1

section AccessorsAndSign

variable {f : ℝ → ℝ} {u₀ : ℝ}

/-- The reaction `f` in `PhiLaplace.IsSemipositoneF1` is continuous on `[0, ∞)`. -/
theorem continuousOn (hf : IsSemipositoneF1 f u₀) : ContinuousOn f (Set.Ici 0) :=
  hf.1

/-- The reaction `f` in `PhiLaplace.IsSemipositoneF1` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn (hf : IsSemipositoneF1 f u₀) : MonotoneOn f (Set.Ici 0) :=
  hf.2.1

/-- The reaction `f` in `PhiLaplace.IsSemipositoneF1` satisfies `f 0 < 0`. -/
theorem zero_neg (hf : IsSemipositoneF1 f u₀) : f 0 < 0 :=
  hf.2.2.1

/-- The zero `u₀` in `PhiLaplace.IsSemipositoneF1` is strictly positive. -/
theorem u₀_pos (hf : IsSemipositoneF1 f u₀) : 0 < u₀ :=
  hf.2.2.2.1

/-- The reaction `f` in `PhiLaplace.IsSemipositoneF1` vanishes at `u₀`. -/
theorem eq_zero_u₀ (hf : IsSemipositoneF1 f u₀) : f u₀ = 0 :=
  hf.2.2.2.2.1

/-- Any nonnegative zero of `f` equals `u₀`. -/
theorem eq_u₀_of_eq_zero (hf : IsSemipositoneF1 f u₀) {u : ℝ} (hu : 0 ≤ u) (hfu : f u = 0) :
    u = u₀ :=
  hf.2.2.2.2.2 u hu hfu

/-- For `s ∈ [0, u₀)`, `f s < 0`. -/
theorem neg_of_mem_Ico (hf : IsSemipositoneF1 f u₀) {s : ℝ} (hs₀ : 0 ≤ s) (hsu₀ : s < u₀) :
    f s < 0 := by
  have hle : f s ≤ 0 := by
    rw [← hf.eq_zero_u₀]
    exact hf.monotoneOn hs₀ hf.u₀_pos.le hsu₀.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hsu₀.ne (hf.eq_u₀_of_eq_zero hs₀ heq)

/-- For `u₀ < s`, `0 < f s`. -/
theorem pos_of_lt (hf : IsSemipositoneF1 f u₀) {s : ℝ} (hsu₀ : u₀ < s) : 0 < f s := by
  have hs₀ : 0 ≤ s := le_trans hf.u₀_pos.le hsu₀.le
  have hle : 0 ≤ f s := by
    rw [← hf.eq_zero_u₀]
    exact hf.monotoneOn hf.u₀_pos.le hs₀ hsu₀.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hsu₀.ne' (hf.eq_u₀_of_eq_zero hs₀ heq.symm)

end AccessorsAndSign

end IsSemipositoneF1

/-- Critical Sobolev exponent `p* = N * p / (N - p)` when `p < N`, and `⊤` when `N ≤ p`. -/
noncomputable def criticalSobolevExp (N : ℕ) (p : ℝ) : EReal :=
  if p < (N : ℝ) then ((N : ℝ) * p / ((N : ℝ) - p) : ℝ) else ⊤

/-- Defining formula for `PhiLaplace.criticalSobolevExp`. -/
theorem criticalSobolevExp_def (N : ℕ) (p : ℝ) :
    criticalSobolevExp N p =
      if p < (N : ℝ) then (((N : ℝ) * p / ((N : ℝ) - p) : ℝ) : EReal) else ⊤ :=
  rfl

/-- Characterization of `(α : EReal) < criticalSobolevExp N p`. -/
theorem lt_criticalSobolevExp_iff {N : ℕ} {p α : ℝ} :
    (α : EReal) < criticalSobolevExp N p ↔
      (p < (N : ℝ) → α < (N : ℝ) * p / ((N : ℝ) - p)) := by
  rw [criticalSobolevExp_def]
  split_ifs with h
  · simp [h, EReal.coe_lt_coe_iff]
  · simp [h]

/-- For `1 < N` and `1 < p`, the exponent `p - 1` lies strictly below `criticalSobolevExp N p`. -/
theorem sub_one_lt_criticalSobolevExp {N : ℕ} {p : ℝ} (hN : 1 < N) (hp : 1 < p) :
    ((p - 1 : ℝ) : EReal) < criticalSobolevExp N p := by
  rw [lt_criticalSobolevExp_iff]
  intro hpN
  have hden : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  rw [lt_div_iff₀ hden]
  have hN_pos : (0 : ℝ) < N := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
  have hdiff : (N : ℝ) * p - (p - 1) * ((N : ℝ) - p) = p * (p - 1) + (N : ℝ) := by ring
  have hpos : 0 < p * (p - 1) + (N : ℝ) :=
    add_pos (mul_pos (lt_trans zero_lt_one hp) (sub_pos.mpr hp)) hN_pos
  exact sub_pos.mp (hdiff.symm ▸ hpos)

/-- Superlinear subcritical growth hypothesis on `f`: `1 < p`, `p - 1 < α < p*`, and
`f s / s ^ α` converges in `EReal` to some `L > 0` as `s → ∞`. -/
def IsSuperlinearF2 (N : ℕ) (p α : ℝ) (f : ℝ → ℝ) : Prop :=
  1 < p ∧ p - 1 < α ∧ (α : EReal) < criticalSobolevExp N p ∧
    ∃ L : EReal, 0 < L ∧
      Filter.Tendsto (fun s : ℝ ↦ ((f s / s ^ α : ℝ) : EReal)) Filter.atTop (nhds L)

/-- Defining formula for `PhiLaplace.IsSuperlinearF2`. -/
theorem isSuperlinearF2_def (N : ℕ) (p α : ℝ) (f : ℝ → ℝ) :
    IsSuperlinearF2 N p α f =
      (1 < p ∧ p - 1 < α ∧ (α : EReal) < criticalSobolevExp N p ∧
        ∃ L : EReal, 0 < L ∧
          Filter.Tendsto (fun s : ℝ ↦ ((f s / s ^ α : ℝ) : EReal)) Filter.atTop (nhds L)) :=
  rfl

@[simp, grind =]
theorem isSuperlinearF2_iff (N : ℕ) (p α : ℝ) (f : ℝ → ℝ) :
    IsSuperlinearF2 N p α f ↔
      1 < p ∧ p - 1 < α ∧ (α : EReal) < criticalSobolevExp N p ∧
        ∃ L : EReal, 0 < L ∧
          Filter.Tendsto (fun s : ℝ ↦ ((f s / s ^ α : ℝ) : EReal)) Filter.atTop (nhds L) :=
  Iff.rfl

namespace IsSuperlinearF2

section AccessorsAndLower

variable {N : ℕ} {p α : ℝ} {f : ℝ → ℝ}

/-- The exponent `p` in `PhiLaplace.IsSuperlinearF2` satisfies `1 < p`. -/
theorem one_lt_p (hf : IsSuperlinearF2 N p α f) : 1 < p :=
  hf.1

/-- The growth exponent `α` in `PhiLaplace.IsSuperlinearF2` satisfies `p - 1 < α`. -/
theorem sub_one_lt_alpha (hf : IsSuperlinearF2 N p α f) : p - 1 < α :=
  hf.2.1

/-- The growth exponent `α` in `PhiLaplace.IsSuperlinearF2` satisfies `α < p*`. -/
theorem alpha_lt_criticalSobolevExp (hf : IsSuperlinearF2 N p α f) :
    (α : EReal) < criticalSobolevExp N p :=
  hf.2.2.1

/-- The quotient `f s / s ^ α` has a strictly positive `EReal` limit at `atTop`. -/
theorem exists_limit (hf : IsSuperlinearF2 N p α f) :
    ∃ L : EReal, 0 < L ∧
      Filter.Tendsto (fun s : ℝ ↦ ((f s / s ^ α : ℝ) : EReal)) Filter.atTop (nhds L) :=
  hf.2.2.2

/-- Under `IsSuperlinearF2`, `f s / s ^ α` is eventually bounded below by a positive constant. -/
theorem exists_pos_eventually_le (hf : IsSuperlinearF2 N p α f) :
    ∃ c > 0, ∀ᶠ s in Filter.atTop, c ≤ f s / s ^ α := by
  obtain ⟨L, hL_pos, hL_lim⟩ := hf.exists_limit
  obtain ⟨c, hc_pos, hc_lt⟩ := EReal.exists_between_coe_real hL_pos
  refine ⟨c, EReal.coe_pos.mp hc_pos, ?_⟩
  filter_upwards [hL_lim.eventually (Ioi_mem_nhds hc_lt)] with s hs
  exact (EReal.coe_lt_coe_iff.mp hs).le

end AccessorsAndLower

end IsSuperlinearF2

/-! ### Reaction Primitive `F(u) = ∫₀ᵘ f(s) ds` and Zero `U₀` -/

/-- The reaction primitive `F(u) = ∫ s in 0..u, f s`. -/
noncomputable def reactionPrimitive (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, f s

/-- Defining formula for `PhiLaplace.reactionPrimitive`. -/
theorem reactionPrimitive_def (f : ℝ → ℝ) (u : ℝ) :
    reactionPrimitive f u = ∫ s in (0 : ℝ)..u, f s :=
  rfl

@[simp]
theorem reactionPrimitive_zero (f : ℝ → ℝ) : reactionPrimitive f 0 = 0 := by
  rw [reactionPrimitive_def, intervalIntegral.integral_same]

section ReactionPrimitiveProps

variable {f : ℝ → ℝ} {u₀ : ℝ}

private lemma intervalIntegrable_of_continuousOn_Ici (hf : ContinuousOn f (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (hf.mono fun _ hx ↦ le_trans ha (Set.mem_Icc.mp hx).1).intervalIntegrable_of_Icc hab

/-- If `f` is continuous on `[0, ∞)`, then `reactionPrimitive f` has right/within derivative
`f u` on `[0, ∞)` at every `u ≥ 0`. -/
theorem hasDerivWithinAt_reactionPrimitive_Ici (hf : ContinuousOn f (Set.Ici 0)) {u : ℝ}
    (hu : 0 ≤ u) :
    HasDerivWithinAt (reactionPrimitive f) (f u) (Set.Ici 0) u := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 u :=
    intervalIntegrable_of_continuousOn_Ici hf le_rfl hu
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hmeas : StronglyMeasurableAtFilter f (nhdsWithin 0 (Set.Ioi 0))
        MeasureTheory.volume :=
      (hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
    have hc : ContinuousWithinAt f (Set.Ioi 0) 0 :=
      (hf 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hc
  · have hnhds : Set.Ici (0 : ℝ) ∈ nhds u := Ici_mem_nhds hu_pos
    have hcont : ContinuousAt f u := hf.continuousAt hnhds
    have hmeas : StronglyMeasurableAtFilter f (nhds u) MeasureTheory.volume :=
      (hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu_pos
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

/-- If `f` is continuous on `[0, ∞)`, then `reactionPrimitive f` has derivative `f u` at every
`u > 0`. -/
theorem hasDerivAt_reactionPrimitive_of_pos (hf : ContinuousOn f (Set.Ici 0)) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (reactionPrimitive f) (f u) u := by
  have hnhds : Set.Ici (0 : ℝ) ∈ nhds u := Ici_mem_nhds hu
  exact (hasDerivWithinAt_reactionPrimitive_Ici hf hu.le).hasDerivAt hnhds

/-- If `f` is continuous on `[0, ∞)`, then `reactionPrimitive f` is continuous on `[0, ∞)`. -/
theorem continuousOn_reactionPrimitive (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (reactionPrimitive f) (Set.Ici 0) :=
  fun _ hu ↦ (hasDerivWithinAt_reactionPrimitive_Ici hf hu).continuousWithinAt

/-- Under `IsSemipositoneF1`, `reactionPrimitive f` is nonincreasing on `[0, u₀]`. -/
theorem antitoneOn_reactionPrimitive_Icc (hf₁ : IsSemipositoneF1 f u₀) :
    AntitoneOn (reactionPrimitive f) (Set.Icc 0 u₀) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have hint_a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl ha0
  have hint_b : IntervalIntegrable f MeasureTheory.volume 0 b :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl hb0
  have hsub : reactionPrimitive f b - reactionPrimitive f a = ∫ s in a..b, f s := by
    rw [reactionPrimitive_def, reactionPrimitive_def]
    exact intervalIntegral.integral_interval_sub_left hint_b hint_a
  have hnonpos : ∫ s in a..b, f s ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hab fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans ha0 hs.1
    have hsu₀ : s ≤ u₀ := le_trans hs.2 hb.2
    rw [neg_nonneg, ← hf₁.eq_zero_u₀]
    exact hf₁.monotoneOn hs0 hf₁.u₀_pos.le hsu₀
  linarith

/-- Under `IsSemipositoneF1`, `reactionPrimitive f` is strictly increasing on `[u₀, ∞)`. -/
theorem strictMonoOn_reactionPrimitive_Ici (hf₁ : IsSemipositoneF1 f u₀) :
    StrictMonoOn (reactionPrimitive f) (Set.Ici u₀) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := le_trans hf₁.u₀_pos.le ha
  have hb0 : 0 ≤ b := le_trans hf₁.u₀_pos.le hb
  have hint_a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl ha0
  have hint_b : IntervalIntegrable f MeasureTheory.volume 0 b :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl hb0
  have hsub : reactionPrimitive f b - reactionPrimitive f a = ∫ s in a..b, f s := by
    rw [reactionPrimitive_def, reactionPrimitive_def]
    exact intervalIntegral.integral_interval_sub_left hint_b hint_a
  have hcont : ContinuousOn f (Set.Icc a b) :=
    hf₁.continuousOn.mono (fun s hs ↦ le_trans ha0 hs.1)
  have hnonneg : ∀ s ∈ Set.Ioc a b, 0 ≤ f s := by
    intro s hs
    exact (hf₁.pos_of_lt (lt_of_le_of_lt ha hs.1)).le
  have hlt : ∃ c ∈ Set.Icc a b, 0 < f c := by
    refine ⟨b, Set.right_mem_Icc.mpr hab.le, hf₁.pos_of_lt (lt_of_le_of_lt ha hab)⟩
  have hpos := intervalIntegral.integral_pos hab hcont hnonneg hlt
  linarith

/-- Under `IsSemipositoneF1`, `reactionPrimitive f u < 0` for all `u ∈ (0, u₀]`. -/
theorem reactionPrimitive_neg_of_mem_Ioc (hf₁ : IsSemipositoneF1 f u₀) {u : ℝ}
    (hu : u ∈ Set.Ioc 0 u₀) :
    reactionPrimitive f u < 0 := by
  have hu_pos : 0 < u := hu.1
  have hu_le : u ≤ u₀ := hu.2
  have hcont : ContinuousOn (fun s ↦ -f s) (Set.Icc 0 u) :=
    (hf₁.continuousOn.mono Set.Icc_subset_Ici_self).neg
  have hnonneg : ∀ s ∈ Set.Ioc 0 u, 0 ≤ -f s := by
    intro s hs
    rw [neg_nonneg, ← hf₁.eq_zero_u₀]
    exact hf₁.monotoneOn hs.1.le hf₁.u₀_pos.le (le_trans hs.2 hu_le)
  have hmid : u / 2 ∈ Set.Icc 0 u := ⟨by linarith, by linarith⟩
  have hlt : ∃ c ∈ Set.Icc 0 u, 0 < -f c := by
    refine ⟨u / 2, hmid, ?_⟩
    rw [neg_pos]
    exact hf₁.neg_of_mem_Ico (by linarith) (by linarith)
  have hpos := intervalIntegral.integral_pos hu_pos hcont hnonneg hlt
  rw [intervalIntegral.integral_neg, ← reactionPrimitive_def] at hpos
  linarith

private lemma tendsto_reactionPrimitive_atTop_of_f1 (hf₁ : IsSemipositoneF1 f u₀) :
    Filter.Tendsto (reactionPrimitive f) Filter.atTop Filter.atTop := by
  set a : ℝ := u₀ + 1
  set c : ℝ := f a
  have ha_gt : u₀ < a := lt_add_one u₀
  have ha0 : 0 ≤ a := le_trans hf₁.u₀_pos.le ha_gt.le
  have hc_pos : 0 < c := hf₁.pos_of_lt ha_gt
  have hint_a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl ha0
  have hlow : Filter.Tendsto (fun u : ℝ ↦ reactionPrimitive f a + c * (u - a))
      Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun u : ℝ ↦ c * (u - a)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-a) Filter.tendsto_id)
    exact Filter.tendsto_atTop_add_const_left Filter.atTop (reactionPrimitive f a) hmul
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop a] with u hu
  have hu0 : 0 ≤ u := le_trans ha0 hu
  have hint_u : IntervalIntegrable f MeasureTheory.volume 0 u :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl hu0
  have hint_au : IntervalIntegrable f MeasureTheory.volume a u :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn ha0 hu
  have hsplit : reactionPrimitive f u - reactionPrimitive f a = ∫ s in a..u, f s := by
    rw [reactionPrimitive_def, reactionPrimitive_def]
    exact intervalIntegral.integral_interval_sub_left hint_u hint_a
  have hconst : c * (u - a) = ∫ _ in a..u, c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hle : ∫ _ in a..u, c ≤ ∫ s in a..u, f s := by
    refine intervalIntegral.integral_mono_on hu intervalIntegrable_const hint_au fun s hs ↦ ?_
    exact hf₁.monotoneOn ha0 (le_trans ha0 hs.1) hs.1
  linarith

/-- Under `IsSemipositoneF1` and `IsSuperlinearF2`, `reactionPrimitive f u → ∞` as `u → ∞`. -/
theorem tendsto_reactionPrimitive_atTop {N : ℕ} {p α : ℝ} (hf₁ : IsSemipositoneF1 f u₀)
    (hf₂ : IsSuperlinearF2 N p α f) :
    Filter.Tendsto (reactionPrimitive f) Filter.atTop Filter.atTop := by
  have hα_pos : 0 < α := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hf₂.one_lt_p
    linarith [hf₂.sub_one_lt_alpha]
  obtain ⟨c, hc_pos, hc_ev⟩ := hf₂.exists_pos_eventually_le
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hc_ev
  set R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  have hR0 : 0 ≤ R := by linarith
  have hint_R : IntervalIntegrable f MeasureTheory.volume 0 R :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl hR0
  have hlow : Filter.Tendsto (fun u : ℝ ↦ reactionPrimitive f R + c * (u - R))
      Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun u : ℝ ↦ c * (u - R)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-R) Filter.tendsto_id)
    exact Filter.tendsto_atTop_add_const_left Filter.atTop (reactionPrimitive f R) hmul
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop R] with u hu
  have hu0 : 0 ≤ u := le_trans hR0 hu
  have hint_u : IntervalIntegrable f MeasureTheory.volume 0 u :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn le_rfl hu0
  have hint_Ru : IntervalIntegrable f MeasureTheory.volume R u :=
    intervalIntegrable_of_continuousOn_Ici hf₁.continuousOn hR0 hu
  have hsplit : reactionPrimitive f u - reactionPrimitive f R = ∫ s in R..u, f s := by
    rw [reactionPrimitive_def, reactionPrimitive_def]
    exact intervalIntegral.integral_interval_sub_left hint_u hint_R
  have hconst : c * (u - R) = ∫ _ in R..u, c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hle : ∫ _ in R..u, c ≤ ∫ s in R..u, f s := by
    refine intervalIntegral.integral_mono_on hu intervalIntegrable_const hint_Ru fun s hs ↦ ?_
    have hs1 : 1 ≤ s := le_trans hR1 hs.1
    have hsR₀ : R₀ ≤ s := le_trans (le_max_right 1 R₀) hs.1
    have hs_pos : 0 < s := by linarith
    have hpow_ge : 1 ≤ s ^ α := Real.one_le_rpow hs1 hα_pos.le
    have hpow_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
    have hdiv : c ≤ f s / s ^ α := hR₀ s hsR₀
    calc
      c ≤ c * s ^ α := le_mul_of_one_le_right hc_pos.le hpow_ge
      _ ≤ (f s / s ^ α) * s ^ α := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
      _ = f s := div_mul_cancel₀ (f s) hpow_pos.ne'
  linarith

/-- Under `IsSemipositoneF1`, `reactionPrimitive f` has a unique strictly positive zero. -/
theorem existsUnique_pos_reactionPrimitive_eq_zero (hf₁ : IsSemipositoneF1 f u₀) :
    ∃! U₀ : ℝ, 0 < U₀ ∧ reactionPrimitive f U₀ = 0 := by
  have htend := tendsto_reactionPrimitive_atTop_of_f1 hf₁
  have hev := (Filter.tendsto_atTop.mp htend 1).and (Filter.eventually_ge_atTop u₀)
  obtain ⟨M, hFM, hu₀M⟩ := hev.exists
  have hFM_pos : 0 ≤ reactionPrimitive f M := by linarith
  have hFu₀_neg : reactionPrimitive f u₀ < 0 :=
    reactionPrimitive_neg_of_mem_Ioc hf₁ ⟨hf₁.u₀_pos, le_rfl⟩
  have hcont : ContinuousOn (reactionPrimitive f) (Set.Icc u₀ M) :=
    (continuousOn_reactionPrimitive hf₁.continuousOn).mono
      (fun s hs ↦ le_trans hf₁.u₀_pos.le hs.1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (reactionPrimitive f u₀) (reactionPrimitive f M) :=
    ⟨hFu₀_neg.le, hFM_pos⟩
  obtain ⟨U₀, hU₀_mem, hU₀_eq⟩ := intermediate_value_Icc hu₀M hcont h0_mem
  have hU₀_ne : U₀ ≠ u₀ := by
    intro heq
    rw [heq] at hU₀_eq
    linarith
  have hu₀_lt_U₀ : u₀ < U₀ := lt_of_le_of_ne hU₀_mem.1 hU₀_ne.symm
  have hU₀_pos : 0 < U₀ := lt_trans hf₁.u₀_pos hu₀_lt_U₀
  refine ⟨U₀, ⟨hU₀_pos, hU₀_eq⟩, ?_⟩
  rintro U₁ ⟨hU₁_pos, hU₁_eq⟩
  have hu₀_lt_U₁ : u₀ < U₁ := by
    by_contra hnot
    have hU₁_le : U₁ ≤ u₀ := le_of_not_gt hnot
    have hneg := reactionPrimitive_neg_of_mem_Ioc hf₁ ⟨hU₁_pos, hU₁_le⟩
    linarith
  exact (strictMonoOn_reactionPrimitive_Ici hf₁).injOn hu₀_lt_U₁.le hu₀_lt_U₀.le
    (hU₁_eq.trans hU₀_eq.symm)

/-- The canonical positive zero `U₀` of the reaction primitive `F(u) = ∫₀ᵘ f(s) ds`. -/
noncomputable def energyZero (f : ℝ → ℝ) : ℝ :=
  Classical.epsilon fun U₀ : ℝ ↦ 0 < U₀ ∧ reactionPrimitive f U₀ = 0

/-- Under `IsSemipositoneF1`, `energyZero f` is strictly positive. -/
theorem energyZero_pos (hf₁ : IsSemipositoneF1 f u₀) : 0 < energyZero f := by
  have hex : ∃ U₀ : ℝ, 0 < U₀ ∧ reactionPrimitive f U₀ = 0 :=
    (existsUnique_pos_reactionPrimitive_eq_zero hf₁).exists
  exact (Classical.epsilon_spec hex).1

/-- Under `IsSemipositoneF1`, `reactionPrimitive f (energyZero f) = 0`. -/
theorem reactionPrimitive_energyZero (hf₁ : IsSemipositoneF1 f u₀) :
    reactionPrimitive f (energyZero f) = 0 := by
  have hex : ∃ U₀ : ℝ, 0 < U₀ ∧ reactionPrimitive f U₀ = 0 :=
    (existsUnique_pos_reactionPrimitive_eq_zero hf₁).exists
  exact (Classical.epsilon_spec hex).2

/-- Any positive zero of `reactionPrimitive f` equals `energyZero f`. -/
theorem energyZero_eq_of_pos (hf₁ : IsSemipositoneF1 f u₀) {U₀ : ℝ} (hU₀ : 0 < U₀)
    (hF : reactionPrimitive f U₀ = 0) :
    energyZero f = U₀ :=
  (existsUnique_pos_reactionPrimitive_eq_zero hf₁).unique
    ⟨energyZero_pos hf₁, reactionPrimitive_energyZero hf₁⟩ ⟨hU₀, hF⟩

/-- Under `IsSemipositoneF1`, `u₀ < energyZero f`. -/
theorem u0_lt_energyZero (hf₁ : IsSemipositoneF1 f u₀) : u₀ < energyZero f := by
  by_contra hnot
  have hle : energyZero f ≤ u₀ := le_of_not_gt hnot
  have hneg := reactionPrimitive_neg_of_mem_Ioc hf₁ ⟨energyZero_pos hf₁, hle⟩
  linarith [reactionPrimitive_energyZero hf₁]

/-- Under `IsSemipositoneF1`, `reactionPrimitive f u < 0` for all `u ∈ (0, energyZero f)`. -/
theorem reactionPrimitive_neg_of_mem_Ioo (hf₁ : IsSemipositoneF1 f u₀) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 (energyZero f)) :
    reactionPrimitive f u < 0 := by
  rcases le_or_gt u u₀ with hle | hgt
  · exact reactionPrimitive_neg_of_mem_Ioc hf₁ ⟨hu.1, hle⟩
  · have hlt := strictMonoOn_reactionPrimitive_Ici hf₁ hgt.le (u0_lt_energyZero hf₁).le hu.2
    linarith [reactionPrimitive_energyZero hf₁]

/-- Under `IsSemipositoneF1`, `0 < reactionPrimitive f u` for all `u > energyZero f`. -/
theorem reactionPrimitive_pos_of_lt (hf₁ : IsSemipositoneF1 f u₀) {u : ℝ}
    (hu : energyZero f < u) :
    0 < reactionPrimitive f u := by
  have hu₀_le : u₀ ≤ energyZero f := (u0_lt_energyZero hf₁).le
  have hlt := strictMonoOn_reactionPrimitive_Ici hf₁ hu₀_le (le_trans hu₀_le hu.le) hu
  linarith [reactionPrimitive_energyZero hf₁]

end ReactionPrimitiveProps

/-! ### Superlinear Lower Bound Away From Zero -/

/-- Under `IsSemipositoneF1` and `IsSuperlinearF2`, there exists `k > 0` such that
`k * t ^ α ≤ f t` for all `t ≥ (u₀ + energyZero f) / 2`. -/
theorem exists_pos_mul_rpow_le_f {N : ℕ} {p α : ℝ} {f : ℝ → ℝ} {u₀ : ℝ}
    (hf₁ : IsSemipositoneF1 f u₀) (hf₂ : IsSuperlinearF2 N p α f) :
    ∃ k > 0, ∀ t, (u₀ + energyZero f) / 2 ≤ t → k * t ^ α ≤ f t := by
  set m : ℝ := (u₀ + energyZero f) / 2
  have hu₀_lt_m : u₀ < m := by
    have hu₀U₀ := u0_lt_energyZero hf₁
    dsimp [m]
    linarith
  have hm_pos : 0 < m := lt_trans hf₁.u₀_pos hu₀_lt_m
  obtain ⟨c, hc_pos, hc_ev⟩ := hf₂.exists_pos_eventually_le
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hc_ev
  set M : ℝ := max m R
  have hmM : m ≤ M := le_max_left m R
  have hIcc_sub : Set.Icc m M ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ le_trans hm_pos.le ht.1
  have hcont_f : ContinuousOn f (Set.Icc m M) := hf₁.continuousOn.mono hIcc_sub
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc m M) := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le hm_pos ht.1).ne'
    exact (Real.continuousAt_rpow_const t α (Or.inl ht_ne)).continuousWithinAt
  have hpow_ne : ∀ t ∈ Set.Icc m M, t ^ α ≠ 0 :=
    fun t ht ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le hm_pos ht.1) α).ne'
  have hcont_div : ContinuousOn (fun t : ℝ ↦ f t / t ^ α) (Set.Icc m M) :=
    hcont_f.div hcont_pow hpow_ne
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hmM) hcont_div
  have ht₀_gt : u₀ < t₀ := lt_of_lt_of_le hu₀_lt_m ht₀_mem.1
  have ht₀_pos : 0 < t₀ := lt_trans hf₁.u₀_pos ht₀_gt
  have hft₀_pos : 0 < f t₀ := hf₁.pos_of_lt ht₀_gt
  have hq_pos : 0 < f t₀ / t₀ ^ α := div_pos hft₀_pos (Real.rpow_pos_of_pos ht₀_pos α)
  set k : ℝ := min c (f t₀ / t₀ ^ α)
  refine ⟨k, lt_min hc_pos hq_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht
  have hpow_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
  have hk_div : k ≤ f t / t ^ α := by
    rcases le_or_gt t M with htM | hMt
    · exact le_trans (min_le_right _ _) (ht₀_min ⟨ht, htM⟩)
    · have hRt : R ≤ t := le_trans (le_max_right m R) hMt.le
      exact le_trans (min_le_left _ _) (hR t hRt)
  calc
    k * t ^ α ≤ (f t / t ^ α) * t ^ α := mul_le_mul_of_nonneg_right hk_div hpow_pos.le
    _ = f t := div_mul_cancel₀ (f t) hpow_pos.ne'

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma isSemipositoneF1_witness_pow {k : ℕ} (hk : 1 ≤ k) :
    IsSemipositoneF1 (fun s : ℝ ↦ s ^ k * Real.sqrt s - 1) 1 := by
  refine ⟨?_, ?_, ?_, one_pos, ?_, ?_⟩
  · exact (((continuous_pow k).mul Real.continuous_sqrt).sub continuous_const).continuousOn
  · intro a ha b hb hab
    have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
    have hsqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hmul : a ^ k * Real.sqrt a ≤ b ^ k * Real.sqrt b :=
      mul_le_mul hpow hsqrt (Real.sqrt_nonneg a) (pow_nonneg hb k)
    linarith
  · have h0 : (0 : ℝ) ^ k * Real.sqrt 0 - 1 = -1 := by
      simp [Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)]
    linarith
  · simp
  · intro u hu hfu
    have hprod : u ^ k * Real.sqrt u = 1 := sub_eq_zero.mp hfu
    have hk_ne : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)
    rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hpow_lt : u ^ k < 1 := pow_lt_one₀ hu hu1 hk_ne
      have hsqrt_le : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1.le
      have hle : u ^ k * Real.sqrt u ≤ u ^ k * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hu k)
      linarith
    · rfl
    · have hpow_gt : 1 < u ^ k := one_lt_pow₀ hu1 hk_ne
      have hsqrt_ge : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu1.le
      have hle : u ^ k * 1 ≤ u ^ k * Real.sqrt u :=
        mul_le_mul_of_nonneg_left hsqrt_ge (pow_nonneg (by linarith) k)
      linarith

private lemma tendsto_witness_pow {k : ℕ} :
    Filter.Tendsto
      (fun s : ℝ ↦ (((s ^ k * Real.sqrt s - 1) / s ^ ((k : ℝ) + 1 / 2) : ℝ) : EReal))
      Filter.atTop (nhds (1 : EReal)) := by
  have hreal : Filter.Tendsto
      (fun s : ℝ ↦ (s ^ k * Real.sqrt s - 1) / s ^ ((k : ℝ) + 1 / 2))
      Filter.atTop (nhds (1 : ℝ)) := by
    have hpow_top : Filter.Tendsto (fun s : ℝ ↦ s ^ ((k : ℝ) + 1 / 2)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by positivity)
    have hinv_zero : Filter.Tendsto (fun s : ℝ ↦ (s ^ ((k : ℝ) + 1 / 2))⁻¹)
        Filter.atTop (nhds (0 : ℝ)) :=
      hpow_top.inv_tendsto_atTop
    have hlim : Filter.Tendsto (fun s : ℝ ↦ 1 - (s ^ ((k : ℝ) + 1 / 2))⁻¹)
        Filter.atTop (nhds (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv_zero
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    have hpow_eq : s ^ ((k : ℝ) + 1 / 2) = s ^ k * Real.sqrt s := by
      rw [Real.rpow_add hs, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hne : s ^ ((k : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    rw [hpow_eq] at hne ⊢
    field_simp [hne]
  exact EReal.tendsto_coe.mpr hreal

/-- Joint intended-domain non-vacuity witness for the Laplacian (`p = 2`) case in every dimension
`N > 1`: `ϕ(s) = 1`, `c₁ = c₂ = 1`, `α = 3 / 2`, `f(s) = s * √s - 1`, `u₀ = 1`. -/
theorem exists_joint_hypotheses_laplacian_witness {N : ℕ} (hN : 1 < N) :
    ∃ (p c₁ c₂ α u₀ : ℝ) (ϕ f : ℝ → ℝ),
      IsPhiWeight p c₁ c₂ ϕ ∧ IsSemipositoneF1 f u₀ ∧ IsSuperlinearF2 N p α f := by
  refine ⟨2, 1, 1, 3 / 2, 1, fun _ ↦ 1, fun s ↦ s * Real.sqrt s - 1, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, one_pos, one_pos, continuous_const, fun _ ↦ zero_le_one,
      differentiableOn_const 1, monotoneOn_const, fun _ ↦ rfl, fun r hr ↦ ?_⟩
    rw [phiProd_def, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · simpa only [pow_one] using isSemipositoneF1_witness_pow (k := 1) le_rfl
  · refine ⟨by norm_num, by norm_num, ?_, 1, zero_lt_one, ?_⟩
    · rw [lt_criticalSobolevExp_iff]
      intro hpN
      have hden : 0 < (N : ℝ) - 2 := sub_pos.mpr hpN
      rw [lt_div_iff₀ hden]
      have hN_pos : (0 : ℝ) < N := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
      have hdiff : (N : ℝ) * 2 - 3 / 2 * ((N : ℝ) - 2) = (N : ℝ) / 2 + 3 := by ring
      have hpos : 0 < (N : ℝ) / 2 + 3 := add_pos (div_pos hN_pos zero_lt_two) (by norm_num)
      exact sub_pos.mp (hdiff.symm ▸ hpos)
    · have hexp : (3 / 2 : ℝ) = (1 : ℕ) + 1 / 2 := by norm_num
      simpa only [hexp, pow_one] using tendsto_witness_pow (k := 1)

/-- Joint intended-domain non-vacuity witness for a genuinely nonlinear (`p = 3`) weight in every
dimension `N > 1`: `ϕ(s) = |s|` (strictly increasing on `(0, ∞)`), `c₁ = c₂ = 1`, `α = 5 / 2`,
`f(s) = s² * √s - 1`, `u₀ = 1`. -/
theorem exists_joint_hypotheses_nonlinear_witness {N : ℕ} (hN : 1 < N) :
    ∃ (p c₁ c₂ α u₀ : ℝ) (ϕ f : ℝ → ℝ),
      IsPhiWeight p c₁ c₂ ϕ ∧ StrictMonoOn ϕ (Set.Ioi 0) ∧
        IsSemipositoneF1 f u₀ ∧ IsSuperlinearF2 N p α f := by
  have hstrict : StrictMonoOn (fun s : ℝ ↦ |s|) (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only
    rwa [abs_of_pos ha, abs_of_pos hb]
  refine ⟨3, 1, 1, 5 / 2, 1, fun s ↦ |s|, fun s ↦ s ^ 2 * Real.sqrt s - 1, ?_, hstrict, ?_, ?_⟩
  · refine ⟨by norm_num, one_pos, one_pos, continuous_abs, abs_nonneg, ?_, hstrict.monotoneOn,
      abs_neg, fun r hr ↦ ?_⟩
    · intro x hx
      rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
      · have hd : HasDerivAt (fun s : ℝ ↦ |s|) (-1) x := by
          have hIio : Set.Iio (0 : ℝ) ∈ nhds x := isOpen_Iio.mem_nhds hx_neg
          exact (hasDerivAt_neg x).congr_of_eventuallyEq
            (Filter.eventually_of_mem hIio fun y hy ↦ abs_of_neg hy)
        exact hd.differentiableAt.differentiableWithinAt
      · have hd : HasDerivAt (fun s : ℝ ↦ |s|) 1 x := by
          have hIoi : Set.Ioi (0 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx_pos
          exact (hasDerivAt_id x).congr_of_eventuallyEq
            (Filter.eventually_of_mem hIoi fun y hy ↦ abs_of_pos hy)
        exact hd.differentiableAt.differentiableWithinAt
    · rw [phiProd_def, abs_of_nonneg hr, one_mul, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, sq]
      exact ⟨le_rfl, le_rfl⟩
  · exact isSemipositoneF1_witness_pow (k := 2) (by decide)
  · refine ⟨by norm_num, by norm_num, ?_, 1, zero_lt_one, ?_⟩
    · rw [lt_criticalSobolevExp_iff]
      intro hpN
      have hden : 0 < (N : ℝ) - 3 := sub_pos.mpr hpN
      rw [lt_div_iff₀ hden]
      have hN_pos : (0 : ℝ) < N := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
      have hdiff : (N : ℝ) * 3 - 5 / 2 * ((N : ℝ) - 3) = (N : ℝ) / 2 + 15 / 2 := by ring
      have hpos : 0 < (N : ℝ) / 2 + 15 / 2 := add_pos (div_pos hN_pos zero_lt_two) (by norm_num)
      exact sub_pos.mp (hdiff.symm ▸ hpos)
    · have hexp : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
      simpa only [hexp] using tendsto_witness_pow (k := 2)

end Papers.arxiv_2508_05930.PhiLaplace
