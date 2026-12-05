module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03554.SpiralExplicitPDE
public import Papers.arxiv_2508_03554.SpiralWitnesses
public import Papers.arxiv_2508_03554.StripUniqueness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Determinant
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Single Prandtl Spiral: Main Uniqueness, Explicit Profile, Self-Similar Flow, and Counterexamples

This module establishes the main results of Sections 1–5 of `Prandtl_conformal_508.tex`
(arXiv:2508.03554v1) under standard Lean axioms:

* **Theorem 1.1**: uniqueness (`singleSpiral_uniqueness`), non-existence
  without the imaginary pressure-matching condition (`singleSpiral_not_exists_of_not_im_cond`),
  converse PDE verification for CKO's single-spiral profile (`ckoSingleVelocity_solves_pde`), and
  identification with `\eqref{form-w}` and `\eqref{eq-phi}` (`singleSpiral_eq_cko`).
* **Proposition 4.1, Remark 4.3, and Section 5**: ODE derivation
  `\eqref{eq-72}`–`\eqref{eq-73}`, strip formulas `\eqref{w-explicit}` and `\eqref{eq-ph}` away
  from the sine poles (`singleStripVel_eq_singleStripVelC`), plus counterexamples at `a = 1`
  (`sin(4πa²/(1+a²)) = 0`) and without `\eqref{vel_match}`.
* **Remark 1.2**: repaired antiholomorphic perturbation invariance and concrete
  holomorphic counterexamples `z ↦ z` and `z ↦ i z` on `ckoSingleVelocity`.
* **Self-similar time-dependent flow (`\eqref{spirala}`–`\eqref{eq-omega-1}`)**: scaling of weak
  divergence-free and Hausdorff `μH[1]` vorticity equations for both `t^μ w(z/t^μ)` and the
  Euler-consistent scaling `t^(μ-1) w(z/t^μ)`, with a counterexample at `t = 2` for the missing
  `-1` exponent in `\eqref{predkosc}`.
* **Intended-domain non-vacuity**: simultaneous instantiation of all hypotheses at `a = 2`.
-/

@[expose] public section

open Asymptotics Complex.HadamardThreeLines Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Complex.HadamardThreeLines TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace ENNReal

namespace Papers.arxiv_2508_03554

noncomputable section

/-! ### Section 4 ODE profile derivation -/

/-- Horizontal ODE profile `k(x) = A₁ sin(2 a x) + A₂ cos(2 a x)` on the conformal strip. -/
def singleStripRealProfile (a A₁ A₂ x : ℝ) : ℝ :=
  A₁ * Real.sin (2 * a * x) + A₂ * Real.cos (2 * a * x)

/-- First derivative of `singleStripRealProfile`. -/
theorem hasDerivAt_singleStripRealProfile (a A₁ A₂ x : ℝ) :
    HasDerivAt (singleStripRealProfile a A₁ A₂)
      (2 * a * (A₁ * Real.cos (2 * a * x) - A₂ * Real.sin (2 * a * x))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * a * y) (2 * a) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a)
  have hsin := (Real.hasDerivAt_sin (2 * a * x)).comp x hlin
  have hcos := (Real.hasDerivAt_cos (2 * a * x)).comp x hlin
  exact ((hsin.const_mul A₁).add (hcos.const_mul A₂)).congr_deriv (by ring)

/-- Second-order linear ODE `k''(x) + 4 a² k(x) = 0` (`\eqref{eq-72}`). -/
theorem secondDeriv_singleStripRealProfile (a A₁ A₂ x : ℝ) :
    deriv (deriv (singleStripRealProfile a A₁ A₂)) x +
      4 * a ^ 2 * singleStripRealProfile a A₁ A₂ x = 0 := by
  have hd1 : deriv (singleStripRealProfile a A₁ A₂) =
      fun y : ℝ ↦ 2 * a * (A₁ * Real.cos (2 * a * y) - A₂ * Real.sin (2 * a * y)) :=
    funext fun y ↦ (hasDerivAt_singleStripRealProfile a A₁ A₂ y).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * a * y) (2 * a) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a)
  have hd2 : HasDerivAt (deriv (singleStripRealProfile a A₁ A₂))
      (-(4 * a ^ 2 * singleStripRealProfile a A₁ A₂ x)) x := by
    rw [hd1]
    have hcos := (Real.hasDerivAt_cos (2 * a * x)).comp x hlin
    have hsin := (Real.hasDerivAt_sin (2 * a * x)).comp x hlin
    exact (((hcos.const_mul A₁).sub (hsin.const_mul A₂)).const_mul (2 * a)).congr_deriv (by
      dsimp [singleStripRealProfile]; ring)
  rw [hd2.deriv, neg_add_cancel]

/-- Boundary values `\eqref{eq-73}` determining `A₁` and `A₂` when `sin(4πa²/(1+a²)) ≠ 0`. -/
theorem singleStripRealProfile_boundary {a μ g : ℝ} (ha : 0 < a)
    (h : singleImagPressureCond a μ g) :
    singleStripRealProfile a (singleCoeffA₁ a g) (singleCoeffA₂ a g) 0 = μ ∧
      singleStripRealProfile a (singleCoeffA₁ a g) (singleCoeffA₂ a g) (-spiralStripWidth a) =
        μ * Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) ∧
      (Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0 →
        singleCoeffA₂ a g = μ ∧ singleCoeffA₁ a g = μ * spiralConstC a) := by
  have hb := singleStripVelNonSing_re_boundary ha h 0
  have h0 : singleStripRealProfile a (singleCoeffA₁ a g) (singleCoeffA₂ a g) 0 =
      (singleStripVelNonSing a g ((0 : ℝ) * Complex.I)).re := by
    simp [singleStripRealProfile]
  have hpt : (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) + (0 : ℝ) * Complex.I) =
      ((-spiralStripWidth a : ℝ) : ℂ) := by
    rw [spiralStripWidth_def]; push_cast; simp; ring
  have hL : singleStripRealProfile a (singleCoeffA₁ a g) (singleCoeffA₂ a g) (-spiralStripWidth a) =
      (singleStripVelNonSing a g (-2 * Real.pi * a / (1 + a ^ 2) + (0 : ℝ) * Complex.I)).re := by
    rw [hpt, singleStripVelNonSing_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [singleStripRealProfile]
  have h_exp : Real.exp (2 * a * (0 - 2 * Real.pi / (1 + a ^ 2))) =
      Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) := by
    congr 1; ring
  refine ⟨?_, ?_, fun hsin ↦ ⟨singleCoeffA₂_eq_mu_of_imCond ha h,
    singleCoeffA₁_eq_mu_mul_C_of_imCond ha hsin h⟩⟩
  · simpa using h0.trans hb.1
  · rw [hL, hb.2, h_exp]

/-! ### Theorem 1.1: uniqueness, non-existence, and CKO formula -/

private lemma pointwise_decay_of_uniform {a : ℝ} {w W : ℂ → ℂ} {S : Set ℂ}
    (hEq : EqOn W (stripTransformVel a w) S)
    (hunif : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ S, z.im ≤ Y → ‖stripTransformVel a w z‖ < ε)
    (hS : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ S) :
    ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ W ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
  intro x hx1 hx2
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Y, hY⟩ := hunif ε hε
  rw [Filter.eventually_atBot]
  refine ⟨Y, fun y hy ↦ ?_⟩
  have hmem := hS x hx1 hx2 y
  rw [dist_zero_right, hEq hmem]
  exact hY _ hmem (by simpa using hy)

/-- Strip-frame uniqueness for Theorem 1.1: if `w₁, w₂` solve the single-spiral weak divergence,
weak curl, one-sided limit, velocity-matching, and `O(|z|)` origin decay conditions, then their
conformal strip transforms coincide on `singleStrip a`. -/
theorem singleStripVel_unique {a μ g : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ → ℂ}
    (hdiv₁ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₁)
    (hdiv₂ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₂)
    (hcurl₁ : IsWeakSingleSpiralCurl a g w₁)
    (hcurl₂ : IsWeakSingleSpiralCurl a g w₂)
    (hlim₁ : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w₁)
    (hlim₂ : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w₂)
    (hvel₁ : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w₁)
    (hvel₂ : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w₂)
    (hbigO₁ : w₁ =O[𝓝[singleSpiralComplement a] 0] id)
    (hbigO₂ : w₂ =O[𝓝[singleSpiralComplement a] 0] id) :
    EqOn (stripTransformVel a w₁) (stripTransformVel a w₂) (singleStrip a) := by
  obtain ⟨W₁, hW₁_c, hW₁_eq, hW₁_h, hW₁_b⟩ :=
    single_strip_boundary_eqs_of_weak ha hdiv₁ hcurl₁ hlim₁ hvel₁
  obtain ⟨W₂, hW₂_c, hW₂_eq, hW₂_h, hW₂_b⟩ :=
    single_strip_boundary_eqs_of_weak ha hdiv₂ hcurl₂ hlim₂ hvel₂
  have hcl : closure (singleStrip a) = verticalClosedStrip (-spiralStripWidth a) 0 :=
    closure_singleStrip ha
  rw [hcl] at hW₁_c hW₂_c
  have hd₁ := pointwise_decay_of_uniform hW₁_eq (uniform_decay_stripTransformVel_single ha hbigO₁).2
    fun x hx1 hx2 y ↦ by rw [mem_singleStrip_iff]; simpa using And.intro hx1 hx2
  have hd₂ := pointwise_decay_of_uniform hW₂_eq (uniform_decay_stripTransformVel_single ha hbigO₂).2
    fun x hx1 hx2 y ↦ by rw [mem_singleStrip_iff]; simpa using And.intro hx1 hx2
  have huniq := singleStrip_antiholomorphic_unique ha hW₁_h hW₂_h hW₁_c hW₂_c
    (fun y ↦ ⟨(hW₁_b y).1, (hW₁_b y).2.1⟩) (fun y ↦ ⟨(hW₂_b y).1, (hW₂_b y).2.1⟩)
    (fun y ↦ (hW₁_b y).2.2) (fun y ↦ (hW₂_b y).2.2) hd₁ hd₂
  intro ζ hζ
  rw [← hW₁_eq hζ, ← hW₂_eq hζ]
  exact huniq hζ

/-- **Theorem 1.1 uniqueness**: any two weakly divergence-free velocity fields
`w₁, w₂` on `ℂ` with `curl w = γ dμH[1]|_{singleSpiral a}`, continuous on `singleSpiralComplement a`
with one-sided limits on `singleSpiral a`, satisfying velocity matching `\eqref{vel_match}` and
origin decay `O(|z|)`, coincide on `singleSpiralComplement a`. -/
theorem singleSpiral_uniqueness {a μ g : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ → ℂ}
    (hdiv₁ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₁)
    (hdiv₂ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₂)
    (hcurl₁ : IsWeakSingleSpiralCurl a g w₁)
    (hcurl₂ : IsWeakSingleSpiralCurl a g w₂)
    (hlim₁ : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w₁)
    (hlim₂ : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w₂)
    (hvel₁ : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w₁)
    (hvel₂ : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w₂)
    (hbigO₁ : w₁ =O[𝓝[singleSpiralComplement a] 0] id)
    (hbigO₂ : w₂ =O[𝓝[singleSpiralComplement a] 0] id) :
    EqOn w₁ w₂ (singleSpiralComplement a) := by
  have hstrip := singleStripVel_unique ha hdiv₁ hdiv₂ hcurl₁ hcurl₂ hlim₁ hlim₂ hvel₁ hvel₂
    hbigO₁ hbigO₂
  intro z hz
  have hmem : spiralToStripMap a z ∈ singleStrip a := spiralToStripMap_mem_singleStrip ha hz
  have heq := hstrip hmem
  simp only [stripTransformVel_def, stripToSpiralMap_spiralToStripMap a hz] at heq
  exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a _))
    heq

/-- **Non-existence without pressure matching** (`Prandtl_conformal_508.tex`, line 211): if
`singleImagPressureCond a μ g` fails, no solution to the single-spiral BVP exists. -/
theorem singleSpiral_not_exists_of_not_im_cond {a μ g : ℝ} (ha : 0 < a)
    (hne : ¬ singleImagPressureCond a μ g) :
    ¬ ∃ w : ℂ → ℂ,
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w ∧
      IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w := by
  rintro ⟨w, hdiv, hcurl, hlim, hvel⟩
  obtain ⟨W, hWc, -, hWh, hWb⟩ := single_strip_boundary_eqs_of_weak ha hdiv hcurl hlim hvel
  rw [closure_singleStrip ha] at hWc
  exact hne (im_pressure_eq_of_singleStrip_bvp ha hWh hWc
    (fun y ↦ ⟨(hWb y).1, (hWb y).2.1⟩) (fun y ↦ (hWb y).2.2))

private lemma singleStripVelNonSing_re_period (a g y : ℝ) :
    (singleStripVelNonSing a g (-(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).re =
      (singleStripVelNonSing a g ((y : ℂ) * Complex.I)).re := by
  by_cases ha : a = 0
  · subst ha; simp [singleCoeffA₁_def, singleCoeffA₂_def]
  · have hcomb : singleCoeffA₁ a g * Real.sin (2 * Real.pi * (spiralParamA a).im) +
        singleCoeffA₂ a g * Real.cos (2 * Real.pi * (spiralParamA a).im) =
        singleCoeffA₂ a g * Real.exp (2 * Real.pi * (spiralParamA a).re) := by
      rw [singleCoeffA₁_def, singleCoeffA₂_def]; field_simp [(spiralDenomD_pos_of_ne_zero ha).ne']
      ring
    rw [show -(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I =
        ((-spiralStripWidth a : ℝ) : ℂ) +
          ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      show (y : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I by simp,
      singleStripVelNonSing_re, singleStripVelNonSing_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, Complex.add_im, Complex.mul_im]
    simp only [sub_zero, add_zero, mul_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one,
      spiralStripWidth_def, show 2 * a * -(2 * Real.pi * a / (1 + a ^ 2)) =
        2 * Real.pi * (spiralParamA a).im by rw [spiralParamA_im]; ring, hcomb,
      mul_assoc (singleCoeffA₂ a g), ← Real.exp_add, spiralParamA_re]
    congr 2; ring

/-- Converse PDE verification for CKO's explicit single-spiral velocity profile
`ckoSingleVelocity a g`: for every `a > 0` and `g : ℝ`, it is locally integrable, `O(|z|)` near
`0`, has one-sided spiral limits, normal continuity, tangential jump, and satisfies the weak
divergence-free and weak `μH[1]` spiral curl equations; under `singleImagPressureCond a μ g` (in
particular `singlePressureDiscCond a μ g`), it also satisfies `IsSpiralVelocityMatching a μ`. -/
theorem ckoSingleVelocity_solves_pde {a : ℝ} (ha : 0 < a) (g : ℝ) :
    LocallyIntegrable (ckoSingleVelocity a g) volume ∧
      ckoSingleVelocity a g =O[𝓝[singleSpiralComplement a] 0] id ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a)
        (ckoSingleVelocity a g) ∧
      HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a)
        (ckoSingleVelocity a g) ∧
      HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a)
        (ckoSingleVelocity a g) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (ckoSingleVelocity a g) ∧
      IsWeakSingleSpiralCurl a g (ckoSingleVelocity a g) ∧
      (∀ μ : ℝ, singleImagPressureCond a μ g →
        IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a)
          (ckoSingleVelocity a g)) := by
  let B := singleStripVelNonSing a g
  have hB_holo : Differentiable ℂ (starRingEnd ℂ ∘ B) :=
    differentiable_conj_singleStripVelNonSing a g
  have hB_cont : Continuous B :=
    (Complex.continuous_conj.comp hB_holo.continuous).congr fun _ ↦ Complex.conj_conj _
  have hB_eq : EqOn B (stripTransformVel a (ckoSingleVelocity a g)) (singleStrip a) := fun ζ hζ ↦ by
    rw [stripTransformVel_def, ckoSingleVelocity_stripToSpiralMap_mul_conj_deriv a g hζ]
  obtain ⟨C, hC, hBle⟩ := singleStripVelNonSing_decay_uniform a g
  have hpde := converse_single_spiral_pde (g := g) ha hB_cont.continuousOn
    hB_holo.differentiableOn hB_eq ⟨C, hC, fun x _ y ↦ hBle x y⟩ fun y ↦ by
      refine ⟨singleStripVelNonSing_re_period a g y, ?_⟩
      have hpt : -(spiralStripWidth a : ℂ) +
          ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I =
          -2 * Real.pi * a / (1 + a ^ 2) + (y + 2 * Real.pi / (1 + a ^ 2)) * Complex.I := by
        rw [spiralStripWidth_def]; push_cast; ring
      rw [hpt]
      exact singleStripVelNonSing_im_jump a g y
  have hnorm := hasSpiralNormalContinuity_of_weak_single ha hpde.2.2.2.1 hpde.2.2.2.2 hpde.2.2.1
  have htan := hasSpiralTangentialJump_of_weak_single ha hpde.2.2.2.1 hpde.2.2.2.2 hpde.2.2.1
  refine ⟨hpde.1, hpde.2.1, hpde.2.2.1, hnorm, htan, hpde.2.2.2.1, hpde.2.2.2.2, fun μ him ↦ ?_⟩
  exact converse_single_spiral_velocity_matching ha hB_cont.continuousOn hB_eq hnorm
    fun y ↦ (singleStripVelNonSing_re_boundary ha him y).1

/-- **Theorem 1.1 identification (`\eqref{form-w}`, `\eqref{eq-phi}`)**:
any solution `w` satisfying `singleImagPressureCond a μ g` agrees with `ckoSingleVelocity a g` on
`singleSpiralComplement a`, its strip transform agrees with `singleStripVelNonSing a g` on
`singleStrip a`, and `(w z)* = Φ'(z)` for `Φ = ckoSinglePotential a g`. -/
theorem singleSpiral_eq_cko {a μ g : ℝ} (ha : 0 < a)
    (hIm : singleImagPressureCond a μ g) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hvel : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w)
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id) :
    EqOn w (ckoSingleVelocity a g) (singleSpiralComplement a) ∧
      EqOn (stripTransformVel a w) (singleStripVelNonSing a g) (singleStrip a) ∧
      (∀ z ∈ singleSpiralComplement a,
        HasDerivAt (ckoSinglePotential a g) (starRingEnd ℂ (w z)) z) := by
  have hcko := ckoSingleVelocity_solves_pde ha g
  have hw_eq := singleSpiral_uniqueness ha hdiv hcko.2.2.2.2.2.1 hcurl hcko.2.2.2.2.2.2.1
    hlim hcko.2.2.1 hvel (hcko.2.2.2.2.2.2.2 μ hIm) hbigO hcko.2.1
  refine ⟨hw_eq, fun ζ hζ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [stripTransformVel_def, hw_eq (stripToSpiralMap_mem_singleSpiralComplement ha hζ)]
    exact ckoSingleVelocity_stripToSpiralMap_mul_conj_deriv a g hζ
  · rw [hw_eq hz]
    exact hasDerivAt_ckoSinglePotential ha g hz

/-- Corollary of `singleSpiral_eq_cko` under the full complex pressure-matching condition
`singlePressureDiscCond a μ g` (`\eqref{eq-40}`). -/
theorem singleSpiral_eq_cko_of_discCond {a μ g : ℝ} (ha : 0 < a)
    (hdisc : singlePressureDiscCond a μ g) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hvel : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w)
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id) :
    EqOn w (ckoSingleVelocity a g) (singleSpiralComplement a) ∧
      EqOn (stripTransformVel a w) (singleStripVelNonSing a g) (singleStrip a) ∧
      (∀ z ∈ singleSpiralComplement a,
        HasDerivAt (ckoSinglePotential a g) (starRingEnd ℂ (w z)) z) :=
  singleSpiral_eq_cko ha (hdisc.im_eq ha) hdiv hcurl hlim hvel hbigO

/-! ### Proposition 4.1, Remark 4.3, and Section 5 -/

/-- **Proposition 4.1 (`\label{wpasie}`, repaired)**: under `0 < a`, non-vanishing of
`sin(4πa²/(1+a²))`, `singlePressureDiscCond a μ g`, and the velocity-matching condition
`\eqref{vel_match}`, the strip transform of `w` coincides with `singleStripVelC a μ`
(`\eqref{w-explicit}`) and `singleStripPotential a g` coincides with `singleStripPotentialC a μ`
(`\eqref{eq-ph}`). -/
theorem singleStripVel_eq_singleStripVelC {a μ g : ℝ} (ha : 0 < a)
    (hsin : Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0)
    (hdisc : singlePressureDiscCond a μ g) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hvel : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w)
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id) :
    EqOn (stripTransformVel a w) (singleStripVelC a μ) (singleStrip a) ∧
      EqOn (singleStripPotential a g) (singleStripPotentialC a μ) (singleStrip a) ∧
      (∀ ζ ∈ singleStrip a,
        stripAuxH a (singleStripVelC a μ) ζ = explicitAuxH a μ ζ) := by
  have hcko := singleSpiral_eq_cko_of_discCond ha hdisc hdiv hcurl hlim hvel hbigO
  refine ⟨fun ζ hζ ↦ ?_, fun ζ _ ↦ singleStripPotential_eq_singleStripPotentialC ha hsin
      (hdisc.im_eq ha) ζ, fun ζ _ ↦ ?_⟩
  · rw [hcko.2.1 hζ, singleStripVelNonSing_eq_singleStripVelC ha hsin (hdisc.im_eq ha) ζ]
  · rw [stripAuxH_def, stripReflectPlus_def]
    have hpt : -(starRingEnd ℂ) ζ - (spiralStripWidth a : ℂ) +
        (2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I =
        -(starRingEnd ℂ) ζ - 2 * Real.pi * a / (1 + a ^ 2) +
          2 * Real.pi / (1 + a ^ 2) * Complex.I := by
      rw [spiralStripWidth_def]; push_cast; ring
    rw [hpt]
    exact singleStripVelC_reflection_eq_explicitAuxH hsin ζ

/-! ### Errata counterexamples for Proposition 4.1 and Remark 1.2 -/

/-- **Erratum counterexample (Prop. 4.1 pole at `a = 1`)**: at `a = 1`, `μ = 0`, `g = tanh π`,
`singlePressureDiscCond 1 0 (tanh π)` holds and `ckoSingleVelocity 1 (tanh π)` solves every PDE
and velocity-matching hypothesis, yet `sin(4π * 1² / (1 + 1²)) = 0` and `singleStripVelC 1 0`
vanishes identically while `stripTransformVel 1 w` is strictly nonzero on `singleStrip 1`. -/
theorem singleSpiral_prop4_1_a_one_counterexample :
    let g : ℝ := Real.tanh Real.pi
    let w : ℂ → ℂ := ckoSingleVelocity 1 g
    let ζ₀ : ℂ := -((spiralStripWidth 1 / 2 : ℝ) : ℂ)
    ζ₀ ∈ singleStrip 1 ∧
      g ≠ 0 ∧
      singlePressureDiscCond 1 0 g ∧
      Real.sin (4 * Real.pi * 1 ^ 2 / (1 + 1 ^ 2)) = 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl 1 g w ∧
      HasSpiralOneSidedLimits 1 (singleSpiralComplement 1) (singleSpiral 1) w ∧
      IsSpiralVelocityMatching 1 0 (singleSpiralComplement 1) (singleSpiral 1) w ∧
      w =O[𝓝[singleSpiralComplement 1] 0] id ∧
      stripTransformVel 1 w ζ₀ ≠ singleStripVelC 1 0 ζ₀ := by
  intro g w ζ₀
  obtain ⟨h1, hg_ne, hdisc, him, hsin, hvel0, hC0⟩ := singleSpiral_witness_a_one
  have hcko := ckoSingleVelocity_solves_pde h1 g
  have hWpos : 0 < spiralStripWidth 1 := spiralStripWidth_pos h1
  have hζ₀_mem : ζ₀ ∈ singleStrip 1 := by
    rw [mem_singleStrip_iff]; simpa [ζ₀] using hWpos
  have hC_zero : singleStripVelC 1 0 ζ₀ = 0 := by apply Complex.ext <;> simp
  have hnorm_pos : 0 < ‖singleStripVelNonSing 1 g ζ₀‖ := by
    have hns0 : singleStripVelNonSing 1 g 0 ≠ 0 := hvel0
    have hnorm0 : 0 < ‖singleStripVelNonSing 1 g 0‖ := norm_pos_iff.mpr hns0
    rw [norm_singleStripVelNonSing] at hnorm0 ⊢
    have hsqrt : 0 < Real.sqrt (singleCoeffA₁ 1 g ^ 2 + singleCoeffA₂ 1 g ^ 2) := by
      simpa using hnorm0
    exact mul_pos hsqrt (Real.exp_pos _)
  have hst_ne : stripTransformVel 1 w ζ₀ ≠ singleStripVelC 1 0 ζ₀ := by
    rw [hC_zero, stripTransformVel_def,
      ckoSingleVelocity_stripToSpiralMap_mul_conj_deriv 1 g hζ₀_mem]
    exact norm_pos_iff.mp hnorm_pos
  exact ⟨hζ₀_mem, hg_ne, hdisc, hsin, hcko.2.2.2.2.2.1, hcko.2.2.2.2.2.2.1, hcko.2.2.1,
    hcko.2.2.2.2.2.2.2 0 him, hcko.2.1, hst_ne⟩

/-- **Erratum counterexample (Prop. 4.1 missing `\eqref{vel_match}`)**: at `a = 2`,
`μ = singleWitnessTwoMu`, `g = singleWitnessTwoG`, adding `F = starRingEnd ℂ` (`F 0 = 0`) to
`ckoSingleVelocity 2 g` preserves weak divergence-free, weak single-spiral curl, one-sided limits,
normal continuity, tangential jump, `O(|z|)` decay, and `singlePressureDiscCond 2 μ g` (with
`sin(16π/5) ≠ 0`), while violating `\eqref{w-explicit}` and `\eqref{form-w}`. -/
theorem singleSpiral_prop4_1_missing_vel_match_counterexample :
    let a : ℝ := 2
    let μ : ℝ := singleWitnessTwoMu
    let g : ℝ := singleWitnessTwoG
    let w : ℂ → ℂ := ckoSingleVelocity a g + starRingEnd ℂ
    let ζ₀ : ℂ := -((spiralStripWidth a / 2 : ℝ) : ℂ)
    let z₀ : ℂ := stripToSpiralMap a ζ₀
    ζ₀ ∈ singleStrip a ∧
      z₀ ∈ singleSpiralComplement a ∧
      singlePressureDiscCond a μ g ∧
      Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w ∧
      HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a) w ∧
      HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a) w ∧
      w =O[𝓝[singleSpiralComplement a] 0] id ∧
      stripTransformVel a w ζ₀ ≠ singleStripVelC a μ ζ₀ ∧
      w z₀ ≠ ckoSingleVelocity a g z₀ := by
  intro a μ g w ζ₀ z₀
  obtain ⟨ha, _, _, hdisc, him, hsin⟩ := singleSpiral_witness_a_two
  have hcko := ckoSingleVelocity_solves_pde ha g
  have hF := differentiable_conj_starRingEnd_and_map_zero
  have hpert := antiholomorphic_add_preserves_single_spiral ha hcko.2.2.2.2.2.1
    hcko.2.2.2.2.2.2.1 hcko.2.2.1 hcko.2.1 hF.1 hF.2
  have hζ₀_mem : ζ₀ ∈ singleStrip a := by
    rw [mem_singleStrip_iff]; simpa [ζ₀] using spiralStripWidth_pos ha
  have hz₀_mem : z₀ ∈ singleSpiralComplement a :=
    stripToSpiralMap_mem_singleSpiralComplement ha hζ₀_mem
  have hz₀_ne : z₀ ≠ 0 := hz₀_mem.1
  have hconj_ne : (starRingEnd ℂ : ℂ → ℂ) z₀ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne
  have hd_ne : starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a ζ₀)
  have hst_ne : stripTransformVel a w ζ₀ ≠ singleStripVelC a μ ζ₀ := by
    dsimp [w]
    rw [stripTransformVel_def, Pi.add_apply, add_mul,
      ckoSingleVelocity_stripToSpiralMap_mul_conj_deriv a g hζ₀_mem,
      singleStripVelNonSing_eq_singleStripVelC ha hsin him ζ₀]
    intro heq
    exact mul_ne_zero hconj_ne hd_ne (add_eq_left.mp heq)
  have hw_ne : w z₀ ≠ ckoSingleVelocity a g z₀ := fun heq ↦ hconj_ne (add_eq_left.mp heq)
  exact ⟨hζ₀_mem, hz₀_mem, hdisc, hsin, hpert.1, hpert.2.1, hpert.2.2.1, hpert.2.2.2.1,
    hpert.2.2.2.2.1, hpert.2.2.2.2.2, hst_ne, hw_ne⟩

/-- **Remark 1.2 (`\label{poglowne}`, repaired)**: adding any entire antiholomorphic field `F`
with `F 0 = 0` preserves weak divergence-freeness, weak curl, one-sided limits, normal continuity,
tangential jump, and `O(|z|)` decay, as witnessed non-trivially by `F = starRingEnd ℂ`. -/
theorem singleSpiral_remark1_2_repaired {a g : ℝ} (ha : 0 < a) {w F : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id)
    (hF : Differentiable ℂ (starRingEnd ℂ ∘ F)) (hF0 : F 0 = 0) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + F) ∧
      IsWeakSingleSpiralCurl a g (w + F) ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      (w + F) =O[𝓝[singleSpiralComplement a] 0] id :=
  antiholomorphic_add_preserves_single_spiral ha hdiv hcurl hlim hbigO hF hF0

/-- **Erratum counterexamples for Remark 1.2**: evaluated on the genuine
single-spiral solution `w = ckoSingleVelocity 2 singleWitnessTwoG`, the holomorphic field `z ↦ z`
breaks weak divergence-freeness and the divergence-free holomorphic field `z ↦ i z` breaks
`curl (w + f) = γ dμH[1]|_Σ`. -/
theorem singleSpiral_remark1_2_holomorphic_counterexamples :
    let a : ℝ := 2
    let g : ℝ := singleWitnessTwoG
    let w : ℂ → ℂ := ckoSingleVelocity a g
    (0 < a ∧ g ≠ 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w ∧
      w =O[𝓝[singleSpiralComplement a] 0] id) ∧
    (Differentiable ℂ (id : ℂ → ℂ) ∧ (id : ℂ → ℂ) 0 = 0 ∧
      ¬ TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + id)) ∧
    (Differentiable ℂ (fun z : ℂ ↦ Complex.I * z) ∧ (fun z : ℂ ↦ Complex.I * z) 0 = 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (fun z : ℂ ↦ Complex.I * z) ∧
      ¬ IsWeakSingleSpiralCurl a g (fun z ↦ w z + Complex.I * z)) := by
  intro a g w
  obtain ⟨ha, _, hg_pos, _, _, _⟩ := singleSpiral_witness_a_two
  have hcko := ckoSingleVelocity_solves_pde ha g
  exact ⟨⟨ha, hg_pos.ne', hcko.2.2.2.2.2.1, hcko.2.2.2.2.2.2.1, hcko.2.2.1, hcko.2.1⟩,
    ⟨not_isWeakDivergenceFreeOn_add_id.1, not_isWeakDivergenceFreeOn_add_id.2.1,
      not_isWeakDivergenceFreeOn_add_id.2.2 hcko.2.2.2.2.2.1⟩,
    ⟨isWeakDivergenceFreeOn_I_mul_id.1, isWeakDivergenceFreeOn_I_mul_id.2.1,
      isWeakDivergenceFreeOn_I_mul_id.2.2,
      not_isWeakSingleSpiralCurl_add_I_mul_id hcko.2.2.2.2.2.2.1⟩⟩

/-! ### Section 1 time-dependent self-similar flow scaling -/

/-- Euler-consistent self-similar planar velocity field `v(z, t) = t ^ (μ - 1) * w(z / t ^ μ)`. -/
def selfSimilarEulerVelocity (μ : ℝ) (w : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (t ^ (μ - 1) : ℝ) * w (z / (t ^ μ : ℝ))

/-- Definitional unfolding of `selfSimilarEulerVelocity`. -/
theorem selfSimilarEulerVelocity_def (μ : ℝ) (w : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    selfSimilarEulerVelocity μ w t z = (t ^ (μ - 1) : ℝ) * w (z / (t ^ μ : ℝ)) := rfl

/-- Time-dependent vortex-sheet vorticity density `\eqref{gestosc2bb}` on `Σ(t)`:
`γ(t, z) = t ^ (μ - 1) * (2 a g / √(1 + a²)) * ‖z / t ^ μ‖`. -/
def selfSimilarVorticityDensity (a μ g t : ℝ) (z : ℂ) : ℝ :=
  t ^ (μ - 1) * spiralVorticityDensity a g (z / (t ^ μ : ℝ))

/-- Evaluation of `selfSimilarVorticityDensity` on `selfSimilarSpiralCurve a μ 0 t θ` recovers
`\eqref{gestosc2bb}` and equals `∂_θ Γ / |∂_θ Z|`. -/
theorem selfSimilarVorticityDensity_selfSimilarSpiralCurve {t : ℝ} (ht : 0 < t)
    (a μ g θ : ℝ) :
    selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ) =
      2 * a * g * t ^ (μ - 1) / Real.sqrt (1 + a ^ 2) * Real.exp (a * θ) ∧
      selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ) =
        deriv (selfSimilarCirculation a μ g t 0) θ /
          ‖deriv (selfSimilarSpiralCurve a μ 0 t) θ‖ := by
  have hts : ((t ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht μ).ne'
  have heq : selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ) =
      2 * a * g * t ^ (μ - 1) / Real.sqrt (1 + a ^ 2) * Real.exp (a * θ) := by
    rw [selfSimilarVorticityDensity, selfSimilarSpiralCurve_def, mul_div_cancel_left₀ _ hts,
      spiralVorticityDensity_spiralCurve, sub_zero]
    ring
  refine ⟨heq, heq.trans ?_⟩
  simpa [sub_zero] using (deriv_selfSimilarCirculation_div_norm_deriv ht a μ g 0 θ).symm

/-- Injectivity of `selfSimilarSpiralCurve a μ 0 t` for `a ≠ 0` and `0 < t`. -/
theorem selfSimilarSpiralCurve_injective {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (μ : ℝ) :
    Function.Injective (selfSimilarSpiralCurve a μ 0 t) := fun θ₁ θ₂ h ↦ by
  have hts : ((t ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht μ).ne'
  exact spiralCurve_injective ha 0 (mul_left_cancel₀ hts h)

/-- Arc-length integral formula for one-dimensional Hausdorff measure `μH[1]` along the
time-dependent spiral `Σ(t) = Set.range (selfSimilarSpiralCurve a μ 0 t)`. -/
theorem setIntegral_selfSimilarSpiralCurve_hausdorffMeasure {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (μ : ℝ) (F : ℂ → ℝ) :
    ∫ z in Set.range (selfSimilarSpiralCurve a μ 0 t), F z ∂μH[1] =
      ∫ θ : ℝ, F (selfSimilarSpiralCurve a μ 0 t θ) *
        ‖deriv (selfSimilarSpiralCurve a μ 0 t) θ‖ ∂volume := by
  set γ := selfSimilarSpiralCurve a μ 0 t
  have hcont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ).continuousAt
  have hcont_d : Continuous (deriv γ) := by
    rw [show deriv γ = fun θ : ℝ ↦ (t ^ μ : ℝ) * (((a : ℂ) + Complex.I) * spiralCurve a 0 θ) from
      funext fun θ ↦ (hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ).deriv]
    exact continuous_const.mul (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_spiralCurve a 0 θ).continuousAt))
  have hemb : MeasurableEmbedding γ :=
    hcont.measurableEmbedding (selfSimilarSpiralCurve_injective ha.ne' ht μ)
  set μ_arc : Measure ℝ := volume.withDensity (fun θ ↦ ‖deriv γ θ‖ₑ)
  have heq : μ_arc = (μH[1] : Measure ℂ).comap γ := by
    refine μ_arc.ext_of_Icc' ((μH[1] : Measure ℂ).comap γ) (fun c d _ ↦ ?_) (fun c d hcd ↦ ?_)
    · rw [withDensity_apply _ measurableSet_Icc]
      exact (hcont_d.integrableOn_Icc (μ := volume)).hasFiniteIntegral.ne
    · have hac : AbsolutelyContinuousOnInterval γ c d :=
        hcont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          countable_empty
          (fun θ _ ↦ by
            rw [show deriv γ θ = (t ^ μ : ℝ) * (((a : ℂ) + Complex.I) * spiralCurve a 0 θ) from
              (hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ).deriv]
            exact hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ)
          (hcont_d.intervalIntegrable c d)
      calc μ_arc (Icc c d)
          = ∫⁻ θ in Ioc c d, ‖deriv γ θ‖ₑ ∂volume := by
            rw [withDensity_apply _ measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
        _ = eVariationOn γ (Set.uIcc c d) := by
            rw [hac.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hcd]
        _ = ((μH[1] : Measure ℂ).comap γ) (Icc c d) := by
            rw [uIcc_of_le hcd, hcont.continuousOn.eVariationOn_eq_hausdorffMeasure_image
              (selfSimilarSpiralCurve_injective ha.ne' ht μ).injOn, ← hemb.comap_apply]
  rw [← hemb.map_comap, ← heq, hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul hcont_d.eNorm.measurable
      (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [toReal_eNorm, smul_eq_mul, mul_comm]

private lemma locallyIntegrable_real_scale {s₁ s₂ : ℝ} (hs : 0 < s₁) {w : ℂ → ℂ}
    (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun z : ℂ ↦ (s₂ : ℝ) * w (z / (s₁ : ℝ))) volume := by
  let c : ℂ := ((s₁⁻¹ : ℝ) : ℂ)
  let g_inv : ℂ → ℂ := fun z ↦ c * z
  have hg_cont : Continuous g_inv := continuous_const.mul continuous_id
  have hg_inj : Function.Injective g_inv :=
    mul_right_injective₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hs.ne'))
  let g' : ℂ →L[ℝ] ℂ := ((1 : ℂ →L[ℂ] ℂ).smulRight c).restrictScalars ℝ
  have hdet : |g'.det| ≠ 0 := by
    have hd : g'.det = ‖c‖ ^ 2 := ContinuousLinearMap.det_restrictScalars_smulRight_one c
    rw [hd, abs_of_nonneg (sq_nonneg _)]
    have hc : ‖c‖ = s₁⁻¹ := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hs).le]
    rw [hc]; positivity
  have hg_deriv : ∀ z : ℂ, HasFDerivAt g_inv g' z := fun z ↦
    (((hasDerivAt_id z).const_mul c).congr_deriv (mul_one c)).hasFDerivAt.restrictScalars ℝ
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hw_im : IntegrableOn w (g_inv '' closedBall x 1) volume :=
    hw.integrableOn_isCompact ((isCompact_closedBall x 1).image hg_cont)
  have hpull : IntegrableOn (fun z ↦ |g'.det| • w (g_inv z)) (closedBall x 1) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_closedBall (fun z _ ↦ (hg_deriv z).hasFDerivWithinAt) hg_inj.injOn w).mp hw_im
  have hsmul : IntegrableOn (fun z ↦ (|g'.det|⁻¹ * s₂) • (|g'.det| • w (g_inv z)))
      (closedBall x 1) volume := hpull.smul (|g'.det|⁻¹ * s₂)
  refine hsmul.congr_fun (fun z _ ↦ ?_) measurableSet_closedBall
  dsimp only [g_inv, c]
  rw [← mul_smul, show |g'.det|⁻¹ * s₂ * |g'.det| = s₂ by
    rw [mul_right_comm, inv_mul_cancel₀ hdet, one_mul], Complex.real_smul, div_eq_mul_inv,
    mul_comm z ((s₁ : ℂ)⁻¹), Complex.ofReal_inv]

private lemma integral_grad_real_scale (s₁ s₂ : ℝ) (hs : 0 < s₁) {w : ℂ → ℂ}
    (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (c : ℂ) :
    ∫ z : ℂ, ⟪∇ (φ : ℂ → ℝ) z, c * ((s₂ : ℝ) * w (z / (s₁ : ℝ)))⟫_ℝ ∂volume =
      (s₁ * s₂) * ∫ u : ℂ, ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) ((s₁ : ℂ) * v)) u, c * w u⟫_ℝ ∂volume := by
  let f : ℂ → ℂ := fun u ↦ (s₁ : ℂ) * u
  let f' : ℂ →L[ℝ] ℂ := ((1 : ℂ →L[ℂ] ℂ).smulRight (s₁ : ℂ)).restrictScalars ℝ
  have hf_inj : Function.Injective f := mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hfim : f '' Set.univ = Set.univ := by
    ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨((s₁ : ℂ)⁻¹) * z, trivial, ?_⟩⟩
    dsimp [f]; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]
  have hf_deriv : ∀ u : ℂ, HasFDerivAt f f' u := fun u ↦
    (((hasDerivAt_id u).const_mul (s₁ : ℂ)).congr_deriv (mul_one _)).hasFDerivAt.restrictScalars ℝ
  have hf' : ∀ u ∈ (Set.univ : Set ℂ), HasFDerivWithinAt f f' Set.univ u := fun u _ ↦
    (hf_deriv u).hasFDerivWithinAt
  have hdet : |f'.det| = s₁ ^ 2 := by
    have hd : f'.det = ‖(s₁ : ℂ)‖ ^ 2 :=
      ContinuousLinearMap.det_restrictScalars_smulRight_one (s₁ : ℂ)
    rw [hd, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hf' hf_inj.injOn
    (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * ((s₂ : ℝ) * w (z / (s₁ : ℝ)))⟫_ℝ)
  rw [hfim, setIntegral_univ, setIntegral_univ] at hch
  rw [hch, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hd_φ : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (f u)) (f u) :=
    ((φ.contDiff.of_le (by simp) : ContDiff ℝ 1 (φ : ℂ → ℝ)).differentiable one_ne_zero
      (f u)).hasFDerivAt
  have hgr_ψ : ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) (f v)) u, c * w u⟫_ℝ =
      s₁ * ⟪∇ (φ : ℂ → ℝ) (f u), c * w u⟫_ℝ := by
    have h1 : ∀ (ψ : ℂ → ℝ) (x v : ℂ), ⟪∇ ψ x, v⟫_ℝ = fderiv ℝ ψ x v := fun _ _ _ ↦ by
      simp [gradient]
    rw [h1, h1]
    change (fderiv ℝ ((φ : ℂ → ℝ) ∘ f) u) (c * w u) = _
    rw [(hd_φ.comp u (hf_deriv u)).fderiv, ContinuousLinearMap.comp_apply]
    have hf'_val : f' (c * w u) = s₁ • (c * w u) := by
      change (c * w u) * (s₁ : ℂ) = s₁ • (c * w u)
      rw [Complex.real_smul, mul_comm]
    rw [hf'_val, map_smul, smul_eq_mul]
  have hdiv_u : f u / (s₁ : ℝ) = u := by
    dsimp [f]; rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hscal : c * ((s₂ : ℝ) * w (f u / (s₁ : ℝ))) = s₂ • (c * w u) := by
    rw [hdiv_u, Complex.real_smul]; ring
  change |f'.det| • ⟪∇ (φ : ℂ → ℝ) (f u), c * ((s₂ : ℝ) * w (f u / (s₁ : ℝ)))⟫_ℝ =
    (s₁ * s₂) * ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) (f v)) u, c * w u⟫_ℝ
  rw [hdet, hscal, inner_smul_right, smul_eq_mul, hgr_ψ]
  ring

private lemma scaled_testFunction (s₁ : ℝ) (hs : 0 < s₁) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ (φ : ℂ → ℝ) ((s₁ : ℂ) * u)) ∧
      HasCompactSupport (fun u : ℂ ↦ (φ : ℂ → ℝ) ((s₁ : ℂ) * u)) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ (φ : ℂ → ℝ) ((s₁ : ℂ) * u)) :=
    φ.contDiff.comp (contDiff_const.mul contDiff_id)
  have hcs : HasCompactSupport (fun u : ℂ ↦ (φ : ℂ → ℝ) ((s₁ : ℂ) * u)) :=
    φ.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft₀ (s₁ : ℂ) (Complex.ofReal_ne_zero.mpr hs.ne'))
  exact ⟨hcd, hcs⟩

/-- Both `selfSimilarVelocity` (`\eqref{predkosc}`) and `selfSimilarEulerVelocity` preserve weak
divergence-freeness on `ℂ` for all `t > 0`. -/
theorem selfSimilar_isWeakDivergenceFreeOn {μ t : ℝ} (ht : 0 < t) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (selfSimilarVelocity μ w t) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ)
        (selfSimilarEulerVelocity μ w t) := by
  have hs_pos : 0 < t ^ μ := Real.rpow_pos_of_pos ht μ
  have hgen : ∀ s₂ : ℝ, TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ)
      (fun z ↦ (s₂ : ℝ) * w (z / (t ^ μ : ℝ))) := fun s₂ ↦ by
    refine ⟨locallyIntegrableOn_univ.mpr
      (locallyIntegrable_real_scale hs_pos (locallyIntegrableOn_univ.mp hdiv.1)), fun φ ↦ ?_⟩
    obtain ⟨hcd, hcs⟩ := scaled_testFunction (t ^ μ) hs_pos φ
    let ψ : 𝓓((⊤ : Opens ℂ), ℝ) := TestFunction.mk _ hcd hcs (subset_univ _)
    have heq := integral_grad_real_scale (t ^ μ) s₂ hs_pos (w := w) φ 1
    have hdivψ : ∫ u : ℂ, ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) ((t ^ μ : ℝ) * v)) u, w u⟫_ℝ ∂volume = 0 :=
      hdiv.2 ψ
    simp only [one_mul] at heq
    rw [heq, hdivψ, mul_zero]
  exact ⟨hgen (t ^ μ), hgen (t ^ (μ - 1))⟩

/-- Scaled distributional curl formula for `selfSimilarVelocity` (`v(z, t) = t^μ w(z/t^μ)`):
`∫ ∇ φ · (i v(·, t)) = t * ∫_{Σ(t)} φ γ(t) dμH[1]`. -/
theorem selfSimilarVelocity_isWeakCurl_scaled {a μ g t : ℝ} (ha : 0 < a) (ht : 0 < t) {w : ℂ → ℂ}
    (hcurl : IsWeakSingleSpiralCurl a g w) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    ∫ z : ℂ, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * selfSimilarVelocity μ w t z⟫_ℝ ∂volume =
      t * ∫ z in Set.range (selfSimilarSpiralCurve a μ 0 t),
        (φ : ℂ → ℝ) z * selfSimilarVorticityDensity a μ g t z ∂μH[1] := by
  have hs_pos : 0 < t ^ μ := Real.rpow_pos_of_pos ht μ
  obtain ⟨hcd, hcs⟩ := scaled_testFunction (t ^ μ) hs_pos φ
  let ψ : 𝓓((⊤ : Opens ℂ), ℝ) := TestFunction.mk _ hcd hcs (subset_univ _)
  have hlhs := integral_grad_real_scale (t ^ μ) (t ^ μ) hs_pos (w := w) φ Complex.I
  have hcurlψ : ∫ u : ℂ, ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) ((t ^ μ : ℝ) * v)) u, Complex.I * w u⟫_ℝ
      ∂volume = ∫ z in singleSpiral a,
        (φ : ℂ → ℝ) ((t ^ μ : ℝ) * z) * spiralVorticityDensity a g z ∂μH[1] := hcurl.2 ψ
  simp only [selfSimilarVelocity_def]
  rw [hlhs, hcurlψ, singleSpiral_def, ← spiralCurve_zero a,
    setIntegral_spiralCurve_hausdorffMeasure ha 0,
    setIntegral_selfSimilarSpiralCurve_hausdorffMeasure ha ht μ, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hv := (selfSimilarVorticityDensity_selfSimilarSpiralCurve ht a μ g θ).1
  have hnorm_d : ‖deriv (spiralCurve a 0) θ‖ = Real.sqrt (1 + a ^ 2) * Real.exp (a * θ) := by
    simpa [sub_zero] using norm_deriv_spiralCurve a 0 θ
  rw [hv, selfSimilarSpiralCurve_def, spiralVorticityDensity_spiralCurve,
    deriv_selfSimilarSpiralCurve, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    hnorm_d]
  have hpow : t * (t ^ (μ - 1) * t ^ μ) = t ^ μ * t ^ μ := by
    calc t * (t ^ (μ - 1) * t ^ μ) = (t ^ (1 : ℝ) * t ^ (μ - 1)) * t ^ μ := by simp; ring
      _ = t ^ (1 + (μ - 1)) * t ^ μ := by rw [← Real.rpow_add ht]
      _ = t ^ μ * t ^ μ := by congr 2; ring
  simp only [sub_zero]
  calc (t ^ μ * t ^ μ) * ((φ : ℂ → ℝ) ((t ^ μ : ℝ) * spiralCurve a 0 θ) *
        (2 * a * g / Real.sqrt (1 + a ^ 2) * Real.exp (a * θ)) *
        (Real.sqrt (1 + a ^ 2) * Real.exp (a * θ)))
      = (t * (t ^ (μ - 1) * t ^ μ)) * ((φ : ℂ → ℝ) ((t ^ μ : ℝ) * spiralCurve a 0 θ) *
          (2 * a * g / Real.sqrt (1 + a ^ 2) * Real.exp (a * θ)) *
          (Real.sqrt (1 + a ^ 2) * Real.exp (a * θ))) := by rw [hpow]
    _ = _ := by ring

/-- Exact distributional curl equation `\eqref{eq-omega-1}` for the Euler-consistent scaling
`selfSimilarEulerVelocity μ w t`: `curl v(t) = γ(t) dμH[1]|_{Σ(t)}` with density
`\eqref{gestosc2bb}`. -/
theorem selfSimilarEulerVelocity_isWeakCurl {a μ g t : ℝ} (ha : 0 < a) (ht : 0 < t) {w : ℂ → ℂ}
    (hcurl : IsWeakSingleSpiralCurl a g w) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    ∫ z : ℂ, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * selfSimilarEulerVelocity μ w t z⟫_ℝ ∂volume =
      ∫ z in Set.range (selfSimilarSpiralCurve a μ 0 t),
        (φ : ℂ → ℝ) z * selfSimilarVorticityDensity a μ g t z ∂μH[1] := by
  have hs_pos : 0 < t ^ μ := Real.rpow_pos_of_pos ht μ
  obtain ⟨hcd, hcs⟩ := scaled_testFunction (t ^ μ) hs_pos φ
  let ψ : 𝓓((⊤ : Opens ℂ), ℝ) := TestFunction.mk _ hcd hcs (subset_univ _)
  have hlhs := integral_grad_real_scale (t ^ μ) (t ^ (μ - 1)) hs_pos (w := w) φ Complex.I
  have hcurlψ : ∫ u : ℂ, ⟪∇ (fun v : ℂ ↦ (φ : ℂ → ℝ) ((t ^ μ : ℝ) * v)) u, Complex.I * w u⟫_ℝ
      ∂volume = ∫ z in singleSpiral a,
        (φ : ℂ → ℝ) ((t ^ μ : ℝ) * z) * spiralVorticityDensity a g z ∂μH[1] := hcurl.2 ψ
  simp only [selfSimilarEulerVelocity_def]
  rw [hlhs, hcurlψ, singleSpiral_def, ← spiralCurve_zero a,
    setIntegral_spiralCurve_hausdorffMeasure ha 0,
    setIntegral_selfSimilarSpiralCurve_hausdorffMeasure ha ht μ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hv := (selfSimilarVorticityDensity_selfSimilarSpiralCurve ht a μ g θ).1
  have hnorm_d : ‖deriv (spiralCurve a 0) θ‖ = Real.sqrt (1 + a ^ 2) * Real.exp (a * θ) := by
    simpa [sub_zero] using norm_deriv_spiralCurve a 0 θ
  rw [hv, selfSimilarSpiralCurve_def, spiralVorticityDensity_spiralCurve,
    deriv_selfSimilarSpiralCurve, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    hnorm_d]
  simp only [sub_zero]; ring

/-- Origin `O(|z|)` decay propagates to both `selfSimilarVelocity` and `selfSimilarEulerVelocity`
on the time-dependent complement `R(t) = (t ^ μ) • singleSpiralComplement a`. -/
theorem selfSimilar_isBigO_origin {a μ t : ℝ} (ht : 0 < t) {w : ℂ → ℂ}
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id) :
    let Rt : Set ℂ := ((fun z : ℂ ↦ (t ^ μ : ℝ) * z) '' singleSpiralComplement a)
    selfSimilarVelocity μ w t =O[𝓝[Rt] 0] id ∧
      selfSimilarEulerVelocity μ w t =O[𝓝[Rt] 0] id := by
  intro Rt
  have hs_pos : 0 < t ^ μ := Real.rpow_pos_of_pos ht μ
  have hmap : Tendsto (fun z : ℂ ↦ z / (t ^ μ : ℝ)) (𝓝[Rt] 0)
      (𝓝[singleSpiralComplement a] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [zero_div] using
        ((continuous_id.div_const ((t ^ μ : ℝ) : ℂ)).continuousAt (x := (0 : ℂ))).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rcases hz with ⟨u, hu, rfl⟩
      simpa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')] using hu
  have hcomp := hbigO.comp_tendsto hmap
  have hdiv_O : (fun z : ℂ ↦ w (z / (t ^ μ : ℝ))) =O[𝓝[Rt] 0] id := by
    have hnorm : (fun z : ℂ ↦ id (z / (t ^ μ : ℝ))) =O[𝓝[Rt] 0] id :=
      Asymptotics.IsBigO.of_bound (t ^ μ)⁻¹ (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [id_eq]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_eq_mul_inv, mul_comm])
    exact hcomp.trans hnorm
  exact ⟨(Asymptotics.isBigO_const_mul_self ((t ^ μ : ℝ) : ℂ) _ _).trans hdiv_O,
    (Asymptotics.isBigO_const_mul_self ((t ^ (μ - 1) : ℝ) : ℂ) _ _).trans hdiv_O⟩

/-- **Erratum counterexample (`\eqref{predkosc}` vs `\eqref{eq-omega-1}`, `\eqref{gestosc2bb}`)**:
at `t = 2`, `a = 2`, `μ = singleWitnessTwoMu`, `g = singleWitnessTwoG`, and
`w = ckoSingleVelocity 2 g`, the profile satisfies all single-spiral PDE conditions, yet
`v(z, 2) = 2^μ w(z / 2^μ)` fails `\eqref{eq-omega-1}` with density `\eqref{gestosc2bb}` on a
smooth compactly supported bump test function (off by a factor of `t = 2`), whereas
`selfSimilarEulerVelocity` matches identically. -/
theorem selfSimilarVelocity_eq_omega_1_counterexample :
    let a : ℝ := 2
    let μ : ℝ := singleWitnessTwoMu
    let g : ℝ := singleWitnessTwoG
    let t : ℝ := 2
    let w : ℂ → ℂ := ckoSingleVelocity a g
    (0 < a ∧ 0 < g ∧ 0 < t ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w) ∧
      ∃ φ : 𝓓((⊤ : Opens ℂ), ℝ),
        ∫ z : ℂ, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * selfSimilarVelocity μ w t z⟫_ℝ ∂volume ≠
          ∫ z in Set.range (selfSimilarSpiralCurve a μ 0 t),
            (φ : ℂ → ℝ) z * selfSimilarVorticityDensity a μ g t z ∂μH[1] := by
  intro a μ g t w
  obtain ⟨ha, _, hg_pos, _, _, _⟩ := singleSpiral_witness_a_two
  have hcko := ckoSingleVelocity_solves_pde ha g
  have ht : 0 < t := by norm_num
  set z₀ : ℂ := selfSimilarSpiralCurve a μ 0 t 0
  have hts : 0 < t ^ μ := Real.rpow_pos_of_pos ht μ
  let χ : ContDiffBump z₀ := ⟨t ^ μ / 4, t ^ μ / 2, by positivity, by linarith⟩
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (t ^ μ / 2))
      fun z hz ↦ by
        by_contra hmem
        rw [mem_closedBall, not_le] at hmem
        exact hz (χ.zero_of_le_dist hmem.le)
  let φ : 𝓓((⊤ : Opens ℂ), ℝ) :=
    TestFunction.mk χ (χ.contDiff (n := (⊤ : ℕ∞))) hχ_cs (subset_univ _)
  have hJ_pos : 0 < ∫ z in Set.range (selfSimilarSpiralCurve a μ 0 t),
      (φ : ℂ → ℝ) z * selfSimilarVorticityDensity a μ g t z ∂μH[1] := by
    rw [setIntegral_selfSimilarSpiralCurve_hausdorffMeasure ha ht μ]
    set integrand : ℝ → ℝ := fun θ ↦ (φ : ℂ → ℝ) (selfSimilarSpiralCurve a μ 0 t θ) *
      selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ) *
      ‖deriv (selfSimilarSpiralCurve a μ 0 t) θ‖
    have hcont_c : Continuous (selfSimilarSpiralCurve a μ 0 t) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ).continuousAt
    have hcont_d : Continuous (deriv (selfSimilarSpiralCurve a μ 0 t)) := by
      rw [show deriv (selfSimilarSpiralCurve a μ 0 t) =
          fun θ : ℝ ↦ (t ^ μ : ℝ) * (((a : ℂ) + Complex.I) * spiralCurve a 0 θ) from
        funext fun θ ↦ (hasDerivAt_selfSimilarSpiralCurve a μ 0 t θ).deriv]
      exact continuous_const.mul (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_spiralCurve a 0 θ).continuousAt))
    have hcont_v : Continuous (fun θ : ℝ ↦
        selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ)) := by
      have hv_fun : (fun θ : ℝ ↦
          selfSimilarVorticityDensity a μ g t (selfSimilarSpiralCurve a μ 0 t θ)) =
          fun θ : ℝ ↦ 2 * a * g * t ^ (μ - 1) / Real.sqrt (1 + a ^ 2) * Real.exp (a * θ) :=
        funext fun θ ↦ (selfSimilarVorticityDensity_selfSimilarSpiralCurve ht a μ g θ).1
      rw [hv_fun]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcont_i : Continuous integrand :=
      ((χ.continuous.comp hcont_c).mul hcont_v).mul hcont_d.norm
    have hnn : ∀ θ : ℝ, 0 ≤ integrand θ := fun θ ↦ by
      dsimp [integrand, φ]
      have hv := (selfSimilarVorticityDensity_selfSimilarSpiralCurve ht a μ g θ).1
      rw [hv]
      exact mul_nonneg (mul_nonneg χ.nonneg (by positivity)) (norm_nonneg _)
    have h0_pos : 0 < integrand 0 := by
      dsimp [integrand, φ]
      have hχ1 : χ z₀ = 1 :=
        χ.one_of_mem_closedBall (by simp only [mem_closedBall, dist_self]; positivity)
      have hv0 := (selfSimilarVorticityDensity_selfSimilarSpiralCurve ht a μ g 0).1
      have hd0 : ‖deriv (selfSimilarSpiralCurve a μ 0 t) 0‖ = t ^ μ * Real.sqrt (1 + a ^ 2) := by
        rw [deriv_selfSimilarSpiralCurve, norm_mul, Complex.norm_real, Real.norm_of_nonneg hts.le,
          norm_deriv_spiralCurve]; simp
      change χ z₀ * selfSimilarVorticityDensity a μ g t z₀ *
        ‖deriv (selfSimilarSpiralCurve a μ 0 t) 0‖ > 0
      rw [hχ1, one_mul, hv0, hd0, mul_zero, Real.exp_zero, mul_one]
      have hsqrt_pos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have htp1 : 0 < t ^ (μ - 1) := Real.rpow_pos_of_pos ht (μ - 1)
      positivity
    have hint : Integrable integrand volume := by
      have hz0_norm : ‖z₀‖ = t ^ μ := by
        dsimp [z₀]; rw [selfSimilarSpiralCurve_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hts.le, norm_spiralCurve]; simp
      have hsupp_bd : Function.support integrand ⊆
          Icc (Real.log (1 / 2) / a) (Real.log (3 / 2) / a) := fun θ hθ ↦ by
        have hχ_ne : χ (selfSimilarSpiralCurve a μ 0 t θ) ≠ 0 := by
          intro h0; exact (Function.mem_support.mp hθ) (by simp [integrand, φ, h0])
        have hdist_lt : dist (selfSimilarSpiralCurve a μ 0 t θ) z₀ < t ^ μ / 2 := by
          by_contra hge; exact hχ_ne (χ.zero_of_le_dist (not_lt.mp hge))
        have hnorm_eq : ‖selfSimilarSpiralCurve a μ 0 t θ‖ = t ^ μ * Real.exp (a * θ) := by
          rw [selfSimilarSpiralCurve_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hts.le,
            norm_spiralCurve, sub_zero]
        have hnorm_diff : ‖selfSimilarSpiralCurve a μ 0 t θ - z₀‖ < t ^ μ / 2 := by
          simpa [dist_eq_norm] using hdist_lt
        have hlow_norm : t ^ μ / 2 < t ^ μ * Real.exp (a * θ) := by
          rw [← hnorm_eq, ← hz0_norm]
          linarith [norm_sub_norm_le z₀ (selfSimilarSpiralCurve a μ 0 t θ),
            norm_sub_rev z₀ (selfSimilarSpiralCurve a μ 0 t θ)]
        have hhi_norm : t ^ μ * Real.exp (a * θ) < 3 * t ^ μ / 2 := by
          rw [← hnorm_eq]
          have htri := norm_add_le (selfSimilarSpiralCurve a μ 0 t θ - z₀) z₀
          rw [sub_add_cancel] at htri
          linarith [hz0_norm]
        have hexp_low : 1 / 2 < Real.exp (a * θ) := by nlinarith
        have hexp_hi : Real.exp (a * θ) < 3 / 2 := by nlinarith
        have h1 : Real.log (1 / 2) < a * θ := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hexp_low
          exact Real.exp_lt_exp.mp hexp_low
        have h2 : a * θ < Real.log (3 / 2) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hexp_hi
          exact Real.exp_lt_exp.mp hexp_hi
        exact ⟨(div_le_iff₀ ha).mpr (by linarith), (le_div_iff₀ ha).mpr (by linarith)⟩
      exact hcont_i.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_bd)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuous_iff.mp hcont_i 0 (integrand 0 / 2) (half_pos h0_pos)
    let S : Set ℝ := Icc (-δ / 2) (δ / 2)
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hS_lb : ∀ θ ∈ S, integrand 0 / 2 ≤ integrand θ := fun θ hθ ↦ by
      have hdist : dist θ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball θ hdist)).1]
    have hconst_pos : 0 < ∫ _ in S, integrand 0 / 2 ∂volume := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      have hlen : δ / 2 - -δ / 2 = δ := by ring
      nlinarith [h0_pos, hδ]
    have hset_le : ∫ _ in S, integrand 0 / 2 ∂volume ≤ ∫ θ in S, integrand θ ∂volume :=
      setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        hint.integrableOn hS_meas hS_lb
    have htot_le : ∫ θ in S, integrand θ ∂volume ≤ ∫ θ : ℝ, integrand θ ∂volume :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
    linarith
  refine ⟨⟨ha, hg_pos, ht, hcko.2.2.2.2.2.1, hcko.2.2.2.2.2.2.1⟩, φ, ?_⟩
  rw [selfSimilarVelocity_isWeakCurl_scaled ha ht hcko.2.2.2.2.2.2.1 φ]
  dsimp [t]; linarith

/-! ### Intended-domain non-vacuity witness (`a = 2`) -/

/-- Simultaneous intended-domain non-vacuity witness for Theorem 1.1 (`glowne`) and Proposition 4.1
(`wpasie`) at `a = 2`, `μ = singleWitnessTwoMu > 0`, `g = singleWitnessTwoG > 0`, and
`w = ckoSingleVelocity 2 singleWitnessTwoG`. -/
theorem singleSpiral_intended_domain_witness :
    let a : ℝ := 2
    let μ : ℝ := singleWitnessTwoMu
    let g : ℝ := singleWitnessTwoG
    let w : ℂ → ℂ := ckoSingleVelocity a g
    0 < a ∧ 0 < μ ∧ 0 < g ∧
      singlePressureDiscCond a μ g ∧
      Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) ≠ 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w ∧
      IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w ∧
      w =O[𝓝[singleSpiralComplement a] 0] id ∧
      EqOn (stripTransformVel a w) (singleStripVelC a μ) (singleStrip a) ∧
      EqOn (stripTransformVel a w) (singleStripVelNonSing a g) (singleStrip a) := by
  intro a μ g w
  obtain ⟨ha, hmu_pos, hg_pos, hdisc, him, hsin⟩ := singleSpiral_witness_a_two
  have hcko := ckoSingleVelocity_solves_pde ha g
  have hvel := hcko.2.2.2.2.2.2.2 μ him
  have heqC := singleStripVel_eq_singleStripVelC ha hsin hdisc hcko.2.2.2.2.2.1
    hcko.2.2.2.2.2.2.1 hcko.2.2.1 hvel hcko.2.1
  have heqNS := singleSpiral_eq_cko_of_discCond ha hdisc hcko.2.2.2.2.2.1
    hcko.2.2.2.2.2.2.1 hcko.2.2.1 hvel hcko.2.1
  exact ⟨ha, hmu_pos, hg_pos, hdisc, hsin, hcko.2.2.2.2.2.1, hcko.2.2.2.2.2.2.1, hcko.2.2.1,
    hvel, hcko.2.1, heqC.1, heqNS.2.1⟩

end

end Papers.arxiv_2508_03554
