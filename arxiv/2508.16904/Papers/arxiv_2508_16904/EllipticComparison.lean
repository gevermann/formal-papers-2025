module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_16904.Defs
public import Papers.arxiv_2508_16904.GasDynamics
public import Papers.arxiv_2508_16904.GraphGreen

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Elliptic Comparison Proof of Transonic Shock Uniqueness

Linearized elliptic PDE for the downstream potential difference `ψ(x¹, x²) = φ_b(x¹) - φ⁺(x¹, x²)`,
shock-front comparison and strict antitonicity of `ψ` along the shock curve `S`, vanishing of the
gradient `∇ψ` at critical points of the shock profile `x_s`, automatic local quadratic upper bound
at a critical point of a `C¹` shock curve, and the strong maximum/minimum principle plus Hopf
boundary-point comparison argument proving uniqueness of transonic shock solutions on `[a, b] × S¹`.
-/

public section

namespace Papers.arxiv_2508_16904

open Filter MeasureTheory Metric Set Topology

/-! ### Part 1: Linearized elliptic operator and algebraic identity -/

/-- Principal longitudinal coefficient `A₁₁ = n(x¹)² (c²(φ_b'(x¹)²) - φ_b'(x¹)²)` of the
linearized potential flow operator. -/
noncomputable def ellipticA11 (γ c₀ : ℝ) (n φ_b : ℝ → ℝ) (x : E2) : ℝ :=
  (n (x 0)) ^ 2 * (sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2) - (deriv φ_b (x 0)) ^ 2)

/-- Principal angular coefficient `A₂₂ = c²(φ_b'(x¹)²)` of the linearized potential flow
operator. -/
noncomputable def ellipticA22 (γ c₀ : ℝ) (φ_b : ℝ → ℝ) (x : E2) : ℝ :=
  sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2)

/-- First-order longitudinal drift coefficient `B₁` of the linearized potential flow operator
for `ψ(x) = φ_b(x¹) - φp(x)`. -/
noncomputable def ellipticB1 (γ c₀ : ℝ) (n φ_b : ℝ → ℝ) (φp : E2 → ℝ) (x : E2) : ℝ :=
  (-((γ + 1) / 2)) * (n (x 0)) ^ 2 * (deriv φ_b (x 0) + partial1 φp x) * partial11 φp x
    - (γ - 1) / 2 * (deriv φ_b (x 0) + partial1 φp x) * partial22 φp x
    + n (x 0) * deriv n (x 0) *
        (sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2)
          - (γ - 1) / 2 * partial1 φp x * (deriv φ_b (x 0) + partial1 φp x))

/-- First-order angular drift coefficient `B₂` of the linearized potential flow operator
for `ψ(x) = φ_b(x¹) - φp(x)`. -/
noncomputable def ellipticB2 (γ _c₀ : ℝ) (n _φ_b : ℝ → ℝ) (φp : E2 → ℝ) (x : E2) : ℝ :=
  (-((γ - 1) / 2)) * partial2 φp x * partial11 φp x
    - (γ + 1) / 2 * (partial2 φp x / (n (x 0)) ^ 2) * partial22 φp x
    - 2 * partial1 φp x * partial12 φp x
    + deriv n (x 0) / n (x 0) * ((3 - γ) / 2) * partial1 φp x * partial2 φp x

lemma ellipticA11_def (γ c₀ : ℝ) (n φ_b : ℝ → ℝ) (x : E2) :
    ellipticA11 γ c₀ n φ_b x =
      (n (x 0)) ^ 2 * (sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2) - (deriv φ_b (x 0)) ^ 2) := by
  rfl

lemma ellipticA22_def (γ c₀ : ℝ) (φ_b : ℝ → ℝ) (x : E2) :
    ellipticA22 γ c₀ φ_b x = sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2) := by
  rfl

lemma ellipticB1_def (γ c₀ : ℝ) (n φ_b : ℝ → ℝ) (φp : E2 → ℝ) (x : E2) :
    ellipticB1 γ c₀ n φ_b φp x =
      (-((γ + 1) / 2)) * (n (x 0)) ^ 2 * (deriv φ_b (x 0) + partial1 φp x) * partial11 φp x
        - (γ - 1) / 2 * (deriv φ_b (x 0) + partial1 φp x) * partial22 φp x
        + n (x 0) * deriv n (x 0) *
            (sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2)
              - (γ - 1) / 2 * partial1 φp x * (deriv φ_b (x 0) + partial1 φp x)) := by
  rfl

lemma ellipticB2_def (γ c₀ : ℝ) (n φ_b : ℝ → ℝ) (φp : E2 → ℝ) (x : E2) :
    ellipticB2 γ c₀ n φ_b φp x =
      (-((γ - 1) / 2)) * partial2 φp x * partial11 φp x
        - (γ + 1) / 2 * (partial2 φp x / (n (x 0)) ^ 2) * partial22 φp x
        - 2 * partial1 φp x * partial12 φp x
        + deriv n (x 0) / n (x 0) * ((3 - γ) / 2) * partial1 φp x * partial2 φp x := by
  rfl

private lemma partial1_sub {f g : E2 → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial1 (fun z => f z - g z) x = partial1 f x - partial1 g x := by
  rw [partial1_def, partial1_def, partial1_def, fderiv_fun_sub hf hg]; rfl

private lemma partial2_sub {f g : E2 → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial2 (fun z => f z - g z) x = partial2 f x - partial2 g x := by
  rw [partial2_def, partial2_def, partial2_def, fderiv_fun_sub hf hg]; rfl

private lemma contDiffAt_partial1 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (partial1 φ) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
    hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hfun : partial1 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e1 (fderiv ℝ φ z) :=
    funext fun z => partial1_def φ z
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp x h1

private lemma contDiffAt_partial2 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (partial2 φ) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
    hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hfun : partial2 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ φ z) :=
    funext fun z => partial2_def φ z
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ e2).contDiff.contDiffAt.comp x h1

private lemma partial11_sub {f g : E2 → ℝ} {x : E2}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partial11 (fun z => f z - g z) x = partial11 f x - partial11 g x := by
  have hev : ∀ᶠ z in 𝓝 x, partial1 (fun w => f w - g w) z = partial1 f z - partial1 g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact partial1_sub (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [partial11_def, partial11_def, partial11_def, Filter.EventuallyEq.fderiv_eq hev,
    fderiv_fun_sub ((contDiffAt_partial1 hf).differentiableAt (by norm_num))
      ((contDiffAt_partial1 hg).differentiableAt (by norm_num))]
  rfl

private lemma partial22_sub {f g : E2 → ℝ} {x : E2}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partial22 (fun z => f z - g z) x = partial22 f x - partial22 g x := by
  have hev : ∀ᶠ z in 𝓝 x, partial2 (fun w => f w - g w) z = partial2 f z - partial2 g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact partial2_sub (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [partial22_def, partial22_def, partial22_def, Filter.EventuallyEq.fderiv_eq hev,
    fderiv_fun_sub ((contDiffAt_partial2 hf).differentiableAt (by norm_num))
      ((contDiffAt_partial2 hg).differentiableAt (by norm_num))]
  rfl

private lemma mkE2_mem_closedUpstream {a t y : ℝ} {x_s : ℝ → ℝ}
    (h1 : a ≤ t) (h2 : t ≤ x_s y) : mkE2 t y ∈ closedUpstream a x_s := by
  simp only [mem_closedUpstream, mkE2_zero, mkE2_one]; exact ⟨h1, h2⟩

private lemma mkE2_mem_closedDownstream {b t y : ℝ} {x_s : ℝ → ℝ}
    (h1 : x_s y ≤ t) (h2 : t ≤ b) : mkE2 t y ∈ closedDownstream b x_s := by
  simp only [mem_closedDownstream, mkE2_zero, mkE2_one]; exact ⟨h1, h2⟩

private lemma linearized_elliptic_alg {γ c₀ nv nd ub ub' p1 p2 p11 p12 p22 : ℝ} (hnv : nv ≠ 0)
    (hb : (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - ub ^ 2) * ub'
        + (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - 0 ^ 2 / nv ^ 2) * (0 / nv ^ 2)
        - 2 * (ub * 0 * 0) / nv ^ 2
        + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) + 0 ^ 2 / nv ^ 2) * ub = 0)
    (hp : (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p1 ^ 2) * p11
        + (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p2 ^ 2 / nv ^ 2) * (p22 / nv ^ 2)
        - 2 * (p1 * p2 * p12) / nv ^ 2
        + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) + p2 ^ 2 / nv ^ 2) * p1 =
          0) :
    nv ^ 2 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - ub ^ 2) * (ub' - p11)
      + (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2) * (0 - p22)
      + ((-((γ + 1) / 2)) * nv ^ 2 * (ub + p1) * p11
          - (γ - 1) / 2 * (ub + p1) * p22
          + nv * nd * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - (γ - 1) / 2 * p1 * (ub + p1))) * (ub - p1)
      + ((-((γ - 1) / 2)) * p2 * p11
          - (γ + 1) / 2 * (p2 / nv ^ 2) * p22
          - 2 * p1 * p12
          + nd / nv * ((3 - γ) / 2) * p1 * p2) * (0 - p2) = 0 := by
  have hnv2 : nv ^ 2 ≠ 0 := pow_ne_zero 2 hnv
  have hdiv1 : nv ^ 2 * (nd / nv) = nv * nd := by
    calc nv ^ 2 * (nd / nv) = nv * (nv * (nd / nv)) := by ring
      _ = nv * nd := by rw [mul_div_cancel₀ _ hnv]
  have hdiv2 : nv ^ 2 * (p2 / nv ^ 2) = p2 := mul_div_cancel₀ _ hnv2
  have hPb : nv ^ 4 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - ub ^ 2) * ub'
      + nv ^ 3 * nd * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2) * ub = 0 := by
    have h0 : nv ^ 4 *
        ((c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - ub ^ 2) * ub'
          + (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - 0 ^ 2 / nv ^ 2) * (0 / nv ^ 2)
          - 2 * (ub * 0 * 0) / nv ^ 2
          + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) + 0 ^ 2 / nv ^ 2) * ub) =
        0 := by rw [hb, mul_zero]
    have hsimp : nv ^ 4 *
        ((c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - ub ^ 2) * ub'
          + (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) - 0 ^ 2 / nv ^ 2) * (0 / nv ^ 2)
          - 2 * (ub * 0 * 0) / nv ^ 2
          + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (ub ^ 2 + 0 ^ 2 / nv ^ 2) + 0 ^ 2 / nv ^ 2) * ub) =
        nv ^ 4 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - ub ^ 2) * ub'
          + nv ^ 2 * (nv ^ 2 * (nd / nv)) * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2) * ub := by ring
    rw [hsimp, hdiv1] at h0
    linarith
  have hPp : nv ^ 4 * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2 - p1 ^ 2) * p11
      - (γ - 1) / 2 * nv ^ 2 * p2 ^ 2 * p11
      + nv ^ 2 * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2) * p22
      - (γ + 1) / 2 * p2 ^ 2 * p22
      - 2 * nv ^ 2 * p1 * p2 * p12
      + nv ^ 3 * nd * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2) * p1
      + (3 - γ) / 2 * nv * nd * p2 ^ 2 * p1 = 0 := by
    have h0 : nv ^ 4 *
        ((c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p1 ^ 2) * p11
          + (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p2 ^ 2 / nv ^ 2) * (p22 / nv ^ 2)
          - 2 * (p1 * p2 * p12) / nv ^ 2
          + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) + p2 ^ 2 / nv ^ 2) * p1) =
        0 := by rw [hp, mul_zero]
    have hdiv_p22 : nv ^ 2 * (p22 / nv ^ 2) = p22 := mul_div_cancel₀ _ hnv2
    have hdiv_p2sq : nv ^ 2 * (p2 ^ 2 / nv ^ 2) = p2 ^ 2 := mul_div_cancel₀ _ hnv2
    have hdiv_p12 : nv ^ 2 * (2 * (p1 * p2 * p12) / nv ^ 2) = 2 * (p1 * p2 * p12) :=
      mul_div_cancel₀ _ hnv2
    have hsimp : nv ^ 4 *
        ((c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p1 ^ 2) * p11
          + (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) - p2 ^ 2 / nv ^ 2) * (p22 / nv ^ 2)
          - 2 * (p1 * p2 * p12) / nv ^ 2
          + nd / nv * (c₀ ^ 2 - (γ - 1) / 2 * (p1 ^ 2 + p2 ^ 2 / nv ^ 2) + p2 ^ 2 / nv ^ 2) * p1) =
        nv ^ 4 * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2 - p1 ^ 2) * p11
          - (γ - 1) / 2 * nv ^ 2 * (nv ^ 2 * (p2 ^ 2 / nv ^ 2)) * p11
          + nv ^ 2 * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2) * (nv ^ 2 * (p22 / nv ^ 2))
          - (γ + 1) / 2 * (nv ^ 2 * (p2 ^ 2 / nv ^ 2)) * (nv ^ 2 * (p22 / nv ^ 2))
          - nv ^ 2 * (nv ^ 2 * (2 * (p1 * p2 * p12) / nv ^ 2))
          + nv ^ 2 * (nv ^ 2 * (nd / nv)) * (c₀ ^ 2 - (γ - 1) / 2 * p1 ^ 2) * p1
          + (3 - γ) / 2 * (nv ^ 2 * (nd / nv)) * (nv ^ 2 * (p2 ^ 2 / nv ^ 2)) * p1 := by ring
    rw [hsimp, hdiv_p2sq, hdiv_p22, hdiv_p12, hdiv1] at h0
    linarith
  apply mul_left_cancel₀ hnv2
  rw [mul_zero]
  have hgoal : nv ^ 2 *
      (nv ^ 2 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - ub ^ 2) * (ub' - p11)
        + (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2) * (0 - p22)
        + ((-((γ + 1) / 2)) * nv ^ 2 * (ub + p1) * p11
            - (γ - 1) / 2 * (ub + p1) * p22
            + nv * nd * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2
                - (γ - 1) / 2 * p1 * (ub + p1))) * (ub - p1)
        + ((-((γ - 1) / 2)) * p2 * p11
            - (γ + 1) / 2 * (p2 / nv ^ 2) * p22
            - 2 * p1 * p12
            + nd / nv * ((3 - γ) / 2) * p1 * p2) * (0 - p2)) =
      nv ^ 4 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2 - ub ^ 2) * (ub' - p11)
        + nv ^ 2 * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2) * (0 - p22)
        + nv ^ 2 * ((-((γ + 1) / 2)) * nv ^ 2 * (ub + p1) * p11
            - (γ - 1) / 2 * (ub + p1) * p22
            + nv * nd * (c₀ ^ 2 - (γ - 1) / 2 * ub ^ 2
                - (γ - 1) / 2 * p1 * (ub + p1))) * (ub - p1)
        + ((-((γ - 1) / 2)) * nv ^ 2 * p2 * p11
            - (γ + 1) / 2 * (nv ^ 2 * (p2 / nv ^ 2)) * p22
            - 2 * nv ^ 2 * p1 * p12
            + (nv ^ 2 * (nd / nv)) * ((3 - γ) / 2) * p1 * p2) * (0 - p2) := by ring
  rw [hgoal, hdiv2, hdiv1]
  linarith [hPb, hPp]

/-- Linearized elliptic PDE satisfied by the potential difference `ψ(x) = φ_b(x¹) - φp(x)`
between a 1D background solution `φ_b` and a 2D potential flow solution `φp`. -/
theorem linearized_elliptic_eq {γ c₀ : ℝ} {n φ_b : ℝ → ℝ} {φp : E2 → ℝ} {x : E2}
    (hb_pde : potentialFlowOp γ c₀ n (fun z => φ_b (z 0)) x = 0)
    (hp_pde : potentialFlowOp γ c₀ n φp x = 0)
    (hφb : ContDiffAt ℝ 2 φ_b (x 0)) (hφp : ContDiffAt ℝ 2 φp x)
    (hn : n (x 0) ≠ 0) :
    ellipticA11 γ c₀ n φ_b x * partial11 (fun z => φ_b (z 0) - φp z) x
      + ellipticA22 γ c₀ φ_b x * partial22 (fun z => φ_b (z 0) - φp z) x
      + ellipticB1 γ c₀ n φ_b φp x * partial1 (fun z => φ_b (z 0) - φp z) x
      + ellipticB2 γ c₀ n φ_b φp x * partial2 (fun z => φ_b (z 0) - φp z) x = 0 := by
  have hΦb : ContDiffAt ℝ 2 (fun z : E2 => φ_b (z 0)) x := contDiffAt_of_comp_fst hφb
  have hφb1 : ContDiffAt ℝ 1 φ_b (x 0) := hφb.of_le (by norm_num)
  have hp1_b := partial1_of_comp_fst (x := x) hφb1
  have hp2_b := partial2_of_comp_fst (x := x) hφb1
  have hp11_b := partial11_of_comp_fst (x := x) hφb
  have hp12_b := partial12_of_comp_fst (x := x) hφb
  have hp22_b := partial22_of_comp_fst (x := x) hφb
  rw [partial11_sub hΦb hφp, partial22_sub hΦb hφp,
    partial1_sub (hΦb.differentiableAt (by norm_num)) (hφp.differentiableAt (by norm_num)),
    partial2_sub (hΦb.differentiableAt (by norm_num)) (hφp.differentiableAt (by norm_num)),
    hp1_b, hp2_b, hp11_b, hp22_b]
  rw [potentialFlowOp_def, metricGradSq_def, hp1_b, hp2_b, hp11_b, hp12_b, hp22_b] at hb_pde
  rw [potentialFlowOp_def, metricGradSq_def] at hp_pde
  rw [ellipticA11_def, ellipticA22_def, ellipticB1_def, ellipticB2_def]
  simp only [sonicSpeedSq_def] at hb_pde hp_pde ⊢
  exact linearized_elliptic_alg hn hb_pde hp_pde

/-! ### Part 2: Comparison along the shock curve -/

private lemma continuousOn_u_sup_of_contDiffAt {a b : ℝ} {φ_sup u_sup : ℝ → ℝ}
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t) :
    ContinuousOn u_sup (Set.Icc a b) := by
  have hcd : ContinuousOn (deriv φ_sup) (Set.Icc a b) := fun t ht =>
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      ((hφsup t ht).1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
      ).continuousWithinAt
  exact hcd.congr fun t ht => ((hφsup t ht).2.deriv).symm

/-- Explicit integral representation of the potential difference `φ_b(x_s(y)) - φp(x_s(y), y)`
along the shock curve. -/
theorem psi_on_shock_eq_integral {a b x_b C : ℝ} {x_s u_sup u_sub φ_sup : ℝ → ℝ}
    {φm φp : E2 → ℝ}
    (hxb : x_b ∈ Set.Icc a b)
    (hxs_mem : ∀ y : ℝ, x_s y ∈ Set.Icc a b)
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cont : ContinuousOn u_sub (Set.Icc a b))
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C)
    (hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y)) :
    ∀ y : ℝ,
      (φ_sup x_b + C + ∫ s in x_b..(x_s y), u_sub s) - φp (mkE2 (x_s y) y) =
        ∫ t in x_b..(x_s y), (u_sub t - u_sup t) := by
  intro y
  have hsub := Set.uIcc_subset_Icc hxb (hxs_mem y)
  have hint_sub : IntervalIntegrable u_sub volume x_b (x_s y) :=
    (hu_sub_cont.mono hsub).intervalIntegrable
  have hint_sup : IntervalIntegrable u_sup volume x_b (x_s y) :=
    ((continuousOn_u_sup_of_contDiffAt hφsup).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hφsup t (hsub ht)).2) hint_sup
  have hmem_up : mkE2 (x_s y) y ∈ closedUpstream a x_s :=
    mkE2_mem_closedUpstream (hxs_mem y).1 le_rfl
  have hφp_eq : φp (mkE2 (x_s y) y) = φ_sup (x_s y) + C := by
    rw [← hmatch y, hup _ hmem_up, mkE2_zero]
  rw [hφp_eq, intervalIntegral.integral_sub hint_sub hint_sup, hftc]
  ring

/-- On the shock curve `S`, the comparison difference `ψ = φ_b - φp` is nonpositive whenever
`x_b ≤ x_s(y)` and `u_sub < u_sup` on `[a, b]`. -/
theorem psi_on_shock_nonpos {γ c₀ a b x_b C : ℝ} {x_s u_sup u_sub φ_sup : ℝ → ℝ}
    {φm φp : E2 → ℝ}
    (hxb : x_b ∈ Set.Icc a b)
    (hxs_mem : ∀ y : ℝ, x_s y ∈ Set.Icc a b)
    (hmin : ∀ y : ℝ, x_b ≤ x_s y)
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cont : ContinuousOn u_sub (Set.Icc a b))
    (hord : ∀ t ∈ Set.Icc a b, u_sub t < critSonicSpeed γ c₀ ∧ critSonicSpeed γ c₀ < u_sup t)
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C)
    (hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y)) :
    ∀ y : ℝ, (φ_sup x_b + C + ∫ s in x_b..(x_s y), u_sub s) - φp (mkE2 (x_s y) y) ≤ 0 := by
  intro y
  rw [psi_on_shock_eq_integral hxb hxs_mem hφsup hu_sub_cont hup hmatch y]
  have hle : ∫ t in x_b..(x_s y), (u_sub t - u_sup t) ≤ ∫ _ in x_b..(x_s y), (0 : ℝ) := by
    refine intervalIntegral.integral_mono_on (hmin y) ?_ intervalIntegrable_const fun t ht => ?_
    · exact ((hu_sub_cont.sub (continuousOn_u_sup_of_contDiffAt hφsup)).mono
        (Set.uIcc_subset_Icc hxb (hxs_mem y))).intervalIntegrable
    · have ho := hord t (Set.Icc_subset_Icc hxb.1 (hxs_mem y).2 ht)
      linarith [ho.1, ho.2]
  simpa using hle

/-- Along the shock curve `S`, the comparison difference `ψ(x_s(y), y)` is strictly decreasing
as a function of the shock position `x_s(y)`. -/
theorem psi_on_shock_strictAnti {γ c₀ a b x_b C y₁ y₂ : ℝ} {x_s u_sup u_sub φ_sup : ℝ → ℝ}
    {φm φp : E2 → ℝ}
    (hxb : x_b ∈ Set.Icc a b)
    (hxs_mem : ∀ y : ℝ, x_s y ∈ Set.Icc a b)
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cont : ContinuousOn u_sub (Set.Icc a b))
    (hord : ∀ t ∈ Set.Icc a b, u_sub t < critSonicSpeed γ c₀ ∧ critSonicSpeed γ c₀ < u_sup t)
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C)
    (hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y))
    (hlt : x_s y₁ < x_s y₂) :
    (φ_sup x_b + C + ∫ s in x_b..(x_s y₂), u_sub s) - φp (mkE2 (x_s y₂) y₂) <
      (φ_sup x_b + C + ∫ s in x_b..(x_s y₁), u_sub s) - φp (mkE2 (x_s y₁) y₁) := by
  rw [psi_on_shock_eq_integral hxb hxs_mem hφsup hu_sub_cont hup hmatch y₂,
    psi_on_shock_eq_integral hxb hxs_mem hφsup hu_sub_cont hup hmatch y₁]
  have hcont_diff := hu_sub_cont.sub (continuousOn_u_sup_of_contDiffAt hφsup)
  have hint1 : IntervalIntegrable (fun t => u_sub t - u_sup t) volume x_b (x_s y₁) :=
    (hcont_diff.mono (Set.uIcc_subset_Icc hxb (hxs_mem y₁))).intervalIntegrable
  have hint12 : IntervalIntegrable (fun t => u_sub t - u_sup t) volume (x_s y₁) (x_s y₂) :=
    (hcont_diff.mono (Set.uIcc_subset_Icc (hxs_mem y₁) (hxs_mem y₂))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12]
  have hpos : 0 < ∫ t in (x_s y₁)..(x_s y₂), (u_sup t - u_sub t) := by
    refine intervalIntegral.integral_pos hlt
      (((continuousOn_u_sup_of_contDiffAt hφsup).sub hu_sub_cont).mono
        (Set.Icc_subset_Icc (hxs_mem y₁).1 (hxs_mem y₂).2))
      (fun t ht => by
        have ho := hord t (Set.Icc_subset_Icc (hxs_mem y₁).1 (hxs_mem y₂).2 ⟨ht.1.le, ht.2⟩)
        linarith [ho.1, ho.2])
      ⟨(x_s y₁ + x_s y₂) / 2, ⟨by linarith, by linarith⟩, by
        have ho := hord ((x_s y₁ + x_s y₂) / 2)
          ⟨by linarith [(hxs_mem y₁).1], by linarith [(hxs_mem y₂).2]⟩
        linarith [ho.1, ho.2]⟩
  have hneg : ∫ t in (x_s y₁)..(x_s y₂), (u_sub t - u_sup t) =
      -(∫ t in (x_s y₁)..(x_s y₂), (u_sup t - u_sub t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by ring
  linarith

/-- On the shock curve `S`, `ψ(x_s(y), y) = 0` holds if and only if `x_s(y) = x_b`. -/
theorem psi_on_shock_eq_zero_iff {γ c₀ a b x_b C y₀ y : ℝ} {x_s u_sup u_sub φ_sup : ℝ → ℝ}
    {φm φp : E2 → ℝ}
    (hxb_eq : x_b = x_s y₀)
    (hxs_mem : ∀ z : ℝ, x_s z ∈ Set.Icc a b)
    (hmin : ∀ z : ℝ, x_b ≤ x_s z)
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cont : ContinuousOn u_sub (Set.Icc a b))
    (hord : ∀ t ∈ Set.Icc a b, u_sub t < critSonicSpeed γ c₀ ∧ critSonicSpeed γ c₀ < u_sup t)
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C)
    (hmatch : ∀ z : ℝ, φm (mkE2 (x_s z) z) = φp (mkE2 (x_s z) z)) :
    (φ_sup x_b + C + ∫ s in x_b..(x_s y), u_sub s) - φp (mkE2 (x_s y) y) = 0 ↔ x_s y = x_b := by
  have hxb : x_b ∈ Set.Icc a b := hxb_eq ▸ hxs_mem y₀
  constructor
  · intro hzero
    by_contra hne
    have hne' : x_s y₀ ≠ x_s y := fun h => hne (hxb_eq ▸ h.symm)
    have hlt : x_s y₀ < x_s y := lt_of_le_of_ne (hxb_eq ▸ hmin y) hne'
    have hstrict := psi_on_shock_strictAnti hxb hxs_mem hφsup hu_sub_cont hord hup hmatch hlt
    have h0 : (φ_sup x_b + C + ∫ s in x_b..(x_s y₀), u_sub s) - φp (mkE2 (x_s y₀) y₀) = 0 := by
      rw [psi_on_shock_eq_integral hxb hxs_mem hφsup hu_sub_cont hup hmatch y₀, ← hxb_eq,
        intervalIntegral.integral_same]
    linarith
  · intro heq
    rw [psi_on_shock_eq_integral hxb hxs_mem hφsup hu_sub_cont hup hmatch y, heq,
      intervalIntegral.integral_same]

/-! ### Part 3: Vanishing gradient at critical points of the shock curve -/

private lemma hasDerivAt_shock_comp {φ : E2 → ℝ} {x_s : ℝ → ℝ} {y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkE2 (x_s y) y)) (hxs : DifferentiableAt ℝ x_s y) :
    HasDerivAt (fun t => φ (mkE2 (x_s t) t))
      (partial1 φ (mkE2 (x_s y) y) * deriv x_s y + partial2 φ (mkE2 (x_s y) y)) y := by
  have hcurve : HasDerivAt (fun t => mkE2 (x_s t) t) (deriv x_s y • e1 + (1 : ℝ) • e2) y := by
    have heq : (fun t => mkE2 (x_s t) t) = fun t => x_s t • e1 + t • e2 :=
      funext fun t => mkE2_eq_add _ _
    rw [heq]
    exact (hxs.hasDerivAt.smul_const e1).add ((hasDerivAt_id y).smul_const e2)
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt_of_eq y hcurve rfl
  rw [fderiv_apply_eq hφ] at hcomp
  simpa [Function.comp_def] using hcomp

private lemma partial1_upstream_eq_on_shock {a C y_hat : ℝ} {x_s u_sup φ_sup : ℝ → ℝ}
    {φm : E2 → ℝ}
    (ha : a < x_s y_hat)
    (hφm : DifferentiableAt ℝ φm (mkE2 (x_s y_hat) y_hat))
    (hφsup : HasDerivAt φ_sup (u_sup (x_s y_hat)) (x_s y_hat))
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C) :
    partial1 φm (mkE2 (x_s y_hat) y_hat) = u_sup (x_s y_hat) := by
  have hd1 := (hasDerivAt_comp_fst hφm).hasDerivWithinAt (s := Set.Icc a (x_s y_hat))
  have hd2 := (hφsup.add_const C).hasDerivWithinAt (s := Set.Icc a (x_s y_hat))
  have heq : Set.EqOn (fun t => φ_sup t + C) (fun t => φm (mkE2 t y_hat))
      (Set.Icc a (x_s y_hat)) := fun t ht => by
    simpa [mkE2_zero] using (hup _ (mkE2_mem_closedUpstream ht.1 ht.2)).symm
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc ha _ (Set.right_mem_Icc.mpr ha.le))
    (hd1.congr heq (heq ⟨ha.le, le_rfl⟩)) hd2

/-- At any critical point `y_hat` of the shock profile `x_s` (`x_s'(y_hat) = 0`), the gradient
`∇ψ` of `ψ(x) = φ_b(x¹) - φp(x)` vanishes identically. -/
theorem grad_psi_eq_zero_at_shock_critical {γ c₀ a C y_hat : ℝ}
    {n x_s u_sup u_sub φ_sup φ_b : ℝ → ℝ} {φm φp : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (ha : a < x_s y_hat)
    (hxs : DifferentiableAt ℝ x_s y_hat)
    (hcrit : deriv x_s y_hat = 0)
    (hφm : DifferentiableAt ℝ φm (mkE2 (x_s y_hat) y_hat))
    (hφp : DifferentiableAt ℝ φp (mkE2 (x_s y_hat) y_hat))
    (hφb : HasDerivAt φ_b (u_sub (x_s y_hat)) (x_s y_hat))
    (hφsup : HasDerivAt φ_sup (u_sup (x_s y_hat)) (x_s y_hat))
    (hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y))
    (hup : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C)
    (hxs_gt : ∀ y : ℝ, a < x_s y)
    (hsub_mem : u_sub (x_s y_hat) ∈ Set.Ioo 0 (critSonicSpeed γ c₀))
    (hflux : massFlux γ c₀ (u_sub (x_s y_hat)) = massFlux γ c₀ (u_sup (x_s y_hat)))
    (hφp_sub : metricGradSq n φp (mkE2 (x_s y_hat) y_hat) < critSonicSpeed γ c₀ ^ 2)
    (hrh : density γ c₀ (metricGradSq n φm (mkE2 (x_s y_hat) y_hat))
        * shockNormalDeriv n x_s φm y_hat =
      density γ c₀ (metricGradSq n φp (mkE2 (x_s y_hat) y_hat))
        * shockNormalDeriv n x_s φp y_hat) :
    partial1 (fun z => φ_b (z 0) - φp z) (mkE2 (x_s y_hat) y_hat) = 0 ∧
      partial2 (fun z => φ_b (z 0) - φp z) (mkE2 (x_s y_hat) y_hat) = 0 := by
  set p := mkE2 (x_s y_hat) y_hat
  have hp1m := partial1_upstream_eq_on_shock ha hφm hφsup hup
  have hφm_shock_eq : (fun y => φm (mkE2 (x_s y) y)) = fun y => φ_sup (x_s y) + C := funext fun y =>
    by simpa [mkE2_zero] using hup _ (mkE2_mem_closedUpstream (hxs_gt y).le le_rfl)
  have hd_m2 : HasDerivAt (fun y => φ_sup (x_s y) + C) 0 y_hat := by
    simpa [hcrit] using (hφsup.comp y_hat hxs.hasDerivAt).add_const C
  have hd_m1 : HasDerivAt (fun y => φm (mkE2 (x_s y) y)) (partial2 φm p) y_hat := by
    simpa [hcrit] using hasDerivAt_shock_comp hφm hxs
  rw [hφm_shock_eq] at hd_m1
  have hp2m : partial2 φm p = 0 := hd_m1.unique hd_m2
  have hd_p : HasDerivAt (fun y => φp (mkE2 (x_s y) y)) (partial2 φp p) y_hat := by
    simpa [hcrit] using hasDerivAt_shock_comp hφp hxs
  have hfun_mp : (fun y => φp (mkE2 (x_s y) y)) = fun y => φ_sup (x_s y) + C :=
    funext fun y => by rw [← hmatch y, congrFun hφm_shock_eq y]
  rw [hfun_mp] at hd_p
  have hp2p : partial2 φp p = 0 := hd_p.unique hd_m2
  -- Evaluate the Rankine-Hugoniot condition at the critical point.
  have hmg_m : metricGradSq n φm p = (u_sup (x_s y_hat)) ^ 2 := by
    rw [metricGradSq_def, hp1m, hp2m]; ring
  have hmg_p : metricGradSq n φp p = (partial1 φp p) ^ 2 := by
    rw [metricGradSq_def, hp2p]; ring
  have hsn_m : shockNormalDeriv n x_s φm y_hat = u_sup (x_s y_hat) := by
    rw [shockNormalDeriv_def, hcrit, hp1m]; ring
  have hsn_p : shockNormalDeriv n x_s φp y_hat = partial1 φp p := by
    rw [shockNormalDeriv_def, hcrit]; ring
  have hflux_p : massFlux γ c₀ (partial1 φp p) = massFlux γ c₀ (u_sub (x_s y_hat)) := by
    rw [hflux, massFlux_def, massFlux_def]
    rw [hmg_m, hmg_p, hsn_m, hsn_p] at hrh
    exact hrh.symm
  have hlt_crit_sq : (partial1 φp p) ^ 2 < critSonicSpeed γ c₀ ^ 2 := by rwa [hmg_p] at hφp_sub
  have hcpos := critSonicSpeed_pos hγ hc₀
  have hlt_max_sq : (partial1 φp p) ^ 2 < maxSpeed γ c₀ ^ 2 := by
    have : critSonicSpeed γ c₀ ^ 2 < maxSpeed γ c₀ ^ 2 := by
      nlinarith [critSonicSpeed_lt_maxSpeed hγ hc₀]
    linarith
  have hρ_pos := density_pos hγ hlt_max_sq
  have hF_pos := massFlux_pos hγ hsub_mem.1 (hsub_mem.2.trans (critSonicSpeed_lt_maxSpeed hγ hc₀))
  have hp1p_pos : 0 < partial1 φp p := by
    rw [massFlux_def] at hflux_p
    exact (mul_pos_iff_of_pos_left hρ_pos).mp (by linarith)
  have hp1p_eq : partial1 φp p = u_sub (x_s y_hat) :=
    (massFlux_strictMonoOn_subsonic hγ hc₀).injOn
      ⟨hp1p_pos.le, by nlinarith⟩ ⟨hsub_mem.1.le, hsub_mem.2.le⟩ hflux_p
  have hφb_fd : HasFDerivAt (fun z : E2 => φ_b (z 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (u_sub (x_s y_hat))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p :=
    (show HasFDerivAt φ_b _ (p 0) from by simpa [p] using hφb.hasFDerivAt).comp p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1_b : partial1 (fun z : E2 => φ_b (z 0)) p = u_sub (x_s y_hat) := by
    rw [partial1_def, hφb_fd.fderiv]; simp
  have hp2_b : partial2 (fun z : E2 => φ_b (z 0)) p = 0 := by
    rw [partial2_def, hφb_fd.fderiv]; simp
  exact ⟨by rw [partial1_sub hφb_fd.differentiableAt hφp, hp1_b, hp1p_eq, sub_self],
    by rw [partial2_sub hφb_fd.differentiableAt hφp, hp2_b, hp2p, sub_self]⟩

/-! ### Part 4: Local quadratic upper bound on a `C¹` shock curve at a critical point -/

/-- Automatic local quadratic upper bound `x_s(y) ≤ x_s(y₀) + M (y - y₀)²` for a `C¹` shock
curve defined implicitly by a `C²` jump function `g(x_s(y), y) = 0` with `∂₁g ≠ 0` and
`x_s'(y₀) = 0`. -/
theorem shock_quad_upper_at_min {g : E2 → ℝ} {x_s : ℝ → ℝ} {y₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g (mkE2 (x_s y₀) y₀))
    (hzero : ∀ y : ℝ, g (mkE2 (x_s y) y) = 0)
    (hxs : ContDiff ℝ 1 x_s)
    (hcrit : deriv x_s y₀ = 0)
    (hgp1 : partial1 g (mkE2 (x_s y₀) y₀) ≠ 0) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ y : ℝ, |y - y₀| < δ → x_s y ≤ x_s y₀ + M * (y - y₀) ^ 2 := by
  let γc : ℝ → E2 := fun y => mkE2 (x_s y) y
  have hγ_cd : ContDiff ℝ 1 γc := by
    have heq : γc = fun y => x_s y • e1 + y • e2 := funext fun y => mkE2_eq_add _ _
    rw [heq]; exact (hxs.smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hp1c_cd : ContDiffAt ℝ 1 (fun y => partial1 g (γc y)) y₀ :=
    (contDiffAt_partial1 (x := γc y₀) hg).comp y₀ (hγ_cd.contDiffAt (x := y₀))
  have hp2c_cd : ContDiffAt ℝ 1 (fun y => partial2 g (γc y)) y₀ :=
    (contDiffAt_partial2 (x := γc y₀) hg).comp y₀ (hγ_cd.contDiffAt (x := y₀))
  let h : ℝ → ℝ := fun y => -partial2 g (γc y) / partial1 g (γc y)
  have hh_diff : DifferentiableAt ℝ h y₀ :=
    (hp2c_cd.neg.div hp1c_cd hgp1).differentiableAt (by norm_num)
  have hev_g : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ g (γc y) :=
    hγ_cd.continuous.continuousAt.eventually
      ((hg.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num))
  have hev_deriv : ∀ᶠ y in 𝓝 y₀, deriv x_s y = h y := by
    filter_upwards [hev_g, hp1c_cd.continuousAt.eventually_ne hgp1] with y hgy hne
    have hd := hasDerivAt_shock_comp hgy (hxs.differentiable (by norm_num) y)
    have hd0 : HasDerivAt (fun t => g (mkE2 (x_s t) t)) 0 y := by
      simpa [funext hzero] using hasDerivAt_const y (0 : ℝ)
    have hsum : partial1 g (γc y) * deriv x_s y + partial2 g (γc y) = 0 := hd.unique hd0
    dsimp only [h]; rw [eq_div_iff hne]; linarith
  have hh0 : h y₀ = 0 := by rw [← hcrit]; exact hev_deriv.self_of_nhds.symm
  set L : ℝ := |deriv h y₀| + 1
  have hL_pos : 0 < L := by positivity
  have hev_slope : ∀ᶠ y in 𝓝[≠] y₀, dist (slope h y₀ y) (deriv h y₀) < 1 :=
    (hasDerivAt_iff_tendsto_slope.mp hh_diff.hasDerivAt) (Metric.ball_mem_nhds _ zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hev_slope
  have hev_bound : ∀ᶠ y in 𝓝 y₀, |deriv x_s y| ≤ L * |y - y₀| := by
    filter_upwards [hev_deriv, hev_slope] with y hdy hsl
    rw [hdy]
    by_cases hy : y = y₀
    · subst hy; simp [hh0]
    · have h1 := hsl hy
      rw [Real.dist_eq, slope_def_field, hh0, sub_zero] at h1
      have hdiv : |h y / (y - y₀)| ≤ L := by
        linarith [abs_sub_abs_le_abs_sub (h y / (y - y₀)) (deriv h y₀)]
      rw [abs_div] at hdiv
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy))).mp hdiv
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_bound
  refine ⟨δ, hδ, L, hL_pos.le, fun y hy => ?_⟩
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x_s (deriv x_s) hlt
      hxs.continuous.continuousOn (fun t _ => (hxs.differentiable (by norm_num) t).hasDerivAt)
    have hcb : |deriv x_s c| ≤ L * |c - y₀| := hball (by
      rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
      rw [abs_of_neg (by linarith)] at hy; linarith [hc.1])
    have hc_le : |c - y₀| ≤ y₀ - y := by rw [abs_of_neg (by linarith [hc.2])]; linarith [hc.1]
    have hsub : x_s y₀ - x_s y = deriv x_s c * (y₀ - y) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith)]
    have hneg_le : -deriv x_s c ≤ L * (y₀ - y) := by nlinarith [neg_le_abs (deriv x_s c), hL_pos]
    nlinarith [sq_nonneg (y - y₀)]
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x_s (deriv x_s) hgt
      hxs.continuous.continuousOn (fun t _ => (hxs.differentiable (by norm_num) t).hasDerivAt)
    have hcb : |deriv x_s c| ≤ L * |c - y₀| := hball (by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
      rw [abs_of_pos (by linarith)] at hy; linarith [hc.2])
    have hc_le : |c - y₀| ≤ y - y₀ := by rw [abs_of_pos (by linarith [hc.1])]; linarith [hc.2]
    have hsub : x_s y - x_s y₀ = deriv x_s c * (y - y₀) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith)]
    have hpos_le : deriv x_s c ≤ L * (y - y₀) := by nlinarith [le_abs_self (deriv x_s c), hL_pos]
    nlinarith [sq_nonneg (y - y₀)]

/-! ### Part 5: Main elliptic comparison uniqueness theorem -/

private lemma downstream_mem_closed {b : ℝ} {x_s : ℝ → ℝ} {x : E2}
    (hx : x ∈ downstreamRegion b x_s) : x ∈ closedDownstream b x_s := by
  rw [mem_downstreamRegion] at hx
  exact mem_closedDownstream.mpr ⟨hx.1.le, hx.2.le⟩

private lemma periodic2_fderiv {f : E2 → ℝ} (hper : Periodic2 f) (x : E2) :
    fderiv ℝ f (shift2 x (2 * Real.pi)) = fderiv ℝ f x := by
  have hcomp : (fun z => f (z + (2 * Real.pi) • e2)) = f := funext fun z => by
    rw [← shift2_eq_add]; exact (periodic2_def f).mp hper z
  rw [shift2_eq_add, ← fderiv_comp_add_right ((2 * Real.pi) • e2), hcomp]

private lemma periodic2_partial1' {f : E2 → ℝ} (hper : Periodic2 f) : Periodic2 (partial1 f) :=
  (periodic2_def _).mpr fun x => by rw [partial1_def, partial1_def, periodic2_fderiv hper x]

private lemma periodic2_partial2' {f : E2 → ℝ} (hper : Periodic2 f) : Periodic2 (partial2 f) :=
  (periodic2_def _).mpr fun x => by rw [partial2_def, partial2_def, periodic2_fderiv hper x]

private lemma periodic2_partial11' {f : E2 → ℝ} (hper : Periodic2 f) : Periodic2 (partial11 f) :=
  (periodic2_def _).mpr fun x => by
    rw [partial11_def, partial11_def, periodic2_fderiv (periodic2_partial1' hper) x]

private lemma periodic2_partial12' {f : E2 → ℝ} (hper : Periodic2 f) : Periodic2 (partial12 f) :=
  (periodic2_def _).mpr fun x => by
    rw [partial12_def, partial12_def, periodic2_fderiv (periodic2_partial1' hper) x]

private lemma periodic2_partial22' {f : E2 → ℝ} (hper : Periodic2 f) : Periodic2 (partial22 f) :=
  (periodic2_def _).mpr fun x => by
    rw [partial22_def, partial22_def, periodic2_fderiv (periodic2_partial2' hper) x]

private lemma shift2_int_mul {f : E2 → ℝ} (hper : Periodic2 f) (k : ℤ) (x : E2) :
    f (shift2 x ((k : ℝ) * (2 * Real.pi))) = f x := by
  have h1d : Function.Periodic (fun y => f (mkE2 (x 0) y)) (2 * Real.pi) := fun y => by
    dsimp only
    have hsh : mkE2 (x 0) (y + 2 * Real.pi) = shift2 (mkE2 (x 0) y) (2 * Real.pi) := by
      rw [shift2_def]; simp
    rw [hsh]; exact (periodic2_def f).mp hper (mkE2 (x 0) y)
  simpa [shift2_def, mkE2_eta] using h1d.int_mul k (x 1)

private lemma exists_min_max_on_closedDownstream {a b : ℝ} {x_s : ℝ → ℝ} {f : E2 → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi)) (hxs_cont : Continuous x_s)
    (hxs_mem : ∀ y : ℝ, a < x_s y ∧ x_s y < b) (hf_per : Periodic2 f)
    (hf_cont : ContinuousOn f (closedDownstream b x_s)) :
    (∃ p ∈ closedDownstream b x_s, IsMinOn f (closedDownstream b x_s) p) ∧
      (∃ q ∈ closedDownstream b x_s, IsMaxOn f (closedDownstream b x_s) q) := by
  let K : Set E2 := closedDownstream b x_s ∩ {x : E2 | 0 ≤ x 1 ∧ x 1 ≤ 2 * Real.pi}
  have hproj0 : Continuous (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hproj1 : Continuous (fun x : E2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hK_closed : IsClosed K := by
    have hcd : IsClosed (closedDownstream b x_s) := by
      have hset : closedDownstream b x_s = {x : E2 | x_s (x 1) ≤ x 0} ∩ {x : E2 | x 0 ≤ b} := by
        ext x; simp
      rw [hset]
      exact (isClosed_le (hxs_cont.comp hproj1) hproj0).inter (isClosed_le hproj0 continuous_const)
    exact hcd.inter
      ((isClosed_le continuous_const hproj1).inter (isClosed_le hproj1 continuous_const))
  have hbox_cpt : IsCompact
      ((fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) := by
    have hmk : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ => mkE2 p.1 p.2) = fun p => p.1 • e1 + p.2 • e2 :=
        funext fun p => mkE2_eq_add _ _
      rw [heq]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact (isCompact_Icc.prod isCompact_Icc).image hmk
  have hK_sub : K ⊆
      (fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    intro x hx
    have hxd := mem_closedDownstream.mp hx.1
    exact ⟨(x 0, x 1), ⟨⟨(hxs_mem (x 1)).1.le.trans hxd.1, hxd.2⟩, hx.2⟩, mkE2_eta x⟩
  have hK_cpt : IsCompact K := hbox_cpt.of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨mkE2 b 0,
    ⟨mkE2_mem_closedDownstream (hxs_mem 0).2.le le_rfl,
      by simp only [mem_ofPred_eq, mkE2_one]; exact ⟨le_rfl, by positivity⟩⟩⟩
  have hshift : ∀ x ∈ closedDownstream b x_s, ∃ x' ∈ K, f x' = f x := by
    intro x hx
    have hT : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊x 1 / (2 * Real.pi)⌋
    refine ⟨shift2 x ((-k : ℤ) * (2 * Real.pi)), ⟨?_, ?_⟩, shift2_int_mul hf_per (-k) x⟩
    · have hxs_eq : x_s (x 1 + ((-k : ℤ) : ℝ) * (2 * Real.pi)) = x_s (x 1) :=
        hxs_per.int_mul (-k) (x 1)
      simp only [mem_closedDownstream, shift2_zero, shift2_one, hxs_eq]
      exact mem_closedDownstream.mp hx
    · simp only [mem_ofPred_eq, shift2_one]
      have h1 := (le_div_iff₀ hT).mp (Int.floor_le (x 1 / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x 1 / (2 * Real.pi)))
      push_cast; constructor <;> linarith
  obtain ⟨p, hpK, hpmin⟩ := hK_cpt.exists_isMinOn hK_ne (hf_cont.mono Set.inter_subset_left)
  obtain ⟨q, hqK, hqmax⟩ := hK_cpt.exists_isMaxOn hK_ne (hf_cont.mono Set.inter_subset_left)
  refine ⟨⟨p, hpK.1, fun x hx => ?_⟩, ⟨q, hqK.1, fun x hx => ?_⟩⟩
  · obtain ⟨x', hx'K, hfx'⟩ := hshift x hx
    change f p ≤ f x; rw [← hfx']; exact hpmin hx'K
  · obtain ⟨x', hx'K, hfx'⟩ := hshift x hx
    change f x ≤ f q; rw [← hfx']; exact hqmax hx'K

private lemma exists_global_min_periodic {x_s : ℝ → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi)) (hxs_cont : Continuous x_s) :
    ∃ y₀ : ℝ, ∀ y : ℝ, x_s y₀ ≤ x_s y := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hxs_cont.continuousOn
  refine ⟨y₀, fun y => ?_⟩
  have hT : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊y / (2 * Real.pi)⌋
  have hrem : y - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (y / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))]⟩
  have hper : x_s y = x_s (y - (k : ℝ) * (2 * Real.pi)) := by
    simpa [sub_add_cancel] using hxs_per.int_mul k (y - (k : ℝ) * (2 * Real.pi))
  rw [hper]; exact hy₀ hrem

private lemma phiB_hasDerivAt_and_contDiffAt {a b x_b C : ℝ} {u_sub : ℝ → ℝ}
    (hxb : x_b ∈ Set.Icc a b)
    (hu_sub_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 u_sub t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) :
    HasDerivAt (fun t => C + ∫ s in x_b..t, u_sub s) (u_sub t₀) t₀ ∧
      ContDiffAt ℝ 2 (fun t => C + ∫ s in x_b..t, u_sub s) t₀ := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((hu_sub_cd t₀ ht₀).eventually (by norm_num))
  have hI_cd : ∀ s ∈ Set.Icc (min a (t₀ - δ / 2)) (max b (t₀ + δ / 2)), ContDiffAt ℝ 1 u_sub s := by
    intro s hs
    by_cases h1 : s ∈ Set.Icc a b
    · exact hu_sub_cd s h1
    · apply hball; rw [Real.dist_eq]
      by_cases hlt : s < a
      · have hs1 : t₀ - δ / 2 ≤ s := by
          rcases le_total a (t₀ - δ / 2) with h | h
          · linarith [hs.1, min_eq_left h]
          · linarith [hs.1, min_eq_right h]
        rw [abs_of_neg (by linarith [ht₀.1])]; linarith
      · push Not at hlt
        have hgt : b < s := by by_contra hle; exact h1 ⟨hlt, not_lt.mp hle⟩
        have hs2 : s ≤ t₀ + δ / 2 := by
          rcases le_total b (t₀ + δ / 2) with h | h
          · linarith [hs.2, max_eq_right h]
          · linarith [hs.2, max_eq_left h]
        rw [abs_of_pos (by linarith [ht₀.2])]; linarith
  have hI_cont : ContinuousOn u_sub (Set.Icc (min a (t₀ - δ / 2)) (max b (t₀ + δ / 2))) :=
    fun s hs => (hI_cd s hs).continuousAt.continuousWithinAt
  let U : Set ℝ := Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2)
  have hU_sub : U ⊆ Set.Icc (min a (t₀ - δ / 2)) (max b (t₀ + δ / 2)) := fun s hs =>
    ⟨(min_le_right _ _).trans hs.1.le, hs.2.le.trans (le_max_right _ _)⟩
  have hxb_I : x_b ∈ Set.Icc (min a (t₀ - δ / 2)) (max b (t₀ + δ / 2)) :=
    ⟨(min_le_left _ _).trans hxb.1, hxb.2.trans (le_max_left _ _)⟩
  have hderiv_U : ∀ t ∈ U, HasDerivAt (fun s => C + ∫ r in x_b..s, u_sub r) (u_sub t) t := by
    intro t ht
    have hint : IntervalIntegrable u_sub volume x_b t :=
      (hI_cont.mono (Set.uIcc_subset_Icc hxb_I (hU_sub ht))).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter u_sub (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs => (hI_cd s (hU_sub hs)).continuousAt) t ht
    exact (intervalIntegral.integral_hasDerivAt_right hint hsm
      (hI_cd t (hU_sub ht)).continuousAt).const_add C
  have ht₀U : t₀ ∈ U := ⟨by linarith, by linarith⟩
  have hcd_t₀ : ContDiffAt ℝ 2 (fun s => C + ∫ r in x_b..s, u_sub r) t₀ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun t => ContinuousLinearMap.toSpanSingleton ℝ (u_sub t),
      ⟨U, isOpen_Ioo.mem_nhds ht₀U, fun t ht => (hderiv_U t ht).hasFDerivAt⟩, ?_⟩
    have hfun : (fun t => ContinuousLinearMap.toSpanSingleton ℝ (u_sub t)) =
        fun t => ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (u_sub t) := by
      funext t; ext; simp
    rw [hfun]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp t₀
      (hu_sub_cd t₀ ht₀)
  exact ⟨hderiv_U t₀ ht₀U, hcd_t₀⟩

private lemma potentialFlowOp_add_const (γ c₀ C : ℝ) (n : ℝ → ℝ) (φ : E2 → ℝ) (x : E2) :
    potentialFlowOp γ c₀ n (fun z => φ z + C) x = potentialFlowOp γ c₀ n φ x := by
  have hp1 : partial1 (fun z => φ z + C) = partial1 φ :=
    funext fun z => by rw [partial1_def, partial1_def, fderiv_add_const]
  have hp2 : partial2 (fun z => φ z + C) = partial2 φ :=
    funext fun z => by rw [partial2_def, partial2_def, fderiv_add_const]
  have hp11 : partial11 (fun z => φ z + C) x = partial11 φ x := by
    rw [partial11_def, partial11_def, hp1]
  have hp12 : partial12 (fun z => φ z + C) x = partial12 φ x := by
    rw [partial12_def, partial12_def, hp1]
  have hp22 : partial22 (fun z => φ z + C) x = partial22 φ x := by
    rw [partial22_def, partial22_def, hp2]
  rw [potentialFlowOp_def, potentialFlowOp_def, metricGradSq_def, metricGradSq_def,
    hp1, hp2, hp11, hp12, hp22]

private lemma continuousOn_partials_of_contDiffAt_two {φ : E2 → ℝ} {S : Set E2}
    (hφ : ∀ x ∈ S, ContDiffAt ℝ 2 φ x) :
    ContinuousOn (partial1 φ) S ∧ ContinuousOn (partial2 φ) S ∧
      ContinuousOn (partial11 φ) S ∧ ContinuousOn (partial12 φ) S ∧
      ContinuousOn (partial22 φ) S := by
  refine ⟨fun x hx => (contDiffAt_partial1 (hφ x hx)).continuousAt.continuousWithinAt,
    fun x hx => (contDiffAt_partial2 (hφ x hx)).continuousAt.continuousWithinAt, ?_, ?_, ?_⟩
  · intro x hx
    have hfun : partial11 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e1 (fderiv ℝ (partial1 φ) z) :=
      funext fun z => partial11_def φ z
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.continuousAt.comp
      ((contDiffAt_partial1 (hφ x hx)).continuousAt_fderiv (by norm_num))).continuousWithinAt
  · intro x hx
    have hfun : partial12 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ (partial1 φ) z) :=
      funext fun z => partial12_def φ z
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.continuousAt.comp
      ((contDiffAt_partial1 (hφ x hx)).continuousAt_fderiv (by norm_num))).continuousWithinAt
  · intro x hx
    have hfun : partial22 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ (partial2 φ) z) :=
      funext fun z => partial22_def φ z
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.continuousAt.comp
      ((contDiffAt_partial2 (hφ x hx)).continuousAt_fderiv (by norm_num))).continuousWithinAt

private lemma exists_elliptic_bounds {γ c₀ a b : ℝ} {n x_s u_sub φ_b : ℝ → ℝ} {φp : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric a b n)
    (hxs_per : Function.Periodic x_s (2 * Real.pi)) (hxs_cont : Continuous x_s)
    (hxs_mem : ∀ y : ℝ, a < x_s y ∧ x_s y < b)
    (hu_sub_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 u_sub t)
    (hu_sub_mem : ∀ t ∈ Set.Icc a b, u_sub t ∈ Set.Ioo 0 (critSonicSpeed γ c₀))
    (hφb_deriv : ∀ t ∈ Set.Icc a b, deriv φ_b t = u_sub t)
    (hφp_per : Periodic2 φp)
    (hφp_cd : ∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 2 φp x) :
    ∃ lam > 0, ∃ Λ B : ℝ,
      (∀ x ∈ downstreamRegion b x_s, lam ≤ ellipticA11 γ c₀ n φ_b x) ∧
      (∀ x ∈ downstreamRegion b x_s, lam ≤ ellipticA22 γ c₀ φ_b x) ∧
      (∀ x ∈ downstreamRegion b x_s, ellipticA11 γ c₀ n φ_b x ≤ Λ) ∧
      (∀ x ∈ downstreamRegion b x_s, ellipticA22 γ c₀ φ_b x ≤ Λ) ∧
      (∀ x ∈ downstreamRegion b x_s, |ellipticB1 γ c₀ n φ_b φp x| ≤ B) ∧
      (∀ x ∈ downstreamRegion b x_s, |ellipticB2 γ c₀ n φ_b φp x| ≤ B) := by
  obtain ⟨hab, hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  have hIcc_ne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  have hu_sub_cont : ContinuousOn u_sub (Set.Icc a b) :=
    fun t ht => (hu_sub_cd t ht).continuousAt.continuousWithinAt
  have hn_cont : ContinuousOn n (Set.Icc a b) :=
    fun t ht => (hn_cd t ht).continuousAt.continuousWithinAt
  have hnd_cont : ContinuousOn (deriv n) (Set.Icc a b) := fun t ht =>
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      ((hn_cd t ht).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
      ).continuousWithinAt
  have hdown_Icc : ∀ x ∈ closedDownstream b x_s, x 0 ∈ Set.Icc a b := fun x hx => by
    have hxd := mem_closedDownstream.mp hx
    exact ⟨(hxs_mem (x 1)).1.le.trans hxd.1, hxd.2⟩
  let f22 : ℝ → ℝ := fun t => sonicSpeedSq γ c₀ ((u_sub t) ^ 2)
  let f11 : ℝ → ℝ := fun t => (n t) ^ 2 * (f22 t - (u_sub t) ^ 2)
  have hf22_cont : ContinuousOn f22 (Set.Icc a b) := by
    have heq : f22 = fun t => c₀ ^ 2 - (γ - 1) / 2 * (u_sub t) ^ 2 :=
      funext fun _ => sonicSpeedSq_def ..
    rw [heq]; exact continuousOn_const.sub (continuousOn_const.mul (hu_sub_cont.pow 2))
  have hf11_cont : ContinuousOn f11 (Set.Icc a b) :=
    (hn_cont.pow 2).mul (hf22_cont.sub (hu_sub_cont.pow 2))
  obtain ⟨t11_min, ht11_min, h11_lo⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hf11_cont
  obtain ⟨t11_max, _, h11_hi⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hf11_cont
  obtain ⟨t22_min, ht22_min, h22_lo⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hf22_cont
  obtain ⟨t22_max, _, h22_hi⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hf22_cont
  have hf11_pos : 0 < f11 t11_min := by
    have hu := hu_sub_mem t11_min ht11_min
    have hgt : (u_sub t11_min) ^ 2 < sonicSpeedSq γ c₀ ((u_sub t11_min) ^ 2) :=
      (sonicSpeedSq_gt_iff_lt_crit hγ).mpr (by nlinarith [hu.1, hu.2])
    exact mul_pos (sq_pos_of_pos (hn_pos t11_min ht11_min)) (by linarith)
  have hf22_pos : 0 < f22 t22_min := by
    have hu := hu_sub_mem t22_min ht22_min
    have hlt : u_sub t22_min < maxSpeed γ c₀ := hu.2.trans (critSonicSpeed_lt_maxSpeed hγ hc₀)
    exact sonicSpeedSq_pos_of_lt_maxSpeed hγ (by nlinarith [hu.1])
  -- Continuity and periodicity of drift coefficients on `closedDownstream b x_s`.
  have hproj0 : Continuous (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have ⟨hp1_c, hp2_c, hp11_c, hp12_c, hp22_c⟩ := continuousOn_partials_of_contDiffAt_two hφp_cd
  have hn_c := hn_cont.comp hproj0.continuousOn hdown_Icc
  have hnd_c := hnd_cont.comp hproj0.continuousOn hdown_Icc
  have hub_c : ContinuousOn (fun x : E2 => deriv φ_b (x 0)) (closedDownstream b x_s) :=
    (hu_sub_cont.comp hproj0.continuousOn hdown_Icc).congr fun x hx =>
      hφb_deriv (x 0) (hdown_Icc x hx)
  have hcb2_c : ContinuousOn (fun x : E2 => sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2))
      (closedDownstream b x_s) := by
    have heq : (fun x : E2 => sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2)) =
        fun x => c₀ ^ 2 - (γ - 1) / 2 * (deriv φ_b (x 0)) ^ 2 :=
      funext fun _ => sonicSpeedSq_def ..
    rw [heq]; exact continuousOn_const.sub (continuousOn_const.mul (hub_c.pow 2))
  have hb1_cont : ContinuousOn (fun x => |ellipticB1 γ c₀ n φ_b φp x|)
      (closedDownstream b x_s) := by
    have hfun : ellipticB1 γ c₀ n φ_b φp = fun x =>
        (-((γ + 1) / 2)) * (n (x 0)) ^ 2 * (deriv φ_b (x 0) + partial1 φp x) * partial11 φp x
          - (γ - 1) / 2 * (deriv φ_b (x 0) + partial1 φp x) * partial22 φp x
          + n (x 0) * deriv n (x 0) *
              (sonicSpeedSq γ c₀ ((deriv φ_b (x 0)) ^ 2)
                - (γ - 1) / 2 * partial1 φp x * (deriv φ_b (x 0) + partial1 φp x)) :=
      funext fun _ => ellipticB1_def ..
    rw [hfun]
    exact (((((continuousOn_const.mul (hn_c.pow 2)).mul (hub_c.add hp1_c)).mul hp11_c).sub
      ((continuousOn_const.mul (hub_c.add hp1_c)).mul hp22_c)).add
      ((hn_c.mul hnd_c).mul
        (hcb2_c.sub ((continuousOn_const.mul hp1_c).mul (hub_c.add hp1_c))))).abs
  have hb2_cont : ContinuousOn (fun x => |ellipticB2 γ c₀ n φ_b φp x|)
      (closedDownstream b x_s) := by
    have hfun : ellipticB2 γ c₀ n φ_b φp = fun x =>
        (-((γ - 1) / 2)) * partial2 φp x * partial11 φp x
          - (γ + 1) / 2 * (partial2 φp x / (n (x 0)) ^ 2) * partial22 φp x
          - 2 * partial1 φp x * partial12 φp x
          + deriv n (x 0) / n (x 0) * ((3 - γ) / 2) * partial1 φp x * partial2 φp x :=
      funext fun _ => ellipticB2_def ..
    rw [hfun]
    have hn_ne : ∀ x ∈ closedDownstream b x_s, n (x 0) ≠ 0 :=
      fun x hx => (hn_pos (x 0) (hdown_Icc x hx)).ne'
    exact (((((continuousOn_const.mul hp2_c).mul hp11_c).sub
      ((continuousOn_const.mul (hp2_c.div (hn_c.pow 2) fun x hx => pow_ne_zero 2 (hn_ne x hx))).mul
        hp22_c)).sub ((continuousOn_const.mul hp1_c).mul hp12_c)).add
      ((((hnd_c.div hn_c hn_ne).mul continuousOn_const).mul hp1_c).mul hp2_c)).abs
  have hb1_per : Periodic2 (fun x => |ellipticB1 γ c₀ n φ_b φp x|) :=
    (periodic2_def _).mpr fun x => by
      simp only [ellipticB1_def, shift2_zero,
        (periodic2_def _).mp (periodic2_partial1' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial11' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial22' hφp_per) x]
  have hb2_per : Periodic2 (fun x => |ellipticB2 γ c₀ n φ_b φp x|) :=
    (periodic2_def _).mpr fun x => by
      simp only [ellipticB2_def, shift2_zero,
        (periodic2_def _).mp (periodic2_partial1' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial2' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial11' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial12' hφp_per) x,
        (periodic2_def _).mp (periodic2_partial22' hφp_per) x]
  obtain ⟨_, ⟨qb1, _, hqb1⟩⟩ :=
    exists_min_max_on_closedDownstream hxs_per hxs_cont hxs_mem hb1_per hb1_cont
  obtain ⟨_, ⟨qb2, _, hqb2⟩⟩ :=
    exists_min_max_on_closedDownstream hxs_per hxs_cont hxs_mem hb2_per hb2_cont
  refine ⟨min (f11 t11_min) (f22 t22_min), lt_min hf11_pos hf22_pos,
    max (f11 t11_max) (f22 t22_max),
    max |ellipticB1 γ c₀ n φ_b φp qb1| |ellipticB2 γ c₀ n φ_b φp qb2|, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have ht := hdown_Icc x (downstream_mem_closed hx)
    rw [ellipticA11_def, hφb_deriv (x 0) ht]; exact (min_le_left _ _).trans (h11_lo ht)
  · intro x hx
    have ht := hdown_Icc x (downstream_mem_closed hx)
    rw [ellipticA22_def, hφb_deriv (x 0) ht]; exact (min_le_right _ _).trans (h22_lo ht)
  · intro x hx
    have ht := hdown_Icc x (downstream_mem_closed hx)
    rw [ellipticA11_def, hφb_deriv (x 0) ht]; exact (h11_hi ht).trans (le_max_left _ _)
  · intro x hx
    have ht := hdown_Icc x (downstream_mem_closed hx)
    rw [ellipticA22_def, hφb_deriv (x 0) ht]; exact (h22_hi ht).trans (le_max_right _ _)
  · exact fun x hx => (hqb1 (downstream_mem_closed hx)).trans (le_max_left _ _)
  · exact fun x hx => (hqb2 (downstream_mem_closed hx)).trans (le_max_right _ _)

private lemma eq_const_on_closedDownstream_of_downstream {b c : ℝ} {x_s : ℝ → ℝ} {ψ : E2 → ℝ}
    (hxs_lt : ∀ y : ℝ, x_s y < b)
    (hψ_cont : ∀ x ∈ closedDownstream b x_s, ContinuousAt ψ x)
    (hconst : ∀ x ∈ downstreamRegion b x_s, ψ x = c) :
    ∀ x ∈ closedDownstream b x_s, ψ x = c := by
  intro x hx
  have hxd := mem_closedDownstream.mp hx
  let m : ℝ := (x_s (x 1) + b) / 2
  let seq : ℕ → E2 := fun k =>
    mkE2 ((1 - 1 / ((k : ℝ) + 2)) * x 0 + (1 / ((k : ℝ) + 2)) * m) (x 1)
  have hseq_mem : ∀ k : ℕ, seq k ∈ downstreamRegion b x_s := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk
    have hε1 : 1 / ((k : ℝ) + 2) < 1 :=
      (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hm1 : x_s (x 1) < m := by dsimp [m]; linarith [hxs_lt (x 1)]
    have hm2 : m < b := by dsimp [m]; linarith [hxs_lt (x 1)]
    simp only [mem_downstreamRegion, seq, mkE2_zero, mkE2_one]
    constructor <;> nlinarith [hxd.1, hxd.2]
  have htend_inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
      dsimp only [Function.comp_def]; push_cast; ring
  have htend_fst : Tendsto
      (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) * x 0 + (1 / ((k : ℝ) + 2)) * m)
      atTop (𝓝 (x 0)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul_const (x 0)).add
      (htend_inv.mul_const m)
  have htend_seq : Tendsto seq atTop (𝓝 x) := by
    have hmk : Continuous (fun t : ℝ => mkE2 t (x 1)) := by
      have heq : (fun t : ℝ => mkE2 t (x 1)) = fun t => t • e1 + (x 1) • e2 :=
        funext fun t => mkE2_eq_add _ _
      rw [heq]; exact (continuous_id.smul continuous_const).add continuous_const
    have hc : Tendsto ((fun t => mkE2 t (x 1)) ∘
        fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) * x 0 + (1 / ((k : ℝ) + 2)) * m)
        atTop (𝓝 (mkE2 (x 0) (x 1))) := hmk.continuousAt.tendsto.comp htend_fst
    rw [mkE2_eta] at hc
    exact hc
  have hψ_tend : Tendsto (fun k => ψ (seq k)) atTop (𝓝 (ψ x)) :=
    (hψ_cont x hx).tendsto.comp htend_seq
  rw [show (fun k => ψ (seq k)) = fun _ => c from funext fun k => hconst _ (hseq_mem k)] at hψ_tend
  exact tendsto_nhds_unique hψ_tend tendsto_const_nhds

/-- Elliptic comparison uniqueness theorem for transonic shock solutions on `[a, b] × S¹`.

Given a transonic shock solution `(x_s, φ)` whose upstream part agrees up to an additive constant
with a 1D supersonic background profile `φ_sup`, and a matching 1D subsonic background branch
`u_sub` satisfying the Rankine-Hugoniot flux identity and the potential flow PDE, the exit speed
`c₁` must equal `u_sub b`, the shock curve `x_s` must be constant `x_s ≡ x_b ∈ (a, b)`, and `φ`
must coincide on the closed downstream region with the corresponding 1D subsonic potential. -/
theorem elliptic_comparison_uniqueness {γ c₀ a b u₀ c₁ : ℝ}
    {n x_s u_sup u_sub φ_sup : ℝ → ℝ} {φ : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric a b n)
    (hc₁ : c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀))
    (hsol : IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ)
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 u_sub t)
    (hspeeds : ∀ t ∈ Set.Icc a b,
      u_sub t ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
        u_sup t ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hflux : ∀ t ∈ Set.Icc a b, massFlux γ c₀ (u_sub t) = massFlux γ c₀ (u_sup t))
    (hpde_b : ∀ x_b ∈ Set.Ioo a b, ∀ x ∈ nozzleStrip a b,
      potentialFlowOp γ c₀ n (fun z => φ_sup x_b + ∫ s in x_b..(z 0), u_sub s) x = 0)
    (hup : ∀ x ∈ closedUpstream a x_s, φ x - φ_sup (x 0) = φ (mkE2 a 0) - φ_sup a) :
    c₁ = u_sub b ∧
      ∃ x_b ∈ Set.Ioo a b,
        (∀ y : ℝ, x_s y = x_b) ∧
        ∀ x ∈ closedDownstream b x_s,
          φ x = (φ_sup x_b + (φ (mkE2 a 0) - φ_sup a)) + ∫ s in x_b..(x 0), u_sub s := by
  obtain ⟨hab, _hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  obtain ⟨hxs_per, hxs_cd, hxs_mem, _hφ_per, _hφ_cont, φm, φp,
    _hφm_per, hφp_per, hφm_cd, hφp_cd, hEq_m, hEq_p,
    _hφm_sup, hφp_sub, _hφm_pde, hφp_pde, _hφm_in, hφp_exit,
    _hφm_nonneg, hφp_nonneg, hrh⟩ := (isTransonicShockSolution_iff ..).mp hsol
  have hxs_Icc : ∀ y : ℝ, x_s y ∈ Set.Icc a b := fun y => ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩
  have hxs_cont : Continuous x_s := hxs_cd.continuous
  set C : ℝ := φ (mkE2 a 0) - φ_sup a
  have hup_m : ∀ x ∈ closedUpstream a x_s, φm x = φ_sup (x 0) + C := fun x hx => by
    have h1 := hup x hx; rw [hEq_m hx] at h1; linarith
  have hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y) := fun y => by
    rw [← hEq_m (mkE2_mem_closedUpstream (hxs_mem y).1.le le_rfl),
      hEq_p (mkE2_mem_closedDownstream le_rfl (hxs_mem y).2.le)]
  -- Global minimizer `y₀` of `x_s` and comparison function `ψ(x) = φ_b(x¹) - φp(x)`.
  obtain ⟨y₀, hy₀_min⟩ := exists_global_min_periodic hxs_per hxs_cont
  set x_b : ℝ := x_s y₀ with hxb_def
  have hxb_Ioo : x_b ∈ Set.Ioo a b := hxs_mem y₀
  have hxb_Icc : x_b ∈ Set.Icc a b := ⟨hxb_Ioo.1.le, hxb_Ioo.2.le⟩
  have hy₀_crit : deriv x_s y₀ = 0 :=
    ((isMinOn_univ_iff.mpr hy₀_min).isLocalMin Filter.univ_mem).deriv_eq_zero
  let φ_b : ℝ → ℝ := fun t => (φ_sup x_b + C) + ∫ s in x_b..t, u_sub s
  let ψ : E2 → ℝ := fun x => φ_b (x 0) - φp x
  have hφb_prop : ∀ t ∈ Set.Icc a b, HasDerivAt φ_b (u_sub t) t ∧ ContDiffAt ℝ 2 φ_b t :=
    fun t ht => phiB_hasDerivAt_and_contDiffAt hxb_Icc hu_sub_cd ht
  have hφb_deriv : ∀ t ∈ Set.Icc a b, deriv φ_b t = u_sub t := fun t ht => (hφb_prop t ht).1.deriv
  have hu_sub_cont : ContinuousOn u_sub (Set.Icc a b) :=
    fun t ht => (hu_sub_cd t ht).continuousAt.continuousWithinAt
  have hord : ∀ t ∈ Set.Icc a b, u_sub t < critSonicSpeed γ c₀ ∧ critSonicSpeed γ c₀ < u_sup t :=
    fun t ht => ⟨(hspeeds t ht).1.2, (hspeeds t ht).2.1⟩
  have hdown_Icc : ∀ x ∈ closedDownstream b x_s, x 0 ∈ Set.Icc a b := fun x hx => by
    have hxd := mem_closedDownstream.mp hx
    exact ⟨(hxs_mem (x 1)).1.le.trans hxd.1, hxd.2⟩
  have hψ_cd : ∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 2 ψ x := fun x hx =>
    (contDiffAt_of_comp_fst (hφb_prop (x 0) (hdown_Icc x hx)).2).sub (hφp_cd x hx)
  have hψ_per : Periodic2 ψ := (periodic2_def _).mpr fun x => by
    simp only [ψ, shift2_zero, (periodic2_def φp).mp hφp_per x]
  have hψ_cont : ContinuousOn ψ (closedDownstream b x_s) :=
    fun x hx => (hψ_cd x hx).continuousAt.continuousWithinAt
  have hLψ : ∀ x ∈ downstreamRegion b x_s,
      ellipticA11 γ c₀ n φ_b x * partial11 ψ x + ellipticA22 γ c₀ φ_b x * partial22 ψ x
        + ellipticB1 γ c₀ n φ_b φp x * partial1 ψ x
        + ellipticB2 γ c₀ n φ_b φp x * partial2 ψ x = 0 := by
    intro x hx
    have hx_cl := downstream_mem_closed hx
    have hφb_pde : potentialFlowOp γ c₀ n (fun z => φ_b (z 0)) x = 0 := by
      have hfun : (fun z : E2 => φ_b (z 0)) =
          fun z => (φ_sup x_b + ∫ s in x_b..(z 0), u_sub s) + C :=
        funext fun _ => by dsimp [φ_b]; ring
      rw [hfun, potentialFlowOp_add_const]
      exact hpde_b x_b hxb_Ioo x (mem_nozzleStrip.mpr (hdown_Icc x hx_cl))
    exact linearized_elliptic_eq hφb_pde (hφp_pde x hx)
      (hφb_prop (x 0) (hdown_Icc x hx_cl)).2 (hφp_cd x hx_cl)
      (hn_pos (x 0) (hdown_Icc x hx_cl)).ne'
  obtain ⟨lam, hlam, Λ, B, ha11_lo, ha22_lo, ha11_hi, ha22_hi, hb1_bd, hb2_bd⟩ :=
    exists_elliptic_bounds hγ hc₀ hn hxs_per hxs_cont hxs_mem hu_sub_cd
      (fun t ht => (hspeeds t ht).1) hφb_deriv hφp_per hφp_cd
  -- Prove `ψ` is constant on `downstreamRegion b x_s` via Case 1 (`c₁ ≤ u_sub b`) and Case 2.
  have hψ_const_open : ∃ c : ℝ, ∀ x ∈ downstreamRegion b x_s, ψ x = c := by
    by_contra hnc
    obtain ⟨⟨p_min, hpmin_cl, hpmin⟩, ⟨p_max, hpmax_cl, hpmax⟩⟩ :=
      exists_min_max_on_closedDownstream hxs_per hxs_cont hxs_mem hψ_per hψ_cont
    by_cases hcase : c₁ ≤ u_sub b
    · -- Case 1: `c₁ ≤ u_sub b` (analyze the global minimum `p_min`).
      have hstrict_min : ∀ x ∈ downstreamRegion b x_s, ψ p_min < ψ x := fun x hx => by
        by_contra hle; push Not at hle
        have heq : ψ x = ψ p_min := le_antisymm hle (hpmin (downstream_mem_closed hx))
        have hconst := strongMinPrinciple_downstream hxs_per hxs_cont (fun y => (hxs_mem y).2)
          hx hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz)) hLψ
          (fun z hz => by change ψ x ≤ ψ z; rw [heq]; exact hpmin (downstream_mem_closed hz))
        exact hnc ⟨ψ x, fun z hz => hconst hz⟩
      have hbdry : p_min 0 = b ∨ p_min 0 = x_s (p_min 1) := by
        by_contra hneither; push Not at hneither
        have hpd := mem_closedDownstream.mp hpmin_cl
        exact lt_irrefl _ (hstrict_min p_min (mem_downstreamRegion.mpr
          ⟨lt_of_le_of_ne hpd.1 (Ne.symm hneither.2), lt_of_le_of_ne hpd.2 hneither.1⟩))
      rcases hbdry with h_exit | h_shock
      · -- Subcase 1a: minimum on `Σ₁`.
        set y₁ := p_min 1
        have hpmin_eq : p_min = mkE2 b y₁ := by rw [← h_exit, mkE2_eta]
        obtain ⟨R, hR, hball, hsphere⟩ :=
          interiorBall_exitBoundary hxs_per hxs_cont (fun y => (hxs_mem y).2) y₁
        have hhopf := hopfLemma_ball_min hR hball (hpmin_eq ▸ hsphere)
          hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz))
          ((hψ_cd p_min hpmin_cl).differentiableAt (by norm_num))
          hLψ (fun z hz => hstrict_min z (hball hz))
        have hdir : R⁻¹ • (p_min - mkE2 (b - R) y₁) = e1 := by
          rw [hpmin_eq]; ext i; fin_cases i <;> simp [hR.ne']
        rw [hdir, ← partial1_def] at hhopf
        have hΦb_cd := contDiffAt_of_comp_fst (x := p_min)
          (hφb_prop (p_min 0) (hdown_Icc p_min hpmin_cl)).2
        have hp1_psi : partial1 ψ p_min = u_sub b - partial1 φp p_min := by
          rw [partial1_sub (hΦb_cd.differentiableAt (by norm_num))
              ((hφp_cd p_min hpmin_cl).differentiableAt (by norm_num)),
            partial1_of_comp_fst
              ((hφb_prop (p_min 0) (hdown_Icc p_min hpmin_cl)).2.of_le (by norm_num)),
            hφb_deriv (p_min 0) (hdown_Icc p_min hpmin_cl), h_exit]
        have hmg := hφp_exit y₁
        rw [← hpmin_eq, metricGradSq_def] at hmg
        have hsq_le : (partial1 φp p_min) ^ 2 ≤ c₁ ^ 2 := by
          have : 0 ≤ (partial2 φp p_min) ^ 2 / (n (p_min 0)) ^ 2 := by positivity
          linarith
        have hnn : 0 ≤ partial1 φp p_min := hpmin_eq ▸ hφp_nonneg y₁
        have hle_c1 : partial1 φp p_min ≤ c₁ := by nlinarith [hc₁.1]
        linarith
      · -- Subcase 1b: minimum on `S`.
        set y_hat := p_min 1
        have hpmin_eq : p_min = mkE2 (x_s y_hat) y_hat := by rw [← h_shock, mkE2_eta]
        have hmax_xs : ∀ y : ℝ, x_s y ≤ x_s y_hat := fun y => by
          by_contra hlt; push Not at hlt
          have hanti := psi_on_shock_strictAnti hxb_Icc hxs_Icc hφsup hu_sub_cont hord
            hup_m hmatch hlt
          have hle : ψ p_min ≤ ψ (mkE2 (x_s y) y) :=
            hpmin (mkE2_mem_closedDownstream le_rfl (hxs_mem y).2.le)
          rw [hpmin_eq] at hle; dsimp only [ψ, φ_b] at hle; simp only [mkE2_zero] at hle
          linarith
        have hcrit : deriv x_s y_hat = 0 :=
          ((isMaxOn_univ_iff.mpr hmax_xs).isLocalMax Filter.univ_mem).deriv_eq_zero
        have hm_cl : mkE2 (x_s y_hat) y_hat ∈ closedUpstream a x_s :=
          mkE2_mem_closedUpstream (hxs_mem y_hat).1.le le_rfl
        have hgrad0 := grad_psi_eq_zero_at_shock_critical hγ hc₀ (hxs_mem y_hat).1
          (hxs_cd.differentiable (by norm_num) y_hat) hcrit
          ((hφm_cd _ hm_cl).differentiableAt (by norm_num))
          ((hφp_cd _ (hpmin_eq ▸ hpmin_cl)).differentiableAt (by norm_num))
          (hφb_prop (x_s y_hat) (hxs_Icc y_hat)).1 (hφsup (x_s y_hat) (hxs_Icc y_hat)).2
          hmatch hup_m (fun y => (hxs_mem y).1)
          (hspeeds (x_s y_hat) (hxs_Icc y_hat)).1 (hflux (x_s y_hat) (hxs_Icc y_hat))
          (hφp_sub _ (hpmin_eq ▸ hpmin_cl)) (hrh y_hat)
        obtain ⟨R, hR, hball, hsphere⟩ := interiorBall_shock_of_isMax hmax_xs (hxs_mem y_hat).2
        have hhopf := hopfLemma_ball_min hR hball (hpmin_eq ▸ hsphere)
          hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz))
          ((hψ_cd p_min hpmin_cl).differentiableAt (by norm_num))
          hLψ (fun z hz => hstrict_min z (hball hz))
        have hdir : R⁻¹ • (p_min - mkE2 (x_s y_hat + R) y_hat) = -e1 := by
          rw [hpmin_eq]; ext i; fin_cases i <;> simp [hR.ne']
        rw [hdir, map_neg, ← partial1_def, hpmin_eq] at hhopf
        linarith [hgrad0.1]
    · -- Case 2: `u_sub b < c₁` (analyze the global maximum `p_max`).
      push Not at hcase
      have hstrict_max : ∀ x ∈ downstreamRegion b x_s, ψ x < ψ p_max := fun x hx => by
        by_contra hge; push Not at hge
        have heq : ψ x = ψ p_max := le_antisymm (hpmax (downstream_mem_closed hx)) hge
        have hconst := strongMaxPrinciple_downstream hxs_per hxs_cont (fun y => (hxs_mem y).2)
          hx hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz)) hLψ
          (fun z hz => by change ψ z ≤ ψ x; rw [heq]; exact hpmax (downstream_mem_closed hz))
        exact hnc ⟨ψ x, fun z hz => hconst hz⟩
      have hbdry : p_max 0 = b ∨ p_max 0 = x_s (p_max 1) := by
        by_contra hneither; push Not at hneither
        have hpd := mem_closedDownstream.mp hpmax_cl
        exact lt_irrefl _ (hstrict_max p_max (mem_downstreamRegion.mpr
          ⟨lt_of_le_of_ne hpd.1 (Ne.symm hneither.2), lt_of_le_of_ne hpd.2 hneither.1⟩))
      rcases hbdry with h_exit | h_shock
      · -- Subcase 2a: maximum on `Σ₁`.
        set y₁ := p_max 1
        have hpmax_eq : p_max = mkE2 b y₁ := by rw [← h_exit, mkE2_eta]
        have hy₁_max : IsMaxOn (fun y => ψ (mkE2 b y)) Set.univ y₁ := fun y _ => by
          simpa [← hpmax_eq] using hpmax (mkE2_mem_closedDownstream (hxs_mem y).2.le le_rfl)
        have hderiv_y₁ : deriv (fun y => ψ (mkE2 b y)) y₁ = 0 :=
          (hy₁_max.isLocalMax Filter.univ_mem).deriv_eq_zero
        have hp2_psi : partial2 ψ p_max = 0 := by
          simpa [h_exit, y₁, hderiv_y₁] using
            partial2_eq_deriv ((hψ_cd p_max hpmax_cl).differentiableAt (by norm_num))
        have hΦb_cd := contDiffAt_of_comp_fst (x := p_max)
          (hφb_prop (p_max 0) (hdown_Icc p_max hpmax_cl)).2
        have hp2_p : partial2 φp p_max = 0 := by
          rw [partial2_sub (hΦb_cd.differentiableAt (by norm_num))
              ((hφp_cd p_max hpmax_cl).differentiableAt (by norm_num)),
            partial2_of_comp_fst
              ((hφb_prop (p_max 0) (hdown_Icc p_max hpmax_cl)).2.of_le (by norm_num))] at hp2_psi
          linarith
        have hmg := hφp_exit y₁
        rw [← hpmax_eq, metricGradSq_def, hp2_p] at hmg
        have hsq_eq : (partial1 φp p_max) ^ 2 = c₁ ^ 2 := by
          linarith [show (0 : ℝ) ^ 2 / (n (p_max 0)) ^ 2 = 0 by ring]
        have hp1_p : partial1 φp p_max = c₁ := by nlinarith [hc₁.1, hpmax_eq ▸ hφp_nonneg y₁]
        have hp1_psi : partial1 ψ p_max = u_sub b - c₁ := by
          rw [partial1_sub (hΦb_cd.differentiableAt (by norm_num))
              ((hφp_cd p_max hpmax_cl).differentiableAt (by norm_num)),
            partial1_of_comp_fst
              ((hφb_prop (p_max 0) (hdown_Icc p_max hpmax_cl)).2.of_le (by norm_num)),
            hφb_deriv (p_max 0) (hdown_Icc p_max hpmax_cl), h_exit, hp1_p]
        obtain ⟨R, hR, hball, hsphere⟩ :=
          interiorBall_exitBoundary hxs_per hxs_cont (fun y => (hxs_mem y).2) y₁
        have hhopf := hopfLemma_ball_max hR hball (hpmax_eq ▸ hsphere)
          hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz))
          ((hψ_cd p_max hpmax_cl).differentiableAt (by norm_num))
          hLψ (fun z hz => hstrict_max z (hball hz))
        have hdir : R⁻¹ • (p_max - mkE2 (b - R) y₁) = e1 := by
          rw [hpmax_eq]; ext i; fin_cases i <;> simp [hR.ne']
        rw [hdir, ← partial1_def, hp1_psi] at hhopf
        linarith
      · -- Subcase 2b: maximum on `S` (attained at `(x_b, y₀)`).
        set y₁ := p_max 1
        have hpmax_eq : p_max = mkE2 (x_s y₁) y₁ := by rw [← h_shock, mkE2_eta]
        set p₀ := mkE2 (x_s y₀) y₀
        have hp0_up : p₀ ∈ closedUpstream a x_s :=
          mkE2_mem_closedUpstream (hxs_mem y₀).1.le le_rfl
        have hp0_dn : p₀ ∈ closedDownstream b x_s :=
          mkE2_mem_closedDownstream le_rfl (hxs_mem y₀).2.le
        have hψ_p0 : ψ p₀ = 0 := by
          dsimp only [ψ, φ_b, p₀]; simp only [mkE2_zero]
          exact (psi_on_shock_eq_zero_iff rfl hxs_Icc hy₀_min hφsup hu_sub_cont hord
            hup_m hmatch).mpr rfl
        have hψ_pmax_le : ψ p_max ≤ 0 := by
          rw [hpmax_eq]; dsimp only [ψ, φ_b]; simp only [mkE2_zero]
          exact psi_on_shock_nonpos hxb_Icc hxs_Icc hy₀_min hφsup hu_sub_cont hord
            hup_m hmatch y₁
        have hψ_pmax_eq : ψ p_max = 0 := le_antisymm hψ_pmax_le (hψ_p0 ▸ hpmax hp0_dn)
        have hstrict_p0 : ∀ x ∈ downstreamRegion b x_s, ψ x < ψ p₀ := fun x hx => by
          rw [hψ_p0, ← hψ_pmax_eq]; exact hstrict_max x hx
        have hgrad0 := grad_psi_eq_zero_at_shock_critical hγ hc₀ (hxs_mem y₀).1
          (hxs_cd.differentiable (by norm_num) y₀) hy₀_crit
          ((hφm_cd p₀ hp0_up).differentiableAt (by norm_num))
          ((hφp_cd p₀ hp0_dn).differentiableAt (by norm_num))
          (hφb_prop (x_s y₀) (hxs_Icc y₀)).1 (hφsup (x_s y₀) (hxs_Icc y₀)).2
          hmatch hup_m (fun y => (hxs_mem y).1)
          (hspeeds (x_s y₀) (hxs_Icc y₀)).1 (hflux (x_s y₀) (hxs_Icc y₀))
          (hφp_sub p₀ hp0_dn) (hrh y₀)
        have hp1_m0 := partial1_upstream_eq_on_shock (hxs_mem y₀).1
          ((hφm_cd p₀ hp0_up).differentiableAt (by norm_num)) (hφsup x_b hxb_Icc).2 hup_m
        have hp0_cd_b : ContDiffAt ℝ 2 φ_b (p₀ 0) := by
          simpa [p₀, hxb_def] using (hφb_prop x_b hxb_Icc).2
        have hp1_p0 : partial1 φp p₀ = u_sub x_b := by
          have h1 := hgrad0.1
          rw [partial1_sub ((contDiffAt_of_comp_fst hp0_cd_b).differentiableAt (by norm_num))
              ((hφp_cd p₀ hp0_dn).differentiableAt (by norm_num)),
            partial1_of_comp_fst (hp0_cd_b.of_le (by norm_num)),
            mkE2_zero, hφb_deriv x_b hxb_Icc] at h1
          linarith
        have hgp1_ne : partial1 (fun z => φm z - φp z) p₀ ≠ 0 := by
          rw [partial1_sub ((hφm_cd p₀ hp0_up).differentiableAt (by norm_num))
              ((hφp_cd p₀ hp0_dn).differentiableAt (by norm_num)), hp1_m0, hp1_p0]
          linarith [(hord x_b hxb_Icc).1, (hord x_b hxb_Icc).2]
        have hquad := shock_quad_upper_at_min (g := fun z => φm z - φp z)
          ((hφm_cd p₀ hp0_up).sub (hφp_cd p₀ hp0_dn))
          (fun y => sub_eq_zero.mpr (hmatch y)) hxs_cd hy₀_crit hgp1_ne
        obtain ⟨R, hR, hball, hsphere⟩ := interiorBall_shock_of_quad_upper (hxs_mem y₀).2 hquad
        have hhopf := hopfLemma_ball_max hR hball hsphere
          hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1_bd hb2_bd
          (fun z hz => hψ_cd z (downstream_mem_closed hz))
          ((hψ_cd p₀ hp0_dn).differentiableAt (by norm_num))
          hLψ (fun z hz => hstrict_p0 z (hball hz))
        have hdir : R⁻¹ • (p₀ - mkE2 (x_s y₀ + R) y₀) = -e1 := by
          ext i; fin_cases i <;> simp [p₀, hR.ne']
        rw [hdir, map_neg, ← partial1_def] at hhopf
        linarith [hgrad0.1]
  -- Extend constancy of `ψ` to `closedDownstream b x_s` and conclude `ψ ≡ 0`, `x_s ≡ x_b`.
  obtain ⟨c, hc_open⟩ := hψ_const_open
  have hψ_const_cl := eq_const_on_closedDownstream_of_downstream (fun y => (hxs_mem y).2)
    (fun x hx => (hψ_cd x hx).continuousAt) hc_open
  have hp0_dn : mkE2 (x_s y₀) y₀ ∈ closedDownstream b x_s :=
    mkE2_mem_closedDownstream le_rfl (hxs_mem y₀).2.le
  have hc0 : c = 0 := by
    have hψ_p0 : ψ (mkE2 (x_s y₀) y₀) = 0 := by
      dsimp only [ψ, φ_b]; simp only [mkE2_zero]
      exact (psi_on_shock_eq_zero_iff rfl hxs_Icc hy₀_min hφsup hu_sub_cont hord
        hup_m hmatch).mpr rfl
    linarith [hψ_const_cl _ hp0_dn]
  have hψ_zero : ∀ x ∈ closedDownstream b x_s, φp x = φ_b (x 0) := fun x hx => by
    have h := hψ_const_cl x hx; rw [hc0] at h; dsimp only [ψ] at h; linarith
  have hxs_const : ∀ y : ℝ, x_s y = x_b := fun y => by
    have h := hψ_zero _ (mkE2_mem_closedDownstream le_rfl (hxs_mem y).2.le)
    simp only [φ_b, mkE2_zero] at h
    exact (psi_on_shock_eq_zero_iff rfl hxs_Icc hy₀_min hφsup hu_sub_cont hord
      hup_m hmatch).mp (by linarith)
  have hb_dn : mkE2 b 0 ∈ closedDownstream b x_s :=
    mkE2_mem_closedDownstream (hxs_mem 0).2.le le_rfl
  have hp1_exit : partial1 φp (mkE2 b 0) = u_sub b := by
    have hd1 := (hasDerivAt_comp_fst
      ((hφp_cd (mkE2 b 0) hb_dn).differentiableAt (by norm_num))).hasDerivWithinAt
        (s := Set.Icc x_b b)
    have hd2 := (hφb_prop b (Set.right_mem_Icc.mpr hab.le)).1.hasDerivWithinAt (s := Set.Icc x_b b)
    have heq : Set.EqOn φ_b (fun t => φp (mkE2 t 0)) (Set.Icc x_b b) := fun t ht => by
      have hmem : mkE2 t 0 ∈ closedDownstream b x_s := by
        simp only [mem_closedDownstream, mkE2_zero, mkE2_one, hxs_const 0]; exact ht
      simpa [mkE2_zero] using (hψ_zero _ hmem).symm
    exact UniqueDiffWithinAt.eq_deriv _
      (uniqueDiffOn_Icc hxb_Ioo.2 _ (Set.right_mem_Icc.mpr hxb_Ioo.2.le))
      (hd1.congr heq (heq ⟨hxb_Ioo.2.le, le_rfl⟩)) hd2
  have hp2_exit : partial2 φp (mkE2 b 0) = 0 := by
    have hd1 := hasDerivAt_comp_snd ((hφp_cd (mkE2 b 0) hb_dn).differentiableAt (by norm_num))
    have hconst_y : (fun s => φp (mkE2 b s)) = fun _ => φ_b b := funext fun s => by
      simpa [mkE2_zero] using hψ_zero _ (mkE2_mem_closedDownstream (hxs_mem s).2.le le_rfl)
    rw [hconst_y] at hd1
    exact hd1.unique (hasDerivAt_const (0 : ℝ) (φ_b b))
  have hc1_eq : c₁ = u_sub b := by
    have hmg := hφp_exit 0
    rw [metricGradSq_def, hp1_exit, hp2_exit] at hmg
    have hsq : (u_sub b) ^ 2 = c₁ ^ 2 := by
      linarith [show (0 : ℝ) ^ 2 / (n (mkE2 b 0 0)) ^ 2 = 0 by ring]
    nlinarith [hc₁.1, (hspeeds b (Set.right_mem_Icc.mpr hab.le)).1.1]
  exact ⟨hc1_eq, x_b, hxb_Ioo, hxs_const, fun x hx => by rw [hEq_p hx, hψ_zero x hx]⟩

/-- Variant of `elliptic_comparison_uniqueness` stated directly in terms of upstream/downstream
extension pieces `φm` and `φp` agreeing with `φ` on `closedUpstream` and `closedDownstream`. -/
theorem elliptic_comparison_uniqueness_pieces {γ c₀ a b u₀ c₁ : ℝ}
    {n x_s u_sup u_sub φ_sup : ℝ → ℝ} {φ φm φp : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hn : IsValidNozzleMetric a b n)
    (hc₁ : c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀))
    (hsol : IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ)
    (hEq_m : Set.EqOn φ φm (closedUpstream a x_s))
    (hEq_p : Set.EqOn φ φp (closedDownstream b x_s))
    (hφsup : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t ∧ HasDerivAt φ_sup (u_sup t) t)
    (hu_sub_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 u_sub t)
    (hspeeds : ∀ t ∈ Set.Icc a b,
      u_sub t ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
        u_sup t ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hflux : ∀ t ∈ Set.Icc a b, massFlux γ c₀ (u_sub t) = massFlux γ c₀ (u_sup t))
    (hpde_b : ∀ x_b ∈ Set.Ioo a b, ∀ x ∈ nozzleStrip a b,
      potentialFlowOp γ c₀ n (fun z => φ_sup x_b + ∫ s in x_b..(z 0), u_sub s) x = 0)
    (hup : ∀ x ∈ closedUpstream a x_s, φm x - φ_sup (x 0) = φm (mkE2 a 0) - φ_sup a) :
    c₁ = u_sub b ∧
      ∃ x_b ∈ Set.Ioo a b,
        (∀ y : ℝ, x_s y = x_b) ∧
        ∀ x ∈ closedDownstream b x_s,
          φp x = (φ_sup x_b + (φm (mkE2 a 0) - φ_sup a)) + ∫ s in x_b..(x 0), u_sub s := by
  have ha0_up : mkE2 a 0 ∈ closedUpstream a x_s := by
    obtain ⟨_, _, hxs_mem, _⟩ := (isTransonicShockSolution_iff ..).mp hsol
    exact mkE2_mem_closedUpstream le_rfl (hxs_mem 0).1.le
  have hup_φ : ∀ x ∈ closedUpstream a x_s, φ x - φ_sup (x 0) = φ (mkE2 a 0) - φ_sup a := fun x hx =>
    by rw [hEq_m hx, hEq_m ha0_up]; exact hup x hx
  obtain ⟨hc1, x_b, hxb, hxs_eq, hφ_eq⟩ :=
    elliptic_comparison_uniqueness hγ hc₀ hn hc₁ hsol hφsup hu_sub_cd hspeeds hflux hpde_b hup_φ
  exact ⟨hc1, x_b, hxb, hxs_eq, fun x hx => by rw [← hEq_p hx, ← hEq_m ha0_up]; exact hφ_eq x hx⟩

end Papers.arxiv_2508_16904
