module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2511_21447.SobolevFramework

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Dead-Core Counterexample to Strict Positivity Under Sign-Changing Weights

In `Kazemipoor,Ebrahimi.tex` (Section 1, lines 86–87 & Theorem 1.1; Section 3, lines 394–396 &
424–426), the authors conclude that the nontrivial nonnegative weak solutions `(u_0^±, v_0^±)`
obtained via `(|u_0^±|, |v_0^±|)` are strictly positive (`u > 0, v > 0` in `Ω`) by invoking
Trudinger's Harnack inequality (`[6]`, *Comm. Pure Appl. Math.* 20 (1967), 721–747).

When `1 < q < p` and the weights `f, g, h` change sign on `Ω`, the sublinear term
`λ f(x) |u|^{q-2} u` acts as strong absorption (`q - 1 < p - 1`) on `{x ∈ Ω | λ f(x) < 0}` and
creates a **dead core** `{x ∈ Ω | u(x) = 0}` with nonempty interior, so Trudinger's Harnack
inequality does not apply and strict positivity fails in general.

This module constructs an explicit `C^2` compactly supported 1D dead-core weak solution on
`Ω = (-2, 2)` for `p = 4, q = 2, r = s = 5, λ = μ = 1` with continuous sign-changing weights
`f = g` and `h`, proving `∃ uv₀ ∈ W^{1,4}_0(Ω)^2` such that `uv₀ ≠ 0`, `0 ≤ u₀, 0 ≤ v₀`,
`IsWeakSolutionSystem f g h 4 2 5 5 1 1 uv₀`, and `u₀ = v₀ = 0` on `{x ∈ Ω | 1 ≤ |x 0|}`.

## Main declarations

* `Papers.arxiv_2511_21447.deadCoreDomain`
* `Papers.arxiv_2511_21447.deadCoreProfile`
* `Papers.arxiv_2511_21447.deadCoreWeightF`
* `Papers.arxiv_2511_21447.deadCoreWeightH`
* `Papers.arxiv_2511_21447.exists_nonneg_weakSolution_with_deadCore`
* `Papers.arxiv_2511_21447.not_forall_strictlyPositive_of_nonneg_weakSolution`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 1 (lines 86–87, Theorem 1.1)
  and Section 3 (Theorem 3.1 lines 394–396, Theorem 3.2 lines 424–426):
  `Papers.arxiv_2511_21447.exists_nonneg_weakSolution_with_deadCore`,
  `Papers.arxiv_2511_21447.not_forall_strictlyPositive_of_nonneg_weakSolution`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section DeadCoreCounterexample

local instance instFactFour : Fact (1 ≤ ENNReal.ofReal 4) :=
  ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩

/-- The 1D open interval `Ω = (-2, 2)` represented as `Metric.ball 0 2` in
`EuclideanSpace ℝ (Fin 1)`. -/
def deadCoreDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

/-- The `C^2` compactly supported dead-core profile `u₀(x) = max(1 - x^2, 0)^3` on `ℝ`,
supported on `[-1, 1]` and strictly positive on `(-1, 1)`. -/
def deadCoreProfile (x : ℝ) : ℝ :=
  if |x| < 1 then (1 - x ^ 2) ^ 3 else 0

/-- Continuous sign-changing weight `f(x) = g(x)` matched to `deadCoreProfile` for `p = 4, q = 2,
r = s = 5, λ = μ = 1`: `648 x^2 (1 - x^2)^2 (1 - 5 x^2) - cos(π x) (1 - x^2)^{24}` on `|x| < 1`,
and `-(x^2 - 1)` on `|x| ≥ 1`. -/
def deadCoreWeightF (x : ℝ) : ℝ :=
  if |x| < 1 then
    648 * x ^ 2 * (1 - x ^ 2) ^ 2 * (1 - 5 * x ^ 2) - Real.cos (Real.pi * x) * (1 - x ^ 2) ^ 24
  else
    -(x ^ 2 - 1)

/-- Continuous sign-changing coupling weight `h(x) = 2 cos(π x)` on `ℝ`. -/
def deadCoreWeightH (x : ℝ) : ℝ :=
  2 * Real.cos (Real.pi * x)

/-- First derivative `u₀'(x) = -6 x (1 - x^2)^2` on `|x| < 1` and `0` on `|x| ≥ 1`. -/
private def deadCoreDeriv (x : ℝ) : ℝ :=
  if |x| < 1 then -6 * x * (1 - x ^ 2) ^ 2 else 0

/-- Second derivative `u₀''(x) = -6 (1 - x^2)^2 + 24 x^2 (1 - x^2)` on `|x| < 1` and `0` on
`|x| ≥ 1`. -/
private def deadCoreSecondDeriv (x : ℝ) : ℝ :=
  if |x| < 1 then -6 * (1 - x ^ 2) ^ 2 + 24 * x ^ 2 * (1 - x ^ 2) else 0

/-- Flux `|u₀'(x)|^2 u₀'(x) = (u₀'(x))^3 = -216 x^3 (1 - x^2)^6` on `|x| < 1` and `0` on
`|x| ≥ 1`. -/
private def deadCoreFlux (x : ℝ) : ℝ :=
  if |x| < 1 then -216 * x ^ 3 * (1 - x ^ 2) ^ 6 else 0

/-- Negative flux derivative `-(|u₀'|^2 u₀')'(x) = 648 x^2 (1 - x^2)^5 (1 - 5 x^2)` on `|x| < 1`
and `0` on `|x| ≥ 1`. -/
private def deadCoreNegDivFlux (x : ℝ) : ℝ :=
  if |x| < 1 then 648 * x ^ 2 * (1 - x ^ 2) ^ 5 * (1 - 5 * x ^ 2) else 0

/-- General `C^1` patching lemma at `|x| = 1` for a function `P` vanishing to second order at
`x = ±1`. -/
private lemma hasDerivAt_cutUnit {P P' : ℝ → ℝ}
    (hP : ∀ x, HasDerivAt P (P' x) x)
    (hP0 : ∀ x, |x| = 1 → P x = 0)
    (hP'0 : ∀ x, |x| = 1 → P' x = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if |t| < 1 then P t else 0) (if |x| < 1 then P' x else 0) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hev : (fun t ↦ if |t| < 1 then P t else 0) =ᶠ[𝓝 x] P := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
      simp [ht]
    simp only [hlt, ↓reduceIte]
    exact (hP x).congr_of_eventuallyEq hev
  · have hnot : ¬ |x| < 1 := not_lt.mpr heq.ge
    simp only [hnot, ↓reduceIte, hasDerivAt_iff_tendsto_slope_zero]
    have hd0 := hP x
    rw [hP'0 x heq, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero] at hd0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero
        (f := fun t : ℝ ↦ ‖t⁻¹ • ((if |x + t| < 1 then P (x + t) else 0) - 0)‖)
        (g := fun t : ℝ ↦ ‖t⁻¹ • (P (x + t) - P x)‖)
        (fun _ ↦ norm_nonneg _) (fun y : ℝ ↦ ?_) hd0)
    rw [hP0 x heq, sub_zero, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (α := ℝ) ?_ (abs_nonneg y⁻¹)
    split_ifs
    · rw [sub_zero]
    · simp
  · have hev : (fun t ↦ if |t| < 1 then P t else 0) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
      have hnot : ¬ |t| < 1 := not_lt.mpr ht.le
      simp [hnot]
    have hnot : ¬ |x| < 1 := not_lt.mpr hgt.le
    simp only [hnot, ↓reduceIte]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_one_sub_sq (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * t) t := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
    change HasDerivAt (id ^ 2) (2 * t) t
    convert (hasDerivAt_id t).pow 2 using 1
    norm_num
  convert hsq.const_sub 1 using 1
  ring

private lemma hasDerivAt_one_sub_sq_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ n)
      ((n : ℝ) * (1 - t ^ 2) ^ (n - 1) * (-2 * t)) t := by
  convert (hasDerivAt_one_sub_sq t).pow n using 1

private lemma hasDerivAt_deadCoreProfile (x : ℝ) :
    HasDerivAt deadCoreProfile (deadCoreDeriv x) x := by
  dsimp only [deadCoreProfile, deadCoreDeriv]
  refine hasDerivAt_cutUnit
    (P := fun t : ℝ ↦ (1 - t ^ 2) ^ 3)
    (P' := fun t : ℝ ↦ -6 * t * (1 - t ^ 2) ^ 2)
    (fun t ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) x
  · convert hasDerivAt_one_sub_sq_pow 3 t using 1
    ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring

private lemma hasDerivAt_deadCoreDeriv (x : ℝ) :
    HasDerivAt deadCoreDeriv (deadCoreSecondDeriv x) x := by
  dsimp only [deadCoreDeriv, deadCoreSecondDeriv]
  refine hasDerivAt_cutUnit
    (P := fun t : ℝ ↦ -6 * t * (1 - t ^ 2) ^ 2)
    (P' := fun t : ℝ ↦ -6 * (1 - t ^ 2) ^ 2 + 24 * t ^ 2 * (1 - t ^ 2))
    (fun t ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) x
  · have h1 : HasDerivAt (fun y : ℝ ↦ -6 * y) (-6) t := by
      simpa using (hasDerivAt_id t).const_mul (-6 : ℝ)
    convert h1.mul (hasDerivAt_one_sub_sq_pow 2 t) using 1
    ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring

private lemma hasDerivAt_deadCoreFlux (x : ℝ) :
    HasDerivAt deadCoreFlux (-deadCoreNegDivFlux x) x := by
  have hcut := hasDerivAt_cutUnit
    (P := fun t : ℝ ↦ -216 * t ^ 3 * (1 - t ^ 2) ^ 6)
    (P' := fun t : ℝ ↦ -648 * t ^ 2 * (1 - t ^ 2) ^ 5 * (1 - 5 * t ^ 2))
    (fun t ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) x
  · convert hcut using 2
    · rfl
    · rw [deadCoreNegDivFlux]; split_ifs <;> ring
  · have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * t ^ 2) t := by
      change HasDerivAt (id ^ 3) (3 * t ^ 2) t
      convert (hasDerivAt_id t).pow 3 using 1
      norm_num
    have h1 : HasDerivAt (fun y : ℝ ↦ -216 * y ^ 3) (-648 * t ^ 2) t := by
      convert hp3.const_mul (-216 : ℝ) using 1
      ring
    convert h1.mul (hasDerivAt_one_sub_sq_pow 6 t) using 1
    ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring

private lemma continuous_deadCoreProfile : Continuous deadCoreProfile :=
  Differentiable.continuous fun x ↦ (hasDerivAt_deadCoreProfile x).differentiableAt

private lemma continuous_deadCoreDeriv : Continuous deadCoreDeriv :=
  Differentiable.continuous fun x ↦ (hasDerivAt_deadCoreDeriv x).differentiableAt

private lemma continuous_deadCoreNegDivFlux : Continuous deadCoreNegDivFlux := by
  have hcut := hasDerivAt_cutUnit
    (P := fun t : ℝ ↦ 648 * t ^ 2 * (1 - t ^ 2) ^ 5 * (1 - 5 * t ^ 2))
    (P' := fun t : ℝ ↦
      (1296 * t * (1 - t ^ 2) ^ 5 - 6480 * t ^ 3 * (1 - t ^ 2) ^ 4) * (1 - 5 * t ^ 2) +
      648 * t ^ 2 * (1 - t ^ 2) ^ 5 * (-10 * t))
    (fun t ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact Differentiable.continuous fun x ↦ (hcut x).differentiableAt
  · have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      change HasDerivAt (id ^ 2) (2 * t) t
      convert (hasDerivAt_id t).pow 2 using 1
      norm_num
    have h1 : HasDerivAt (fun y : ℝ ↦ 648 * y ^ 2) (1296 * t) t := by
      convert hp2.const_mul (648 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ ↦ 1 - 5 * y ^ 2) (-10 * t) t := by
      convert (hp2.const_mul (5 : ℝ)).const_sub 1 using 1
      ring
    convert (h1.mul (hasDerivAt_one_sub_sq_pow 5 t)).mul h3 using 1
    simp only [Pi.mul_apply]
    ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring
  · have ht2 : t ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp ht)
    rw [ht2]; ring

private lemma continuous_deadCoreWeightF : Continuous deadCoreWeightF := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hev : deadCoreWeightF =ᶠ[𝓝 x] fun t : ℝ ↦
        648 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - 5 * t ^ 2) -
          Real.cos (Real.pi * t) * (1 - t ^ 2) ^ 24 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
      simp [deadCoreWeightF, ht]
    have hcont : Continuous (fun t : ℝ ↦
        648 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - 5 * t ^ 2) -
          Real.cos (Real.pi * t) * (1 - t ^ 2) ^ 24) := by
      fun_prop
    exact hcont.continuousAt.congr hev.symm
  · have hx2 : x ^ 2 = 1 := sq_eq_one_iff.mpr ((abs_eq zero_le_one).mp heq)
    have hlim : Tendsto deadCoreWeightF (𝓝 x) (𝓝 0) := by
      have hc1 : Continuous (fun t : ℝ ↦
          648 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - 5 * t ^ 2) -
            Real.cos (Real.pi * t) * (1 - t ^ 2) ^ 24) := by fun_prop
      have hc2 : Continuous (fun t : ℝ ↦ -(t ^ 2 - 1)) := by fun_prop
      have ht1 : Tendsto (fun t : ℝ ↦
          648 * t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - 5 * t ^ 2) -
            Real.cos (Real.pi * t) * (1 - t ^ 2) ^ 24) (𝓝 x) (𝓝 0) := by
        convert hc1.continuousAt.tendsto using 2
        rw [hx2]; ring
      have ht2 : Tendsto (fun t : ℝ ↦ -(t ^ 2 - 1)) (𝓝 x) (𝓝 0) := by
        convert hc2.continuousAt.tendsto using 2
        rw [hx2]; ring
      rw [Metric.tendsto_nhds] at ht1 ht2 ⊢
      intro ε hε
      filter_upwards [ht1 ε hε, ht2 ε hε] with t h1 h2
      dsimp only [deadCoreWeightF]
      split_ifs
      · exact h1
      · exact h2
    have hval0 : deadCoreWeightF x = 0 := by
      have hnot : ¬ |x| < 1 := not_lt.mpr heq.ge
      simp only [deadCoreWeightF, hnot, ↓reduceIte, hx2]
      ring
    rwa [ContinuousAt, hval0]
  · have hev : deadCoreWeightF =ᶠ[𝓝 x] fun t : ℝ ↦ -(t ^ 2 - 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
      have hnot : ¬ |t| < 1 := not_lt.mpr ht.le
      simp [deadCoreWeightF, hnot]
    have hcont : Continuous (fun t : ℝ ↦ -(t ^ 2 - 1)) := by fun_prop
    exact hcont.continuousAt.congr hev.symm

private lemma continuous_deadCoreWeightH : Continuous deadCoreWeightH := by
  change Continuous (fun t : ℝ ↦ 2 * Real.cos (Real.pi * t))
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma deadCoreFlux_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    deadCoreFlux t = 0 := by
  have hnot : ¬ |t| < 1 := not_lt.mpr ht
  simp [deadCoreFlux, hnot]

private lemma deadCore_ode_pointwise (t : ℝ) :
    deadCoreNegDivFlux t =
      deadCoreWeightF t * |deadCoreProfile t| ^ (2 - 2 : ℝ) * deadCoreProfile t +
      (5 / (5 + 5 : ℝ)) * deadCoreWeightH t *
        |deadCoreProfile t| ^ (5 - 2 : ℝ) * deadCoreProfile t *
        |deadCoreProfile t| ^ (5 : ℝ) := by
  dsimp only [deadCoreNegDivFlux, deadCoreWeightF, deadCoreWeightH, deadCoreProfile]
  split_ifs with ht
  · have ht2 : t ^ 2 < 1 := by nlinarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    have hpos : 0 < (1 - t ^ 2) ^ 3 := pow_pos (by linarith) 3
    have habs : |(1 - t ^ 2) ^ 3| = (1 - t ^ 2) ^ 3 := abs_of_pos hpos
    rw [habs]
    have hp0 : ((1 - t ^ 2) ^ 3) ^ (2 - 2 : ℝ) = 1 := by norm_num
    have hp1 : ((1 - t ^ 2) ^ 3) ^ (5 - 2 : ℝ) = ((1 - t ^ 2) ^ 3) ^ (3 : ℕ) := by
      have : (5 - 2 : ℝ) = (3 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hp5 : ((1 - t ^ 2) ^ 3) ^ (5 : ℝ) = ((1 - t ^ 2) ^ 3) ^ (5 : ℕ) :=
      Real.rpow_natCast _ 5
    rw [hp0, hp1, hp5]
    ring
  · simp

private lemma deadCoreFlux_eq_pLaplace1D (t : ℝ) :
    deadCoreFlux t = |deadCoreDeriv t| ^ (4 - 2 : ℝ) * deadCoreDeriv t := by
  dsimp only [deadCoreFlux, deadCoreDeriv]
  split_ifs with ht
  · have hp2 : |-6 * t * (1 - t ^ 2) ^ 2| ^ (4 - 2 : ℝ) =
        (-6 * t * (1 - t ^ 2) ^ 2) ^ (2 : ℕ) := by
      have : (4 - 2 : ℝ) = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast, sq_abs]
    rw [hp2]
    ring
  · simp

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private def single0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mkContinuous
    { toFun := EuclideanSpace.single 0
      map_add' := fun a b ↦ by ext i; fin_cases i; simp
      map_smul' := fun c a ↦ by ext i; fin_cases i; simp }
    1 (fun a ↦ by
      rw [one_mul, norm_fin1_eq_abs, Real.norm_eq_abs]
      simp)

private def deadCoreLiftU (x : EuclideanSpace ℝ (Fin 1)) : ℝ := deadCoreProfile (x 0)

private def deadCoreLiftG (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (deadCoreDeriv (x 0))

private def deadCoreLiftF (x : EuclideanSpace ℝ (Fin 1)) : ℝ := deadCoreWeightF (x 0)

private def deadCoreLiftH (x : EuclideanSpace ℝ (Fin 1)) : ℝ := deadCoreWeightH (x 0)

private lemma continuous_deadCoreLiftU : Continuous deadCoreLiftU :=
  continuous_deadCoreProfile.comp (EuclideanSpace.proj (0 : Fin 1)).continuous

private lemma continuous_deadCoreLiftG : Continuous deadCoreLiftG :=
  single0CLM.continuous.comp
    (continuous_deadCoreDeriv.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)

private lemma continuous_deadCoreLiftF : Continuous deadCoreLiftF :=
  continuous_deadCoreWeightF.comp (EuclideanSpace.proj (0 : Fin 1)).continuous

private lemma continuous_deadCoreLiftH : Continuous deadCoreLiftH := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ deadCoreWeightH (x 0))
  exact continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))

private lemma hasFDerivAt_deadCoreLiftU (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt deadCoreLiftU (innerSL ℝ (deadCoreLiftG x)) x := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hc : HasFDerivAt deadCoreLiftU ((deadCoreDeriv (x 0)) • proj0) x :=
    (hasDerivAt_deadCoreProfile (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt
  convert hc using 1
  ext v
  simp [deadCoreLiftG, proj0, innerSL_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasCompactSupport_deadCoreLiftU : HasCompactSupport deadCoreLiftU := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 1)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  push Not at hnot
  have habs1 : 1 ≤ |x 0| := by linarith [norm_fin1_eq_abs x]
  refine hx ?_
  dsimp only [deadCoreLiftU, deadCoreProfile]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr habs1)
  · rfl

private lemma hasCompactSupport_deadCoreLiftG : HasCompactSupport deadCoreLiftG := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 1)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  push Not at hnot
  have habs1 : 1 ≤ |x 0| := by linarith [norm_fin1_eq_abs x]
  refine hx ?_
  dsimp only [deadCoreLiftG, deadCoreDeriv]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr habs1)
  · simp

private lemma memLp_deadCoreLiftU :
    MemLp deadCoreLiftU (ENNReal.ofReal 4)
      (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (continuous_deadCoreLiftU.memLp_of_hasCompactSupport
    hasCompactSupport_deadCoreLiftU).restrict _

private lemma memLp_deadCoreLiftG :
    MemLp deadCoreLiftG (ENNReal.ofReal 4)
      (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (continuous_deadCoreLiftG.memLp_of_hasCompactSupport
    hasCompactSupport_deadCoreLiftG).restrict _

private lemma hasWeakFDerivOn_deadCoreLiftU :
    HasWeakFDerivOn volume deadCoreDomain
      (memLp_deadCoreLiftU.toLp deadCoreLiftU)
      (fun x ↦ innerSL ℝ ((memLp_deadCoreLiftG.toLp deadCoreLiftG) x)) := by
  have hweak0 : HasWeakFDerivOn volume deadCoreDomain deadCoreLiftU
      (fun x ↦ innerSL ℝ (deadCoreLiftG x)) := by
    have hfd_eq : fderiv ℝ deadCoreLiftU = fun x ↦ innerSL ℝ (deadCoreLiftG x) := by
      ext x v; exact DFunLike.congr_fun (hasFDerivAt_deadCoreLiftU x).fderiv v
    rw [← hfd_eq]
    refine hasWeakFDerivOn_of_differentiableOn ?_ fun x _ ↦
      (hasFDerivAt_deadCoreLiftU x).differentiableAt
    rw [hfd_eq]
    exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))).continuous.comp
      continuous_deadCoreLiftG).locallyIntegrable.locallyIntegrableOn
      (s := (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))
  refine (hweak0.congr_ae (MemLp.coeFn_toLp memLp_deadCoreLiftU).symm).congr_ae_deriv ?_
  filter_upwards [MemLp.coeFn_toLp memLp_deadCoreLiftG] with x hx
  rw [hx]

private def deadCoreW1p :
    W1p volume deadCoreDomain (ENNReal.ofReal 4) :=
  W1p.mk (memLp_deadCoreLiftU.toLp deadCoreLiftU)
    (memLp_deadCoreLiftG.toLp deadCoreLiftG) hasWeakFDerivOn_deadCoreLiftU

private lemma deadCoreW1p_val_ae :
    (W1p.value (mu := volume) deadCoreW1p : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))] deadCoreLiftU :=
  (W1p.value_mk _ _ hasWeakFDerivOn_deadCoreLiftU) ▸ MemLp.coeFn_toLp memLp_deadCoreLiftU

private lemma deadCoreW1p_grad_ae :
    (W1p.gradient (mu := volume) deadCoreW1p :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[
      volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))] deadCoreLiftG :=
  (W1p.gradient_mk _ _ hasWeakFDerivOn_deadCoreLiftU) ▸ MemLp.coeFn_toLp memLp_deadCoreLiftG

private def deadCoreW1p0 :
    W1p0 volume deadCoreDomain (ENNReal.ofReal 4) :=
  ⟨deadCoreW1p, by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofReal_ne_top
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Metric.closedBall_subset_ball (by norm_num)) ?_
    filter_upwards [deadCoreW1p_val_ae] with x hx hxK
    rw [hx]
    rw [Metric.mem_closedBall, dist_zero_right] at hxK
    push Not at hxK
    have habs1 : 1 ≤ |x 0| := by linarith [norm_fin1_eq_abs x]
    dsimp only [deadCoreLiftU, deadCoreProfile]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr habs1)
    · rfl⟩

private lemma deadCoreW1p0_ne_zero :
    deadCoreW1p0 ≠ 0 := by
  intro h0
  have hv0 : W1p.value (mu := volume) deadCoreW1p0.1 = 0 := by
    have hval : deadCoreW1p0.1 = (0 : W1p0 volume deadCoreDomain (ENNReal.ofReal 4)).1 := by
      rw [h0]
    rw [hval, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hae0 : deadCoreLiftU =ᵐ[
      volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
    refine deadCoreW1p_val_ae.symm.trans ?_
    change (W1p.value (mu := volume) deadCoreW1p0.1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[_] 0
    rw [hv0]
    exact Lp.coeFn_zero ℝ (ENNReal.ofReal 4) _
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆
      (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) :=
    Metric.ball_subset_ball (by norm_num)
  have hae_ball : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)),
      deadCoreLiftU x = 0 :=
    ae_mono (Measure.restrict_mono hball_sub le_rfl) hae0
  have hball_sub_zero : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆
      {x : EuclideanSpace ℝ (Fin 1) | deadCoreLiftU x ≠ 0} := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have habs : |x 0| < 1 := by linarith [norm_fin1_eq_abs x]
    have hx2 : (x 0) ^ 2 < 1 := by nlinarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
    change (if |x 0| < 1 then (1 - (x 0) ^ 2) ^ 3 else 0) ≠ 0
    split_ifs
    exact (pow_pos (by linarith) 3).ne'
  have hm0 : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
      {x | deadCoreLiftU x ≠ 0} = 0 := ae_iff.mp hae_ball
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
    Set.inter_eq_right.mpr hball_sub_zero] at hm0
  exact absurd hm0 (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num)).ne'

private lemma deadCoreW1p0_coe : deadCoreW1p0.1 = deadCoreW1p := rfl

attribute [local irreducible] deadCoreW1p deadCoreW1p0

private lemma continuous_integral_mul_w1p4
    (K : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hK_meas : AEStronglyMeasurable K
      (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))))
    (C : ℝ) (hC_nn : 0 ≤ C)
    (hK_bdd : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), |K x| ≤ C) :
    Continuous (fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
      ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        K x * W1p.value (mu := volume) w x) := by
  have hfin_vol : volume (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    measure_ball_lt_top
  have hht : ENNReal.HolderTriple (ENNReal.ofReal (4 / 3)) (ENNReal.ofReal 4) 1 :=
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.HolderConjugate (4 / 3) 4).ennrealOfReal
  have hK_mem : MemLp K (ENNReal.ofReal (4 / 3))
      (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
    let _ : Fact (1 ≤ ENNReal.ofReal (4 / 3)) :=
      ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    let _ : IsFiniteMeasure
        (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨by simpa using hfin_vol⟩
    exact MemLp.of_bound hK_meas C hK_bdd
  let L : W1p volume deadCoreDomain (ENNReal.ofReal 4) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        K x * W1p.value (mu := volume) w x
      map_add' := fun w₁ w₂ ↦ by
        have hae : (fun x ↦ K x * W1p.value (mu := volume) (w₁ + w₂) x) =ᵐ[
            volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
            fun x ↦ K x * W1p.value (mu := volume) w₁ x +
              K x * W1p.value (mu := volume) w₂ x := by
          filter_upwards [W1p.value_add_ae w₁ w₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae]
        exact integral_add (hK_mem.integrable_mul (Lp.memLp (W1p.value w₁)))
          (hK_mem.integrable_mul (Lp.memLp (W1p.value w₂)))
      map_smul' := fun c w ↦ by
        have hae : (fun x ↦ K x * W1p.value (mu := volume) (c • w) x) =ᵐ[
            volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
            fun x ↦ c * (K x * W1p.value (mu := volume) w x) := by
          filter_upwards [W1p.value_smul_ae c w] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hbound : ∀ w, ‖L w‖ ≤
      (C * (volume (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))).toReal ^ (3 / 4 : ℝ)) *
        ‖w‖ := by
    intro w
    have hint := hK_mem.integrable_mul (Lp.memLp (W1p.value w))
    have hK_norm : eLpNorm K (ENNReal.ofReal (4 / 3))
        (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) ≤
        ENNReal.ofReal C *
          (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
            (1 / (4 / 3 : ℝ)) := by
      let _ : IsFiniteMeasure
          (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨by simpa using hfin_vol⟩
      have hK_bdd' : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          ‖K x‖ ≤ C := by
        simpa only [Real.norm_eq_abs] using hK_bdd
      have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal (4 / 3)) hK_meas hK_bdd'
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] at hle
      convert hle using 1
      rw [mul_comm]
      congr 1
      norm_num
    have h1 := abs_integral_le_integral_abs
      (μ := volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))
      (f := fun x ↦ K x * W1p.value (mu := volume) w x)
    have h2 : ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        |K x * W1p.value (mu := volume) w x| ≤
        (eLpNorm K (ENNReal.ofReal (4 / 3))
          (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal *
        ‖W1p.value (mu := volume) w‖ := by
      let _ := hht
      have hhr := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm
        (p := ENNReal.ofReal (4 / 3)) (q := ENNReal.ofReal 4) (r := 1)
        (fun a b : ℝ ↦ a * b) 1 continuous_mul
        hK_mem.aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.value w))
        (Filter.Eventually.of_forall fun _ ↦ by simp)
      have h1_eq : ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          |K x * W1p.value (mu := volume) w x| =
          (eLpNorm (fun x ↦ K x * W1p.value (mu := volume) w x) 1
            (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal := by
        have hmul_meas : AEStronglyMeasurable (fun x ↦ K x * W1p.value (mu := volume) w x)
            (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
          (hK_mem.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value w))).congr
            (Eventually.of_forall fun _ ↦ Pi.mul_apply _ _ _)
        rw [eLpNorm_one_eq_lintegral_eNorm hmul_meas,
          ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
        congr 1
        have h_ofReal := ofReal_integral_norm_eq_lintegral_eNorm hint
        simp only [Pi.mul_apply, Real.norm_eq_abs] at h_ofReal
        exact h_ofReal
      have hhr' : (eLpNorm (fun x ↦ K x * W1p.value (mu := volume) w x) 1
          (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal ≤
          (eLpNorm K (ENNReal.ofReal (4 / 3))
            (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal *
          ‖W1p.value (mu := volume) w‖ := by
        have hle1 : eLpNorm (fun x ↦ K x * W1p.value (mu := volume) w x) 1
            (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) ≤
            eLpNorm K (ENNReal.ofReal (4 / 3))
              (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) *
            eLpNorm (W1p.value (mu := volume) w) (ENNReal.ofReal 4)
              (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
          simpa only [ENNReal.coe_one, one_mul] using hhr
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hK_mem.eLpNorm_ne_top (Lp.eLpNorm_ne_top _)) hle1
        rw [ENNReal.toReal_mul] at htr
        simpa only [Lp.norm_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)] using htr
      rwa [h1_eq]
    calc ‖L w‖ = |∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          K x * W1p.value (mu := volume) w x| := Real.norm_eq_abs _
      _ ≤ (eLpNorm K (ENNReal.ofReal (4 / 3))
            (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal *
          ‖W1p.value (mu := volume) w‖ := h1.trans h2
      _ ≤ (C * (volume (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))).toReal ^ (3 / 4 : ℝ)) *
          ‖w‖ := by
          have hK_r : (eLpNorm K (ENNReal.ofReal (4 / 3))
              (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))))).toReal ≤
              C * (volume (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))).toReal ^
                (3 / 4 : ℝ) := by
            have htop : ENNReal.ofReal C *
                (volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
                  (1 / (4 / 3 : ℝ)) ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
                  (by simpa using hfin_vol.ne))
            have htr := ENNReal.toReal_mono htop hK_norm
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn,
              ← ENNReal.toReal_rpow, Measure.restrict_apply_univ] at htr
            convert htr using 2
            norm_num
          exact mul_le_mul hK_r (W1p.norm_value_le w) (norm_nonneg _)
            (mul_nonneg hC_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  exact (L.mkContinuous _ hbound).continuous

private lemma deadCoreW1p0_weak_testFunction
    (ψ : 𝓓(deadCoreDomain, ℝ)) :
    pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1
        (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) -
      (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
          W1p.value (mu := volume)
            (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x ∂volume) -
      (1 / 2 : ℝ) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
          W1p.value (mu := volume) deadCoreW1p0.1 x *
          |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
          W1p.value (mu := volume)
            (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x ∂volume) = 0 := by
  let g1D : ℝ → ℝ := fun t ↦ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (EuclideanSpace.single 0 t)
  let g1D' : ℝ → ℝ := fun t ↦
    ⟪_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (EuclideanSpace.single 0 t),
      EuclideanSpace.single 0 1⟫_ℝ
  have hg1D_deriv : ∀ t : ℝ, HasDerivAt g1D (g1D' t) t := by
    intro t
    have h1 : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
        (innerSL ℝ (_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
          (EuclideanSpace.single 0 t))) (EuclideanSpace.single 0 t) :=
      ((ψ.contDiff.differentiable (by decide)) _).hasGradientAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s)
        (EuclideanSpace.single 0 1) t := by
      change HasDerivAt single0CLM (single0CLM 1) t
      exact single0CLM.hasFDerivAt.hasDerivAt
    have hcomp := h1.comp_hasDerivAt t h2
    change HasDerivAt ((ψ : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ EuclideanSpace.single 0)
      (g1D' t) t
    convert hcomp using 1
    simp [g1D', innerSL_apply_apply]
  have hg1D_cont : Continuous g1D :=
    Differentiable.continuous fun t ↦ (hg1D_deriv t).differentiableAt
  have hg1D'_cont : Continuous g1D' := by
    have hgrad_cont : Continuous (_root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)) :=
      ψ.contDiff.continuous_gradient (by decide)
    exact (hgrad_cont.comp single0CLM.continuous).inner continuous_const
  have hg1D_neg2 : g1D (-2) = 0 := by
    dsimp only [g1D]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := ψ.tsupport_subset hmem
    rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs] at hb
    simp at hb
  have hg1D_pos2 : g1D 2 = 0 := by
    dsimp only [g1D]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := ψ.tsupport_subset hmem
    rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs] at hb
    simp at hb
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have he_mp : MeasurePreserving e volume volume :=
    he_mp1.trans (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ ↦ rfl
  have he_symm : ∀ t : ℝ, e.symm t = EuclideanSpace.single 0 t := by
    intro t; ext i; fin_cases i; simp [e, MeasurableEquiv.funUnique]
  have he_pre : e ⁻¹' Set.Ioo (-2 : ℝ) 2 =
      (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, he_apply, deadCoreDomain, Opens.coe_mk,
      Metric.mem_ball, dist_zero_right]
    rw [norm_fin1_eq_abs, abs_lt]
  have hibp : ∫ t in (-2 : ℝ)..2, deadCoreFlux t * g1D' t =
      ∫ t in (-2 : ℝ)..2, deadCoreNegDivFlux t * g1D t := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-2 : ℝ)) (b := 2)
      (fun t _ ↦ hasDerivAt_deadCoreFlux t) (fun t _ ↦ hg1D_deriv t)
      (continuous_deadCoreNegDivFlux.neg.intervalIntegrable _ _)
      (hg1D'_cont.intervalIntegrable _ _)
    have hf2 : deadCoreFlux 2 = 0 := deadCoreFlux_zero_of_one_le_abs (by norm_num)
    have hfm2 : deadCoreFlux (-2) = 0 := deadCoreFlux_zero_of_one_le_abs (by norm_num)
    rw [hf2, hfm2, zero_mul, zero_mul, sub_zero] at h1
    have hneg : ∫ t in (-2 : ℝ)..2, (-deadCoreNegDivFlux t) * g1D t =
        -(∫ t in (-2 : ℝ)..2, deadCoreNegDivFlux t * g1D t) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    linarith
  have hgrad_psi_ae : (W1p.gradient (mu := volume)
      (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[
      volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
      _root_.gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    (W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := deadCoreDomain)
      (p := ENNReal.ofReal 4) ψ) ▸ gradientTestFunctionLp_apply_ae (ENNReal.ofReal 4) ψ
  have hp_eq : pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1
      (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) =
      ∫ t in (-2 : ℝ)..2, deadCoreFlux t * g1D' t := by
    rw [pLaplacePairing_def]
    have hae : (fun x ↦ ⟪pLaplaceVec (ENNReal.ofReal 4).toReal
          (W1p.gradient (mu := volume) deadCoreW1p0.1 x),
          W1p.gradient (mu := volume)
            (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x⟫_ℝ) =ᵐ[
        volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ deadCoreFlux (e x) * g1D' (e x) := by
      filter_upwards [deadCoreW1p_grad_ae, hgrad_psi_ae] with x hg1 hg2
      rw [deadCoreW1p0_coe, hg1, hg2]
      have hx_single : EuclideanSpace.single (0 : Fin 1) (e x) = x := by
        rw [← he_symm, e.symm_apply_apply]
      have h4 : (ENNReal.ofReal 4).toReal = 4 := ENNReal.toReal_ofReal (by norm_num)
      rw [h4, pLaplaceVec_def]
      dsimp only [deadCoreLiftG, g1D']
      rw [hx_single, inner_smul_left, starRingEnd_apply, star_trivial,
        EuclideanSpace.inner_single_left]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (deadCoreDeriv (x 0))‖ =
          |deadCoreDeriv (x 0)| := by
        rw [norm_fin1_eq_abs]
        simp [EuclideanSpace.single]
      rw [hnorm, starRingEnd_apply, star_trivial, ← mul_assoc, ← deadCoreFlux_eq_pLaplace1D,
        real_inner_comm, ← he_apply, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_trivial, one_mul]
    rw [integral_congr_ae hae, ← he_pre,
      he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun t ↦ deadCoreFlux t * g1D' t) (Set.Ioo (-2) 2),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hf_eq : ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
      deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
        W1p.value (mu := volume)
          (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x =
      ∫ t in (-2 : ℝ)..2, deadCoreWeightF t * deadCoreProfile t * g1D t := by
    have hae : (fun x ↦ deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
          W1p.value (mu := volume)
            (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x) =ᵐ[
        volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ deadCoreWeightF (e x) * deadCoreProfile (e x) * g1D (e x) := by
      filter_upwards [deadCoreW1p_val_ae,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := deadCoreDomain)
          (p := ENNReal.ofReal 4) ψ] with x hv1 hv2
      rw [deadCoreW1p0_coe, hv1, hv2]
      have hx_single : EuclideanSpace.single (0 : Fin 1) (e x) = x := by
        rw [← he_symm, e.symm_apply_apply]
      dsimp only [deadCoreLiftF, deadCoreLiftU, g1D]
      rw [hx_single]
      rfl
    rw [integral_congr_ae hae, ← he_pre,
      he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun t ↦ deadCoreWeightF t * deadCoreProfile t * g1D t) (Set.Ioo (-2) 2),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hh_eq : ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
      deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
        W1p.value (mu := volume) deadCoreW1p0.1 x *
        |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
        W1p.value (mu := volume)
          (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x =
      ∫ t in (-2 : ℝ)..2,
        deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
          deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t := by
    have hae : (fun x ↦ deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
          W1p.value (mu := volume) deadCoreW1p0.1 x *
          |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
          W1p.value (mu := volume)
            (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x) =ᵐ[
        volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ deadCoreWeightH (e x) * |deadCoreProfile (e x)| ^ (3 : ℝ) *
          deadCoreProfile (e x) * |deadCoreProfile (e x)| ^ (5 : ℝ) * g1D (e x) := by
      filter_upwards [deadCoreW1p_val_ae,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := deadCoreDomain)
          (p := ENNReal.ofReal 4) ψ] with x hv1 hv2
      rw [deadCoreW1p0_coe, hv1, hv2]
      have hx_single : EuclideanSpace.single (0 : Fin 1) (e x) = x := by
        rw [← he_symm, e.symm_apply_apply]
      dsimp only [deadCoreLiftH, deadCoreLiftU, g1D]
      rw [hx_single]
      rfl
    rw [integral_congr_ae hae, ← he_pre,
      he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun t ↦ deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
          deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t) (Set.Ioo (-2) 2),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hint1 : IntervalIntegrable
      (fun t ↦ deadCoreNegDivFlux t * g1D t) volume (-2) 2 :=
    (continuous_deadCoreNegDivFlux.mul hg1D_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t ↦ deadCoreWeightF t * deadCoreProfile t * g1D t) volume (-2) 2 :=
    ((continuous_deadCoreWeightF.mul continuous_deadCoreProfile).mul
      hg1D_cont).intervalIntegrable _ _
  have hcont3 : Continuous (fun t ↦ (1 / 2 : ℝ) *
      (deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
        deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t)) :=
    continuous_const.mul
      ((((continuous_deadCoreWeightH.mul
        ((continuous_abs.comp continuous_deadCoreProfile).rpow_const
          fun _ ↦ Or.inr (by norm_num))).mul
        continuous_deadCoreProfile).mul
        ((continuous_abs.comp continuous_deadCoreProfile).rpow_const
          fun _ ↦ Or.inr (by norm_num))).mul hg1D_cont)
  have hint3 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * (deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
        deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t)) volume (-2) 2 :=
    hcont3.intervalIntegrable _ _
  calc pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1
          (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) -
        (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
            W1p.value (mu := volume)
              (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x ∂volume) -
        (1 / 2 : ℝ) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
            W1p.value (mu := volume) deadCoreW1p0.1 x *
            |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
            W1p.value (mu := volume)
              (W1p.ofTestFunctionₗ volume deadCoreDomain (ENNReal.ofReal 4) ψ) x ∂volume)
      = (∫ t in (-2 : ℝ)..2, deadCoreFlux t * g1D' t) -
          (∫ t in (-2 : ℝ)..2, deadCoreWeightF t * deadCoreProfile t * g1D t) -
          (1 / 2 : ℝ) * (∫ t in (-2 : ℝ)..2,
            deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
              deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t) := by
        rw [hp_eq, hf_eq, hh_eq]
    _ = (∫ t in (-2 : ℝ)..2, deadCoreNegDivFlux t * g1D t) -
          (∫ t in (-2 : ℝ)..2, deadCoreWeightF t * deadCoreProfile t * g1D t) -
          ∫ t in (-2 : ℝ)..2, (1 / 2 : ℝ) *
            (deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
              deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t) := by
        rw [hibp, ← intervalIntegral.integral_const_mul]
    _ = ∫ t in (-2 : ℝ)..2,
          (deadCoreNegDivFlux t * g1D t -
            deadCoreWeightF t * deadCoreProfile t * g1D t -
            (1 / 2 : ℝ) * (deadCoreWeightH t * |deadCoreProfile t| ^ (3 : ℝ) *
              deadCoreProfile t * |deadCoreProfile t| ^ (5 : ℝ) * g1D t)) := by
        rw [← intervalIntegral.integral_sub hint1 hint2,
          ← intervalIntegral.integral_sub (hint1.sub hint2) hint3]
    _ = ∫ t in (-2 : ℝ)..2, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          have hode := deadCore_ode_pointwise t
          have h20 : (2 - 2 : ℝ) = 0 := by norm_num
          have h52 : (5 - 2 : ℝ) = 3 := by norm_num
          have h510 : (5 / (5 + 5 : ℝ)) = 1 / 2 := by norm_num
          rw [h20, h52, h510, Real.rpow_zero, mul_one] at hode
          linear_combination g1D t * hode
    _ = 0 := intervalIntegral.integral_zero

private lemma deadCoreW1p0_weak_eq_zero :
    ∀ φ : W1p0 volume deadCoreDomain (ENNReal.ofReal 4),
      ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪pLaplaceVec 4 (W1p.gradient (mu := volume) deadCoreW1p0.1 x),
            W1p.gradient (mu := volume) φ.1 x⟫_ℝ ∂volume =
        1 * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftF x * (|W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (2 - 2 : ℝ) *
            W1p.value (mu := volume) deadCoreW1p0.1 x) *
            W1p.value (mu := volume) φ.1 x ∂volume) +
        (5 / (5 + 5 : ℝ)) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftH x * (|W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 - 2 : ℝ) *
            W1p.value (mu := volume) deadCoreW1p0.1 x) *
            |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
            W1p.value (mu := volume) φ.1 x ∂volume) := by
  have hclosed : IsClosed {w : W1p volume deadCoreDomain (ENNReal.ofReal 4) |
      pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1 w -
        (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
            W1p.value (mu := volume) w x ∂volume) -
        (1 / 2 : ℝ) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
            W1p.value (mu := volume) deadCoreW1p0.1 x *
            |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
            W1p.value (mu := volume) w x ∂volume) = 0} := by
    have hp1 : Continuous (fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
        pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1 w) := by
      have heq : (fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
          pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1 w) =
          ⇑(pLaplacePairingL (p := ENNReal.ofReal 4)
            (by norm_num : (1 : ℝ≥0∞) < ENNReal.ofReal 4) ENNReal.ofReal_ne_top
            deadCoreW1p0.1) :=
        funext fun w ↦ (pLaplacePairingL_apply
          (by norm_num : (1 : ℝ≥0∞) < ENNReal.ofReal 4) ENNReal.ofReal_ne_top
          deadCoreW1p0.1 w).symm
      rw [heq]
      exact (pLaplacePairingL (p := ENNReal.ofReal 4)
        (by norm_num : (1 : ℝ≥0∞) < ENNReal.ofReal 4) ENNReal.ofReal_ne_top
        deadCoreW1p0.1).continuous
    have hu_bdd : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        |W1p.value (mu := volume) deadCoreW1p0.1 x| ≤ 1 := by
      filter_upwards [deadCoreW1p_val_ae] with x hx
      rw [deadCoreW1p0_coe, hx]; dsimp only [deadCoreLiftU, deadCoreProfile]
      split_ifs with hlt
      · have hx2 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
        have hx1 : (x 0) ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
        rw [abs_of_nonneg (pow_nonneg (by linarith) 3)]
        exact pow_le_one₀ (by linarith) (by linarith)
      · simp
    have hcomp : IsCompact (closure (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      Metric.isBounded_ball.isCompact_closure
    have hbdd_f : BddAbove (norm '' (deadCoreLiftF '' closure (deadCoreDomain : Set _))) :=
      ((hcomp.image continuous_deadCoreLiftF).image continuous_norm).bddAbove
    have hf_bdd : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        |deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x| ≤
        sSup (norm '' (deadCoreLiftF '' closure (deadCoreDomain : Set _))) := by
      filter_upwards [hu_bdd, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hx_dom
      have hx_mem : x ∈ closure (deadCoreDomain : Set _) := subset_closure hx_dom
      have hfx_le : |deadCoreLiftF x| ≤
          sSup (norm '' (deadCoreLiftF '' closure (deadCoreDomain : Set _))) :=
        le_csSup hbdd_f ⟨deadCoreLiftF x, ⟨x, hx_mem, rfl⟩, Real.norm_eq_abs _⟩
      rw [abs_mul]
      calc |deadCoreLiftF x| * |W1p.value (mu := volume) deadCoreW1p0.1 x|
          ≤ |deadCoreLiftF x| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        _ = |deadCoreLiftF x| := mul_one _
        _ ≤ sSup (norm '' (deadCoreLiftF '' closure (deadCoreDomain : Set _))) := hfx_le
    have hh_bdd : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        |deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
          W1p.value (mu := volume) deadCoreW1p0.1 x *
          |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ)| ≤ 2 := by
      filter_upwards [hu_bdd] with x hx
      have hhx : |deadCoreLiftH x| ≤ 2 := by
        dsimp only [deadCoreLiftH, deadCoreWeightH]; rw [abs_mul, abs_of_pos two_pos]
        linarith [Real.abs_cos_le_one (Real.pi * x 0)]
      have hp3 : |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hx (by norm_num)
      have hp5 : |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hx (by norm_num)
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) 3),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) 5)]
      calc |deadCoreLiftH x| * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
            |W1p.value (mu := volume) deadCoreW1p0.1 x| *
            |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ)
          ≤ 2 * 1 * 1 * 1 := by gcongr
        _ = 2 := by ring
    have hMf_nn : 0 ≤ sSup (norm '' (deadCoreLiftF '' closure (deadCoreDomain : Set _))) :=
      le_trans (abs_nonneg (deadCoreLiftF 0))
        (le_csSup hbdd_f ⟨deadCoreLiftF 0, ⟨0, subset_closure (by simp [deadCoreDomain]), rfl⟩,
          Real.norm_eq_abs _⟩)
    have hc2 := continuous_integral_mul_w1p4
      (fun x ↦ deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x)
      (continuous_deadCoreLiftF.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (W1p.value deadCoreW1p0.1)))
      _ hMf_nn hf_bdd
    have hc3 := continuous_integral_mul_w1p4
      (fun x ↦ deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
        W1p.value (mu := volume) deadCoreW1p0.1 x *
        |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ))
      (((continuous_deadCoreLiftH.aestronglyMeasurable.mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.value deadCoreW1p0.1)))).mul
        (Lp.aestronglyMeasurable (W1p.value deadCoreW1p0.1))).mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.value deadCoreW1p0.1))))
      2 zero_le_two hh_bdd
    have hcont_lhs : Continuous fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
        pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1 w -
          (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
            deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
              W1p.value (mu := volume) w x ∂volume) -
          (1 / 2 : ℝ) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
            deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
              W1p.value (mu := volume) deadCoreW1p0.1 x *
              |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
              W1p.value (mu := volume) w x ∂volume) := by
      have h12 : Continuous fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
          pLaplacePairing (p := ENNReal.ofReal 4) deadCoreW1p0.1 w -
            (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
              deadCoreLiftF x * W1p.value (mu := volume) deadCoreW1p0.1 x *
                W1p.value (mu := volume) w x ∂volume) :=
        hp1.sub hc2
      have h3 : Continuous fun w : W1p volume deadCoreDomain (ENNReal.ofReal 4) ↦
          (1 / 2 : ℝ) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
            deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (3 : ℝ) *
              W1p.value (mu := volume) deadCoreW1p0.1 x *
              |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
              W1p.value (mu := volume) w x ∂volume) :=
        continuous_const.mul hc3
      exact h12.sub h3
    exact isClosed_eq hcont_lhs continuous_const
  intro φ
  have hmem := w1p0Submodule_subset_of_isClosed hclosed deadCoreW1p0_weak_testFunction φ.2
  change _ = 0 at hmem
  have h4 : (ENNReal.ofReal 4).toReal = 4 := ENNReal.toReal_ofReal (by norm_num)
  simp_rw [pLaplacePairing_def, h4] at hmem
  rw [sub_sub] at hmem
  have heq := sub_eq_zero.mp hmem
  have h20 : (2 - 2 : ℝ) = 0 := by norm_num
  have h52 : (5 - 2 : ℝ) = 3 := by norm_num
  have h510 : (5 / (5 + 5 : ℝ)) = 1 / 2 := by norm_num
  simp only [h20, h52, h510, Real.rpow_zero, one_mul]
  rw [heq]
  congr 1
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

attribute [local irreducible] deadCoreLiftF deadCoreLiftH

/-- **Dead-core counterexample to strict positivity (`Kazemipoor,Ebrahimi.tex`, Section 1 lines
86–87 & Theorem 1.1; Section 3 lines 394–396 & 424–426).**
On `Ω = (-2, 2) ⊂ ℝ^1` with `p = 4, q = 2, r = s = 5, λ = μ = 1` (satisfying all standing
exponent assumptions `1 < q < p`, `r > p`, `s > p`, `r + s < p^* = ∞`), there exist continuous
sign-changing weights `f, g, h ∈ C(closure Ω)` and a nontrivial nonnegative weak solution
`uv₀ = (u₀, v₀) ∈ W^{1,4}_0(Ω)^2` of `(E_{1,1})` whose components vanish identically on the
dead-core set `{x ∈ Ω | 1 ≤ |x 0|}` of positive measure. -/
theorem exists_nonneg_weakSolution_with_deadCore :
    ∃ (f g h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (uv₀ : SystemSobolevSpace (volume : Measure (EuclideanSpace ℝ (Fin 1))) deadCoreDomain 4),
      (1 : ℝ) < 2 ∧ (2 : ℝ) < 4 ∧ (4 : ℝ) < 5 ∧ (4 : ℝ) < 5 ∧
      IsSubcriticalExponent 1 4 (5 + 5) ∧
      ContinuousOn f (closure (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      ContinuousOn g (closure (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      ContinuousOn h (closure (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), 0 < f x) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), f x < 0) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), 0 < g x) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), g x < 0) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), 0 < h x) ∧
      (∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), h x < 0) ∧
      uv₀ ≠ 0 ∧
      (∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        0 ≤ W1p.value (mu := volume) uv₀.1.1 x) ∧
      (∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        0 ≤ W1p.value (mu := volume) uv₀.2.1 x) ∧
      (∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
        1 ≤ |x 0| → W1p.value (mu := volume) uv₀.1.1 x = 0 ∧
          W1p.value (mu := volume) uv₀.2.1 x = 0) ∧
      IsWeakSolutionSystem f g h 4 2 5 5 1 1 uv₀ := by
  let uv₀ : SystemSobolevSpace volume deadCoreDomain 4 := (deadCoreW1p0, deadCoreW1p0)
  have hsub : IsSubcriticalExponent 1 4 (5 + 5) :=
    isSubcriticalExponent_of_lt_sobolevCritical (N := 1) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have hf_pos : ∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), 0 < deadCoreLiftF x := by
    refine ⟨EuclideanSpace.single 0 (1 / 3 : ℝ), ?_, ?_⟩
    · rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs]
      simp; norm_num
    · unfold deadCoreLiftF deadCoreWeightF
      have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 / 3 : ℝ)) 0 = 1 / 3 := by
        simp [EuclideanSpace.single]
      rw [hs0]
      split_ifs with hlt
      · have hcos : Real.cos (Real.pi * (1 / 3)) ≤ 1 := Real.cos_le_one _
        have hpow : (1 - (1 / 3 : ℝ) ^ 2) ^ 24 ≤ 1 := by norm_num
        nlinarith
      · norm_num at hlt
  have hf_neg : ∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), deadCoreLiftF x < 0 := by
    refine ⟨0, ?_, ?_⟩
    · rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_self]; norm_num
    · unfold deadCoreLiftF deadCoreWeightF; simp
  have hh_pos : ∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), 0 < deadCoreLiftH x := by
    refine ⟨0, ?_, ?_⟩
    · rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_self]; norm_num
    · unfold deadCoreLiftH deadCoreWeightH; simp
  have hh_neg : ∃ x ∈ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))), deadCoreLiftH x < 0 := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs]
      simp
    · unfold deadCoreLiftH deadCoreWeightH; simp [Real.cos_pi]
  have hu_nonneg : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
      0 ≤ W1p.value (mu := volume) deadCoreW1p0.1 x := by
    filter_upwards [deadCoreW1p_val_ae] with x hx
    rw [deadCoreW1p0_coe, hx]; dsimp only [deadCoreLiftU, deadCoreProfile]
    split_ifs with hlt
    · have hx2 : (x 0) ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
      exact pow_nonneg (by linarith) 3
    · exact le_rfl
  have hdead : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
      1 ≤ |x 0| → W1p.value (mu := volume) uv₀.1.1 x = 0 ∧
        W1p.value (mu := volume) uv₀.2.1 x = 0 := by
    filter_upwards [deadCoreW1p_val_ae] with x hx h1
    have hv : W1p.value (mu := volume) deadCoreW1p0.1 x = 0 := by
      rw [deadCoreW1p0_coe, hx]; dsimp only [deadCoreLiftU, deadCoreProfile]
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr h1)
      · rfl
    exact ⟨hv, hv⟩
  have hweak_one := deadCoreW1p0_weak_eq_zero
  have hweak_two : ∀ φ : W1p0 volume deadCoreDomain (ENNReal.ofReal 4),
      ∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪pLaplaceVec 4 (W1p.gradient (mu := volume) deadCoreW1p0.1 x),
            W1p.gradient (mu := volume) φ.1 x⟫_ℝ ∂volume =
        1 * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftF x * (|W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (2 - 2 : ℝ) *
            W1p.value (mu := volume) deadCoreW1p0.1 x) *
            W1p.value (mu := volume) φ.1 x ∂volume) +
        (5 / (5 + 5 : ℝ)) * (∫ x in (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
          deadCoreLiftH x * |W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 : ℝ) *
            (|W1p.value (mu := volume) deadCoreW1p0.1 x| ^ (5 - 2 : ℝ) *
              W1p.value (mu := volume) deadCoreW1p0.1 x) *
            W1p.value (mu := volume) φ.1 x ∂volume) := by
    intro φ
    rw [hweak_one φ]
    congr 1
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  exact ⟨deadCoreLiftF, deadCoreLiftF, deadCoreLiftH, uv₀,
    by norm_num, by norm_num, by norm_num, by norm_num, hsub,
    continuous_deadCoreLiftF.continuousOn, continuous_deadCoreLiftF.continuousOn,
    continuous_deadCoreLiftH.continuousOn,
    hf_pos, hf_neg, hf_pos, hf_neg, hh_pos, hh_neg,
    fun h0 ↦ deadCoreW1p0_ne_zero (congrArg Prod.fst h0), hu_nonneg, hu_nonneg, hdead,
    (isWeakSolutionSystem_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨hweak_one, hweak_two⟩⟩

/-- **Refutation of strict positivity for nontrivial nonnegative weak solutions under sign-changing
weights (`Kazemipoor,Ebrahimi.tex`, Section 1 lines 86–87; Section 3 lines 394–396, 424–426).**
It is false in general that every nontrivial nonnegative weak solution `(u, v)` of `(E_{λ,μ})`
under `1 < q < p < r, s`, `r + s < p^*`, and continuous sign-changing weights `f, g, h` satisfies
`u > 0, v > 0` almost everywhere in `Ω`. -/
theorem not_forall_strictlyPositive_of_nonneg_weakSolution :
    ¬ ∀ {N : ℕ} [NeZero N] {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
        {Ω : Opens (EuclideanSpace ℝ (Fin N))},
        (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty →
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ {f g h : EuclideanSpace ℝ (Fin N) → ℝ},
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
        ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
        ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < f x) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), f x < 0) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < g x) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), g x < 0) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < h x) →
        (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), h x < 0) →
        ∀ {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)],
        1 < q → q < p → p < r → p < s → IsSubcriticalExponent N p (r + s) →
        ∀ {lam mu : ℝ}, lam ≠ 0 → mu ≠ 0 →
        ∀ uv : SystemSobolevSpace m Ω p,
          uv ≠ 0 →
          (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv.1.1 x) →
          (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv.2.1 x) →
          IsWeakSolutionSystem f g h p q r s lam mu uv →
          (∀ᵐ x ∂m.restrict Ω, 0 < W1p.value (mu := m) uv.1.1 x) ∧
            (∀ᵐ x ∂m.restrict Ω, 0 < W1p.value (mu := m) uv.2.1 x) := by
  intro hall
  obtain ⟨f, g, h, uv₀, h12, h24, h45r, h45s, hsub, hf_c, hg_c, hh_c,
    hf_p, hf_n, hg_p, hg_n, hh_p, hh_n, huv_ne, huv_n1, huv_n2, hdead, hsol⟩ :=
    exists_nonneg_weakSolution_with_deadCore
  have hne : (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨0, by rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_self]; norm_num⟩
  have hpos := (hall hne Metric.isBounded_ball hf_c hg_c hh_c
    hf_p hf_n hg_p hg_n hh_p hh_n h12 h24 h45r h45s hsub
    one_ne_zero one_ne_zero uv₀ huv_ne huv_n1 huv_n2 hsol).1
  let B : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.ball (EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) (1 / 4 : ℝ)
  have hB_sub : B ⊆ (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [deadCoreDomain, Opens.coe_mk, Metric.mem_ball, dist_zero_right]
    have hs_norm : ‖EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)‖ = 3 / 2 := by
      rw [norm_fin1_eq_abs]; simp; norm_num
    calc ‖x‖ = ‖(x - EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) +
            EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖x - EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)‖ +
            ‖EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)‖ := norm_add_le _ _
      _ < 1 / 4 + 3 / 2 := by linarith
      _ < 2 := by norm_num
  have hB_dead : ∀ x ∈ B, 1 ≤ |x 0| := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, norm_fin1_eq_abs] at hx
    have hs0 : (x - EuclideanSpace.single (0 : Fin 1) (3 / 2 : ℝ)) 0 = x 0 - 3 / 2 := by
      simp [EuclideanSpace.single]
    rw [hs0, abs_lt] at hx
    have hx0 : 1 ≤ x 0 := by linarith
    exact hx0.trans (le_abs_self _)
  have hB_pos : 0 < volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) B := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hB_sub]
    exact Metric.measure_ball_pos volume _ (by norm_num)
  have h_ae_false : ∀ᵐ x ∂volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))),
      x ∉ B := by
    filter_upwards [hpos, hdead] with x hx_pos hx_dead hxB
    have h0 := (hx_dead (hB_dead x hxB)).1
    linarith
  have hB_zero : volume.restrict (deadCoreDomain : Set (EuclideanSpace ℝ (Fin 1))) B = 0 :=
    measure_mono_null (s := B) (t := {x | ¬ x ∉ B}) (fun _ hx hnot ↦ hnot hx)
      (ae_iff.mp h_ae_false)
  exact hB_pos.ne' hB_zero

end DeadCoreCounterexample

end Papers.arxiv_2511_21447
