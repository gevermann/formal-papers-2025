module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Power-Series Pseudo-Differential Operators and Core Laplace Rules

Formalizes the foundational operator calculus from Section 1 of R. D. George and C. Vignat,
"Exploring Integration by Differentiation" (`arXiv:2505.22896`,
`paper2.tex`):

1. **Power-series pseudo-differential operators**: `pseudoDiffOp`, `analyticPseudoDiffOp`, and
   `pseudoDiffOpPos`, acting via `∑' n, c n • (-1)^n • iteratedDeriv n Φ x`.
2. **Eigenfunction and shift identities** (`\label{main property}`):
   `∂_x^n e^{-xy} = (-y)^n e^{-xy}`, `f(-∂_x) e^{-xy} = f(y) e^{-xy}`, and
   `e^{-a ∂_x} g(x) = g(x - a)` in both real and complex settings.
3. **Laplace differentiation**: differentiating under Laplace-type integrals on measurable sets
   `I : Set ℝ`, finite intervals `[a, b]`, the half-line `(0, ∞)`, and the `x → 0⁺` limit.

## Main declarations

* `Papers.«arxiv-2505.22896».pseudoDiffOp`,
  `Papers.«arxiv-2505.22896».analyticPseudoDiffOp`,
  `Papers.«arxiv-2505.22896».pseudoDiffOpPos`
* `Papers.«arxiv-2505.22896».iteratedDeriv_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».iteratedDeriv_cexp_neg_mul`
* `Papers.«arxiv-2505.22896».pseudoDiffOp_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».analyticPseudoDiffOp_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_exp_shift`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_cexp_neg_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_cexp_shift`
* `Papers.«arxiv-2505.22896».iteratedDeriv_setIntegral_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_set`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Icc`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Ioi`,
  `Papers.«arxiv-2505.22896».tendsto_laplace_Ioi_nhdsGT_zero`

## Source correspondence

* `paper2.tex` Section 1 (`L42-96`), `\label{main property}` (`L53`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Nat

/-! ### Power-series pseudo-differential operators -/

section PseudoDiffDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Power-series pseudo-differential operator `f(-∂_x) Φ(x) = ∑' n, c n • (-1)^n • ∂_x^n Φ(x)`
associated to a scalar power series with coefficients `c : ℕ → 𝕜`. -/
noncomputable def pseudoDiffOp (c : ℕ → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) : F :=
  ∑' n : ℕ, c n • ((-1 : 𝕜) ^ n • iteratedDeriv n Φ x)

theorem pseudoDiffOp_def (c : ℕ → 𝕜) (Φ : 𝕜 → F) :
    pseudoDiffOp c Φ = fun x ↦ ∑' n : ℕ, c n • ((-1 : 𝕜) ^ n • iteratedDeriv n Φ x) := by
  rfl

@[simp]
theorem pseudoDiffOp_apply (c : ℕ → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) :
    pseudoDiffOp c Φ x = ∑' n : ℕ, c n • ((-1 : 𝕜) ^ n • iteratedDeriv n Φ x) := by
  rfl

/-- Analytic pseudo-differential operator `f(-∂_x) Φ(x)` formed from the Maclaurin coefficients
`iteratedDeriv n f 0 / n!` of `f`. -/
noncomputable def analyticPseudoDiffOp (f : 𝕜 → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) : F :=
  pseudoDiffOp (fun n ↦ iteratedDeriv n f 0 / (n ! : 𝕜)) Φ x

theorem analyticPseudoDiffOp_def (f : 𝕜 → 𝕜) (Φ : 𝕜 → F) :
    analyticPseudoDiffOp f Φ =
      pseudoDiffOp (fun n ↦ iteratedDeriv n f 0 / (n ! : 𝕜)) Φ := by
  rfl

@[simp]
theorem analyticPseudoDiffOp_apply (f : 𝕜 → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) :
    analyticPseudoDiffOp f Φ x =
      pseudoDiffOp (fun n ↦ iteratedDeriv n f 0 / (n ! : 𝕜)) Φ x := by
  rfl

/-- Positive-sign power-series differential operator `f(+∂_x) Φ(x) = ∑' n, c n • ∂_x^n Φ(x)`. -/
noncomputable def pseudoDiffOpPos (c : ℕ → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) : F :=
  ∑' n : ℕ, c n • iteratedDeriv n Φ x

theorem pseudoDiffOpPos_def (c : ℕ → 𝕜) (Φ : 𝕜 → F) :
    pseudoDiffOpPos c Φ = fun x ↦ ∑' n : ℕ, c n • iteratedDeriv n Φ x := by
  rfl

@[simp]
theorem pseudoDiffOpPos_apply (c : ℕ → 𝕜) (Φ : 𝕜 → F) (x : 𝕜) :
    pseudoDiffOpPos c Φ x = ∑' n : ℕ, c n • iteratedDeriv n Φ x := by
  rfl

/-- Local congruence: `pseudoDiffOp c Φ x` depends only on the germ of `Φ` near `x`. -/
theorem pseudoDiffOp_congr_eventuallyEq {c : ℕ → 𝕜} {Φ Ψ : 𝕜 → F} {x : 𝕜}
    (h : Φ =ᶠ[𝓝 x] Ψ) :
    pseudoDiffOp c Φ x = pseudoDiffOp c Ψ x := by
  simp only [pseudoDiffOp_apply]
  exact tsum_congr fun n ↦ by rw [h.iteratedDeriv_eq n]

/-- Local congruence for `pseudoDiffOpPos`: `pseudoDiffOpPos c Φ x` depends only on the germ
of `Φ` near `x`. -/
theorem pseudoDiffOpPos_congr_eventuallyEq {c : ℕ → 𝕜} {Φ Ψ : 𝕜 → F} {x : 𝕜}
    (h : Φ =ᶠ[𝓝 x] Ψ) :
    pseudoDiffOpPos c Φ x = pseudoDiffOpPos c Ψ x := by
  simp only [pseudoDiffOpPos_apply]
  exact tsum_congr fun n ↦ by rw [h.iteratedDeriv_eq n]

end PseudoDiffDefs

/-! ### Eigenfunction property and exponential shift -/

section CoreIdea

/-- Eigenfunction identity for the real exponential kernel:
`∂_x^n (e^{-x y}) = (-y)^n e^{-x y}` (`paper2.tex:49`). -/
theorem iteratedDeriv_exp_neg_mul (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t * y))) x = (-y) ^ n * Real.exp (-(x * y)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t * y))) =
        fun t : ℝ ↦ (-y) ^ n * Real.exp (-(t * y)) := funext ih
    rw [hcongr]
    have hd : HasDerivAt (fun t : ℝ ↦ (-y) ^ n * Real.exp (-(t * y)))
        ((-y) ^ n * (Real.exp (-(x * y)) * (-y))) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y)))
          (Real.exp (-(x * y)) * (-y)) x := by
        simpa [neg_mul] using ((hasDerivAt_id x).mul_const y).neg.exp
      exact hexp.const_mul ((-y) ^ n)
    rw [hd.deriv, pow_succ]
    ring

/-- Complex eigenfunction identity: `∂_z^n (e^{-z y}) = (-y)^n e^{-z y}`. -/
theorem iteratedDeriv_cexp_neg_mul (n : ℕ) (z w : ℂ) :
    iteratedDeriv n (fun t : ℂ ↦ Complex.exp (-(t * w))) z =
      (-w) ^ n * Complex.exp (-(z * w)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv n (fun t : ℂ ↦ Complex.exp (-(t * w))) =
        fun t : ℂ ↦ (-w) ^ n * Complex.exp (-(t * w)) := funext ih
    rw [hcongr]
    have hd : HasDerivAt (fun t : ℂ ↦ (-w) ^ n * Complex.exp (-(t * w)))
        ((-w) ^ n * (Complex.exp (-(z * w)) * (-w))) z := by
      have hexp : HasDerivAt (fun t : ℂ ↦ Complex.exp (-(t * w)))
          (Complex.exp (-(z * w)) * (-w)) z := by
        simpa [neg_mul] using ((hasDerivAt_id z).mul_const w).neg.cexp
      exact hexp.const_mul ((-w) ^ n)
    rw [hd.deriv, pow_succ]
    ring

/-- Core eigenfunction identity `\eqref{main property}` (`paper2.tex:54`):
for any convergent power series `f(y) = ∑' n, c n * y^n`,
`f(-∂_x)(e^{-xy}) = f(y) e^{-xy}`. -/
theorem pseudoDiffOp_exp_neg_mul {c : ℕ → ℝ} {y v : ℝ} (hc : HasSum (fun n ↦ c n * y ^ n) v)
    (x : ℝ) :
    pseudoDiffOp c (fun t : ℝ ↦ Real.exp (-(t * y))) x = v * Real.exp (-(x * y)) := by
  rw [pseudoDiffOp_apply]
  have hsum : HasSum (fun n : ℕ ↦ c n • ((-1 : ℝ) ^ n •
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t * y))) x)) (v * Real.exp (-(x * y))) := by
    refine (hc.mul_right (Real.exp (-(x * y)))).congr_fun fun n ↦ ?_
    rw [iteratedDeriv_exp_neg_mul]
    simp only [smul_eq_mul]
    rw [show (-y) ^ n = (-1 : ℝ) ^ n * y ^ n by rw [← mul_pow]; ring]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc c n * ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * y ^ n * Real.exp (-(x * y))))
        = c n * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (y ^ n * Real.exp (-(x * y)))) := by ring
      _ = c n * y ^ n * Real.exp (-(x * y)) := by rw [hsq]; ring
  exact hsum.tsum_eq

/-- Analytic version of `\eqref{main property}` (`paper2.tex:54`):
if `f` has power series `p` at `0` converging at `y` inside radius `r`, then
`analyticPseudoDiffOp f (fun t ↦ exp (-(t * y))) x = f y * exp (-(x * y))`. -/
theorem analyticPseudoDiffOp_exp_neg_mul {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r) {y : ℝ} (hy : y ∈ Metric.eball 0 r)
    (x : ℝ) :
    analyticPseudoDiffOp f (fun t : ℝ ↦ Real.exp (-(t * y))) x = f y * Real.exp (-(x * y)) := by
  rw [analyticPseudoDiffOp_apply]
  refine pseudoDiffOp_exp_neg_mul ?_ x
  have hsum := hf.hasSum_iteratedFDeriv (y := y) hy
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hlin : (iteratedFDeriv ℝ n f 0 fun _ ↦ (y : ℝ)) =
      (y ^ n) * iteratedDeriv n f 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hsmul : (fun _ : Fin n ↦ y) = fun _ ↦ y • (1 : ℝ) := funext fun _ ↦ by simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const]
  rw [smul_eq_mul, hlin, div_eq_mul_inv]
  ring

/-- Exponential shift rule (`paper2.tex:57`):
for any function `g` represented by its Taylor series on a ball containing `-a` around `x`,
`e^{-a ∂_x} g(x) = g(x - a)`. -/
theorem pseudoDiffOp_exp_shift {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x a : ℝ} {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p x r) (ha : -a ∈ Metric.eball 0 r) :
    pseudoDiffOp (fun n ↦ a ^ n / (n ! : ℝ)) g x = g (x - a) := by
  rw [pseudoDiffOp_apply]
  have hsum := hg.hasSum_iteratedFDeriv (y := -a) ha
  rw [show x + -a = x - a by ring] at hsum
  refine HasSum.tsum_eq (hsum.congr_fun fun n ↦ ?_)
  have hlin : (iteratedFDeriv ℝ n g x fun _ ↦ (-a : ℝ)) =
      (-a) ^ n * iteratedDeriv n g x := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hsmul : (fun _ : Fin n ↦ -a) = fun _ ↦ (-a) • (1 : ℝ) := funext fun _ ↦ by simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const]
  rw [hlin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [show (-a) ^ n = (-1 : ℝ) ^ n * a ^ n by rw [← mul_pow]; ring]
  ring

/-- Complex eigenfunction identity `\eqref{main property}` (`paper2.tex:54`):
for any convergent complex power series `f(w) = ∑' n, c n * w^n`,
`f(-∂_z)(e^{-z w}) = f(w) e^{-z w}`. -/
theorem pseudoDiffOp_cexp_neg_mul {c : ℕ → ℂ} {w v : ℂ} (hc : HasSum (fun n ↦ c n * w ^ n) v)
    (z : ℂ) :
    pseudoDiffOp c (fun t : ℂ ↦ Complex.exp (-(t * w))) z = v * Complex.exp (-(z * w)) := by
  rw [pseudoDiffOp_apply]
  have hsum : HasSum (fun n : ℕ ↦ c n • ((-1 : ℂ) ^ n •
      iteratedDeriv n (fun t : ℂ ↦ Complex.exp (-(t * w))) z)) (v * Complex.exp (-(z * w))) := by
    refine (hc.mul_right (Complex.exp (-(z * w)))).congr_fun fun n ↦ ?_
    rw [iteratedDeriv_cexp_neg_mul]
    simp only [smul_eq_mul]
    rw [show (-w) ^ n = (-1 : ℂ) ^ n * w ^ n by rw [← mul_pow]; ring]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc c n * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * w ^ n * Complex.exp (-(z * w))))
        = c n * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (w ^ n * Complex.exp (-(z * w)))) := by ring
      _ = c n * w ^ n * Complex.exp (-(z * w)) := by rw [hsq]; ring
  exact hsum.tsum_eq

/-- Complex exponential shift rule (`paper2.tex:57`):
for any complex analytic function `g` represented by its Taylor series on a ball containing
`-a` around `z`, `e^{-a ∂_z} g(z) = g(z - a)`. -/
theorem pseudoDiffOp_cexp_shift {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {z a : ℂ} {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p z r) (ha : -a ∈ Metric.eball 0 r) :
    pseudoDiffOp (fun n ↦ a ^ n / (n ! : ℂ)) g z = g (z - a) := by
  rw [pseudoDiffOp_apply]
  have hsum := hg.hasSum_iteratedFDeriv (y := -a) ha
  rw [show z + -a = z - a by ring] at hsum
  refine HasSum.tsum_eq (hsum.congr_fun fun n ↦ ?_)
  have hlin : (iteratedFDeriv ℂ n g z fun _ ↦ (-a : ℂ)) =
      (-a) ^ n * iteratedDeriv n g z := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hsmul : (fun _ : Fin n ↦ -a) = fun _ ↦ (-a) • (1 : ℂ) := funext fun _ ↦ by simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const]
  rw [hlin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [show (-a) ^ n = (-1 : ℂ) ^ n * a ^ n by rw [← mul_pow]; ring]
  ring

end CoreIdea

/-! ### Iterated derivatives under Laplace integrals -/

section LaplaceDifferentiation

/-- Differentiating under the integral sign `n` times for Laplace-type integrals over `I : Set ℝ`,
when `(y ↦ y^k * exp (-(u * y)) * g y)` is integrable on `I` for `u` near `x`. -/
theorem iteratedDeriv_setIntegral_exp_neg_mul {I : Set ℝ} (hI : MeasurableSet I)
    {g : ℝ → ℝ} {x₀ ε : ℝ}
    (hint : ∀ n : ℕ, ∀ x ∈ Metric.ball x₀ ε,
      IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(x * y)) * g y) I)
    (hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B I ∧
      ∀ x ∈ Metric.ball x₀ ε, ∀ y ∈ I, ‖(-y) ^ (n + 1) * Real.exp (-(x * y)) * g y‖ ≤ B y)
    (n : ℕ) :
    ∀ x ∈ Metric.ball x₀ ε,
      iteratedDeriv n (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * g y) x =
        ∫ y in I, (-y) ^ n * Real.exp (-(x * y)) * g y := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    obtain ⟨B, hBint, hBbound⟩ := hdom n
    have hball : Metric.ball x₀ ε ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hF_meas : ∀ᶠ u in 𝓝 x,
        AEStronglyMeasurable (fun y : ℝ ↦ (-y) ^ n * Real.exp (-(u * y)) * g y)
          (volume.restrict I) := by
      filter_upwards [hball] with u hu
      exact ((hint n u hu).const_mul ((-1 : ℝ) ^ n)).aestronglyMeasurable.congr
        (.of_forall fun y ↦ by
          dsimp only
          rw [show (-y) ^ n = (-1 : ℝ) ^ n * y ^ n by rw [← mul_pow]; ring]; ring)
    have hF_int : Integrable (fun y : ℝ ↦ (-y) ^ n * Real.exp (-(x * y)) * g y)
        (volume.restrict I) := by
      have hn := hint n x hx
      have heq : (fun y : ℝ ↦ (-y) ^ n * Real.exp (-(x * y)) * g y) =
          fun y ↦ (-1 : ℝ) ^ n * (y ^ n * Real.exp (-(x * y)) * g y) := by
        ext y; rw [show (-y) ^ n = (-1 : ℝ) ^ n * y ^ n by rw [← mul_pow]; ring]; ring
      rw [heq]
      exact hn.const_mul ((-1 : ℝ) ^ n)
    have hF'_meas : AEStronglyMeasurable
        (fun y : ℝ ↦ (-y) ^ (n + 1) * Real.exp (-(x * y)) * g y) (volume.restrict I) := by
      have hn := hint (n + 1) x hx
      have heq : (fun y : ℝ ↦ (-y) ^ (n + 1) * Real.exp (-(x * y)) * g y) =
          fun y ↦ (-1 : ℝ) ^ (n + 1) * (y ^ (n + 1) * Real.exp (-(x * y)) * g y) := by
        ext y; rw [show (-y) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * y ^ (n + 1) by
          rw [← mul_pow]; ring]; ring
      rw [heq]
      exact hn.aestronglyMeasurable.const_mul ((-1 : ℝ) ^ (n + 1))
    have h_bound : ∀ᵐ y ∂(volume.restrict I), ∀ u ∈ Metric.ball x₀ ε,
        ‖(-y) ^ (n + 1) * Real.exp (-(u * y)) * g y‖ ≤ B y := by
      filter_upwards [ae_restrict_mem hI] with y hy u hu
      exact hBbound u hu y hy
    have h_diff : ∀ᵐ y ∂(volume.restrict I), ∀ u ∈ Metric.ball x₀ ε,
        HasDerivAt (fun t : ℝ ↦ (-y) ^ n * Real.exp (-(t * y)) * g y)
          ((-y) ^ (n + 1) * Real.exp (-(u * y)) * g y) u := by
      refine .of_forall fun y u _ ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y))) (Real.exp (-(u * y)) * (-y)) u := by
        simpa [neg_mul] using ((hasDerivAt_id u).mul_const y).neg.exp
      convert (hd.const_mul ((-y) ^ n)).mul_const (g y) using 1
      rw [pow_succ]; ring
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
      h_bound hBint h_diff
    have hev : (fun u : ℝ ↦ ∫ y in I, (-y) ^ n * Real.exp (-(u * y)) * g y) =ᶠ[𝓝 x]
        iteratedDeriv n (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * g y) := by
      filter_upwards [hball] with u hu
      exact (ih u hu).symm
    exact (hd_int.2.congr_of_eventuallyEq hev.symm).deriv

/-- General set-integral integration by differentiation (`paper2.tex:79`, and Proposition 1
building block): under termwise dominated integrability,
`∫ y in I, (∑' n, c n * y ^ n) * exp (-(x * y)) * g y =
  pseudoDiffOp c (fun u ↦ ∫ y in I, exp (-(u * y)) * g y) x`. -/
theorem pseudoDiffOp_laplace_set {I : Set ℝ} (hI : MeasurableSet I) {c : ℕ → ℝ} {g : ℝ → ℝ}
    {x : ℝ}
    (hint : ∀ n : ℕ, IntegrableOn (fun y : ℝ ↦ c n * y ^ n * Real.exp (-(x * y)) * g y) I)
    (hsumnorm : Summable fun n : ℕ ↦ ∫ y in I, ‖c n * y ^ n * Real.exp (-(x * y)) * g y‖)
    (hderiv : ∀ n : ℕ,
      iteratedDeriv n (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * g y) x =
        ∫ y in I, (-y) ^ n * Real.exp (-(x * y)) * g y) :
    ∫ y in I, (∑' n : ℕ, c n * y ^ n) * Real.exp (-(x * y)) * g y =
      pseudoDiffOp c (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * g y) x := by
  have htsum : (∫ y in I, ∑' n : ℕ, c n * y ^ n * Real.exp (-(x * y)) * g y) =
      ∑' n : ℕ, ∫ y in I, c n * y ^ n * Real.exp (-(x * y)) * g y :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsumnorm).symm
  have hcongr1 : (fun y : ℝ ↦ (∑' n : ℕ, c n * y ^ n) * Real.exp (-(x * y)) * g y) =
      fun y : ℝ ↦ ∑' n : ℕ, c n * y ^ n * Real.exp (-(x * y)) * g y := by
    ext y
    rw [← tsum_mul_right, ← tsum_mul_right]
  rw [hcongr1, htsum, pseudoDiffOp_apply]
  refine tsum_congr fun n ↦ ?_
  rw [hderiv n, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hI fun y _ ↦ ?_
  rw [show (-y) ^ n = (-1 : ℝ) ^ n * y ^ n by rw [← mul_pow]; ring]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc c n * y ^ n * Real.exp (-(x * y)) * g y
      = c n * (1 * (y ^ n * Real.exp (-(x * y)) * g y)) := by ring
    _ = c n * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n * (y ^ n * Real.exp (-(x * y)) * g y)) := by rw [hsq]
    _ = c n * ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * y ^ n * Real.exp (-(x * y)) * g y)) := by ring

/-- Finite-interval integration by differentiation (`paper2.tex:83`):
for `a ≤ b`, `x ≠ 0`, and `f(y) = ∑' n, c n * y^n` converging absolutely on `[a, b]` with
`∑' n, |c n| * (max |a| |b|)^n < ∞`,
`∫ y in a..b, f y * exp (-(x * y)) =
  pseudoDiffOp c (fun u ↦ (exp (-(a * u)) - exp (-(b * u))) / u) x`. -/
theorem pseudoDiffOp_laplace_Icc {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (habs : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n) :
    ∫ y in a..b, (∑' n : ℕ, c n * y ^ n) * Real.exp (-(x * y)) =
      pseudoDiffOp c (fun u : ℝ ↦ (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u) x := by
  let M : ℝ := max |a| |b|
  let E : ℝ := Real.exp ((|x| + 1) * M)
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  have hIcc_bound : ∀ y ∈ Ioc a b, |y| ≤ M := fun y hy ↦ by
    have hy' : y ∈ Icc a b := Ioc_subset_Icc_self hy
    exact abs_le.mpr ⟨by linarith [abs_le.mp (le_max_left |a| |b| : |a| ≤ M), hy'.1],
      by linarith [abs_le.mp (le_max_right |a| |b| : |b| ≤ M), hy'.2]⟩
  have h_eval : ∀ u : ℝ, u ≠ 0 →
      (∫ y in Ioc a b, Real.exp (-(u * y))) = (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u := by
    intro u hu
    rw [← intervalIntegral.integral_of_le hab]
    have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -Real.exp (-(u * t)) / u)
        (Real.exp (-(u * y))) y := fun y _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(u * t)))
          (Real.exp (-(u * y)) * (-u)) y := by
        simpa [neg_mul] using ((hasDerivAt_id y).const_mul u).neg.exp
      convert (hexp.neg.div_const u) using 1
      field_simp [hu]
    have hint_exp : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-(u * y))) volume a b :=
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(u * y))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp]
    field_simp [hu]; ring
  have hint_all : ∀ n : ℕ, ∀ u ∈ Metric.ball x (1 / 2),
      IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(u * y)) * 1) (Ioc a b) := fun n u _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ y ^ n * Real.exp (-(u * y)) * 1).continuousOn
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
      ∀ u ∈ Metric.ball x (1 / 2), ∀ y ∈ Ioc a b,
        ‖(-y) ^ (n + 1) * Real.exp (-(u * y)) * 1‖ ≤ B y := fun n ↦ by
    refine ⟨fun _ ↦ M ^ (n + 1) * E, integrableOn_const (hs := measure_Ioc_lt_top.ne), ?_⟩
    intro u hu y hy
    have hu_abs : |u| ≤ |x| + 1 := by
      have hdist : |u - x| < 1 / 2 := by simpa [Real.dist_eq] using hu
      linarith [abs_sub_abs_le_abs_sub u x]
    have hyM : |y| ≤ M := hIcc_bound y hy
    have hexp_le : Real.exp (-(u * y)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      calc -(u * y) ≤ |u * y| := neg_le_abs _
        _ = |u| * |y| := abs_mul u y
        _ ≤ (|x| + 1) * M := mul_le_mul hu_abs hyM (abs_nonneg y) (by positivity)
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hyM (n + 1)) hexp_le
      (Real.exp_pos _).le (pow_nonneg hM (n + 1))
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioc hint_all hdom
  have hev : (fun u : ℝ ↦ (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u) =ᶠ[𝓝 x]
      fun u : ℝ ↦ ∫ y in Ioc a b, Real.exp (-(u * y)) * 1 := by
    filter_upwards [eventually_ne_nhds hx] with u hu
    simpa only [mul_one] using (h_eval u hu).symm
  have hderiv_at_x : ∀ n : ℕ,
      iteratedDeriv n (fun u : ℝ ↦ ∫ y in Ioc a b, Real.exp (-(u * y)) * 1) x =
        ∫ y in Ioc a b, (-y) ^ n * Real.exp (-(x * y)) * 1 := fun n ↦
    hderiv n x (Metric.mem_ball_self (by norm_num))
  have hint_c : ∀ n : ℕ,
      IntegrableOn (fun y : ℝ ↦ c n * y ^ n * Real.exp (-(x * y)) * 1) (Ioc a b) := fun n ↦
    (by fun_prop : Continuous fun y : ℝ ↦ c n * y ^ n * Real.exp (-(x * y)) * 1).continuousOn
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsumnorm : Summable fun n : ℕ ↦
      ∫ y in Ioc a b, ‖c n * y ^ n * Real.exp (-(x * y)) * 1‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((habs.mul_right (Real.exp (|x| * M) * (b - a))))
    have hbound : ∫ y in Ioc a b, ‖c n * y ^ n * Real.exp (-(x * y)) * 1‖ ≤
        ∫ _ in Ioc a b, |c n| * M ^ n * Real.exp (|x| * M) := by
      refine setIntegral_mono_on (hint_c n).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y hy ↦ ?_
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(x * y)) ≤ Real.exp (|x| * M) := by
        refine Real.exp_le_exp.mpr ((neg_le_abs (x * y)).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hIcc_bound y hy) (abs_nonneg x)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hIcc_bound y hy) n)
          (abs_nonneg _))
        hexp (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hM n))
    refine hbound.trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
    exact le_of_eq (by ring)
  have hmain := pseudoDiffOp_laplace_set measurableSet_Ioc hint_c hsumnorm hderiv_at_x
  have hcong : pseudoDiffOp c (fun u : ℝ ↦ ∫ y in Ioc a b, Real.exp (-(u * y)) * 1) x =
      pseudoDiffOp c (fun u : ℝ ↦ (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u) x :=
    pseudoDiffOp_congr_eventuallyEq hev.symm
  rw [hcong] at hmain
  rw [intervalIntegral.integral_of_le hab]
  simpa only [mul_one] using hmain

/-- Half-line Laplace integration by differentiation (`paper2.tex:70`):
for `x > 0` and power series `f(y) = ∑' n, c n * y^n` satisfying `∑' n, |c n| * n! / x^(n+1) < ∞`,
`∫ y in Ioi 0, f y * exp (-(x * y)) = pseudoDiffOp c (fun u ↦ u⁻¹) x`. -/
theorem pseudoDiffOp_laplace_Ioi {c : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (habs : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / x ^ (n + 1)) :
    ∫ y in Ioi 0, (∑' n : ℕ, c n * y ^ n) * Real.exp (-(x * y)) =
      pseudoDiffOp c (fun u : ℝ ↦ u⁻¹) x := by
  have heval_inv : ∀ u : ℝ, 0 < u → (∫ y in Ioi (0 : ℝ), Real.exp (-(u * y))) = u⁻¹ := by
    intro u hu
    simpa [pow_zero, one_mul, pow_one, one_div] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hu
  let ε : ℝ := x / 2
  have hε : 0 < ε := half_pos hx
  have hpos_ball : ∀ u ∈ Metric.ball x ε, x / 2 < u := fun u hu ↦ by
    have : |u - x| < x / 2 := by simpa [Real.dist_eq, ε] using hu
    linarith [(abs_lt.mp this).1]
  have hint_all : ∀ n : ℕ, ∀ u ∈ Metric.ball x ε,
      IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(u * y)) * 1) (Ioi 0) := fun n u hu ↦ by
    simpa only [mul_one] using
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n (lt_trans (half_pos hx) (hpos_ball u hu))
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ u ∈ Metric.ball x ε, ∀ y ∈ Ioi 0,
        ‖(-y) ^ (n + 1) * Real.exp (-(u * y)) * 1‖ ≤ B y := fun n ↦ by
    refine ⟨fun y ↦ y ^ (n + 1) * Real.exp (-((x / 2) * y)),
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) (half_pos hx), ?_⟩
    intro u hu y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hu_gt : x / 2 < u := hpos_ball u hu
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hy0,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hy0.le _)
    nlinarith [hy0.le]
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioi hint_all hdom
  have hev : (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 x]
      fun u : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-(u * y)) * 1 := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    simpa using (heval_inv u hu).symm
  have hderiv_at_x : ∀ n : ℕ,
      iteratedDeriv n (fun u : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-(u * y)) * 1) x =
        ∫ y in Ioi 0, (-y) ^ n * Real.exp (-(x * y)) * 1 := fun n ↦
    hderiv n x (Metric.mem_ball_self hε)
  have hint_c : ∀ n : ℕ,
      IntegrableOn (fun y : ℝ ↦ c n * y ^ n * Real.exp (-(x * y)) * 1) (Ioi 0) := fun n ↦ by
    have h := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hx).const_mul (c n)
    refine h.congr (.of_forall fun y ↦ by ring)
  have hsumnorm : Summable fun n : ℕ ↦
      ∫ y in Ioi (0 : ℝ), ‖c n * y ^ n * Real.exp (-(x * y)) * 1‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) habs
    have hcongr : ∫ y in Ioi (0 : ℝ), ‖c n * y ^ n * Real.exp (-(x * y)) * 1‖ =
        |c n| * ∫ y in Ioi (0 : ℝ), y ^ n * Real.exp (-(x * y)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := mem_Ioi.mp hy
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hy0.le n),
        abs_of_pos (Real.exp_pos _)]
      ring
    rw [hcongr, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hx]
    exact le_of_eq (by ring)
  have hmain := pseudoDiffOp_laplace_set measurableSet_Ioi hint_c hsumnorm hderiv_at_x
  have hcong : pseudoDiffOp c (fun u : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-(u * y)) * 1) x =
      pseudoDiffOp c (fun u : ℝ ↦ u⁻¹) x := by
    refine pseudoDiffOp_congr_eventuallyEq hev.symm
  rw [hcong] at hmain
  simpa only [mul_one] using hmain

/-- Justification of the Laplace-limit exchange (`paper2.tex:94-95`): for any `f` integrable on
`(0, ∞)`, `lim_{x → 0⁺} ∫_0^∞ f(y) e^{-xy} dy = ∫_0^∞ f(y) dy`. -/
theorem tendsto_laplace_Ioi_nhdsGT_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ), f y * Real.exp (-(x * y))) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    ?_ ?_ hf.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with x _
    exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx0.le hy0.le)))
  · filter_upwards with y
    simpa using (tendsto_const_nhds (x := f y)).mul
      ((Real.continuous_exp.comp ((continuous_id.mul_const y).neg)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds)

end LaplaceDifferentiation

end Papers.arxiv_2505_22896
