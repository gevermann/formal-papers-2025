module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Damped Wave Modified Bessel $I_0$ Fundamental Formula (`arXiv:2512.22366v1`, §4.3)

Develops the classical one-dimensional damped wave predicate `IsClassicalDampedWave1D` and proves
that the modified Bessel $I_0$ integral formula `dampedWaveZeroDispSol` for zero initial
displacement ($v(0, x) = 0$) and initial velocity $\partial_\tau v(0, x) = g(x)$ solves
$\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ on $(0, \infty) \times \mathbb{R}$
for any $g \in C^2(\mathbb{R})$ and $\beta, c > 0$.

## Main declarations

- `IsClassicalDampedWave1D`: classical 1D damped wave equation
  $\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ on
  $(0, \infty) \times \mathbb{R}$.
- `dampedWaveZeroDispSol`: explicit modified Bessel $I_0$ solution for zero initial displacement.
- `hasDerivAt_dampedWaveZeroDispSol_zero`, `deriv_dampedWaveZeroDispSol_zero`: initial velocity
  verification $\partial_\tau v(0, x) = g(x)$.
- `dampedWaveZeroDispSol_isClassicalDampedWave1D`: PDE verification for $\beta, c > 0$ and
  $g \in C^2(\mathbb{R})$.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 4.3, lines 423–447).

## Formalization Notes

See `Papers/arxiv_2512_22366/SemigroupAndWave.lean` and `README.md#formalization-notes` for
the omitted $I_1$ displacement term when initial displacement $f \neq 0$.
-/

namespace Papers.arxiv_2512_22366

open Filter MeasureTheory Set
open scoped ContDiff Topology

public section

noncomputable section

/-- One-dimensional classical damped wave equation
$\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ for
$(\tau, x) \in (0, \infty) \times \mathbb{R}$. -/
def IsClassicalDampedWave1D (β c : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ x : ℝ, 0 < τ →
    deriv (fun s ↦ deriv (fun r ↦ v r x) s) τ + β * deriv (fun s ↦ v s x) τ =
      c ^ 2 * deriv (deriv (v τ)) x

/-- Definitional unfolding of `IsClassicalDampedWave1D`. -/
theorem isClassicalDampedWave1D_def (β c : ℝ) (v : ℝ → ℝ → ℝ) :
    IsClassicalDampedWave1D β c v =
      (∀ τ x : ℝ, 0 < τ →
        deriv (fun s ↦ deriv (fun r ↦ v r x) s) τ + β * deriv (fun s ↦ v s x) τ =
          c ^ 2 * deriv (deriv (v τ)) x) := by
  rfl

/-- Pointwise characterization of `IsClassicalDampedWave1D`. -/
@[simp]
theorem isClassicalDampedWave1D_iff (β c : ℝ) (v : ℝ → ℝ → ℝ) :
    IsClassicalDampedWave1D β c v ↔
      ∀ τ x : ℝ, 0 < τ →
        deriv (fun s ↦ deriv (fun r ↦ v r x) s) τ + β * deriv (fun s ↦ v s x) τ =
          c ^ 2 * deriv (deriv (v τ)) x := by
  rfl

/-- Explicit modified Bessel $I_0$ solution of the classical damped wave equation
$\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ with zero initial displacement
$v(0, x) = 0$ and initial velocity $\partial_\tau v(0, x) = g(x)$. -/
def dampedWaveZeroDispSol (β c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  (Real.exp (-β * τ / 2) / (2 * c)) *
    ∫ y in (x - c * τ)..(x + c * τ),
      g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2))

/-- Definitional unfolding of `dampedWaveZeroDispSol`. -/
theorem dampedWaveZeroDispSol_def (β c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) :
    dampedWaveZeroDispSol β c g τ x =
      (Real.exp (-β * τ / 2) / (2 * c)) *
        ∫ y in (x - c * τ)..(x + c * τ),
          g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) := by
  rfl

/-- Evaluation lemma for `dampedWaveZeroDispSol`. -/
@[simp]
theorem dampedWaveZeroDispSol_apply (β c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) :
    dampedWaveZeroDispSol β c g τ x =
      (Real.exp (-β * τ / 2) / (2 * c)) *
        ∫ y in (x - c * τ)..(x + c * τ),
          g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) := by
  rfl

/-- At $\tau = 0$, `dampedWaveZeroDispSol β c g 0 x = 0`. -/
theorem dampedWaveZeroDispSol_zero (β c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    dampedWaveZeroDispSol β c g 0 x = 0 := by
  simp

/-! #### Private smooth hypergeometric kernel $K(w) = {}_0F_1(; 1; w / 4)$ -/

private abbrev regHGF1 (k : ℝ) (y : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {((k : ℝ) : ℂ)} (y : ℝ)).re

private lemma hasDerivAt_regHGF1 (k y : ℝ) :
    HasDerivAt (regHGF1 k) (regHGF1 (k + 1) y) y := by
  have h := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re k y
  simpa only [regHGF1, Complex.ofReal_add, Complex.ofReal_one] using h

private lemma continuous_regHGF1 (k : ℝ) : Continuous (regHGF1 k) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_regHGF1 k y).continuousAt

private def besselKernel (w : ℝ) : ℝ :=
  regHGF1 1 (w / 4)

private def besselKernel' (w : ℝ) : ℝ :=
  (1 / 4 : ℝ) * regHGF1 2 (w / 4)

private def besselKernel'' (w : ℝ) : ℝ :=
  (1 / 16 : ℝ) * regHGF1 3 (w / 4)

private lemma hasDerivAt_besselKernel (w : ℝ) :
    HasDerivAt besselKernel (besselKernel' w) w := by
  have h := (hasDerivAt_regHGF1 1 (w / 4)).comp w ((hasDerivAt_id w).div_const 4)
  refine h.congr_deriv ?_
  dsimp only [Function.comp_apply, besselKernel']
  ring

private lemma hasDerivAt_besselKernel' (w : ℝ) :
    HasDerivAt besselKernel' (besselKernel'' w) w := by
  have h := ((hasDerivAt_regHGF1 2 (w / 4)).comp w ((hasDerivAt_id w).div_const 4)).const_mul
    (1 / 4 : ℝ)
  refine h.congr_deriv ?_
  dsimp only [Function.comp_apply, besselKernel'']
  ring

@[fun_prop]
private lemma continuous_besselKernel : Continuous besselKernel :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_besselKernel w).continuousAt

@[fun_prop]
private lemma continuous_besselKernel' : Continuous besselKernel' :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_besselKernel' w).continuousAt

@[fun_prop]
private lemma continuous_besselKernel'' : Continuous besselKernel'' :=
  continuous_const.mul ((continuous_regHGF1 3).comp (continuous_id.div_const 4))

private lemma besselKernel_zero : besselKernel 0 = 1 := by
  dsimp only [besselKernel, regHGF1]
  have h0 : (((0 / 4 : ℝ) : ℂ)) = (0 : ℂ) := by norm_num
  rw [h0, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, Real.Gamma_one, inv_one]

private lemma besselKernel_ode (w : ℝ) :
    4 * w * besselKernel'' w + 4 * besselKernel' w = besselKernel w := by
  have h := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ) (((w / 4 : ℝ) : ℂ)))
  rw [Complex.add_re, one_mul, Complex.re_ofReal_mul] at h
  have h1 : ((1 : ℂ) + 1) = (((2 : ℝ) : ℂ)) := by norm_num
  have h2 : ((1 : ℂ) + 2) = (((3 : ℝ) : ℂ)) := by norm_num
  rw [h1, h2] at h
  dsimp only [besselKernel, besselKernel', besselKernel''] at *
  have h1' : (1 : ℂ) = (((1 : ℝ) : ℂ)) := by norm_num
  rw [h1'] at h
  linarith

private lemma besselI_zero_eq_besselKernel (z : ℝ) : Real.besselI 0 z = besselKernel (z ^ 2) := by
  rw [Real.besselI_eq_rpow_mul, Real.rpow_zero, one_mul]
  have h1 : ((0 + 1 : ℝ) : ℂ) = (((1 : ℝ) : ℂ)) := by norm_num
  have h2 : (z / 2) ^ 2 = z ^ 2 / 4 := by ring
  rw [h1, h2]
  rfl

private lemma besselI_zero_sqrt_eq_besselKernel {β c τ x y : ℝ}
    (hnonneg : 0 ≤ τ ^ 2 - (y - x) ^ 2 / c ^ 2) :
    Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) =
      besselKernel ((β ^ 2 / 4) * (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) := by
  rw [besselI_zero_eq_besselKernel]
  congr 1
  rw [mul_pow, Real.sq_sqrt hnonneg]
  ring

private lemma dampedWaveZeroDispSol_eq_fixed_integral (β : ℝ) {c : ℝ} (hc : c ≠ 0)
    (g : ℝ → ℝ) (τ x : ℝ) :
    dampedWaveZeroDispSol β c g τ x =
      (Real.exp (-β * τ / 2) / 2) *
        (τ * ∫ s in (-1 : ℝ)..1,
          g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2))) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · have hcτ : c * τ ≠ 0 := mul_ne_zero hc hτ
    have hsub :
        (∫ y in (x - c * τ)..(x + c * τ),
          g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2))) =
        (c * τ) * ∫ s in (-1 : ℝ)..1,
          g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2)) := by
      have hchange := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1)
        (f := fun y ↦ g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)))
        hcτ x
      simp only [mul_neg, mul_one, neg_add_eq_sub, add_comm (c * τ) x, smul_eq_mul] at hchange
      have hint_eq :
          (∫ s in (-1 : ℝ)..1,
            g (c * τ * s + x) *
              Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (c * τ * s + x - x) ^ 2 / c ^ 2))) =
          ∫ s in (-1 : ℝ)..1,
            g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have harg : τ ^ 2 - (c * τ * s + x - x) ^ 2 / c ^ 2 = τ ^ 2 * (1 - s ^ 2) := by
          have : c * τ * s + x - x = c * τ * s := by ring
          rw [this]
          field_simp [hc]
        have hnonneg : 0 ≤ τ ^ 2 - (c * τ * s + x - x) ^ 2 / c ^ 2 := by
          rw [harg]
          exact mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hs_sq)
        rw [besselI_zero_sqrt_eq_besselKernel hnonneg, harg, add_comm (c * τ * s) x,
          ← mul_assoc (β ^ 2 / 4)]
      rw [hint_eq] at hchange
      calc (∫ y in (x - c * τ)..(x + c * τ),
            g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)))
          = (c * τ) * ((c * τ)⁻¹ * ∫ y in (x - c * τ)..(x + c * τ),
              g y * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcτ, one_mul]
        _ = (c * τ) * ∫ s in (-1 : ℝ)..1,
              g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2)) := by
            rw [hchange]
    rw [dampedWaveZeroDispSol_def, hsub]
    field_simp [hc]

private lemma continuous_uncurry_shift_mul (x c : ℝ) :
    Continuous (Function.uncurry fun r s : ℝ ↦ x + c * r * s) :=
  continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd)

private lemma continuous_uncurry_quad_weight (a : ℝ) :
    Continuous (Function.uncurry fun r s : ℝ ↦ a * r ^ 2 * (1 - s ^ 2)) :=
  (continuous_const.mul (continuous_fst.pow 2)).mul (continuous_const.sub (continuous_snd.pow 2))

private lemma hasDerivAt_integral_Icc_neg_one_one (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ t s : ℝ, HasDerivAt (fun r ↦ F r s) (F' t s) t) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (-1 : ℝ)..1, F t s) (∫ s in (-1 : ℝ)..1, F' t₀ s) t₀ := by
  have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'.continuousOn
  have hbound : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioc (-1 : ℝ) 1),
      ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖F' t s‖ ≤ C := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs t ht
    exact hC (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Eventually.of_forall fun t ↦
      (hF.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp ((continuous_const (y := t₀)).prodMk continuous_id)).integrableOn_Ioc)
    ((hF'.comp ((continuous_const (y := t₀)).prodMk continuous_id)).aestronglyMeasurable)
    hbound
    (integrable_const C)
    (Eventually.of_forall fun s t _ ↦ hderiv t s)
  convert h_dom.2 using 2 with t
  · simp [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  · simp [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Initial velocity $\partial_\tau v(0, x) = g(x)$ for `dampedWaveZeroDispSol` when `c > 0` and
`Continuous g`. -/
theorem hasDerivAt_dampedWaveZeroDispSol_zero (β : ℝ) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun τ ↦ dampedWaveZeroDispSol β c g τ x) (g x) 0 := by
  let G : ℝ → ℝ := fun τ ↦ ∫ s in (-1 : ℝ)..1,
    g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2))
  have hG_cont : Continuous G := by
    have hcont2 : Continuous (Function.uncurry fun τ s : ℝ ↦
        g (x + c * τ * s) * besselKernel ((β ^ 2 / 4) * τ ^ 2 * (1 - s ^ 2))) :=
      (hg.comp (continuous_uncurry_shift_mul x c)).mul
        (continuous_besselKernel.comp (continuous_uncurry_quad_weight (β ^ 2 / 4)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 _ _
  have hG_zero : G 0 = 2 * g x := by
    simp only [G, mul_zero, add_zero, zero_pow two_ne_zero, zero_mul, besselKernel_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hτG : HasDerivAt (fun τ ↦ τ * G τ) (2 * g x) 0 := by
    have hlim : Tendsto (fun τ : ℝ ↦ (τ - 0)⁻¹ • (τ * G τ - 0 * G 0))
        (nhdsWithin 0 {0}ᶜ) (nhds (2 * g x)) := by
      have hcont_at : Tendsto G (nhdsWithin 0 {0}ᶜ) (nhds (2 * g x)) := by
        rw [← hG_zero]
        exact hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hcont_at.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : τ ≠ 0) ↦ ?_)
      simp [smul_eq_mul, inv_mul_cancel_left₀ hτ]
    rw [hasDerivAt_iff_tendsto_slope]
    refine hlim.congr fun τ ↦ ?_
    simp [slope_def_field]
    ring
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-β * τ / 2) / 2) (-β / 4) 0 := by
    have hlin : HasDerivAt (fun τ ↦ -β * τ / 2) (-β / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-β)).div_const 2
    convert (hlin.exp).div_const 2 using 1
    simp; ring
  have hprod : HasDerivAt (fun τ ↦ (Real.exp (-β * τ / 2) / 2) * (τ * G τ)) (g x) 0 := by
    convert hexp.mul hτG using 1
    simp
  have hfn : (fun τ ↦ dampedWaveZeroDispSol β c g τ x) =
      fun τ ↦ (Real.exp (-β * τ / 2) / 2) * (τ * G τ) :=
    funext fun τ ↦ dampedWaveZeroDispSol_eq_fixed_integral β hc.ne' g τ x
  rwa [hfn]

/-- Derivative evaluation $\partial_\tau v(0, x) = g(x)$ for `dampedWaveZeroDispSol`. -/
theorem deriv_dampedWaveZeroDispSol_zero (β : ℝ) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (x : ℝ) :
    deriv (fun τ ↦ dampedWaveZeroDispSol β c g τ x) 0 = g x :=
  (hasDerivAt_dampedWaveZeroDispSol_zero β hc hg x).deriv

/-! #### Private second-order PDE verification for `dampedWaveZeroDispSol` -/

private def intKernel0 (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))

private def intKernel0S (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, s * g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))

private def intKernel1 (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))

private def intKernel1S (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, s * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))

private def intKernel1OneSubSq (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))

private def intKernel2OneSubSq (a c : ℝ) (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * g (x + c * τ * s) * besselKernel'' (a * τ ^ 2 * (1 - s ^ 2))

private lemma hasDerivAt_intKernel0_space (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (τ x : ℝ) :
    HasDerivAt (fun z ↦ intKernel0 a c g τ z) (intKernel0 a c (deriv g) τ x) x := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hshift : Continuous (Function.uncurry fun z s : ℝ ↦ z + c * τ * s) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hquad : Continuous (Function.uncurry fun _ s : ℝ ↦ a * τ ^ 2 * (1 - s ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_snd.pow 2))
  refine hasDerivAt_integral_Icc_neg_one_one
    (fun z s ↦ g (z + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2)))
    (fun z s ↦ deriv g (z + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2)))
    ((hg0.comp hshift).mul (continuous_besselKernel.comp hquad))
    ((hg1.comp hshift).mul (continuous_besselKernel.comp hquad))
    (fun z s ↦ ?_) x
  have hlin : HasDerivAt (fun r ↦ r + c * τ * s) 1 z := by
    simpa using (hasDerivAt_id z).add_const (c * τ * s)
  have hg_at : HasDerivAt g (deriv g (z + c * τ * s)) (z + c * τ * s) :=
    (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
  simpa using (hg_at.comp z hlin).mul_const (besselKernel (a * τ ^ 2 * (1 - s ^ 2)))

private lemma hasDerivAt_intKernel0_time (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (τ x : ℝ) :
    HasDerivAt (fun r ↦ intKernel0 a c g r x)
      (c * intKernel0S a c (deriv g) τ x + 2 * a * τ * intKernel1OneSubSq a c g τ x) τ := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hshift := continuous_uncurry_shift_mul x c
  have hquad := continuous_uncurry_quad_weight a
  have hcontF' : Continuous (Function.uncurry fun r s : ℝ ↦
      c * (s * deriv g (x + c * r * s) * besselKernel (a * r ^ 2 * (1 - s ^ 2))) +
        2 * a * r * ((1 - s ^ 2) * g (x + c * r * s) *
          besselKernel' (a * r ^ 2 * (1 - s ^ 2)))) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        c * (p.2 * deriv g (x + c * p.1 * p.2) * besselKernel (a * p.1 ^ 2 * (1 - p.2 ^ 2))) :=
      continuous_const.mul ((continuous_snd.mul (hg1.comp hshift)).mul
        (continuous_besselKernel.comp hquad))
    have h2 : Continuous fun p : ℝ × ℝ ↦
        2 * a * p.1 * ((1 - p.2 ^ 2) * g (x + c * p.1 * p.2) *
          besselKernel' (a * p.1 ^ 2 * (1 - p.2 ^ 2))) :=
      (continuous_const.mul continuous_fst).mul
        (((continuous_const.sub (continuous_snd.pow 2)).mul (hg0.comp hshift)).mul
          (continuous_besselKernel'.comp hquad))
    exact h1.add h2
  have hmain := hasDerivAt_integral_Icc_neg_one_one
    (fun r s ↦ g (x + c * r * s) * besselKernel (a * r ^ 2 * (1 - s ^ 2)))
    (fun r s ↦ c * (s * deriv g (x + c * r * s) * besselKernel (a * r ^ 2 * (1 - s ^ 2))) +
      2 * a * r * ((1 - s ^ 2) * g (x + c * r * s) * besselKernel' (a * r ^ 2 * (1 - s ^ 2))))
    ((hg0.comp hshift).mul (continuous_besselKernel.comp hquad))
    hcontF' (fun r s ↦ ?_) τ
  · refine hmain.congr_deriv ?_
    have hi1 : IntervalIntegrable (fun s : ℝ ↦
        c * (s * deriv g (x + c * τ * s) *
          besselKernel (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
      (continuous_const.mul ((continuous_id.mul (hg1.comp (by fun_prop))).mul
        (continuous_besselKernel.comp (by fun_prop)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s : ℝ ↦
        2 * a * τ * ((1 - s ^ 2) * g (x + c * τ * s) *
          besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
      (continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).mul
        (hg0.comp (by fun_prop))).mul
        (continuous_besselKernel'.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  · have hlin : HasDerivAt (fun u ↦ x + c * u * s) (c * s) r := by
      have h1 : HasDerivAt (fun u ↦ c * u * s) (c * 1 * s) r :=
        ((hasDerivAt_id r).const_mul c).mul_const s
      simpa using h1.const_add x
    have hg_at : HasDerivAt g (deriv g (x + c * r * s)) (x + c * r * s) :=
      (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hw : HasDerivAt (fun u ↦ a * u ^ 2 * (1 - s ^ 2)) (a * (2 * r) * (1 - s ^ 2)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul a).mul_const (1 - s ^ 2)
    refine ((hg_at.comp r hlin).mul ((hasDerivAt_besselKernel _).comp r hw)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring

private lemma hasDerivAt_intKernel1_time (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (τ x : ℝ) :
    HasDerivAt (fun r ↦ intKernel1 a c g r x)
      (c * intKernel1S a c (deriv g) τ x + 2 * a * τ * intKernel2OneSubSq a c g τ x) τ := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hshift := continuous_uncurry_shift_mul x c
  have hquad := continuous_uncurry_quad_weight a
  have hcontF' : Continuous (Function.uncurry fun r s : ℝ ↦
      c * (s * deriv g (x + c * r * s) * besselKernel' (a * r ^ 2 * (1 - s ^ 2))) +
        2 * a * r * ((1 - s ^ 2) * g (x + c * r * s) *
          besselKernel'' (a * r ^ 2 * (1 - s ^ 2)))) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        c * (p.2 * deriv g (x + c * p.1 * p.2) * besselKernel' (a * p.1 ^ 2 * (1 - p.2 ^ 2))) :=
      continuous_const.mul ((continuous_snd.mul (hg1.comp hshift)).mul
        (continuous_besselKernel'.comp hquad))
    have h2 : Continuous fun p : ℝ × ℝ ↦
        2 * a * p.1 * ((1 - p.2 ^ 2) * g (x + c * p.1 * p.2) *
          besselKernel'' (a * p.1 ^ 2 * (1 - p.2 ^ 2))) :=
      (continuous_const.mul continuous_fst).mul
        (((continuous_const.sub (continuous_snd.pow 2)).mul (hg0.comp hshift)).mul
          (continuous_besselKernel''.comp hquad))
    exact h1.add h2
  have hmain := hasDerivAt_integral_Icc_neg_one_one
    (fun r s ↦ g (x + c * r * s) * besselKernel' (a * r ^ 2 * (1 - s ^ 2)))
    (fun r s ↦ c * (s * deriv g (x + c * r * s) * besselKernel' (a * r ^ 2 * (1 - s ^ 2))) +
      2 * a * r * ((1 - s ^ 2) * g (x + c * r * s) * besselKernel'' (a * r ^ 2 * (1 - s ^ 2))))
    ((hg0.comp hshift).mul (continuous_besselKernel'.comp hquad))
    hcontF' (fun r s ↦ ?_) τ
  · refine hmain.congr_deriv ?_
    have hi1 : IntervalIntegrable (fun s : ℝ ↦
        c * (s * deriv g (x + c * τ * s) *
          besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
      (continuous_const.mul ((continuous_id.mul (hg1.comp (by fun_prop))).mul
        (continuous_besselKernel'.comp (by fun_prop)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s : ℝ ↦
        2 * a * τ * ((1 - s ^ 2) * g (x + c * τ * s) *
          besselKernel'' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
      (continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).mul
        (hg0.comp (by fun_prop))).mul
        (continuous_besselKernel''.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  · have hlin : HasDerivAt (fun u ↦ x + c * u * s) (c * s) r := by
      have h1 : HasDerivAt (fun u ↦ c * u * s) (c * 1 * s) r :=
        ((hasDerivAt_id r).const_mul c).mul_const s
      simpa using h1.const_add x
    have hg_at : HasDerivAt g (deriv g (x + c * r * s)) (x + c * r * s) :=
      (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hw : HasDerivAt (fun u ↦ a * u ^ 2 * (1 - s ^ 2)) (a * (2 * r) * (1 - s ^ 2)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul a).mul_const (1 - s ^ 2)
    refine ((hg_at.comp r hlin).mul ((hasDerivAt_besselKernel' _).comp r hw)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring

private lemma ibp_intKernel0 (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (τ x : ℝ) :
    intKernel0 a c g τ x +
      τ * (c * intKernel0S a c (deriv g) τ x + 2 * a * τ * intKernel1OneSubSq a c g τ x) =
      g (x + c * τ) + g (x - c * τ) + 2 * a * τ ^ 2 * intKernel1 a c g τ x := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun s ↦ s * g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))
  let F' : ℝ → ℝ := fun s ↦
    g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2)) +
      (c * τ) * (s * deriv g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))) -
      (2 * a * τ ^ 2) * (s ^ 2 * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))
  have hF' : Continuous F' := by
    dsimp only [F']
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := F') (a := -1) (b := 1)
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun u ↦ x + c * τ * u) (c * τ) s := by
        simpa using ((hasDerivAt_id s).const_mul (c * τ)).const_add x
      have hg_at : HasDerivAt g (deriv g (x + c * τ * s)) (x + c * τ * s) :=
        (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hw : HasDerivAt (fun u ↦ a * τ ^ 2 * (1 - u ^ 2))
          (a * τ ^ 2 * (-(2 * s))) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * s) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 s)
        simpa using h1.const_mul (a * τ ^ 2)
      refine (((hasDerivAt_id s).mul (hg_at.comp s hlin)).mul
        ((hasDerivAt_besselKernel _).comp s hw)).congr_deriv ?_
      dsimp only [F', Function.comp_apply, Pi.mul_apply, id_eq]
      ring)
    (hF'.intervalIntegrable _ _)
  have hends : F 1 - F (-1) = g (x + c * τ) + g (x - c * τ) := by
    dsimp only [F]
    have h1 : a * τ ^ 2 * (1 - (1 : ℝ) ^ 2) = 0 := by ring
    have h2 : a * τ ^ 2 * (1 - (-1 : ℝ) ^ 2) = 0 := by ring
    rw [h1, h2, besselKernel_zero]
    ring
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))) volume (-1) 1 :=
    ((hg0.comp (by fun_prop)).mul
      (continuous_besselKernel.comp (by fun_prop))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦
      (c * τ) * (s * deriv g (x + c * τ * s) *
        besselKernel (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul ((continuous_id.mul (hg1.comp (by fun_prop))).mul
      (continuous_besselKernel.comp (by fun_prop)))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s : ℝ ↦
      (2 * a * τ ^ 2) * (s ^ 2 * g (x + c * τ * s) *
        besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul (((continuous_id.pow 2).mul (hg0.comp (by fun_prop))).mul
      (continuous_besselKernel'.comp (by fun_prop)))).intervalIntegrable _ _
  have hsplit : (∫ s in (-1 : ℝ)..1, F' s) =
      intKernel0 a c g τ x + (c * τ) * intKernel0S a c (deriv g) τ x -
        (2 * a * τ ^ 2) * ∫ s in (-1 : ℝ)..1,
          s ^ 2 * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2)) := by
    dsimp only [F']
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hi_one_sub : IntervalIntegrable (fun s : ℝ ↦
      (1 - s ^ 2) * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))) volume (-1) 1 :=
    (((continuous_const.sub (continuous_id.pow 2)).mul (hg0.comp (by fun_prop))).mul
      (continuous_besselKernel'.comp (by fun_prop))).intervalIntegrable _ _
  have hi_sq : IntervalIntegrable (fun s : ℝ ↦
      s ^ 2 * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))) volume (-1) 1 :=
    (((continuous_id.pow 2).mul (hg0.comp (by fun_prop))).mul
      (continuous_besselKernel'.comp (by fun_prop))).intervalIntegrable _ _
  have hsum_k1 : intKernel1OneSubSq a c g τ x +
      (∫ s in (-1 : ℝ)..1, s ^ 2 * g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))) =
      intKernel1 a c g τ x := by
    dsimp only [intKernel1OneSubSq, intKernel1]
    rw [← intervalIntegral.integral_add hi_one_sub hi_sq]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hsum_k1' := congrArg (2 * a * τ ^ 2 * ·) hsum_k1
  rw [hsplit, hends] at hftc
  linarith

private lemma ibp_intKernel0_deriv_deriv (a c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (τ x : ℝ) :
    c ^ 2 * τ * intKernel0 a c (deriv (deriv g)) τ x =
      c * (deriv g (x + c * τ) - deriv g (x - c * τ)) +
        2 * a * c * τ ^ 2 * intKernel1S a c (deriv g) τ x := by
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hg1_cont : Continuous (deriv g) := hg1.continuous
  have hg2_cont : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun s ↦ c * deriv g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))
  let F' : ℝ → ℝ := fun s ↦
    (c ^ 2 * τ) * (deriv (deriv g) (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2))) -
      (2 * a * c * τ ^ 2) * (s * deriv g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))
  have hF' : Continuous F' := by
    dsimp only [F']
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := F') (a := -1) (b := 1)
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun u ↦ x + c * τ * u) (c * τ) s := by
        simpa using ((hasDerivAt_id s).const_mul (c * τ)).const_add x
      have hg1_at : HasDerivAt (deriv g) (deriv (deriv g) (x + c * τ * s)) (x + c * τ * s) :=
        (hg1.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hw : HasDerivAt (fun u ↦ a * τ ^ 2 * (1 - u ^ 2))
          (a * τ ^ 2 * (-(2 * s))) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * s) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 s)
        simpa using h1.const_mul (a * τ ^ 2)
      refine (((hg1_at.comp s hlin).const_mul c).mul
        ((hasDerivAt_besselKernel _).comp s hw)).congr_deriv ?_
      dsimp only [F', Function.comp_apply]
      ring)
    (hF'.intervalIntegrable _ _)
  have hends : F 1 - F (-1) = c * (deriv g (x + c * τ) - deriv g (x - c * τ)) := by
    dsimp only [F]
    have h1 : a * τ ^ 2 * (1 - (1 : ℝ) ^ 2) = 0 := by ring
    have h2 : a * τ ^ 2 * (1 - (-1 : ℝ) ^ 2) = 0 := by ring
    rw [h1, h2, besselKernel_zero]
    ring
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      (c ^ 2 * τ) * (deriv (deriv g) (x + c * τ * s) *
        besselKernel (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul ((hg2_cont.comp (by fun_prop)).mul
      (continuous_besselKernel.comp (by fun_prop)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦
      (2 * a * c * τ ^ 2) * (s * deriv g (x + c * τ * s) *
        besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul ((continuous_id.mul (hg1_cont.comp (by fun_prop))).mul
      (continuous_besselKernel'.comp (by fun_prop)))).intervalIntegrable _ _
  have hsplit : (∫ s in (-1 : ℝ)..1, F' s) =
      (c ^ 2 * τ) * intKernel0 a c (deriv (deriv g)) τ x -
        (2 * a * c * τ ^ 2) * intKernel1S a c (deriv g) τ x := by
    dsimp only [F']
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit, hends] at hftc
  linarith

private lemma intKernel_bessel_ode (a c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (τ x : ℝ) :
    4 * intKernel1 a c g τ x + 4 * a * τ ^ 2 * intKernel2OneSubSq a c g τ x =
      intKernel0 a c g τ x := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦
      4 * (g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul ((hg.comp (by fun_prop)).mul
      (continuous_besselKernel'.comp (by fun_prop)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦
      (4 * a * τ ^ 2) * ((1 - s ^ 2) * g (x + c * τ * s) *
        besselKernel'' (a * τ ^ 2 * (1 - s ^ 2)))) volume (-1) 1 :=
    (continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).mul
      (hg.comp (by fun_prop))).mul
      (continuous_besselKernel''.comp (by fun_prop)))).intervalIntegrable _ _
  dsimp only [intKernel1, intKernel2OneSubSq, intKernel0]
  rw [← intervalIntegral.integral_const_mul 4,
    ← intervalIntegral.integral_const_mul (4 * a * τ ^ 2),
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hode := besselKernel_ode (a * τ ^ 2 * (1 - s ^ 2))
  calc 4 * (g (x + c * τ * s) * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))) +
        4 * a * τ ^ 2 * ((1 - s ^ 2) * g (x + c * τ * s) *
          besselKernel'' (a * τ ^ 2 * (1 - s ^ 2)))
      = g (x + c * τ * s) * (4 * (a * τ ^ 2 * (1 - s ^ 2)) *
          besselKernel'' (a * τ ^ 2 * (1 - s ^ 2)) +
          4 * besselKernel' (a * τ ^ 2 * (1 - s ^ 2))) := by ring
    _ = g (x + c * τ * s) * besselKernel (a * τ ^ 2 * (1 - s ^ 2)) := by rw [hode]

/-- For $\beta, c > 0$ and $g \in C^2(\mathbb{R})$,
$v = \mathrm{dampedWaveZeroDispSol}\;\beta\;c\;g$ solves
$\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ on
$(0, \infty) \times \mathbb{R}$. -/
theorem dampedWaveZeroDispSol_isClassicalDampedWave1D {β c : ℝ} (_hβ : 0 < β) (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    IsClassicalDampedWave1D β c (dampedWaveZeroDispSol β c g) := by
  intro τ x _hτ
  set a : ℝ := β ^ 2 / 4
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  let J : ℝ → ℝ → ℝ := fun r z ↦ r * intKernel0 a c g r z
  let Jτ : ℝ → ℝ → ℝ := fun r z ↦
    g (z + c * r) + g (z - c * r) + 2 * a * r ^ 2 * intKernel1 a c g r z
  let Jττ : ℝ → ℝ → ℝ := fun r z ↦
    c * (deriv g (z + c * r) - deriv g (z - c * r)) +
      4 * a * r * intKernel1 a c g r z +
      2 * a * c * r ^ 2 * intKernel1S a c (deriv g) r z +
      4 * a ^ 2 * r ^ 3 * intKernel2OneSubSq a c g r z
  have hJ_time : ∀ r : ℝ, HasDerivAt (fun s ↦ J s x) (Jτ r x) r := by
    intro r
    have hmul := (hasDerivAt_id r).mul (hasDerivAt_intKernel0_time a c hg1 r x)
    refine hmul.congr_deriv ?_
    dsimp only [id_eq, Jτ]
    linarith [ibp_intKernel0 a c hg1 r x]
  have hJτ_time : HasDerivAt (fun r ↦ Jτ r x) (Jττ τ x) τ := by
    have hp : HasDerivAt (fun r ↦ x + c * r) c τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_add x
    have hm : HasDerivAt (fun r ↦ x - c * r) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).const_sub x
    have hgp : HasDerivAt g (deriv g (x + c * τ)) (x + c * τ) :=
      (hg1.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hgm : HasDerivAt g (deriv g (x - c * τ)) (x - c * τ) :=
      (hg1.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hpow : HasDerivAt (fun r ↦ 2 * a * r ^ 2) (4 * a * τ) τ := by
      refine ((hasDerivAt_pow 2 τ).const_mul (2 * a)).congr_deriv ?_
      simp; ring
    have hterm2 := hpow.mul (hasDerivAt_intKernel1_time a c hg1 τ x)
    refine (((hgp.comp τ hp).add (hgm.comp τ hm)).add hterm2).congr_deriv ?_
    dsimp only [Function.comp_apply, Jττ]
    ring
  have hJ_space1 : ∀ z : ℝ, HasDerivAt (fun y ↦ J τ y) (τ * intKernel0 a c (deriv g) τ z) z :=
    fun z ↦ (hasDerivAt_intKernel0_space a c hg1 τ z).const_mul τ
  have hJ_space2 : HasDerivAt (fun z ↦ τ * intKernel0 a c (deriv g) τ z)
      (τ * intKernel0 a c (deriv (deriv g)) τ x) x :=
    (hasDerivAt_intKernel0_space a c hdg1 τ x).const_mul τ
  have hJ_pde : Jττ τ x - c ^ 2 * (τ * intKernel0 a c (deriv (deriv g)) τ x) = a * J τ x := by
    have hibp := ibp_intKernel0_deriv_deriv a c hg τ x
    have hode := intKernel_bessel_ode a c hg.continuous τ x
    dsimp only [Jττ, J]
    have hlin : c ^ 2 * (τ * intKernel0 a c (deriv (deriv g)) τ x) =
        c ^ 2 * τ * intKernel0 a c (deriv (deriv g)) τ x := by ring
    rw [hlin, hibp]
    calc c * (deriv g (x + c * τ) - deriv g (x - c * τ)) +
          4 * a * τ * intKernel1 a c g τ x +
          2 * a * c * τ ^ 2 * intKernel1S a c (deriv g) τ x +
          4 * a ^ 2 * τ ^ 3 * intKernel2OneSubSq a c g τ x -
          (c * (deriv g (x + c * τ) - deriv g (x - c * τ)) +
            2 * a * c * τ ^ 2 * intKernel1S a c (deriv g) τ x)
        = a * τ * (4 * intKernel1 a c g τ x + 4 * a * τ ^ 2 * intKernel2OneSubSq a c g τ x) := by
          ring
      _ = a * (τ * intKernel0 a c g τ x) := by rw [hode]; ring
  let E : ℝ → ℝ := fun r ↦ Real.exp (-β * r / 2) / 2
  have hE : ∀ r : ℝ, HasDerivAt E ((-β / 2) * E r) r := by
    intro r
    have hlin : HasDerivAt (fun s ↦ -β * s / 2) (-β / 2) r := by
      simpa using ((hasDerivAt_id r).const_mul (-β)).div_const 2
    convert (hlin.exp).div_const 2 using 1
    dsimp only [E]
    ring
  have hv_eq : dampedWaveZeroDispSol β c g = fun r z ↦ E r * J r z := by
    ext r z
    exact dampedWaveZeroDispSol_eq_fixed_integral β hc.ne' g r z
  have hv_time1 : ∀ r : ℝ, HasDerivAt (fun s ↦ dampedWaveZeroDispSol β c g s x)
      (E r * (Jτ r x - (β / 2) * J r x)) r := by
    intro r
    rw [hv_eq]
    convert (hE r).mul (hJ_time r) using 1
    ring
  have hv_time2 : HasDerivAt (fun r ↦ deriv (fun s ↦ dampedWaveZeroDispSol β c g s x) r)
      (E τ * (Jττ τ x - β * Jτ τ x + (β ^ 2 / 4) * J τ x)) τ := by
    have hfn : (fun r ↦ deriv (fun s ↦ dampedWaveZeroDispSol β c g s x) r) =
        fun r ↦ E r * (Jτ r x - (β / 2) * J r x) :=
      funext fun r ↦ (hv_time1 r).deriv
    rw [hfn]
    have hsub : HasDerivAt (fun r ↦ Jτ r x - (β / 2) * J r x)
        (Jττ τ x - (β / 2) * Jτ τ x) τ :=
      hJτ_time.sub ((hJ_time τ).const_mul (β / 2))
    convert (hE τ).mul hsub using 1
    ring
  have hv_space1 : ∀ z : ℝ, HasDerivAt (dampedWaveZeroDispSol β c g τ)
      (E τ * (τ * intKernel0 a c (deriv g) τ z)) z := by
    intro z
    rw [hv_eq]
    exact (hJ_space1 z).const_mul (E τ)
  have hv_space2 : HasDerivAt (deriv (dampedWaveZeroDispSol β c g τ))
      (E τ * (τ * intKernel0 a c (deriv (deriv g)) τ x)) x := by
    have hfn : deriv (dampedWaveZeroDispSol β c g τ) =
        fun z ↦ E τ * (τ * intKernel0 a c (deriv g) τ z) :=
      funext fun z ↦ (hv_space1 z).deriv
    rw [hfn]
    exact hJ_space2.const_mul (E τ)
  rw [(hv_time1 τ).deriv, hv_time2.deriv, hv_space2.deriv]
  calc E τ * (Jττ τ x - β * Jτ τ x + (β ^ 2 / 4) * J τ x) +
        β * (E τ * (Jτ τ x - (β / 2) * J τ x))
      = E τ * (Jττ τ x - a * J τ x) := by dsimp only [a]; ring
    _ = E τ * (c ^ 2 * (τ * intKernel0 a c (deriv (deriv g)) τ x)) :=
        congrArg (E τ * ·) (by linarith [hJ_pde])
    _ = c ^ 2 * (E τ * (τ * intKernel0 a c (deriv (deriv g)) τ x)) := by ring

end

end

end Papers.arxiv_2512_22366
