module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BesselHankel.Inversion
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Spatial Bessel Kernel Calculus and Parametric Fourier–Bessel Differentiation

Develops the spatial Bessel kernel identities, uniform kernel bounds, measurability of scale-`2`
Hankel transforms, and parametric Fréchet differentiation and `C^1`/`C^2` regularity of
trigonometric–Bessel spectral integrals used to establish the hodograph PDEs and shoreline limits in
Section 3 and Section 4 of Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, and
Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for 1D non-linear
tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.rpow_neg_div_two_mul_besselJ_sqrt_eq_hankelKernel1D`,
  `Papers.arxiv_2502_07793.abs_rpow_neg_div_two_mul_besselJ_sqrt_le`.
* `Papers.arxiv_2502_07793.hasDerivAt_rpow_neg_div_two_mul_besselJ_sqrt`,
  `Papers.arxiv_2502_07793.deriv_rpow_neg_div_two_mul_besselJ_sqrt`,
  `Papers.arxiv_2502_07793.add_one_mul_add_mul_deriv_rpow_neg_div_two_mul_besselJ_sqrt`.
* `Papers.arxiv_2502_07793.measurable_besselJ_real`,
  `Papers.arxiv_2502_07793.aestronglyMeasurable_besselHankelTransform2`,
  `Papers.arxiv_2502_07793.integrableOn_rpow_abs_of_le_of_le`,
  `Papers.arxiv_2502_07793.integrableOn_rpow_abs_const_mul_id_mul`.
* `Papers.arxiv_2502_07793.hasFDerivAt_besselTrigIntegral`,
  `Papers.arxiv_2502_07793.continuousOn_besselTrigIntegral`,
  `Papers.arxiv_2502_07793.contDiffAt_one_besselTrigIntegral`,
  `Papers.arxiv_2502_07793.contDiffAt_two_besselTrigIntegral`.

## Source correspondence

Supports Section 3 (Equations (8)–(12)) and Section 4 (Equation (14)) of `file_v6.tex`
(`arXiv:2502.07793`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2502_07793

/-- Expresses `s ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt s)` via
`MeasureTheory.hankelKernel1D (2 * μ + 1)` for `0 < s` and `0 < k`. -/
theorem rpow_neg_div_two_mul_besselJ_sqrt_eq_hankelKernel1D (μ : ℝ) {s k : ℝ}
    (hs : 0 < s) (hk : 0 < k) :
    s ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt s) =
      (2 * k) ^ μ * MeasureTheory.hankelKernel1D (2 * μ + 1) (2 * k * Real.sqrt s) := by
  have h2k : 0 < 2 * k := mul_pos two_pos hk
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hz : 2 * k * Real.sqrt s ≠ 0 := (mul_pos h2k hsq).ne'
  rw [MeasureTheory.hankelKernel1D_of_ne_zero (2 * μ + 1) hz,
    show -(2 * μ + 1 - 1) / 2 = -μ by ring, show (2 * μ + 1 - 1) / 2 = μ by ring,
    Real.mul_rpow h2k.le hsq.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le,
    show (1 / 2 : ℝ) * -μ = -μ / 2 by ring, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add h2k, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Global `s`-independent upper bound on `|s ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt s)|`
for `-1 / 2 ≤ μ`, `0 < s`, and `0 < k`. -/
theorem abs_rpow_neg_div_two_mul_besselJ_sqrt_le {μ s k : ℝ}
    (hμ : -1 / 2 ≤ μ) (hs : 0 < s) (hk : 0 < k) :
    |s ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt s)| ≤ k ^ μ / Real.Gamma (μ + 1) := by
  have hα : 0 ≤ 2 * μ + 1 := by linarith
  have h2k : 0 < 2 * k := mul_pos two_pos hk
  have hz : 0 ≤ 2 * k * Real.sqrt s := mul_nonneg h2k.le (Real.sqrt_nonneg s)
  rw [rpow_neg_div_two_mul_besselJ_sqrt_eq_hankelKernel1D μ hs hk, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h2k μ)]
  have hb := MeasureTheory.abs_hankelKernel1D_le_const hα hz
  rw [show (2 * μ + 1 - 1) / 2 = μ by ring, show (2 * μ + 1 + 1) / 2 = μ + 1 by ring] at hb
  calc (2 * k) ^ μ * |MeasureTheory.hankelKernel1D (2 * μ + 1) (2 * k * Real.sqrt s)|
      ≤ (2 * k) ^ μ * ((2 : ℝ) ^ μ * Real.Gamma (μ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h2k.le μ)
    _ = k ^ μ / Real.Gamma (μ + 1) := by
        rw [Real.mul_rpow two_pos.le hk.le]
        have h2μ : (2 : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos two_pos μ).ne'
        have hΓ : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        field_simp [h2μ, hΓ]

/-- Spatial derivative of `s ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s)` at `0 < σ` for
`0 < k`. -/
theorem hasDerivAt_rpow_neg_div_two_mul_besselJ_sqrt (ν : ℝ) {k σ : ℝ}
    (hk : 0 < k) (hσ : 0 < σ) :
    HasDerivAt (fun s ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s))
      (-k * σ ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) σ := by
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hz : 0 < 2 * k * Real.sqrt σ := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ 2 * k * Real.sqrt s) (k / Real.sqrt σ) σ := by
    refine ((Real.hasDerivAt_sqrt hσ.ne').const_mul (2 * k)).congr_deriv ?_
    field_simp [hsq.ne']
  have hcomp := ((Real.hasDerivAt_rpow_neg_mul_besselJ ν hz).comp σ hinner).const_mul (k ^ ν)
  have hev : (fun s : ℝ ↦ k ^ ν *
        ((2 * k * Real.sqrt s / 2) ^ (-ν) * Real.besselJ ν (2 * k * Real.sqrt s))) =ᶠ[𝓝 σ]
      fun s : ℝ ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s) := by
    filter_upwards [eventually_gt_nhds hσ] with s hs
    rw [show 2 * k * Real.sqrt s / 2 = k * Real.sqrt s by ring,
      Real.mul_rpow hk.le (Real.sqrt_nonneg s), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs.le, show (1 / 2 : ℝ) * -ν = -ν / 2 by ring,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero, one_mul]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hk_can : k ^ ν * k ^ (-ν) = 1 := by
    rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
  have hσ_pow : (Real.sqrt σ) ^ (-ν) * (Real.sqrt σ)⁻¹ = σ ^ (-(ν + 1) / 2) := by
    rw [← Real.rpow_neg_one (Real.sqrt σ), ← Real.rpow_add hsq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hσ.le, show (1 / 2 : ℝ) * (-ν + -1) = -(ν + 1) / 2 by ring]
  rw [show 2 * k * Real.sqrt σ / 2 = k * Real.sqrt σ by ring,
    Real.mul_rpow hk.le hsq.le, div_eq_mul_inv k (Real.sqrt σ)]
  calc k ^ ν * (-(k ^ (-ν) * (Real.sqrt σ) ^ (-ν)) *
        Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) * (k * (Real.sqrt σ)⁻¹))
      = -(k ^ ν * k ^ (-ν)) * k * ((Real.sqrt σ) ^ (-ν) * (Real.sqrt σ)⁻¹) *
          Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) := by ring
    _ = -k * σ ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) := by
        rw [hk_can, hσ_pow]; ring

/-- Formula for `deriv (fun s ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s)) σ` at `0 < σ`
and `0 < k`. -/
theorem deriv_rpow_neg_div_two_mul_besselJ_sqrt (ν : ℝ) {k σ : ℝ}
    (hk : 0 < k) (hσ : 0 < σ) :
    deriv (fun s ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s)) σ =
      -k * σ ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) :=
  (hasDerivAt_rpow_neg_div_two_mul_besselJ_sqrt ν hk hσ).deriv

/-- Order-lowering spatial Bessel differential recurrence for
`g(s) = s ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt s)` at `0 < σ` and `0 < k`. -/
theorem add_one_mul_add_mul_deriv_rpow_neg_div_two_mul_besselJ_sqrt (ν : ℝ) {k σ : ℝ}
    (hk : 0 < k) (hσ : 0 < σ) :
    (ν + 1) * (σ ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) +
        σ * deriv (fun s ↦ s ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt s)) σ =
      k * σ ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt σ) := by
  have hd := deriv_rpow_neg_div_two_mul_besselJ_sqrt (ν + 1) hk hσ
  rw [show -(ν + 1 + 1) / 2 = -(ν + 2) / 2 by ring, show ν + 1 + 1 = ν + 2 by ring] at hd
  rw [hd]
  have hrec := Real.two_mul_self_mul_besselJ (ν + 1) (2 * k * Real.sqrt σ)
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  have hrec' : (ν + 1) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) =
      k * Real.sqrt σ * Real.besselJ ν (2 * k * Real.sqrt σ) +
        k * Real.sqrt σ * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) := by
    linarith
  have hp1 : σ ^ (-(ν + 1) / 2) * Real.sqrt σ = σ ^ (-ν / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ, show -(ν + 1) / 2 + 1 / 2 = -ν / 2 by ring]
  have hp2 : σ * σ ^ (-(ν + 2) / 2) = σ ^ (-ν / 2) := by
    nth_rw 1 [← Real.rpow_one σ]
    rw [← Real.rpow_add hσ, show 1 + -(ν + 2) / 2 = -ν / 2 by ring]
  calc (ν + 1) * (σ ^ (-(ν + 1) / 2) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) +
        σ * (-k * σ ^ (-(ν + 2) / 2) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ))
      = σ ^ (-(ν + 1) / 2) * ((ν + 1) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) -
          k * (σ * σ ^ (-(ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) := by ring
    _ = k * (σ ^ (-(ν + 1) / 2) * Real.sqrt σ) * Real.besselJ ν (2 * k * Real.sqrt σ) +
          k * (σ ^ (-(ν + 1) / 2) * Real.sqrt σ) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) -
          k * σ ^ (-ν / 2) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) := by
        rw [hrec', hp2]; ring
    _ = k * σ ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt σ) := by rw [hp1]; ring

/-- Borel measurability of `Real.besselJ ν` on `ℝ`. -/
theorem measurable_besselJ_real (ν : ℝ) : Measurable (Real.besselJ ν) := by
  have heq : Real.besselJ ν = fun x : ℝ ↦
      (x / 2) ^ ν *
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((-((x / 2) ^ 2) : ℝ) : ℂ)).re :=
    funext (Real.besselJ_eq_rpow_mul ν)
  rw [heq]
  exact ((measurable_id.div_const 2).pow_const ν).mul
    ((Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg))).measurable)

private lemma volume_besselJ_eq_zero_Ioi {ν k : ℝ} (hν : -1 < ν) (hk : 0 < k) :
    volume {r ∈ Set.Ioi (0 : ℝ) | Real.besselJ ν (2 * k * r) = 0} = 0 := by
  let h : ℂ → ℂ := fun z ↦
    Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((k : ℂ) * z) ^ 2)
  have hh_an : AnalyticOnNhd ℂ h Set.univ := fun z _ ↦
    (Complex.analyticAt_regularizedHGFun_zero _).comp
      (((analyticAt_const.mul analyticAt_id).pow 2).neg)
  have hh0 : h 0 ≠ 0 := by
    have hre : (h 0).re ≠ 0 := by
      dsimp [h]
      simp only [mul_zero, zero_pow two_ne_zero, neg_zero]
      rw [Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
      exact inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
    intro hc
    exact hre (by simp [hc])
  let S : Set ℝ := {r : ℝ | h (r : ℂ) = 0}
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff']
    intro y₀ hy₀
    have hev : ∀ᶠ z : ℂ in 𝓝[≠] (y₀ : ℂ), h z ≠ 0 := by
      rcases (hh_an (y₀ : ℂ) (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with
        hz0 | hzne
      · exfalso
        exact hh0 ((hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ (y₀ : ℂ)) hz0) (Set.mem_univ 0))
      · exact hzne
    have hreal : {x : ℝ | h (x : ℂ) ≠ 0} ∈ 𝓝[≠] y₀ :=
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (s := {y₀}ᶜ) (t := {(y₀ : ℂ)}ᶜ) fun _ hx hc ↦ hx (Complex.ofReal_injective hc)) hev
    rw [mem_nhdsWithin] at hreal
    rcases hreal with ⟨U, hU_open, hy₀U, hU_sub⟩
    refine ⟨U, hU_open, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxU, hxS⟩ ↦ ?_, fun hxy ↦ ⟨hxy ▸ hy₀U, hxy ▸ hy₀⟩⟩
    by_contra hne
    exact hU_sub ⟨hxU, hne⟩ hxS
  have hcnt_coe : Countable S := @countable_of_Lindelof_of_discrete S _ inferInstance hdisc
  have hS_cnt : S.Countable := Set.countable_coe_iff.mp hcnt_coe
  have hS0 : volume S = 0 := hS_cnt.measure_zero volume
  refine measure_mono_null (fun r ⟨hr0, hrJ⟩ ↦ ?_) hS0
  have hkr : 0 < k * r := mul_pos hk (Set.mem_Ioi.mp hr0)
  rw [Real.besselJ_eq_rpow_mul, show 2 * k * r / 2 = k * r by ring] at hrJ
  have hre0 : (h (r : ℂ)).re = 0 := by
    have h0 := (mul_eq_zero.mp hrJ).resolve_left (Real.rpow_pos_of_pos hkr ν).ne'
    simpa [h] using h0
  have him0 : (h (r : ℂ)).im = 0 := by
    have h1 := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-((k * r) ^ 2))
    simpa [h] using h1
  exact Complex.ext hre0 him0

/-- Strong measurability of `MeasureTheory.besselHankelTransform2 ν g` on `(0, ∞)` for `-1 < ν`,
without any measurability assumption on `g` (via Bochner integral vanishing on non-integrable
fibers and isolated zeros of `Real.besselJ`). -/
theorem aestronglyMeasurable_besselHankelTransform2 {ν : ℝ} (hν : -1 < ν) (g : ℝ → ℝ) :
    AEStronglyMeasurable (MeasureTheory.besselHankelTransform2 ν g)
      (volume.restrict (Set.Ioi 0)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  by_cases hsm : AEStronglyMeasurable (fun r ↦ g r * r ^ (ν + 1)) μ
  · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 * p.2 ^ (ν + 1)) (μ.prod μ) :=
      hsm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.besselJ ν (2 * p.1 * p.2)) (μ.prod μ) :=
      ((measurable_besselJ_real ν).comp
        ((measurable_const.mul measurable_fst).mul measurable_snd)).aestronglyMeasurable
    exact (h1.mul h2).integral_prod_right'.congr
      (ae_of_all _ fun k ↦ (MeasureTheory.besselHankelTransform2_def ν g k).symm)
  · refine aestronglyMeasurable_zero.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    symm
    rw [MeasureTheory.besselHankelTransform2_def]
    refine integral_undef fun hfk ↦ hsm ?_
    have hz0 : μ {r ∈ Set.Ioi (0 : ℝ) | Real.besselJ ν (2 * k * r) = 0} = 0 := by
      dsimp [μ]
      rw [Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono_null Set.inter_subset_left (volume_besselJ_eq_zero_Ioi hν hk0)
    have hinv_meas : AEStronglyMeasurable (fun r : ℝ ↦ (Real.besselJ ν (2 * k * r))⁻¹) μ :=
      ((measurable_besselJ_real ν).comp
        (measurable_const.mul measurable_id)).inv.aestronglyMeasurable
    refine (hfk.1.mul hinv_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, compl_mem_ae_iff.mpr hz0] with r hr hr_ne
    have hne : Real.besselJ ν (2 * k * r) ≠ 0 := fun h0 ↦ hr_ne ⟨hr, h0⟩
    dsimp only [Pi.mul_apply]
    field_simp [hne]

/-- Power-weight interpolation on `(0, ∞)`: integrability of `k ^ p₀ * |f k|` and `k ^ p₁ * |f k|`
implies integrability of `k ^ p * |f k|` for every `p₀ ≤ p ≤ p₁`. -/
theorem integrableOn_rpow_abs_of_le_of_le {p₀ p p₁ : ℝ} (hp₀ : p₀ ≤ p) (hp₁ : p ≤ p₁)
    {f : ℝ → ℝ}
    (h₀ : IntegrableOn (fun k ↦ k ^ p₀ * |f k|) (Set.Ioi 0) volume)
    (h₁ : IntegrableOn (fun k ↦ k ^ p₁ * |f k|) (Set.Ioi 0) volume) :
    IntegrableOn (fun k ↦ k ^ p * |f k|) (Set.Ioi 0) volume := by
  have hsm : AEStronglyMeasurable (fun k : ℝ ↦ k ^ p * |f k|) (volume.restrict (Set.Ioi 0)) := by
    refine ((measurable_id.pow_const (p - p₀)).aestronglyMeasurable.mul h₀.aestronglyMeasurable)
      |>.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    dsimp only [Pi.mul_apply, id_eq]
    rw [← mul_assoc, ← Real.rpow_add (Set.mem_Ioi.mp hk), sub_add_cancel]
  refine (h₀.add h₁).mono' hsm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := Set.mem_Ioi.mp hk
  have hpow : k ^ p ≤ k ^ p₀ + k ^ p₁ := by
    by_cases hk1 : k ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hk0 hk1 hp₀).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hk0.le p₁))
    · push Not at hk1
      exact (Real.rpow_le_rpow_of_exponent_le hk1.le hp₁).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hk0.le p₀))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hk0.le p) (abs_nonneg _)),
    Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

/-- Absorbs a linear factor `|c * k * g k|` into a shifted power weight `k ^ (μ + 1)` on
`(0, ∞)`. -/
theorem integrableOn_rpow_abs_const_mul_id_mul {μ q c : ℝ} {g : ℝ → ℝ}
    (hq : μ + 1 = q)
    (hg : IntegrableOn (fun k ↦ k ^ q * |g k|) (Set.Ioi 0) volume) :
    IntegrableOn (fun k ↦ k ^ μ * |c * k * g k|) (Set.Ioi 0) volume := by
  refine Integrable.congr (hg.const_mul |c|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := Set.mem_Ioi.mp hk
  have hp : k ^ μ * k = k ^ q := by
    nth_rw 2 [← Real.rpow_one k]; rw [← Real.rpow_add hk0, hq]
  rw [abs_mul, abs_mul, abs_of_pos hk0]
  calc |c| * (k ^ q * |g k|) = k ^ μ * k * |c| * |g k| := by rw [← hp]; ring
    _ = k ^ μ * (|c| * k * |g k|) := by ring

private lemma continuousOn_besselJ_Ioi (μ : ℝ) : ContinuousOn (Real.besselJ μ) (Set.Ioi 0) := by
  have hpow : ContinuousOn (fun w : ℝ ↦ (w / 2) ^ μ) (Set.Ioi 0) :=
    (continuousOn_id.div_const 2).rpow_const fun w hw ↦ Or.inl (half_pos (Set.mem_Ioi.mp hw)).ne'
  have hreg : ContinuousOn (fun w : ℝ ↦
      (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} ((-((w / 2) ^ 2) : ℝ) : ℂ)).re)
      (Set.Ioi 0) :=
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg))).continuousOn
  exact (hpow.mul hreg).congr fun w _ ↦ by
    dsimp only [Pi.mul_apply]; exact Real.besselJ_eq_rpow_mul μ w

private lemma continuousOn_besselKernel_fst (μ : ℝ) {k : ℝ} (hk : 0 < k) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ p.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt p.1))
      {q : ℝ × ℝ | 0 < q.1} :=
  (continuous_fst.continuousOn.rpow_const fun _ hp ↦ Or.inl (Set.mem_ofPred.mp hp).ne').mul
    ((continuousOn_besselJ_Ioi μ).comp
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).continuousOn
      fun _ hp ↦ mul_pos (mul_pos two_pos hk) (Real.sqrt_pos.mpr (Set.mem_ofPred.mp hp)))

private lemma hasFDerivAt_trig_besselKernel (ω c₁ c₂ μ : ℝ) {k : ℝ} (hk : 0 < k)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦
        (c₁ * Real.cos (ω * k * q.2) + c₂ * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)))
      (((c₁ * Real.cos (ω * k * p.2) + c₂ * Real.sin (ω * k * p.2)) *
          (-k * p.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt p.1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((-ω * k * c₁ * Real.sin (ω * k * p.2) + ω * k * c₂ * Real.cos (ω * k * p.2)) *
          (p.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt p.1))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ ω * k * q.2)
      ((ω * k) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [mul_comm] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (ω * k)
  have hcos : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos (ω * k * q.2))
      ((-Real.sin (ω * k * p.2) * (ω * k)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_cos (ω * k * p.2)).hasFDerivAt.comp p hlin).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  have hsin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin (ω * k * q.2))
      ((Real.cos (ω * k * p.2) * (ω * k)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((Real.hasDerivAt_sin (ω * k * p.2)).hasFDerivAt.comp p hlin).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  have htrig : HasFDerivAt
      (fun q : ℝ × ℝ ↦ c₁ * Real.cos (ω * k * q.2) + c₂ * Real.sin (ω * k * q.2))
      ((-ω * k * c₁ * Real.sin (ω * k * p.2) + ω * k * c₂ * Real.cos (ω * k * p.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hcos.const_mul c₁).add (hsin.const_mul c₂)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  have hkern : HasFDerivAt
      (fun q : ℝ × ℝ ↦ q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))
      ((-k * p.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt p.1)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((hasDerivAt_rpow_neg_div_two_mul_besselJ_sqrt μ hk hp).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  refine (htrig.mul hkern).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp; ring

/-- Joint Fréchet derivative of the parametric Bessel–trigonometric spectral integral on
`(0, ∞) × ℝ` via dominated differentiation under the integral sign. -/
theorem hasFDerivAt_besselTrigIntegral {m μ : ℝ} (hμ : -1 / 2 ≤ μ)
    {C₁ C₂ : ℝ → ℝ}
    (hC₁_meas : AEStronglyMeasurable C₁ (volume.restrict (Set.Ioi 0)))
    (hC₂_meas : AEStronglyMeasurable C₂ (volume.restrict (Set.Ioi 0)))
    (hC₁_0 : IntegrableOn (fun k ↦ k ^ μ * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_0 : IntegrableOn (fun k ↦ k ^ μ * |C₂ k|) (Set.Ioi 0) volume)
    (hC₁_2 : IntegrableOn (fun k ↦ k ^ (μ + 2) * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_2 : IntegrableOn (fun k ↦ k ^ (μ + 2) * |C₂ k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    let ω := Real.sqrt (m / (m + 1))
    let dσ := ∫ k in Set.Ioi (0 : ℝ),
      (C₁ k * Real.cos (ω * k * τ) + C₂ k * Real.sin (ω * k * τ)) *
        (-k * σ ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt σ))
    let dτ := ∫ k in Set.Ioi (0 : ℝ),
      (-ω * k * C₁ k * Real.sin (ω * k * τ) + ω * k * C₂ k * Real.cos (ω * k * τ)) *
        (σ ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt σ))
    HasFDerivAt
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)))
      (dσ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
  set ω := Real.sqrt (m / (m + 1))
  have hC₁_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 2)
    (by linarith) (by linarith) hC₁_0 hC₁_2
  have hC₂_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 2)
    (by linarith) (by linarith) hC₂_0 hC₂_2
  let F : ℝ × ℝ → ℝ → ℝ := fun q k ↦
    (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
      (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))
  let fσ : ℝ × ℝ → ℝ → ℝ := fun q k ↦
    (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
      (-k * q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1))
  let fτ : ℝ × ℝ → ℝ → ℝ := fun q k ↦
    (-ω * k * C₁ k * Real.sin (ω * k * q.2) + ω * k * C₂ k * Real.cos (ω * k * q.2)) *
      (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))
  let F' : ℝ × ℝ → ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q k ↦
    fσ q k • ContinuousLinearMap.fst ℝ ℝ ℝ + fτ q k • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hK_meas (ν s : ℝ) :
      AEStronglyMeasurable (fun k : ℝ ↦ s ^ (-ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s))
        (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.mul ((measurable_besselJ_real ν).comp
      ((measurable_const.mul measurable_id).mul_const (Real.sqrt s)))).aestronglyMeasurable
  have htrig_meas (t : ℝ) :
      AEStronglyMeasurable (fun k : ℝ ↦ C₁ k * Real.cos (ω * k * t) + C₂ k * Real.sin (ω * k * t))
        (volume.restrict (Set.Ioi 0)) :=
    (hC₁_meas.mul (Real.continuous_cos.measurable.comp
      (((measurable_const (a := ω)).mul measurable_id).mul_const t)).aestronglyMeasurable).add
    (hC₂_meas.mul (Real.continuous_sin.measurable.comp
      (((measurable_const (a := ω)).mul measurable_id).mul_const t)).aestronglyMeasurable)
  have hF_meas (q : ℝ × ℝ) : AEStronglyMeasurable (F q) (volume.restrict (Set.Ioi 0)) :=
    (htrig_meas q.2).mul (hK_meas μ q.1)
  have hfσ_meas (q : ℝ × ℝ) : AEStronglyMeasurable (fσ q) (volume.restrict (Set.Ioi 0)) := by
    refine ((htrig_meas q.2).mul (measurable_id.neg.aestronglyMeasurable.mul
      (hK_meas (μ + 1) q.1))).congr ?_
    filter_upwards with k; dsimp only [fσ, Pi.mul_apply, Pi.neg_apply, id_eq]; ring
  have hfτ_meas (q : ℝ × ℝ) : AEStronglyMeasurable (fτ q) (volume.restrict (Set.Ioi 0)) := by
    have h1 := ((measurable_id.const_mul (-ω)).aestronglyMeasurable.mul hC₁_meas).mul
      (Real.continuous_sin.measurable.comp
        (((measurable_const (a := ω)).mul measurable_id).mul_const q.2)).aestronglyMeasurable
    have h2 := ((measurable_id.const_mul ω).aestronglyMeasurable.mul hC₂_meas).mul
      (Real.continuous_cos.measurable.comp
        (((measurable_const (a := ω)).mul measurable_id).mul_const q.2)).aestronglyMeasurable
    refine ((h1.add h2).mul (hK_meas μ q.1)).congr ?_
    filter_upwards with k
    dsimp only [fτ, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq]
  have hF'_meas (q : ℝ × ℝ) : AEStronglyMeasurable (F' q) (volume.restrict (Set.Ioi 0)) :=
    ((hfσ_meas q).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hfτ_meas q).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have htr_bd (t k : ℝ) :
      |C₁ k * Real.cos (ω * k * t) + C₂ k * Real.sin (ω * k * t)| ≤ |C₁ k| + |C₂ k| := by
    calc |C₁ k * Real.cos (ω * k * t) + C₂ k * Real.sin (ω * k * t)|
        ≤ |C₁ k * Real.cos (ω * k * t)| + |C₂ k * Real.sin (ω * k * t)| := abs_add_le _ _
      _ = |C₁ k| * |Real.cos (ω * k * t)| + |C₂ k| * |Real.sin (ω * k * t)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |C₁ k| * 1 + |C₂ k| * 1 := by
          gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ = |C₁ k| + |C₂ k| := by ring
  have htr'_bd {t k : ℝ} (hk0 : 0 < k) :
      |-ω * k * C₁ k * Real.sin (ω * k * t) + ω * k * C₂ k * Real.cos (ω * k * t)| ≤
        ω * k * (|C₁ k| + |C₂ k|) := by
    rw [show -ω * k * C₁ k * Real.sin (ω * k * t) = -(ω * k * C₁ k * Real.sin (ω * k * t)) by ring]
    calc |-(ω * k * C₁ k * Real.sin (ω * k * t)) + ω * k * C₂ k * Real.cos (ω * k * t)|
        ≤ |-(ω * k * C₁ k * Real.sin (ω * k * t))| + |ω * k * C₂ k * Real.cos (ω * k * t)| :=
          abs_add_le _ _
      _ = ω * k * (|C₁ k| * |Real.sin (ω * k * t)| + |C₂ k| * |Real.cos (ω * k * t)|) := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hk0]
          ring
      _ ≤ ω * k * (|C₁ k| * 1 + |C₂ k| * 1) := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ = ω * k * (|C₁ k| + |C₂ k|) := by ring
  have hF_int : Integrable (F (σ, τ)) (volume.restrict (Set.Ioi 0)) := by
    refine ((hC₁_0.const_mul (Real.Gamma (μ + 1))⁻¹).add
      (hC₂_0.const_mul (Real.Gamma (μ + 1))⁻¹)).mono' (hF_meas (σ, τ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le hμ hσ hk0
    have htr := htr_bd τ k
    dsimp only [F, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    calc |C₁ k * Real.cos (ω * k * τ) + C₂ k * Real.sin (ω * k * τ)| *
          |σ ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt σ)|
        ≤ (|C₁ k| + |C₂ k|) * (k ^ μ / Real.Gamma (μ + 1)) := by gcongr
      _ = _ := by ring
  let bσ : ℝ → ℝ := fun k ↦
    (Real.Gamma (μ + 2))⁻¹ * (k ^ (μ + 2) * |C₁ k|) +
      (Real.Gamma (μ + 2))⁻¹ * (k ^ (μ + 2) * |C₂ k|)
  let bτ : ℝ → ℝ := fun k ↦
    ω * (Real.Gamma (μ + 1))⁻¹ * (k ^ (μ + 1) * |C₁ k|) +
      ω * (Real.Gamma (μ + 1))⁻¹ * (k ^ (μ + 1) * |C₂ k|)
  have hbσ_int : Integrable bσ (volume.restrict (Set.Ioi 0)) :=
    (hC₁_2.const_mul _).add (hC₂_2.const_mul _)
  have hbτ_int : Integrable bτ (volume.restrict (Set.Ioi 0)) :=
    (hC₁_1.const_mul _).add (hC₂_1.const_mul _)
  have hbound_σ {q : ℝ × ℝ} (hq0 : 0 < q.1) {k : ℝ} (hk0 : 0 < k) :
      |fσ q k| ≤ bσ k := by
    have hK1 := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := μ + 1) (by linarith) hq0 hk0
    rw [show (μ + 1) + 1 = μ + 2 by ring] at hK1
    have hp2 : k * k ^ (μ + 1) = k ^ (μ + 2) := by
      nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk0, show 1 + (μ + 1) = μ + 2 by ring]
    have htr := htr_bd q.2 k
    dsimp only [fσ, bσ]
    rw [show (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
          (-k * q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1)) =
        -((C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) * k *
          (q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1))) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos hk0]
    calc |C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)| * k *
          |q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1)|
        ≤ (|C₁ k| + |C₂ k|) * k * (k ^ (μ + 1) / Real.Gamma (μ + 2)) := by gcongr
      _ = _ := by rw [← hp2]; ring
  have hbound_τ {q : ℝ × ℝ} (hq0 : 0 < q.1) {k : ℝ} (hk0 : 0 < k) :
      |fτ q k| ≤ bτ k := by
    have hK0 := abs_rpow_neg_div_two_mul_besselJ_sqrt_le hμ hq0 hk0
    have hp1 : k * k ^ μ = k ^ (μ + 1) := by
      nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk0, add_comm]
    have htr := htr'_bd (t := q.2) hk0
    dsimp only [fτ, bτ]
    rw [abs_mul]
    calc |-ω * k * C₁ k * Real.sin (ω * k * q.2) + ω * k * C₂ k * Real.cos (ω * k * q.2)| *
          |q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)|
        ≤ ω * k * (|C₁ k| + |C₂ k|) * (k ^ μ / Real.Gamma (μ + 1)) := by gcongr
      _ = _ := by rw [← hp1]; ring
  have hs_nhds : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 (σ, τ) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hσ
  have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds
    (Eventually.of_forall hF_meas) hF_int (hF'_meas (σ, τ))
    (bound := fun k ↦ bσ k * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
      bτ k * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro q hq
      have hk0 : 0 < k := Set.mem_Ioi.mp hk
      have hq0 : 0 < q.1 := Set.mem_ofPred.mp hq
      have hb1 := hbound_σ hq0 hk0
      have hb2 := hbound_τ hq0 hk0
      dsimp only [F']
      calc ‖fσ q k • ContinuousLinearMap.fst ℝ ℝ ℝ + fτ q k • ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ ‖fσ q k • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
              ‖fτ q k • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ = |fσ q k| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
              |fτ q k| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ _ := by gcongr)
    ((hbσ_int.mul_const _).add (hbτ_int.mul_const _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro q hq
      exact hasFDerivAt_trig_besselKernel ω (C₁ k) (C₂ k) μ
        (Set.mem_Ioi.mp hk) (Set.mem_ofPred.mp hq))
  have hfσ_int : Integrable (fσ (σ, τ)) (volume.restrict (Set.Ioi 0)) := by
    refine hbσ_int.mono' (hfσ_meas (σ, τ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs]
    exact hbound_σ hσ (Set.mem_Ioi.mp hk)
  have hfτ_int : Integrable (fτ (σ, τ)) (volume.restrict (Set.Ioi 0)) := by
    refine hbτ_int.mono' (hfτ_meas (σ, τ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs]
    exact hbound_τ hσ (Set.mem_Ioi.mp hk)
  dsimp only
  refine hdom.congr_fderiv ?_
  dsimp only [F']
  rw [integral_add (hfσ_int.smul_const _) (hfτ_int.smul_const _),
    integral_smul_const, integral_smul_const]

/-- Joint continuity on `(0, ∞) × ℝ` of the parametric Bessel–trigonometric spectral integral. -/
theorem continuousOn_besselTrigIntegral {m μ : ℝ} (hμ : -1 / 2 ≤ μ)
    {C₁ C₂ : ℝ → ℝ}
    (hC₁_meas : AEStronglyMeasurable C₁ (volume.restrict (Set.Ioi 0)))
    (hC₂_meas : AEStronglyMeasurable C₂ (volume.restrict (Set.Ioi 0)))
    (hC₁_0 : IntegrableOn (fun k ↦ k ^ μ * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_0 : IntegrableOn (fun k ↦ k ^ μ * |C₂ k|) (Set.Ioi 0) volume) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        (C₁ k * Real.cos (Real.sqrt (m / (m + 1)) * k * q.2) +
          C₂ k * Real.sin (Real.sqrt (m / (m + 1)) * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)))
      {q : ℝ × ℝ | 0 < q.1} := by
  set ω := Real.sqrt (m / (m + 1))
  let bound : ℝ → ℝ := fun k ↦
    (Real.Gamma (μ + 1))⁻¹ * (k ^ μ * |C₁ k|) +
      (Real.Gamma (μ + 1))⁻¹ * (k ^ μ * |C₂ k|)
  refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0)) (bound := bound) ?_ ?_
    ((hC₁_0.const_mul _).add (hC₂_0.const_mul _)) ?_
  · intro q _
    exact ((hC₁_meas.mul (Real.continuous_cos.measurable.comp
      (((measurable_const (a := ω)).mul measurable_id).mul_const q.2)).aestronglyMeasurable).add
      (hC₂_meas.mul (Real.continuous_sin.measurable.comp
        (((measurable_const (a := ω)).mul measurable_id).mul_const q.2)).aestronglyMeasurable)).mul
      ((measurable_const.mul ((measurable_besselJ_real μ).comp
        ((measurable_const.mul measurable_id).mul_const (Real.sqrt q.1)))).aestronglyMeasurable)
  · intro q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hq0 : 0 < q.1 := Set.mem_ofPred.mp hq
    have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le hμ hq0 hk0
    have htr : |C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)| ≤
        |C₁ k| + |C₂ k| := by
      calc |C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)|
          ≤ |C₁ k * Real.cos (ω * k * q.2)| + |C₂ k * Real.sin (ω * k * q.2)| := abs_add_le _ _
        _ = |C₁ k| * |Real.cos (ω * k * q.2)| + |C₂ k| * |Real.sin (ω * k * q.2)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |C₁ k| * 1 + |C₂ k| * 1 := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = |C₁ k| + |C₂ k| := by ring
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_mul]
    calc |C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)| *
          |q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)|
        ≤ (|C₁ k| + |C₂ k|) * (k ^ μ / Real.Gamma (μ + 1)) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have htrig : Continuous fun q : ℝ × ℝ ↦
        C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2) :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_snd)))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_snd)))
    exact htrig.continuousOn.mul (continuousOn_besselKernel_fst μ hk0)

/-- Joint `C^1` regularity on `(0, ∞) × ℝ` of the parametric Bessel–trigonometric spectral integral
under spectral integrability of orders `μ` and `μ + 2`. -/
theorem contDiffAt_one_besselTrigIntegral {m μ : ℝ} (hμ : -1 / 2 ≤ μ)
    {C₁ C₂ : ℝ → ℝ}
    (hC₁_meas : AEStronglyMeasurable C₁ (volume.restrict (Set.Ioi 0)))
    (hC₂_meas : AEStronglyMeasurable C₂ (volume.restrict (Set.Ioi 0)))
    (hC₁_0 : IntegrableOn (fun k ↦ k ^ μ * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_0 : IntegrableOn (fun k ↦ k ^ μ * |C₂ k|) (Set.Ioi 0) volume)
    (hC₁_2 : IntegrableOn (fun k ↦ k ^ (μ + 2) * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_2 : IntegrableOn (fun k ↦ k ^ (μ + 2) * |C₂ k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        (C₁ k * Real.cos (Real.sqrt (m / (m + 1)) * k * q.2) +
          C₂ k * Real.sin (Real.sqrt (m / (m + 1)) * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)))
      (σ, τ) := by
  set ω := Real.sqrt (m / (m + 1))
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hC₁_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 2)
    (by linarith) (by linarith) hC₁_0 hC₁_2
  have hC₂_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 2)
    (by linarith) (by linarith) hC₂_0 hC₂_2
  let g : ℝ × ℝ → ℝ := fun q ↦ ∫ k in Set.Ioi (0 : ℝ),
    (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
      (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))
  have hg_diff : DifferentiableOn ℝ g U := fun q hq ↦
    (hasFDerivAt_besselTrigIntegral (m := m) hμ hC₁_meas hC₂_meas hC₁_0 hC₂_0 hC₁_2 hC₂_2
      (Set.mem_ofPred.mp hq) q.2).differentiableAt.differentiableWithinAt
  have hdσ_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        ((-1 * k * C₁ k) * Real.cos (ω * k * q.2) + (-1 * k * C₂ k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1))) U :=
    continuousOn_besselTrigIntegral (m := m) (μ := μ + 1) (by linarith)
      ((measurable_id.const_mul (-1)).aestronglyMeasurable.mul hC₁_meas)
      ((measurable_id.const_mul (-1)).aestronglyMeasurable.mul hC₂_meas)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₁_2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₂_2)
  have hdτ_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        ((ω * k * C₂ k) * Real.cos (ω * k * q.2) + (-ω * k * C₁ k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))) U :=
    continuousOn_besselTrigIntegral (m := m) (μ := μ) hμ
      ((measurable_id.const_mul ω).aestronglyMeasurable.mul hC₂_meas)
      ((measurable_id.const_mul (-ω)).aestronglyMeasurable.mul hC₁_meas)
      (integrableOn_rpow_abs_const_mul_id_mul rfl hC₂_1)
      (integrableOn_rpow_abs_const_mul_id_mul rfl hC₁_1)
  have hC1_on : ContDiffOn ℝ 1 g U := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl]
    refine contDiffOn_succ_of_fderivWithin hg_diff (by simp) ?_
    rw [contDiffOn_zero]
    refine ContinuousOn.congr
      ((hdσ_cont.smul (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
        (hdτ_cont.smul (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ))))
      fun q hq ↦ ?_
    have hfd := hasFDerivAt_besselTrigIntegral (m := m) hμ hC₁_meas hC₂_meas
      hC₁_0 hC₂_0 hC₁_2 hC₂_2 (Set.mem_ofPred.mp hq) q.2
    rw [(hfd.hasFDerivWithinAt (s := U)).fderivWithin (hU_open.uniqueDiffWithinAt hq)]
    dsimp only [Pi.add_apply, Pi.smul_apply]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
  exact hC1_on.contDiffAt (hU_open.mem_nhds hσ)

/-- Joint `C^2` regularity on `(0, ∞) × ℝ` of the parametric Bessel–trigonometric spectral integral
under spectral integrability of orders `μ` and `μ + 4`. -/
theorem contDiffAt_two_besselTrigIntegral {m μ : ℝ} (hμ : -1 / 2 ≤ μ)
    {C₁ C₂ : ℝ → ℝ}
    (hC₁_meas : AEStronglyMeasurable C₁ (volume.restrict (Set.Ioi 0)))
    (hC₂_meas : AEStronglyMeasurable C₂ (volume.restrict (Set.Ioi 0)))
    (hC₁_0 : IntegrableOn (fun k ↦ k ^ μ * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_0 : IntegrableOn (fun k ↦ k ^ μ * |C₂ k|) (Set.Ioi 0) volume)
    (hC₁_4 : IntegrableOn (fun k ↦ k ^ (μ + 4) * |C₁ k|) (Set.Ioi 0) volume)
    (hC₂_4 : IntegrableOn (fun k ↦ k ^ (μ + 4) * |C₂ k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ContDiffAt ℝ 2
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        (C₁ k * Real.cos (Real.sqrt (m / (m + 1)) * k * q.2) +
          C₂ k * Real.sin (Real.sqrt (m / (m + 1)) * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1)))
      (σ, τ) := by
  set ω := Real.sqrt (m / (m + 1))
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hC₁_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₁_0 hC₁_4
  have hC₂_1 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 1) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₂_0 hC₂_4
  have hC₁_2 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 2) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₁_0 hC₁_4
  have hC₂_2 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 2) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₂_0 hC₂_4
  have hC₁_3 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 3) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₁_0 hC₁_4
  have hC₂_3 := integrableOn_rpow_abs_of_le_of_le (p₀ := μ) (p := μ + 3) (p₁ := μ + 4)
    (by linarith) (by linarith) hC₂_0 hC₂_4
  let g : ℝ × ℝ → ℝ := fun q ↦ ∫ k in Set.Ioi (0 : ℝ),
    (C₁ k * Real.cos (ω * k * q.2) + C₂ k * Real.sin (ω * k * q.2)) *
      (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))
  have hg_diff : DifferentiableOn ℝ g U := fun q hq ↦
    (hasFDerivAt_besselTrigIntegral (m := m) hμ hC₁_meas hC₂_meas hC₁_0 hC₂_0 hC₁_2 hC₂_2
      (Set.mem_ofPred.mp hq) q.2).differentiableAt.differentiableWithinAt
  have hdσ_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        ((-1 * k * C₁ k) * Real.cos (ω * k * q.2) + (-1 * k * C₂ k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-(μ + 1) / 2) * Real.besselJ (μ + 1) (2 * k * Real.sqrt q.1))) U :=
    fun q hq ↦ (contDiffAt_one_besselTrigIntegral (m := m) (μ := μ + 1) (by linarith)
      ((measurable_id.const_mul (-1)).aestronglyMeasurable.mul hC₁_meas)
      ((measurable_id.const_mul (-1)).aestronglyMeasurable.mul hC₂_meas)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₁_2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₂_2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₁_4)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₂_4)
      (Set.mem_ofPred.mp hq) q.2).contDiffWithinAt
  have hdτ_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        ((ω * k * C₂ k) * Real.cos (ω * k * q.2) + (-ω * k * C₁ k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt q.1))) U :=
    fun q hq ↦ (contDiffAt_one_besselTrigIntegral (m := m) (μ := μ) hμ
      ((measurable_id.const_mul ω).aestronglyMeasurable.mul hC₂_meas)
      ((measurable_id.const_mul (-ω)).aestronglyMeasurable.mul hC₁_meas)
      (integrableOn_rpow_abs_const_mul_id_mul rfl hC₂_1)
      (integrableOn_rpow_abs_const_mul_id_mul rfl hC₁_1)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₂_3)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hC₁_3)
      (Set.mem_ofPred.mp hq) q.2).contDiffWithinAt
  have hC2_on : ContDiffOn ℝ 2 g U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl]
    refine contDiffOn_succ_of_fderivWithin hg_diff (by simp) ?_
    refine ContDiffOn.congr
      ((hdσ_c1.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
        (hdτ_c1.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ))))
      fun q hq ↦ ?_
    have hfd := hasFDerivAt_besselTrigIntegral (m := m) hμ hC₁_meas hC₂_meas
      hC₁_0 hC₂_0 hC₁_2 hC₂_2 (Set.mem_ofPred.mp hq) q.2
    rw [(hfd.hasFDerivWithinAt (s := U)).fderivWithin (hU_open.uniqueDiffWithinAt hq)]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
  exact hC2_on.contDiffAt (hU_open.mem_nhds hσ)

end Papers.arxiv_2502_07793
