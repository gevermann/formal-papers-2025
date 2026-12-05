module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Erraoui and José Luís da Silva,
"Identification of the residual term in multiplicative self-decomposition using Fox H-functions",
arXiv:2507.23467 (v2), https://arxiv.org/abs/2507.23467. Original paper copyright (c) 2025-2026
Mohamed Erraoui and José Luís da Silva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FoxWright.Subordination
public import PaperLib.Analysis.FoxWright.Wright
public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.MainardiWright
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2507_23467.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import PaperLib.Analysis.FoxWright.Residue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Mainardi $M$-Wright Density, Canonical Bridges, and $\beta \to 0^+$ Limit

Formalizes the Mainardi $M$-Wright function properties and $\beta \to 0^+$ limit in Sections 1
and 2 (`\label{sec:decomp-exp}`) of Erraoui and da Silva (`arXiv:2507.23467v2`) under standard Lean
axioms:

## Main declarations

1. **Mainardi $M$-Wright density, special cases, and Mellin transform**: `mainardiPDFReal`,
   `mainardiMeasure`, special cases `mainardi_one_half`,
   `mainardiPDFReal_one_half_eq_foldedNormalPDFReal`,
   `mainardiMeasure_one_half_eq_foldedNormalMeasure`, and `mainardi_one_third`, canonical
   equivalence `mainardi_eq_mWright` with `Real.mWright`, complex Mellin transform
   `mellin_mainardiPDFReal` on $\mathrm{Re}(z) > 0$, strip Mellin integrability
   `isMellinStripIntegrable_mainardiPDFReal`, and identification with
   `Real.wrightSubordKernel β (1 - β)`.
2. **Moments, Laplace transform, subordination, stable bridge, and $\beta \to 0^+$ limit**: real
   moments `integral_rpow_mul_mainardiPDFReal`, unit normalization `integral_mainardiPDFReal`,
   unilateral Laplace transform `integral_exp_neg_mul_mainardiPDFReal` and complete monotonicity
   `completelyMonotoneOn_mittagLeffler_mainardi` of $E_\beta(-s)$, stable-subordinator inverse
   power pushforward `map_rpow_neg_stableSubMeasure_eq_mainardiMeasure` (Shanbhag Eq. (2)),
   subordination `mainardi_subordination`, standard exponential Mellin facts, $L^1$ density
   convergence `tendsto_integral_abs_sub_mainardiPDFReal_zero`, pointwise/Laplace convergence
   `tendsto_mainardi_zero_limit`, and weak convergence `tendsto_mainardiMeasure_zero_weak` /
   `tendsto_mainardiProbabilityMeasure_zero` (`rem:limit-beta-zero`).

## Source correspondence

* Section 1 (Shanbhag Eq. (2)):
  `map_rpow_neg_stableSubMeasure_eq_mainardiMeasure`.
* Section 2 (Mainardi function, special values, subordination, moments, Laplace transform,
  complete monotonicity, and $\beta \to 0^+$ limit `rem:limit-beta-zero`):
  `mainardiPDFReal`, `mainardiMeasure`, `mainardi_one_half`,
  `mainardiPDFReal_one_half_eq_foldedNormalPDFReal`,
  `mainardiMeasure_one_half_eq_foldedNormalMeasure`, `mainardi_one_third`,
  `mainardi_eq_mWright`, `hasMellin_mainardiPDFReal`, `mellin_mainardiPDFReal`,
  `mainardi_eq_wrightSubordKernel`, `integral_rpow_mul_mainardiPDFReal`, `integral_mainardiPDFReal`,
  `integral_exp_neg_mul_mainardiPDFReal`, `completelyMonotoneOn_mittagLeffler_mainardi`,
  `mainardi_subordination`, `hasMellin_exponentialPDFReal_one`, `mellin_exponentialPDFReal_one`,
  `integral_exponentialPDFReal_one`, `isMellinStripIntegrable_exponentialPDFReal_one`,
  `tendsto_integral_abs_sub_mainardiPDFReal_zero`, `tendsto_mainardi_zero_limit`,
  `tendsto_mainardiMeasure_zero_weak`, `tendsto_mainardiProbabilityMeasure_zero`.

-/

public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2507_23467

/-! ### 1. Mainardi $M$-Wright Density, Special Cases, Mellin Transform, and Bridges -/

/-- Real probability density function of the Mainardi $M$-Wright distribution on $(0, \infty)$:
`mainardiPDFReal β x = Real.mainardi β x` for `0 < x` and `0` for `x ≤ 0`. -/
@[expose] def mainardiPDFReal (β x : ℝ) : ℝ := if 0 < x then Real.mainardi β x else 0

theorem mainardiPDFReal_def (β x : ℝ) :
    mainardiPDFReal β x = if 0 < x then Real.mainardi β x else 0 := rfl

@[simp, grind =]
theorem mainardiPDFReal_of_pos (β : ℝ) {x : ℝ} (hx : 0 < x) :
    mainardiPDFReal β x = Real.mainardi β x := by simp [mainardiPDFReal, hx]

@[simp, grind =]
theorem mainardiPDFReal_of_nonpos (β : ℝ) {x : ℝ} (hx : x ≤ 0) :
    mainardiPDFReal β x = 0 := by simp [mainardiPDFReal, not_lt.mpr hx]

/-- Borel measurability of `mainardiPDFReal β` on `ℝ`. -/
@[fun_prop]
theorem measurable_mainardiPDFReal (β : ℝ) : Measurable (mainardiPDFReal β) := by
  have hm_mainardi : Measurable (Real.mainardi β) := by
    rw [show Real.mainardi β = fun x : ℝ ↦
        ∑' n : ℕ, (-x) ^ n / ((n ! : ℝ) * Real.Gamma (-β * (n : ℝ) + (1 - β))) from
      funext fun x ↦ by rw [Real.mainardi_def, Real.wright_def]]
    refine Measurable.tsum fun n ↦ ?_
    exact (continuous_neg.pow n |>.div_const _).measurable
  have heq : mainardiPDFReal β = (Ioi (0 : ℝ)).indicator (Real.mainardi β) := by
    ext x; by_cases hx : 0 < x <;> simp [mainardiPDFReal, hx]
  rw [heq]
  exact hm_mainardi.indicator measurableSet_Ioi

/-- Special value `M_{1/2}(x) = π⁻¹/² exp(-x² / 4)` (Section 2). -/
theorem mainardi_one_half (x : ℝ) :
    Real.mainardi (1 / 2) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) :=
  Real.mainardi_one_half x

/-- Special value `M_{1/3}(x) = 3^(2/3) Ai(3^(-1/3) x)` (Section 2). -/
theorem mainardi_one_third (x : ℝ) :
    Real.mainardi (1 / 3) x = (3 : ℝ) ^ (2 / 3 : ℝ) * Real.airyAi ((3 : ℝ) ^ (-1 / 3 : ℝ) * x) :=
  Real.mainardi_one_third x

/-- Probability measure on `ℝ` with Mainardi $M$-Wright density `mainardiPDFReal β`. -/
@[expose] def mainardiMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (mainardiPDFReal β x))

theorem mainardiMeasure_def (β : ℝ) :
    mainardiMeasure β = volume.withDensity (fun x ↦ ENNReal.ofReal (mainardiPDFReal β x)) := rfl

/-- Section 2 identification of the `β = 1 / 2` Mainardi $M$-Wright density with the one-sided
Gaussian (folded normal) density `TauCeti.Probability.foldedNormalPDFReal 0 (Real.sqrt 2)`. -/
theorem mainardiPDFReal_one_half_eq_foldedNormalPDFReal (t : ℝ) :
    mainardiPDFReal (1 / 2) t = TauCeti.Probability.foldedNormalPDFReal 0 (Real.sqrt 2) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [mainardiPDFReal_of_nonpos (1 / 2) ht, TauCeti.Probability.foldedNormalPDFReal_of_nonpos ht]
  · rw [mainardiPDFReal_of_pos (1 / 2) ht, mainardi_one_half,
      TauCeti.Probability.foldedNormalPDFReal_of_pos (Real.sqrt_pos.mpr zero_lt_two) ht,
      Real.sqrt_mul zero_le_two, Real.sq_sqrt zero_le_two]
    simp only [sub_zero, add_zero, ← two_mul]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    ring_nf
    rw [mul_assoc _ ((Real.sqrt 2)⁻¹ ^ 2) 2, h2, mul_one]

/-- Section 2 identification of the `β = 1 / 2` Mainardi $M$-Wright distribution with the
one-sided Gaussian (folded normal) law `TauCeti.Probability.foldedNormalMeasure 0 (Real.sqrt 2)`. -/
theorem mainardiMeasure_one_half_eq_foldedNormalMeasure :
    mainardiMeasure (1 / 2) = TauCeti.Probability.foldedNormalMeasure 0 (Real.sqrt 2) := by
  rw [mainardiMeasure_def, TauCeti.Probability.foldedNormalMeasure_eq_withDensity]
  congr 1
  ext t
  rw [TauCeti.Probability.foldedNormalPDF_eq_ofReal,
    mainardiPDFReal_one_half_eq_foldedNormalPDFReal]

/-- Canonical equivalence between the Wright-series Mainardi function `Real.mainardi β x` and the
Euler-reflection Mainardi–Wright series `Real.mWright β x` for `0 < β` and all `x : ℝ`. -/
theorem mainardi_eq_mWright {β : ℝ} (hβ0 : 0 < β) (x : ℝ) :
    Real.mainardi β x = Real.mWright β x := by
  rw [Real.mainardi_def, Real.wright_def, Real.mWright_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  let u : ℝ := β * ((n : ℝ) + 1)
  have hu : 0 < u := mul_pos hβ0 (by positivity)
  have hGu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have harg : -β * (n : ℝ) + (1 - β) = 1 - u := by dsimp [u]; ring
  have hrefl := Real.Gamma_mul_Gamma_one_sub u
  have hpi_arg : Real.pi * β * ((n : ℝ) + 1) = Real.pi * u := by dsimp [u]; ring
  rw [harg, hpi_arg]
  by_cases hsin : Real.sin (Real.pi * u) = 0
  · rw [hsin, div_zero] at hrefl
    have hG1 : Real.Gamma (1 - u) = 0 :=
      (mul_eq_zero.mp hrefl).resolve_left hGu.ne'
    rw [hG1, hsin, mul_zero, div_zero, mul_zero, mul_zero]
  · have hG1_ne : Real.Gamma (1 - u) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrefl
      exact div_ne_zero Real.pi_ne_zero hsin hrefl.symm
    have hinv : (Real.Gamma (1 - u))⁻¹ = Real.pi⁻¹ * Real.Gamma u * Real.sin (Real.pi * u) := by
      rw [eq_div_iff hsin] at hrefl
      calc (Real.Gamma (1 - u))⁻¹
          = (Real.Gamma u * Real.sin (Real.pi * u)) / Real.pi := by
              rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (mul_ne_zero hGu.ne' hsin)]
              linarith
        _ = Real.pi⁻¹ * Real.Gamma u * Real.sin (Real.pi * u) := by ring
    rw [div_eq_mul_inv, mul_inv, hinv]
    ring

/-- Complex Mellin transform of `mainardiPDFReal β` on `0 < z.re` for `0 < β < 1`:
`HasMellin (fun x ↦ (mainardiPDFReal β x : ℂ)) z
  (Complex.Gamma z / Complex.Gamma ((β : ℂ) * (z - 1) + 1))`. -/
theorem hasMellin_mainardiPDFReal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (mainardiPDFReal β x : ℂ)) z
      (Complex.Gamma z / Complex.Gamma ((β : ℂ) * (z - 1) + 1)) := by
  have hm := Real.hasMellin_foxH1110 (a₁ := 1 - β) (A₁ := β) (b₁ := 0) (B₁ := 1) hβ0 hβ1
    (by simpa using hz)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      (Real.foxH1110 (1 - β) β 0 1 x : ℂ) = (mainardiPDFReal β x : ℂ) := fun x hx ↦ by
    rw [Real.foxH1110_mainardi hβ0 hβ1 hx, mainardiPDFReal_of_pos β hx]
  have hkern : Complex.foxHKernel (1 - β) β 0 1 z =
      Complex.Gamma z / Complex.Gamma ((β : ℂ) * (z - 1) + 1) := by
    rw [Complex.foxHKernel_apply]; push_cast
    congr 2 <;> ring
  refine ⟨hm.1.congr_fun (fun x hx ↦ congr_arg _ (hcongr x hx)) measurableSet_Ioi, ?_⟩
  rw [← hkern, ← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congr_arg _ (hcongr x hx).symm

/-- Mellin transform value of `mainardiPDFReal β` on `0 < z.re` for `0 < β < 1`. -/
theorem mellin_mainardiPDFReal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (mainardiPDFReal β x : ℂ)) z =
      Complex.Gamma z / Complex.Gamma ((β : ℂ) * (z - 1) + 1) :=
  (hasMellin_mainardiPDFReal hβ0 hβ1 hz).2

private lemma eqOn_Ioi_of_continuousOn_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi (0 : ℝ))) (hg : ContinuousOn g (Ioi (0 : ℝ)))
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) : EqOn f g (Ioi (0 : ℝ)) :=
  Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hf hg

/-- Identification of Mainardi's function `Real.mainardi β x` with the nonnegative stable-Beta
subordination kernel `Real.wrightSubordKernel β (1 - β) x` for `0 < β < 1` and `0 < x`. -/
theorem mainardi_eq_wrightSubordKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    Real.mainardi β x = Real.wrightSubordKernel β (1 - β) x := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hf_conv : MellinConvergent (fun t : ℝ ↦ (mainardiPDFReal β t : ℂ)) (1 : ℝ) := by
    simpa using (hasMellin_mainardiPDFReal hβ0 hβ1 (z := 1) (by simp)).1
  have hg_conv : MellinConvergent (fun t : ℝ ↦ (Real.wrightSubordKernel β (1 - β) t : ℂ))
      (1 : ℝ) := by
    simpa using (Real.hasMellin_wrightSubordKernel hβ0 hβ1 h1β (z := 1) (by simp)).1
  have hvert : ∀ y : ℝ,
      mellin (fun t : ℝ ↦ (mainardiPDFReal β t : ℂ)) ((1 : ℝ) + y * Complex.I) =
        mellin (fun t : ℝ ↦ (Real.wrightSubordKernel β (1 - β) t : ℂ))
          ((1 : ℝ) + y * Complex.I) := fun y ↦ by
    have hz : 0 < ((1 : ℝ) + y * Complex.I).re := by simp
    rw [mellin_mainardiPDFReal hβ0 hβ1 hz,
      (Real.hasMellin_wrightSubordKernel hβ0 hβ1 h1β hz).2]
    congr 2; push_cast; ring
  have hae_c := MeasureTheory.ae_eq_of_mellin_vertical_eq hf_conv hg_conv hvert
  have hae_r : Real.mainardi β =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      Real.wrightSubordKernel β (1 - β) := by
    filter_upwards [hae_c, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    have h1 := Complex.ofReal_injective ht
    rwa [mainardiPDFReal_of_pos β ht0] at h1
  exact eqOn_Ioi_of_continuousOn_of_ae_eq (Real.continuous_mainardi hβ1).continuousOn
    (Real.continuousOn_wrightSubordKernel β (1 - β)) hae_r hx

/-- Pointwise agreement `mainardiPDFReal β x = Real.wrightSubordKernel β (1 - β) x` on all of
`ℝ` for `0 < β < 1`. -/
theorem mainardiPDFReal_eq_wrightSubordKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    mainardiPDFReal β x = Real.wrightSubordKernel β (1 - β) x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [mainardiPDFReal_of_pos β hx, mainardi_eq_wrightSubordKernel hβ0 hβ1 hx]
  · rw [mainardiPDFReal_of_nonpos β hx, Real.wrightSubordKernel_of_nonpos β (1 - β) hx]

/-- Nonnegativity of `mainardiPDFReal β` on `ℝ` for `0 ≤ β < 1`. -/
theorem mainardiPDFReal_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    0 ≤ mainardiPDFReal β x := by
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · rw [mainardiPDFReal_def]; split_ifs with hx
    · rw [Real.mainardi_zero_param]; exact (Real.exp_pos _).le
    · exact le_rfl
  · rw [mainardiPDFReal_eq_wrightSubordKernel hβ_pos hβ1 x]
    exact Real.wrightSubordKernel_nonneg β (1 - β) x

/-- Strict positivity of `mainardiPDFReal β x` on `0 < x` for `0 ≤ β < 1`. -/
theorem mainardiPDFReal_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    0 < mainardiPDFReal β x := by
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · rw [mainardiPDFReal_of_pos 0 hx, Real.mainardi_zero_param]; exact Real.exp_pos _
  · rw [mainardiPDFReal_eq_wrightSubordKernel hβ_pos hβ1 x]
    exact Real.wrightSubordKernel_pos hβ_pos hβ1 (sub_pos.mpr hβ1) hx

/-- Strip Mellin integrability of `mainardiPDFReal β` on `{z : ℂ | 0 < z.re ∧ z.re < b}` for
`0 < β < 1`. -/
theorem isMellinStripIntegrable_mainardiPDFReal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (b : ℝ) :
    IsMellinStripIntegrable 0 b (mainardiPDFReal β) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  intro z haz _
  exact (hasMellin_mainardiPDFReal hβ0 hβ1 haz).1

/-! ### 2. Moments, Laplace Transform, Subordination, Stable Bridge, and $\beta \to 0^+$ Limit -/

/-- Absolute moments of `mainardiPDFReal β` for `0 ≤ β < 1` and `-1 < δ`:
`∫ x in Ioi 0, x ^ δ * mainardiPDFReal β x = Real.Gamma (δ + 1) / Real.Gamma (β * δ + 1)`. -/
theorem integral_rpow_mul_mainardiPDFReal {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : -1 < δ) :
    (∫ x in Ioi (0 : ℝ), x ^ δ * mainardiPDFReal β x) =
      Real.Gamma (δ + 1) / Real.Gamma (β * δ + 1) := by
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · have hcongr : (∫ x in Ioi (0 : ℝ), x ^ δ * mainardiPDFReal 0 x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((δ + 1) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [mainardiPDFReal_of_pos 0 hx, Real.mainardi_zero_param]; ring_nf
    rw [hcongr, ← Real.Gamma_eq_integral (by linarith : 0 < δ + 1)]
    simp
  · have hcongr : (∫ x in Ioi (0 : ℝ), x ^ δ * mainardiPDFReal β x) =
        ∫ x in Ioi (0 : ℝ), x ^ δ * Real.wrightSubordKernel β (1 - β) x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [mainardiPDFReal_eq_wrightSubordKernel hβ_pos hβ1 x]
    rw [hcongr, Real.integral_rpow_mul_wrightSubordKernel hβ_pos hβ1 (sub_pos.mpr hβ1) hδ]
    congr 2; ring

/-- Unit probability normalization `∫ x in Ioi 0, mainardiPDFReal β x = 1` for `0 ≤ β < 1`. -/
theorem integral_mainardiPDFReal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∫ x in Ioi (0 : ℝ), mainardiPDFReal β x) = 1 := by
  have h := integral_rpow_mul_mainardiPDFReal hβ0 hβ1 (δ := 0) (by norm_num)
  have hcongr : (∫ x in Ioi (0 : ℝ), mainardiPDFReal β x) =
      ∫ x in Ioi (0 : ℝ), x ^ (0 : ℝ) * mainardiPDFReal β x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, h]; simp

theorem mainardiMeasure_Iic_zero (β : ℝ) : mainardiMeasure β (Iic (0 : ℝ)) = 0 := by
  rw [mainardiMeasure_def, withDensity_apply _ measurableSet_Iic]
  have h0 : EqOn (fun x : ℝ ↦ ENNReal.ofReal (mainardiPDFReal β x)) 0 (Iic (0 : ℝ)) :=
    fun x (hx : x ≤ 0) ↦ by simp [mainardiPDFReal_of_nonpos β hx]
  rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp

/-- `mainardiMeasure β` is a Borel probability measure on `ℝ` for every `0 ≤ β < 1`. -/
theorem isProbabilityMeasure_mainardiMeasure {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsProbabilityMeasure (mainardiMeasure β) := by
  have hsplit := lintegral_add_compl (μ := volume)
    (fun x : ℝ ↦ ENNReal.ofReal (mainardiPDFReal β x)) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [isProbabilityMeasure_iff, mainardiMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← hsplit]
  have hcompl : (∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (mainardiPDFReal β x)) = 0 := by
    rw [compl_Ioi]
    have h0 : EqOn (fun x : ℝ ↦ ENNReal.ofReal (mainardiPDFReal β x)) 0 (Iic (0 : ℝ)) :=
      fun x (hx : x ≤ 0) ↦ by simp [mainardiPDFReal_of_nonpos β hx]
    rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp
  have hint_ioi : IntegrableOn (mainardiPDFReal β) (Ioi (0 : ℝ)) volume := by
    have h0 := integral_mainardiPDFReal hβ0 hβ1
    by_contra hnot
    rw [integral_undef hnot] at h0
    exact zero_ne_one h0
  have hint_lint := ofReal_integral_eq_lintegral_ofReal hint_ioi
    (.of_forall fun x ↦ mainardiPDFReal_nonneg hβ0 hβ1 x)
  rw [hcompl, add_zero, ← hint_lint, integral_mainardiPDFReal hβ0 hβ1, ENNReal.ofReal_one]

/-- **Stable-subordinator bridge (Section 1, Shanbhag et al. 1977 Eq. (2))**: for `0 < β < 1`,
pushing the one-sided `(2 * β)`-stable subordinator law `stableSubMeasure (2 * β) 1` forward
along `y ↦ y ^ (-β)` yields `mainardiMeasure β`. -/
theorem map_rpow_neg_stableSubMeasure_eq_mainardiMeasure {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (ProbabilityTheory.stableSubMeasure (2 * β) 1).map (fun y : ℝ ↦ y ^ (-β)) =
      mainardiMeasure β := by
  have h2β0 : 0 < 2 * β := by linarith
  have h2β2 : 2 * β < 2 := by linarith
  have hst := ProbabilityTheory.stableSubMeasure_eq_withDensity h2β0 h2β2 one_pos
  have hst_res : ProbabilityTheory.stableSubMeasure (2 * β) 1 =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * β) 1 y)) := by
    rw [hst, ← withDensity_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,
        ProbabilityTheory.stableSubDensity_of_nonpos_right h2β0 h2β2 1 (le_of_not_gt hy),
        ENNReal.ofReal_zero]
  have himage : (fun y : ℝ ↦ y ^ (-β)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Real.rpow_pos_of_pos hy _, fun hx ↦ ?_⟩
    refine ⟨x ^ (-1 / β), Real.rpow_pos_of_pos hx _, ?_⟩
    dsimp only
    rw [← Real.rpow_mul hx.le, show (-1 / β) * (-β) = 1 by field_simp [hβ0.ne'], Real.rpow_one]
  have hinj : InjOn (fun y : ℝ ↦ y ^ (-β)) (Ioi (0 : ℝ)) := fun y₁ hy₁ y₂ hy₂ h ↦
    (Real.rpow_left_inj (le_of_lt hy₁) (le_of_lt hy₂) (neg_ne_zero.mpr hβ0.ne')).mp h
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ ↦ y ^ (-β)) ((-β) * y ^ (-β - 1)) (Ioi (0 : ℝ)) y :=
    fun y hy ↦ (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).hasDerivWithinAt
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun x : ℝ ↦ ENNReal.ofReal (mainardiPDFReal β x))
    measurableSet_Ioi hderiv hinj
  have hweight :
      (fun y : ℝ ↦ ENNReal.ofReal |(-β) * y ^ (-β - 1)| *
        ENNReal.ofReal (mainardiPDFReal β (y ^ (-β)))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * β) 1 y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hx0 : 0 < y ^ (-β) := Real.rpow_pos_of_pos hy0 (-β)
    have hderiv_pos : 0 < β * y ^ (-β - 1) := mul_pos hβ0 (Real.rpow_pos_of_pos hy0 _)
    have habs : |(-β) * y ^ (-β - 1)| = β * y ^ (-β - 1) := by
      rw [abs_mul, abs_neg, abs_of_pos hβ0, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hexp1 : (-β) * (1 + 1 / β) = -β - 1 := by field_simp [hβ0.ne']; ring
    have hexp2 : (-β) * (-1 / β) = 1 := by field_simp [hβ0.ne']
    have hm_eq : mainardiPDFReal β (y ^ (-β)) =
        (β * y ^ (-β - 1))⁻¹ * ProbabilityTheory.stableSubDensity (2 * β) 1 y := by
      rw [mainardiPDFReal_of_pos β hx0, mainardi_eq_mWright hβ0,
        Real.mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hx0,
        ← Real.rpow_mul hy0.le, ← Real.rpow_mul hy0.le, hexp1, hexp2, Real.rpow_one]
    rw [habs, ← ENNReal.ofReal_mul hderiv_pos.le, hm_eq, ← mul_assoc,
      mul_inv_cancel₀ hderiv_pos.ne', one_mul]
  have hmain_res :
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (mainardiPDFReal β x)) =
        mainardiMeasure β := by
    rw [mainardiMeasure_def, ← withDensity_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, mainardiPDFReal_of_nonpos β (le_of_not_gt hx),
        ENNReal.ofReal_zero]
  rw [hst_res, ← withDensity_congr_ae hweight, hmap, himage, hmain_res]

/-- Unilateral Laplace transform of `mainardiPDFReal β` (`\eqref{eq:LT-Mbeta}`): for `0 < β < 1`
and `0 ≤ s`,
`∫ x in Ioi 0, Real.exp (-s * x) * mainardiPDFReal β x = Real.mittagLeffler β 1 (-s)`. -/
theorem integral_exp_neg_mul_mainardiPDFReal {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 ≤ s) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardiPDFReal β x) =
      Real.mittagLeffler β 1 (-s) := by
  have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardiPDFReal β x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * Real.wrightSubordKernel β (1 - β) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [mainardiPDFReal_eq_wrightSubordKernel hβ0 hβ1 x]
  rw [hcongr, Real.integral_exp_neg_mul_wrightSubordKernel hβ0 hβ1 (sub_pos.mpr hβ1) hs,
    add_sub_cancel]

/-- Complete monotonicity of `s ↦ Real.mittagLeffler β 1 (-s)` on `(0, ∞)` for `0 < β ≤ 1`
(Section 2, Bernstein–Pollard theorem). -/
theorem completelyMonotoneOn_mittagLeffler_mainardi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    TauCeti.CompletelyMonotoneOn (fun s : ℝ ↦ Real.mittagLeffler β 1 (-s)) (Ioi 0) :=
  Real.completelyMonotoneOn_mittagLeffler_neg hβ0 hβ1 hβ1

/-- Integrability of `mainardiPDFReal β` on `ℝ` for `0 ≤ β < 1`. -/
theorem integrable_mainardiPDFReal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Integrable (mainardiPDFReal β) volume := by
  have hprob := isProbabilityMeasure_mainardiMeasure hβ0 hβ1
  have hlt : (∫⁻ x : ℝ, ENNReal.ofReal (mainardiPDFReal β x)) < ⊤ := by
    simpa [mainardiMeasure_def, withDensity_apply _ MeasurableSet.univ] using
      measure_lt_top (mainardiMeasure β) univ
  refine ⟨(measurable_mainardiPDFReal β).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  rwa [lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (mainardiPDFReal_nonneg hβ0 hβ1 x)]

private lemma mainardi_le_const_mul_rpow_neg_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → Real.mainardi α t ≤ C * t ^ (-α⁻¹) := by
  let M : ℝ := Real.Gamma α⁻¹ / (Real.pi * α * ProbabilityTheory.stableSubScale (2 * α) 1)
  have hM : 0 < M := by
    dsimp [M]
    have hsc := ProbabilityTheory.stableSubScale_pos (α := 2 * α) (t := 1) (by linarith)
      (by linarith) one_pos
    exact div_pos (Real.Gamma_pos_of_pos (inv_pos.mpr hα0))
      (mul_pos (mul_pos Real.pi_pos hα0) hsc)
  have h1β : 0 < 1 - α := sub_pos.mpr hα1
  have hbeta_int : IntegrableOn (Real.betaStretchKernel α (1 - α)) (Ioi (0 : ℝ)) volume := by
    have hm := (Real.hasMellin_betaStretchKernel hα0 h1β (z := 1) (by simp)).1
    have hc : IntegrableOn (fun y : ℝ ↦ (Real.betaStretchKernel α (1 - α) y : ℂ))
        (Ioi (0 : ℝ)) volume := hm.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    simpa [IntegrableOn] using Complex.reCLM.integrable_comp hc
  have hbeta_eq : (∫ y in Ioi (0 : ℝ), Real.betaStretchKernel α (1 - α) y) = Real.Gamma α := by
    apply Complex.ofReal_injective
    have hm := (Real.hasMellin_betaStretchKernel hα0 h1β (z := 1) (by simp)).2
    have hsum1 : (α : ℂ) + ((1 - α : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [mul_one, hsum1, Complex.Gamma_one, div_one, mellin] at hm
    have hint : ((∫ y in Ioi (0 : ℝ), Real.betaStretchKernel α (1 - α) y : ℝ) : ℂ) =
        ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((1 : ℂ) - 1) •
          (Real.betaStretchKernel α (1 - α) y : ℂ) :=
      (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))).symm.trans
        (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp)
    rw [hint, hm, Complex.Gamma_ofReal]
  refine ⟨M * Real.Gamma α, mul_pos hM (Real.Gamma_pos_of_pos hα0), fun t ht ↦ ?_⟩
  rw [mainardi_eq_wrightSubordKernel hα0 hα1 ht,
    Real.wrightSubordKernel_of_pos hα0 hα1 (sub_pos.mpr hα1) ht]
  have hbd : ∀ y ∈ Ioi (0 : ℝ),
      Real.stableInvKernel α (t / y) * Real.betaStretchKernel α (1 - α) y / y ≤
        (M * t ^ (-α⁻¹)) * Real.betaStretchKernel α (1 - α) y := fun y hy ↦ by
    have hy0 : 0 < y := hy
    by_cases hy_ioo : y ∈ Ioo (0 : ℝ) 1
    · rw [Real.stableInvKernel_of_pos hα0 hα1 (div_pos ht hy0)]
      have hsub : ProbabilityTheory.stableSubDensity (2 * α) 1 ((t / y) ^ (-α⁻¹)) ≤ M := by
        have h0 := ProbabilityTheory.stableSubDensity_le (α := 2 * α) (t := 1)
          (by linarith) (by linarith) one_pos ((t / y) ^ (-α⁻¹))
        rwa [show 2 * α / 2 = α by ring] at h0
      have hpow : (t / y) ^ (-α⁻¹) / y = t ^ (-α⁻¹) * y ^ (α⁻¹ - 1) := by
        rw [Real.div_rpow ht.le hy0.le, Real.rpow_neg hy0.le, div_inv_eq_mul,
          mul_div_assoc, ← Real.rpow_sub_one hy0.ne']
      have hy_le : y ^ (α⁻¹ - 1) ≤ 1 :=
        Real.rpow_le_one hy0.le hy_ioo.2.le (sub_nonneg.mpr ((one_le_inv₀ hα0).mpr hα1.le))
      calc ((t / y) ^ (-α⁻¹) * ProbabilityTheory.stableSubDensity (2 * α) 1 ((t / y) ^ (-α⁻¹))) *
              Real.betaStretchKernel α (1 - α) y / y
          = (((t / y) ^ (-α⁻¹) / y) *
              ProbabilityTheory.stableSubDensity (2 * α) 1 ((t / y) ^ (-α⁻¹))) *
              Real.betaStretchKernel α (1 - α) y := by ring
        _ ≤ ((t ^ (-α⁻¹) * 1) * M) * Real.betaStretchKernel α (1 - α) y := by
            rw [hpow]
            refine mul_le_mul_of_nonneg_right ?_ (Real.betaStretchKernel_nonneg _ _ _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hy_le (Real.rpow_nonneg ht.le _)) hsub
              (ProbabilityTheory.stableSubDensity_nonneg _ _ _) (by positivity)
        _ = (M * t ^ (-α⁻¹)) * Real.betaStretchKernel α (1 - α) y := by ring
    · rw [Real.betaStretchKernel_of_notMem_Ioo α (1 - α) hy_ioo]; simp
  have hmeas_y : Measurable fun y : ℝ ↦
      Real.stableInvKernel α (t / y) * Real.betaStretchKernel α (1 - α) y / y :=
    ((Real.measurable_stableInvKernel α).comp (measurable_const.div measurable_id)).mul
      (Real.measurable_betaStretchKernel α (1 - α)) |>.div measurable_id
  calc (∫ y in Ioi (0 : ℝ),
          Real.stableInvKernel α (t / y) * Real.betaStretchKernel α (1 - α) y / y)
      ≤ ∫ y in Ioi (0 : ℝ), (M * t ^ (-α⁻¹)) * Real.betaStretchKernel α (1 - α) y :=
        setIntegral_mono_on
          ((hbeta_int.const_mul (M * t ^ (-α⁻¹))).mono' hmeas_y.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.stableInvKernel_nonneg _ _)
                (Real.betaStretchKernel_nonneg _ _ _)) hy.le)]
              exact hbd y hy))
          (hbeta_int.const_mul _) measurableSet_Ioi hbd
    _ = (M * t ^ (-α⁻¹)) * ∫ y in Ioi (0 : ℝ), Real.betaStretchKernel α (1 - α) y :=
        integral_const_mul _ _
    _ = M * Real.Gamma α * t ^ (-α⁻¹) := by rw [hbeta_eq]; ring

/-- **Subordination formula for the Mainardi $M$-Wright function**: for `0 < α < 1`, `0 < β < 1`,
and `0 < x`,
`Real.mainardi (α * β) x =`
`∫ s in Ioi 0, s ^ (-α) * Real.mainardi α (x / s ^ α) * Real.mainardi β s`. -/
theorem mainardi_subordination {α β x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    Real.mainardi (α * β) x =
      ∫ s in Ioi (0 : ℝ), s ^ (-α) * Real.mainardi α (x / s ^ α) * Real.mainardi β s := by
  have hαβ0 : 0 < α * β := mul_pos hα0 hβ0
  have hαβ1 : α * β < 1 := by nlinarith
  let F : ℝ → ℝ := fun u ↦ if 0 < u then
    ∫ s in Ioi (0 : ℝ), s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s else 0
  have hF_eq_rhs : F x =
      ∫ s in Ioi (0 : ℝ), s ^ (-α) * Real.mainardi α (x / s ^ α) * Real.mainardi β s := by
    simp only [F, hx, ↓reduceIte]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    rw [mainardiPDFReal_of_pos α (div_pos hx (Real.rpow_pos_of_pos hs0 α)),
      mainardiPDFReal_of_pos β hs0]
  rw [← hF_eq_rhs]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hF_meas : Measurable F := by
    have hj : Measurable (fun p : ℝ × ℝ ↦
        p.2 ^ (-α) * mainardiPDFReal α (p.1 / p.2 ^ α) * mainardiPDFReal β p.2) := by fun_prop
    have hi : Measurable (fun u : ℝ ↦
        ∫ s in Ioi (0 : ℝ), s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s) :=
      hj.stronglyMeasurable.integral_prod_right'.measurable
    have heq : F = (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦
        ∫ s in Ioi (0 : ℝ), s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s) := by
      ext u; by_cases hu : 0 < u <;> simp [F, hu]
    rw [heq]; exact hi.indicator measurableSet_Ioi
  have hinner_mellin : ∀ (z : ℂ) (s : ℝ), 0 < z.re → 0 < s →
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (mainardiPDFReal α (u / s ^ α) : ℂ)) =
        (s : ℂ) ^ ((α : ℂ) * z) * (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) :=
    fun z s hz hs ↦ by
      let c : ℝ := s ^ α
      have hc : 0 < c := Real.rpow_pos_of_pos hs α
      have hscale := MeasureTheory.integral_comp_mul_right_Ioi
        (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) * (mainardiPDFReal α (u / c) : ℂ)) 0 hc
      have hcongr : (∫ t in Ioi (0 : ℝ),
          ((t * c : ℝ) : ℂ) ^ (z - 1) * (mainardiPDFReal α ((t * c) / c) : ℂ)) =
          (c : ℂ) ^ (z - 1) * mellin (fun t : ℝ ↦ (mainardiPDFReal α t : ℂ)) z := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := ht
        rw [mul_div_cancel_right₀ t hc.ne', Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg ht0.le hc.le, smul_eq_mul]
        ring
      rw [hcongr, mellin_mainardiPDFReal hα0 hα1 hz, zero_mul] at hscale
      have hpow_c : (c : ℂ) * ((c : ℂ) ^ (z - 1)) = (s : ℂ) ^ ((α : ℂ) * z) := by
        have h1 : (c : ℂ) * ((c : ℂ) ^ (z - 1)) = (c : ℂ) ^ z := by
          conv_lhs => lhs; rw [← Complex.cpow_one (c : ℂ)]
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne'), add_sub_cancel]
        rw [h1]
        dsimp [c]
        exact (Complex.cpow_mul_ofReal_nonneg hs.le α z).symm
      calc (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (mainardiPDFReal α (u / s ^ α) : ℂ))
          = (c : ℂ) * ((c : ℂ) ^ (z - 1) *
              (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1))) := by
            rw [hscale, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        _ = ((c : ℂ) * (c : ℂ) ^ (z - 1)) *
              (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) := by ring
        _ = (s : ℂ) ^ ((α : ℂ) * z) *
              (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) := by rw [hpow_c]
  have hjoint_int : ∀ y : ℝ,
      Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (((1 : ℝ) + y * Complex.I) - 1) *
        ((p.2 ^ (-α) * mainardiPDFReal α (p.1 / p.2 ^ α) * mainardiPDFReal β p.2 : ℝ) : ℂ))
        (μ.prod μ) := fun y ↦ by
    let z : ℂ := (1 : ℝ) + y * Complex.I
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (z - 1) *
        ((p.2 ^ (-α) * mainardiPDFReal α (p.1 / p.2 ^ α) * mainardiPDFReal β p.2 : ℝ) : ℂ))
        (μ.prod μ) := by fun_prop
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have hinner_lint : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ u : ℝ, ‖(u : ℂ) ^ (z - 1) *
            ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s : ℝ) : ℂ)‖ₑ ∂μ) =
          ENNReal.ofReal (mainardiPDFReal β s) := fun s hs ↦ by
      have hs0 : 0 < s := hs
      have hcongr : ∀ u ∈ Ioi (0 : ℝ),
          ‖(u : ℂ) ^ (z - 1) *
            ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (s ^ (-α) * mainardiPDFReal β s * mainardiPDFReal α (u / s ^ α)) :=
        fun u hu ↦ by
          have hu0 : 0 < u := hu
          have hr_nn : 0 ≤ s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
              (mainardiPDFReal_nonneg hα0.le hα1 _)) (mainardiPDFReal_nonneg hβ0.le hβ1 _)
          have hnorm_eq : ‖(u : ℂ) ^ (z - 1) *
              ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s : ℝ) : ℂ)‖ =
              s ^ (-α) * mainardiPDFReal β s * mainardiPDFReal α (u / s ^ α) := by
            have hz_re : (z - 1).re = 0 := by simp [z]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hz_re, Real.rpow_zero,
              one_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
            ring
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), hnorm_eq]
      change (∫⁻ u in Ioi (0 : ℝ), _) = _
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
      have hconst_nn : 0 ≤ s ^ (-α) * mainardiPDFReal β s :=
        mul_nonneg (Real.rpow_nonneg hs0.le _) (mainardiPDFReal_nonneg hβ0.le hβ1 s)
      have hprod_eq : (fun u : ℝ ↦
            ENNReal.ofReal (s ^ (-α) * mainardiPDFReal β s * mainardiPDFReal α (u / s ^ α))) =
          fun u : ℝ ↦ ENNReal.ofReal (s ^ (-α) * mainardiPDFReal β s) *
            ENNReal.ofReal (mainardiPDFReal α (u / s ^ α)) :=
        funext fun u ↦ ENNReal.ofReal_mul hconst_nn
      have hm_u : Measurable fun u : ℝ ↦ ENNReal.ofReal (mainardiPDFReal α (u / s ^ α)) := by
        fun_prop
      rw [hprod_eq, lintegral_const_mul _ hm_u]
      have hscale_u : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (mainardiPDFReal α (u / s ^ α))) =
          ENNReal.ofReal (s ^ α) * 1 := by
        have hint_u : IntegrableOn (fun u : ℝ ↦ mainardiPDFReal α (u / s ^ α))
            (Ioi (0 : ℝ)) volume :=
          ((integrable_mainardiPDFReal hα0.le hα1).comp_div
            (Real.rpow_pos_of_pos hs0 α).ne').integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal hint_u
          (.of_forall fun _ ↦ mainardiPDFReal_nonneg hα0.le hα1 _)]
        have hsc := MeasureTheory.integral_comp_mul_right_Ioi
          (fun u : ℝ ↦ mainardiPDFReal α (u / s ^ α)) 0 (Real.rpow_pos_of_pos hs0 α)
        have hcongr_u : (∫ t in Ioi (0 : ℝ), mainardiPDFReal α ((t * s ^ α) / s ^ α)) =
            ∫ t in Ioi (0 : ℝ), mainardiPDFReal α t :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [mul_div_cancel_right₀ t (Real.rpow_pos_of_pos hs0 α).ne']
        rw [hcongr_u, integral_mainardiPDFReal hα0.le hα1, zero_mul] at hsc
        have hint_eq : (∫ x in Ioi (0 : ℝ), mainardiPDFReal α (x / s ^ α)) = s ^ α := by
          rw [smul_eq_mul, inv_mul_eq_div, eq_div_iff (Real.rpow_pos_of_pos hs0 α).ne',
            one_mul] at hsc
          exact hsc.symm
        rw [hint_eq, mul_one]
      rw [hscale_u, mul_one, ← ENNReal.ofReal_mul hconst_nn,
        show s ^ (-α) * mainardiPDFReal β s * s ^ α =
          (s ^ (-α) * s ^ α) * mainardiPDFReal β s by ring,
        ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, one_mul]
    dsimp only
    change (∫⁻ s : ℝ, ∫⁻ u : ℝ, _ ∂μ ∂μ) < ⊤
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_lint,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_mainardiPDFReal hβ0.le hβ1).integrableOn
        (.of_forall fun _ ↦ mainardiPDFReal_nonneg hβ0.le hβ1 _),
      integral_mainardiPDFReal hβ0.le hβ1, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hF_conv : MellinConvergent (fun u : ℝ ↦ (F u : ℂ)) (1 : ℝ) := by
    have h0 := (hjoint_int 0).integral_prod_left
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, sub_self,
      Complex.cpow_zero, one_mul] at h0
    have hcongr : (fun u : ℝ ↦ (u : ℂ) ^ ((1 : ℂ) - 1) • (F u : ℂ)) =
        fun u : ℝ ↦ ∫ s : ℝ, ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
          mainardiPDFReal β s : ℝ) : ℂ) ∂μ := by
      ext u; simp only [sub_self, Complex.cpow_zero, one_smul]
      by_cases hu : 0 < u
      · simp only [F, hu, ↓reduceIte]
        exact (integral_ofReal (μ := μ)).symm
      · simp only [F, hu, ↓reduceIte, Complex.ofReal_zero]
        refine (setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_).symm
        have hs0 : 0 < s := hs
        rw [mainardiPDFReal_of_nonpos α (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hu)
          (Real.rpow_nonneg hs0.le α)), mul_zero, zero_mul, Complex.ofReal_zero]
    rw [MellinConvergent]; dsimp only [IntegrableOn]
    change Integrable (fun u : ℝ ↦ (u : ℂ) ^ ((1 : ℂ) - 1) • (F u : ℂ)) μ
    rw [hcongr]; exact h0
  have hvert : ∀ y : ℝ, mellin (fun u : ℝ ↦ (F u : ℂ)) ((1 : ℝ) + y * Complex.I) =
      mellin (fun u : ℝ ↦ (mainardiPDFReal (α * β) u : ℂ)) ((1 : ℝ) + y * Complex.I) := fun y ↦ by
    let z : ℂ := (1 : ℝ) + y * Complex.I
    have hz : 0 < z.re := by simp [z]
    have hF_lhs : mellin (fun u : ℝ ↦ (F u : ℂ)) z =
        ∫ u : ℝ, ∫ s : ℝ, (u : ℂ) ^ (z - 1) * ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
          mainardiPDFReal β s : ℝ) : ℂ) ∂μ ∂μ := by
      rw [mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      simp only [F, hu0, ↓reduceIte, smul_eq_mul]
      have hof : ((∫ s : ℝ, s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
            mainardiPDFReal β s ∂μ : ℝ) : ℂ) =
          ∫ s : ℝ, ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
            mainardiPDFReal β s : ℝ) : ℂ) ∂μ := (integral_ofReal (μ := μ)).symm
      rw [hof, ← integral_const_mul]
    rw [hF_lhs, integral_integral_swap (hjoint_int y)]
    have hinner_eq : ∀ s ∈ Ioi (0 : ℝ),
        (∫ u : ℝ, (u : ℂ) ^ (z - 1) * ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
          mainardiPDFReal β s : ℝ) : ℂ) ∂μ) =
        (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) *
          ((s : ℂ) ^ ((α : ℂ) * (z - 1)) * (mainardiPDFReal β s : ℂ)) := fun s hs ↦ by
      have hs0 : 0 < s := hs
      have hrew : (∫ u : ℝ, (u : ℂ) ^ (z - 1) * ((s ^ (-α) * mainardiPDFReal α (u / s ^ α) *
            mainardiPDFReal β s : ℝ) : ℂ) ∂μ) =
          (((s ^ (-α) : ℝ) : ℂ) * (mainardiPDFReal β s : ℂ)) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (mainardiPDFReal α (u / s ^ α) : ℂ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        push_cast; ring
      rw [hrew, hinner_mellin z s hz hs0]
      have hpow_s : ((s ^ (-α) : ℝ) : ℂ) * (s : ℂ) ^ ((α : ℂ) * z) =
          (s : ℂ) ^ ((α : ℂ) * (z - 1)) := by
        rw [Complex.ofReal_cpow hs0.le, ← Complex.cpow_add _ _
          (Complex.ofReal_ne_zero.mpr hs0.ne')]
        congr 1; push_cast; ring
      calc (((s ^ (-α) : ℝ) : ℂ) * (mainardiPDFReal β s : ℂ)) *
              ((s : ℂ) ^ ((α : ℂ) * z) *
                (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)))
          = (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) *
              ((((s ^ (-α) : ℝ) : ℂ) * (s : ℂ) ^ ((α : ℂ) * z)) * (mainardiPDFReal β s : ℂ)) := by
            ring
        _ = (Complex.Gamma z / Complex.Gamma ((α : ℂ) * (z - 1) + 1)) *
              ((s : ℂ) ^ ((α : ℂ) * (z - 1)) * (mainardiPDFReal β s : ℂ)) := by rw [hpow_s]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq, integral_const_mul]
    have hw_re : 0 < ((α : ℂ) * (z - 1) + 1).re := by simp [z]
    have hm_β : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ((α : ℂ) * (z - 1)) * (mainardiPDFReal β s : ℂ)) =
        mellin (fun s : ℝ ↦ (mainardiPDFReal β s : ℂ)) ((α : ℂ) * (z - 1) + 1) := by
      rw [mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [smul_eq_mul]
    rw [hm_β, mellin_mainardiPDFReal hβ0 hβ1 hw_re, mellin_mainardiPDFReal hαβ0 hαβ1 hz]
    have hΓ_ne : Complex.Gamma ((α : ℂ) * (z - 1) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hw_re
    rw [show (β : ℂ) * (((α : ℂ) * (z - 1) + 1) - 1) + 1 =
      (((α * β : ℝ) : ℂ) * (z - 1) + 1) by push_cast; ring]
    field_simp [hΓ_ne]
  have hae_c := MeasureTheory.ae_eq_of_mellin_vertical_eq hF_conv
    (by simpa using (hasMellin_mainardiPDFReal hαβ0 hαβ1 (z := 1) (by simp)).1) hvert
  have hae_r : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] Real.mainardi (α * β) := by
    filter_upwards [hae_c, ae_restrict_mem measurableSet_Ioi] with u hu hu0
    have h1 := Complex.ofReal_injective hu
    rwa [mainardiPDFReal_of_pos (α * β) hu0] at h1
  have hF_cont : ContinuousOn F (Ioi (0 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := mainardi_le_const_mul_rpow_neg_inv hα0 hα1
    refine continuousOn_of_forall_continuousAt fun x₀ hx₀ ↦ ?_
    have hx₀_pos : 0 < x₀ := hx₀
    have hball : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨M_cc, hM_cc⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := Real.mainardi α) (s := Icc (0 : ℝ) (2 * x₀)) (Real.continuous_mainardi hα1).continuousOn
    have hcongr : F =ᶠ[𝓝 x₀] fun u : ℝ ↦
        ∫ s in Ioi (0 : ℝ), s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s := by
      filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with u hu
      have hu0 : 0 < u := hu
      simp [F, hu0]
    refine ContinuousAt.congr ?_ hcongr.symm
    let K_bd : ℝ := max (C * (x₀ / 2) ^ (-α⁻¹)) |M_cc|
    refine continuousAt_of_dominated
      (bound := fun s : ℝ ↦ K_bd * mainardiPDFReal β s) ?_ ?_
      ((integrable_mainardiPDFReal hβ0.le hβ1).integrableOn.const_mul K_bd) ?_
    · filter_upwards [hball] with u _
      exact (by fun_prop : Measurable fun s : ℝ ↦
        s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s).aestronglyMeasurable
    · filter_upwards [hball] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hu0 : 0 < u := lt_trans (half_pos hx₀_pos) hu.1
      have harg_pos : 0 < u / s ^ α := div_pos hu0 (Real.rpow_pos_of_pos hs0 α)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
        (mainardiPDFReal_nonneg hα0.le hα1 _)) (mainardiPDFReal_nonneg hβ0.le hβ1 s)),
        mainardiPDFReal_of_pos α harg_pos]
      refine mul_le_mul_of_nonneg_right ?_ (mainardiPDFReal_nonneg hβ0.le hβ1 s)
      rcases le_or_gt s 1 with hs1 | hs1
      · have hM_le : Real.mainardi α (u / s ^ α) ≤ C * (u / s ^ α) ^ (-α⁻¹) := hC _ harg_pos
        have hpow_eq : s ^ (-α) * (u / s ^ α) ^ (-α⁻¹) = u ^ (-α⁻¹) * s ^ (1 - α) := by
          rw [Real.div_rpow hu0.le (Real.rpow_nonneg hs0.le α), ← Real.rpow_mul hs0.le,
            mul_neg, mul_inv_cancel₀ hα0.ne', Real.rpow_neg_one, div_inv_eq_mul, mul_left_comm]
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs0]; congr 1; ring
        have hu_le : u ^ (-α⁻¹) ≤ (x₀ / 2) ^ (-α⁻¹) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hx₀_pos) hu.1.le
            (neg_nonpos.mpr (inv_nonneg.mpr hα0.le))
        have hs_le : s ^ (1 - α) ≤ 1 :=
          Real.rpow_le_one hs0.le hs1 (sub_nonneg.mpr hα1.le)
        calc s ^ (-α) * Real.mainardi α (u / s ^ α)
            ≤ s ^ (-α) * (C * (u / s ^ α) ^ (-α⁻¹)) :=
              mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hs0.le _)
          _ = C * (u ^ (-α⁻¹) * s ^ (1 - α)) := by rw [← mul_left_comm, hpow_eq]
          _ ≤ C * ((x₀ / 2) ^ (-α⁻¹) * 1) := by gcongr
          _ ≤ K_bd := by rw [mul_one]; exact le_max_left _ _
      · have hsα_ge1 : 1 ≤ s ^ α := Real.one_le_rpow hs1.le hα0.le
        have hmem : u / s ^ α ∈ Icc (0 : ℝ) (2 * x₀) :=
          ⟨harg_pos.le, (div_le_self hu0.le hsα_ge1).trans hu.2.le⟩
        have hM_le : Real.mainardi α (u / s ^ α) ≤ |M_cc| :=
          (le_abs_self _).trans ((hM_cc _ hmem).trans (le_abs_self M_cc))
        have hs_neg_le : s ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs1.le (neg_nonpos.mpr hα0.le)
        calc s ^ (-α) * Real.mainardi α (u / s ^ α)
            ≤ 1 * |M_cc| :=
              mul_le_mul hs_neg_le hM_le (mainardiPDFReal_nonneg hα0.le hα1 _ |>.trans_eq
                (mainardiPDFReal_of_pos α harg_pos)) zero_le_one
          _ ≤ K_bd := by rw [one_mul]; exact le_max_right _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have hcongr_s : (fun u : ℝ ↦
          s ^ (-α) * mainardiPDFReal α (u / s ^ α) * mainardiPDFReal β s) =ᶠ[𝓝 x₀]
          fun u : ℝ ↦ s ^ (-α) * Real.mainardi α (u / s ^ α) * mainardiPDFReal β s := by
        filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with u hu
        rw [mainardiPDFReal_of_pos α (div_pos hu (Real.rpow_pos_of_pos hs0 α))]
      refine ContinuousAt.congr ?_ hcongr_s.symm
      exact ((continuousAt_const.mul ((Real.continuous_mainardi hα1).continuousAt.comp
        (continuousAt_id.div_const _))).mul continuousAt_const)
  exact (eqOn_Ioi_of_continuousOn_of_ae_eq hF_cont
    (Real.continuous_mainardi hαβ1).continuousOn hae_r hx).symm

private lemma abs_inv_Gamma_one_sub_le_Gamma_add_one {u : ℝ} (hu : 0 ≤ u) :
    |(Real.Gamma (1 - u))⁻¹| ≤ Real.Gamma (u + 1) := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp
  · have hrefl := Real.Gamma_mul_Gamma_one_sub u
    have hGu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu0
    have hsin_eq : Real.sin (Real.pi * u) / Real.pi * Real.Gamma u = (Real.Gamma (1 - u))⁻¹ := by
      by_cases hsin : Real.sin (Real.pi * u) = 0
      · rw [hsin] at hrefl
        have hG1 : Real.Gamma (1 - u) = 0 := by
          have : Real.Gamma u * Real.Gamma (1 - u) = 0 := by simpa using hrefl
          exact (mul_eq_zero.mp this).resolve_left hGu.ne'
        rw [hG1, inv_zero, hsin, zero_div, zero_mul]
      · rw [eq_div_iff hsin] at hrefl
        have hG1 : Real.Gamma (1 - u) ≠ 0 := fun h0 ↦ by
          simp [h0] at hrefl
          exact Real.pi_ne_zero hrefl.symm
        field_simp [hG1, Real.pi_ne_zero]
        linear_combination hrefl
    rw [← hsin_eq, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hGu]
    have hsin_le : |Real.sin (Real.pi * u)| / Real.pi ≤ u := by
      rw [div_le_iff₀ Real.pi_pos]
      exact (Real.abs_sin_le_abs (x := Real.pi * u)).trans_eq
        ((abs_of_pos (mul_pos Real.pi_pos hu0)).trans (mul_comm Real.pi u))
    calc |Real.sin (Real.pi * u)| / Real.pi * Real.Gamma u
        ≤ u * Real.Gamma u := mul_le_mul_of_nonneg_right hsin_le hGu.le
      _ = Real.Gamma (u + 1) := (Real.Gamma_add_one hu0.ne').symm

private lemma gamma_le_factorial_of_mem_Icc {w : ℝ} {k : ℕ} (hw1 : 1 ≤ w)
    (hwk : w ≤ ((k + 1 : ℕ) : ℝ)) : Real.Gamma w ≤ (k ! : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hw_eq : w = 1 := by simp at hwk; linarith
    simp [hw_eq]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let b : ℝ := (w - 1) / (k : ℝ)
    let a : ℝ := 1 - b
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hk_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hk_pos]; push_cast at hwk; linarith
    have ha0 : 0 ≤ a := sub_nonneg.mpr hb1
    have hab : a + b = 1 := sub_add_cancel 1 b
    have hw_comb : a * 1 + b * ((k + 1 : ℕ) : ℝ) = w := by
      dsimp [a, b]; push_cast; field_simp [hk_pos.ne']; ring
    have hconv := Real.convexOn_Gamma.2 (x := 1) (y := ((k + 1 : ℕ) : ℝ))
      (by simp only [mem_Ioi]; positivity)
      (by simp only [mem_Ioi]; positivity) ha0 hb0 hab
    simp only [smul_eq_mul] at hconv
    rw [hw_comb, Real.Gamma_one, Nat.cast_add, Nat.cast_one,
      Real.Gamma_nat_eq_factorial] at hconv
    have hfac1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    nlinarith

private def halfFac (n : ℕ) : ℕ := (n / 2 + 1)!

private lemma halfFac_two_mul (k : ℕ) : halfFac (2 * k) = (k + 1) * k ! := by
  dsimp [halfFac]
  rw [show 2 * k / 2 + 1 = k + 1 by omega, Nat.factorial_succ]

private lemma halfFac_two_mul_add_one (k : ℕ) : halfFac (2 * k + 1) = (k + 1) * k ! := by
  dsimp [halfFac]
  rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega, Nat.factorial_succ]

private lemma sum_range_two_mul_split (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), f n =
      (∑ k ∈ Finset.range M, f (2 * k)) + ∑ k ∈ Finset.range M, f (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma summable_pow_mul_halfFac_div_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n * ((halfFac n : ℝ) / (n ! : ℝ)) := by
  have heven_nat : ∀ k : ℕ, (k + 1) * (k ! * k !) ≤ 2 * (2 * k)! := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hstep1 : 2 * (2 * (m + 1))! = 2 * (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      have hstep2 : (m + 1 + 1) * ((m + 1)! * (m + 1)!) =
          (m + 2) * (m + 1) * ((m + 1) * (m ! * m !)) := by
        rw [Nat.factorial_succ]; ring
      rw [hstep1, hstep2]
      have hcoeff : (m + 2) * (m + 1) ≤ (2 * m + 2) * (2 * m + 1) := by nlinarith
      calc (m + 2) * (m + 1) * ((m + 1) * (m ! * m !))
          ≤ (2 * m + 2) * (2 * m + 1) * (2 * (2 * m)!) := Nat.mul_le_mul hcoeff ih
        _ = 2 * (2 * m + 2) * (2 * m + 1) * (2 * m)! := by ring
  have heven : Summable fun k : ℕ ↦ R ^ (2 * k) * ((halfFac (2 * k) : ℝ) / ((2 * k)! : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((NormedSpace.expSeries_div_summable (R ^ 2)).mul_left 2)
    rw [halfFac_two_mul, Nat.cast_mul, pow_mul]
    have hrat : (((k + 1 : ℕ) : ℝ) * (k ! : ℝ)) / ((2 * k)! : ℝ) ≤ 2 / (k ! : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
      exact_mod_cast heven_nat k
    calc (R ^ 2) ^ k * (((k + 1 : ℕ) : ℝ) * (k ! : ℝ) / ((2 * k)! : ℝ))
        ≤ (R ^ 2) ^ k * (2 / (k ! : ℝ)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 2 * ((R ^ 2) ^ k / (k ! : ℝ)) := by ring
  have hodd : Summable fun k : ℕ ↦
      R ^ (2 * k + 1) * ((halfFac (2 * k + 1) : ℝ) / ((2 * k + 1)! : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((NormedSpace.expSeries_div_summable (R ^ 2)).mul_left (2 * R))
    rw [halfFac_two_mul_add_one, Nat.cast_mul, pow_succ, pow_mul, Nat.factorial_succ (2 * k),
      Nat.cast_mul]
    have hnat : (k + 1) * (k ! * k !) ≤ 2 * ((2 * k + 1) * (2 * k)!) :=
      (heven_nat k).trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega)))
    have hrat : (((k + 1 : ℕ) : ℝ) * (k ! : ℝ)) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k)! : ℝ)) ≤
        2 / (k ! : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
      exact_mod_cast hnat
    calc (R ^ 2) ^ k * R *
            (((k + 1 : ℕ) : ℝ) * (k ! : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k)! : ℝ)))
        ≤ (R ^ 2) ^ k * R * (2 / (k ! : ℝ)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 2 * R * ((R ^ 2) ^ k / (k ! : ℝ)) := by ring
  let f : ℕ → ℝ := fun n ↦ R ^ n * ((halfFac n : ℝ) / (n ! : ℝ))
  change Summable f
  refine summable_of_sum_le (fun _ ↦ by positivity) (c := (∑' k : ℕ, f (2 * k)) +
    ∑' k : ℕ, f (2 * k + 1)) fun u ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range u
  have hsub : u ⊆ Finset.range (2 * M) := hM.trans (Finset.range_mono (by omega))
  calc ∑ n ∈ u, f n ≤ ∑ n ∈ Finset.range (2 * M), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ k ∈ Finset.range M, f (2 * k)) + ∑ k ∈ Finset.range M, f (2 * k + 1) :=
        sum_range_two_mul_split f M
    _ ≤ (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) :=
        add_le_add (heven.sum_le_tsum _ fun _ _ ↦ by positivity)
          (hodd.sum_le_tsum _ fun _ _ ↦ by positivity)

private lemma exists_mainardi_bound_Icc {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ) R, |Real.mainardi β x| ≤ M := by
  let g : ℕ → ℝ := fun n ↦ R ^ n * ((halfFac n : ℝ) / (n ! : ℝ))
  have hg_sum : Summable g := summable_pow_mul_halfFac_div_factorial hR.le
  have hg_tsum_nn : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg fun _ ↦ by positivity
  refine ⟨(∑' n : ℕ, g n) + 1, by linarith, fun β hβ x hx ↦ ?_⟩
  have hβ_lt : -1 < -β := by linarith [hβ.2]
  have hs := Real.hasSum_wright hβ_lt (1 - β) (-x)
  rw [Real.mainardi_def, ← hs.tsum_eq]
  have hterm_le : ∀ n : ℕ,
      |(-x) ^ n / ((n ! : ℝ) * Real.Gamma (-β * (n : ℝ) + (1 - β)))| ≤ g n := fun n ↦ by
    have hu_nn : 0 ≤ β * ((n : ℝ) + 1) := mul_nonneg hβ.1 (by positivity)
    have harg_eq : -β * (n : ℝ) + (1 - β) = 1 - β * ((n : ℝ) + 1) := by ring
    rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1, abs_mul, Nat.abs_cast, harg_eq,
      div_eq_mul_inv, mul_inv]
    have hG_inv := abs_inv_Gamma_one_sub_le_Gamma_add_one hu_nn
    rw [abs_inv] at hG_inv
    have hG_mono : Real.Gamma (β * ((n : ℝ) + 1) + 1) ≤ (halfFac n : ℝ) := by
      have h1 : (1 : ℝ) ≤ β * ((n : ℝ) + 1) + 1 := by linarith
      have h2 : β * ((n : ℝ) + 1) + 1 ≤ (((n / 2 + 1) + 1 : ℕ) : ℝ) := by
        have hn_le : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
          exact_mod_cast (by omega : n + 1 ≤ 2 * (n / 2 + 1))
        have hmul : β * ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hβ.2 (by positivity)
        push_cast; linarith
      exact gamma_le_factorial_of_mem_Icc h1 h2
    calc x ^ n * (((n ! : ℝ))⁻¹ * |Real.Gamma (1 - β * ((n : ℝ) + 1))|⁻¹)
        ≤ R ^ n * (((n ! : ℝ))⁻¹ * (halfFac n : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 n)
            (mul_le_mul_of_nonneg_left (hG_inv.trans hG_mono) (by positivity))
            (by positivity) (by positivity)
      _ = g n := by dsimp [g]; ring
  have hsum_abs : Summable fun n : ℕ ↦
      |(-x) ^ n / ((n ! : ℝ) * Real.Gamma (-β * (n : ℝ) + (1 - β)))| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hg_sum
  calc |∑' n : ℕ, (-x) ^ n / ((n ! : ℝ) * Real.Gamma (-β * (n : ℝ) + (1 - β)))|
      ≤ ∑' n : ℕ, |(-x) ^ n / ((n ! : ℝ) * Real.Gamma (-β * (n : ℝ) + (1 - β)))| :=
        (norm_tsum_le_tsum_norm hsum_abs).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
    _ ≤ ∑' n : ℕ, g n := hsum_abs.tsum_le_tsum hterm_le hg_sum
    _ ≤ (∑' n : ℕ, g n) + 1 := by linarith

/-- Complex Mellin transform of `exponentialPDFReal 1` on `0 < z.re`:
`HasMellin (fun x ↦ (exponentialPDFReal 1 x : ℂ)) z (Complex.Gamma z)`. -/
theorem hasMellin_exponentialPDFReal_one {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (exponentialPDFReal 1 x : ℂ)) z (Complex.Gamma z) := by
  have hconv : MellinConvergent (fun x : ℝ ↦ (exponentialPDFReal 1 x : ℂ)) z := by
    refine (Complex.GammaIntegral_convergent hz).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp [exponentialPDFReal, gammaPDFReal, hx0.le, smul_eq_mul, mul_comm]
  refine ⟨hconv, ?_⟩
  rw [Complex.Gamma_eq_integral hz, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  simp [exponentialPDFReal, gammaPDFReal, hx0.le, smul_eq_mul, mul_comm]

/-- Mellin transform value of `exponentialPDFReal 1` on `0 < z.re`:
`mellin (fun x ↦ (exponentialPDFReal 1 x : ℂ)) z = Complex.Gamma z`. -/
theorem mellin_exponentialPDFReal_one {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (exponentialPDFReal 1 x : ℂ)) z = Complex.Gamma z :=
  (hasMellin_exponentialPDFReal_one hz).2

/-- Unit probability normalization `∫ x in Ioi 0, exponentialPDFReal 1 x = 1`. -/
theorem integral_exponentialPDFReal_one :
    (∫ x in Ioi (0 : ℝ), exponentialPDFReal 1 x) = 1 := by
  apply Complex.ofReal_injective
  have hm := mellin_exponentialPDFReal_one (z := 1) (by simp)
  rw [Complex.Gamma_one, mellin] at hm
  have hint : (((∫ x in Ioi (0 : ℝ), exponentialPDFReal 1 x) : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) • (exponentialPDFReal 1 x : ℂ) :=
    (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp)
  rw [hint, hm, Complex.ofReal_one]

/-- Strip Mellin integrability of `exponentialPDFReal 1` on `{z : ℂ | 0 < z.re ∧ z.re < b}`. -/
theorem isMellinStripIntegrable_exponentialPDFReal_one (b : ℝ) :
    IsMellinStripIntegrable 0 b (exponentialPDFReal 1) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]
  intro z haz _
  exact (hasMellin_exponentialPDFReal_one haz).1

private lemma integrableOn_Ioi_exponentialPDFReal_one :
    IntegrableOn (exponentialPDFReal 1) (Ioi (0 : ℝ)) volume := by
  have hc : IntegrableOn (fun x : ℝ ↦ (exponentialPDFReal 1 x : ℂ)) (Ioi (0 : ℝ)) volume := by
    refine ((hasMellin_exponentialPDFReal_one (z := 1) (by simp)).1).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  simpa [IntegrableOn] using Complex.reCLM.integrable_comp hc

private lemma one_div_twelve_le_gamma_add_one {β : ℝ} (hβ0 : 0 < β) (hβ12 : β < 1 / 2) :
    (1 / 12 : ℝ) ≤ Real.Gamma (β + 1) := by
  have hpos_Γ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hstep := Real.Gamma_add_one (by linarith : β + 1 ≠ 0)
  have hG2_ge : (1 / 8 : ℝ) ≤ Real.Gamma (β + 2) := by
    have hint_y : Real.Gamma (β + 2) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (β + 1) := by
      rw [Real.Gamma_eq_integral (by linarith)]; ring_nf
    have hre : 0 < (((β + 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (β + 1)) (Ioi (0 : ℝ)) volume := by
      have hc : IntegrableOn (fun t : ℝ ↦ ((Real.exp (-t) * t ^ (β + 1) : ℝ) : ℂ))
          (Ioi (0 : ℝ)) volume := by
        refine (Complex.GammaIntegral_convergent hre).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
        have ht0 : 0 < t := ht
        dsimp only
        rw [show ((β + 2 : ℝ) : ℂ) - 1 = ((β + 1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul]
      have h1 := Complex.reCLM.integrable_comp hc
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
      exact h1
    have hint_e : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
      have hc : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (Ioi (0 : ℝ)) volume := by
        refine (Complex.GammaIntegral_convergent (s := 1) (by simp)).congr_fun (fun t _ ↦ ?_)
          measurableSet_Ioi
        simp [Complex.ofReal_exp]
      have h1 := Complex.reCLM.integrable_comp hc
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
      exact h1
    have hioi_half : (1 / 2 : ℝ) ≤ ∫ t in Ioi (1 / 2 : ℝ), Real.exp (-t) := by
      have hsp : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) =
          (∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ), Real.exp (-t)) +
            ∫ t in Ioi (1 / 2 : ℝ), Real.exp (-t) := by
        rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_e.mono_set Ioc_subset_Ioi_self)
            (hint_e.mono_set (Ioi_subset_Ioi (by norm_num)))]
      have hioc_le : (∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ), Real.exp (-t)) ≤ 1 / 2 := by
        calc (∫ t in Ioc (0 : ℝ) (1 / 2 : ℝ), Real.exp (-t))
            ≤ ∫ _ in Ioc (0 : ℝ) (1 / 2 : ℝ), (1 : ℝ) :=
              setIntegral_mono_on (hint_e.mono_set Ioc_subset_Ioi_self)
                (integrableOn_const (by simp)) measurableSet_Ioc
                fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith [ht.1])
          _ = 1 / 2 := by simp
      rw [integral_exp_neg_Ioi_zero] at hsp
      linarith
    have hsub : (1 / 4 : ℝ) * (∫ t in Ioi (1 / 2 : ℝ), Real.exp (-t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (β + 1) := by
      rw [← integral_const_mul]
      calc (∫ t in Ioi (1 / 2 : ℝ), (1 / 4 : ℝ) * Real.exp (-t))
          ≤ ∫ t in Ioi (1 / 2 : ℝ), Real.exp (-t) * t ^ (β + 1) :=
            setIntegral_mono_on ((hint_e.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _)
              (hint_t.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun t ht ↦ by
              have hpow_ge : (1 / 4 : ℝ) ≤ t ^ (β + 1) := by
                calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
                  _ ≤ (1 / 2 : ℝ) ^ (β + 1) :=
                      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
                  _ ≤ t ^ (β + 1) :=
                      Real.rpow_le_rpow (by norm_num) (le_of_lt ht) (by linarith)
              calc (1 / 4 : ℝ) * Real.exp (-t) = Real.exp (-t) * (1 / 4 : ℝ) := mul_comm _ _
                _ ≤ Real.exp (-t) * t ^ (β + 1) :=
                    mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos _).le
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (β + 1) :=
            setIntegral_mono_set hint_t
              ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
                mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))
              (ae_of_all _ (Ioi_subset_Ioi (by norm_num)))
    linarith
  rw [show β + 1 + 1 = β + 2 by ring] at hstep
  nlinarith

/-- **$L^1$ density convergence for `rem:limit-beta-zero`**:
`∫ x in Ioi 0, |mainardiPDFReal β x - exponentialPDFReal 1 x| → 0` as `β → 0⁺`. -/
theorem tendsto_integral_abs_sub_mainardiPDFReal_zero :
    Tendsto (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x|)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  let N : ℕ := max 1 (⌈13 / (ε / 2)⌉₊ + 1)
  let R : ℝ := (N : ℝ)
  have hR_pos : 0 < R := by
    dsimp [R]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have htail_bound : 13 * R⁻¹ < ε / 2 := by
    have hceil : 13 / (ε / 2) < R := by
      have h1 : 13 / (ε / 2) ≤ (⌈13 / (ε / 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈13 / (ε / 2)⌉₊ + 1 : ℕ) : ℝ) ≤ R := Nat.cast_le.mpr (le_max_right _ _)
      push_cast at h2; linarith
    rw [div_lt_iff₀ hε2] at hceil
    rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos, mul_comm (ε / 2) R]
    exact hceil
  obtain ⟨M, _, hM⟩ := exists_mainardi_bound_Icc hR_pos
  have hdom_ioc : Tendsto
      (fun β : ℝ ↦ ∫ x in Ioc (0 : ℝ) R, |mainardiPDFReal β x - exponentialPDFReal 1 x|)
      (𝓝[>] 0) (𝓝 (∫ _ in Ioc (0 : ℝ) R, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ M + 1) ?_ ?_ (integrableOn_const (by simp)) ?_
    · exact Eventually.of_forall fun β ↦
        (continuous_abs.measurable.comp
          ((measurable_mainardiPDFReal β).sub
            (measurable_exponentialPDFReal 1))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _), mainardiPDFReal_of_pos β hx.1]
      have hM_x := hM β ⟨hβ.1.le, hβ.2.le⟩ x ⟨hx.1.le, hx.2⟩
      have hexp_le : |exponentialPDFReal 1 x| ≤ 1 := by
        rw [abs_of_nonneg (exponentialPDFReal_nonneg zero_lt_one x)]
        simp [exponentialPDFReal, gammaPDFReal, hx.1.le]
      exact (abs_sub_le _ 0 _).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hcongr : (fun β : ℝ ↦ |mainardiPDFReal β x - exponentialPDFReal 1 x|) =
          fun β : ℝ ↦ |Real.mainardi β x - Real.exp (-x)| :=
        funext fun β ↦ by
          rw [mainardiPDFReal_of_pos β hx0]
          simp [exponentialPDFReal, gammaPDFReal, hx0.le]
      rw [hcongr]
      have ht : Tendsto (fun β : ℝ ↦ Real.mainardi β x - Real.exp (-x)) (𝓝[>] 0)
          (𝓝 (Real.exp (-x) - Real.exp (-x))) :=
        ((Real.tendsto_mainardi_nhds_zero x).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).sub_const (Real.exp (-x))
      simpa [sub_self, abs_zero] using ht.abs
  rw [integral_zero] at hdom_ioc
  have hdom_ev := (Metric.tendsto_nhds.mp hdom_ioc) (ε / 2) hε2
  filter_upwards [hdom_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ_ioc hβ_ioo
  have hβ1 : β < 1 := by linarith [hβ_ioo.2]
  have hint_diff : IntegrableOn (fun x : ℝ ↦ |mainardiPDFReal β x - exponentialPDFReal 1 x|)
      (Ioi (0 : ℝ)) volume :=
    ((integrable_mainardiPDFReal hβ_ioo.1.le hβ1).integrableOn.sub
      integrableOn_Ioi_exponentialPDFReal_one).abs
  have hsplit : (∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x|) =
      (∫ x in Ioc (0 : ℝ) R, |mainardiPDFReal β x - exponentialPDFReal 1 x|) +
        ∫ x in Ioi R, |mainardiPDFReal β x - exponentialPDFReal 1 x| := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_diff.mono_set Ioc_subset_Ioi_self)
        (hint_diff.mono_set (Ioi_subset_Ioi hR_pos.le))]
  have hmom1 : IntegrableOn (fun x : ℝ ↦ x ^ (1 : ℝ) * mainardiPDFReal β x)
      (Ioi (0 : ℝ)) volume := by
    have hcongr : IntegrableOn (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.wrightSubordKernel β (1 - β) x)
        (Ioi (0 : ℝ)) volume :=
      Real.integrableOn_rpow_mul_wrightSubordKernel hβ_ioo.1 hβ1 (sub_pos.mpr hβ1) (δ := 1)
        (by norm_num)
    exact hcongr.congr_fun (fun x _ ↦ by
      rw [mainardiPDFReal_eq_wrightSubordKernel hβ_ioo.1 hβ1 x]) measurableSet_Ioi
  have hmom1_exp : IntegrableOn (fun x : ℝ ↦ x * exponentialPDFReal 1 x)
      (Ioi (0 : ℝ)) volume := by
    have hc : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) - 1) • (exponentialPDFReal 1 x : ℂ))
        (Ioi (0 : ℝ)) volume := (hasMellin_exponentialPDFReal_one (z := 2) (by simp)).1
    exact (Complex.reCLM.integrable_comp hc).congr (.of_forall fun x ↦ by
      simp only [Complex.reCLM_apply, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num,
        Complex.cpow_one, ← Complex.ofReal_mul, Complex.ofReal_re])
  have htail_main : (∫ x in Ioi R, mainardiPDFReal β x) ≤ 12 * R⁻¹ := by
    have hG_ge := one_div_twelve_le_gamma_add_one hβ_ioo.1 hβ_ioo.2
    have hpt : ∀ x ∈ Ioi R, mainardiPDFReal β x ≤ R⁻¹ * (x ^ (1 : ℝ) * mainardiPDFReal β x) :=
      fun x hx ↦ by
        have hxR : R < x := hx
        rw [Real.rpow_one]
        calc mainardiPDFReal β x
            = 1 * mainardiPDFReal β x := (one_mul _).symm
          _ ≤ (R⁻¹ * x) * mainardiPDFReal β x := by
              refine mul_le_mul_of_nonneg_right ?_ (mainardiPDFReal_nonneg hβ_ioo.1.le hβ1 x)
              rw [inv_mul_eq_div, le_div_iff₀ hR_pos]; linarith
          _ = R⁻¹ * (x * mainardiPDFReal β x) := by ring
    calc (∫ x in Ioi R, mainardiPDFReal β x)
        ≤ ∫ x in Ioi R, R⁻¹ * (x ^ (1 : ℝ) * mainardiPDFReal β x) :=
          setIntegral_mono_on
            ((integrable_mainardiPDFReal hβ_ioo.1.le hβ1).integrableOn.mono_set
              (Ioi_subset_Ioi hR_pos.le))
            ((hmom1.mono_set (Ioi_subset_Ioi hR_pos.le)).const_mul _) measurableSet_Ioi hpt
      _ ≤ ∫ x in Ioi (0 : ℝ), R⁻¹ * (x ^ (1 : ℝ) * mainardiPDFReal β x) :=
          setIntegral_mono_set (hmom1.const_mul _)
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
              mul_nonneg (inv_nonneg.mpr hR_pos.le)
                (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
                  (mainardiPDFReal_nonneg hβ_ioo.1.le hβ1 x)))
            (ae_of_all _ fun _ hx ↦ hR_pos.trans hx)
      _ = R⁻¹ * (Real.Gamma 2 / Real.Gamma (β + 1)) := by
          rw [integral_const_mul, integral_rpow_mul_mainardiPDFReal hβ_ioo.1.le hβ1 (δ := 1)
            (by norm_num)]
          norm_num
      _ ≤ R⁻¹ * (1 / (1 / 12)) := by
          have hG2_eq : Real.Gamma 2 = 1 := by simp
          rw [hG2_eq]; gcongr
      _ = 12 * R⁻¹ := by ring
  have htail_exp : (∫ x in Ioi R, exponentialPDFReal 1 x) ≤ R⁻¹ := by
    have hpt : ∀ x ∈ Ioi R, exponentialPDFReal 1 x ≤ R⁻¹ * (x * exponentialPDFReal 1 x) :=
      fun x hx ↦ by
        have hxR : R < x := hx
        calc exponentialPDFReal 1 x
            = 1 * exponentialPDFReal 1 x := (one_mul _).symm
          _ ≤ (R⁻¹ * x) * exponentialPDFReal 1 x := by
              refine mul_le_mul_of_nonneg_right ?_ (exponentialPDFReal_nonneg zero_lt_one x)
              rw [inv_mul_eq_div, le_div_iff₀ hR_pos]; linarith
          _ = R⁻¹ * (x * exponentialPDFReal 1 x) := by ring
    have hint_one : (∫ x in Ioi (0 : ℝ), x * exponentialPDFReal 1 x) = 1 := by
      apply Complex.ofReal_injective
      have hm := mellin_exponentialPDFReal_one (z := 2) (by simp)
      rw [show Complex.Gamma 2 = 1 by simp, mellin] at hm
      have hint : (((∫ x in Ioi (0 : ℝ), x * exponentialPDFReal 1 x) : ℝ) : ℂ) =
          ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((2 : ℂ) - 1) • (exponentialPDFReal 1 x : ℂ) := by
        refine (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))).symm.trans
          (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
        rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, smul_eq_mul,
          ← Complex.ofReal_mul]
        rfl
      rw [hint, hm, Complex.ofReal_one]
    calc (∫ x in Ioi R, exponentialPDFReal 1 x)
        ≤ ∫ x in Ioi R, R⁻¹ * (x * exponentialPDFReal 1 x) :=
          setIntegral_mono_on
            (integrableOn_Ioi_exponentialPDFReal_one.mono_set (Ioi_subset_Ioi hR_pos.le))
            ((hmom1_exp.mono_set (Ioi_subset_Ioi hR_pos.le)).const_mul _) measurableSet_Ioi hpt
      _ ≤ ∫ x in Ioi (0 : ℝ), R⁻¹ * (x * exponentialPDFReal 1 x) :=
          setIntegral_mono_set (hmom1_exp.const_mul _)
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
              mul_nonneg (inv_nonneg.mpr hR_pos.le)
                (mul_nonneg (le_of_lt hx) (exponentialPDFReal_nonneg zero_lt_one x)))
            (ae_of_all _ fun _ hx ↦ hR_pos.trans hx)
      _ = R⁻¹ := by rw [integral_const_mul, hint_one, mul_one]
  have htail_le : (∫ x in Ioi R, |mainardiPDFReal β x - exponentialPDFReal 1 x|) ≤ 13 * R⁻¹ := by
    calc (∫ x in Ioi R, |mainardiPDFReal β x - exponentialPDFReal 1 x|)
        ≤ ∫ x in Ioi R, (mainardiPDFReal β x + exponentialPDFReal 1 x) :=
          setIntegral_mono_on (hint_diff.mono_set (Ioi_subset_Ioi hR_pos.le))
            (((integrable_mainardiPDFReal hβ_ioo.1.le hβ1).integrableOn.add
              integrableOn_Ioi_exponentialPDFReal_one).mono_set (Ioi_subset_Ioi hR_pos.le))
            measurableSet_Ioi fun x _ ↦ by
              calc |mainardiPDFReal β x - exponentialPDFReal 1 x|
                  ≤ |mainardiPDFReal β x| + |exponentialPDFReal 1 x| := abs_sub _ _
                _ = mainardiPDFReal β x + exponentialPDFReal 1 x := by
                    rw [abs_of_nonneg (mainardiPDFReal_nonneg hβ_ioo.1.le hβ1 x),
                      abs_of_nonneg (exponentialPDFReal_nonneg zero_lt_one x)]
      _ = (∫ x in Ioi R, mainardiPDFReal β x) + ∫ x in Ioi R, exponentialPDFReal 1 x :=
          integral_add
            ((integrable_mainardiPDFReal hβ_ioo.1.le hβ1).integrableOn.mono_set
              (Ioi_subset_Ioi hR_pos.le))
            (integrableOn_Ioi_exponentialPDFReal_one.mono_set (Ioi_subset_Ioi hR_pos.le))
      _ ≤ 12 * R⁻¹ + R⁻¹ := add_le_add htail_main htail_exp
      _ = 13 * R⁻¹ := by ring
  have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x| :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit]
  rw [Real.dist_eq, sub_zero] at hβ_ioc
  have hioc_lt : (∫ x in Ioc (0 : ℝ) R, |mainardiPDFReal β x - exponentialPDFReal 1 x|) < ε / 2 :=
    (le_abs_self _).trans_lt hβ_ioc
  linarith [hioc_lt, htail_le.trans_lt htail_bound]

private lemma abs_integral_mul_sub_le_integral_abs_sub {g : ℝ → ℝ} {C : ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x ∈ Ioi (0 : ℝ), |g x| ≤ C)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    |(∫ x in Ioi (0 : ℝ), g x * mainardiPDFReal β x) -
      (∫ x in Ioi (0 : ℝ), g x * exponentialPDFReal 1 x)| ≤
      C * ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x| := by
  have hint_m : IntegrableOn (fun x : ℝ ↦ g x * mainardiPDFReal β x) (Ioi (0 : ℝ)) volume := by
    refine ((integrable_mainardiPDFReal hβ0 hβ1).integrableOn.const_mul C).mono'
      (hg_meas.mul (measurable_mainardiPDFReal β)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mainardiPDFReal_nonneg hβ0 hβ1 x)]
    exact mul_le_mul_of_nonneg_right (hg_bd x hx) (mainardiPDFReal_nonneg hβ0 hβ1 x)
  have hint_e : IntegrableOn (fun x : ℝ ↦ g x * exponentialPDFReal 1 x) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_Ioi_exponentialPDFReal_one.const_mul C).mono'
      (hg_meas.mul (measurable_exponentialPDFReal 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg zero_lt_one x)]
    exact mul_le_mul_of_nonneg_right (hg_bd x hx) (exponentialPDFReal_nonneg zero_lt_one x)
  have hint_abs : IntegrableOn (fun x : ℝ ↦ |mainardiPDFReal β x - exponentialPDFReal 1 x|)
      (Ioi (0 : ℝ)) volume :=
    ((integrable_mainardiPDFReal hβ0 hβ1).integrableOn.sub
      integrableOn_Ioi_exponentialPDFReal_one).abs
  rw [← integral_sub hint_m hint_e]
  have hsub_eq : (fun x : ℝ ↦ g x * mainardiPDFReal β x - g x * exponentialPDFReal 1 x) =
      fun x : ℝ ↦ g x * (mainardiPDFReal β x - exponentialPDFReal 1 x) :=
    funext fun x ↦ by ring
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ x in Ioi (0 : ℝ), g x * (mainardiPDFReal β x - exponentialPDFReal 1 x)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖g x * (mainardiPDFReal β x - exponentialPDFReal 1 x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), C * |mainardiPDFReal β x - exponentialPDFReal 1 x| := by
        refine setIntegral_mono_on
          (hint_m.sub hint_e |>.congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
            measurableSet_Ioi).norm (hint_abs.const_mul C) measurableSet_Ioi fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg_bd x hx) (abs_nonneg _)
    _ = C * ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x| :=
        integral_const_mul _ _

/-- **Remark `rem:limit-beta-zero` ($\beta \to 0^+$ exponential limit)**:
(i) For every `x ≠ 0`, `mainardiPDFReal β x → exponentialPDFReal 1 x` as `β → 0⁺`.
(ii) For every `s ≥ 0`, the unilateral Laplace transform
`∫ x in Ioi 0, Real.exp (-s * x) * mainardiPDFReal β x` converges as `β → 0⁺` to
`∫ x in Ioi 0, Real.exp (-s * x) * exponentialPDFReal 1 x`. -/
theorem tendsto_mainardi_zero_limit :
    (∀ {x : ℝ}, x ≠ 0 →
      Tendsto (fun β : ℝ ↦ mainardiPDFReal β x) (𝓝[>] 0) (𝓝 (exponentialPDFReal 1 x))) ∧
    (∀ {s : ℝ}, 0 ≤ s →
      Tendsto (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardiPDFReal β x)
        (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * exponentialPDFReal 1 x))) := by
  refine ⟨fun {x} hx ↦ ?_, fun {s} hs ↦ ?_⟩
  · rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hcongr : (fun β : ℝ ↦ mainardiPDFReal β x) = fun _ ↦ exponentialPDFReal 1 x :=
        funext fun β ↦ by
          rw [mainardiPDFReal_of_nonpos β hx_neg.le]
          simp [exponentialPDFReal, gammaPDFReal, hx_neg.not_ge]
      rw [hcongr]; exact tendsto_const_nhds
    · have hcongr : (fun β : ℝ ↦ mainardiPDFReal β x) = fun β ↦ Real.mainardi β x :=
        funext fun β ↦ mainardiPDFReal_of_pos β hx_pos
      have hexp : exponentialPDFReal 1 x = Real.exp (-x) := by
        simp [exponentialPDFReal, gammaPDFReal, hx_pos.le]
      rw [hcongr, hexp]
      exact (Real.tendsto_mainardi_nhds_zero x).mono_left nhdsWithin_le_nhds
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_integral_abs_sub_mainardiPDFReal_zero)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    rw [Real.norm_eq_abs]
    simpa only [one_mul] using
      abs_integral_mul_sub_le_integral_abs_sub (C := 1) (by fun_prop)
        (fun x (hx : 0 < x) ↦ by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith)
        hβ.1.le hβ.2

/-- **Weak continuity in `rem:limit-beta-zero`**: for every bounded continuous function
`f : BoundedContinuousFunction ℝ ℝ`,
`∫ x : ℝ, f x ∂mainardiMeasure β → ∫ x : ℝ, f x ∂expMeasure 1` as `β → 0⁺`. -/
theorem tendsto_mainardiMeasure_zero_weak (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun β : ℝ ↦ ∫ x : ℝ, f x ∂mainardiMeasure β) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, f x ∂expMeasure 1)) := by
  have hexp_int : (∫ x : ℝ, f x ∂expMeasure 1) =
      ∫ x in Ioi (0 : ℝ), f x * exponentialPDFReal 1 x := by
    change ∫ x : ℝ, f x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) = _
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (measurable_exponentialPDFReal 1).aemeasurable
      (.of_forall (exponentialPDFReal_nonneg zero_lt_one))]
    simp_rw [smul_eq_mul]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton (0 : ℝ)
    have hae : (fun x : ℝ ↦ exponentialPDFReal 1 x * f x) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ f x * exponentialPDFReal 1 x) := by
      filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [indicator_of_notMem (notMem_Ioi.mpr hlt.le), exponentialPDFReal, gammaPDFReal,
          hlt.not_ge]
      · rw [indicator_of_mem hgt, mul_comm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi]
  have hmain_int : ∀ {β : ℝ}, 0 ≤ β → β < 1 →
      (∫ x : ℝ, f x ∂mainardiMeasure β) = ∫ x in Ioi (0 : ℝ), f x * mainardiPDFReal β x :=
    fun {β} hβ0 hβ1 ↦ by
      rw [mainardiMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        (measurable_mainardiPDFReal β).aemeasurable
        (.of_forall (mainardiPDFReal_nonneg hβ0 hβ1))]
      simp_rw [smul_eq_mul]
      have hind : (fun x : ℝ ↦ mainardiPDFReal β x * f x) =
          (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ f x * mainardiPDFReal β x) := by
        ext x; by_cases hx : 0 < x
        · rw [indicator_of_mem hx, mul_comm]
        · rw [indicator_of_notMem hx, mainardiPDFReal_of_nonpos β (not_lt.mp hx), zero_mul]
      rw [hind, integral_indicator measurableSet_Ioi]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (g := fun β : ℝ ↦ ‖f‖ * ∫ x in Ioi (0 : ℝ), |mainardiPDFReal β x - exponentialPDFReal 1 x|)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using tendsto_integral_abs_sub_mainardiPDFReal_zero.const_mul ‖f‖))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
  rw [hmain_int hβ.1.le hβ.2, hexp_int, Real.norm_eq_abs]
  exact abs_integral_mul_sub_le_integral_abs_sub f.continuous.measurable
    (fun x _ ↦ f.norm_coe_le_norm x) hβ.1.le hβ.2

/-- **Weak convergence in `ProbabilityMeasure ℝ` (`rem:limit-beta-zero`)**: `mainardiMeasure β`
converges weakly in `ProbabilityMeasure ℝ` to `expMeasure 1` as `β → 0⁺`. -/
theorem tendsto_mainardiProbabilityMeasure_zero :
    Tendsto
      (fun β : ℝ ↦
        if h : 0 ≤ β ∧ β < 1 then
          @Measure.toProbabilityMeasure _ _ (mainardiMeasure β)
            (isProbabilityMeasure_mainardiMeasure h.1 h.2)
        else
          @Measure.toProbabilityMeasure _ _ (expMeasure 1)
            (isProbabilityMeasure_expMeasure zero_lt_one))
      (𝓝[>] 0)
      (𝓝 (@Measure.toProbabilityMeasure _ _ (expMeasure 1)
        (isProbabilityMeasure_expMeasure zero_lt_one))) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine (tendsto_mainardiMeasure_zero_weak f).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
  have hmem : 0 ≤ β ∧ β < 1 := ⟨hβ.1.le, hβ.2⟩
  simp [hmem]

end Papers.arxiv_2507_23467
