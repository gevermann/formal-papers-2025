module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2505_14649.BesselInteractions
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.Fourier.BesselHankel.Kernel
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Evaluations of the Multilayer Bessel Interaction Integrals

Closed-form evaluations of the stray-field Bessel interaction functions `Fvv`, `Fss`, and `Fvs`
from N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, and C. B. Muratov, *Skyrmion stacking in
stray field-coupled ultrathin ferromagnetic multilayers* (`arXiv:2505.14649`), derived directly
from the defining improper Bessel integrals via the Basset representation of Macdonald's functions,
Fubini's theorem, and elementary changes of variables. All results are proved under standard Lean
axioms.

## Main declarations

* `Fvv_one_zero`, `Fss_one_zero`, `Fvs_one_zero`: normalization at `(1, 0)`.
* `Fvv_zero_eq_elliptic`, `Fss_zero_eq_elliptic`: complete elliptic integral closed forms for
  `0 < α < 1` at `λ = 0`.
* `Fvs_eq_integral_Ioo`: finite-interval Basset representation of `Fvs α lam` for `α > 0`,
  `lam ≥ 0`.
* `Fvs_zero_eq_closed`: rational-logarithmic closed form of `Fvs α 0` for `α > 0`, `α ≠ 1`.
* `Fvs_one_eq_closed`: explicit `arsinh` closed form of `Fvs 1 lam` for `lam > 0`.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{s:Nskyr}` (normalization at `(1, 0)`): `Fvv_one_zero`, `Fss_one_zero`, `Fvs_one_zero`.
  - `\label{eq:Fvv0}`: `Fvv_zero_eq_elliptic`.
  - `\label{eq:Fss0}`: `Fss_zero_eq_elliptic`.
  - `\label{eq:Fvs0}`: `Fvs_zero_eq_closed`.
  - `\label{s:bilayer}` (equal-radius $F_{vs}(1, \lambda)$ formula): `Fvs_eq_integral_Ioo`,
    `Fvs_one_eq_closed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_14649

/-! ### Basset rescalings and Fubini infrastructure -/

private lemma basset_exponent_eq {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    -(a * r / 2) * (2 * a / r * s + (2 * a / r * s)⁻¹) = -a ^ 2 * s - r ^ 2 / (4 * s) := by
  field_simp [ha.ne', hr.ne', hs.ne']
  ring

private lemma exp_basset_mul {a b r s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-a * s - r ^ 2 / (4 * s)) * Real.exp (-b * t - r ^ 2 / (4 * t)) =
      Real.exp (-(a * s + b * t)) * Real.exp (-((s + t) / (4 * s * t)) * r ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hs.ne', ht.ne']
  ring

private lemma integrableOn_basset_scaled (ν : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s))) (Ioi 0) := by
  have hb : 0 < 2 * a / r := by positivity
  have hind : Integrable ((Ioi (0 : ℝ)).indicator
      (fun u : ℝ ↦ u ^ (ν - 1) * Real.exp (-(a * r / 2) * (u + u⁻¹)))) volume :=
    (Real.integrableOn_bassetMacdonald ν (mul_pos ha hr)).integrable_indicator measurableSet_Ioi
  have hcomp : IntegrableOn (fun s : ℝ ↦ (2 * a / r * s) ^ (ν - 1) *
      Real.exp (-(a * r / 2) * (2 * a / r * s + (2 * a / r * s)⁻¹))) (Ioi 0) := by
    refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
    refine (hind.comp_mul_left' hb.ne').congr (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left hb]
  refine IntegrableOn.congr_fun (hcomp.const_mul ((2 * a / r) ^ (1 - ν)))
    (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  rw [basset_exponent_eq ha hr hs, Real.mul_rpow hb.le hs.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hb]
  simp

private lemma besselK_eq_basset_scaled (ν : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Real.besselK ν (a * r) = (1 / 2 : ℝ) * (2 * a / r) ^ ν *
      ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s)) := by
  rw [Real.besselK_eq_basset_integral ν (mul_pos ha hr)]
  have hb : 0 < 2 * a / r := by positivity
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (ν - 1) * Real.exp (-(a * r / 2) * (u + u⁻¹))) 0 hb
  simp only [mul_zero, smul_eq_mul] at hcomp
  have h1 : (∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * Real.exp (-(a * r / 2) * (u + u⁻¹))) =
      (2 * a / r) * ∫ s in Ioi (0 : ℝ), (2 * a / r * s) ^ (ν - 1) *
        Real.exp (-(a * r / 2) * (2 * a / r * s + (2 * a / r * s)⁻¹)) := by
    have := congr_arg ((2 * a / r) * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at this
    exact this.symm
  rw [h1, mul_assoc (1 / 2 : ℝ)]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [basset_exponent_eq ha hr hs, Real.mul_rpow hb.le hs.le, ← mul_assoc, ← mul_assoc,
    show 2 * a / r * (2 * a / r) ^ (ν - 1) = (2 * a / r) ^ ν by
      rw [Real.rpow_sub hb, Real.rpow_one, mul_div_cancel₀ _ hb.ne']]
  ring

private lemma integrableOn_basset_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹ * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s))) (Ioi 0) := by
  refine (integrableOn_basset_scaled 0 ha hr).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_neg_one]

private lemma two_mul_besselK_zero_eq_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    2 * Real.besselK 0 (a * r) =
      ∫ s in Ioi (0 : ℝ), s⁻¹ * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s)) := by
  rw [besselK_eq_basset_scaled 0 ha hr, Real.rpow_zero]
  have h2 : (2 : ℝ) * ((1 / 2) * 1 *
      ∫ s in Ioi (0 : ℝ), s ^ ((0 : ℝ) - 1) * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s))) =
      ∫ s in Ioi (0 : ℝ), s ^ ((0 : ℝ) - 1) * Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s)) := by ring
  rw [h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp [Real.rpow_neg_one]

private lemma integrableOn_basset_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s))) (Ioi 0) := by
  refine (integrableOn_basset_scaled 1 ha hr).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp

private lemma mul_besselK_one_eq_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r * Real.besselK 1 (a * r) =
      a * ∫ s in Ioi (0 : ℝ), Real.exp (-a ^ 2 * s - r ^ 2 / (4 * s)) := by
  rw [besselK_eq_basset_scaled 1 ha hr, Real.rpow_one]
  have hpre : r * ((1 / 2 : ℝ) * (2 * a / r)) = a := by field_simp [hr.ne']
  rw [← mul_assoc, hpre]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp

private lemma ae_prod_Ioi :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma integral_bessel_fubini_change {c : ℝ → ℝ} {f g K : ℝ → ℝ → ℝ}
    (hmeas : Measurable fun z : ℝ × ℝ × ℝ ↦ c z.1 * (f z.1 z.2.1 * g z.1 z.2.2))
    (hf_nonneg : ∀ r > 0, ∀ s > 0, 0 ≤ f r s)
    (hg_nonneg : ∀ r > 0, ∀ t > 0, 0 ≤ g r t)
    (hf_int : ∀ r > 0, IntegrableOn (f r) (Ioi 0))
    (hg_int : ∀ r > 0, IntegrableOn (g r) (Ioi 0))
    (houter : IntegrableOn
      (fun r ↦ c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t)) (Ioi 0))
    (hK_meas : Measurable fun p : ℝ × ℝ ↦ K p.1 p.2)
    (hK_nonneg : ∀ s > 0, ∀ t > 0, 0 ≤ K s t)
    (hK_eq : ∀ s > 0, ∀ t > 0, (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) = K s t) :
    (∫ r in Ioi (0 : ℝ), c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t)) =
      ∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), t * K (t * v) t := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ × ℝ → ℝ := fun z ↦ c z.1 * (f z.1 z.2.1 * g z.1 z.2.2)
  have hH_int : Integrable H (μ.prod (μ.prod μ)) := by
    rw [MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact ((hf_int r hr).mul_prod (hg_int r hr)).const_mul (c r)
    · refine houter.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hnf : 0 ≤ ∫ s in Ioi (0 : ℝ), f r s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf_nonneg r hr s hs
      have hng : 0 ≤ ∫ t in Ioi (0 : ℝ), g r t :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hg_nonneg r hr t ht
      have hnorm : (∫ p : ℝ × ℝ, ‖H (r, p)‖ ∂(μ.prod μ)) =
          ∫ p : ℝ × ℝ, |c r| * (f r p.1 * g r p.2) ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_prod_Ioi] with p hp
        dsimp only [H]
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (hf_nonneg r hr p.1 hp.1), abs_of_nonneg (hg_nonneg r hr p.2 hp.2)]
      rw [hnorm, integral_const_mul, MeasureTheory.integral_prod_mul, ← mul_assoc,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnf, abs_of_nonneg hng]
  have hlhs :
      (∫ r in Ioi (0 : ℝ), c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t)) =
        ∫ r, (∫ p : ℝ × ℝ, H (r, p) ∂(μ.prod μ)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    dsimp only [H]
    rw [integral_const_mul, MeasureTheory.integral_prod_mul, mul_assoc]
  have hK_ae : (fun p : ℝ × ℝ ↦ ∫ r in Ioi (0 : ℝ), H (r, p)) =ᵐ[μ.prod μ]
      fun p : ℝ × ℝ ↦ K p.1 p.2 := by
    filter_upwards [ae_prod_Ioi] with p hp
    exact hK_eq p.1 hp.1 p.2 hp.2
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2) (μ.prod μ) :=
    hH_int.integral_prod_right.congr hK_ae
  let M : ℝ × ℝ → ℝ := fun p ↦ p.1 * K (p.1 * p.2) p.1
  have hM_meas : Measurable M :=
    measurable_fst.mul (hK_meas.comp ((measurable_fst.mul measurable_snd).prodMk measurable_fst))
  have hslice := (MeasureTheory.integrable_prod_iff' hK_int.aestronglyMeasurable).mp hK_int
  have hM_int : Integrable M (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hM_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice.1] with t (ht : 0 < t) ht_int
      have hind : Integrable ((Ioi (0 : ℝ)).indicator (fun s ↦ K s t)) volume :=
        IntegrableOn.integrable_indicator ht_int measurableSet_Ioi
      have hcomp : IntegrableOn (fun v : ℝ ↦ K (t * v) t) (Ioi 0) := by
        refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
        refine (hind.comp_mul_left' ht.ne').congr (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left ht]
      exact hcomp.const_mul t
    · refine hslice.2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hns : (∫ s in Ioi (0 : ℝ), ‖K s t‖) = ∫ s in Ioi (0 : ℝ), K s t :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hK_nonneg s hs t ht)]
      have hnv : (∫ v in Ioi (0 : ℝ), ‖M (t, v)‖) = ∫ v in Ioi (0 : ℝ), t * K (t * v) t :=
        setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
          dsimp only [M]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (hK_nonneg _ (mul_pos ht hv) t ht))]
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun s ↦ K s t) 0 ht
      simp only [mul_zero, smul_eq_mul] at hcomp
      rw [hns, hnv, integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hchange : (∫ t, (∫ s, K s t ∂μ) ∂μ) = ∫ t, (∫ v, M (t, v) ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun s ↦ K s t) 0 ht
    simp only [mul_zero, smul_eq_mul] at hcomp
    dsimp only [M]
    rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hlhs, ← MeasureTheory.integral_prod H hH_int, MeasureTheory.integral_prod_symm H hH_int,
    integral_congr_ae hK_ae, MeasureTheory.integral_prod_symm (fun p : ℝ × ℝ ↦ K p.1 p.2) hK_int,
    hchange, ← MeasureTheory.integral_prod M hM_int, MeasureTheory.integral_prod_symm M hM_int]

/-! ### Elementary Gamma and trigonometric integral helpers -/

private lemma Gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
  have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

private lemma Gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * √Real.pi / 4 := by
  have h := Real.Gamma_add_one (show (3 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, Gamma_three_halves] at h
  linarith

private lemma integral_sin_sq_mul_cos_sq_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ 2 = Real.pi / 16 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ x / 8 - Real.sin (4 * x) / 32)
        (Real.sin θ ^ 2 * Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 8) (1 / 8 : ℝ) θ := by
      simpa using (hasDerivAt_id θ).div_const (8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (4 * x) / 32) (Real.cos (4 * θ) * 4 / 32) θ := by
      have ha : HasDerivAt (fun x : ℝ ↦ (4 : ℝ) * x) 4 θ := by
        simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
      exact (ha.sin).div_const (32 : ℝ)
    refine (h1.fun_sub h2).congr_deriv ?_
    have hcos4 : Real.cos (4 * θ) = 1 - 8 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      have h2a : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
        rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (2 * θ)]
      rw [h2a, Real.sin_two_mul]
      ring
    rw [hcos4]
    ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.cos θ ^ 2)
      volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero, Real.sin_zero]
  ring

private lemma integral_Ioi_eq_integral_tan_sq (g : ℝ → ℝ) :
    ∫ v in Ioi (0 : ℝ), g v =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin θ / Real.cos θ ^ 3) * g (Real.tan θ ^ 2) := by
  have himg : (fun θ : ℝ ↦ Real.tan θ ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact sq_pos_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1)
    · intro hv
      refine ⟨Real.arctan √v, ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr hv),
        Real.arctan_lt_pi_div_two _⟩, ?_⟩
      rw [Real.tan_arctan, Real.sq_sqrt hv.le]
  have hinj : InjOn (fun θ : ℝ ↦ Real.tan θ ^ 2) (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have hx_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    have hy_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 hy.2
    have htan : Real.tan x = Real.tan y := by nlinarith
    exact Real.tan_inj_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos, hx.1]) hx.2
      (by linarith [Real.pi_pos, hy.1]) hy.2 htan
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun x : ℝ ↦ Real.tan x ^ 2)
        (2 * Real.sin θ / Real.cos θ ^ 3) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩).ne'
    have h1 := ((hasDerivAt_pow 2 (Real.tan θ)).comp θ (Real.hasDerivAt_tan hcos)).hasDerivWithinAt
      (s := Ioo 0 (Real.pi / 2))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [smul_eq_mul, abs_of_pos (by positivity)]

private lemma tan_sq_denom_eq {α θ : ℝ} (hα : 0 < α) (hcos : Real.cos θ ≠ 0) :
    α ^ 2 * Real.tan θ ^ 2 + α⁻¹ ^ 2 =
      (1 - (1 - α ^ 4) * Real.sin θ ^ 2) / (α ^ 2 * Real.cos θ ^ 2) := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hα.ne', hcos]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-! ### Trigonometric integral representations and closed forms for `Fss` and `Fvv` at `λ = 0` -/

private lemma Fss_zero_eq_trig {α : ℝ} (hα : 0 < α) :
    Fss α 0 = (16 * α ^ 3 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.cos θ ^ 2 /
          (1 - (1 - α ^ 4) * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) := by
  rw [Fss_def]
  let c : ℝ → ℝ := fun r ↦ r ^ 2 / 4
  let f : ℝ → ℝ → ℝ := fun r s ↦ s⁻¹ * Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s))
  let g : ℝ → ℝ → ℝ := fun r t ↦ t⁻¹ * Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))
  let K : ℝ → ℝ → ℝ := fun s t ↦
    (√Real.pi / 2) * (s * t) ^ (1 / 2 : ℝ) * (s + t) ^ (-3 / 2 : ℝ) *
      Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t))
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      r ^ 2 * Real.besselJ 0 (0 * r) * Real.besselK 0 (α * r) * Real.besselK 0 (r / α) =
        c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t) := by
    intro r hr
    dsimp only [c, f, g]
    rw [← two_mul_besselK_zero_eq_integral hα hr,
      ← two_mul_besselK_zero_eq_integral (inv_pos.mpr hα) hr,
      zero_mul, Real.besselJ_zero_zero, mul_one, div_eq_inv_mul]
    ring
  have hK_eq : ∀ s > 0, ∀ t > 0, (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) = K s t := by
    intro s hs t ht
    have hb : 0 < (s + t) / (4 * s * t) := by positivity
    have hsplit : (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) =
        ((1 / 4 : ℝ) * s⁻¹ * t⁻¹ * Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t))) *
          ∫ r in Ioi (0 : ℝ), r ^ (2 : ℝ) *
            Real.exp (-((s + t) / (4 * s * t)) * r ^ (2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [c, f, g]
      rw [Real.rpow_two, show r ^ 2 / 4 * (s⁻¹ * Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s)) *
            (t⁻¹ * Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t)))) =
          1 / 4 * s⁻¹ * t⁻¹ * r ^ 2 * (Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s)) *
            Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))) by ring, exp_basset_mul hs ht]
      ring
    rw [hsplit, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb,
      show -((2 : ℝ) + 1) / 2 = -3 / 2 by norm_num,
      show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num, Gamma_three_halves]
    dsimp only [K]
    have hpow : ((s + t) / (4 * s * t)) ^ (-3 / 2 : ℝ) =
        8 * (s * t) ^ (3 / 2 : ℝ) * (s + t) ^ (-3 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), div_inv_eq_mul,
        show (4 : ℝ) * s * t = 4 * (s * t) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      ring
    have hst : s⁻¹ * t⁻¹ * (s * t) ^ (3 / 2 : ℝ) = (s * t) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (mul_pos hs ht), Real.rpow_one]
      field_simp [hs.ne', ht.ne']
    rw [hpow]
    calc 1 / 4 * s⁻¹ * t⁻¹ * Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) *
          (8 * (s * t) ^ (3 / 2 : ℝ) * (s + t) ^ (-3 / 2 : ℝ) * (1 / 2) * (√Real.pi / 2))
        = (√Real.pi / 2) * (s⁻¹ * t⁻¹ * (s * t) ^ (3 / 2 : ℝ)) * (s + t) ^ (-3 / 2 : ℝ) *
            Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) := by ring
      _ = (√Real.pi / 2) * (s * t) ^ (1 / 2 : ℝ) * (s + t) ^ (-3 / 2 : ℝ) *
            Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) := by rw [hst]
  have hfub := integral_bessel_fubini_change (c := c) (f := f) (g := g) (K := K)
    (by dsimp only [c, f, g]; fun_prop)
    (fun _ _ s hs ↦ mul_nonneg (inv_nonneg.mpr hs.le) (Real.exp_pos _).le)
    (fun _ _ t ht ↦ mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le)
    (fun r hr ↦ integrableOn_basset_zero hα hr)
    (fun r hr ↦ integrableOn_basset_zero (inv_pos.mpr hα) hr)
    ((integrableOn_Fss_integrand hα 0).congr_fun hpt measurableSet_Ioi)
    (by dsimp only [K]; fun_prop)
    (fun s hs t ht ↦ by dsimp only [K]; positivity)
    hK_eq
  have hv_int : (∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
      ∫ v in Ioi (0 : ℝ), (Real.pi / 4) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) *
        (α ^ 2 * v + α⁻¹ ^ 2) ^ (-3 / 2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hr_pos : 0 < α ^ 2 * v + α⁻¹ ^ 2 := by positivity
    have hinner : (∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
        ((√Real.pi / 2) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ)) *
          ∫ t in Ioi (0 : ℝ), t ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [K]
      have h1 : (t * v * t) ^ (1 / 2 : ℝ) = t * v ^ (1 / 2 : ℝ) := by
        rw [show t * v * t = t ^ 2 * v by ring, Real.mul_rpow (sq_nonneg t) hv.le,
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
        norm_num
      have h2 : (t * v + t) ^ (-3 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) := by
        rw [show t * v + t = t * (v + 1) by ring, Real.mul_rpow ht.le (by positivity)]
      have htpow : t * t * t ^ (-3 / 2 : ℝ) = t ^ ((3 / 2 : ℝ) - 1) := by
        calc t * t * t ^ (-3 / 2 : ℝ) = t ^ (2 : ℝ) * t ^ (-3 / 2 : ℝ) := by
              rw [Real.rpow_two]; ring
          _ = t ^ ((3 / 2 : ℝ) - 1) := by rw [← Real.rpow_add ht]; congr 1; norm_num
      rw [h1, h2, show α ^ 2 * (t * v) + α⁻¹ ^ 2 * t = (α ^ 2 * v + α⁻¹ ^ 2) * t by ring]
      calc t * (√Real.pi / 2 * (t * v ^ (1 / 2 : ℝ)) *
              (t ^ (-3 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ)) *
              Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t)))
          = √Real.pi / 2 * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) *
              ((t * t * t ^ (-3 / 2 : ℝ)) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t))) := by ring
        _ = √Real.pi / 2 * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) *
              (t ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t))) := by rw [htpow]
    rw [hinner, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr_pos, Gamma_three_halves,
      one_div (α ^ 2 * v + α⁻¹ ^ 2), Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
      show -(3 / 2 : ℝ) = -3 / 2 by norm_num,
      show (√Real.pi / 2) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) *
          ((α ^ 2 * v + α⁻¹ ^ 2) ^ (-3 / 2 : ℝ) * (√Real.pi / 2)) =
        ((√Real.pi * √Real.pi) / 4) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-3 / 2 : ℝ) *
          (α ^ 2 * v + α⁻¹ ^ 2) ^ (-3 / 2 : ℝ) by ring,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hfub, hv_int, integral_Ioi_eq_integral_tan_sq,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  by_cases hne : θ = Real.pi / 2
  · subst hne; simp [Real.cos_pi_div_two]
  · have hmem : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2
    have hD_pos : 0 < 1 - (1 - α ^ 4) * Real.sin θ ^ 2 := by
      have : 1 - (1 - α ^ 4) * Real.sin θ ^ 2 = α ^ 4 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this]; positivity
    have hv1 : (Real.tan θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ / Real.cos θ := by
      rw [← Real.rpow_natCast (Real.tan θ) 2, ← Real.rpow_mul htan.le]
      norm_num [Real.tan_eq_sin_div_cos]
    have hv2 : (Real.tan θ ^ 2 + 1) ^ (-3 / 2 : ℝ) = Real.cos θ ^ 3 := by
      have hsec : Real.tan θ ^ 2 + 1 = (Real.cos θ ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']; nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hsec, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (Real.cos θ) 2,
        ← Real.rpow_mul hcos.le, show ((2 : ℕ) : ℝ) * (-3 / 2) = -3 by norm_num,
        Real.rpow_neg hcos.le, inv_inv]
      norm_num
    have hv3 : (α ^ 2 * Real.tan θ ^ 2 + α⁻¹ ^ 2) ^ (-3 / 2 : ℝ) =
        α ^ 3 * Real.cos θ ^ 3 / (1 - (1 - α ^ 4) * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [tan_sq_denom_eq hα hcos.ne', Real.div_rpow hD_pos.le (by positivity),
        show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hD_pos.le,
        Real.rpow_neg (by positivity), div_inv_eq_mul, inv_mul_eq_div,
        Real.mul_rpow (sq_nonneg α) (sq_nonneg (Real.cos θ)),
        ← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le,
        ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos.le]
      norm_num
    rw [hv1, hv2, hv3]
    field_simp [Real.pi_pos.ne', hcos.ne', (Real.rpow_pos_of_pos hD_pos (3 / 2 : ℝ)).ne']
    ring

private lemma Fvv_zero_eq_trig {α : ℝ} (hα : 0 < α) :
    Fvv α 0 = (16 * α ^ 5 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.cos θ ^ 2 /
          (1 - (1 - α ^ 4) * Real.sin θ ^ 2) ^ (5 / 2 : ℝ) := by
  rw [Fvv_def]
  let c : ℝ → ℝ := fun _ ↦ 1
  let f : ℝ → ℝ → ℝ := fun r s ↦ Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s))
  let g : ℝ → ℝ → ℝ := fun r t ↦ Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))
  let K : ℝ → ℝ → ℝ := fun s t ↦
    √Real.pi * (s * t) ^ (1 / 2 : ℝ) * (s + t) ^ (-1 / 2 : ℝ) *
      Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t))
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      r ^ 2 * Real.besselJ 0 (0 * r) * Real.besselK 1 (α * r) * Real.besselK 1 (r / α) =
        c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t) := by
    intro r hr
    dsimp only [c, f, g]
    have h1 := mul_besselK_one_eq_integral hα hr
    have h2 := mul_besselK_one_eq_integral (inv_pos.mpr hα) hr
    rw [zero_mul, Real.besselJ_zero_zero, mul_one, one_mul, div_eq_inv_mul]
    calc r ^ 2 * Real.besselK 1 (α * r) * Real.besselK 1 (α⁻¹ * r)
        = (r * Real.besselK 1 (α * r)) * (r * Real.besselK 1 (α⁻¹ * r)) := by ring
      _ = (α * α⁻¹) * ((∫ s in Ioi (0 : ℝ), Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s))) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))) := by rw [h1, h2]; ring
      _ = (∫ s in Ioi (0 : ℝ), Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s))) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t)) := by
          rw [mul_inv_cancel₀ hα.ne', one_mul]
  have hK_eq : ∀ s > 0, ∀ t > 0, (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) = K s t := by
    intro s hs t ht
    have hb : 0 < (s + t) / (4 * s * t) := by positivity
    have hsplit : (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) =
        Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) *
          ∫ r in Ioi (0 : ℝ), r ^ (0 : ℝ) *
            Real.exp (-((s + t) / (4 * s * t)) * r ^ (2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [c, f, g]
      rw [Real.rpow_zero, one_mul, one_mul, Real.rpow_two, exp_basset_mul hs ht]
    rw [hsplit, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb,
      show -((0 : ℝ) + 1) / 2 = -1 / 2 by norm_num,
      show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    dsimp only [K]
    have hpow : ((s + t) / (4 * s * t)) ^ (-1 / 2 : ℝ) =
        2 * (s * t) ^ (1 / 2 : ℝ) * (s + t) ^ (-1 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), div_inv_eq_mul,
        show (4 : ℝ) * s * t = 4 * (s * t) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      ring
    rw [hpow]
    ring
  have hfub := integral_bessel_fubini_change (c := c) (f := f) (g := g) (K := K)
    (by dsimp only [c, f, g]; fun_prop)
    (fun _ _ _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ _ _ ↦ (Real.exp_pos _).le)
    (fun r hr ↦ integrableOn_basset_one hα hr)
    (fun r hr ↦ integrableOn_basset_one (inv_pos.mpr hα) hr)
    ((integrableOn_Fvv_integrand hα 0).congr_fun hpt measurableSet_Ioi)
    (by dsimp only [K]; fun_prop)
    (fun s hs t ht ↦ by dsimp only [K]; positivity)
    hK_eq
  have hv_int : (∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
      ∫ v in Ioi (0 : ℝ), (3 * Real.pi / 4) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) *
        (α ^ 2 * v + α⁻¹ ^ 2) ^ (-5 / 2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hr_pos : 0 < α ^ 2 * v + α⁻¹ ^ 2 := by positivity
    have hinner : (∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
        (√Real.pi * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ)) *
          ∫ t in Ioi (0 : ℝ), t ^ ((5 / 2 : ℝ) - 1) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [K]
      have h1 : (t * v * t) ^ (1 / 2 : ℝ) = t * v ^ (1 / 2 : ℝ) := by
        rw [show t * v * t = t ^ 2 * v by ring, Real.mul_rpow (sq_nonneg t) hv.le,
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
        norm_num
      have h2 : (t * v + t) ^ (-1 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) := by
        rw [show t * v + t = t * (v + 1) by ring, Real.mul_rpow ht.le (by positivity)]
      have htpow : t * t * t ^ (-1 / 2 : ℝ) = t ^ ((5 / 2 : ℝ) - 1) := by
        calc t * t * t ^ (-1 / 2 : ℝ) = t ^ (2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
              rw [Real.rpow_two]; ring
          _ = t ^ ((5 / 2 : ℝ) - 1) := by rw [← Real.rpow_add ht]; congr 1; norm_num
      rw [h1, h2, show α ^ 2 * (t * v) + α⁻¹ ^ 2 * t = (α ^ 2 * v + α⁻¹ ^ 2) * t by ring]
      calc t * (√Real.pi * (t * v ^ (1 / 2 : ℝ)) *
              (t ^ (-1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ)) *
              Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t)))
          = √Real.pi * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) *
              ((t * t * t ^ (-1 / 2 : ℝ)) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t))) := by ring
        _ = √Real.pi * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) *
              (t ^ ((5 / 2 : ℝ) - 1) * Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2) * t))) := by rw [htpow]
    rw [hinner, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr_pos, Gamma_five_halves,
      one_div (α ^ 2 * v + α⁻¹ ^ 2), Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
      show -(5 / 2 : ℝ) = -5 / 2 by norm_num,
      show √Real.pi * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) *
          ((α ^ 2 * v + α⁻¹ ^ 2) ^ (-5 / 2 : ℝ) * (3 * √Real.pi / 4)) =
        (3 * (√Real.pi * √Real.pi) / 4) * v ^ (1 / 2 : ℝ) * (v + 1) ^ (-1 / 2 : ℝ) *
          (α ^ 2 * v + α⁻¹ ^ 2) ^ (-5 / 2 : ℝ) by ring,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hfub, hv_int, integral_Ioi_eq_integral_tan_sq,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  by_cases hne : θ = Real.pi / 2
  · subst hne; simp [Real.cos_pi_div_two]
  · have hmem : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2
    have hD_pos : 0 < 1 - (1 - α ^ 4) * Real.sin θ ^ 2 := by
      have : 1 - (1 - α ^ 4) * Real.sin θ ^ 2 = α ^ 4 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this]; positivity
    have hv1 : (Real.tan θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ / Real.cos θ := by
      rw [← Real.rpow_natCast (Real.tan θ) 2, ← Real.rpow_mul htan.le]
      norm_num [Real.tan_eq_sin_div_cos]
    have hv2 : (Real.tan θ ^ 2 + 1) ^ (-1 / 2 : ℝ) = Real.cos θ := by
      have hsec : Real.tan θ ^ 2 + 1 = (Real.cos θ ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']; nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hsec, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (Real.cos θ) 2,
        ← Real.rpow_mul hcos.le, show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num,
        Real.rpow_neg_one, inv_inv]
    have hv3 : (α ^ 2 * Real.tan θ ^ 2 + α⁻¹ ^ 2) ^ (-5 / 2 : ℝ) =
        α ^ 5 * Real.cos θ ^ 5 / (1 - (1 - α ^ 4) * Real.sin θ ^ 2) ^ (5 / 2 : ℝ) := by
      rw [tan_sq_denom_eq hα hcos.ne', Real.div_rpow hD_pos.le (by positivity),
        show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, Real.rpow_neg hD_pos.le,
        Real.rpow_neg (by positivity), div_inv_eq_mul, inv_mul_eq_div,
        Real.mul_rpow (sq_nonneg α) (sq_nonneg (Real.cos θ)),
        ← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le,
        ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos.le]
      norm_num
    rw [hv1, hv2, hv3]
    field_simp [Real.pi_pos.ne', hcos.ne', (Real.rpow_pos_of_pos hD_pos (5 / 2 : ℝ)).ne']
    ring

/-- Normalization of `Fss` at `(1, 0)`: `Fss 1 0 = 1`. -/
theorem Fss_one_zero : Fss 1 0 = 1 := by
  rw [Fss_zero_eq_trig zero_lt_one]
  simp only [one_pow, sub_self, zero_mul, sub_zero, Real.one_rpow, div_one, mul_one]
  rw [integral_sin_sq_mul_cos_sq_half_pi]
  field_simp [Real.pi_pos.ne']

/-- Normalization of `Fvv` at `(1, 0)`: `Fvv 1 0 = 1`. -/
theorem Fvv_one_zero : Fvv 1 0 = 1 := by
  rw [Fvv_zero_eq_trig zero_lt_one]
  simp only [one_pow, sub_self, zero_mul, sub_zero, Real.one_rpow, div_one, mul_one]
  rw [integral_sin_sq_mul_cos_sq_half_pi]
  field_simp [Real.pi_pos.ne']

private lemma elliptic_denom_pos {m : ℝ} (hm1 : m < 1) (θ : ℝ) :
    0 < 1 - m * Real.sin θ ^ 2 := by
  have h1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  rcases le_or_gt 0 m with hm0 | hm0
  · nlinarith
  · nlinarith [sq_nonneg (Real.sin θ)]

private lemma hasDerivAt_elliptic_Delta {m : ℝ} (hm1 : m < 1) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(1 - m * Real.sin x ^ 2))
      (-(m * Real.sin θ * Real.cos θ) / √(1 - m * Real.sin θ ^ 2)) θ := by
  have hD := elliptic_denom_pos hm1 θ
  have hsin2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    refine ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - m * Real.sin x ^ 2)
      (-(2 * m * Real.sin θ * Real.cos θ)) θ := by
    refine ((hasDerivAt_const θ (1 : ℝ)).fun_sub (hsin2.const_mul m)).congr_deriv ?_
    ring
  refine (hinner.sqrt hD.ne').congr_deriv ?_
  have hsq : √(1 - m * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hsq]

private lemma hasDerivAt_sin_mul_cos (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.cos x) (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
  refine ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ)).congr_deriv ?_
  ring

/-- Closed-form complete elliptic integral evaluation of `Fss α 0` for `0 < α < 1`. -/
theorem Fss_zero_eq_elliptic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Fss α 0 =
      16 * α ^ 3 *
        ((α ^ 4 + 1) * TauCeti.Real.legendreK (Real.sqrt (1 - α ^ 4)) -
          2 * TauCeti.Real.legendreEc (Real.sqrt (1 - α ^ 4))) /
        (Real.pi * (α ^ 4 - 1) ^ 2) := by
  set m : ℝ := 1 - α ^ 4
  have hα4_lt : α ^ 4 < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
  have hm0 : 0 < m := sub_pos.mpr hα4_lt
  have hm1 : m < 1 := by dsimp only [m]; linarith [pow_pos hα0 4]
  set k : ℝ := √m
  have hk_sq : k ^ 2 = m := Real.sq_sqrt hm0.le
  let Δ : ℝ → ℝ := fun θ ↦ √(1 - m * Real.sin θ ^ 2)
  have hΔ_pos : ∀ θ : ℝ, 0 < Δ θ := fun θ ↦ Real.sqrt_pos.mpr (elliptic_denom_pos hm1 θ)
  have hΔ_sq : ∀ θ : ℝ, Δ θ ^ 2 = 1 - m * Real.sin θ ^ 2 := fun θ ↦
    Real.sq_sqrt (elliptic_denom_pos hm1 θ).le
  let H : ℝ → ℝ := fun θ ↦ m * (Real.sin θ * Real.cos θ) / Δ θ
  let H' : ℝ → ℝ := fun θ ↦
    m ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 3 - (2 - m) / Δ θ + 2 * Δ θ
  have hH_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt H (H' θ) θ := by
    intro θ _
    have hnum := (hasDerivAt_sin_mul_cos θ).const_mul m
    refine (hnum.fun_div (hasDerivAt_elliptic_Delta hm1 θ) (hΔ_pos θ).ne').congr_deriv ?_
    have hD := hΔ_sq θ
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hΔ_ne : √(1 - m * Real.sin θ ^ 2) ≠ 0 := (hΔ_pos θ).ne'
    dsimp only [H', Δ] at hD ⊢
    field_simp [hΔ_ne]
    rw [show √(1 - m * Real.sin θ ^ 2) ^ 4 = (√(1 - m * Real.sin θ ^ 2) ^ 2) ^ 2 by ring,
      hD, hcos2]
    ring
  have hcont_Δ : Continuous Δ :=
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
  have hint_main : IntervalIntegrable
      (fun θ : ℝ ↦ m ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 3) volume 0 (Real.pi / 2) :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).mul (Real.continuous_cos.pow 2)).div
      (hcont_Δ.pow 3) fun θ ↦ pow_ne_zero 3 (hΔ_pos θ).ne').intervalIntegrable _ _
  have hint_K : IntervalIntegrable (fun θ : ℝ ↦ (2 - m) / Δ θ) volume 0 (Real.pi / 2) :=
    (continuous_const.div hcont_Δ fun θ ↦ (hΔ_pos θ).ne').intervalIntegrable _ _
  have hint_E : IntervalIntegrable (fun θ : ℝ ↦ 2 * Δ θ) volume 0 (Real.pi / 2) :=
    (continuous_const.mul hcont_Δ).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    ((hint_main.sub hint_K).add hint_E)
  have hH_ends : H (Real.pi / 2) - H 0 = 0 := by
    dsimp only [H]; simp [Real.cos_pi_div_two, Real.sin_zero]
  rw [hH_ends] at hftc
  have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), H' θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), m ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 3) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 - m) / Δ θ) +
        (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Δ θ) := by
    dsimp only [H']
    rw [intervalIntegral.integral_add (hint_main.sub hint_K) hint_E,
      intervalIntegral.integral_sub hint_main hint_K]
  have hK_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 - m) / Δ θ) =
      (2 - m) * TauCeti.Real.legendreK k := by
    rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, hk_sq, div_eq_mul_inv]
  have hE_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Δ θ) = 2 * TauCeti.Real.legendreEc k := by
    rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Δ]; rw [hk_sq, Real.sqrt_eq_rpow]
  have hI_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.cos θ ^ 2 / (1 - m * Real.sin θ ^ 2) ^ (3 / 2 : ℝ)) =
      ((2 - m) * TauCeti.Real.legendreK k - 2 * TauCeti.Real.legendreEc k) / m ^ 2 := by
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          m ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 3) =
        m ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * Real.cos θ ^ 2 / (1 - m * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h32 : (1 - m * Real.sin θ ^ 2) ^ (3 / 2 : ℝ) = Δ θ ^ 3 := by
        dsimp only [Δ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (elliptic_denom_pos hm1 θ).le]
        norm_num
      rw [h32]; ring
    rw [hsplit, hcongr, hK_int, hE_int] at hftc
    rw [eq_div_iff (pow_ne_zero 2 hm0.ne')]
    linarith
  rw [Fss_zero_eq_trig hα0, hI_eq, show m ^ 2 = (α ^ 4 - 1) ^ 2 by dsimp only [m]; ring,
    show 2 - m = α ^ 4 + 1 by dsimp only [m]; ring]
  have hne : α ^ 4 - 1 ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hne]

/-- Closed-form complete elliptic integral evaluation of `Fvv α 0` for `0 < α < 1`. -/
theorem Fvv_zero_eq_elliptic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Fvv α 0 =
      16 * α *
        ((α ^ 4 + 1) * TauCeti.Real.legendreEc (Real.sqrt (1 - α ^ 4)) -
          2 * α ^ 4 * TauCeti.Real.legendreK (Real.sqrt (1 - α ^ 4))) /
        (3 * Real.pi * (α ^ 4 - 1) ^ 2) := by
  set m : ℝ := 1 - α ^ 4
  have hα4_lt : α ^ 4 < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
  have hm0 : 0 < m := sub_pos.mpr hα4_lt
  have hm1 : m < 1 := by dsimp only [m]; linarith [pow_pos hα0 4]
  set k : ℝ := √m
  have hk_sq : k ^ 2 = m := Real.sq_sqrt hm0.le
  let Δ : ℝ → ℝ := fun θ ↦ √(1 - m * Real.sin θ ^ 2)
  have hΔ_pos : ∀ θ : ℝ, 0 < Δ θ := fun θ ↦ Real.sqrt_pos.mpr (elliptic_denom_pos hm1 θ)
  have hΔ_sq : ∀ θ : ℝ, Δ θ ^ 2 = 1 - m * Real.sin θ ^ 2 := fun θ ↦
    Real.sq_sqrt (elliptic_denom_pos hm1 θ).le
  let H : ℝ → ℝ := fun θ ↦
    m * (1 - m) * (Real.sin θ * Real.cos θ) / Δ θ ^ 3 -
      m * (2 - m) * (Real.sin θ * Real.cos θ) / Δ θ
  let H' : ℝ → ℝ := fun θ ↦
    3 * m ^ 2 * (1 - m) * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 5 -
      (2 - m) * Δ θ + 2 * (1 - m) / Δ θ
  have hH_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt H (H' θ) θ := by
    intro θ _
    have hP := hasDerivAt_sin_mul_cos θ
    have hΔd := hasDerivAt_elliptic_Delta hm1 θ
    have hΔ3d : HasDerivAt (fun x : ℝ ↦ Δ x ^ 3)
        (3 * Δ θ ^ 2 * (-(m * Real.sin θ * Real.cos θ) / Δ θ)) θ := by
      refine ((hasDerivAt_pow 3 (Δ θ)).comp θ hΔd).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    have ht1 := (hP.const_mul (m * (1 - m))).fun_div hΔ3d (pow_ne_zero 3 (hΔ_pos θ).ne')
    have ht2 := (hP.const_mul (m * (2 - m))).fun_div hΔd (hΔ_pos θ).ne'
    refine (ht1.fun_sub ht2).congr_deriv ?_
    have hD := hΔ_sq θ
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hΔ_ne : √(1 - m * Real.sin θ ^ 2) ≠ 0 := (hΔ_pos θ).ne'
    dsimp only [H', Δ] at hD ⊢
    field_simp [hΔ_ne]
    rw [show √(1 - m * Real.sin θ ^ 2) ^ 6 = (√(1 - m * Real.sin θ ^ 2) ^ 2) ^ 3 by ring,
      show √(1 - m * Real.sin θ ^ 2) ^ 4 = (√(1 - m * Real.sin θ ^ 2) ^ 2) ^ 2 by ring,
      hD, hcos2]
    ring
  have hcont_Δ : Continuous Δ :=
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
  have hint_main : IntervalIntegrable
      (fun θ : ℝ ↦ 3 * m ^ 2 * (1 - m) * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 5)
      volume 0 (Real.pi / 2) :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).mul (Real.continuous_cos.pow 2)).div
      (hcont_Δ.pow 5) fun θ ↦ pow_ne_zero 5 (hΔ_pos θ).ne').intervalIntegrable _ _
  have hint_E : IntervalIntegrable (fun θ : ℝ ↦ (2 - m) * Δ θ) volume 0 (Real.pi / 2) :=
    (continuous_const.mul hcont_Δ).intervalIntegrable _ _
  have hint_K : IntervalIntegrable (fun θ : ℝ ↦ 2 * (1 - m) / Δ θ) volume 0 (Real.pi / 2) :=
    (continuous_const.div hcont_Δ fun θ ↦ (hΔ_pos θ).ne').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    ((hint_main.sub hint_E).add hint_K)
  have hH_ends : H (Real.pi / 2) - H 0 = 0 := by
    dsimp only [H]; simp [Real.cos_pi_div_two, Real.sin_zero]
  rw [hH_ends] at hftc
  have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), H' θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        3 * m ^ 2 * (1 - m) * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 5) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 - m) * Δ θ) +
        (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (1 - m) / Δ θ) := by
    dsimp only [H']
    rw [intervalIntegral.integral_add (hint_main.sub hint_E) hint_K,
      intervalIntegral.integral_sub hint_main hint_E]
  have hE_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 - m) * Δ θ) =
      (2 - m) * TauCeti.Real.legendreEc k := by
    rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Δ]; rw [hk_sq, Real.sqrt_eq_rpow]
  have hK_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (1 - m) / Δ θ) =
      2 * (1 - m) * TauCeti.Real.legendreK k := by
    rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, hk_sq, div_eq_mul_inv]
  have hI_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * Real.cos θ ^ 2 / (1 - m * Real.sin θ ^ 2) ^ (5 / 2 : ℝ)) =
      ((2 - m) * TauCeti.Real.legendreEc k - 2 * (1 - m) * TauCeti.Real.legendreK k) /
        (3 * m ^ 2 * (1 - m)) := by
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          3 * m ^ 2 * (1 - m) * Real.sin θ ^ 2 * Real.cos θ ^ 2 / Δ θ ^ 5) =
        (3 * m ^ 2 * (1 - m)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * Real.cos θ ^ 2 / (1 - m * Real.sin θ ^ 2) ^ (5 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h52 : (1 - m * Real.sin θ ^ 2) ^ (5 / 2 : ℝ) = Δ θ ^ 5 := by
        dsimp only [Δ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5,
          ← Real.rpow_mul (elliptic_denom_pos hm1 θ).le]
        norm_num
      rw [h52]; ring
    rw [hsplit, hcongr, hE_int, hK_int] at hftc
    have hden_ne : 3 * m ^ 2 * (1 - m) ≠ 0 := by positivity
    rw [eq_div_iff hden_ne]
    linarith
  rw [Fvv_zero_eq_trig hα0, hI_eq, show 1 - m = α ^ 4 by dsimp only [m]; ring,
    show 2 - m = α ^ 4 + 1 by dsimp only [m]; ring,
    show m ^ 2 = (α ^ 4 - 1) ^ 2 by dsimp only [m]; ring]
  have hne : α ^ 4 - 1 ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hne, hα0.ne']

/-! ### Basset integral representation and closed forms for `Fvs` -/

private lemma hankelKernel1D_one (z : ℝ) : MeasureTheory.hankelKernel1D 1 z = Real.besselJ 0 z := by
  by_cases hz : z = 0
  · subst hz
    rw [MeasureTheory.hankelKernel1D_zero, Real.besselJ_zero_zero]
    norm_num [Real.Gamma_one]
  · rw [MeasureTheory.hankelKernel1D_of_ne_zero 1 hz]
    norm_num

/-- Finite-interval Basset representation of `Fvs α lam` for `α > 0` and `lam ≥ 0`. -/
theorem Fvs_eq_integral_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Fvs α lam = 2 * α⁻¹ *
      ∫ w in Set.Ioo (0 : ℝ) 1,
        (1 - w) / (α ^ 2 * w + α⁻¹ ^ 2 * (1 - w) + lam ^ 2 * w * (1 - w)) ^ 2 := by
  rw [Fvs_def]
  let c : ℝ → ℝ := fun r ↦ α⁻¹ * r * Real.besselJ 0 (lam * r)
  let f : ℝ → ℝ → ℝ := fun r s ↦ s⁻¹ * Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s))
  let g : ℝ → ℝ → ℝ := fun r t ↦ Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))
  let K : ℝ → ℝ → ℝ := fun s t ↦
    2 * α⁻¹ * (t / (s + t)) *
      Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t + lam ^ 2 * s * t / (s + t)))
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      2 * (r ^ 2 * Real.besselJ 0 (lam * r) * Real.besselK 0 (α * r) * Real.besselK 1 (r / α)) =
        c r * (∫ s in Ioi (0 : ℝ), f r s) * (∫ t in Ioi (0 : ℝ), g r t) := by
    intro r hr
    dsimp only [c, f, g]
    have hK0 := two_mul_besselK_zero_eq_integral hα hr
    have hK1 := mul_besselK_one_eq_integral (inv_pos.mpr hα) hr
    have hK1' : α * (r * Real.besselK 1 (α⁻¹ * r)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t)) := by
      rw [hK1, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    rw [← hK0, ← hK1', div_eq_inv_mul]
    field_simp [hα.ne']
  have hJ_meas : Measurable fun r : ℝ ↦ Real.besselJ 0 (lam * r) :=
    ((by simpa using Real.continuous_besselJ_natCast 0 : Continuous (Real.besselJ 0)).comp
      (continuous_const_mul lam)).measurable
  have hmeas : Measurable fun z : ℝ × ℝ × ℝ ↦ c z.1 * (f z.1 z.2.1 * g z.1 z.2.2) := by
    dsimp only [c, f, g]
    exact ((measurable_const.mul measurable_fst).mul (hJ_meas.comp measurable_fst)).mul
      (by fun_prop)
  have hK_eq : ∀ s > 0, ∀ t > 0, (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) = K s t := by
    intro s hs t ht
    have ha_pos : 0 < (s + t) / (4 * s * t) := by positivity
    have hsplit : (∫ r in Ioi (0 : ℝ), c r * (f r s * g r t)) =
        (α⁻¹ * s⁻¹ * Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t))) *
          ∫ r in Ioi (0 : ℝ), Real.exp (-((s + t) / (4 * s * t)) * r ^ 2) *
            MeasureTheory.hankelKernel1D 1 (r * lam) * r ^ (1 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [c, f, g]
      rw [hankelKernel1D_one, mul_comm r lam, Real.rpow_one,
        show α⁻¹ * r * Real.besselJ 0 (lam * r) * (s⁻¹ * Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s)) *
            Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))) =
          α⁻¹ * s⁻¹ * r * Real.besselJ 0 (lam * r) *
            (Real.exp (-α ^ 2 * s - r ^ 2 / (4 * s)) *
              Real.exp (-α⁻¹ ^ 2 * t - r ^ 2 / (4 * t))) by ring,
        exp_basset_mul hs ht]
      ring
    rw [hsplit, MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D (by norm_num) ha_pos hlam]
    dsimp only [K]
    rw [show -((1 : ℝ) + 1) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hexp2 : Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) *
        Real.exp (-lam ^ 2 / (4 * ((s + t) / (4 * s * t)))) =
        Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t + lam ^ 2 * s * t / (s + t))) := by
      rw [← Real.exp_add]; congr 1
      field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']; ring
    calc α⁻¹ * s⁻¹ * Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) *
            ((2 * ((s + t) / (4 * s * t)))⁻¹ *
              Real.exp (-lam ^ 2 / (4 * ((s + t) / (4 * s * t)))))
        = (α⁻¹ * s⁻¹ * (2 * ((s + t) / (4 * s * t)))⁻¹) *
            (Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t)) *
              Real.exp (-lam ^ 2 / (4 * ((s + t) / (4 * s * t))))) := by ring
      _ = 2 * α⁻¹ * (t / (s + t)) *
            Real.exp (-(α ^ 2 * s + α⁻¹ ^ 2 * t + lam ^ 2 * s * t / (s + t))) := by
          rw [hexp2]; congr 1; field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']; ring
  have hfub := integral_bessel_fubini_change (c := c) (f := f) (g := g) (K := K)
    hmeas
    (fun _ _ s hs ↦ mul_nonneg (inv_nonneg.mpr hs.le) (Real.exp_pos _).le)
    (fun _ _ _ _ ↦ (Real.exp_pos _).le)
    (fun r hr ↦ integrableOn_basset_zero hα hr)
    (fun r hr ↦ integrableOn_basset_one (inv_pos.mpr hα) hr)
    (IntegrableOn.congr_fun ((integrableOn_Fvs_integrand hα lam).const_mul 2) hpt measurableSet_Ioi)
    (by dsimp only [K]; fun_prop)
    (fun s hs t ht ↦ by dsimp only [K]; positivity)
    hK_eq
  have hv_int : (∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
      2 * α⁻¹ * ∫ v in Ioi (0 : ℝ),
        (v + 1)⁻¹ / (α ^ 2 * v + α⁻¹ ^ 2 + lam ^ 2 * v / (v + 1)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hr_pos : 0 < α ^ 2 * v + α⁻¹ ^ 2 + lam ^ 2 * v / (v + 1) := by positivity
    have hinner : (∫ t in Ioi (0 : ℝ), t * K (t * v) t) =
        (2 * α⁻¹ * (v + 1)⁻¹) *
          ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) *
            Real.exp (-((α ^ 2 * v + α⁻¹ ^ 2 + lam ^ 2 * v / (v + 1)) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [K]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show t / (t * v + t) = (v + 1)⁻¹ by
          field_simp [ht.ne', (by positivity : (0 : ℝ) < v + 1).ne'],
        show α ^ 2 * (t * v) + α⁻¹ ^ 2 * t + lam ^ 2 * (t * v) * t / (t * v + t) =
          (α ^ 2 * v + α⁻¹ ^ 2 + lam ^ 2 * v / (v + 1)) * t by
          field_simp [ht.ne', (by positivity : (0 : ℝ) < v + 1).ne']]
      ring
    rw [hinner, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr_pos,
      Real.Gamma_two, mul_one, Real.rpow_two, one_div, inv_pow]
    ring
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt, hfub, hv_int]
  congr 1
  have himg : (fun w : ℝ ↦ w / (1 - w)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      exact div_pos hw0 (sub_pos.mpr hw1)
    · intro hv
      refine ⟨v / (v + 1), ⟨div_pos hv (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
      field_simp [(by positivity : (0 : ℝ) < v + 1).ne']
      ring
  have hinj : InjOn (fun w : ℝ ↦ w / (1 - w)) (Ioo 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmul := (div_eq_div_iff (sub_pos.mpr hw₁.2).ne' (sub_pos.mpr hw₂.2).ne').mp heq
    linarith
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x / (1 - x)) (((1 - w) ^ 2)⁻¹) (Ioo 0 1) w := by
    intro w hw
    have h1 : 1 - w ≠ 0 := (sub_pos.mpr hw.2).ne'
    have hd := (hasDerivAt_id w).fun_div ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)) h1
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq]
    field_simp [h1]
    ring
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have hQ : 0 < α ^ 2 * w + α⁻¹ ^ 2 * (1 - w) + lam ^ 2 * w * (1 - w) := by
    have : 0 < α ^ 2 * w := mul_pos (sq_pos_of_pos hα) hw.1
    have : 0 < α⁻¹ ^ 2 * (1 - w) := mul_pos (sq_pos_of_pos (inv_pos.mpr hα)) h1w
    have : 0 ≤ lam ^ 2 * w * (1 - w) := mul_nonneg (mul_nonneg (sq_nonneg lam) hw.1.le) h1w.le
    linarith
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1w))]
  have hvp1 : w / (1 - w) + 1 = (1 - w)⁻¹ := by field_simp [h1w.ne']; ring
  have hden : α ^ 2 * (w / (1 - w)) + α⁻¹ ^ 2 + lam ^ 2 * (w / (1 - w)) / (w / (1 - w) + 1) =
      (α ^ 2 * w + α⁻¹ ^ 2 * (1 - w) + lam ^ 2 * w * (1 - w)) / (1 - w) := by
    rw [hvp1]; field_simp [h1w.ne']
  rw [hden, hvp1, inv_inv]
  field_simp [h1w.ne', hQ.ne']

/-- Normalization of `Fvs` at `(1, 0)`: `Fvs 1 0 = 1`. -/
theorem Fvs_one_zero : Fvs 1 0 = 1 := by
  rw [Fvs_eq_integral_Ioo zero_lt_one le_rfl, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcongr : (∫ w in (0 : ℝ)..1,
        (1 - w) / ((1 : ℝ) ^ 2 * w + (1 : ℝ)⁻¹ ^ 2 * (1 - w) + 0 ^ 2 * w * (1 - w)) ^ 2) =
      ∫ w in (0 : ℝ)..1, (1 - w) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
  rw [hcongr]
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - w) w := fun w _ ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by
      simpa using hasDerivAt_pow 2 w
    exact ((hasDerivAt_id w).fun_sub (hsq.div_const (2 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  norm_num

/-- Rational-logarithmic closed-form evaluation of `Fvs α 0` for `α > 0`, `α ≠ 1`. -/
theorem Fvs_zero_eq_closed {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Fvs α 0 = 2 * α ^ 3 * (α ^ 4 - 4 * Real.log α - 1) / (α ^ 4 - 1) ^ 2 := by
  rw [Fvs_eq_integral_Ioo hα0 le_rfl, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  set A : ℝ := α ^ 2 - α⁻¹ ^ 2
  set B : ℝ := α⁻¹ ^ 2
  have hα4_ne : α ^ 4 - 1 ≠ 0 := by
    intro h
    have h2 : α ^ 2 = 1 := by nlinarith [sq_nonneg (α ^ 2 - 1), sq_nonneg α]
    have h3 : (α - 1) * (α + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hα1 (by linarith)
    · linarith
  have hA_ne : A ≠ 0 := by
    have hAe : A = (α ^ 4 - 1) / α ^ 2 := by dsimp only [A]; field_simp [hα0.ne']
    rw [hAe]
    exact div_ne_zero hα4_ne (pow_ne_zero 2 hα0.ne')
  have hlin_pos : ∀ w ∈ uIcc (0 : ℝ) 1, 0 < A * w + B := by
    intro w hw
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hw
    rw [show A * w + B = α ^ 2 * w + α⁻¹ ^ 2 * (1 - w) by dsimp only [A, B]; ring]
    rcases eq_or_lt_of_le hw.1 with rfl | hw0
    · norm_num; positivity
    · have : 0 < α ^ 2 * w := mul_pos (sq_pos_of_pos hα0) hw0
      have : 0 ≤ α⁻¹ ^ 2 * (1 - w) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw.2)
      linarith
  have hcongr : (∫ w in (0 : ℝ)..1,
        (1 - w) / (α ^ 2 * w + α⁻¹ ^ 2 * (1 - w) + 0 ^ 2 * w * (1 - w)) ^ 2) =
      ∫ w in (0 : ℝ)..1, (1 - w) / (A * w + B) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by congr 2; dsimp only [A, B]; ring
  rw [hcongr]
  let G : ℝ → ℝ := fun w ↦ -Real.log (A * w + B) / A ^ 2 - (A + B) / (A ^ 2 * (A * w + B))
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1, HasDerivAt G ((1 - w) / (A * w + B) ^ 2) w := by
    intro w hw
    have hpos := hlin_pos w hw
    have hlin : HasDerivAt (fun x : ℝ ↦ A * x + B) A w := by
      simpa using ((hasDerivAt_id w).const_mul A).add_const B
    have h1 := ((hlin.log hpos.ne').neg).div_const (A ^ 2)
    have h2 := (hasDerivAt_const w (A + B)).fun_div (hlin.const_mul (A ^ 2))
      (mul_ne_zero (pow_ne_zero 2 hA_ne) hpos.ne')
    refine (h1.fun_sub h2).congr_deriv ?_
    field_simp [hA_ne, hpos.ne']
    ring
  have hint : IntervalIntegrable (fun w : ℝ ↦ (1 - w) / (A * w + B) ^ 2) volume 0 1 :=
    ((continuous_const.sub continuous_id).continuousOn.div
      (((continuous_const.mul continuous_id).add continuous_const).pow 2).continuousOn
      fun w hw ↦ pow_ne_zero 2 (hlin_pos w hw).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  have hAB : A + B = α ^ 2 := by dsimp only [A, B]; ring
  rw [show A * 1 + B = α ^ 2 by linarith, show A * 0 + B = α⁻¹ ^ 2 by dsimp only [B]; ring, hAB,
    show Real.log (α ^ 2) = 2 * Real.log α by rw [Real.log_pow]; push_cast; ring,
    show Real.log (α⁻¹ ^ 2) = -(2 * Real.log α) by
      rw [Real.log_pow, Real.log_inv]; push_cast; ring,
    show A ^ 2 = (α ^ 4 - 1) ^ 2 / α ^ 4 by dsimp only [A]; field_simp [hα0.ne']]
  field_simp [hα0.ne', hα4_ne]
  ring

private lemma half_log_eq_arsinh {lam : ℝ} (hlam : 0 < lam) :
    Real.log ((√(lam ^ 2 + 4) / lam + 1) / (√(lam ^ 2 + 4) / lam - 1)) / 2 =
      Real.arsinh (lam / 2) := by
  set s : ℝ := √(lam ^ 2 + 4)
  have hs_sq : s ^ 2 = lam ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs_gt : lam < s := by
    have : lam ^ 2 < s ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (lam ^ 2 + 4)]
  have hval_pos : 0 < lam / 2 + √(1 + (lam / 2) ^ 2) := by positivity
  have hsqrt_eq : √(1 + (lam / 2) ^ 2) = s / 2 := by
    have hsq : (s / 2) ^ 2 = 1 + (lam / 2) ^ 2 := by
      calc (s / 2) ^ 2 = s ^ 2 / 4 := by ring
        _ = (lam ^ 2 + 4) / 4 := by rw [hs_sq]
        _ = 1 + (lam / 2) ^ 2 := by ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hratio : (s / lam + 1) / (s / lam - 1) = (lam / 2 + √(1 + (lam / 2) ^ 2)) ^ 2 := by
    rw [hsqrt_eq]
    have hne : s - lam ≠ 0 := by linarith
    rw [show (s / lam + 1) / (s / lam - 1) = (s + lam) / (s - lam) by field_simp [hlam.ne', hne]]
    field_simp [hne]
    nlinarith [hs_sq]
  apply Real.exp_injective
  rw [Real.exp_arsinh, hratio, Real.log_pow, Nat.cast_ofNat,
    show 2 * Real.log (lam / 2 + √(1 + (lam / 2) ^ 2)) / 2 =
      Real.log (lam / 2 + √(1 + (lam / 2) ^ 2)) by ring,
    Real.exp_log hval_pos]

/-- Explicit closed-form evaluation of `Fvs 1 lam` for `lam > 0`. -/
theorem Fvs_one_eq_closed {lam : ℝ} (hlam : 0 < lam) :
    Fvs 1 lam =
      2 * (1 / (lam ^ 2 + 4) +
        4 * Real.arsinh (lam / 2) / (lam * (lam ^ 2 + 4) ^ (3 / 2 : ℝ))) := by
  rw [Fvs_eq_integral_Ioo zero_lt_one hlam.le, inv_one, mul_one,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hsimp_int : (∫ w in (0 : ℝ)..1,
        (1 - w) / ((1 : ℝ) ^ 2 * w + (1 : ℝ) ^ 2 * (1 - w) + lam ^ 2 * w * (1 - w)) ^ 2) =
      ∫ w in (0 : ℝ)..1, (1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by congr 2; ring
  rw [hsimp_int]
  have hsymm : (∫ w in (0 : ℝ)..1, (1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2) =
      ∫ w in (0 : ℝ)..1, w / (1 + lam ^ 2 * w * (1 - w)) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ ↦ (1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
  have hden_pos : ∀ w ∈ uIcc (0 : ℝ) 1, 0 < 1 + lam ^ 2 * w * (1 - w) := by
    intro w hw
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hw
    have : 0 ≤ lam ^ 2 * w * (1 - w) :=
      mul_nonneg (mul_nonneg (sq_nonneg lam) hw.1) (sub_nonneg.mpr hw.2)
    linarith
  have hden_cont : Continuous (fun w : ℝ ↦ (1 + lam ^ 2 * w * (1 - w)) ^ 2) :=
    (continuous_const.add ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id))).pow 2
  have hint1 : IntervalIntegrable
      (fun w : ℝ ↦ (1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2) volume 0 1 :=
    ((continuous_const.sub continuous_id).continuousOn.div hden_cont.continuousOn
      fun w hw ↦ pow_ne_zero 2 (hden_pos w hw).ne').intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun w : ℝ ↦ w / (1 + lam ^ 2 * w * (1 - w)) ^ 2) volume 0 1 :=
    (continuous_id.continuousOn.div hden_cont.continuousOn
      fun w hw ↦ pow_ne_zero 2 (hden_pos w hw).ne').intervalIntegrable
  have hdouble : 2 * (∫ w in (0 : ℝ)..1, (1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2) =
      ∫ w in (0 : ℝ)..1, 1 / (1 + lam ^ 2 * w * (1 - w)) ^ 2 := by
    have hadd := (intervalIntegral.integral_add hint1 hint2).symm
    have hsum : (∫ w in (0 : ℝ)..1,
          ((1 - w) / (1 + lam ^ 2 * w * (1 - w)) ^ 2 +
            w / (1 + lam ^ 2 * w * (1 - w)) ^ 2)) =
        ∫ w in (0 : ℝ)..1, 1 / (1 + lam ^ 2 * w * (1 - w)) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [← add_div, sub_add_cancel]
    linarith [hadd, hsum, hsymm]
  rw [hdouble]
  set a : ℝ := √(lam ^ 2 + 4) / lam
  have ha_sq : a ^ 2 = (lam ^ 2 + 4) / lam ^ 2 := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have ha_gt : 1 < a := by
    dsimp only [a]; rw [one_lt_div hlam]
    have : lam ^ 2 < √(lam ^ 2 + 4) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg (lam ^ 2 + 4)]
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt
  let u : ℝ → ℝ := fun w ↦ 2 * w - 1
  have hu_bound : ∀ w ∈ uIcc (0 : ℝ) 1, |u w| ≤ 1 := by
    intro w hw
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hw
    dsimp only [u]; rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hapu_pos : ∀ w ∈ uIcc (0 : ℝ) 1, 0 < a + u w := fun w hw ↦ by
    have := (abs_le.mp (hu_bound w hw)).1; linarith
  have hamu_pos : ∀ w ∈ uIcc (0 : ℝ) 1, 0 < a - u w := fun w hw ↦ by
    have := (abs_le.mp (hu_bound w hw)).2; linarith
  have hdiff_pos : ∀ w ∈ uIcc (0 : ℝ) 1, 0 < a ^ 2 - u w ^ 2 := fun w hw ↦ by
    have := hapu_pos w hw; have := hamu_pos w hw; nlinarith
  let F : ℝ → ℝ := fun w ↦
    (4 / lam ^ 4) * (u w / (a ^ 2 * (a ^ 2 - u w ^ 2)) +
      Real.log ((a + u w) / (a - u w)) / (2 * a ^ 3))
  have hF_deriv : ∀ w ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (1 + lam ^ 2 * w * (1 - w)) ^ 2) w := by
    intro w hw
    have hu_d : HasDerivAt u 2 w := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) 2 w := by
        simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
      simpa [u] using h1.fun_sub (hasDerivAt_const w (1 : ℝ))
    have h1_den : HasDerivAt (fun x : ℝ ↦ a ^ 2 * (a ^ 2 - u x ^ 2))
        (a ^ 2 * (-(2 * u w * 2))) w := by
      have hsq : HasDerivAt (fun x : ℝ ↦ u x ^ 2) (2 * u w * 2) w := by
        refine ((hasDerivAt_pow 2 (u w)).comp w hu_d).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      simpa using ((hasDerivAt_const w (a ^ 2)).fun_sub hsq).const_mul (a ^ 2)
    have ht1 := hu_d.fun_div h1_den (mul_ne_zero (pow_ne_zero 2 ha_pos.ne') (hdiff_pos w hw).ne')
    have hquot := ((hasDerivAt_const w a).fun_add hu_d).fun_div
      ((hasDerivAt_const w a).fun_sub hu_d) (hamu_pos w hw).ne'
    have hlog_d := (hquot.log (div_pos (hapu_pos w hw) (hamu_pos w hw)).ne').div_const (2 * a ^ 3)
    refine ((ht1.fun_add hlog_d).const_mul (4 / lam ^ 4)).congr_deriv ?_
    have hden_rel : 1 + lam ^ 2 * w * (1 - w) = (lam ^ 2 / 4) * (a ^ 2 - u w ^ 2) := by
      dsimp only [u]; rw [ha_sq]; field_simp [hlam.ne']; ring
    rw [hden_rel]
    field_simp [hlam.ne', ha_pos.ne', (hdiff_pos w hw).ne',
      (hapu_pos w hw).ne', (hamu_pos w hw).ne']
    ring
  have hint_full : IntervalIntegrable
      (fun w : ℝ ↦ 1 / (1 + lam ^ 2 * w * (1 - w)) ^ 2) volume 0 1 :=
    (continuousOn_const.div hden_cont.continuousOn
      fun w hw ↦ pow_ne_zero 2 (hden_pos w hw).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_full]
  dsimp only [F, u]
  have hlog_neg : Real.log ((a + (2 * 0 - 1)) / (a - (2 * 0 - 1))) =
      -Real.log ((a + 1) / (a - 1)) := by
    rw [show a + (2 * (0 : ℝ) - 1) = a - 1 by ring,
      show a - (2 * (0 : ℝ) - 1) = a + 1 by ring, ← Real.log_inv, inv_div]
  rw [hlog_neg, show (2 : ℝ) * 1 - 1 = 1 by norm_num, show (2 : ℝ) * 0 - 1 = -1 by norm_num,
    show Real.log ((a + 1) / (a - 1)) = 2 * Real.arsinh (lam / 2) by
      have := half_log_eq_arsinh hlam; dsimp only [a]; linarith]
  have ha3 : a ^ 3 = (lam ^ 2 + 4) ^ (3 / 2 : ℝ) / lam ^ 3 := by
    dsimp only [a]
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcomb :
      (4 / lam ^ 4) * (1 / (a ^ 2 * (a ^ 2 - 1 ^ 2)) + 2 * Real.arsinh (lam / 2) / (2 * a ^ 3)) -
        (4 / lam ^ 4) *
          (-1 / (a ^ 2 * (a ^ 2 - (-1) ^ 2)) + -(2 * Real.arsinh (lam / 2)) / (2 * a ^ 3)) =
      (8 / lam ^ 4) / (a ^ 2 * (a ^ 2 - 1)) +
        (8 / lam ^ 4) * Real.arsinh (lam / 2) / a ^ 3 := by
    have hne : a ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hlam.ne', ha_pos.ne', hne]; ring
  rw [hcomb, ha_sq, ha3]
  have h32_pos : 0 < (lam ^ 2 + 4) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  field_simp [hlam.ne', (by positivity : (0 : ℝ) < lam ^ 2 + 4).ne', h32_pos.ne']
  ring

end Papers.arxiv_2505_14649
