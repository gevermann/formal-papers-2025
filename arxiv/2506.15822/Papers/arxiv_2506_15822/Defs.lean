module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Osmar R. Severiano, "Dynamics
   for affine composition operators on weighted Bergman space of a half plane",
   arXiv:2506.15822, https://arxiv.org/abs/2506.15822v1, DOI:
   https://doi.org/10.1007/s00574-025-00491-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneSpace.WeightedBergmanLaplace
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Core Definitions and Estimates for Affine Composition Operators

This module provides the shared definitions, operator representations, and norm estimates for
Artur Blois and Osmar R. Severiano, *Dynamics for affine composition operators on weighted Bergman
space of a half plane* (`arXiv:2506.15822v1`):

* Affine self-maps `affineSymbol a b w = a * w + b` of the open right half-plane and their iterates
  (Section 2.2, equations (2.3)–(2.4)).
* The Laplace-side operator `laplaceAffineOp`, the Bergman-space affine composition operator
  `affineCompOp`, its adjoint action, Proposition 3.1 norm estimates, the invertible equivalence
  `affineCompEquiv` for `b.re = 0`, and the $L^2(\mathbb{R})$ conjugate `realLineAffineOp`.
* Linear dynamics definitions (Section 2.3, Definitions 2.3–2.7): irregular vectors, Li–Yorke
  chaos, expansivity and uniform/positive variants, positive pseudo-orbits and shadowing,
  hyperbolic operators, and absolute Cesàro boundedness.
-/

namespace Papers.arxiv_2506_15822

open scoped ComplexConjugate InnerProductSpace ENNReal
open Complex MeasureTheory Filter Set

noncomputable section

public section

/-! ### Section 1: Affine Symbols and Iterates -/

section AffineSymbols

/-- The affine self-map `φ(w) = a * w + b` of the open right half-plane (eq. (2.3)). -/
def affineSymbol (a : ℝ) (b : ℂ) (w : ℂ) : ℂ :=
  (a : ℂ) * w + b

/-- Evaluation formula for `affineSymbol`. -/
@[simp] theorem affineSymbol_apply (a : ℝ) (b w : ℂ) :
    affineSymbol a b w = (a : ℂ) * w + b := by rfl

/-- For `a > 0` and `b.re ≥ 0`, `affineSymbol a b` maps `openRightHalfPlane` into itself. -/
theorem mapsTo_affineSymbol {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re) :
    Set.MapsTo (affineSymbol a b) Complex.openRightHalfPlane Complex.openRightHalfPlane := by
  intro w hw
  simp only [Complex.mem_openRightHalfPlane_iff, affineSymbol_apply, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hw ⊢
  nlinarith

/-- `affineSymbol a b` is holomorphic on `openRightHalfPlane`. -/
theorem differentiableOn_affineSymbol (a : ℝ) (b : ℂ) :
    DifferentiableOn ℂ (affineSymbol a b) Complex.openRightHalfPlane := by
  have h : Differentiable ℂ (affineSymbol a b) :=
    (differentiable_const (a : ℂ)).mul differentiable_id |>.add (differentiable_const b)
  exact h.differentiableOn

/-- The additive shift of the `n`-th iterate of `affineSymbol a b` (eq. (2.4)). -/
def affineIterateShift (a : ℝ) (b : ℂ) (n : ℕ) : ℂ :=
  if a = 1 then (n : ℂ) * b else (((1 - a ^ n) / (1 - a) : ℝ) : ℂ) * b

/-- Definitional expansion of `affineIterateShift`. -/
theorem affineIterateShift_def (a : ℝ) (b : ℂ) (n : ℕ) :
    affineIterateShift a b n =
      if a = 1 then (n : ℂ) * b else (((1 - a ^ n) / (1 - a) : ℝ) : ℂ) * b := by rfl

/-- Explicit `n`-th iterate of `affineSymbol 1 b`: `φ^[n](w) = w + n * b` (eq. (2.4)). -/
theorem affineSymbol_iterate_eq_one (b : ℂ) (n : ℕ) (w : ℂ) :
    (affineSymbol 1 b)^[n] w = w + (n : ℂ) * b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, affineSymbol_apply]
    push_cast
    ring

/-- Explicit `n`-th iterate of `affineSymbol a b` for `a ≠ 1` (eq. (2.4)). -/
theorem affineSymbol_iterate_ne_one {a : ℝ} (ha : a ≠ 1) (b : ℂ) (n : ℕ) (w : ℂ) :
    (affineSymbol a b)^[n] w =
      ((a ^ n : ℝ) : ℂ) * w + (((1 - a ^ n) / (1 - a) : ℝ) : ℂ) * b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, affineSymbol_apply]
    have h1a : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr ha.symm
    have hcoeff : a * ((1 - a ^ k) / (1 - a)) + 1 = (1 - a ^ (k + 1)) / (1 - a) := by
      field_simp [h1a]
      ring
    have hcoeffC : (a : ℂ) * (((1 - a ^ k) / (1 - a) : ℝ) : ℂ) + 1 =
        (((1 - a ^ (k + 1)) / (1 - a) : ℝ) : ℂ) := by
      exact_mod_cast hcoeff
    calc (a : ℂ) * (((a ^ k : ℝ) : ℂ) * w + (((1 - a ^ k) / (1 - a) : ℝ) : ℂ) * b) + b
        = ((a * a ^ k : ℝ) : ℂ) * w +
            ((a : ℂ) * (((1 - a ^ k) / (1 - a) : ℝ) : ℂ) + 1) * b := by
            push_cast; ring
      _ = ((a ^ (k + 1) : ℝ) : ℂ) * w + (((1 - a ^ (k + 1)) / (1 - a) : ℝ) : ℂ) * b := by
            rw [hcoeffC, pow_succ']

/-- Unified `n`-th iterate formula for `affineSymbol a b` (eq. (2.4)). -/
theorem affineSymbol_iterate (a : ℝ) (b : ℂ) (n : ℕ) (w : ℂ) :
    (affineSymbol a b)^[n] w = affineSymbol (a ^ n) (affineIterateShift a b n) w := by
  by_cases ha : a = 1
  · subst ha
    rw [affineSymbol_iterate_eq_one, affineSymbol_apply, affineIterateShift_def]
    simp
  · rw [affineSymbol_iterate_ne_one ha, affineSymbol_apply, affineIterateShift_def]
    simp [ha]

private lemma geom_ratio_eq_sum {a : ℝ} (ha : a ≠ 1) (n : ℕ) :
    (1 - a ^ n) / (1 - a) = ∑ k ∈ Finset.range n, a ^ k := by
  have h := geom_sum_eq ha n
  have h1a : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  rw [h]
  field_simp [h1a, ha1]
  ring

/-- The real part of `affineIterateShift a b n` is nonnegative when `a > 0` and `b.re ≥ 0`. -/
theorem affineIterateShift_re_nonneg {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re) (n : ℕ) :
    0 ≤ (affineIterateShift a b n).re := by
  rw [affineIterateShift_def]
  split_ifs with h
  · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg n) hb
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [geom_ratio_eq_sum h n]
    exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ pow_nonneg ha.le k) hb

/-- The real part of `affineIterateShift a b n` is strictly positive when `a > 0`, `b.re > 0`,
and `n > 0`. -/
theorem affineIterateShift_re_pos {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 < b.re)
    {n : ℕ} (hn : 0 < n) :
    0 < (affineIterateShift a b n).re := by
  rw [affineIterateShift_def]
  split_ifs with h
  · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hn) hb
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [geom_ratio_eq_sum h n]
    have hsum : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, a ^ k := by
      have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
      simpa using Finset.single_le_sum (fun k _ ↦ pow_nonneg ha.le k) h0
    exact mul_pos (by linarith) hb

/-- When `b.re = 0`, every iterate shift also has real part zero. -/
theorem affineIterateShift_re_eq_zero {a : ℝ} {b : ℂ} (hb : b.re = 0) (n : ℕ) :
    (affineIterateShift a b n).re = 0 := by
  rw [affineIterateShift_def]
  split_ifs
  · simp [hb]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hb, mul_zero, zero_mul,
      sub_zero]

end AffineSymbols

/-! ### Section 2: Laplace & Real-Line Conjugates, `affineCompOp`, and Proposition 3.1 -/

section LaplaceAndCompOp

private lemma lintegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g (c * t) = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioi (0 : ℝ), g s := by
  have himg : (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos hc ht
    · intro hs
      exact ⟨c⁻¹ * s, mul_pos (inv_pos.mpr hc) hs, mul_inv_cancel_left₀ hc.ne' s⟩
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi (0 : ℝ)) :=
    (mul_right_injective₀ hc.ne').injOn
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Ioi (0 : ℝ)) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
  rw [himg] at h
  have hmul : ∫⁻ s in Ioi (0 : ℝ), g s = ENNReal.ofReal c * ∫⁻ t in Ioi (0 : ℝ), g (c * t) := by
    rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_of_pos hc]
  rw [hmul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

private lemma quasiMeasurePreserving_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ c * t)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas : Measurable (fun t : ℝ ↦ c * t) := measurable_const.mul measurable_id
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs)]
  have hvol0 : volume (s ∩ Ioi (0 : ℝ)) = 0 := by
    simpa [Measure.restrict_apply hs] using hs0
  have h1 : volume ((fun t : ℝ ↦ c * t) ⁻¹' s ∩ Ioi (0 : ℝ)) =
      ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (c * t) := by
    have hset : (fun t : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (c * t)) =
        ((fun t : ℝ ↦ c * t) ⁻¹' s).indicator (fun _ ↦ 1) := by
      ext t; rfl
    rw [hset, lintegral_indicator (hmeas hs), setLIntegral_one, Measure.restrict_apply (hmeas hs)]
  rw [h1, lintegral_Ioi_comp_mul_left hc (s.indicator (fun _ ↦ (1 : ℝ≥0∞))),
    lintegral_indicator hs, setLIntegral_one, Measure.restrict_apply hs, hvol0, mul_zero]

private lemma quasiMeasurePreserving_div_const_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t / c)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
  have hfun : (fun t : ℝ ↦ t / c) = (fun t : ℝ ↦ c⁻¹ * t) := by
    ext t; ring
  rw [hfun]
  exact quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr hc)

private lemma volume_restrict_Ioi_ac_bergmanLaplace {α : ℝ} (hα : -1 < α) :
    volume.restrict (Ioi (0 : ℝ)) ≪ Complex.bergmanLaplaceMeasure α := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
  have h1 : (fun t : ℝ ↦ t ∈ s) =ᵐ[Complex.bergmanLaplaceMeasure α] (fun _ ↦ False) := by
    filter_upwards [compl_mem_ae_iff.mpr h0] with t ht
    exact eq_false ht
  have h2 := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp h1
  rw [← compl_mem_ae_iff]
  filter_upwards [h2] with t ht
  exact of_eq_false ht

private lemma bergmanLaplace_ac_volume_restrict_Ioi (α : ℝ) :
    Complex.bergmanLaplaceMeasure α ≪ volume.restrict (Ioi (0 : ℝ)) := by
  rw [Complex.bergmanLaplaceMeasure_def]
  exact withDensity_absolutelyContinuous _ _

private lemma quasiMeasurePreserving_mul_left_bergmanLaplace {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ c * t)
      (Complex.bergmanLaplaceMeasure α) (Complex.bergmanLaplaceMeasure α) := by
  have hmeas : Measurable (fun t : ℝ ↦ c * t) := measurable_const.mul measurable_id
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have h1 : volume.restrict (Ioi (0 : ℝ)) s = 0 := volume_restrict_Ioi_ac_bergmanLaplace hα hs0
  have h2 : (volume.restrict (Ioi (0 : ℝ))).map (fun t : ℝ ↦ c * t) s = 0 :=
    (quasiMeasurePreserving_mul_left_Ioi hc).absolutelyContinuous h1
  rw [Measure.map_apply hmeas hs] at h2 ⊢
  exact bergmanLaplace_ac_volume_restrict_Ioi α h2

private lemma quasiMeasurePreserving_div_const_bergmanLaplace {α c : ℝ} (hα : -1 < α)
    (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t / c)
      (Complex.bergmanLaplaceMeasure α) (Complex.bergmanLaplaceMeasure α) := by
  have hfun : (fun t : ℝ ↦ t / c) = (fun t : ℝ ↦ c⁻¹ * t) := by
    ext t; ring
  rw [hfun]
  exact quasiMeasurePreserving_mul_left_bergmanLaplace hα (inv_pos.mpr hc)

private lemma lintegral_bergmanLaplace_comp_mul_left {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (Complex.bergmanLaplaceMeasure α)) :
    ∫⁻ t, g (c * t) ∂Complex.bergmanLaplaceMeasure α =
      ENNReal.ofReal (c ^ α) * ∫⁻ s, g s ∂Complex.bergmanLaplaceMeasure α := by
  have hmeas_d : AEMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const (α + 1))))).aemeasurable
  have hg_Ioi : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    hg.mono_ac (volume_restrict_Ioi_ac_bergmanLaplace hα)
  have hgc_Ioi : AEMeasurable (fun t : ℝ ↦ g (c * t)) (volume.restrict (Ioi (0 : ℝ))) :=
    hg_Ioi.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_Ioi hc)
  rw [Complex.bergmanLaplaceMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas_d hgc_Ioi,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas_d hg_Ioi]
  simp only [Pi.mul_apply]
  let h : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (c ^ (α + 1)) *
    (ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * s ^ (α + 1))) * g s)
  have hstep : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) * g (c * t) =
      ∫⁻ t in Ioi (0 : ℝ), h (c * t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [h, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    congr 2
    rw [Real.mul_rpow hc.le ht.le]
    have hcp : c ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hc (α + 1)).ne'
    have h2p : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
    have htp : t ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos ht (α + 1)).ne'
    field_simp [hcp, h2p, htp]
  rw [hstep, lintegral_Ioi_comp_mul_left hc h]
  dsimp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  have hpow : c⁻¹ * c ^ (α + 1) = c ^ α := by
    rw [Real.rpow_add hc, Real.rpow_one]
    field_simp [hc.ne']
  rw [hpow]

private lemma integral_bergmanLaplace_comp_mul_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α c : ℝ} (hα : -1 < α) (hc : 0 < c) (g : ℝ → E) :
    ∫ t, g (c * t) ∂Complex.bergmanLaplaceMeasure α =
      (c ^ α) • ∫ s, g s ∂Complex.bergmanLaplaceMeasure α := by
  rw [Complex.integral_bergmanLaplaceMeasure_eq hα, Complex.integral_bergmanLaplaceMeasure_eq hα]
  let h : ℝ → E := fun s ↦ (c ^ (α + 1)) •
    ((Real.Gamma (α + 1) / (2 ^ α * s ^ (α + 1))) • g s)
  have hstep : ∫ t in Ioi (0 : ℝ),
        (Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) • g (c * t) =
      ∫ t in Ioi (0 : ℝ), h (c * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [h, smul_smul]
    congr 1
    rw [Real.mul_rpow hc.le ht.le]
    have hcp : c ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hc (α + 1)).ne'
    have h2p : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
    have htp : t ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos ht (α + 1)).ne'
    field_simp [hcp, h2p, htp]
  rw [hstep, integral_comp_mul_left_Ioi h 0 hc, mul_zero]
  dsimp only [h]
  rw [integral_smul, smul_smul]
  have hpow : c⁻¹ * c ^ (α + 1) = c ^ α := by
    rw [Real.rpow_add hc, Real.rpow_one]
    field_simp [hc.ne']
  rw [hpow]

private lemma norm_sq_Lp_eq_integral {μ : Measure ℝ} (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ t, ‖(F : ℝ → ℂ) t‖ ^ 2 ∂μ := by
  have hre : ‖F‖ ^ 2 = RCLike.re ⟪F, F⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner F
  rw [hre, L2.inner_def]
  have hint : Integrable (fun t : ℝ ↦ ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ) μ :=
    L2.integrable_inner F F
  rw [show RCLike.re (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) =
      Complex.reCLM (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) from rfl,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change RCLike.re ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ = ‖(F : ℝ → ℂ) t‖ ^ 2
  exact (InnerProductSpace.norm_sq_eq_re_inner ((F : ℝ → ℂ) t)).symm

private def laplaceAffineFun (a : ℝ) (b : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) * F (t / a)

private lemma memLp_laplaceAffineFun {α a : ℝ} {b : ℂ} (hα : -1 < α) (ha : 0 < a) (hb : 0 ≤ b.re)
    (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    MemLp (laplaceAffineFun a b (F : ℝ → ℂ)) 2 (Complex.bergmanLaplaceMeasure α) := by
  have hcomp : AEStronglyMeasurable (fun t : ℝ ↦ (F : ℝ → ℂ) (t / a))
      (Complex.bergmanLaplaceMeasure α) :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_div_const_bergmanLaplace hα ha)
  have hwt : Continuous (fun t : ℝ ↦ ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ))) := by
    fun_prop
  have haesm : AEStronglyMeasurable (laplaceAffineFun a b (F : ℝ → ℂ))
      (Complex.bergmanLaplaceMeasure α) :=
    hwt.aestronglyMeasurable.mul hcomp
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hFsq : Integrable (fun s : ℝ ↦ ‖(F : ℝ → ℂ) s‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
    (Lp.memLp F).norm.integrable_sq
  have hbound_int : Integrable (fun t : ℝ ↦ a ^ (-(2 : ℝ)) * ‖(F : ℝ → ℂ) (a⁻¹ * t)‖ ^ 2)
      (Complex.bergmanLaplaceMeasure α) := by
    have hcomp_sq : AEStronglyMeasurable (fun t : ℝ ↦ ‖(F : ℝ → ℂ) (a⁻¹ * t)‖ ^ 2)
        (Complex.bergmanLaplaceMeasure α) :=
      ((Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_mul_left_bergmanLaplace hα (inv_pos.mpr ha))).norm.pow 2
    refine Integrable.const_mul ⟨hcomp_sq, ?_⟩ _
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t, ‖‖(F : ℝ → ℂ) (a⁻¹ * t)‖ ^ 2‖ₑ ∂Complex.bergmanLaplaceMeasure α =
        ∫⁻ t, ENNReal.ofReal (‖(F : ℝ → ℂ) (a⁻¹ * t)‖ ^ 2) ∂Complex.bergmanLaplaceMeasure α :=
      lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    have hFmeas : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (‖(F : ℝ → ℂ) s‖ ^ 2))
        (Complex.bergmanLaplaceMeasure α) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable F).norm.pow 2).aemeasurable
    rw [hcongr, lintegral_bergmanLaplace_comp_mul_left hα (inv_pos.mpr ha) hFmeas]
    have hfin : ∫⁻ s, ENNReal.ofReal (‖(F : ℝ → ℂ) s‖ ^ 2)
        ∂Complex.bergmanLaplaceMeasure α < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine hbound_int.mono' (haesm.norm.pow 2) ?_
  filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [laplaceAffineFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le), Complex.norm_exp, mul_pow]
  have hre : (-b * (t : ℂ) / (a : ℂ)).re = -b.re * t / a := by
    rw [mul_div_assoc, ← Complex.ofReal_div]
    simp; ring
  rw [hre, div_eq_inv_mul t a]
  have hexp : Real.exp (-b.re * t / a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) ha.le)
  have hexp_sq : Real.exp (-b.re * t / a) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-b.re * t / a)]
  have ha2 : (a⁻¹) ^ 2 = a ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg ha.le, Real.rpow_two, inv_pow]
  rw [ha2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.rpow_nonneg ha.le _) hexp_sq) (sq_nonneg _)

private lemma norm_toLp_laplaceAffineFun_sq {α a : ℝ} {b : ℂ} (hα : -1 < α) (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    ‖(memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ))‖ ^ 2 =
      a ^ (-(α + 2)) *
        ∫ t, Real.exp (-2 * b.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α := by
  rw [norm_sq_Lp_eq_integral]
  have hae := (memLp_laplaceAffineFun hα ha hb F).coeFn_toLp
  let g : ℝ → ℝ := fun s ↦ a⁻¹ ^ 2 * (Real.exp (-2 * b.re * s) * ‖(F : ℝ → ℂ) s‖ ^ 2)
  have h1 : ∫ t, ‖((memLp_laplaceAffineFun hα ha hb F).toLp
        (laplaceAffineFun a b (F : ℝ → ℂ)) : ℝ → ℂ) t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α =
      ∫ t, g (a⁻¹ * t) ∂Complex.bergmanLaplaceMeasure α := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
    simp only [g, laplaceAffineFun, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), Complex.norm_exp, mul_pow,
      ← Real.exp_nat_mul]
    have hre : (-b * (t : ℂ) / (a : ℂ)).re = -b.re * t / a := by
      rw [mul_div_assoc, ← Complex.ofReal_div]
      simp; ring
    rw [hre, div_eq_inv_mul t a]
    have hexp : (2 : ℕ) * (-b.re * t / a) = -2 * b.re * (a⁻¹ * t) := by
      push_cast; ring
    rw [hexp]; ring
  rw [h1, integral_bergmanLaplace_comp_mul_left hα (inv_pos.mpr ha) g]
  dsimp only [g]
  rw [integral_const_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, inv_pow, ← Real.rpow_two,
    ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  congr 1; ring

private lemma norm_toLp_laplaceAffineFun_le {α a : ℝ} {b : ℂ} (hα : -1 < α) (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    ‖(memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ))‖ ≤
      a ^ (-((α + 2) / 2)) * ‖F‖ := by
  have hFsq : Integrable (fun t : ℝ ↦ ‖(F : ℝ → ℂ) t‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
    (Lp.memLp F).norm.integrable_sq
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-2 * b.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2)
      (Complex.bergmanLaplaceMeasure α) := by
    refine hFsq.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Lp.aestronglyMeasurable F).norm.pow 2)) ?_
    filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hint_le : ∫ t, Real.exp (-2 * b.re * t) * ‖(F : ℝ → ℂ) t‖ ^ 2
        ∂Complex.bergmanLaplaceMeasure α ≤ ‖F‖ ^ 2 := by
    rw [norm_sq_Lp_eq_integral]
    refine integral_mono_ae hint_exp hFsq ?_
    filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hsq : ‖(memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ))‖ ^ 2 ≤
      (a ^ (-((α + 2) / 2)) * ‖F‖) ^ 2 := by
    rw [norm_toLp_laplaceAffineFun_sq hα ha hb F, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, show -((α + 2) / 2) * (2 : ℕ) = -(α + 2) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg ha.le _)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg F))

/-- The Laplace-side operator on `L²((0, ∞), μ_α)` conjugate to the affine composition operator
`C_{a w + b}`, acting a.e. by `F ↦ (t ↦ a⁻¹ * exp (-b * t / a) * F (t / a))`. -/
def laplaceAffineOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re) :
    Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) →L[ℂ] Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        (memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ))
      map_add' := fun F G ↦ by
        apply Lp.ext
        have hcomp : ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α,
            ((F + G : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) : ℝ → ℂ) (t / a) =
              (F : ℝ → ℂ) (t / a) + (G : ℝ → ℂ) (t / a) :=
          (Lp.coeFn_add F G).comp_tendsto
            (quasiMeasurePreserving_div_const_bergmanLaplace hα ha).tendsto_ae
        filter_upwards [(memLp_laplaceAffineFun hα ha hb (F + G)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ)))
            ((memLp_laplaceAffineFun hα ha hb G).toLp (laplaceAffineFun a b (G : ℝ → ℂ))),
          (memLp_laplaceAffineFun hα ha hb F).coeFn_toLp,
          (memLp_laplaceAffineFun hα ha hb G).coeFn_toLp,
          hcomp] with t ht0 htadd htF htG htc
        rw [ht0, htadd, Pi.add_apply, htF, htG]
        simp only [laplaceAffineFun, htc, mul_add]
      map_smul' := fun c F ↦ by
        apply Lp.ext
        have hcomp : ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α,
            ((c • F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) : ℝ → ℂ) (t / a) =
              c * (F : ℝ → ℂ) (t / a) :=
          (Lp.coeFn_smul c F).comp_tendsto
            (quasiMeasurePreserving_div_const_bergmanLaplace hα ha).tendsto_ae
        filter_upwards [(memLp_laplaceAffineFun hα ha hb (c • F)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_laplaceAffineFun hα ha hb F).toLp (laplaceAffineFun a b (F : ℝ → ℂ))),
          (memLp_laplaceAffineFun hα ha hb F).coeFn_toLp,
          hcomp] with t ht0 hts htF htc
        simp only [RingHom.id_apply] at hts ⊢
        rw [ht0, hts, Pi.smul_apply, smul_eq_mul, htF]
        simp only [laplaceAffineFun, htc]; ring }
    (a ^ (-((α + 2) / 2)))
    (fun F ↦ norm_toLp_laplaceAffineFun_le hα ha hb F)

/-- Almost-everywhere formula for `laplaceAffineOp hα ha hb F` with respect to
`bergmanLaplaceMeasure α`. -/
theorem laplaceAffineOp_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    (laplaceAffineOp hα ha hb F : ℝ → ℂ) =ᵐ[Complex.bergmanLaplaceMeasure α]
      fun t ↦ ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) * F (t / a) :=
  (memLp_laplaceAffineFun hα ha hb F).coeFn_toLp

/-- Exact squared norm formula for `laplaceAffineOp hα ha hb F`. -/
theorem norm_laplaceAffineOp_sq_eq_integral {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    ‖laplaceAffineOp hα ha hb F‖ ^ 2 =
      a ^ (-(α + 2)) *
        ∫ t, Real.exp (-2 * b.re * t) * ‖F t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α :=
  norm_toLp_laplaceAffineFun_sq hα ha hb F

private def laplaceAffineAdjointFun (α a : ℝ) (b : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * (t : ℂ)) * F (a * t)

private lemma memLp_laplaceAffineAdjointFun {α a : ℝ} {b : ℂ} (hα : -1 < α) (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    MemLp (laplaceAffineAdjointFun α a b (F : ℝ → ℂ)) 2 (Complex.bergmanLaplaceMeasure α) := by
  have hcomp : AEStronglyMeasurable (fun t : ℝ ↦ (F : ℝ → ℂ) (a * t))
      (Complex.bergmanLaplaceMeasure α) :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mul_left_bergmanLaplace hα ha)
  have hwt : Continuous
      (fun t : ℝ ↦ ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * (t : ℂ))) := by
    fun_prop
  have haesm : AEStronglyMeasurable (laplaceAffineAdjointFun α a b (F : ℝ → ℂ))
      (Complex.bergmanLaplaceMeasure α) :=
    hwt.aestronglyMeasurable.mul hcomp
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hFsq : Integrable (fun s : ℝ ↦ ‖(F : ℝ → ℂ) s‖ ^ 2) (Complex.bergmanLaplaceMeasure α) :=
    (Lp.memLp F).norm.integrable_sq
  have hbound : Integrable (fun t : ℝ ↦ (a ^ (-(α + 1))) ^ 2 * ‖(F : ℝ → ℂ) (a * t)‖ ^ 2)
      (Complex.bergmanLaplaceMeasure α) := by
    have hcomp_sq : AEStronglyMeasurable (fun t : ℝ ↦ ‖(F : ℝ → ℂ) (a * t)‖ ^ 2)
        (Complex.bergmanLaplaceMeasure α) := hcomp.norm.pow 2
    refine Integrable.const_mul ⟨hcomp_sq, ?_⟩ _
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t, ‖‖(F : ℝ → ℂ) (a * t)‖ ^ 2‖ₑ ∂Complex.bergmanLaplaceMeasure α =
        ∫⁻ t, ENNReal.ofReal (‖(F : ℝ → ℂ) (a * t)‖ ^ 2) ∂Complex.bergmanLaplaceMeasure α :=
      lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    have hFmeas : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (‖(F : ℝ → ℂ) s‖ ^ 2))
        (Complex.bergmanLaplaceMeasure α) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable F).norm.pow 2).aemeasurable
    rw [hcongr, lintegral_bergmanLaplace_comp_mul_left hα ha hFmeas]
    have hfin : ∫⁻ s, ENNReal.ofReal (‖(F : ℝ → ℂ) s‖ ^ 2)
        ∂Complex.bergmanLaplaceMeasure α < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine hbound.mono' (haesm.norm.pow 2) ?_
  filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [laplaceAffineAdjointFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), Complex.norm_exp, mul_pow]
  have hre : (-star b * (t : ℂ)).re = -b.re * t := by simp
  rw [hre]
  have hexp : Real.exp (-b.re * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_sq : Real.exp (-b.re * t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-b.re * t)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) hexp_sq) (sq_nonneg _)

/-- Almost-everywhere formula for the adjoint of `laplaceAffineOp hα ha hb` on
`L²((0, ∞), μ_α)`. -/
theorem laplaceAffineOp_adjoint_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F : ℝ → ℂ)
      =ᵐ[Complex.bergmanLaplaceMeasure α]
      fun t ↦ ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * (t : ℂ)) * F (a * t) := by
  let H : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
    (memLp_laplaceAffineAdjointFun hα ha hb F).toLp (laplaceAffineAdjointFun α a b (F : ℝ → ℂ))
  have hEq : ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F = H := by
    refine ext_inner_right ℂ fun G ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    let g : ℝ → ℂ := fun s ↦
      star ((F : ℝ → ℂ) (a * s)) *
        (((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (s : ℂ)) * (G : ℝ → ℂ) s)
    have hLhs : ∫ t, ⟪(F : ℝ → ℂ) t, (laplaceAffineOp hα ha hb G : ℝ → ℂ) t⟫_ℂ
          ∂Complex.bergmanLaplaceMeasure α =
        ∫ t, g (a⁻¹ * t) ∂Complex.bergmanLaplaceMeasure α := by
      refine integral_congr_ae ?_
      filter_upwards [laplaceAffineOp_coeFn_ae hα ha hb G] with t ht
      rw [ht, RCLike.inner_apply']
      have hmul : a * (a⁻¹ * t) = t := mul_inv_cancel_left₀ ha.ne' t
      have hdiv : t / a = a⁻¹ * t := by ring
      have harg : -b * ((a⁻¹ * t : ℝ) : ℂ) = -b * (t : ℂ) / (a : ℂ) := by
        push_cast; ring
      simp only [g, hmul, hdiv, harg, Complex.star_def]
    rw [hLhs, integral_bergmanLaplace_comp_mul_left hα (inv_pos.mpr ha) g, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_laplaceAffineAdjointFun hα ha hb F).coeFn_toLp] with s hs
    rw [hs, RCLike.inner_apply']
    simp only [g, laplaceAffineAdjointFun, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_neg, RCLike.star_def, Complex.conj_conj, Complex.real_smul]
    have hpow : (a⁻¹) ^ α * a⁻¹ = a ^ (-(α + 1)) := by
      rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_neg_one, ← Real.rpow_add ha]
      congr 1; ring
    have hpowC : (((a⁻¹) ^ α : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = ((a ^ (-(α + 1)) : ℝ) : ℂ) := by
      exact_mod_cast hpow
    calc (((a⁻¹) ^ α : ℝ) : ℂ) *
          ((starRingEnd ℂ) ((F : ℝ → ℂ) (a * s)) *
            (((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (s : ℂ)) * (G : ℝ → ℂ) s))
        = ((((a⁻¹) ^ α : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) * Complex.exp (-b * (s : ℂ)) *
            (starRingEnd ℂ) ((F : ℝ → ℂ) (a * s)) * (G : ℝ → ℂ) s := by ring
      _ = ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-b * (s : ℂ)) *
            (starRingEnd ℂ) ((F : ℝ → ℂ) (a * s)) * (G : ℝ → ℂ) s := by rw [hpowC]
  rw [hEq]
  exact (memLp_laplaceAffineAdjointFun hα ha hb F).coeFn_toLp

/-- The affine composition operator `C_{a w + b}` on `HalfPlaneWeightedBergmanSpace α`,
constructed by conjugating `laplaceAffineOp hα ha hb` via the Paley–Wiener equivalence
`laplaceEquiv hα`. -/
def affineCompOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re) :
    Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ] Complex.HalfPlaneWeightedBergmanSpace α :=
  let e := Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα
  (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (laplaceAffineOp hα ha hb)).comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Intertwining of `affineCompOp` and `laplaceAffineOp` by `laplaceEquiv hα`. -/
theorem affineCompOp_laplaceEquiv {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    affineCompOp hα ha hb (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F) =
      Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα (laplaceAffineOp hα ha hb F) := by
  simp [affineCompOp]

/-- `affineCompOp hα ha hb` acts as the composition operator with symbol `affineSymbol a b`. -/
theorem isCompositionOp_affineCompOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    Complex.HalfPlaneWeightedBergmanSpace.IsCompositionOp (affineSymbol a b)
      (affineCompOp hα ha hb) := by
  rw [Complex.HalfPlaneWeightedBergmanSpace.isCompositionOp_iff]
  intro f w hw
  set F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
  have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
  rw [hf, affineCompOp_laplaceEquiv,
    Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv_apply hα _ hw,
    Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv_apply hα _ (mapsTo_affineSymbol ha hb hw)]
  have hae : (laplaceAffineOp hα ha hb F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) * (F : ℝ → ℂ) (t / a) :=
    (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp (laplaceAffineOp_coeFn_ae hα ha hb F)
  rw [Complex.halfPlaneLaplace_congr_ae hae, Complex.halfPlaneLaplace_def,
    Complex.halfPlaneLaplace_def]
  let h : ℝ → ℂ := fun s ↦ ((a⁻¹ : ℝ) : ℂ) *
    ((F : ℝ → ℂ) s * Complex.exp (-(affineSymbol a b w) * (s : ℂ)))
  have hstep : ∫ t in Ioi (0 : ℝ),
        (((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) * (F : ℝ → ℂ) (t / a)) *
          Complex.exp (-w * (t : ℂ)) =
      ∫ t in Ioi (0 : ℝ), h (a⁻¹ * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [h]
    rw [div_eq_inv_mul t a, affineSymbol_apply]
    have hexp : Complex.exp (-b * (t : ℂ) / (a : ℂ)) * Complex.exp (-w * (t : ℂ)) =
        Complex.exp (-((a : ℂ) * w + b) * ((a⁻¹ * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast
      field_simp [haC]
      ring
    calc ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) * (F : ℝ → ℂ) (a⁻¹ * t) *
          Complex.exp (-w * (t : ℂ))
        = ((a⁻¹ : ℝ) : ℂ) * ((F : ℝ → ℂ) (a⁻¹ * t) *
            (Complex.exp (-b * (t : ℂ) / (a : ℂ)) * Complex.exp (-w * (t : ℂ)))) := by ring
      _ = ((a⁻¹ : ℝ) : ℂ) * ((F : ℝ → ℂ) (a⁻¹ * t) *
            Complex.exp (-((a : ℂ) * w + b) * ((a⁻¹ * t : ℝ) : ℂ))) := by rw [hexp]
  rw [hstep, integral_comp_mul_left_Ioi h 0 (inv_pos.mpr ha), mul_zero, inv_inv]
  dsimp only [h]
  rw [integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-- Every affine symbol `φ(w) = a * w + b` with `a > 0` and `b.re ≥ 0` induces a bounded
composition operator on `HalfPlaneWeightedBergmanSpace α`. -/
theorem hasBoundedCompOp_affineSymbol {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    Complex.HalfPlaneWeightedBergmanSpace.HasBoundedCompOp α (affineSymbol a b) :=
  Complex.HalfPlaneWeightedBergmanSpace.hasBoundedCompOp_iff.mpr
    ⟨affineCompOp hα ha hb, isCompositionOp_affineCompOp hα ha hb⟩

/-- The canonical composition operator `compOp` for `affineSymbol a b` equals `affineCompOp`. -/
theorem compOp_affineSymbol_eq {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    Complex.HalfPlaneWeightedBergmanSpace.compOp (hasBoundedCompOp_affineSymbol hα ha hb) =
      affineCompOp hα ha hb :=
  Complex.HalfPlaneWeightedBergmanSpace.compOp_eq_of_isCompositionOp _
    (isCompositionOp_affineCompOp hα ha hb)

/-- Pointwise evaluation formula for `affineCompOp hα ha hb` on `openRightHalfPlane`. -/
@[simp] theorem affineCompOp_apply {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (f : Complex.HalfPlaneWeightedBergmanSpace α) {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    affineCompOp hα ha hb f w = f (affineSymbol a b w) :=
  (Complex.HalfPlaneWeightedBergmanSpace.isCompositionOp_iff.mp
    (isCompositionOp_affineCompOp hα ha hb)) f w hw

/-- Composition law for affine composition operators:
`C_{φ₁} ∘ C_{φ₂} = C_{φ₂ ∘ φ₁}`. -/
theorem affineCompOp_comp {α : ℝ} (hα : -1 < α) {a₁ a₂ : ℝ} {b₁ b₂ : ℂ}
    (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁.re) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂.re) :
    (affineCompOp hα ha₁ hb₁).comp (affineCompOp hα ha₂ hb₂) =
      affineCompOp hα (mul_pos ha₂ ha₁)
        (by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          nlinarith : 0 ≤ ((a₂ : ℂ) * b₁ + b₂).re) := by
  ext f w hw
  rw [ContinuousLinearMap.comp_apply, affineCompOp_apply hα ha₁ hb₁ _ hw,
    affineCompOp_apply hα ha₂ hb₂ _ (mapsTo_affineSymbol ha₁ hb₁ hw),
    affineCompOp_apply hα (mul_pos ha₂ ha₁) _ _ hw]
  simp only [affineSymbol_apply]
  congr 1
  push_cast
  ring

/-- Iterates of an affine composition operator equal the composition operator induced by the
corresponding iterate of the symbol: `C_φ^n = C_{φ^[n]}` (Section 2.2). -/
theorem affineCompOp_pow {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re)
    (n : ℕ) :
    (affineCompOp hα ha hb) ^ n =
      affineCompOp hα (pow_pos ha n) (affineIterateShift_re_nonneg ha hb n) := by
  have h1 : Complex.HalfPlaneWeightedBergmanSpace.IsCompositionOp ((affineSymbol a b)^[n])
      ((affineCompOp hα ha hb) ^ n) :=
    Complex.HalfPlaneWeightedBergmanSpace.isCompositionOp_pow
      (mapsTo_affineSymbol ha hb) (isCompositionOp_affineCompOp hα ha hb) n
  have h2 : Complex.HalfPlaneWeightedBergmanSpace.IsCompositionOp ((affineSymbol a b)^[n])
      (affineCompOp hα (pow_pos ha n) (affineIterateShift_re_nonneg ha hb n)) := by
    rw [Complex.HalfPlaneWeightedBergmanSpace.isCompositionOp_iff]
    intro f w hw
    rw [affineCompOp_apply _ _ _ _ hw, affineSymbol_iterate]
  exact Complex.HalfPlaneWeightedBergmanSpace.eq_of_isCompositionOp h1 h2

/-- Exact squared norm formula for `affineCompOp` evaluated on `laplaceEquiv hα F`. -/
theorem norm_affineCompOp_sq_eq_integral {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    ‖affineCompOp hα ha hb (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F)‖ ^ 2 =
      a ^ (-(α + 2)) *
        ∫ t, Real.exp (-2 * b.re * t) * ‖F t‖ ^ 2 ∂Complex.bergmanLaplaceMeasure α := by
  rw [affineCompOp_laplaceEquiv,
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map,
    norm_laplaceAffineOp_sq_eq_integral]

/-- Proposition 3.1(i) (`\label{estimates}`, `main.tex:262-267`): when `b.re = 0`,
`‖C_φ f‖ = a ^ (-((α + 2) / 2)) * ‖f‖`. -/
theorem norm_affineCompOp_of_re_eq_zero {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (hb0 : b.re = 0) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖affineCompOp hα ha hb f‖ = a ^ (-((α + 2) / 2)) * ‖f‖ := by
  set F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
  have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
  have hnormF : ‖F‖ = ‖f‖ := by
    rw [hf, (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map]
  have hpow : (a ^ (-((α + 2) / 2))) ^ 2 = a ^ (-(α + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1; push_cast; ring
  have hsq : ‖affineCompOp hα ha hb f‖ ^ 2 = (a ^ (-((α + 2) / 2)) * ‖f‖) ^ 2 := by
    rw [hf, norm_affineCompOp_sq_eq_integral, hb0]
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    rw [← norm_sq_Lp_eq_integral, hnormF, mul_pow, hpow, ← hf]
  have hnn1 : 0 ≤ ‖affineCompOp hα ha hb f‖ := norm_nonneg _
  have hnn2 : 0 ≤ a ^ (-((α + 2) / 2)) * ‖f‖ :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg f)
  nlinarith [sq_nonneg (‖affineCompOp hα ha hb f‖ - a ^ (-((α + 2) / 2)) * ‖f‖)]

/-- Proposition 3.1(ii) (`\label{estimates}`, `main.tex:262-267`): for all `a > 0` and `b.re ≥ 0`,
`‖C_φ f‖ ≤ a ^ (-((α + 2) / 2)) * ‖f‖`. -/
theorem norm_affineCompOp_le {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re)
    (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖affineCompOp hα ha hb f‖ ≤ a ^ (-((α + 2) / 2)) * ‖f‖ := by
  set F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
  have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
  rw [hf, affineCompOp_laplaceEquiv,
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map,
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).norm_map]
  exact norm_toLp_laplaceAffineFun_le hα ha hb F

/-- Operator norm upper bound `‖C_φ‖ ≤ a ^ (-((α + 2) / 2))` from Proposition 3.1(ii). -/
theorem opNorm_affineCompOp_le {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    ‖affineCompOp hα ha hb‖ ≤ a ^ (-((α + 2) / 2)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg ha.le _) (norm_affineCompOp_le hα ha hb)

/-- Iterate norm upper bound from Proposition 3.1(ii):
`‖(C_φ ^ n) f‖ ≤ a ^ (-((α + 2) / 2) * n) * ‖f‖`. -/
theorem norm_affineCompOp_pow_le {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (n : ℕ) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖((affineCompOp hα ha hb) ^ n) f‖ ≤ a ^ (-((α + 2) / 2) * (n : ℝ)) * ‖f‖ := by
  rw [affineCompOp_pow]
  have h := norm_affineCompOp_le hα (pow_pos ha n) (affineIterateShift_re_nonneg ha hb n) f
  have hpow : (a ^ n) ^ (-((α + 2) / 2)) = a ^ (-((α + 2) / 2) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm]
  rw [hpow] at h
  exact h

/-- Iterate norm identity from Proposition 3.1(i) when `b.re = 0`:
`‖(C_φ ^ n) f‖ = a ^ (-((α + 2) / 2) * n) * ‖f‖`. -/
theorem norm_affineCompOp_pow_of_re_eq_zero {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (hb0 : b.re = 0) (n : ℕ) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖((affineCompOp hα ha hb) ^ n) f‖ = a ^ (-((α + 2) / 2) * (n : ℝ)) * ‖f‖ := by
  rw [affineCompOp_pow]
  have h := norm_affineCompOp_of_re_eq_zero hα (pow_pos ha n)
    (affineIterateShift_re_nonneg ha hb n) (affineIterateShift_re_eq_zero hb0 n) f
  have hpow : (a ^ n) ^ (-((α + 2) / 2)) = a ^ (-((α + 2) / 2) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm]
  rw [hpow] at h
  exact h

private lemma inv_shift_re_eq_zero {a : ℝ} {b : ℂ} (hb : b.re = 0) :
    (-((a⁻¹ : ℝ) : ℂ) * b).re = 0 := by
  simp [hb]

/-- The invertible affine composition operator `C_{a w + b}` as a `ContinuousLinearEquiv` when
`a > 0` and `b.re = 0`, with inverse `C_{a⁻¹ w - a⁻¹ b}`. -/
def affineCompEquiv {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : b.re = 0) :
    Complex.HalfPlaneWeightedBergmanSpace α ≃L[ℂ] Complex.HalfPlaneWeightedBergmanSpace α :=
  ContinuousLinearEquiv.equivOfInverse
    (affineCompOp hα ha hb.ge)
    (affineCompOp hα (inv_pos.mpr ha) (inv_shift_re_eq_zero (a := a) hb).ge)
    (fun f ↦ by
      ext w hw
      rw [affineCompOp_apply hα (inv_pos.mpr ha) (inv_shift_re_eq_zero (a := a) hb).ge _ hw,
        affineCompOp_apply hα ha hb.ge _
          (mapsTo_affineSymbol (inv_pos.mpr ha) (inv_shift_re_eq_zero (a := a) hb).ge hw)]
      simp only [affineSymbol_apply]
      congr 1
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast
      field_simp [haC]
      ring)
    (fun f ↦ by
      ext w hw
      rw [affineCompOp_apply hα ha hb.ge _ hw,
        affineCompOp_apply hα (inv_pos.mpr ha) (inv_shift_re_eq_zero (a := a) hb).ge _
          (mapsTo_affineSymbol ha hb.ge hw)]
      simp only [affineSymbol_apply]
      congr 1
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast
      field_simp [haC]
      ring)

/-- Underlying continuous linear map of `affineCompEquiv hα ha hb`. -/
theorem affineCompEquiv_toContinuousLinearMap {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : b.re = 0) :
    (affineCompEquiv hα ha hb).toContinuousLinearMap = affineCompOp hα ha hb.ge := by
  ext f w hw
  rfl

/-- Underlying continuous linear map of `(affineCompEquiv hα ha hb).symm`. -/
theorem affineCompEquiv_symm_toContinuousLinearMap {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : b.re = 0) :
    (affineCompEquiv hα ha hb).symm.toContinuousLinearMap =
      affineCompOp hα (inv_pos.mpr ha) (by simp [hb] : 0 ≤ (-((a⁻¹ : ℝ) : ℂ) * b).re) := by
  ext f w hw
  rfl

private lemma continuousLinearEquiv_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (e : X ≃L[ℂ] X) (n : ℕ) (x : X) :
    (e ^ n) x = (e.toContinuousLinearMap ^ n) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change e ((e ^ k) x) = e.toContinuousLinearMap ((e.toContinuousLinearMap ^ k) x)
    rw [ih]
    rfl

/-- Exact norm of negative iterates `((affineCompEquiv hα ha hb).symm ^ n) f`. -/
theorem norm_affineCompEquiv_symm_pow {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : b.re = 0) (n : ℕ) (f : Complex.HalfPlaneWeightedBergmanSpace α) :
    ‖((affineCompEquiv hα ha hb).symm ^ n) f‖ = a ^ (((α + 2) / 2) * (n : ℝ)) * ‖f‖ := by
  rw [continuousLinearEquiv_pow_apply, affineCompEquiv_symm_toContinuousLinearMap,
    norm_affineCompOp_pow_of_re_eq_zero hα (inv_pos.mpr ha) _ (inv_shift_re_eq_zero (a := a) hb)]
  congr 1
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  congr 1; ring

private lemma quasiMeasurePreserving_exp_Ioi :
    QuasiMeasurePreserving Real.exp volume (volume.restrict (Ioi (0 : ℝ))) := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply Real.measurable_exp hs]
  have hvol0 : volume (s ∩ Ioi (0 : ℝ)) = 0 := by
    simpa [Measure.restrict_apply hs] using hs0
  have h1 : ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) t = 0 := by
    rw [lintegral_indicator hs, Measure.restrict_restrict hs]
    exact setLIntegral_measure_zero _ _ hvol0
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ] at h1
  have h2 : (fun u : ℝ ↦ ENNReal.ofReal |Real.exp u| *
      s.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (Real.exp u)) =
      (Real.exp ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext u
    rw [abs_of_pos (Real.exp_pos u)]
    by_cases hu : Real.exp u ∈ s
    · have hu' : u ∈ Real.exp ⁻¹' s := hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu',
        ← ENNReal.ofReal_mul (Real.exp_pos u).le, mul_inv_cancel₀ (Real.exp_pos u).ne',
        ENNReal.ofReal_one]
    · have hu' : u ∉ Real.exp ⁻¹' s := hu
      simp [hu, hu']
  rw [h2, lintegral_indicator (Real.measurable_exp hs), setLIntegral_one] at h1
  exact h1

private lemma quasiMeasurePreserving_exp_div_Ioi {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun u : ℝ ↦ Real.exp u / a) volume
      (volume.restrict (Ioi (0 : ℝ))) :=
  (quasiMeasurePreserving_div_const_Ioi ha).comp quasiMeasurePreserving_exp_Ioi

/-- The real-line `L²(ℝ)` conjugate of `laplaceAffineOp hα ha hb` via `Complex.bergmanLogEquiv`. -/
def realLineAffineOp {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((Complex.bergmanLogEquiv hα).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (laplaceAffineOp hα ha hb)).comp
    (Complex.bergmanLogEquiv hα).toContinuousLinearEquiv.toContinuousLinearMap

/-- Intertwining of `realLineAffineOp` and `laplaceAffineOp` by `bergmanLogEquiv hα`. -/
theorem realLineAffineOp_conj_bergmanLogEquiv {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Complex.bergmanLogEquiv hα (realLineAffineOp hα ha hb g) =
      laplaceAffineOp hα ha hb (Complex.bergmanLogEquiv hα g) := by
  simp [realLineAffineOp]

/-- Almost-everywhere formula for `realLineAffineOp hα ha hb g` on `L²(ℝ)`. -/
theorem realLineAffineOp_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (realLineAffineOp hα ha hb g : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp (-b * (Real.exp (u - Real.log a) : ℂ)) * g (u - Real.log a) := by
  have h1 := Complex.bergmanLogEquiv_symm_coeFn_ae hα
    (laplaceAffineOp hα ha hb (Complex.bergmanLogEquiv hα g))
  have h2_Ioi := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp
    (laplaceAffineOp_coeFn_ae hα ha hb (Complex.bergmanLogEquiv hα g))
  have h2 : ∀ᵐ u ∂volume,
      (laplaceAffineOp hα ha hb (Complex.bergmanLogEquiv hα g) : ℝ → ℂ) (Real.exp u) =
        ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (Real.exp u : ℂ) / (a : ℂ)) *
          (Complex.bergmanLogEquiv hα g : ℝ → ℂ) (Real.exp u / a) :=
    h2_Ioi.comp_tendsto quasiMeasurePreserving_exp_Ioi.tendsto_ae
  have h3_Ioi := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp
    (Complex.bergmanLogEquiv_coeFn_ae hα g)
  have h3 : ∀ᵐ u ∂volume,
      (Complex.bergmanLogEquiv hα g : ℝ → ℂ) (Real.exp u / a) =
        ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2) : ℝ) : ℂ) *
          (g : ℝ → ℂ) (Real.log (Real.exp u / a)) :=
    h3_Ioi.comp_tendsto (quasiMeasurePreserving_exp_div_Ioi ha).tendsto_ae
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  change ((Complex.bergmanLogEquiv hα).symm
    (laplaceAffineOp hα ha hb (Complex.bergmanLogEquiv hα g)) : ℝ → ℂ) u = _
  rw [hu1, hu2, hu3]
  have hexp_div : Real.exp u / a = Real.exp (u - Real.log a) := by
    rw [Real.exp_sub, Real.exp_log ha]
  have hlog_div : Real.log (Real.exp u / a) = u - Real.log a := by
    rw [hexp_div, Real.log_exp]
  rw [hlog_div]
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hsqrt : Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) *
      Real.sqrt (2 ^ α / Real.Gamma (α + 1)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hGpos.le h2pos.le)]
    have hmul : Real.Gamma (α + 1) / 2 ^ α * (2 ^ α / Real.Gamma (α + 1)) = 1 := by
      field_simp [hGpos.ne', h2pos.ne']
    rw [hmul, Real.sqrt_one]
  have hrpow : Real.exp (-α * u / 2) * a⁻¹ * (Real.exp u / a) ^ (α / 2) =
      a ^ (-((α + 2) / 2)) := by
    rw [hexp_div, ← Real.exp_mul, mul_comm (Real.exp (-α * u / 2)) a⁻¹, mul_assoc,
      ← Real.exp_add, show -α * u / 2 + (u - Real.log a) * (α / 2) =
        Real.log a * (-(α / 2)) by ring, ← Real.rpow_def_of_pos ha, ← Real.rpow_neg_one,
      ← Real.rpow_add ha]
    congr 1; ring
  have hcoeff : (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2)) * a⁻¹ *
      (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2)) =
      a ^ (-((α + 2) / 2)) := by
    calc (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2)) * a⁻¹ *
          (Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2))
        = (Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.sqrt (2 ^ α / Real.Gamma (α + 1))) *
            (Real.exp (-α * u / 2) * a⁻¹ * (Real.exp u / a) ^ (α / 2)) := by ring
      _ = 1 * a ^ (-((α + 2) / 2)) := by rw [hsqrt, hrpow]
      _ = a ^ (-((α + 2) / 2)) := one_mul _
  have hcoeffC : ((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ) *
      ((a⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2) : ℝ) : ℂ) =
      ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) := by
    exact_mod_cast hcoeff
  have harg : -b * (Real.exp u : ℂ) / (a : ℂ) = -b * (Real.exp (u - Real.log a) : ℂ) := by
    rw [← hexp_div, Complex.ofReal_div]
    ring
  rw [harg]
  calc ((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ) *
        (((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (Real.exp (u - Real.log a) : ℂ)) *
          (((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2) : ℝ) : ℂ) *
            (g : ℝ → ℂ) (u - Real.log a)))
      = (((Real.sqrt (Real.Gamma (α + 1) / 2 ^ α) * Real.exp (-α * u / 2) : ℝ) : ℂ) *
          ((a⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (2 ^ α / Real.Gamma (α + 1)) * (Real.exp u / a) ^ (α / 2) : ℝ) : ℂ)) *
          Complex.exp (-b * (Real.exp (u - Real.log a) : ℂ)) *
          (g : ℝ → ℂ) (u - Real.log a) := by ring
    _ = ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) *
          Complex.exp (-b * (Real.exp (u - Real.log a) : ℂ)) *
          (g : ℝ → ℂ) (u - Real.log a) := by rw [hcoeffC]

private def realLineAffineAdjointFun (α a : ℝ) (b : ℂ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) * Complex.exp (-star b * (Real.exp u : ℂ)) * g (u + Real.log a)

private lemma memLp_realLineAffineAdjointFun {α a : ℝ} {b : ℂ} (ha : 0 < a) (hb : 0 ≤ b.re)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (realLineAffineAdjointFun α a b (g : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + Real.log a) volume volume :=
    MeasureTheory.measurePreserving_add_right volume (Real.log a)
  have hcomp : MemLp (fun u : ℝ ↦ (g : ℝ → ℂ) (u + Real.log a)) 2 volume :=
    (Lp.memLp g).comp_measurePreserving hmp
  have hwt : Continuous
      (fun u : ℝ ↦ ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp (-star b * (Real.exp u : ℂ))) := by
    fun_prop
  have haesm : AEStronglyMeasurable (realLineAffineAdjointFun α a b (g : ℝ → ℂ)) volume :=
    hwt.aestronglyMeasurable.mul hcomp.aestronglyMeasurable
  refine (hcomp.const_mul ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ)).mono haesm ?_
  filter_upwards with u
  simp only [realLineAffineAdjointFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), Complex.norm_exp]
  have hre : (-star b * (Real.exp u : ℂ)).re = -b.re * Real.exp u := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  have hexp : Real.exp (-b.re * Real.exp u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos u])
  have hnn : 0 ≤ a ^ (-((α + 2) / 2)) := Real.rpow_nonneg ha.le _
  have hmul : a ^ (-((α + 2) / 2)) * Real.exp (-b.re * Real.exp u) ≤ a ^ (-((α + 2) / 2)) :=
    mul_le_of_le_one_right hnn hexp
  exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Almost-everywhere formula for the adjoint of `realLineAffineOp hα ha hb` on `L²(ℝ)`. -/
theorem realLineAffineOp_adjoint_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (ContinuousLinearMap.adjoint (realLineAffineOp hα ha hb) g : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ ((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp (-star b * (Real.exp u : ℂ)) * g (u + Real.log a) := by
  let H : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_realLineAffineAdjointFun (α := α) ha hb g).toLp
      (realLineAffineAdjointFun α a b (g : ℝ → ℂ))
  have hEq : ContinuousLinearMap.adjoint (realLineAffineOp hα ha hb) g = H := by
    refine ext_inner_right ℂ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    have hLhs : ∫ u, ⟪(g : ℝ → ℂ) u, (realLineAffineOp hα ha hb h : ℝ → ℂ) u⟫_ℂ ∂volume =
        ∫ u, star ((g : ℝ → ℂ) u) *
          (((a ^ (-((α + 2) / 2)) : ℝ) : ℂ) *
            Complex.exp (-b * (Real.exp (u - Real.log a) : ℂ)) *
            (h : ℝ → ℂ) (u - Real.log a)) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [realLineAffineOp_coeFn_ae hα ha hb h] with u hu
      rw [hu, RCLike.inner_apply', Complex.star_def, mul_comm]
    rw [hLhs, ← MeasureTheory.integral_add_right_eq_self _ (Real.log a)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_realLineAffineAdjointFun (α := α) ha hb g).coeFn_toLp] with v hv
    rw [hv, RCLike.inner_apply', Complex.star_def, mul_comm, add_sub_cancel_right]
    simp only [realLineAffineAdjointFun, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_neg, RCLike.star_def, Complex.conj_conj]
    ring
  rw [hEq]
  exact (memLp_realLineAffineAdjointFun (α := α) ha hb g).coeFn_toLp

end LaplaceAndCompOp

/-! ### Section 3: Linear Dynamics Definitions (Definitions 2.3–2.7) -/

section LinearDynamics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A vector `x` is irregular for `T : X →L[ℂ] X` if `liminf ‖T^n x‖ = 0` and
`limsup ‖T^n x‖ = ∞` (Definition 2.3, `main.tex:208-215`). -/
def IsIrregularVector (T : X →L[ℂ] X) (x : X) : Prop :=
  Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop = 0 ∧
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop = ⊤

/-- Definitional expansion of `IsIrregularVector`. -/
theorem isIrregularVector_def (T : X →L[ℂ] X) (x : X) :
    IsIrregularVector T x ↔
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop = 0 ∧
        Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop = ⊤ :=
  Iff.rfl

/-- Characterization of irregular vectors in terms of frequent smallness and largeness of
`‖(T ^ n) x‖`. -/
theorem isIrregularVector_iff_frequently (T : X →L[ℂ] X) (x : X) :
    IsIrregularVector T x ↔
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, ‖(T ^ n) x‖ < ε) ∧
        (∀ M : ℝ, ∃ᶠ n in Filter.atTop, M < ‖(T ^ n) x‖) := by
  rw [isIrregularVector_def]
  refine and_congr ?_ ?_
  · constructor
    · intro hlim ε hε
      have hlt : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop <
          ENNReal.ofReal ε := by
        rw [hlim]
        exact ENNReal.ofReal_pos.mpr hε
      refine (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun n hn ↦ ?_
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn
    · intro hfreq
      rw [← le_zero_iff]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      refine Filter.liminf_le_of_frequently_le' ?_
      refine (hfreq ε (NNReal.coe_pos.mpr hε)).mono fun n hn ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal hn.le
  · constructor
    · intro hlim M
      have hlt : ENNReal.ofReal (max M 0) <
          Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ‖(T ^ n) x‖) Filter.atTop := by
        rw [hlim]
        exact ENNReal.ofReal_lt_top
      refine (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono fun n hn ↦ ?_
      have hpos : 0 < ‖(T ^ n) x‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖(T ^ n) x‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [h0, ENNReal.ofReal_zero] at hn
        exact not_lt_zero hn
      exact lt_of_le_of_lt (le_max_left M 0) ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hn)
    · intro hfreq
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine (hfreq (r : ℝ)).mono fun n hn ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal hn.le

/-- An operator `T : X →L[ℂ] X` is Li–Yorke chaotic if it admits an irregular vector
(Definition 2.3, `main.tex:208-215`). -/
def IsLiYorkeChaotic (T : X →L[ℂ] X) : Prop :=
  ∃ x : X, IsIrregularVector T x

/-- Definitional expansion of `IsLiYorkeChaotic`. -/
theorem isLiYorkeChaotic_def (T : X →L[ℂ] X) :
    IsLiYorkeChaotic T ↔ ∃ x : X, IsIrregularVector T x :=
  Iff.rfl

/-- Characterization of Li–Yorke chaos via existence of an irregular vector. -/
@[simp] theorem isLiYorkeChaotic_iff (T : X →L[ℂ] X) :
    IsLiYorkeChaotic T ↔ ∃ x : X, IsIrregularVector T x :=
  Iff.rfl

/-- An isometric operator admits no irregular vectors (remark after Definition 2.3,
`main.tex:216`). -/
theorem not_isIrregularVector_of_isometry {T : X →L[ℂ] X} (hT : ∀ y : X, ‖T y‖ = ‖y‖) (x : X) :
    ¬ IsIrregularVector T x := by
  intro hx
  have hpow : ∀ n : ℕ, ‖(T ^ n) x‖ = ‖x‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hT, ih]
  have hfreq := ((isIrregularVector_iff_frequently T x).mp hx).2 ‖x‖
  obtain ⟨n, hn⟩ := hfreq.exists
  rw [hpow n] at hn
  exact lt_irrefl _ hn

/-- An invertible operator `T : X ≃L[ℂ] X` is expansive if every unit vector `x` satisfies
`2 ≤ ‖(T ^ n) x‖` for some `n : ℤ` (Definition 2.4(i), `main.tex:219-224`). -/
def IsExpansive (T : X ≃L[ℂ] X) : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(T ^ n) x‖

/-- Definitional expansion of `IsExpansive`. -/
theorem isExpansive_def (T : X ≃L[ℂ] X) :
    IsExpansive T ↔ ∀ x : X, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- Characterization of `IsExpansive`. -/
@[simp] theorem isExpansive_iff (T : X ≃L[ℂ] X) :
    IsExpansive T ↔ ∀ x : X, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- An invertible operator `T : X ≃L[ℂ] X` is uniformly expansive if there exists `n > 0` such
that every unit vector `x` satisfies `2 ≤ ‖(T ^ n) x‖` or `2 ≤ ‖(T.symm ^ n) x‖`
(Definition 2.4(ii), `main.tex:219-224`). -/
def IsUniformlyExpansive (T : X ≃L[ℂ] X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖ ∨ 2 ≤ ‖(T.symm ^ n) x‖

/-- Definitional expansion of `IsUniformlyExpansive`. -/
theorem isUniformlyExpansive_def (T : X ≃L[ℂ] X) :
    IsUniformlyExpansive T ↔
      ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖ ∨ 2 ≤ ‖(T.symm ^ n) x‖ :=
  Iff.rfl

/-- Characterization of `IsUniformlyExpansive`. -/
@[simp] theorem isUniformlyExpansive_iff (T : X ≃L[ℂ] X) :
    IsUniformlyExpansive T ↔
      ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖ ∨ 2 ≤ ‖(T.symm ^ n) x‖ :=
  Iff.rfl

/-- Every uniformly expansive operator is expansive. -/
theorem IsUniformlyExpansive.isExpansive {T : X ≃L[ℂ] X} (hT : IsUniformlyExpansive T) :
    IsExpansive T := by
  obtain ⟨n, _, hn⟩ := hT
  intro x hx
  rcases hn x hx with hpos | hneg
  · exact ⟨(n : ℤ), by simpa [zpow_natCast] using hpos⟩
  · refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hneg

/-- An operator `T : X →L[ℂ] X` is positively expansive if every unit vector `x` satisfies
`2 ≤ ‖(T ^ n) x‖` for some `n > 0` (`main.tex:226`). -/
def IsPositivelyExpansive (T : X →L[ℂ] X) : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∃ n : ℕ, 0 < n ∧ 2 ≤ ‖(T ^ n) x‖

/-- Definitional expansion of `IsPositivelyExpansive`. -/
theorem isPositivelyExpansive_def (T : X →L[ℂ] X) :
    IsPositivelyExpansive T ↔ ∀ x : X, ‖x‖ = 1 → ∃ n : ℕ, 0 < n ∧ 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- Characterization of `IsPositivelyExpansive`. -/
@[simp] theorem isPositivelyExpansive_iff (T : X →L[ℂ] X) :
    IsPositivelyExpansive T ↔ ∀ x : X, ‖x‖ = 1 → ∃ n : ℕ, 0 < n ∧ 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- An operator `T : X →L[ℂ] X` is uniformly positively expansive if there exists `n > 0` such
that every unit vector `x` satisfies `2 ≤ ‖(T ^ n) x‖` (`main.tex:226`). -/
def IsUniformlyPositivelyExpansive (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖

/-- Definitional expansion of `IsUniformlyPositivelyExpansive`. -/
theorem isUniformlyPositivelyExpansive_def (T : X →L[ℂ] X) :
    IsUniformlyPositivelyExpansive T ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- Characterization of `IsUniformlyPositivelyExpansive`. -/
@[simp] theorem isUniformlyPositivelyExpansive_iff (T : X →L[ℂ] X) :
    IsUniformlyPositivelyExpansive T ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(T ^ n) x‖ :=
  Iff.rfl

/-- Every uniformly positively expansive operator is positively expansive. -/
theorem IsUniformlyPositivelyExpansive.isPositivelyExpansive {T : X →L[ℂ] X}
    (hT : IsUniformlyPositivelyExpansive T) : IsPositivelyExpansive T := by
  obtain ⟨n, hn, h⟩ := hT
  exact fun x hx ↦ ⟨n, hn, h x hx⟩

/-- A sequence `x : ℕ → X` is a positive `δ`-pseudo-orbit of `T` if `‖T (x n) - x (n + 1)‖ ≤ δ`
for all `n : ℕ` (Definition 2.5, `main.tex:229-230`). -/
def IsPositivePseudoOrbit (T : X →L[ℂ] X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ

/-- Definitional expansion of `IsPositivePseudoOrbit`. -/
theorem isPositivePseudoOrbit_def (T : X →L[ℂ] X) (δ : ℝ) (x : ℕ → X) :
    IsPositivePseudoOrbit T δ x ↔ ∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ :=
  Iff.rfl

/-- Characterization of `IsPositivePseudoOrbit`. -/
@[simp] theorem isPositivePseudoOrbit_iff (T : X →L[ℂ] X) (δ : ℝ) (x : ℕ → X) :
    IsPositivePseudoOrbit T δ x ↔ ∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ :=
  Iff.rfl

/-- The canonical positive `δ`-pseudo-orbit associated to `x` with `T x ≠ 0`
(eq. (2.5), `main.tex:231-238`). -/
def canonicalPseudoOrbit (T : X →L[ℂ] X) (δ : ℝ) (x : X) (n : ℕ) : X :=
  (δ / ‖T x‖ : ℝ) • ∑ j ∈ Finset.Icc 1 (n - 1), (T ^ (n - j)) x

/-- Definitional expansion of `canonicalPseudoOrbit`. -/
theorem canonicalPseudoOrbit_def (T : X →L[ℂ] X) (δ : ℝ) (x : X) (n : ℕ) :
    canonicalPseudoOrbit T δ x n =
      (δ / ‖T x‖ : ℝ) • ∑ j ∈ Finset.Icc 1 (n - 1), (T ^ (n - j)) x := by rfl

/-- When `δ > 0` and `T x ≠ 0`, `canonicalPseudoOrbit T δ x` is a positive `δ`-pseudo-orbit of
`T` (`main.tex:231-238`). -/
theorem isPositivePseudoOrbit_canonicalPseudoOrbit {T : X →L[ℂ] X} {δ : ℝ} (hδ : 0 < δ) {x : X}
    (hx : T x ≠ 0) :
    IsPositivePseudoOrbit T δ (canonicalPseudoOrbit T δ x) := by
  intro n
  cases n with
  | zero =>
    simp [canonicalPseudoOrbit_def, hδ.le]
  | succ k =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hstep : T (canonicalPseudoOrbit T δ x (k + 1)) -
        canonicalPseudoOrbit T δ x (k + 2) = -((δ / ‖T x‖ : ℝ) • T x) := by
      simp only [canonicalPseudoOrbit_def, Nat.add_sub_cancel]
      rw [show k + 2 - 1 = k + 1 by omega, T.map_smul_of_tower, map_sum, hsplit,
        Finset.sum_insert hnotmem, smul_add]
      have hsum : ∑ j ∈ Finset.Icc 1 k, T ((T ^ (k + 1 - j)) x) =
          ∑ j ∈ Finset.Icc 1 k, (T ^ (k + 2 - j)) x := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hexp : k + 2 - j = (k + 1 - j) + 1 := by omega
        rw [hexp, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hsum, show k + 2 - (k + 1) = 1 by omega, pow_one]
      abel
    rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- An operator `T : X →L[ℂ] X` has the positive shadowing property if for every `ε > 0` there
exists `δ > 0` such that every positive `δ`-pseudo-orbit is `ε`-shadowed by a true orbit
(Definition 2.6, `main.tex:244-245`). -/
def HasPositiveShadowing (T : X →L[ℂ] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℕ → X, IsPositivePseudoOrbit T δ y → ∃ x : X, ∀ n : ℕ, ‖(T ^ n) x - y n‖ ≤ ε

/-- Definitional expansion of `HasPositiveShadowing`. -/
theorem hasPositiveShadowing_def (T : X →L[ℂ] X) :
    HasPositiveShadowing T ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℕ → X, IsPositivePseudoOrbit T δ y → ∃ x : X, ∀ n : ℕ, ‖(T ^ n) x - y n‖ ≤ ε :=
  Iff.rfl

/-- Characterization of `HasPositiveShadowing`. -/
@[simp] theorem hasPositiveShadowing_iff (T : X →L[ℂ] X) :
    HasPositiveShadowing T ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℕ → X, IsPositivePseudoOrbit T δ y → ∃ x : X, ∀ n : ℕ, ‖(T ^ n) x - y n‖ ≤ ε :=
  Iff.rfl

/-- An operator `T : X →L[ℂ] X` is hyperbolic if its spectrum is disjoint from the unit circle. -/
def IsHyperbolicOperator (T : X →L[ℂ] X) : Prop :=
  Disjoint (spectrum ℂ T) {z : ℂ | ‖z‖ = 1}

/-- Definitional expansion of `IsHyperbolicOperator`. -/
theorem isHyperbolicOperator_def (T : X →L[ℂ] X) :
    IsHyperbolicOperator T ↔ Disjoint (spectrum ℂ T) {z : ℂ | ‖z‖ = 1} :=
  Iff.rfl

/-- Characterization of `IsHyperbolicOperator`. -/
@[simp] theorem isHyperbolicOperator_iff (T : X →L[ℂ] X) :
    IsHyperbolicOperator T ↔ Disjoint (spectrum ℂ T) {z : ℂ | ‖z‖ = 1} :=
  Iff.rfl

/-- An operator `T : X →L[ℂ] X` is absolutely Cesàro bounded if there exists `M > 0` such that
`(1 / n) * ∑_{j=1}^n ‖T^j x‖ ≤ M * ‖x‖` for all `x : X` and `n > 0`
(Definition 2.7, `main.tex:250-255`). -/
def IsAbsolutelyCesaroBounded (T : X →L[ℂ] X) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ x : X, ∀ n : ℕ, 0 < n →
    (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖ ≤ M * ‖x‖

/-- Definitional expansion of `IsAbsolutelyCesaroBounded`. -/
theorem isAbsolutelyCesaroBounded_def (T : X →L[ℂ] X) :
    IsAbsolutelyCesaroBounded T ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x : X, ∀ n : ℕ, 0 < n →
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖ ≤ M * ‖x‖ :=
  Iff.rfl

/-- Characterization of `IsAbsolutelyCesaroBounded`. -/
@[simp] theorem isAbsolutelyCesaroBounded_iff (T : X →L[ℂ] X) :
    IsAbsolutelyCesaroBounded T ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x : X, ∀ n : ℕ, 0 < n →
        (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖ ≤ M * ‖x‖ :=
  Iff.rfl

/-- Equivalence of `IsAbsolutelyCesaroBounded` with the supremum formulation
`sup_{n ≥ 1} (1 / n) * ∑_{j=1}^n ‖T^j x‖ ≤ M * ‖x‖` (Definition 2.7, `main.tex:250-255`). -/
theorem isAbsolutelyCesaroBounded_iff_sSup (T : X →L[ℂ] X) :
    IsAbsolutelyCesaroBounded T ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x : X,
        BddAbove ((fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖) ''
            Set.Ioi (0 : ℕ)) ∧
          sSup ((fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖) ''
            Set.Ioi (0 : ℕ)) ≤ M * ‖x‖ := by
  constructor
  · rintro ⟨M, hM, hbound⟩
    refine ⟨M, hM, fun x ↦ ?_⟩
    set S : Set ℝ := (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖) ''
      Set.Ioi (0 : ℕ)
    have hne : S.Nonempty := ⟨_, ⟨1, Nat.one_pos, rfl⟩⟩
    have hbdd : BddAbove S := by
      refine ⟨M * ‖x‖, ?_⟩
      rintro _ ⟨n, hn, rfl⟩
      exact hbound x n hn
    refine ⟨hbdd, csSup_le hne ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact hbound x n hn
  · rintro ⟨M, hM, hsup⟩
    refine ⟨M, hM, fun x n hn ↦ ?_⟩
    obtain ⟨hbdd, hle⟩ := hsup x
    have hmem : (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖(T ^ j) x‖ ∈
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, ‖(T ^ j) x‖) '' Set.Ioi (0 : ℕ) :=
      ⟨n, hn, rfl⟩
    exact (le_csSup hbdd hmem).trans hle

end LinearDynamics

end

end

end Papers.arxiv_2506_15822
