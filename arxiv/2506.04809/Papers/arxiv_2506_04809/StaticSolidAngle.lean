module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.SurfaceIntegralReduction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Aligned Frames and Exact Static Solid-Angle Identities

Proves the existence of a field-point-aligned orthonormal frame `RotatedSphereFrame x` for every
$\mathbf{x} \in \mathbb{R}^3$, evaluates the elementary solid-angle elevation integral over
$[0, \pi]$, and establishes the exact static constant-pressure Gauss solid-angle identities for
both the Kirchhoff--Helmholtz pressure integral (`kirchhoffSphereIntegral`) and its spatial
normal derivative (`kirchhoffNormalSphereIntegral`) at exterior and interior observation points.

## Main declarations

* `Papers.arxiv_2506_04809.exists_rotatedSphereFrame`: existence of a field-point-aligned
  orthonormal frame with `F.ρ = ‖x‖` for every `x : E3`.
* `Papers.arxiv_2506_04809.integral_geomFactorF0_div_sq_mul_sin`: exact elementary elevation
  integral of the static solid-angle kernel $f_0(\psi) \sin\psi / R(\psi)^2$ on $[0, \pi]$.
* `Papers.arxiv_2506_04809.kirchhoffSphereIntegral_static_unit_exterior`,
  `Papers.arxiv_2506_04809.kirchhoffSphereIntegral_static_unit_interior`,
  `Papers.arxiv_2506_04809.kirchhoffSphereIntegral_static_unit_interior_inward`: exact static
  unit-pressure exterior vanishing and interior reproduction identities.
* `Papers.arxiv_2506_04809.kirchhoffNormalSphereIntegral_static_unit_exterior`,
  `Papers.arxiv_2506_04809.kirchhoffNormalSphereIntegral_static_unit_interior`: exact vanishing
  of the normal-derivative boundary integral for a static constant unit pressure field at
  exterior and interior points.

## Source correspondence

* `Manuscript.tex`:
  - Aligned-frame construction: `exists_rotatedSphereFrame`.
  - Static exterior vanishing and interior normal reproduction:
    `kirchhoffSphereIntegral_static_unit_exterior`,
    `kirchhoffSphereIntegral_static_unit_interior`,
    `kirchhoffSphereIntegral_static_unit_interior_inward`,
    `kirchhoffNormalSphereIntegral_static_unit_exterior`,
    `kirchhoffNormalSphereIntegral_static_unit_interior`.

## Formalization notes

None; all identities in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_2506_04809

/-! ### Existence of aligned frames and exact static solid-angle theorems -/

/-- Every point `x : E3` admits an aligned `RotatedSphereFrame x` with `F.ρ = ‖x‖`. -/
theorem exists_rotatedSphereFrame (x : E3) : ∃ F : RotatedSphereFrame x, F.ρ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨{
      e₁ := (standardRotatedSphereFrame 0).e₁
      e₂ := (standardRotatedSphereFrame 0).e₂
      e₃ := (standardRotatedSphereFrame 0).e₃
      ρ := 0
      norm_e₁ := (standardRotatedSphereFrame 0).norm_e₁
      norm_e₂ := (standardRotatedSphereFrame 0).norm_e₂
      norm_e₃ := (standardRotatedSphereFrame 0).norm_e₃
      inner_e₁_e₂ := (standardRotatedSphereFrame 0).inner_e₁_e₂
      inner_e₁_e₃ := (standardRotatedSphereFrame 0).inner_e₁_e₃
      inner_e₂_e₃ := (standardRotatedSphereFrame 0).inner_e₂_e₃
      x_eq := by simp }, by simp⟩
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
    have hv : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ u)) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hij : i = j := Subtype.ext (by
        have hi : (i : Fin 3) = 2 := i.2
        have hj : (j : Fin 3) = 2 := j.2
        exact hi.trans hj.symm)
      subst hij
      simp [Set.domRestrict_apply, hu]
    have hcard : Module.finrank ℝ E3 = Fintype.card (Fin 3) := by simp
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb2 : b 2 = u := hb 2 (Set.mem_singleton 2)
    refine ⟨{
      e₁ := b 0
      e₂ := b 1
      e₃ := b 2
      ρ := ‖x‖
      norm_e₁ := b.orthonormal.1 0
      norm_e₂ := b.orthonormal.1 1
      norm_e₃ := b.orthonormal.1 2
      inner_e₁_e₂ := b.orthonormal.2 (by decide)
      inner_e₁_e₃ := b.orthonormal.2 (by decide)
      inner_e₂_e₃ := b.orthonormal.2 (by decide)
      x_eq := by rw [hb2, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul] }, rfl⟩

private lemma rotatedDist_sq_pos {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hne : ρ ≠ a) (ψ : ℝ) :
    0 < ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ := by
  have hcos : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hmul : 2 * ρ * a * Real.cos ψ ≤ 2 * ρ * a :=
    mul_le_of_le_one_right (by positivity) hcos
  have hsq : 0 < (ρ - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

private lemma rotatedDist_pos {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hne : ρ ≠ a) (ψ : ℝ) :
    0 < rotatedDist a ρ ψ := by
  rw [rotatedDist_def]
  exact Real.sqrt_pos.mpr (rotatedDist_sq_pos ha hρ hne ψ)

private lemma hasDerivAt_staticSolidAngleAntideriv {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hne : ρ ≠ a) (ψ : ℝ) :
    HasDerivAt
      (fun θ ↦ (a * Real.cos θ - ρ) / (a ^ 2 * rotatedDist a ρ θ))
      ((geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2) * Real.sin ψ) ψ := by
  have hsqpos : 0 < ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ := rotatedDist_sq_pos ha hρ hne ψ
  have hRpos : 0 < rotatedDist a ρ ψ := rotatedDist_pos ha hρ hne ψ
  have hRne : rotatedDist a ρ ψ ≠ 0 := hRpos.ne'
  have hRsq : rotatedDist a ρ ψ ^ 2 = ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ := by
    rw [rotatedDist_def]; exact Real.sq_sqrt hsqpos.le
  have hnum : HasDerivAt (fun θ ↦ a * Real.cos θ - ρ) (-(a * Real.sin ψ)) ψ := by
    have h1 := (Real.hasDerivAt_cos ψ).const_mul a
    simpa [mul_neg] using h1.sub_const ρ
  have hrad : HasDerivAt (fun θ ↦ ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos θ)
      (2 * ρ * a * Real.sin ψ) ψ := by
    have h1 := (Real.hasDerivAt_cos ψ).const_mul (2 * ρ * a)
    simpa [mul_neg] using h1.const_sub (ρ ^ 2 + a ^ 2)
  have hR : HasDerivAt (fun θ ↦ rotatedDist a ρ θ)
      (ρ * a * Real.sin ψ / rotatedDist a ρ ψ) ψ := by
    have h1 := (Real.hasDerivAt_sqrt hsqpos.ne').comp ψ hrad
    have heq : (Real.sqrt ∘ fun θ ↦ ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos θ) =
        fun θ ↦ rotatedDist a ρ θ := funext fun θ ↦ (rotatedDist_def a ρ θ).symm
    rw [heq] at h1
    refine h1.congr_deriv ?_
    rw [← rotatedDist_def]
    field_simp [hRne]
  have hden : HasDerivAt (fun θ ↦ a ^ 2 * rotatedDist a ρ θ)
      (a ^ 2 * (ρ * a * Real.sin ψ / rotatedDist a ρ ψ)) ψ :=
    hR.const_mul (a ^ 2)
  have hden_ne : a ^ 2 * rotatedDist a ρ ψ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha.ne') hRne
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  rw [geomFactorF0_def]
  field_simp [ha.ne', hRne]
  rw [hRsq]
  ring

/-- Exact elementary elevation integral of the static solid-angle kernel
$f_0(\psi) \sin\psi / R(\psi)^2$ over $\psi \in [0, \pi]$ for $a > 0$, $\rho \ge 0$, $\rho \ne a$:
$$\int_0^\pi \frac{\rho\cos\psi - a}{R(\psi)^3} \sin\psi\,d\psi =
  \frac{1}{a^2}\left(\frac{\rho - a}{|\rho - a|} - 1\right).$$ -/
theorem integral_geomFactorF0_div_sq_mul_sin {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hne : ρ ≠ a) :
    ∫ ψ in (0 : ℝ)..Real.pi,
      (geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2) * Real.sin ψ =
      ((ρ - a) / |ρ - a| - 1) / a ^ 2 := by
  have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun θ ↦ (a * Real.cos θ - ρ) / (a ^ 2 * rotatedDist a ρ θ))
        ((geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2) * Real.sin ψ) ψ :=
    fun ψ _ ↦ hasDerivAt_staticSolidAngleAntideriv ha hρ hne ψ
  have hcont : Continuous (fun ψ ↦ (geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2) * Real.sin ψ) := by
    have hRcont : Continuous (fun ψ ↦ rotatedDist a ρ ψ) := by
      simp_rw [rotatedDist_def]
      fun_prop
    have hRne : ∀ ψ, rotatedDist a ρ ψ ≠ 0 := fun ψ ↦ (rotatedDist_pos ha hρ hne ψ).ne'
    simp_rw [geomFactorF0_def]
    exact (((continuous_const.mul Real.continuous_cos).sub continuous_const).div hRcont hRne |>.div
      (hRcont.pow 2) (fun ψ ↦ pow_ne_zero 2 (hRne ψ))).mul Real.continuous_sin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 Real.pi)]
  have hRpi : rotatedDist a ρ Real.pi = ρ + a := by
    rw [rotatedDist_def, Real.cos_pi]
    have hsq : ρ ^ 2 + a ^ 2 - 2 * ρ * a * (-1) = (ρ + a) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hR0 : rotatedDist a ρ 0 = |ρ - a| := by
    rw [rotatedDist_def, Real.cos_zero]
    have hsq : ρ ^ 2 + a ^ 2 - 2 * ρ * a * 1 = (ρ - a) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
  rw [Real.cos_pi, Real.cos_zero, hRpi, hR0]
  have habs : |ρ - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hsum : ρ + a ≠ 0 := by linarith
  field_simp [ha.ne', habs, hsum]
  ring

private lemma integrable_kirchhoffIntegrand_static_unit {a c : ℝ} {x : E3} (ha : 0 < a)
    (hne : ‖x‖ ≠ a) (t : ℝ) :
    Integrable
      (fun u : S2 ↦
        kirchhoffIntegrand c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (u : E3) x (a • (u : E3)) t)
      (volume : Measure E3).toSphere := by
  have hne_pt : ∀ u : S2, x - a • (u : E3) ≠ 0 := by
    intro u heq
    have hx_eq : x = a • (u : E3) := sub_eq_zero.mp heq
    have hnorm : ‖x‖ = a := by
      rw [hx_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2,
        mul_one]
    exact hne hnorm
  have hcont : Continuous (fun u : S2 ↦
      kirchhoffIntegrand c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (u : E3) x (a • (u : E3)) t) := by
    have heq : (fun u : S2 ↦
        kirchhoffIntegrand c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (u : E3) x (a • (u : E3)) t) =
        fun u : S2 ↦
          inner ℝ (x - a • (u : E3)) (u : E3) / ‖x - a • (u : E3)‖ ^ 3 := by
      ext u
      rw [kirchhoffIntegrand_static_unit, unitDir_apply, dispDist_apply, inner_smul_left,
        RCLike.conj_to_real]
      have hpos : ‖x - a • (u : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_pt u)
      field_simp [hpos]
    rw [heq]
    have hsub : Continuous (fun u : S2 ↦ x - a • (u : E3)) :=
      continuous_const.sub (continuous_subtype_val.const_smul a)
    exact (hsub.inner continuous_subtype_val).div (hsub.norm.pow 3)
      (fun u ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hne_pt u)))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma kirchhoffSphereIntegral_static_unit_eq {a c : ℝ} {x : E3} (ha : 0 < a)
    (hne : ‖x‖ ≠ a) (t : ℝ) :
    kirchhoffSphereIntegral a c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x t =
      ((‖x‖ - a) / |‖x‖ - a| - 1) / 2 := by
  obtain ⟨F, hFρ⟩ := exists_rotatedSphereFrame x
  have hint := integrable_kirchhoffIntegrand_static_unit (c := c) ha hne t
  rw [kirchhoffSphereIntegral_eq_reduced F a c t hint
    (fun _ _ ↦ intervalIntegrable_const)
    (fun _ _ ↦ intervalIntegrable_const)
    (fun _ _ ↦ intervalIntegrable_const)]
  rw [kirchhoffReducedIntegral_def, hFρ]
  have hP0 : ∀ ψ τ, azimuthalMoment0 (fun _ _ _ ↦ (1 : ℝ)) ψ τ = 2 * Real.pi := fun _ _ ↦ by
    simp [azimuthalMoment0_def]
  have hZ : ∀ ψ τ, azimuthalMoment0 (fun _ _ _ ↦ (0 : ℝ)) ψ τ = 0 := fun _ _ ↦ by
    simp [azimuthalMoment0_def]
  simp only [hP0, hZ, mul_zero, zero_add, zero_div, sub_zero]
  have hpull : (∫ ψ in (0 : ℝ)..Real.pi,
      (geomFactorF0 a ‖x‖ ψ / rotatedDist a ‖x‖ ψ ^ 2 * (2 * Real.pi)) * Real.sin ψ) =
      (2 * Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi,
        (geomFactorF0 a ‖x‖ ψ / rotatedDist a ‖x‖ ψ ^ 2) * Real.sin ψ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    ring
  rw [hpull, integral_geomFactorF0_div_sq_mul_sin ha (norm_nonneg x) hne]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

/-- Static unit-pressure exterior flux vanishing (Gauss solid-angle theorem): for any point
$\mathbf{x}$ strictly outside the sphere of radius $a > 0$ ($\|\mathbf{x}\| > a$), the
Kirchhoff--Helmholtz integral of a static constant unit pressure field vanishes identically. -/
theorem kirchhoffSphereIntegral_static_unit_exterior {a c : ℝ} {x : E3} (ha : 0 < a)
    (hx : a < ‖x‖) (t : ℝ) :
    kirchhoffSphereIntegral a c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x t = 0 := by
  rw [kirchhoffSphereIntegral_static_unit_eq ha hx.ne' t]
  have hpos : 0 < ‖x‖ - a := sub_pos.mpr hx
  rw [abs_of_pos hpos, div_self hpos.ne', sub_self, zero_div]

/-- Static unit-pressure interior reproduction (outward normal convention): for any point
$\mathbf{x}$ strictly inside the sphere of radius $a > 0$ ($\|\mathbf{x}\| < a$), the outward-normal
Kirchhoff--Helmholtz integral of a static constant unit pressure field equals `-1`. -/
theorem kirchhoffSphereIntegral_static_unit_interior {a c : ℝ} {x : E3} (ha : 0 < a)
    (hx : ‖x‖ < a) (t : ℝ) :
    kirchhoffSphereIntegral a c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x t = -1 := by
  rw [kirchhoffSphereIntegral_static_unit_eq ha hx.ne t]
  have hneg : ‖x‖ - a < 0 := sub_neg.mpr hx
  rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
  ring

/-- Static unit-pressure interior reproduction (inward normal convention): reversing the normal
from outward $\mathbf{u}$ to inward $-\mathbf{u}$ yields `+1` for every interior point
$\|\mathbf{x}\| < a$. -/
theorem kirchhoffSphereIntegral_static_unit_interior_inward {a c : ℝ} {x : E3} (ha : 0 < a)
    (hx : ‖x‖ < a) (t : ℝ) :
    (a ^ 2 / (4 * Real.pi)) *
      ∫ u : S2,
        kirchhoffIntegrand c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (-(u : E3)) x (a • (u : E3)) t ∂(volume : Measure E3).toSphere = 1 := by
  have hneg := kirchhoffSphereIntegral_interior_neg a c (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    x t
  simp only [neg_zero] at hneg
  rw [hneg, kirchhoffSphereIntegral_static_unit_interior ha hx t]
  norm_num

/-! ### Static unit-pressure vanishing of the normal-derivative integral -/

private lemma kirchhoffNormalSphereIntegral_static_unit_eq_one (a c : ℝ) (n x : E3) (t : ℝ) :
    kirchhoffNormalSphereIntegral a c (fun _ _ ↦ 1) 0 0 0 0 n x t =
      kirchhoffNormalSphereIntegral a 1 (fun _ _ ↦ 1) 0 0 0 0 n x t := by
  rw [kirchhoffNormalSphereIntegral_def, kirchhoffNormalSphereIntegral_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [kirchhoffNormalIntegrand_def, Pi.zero_apply, zero_div, mul_zero, zero_add, add_zero]

/-- Static unit-pressure exterior vanishing of the normal-derivative boundary integral: for any
point $\mathbf{x}$ strictly outside the sphere of radius $a > 0$ ($\|\mathbf{x}\| > a$),
`kirchhoffNormalSphereIntegral` vanishes identically for a static constant unit pressure field. -/
theorem kirchhoffNormalSphereIntegral_static_unit_exterior {a c : ℝ} {x : E3} (ha : 0 < a)
    (hx : a < ‖x‖) (n : E3) (t : ℝ) :
    kirchhoffNormalSphereIntegral a c (fun _ _ ↦ 1) 0 0 0 0 n x t = 0 := by
  rw [kirchhoffNormalSphereIntegral_static_unit_eq_one]
  have hd : HasDerivAt
      (fun s : ℝ ↦
        kirchhoffSphereIntegral a 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (x + s • n) t)
      (kirchhoffNormalSphereIntegral a 1 (fun _ _ ↦ 1) 0 0 0 0 n x t) 0 :=
    hasDerivAt_kirchhoffSphereIntegral_line ha one_ne_zero hx.ne'
      (fun _ τ ↦ hasDerivAt_const τ 1) (fun _ τ ↦ hasDerivAt_const τ 0)
      (fun _ τ ↦ hasDerivAt_const τ 0)
      continuous_const continuous_const continuous_const continuous_const continuous_const
  have hcont : Continuous (fun s : ℝ ↦ ‖x + s • n‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hev : (fun s : ℝ ↦
      kirchhoffSphereIntegral a 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (x + s • n) t) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hx))] with s hs
    exact kirchhoffSphereIntegral_static_unit_exterior ha hs t
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Static unit-pressure interior vanishing of the normal-derivative boundary integral: for any
point $\mathbf{x}$ strictly inside the sphere of radius $a > 0$ ($\|\mathbf{x}\| < a$),
`kirchhoffNormalSphereIntegral` vanishes identically for a static constant unit pressure field. -/
theorem kirchhoffNormalSphereIntegral_static_unit_interior {a c : ℝ} {x : E3} (ha : 0 < a)
    (hx : ‖x‖ < a) (n : E3) (t : ℝ) :
    kirchhoffNormalSphereIntegral a c (fun _ _ ↦ 1) 0 0 0 0 n x t = 0 := by
  rw [kirchhoffNormalSphereIntegral_static_unit_eq_one]
  have hd : HasDerivAt
      (fun s : ℝ ↦
        kirchhoffSphereIntegral a 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (x + s • n) t)
      (kirchhoffNormalSphereIntegral a 1 (fun _ _ ↦ 1) 0 0 0 0 n x t) 0 :=
    hasDerivAt_kirchhoffSphereIntegral_line ha one_ne_zero hx.ne
      (fun _ τ ↦ hasDerivAt_const τ 1) (fun _ τ ↦ hasDerivAt_const τ 0)
      (fun _ τ ↦ hasDerivAt_const τ 0)
      continuous_const continuous_const continuous_const continuous_const continuous_const
  have hcont : Continuous (fun s : ℝ ↦ ‖x + s • n‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hev : (fun s : ℝ ↦
      kirchhoffSphereIntegral a 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (x + s • n) t) =ᶠ[𝓝 0]
      fun _ ↦ (-1 : ℝ) := by
    filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using hx))] with s hs
    exact kirchhoffSphereIntegral_static_unit_interior ha hs t
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq hev)

end Papers.arxiv_2506_04809
