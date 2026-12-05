module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_19177.RadialMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Alpha-Stable Radial and Skewed-Cone Integrals

This module computes exact closed-form radial and negatively skewed cone integrals, together with
sharp integrability equivalences, for $\alpha$-stable jump kernels $u \mapsto \|u\|^{-d - \alpha}$
on `EuclideanSpace ℝ (Fin d)` (`0 < d`).

## Main declarations

- **Small-ball second moment**: `integrableOn_ball_alphaStable_sq`, `integral_ball_alphaStable_sq`,
  and negatively skewed cone counterparts `integrableOn_ball_negCone_alphaStable_sq`,
  `inv_mul_integral_ball_negCone_alphaStable_sq`, `integral_ball_negCone_alphaStable_sq`.
- **Annulus first moment**: `integrableOn_annulus_alphaStable_norm` and closed-form formulas across
  $1 < \alpha$, $\alpha = 1$, and $\alpha < 1$ (`integral_annulus_alphaStable_norm_gt_one`,
  `integral_annulus_alphaStable_norm_eq_one`, `integral_annulus_alphaStable_norm_lt_one`), along
  with their negatively skewed cone identities.
- **Large-jump $p$-moment**: `integrableOn_complBall_alphaStable_rpow_iff`,
  `integrableOn_complBall_alphaStable_rpow`, `not_integrableOn_complBall_alphaStable_rpow`,
  `integral_complBall_alphaStable_rpow`, and negatively skewed cone counterparts.
- **Quadratic parameter equivalence**: `alphaStable_quad_pos_iff`, rewriting the quadratic Lyapunov
  drift-tail condition for $0 < p < 1$, $0 < \alpha < 1$, and $1/2 \le \zeta \le 1$.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Section 4 (Example 2):
  explicit evaluation of $\phi^{\mathrm{ball}}_+(x)$, $\phi^{\mathrm{ann}}_\tau(x)$, and
  $\phi^{\mathrm{large}}(x)$ for $\alpha$-stable jump kernels and the quadratic parameter threshold.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ENNReal Real Metric Set intervalIntegral
open scoped RealInnerProductSpace Interval

namespace Papers.arxiv_2509_19177

private lemma rpow_radial_prod {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (q α : ℝ) :
    (unitSphereArea d * r ^ (d - 1)) * (r ^ q * r ^ (-(d : ℝ) - α)) =
      unitSphereArea d * r ^ (q - α - 1) := by
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [← Real.rpow_natCast r (d - 1), hd1]
  have hmul : r ^ ((d : ℝ) - 1) * (r ^ q * r ^ (-(d : ℝ) - α)) = r ^ (q - α - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  rw [mul_assoc, hmul]

private lemma preimage_norm_Iio_eq_ball {d : ℕ} (R : ℝ) :
    (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Iio R = Metric.ball 0 R := by
  ext u
  simp [Metric.mem_ball, dist_zero_right]

private lemma preimage_norm_Ico_eq_annulus {d : ℕ} (a b : ℝ) :
    (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ico a b =
      {u : EuclideanSpace ℝ (Fin d) | a ≤ ‖u‖ ∧ ‖u‖ < b} := by
  ext u
  simp [Set.mem_Ico]

private lemma preimage_norm_Ici_eq_complBall {d : ℕ} (R : ℝ) :
    (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ici R = (Metric.ball 0 R)ᶜ := by
  ext u
  simp [Metric.mem_ball, dist_zero_right]

/-! ### Small-Ball Second Moment -/

private lemma integrableOn_Ioc_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    IntegrableOn (fun r : ℝ ↦ (unitSphereArea d * r ^ (d - 1)) * (r ^ 2 * r ^ (-(d : ℝ) - α)))
      (Set.Ioc 0 R) volume := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ unitSphereArea d * r ^ (1 - α)) volume 0 R :=
    (intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).const_mul (unitSphereArea d)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at hint
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
  have hexp : (2 : ℝ) - α - 1 = 1 - α := by ring
  rw [← Real.rpow_two r, rpow_radial_prod hd hr.1 2 α, hexp]

private lemma integral_Iio_inter_Ioi_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    ∫ r in Set.Iio R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r ^ 2 * r ^ (-(d : ℝ) - α)) ∂volume =
      (unitSphereArea d / (2 - α)) * R ^ (2 - α) := by
  have hinter : Set.Iio R ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 R := by
    ext r
    simp [and_comm]
  rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR]
  have hcongr :
      ∫ r in (0 : ℝ)..R, (unitSphereArea d * r ^ (d - 1)) * (r ^ 2 * r ^ (-(d : ℝ) - α)) =
        ∫ r in (0 : ℝ)..R, unitSphereArea d * r ^ (1 - α) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hR] at hr
    have hexp : (2 : ℝ) - α - 1 = 1 - α := by ring
    rw [← Real.rpow_two r, rpow_radial_prod hd hr.1 2 α, hexp]
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < 1 - α))]
  have h2α : (1 - α) + 1 = 2 - α := by ring
  rw [h2α, Real.zero_rpow (by linarith : 2 - α ≠ 0), sub_zero]
  ring

/-- Integrability of the second moment $u \mapsto \|u\|^2 \|u\|^{-d - \alpha}$ for an
$\alpha$-stable kernel on the Euclidean ball `Metric.ball 0 R` when `α < 2` and `0 ≤ R`. -/
theorem integrableOn_ball_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 R) volume := by
  let g : ℝ → ℝ := fun r ↦ r ^ 2 * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖) (Metric.ball 0 R) volume
  rw [integrableOn_ball_comp_norm_iff hd g hR, intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  exact integrableOn_Ioc_alphaStable_sq hd hα2 hR

/-- Closed-form second moment of the $\alpha$-stable kernel on `Metric.ball 0 R` for
`α < 2` and `0 ≤ R`: $\int_{B(0, R)} \|u\|^2 \|u\|^{-d-\alpha}\,\mathrm{d}u =
\frac{S(d)}{2 - \alpha} R^{2 - \alpha}$. -/
theorem integral_ball_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (2 - α)) * R ^ (2 - α) := by
  rw [← preimage_norm_Iio_eq_ball,
    setIntegral_comp_norm hd (fun r ↦ r ^ 2 * r ^ (-(d : ℝ) - α)) measurableSet_Iio]
  simpa [smul_eq_mul] using integral_Iio_inter_Ioi_alphaStable_sq hd hα2 hR

/-- Integrability of the second moment $u \mapsto \|u\|^2 \|u\|^{-d - \alpha}$ on the ball-cone
intersection `Metric.ball 0 R ∩ negCone x ζ` for `x ≠ 0`, `0 ≤ ζ < 1`, `α < 2`, and `0 ≤ R`. -/
theorem integrableOn_ball_negCone_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 R ∩ negCone x ζ) volume := by
  let g : ℝ → ℝ := fun r ↦ r ^ 2 * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
    (Metric.ball 0 R ∩ negCone x ζ) volume
  rw [← preimage_norm_Iio_eq_ball]
  refine (integrableOn_negCone_comp_norm_iff hd hx hζ0 hζ1 measurableSet_Iio
    (by fun_prop)).mpr ?_
  rw [preimage_norm_Iio_eq_ball]
  exact integrableOn_ball_alphaStable_sq hd hα2 hR

/-- Normalized second-moment integral of the $\alpha$-stable kernel on
`Metric.ball 0 R ∩ negCone x ζ` for `x ≠ 0`, `0 ≤ ζ < 1`, `α < 2`, and `0 ≤ R`. -/
theorem inv_mul_integral_ball_negCone_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ negCone x ζ,
          ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (2 - α)) * R ^ (2 - α) := by
  let g : ℝ → ℝ := fun r ↦ r ^ 2 * r ^ (-(d : ℝ) - α)
  change (negConeVolRatio d ζ)⁻¹ *
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ negCone x ζ, g ‖u‖ ∂volume =
    (unitSphereArea d / (2 - α)) * R ^ (2 - α)
  rw [← preimage_norm_Iio_eq_ball,
    setIntegral_negCone_eq_radial hd hx hζ0 hζ1 measurableSet_Iio (by fun_prop)]
  exact integral_Iio_inter_Ioi_alphaStable_sq hd hα2 hR

/-- Second-moment integral of the $\alpha$-stable kernel on `Metric.ball 0 R ∩ negCone x ζ`
for `x ≠ 0`, `0 ≤ ζ < 1`, `α < 2`, and `0 ≤ R`. -/
theorem integral_ball_negCone_alphaStable_sq {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ negCone x ζ,
        ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      negConeVolRatio d ζ * ((unitSphereArea d / (2 - α)) * R ^ (2 - α)) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (negConeVolRatio_pos hd hζ0 hζ1).ne']
  exact inv_mul_integral_ball_negCone_alphaStable_sq hd hx hζ0 hζ1 hα2 hR

/-! ### Annulus First Moment (Radial and Negatively Skewed Cone) -/

private lemma annulus_radial_integrand_eq {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) =
      unitSphereArea d * r ^ (-α) := by
  have hexp : (1 : ℝ) - α - 1 = -α := by ring
  nth_rw 2 [← Real.rpow_one r]
  rw [rpow_radial_prod hd hr 1 α, hexp]

private lemma integrableOn_Ioc_alphaStable_norm {d : ℕ} (hd : 0 < d)
    (α : ℝ) {R τ : ℝ} (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IntegrableOn (fun r : ℝ ↦ (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)))
      (Set.Ioc (R ^ τ) R) volume := by
  have hRτ_pos : 0 < R ^ τ := zero_lt_one.trans_le (Real.one_le_rpow hR.le hτ0)
  have hRτ_le : R ^ τ ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hτ1
  have h0 : (0 : ℝ) ∉ [[R ^ τ, R]] := by
    rw [uIcc_of_le hRτ_le]
    rintro ⟨h1, _⟩
    linarith
  have hint : IntervalIntegrable (fun r : ℝ ↦ unitSphereArea d * r ^ (-α)) volume (R ^ τ) R :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul (unitSphereArea d)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hRτ_le] at hint
  refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
  exact (annulus_radial_integrand_eq hd (hRτ_pos.trans hr.1) α).symm

private lemma integral_Ico_inter_Ioi_alphaStable_norm_eq {d : ℕ} (hd : 0 < d)
    (α : ℝ) {R τ : ℝ} (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ico (R ^ τ) R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) ∂volume =
      unitSphereArea d * ∫ r in (R ^ τ)..R, r ^ (-α) := by
  have hRτ_pos : 0 < R ^ τ := zero_lt_one.trans_le (Real.one_le_rpow hR.le hτ0)
  have hRτ_le : R ^ τ ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hτ1
  have hinter : Set.Ico (R ^ τ) R ∩ Set.Ioi (0 : ℝ) = Set.Ico (R ^ τ) R :=
    Set.inter_eq_left.mpr fun _ hr ↦ hRτ_pos.trans_le hr.1
  rw [hinter, setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hRτ_le]
  have hcongr : ∫ r in (R ^ τ)..R, (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) =
      ∫ r in (R ^ τ)..R, unitSphereArea d * r ^ (-α) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hRτ_le] at hr
    exact annulus_radial_integrand_eq hd (hRτ_pos.trans hr.1) α
  rw [hcongr, intervalIntegral.integral_const_mul]

private lemma integral_Ico_inter_Ioi_alphaStable_norm_ne_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : α ≠ 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ico (R ^ τ) R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) ∂volume =
      (unitSphereArea d / (1 - α)) * (R ^ (1 - α) - R ^ ((1 - α) * τ)) := by
  rw [integral_Ico_inter_Ioi_alphaStable_norm_eq hd α hR hτ0 hτ1]
  have hR_pos : 0 < R := by linarith
  have hRτ_pos : 0 < R ^ τ := zero_lt_one.trans_le (Real.one_le_rpow hR.le hτ0)
  have hRτ_le : R ^ τ ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hτ1
  have h0 : (0 : ℝ) ∉ [[R ^ τ, R]] := by
    rw [uIcc_of_le hRτ_le]
    rintro ⟨h1, _⟩
    linarith
  rw [integral_rpow (Or.inr ⟨fun h ↦ hα (by linarith), h0⟩),
    ← Real.rpow_mul hR_pos.le τ (-α + 1),
    show -α + 1 = 1 - α by ring,
    show τ * (1 - α) = (1 - α) * τ by ring]
  ring

private lemma integral_Ico_inter_Ioi_alphaStable_norm_gt_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : 1 < α) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ico (R ^ τ) R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) ∂volume =
      (unitSphereArea d / (α - 1)) * (R ^ ((1 - α) * τ) - R ^ (1 - α)) := by
  rw [integral_Ico_inter_Ioi_alphaStable_norm_ne_one hd (by linarith) hR hτ0 hτ1]
  have hne1 : 1 - α ≠ 0 := by linarith
  have hne2 : α - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]
  ring

private lemma integral_Ico_inter_Ioi_alphaStable_norm_eq_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : α = 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ico (R ^ τ) R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r * r ^ (-(d : ℝ) - α)) ∂volume =
      unitSphereArea d * (1 - τ) * Real.log R := by
  subst hα
  rw [integral_Ico_inter_Ioi_alphaStable_norm_eq hd 1 hR hτ0 hτ1]
  have hR_pos : 0 < R := by linarith
  have hRτ_pos : 0 < R ^ τ := zero_lt_one.trans_le (Real.one_le_rpow hR.le hτ0)
  have hcongr : ∫ r in (R ^ τ)..R, r ^ (-(1 : ℝ)) = ∫ r in (R ^ τ)..R, r⁻¹ :=
    intervalIntegral.integral_congr fun r _ ↦ Real.rpow_neg_one r
  rw [hcongr, integral_inv_of_pos hRτ_pos hR_pos,
    Real.log_div hR_pos.ne' hRτ_pos.ne', Real.log_rpow hR_pos τ]
  ring

/-- Integrability of the first moment $u \mapsto \|u\| \|u\|^{-d - \alpha}$ on the annulus
$\{u \mid R^\tau \le \|u\| < R\}$ for `1 < R` and `0 ≤ τ ≤ 1`. -/
theorem integrableOn_annulus_alphaStable_norm {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α))
      {u | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} volume := by
  have hRτ_nonneg : 0 ≤ R ^ τ := (zero_lt_one.trans_le (Real.one_le_rpow hR.le hτ0)).le
  have hRτ_le : R ^ τ ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hτ1
  let g : ℝ → ℝ := fun r ↦ r * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
    {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} volume
  rw [integrableOn_annulus_comp_norm_iff hd g hRτ_nonneg hRτ_le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hRτ_le]
  exact integrableOn_Ioc_alphaStable_norm hd α hR hτ0 hτ1

/-- Closed-form annulus first moment for `1 < α`, `1 < R`, and `0 ≤ τ ≤ 1`:
$\int_{A(R^\tau, R)} \|u\| \|u\|^{-d - \alpha}\,\mathrm{d}u =
\frac{S(d)}{\alpha - 1}\bigl(R^{(1 - \alpha)\tau} - R^{1 - \alpha}\bigr)$. -/
theorem integral_annulus_alphaStable_norm_gt_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : 1 < α) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R},
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (α - 1)) * (R ^ ((1 - α) * τ) - R ^ (1 - α)) := by
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_comp_norm hd (fun r ↦ r * r ^ (-(d : ℝ) - α)) measurableSet_Ico]
  simpa [smul_eq_mul] using integral_Ico_inter_Ioi_alphaStable_norm_gt_one hd hα hR hτ0 hτ1

/-- Closed-form annulus first moment for `α = 1`, `1 < R`, and `0 ≤ τ ≤ 1`:
$\int_{A(R^\tau, R)} \|u\| \|u\|^{-d - 1}\,\mathrm{d}u = S(d) (1 - \tau) \log R$. -/
theorem integral_annulus_alphaStable_norm_eq_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : α = 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R},
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      unitSphereArea d * (1 - τ) * Real.log R := by
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_comp_norm hd (fun r ↦ r * r ^ (-(d : ℝ) - α)) measurableSet_Ico]
  simpa [smul_eq_mul] using integral_Ico_inter_Ioi_alphaStable_norm_eq_one hd hα hR hτ0 hτ1

/-- Closed-form annulus first moment for `α < 1`, `1 < R`, and `0 ≤ τ ≤ 1`:
$\int_{A(R^\tau, R)} \|u\| \|u\|^{-d - \alpha}\,\mathrm{d}u =
\frac{S(d)}{1 - \alpha}\bigl(R^{1 - \alpha} - R^{(1 - \alpha)\tau}\bigr)$. -/
theorem integral_annulus_alphaStable_norm_lt_one {d : ℕ} (hd : 0 < d)
    {α R τ : ℝ} (hα : α < 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R},
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (1 - α)) * (R ^ (1 - α) - R ^ ((1 - α) * τ)) := by
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_comp_norm hd (fun r ↦ r * r ^ (-(d : ℝ) - α)) measurableSet_Ico]
  simpa [smul_eq_mul] using
    integral_Ico_inter_Ioi_alphaStable_norm_ne_one hd (by linarith) hR hτ0 hτ1

/-- Integrability of the first moment $u \mapsto \|u\| \|u\|^{-d - \alpha}$ on the annulus-cone
intersection $\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem integrableOn_annulus_negCone_alphaStable_norm {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α))
      ({u | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ) volume := by
  let g : ℝ → ℝ := fun r ↦ r * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
    ({u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ) volume
  rw [← preimage_norm_Ico_eq_annulus]
  refine (integrableOn_negCone_comp_norm_iff hd hx hζ0 hζ1 measurableSet_Ico
    (by fun_prop)).mpr ?_
  rw [preimage_norm_Ico_eq_annulus]
  exact integrableOn_annulus_alphaStable_norm hd hR hτ0 hτ1

/-- Normalized annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `1 < α`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem inv_mul_integral_annulus_negCone_alphaStable_norm_gt_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : 1 < α) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
          ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (α - 1)) * (R ^ ((1 - α) * τ) - R ^ (1 - α)) := by
  let g : ℝ → ℝ := fun r ↦ r * r ^ (-(d : ℝ) - α)
  change (negConeVolRatio d ζ)⁻¹ *
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        g ‖u‖ ∂volume =
    (unitSphereArea d / (α - 1)) * (R ^ ((1 - α) * τ) - R ^ (1 - α))
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_negCone_eq_radial hd hx hζ0 hζ1 measurableSet_Ico (by fun_prop)]
  exact integral_Ico_inter_Ioi_alphaStable_norm_gt_one hd hα hR hτ0 hτ1

/-- Normalized annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `α = 1`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem inv_mul_integral_annulus_negCone_alphaStable_norm_eq_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : α = 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
          ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      unitSphereArea d * (1 - τ) * Real.log R := by
  let g : ℝ → ℝ := fun r ↦ r * r ^ (-(d : ℝ) - α)
  change (negConeVolRatio d ζ)⁻¹ *
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        g ‖u‖ ∂volume =
    unitSphereArea d * (1 - τ) * Real.log R
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_negCone_eq_radial hd hx hζ0 hζ1 measurableSet_Ico (by fun_prop)]
  exact integral_Ico_inter_Ioi_alphaStable_norm_eq_one hd hα hR hτ0 hτ1

/-- Normalized annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `α < 1`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem inv_mul_integral_annulus_negCone_alphaStable_norm_lt_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : α < 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
          ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (1 - α)) * (R ^ (1 - α) - R ^ ((1 - α) * τ)) := by
  let g : ℝ → ℝ := fun r ↦ r * r ^ (-(d : ℝ) - α)
  change (negConeVolRatio d ζ)⁻¹ *
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        g ‖u‖ ∂volume =
    (unitSphereArea d / (1 - α)) * (R ^ (1 - α) - R ^ ((1 - α) * τ))
  rw [← preimage_norm_Ico_eq_annulus,
    setIntegral_negCone_eq_radial hd hx hζ0 hζ1 measurableSet_Ico (by fun_prop)]
  exact integral_Ico_inter_Ioi_alphaStable_norm_ne_one hd (by linarith) hR hτ0 hτ1

/-- Annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `1 < α`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem integral_annulus_negCone_alphaStable_norm_gt_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : 1 < α) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      negConeVolRatio d ζ * ((unitSphereArea d / (α - 1)) * (R ^ ((1 - α) * τ) - R ^ (1 - α))) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (negConeVolRatio_pos hd hζ0 hζ1).ne']
  exact inv_mul_integral_annulus_negCone_alphaStable_norm_gt_one hd hx hζ0 hζ1 hα hR hτ0 hτ1

/-- Annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `α = 1`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem integral_annulus_negCone_alphaStable_norm_eq_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : α = 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      negConeVolRatio d ζ * (unitSphereArea d * (1 - τ) * Real.log R) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (negConeVolRatio_pos hd hζ0 hζ1).ne']
  exact inv_mul_integral_annulus_negCone_alphaStable_norm_eq_one hd hx hζ0 hζ1 hα hR hτ0 hτ1

/-- Annulus first-moment integral on
$\{u \mid R^\tau \le \|u\| < R\} \cap \mathrm{negCone}(x, \zeta)$ for `α < 1`, `x ≠ 0`,
`0 ≤ ζ < 1`, `1 < R`, and `0 ≤ τ ≤ 1`. -/
theorem integral_annulus_negCone_alphaStable_norm_lt_one {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {α R τ : ℝ} (hα : α < 1) (hR : 1 < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | R ^ τ ≤ ‖u‖ ∧ ‖u‖ < R} ∩ negCone x ζ,
        ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      negConeVolRatio d ζ * ((unitSphereArea d / (1 - α)) * (R ^ (1 - α) - R ^ ((1 - α) * τ))) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (negConeVolRatio_pos hd hζ0 hζ1).ne']
  exact inv_mul_integral_annulus_negCone_alphaStable_norm_lt_one hd hx hζ0 hζ1 hα hR hτ0 hτ1

/-! ### Large-Jump $p$-Moment Integral -/

private lemma integrableOn_Ioi_alphaStable_rpow_iff {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ (unitSphereArea d * r ^ (d - 1)) * (r ^ p * r ^ (-(d : ℝ) - α)))
      (Set.Ioi R) volume ↔ p < α := by
  have hcongr :
      IntegrableOn (fun r : ℝ ↦ (unitSphereArea d * r ^ (d - 1)) * (r ^ p * r ^ (-(d : ℝ) - α)))
        (Set.Ioi R) volume ↔
        IntegrableOn (fun r : ℝ ↦ unitSphereArea d * r ^ (p - α - 1)) (Set.Ioi R) volume :=
    integrableOn_congr_fun (fun r hr ↦ rpow_radial_prod hd (hR.trans hr) p α) measurableSet_Ioi
  have hS : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
  have hmul : IntegrableOn (fun r : ℝ ↦ unitSphereArea d * r ^ (p - α - 1)) (Set.Ioi R) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (p - α - 1)) (Set.Ioi R) volume := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul (unitSphereArea d)⟩
    exact IntegrableOn.congr_fun (h.const_mul (unitSphereArea d)⁻¹)
      (fun r _ ↦ by simp [← mul_assoc, inv_mul_cancel₀ hS]) measurableSet_Ioi
  rw [hcongr, hmul, integrableOn_Ioi_rpow_iff hR]
  constructor <;> intro h <;> linarith

private lemma integral_Ici_inter_Ioi_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    ∫ r in Set.Ici R ∩ Set.Ioi (0 : ℝ),
        (unitSphereArea d * r ^ (d - 1)) * (r ^ p * r ^ (-(d : ℝ) - α)) ∂volume =
      (unitSphereArea d / (α - p)) * R ^ (p - α) := by
  have hinter : Set.Ici R ∩ Set.Ioi (0 : ℝ) = Set.Ici R :=
    Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hR)
  rw [hinter, integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ r in Set.Ioi R,
      (unitSphereArea d * r ^ (d - 1)) * (r ^ p * r ^ (-(d : ℝ) - α)) ∂volume =
      ∫ r in Set.Ioi R, unitSphereArea d * r ^ (p - α - 1) ∂volume :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ rpow_radial_prod hd (hR.trans hr) p α
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : p - α - 1 < -1) hR]
  have hexp : p - α - 1 + 1 = p - α := by ring
  have hne1 : p - α ≠ 0 := by linarith
  have hne2 : α - p ≠ 0 := by linarith
  rw [hexp]
  field_simp [hne1, hne2]
  ring

/-- Sharp integrability equivalence for the large-jump $p$-moment
$u \mapsto \|u\|^p \|u\|^{-d - \alpha}$ on `(Metric.ball 0 R)ᶜ` (`0 < R`): integrable iff
`p < α`. -/
theorem integrableOn_complBall_alphaStable_rpow_iff {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 R)ᶜ volume ↔ p < α := by
  let g : ℝ → ℝ := fun r ↦ r ^ p * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖) (Metric.ball 0 R)ᶜ volume ↔ p < α
  rw [integrableOn_complBall_comp_norm_iff hd g hR]
  simpa [smul_eq_mul] using integrableOn_Ioi_alphaStable_rpow_iff hd hR

/-- Integrability of the large-jump $p$-moment $u \mapsto \|u\|^p \|u\|^{-d - \alpha}$ on
`(Metric.ball 0 R)ᶜ` when `p < α` and `0 < R`. -/
theorem integrableOn_complBall_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 R)ᶜ volume :=
  (integrableOn_complBall_alphaStable_rpow_iff hd hR).mpr hpα

/-- Non-integrability of the large-jump $p$-moment $u \mapsto \|u\|^p \|u\|^{-d - \alpha}$ on
`(Metric.ball 0 R)ᶜ` when `α ≤ p` and `0 < R`. -/
theorem not_integrableOn_complBall_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hαp : α ≤ p) (hR : 0 < R) :
    ¬ IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 R)ᶜ volume :=
  fun h ↦ not_lt.mpr hαp ((integrableOn_complBall_alphaStable_rpow_iff hd hR).mp h)

/-- Closed-form large-jump $p$-moment integral on `(Metric.ball 0 R)ᶜ` for `p < α` and `0 < R`:
$\int_{B(0, R)^c} \|u\|^p \|u\|^{-d - \alpha}\,\mathrm{d}u =
\frac{S(d)}{\alpha - p} R^{p - \alpha}$. -/
theorem integral_complBall_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (α - p)) * R ^ (p - α) := by
  rw [← preimage_norm_Ici_eq_complBall,
    setIntegral_comp_norm hd (fun r ↦ r ^ p * r ^ (-(d : ℝ) - α)) measurableSet_Ici]
  simpa [smul_eq_mul] using integral_Ici_inter_Ioi_alphaStable_rpow hd hpα hR

/-- Sharp integrability equivalence for the large-jump $p$-moment on
`(Metric.ball 0 R)ᶜ ∩ negCone x ζ` (`x ≠ 0`, `0 ≤ ζ < 1`, `0 < R`): integrable iff `p < α`. -/
theorem integrableOn_complBall_negCone_alphaStable_rpow_iff {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {p α R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      ((Metric.ball 0 R)ᶜ ∩ negCone x ζ) volume ↔ p < α := by
  let g : ℝ → ℝ := fun r ↦ r ^ p * r ^ (-(d : ℝ) - α)
  change IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
      ((Metric.ball 0 R)ᶜ ∩ negCone x ζ) volume ↔ p < α
  rw [← preimage_norm_Ici_eq_complBall,
    integrableOn_negCone_comp_norm_iff hd hx hζ0 hζ1 measurableSet_Ici (by fun_prop),
    preimage_norm_Ici_eq_complBall]
  exact integrableOn_complBall_alphaStable_rpow_iff hd hR

/-- Integrability of the large-jump $p$-moment on `(Metric.ball 0 R)ᶜ ∩ negCone x ζ` when
`p < α`, `x ≠ 0`, `0 ≤ ζ < 1`, and `0 < R`. -/
theorem integrableOn_complBall_negCone_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      ((Metric.ball 0 R)ᶜ ∩ negCone x ζ) volume :=
  (integrableOn_complBall_negCone_alphaStable_rpow_iff hd hx hζ0 hζ1 hR).mpr hpα

/-- Non-integrability of the large-jump $p$-moment on `(Metric.ball 0 R)ᶜ ∩ negCone x ζ` when
`α ≤ p`, `x ≠ 0`, `0 ≤ ζ < 1`, and `0 < R`. -/
theorem not_integrableOn_complBall_negCone_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {p α R : ℝ} (hαp : α ≤ p) (hR : 0 < R) :
    ¬ IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α))
      ((Metric.ball 0 R)ᶜ ∩ negCone x ζ) volume :=
  fun h ↦ not_lt.mpr hαp
    ((integrableOn_complBall_negCone_alphaStable_rpow_iff hd hx hζ0 hζ1 hR).mp h)

/-- Normalized large-jump $p$-moment integral on `(Metric.ball 0 R)ᶜ ∩ negCone x ζ` for `p < α`,
`x ≠ 0`, `0 ≤ ζ < 1`, and `0 < R`. -/
theorem inv_mul_integral_complBall_negCone_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ∩ negCone x ζ,
          ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      (unitSphereArea d / (α - p)) * R ^ (p - α) := by
  let g : ℝ → ℝ := fun r ↦ r ^ p * r ^ (-(d : ℝ) - α)
  change (negConeVolRatio d ζ)⁻¹ *
      ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ∩ negCone x ζ, g ‖u‖ ∂volume =
    (unitSphereArea d / (α - p)) * R ^ (p - α)
  rw [← preimage_norm_Ici_eq_complBall,
    setIntegral_negCone_eq_radial hd hx hζ0 hζ1 measurableSet_Ici (by fun_prop)]
  exact integral_Ici_inter_Ioi_alphaStable_rpow hd hpα hR

/-- Large-jump $p$-moment integral on `(Metric.ball 0 R)ᶜ ∩ negCone x ζ` for `p < α`, `x ≠ 0`,
`0 ≤ ζ < 1`, and `0 < R`. -/
theorem integral_complBall_negCone_alphaStable_rpow {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {p α R : ℝ} (hpα : p < α) (hR : 0 < R) :
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ∩ negCone x ζ,
        ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume =
      negConeVolRatio d ζ * ((unitSphereArea d / (α - p)) * R ^ (p - α)) := by
  rw [← inv_mul_eq_iff_eq_mul₀ (negConeVolRatio_pos hd hζ0 hζ1).ne']
  exact inv_mul_integral_complBall_negCone_alphaStable_rpow hd hx hζ0 hζ1 hpα hR

/-! ### Quadratic Parameter Equivalence -/

/-- Equivalence between the quadratic Lyapunov parameter condition
$p^2(1 - 2\zeta) - p\alpha(1 - 2\zeta) - 2(1 - \alpha) > 0$ and the joint moment-drift condition
$p < \alpha \wedge p(\zeta - 1/2) - \frac{1 - \alpha}{\alpha - p} > 0$ for
$0 < p$, $\alpha < 1$, and $1/2 \le \zeta$. -/
theorem alphaStable_quad_pos_iff {p α ζ : ℝ}
    (hp0 : 0 < p) (hα1 : α < 1) (hζ0 : 1 / 2 ≤ ζ) :
    0 < p ^ 2 * (1 - 2 * ζ) - p * α * (1 - 2 * ζ) - 2 * (1 - α) ↔
      p < α ∧ 0 < p * (ζ - 1 / 2) - (1 - α) / (α - p) := by
  have hid : p < α →
      p ^ 2 * (1 - 2 * ζ) - p * α * (1 - 2 * ζ) - 2 * (1 - α) =
        2 * (α - p) * (p * (ζ - 1 / 2) - (1 - α) / (α - p)) := by
    intro hpα
    have hne : α - p ≠ 0 := sub_ne_zero.mpr hpα.ne'
    field_simp
    ring
  constructor
  · intro hquad
    have hpα : p < α := by
      by_contra! hle
      have h1 : 0 ≤ p - α := sub_nonneg.mpr hle
      have h2 : 0 ≤ 2 * ζ - 1 := by linarith
      have hprod : 0 ≤ p * (p - α) * (2 * ζ - 1) := mul_nonneg (mul_nonneg hp0.le h1) h2
      have hrew : p ^ 2 * (1 - 2 * ζ) - p * α * (1 - 2 * ζ) - 2 * (1 - α) =
          - (p * (p - α) * (2 * ζ - 1)) - 2 * (1 - α) := by ring
      linarith
    refine ⟨hpα, ?_⟩
    rw [hid hpα] at hquad
    exact pos_of_mul_pos_right hquad (by linarith)
  · rintro ⟨hpα, hpos⟩
    rw [hid hpα]
    exact mul_pos (by linarith) hpos

end Papers.arxiv_2509_19177
