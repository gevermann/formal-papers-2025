module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gert Heckman, "Exercises on the Kepler
   ellipses through a fixed point in space, after Otto Laporte", arXiv:2502.21222 (v1,
   2025-02-28), https://arxiv.org/abs/2502.21222v1. Copyright (c) 2025 Gert Heckman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CircleProjection
public import Mathlib.Geometry.Euclidean.Projection
public import Papers.arxiv_2502_21222.ConservationLaws

import Mathlib.Analysis.Calculus.MeanValue

/-!
# A Geometric Focus-Focus Proof via the Fall Circle, Tangent Reflection, and Lenz Vector

This module formalizes the geometric focus-focus derivation of Kepler's ellipse law and orbital
parameters in Section 3 ("A geometric focus-focus proof", lines 188–306) of Gert Heckman,
*Exercises on the Kepler ellipses through a fixed point in space, after Otto Laporte*
(`arXiv:2502.21222v1`), working directly on `EuclideanSpace ℝ (Fin 3)`.

Given negative Kepler energy $H = p^2 / (2\mu) - k / r < 0$, the particle is confined to the disk
bounded by the *fall circle* $\mathcal{C}$ of center $\mathbf{0}$ and radius $-k / H > 0$, with
equality $r = -k / H$ if and only if $\mathbf{p} = \mathbf{0}$; trajectories starting from rest on
$\mathcal{C}$ maintain constant unit radial direction and fall straight toward the origin.
Projecting the position $\mathbf{r}$ radially onto $\mathcal{C}$ produces
$\mathbf{s} = -k\mathbf{r} / (rH)$ (`Dynamics.fallCircleProj`), and reflecting $\mathbf{s}$
orthogonally across the instantaneous tangent line $\mathcal{L} = \mathbf{r} + \mathbb{R}\mathbf{p}$
(`Dynamics.orbitTangentLine`) defines the second focus $\mathbf{t}$ (`Dynamics.reflectedFocus`).

Using the normal vector $\mathbf{n} = \mathbf{p} \times \mathbf{L}$ (`Dynamics.orbitNormalVec`) to
$\mathcal{L}$ inside the orbital plane $\mathbf{L}^\perp$, we prove Heckman's identity
$\mathbf{t} = \mathbf{K} / (\mu H)$ where
$\mathbf{K} = \mathbf{p} \times \mathbf{L} - k\mu\mathbf{r}/r$ (`Dynamics.lenzVec`, bridged to
`TauCeti.rungeLenz`), establish conservation of $\mathbf{K}$ and $\mathbf{t}$ along solutions of
the Kepler problem, deduce the constant focal distance sum
$\lvert\mathbf{t} - \mathbf{r}\rvert + \lvert\mathbf{r}\rvert = -k / H = 2a$, and derive the
Lenz norm-squared formula and ellipse semi-axes and eccentricity identities
($a^2 = b^2 + c^2$, $4b^2 = -2L^2 / (\mu H)$, $e = c / a = K / (k\mu) \in [0, 1]$).

## Main declarations

* `Dynamics.keplerEnergy_ge_neg_div_norm`, `Dynamics.gravCoupling_pos_of_keplerEnergy_neg`,
  `Dynamics.norm_le_neg_div_keplerEnergy`, `Dynamics.norm_eq_neg_div_keplerEnergy_iff`,
  `Dynamics.norm_lt_neg_div_keplerEnergy_of_ne_zero`: fall-circle confinement $r \le -k / H$ for
  negative-energy states and equality characterization $\mathbf{p} = \mathbf{0}$.
* `Dynamics.hasDerivAt_unitRadial`, `Dynamics.radial_unit_conserved_of_deriv_eq_zero`,
  `Dynamics.eq_smul_init_of_deriv_eq_zero`, `Dynamics.norm_le_init_of_deriv_eq_zero`: collinear
  radial fall toward the origin for Kepler solutions starting from standstill.
* `Dynamics.fallCircleProj`, `Dynamics.fallCircleProj_eq_sphereRadialProj`,
  `Dynamics.fallCircleProj_mem_sphere`, `Dynamics.norm_fallCircleProj_sub_self`,
  `Dynamics.norm_fallCircleProj_sub_add_norm`: radial projection $\mathbf{s} = -k\mathbf{r}/(rH)$
  onto the fall circle $\mathcal{C}$ and radial distance decomposition.
* `Dynamics.orbitTangentLine`, `Dynamics.orbitNormalVec`, `Dynamics.reflectedFocus`,
  `Dynamics.two_mul_inner_sub_fallCircleProj_orbitNormalVec`,
  `Dynamics.reflectedFocus_eq_sub_two_inner_orbitNormalVec`: instantaneous tangent line
  $\mathcal{L}$, normal $\mathbf{n} = \mathbf{p} \times \mathbf{L}$, orthogonal reflection
  $\mathbf{t}$ of $\mathbf{s}$ in $\mathcal{L}$, and normal-projection formula.
* `Dynamics.lenzVec`, `Dynamics.lenzVec_eq_rungeLenz`, `Dynamics.reflectedFocus_eq_lenzVec_div`,
  `Dynamics.reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero`,
  `Dynamics.hasDerivAt_lenzVec_zero`, `Dynamics.lenzVec_conserved`,
  `Dynamics.reflectedFocus_conserved`: Lenz vector $\mathbf{K}$, identification
  $\mathbf{t} = \mathbf{K} / (\mu H)$, and conservation of $\mathbf{K}$ and $\mathbf{t}$.
* `Dynamics.norm_reflectedFocus_sub_eq_norm_fallCircleProj_sub`,
  `Dynamics.norm_reflectedFocus_sub_self`, `Dynamics.norm_reflectedFocus_sub_add_norm`,
  `Dynamics.norm_sub_reflectedFocus_init_add_norm_eq`, `Dynamics.norm_lenzVec_div_sub_self`:
  focus-focus distance sum $\lvert\mathbf{t} - \mathbf{r}\rvert + \lvert\mathbf{r}\rvert = -k / H$.
* `Dynamics.norm_lenzVec_sq`, `Dynamics.keplerSemiMajorAxis`, `Dynamics.keplerFocalHalfDist`,
  `Dynamics.keplerSemiMinorAxis`, `Dynamics.keplerEccentricity`,
  `Dynamics.keplerSemiMajorAxis_sq_eq_add_sq`, `Dynamics.keplerEccentricity_eq_div`,
  `Dynamics.keplerEccentricity_lt_one_iff`: Lenz squared length $K^2 = 2\mu H L^2 + k^2\mu^2$ and
  orbital semi-axes and eccentricity relations.

## Source correspondence

* Section 3 (, lines 188–306 of `arXiv:2502.21222v1`):
  * Lines 191–200, 294–306 (foci distance $2c$, major axis $2a$, minor axis $2b > 0$ with
    $a^2 = b^2 + c^2$, eccentricity $0 \le e = c / a = K / (k\mu) \le 1$, Lenz squared length
    $\mathbf{K}\cdot\mathbf{K} = 2\mu H L^2 + k^2\mu^2$, and $4b^2 = -2L^2 / (\mu H)$):
    `Dynamics.norm_lenzVec_sq`, `Dynamics.inner_lenzVec_self`, `Dynamics.keplerSemiMajorAxis`,
    `Dynamics.keplerFocalHalfDist`, `Dynamics.keplerSemiMinorAxis`, `Dynamics.keplerEccentricity`,
    `Dynamics.two_mul_keplerSemiMajorAxis`, `Dynamics.keplerSemiMajorAxis_pos`,
    `Dynamics.two_mul_keplerFocalHalfDist_eq_norm_reflectedFocus`,
    `Dynamics.four_mul_keplerFocalHalfDist_sq`, `Dynamics.keplerSemiMinorAxis_pos`,
    `Dynamics.four_mul_keplerSemiMinorAxis_sq`, `Dynamics.keplerSemiMajorAxis_sq_eq_add_sq`,
    `Dynamics.keplerEccentricity_eq_div`, `Dynamics.keplerEccentricity_nonneg`,
    `Dynamics.keplerEccentricity_le_one`, `Dynamics.keplerEccentricity_lt_one_iff`,
    `Dynamics.keplerEccentricity_eq_one_iff`, `Dynamics.keplerEccentricity_eq_zero_iff`.
  * Lines 201–216 (energy bound $H \ge -k / r$, fall-circle confinement $r \le -k / H$ with
    equality iff $\mathbf{p} = \mathbf{0}$, collinear radial fall from standstill on $\mathcal{C}$,
    and radial projection $\mathbf{s} = -k\mathbf{r} / (rH)$):
    `Dynamics.keplerEnergy_ge_neg_div_norm`, `Dynamics.gravCoupling_pos_of_keplerEnergy_neg`,
    `Dynamics.neg_div_keplerEnergy_pos`, `Dynamics.norm_le_neg_div_keplerEnergy`,
    `Dynamics.norm_eq_neg_div_keplerEnergy_iff`, `Dynamics.norm_lt_neg_div_keplerEnergy_of_ne_zero`,
    `Dynamics.norm_lt_neg_div_keplerEnergy_of_angularMomentumVec_ne_zero`,
    `Dynamics.radial_unit_conserved_of_deriv_eq_zero`, `Dynamics.eq_smul_init_of_deriv_eq_zero`,
    `Dynamics.norm_le_init_of_deriv_eq_zero`, `Dynamics.fallCircleProj`,
    `Dynamics.fallCircleProj_eq_sphereRadialProj`, `Dynamics.norm_fallCircleProj`,
    `Dynamics.fallCircleProj_mem_sphere`, `Dynamics.mem_orbitalPlane_fallCircleProj`.
  * Lines 217–258 (: tangent line $\mathcal{L}$, orthogonal reflection
    $\mathbf{t}$ of $\mathbf{s}$ in $\mathcal{L}$, normal
    $\mathbf{n} = \mathbf{p} \times \mathbf{L}$, identity $\mathbf{t} = \mathbf{K} / (\mu H)$,
    and conservation of $\mathbf{K}$ and $\mathbf{t}$):
    `Dynamics.orbitTangentLine`, `Dynamics.orbitNormalVec`, `Dynamics.reflectedFocus`,
    `Dynamics.mem_orbitalPlane_reflectedFocus`,
    `Dynamics.two_mul_inner_sub_fallCircleProj_orbitNormalVec`,
    `Dynamics.reflectedFocus_eq_sub_two_inner_orbitNormalVec`, `Dynamics.lenzVec`,
    `Dynamics.lenzVec_eq_rungeLenz`, `Dynamics.reflectedFocus_eq_lenzVec_div`,
    `Dynamics.reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero`,
    `Dynamics.hasDerivAt_lenzVec_zero`, `Dynamics.lenzVec_conserved`,
    `Dynamics.reflectedFocus_conserved`.
  * Lines 260–272 (: isometric reflection identity
    $\lvert\mathbf{t} - \mathbf{r}\rvert + \lvert\mathbf{r}\rvert =
    \lvert\mathbf{s} - \mathbf{r}\rvert + \lvert\mathbf{r}\rvert = -k / H$):
    `Dynamics.norm_fallCircleProj_sub_self`, `Dynamics.norm_fallCircleProj_sub_add_norm`,
    `Dynamics.norm_reflectedFocus_sub_eq_norm_fallCircleProj_sub`,
    `Dynamics.norm_reflectedFocus_sub_self`, `Dynamics.norm_reflectedFocus_sub_add_norm`,
    `Dynamics.norm_sub_reflectedFocus_init_add_norm_eq`, `Dynamics.norm_lenzVec_div_sub_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open scoped InnerProductSpace

namespace Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ∀ s ∈ I, HasDerivAt g 0 s) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  have hbound := (Real.convex_iff_isPreconnected.2 hI).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hg s hs).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hbound))

/-! ### Fall-circle confinement, standstill radial fall, and radial projection -/

/-- For nonnegative reduced mass `0 ≤ μ`, the Kepler energy `‖p‖ ^ 2 / (2 * μ) - k / ‖r‖` is
bounded below by the gravitational potential `-k / ‖r‖`. -/
theorem keplerEnergy_ge_neg_div_norm {μ : ℝ} (hμ : 0 ≤ μ) (k : ℝ) (r p : ℝ³) :
    -k / ‖r‖ ≤ keplerEnergy μ k r p := by
  rw [keplerEnergy_apply, neg_div]
  have hkin : 0 ≤ ‖p‖ ^ 2 / (2 * μ) := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hμ)
  linarith

/-- Any collision-free state `r ≠ 0` with nonnegative reduced mass `0 ≤ μ` and strictly negative
Kepler energy `keplerEnergy μ k r p < 0` forces an attractive coupling constant `0 < k`. -/
theorem gravCoupling_pos_of_keplerEnergy_neg {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) : 0 < k := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hlt : -k / ‖r‖ < 0 := (keplerEnergy_ge_neg_div_norm hμ k r p).trans_lt hH
  have hk_div : 0 < k / ‖r‖ := by rwa [neg_div, neg_lt_zero] at hlt
  exact (div_pos_iff_of_pos_right hr_pos).mp hk_div

/-- For `0 ≤ μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the fall-circle radius
`-k / keplerEnergy μ k r p` is strictly positive. -/
theorem neg_div_keplerEnergy_pos {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) : 0 < -k / keplerEnergy μ k r p := by
  rw [neg_div, neg_pos]
  exact div_neg_of_pos_of_neg (gravCoupling_pos_of_keplerEnergy_neg hμ hr hH) hH

/-- **Fall-circle confinement.** For `0 ≤ μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the radial
distance satisfies `‖r‖ ≤ -k / keplerEnergy μ k r p`. -/
theorem norm_le_neg_div_keplerEnergy {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) : ‖r‖ ≤ -k / keplerEnergy μ k r p := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hmul : -k ≤ keplerEnergy μ k r p * ‖r‖ :=
    (div_le_iff₀ hr_pos).mp (keplerEnergy_ge_neg_div_norm hμ k r p)
  rw [← neg_div_neg_eq, neg_neg, le_div_iff₀ (neg_pos.mpr hH)]
  linarith

/-- For `0 < μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the particle lies on the fall circle of
radius `-k / keplerEnergy μ k r p` if and only if its momentum vanishes (`p = 0`). -/
theorem norm_eq_neg_div_keplerEnergy_iff {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    ‖r‖ = -k / keplerEnergy μ k r p ↔ p = 0 := by
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hk_ne : k ≠ 0 := (gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH).ne'
  constructor
  · intro heq
    have hmul : ‖r‖ * keplerEnergy μ k r p = -k := (eq_div_iff hH.ne).mp heq
    rw [keplerEnergy_apply, mul_sub, mul_div_cancel₀ _ hr_ne] at hmul
    have hkin : ‖r‖ * (‖p‖ ^ 2 / (2 * μ)) = 0 := by linarith
    have hp_div : ‖p‖ ^ 2 / (2 * μ) = 0 := (mul_eq_zero.mp hkin).resolve_left hr_ne
    have hp_sq : ‖p‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hp_div).resolve_right (mul_pos zero_lt_two hμ).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp_sq)
  · rintro rfl
    rw [keplerEnergy_apply, norm_zero]
    field_simp [hr_ne, hk_ne]
    ring

/-- For `0 < μ`, `r ≠ 0`, `p ≠ 0`, and `keplerEnergy μ k r p < 0`, the position lies strictly
inside the fall circle: `‖r‖ < -k / keplerEnergy μ k r p`. -/
theorem norm_lt_neg_div_keplerEnergy_of_ne_zero {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hr : r ≠ 0) (hp : p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    ‖r‖ < -k / keplerEnergy μ k r p :=
  lt_of_le_of_ne (norm_le_neg_div_keplerEnergy hμ.le hr hH)
    (mt (norm_eq_neg_div_keplerEnergy_iff hμ hr hH).mp hp)

/-- Any state with `0 < μ`, non-collinear angular momentum `angularMomentumVec r p ≠ 0`, and
`keplerEnergy μ k r p < 0` lies strictly inside the fall circle. -/
theorem norm_lt_neg_div_keplerEnergy_of_angularMomentumVec_ne_zero {μ k : ℝ} {r p : ℝ³}
    (hμ : 0 < μ) (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    ‖r‖ < -k / keplerEnergy μ k r p := by
  rw [angularMomentumVec_apply] at hL
  exact norm_lt_neg_div_keplerEnergy_of_ne_zero hμ
    (EuclideanSpace.cross3_ne_zero_left_ne_zero hL)
    (EuclideanSpace.cross3_ne_zero_right_ne_zero hL) hH

/-- Time derivative of the unit radial direction `s ↦ (1 / ‖r s‖) • r s` away from the origin:
its derivative at `t` equals `(1 / ‖r t‖ ^ 3) • ((r t × r') × r t)`. -/
theorem hasDerivAt_unitRadial {r : ℝ → ℝ³} {r' : ℝ³} {t : ℝ}
    (hr0 : r t ≠ 0) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s ↦ (1 / ‖r s‖) • r s)
      ((1 / ‖r t‖ ^ 3) • EuclideanSpace.cross3 (EuclideanSpace.cross3 (r t) r') (r t)) t := by
  have hr_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
  have hnorm : HasDerivAt (fun s ↦ ‖r s‖) ((1 / ‖r t‖) * ⟪r t, r'⟫_ℝ) t := by
    simpa [Function.comp_def, real_inner_smul_left] using
      (EuclideanGeometry.hasFDerivAt_norm_of_ne_zero hr0).comp_hasDerivAt t hr
  have hinv' : HasDerivAt (fun s ↦ (‖r s‖)⁻¹) (-⟪r t, r'⟫_ℝ / ‖r t‖ ^ 3) t := by
    refine ((hasDerivAt_inv hr_ne).comp t hnorm).congr_deriv ?_
    field_simp [hr_ne]
  have hinv : HasDerivAt (fun s ↦ 1 / ‖r s‖) (-⟪r t, r'⟫_ℝ / ‖r t‖ ^ 3) t :=
    hinv'.congr_of_eventuallyEq (.of_forall fun s ↦ one_div ‖r s‖)
  refine (hinv.smul hr).congr_deriv ?_
  rw [EuclideanSpace.cross3_cross3_left, real_inner_self_eq_norm_sq, real_inner_comm r' (r t)]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr_ne]
  ring

/-- Along any Kepler solution on a preconnected time set `I`, if the velocity vanishes at `t₀ ∈ I`,
then the angular momentum vector vanishes at all `t ∈ I`. -/
theorem angularMomentumVec_eq_zero_of_deriv_eq_zero {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv₀ : deriv r t₀ = 0) :
    angularMomentumVec (r t) (momentumVec μ (deriv r t)) = 0 := by
  rw [angularMomentumVec_conserved hI h.isNewtonSolution_centralForceField ht₀ ht, hv₀,
    momentumVec_apply, smul_zero, angularMomentumVec_apply, EuclideanSpace.cross3_zero_right]

/-- Along any Kepler solution with `0 < μ` on a preconnected time set `I`, if `deriv r t₀ = 0`,
then `r t × deriv r t = 0` for all `t ∈ I`. -/
theorem cross3_deriv_eq_zero_of_deriv_eq_zero {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv₀ : deriv r t₀ = 0) :
    EuclideanSpace.cross3 (r t) (deriv r t) = 0 := by
  have hL := angularMomentumVec_eq_zero_of_deriv_eq_zero hI h ht₀ ht hv₀
  rw [angularMomentumVec_apply, momentumVec_apply, EuclideanSpace.cross3_smul_right] at hL
  exact (smul_eq_zero.mp hL).resolve_left hμ.ne'

/-- **Radial direction conservation from standstill.** Along any Kepler solution with `0 < μ` on a
preconnected time set `I`, if `deriv r t₀ = 0` at `t₀ ∈ I`, then the unit radial vector
`(1 / ‖r t‖) • r t` is constant across all `t ∈ I`. -/
theorem radial_unit_conserved_of_deriv_eq_zero {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv₀ : deriv r t₀ = 0) :
    (1 / ‖r t‖) • r t = (1 / ‖r t₀‖) • r t₀ := by
  refine eq_of_hasDerivAt_zero (g := fun s ↦ (1 / ‖r s‖) • r s) hI (fun s hs ↦ ?_) ht₀ ht
  have hd := hasDerivAt_unitRadial (h.isNewtonSolution.ne_zero hs)
    (h.isNewtonSolution.differentiableAt hs).hasDerivAt
  rwa [cross3_deriv_eq_zero_of_deriv_eq_zero hμ hI h ht₀ hs hv₀,
    EuclideanSpace.cross3_zero_left, smul_zero] at hd

/-- **Collinear radial fall from standstill.** Along any Kepler solution with `0 < μ` on a
preconnected time set `I`, if `deriv r t₀ = 0`, then `r t = (‖r t‖ / ‖r t₀‖) • r t₀` for every
`t ∈ I`. -/
theorem eq_smul_init_of_deriv_eq_zero {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv₀ : deriv r t₀ = 0) :
    r t = (‖r t‖ / ‖r t₀‖) • r t₀ := by
  have hunit := congrArg (fun v : ℝ³ ↦ ‖r t‖ • v)
    (radial_unit_conserved_of_deriv_eq_zero hμ hI h ht₀ ht hv₀)
  have hrt : ‖r t‖ ≠ 0 := h.isNewtonSolution.norm_ne_zero ht
  rw [smul_smul, smul_smul, mul_one_div_cancel hrt, one_smul, ← div_eq_mul_one_div] at hunit
  exact hunit

/-- Along a negative-energy Kepler solution with `0 < μ` on a preconnected time set `I` starting
from rest (`deriv r t₀ = 0`) at `r t₀` on the fall circle, the radial distance satisfies
`0 < ‖r t‖ ≤ ‖r t₀‖` at every `t ∈ I`. -/
theorem norm_le_init_of_deriv_eq_zero {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hv₀ : deriv r t₀ = 0)
    (hH₀ : keplerEnergy μ k (r t₀) 0 < 0) :
    0 < ‖r t‖ ∧ ‖r t‖ ≤ ‖r t₀‖ := by
  refine ⟨h.isNewtonSolution.norm_pos ht, ?_⟩
  have hp₀ : momentumVec μ (deriv r t₀) = 0 := by rw [hv₀, momentumVec_apply, smul_zero]
  have hH_eq : keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) = keplerEnergy μ k (r t₀) 0 := by
    rw [keplerEnergy_conserved hμ.ne' hI h ht₀ ht, hp₀]
  have hHt : keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) < 0 := hH_eq.trans_lt hH₀
  have hrt₀_eq : ‖r t₀‖ = -k / keplerEnergy μ k (r t₀) 0 :=
    (norm_eq_neg_div_keplerEnergy_iff hμ (h.isNewtonSolution.ne_zero ht₀) hH₀).mpr rfl
  calc
    ‖r t‖ ≤ -k / keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) :=
      norm_le_neg_div_keplerEnergy hμ.le (h.isNewtonSolution.ne_zero ht) hHt
    _ = -k / keplerEnergy μ k (r t₀) 0 := by rw [hH_eq]
    _ = ‖r t₀‖ := hrt₀_eq.symm

/-- Radial projection `s = (-k / (‖r‖ * H)) • r` of position `r` from the origin onto the fall
circle of radius `-k / H`. -/
noncomputable def fallCircleProj (k H : ℝ) (r : ℝ³) : ℝ³ := (-k / (‖r‖ * H)) • r

theorem fallCircleProj_def (k H : ℝ) (r : ℝ³) :
    fallCircleProj k H r = (-k / (‖r‖ * H)) • r := rfl

@[simp, grind =]
theorem fallCircleProj_apply (k H : ℝ) (r : ℝ³) :
    fallCircleProj k H r = (-k / (‖r‖ * H)) • r := rfl

/-- `Dynamics.fallCircleProj` agrees with `EuclideanGeometry.sphereRadialProj 0 (-k / H) r`. -/
theorem fallCircleProj_eq_sphereRadialProj (k H : ℝ) (r : ℝ³) :
    fallCircleProj k H r = EuclideanGeometry.sphereRadialProj 0 (-k / H) r := by
  rw [fallCircleProj_apply, EuclideanGeometry.sphereRadialProj_def, zero_add, sub_zero,
    div_div, mul_comm H ‖r‖]

/-- For `r ≠ 0` and `0 ≤ -k / H`, `fallCircleProj k H r` has norm `-k / H`. -/
theorem norm_fallCircleProj {k H : ℝ} {r : ℝ³} (hr : r ≠ 0) (hrad : 0 ≤ -k / H) :
    ‖fallCircleProj k H r‖ = -k / H := by
  rw [fallCircleProj_eq_sphereRadialProj, ← dist_zero_right]
  exact EuclideanGeometry.dist_sphereRadialProj_center hrad hr

/-- For `r ≠ 0` and `0 ≤ -k / H`, `fallCircleProj k H r` lies on `Metric.sphere 0 (-k / H)`. -/
theorem fallCircleProj_mem_sphere {k H : ℝ} {r : ℝ³} (hr : r ≠ 0) (hrad : 0 ≤ -k / H) :
    fallCircleProj k H r ∈ Metric.sphere (0 : ℝ³) (-k / H) := by
  rw [fallCircleProj_eq_sphereRadialProj]
  exact EuclideanGeometry.sphereRadialProj_mem_sphere hrad hr

/-- The radial projection `fallCircleProj k H r` lies in `orbitalPlane (angularMomentumVec r p)`. -/
theorem mem_orbitalPlane_fallCircleProj (k H : ℝ) (r p : ℝ³) :
    fallCircleProj k H r ∈ orbitalPlane (angularMomentumVec r p) := by
  rw [fallCircleProj_apply, mem_orbitalPlane_iff, angularMomentumVec_apply, real_inner_smul_right,
    EuclideanSpace.inner_cross3_left_self, mul_zero]

/-- For `r ≠ 0` inside the fall circle (`‖r‖ ≤ -k / H`), the distance from `fallCircleProj k H r`
to `r` equals `-k / H - ‖r‖`. -/
theorem norm_fallCircleProj_sub_self {k H : ℝ} {r : ℝ³} (hr : r ≠ 0) (hle : ‖r‖ ≤ -k / H) :
    ‖fallCircleProj k H r - r‖ = -k / H - ‖r‖ := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have h1 : 1 ≤ (-k / H) / ‖r‖ := (one_le_div hr_pos).mpr hle
  have hdiff : fallCircleProj k H r - r = ((-k / H) / ‖r‖ - 1) • r := by
    rw [fallCircleProj_apply, sub_smul, one_smul, div_div, mul_comm H ‖r‖]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1), sub_mul, one_mul,
    div_mul_cancel₀ _ hr_pos.ne']

/-- For `r ≠ 0` and `‖r‖ ≤ -k / H`, `‖fallCircleProj k H r - r‖ + ‖r‖ = -k / H`. -/
theorem norm_fallCircleProj_sub_add_norm {k H : ℝ} {r : ℝ³} (hr : r ≠ 0) (hle : ‖r‖ ≤ -k / H) :
    ‖fallCircleProj k H r - r‖ + ‖r‖ = -k / H := by
  rw [norm_fallCircleProj_sub_self hr hle, sub_add_cancel]

/-! ### Orbit tangent line, normal vector, reflected focus, and Lenz vector -/

/-- The instantaneous affine tangent line `r + ℝ ∙ p` through position `r` in the direction of
momentum `p`. -/
noncomputable def orbitTangentLine (r p : ℝ³) : AffineSubspace ℝ ℝ³ := AffineSubspace.mk' r (ℝ ∙ p)

theorem orbitTangentLine_def (r p : ℝ³) : orbitTangentLine r p = AffineSubspace.mk' r (ℝ ∙ p) := rfl

@[simp]
theorem self_mem_orbitTangentLine (r p : ℝ³) : r ∈ orbitTangentLine r p :=
  AffineSubspace.self_mem_mk' r (ℝ ∙ p)

@[simp, grind =]
theorem direction_orbitTangentLine (r p : ℝ³) : (orbitTangentLine r p).direction = ℝ ∙ p :=
  AffineSubspace.direction_mk' r (ℝ ∙ p)

/-- The affine tangent line `orbitTangentLine r p` is nonempty, witnessed by `r`. -/
instance instNonemptyOrbitTangentLine (r p : ℝ³) : Nonempty (orbitTangentLine r p) :=
  ⟨⟨r, self_mem_orbitTangentLine r p⟩⟩

/-- The affine tangent line `orbitTangentLine r p` is contained in
`orbitalPlane (angularMomentumVec r p)`. -/
theorem orbitTangentLine_le_orbitalPlane (r p : ℝ³) :
    orbitTangentLine r p ≤ (orbitalPlane (angularMomentumVec r p)).toAffineSubspace := by
  intro x hx
  rw [orbitTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  have hr_mem : r ∈ orbitalPlane (angularMomentumVec r p) :=
    mem_orbitalPlane_iff.mpr (by rw [angularMomentumVec_apply]; simp)
  have hp_mem : p ∈ orbitalPlane (angularMomentumVec r p) :=
    mem_orbitalPlane_iff.mpr (by rw [angularMomentumVec_apply]; simp)
  rw [eq_add_of_sub_eq' hc.symm]
  exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ c hp_mem)

/-- Scaling velocity `v` by a nonzero mass `μ ≠ 0` leaves `orbitTangentLine r` unchanged. -/
theorem orbitTangentLine_momentumVec {μ : ℝ} (hμ : μ ≠ 0) (r v : ℝ³) :
    orbitTangentLine r (momentumVec μ v) = orbitTangentLine r v := by
  rw [orbitTangentLine_def, orbitTangentLine_def, momentumVec_apply,
    Submodule.span_singleton_smul_eq hμ.isUnit]

/-- The orbital-plane normal vector `n = p × L` perpendicular to `orbitTangentLine r p`. -/
noncomputable def orbitNormalVec (r p : ℝ³) : ℝ³ := EuclideanSpace.cross3 p (angularMomentumVec r p)

theorem orbitNormalVec_def (r p : ℝ³) :
    orbitNormalVec r p = EuclideanSpace.cross3 p (angularMomentumVec r p) := rfl

@[simp, grind =]
theorem orbitNormalVec_apply (r p : ℝ³) :
    orbitNormalVec r p = EuclideanSpace.cross3 p (angularMomentumVec r p) := rfl

/-- Expansion `orbitNormalVec r p = ‖p‖ ^ 2 • r - ⟪r, p⟫ • p`. -/
theorem orbitNormalVec_eq_smul_sub_smul (r p : ℝ³) :
    orbitNormalVec r p = ‖p‖ ^ 2 • r - ⟪r, p⟫_ℝ • p := by
  rw [orbitNormalVec_apply, cross3_momentum_angularMomentumVec]

/-- Orthogonality of momentum `p` and `orbitNormalVec r p`. -/
theorem inner_momentum_orbitNormalVec (r p : ℝ³) : ⟪p, orbitNormalVec r p⟫_ℝ = 0 := by
  rw [orbitNormalVec_apply, EuclideanSpace.inner_self_cross3]

/-- Scalar pairing `⟪r, orbitNormalVec r p⟫ = ‖angularMomentumVec r p‖ ^ 2`. -/
theorem inner_self_orbitNormalVec (r p : ℝ³) :
    ⟪r, orbitNormalVec r p⟫_ℝ = ‖angularMomentumVec r p‖ ^ 2 := by
  rw [orbitNormalVec_apply, EuclideanSpace.inner_cross3_eq, ← angularMomentumVec_apply,
    real_inner_self_eq_norm_sq]

/-- The normal vector `orbitNormalVec r p` lies in `orbitalPlane (angularMomentumVec r p)`. -/
theorem mem_orbitalPlane_orbitNormalVec (r p : ℝ³) :
    orbitNormalVec r p ∈ orbitalPlane (angularMomentumVec r p) := by
  rw [mem_orbitalPlane_iff, orbitNormalVec_apply, EuclideanSpace.inner_cross3_self]

/-- Squared length of `orbitNormalVec`: `‖p × L‖ ^ 2 = ‖p‖ ^ 2 * ‖L‖ ^ 2`. -/
theorem norm_orbitNormalVec_sq (r p : ℝ³) :
    ‖orbitNormalVec r p‖ ^ 2 = ‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2 := by
  have horth : ⟪p, angularMomentumVec r p⟫_ℝ = 0 := by rw [angularMomentumVec_apply]; simp
  rw [orbitNormalVec_apply, EuclideanSpace.norm_cross3_sq, horth]; ring

/-- If `angularMomentumVec r p ≠ 0`, then `orbitNormalVec r p ≠ 0`. -/
theorem orbitNormalVec_ne_zero {r p : ℝ³} (hL : angularMomentumVec r p ≠ 0) :
    orbitNormalVec r p ≠ 0 := by
  have hp : p ≠ 0 := EuclideanSpace.cross3_ne_zero_right_ne_zero (angularMomentumVec_apply r p ▸ hL)
  intro hn
  have hsq := norm_orbitNormalVec_sq r p
  rw [hn, norm_zero, zero_pow two_ne_zero] at hsq
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hL)) hsq.symm

/-- The second focus `t`, defined geometrically as the orthogonal reflection of the fall-circle
projection `fallCircleProj k H r` across the affine tangent line `orbitTangentLine r p`. -/
noncomputable def reflectedFocus (k H : ℝ) (r p : ℝ³) : ℝ³ :=
  EuclideanGeometry.reflection (orbitTangentLine r p) (fallCircleProj k H r)

theorem reflectedFocus_def (k H : ℝ) (r p : ℝ³) :
    reflectedFocus k H r p =
      EuclideanGeometry.reflection (orbitTangentLine r p) (fallCircleProj k H r) := rfl

/-- The reflected focus `reflectedFocus k H r p` lies in `orbitalPlane (angularMomentumVec r p)`. -/
theorem mem_orbitalPlane_reflectedFocus (k H : ℝ) (r p : ℝ³) :
    reflectedFocus k H r p ∈ orbitalPlane (angularMomentumVec r p) :=
  EuclideanGeometry.reflection_mem_of_le_of_mem (orbitTangentLine_le_orbitalPlane r p)
    (mem_orbitalPlane_fallCircleProj k H r p)

/-- Normal-pairing identity `2 * ⟪r - s, n⟫ = ‖p‖ ^ 2 * ‖L‖ ^ 2 / (μ * H)` for `μ ≠ 0`, `r ≠ 0`,
and `H = keplerEnergy μ k r p ≠ 0`. -/
theorem two_mul_inner_sub_fallCircleProj_orbitNormalVec {μ k : ℝ} {r p : ℝ³}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hH : keplerEnergy μ k r p ≠ 0) :
    2 * ⟪r - fallCircleProj k (keplerEnergy μ k r p) r, orbitNormalVec r p⟫_ℝ =
      ‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2 / (μ * keplerEnergy μ k r p) := by
  set H := keplerEnergy μ k r p with hH_def
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hcoeff : 2 * (1 - (-k / (‖r‖ * H))) = ‖p‖ ^ 2 / (μ * H) := by
    have hE : H + k / ‖r‖ = ‖p‖ ^ 2 / (2 * μ) := by
      rw [hH_def, keplerEnergy_apply, sub_add_cancel]
    calc
      2 * (1 - (-k / (‖r‖ * H))) = 2 * ((H + k / ‖r‖) / H) := by
        field_simp [hr_ne, hH]
        ring
      _ = 2 * ((‖p‖ ^ 2 / (2 * μ)) / H) := by rw [hE]
      _ = ‖p‖ ^ 2 / (μ * H) := by field_simp [hμ, hH]
  have hsub : r - fallCircleProj k H r = (1 - (-k / (‖r‖ * H))) • r := by
    rw [fallCircleProj_apply, sub_smul, one_smul]
  rw [hsub, real_inner_smul_left, ← mul_assoc, hcoeff, inner_self_orbitNormalVec,
    div_mul_eq_mul_div]

/-- For non-collinear states (`angularMomentumVec r p ≠ 0`), `reflectedFocus k H r p` is obtained
from `fallCircleProj k H r` by subtracting twice the orthogonal projection of
`fallCircleProj k H r - r` onto `orbitNormalVec r p`. -/
theorem reflectedFocus_eq_sub_two_inner_orbitNormalVec (k H : ℝ) {r p : ℝ³}
    (hL : angularMomentumVec r p ≠ 0) :
    reflectedFocus k H r p =
      fallCircleProj k H r -
        (2 * ⟪fallCircleProj k H r - r, orbitNormalVec r p⟫_ℝ / ‖orbitNormalVec r p‖ ^ 2) •
          orbitNormalVec r p := by
  have hp : p ≠ 0 := by
    rw [angularMomentumVec_apply] at hL
    exact EuclideanSpace.cross3_ne_zero_right_ne_zero hL
  have hp_sq : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hL_sq : ‖angularMomentumVec r p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hL)
  set c : ℝ := -k / (‖r‖ * H)
  have hs_sub : fallCircleProj k H r - r = (c - 1) • r := by
    rw [fallCircleProj_apply, sub_smul, one_smul]
  have hquot :
      2 * ⟪fallCircleProj k H r - r, orbitNormalVec r p⟫_ℝ / ‖orbitNormalVec r p‖ ^ 2 =
        2 * (c - 1) / ‖p‖ ^ 2 := by
    rw [hs_sub, real_inner_smul_left, inner_self_orbitNormalVec, norm_orbitNormalVec_sq]
    field_simp [hp_sq, hL_sq]
  rw [reflectedFocus_def,
    EuclideanGeometry.reflection_apply_of_mem _ _ (self_mem_orbitTangentLine r p),
    direction_orbitTangentLine, vsub_eq_sub, vadd_eq_add, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq, hquot, orbitNormalVec_eq_smul_sub_smul, hs_sub,
    fallCircleProj_apply, real_inner_smul_right, real_inner_comm r p, two_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hp_sq]
  ring

/-- The **Lenz vector** (or Runge–Lenz vector) `K = p × L - (k * μ / ‖r‖) • r` for reduced mass
`μ` and gravitational coupling `k`. -/
noncomputable def lenzVec (μ k : ℝ) (r p : ℝ³) : ℝ³ :=
  EuclideanSpace.cross3 p (angularMomentumVec r p) - (k * μ / ‖r‖) • r

theorem lenzVec_def (μ k : ℝ) (r p : ℝ³) :
    lenzVec μ k r p = EuclideanSpace.cross3 p (angularMomentumVec r p) - (k * μ / ‖r‖) • r := rfl

@[simp, grind =]
theorem lenzVec_apply (μ k : ℝ) (r p : ℝ³) :
    lenzVec μ k r p = EuclideanSpace.cross3 p (angularMomentumVec r p) - (k * μ / ‖r‖) • r := rfl

/-- `Dynamics.lenzVec` agrees with `TauCeti.rungeLenz μ k (r, p)` everywhere on phase space. -/
theorem lenzVec_eq_rungeLenz (μ k : ℝ) (r p : ℝ³) :
    lenzVec μ k r p = TauCeti.rungeLenz μ k (r, p) := by
  rw [lenzVec_apply, cross3_momentum_angularMomentumVec, TauCeti.rungeLenz_apply, mul_comm k μ]

/-- The Lenz vector lies in `orbitalPlane (angularMomentumVec r p)`. -/
theorem mem_orbitalPlane_lenzVec (μ k : ℝ) (r p : ℝ³) :
    lenzVec μ k r p ∈ orbitalPlane (angularMomentumVec r p) := by
  rw [mem_orbitalPlane_iff, lenzVec_apply, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_cross3_self, angularMomentumVec_apply,
    EuclideanSpace.inner_cross3_left_self, mul_zero, sub_zero]

/-- Orthogonality of angular momentum and the Lenz vector: `⟪L, K⟫ = 0`. -/
theorem inner_angularMomentumVec_lenzVec (μ k : ℝ) (r p : ℝ³) :
    ⟪angularMomentumVec r p, lenzVec μ k r p⟫_ℝ = 0 :=
  mem_orbitalPlane_iff.mp (mem_orbitalPlane_lenzVec μ k r p)

/-- Radial pairing of the Lenz vector: `⟪r, lenzVec μ k r p⟫ = ‖L‖ ^ 2 - k * μ * ‖r‖`. -/
theorem inner_self_lenzVec (μ k : ℝ) (r p : ℝ³) :
    ⟪r, lenzVec μ k r p⟫_ℝ = ‖angularMomentumVec r p‖ ^ 2 - k * μ * ‖r‖ := by
  rw [lenzVec_eq_rungeLenz, real_inner_comm, TauCeti.inner_rungeLenz_fst,
    norm_angularMomentumVec_sq, mul_comm μ k]

/-- Momentum pairing of the Lenz vector: `⟪p, lenzVec μ k r p⟫ = -(k * μ / ‖r‖) * ⟪r, p⟫`. -/
theorem inner_momentum_lenzVec (μ k : ℝ) (r p : ℝ³) :
    ⟪p, lenzVec μ k r p⟫_ℝ = -(k * μ / ‖r‖) * ⟪r, p⟫_ℝ := by
  rw [lenzVec_eq_rungeLenz, real_inner_comm, TauCeti.inner_rungeLenz_snd, mul_comm μ k]

/-- **Lenz–focus identity (non-collinear states).** For `μ ≠ 0`, `angularMomentumVec r p ≠ 0`, and
`keplerEnergy μ k r p ≠ 0`, the reflected focus equals `(1 / (μ * H)) • lenzVec μ k r p`. -/
theorem reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero {μ k : ℝ} {r p : ℝ³}
    (hμ : μ ≠ 0) (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p ≠ 0) :
    reflectedFocus k (keplerEnergy μ k r p) r p =
      (1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p := by
  have hr : r ≠ 0 := by
    rw [angularMomentumVec_apply] at hL
    exact EuclideanSpace.cross3_ne_zero_left_ne_zero hL
  have hp : p ≠ 0 := by
    rw [angularMomentumVec_apply] at hL
    exact EuclideanSpace.cross3_ne_zero_right_ne_zero hL
  have hn_sq : ‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hL))
  have hinner :
      2 * ⟪fallCircleProj k (keplerEnergy μ k r p) r - r, orbitNormalVec r p⟫_ℝ =
        -(‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2 / (μ * keplerEnergy μ k r p)) := by
    rw [← neg_sub r, inner_neg_left, mul_neg,
      two_mul_inner_sub_fallCircleProj_orbitNormalVec hμ hr hH]
  rw [reflectedFocus_eq_sub_two_inner_orbitNormalVec _ _ hL, hinner, norm_orbitNormalVec_sq,
    fallCircleProj_apply, lenzVec_apply, ← orbitNormalVec_apply]
  set H := keplerEnergy μ k r p
  have hdiv :
      -(‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2 / (μ * H)) /
          (‖p‖ ^ 2 * ‖angularMomentumVec r p‖ ^ 2) =
        -(1 / (μ * H)) := by
    field_simp [hn_sq, hμ, hH]
  rw [hdiv, neg_smul, sub_neg_eq_add, smul_sub, smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [hμ, hH, norm_ne_zero_iff.mpr hr]

/-- **Lenz–focus identity.** For `μ ≠ 0`, `r ≠ 0`, `p ≠ 0`, and `keplerEnergy μ k r p ≠ 0`, the
reflected focus `reflectedFocus k (keplerEnergy μ k r p) r p` equals
`(1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p`. -/
theorem reflectedFocus_eq_lenzVec_div {μ k : ℝ} {r p : ℝ³}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hp : p ≠ 0) (hH : keplerEnergy μ k r p ≠ 0) :
    reflectedFocus k (keplerEnergy μ k r p) r p =
      (1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p := by
  set H := keplerEnergy μ k r p with hH_def
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hp_sq : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hE : 2 * μ * H * ‖r‖ = ‖p‖ ^ 2 * ‖r‖ - 2 * k * μ := by
    rw [hH_def, keplerEnergy_apply]
    field_simp [hμ, hr_ne]
  have hs_sub : fallCircleProj k H r - r = (-‖p‖ ^ 2 / (2 * μ * H)) • r := by
    have h1 : fallCircleProj k H r - r = (-k / (‖r‖ * H) - 1) • r := by
      rw [fallCircleProj_apply, sub_smul, one_smul]
    rw [h1]
    congr 1
    field_simp [hμ, hr_ne, hH]
    linarith
  have hp_coeff :
      2 * (⟪p, (-‖p‖ ^ 2 / (2 * μ * H)) • r⟫_ℝ / ‖p‖ ^ 2) = -⟪r, p⟫_ℝ / (μ * H) := by
    rw [real_inner_smul_right, real_inner_comm r p]
    field_simp [hp_sq, hμ, hH]
  rw [reflectedFocus_def,
    EuclideanGeometry.reflection_apply_of_mem _ _ (self_mem_orbitTangentLine r p),
    direction_orbitTangentLine, vsub_eq_sub, vadd_eq_add, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq, hs_sub, two_smul, ← add_smul, ← two_mul, hp_coeff,
    lenzVec_eq_rungeLenz, TauCeti.rungeLenz_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hμ, hr_ne, hH]
  linear_combination (r.ofLp i) * hE

/-- Along any solution of `IsKeplerSolution μ k r I`, the Lenz vector
`s ↦ lenzVec μ k (r s) (momentumVec μ (deriv r s))` has zero time derivative at every `t ∈ I`. -/
theorem hasDerivAt_lenzVec_zero {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsKeplerSolution μ k r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ lenzVec μ k (r s) (momentumVec μ (deriv r s))) 0 t := by
  have hp : HasDerivAt (fun s ↦ momentumVec μ (deriv r s)) (keplerForceField k (r t)) t :=
    h.isNewtonSolution.hasDerivAt_momentumVec ht
  have hL : HasDerivAt (fun s ↦ angularMomentumVec (r s) (momentumVec μ (deriv r s))) 0 t :=
    hasDerivAt_angularMomentumVec_zero h.isNewtonSolution_centralForceField ht
  have hunit := (hasDerivAt_unitRadial (h.isNewtonSolution.ne_zero ht)
    (h.isNewtonSolution.differentiableAt ht).hasDerivAt).const_smul (k * μ)
  have hdiff := (HasDerivAt.cross3 hp hL).sub hunit
  refine (hdiff.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, lenzVec_apply, smul_smul, mul_one_div]
  · rw [EuclideanSpace.cross3_zero_right, add_zero, keplerForceField_apply,
      angularMomentumVec_apply, momentumVec_apply, EuclideanSpace.cross3_smul_left,
      EuclideanSpace.cross3_smul_right, EuclideanSpace.cross3_smul_right,
      EuclideanSpace.cross3_anticomm (r t)]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul]
    ring

/-- **Conservation of the Lenz vector.** Along any solution of `IsKeplerSolution μ k r I` on a
preconnected time set `I`, the Lenz vector `lenzVec μ k (r t) (momentumVec μ (deriv r t))` is
constant across all `t₀, t ∈ I`. -/
theorem lenzVec_conserved {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    lenzVec μ k (r t) (momentumVec μ (deriv r t)) =
      lenzVec μ k (r t₀) (momentumVec μ (deriv r t₀)) :=
  eq_of_hasDerivAt_zero hI (fun _ hs ↦ hasDerivAt_lenzVec_zero h hs) ht₀ ht

/-- **Conservation of the reflected focus.** Along any solution of `IsKeplerSolution μ k r I` on a
preconnected time set `I` with `μ ≠ 0`, nonzero initial angular momentum, and nonzero initial
Kepler energy, the reflected focus is constant across all `t ∈ I`. -/
theorem reflectedFocus_conserved {μ k : ℝ} (hμ : μ ≠ 0) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0) :
    reflectedFocus k (keplerEnergy μ k (r t) (momentumVec μ (deriv r t)))
        (r t) (momentumVec μ (deriv r t)) =
      reflectedFocus k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
        (r t₀) (momentumVec μ (deriv r t₀)) := by
  have hL_eq := angularMomentumVec_conserved hI h.isNewtonSolution_centralForceField ht₀ ht
  have hH_eq := keplerEnergy_conserved hμ hI h ht₀ ht
  have hLt : angularMomentumVec (r t) (momentumVec μ (deriv r t)) ≠ 0 := hL_eq.symm ▸ hL₀
  have hHt : keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) ≠ 0 := hH_eq.symm ▸ hH₀
  rw [reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero hμ hLt hHt,
    reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero hμ hL₀ hH₀,
    hH_eq, lenzVec_conserved hI h ht₀ ht]

/-! ### Focus-focus distance identity and orbital ellipse parameters -/

/-- Because orthogonal reflection across `orbitTangentLine r p` fixes `r` and preserves distances,
`‖reflectedFocus k H r p - r‖ = ‖fallCircleProj k H r - r‖`. -/
theorem norm_reflectedFocus_sub_eq_norm_fallCircleProj_sub (k H : ℝ) (r p : ℝ³) :
    ‖reflectedFocus k H r p - r‖ = ‖fallCircleProj k H r - r‖ := by
  rw [reflectedFocus_def, ← dist_eq_norm, ← dist_eq_norm, dist_comm _ r, dist_comm _ r]
  exact EuclideanGeometry.dist_reflection_eq_of_mem (orbitTangentLine r p)
    (self_mem_orbitTangentLine r p) (fallCircleProj k H r)

/-- For `0 ≤ μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the distance from `reflectedFocus` to `r`
equals `-k / keplerEnergy μ k r p - ‖r‖`. -/
theorem norm_reflectedFocus_sub_self {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    ‖reflectedFocus k (keplerEnergy μ k r p) r p - r‖ = -k / keplerEnergy μ k r p - ‖r‖ := by
  rw [norm_reflectedFocus_sub_eq_norm_fallCircleProj_sub,
    norm_fallCircleProj_sub_self hr (norm_le_neg_div_keplerEnergy hμ hr hH)]

/-- **Focus-focus distance identity.** For `0 ≤ μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the
sum of distances from `r` to the two foci `reflectedFocus` and `0` equals `-k / H`. -/
theorem norm_reflectedFocus_sub_add_norm {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    ‖reflectedFocus k (keplerEnergy μ k r p) r p - r‖ + ‖r‖ = -k / keplerEnergy μ k r p := by
  rw [norm_reflectedFocus_sub_self hμ hr hH, sub_add_cancel]

/-- **Kepler's first law (focus-focus locus along a trajectory).** Along a non-collinear
negative-energy Kepler solution with `0 < μ` on a preconnected time set `I`, every point `r t`
(`t ∈ I`) lies in the fixed orbital plane of `t₀` and has constant sum of distances `-k / H₀` to
the fixed second focus at `t₀` and the origin `0`. -/
theorem norm_sub_reflectedFocus_init_add_norm_eq {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    r t ∈ orbitalPlane (angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))) ∧
      ‖reflectedFocus k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
          (r t₀) (momentumVec μ (deriv r t₀)) - r t‖ + ‖r t‖ =
        -k / keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) := by
  refine ⟨(mem_orbitalPlane_of_isNewtonSolution hI h.isNewtonSolution_centralForceField ht₀ ht).1,
    ?_⟩
  have hH_eq := keplerEnergy_conserved hμ.ne' hI h ht₀ ht
  have hHt : keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) < 0 := hH_eq.symm ▸ hH₀
  rw [← reflectedFocus_conserved hμ.ne' hI h ht₀ ht hL₀ hH₀.ne,
    norm_reflectedFocus_sub_add_norm hμ.le (h.isNewtonSolution.ne_zero ht) hHt, hH_eq]

/-- **Squared length of the Lenz vector.** For `μ ≠ 0` and `r ≠ 0`,
`‖lenzVec μ k r p‖ ^ 2 = 2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2` where
`H = keplerEnergy μ k r p`. -/
theorem norm_lenzVec_sq {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) {r : ℝ³} (hr : r ≠ 0) (p : ℝ³) :
    ‖lenzVec μ k r p‖ ^ 2 =
      2 * μ * keplerEnergy μ k r p * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2 := by
  rw [lenzVec_eq_rungeLenz, TauCeti.norm_rungeLenz_sq hμ k hr, ← keplerEnergy_def,
    ← norm_angularMomentumVec_sq]
  ring

/-- Inner-square form of the Lenz vector norm identity for `μ ≠ 0` and `r ≠ 0`. -/
theorem inner_lenzVec_self {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) {r : ℝ³} (hr : r ≠ 0) (p : ℝ³) :
    ⟪lenzVec μ k r p, lenzVec μ k r p⟫_ℝ =
      2 * μ * keplerEnergy μ k r p * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_lenzVec_sq hμ k hr p]

/-- Focus-focus distance identity for `(1 / (μ * H)) • lenzVec μ k r p` valid across all
negative-energy states (`0 < μ`, `r ≠ 0`, `keplerEnergy μ k r p < 0`), including standstill
`p = 0`. -/
theorem norm_lenzVec_div_sub_self {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    ‖(1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p - r‖ =
      -k / keplerEnergy μ k r p - ‖r‖ := by
  have hsub_nonneg : 0 ≤ -k / keplerEnergy μ k r p - ‖r‖ :=
    sub_nonneg.mpr (norm_le_neg_div_keplerEnergy hμ.le hr hH)
  refine (sq_eq_sq₀ (norm_nonneg _) hsub_nonneg).mp ?_
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_lenzVec_sq hμ.ne' k hr p, real_inner_smul_left, real_inner_comm r _, inner_self_lenzVec]
  have hH_ne : keplerEnergy μ k r p ≠ 0 := hH.ne
  field_simp [hμ.ne', hH_ne]
  ring

/-- Semi-major axis `a = -k / (2 * keplerEnergy μ k r p)` of a negative-energy Kepler orbit. -/
noncomputable def keplerSemiMajorAxis (μ k : ℝ) (r p : ℝ³) : ℝ := -k / (2 * keplerEnergy μ k r p)

theorem keplerSemiMajorAxis_def (μ k : ℝ) (r p : ℝ³) :
    keplerSemiMajorAxis μ k r p = -k / (2 * keplerEnergy μ k r p) := rfl

@[simp, grind =]
theorem keplerSemiMajorAxis_apply (μ k : ℝ) (r p : ℝ³) :
    keplerSemiMajorAxis μ k r p = -k / (2 * keplerEnergy μ k r p) := rfl

/-- Major axis identity `2 * a = -k / H`. -/
theorem two_mul_keplerSemiMajorAxis (μ k : ℝ) (r p : ℝ³) :
    2 * keplerSemiMajorAxis μ k r p = -k / keplerEnergy μ k r p := by
  rw [keplerSemiMajorAxis_apply, div_mul_eq_div_div_swap]; ring

/-- Positivity of `keplerSemiMajorAxis` for `0 ≤ μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`. -/
theorem keplerSemiMajorAxis_pos {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) : 0 < keplerSemiMajorAxis μ k r p := by
  linarith [neg_div_keplerEnergy_pos hμ hr hH, two_mul_keplerSemiMajorAxis μ k r p]

/-- Half-focal distance `c = ‖lenzVec μ k r p‖ / (-2 * μ * keplerEnergy μ k r p)` of a
negative-energy Kepler orbit. -/
noncomputable def keplerFocalHalfDist (μ k : ℝ) (r p : ℝ³) : ℝ :=
  ‖lenzVec μ k r p‖ / (-2 * μ * keplerEnergy μ k r p)

theorem keplerFocalHalfDist_def (μ k : ℝ) (r p : ℝ³) :
    keplerFocalHalfDist μ k r p = ‖lenzVec μ k r p‖ / (-2 * μ * keplerEnergy μ k r p) := rfl

@[simp, grind =]
theorem keplerFocalHalfDist_apply (μ k : ℝ) (r p : ℝ³) :
    keplerFocalHalfDist μ k r p = ‖lenzVec μ k r p‖ / (-2 * μ * keplerEnergy μ k r p) := rfl

/-- For `0 < μ`, `r ≠ 0`, `p ≠ 0`, and `keplerEnergy μ k r p < 0`, the interfocal distance `2 * c`
equals `‖reflectedFocus k H r p‖`. -/
theorem two_mul_keplerFocalHalfDist_eq_norm_reflectedFocus {μ k : ℝ} {r p : ℝ³}
    (hμ : 0 < μ) (hr : r ≠ 0) (hp : p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    2 * keplerFocalHalfDist μ k r p =
      ‖reflectedFocus k (keplerEnergy μ k r p) r p‖ := by
  have hμH : μ * keplerEnergy μ k r p < 0 := mul_neg_of_pos_of_neg hμ hH
  have hH_ne : keplerEnergy μ k r p ≠ 0 := hH.ne
  rw [reflectedFocus_eq_lenzVec_div hμ.ne' hr hp hH_ne, norm_smul, Real.norm_eq_abs,
    abs_of_neg (one_div_neg.mpr hμH), keplerFocalHalfDist_apply]
  field_simp [hμ.ne', hH_ne]

/-- Squared focal-distance identity
`4 * c ^ 2 = (2 * μ * H * ‖L‖ ^ 2 + k ^ 2 * μ ^ 2) / (μ ^ 2 * H ^ 2)` for `μ ≠ 0` and `r ≠ 0`. -/
theorem four_mul_keplerFocalHalfDist_sq {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) {r : ℝ³} (hr : r ≠ 0)
    (p : ℝ³) :
    4 * keplerFocalHalfDist μ k r p ^ 2 =
      (2 * μ * keplerEnergy μ k r p * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2) /
        (μ ^ 2 * keplerEnergy μ k r p ^ 2) := by
  rw [keplerFocalHalfDist_apply, div_pow, norm_lenzVec_sq hμ k hr p,
    show (-2 * μ * keplerEnergy μ k r p) ^ 2 = 4 * (μ ^ 2 * keplerEnergy μ k r p ^ 2) by ring,
    div_mul_eq_div_div_swap]
  ring

/-- Semi-minor axis `b = √(-‖angularMomentumVec r p‖ ^ 2 / (2 * μ * keplerEnergy μ k r p))` of a
negative-energy Kepler ellipse. -/
noncomputable def keplerSemiMinorAxis (μ k : ℝ) (r p : ℝ³) : ℝ :=
  Real.sqrt (-‖angularMomentumVec r p‖ ^ 2 / (2 * μ * keplerEnergy μ k r p))

theorem keplerSemiMinorAxis_def (μ k : ℝ) (r p : ℝ³) :
    keplerSemiMinorAxis μ k r p =
      Real.sqrt (-‖angularMomentumVec r p‖ ^ 2 / (2 * μ * keplerEnergy μ k r p)) := rfl

@[simp, grind =]
theorem keplerSemiMinorAxis_apply (μ k : ℝ) (r p : ℝ³) :
    keplerSemiMinorAxis μ k r p =
      Real.sqrt (-‖angularMomentumVec r p‖ ^ 2 / (2 * μ * keplerEnergy μ k r p)) := rfl

/-- Strict positivity of `keplerSemiMinorAxis` for `0 < μ`, `angularMomentumVec r p ≠ 0`, and
`keplerEnergy μ k r p < 0`. -/
theorem keplerSemiMinorAxis_pos {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    0 < keplerSemiMinorAxis μ k r p := by
  rw [keplerSemiMinorAxis_apply, Real.sqrt_pos]
  exact div_pos_of_neg_of_neg
    (neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hL)))
    (mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμ) hH)

/-- Squared minor-axis identity `4 * b ^ 2 = -2 * ‖L‖ ^ 2 / (μ * H)` for `0 ≤ μ` and
`keplerEnergy μ k r p ≤ 0`. -/
theorem four_mul_keplerSemiMinorAxis_sq {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ)
    (hH : keplerEnergy μ k r p ≤ 0) :
    4 * keplerSemiMinorAxis μ k r p ^ 2 =
      -2 * ‖angularMomentumVec r p‖ ^ 2 / (μ * keplerEnergy μ k r p) := by
  have hrad : 0 ≤ -‖angularMomentumVec r p‖ ^ 2 / (2 * μ * keplerEnergy μ k r p) :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hμ) hH)
  rw [keplerSemiMinorAxis_apply, Real.sq_sqrt hrad,
    show 2 * μ * keplerEnergy μ k r p = 2 * (μ * keplerEnergy μ k r p) by ring,
    div_mul_eq_div_div_swap]
  ring

/-- Fundamental semi-axis Pythagorean relation `a ^ 2 = b ^ 2 + c ^ 2` for `0 < μ`, `r ≠ 0`, and
`keplerEnergy μ k r p < 0`. -/
theorem keplerSemiMajorAxis_sq_eq_add_sq {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    keplerSemiMajorAxis μ k r p ^ 2 =
      keplerSemiMinorAxis μ k r p ^ 2 + keplerFocalHalfDist μ k r p ^ 2 := by
  have hb := four_mul_keplerSemiMinorAxis_sq hμ.le hH.le
  have hc := four_mul_keplerFocalHalfDist_sq hμ.ne' k hr p
  have ha : 4 * keplerSemiMajorAxis μ k r p ^ 2 = k ^ 2 / keplerEnergy μ k r p ^ 2 := by
    have h2 := congrArg (· ^ 2) (two_mul_keplerSemiMajorAxis μ k r p)
    rw [mul_pow, div_pow, neg_sq] at h2
    linarith
  have hH_ne : keplerEnergy μ k r p ≠ 0 := hH.ne
  have h4 :
      4 * keplerSemiMajorAxis μ k r p ^ 2 =
        4 * keplerSemiMinorAxis μ k r p ^ 2 + 4 * keplerFocalHalfDist μ k r p ^ 2 := by
    rw [ha, hb, hc]
    field_simp [hμ.ne', hH_ne]
    ring
  linarith

/-- Orbital eccentricity `e = ‖lenzVec μ k r p‖ / (k * μ)` of the Kepler problem. -/
noncomputable def keplerEccentricity (μ k : ℝ) (r p : ℝ³) : ℝ := ‖lenzVec μ k r p‖ / (k * μ)

theorem keplerEccentricity_def (μ k : ℝ) (r p : ℝ³) :
    keplerEccentricity μ k r p = ‖lenzVec μ k r p‖ / (k * μ) := rfl

@[simp, grind =]
theorem keplerEccentricity_apply (μ k : ℝ) (r p : ℝ³) :
    keplerEccentricity μ k r p = ‖lenzVec μ k r p‖ / (k * μ) := rfl

/-- Ratio characterization `e = c / a` of the Kepler eccentricity for `0 < μ`, `r ≠ 0`, and
`keplerEnergy μ k r p < 0`. -/
theorem keplerEccentricity_eq_div {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    keplerEccentricity μ k r p = keplerFocalHalfDist μ k r p / keplerSemiMajorAxis μ k r p := by
  have hk : k ≠ 0 := (gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH).ne'
  have hH_ne : keplerEnergy μ k r p ≠ 0 := hH.ne
  rw [keplerEccentricity_apply, keplerFocalHalfDist_apply, keplerSemiMajorAxis_apply]
  field_simp [hμ.ne', hk, hH_ne]

/-- Nonnegativity `0 ≤ e` of the Kepler eccentricity for `0 ≤ μ` and `0 ≤ k`. -/
theorem keplerEccentricity_nonneg {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 0 ≤ k) (r p : ℝ³) :
    0 ≤ keplerEccentricity μ k r p :=
  div_nonneg (norm_nonneg _) (mul_nonneg hk hμ)

/-- Upper bound `e ≤ 1` for negative-energy states (`0 < μ`, `r ≠ 0`, `keplerEnergy μ k r p < 0`).
-/
theorem keplerEccentricity_le_one {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) : keplerEccentricity μ k r p ≤ 1 := by
  have hkμ : 0 < k * μ := mul_pos (gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH) hμ
  rw [keplerEccentricity_apply, div_le_one hkμ, ← sq_le_sq₀ (norm_nonneg _) hkμ.le,
    norm_lenzVec_sq hμ.ne' k hr p]
  have hterm : 2 * μ * keplerEnergy μ k r p * ‖angularMomentumVec r p‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμ) hH).le (sq_nonneg _)
  nlinarith

/-- For `0 < μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the eccentricity satisfies `e < 1` if and
only if the motion is non-collinear (`angularMomentumVec r p ≠ 0`). -/
theorem keplerEccentricity_lt_one_iff {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    keplerEccentricity μ k r p < 1 ↔ angularMomentumVec r p ≠ 0 := by
  have hkμ : 0 < k * μ := mul_pos (gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH) hμ
  have h2μH : 2 * μ * keplerEnergy μ k r p < 0 :=
    mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμ) hH
  rw [keplerEccentricity_apply, div_lt_one hkμ, ← sq_lt_sq₀ (norm_nonneg _) hkμ.le,
    norm_lenzVec_sq hμ.ne' k hr p]
  refine ⟨fun hlt hL0 ↦ ?_, fun hL ↦ ?_⟩
  · rw [hL0, norm_zero] at hlt; nlinarith
  · nlinarith [mul_neg_of_neg_of_pos h2μH (sq_pos_of_pos (norm_pos_iff.mpr hL))]

/-- For `0 < μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the degenerate eccentricity `e = 1`
occurs if and only if `angularMomentumVec r p = 0`. -/
theorem keplerEccentricity_eq_one_iff {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    keplerEccentricity μ k r p = 1 ↔ angularMomentumVec r p = 0 := by
  have hle := keplerEccentricity_le_one hμ hr hH
  have hlt_iff := keplerEccentricity_lt_one_iff hμ hr hH
  refine ⟨fun heq ↦ ?_, fun hL0 ↦ le_antisymm hle (not_lt.mp fun hlt ↦ hlt_iff.mp hlt hL0)⟩
  by_contra hL; exact (hlt_iff.mpr hL).ne heq

/-- For `μ ≠ 0` and `k ≠ 0`, the Kepler eccentricity vanishes (`e = 0`) if and only if the Lenz
vector vanishes (`lenzVec μ k r p = 0`). -/
theorem keplerEccentricity_eq_zero_iff {μ k : ℝ} (hμ : μ ≠ 0) (hk : k ≠ 0) (r p : ℝ³) :
    keplerEccentricity μ k r p = 0 ↔ lenzVec μ k r p = 0 := by
  rw [keplerEccentricity_apply, div_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (mul_ne_zero hk hμ), fun h ↦ Or.inl h⟩

/-! ### Sanity checks on `Dynamics.unitCircularOrbit` -/

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the Lenz vector vanishes identically. -/
theorem lenzVec_unitCircularOrbit (t : ℝ) :
    lenzVec 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) = 0 := by
  have hv : ‖deriv unitCircularOrbit t‖ ^ 2 = 1 := by
    rw [deriv_unitCircularOrbit, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
  have horth : ⟪unitCircularOrbit t, deriv unitCircularOrbit t⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, deriv_unitCircularOrbit]
    have h0 : (unitCircularOrbit t).ofLp 0 = Real.cos t := by simp
    have h1 : (unitCircularOrbit t).ofLp 1 = Real.sin t := by simp
    have h2 : (unitCircularOrbit t).ofLp 2 = 0 := by simp
    change _ * (unitCircularOrbit t).ofLp 0 + _ * (unitCircularOrbit t).ofLp 1 +
      _ * (unitCircularOrbit t).ofLp 2 = 0
    rw [h0, h1, h2]
    change (-Real.sin t) * Real.cos t + Real.cos t * Real.sin t + 0 * 0 = 0; ring
  rw [lenzVec_eq_rungeLenz, TauCeti.rungeLenz_apply, momentumVec_apply, one_smul, hv, horth,
    norm_unitCircularOrbit]
  simp

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the reflected second focus is `0`. -/
theorem reflectedFocus_unitCircularOrbit (t : ℝ) :
    reflectedFocus 1
        (keplerEnergy 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)))
        (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) = 0 := by
  rw [reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero one_ne_zero
    (angularMomentumVec_unitCircularOrbit_ne_zero t) (keplerEnergy_unitCircularOrbit_neg t).ne,
    lenzVec_unitCircularOrbit, smul_zero]

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the semi-major axis equals `1`. -/
theorem keplerSemiMajorAxis_unitCircularOrbit (t : ℝ) :
    keplerSemiMajorAxis 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      1 := by
  rw [keplerSemiMajorAxis_apply, keplerEnergy_unitCircularOrbit]; norm_num

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the half-focal distance equals `0`. -/
theorem keplerFocalHalfDist_unitCircularOrbit (t : ℝ) :
    keplerFocalHalfDist 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      0 := by
  rw [keplerFocalHalfDist_apply, lenzVec_unitCircularOrbit, norm_zero, zero_div]

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the semi-minor axis equals `1`. -/
theorem keplerSemiMinorAxis_unitCircularOrbit (t : ℝ) :
    keplerSemiMinorAxis 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      1 := by
  have hL : ‖angularMomentumVec (unitCircularOrbit t)
      (momentumVec 1 (deriv unitCircularOrbit t))‖ = 1 := by
    rw [angularMomentumVec_unitCircularOrbit, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  rw [keplerSemiMinorAxis_apply, hL, keplerEnergy_unitCircularOrbit]; norm_num

/-- Along `Dynamics.unitCircularOrbit` (`μ = 1`, `k = 1`), the eccentricity vanishes (`e = 0`). -/
theorem keplerEccentricity_unitCircularOrbit (t : ℝ) :
    keplerEccentricity 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      0 := by
  rw [keplerEccentricity_apply, lenzVec_unitCircularOrbit, norm_zero, zero_div]

end Dynamics

end Papers.arxiv_2502_21222
