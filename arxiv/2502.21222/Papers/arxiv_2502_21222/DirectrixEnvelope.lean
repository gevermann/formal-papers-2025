module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gert Heckman, "Exercises on the Kepler
   ellipses through a fixed point in space, after Otto Laporte", arXiv:2502.21222,
   https://arxiv.org/abs/2502.21222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21222.FixedPointFamily

/-!
# Directrix Family and Dual Envelope Ellipse Through a Fixed Point

Formalization of the directrix family, main dual-envelope theorem, and parabolic/hyperbolic
transitions in Section 4 (lines 366–437) of Gert Heckman, *Exercises on the Kepler ellipses
through a fixed point in space, after Otto Laporte* (`arXiv:2502.21222v1`), on
`EuclideanSpace ℝ (Fin 3)`.

For a negative-energy Kepler state with nonvanishing Lenz vector $\mathbf{K} \neq \mathbf{0}$, the
directrix $\mathcal{D} = \mathbf{d} + \mathbf{K}^\perp$ ($\mathbf{d} = L^2 \mathbf{K} / K^2$) lies
at distance $\lVert\mathbf{r}\rVert / e$ from $\mathbf{r}$. When $0 < \lVert\mathbf{r}\rVert < a$,
reflecting $\mathbf{u} = \frac{a}{a - \lVert\mathbf{r}\rVert}\mathbf{r}$ orthogonally in
$\mathcal{D}$ yields
$\mathbf{v} = \frac{a}{a - \lVert\mathbf{r}\rVert}\mathbf{r} -
\frac{\lVert\mathbf{r}\rVert}{a - \lVert\mathbf{r}\rVert}\mathbf{t}$, which traverses the director
circle $\mathbf{C}$ of center $\mathbf{r}$ and radius
$\frac{(2a - \lVert\mathbf{r}\rVert)\lVert\mathbf{r}\rVert}{a - \lVert\mathbf{r}\rVert}$.
Consequently, the directrices $\mathcal{D}$ are tangent to the dual ellipse $\mathbf{E}$ with foci
$\mathbf{r}$ and $\mathbf{u}$, major axis
$\frac{(2a - \lVert\mathbf{r}\rVert)\lVert\mathbf{r}\rVert}{a - \lVert\mathbf{r}\rVert}$,
eccentricity $\frac{\lVert\mathbf{r}\rVert}{2a - \lVert\mathbf{r}\rVert}$, and directrix
$\mathbf{D} = -\frac{2a - \lVert\mathbf{r}\rVert}{\lVert\mathbf{r}\rVert}\mathbf{r} +
\mathbf{r}^\perp$, transitioning to a parabola at $r = a$ ($e = 1$) and a hyperbola for
$a < r < 2a$ ($e > 1$).

## Main declarations

* `Dynamics.keplerDirectrixOrigin`, `Dynamics.keplerDirectrix`,
  `Dynamics.infDist_pos_keplerDirectrix`, `Dynamics.keplerDirectrix_standstill`,
  `Dynamics.keplerDirectrix_minEccentricity`: directrix $\mathcal{D} = \mathbf{d} +
  \mathbf{K}^\perp$, focus-directrix distance $r / e$, and extreme directrices.
* `Dynamics.dualEllipseSecondFocus`, `Dynamics.lenzVec_ne_zero_of_norm_lt_semiMajor`,
  `Dynamics.reflection_keplerDirectrix_dualFocus`,
  `Dynamics.reflection_keplerDirectrix_dualFocus_sub_self`,
  `Dynamics.norm_reflection_keplerDirectrix_dualFocus_sub_self`: reflection of
  $\mathbf{u} = \frac{a}{a - \lVert\mathbf{r}\rVert}\mathbf{r}$ in $\mathcal{D}$ onto the circle
  $\mathbf{C}$ of center $\mathbf{r}$ and radius
  $\frac{(2a - \lVert\mathbf{r}\rVert)\lVert\mathbf{r}\rVert}{a - \lVert\mathbf{r}\rVert}$.
* `Dynamics.isPlanarTangentLine_keplerDirectrix_dualEllipse`,
  `Dynamics.compl_biUnion_keplerDirectrix_eq_dualInterior`: tangency of directrices to the dual
  ellipse $\mathbf{E}$ of eccentricity $\frac{\lVert\mathbf{r}\rVert}{2a - \lVert\mathbf{r}\rVert}$
  and characterization of the bounded unswept interior.
* `Dynamics.dualEllipse_directrix_eq`, `Dynamics.dualCurve_parabola_and_hyperbola`: directrix
  $\mathbf{D}$ of $\mathbf{E}$ and parabolic ($r = a$) and hyperbolic ($a < r < 2a$) transitions.

## Source correspondence

* Section 4 (, lines 366–437 of
  `arXiv:2502.21222v1`):
  * Lines 366–383: `Dynamics.keplerDirectrixOrigin`, `Dynamics.keplerDirectrix`,
    `Dynamics.infDist_pos_keplerDirectrix`, `Dynamics.keplerDirectrix_standstill`,
    `Dynamics.keplerDirectrix_minEccentricity`.
  * Lines 384–426 (`\begin{theorem}`): `Dynamics.dualEllipseSecondFocus`,
    `Dynamics.lenzVec_ne_zero_of_norm_lt_semiMajor`,
    `Dynamics.reflection_keplerDirectrix_dualFocus`,
    `Dynamics.reflection_keplerDirectrix_dualFocus_sub_self`,
    `Dynamics.norm_reflection_keplerDirectrix_dualFocus_sub_self`,
    `Dynamics.isPlanarTangentLine_keplerDirectrix_dualEllipse`,
    `Dynamics.compl_biUnion_keplerDirectrix_eq_dualInterior`.
  * Lines 428–437 (`\begin{remark}`): `Dynamics.dualEllipse_directrix_eq`,
    `Dynamics.dualCurve_parabola_and_hyperbola`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open scoped InnerProductSpace Topology

namespace Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Directrix Family $\mathcal{D}$ and Main Dual-Envelope Theorem -/

/-- The directrix base point `d = (‖L‖ ^ 2 / ‖K‖ ^ 2) • K` with respect to the origin. -/
noncomputable def keplerDirectrixOrigin (μ k : ℝ) (r p : ℝ³) : ℝ³ :=
  (‖angularMomentumVec r p‖ ^ 2 / ‖lenzVec μ k r p‖ ^ 2) • lenzVec μ k r p

theorem keplerDirectrixOrigin_def (μ k : ℝ) (r p : ℝ³) :
    keplerDirectrixOrigin μ k r p =
      (‖angularMomentumVec r p‖ ^ 2 / ‖lenzVec μ k r p‖ ^ 2) • lenzVec μ k r p := rfl

/-- The directrix hyperplane `D = d + Kᗮ` of a Kepler orbit with respect to the origin. -/
noncomputable def keplerDirectrix (μ k : ℝ) (r p : ℝ³) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (keplerDirectrixOrigin μ k r p) (ℝ ∙ lenzVec μ k r p)ᗮ

theorem keplerDirectrix_def (μ k : ℝ) (r p : ℝ³) :
    keplerDirectrix μ k r p =
      AffineSubspace.mk' (keplerDirectrixOrigin μ k r p) (ℝ ∙ lenzVec μ k r p)ᗮ := rfl

/-- The directrix hyperplane `keplerDirectrix μ k r p` is nonempty, witnessed by
`keplerDirectrixOrigin μ k r p`. -/
instance instNonemptyKeplerDirectrix (μ k : ℝ) (r p : ℝ³) : Nonempty (keplerDirectrix μ k r p) :=
  ⟨⟨keplerDirectrixOrigin μ k r p, AffineSubspace.self_mem_mk' _ _⟩⟩

/-- **Focus-directrix distance `dist r D = ‖r‖ / e`.** For `0 < μ`, `0 < k`, `r ≠ 0`, and
`lenzVec μ k r p ≠ 0`, the distance from `r` to `keplerDirectrix μ k r p` equals
`‖r‖ / keplerEccentricity μ k r p`. -/
theorem infDist_pos_keplerDirectrix {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hk : 0 < k)
    (hr : r ≠ 0) (hK : lenzVec μ k r p ≠ 0) :
    Metric.infDist r (keplerDirectrix μ k r p) = ‖r‖ / keplerEccentricity μ k r p := by
  have hK_pos : 0 < ‖lenzVec μ k r p‖ := norm_pos_iff.mpr hK
  have hinner : ⟪r - keplerDirectrixOrigin μ k r p, lenzVec μ k r p⟫_ℝ = -(k * μ * ‖r‖) := by
    rw [inner_sub_left, keplerDirectrixOrigin_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos hK_pos).ne', inner_self_lenzVec]
    ring
  rw [keplerDirectrix_def, EuclideanGeometry.infDist_mk'_orthogonal hK r, hinner, abs_neg,
    abs_of_pos (by positivity), keplerEccentricity_apply]
  field_simp [hμ.ne', hk.ne', hK_pos.ne']

/-- At maximal eccentricity `e = 1` (standstill `p = 0`), the directrix with respect to the origin
is `0 + rᗮ`. -/
theorem keplerDirectrix_standstill {μ k : ℝ} {r : ℝ³} (hμ : 0 < μ) (hk : 0 < k) (hr : r ≠ 0) :
    keplerDirectrixOrigin μ k r 0 = 0 ∧
      keplerDirectrix μ k r 0 = AffineSubspace.mk' 0 (ℝ ∙ r)ᗮ := by
  have hL0 : angularMomentumVec r 0 = 0 := by
    rw [angularMomentumVec_apply, EuclideanSpace.cross3_zero_right]
  have hK_eq : lenzVec μ k r 0 = -(k * μ / ‖r‖) • r := by
    rw [lenzVec_apply, EuclideanSpace.cross3_zero_left, zero_sub, neg_smul]
  have hc_ne : -(k * μ / ‖r‖) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hk.ne' hμ.ne') (norm_ne_zero_iff.mpr hr))
  refine ⟨?_, ?_⟩
  · rw [keplerDirectrixOrigin_def, hL0, norm_zero, zero_pow two_ne_zero, zero_div, zero_smul]
  · rw [keplerDirectrix_def, keplerDirectrixOrigin_def, hL0, norm_zero, zero_pow two_ne_zero,
      zero_div, zero_smul, hK_eq, Submodule.span_singleton_smul_eq hc_ne.isUnit]

/-- At minimal eccentricity `e = (a - ‖r‖) / a` (`0 < ‖r‖ < a`, where
`t = r - ((2 * a - ‖r‖) / ‖r‖) • r`), the directrix with respect to the origin is
`(1 + a / (a - ‖r‖)) • r + rᗮ`. -/
theorem keplerDirectrix_minEccentricity {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hp : p ≠ 0) (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p)
    (ht : reflectedFocus k (keplerEnergy μ k r p) r p =
      r - ((2 * keplerSemiMajorAxis μ k r p - ‖r‖) / ‖r‖) • r) :
    let a := keplerSemiMajorAxis μ k r p
    keplerDirectrixOrigin μ k r p = (1 + a / (a - ‖r‖)) • r ∧
      keplerDirectrix μ k r p = AffineSubspace.mk' ((1 + a / (a - ‖r‖)) • r) (ℝ ∙ r)ᗮ := by
  intro a
  set H := keplerEnergy μ k r p
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha_pos : 0 < a := keplerSemiMajorAxis_pos hμ.le hr hH
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have har_ne : a - ‖r‖ ≠ 0 := by linarith
  have hK_t : lenzVec μ k r p = (μ * H) • reflectedFocus k H r p := by
    rw [reflectedFocus_eq_lenzVec_div hμ.ne' hr hp hH.ne, smul_smul,
      mul_one_div_cancel (mul_ne_zero hμ.ne' hH.ne), one_smul]
  have ha_H : H = -k / (2 * a) := by
    have h2 : 2 * a = -k / H := two_mul_keplerSemiMajorAxis μ k r p
    field_simp [ha_pos.ne', hH.ne] at h2 ⊢; linarith
  have hK_r : lenzVec μ k r p = (k * μ * (a - ‖r‖) / (a * ‖r‖)) • r := by
    rw [hK_t, ht, ha_H]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [a]; field_simp [hμ.ne', hk.ne', ha_pos.ne', hr_pos.ne']; ring
  have hcK : k * μ * (a - ‖r‖) / (a * ‖r‖) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hk.ne' hμ.ne') har_ne)
      (mul_ne_zero ha_pos.ne' hr_pos.ne')
  have hK_sq : ‖lenzVec μ k r p‖ ^ 2 = (k * μ * (a - ‖r‖) / a) ^ 2 := by
    rw [hK_r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [ha_pos.ne', hr_pos.ne']
  have hL_sq : ‖angularMomentumVec r p‖ ^ 2 = k * μ * (2 * a - ‖r‖) * ‖r‖ / a := by
    have h1 := norm_lenzVec_sq hμ.ne' k hr p
    rw [hK_sq] at h1
    have hE : keplerEnergy μ k r p = -k / (2 * a) := ha_H
    rw [hE] at h1
    field_simp [hμ.ne', hk.ne', ha_pos.ne'] at h1 ⊢; linarith
  have hd_eq : keplerDirectrixOrigin μ k r p = (1 + a / (a - ‖r‖)) • r := by
    rw [keplerDirectrixOrigin_def, hL_sq, hK_sq, hK_r, smul_smul]
    congr 1; field_simp [hμ.ne', hk.ne', ha_pos.ne', hr_pos.ne', har_ne]; ring
  exact ⟨hd_eq, by rw [keplerDirectrix_def, hd_eq, hK_r,
    Submodule.span_singleton_smul_eq hcK.isUnit]⟩

/-- The second focus `u = (a / (a - ‖r‖)) • r` of the dual ellipse `E` (`0 < ‖r‖ < a`). -/
noncomputable def dualEllipseSecondFocus (a : ℝ) (r : ℝ³) : ℝ³ := (a / (a - ‖r‖)) • r

theorem dualEllipseSecondFocus_def (a : ℝ) (r : ℝ³) :
    dualEllipseSecondFocus a r = (a / (a - ‖r‖)) • r := rfl

/-- For `0 < μ`, `r ≠ 0`, `H < 0`, and `‖r‖ < a`, the Lenz vector `lenzVec μ k r p` is
automatically nonzero. -/
theorem lenzVec_ne_zero_of_norm_lt_semiMajor {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    lenzVec μ k r p ≠ 0 := by
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha : 0 < keplerSemiMajorAxis μ k r p := keplerSemiMajorAxis_pos hμ.le hr hH
  have he_ge := keplerEccentricity_ge_one_add_of_norm_le hμ hr hH hlt.le
  have h1add : 1 + 2 * keplerEnergy μ k r p * ‖r‖ / k =
      (keplerSemiMajorAxis μ k r p - ‖r‖) / keplerSemiMajorAxis μ k r p := by
    rw [keplerSemiMajorAxis_apply]
    generalize hE : keplerEnergy μ k r p = E at hH ⊢
    field_simp [hk.ne', hH.ne]; ring
  have he_pos : 0 < keplerEccentricity μ k r p := by
    rw [h1add] at he_ge; exact lt_of_lt_of_le (div_pos (by linarith) ha) he_ge
  intro hK0; exact he_pos.ne' ((keplerEccentricity_eq_zero_iff hμ.ne' hk.ne' r p).mpr hK0)

private lemma reflection_mk'_orthogonal_singleton {d K u : ℝ³} (hK : K ≠ 0) :
    EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) u =
      u - (2 * ⟪u - d, K⟫_ℝ / ‖K‖ ^ 2) • K := by
  set c : ℝ := ⟪u - d, K⟫_ℝ / ‖K‖ ^ 2
  set p : ℝ³ := u - c • K
  have hp : p ∈ AffineSubspace.mk' d (ℝ ∙ K)ᗮ := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪K, u - c • K - d⟫_ℝ = 0
    rw [sub_right_comm, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm]
    dsimp [c]; rw [div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hK)).ne', sub_self]
  have hproj : ((ℝ ∙ K)ᗮ : Submodule ℝ ℝ³).starProjection (c • K) = 0 := by
    rw [map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero]
  have hrefl_dir : ((ℝ ∙ K)ᗮ : Submodule ℝ ℝ³).reflection (c • K) = -(c • K) := by
    rw [Submodule.reflection_apply, hproj, smul_zero, zero_sub]
  simp only [EuclideanGeometry.reflection_apply_of_mem _ u hp, AffineSubspace.direction_mk',
    vsub_eq_sub, show u - p = c • K by dsimp [p]; module, hrefl_dir, vadd_eq_add]
  dsimp [p, c]; module

/-- **Heckman's Main Theorem (Section 4): reflection of `u = (a / (a - ‖r‖)) • r` in the
directrix `D` equals `(a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • t`.** -/
theorem reflection_keplerDirectrix_dualFocus {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    let H := keplerEnergy μ k r p
    let a := keplerSemiMajorAxis μ k r p
    EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) =
      (a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • reflectedFocus k H r p := by
  intro H a
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha_pos : 0 < a := keplerSemiMajorAxis_pos hμ.le hr hH
  have har_ne : a - ‖r‖ ≠ 0 := by linarith
  have hK_ne : lenzVec μ k r p ≠ 0 := lenzVec_ne_zero_of_norm_lt_semiMajor hμ hr hH hlt
  have hK_pos : 0 < ‖lenzVec μ k r p‖ := norm_pos_iff.mpr hK_ne
  set K := lenzVec μ k r p
  set d := keplerDirectrixOrigin μ k r p
  set u := dualEllipseSecondFocus a r
  have ha_H : 2 * a = -k / H := two_mul_keplerSemiMajorAxis μ k r p
  have hK_t : K = (μ * H) • reflectedFocus k H r p := by
    by_cases hp : p = 0
    · subst hp
      have hH0 : H = -k / ‖r‖ := by dsimp [H]; rw [keplerEnergy_apply]; simp; ring
      have hc1 : -k / (‖r‖ * H) = 1 := by
        rw [hH0]; field_simp [hk.ne', norm_ne_zero_iff.mpr hr]
      have hrefl0 : reflectedFocus k H r 0 = fallCircleProj k H r := by
        rw [reflectedFocus_def, EuclideanGeometry.reflection_eq_self_iff,
          orbitTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
        exact ⟨0, by rw [zero_smul, fallCircleProj_apply, hc1, one_smul, sub_self]⟩
      rw [hrefl0, fallCircleProj_apply, smul_smul]
      dsimp [K]
      rw [EuclideanSpace.cross3_zero_left, zero_sub, ← neg_smul]
      congr 1
      have hscal : -(k * μ / ‖r‖) = μ * H * (-k / (‖r‖ * H)) := by
        rw [hH0]; field_simp [hμ.ne', hk.ne', norm_ne_zero_iff.mpr hr]
      exact hscal
    · rw [reflectedFocus_eq_lenzVec_div hμ.ne' hr hp hH.ne, smul_smul,
        mul_one_div_cancel (mul_ne_zero hμ.ne' hH.ne), one_smul]
  have huK : ⟪u, K⟫_ℝ = a * (‖angularMomentumVec r p‖ ^ 2 - k * μ * ‖r‖) / (a - ‖r‖) := by
    dsimp [u]; rw [dualEllipseSecondFocus_def, real_inner_smul_left, inner_self_lenzVec,
      angularMomentumVec_apply]; ring
  have hdK : ⟪d, K⟫_ℝ = ⟪r, K⟫_ℝ + k * μ * ‖r‖ := by
    dsimp [d]; rw [keplerDirectrixOrigin_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos hK_pos).ne', inner_self_lenzVec]; ring
  have hK_sq : ‖K‖ ^ 2 = 2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2 :=
    norm_lenzVec_sq hμ.ne' k hr p
  have hk_eq : k = -(2 * a * H) := by
    have h1 : 2 * a * H = -k := (eq_div_iff hH.ne).mp ha_H; linarith
  have hdiv :
      (2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + (-(2 * a * H)) ^ 2 * μ ^ 2) / (μ * H) =
        2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ := by
    calc
      (2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + (-(2 * a * H)) ^ 2 * μ ^ 2) / (μ * H) =
          ((μ * H) * (2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ)) / (μ * H) := by ring
      _ = 2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ :=
          mul_div_cancel_left₀ _ (mul_ne_zero hμ.ne' hH.ne)
  have hcoeff : 2 * ⟪u - d, K⟫_ℝ =
      (‖r‖ / (a - ‖r‖)) * (‖K‖ ^ 2 / (μ * H)) := by
    rw [inner_sub_left, huK, hdK, inner_self_lenzVec, hK_sq, hk_eq, hdiv]
    field_simp [har_ne]; ring
  change EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) u = _
  rw [reflection_mk'_orthogonal_singleton hK_ne, hcoeff]
  have hcancel :
      ((‖r‖ / (a - ‖r‖)) * (‖K‖ ^ 2 / (μ * H)) / ‖K‖ ^ 2) * (μ * H) =
        ‖r‖ / (a - ‖r‖) := by
    field_simp [hμ.ne', hH.ne, har_ne, hK_pos.ne']; exact div_self hH.ne
  conv_lhs => rhs; rw [hK_t]
  rw [smul_smul, ← hK_t, hcancel]; dsimp [u]; rw [dualEllipseSecondFocus_def]

/-- Vector displacement `v - r = (‖r‖ / (a - ‖r‖)) • (r - t)` for `0 < ‖r‖ < a`. -/
theorem reflection_keplerDirectrix_dualFocus_sub_self {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hr : r ≠ 0) (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    let H := keplerEnergy μ k r p
    let a := keplerSemiMajorAxis μ k r p
    EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) - r =
      (‖r‖ / (a - ‖r‖)) • (r - reflectedFocus k H r p) := by
  intro H a
  have har_ne : a - ‖r‖ ≠ 0 := by linarith
  rw [reflection_keplerDirectrix_dualFocus hμ hr hH hlt]
  have hsplit : (a / (a - ‖r‖)) • r - r = (‖r‖ / (a - ‖r‖)) • r := by
    have hc : a / (a - ‖r‖) - 1 = ‖r‖ / (a - ‖r‖) := by field_simp [har_ne]; ring
    rw [← hc, sub_smul, one_smul]
  rw [sub_right_comm, hsplit, ← smul_sub]

/-- Constant radius `‖v - r‖ = (2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖)` along the dual director circle
`C` (`0 < ‖r‖ < a`). -/
theorem norm_reflection_keplerDirectrix_dualFocus_sub_self {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hr : r ≠ 0) (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    let a := keplerSemiMajorAxis μ k r p
    ‖EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) - r‖ =
      (2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖) := by
  intro a
  have har_pos : 0 < a - ‖r‖ := by linarith
  rw [reflection_keplerDirectrix_dualFocus_sub_self hμ hr hH hlt, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) har_pos.le), norm_sub_rev,
    norm_reflectedFocus_sub_self hμ.le hr hH, two_mul_keplerSemiMajorAxis]
  ring

/-- **Dual ellipse tangency and eccentricity theorem (Section 4).** For `0 < μ`,
`L = angularMomentumVec r p ≠ 0`, `H = keplerEnergy μ k r p < 0`, and `‖r‖ < a`, the directrix
`D ⊓ P.toAffineSubspace` in the orbital plane `P = orbitalPlane L` is a planar tangent line to
the dual ellipse `E` with foci `r` and `u = (a / (a - ‖r‖)) • r`, major axis
`(2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖)`, and eccentricity `‖r‖ / (2 * a - ‖r‖)`. -/
theorem isPlanarTangentLine_keplerDirectrix_dualEllipse {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0)
    (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    let a := keplerSemiMajorAxis μ k r p
    let u := dualEllipseSecondFocus a r
    let A_dual := (2 * a - ‖r‖) * ‖r‖ / (2 * (a - ‖r‖))
    let P := orbitalPlane (angularMomentumVec r p)
    EuclideanGeometry.IsPlanarTangentLine P
      (keplerDirectrix μ k r p ⊓ P.toAffineSubspace)
      ((P : Set ℝ³) ∩ EuclideanGeometry.bifocalEllipse r u A_dual) ∧
    (dist r u / 2) / A_dual = ‖r‖ / (2 * a - ‖r‖) := by
  intro a u A_dual P
  have hr : r ≠ 0 := EuclideanSpace.cross3_ne_zero_left_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have har_pos : 0 < a - ‖r‖ := by linarith
  have hrP : r ∈ P := (mem_orbitalPlane_iff.mpr
    (by rw [angularMomentumVec_apply]; exact EuclideanSpace.inner_cross3_left_self r p))
  have huP : u ∈ P := P.smul_mem _ hrP
  have hdist_ru : dist r u = ‖r‖ ^ 2 / (a - ‖r‖) := by
    dsimp [u]; rw [dualEllipseSecondFocus_def, dist_eq_norm]
    have hsub : r - (a / (a - ‖r‖)) • r = (-(‖r‖ / (a - ‖r‖))) • r := by
      have hc : 1 - a / (a - ‖r‖) = -(‖r‖ / (a - ‖r‖)) := by field_simp [har_pos.ne']; ring
      rw [← hc, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hr_pos har_pos)]
    ring
  have h2A : 2 * A_dual = (2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖) := by
    dsimp [A_dual]; field_simp [har_pos.ne']
  have hdist_lt : dist r u < 2 * A_dual := by
    rw [hdist_ru, h2A, div_lt_div_iff_of_pos_right har_pos]
    nlinarith
  have hv_memP : EuclideanGeometry.reflection (keplerDirectrix μ k r p) u ∈ P := by
    rw [reflection_keplerDirectrix_dualFocus hμ hr hH hlt]
    exact P.sub_mem (P.smul_mem _ hrP) (P.smul_mem _ (mem_orbitalPlane_reflectedFocus k _ r p))
  have hv_dist :
      dist (EuclideanGeometry.reflection (keplerDirectrix μ k r p) u) r = 2 * A_dual := by
    rw [dist_eq_norm, norm_reflection_keplerDirectrix_dualFocus_sub_self hμ hr hH hlt, h2A]
  refine ⟨?_, ?_⟩
  · exact EuclideanGeometry.isPlanarTangentLine_mk'_orthogonal_inf_of_reflection_mem_sphere
      P (finrank_orbitalPlane hL) hrP huP hdist_lt hv_memP hv_dist
  · rw [hdist_ru]; dsimp [A_dual]
    have h2ar_ne : 2 * a - ‖r‖ ≠ 0 := by linarith
    field_simp [hr_pos.ne', har_pos.ne', h2ar_ne]

/-- **Bounded complement of directrices in `P` (`0 < ‖r‖ < a`).** In any two-dimensional plane `P`
containing `r` (`0 < ‖r‖ < a`), the points of `P` lying on no directrix
`AffineSubspace.mk' (((‖r‖ * k * μ + ⟪r, K⟫_ℝ) / ‖K‖ ^ 2) • K) (ℝ ∙ K)ᗮ` of the Kepler family
(`t ∈ P ∩ Metric.sphere r (2 * a - ‖r‖)`, `K = (μ * (-k / (2 * a))) • t`) form precisely the
bounded open bifocal interior `P ∩ bifocalInterior r u A_dual`. -/
theorem compl_biUnion_keplerDirectrix_eq_dualInterior {μ k a : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (P : Submodule ℝ ℝ³) (hP : Module.finrank ℝ P = 2) {r : ℝ³} (hrP : r ∈ P) (hr0 : r ≠ 0)
    (hlt : ‖r‖ < a) :
    let H := -k / (2 * a)
    let u := dualEllipseSecondFocus a r
    let A_dual := (2 * a - ‖r‖) * ‖r‖ / (2 * (a - ‖r‖))
    {q : P | ∀ t : ℝ³, t ∈ P → t ∈ Metric.sphere r (2 * a - ‖r‖) →
      let K := (μ * H) • t
      let d := ((‖r‖ * k * μ + ⟪r, K⟫_ℝ) / ‖K‖ ^ 2) • K
      (q : ℝ³) ∉ AffineSubspace.mk' d (ℝ ∙ K)ᗮ} =
    {q : P | (q : ℝ³) ∈ EuclideanGeometry.bifocalInterior r u A_dual} := by
  intro H u A_dual
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have ha_pos : 0 < a := lt_trans hr_pos hlt
  have har_pos : 0 < a - ‖r‖ := sub_pos.mpr hlt
  have hH_neg : H < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have h2A : 2 * A_dual = (2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖) := by
    dsimp [A_dual]; field_simp [har_pos.ne']
  have hdist_ru : dist r u = ‖r‖ ^ 2 / (a - ‖r‖) := by
    dsimp [u]; rw [dualEllipseSecondFocus_def, dist_eq_norm]
    have hsub : r - (a / (a - ‖r‖)) • r = (-(‖r‖ / (a - ‖r‖))) • r := by
      have hc : 1 - a / (a - ‖r‖) = -(‖r‖ / (a - ‖r‖)) := by field_simp [har_pos.ne']; ring
      rw [← hc, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hr_pos har_pos)]
    ring
  have hdist_lt : dist r u < 2 * A_dual := by
    rw [hdist_ru, h2A, div_lt_div_iff_of_pos_right har_pos]; nlinarith
  have hrefl_t : ∀ t : ℝ³, t ∈ Metric.sphere r (2 * a - ‖r‖) →
      let K := (μ * H) • t
      let d := ((‖r‖ * k * μ + ⟪r, K⟫_ℝ) / ‖K‖ ^ 2) • K
      EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) u =
        (a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • t := by
    intro t ht_sph K d
    have htr : ‖t - r‖ = 2 * a - ‖r‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht_sph
    have ht_pos : 0 < ‖t‖ := by
      have hle : 2 * a - ‖r‖ ≤ ‖t‖ + ‖r‖ := by
        rw [← htr, sub_eq_add_neg]; simpa using norm_add_le t (-r)
      linarith
    have hK_ne : K ≠ 0 := smul_ne_zero (mul_ne_zero hμ.ne' hH_neg.ne)
      (norm_ne_zero_iff.mp ht_pos.ne')
    have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK_ne
    have hK_sq : ‖K‖ ^ 2 = (μ * H) ^ 2 * ‖t‖ ^ 2 := by
      dsimp [K]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have ht_sq : ‖t‖ ^ 2 = 2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖ := by
      have h1 : ‖t - r‖ ^ 2 = ‖t‖ ^ 2 - 2 * ⟪t, r⟫_ℝ + ‖r‖ ^ 2 := norm_sub_sq_real t r
      rw [htr] at h1; linarith
    have huK : ⟪u, K⟫_ℝ = (a * (μ * H) / (a - ‖r‖)) * ⟪t, r⟫_ℝ := by
      dsimp [u, K]; rw [dualEllipseSecondFocus_def, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm r t]; ring
    have hdK : ⟪d, K⟫_ℝ = ‖r‖ * k * μ + ⟪r, K⟫_ℝ := by
      dsimp [d]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos hK_pos).ne']
    have hrK : ⟪r, K⟫_ℝ = (μ * H) * ⟪t, r⟫_ℝ := by
      dsimp [K]; rw [real_inner_smul_right, real_inner_comm r t]
    have hk_eq : k = -(2 * a * H) := by
      have h1 : 2 * a * H = -k := by dsimp [H]; field_simp [ha_pos.ne']
      linarith
    have hdiv :
        ((μ * H) ^ 2 * (2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖)) / (μ * H) =
          (μ * H) * (2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖) := by
      calc
        ((μ * H) ^ 2 * (2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖)) / (μ * H) =
            ((μ * H) * ((μ * H) * (2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖))) / (μ * H) := by ring
        _ = (μ * H) * (2 * ⟪t, r⟫_ℝ + 4 * a ^ 2 - 4 * a * ‖r‖) :=
            mul_div_cancel_left₀ _ (mul_ne_zero hμ.ne' hH_neg.ne)
    have hcoeff : 2 * ⟪u - d, K⟫_ℝ = (‖r‖ / (a - ‖r‖)) * (‖K‖ ^ 2 / (μ * H)) := by
      rw [inner_sub_left, huK, hdK, hrK, hK_sq, ht_sq, hk_eq, hdiv]
      field_simp [har_pos.ne']; ring
    rw [reflection_mk'_orthogonal_singleton hK_ne, hcoeff, smul_smul]
    have hcancel :
        ((‖r‖ / (a - ‖r‖)) * (‖K‖ ^ 2 / (μ * H)) / ‖K‖ ^ 2) * (μ * H) =
          ‖r‖ / (a - ‖r‖) := by
      field_simp [hμ.ne', hH_neg.ne, har_pos.ne', hK_pos.ne']
    rw [hcancel]; dsimp [u]; rw [dualEllipseSecondFocus_def]
  rw [← EuclideanGeometry.compl_biUnion_perpBisector_eq_bifocalInterior P hP hrP hdist_lt]
  ext q; simp only [Set.mem_ofPred_eq]
  constructor
  · intro hnot v hvP hv_dist
    have hv_sub : ‖v - r‖ = 2 * A_dual := by rwa [← dist_eq_norm]
    set t : ℝ³ := r - ((a - ‖r‖) / ‖r‖) • (v - r)
    have htP : t ∈ P := P.sub_mem hrP (P.smul_mem _ (P.sub_mem hvP hrP))
    have ht_sph : t ∈ Metric.sphere r (2 * a - ‖r‖) := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : t - r = (-((a - ‖r‖) / ‖r‖)) • (v - r) := by dsimp [t]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos har_pos hr_pos), hv_sub,
        h2A]
      field_simp [hr_pos.ne', har_pos.ne']
    have hv_eq_refl :
        EuclideanGeometry.reflection
          (AffineSubspace.mk'
            (((‖r‖ * k * μ + ⟪r, (μ * H) • t⟫_ℝ) / ‖(μ * H) • t‖ ^ 2) • ((μ * H) • t))
            (ℝ ∙ ((μ * H) • t))ᗮ) u = v := by
      rw [hrefl_t t ht_sph]; dsimp [t]
      have hc1 : ‖r‖ / (a - ‖r‖) * ((a - ‖r‖) / ‖r‖) = 1 := by
        field_simp [hr_pos.ne', har_pos.ne']
      have hc2 : a / (a - ‖r‖) - ‖r‖ / (a - ‖r‖) = 1 := by
        rw [← sub_div, div_self har_pos.ne']
      rw [smul_sub, smul_smul, hc1, one_smul, sub_sub_eq_add_sub, add_sub_right_comm, ← sub_smul,
        hc2, one_smul, add_sub_cancel]
    have hu_notMem :
        u ∉ AffineSubspace.mk'
          (((‖r‖ * k * μ + ⟪r, (μ * H) • t⟫_ℝ) / ‖(μ * H) • t‖ ^ 2) • ((μ * H) • t))
          (ℝ ∙ ((μ * H) • t))ᗮ := fun huH ↦ by
      have heq :
          EuclideanGeometry.reflection
            (AffineSubspace.mk'
              (((‖r‖ * k * μ + ⟪r, (μ * H) • t⟫_ℝ) / ‖(μ * H) • t‖ ^ 2) • ((μ * H) • t))
              (ℝ ∙ ((μ * H) • t))ᗮ) u = u :=
        (EuclideanGeometry.reflection_eq_self_iff u).mpr huH
      rw [heq] at hv_eq_refl; rw [← hv_eq_refl, dist_comm] at hv_dist; linarith
    have hperp_eq := EuclideanGeometry.perpBisector_self_reflection_mk'_orthogonal hu_notMem
    rw [hv_eq_refl] at hperp_eq
    rw [hperp_eq]
    exact hnot t htP ht_sph
  · intro hnot t htP ht_sph
    set K := (μ * H) • t
    set d := ((‖r‖ * k * μ + ⟪r, K⟫_ℝ) / ‖K‖ ^ 2) • K
    set v := EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) u
    have hv_eq : v = (a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • t := hrefl_t t ht_sph
    have hvP : v ∈ P := by rw [hv_eq]; exact P.sub_mem (P.smul_mem _ hrP) (P.smul_mem _ htP)
    have hv_dist : dist v r = 2 * A_dual := by
      rw [dist_eq_norm, hv_eq]
      have hsub : (a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • t - r =
          (‖r‖ / (a - ‖r‖)) • (r - t) := by
        have hc : a / (a - ‖r‖) - 1 = ‖r‖ / (a - ‖r‖) := by field_simp [har_pos.ne']; ring
        rw [sub_right_comm, ← hc]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos har_pos), norm_sub_rev,
        show ‖t - r‖ = 2 * a - ‖r‖ by simpa [Metric.mem_sphere, dist_eq_norm] using ht_sph, h2A]
      ring
    have hu_notMem : u ∉ AffineSubspace.mk' d (ℝ ∙ K)ᗮ := fun huH ↦ by
      have heq : v = u := (EuclideanGeometry.reflection_eq_self_iff u).mpr huH
      rw [heq, dist_comm] at hv_dist; linarith
    rw [← EuclideanGeometry.perpBisector_self_reflection_mk'_orthogonal hu_notMem]
    exact hnot v hvP hv_dist

/-! ### Directrix of the Dual Curve and Parabolic / Hyperbolic Regimes (Remark) -/

/-- **Directrix `D` of the dual ellipse `E` (Section 4 Remark).** For `0 < ‖r‖ < a`, the
directrix of `E` with respect to the focus `r` is `-((2 * a - ‖r‖) / ‖r‖) • r + rᗮ`, and `E`
is characterized by `dist q r = (‖r‖ / (2 * a - ‖r‖)) * Metric.infDist q D`. -/
theorem dualEllipse_directrix_eq {a : ℝ} {r : ℝ³} (hr0 : r ≠ 0) (hlt : ‖r‖ < a) (q : ℝ³) :
    let u := dualEllipseSecondFocus a r
    let A_dual := (2 * a - ‖r‖) * ‖r‖ / (2 * (a - ‖r‖))
    let D := AffineSubspace.mk' (-((2 * a - ‖r‖) / ‖r‖) • r) (ℝ ∙ r)ᗮ
    q ∈ EuclideanGeometry.bifocalEllipse r u A_dual ↔
      dist q r = (‖r‖ / (2 * a - ‖r‖)) * Metric.infDist q D := by
  intro u A_dual D
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have har_pos : 0 < a - ‖r‖ := sub_pos.mpr hlt
  have h2ar_pos : 0 < 2 * a - ‖r‖ := by linarith
  have hur : u - r = (‖r‖ / (a - ‖r‖)) • r := by
    dsimp [u]; rw [dualEllipseSecondFocus_def]
    have hc : a / (a - ‖r‖) - 1 = ‖r‖ / (a - ‖r‖) := by field_simp [har_pos.ne']; ring
    rw [← hc, sub_smul, one_smul]
  have hru_ne : r ≠ u := fun h ↦ by
    have h0 : u - r = 0 := sub_eq_zero.mpr h.symm
    rw [hur, smul_eq_zero] at h0
    exact (div_pos hr_pos har_pos).ne' (h0.resolve_right hr0)
  have hdist_ru : dist r u = ‖r‖ ^ 2 / (a - ‖r‖) := by
    rw [dist_comm, dist_eq_norm, hur, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos har_pos)]; ring
  have h2A : 2 * A_dual = (2 * a - ‖r‖) * ‖r‖ / (a - ‖r‖) := by
    dsimp [A_dual]; field_simp [har_pos.ne']
  have hdist_lt : dist r u < 2 * A_dual := by
    rw [hdist_ru, h2A, div_lt_div_iff_of_pos_right har_pos]; nlinarith
  have hfd := EuclideanGeometry.mem_bifocalEllipse_iff_focus_directrix hru_ne hdist_lt q
  dsimp only at hfd
  have hc_eq : dist r u / 2 = ‖r‖ ^ 2 / (2 * (a - ‖r‖)) := by
    rw [hdist_ru]; field_simp [har_pos.ne']
  have he_eq : (dist r u / 2) / A_dual = ‖r‖ / (2 * a - ‖r‖) := by
    rw [hc_eq]; dsimp [A_dual]; field_simp [hr_pos.ne', har_pos.ne', h2ar_pos.ne']
  have hd₁_eq :
      r - ((A_dual ^ 2 - (dist r u / 2) ^ 2) / (2 * (dist r u / 2) ^ 2)) • (u - r) =
        -((2 * a - ‖r‖) / ‖r‖) • r := by
    rw [hc_eq, hur, smul_smul]; dsimp [A_dual]
    have hcoeff :
        (((2 * a - ‖r‖) * ‖r‖ / (2 * (a - ‖r‖))) ^ 2 - (‖r‖ ^ 2 / (2 * (a - ‖r‖))) ^ 2) /
            (2 * (‖r‖ ^ 2 / (2 * (a - ‖r‖))) ^ 2) * (‖r‖ / (a - ‖r‖)) =
          2 * a / ‖r‖ := by
      field_simp [hr_pos.ne', har_pos.ne']; ring
    rw [hcoeff]
    have hsub : r - (2 * a / ‖r‖) • r = -((2 * a - ‖r‖) / ‖r‖) • r := by
      have hc : 1 - 2 * a / ‖r‖ = -((2 * a - ‖r‖) / ‖r‖) := by field_simp [hr_pos.ne']; ring
      rw [← hc, sub_smul, one_smul]
    exact hsub
  have hdir_eq : (ℝ ∙ (u - r))ᗮ = (ℝ ∙ r)ᗮ := by
    rw [hur, Submodule.span_singleton_smul_eq (div_pos hr_pos har_pos).ne'.isUnit]
  have hD_eq :
      AffineSubspace.mk'
        (r - ((A_dual ^ 2 - (dist r u / 2) ^ 2) / (2 * (dist r u / 2) ^ 2)) • (u - r))
        (ℝ ∙ (u - r))ᗮ = D := by
    rw [hd₁_eq, hdir_eq]
  rw [hfd, he_eq, hD_eq]

/-- **Parabolic (`‖r‖ = a`, `e = 1`) and hyperbolic (`a < ‖r‖ < 2 * a`, `e > 1`) transitions
(Section 4 Remark).**
1. When `‖r‖ = a` (`0 < μ`, `0 < k`, `H = -k / (2 * a)`), for every
   `t ∈ Metric.sphere r (2 * a - ‖r‖)` with `t ≠ 0` (`K = (μ * H) • t`), the orthogonal
   reflection of `r` in the directrix
   `D = AffineSubspace.mk' (((⟪r, K⟫_ℝ + a * k * μ) / ‖K‖ ^ 2) • K) (ℝ ∙ K)ᗮ` lies on the
   parabola directrix `AffineSubspace.mk' (-r) (ℝ ∙ r)ᗮ`.
2. When `a < ‖r‖ < 2 * a`, for every negative-energy Kepler state `(r, p)` with `K ≠ 0`, the
   reflection `v = reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r)` satisfies
   `v - r = (‖r‖ / (a - ‖r‖)) • (r - t)` and `‖v - r‖ = (2 * a - ‖r‖) * ‖r‖ / (‖r‖ - a)`, matching
   the hyperbola of foci `r`, `u`, transverse axis `(2 * a - ‖r‖) * ‖r‖ / (‖r‖ - a)`, eccentricity
   `‖r‖ / (2 * a - ‖r‖) > 1`, and directrix `-((2 * a - ‖r‖) / ‖r‖) • r + rᗮ`. -/
theorem dualCurve_parabola_and_hyperbola :
    (∀ {μ k a : ℝ} {r t : ℝ³}, 0 < μ → 0 < k → 0 < a → ‖r‖ = a →
      t ∈ Metric.sphere r (2 * a - ‖r‖) → t ≠ 0 →
      let H := -k / (2 * a)
      let K := (μ * H) • t
      let d := ((⟪r, K⟫_ℝ + a * k * μ) / ‖K‖ ^ 2) • K
      EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) r ∈
        AffineSubspace.mk' (-r) (ℝ ∙ r)ᗮ) ∧
    (∀ {μ k : ℝ} {r p : ℝ³}, 0 < μ → r ≠ 0 →
      keplerEnergy μ k r p < 0 →
      keplerSemiMajorAxis μ k r p < ‖r‖ →
      ‖r‖ < 2 * keplerSemiMajorAxis μ k r p →
      lenzVec μ k r p ≠ 0 →
      let H := keplerEnergy μ k r p
      let a := keplerSemiMajorAxis μ k r p
      EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) - r =
        (‖r‖ / (a - ‖r‖)) • (r - reflectedFocus k H r p) ∧
      ‖EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) - r‖ =
        (2 * a - ‖r‖) * ‖r‖ / (‖r‖ - a) ∧
      1 < ‖r‖ / (2 * a - ‖r‖)) := by
  refine ⟨?_, ?_⟩
  · intro μ k a r t hμ hk ha hr_eq ht_sph ht0 H K d
    have hH_neg : H < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hK_ne : K ≠ 0 := smul_ne_zero (mul_ne_zero hμ.ne' hH_neg.ne) ht0
    have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK_ne
    have htr : ‖t - r‖ = a := by
      have h1 : ‖t - r‖ = 2 * a - ‖r‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht_sph
      linarith
    have ht_sq : ‖t‖ ^ 2 = 2 * ⟪t, r⟫_ℝ := by
      have h1 : ‖t - r‖ ^ 2 = ‖t‖ ^ 2 - 2 * ⟪t, r⟫_ℝ + ‖r‖ ^ 2 := norm_sub_sq_real t r
      rw [htr, hr_eq] at h1; linarith
    have hK_sq : ‖K‖ ^ 2 = -(k * μ / a) * ⟪r, K⟫_ℝ := by
      have h1 : ‖K‖ ^ 2 = (μ * H) ^ 2 * ‖t‖ ^ 2 := by
        dsimp [K]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h2 : ⟪r, K⟫_ℝ = (μ * H) * ⟪t, r⟫_ℝ := by
        dsimp [K]; rw [real_inner_smul_right, real_inner_comm r t]
      rw [h1, ht_sq, h2]; dsimp [H]
      field_simp [hμ.ne', hk.ne', ha.ne']
    have hdK : ⟪d, K⟫_ℝ = ⟪r, K⟫_ℝ + a * k * μ := by
      dsimp [d]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos hK_pos).ne']
    have hrefl :
        EuclideanGeometry.reflection (AffineSubspace.mk' d (ℝ ∙ K)ᗮ) r =
          r + (2 * a * k * μ / ‖K‖ ^ 2) • K := by
      rw [reflection_mk'_orthogonal_singleton hK_ne, inner_sub_left, hdK, sub_eq_add_neg,
        ← neg_smul]
      congr 1; congr 1; ring
    rw [hrefl, AffineSubspace.mem_mk', vsub_eq_sub, sub_neg_eq_add,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hr_eq]
    have hrK : ⟪r, K⟫_ℝ = -(a / (k * μ)) * ‖K‖ ^ 2 := by
      rw [hK_sq]; field_simp [hμ.ne', hk.ne', ha.ne']
    rw [hrK]; field_simp [hμ.ne', hk.ne', hK_pos.ne']; ring
  · intro μ k r p hμ hr hH hgt hlt2 hK H a
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have har_ne : a - ‖r‖ ≠ 0 := by linarith
    have hK_pos : 0 < ‖lenzVec μ k r p‖ := norm_pos_iff.mpr hK
    have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
    have ha_pos : 0 < a := keplerSemiMajorAxis_pos hμ.le hr hH
    have ha_H : 2 * a = -k / H := two_mul_keplerSemiMajorAxis μ k r p
    have hK_t : lenzVec μ k r p = (μ * H) • reflectedFocus k H r p := by
      by_cases hp : p = 0
      · subst hp
        have hH0 : H = -k / ‖r‖ := by dsimp [H]; rw [keplerEnergy_apply]; simp; ring
        have hc1 : -k / (‖r‖ * H) = 1 := by
          rw [hH0]; field_simp [hk.ne', hr_pos.ne']
        have hrefl0 : reflectedFocus k H r 0 = fallCircleProj k H r := by
          rw [reflectedFocus_def, EuclideanGeometry.reflection_eq_self_iff,
            orbitTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
          exact ⟨0, by rw [zero_smul, fallCircleProj_apply, hc1, one_smul, sub_self]⟩
        rw [hrefl0, fallCircleProj_apply, smul_smul, lenzVec_apply,
          EuclideanSpace.cross3_zero_left, zero_sub, ← neg_smul]
        congr 1
        have hscal : -(k * μ / ‖r‖) = μ * H * (-k / (‖r‖ * H)) := by
          rw [hH0]; field_simp [hμ.ne', hk.ne', hr_pos.ne']
        exact hscal
      · rw [reflectedFocus_eq_lenzVec_div hμ.ne' hr hp hH.ne, smul_smul,
          mul_one_div_cancel (mul_ne_zero hμ.ne' hH.ne), one_smul]
    have huK : ⟪dualEllipseSecondFocus a r, lenzVec μ k r p⟫_ℝ =
        a * (‖angularMomentumVec r p‖ ^ 2 - k * μ * ‖r‖) / (a - ‖r‖) := by
      rw [dualEllipseSecondFocus_def, real_inner_smul_left, inner_self_lenzVec,
        angularMomentumVec_apply]; ring
    have hdK :
        ⟪keplerDirectrixOrigin μ k r p, lenzVec μ k r p⟫_ℝ = ‖angularMomentumVec r p‖ ^ 2 := by
      rw [keplerDirectrixOrigin_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos hK_pos).ne']
    have hK_sq : ‖lenzVec μ k r p‖ ^ 2 =
        2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + k ^ 2 * μ ^ 2 :=
      norm_lenzVec_sq hμ.ne' k hr p
    have hk_eq : k = -(2 * a * H) := by
      have h1 : 2 * a * H = -k := (eq_div_iff hH.ne).mp ha_H; linarith
    have hdiv :
        (2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + (-(2 * a * H)) ^ 2 * μ ^ 2) / (μ * H) =
          2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ := by
      calc
        (2 * μ * H * ‖angularMomentumVec r p‖ ^ 2 + (-(2 * a * H)) ^ 2 * μ ^ 2) / (μ * H) =
            ((μ * H) * (2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ)) / (μ * H) := by ring
        _ = 2 * ‖angularMomentumVec r p‖ ^ 2 + 4 * a ^ 2 * H * μ :=
            mul_div_cancel_left₀ _ (mul_ne_zero hμ.ne' hH.ne)
    have hcoeff : 2 * ⟪dualEllipseSecondFocus a r - keplerDirectrixOrigin μ k r p,
        lenzVec μ k r p⟫_ℝ = (‖r‖ / (a - ‖r‖)) * (‖lenzVec μ k r p‖ ^ 2 / (μ * H)) := by
      rw [inner_sub_left, huK, hdK, hK_sq, hk_eq, hdiv]
      field_simp [har_ne]; ring
    have hv_eq :
        EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) =
          (a / (a - ‖r‖)) • r - (‖r‖ / (a - ‖r‖)) • reflectedFocus k H r p := by
      change EuclideanGeometry.reflection
        (AffineSubspace.mk' (keplerDirectrixOrigin μ k r p) (ℝ ∙ lenzVec μ k r p)ᗮ)
        (dualEllipseSecondFocus a r) = _
      rw [reflection_mk'_orthogonal_singleton hK, hcoeff]
      have hcancel :
          ((‖r‖ / (a - ‖r‖)) * (‖lenzVec μ k r p‖ ^ 2 / (μ * H)) / ‖lenzVec μ k r p‖ ^ 2) *
            (μ * H) = ‖r‖ / (a - ‖r‖) := by
        field_simp [hμ.ne', hH.ne, har_ne, hK_pos.ne']; exact div_self hH.ne
      conv_lhs => rhs; rw [hK_t]
      rw [smul_smul, ← hK_t, hcancel, dualEllipseSecondFocus_def]
    have hv_sub :
        EuclideanGeometry.reflection (keplerDirectrix μ k r p) (dualEllipseSecondFocus a r) - r =
          (‖r‖ / (a - ‖r‖)) • (r - reflectedFocus k H r p) := by
      rw [hv_eq]
      have hsplit : (a / (a - ‖r‖)) • r - r = (‖r‖ / (a - ‖r‖)) • r := by
        have hc : a / (a - ‖r‖) - 1 = ‖r‖ / (a - ‖r‖) := by field_simp [har_ne]; ring
        rw [← hc, sub_smul, one_smul]
      rw [sub_right_comm, hsplit, ← smul_sub]
    have h2ar_pos : 0 < 2 * a - ‖r‖ := sub_pos.mpr hlt2
    refine ⟨hv_sub, ?_, (one_lt_div h2ar_pos).mpr (by linarith)⟩
    rw [hv_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos,
      abs_of_neg (sub_neg.mpr hgt), norm_sub_rev, norm_reflectedFocus_sub_self hμ.le hr hH,
      two_mul_keplerSemiMajorAxis, neg_sub]
    ring

end Dynamics

end Papers.arxiv_2502_21222
