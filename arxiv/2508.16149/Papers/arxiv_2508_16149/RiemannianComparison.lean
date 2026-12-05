module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16149.ToponogovHinge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Strong Geodesic Convexity of Balls and Boundary Comparison Estimates

Formalizes in Lean with standard axioms strong geodesic convexity of metric balls within the
support radius, the midpoint reflection distance inequality across a sphere, inward radial gradient
negativity on a ball boundary, and the spherical cotangent inequality from Jongmin Lee and Sungkyu
Jung, *General M-estimators of location on Riemannian manifolds: existence and uniqueness*
(`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt`,
  `Papers.arxiv_2508_16149.existsUnique_minimizing_geodesic_mem_ball`:
  strong geodesic convexity of `Metric.ball p₀ r` within the support radius.
- `Papers.arxiv_2508_16149.dist_reflection_lt_of_mem_ball`:
  midpoint reflection distance inequality across a sphere (`lem:contain:ball`, Step 2).
- `Papers.arxiv_2508_16149.inner_mgradient_dist_curveVelocity_neg_at_sphere`:
  inward boundary radial gradient sign (`lem:contain:ball`, Step 3).
- `Papers.arxiv_2508_16149.cot_mul_sqrt_gt_neg_tan_mul_cos`:
  spherical cotangent inequality (`thm:unique:pop`).

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Lemma 2 (`\label{lem:contain:ball}`, Steps 2–3): `dist_reflection_lt_of_mem_ball`,
  `inner_mgradient_dist_curveVelocity_neg_at_sphere`.
- Section 3, Theorem 2 (`\label{thm:unique:pop}`, strong convexity of `B_r(p₀)` and
  `\label{ineq:central:positive}`): `existsUnique_minimizing_geodesic_mem_ball`,
  `cot_mul_sqrt_gt_neg_tan_mul_cos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

/-! ### 1. Strong Geodesic Convexity of Balls -/

section GeodesicConvexity

private theorem sqrt_mul_le_pi_div_two {Δ r : ℝ} (hΔ : 0 < Δ)
    (hr : r ≤ Real.pi / (2 * Real.sqrt Δ)) :
    Real.sqrt Δ * r ≤ Real.pi / 2 := by
  have h1 := hr; rw [le_div_iff₀' (mul_pos zero_lt_two (Real.sqrt_pos.mpr hΔ))] at h1; linarith

private theorem sturm_potential_two_point_le {b L u0 uL : ℝ} (hL : 0 < L)
    (hL_bound : 0 < b → L < Real.pi / Real.sqrt b) {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L))
    (hu_ode : ∀ t ∈ Ioo 0 L,
      (if 0 < b then b else if b = 0 then 2 else 0) ≤ deriv (deriv u) t + b * u t)
    (hu0 : u 0 = u0) (huL : u L = uL) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (0 < b →
      ((1 - u0) * Real.sin (Real.sqrt b * (L - t)) +
        (1 - uL) * Real.sin (Real.sqrt b * t)) /
        Real.sin (Real.sqrt b * L) ≤ 1 - u t) ∧
    (b = 0 → u t ≤ u0 + ((uL - u0) / L) * t + t * (t - L)) ∧
    (b < 0 →
      u t ≤ (u0 * Real.sinh (Real.sqrt (-b) * (L - t)) +
        uL * Real.sinh (Real.sqrt (-b) * t)) /
        Real.sinh (Real.sqrt (-b) * L)) := by
  refine ⟨fun hb_pos ↦ ?_, fun hb_zero ↦ ?_, fun hb_neg ↦ ?_⟩
  · have hω : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hsinL : 0 < Real.sin (Real.sqrt b * L) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hL) ((lt_div_iff₀' hω).mp (hL_bound hb_pos))
    let A : ℝ := 1 - u0
    let B : ℝ := ((1 - uL) - A * Real.cos (Real.sqrt b * L)) / Real.sin (Real.sqrt b * L)
    let f_mod : ℝ → ℝ := fun s ↦ A * Real.cos (Real.sqrt b * s) + B * Real.sin (Real.sqrt b * s)
    obtain ⟨humod_c2, humod_ode_raw⟩ := modelOneSubTrig_spec (Real.sqrt b) A B
    have hu_le := sturm_compare_le_model hL hL_bound hu_c2 humod_c2 (by simp [A, hu0])
      (by dsimp only [f_mod, B]; rw [huL, div_mul_cancel₀ _ hsinL.ne']; ring)
      (fun s hs ↦ by simpa only [hb_pos, ↓reduceIte] using hu_ode s hs)
      (fun s ↦ by have h1 := humod_ode_raw s; rw [Real.sq_sqrt hb_pos.le] at h1; exact h1) t ht
    have hfmod_eq : f_mod t =
        ((1 - u0) * Real.sin (Real.sqrt b * (L - t)) +
          (1 - uL) * Real.sin (Real.sqrt b * t)) / Real.sin (Real.sqrt b * L) := by
      dsimp only [f_mod, B, A]
      rw [show Real.sqrt b * (L - t) = Real.sqrt b * L - Real.sqrt b * t by ring, Real.sin_sub]
      field_simp [hsinL.ne']; ring
    change u t ≤ 1 - f_mod t at hu_le; linarith
  · subst hb_zero
    let u_mod : ℝ → ℝ := fun s ↦ u0 + ((uL - u0) / L) * s + s * (s - L)
    have humod_c2 : ContDiff ℝ 2 u_mod :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).add
        (contDiff_id.mul (contDiff_id.sub contDiff_const))
    have humod_d1 : ∀ s : ℝ, HasDerivAt u_mod ((uL - u0) / L + (2 * s - L)) s := fun s ↦ by
      refine ((((hasDerivAt_id' s).const_mul ((uL - u0) / L)).const_add u0).add
        ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const L))).congr_deriv ?_; ring
    have humod_ode : ∀ s : ℝ, deriv (deriv u_mod) s + 0 * u_mod s = 2 := fun s ↦ by
      rw [show deriv u_mod = fun z ↦ (uL - u0) / L + (2 * z - L) from
        funext fun z ↦ (humod_d1 z).deriv]
      have hd2 := (((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const L).const_add ((uL - u0) / L)
      simp [hd2.deriv]
    exact sturm_compare_le_model hL (fun h ↦ absurd h (lt_irrefl 0)) hu_c2 humod_c2
      (by simp [u_mod, hu0])
      (by dsimp only [u_mod]; rw [huL, div_mul_cancel₀ _ hL.ne']; ring)
      (fun s hs ↦ by simpa only [lt_irrefl, ↓reduceIte, zero_mul, add_zero] using hu_ode s hs)
      humod_ode t ht
  · have hω : 0 < Real.sqrt (-b) := Real.sqrt_pos.mpr (neg_pos.mpr hb_neg)
    have hsinhL : 0 < Real.sinh (Real.sqrt (-b) * L) := Real.sinh_pos_iff.mpr (mul_pos hω hL)
    let A : ℝ := u0
    let B : ℝ := (uL - A * Real.cosh (Real.sqrt (-b) * L)) / Real.sinh (Real.sqrt (-b) * L)
    let u_mod : ℝ → ℝ :=
      fun s ↦ A * Real.cosh (Real.sqrt (-b) * s) + B * Real.sinh (Real.sqrt (-b) * s)
    obtain ⟨humod_c2, humod_ode_raw⟩ := modelHyp_spec (Real.sqrt (-b)) A B
    have hu_le := sturm_compare_le_model hL (fun h ↦ absurd h hb_neg.not_gt) hu_c2 humod_c2
      (by simp [A, hu0])
      (by dsimp only [u_mod, B]; rw [huL, div_mul_cancel₀ _ hsinhL.ne']; ring)
      (fun s hs ↦ by simpa only [hb_neg.not_gt, hb_neg.ne, ↓reduceIte] using hu_ode s hs)
      (fun s ↦ by
        have h1 := humod_ode_raw s; rw [Real.sq_sqrt (neg_nonneg.mpr hb_neg.le)] at h1; linarith)
      t ht
    have humod_eq : u_mod t =
        (u0 * Real.sinh (Real.sqrt (-b) * (L - t)) +
          uL * Real.sinh (Real.sqrt (-b) * t)) / Real.sinh (Real.sqrt (-b) * L) := by
      dsimp only [u_mod, B, A]
      rw [show Real.sqrt (-b) * (L - t) = Real.sqrt (-b) * L - Real.sqrt (-b) * t by ring,
        Real.sinh_sub]
      field_simp [hsinhL.ne']; ring
    rwa [← humod_eq]

private theorem sturm_potential_chord_lt {b L r₁ : ℝ} (hL : 0 < L)
    (hL_bound : 0 < b → L < Real.pi / Real.sqrt b) (hr₁ : InRadialComparisonDomain b r₁)
    {u : ℝ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L))
    (hu_ode : ∀ t ∈ Ioo 0 L,
      (if 0 < b then b else if b = 0 then 2 else 0) ≤ deriv (deriv u) t + b * u t)
    (hu0 : u 0 < radialDistancePotential b r₁) (huL : u L < radialDistancePotential b r₁) :
    ∀ t ∈ Icc 0 L, u t < radialDistancePotential b r₁ := by
  intro t ht
  have hcomp := sturm_potential_two_point_le hL hL_bound hu_c2 hu_ode rfl rfl ht
  rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
  · have h1 := hcomp.1 hb_pos
    have hω : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hωL : Real.sqrt b * L < Real.pi := (lt_div_iff₀' hω).mp (hL_bound hb_pos)
    have hsinL : 0 < Real.sin (Real.sqrt b * L) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hL) hωL
    have hcos_pos : 0 < Real.cos (Real.sqrt b * r₁) := by
      simpa only [curvatureCosine_of_pos hb_pos] using hr₁.curvatureCosine_pos
    rw [radialDistancePotential_of_pos hb_pos] at hu0 huL ⊢
    have hmin : Real.cos (Real.sqrt b * r₁) < min (1 - u 0) (1 - u L) :=
      lt_min (by linarith) (by linarith)
    have hsin1_nn : 0 ≤ Real.sin (Real.sqrt b * (L - t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le (sub_nonneg.mpr ht.2))
        (by nlinarith [ht.1, hωL])
    have hsin2_nn : 0 ≤ Real.sin (Real.sqrt b * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le ht.1) (by nlinarith [ht.2, hωL])
    have hsin_sum : Real.sin (Real.sqrt b * L) ≤
        Real.sin (Real.sqrt b * (L - t)) + Real.sin (Real.sqrt b * t) := by
      rw [show Real.sqrt b * L = Real.sqrt b * (L - t) + Real.sqrt b * t by ring, Real.sin_add]
      nlinarith [Real.cos_le_one (Real.sqrt b * t), Real.cos_le_one (Real.sqrt b * (L - t))]
    have hgt : Real.cos (Real.sqrt b * r₁) <
        ((1 - u 0) * Real.sin (Real.sqrt b * (L - t)) +
          (1 - u L) * Real.sin (Real.sqrt b * t)) / Real.sin (Real.sqrt b * L) := by
      rw [lt_div_iff₀ hsinL]
      calc Real.cos (Real.sqrt b * r₁) * Real.sin (Real.sqrt b * L)
          ≤ Real.cos (Real.sqrt b * r₁) *
              (Real.sin (Real.sqrt b * (L - t)) + Real.sin (Real.sqrt b * t)) :=
            mul_le_mul_of_nonneg_left hsin_sum hcos_pos.le
        _ < min (1 - u 0) (1 - u L) *
              (Real.sin (Real.sqrt b * (L - t)) + Real.sin (Real.sqrt b * t)) :=
            mul_lt_mul_of_pos_right hmin (by linarith)
        _ ≤ (1 - u 0) * Real.sin (Real.sqrt b * (L - t)) +
              (1 - u L) * Real.sin (Real.sqrt b * t) := by
            nlinarith [min_le_left (1 - u 0) (1 - u L), min_le_right (1 - u 0) (1 - u L)]
    linarith
  · have h2 := hcomp.2.1 rfl
    have hquad_nonpos : t * (t - L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr ht.2)
    have hline_eq : u 0 + ((u L - u 0) / L) * t = (1 - t / L) * u 0 + (t / L) * u L := by
      field_simp [hL.ne']; ring
    have hline_lt : (1 - t / L) * u 0 + (t / L) * u L < radialDistancePotential 0 r₁ := by
      calc (1 - t / L) * u 0 + (t / L) * u L
          ≤ (1 - t / L) * max (u 0) (u L) + (t / L) * max (u 0) (u L) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _)
                (sub_nonneg.mpr ((div_le_one hL).mpr ht.2)))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg ht.1 hL.le))
        _ = max (u 0) (u L) := by ring
        _ < radialDistancePotential 0 r₁ := max_lt hu0 huL
    linarith
  · have h3 := hcomp.2.2 hb_neg
    have hω : 0 < Real.sqrt (-b) := Real.sqrt_pos.mpr (neg_pos.mpr hb_neg)
    have hsinhL : 0 < Real.sinh (Real.sqrt (-b) * L) := Real.sinh_pos_iff.mpr (mul_pos hω hL)
    have hsinh1_nn : 0 ≤ Real.sinh (Real.sqrt (-b) * (L - t)) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (sub_nonneg.mpr ht.2))
    have hsinh2_nn : 0 ≤ Real.sinh (Real.sqrt (-b) * t) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le ht.1)
    have hsinh_sum : Real.sinh (Real.sqrt (-b) * (L - t)) + Real.sinh (Real.sqrt (-b) * t) ≤
        Real.sinh (Real.sqrt (-b) * L) := by
      rw [show Real.sqrt (-b) * L = Real.sqrt (-b) * (L - t) + Real.sqrt (-b) * t by ring,
        Real.sinh_add]
      nlinarith [Real.one_le_cosh (Real.sqrt (-b) * t), Real.one_le_cosh (Real.sqrt (-b) * (L - t))]
    have hlt : (u 0 * Real.sinh (Real.sqrt (-b) * (L - t)) +
        u L * Real.sinh (Real.sqrt (-b) * t)) / Real.sinh (Real.sqrt (-b) * L) <
        radialDistancePotential b r₁ := by
      by_cases hmp : 0 < max (u 0) (u L)
      · rw [div_lt_iff₀ hsinhL]
        calc u 0 * Real.sinh (Real.sqrt (-b) * (L - t)) + u L * Real.sinh (Real.sqrt (-b) * t)
            ≤ max (u 0) (u L) *
                (Real.sinh (Real.sqrt (-b) * (L - t)) + Real.sinh (Real.sqrt (-b) * t)) := by
              nlinarith [le_max_left (u 0) (u L), le_max_right (u 0) (u L)]
          _ ≤ max (u 0) (u L) * Real.sinh (Real.sqrt (-b) * L) :=
              mul_le_mul_of_nonneg_left hsinh_sum hmp.le
          _ < radialDistancePotential b r₁ * Real.sinh (Real.sqrt (-b) * L) :=
              mul_lt_mul_of_pos_right (max_lt hu0 huL) hsinhL
      · push Not at hmp
        have hle0 : (u 0 * Real.sinh (Real.sqrt (-b) * (L - t)) +
            u L * Real.sinh (Real.sqrt (-b) * t)) / Real.sinh (Real.sqrt (-b) * L) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (by nlinarith [le_max_left (u 0) (u L), le_max_right (u 0) (u L)]) hsinhL.le
        exact hle0.trans_lt (radialDistancePotential_pos hr₁)
    exact h3.trans_lt hlt

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem ofReal_lt_inj_of_lt_two_mul {r R : ℝ} (hr : 0 < r)
    (hR : R < 2 * r) (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M) :
    ENNReal.ofReal R < injectivityRadius I M :=
  ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr)).mpr hR).trans_le hr_inj

/-- Any radius `r` bounded above by `supportRadiusC3OfBound I M Δ` satisfies
`ENNReal.ofReal (2 * r) ≤ injectivityRadius I M` and `0 < Δ → r ≤ π / (2 * √Δ)`. -/
theorem two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt {Δ r : ℝ}
    (hr₀ : ENNReal.ofReal r ≤ supportRadiusC3OfBound I M Δ) :
    ENNReal.ofReal (2 * r) ≤ injectivityRadius I M ∧
      (0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ)) := by
  have hmul2 : ENNReal.ofReal (2 * r) ≤ (2 : ℝ≥0∞) * supportRadiusC3OfBound I M Δ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hr₀ 2
  rw [supportRadiusC3OfBound_def, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul] at hmul2
  refine ⟨hmul2.trans (min_le_right _ _), fun hΔ_pos ↦ ?_⟩
  have hcurv := hmul2.trans (min_le_left _ _)
  simp only [hΔ_pos, ↓reduceIte] at hcurv
  have hle : 2 * r ≤ Real.pi / Real.sqrt Δ :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg Δ))).mp hcurv
  have hs_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  rw [le_div_iff₀' (mul_pos zero_lt_two hs_pos)]; rw [le_div_iff₀' hs_pos] at hle; linarith

/-- **Strong geodesic convexity of balls within the support radius.**
Suppose `IsSectionalCurvatureLe I M Δ`, `[CompleteSpace M]`, `[IsRiemannianManifold I M]`,
`[I.Boundaryless]`, `0 < r`, `ENNReal.ofReal (2 * r) ≤ injectivityRadius I M`, and
`0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ)`. Then for any distinct points
`x, y ∈ Metric.ball p₀ r`, there exists a unique unit tangent vector `v : TangentSpace I x`
(`‖v‖ = 1`) such that `riemannianExp I M x (dist x y • v) = y`, and the entire minimizing
geodesic segment `t ↦ riemannianExp I M x (t • v)` (`t ∈ [0, dist x y]`) stays inside
`Metric.ball p₀ r`. -/
theorem existsUnique_minimizing_geodesic_mem_ball [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {Δ r : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ))
    {p₀ x y : M} (hx : x ∈ Metric.ball p₀ r) (hy : y ∈ Metric.ball p₀ r) (hxy : x ≠ y) :
    ∃! v : TangentSpace I x, ‖v‖ = 1 ∧
      riemannianExp I M x (dist x y • v) = y ∧
      ∀ t ∈ Icc 0 (dist x y), riemannianExp I M x (t • v) ∈ Metric.ball p₀ r := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hy_lt : dist p₀ y < r := by simpa only [dist_comm] using Metric.mem_ball.mp hy
  set r₁ : ℝ := (max (dist p₀ x) (dist p₀ y) + r) / 2
  have hr₁_pos : 0 < r₁ := by
    have h0 : (0 : ℝ) ≤ max (dist p₀ x) (dist p₀ y) := le_max_of_le_left dist_nonneg
    dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r := by dsimp [r₁]; linarith [max_lt hx_lt hy_lt]
  have hx₁ : dist p₀ x < r₁ := by dsimp [r₁]; linarith [le_max_left (dist p₀ x) (dist p₀ y)]
  have hy₁ : dist p₀ y < r₁ := by dsimp [r₁]; linarith [le_max_right (dist p₀ x) (dist p₀ y)]
  have h2r₁_inj :=
    ofReal_lt_inj_of_lt_two_mul (I := I) (M := M) (R := 2 * r₁) hr (by linarith) hr_inj
  have hdom_r₁ : InRadialComparisonDomain Δ r₁ :=
    (inRadialComparisonDomain_iff Δ r₁).mpr ⟨hr₁_pos, fun hΔ_pos ↦ hr₁_lt.trans_le (hr_curv hΔ_pos)⟩
  have h2r₁_bound : 0 < Δ → 2 * r₁ < Real.pi / Real.sqrt Δ := fun hΔ_pos ↦ by
    have hs := Real.sqrt_pos.mpr hΔ_pos
    have h1 := sqrt_mul_le_pi_div_two hΔ_pos (hr_curv hΔ_pos)
    rw [lt_div_iff₀' hs]; nlinarith
  have hUx : IsNormalDomain I M x (Metric.ball 0 (2 * r₁)) :=
    isNormalDomain_ball_of_lt_inj (mul_pos zero_lt_two hr₁_pos) h2r₁_inj x
  have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 (2 * r₁)) :=
    isNormalDomain_ball_of_lt_inj (mul_pos zero_lt_two hr₁_pos) h2r₁_inj p₀
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hd_lt : dist x y < 2 * r₁ :=
    (dist_triangle x p₀ y).trans_lt (by rw [dist_comm x p₀]; linarith)
  have hy_ball_x : y ∈ Metric.ball x (2 * r₁) := by rw [Metric.mem_ball, dist_comm]; exact hd_lt
  obtain ⟨v, hv_norm, hv_exp, _⟩ := exists_unit_tangent_log hUx hy_ball_x hxy.symm
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul x v
  have hγ_speed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero x v).trans hv_norm
  have hγ_ball2 : ∀ t ∈ Icc 0 (dist x y), γ t ∈ Metric.ball p₀ (2 * r₁) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_comm]
    have hdist_xt : dist x (γ t) = t := by
      dsimp only [γ]
      rw [dist_riemannianExp_smul_of_norm_one hUx hv_norm
        (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hd_lt), abs_of_nonneg ht.1]
    have hdist_ty : dist (γ t) y = dist x y - t :=
      dist_riemannianExp_smul_endpoint_of_mem_Icc hv_norm hd_pos hv_exp rfl ht
    have h1 : dist p₀ (γ t) < r₁ + t :=
      (dist_triangle p₀ x (γ t)).trans_lt (by linarith [hx₁, hdist_xt])
    have h2 : dist p₀ (γ t) < r₁ + (dist x y - t) :=
      (dist_triangle p₀ y (γ t)).trans_lt (by rw [dist_comm y (γ t), hdist_ty]; linarith [hy₁])
    linarith
  have hseg_ball : ∀ t ∈ Icc 0 (dist x y), γ t ∈ Metric.ball p₀ r := by
    by_cases hp_hit : ∃ t₀ ∈ Icc 0 (dist x y), γ t₀ = p₀
    · obtain ⟨t₀, ht₀, ht₀_eq⟩ := hp_hit
      have h0 : dist p₀ x = t₀ := by
        have h := dist_eq_abs_sub_of_mem_normalBall hUp₀ (mul_pos zero_lt_two hr₁_pos) hγ_geo
          hγ_speed hγ_ball2 ht₀ ht₀_eq (left_mem_Icc.mpr hd_pos.le)
        rwa [show γ 0 = x by simp [γ], zero_sub, abs_neg, abs_of_nonneg ht₀.1] at h
      have hL : dist p₀ y = dist x y - t₀ := by
        have h := dist_eq_abs_sub_of_mem_normalBall hUp₀ (mul_pos zero_lt_two hr₁_pos) hγ_geo
          hγ_speed hγ_ball2 ht₀ ht₀_eq (right_mem_Icc.mpr hd_pos.le)
        rwa [show γ (dist x y) = y from hv_exp, abs_of_nonneg (sub_nonneg.mpr ht₀.2)] at h
      intro t ht
      rw [Metric.mem_ball, dist_comm,
        dist_eq_abs_sub_of_mem_normalBall hUp₀ (mul_pos zero_lt_two hr₁_pos) hγ_geo
          hγ_speed hγ_ball2 ht₀ ht₀_eq ht]
      rcases abs_cases (t - t₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [ht.1, ht.2, hx_lt, hy_lt]
    · push Not at hp_hit
      obtain ⟨hu_c2, _, hu_ode⟩ := radialDistancePotential_comp_geodesic_ode hΔ hUp₀
        (fun h ↦ (h2r₁_bound h).le) hγ_geo hγ_speed hd_pos hγ_ball2 hp_hit
      have hu_lt := sturm_potential_chord_lt hd_pos (fun hΔ_pos ↦ hd_lt.trans (h2r₁_bound hΔ_pos))
        hdom_r₁ hu_c2 hu_ode
        (by rw [show γ 0 = x by simp [γ]]
            exact radialDistancePotential_lt_of_lt dist_nonneg hx₁ hdom_r₁)
        (by rw [show γ (dist x y) = y from hv_exp]
            exact radialDistancePotential_lt_of_lt dist_nonneg hy₁ hdom_r₁)
      intro t ht
      have hlt_t := hu_lt t ht
      rw [Metric.mem_ball, dist_comm]
      by_contra hge; push Not at hge
      have hball_t : dist p₀ (γ t) < 2 * r₁ := by
        simpa only [dist_comm] using Metric.mem_ball.mp (hγ_ball2 t ht)
      rcases hge.eq_or_lt with heq | hlt
      · exact absurd (heq.symm ▸ hlt_t) (not_lt.mpr (radialDistancePotential_lt_of_lt_pi_div_sqrt
          hr₁_pos.le hr₁_lt fun hΔ_pos ↦ (heq ▸ hball_t).trans (h2r₁_bound hΔ_pos)).le)
      · exact absurd hlt_t (not_lt.mpr (radialDistancePotential_lt_of_lt_pi_div_sqrt hr₁_pos.le
          (hr₁_lt.trans hlt) fun hΔ_pos ↦ hball_t.trans (h2r₁_bound hΔ_pos)).le)
  refine ⟨v, ⟨hv_norm, hv_exp, hseg_ball⟩, fun v' ⟨hv'_norm, hv'_exp, _⟩ ↦ ?_⟩
  have hm1 := mem_ball_smul_of_norm_one hv'_norm (by rw [abs_of_pos hd_pos]; exact hd_lt)
  have hm2 := mem_ball_smul_of_norm_one hv_norm (by rw [abs_of_pos hd_pos]; exact hd_lt)
  exact smul_right_injective (TangentSpace I x) hd_pos.ne'
    (hUx.injOn hm1 hm2 (hv'_exp.trans hv_exp.symm))

end GeodesicConvexity

/-! ### 2. Midpoint Reflection Distance Inequality (`lem:contain:ball`, Step 2) -/

section ReflectionInequality

private theorem pos_reflection_contradiction {Δ r δ d₀ D d_mid : ℝ} (hΔ_pos : 0 < Δ)
    (hδ : 0 < δ) (hδ_lt : δ < r) (hd₀_nn : 0 ≤ d₀) (hd₀ : d₀ < r) (hδ_lt_D : δ < D)
    (hD_le_mid : D ≤ d_mid) (hωr_le : Real.sqrt Δ * r ≤ Real.pi / 2)
    (hωL_lt : Real.sqrt Δ * (r + δ) < Real.pi) (hωmid_lt : Real.sqrt Δ * d_mid < Real.pi)
    (hsturm :
      (Real.cos (Real.sqrt Δ * d₀) * Real.sin (Real.sqrt Δ * (2 * δ)) +
        Real.cos (Real.sqrt Δ * D) * Real.sin (Real.sqrt Δ * (r - δ))) /
        Real.sin (Real.sqrt Δ * (r + δ)) ≤
      Real.cos (Real.sqrt Δ * d_mid)) : False := by
  have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hD_nn : 0 ≤ D := (hδ.trans hδ_lt_D).le
  have hωD_lt : Real.sqrt Δ * D < Real.pi :=
    (mul_le_mul_of_nonneg_left hD_le_mid hω.le).trans_lt hωmid_lt
  have hωr_lt : Real.sqrt Δ * r < Real.pi := by linarith [Real.pi_pos]
  have hωd₀_lt : Real.sqrt Δ * d₀ < Real.pi := (mul_lt_mul_of_pos_left hd₀ hω).trans hωr_lt
  have hsinL : 0 < Real.sin (Real.sqrt Δ * (r + δ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (by linarith)) hωL_lt
  have hcos_mid_le : Real.cos (Real.sqrt Δ * d_mid) ≤ Real.cos (Real.sqrt Δ * D) :=
    Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg hω.le hD_nn, hωD_lt.le⟩
      ⟨mul_nonneg hω.le (hD_nn.trans hD_le_mid), hωmid_lt.le⟩
      (mul_le_mul_of_nonneg_left hD_le_mid hω.le)
  have hle_cross : Real.cos (Real.sqrt Δ * d₀) * Real.sin (Real.sqrt Δ * (2 * δ)) ≤
      Real.cos (Real.sqrt Δ * D) *
        (Real.sin (Real.sqrt Δ * (r + δ)) - Real.sin (Real.sqrt Δ * (r - δ))) := by
    have h1 := hsturm.trans hcos_mid_le; rw [div_le_iff₀ hsinL] at h1; linarith
  rw [show Real.sin (Real.sqrt Δ * (r + δ)) - Real.sin (Real.sqrt Δ * (r - δ)) =
      2 * Real.cos (Real.sqrt Δ * r) * Real.sin (Real.sqrt Δ * δ) by
        rw [show Real.sqrt Δ * (r + δ) = Real.sqrt Δ * r + Real.sqrt Δ * δ by ring,
          show Real.sqrt Δ * (r - δ) = Real.sqrt Δ * r - Real.sqrt Δ * δ by ring,
          Real.sin_add, Real.sin_sub]; ring] at hle_cross
  rw [show Real.sin (Real.sqrt Δ * (2 * δ)) =
      2 * Real.sin (Real.sqrt Δ * δ) * Real.cos (Real.sqrt Δ * δ) by
        rw [show Real.sqrt Δ * (2 * δ) = 2 * (Real.sqrt Δ * δ) by ring,
          Real.sin_two_mul]] at hle_cross
  have hsinδ_pos : 0 < Real.sin (Real.sqrt Δ * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hδ) (by nlinarith)
  have hcos_ineq : Real.cos (Real.sqrt Δ * d₀) * Real.cos (Real.sqrt Δ * δ) ≤
      Real.cos (Real.sqrt Δ * D) * Real.cos (Real.sqrt Δ * r) := by nlinarith
  have hc_r_nn : 0 ≤ Real.cos (Real.sqrt Δ * r) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, hωr_le⟩
  have hc_δ_pos : 0 < Real.cos (Real.sqrt Δ * δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h1 : Real.cos (Real.sqrt Δ * r) < Real.cos (Real.sqrt Δ * d₀) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hω.le hd₀_nn, hωd₀_lt.le⟩
      ⟨mul_nonneg hω.le (hd₀_nn.trans hd₀.le), hωr_lt.le⟩ (mul_lt_mul_of_pos_left hd₀ hω)
  have h2 : Real.cos (Real.sqrt Δ * D) < Real.cos (Real.sqrt Δ * δ) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hω.le hδ.le, by nlinarith [Real.pi_pos]⟩
      ⟨mul_nonneg hω.le hD_nn, hωD_lt.le⟩ (mul_lt_mul_of_pos_left hδ_lt_D hω)
  nlinarith

private theorem quad_reflection_contradiction {r δ d₀ D d_mid : ℝ} (hδ : 0 < δ)
    (hd₀_nn : 0 ≤ d₀) (hd₀ : d₀ < r) (hδ_lt_D : δ < D) (hD_nn : 0 ≤ D)
    (hD_le_mid : D ≤ d_mid)
    (hsturm : d_mid ^ 2 ≤ d₀ ^ 2 + ((D ^ 2 - d₀ ^ 2) / (r + δ)) * (r - δ) +
      (r - δ) * (r - δ - (r + δ))) : False := by
  have hL_pos : 0 < r + δ := by linarith
  have hsq_le : D ^ 2 ≤ d_mid ^ 2 := sq_le_sq.mpr
    (by rw [abs_of_nonneg hD_nn, abs_of_nonneg (hD_nn.trans hD_le_mid)]; exact hD_le_mid)
  have hmul := mul_le_mul_of_nonneg_left (hsq_le.trans hsturm) hL_pos.le
  rw [show (r + δ) * (d₀ ^ 2 + ((D ^ 2 - d₀ ^ 2) / (r + δ)) * (r - δ) +
      (r - δ) * (r - δ - (r + δ))) =
      (r + δ) * d₀ ^ 2 + (D ^ 2 - d₀ ^ 2) * (r - δ) + (r + δ) * ((r - δ) * (r - δ - (r + δ))) by
    field_simp [hL_pos.ne']] at hmul
  have halg : 2 * δ * ((D ^ 2 - δ ^ 2) + (r ^ 2 - d₀ ^ 2)) ≤ 0 := by nlinarith
  have h1 : 0 < D ^ 2 - δ ^ 2 := by nlinarith
  have h2 : 0 < r ^ 2 - d₀ ^ 2 := by nlinarith
  nlinarith

private theorem neg_reflection_contradiction {Δ r δ d₀ D d_mid : ℝ} (hΔ_neg : Δ < 0)
    (hδ : 0 < δ) (hd₀_nn : 0 ≤ d₀) (hd₀ : d₀ < r) (hδ_lt_D : δ < D) (hD_nn : 0 ≤ D)
    (hD_le_mid : D ≤ d_mid)
    (hsturm : Real.cosh (Real.sqrt (-Δ) * d_mid) ≤
      (Real.cosh (Real.sqrt (-Δ) * d₀) * Real.sinh (Real.sqrt (-Δ) * (2 * δ)) +
        Real.cosh (Real.sqrt (-Δ) * D) * Real.sinh (Real.sqrt (-Δ) * (r - δ))) /
        Real.sinh (Real.sqrt (-Δ) * (r + δ))) : False := by
  have hω : 0 < Real.sqrt (-Δ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg)
  have hsinhL : 0 < Real.sinh (Real.sqrt (-Δ) * (r + δ)) :=
    Real.sinh_pos_iff.mpr (mul_pos hω (by linarith))
  have hcosh_D_le : Real.cosh (Real.sqrt (-Δ) * D) ≤ Real.cosh (Real.sqrt (-Δ) * d_mid) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hω.le hD_nn),
      abs_of_nonneg (mul_nonneg hω.le (hD_nn.trans hD_le_mid))]
    exact mul_le_mul_of_nonneg_left hD_le_mid hω.le
  have hle_cross : Real.cosh (Real.sqrt (-Δ) * D) *
      (Real.sinh (Real.sqrt (-Δ) * (r + δ)) - Real.sinh (Real.sqrt (-Δ) * (r - δ))) ≤
      Real.cosh (Real.sqrt (-Δ) * d₀) * Real.sinh (Real.sqrt (-Δ) * (2 * δ)) := by
    have h1 := hcosh_D_le.trans hsturm; rw [le_div_iff₀ hsinhL] at h1; linarith
  rw [show Real.sinh (Real.sqrt (-Δ) * (r + δ)) - Real.sinh (Real.sqrt (-Δ) * (r - δ)) =
      2 * Real.cosh (Real.sqrt (-Δ) * r) * Real.sinh (Real.sqrt (-Δ) * δ) by
        rw [show Real.sqrt (-Δ) * (r + δ) = Real.sqrt (-Δ) * r + Real.sqrt (-Δ) * δ by ring,
          show Real.sqrt (-Δ) * (r - δ) = Real.sqrt (-Δ) * r - Real.sqrt (-Δ) * δ by ring,
          Real.sinh_add, Real.sinh_sub]; ring] at hle_cross
  rw [show Real.sinh (Real.sqrt (-Δ) * (2 * δ)) =
      2 * Real.sinh (Real.sqrt (-Δ) * δ) * Real.cosh (Real.sqrt (-Δ) * δ) by
        rw [show Real.sqrt (-Δ) * (2 * δ) = 2 * (Real.sqrt (-Δ) * δ) by ring,
          Real.sinh_two_mul]] at hle_cross
  have hsinhδ_pos : 0 < Real.sinh (Real.sqrt (-Δ) * δ) := Real.sinh_pos_iff.mpr (mul_pos hω hδ)
  have hcosh_ineq : Real.cosh (Real.sqrt (-Δ) * D) * Real.cosh (Real.sqrt (-Δ) * r) ≤
      Real.cosh (Real.sqrt (-Δ) * d₀) * Real.cosh (Real.sqrt (-Δ) * δ) := by nlinarith
  have hcosh_d₀_lt_r : Real.cosh (Real.sqrt (-Δ) * d₀) < Real.cosh (Real.sqrt (-Δ) * r) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hω.le hd₀_nn),
      abs_of_nonneg (mul_nonneg hω.le (hd₀_nn.trans hd₀.le))]
    exact mul_lt_mul_of_pos_left hd₀ hω
  have hcosh_δ_lt_D : Real.cosh (Real.sqrt (-Δ) * δ) < Real.cosh (Real.sqrt (-Δ) * D) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hω.le hδ.le),
      abs_of_nonneg (mul_nonneg hω.le hD_nn)]
    exact mul_lt_mul_of_pos_left hδ_lt_D hω
  have hlt_prod : Real.cosh (Real.sqrt (-Δ) * d₀) * Real.cosh (Real.sqrt (-Δ) * δ) <
      Real.cosh (Real.sqrt (-Δ) * D) * Real.cosh (Real.sqrt (-Δ) * r) :=
    (mul_lt_mul_of_pos_left hcosh_δ_lt_D (Real.cosh_pos _)).trans
      ((mul_lt_mul_of_pos_right hcosh_d₀_lt_r (Real.cosh_pos _)).trans_eq (mul_comm _ _))
  linarith

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Midpoint reflection distance inequality across a sphere.**
Under `IsSectionalCurvatureLe I M Δ`, `[CompleteSpace M]`, `[IsRiemannianManifold I M]`,
`[I.Boundaryless]`, `0 < r`, `ENNReal.ofReal (2 * r) ≤ injectivityRadius I M`, and
`0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ)`, let `u : TangentSpace I p₀` have `‖u‖ = 1` and
`0 < δ < r`. Then for `m₀ = exp_{p₀}((r + δ) • u)`, `m'' = exp_{p₀}((r - δ) • u)`, and every
`x ∈ Metric.ball p₀ r`, we have `dist m'' x < dist m₀ x`. -/
theorem dist_reflection_lt_of_mem_ball [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {Δ r δ : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ))
    {p₀ x : M} {u : TangentSpace I p₀} (hu : ‖u‖ = 1) (hδ_pos : 0 < δ) (hδ_lt : δ < r)
    (hx : x ∈ Metric.ball p₀ r) :
    dist (riemannianExp I M p₀ ((r - δ) • u)) x <
      dist (riemannianExp I M p₀ ((r + δ) • u)) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let m₀ : M := riemannianExp I M p₀ ((r + δ) • u)
  let m'' : M := riemannianExp I M p₀ ((r - δ) • u)
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hUp₀_r : IsNormalDomain I M p₀ (Metric.ball 0 r) :=
    isNormalDomain_ball_of_lt_inj hr
      (ofReal_lt_inj_of_lt_two_mul (I := I) (M := M) hr (by linarith) hr_inj) p₀
  have hm''_dist : dist p₀ m'' = r - δ := by
    dsimp only [m'']
    rw [dist_riemannianExp_smul_of_norm_one hUp₀_r hu
      (by rw [abs_of_pos (sub_pos.mpr hδ_lt)]; linarith), abs_of_pos (sub_pos.mpr hδ_lt)]
  by_cases hfar : 2 * r - δ ≤ dist m₀ x
  · calc dist m'' x ≤ dist m'' p₀ + dist p₀ x := dist_triangle m'' p₀ x
      _ = (r - δ) + dist p₀ x := by rw [dist_comm m'' p₀, hm''_dist]
      _ < 2 * r - δ := by linarith
      _ ≤ dist m₀ x := hfar
  push Not at hfar
  let r₁ : ℝ :=
    max ((dist p₀ x + 3 * r) / 4) (max ((dist m₀ x + δ + 2 * r) / 4) ((3 * r + δ) / 4))
  have hr₁_pos : 0 < r₁ := lt_max_of_lt_left (by linarith [dist_nonneg (x := p₀) (y := x)])
  have hr₁_lt : r₁ < r := max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have h2r₁_inj :=
    ofReal_lt_inj_of_lt_two_mul (I := I) (M := M) (R := 2 * r₁) hr (by linarith) hr_inj
  have h2r₁_bound : 0 < Δ → 2 * r₁ < Real.pi / Real.sqrt Δ := fun hΔ_pos ↦ by
    have hs := Real.sqrt_pos.mpr hΔ_pos
    have h1 := sqrt_mul_le_pi_div_two hΔ_pos (hr_curv hΔ_pos)
    rw [lt_div_iff₀' hs]; nlinarith
  have hUx : IsNormalDomain I M x (Metric.ball 0 (2 * r₁)) :=
    isNormalDomain_ball_of_lt_inj (mul_pos zero_lt_two hr₁_pos) h2r₁_inj x
  have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 (2 * r₁)) :=
    isNormalDomain_ball_of_lt_inj (mul_pos zero_lt_two hr₁_pos) h2r₁_inj p₀
  let L : ℝ := r + δ
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_lt : L < 2 * r₁ := by
    have h1 : (3 * r + δ) / 4 ≤ r₁ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : L < 2 * ((3 * r + δ) / 4) := by dsimp only [L]; linarith
    exact h2.trans_le (mul_le_mul_of_nonneg_left h1 zero_le_two)
  let γ : ℝ → M := fun t ↦ riemannianExp I M p₀ (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul p₀ u
  have hγ_speed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero p₀ u).trans hu
  have hm₀_dist : dist p₀ m₀ = L := by
    dsimp only [m₀]
    rw [dist_riemannianExp_smul_of_norm_one hUp₀ hu
      (by rw [abs_of_pos hL_pos]; exact hL_lt), abs_of_pos hL_pos]
  have hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball x (2 * r₁) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_comm]
    rcases le_total t r with htr | hrt
    · have h1 : (dist p₀ x + 3 * r) / 4 ≤ r₁ := le_max_left _ _
      have hdt : dist p₀ (γ t) = t := by
        dsimp only [γ]
        rw [dist_riemannianExp_smul_of_norm_one hUp₀ hu
          (by rw [abs_of_nonneg ht.1]; linarith), abs_of_nonneg ht.1]
      calc dist x (γ t) ≤ dist x p₀ + dist p₀ (γ t) := dist_triangle x p₀ (γ t)
        _ = dist p₀ x + t := by rw [dist_comm x p₀, hdt]
        _ < 2 * ((dist p₀ x + 3 * r) / 4) := by linarith
        _ ≤ 2 * r₁ := mul_le_mul_of_nonneg_left h1 zero_le_two
    · have h2 : (dist m₀ x + δ + 2 * r) / 4 ≤ r₁ := (le_max_left _ _).trans (le_max_right _ _)
      have hdmt : dist (γ t) m₀ = r + δ - t :=
        dist_riemannianExp_smul_endpoint_of_mem_Icc hu hL_pos rfl hm₀_dist ht
      calc dist x (γ t) ≤ dist x m₀ + dist m₀ (γ t) := dist_triangle x m₀ (γ t)
        _ = dist m₀ x + (r + δ - t) := by rw [dist_comm x m₀, dist_comm m₀ (γ t), hdmt]
        _ < 2 * ((dist m₀ x + δ + 2 * r) / 4) := by linarith
        _ ≤ 2 * r₁ := mul_le_mul_of_nonneg_left h2 zero_le_two
  by_contra hle_opp; push Not at hle_opp
  have hδ_lt_D : δ < dist x m₀ := by
    have htri : dist p₀ m₀ ≤ dist p₀ x + dist x m₀ := dist_triangle p₀ x m₀
    rw [hm₀_dist] at htri; dsimp [L] at htri; linarith
  by_cases hx_hit : ∃ t₀ ∈ Icc 0 L, γ t₀ = x
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := hx_hit
    have ht₀_eq_d : t₀ = dist p₀ x := by
      have h0 := dist_eq_abs_sub_of_mem_normalBall hUx (mul_pos zero_lt_two hr₁_pos) hγ_geo hγ_speed
        hγ_ball ht₀ ht₀_eq (left_mem_Icc.mpr hL_pos.le)
      have hγ0 : γ 0 = p₀ := by simp [γ]
      rw [hγ0, dist_comm, zero_sub, abs_neg, abs_of_nonneg ht₀.1] at h0; exact h0.symm
    have hmid_eq : dist m'' x = |r - δ - t₀| := by
      rw [dist_comm]
      exact dist_eq_abs_sub_of_mem_normalBall hUx (mul_pos zero_lt_two hr₁_pos) hγ_geo hγ_speed
        hγ_ball ht₀ ht₀_eq ⟨by linarith, by dsimp [L]; linarith⟩
    have hm₀_eq : dist m₀ x = |L - t₀| := by
      rw [dist_comm]
      exact dist_eq_abs_sub_of_mem_normalBall hUx (mul_pos zero_lt_two hr₁_pos) hγ_geo hγ_speed
        hγ_ball ht₀ ht₀_eq (right_mem_Icc.mpr hL_pos.le)
    rw [hmid_eq, hm₀_eq, abs_of_nonneg (by dsimp [L]; linarith)] at hle_opp
    dsimp [L] at hle_opp
    rcases abs_cases (r - δ - t₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · push Not at hx_hit
    let d₀ : ℝ := dist x p₀
    let D : ℝ := dist x m₀
    let d_mid : ℝ := dist x m''
    have hd₀_lt_r : d₀ < r := by simpa only [d₀, dist_comm] using hx_lt
    have hD_le_mid : D ≤ d_mid := by simpa only [D, d_mid, dist_comm] using hle_opp
    have hmid_lt_2r₁ : d_mid < 2 * r₁ := by
      simpa only [d_mid, dist_comm] using Metric.mem_ball.mp
        (hγ_ball (r - δ) ⟨by linarith, by dsimp [L]; linarith⟩)
    obtain ⟨hu_c2, _, hu_ode⟩ := radialDistancePotential_comp_geodesic_ode hΔ hUx
      (fun h ↦ (h2r₁_bound h).le) hγ_geo hγ_speed hL_pos hγ_ball hx_hit
    have hγ0_x : dist x (γ 0) = d₀ := by simp [γ, d₀]
    have hγL_x : dist x (γ L) = D := rfl
    have hγmid_x : dist x (γ (r - δ)) = d_mid := rfl
    have hsturm := sturm_potential_two_point_le hL_pos
      (fun hΔ_pos ↦ hL_lt.trans (h2r₁_bound hΔ_pos)) hu_c2 hu_ode rfl rfl
      (t := r - δ) ⟨by linarith, by dsimp [L]; linarith⟩
    rw [hγ0_x, hγL_x, hγmid_x] at hsturm
    have hL_sub : L - (r - δ) = 2 * δ := by dsimp [L]; ring
    rcases lt_trichotomy 0 Δ with hΔ_pos | rfl | hΔ_neg
    · have h1 := hsturm.1 hΔ_pos
      have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
      have hωL_lt : Real.sqrt Δ * (r + δ) < Real.pi := by
        have h2 := hL_lt.trans (h2r₁_bound hΔ_pos); rwa [lt_div_iff₀' hω] at h2
      have hωmid_lt : Real.sqrt Δ * d_mid < Real.pi := by
        have h2 := hmid_lt_2r₁.trans (h2r₁_bound hΔ_pos); rwa [lt_div_iff₀' hω] at h2
      simp only [radialDistancePotential_of_pos hΔ_pos, hL_sub] at h1
      exact pos_reflection_contradiction hΔ_pos hδ_pos hδ_lt dist_nonneg hd₀_lt_r hδ_lt_D
        hD_le_mid (sqrt_mul_le_pi_div_two hΔ_pos (hr_curv hΔ_pos)) hωL_lt hωmid_lt
        (by simpa [L] using h1)
    · have h2 := hsturm.2.1 rfl
      simp only [radialDistancePotential_zero_left] at h2
      exact quad_reflection_contradiction hδ_pos dist_nonneg hd₀_lt_r hδ_lt_D dist_nonneg
        hD_le_mid (by simpa [L] using h2)
    · have h3 := hsturm.2.2 hΔ_neg
      simp only [radialDistancePotential_of_neg hΔ_neg, hL_sub] at h3
      exact neg_reflection_contradiction hΔ_neg hδ_pos dist_nonneg hd₀_lt_r hδ_lt_D
        dist_nonneg hD_le_mid (by simpa [L] using h3)

end ReflectionInequality

/-! ### 3. Boundary Radial Gradient Sign (`lem:contain:ball`, Step 3) and Spherical Cotangent Bound
(`thm:unique:pop`) -/

section BoundaryEstimates

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Inward boundary radial gradient sign (`lem:contain:ball`, Step 3).**
If `m₀ ∈ Metric.sphere p₀ r`, `x ∈ Metric.ball p₀ r`, and `γ : ℝ → M` is a unit-speed geodesic
with `γ 0 = m₀` and `γ r = p₀` (pointing radially inward toward `p₀`), then
`inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0) < 0`. -/
theorem inner_mgradient_dist_curveVelocity_neg_at_sphere [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ)
    (hr : 0 < r) (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ))
    {p₀ m₀ x : M} (hm₀ : m₀ ∈ Metric.sphere p₀ r) (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hγ0 : γ 0 = m₀) (hγr : γ r = p₀) :
    inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0) < 0 := by
  have hm₀_dist : dist p₀ m₀ = r := by simpa only [dist_comm] using Metric.mem_sphere.mp hm₀
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hm₀x_ne : m₀ ≠ x := by intro h; rw [h] at hm₀_dist; linarith
  set R' : ℝ := (dist p₀ x + 3 * r) / 2
  have hR'_pos : 0 < R' := by dsimp [R']; linarith [dist_nonneg (x := p₀) (y := x)]
  have hR'_gt : dist p₀ x + r < R' := by dsimp [R']; linarith
  have hR'_lt : R' < 2 * r := by dsimp [R']; linarith
  have hR'_inj := ofReal_lt_inj_of_lt_two_mul (I := I) (M := M) hr hR'_lt hr_inj
  have hR'_bound : 0 < Δ → R' < Real.pi / Real.sqrt Δ := fun hΔ_pos ↦ by
    have hs := Real.sqrt_pos.mpr hΔ_pos
    have h1 := sqrt_mul_le_pi_div_two hΔ_pos (hr_curv hΔ_pos)
    rw [lt_div_iff₀' hs]; nlinarith
  have hUx : IsNormalDomain I M x (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj x
  obtain ⟨w, hw_norm, hγ_shift⟩ := exists_unit_tangent_shift hγ hspeed hγ0
  have hγ_exp : ∀ t : ℝ, γ t = riemannianExp I M m₀ (t • w) := fun t ↦ by
    simpa only [zero_add] using hγ_shift t
  have hγ_ball : ∀ t ∈ Icc 0 r, γ t ∈ Metric.ball x R' := fun t ht ↦ by
    rw [Metric.mem_ball, dist_comm]
    have hdist_tp₀ : dist (γ t) p₀ = r - t := by
      rw [hγ_exp t]
      exact dist_riemannianExp_smul_endpoint_of_mem_Icc hw_norm hr
        ((hγ_exp r).symm.trans hγr) (by rw [dist_comm, hm₀_dist]) ht
    calc dist x (γ t) ≤ dist x p₀ + dist p₀ (γ t) := dist_triangle x p₀ (γ t)
      _ = dist p₀ x + (r - t) := by rw [dist_comm x p₀, dist_comm p₀ (γ t), hdist_tp₀]
      _ < R' := by linarith [ht.1]
  have htop := toponogov_hinge_upper hΔ hUx hR'_pos (fun h ↦ (hR'_bound h).le) hγ hspeed hr.le
    (fun h ↦ by
      have hs := Real.sqrt_pos.mpr h
      have h1 := sqrt_mul_le_pi_div_two h (hr_curv h)
      rw [lt_div_iff₀' hs]; linarith [Real.pi_pos]) hγ_ball
  dsimp only at htop; rw [hγ0, hγr] at htop
  set a : ℝ := dist x m₀
  set c₀ : ℝ := inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0)
  have ha_pos : 0 < a := dist_pos.mpr hm₀x_ne.symm
  have ha_lt : a < R' := by
    have h0_mem : m₀ ∈ Metric.ball x R' := hγ0 ▸ hγ_ball 0 (left_mem_Icc.mpr hr.le)
    simpa only [a, dist_comm] using Metric.mem_ball.mp h0_mem
  have hxp₀_lt : dist x p₀ < r := by simpa only [dist_comm] using hx_lt
  by_contra hc₀_nn; push Not at hc₀_nn
  rcases lt_trichotomy 0 Δ with hΔ_pos | rfl | hΔ_neg
  · have h1 := htop.1 hΔ_pos
    have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    have hωr_le := sqrt_mul_le_pi_div_two hΔ_pos (hr_curv hΔ_pos)
    have hωa_lt : Real.sqrt Δ * a < Real.pi := by
      have h2 := ha_lt.trans (hR'_bound hΔ_pos); rwa [lt_div_iff₀' hω] at h2
    have hsina_pos : 0 < Real.sin (Real.sqrt Δ * a) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ha_pos) hωa_lt
    have hsinr_pos : 0 < Real.sin (Real.sqrt Δ * r) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hr) (by linarith [Real.pi_pos])
    have hcosr_nn : 0 ≤ Real.cos (Real.sqrt Δ * r) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by linarith [Real.pi_pos]⟩
    have hcosr_lt : Real.cos (Real.sqrt Δ * r) < Real.cos (Real.sqrt Δ * dist x p₀) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (mul_lt_mul_of_pos_left hxp₀_lt hω)
    have hsin_prod : 0 ≤ Real.sin (Real.sqrt Δ * a) * Real.sin (Real.sqrt Δ * r) * c₀ :=
      mul_nonneg (mul_pos hsina_pos hsinr_pos).le hc₀_nn
    nlinarith [mul_le_mul_of_nonneg_right (Real.cos_le_one (Real.sqrt Δ * a)) hcosr_nn]
  · have h2 := htop.2.1 rfl
    have hsq_lt : dist x p₀ ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := x) (y := p₀)]
    have hlin : 0 ≤ 2 * a * r * c₀ := mul_nonneg (by positivity) hc₀_nn
    nlinarith [sq_pos_of_pos ha_pos]
  · have h3 := htop.2.2 hΔ_neg
    have hω : 0 < Real.sqrt (-Δ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg)
    have h1_lt_cosha : 1 < Real.cosh (Real.sqrt (-Δ) * a) := by
      have hgt : Real.cosh 0 < Real.cosh (Real.sqrt (-Δ) * a) := by
        rw [Real.cosh_lt_cosh, abs_zero, abs_of_pos (mul_pos hω ha_pos)]
        exact mul_pos hω ha_pos
      simpa only [Real.cosh_zero] using hgt
    have hcosh_lt : Real.cosh (Real.sqrt (-Δ) * dist x p₀) < Real.cosh (Real.sqrt (-Δ) * r) := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hω.le (dist_nonneg (x := x) (y := p₀))),
        abs_of_nonneg (mul_nonneg hω.le hr.le)]
      exact mul_lt_mul_of_pos_left hxp₀_lt hω
    have hsinh_prod : 0 ≤ Real.sinh (Real.sqrt (-Δ) * a) * Real.sinh (Real.sqrt (-Δ) * r) * c₀ :=
      mul_nonneg (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hω ha_pos))
        (Real.sinh_pos_iff.mpr (mul_pos hω hr))).le hc₀_nn
    nlinarith [mul_lt_mul_of_pos_right h1_lt_cosha (Real.cosh_pos (Real.sqrt (-Δ) * r))]

/-- **Spherical cotangent inequality for positive upper curvature bounds
(`thm:unique:pop`).**
For `0 < Δ`, `0 < r`, `ENNReal.ofReal (2 * r) ≤ injectivityRadius I M`,
`r ≤ Real.pi / (2 * Real.sqrt Δ)`, `m₀ ∈ Metric.ball p₀ r \ {p₀}`, and
`x ∈ Metric.ball p₀ r \ {m₀}`,
`(-Real.tan (√Δ * dist m₀ p₀)) * ⟪mgradient I (dist x) m₀, mgradient I (dist p₀) m₀⟫ <
Real.cot (√Δ * dist x m₀)`. -/
theorem cot_mul_sqrt_gt_neg_tan_mul_cos [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {Δ r : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hΔ_pos : 0 < Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : r ≤ Real.pi / (2 * Real.sqrt Δ))
    {p₀ m₀ x : M} (hm₀ : m₀ ∈ Metric.ball p₀ r \ {p₀}) (hx : x ∈ Metric.ball p₀ r \ {m₀}) :
    (-Real.tan (Real.sqrt Δ * dist m₀ p₀)) *
        inner ℝ (mgradient I (dist x) m₀) (mgradient I (dist p₀) m₀) <
      Real.cot (Real.sqrt Δ * dist x m₀) := by
  have hm₀_lt : dist p₀ m₀ < r := by simpa only [dist_comm] using Metric.mem_ball.mp hm₀.1
  have hm₀_ne : m₀ ≠ p₀ := hm₀.2
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx.1
  have hx_ne : x ≠ m₀ := hx.2
  set a : ℝ := dist x m₀
  set b : ℝ := dist m₀ p₀
  set c : ℝ := dist x p₀
  have ha_pos : 0 < a := dist_pos.mpr hx_ne
  have hb_pos : 0 < b := dist_pos.mpr hm₀_ne
  have hb_lt : b < r := by simpa only [b, dist_comm] using hm₀_lt
  have hc_lt : c < r := by simpa only [c, dist_comm] using hx_lt
  set R' : ℝ := (c + b + 2 * r) / 2
  have hR'_pos : 0 < R' := by dsimp [R']; linarith [dist_nonneg (x := x) (y := p₀)]
  have hR'_gt : c + b < R' := by dsimp [R']; linarith
  have hR'_lt : R' < 2 * r := by dsimp [R']; linarith
  have hR'_inj := ofReal_lt_inj_of_lt_two_mul (I := I) (M := M) hr hR'_lt hr_inj
  have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hωr_le := sqrt_mul_le_pi_div_two hΔ_pos hr_curv
  have hR'_bound : R' < Real.pi / Real.sqrt Δ := by
    rw [lt_div_iff₀' hω]; dsimp [R']; nlinarith [Real.pi_pos]
  have hUx : IsNormalDomain I M x (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj x
  have hUm₀ : IsNormalDomain I M m₀ (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj m₀
  have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj p₀
  have hp₀_ball_m₀ : p₀ ∈ Metric.ball m₀ R' := by
    rw [Metric.mem_ball, dist_comm]; dsimp [R']; linarith [dist_nonneg (x := x) (y := p₀)]
  obtain ⟨u, hu_norm, hu_exp, hu_log⟩ := exists_unit_tangent_log hUm₀ hp₀_ball_m₀ hm₀_ne.symm
  let η : ℝ → M := fun t ↦ riemannianExp I M m₀ (t • u)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_riemannianExp_smul m₀ u
  have hη_speed : ‖curveVelocity I η 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero m₀ u).trans hu_norm
  have hη_ball : ∀ t ∈ Icc 0 b, η t ∈ Metric.ball x R' := fun t ht ↦ by
    rw [Metric.mem_ball, dist_comm]
    have hdist_tp₀ : dist (η t) p₀ = b - t :=
      dist_riemannianExp_smul_endpoint_of_mem_Icc hu_norm hb_pos hu_exp rfl ht
    calc dist x (η t) ≤ dist x p₀ + dist p₀ (η t) := dist_triangle x p₀ (η t)
      _ = c + (b - t) := by rw [dist_comm p₀ (η t), hdist_tp₀]
      _ < R' := by linarith [ht.1]
  have hgrad_p₀ : mgradient I (dist p₀) m₀ = -u := by
    rw [mgradient_dist_eq_neg_inv_dist_smul_riemannianLog hUm₀ hUp₀ hp₀_ball_m₀ hm₀_ne.symm,
      ← hu_log]
  have htop := (toponogov_hinge_upper hΔ hUx hR'_pos (fun _ ↦ hR'_bound.le) hη_geo hη_speed
    hb_pos.le (fun _ ↦ hb_lt.trans_le (hr_curv.trans
      (div_le_div_of_nonneg_left Real.pi_pos.le hω (by linarith))))
    hη_ball).1 hΔ_pos
  have hη0 : η 0 = m₀ := by simp [η]
  have htop' :
      Real.cos (Real.sqrt Δ * dist x p₀) ≤
        Real.cos (Real.sqrt Δ * dist x m₀) * Real.cos (Real.sqrt Δ * b) +
          Real.sin (Real.sqrt Δ * dist x m₀) * Real.sin (Real.sqrt Δ * b) *
            inner ℝ (mgradient I (dist x) m₀) (mgradient I (dist p₀) m₀) := by
    have hvel0 : curveVelocity I η 0 = -mgradient I (dist p₀) m₀ := by
      rw [curveVelocity_riemannianExp_smul_zero m₀ u, hgrad_p₀, neg_neg]
    rw [show η b = p₀ from hu_exp] at htop; revert hvel0
    generalize η 0 = q₀ at hη0 htop ⊢; subst hη0; intro hvel0
    rw [hvel0, inner_neg_right] at htop; linarith
  have ha_lt_R' : a < R' := by
    have h0_mem : m₀ ∈ Metric.ball x R' := hη0 ▸ hη_ball 0 (left_mem_Icc.mpr hb_pos.le)
    simpa only [a, dist_comm] using Metric.mem_ball.mp h0_mem
  have hωa_lt : Real.sqrt Δ * a < Real.pi := by
    have h1 := ha_lt_R'.trans hR'_bound; rwa [lt_div_iff₀' hω] at h1
  have hsina_pos : 0 < Real.sin (Real.sqrt Δ * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ha_pos) hωa_lt
  have hcosb_pos : 0 < Real.cos (Real.sqrt Δ * b) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hcosc_pos : 0 < Real.cos (Real.sqrt Δ * c) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [dist_nonneg (x := x) (y := p₀)], by nlinarith⟩
  have hdiv : 0 < (Real.cos (Real.sqrt Δ * a) * Real.cos (Real.sqrt Δ * b) +
      Real.sin (Real.sqrt Δ * a) * Real.sin (Real.sqrt Δ * b) *
        inner ℝ (mgradient I (dist x) m₀) (mgradient I (dist p₀) m₀)) /
      (Real.sin (Real.sqrt Δ * a) * Real.cos (Real.sqrt Δ * b)) :=
    div_pos (hcosc_pos.trans_le (by linarith)) (mul_pos hsina_pos hcosb_pos)
  have hsplit : (Real.cos (Real.sqrt Δ * a) * Real.cos (Real.sqrt Δ * b) +
      Real.sin (Real.sqrt Δ * a) * Real.sin (Real.sqrt Δ * b) *
        inner ℝ (mgradient I (dist x) m₀) (mgradient I (dist p₀) m₀)) /
      (Real.sin (Real.sqrt Δ * a) * Real.cos (Real.sqrt Δ * b)) =
      Real.cot (Real.sqrt Δ * a) +
        Real.tan (Real.sqrt Δ * b) *
          inner ℝ (mgradient I (dist x) m₀) (mgradient I (dist p₀) m₀) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    field_simp [hsina_pos.ne', hcosb_pos.ne']
  rw [hsplit] at hdiv; linarith

end BoundaryEstimates

end

end Papers.arxiv_2508_16149
