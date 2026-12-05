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

public import Papers.arxiv_2508_16149.BallContainment

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral

/-!
# Geodesic Convexity of the Population Objective and Uniqueness under `(C2)` or `Δ ≤ 0`

Formalizes in Lean with standard axioms the strict geodesic convexity of the population M-estimator
objective along minimizing geodesics in strongly convex balls, establishing Theorem 2(a)
(`\label{thm:unique:pop}`(a)) under `(C1)`, `(C2)`, `(A1)`, `(A2)` and non-geodesic support,
as well as Theorem 2(b) Case I (`\label{thm:unique:pop}`(b), `Δ ≤ 0`) under `(C1)`, `(C3)`, `(A1)`,
and `(A2)` from Jongmin Lee and Sungkyu Jung, *General M-estimators of location on Riemannian
manifolds: existence and uniqueness* (`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.convexOn_loss_dist_comp_geodesic`:
  convexity of `t ↦ ρ (dist x (γ t))` along a unit-speed geodesic in `Metric.ball p₀ r` under
  `(C1)` and `(C2)`.
- `Papers.arxiv_2508_16149.strictConvexOn_loss_dist_comp_geodesic_of_not_mem_image_Icc`,
  `Papers.arxiv_2508_16149.strictConvexOn_loss_dist_comp_geodesic_of_not_mem_range`:
  strict convexity of `t ↦ ρ (dist x (γ t))` away from the local geodesic segment
  `γ '' Icc (-(2 * r)) (L + 2 * r)` (and in particular off `Set.range γ`).
- `Papers.arxiv_2508_16149.strictConvexOn_loss_dist_comp_geodesic_of_isLossC3`:
  strict convexity of `t ↦ ρ (dist x (γ t))` for every `x ∈ Metric.ball p₀ r` under `(C1)` and
  `(C3)` whenever `r ≤ π / (2 √Δ)`.
- `Papers.arxiv_2508_16149.unique_populationMEstimator_of_isLossC2`:
  Theorem 2(a) (`\label{thm:unique:pop}`(a)), uniqueness of the population M-estimator under
  `(C1)`, `(C2)`, `(A1)`, `(A2)`, and `¬ IsSupportedOnGeodesic I μ`.
- `Papers.arxiv_2508_16149.unique_populationMEstimator_of_isLossC3_of_nonpos`:
  Theorem 2(b) Case I (`\label{thm:unique:pop}`(b), `Δ ≤ 0`), uniqueness of the population
  M-estimator under `(C1)`, `(C3)`, `(A1)`, and `(A2)` when `sectionalCurvatureSup I M ≤ 0`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Theorem 2(a) (`\label{thm:unique:pop}`(a), lines 606, 623–667):
  `unique_populationMEstimator_of_isLossC2`.
- Section 3, Theorem 2(b) Case I (`\label{thm:unique:pop}`(b), `Δ ≤ 0`, lines 682–715):
  `unique_populationMEstimator_of_isLossC3_of_nonpos`.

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

section GeodesicConvexityLemmas

private theorem curvatureCotangent_pos_of_lt_pi_div_two_sqrt {Δ d : ℝ} (hd : 0 < d)
    (hbound : 0 < Δ → d < Real.pi / (2 * Real.sqrt Δ)) :
    0 < curvatureCotangent Δ d := by
  rcases lt_trichotomy 0 Δ with hΔ_pos | rfl | hΔ_neg
  · rw [curvatureCotangent_of_pos hΔ_pos, Real.cot_eq_cos_div_sin]
    have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    have hωd_lt : Real.sqrt Δ * d < Real.pi / 2 := by
      have h1 := hbound hΔ_pos
      rw [lt_div_iff₀' (mul_pos zero_lt_two hω)] at h1
      linarith
    have hsin : 0 < Real.sin (Real.sqrt Δ * d) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hd) (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos (Real.sqrt Δ * d) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hωd_lt⟩
    exact mul_pos hω (div_pos hcos hsin)
  · rw [curvatureCotangent_zero_left]
    exact inv_pos.mpr hd
  · rw [curvatureCotangent_of_neg hΔ_neg]
    have hω : 0 < Real.sqrt (-Δ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg)
    have hsinh : 0 < Real.sinh (Real.sqrt (-Δ) * d) :=
      Real.sinh_pos_iff.mpr (mul_pos hω hd)
    exact mul_pos hω (div_pos (Real.cosh_pos _) hsinh)

private theorem mul_deriv_strict_of_lt {ρ u : ℝ → ℝ} {s₁ s₂ : ℝ} (hs₁₂ : s₁ < s₂)
    (hC2 : IsLossC2 ρ) (hu_c1 : ContDiffOn ℝ 1 u (Icc s₁ s₂))
    (hu_pos : ∀ t ∈ Icc s₁ s₂, 0 < u t)
    (hu'_mono : MonotoneOn (deriv u) (Icc s₁ s₂))
    (hu'_lt : deriv u s₁ < deriv u s₂) :
    derivWithin ρ (Ici 0) (u s₁) * deriv u s₁ <
      derivWithin ρ (Ici 0) (u s₂) * deriv u s₂ := by
  have hs₁_mem : s₁ ∈ Icc s₁ s₂ := left_mem_Icc.mpr hs₁₂.le
  have hs₂_mem : s₂ ∈ Icc s₁ s₂ := right_mem_Icc.mpr hs₁₂.le
  have hp₁ : 0 < derivWithin ρ (Ici 0) (u s₁) := hC2.deriv_pos (hu_pos s₁ hs₁_mem)
  have hp₂ : 0 < derivWithin ρ (Ici 0) (u s₂) := hC2.deriv_pos (hu_pos s₂ hs₂_mem)
  by_cases h1_nn : 0 ≤ deriv u s₁
  · have hu_mono : MonotoneOn u (Icc s₁ s₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂) hu_c1.continuousOn
        (fun t ht ↦ (hu_c1.differentiableOn one_ne_zero t
          (interior_subset ht)).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Icc_mem_nhds (by
            rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))))
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      exact h1_nn.trans (hu'_mono hs₁_mem (Ioo_subset_Icc_self ht) ht.1.le)
    have hρ_le : derivWithin ρ (Ici 0) (u s₁) ≤ derivWithin ρ (Ici 0) (u s₂) :=
      hC2.monotoneOn_deriv (hu_pos s₁ hs₁_mem) (hu_pos s₂ hs₂_mem)
        (hu_mono hs₁_mem hs₂_mem hs₁₂.le)
    calc derivWithin ρ (Ici 0) (u s₁) * deriv u s₁
        ≤ derivWithin ρ (Ici 0) (u s₂) * deriv u s₁ :=
          mul_le_mul_of_nonneg_right hρ_le h1_nn
      _ < derivWithin ρ (Ici 0) (u s₂) * deriv u s₂ :=
          mul_lt_mul_of_pos_left hu'_lt hp₂
  · push Not at h1_nn
    by_cases h2_nn : 0 ≤ deriv u s₂
    · exact (mul_neg_of_pos_of_neg hp₁ h1_nn).trans_le (mul_nonneg hp₂.le h2_nn)
    · push Not at h2_nn
      have hu_anti : AntitoneOn u (Icc s₁ s₂) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) hu_c1.continuousOn
          (fun t ht ↦ (hu_c1.differentiableOn one_ne_zero t
            (interior_subset ht)).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Icc_mem_nhds (by
              rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))))
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        exact (hu'_mono (Ioo_subset_Icc_self ht) hs₂_mem ht.2.le).trans h2_nn.le
      have hρ_le : derivWithin ρ (Ici 0) (u s₂) ≤ derivWithin ρ (Ici 0) (u s₁) :=
        hC2.monotoneOn_deriv (hu_pos s₂ hs₂_mem) (hu_pos s₁ hs₁_mem)
          (hu_anti hs₁_mem hs₂_mem hs₁₂.le)
      calc derivWithin ρ (Ici 0) (u s₁) * deriv u s₁
          ≤ derivWithin ρ (Ici 0) (u s₂) * deriv u s₁ :=
            mul_le_mul_of_nonpos_right hρ_le h1_nn.le
        _ < derivWithin ρ (Ici 0) (u s₂) * deriv u s₂ :=
            mul_lt_mul_of_pos_left hu'_lt hp₂

private theorem mul_deriv_le_of_nonneg_of_mono {ρ u : ℝ → ℝ} {s₁ s₂ : ℝ} (hs₁₂ : s₁ < s₂)
    (hC2 : IsLossC2 ρ) (hu_c1 : ContDiffOn ℝ 1 u (Icc s₁ s₂))
    (hu_pos : ∀ t ∈ Icc s₁ s₂, 0 < u t)
    (hu'_mono : MonotoneOn (deriv u) (Icc s₁ s₂)) :
    derivWithin ρ (Ici 0) (u s₁) * deriv u s₁ ≤
      derivWithin ρ (Ici 0) (u s₂) * deriv u s₂ := by
  have hs₁_mem : s₁ ∈ Icc s₁ s₂ := left_mem_Icc.mpr hs₁₂.le
  have hs₂_mem : s₂ ∈ Icc s₁ s₂ := right_mem_Icc.mpr hs₁₂.le
  rcases (hu'_mono hs₁_mem hs₂_mem hs₁₂.le).eq_or_lt with heq | hlt
  · rw [← heq]
    rcases le_total 0 (deriv u s₁) with hnn | hnp
    · have hu_mono : MonotoneOn u (Icc s₁ s₂) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂) hu_c1.continuousOn
          (fun t ht ↦ (hu_c1.differentiableOn one_ne_zero t
            (interior_subset ht)).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Icc_mem_nhds (by
              rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))))
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        exact hnn.trans (hu'_mono hs₁_mem (Ioo_subset_Icc_self ht) ht.1.le)
      exact mul_le_mul_of_nonneg_right
        (hC2.monotoneOn_deriv (hu_pos s₁ hs₁_mem) (hu_pos s₂ hs₂_mem)
          (hu_mono hs₁_mem hs₂_mem hs₁₂.le)) hnn
    · have hu_anti : AntitoneOn u (Icc s₁ s₂) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) hu_c1.continuousOn
          (fun t ht ↦ (hu_c1.differentiableOn one_ne_zero t
            (interior_subset ht)).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Icc_mem_nhds (by
              rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))))
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        exact ((hu'_mono (Ioo_subset_Icc_self ht) hs₂_mem ht.2.le).trans heq.symm.le).trans hnp
      exact mul_le_mul_of_nonpos_right
        (hC2.monotoneOn_deriv (hu_pos s₂ hs₂_mem) (hu_pos s₁ hs₁_mem)
          (hu_anti hs₁_mem hs₂_mem hs₁₂.le)) hnp
  · exact (mul_deriv_strict_of_lt hs₁₂ hC2 hu_c1 hu_pos hu'_mono hlt).le

private theorem convexOn_loss_abs_sub {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    (t₀ : ℝ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ ρ |t - t₀|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : |a * x + b * y - t₀| ≤ a * |x - t₀| + b * |y - t₀| := by
    have hsplit : a * x + b * y - t₀ = a * (x - t₀) + b * (y - t₀) := by
      calc a * x + b * y - t₀ = a * x + b * y - (a + b) * t₀ := by rw [hab, one_mul]
        _ = a * (x - t₀) + b * (y - t₀) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (hC1.monotoneOn (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (by positivity)) htri).trans
    ((hC2.convexOn hC1).2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) ha hb hab)

private theorem strictConvexOn_loss_abs_sub {ρ : ℝ → ℝ} (hC3 : IsLossC3 ρ) (t₀ : ℝ) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ ρ |t - t₀|) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsplit : a * x + b * y - t₀ = a * (x - t₀) + b * (y - t₀) := by
    calc a * x + b * y - t₀ = a * x + b * y - (a + b) * t₀ := by rw [hab, one_mul]
      _ = a * (x - t₀) + b * (y - t₀) := by ring
  have hne : x - t₀ ≠ y - t₀ := sub_left_injective.ne hxy
  simpa only [smul_eq_mul, hsplit] using
    hC3.strictConvexOn_abs.2 (mem_univ (x - t₀)) (mem_univ (y - t₀)) hne ha hb hab

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt_of_le_supportRadiusC2
    {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC2 I M) {r : ℝ} (hr_pos : 0 < r)
    (hr_coe : ENNReal.ofReal r ≤ r₀) :
    IsSectionalCurvatureLe I M (sectionalCurvatureSup I M).toReal ∧
      ENNReal.ofReal (2 * r) ≤ injectivityRadius I M ∧
      (0 < (sectionalCurvatureSup I M).toReal →
        2 * r ≤ Real.pi / (2 * Real.sqrt (sectionalCurvatureSup I M).toReal)) := by
  have hcurv_lt_top : sectionalCurvatureSup I M < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have h0 : supportRadiusC2 I M = 0 := by simp [supportRadiusC2_def, htop]
    rw [h0] at hr₀_le
    exact ((ENNReal.ofReal_pos.mpr hr_pos).trans_le (hr_coe.trans hr₀_le)).false
  set Δ : ℝ := (sectionalCurvatureSup I M).toReal
  have hΔ : IsSectionalCurvatureLe I M Δ :=
    isSectionalCurvatureLe_toReal_sectionalCurvatureSup hcurv_lt_top
  have hr_bound : ENNReal.ofReal r ≤ supportRadiusC2OfBound I M Δ := by
    refine (hr_coe.trans hr₀_le).trans ?_
    simp [supportRadiusC2_def, hcurv_lt_top.ne, Δ]
  have hmul2 : ENNReal.ofReal (2 * r) ≤ (2 : ℝ≥0∞) * supportRadiusC2OfBound I M Δ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hr_bound 2
  rw [supportRadiusC2OfBound_def, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul] at hmul2
  refine ⟨hΔ, hmul2.trans (min_le_right _ _), fun hΔ_pos ↦ ?_⟩
  have hcurv := hmul2.trans (min_le_left _ _)
  simp only [hΔ_pos, ↓reduceIte] at hcurv
  exact (ENNReal.ofReal_le_ofReal_iff
    (div_nonneg Real.pi_pos.le (mul_nonneg zero_le_two (Real.sqrt_nonneg Δ)))).mp hcurv

private lemma dist_lt_two_mul_of_mem_ball {p₀ x y : M} {r : ℝ}
    (hx : x ∈ Metric.ball p₀ r) (hy : y ∈ Metric.ball p₀ r) :
    dist x y < 2 * r := by
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hy_lt : dist p₀ y < r := by simpa only [dist_comm] using Metric.mem_ball.mp hy
  calc dist x y ≤ dist x p₀ + dist p₀ y := dist_triangle x p₀ y
    _ < r + r := by rw [dist_comm x p₀]; linarith
    _ = 2 * r := by ring

private lemma exists_normalDomain_ball_containing_segment [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {r L : ℝ} (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r) :
    ∃ R' : ℝ, 0 < R' ∧ R' < 2 * r ∧ ENNReal.ofReal R' < injectivityRadius I M ∧
      IsNormalDomain I M x (Metric.ball 0 R') ∧ ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball x R' := by
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hR'_pos : 0 < (dist p₀ x + r + 2 * r) / 2 := by linarith [dist_nonneg (x := p₀) (y := x)]
  have hR'_lt : (dist p₀ x + r + 2 * r) / 2 < 2 * r := by linarith
  have hR'_inj : ENNReal.ofReal ((dist p₀ x + r + 2 * r) / 2) < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr)).mpr hR'_lt).trans_le hr_inj
  refine ⟨(dist p₀ x + r + 2 * r) / 2, hR'_pos, hR'_lt, hR'_inj,
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj x, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm]
  have hγt_lt : dist p₀ (γ t) < r := by
    simpa only [dist_comm] using Metric.mem_ball.mp (hγ_ball t ht)
  calc dist x (γ t) ≤ dist x p₀ + dist p₀ (γ t) := dist_triangle x p₀ (γ t)
    _ < dist p₀ x + r := by rw [dist_comm x p₀]; linarith
    _ < (dist p₀ x + r + 2 * r) / 2 := by linarith

private theorem dist_comp_geodesic_c2_and_secondDeriv_nonneg [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r L : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → 2 * r ≤ Real.pi / (2 * Real.sqrt Δ))
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (_hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r)
    (hx_not : ∀ t ∈ Icc 0 L, γ t ≠ x) :
    ContDiffOn ℝ 2 (fun t ↦ dist x (γ t)) (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L, HasDerivAt (fun s ↦ dist x (γ s))
        (inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t)) t) ∧
      (∀ t ∈ Icc 0 L, 0 ≤ deriv (deriv (fun s ↦ dist x (γ s))) t) ∧
      (x ∉ γ '' Icc (-(2 * r)) (L + 2 * r) →
        ∀ t ∈ Icc 0 L, 0 < deriv (deriv (fun s ↦ dist x (γ s))) t) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨R', hR'_pos, _, hR'_inj, hUx, hγ_ball_x⟩ :=
    exists_normalDomain_ball_containing_segment hr hr_inj hx hγ_ball
  have hd_c2 : ∀ t ∈ Icc 0 L, ContDiffAt ℝ 2 (fun s ↦ dist x (γ s)) t := fun t ht ↦ by
    have hd_md : ContMDiffAt I 𝓘(ℝ) 2 (dist x) (γ t) :=
      (contMDiffAt_dist_of_mem_ball_ne hUx (hγ_ball_x t ht) (hx_not t ht)).of_le (by simp)
    have hγ_md : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
      ((isGeodesicCurveOn_univ.mpr hγ).contMDiffOn t (mem_univ t)).contMDiffAt Filter.univ_mem
    exact contMDiffAt_iff_contDiffAt.mp (hd_md.comp t hγ_md)
  have hd_d1 : ∀ t ∈ Icc 0 L, HasDerivAt (fun s ↦ dist x (γ s))
      (inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t)) t := fun t ht ↦ by
    have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist x) (γ t) :=
      (contMDiffAt_dist_of_mem_ball_ne hUx (hγ_ball_x t ht) (hx_not t ht)).mdifferentiableAt
        (by simp)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn t (mem_univ t)).mdifferentiableAt
        Filter.univ_mem
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp t hγ_md.hasMFDerivAt)
    refine hasDerivAt_iff_hasFDerivAt.mpr
      (hm.congr_fderiv (ContinuousLinearMap.ext fun (s : ℝ) ↦ ?_))
    change mvfderiv I (dist x) (γ t) ((mfderiv 𝓘(ℝ, ℝ) I γ t) s) =
      s • inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t)
    rw [mfderiv_curve_apply, map_smul, inner_mgradient, smul_eq_mul]
  have hd_d2 : ∀ t ∈ Icc 0 L, HasDerivAt (deriv (fun s ↦ dist x (γ s)))
      (hessian I (dist x) (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := fun t ht ↦
    hasDerivAt_secondDeriv_comp_geodesic
      ((contMDiffAt_dist_of_mem_ball_ne hUx (hγ_ball_x t ht) (hx_not t ht)).of_le (by simp)) hγ
  have hbound_d : ∀ t ∈ Icc 0 L, 0 < Δ → dist x (γ t) < Real.pi / (2 * Real.sqrt Δ) :=
    fun t ht hΔ_pos ↦ by
      have hd_lt_2r : dist x (γ t) < 2 * r := dist_lt_two_mul_of_mem_ball hx (hγ_ball t ht)
      have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
      have h1 := hr_curv hΔ_pos
      rw [le_div_iff₀' (mul_pos zero_lt_two hω)] at h1
      rw [lt_div_iff₀' (mul_pos zero_lt_two hω)]
      have h2 := mul_lt_mul_of_pos_left hd_lt_2r (mul_pos zero_lt_two hω)
      linarith
  have hhess_ge : ∀ t ∈ Icc 0 L,
      curvatureCotangent Δ (dist x (γ t)) *
        (1 - inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t) ^ 2) ≤
      deriv (deriv (fun s ↦ dist x (γ s))) t := fun t ht ↦ by
    rw [(hd_d2 t ht).deriv]
    have hdom : 0 < Δ → dist x (γ t) < Real.pi / Real.sqrt Δ := fun hΔ_pos ↦
      (hbound_d t ht hΔ_pos).trans (div_lt_div_of_pos_left Real.pi_pos
        (Real.sqrt_pos.mpr hΔ_pos) (by linarith [Real.sqrt_pos.mpr hΔ_pos]))
    have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq hUx (hγ_ball_x t ht) (hx_not t ht)
      hdom (fun s _ w hli ↦ hΔ _ w _ hli) (curveVelocity I γ t)
    have hspeed_t : ‖curveVelocity I γ t‖ = 1 := by
      rw [← hγ.norm_curveVelocity_eq 0 t, hspeed]
    rwa [hspeed_t, one_pow] at hcomp
  have hcot_pos : ∀ t ∈ Icc 0 L, 0 < curvatureCotangent Δ (dist x (γ t)) := fun t ht ↦
    curvatureCotangent_pos_of_lt_pi_div_two_sqrt (dist_pos.mpr (hx_not t ht).symm)
      (hbound_d t ht)
  have hsin_nn : ∀ t ∈ Icc 0 L,
      0 ≤ 1 - inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t) ^ 2 := fun t ht ↦ by
    have hgrad_norm : ‖mgradient I (dist x) (γ t)‖ = 1 :=
      norm_mgradient_dist_eq_one hUx (hγ_ball_x t ht) (hx_not t ht)
    have hvel_norm : ‖curveVelocity I γ t‖ = 1 := by
      rw [← hγ.norm_curveVelocity_eq 0 t, hspeed]
    have hcs : |inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t)| ≤ 1 := by
      simpa only [hgrad_norm, hvel_norm, mul_one] using
        abs_real_inner_le_norm (mgradient I (dist x) (γ t)) (curveVelocity I γ t)
    have hsq : inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t)),
        sq_abs (inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t))]
    linarith
  refine ⟨fun t ht ↦ (hd_c2 t ht).contDiffWithinAt, hd_d1,
    fun t ht ↦ (mul_nonneg (hcot_pos t ht).le (hsin_nn t ht)).trans (hhess_ge t ht),
    fun hx_img t ht ↦ ?_⟩
  refine lt_of_lt_of_le (mul_pos (hcot_pos t ht) ?_) (hhess_ge t ht)
  have hnn := hsin_nn t ht
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  have hsq1 : inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t) ^ 2 = 1 := by linarith
  have hgrad_norm : ‖mgradient I (dist x) (γ t)‖ = 1 :=
    norm_mgradient_dist_eq_one hUx (hγ_ball_x t ht) (hx_not t ht)
  have hvel_norm : ‖curveVelocity I γ t‖ = 1 := by
    rw [← hγ.norm_curveVelocity_eq 0 t, hspeed]
  have hU_t : IsNormalDomain I M (γ t) (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj (γ t)
  have hx_ball_t : x ∈ Metric.ball (γ t) R' := by
    rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.mp (hγ_ball_x t ht)
  have hgrad_log := mgradient_dist_eq_neg_inv_dist_smul_riemannianLog hU_t hUx hx_ball_t
    (hx_not t ht).symm
  have hd_pos : 0 < dist (γ t) x := dist_pos.mpr (hx_not t ht)
  have hd_lt_2r : dist (γ t) x < 2 * r := dist_lt_two_mul_of_mem_ball (hγ_ball t ht) hx
  have hlog_exp : riemannianExp I M (γ t) (riemannianLog I M (γ t) (Metric.ball 0 R') x) = x :=
    riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hU_t hx_ball_t)
  obtain ⟨w, _, hw_exp⟩ := exists_unit_tangent_shift hγ hspeed (rfl : γ t = γ t)
  have hw_eq : w = curveVelocity I γ t := by
    have h1 := isGeodesicCurve_shift hγ t
    have hvel0 := curveVelocity_riemannianExp_smul_zero (γ t) w
    have hcurve_eq : (fun s : ℝ ↦ riemannianExp I M (γ t) (s • w)) = fun s : ℝ ↦ γ (t + s) :=
      funext fun s ↦ (hw_exp s).symm
    rw [hcurve_eq] at hvel0
    exact hvel0.symm.trans h1.2
  rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
  · have hdiff_sq : ‖mgradient I (dist x) (γ t) - curveVelocity I γ t‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hgrad_norm, hvel_norm, h1]; ring
    have hvec_eq : mgradient I (dist x) (γ t) = curveVelocity I γ t :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hneg_w : -((dist (γ t) x)⁻¹ • riemannianLog I M (γ t) (Metric.ball 0 R') x) = w := by
      rw [← hgrad_log, hvec_eq, hw_eq]
    have hlog_eq : riemannianLog I M (γ t) (Metric.ball 0 R') x = (-dist (γ t) x) • w := by
      rw [← hneg_w, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    exact hx_img ⟨t + (-dist (γ t) x), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [hw_exp, ← hlog_eq, hlog_exp]⟩
  · have hsum_sq : ‖mgradient I (dist x) (γ t) + curveVelocity I γ t‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hgrad_norm, hvel_norm, hm1]; ring
    have hvec_eq : mgradient I (dist x) (γ t) = -curveVelocity I γ t :=
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq))
    have hpos_w : (dist (γ t) x)⁻¹ • riemannianLog I M (γ t) (Metric.ball 0 R') x = w := by
      apply neg_injective
      rw [← hgrad_log, hvec_eq, hw_eq]
    have hlog_eq : riemannianLog I M (γ t) (Metric.ball 0 R') x = dist (γ t) x • w := by
      rw [← hpos_w, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    exact hx_img ⟨t + dist (γ t) x, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [hw_exp, ← hlog_eq, hlog_exp]⟩

/-- Under `(C1)` and `(C2)`, for every `x ∈ Metric.ball p₀ r`, the radial loss along a unit-speed
minimizing geodesic segment `γ` inside `Metric.ball p₀ r` is convex on `[0, L]`. -/
theorem convexOn_loss_dist_comp_geodesic [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {Δ r L : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → 2 * r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r) :
    ConvexOn ℝ (Icc 0 L) (fun t ↦ ρ (dist x (γ t))) := by
  by_cases hx_hit : ∃ t₀ ∈ Icc 0 L, γ t₀ = x
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := hx_hit
    obtain ⟨R', hR'_pos, _, _, hUx, hγ_ball_x⟩ :=
      exists_normalDomain_ball_containing_segment hr hr_inj hx hγ_ball
    have heq : EqOn (fun t ↦ ρ |t - t₀|) (fun t ↦ ρ (dist x (γ t))) (Icc 0 L) := fun t ht ↦ by
      dsimp only
      rw [dist_eq_abs_sub_of_mem_normalBall hUx hR'_pos hγ hspeed hγ_ball_x ht₀ ht₀_eq ht]
    exact ((convexOn_loss_abs_sub hC1 hC2 t₀).subset (subset_univ _) (convex_Icc 0 L)).congr heq
  · push Not at hx_hit
    obtain ⟨hu_c2, hu_d1, hu_sec, _⟩ := dist_comp_geodesic_c2_and_secondDeriv_nonneg
      hΔ hr hr_inj hr_curv hx hγ hspeed hL hγ_ball hx_hit
    have hu_c1 : ContDiffOn ℝ 1 (fun t ↦ dist x (γ t)) (Icc 0 L) := hu_c2.of_le (by simp)
    have hu_pos : ∀ t ∈ Icc 0 L, 0 < dist x (γ t) := fun t ht ↦
      dist_pos.mpr (hx_hit t ht).symm
    have hu'_cont : ContinuousOn (deriv (fun s ↦ dist x (γ s))) (Icc 0 L) := by
      have h1 := (hu_c2.derivWithin (m := 1) (n := 2) (uniqueDiffOn_Icc hL) le_rfl).continuousOn
      refine h1.congr fun t ht ↦ ?_
      rw [(hu_d1 t ht).deriv, (hu_d1 t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL t ht)]
    have hu'_mono : MonotoneOn (deriv (fun s ↦ dist x (γ s))) (Icc 0 L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hu'_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact (((contDiffOn_deriv_Ioo_of_Icc hu_c2).1.differentiableOn one_ne_zero t
          ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).differentiableWithinAt
      · rw [interior_Icc] at ht
        exact hu_sec t (Ioo_subset_Icc_self ht)
    have hcomp_diff : ∀ t ∈ interior (Icc 0 L),
        HasDerivAt (fun s ↦ ρ (dist x (γ s)))
          (derivWithin ρ (Ici 0) (dist x (γ t)) * deriv (fun s ↦ dist x (γ s)) t) t :=
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_icc := Ioo_subset_Icc_self ht
        have hρ_diff := (hC2.differentiableOn_Ioi (dist x (γ t)) (hu_pos t ht_icc)).differentiableAt
          (Ioi_mem_nhds (hu_pos t ht_icc))
        rw [derivWithin_Ici_eq_deriv (hu_pos t ht_icc), (hu_d1 t ht_icc).deriv]
        exact hρ_diff.hasDerivAt.comp t (hu_d1 t ht_icc)
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 L)
      (hC1.continuousOn.comp hu_c1.continuousOn fun _ _ ↦ dist_nonneg)
      (fun t ht ↦ (hcomp_diff t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    rw [(hcomp_diff s₁ (by rwa [interior_Icc])).deriv,
      (hcomp_diff s₂ (by rwa [interior_Icc])).deriv]
    rcases hs₁₂.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hsub : Icc s₁ s₂ ⊆ Icc 0 L := Icc_subset_Icc hs₁.1.le hs₂.2.le
      exact mul_deriv_le_of_nonneg_of_mono hlt hC2 (hu_c1.mono hsub)
        (fun t ht ↦ hu_pos t (hsub ht)) (hu'_mono.mono hsub)

/-- Under `(C1)` and `(C2)`, if `x ∈ Metric.ball p₀ r \ γ '' Icc (-(2 * r)) (L + 2 * r)`, the
radial loss along `γ` is strictly convex on `[0, L]`. -/
theorem strictConvexOn_loss_dist_comp_geodesic_of_not_mem_image_Icc [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r L : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → 2 * r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r)
    (hx_img : x ∉ γ '' Icc (-(2 * r)) (L + 2 * r)) :
    StrictConvexOn ℝ (Icc 0 L) (fun t ↦ ρ (dist x (γ t))) := by
  have hx_not : ∀ t ∈ Icc 0 L, γ t ≠ x := fun t ht h ↦
    hx_img ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩
  obtain ⟨hu_c2, hu_d1, _, hu_sec_pos⟩ := dist_comp_geodesic_c2_and_secondDeriv_nonneg
    hΔ hr hr_inj hr_curv hx hγ hspeed hL hγ_ball hx_not
  have hu_c1 : ContDiffOn ℝ 1 (fun t ↦ dist x (γ t)) (Icc 0 L) := hu_c2.of_le (by simp)
  have hu_pos : ∀ t ∈ Icc 0 L, 0 < dist x (γ t) := fun t ht ↦
    dist_pos.mpr (hx_not t ht).symm
  have hu'_cont : ContinuousOn (deriv (fun s ↦ dist x (γ s))) (Icc 0 L) := by
    have h1 := (hu_c2.derivWithin (m := 1) (n := 2) (uniqueDiffOn_Icc hL) le_rfl).continuousOn
    refine h1.congr fun t ht ↦ ?_
    rw [(hu_d1 t ht).deriv, (hu_d1 t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL t ht)]
  have hu'_strict : StrictMonoOn (deriv (fun s ↦ dist x (γ s))) (Icc 0 L) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 L) hu'_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hu_sec_pos hx_img t (Ioo_subset_Icc_self ht)
  have hcomp_diff : ∀ t ∈ interior (Icc 0 L),
      HasDerivAt (fun s ↦ ρ (dist x (γ s)))
        (derivWithin ρ (Ici 0) (dist x (γ t)) * deriv (fun s ↦ dist x (γ s)) t) t :=
    fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht_icc := Ioo_subset_Icc_self ht
      have hρ_diff := (hC2.differentiableOn_Ioi (dist x (γ t)) (hu_pos t ht_icc)).differentiableAt
        (Ioi_mem_nhds (hu_pos t ht_icc))
      rw [derivWithin_Ici_eq_deriv (hu_pos t ht_icc), (hu_d1 t ht_icc).deriv]
      exact hρ_diff.hasDerivAt.comp t (hu_d1 t ht_icc)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 L)
    (hC1.continuousOn.comp hu_c1.continuousOn fun _ _ ↦ dist_nonneg) ?_
  rw [interior_Icc]
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [(hcomp_diff s₁ (by rwa [interior_Icc])).deriv,
    (hcomp_diff s₂ (by rwa [interior_Icc])).deriv]
  have hsub : Icc s₁ s₂ ⊆ Icc 0 L := Icc_subset_Icc hs₁.1.le hs₂.2.le
  exact mul_deriv_strict_of_lt hs₁₂ hC2 (hu_c1.mono hsub)
    (fun t ht ↦ hu_pos t (hsub ht)) (hu'_strict.monotoneOn.mono hsub)
    (hu'_strict (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hs₂) hs₁₂)

/-- Under `(C1)` and `(C2)`, if `x ∈ Metric.ball p₀ r \ Set.range γ`, the radial loss along `γ`
is strictly convex on `[0, L]`. -/
theorem strictConvexOn_loss_dist_comp_geodesic_of_not_mem_range [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r L : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → 2 * r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r)
    (hx_range : x ∉ Set.range γ) :
    StrictConvexOn ℝ (Icc 0 L) (fun t ↦ ρ (dist x (γ t))) :=
  strictConvexOn_loss_dist_comp_geodesic_of_not_mem_image_Icc hΔ hr hr_inj hr_curv hC1 hC2 hx
    hγ hspeed hL hγ_ball fun ⟨s, _, hs⟩ ↦ hx_range ⟨s, hs⟩

/-- Under `(C1)` and `(C3)`, for every `x ∈ Metric.ball p₀ r`, the radial loss along a unit-speed
minimizing geodesic segment `γ` inside `Metric.ball p₀ r` is strictly convex on `[0, L]` whenever
`0 < Δ → 2 * r ≤ π / (2 √Δ)`. -/
theorem strictConvexOn_loss_dist_comp_geodesic_of_isLossC3 [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r L : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → 2 * r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (_hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ)
    {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ r) :
    StrictConvexOn ℝ (Icc 0 L) (fun t ↦ ρ (dist x (γ t))) := by
  by_cases hx_hit : ∃ t₀ ∈ Icc 0 L, γ t₀ = x
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := hx_hit
    obtain ⟨R', hR'_pos, _, _, hUx, hγ_ball_x⟩ :=
      exists_normalDomain_ball_containing_segment hr hr_inj hx hγ_ball
    have heq : EqOn (fun t ↦ ρ |t - t₀|) (fun t ↦ ρ (dist x (γ t))) (Icc 0 L) := fun t ht ↦ by
      dsimp only
      rw [dist_eq_abs_sub_of_mem_normalBall hUx hR'_pos hγ hspeed hγ_ball_x ht₀ ht₀_eq ht]
    exact ((strictConvexOn_loss_abs_sub hC3 t₀).subset (subset_univ _) (convex_Icc 0 L)).congr heq
  · push Not at hx_hit
    obtain ⟨hu_c2, hu_d1, hu_sec, _⟩ := dist_comp_geodesic_c2_and_secondDeriv_nonneg
      hΔ hr hr_inj hr_curv hx hγ hspeed hL hγ_ball hx_hit
    have hu_c1 : ContDiffOn ℝ 1 (fun t ↦ dist x (γ t)) (Icc 0 L) := hu_c2.of_le (by simp)
    have hu_pos : ∀ t ∈ Icc 0 L, 0 < dist x (γ t) := fun t ht ↦
      dist_pos.mpr (hx_hit t ht).symm
    have hcomp_c2 : ContDiffOn ℝ 2 (fun t ↦ ρ (dist x (γ t))) (Icc 0 L) := fun t ht ↦
      (hC3.contDiffOn.contDiffAt (Ici_mem_nhds (hu_pos t ht))).comp_contDiffWithinAt t (hu_c2 t ht)
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 L) hcomp_c2.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc := Ioo_subset_Icc_self ht
    have hρ_d1 : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x (γ t))) (dist x (γ t)) := by
      have hdiff := (hC3.differentiableOn (dist x (γ t)) (hu_pos t ht_icc).le).differentiableAt
        (Ici_mem_nhds (hu_pos t ht_icc))
      rw [derivWithin_Ici_eq_deriv (hu_pos t ht_icc)]
      exact hdiff.hasDerivAt
    have hρ_d2 : HasDerivAt (derivWithin ρ (Ici 0))
        (iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t))) (dist x (γ t)) := by
      have hdiff := (hC3.differentiableOn_derivWithin (dist x (γ t))
        (hu_pos t ht_icc).le).differentiableAt (Ici_mem_nhds (hu_pos t ht_icc))
      rw [show iteratedDerivWithin 2 ρ (Ici 0) = derivWithin (derivWithin ρ (Ici 0)) (Ici 0) by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one],
        derivWithin_Ici_eq_deriv (hu_pos t ht_icc)]
      exact hdiff.hasDerivAt
    have hev_d1 : deriv (fun s ↦ ρ (dist x (γ s))) =ᶠ[𝓝 t]
        fun s ↦ derivWithin ρ (Ici 0) (dist x (γ s)) * deriv (fun z ↦ dist x (γ z)) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_icc := Ioo_subset_Icc_self hs
      have hρs : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x (γ s))) (dist x (γ s)) := by
        have hdiff := (hC3.differentiableOn (dist x (γ s)) (hu_pos s hs_icc).le).differentiableAt
          (Ici_mem_nhds (hu_pos s hs_icc))
        rw [derivWithin_Ici_eq_deriv (hu_pos s hs_icc)]
        exact hdiff.hasDerivAt
      exact (hρs.comp s (hu_d1 s hs_icc)).deriv.trans (by rw [(hu_d1 s hs_icc).deriv])
    have hd2 : HasDerivAt (deriv (fun s ↦ ρ (dist x (γ s))))
        (iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t)) *
            deriv (fun z ↦ dist x (γ z)) t ^ 2 +
          derivWithin ρ (Ici 0) (dist x (γ t)) *
            deriv (deriv (fun z ↦ dist x (γ z))) t) t := by
      have h1 := (hρ_d2.comp t (hu_d1 t ht_icc)).mul
        (hasDerivAt_deriv_of_contDiffOn_Ioo hu_c2 ht)
      refine (h1.congr_of_eventuallyEq hev_d1).congr_deriv ?_
      dsimp only [Function.comp_def]
      rw [(hu_d1 t ht_icc).deriv]
      ring
    change 0 < deriv (deriv (fun s ↦ ρ (dist x (γ s)))) t
    rw [hd2.deriv]
    have hρ'_pos : 0 < derivWithin ρ (Ici 0) (dist x (γ t)) :=
      hC3.derivWithin_pos (hu_pos t ht_icc)
    have hρ''_pos : 0 < iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t)) :=
      hC3.secondDeriv_pos (hu_pos t ht_icc)
    have hu'_sq_nn : 0 ≤ deriv (fun z ↦ dist x (γ z)) t ^ 2 := sq_nonneg _
    have hu''_nn : 0 ≤ deriv (deriv (fun z ↦ dist x (γ z))) t := hu_sec t ht_icc
    have hsum_pos : 0 < deriv (fun z ↦ dist x (γ z)) t ^ 2 +
        deriv (deriv (fun z ↦ dist x (γ z))) t := by
      rcases hu'_sq_nn.eq_or_lt with hsq0 | hsq_pos
      · have hd1_zero : inner ℝ (mgradient I (dist x) (γ t)) (curveVelocity I γ t) = 0 := by
          rw [← (hu_d1 t ht_icc).deriv]
          exact sq_eq_zero_iff.mp hsq0.symm
        obtain ⟨R', hR'_pos, _, _, hUx, hγ_ball_all⟩ :=
          exists_normalDomain_ball_containing_segment hr hr_inj hx hγ_ball
        have hγ_ball_x : γ t ∈ Metric.ball x R' := hγ_ball_all t ht_icc
        have hdom : 0 < Δ → dist x (γ t) < Real.pi / Real.sqrt Δ := fun hΔ_pos ↦ by
          have hd_lt_2r : dist x (γ t) < 2 * r := dist_lt_two_mul_of_mem_ball hx (hγ_ball t ht_icc)
          have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
          have h1 := hr_curv hΔ_pos
          rw [le_div_iff₀' (mul_pos zero_lt_two hω)] at h1
          rw [lt_div_iff₀' hω]; nlinarith [Real.pi_pos]
        have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq hUx hγ_ball_x (hx_hit t ht_icc)
          hdom (fun s _ w hli ↦ hΔ _ w _ hli) (curveVelocity I γ t)
        have hspeed_t : ‖curveVelocity I γ t‖ = 1 := by
          rw [← hγ.norm_curveVelocity_eq 0 t, hspeed]
        rw [hspeed_t, one_pow, hd1_zero] at hcomp
        have hd2_eq : deriv (deriv (fun z ↦ dist x (γ z))) t =
            hessian I (dist x) (γ t) (curveVelocity I γ t) (curveVelocity I γ t) :=
          (hasDerivAt_secondDeriv_comp_geodesic
            ((contMDiffAt_dist_of_mem_ball_ne hUx hγ_ball_x (hx_hit t ht_icc)).of_le (by simp))
            hγ).deriv
        have hcot_pos := curvatureCotangent_pos_of_lt_pi_div_two_sqrt (hu_pos t ht_icc)
          fun hΔ_pos ↦ by
            have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
            have h1 := hr_curv hΔ_pos
            rw [le_div_iff₀' (mul_pos zero_lt_two hω)] at h1
            have hd_lt_2r : dist x (γ t) < 2 * r :=
              dist_lt_two_mul_of_mem_ball hx (hγ_ball t ht_icc)
            rw [lt_div_iff₀' (mul_pos zero_lt_two hω)]
            have h2 := mul_lt_mul_of_pos_left hd_lt_2r (mul_pos zero_lt_two hω)
            linarith
        linarith
      · linarith
    rcases hu'_sq_nn.eq_or_lt with hsq0 | hsq_pos
    · have hu''_pos : 0 < deriv (deriv (fun z ↦ dist x (γ z))) t := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hρ''_pos.le hu'_sq_nn) (mul_pos hρ'_pos hu''_pos)
    · exact add_pos_of_pos_of_nonneg (mul_pos hρ''_pos hsq_pos) (mul_nonneg hρ'_pos.le hu''_nn)

omit [MetricSpace M] in
private theorem integral_midpoint_lt_of_ae_le_of_pos_measure [MeasurableSpace M]
    {μ : Measure M} {f g : M → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ x ∂μ, f x ≤ g x)
    {A : Set M} (_hA_meas : MeasurableSet A) (hA_pos : 0 < μ A)
    (hlt_A : ∀ x ∈ A, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hsub_nn : ∀ᵐ x ∂μ, 0 ≤ g x - f x := hle.mono fun x hx ↦ sub_nonneg.mpr hx
  have hset_pos : 0 < ∫ x in A, (g x - f x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hsub_nn)
      (hg.sub hf).integrableOn]
    have hsub : A ⊆ Function.support (fun x ↦ g x - f x) ∩ A := fun x hx ↦
      ⟨Function.mem_support.mpr (sub_ne_zero.mpr (hlt_A x hx).ne'), hx⟩
    exact hA_pos.trans_le (measure_mono hsub)
  have htot_pos : 0 < ∫ x, (g x - f x) ∂μ :=
    hset_pos.trans_le (setIntegral_le_integral (hg.sub hf) hsub_nn)
  rw [integral_sub hg hf] at htot_pos
  linarith

/-- **Theorem 2(a) (`\label{thm:unique:pop}`(a))**: Under `(C1)`, `(C2)`, `(A1)`, `(A2)`
(with `r₀ ≤ supportRadiusC2 I M`), and non-geodesic support (`¬ IsSupportedOnGeodesic I μ`), the
population M-estimator is unique. -/
theorem unique_populationMEstimator_of_isLossC2 [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC2 I M)
    (hA2 : IsSupportedInBall μ r₀) (hnot_geo : ¬ IsSupportedOnGeodesic I μ) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  obtain ⟨m_ex, hm_ex⟩ := nonempty_populationMEstimatorSet I hC1 hA1
  refine ⟨m_ex, hm_ex, fun m' hm' ↦ ?_⟩
  by_contra hne
  have hm'_le : ∫ x, ρ (dist x m') ∂μ ≤ ∫ x, ρ (dist x m_ex) ∂μ :=
    (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm' m_ex
  have hm_ex_le : ∫ x, ρ (dist x m_ex) ∂μ ≤ ∫ x, ρ (dist x m') ∂μ :=
    (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex m'
  have hinv2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  by_cases hr₀_top : r₀ = ⊤
  · subst hr₀_top
    obtain ⟨p₀, r, hr_pos, hr_coe, _, hE_sub⟩ := exists_ball_superset_populationMEstimatorSet I
      hC1 (Or.inl hC2) hA1 (hr₀_le.trans supportRadiusC2_le_supportRadiusC3) hA2
    obtain ⟨hΔ, hr_inj, hr_curv⟩ :=
      two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt_of_le_supportRadiusC2
        hr₀_le hr_pos hr_coe
    have hsup_top : supportRadiusC2 I M = ⊤ := top_le_iff.mp hr₀_le
    have hcurv_nonpos : ¬ 0 < (sectionalCurvatureSup I M).toReal := by
      intro hpos
      by_cases htop : sectionalCurvatureSup I M = ⊤
      · simp [supportRadiusC2_def, htop] at hsup_top
      · simp only [supportRadiusC2_def, htop, ↓reduceIte, supportRadiusC2OfBound_def, hpos]
          at hsup_top
        have hle : (2⁻¹ : ℝ≥0∞) *
            min (ENNReal.ofReal (Real.pi / (2 * √(sectionalCurvatureSup I M).toReal)))
              (injectivityRadius I M) ≤
            (2⁻¹ : ℝ≥0∞) *
              ENNReal.ofReal (Real.pi / (2 * √(sectionalCurvatureSup I M).toReal)) :=
          mul_le_mul_right (min_le_left _ _) _
        rw [hsup_top] at hle
        exact (ENNReal.mul_ne_top hinv2_ne_top ENNReal.ofReal_ne_top) (top_le_iff.mp hle)
    have hinj_top : injectivityRadius I M = ⊤ := by
      by_cases htop : sectionalCurvatureSup I M = ⊤
      · simp [supportRadiusC2_def, htop] at hsup_top
      · simp only [supportRadiusC2_def, htop, ↓reduceIte, supportRadiusC2OfBound_def,
          hcurv_nonpos] at hsup_top
        have hle : (2⁻¹ : ℝ≥0∞) * min ⊤ (injectivityRadius I M) ≤
            (2⁻¹ : ℝ≥0∞) * injectivityRadius I M :=
          mul_le_mul_right (min_le_right _ _) _
        rw [hsup_top, top_le_iff] at hle
        by_contra hinj_ne
        exact ENNReal.mul_ne_top hinv2_ne_top hinj_ne hle
    obtain ⟨v, ⟨hv_norm, hv_exp, hv_seg⟩, _⟩ := existsUnique_minimizing_geodesic_mem_ball
      hΔ hr_pos hr_inj (fun h ↦ by linarith [hr_curv h, hr_pos]) (hE_sub hm') (hE_sub hm_ex) hne
    set L : ℝ := dist m' m_ex
    have hL : 0 < L := dist_pos.mpr hne
    let γ : ℝ → M := fun t ↦ riemannianExp I M m' (t • v)
    have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul m' v
    have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
      (norm_curveVelocity_riemannianExp_smul_zero m' v).trans hv_norm
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hγ_cont : Continuous γ :=
      (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn).continuous
    have hγ_dist : ∀ t : ℝ, dist m' (γ t) = |t| := fun t ↦ by
      have hRt : ENNReal.ofReal (|t| + 1) < injectivityRadius I M :=
        hinj_top ▸ ENNReal.ofReal_lt_top
      have hUm' : IsNormalDomain I M m' (Metric.ball 0 (|t| + 1)) :=
        isNormalDomain_ball_of_lt_inj (by positivity) hRt m'
      exact dist_riemannianExp_smul_of_norm_one hUm' hv_norm (lt_add_one |t|)
    have hrange_closed : IsClosed (Set.range γ) := by
      refine isSeqClosed_iff_isClosed.mp fun a y ha hy ↦ ?_
      choose t ht using ha
      have htend_dist : Tendsto (fun n ↦ |t n|) atTop (𝓝 (dist m' y)) := by
        have h_cont : Tendsto (fun z : M ↦ dist m' z) (𝓝 y) (𝓝 (dist m' y)) :=
          (continuous_const.dist continuous_id).continuousAt.tendsto
        refine (h_cont.comp hy).congr fun n ↦ ?_
        dsimp only [Function.comp_def]
        rw [← ht n, hγ_dist]
      have hev_lt : ∀ᶠ n in atTop, |t n| < dist m' y + 1 :=
        htend_dist.eventually (gt_mem_nhds (lt_add_one (dist m' y)))
      rw [eventually_atTop] at hev_lt
      obtain ⟨N, hN⟩ := hev_lt
      let B : ℝ := max (dist m' y + 1)
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          fun k ↦ |t k|)
      have ht_mem : ∀ n : ℕ, t n ∈ Icc (-B) B := fun n ↦ by
        refine abs_le.mp ?_
        by_cases hn : n < N
        · refine le_trans ?_ (le_max_right _ _)
          exact Finset.le_sup' (fun k ↦ |t k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
        · exact (hN n (Nat.le_of_not_lt hn)).le.trans (le_max_left _ _)
      obtain ⟨t₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
      have hlim1 : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (γ t₀)) := by
        refine (hγ_cont.continuousAt.tendsto.comp hφ_tend).congr fun k ↦ ?_
        exact ht (φ k)
      have hlim2 : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 y) :=
        hy.comp hφ_mono.tendsto_atTop
      exact ⟨t₀, tendsto_nhds_unique hlim1 hlim2⟩
    have hrange_meas : MeasurableSet (Set.range γ) := hrange_closed.measurableSet
    have hcompl_open : IsOpen (Set.range γ)ᶜ := hrange_closed.isOpen_compl
    have hcompl_pos : 0 < μ (Set.range γ)ᶜ := by
      by_contra h0; push Not at h0
      refine hnot_geo ⟨γ, hγ, fun x hx ↦ ?_⟩
      by_contra hx_not
      have hpos := ((Measure.mem_support_iff_forall x).mp hx) (Set.range γ)ᶜ
        (hcompl_open.mem_nhds hx_not)
      exact hpos.not_ge h0
    have hunion_ball : (⋃ n : ℕ, Metric.ball p₀ (n + 1 : ℝ)) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x p₀)
      exact mem_iUnion.mpr ⟨n, mem_ball.mpr (hn.trans (by linarith))⟩
    have hunion_compl : (⋃ n : ℕ, Metric.ball p₀ (n + 1 : ℝ) \ Set.range γ) = (Set.range γ)ᶜ := by
      ext y
      simp only [mem_iUnion, Set.mem_sdiff, mem_compl_iff]
      constructor
      · rintro ⟨_, _, hy⟩; exact hy
      · intro hy
        have hy_u : y ∈ (⋃ n : ℕ, Metric.ball p₀ (n + 1 : ℝ)) := hunion_ball.symm ▸ mem_univ y
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy_u
        exact ⟨n, hn, hy⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 0 < μ (Metric.ball p₀ (n₀ + 1 : ℝ) \ Set.range γ) := by
      by_contra hzero; push Not at hzero
      have h0 : μ (Set.range γ)ᶜ = 0 := by
        rw [← hunion_compl]
        exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
      exact hcompl_pos.ne' h0
    set R₀ : ℝ := max r (n₀ + 1 : ℝ)
    have hR₀_pos : 0 < R₀ := hr_pos.trans_le (le_max_left _ _)
    have hseg_R₀ : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ R₀ := fun t ht ↦
      Metric.ball_subset_ball (le_max_left _ _) (hv_seg t ht)
    let A : Set M := Metric.ball p₀ R₀ \ Set.range γ
    have hA_meas : MeasurableSet A := Metric.isOpen_ball.measurableSet.diff hrange_meas
    have hA_pos : 0 < μ A := hn₀.trans_le (measure_mono (sdiff_subset_sdiff_left
      (Metric.ball_subset_ball (le_max_right _ _))))
    have hmid_eq : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * L = L / 2 := by ring
    have hlt_int := integral_midpoint_lt_of_ae_le_of_pos_measure
      (hA1.integrable hC1 (γ (L / 2)))
      (((hA1.integrable hC1 (γ 0)).const_mul (1 / 2 : ℝ)).add
        ((hA1.integrable hC1 (γ L)).const_mul (1 / 2 : ℝ)))
      (Eventually.of_forall fun x ↦ by
        set R_x : ℝ := max R₀ (dist p₀ x + 1)
        have hRx_pos : 0 < R_x := hR₀_pos.trans_le (le_max_left _ _)
        have hx_Rx : x ∈ Metric.ball p₀ R_x := by
          rw [Metric.mem_ball, dist_comm]
          exact (lt_add_one _).trans_le (le_max_right _ _)
        have hseg_Rx : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ R_x := fun t ht ↦
          Metric.ball_subset_ball (le_max_left _ _) (hseg_R₀ t ht)
        have hconv := convexOn_loss_dist_comp_geodesic hΔ hRx_pos (hinj_top ▸ le_top)
          (fun h ↦ absurd h hcurv_nonpos) hC1 hC2 hx_Rx hγ hspeed hL hseg_Rx
        have hpt := hconv.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        dsimp only [Pi.add_apply]
        simpa only [hmid_eq, smul_eq_mul] using hpt)
      hA_meas hA_pos fun x hxA ↦ by
        have hsc := strictConvexOn_loss_dist_comp_geodesic_of_not_mem_range hΔ hR₀_pos
          (hinj_top ▸ le_top) (fun h ↦ absurd h hcurv_nonpos) hC1 hC2 hxA.1 hγ hspeed hL
          hseg_R₀ hxA.2
        have hpt := hsc.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.ne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        dsimp only [Pi.add_apply]
        simpa only [hmid_eq, smul_eq_mul] using hpt
    change ∫ x, ρ (dist x (γ (L / 2))) ∂μ <
        ∫ x, ((1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L))) ∂μ at hlt_int
    rw [integral_add ((hA1.integrable hC1 (γ 0)).const_mul _)
      ((hA1.integrable hC1 (γ L)).const_mul _), integral_const_mul, integral_const_mul,
      show γ 0 = m' by simp [γ], show γ L = m_ex from hv_exp] at hlt_int
    have hmin_mid := (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex (γ (L / 2))
    linarith
  · obtain ⟨p₀, hp₀⟩ := hA2
    obtain ⟨hr_pos, hE_sub⟩ := populationMEstimatorSet_subset_ball_of_finite I hC1 hC2 hA1
      (hr₀_le.trans supportRadiusC2_le_supportRadiusC3) hr₀_top hp₀
    set r : ℝ := r₀.toReal
    have hr_coe : ENNReal.ofReal r = r₀ := ENNReal.ofReal_toReal hr₀_top
    obtain ⟨hΔ, hr_inj, hr_curv⟩ :=
      two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt_of_le_supportRadiusC2
        hr₀_le hr_pos hr_coe.le
    obtain ⟨v, ⟨hv_norm, hv_exp, hv_seg⟩, _⟩ := existsUnique_minimizing_geodesic_mem_ball
      hΔ hr_pos hr_inj (fun h ↦ by linarith [hr_curv h, hr_pos]) (hE_sub hm') (hE_sub hm_ex) hne
    set L : ℝ := dist m' m_ex
    have hL : 0 < L := dist_pos.mpr hne
    let γ : ℝ → M := fun t ↦ riemannianExp I M m' (t • v)
    have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul m' v
    have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
      (norm_curveVelocity_riemannianExp_smul_zero m' v).trans hv_norm
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hγ_cont : Continuous γ :=
      (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn).continuous
    let C : Set M := γ '' Icc (-(2 * r)) (L + 2 * r)
    have hC_closed : IsClosed C := (isCompact_Icc.image hγ_cont).isClosed
    have hp₀_ball : μ.support ⊆ Metric.ball p₀ r := by
      rwa [← Metric.eball_ofReal, hr_coe]
    have hae_ball : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r := by
      rw [ae_iff]
      exact measure_mono_null (compl_subset_compl.mpr hp₀_ball) μ.measure_compl_support
    let A : Set M := Metric.ball p₀ r \ C
    have hA_open : IsOpen A := Metric.isOpen_ball.sdiff hC_closed
    have hA_meas : MeasurableSet A := hA_open.measurableSet
    have hA_pos : 0 < μ A := by
      by_contra h0; push Not at h0
      refine hnot_geo ⟨γ, hγ, fun x hx ↦ ?_⟩
      have hx_ball : x ∈ Metric.ball p₀ r := hp₀_ball hx
      by_contra hx_range
      have hx_not_C : x ∉ C := fun ⟨s, _, hs⟩ ↦ hx_range ⟨s, hs⟩
      have hpos := ((Measure.mem_support_iff_forall x).mp hx) A
        (hA_open.mem_nhds ⟨hx_ball, hx_not_C⟩)
      exact hpos.not_ge h0
    have hmid_eq : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * L = L / 2 := by ring
    have hlt_int := integral_midpoint_lt_of_ae_le_of_pos_measure
      (hA1.integrable hC1 (γ (L / 2)))
      (((hA1.integrable hC1 (γ 0)).const_mul (1 / 2 : ℝ)).add
        ((hA1.integrable hC1 (γ L)).const_mul (1 / 2 : ℝ)))
      (hae_ball.mono fun x hx ↦ by
        have hconv := convexOn_loss_dist_comp_geodesic hΔ hr_pos hr_inj hr_curv hC1 hC2 hx
          hγ hspeed hL hv_seg
        have hpt := hconv.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        dsimp only [Pi.add_apply]
        simpa only [hmid_eq, smul_eq_mul] using hpt)
      hA_meas hA_pos fun x hxA ↦ by
        have hsc := strictConvexOn_loss_dist_comp_geodesic_of_not_mem_image_Icc hΔ hr_pos hr_inj
          hr_curv hC1 hC2 hxA.1 hγ hspeed hL hv_seg hxA.2
        have hpt := hsc.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.ne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        dsimp only [Pi.add_apply]
        simpa only [hmid_eq, smul_eq_mul] using hpt
    change ∫ x, ρ (dist x (γ (L / 2))) ∂μ <
        ∫ x, ((1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L))) ∂μ at hlt_int
    rw [integral_add ((hA1.integrable hC1 (γ 0)).const_mul _)
      ((hA1.integrable hC1 (γ L)).const_mul _), integral_const_mul, integral_const_mul,
      show γ 0 = m' by simp [γ], show γ L = m_ex from hv_exp] at hlt_int
    have hmin_mid := (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex (γ (L / 2))
    linarith

/-- **Theorem 2(b), Case I (`\label{thm:unique:pop}`(b), `Δ ≤ 0`)**: Under `(C1)`, `(C3)`, `(A1)`,
and `(A2)` (with `r₀ ≤ supportRadiusC3 I M`), when `sectionalCurvatureSup I M ≤ 0`, the population
M-estimator is unique. -/
theorem unique_populationMEstimator_of_isLossC3_of_nonpos [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M)
    (hA2 : IsSupportedInBall μ r₀) (hΔ_nonpos : sectionalCurvatureSup I M ≤ 0) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hcurv_lt_top : sectionalCurvatureSup I M < ⊤ := hΔ_nonpos.trans_lt (EReal.coe_lt_top 0)
  have hΔ_toReal_nonpos : ¬ 0 < (sectionalCurvatureSup I M).toReal := by
    intro hpos
    have hle : (0 : EReal) < (sectionalCurvatureSup I M).toReal := EReal.coe_pos.mpr hpos
    by_cases hbot : sectionalCurvatureSup I M = ⊥
    · rw [hbot, EReal.toReal_bot] at hpos; linarith
    · rw [EReal.coe_toReal hcurv_lt_top.ne hbot] at hle
      exact (hle.trans_le hΔ_nonpos).false
  have hsup_eq : supportRadiusC2 I M = supportRadiusC3 I M := by
    simp [supportRadiusC2_def, supportRadiusC3_def, supportRadiusC2OfBound_def,
      supportRadiusC3OfBound_def, hcurv_lt_top.ne, hΔ_toReal_nonpos]
  obtain ⟨m_ex, hm_ex⟩ := nonempty_populationMEstimatorSet I hC1 hA1
  refine ⟨m_ex, hm_ex, fun m' hm' ↦ ?_⟩
  by_contra hne
  have hm'_le : ∫ x, ρ (dist x m') ∂μ ≤ ∫ x, ρ (dist x m_ex) ∂μ :=
    (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm' m_ex
  have hm_ex_le : ∫ x, ρ (dist x m_ex) ∂μ ≤ ∫ x, ρ (dist x m') ∂μ :=
    (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex m'
  have hmid_eq : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * dist m' m_ex = dist m' m_ex / 2 := by ring
  have hinv2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  by_cases hr₀_top : r₀ = ⊤
  · subst hr₀_top
    obtain ⟨p₀, r, hr_pos, hr_coe, _, hE_sub⟩ := exists_ball_superset_populationMEstimatorSet I
      hC1 (Or.inr hC3) hA1 hr₀_le hA2
    have hr₀_le2 : (⊤ : ℝ≥0∞) ≤ supportRadiusC2 I M := by rwa [hsup_eq]
    have hr_coe2 : ENNReal.ofReal r ≤ (⊤ : ℝ≥0∞) := hr_coe
    obtain ⟨hΔ, hr_inj, _⟩ :=
      two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt_of_le_supportRadiusC2
        hr₀_le2 hr_pos hr_coe2
    have hsup_top : supportRadiusC3 I M = ⊤ := top_le_iff.mp hr₀_le
    have hinj_top : injectivityRadius I M = ⊤ := by
      simp only [supportRadiusC3_def, hcurv_lt_top.ne, ↓reduceIte, supportRadiusC3OfBound_def,
        hΔ_toReal_nonpos] at hsup_top
      have hle : (2⁻¹ : ℝ≥0∞) * min ⊤ (injectivityRadius I M) ≤
          (2⁻¹ : ℝ≥0∞) * injectivityRadius I M :=
        mul_le_mul_right (min_le_right _ _) _
      rw [hsup_top, top_le_iff] at hle
      by_contra hinj_ne
      exact ENNReal.mul_ne_top hinv2_ne_top hinj_ne hle
    obtain ⟨v, ⟨hv_norm, hv_exp, hv_seg⟩, _⟩ := existsUnique_minimizing_geodesic_mem_ball
      hΔ hr_pos hr_inj (fun h ↦ absurd h hΔ_toReal_nonpos) (hE_sub hm') (hE_sub hm_ex) hne
    set L : ℝ := dist m' m_ex
    have hL : 0 < L := dist_pos.mpr hne
    let γ : ℝ → M := fun t ↦ riemannianExp I M m' (t • v)
    have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul m' v
    have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
      (norm_curveVelocity_riemannianExp_smul_zero m' v).trans hv_norm
    have hlt_x : ∀ x : M, ρ (dist x (γ (L / 2))) <
        (1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L)) := fun x ↦ by
      set R_x : ℝ := max r (dist p₀ x + 1)
      have hRx_pos : 0 < R_x := hr_pos.trans_le (le_max_left _ _)
      have hx_Rx : x ∈ Metric.ball p₀ R_x := by
        rw [Metric.mem_ball, dist_comm]
        exact (lt_add_one _).trans_le (le_max_right _ _)
      have hseg_Rx : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p₀ R_x := fun t ht ↦
        Metric.ball_subset_ball (le_max_left _ _) (hv_seg t ht)
      have hsc := strictConvexOn_loss_dist_comp_geodesic_of_isLossC3 hΔ hRx_pos
        (hinj_top ▸ le_top) (fun h ↦ absurd h hΔ_toReal_nonpos) hC1 hC3 hx_Rx hγ hspeed hL
        hseg_Rx
      have hpt := hsc.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [hmid_eq, smul_eq_mul] using hpt
    have hlt_int := integral_midpoint_lt_of_ae_le_of_pos_measure
      (hA1.integrable hC1 (γ (L / 2)))
      (((hA1.integrable hC1 (γ 0)).const_mul (1 / 2 : ℝ)).add
        ((hA1.integrable hC1 (γ L)).const_mul (1 / 2 : ℝ)))
      (Eventually.of_forall fun x ↦ (hlt_x x).le) MeasurableSet.univ (by simp)
      fun x _ ↦ hlt_x x
    change ∫ x, ρ (dist x (γ (L / 2))) ∂μ <
        ∫ x, ((1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L))) ∂μ at hlt_int
    rw [integral_add ((hA1.integrable hC1 (γ 0)).const_mul _)
      ((hA1.integrable hC1 (γ L)).const_mul _), integral_const_mul, integral_const_mul,
      show γ 0 = m' by simp [γ], show γ L = m_ex from hv_exp] at hlt_int
    have hmin_mid := (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex (γ (L / 2))
    linarith
  · obtain ⟨p₀, hp₀⟩ := hA2
    obtain ⟨hr_pos, hE_sub⟩ := populationMEstimatorSet_subset_ball_of_finite I hC1 hC3.toIsLossC2
      hA1 hr₀_le hr₀_top hp₀
    set r : ℝ := r₀.toReal
    have hr_coe : ENNReal.ofReal r = r₀ := ENNReal.ofReal_toReal hr₀_top
    have hr₀_le2 : r₀ ≤ supportRadiusC2 I M := by rwa [hsup_eq]
    obtain ⟨hΔ, hr_inj, _⟩ :=
      two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt_of_le_supportRadiusC2
        hr₀_le2 hr_pos hr_coe.le
    obtain ⟨v, ⟨hv_norm, hv_exp, hv_seg⟩, _⟩ := existsUnique_minimizing_geodesic_mem_ball
      hΔ hr_pos hr_inj (fun h ↦ absurd h hΔ_toReal_nonpos) (hE_sub hm') (hE_sub hm_ex) hne
    set L : ℝ := dist m' m_ex
    have hL : 0 < L := dist_pos.mpr hne
    let γ : ℝ → M := fun t ↦ riemannianExp I M m' (t • v)
    have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul m' v
    have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
      (norm_curveVelocity_riemannianExp_smul_zero m' v).trans hv_norm
    have hp₀_ball : μ.support ⊆ Metric.ball p₀ r := by
      rwa [← Metric.eball_ofReal, hr_coe]
    have hae_ball : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r := by
      rw [ae_iff]
      exact measure_mono_null (compl_subset_compl.mpr hp₀_ball) μ.measure_compl_support
    have hlt_x : ∀ x ∈ Metric.ball p₀ r, ρ (dist x (γ (L / 2))) <
        (1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L)) := fun x hx ↦ by
      have hsc := strictConvexOn_loss_dist_comp_geodesic_of_isLossC3 hΔ hr_pos hr_inj
        (fun h ↦ absurd h hΔ_toReal_nonpos) hC1 hC3 hx hγ hspeed hL hv_seg
      have hpt := hsc.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [hmid_eq, smul_eq_mul] using hpt
    have hA_pos : 0 < μ (Metric.ball p₀ r) := by
      have h1 : μ (Metric.ball p₀ r) = 1 := by
        rw [← measure_univ (μ := μ)]
        exact measure_congr (ae_iff.mp (by simpa using hae_ball))
      rw [h1]; exact zero_lt_one
    have hlt_int := integral_midpoint_lt_of_ae_le_of_pos_measure
      (hA1.integrable hC1 (γ (L / 2)))
      (((hA1.integrable hC1 (γ 0)).const_mul (1 / 2 : ℝ)).add
        ((hA1.integrable hC1 (γ L)).const_mul (1 / 2 : ℝ)))
      (hae_ball.mono fun x hx ↦ (hlt_x x hx).le) Metric.isOpen_ball.measurableSet hA_pos hlt_x
    change ∫ x, ρ (dist x (γ (L / 2))) ∂μ <
        ∫ x, ((1 / 2 : ℝ) * ρ (dist x (γ 0)) + (1 / 2 : ℝ) * ρ (dist x (γ L))) ∂μ at hlt_int
    rw [integral_add ((hA1.integrable hC1 (γ 0)).const_mul _)
      ((hA1.integrable hC1 (γ L)).const_mul _), integral_const_mul, integral_const_mul,
      show γ 0 = m' by simp [γ], show γ L = m_ex from hv_exp] at hlt_int
    have hmin_mid := (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm_ex (γ (L / 2))
    linarith

end GeodesicConvexityLemmas

end

end Papers.arxiv_2508_16149
