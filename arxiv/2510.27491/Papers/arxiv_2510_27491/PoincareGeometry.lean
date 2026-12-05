module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Coresets for
   Farthest Point Problems in Hyperbolic Space", arXiv:2510.27491,
   https://arxiv.org/abs/2510.27491. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2510_27491.PoincareBall

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Lemmas for the Poincaré Ball Model

Formalization of Section 4 of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`), including:

* Lemma 6: Elementary Taylor-type bounds on `cos`, `√(1 - x)`, `(1 - x)⁻¹`,
  and `log(1 + x)`.
* Lemma 7: Additive error `θ²` in the hyperbolic triangle inequality at `O`
  when `θ = π - ∠ u O v < 1`.
* Lemma 8: Relation `π β ≤ φ ≤ 4 β` between the Euclidean distance
  `β` of an ideal geodesic `[ū, v̄]` from `O` and `φ = π - ∠ ū O v̄`.
* Lemma 9: Angle bound `ψ < 4 π β` (and `ψ ≤ 4 π β` including
  `β = 0`) for finite geodesics `[u, v]` passing within hyperbolic distance `β < log 3` of `O`
  with endpoints outside `B_H(O, log 3)`.

## Main definitions

* `Papers.arxiv_2510_27491.IsIdealGeodesic`: Bi-infinite unit-speed hyperbolic geodesic line
  connecting two boundary points `ū, v̄ ∈ ∂𝔹^D`.

## Main results

* `Papers.arxiv_2510_27491.lemma_taylor_a`, `lemma_taylor_b`, `lemma_taylor_c`,
  `lemma_taylor_d`: Lemma 6.
* `Papers.arxiv_2510_27491.lemma_theta`: Lemma 7.
* `Papers.arxiv_2510_27491.lemma_anglegeodesic`: Lemma 8.
* `Papers.arxiv_2510_27491.lemma_anglegeodesic2`,
  `Papers.arxiv_2510_27491.lemma_anglegeodesic2_le`: Lemma 9.
-/

public section

namespace Papers.arxiv_2510_27491

open Real Filter Topology
open scoped RealInnerProductSpace

/-! ### Lemma 6 -/

/-- **Lemma 6(a):** `cos x ≥ 1 - x² / 2` for all `x ∈ ℝ`. -/
theorem lemma_taylor_a (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x :=
  Real.one_sub_sq_div_two_le_cos

/-- **Lemma 6(b):** `√(1 - x) ≥ 1 - x` for all `0 ≤ x ≤ 1`. -/
theorem lemma_taylor_b {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 - x ≤ √(1 - x) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
  calc 1 - x = √((1 - x) ^ 2) := (Real.sqrt_sq h1).symm
    _ ≤ √(1 - x) := Real.sqrt_le_sqrt hsq

/-- **Lemma 6(c):** `1 / (1 - x) ≤ 1 + 2 * x` for all `0 ≤ x ≤ 1 / 2`. -/
theorem lemma_taylor_c {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 1 / (1 - x) ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **Lemma 6(d):** `log (1 + x) ≤ x` for all `x > -1`. -/
theorem lemma_taylor_d {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith

/-! ### Lemma 7 -/

/-- **Lemma 7:** Let `u, v ∈ 𝔹^D` and `θ = π - ∠ u O v`. If `θ < 1`, then
`d_H(u, O) + d_H(O, v) ≤ d_H(u, v) + θ²`. -/
theorem lemma_theta {D : ℕ} (u v : PoincareBall D)
    (hθ : Real.pi - InnerProductGeometry.angle u.val v.val < 1) :
    dist u PoincareBall.origin + dist PoincareBall.origin v ≤
      dist u v + (Real.pi - InnerProductGeometry.angle u.val v.val) ^ 2 := by
  set r₁ := ‖u.val‖
  set r₂ := ‖v.val‖
  set θ := Real.pi - InnerProductGeometry.angle u.val v.val
  have hr₁0 : 0 ≤ r₁ := norm_nonneg _
  have hr₂0 : 0 ≤ r₂ := norm_nonneg _
  have hr₁1 : r₁ < 1 := u.norm_lt_one
  have hr₂1 : r₂ < 1 := v.norm_lt_one
  have hθ0 : 0 ≤ θ := by
    have := InnerProductGeometry.angle_le_pi u.val v.val
    linarith
  have hinner : ⟪u.val, v.val⟫ = -(r₁ * r₂ * Real.cos θ) := by
    by_cases h1 : r₁ = 0
    · have hu0 : u.val = 0 := norm_eq_zero.mp h1
      simp [hu0, h1]
    · by_cases h2 : r₂ = 0
      · have hv0 : v.val = 0 := norm_eq_zero.mp h2
        simp [hv0, h2]
      · have hprod : r₁ * r₂ ≠ 0 := mul_ne_zero h1 h2
        have hcos :
            Real.cos (InnerProductGeometry.angle u.val v.val) = ⟪u.val, v.val⟫ / (r₁ * r₂) :=
          InnerProductGeometry.cos_angle u.val v.val
        have hcos_sub : Real.cos θ = -Real.cos (InnerProductGeometry.angle u.val v.val) :=
          Real.cos_pi_sub _
        rw [hcos_sub, hcos]
        field_simp [hprod]
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := lemma_taylor_a θ
  have hq0 : 0 ≤ θ ^ 2 / 4 := by positivity
  have hqhalf : θ ^ 2 / 4 ≤ 1 / 2 := by nlinarith
  have hq1 : θ ^ 2 / 4 ≤ 1 := by linarith
  have hsub_ge : (r₁ + r₂) * (1 - θ ^ 2 / 4) ≤ ‖u.val - v.val‖ := by
    have hsq1 : (r₁ + r₂) ^ 2 * (1 - θ ^ 2 / 4) ≤ ‖u.val - v.val‖ ^ 2 := by
      rw [norm_sub_sq_real, hinner]
      have h1 : ‖u.val‖ ^ 2 - 2 * -(r₁ * r₂ * Real.cos θ) + ‖v.val‖ ^ 2 =
          r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ := by ring
      rw [h1]
      have h2 : r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * (1 - θ ^ 2 / 2) ≤
          r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ := by
        nlinarith [mul_nonneg hr₁0 hr₂0, hcos_ge]
      have h3 : (r₁ + r₂) ^ 2 * (1 - θ ^ 2 / 4) ≤
          r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * (1 - θ ^ 2 / 2) := by
        have hsq_nn : 0 ≤ (r₁ - r₂) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg θ]
      linarith
    calc (r₁ + r₂) * (1 - θ ^ 2 / 4)
        ≤ (r₁ + r₂) * √(1 - θ ^ 2 / 4) := by
          gcongr; exact lemma_taylor_b hq0 hq1
      _ = √((r₁ + r₂) ^ 2 * (1 - θ ^ 2 / 4)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      _ ≤ √(‖u.val - v.val‖ ^ 2) := Real.sqrt_le_sqrt hsq1
      _ = ‖u.val - v.val‖ := Real.sqrt_sq (norm_nonneg _)
  have hrad_ge : (r₁ * r₂ + 1) * (1 - θ ^ 2 / 4) ≤
      √(r₁ ^ 2 * r₂ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1) := by
    have hsq2 : (r₁ * r₂ + 1) ^ 2 * (1 - θ ^ 2 / 4) ≤
        r₁ ^ 2 * r₂ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1 := by
      rw [hinner]
      have h1 : r₁ ^ 2 * r₂ ^ 2 - 2 * -(r₁ * r₂ * Real.cos θ) + 1 =
          r₁ ^ 2 * r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ + 1 := by ring
      rw [h1]
      have h2 : r₁ ^ 2 * r₂ ^ 2 + 2 * r₁ * r₂ * (1 - θ ^ 2 / 2) + 1 ≤
          r₁ ^ 2 * r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ + 1 := by
        nlinarith [mul_nonneg hr₁0 hr₂0, hcos_ge]
      have h3 : (r₁ * r₂ + 1) ^ 2 * (1 - θ ^ 2 / 4) ≤
          r₁ ^ 2 * r₂ ^ 2 + 2 * r₁ * r₂ * (1 - θ ^ 2 / 2) + 1 := by
        have hsq_nn : 0 ≤ (r₁ * r₂ - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg θ]
      linarith
    calc (r₁ * r₂ + 1) * (1 - θ ^ 2 / 4)
        ≤ (r₁ * r₂ + 1) * √(1 - θ ^ 2 / 4) := by
          gcongr; exact lemma_taylor_b hq0 hq1
      _ = √((r₁ * r₂ + 1) ^ 2 * (1 - θ ^ 2 / 4)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ √(r₁ ^ 2 * r₂ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1) := Real.sqrt_le_sqrt hsq2
  set S := ‖u.val - v.val‖ + √(r₁ ^ 2 * r₂ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1)
  have hS_ge : (1 + r₁) * (1 + r₂) * (1 - θ ^ 2 / 4) ≤ S := by
    have : (1 + r₁) * (1 + r₂) * (1 - θ ^ 2 / 4) =
        (r₁ + r₂) * (1 - θ ^ 2 / 4) + (r₁ * r₂ + 1) * (1 - θ ^ 2 / 4) := by ring
    linarith
  have h1q : 0 < 1 - θ ^ 2 / 4 := by linarith
  have hnum_pos : 0 < (1 + r₁) * (1 + r₂) := by positivity
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hnum_pos h1q) hS_ge
  have hden_pos : 0 < (1 - r₁ ^ 2) * (1 - r₂ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  have hf_eq : dist u PoincareBall.origin + dist PoincareBall.origin v - dist u v =
      2 * Real.log ((1 + r₁) * (1 + r₂) / S) := by
    rw [dist_comm u PoincareBall.origin, PoincareBall.dist_origin_eq_log,
      PoincareBall.dist_origin_eq_log, PoincareBall.dist_eq_two_log]
    have h1 : 0 < (1 + r₁) / (1 - r₁) := div_pos u.one_add_norm_pos u.one_sub_norm_pos
    have h2 : 0 < (1 + r₂) / (1 - r₂) := div_pos v.one_add_norm_pos v.one_sub_norm_pos
    have h3 : 0 < S / √((1 - r₁ ^ 2) * (1 - r₂ ^ 2)) :=
      div_pos hS_pos (Real.sqrt_pos.mpr hden_pos)
    have hprod_eq : ((1 + r₁) / (1 - r₁)) * ((1 + r₂) / (1 - r₂)) /
        (S / √((1 - r₁ ^ 2) * (1 - r₂ ^ 2))) ^ 2 =
        ((1 + r₁) * (1 + r₂) / S) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
      have hu1 : 1 - r₁ ≠ 0 := u.one_sub_norm_pos.ne'
      have hv1 : 1 - r₂ ≠ 0 := v.one_sub_norm_pos.ne'
      have hu2 : 1 - r₁ ^ 2 = (1 - r₁) * (1 + r₁) := by ring
      have hv2 : 1 - r₂ ^ 2 = (1 - r₂) * (1 + r₂) := by ring
      rw [hu2, hv2]
      field_simp [hu1, hv1, hS_pos.ne']
    have hlog1 : Real.log ((1 + r₁) / (1 - r₁)) + Real.log ((1 + r₂) / (1 - r₂)) -
        2 * Real.log (S / √((1 - r₁ ^ 2) * (1 - r₂ ^ 2))) =
        Real.log (((1 + r₁) / (1 - r₁)) * ((1 + r₂) / (1 - r₂)) /
          (S / √((1 - r₁ ^ 2) * (1 - r₂ ^ 2))) ^ 2) := by
      rw [Real.log_div (mul_pos h1 h2).ne' (pow_pos h3 2).ne', Real.log_mul h1.ne' h2.ne',
        Real.log_pow]
      ring
    change Real.log ((1 + r₁) / (1 - r₁)) + Real.log ((1 + r₂) / (1 - r₂)) -
      2 * Real.log (S / √((1 - r₁ ^ 2) * (1 - r₂ ^ 2))) = _
    rw [hlog1, hprod_eq, Real.log_pow]
    ring
  have hratio_le : (1 + r₁) * (1 + r₂) / S ≤ 1 + θ ^ 2 / 2 := by
    calc (1 + r₁) * (1 + r₂) / S
        ≤ (1 + r₁) * (1 + r₂) / ((1 + r₁) * (1 + r₂) * (1 - θ ^ 2 / 4)) := by
          gcongr
      _ = 1 / (1 - θ ^ 2 / 4) := by
          field_simp [hnum_pos.ne', h1q.ne']
      _ ≤ 1 + 2 * (θ ^ 2 / 4) := lemma_taylor_c hq0 hqhalf
      _ = 1 + θ ^ 2 / 2 := by ring
  have hlog_le : Real.log ((1 + r₁) * (1 + r₂) / S) ≤ θ ^ 2 / 2 := by
    calc Real.log ((1 + r₁) * (1 + r₂) / S)
        ≤ Real.log (1 + θ ^ 2 / 2) :=
          Real.log_le_log (div_pos hnum_pos hS_pos) hratio_le
      _ ≤ θ ^ 2 / 2 := lemma_taylor_d (by linarith [sq_nonneg θ])
  linarith

/-! ### Ideal Geodesics and Geodesic Line Parametrization -/

private theorem lorentzInner_lincomb_geom {D : ℕ} (a b c e : ℝ)
    {p ξ : ℝ × EuclideanSpace ℝ (Fin D)}
    (hpp : PoincareBall.lorentzInner p p = 1) (hpξ : PoincareBall.lorentzInner p ξ = 0)
    (hξξ : PoincareBall.lorentzInner ξ ξ = -1) :
    PoincareBall.lorentzInner (a • p + b • ξ) (c • p + e • ξ) = a * c - b * e := by
  rw [PoincareBall.lorentzInner_add_left, PoincareBall.lorentzInner_add_right,
    PoincareBall.lorentzInner_add_right, PoincareBall.lorentzInner_smul_left,
    PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_left,
    PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_right,
    PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_smul_right,
    PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_comm ξ p,
    hpp, hpξ, hξξ]
  ring

/-- A bi-infinite unit-speed hyperbolic geodesic `γ : ℝ → 𝔹^D` connecting ideal endpoints
`ū, v̄ ∈ ∂𝔹^D` (`γ(t) → ū` as `t → +∞` and `γ(t) → v̄` as `t → -∞`). -/
@[expose] def IsIdealGeodesic {D : ℕ} (γ : ℝ → PoincareBall D)
    (uBar vBar : EuclideanSpace ℝ (Fin D)) : Prop :=
  Isometry γ ∧
  Tendsto (fun t : ℝ => (γ t).val) atTop (𝓝 uBar) ∧
  Tendsto (fun t : ℝ => (γ t).val) atBot (𝓝 vBar)

/-- Hyperboloid representation of any bi-infinite isometric geodesic line `γ : ℝ → 𝔹^D`:
there exist a time shift `t₀`, a radial parameter `r ∈ [0, 1)`, a unit vector `e₂`, and a vector
`e₁` with `⟪e₁, e₂⟫ = 0` and `(r = 0 ∨ ‖e₁‖ = 1)` such that for all `t ∈ ℝ`,
`toHyperboloid (γ (t + t₀)) = (cosh t * (1 + r²) / (1 - r²),
(cosh t * (2 r / (1 - r²))) • e₁ + sinh t • e₂)`. -/
private theorem isometry_line_hyperboloid_normal_form {D : ℕ} {γ : ℝ → PoincareBall D}
    (hγ : Isometry γ) :
    ∃ (t₀ r : ℝ) (e₁ e₂ : EuclideanSpace ℝ (Fin D)),
      0 ≤ r ∧ r < 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ (r = 0 ∨ ‖e₁‖ = 1) ∧
      (∀ t : ℝ, PoincareBall.toHyperboloid (γ (t + t₀)) =
        (Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)),
          (Real.cosh t * (2 * r / (1 - r ^ 2))) • e₁ + Real.sinh t • e₂)) := by
  set p := PoincareBall.toHyperboloid (γ 0)
  set q := PoincareBall.toHyperboloid (γ 1)
  have h01_dist : dist (γ 0) (γ 1) = 1 := by
    rw [hγ.dist_eq, Real.dist_eq]; norm_num
  have h01_ne : γ 0 ≠ γ 1 := fun h => by
    rw [h, dist_self] at h01_dist; norm_num at h01_dist
  have hpp : PoincareBall.lorentzInner p p = 1 := (γ 0).lorentzInner_self_toHyperboloid
  have hqq : PoincareBall.lorentzInner q q = 1 := (γ 1).lorentzInner_self_toHyperboloid
  have hpq : PoincareBall.lorentzInner p q = Real.cosh 1 := by
    rw [← PoincareBall.cosh_dist, h01_dist]
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  set ξ : ℝ × EuclideanSpace ℝ (Fin D) := (Real.sinh 1)⁻¹ • (q - Real.cosh 1 • p)
  have hpξ : PoincareBall.lorentzInner p ξ = 0 := by
    simp only [ξ, PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_sub_right,
      hpq, hpp]
    ring
  have hξξ : PoincareBall.lorentzInner ξ ξ = -1 := by
    simp only [ξ, PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_right,
      PoincareBall.lorentzInner_sub_left, PoincareBall.lorentzInner_sub_right,
      PoincareBall.lorentzInner_comm q p, hpp, hqq, hpq]
    have hcs := Real.cosh_sq_sub_sinh_sq 1
    field_simp [hs1.ne']
    linarith
  -- Every point γ s satisfies toHyperboloid (γ s) = cosh s • p + sinh s • ξ.
  have hγ_all : ∀ s : ℝ, PoincareBall.toHyperboloid (γ s) = Real.cosh s • p + Real.sinh s • ξ := by
    intro s
    -- Prove directly for s ≤ 0, s ∈ (0, 1], and s > 1 via eq_geodesic_of_dist_add_dist_eq.
    have hseg : ∀ a b c : ℝ, a ≤ b → b ≤ c → a < c →
        PoincareBall.toHyperboloid (γ b) =
          (Real.sinh (c - b) / Real.sinh (c - a)) • PoincareBall.toHyperboloid (γ a) +
            (Real.sinh (b - a) / Real.sinh (c - a)) • PoincareBall.toHyperboloid (γ c) := by
      intro a b c hab hbc hac
      have hne : γ a ≠ γ c := fun h => by
        have hd : dist (γ a) (γ c) = |a - c| := by rw [hγ.dist_eq, Real.dist_eq]
        rw [h, dist_self] at hd
        have : 0 < |a - c| := abs_pos.mpr (sub_ne_zero.mpr hac.ne)
        linarith
      have hd_ac : dist (γ a) (γ c) = c - a := by
        rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hac)]
      have hd_ab : dist (γ a) (γ b) = b - a := by
        rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hd_bc : dist (γ b) (γ c) = c - b := by
        rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hbc)]
      have hadd : dist (γ a) (γ b) + dist (γ b) (γ c) = dist (γ a) (γ c) := by linarith
      have heq := PoincareBall.eq_geodesic_of_dist_add_dist_eq hne hadd
      have hhyp := congrArg PoincareBall.toHyperboloid heq
      rw [PoincareBall.toHyperboloid_geodesic hne, hd_ac, hd_ab] at hhyp
      have hca : c - a ≠ 0 := (sub_pos.mpr hac).ne'
      have h1 : (1 - (b - a) / (c - a)) * (c - a) = c - b := by field_simp [hca]; ring
      have h2 : (b - a) / (c - a) * (c - a) = b - a := div_mul_cancel₀ _ hca
      rwa [h1, h2] at hhyp
    by_cases hs0 : s ≤ 0
    · -- s ≤ 0 ≤ 1: apply hseg s 0 1!
      have h := hseg s 0 1 hs0 zero_le_one (by linarith)
      have h1s : 0 < Real.sinh (1 - s) := Real.sinh_pos_iff.mpr (by linarith)
      have hsol : Real.sinh 1 • PoincareBall.toHyperboloid (γ s) =
          Real.sinh (1 - s) • p - Real.sinh (-s) • q := by
        have hm := congrArg (Real.sinh (1 - s) • ·) h
        simp only [smul_add, smul_smul, sub_zero, zero_sub] at hm
        rw [mul_div_cancel₀ _ h1s.ne', mul_div_cancel₀ _ h1s.ne'] at hm
        change Real.sinh (1 - s) • p =
          Real.sinh 1 • PoincareBall.toHyperboloid (γ s) + Real.sinh (-s) • q at hm
        exact eq_sub_of_add_eq hm.symm
      have hfinal : PoincareBall.toHyperboloid (γ s) =
          (Real.sinh (1 - s) / Real.sinh 1) • p - (Real.sinh (-s) / Real.sinh 1) • q := by
        have := congrArg ((Real.sinh 1)⁻¹ • ·) hsol
        rw [inv_smul_smul₀ hs1.ne', smul_sub, smul_smul, smul_smul] at this
        simpa [div_eq_inv_mul] using this
      rw [hfinal]
      have hsinh_sub : Real.sinh (1 - s) =
          Real.sinh 1 * Real.cosh s - Real.cosh 1 * Real.sinh s := Real.sinh_sub 1 s
      rw [hsinh_sub, Real.sinh_neg]
      simp only [ξ, smul_sub, smul_smul]
      ext1
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hs1.ne']; ring
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
        rw [sub_div, mul_div_cancel_left₀ _ hs1.ne', sub_smul, neg_div, neg_smul, sub_neg_eq_add]
        have hc1 : Real.sinh s * (Real.sinh 1)⁻¹ = Real.sinh s / Real.sinh 1 := div_eq_mul_inv _ _
        have hc2 : Real.sinh s * ((Real.sinh 1)⁻¹ * Real.cosh 1) =
            Real.cosh 1 * Real.sinh s / Real.sinh 1 := by field_simp [hs1.ne']
        rw [hc1, hc2]; abel
    · push Not at hs0
      by_cases hs1' : s ≤ 1
      · -- 0 < s ≤ 1: apply hseg 0 s 1!
        have h := hseg 0 s 1 hs0.le hs1' one_pos
        simp only [sub_zero] at h
        rw [h]
        have hsinh_sub : Real.sinh (1 - s) =
            Real.sinh 1 * Real.cosh s - Real.cosh 1 * Real.sinh s := Real.sinh_sub 1 s
        rw [hsinh_sub]
        simp only [ξ, smul_sub, smul_smul]
        ext1
        · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hs1.ne']; ring
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
          rw [sub_div, mul_div_cancel_left₀ _ hs1.ne', sub_smul]
          have hc1 : Real.sinh s * (Real.sinh 1)⁻¹ = Real.sinh s / Real.sinh 1 := div_eq_mul_inv _ _
          have hc2 : Real.sinh s * ((Real.sinh 1)⁻¹ * Real.cosh 1) =
              Real.cosh 1 * Real.sinh s / Real.sinh 1 := by field_simp [hs1.ne']
          rw [hc1, hc2]; abel
      · push Not at hs1'
        -- 0 < 1 < s: apply hseg 0 1 s!
        have h := hseg 0 1 s zero_le_one hs1'.le (by linarith)
        have hss : 0 < Real.sinh s := Real.sinh_pos_iff.mpr (by linarith)
        have hsol : Real.sinh 1 • PoincareBall.toHyperboloid (γ s) =
            Real.sinh s • q - Real.sinh (s - 1) • p := by
          have hm := congrArg (Real.sinh s • ·) h
          simp only [sub_zero, smul_add, smul_smul] at hm
          rw [mul_div_cancel₀ _ hss.ne', mul_div_cancel₀ _ hss.ne'] at hm
          change Real.sinh s • q =
            Real.sinh (s - 1) • p + Real.sinh 1 • PoincareBall.toHyperboloid (γ s) at hm
          exact eq_sub_of_add_eq' hm.symm
        have hfinal : PoincareBall.toHyperboloid (γ s) =
            (Real.sinh s / Real.sinh 1) • q - (Real.sinh (s - 1) / Real.sinh 1) • p := by
          have := congrArg ((Real.sinh 1)⁻¹ • ·) hsol
          rw [inv_smul_smul₀ hs1.ne', smul_sub, smul_smul, smul_smul] at this
          simpa [div_eq_inv_mul] using this
        rw [hfinal]
        have hsinh_sub : Real.sinh (s - 1) =
            Real.sinh s * Real.cosh 1 - Real.cosh s * Real.sinh 1 := Real.sinh_sub s 1
        rw [hsinh_sub]
        simp only [ξ, smul_sub, smul_smul]
        ext1
        · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hs1.ne']; ring
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
          rw [sub_div, mul_div_cancel_right₀ _ hs1.ne', sub_smul]
          have hc1 : Real.sinh s * (Real.sinh 1)⁻¹ = Real.sinh s / Real.sinh 1 := div_eq_mul_inv _ _
          have hc2 : Real.sinh s * ((Real.sinh 1)⁻¹ * Real.cosh 1) =
              Real.sinh s * Real.cosh 1 / Real.sinh 1 := by field_simp [hs1.ne']
          rw [hc1, hc2]; abel
  -- Now choose t₀ so the velocity vector at t₀ has zero time coordinate!
  have hp1 : 0 < p.1 := (γ 0).toHyperboloid_fst_pos
  have hξ_lt_p : |ξ.1| < p.1 := by
    have hcs : (p.1 * ξ.1) ^ 2 ≤ ‖p.2‖ ^ 2 * ‖ξ.2‖ ^ 2 := by
      have hinner : p.1 * ξ.1 = ⟪p.2, ξ.2⟫ := by
        rw [PoincareBall.lorentzInner_eq] at hpξ; linarith
      rw [hinner]
      have h := abs_real_inner_le_norm p.2 ξ.2
      have hsq := sq_le_sq'
        (by linarith [abs_nonneg ⟪p.2, ξ.2⟫, norm_nonneg p.2, norm_nonneg ξ.2]) h
      simpa [mul_pow] using hsq
    have hp_sq : ‖p.2‖ ^ 2 = p.1 ^ 2 - 1 := by
      rw [PoincareBall.lorentzInner_self] at hpp; linarith
    have hξ_sq : ‖ξ.2‖ ^ 2 = ξ.1 ^ 2 + 1 := by
      rw [PoincareBall.lorentzInner_self] at hξξ; linarith
    have hlt_sq : ξ.1 ^ 2 < p.1 ^ 2 := by nlinarith
    have := sq_lt_sq.mp hlt_sq
    rwa [abs_of_pos hp1] at this
  have hdiv_mem : (-ξ.1 / p.1) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have habs : |-ξ.1 / p.1| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hp1, div_lt_one hp1]
      exact hξ_lt_p
    exact abs_lt.mp habs
  set t₀ := Real.artanh (-ξ.1 / p.1)
  set p₀ := PoincareBall.toHyperboloid (γ t₀)
  set η : ℝ × EuclideanSpace ℝ (Fin D) := Real.sinh t₀ • p + Real.cosh t₀ • ξ
  have hp₀_eq : p₀ = Real.cosh t₀ • p + Real.sinh t₀ • ξ := hγ_all t₀
  have hη1 : η.1 = 0 := by
    simp only [η, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have htanh : Real.tanh t₀ = -ξ.1 / p.1 := Real.tanh_artanh hdiv_mem
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    have hc : Real.cosh t₀ ≠ 0 := (Real.cosh_pos _).ne'
    have hm : Real.sinh t₀ = (-ξ.1 / p.1) * Real.cosh t₀ := (div_eq_iff hc).mp htanh
    rw [hm]
    field_simp [hp1.ne']
    ring
  have hp₀p₀ : PoincareBall.lorentzInner p₀ p₀ = 1 := (γ t₀).lorentzInner_self_toHyperboloid
  have hηη : PoincareBall.lorentzInner η η = -1 := by
    have h := lorentzInner_lincomb_geom (Real.sinh t₀) (Real.cosh t₀) (Real.sinh t₀) (Real.cosh t₀)
      hpp hpξ hξξ
    have hcs := Real.cosh_sq_sub_sinh_sq t₀
    change PoincareBall.lorentzInner (Real.sinh t₀ • p + Real.cosh t₀ • ξ)
      (Real.sinh t₀ • p + Real.cosh t₀ • ξ) = -1
    rw [h]; nlinarith
  have hp₀η : PoincareBall.lorentzInner p₀ η = 0 := by
    rw [hp₀_eq]
    have h := lorentzInner_lincomb_geom (Real.cosh t₀) (Real.sinh t₀) (Real.sinh t₀) (Real.cosh t₀)
      hpp hpξ hξξ
    change PoincareBall.lorentzInner (Real.cosh t₀ • p + Real.sinh t₀ • ξ)
      (Real.sinh t₀ • p + Real.cosh t₀ • ξ) = 0
    rw [h]; ring
  set r := ‖(γ t₀).val‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := (γ t₀).norm_lt_one
  set e₂ := η.2
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [PoincareBall.lorentzInner_self, hη1] at hηη
    have hsq : ‖e₂‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg e₂]
  set e₁ : EuclideanSpace ℝ (Fin D) := if r = 0 then 0 else r⁻¹ • (γ t₀).val
  have he₁_orth : ⟪e₁, e₂⟫ = 0 := by
    have horth : ⟪p₀.2, e₂⟫ = 0 := by
      rw [PoincareBall.lorentzInner_eq, hη1, mul_zero, zero_sub, neg_eq_zero] at hp₀η
      exact hp₀η
    have hp₀_snd : p₀.2 = (2 / (1 - r ^ 2)) • (γ t₀).val := PoincareBall.toHyperboloid_snd (γ t₀)
    rw [hp₀_snd, inner_smul_left, RCLike.conj_to_real] at horth
    have hc_ne : 2 / (1 - r ^ 2) ≠ 0 := (div_pos two_pos (γ t₀).one_sub_norm_sq_pos).ne'
    have hval_orth : ⟪(γ t₀).val, e₂⟫ = 0 := (mul_eq_zero.mp horth).resolve_left hc_ne
    dsimp only [e₁]
    split_ifs
    · simp
    · rw [inner_smul_left, RCLike.conj_to_real, hval_orth, mul_zero]
  have he₁_case : r = 0 ∨ ‖e₁‖ = 1 := by
    by_cases hrz : r = 0
    · exact Or.inl hrz
    · right
      simp only [e₁, hrz, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
        (lt_of_le_of_ne hr0 (Ne.symm hrz)))]
      exact inv_mul_cancel₀ hrz
  refine ⟨t₀, r, e₁, e₂, hr0, hr1, he₂_norm, he₁_orth, he₁_case, ?_⟩
  intro t
  have hshift : PoincareBall.toHyperboloid (γ (t + t₀)) = Real.cosh t • p₀ + Real.sinh t • η := by
    rw [hγ_all (t + t₀), hp₀_eq, Real.cosh_add, Real.sinh_add]
    simp only [η, smul_add, smul_smul, add_smul]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.smul_snd]
      rw [← add_assoc, ← add_assoc]
      abel
  rw [hshift]
  have hr_smul : r • e₁ = (γ t₀).val := by
    dsimp only [e₁]
    split_ifs with hrz
    · rw [hrz, zero_smul]; exact (norm_eq_zero.mp hrz).symm
    · rw [smul_smul, mul_inv_cancel₀ hrz, one_smul]
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hη1, mul_zero, add_zero]
    rw [PoincareBall.toHyperboloid_fst]
  · simp only [Prod.snd_add, Prod.smul_snd]
    have hp₀_snd : p₀.2 = (2 / (1 - r ^ 2)) • (γ t₀).val := PoincareBall.toHyperboloid_snd (γ t₀)
    rw [hp₀_snd, ← hr_smul, smul_smul, smul_smul]
    congr 2
    ring

/-- Convexity bound `tan x ≤ (4 / π) * x` for `x ∈ [0, π / 4]`. -/
private theorem tan_le_four_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ Real.pi / 4) :
    Real.tan x ≤ (4 / Real.pi) * x := by
  set f : ℝ → ℝ := fun y => Real.tan y - (4 / Real.pi) * y
  have hcos_pos : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 < Real.cos y := fun y hy =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      HasDerivAt f (1 / Real.cos y ^ 2 - 4 / Real.pi) y := fun y hy => by
    have h1 := Real.hasDerivAt_tan (hcos_pos y hy).ne'
    have h2 : HasDerivAt (fun z : ℝ => (4 / Real.pi) * z) (4 / Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (4 / Real.pi)
    exact h1.sub h2
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 4)) :=
    fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hf4 : f (Real.pi / 4) = 0 := by
    simp only [f, Real.tan_pi_div_four]
    field_simp [Real.pi_pos.ne']
    ring
  -- Since f'(y) = sec²(y) - 4/π is increasing on [0, π/4], f is convex on [0, π/4],
  -- hence f(x) ≤ max(f(0), f(π/4)) = 0!
  -- Direct Rolle/MVT argument: if f(x) > 0 for some x ∈ (0, π/4), then by MVT there exist
  -- c₁ ∈ (0, x) with f'(c₁) > 0 and c₂ ∈ (x, π/4) with f'(c₂) < 0, contradicting f' monotone!
  by_contra hgt
  push Not at hgt
  have hfx_pos : 0 < f x := by dsimp only [f]; linarith
  have hx_pos : 0 < x := by
    by_contra hle; push Not at hle
    have hx_eq : x = 0 := le_antisymm hle hx0
    rw [hx_eq, hf0] at hfx_pos; exact lt_irrefl 0 hfx_pos
  have hx_lt : x < Real.pi / 4 := by
    by_contra hge; push Not at hge
    have hx_eq : x = Real.pi / 4 := le_antisymm hx4 hge
    rw [hx_eq, hf4] at hfx_pos; exact lt_irrefl 0 hfx_pos
  have hdiff1 : DifferentiableOn ℝ f (Set.Ioo 0 x) := fun y hy =>
    (hderiv y ⟨hy.1.le, le_trans hy.2.le hx4⟩).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ f (Set.Ioo x (Real.pi / 4)) := fun y hy =>
    (hderiv y ⟨le_trans hx0 hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c₁, hc₁, hfc₁⟩ := exists_deriv_eq_slope f hx_pos
    (hcont.mono (Set.Icc_subset_Icc_right hx4)) hdiff1
  obtain ⟨c₂, hc₂, hfc₂⟩ := exists_deriv_eq_slope f hx_lt
    (hcont.mono (Set.Icc_subset_Icc_left hx0)) hdiff2
  have hc₁_mem : c₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hc₁.1.le, le_trans hc₁.2.le hx4⟩
  have hc₂_mem : c₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨le_trans hx0 hc₂.1.le, hc₂.2.le⟩
  rw [(hderiv c₁ hc₁_mem).deriv, hf0, sub_zero, sub_zero] at hfc₁
  rw [(hderiv c₂ hc₂_mem).deriv, hf4, zero_sub] at hfc₂
  have hpos1 : 0 < 1 / Real.cos c₁ ^ 2 - 4 / Real.pi := by
    rw [hfc₁]; exact div_pos hfx_pos hx_pos
  have hneg2 : 1 / Real.cos c₂ ^ 2 - 4 / Real.pi < 0 := by
    rw [hfc₂]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hfx_pos) (sub_pos.mpr hx_lt)
  have hcos_anti : Real.cos c₂ ≤ Real.cos c₁ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hc₁_mem.1, le_trans hc₁_mem.2 (by linarith [Real.pi_pos])⟩
      ⟨hc₂_mem.1, le_trans hc₂_mem.2 (by linarith [Real.pi_pos])⟩
      (le_trans hc₁.2.le hc₂.1.le)
  have hcos2_pos : 0 < Real.cos c₂ := hcos_pos c₂ hc₂_mem
  have hsq_le : Real.cos c₂ ^ 2 ≤ Real.cos c₁ ^ 2 := by nlinarith
  have hinv_le : 1 / Real.cos c₁ ^ 2 ≤ 1 / Real.cos c₂ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hcos2_pos) hsq_le
  linarith

/-! ### Lemma 8 -/

private theorem normal_form_limits {D : ℕ} {γ : ℝ → PoincareBall D} {t₀ r : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin D)} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hγ : ∀ t : ℝ, PoincareBall.toHyperboloid (γ (t + t₀)) =
      (Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)),
        (Real.cosh t * (2 * r / (1 - r ^ 2))) • e₁ + Real.sinh t • e₂)) :
    Tendsto (fun t : ℝ => (γ t).val) atTop
      (𝓝 ((2 * r / (1 + r ^ 2)) • e₁ + ((1 - r ^ 2) / (1 + r ^ 2)) • e₂)) ∧
    Tendsto (fun t : ℝ => (γ t).val) atBot
      (𝓝 ((2 * r / (1 + r ^ 2)) • e₁ - ((1 - r ^ 2) / (1 + r ^ 2)) • e₂)) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  have hval : ∀ t : ℝ, (γ (t + t₀)).val =
      ((1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)))⁻¹ *
        (Real.cosh t * (2 * r / (1 - r ^ 2)))) • e₁ +
      ((1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)))⁻¹ * Real.sinh t) • e₂ := by
    intro t
    have hu := congrArg PoincareBall.val (PoincareBall.ofHyperboloid_toHyperboloid (γ (t + t₀)))
    rw [PoincareBall.val_ofHyperboloid, hγ t] at hu
    simp only [smul_add, smul_smul] at hu
    exact hu.symm
  have hcosh_top : Tendsto Real.cosh atTop atTop := by
    have hle : ∀ t : ℝ, Real.exp t / 2 ≤ Real.cosh t := fun t => by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    exact tendsto_atTop_mono hle (Real.tendsto_exp_atTop.atTop_div_const two_pos)
  have hinv_cosh_top : Tendsto (fun t : ℝ => (Real.cosh t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcosh_top
  have htanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have hrew : (fun t : ℝ => Real.tanh t) =
        fun t => (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
      ext t
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have he2 : Real.exp (-(t * 2)) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; ring_nf
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      field_simp [he]
      rw [he2]
      have h3 : Real.exp t * (Real.exp (-t) * Real.exp (-t)) = Real.exp (-t) := by
        rw [← mul_assoc, hmul, one_mul]
      linear_combination 2 * h3
    change Tendsto (fun t : ℝ => Real.tanh t) atTop (𝓝 1)
    rw [hrew]
    have hneg2 : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg2
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0).div
      (tendsto_const_nhds (x := (1 : ℝ)).add hexp0) (by norm_num)
    have hdiv' : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) := hdiv
    simpa only [sub_zero, add_zero, div_one] using hdiv'
  have hcosh_bot : Tendsto Real.cosh atBot atTop := by
    have h : (fun t : ℝ => Real.cosh t) = (fun t => Real.cosh (-t)) := by
      ext t; exact (Real.cosh_neg t).symm
    change Tendsto (fun t : ℝ => Real.cosh t) atBot atTop
    rw [h]
    exact hcosh_top.comp tendsto_neg_atBot_atTop
  have hinv_cosh_bot : Tendsto (fun t : ℝ => (Real.cosh t)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcosh_bot
  have htanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have h : (fun t : ℝ => Real.tanh t) = (fun t => -Real.tanh (-t)) := by
      ext t; rw [Real.tanh_neg, neg_neg]
    change Tendsto (fun t : ℝ => Real.tanh t) atBot (𝓝 (-1))
    rw [h]
    simpa using (htanh_top.comp tendsto_neg_atBot_atTop).neg
  have hc1_eq : ∀ t : ℝ,
      (1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)))⁻¹ * (Real.cosh t * (2 * r / (1 - r ^ 2))) =
        (2 * r / (1 - r ^ 2)) / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)) := fun t => by
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hd : 1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)) ≠ 0 := by positivity
    field_simp [hc, hd]
  have hc2_eq : ∀ t : ℝ,
      (1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)))⁻¹ * Real.sinh t =
        Real.tanh t / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)) := fun t => by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hd : 1 + Real.cosh t * ((1 + r ^ 2) / (1 - r ^ 2)) ≠ 0 := by positivity
    field_simp [hc, hd]
  have hden_ne : (0 : ℝ) + (1 + r ^ 2) / (1 - r ^ 2) ≠ 0 := by positivity
  have hlim1 : (2 * r / (1 - r ^ 2)) / (0 + (1 + r ^ 2) / (1 - r ^ 2)) =
      2 * r / (1 + r ^ 2) := by
    field_simp [h1r2.ne', h1pr2.ne']; ring
  have hlim2 : (1 : ℝ) / (0 + (1 + r ^ 2) / (1 - r ^ 2)) = (1 - r ^ 2) / (1 + r ^ 2) := by
    field_simp [h1r2.ne', h1pr2.ne']; ring
  have hlim2_bot : (-1 : ℝ) / (0 + (1 + r ^ 2) / (1 - r ^ 2)) = -((1 - r ^ 2) / (1 + r ^ 2)) := by
    field_simp [h1r2.ne', h1pr2.ne']; ring
  have htop_shift : Tendsto (fun t : ℝ => (γ (t + t₀)).val) atTop
      (𝓝 ((2 * r / (1 + r ^ 2)) • e₁ + ((1 - r ^ 2) / (1 + r ^ 2)) • e₂)) := by
    simp_rw [hval, hc1_eq, hc2_eq]
    have ht1 : Tendsto
        (fun t => (2 * r / (1 - r ^ 2)) / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)))
        atTop (𝓝 (2 * r / (1 + r ^ 2))) := by
      rw [← hlim1]
      exact tendsto_const_nhds.div (hinv_cosh_top.add tendsto_const_nhds) hden_ne
    have ht2 : Tendsto
        (fun t => Real.tanh t / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)))
        atTop (𝓝 ((1 - r ^ 2) / (1 + r ^ 2))) := by
      rw [← hlim2]
      exact htanh_top.div (hinv_cosh_top.add tendsto_const_nhds) hden_ne
    exact (ht1.smul_const e₁).add (ht2.smul_const e₂)
  have hbot_shift : Tendsto (fun t : ℝ => (γ (t + t₀)).val) atBot
      (𝓝 ((2 * r / (1 + r ^ 2)) • e₁ - ((1 - r ^ 2) / (1 + r ^ 2)) • e₂)) := by
    simp_rw [hval, hc1_eq, hc2_eq]
    have ht1 : Tendsto
        (fun t => (2 * r / (1 - r ^ 2)) / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)))
        atBot (𝓝 (2 * r / (1 + r ^ 2))) := by
      rw [← hlim1]
      exact tendsto_const_nhds.div (hinv_cosh_bot.add tendsto_const_nhds) hden_ne
    have ht2 : Tendsto
        (fun t => Real.tanh t / ((Real.cosh t)⁻¹ + (1 + r ^ 2) / (1 - r ^ 2)))
        atBot (𝓝 (-((1 - r ^ 2) / (1 + r ^ 2)))) := by
      rw [← hlim2_bot]
      exact htanh_bot.div (hinv_cosh_bot.add tendsto_const_nhds) hden_ne
    simpa [sub_eq_add_neg, neg_smul] using (ht1.smul_const e₁).add (ht2.smul_const e₂)
  constructor
  · have := htop_shift.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    simpa [Function.comp_def, sub_add_cancel] using this
  · have := hbot_shift.comp (tendsto_atBot_add_const_right atBot (-t₀) tendsto_id)
    simpa [Function.comp_def, sub_add_cancel] using this

/-- **Lemma 8:** Let `ū, v̄ ∈ ∂𝔹^D` be ideal endpoints of a geodesic
`γ` at Euclidean distance `β` from `O` (i.e., `β = ⨅ t, ‖(γ t).val‖`, attained on `γ`). Letting
`φ = π - ∠ ū O v̄`, we have `π * β ≤ φ ≤ 4 * β`. -/
theorem lemma_anglegeodesic {D : ℕ} {uBar vBar : EuclideanSpace ℝ (Fin D)}
    {γ : ℝ → PoincareBall D} (hγ : IsIdealGeodesic γ uBar vBar)
    {β : ℝ} (hβ_le : ∀ t : ℝ, β ≤ ‖(γ t).val‖) (hβ_att : ∃ t : ℝ, ‖(γ t).val‖ = β) :
    Real.pi * β ≤ Real.pi - InnerProductGeometry.angle uBar vBar ∧
      Real.pi - InnerProductGeometry.angle uBar vBar ≤ 4 * β := by
  obtain ⟨t₀, r, e₁, e₂, hr0, hr1, he₂, horth, he₁_case, hform⟩ :=
    isometry_line_hyperboloid_normal_form hγ.1
  have hlims := normal_form_limits hr0 hr1 hform
  have huBar : uBar = (2 * r / (1 + r ^ 2)) • e₁ + ((1 - r ^ 2) / (1 + r ^ 2)) • e₂ :=
    tendsto_nhds_unique hγ.2.1 hlims.1
  have hvBar : vBar = (2 * r / (1 + r ^ 2)) • e₁ - ((1 - r ^ 2) / (1 + r ^ 2)) • e₂ :=
    tendsto_nhds_unique hγ.2.2 hlims.2
  -- Show β = r (the minimum Euclidean norm along γ is attained at t₀ with value r).
  have hnorm_t0 : ‖(γ t₀).val‖ = r := by
    have h0 := hform 0
    simp only [zero_add, Real.cosh_zero, one_mul, Real.sinh_zero, zero_smul, add_zero] at h0
    have hfst : (PoincareBall.toHyperboloid (γ t₀)).1 = (1 + r ^ 2) / (1 - r ^ 2) :=
      congrArg Prod.fst h0
    rw [PoincareBall.toHyperboloid_fst] at hfst
    have h1 : 1 - ‖(γ t₀).val‖ ^ 2 ≠ 0 := (γ t₀).one_sub_norm_sq_pos.ne'
    have h2 : 1 - r ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2] at hfst
    nlinarith [norm_nonneg (γ t₀).val]
  have hnorm_ge_r : ∀ t : ℝ, r ≤ ‖(γ t).val‖ := by
    intro t
    have ht := hform (t - t₀)
    rw [sub_add_cancel] at ht
    have hfst : (PoincareBall.toHyperboloid (γ t)).1 =
        Real.cosh (t - t₀) * ((1 + r ^ 2) / (1 - r ^ 2)) := congrArg Prod.fst ht
    rw [PoincareBall.toHyperboloid_fst] at hfst
    have hc1 : 1 ≤ Real.cosh (t - t₀) := Real.one_le_cosh _
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hfrac_pos : 0 < (1 + r ^ 2) / (1 - r ^ 2) := by positivity
    have hge : (1 + r ^ 2) / (1 - r ^ 2) ≤ (1 + ‖(γ t).val‖ ^ 2) / (1 - ‖(γ t).val‖ ^ 2) := by
      rw [hfst]; nlinarith
    have hu1 : 0 < 1 - ‖(γ t).val‖ ^ 2 := (γ t).one_sub_norm_sq_pos
    rw [div_le_div_iff₀ h1r2 hu1] at hge
    nlinarith [norm_nonneg (γ t).val]
  have hβ_eq_r : β = r := by
    obtain ⟨t₁, ht₁⟩ := hβ_att
    have h1 : β ≤ r := hnorm_t0 ▸ hβ_le t₀
    have h2 : r ≤ β := ht₁ ▸ hnorm_ge_r t₁
    linarith
  -- Compute angle uBar vBar = π - 4 * arctan r, so φ = 4 * arctan r and r = tan (φ / 4).
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  have hu_norm : ‖uBar‖ = 1 := by
    have hsq : ‖uBar‖ ^ 2 = 1 := by
      rw [huBar, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth, he₂]
      simp only [mul_zero, add_zero, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
      rcases he₁_case with rfl | he₁
      · norm_num
      · rw [he₁]; field_simp [h1pr2.ne']; ring
    nlinarith [norm_nonneg uBar]
  have hv_norm : ‖vBar‖ = 1 := by
    have hsq : ‖vBar‖ ^ 2 = 1 := by
      rw [hvBar, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth, he₂]
      simp only [mul_zero, sub_zero, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
      rcases he₁_case with rfl | he₁
      · norm_num
      · rw [he₁]; field_simp [h1pr2.ne']; ring
    nlinarith [norm_nonneg vBar]
  set α := Real.arctan r
  have hα0 : 0 ≤ α := Real.arctan_nonneg.mpr hr0
  have hα4 : α < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hr1
  have hcos_2α : Real.cos (2 * α) = (1 - r ^ 2) / (1 + r ^ 2) := by
    have hcos_sq : Real.cos α ^ 2 = (1 + r ^ 2)⁻¹ := by
      rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1pr2.le, one_div]
    rw [Real.cos_two_mul, hcos_sq]
    field_simp [h1pr2.ne']; ring
  have hsin_2α : Real.sin (2 * α) = 2 * r / (1 + r ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < √(1 + r ^ 2) := Real.sqrt_pos.mpr h1pr2
    field_simp [hpos.ne', h1pr2.ne']
    rw [Real.sq_sqrt h1pr2.le]
  have hinner_uv : ⟪uBar, vBar⟫ = Real.cos (Real.pi - 4 * α) := by
    rw [huBar, hvBar, inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm e₁ e₂, horth,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₂]
    simp only [mul_zero, sub_zero, zero_sub, one_pow, mul_one]
    have hterm1 : 2 * r / (1 + r ^ 2) * (2 * r / (1 + r ^ 2) * ‖e₁‖ ^ 2) =
        (2 * r / (1 + r ^ 2)) ^ 2 := by
      rcases he₁_case with rfl | he₁
      · norm_num
      · rw [he₁]; ring
    rw [hterm1]
    have h4α : Real.cos (Real.pi - 4 * α) = Real.sin (2 * α) ^ 2 - Real.cos (2 * α) ^ 2 := by
      rw [Real.cos_pi_sub, show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul']
      ring
    rw [h4α, hsin_2α, hcos_2α]
    ring
  have hangle_eq : InnerProductGeometry.angle uBar vBar = Real.pi - 4 * α := by
    have hcos_ang : Real.cos (InnerProductGeometry.angle uBar vBar) =
        Real.cos (Real.pi - 4 * α) := by
      rw [InnerProductGeometry.cos_angle, hu_norm, hv_norm, mul_one, div_one, hinner_uv]
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by linarith, by linarith⟩
      hcos_ang
  have hφ_eq : Real.pi - InnerProductGeometry.angle uBar vBar = 4 * α := by
    rw [hangle_eq]; ring
  rw [hφ_eq, hβ_eq_r]
  have hr_tan : r = Real.tan α := (Real.tan_arctan r).symm
  have hle1 : α ≤ r := by
    rw [hr_tan]
    exact Real.le_tan hα0 (by linarith [Real.pi_pos])
  have hle2 : r ≤ (4 / Real.pi) * α := by
    rw [hr_tan]
    exact tan_le_four_div_pi_mul hα0 hα4.le
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hle2 Real.pi_pos.le
    have hsimp : Real.pi * ((4 / Real.pi) * α) = 4 * α := by field_simp [Real.pi_pos.ne']
    linarith
  · linarith

/-! ### Lemma 9 -/

private theorem norm_ge_half_of_log_three_le_dist_origin {D : ℕ} {u : PoincareBall D}
    (hu : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) u) :
    (1 / 2 : ℝ) ≤ ‖u.val‖ := by
  rw [PoincareBall.dist_origin_eq_log] at hu
  have h1 : 0 < (1 + ‖u.val‖) / (1 - ‖u.val‖) :=
    div_pos u.one_add_norm_pos u.one_sub_norm_pos
  have hle : (3 : ℝ) ≤ (1 + ‖u.val‖) / (1 - ‖u.val‖) :=
    (Real.log_le_log_iff (by norm_num) h1).mp hu
  rw [le_div_iff₀ u.one_sub_norm_pos] at hle
  linarith

private theorem tanh_half_le_half_self {x : ℝ} (hx : 0 ≤ x) :
    Real.tanh (x / 2) ≤ x / 2 := by
  have h1 : Real.sinh (x / 2) ≤ (x / 2) * Real.cosh (x / 2) := by
    have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
      · intro y hy
        have hdy : HasDerivAt (fun z : ℝ => z * Real.cosh z - Real.sinh z)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hdy.deriv]
        have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
        nlinarith [Real.sinh_nonneg_iff.mpr hy0]
    have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (div_nonneg hx two_pos.le))
      (div_nonneg hx two_pos.le)
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hle
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
  exact h1

/-- Core angle estimate for Lemma 9 when the geodesic misses the
origin (`0 < r < 1`): given orthonormal `e₁, e₂`, `‖u.val‖, ‖v.val‖ ≥ 1 / 2`, and the explicit
hyperboloid-projected coordinates of `u, v` on opposite sides (`s_u < 0 < s_v`),
we have `π - ∠ u O v ≤ (5 * π / 4) * β`. -/
private theorem lemma_anglegeodesic2_pos_r {D : ℕ} {u v : PoincareBall D}
    {e₁ e₂ : EuclideanSpace ℝ (Fin D)} {r s_u s_v β : ℝ}
    (hr_pos : 0 < r) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hsu_neg : s_u < 0) (hsv_pos : 0 < s_v)
    (hnu_ge : (1 / 2 : ℝ) ≤ ‖u.val‖) (hnv_ge : (1 / 2 : ℝ) ≤ ‖v.val‖)
    (hu_eq : u.val = (((1 + ‖u.val‖ ^ 2) / 2) * (2 * r / (1 + r ^ 2))) • e₁ +
      (((1 - ‖u.val‖ ^ 2) / 2) * Real.sinh s_u) • e₂)
    (hv_eq : v.val = (((1 + ‖v.val‖ ^ 2) / 2) * (2 * r / (1 + r ^ 2))) • e₁ +
      (((1 - ‖v.val‖ ^ 2) / 2) * Real.sinh s_v) • e₂)
    (hr_le_half_β : r ≤ β / 2) :
    Real.pi - InnerProductGeometry.angle u.val v.val ≤ (5 * Real.pi / 4) * β := by
  set nu := ‖u.val‖
  set nv := ‖v.val‖
  have hnu_pos : 0 < nu := by linarith
  have hnv_pos : 0 < nv := by linarith
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  set au := ((1 + nu ^ 2) / 2) * (2 * r / (1 + r ^ 2))
  set bu := -(((1 - nu ^ 2) / 2) * Real.sinh s_u)
  set av := ((1 + nv ^ 2) / 2) * (2 * r / (1 + r ^ 2))
  set bv := ((1 - nv ^ 2) / 2) * Real.sinh s_v
  have hbu_pos : 0 < bu := by
    dsimp only [bu]
    have : ((1 - nu ^ 2) / 2) * Real.sinh s_u < 0 :=
      mul_neg_of_pos_of_neg (div_pos u.one_sub_norm_sq_pos two_pos)
        (Real.sinh_neg_iff.mpr hsu_neg)
    linarith
  have hbv_pos : 0 < bv :=
    mul_pos (div_pos v.one_sub_norm_sq_pos two_pos) (Real.sinh_pos_iff.mpr hsv_pos)
  have hau_pos : 0 < au := by positivity
  have hav_pos : 0 < av := by positivity
  have hpyth_u : au ^ 2 + bu ^ 2 = nu ^ 2 := by
    have h := congrArg (fun x => ‖x‖ ^ 2) hu_eq
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, he₁, he₂] at h
    simp only [mul_zero, add_zero, mul_one, mul_pow, Real.norm_eq_abs, sq_abs] at h
    have hbu_sq : bu ^ 2 = (((1 - nu ^ 2) / 2) * Real.sinh s_u) ^ 2 := by dsimp only [bu]; ring
    linarith
  have hpyth_v : av ^ 2 + bv ^ 2 = nv ^ 2 := by
    have h := congrArg (fun x => ‖x‖ ^ 2) hv_eq
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, he₁, he₂] at h
    simp only [mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs] at h
    linarith
  have hau_lt_nu : au < nu := by nlinarith
  have hav_lt_nv : av < nv := by nlinarith
  set α₁ := Real.arcsin (au / nu)
  set α₂ := Real.arcsin (av / nv)
  have hα₁0 : 0 < α₁ := Real.arcsin_pos.mpr (div_pos hau_pos hnu_pos)
  have hα₂0 : 0 < α₂ := Real.arcsin_pos.mpr (div_pos hav_pos hnv_pos)
  have hα₁_lt : α₁ < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hnu_pos).mpr hau_lt_nu)
  have hα₂_lt : α₂ < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hnv_pos).mpr hav_lt_nv)
  have hsin1 : Real.sin α₁ = au / nu := Real.sin_arcsin (by linarith [div_pos hau_pos hnu_pos])
    ((div_lt_one hnu_pos).mpr hau_lt_nu).le
  have hsin2 : Real.sin α₂ = av / nv := Real.sin_arcsin (by linarith [div_pos hav_pos hnv_pos])
    ((div_lt_one hnv_pos).mpr hav_lt_nv).le
  have hcos1 : Real.cos α₁ = bu / nu := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (au / nu) ^ 2 = (bu / nu) ^ 2 := by
      field_simp [hnu_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (div_pos hbu_pos hnu_pos).le]
  have hcos2 : Real.cos α₂ = bv / nv := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (av / nv) ^ 2 = (bv / nv) ^ 2 := by
      field_simp [hnv_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (div_pos hbv_pos hnv_pos).le]
  have hinner_uv : ⟪u.val, v.val⟫ / (nu * nv) = Real.cos (Real.pi - (α₁ + α₂)) := by
    have h1 : ⟪u.val, v.val⟫ = au * av - bu * bv := by
      rw [hu_eq, hv_eq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm e₁ e₂, horth,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂]
      simp only [mul_zero, add_zero, zero_add, one_pow, mul_one]
      dsimp only [au, bu, av, bv]
      ring
    rw [h1, Real.cos_pi_sub, Real.cos_add, hcos1, hcos2, hsin1, hsin2]
    field_simp [hnu_pos.ne', hnv_pos.ne']
    ring
  have hang : InnerProductGeometry.angle u.val v.val = Real.pi - (α₁ + α₂) := by
    have hcos : Real.cos (InnerProductGeometry.angle u.val v.val) =
        Real.cos (Real.pi - (α₁ + α₂)) := by
      rw [InnerProductGeometry.cos_angle, hinner_uv]
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by linarith, by linarith⟩ hcos
  have hψ_eq : Real.pi - InnerProductGeometry.angle u.val v.val = α₁ + α₂ := by
    rw [hang]; ring
  have h2r : 2 * r / (1 + r ^ 2) ≤ 2 * r := by
    rw [div_le_iff₀ h1pr2]
    have hsq : 0 ≤ 2 * r ^ 3 := by positivity
    linarith
  have hbd_aux : ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → x < 1 → (1 + x ^ 2) / (2 * x) ≤ 5 / 4 := by
    intro x hx1 hx2
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hx1, hx2]
  have hbound1 : au / nu ≤ (5 / 2 : ℝ) * r := by
    have hnu_bd : (1 + nu ^ 2) / (2 * nu) ≤ (5 / 4 : ℝ) := hbd_aux nu hnu_ge u.norm_lt_one
    have heq : au / nu = ((1 + nu ^ 2) / (2 * nu)) * (2 * r / (1 + r ^ 2)) := by
      change (((1 + nu ^ 2) / 2) * (2 * r / (1 + r ^ 2))) / nu = _
      ring
    rw [heq]
    calc ((1 + nu ^ 2) / (2 * nu)) * (2 * r / (1 + r ^ 2))
        ≤ (5 / 4 : ℝ) * (2 * r) := mul_le_mul hnu_bd h2r (by positivity) (by norm_num)
      _ = (5 / 2 : ℝ) * r := by ring
  have hbound2 : av / nv ≤ (5 / 2 : ℝ) * r := by
    have hnv_bd : (1 + nv ^ 2) / (2 * nv) ≤ (5 / 4 : ℝ) := hbd_aux nv hnv_ge v.norm_lt_one
    have heq : av / nv = ((1 + nv ^ 2) / (2 * nv)) * (2 * r / (1 + r ^ 2)) := by
      change (((1 + nv ^ 2) / 2) * (2 * r / (1 + r ^ 2))) / nv = _
      ring
    rw [heq]
    calc ((1 + nv ^ 2) / (2 * nv)) * (2 * r / (1 + r ^ 2))
        ≤ (5 / 4 : ℝ) * (2 * r) := mul_le_mul hnv_bd h2r (by positivity) (by norm_num)
      _ = (5 / 2 : ℝ) * r := by ring
  have hα₁_bd : α₁ ≤ (5 * Real.pi / 4) * r := by
    have hm := Real.mul_le_sin hα₁0.le hα₁_lt.le
    rw [hsin1] at hm
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : 2 / Real.pi * α₁ ≤ (5 / 2 : ℝ) * r := le_trans hm hbound1
    have hmul := mul_le_mul_of_nonneg_left hle (div_pos Real.pi_pos two_pos).le
    have h1 : Real.pi / 2 * (2 / Real.pi * α₁) = α₁ := by field_simp [hpi.ne']
    have h2 : Real.pi / 2 * ((5 / 2 : ℝ) * r) = (5 * Real.pi / 4) * r := by ring
    rwa [h1, h2] at hmul
  have hα₂_bd : α₂ ≤ (5 * Real.pi / 4) * r := by
    have hm := Real.mul_le_sin hα₂0.le hα₂_lt.le
    rw [hsin2] at hm
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : 2 / Real.pi * α₂ ≤ (5 / 2 : ℝ) * r := le_trans hm hbound2
    have hmul := mul_le_mul_of_nonneg_left hle (div_pos Real.pi_pos two_pos).le
    have h1 : Real.pi / 2 * (2 / Real.pi * α₂) = α₂ := by field_simp [hpi.ne']
    have h2 : Real.pi / 2 * ((5 / 2 : ℝ) * r) = (5 * Real.pi / 4) * r := by ring
    rwa [h1, h2] at hmul
  rw [hψ_eq]
  calc α₁ + α₂ ≤ (5 * Real.pi / 4) * r + (5 * Real.pi / 4) * r := add_le_add hα₁_bd hα₂_bd
    _ = (5 * Real.pi / 2) * r := by ring
    _ ≤ (5 * Real.pi / 2) * (β / 2) := by gcongr
    _ = (5 * Real.pi / 4) * β := by ring

/-- Non-strict version of Lemma 9: if `u, v ∈ 𝔹^D` satisfy
`d_H(O, u) ≥ log 3`, `d_H(O, v) ≥ log 3`, and the geodesic segment `[u, v]` passes within
hyperbolic distance `β < log 3` of `O` (i.e., `∃ t ∈ [0, 1], d_H(O, γ t) ≤ β`), then
`π - ∠ u O v ≤ 4 * π * β` (and in fact `≤ (5 * π / 4) * β`, which is `< 4 * π * β` whenever
`0 < β`). -/
theorem lemma_anglegeodesic2_sharp {D : ℕ} {u v : PoincareBall D}
    (hu : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) u)
    (hv : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) v)
    {γ : ℝ → PoincareBall D} (hγ : TauCeti.IsGeodesicSegment γ u v)
    {β : ℝ} (hβ_lt : β < Real.log 3)
    (hβ_hit : ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (PoincareBall.origin (D := D)) (γ t) ≤ β) :
    Real.pi - InnerProductGeometry.angle u.val v.val ≤ (5 * Real.pi / 4) * β := by
  obtain ⟨t_hit, ht_hit, hhit⟩ := hβ_hit
  have huv : u ≠ v := by
    intro heq; subst heq
    have h0 : dist u (γ t_hit) = 0 := by rw [hγ.dist_source_apply ht_hit, dist_self, mul_zero]
    have hγt : γ t_hit = u := (dist_eq_zero.mp h0).symm
    rw [hγt] at hhit
    linarith
  have hd : 0 < dist u v := dist_pos.mpr huv
  -- Extend geodesic u v to a full unit-speed isometric geodesic line γL : ℝ → PoincareBall D.
  let γL : ℝ → PoincareBall D := fun s => PoincareBall.geodesic u v (s / dist u v)
  have hγL_iso : Isometry γL := by
    refine Isometry.of_dist_eq fun s₁ s₂ => ?_
    have h1 := (PoincareBall.isGeodesicSegment_geodesic u v).dist_eq
    -- Directly compute via toHyperboloid_geodesic!
    rw [PoincareBall.dist_eq_arcosh_lorentzInner]
    dsimp only [γL]
    rw [PoincareBall.toHyperboloid_geodesic huv, PoincareBall.toHyperboloid_geodesic huv]
    set d := dist u v
    set p := PoincareBall.toHyperboloid u
    set r := PoincareBall.toHyperboloid v
    have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
    have hpp : PoincareBall.lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
    have hrr : PoincareBall.lorentzInner r r = 1 := v.lorentzInner_self_toHyperboloid
    have hpr : PoincareBall.lorentzInner p r = Real.cosh d := (PoincareBall.cosh_dist u v).symm
    have hinner :
        PoincareBall.lorentzInner
          ((Real.sinh ((1 - s₁ / d) * d) / Real.sinh d) • p +
            (Real.sinh (s₁ / d * d) / Real.sinh d) • r)
          ((Real.sinh ((1 - s₂ / d) * d) / Real.sinh d) • p +
            (Real.sinh (s₂ / d * d) / Real.sinh d) • r) =
          Real.cosh (s₁ - s₂) := by
      have ha1 : (1 - s₁ / d) * d = d - s₁ := by field_simp [hd.ne']
      have hb1 : s₁ / d * d = s₁ := div_mul_cancel₀ s₁ hd.ne'
      have ha2 : (1 - s₂ / d) * d = d - s₂ := by field_simp [hd.ne']
      have hb2 : s₂ / d * d = s₂ := div_mul_cancel₀ s₂ hd.ne'
      rw [ha1, hb1, ha2, hb2]
      rw [PoincareBall.lorentzInner_add_left, PoincareBall.lorentzInner_add_right,
        PoincareBall.lorentzInner_add_right, PoincareBall.lorentzInner_smul_left,
        PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_left,
        PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_right,
        PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_smul_right,
        PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_comm r p, hpp, hrr, hpr]
      rw [Real.sinh_sub d s₁, Real.sinh_sub d s₂, Real.cosh_sub s₁ s₂]
      set cs₁ := Real.cosh s₁; set ss₁ := Real.sinh s₁
      set cs₂ := Real.cosh s₂; set ss₂ := Real.sinh s₂
      set cd := Real.cosh d; set sd := Real.sinh d
      have h4 := Real.cosh_sq_sub_sinh_sq d
      field_simp [hsd.ne']
      have hident :
          ((sd * cs₁ - cd * ss₁) * (sd * cs₂ - cd * ss₂) +
            (sd * cs₁ - cd * ss₁) * ss₂ * cd +
            ss₁ * (sd * cs₂ - cd * ss₂) * cd +
            ss₁ * ss₂) - sd ^ 2 * (cs₁ * cs₂ - ss₁ * ss₂) =
          ss₁ * ss₂ * (1 - (cd ^ 2 - sd ^ 2)) := by ring
      have h4' : 1 - (cd ^ 2 - sd ^ 2) = 0 := by linarith
      rw [h4', mul_zero] at hident
      linarith
    rw [hinner, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _), Real.dist_eq]
  obtain ⟨t₀, r, e₁, e₂, hr0, hr1, he₂, horth, he₁_case, hform⟩ :=
    isometry_line_hyperboloid_normal_form hγL_iso
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  -- Identify u = γL 0, v = γL d, and γ t_hit = γL (t_hit * d).
  have hγL0 : γL 0 = u := by
    dsimp only [γL]; rw [zero_div]; exact (PoincareBall.isGeodesicSegment_geodesic u v).source
  have hγLd : γL (dist u v) = v := by
    dsimp only [γL]; rw [div_self hd.ne']
    exact (PoincareBall.isGeodesicSegment_geodesic u v).target
  have hγ_hit : γ t_hit = γL (t_hit * dist u v) := by
    rw [PoincareBall.eq_geodesic_of_isGeodesicSegment hγ ht_hit]
    dsimp only [γL]
    rw [mul_div_cancel_right₀ _ hd.ne']
  -- Compare cosh(dist O (γL s)) = cosh(s - t₀) * (1 + r²) / (1 - r²).
  have hcosh_O : ∀ s : ℝ, Real.cosh (dist (PoincareBall.origin (D := D)) (γL s)) =
      Real.cosh (s - t₀) * ((1 + r ^ 2) / (1 - r ^ 2)) := fun s => by
    rw [PoincareBall.cosh_dist, PoincareBall.toHyperboloid_origin]
    have h := hform (s - t₀)
    rw [sub_add_cancel] at h
    rw [h, PoincareBall.lorentzInner_eq]
    simp
  -- Show r ≤ tanh (β / 2) and t₀ ∈ (0, dist u v)!
  have hβ0 : 0 ≤ β := le_trans dist_nonneg hhit
  have hr_le_tanh : r ≤ Real.tanh (β / 2) := by
    have hhit' : dist (PoincareBall.origin (D := D)) (γL (t_hit * dist u v)) ≤ β := by
      rwa [← hγ_hit]
    have h1 : Real.cosh (dist (PoincareBall.origin (D := D)) (γL (t_hit * dist u v))) ≤
        Real.cosh β := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hβ0]
      exact hhit'
    rw [hcosh_O] at h1
    have hc1 : 1 ≤ Real.cosh (t_hit * dist u v - t₀) := Real.one_le_cosh _
    have hfrac : (1 + r ^ 2) / (1 - r ^ 2) ≤ Real.cosh β := by
      have hpos : 0 < (1 + r ^ 2) / (1 - r ^ 2) := by positivity
      nlinarith
    have hdist_t0 : dist (PoincareBall.origin (D := D)) (γL t₀) ≤ β := by
      have hct0 : Real.cosh (dist (PoincareBall.origin (D := D)) (γL t₀)) =
          (1 + r ^ 2) / (1 - r ^ 2) := by
        rw [hcosh_O, sub_self, Real.cosh_zero, one_mul]
      rw [← Real.arcosh_cosh dist_nonneg, ← Real.arcosh_cosh hβ0, hct0]
      exact (Real.arcosh_le_arcosh (by rw [← hct0]; exact Real.cosh_pos _)
        (Real.cosh_pos _)).mpr hfrac
    have hnorm_t0 : ‖(γL t₀).val‖ = r := by
      have h0 := hform 0
      simp only [zero_add, Real.cosh_zero, one_mul, Real.sinh_zero, zero_smul, add_zero] at h0
      have hfst : (PoincareBall.toHyperboloid (γL t₀)).1 = (1 + r ^ 2) / (1 - r ^ 2) :=
        congrArg Prod.fst h0
      rw [PoincareBall.toHyperboloid_fst] at hfst
      have h1' : 1 - ‖(γL t₀).val‖ ^ 2 ≠ 0 := (γL t₀).one_sub_norm_sq_pos.ne'
      field_simp [h1', h1r2.ne'] at hfst
      nlinarith [norm_nonneg (γL t₀).val]
    have hmem : γL t₀ ∈ Metric.closedBall (PoincareBall.origin (D := D)) β := by
      rw [Metric.mem_closedBall, dist_comm]; exact hdist_t0
    rwa [PoincareBall.mem_closedBall_origin_iff _ hβ0, hnorm_t0] at hmem
  -- Show 0 < t₀ < dist u v (so t_u = -t₀ < 0 and t_v = dist u v - t₀ > 0)!
  have ht0_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have hge : 0 ≤ t_hit * dist u v - t₀ := by nlinarith [ht_hit.1, hd]
    have hle_abs : |0 - t₀| ≤ |t_hit * dist u v - t₀| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hge]
      nlinarith [ht_hit.1, hd]
    have hcosh_le : Real.cosh (0 - t₀) ≤ Real.cosh (t_hit * dist u v - t₀) :=
      Real.cosh_le_cosh.mpr hle_abs
    have hdu : Real.cosh (dist (PoincareBall.origin (D := D)) u) ≤
        Real.cosh (dist (PoincareBall.origin (D := D)) (γ t_hit)) := by
      rw [← hγL0, hγ_hit, hcosh_O, hcosh_O]
      exact mul_le_mul_of_nonneg_right hcosh_le (by positivity)
    have hdu' : dist (PoincareBall.origin (D := D)) u ≤
        dist (PoincareBall.origin (D := D)) (γ t_hit) := by
      have := Real.cosh_le_cosh.mp hdu
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at this
    linarith
  have ht0_lt_d : t₀ < dist u v := by
    by_contra hge; push Not at hge
    have hle_abs : |dist u v - t₀| ≤ |t_hit * dist u v - t₀| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith [ht_hit.2, hd])]
      nlinarith [ht_hit.2, hd]
    have hcosh_le : Real.cosh (dist u v - t₀) ≤ Real.cosh (t_hit * dist u v - t₀) :=
      Real.cosh_le_cosh.mpr hle_abs
    have hdv : Real.cosh (dist (PoincareBall.origin (D := D)) v) ≤
        Real.cosh (dist (PoincareBall.origin (D := D)) (γ t_hit)) := by
      rw [← hγLd, hγ_hit, hcosh_O, hcosh_O]
      exact mul_le_mul_of_nonneg_right hcosh_le (by positivity)
    have hdv' : dist (PoincareBall.origin (D := D)) v ≤
        dist (PoincareBall.origin (D := D)) (γ t_hit) := by
      have := Real.cosh_le_cosh.mp hdv
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at this
    linarith
  -- Now write u.val and v.val explicitly in the orthonormal basis (e₁, e₂)!
  set s_u := -t₀
  set s_v := dist u v - t₀
  have hsu_neg : s_u < 0 := neg_lt_zero.mpr ht0_pos
  have hsv_pos : 0 < s_v := sub_pos.mpr ht0_lt_d
  have hu_coord : ∀ (w : PoincareBall D) (s : ℝ),
      PoincareBall.toHyperboloid w =
        (Real.cosh s * ((1 + r ^ 2) / (1 - r ^ 2)),
          (Real.cosh s * (2 * r / (1 - r ^ 2))) • e₁ + Real.sinh s • e₂) →
      w.val = (((1 + ‖w.val‖ ^ 2) / 2) * (2 * r / (1 + r ^ 2))) • e₁ +
        (((1 - ‖w.val‖ ^ 2) / 2) * Real.sinh s) • e₂ := by
    intro w s hw
    have hw_fst : (1 + ‖w.val‖ ^ 2) / (1 - ‖w.val‖ ^ 2) =
        Real.cosh s * ((1 + r ^ 2) / (1 - r ^ 2)) := by
      rw [← PoincareBall.toHyperboloid_fst]; exact congrArg Prod.fst hw
    have hw_snd : (2 / (1 - ‖w.val‖ ^ 2)) • w.val =
        (Real.cosh s * (2 * r / (1 - r ^ 2))) • e₁ + Real.sinh s • e₂ := by
      rw [← PoincareBall.toHyperboloid_snd]; exact congrArg Prod.snd hw
    have h1w : 0 < 1 - ‖w.val‖ ^ 2 := w.one_sub_norm_sq_pos
    have hmul := congrArg (((1 - ‖w.val‖ ^ 2) / 2) • ·) hw_snd
    rw [smul_smul, show (1 - ‖w.val‖ ^ 2) / 2 * (2 / (1 - ‖w.val‖ ^ 2)) = 1 by
      field_simp [h1w.ne'], one_smul, smul_add, smul_smul, smul_smul] at hmul
    refine hmul.trans ?_
    congr 2
    have hcs : Real.cosh s =
        ((1 + ‖w.val‖ ^ 2) / (1 - ‖w.val‖ ^ 2)) * ((1 - r ^ 2) / (1 + r ^ 2)) := by
      rw [hw_fst]; field_simp [h1r2.ne', h1pr2.ne']
    rw [hcs]
    field_simp [h1w.ne', h1r2.ne', h1pr2.ne']
  have hu_eq := hu_coord u s_u (by
    have h := hform s_u
    have h0 : s_u + t₀ = 0 := by ring
    rwa [h0, hγL0] at h)
  have hv_eq := hu_coord v s_v (by
    have h := hform s_v
    have hd' : s_v + t₀ = dist u v := by ring
    rwa [hd', hγLd] at h)
  set nu := ‖u.val‖
  set nv := ‖v.val‖
  have hnu_ge : (1 / 2 : ℝ) ≤ nu := norm_ge_half_of_log_three_le_dist_origin hu
  have hnv_ge : (1 / 2 : ℝ) ≤ nv := norm_ge_half_of_log_three_le_dist_origin hv
  have hnu_pos : 0 < nu := by linarith
  have hnv_pos : 0 < nv := by linarith
  -- Case r = 0: u.val and v.val are opposite multiples of e₂, so angle = π and ψ = 0!
  by_cases hr0' : r = 0
  · subst hr0'
    simp only [mul_zero, zero_div, zero_smul, zero_add] at hu_eq hv_eq
    have hc_u : ((1 - nu ^ 2) / 2) * Real.sinh s_u < 0 :=
      mul_neg_of_pos_of_neg (div_pos u.one_sub_norm_sq_pos two_pos)
        (Real.sinh_neg_iff.mpr hsu_neg)
    have hc_v : 0 < ((1 - nv ^ 2) / 2) * Real.sinh s_v :=
      mul_pos (div_pos v.one_sub_norm_sq_pos two_pos) (Real.sinh_pos_iff.mpr hsv_pos)
    have hinner_uv : ⟪u.val, v.val⟫ = -(nu * nv) := by
      rw [hu_eq, hv_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he₂, one_pow, mul_one]
      have hnu_eq : nu = -(((1 - nu ^ 2) / 2) * Real.sinh s_u) := by
        have := congrArg norm hu_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc_u, he₂, mul_one] at this
        exact this
      have hnv_eq : nv = ((1 - nv ^ 2) / 2) * Real.sinh s_v := by
        have := congrArg norm hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_v, he₂, mul_one] at this
        exact this
      nlinarith
    have hang : InnerProductGeometry.angle u.val v.val = Real.pi := by
      have hcos : Real.cos (InnerProductGeometry.angle u.val v.val) = Real.cos Real.pi := by
        rw [InnerProductGeometry.cos_angle, hinner_uv, Real.cos_pi]
        change -(nu * nv) / (nu * nv) = -1
        rw [neg_div, div_self (mul_pos hnu_pos hnv_pos).ne']
      exact Real.injOn_cos
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hcos
    rw [hang, sub_self]
    positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
    have he₁ : ‖e₁‖ = 1 := he₁_case.resolve_left hr0'
    have hr_le_half_β : r ≤ β / 2 := le_trans hr_le_tanh (tanh_half_le_half_self hβ0)
    exact lemma_anglegeodesic2_pos_r hr_pos he₁ he₂ horth hsu_neg hsv_pos
      hnu_ge hnv_ge hu_eq hv_eq hr_le_half_β

/-- Non-strict form of Lemma 9, covering `β = 0` as well as
`0 < β < log 3` (used directly in Section 6). -/
theorem lemma_anglegeodesic2_le {D : ℕ} {u v : PoincareBall D}
    (hu : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) u)
    (hv : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) v)
    {γ : ℝ → PoincareBall D} (hγ : TauCeti.IsGeodesicSegment γ u v)
    {β : ℝ} (hβ_lt : β < Real.log 3)
    (hβ_hit : ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (PoincareBall.origin (D := D)) (γ t) ≤ β) :
    Real.pi - InnerProductGeometry.angle u.val v.val ≤ 4 * Real.pi * β := by
  have ⟨_, _, hhit⟩ := hβ_hit
  have hβ0 : 0 ≤ β := le_trans dist_nonneg hhit
  have hsharp := lemma_anglegeodesic2_sharp hu hv hγ hβ_lt hβ_hit
  have hcoef : (5 * Real.pi / 4) * β ≤ 4 * Real.pi * β := by
    nlinarith [Real.pi_pos, hβ0]
  exact le_trans hsharp hcoef

/-- **Lemma 9:** Let `u, v ∈ 𝔹^D` satisfy `d_H(O, u) ≥ log 3` and
`d_H(O, v) ≥ log 3`, and let `ψ = π - ∠ u O v`. If the geodesic segment `[u, v]` passes within
positive hyperbolic distance `0 < β < log 3` of `O`, then `ψ < 4 * π * β`. -/
theorem lemma_anglegeodesic2 {D : ℕ} {u v : PoincareBall D}
    (hu : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) u)
    (hv : Real.log 3 ≤ dist (PoincareBall.origin (D := D)) v)
    {γ : ℝ → PoincareBall D} (hγ : TauCeti.IsGeodesicSegment γ u v)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.log 3)
    (hβ_hit : ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (PoincareBall.origin (D := D)) (γ t) ≤ β) :
    Real.pi - InnerProductGeometry.angle u.val v.val < 4 * Real.pi * β := by
  have hsharp := lemma_anglegeodesic2_sharp hu hv hγ hβ_lt hβ_hit
  have hstrict : (5 * Real.pi / 4) * β < 4 * Real.pi * β := by
    nlinarith [Real.pi_pos, hβ_pos]
  exact lt_of_le_of_lt hsharp hstrict

/-- Boundary note for Lemma 9: when `O ∈ [u, v]` (`β = 0`), we have
`ψ = 0`, so the strict inequality `ψ < 4 * π * β` fails (`0 < 0` is false) while `ψ ≤ 4 * π * β`
holds. -/
theorem lemma_anglegeodesic2_strict_lt_counterexample :
    ∃ (u v : PoincareBall 1) (γ : ℝ → PoincareBall 1),
      Real.log 3 ≤ dist PoincareBall.origin u ∧
      Real.log 3 ≤ dist PoincareBall.origin v ∧
      TauCeti.IsGeodesicSegment γ u v ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, dist PoincareBall.origin (γ t) = 0) ∧
      ¬ (Real.pi - InnerProductGeometry.angle u.val v.val < 4 * Real.pi * 0) := by
  let uVal : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have huNorm : ‖uVal‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [uVal]
  let u : PoincareBall 1 := ⟨uVal, by rw [huNorm]; norm_num⟩
  let v : PoincareBall 1 := -u
  have hvVal : v.val = -uVal := PoincareBall.val_neg u
  have hvNorm : ‖v.val‖ = 1 / 2 := by rw [hvVal, norm_neg, huNorm]
  have hdu : dist PoincareBall.origin u = Real.log 3 := by
    rw [PoincareBall.dist_origin_eq_log, show u.val = uVal from rfl, huNorm]
    norm_num
  have hdv : dist PoincareBall.origin v = Real.log 3 := by
    rw [PoincareBall.dist_origin_eq_log, hvNorm]
    norm_num
  refine ⟨u, v, PoincareBall.geodesic u v, hdu.ge, hdv.ge,
    PoincareBall.isGeodesicSegment_geodesic u v, ?_, ?_⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have huv : u ≠ v := by
      intro h
      have := congrArg (fun x : PoincareBall 1 => x.val.ofLp 0) h
      rw [hvVal] at this
      simp [u, uVal] at this
      norm_num at this
    have hmid : PoincareBall.geodesic u v (1 / 2) = PoincareBall.origin := by
      apply PoincareBall.toHyperboloid_injective
      rw [PoincareBall.toHyperboloid_geodesic huv (1 / 2), PoincareBall.toHyperboloid_origin]
      have h1 : (1 - (1 / 2 : ℝ)) * dist u v = (1 / 2 : ℝ) * dist u v := by ring
      rw [h1]
      have hd : dist u v = 2 * Real.log 3 := by
        rw [PoincareBall.dist_eq_arcosh]
        have hsub : ‖u.val - v.val‖ = 1 := by
          have : u.val - v.val = (2 : ℝ) • uVal := by
            rw [hvVal, show u.val = uVal from rfl, sub_neg_eq_add, ← two_smul ℝ uVal]
          rw [this, norm_smul, Real.norm_eq_abs, huNorm]; norm_num
        rw [hsub, show u.val = uVal from rfl, huNorm, hvNorm]
        have harg : (1 : ℝ) + 2 * 1 ^ 2 / ((1 - (1 / 2) ^ 2) * (1 - (1 / 2) ^ 2)) =
            Real.cosh (2 * Real.log 3) := by
          rw [Real.cosh_eq, show 2 * Real.log 3 = Real.log (3 ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
        rw [harg, Real.arcosh_cosh (by positivity)]
      have hsd : Real.sinh (dist u v) = 2 * Real.sinh ((1 / 2) * dist u v) *
          Real.cosh ((1 / 2) * dist u v) := by
        have := Real.sinh_two_mul ((1 / 2) * dist u v)
        rwa [show 2 * ((1 / 2 : ℝ) * dist u v) = dist u v by ring] at this
      have hcosh_half : Real.cosh ((1 / 2) * dist u v) = 5 / 3 := by
        rw [hd, show (1 / 2 : ℝ) * (2 * Real.log 3) = Real.log 3 by ring, Real.cosh_eq,
          Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hsinh_half : Real.sinh ((1 / 2) * dist u v) = 4 / 3 := by
        rw [hd, show (1 / 2 : ℝ) * (2 * Real.log 3) = Real.log 3 by ring, Real.sinh_eq,
          Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hcoef : Real.sinh ((1 / 2) * dist u v) / Real.sinh (dist u v) = 3 / 10 := by
        rw [hsd, hcosh_half, hsinh_half]; norm_num
      rw [hcoef]
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, PoincareBall.toHyperboloid_fst,
          show u.val = uVal from rfl, huNorm, hvNorm]
        norm_num
      · simp only [Prod.snd_add, Prod.smul_snd, PoincareBall.toHyperboloid_snd, hvVal,
          show u.val = uVal from rfl, norm_neg, huNorm, smul_neg, add_neg_cancel]
    rw [hmid, dist_self]
  · simp only [mul_zero, not_lt]
    linarith [InnerProductGeometry.angle_le_pi u.val v.val]

end Papers.arxiv_2510_27491

end
