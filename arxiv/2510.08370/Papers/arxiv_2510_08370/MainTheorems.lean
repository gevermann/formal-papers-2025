module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Albers, Lael Edwards-Costa, Serge
   Tabachnikov, "Outer length billiards on a large scale", arXiv:2510.08370,
   https://arxiv.org/abs/2510.08370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08370.AsymptoticFlow
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Large-Scale Flow Approximation and Non-Existence of Distant Periodic Orbits

This module formalizes Theorems `thm:main1` and `thm:main2` and Lemma `lm:2pts` of Section 4 of
Albers, Edwards-Costa, and Tabachnikov (`arXiv:2510.08370`, lines 414–419 and 835–965):

- `SupportOval.norm_outerLengthBilliard_two_sub_asympFlow_one_le` (Theorem `thm:main1`):
  $\|F^2(x) - \Phi_1(x)\| \le C / \|x\|$ for all sufficiently large $\|x\|$.
- `SupportOval.norm_outerLengthBilliard_two_sub_sub_asympField_le`: discrete Euler step
  approximation $\|F^2(x) - x - X_\gamma(x)\| \le C_6 / \|x\|$.
- `SupportOval.exists_uniform_asympField_ball` (Lemma `lm:2pts`): uniform continuity control
  $\|X_\gamma(z) - X_\gamma(p)\| < m / 2$ whenever $\|z - p\| < \eta \|z\|$.
- `SupportOval.no_periodic_orbit_outside_ball` (Theorem `thm:main2`): for every $k \ge 1$, there
  exists $\rho > 0$ such that $F$ has no $k$-periodic points outside the closed ball of radius
  $\rho$.

## Main declarations

- `SupportOval.norm_outerLengthBilliard_two_sub_asympFlow_one_le`: Theorem `thm:main1`.
- `SupportOval.norm_outerLengthBilliard_two_sub_sub_asympField_le`: discrete Euler step bound.
- `SupportOval.exists_uniform_asympField_ball`: Lemma `lm:2pts`.
- `SupportOval.no_periodic_orbit_outside_ball`: Theorem `thm:main2`.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4 lines 414–419
  and 835–965).

## Formalization Notes

- In the proof of Theorem `thm:main2` (`Fourth_v3.tex` lines 959 and 963), the display writes
  $5(k - 1) C_6$ instead of $5(k - 1) D$ from equation `(eq:zp)` (`Fourth_v3.tex` line 931);
  using $5(k - 1) D$ matches the derivation directly.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

private lemma mem_body_norm_le_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSupportBody γ.support γ.isPlanarSupportFun) : ‖x‖ ≤ γ.diam := by
  have h0 := interior_subset (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun)
  rw [γ.diam_def]
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded hx h0

private lemma dist_planarSupportCurve_le_maxRadiusOfCurvature (θ η : ℝ) :
    dist (planarSupportCurve γ.support θ) (planarSupportCurve γ.support η) ≤
      γ.maxRadiusOfCurvature * |θ - η| := by
  rw [dist_eq_norm]
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (planarSupportCurve γ.support)
      (γ.radiusOfCurvature t • planarTangentVec t) univ t :=
    fun t _ ↦ (γ.hasDerivAt_planarSupportCurve t).hasDerivWithinAt
  have hb : ∀ t ∈ (univ : Set ℝ),
      ‖γ.radiusOfCurvature t • planarTangentVec t‖ ≤ γ.maxRadiusOfCurvature := fun t _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (γ.radiusOfCurvature_pos t),
      norm_planarTangentVec, mul_one]
    exact γ.radiusOfCurvature_le_max t
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ η) (mem_univ θ)

/-! ### Main Theorem 1: Large-Scale Flow Approximation (`thm:main1`) -/

private lemma polar_unit_repr (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ • planarUnitVec (Complex.arg ⟨x 0, x 1⟩) = x := by
  set z : ℂ := ⟨x 0, x 1⟩
  have hz_norm : ‖z‖ = ‖x‖ := by
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [z, RCLike.inner_apply, conj_trivial]
    nlinarith [norm_nonneg z, norm_nonneg x]
  ext i; fin_cases i
  · change ‖x‖ * planarUnitVec (Complex.arg z) 0 = x 0
    rw [planarUnitVec_zero_coord, ← hz_norm]
    exact Complex.norm_mul_cos_arg z
  · change ‖x‖ * planarUnitVec (Complex.arg z) 1 = x 1
    rw [planarUnitVec_one_coord, ← hz_norm]
    exact Complex.norm_mul_sin_arg z

private lemma delta1_term_bound
    {x b d u₁ : EuclideanSpace ℝ (Fin 2)} {D s₁ δ₁ : ℝ}
    (hD : 0 < D) (hr40 : 40 * D ≤ ‖x‖) (hdx_ne : d ≠ x)
    (hd_norm : ‖d‖ ≤ D) (hb_norm : ‖b‖ ≤ 2 * D)
    (hs₁ : s₁ = dist x b + dist x d)
    (hu₁ : u₁ = (dist x d)⁻¹ • (d - x))
    (hδ₁ : δ₁ = (2 * inner ℝ (d - b) u₁) / (s₁ + inner ℝ (d - b) u₁)) :
    |δ₁| ≤ 6 * D / ‖x‖ ∧
      ‖δ₁ • (d - x) + inner ℝ (b - d) (planarUnitVec (Complex.arg ⟨x 0, x 1⟩)) •
        planarUnitVec (Complex.arg ⟨x 0, x 1⟩)‖ ≤ 48 * D ^ 2 / ‖x‖ := by
  set α := Complex.arg ⟨x 0, x 1⟩
  have hxn : 0 < ‖x‖ := by linarith
  have hxd_pos : 0 < dist x d := dist_pos.mpr (Ne.symm hdx_ne)
  have hbd_norm : ‖b - d‖ ≤ 3 * D := by
    calc ‖b - d‖ ≤ ‖b‖ + ‖d‖ := norm_sub_le b d
      _ ≤ 3 * D := by linarith
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [hu₁, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxd_pos, ← dist_eq_norm,
      dist_comm d x, inv_mul_cancel₀ hxd_pos.ne']
  have hs₁_ge : 2 * ‖x‖ - 3 * D ≤ s₁ := by
    have h1 : ‖x‖ - ‖b‖ ≤ dist x b := by rw [dist_eq_norm]; exact norm_sub_norm_le x b
    have h2 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
    rw [hs₁]; linarith
  have hin₁_bd : |inner ℝ (d - b) u₁| ≤ 3 * D := by
    calc |inner ℝ (d - b) u₁| ≤ ‖d - b‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
      _ = ‖b - d‖ := by rw [hu₁_norm, mul_one, norm_sub_rev]
      _ ≤ 3 * D := hbd_norm
  have hden₁_ge : ‖x‖ ≤ s₁ + inner ℝ (d - b) u₁ := by linarith [(abs_le.mp hin₁_bd).1]
  have hden₁_pos : 0 < s₁ + inner ℝ (d - b) u₁ := by linarith
  have hδ₁_abs : |δ₁| ≤ 6 * D / ‖x‖ := by
    rw [hδ₁, abs_div, abs_of_pos hden₁_pos]
    calc |2 * inner ℝ (d - b) u₁| / (s₁ + inner ℝ (d - b) u₁)
        ≤ (6 * D) / (s₁ + inner ℝ (d - b) u₁) := by
          apply div_le_div_of_nonneg_right _ hden₁_pos.le
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ ≤ 6 * D / ‖x‖ := div_le_div_of_nonneg_left (by positivity) hxn hden₁_ge
  refine ⟨hδ₁_abs, ?_⟩
  have hx_polar : ‖x‖ • planarUnitVec α = x := polar_unit_repr x
  have hu₁_close : ‖u₁ + planarUnitVec α‖ ≤ 4 * D / ‖x‖ := by
    have hsplit : u₁ + planarUnitVec α = (dist x d)⁻¹ • d + (‖x‖⁻¹ - (dist x d)⁻¹) • x := by
      have h2 : ‖x‖⁻¹ • x = planarUnitVec α := by
        conv_lhs => arg 2; rw [← hx_polar]
        rw [smul_smul, inv_mul_cancel₀ hxn.ne', one_smul]
      rw [hu₁, ← h2]; module
    have hxd_ge : ‖x‖ / 2 ≤ dist x d := by
      have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
      linarith
    have ht1 : ‖(dist x d)⁻¹ • d‖ ≤ 2 * D / ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxd_pos, inv_mul_eq_div]
      calc ‖d‖ / dist x d ≤ D / (‖x‖ / 2) :=
            div_le_div₀ hD.le hd_norm (by positivity) hxd_ge
        _ = 2 * D / ‖x‖ := by field_simp [hxn.ne']
    have ht2 : ‖(‖x‖⁻¹ - (dist x d)⁻¹) • x‖ ≤ 2 * D / ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖x‖⁻¹ - (dist x d)⁻¹ = (dist x d - ‖x‖) / (‖x‖ * dist x d) by
          field_simp [hxn.ne', hxd_pos.ne'], abs_div, abs_of_pos (mul_pos hxn hxd_pos),
        div_mul_eq_mul_div, mul_comm _ ‖x‖, mul_div_mul_left _ _ hxn.ne']
      have habs : |dist x d - ‖x‖| ≤ D := by
        have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
        have h2 : dist x d ≤ ‖x‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le x d
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      calc |dist x d - ‖x‖| / dist x d ≤ D / (‖x‖ / 2) :=
            div_le_div₀ hD.le habs (by positivity) hxd_ge
        _ = 2 * D / ‖x‖ := by field_simp [hxn.ne']
    calc ‖u₁ + planarUnitVec α‖
        ≤ ‖(dist x d)⁻¹ • d‖ + ‖(‖x‖⁻¹ - (dist x d)⁻¹) • x‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * D / ‖x‖ + 2 * D / ‖x‖ := add_le_add ht1 ht2
      _ = 4 * D / ‖x‖ := by ring
  have hdx_eq : d - x = dist x d • u₁ := by
    rw [hu₁, smul_smul, mul_inv_cancel₀ hxd_pos.ne', one_smul]
  have h1 : δ₁ • (d - x) =
      (((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁)) * inner ℝ (d - b) u₁) • u₁ := by
    rw [hdx_eq, smul_smul, hδ₁]; congr 1; ring
  have hratio : |((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁)) - 1| ≤ 8 * D / ‖x‖ := by
    have hnum : (2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1 =
        (dist x d - dist x b - inner ℝ (d - b) u₁) / (s₁ + inner ℝ (d - b) u₁) := by
      have hne := hden₁_pos.ne'
      rw [hs₁] at hne ⊢; field_simp [hne]; ring
    rw [hnum, abs_div, abs_of_pos hden₁_pos]
    have hxb_d : |dist x d - dist x b| ≤ 3 * D := by
      have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
      have h2 : dist x d ≤ ‖x‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le x d
      have h3 : ‖x‖ - ‖b‖ ≤ dist x b := by rw [dist_eq_norm]; exact norm_sub_norm_le x b
      have h4 : dist x b ≤ ‖x‖ + ‖b‖ := by rw [dist_eq_norm]; exact norm_sub_le x b
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc |dist x d - dist x b - inner ℝ (d - b) u₁| / (s₁ + inner ℝ (d - b) u₁)
        ≤ (6 * D) / ‖x‖ := by
          apply div_le_div₀ (by positivity) _ hxn hden₁_ge
          calc |dist x d - dist x b - inner ℝ (d - b) u₁|
              ≤ |dist x d - dist x b| + |inner ℝ (d - b) u₁| := abs_sub _ _
            _ ≤ 6 * D := by linarith
      _ ≤ 8 * D / ‖x‖ := div_le_div_of_nonneg_right (by linarith) hxn.le
  have hsplit2 : (((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁)) * inner ℝ (d - b) u₁) • u₁ +
      inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α =
      (((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1) * inner ℝ (d - b) u₁) • u₁ +
      inner ℝ (d - b) (u₁ + planarUnitVec α) • u₁ +
      (-inner ℝ (d - b) (planarUnitVec α)) • (u₁ + planarUnitVec α) := by
    have hbd_neg : inner ℝ (b - d) (planarUnitVec α) = -inner ℝ (d - b) (planarUnitVec α) := by
      rw [show b - d = -(d - b) by abel, inner_neg_left]
    have hin_u1 : inner ℝ (d - b) u₁ =
        inner ℝ (d - b) (u₁ + planarUnitVec α) - inner ℝ (d - b) (planarUnitVec α) := by
      rw [inner_add_right]; ring
    rw [hbd_neg]
    set r1 := (2 * dist x d) / (s₁ + inner ℝ (d - b) u₁)
    rw [hin_u1]; module
  rw [h1, hsplit2]
  have ha1 : ‖(((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1) * inner ℝ (d - b) u₁) • u₁‖ ≤
      24 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs, abs_mul]
    calc |(2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1| * |inner ℝ (d - b) u₁|
        ≤ (8 * D / ‖x‖) * (3 * D) :=
          mul_le_mul hratio hin₁_bd (abs_nonneg _) (by positivity)
      _ = 24 * D ^ 2 / ‖x‖ := by ring
  have ha2 : ‖inner ℝ (d - b) (u₁ + planarUnitVec α) • u₁‖ ≤ 12 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs]
    calc |inner ℝ (d - b) (u₁ + planarUnitVec α)|
        ≤ ‖d - b‖ * ‖u₁ + planarUnitVec α‖ := abs_real_inner_le_norm _ _
      _ ≤ (3 * D) * (4 * D / ‖x‖) := by
          rw [norm_sub_rev]
          exact mul_le_mul hbd_norm hu₁_close (norm_nonneg _) (by positivity)
      _ = 12 * D ^ 2 / ‖x‖ := by ring
  have ha3 : ‖(-inner ℝ (d - b) (planarUnitVec α)) • (u₁ + planarUnitVec α)‖ ≤
      12 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hin_bd : |inner ℝ (d - b) (planarUnitVec α)| ≤ 3 * D := by
      calc |inner ℝ (d - b) (planarUnitVec α)|
          ≤ ‖d - b‖ * ‖planarUnitVec α‖ := abs_real_inner_le_norm _ _
        _ ≤ 3 * D := by rw [norm_planarUnitVec, mul_one, norm_sub_rev]; exact hbd_norm
    calc |inner ℝ (d - b) (planarUnitVec α)| * ‖u₁ + planarUnitVec α‖
        ≤ (3 * D) * (4 * D / ‖x‖) :=
          mul_le_mul hin_bd hu₁_close (norm_nonneg _) (by positivity)
      _ = 12 * D ^ 2 / ‖x‖ := by ring
  calc ‖(((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1) * inner ℝ (d - b) u₁) • u₁ +
          inner ℝ (d - b) (u₁ + planarUnitVec α) • u₁ +
          (-inner ℝ (d - b) (planarUnitVec α)) • (u₁ + planarUnitVec α)‖
      ≤ ‖(((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1) * inner ℝ (d - b) u₁) • u₁ +
          inner ℝ (d - b) (u₁ + planarUnitVec α) • u₁‖ +
        ‖(-inner ℝ (d - b) (planarUnitVec α)) • (u₁ + planarUnitVec α)‖ := norm_add_le _ _
    _ ≤ ‖(((2 * dist x d) / (s₁ + inner ℝ (d - b) u₁) - 1) * inner ℝ (d - b) u₁) • u₁‖ +
        ‖inner ℝ (d - b) (u₁ + planarUnitVec α) • u₁‖ +
        ‖(-inner ℝ (d - b) (planarUnitVec α)) • (u₁ + planarUnitVec α)‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ 24 * D ^ 2 / ‖x‖ + 12 * D ^ 2 / ‖x‖ + 12 * D ^ 2 / ‖x‖ :=
          add_le_add (add_le_add ha1 ha2) ha3
    _ = 48 * D ^ 2 / ‖x‖ := by ring

private lemma delta2_term_bound
    {x y b d u₂ : EuclideanSpace ℝ (Fin 2)} {D s₂ δ₂ : ℝ}
    (hD : 0 < D) (hr40 : 40 * D ≤ ‖x‖) (hby_ne : b ≠ y)
    (hd_norm : ‖d‖ ≤ D) (hb_norm : ‖b‖ ≤ 2 * D)
    (hy_lower : ‖x‖ - (7 / 2 : ℝ) * D ≤ ‖y‖) (hy_le : ‖y‖ ≤ ‖x‖ + 4 * D)
    (hyx_close : ‖y + x‖ ≤ 4 * D)
    (hs₂ : s₂ = dist y d + dist y b)
    (hu₂ : u₂ = (dist y b)⁻¹ • (b - y))
    (hδ₂ : δ₂ = (2 * inner ℝ (b - d) u₂) / (s₂ + inner ℝ (b - d) u₂)) :
    |δ₂| ≤ 6 * D / ‖x‖ ∧
      ‖δ₂ • (d - x) + inner ℝ (b - d) (planarUnitVec (Complex.arg ⟨x 0, x 1⟩)) •
        planarUnitVec (Complex.arg ⟨x 0, x 1⟩)‖ ≤ 126 * D ^ 2 / ‖x‖ := by
  set α := Complex.arg ⟨x 0, x 1⟩
  have hxn : 0 < ‖x‖ := by linarith
  have hyb_pos : 0 < dist y b := dist_pos.mpr (Ne.symm hby_ne)
  have hbd_norm : ‖b - d‖ ≤ 3 * D := by
    calc ‖b - d‖ ≤ ‖b‖ + ‖d‖ := norm_sub_le b d
      _ ≤ 3 * D := by linarith
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [hu₂, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyb_pos, ← dist_eq_norm,
      dist_comm b y, inv_mul_cancel₀ hyb_pos.ne']
  have hs₂_ge : 2 * ‖x‖ - 10 * D ≤ s₂ := by
    have h1 : ‖y‖ - ‖d‖ ≤ dist y d := by rw [dist_eq_norm]; exact norm_sub_norm_le y d
    have h2 : ‖y‖ - ‖b‖ ≤ dist y b := by rw [dist_eq_norm]; exact norm_sub_norm_le y b
    rw [hs₂]; linarith
  have hin₂_bd : |inner ℝ (b - d) u₂| ≤ 3 * D := by
    calc |inner ℝ (b - d) u₂| ≤ ‖b - d‖ * ‖u₂‖ := abs_real_inner_le_norm _ _
      _ = ‖b - d‖ := by rw [hu₂_norm, mul_one]
      _ ≤ 3 * D := hbd_norm
  have hden₂_ge : ‖x‖ ≤ s₂ + inner ℝ (b - d) u₂ := by linarith [(abs_le.mp hin₂_bd).1]
  have hden₂_pos : 0 < s₂ + inner ℝ (b - d) u₂ := by linarith
  have hδ₂_abs : |δ₂| ≤ 6 * D / ‖x‖ := by
    rw [hδ₂, abs_div, abs_of_pos hden₂_pos]
    calc |2 * inner ℝ (b - d) u₂| / (s₂ + inner ℝ (b - d) u₂)
        ≤ (6 * D) / (s₂ + inner ℝ (b - d) u₂) := by
          apply div_le_div_of_nonneg_right _ hden₂_pos.le
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ ≤ 6 * D / ‖x‖ := div_le_div_of_nonneg_left (by positivity) hxn hden₂_ge
  refine ⟨hδ₂_abs, ?_⟩
  have hx_polar : ‖x‖ • planarUnitVec α = x := polar_unit_repr x
  have hrem_norm : ‖d - x + ‖x‖ • planarUnitVec α‖ ≤ D := by
    rw [hx_polar, sub_add_cancel]; exact hd_norm
  have hratio₂ : |(2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1| ≤ 14 * D / ‖x‖ := by
    have hnum : (2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1 =
        (2 * ‖x‖ - s₂ - inner ℝ (b - d) u₂) / (s₂ + inner ℝ (b - d) u₂) := by
      field_simp [hden₂_pos.ne']; ring
    rw [hnum, abs_div, abs_of_pos hden₂_pos]
    have hs₂_le : s₂ ≤ 2 * ‖x‖ + 11 * D := by
      have h1 : dist y d ≤ ‖y‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le y d
      have h2 : dist y b ≤ ‖y‖ + ‖b‖ := by rw [dist_eq_norm]; exact norm_sub_le y b
      rw [hs₂]; linarith
    have h1 : |2 * ‖x‖ - s₂| ≤ 11 * D := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc |2 * ‖x‖ - s₂ - inner ℝ (b - d) u₂| / (s₂ + inner ℝ (b - d) u₂)
        ≤ (14 * D) / ‖x‖ := by
          apply div_le_div₀ (by positivity) _ hxn hden₂_ge
          calc |2 * ‖x‖ - s₂ - inner ℝ (b - d) u₂|
              ≤ |2 * ‖x‖ - s₂| + |inner ℝ (b - d) u₂| := abs_sub _ _
            _ ≤ 14 * D := by linarith
      _ = 14 * D / ‖x‖ := rfl
  have hsplit_δ₂ : δ₂ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α =
      δ₂ • (d - x + ‖x‖ • planarUnitVec α) +
      (-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) • planarUnitVec α +
      (-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α := by
    have hdx_s : d - x = (d - x + ‖x‖ • planarUnitVec α) - ‖x‖ • planarUnitVec α := by abel
    have h2x : δ₂ • (‖x‖ • planarUnitVec α) =
        (((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂)) * inner ℝ (b - d) u₂) • planarUnitVec α := by
      rw [smul_smul, hδ₂]; congr 1; ring
    have hin_u2 : inner ℝ (b - d) u₂ =
        inner ℝ (b - d) (u₂ - planarUnitVec α) + inner ℝ (b - d) (planarUnitVec α) := by
      rw [← inner_add_right, sub_add_cancel]
    calc δ₂ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α
        = δ₂ • (d - x + ‖x‖ • planarUnitVec α) - δ₂ • (‖x‖ • planarUnitVec α) +
            inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α := by
          conv_lhs => arg 1; arg 2; rw [hdx_s]
          rw [smul_sub]
      _ = δ₂ • (d - x + ‖x‖ • planarUnitVec α) +
          (-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) •
            planarUnitVec α +
          (-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α := by
          rw [h2x, sub_eq_add_neg, ← neg_smul, add_assoc (δ₂ • (d - x + ‖x‖ • planarUnitVec α)),
            add_assoc (δ₂ • (d - x + ‖x‖ • planarUnitVec α))]
          congr 1
          rw [← add_smul, ← add_smul]
          congr 1; rw [hin_u2]; ring
  rw [hsplit_δ₂]
  have hb1 : ‖δ₂ • (d - x + ‖x‖ • planarUnitVec α)‖ ≤ 6 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |δ₂| * ‖d - x + ‖x‖ • planarUnitVec α‖
        ≤ (6 * D / ‖x‖) * D := mul_le_mul hδ₂_abs hrem_norm (norm_nonneg _) (by positivity)
      _ = 6 * D ^ 2 / ‖x‖ := by ring
  have hb2 : ‖(-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) •
      planarUnitVec α‖ ≤ 42 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, norm_planarUnitVec, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
    calc |(2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1| * |inner ℝ (b - d) u₂|
        ≤ (14 * D / ‖x‖) * (3 * D) := mul_le_mul hratio₂ hin₂_bd (abs_nonneg _) (by positivity)
      _ = 42 * D ^ 2 / ‖x‖ := by ring
  have hb3 : ‖(-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α‖ ≤
      72 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, norm_planarUnitVec, mul_one, Real.norm_eq_abs, abs_neg]
    have hu₂_24 : ‖u₂ - planarUnitVec α‖ ≤ 24 * D / ‖x‖ := by
      have hsplit : u₂ - planarUnitVec α =
          (dist y b)⁻¹ • (b - (y + x)) + ((dist y b)⁻¹ - ‖x‖⁻¹) • x := by
        have h2 : planarUnitVec α = ‖x‖⁻¹ • x := by
          conv_rhs => arg 2; rw [← hx_polar]
          rw [smul_smul, inv_mul_cancel₀ hxn.ne', one_smul]
        rw [hu₂, h2, sub_smul, smul_sub, smul_sub, smul_add]; abel
      have hyb_ge : ‖x‖ / 2 ≤ dist y b := by
        have h1 : ‖y‖ - ‖b‖ ≤ dist y b := by rw [dist_eq_norm]; exact norm_sub_norm_le y b
        linarith
      have ht1 : ‖(dist y b)⁻¹ • (b - (y + x))‖ ≤ 12 * D / ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyb_pos, inv_mul_eq_div]
        have hnum : ‖b - (y + x)‖ ≤ 6 * D := by
          calc ‖b - (y + x)‖ ≤ ‖b‖ + ‖y + x‖ := norm_sub_le _ _
            _ ≤ 6 * D := by linarith
        calc ‖b - (y + x)‖ / dist y b ≤ (6 * D) / (‖x‖ / 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hyb_ge
          _ = 12 * D / ‖x‖ := by field_simp [hxn.ne']; ring
      have ht2 : ‖((dist y b)⁻¹ - ‖x‖⁻¹) • x‖ ≤ 12 * D / ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          show (dist y b)⁻¹ - ‖x‖⁻¹ = (‖x‖ - dist y b) / (‖x‖ * dist y b) by
            field_simp [hxn.ne', hyb_pos.ne'], abs_div, abs_of_pos (mul_pos hxn hyb_pos),
          div_mul_eq_mul_div, mul_comm ‖x‖ (dist y b), mul_div_mul_right _ _ hxn.ne']
        have habs : |‖x‖ - dist y b| ≤ 6 * D := by
          have h1 : ‖y‖ - ‖b‖ ≤ dist y b := by rw [dist_eq_norm]; exact norm_sub_norm_le y b
          have h2 : dist y b ≤ ‖y‖ + ‖b‖ := by rw [dist_eq_norm]; exact norm_sub_le y b
          have hx_tri : ‖x‖ ≤ ‖y + x‖ + ‖y‖ := by
            calc ‖x‖ = ‖(y + x) - y‖ := by congr 1; abel
              _ ≤ ‖y + x‖ + ‖y‖ := norm_sub_le _ _
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        calc |‖x‖ - dist y b| / dist y b ≤ (6 * D) / (‖x‖ / 2) :=
              div_le_div₀ (by positivity) habs (by positivity) hyb_ge
          _ = 12 * D / ‖x‖ := by field_simp [hxn.ne']; ring
      calc ‖u₂ - planarUnitVec α‖
          = ‖(dist y b)⁻¹ • (b - (y + x)) + ((dist y b)⁻¹ - ‖x‖⁻¹) • x‖ := by rw [hsplit]
        _ ≤ ‖(dist y b)⁻¹ • (b - (y + x))‖ + ‖((dist y b)⁻¹ - ‖x‖⁻¹) • x‖ := norm_add_le _ _
        _ ≤ 12 * D / ‖x‖ + 12 * D / ‖x‖ := add_le_add ht1 ht2
        _ = 24 * D / ‖x‖ := by ring
    calc |inner ℝ (b - d) (u₂ - planarUnitVec α)|
        ≤ ‖b - d‖ * ‖u₂ - planarUnitVec α‖ := abs_real_inner_le_norm _ _
      _ ≤ (3 * D) * (24 * D / ‖x‖) :=
          mul_le_mul hbd_norm hu₂_24 (norm_nonneg _) (by positivity)
      _ = 72 * D ^ 2 / ‖x‖ := by ring
  calc ‖δ₂ • (d - x + ‖x‖ • planarUnitVec α) +
          (-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) •
            planarUnitVec α +
          (-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α‖
      ≤ ‖δ₂ • (d - x + ‖x‖ • planarUnitVec α) +
          (-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) •
            planarUnitVec α‖ +
        ‖(-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α‖ := norm_add_le _ _
    _ ≤ ‖δ₂ • (d - x + ‖x‖ • planarUnitVec α)‖ +
        ‖(-(((2 * ‖x‖) / (s₂ + inner ℝ (b - d) u₂) - 1) * inner ℝ (b - d) u₂)) •
          planarUnitVec α‖ +
        ‖(-inner ℝ (b - d) (u₂ - planarUnitVec α)) • planarUnitVec α‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ 6 * D ^ 2 / ‖x‖ + 42 * D ^ 2 / ‖x‖ + 72 * D ^ 2 / ‖x‖ :=
          add_le_add (add_le_add hb1 hb2) hb3
    _ = 120 * D ^ 2 / ‖x‖ := by ring
    _ ≤ 126 * D ^ 2 / ‖x‖ :=
          div_le_div_of_nonneg_right (by linarith [sq_pos_of_pos hD]) hxn.le

private lemma norm_segmentBilliard_two_sub_tangent_proj_le
    {x y b d : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hD : 0 < D) (hr40 : 40 * D ≤ ‖x‖) (hdx_ne : d ≠ x) (hby_ne : b ≠ y)
    (hd_norm : ‖d‖ ≤ D) (hb_norm : ‖b‖ ≤ 2 * D)
    (hy_lower : ‖x‖ - (7 / 2 : ℝ) * D ≤ ‖y‖) (hy_le : ‖y‖ ≤ ‖x‖ + 4 * D)
    (hyx_close : ‖y + x‖ ≤ 4 * D)
    (hy_seg : y = segmentOuterLengthBilliard b d x) :
    ‖segmentOuterLengthBilliard d b y - x -
        (-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
          planarTangentVec (Complex.arg ⟨x 0, x 1⟩)‖ ≤
      264 * D ^ 2 / ‖x‖ := by
  have hxn : 0 < ‖x‖ := by linarith
  have hbd_norm : ‖b - d‖ ≤ 3 * D := by
    calc ‖b - d‖ ≤ ‖b‖ + ‖d‖ := norm_sub_le b d
      _ ≤ 3 * D := by linarith
  have hstrict₁ : dist d b < dist x b + dist x d := by
    have h1 : dist d b ≤ 3 * D := by rw [dist_comm, dist_eq_norm]; exact hbd_norm
    have h2 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
    linarith [dist_nonneg (x := x) (y := b)]
  have hstrict₂ : dist b d < dist y d + dist y b := by
    have h1 : dist b d ≤ 3 * D := by rw [dist_eq_norm]; exact hbd_norm
    have h2 : ‖y‖ - ‖d‖ ≤ dist y d := by rw [dist_eq_norm]; exact norm_sub_norm_le y d
    linarith [dist_nonneg (x := y) (y := b)]
  set s₁ := dist x b + dist x d
  set u₁ := (dist x d)⁻¹ • (d - x)
  set δ₁ := (2 * inner ℝ (d - b) u₁) / (s₁ + inner ℝ (d - b) u₁)
  set s₂ := dist y d + dist y b
  set u₂ := (dist y b)⁻¹ • (b - y)
  set δ₂ := (2 * inner ℝ (b - d) u₂) / (s₂ + inner ℝ (b - d) u₂)
  set α := Complex.arg ⟨x 0, x 1⟩
  have hw_id : segmentOuterLengthBilliard d b y - x =
      (2 - δ₂) • (b - d) + (δ₁ + δ₂ - δ₁ * δ₂) • (d - x) := by
    subst y
    exact segmentOuterLengthBilliard_two_sub_self hdx_ne hstrict₁ hby_ne hstrict₂
  obtain ⟨hδ₁_abs, hδ₁_dx⟩ := delta1_term_bound hD hr40 hdx_ne hd_norm hb_norm rfl rfl rfl
  obtain ⟨hδ₂_abs, hδ₂_dx⟩ :=
    delta2_term_bound hD hr40 hby_ne hd_norm hb_norm hy_lower hy_le hyx_close rfl rfl rfl
  have hterm_b : ‖(-δ₂) • (b - d)‖ ≤ 18 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    calc |δ₂| * ‖b - d‖ ≤ (6 * D / ‖x‖) * (3 * D) :=
          mul_le_mul hδ₂_abs hbd_norm (norm_nonneg _) (by positivity)
      _ = 18 * D ^ 2 / ‖x‖ := by ring
  have hdx_norm : ‖d - x‖ ≤ ‖x‖ + D := by
    calc ‖d - x‖ ≤ ‖d‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + D := by linarith
  have hδ₁δ₂ : ‖(-δ₁ * δ₂) • (d - x)‖ ≤ 72 * D ^ 2 / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    have hmul : |δ₁| * |δ₂| ≤ (6 * D / ‖x‖) * (6 * D / ‖x‖) :=
      mul_le_mul hδ₁_abs hδ₂_abs (abs_nonneg _) (by positivity)
    calc |δ₁| * |δ₂| * ‖d - x‖
        ≤ (36 * D ^ 2 / ‖x‖ ^ 2) * (‖x‖ + D) := by
          have : (6 * D / ‖x‖) * (6 * D / ‖x‖) = 36 * D ^ 2 / ‖x‖ ^ 2 := by ring
          rw [← this]; exact mul_le_mul hmul hdx_norm (norm_nonneg _) (by positivity)
      _ ≤ 72 * D ^ 2 / ‖x‖ := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hxn) hxn]
          have h36 : 36 * D ^ 2 * (‖x‖ + D) * ‖x‖ =
              36 * D ^ 2 * ‖x‖ ^ 2 + 36 * D ^ 3 * ‖x‖ := by ring
          have h72 : 72 * D ^ 2 * ‖x‖ ^ 2 =
              36 * D ^ 2 * ‖x‖ ^ 2 + 36 * D ^ 2 * ‖x‖ ^ 2 := by ring
          have hcube : 36 * D ^ 3 * ‖x‖ ≤ 36 * D ^ 2 * ‖x‖ ^ 2 := by
            have h1 : D ≤ ‖x‖ := by linarith only [hr40, hD]
            calc 36 * D ^ 3 * ‖x‖ = (36 * D ^ 2 * ‖x‖) * D := by ring
              _ ≤ (36 * D ^ 2 * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 36 * D ^ 2 * ‖x‖ ^ 2 := by ring
          linarith only [h36, h72, hcube]
  have hdecom_bd : (2 : ℝ) • (b - d) =
      (2 * inner ℝ (b - d) (planarUnitVec α)) • planarUnitVec α +
      (2 * inner ℝ (b - d) (planarTangentVec α)) • planarTangentVec α := by
    conv_lhs => arg 2; rw [decom_basis α (b - d)]
    module
  have hsplit : segmentOuterLengthBilliard d b y - x -
      (-2 * inner ℝ (d - b) (planarTangentVec α)) • planarTangentVec α =
      (δ₁ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α) +
      (δ₂ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α) +
      (-δ₂) • (b - d) +
      (-δ₁ * δ₂) • (d - x) := by
    have hbd_tan : inner ℝ (b - d) (planarTangentVec α) =
        -inner ℝ (d - b) (planarTangentVec α) := by
      rw [show b - d = -(d - b) by abel, inner_neg_left]
    rw [hw_id, show (2 - δ₂) • (b - d) = (2 : ℝ) • (b - d) + (-δ₂) • (b - d) by module,
      hdecom_bd, hbd_tan,
      show (δ₁ + δ₂ - δ₁ * δ₂) • (d - x) =
        δ₁ • (d - x) + δ₂ • (d - x) + (-δ₁ * δ₂) • (d - x) by module]
    module
  rw [hsplit]
  have htri3 : ∀ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      ‖v₁ + v₂ + v₃ + v₄‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ := fun v₁ v₂ v₃ v₄ ↦ by
    linarith only [norm_add_le (v₁ + v₂ + v₃) v₄, norm_add_le (v₁ + v₂) v₃, norm_add_le v₁ v₂]
  refine (htri3 _ _ _ _).trans ?_
  calc ‖δ₁ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α‖ +
          ‖δ₂ • (d - x) + inner ℝ (b - d) (planarUnitVec α) • planarUnitVec α‖ +
          ‖(-δ₂) • (b - d)‖ + ‖(-δ₁ * δ₂) • (d - x)‖
      ≤ 48 * D ^ 2 / ‖x‖ + 126 * D ^ 2 / ‖x‖ + 18 * D ^ 2 / ‖x‖ + 72 * D ^ 2 / ‖x‖ :=
        add_le_add (add_le_add (add_le_add hδ₁_dx hδ₂_dx) hterm_b) hδ₁δ₂
    _ = 264 * D ^ 2 / ‖x‖ := by ring

private lemma dist_negTangentPt_posTangentPt_billiard_le
    {x : EuclideanSpace ℝ (Fin 2)}
    (hr40 : 40 * γ.diam ≤ ‖x‖)
    (hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy_ge : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    dist (γ.negTangentPt x) (γ.posTangentPt (γ.outerLengthBilliard x)) ≤
      12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ := by
  have hD := γ.diam_pos
  have hC₃ := γ.maxRadiusOfCurvature_pos
  have hyn : 0 < ‖γ.outerLengthBilliard x‖ := by linarith
  set y := γ.outerLengthBilliard x
  obtain ⟨k, hk⟩ := γ.negTangentAngle_outerLengthBilliard_mod hx_out
  set α₁ := γ.negTangentAngle x
  set α₂ := γ.posTangentAngle x
  set α₃ := γ.posTangentAngle y
  have hφx : γ.tangentAngle x = Real.pi - (α₂ - α₁) := γ.tangentAngle_def x
  have hφy : γ.tangentAngle y = Real.pi - (α₃ - (α₂ + k * (2 * Real.pi))) := by
    have h1 := γ.tangentAngle_def y; dsimp only [α₃, y]; rw [hk] at h1; linarith
  obtain ⟨_, _, _, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx_out
  have hpos_sum : 0 < γ.tangentAngle x + γ.tangentAngle y :=
    add_pos (γ.tangentAngle_mem_Ioo hx_out).1 (γ.tangentAngle_mem_Ioo hy_out).1
  have hang_eq : α₁ + ↑(k + 1) * (2 * Real.pi) - α₃ =
      γ.tangentAngle x + γ.tangentAngle y := by
    push_cast; linarith
  have hφy_le : γ.tangentAngle y ≤ 4 * γ.diam * ‖y‖⁻¹ := by
    simpa [div_eq_mul_inv] using
      γ.tangentAngle_le_four_diam_div_norm (by linarith only [hy_ge, hD])
  have hφx_le : γ.tangentAngle x ≤ 8 * γ.diam * ‖y‖⁻¹ := by
    have hx_half : ‖y‖ / 2 ≤ ‖x‖ :=
      γ.norm_preimage_ge_half_norm hx_out (by linarith only [hy_ge, hD])
    have h1 : γ.tangentAngle x ≤ 4 * γ.diam / ‖x‖ :=
      γ.tangentAngle_le_four_diam_div_norm (by linarith only [hr40, hD])
    calc γ.tangentAngle x ≤ 4 * γ.diam / ‖x‖ := h1
      _ ≤ 4 * γ.diam / (‖y‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx_half
      _ = 8 * γ.diam * ‖y‖⁻¹ := by field_simp [hyn.ne']; ring
  rw [negTangentPt_def, posTangentPt_def,
    ← γ.periodic_planarSupportCurve.int_mul (k + 1) α₁]
  calc dist (planarSupportCurve γ.support (α₁ + ↑(k + 1) * (2 * Real.pi)))
          (planarSupportCurve γ.support α₃)
      ≤ γ.maxRadiusOfCurvature * |α₁ + ↑(k + 1) * (2 * Real.pi) - α₃| :=
        dist_planarSupportCurve_le_maxRadiusOfCurvature γ _ _
    _ = γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle y) := by
        rw [hang_eq, abs_of_pos hpos_sum]
    _ ≤ γ.maxRadiusOfCurvature * (8 * γ.diam * ‖y‖⁻¹ + 4 * γ.diam * ‖y‖⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hφx_le hφy_le) hC₃.le
    _ = 12 * γ.maxRadiusOfCurvature * γ.diam * ‖y‖⁻¹ := by ring

private lemma norm_tangent_proj_sub_asympField_le
    {C₂ w_min : ℝ} (hw_min : 0 < w_min)
    (hwidth : ∀ {r : ℝ}, γ.diam < r → ∀ α : ℝ,
      |γ.stripWidth α - abs (inner ℝ (γ.posTangentPt (r • planarUnitVec α) -
        γ.negTangentPt (r • planarUnitVec α)) (planarTangentVec α))| ≤ C₂ / r)
    (hbounds : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      2 * w_min ≤ ‖γ.asympField x‖ ∧ ‖γ.asympField x‖ ≤ 2 * γ.diam)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hr40 : 40 * γ.diam ≤ ‖x‖) (hr_wmin : 4 * γ.diam ^ 2 / w_min + 1 ≤ ‖x‖)
    (hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy_ge : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖)
    (hy_half : ‖x‖ / 2 ≤ ‖γ.outerLengthBilliard x‖)
    (hab : dist (γ.posTangentPt (γ.outerLengthBilliard x)) (γ.focusB x) ≤
      12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹) :
    ‖(-2 * inner ℝ (γ.posTangentPt x - γ.focusB x)
        (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
          planarTangentVec (Complex.arg ⟨x 0, x 1⟩) - γ.asympField x‖ ≤
      (2 * C₂ + 96 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖ := by
  have hD := γ.diam_pos
  have hC₃ := γ.maxRadiusOfCurvature_pos
  have hxn : 0 < ‖x‖ := by linarith
  have hyn : 0 < ‖γ.outerLengthBilliard x‖ := by linarith
  set y := γ.outerLengthBilliard x
  set a := γ.posTangentPt y
  set b := γ.focusB x
  set d := γ.posTangentPt x
  set α := Complex.arg ⟨x 0, x 1⟩
  have hx_polar : ‖x‖ • planarUnitVec α = x := polar_unit_repr x
  have hX_eq : γ.asympField x = (-2 * γ.stripWidth α) • planarTangentVec α := by
    rw [← hx_polar]; exact γ.asympField_smul_planarUnitVec hxn α
  rw [hX_eq, ← sub_smul, norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs,
    show -2 * inner ℝ (d - b) (planarTangentVec α) - -2 * γ.stripWidth α =
      2 * (γ.stripWidth α - inner ℝ (d - b) (planarTangentVec α)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw_est :
      |γ.stripWidth α - abs (inner ℝ (d - γ.negTangentPt x) (planarTangentVec α))| ≤ C₂ / ‖x‖ := by
    have h0 := hwidth (by linarith only [hr40, hD] : γ.diam < ‖x‖) α
    simpa only [hx_polar] using h0
  have hpos_proj : 0 < inner ℝ (d - γ.negTangentPt x) (planarTangentVec α) := by
    have hunit_ne : planarUnitVec α ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_planarUnitVec]; exact zero_lt_one)
    have hw_lb : w_min ≤ γ.stripWidth α := by
      have hb1 := (hbounds hunit_ne).1
      rw [← one_smul ℝ (planarUnitVec α), γ.asympField_smul_planarUnitVec zero_lt_one α,
        norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by rw [γ.stripWidth_eq]; exact add_pos (γ.support_pos _) (γ.support_pos _))]
        at hb1
      linarith only [hb1]
    have h4_lt : 4 * γ.diam ^ 2 / ‖x‖ < w_min := by
      rw [div_lt_iff₀ hxn]
      have h1 := (div_lt_iff₀ hw_min).mp
        (by linarith only [hr_wmin] : 4 * γ.diam ^ 2 / w_min < ‖x‖)
      nlinarith only [h1, hw_min, hxn]
    have h_ge : γ.stripWidth α - 4 * γ.diam ^ 2 / ‖x‖ ≤
        inner ℝ (d - γ.negTangentPt x) (planarTangentVec α) := by
      have h0 := γ.inner_posTangentPt_sub_negTangentPt_ge hr40
      exact h0
    linarith only [hw_lb, h4_lt, h_ge]
  rw [abs_of_pos hpos_proj] at hw_est
  have hnb_proj : |inner ℝ (b - γ.negTangentPt x) (planarTangentVec α)| ≤
      48 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ := by
    have hna_le := γ.dist_negTangentPt_posTangentPt_billiard_le hr40 hx_out hy_ge
    have hnb_dist : dist (γ.negTangentPt x) b ≤
        24 * γ.maxRadiusOfCurvature * γ.diam * ‖y‖⁻¹ := by
      have htri := dist_triangle (γ.negTangentPt x) a b
      linarith only [htri, hna_le, hab]
    calc |inner ℝ (b - γ.negTangentPt x) (planarTangentVec α)|
        ≤ ‖b - γ.negTangentPt x‖ * ‖planarTangentVec α‖ := abs_real_inner_le_norm _ _
      _ = dist (γ.negTangentPt x) b := by
          rw [norm_planarTangentVec, mul_one, dist_comm, dist_eq_norm]
      _ ≤ (24 * γ.maxRadiusOfCurvature * γ.diam) / ‖y‖ := by
          simpa [div_eq_mul_inv] using hnb_dist
      _ ≤ (24 * γ.maxRadiusOfCurvature * γ.diam) / (‖x‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hy_half
      _ = 48 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ := by field_simp [hxn.ne']; ring
  have hdiff_split : γ.stripWidth α - inner ℝ (d - b) (planarTangentVec α) =
      (γ.stripWidth α - inner ℝ (d - γ.negTangentPt x) (planarTangentVec α)) +
      inner ℝ (b - γ.negTangentPt x) (planarTangentVec α) := by
    simp only [inner_sub_left]; ring
  have htot : |γ.stripWidth α - inner ℝ (d - b) (planarTangentVec α)| ≤
      (C₂ + 48 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖ := by
    calc |γ.stripWidth α - inner ℝ (d - b) (planarTangentVec α)|
        ≤ |γ.stripWidth α - inner ℝ (d - γ.negTangentPt x) (planarTangentVec α)| +
            |inner ℝ (b - γ.negTangentPt x) (planarTangentVec α)| := by
          rw [hdiff_split]; exact abs_add_le _ _
      _ ≤ C₂ / ‖x‖ + 48 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ := add_le_add hw_est hnb_proj
      _ = (C₂ + 48 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖ := by ring
  calc 2 * |γ.stripWidth α - inner ℝ (d - b) (planarTangentVec α)|
      ≤ 2 * ((C₂ + 48 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖) :=
        mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = (2 * C₂ + 96 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖ := by ring

private lemma norm_segmentBilliard_two_sub_sub_asympField_le :
    ∃ C_seg > 0, ∃ R_seg > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, R_seg ≤ ‖x‖ →
      ‖segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x) - x - γ.asympField x‖ ≤ C_seg / ‖x‖ := by
  obtain ⟨C₂, hC₂, hwidth⟩ := γ.exists_const_stripWidth_sub_tangency_proj_le
  obtain ⟨w_min, hw_min, hbounds⟩ := γ.exists_asympField_norm_bounds
  have hD := γ.diam_pos
  have hC₃ := γ.maxRadiusOfCurvature_pos
  set R_seg := max (40 * γ.diam) (max (24 * γ.maxRadiusOfCurvature) (4 * γ.diam ^ 2 / w_min + 1))
  have hR_pos : 0 < R_seg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_seg := 2 * C₂ + 320 * γ.diam ^ 2 + 96 * γ.maxRadiusOfCurvature * γ.diam + 1
  refine ⟨C_seg, by positivity, R_seg, hR_pos, fun {x} hx ↦ ?_⟩
  have hr40 : 40 * γ.diam ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hrC₃ : 24 * γ.maxRadiusOfCurvature ≤ ‖x‖ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hr_wmin : 4 * γ.diam ^ 2 / w_min + 1 ≤ ‖x‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxn : 0 < ‖x‖ := by linarith
  have hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
    γ.not_mem_body_of_diam_lt_norm (by linarith)
  set y := γ.outerLengthBilliard x
  set a := γ.posTangentPt y
  set b := γ.focusB x
  set d := γ.posTangentPt x
  have hd_mem : d ∈ planarSupportBody γ.support γ.isPlanarSupportFun := by
    dsimp only [d]; rw [posTangentPt_def]
    exact planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _
  have hd_norm : ‖d‖ ≤ γ.diam := γ.mem_body_norm_le_diam hd_mem
  have ha_norm : ‖a‖ ≤ γ.diam := by
    dsimp only [a]; rw [posTangentPt_def]
    exact γ.mem_body_norm_le_diam (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
  have hy_lower : ‖x‖ - (7 / 2 : ℝ) * γ.diam ≤ ‖y‖ := by
    have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
    have h2 : dist x d - dist y d ≤ (3 / 2 : ℝ) * γ.diam :=
      (abs_le.mp (γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out)).2
    have h3 : dist y d ≤ ‖y‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le y d
    linarith
  have hy_ge : 7 * γ.diam ≤ ‖y‖ := by linarith
  have hy_half : ‖x‖ / 2 ≤ ‖y‖ := by linarith
  have hyn : 0 < ‖y‖ := by linarith
  have hy_le : ‖y‖ ≤ ‖x‖ + 4 * γ.diam := by
    have h1 : ‖y‖ - ‖d‖ ≤ dist y d := by rw [dist_eq_norm]; exact norm_sub_norm_le y d
    have h2 : dist y d - dist x d ≤ (3 / 2 : ℝ) * γ.diam :=
      (abs_le.mp (by rw [abs_sub_comm]
                     exact γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out)).2
    have h3 : dist x d ≤ ‖x‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le x d
    linarith
  have hab : dist a b ≤ 12 * γ.maxRadiusOfCurvature * γ.diam * ‖y‖⁻¹ :=
    (γ.dist_focus_le hx_out hy_ge).1
  have hab_diam : dist a b ≤ γ.diam := by
    calc dist a b ≤ (12 * γ.maxRadiusOfCurvature * γ.diam) / ‖y‖ := by
          simpa [div_eq_mul_inv] using hab
      _ ≤ (12 * γ.maxRadiusOfCurvature * γ.diam) / (12 * γ.maxRadiusOfCurvature) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = γ.diam := by field_simp [hC₃.ne']
  have hb_norm : ‖b‖ ≤ 2 * γ.diam := by
    have h1 : ‖b‖ - ‖a‖ ≤ dist b a := by rw [dist_eq_norm]; exact norm_sub_norm_le b a
    rw [dist_comm] at h1; linarith
  have hy_seg : y = segmentOuterLengthBilliard b d x :=
    (γ.segmentOuterLengthBilliard_focus_eq hx_out hy_ge).symm
  have hdx_ne : d ≠ x := fun h ↦ hx_out (h ▸ hd_mem)
  have hby_ne : b ≠ y := fun h ↦ by
    have h1 := congrArg norm h; linarith
  have hyx_close : ‖y + x‖ ≤ 4 * γ.diam := by
    obtain ⟨t, ht_pos, hy_eq, _, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx_out
    set α' := γ.posTangentAngle x
    have hdx_vec : x - d = (-dist x d) • planarTangentVec α' := by
      have hsub := (γ.posTangentPt_sub_eq hx_out).1
      dsimp only [d, α']
      calc x - γ.posTangentPt x = -(γ.posTangentPt x - x) := by abel
        _ = -(dist x (γ.posTangentPt x) • planarTangentVec (γ.posTangentAngle x)) := by rw [hsub]
        _ = (-dist x (γ.posTangentPt x)) • planarTangentVec (γ.posTangentAngle x) := by module
    have hy_sub_d : y - d = t • planarTangentVec α' := by
      dsimp only [y, d, α']; rw [hy_eq]; exact add_sub_cancel_left _ _
    have hyx_exp : y + x = (2 : ℝ) • d + (t - dist x d) • planarTangentVec α' := by
      calc y + x = (2 : ℝ) • d + (y - d) + (x - d) := by module
        _ = _ := by rw [hy_sub_d, hdx_vec]; module
    have ht_eq : t = dist y d := by
      rw [dist_eq_norm, hy_sub_d, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        norm_planarTangentVec, mul_one]
    have htd_abs : |t - dist x d| ≤ (3 / 2 : ℝ) * γ.diam := by
      rw [ht_eq, abs_sub_comm]; exact γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out
    calc ‖y + x‖ ≤ ‖(2 : ℝ) • d‖ + ‖(t - dist x d) • planarTangentVec α'‖ := by
          rw [hyx_exp]; exact norm_add_le _ _
      _ = 2 * ‖d‖ + |t - dist x d| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_planarTangentVec, mul_one]
      _ ≤ 4 * γ.diam := by linarith
  have h1 := norm_segmentBilliard_two_sub_tangent_proj_le hD hr40 hdx_ne hby_ne hd_norm hb_norm
    hy_lower hy_le hyx_close hy_seg
  have h2 := γ.norm_tangent_proj_sub_asympField_le hw_min hwidth hbounds hr40 hr_wmin hx_out
    hy_ge hy_half hab
  have hsplit : segmentOuterLengthBilliard d b y - x - γ.asympField x =
      (segmentOuterLengthBilliard d b y - x -
        (-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
          planarTangentVec (Complex.arg ⟨x 0, x 1⟩)) +
      ((-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
          planarTangentVec (Complex.arg ⟨x 0, x 1⟩) - γ.asympField x) := by abel
  rw [hsplit]
  calc ‖(segmentOuterLengthBilliard d b y - x -
          (-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
            planarTangentVec (Complex.arg ⟨x 0, x 1⟩)) +
        ((-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
            planarTangentVec (Complex.arg ⟨x 0, x 1⟩) - γ.asympField x)‖
      ≤ ‖segmentOuterLengthBilliard d b y - x -
          (-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
            planarTangentVec (Complex.arg ⟨x 0, x 1⟩)‖ +
        ‖(-2 * inner ℝ (d - b) (planarTangentVec (Complex.arg ⟨x 0, x 1⟩))) •
            planarTangentVec (Complex.arg ⟨x 0, x 1⟩) - γ.asympField x‖ := norm_add_le _ _
    _ ≤ 264 * γ.diam ^ 2 / ‖x‖ + (2 * C₂ + 96 * γ.maxRadiusOfCurvature * γ.diam) / ‖x‖ :=
        add_le_add h1 h2
    _ ≤ C_seg / ‖x‖ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hxn.le
        dsimp only [C_seg]
        linarith only [sq_pos_of_pos hD]

/-- Theorem `thm:main1` (`Fourth_v3.tex` lines 414–419): there exist $C > 0$ and $R > 0$ such
that for all $x \in \mathbb{R}^2$ with $\|x\| \ge R$,
$$\|F^2(x) - \Phi_1(x)\| \le \frac{C}{\|x\|},$$
where $F$ is the outer length billiard map on $\gamma$ and $\Phi_1$ is the time-$1$ map of the
asymptotic Hamiltonian vector field $X_\gamma$. -/
theorem norm_outerLengthBilliard_two_sub_asympFlow_one_le :
    ∃ C > 0, ∃ R > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, R ≤ ‖x‖ →
      ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) - γ.asympFlow 1 x‖ ≤ C / ‖x‖ := by
  obtain ⟨C_seg, hC_seg, R_seg, hR_seg, hseg⟩ := γ.norm_segmentBilliard_two_sub_sub_asympField_le
  obtain ⟨C_X, hC_X, heuler⟩ := γ.norm_asympFlow_one_sub_sub_asympField_le
  have hD := γ.diam_pos
  have hC₃ := γ.maxRadiusOfCurvature_pos
  set R := max R_seg (7 * γ.diam + 4 * γ.diam)
  have hR_pos : 0 < R := lt_of_lt_of_le hR_seg (le_max_left _ _)
  set C := C_seg + C_X + 96 * γ.maxRadiusOfCurvature * γ.diam
  refine ⟨C, by positivity, R, hR_pos, fun {x} hx ↦ ?_⟩
  have hx_seg : R_seg ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx_7 : 7 * γ.diam + 4 * γ.diam ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hxn : 0 < ‖x‖ := lt_of_lt_of_le hR_seg hx_seg
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hxn
  have hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
    γ.not_mem_body_of_diam_lt_norm (by linarith)
  have hy_ge : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖ := by
    set d := γ.posTangentPt x
    have hd_norm : ‖d‖ ≤ γ.diam := by
      dsimp only [d]; rw [posTangentPt_def]
      exact γ.mem_body_norm_le_diam
        (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
    have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
    have h2 : dist x d - dist (γ.outerLengthBilliard x) d ≤ (3 / 2 : ℝ) * γ.diam :=
      (abs_le.mp (γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out)).2
    have h3 : dist (γ.outerLengthBilliard x) d ≤ ‖γ.outerLengthBilliard x‖ + ‖d‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    linarith
  have hyn : 0 < ‖γ.outerLengthBilliard x‖ := by linarith
  have hy_half : ‖x‖ / 2 ≤ ‖γ.outerLengthBilliard x‖ := by
    set d := γ.posTangentPt x
    have hd_norm : ‖d‖ ≤ γ.diam := by
      dsimp only [d]; rw [posTangentPt_def]
      exact γ.mem_body_norm_le_diam
        (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
    have h1 : ‖x‖ - ‖d‖ ≤ dist x d := by rw [dist_eq_norm]; exact norm_sub_norm_le x d
    have h2 : dist x d - dist (γ.outerLengthBilliard x) d ≤ (3 / 2 : ℝ) * γ.diam :=
      (abs_le.mp (γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out)).2
    have h3 : dist (γ.outerLengthBilliard x) d ≤ ‖γ.outerLengthBilliard x‖ + ‖d‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    have h4 : (7 / 2 : ℝ) * γ.diam ≤ ‖x‖ / 2 := by linarith
    linarith
  have hzw : ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) -
      segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
        (γ.outerLengthBilliard x)‖ ≤ 96 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ := by
    have h1 := γ.dist_billiard_two_segmentBilliard_two_le hx_out hy_ge
    rw [dist_eq_norm] at h1
    calc ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) -
            segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
              (γ.outerLengthBilliard x)‖
        ≤ (48 * γ.maxRadiusOfCurvature * γ.diam) / ‖γ.outerLengthBilliard x‖ := by
          simpa [div_eq_mul_inv] using h1
      _ ≤ (48 * γ.maxRadiusOfCurvature * γ.diam) / (‖x‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hy_half
      _ = 96 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ := by field_simp [hxn.ne']; ring
  have hsplit : γ.outerLengthBilliard (γ.outerLengthBilliard x) - γ.asympFlow 1 x =
      (γ.outerLengthBilliard (γ.outerLengthBilliard x) -
        segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x)) +
      (segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x) - x - γ.asympField x) -
      (γ.asympFlow 1 x - x - γ.asympField x) := by module
  rw [hsplit]
  have htri : ‖(γ.outerLengthBilliard (γ.outerLengthBilliard x) -
        segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x)) +
      (segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x) - x - γ.asympField x) -
      (γ.asympFlow 1 x - x - γ.asympField x)‖ ≤
      ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) -
        segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x)‖ +
      ‖segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
          (γ.outerLengthBilliard x) - x - γ.asympField x‖ +
      ‖γ.asympFlow 1 x - x - γ.asympField x‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  refine htri.trans ?_
  have hseg_x := hseg hx_seg
  have heul_x := heuler hx_ne
  have hsum : 96 * γ.maxRadiusOfCurvature * γ.diam / ‖x‖ + C_seg / ‖x‖ + C_X / ‖x‖ ≤
      C / ‖x‖ := by
    dsimp only [C]; rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hxn.le; linarith
  linarith

/-- Discrete Euler step approximation $\|F^2(x) - x - X_\gamma(x)\| \le C_6 / \|x\|$ for
sufficiently large $\|x\|$, obtained by combining Theorem `thm:main1` with the time-$1$ Euler
bound for $\Phi_1$ (`Fourth_v3.tex` line 935). -/
theorem norm_outerLengthBilliard_two_sub_sub_asympField_le :
    ∃ C₆ > 0, ∃ R > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, R ≤ ‖x‖ →
      ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) - x - γ.asympField x‖ ≤ C₆ / ‖x‖ := by
  obtain ⟨C, hC, R, hR, hmain⟩ := γ.norm_outerLengthBilliard_two_sub_asympFlow_one_le
  obtain ⟨C_X, hC_X, heuler⟩ := γ.norm_asympFlow_one_sub_sub_asympField_le
  refine ⟨C + C_X, by positivity, R, hR, fun {x} hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := lt_of_lt_of_le hR hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hxn
  have hsplit : γ.outerLengthBilliard (γ.outerLengthBilliard x) - x - γ.asympField x =
      (γ.outerLengthBilliard (γ.outerLengthBilliard x) - γ.asympFlow 1 x) +
      (γ.asympFlow 1 x - x - γ.asympField x) := by module
  rw [hsplit]
  calc ‖(γ.outerLengthBilliard (γ.outerLengthBilliard x) - γ.asympFlow 1 x) +
          (γ.asympFlow 1 x - x - γ.asympField x)‖
      ≤ ‖γ.outerLengthBilliard (γ.outerLengthBilliard x) - γ.asympFlow 1 x‖ +
          ‖γ.asympFlow 1 x - x - γ.asympField x‖ := norm_add_le _ _
    _ ≤ C / ‖x‖ + C_X / ‖x‖ := add_le_add (hmain hx) (heuler hx_ne)
    _ = (C + C_X) / ‖x‖ := by ring

/-! ### Non-Existence of Distant Periodic Orbits (`lm:2pts`, `thm:main2`) -/

/-- Lemma `lm:2pts` (`Fourth_v3.tex` lines 902–922): there exist $m > 0$ and $\eta > 0$ such that
for every $z \neq 0$, $m \le \|X_\gamma(z)\|$, and whenever $p \neq 0$ satisfies
$\|z - p\| < \eta \|z\|$, one has
$$\|X_\gamma(z) - X_\gamma(p)\| < \frac{m}{2}.$$ -/
theorem exists_uniform_asympField_ball :
    ∃ m > 0, ∃ η > 0,
      (∀ {z : EuclideanSpace ℝ (Fin 2)}, z ≠ 0 → m ≤ ‖γ.asympField z‖) ∧
      (∀ {z p : EuclideanSpace ℝ (Fin 2)}, z ≠ 0 → p ≠ 0 → ‖z - p‖ < η * ‖z‖ →
        ‖‖z‖⁻¹ • p‖ ≥ (1 / 2 : ℝ) ∧
        ‖‖z‖⁻¹ • p‖ ≤ (3 / 2 : ℝ) ∧
        ‖γ.asympField z - γ.asympField p‖ < m / 2) := by
  obtain ⟨w_min, hw_min, hbounds⟩ := γ.exists_asympField_norm_bounds
  have hD := γ.diam_pos
  set m := 2 * w_min
  have hm : 0 < m := by positivity
  set η := min (1 / 2 : ℝ) (m / (48 * γ.diam))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨m, hm, η, hη, fun {z} hz ↦ (hbounds hz).1, fun {z p} hz hp hdist ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_m : η ≤ m / (48 * γ.diam) := min_le_right _ _
  have hzp_half : ‖z - p‖ < (1 / 2 : ℝ) * ‖z‖ := by
    calc ‖z - p‖ < η * ‖z‖ := hdist
      _ ≤ (1 / 2 : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hη_half hzn.le
  have hp_norm_lo : (1 / 2 : ℝ) * ‖z‖ ≤ ‖p‖ := by
    have h1 : ‖z‖ - ‖p‖ ≤ ‖z - p‖ := norm_sub_norm_le z p
    linarith
  have hp_norm_hi : ‖p‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
    have h1 : ‖p‖ - ‖z‖ ≤ ‖p - z‖ := norm_sub_norm_le p z
    rw [norm_sub_rev] at h1
    linarith
  have hpu_lo : (1 / 2 : ℝ) ≤ ‖‖z‖⁻¹ • p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_eq_div,
      le_div_iff₀ hzn]
    linarith
  have hpu_hi : ‖‖z‖⁻¹ • p‖ ≤ (3 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_eq_div,
      div_le_iff₀ hzn]
    linarith
  refine ⟨hpu_lo, hpu_hi, ?_⟩
  set uz := ‖z‖⁻¹ • z
  set up := ‖p‖⁻¹ • p
  have huz : ‖uz‖ = 1 := by
    dsimp only [uz]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
      inv_mul_cancel₀ hzn.ne']
  have hup : ‖up‖ = 1 := by
    dsimp only [up]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpn),
      inv_mul_cancel₀ hpn.ne']
  have hXz : γ.asympField z = γ.asympField uz := by
    have h1 : z = ‖z‖ • uz := by
      dsimp only [uz]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    conv_lhs => rw [h1]
    exact γ.asympField_homog_zero hzn uz
  have hXp : γ.asympField p = γ.asympField up := by
    have h1 : p = ‖p‖ • up := by
      dsimp only [up]; rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
    conv_lhs => rw [h1]
    exact γ.asympField_homog_zero hpn up
  have hu_diff : ‖uz - up‖ < 2 * η := by
    have hsplit : uz - up = ‖z‖⁻¹ • (z - p) + (‖z‖⁻¹ - ‖p‖⁻¹) • p := by
      dsimp only [uz, up]; module
    have h1 : ‖‖z‖⁻¹ • (z - p)‖ < η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_eq_div,
        div_lt_iff₀ hzn]
      linarith
    have h2 : ‖(‖z‖⁻¹ - ‖p‖⁻¹) • p‖ ≤ η := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖z‖⁻¹ - ‖p‖⁻¹ = (‖p‖ - ‖z‖) / (‖z‖ * ‖p‖) by field_simp [hzn.ne', hpn.ne'],
        abs_div, abs_of_pos (mul_pos hzn hpn), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hpn.ne']
      have habs : |‖p‖ - ‖z‖| ≤ ‖z - p‖ := by
        rw [abs_le]
        exact ⟨by linarith [norm_sub_norm_le z p],
          by have := norm_sub_norm_le p z; rw [norm_sub_rev] at this; linarith⟩
      calc |‖p‖ - ‖z‖| / ‖z‖ ≤ ‖z - p‖ / ‖z‖ := div_le_div_of_nonneg_right habs hzn.le
        _ ≤ η := (div_le_iff₀ hzn).mpr (by linarith)
    calc ‖uz - up‖ ≤ ‖‖z‖⁻¹ • (z - p)‖ + ‖(‖z‖⁻¹ - ‖p‖⁻¹) • p‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < 2 * η := by linarith
  rw [hXz, hXp]
  calc ‖γ.asympField uz - γ.asympField up‖
      ≤ (12 * γ.diam) * ‖uz - up‖ := γ.asympField_lipschitz_unit huz hup
    _ < (12 * γ.diam) * (2 * η) := mul_lt_mul_of_pos_left hu_diff (by positivity)
    _ ≤ (12 * γ.diam) * (2 * (m / (48 * γ.diam))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_m (by norm_num)) (by positivity)
    _ = m / 2 := by field_simp [hD.ne']; ring

/-- Theorem `thm:main2` (`Fourth_v3.tex` lines 421–424, 924–966): for every $k \ge 1$, there
exists a constant $\rho > 0$ (depending on $k$ and $\gamma$) such that the outer length billiard
map $F$ has no $k$-periodic points outside the closed ball of radius $\rho$. -/
theorem no_periodic_orbit_outside_ball {k : ℕ} (hk : 1 ≤ k) :
    ∃ ρ > 0, ∀ z : EuclideanSpace ℝ (Fin 2), ρ < ‖z‖ →
      γ.outerLengthBilliard^[k] z ≠ z := by
  obtain ⟨C₆, hC₆, R, hR, heuler⟩ := γ.norm_outerLengthBilliard_two_sub_sub_asympField_le
  obtain ⟨m, hm, η, hη, hm_low, h2pts⟩ := γ.exists_uniform_asympField_ball
  have hD := γ.diam_pos
  set km1 : ℝ := ((k - 1 : ℕ) : ℝ)
  set ρ := max (R + 5 * km1 * γ.diam + γ.diam + 1)
    (max (5 * km1 * γ.diam / η + 1) (4 * C₆ / m + 1))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ρ, hρ_pos, fun z hz hper ↦ ?_⟩
  have hz1 : R + 5 * km1 * γ.diam + γ.diam + 1 < ‖z‖ :=
    lt_of_le_of_lt (le_max_left _ _) hz
  have hz2 : 5 * km1 * γ.diam / η + 1 < ‖z‖ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz3 : 4 * C₆ / m + 1 < ‖z‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hzn : 0 < ‖z‖ := lt_trans hρ_pos hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hzn
  let F2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ γ.outerLengthBilliard (γ.outerLengthBilliard w)
  have hF2_per : F2^[k] z = z := by
    have hiter : F2^[k] z = γ.outerLengthBilliard^[2 * k] z := by
      change (γ.outerLengthBilliard^[2])^[k] z = γ.outerLengthBilliard^[2 * k] z
      rw [← Function.iterate_mul, mul_comm]
    rw [hiter, mul_comm, Function.iterate_mul]
    exact (congrArg (γ.outerLengthBilliard^[k]) hper).trans hper
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ F2^[i] z
  have hp_step : ∀ i : ℕ, i < k →
      ‖p i - z‖ ≤ 5 * (i : ℝ) * γ.diam ∧ ‖p (i + 1) - p i‖ ≤ 5 * γ.diam := by
    intro i hi
    induction i with
    | zero =>
      have hp0 : p 0 = z := rfl
      have hp0_out : p 0 ∉ planarSupportBody γ.support γ.isPlanarSupportFun := by
        have hkm1_nn : 0 ≤ 5 * km1 * γ.diam := by positivity
        change z ∉ planarSupportBody γ.support γ.isPlanarSupportFun
        exact γ.not_mem_body_of_diam_lt_norm (by linarith [hz1, hR, hkm1_nn])
      have hstep0 : ‖p 1 - p 0‖ ≤ 5 * γ.diam := by
        have h1 := γ.dist_outerLengthBilliard_two_le hp0_out
        rw [dist_comm, dist_eq_norm] at h1; exact h1
      rw [hp0, sub_self, norm_zero]; exact ⟨by positivity, hstep0⟩
    | succ j ih =>
      obtain ⟨hj_dist, hj_step⟩ := ih (Nat.lt_of_succ_lt hi)
      have hsucc_dist : ‖p (j + 1) - z‖ ≤ 5 * ((j + 1 : ℕ) : ℝ) * γ.diam := by
        calc ‖p (j + 1) - z‖ = ‖(p (j + 1) - p j) + (p j - z)‖ := by congr 1; abel
          _ ≤ ‖p (j + 1) - p j‖ + ‖p j - z‖ := norm_add_le _ _
          _ ≤ 5 * γ.diam + 5 * (j : ℝ) * γ.diam := add_le_add hj_step hj_dist
          _ = 5 * ((j + 1 : ℕ) : ℝ) * γ.diam := by push_cast; ring
      have hjp1_le_km1 : ((j + 1 : ℕ) : ℝ) ≤ km1 := by
        dsimp only [km1]; exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hi)
      have hjp1_norm : R + γ.diam + 1 < ‖p (j + 1)‖ := by
        have h1 : ‖z‖ ≤ ‖p (j + 1)‖ + ‖p (j + 1) - z‖ := by
          calc ‖z‖ = ‖p (j + 1) - (p (j + 1) - z)‖ := by congr 1; abel
            _ ≤ ‖p (j + 1)‖ + ‖p (j + 1) - z‖ := norm_sub_le _ _
        have h2 : 5 * ((j + 1 : ℕ) : ℝ) * γ.diam ≤ 5 * km1 * γ.diam :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjp1_le_km1 (by norm_num)) hD.le
        linarith
      have hjp1_out : p (j + 1) ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
        γ.not_mem_body_of_diam_lt_norm (by linarith)
      have hstep_succ : ‖p (j + 2) - p (j + 1)‖ ≤ 5 * γ.diam := by
        have h1 := γ.dist_outerLengthBilliard_two_le hjp1_out
        rw [dist_comm, dist_eq_norm] at h1
        have hp_succ : p (j + 2) = γ.outerLengthBilliard (γ.outerLengthBilliard (p (j + 1))) :=
          Function.iterate_succ_apply' F2 (j + 1) z
        rw [hp_succ]; exact h1
      exact ⟨hsucc_dist, hstep_succ⟩
  have hp_props : ∀ i ∈ Finset.range k,
      R ≤ ‖p i‖ ∧ p i ≠ 0 ∧ (1 / 2 : ℝ) * ‖z‖ ≤ ‖p i‖ ∧
      ‖γ.asympField z - γ.asympField (p i)‖ < m / 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hi_dist, _⟩ := hp_step i hi
    have hi_le_km1 : (i : ℝ) ≤ km1 := by
      dsimp only [km1]; exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hi)
    have hdist_km1 : ‖z - p i‖ ≤ 5 * km1 * γ.diam := by
      rw [norm_sub_rev]
      calc ‖p i - z‖ ≤ 5 * (i : ℝ) * γ.diam := hi_dist
        _ ≤ 5 * km1 * γ.diam :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi_le_km1 (by norm_num)) hD.le
    have hpi_R : R ≤ ‖p i‖ := by
      have h1 : ‖z‖ ≤ ‖p i‖ + ‖z - p i‖ := by
        calc ‖z‖ = ‖p i + (z - p i)‖ := by congr 1; abel
          _ ≤ ‖p i‖ + ‖z - p i‖ := norm_add_le _ _
      linarith
    have hpi_ne : p i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hpi_R)
    have hzp_lt : ‖z - p i‖ < η * ‖z‖ := by
      have hmul : 5 * km1 * γ.diam < η * ‖z‖ := by
        have h1 := (div_lt_iff₀ hη).mp (by linarith : 5 * km1 * γ.diam / η < ‖z‖)
        linarith
      linarith
    obtain ⟨hpu_lo, _, hX_close⟩ := h2pts hz_ne hpi_ne hzp_lt
    have hpi_half : (1 / 2 : ℝ) * ‖z‖ ≤ ‖p i‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_eq_div] at hpu_lo
      exact (le_div_iff₀ hzn).mp hpu_lo
    exact ⟨hpi_R, hpi_ne, hpi_half, hX_close⟩
  have htel : ∑ i ∈ Finset.range k, (p (i + 1) - p i) = 0 := by
    rw [Finset.sum_range_sub (fun i ↦ p i) k]
    change F2^[k] z - F2^[0] z = 0
    rw [hF2_per, Function.iterate_zero, id_eq, sub_self]
  have hsum_X : ∑ i ∈ Finset.range k, γ.asympField (p i) =
      ∑ i ∈ Finset.range k, (γ.asympField (p i) - (p (i + 1) - p i)) := by
    rw [Finset.sum_sub_distrib, htel, sub_zero]
  have hsum_upper : ‖∑ i ∈ Finset.range k, γ.asympField (p i)‖ ≤
      (k : ℝ) * (2 * C₆ / ‖z‖) := by
    rw [hsum_X]
    calc ‖∑ i ∈ Finset.range k, (γ.asympField (p i) - (p (i + 1) - p i))‖
        ≤ ∑ i ∈ Finset.range k, ‖γ.asympField (p i) - (p (i + 1) - p i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range k, (2 * C₆ / ‖z‖) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hpi_R, hpi_ne, hpi_half, _⟩ := hp_props i hi
          have hpin : 0 < ‖p i‖ := norm_pos_iff.mpr hpi_ne
          have h1 : ‖p (i + 1) - p i - γ.asympField (p i)‖ ≤ C₆ / ‖p i‖ := by
            have hp_succ : p (i + 1) = γ.outerLengthBilliard (γ.outerLengthBilliard (p i)) := by
              change F2^[i + 1] z = F2 (F2^[i] z)
              exact Function.iterate_succ_apply' F2 i z
            rw [hp_succ]; exact heuler hpi_R
          rw [norm_sub_rev]
          calc ‖p (i + 1) - p i - γ.asympField (p i)‖
              ≤ C₆ / ‖p i‖ := h1
            _ ≤ C₆ / ((1 / 2 : ℝ) * ‖z‖) :=
                div_le_div_of_nonneg_left hC₆.le (by positivity) hpi_half
            _ = 2 * C₆ / ‖z‖ := by field_simp [hzn.ne']
      _ = (k : ℝ) * (2 * C₆ / ‖z‖) := by simp
  have hsum_lower : (k : ℝ) * (m / 2) ≤ ‖∑ i ∈ Finset.range k, γ.asympField (p i)‖ := by
    have hsplit : (k : ℝ) • γ.asympField z =
        (∑ i ∈ Finset.range k, γ.asympField (p i)) +
        ∑ i ∈ Finset.range k, (γ.asympField z - γ.asympField (p i)) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i ∈ Finset.range k,
          γ.asympField (p i) + (γ.asympField z - γ.asympField (p i)) = γ.asympField z :=
        fun _ _ ↦ add_sub_cancel _ _
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range,
        Nat.cast_smul_eq_nsmul]
    have h1 : ‖(k : ℝ) • γ.asympField z‖ ≤
        ‖∑ i ∈ Finset.range k, γ.asympField (p i)‖ +
        ‖∑ i ∈ Finset.range k, (γ.asympField z - γ.asympField (p i))‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have h2 : ‖(k : ℝ) • γ.asympField z‖ ≥ (k : ℝ) * m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hm_low hz_ne) (Nat.cast_nonneg k)
    have h3 : ‖∑ i ∈ Finset.range k, (γ.asympField z - γ.asympField (p i))‖ ≤
        (k : ℝ) * (m / 2) := by
      calc ‖∑ i ∈ Finset.range k, (γ.asympField z - γ.asympField (p i))‖
          ≤ ∑ i ∈ Finset.range k, ‖γ.asympField z - γ.asympField (p i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range k, (m / 2) :=
            Finset.sum_le_sum fun i hi ↦ (hp_props i hi).2.2.2.le
        _ = (k : ℝ) * (m / 2) := by simp
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcontra : m / 2 ≤ 2 * C₆ / ‖z‖ := by
    nlinarith
  have hz_le : ‖z‖ ≤ 4 * C₆ / m := by
    rw [le_div_iff₀ hm]
    have h1 := (le_div_iff₀ hzn).mp hcontra
    linarith
  linarith

/-- Corollary of Theorem `thm:main2` phrased using `Function.IsPeriodicPt`. -/
theorem norm_le_of_isPeriodicPt {k : ℕ} (hk : 1 ≤ k) :
    ∃ ρ > 0, ∀ {z : EuclideanSpace ℝ (Fin 2)},
      Function.IsPeriodicPt γ.outerLengthBilliard k z → ‖z‖ ≤ ρ := by
  obtain ⟨ρ, hρ, hmain⟩ := γ.no_periodic_orbit_outside_ball hk
  refine ⟨ρ, hρ, fun {z} hper ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact hmain z hgt hper

end SupportOval

end Papers.arxiv_2510_08370
