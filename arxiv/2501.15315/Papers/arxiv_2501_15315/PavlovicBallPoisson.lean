module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2501_15315.SchwarzInterior

import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Poisson Integral Radial Hölder Estimates on the Euclidean Unit Ball

This module establishes the boundary-extension, one-dimensional harmonic shortcut, spherical
modulus-to-signed Hölder lifting, and Poisson integral radial Hölder estimates needed for
Pavlović's equivalence of Hölder conditions on the Euclidean unit ball `Metric.ball 0 1 ⊆ ℝⁿ`
(`1 ≤ n`).

Specifically, for a real-valued function `U` continuous on `Metric.closedBall 0 1` and harmonic on
`Metric.ball 0 1`, and an exponent `α ∈ (0, 1)`:
* `(B1) → (B2)` and `(B1) → (B3)` follow by radial boundary limit and the reverse triangle
  inequality;
* for `n = 1`, every harmonic function on `ball 0 1` is affine, hence globally `α`-Hölder;
* for `n ≥ 2`, `α`-Hölder continuity of `|U|` on `sphere 0 1` lifts to `α`-Hölder continuity of
  `U` on `sphere 0 1` with constant `2 * C₂`, and Poisson representation yields the radial modulus
  `α`-Hölder estimate `(B2) → (B3)`.

## Main declarations

* `Papers.arxiv_2501_15315.pavlovic_unitBall_boundary_modulus_of_holder`: `(B1) → (B2)` on `ball
  0 1`.
* `Papers.arxiv_2501_15315.pavlovic_unitBall_radial_modulus_of_holder`: `(B1) → (B3)` on `ball 0 1`.
* `Papers.arxiv_2501_15315.holder_ball_fin_one`: every harmonic function on `ball 0 1 ⊆ ℝ¹` is
  `α`-Hölder for `α ∈ (0, 1)`.
* `Papers.arxiv_2501_15315.pavlovic_unitBall_radial_modulus_of_boundary_modulus`: `(B2) → (B3)` on
  `ball 0 1` (`1 ≤ n`, `α ∈ (0, 1)`).

## Source correspondence

* Section 1 of `arXiv:2501.15315v1`: boundary and Poisson-integral directions of Pavlović's
  unit-ball proposition (`(B1) → (B2)`, `(B1) → (B3)`, and `(B2) → (B3)`).
-/

public section

noncomputable section

open ContDiff Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Interior Hölder continuity extends to the closed unit ball -/

private theorem abs_sub_le_closedBall_of_ball {n : ℕ} {α C₁ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    |U x - U y| ≤ C₁ * ‖x - y‖ ^ α := by
  have hmem : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closedBall 0 1 →
      ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t • z ∈ ball 0 1 := fun {z} hz {t} ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le (mem_closedBall_zero_iff.mp hz)).trans_lt ht.2
  have htend_pt : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closedBall 0 1 →
      Tendsto (fun t : ℝ ↦ U (t • z)) (𝓝[<] 1) (𝓝 (U z)) := fun {z} hz ↦ by
    have hc : Continuous (fun t : ℝ ↦ t • z) := by fun_prop
    have ht : Tendsto (fun t : ℝ ↦ t • z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      simpa only [one_smul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,
      Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht' ↦
        ball_subset_closedBall (hmem hz ht')⟩)
  have htend_lhs : Tendsto (fun t : ℝ ↦ |U (t • x) - U (t • y)|) (𝓝[<] 1)
      (𝓝 |U x - U y|) := ((htend_pt hx).sub (htend_pt hy)).abs
  have htend_rhs : Tendsto (fun t : ℝ ↦ C₁ * ‖t • x - t • y‖ ^ α) (𝓝[<] 1)
      (𝓝 (C₁ * ‖x - y‖ ^ α)) := by
    rcases eq_or_ne x y with rfl | hne
    · simp only [sub_self, norm_zero]; exact tendsto_const_nhds
    · have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
      have hc : ContinuousAt (fun t : ℝ ↦ C₁ * ‖t • x - t • y‖ ^ α) 1 := by
        refine continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inl (by simp [hd_pos.ne'])))
        exact ((continuousAt_id.smul continuousAt_const).sub
          (continuousAt_id.smul continuousAt_const)).norm
      simpa only [one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact hB1 (t • x) (hmem hx ht) (t • y) (hmem hy ht)

/-- **Interior Hölder continuity implies boundary modulus Hölder continuity on the unit ball**:
if `U` is continuous on `closedBall 0 1` in `ℝⁿ` and `α`-Hölder on `ball 0 1`, then `|U|` is
`α`-Hölder on `sphere 0 1`. -/
theorem pavlovic_unitBall_boundary_modulus_of_holder {n : ℕ} {α : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB1 : ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) :
    ∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α := by
  obtain ⟨C₁, hC₁⟩ := hB1
  refine ⟨C₁, fun ζ hζ η hη ↦ (abs_abs_sub_abs_le _ _).trans ?_⟩
  exact abs_sub_le_closedBall_of_ball hcont hC₁
    (sphere_subset_closedBall hζ) (sphere_subset_closedBall hη)

/-- **Interior Hölder continuity implies radial modulus Hölder continuity on the unit ball**:
if `U` is continuous on `closedBall 0 1` in `ℝⁿ` and `α`-Hölder on `ball 0 1`, then `|U|`
satisfies the radial `α`-Hölder condition along every radius of `ball 0 1`. -/
theorem pavlovic_unitBall_radial_modulus_of_holder {n : ℕ} {α : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB1 : ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) :
    ∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α := by
  obtain ⟨C₁, hC₁⟩ := hB1
  refine ⟨C₁, fun r hr ζ hζ ↦ ?_⟩
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hrζ : r • ζ ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  have hsub_norm : ‖ζ - r • ζ‖ = 1 - r := by
    rw [show ζ - r • ζ = (1 - r) • ζ by rw [sub_smul, one_smul], norm_smul, hζ_norm, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simpa only [hsub_norm] using
    abs_sub_le_closedBall_of_ball hcont hC₁ (sphere_subset_closedBall hζ) hrζ

/-! ### Dimension `n = 1` harmonic shortcut -/

/-- Every real-valued harmonic function on the one-dimensional unit ball `ball 0 1 ⊆ ℝ¹` has
constant derivative and is therefore globally `α`-Hölder on `ball 0 1` for every `α ∈ (0, 1)`. -/
theorem holder_ball_fin_one {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1)) :
    ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α := by
  set b := EuclideanSpace.basisFun (Fin 1) ℝ
  let e₀ : EuclideanSpace ℝ (Fin 1) := b 0
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ fderiv ℝ U z e₀
  have hw_harm : HarmonicOnNhd w (ball 0 1) := hU.fderiv_apply e₀
  have hw_diff : DifferentiableOn ℝ w (ball 0 1) := hw_harm.contDiffOn.differentiableOn (by simp)
  have hw_fderiv_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, fderiv ℝ w z = 0 := by
    intro z hz
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ U) z :=
      ((hU z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlap0 : Laplacian.laplacian U z = 0 := (hU z hz).2.self_of_nhds
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff, Fin.sum_univ_one] at hlap0
    ext v
    have hv_eq : v = ⟪e₀, v⟫ • e₀ := by conv_lhs => rw [← b.sum_repr' v, Fin.sum_univ_one]
    rw [hv_eq, map_smul, show fderiv ℝ w z e₀ = 0 from hlap0, smul_zero, zero_apply]
  have hw_const : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, w z = w 0 := fun z hz ↦
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).is_const_of_fderivWithin_eq_zero hw_diff
      (fun y hy ↦ by rw [fderivWithin_of_isOpen isOpen_ball hy]; exact hw_fderiv_zero y hy)
      hz (mem_ball_self one_pos)
  have hgrad_le : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖fderiv ℝ U z‖ ≤ |w 0| := by
    intro z hz
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    have hg : ‖gradient U z‖ ^ 2 = (w z) ^ 2 := by
      rw [← b.sum_sq_inner_left (gradient U z), Fin.sum_univ_one]
      have h1 : ⟪gradient U z, e₀⟫ = w z := inner_gradient_left
      rw [show b 0 = e₀ from rfl, h1]
    rw [hw_const z hz, ← sq_abs (w 0)] at hg
    exact ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hg).le
  have hdiff_U : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, DifferentiableAt ℝ U z :=
    fun z hz ↦ (hU z hz).1.differentiableAt (by norm_num)
  refine ⟨|w 0| * (2 : ℝ) ^ (1 - α), fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hα.1.ne']
  have hlip : |U x - U y| ≤ |w 0| * ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using
      (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).norm_image_sub_le_of_norm_fderiv_le
        hdiff_U hgrad_le hy hx
  set d := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  have hd_lt2 : d < 2 :=
    (norm_sub_le x y).trans_lt (by linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy])
  have hd_pow : d = d ^ (1 - α) * d ^ α := by
    rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
  have hd_le : d ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
    Real.rpow_le_rpow hd_pos.le hd_lt2.le (sub_nonneg.mpr hα.2.le)
  calc
    |U x - U y| ≤ |w 0| * d := hlip
    _ = |w 0| * (d ^ (1 - α) * d ^ α) := congrArg (|w 0| * ·) hd_pow
    _ = |w 0| * d ^ (1 - α) * d ^ α := (mul_assoc _ _ _).symm
    _ ≤ |w 0| * (2 : ℝ) ^ (1 - α) * d ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (abs_nonneg _))
        (Real.rpow_nonneg hd_pos.le α)

private theorem abs_sub_eq_abs_abs_sub_abs_of_mul_nonneg {a b : ℝ} (hab : 0 ≤ a * b) :
    |a - b| = |(|a| - |b|)| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, sub_sq, sub_sq,
    sq_abs, sq_abs, mul_assoc 2 |a| |b|, ← abs_mul, abs_of_nonneg hab, ← mul_assoc]

private theorem exists_zero_on_Icc_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmul : f a * f b < 0) :
    ∃ c ∈ Icc a b, f c = 0 := by
  rcases le_total (f a) (f b) with hle | hge
  · exact intermediate_value_Icc hab hf ⟨by nlinarith, by nlinarith⟩
  · exact intermediate_value_Icc' hab hf ⟨by nlinarith, by nlinarith⟩

private theorem norm_sub_normalize_chord_le {n : ℕ}
    {ζ η : EuclideanSpace ℝ (Fin n)} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (hsum : ζ + η ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let v := (1 - t) • ζ + t • η
    v ≠ 0 ∧ ‖ζ - ‖v‖⁻¹ • v‖ ≤ ‖ζ - η‖ := by
  intro v
  set c := ⟪ζ, η⟫
  have hc_le1 : c ≤ 1 := by simpa [c, hζ, hη] using real_inner_le_norm ζ η
  have hsum_sq : ‖ζ + η‖ ^ 2 = 2 * (1 + c) := by rw [norm_add_sq_real, hζ, hη]; dsimp [c]; ring
  have hc_gt_neg1 : -1 < c := by
    have hpos : 0 < ‖ζ + η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
    linarith
  have hv_sq : ‖v‖ ^ 2 = (1 - t) ^ 2 + 2 * (1 - t) * t * c + t ^ 2 := by
    dsimp [v]
    rw [norm_add_sq_real, norm_smul, norm_smul, hζ, hη, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]; dsimp [c]; ring
  have hv_pos : 0 < ‖v‖ := by
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by
      rw [hv_sq]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hprod : 0 ≤ (1 - t) * t := mul_nonneg h1t ht.1
      have hdiff_sq : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg (1 - 2 * t)
      by_cases hpt : (1 - t) * t = 0
      · rcases mul_eq_zero.mp hpt with h1 | h2
        · have ht1 : t = 1 := by linarith
          subst ht1; norm_num
        · subst h2; norm_num
      · have hpt_pos : 0 < (1 - t) * t := lt_of_le_of_ne hprod (Ne.symm hpt)
        nlinarith
    exact (sq_lt_sq₀ le_rfl (norm_nonneg v)).mp (by simpa using hv_sq_pos)
  refine ⟨norm_pos_iff.mp hv_pos, ?_⟩
  have hγ_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hinner_ζv : ⟪ζ, v⟫ = 1 - t + t * c := by
    dsimp [v, c]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hζ]; ring
  have hineq_inner : c * ‖v‖ ≤ 1 - t + t * c := by
    rcases le_or_gt 0 c with hc0 | hc_neg
    · have hv_le1 : ‖v‖ ≤ 1 := by
        have hsq1 : ‖v‖ ^ 2 ≤ 1 ^ 2 := by
          rw [hv_sq]
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have hprod : 0 ≤ 2 * (1 - t) * t := mul_nonneg (mul_nonneg zero_le_two h1t) ht.1
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq1
      have h1 : c * ‖v‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hv_le1 hc0
      have h2 : 0 ≤ (1 - t) * (1 - c) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hc_le1)
      linarith
    · rcases le_or_gt 0 (1 - t + t * c) with hnum_nn | hnum_neg
      · exact (mul_nonpos_of_nonpos_of_nonneg hc_neg.le hv_pos.le).trans hnum_nn
      · have hpoly : (c * ‖v‖) ^ 2 - (1 - t + t * c) ^ 2 =
            (1 - c ^ 2) * (1 - t) * (-2 * t * c - (1 - t)) := by rw [mul_pow, hv_sq]; ring
        have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h3 : 0 ≤ -2 * t * c - (1 - t) := by nlinarith [ht.1]
        have hsq_ge : (1 - t + t * c) ^ 2 ≤ (c * ‖v‖) ^ 2 := by
          have := mul_nonneg (mul_nonneg h1c2 h1t) h3; linarith
        have habs_le : |1 - t + t * c| ≤ |c * ‖v‖| := sq_le_sq.mp hsq_ge
        rw [abs_of_neg hnum_neg, abs_of_neg (mul_neg_of_neg_of_pos hc_neg hv_pos)] at habs_le
        linarith
  have hinner_γ : c ≤ ⟪ζ, ‖v‖⁻¹ • v⟫ := by
    rw [inner_smul_right, hinner_ζv]; exact (le_inv_mul_iff₀ hv_pos).mpr (by linarith)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    hζ, hγ_norm, hη]
  dsimp [c] at hinner_γ; linarith

private theorem abs_sphere_sub_le_two_mul_of_modulus {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {C₂ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (sphere 0 1))
    (hB2 : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α)
    {ζ η : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ sphere 0 1) (hη : η ∈ sphere 0 1) :
    |U ζ - U η| ≤ 2 * C₂ * ‖ζ - η‖ ^ α := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hC₂ : 0 ≤ C₂ := by
    have hneg : -ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact hζ_norm
    have h2norm : ‖ζ - -ζ‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ ζ, norm_smul, hζ_norm, Real.norm_of_nonneg zero_le_two,
        mul_one]
    have hb := hB2 ζ hζ (-ζ) hneg; rw [h2norm] at hb
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) (Real.rpow_pos_of_pos two_pos α)
  rcases le_or_gt 0 (U ζ * U η) with hsame | hopp
  · calc
      |U ζ - U η| = |(|U ζ| - |U η|)| := abs_sub_eq_abs_abs_sub_abs_of_mul_nonneg hsame
      _ ≤ C₂ * ‖ζ - η‖ ^ α := hB2 ζ hζ η hη
      _ ≤ 2 * C₂ * ‖ζ - η‖ ^ α := by nlinarith [Real.rpow_nonneg (norm_nonneg (ζ - η)) α]
  · have hbound_zero : ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ sphere 0 1 → U ξ = 0 →
        ‖ζ - ξ‖ ≤ ‖ζ - η‖ → ‖ξ - η‖ ≤ ‖ζ - η‖ → |U ζ - U η| ≤ 2 * C₂ * ‖ζ - η‖ ^ α :=
      fun {ξ} hξ h0 hd1 hd2 ↦ by
        have h1 : |U ζ| ≤ C₂ * ‖ζ - η‖ ^ α :=
          (show |U ζ| = |(|U ζ| - |U ξ|)| by simp [h0]).le.trans ((hB2 ζ hζ ξ hξ).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd1 hα.le) hC₂))
        have h2 : |U η| ≤ C₂ * ‖ζ - η‖ ^ α :=
          (show |U η| = |(|U ξ| - |U η|)| by simp [h0]).le.trans ((hB2 ξ hξ η hη).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd2 hα.le) hC₂))
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    rcases ne_or_eq (ζ + η) 0 with hsum_ne | hsum_eq
    · let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • ζ + t • η
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ‖v t‖⁻¹ • v t
      have hv_ne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 :=
        fun t ht ↦ (norm_sub_normalize_chord_le hζ_norm hη_norm hsum_ne ht).1
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro t ht
        have hvp : 0 < ‖v t‖ := norm_pos_iff.mpr (hv_ne t ht)
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
          inv_mul_cancel₀ hvp.ne']
      have hv_cont : Continuous v := by fun_prop
      have hγ_cont : ContinuousOn γ (Icc 0 1) :=
        ((hv_cont.norm.continuousOn.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hv_ne t ht)).smul
          hv_cont.continuousOn)
      obtain ⟨t, ht, hzero⟩ := exists_zero_on_Icc_of_mul_neg zero_le_one
        (hcont.comp hγ_cont hγ_mem) (by simpa [γ, v, hζ_norm, hη_norm] using hopp)
      have hd2 : ‖γ t - η‖ ≤ ‖ζ - η‖ := by
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
        have hv_swap : (1 - (1 - t)) • η + (1 - t) • ζ = v t := by
          dsimp [v]; rw [sub_sub_cancel, add_comm]
        have hswap := (norm_sub_normalize_chord_le hη_norm hζ_norm (by rwa [add_comm]) ht').2
        rw [hv_swap] at hswap; rwa [norm_sub_rev (γ t) η, norm_sub_rev ζ η]
      exact hbound_zero (hγ_mem t ht) hzero
        (norm_sub_normalize_chord_le hζ_norm hη_norm hsum_ne ht).2 hd2
    · have hη_eq : η = -ζ := eq_neg_of_add_eq_zero_right hsum_eq
      have hdist_2 : ‖ζ - η‖ = 2 := by
        rw [hη_eq, sub_neg_eq_add, ← two_smul ℝ ζ, norm_smul, hζ_norm,
          Real.norm_of_nonneg zero_le_two, mul_one]
      let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
      let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
      let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        Submodule.reflection (ℝ ∙ (e₀ - ζ))ᗮ
      have hR_e₀ : R e₀ = ζ := Submodule.reflection_sub (by simp [e₀, hζ_norm])
      let μ : EuclideanSpace ℝ (Fin n) := R e₁
      have hμ_norm : ‖μ‖ = 1 := by simp [μ, e₁]
      have hζμ_orth : ⟪ζ, μ⟫ = 0 := by
        rw [← hR_e₀, LinearIsometryEquiv.inner_map_map]
        simp [e₀, e₁, EuclideanSpace.inner_single_left, h01]
      let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t ↦ Real.cos (Real.pi * t) • ζ + Real.sin (Real.pi * t) • μ
      have hγ_mem : ∀ t : ℝ, γ t ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦ by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]; dsimp [γ]
        rw [norm_add_sq_real, norm_smul, norm_smul, hζ_norm, hμ_norm, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          hζμ_orth, mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq, one_pow]
      have hγ_cont : Continuous γ := by fun_prop
      obtain ⟨t, _, hzero⟩ := exists_zero_on_Icc_of_mul_neg zero_le_one
        (hcont.comp hγ_cont.continuousOn fun s _ ↦ hγ_mem s) (by simpa [γ, hη_eq] using hopp)
      have hξ_norm : ‖γ t‖ = 1 := mem_sphere_zero_iff_norm.mp (hγ_mem t)
      exact hbound_zero (hγ_mem t) hzero
        (by rw [hdist_2]; exact (norm_sub_le ζ (γ t)).trans (by linarith))
        (by rw [hdist_2]; exact (norm_sub_le (γ t) η).trans (by linarith))

/-! ### Poisson integral radial Hölder bound (`(B2) → (B3)` for `n ≥ 2`) -/

private theorem centered_betaMeasure_density_ball {n : ℕ} (hn : 2 ≤ n) :
    let a : ℝ := ((n : ℝ) - 1) / 2
    let ρ : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator fun z ↦ (1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a
    0 < a ∧ Measurable ρ ∧ (0 ≤ᵐ[volume] ρ) ∧ (betaMeasure a a).map (fun x ↦ -1 + 2 * x) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
  intro a ρ; have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hmeas : Measurable ρ :=
    (((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).div_const _).indicator
      measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun z ↦ by
    dsimp [ρ]; by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz]
      exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)
        (beta_pos (by norm_num) ha).le
    · rw [indicator_of_notMem hz]
  refine ⟨ha, hmeas, hnn, ?_⟩
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity]
  congr 1; funext z; by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [ρ, hz]

private theorem integrableOn_one_sub_sq_rpow_Ioo {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨ha, hmeas, hnn, hν⟩ := centered_betaMeasure_density_ball hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hint := TauCeti.Probability.integrable_of_eq_withDensity hν hmeas.aemeasurable hnn
  rw [integrable_indicator_iff measurableSet_Ioo] at hint
  have hmul : Integrable (fun z : ℝ ↦ (1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a * beta (1 / 2) a)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := hint.mul_const (beta (1 / 2) a)
  refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun z _ ↦ ?_)
  dsimp only; rw [div_mul_cancel₀ _ (beta_pos (by norm_num) ha).ne',
    show a - 1 = (n : ℝ) / 2 - 3 / 2 by dsimp [a]; ring]

private theorem integral_uniformSphereMeasure_first_coord {n : ℕ} (hn : 2 ≤ n)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-1 : ℝ) 1)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h (u.1 ⟨0, by omega⟩)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (1 / beta (1 / 2) (((n : ℝ) - 1) / 2)) *
        ∫ t in Ioo (-1 : ℝ) 1, h t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨_, hρ_meas, hρ_nn, hdens⟩ := centered_betaMeasure_density_ball hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  let h_ext : ℝ → ℝ := fun t ↦ h (max (-1) (min 1 t))
  have hh_ext_cont : Continuous h_ext :=
    hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hlhs : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h (u.1 i₀)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h_ext (u.1 i₀)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      have hmem : u.1 i₀ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le u.1 i₀).trans_eq (norm_eq_of_mem_sphere u)
      simp [h_ext, min_eq_right hmem.2, max_eq_right hmem.1])
  rw [hlhs, ← integral_map (by fun_prop) hh_ext_cont.aestronglyMeasurable,
    TauCeti.Probability.map_eval_uniformSphereMeasure i₀, Fintype.card_fin]
  change (∫ z, h_ext z ∂(betaMeasure a a).map (fun x ↦ -1 + 2 * x)) = _
  rw [hdens, TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
  have hind : (fun z : ℝ ↦ ((Ioo (-1 : ℝ) 1).indicator
      (fun w ↦ (1 - w ^ 2) ^ (a - 1) / beta (1 / 2) a) z) • h_ext z) =
      (Ioo (-1 : ℝ) 1).indicator fun t ↦
        (1 / beta (1 / 2) a) * (h t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)) := by
    funext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [indicator_of_mem ht, smul_eq_mul, h_ext, min_eq_right ht.2.le,
        max_eq_right ht.1.le, show a - 1 = (n : ℝ) / 2 - 3 / 2 by dsimp [a]; ring]; ring
    · simp [ht]
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]

private theorem poisson_zonal_holder_integral_bound {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ r ∈ Ico (1 / 2 : ℝ) 1,
      (∫ t in Ioo (-1 : ℝ) 1,
        ((1 - r ^ 2) / ((1 - r) ^ 2 + 2 * r * (1 - t)) ^ ((n : ℝ) / 2)) *
          (2 * (1 - t)) ^ (α / 2) * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)) ≤
        K₀ * (1 - r) ^ α := by
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hα_pos : 0 < α := hα.1
  have hα2_nn : 0 ≤ α / 2 := by linarith
  set p : ℝ := (n : ℝ) / 2 - 3 / 2
  set A₁ : ℝ := ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ p
  have hA₁_nn : 0 ≤ A₁ := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) p
  set M_p : ℝ := max 1 ((2 : ℝ) ^ p)
  have hMp_pos : 0 < M_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1t_bound : ∀ t ∈ Ioo (0 : ℝ) 1, (1 + t) ^ p ≤ M_p := fun t ht ↦ by
    rcases le_or_gt 0 p with hp0 | hp_neg
    · exact (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hp0).trans
        (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_nonpos one_pos (by linarith [ht.1]) hp_neg.le).trans_eq
        (Real.one_rpow p)).trans (le_max_left _ _)
  set q₁ : ℝ := ((n : ℝ) - 3 + α) / 2
  have hq₁_pos : 0 < q₁ + 1 := by dsimp [q₁]; linarith
  set q₂ : ℝ := (α - 3) / 2
  have hq₂_neg : q₂ + 1 < 0 := by dsimp [q₂]; linarith [hα.2]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  set K₀ : ℝ := 2 * (4 : ℝ) ^ (α / 2) * A₁ +
    2 * (2 : ℝ) ^ (α / 2) * M_p * (1 / (q₁ + 1) + 2 / (1 - α))
  refine ⟨K₀, by positivity, fun r hr ↦ ?_⟩
  set δ : ℝ := 1 - r
  have hδ_pos : 0 < δ := sub_pos.mpr hr.2
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [hr.1]
  have h1r2_le : 1 - r ^ 2 ≤ 2 * δ := by dsimp [δ]; nlinarith [hr.2]
  have hδ_mul : δ * δ ^ (α - 1) = δ ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hδ_pos.ne', sub_add_cancel]
  let F : ℝ → ℝ := fun t ↦
    ((1 - r ^ 2) / (δ ^ 2 + 2 * r * (1 - t)) ^ ((n : ℝ) / 2)) *
      (2 * (1 - t)) ^ (α / 2) * (1 - t ^ 2) ^ p
  have hden_pos : ∀ t ≤ (1 : ℝ), 0 < δ ^ 2 + 2 * r * (1 - t) := fun t ht ↦ by
    have : 0 ≤ 2 * r * (1 - t) := mul_nonneg (by linarith [hr.1]) (sub_nonneg.mpr ht)
    positivity
  have hF_int : IntegrableOn F (Ioo (-1 : ℝ) 1) := by
    set B_r : ℝ := ((1 - r ^ 2) / (δ ^ 2) ^ ((n : ℝ) / 2)) * (4 : ℝ) ^ (α / 2)
    refine ((integrableOn_one_sub_sq_rpow_Ioo hn).const_mul B_r).mono' ?_ ?_
    · exact ((((measurable_const.div ((by fun_prop : Measurable _).pow_const _)).mul
        ((by fun_prop : Measurable _).pow_const _)).mul
        ((by fun_prop : Measurable _).pow_const _)) : Measurable F).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hd_ge : δ ^ 2 ≤ δ ^ 2 + 2 * r * (1 - t) := by
        have : 0 ≤ 2 * r * (1 - t) := mul_nonneg (by linarith [hr.1]) (by linarith [ht.2])
        linarith
      have hF_nn : 0 ≤ F t := mul_nonneg (mul_nonneg (div_nonneg (by nlinarith [hr.1, hr.2])
        (Real.rpow_nonneg (hden_pos t ht.2.le).le _))
        (Real.rpow_nonneg (by linarith [ht.2]) _)) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      rw [Real.norm_of_nonneg hF_nn]; dsimp [F, B_r]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_
        (Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) hα2_nn)
        (Real.rpow_nonneg (by linarith [ht.2]) _)
        (div_nonneg (by nlinarith [hr.1, hr.2]) (Real.rpow_nonneg (sq_nonneg δ) _)))
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      exact div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2])
        (Real.rpow_pos_of_pos (sq_pos_of_pos hδ_pos) _)
        (Real.rpow_le_rpow (sq_nonneg δ) hd_ge (by positivity))
  have hsplit_main : ∫ t in Ioo (-1 : ℝ) 1, F t =
      (∫ t in Ioo (-1 : ℝ) 0, F t) + ∫ t in Ioo (0 : ℝ) 1, F t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
          (hF_int.mono_set (Ioo_subset_Ioo le_rfl zero_le_one)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
          (hF_int.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hI_neg : ∫ t in Ioo (-1 : ℝ) 0, F t ≤ (2 * (4 : ℝ) ^ (α / 2) * A₁) * δ ^ α := by
    have hpt : ∀ t ∈ Ioo (-1 : ℝ) 0,
        F t ≤ (2 * (4 : ℝ) ^ (α / 2) * δ) * (1 - t ^ 2) ^ p := fun t ht ↦ by
      have hden_rpow : 1 ≤ (δ ^ 2 + 2 * r * (1 - t)) ^ ((n : ℝ) / 2) :=
        Real.one_le_rpow (by nlinarith [hr.1, ht.2, sq_nonneg δ]) (by positivity)
      have hdiv_le : (1 - r ^ 2) / (δ ^ 2 + 2 * r * (1 - t)) ^ ((n : ℝ) / 2) ≤ 2 * δ :=
        (div_le_self (by nlinarith [hr.1, hr.2]) hden_rpow).trans h1r2_le
      have h2t_le : (2 * (1 - t)) ^ (α / 2) ≤ (4 : ℝ) ^ (α / 2) :=
        Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) hα2_nn
      dsimp [F]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) p)
      exact (mul_le_mul hdiv_le h2t_le (Real.rpow_nonneg (by linarith [ht.2]) _)
        (by positivity)).trans_eq (by ring)
    have hint_w : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ p) (Ioo (-1 : ℝ) 0) :=
      (integrableOn_one_sub_sq_rpow_Ioo hn).mono_set (Ioo_subset_Ioo le_rfl zero_le_one)
    have h1 := setIntegral_mono_on (hF_int.mono_set (Ioo_subset_Ioo le_rfl zero_le_one))
      (hint_w.const_mul _) measurableSet_Ioo hpt
    rw [integral_const_mul] at h1
    have hw_le_A₁ : (∫ t in Ioo (-1 : ℝ) 0, (1 - t ^ 2) ^ p) ≤ A₁ :=
      setIntegral_mono_set (integrableOn_one_sub_sq_rpow_Ioo hn)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) p)
        (Eventually.of_forall (Ioo_subset_Ioo le_rfl zero_le_one))
    have hδ_le_rpow : δ ≤ δ ^ α := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le hα.2.le
    calc
      (∫ t in Ioo (-1 : ℝ) 0, F t) ≤ (2 * (4 : ℝ) ^ (α / 2) * δ) * A₁ :=
        h1.trans (mul_le_mul_of_nonneg_left hw_le_A₁ (by positivity))
      _ = (2 * (4 : ℝ) ^ (α / 2) * A₁) * δ := by ring
      _ ≤ (2 * (4 : ℝ) ^ (α / 2) * A₁) * δ ^ α :=
        mul_le_mul_of_nonneg_left hδ_le_rpow (by positivity)
  let G : ℝ → ℝ := fun s ↦
    (2 * (2 : ℝ) ^ (α / 2) * M_p * δ) * (s ^ q₁ / (δ ^ 2 + s) ^ ((n : ℝ) / 2))
  have hFG_sub : ∀ t ∈ Ioo (0 : ℝ) 1, F t ≤ G (1 - t) := fun t ht ↦ by
    set s : ℝ := 1 - t
    have hs_pos : 0 < s := sub_pos.mpr ht.2
    have hden_sp : 0 < δ ^ 2 + s := by positivity
    have hdiv_le : (1 - r ^ 2) / (δ ^ 2 + 2 * r * s) ^ ((n : ℝ) / 2) ≤
        2 * δ / (δ ^ 2 + s) ^ ((n : ℝ) / 2) :=
      div_le_div₀ (by positivity) h1r2_le (Real.rpow_pos_of_pos hden_sp _)
        (Real.rpow_le_rpow hden_sp.le (by nlinarith [hr.1]) (by positivity))
    have h1t2 : (1 - t ^ 2) ^ p = s ^ p * (1 + t) ^ p := by
      rw [show 1 - t ^ 2 = s * (1 + t) by dsimp [s]; ring,
        Real.mul_rpow hs_pos.le (by linarith [ht.1])]
    have h2s : (2 * s) ^ (α / 2) = (2 : ℝ) ^ (α / 2) * s ^ (α / 2) :=
      Real.mul_rpow zero_le_two hs_pos.le
    have hsq1 : s ^ (α / 2) * s ^ p = s ^ q₁ := by
      rw [← Real.rpow_add hs_pos]; congr 1; dsimp [q₁, p]; ring
    have hs_p_nn : 0 ≤ s ^ p := Real.rpow_nonneg hs_pos.le p
    have hs_a_nn : 0 ≤ (2 : ℝ) ^ (α / 2) * s ^ (α / 2) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hs_pos.le _)
    dsimp only [F, G]
    rw [show 1 - t = s from rfl, h1t2, h2s]
    calc
      (1 - r ^ 2) / (δ ^ 2 + 2 * r * s) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ (α / 2) * s ^ (α / 2)) *
          (s ^ p * (1 + t) ^ p)
        ≤ (2 * δ / (δ ^ 2 + s) ^ ((n : ℝ) / 2)) * ((2 : ℝ) ^ (α / 2) * s ^ (α / 2)) *
            (s ^ p * M_p) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le hs_a_nn)
            (mul_le_mul_of_nonneg_left (h1t_bound t ht) hs_p_nn)
            (mul_nonneg hs_p_nn (Real.rpow_nonneg (by linarith [ht.1]) p))
            (mul_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg hden_sp.le _)) hs_a_nn)
      _ = (2 * (2 : ℝ) ^ (α / 2) * M_p * δ) *
            ((s ^ (α / 2) * s ^ p) / (δ ^ 2 + s) ^ ((n : ℝ) / 2)) := by ring
      _ = (2 * (2 : ℝ) ^ (α / 2) * M_p * δ) * (s ^ q₁ / (δ ^ 2 + s) ^ ((n : ℝ) / 2)) := by
          rw [hsq1]
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hδ2_lt1 : δ ^ 2 < 1 := by nlinarith
  have hG_int_01 : IntegrableOn G (Ioo (0 : ℝ) 1) := by
    set C_G : ℝ := (2 * (2 : ℝ) ^ (α / 2) * M_p * δ) / (δ ^ 2) ^ ((n : ℝ) / 2)
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ q₁) (Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hq₁_pos]))
    refine (hrpow_int.const_mul C_G).mono' ?_ ?_
    · exact (measurable_const.mul ((measurable_id.pow_const _).div
        ((measurable_const.add measurable_id).pow_const _)) : Measurable G).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      have hd_sp : 0 < δ ^ 2 + s := add_pos hδ2_pos hs.1
      have hG_nn : 0 ≤ G s := mul_nonneg (by positivity)
        (div_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hd_sp.le _))
      rw [Real.norm_of_nonneg hG_nn]; dsimp [G, C_G]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.1.le _)
        (Real.rpow_pos_of_pos hδ2_pos _)
        (Real.rpow_le_rpow hδ2_pos.le (by linarith [hs.1]) (by positivity))
  have hG_comp_int : IntegrableOn (fun t : ℝ ↦ G (1 - t)) (Ioo (0 : ℝ) 1) := by
    have hint_G_iv : IntervalIntegrable G volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hG_int_01
    have hint_sub : IntervalIntegrable (fun t : ℝ ↦ G (1 - t)) volume 0 1 := by
      simpa only [sub_zero, sub_self] using hint_G_iv.symm.comp_sub_left 1
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_sub
  have hI_pos_le_G : (∫ t in Ioo (0 : ℝ) 1, F t) ≤ ∫ s in Ioo (0 : ℝ) 1, G s := by
    refine (setIntegral_mono_on (hF_int.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
      hG_comp_int measurableSet_Ioo hFG_sub).trans_eq ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left G 1, sub_zero, sub_self]
  have hG_split : ∫ s in Ioo (0 : ℝ) 1, G s =
      (∫ s in Ioo (0 : ℝ) (δ ^ 2), G s) + ∫ s in Ioo (δ ^ 2) 1, G s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ2_pos.le).mpr
          (hG_int_01.mono_set (Ioo_subset_Ioo le_rfl hδ2_lt1.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ2_lt1.le).mpr
          (hG_int_01.mono_set (Ioo_subset_Ioo hδ2_pos.le le_rfl))),
      intervalIntegral.integral_of_le hδ2_pos.le,
      intervalIntegral.integral_of_le hδ2_lt1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hG_near : (∫ s in Ioo (0 : ℝ) (δ ^ 2), G s) ≤
      (2 * (2 : ℝ) ^ (α / 2) * M_p * (1 / (q₁ + 1))) * δ ^ α := by
    set C_n : ℝ := (2 * (2 : ℝ) ^ (α / 2) * M_p * δ) / δ ^ (n : ℝ)
    have hδ2_rpow : (δ ^ 2) ^ ((n : ℝ) / 2) = δ ^ (n : ℝ) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat]; congr 1; ring
    have hpt : ∀ s ∈ Ioo (0 : ℝ) (δ ^ 2), G s ≤ C_n * s ^ q₁ := fun s hs ↦ by
      dsimp [G, C_n]; rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hδ2_rpow]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.1.le _)
        (Real.rpow_pos_of_pos hδ2_pos _)
        (Real.rpow_le_rpow hδ2_pos.le (by linarith [hs.1]) (by positivity))
    have hint_q₁ : IntegrableOn (fun s : ℝ ↦ s ^ q₁) (Ioo (0 : ℝ) (δ ^ 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ2_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hq₁_pos]))
    have h1 := setIntegral_mono_on (hG_int_01.mono_set (Ioo_subset_Ioo le_rfl hδ2_lt1.le))
      (hint_q₁.const_mul C_n) measurableSet_Ioo hpt
    have hrhs_q₁ : ∫ s in Ioo (0 : ℝ) (δ ^ 2), C_n * s ^ q₁ =
        C_n * ((δ ^ 2) ^ (q₁ + 1) / (q₁ + 1)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hδ2_pos.le,
        integral_rpow (Or.inl (by linarith [hq₁_pos])), Real.zero_rpow hq₁_pos.ne', sub_zero]
    rw [hrhs_q₁] at h1
    have hδ_exp : (δ ^ 2) ^ (q₁ + 1) = δ ^ (n : ℝ) * δ ^ (α - 1) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_add hδ_pos,
        Nat.cast_ofNat]; congr 1; dsimp [q₁]; ring
    refine h1.trans_eq ?_
    dsimp [C_n]; rw [hδ_exp]
    have hδn_ne : δ ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
    calc
      2 * (2 : ℝ) ^ (α / 2) * M_p * δ / δ ^ (n : ℝ) * (δ ^ (n : ℝ) * δ ^ (α - 1) / (q₁ + 1))
        = 2 * (2 : ℝ) ^ (α / 2) * M_p * (1 / (q₁ + 1)) * (δ * δ ^ (α - 1)) := by
          field_simp [hδn_ne, hq₁_pos.ne']
      _ = 2 * (2 : ℝ) ^ (α / 2) * M_p * (1 / (q₁ + 1)) * δ ^ α := by rw [hδ_mul]
  have hG_far : (∫ s in Ioo (δ ^ 2) 1, G s) ≤
      (2 * (2 : ℝ) ^ (α / 2) * M_p * (2 / (1 - α))) * δ ^ α := by
    set C_f : ℝ := 2 * (2 : ℝ) ^ (α / 2) * M_p * δ
    have hpt : ∀ s ∈ Ioo (δ ^ 2) 1, G s ≤ C_f * s ^ q₂ := fun s hs ↦ by
      have hs_pos : 0 < s := hδ2_pos.trans hs.1
      dsimp [G, C_f]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hden_ge : s ^ ((n : ℝ) / 2) ≤ (δ ^ 2 + s) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow hs_pos.le (by linarith [hδ2_pos]) (by positivity)
      have hquot_eq : s ^ q₁ / s ^ ((n : ℝ) / 2) = s ^ q₂ := by
        rw [← Real.rpow_sub hs_pos]; congr 1; dsimp [q₁, q₂]; ring
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hs_pos.le _)
        (Real.rpow_pos_of_pos hs_pos _) hden_ge).trans_eq hquot_eq
    have hzero_notMem : (0 : ℝ) ∉ uIcc (δ ^ 2) 1 := by
      rw [uIcc_of_le hδ2_lt1.le, mem_Icc]; intro h0; linarith [h0.1]
    have hint_q₂ : IntegrableOn (fun s : ℝ ↦ s ^ q₂) (Ioo (δ ^ 2) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ2_lt1.le).mp
        (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero_notMem))
    have h1 := setIntegral_mono_on (hG_int_01.mono_set (Ioo_subset_Ioo hδ2_pos.le le_rfl))
      (hint_q₂.const_mul C_f) measurableSet_Ioo hpt
    have hrhs_q₂ : ∫ s in Ioo (δ ^ 2) 1, C_f * s ^ q₂ =
        C_f * ((1 - (δ ^ 2) ^ (q₂ + 1)) / (q₂ + 1)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hδ2_lt1.le,
        integral_rpow (Or.inr ⟨by linarith [hq₂_neg], hzero_notMem⟩), Real.one_rpow]
    rw [hrhs_q₂] at h1
    have hδ_exp2 : (δ ^ 2) ^ (q₂ + 1) = δ ^ (α - 1) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat]
      congr 1; dsimp [q₂]; ring
    have hq₂_val : -(q₂ + 1) = (1 - α) / 2 := by dsimp [q₂]; ring
    have hquot_le : (1 - (δ ^ 2) ^ (q₂ + 1)) / (q₂ + 1) ≤ 2 / (1 - α) * δ ^ (α - 1) := by
      have hrew : (1 - (δ ^ 2) ^ (q₂ + 1)) / (q₂ + 1) =
          ((δ ^ 2) ^ (q₂ + 1) - 1) / (-(q₂ + 1)) := by field_simp [hq₂_neg.ne]; ring
      rw [hrew, hδ_exp2, hq₂_val]
      exact (div_le_div_of_nonneg_right (sub_le_self (δ ^ (α - 1)) zero_le_one)
        (by positivity)).trans_eq (by field_simp [h1α_pos.ne'])
    calc
      (∫ s in Ioo (δ ^ 2) 1, G s) ≤ C_f * (2 / (1 - α) * δ ^ (α - 1)) :=
        h1.trans (mul_le_mul_of_nonneg_left hquot_le (by dsimp [C_f]; positivity))
      _ = 2 * (2 : ℝ) ^ (α / 2) * M_p * (2 / (1 - α)) * (δ * δ ^ (α - 1)) := by dsimp [C_f]; ring
      _ = (2 * (2 : ℝ) ^ (α / 2) * M_p * (2 / (1 - α))) * δ ^ α := by rw [hδ_mul]
  change (∫ t in Ioo (-1 : ℝ) 1, F t) ≤ K₀ * δ ^ α
  rw [hsplit_main]
  have hI_pos : (∫ t in Ioo (0 : ℝ) 1, F t) ≤
      (2 * (2 : ℝ) ^ (α / 2) * M_p * (1 / (q₁ + 1) + 2 / (1 - α))) * δ ^ α := by
    rw [hG_split] at hI_pos_le_G
    exact hI_pos_le_G.trans ((add_le_add hG_near hG_far).trans_eq (by ring))
  exact (add_le_add hI_neg hI_pos).trans_eq (by dsimp [K₀]; ring)

private theorem poisson_sphere_holder_integral_bound {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        TauCeti.ballPoissonKernel n (r • ζ) η * ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α
        ∂volume.toSphere) ≤ K₁ * (1 - r) ^ α := by
  have hα_pos : 0 < α := hα.1
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := poisson_zonal_holder_integral_bound hn hα
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha_pos : 0 < a := by have : (2 : ℝ) ≤ n := mod_cast hn; dsimp [a]; linarith
  let B_const : ℝ := 1 / beta (1 / 2) a
  have hB_nn : 0 ≤ B_const := one_div_nonneg.mpr (beta_pos (by norm_num) ha_pos).le
  refine ⟨max ((4 : ℝ) ^ α) (B_const * K₀), by positivity, fun r hr ζ hζ ↦ ?_⟩
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hrζ_norm : ‖r • ζ‖ < 1 := by
    rw [norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg hr.1.le]; exact hr.2
  let φ_sph : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun η ↦
    TauCeti.ballPoissonKernel n (r • ζ) η * ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α
  have hφ_cont : Continuous φ_sph :=
    (TauCeti.continuous_ballPoissonKernel_on_sphere (r • ζ)).mul
      (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hα_pos.le)
  rcases lt_or_ge r (1 / 2) with hr_small | hr_large
  · have hpt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ_sph η ≤ ((4 : ℝ) ^ α * (1 - r) ^ α) * TauCeti.ballPoissonKernel n (r • ζ) η := fun η ↦ by
      have hK_nn : 0 ≤ TauCeti.ballPoissonKernel n (r • ζ) η :=
        (TauCeti.ballPoissonKernel_pos_on_sphere (r • ζ) hrζ_norm η).le
      have hdist_le2 : ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ≤ 4 * (1 - r) :=
        (norm_sub_le _ _).trans (by rw [norm_eq_of_mem_sphere η, hζ_norm]; linarith)
      have hrpow_le : ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α ≤ (4 : ℝ) ^ α * (1 - r) ^ α :=
        (Real.rpow_le_rpow (norm_nonneg _) hdist_le2 hα_pos.le).trans_eq
          (Real.mul_rpow (by norm_num) (by linarith : 0 ≤ 1 - r))
      simpa only [φ_sph, mul_comm] using mul_le_mul_of_nonneg_left hrpow_le hK_nn
    have hK_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n (r • ζ) η) volume.toSphere :=
      integrableOn_univ.mp (TauCeti.integrableOn_ballPoissonKernel (r • ζ) univ)
    have hmono := integral_mono (hφ_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hK_int.const_mul _) hpt
    rw [integral_const_mul, TauCeti.integral_ballPoissonKernel (by omega) hrζ_norm,
      mul_one] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α))
  · let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Submodule.reflection (ℝ ∙ (e₀ - ζ))ᗮ
    have hR_e₀ : R e₀ = ζ := Submodule.reflection_sub (he₀_norm.trans hζ_norm.symm)
    let Rs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map R fun _ hu ↦ by simpa using hu
    have hRs_meas : Measurable Rs := R.continuous.measurable.subtype_map _
    let σ_n : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hσ_pos : 0 < σ_n := mul_pos (by positivity) (TauCeti.volume_real_unitBall_pos n)
    have hunif_rel : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ_sph η ∂volume.toSphere =
        σ_n * ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ_sph η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        ← MeasureTheory.measureReal_def, Measure.toSphere_real_apply_univ,
        finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    let h_zonal : ℝ → ℝ := fun t ↦
      ((1 - r ^ 2) / ((1 - r) ^ 2 + 2 * r * (1 - t)) ^ ((n : ℝ) / 2)) * (2 * (1 - t)) ^ (α / 2)
    have hh_cont : ContinuousOn h_zonal (Icc (-1 : ℝ) 1) := by
      dsimp [h_zonal]; refine (continuousOn_const.div ?_ ?_).mul ?_
      · refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
        have : 0 ≤ 2 * r * (1 - t) := mul_nonneg (by linarith) (sub_nonneg.mpr ht.2)
        linarith [sq_pos_of_pos (sub_pos.mpr hr.2)]
      · intro t ht
        have : 0 ≤ 2 * r * (1 - t) := mul_nonneg (by linarith) (sub_nonneg.mpr ht.2)
        exact (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg
          (sq_pos_of_pos (sub_pos.mpr hr.2)) this) _).ne'
      · exact ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by positivity)
    have hrot_eq : σ_n * (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ_sph η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h_zonal (u.1 i₀)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [← integral_const_mul]
      conv_lhs =>
        rw [← R.map_uniformSphereMeasure,
          integral_map hRs_meas.aemeasurable (hφ_cont.const_mul σ_n).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [Function.comp_apply, φ_sph, h_zonal]
      have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have ht_le1 : u.1 i₀ ≤ 1 := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 i₀).trans_eq hu_norm)
      have hdist_r : ‖r • ζ - (Rs u).1‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - u.1 i₀) := by
        have hiso : ‖r • ζ - R u.1‖ = ‖r • e₀ - u.1‖ := by
          rw [← hR_e₀, ← map_smul, ← map_sub, R.norm_map]
        rw [Subtype.map_coe, hiso, norm_sub_sq_real, norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg hr.1.le, hu_norm, one_pow, inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp only [RCLike.conj_to_real, map_one]; ring
      have hdist_1 : ‖(Rs u).1 - ζ‖ ^ 2 = 2 * (1 - u.1 i₀) := by
        have hiso : ‖R u.1 - ζ‖ = ‖u.1 - e₀‖ := by rw [← hR_e₀, ← map_sub, R.norm_map]
        rw [Subtype.map_coe, hiso, norm_sub_sq_real, hu_norm, he₀_norm,
          EuclideanSpace.inner_single_right]
        simp only [RCLike.conj_to_real, one_pow, one_mul]; ring
      have hpos_r : 0 < ‖r • ζ - (Rs u).1‖ := by
        have hsq_pos : 0 < ‖r • ζ - (Rs u).1‖ ^ 2 := by
          rw [hdist_r]
          exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2))
            (mul_nonneg (by linarith) (sub_nonneg.mpr ht_le1))
        exact (sq_lt_sq₀ le_rfl (norm_nonneg _)).mp (by simpa using hsq_pos)
      have hpow_r : ‖r • ζ - (Rs u).1‖ ^ n =
          ((1 - r) ^ 2 + 2 * r * (1 - u.1 i₀)) ^ ((n : ℝ) / 2) := by
        rw [← hdist_r, ← Real.rpow_natCast ‖r • ζ - (Rs u).1‖ 2, ← Real.rpow_mul hpos_r.le,
          Nat.cast_ofNat, show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
      have hpow_1 : ‖(Rs u).1 - ζ‖ ^ α = (2 * (1 - u.1 i₀)) ^ (α / 2) := by
        rw [← hdist_1, ← Real.rpow_natCast ‖(Rs u).1 - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _),
          Nat.cast_ofNat, show (2 : ℝ) * (α / 2) = α by ring]
      rw [TauCeti.ballPoissonKernel_def, norm_smul, hζ_norm, mul_one,
        Real.norm_of_nonneg hr.1.le, hpow_r, hpow_1]
      set D_r := ((1 - r) ^ 2 + 2 * r * (1 - u.1 i₀)) ^ ((n : ℝ) / 2)
      have hDr_ne : D_r ≠ 0 := by rw [← hpow_r]; exact pow_ne_zero n hpos_r.ne'
      change σ_n * ((1 - r ^ 2) / (σ_n * D_r) * (2 * (1 - u.1 i₀)) ^ (α / 2)) = _
      field_simp [hσ_pos.ne', hDr_ne]
    rw [hunif_rel, hrot_eq, integral_uniformSphereMeasure_first_coord hn hh_cont]
    exact (mul_le_mul_of_nonneg_left (hK₀ r ⟨hr_large, hr.2⟩) hB_nn).trans
      ((by ring : B_const * (K₀ * (1 - r) ^ α) = (B_const * K₀) * (1 - r) ^ α).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α)))

/-- **Boundary modulus Hölder continuity implies radial modulus Hölder continuity on the unit
ball**: for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is harmonic on `ball 0 1` in `ℝⁿ`, continuous on
`closedBall 0 1`, and `|U|` is `α`-Hölder on `sphere 0 1`, then `|U|` satisfies the radial
`α`-Hölder condition along every radius of `ball 0 1`. -/
theorem pavlovic_unitBall_radial_modulus_of_boundary_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB2 : ∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) :
    ∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact pavlovic_unitBall_radial_modulus_of_holder hcont (holder_ball_fin_one hα hU)
  · obtain ⟨C₂, hC₂⟩ := hB2
    have hC₂_nn : 0 ≤ C₂ := by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
      have hb := hC₂ e₀ he₀ (-e₀) (by simp [e₀])
      rw [sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul,
        mem_sphere_zero_iff_norm.mp he₀, Real.norm_of_nonneg zero_le_two, mul_one] at hb
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) (Real.rpow_pos_of_pos two_pos α)
    have hsigned : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
        |U ζ - U η| ≤ 2 * C₂ * ‖ζ - η‖ ^ α :=
      fun _ hζ _ hη ↦ abs_sphere_sub_le_two_mul_of_modulus hn2 hα.1
        (hcont.mono sphere_subset_closedBall) hC₂ hζ hη
    obtain ⟨K₁, _, hK₁⟩ := poisson_sphere_holder_integral_bound hn2 hα
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun η ↦ U η.1
    have hg_cont : Continuous g :=
      hcont.comp_continuous continuous_subtype_val fun η ↦ sphere_subset_closedBall η.2
    have hg_int : Integrable g volume.toSphere :=
      hg_cont.integrable_of_hasCompactSupport (.of_compactSpace g)
    have hrep : EqOn U (TauCeti.ballPoissonIntegral g) (ball 0 1) :=
      TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hcont hU
    refine ⟨2 * C₂ * K₁, fun r hr ζ hζ ↦ ?_⟩
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hrζ_mem : r • ζ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg hr.1.le]; exact hr.2
    have hrζ_norm : ‖r • ζ‖ < 1 := mem_ball_zero_iff.mp hrζ_mem
    have hsub_eq : U (r • ζ) - U ζ =
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n (r • ζ) η * (U η.1 - U ζ) ∂volume.toSphere := by
      rw [hrep hrζ_mem]; exact TauCeti.ballPoissonIntegral_sub_const (by omega) hg_int hrζ_norm _
    have hker_cont : Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n (r • ζ) η * ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α) :=
      (TauCeti.continuous_ballPoissonKernel_on_sphere (r • ζ)).mul
        (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hα.1.le)
    have hker_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n (r • ζ) η * ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α)
        volume.toSphere := hker_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_lhs : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        |TauCeti.ballPoissonKernel n (r • ζ) η * (U η.1 - U ζ)|) volume.toSphere :=
      (TauCeti.integrable_ballPoissonKernel_mul (hg_int.sub (integrable_const (U ζ)))).abs
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [abs_sub_comm, hsub_eq]
    calc
      |∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n (r • ζ) η * (U η.1 - U ζ) ∂volume.toSphere|
        ≤ ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            |TauCeti.ballPoissonKernel n (r • ζ) η * (U η.1 - U ζ)| ∂volume.toSphere :=
          abs_integral_le_integral_abs
      _ ≤ ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (2 * C₂) * (TauCeti.ballPoissonKernel n (r • ζ) η *
              ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α) ∂volume.toSphere := by
          refine integral_mono hint_lhs (hker_int.const_mul (2 * C₂)) fun η ↦ ?_
          have hK_nn : 0 ≤ TauCeti.ballPoissonKernel n (r • ζ) η :=
            (TauCeti.ballPoissonKernel_pos_on_sphere (r • ζ) hrζ_norm η).le
          rw [abs_mul, abs_of_nonneg hK_nn]
          exact (mul_le_mul_of_nonneg_left (hsigned η.1 η.2 ζ hζ) hK_nn).trans_eq (by ring)
      _ = (2 * C₂) * ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            TauCeti.ballPoissonKernel n (r • ζ) η *
              ‖(η : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ α ∂volume.toSphere := integral_const_mul _ _
      _ ≤ (2 * C₂) * (K₁ * (1 - r) ^ α) :=
          mul_le_mul_of_nonneg_left (hK₁ r hr ζ hζ) (by positivity)
      _ = (2 * C₂ * K₁) * (1 - r) ^ α := by ring

end Papers.arxiv_2501_15315
